import BookProof.Phi4.ChapterScalarInnerSpectral
import BookProof.Phi4.ChapterScalarSpectralMeasure
import BookProof.Phi4.ChapterScalarSpectralPvm
import BookProof.Toolbox.ChapterStoneBridge
import BookProof.Qym.ChapterYangMillsHermite

/-!
# Time reversal and finite-rank Duhamel amplitude defects for the scalar model

`conjL2 d` is the antiunitary complex conjugation of `L²(ℝᵈ)`.  It fixes the
Gauss-polynomial core after coefficientwise conjugation `starP`.  The inner
scalar Hamiltonian has real coefficients, so conjugation commutes with the
inner operator on the core and, by graph closure, with its closure and its
unitary flow.  For a real-symmetric seed this yields the time-reversal
identity `e^{+iτH} ψ = conjL2 (e^{-iτH} ψ)`.
-/

namespace BookProof.Phi4

open MvPolynomial HermiteProductCore HermiteProductBasis HermiteCore
open BookProof.YangMillsHermite BookProof.YangMillsNonAbelianEsa
open BookProof.EsaClosure BookProof.ChapterStoneResolvent BookProof.StoneBridge
open BookProof.FarisLavine
open MeasureTheory Complex
open scoped InnerProductSpace Topology

noncomputable section

/-! ## Complex conjugation on `L²(ℝᵈ)` -/

/-- Pointwise complex conjugation on `L²(ℝᵈ)`. -/
noncomputable def conjL2 (d : ℕ) : L2d d → L2d d := fun x => star x

@[simp] theorem conjL2_def (d : ℕ) (x : L2d d) : conjL2 d x = star x := rfl

/-- Conjugation is additive. -/
theorem conjL2_add (d : ℕ) (x y : L2d d) :
    conjL2 d (x + y) = conjL2 d x + conjL2 d y := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_add x y, Lp.coeFn_star (x + y), Lp.coeFn_star x,
    Lp.coeFn_star y, Lp.coeFn_add (star x) (star y)] with z hxy hs hx hy hsxy
  have h1 : (star (x + y) : L2d d) z = star ((x + y) z) := hs
  have h2 : (star x : L2d d) z = starRingEnd ℂ (x z) := hx
  have h3 : (star y : L2d d) z = starRingEnd ℂ (y z) := hy
  have h4 : (x + y) z = x z + y z := hxy
  have h5 : (star x + star y : L2d d) z =
      (star x : L2d d) z + (star y : L2d d) z := hsxy
  have hL : star ((x + y) z) = starRingEnd ℂ (x z) + starRingEnd ℂ (y z) := by
    rw [h4]
    change starRingEnd ℂ (x z + y z) = _
    rw [map_add]
  have hR : (star x + star y : L2d d) z =
      starRingEnd ℂ (x z) + starRingEnd ℂ (y z) := by
    rw [h5, h2, h3]
  rw [conjL2_def, conjL2_def, conjL2_def, h1, hL, hR]

/-- Conjugation is real-linear in the scalar. -/
theorem conjL2_real_smul (d : ℕ) (c : ℝ) (x : L2d d) :
    conjL2 d (c • x) = c • conjL2 d x := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_smul c x, Lp.coeFn_star (c • x), Lp.coeFn_star x,
    Lp.coeFn_smul c (star x)] with z hcx hs hx hcs
  have h1 : (star (c • x) : L2d d) z = star ((c • x) z) := hs
  have h2 : (star x : L2d d) z = starRingEnd ℂ (x z) := hx
  have h3 : (c • x) z = c • x z := hcx
  have h4 : (c • star x : L2d d) z = c • (star x : L2d d) z := hcs
  rw [conjL2_def, conjL2_def, h1, h3, h4, h2]
  change starRingEnd ℂ ((c : ℂ) * x z) = (c : ℂ) * starRingEnd ℂ (x z)
  rw [map_mul, Complex.conj_ofReal]

/-- Conjugation is conjugate-linear in the complex scalar. -/
theorem conjL2_smul (d : ℕ) (c : ℂ) (x : L2d d) :
    conjL2 d (c • x) = starRingEnd ℂ c • conjL2 d x := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_smul c x, Lp.coeFn_star (c • x), Lp.coeFn_star x,
    Lp.coeFn_smul (starRingEnd ℂ c) (star x)] with z hcx hs hx hcs
  have h1 : (star (c • x) : L2d d) z = star ((c • x) z) := hs
  have h2 : (star x : L2d d) z = starRingEnd ℂ (x z) := hx
  have h3 : (c • x) z = c • x z := hcx
  have h4 : (starRingEnd ℂ c • star x : L2d d) z =
      starRingEnd ℂ c • (star x : L2d d) z := hcs
  rw [conjL2_def, conjL2_def, h1, h3, h4, h2]
  change starRingEnd ℂ (c * x z) = starRingEnd ℂ c * starRingEnd ℂ (x z)
  rw [map_mul]

theorem conjL2_neg (d : ℕ) (x : L2d d) : conjL2 d (-x) = -conjL2 d x := by
  simpa using conjL2_real_smul d (-1 : ℝ) x

theorem conjL2_sub (d : ℕ) (x y : L2d d) :
    conjL2 d (x - y) = conjL2 d x - conjL2 d y := by
  rw [sub_eq_add_neg, conjL2_add, conjL2_neg, ← sub_eq_add_neg]

@[simp] theorem conjL2_involutive (d : ℕ) (x : L2d d) : conjL2 d (conjL2 d x) = x := by
  exact star_star x

theorem norm_conjL2 (d : ℕ) (x : L2d d) : ‖conjL2 d x‖ = ‖x‖ := by
  change ‖(star x : L2d d)‖ = ‖x‖
  rw [Lp.norm_def, Lp.norm_def]
  congr 1
  rw [eLpNorm_congr_ae (Lp.coeFn_star x)]
  simp

/-- Conjugation of a Gauss–polynomial vector is coefficient conjugation. -/
theorem conjL2_pgLp (d : ℕ) (p : MvPolynomial (Fin d) ℂ) :
    conjL2 d (pgLp p) = pgLp (starP p) := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_star (pgLp p), pgLp_coeFn p, pgLp_coeFn (starP p)] with z hs hp hsp
  have h1 : (star (pgLp p) : L2d d) z = star ((pgLp p) z) := hs
  have h2 : (pgLp p) z = pgFun p z := hp
  have h3 : (pgLp (starP p) : L2d d) z = pgFun (starP p) z := hsp
  have hstar : star (pgFun p z) = pgFun (starP p) z := by
    rw [pgFun, pgFun, eval_starP]
    simp [Complex.conj_ofReal]
  rw [conjL2_def, h1, h2, hstar, h3]

theorem conjL2_pgLp_mem_core (d : ℕ) (p : MvPolynomial (Fin d) ℂ) :
    conjL2 d (pgLp p) ∈ polyGaussCore (d := d) := by
  rw [conjL2_pgLp]
  exact pgLp_mem_core _

/-- Conjugate of a core vector is again in the core. -/
theorem conjL2_mem_core {d : ℕ} {x : L2d d} (hx : x ∈ polyGaussCore (d := d)) :
    conjL2 d x ∈ polyGaussCore (d := d) := by
  obtain ⟨p, rfl⟩ := hx
  exact conjL2_pgLp_mem_core d p

/-! ## Commutation with the scalar inner Hamiltonian -/

theorem starP_momOp_eq_neg (d : ℕ) (j : Fin d) (p : MvPolynomial (Fin d) ℂ) :
    starP (momOp j p) = -momOp j (starP p) := by
  rw [starP_momOp, momOp_apply]
  simp only [neg_smul, neg_neg]

theorem starP_momOp_momOp (d : ℕ) (j : Fin d) (p : MvPolynomial (Fin d) ℂ) :
    starP (momOp j (momOp j p)) = momOp j (momOp j (starP p)) := by
  rw [starP_momOp_eq_neg, starP_momOp_eq_neg, map_neg]
  exact neg_neg _

theorem starP_innerHam_poly (M : Model d k r) (p : MvPolynomial (Fin d) ℂ) :
    starP (((1 / 2 : ℝ) : ℂ) •
      ((∑ i, momOp (M.momentum i) (momOp (M.momentum i) p)) +
        ∑ j, M.form j * (M.form j * p))) =
      ((1 / 2 : ℝ) : ℂ) •
      ((∑ i, momOp (M.momentum i) (momOp (M.momentum i) (starP p))) +
        ∑ j, M.form j * (M.form j * starP p)) := by
  rw [starP_real_smul, starP_add]
  congr 1
  rw [starP_sum, starP_sum]
  congr 1
  · exact Finset.sum_congr rfl fun i _ => starP_momOp_momOp d (M.momentum i) p
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [starP_mul, starP_mul, show starP (M.form j) = M.form j from M.real_form j]

end

end BookProof.Phi4

namespace BookProof.Phi4

open MvPolynomial HermiteProductCore HermiteProductBasis HermiteCore
open BookProof.YangMillsHermite BookProof.YangMillsNonAbelianEsa
open BookProof.EsaClosure BookProof.ChapterStoneResolvent BookProof.StoneBridge
open BookProof.FarisLavine
open MeasureTheory Complex
open scoped InnerProductSpace Topology

noncomputable section

/-! ## Commutation on the core and its closure -/

theorem conjL2_innerHam_pgLp {d k r : ℕ} (M : Model d k r)
    (p : MvPolynomial (Fin d) ℂ) :
    conjL2 d (M.innerHam ⟨pgLp p, pgLp_mem_core p⟩) =
      M.innerHam ⟨pgLp (starP p), pgLp_mem_core (starP p)⟩ := by
  rw [Model.innerHam_pgLp, conjL2_pgLp, starP_innerHam_poly]
  exact (Model.innerHam_pgLp (M := M) (starP p)).symm

theorem conjL2_mem_opGraph {d k r : ℕ} (M : Model d k r)
    (v : polyGaussCore (d := d)) :
    (conjL2 d (v : L2d d), conjL2 d (M.innerHam v)) ∈ opGraph M.innerHam := by
  obtain ⟨p, hp⟩ := v.2
  have hv : v = ⟨pgLp p, pgLp_mem_core p⟩ := Subtype.ext hp.symm
  subst hv
  refine ⟨⟨pgLp (starP p), pgLp_mem_core (starP p)⟩, ?_⟩
  refine Prod.ext (conjL2_pgLp d p).symm ?_
  exact (conjL2_innerHam_pgLp M p).symm

/-- The linear map (over `ℝ`) underlying conjugation on `L²(ℝᵈ)`. -/
noncomputable def conjL2LinearMap (d : ℕ) : L2d d →ₗ[ℝ] L2d d where
  toFun := conjL2 d
  map_add' := conjL2_add d
  map_smul' := conjL2_real_smul d

/-- Complex conjugation as a real-linear continuous map. -/
noncomputable def conjL2CLM (d : ℕ) : L2d d →L[ℝ] L2d d :=
  (conjL2LinearMap d).mkContinuous 1 fun x => by
    simp only [conjL2LinearMap, LinearMap.coe_mk, AddHom.coe_mk, norm_conjL2, one_mul]
    exact le_rfl

@[simp] theorem conjL2CLM_apply (d : ℕ) (x : L2d d) :
    conjL2CLM d x = conjL2 d x := rfl

/-- Conjugation sends the closed graph to itself. -/
theorem conjL2_mem_clGraph {d k r : ℕ} (M : Model d k r) {p : L2d d × L2d d}
    (hp : p ∈ clGraph M.innerHam) :
    (conjL2 d p.1, conjL2 d p.2) ∈ clGraph M.innerHam := by
  have hcont : Continuous fun q : L2d d × L2d d =>
      (conjL2 d q.1, conjL2 d q.2) := by
    refine Continuous.prodMk ?_ ?_
    · exact (conjL2CLM d).continuous.comp continuous_fst
    · exact (conjL2CLM d).continuous.comp continuous_snd
  have hclosed : IsClosed {q : L2d d × L2d d |
      (conjL2 d q.1, conjL2 d q.2) ∈ clGraph M.innerHam} :=
    (clGraph_isClosed M.innerHam).preimage hcont
  have hsub : ∀ v : polyGaussCore (d := d),
      ((v : L2d d), M.innerHam v) ∈ {q : L2d d × L2d d |
        (conjL2 d q.1, conjL2 d q.2) ∈ clGraph M.innerHam} := by
    intro v
    exact opGraph_le_clGraph M.innerHam (conjL2_mem_opGraph M v)
  exact clGraph_subset_of_isClosed hclosed hsub hp

theorem conjL2_mem_clDom {d k r : ℕ} (M : Model d k r) {x : L2d d}
    (hx : x ∈ clDom M.innerHam) :
    conjL2 d x ∈ clDom M.innerHam := by
  rw [mem_clDom_iff] at hx ⊢
  obtain ⟨y, hy⟩ := hx
  exact ⟨conjL2 d y, conjL2_mem_clGraph M hy⟩

theorem conjL2_clExt {d k r : ℕ} (M : Model d k r)
    (hdense : Dense ((polyGaussCore (d := d) : Submodule ℂ (L2d d)) : Set (L2d d)))
    (hsym : SymmetricOn (polyGaussCore (d := d)) M.innerHam)
    (x : clDom M.innerHam) :
    conjL2 d (clExt M.innerHam hdense hsym x) =
      clExt M.innerHam hdense hsym
        ⟨conjL2 d (x : L2d d), conjL2_mem_clDom M x.2⟩ := by
  rw [clExt_apply, clExt_apply]
  have hmem : (conjL2 d (x : L2d d), conjL2 d (clFun M.innerHam x)) ∈
      clGraph M.innerHam :=
    conjL2_mem_clGraph M (clFun_spec M.innerHam x)
  exact (clFun_unique hdense hsym hmem).symm

/-- A self-adjoint extension of the essentially self-adjoint scalar operator is
the graph closure. -/
theorem isSelfAdjointExtension_clExt {d k r : ℕ} (M : Model d k r) :
    IsSelfAdjointExtension M.innerHam
      (clExt M.innerHam (polyGaussCore_dense (d := d)) M.symmetric) :=
  ⟨fun v => ⟨coe_mem_clDom M.innerHam v,
      clExt_extends M.innerHam _ M.symmetric v⟩,
    clExt_symmetricOn M.innerHam _ M.symmetric,
    clExt_selfAdjointCriterion M.innerHam _ M.symmetric M.inner_esa⟩

/-- Any self-adjoint extension is intertwined by complex conjugation. -/
theorem conjL2_extension_intertwines {d k r : ℕ} (M : Model d k r)
    {Dom : Submodule ℂ (L2d d)} {T : Dom →ₗ[ℂ] L2d d}
    (hext : IsSelfAdjointExtension M.innerHam T) :
    (∀ x : Dom, conjL2 d (x : L2d d) ∈ Dom) ∧
      (∀ (x : Dom) (hx : conjL2 d (x : L2d d) ∈ Dom),
        conjL2 d (T x) = T ⟨conjL2 d (x : L2d d), hx⟩) := by
  have hdense : Dense ((polyGaussCore (d := d) : Submodule ℂ (L2d d)) : Set (L2d d)) :=
    polyGaussCore_dense (d := d)
  obtain ⟨hdom, hval⟩ := isSelfAdjointExtension_unique_of_esa M.inner_esa hext
    (isSelfAdjointExtension_clExt M)
  subst hdom
  constructor
  · intro x
    exact conjL2_mem_clDom M x.2
  · intro x hx
    have hTx : T x = clExt M.innerHam hdense M.symmetric x :=
      hval (x : L2d d) x.2 x.2
    have hTCx : T ⟨conjL2 d (x : L2d d), hx⟩ =
        clExt M.innerHam hdense M.symmetric ⟨conjL2 d (x : L2d d), hx⟩ :=
      hval (conjL2 d (x : L2d d)) hx hx
    rw [hTx, hTCx]
    exact conjL2_clExt M hdense M.symmetric x

/-- Time-reversed conjugated flow `x ↦ conj (e^{+itA} (conj x))`. -/
noncomputable def conjTimeFlowCLM (T : UnboundedSelfAdjoint (L2d d)) (t : ℝ) :
    L2d d →L[ℂ] L2d d :=
  (({ toFun := fun x => conjL2 d (T.stoneU (-t) (conjL2 d x))
      map_add' := fun x y => by
        rw [conjL2_add, map_add, conjL2_add]
      map_smul' := fun c x => by
        rw [conjL2_smul, map_smul, conjL2_smul, Complex.conj_conj]
        simp } :
      L2d d →ₗ[ℂ] L2d d)).mkContinuous 1 fun x => by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, norm_conjL2, T.norm_stoneU_apply, one_mul]
    exact le_rfl

@[simp] theorem conjTimeFlowCLM_apply (T : UnboundedSelfAdjoint (L2d d)) (t : ℝ)
    (x : L2d d) :
    conjTimeFlowCLM T t x = conjL2 d (T.stoneU (-t) (conjL2 d x)) := rfl

set_option maxHeartbeats 1000000 in
/-- The time-reversed conjugated flow solves the Schrödinger equation on the
Gauss-polynomial core when the generator commutes with conjugation. -/
theorem conjTimeFlow_hasDerivAt_core {d k r : ℕ} (M : Model d k r)
    (T : UnboundedSelfAdjoint (L2d d))
    (hext : IsSelfAdjointExtension M.innerHam T.op)
    (x : polyGaussCore (d := d)) (t : ℝ) :
    ∃ h : conjTimeFlowCLM T t (x : L2d d) ∈ T.domain,
      HasDerivAt (fun s : ℝ => conjTimeFlowCLM T s (x : L2d d))
        ((-Complex.I) • T.op ⟨conjTimeFlowCLM T t (x : L2d d), h⟩) t := by
  let c : L2d d := conjL2 d (x : L2d d)
  have hc_core : c ∈ polyGaussCore (d := d) := conjL2_mem_core x.2
  have hcdom : c ∈ T.domain := (hext.1 ⟨c, hc_core⟩).choose
  let y : T.domain := ⟨c, hcdom⟩
  have hmemw : T.stoneU (-t) c ∈ T.domain := T.stoneU_mem_domain (-t) y
  let w : T.domain := ⟨T.stoneU (-t) c, hmemw⟩
  have hcomm := conjL2_extension_intertwines M hext
  have hU : conjTimeFlowCLM T t (x : L2d d) ∈ T.domain := by
    have hwC : conjL2 d (w : L2d d) ∈ T.domain := hcomm.1 w
    simpa [conjTimeFlowCLM_apply, w, c] using hwC
  have hstone := T.hasDerivAt_stoneU y (-t)
  have hstone0 : HasDerivAt (fun s : ℝ => T.stoneU s (y : L2d d))
      (T.stoneU (-t) ((-Complex.I) • T.op y)) (0 - t) := by
    simpa using hstone
  have hf0 := hstone0.comp_const_sub 0 t
  have hfun : (fun s : ℝ => T.stoneU (0 - s) (y : L2d d)) =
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
      (congrArg (fun z : L2d d => T.stoneU (-t) z) harg)
  have hf : HasDerivAt (fun s : ℝ => T.stoneU (-s) c)
      (T.stoneU (-t) (Complex.I • T.op y)) t :=
    hf0.congr_deriv hd0
  have hC := (conjL2CLM d).hasFDerivAt.comp_hasDerivAt t hf
  have hC' : HasDerivAt (fun s : ℝ => conjTimeFlowCLM T s (x : L2d d))
      (conjL2 d (T.stoneU (-t) (Complex.I • T.op y))) t := by
    simpa [conjL2CLM_apply, conjTimeFlowCLM_apply, c] using hC
  have hderiv : conjL2 d (T.stoneU (-t) (Complex.I • T.op y)) =
      (-Complex.I) • T.op ⟨conjTimeFlowCLM T t (x : L2d d), hU⟩ := by
    have h1 : conjL2 d (T.stoneU (-t) (Complex.I • T.op y)) =
        (-Complex.I) • conjL2 d (T.op w) := by
      rw [map_smul, conjL2_smul, Complex.conj_I]
      exact congrArg ((-Complex.I) • ·)
        (congrArg (conjL2 d) (T.stoneU_op (-t) y).symm)
    have hw : conjL2 d (T.op w) =
        T.op ⟨conjL2 d (w : L2d d), hcomm.1 w⟩ := hcomm.2 w (hcomm.1 w)
    have hw' : (⟨conjL2 d (w : L2d d), hcomm.1 w⟩ : T.domain) =
        ⟨conjTimeFlowCLM T t (x : L2d d), hU⟩ := by
      refine Subtype.ext ?_
      simp [w, c, conjTimeFlowCLM_apply]
    calc conjL2 d (T.stoneU (-t) (Complex.I • T.op y))
        = (-Complex.I) • conjL2 d (T.op w) := h1
      _ = (-Complex.I) • T.op ⟨conjL2 d (w : L2d d), hcomm.1 w⟩ :=
          congrArg ((-Complex.I) • ·) hw
      _ = (-Complex.I) • T.op ⟨conjTimeFlowCLM T t (x : L2d d), hU⟩ := by
          rw [hw']
  exact ⟨hU, hC'.congr_deriv hderiv⟩

/-- **Time reversal of the inner scalar flow.**  The time-reversed conjugated flow
is the Stone flow of the same inner generator. -/
theorem innerHam_time_reversal (p : Parameters) (τ : ℝ) :
    (innerSelfAdjoint p).stoneU τ = conjTimeFlowCLM (innerSelfAdjoint p) τ := by
  symm
  refine eq_stoneU_of_dense_core (polyGaussCore_dense (d := 4)) ?_ ?_ τ
  · ext x
    simp [conjTimeFlowCLM_apply]
  · intro x t
    exact conjTimeFlow_hasDerivAt_core (momContModel p) (innerSelfAdjoint p)
      (innerStoneFlow_isSelfAdjointExtension p) x t

/-- For a real-symmetric seed, `e^{+iτH} ψ = conj (e^{-iτH} ψ)`. -/
theorem innerHam_time_reversal_seed (p : Parameters) {ψ : L2d 4}
    (hψ : conjL2 4 ψ = ψ) (τ : ℝ) :
    (innerSelfAdjoint p).stoneU (-τ) ψ =
      conjL2 4 ((innerSelfAdjoint p).stoneU τ ψ) := by
  rw [innerHam_time_reversal p (-τ)]
  simp only [conjTimeFlowCLM_apply, neg_neg]
  rw [hψ]

/-! ## General finite-rank Duhamel state and signed return-amplitude bounds (`S1`) -/

section Duhamel

open intervalIntegral

private theorem inner_stoneU_neg {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (T : UnboundedSelfAdjoint H) (t : ℝ) (x y : H) :
    ⟪T.stoneU (-t) x, y⟫_ℂ = ⟪x, T.stoneU t y⟫_ℂ := by
  have h1 : T.stoneU t (T.stoneU (-t) x) = x := by
    rw [T.stoneU_apply_stoneU, add_neg_cancel, T.stoneU_zero]
    rfl
  calc ⟪T.stoneU (-t) x, y⟫_ℂ
      = ⟪T.stoneU t (T.stoneU (-t) x), T.stoneU t y⟫_ℂ :=
        (BookProof.ChapterStoneMeasurable.WeakMeasurableUnitaryGroup.inner_stoneU_map_map
          T t (T.stoneU (-t) x) y).symm
    _ = ⟪x, T.stoneU t y⟫_ℂ := by rw [h1]

/-- **Duhamel integral identity on the domain of any unbounded self-adjoint operator**:
if `w : ℝ → H` stays in `T.domain` on `[0, t]` with derivative `w'` and continuous defect
`r(s) = w'(s) + i T(w(s))`, then for every `y ∈ T.domain`,
`⟪y, w(t) - e^{-itT} w(0)⟫ = ∫₀ᵗ ⟪e^{-i(s-t)T} y, r(s)⟫ ds`. -/
theorem duhamel_inner_eq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (T : UnboundedSelfAdjoint H) {t : ℝ} (_ht : 0 ≤ t)
    {w w' r : ℝ → H}
    (hw_dom : ∀ s ∈ Set.uIcc 0 t, w s ∈ T.domain)
    (hw_deriv : ∀ s ∈ Set.uIcc 0 t, HasDerivAt w (w' s) s)
    (hr_eq : ∀ s (hs : s ∈ Set.uIcc 0 t), r s = w' s + Complex.I • T.op ⟨w s, hw_dom s hs⟩)
    (hr_cont : ContinuousOn r (Set.uIcc 0 t))
    (y : T.domain) :
    ⟪(y : H), w t - T.stoneU t (w 0)⟫_ℂ =
      ∫ s in (0 : ℝ)..t, ⟪T.stoneU (s - t) (y : H), r s⟫_ℂ := by
  let f : ℝ → ℂ := fun s => ⟪T.stoneU (s - t) (y : H), w s⟫_ℂ
  let g : ℝ → ℂ := fun s => ⟪T.stoneU (s - t) (y : H), r s⟫_ℂ
  have hderiv : ∀ s ∈ Set.uIcc 0 t, HasDerivAt f (g s) s := by
    intro s hs
    have h1' : HasDerivAt (fun τ : ℝ => T.stoneU τ (y : H))
        (T.stoneU (s - t) ((-Complex.I) • T.op y)) (s - t) :=
      T.hasDerivAt_stoneU y (s - t)
    have hsub : HasDerivAt (fun τ : ℝ => τ - t) (1 : ℝ) s := (hasDerivAt_id s).sub_const t
    have h1 : HasDerivAt (fun τ : ℝ => T.stoneU (τ - t) (y : H))
        (T.stoneU (s - t) ((-Complex.I) • T.op y)) s := by
      simpa using HasDerivAt.scomp s h1' hsub
    have h2 : HasDerivAt w (w' s) s := hw_deriv s hs
    have hi := HasDerivAt.inner ℂ h1 h2
    let u : T.domain := ⟨T.stoneU (s - t) (y : H), T.stoneU_mem_domain (s - t) y⟩
    have hsym := T.symmetric u ⟨w s, hw_dom s hs⟩
    have hop : T.stoneU (s - t) (T.op y) = T.op u := (T.stoneU_op (s - t) y).symm
    have hterm : ⟪T.stoneU (s - t) ((-Complex.I) • T.op y), w s⟫_ℂ =
        ⟪T.stoneU (s - t) (y : H), Complex.I • T.op ⟨w s, hw_dom s hs⟩⟫_ℂ := by
      rw [map_smul, hop, inner_smul_left, Complex.conj_neg_I, hsym, inner_smul_right]
    have hval : ⟪T.stoneU (s - t) (y : H), w' s⟫_ℂ +
        ⟪T.stoneU (s - t) ((-Complex.I) • T.op y), w s⟫_ℂ = g s := by
      rw [hterm, ← inner_add_right, ← hr_eq s hs]
    exact hval ▸ hi
  have hcont_U : Continuous (fun s : ℝ => T.stoneU (s - t) (y : H)) :=
    ((isStoneFlow_stoneU T).continuous (y : H)).comp (continuous_id.sub continuous_const)
  have hg_cont : ContinuousOn g (Set.uIcc 0 t) := hcont_U.continuousOn.inner hr_cont
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hg_cont.intervalIntegrable
  have hdiff : f t - f 0 = ⟪(y : H), w t - T.stoneU t (w 0)⟫_ℂ := by
    have hft : f t = ⟪(y : H), w t⟫_ℂ := by
      simp only [f, sub_self, T.stoneU_zero, ContinuousLinearMap.one_apply]
    have hf0 : f 0 = ⟪(y : H), T.stoneU t (w 0)⟫_ℂ := by
      simp only [f, zero_sub, inner_stoneU_neg]
    rw [hft, hf0, inner_sub_right]
  exact hdiff.symm.trans hint.symm

/-- **Duhamel integral identity for all vectors `y : H`** (by density of `T.domain`). -/
theorem duhamel_inner_eq_all {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (T : UnboundedSelfAdjoint H) {t : ℝ} (ht : 0 ≤ t)
    {w w' r : ℝ → H}
    (hw_dom : ∀ s ∈ Set.uIcc 0 t, w s ∈ T.domain)
    (hw_deriv : ∀ s ∈ Set.uIcc 0 t, HasDerivAt w (w' s) s)
    (hr_eq : ∀ s (hs : s ∈ Set.uIcc 0 t), r s = w' s + Complex.I • T.op ⟨w s, hw_dom s hs⟩)
    (hr_cont : ContinuousOn r (Set.uIcc 0 t))
    (y : H) :
    ⟪y, w t - T.stoneU t (w 0)⟫_ℂ =
      ∫ s in (0 : ℝ)..t, ⟪T.stoneU (s - t) y, r s⟫_ℂ := by
  have hpick' : ∀ m : ℕ, ∃ z : T.domain, ‖(z : H) - y‖ < 1 / ((m : ℝ) + 1) := by
    intro m
    obtain ⟨z, hz, hdz⟩ := Metric.mem_closure_iff.mp (T.denseDomain.closure_eq ▸ Set.mem_univ y)
      (1 / ((m : ℝ) + 1)) (by positivity)
    exact ⟨⟨z, hz⟩, by simpa [dist_eq_norm, norm_sub_rev] using hdz⟩
  choose z hz using hpick'
  have hz_tend : Filter.Tendsto (fun m => (z m : H)) Filter.atTop (𝓝 y) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine ⟨N, fun m hm => ?_⟩
    rw [dist_eq_norm]
    have hle : (1 : ℝ) / ((m : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hm)
    exact lt_of_lt_of_le (hz m) (hle.trans hN.le)
  have hlhs : Filter.Tendsto (fun m => ⟪(z m : H), w t - T.stoneU t (w 0)⟫_ℂ)
      Filter.atTop (𝓝 ⟪y, w t - T.stoneU t (w 0)⟫_ℂ) :=
    (hz_tend.inner tendsto_const_nhds)
  let I0 : ℝ := ∫ s in (0 : ℝ)..t, ‖r s‖
  have hrhs_tend : Filter.Tendsto
      (fun m => ∫ s in (0 : ℝ)..t, ⟪T.stoneU (s - t) (z m : H), r s⟫_ℂ)
      Filter.atTop (𝓝 (∫ s in (0 : ℝ)..t, ⟪T.stoneU (s - t) y, r s⟫_ℂ)) := by
    have hU_cont : ∀ v : H,
        ContinuousOn (fun s => ⟪T.stoneU (s - t) v, r s⟫_ℂ) (Set.uIcc 0 t) := fun v =>
      (((isStoneFlow_stoneU T).continuous v).comp
        (continuous_id.sub continuous_const)).continuousOn.inner hr_cont
    have hbound : ∀ m : ℕ,
        ‖(∫ s in (0 : ℝ)..t, ⟪T.stoneU (s - t) (z m : H), r s⟫_ℂ) -
          (∫ s in (0 : ℝ)..t, ⟪T.stoneU (s - t) y, r s⟫_ℂ)‖ ≤
          ‖(z m : H) - y‖ * I0 := by
      intro m
      rw [← intervalIntegral.integral_sub (hU_cont (z m)).intervalIntegrable
        (hU_cont y).intervalIntegrable]
      have hdiff_eq : (fun s => ⟪T.stoneU (s - t) (z m : H), r s⟫_ℂ -
          ⟪T.stoneU (s - t) y, r s⟫_ℂ) =
          fun s => ⟪T.stoneU (s - t) ((z m : H) - y), r s⟫_ℂ := by
        funext s
        rw [map_sub, inner_sub_left]
      rw [hdiff_eq]
      have h1 := intervalIntegral.norm_integral_le_of_norm_le
        (μ := MeasureTheory.volume) (a := 0) (b := t) ht
        (f := fun s => ⟪T.stoneU (s - t) ((z m : H) - y), r s⟫_ℂ)
        (g := fun s => ‖(z m : H) - y‖ * ‖r s‖)
        (Filter.Eventually.of_forall fun s _ => by
          calc ‖⟪T.stoneU (s - t) ((z m : H) - y), r s⟫_ℂ‖
              ≤ ‖T.stoneU (s - t) ((z m : H) - y)‖ * ‖r s‖ := norm_inner_le_norm _ _
            _ = ‖(z m : H) - y‖ * ‖r s‖ := by rw [T.norm_stoneU_apply])
        (ContinuousOn.mul continuousOn_const (ContinuousOn.norm hr_cont)).intervalIntegrable
      simpa only [intervalIntegral.integral_const_mul] using h1
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hI0_nonneg : 0 ≤ I0 := intervalIntegral.integral_nonneg ht (fun _ _ => norm_nonneg _)
    let C : ℝ := I0 + 1
    have hC : 0 < C := by linarith
    obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp hz_tend (ε / C) (div_pos hε hC)
    refine ⟨M, fun m hm => ?_⟩
    rw [dist_eq_norm]
    have hm' : ‖(z m : H) - y‖ < ε / C := by simpa [dist_eq_norm] using hM m hm
    calc ‖(∫ s in (0 : ℝ)..t, ⟪T.stoneU (s - t) (z m : H), r s⟫_ℂ) -
          (∫ s in (0 : ℝ)..t, ⟪T.stoneU (s - t) y, r s⟫_ℂ)‖
        ≤ ‖(z m : H) - y‖ * I0 := hbound m
      _ ≤ ‖(z m : H) - y‖ * C := mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
      _ < (ε / C) * C := mul_lt_mul_of_pos_right hm' hC
      _ = ε := by field_simp
  have hseq : (fun m => ⟪(z m : H), w t - T.stoneU t (w 0)⟫_ℂ) =
      fun m => ∫ s in (0 : ℝ)..t, ⟪T.stoneU (s - t) (z m : H), r s⟫_ℂ := by
    funext m
    exact duhamel_inner_eq T ht hw_dom hw_deriv hr_eq hr_cont (z m)
  rw [hseq] at hlhs
  exact tendsto_nhds_unique hlhs hrhs_tend

/-- **General finite-rank Duhamel state error bound.**  For any seed `ψ`,
`‖e^{-itT} ψ - w(t)‖ ≤ ‖ψ - w(0)‖ + ∫₀ᵗ ‖r(s)‖ ds`, with `r(s) = w'(s) + i T(w(s))`. -/
theorem duhamel_state_error_bound {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (T : UnboundedSelfAdjoint H) {t : ℝ} (ht : 0 ≤ t)
    {w w' r : ℝ → H}
    (hw_dom : ∀ s ∈ Set.uIcc 0 t, w s ∈ T.domain)
    (hw_deriv : ∀ s ∈ Set.uIcc 0 t, HasDerivAt w (w' s) s)
    (hr_eq : ∀ s (hs : s ∈ Set.uIcc 0 t), r s = w' s + Complex.I • T.op ⟨w s, hw_dom s hs⟩)
    (hr_cont : ContinuousOn r (Set.uIcc 0 t)) (ψ : H) :
    ‖T.stoneU t ψ - w t‖ ≤ ‖ψ - w 0‖ + ∫ s in (0 : ℝ)..t, ‖r s‖ := by
  let z : H := w t - T.stoneU t (w 0)
  have hz_le : ‖z‖ ≤ ∫ s in (0 : ℝ)..t, ‖r s‖ := by
    by_cases hz0 : z = 0
    · rw [hz0, norm_zero]
      exact intervalIntegral.integral_nonneg ht (fun _ _ => norm_nonneg _)
    have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    have hid := duhamel_inner_eq_all T ht hw_dom hw_deriv hr_eq hr_cont z
    have hsq : ‖z‖ ^ 2 = ‖⟪z, z⟫_ℂ‖ := by
      simp [inner_self_eq_norm_sq_to_K]
    have hbound := intervalIntegral.norm_integral_le_of_norm_le
      (μ := MeasureTheory.volume) (a := 0) (b := t) ht
      (f := fun s => ⟪T.stoneU (s - t) z, r s⟫_ℂ) (g := fun s => ‖z‖ * ‖r s‖)
      (Filter.Eventually.of_forall fun s _ => by
        calc ‖⟪T.stoneU (s - t) z, r s⟫_ℂ‖
            ≤ ‖T.stoneU (s - t) z‖ * ‖r s‖ := norm_inner_le_norm _ _
          _ = ‖z‖ * ‖r s‖ := by rw [T.norm_stoneU_apply])
      (ContinuousOn.mul continuousOn_const (ContinuousOn.norm hr_cont)).intervalIntegrable
    rw [intervalIntegral.integral_const_mul, ← hid, ← hsq] at hbound
    nlinarith
  have hsplit : T.stoneU t ψ - w t = T.stoneU t (ψ - w 0) - z := by
    simp only [z, map_sub]
    abel
  calc ‖T.stoneU t ψ - w t‖
      = ‖T.stoneU t (ψ - w 0) - z‖ := by rw [hsplit]
    _ ≤ ‖T.stoneU t (ψ - w 0)‖ + ‖z‖ := norm_sub_le _ _
    _ = ‖ψ - w 0‖ + ‖z‖ := by rw [T.norm_stoneU_apply]
    _ ≤ ‖ψ - w 0‖ + ∫ s in (0 : ℝ)..t, ‖r s‖ := add_le_add le_rfl hz_le

/-! ## Duhamel operator-graph defect bound (`IF4`) -/

/-- Adjointness of the Stone flow: `⟪e^{-itT} x, y⟫ = ⟪x, e^{itT} y⟫`. -/
theorem stoneU_neg_inner_adjoint {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (T : UnboundedSelfAdjoint H) (t : ℝ) (x y : H) :
    ⟪T.stoneU (-t) x, y⟫_ℂ = ⟪x, T.stoneU t y⟫_ℂ := by
  have h1 : T.stoneU t (T.stoneU (-t) x) = x := by
    rw [T.stoneU_apply_stoneU, add_neg_cancel, T.stoneU_zero]
    rfl
  calc ⟪T.stoneU (-t) x, y⟫_ℂ
      = ⟪T.stoneU t (T.stoneU (-t) x), T.stoneU t y⟫_ℂ :=
        (BookProof.ChapterStoneMeasurable.WeakMeasurableUnitaryGroup.inner_stoneU_map_map
          T t (T.stoneU (-t) x) y).symm
    _ = ⟪x, T.stoneU t y⟫_ℂ := by rw [h1]

/-- **Operator norm from the symmetric pairing.**  For a self-adjoint `T` and
`z ∈ D(T)`, a bound `‖⟪T y, z⟫‖ ≤ B ‖y‖` for all `y ∈ D(T)` bounds `‖T z‖ ≤ B`
by density of the domain. -/
theorem norm_op_le_of_inner_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (T : UnboundedSelfAdjoint H) {z : H} (hz : z ∈ T.domain) {B : ℝ}
    (hB0 : 0 ≤ B)
    (hB : ∀ y : T.domain, ‖⟪T.op y, z⟫_ℂ‖ ≤ B * ‖(y : H)‖) :
    ‖T.op ⟨z, hz⟩‖ ≤ B := by
  set φ : H := T.op ⟨z, hz⟩ with hφ
  have hclosed : ∀ y : T.domain, ‖⟪T.op y, z⟫_ℂ‖ ≤ B * ‖(y : H)‖ := hB
  by_contra hle
  rw [not_le] at hle
  have hgap : 0 < ‖φ‖ - B := by linarith
  obtain ⟨y, hy_mem, hdist⟩ := Metric.mem_closure_iff.mp
    (by rw [T.denseDomain.closure_eq]; exact Set.mem_univ φ)
    ((‖φ‖ - B) / 2) (by positivity)
  let y' : T.domain := ⟨y, hy_mem⟩
  have hynorm : ‖(y' : H)‖ ≤ ‖φ‖ + (‖φ‖ - B) / 2 := by
    have hd : ‖(y' : H) - φ‖ < (‖φ‖ - B) / 2 := by
      have hd' : ‖φ - (y' : H)‖ < (‖φ‖ - B) / 2 := by
        simpa [dist_eq_norm, y'] using hdist
      rwa [norm_sub_rev] at hd'
    have hle1 : ‖(y' : H)‖ ≤ ‖φ‖ + ‖(y' : H) - φ‖ :=
      calc ‖(y' : H)‖ = ‖φ + ((y' : H) - φ)‖ := by abel_nf
        _ ≤ ‖φ‖ + ‖(y' : H) - φ‖ := norm_add_le _ _
    linarith
  have hpair : ‖⟪(y' : H), φ⟫_ℂ‖ ≤ B * (‖φ‖ + (‖φ‖ - B) / 2) := by
    have hsym : ⟪(y' : H), φ⟫_ℂ = ⟪T.op y', z⟫_ℂ := (T.symmetric y' ⟨z, hz⟩).symm
    rw [hsym]
    exact (hclosed y').trans (mul_le_mul_of_nonneg_left hynorm hB0)
  have hφpos : 0 < ‖φ‖ := by linarith
  have hdiff : ‖⟪φ, φ⟫_ℂ - ⟪(y' : H), φ⟫_ℂ‖ <
      ((‖φ‖ - B) / 2) * ‖φ‖ := by
    have heq : ⟪φ, φ⟫_ℂ - ⟪(y' : H), φ⟫_ℂ = ⟪φ - (y' : H), φ⟫_ℂ :=
      (inner_sub_left φ (y' : H) φ).symm
    rw [heq]
    have hd : ‖φ - (y' : H)‖ < (‖φ‖ - B) / 2 := by
      have hd' : ‖φ - (y' : H)‖ < (‖φ‖ - B) / 2 := by
        simpa [dist_eq_norm, y'] using hdist
      exact hd'
    exact (norm_inner_le_norm _ _).trans_lt
      (mul_lt_mul_of_pos_right hd hφpos)
  have hsq : ‖φ‖ ^ 2 = ‖⟪φ, φ⟫_ℂ‖ := by simp [inner_self_eq_norm_sq_to_K]
  have htri : ‖⟪φ, φ⟫_ℂ‖ ≤ ‖⟪(y' : H), φ⟫_ℂ‖ +
      ‖⟪φ, φ⟫_ℂ - ⟪(y' : H), φ⟫_ℂ‖ :=
    calc ‖⟪φ, φ⟫_ℂ‖ = ‖⟪(y' : H), φ⟫_ℂ +
          (⟪φ, φ⟫_ℂ - ⟪(y' : H), φ⟫_ℂ)‖ := by abel_nf
      _ ≤ ‖⟪(y' : H), φ⟫_ℂ‖ + ‖⟪φ, φ⟫_ℂ - ⟪(y' : H), φ⟫_ℂ‖ := norm_add_le _ _
  have hBle : ‖φ‖ ^ 2 ≤ B * ‖φ‖ + (‖φ‖ ^ 2 - B ^ 2) / 2 := by
    have h1 := htri.trans (add_le_add hpair (le_of_lt hdiff))
    have h2 : B * (‖φ‖ + (‖φ‖ - B) / 2) + ((‖φ‖ - B) / 2) * ‖φ‖ =
        B * ‖φ‖ + (‖φ‖ ^ 2 - B ^ 2) / 2 := by ring
    calc ‖φ‖ ^ 2 = ‖⟪φ, φ⟫_ℂ‖ := hsq
      _ ≤ B * (‖φ‖ + (‖φ‖ - B) / 2) + ((‖φ‖ - B) / 2) * ‖φ‖ := h1
      _ = B * ‖φ‖ + (‖φ‖ ^ 2 - B ^ 2) / 2 := h2
  have hneg : (‖φ‖ - B) ^ 2 ≤ 0 := by nlinarith
  nlinarith [sq_pos_of_pos hgap]

/-- **Duhamel residual-to-graph bound.**  If a residual path `w` stays in the
domain, its residual `r` lies in the domain with `T r` controlled, and the
initial state `w 0` differs from `ψ` in the graph norm, then the operator-graph
defect `‖T(w(t)) - T(e^{-itT} ψ)‖` is bounded by the initial graph defect plus
the integrated graph norm of the residual. -/
theorem duhamel_graph_error_bound {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (T : UnboundedSelfAdjoint H)
    {t : ℝ} (ht : 0 ≤ t) {w w' r : ℝ → H}
    (hw_dom : ∀ s ∈ Set.uIcc 0 t, w s ∈ T.domain)
    (hw_deriv : ∀ s ∈ Set.uIcc 0 t, HasDerivAt w (w' s) s)
    (hr_eq : ∀ s (hs : s ∈ Set.uIcc 0 t),
      r s = w' s + Complex.I • T.op ⟨w s, hw_dom s hs⟩)
    (hr_cont : ContinuousOn r (Set.uIcc 0 t))
    (hr_dom : ∀ s, r s ∈ T.domain)
    (hTr_cont : ContinuousOn (fun s => T.op ⟨r s, hr_dom s⟩) (Set.uIcc 0 t))
    (ψ : H) (hψ : ψ ∈ T.domain) :
    ‖T.op ⟨w t, hw_dom t Set.right_mem_uIcc⟩ -
      T.op ⟨T.stoneU t ψ, T.stoneU_mem_domain t ⟨ψ, hψ⟩⟩‖ ≤
      ‖T.op ⟨w 0 - ψ, T.domain.sub_mem (hw_dom 0 Set.left_mem_uIcc) hψ⟩‖ +
        ∫ s in (0 : ℝ)..t, ‖T.op ⟨r s, hr_dom s⟩‖ := by
  let z : H := w t - T.stoneU t ψ
  have hzmem : z ∈ T.domain :=
    T.domain.sub_mem (hw_dom t Set.right_mem_uIcc) (T.stoneU_mem_domain t ⟨ψ, hψ⟩)
  let B : ℝ := ‖T.op ⟨w 0 - ψ,
      T.domain.sub_mem (hw_dom 0 Set.left_mem_uIcc) hψ⟩‖ +
    ∫ s in (0 : ℝ)..t, ‖T.op ⟨r s, hr_dom s⟩‖
  have hB0 : 0 ≤ B :=
    add_nonneg (norm_nonneg _)
      (intervalIntegral.integral_nonneg ht (fun _ _ => norm_nonneg _))
  have hmain : ∀ y : T.domain, ‖⟪T.op y, z⟫_ℂ‖ ≤ B * ‖(y : H)‖ := by
    intro y
    have hterm1 : ‖⟪T.op y, w t - T.stoneU t (w 0)⟫_ℂ‖ ≤
        ‖(y : H)‖ * ∫ s in (0 : ℝ)..t, ‖T.op ⟨r s, hr_dom s⟩‖ := by
      rw [duhamel_inner_eq_all T ht hw_dom hw_deriv hr_eq hr_cont (T.op y)]
      have hterm_s' : ∀ s : ℝ,
          ‖⟪T.stoneU (s - t) (T.op y), r s⟫_ℂ‖ ≤
            ‖(y : H)‖ * ‖T.op ⟨r s, hr_dom s⟩‖ := by
        intro s
        have hUop : T.stoneU (s - t) (T.op y) =
            T.op ⟨T.stoneU (s - t) y, T.stoneU_mem_domain (s - t) y⟩ :=
          (T.stoneU_op (s - t) y).symm
        have hsym : ⟪T.op ⟨T.stoneU (s - t) y,
              T.stoneU_mem_domain (s - t) y⟩, r s⟫_ℂ =
            ⟪T.stoneU (s - t) y, T.op ⟨r s, hr_dom s⟩⟫_ℂ :=
          T.symmetric ⟨T.stoneU (s - t) y, T.stoneU_mem_domain (s - t) y⟩
            ⟨r s, hr_dom s⟩
        calc ‖⟪T.stoneU (s - t) (T.op y), r s⟫_ℂ‖
            = ‖⟪T.stoneU (s - t) y, T.op ⟨r s, hr_dom s⟩⟫_ℂ‖ := by
              rw [hUop, hsym]
          _ ≤ ‖T.stoneU (s - t) y‖ * ‖T.op ⟨r s, hr_dom s⟩‖ :=
              norm_inner_le_norm _ _
          _ = ‖(y : H)‖ * ‖T.op ⟨r s, hr_dom s⟩‖ := by
              rw [T.norm_stoneU_apply]
      have hbound := intervalIntegral.norm_integral_le_of_norm_le
        (μ := MeasureTheory.volume) (a := 0) (b := t) ht
        (f := fun s => ⟪T.stoneU (s - t) (T.op y), r s⟫_ℂ)
        (g := fun s => ‖(y : H)‖ * ‖T.op ⟨r s, hr_dom s⟩‖)
        (Filter.Eventually.of_forall fun s _ => hterm_s' s)
        (ContinuousOn.mul continuousOn_const
          (ContinuousOn.norm hTr_cont)).intervalIntegrable
      rwa [intervalIntegral.integral_const_mul] at hbound
    have hterm2 : ‖⟪T.op y, T.stoneU t (w 0 - ψ)⟫_ℂ‖ ≤
        ‖T.op ⟨w 0 - ψ,
            T.domain.sub_mem (hw_dom 0 Set.left_mem_uIcc) hψ⟩‖ * ‖(y : H)‖ := by
      rw [← stoneU_neg_inner_adjoint T t (T.op y) (w 0 - ψ)]
      have hUop : T.stoneU (-t) (T.op y) =
          T.op ⟨T.stoneU (-t) y, T.stoneU_mem_domain (-t) y⟩ :=
        (T.stoneU_op (-t) y).symm
      have hsym : ⟪T.op ⟨T.stoneU (-t) y,
            T.stoneU_mem_domain (-t) y⟩, w 0 - ψ⟫_ℂ =
          ⟪T.stoneU (-t) y,
            T.op ⟨w 0 - ψ,
              T.domain.sub_mem (hw_dom 0 Set.left_mem_uIcc) hψ⟩⟫_ℂ :=
        T.symmetric ⟨T.stoneU (-t) y, T.stoneU_mem_domain (-t) y⟩
          ⟨w 0 - ψ, T.domain.sub_mem (hw_dom 0 Set.left_mem_uIcc) hψ⟩
      calc ‖⟪T.stoneU (-t) (T.op y), w 0 - ψ⟫_ℂ‖
          = ‖⟪T.stoneU (-t) y,
              T.op ⟨w 0 - ψ,
                T.domain.sub_mem (hw_dom 0 Set.left_mem_uIcc) hψ⟩⟫_ℂ‖ := by
            rw [hUop, hsym]
        _ ≤ ‖T.stoneU (-t) y‖ *
              ‖T.op ⟨w 0 - ψ,
                T.domain.sub_mem (hw_dom 0 Set.left_mem_uIcc) hψ⟩‖ :=
            norm_inner_le_norm _ _
        _ = ‖(y : H)‖ *
              ‖T.op ⟨w 0 - ψ,
                T.domain.sub_mem (hw_dom 0 Set.left_mem_uIcc) hψ⟩‖ := by
            rw [T.norm_stoneU_apply]
        _ = ‖T.op ⟨w 0 - ψ,
                T.domain.sub_mem (hw_dom 0 Set.left_mem_uIcc) hψ⟩‖ * ‖(y : H)‖ := by
            ring
    have hdecomp : z = (w t - T.stoneU t (w 0)) + T.stoneU t (w 0 - ψ) := by
      simp only [z, map_sub]
      abel
    rw [hdecomp, inner_add_right]
    calc ‖⟪T.op y, w t - T.stoneU t (w 0)⟫_ℂ +
          ⟪T.op y, T.stoneU t (w 0 - ψ)⟫_ℂ‖
        ≤ ‖⟪T.op y, w t - T.stoneU t (w 0)⟫_ℂ‖ +
          ‖⟪T.op y, T.stoneU t (w 0 - ψ)⟫_ℂ‖ := norm_add_le _ _
      _ ≤ ‖(y : H)‖ * (∫ s in (0 : ℝ)..t, ‖T.op ⟨r s, hr_dom s⟩‖) +
          ‖T.op ⟨w 0 - ψ,
              T.domain.sub_mem (hw_dom 0 Set.left_mem_uIcc) hψ⟩‖ * ‖(y : H)‖ :=
          add_le_add hterm1 hterm2
      _ = B * ‖(y : H)‖ := by simp only [B]; ring
  have hfinal := norm_op_le_of_inner_le T hzmem hB0 hmain
  have hzeq : T.op ⟨z, hzmem⟩ =
      T.op ⟨w t, hw_dom t Set.right_mem_uIcc⟩ -
        T.op ⟨T.stoneU t ψ, T.stoneU_mem_domain t ⟨ψ, hψ⟩⟩ := by
    have hsub : (⟨z, hzmem⟩ : T.domain) =
        ⟨w t, hw_dom t Set.right_mem_uIcc⟩ -
          ⟨T.stoneU t ψ, T.stoneU_mem_domain t ⟨ψ, hψ⟩⟩ := Subtype.ext rfl
    rw [hsub, map_sub]
  rw [hzeq] at hfinal
  exact hfinal

/-- **Signed return-amplitude Duhamel bound for real-symmetric `(h_cont, ψ)`** (`S1`, matching
`sm_defect.rs` `R7` and `innerHam_time_reversal_seed`): splits the exact Duhamel overlap
using `e^{+i(t-s)H} ψ = conjL2 4 (e^{-i(t-s)H} ψ)` into initial leakage, the coherent signed
overlap integral against `conjL2 4 (w (t - s))`, and the second-order replacement term. -/
theorem duhamel_signed_amplitude_bound (p : Parameters) {ψ : L2d 4} (hψ : conjL2 4 ψ = ψ)
    {t : ℝ} (ht : 0 ≤ t) {w w' r : ℝ → L2d 4}
    (hw_dom : ∀ s ∈ Set.uIcc 0 t, w s ∈ (innerSelfAdjoint p).domain)
    (hw_deriv : ∀ s ∈ Set.uIcc 0 t, HasDerivAt w (w' s) s)
    (hr_eq : ∀ s (hs : s ∈ Set.uIcc 0 t),
      r s = w' s + Complex.I • (innerSelfAdjoint p).op ⟨w s, hw_dom s hs⟩)
    (hr_cont : ContinuousOn r (Set.uIcc 0 t)) :
    ‖⟪ψ, (innerSelfAdjoint p).stoneU t ψ⟫_ℂ - ⟪ψ, w t⟫_ℂ‖ ≤
      ‖ψ - w 0‖ * ‖ψ‖ +
        ‖∫ s in (0 : ℝ)..t, ⟪conjL2 4 (w (t - s)), r s⟫_ℂ‖ +
        ∫ s in (0 : ℝ)..t, (‖ψ - w 0‖ + ∫ u in (0 : ℝ)..(t - s), ‖r u‖) * ‖r s‖ := by
  let T := innerSelfAdjoint p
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
  let f1 : ℝ → ℂ := fun s => ⟪conjL2 4 (w (t - s)), r s⟫_ℂ
  let f2 : ℝ → ℂ := fun s => ⟪conjL2 4 (T.stoneU (t - s) ψ - w (t - s)), r s⟫_ℂ
  have hmap_ts : Set.MapsTo (fun s : ℝ => t - s) (Set.uIcc 0 t) (Set.uIcc 0 t) := by
    intro s hs
    rw [Set.uIcc_of_le ht] at hs ⊢
    exact ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hw_rev_cont : ContinuousOn (fun s => w (t - s)) (Set.uIcc 0 t) :=
    hw_cont.comp (continuous_const.sub continuous_id).continuousOn hmap_ts
  have hc1 : ContinuousOn f1 (Set.uIcc 0 t) :=
    ((conjL2CLM 4).continuous.comp_continuousOn hw_rev_cont).inner hr_cont
  have hU_rev_cont : ContinuousOn (fun s => T.stoneU (t - s) ψ) (Set.uIcc 0 t) :=
    (((isStoneFlow_stoneU T).continuous ψ).comp (continuous_const.sub continuous_id)).continuousOn
  have hc2 : ContinuousOn f2 (Set.uIcc 0 t) :=
    ((conjL2CLM 4).continuous.comp_continuousOn (hU_rev_cont.sub hw_rev_cont)).inner hr_cont
  have hfun_eq : (fun s => ⟪T.stoneU (s - t) ψ, r s⟫_ℂ) = fun s => f1 s + f2 s := by
    funext s
    have hrev : s - t = -(t - s) := by ring
    rw [hrev, innerHam_time_reversal_seed p hψ (t - s)]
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
        ≤ ‖conjL2 4 (T.stoneU (t - s) ψ - w (t - s))‖ * ‖r s‖ := norm_inner_le_norm _ _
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

/-- **Two-seed transition-amplitude Duhamel bound.**  For a real-symmetric final seed
`ψf` and two approximate forward paths `wi` (for the initial seed `ψi`) and `wf`
(for the final seed `ψf`), the exact transition amplitude
`⟪ψf, e^{-itH} ψi⟫` is bounded by initial leakage, the coherent overlap against
`conjL2 4 (wf (t - s))`, and the two residual-error terms. -/
theorem duhamel_transition_amplitude_bound (p : Parameters) {ψi ψf : L2d 4}
    (hψf : conjL2 4 ψf = ψf)
    {t : ℝ} (ht : 0 ≤ t) {wi wi' ri : ℝ → L2d 4}
    (hwi_dom : ∀ s ∈ Set.uIcc 0 t, wi s ∈ (innerSelfAdjoint p).domain)
    (hwi_deriv : ∀ s ∈ Set.uIcc 0 t, HasDerivAt wi (wi' s) s)
    (hri_eq : ∀ s (hs : s ∈ Set.uIcc 0 t),
      ri s = wi' s + Complex.I • (innerSelfAdjoint p).op ⟨wi s, hwi_dom s hs⟩)
    (hri_cont : ContinuousOn ri (Set.uIcc 0 t))
    {wf wf' rf : ℝ → L2d 4}
    (hwf_dom : ∀ s ∈ Set.uIcc 0 t, wf s ∈ (innerSelfAdjoint p).domain)
    (hwf_deriv : ∀ s ∈ Set.uIcc 0 t, HasDerivAt wf (wf' s) s)
    (hrf_eq : ∀ s (hs : s ∈ Set.uIcc 0 t),
      rf s = wf' s + Complex.I • (innerSelfAdjoint p).op ⟨wf s, hwf_dom s hs⟩)
    (hrf_cont : ContinuousOn rf (Set.uIcc 0 t)) :
    ‖⟪ψf, (innerSelfAdjoint p).stoneU t ψi⟫_ℂ - ⟪ψf, wi t⟫_ℂ‖ ≤
      ‖ψi - wi 0‖ * ‖ψf‖ +
        ‖∫ s in (0 : ℝ)..t, ⟪conjL2 4 (wf (t - s)), ri s⟫_ℂ‖ +
        ∫ s in (0 : ℝ)..t,
          (‖ψf - wf 0‖ + ∫ u in (0 : ℝ)..(t - s), ‖rf u‖) * ‖ri s‖ := by
  let T := innerSelfAdjoint p
  have hwi_cont : ContinuousOn wi (Set.uIcc 0 t) := fun s hs =>
    (hwi_deriv s hs).continuousAt.continuousWithinAt
  have hwf_cont : ContinuousOn wf (Set.uIcc 0 t) := fun s hs =>
    (hwf_deriv s hs).continuousAt.continuousWithinAt
  have hid := duhamel_inner_eq_all T ht hwi_dom hwi_deriv hri_eq hri_cont ψf
  have hsplit_lhs : ⟪ψf, T.stoneU t ψi⟫_ℂ - ⟪ψf, wi t⟫_ℂ =
      ⟪ψf, T.stoneU t (ψi - wi 0)⟫_ℂ - (⟪ψf, wi t - T.stoneU t (wi 0)⟫_ℂ) := by
    rw [map_sub, inner_sub_right, inner_sub_right]
    ring
  rw [hsplit_lhs, hid]
  have hsub_icc : ∀ {s : ℝ}, s ∈ Set.uIcc 0 t → Set.uIcc 0 (t - s) ⊆ Set.uIcc 0 t := by
    intro s hs u hu
    rw [Set.uIcc_of_le ht] at hs ⊢
    rw [Set.uIcc_of_le (by linarith [hs.1, hs.2])] at hu
    exact ⟨hu.1, by linarith [hu.2, hs.1]⟩
  let f1 : ℝ → ℂ := fun s => ⟪conjL2 4 (wf (t - s)), ri s⟫_ℂ
  let f2 : ℝ → ℂ := fun s => ⟪conjL2 4 (T.stoneU (t - s) ψf - wf (t - s)), ri s⟫_ℂ
  have hmap_ts : Set.MapsTo (fun s : ℝ => t - s) (Set.uIcc 0 t) (Set.uIcc 0 t) := by
    intro s hs
    rw [Set.uIcc_of_le ht] at hs ⊢
    exact ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hwf_rev_cont : ContinuousOn (fun s => wf (t - s)) (Set.uIcc 0 t) :=
    hwf_cont.comp (continuous_const.sub continuous_id).continuousOn hmap_ts
  have hc1 : ContinuousOn f1 (Set.uIcc 0 t) :=
    ((conjL2CLM 4).continuous.comp_continuousOn hwf_rev_cont).inner hri_cont
  have hU_rev_cont : ContinuousOn (fun s => T.stoneU (t - s) ψf) (Set.uIcc 0 t) :=
    (((isStoneFlow_stoneU T).continuous ψf).comp
      (continuous_const.sub continuous_id)).continuousOn
  have hc2 : ContinuousOn f2 (Set.uIcc 0 t) :=
    ((conjL2CLM 4).continuous.comp_continuousOn (hU_rev_cont.sub hwf_rev_cont)).inner hri_cont
  have hfun_eq : (fun s => ⟪T.stoneU (s - t) ψf, ri s⟫_ℂ) = fun s => f1 s + f2 s := by
    funext s
    have hrev : s - t = -(t - s) := by ring
    rw [hrev, innerHam_time_reversal_seed p hψf (t - s)]
    have hdecomp : T.stoneU (t - s) ψf = wf (t - s) +
        (T.stoneU (t - s) ψf - wf (t - s)) := by abel
    conv_lhs => rw [hdecomp, conjL2_add, inner_add_left]
  have hint_split : (∫ s in (0 : ℝ)..t, ⟪T.stoneU (s - t) ψf, ri s⟫_ℂ) =
      (∫ s in (0 : ℝ)..t, f1 s) + ∫ s in (0 : ℝ)..t, f2 s := by
    rw [hfun_eq, intervalIntegral.integral_add hc1.intervalIntegrable hc2.intervalIntegrable]
  have hf2_le : ‖∫ s in (0 : ℝ)..t, f2 s‖ ≤
      ∫ s in (0 : ℝ)..t,
        (‖ψf - wf 0‖ + ∫ u in (0 : ℝ)..(t - s), ‖rf u‖) * ‖ri s‖ := by
    let g : ℝ → ℝ := fun s =>
      (‖ψf - wf 0‖ + ∫ u in (0 : ℝ)..(t - s), ‖rf u‖) * ‖ri s‖
    have hI_cont : ContinuousOn (fun x => ∫ u in (0 : ℝ)..x, ‖rf u‖) (Set.uIcc 0 t) :=
      intervalIntegral.continuousOn_primitive_interval (a := 0) (b := t)
        (ContinuousOn.norm hrf_cont).integrableOn_uIcc
    have hg_cont : ContinuousOn g (Set.uIcc 0 t) := by
      have hcI : ContinuousOn (fun s => ∫ u in (0 : ℝ)..(t - s), ‖rf u‖) (Set.uIcc 0 t) :=
        hI_cont.comp (continuous_const.sub continuous_id).continuousOn hmap_ts
      exact (continuousOn_const.add hcI).mul (ContinuousOn.norm hri_cont)
    refine intervalIntegral.norm_integral_le_of_norm_le (μ := MeasureTheory.volume) ht
      (Filter.Eventually.of_forall fun s hs => ?_) hg_cont.intervalIntegrable
    have hts_nonneg : 0 ≤ t - s := by linarith [hs.2]
    have hs_u : s ∈ Set.uIcc 0 t := Set.uIcc_of_le ht ▸ Set.Ioc_subset_Icc_self hs
    have hsub := hsub_icc hs_u
    have herr := duhamel_state_error_bound T hts_nonneg
      (fun u hu => hwf_dom u (hsub hu)) (fun u hu => hwf_deriv u (hsub hu))
      (fun u hu => hrf_eq u (hsub hu)) (hrf_cont.mono hsub) ψf
    calc ‖f2 s‖
        ≤ ‖conjL2 4 (T.stoneU (t - s) ψf - wf (t - s))‖ * ‖ri s‖ :=
          norm_inner_le_norm _ _
      _ = ‖T.stoneU (t - s) ψf - wf (t - s)‖ * ‖ri s‖ := by rw [norm_conjL2]
      _ ≤ (‖ψf - wf 0‖ + ∫ u in (0 : ℝ)..(t - s), ‖rf u‖) * ‖ri s‖ :=
          mul_le_mul_of_nonneg_right herr (norm_nonneg _)
  have hleak : ‖⟪ψf, T.stoneU t (ψi - wi 0)⟫_ℂ‖ ≤ ‖ψi - wi 0‖ * ‖ψf‖ := by
    calc ‖⟪ψf, T.stoneU t (ψi - wi 0)⟫_ℂ‖
        ≤ ‖ψf‖ * ‖T.stoneU t (ψi - wi 0)‖ := norm_inner_le_norm _ _
      _ = ‖ψf‖ * ‖ψi - wi 0‖ := by rw [T.norm_stoneU_apply]
      _ = ‖ψi - wi 0‖ * ‖ψf‖ := mul_comm _ _
  calc ‖⟪ψf, T.stoneU t (ψi - wi 0)⟫_ℂ -
        ∫ s in (0 : ℝ)..t, ⟪T.stoneU (s - t) ψf, ri s⟫_ℂ‖
      ≤ ‖⟪ψf, T.stoneU t (ψi - wi 0)⟫_ℂ‖ +
          ‖∫ s in (0 : ℝ)..t, ⟪T.stoneU (s - t) ψf, ri s⟫_ℂ‖ := norm_sub_le _ _
    _ ≤ ‖ψi - wi 0‖ * ‖ψf‖ +
          (‖∫ s in (0 : ℝ)..t, f1 s‖ + ‖∫ s in (0 : ℝ)..t, f2 s‖) := by
        rw [hint_split]
        exact add_le_add hleak (norm_add_le _ _)
    _ ≤ ‖ψi - wi 0‖ * ‖ψf‖ + ‖∫ s in (0 : ℝ)..t, f1 s‖ +
          ∫ s in (0 : ℝ)..t,
            (‖ψf - wf 0‖ + ∫ u in (0 : ℝ)..(t - s), ‖rf u‖) * ‖ri s‖ := by
        linarith [hf2_le]

set_option maxHeartbeats 1000000 in
-- reason: the near-real time-reversal split adds a third continuous integral term,
-- so elaborating the final integral inequality needs more heartbeats than default.
/-- **Signed return-amplitude Duhamel bound for near-real seeds.**  If
`‖conjL2 4 ψ - ψ‖ ≤ ε`, the time-reversal mismatch adds `ε ∫₀ᵗ ‖r s‖ ds` to the
signed Duhamel charge. -/
theorem duhamel_signed_amplitude_bound_near (p : Parameters) {ψ : L2d 4} {ε : ℝ}
    (hψ : ‖conjL2 4 ψ - ψ‖ ≤ ε)
    {t : ℝ} (ht : 0 ≤ t) {w w' r : ℝ → L2d 4}
    (hw_dom : ∀ s ∈ Set.uIcc 0 t, w s ∈ (innerSelfAdjoint p).domain)
    (hw_deriv : ∀ s ∈ Set.uIcc 0 t, HasDerivAt w (w' s) s)
    (hr_eq : ∀ s (hs : s ∈ Set.uIcc 0 t),
      r s = w' s + Complex.I • (innerSelfAdjoint p).op ⟨w s, hw_dom s hs⟩)
    (hr_cont : ContinuousOn r (Set.uIcc 0 t)) :
    ‖⟪ψ, (innerSelfAdjoint p).stoneU t ψ⟫_ℂ - ⟪ψ, w t⟫_ℂ‖ ≤
      ‖ψ - w 0‖ * ‖ψ‖ +
        ‖∫ s in (0 : ℝ)..t, ⟪conjL2 4 (w (t - s)), r s⟫_ℂ‖ +
        (∫ s in (0 : ℝ)..t,
          (‖ψ - w 0‖ + (∫ u in (0 : ℝ)..(t - s), ‖r u‖)) * ‖r s‖) +
        ε * (∫ s in (0 : ℝ)..t, ‖r s‖) := by
  let T := innerSelfAdjoint p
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
  let f1 : ℝ → ℂ := fun s => ⟪conjL2 4 (w (t - s)), r s⟫_ℂ
  let f2 : ℝ → ℂ := fun s => ⟪conjL2 4 (T.stoneU (t - s) ψ - w (t - s)), r s⟫_ℂ
  let f3 : ℝ → ℂ :=
    fun s => ⟪T.stoneU (s - t) (ψ - conjL2 4 ψ), r s⟫_ℂ
  have hmap_ts : Set.MapsTo (fun s : ℝ => t - s) (Set.uIcc 0 t) (Set.uIcc 0 t) := by
    intro s hs
    rw [Set.uIcc_of_le ht] at hs ⊢
    exact ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hw_rev_cont : ContinuousOn (fun s => w (t - s)) (Set.uIcc 0 t) :=
    hw_cont.comp (continuous_const.sub continuous_id).continuousOn hmap_ts
  have hc1 : ContinuousOn f1 (Set.uIcc 0 t) :=
    ((conjL2CLM 4).continuous.comp_continuousOn hw_rev_cont).inner hr_cont
  have hU_rev_cont : ContinuousOn (fun s => T.stoneU (t - s) ψ) (Set.uIcc 0 t) :=
    (((isStoneFlow_stoneU T).continuous ψ).comp
      (continuous_const.sub continuous_id)).continuousOn
  have hc2 : ContinuousOn f2 (Set.uIcc 0 t) :=
    ((conjL2CLM 4).continuous.comp_continuousOn (hU_rev_cont.sub hw_rev_cont)).inner hr_cont
  have hdiff_cont : ContinuousOn
      (fun s : ℝ => T.stoneU (s - t) (ψ - conjL2 4 ψ)) (Set.uIcc 0 t) :=
    (((isStoneFlow_stoneU T).continuous (ψ - conjL2 4 ψ)).comp
      (continuous_id.sub continuous_const)).continuousOn
  have hc3 : ContinuousOn f3 (Set.uIcc 0 t) := hdiff_cont.inner hr_cont
  have hconj_flow : ∀ s : ℝ,
      conjL2 4 (T.stoneU (t - s) ψ) = T.stoneU (s - t) (conjL2 4 ψ) := by
    intro s
    have happ : T.stoneU (t - s) ψ =
        conjL2 4 (T.stoneU (s - t) (conjL2 4 ψ)) := by
      simpa [conjTimeFlowCLM_apply, neg_sub] using
        congrArg (fun U : L2d 4 →L[ℂ] L2d 4 => U ψ) (innerHam_time_reversal p (t - s))
    rw [happ, conjL2_involutive]
  have hdecomp : ∀ s : ℝ, T.stoneU (s - t) ψ =
      conjL2 4 (T.stoneU (t - s) ψ) + T.stoneU (s - t) (ψ - conjL2 4 ψ) := by
    intro s
    rw [hconj_flow s]
    conv_lhs => rw [show ψ = conjL2 4 ψ + (ψ - conjL2 4 ψ) by abel]
    rw [map_add]
  have hfun_eq : (fun s => ⟪T.stoneU (s - t) ψ, r s⟫_ℂ) =
      fun s => f1 s + f2 s + f3 s := by
    funext s
    rw [hdecomp s, inner_add_left]
    have hsplitw : T.stoneU (t - s) ψ =
        w (t - s) + (T.stoneU (t - s) ψ - w (t - s)) := by abel
    rw [hsplitw, conjL2_add, inner_add_left]
  have hc23 : ContinuousOn (fun s => f2 s + f3 s) (Set.uIcc 0 t) := hc2.add hc3
  have hint_split : (∫ s in (0 : ℝ)..t, ⟪T.stoneU (s - t) ψ, r s⟫_ℂ) =
      (∫ s in (0 : ℝ)..t, f1 s) + (∫ s in (0 : ℝ)..t, f2 s) +
        (∫ s in (0 : ℝ)..t, f3 s) := by
    rw [hfun_eq]
    rw [show (fun s => f1 s + f2 s + f3 s) =
      fun s => f1 s + (f2 s + f3 s) by funext s; abel]
    rw [intervalIntegral.integral_add hc1.intervalIntegrable hc23.intervalIntegrable]
    rw [intervalIntegral.integral_add hc2.intervalIntegrable hc3.intervalIntegrable]
    abel
  have hf2_le : ‖∫ s in (0 : ℝ)..t, f2 s‖ ≤
      (∫ s in (0 : ℝ)..t,
        (‖ψ - w 0‖ + (∫ u in (0 : ℝ)..(t - s), ‖r u‖)) * ‖r s‖) := by
    let g : ℝ → ℝ := fun s =>
      (‖ψ - w 0‖ + (∫ u in (0 : ℝ)..(t - s), ‖r u‖)) * ‖r s‖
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
        ≤ ‖conjL2 4 (T.stoneU (t - s) ψ - w (t - s))‖ * ‖r s‖ :=
          norm_inner_le_norm _ _
      _ = ‖T.stoneU (t - s) ψ - w (t - s)‖ * ‖r s‖ := by rw [norm_conjL2]
      _ ≤ (‖ψ - w 0‖ + ∫ u in (0 : ℝ)..(t - s), ‖r u‖) * ‖r s‖ :=
          mul_le_mul_of_nonneg_right herr (norm_nonneg _)
  have hf3_le : ‖∫ s in (0 : ℝ)..t, f3 s‖ ≤ ε * (∫ s in (0 : ℝ)..t, ‖r s‖) := by
    have hnorm_diff : ‖ψ - conjL2 4 ψ‖ ≤ ε := by
      rw [norm_sub_rev]
      exact hψ
    have hg_cont : ContinuousOn (fun s : ℝ => ε * ‖r s‖) (Set.uIcc 0 t) :=
      continuousOn_const.mul (ContinuousOn.norm hr_cont)
    refine (intervalIntegral.norm_integral_le_of_norm_le (μ := MeasureTheory.volume) ht
      (Filter.Eventually.of_forall fun s _ => ?_) hg_cont.intervalIntegrable).trans ?_
    · calc ‖f3 s‖
          ≤ ‖T.stoneU (s - t) (ψ - conjL2 4 ψ)‖ * ‖r s‖ :=
            norm_inner_le_norm _ _
        _ = ‖ψ - conjL2 4 ψ‖ * ‖r s‖ := by rw [T.norm_stoneU_apply]
        _ ≤ ε * ‖r s‖ := mul_le_mul_of_nonneg_right hnorm_diff (norm_nonneg _)
    · rw [intervalIntegral.integral_const_mul]
  have hleak : ‖⟪ψ, T.stoneU t (ψ - w 0)⟫_ℂ‖ ≤ ‖ψ - w 0‖ * ‖ψ‖ := by
    calc ‖⟪ψ, T.stoneU t (ψ - w 0)⟫_ℂ‖
        ≤ ‖ψ‖ * ‖T.stoneU t (ψ - w 0)‖ := norm_inner_le_norm _ _
      _ = ‖ψ - w 0‖ * ‖ψ‖ := by rw [T.norm_stoneU_apply, mul_comm]
  calc
      ‖⟪ψ, T.stoneU t (ψ - w 0)⟫_ℂ -
          ∫ s in (0 : ℝ)..t, ⟪T.stoneU (s - t) ψ, r s⟫_ℂ‖
      ≤ ‖⟪ψ, T.stoneU t (ψ - w 0)⟫_ℂ‖ +
          ‖∫ s in (0 : ℝ)..t, ⟪T.stoneU (s - t) ψ, r s⟫_ℂ‖ :=
        norm_sub_le _ _
    _ ≤ ‖ψ - w 0‖ * ‖ψ‖ +
          (‖∫ s in (0 : ℝ)..t, f1 s‖ + ‖∫ s in (0 : ℝ)..t, f2 s‖ +
            ‖∫ s in (0 : ℝ)..t, f3 s‖) := by
        rw [hint_split]
        exact add_le_add hleak (by
          calc ‖((∫ s in (0 : ℝ)..t, f1 s) + (∫ s in (0 : ℝ)..t, f2 s)) +
                (∫ s in (0 : ℝ)..t, f3 s)‖
              ≤ ‖(∫ s in (0 : ℝ)..t, f1 s) + (∫ s in (0 : ℝ)..t, f2 s)‖ +
                  ‖(∫ s in (0 : ℝ)..t, f3 s)‖ := norm_add_le _ _
            _ ≤ (‖(∫ s in (0 : ℝ)..t, f1 s)‖ + ‖(∫ s in (0 : ℝ)..t, f2 s)‖) +
                  ‖(∫ s in (0 : ℝ)..t, f3 s)‖ :=
                add_le_add (norm_add_le _ _) le_rfl)
    _ = (‖ψ - w 0‖ * ‖ψ‖ + ‖(∫ s in (0 : ℝ)..t, f1 s)‖) +
          (‖(∫ s in (0 : ℝ)..t, f2 s)‖ + ‖(∫ s in (0 : ℝ)..t, f3 s)‖) := by
        ring
    _ ≤ (‖ψ - w 0‖ * ‖ψ‖ + ‖(∫ s in (0 : ℝ)..t, f1 s)‖) +
          ((∫ s in (0 : ℝ)..t,
            (‖ψ - w 0‖ + (∫ u in (0 : ℝ)..(t - s), ‖r u‖)) * ‖r s‖) +
            ε * (∫ s in (0 : ℝ)..t, ‖r s‖)) :=
        add_le_add le_rfl (add_le_add hf2_le hf3_le)
    _ = ‖ψ - w 0‖ * ‖ψ‖ + ‖(∫ s in (0 : ℝ)..t, f1 s)‖ +
          (∫ s in (0 : ℝ)..t,
            (‖ψ - w 0‖ + (∫ u in (0 : ℝ)..(t - s), ‖r u‖)) * ‖r s‖) +
          ε * (∫ s in (0 : ℝ)..t, ‖r s‖) := by
        ring

set_option maxHeartbeats 1000000 in
-- reason: the near-real two-path split adds a third continuous integral term,
-- so elaborating the final integral inequality needs more heartbeats than default.
/-- **Two-seed transition-amplitude Duhamel bound for near-real final seeds.**
If `‖conjL2 4 ψf - ψf‖ ≤ ε`, the time-reversal mismatch adds
`ε ∫₀ᵗ ‖ri s‖ ds` to the transition-amplitude charge. -/
theorem duhamel_transition_amplitude_bound_near (p : Parameters) {ψi ψf : L2d 4} {ε : ℝ}
    (hψf : ‖conjL2 4 ψf - ψf‖ ≤ ε)
    {t : ℝ} (ht : 0 ≤ t) {wi wi' ri : ℝ → L2d 4}
    (hwi_dom : ∀ s ∈ Set.uIcc 0 t, wi s ∈ (innerSelfAdjoint p).domain)
    (hwi_deriv : ∀ s ∈ Set.uIcc 0 t, HasDerivAt wi (wi' s) s)
    (hri_eq : ∀ s (hs : s ∈ Set.uIcc 0 t),
      ri s = wi' s + Complex.I • (innerSelfAdjoint p).op ⟨wi s, hwi_dom s hs⟩)
    (hri_cont : ContinuousOn ri (Set.uIcc 0 t))
    {wf wf' rf : ℝ → L2d 4}
    (hwf_dom : ∀ s ∈ Set.uIcc 0 t, wf s ∈ (innerSelfAdjoint p).domain)
    (hwf_deriv : ∀ s ∈ Set.uIcc 0 t, HasDerivAt wf (wf' s) s)
    (hrf_eq : ∀ s (hs : s ∈ Set.uIcc 0 t),
      rf s = wf' s + Complex.I • (innerSelfAdjoint p).op ⟨wf s, hwf_dom s hs⟩)
    (hrf_cont : ContinuousOn rf (Set.uIcc 0 t)) :
    ‖⟪ψf, (innerSelfAdjoint p).stoneU t ψi⟫_ℂ - ⟪ψf, wi t⟫_ℂ‖ ≤
      ‖ψi - wi 0‖ * ‖ψf‖ +
        ‖∫ s in (0 : ℝ)..t, ⟪conjL2 4 (wf (t - s)), ri s⟫_ℂ‖ +
        (∫ s in (0 : ℝ)..t,
          (‖ψf - wf 0‖ + (∫ u in (0 : ℝ)..(t - s), ‖rf u‖)) * ‖ri s‖) +
        ε * (∫ s in (0 : ℝ)..t, ‖ri s‖) := by
  let T := innerSelfAdjoint p
  have hwi_cont : ContinuousOn wi (Set.uIcc 0 t) := fun s hs =>
    (hwi_deriv s hs).continuousAt.continuousWithinAt
  have hwf_cont : ContinuousOn wf (Set.uIcc 0 t) := fun s hs =>
    (hwf_deriv s hs).continuousAt.continuousWithinAt
  have hid := duhamel_inner_eq_all T ht hwi_dom hwi_deriv hri_eq hri_cont ψf
  have hsplit_lhs : ⟪ψf, T.stoneU t ψi⟫_ℂ - ⟪ψf, wi t⟫_ℂ =
      ⟪ψf, T.stoneU t (ψi - wi 0)⟫_ℂ - (⟪ψf, wi t - T.stoneU t (wi 0)⟫_ℂ) := by
    rw [map_sub, inner_sub_right, inner_sub_right]
    ring
  rw [hsplit_lhs, hid]
  have hsub_icc : ∀ {s : ℝ}, s ∈ Set.uIcc 0 t → Set.uIcc 0 (t - s) ⊆ Set.uIcc 0 t := by
    intro s hs u hu
    rw [Set.uIcc_of_le ht] at hs ⊢
    rw [Set.uIcc_of_le (by linarith [hs.1, hs.2])] at hu
    exact ⟨hu.1, by linarith [hu.2, hs.1]⟩
  let f1 : ℝ → ℂ := fun s => ⟪conjL2 4 (wf (t - s)), ri s⟫_ℂ
  let f2 : ℝ → ℂ := fun s => ⟪conjL2 4 (T.stoneU (t - s) ψf - wf (t - s)), ri s⟫_ℂ
  let f3 : ℝ → ℂ :=
    fun s => ⟪T.stoneU (s - t) (ψf - conjL2 4 ψf), ri s⟫_ℂ
  have hmap_ts : Set.MapsTo (fun s : ℝ => t - s) (Set.uIcc 0 t) (Set.uIcc 0 t) := by
    intro s hs
    rw [Set.uIcc_of_le ht] at hs ⊢
    exact ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hwf_rev_cont : ContinuousOn (fun s => wf (t - s)) (Set.uIcc 0 t) :=
    hwf_cont.comp (continuous_const.sub continuous_id).continuousOn hmap_ts
  have hc1 : ContinuousOn f1 (Set.uIcc 0 t) :=
    ((conjL2CLM 4).continuous.comp_continuousOn hwf_rev_cont).inner hri_cont
  have hU_rev_cont : ContinuousOn (fun s => T.stoneU (t - s) ψf) (Set.uIcc 0 t) :=
    (((isStoneFlow_stoneU T).continuous ψf).comp
      (continuous_const.sub continuous_id)).continuousOn
  have hc2 : ContinuousOn f2 (Set.uIcc 0 t) :=
    ((conjL2CLM 4).continuous.comp_continuousOn (hU_rev_cont.sub hwf_rev_cont)).inner hri_cont
  have hdiff_cont : ContinuousOn
      (fun s : ℝ => T.stoneU (s - t) (ψf - conjL2 4 ψf)) (Set.uIcc 0 t) :=
    (((isStoneFlow_stoneU T).continuous (ψf - conjL2 4 ψf)).comp
      (continuous_id.sub continuous_const)).continuousOn
  have hc3 : ContinuousOn f3 (Set.uIcc 0 t) := hdiff_cont.inner hri_cont
  have hconj_flow : ∀ s : ℝ,
      conjL2 4 (T.stoneU (t - s) ψf) = T.stoneU (s - t) (conjL2 4 ψf) := by
    intro s
    have happ : T.stoneU (t - s) ψf =
        conjL2 4 (T.stoneU (s - t) (conjL2 4 ψf)) := by
      simpa [conjTimeFlowCLM_apply, neg_sub] using
        congrArg (fun U : L2d 4 →L[ℂ] L2d 4 => U ψf)
          (innerHam_time_reversal p (t - s))
    rw [happ, conjL2_involutive]
  have hdecomp : ∀ s : ℝ, T.stoneU (s - t) ψf =
      conjL2 4 (T.stoneU (t - s) ψf) + T.stoneU (s - t) (ψf - conjL2 4 ψf) := by
    intro s
    rw [hconj_flow s]
    conv_lhs => rw [show ψf = conjL2 4 ψf + (ψf - conjL2 4 ψf) by abel]
    rw [map_add]
  have hfun_eq : (fun s => ⟪T.stoneU (s - t) ψf, ri s⟫_ℂ) =
      fun s => f1 s + f2 s + f3 s := by
    funext s
    rw [hdecomp s, inner_add_left]
    have hsplitw : T.stoneU (t - s) ψf =
        wf (t - s) + (T.stoneU (t - s) ψf - wf (t - s)) := by abel
    rw [hsplitw, conjL2_add, inner_add_left]
  have hc23 : ContinuousOn (fun s => f2 s + f3 s) (Set.uIcc 0 t) := hc2.add hc3
  have hint_split : (∫ s in (0 : ℝ)..t, ⟪T.stoneU (s - t) ψf, ri s⟫_ℂ) =
      (∫ s in (0 : ℝ)..t, f1 s) + (∫ s in (0 : ℝ)..t, f2 s) +
        (∫ s in (0 : ℝ)..t, f3 s) := by
    rw [hfun_eq]
    rw [show (fun s => f1 s + f2 s + f3 s) =
      fun s => f1 s + (f2 s + f3 s) by funext s; abel]
    rw [intervalIntegral.integral_add hc1.intervalIntegrable hc23.intervalIntegrable]
    rw [intervalIntegral.integral_add hc2.intervalIntegrable hc3.intervalIntegrable]
    abel
  have hf2_le : ‖∫ s in (0 : ℝ)..t, f2 s‖ ≤
      (∫ s in (0 : ℝ)..t,
        (‖ψf - wf 0‖ + (∫ u in (0 : ℝ)..(t - s), ‖rf u‖)) * ‖ri s‖) := by
    let g : ℝ → ℝ := fun s =>
      (‖ψf - wf 0‖ + (∫ u in (0 : ℝ)..(t - s), ‖rf u‖)) * ‖ri s‖
    have hI_cont : ContinuousOn (fun x => ∫ u in (0 : ℝ)..x, ‖rf u‖) (Set.uIcc 0 t) :=
      intervalIntegral.continuousOn_primitive_interval (a := 0) (b := t)
        (ContinuousOn.norm hrf_cont).integrableOn_uIcc
    have hg_cont : ContinuousOn g (Set.uIcc 0 t) := by
      have hcI : ContinuousOn (fun s => ∫ u in (0 : ℝ)..(t - s), ‖rf u‖) (Set.uIcc 0 t) :=
        hI_cont.comp (continuous_const.sub continuous_id).continuousOn hmap_ts
      exact (continuousOn_const.add hcI).mul (ContinuousOn.norm hri_cont)
    refine intervalIntegral.norm_integral_le_of_norm_le (μ := MeasureTheory.volume) ht
      (Filter.Eventually.of_forall fun s hs => ?_) hg_cont.intervalIntegrable
    have hts_nonneg : 0 ≤ t - s := by linarith [hs.2]
    have hs_u : s ∈ Set.uIcc 0 t := Set.uIcc_of_le ht ▸ Set.Ioc_subset_Icc_self hs
    have hsub := hsub_icc hs_u
    have herr := duhamel_state_error_bound T hts_nonneg
      (fun u hu => hwf_dom u (hsub hu)) (fun u hu => hwf_deriv u (hsub hu))
      (fun u hu => hrf_eq u (hsub hu)) (hrf_cont.mono hsub) ψf
    calc ‖f2 s‖
        ≤ ‖conjL2 4 (T.stoneU (t - s) ψf - wf (t - s))‖ * ‖ri s‖ :=
          norm_inner_le_norm _ _
      _ = ‖T.stoneU (t - s) ψf - wf (t - s)‖ * ‖ri s‖ := by rw [norm_conjL2]
      _ ≤ (‖ψf - wf 0‖ + ∫ u in (0 : ℝ)..(t - s), ‖rf u‖) * ‖ri s‖ :=
          mul_le_mul_of_nonneg_right herr (norm_nonneg _)
  have hf3_le : ‖∫ s in (0 : ℝ)..t, f3 s‖ ≤ ε * (∫ s in (0 : ℝ)..t, ‖ri s‖) := by
    have hnorm_diff : ‖ψf - conjL2 4 ψf‖ ≤ ε := by
      rw [norm_sub_rev]
      exact hψf
    have hg_cont : ContinuousOn (fun s : ℝ => ε * ‖ri s‖) (Set.uIcc 0 t) :=
      continuousOn_const.mul (ContinuousOn.norm hri_cont)
    refine (intervalIntegral.norm_integral_le_of_norm_le (μ := MeasureTheory.volume) ht
      (Filter.Eventually.of_forall fun s _ => ?_) hg_cont.intervalIntegrable).trans ?_
    · calc ‖f3 s‖
          ≤ ‖T.stoneU (s - t) (ψf - conjL2 4 ψf)‖ * ‖ri s‖ :=
            norm_inner_le_norm _ _
        _ = ‖ψf - conjL2 4 ψf‖ * ‖ri s‖ := by rw [T.norm_stoneU_apply]
        _ ≤ ε * ‖ri s‖ := mul_le_mul_of_nonneg_right hnorm_diff (norm_nonneg _)
    · rw [intervalIntegral.integral_const_mul]
  have hleak : ‖⟪ψf, T.stoneU t (ψi - wi 0)⟫_ℂ‖ ≤ ‖ψi - wi 0‖ * ‖ψf‖ := by
    calc ‖⟪ψf, T.stoneU t (ψi - wi 0)⟫_ℂ‖
        ≤ ‖ψf‖ * ‖T.stoneU t (ψi - wi 0)‖ := norm_inner_le_norm _ _
      _ = ‖ψf‖ * ‖ψi - wi 0‖ := by rw [T.norm_stoneU_apply]
      _ = ‖ψi - wi 0‖ * ‖ψf‖ := mul_comm _ _
  calc
      ‖⟪ψf, T.stoneU t (ψi - wi 0)⟫_ℂ -
          ∫ s in (0 : ℝ)..t, ⟪T.stoneU (s - t) ψf, ri s⟫_ℂ‖
      ≤ ‖⟪ψf, T.stoneU t (ψi - wi 0)⟫_ℂ‖ +
          ‖∫ s in (0 : ℝ)..t, ⟪T.stoneU (s - t) ψf, ri s⟫_ℂ‖ :=
        norm_sub_le _ _
    _ ≤ ‖ψi - wi 0‖ * ‖ψf‖ +
          (‖∫ s in (0 : ℝ)..t, f1 s‖ + ‖∫ s in (0 : ℝ)..t, f2 s‖ +
            ‖∫ s in (0 : ℝ)..t, f3 s‖) := by
        rw [hint_split]
        exact add_le_add hleak (by
          calc ‖((∫ s in (0 : ℝ)..t, f1 s) + (∫ s in (0 : ℝ)..t, f2 s)) +
                (∫ s in (0 : ℝ)..t, f3 s)‖
              ≤ ‖(∫ s in (0 : ℝ)..t, f1 s) + (∫ s in (0 : ℝ)..t, f2 s)‖ +
                  ‖(∫ s in (0 : ℝ)..t, f3 s)‖ := norm_add_le _ _
            _ ≤ (‖(∫ s in (0 : ℝ)..t, f1 s)‖ + ‖(∫ s in (0 : ℝ)..t, f2 s)‖) +
                  ‖(∫ s in (0 : ℝ)..t, f3 s)‖ :=
                add_le_add (norm_add_le _ _) le_rfl)
    _ = (‖ψi - wi 0‖ * ‖ψf‖ + ‖(∫ s in (0 : ℝ)..t, f1 s)‖) +
          (‖(∫ s in (0 : ℝ)..t, f2 s)‖ + ‖(∫ s in (0 : ℝ)..t, f3 s)‖) := by
        ring
    _ ≤ (‖ψi - wi 0‖ * ‖ψf‖ + ‖(∫ s in (0 : ℝ)..t, f1 s)‖) +
          ((∫ s in (0 : ℝ)..t,
            (‖ψf - wf 0‖ + (∫ u in (0 : ℝ)..(t - s), ‖rf u‖)) * ‖ri s‖) +
            ε * (∫ s in (0 : ℝ)..t, ‖ri s‖)) :=
        add_le_add le_rfl (add_le_add hf2_le hf3_le)
    _ = ‖ψi - wi 0‖ * ‖ψf‖ + ‖(∫ s in (0 : ℝ)..t, f1 s)‖ +
          (∫ s in (0 : ℝ)..t,
            (‖ψf - wf 0‖ + (∫ u in (0 : ℝ)..(t - s), ‖rf u‖)) * ‖ri s‖) +
          ε * (∫ s in (0 : ℝ)..t, ‖ri s‖) := by
        ring

/-- **Return-probability error from amplitude error**: `||a|² - |b|²| ≤ 2|a - b| + |a - b|²`
whenever `‖a‖ ≤ 1`. -/
theorem return_prob_error_of_amplitude_error {a b : ℂ} (ha : ‖a‖ ≤ 1) :
    |‖a‖ ^ 2 - ‖b‖ ^ 2| ≤ 2 * ‖a - b‖ + ‖a - b‖ ^ 2 := by
  have hba : ‖b‖ - ‖a‖ ≤ ‖a - b‖ := by
    calc ‖b‖ - ‖a‖ ≤ ‖b - a‖ := norm_sub_norm_le b a
      _ = ‖a - b‖ := norm_sub_rev b a
  have hab : ‖a‖ - ‖b‖ ≤ ‖a - b‖ := norm_sub_norm_le a b
  have hsum : ‖a‖ + ‖b‖ ≤ 2 + ‖a - b‖ := by linarith
  have hdiff : |‖a‖ - ‖b‖| ≤ ‖a - b‖ := abs_norm_sub_norm_le a b
  have hprod : |‖a‖ ^ 2 - ‖b‖ ^ 2| = |‖a‖ - ‖b‖| * (‖a‖ + ‖b‖) := by
    rw [sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg a) (norm_nonneg b)), mul_comm]
  rw [hprod]
  calc |‖a‖ - ‖b‖| * (‖a‖ + ‖b‖)
      ≤ ‖a - b‖ * (2 + ‖a - b‖) :=
        mul_le_mul hdiff hsum (add_nonneg (norm_nonneg a) (norm_nonneg b)) (norm_nonneg _)
    _ = 2 * ‖a - b‖ + ‖a - b‖ ^ 2 := by ring

/-- **Orthogonality-defect norm-squared bound**: if `‖V∗ V - 1‖ ≤ δ`, then
`|‖V c‖² - ‖c‖²| ≤ δ · ‖c‖²`. -/
theorem norm_sq_sub_of_orthogonality_defect {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (V : E →L[ℂ] F) {δ : ℝ} (hδ : ‖V.adjoint.comp V - 1‖ ≤ δ) (c : E) :
    |‖V c‖ ^ 2 - ‖c‖ ^ 2| ≤ δ * ‖c‖ ^ 2 := by
  have hinner : (‖V c‖ ^ 2 - ‖c‖ ^ 2 : ℝ) = (⟪c, (V.adjoint.comp V - 1) c⟫_ℂ).re := by
    have hVc : (‖V c‖ ^ 2 : ℝ) = (⟪V c, V c⟫_ℂ).re := by
      have h := inner_self_eq_norm_sq (𝕜 := ℂ) (x := V c)
      simpa using h.symm
    have hc : (‖c‖ ^ 2 : ℝ) = (⟪c, c⟫_ℂ).re := by
      have h := inner_self_eq_norm_sq (𝕜 := ℂ) (x := c)
      simpa using h.symm
    have hadj : ⟪c, V.adjoint (V c)⟫_ℂ = ⟪V c, V c⟫_ℂ :=
      ContinuousLinearMap.adjoint_inner_right V c (V c)
    rw [hVc, hc]
    simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.one_apply, inner_sub_right, Complex.sub_re, hadj]
  have hre : |Complex.re ⟪c, (V.adjoint.comp V - 1) c⟫_ℂ| ≤
      ‖⟪c, (V.adjoint.comp V - 1) c⟫_ℂ‖ :=
    Complex.abs_re_le_norm _
  rw [hinner]
  calc |Complex.re ⟪c, (V.adjoint.comp V - 1) c⟫_ℂ|
      ≤ ‖⟪c, (V.adjoint.comp V - 1) c⟫_ℂ‖ := hre
    _ ≤ ‖c‖ * ‖(V.adjoint.comp V - 1) c‖ := norm_inner_le_norm _ _
    _ ≤ ‖c‖ * (‖V.adjoint.comp V - 1‖ * ‖c‖) :=
        mul_le_mul_of_nonneg_left ((V.adjoint.comp V - 1).le_opNorm c) (norm_nonneg _)
    _ ≤ ‖c‖ * (δ * ‖c‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hδ (norm_nonneg _)) (norm_nonneg _)
    _ = δ * ‖c‖ ^ 2 := by ring

/-- **Multi-step restarted Duhamel state error accumulation**: chaining one-step Duhamel bounds of
step `Δt` over `K` restarts accumulates errors additively by unitarity of `T.stoneU`. -/
theorem restarted_duhamel_state_error_bound {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : UnboundedSelfAdjoint H) (Δt : ℝ) (ψ : ℕ → H) (ε : ℕ → ℝ) (K : ℕ)
    (hstep : ∀ k < K, ‖T.stoneU Δt (ψ k) - ψ (k + 1)‖ ≤ ε k) :
    ‖T.stoneU ((K : ℝ) * Δt) (ψ 0) - ψ K‖ ≤ ∑ k ∈ Finset.range K, ε k := by
  induction K with
  | zero => simp [T.stoneU_zero]
  | succ K ih =>
      have hK : ∀ k < K, ‖T.stoneU Δt (ψ k) - ψ (k + 1)‖ ≤ ε k := fun k hk =>
        hstep k (Nat.lt_succ_of_lt hk)
      have hadd : (((K + 1 : ℕ) : ℝ) * Δt) = Δt + (K : ℝ) * Δt := by
        push_cast
        ring
      have hsplit : T.stoneU (((K + 1 : ℕ) : ℝ) * Δt) (ψ 0) - ψ (K + 1) =
          T.stoneU Δt (T.stoneU ((K : ℝ) * Δt) (ψ 0) - ψ K) +
            (T.stoneU Δt (ψ K) - ψ (K + 1)) := by
        rw [hadd, T.stoneU_add, ContinuousLinearMap.mul_apply, map_sub]
        abel
      rw [hsplit, Finset.sum_range_succ]
      calc ‖T.stoneU Δt (T.stoneU ((K : ℝ) * Δt) (ψ 0) - ψ K) +
              (T.stoneU Δt (ψ K) - ψ (K + 1))‖
          ≤ ‖T.stoneU Δt (T.stoneU ((K : ℝ) * Δt) (ψ 0) - ψ K)‖ +
              ‖T.stoneU Δt (ψ K) - ψ (K + 1)‖ := norm_add_le _ _
        _ = ‖T.stoneU ((K : ℝ) * Δt) (ψ 0) - ψ K‖ +
              ‖T.stoneU Δt (ψ K) - ψ (K + 1)‖ := by rw [T.norm_stoneU_apply]
        _ ≤ (∑ k ∈ Finset.range K, ε k) + ε K := add_le_add (ih hK) (hstep K (Nat.lt_succ_self K))

end Duhamel

end
end BookProof.Phi4
