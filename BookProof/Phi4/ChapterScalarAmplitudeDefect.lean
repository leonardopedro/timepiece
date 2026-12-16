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
open scoped InnerProductSpace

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
open scoped InnerProductSpace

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

end
end BookProof.Phi4
