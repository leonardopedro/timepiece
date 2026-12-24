import Mathlib
import BookProof.Toolbox.ChapterFriedrichsCanonical
import BookProof.Toolbox.ChapterFarisLavineCore
import BookProof.ChapterSelfAdjointCoreEsa

/-!
# Kato–Rellich form-domain stability for form-relative perturbations

`PolymerFriedrichs.formDomain_polymerOp_eq` proves that a *bounded* symmetric perturbation does not
move the form domain.  This module extends the statement to a perturbation that is only bounded
*relative to the form*, which is the hypothesis of the KLMN theorem:

`|⟪x, B x⟫| ≤ a · ⟪x, P x⟫ + b ‖x‖²`,   `a < 1`.

The relative bound is exactly what makes the two form norms comparable.  With `Q = P + B + c` and
the shift chosen to keep the form positive (`b ≤ c`):

* `relOp` — the perturbed core as a `PosSymOp` on the domain of `P`: symmetric, and positive because
  `⟪Qx, x⟫ ≥ (1 − a)⟪Px, x⟫ + (c − b)‖x‖²`;
* `relFormNorm_sq` — `‖x‖²_Q = ‖x‖²_P + Re ⟪x, B x⟫ + c‖x‖²`;
* `relFormNorm_le`, `relFormNorm_ge` — `√(1 − a)‖x‖_P ≤ ‖x‖_Q ≤ √(1 + a + b + c)‖x‖_P`;
* `relFormDomain_le`, `relFormDomain_ge`, `relFormDomain_eq` — the identity map of the common
  carrier extends to the form completions, so `Q(Q) = Q(P)`.

## The KLMN self-adjoint realization

The KLMN theorem has two halves.  The **form-domain half** is `relFormDomain_eq`: the perturbed form
is closed on the free form domain `Q(P)` with explicit constants.  The **self-adjoint half** is
§"The KLMN self-adjoint realization": the perturbed core `P + B + c` is a `PosSymOp`, so its
Friedrichs extension is a positive self-adjoint operator, and because `Q(P + B + c) = Q(P)`
(`relFormDomain_eq`) that realization is the form sum — the *unique* self-adjoint extension of the
perturbed core whose domain lies in the free form domain (`relOp_friedrichs_unique`).  Once the form
domain is known not to move, this is the classical KLMN conclusion, and it is exactly Friedrichs
applied to the perturbed core.

## The closedness input, at a real spectral point

The shift range `range (1 + T)` of a positive symmetric operator `T` is dense precisely when `T` has
trivial deficiency at `−1` (`deficiencyTrivialAt_neg_one_of_positive_esa`,
`dense_range_add_one_of_positive_esa`).  Positivity is what makes this work: the graph-limit
approximants have nonnegative quadratic form, so a nonzero vector orthogonal to the shift range
would force `−‖w‖² ≥ 0`.  Consequently the shift range is dense as soon as `T` is essentially
self-adjoint — the closedness input of the form sum, and the hypothesis under which the polymer
resolvent identification is made unconditional in scale.

## Boundary

The hypothesis is a **form** relative bound, not an operator relative bound
`‖B x‖ ≤ a‖P x‖ + b‖x‖`.  The operator form does not imply the form bound: `‖P x‖‖x‖` is not
controlled by the form norm `(‖x‖² + ⟪P x, x⟫)^{1/2}` (spectral mass can sit at large `λ` with
small average energy), so the form-domain comparison cannot be derived from it by these means.

What is *not* claimed is essential self-adjointness of the perturbed core on `P.dom`.  That is
strictly stronger than the KLMN conclusion and is false in general: with `B = 0` (so `a = b = 0`)
and `P` the minimal `−d²` on an interval, `P.dom` carries a two-dimensional deficiency space even
though `P` has a positive self-adjoint (Friedrichs) realization.  KLMN supplies the form sum, not a
core.
-/

namespace BookProof.OSReconstruction

open BookProof.FriedrichsExtension BookProof.FriedrichsExtension.FormDom
open BookProof.FriedrichsCanonical BookProof.FarisLavine BookProof.YangMillsFriedrichs

noncomputable section

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-- **A form-relative perturbation of `P`**: a symmetric operator `B` on the domain of `P` whose
quadratic form is bounded by `a` times the form of `P` plus `b` times the ambient norm squared,
with relative bound `a < 1`. -/
structure FormRelativePerturbation (P : PosSymOp F) where
  /-- the perturbation, as a linear map on the domain of `P`. -/
  B : P.dom →ₗ[ℂ] F
  /-- the relative bound. -/
  a : ℝ
  /-- the additive constant in the relative bound. -/
  b : ℝ
  ha : 0 ≤ a
  ha1 : a < 1
  hb : 0 ≤ b
  /-- the form relative bound. -/
  bound : ∀ x : P.dom,
    |(inner ℂ (x : F) (B x) : ℂ).re| ≤ a * quadForm P.op x + b * ‖(x : F)‖ ^ 2
  /-- symmetry of the perturbation. -/
  sym : ∀ x y : P.dom, (inner ℂ (B x) (y : F) : ℂ) = inner ℂ (x : F) (B y)

/-- The perturbed core operator `P + B + c`. -/
def relOpMap (P : PosSymOp F) (K : FormRelativePerturbation P) (c : ℝ) (x : P.dom) : F :=
  P.op x + K.B x + (c : ℂ) • (x : F)

/-- The perturbed core as a linear map on the domain of `P`. -/
def relOpLinearMap (P : PosSymOp F) (K : FormRelativePerturbation P) (c : ℝ) : P.dom →ₗ[ℂ] F where
  toFun := relOpMap P K c
  map_add' := by
    intro x y
    simp only [relOpMap, AddMemClass.coe_add, map_add, smul_add]
    abel
  map_smul' := by
    intro r x
    simp only [relOpMap, SetLike.val_smul, map_smul, smul_add, RingHom.id_apply]
    rw [smul_comm (c : ℂ) r (x : F)]

@[simp] theorem relOpLinearMap_apply (P : PosSymOp F) (K : FormRelativePerturbation P) (c : ℝ)
    (x : P.dom) : relOpLinearMap P K c x = relOpMap P K c x := rfl

theorem relOpMap_sym (P : PosSymOp F) (K : FormRelativePerturbation P) (c : ℝ)
    (x y : P.dom) :
    (inner ℂ (relOpMap P K c x) (y : F) : ℂ) = inner ℂ (x : F) (relOpMap P K c y) := by
  simp only [relOpMap, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    Complex.conj_ofReal]
  rw [P.sym x y, K.sym x y]

/-- **The core form of the relative perturbation is the free form plus the perturbation form and
the shift.** -/
theorem relOpMap_quadForm (P : PosSymOp F) (K : FormRelativePerturbation P) (c : ℝ)
    (x : P.dom) :
    quadForm (relOpLinearMap P K c) x
      = quadForm P.op x + (inner ℂ (x : F) (K.B x) : ℂ).re + c * ‖(x : F)‖ ^ 2 := by
  simp only [quadForm, relOpLinearMap_apply, relOpMap, inner_add_right, inner_smul_right,
    Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rw [re_inner_self]

/-- **A form-relative perturbation with bound below one keeps the core form positive**, once the
shift dominates the additive constant. -/
theorem relOpMap_quadForm_nonneg (P : PosSymOp F) (K : FormRelativePerturbation P) (c : ℝ)
    (hc : K.b ≤ c) (x : P.dom) : 0 ≤ quadForm (relOpLinearMap P K c) x := by
  rw [relOpMap_quadForm]
  have h := K.bound x
  have hl := (abs_le.mp h).1
  have hP : 0 ≤ quadForm P.op x := P.pos x
  have h1 : 0 ≤ (1 - K.a) * quadForm P.op x := mul_nonneg (by linarith [K.ha1]) hP
  have h2 : 0 ≤ (c - K.b) * ‖(x : F)‖ ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
  nlinarith

/-- **The relatively perturbed core as a `PosSymOp`** on the domain of `P`. -/
def relOp (P : PosSymOp F) (K : FormRelativePerturbation P) (c : ℝ)
    (hc : K.b ≤ c) : PosSymOp F where
  dom := P.dom
  op := relOpLinearMap P K c
  sym := relOpMap_sym P K c
  pos := relOpMap_quadForm_nonneg P K c hc

section FormNorm

variable [CompleteSpace F]

omit [CompleteSpace F] in
/-- **The form norms of the free and relatively perturbed cores.** -/
theorem relFormNorm_sq (P : PosSymOp F) (K : FormRelativePerturbation P) (c : ℝ)
    (hc : K.b ≤ c) (y : P.dom) :
    ‖(show FormDom (relOp P K c hc) from y)‖ ^ 2
      = ‖(show FormDom P from y)‖ ^ 2
        + (inner ℂ (y : F) (K.B y) : ℂ).re + c * ‖(y : F)‖ ^ 2 := by
  let xQ : FormDom (relOp P K c hc) := y
  let xP : FormDom P := y
  have hQ := FormDom.norm_sq_eq (P := relOp P K c hc) xQ
  have hP := FormDom.norm_sq_eq (P := P) xP
  have hamb : FormDom.toAmbient xQ = (y : F) := rfl
  have hambP : FormDom.toAmbient xP = (y : F) := rfl
  have hQop : ((relOp P K c hc).op (FormDom.toDom xQ) : F)
      = P.op (FormDom.toDom xP) + K.B y + (c : ℂ) • (y : F) := rfl
  change ‖xQ‖ ^ 2 = ‖xP‖ ^ 2 + (inner ℂ (y : F) (K.B y) : ℂ).re + c * ‖(y : F)‖ ^ 2
  rw [hQ, hP, hQop, hamb, hambP]
  simp only [inner_add_right, inner_smul_right, Complex.add_re, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rw [re_inner_self]
  ring

omit [CompleteSpace F] in
/-- **The relative bound makes the perturbed form norm dominate the free one**, with constant
`√(1 - a)`. -/
theorem relFormNorm_le (P : PosSymOp F) (K : FormRelativePerturbation P) (c : ℝ)
    (hc : K.b ≤ c) (y : P.dom) :
    Real.sqrt (1 - K.a) * ‖(show FormDom P from y)‖
      ≤ ‖(show FormDom (relOp P K c hc) from y)‖ := by
  have hQ := relFormNorm_sq P K c hc y
  have hb := K.bound y
  have hl := (abs_le.mp hb).1
  have hP : 0 ≤ quadForm P.op y := P.pos y
  have hsq : (1 - K.a) * ‖(show FormDom P from y)‖ ^ 2
      ≤ ‖(show FormDom (relOp P K c hc) from y)‖ ^ 2 := by
    rw [hQ]
    have hP' : ‖(show FormDom P from y)‖ ^ 2
        = ‖(y : F)‖ ^ 2 + quadForm P.op y := FormDom.norm_sq_eq (P := P) (show FormDom P from y)
    rw [hP']
    have hc0 : 0 ≤ c * ‖(y : F)‖ ^ 2 := mul_nonneg (le_trans K.hb hc) (sq_nonneg _)
    nlinarith [K.ha, K.hb, sq_nonneg ‖(y : F)‖, hP, hl, hc0]
  have hK : 0 ≤ 1 - K.a := by linarith [K.ha1]
  calc Real.sqrt (1 - K.a) * ‖(show FormDom P from y)‖
      = Real.sqrt ((1 - K.a) * ‖(show FormDom P from y)‖ ^ 2) := by
        rw [Real.sqrt_mul hK, Real.sqrt_sq (norm_nonneg _)]
    _ ≤ Real.sqrt (‖(show FormDom (relOp P K c hc) from y)‖ ^ 2) := Real.sqrt_le_sqrt hsq
    _ = ‖(show FormDom (relOp P K c hc) from y)‖ := Real.sqrt_sq (norm_nonneg _)

omit [CompleteSpace F] in
/-- **The perturbed form norm is bounded by the free one**, with constant `√(1 + a + b + c)`. -/
theorem relFormNorm_ge (P : PosSymOp F) (K : FormRelativePerturbation P) (c : ℝ)
    (hc : K.b ≤ c) (y : P.dom) :
    ‖(show FormDom (relOp P K c hc) from y)‖
      ≤ Real.sqrt (1 + K.a + K.b + c) * ‖(show FormDom P from y)‖ := by
  have hQ := relFormNorm_sq P K c hc y
  have hb := K.bound y
  have hu := (abs_le.mp hb).2
  have hP' : ‖(show FormDom P from y)‖ ^ 2
      = ‖(y : F)‖ ^ 2 + quadForm P.op y := FormDom.norm_sq_eq (P := P) (show FormDom P from y)
  have hK : 0 ≤ 1 + K.a + K.b + c := by
    have : 0 ≤ c := le_trans K.hb hc
    linarith [K.ha, K.hb]
  have hsq : ‖(show FormDom (relOp P K c hc) from y)‖ ^ 2
      ≤ (1 + K.a + K.b + c) * ‖(show FormDom P from y)‖ ^ 2 := by
    rw [hQ, hP']
    have hq : 0 ≤ quadForm P.op y := P.pos y
    nlinarith [K.ha, K.hb, sq_nonneg ‖(y : F)‖, hq, hu]
  calc ‖(show FormDom (relOp P K c hc) from y)‖
      = Real.sqrt (‖(show FormDom (relOp P K c hc) from y)‖ ^ 2) :=
        (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt ((1 + K.a + K.b + c) * ‖(show FormDom P from y)‖ ^ 2) := Real.sqrt_le_sqrt hsq
    _ = Real.sqrt (1 + K.a + K.b + c) * ‖(show FormDom P from y)‖ := by
        rw [Real.sqrt_mul hK, Real.sqrt_sq (norm_nonneg _)]

/-- **The relatively perturbed form domain sits inside the free one.**  The identity map of the
common carrier is continuous for the two form norms, so it carries the perturbed form completion
into the free one, and the two embeddings agree on the dense domain vectors. -/
theorem relFormDomain_le (P : PosSymOp F) (K : FormRelativePerturbation P) (c : ℝ)
    (hc : K.b ≤ c) : formDomain (relOp P K c hc) ≤ formDomain P := by
  intro v hv
  obtain ⟨k, rfl⟩ := hv
  let L : FormDom (relOp P K c hc) →ₗ[ℂ] FormDom P :=
    { toFun := fun x => x
      map_add' := fun x y => rfl
      map_smul' := fun r x => rfl }
  let idCLM : FormDom (relOp P K c hc) →L[ℂ] FormDom P :=
    L.mkContinuous (Real.sqrt (1 - K.a))⁻¹ (fun x => by
      have h := relFormNorm_le P K c hc (y := x)
      have hK : 0 < Real.sqrt (1 - K.a) := Real.sqrt_pos.mpr (by linarith [K.ha1])
      have hgoal : ‖(show FormDom P from x)‖
          ≤ (Real.sqrt (1 - K.a))⁻¹ * ‖(show FormDom (relOp P K c hc) from x)‖ := by
        rw [inv_mul_eq_div, le_div_iff₀ hK, mul_comm]
        simpa using h
      simpa using hgoal)
  let f : FormDom (relOp P K c hc) →L[ℂ] FormSpace P :=
    (UniformSpace.Completion.toComplL (𝕜 := ℂ) (E := FormDom P)).comp idCLM
  let T : FormSpace (relOp P K c hc) →L[ℂ] FormSpace P :=
    f.extend UniformSpace.Completion.toComplL
  refine ⟨T k, ?_⟩
  have hfun : (fun k : FormSpace (relOp P K c hc) => formExt P (T k))
      = fun k => formExt (relOp P K c hc) k := by
    refine Continuous.ext_on (denseRange_toComplL (relOp P K c hc))
      (by fun_prop) (by fun_prop) ?_
    rintro _ ⟨x, rfl⟩
    have hT : T (UniformSpace.Completion.toComplL x)
        = UniformSpace.Completion.toComplL (idCLM x) :=
      ContinuousLinearMap.extend_eq f (denseRange_toComplL (relOp P K c hc))
        (isUniformInducing_toComplL (relOp P K c hc)) x
    dsimp only
    rw [hT]
    simp only [UniformSpace.Completion.coe_toComplL, formExt_coe]
    rfl
  exact congrFun hfun k

/-- **The free form domain sits inside the relatively perturbed one**, with the other constant. -/
theorem relFormDomain_ge (P : PosSymOp F) (K : FormRelativePerturbation P) (c : ℝ)
    (hc : K.b ≤ c) : formDomain P ≤ formDomain (relOp P K c hc) := by
  intro v hv
  obtain ⟨k, rfl⟩ := hv
  let L : FormDom P →ₗ[ℂ] FormDom (relOp P K c hc) :=
    { toFun := fun x => x
      map_add' := fun x y => rfl
      map_smul' := fun r x => rfl }
  let idCLM : FormDom P →L[ℂ] FormDom (relOp P K c hc) :=
    L.mkContinuous (Real.sqrt (1 + K.a + K.b + c)) (fun x => by
      simpa using relFormNorm_ge P K c hc (y := x))
  let f : FormDom P →L[ℂ] FormSpace (relOp P K c hc) :=
    (UniformSpace.Completion.toComplL (𝕜 := ℂ)
      (E := FormDom (relOp P K c hc))).comp idCLM
  let T : FormSpace P →L[ℂ] FormSpace (relOp P K c hc) :=
    f.extend UniformSpace.Completion.toComplL
  refine ⟨T k, ?_⟩
  have hfun : (fun k : FormSpace P => formExt (relOp P K c hc) (T k))
      = fun k => formExt P k := by
    refine Continuous.ext_on (denseRange_toComplL P) (by fun_prop) (by fun_prop) ?_
    rintro _ ⟨x, rfl⟩
    have hT : T (UniformSpace.Completion.toComplL x)
        = UniformSpace.Completion.toComplL (idCLM x) :=
      ContinuousLinearMap.extend_eq f (denseRange_toComplL P) (isUniformInducing_toComplL P) x
    dsimp only
    rw [hT]
    simp only [UniformSpace.Completion.coe_toComplL, formExt_coe]
    rfl
  exact congrFun hfun k

/-- **Kato–Rellich form-domain stability for a form-relative perturbation with bound below one**:
the perturbed form domain is the free one, `Q(Q) = Q(P)`. -/
theorem relFormDomain_eq (P : PosSymOp F) (K : FormRelativePerturbation P) (c : ℝ)
    (hc : K.b ≤ c) : formDomain (relOp P K c hc) = formDomain P :=
  le_antisymm (relFormDomain_le P K c hc) (relFormDomain_ge P K c hc)

/-! ## The closedness input at the real point `−1` -/

/-- **A positive symmetric operator with trivial deficiency at `±i` has trivial deficiency at
`−1`.**  The proof is the classical one, with positivity doing the work that `im σ ≠ 0` does at a
non-real point: a graph-limit approximating sequence has nonnegative quadratic form, so its
quadratic-form limit is `−‖w‖² ≥ 0`. -/
theorem deficiencyTrivialAt_neg_one_of_positive_esa
    {D : Submodule ℂ F} {T : D →ₗ[ℂ] F} (hT : SymmetricOn D T)
    (hpos : ∀ x : D, 0 ≤ quadForm T x) (hesa : EssentiallySelfAdjointOn D T) :
    DeficiencyTrivialAt D T (-1) := by
  intro w hw
  have hdense : Dense (Set.range fun x : D => T x - Complex.I • (x : F)) :=
    dense_range_of_deficiencyTrivialAt T Complex.I (by simpa using hesa.2)
  obtain ⟨u, z, x, hu, hzy, -, hxu, hxz, hxq⟩ :=
    exists_weak_graph_limit' T hT 1 (one_ne_zero : (1 : ℝ) ≠ 0) (by simpa using hdense)
      ((-1 - Complex.I) • w)
  have hzeq : z = ((-1 - Complex.I : ℂ)) • w + Complex.I • u := by
    rw [← hzy]
    module
  have hwi : ∀ v : D,
      (inner ℂ (T v) (w - u) : ℂ) = Complex.I * inner ℂ (v : F) (w - u) := by
    intro v
    simp only [inner_sub_right, inner_add_right, inner_smul_right, hw v, hu v, hzeq]
    ring
  have huw : w - u = 0 := hesa.1 (w - u) hwi
  have huw' : u = w := (sub_eq_zero.mp huw).symm
  rw [huw'] at hzeq
  rw [huw'] at hxq
  have hz : z = -w := by
    rw [hzeq]
    module
  have hlim : 0 ≤ (inner ℂ z w : ℂ).re := by
    have hreal : Filter.Tendsto (fun n => (inner ℂ (T (x n)) (x n : F) : ℂ).re)
        Filter.atTop (nhds ((inner ℂ z w : ℂ).re)) :=
      (Complex.continuous_re.tendsto _).comp hxq
    exact le_of_tendsto_of_tendsto tendsto_const_nhds hreal
      (Filter.Eventually.of_forall fun n => by
        dsimp only
        rw [hT (x n) (x n)]
        simpa [quadForm] using hpos (x n))
  rw [hz] at hlim
  have hval : (inner ℂ (-w) w : ℂ).re = - ‖w‖ ^ 2 := by
    rw [inner_neg_left, Complex.neg_re, re_inner_self]
  rw [hval] at hlim
  have hnorm : ‖w‖ ^ 2 = 0 := by
    nlinarith [sq_nonneg ‖w‖]
  exact norm_eq_zero.mp (by nlinarith [norm_nonneg w])

/-- **A positive symmetric operator that is essentially self-adjoint has dense shift range at
`1`**: `range (x ↦ x + T x)` is dense.  This is the closedness input of the form-sum theorem. -/
theorem dense_range_add_one_of_positive_esa
    {D : Submodule ℂ F} {T : D →ₗ[ℂ] F} (hT : SymmetricOn D T)
    (hpos : ∀ x : D, 0 ≤ quadForm T x) (hesa : EssentiallySelfAdjointOn D T) :
    Dense (Set.range fun x : D => (x : F) + T x) := by
  have hdef := deficiencyTrivialAt_neg_one_of_positive_esa hT hpos hesa
  have h := dense_range_of_deficiencyTrivialAt T (-1) (by simpa using hdef)
  simpa [neg_one_smul, sub_eq_add_neg, add_comm] using h

/-! ## The KLMN self-adjoint realization -/

/-- **KLMN, self-adjoint half.**  A form-relative perturbation of a positive symmetric operator,
with relative bound below one and with the shift keeping the form positive, has a positive
self-adjoint realization: the Friedrichs extension of the perturbed core.  Together with
`relFormDomain_eq` this says that the realization is the form sum on the free form domain. -/
theorem relOp_isPositiveSelfAdjointExtension (P : PosSymOp F)
    (hdense : Dense (P.dom : Set F)) (K : FormRelativePerturbation P) (c : ℝ)
    (hc : K.b ≤ c) :
    IsPositiveSelfAdjointExtension (relOp P K c hc).op
      (friedrichsOp (relOp P K c hc) hdense) :=
  friedrichsOp_isPositiveSelfAdjointExtension (relOp P K c hc) hdense

/-- **The perturbed realization has the free form domain.**  The domain of the KLMN operator is
contained in `Q(P)`, so the perturbed form is closed on the free form domain. -/
theorem friedrichsDomain_relOp_le_formDomain (P : PosSymOp F)
    (K : FormRelativePerturbation P) (c : ℝ) (hc : K.b ≤ c) :
    friedrichsDomain (relOp P K c hc) ≤ formDomain P :=
  (friedrichsDomain_le_formDomain (relOp P K c hc)).trans
    (le_of_eq (relFormDomain_eq P K c hc))

/-- **KLMN uniqueness: the realization is the form sum.**  Any positive self-adjoint extension
of the perturbed core whose domain lies in the *free* form domain `Q(P)` is the Friedrichs
extension of the perturbed core; in particular the realization is unique. -/
theorem relOp_friedrichs_unique (P : PosSymOp F) (hdense : Dense (P.dom : Set F))
    (K : FormRelativePerturbation P) (c : ℝ) (hc : K.b ≤ c)
    {Dom' : Submodule ℂ F} (A' : Dom' →ₗ[ℂ] F)
    (hA' : IsPositiveSelfAdjointExtension (relOp P K c hc).op A')
    (hform : Dom' ≤ formDomain P) :
    Dom' = friedrichsDomain (relOp P K c hc) ∧
      ∀ (x : F) (hx : x ∈ Dom') (hx' : x ∈ friedrichsDomain (relOp P K c hc)),
        A' ⟨x, hx⟩ = friedrichsOp (relOp P K c hc) hdense ⟨x, hx'⟩ :=
  friedrichs_unique_selfAdjoint (relOp P K c hc) hdense A' hA'
    (by rw [relFormDomain_eq P K c hc]; exact hform)

end FormNorm

/-! ## A self-adjoint realization as a positive symmetric core

The free operator of the polymer chain is a `PosSymOp` on a chosen domain.  When that domain is
the domain of a positive self-adjoint realization — for instance the Friedrichs extension of a
symmetric core — the realization is essentially self-adjoint on its own domain
(`BookProof.SelfAdjointCoreEsa.essentiallySelfAdjointOn_dom_of_isSelfAdjointExtension`), which
discharges the closedness input of the polymer resolvent identification. -/

section SelfAdjointCore

variable [CompleteSpace F]

/-- The Friedrichs realization of a positive symmetric operator, as a `PosSymOp` on its
own domain. -/
def friedrichsPosSymOp (Q : PosSymOp F) (hdense : Dense (Q.dom : Set F)) : PosSymOp F where
  dom := friedrichsDomain Q
  op := friedrichsOp Q hdense
  sym := friedrichsOp_symmetricOn Q hdense
  pos := fun y => (friedrichsOp_isPositiveSelfAdjointExtension Q hdense).2.2.1 y

/-- A positive self-adjoint extension is a self-adjoint extension in the positivity-free
sense. -/
theorem friedrichsOp_isSelfAdjointExtension (Q : PosSymOp F)
    (hdense : Dense (Q.dom : Set F)) :
    BookProof.EsaClosure.IsSelfAdjointExtension Q.op (friedrichsOp Q hdense) := by
  obtain ⟨hext, hsym, -, hcrit⟩ := friedrichsOp_isPositiveSelfAdjointExtension Q hdense
  exact ⟨hext, hsym, hcrit⟩

/-- **A Friedrichs realization is essentially self-adjoint on its own domain.**  This is the
closedness input `EssentiallySelfAdjointOn P.dom P.op` discharged for a free operator given on its
own self-adjoint domain. -/
theorem essentiallySelfAdjointOn_friedrichsPosSymOp (Q : PosSymOp F)
    (hdense : Dense (Q.dom : Set F)) :
    EssentiallySelfAdjointOn (friedrichsPosSymOp Q hdense).dom (friedrichsPosSymOp Q hdense).op :=
  BookProof.SelfAdjointCoreEsa.essentiallySelfAdjointOn_dom_of_isSelfAdjointExtension
    (D := Q.dom) (H := Q.op) (A := friedrichsOp Q hdense)
    (friedrichsOp_isSelfAdjointExtension Q hdense)

omit [CompleteSpace F] in
/-- **A core that is a graph core for a self-adjoint extension is essentially self-adjoint.**
This is the proper-core closedness input left open at 07h: if `A` extends the symmetric
operator `P` to a self-adjoint realization and `P.dom` is dense in the graph norm of `A`
(`IsGraphCore`), then `P` is essentially self-adjoint on `P.dom`. -/
theorem essentiallySelfAdjointOn_of_isSelfAdjointExtension_graphCore {Dom : Submodule ℂ F}
    {P : PosSymOp F} {A : Dom →ₗ[ℂ] F}
    (hA : BookProof.EsaClosure.IsSelfAdjointExtension P.op A)
    (hcore : BookProof.GraphCore.IsGraphCore P.dom A) :
    EssentiallySelfAdjointOn P.dom P.op := by
  have hext : ∀ x : P.dom, ∃ h : (x : F) ∈ Dom, A ⟨(x : F), h⟩ = P.op x := hA.1
  have hle : P.dom ≤ Dom := fun x hx => (hext ⟨x, hx⟩).choose
  have hrestrict : BookProof.GraphCore.restrictOp A hle = P.op := by
    apply LinearMap.ext
    intro x
    rw [BookProof.GraphCore.restrictOp_apply]
    exact (hext x).choose_spec
  have h := BookProof.SelfAdjointCoreEsa.essentiallySelfAdjointOn_of_graphCore_selfAdjoint
    (H := P.op) (A := A) hA hle hcore
  rw [hrestrict] at h
  exact h

omit [CompleteSpace F] in
/-- The domain of the closure is a graph core for the closure: graph points in the closed

graph are limits of graph points from the domain. -/
theorem isGraphCore_clExt {D : Submodule ℂ F} (T : D →ₗ[ℂ] F) (hdense : Dense (D : Set F))
    (hsym : SymmetricOn D T) :
    BookProof.GraphCore.IsGraphCore D (BookProof.EsaClosure.clExt T hdense hsym) := by
  intro x ε hε
  have hmem : ((x : F), BookProof.EsaClosure.clExt T hdense hsym x) ∈
      closure ((BookProof.EsaClosure.opGraph T : Submodule ℂ (F × F)) : Set (F × F)) := by
    have h := BookProof.EsaClosure.clFun_spec T x
    simpa [BookProof.EsaClosure.clGraph, Submodule.topologicalClosure_coe] using h
  obtain ⟨p, hp, hlim⟩ := mem_closure_iff_seq_limit.1 hmem
  choose v hv using fun n => by
    have hpn := hp n
    rw [BookProof.EsaClosure.opGraph_eq_range] at hpn
    exact hpn
  have hlim' : Filter.Tendsto (fun n => ((v n : F), T (v n))) Filter.atTop
      (nhds ((x : F), BookProof.EsaClosure.clExt T hdense hsym x)) := by
    have hfun : (fun n => ((v n : F), T (v n))) = p := funext hv
    rwa [hfun]
  have h1 : Filter.Tendsto (fun n => (v n : F)) Filter.atTop (nhds (x : F)) :=
    (continuous_fst.tendsto ((x : F), BookProof.EsaClosure.clExt T hdense hsym x)).comp hlim'
      |> fun h => by simpa using h
  have h2 : Filter.Tendsto (fun n => T (v n)) Filter.atTop
      (nhds (BookProof.EsaClosure.clExt T hdense hsym x)) :=
    (continuous_snd.tendsto ((x : F), BookProof.EsaClosure.clExt T hdense hsym x)).comp hlim'
      |> fun h => by simpa using h
  have hev1 : ∀ᶠ n : ℕ in Filter.atTop, ‖(v n : F) - (x : F)‖ < ε :=
    (tendsto_iff_norm_sub_tendsto_zero.1 h1).eventually (Iio_mem_nhds hε)
  have hev2 : ∀ᶠ n : ℕ in Filter.atTop,
      ‖T (v n) - BookProof.EsaClosure.clExt T hdense hsym x‖ < ε :=
    (tendsto_iff_norm_sub_tendsto_zero.1 h2).eventually (Iio_mem_nhds hε)
  obtain ⟨n, hn1, hn2⟩ := (hev1.and hev2).exists
  refine ⟨⟨(v n : F), BookProof.EsaClosure.coe_mem_clDom T (v n)⟩, (v n).2, ?_, ?_⟩
  · rw [norm_sub_rev]
    exact hn1
  · have hext := BookProof.EsaClosure.clExt_extends T hdense hsym (v n)
    rw [norm_sub_rev]
    simpa [hext] using hn2

/-- **For a self-adjoint extension, the graph-core condition is equivalent to essential
self-adjointness.**  If `A` extends the symmetric `T` to a self-adjoint realization, then
`T` is essentially self-adjoint on `D` if and only if `D` is dense in the graph norm of `A`.
The forward direction uses uniqueness of the self-adjoint extension: `A` is the closure, whose
domain is a graph core by `isGraphCore_clExt`. -/
theorem isGraphCore_of_essentiallySelfAdjointOn {D : Submodule ℂ F} (T : D →ₗ[ℂ] F)
    (hdense : Dense (D : Set F)) (hsym : SymmetricOn D T)
    (hesa : EssentiallySelfAdjointOn D T) {Dom : Submodule ℂ F} {A : Dom →ₗ[ℂ] F}
    (hA : BookProof.EsaClosure.IsSelfAdjointExtension T A) :
    BookProof.GraphCore.IsGraphCore D A := by
  have hcl : BookProof.EsaClosure.IsSelfAdjointExtension T
      (BookProof.EsaClosure.clExt T hdense hsym) :=
    ⟨fun v => ⟨BookProof.EsaClosure.coe_mem_clDom T v,
        BookProof.EsaClosure.clExt_extends T hdense hsym v⟩,
      BookProof.EsaClosure.clExt_symmetricOn T hdense hsym,
      BookProof.EsaClosure.clExt_selfAdjointCriterion T hdense hsym hesa⟩
  obtain ⟨hdom, hval⟩ := BookProof.EsaClosure.isSelfAdjointExtension_unique_of_esa hesa hcl hA
  intro x ε hε
  have hxcl : (x : F) ∈ BookProof.EsaClosure.clDom T := hdom.symm ▸ x.2
  obtain ⟨y, hyD, hy1, hy2⟩ :=
    isGraphCore_clExt T hdense hsym ⟨(x : F), hxcl⟩ ε hε
  refine ⟨⟨(y : F), hdom ▸ y.2⟩, hyD, hy1, ?_⟩
  have hxval : A x = BookProof.EsaClosure.clExt T hdense hsym ⟨(x : F), hxcl⟩ :=
    (hval (x : F) hxcl x.2).symm
  have hyval : A ⟨(y : F), hdom ▸ y.2⟩ =
      BookProof.EsaClosure.clExt T hdense hsym ⟨(y : F), y.2⟩ :=
    (hval (y : F) y.2 (hdom ▸ y.2)).symm
  rw [hxval, hyval]
  exact hy2

/-- **Graph-core criterion for essential self-adjointness.**  For a self-adjoint extension `A`
of `T`, `EssentiallySelfAdjointOn D T ↔ IsGraphCore D A`. -/
theorem essentiallySelfAdjointOn_iff_isGraphCore {D : Submodule ℂ F} (T : D →ₗ[ℂ] F)
    (hdense : Dense (D : Set F)) (hsym : SymmetricOn D T) {Dom : Submodule ℂ F}
    {A : Dom →ₗ[ℂ] F} (hA : BookProof.EsaClosure.IsSelfAdjointExtension T A) :
    EssentiallySelfAdjointOn D T ↔ BookProof.GraphCore.IsGraphCore D A :=
  ⟨fun hesa => isGraphCore_of_essentiallySelfAdjointOn T hdense hsym hesa hA,
    fun hcore => by
      have hext : ∀ x : D, ∃ h : (x : F) ∈ Dom, A ⟨(x : F), h⟩ = T x := hA.1
      have hle : D ≤ Dom := fun x hx => (hext ⟨x, hx⟩).choose
      have hrestrict : BookProof.GraphCore.restrictOp A hle = T := by
        apply LinearMap.ext
        intro x
        rw [BookProof.GraphCore.restrictOp_apply]
        exact (hext x).choose_spec
      have h := BookProof.SelfAdjointCoreEsa.essentiallySelfAdjointOn_of_graphCore_selfAdjoint
        (H := T) (A := A) hA hle hcore
      rwa [hrestrict] at h⟩

end SelfAdjointCore

end

end BookProof.OSReconstruction
