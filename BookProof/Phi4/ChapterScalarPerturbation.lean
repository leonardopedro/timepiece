import BookProof.Phi4.ChapterScalarSectorOps
import BookProof.ChapterFlowDGammaEsa
import BookProof.ChapterBrstTruncationLeakage

/-!
# Low-`λ` perturbation identities for the scalar second quantization

This module proves the algebraic interaction-picture conjugation identity for the
second quantization `dΓ` on the tensor-power core of a one-particle flow `P`:

* `coreDer_interaction_lift` — conjugating the core derivation by the tensor power
  `P.tpow t n` gives the derivation of the conjugated one-particle operator
  `P.dmap t V P.dmap (-t)`.
* `fockSectorOp_interaction_lift` — the same statement on the completed sector
  core orbits: `dΓ(P.U t V P.U (-t)) (Φ_t z) = Φ_t (dΓ(V) z)`.

Specializing `P` to `BookProof.FlowDGamma.ofSelfAdjoint (innerSelfAdjoint p)` gives
the interaction-picture lift for the scalar `λφ⁴` one-particle Hamiltonian.
-/
namespace BookProof.Phi4.Perturbation

open TensorCore SecondQuantizationCore BookProof.FlowDGamma
open BookProof.FlowDGamma.OneParticleFlow BookProof.Phi4.Model

noncomputable section

variable {Hs : IPSpace} {D : Submodule ℂ Hs.carrier}

/-- The one-particle operator conjugated by the flow `P` at time `t`. -/
def interactionConj (P : OneParticleFlow Hs D A) (V : D →ₗ[ℂ] D) (t : ℝ) :
    D →ₗ[ℂ] D :=
  (P.dmap t).comp (V.comp (P.dmap (-t)))

/-- **Interaction-picture lift on the tensor-power core**:
`dΓ(P.U t V P.U (-t))⁽ⁿ⁾ = Γ(P.U t) dΓ(V)⁽ⁿ⁾ Γ(P.U (-t))`. -/
theorem coreDer_interaction_lift (P : OneParticleFlow Hs D A)
    (V : D →ₗ[ℂ] D) (t : ℝ) (n : ℕ) :
    coreDer Hs D (interactionConj P V t) n =
      (P.tpow t n).comp ((coreDer Hs D V n).comp (P.tpow (-t) n)) := by
  induction n with
  | zero =>
      apply LinearMap.ext
      intro x
      simp [coreDer]
  | succ n ih =>
      refine TensorProduct.ext' fun a b => ?_
      let aD : D := a
      change (coreDer Hs D (interactionConj P V t) (n + 1)) (aD ⊗ₜ[ℂ] b) =
        (P.tpow t (n + 1)) ((coreDer Hs D V (n + 1))
          ((P.tpow (-t) (n + 1)) (aD ⊗ₜ[ℂ] b)))
      rw [show coreDer Hs D (interactionConj P V t) (n + 1) (aD ⊗ₜ[ℂ] b) =
          (interactionConj P V t aD) ⊗ₜ[ℂ] b
            + aD ⊗ₜ[ℂ] coreDer Hs D (interactionConj P V t) n b by
        exact coreDer_tmul (interactionConj P V t) n aD b]
      have hpow := tpow_tmul P (-t) n aD b
      rw [hpow]
      rw [show coreDer Hs D V (n + 1) ((P.dmap (-t) aD) ⊗ₜ[ℂ] (P.tpow (-t) n b)) =
          (V (P.dmap (-t) aD)) ⊗ₜ[ℂ] (P.tpow (-t) n b)
            + (P.dmap (-t) aD) ⊗ₜ[ℂ] (coreDer Hs D V n (P.tpow (-t) n b)) by
        exact coreDer_tmul V n _ _]
      rw [map_add]
      rw [tpow_tmul P t n _ _]
      rw [tpow_tmul P t n _ _]
      have hback : P.tpow t n (P.tpow (-t) n b) = b := by
        have := tpow_neg P (-t) n b
        simpa using this
      have hcancel : P.dmap t (P.dmap (-t) aD) = aD := by
        have := dmap_neg P (-t) aD
        simpa using this
      rw [hback, hcancel]
      have hih : (P.tpow t n) (coreDer Hs D V n (P.tpow (-t) n b)) =
          coreDer Hs D (interactionConj P V t) n b := by
        have := congrArg (fun f => f b) ih
        simpa [LinearMap.comp_apply] using this.symm
      rw [hih]
      simp [interactionConj, LinearMap.comp_apply]

/-- **Interaction-picture lift on the sector core orbits**.  Here
`Φ_t z` is the sector core vector obtained by applying the tensor flow `P.tpow t n`
to `z`.  Then `dΓ(P.U t V P.U (-t)) (Φ_t z) = Φ_t (dΓ(V) z)`. -/
theorem fockSectorOp_interaction_lift (P : OneParticleFlow Hs D A)
    (V : D →ₗ[ℂ] D) (t : ℝ) (n : ℕ)
    (z : ((domSpace Hs D).pow n)) :
    fockSectorOp Hs D (D.subtype.comp (interactionConj P V t)) n
        (fockOrbit P n z t)
      = (fockOrbit P n (coreDer Hs D V n z) t : fockSectorDom Hs D n) := by
  let zt : ((domSpace Hs D).pow n) := P.tpow t n z
  have hrep : ((fockOrbit P n z t : fockSectorDom Hs D n) : fockSector Hs n) =
      sectorEmb Hs n (inclPow Hs D n zt) := rfl
  have h1 := fockSectorOp_apply_of_coreRep (Hs := Hs) (D := D)
    (interactionConj P V t) n (fockOrbit P n z t) zt hrep
  rw [h1]
  congr 1
  have hlift := coreDer_interaction_lift P V t n
  have hval : coreDer Hs D (interactionConj P V t) n zt =
      P.tpow t n (coreDer Hs D V n z) := by
    rw [hlift]
    simp only [LinearMap.comp_apply, zt]
    rw [tpow_neg P t n z]
  rw [hval]

end

/-! ## First-order Dyson remainder for bounded generators -/

section DysonRemainder

open BookProof.BrstLeakage
open NormedSpace MeasureTheory

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

noncomputable local instance : NormedAlgebra ℚ (E →L[ℂ] E) :=
  NormedAlgebra.restrictScalars ℚ ℂ (E →L[ℂ] E)

private theorem hasDerivAt_exp_mul_exp (X Y : E →L[ℂ] E) (t s : ℝ) :
    HasDerivAt (fun u : ℝ => exp ((t - u) • X) * exp (u • Y))
      (exp ((t - s) • X) * ((Y - X) * exp (s • Y))) s := by
  have hc : HasDerivAt (fun u : ℝ => exp ((t - u) • X))
      (-(exp ((t - s) • X) * X)) s := by
    have h1 : HasDerivAt (fun u : ℝ => exp (u • X)) (exp ((t - s) • X) * X) (t - s) :=
      hasDerivAt_exp_smul_const X (t - s)
    have h2 : HasDerivAt (fun u : ℝ => t - u) (-1) s := by
      simpa using (hasDerivAt_id s).const_sub t
    simpa [Function.comp_def] using h1.scomp s h2
  have hd : HasDerivAt (fun u : ℝ => exp (u • Y)) (exp (s • Y) * Y) s :=
    hasDerivAt_exp_smul_const Y s
  have hmul := hc.mul hd
  convert hmul using 1
  have hYX : exp (s • Y) * Y = Y * exp (s • Y) :=
    ((Commute.refl Y).smul_left s).exp_left.eq
  rw [hYX]
  noncomm_ring

/-- **Exact operator Duhamel identity** for the bounded generator `A + B`:
`e^{-it(A+B)} - e^{-itA} = ∫₀ᵗ e^{-i(t-s)(A+B)} (-iB) e^{-isA} ds`. -/
theorem flow_add_sub_flow_eq_integral (A B : E →L[ℂ] E) (t : ℝ) :
    flow (A + B) t - flow A t =
      ∫ s in (0 : ℝ)..t,
        flow (A + B) (t - s) * ((-Complex.I) • B) * flow A s := by
  let X : E →L[ℂ] E := (-Complex.I) • (A + B)
  let Y : E →L[ℂ] E := (-Complex.I) • A
  let g : ℝ → E →L[ℂ] E := fun u => exp ((t - u) • X) * exp (u • Y)
  have hderiv : ∀ s, HasDerivAt g
      (exp ((t - s) • X) * ((Y - X) * exp (s • Y))) s :=
    fun s => hasDerivAt_exp_mul_exp X Y t s
  have hYX : Y - X = Complex.I • B := by
    dsimp only [X, Y]
    rw [← smul_sub]
    have hsub : A - (A + B) = -B := by abel
    rw [hsub]
    simp only [smul_neg, neg_smul, neg_neg]
  have hcont : Continuous (fun s : ℝ =>
      exp ((t - s) • X) * ((Y - X) * exp (s • Y))) := by
    have h1 : Continuous (fun s : ℝ => exp ((t - s) • X)) :=
      NormedSpace.exp_continuous.comp
        ((continuous_const.sub continuous_id).smul continuous_const)
    have h2 : Continuous (fun s : ℝ => exp (s • Y)) :=
      NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const)
    exact h1.mul (continuous_const.mul h2)
  have hint : IntervalIntegrable (fun s : ℝ =>
      exp ((t - s) • X) * ((Y - X) * exp (s • Y))) volume 0 t :=
    hcont.intervalIntegrable _ _
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ => hderiv s) hint
  have h0 : g 0 = flow (A + B) t := by simp [g, X, flow]
  have ht : g t = flow A t := by simp [g, Y, flow]
  rw [h0, ht] at hftc
  have hint_i : IntervalIntegrable (fun s : ℝ =>
      flow (A + B) (t - s) * (Complex.I • B) * flow A s) volume 0 t := by
    have hc : Continuous (fun s : ℝ =>
        flow (A + B) (t - s) * (Complex.I • B) * flow A s) := by
      have h1 : Continuous (fun s : ℝ => flow (A + B) (t - s)) :=
        NormedSpace.exp_continuous.comp
          ((continuous_const.sub continuous_id).smul continuous_const)
      have h2 : Continuous (fun s : ℝ => flow A s) :=
        NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const)
      exact (h1.mul continuous_const).mul h2
    exact hc.intervalIntegrable _ _
  have hftc' : (∫ s in (0 : ℝ)..t,
      flow (A + B) (t - s) * (Complex.I • B) * flow A s) = flow A t - flow (A + B) t := by
    have hfun : (fun s : ℝ => exp ((t - s) • X) * ((Y - X) * exp (s • Y)))
        = fun s : ℝ => flow (A + B) (t - s) * (Complex.I • B) * flow A s := by
      funext s
      rw [hYX]
      rfl
    rw [hfun] at hftc
    exact hftc
  rw [show flow (A + B) t - flow A t =
      -(∫ s in (0 : ℝ)..t,
        flow (A + B) (t - s) * (Complex.I • B) * flow A s) by
    rw [hftc']; abel]
  rw [← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr fun s _ => ?_
  have hnegB : (-Complex.I) • B = -(Complex.I • B) := by rw [neg_smul]
  rw [hnegB, mul_neg, neg_mul]

private lemma norm_flow_le_one {A : E →L[ℂ] E} (hA : IsSelfAdjoint A) (t : ℝ) :
    ‖flow A t‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
  rw [norm_flow_apply hA]
  simp

/-- **First-order Dyson remainder bound**: for bounded self-adjoint `A` and `B`, the exact
flow of `A + λ B` differs from the zero-order term `e^{-itA}` plus the first-order
interaction-picture term by `O(λ² t² ‖B‖²)`. -/
theorem flow_perturbation_second_order (A B : E →L[ℂ] E)
    (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B) (t lam : ℝ) (ht : 0 ≤ t) :
    ‖flow (A + (lam : ℂ) • B) t - flow A t -
        ∫ s in (0 : ℝ)..t,
          flow A (t - s) * ((-Complex.I) • ((lam : ℂ) • B)) * flow A s‖ ≤
      (|lam| * ‖B‖) ^ 2 * t ^ 2 / 2 := by
  set Hlam : E →L[ℂ] E := A + (lam : ℂ) • B
  have hHlam : IsSelfAdjoint Hlam := by
    rw [IsSelfAdjoint] at hA hB ⊢
    dsimp only [Hlam]
    rw [star_add, hA, star_smul, hB]
    congr 1
    simpa [Complex.star_def] using Complex.conj_ofReal lam
  set C : E →L[ℂ] E := (-Complex.I) • ((lam : ℂ) • B)
  let J1 : E →L[ℂ] E := ∫ s in (0 : ℝ)..t,
    flow Hlam (t - s) * C * flow A s
  let J0 : E →L[ℂ] E := ∫ s in (0 : ℝ)..t,
    flow A (t - s) * C * flow A s
  have hD : flow Hlam t - flow A t = J1 := by
    simpa [J1, C, Hlam] using flow_add_sub_flow_eq_integral A ((lam : ℂ) • B) t
  have hcont1 : Continuous (fun s : ℝ => flow Hlam (t - s) * C * flow A s) := by
    have h1 : Continuous (fun s : ℝ => flow Hlam (t - s)) :=
      NormedSpace.exp_continuous.comp
        ((continuous_const.sub continuous_id).smul continuous_const)
    have h2 : Continuous (fun s : ℝ => flow A s) :=
      NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const)
    exact (h1.mul continuous_const).mul h2
  have hcont0 : Continuous (fun s : ℝ => flow A (t - s) * C * flow A s) := by
    have h1 : Continuous (fun s : ℝ => flow A (t - s)) :=
      NormedSpace.exp_continuous.comp
        ((continuous_const.sub continuous_id).smul continuous_const)
    have h2 : Continuous (fun s : ℝ => flow A s) :=
      NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const)
    exact (h1.mul continuous_const).mul h2
  have hint1 : IntervalIntegrable (fun s : ℝ => flow Hlam (t - s) * C * flow A s)
      volume 0 t := hcont1.intervalIntegrable _ _
  have hint0 : IntervalIntegrable (fun s : ℝ => flow A (t - s) * C * flow A s)
      volume 0 t := hcont0.intervalIntegrable _ _
  have hsplit : flow Hlam t - flow A t - J0 =
      ∫ s in (0 : ℝ)..t, (flow Hlam (t - s) - flow A (t - s)) * C * flow A s := by
    rw [hD, ← intervalIntegral.integral_sub hint1 hint0]
    apply intervalIntegral.integral_congr
    intro s _
    change flow Hlam (t - s) * C * flow A s - flow A (t - s) * C * flow A s =
      (flow Hlam (t - s) - flow A (t - s)) * C * flow A s
    rw [sub_mul, sub_mul]
  have hnormC : ‖(lam : ℂ) • B‖ = |lam| * ‖B‖ := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
  have hnormC' : ‖C‖ = |lam| * ‖B‖ := by
    dsimp only [C]
    rw [norm_smul, norm_neg, Complex.norm_I, one_mul, hnormC]
  have hbound : ∀ s ∈ Set.Ioc (0 : ℝ) t,
      ‖(flow Hlam (t - s) - flow A (t - s)) * C * flow A s‖ ≤
        (|lam| * ‖B‖) ^ 2 * (t - s) := by
    intro s hs
    have hs0 : 0 ≤ s := hs.1.le
    have hst : 0 ≤ t - s := by linarith [hs.2]
    have hdiff :
        ‖flow Hlam (t - s) - flow A (t - s)‖ ≤ ‖(lam : ℂ) • B‖ * (t - s) := by
      have := norm_flow_sub_flow_le hHlam hA (t - s) hst
      simpa [Hlam, sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using this
    have hdiff' : ‖flow Hlam (t - s) - flow A (t - s)‖ ≤ |lam| * ‖B‖ * (t - s) := by
      rwa [hnormC] at hdiff
    have hfa : ‖flow A s‖ ≤ 1 := norm_flow_le_one hA s
    calc ‖(flow Hlam (t - s) - flow A (t - s)) * C * flow A s‖
        ≤ (‖flow Hlam (t - s) - flow A (t - s)‖ * ‖C‖) * ‖flow A s‖ :=
          (norm_mul_le _ _).trans
            (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ (|lam| * ‖B‖ * (t - s)) * (|lam| * ‖B‖) * 1 := by
          have hprod : ‖flow Hlam (t - s) - flow A (t - s)‖ * ‖C‖ ≤
              (|lam| * ‖B‖ * (t - s)) * (|lam| * ‖B‖) := by
            rw [hnormC']
            exact mul_le_mul_of_nonneg_right hdiff' (by positivity)
          exact mul_le_mul hprod hfa (norm_nonneg _) (by positivity)
      _ = (|lam| * ‖B‖) ^ 2 * (t - s) := by ring
  have hH_cont : Continuous (fun s : ℝ => flow Hlam (t - s)) :=
    NormedSpace.exp_continuous.comp
      ((continuous_const.sub continuous_id).smul continuous_const)
  have hA_cont : Continuous (fun s : ℝ => flow A (t - s)) :=
    NormedSpace.exp_continuous.comp
      ((continuous_const.sub continuous_id).smul continuous_const)
  have hAr_cont : Continuous (fun s : ℝ => flow A s) :=
    NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const)
  have hgcont : Continuous (fun s : ℝ =>
      (flow Hlam (t - s) - flow A (t - s)) * C * flow A s) :=
    ((hH_cont.sub hA_cont).mul continuous_const).mul hAr_cont
  have hgint : IntervalIntegrable (fun s : ℝ =>
      (flow Hlam (t - s) - flow A (t - s)) * C * flow A s) volume 0 t :=
    hgcont.intervalIntegrable _ _
  have hg_norm_int : IntervalIntegrable (fun s : ℝ => (|lam| * ‖B‖) ^ 2 * (t - s))
      volume 0 t :=
    (continuous_const.mul (continuous_const.sub continuous_id)).intervalIntegrable _ _
  have hres : ‖∫ s in (0 : ℝ)..t,
      (flow Hlam (t - s) - flow A (t - s)) * C * flow A s‖ ≤
      ∫ s in (0 : ℝ)..t, (|lam| * ‖B‖) ^ 2 * (t - s) :=
    intervalIntegral.norm_integral_le_of_norm_le (μ := MeasureTheory.volume)
      (a := 0) (b := t) ht
      (f := fun s : ℝ => (flow Hlam (t - s) - flow A (t - s)) * C * flow A s)
      (g := fun s : ℝ => (|lam| * ‖B‖) ^ 2 * (t - s))
      (Filter.Eventually.of_forall fun s hs => by
        have hs' : s ∈ Set.Ioc (0 : ℝ) t := by
          simpa [Set.uIoc_of_le ht] using hs
        exact hbound s hs')
      hg_norm_int
  have hInt : (∫ s in (0 : ℝ)..t, (|lam| * ‖B‖) ^ 2 * (t - s)) =
      (|lam| * ‖B‖) ^ 2 * t ^ 2 / 2 := by
    rw [intervalIntegral.integral_const_mul]
    have hlin : (∫ s in (0 : ℝ)..t, (t - s)) = t ^ 2 / 2 := by
      have hderiv : ∀ s : ℝ, HasDerivAt (fun x : ℝ => t * x - x ^ 2 / 2) (t - s) s := by
        intro s
        have h1 : HasDerivAt (fun x : ℝ => t * x) t s := by
          simpa using (hasDerivAt_id s).const_mul t
        have h2 : HasDerivAt (fun x : ℝ => x ^ 2 / 2) s s := by
          simpa using (hasDerivAt_pow 2 s).div_const 2
        convert h1.sub h2 using 1
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s _ => hderiv s)
        ((continuous_const.sub continuous_id).intervalIntegrable _ _)]
      norm_num
      ring
    rw [hlin]
    ring
  rw [show flow Hlam t - flow A t - J0 =
      ∫ s in (0 : ℝ)..t, (flow Hlam (t - s) - flow A (t - s)) * C * flow A s from hsplit]
  exact hres.trans_eq hInt

/-- The first-order Dyson operator: the `λ`-derivative at `0` of the flow of
`A + λ B`, written as a Duhamel integral in the interaction picture. -/
noncomputable def firstOrderDysonTerm (A B : E →L[ℂ] E) (t : ℝ) : E →L[ℂ] E :=
  ∫ s in (0 : ℝ)..t, flow A (t - s) * ((-Complex.I) • B) * flow A s

/-- **First-order derivative of the one-particle flow in `λ`.**  For bounded
self-adjoint `A, B`, the map `λ ↦ e^{-it(A+λB)}` is differentiable at `λ = 0`
with derivative `firstOrderDysonTerm A B t`. -/
theorem flow_perturbation_hasDerivAt (A B : E →L[ℂ] E)
    (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B) (t : ℝ) (ht : 0 ≤ t) :
    HasDerivAt (fun lam : ℝ => flow (A + (lam : ℂ) • B) t)
      (firstOrderDysonTerm A B t) 0 := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  set M : ℝ := ‖B‖ ^ 2 * t ^ 2 / 2
  have hM : 0 ≤ M := by positivity
  have hδpos : 0 < c / (M + 1) := by positivity
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδpos] with h hh
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hh
  have hhabs : |h| < c / (M + 1) := hh
  have hrew : (∫ s in (0 : ℝ)..t,
      flow A (t - s) * ((-Complex.I) • ((h : ℂ) • B)) * flow A s) =
      (h : ℂ) • firstOrderDysonTerm A B t := by
    dsimp only [firstOrderDysonTerm]
    have hsm : ∀ s : ℝ,
        flow A (t - s) * ((-Complex.I) • ((h : ℂ) • B)) * flow A s =
          (h : ℂ) • (flow A (t - s) * ((-Complex.I) • B) * flow A s) := by
      intro s
      have h1 : (-Complex.I) • ((h : ℂ) • B) = (h : ℂ) • ((-Complex.I) • B) := by
        rw [smul_smul, smul_smul, mul_comm]
      rw [h1, mul_smul_comm, smul_mul_assoc]
    simp_rw [hsm]
    rw [intervalIntegral.integral_smul]
  have hb := flow_perturbation_second_order A B hA hB t h ht
  rw [hrew] at hb
  have hb' : ‖flow (A + (h : ℂ) • B) t - flow A t -
      h • firstOrderDysonTerm A B t‖ ≤ |h| ^ 2 * M := by
    rw [← Complex.coe_smul]
    refine hb.trans ?_
    have hrhs : (|h| * ‖B‖) ^ 2 * t ^ 2 / 2 = |h| ^ 2 * M := by
      dsimp only [M]
      ring
    exact le_of_eq hrhs
  simp only [zero_add, Complex.ofReal_zero, zero_smul, add_zero]
  rw [Real.norm_eq_abs]
  refine hb'.trans ?_
  have hfrac : M / (M + 1) ≤ 1 := by
    rw [div_le_one (by linarith)]
    linarith
  have hMfrac : M * (c / (M + 1)) ≤ c := by
    calc M * (c / (M + 1)) = c * (M / (M + 1)) := by field_simp
      _ ≤ c * 1 := mul_le_mul_of_nonneg_left hfrac hc.le
      _ = c := mul_one c
  calc |h| ^ 2 * M = |h| * M * |h| := by ring
    _ ≤ |h| * M * (c / (M + 1)) := by
        exact mul_le_mul_of_nonneg_left hhabs.le (mul_nonneg (abs_nonneg _) hM)
    _ = |h| * (M * (c / (M + 1))) := by ring
    _ ≤ |h| * c := mul_le_mul_of_nonneg_left hMfrac (abs_nonneg _)
    _ = c * |h| := by ring

private theorem hasDerivAt_apply_of_clm_hasDerivAt {F : ℝ → E →L[ℂ] E} {J : E →L[ℂ] E}
    (h : HasDerivAt F J 0) (a : E) :
    HasDerivAt (fun lam : ℝ => F lam a) (J a) 0 := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero] at h ⊢
  rw [Asymptotics.isLittleO_iff] at h ⊢
  simp only [zero_add]
  intro c hc
  have hden : 0 < ‖a‖ + 1 := by positivity
  filter_upwards [h (div_pos hc hden)] with lam hlam
  have hlam' : ‖F lam - F 0 - lam • J‖ ≤ c / (‖a‖ + 1) * ‖lam‖ := by
    simpa only [zero_add] using hlam
  have hstep : ‖F lam a - F 0 a - lam • J a‖ ≤
      ‖F lam - F 0 - lam • J‖ * ‖a‖ := by
    have hrew : F lam a - F 0 a - lam • J a = (F lam - F 0 - lam • J) a := by
      simp [ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply]
    rw [hrew]
    exact ContinuousLinearMap.le_opNorm _ _
  refine hstep.trans ?_
  calc ‖F lam - F 0 - lam • J‖ * ‖a‖
      ≤ (c / (‖a‖ + 1) * ‖lam‖) * ‖a‖ :=
        mul_le_mul_of_nonneg_right hlam' (norm_nonneg a)
    _ = c * ‖lam‖ * (‖a‖ / (‖a‖ + 1)) := by field_simp
    _ ≤ c * ‖lam‖ * 1 := by
        exact mul_le_mul_of_nonneg_left (by rw [div_le_one hden]; linarith)
          (by positivity)
    _ = c * ‖lam‖ := by ring

/-- **Two-particle first-order tensor identity.**  Differentiating the tensor square
`e^{-it(A+λB)} ⊗ e^{-it(A+λB)}` at `λ = 0` gives
`U₁^(1) ⊗ U₁^(0) + U₁^(0) ⊗ U₁^(1)`. -/
theorem twoParticle_first_order_tensor_identity (A B : E →L[ℂ] E)
    (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B) (t : ℝ) (ht : 0 ≤ t) (a b : E) :
    HasDerivAt (fun lam : ℝ =>
        flow (A + (lam : ℂ) • B) t a ⊗ₜ[ℂ] flow (A + (lam : ℂ) • B) t b)
      ((firstOrderDysonTerm A B t a) ⊗ₜ[ℂ] (flow A t b) +
        (flow A t a) ⊗ₜ[ℂ] (firstOrderDysonTerm A B t b)) 0 := by
  have hf := flow_perturbation_hasDerivAt A B hA hB t ht
  have hfa : HasDerivAt (fun lam : ℝ => flow (A + (lam : ℂ) • B) t a)
      (firstOrderDysonTerm A B t a) 0 :=
    hasDerivAt_apply_of_clm_hasDerivAt hf a
  have hfb : HasDerivAt (fun lam : ℝ => flow (A + (lam : ℂ) • B) t b)
      (firstOrderDysonTerm A B t b) 0 :=
    hasDerivAt_apply_of_clm_hasDerivAt hf b
  have h := hasDerivAt_tmul (E₁ := E) (E₂ := E) hfa hfb
  simpa [Complex.ofReal_zero, zero_smul, add_zero] using h

/-! ## General-`K` Dyson remainder -/

private lemma continuous_flow_const (A : E →L[ℂ] E) :
    Continuous (fun s : ℝ => flow A s) := by
  unfold flow
  exact NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const)

private lemma isSelfAdjoint_add_real_smul {A B : E →L[ℂ] E}
    (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B) (lam : ℝ) :
    IsSelfAdjoint (A + (lam : ℂ) • B) := by
  rw [IsSelfAdjoint] at hA hB ⊢
  rw [star_add, hA, star_smul, hB]
  congr 1
  simpa [Complex.star_def] using Complex.conj_ofReal lam

/-- `k`-th Dyson term for the bounded perturbation `A + λ B`:
`G₀(s) = e^{-isA}` and `G_{k+1}(s) = ∫₀ˢ G_k(s-u) (-iλB) e^{-iuA} du`. -/
noncomputable def dysonTerm (A B : E →L[ℂ] E) (lam : ℝ) :
    ℕ → ℝ → E →L[ℂ] E
  | 0, s => flow A s
  | k + 1, s => ∫ u in (0 : ℝ)..s,
      dysonTerm A B lam k (s - u) * ((-Complex.I) • ((lam : ℂ) • B)) * flow A u

private theorem continuous_dysonTerm (A B : E →L[ℂ] E) (lam : ℝ) (k : ℕ) :
    Continuous (dysonTerm A B lam k) := by
  induction k with
  | zero =>
      simpa [dysonTerm] using continuous_flow_const A
  | succ k ih =>
      let C : E →L[ℂ] E := (-Complex.I) • ((lam : ℂ) • B)
      let f : ℝ → ℝ → E →L[ℂ] E := fun s u =>
        dysonTerm A B lam k (s - u) * C * flow A u
      have hf : Continuous (Function.uncurry f) := by
        have h1 : Continuous fun p : ℝ × ℝ =>
            dysonTerm A B lam k (p.1 - p.2) :=
          ih.comp (continuous_fst.sub continuous_snd)
        have h2 : Continuous fun p : ℝ × ℝ => flow A p.2 :=
          (continuous_flow_const A).comp continuous_snd
        have h3 : Continuous fun p : ℝ × ℝ =>
            dysonTerm A B lam k (p.1 - p.2) * C * flow A p.2 :=
          (h1.mul continuous_const).mul h2
        simpa [Function.uncurry, f] using h3
      have hcont : Continuous fun s : ℝ =>
          ∫ u in (0 : ℝ)..s, f s u := by
        simpa using intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
          (μ := volume) (f := f) (a₀ := 0) (s := fun s : ℝ => s)
          hf continuous_id
      simpa [dysonTerm, C, f] using hcont

private lemma integral_sub_pow (k : ℕ) (s : ℝ) :
    (∫ u in (0 : ℝ)..s, (s - u) ^ k) =
      s ^ (k + 1) / ((k + 1 : ℕ) : ℝ) := by
  have h := intervalIntegral.integral_comp_sub_left (fun x : ℝ => x ^ k) s
    (a := (0 : ℝ)) (b := s)
  simp only [sub_self, sub_zero] at h
  rw [h, integral_pow]
  simp

private theorem norm_dysonTerm_le (A B : E →L[ℂ] E) (hA : IsSelfAdjoint A)
    (lam : ℝ) (k : ℕ) : ∀ s : ℝ, 0 ≤ s →
      ‖dysonTerm A B lam k s‖ ≤
        (|lam| * ‖B‖ * s) ^ k / (k.factorial : ℝ) := by
  induction k with
  | zero =>
      intro s hs
      simp [dysonTerm]
      exact norm_flow_le_one hA s
  | succ k ih =>
      intro s hs
      let C : E →L[ℂ] E := (-Complex.I) • ((lam : ℂ) • B)
      have hnormC : ‖C‖ = |lam| * ‖B‖ := by
        dsimp only [C]
        rw [norm_smul, norm_neg, Complex.norm_I, one_mul, norm_smul,
          Complex.norm_real, Real.norm_eq_abs]
      have hcont_int : Continuous fun u : ℝ =>
          dysonTerm A B lam k (s - u) * C * flow A u :=
        (((continuous_dysonTerm A B lam k).comp
          (continuous_const.sub continuous_id)).mul continuous_const).mul
          ((continuous_flow_const A).comp continuous_id)
      have hint : IntervalIntegrable (fun u : ℝ =>
          dysonTerm A B lam k (s - u) * C * flow A u) volume 0 s :=
        hcont_int.intervalIntegrable _ _
      have hbound : ∀ u ∈ Set.Ioc (0 : ℝ) s,
          ‖dysonTerm A B lam k (s - u) * C * flow A u‖ ≤
            (|lam| * ‖B‖) ^ (k + 1) / (k.factorial : ℝ) * (s - u) ^ k :=
        fun u hu => by
          have hus : 0 ≤ s - u := by linarith [hu.2]
          have hG := ih (s - u) hus
          have hFA : ‖flow A u‖ ≤ 1 := norm_flow_le_one hA u
          calc ‖dysonTerm A B lam k (s - u) * C * flow A u‖
              ≤ (‖dysonTerm A B lam k (s - u)‖ * ‖C‖) * ‖flow A u‖ :=
                (norm_mul_le _ _).trans
                  (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
            _ ≤ ((|lam| * ‖B‖ * (s - u)) ^ k / (k.factorial : ℝ) *
                  (|lam| * ‖B‖)) * 1 := by
                refine mul_le_mul ?_ hFA (norm_nonneg _) (by positivity)
                refine mul_le_mul hG ?_ (norm_nonneg _) ?_
                · rw [hnormC]
                · positivity
            _ = (|lam| * ‖B‖) ^ (k + 1) / (k.factorial : ℝ) * (s - u) ^ k := by
                have hfac : (k.factorial : ℝ) ≠ 0 := by positivity
                field_simp [hfac]
                rw [mul_pow, pow_succ]
                ring
      have hgcont : Continuous fun u : ℝ =>
          (|lam| * ‖B‖) ^ (k + 1) / (k.factorial : ℝ) * (s - u) ^ k :=
        continuous_const.mul ((continuous_const.sub continuous_id).pow k)
      have hgint : IntervalIntegrable (fun u : ℝ =>
          (|lam| * ‖B‖) ^ (k + 1) / (k.factorial : ℝ) * (s - u) ^ k) volume 0 s :=
        hgcont.intervalIntegrable _ _
      have hres : ‖∫ u in (0 : ℝ)..s,
          dysonTerm A B lam k (s - u) * C * flow A u‖ ≤
          ∫ u in (0 : ℝ)..s,
            (|lam| * ‖B‖) ^ (k + 1) / (k.factorial : ℝ) * (s - u) ^ k :=
        intervalIntegral.norm_integral_le_of_norm_le (μ := volume) hs
          (Filter.Eventually.of_forall fun u hu => hbound u
            (by simpa [Set.uIoc_of_le hs] using hu)) hgint
      rw [show dysonTerm A B lam (k + 1) s =
          ∫ u in (0 : ℝ)..s,
            dysonTerm A B lam k (s - u) * C * flow A u from rfl]
      refine hres.trans_eq ?_
      rw [intervalIntegral.integral_const_mul, integral_sub_pow k s]
      have hfac : ((k + 1).factorial : ℝ) = ((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ) :=
        by rw [Nat.factorial_succ]; push_cast; ring
      rw [hfac]
      field_simp
      ring

private theorem sum_dysonTerm_succ (A B : E →L[ℂ] E) (lam : ℝ) (K : ℕ) :
    ∀ s : ℝ,
      (∑ k ∈ Finset.range (K + 1), dysonTerm A B lam k s) =
        flow A s + ∫ u in (0 : ℝ)..s,
          (∑ k ∈ Finset.range K, dysonTerm A B lam k (s - u)) *
            ((-Complex.I) • ((lam : ℂ) • B)) * flow A u := by
  induction K with
  | zero =>
      intro s
      simp [dysonTerm]
  | succ K ih =>
      intro s
      let C : E →L[ℂ] E := (-Complex.I) • ((lam : ℂ) • B)
      have hG : dysonTerm A B lam (K + 1) s =
          ∫ u in (0 : ℝ)..s,
            dysonTerm A B lam K (s - u) * C * flow A u := by
        rw [dysonTerm]
      rw [Finset.sum_range_succ, ih s, hG]
      have hcont_old : Continuous fun u : ℝ =>
          (∑ k ∈ Finset.range K, dysonTerm A B lam k (s - u)) * C * flow A u := by
        have hsum : Continuous fun u : ℝ =>
            ∑ k ∈ Finset.range K, dysonTerm A B lam k (s - u) := by
          refine continuous_finset_sum _ fun k _ => ?_
          exact (continuous_dysonTerm A B lam k).comp
            (continuous_const.sub continuous_id)
        exact (hsum.mul continuous_const).mul
          ((continuous_flow_const A).comp continuous_id)
      have hcont_new : Continuous fun u : ℝ =>
          dysonTerm A B lam K (s - u) * C * flow A u :=
        (((continuous_dysonTerm A B lam K).comp
          (continuous_const.sub continuous_id)).mul continuous_const).mul
          ((continuous_flow_const A).comp continuous_id)
      dsimp only [C] at hG hcont_old hcont_new ⊢
      rw [add_assoc, ← intervalIntegral.integral_add
        (hcont_old.intervalIntegrable _ _) (hcont_new.intervalIntegrable _ _)]
      congr 1
      apply intervalIntegral.integral_congr
      intro u hu
      dsimp only
      rw [Finset.sum_range_succ]
      simp only [add_mul]

set_option maxHeartbeats 800000 in
-- reason: the induction step expands the factorial and polynomial normalizations.
/-- **General-`K` Dyson remainder bound.**  For bounded self-adjoint `A` and `B`, the exact
flow of `A + λ B` differs from its `K`-th order Dyson expansion
`∑_{k=0}^K G_k(t)` by at most `(|λ| ‖B‖ t)^{K+1} / (K+1)!`.  For `K = 0` this is the
first-order Duhamel bound, and for `K = 1` it is `flow_perturbation_second_order`. -/
theorem flow_perturbation_dyson_remainder (A B : E →L[ℂ] E)
    (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B) :
    ∀ (K : ℕ) (t lam : ℝ), 0 ≤ t →
      ‖flow (A + (lam : ℂ) • B) t -
        ∑ k ∈ Finset.range (K + 1), dysonTerm A B lam k t‖ ≤
        (|lam| * ‖B‖ * t) ^ (K + 1) / ((K + 1).factorial : ℝ) := by
  intro K
  induction K with
  | zero =>
      intro t lam ht
      let C : E →L[ℂ] E := (-Complex.I) • ((lam : ℂ) • B)
      have hH : IsSelfAdjoint (A + (lam : ℂ) • B) :=
        isSelfAdjoint_add_real_smul hA hB lam
      have hD : flow (A + (lam : ℂ) • B) t - flow A t =
          ∫ u in (0 : ℝ)..t,
            flow (A + (lam : ℂ) • B) (t - u) * C * flow A u :=
        flow_add_sub_flow_eq_integral A ((lam : ℂ) • B) t
      have hnormC : ‖C‖ = |lam| * ‖B‖ := by
        dsimp only [C]
        rw [norm_smul, norm_neg, Complex.norm_I, one_mul, norm_smul,
          Complex.norm_real, Real.norm_eq_abs]
      have hcont_int : Continuous fun u : ℝ =>
          flow (A + (lam : ℂ) • B) (t - u) * C * flow A u := by
        refine Continuous.mul ?_ ?_
        · refine Continuous.mul ?_ continuous_const
          exact (continuous_flow_const (A + (lam : ℂ) • B)).comp
            (continuous_const.sub continuous_id)
        · exact (continuous_flow_const A).comp continuous_id
      have hint : IntervalIntegrable (fun u : ℝ =>
          flow (A + (lam : ℂ) • B) (t - u) * C * flow A u) volume 0 t :=
        hcont_int.intervalIntegrable _ _
      have hbound : ∀ u ∈ Set.Ioc (0 : ℝ) t,
          ‖flow (A + (lam : ℂ) • B) (t - u) * C * flow A u‖ ≤
            |lam| * ‖B‖ :=
        fun u hu => by
          have hD1 : ‖flow (A + (lam : ℂ) • B) (t - u)‖ ≤ 1 :=
            norm_flow_le_one hH (t - u)
          have hFA : ‖flow A u‖ ≤ 1 := norm_flow_le_one hA u
          calc ‖flow (A + (lam : ℂ) • B) (t - u) * C * flow A u‖
              ≤ (‖flow (A + (lam : ℂ) • B) (t - u)‖ * ‖C‖) * ‖flow A u‖ :=
                (norm_mul_le _ _).trans
                  (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
            _ ≤ (1 * (|lam| * ‖B‖)) * 1 := by
                refine mul_le_mul ?_ hFA (norm_nonneg _) (by positivity)
                exact mul_le_mul hD1 (le_of_eq hnormC) (norm_nonneg _) zero_le_one
            _ = |lam| * ‖B‖ := by ring
      have hconst_int : IntervalIntegrable (fun _ : ℝ => |lam| * ‖B‖)
          volume 0 t :=
        intervalIntegrable_const
      have hres : ‖∫ u in (0 : ℝ)..t,
          flow (A + (lam : ℂ) • B) (t - u) * C * flow A u‖ ≤
          ∫ _u in (0 : ℝ)..t, |lam| * ‖B‖ :=
        intervalIntegral.norm_integral_le_of_norm_le (μ := volume) ht
          (Filter.Eventually.of_forall fun u hu => hbound u
            (by simpa [Set.uIoc_of_le ht] using hu)) hconst_int
      have hInt : (∫ _u in (0 : ℝ)..t, |lam| * ‖B‖) = |lam| * ‖B‖ * t := by
        rw [intervalIntegral.integral_const]
        simp
        ring
      have hb : ‖flow (A + (lam : ℂ) • B) t - flow A t‖ ≤ |lam| * ‖B‖ * t := by
        rw [hD]
        exact hres.trans_eq hInt
      rw [Finset.sum_range_one, dysonTerm]
      have hgoal : (|lam| * ‖B‖ * t) ^ (0 + 1) / ((0 + 1).factorial : ℝ) =
          |lam| * ‖B‖ * t := by norm_num
      rw [hgoal]
      exact hb
  | succ K ih =>
      intro t lam ht
      let C : E →L[ℂ] E := (-Complex.I) • ((lam : ℂ) • B)
      have hH : IsSelfAdjoint (A + (lam : ℂ) • B) :=
        isSelfAdjoint_add_real_smul hA hB lam
      have hnormC : ‖C‖ = |lam| * ‖B‖ := by
        dsimp only [C]
        rw [norm_smul, norm_neg, Complex.norm_I, one_mul, norm_smul,
          Complex.norm_real, Real.norm_eq_abs]
      have hD : flow (A + (lam : ℂ) • B) t - flow A t =
          ∫ u in (0 : ℝ)..t,
            flow (A + (lam : ℂ) • B) (t - u) * C * flow A u :=
        flow_add_sub_flow_eq_integral A ((lam : ℂ) • B) t
      have hS := sum_dysonTerm_succ A B lam (K + 1) t
      have hS' : (∑ k ∈ Finset.range (K + 2), dysonTerm A B lam k t) -
          flow A t =
          ∫ u in (0 : ℝ)..t,
            (∑ k ∈ Finset.range (K + 1), dysonTerm A B lam k (t - u)) *
              C * flow A u := by
        rw [hS]
        abel
      let S : ℝ → E →L[ℂ] E := fun s =>
        ∑ k ∈ Finset.range (K + 1), dysonTerm A B lam k s
      let D : ℝ → E →L[ℂ] E := fun s => flow (A + (lam : ℂ) • B) s
      have hcontD : Continuous fun u : ℝ => D (t - u) * C * flow A u :=
        ((continuous_flow_const (A + (lam : ℂ) • B)).comp
          (continuous_const.sub continuous_id) |>.mul continuous_const).mul
          ((continuous_flow_const A).comp continuous_id)
      have hcontS : Continuous fun u : ℝ => S (t - u) * C * flow A u := by
        have hScont : Continuous fun u : ℝ => S (t - u) := by
          refine continuous_finset_sum _ fun k _ => ?_
          exact (continuous_dysonTerm A B lam k).comp
            (continuous_const.sub continuous_id)
        exact (hScont.mul continuous_const).mul
          ((continuous_flow_const A).comp continuous_id)
      have hrec : D t - (∑ k ∈ Finset.range (K + 2), dysonTerm A B lam k t) =
          ∫ u in (0 : ℝ)..t, (D (t - u) - S (t - u)) * C * flow A u := by
        have hpull : D t - (∑ k ∈ Finset.range (K + 2), dysonTerm A B lam k t) =
            (D t - flow A t) -
              ((∑ k ∈ Finset.range (K + 2), dysonTerm A B lam k t) - flow A t) :=
          by abel
        rw [hpull, hD, hS', ← intervalIntegral.integral_sub
          (hcontD.intervalIntegrable _ _) (hcontS.intervalIntegrable _ _)]
        apply intervalIntegral.integral_congr
        intro u hu
        dsimp only [D, S]
        rw [sub_mul, sub_mul]
      have hcont_int : Continuous fun u : ℝ =>
          (D (t - u) - S (t - u)) * C * flow A u :=
        (hcontD.sub hcontS)
      have hbound : ∀ u ∈ Set.Ioc (0 : ℝ) t,
          ‖(D (t - u) - S (t - u)) * C * flow A u‖ ≤
            (|lam| * ‖B‖) ^ (K + 1) / ((K + 1).factorial : ℝ) *
              (t - u) ^ (K + 1) * (|lam| * ‖B‖) :=
        fun u hu => by
          have htu : 0 ≤ t - u := by linarith [hu.2]
          have hR := ih (t - u) lam htu
          have hFA : ‖flow A u‖ ≤ 1 := norm_flow_le_one hA u
          have hRs : ‖D (t - u) - S (t - u)‖ ≤
              (|lam| * ‖B‖ * (t - u)) ^ (K + 1) / ((K + 1).factorial : ℝ) := by
            dsimp only [D, S]
            exact hR
          calc ‖(D (t - u) - S (t - u)) * C * flow A u‖
              ≤ (‖D (t - u) - S (t - u)‖ * ‖C‖) * ‖flow A u‖ :=
                (norm_mul_le _ _).trans
                  (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
            _ ≤ (((|lam| * ‖B‖ * (t - u)) ^ (K + 1) /
                  ((K + 1).factorial : ℝ)) * (|lam| * ‖B‖)) * 1 := by
                refine mul_le_mul ?_ hFA (norm_nonneg _) (by positivity)
                refine mul_le_mul hRs ?_ (norm_nonneg _) ?_
                · rw [hnormC]
                · positivity
            _ = (|lam| * ‖B‖) ^ (K + 1) / ((K + 1).factorial : ℝ) *
                  (t - u) ^ (K + 1) * (|lam| * ‖B‖) := by
                have hfac : ((K + 1).factorial : ℝ) ≠ 0 := by positivity
                rw [mul_pow]
                field_simp [hfac]
      have hgcont : Continuous fun u : ℝ =>
          (|lam| * ‖B‖) ^ (K + 1) / ((K + 1).factorial : ℝ) *
            (t - u) ^ (K + 1) * (|lam| * ‖B‖) :=
        (continuous_const.mul ((continuous_const.sub continuous_id).pow (K + 1))).mul
          continuous_const
      have hgint : IntervalIntegrable (fun u : ℝ =>
          (|lam| * ‖B‖) ^ (K + 1) / ((K + 1).factorial : ℝ) *
            (t - u) ^ (K + 1) * (|lam| * ‖B‖)) volume 0 t :=
        hgcont.intervalIntegrable _ _
      have hres : ‖∫ u in (0 : ℝ)..t,
          (D (t - u) - S (t - u)) * C * flow A u‖ ≤
          ∫ u in (0 : ℝ)..t,
            (|lam| * ‖B‖) ^ (K + 1) / ((K + 1).factorial : ℝ) *
              (t - u) ^ (K + 1) * (|lam| * ‖B‖) :=
        intervalIntegral.norm_integral_le_of_norm_le (μ := volume) ht
          (Filter.Eventually.of_forall fun u hu => hbound u
            (by simpa [Set.uIoc_of_le ht] using hu)) hgint
      rw [hrec]
      refine hres.trans_eq ?_
      have hcongr : (fun u : ℝ =>
          (|lam| * ‖B‖) ^ (K + 1) / ((K + 1).factorial : ℝ) *
            (t - u) ^ (K + 1) * (|lam| * ‖B‖)) =
          fun u : ℝ =>
            ((|lam| * ‖B‖) ^ (K + 1) / ((K + 1).factorial : ℝ) *
              (|lam| * ‖B‖)) * (t - u) ^ (K + 1) := by
        funext u
        ring
      rw [hcongr, intervalIntegral.integral_const_mul, integral_sub_pow (K + 1) t]
      have hfac : ((K + 2 : ℕ).factorial : ℝ) =
          ((K + 2 : ℕ) : ℝ) * ((K + 1 : ℕ) : ℝ) * (K.factorial : ℝ) := by
        rw [Nat.factorial_succ, Nat.factorial_succ]
        push_cast
        ring
      have hfac1 : ((K + 1).factorial : ℝ) =
          ((K + 1 : ℕ) : ℝ) * (K.factorial : ℝ) := by
        rw [Nat.factorial_succ]
        push_cast
        ring
      rw [hfac, hfac1]
      have hK : ((K + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hK2 : ((K + 2 : ℕ) : ℝ) ≠ 0 := by positivity
      have hfacnz : (K.factorial : ℝ) ≠ 0 := by positivity
      field_simp [hK, hK2, hfacnz]
      rw [mul_pow]
      ring

end DysonRemainder

end BookProof.Phi4.Perturbation
