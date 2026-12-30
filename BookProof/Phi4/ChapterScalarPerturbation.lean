import BookProof.Phi4.ChapterScalarSectorOps
import BookProof.Phi4.ChapterScalarWindows
import BookProof.Phi4.ChapterScalarSirkIntegration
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

/-- **Three-particle first-order tensor identity.**  The derivative at `λ = 0` of
the triple tensor product of the perturbed flow is the sum of the three first-order
insertions. -/
theorem threeParticle_first_order_tensor_identity (A B : E →L[ℂ] E)
    (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B) (t : ℝ) (ht : 0 ≤ t)
    (a b c : E) :
    HasDerivAt (fun lam : ℝ =>
        flow (A + (lam : ℂ) • B) t a ⊗ₜ[ℂ] flow (A + (lam : ℂ) • B) t b ⊗ₜ[ℂ]
          flow (A + (lam : ℂ) • B) t c)
      ((firstOrderDysonTerm A B t a) ⊗ₜ[ℂ] (flow A t b) ⊗ₜ[ℂ] (flow A t c) +
        (flow A t a) ⊗ₜ[ℂ] (firstOrderDysonTerm A B t b) ⊗ₜ[ℂ] (flow A t c) +
        (flow A t a) ⊗ₜ[ℂ] (flow A t b) ⊗ₜ[ℂ] (firstOrderDysonTerm A B t c)) 0 := by
  have hf := flow_perturbation_hasDerivAt A B hA hB t ht
  have hfa : HasDerivAt (fun lam : ℝ => flow (A + (lam : ℂ) • B) t a)
      (firstOrderDysonTerm A B t a) 0 :=
    hasDerivAt_apply_of_clm_hasDerivAt hf a
  have hfb : HasDerivAt (fun lam : ℝ => flow (A + (lam : ℂ) • B) t b)
      (firstOrderDysonTerm A B t b) 0 :=
    hasDerivAt_apply_of_clm_hasDerivAt hf b
  have hfc : HasDerivAt (fun lam : ℝ => flow (A + (lam : ℂ) • B) t c)
      (firstOrderDysonTerm A B t c) 0 :=
    hasDerivAt_apply_of_clm_hasDerivAt hf c
  have hfab := hasDerivAt_tmul (E₁ := E) (E₂ := E) hfa hfb
  have h := hasDerivAt_tmul hfab hfc
  simpa [Complex.ofReal_zero, zero_smul, add_zero, TensorProduct.add_tmul,
    TensorProduct.tmul_add, add_assoc] using h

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

private lemma integral_firstOrder_smul (A B : E →L[ℂ] E) (lam t : ℝ) :
    (∫ s in (0 : ℝ)..t,
      flow A (t - s) * ((-Complex.I) • ((lam : ℂ) • B)) * flow A s) =
      (lam : ℂ) • firstOrderDysonTerm A B t := by
  dsimp only [firstOrderDysonTerm]
  have hsm : ∀ s : ℝ,
      flow A (t - s) * ((-Complex.I) • ((lam : ℂ) • B)) * flow A s =
        (lam : ℂ) • (flow A (t - s) * ((-Complex.I) • B) * flow A s) := by
    intro s
    have h1 : (-Complex.I) • ((lam : ℂ) • B) = (lam : ℂ) • ((-Complex.I) • B) := by
      rw [smul_smul, smul_smul, mul_comm]
    rw [h1, mul_smul_comm, smul_mul_assoc]
  simp_rw [hsm]
  rw [intervalIntegral.integral_smul]

private lemma flow_firstRemainder_bound (A B : E →L[ℂ] E)
    (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B) (t lam : ℝ) (ht : 0 ≤ t) :
    ‖flow (A + (lam : ℂ) • B) t - flow A t -
        (lam : ℂ) • firstOrderDysonTerm A B t‖ ≤
      (|lam| * ‖B‖ * t) ^ 2 / 2 := by
  have h := flow_perturbation_second_order A B hA hB t lam ht
  rw [integral_firstOrder_smul] at h
  refine h.trans_eq ?_
  ring

private lemma firstOrderDysonTerm_norm_le (A B : E →L[ℂ] E) (hA : IsSelfAdjoint A)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖firstOrderDysonTerm A B t‖ ≤ ‖B‖ * t := by
  have h := norm_dysonTerm_le A B hA 1 1 t ht
  simpa [dysonTerm, firstOrderDysonTerm] using h

private lemma twoParticle_first_order_decomp
    (U U0 J : E →L[ℂ] E) (lam : ℂ) (a b : E) :
    U a ⊗ₜ[ℂ] U b -
      (U0 a ⊗ₜ[ℂ] U0 b + lam • (J a ⊗ₜ[ℂ] U0 b + U0 a ⊗ₜ[ℂ] J b)) =
    (U a - U0 a - lam • J a) ⊗ₜ[ℂ] U b +
      lam • (J a ⊗ₜ[ℂ] (U b - U0 b)) +
      U0 a ⊗ₜ[ℂ] (U b - U0 b - lam • J b) := by
  simp only [TensorProduct.add_tmul, TensorProduct.tmul_add,
    TensorProduct.neg_tmul, TensorProduct.tmul_neg,
    TensorProduct.smul_tmul, TensorProduct.tmul_smul,
    smul_add, sub_eq_add_neg]
  module

private lemma threeParticle_first_order_decomp
    (U U0 J : E →L[ℂ] E) (lam : ℂ) (a b c : E) :
    ((U a ⊗ₜ[ℂ] U b) ⊗ₜ[ℂ] U c) -
      (((U0 a ⊗ₜ[ℂ] U0 b) ⊗ₜ[ℂ] U0 c) +
        lam • ((((J a ⊗ₜ[ℂ] U0 b) ⊗ₜ[ℂ] U0 c) +
          ((U0 a ⊗ₜ[ℂ] J b) ⊗ₜ[ℂ] U0 c)) +
          ((U0 a ⊗ₜ[ℂ] U0 b) ⊗ₜ[ℂ] J c))) =
    ((U a ⊗ₜ[ℂ] U b) -
      (U0 a ⊗ₜ[ℂ] U0 b + lam • (J a ⊗ₜ[ℂ] U0 b + U0 a ⊗ₜ[ℂ] J b))) ⊗ₜ[ℂ] U c +
    (lam • ((J a ⊗ₜ[ℂ] U0 b + U0 a ⊗ₜ[ℂ] J b) ⊗ₜ[ℂ] (U c - U0 c))) +
    ((U0 a ⊗ₜ[ℂ] U0 b) ⊗ₜ[ℂ] (U c - U0 c - lam • J c)) := by
  simp only [TensorProduct.add_tmul, TensorProduct.tmul_add,
    TensorProduct.neg_tmul, TensorProduct.tmul_neg,
    TensorProduct.smul_tmul, TensorProduct.tmul_smul,
    smul_add, sub_eq_add_neg]
  module

/-- **Two-particle first-order remainder bound.**  For bounded self-adjoint `A, B`, the
tensor-square flow of `A + λ B` differs from its first-order `λ` expansion by at most
`(2 u² + u³ / 2) ‖a‖ ‖b‖`, where `u = |λ| ‖B‖ t`. -/
theorem twoParticle_first_order_remainder (A B : E →L[ℂ] E)
    (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B) (t lam : ℝ) (ht : 0 ≤ t)
    (a b : E) :
    ‖flow (A + (lam : ℂ) • B) t a ⊗ₜ[ℂ] flow (A + (lam : ℂ) • B) t b -
        ((flow A t a) ⊗ₜ[ℂ] (flow A t b) +
          (lam : ℂ) • ((firstOrderDysonTerm A B t a) ⊗ₜ[ℂ] (flow A t b) +
            (flow A t a) ⊗ₜ[ℂ] (firstOrderDysonTerm A B t b)))‖ ≤
      (2 * (|lam| * ‖B‖ * t) ^ 2 + (|lam| * ‖B‖ * t) ^ 3 / 2) *
        (‖a‖ * ‖b‖) := by
  set U : E →L[ℂ] E := flow (A + (lam : ℂ) • B) t with hUdef
  set U0 : E →L[ℂ] E := flow A t with hU0def
  set J : E →L[ℂ] E := firstOrderDysonTerm A B t with hJdef
  set u : ℝ := |lam| * ‖B‖ * t with hudef
  have hu : 0 ≤ u := by positivity
  have hU : IsSelfAdjoint (A + (lam : ℂ) • B) := isSelfAdjoint_add_real_smul hA hB lam
  have hrem := flow_firstRemainder_bound A B hA hB t lam ht
  have hJnorm : ‖J‖ ≤ ‖B‖ * t :=
    firstOrderDysonTerm_norm_le A B hA ht
  have hremU : ‖U - U0 - (lam : ℂ) • J‖ ≤ u ^ 2 / 2 := by
    simpa [U, U0, J, u] using hrem
  have hda : ‖U a - U0 a - (lam : ℂ) • J a‖ ≤ u ^ 2 / 2 * ‖a‖ := by
    have hsub : U a - U0 a - (lam : ℂ) • J a = (U - U0 - (lam : ℂ) • J) a := by
      simp [ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply]
    rw [hsub]
    calc ‖(U - U0 - (lam : ℂ) • J) a‖
        ≤ ‖U - U0 - (lam : ℂ) • J‖ * ‖a‖ := ContinuousLinearMap.le_opNorm _ a
      _ ≤ (u ^ 2 / 2) * ‖a‖ :=
          mul_le_mul_of_nonneg_right hremU (norm_nonneg a)
  have hdb : ‖U b - U0 b - (lam : ℂ) • J b‖ ≤ u ^ 2 / 2 * ‖b‖ := by
    have hsub : U b - U0 b - (lam : ℂ) • J b = (U - U0 - (lam : ℂ) • J) b := by
      simp [ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply]
    rw [hsub]
    calc ‖(U - U0 - (lam : ℂ) • J) b‖
        ≤ ‖U - U0 - (lam : ℂ) • J‖ * ‖b‖ := ContinuousLinearMap.le_opNorm _ b
      _ ≤ (u ^ 2 / 2) * ‖b‖ :=
          mul_le_mul_of_nonneg_right hremU (norm_nonneg b)
  have hJa : ‖J a‖ ≤ (‖B‖ * t) * ‖a‖ :=
    (ContinuousLinearMap.le_opNorm J a).trans
      (mul_le_mul_of_nonneg_right hJnorm (norm_nonneg a))
  have hJb : ‖J b‖ ≤ (‖B‖ * t) * ‖b‖ :=
    (ContinuousLinearMap.le_opNorm J b).trans
      (mul_le_mul_of_nonneg_right hJnorm (norm_nonneg b))
  have hUa : ‖U a‖ = ‖a‖ := norm_flow_apply hU t a
  have hUb : ‖U b‖ = ‖b‖ := norm_flow_apply hU t b
  have hU0a : ‖U0 a‖ = ‖a‖ := norm_flow_apply hA t a
  have hU0b : ‖U0 b‖ = ‖b‖ := norm_flow_apply hA t b
  have hUb_diff : ‖U b - U0 b‖ ≤ (u + u ^ 2 / 2) * ‖b‖ := by
    have hdecomp : U b - U0 b = (U b - U0 b - (lam : ℂ) • J b) +
        (lam : ℂ) • J b := by abel
    rw [hdecomp]
    calc ‖(U b - U0 b - (lam : ℂ) • J b) + (lam : ℂ) • J b‖
        ≤ ‖U b - U0 b - (lam : ℂ) • J b‖ + ‖(lam : ℂ) • J b‖ := norm_add_le _ _
      _ ≤ u ^ 2 / 2 * ‖b‖ + |lam| * ((‖B‖ * t) * ‖b‖) := by
          refine add_le_add hdb ?_
          rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left hJb (abs_nonneg lam)
      _ = (u + u ^ 2 / 2) * ‖b‖ := by
          dsimp only [u]
          ring
  have hdec : U a ⊗ₜ[ℂ] U b -
        ((U0 a) ⊗ₜ[ℂ] (U0 b) +
          (lam : ℂ) • ((J a) ⊗ₜ[ℂ] (U0 b) + (U0 a) ⊗ₜ[ℂ] (J b))) =
      (U a - U0 a - (lam : ℂ) • J a) ⊗ₜ[ℂ] U b +
        (lam : ℂ) • ((J a) ⊗ₜ[ℂ] (U b - U0 b)) +
        (U0 a) ⊗ₜ[ℂ] (U b - U0 b - (lam : ℂ) • J b) :=
    twoParticle_first_order_decomp U U0 J (lam : ℂ) a b
  have h1 : ‖(U a - U0 a - (lam : ℂ) • J a) ⊗ₜ[ℂ] U b‖ ≤
      (u ^ 2 / 2) * (‖a‖ * ‖b‖) := by
    rw [TensorProduct.norm_tmul, hUb]
    calc ‖U a - U0 a - (lam : ℂ) • J a‖ * ‖b‖
        ≤ (u ^ 2 / 2 * ‖a‖) * ‖b‖ := mul_le_mul_of_nonneg_right hda (norm_nonneg b)
      _ = (u ^ 2 / 2) * (‖a‖ * ‖b‖) := by ring
  have h2 : ‖(lam : ℂ) • ((J a) ⊗ₜ[ℂ] (U b - U0 b))‖ ≤
      (u ^ 2 + u ^ 3 / 2) * (‖a‖ * ‖b‖) := by
    rw [norm_smul, TensorProduct.norm_tmul, Complex.norm_real, Real.norm_eq_abs]
    have hinner : ‖J a‖ * ‖U b - U0 b‖ ≤
        ((‖B‖ * t) * ‖a‖) * ((u + u ^ 2 / 2) * ‖b‖) :=
      mul_le_mul hJa hUb_diff (norm_nonneg _) (by positivity)
    calc |lam| * (‖J a‖ * ‖U b - U0 b‖)
        ≤ |lam| * (((‖B‖ * t) * ‖a‖) * ((u + u ^ 2 / 2) * ‖b‖)) :=
          mul_le_mul_of_nonneg_left hinner (abs_nonneg lam)
      _ = (u ^ 2 + u ^ 3 / 2) * (‖a‖ * ‖b‖) := by
          dsimp only [u]
          ring
  have h3 : ‖(U0 a) ⊗ₜ[ℂ] (U b - U0 b - (lam : ℂ) • J b)‖ ≤
      (u ^ 2 / 2) * (‖a‖ * ‖b‖) := by
    rw [TensorProduct.norm_tmul, hU0a]
    calc ‖a‖ * ‖U b - U0 b - (lam : ℂ) • J b‖
        ≤ ‖a‖ * (u ^ 2 / 2 * ‖b‖) :=
          mul_le_mul_of_nonneg_left hdb (norm_nonneg a)
      _ = (u ^ 2 / 2) * (‖a‖ * ‖b‖) := by ring
  have hmain : ‖U a ⊗ₜ[ℂ] U b -
        ((U0 a) ⊗ₜ[ℂ] (U0 b) +
          (lam : ℂ) • ((J a) ⊗ₜ[ℂ] (U0 b) + (U0 a) ⊗ₜ[ℂ] (J b)))‖ ≤
      (2 * u ^ 2 + u ^ 3 / 2) * (‖a‖ * ‖b‖) := by
    rw [hdec]
    calc ‖(U a - U0 a - (lam : ℂ) • J a) ⊗ₜ[ℂ] U b +
          (lam : ℂ) • ((J a) ⊗ₜ[ℂ] (U b - U0 b)) +
            (U0 a) ⊗ₜ[ℂ] (U b - U0 b - (lam : ℂ) • J b)‖
        ≤ ‖(U a - U0 a - (lam : ℂ) • J a) ⊗ₜ[ℂ] U b +
              (lam : ℂ) • ((J a) ⊗ₜ[ℂ] (U b - U0 b))‖ +
            ‖(U0 a) ⊗ₜ[ℂ] (U b - U0 b - (lam : ℂ) • J b)‖ := norm_add_le _ _
      _ ≤ (‖(U a - U0 a - (lam : ℂ) • J a) ⊗ₜ[ℂ] U b‖ +
              ‖(lam : ℂ) • ((J a) ⊗ₜ[ℂ] (U b - U0 b))‖) +
            ‖(U0 a) ⊗ₜ[ℂ] (U b - U0 b - (lam : ℂ) • J b)‖ := by
          gcongr
          exact norm_add_le _ _
      _ ≤ ((u ^ 2 / 2) * (‖a‖ * ‖b‖) + (u ^ 2 + u ^ 3 / 2) * (‖a‖ * ‖b‖)) +
            (u ^ 2 / 2) * (‖a‖ * ‖b‖) := by gcongr
      _ = (2 * u ^ 2 + u ^ 3 / 2) * (‖a‖ * ‖b‖) := by ring
  simpa [U, U0, J, u] using hmain

set_option maxHeartbeats 800000 in
-- reason: the triple tensor decomposition and its three norm estimates elaborate in one step.
/-- **Three-particle first-order remainder bound.**  For bounded self-adjoint `A, B`,
the triple tensor-product flow of `A + λ B` differs from its first-order `λ` expansion
by at most `((9/2) u² + (3/2) u³) ‖a‖ ‖b‖ ‖c‖`, where `u = |λ| ‖B‖ t`. -/
theorem threeParticle_first_order_remainder (A B : E →L[ℂ] E)
    (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B) (t lam : ℝ) (ht : 0 ≤ t)
    (a b c : E) :
    ‖((flow (A + (lam : ℂ) • B) t a ⊗ₜ[ℂ]
          flow (A + (lam : ℂ) • B) t b) ⊗ₜ[ℂ]
        flow (A + (lam : ℂ) • B) t c) -
      (((flow A t a) ⊗ₜ[ℂ] (flow A t b)) ⊗ₜ[ℂ] (flow A t c) +
        (lam : ℂ) • ((((firstOrderDysonTerm A B t a) ⊗ₜ[ℂ] (flow A t b)) ⊗ₜ[ℂ]
            (flow A t c)) +
          (((flow A t a) ⊗ₜ[ℂ] (firstOrderDysonTerm A B t b)) ⊗ₜ[ℂ]
            (flow A t c)) +
          (((flow A t a) ⊗ₜ[ℂ] (flow A t b)) ⊗ₜ[ℂ]
            (firstOrderDysonTerm A B t c))))‖ ≤
      ((9 / 2 : ℝ) * (|lam| * ‖B‖ * t) ^ 2 +
          (3 / 2 : ℝ) * (|lam| * ‖B‖ * t) ^ 3) *
        (‖a‖ * ‖b‖ * ‖c‖) := by
  set U : E →L[ℂ] E := flow (A + (lam : ℂ) • B) t with hUdef
  set U0 : E →L[ℂ] E := flow A t with hU0def
  set J : E →L[ℂ] E := firstOrderDysonTerm A B t with hJdef
  set u : ℝ := |lam| * ‖B‖ * t with hudef
  have hu : 0 ≤ u := by positivity
  have hU : IsSelfAdjoint (A + (lam : ℂ) • B) := isSelfAdjoint_add_real_smul hA hB lam
  have hrem := flow_firstRemainder_bound A B hA hB t lam ht
  have hJnorm : ‖J‖ ≤ ‖B‖ * t :=
    firstOrderDysonTerm_norm_le A B hA ht
  have hremU : ‖U - U0 - (lam : ℂ) • J‖ ≤ u ^ 2 / 2 := by
    simpa [U, U0, J, u] using hrem
  have hda : ‖U a - U0 a - (lam : ℂ) • J a‖ ≤ u ^ 2 / 2 * ‖a‖ := by
    have hsub : U a - U0 a - (lam : ℂ) • J a = (U - U0 - (lam : ℂ) • J) a := by
      simp [ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply]
    rw [hsub]
    calc ‖(U - U0 - (lam : ℂ) • J) a‖
        ≤ ‖U - U0 - (lam : ℂ) • J‖ * ‖a‖ := ContinuousLinearMap.le_opNorm _ a
      _ ≤ (u ^ 2 / 2) * ‖a‖ :=
          mul_le_mul_of_nonneg_right hremU (norm_nonneg a)
  have hdb : ‖U b - U0 b - (lam : ℂ) • J b‖ ≤ u ^ 2 / 2 * ‖b‖ := by
    have hsub : U b - U0 b - (lam : ℂ) • J b = (U - U0 - (lam : ℂ) • J) b := by
      simp [ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply]
    rw [hsub]
    calc ‖(U - U0 - (lam : ℂ) • J) b‖
        ≤ ‖U - U0 - (lam : ℂ) • J‖ * ‖b‖ := ContinuousLinearMap.le_opNorm _ b
      _ ≤ (u ^ 2 / 2) * ‖b‖ :=
          mul_le_mul_of_nonneg_right hremU (norm_nonneg b)
  have hdc : ‖U c - U0 c - (lam : ℂ) • J c‖ ≤ u ^ 2 / 2 * ‖c‖ := by
    have hsub : U c - U0 c - (lam : ℂ) • J c = (U - U0 - (lam : ℂ) • J) c := by
      simp [ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply]
    rw [hsub]
    calc ‖(U - U0 - (lam : ℂ) • J) c‖
        ≤ ‖U - U0 - (lam : ℂ) • J‖ * ‖c‖ := ContinuousLinearMap.le_opNorm _ c
      _ ≤ (u ^ 2 / 2) * ‖c‖ :=
          mul_le_mul_of_nonneg_right hremU (norm_nonneg c)
  have hJa : ‖J a‖ ≤ (‖B‖ * t) * ‖a‖ :=
    (ContinuousLinearMap.le_opNorm J a).trans
      (mul_le_mul_of_nonneg_right hJnorm (norm_nonneg a))
  have hJb : ‖J b‖ ≤ (‖B‖ * t) * ‖b‖ :=
    (ContinuousLinearMap.le_opNorm J b).trans
      (mul_le_mul_of_nonneg_right hJnorm (norm_nonneg b))
  have hJc : ‖J c‖ ≤ (‖B‖ * t) * ‖c‖ :=
    (ContinuousLinearMap.le_opNorm J c).trans
      (mul_le_mul_of_nonneg_right hJnorm (norm_nonneg c))
  have hUa : ‖U a‖ = ‖a‖ := norm_flow_apply hU t a
  have hUb : ‖U b‖ = ‖b‖ := norm_flow_apply hU t b
  have hUc : ‖U c‖ = ‖c‖ := norm_flow_apply hU t c
  have hU0a : ‖U0 a‖ = ‖a‖ := norm_flow_apply hA t a
  have hU0b : ‖U0 b‖ = ‖b‖ := norm_flow_apply hA t b
  have hU0c : ‖U0 c‖ = ‖c‖ := norm_flow_apply hA t c
  have hUc_diff : ‖U c - U0 c‖ ≤ (u + u ^ 2 / 2) * ‖c‖ := by
    have hdecomp : U c - U0 c = (U c - U0 c - (lam : ℂ) • J c) +
        (lam : ℂ) • J c := by abel
    rw [hdecomp]
    calc ‖(U c - U0 c - (lam : ℂ) • J c) + (lam : ℂ) • J c‖
        ≤ ‖U c - U0 c - (lam : ℂ) • J c‖ + ‖(lam : ℂ) • J c‖ := norm_add_le _ _
      _ ≤ u ^ 2 / 2 * ‖c‖ + |lam| * ((‖B‖ * t) * ‖c‖) := by
          refine add_le_add hdc ?_
          rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left hJc (abs_nonneg lam)
      _ = (u + u ^ 2 / 2) * ‖c‖ := by
          dsimp only [u]
          ring
  have hE2 : ‖(U a ⊗ₜ[ℂ] U b) -
      ((U0 a ⊗ₜ[ℂ] U0 b) +
        (lam : ℂ) • ((J a ⊗ₜ[ℂ] U0 b) + (U0 a ⊗ₜ[ℂ] J b)))‖ ≤
      (2 * u ^ 2 + u ^ 3 / 2) * (‖a‖ * ‖b‖) := by
    have h := twoParticle_first_order_remainder A B hA hB t lam ht a b
    simpa [U, U0, J, u] using h
  have hP2 : ‖J a ⊗ₜ[ℂ] U0 b + U0 a ⊗ₜ[ℂ] J b‖ ≤
      2 * (‖B‖ * t) * (‖a‖ * ‖b‖) := by
    calc ‖J a ⊗ₜ[ℂ] U0 b + U0 a ⊗ₜ[ℂ] J b‖
        ≤ ‖J a ⊗ₜ[ℂ] U0 b‖ + ‖U0 a ⊗ₜ[ℂ] J b‖ := norm_add_le _ _
      _ = ‖J a‖ * ‖U0 b‖ + ‖U0 a‖ * ‖J b‖ := by
          rw [TensorProduct.norm_tmul, TensorProduct.norm_tmul]
      _ ≤ ((‖B‖ * t) * ‖a‖) * ‖b‖ + ‖a‖ * ((‖B‖ * t) * ‖b‖) := by
          rw [hU0a, hU0b]
          exact add_le_add (mul_le_mul_of_nonneg_right hJa (norm_nonneg b))
            (mul_le_mul_of_nonneg_left hJb (norm_nonneg a))
      _ = 2 * (‖B‖ * t) * (‖a‖ * ‖b‖) := by ring
  have hdec := threeParticle_first_order_decomp U U0 J (lam : ℂ) a b c
  have h1 : ‖((U a ⊗ₜ[ℂ] U b) -
      ((U0 a ⊗ₜ[ℂ] U0 b) +
        (lam : ℂ) • ((J a ⊗ₜ[ℂ] U0 b) + (U0 a ⊗ₜ[ℂ] J b)))) ⊗ₜ[ℂ] U c‖ ≤
      (2 * u ^ 2 + u ^ 3 / 2) * (‖a‖ * ‖b‖ * ‖c‖) := by
    rw [TensorProduct.norm_tmul, hUc]
    calc ‖(U a ⊗ₜ[ℂ] U b) -
          ((U0 a ⊗ₜ[ℂ] U0 b) +
            (lam : ℂ) • ((J a ⊗ₜ[ℂ] U0 b) + (U0 a ⊗ₜ[ℂ] J b)))‖ * ‖c‖
        ≤ ((2 * u ^ 2 + u ^ 3 / 2) * (‖a‖ * ‖b‖)) * ‖c‖ :=
          mul_le_mul_of_nonneg_right hE2 (norm_nonneg c)
      _ = (2 * u ^ 2 + u ^ 3 / 2) * (‖a‖ * ‖b‖ * ‖c‖) := by ring
  have h2 : ‖(lam : ℂ) • ((J a ⊗ₜ[ℂ] U0 b + U0 a ⊗ₜ[ℂ] J b) ⊗ₜ[ℂ]
        (U c - U0 c))‖ ≤ (2 * u ^ 2 + u ^ 3) * (‖a‖ * ‖b‖ * ‖c‖) := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, TensorProduct.norm_tmul]
    have hprod : ‖J a ⊗ₜ[ℂ] U0 b + U0 a ⊗ₜ[ℂ] J b‖ * ‖U c - U0 c‖ ≤
        (2 * (‖B‖ * t) * (‖a‖ * ‖b‖)) * ((u + u ^ 2 / 2) * ‖c‖) :=
      mul_le_mul hP2 hUc_diff (norm_nonneg _) (by positivity)
    calc |lam| * (‖J a ⊗ₜ[ℂ] U0 b + U0 a ⊗ₜ[ℂ] J b‖ * ‖U c - U0 c‖)
        ≤ |lam| * ((2 * (‖B‖ * t) * (‖a‖ * ‖b‖)) * ((u + u ^ 2 / 2) * ‖c‖)) :=
          mul_le_mul_of_nonneg_left hprod (abs_nonneg lam)
      _ = (2 * u ^ 2 + u ^ 3) * (‖a‖ * ‖b‖ * ‖c‖) := by
          dsimp only [u]
          ring
  have h3 : ‖(U0 a ⊗ₜ[ℂ] U0 b) ⊗ₜ[ℂ] (U c - U0 c - (lam : ℂ) • J c)‖ ≤
      (u ^ 2 / 2) * (‖a‖ * ‖b‖ * ‖c‖) := by
    rw [TensorProduct.norm_tmul, TensorProduct.norm_tmul, hU0a, hU0b]
    calc (‖a‖ * ‖b‖) * ‖U c - U0 c - (lam : ℂ) • J c‖
        ≤ (‖a‖ * ‖b‖) * (u ^ 2 / 2 * ‖c‖) :=
          mul_le_mul_of_nonneg_left hdc (by positivity)
      _ = (u ^ 2 / 2) * (‖a‖ * ‖b‖ * ‖c‖) := by ring
  have hmain : ‖((U a ⊗ₜ[ℂ] U b) ⊗ₜ[ℂ] U c) -
      (((U0 a ⊗ₜ[ℂ] U0 b) ⊗ₜ[ℂ] U0 c) +
        (lam : ℂ) • ((((J a ⊗ₜ[ℂ] U0 b) ⊗ₜ[ℂ] U0 c) +
          ((U0 a ⊗ₜ[ℂ] J b) ⊗ₜ[ℂ] U0 c)) +
          ((U0 a ⊗ₜ[ℂ] U0 b) ⊗ₜ[ℂ] J c)))‖ ≤
      ((9 / 2 : ℝ) * u ^ 2 + (3 / 2 : ℝ) * u ^ 3) *
        (‖a‖ * ‖b‖ * ‖c‖) := by
    rw [hdec]
    calc ‖((U a ⊗ₜ[ℂ] U b) -
            ((U0 a ⊗ₜ[ℂ] U0 b) +
              (lam : ℂ) • ((J a ⊗ₜ[ℂ] U0 b) + (U0 a ⊗ₜ[ℂ] J b)))) ⊗ₜ[ℂ] U c +
          (lam : ℂ) • ((J a ⊗ₜ[ℂ] U0 b + U0 a ⊗ₜ[ℂ] J b) ⊗ₜ[ℂ] (U c - U0 c)) +
            ((U0 a ⊗ₜ[ℂ] U0 b) ⊗ₜ[ℂ] (U c - U0 c - (lam : ℂ) • J c))‖
        ≤ ‖((U a ⊗ₜ[ℂ] U b) -
              ((U0 a ⊗ₜ[ℂ] U0 b) +
                (lam : ℂ) • ((J a ⊗ₜ[ℂ] U0 b) + (U0 a ⊗ₜ[ℂ] J b)))) ⊗ₜ[ℂ] U c +
            (lam : ℂ) • ((J a ⊗ₜ[ℂ] U0 b + U0 a ⊗ₜ[ℂ] J b) ⊗ₜ[ℂ]
              (U c - U0 c))‖ +
          ‖(U0 a ⊗ₜ[ℂ] U0 b) ⊗ₜ[ℂ] (U c - U0 c - (lam : ℂ) • J c)‖ :=
          norm_add_le _ _
      _ ≤ (‖((U a ⊗ₜ[ℂ] U b) -
              ((U0 a ⊗ₜ[ℂ] U0 b) +
                (lam : ℂ) • ((J a ⊗ₜ[ℂ] U0 b) + (U0 a ⊗ₜ[ℂ] J b)))) ⊗ₜ[ℂ] U c‖ +
            ‖(lam : ℂ) • ((J a ⊗ₜ[ℂ] U0 b + U0 a ⊗ₜ[ℂ] J b) ⊗ₜ[ℂ]
              (U c - U0 c))‖) +
          ‖(U0 a ⊗ₜ[ℂ] U0 b) ⊗ₜ[ℂ] (U c - U0 c - (lam : ℂ) • J c)‖ := by
          gcongr
          exact norm_add_le _ _
      _ ≤ ((2 * u ^ 2 + u ^ 3 / 2) * (‖a‖ * ‖b‖ * ‖c‖) +
              (2 * u ^ 2 + u ^ 3) * (‖a‖ * ‖b‖ * ‖c‖)) +
            (u ^ 2 / 2) * (‖a‖ * ‖b‖ * ‖c‖) := by gcongr
      _ = ((9 / 2 : ℝ) * u ^ 2 + (3 / 2 : ℝ) * u ^ 3) *
            (‖a‖ * ‖b‖ * ‖c‖) := by ring
  simpa [U, U0, J, u] using hmain

end DysonRemainder

/-! ## Finite-window Dyson lift of the unbounded continuous model -/

section WindowDyson

open BookProof.BrstLeakage BookProof.BrstUnboundedLeakage
open BookProof.HermiteProductCore BookProof.YangMillsHermite
open BookProof.HermiteLadder
open MvPolynomial

/-- The wall polynomial `φ² - v²` of the continuous scalar model. -/
noncomputable def phi4WallPoly (v : ℝ) : MvPolynomial (Fin 4) ℂ :=
  X 0 ^ 2 - MvPolynomial.C ((v ^ 2 : ℝ) : ℂ)

/-- **Coupling split on the polynomial core.**  Two scalar models with the same
vacuum expectation value differ in their Hamiltonian polynomial by
`((λ₁ - λ₀) / 4) • ((φ² - v²) · ((φ² - v²) ·))`. -/
lemma phi4PolyForm_split (p0 p1 : Parameters) (hv : p1.vev = p0.vev)
    (q : MvPolynomial (Fin 4) ℂ) :
    (((1 / 2 : ℝ) : ℂ) • ((∑ i : Fin 1, momOp ((momContModel p1).momentum i)
        (momOp ((momContModel p1).momentum i) q)) +
        ∑ j : Fin 4, (momContModel p1).form j * ((momContModel p1).form j * q)))
    - (((1 / 2 : ℝ) : ℂ) • ((∑ i : Fin 1, momOp ((momContModel p0).momentum i)
        (momOp ((momContModel p0).momentum i) q)) +
        ∑ j : Fin 4, (momContModel p0).form j * ((momContModel p0).form j * q)))
    = (((p1.coupling - p0.coupling) / 4 : ℝ) : ℂ) •
        (phi4WallPoly p1.vev * (phi4WallPoly p1.vev * q)) := by
  have h0 : ∀ p : Parameters,
      (momContModel p).form 0 = wall 0 (Real.sqrt (p.coupling / 2)) (p.vev ^ 2) :=
    fun p => rfl
  have h1 : ∀ p : Parameters, (momContModel p).form 1 = (X 1 * X 0 : MvPolynomial (Fin 4) ℂ) :=
    fun p => rfl
  have h2 : ∀ p : Parameters, (momContModel p).form 2 = (X 2 * X 0 : MvPolynomial (Fin 4) ℂ) :=
    fun p => rfl
  have h3 : ∀ p : Parameters, (momContModel p).form 3 = (X 3 * X 0 : MvPolynomial (Fin 4) ℂ) :=
    fun p => rfl
  have hm : ∀ p : Parameters, (momContModel p).momentum 0 = 0 := fun p => rfl
  simp only [Fin.sum_univ_one, hm, Fin.sum_univ_four]
  rw [h0 p1, h1 p1, h2 p1, h3 p1, h0 p0, h1 p0, h2 p0, h3 p0]
  simp only [wall, phi4WallPoly, smul_eq_C_mul, hv]
  apply MvPolynomial.funext
  intro x
  simp only [map_sub, map_add, map_mul, map_pow, MvPolynomial.eval_X, MvPolynomial.eval_C]
  ring_nf
  have hp1 : ((Real.sqrt (p1.coupling * (1 / 2)) : ℝ) : ℂ) ^ 2 =
      ((p1.coupling * (1 / 2) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt
      (mul_pos p1.coupling_pos (by norm_num : (0 : ℝ) < 1 / 2)).le]
  have hp0 : ((Real.sqrt (p0.coupling * (1 / 2)) : ℝ) : ℂ) ^ 2 =
      ((p0.coupling * (1 / 2) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt
      (mul_pos p0.coupling_pos (by norm_num : (0 : ℝ) < 1 / 2)).le]
  rw [hp1, hp0]
  push_cast
  ring

/-- The bounded Galerkin compression of the unbounded inner Hamiltonian on the
finite-degree polynomial window `polyWindow 4 C`. -/
noncomputable def phi4WindowTrunc (p : Parameters) (C : ℕ) : L2d 4 →L[ℂ] L2d 4 :=
  BookProof.BrstUnboundedLeakage.truncGen (innerSelfAdjoint p) (polyWindow 4 C)
    (polyWindow_le_domain p C)

lemma phi4WindowTrunc_selfAdjoint (p : Parameters) (C : ℕ) :
    IsSelfAdjoint (phi4WindowTrunc p C) :=
  BookProof.BrstUnboundedLeakage.truncGen_isSelfAdjoint _ _ _

set_option maxHeartbeats 800000 in
-- reason: the compressed-window statement elaborates against the unbounded model.
/-- **Window coupling-difference action.**  On a degree-`C` core vector the
difference of two coupling compressions equals the compressed wall operator,
scaled by `(λ₁ - λ₀) / 4`. -/
lemma phi4WindowTrunc_sub_apply (p0 p1 : Parameters) (C : ℕ)
    (hv : p1.vev = p0.vev) {q : MvPolynomial (Fin 4) ℂ} (hq : q.totalDegree ≤ C) :
    (phi4WindowTrunc p1 C - phi4WindowTrunc p0 C) (pgLp q) =
      (((p1.coupling - p0.coupling) / 4 : ℝ) : ℂ) •
        BookProof.BrstUnboundedLeakage.projOp (polyWindow 4 C)
          (pgLp (phi4WallPoly p1.vev * (phi4WallPoly p1.vev * q))) := by
  set V := polyWindow 4 C
  have hxV : pgLp q ∈ V := pgLp_mem_polyWindow hq
  have hcore : pgLp q ∈ polyGaussCore (d := 4) := pgLp_mem_core q
  have hop : ∀ p : Parameters,
      (innerSelfAdjoint p).op ⟨pgLp q, polyWindow_le_domain p C hxV⟩ =
        pgLp (((1 / 2 : ℝ) : ℂ) • ((∑ i : Fin 1, momOp ((momContModel p).momentum i)
          (momOp ((momContModel p).momentum i) q)) +
          ∑ j : Fin 4, (momContModel p).form j * ((momContModel p).form j * q))) := by
    intro p
    obtain ⟨hdom, hval⟩ := (innerStoneFlow_isSelfAdjointExtension p).1
      ⟨pgLp q, hcore⟩
    have hsub : (⟨pgLp q, polyWindow_le_domain p C hxV⟩ :
        (innerSelfAdjoint p).domain) = ⟨pgLp q, hdom⟩ := Subtype.ext rfl
    rw [hsub, hval, Model.innerHam_pgLp]
  have htr : ∀ (T : BookProof.ChapterStoneResolvent.UnboundedSelfAdjoint (L2d 4))
      (hV : V ≤ T.domain),
      BookProof.BrstUnboundedLeakage.truncGen T V hV (pgLp q) =
        BookProof.BrstUnboundedLeakage.projOp V (T.op ⟨pgLp q, hV hxV⟩) := by
    intro T hV
    simp only [BookProof.BrstUnboundedLeakage.truncGen,
      ContinuousLinearMap.comp_apply]
    rw [BookProof.BrstUnboundedLeakage.opProj_apply_of_mem T V hV hxV]
  rw [ContinuousLinearMap.sub_apply]
  simp only [phi4WindowTrunc]
  rw [htr (innerSelfAdjoint p1) (polyWindow_le_domain p1 C),
    htr (innerSelfAdjoint p0) (polyWindow_le_domain p0 C)]
  change BookProof.BrstUnboundedLeakage.projOp V
      ((innerSelfAdjoint p1).op ⟨pgLp q, polyWindow_le_domain p1 C hxV⟩) -
    BookProof.BrstUnboundedLeakage.projOp V
      ((innerSelfAdjoint p0).op ⟨pgLp q, polyWindow_le_domain p0 C hxV⟩) = _
  rw [← map_sub (BookProof.BrstUnboundedLeakage.projOp V), hop p1, hop p0]
  have hlin : pgLp (((1 / 2 : ℝ) : ℂ) • ((∑ i : Fin 1, momOp ((momContModel p1).momentum i)
        (momOp ((momContModel p1).momentum i) q)) +
        ∑ j : Fin 4, (momContModel p1).form j * ((momContModel p1).form j * q))) -
      pgLp (((1 / 2 : ℝ) : ℂ) • ((∑ i : Fin 1, momOp ((momContModel p0).momentum i)
        (momOp ((momContModel p0).momentum i) q)) +
        ∑ j : Fin 4, (momContModel p0).form j * ((momContModel p0).form j * q))) =
      pgLp ((((1 / 2 : ℝ) : ℂ) • ((∑ i : Fin 1, momOp ((momContModel p1).momentum i)
        (momOp ((momContModel p1).momentum i) q)) +
        ∑ j : Fin 4, (momContModel p1).form j * ((momContModel p1).form j * q))) -
      (((1 / 2 : ℝ) : ℂ) • ((∑ i : Fin 1, momOp ((momContModel p0).momentum i)
        (momOp ((momContModel p0).momentum i) q)) +
        ∑ j : Fin 4, (momContModel p0).form j * ((momContModel p0).form j * q)))) := by
    exact (map_sub (pgMap (d := 4)) _ _).symm
  rw [hlin, phi4PolyForm_split p0 p1 hv q]
  rw [show pgLp ((((p1.coupling - p0.coupling) / 4 : ℝ) : ℂ) •
      (phi4WallPoly p1.vev * (phi4WallPoly p1.vev * q))) =
      (((p1.coupling - p0.coupling) / 4 : ℝ) : ℂ) •
        pgLp (phi4WallPoly p1.vev * (phi4WallPoly p1.vev * q)) from
    map_smul (pgMap (d := 4)) _ _]
  rw [map_smul]

set_option maxHeartbeats 800000 in
-- reason: the Dyson remainder corollary instantiates the bounded-generator theorem on the
-- compressed window operators of the unbounded model.
/-- **Finite-window Dyson remainder for the unbounded scalar model.**  On the
finite-degree Galerkin window, the flow of `h(λ₁)` differs from its `K`-th order
Dyson expansion around `h(λ₀)` by at most `(‖C₁ - C₀‖ t)^(K+1)/(K+1)!`. -/
theorem phi4_window_dyson_remainder (p0 p1 : Parameters) (C K : ℕ)
    (t : ℝ) (ht : 0 ≤ t) :
    ‖flow (phi4WindowTrunc p1 C) t -
        ∑ k ∈ Finset.range (K + 1),
          dysonTerm (phi4WindowTrunc p0 C)
            (phi4WindowTrunc p1 C - phi4WindowTrunc p0 C) 1 k t‖ ≤
      (‖phi4WindowTrunc p1 C - phi4WindowTrunc p0 C‖ * t) ^ (K + 1) /
        ((K + 1).factorial : ℝ) := by
  set A := phi4WindowTrunc p0 C
  set B := phi4WindowTrunc p1 C - phi4WindowTrunc p0 C
  have hA : IsSelfAdjoint A := phi4WindowTrunc_selfAdjoint p0 C
  have hC : IsSelfAdjoint (phi4WindowTrunc p1 C) := phi4WindowTrunc_selfAdjoint p1 C
  have hB : IsSelfAdjoint B := by
    change star (phi4WindowTrunc p1 C - phi4WindowTrunc p0 C) =
      phi4WindowTrunc p1 C - phi4WindowTrunc p0 C
    rw [star_sub, hC, hA]
  have hsum : A + ((1 : ℝ) : ℂ) • B = phi4WindowTrunc p1 C := by
    rw [show ((1 : ℝ) : ℂ) = (1 : ℂ) from by norm_num, one_smul]
    dsimp only [A, B]
    abel
  have h := flow_perturbation_dyson_remainder A B hA hB K t 1 ht
  rw [hsum] at h
  have hpow : (|(1 : ℝ)| * ‖B‖ * t) ^ (K + 1) / ((K + 1).factorial : ℝ) =
      (‖B‖ * t) ^ (K + 1) / ((K + 1).factorial : ℝ) := by
    rw [abs_one, one_mul]
  rw [hpow] at h
  exact h

set_option maxHeartbeats 800000 in
-- reason: the two-particle tensor corollary carries the compressed window operators as terms.
/-- **Finite-window two-particle first-order tensor identity.**  The tensor-square
flow of `A + λ B` on the Galerkin window has derivative at `λ = 0` equal to
`U₁^(1) ⊗ U₁^(0) + U₁^(0) ⊗ U₁^(1)`. -/
theorem phi4_window_twoParticle_first_order (p0 p1 : Parameters) (C : ℕ) (t : ℝ)
    (ht : 0 ≤ t) (a b : L2d 4) :
    HasDerivAt (fun lam : ℝ =>
        flow (phi4WindowTrunc p0 C + (lam : ℂ) •
            (phi4WindowTrunc p1 C - phi4WindowTrunc p0 C)) t a ⊗ₜ[ℂ]
          flow (phi4WindowTrunc p0 C + (lam : ℂ) •
            (phi4WindowTrunc p1 C - phi4WindowTrunc p0 C)) t b)
      ((firstOrderDysonTerm (phi4WindowTrunc p0 C)
          (phi4WindowTrunc p1 C - phi4WindowTrunc p0 C) t a) ⊗ₜ[ℂ]
        (flow (phi4WindowTrunc p0 C) t b) +
        (flow (phi4WindowTrunc p0 C) t a) ⊗ₜ[ℂ]
          (firstOrderDysonTerm (phi4WindowTrunc p0 C)
            (phi4WindowTrunc p1 C - phi4WindowTrunc p0 C) t b)) 0 := by
  set A := phi4WindowTrunc p0 C
  set B := phi4WindowTrunc p1 C - phi4WindowTrunc p0 C
  have hA : IsSelfAdjoint A := phi4WindowTrunc_selfAdjoint p0 C
  have hC : IsSelfAdjoint (phi4WindowTrunc p1 C) := phi4WindowTrunc_selfAdjoint p1 C
  have hB : IsSelfAdjoint B := by
    change star (phi4WindowTrunc p1 C - phi4WindowTrunc p0 C) =
      phi4WindowTrunc p1 C - phi4WindowTrunc p0 C
    rw [star_sub, hC, hA]
  exact twoParticle_first_order_tensor_identity A B hA hB t ht a b

set_option maxHeartbeats 800000 in
-- reason: the three-particle tensor corollary carries the compressed window operators as terms.
/-- **Finite-window three-particle first-order tensor identity.**  The triple
tensor-square flow of `A + λ B` on the Galerkin window has derivative at `λ = 0`
equal to the sum of the three first-order insertions. -/
theorem phi4_window_threeParticle_first_order (p0 p1 : Parameters) (C : ℕ) (t : ℝ)
    (ht : 0 ≤ t) (a b c : L2d 4) :
    HasDerivAt (fun lam : ℝ =>
        flow (phi4WindowTrunc p0 C + (lam : ℂ) •
            (phi4WindowTrunc p1 C - phi4WindowTrunc p0 C)) t a ⊗ₜ[ℂ]
          flow (phi4WindowTrunc p0 C + (lam : ℂ) •
            (phi4WindowTrunc p1 C - phi4WindowTrunc p0 C)) t b ⊗ₜ[ℂ]
          flow (phi4WindowTrunc p0 C + (lam : ℂ) •
            (phi4WindowTrunc p1 C - phi4WindowTrunc p0 C)) t c)
      ((firstOrderDysonTerm (phi4WindowTrunc p0 C)
          (phi4WindowTrunc p1 C - phi4WindowTrunc p0 C) t a) ⊗ₜ[ℂ]
        (flow (phi4WindowTrunc p0 C) t b) ⊗ₜ[ℂ]
          (flow (phi4WindowTrunc p0 C) t c) +
        (flow (phi4WindowTrunc p0 C) t a) ⊗ₜ[ℂ]
          (firstOrderDysonTerm (phi4WindowTrunc p0 C)
            (phi4WindowTrunc p1 C - phi4WindowTrunc p0 C) t b) ⊗ₜ[ℂ]
          (flow (phi4WindowTrunc p0 C) t c) +
        (flow (phi4WindowTrunc p0 C) t a) ⊗ₜ[ℂ]
          (flow (phi4WindowTrunc p0 C) t b) ⊗ₜ[ℂ]
          (firstOrderDysonTerm (phi4WindowTrunc p0 C)
            (phi4WindowTrunc p1 C - phi4WindowTrunc p0 C) t c)) 0 := by
  have hA : IsSelfAdjoint (phi4WindowTrunc p0 C) :=
    phi4WindowTrunc_selfAdjoint p0 C
  have hC : IsSelfAdjoint (phi4WindowTrunc p1 C) :=
    phi4WindowTrunc_selfAdjoint p1 C
  have hB : IsSelfAdjoint (phi4WindowTrunc p1 C - phi4WindowTrunc p0 C) := by
    change star (phi4WindowTrunc p1 C - phi4WindowTrunc p0 C) =
      phi4WindowTrunc p1 C - phi4WindowTrunc p0 C
    rw [star_sub, hC, hA]
  exact threeParticle_first_order_tensor_identity
    (phi4WindowTrunc p0 C) (phi4WindowTrunc p1 C - phi4WindowTrunc p0 C)
    hA hB t ht a b c

set_option maxHeartbeats 800000 in
-- reason: the two-particle remainder corollary expands the compressed window operators.
/-- **Finite-window two-particle first-order remainder bound.**  The tensor-square
flow of the compressed coupling perturbation differs from its first-order `λ`
expansion at `λ = 1` by `O((‖D‖ t)²)`. -/
theorem phi4_window_twoParticle_first_order_remainder (p0 p1 : Parameters) (C : ℕ)
    (t : ℝ) (ht : 0 ≤ t) (a b : L2d 4) :
    ‖flow (phi4WindowTrunc p1 C) t a ⊗ₜ[ℂ] flow (phi4WindowTrunc p1 C) t b -
        ((flow (phi4WindowTrunc p0 C) t a) ⊗ₜ[ℂ] (flow (phi4WindowTrunc p0 C) t b) +
          (firstOrderDysonTerm (phi4WindowTrunc p0 C)
              (phi4WindowTrunc p1 C - phi4WindowTrunc p0 C) t a) ⊗ₜ[ℂ]
            (flow (phi4WindowTrunc p0 C) t b) +
          (flow (phi4WindowTrunc p0 C) t a) ⊗ₜ[ℂ]
            (firstOrderDysonTerm (phi4WindowTrunc p0 C)
              (phi4WindowTrunc p1 C - phi4WindowTrunc p0 C) t b))‖ ≤
      (2 * (‖phi4WindowTrunc p1 C - phi4WindowTrunc p0 C‖ * t) ^ 2 +
          (‖phi4WindowTrunc p1 C - phi4WindowTrunc p0 C‖ * t) ^ 3 / 2) *
        (‖a‖ * ‖b‖) := by
  set A := phi4WindowTrunc p0 C
  set B := phi4WindowTrunc p1 C - phi4WindowTrunc p0 C
  have hA : IsSelfAdjoint A := phi4WindowTrunc_selfAdjoint p0 C
  have hC : IsSelfAdjoint (phi4WindowTrunc p1 C) := phi4WindowTrunc_selfAdjoint p1 C
  have hB : IsSelfAdjoint B := by
    change star (phi4WindowTrunc p1 C - phi4WindowTrunc p0 C) =
      phi4WindowTrunc p1 C - phi4WindowTrunc p0 C
    rw [star_sub, hC, hA]
  have h := twoParticle_first_order_remainder A B hA hB t 1 ht a b
  have hsum : A + (((1 : ℝ) : ℂ) • B) = phi4WindowTrunc p1 C := by
    rw [show ((1 : ℝ) : ℂ) = (1 : ℂ) from by norm_num, one_smul]
    dsimp only [A, B]
    abel
  rw [hsum] at h
  simp only [Complex.ofReal_one, abs_one, one_mul, one_smul] at h
  dsimp only [A, B] at h
  exact h

set_option maxHeartbeats 2000000 in
-- reason: the three-particle remainder corollary expands repeated compressed window terms.
/-- **Finite-window three-particle first-order remainder bound.**  The triple
tensor-product flow of the compressed coupling perturbation differs from its
first-order `λ` expansion at `λ = 1` by `O((‖D‖ t)²)`. -/
theorem phi4_window_threeParticle_first_order_remainder (p0 p1 : Parameters) (C : ℕ)
    (t : ℝ) (ht : 0 ≤ t) (a b c : L2d 4) :
    ‖((flow (phi4WindowTrunc p1 C) t a ⊗ₜ[ℂ]
          flow (phi4WindowTrunc p1 C) t b) ⊗ₜ[ℂ]
        flow (phi4WindowTrunc p1 C) t c) -
      (((flow (phi4WindowTrunc p0 C) t a) ⊗ₜ[ℂ]
            (flow (phi4WindowTrunc p0 C) t b)) ⊗ₜ[ℂ]
          (flow (phi4WindowTrunc p0 C) t c) +
        ((((firstOrderDysonTerm (phi4WindowTrunc p0 C)
                (phi4WindowTrunc p1 C - phi4WindowTrunc p0 C) t a) ⊗ₜ[ℂ]
              (flow (phi4WindowTrunc p0 C) t b)) ⊗ₜ[ℂ]
            (flow (phi4WindowTrunc p0 C) t c) +
          (((flow (phi4WindowTrunc p0 C) t a) ⊗ₜ[ℂ]
                (firstOrderDysonTerm (phi4WindowTrunc p0 C)
                  (phi4WindowTrunc p1 C - phi4WindowTrunc p0 C) t b)) ⊗ₜ[ℂ]
              (flow (phi4WindowTrunc p0 C) t c))) +
          (((flow (phi4WindowTrunc p0 C) t a) ⊗ₜ[ℂ]
                (flow (phi4WindowTrunc p0 C) t b)) ⊗ₜ[ℂ]
              (firstOrderDysonTerm (phi4WindowTrunc p0 C)
                (phi4WindowTrunc p1 C - phi4WindowTrunc p0 C) t c))))‖ ≤
      ((9 / 2 : ℝ) * (‖phi4WindowTrunc p1 C - phi4WindowTrunc p0 C‖ * t) ^ 2 +
          (3 / 2 : ℝ) * (‖phi4WindowTrunc p1 C - phi4WindowTrunc p0 C‖ * t) ^ 3) *
        (‖a‖ * ‖b‖ * ‖c‖) := by
  set A := phi4WindowTrunc p0 C
  set B := phi4WindowTrunc p1 C - phi4WindowTrunc p0 C
  have hA : IsSelfAdjoint A := phi4WindowTrunc_selfAdjoint p0 C
  have hC : IsSelfAdjoint (phi4WindowTrunc p1 C) := phi4WindowTrunc_selfAdjoint p1 C
  have hB : IsSelfAdjoint B := by
    change star (phi4WindowTrunc p1 C - phi4WindowTrunc p0 C) =
      phi4WindowTrunc p1 C - phi4WindowTrunc p0 C
    rw [star_sub, hC, hA]
  have h := threeParticle_first_order_remainder A B hA hB t 1 ht a b c
  have hsum : A + (((1 : ℝ) : ℂ) • B) = phi4WindowTrunc p1 C := by
    rw [show ((1 : ℝ) : ℂ) = (1 : ℂ) from by norm_num, one_smul]
    dsimp only [A, B]
    abel
  rw [hsum] at h
  simp only [Complex.ofReal_one, abs_one, one_mul, one_smul] at h
  dsimp only [A, B] at h
  exact h

set_option maxHeartbeats 800000 in
-- reason: the combination touches the unbounded Stone flow, its window compression and
-- the Dyson partial sum on the finite-degree window.
/-- **Unbounded flow versus finite-window Dyson expansion.**  On a vector in the
degree-`C` polynomial window, the actual unbounded flow `innerStoneFlow p1 t x`
differs from the `K`-th order Dyson partial sum of the compressed window operators
by the window cutoff error plus the Dyson remainder. -/
theorem phi4_unbounded_flow_window_dyson_error (p0 p1 : Parameters) (C K : ℕ)
    (t : ℝ) (ht : 0 ≤ t) {x : L2d 4} (hx : x ∈ polyWindow 4 C) :
    ‖innerStoneFlow p1 t x -
        (∑ k ∈ Finset.range (K + 1),
          dysonTerm (phi4WindowTrunc p0 C)
            (phi4WindowTrunc p1 C - phi4WindowTrunc p0 C) 1 k t) x‖ ≤
      ‖truncDefect (innerSelfAdjoint p1) (polyWindow 4 C)
          (polyWindow_le_domain p1 C)‖ * ‖x‖ * t +
        (‖phi4WindowTrunc p1 C - phi4WindowTrunc p0 C‖ * t) ^ (K + 1) /
          ((K + 1).factorial : ℝ) * ‖x‖ := by
  set W := phi4WindowTrunc p1 C
  set W0 := phi4WindowTrunc p0 C
  set D := phi4WindowTrunc p1 C - phi4WindowTrunc p0 C
  set S : L2d 4 →L[ℂ] L2d 4 := ∑ k ∈ Finset.range (K + 1),
    dysonTerm W0 D 1 k t
  have hflow := phi4_window_flow_error_bound p1 (polyWindow 4 C)
    (polyWindow_le_domain p1 C) ht hx
  have hcut : ‖innerStoneFlow p1 t x - flow W t x‖ ≤
      ‖truncDefect (innerSelfAdjoint p1) (polyWindow 4 C)
          (polyWindow_le_domain p1 C)‖ * ‖x‖ * t := by
    have hW : flow W t x = BookProof.BrstLeakage.flow
        (truncGen (innerSelfAdjoint p1) (polyWindow 4 C)
          (polyWindow_le_domain p1 C)) t x := rfl
    rw [norm_sub_rev, hW]
    exact hflow
  have hdyson := phi4_window_dyson_remainder p0 p1 C K t ht
  have hrem : ‖flow W t x - S x‖ ≤
      (‖D‖ * t) ^ (K + 1) / ((K + 1).factorial : ℝ) * ‖x‖ := by
    calc ‖flow W t x - S x‖ = ‖(flow W t - S) x‖ := rfl
      _ ≤ ‖flow W t - S‖ * ‖x‖ := ContinuousLinearMap.le_opNorm _ x
      _ ≤ ((‖D‖ * t) ^ (K + 1) / ((K + 1).factorial : ℝ)) * ‖x‖ :=
          mul_le_mul_of_nonneg_right hdyson (norm_nonneg x)
  calc ‖innerStoneFlow p1 t x - S x‖
      = ‖(innerStoneFlow p1 t x - flow W t x) + (flow W t x - S x)‖ := by
          congr 1
          abel
    _ ≤ ‖innerStoneFlow p1 t x - flow W t x‖ + ‖flow W t x - S x‖ :=
        norm_add_le _ _
    _ ≤ ‖truncDefect (innerSelfAdjoint p1) (polyWindow 4 C)
          (polyWindow_le_domain p1 C)‖ * ‖x‖ * t +
        (‖D‖ * t) ^ (K + 1) / ((K + 1).factorial : ℝ) * ‖x‖ :=
        add_le_add hcut hrem

/-- **Core-state version of the unbounded flow Dyson bound.**  Every polynomial-Gaussian
core state `pgLp q` lies in the finite polynomial window `polyWindow 4 q.totalDegree`, so
the window bound applies without an explicit membership hypothesis. -/
theorem phi4_unbounded_flow_core_dyson_error (p0 p1 : Parameters) (C K : ℕ)
    (t : ℝ) (ht : 0 ≤ t) {q : MvPolynomial (Fin 4) ℂ} (hq : q.totalDegree ≤ C) :
    ‖innerStoneFlow p1 t (pgLp q) -
        (∑ k ∈ Finset.range (K + 1),
          dysonTerm (phi4WindowTrunc p0 C)
            (phi4WindowTrunc p1 C - phi4WindowTrunc p0 C) 1 k t) (pgLp q)‖ ≤
      ‖truncDefect (innerSelfAdjoint p1) (polyWindow 4 C)
          (polyWindow_le_domain p1 C)‖ * ‖pgLp q‖ * t +
        (‖phi4WindowTrunc p1 C - phi4WindowTrunc p0 C‖ * t) ^ (K + 1) /
          ((K + 1).factorial : ℝ) * ‖pgLp q‖ :=
  phi4_unbounded_flow_window_dyson_error p0 p1 C K t ht (pgLp_mem_polyWindow hq)

private lemma tensor_flow_telescope_two (U W : L2d 4 →L[ℂ] L2d 4)
    (X : TensorProduct ℂ (L2d 4) (L2d 4)) (a b : L2d 4) :
    U a ⊗ₜ[ℂ] U b - X =
      (U a - W a) ⊗ₜ[ℂ] U b + W a ⊗ₜ[ℂ] (U b - W b) +
        (W a ⊗ₜ[ℂ] W b - X) := by
  simp only [sub_eq_add_neg, TensorProduct.add_tmul, TensorProduct.tmul_add,
    TensorProduct.neg_tmul, TensorProduct.tmul_neg]
  abel

private lemma tensor_flow_telescope_three (U W : L2d 4 →L[ℂ] L2d 4)
    (X : TensorProduct ℂ (TensorProduct ℂ (L2d 4) (L2d 4)) (L2d 4))
    (a b c : L2d 4) :
    ((U a ⊗ₜ[ℂ] U b) ⊗ₜ[ℂ] U c) - X =
      (((U a - W a) ⊗ₜ[ℂ] U b) ⊗ₜ[ℂ] U c) +
        ((W a ⊗ₜ[ℂ] (U b - W b)) ⊗ₜ[ℂ] U c) +
        ((W a ⊗ₜ[ℂ] W b) ⊗ₜ[ℂ] (U c - W c)) +
        (((W a ⊗ₜ[ℂ] W b) ⊗ₜ[ℂ] W c) - X) := by
  simp only [sub_eq_add_neg, TensorProduct.add_tmul, TensorProduct.tmul_add,
    TensorProduct.neg_tmul, TensorProduct.tmul_neg]
  abel

private lemma tensor_flow_bound_two (U W : L2d 4 →L[ℂ] L2d 4)
    (X : TensorProduct ℂ (L2d 4) (L2d 4)) (a b : L2d 4) {η R : ℝ}
    (hUb : ‖U b‖ = ‖b‖) (hWa : ‖W a‖ = ‖a‖)
    (hda : ‖U a - W a‖ ≤ η * ‖a‖) (hdb : ‖U b - W b‖ ≤ η * ‖b‖)
    (hrem : ‖W a ⊗ₜ[ℂ] W b - X‖ ≤ R * (‖a‖ * ‖b‖)) :
    ‖U a ⊗ₜ[ℂ] U b - X‖ ≤ (2 * η + R) * (‖a‖ * ‖b‖) := by
  rw [tensor_flow_telescope_two U W X a b]
  have h1 : ‖(U a - W a) ⊗ₜ[ℂ] U b‖ ≤ η * (‖a‖ * ‖b‖) := by
    rw [TensorProduct.norm_tmul, hUb]
    calc ‖U a - W a‖ * ‖b‖ ≤ (η * ‖a‖) * ‖b‖ :=
          mul_le_mul_of_nonneg_right hda (norm_nonneg b)
      _ = η * (‖a‖ * ‖b‖) := by ring
  have h2 : ‖W a ⊗ₜ[ℂ] (U b - W b)‖ ≤ η * (‖a‖ * ‖b‖) := by
    rw [TensorProduct.norm_tmul, hWa]
    calc ‖a‖ * ‖U b - W b‖ ≤ ‖a‖ * (η * ‖b‖) :=
          mul_le_mul_of_nonneg_left hdb (norm_nonneg a)
      _ = η * (‖a‖ * ‖b‖) := by ring
  calc ‖((U a - W a) ⊗ₜ[ℂ] U b + W a ⊗ₜ[ℂ] (U b - W b)) +
          (W a ⊗ₜ[ℂ] W b - X)‖
      ≤ ‖(U a - W a) ⊗ₜ[ℂ] U b + W a ⊗ₜ[ℂ] (U b - W b)‖ +
          ‖W a ⊗ₜ[ℂ] W b - X‖ := norm_add_le _ _
    _ ≤ (‖(U a - W a) ⊗ₜ[ℂ] U b‖ +
          ‖W a ⊗ₜ[ℂ] (U b - W b)‖) + ‖W a ⊗ₜ[ℂ] W b - X‖ := by
          gcongr
          exact norm_add_le _ _
    _ ≤ η * (‖a‖ * ‖b‖) + η * (‖a‖ * ‖b‖) + R * (‖a‖ * ‖b‖) := by gcongr
    _ = (2 * η + R) * (‖a‖ * ‖b‖) := by ring

private lemma tensor_flow_bound_three (U W : L2d 4 →L[ℂ] L2d 4)
    (X : TensorProduct ℂ (TensorProduct ℂ (L2d 4) (L2d 4)) (L2d 4))
    (a b c : L2d 4) {η R : ℝ}
    (hUb : ‖U b‖ = ‖b‖) (hUc : ‖U c‖ = ‖c‖)
    (hWa : ‖W a‖ = ‖a‖) (hWb : ‖W b‖ = ‖b‖)
    (hda : ‖U a - W a‖ ≤ η * ‖a‖) (hdb : ‖U b - W b‖ ≤ η * ‖b‖)
    (hdc : ‖U c - W c‖ ≤ η * ‖c‖)
    (hrem : ‖((W a ⊗ₜ[ℂ] W b) ⊗ₜ[ℂ] W c) - X‖ ≤
      R * (‖a‖ * ‖b‖ * ‖c‖)) :
    ‖((U a ⊗ₜ[ℂ] U b) ⊗ₜ[ℂ] U c) - X‖ ≤
      (3 * η + R) * (‖a‖ * ‖b‖ * ‖c‖) := by
  rw [tensor_flow_telescope_three U W X a b c]
  have h1 : ‖(((U a - W a) ⊗ₜ[ℂ] U b) ⊗ₜ[ℂ] U c)‖ ≤
      η * (‖a‖ * ‖b‖ * ‖c‖) := by
    rw [TensorProduct.norm_tmul, TensorProduct.norm_tmul, hUb, hUc]
    calc ‖U a - W a‖ * ‖b‖ * ‖c‖ ≤ (η * ‖a‖) * ‖b‖ * ‖c‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hda (norm_nonneg b)) (norm_nonneg c)
      _ = η * (‖a‖ * ‖b‖ * ‖c‖) := by ring
  have h2 : ‖((W a ⊗ₜ[ℂ] (U b - W b)) ⊗ₜ[ℂ] U c)‖ ≤
      η * (‖a‖ * ‖b‖ * ‖c‖) := by
    rw [TensorProduct.norm_tmul, TensorProduct.norm_tmul, hWa, hUc]
    calc ‖a‖ * ‖U b - W b‖ * ‖c‖ ≤ ‖a‖ * (η * ‖b‖) * ‖c‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hdb (norm_nonneg a)) (norm_nonneg c)
      _ = η * (‖a‖ * ‖b‖ * ‖c‖) := by ring
  have h3 : ‖((W a ⊗ₜ[ℂ] W b) ⊗ₜ[ℂ] (U c - W c))‖ ≤
      η * (‖a‖ * ‖b‖ * ‖c‖) := by
    rw [TensorProduct.norm_tmul, TensorProduct.norm_tmul, hWa, hWb]
    calc ‖a‖ * ‖b‖ * ‖U c - W c‖ ≤ ‖a‖ * ‖b‖ * (η * ‖c‖) :=
          mul_le_mul_of_nonneg_left hdc
            (mul_nonneg (norm_nonneg a) (norm_nonneg b))
      _ = η * (‖a‖ * ‖b‖ * ‖c‖) := by ring
  calc ‖(((U a - W a) ⊗ₜ[ℂ] U b) ⊗ₜ[ℂ] U c) +
          ((W a ⊗ₜ[ℂ] (U b - W b)) ⊗ₜ[ℂ] U c) +
          ((W a ⊗ₜ[ℂ] W b) ⊗ₜ[ℂ] (U c - W c)) +
          (((W a ⊗ₜ[ℂ] W b) ⊗ₜ[ℂ] W c) - X)‖
      ≤ ‖(((U a - W a) ⊗ₜ[ℂ] U b) ⊗ₜ[ℂ] U c) +
          ((W a ⊗ₜ[ℂ] (U b - W b)) ⊗ₜ[ℂ] U c) +
          ((W a ⊗ₜ[ℂ] W b) ⊗ₜ[ℂ] (U c - W c))‖ +
          ‖(((W a ⊗ₜ[ℂ] W b) ⊗ₜ[ℂ] W c) - X)‖ := norm_add_le _ _
    _ ≤ (‖(((U a - W a) ⊗ₜ[ℂ] U b) ⊗ₜ[ℂ] U c) +
            ((W a ⊗ₜ[ℂ] (U b - W b)) ⊗ₜ[ℂ] U c)‖ +
          ‖((W a ⊗ₜ[ℂ] W b) ⊗ₜ[ℂ] (U c - W c))‖) +
          ‖(((W a ⊗ₜ[ℂ] W b) ⊗ₜ[ℂ] W c) - X)‖ := by
          gcongr
          exact norm_add_le _ _
    _ ≤ ((‖(((U a - W a) ⊗ₜ[ℂ] U b) ⊗ₜ[ℂ] U c)‖ +
            ‖((W a ⊗ₜ[ℂ] (U b - W b)) ⊗ₜ[ℂ] U c)‖) +
          ‖((W a ⊗ₜ[ℂ] W b) ⊗ₜ[ℂ] (U c - W c))‖) +
          ‖(((W a ⊗ₜ[ℂ] W b) ⊗ₜ[ℂ] W c) - X)‖ := by
          gcongr
          exact norm_add_le _ _
    _ ≤ (η * (‖a‖ * ‖b‖ * ‖c‖) + η * (‖a‖ * ‖b‖ * ‖c‖) +
          η * (‖a‖ * ‖b‖ * ‖c‖)) + R * (‖a‖ * ‖b‖ * ‖c‖) := by gcongr
    _ = (3 * η + R) * (‖a‖ * ‖b‖ * ‖c‖) := by ring

set_option maxHeartbeats 800000 in
-- reason: composing the unbounded Stone flow with the finite-window tensor remainder.
/-- **Unbounded-flow two-particle first-order remainder.**  For core-window vectors
`a, b` the tensor square of the actual unbounded flow `innerStoneFlow p1 t` differs
from its finite-window first-order expansion by the window cutoff error plus the
finite-window remainder `O((‖D‖ t)²)`. -/
theorem phi4_unbounded_flow_twoParticle_first_order_remainder
    (p0 p1 : Parameters) (C : ℕ) (t : ℝ) (ht : 0 ≤ t)
    {a b : L2d 4} (ha : a ∈ polyWindow 4 C) (hb : b ∈ polyWindow 4 C) :
    ‖innerStoneFlow p1 t a ⊗ₜ[ℂ] innerStoneFlow p1 t b -
        ((flow (phi4WindowTrunc p0 C) t a) ⊗ₜ[ℂ] (flow (phi4WindowTrunc p0 C) t b) +
          (firstOrderDysonTerm (phi4WindowTrunc p0 C)
              (phi4WindowTrunc p1 C - phi4WindowTrunc p0 C) t a) ⊗ₜ[ℂ]
            (flow (phi4WindowTrunc p0 C) t b) +
          (flow (phi4WindowTrunc p0 C) t a) ⊗ₜ[ℂ]
            (firstOrderDysonTerm (phi4WindowTrunc p0 C)
              (phi4WindowTrunc p1 C - phi4WindowTrunc p0 C) t b))‖ ≤
      (2 * (‖truncDefect (innerSelfAdjoint p1) (polyWindow 4 C)
              (polyWindow_le_domain p1 C)‖ * t) +
        (2 * (‖phi4WindowTrunc p1 C - phi4WindowTrunc p0 C‖ * t) ^ 2 +
          (‖phi4WindowTrunc p1 C - phi4WindowTrunc p0 C‖ * t) ^ 3 / 2)) *
        (‖a‖ * ‖b‖) := by
  have hcut : ∀ z ∈ polyWindow 4 C,
      ‖innerStoneFlow p1 t z - flow (phi4WindowTrunc p1 C) t z‖ ≤
        (‖truncDefect (innerSelfAdjoint p1) (polyWindow 4 C)
          (polyWindow_le_domain p1 C)‖ * t) * ‖z‖ := by
    intro z hz
    have h := phi4_window_flow_error_bound p1 (polyWindow 4 C)
      (polyWindow_le_domain p1 C) ht hz
    have hW : flow (phi4WindowTrunc p1 C) t z =
        BookProof.BrstLeakage.flow
          (truncGen (innerSelfAdjoint p1) (polyWindow 4 C)
            (polyWindow_le_domain p1 C)) t z := rfl
    rw [hW, norm_sub_rev]
    refine h.trans_eq ?_
    ring
  have hUb : ‖innerStoneFlow p1 t b‖ = ‖b‖ :=
    (innerStoneFlow_isStoneFlow p1).2.2.1 t b
  have hWa : ‖flow (phi4WindowTrunc p1 C) t a‖ = ‖a‖ :=
    norm_flow_apply (phi4WindowTrunc_selfAdjoint p1 C) t a
  exact tensor_flow_bound_two (innerStoneFlow p1 t)
    (flow (phi4WindowTrunc p1 C) t)
    ((flow (phi4WindowTrunc p0 C) t a) ⊗ₜ[ℂ] (flow (phi4WindowTrunc p0 C) t b) +
      (firstOrderDysonTerm (phi4WindowTrunc p0 C)
          (phi4WindowTrunc p1 C - phi4WindowTrunc p0 C) t a) ⊗ₜ[ℂ]
        (flow (phi4WindowTrunc p0 C) t b) +
      (flow (phi4WindowTrunc p0 C) t a) ⊗ₜ[ℂ]
        (firstOrderDysonTerm (phi4WindowTrunc p0 C)
          (phi4WindowTrunc p1 C - phi4WindowTrunc p0 C) t b))
    a b hUb hWa (hcut a ha) (hcut b hb)
    (phi4_window_twoParticle_first_order_remainder p0 p1 C t ht a b)

set_option maxHeartbeats 800000 in
-- reason: instantiating the two-particle unbounded-flow remainder on polynomial seeds.
/-- **Core-state version of the unbounded-flow two-particle first-order remainder.** -/
theorem phi4_unbounded_flow_core_twoParticle_first_order_remainder
    (p0 p1 : Parameters) (C : ℕ) (t : ℝ) (ht : 0 ≤ t)
    {q r : MvPolynomial (Fin 4) ℂ} (hq : q.totalDegree ≤ C) (hr : r.totalDegree ≤ C) :
    ‖innerStoneFlow p1 t (pgLp q) ⊗ₜ[ℂ] innerStoneFlow p1 t (pgLp r) -
        ((flow (phi4WindowTrunc p0 C) t (pgLp q)) ⊗ₜ[ℂ]
            (flow (phi4WindowTrunc p0 C) t (pgLp r)) +
          (firstOrderDysonTerm (phi4WindowTrunc p0 C)
              (phi4WindowTrunc p1 C - phi4WindowTrunc p0 C) t (pgLp q)) ⊗ₜ[ℂ]
            (flow (phi4WindowTrunc p0 C) t (pgLp r)) +
          (flow (phi4WindowTrunc p0 C) t (pgLp q)) ⊗ₜ[ℂ]
            (firstOrderDysonTerm (phi4WindowTrunc p0 C)
              (phi4WindowTrunc p1 C - phi4WindowTrunc p0 C) t (pgLp r)))‖ ≤
      (2 * (‖truncDefect (innerSelfAdjoint p1) (polyWindow 4 C)
              (polyWindow_le_domain p1 C)‖ * t) +
        (2 * (‖phi4WindowTrunc p1 C - phi4WindowTrunc p0 C‖ * t) ^ 2 +
          (‖phi4WindowTrunc p1 C - phi4WindowTrunc p0 C‖ * t) ^ 3 / 2)) *
        (‖pgLp q‖ * ‖pgLp r‖) :=
  phi4_unbounded_flow_twoParticle_first_order_remainder p0 p1 C t ht
    (pgLp_mem_polyWindow hq) (pgLp_mem_polyWindow hr)

set_option maxHeartbeats 2000000 in
-- reason: the unbounded-flow triple tensor statement expands repeated compressed window terms.
/-- **Unbounded-flow three-particle first-order remainder.**  For core-window vectors
`a, b, c` the triple tensor flow of the actual unbounded flow `innerStoneFlow p1 t`
differs from its finite-window first-order expansion by the three cutoff errors plus
the finite-window remainder `O((‖D‖ t)²)`. -/
theorem phi4_unbounded_flow_threeParticle_first_order_remainder
    (p0 p1 : Parameters) (C : ℕ) (t : ℝ) (ht : 0 ≤ t)
    {a b c : L2d 4} (ha : a ∈ polyWindow 4 C) (hb : b ∈ polyWindow 4 C)
    (hc : c ∈ polyWindow 4 C) :
    ‖((innerStoneFlow p1 t a ⊗ₜ[ℂ] innerStoneFlow p1 t b) ⊗ₜ[ℂ]
          innerStoneFlow p1 t c) -
      (((flow (phi4WindowTrunc p0 C) t a) ⊗ₜ[ℂ]
            (flow (phi4WindowTrunc p0 C) t b)) ⊗ₜ[ℂ]
          (flow (phi4WindowTrunc p0 C) t c) +
        ((((firstOrderDysonTerm (phi4WindowTrunc p0 C)
                (phi4WindowTrunc p1 C - phi4WindowTrunc p0 C) t a) ⊗ₜ[ℂ]
              (flow (phi4WindowTrunc p0 C) t b)) ⊗ₜ[ℂ]
            (flow (phi4WindowTrunc p0 C) t c) +
          (((flow (phi4WindowTrunc p0 C) t a) ⊗ₜ[ℂ]
                (firstOrderDysonTerm (phi4WindowTrunc p0 C)
                  (phi4WindowTrunc p1 C - phi4WindowTrunc p0 C) t b)) ⊗ₜ[ℂ]
              (flow (phi4WindowTrunc p0 C) t c))) +
          (((flow (phi4WindowTrunc p0 C) t a) ⊗ₜ[ℂ]
                (flow (phi4WindowTrunc p0 C) t b)) ⊗ₜ[ℂ]
              (firstOrderDysonTerm (phi4WindowTrunc p0 C)
                (phi4WindowTrunc p1 C - phi4WindowTrunc p0 C) t c))))‖ ≤
      (3 * (‖truncDefect (innerSelfAdjoint p1) (polyWindow 4 C)
              (polyWindow_le_domain p1 C)‖ * t) +
        ((9 / 2 : ℝ) * (‖phi4WindowTrunc p1 C - phi4WindowTrunc p0 C‖ * t) ^ 2 +
          (3 / 2 : ℝ) *
            (‖phi4WindowTrunc p1 C - phi4WindowTrunc p0 C‖ * t) ^ 3)) *
        (‖a‖ * ‖b‖ * ‖c‖) := by
  have hcut : ∀ z ∈ polyWindow 4 C,
      ‖innerStoneFlow p1 t z - flow (phi4WindowTrunc p1 C) t z‖ ≤
        (‖truncDefect (innerSelfAdjoint p1) (polyWindow 4 C)
          (polyWindow_le_domain p1 C)‖ * t) * ‖z‖ := by
    intro z hz
    have h := phi4_window_flow_error_bound p1 (polyWindow 4 C)
      (polyWindow_le_domain p1 C) ht hz
    have hW : flow (phi4WindowTrunc p1 C) t z =
        BookProof.BrstLeakage.flow
          (truncGen (innerSelfAdjoint p1) (polyWindow 4 C)
            (polyWindow_le_domain p1 C)) t z := rfl
    rw [hW, norm_sub_rev]
    refine h.trans_eq ?_
    ring
  have hUb : ‖innerStoneFlow p1 t b‖ = ‖b‖ :=
    (innerStoneFlow_isStoneFlow p1).2.2.1 t b
  have hUc : ‖innerStoneFlow p1 t c‖ = ‖c‖ :=
    (innerStoneFlow_isStoneFlow p1).2.2.1 t c
  have hWa : ‖flow (phi4WindowTrunc p1 C) t a‖ = ‖a‖ :=
    norm_flow_apply (phi4WindowTrunc_selfAdjoint p1 C) t a
  have hWb : ‖flow (phi4WindowTrunc p1 C) t b‖ = ‖b‖ :=
    norm_flow_apply (phi4WindowTrunc_selfAdjoint p1 C) t b
  exact tensor_flow_bound_three (innerStoneFlow p1 t)
    (flow (phi4WindowTrunc p1 C) t)
    (((flow (phi4WindowTrunc p0 C) t a) ⊗ₜ[ℂ]
            (flow (phi4WindowTrunc p0 C) t b)) ⊗ₜ[ℂ]
          (flow (phi4WindowTrunc p0 C) t c) +
        ((((firstOrderDysonTerm (phi4WindowTrunc p0 C)
                (phi4WindowTrunc p1 C - phi4WindowTrunc p0 C) t a) ⊗ₜ[ℂ]
              (flow (phi4WindowTrunc p0 C) t b)) ⊗ₜ[ℂ]
            (flow (phi4WindowTrunc p0 C) t c) +
          (((flow (phi4WindowTrunc p0 C) t a) ⊗ₜ[ℂ]
                (firstOrderDysonTerm (phi4WindowTrunc p0 C)
                  (phi4WindowTrunc p1 C - phi4WindowTrunc p0 C) t b)) ⊗ₜ[ℂ]
              (flow (phi4WindowTrunc p0 C) t c))) +
          (((flow (phi4WindowTrunc p0 C) t a) ⊗ₜ[ℂ]
                (flow (phi4WindowTrunc p0 C) t b)) ⊗ₜ[ℂ]
              (firstOrderDysonTerm (phi4WindowTrunc p0 C)
                (phi4WindowTrunc p1 C - phi4WindowTrunc p0 C) t c))))
    a b c hUb hUc hWa hWb (hcut a ha) (hcut b hb) (hcut c hc)
    (phi4_window_threeParticle_first_order_remainder p0 p1 C t ht a b c)

set_option maxHeartbeats 2000000 in
-- reason: instantiating the three-particle unbounded-flow remainder on polynomial seeds.
/-- **Core-state version of the unbounded-flow three-particle first-order remainder.** -/
theorem phi4_unbounded_flow_core_threeParticle_first_order_remainder
    (p0 p1 : Parameters) (C : ℕ) (t : ℝ) (ht : 0 ≤ t)
    {q r s : MvPolynomial (Fin 4) ℂ}
    (hq : q.totalDegree ≤ C) (hr : r.totalDegree ≤ C)
    (hs : s.totalDegree ≤ C) :
    ‖((innerStoneFlow p1 t (pgLp q) ⊗ₜ[ℂ] innerStoneFlow p1 t (pgLp r)) ⊗ₜ[ℂ]
          innerStoneFlow p1 t (pgLp s)) -
      (((flow (phi4WindowTrunc p0 C) t (pgLp q)) ⊗ₜ[ℂ]
            (flow (phi4WindowTrunc p0 C) t (pgLp r))) ⊗ₜ[ℂ]
          (flow (phi4WindowTrunc p0 C) t (pgLp s)) +
        ((((firstOrderDysonTerm (phi4WindowTrunc p0 C)
                (phi4WindowTrunc p1 C - phi4WindowTrunc p0 C) t (pgLp q)) ⊗ₜ[ℂ]
              (flow (phi4WindowTrunc p0 C) t (pgLp r))) ⊗ₜ[ℂ]
            (flow (phi4WindowTrunc p0 C) t (pgLp s)) +
          (((flow (phi4WindowTrunc p0 C) t (pgLp q)) ⊗ₜ[ℂ]
                (firstOrderDysonTerm (phi4WindowTrunc p0 C)
                  (phi4WindowTrunc p1 C - phi4WindowTrunc p0 C) t (pgLp r))) ⊗ₜ[ℂ]
              (flow (phi4WindowTrunc p0 C) t (pgLp s)))) +
          (((flow (phi4WindowTrunc p0 C) t (pgLp q)) ⊗ₜ[ℂ]
                (flow (phi4WindowTrunc p0 C) t (pgLp r))) ⊗ₜ[ℂ]
              (firstOrderDysonTerm (phi4WindowTrunc p0 C)
                (phi4WindowTrunc p1 C - phi4WindowTrunc p0 C) t (pgLp s)))))‖ ≤
      (3 * (‖truncDefect (innerSelfAdjoint p1) (polyWindow 4 C)
              (polyWindow_le_domain p1 C)‖ * t) +
        ((9 / 2 : ℝ) * (‖phi4WindowTrunc p1 C - phi4WindowTrunc p0 C‖ * t) ^ 2 +
          (3 / 2 : ℝ) *
            (‖phi4WindowTrunc p1 C - phi4WindowTrunc p0 C‖ * t) ^ 3)) *
        (‖pgLp q‖ * ‖pgLp r‖ * ‖pgLp s‖) :=
  phi4_unbounded_flow_threeParticle_first_order_remainder p0 p1 C t ht
    (pgLp_mem_polyWindow hq) (pgLp_mem_polyWindow hr) (pgLp_mem_polyWindow hs)

set_option maxHeartbeats 800000 in
-- reason: the finite-horizon cutoff-rate flow Dyson bound combines the window cutoff rate
-- with the finite-window Dyson remainder.
/-- **Finite-horizon cutoff-rate unbounded flow versus finite-window Dyson expansion.**
Only moments on `[0, t]` are required; the window cutoff term is replaced by the cutoff
rate `O((C + 1)^{-k} t)`, while the Dyson remainder stays `O(t^{K+1})`. -/
theorem phi4_unbounded_flow_window_dyson_error_rate_on
    (p0 p1 : Parameters) (C k K : ℕ)
    (hC : 4 ≤ C) (t : ℝ) (ht : 0 ≤ t) {x : L2d 4} (hx : x ∈ polyWindow 4 C)
    {M : ℝ} (hM : 0 ≤ M)
    (hmoment : ∀ s ∈ Set.Icc (0 : ℝ) t,
      hn (2 * k + phi4LadderOrder p1)
        (BookProof.BrstLeakage.flow
          (truncGen (innerSelfAdjoint p1) (polyWindow 4 C)
            (polyWindow_le_domain p1 C)) s x)
        ≤ ENNReal.ofReal (M ^ 2)) :
    ‖innerStoneFlow p1 t x -
        (∑ j ∈ Finset.range (K + 1),
          dysonTerm (phi4WindowTrunc p0 C)
            (phi4WindowTrunc p1 C - phi4WindowTrunc p0 C) 1 j t) x‖ ≤
      Real.sqrt (phi4LadderConst p1 (2 * k)) * M / (C + 1 : ℝ) ^ k * t +
        (‖phi4WindowTrunc p1 C - phi4WindowTrunc p0 C‖ * t) ^ (K + 1) /
          ((K + 1).factorial : ℝ) * ‖x‖ := by
  set W := phi4WindowTrunc p1 C
  set W0 := phi4WindowTrunc p0 C
  set D := phi4WindowTrunc p1 C - phi4WindowTrunc p0 C
  set S : L2d 4 →L[ℂ] L2d 4 :=
    ∑ j ∈ Finset.range (K + 1), dysonTerm W0 D 1 j t
  have hcut := phi4_window_cutoff_rate_of_hn_moment_bound p1 C k hC ht hx hM
    hmoment
  have hcut' : ‖innerStoneFlow p1 t x - flow W t x‖ ≤
      Real.sqrt (phi4LadderConst p1 (2 * k)) * M / (C + 1 : ℝ) ^ k * t := by
    have hW : flow W t x = BookProof.BrstLeakage.flow
        (truncGen (innerSelfAdjoint p1) (polyWindow 4 C)
          (polyWindow_le_domain p1 C)) t x := rfl
    rw [hW, norm_sub_rev]
    exact hcut
  have hdyson := phi4_window_dyson_remainder p0 p1 C K t ht
  have hrem : ‖flow W t x - S x‖ ≤
      (‖D‖ * t) ^ (K + 1) / ((K + 1).factorial : ℝ) * ‖x‖ := by
    calc ‖flow W t x - S x‖ = ‖(flow W t - S) x‖ := rfl
      _ ≤ ‖flow W t - S‖ * ‖x‖ := ContinuousLinearMap.le_opNorm _ x
      _ ≤ ((‖D‖ * t) ^ (K + 1) / ((K + 1).factorial : ℝ)) * ‖x‖ :=
          mul_le_mul_of_nonneg_right hdyson (norm_nonneg x)
  calc ‖innerStoneFlow p1 t x - S x‖
      = ‖(innerStoneFlow p1 t x - flow W t x) + (flow W t x - S x)‖ := by
          congr 1
          abel
    _ ≤ ‖innerStoneFlow p1 t x - flow W t x‖ + ‖flow W t x - S x‖ :=
        norm_add_le _ _
    _ ≤ Real.sqrt (phi4LadderConst p1 (2 * k)) * M / (C + 1 : ℝ) ^ k * t +
        (‖D‖ * t) ^ (K + 1) / ((K + 1).factorial : ℝ) * ‖x‖ :=
        add_le_add hcut' hrem

/-- **Cutoff-rate unbounded flow versus finite-window Dyson expansion.**  Under an all-time
Hermite moment bound on the windowed flow, the window cutoff term is replaced by the
cutoff rate `O((C + 1)^{-k} t)`, while the Dyson remainder stays `O(t^{K+1})`. -/
theorem phi4_unbounded_flow_window_dyson_error_rate (p0 p1 : Parameters) (C k K : ℕ)
    (hC : 4 ≤ C) (t : ℝ) (ht : 0 ≤ t) {x : L2d 4} (hx : x ∈ polyWindow 4 C)
    {M : ℝ} (hM : 0 ≤ M)
    (hmoment : ∀ s : ℝ, 0 ≤ s →
      hn (2 * k + phi4LadderOrder p1)
        (BookProof.BrstLeakage.flow
          (truncGen (innerSelfAdjoint p1) (polyWindow 4 C)
            (polyWindow_le_domain p1 C)) s x)
        ≤ ENNReal.ofReal (M ^ 2)) :
    ‖innerStoneFlow p1 t x -
        (∑ j ∈ Finset.range (K + 1),
          dysonTerm (phi4WindowTrunc p0 C)
            (phi4WindowTrunc p1 C - phi4WindowTrunc p0 C) 1 j t) x‖ ≤
      Real.sqrt (phi4LadderConst p1 (2 * k)) * M / (C + 1 : ℝ) ^ k * t +
        (‖phi4WindowTrunc p1 C - phi4WindowTrunc p0 C‖ * t) ^ (K + 1) /
          ((K + 1).factorial : ℝ) * ‖x‖ :=
  phi4_unbounded_flow_window_dyson_error_rate_on p0 p1 C k K hC t ht hx hM
    (fun s hs => hmoment s hs.1)

/-- **Unconditional cutoff-rate flow Dyson error.**  The explicit window moment bound
`hn ≤ (C + 1)^m ‖x‖^2` supplies `M` without a moment hypothesis. -/
theorem phi4_unbounded_flow_window_dyson_error_rate_unconditional
    (p0 p1 : Parameters) (C k K : ℕ) (hC : 4 ≤ C)
    (t : ℝ) (ht : 0 ≤ t) {x : L2d 4} (hx : x ∈ polyWindow 4 C) :
    ‖innerStoneFlow p1 t x -
        (∑ j ∈ Finset.range (K + 1),
          dysonTerm (phi4WindowTrunc p0 C)
            (phi4WindowTrunc p1 C - phi4WindowTrunc p0 C) 1 j t) x‖ ≤
      Real.sqrt (phi4LadderConst p1 (2 * k)) *
        Real.sqrt (((C + 1 : ℝ) ^ (2 * k + phi4LadderOrder p1)) * ‖x‖ ^ 2) /
        (C + 1 : ℝ) ^ k * t +
        (‖phi4WindowTrunc p1 C - phi4WindowTrunc p0 C‖ * t) ^ (K + 1) /
          ((K + 1).factorial : ℝ) * ‖x‖ := by
  let M : ℝ := Real.sqrt (((C + 1 : ℝ) ^ (2 * k + phi4LadderOrder p1)) * ‖x‖ ^ 2)
  have hM : 0 ≤ M := Real.sqrt_nonneg _
  have hMsq : M ^ 2 =
      ((C + 1 : ℝ) ^ (2 * k + phi4LadderOrder p1)) * ‖x‖ ^ 2 :=
    Real.sq_sqrt (by positivity)
  refine phi4_unbounded_flow_window_dyson_error_rate p0 p1 C k K hC t ht hx hM ?_
  intro s hs
  have hbound := phi4_window_hn_moment_bound p1 C k hC (t := s) hs hx s ⟨hs, le_rfl⟩
  rwa [hMsq]

/-- The **`C`-uniform all-time weighted Hermite moment condition** on the windowed
trajectory family: a constant `M` independent of both `C` and `s ≥ 0`. -/
def IsUniformAllTimeWindowMomentBound (p : Parameters) (x : L2d 4) (k : ℕ) (M : ℝ) : Prop :=
  ∀ C : ℕ, 4 ≤ C → ∀ s : ℝ, 0 ≤ s →
    hn (2 * k + phi4LadderOrder p) (phi4WindowTrajectory p x C s) ≤
      ENNReal.ofReal (M ^ 2)

/-- **`C`-uniform cutoff-rate flow Dyson error.**  With an all-time weighted Hermite
moment bound `M` independent of `C`, the cutoff term has the `C`-decaying rate
`sqrt(phi4LadderConst p1 (2*k)) * M / (C+1)^k * t`, while the Dyson remainder stays
`O(t^{K+1})`. -/
theorem phi4_unbounded_flow_window_dyson_error_rate_uniform
    (p0 p1 : Parameters) (C k K : ℕ) (hC : 4 ≤ C)
    (t : ℝ) (ht : 0 ≤ t) {x : L2d 4} (hx : x ∈ polyWindow 4 C)
    {M : ℝ} (hM : 0 ≤ M)
    (huniform : IsUniformAllTimeWindowMomentBound p1 x k M) :
    ‖innerStoneFlow p1 t x -
        (∑ j ∈ Finset.range (K + 1),
          dysonTerm (phi4WindowTrunc p0 C)
            (phi4WindowTrunc p1 C - phi4WindowTrunc p0 C) 1 j t) x‖ ≤
      Real.sqrt (phi4LadderConst p1 (2 * k)) * M / (C + 1 : ℝ) ^ k * t +
        (‖phi4WindowTrunc p1 C - phi4WindowTrunc p0 C‖ * t) ^ (K + 1) /
          ((K + 1).factorial : ℝ) * ‖x‖ := by
  refine phi4_unbounded_flow_window_dyson_error_rate p0 p1 C k K hC t ht hx hM ?_
  intro s hs
  simpa only [phi4WindowTrajectory] using huniform C hC s hs

/-- **Finite-horizon `C`-uniform cutoff-rate flow Dyson error.**  Only the `C`-uniform
moment bound on `[0, t]` is needed. -/
theorem phi4_unbounded_flow_window_dyson_error_rate_uniform_finite
    (p0 p1 : Parameters) (C k K : ℕ) (hC : 4 ≤ C)
    (t : ℝ) (ht : 0 ≤ t) {x : L2d 4} (hx : x ∈ polyWindow 4 C)
    {M : ℝ} (hM : 0 ≤ M)
    (huniform : IsUniformWindowMomentBound p1 x k t M) :
    ‖innerStoneFlow p1 t x -
        (∑ j ∈ Finset.range (K + 1),
          dysonTerm (phi4WindowTrunc p0 C)
            (phi4WindowTrunc p1 C - phi4WindowTrunc p0 C) 1 j t) x‖ ≤
      Real.sqrt (phi4LadderConst p1 (2 * k)) * M / (C + 1 : ℝ) ^ k * t +
        (‖phi4WindowTrunc p1 C - phi4WindowTrunc p0 C‖ * t) ^ (K + 1) /
          ((K + 1).factorial : ℝ) * ‖x‖ :=
  phi4_unbounded_flow_window_dyson_error_rate_on p0 p1 C k K hC t ht hx hM
    (fun s hs => by
      simpa only [phi4WindowTrajectory] using huniform C hC s hs)

/-- **Finite-horizon cutoff-rate flow Dyson error from the X2 generator estimate.** -/
theorem phi4_unbounded_flow_window_dyson_error_rate_of_generator_estimate
    (p0 p1 : Parameters) (C k K : ℕ) (hC : 4 ≤ C)
    (t : ℝ) (ht : 0 ≤ t) {x : L2d 4} (hx : x ∈ polyWindow 4 C)
    {Kg : ℝ} (hKg : 0 ≤ Kg)
    (hgen : ∀ s ∈ Set.Icc (0 : ℝ) t,
      Real.sqrt (hn (2 * k + phi4LadderOrder p1)
        (BookProof.BrstUnboundedLeakage.truncGen (innerSelfAdjoint p1)
          (polyWindow 4 C) (polyWindow_le_domain p1 C)
          (phi4WindowTrajectory p1 x C s))).toReal ≤
      Kg * Real.sqrt (hn (2 * k + phi4LadderOrder p1)
        (phi4WindowTrajectory p1 x C s)).toReal) :
    ‖innerStoneFlow p1 t x -
        (∑ j ∈ Finset.range (K + 1),
          dysonTerm (phi4WindowTrunc p0 C)
            (phi4WindowTrunc p1 C - phi4WindowTrunc p0 C) 1 j t) x‖ ≤
      Real.sqrt (phi4LadderConst p1 (2 * k)) *
        (Real.sqrt (hn (2 * k + phi4LadderOrder p1) x).toReal * Real.exp (Kg * t)) /
        (C + 1 : ℝ) ^ k * t +
        (‖phi4WindowTrunc p1 C - phi4WindowTrunc p0 C‖ * t) ^ (K + 1) /
          ((K + 1).factorial : ℝ) * ‖x‖ := by
  have hloc := phi4_window_hn_moment_bound_at_generator_estimate p1 x hKg hx hgen
  exact phi4_unbounded_flow_window_dyson_error_rate_on p0 p1 C k K hC t ht hx
    (mul_nonneg (Real.sqrt_nonneg _) (Real.exp_nonneg _))
    (fun s hs => by simpa only [phi4WindowTrajectory] using hloc s hs)

/-- **Finite-horizon cutoff-rate flow Dyson error from the X2 static coercivity.** -/
theorem phi4_unbounded_flow_window_dyson_error_rate_of_coercive
    (p0 p1 : Parameters) (C k K : ℕ) (hC : 4 ≤ C)
    (t : ℝ) (ht : 0 ≤ t) {x : L2d 4} (hx : x ∈ polyWindow 4 C)
    {A : ℝ} {q : ℕ} (hA : 0 ≤ A)
    (hcoerc : ∀ v ∈ polyWindow 4 C,
      hn (2 * k + phi4LadderOrder p1) v ≤
        ENNReal.ofReal A * ∑ j ∈ Finset.range q,
          hn 0 (((BookProof.BrstUnboundedLeakage.truncGen (innerSelfAdjoint p1)
            (polyWindow 4 C) (polyWindow_le_domain p1 C)) ^ j) v)) :
    ‖innerStoneFlow p1 t x -
        (∑ j ∈ Finset.range (K + 1),
          dysonTerm (phi4WindowTrunc p0 C)
            (phi4WindowTrunc p1 C - phi4WindowTrunc p0 C) 1 j t) x‖ ≤
      Real.sqrt (phi4LadderConst p1 (2 * k)) *
        Real.sqrt (A * ∑ j ∈ Finset.range q,
          (∏ i ∈ Finset.range j,
            phi4LadderConst p1 (i * phi4LadderOrder p1)) *
            (hn (j * phi4LadderOrder p1) x).toReal) /
        (C + 1 : ℝ) ^ k * t +
        (‖phi4WindowTrunc p1 C - phi4WindowTrunc p0 C‖ * t) ^ (K + 1) /
          ((K + 1).factorial : ℝ) * ‖x‖ := by
  have hloc := phi4_window_hn_moment_bound_at_of_coercive (t := t) p1 x hA hx hcoerc
  exact phi4_unbounded_flow_window_dyson_error_rate_on p0 p1 C k K hC t ht hx
    (Real.sqrt_nonneg _)
    (fun s hs => by simpa only [phi4WindowTrajectory] using hloc s hs)

/-- **Finite-horizon cutoff-rate flow Dyson error from the trajectory coercivity.** -/
theorem phi4_unbounded_flow_window_dyson_error_rate_of_trajectory_coercive
    (p0 p1 : Parameters) (C k K : ℕ) (hC : 4 ≤ C)
    (t : ℝ) (ht : 0 ≤ t) {x : L2d 4} (hx : x ∈ polyWindow 4 C)
    {A : ℝ} {q : ℕ} (hA : 0 ≤ A)
    (hcoerc : ∀ s ∈ Set.Icc (0 : ℝ) t,
      hn (2 * k + phi4LadderOrder p1) (phi4WindowTrajectory p1 x C s) ≤
        ENNReal.ofReal A * ∑ j ∈ Finset.range q,
          hn 0 (((BookProof.BrstUnboundedLeakage.truncGen (innerSelfAdjoint p1)
            (polyWindow 4 C) (polyWindow_le_domain p1 C)) ^ j)
              (phi4WindowTrajectory p1 x C s))) :
    ‖innerStoneFlow p1 t x -
        (∑ j ∈ Finset.range (K + 1),
          dysonTerm (phi4WindowTrunc p0 C)
            (phi4WindowTrunc p1 C - phi4WindowTrunc p0 C) 1 j t) x‖ ≤
      Real.sqrt (phi4LadderConst p1 (2 * k)) *
        Real.sqrt (A * ∑ j ∈ Finset.range q,
          (∏ i ∈ Finset.range j,
            phi4LadderConst p1 (i * phi4LadderOrder p1)) *
            (hn (j * phi4LadderOrder p1) x).toReal) /
        (C + 1 : ℝ) ^ k * t +
        (‖phi4WindowTrunc p1 C - phi4WindowTrunc p0 C‖ * t) ^ (K + 1) /
          ((K + 1).factorial : ℝ) * ‖x‖ := by
  have hloc := phi4_window_hn_moment_bound_at_of_trajectory_coercive (t := t)
    p1 x hA hx hcoerc
  exact phi4_unbounded_flow_window_dyson_error_rate_on p0 p1 C k K hC t ht hx
    (Real.sqrt_nonneg _)
    (fun s hs => by simpa only [phi4WindowTrajectory] using hloc s hs)

/-- **Finite-horizon cutoff-rate flow Dyson error from the Taylor majorant.** -/
theorem phi4_unbounded_flow_window_dyson_error_rate_of_taylor_majorant
    (p0 p1 : Parameters) (C k K : ℕ) (hC : 4 ≤ C)
    (t : ℝ) (ht : 0 ≤ t) {x : L2d 4} (hx : x ∈ polyWindow 4 C)
    (hmaj : Summable (phi4WindowTaylorMajorant p1 x k t)) :
    ‖innerStoneFlow p1 t x -
        (∑ j ∈ Finset.range (K + 1),
          dysonTerm (phi4WindowTrunc p0 C)
            (phi4WindowTrunc p1 C - phi4WindowTrunc p0 C) 1 j t) x‖ ≤
      Real.sqrt (phi4LadderConst p1 (2 * k)) *
        (∑' n : ℕ, phi4WindowTaylorMajorant p1 x k t n) /
        (C + 1 : ℝ) ^ k * t +
        (‖phi4WindowTrunc p1 C - phi4WindowTrunc p0 C‖ * t) ^ (K + 1) /
          ((K + 1).factorial : ℝ) * ‖x‖ := by
  have hloc := phi4_window_hn_moment_bound_at_of_taylor_majorant p1 x ht hx hmaj
  have hM : 0 ≤ ∑' n : ℕ, phi4WindowTaylorMajorant p1 x k t n :=
    tsum_nonneg fun n => by
      unfold phi4WindowTaylorMajorant
      refine mul_nonneg (div_nonneg (pow_nonneg ht n) ?_) (Real.sqrt_nonneg _)
      positivity
  exact phi4_unbounded_flow_window_dyson_error_rate_on p0 p1 C k K hC t ht hx hM
    (fun s hs => by simpa only [phi4WindowTrajectory] using hloc s hs)

/-- **Finite-horizon cutoff-rate flow Dyson error from the full Stone-flow moment
bound.** -/
theorem phi4_unbounded_flow_window_dyson_error_rate_of_full_moment
    (p0 p1 : Parameters) (C k K : ℕ) (hC : 4 ≤ C)
    (t : ℝ) (ht : 0 ≤ t) {x : L2d 4} (hx : x ∈ polyWindow 4 C)
    {Mfull : ℝ} (hMfull : 0 ≤ Mfull)
    (hfull : ∀ s ∈ Set.Icc (0 : ℝ) t,
      hn (2 * k + 2 * phi4LadderOrder p1)
        ((innerSelfAdjoint p1).stoneU s x) ≤ ENNReal.ofReal (Mfull ^ 2)) :
    ‖innerStoneFlow p1 t x -
        (∑ j ∈ Finset.range (K + 1),
          dysonTerm (phi4WindowTrunc p0 C)
            (phi4WindowTrunc p1 C - phi4WindowTrunc p0 C) 1 j t) x‖ ≤
      Real.sqrt (phi4LadderConst p1 (2 * k)) *
        Real.sqrt (2 * Mfull ^ 2 +
          2 * (4 * (2 : ℝ) ^ phi4LadderOrder p1 *
            phi4LadderConst p1 0 * Mfull ^ 2 * t ^ 2)) /
        (C + 1 : ℝ) ^ k * t +
        (‖phi4WindowTrunc p1 C - phi4WindowTrunc p0 C‖ * t) ^ (K + 1) /
          ((K + 1).factorial : ℝ) * ‖x‖ := by
  have hloc := phi4_window_hn_moment_bound_at_of_full_moment p1 x
    hMfull ht hC hx hfull
  have hL := phi4LadderConst_nonneg p1 0
  have hX : 0 ≤ 2 * Mfull ^ 2 +
      2 * (4 * (2 : ℝ) ^ phi4LadderOrder p1 *
        phi4LadderConst p1 0 * Mfull ^ 2 * t ^ 2) := by positivity
  exact phi4_unbounded_flow_window_dyson_error_rate_on p0 p1 C k K hC t ht hx
    (Real.sqrt_nonneg _)
    (fun s hs => by
      simpa [phi4WindowTrajectory, Real.sq_sqrt hX] using hloc s hs)

/-- **Finite-horizon cutoff-rate flow Dyson error from the named full-moment input.** -/
theorem phi4_unbounded_flow_window_dyson_error_rate_of_fullStoneFlowMomentBound
    (p0 p1 : Parameters) (C k K : ℕ) (hC : 4 ≤ C)
    (t : ℝ) (ht : 0 ≤ t) {x : L2d 4} (hx : x ∈ polyWindow 4 C)
    {Mfull : ℝ} (hMfull : 0 ≤ Mfull)
    (hfull : IsFullStoneFlowMomentBound p1 x k t Mfull) :
    ‖innerStoneFlow p1 t x -
        (∑ j ∈ Finset.range (K + 1),
          dysonTerm (phi4WindowTrunc p0 C)
            (phi4WindowTrunc p1 C - phi4WindowTrunc p0 C) 1 j t) x‖ ≤
      Real.sqrt (phi4LadderConst p1 (2 * k)) *
        Real.sqrt (2 * Mfull ^ 2 +
          2 * (4 * (2 : ℝ) ^ phi4LadderOrder p1 *
            phi4LadderConst p1 0 * Mfull ^ 2 * t ^ 2)) /
        (C + 1 : ℝ) ^ k * t +
        (‖phi4WindowTrunc p1 C - phi4WindowTrunc p0 C‖ * t) ^ (K + 1) /
          ((K + 1).factorial : ℝ) * ‖x‖ :=
  phi4_unbounded_flow_window_dyson_error_rate_of_full_moment p0 p1 C k K hC t ht hx
    hMfull hfull

/-- **Core-state cutoff-rate flow Dyson error.**  Applies to every polynomial-Gaussian
core state `pgLp q` with window degree at least `q.totalDegree`. -/
theorem phi4_unbounded_flow_core_dyson_error_rate (p0 p1 : Parameters) (C k K : ℕ)
    (hC : 4 ≤ C) (t : ℝ) (ht : 0 ≤ t)
    {q : MvPolynomial (Fin 4) ℂ} (hq : q.totalDegree ≤ C) :
    ‖innerStoneFlow p1 t (pgLp q) -
        (∑ j ∈ Finset.range (K + 1),
          dysonTerm (phi4WindowTrunc p0 C)
            (phi4WindowTrunc p1 C - phi4WindowTrunc p0 C) 1 j t) (pgLp q)‖ ≤
      Real.sqrt (phi4LadderConst p1 (2 * k)) *
        Real.sqrt (((C + 1 : ℝ) ^ (2 * k + phi4LadderOrder p1)) * ‖pgLp q‖ ^ 2) /
        (C + 1 : ℝ) ^ k * t +
        (‖phi4WindowTrunc p1 C - phi4WindowTrunc p0 C‖ * t) ^ (K + 1) /
          ((K + 1).factorial : ℝ) * ‖pgLp q‖ :=
  phi4_unbounded_flow_window_dyson_error_rate_unconditional p0 p1 C k K hC t ht
    (pgLp_mem_polyWindow hq)

/-- **Core-state `C`-uniform cutoff-rate flow Dyson error.**  The explicit
`huniform` hypothesis on `pgLp q` removes the `C`-dependent `M` from the core bound. -/
theorem phi4_unbounded_flow_core_dyson_error_rate_uniform
    (p0 p1 : Parameters) (C k K : ℕ) (hC : 4 ≤ C) (t : ℝ) (ht : 0 ≤ t)
    {q : MvPolynomial (Fin 4) ℂ} (hq : q.totalDegree ≤ C)
    {M : ℝ} (hM : 0 ≤ M)
    (huniform : IsUniformAllTimeWindowMomentBound p1 (pgLp q) k M) :
    ‖innerStoneFlow p1 t (pgLp q) -
        (∑ j ∈ Finset.range (K + 1),
          dysonTerm (phi4WindowTrunc p0 C)
            (phi4WindowTrunc p1 C - phi4WindowTrunc p0 C) 1 j t) (pgLp q)‖ ≤
      Real.sqrt (phi4LadderConst p1 (2 * k)) * M / (C + 1 : ℝ) ^ k * t +
        (‖phi4WindowTrunc p1 C - phi4WindowTrunc p0 C‖ * t) ^ (K + 1) /
          ((K + 1).factorial : ℝ) * ‖pgLp q‖ :=
  phi4_unbounded_flow_window_dyson_error_rate_uniform p0 p1 C k K hC t ht
    (pgLp_mem_polyWindow hq) hM huniform

/-- **Core-state finite-horizon `C`-uniform cutoff-rate flow Dyson error.** -/
theorem phi4_unbounded_flow_core_dyson_error_rate_uniform_finite
    (p0 p1 : Parameters) (C k K : ℕ) (hC : 4 ≤ C) (t : ℝ) (ht : 0 ≤ t)
    {q : MvPolynomial (Fin 4) ℂ} (hq : q.totalDegree ≤ C)
    {M : ℝ} (hM : 0 ≤ M)
    (huniform : IsUniformWindowMomentBound p1 (pgLp q) k t M) :
    ‖innerStoneFlow p1 t (pgLp q) -
        (∑ j ∈ Finset.range (K + 1),
          dysonTerm (phi4WindowTrunc p0 C)
            (phi4WindowTrunc p1 C - phi4WindowTrunc p0 C) 1 j t) (pgLp q)‖ ≤
      Real.sqrt (phi4LadderConst p1 (2 * k)) * M / (C + 1 : ℝ) ^ k * t +
        (‖phi4WindowTrunc p1 C - phi4WindowTrunc p0 C‖ * t) ^ (K + 1) /
          ((K + 1).factorial : ℝ) * ‖pgLp q‖ :=
  phi4_unbounded_flow_window_dyson_error_rate_uniform_finite p0 p1 C k K hC t ht
    (pgLp_mem_polyWindow hq) hM huniform

private lemma cutoff_rate_of_uniformAllTime (p : Parameters) {x : L2d 4} {k : ℕ}
    {M t : ℝ} (hM : 0 ≤ M) (ht : 0 ≤ t)
    (huniform : IsUniformAllTimeWindowMomentBound p x k M)
    {C : ℕ} (hC : 4 ≤ C) (hx : x ∈ polyWindow 4 C) :
    ‖innerStoneFlow p t x - flow (phi4WindowTrunc p C) t x‖ ≤
      Real.sqrt (phi4LadderConst p (2 * k)) * M / (C + 1 : ℝ) ^ k * t := by
  have hunif' : IsUniformWindowMomentBound p x k t M := by
    intro C' hC' s hs
    exact huniform C' hC' s hs.1
  have h := phi4_window_cutoff_rate_uniform p x hM ht hunif' hC hx
  have hW : phi4WindowTrajectory p x C t = flow (phi4WindowTrunc p C) t x := by
    simp only [phi4WindowTrajectory, phi4WindowTrunc]
  rw [hW, norm_sub_rev] at h
  exact h

private lemma tensor_flow_bound_two_abs (U W : L2d 4 →L[ℂ] L2d 4)
    (X : TensorProduct ℂ (L2d 4) (L2d 4)) (a b : L2d 4) {ηa ηb R : ℝ}
    (hUb : ‖U b‖ = ‖b‖) (hWa : ‖W a‖ = ‖a‖)
    (hda : ‖U a - W a‖ ≤ ηa) (hdb : ‖U b - W b‖ ≤ ηb)
    (hrem : ‖W a ⊗ₜ[ℂ] W b - X‖ ≤ R * (‖a‖ * ‖b‖)) :
    ‖U a ⊗ₜ[ℂ] U b - X‖ ≤ (ηa * ‖b‖ + ηb * ‖a‖) + R * (‖a‖ * ‖b‖) := by
  rw [tensor_flow_telescope_two U W X a b]
  have h1 : ‖(U a - W a) ⊗ₜ[ℂ] U b‖ ≤ ηa * ‖b‖ := by
    rw [TensorProduct.norm_tmul, hUb]
    exact mul_le_mul_of_nonneg_right hda (norm_nonneg b)
  have h2 : ‖W a ⊗ₜ[ℂ] (U b - W b)‖ ≤ ηb * ‖a‖ := by
    rw [TensorProduct.norm_tmul, hWa]
    calc ‖a‖ * ‖U b - W b‖ ≤ ‖a‖ * ηb :=
          mul_le_mul_of_nonneg_left hdb (norm_nonneg a)
      _ = ηb * ‖a‖ := by ring
  calc ‖((U a - W a) ⊗ₜ[ℂ] U b + W a ⊗ₜ[ℂ] (U b - W b)) +
          (W a ⊗ₜ[ℂ] W b - X)‖
      ≤ ‖(U a - W a) ⊗ₜ[ℂ] U b + W a ⊗ₜ[ℂ] (U b - W b)‖ +
          ‖W a ⊗ₜ[ℂ] W b - X‖ := norm_add_le _ _
    _ ≤ (‖(U a - W a) ⊗ₜ[ℂ] U b‖ +
          ‖W a ⊗ₜ[ℂ] (U b - W b)‖) + ‖W a ⊗ₜ[ℂ] W b - X‖ := by
          gcongr
          exact norm_add_le _ _
    _ ≤ (ηa * ‖b‖ + ηb * ‖a‖) + R * (‖a‖ * ‖b‖) := by gcongr

private lemma tensor_flow_bound_three_abs (U W : L2d 4 →L[ℂ] L2d 4)
    (X : TensorProduct ℂ (TensorProduct ℂ (L2d 4) (L2d 4)) (L2d 4))
    (a b c : L2d 4) {ηa ηb ηc R : ℝ}
    (hUb : ‖U b‖ = ‖b‖) (hUc : ‖U c‖ = ‖c‖)
    (hWa : ‖W a‖ = ‖a‖) (hWb : ‖W b‖ = ‖b‖)
    (hda : ‖U a - W a‖ ≤ ηa) (hdb : ‖U b - W b‖ ≤ ηb) (hdc : ‖U c - W c‖ ≤ ηc)
    (hrem : ‖((W a ⊗ₜ[ℂ] W b) ⊗ₜ[ℂ] W c) - X‖ ≤ R * (‖a‖ * ‖b‖ * ‖c‖)) :
    ‖((U a ⊗ₜ[ℂ] U b) ⊗ₜ[ℂ] U c) - X‖ ≤
      ((ηa * (‖b‖ * ‖c‖) + ‖a‖ * ηb * ‖c‖) + ‖a‖ * ‖b‖ * ηc) +
        R * (‖a‖ * ‖b‖ * ‖c‖) := by
  rw [tensor_flow_telescope_three U W X a b c]
  have h1 : ‖(((U a - W a) ⊗ₜ[ℂ] U b) ⊗ₜ[ℂ] U c)‖ ≤ ηa * (‖b‖ * ‖c‖) := by
    rw [TensorProduct.norm_tmul, TensorProduct.norm_tmul, hUb, hUc]
    calc ‖U a - W a‖ * ‖b‖ * ‖c‖
        ≤ (ηa * ‖b‖) * ‖c‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hda (norm_nonneg b)) (norm_nonneg c)
      _ = ηa * (‖b‖ * ‖c‖) := by ring
  have h2 : ‖((W a ⊗ₜ[ℂ] (U b - W b)) ⊗ₜ[ℂ] U c)‖ ≤ ‖a‖ * ηb * ‖c‖ := by
    rw [TensorProduct.norm_tmul, TensorProduct.norm_tmul, hWa, hUc]
    calc ‖a‖ * ‖U b - W b‖ * ‖c‖
        ≤ (‖a‖ * ηb) * ‖c‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hdb (norm_nonneg a)) (norm_nonneg c)
      _ = ‖a‖ * ηb * ‖c‖ := by ring
  have h3 : ‖((W a ⊗ₜ[ℂ] W b) ⊗ₜ[ℂ] (U c - W c))‖ ≤ ‖a‖ * ‖b‖ * ηc := by
    rw [TensorProduct.norm_tmul, TensorProduct.norm_tmul, hWa, hWb]
    calc ‖a‖ * ‖b‖ * ‖U c - W c‖
        ≤ ‖a‖ * ‖b‖ * ηc :=
          mul_le_mul_of_nonneg_left hdc
            (mul_nonneg (norm_nonneg a) (norm_nonneg b))
      _ = ‖a‖ * ‖b‖ * ηc := by ring
  calc ‖(((U a - W a) ⊗ₜ[ℂ] U b) ⊗ₜ[ℂ] U c) +
          ((W a ⊗ₜ[ℂ] (U b - W b)) ⊗ₜ[ℂ] U c) +
          ((W a ⊗ₜ[ℂ] W b) ⊗ₜ[ℂ] (U c - W c)) +
          (((W a ⊗ₜ[ℂ] W b) ⊗ₜ[ℂ] W c) - X)‖
      ≤ ‖(((U a - W a) ⊗ₜ[ℂ] U b) ⊗ₜ[ℂ] U c) +
          ((W a ⊗ₜ[ℂ] (U b - W b)) ⊗ₜ[ℂ] U c) +
          ((W a ⊗ₜ[ℂ] W b) ⊗ₜ[ℂ] (U c - W c))‖ +
          ‖(((W a ⊗ₜ[ℂ] W b) ⊗ₜ[ℂ] W c) - X)‖ := norm_add_le _ _
    _ ≤ (‖(((U a - W a) ⊗ₜ[ℂ] U b) ⊗ₜ[ℂ] U c) +
            ((W a ⊗ₜ[ℂ] (U b - W b)) ⊗ₜ[ℂ] U c)‖ +
          ‖((W a ⊗ₜ[ℂ] W b) ⊗ₜ[ℂ] (U c - W c))‖) +
          ‖(((W a ⊗ₜ[ℂ] W b) ⊗ₜ[ℂ] W c) - X)‖ := by
          gcongr
          exact norm_add_le _ _
    _ ≤ ((‖(((U a - W a) ⊗ₜ[ℂ] U b) ⊗ₜ[ℂ] U c)‖ +
            ‖((W a ⊗ₜ[ℂ] (U b - W b)) ⊗ₜ[ℂ] U c)‖) +
          ‖((W a ⊗ₜ[ℂ] W b) ⊗ₜ[ℂ] (U c - W c))‖) +
          ‖(((W a ⊗ₜ[ℂ] W b) ⊗ₜ[ℂ] W c) - X)‖ := by
          gcongr
          exact norm_add_le _ _
    _ ≤ ((ηa * (‖b‖ * ‖c‖) + ‖a‖ * ηb * ‖c‖) + ‖a‖ * ‖b‖ * ηc) +
          R * (‖a‖ * ‖b‖ * ‖c‖) := by gcongr

set_option maxHeartbeats 800000 in
-- reason: combining the cutoff-rate bound with the finite-window tensor remainder.
/-- **Cutoff-rate unbounded-flow two-particle first-order remainder.**  Under a
`C`-uniform all-time Hermite moment bound on both particle states, the two window
cutoff errors in `phi4_unbounded_flow_twoParticle_first_order_remainder` are replaced
by the decaying rate `O((C + 1)^{-k} t)`. -/
theorem phi4_unbounded_flow_twoParticle_first_order_remainder_rate
    (p0 p1 : Parameters) (C k : ℕ) (hC : 4 ≤ C) (t : ℝ) (ht : 0 ≤ t)
    {a b : L2d 4} (ha : a ∈ polyWindow 4 C) (hb : b ∈ polyWindow 4 C)
    {M : ℝ} (hM : 0 ≤ M)
    (haM : IsUniformAllTimeWindowMomentBound p1 a k M)
    (hbM : IsUniformAllTimeWindowMomentBound p1 b k M) :
    ‖innerStoneFlow p1 t a ⊗ₜ[ℂ] innerStoneFlow p1 t b -
        ((flow (phi4WindowTrunc p0 C) t a) ⊗ₜ[ℂ] (flow (phi4WindowTrunc p0 C) t b) +
          (firstOrderDysonTerm (phi4WindowTrunc p0 C)
              (phi4WindowTrunc p1 C - phi4WindowTrunc p0 C) t a) ⊗ₜ[ℂ]
            (flow (phi4WindowTrunc p0 C) t b) +
          (flow (phi4WindowTrunc p0 C) t a) ⊗ₜ[ℂ]
            (firstOrderDysonTerm (phi4WindowTrunc p0 C)
              (phi4WindowTrunc p1 C - phi4WindowTrunc p0 C) t b))‖ ≤
      (Real.sqrt (phi4LadderConst p1 (2 * k)) * M / (C + 1 : ℝ) ^ k * t) * ‖b‖ +
        (Real.sqrt (phi4LadderConst p1 (2 * k)) * M / (C + 1 : ℝ) ^ k * t) * ‖a‖ +
        (2 * (‖phi4WindowTrunc p1 C - phi4WindowTrunc p0 C‖ * t) ^ 2 +
          (‖phi4WindowTrunc p1 C - phi4WindowTrunc p0 C‖ * t) ^ 3 / 2) *
          (‖a‖ * ‖b‖) := by
  have hra := cutoff_rate_of_uniformAllTime p1 hM ht haM hC ha
  have hrb := cutoff_rate_of_uniformAllTime p1 hM ht hbM hC hb
  have hUb : ‖innerStoneFlow p1 t b‖ = ‖b‖ :=
    (innerStoneFlow_isStoneFlow p1).2.2.1 t b
  have hWa : ‖flow (phi4WindowTrunc p1 C) t a‖ = ‖a‖ :=
    norm_flow_apply (phi4WindowTrunc_selfAdjoint p1 C) t a
  exact tensor_flow_bound_two_abs (innerStoneFlow p1 t)
    (flow (phi4WindowTrunc p1 C) t) _ a b hUb hWa hra hrb
    (phi4_window_twoParticle_first_order_remainder p0 p1 C t ht a b)

set_option maxHeartbeats 800000 in
-- reason: instantiating the cutoff-rate two-particle remainder on polynomial seeds.
/-- **Core-state cutoff-rate two-particle first-order remainder.** -/
theorem phi4_unbounded_flow_core_twoParticle_first_order_remainder_rate
    (p0 p1 : Parameters) (C k : ℕ) (hC : 4 ≤ C) (t : ℝ) (ht : 0 ≤ t)
    {q r : MvPolynomial (Fin 4) ℂ} (hq : q.totalDegree ≤ C) (hr : r.totalDegree ≤ C)
    {M : ℝ} (hM : 0 ≤ M)
    (hqM : IsUniformAllTimeWindowMomentBound p1 (pgLp q) k M)
    (hrM : IsUniformAllTimeWindowMomentBound p1 (pgLp r) k M) :
    ‖innerStoneFlow p1 t (pgLp q) ⊗ₜ[ℂ] innerStoneFlow p1 t (pgLp r) -
        ((flow (phi4WindowTrunc p0 C) t (pgLp q)) ⊗ₜ[ℂ]
            (flow (phi4WindowTrunc p0 C) t (pgLp r)) +
          (firstOrderDysonTerm (phi4WindowTrunc p0 C)
              (phi4WindowTrunc p1 C - phi4WindowTrunc p0 C) t (pgLp q)) ⊗ₜ[ℂ]
            (flow (phi4WindowTrunc p0 C) t (pgLp r)) +
          (flow (phi4WindowTrunc p0 C) t (pgLp q)) ⊗ₜ[ℂ]
            (firstOrderDysonTerm (phi4WindowTrunc p0 C)
              (phi4WindowTrunc p1 C - phi4WindowTrunc p0 C) t (pgLp r)))‖ ≤
      (Real.sqrt (phi4LadderConst p1 (2 * k)) * M / (C + 1 : ℝ) ^ k * t) * ‖pgLp r‖ +
        (Real.sqrt (phi4LadderConst p1 (2 * k)) * M / (C + 1 : ℝ) ^ k * t) * ‖pgLp q‖ +
        (2 * (‖phi4WindowTrunc p1 C - phi4WindowTrunc p0 C‖ * t) ^ 2 +
          (‖phi4WindowTrunc p1 C - phi4WindowTrunc p0 C‖ * t) ^ 3 / 2) *
          (‖pgLp q‖ * ‖pgLp r‖) :=
  phi4_unbounded_flow_twoParticle_first_order_remainder_rate p0 p1 C k hC t ht
    (pgLp_mem_polyWindow hq) (pgLp_mem_polyWindow hr) hM hqM hrM

set_option maxHeartbeats 2000000 in
-- reason: the cutoff-rate triple tensor statement expands repeated window terms.
/-- **Cutoff-rate unbounded-flow three-particle first-order remainder.**  Under a
`C`-uniform all-time Hermite moment bound on all three particle states, the three
window cutoff errors in `phi4_unbounded_flow_threeParticle_first_order_remainder`
are replaced by the decaying rate `O((C + 1)^{-k} t)`. -/
theorem phi4_unbounded_flow_threeParticle_first_order_remainder_rate
    (p0 p1 : Parameters) (C k : ℕ) (hC : 4 ≤ C) (t : ℝ) (ht : 0 ≤ t)
    {a b c : L2d 4} (ha : a ∈ polyWindow 4 C) (hb : b ∈ polyWindow 4 C)
    (hc : c ∈ polyWindow 4 C) {M : ℝ} (hM : 0 ≤ M)
    (haM : IsUniformAllTimeWindowMomentBound p1 a k M)
    (hbM : IsUniformAllTimeWindowMomentBound p1 b k M)
    (hcM : IsUniformAllTimeWindowMomentBound p1 c k M) :
    ‖((innerStoneFlow p1 t a ⊗ₜ[ℂ] innerStoneFlow p1 t b) ⊗ₜ[ℂ]
          innerStoneFlow p1 t c) -
      (((flow (phi4WindowTrunc p0 C) t a) ⊗ₜ[ℂ]
            (flow (phi4WindowTrunc p0 C) t b)) ⊗ₜ[ℂ]
          (flow (phi4WindowTrunc p0 C) t c) +
        ((((firstOrderDysonTerm (phi4WindowTrunc p0 C)
                (phi4WindowTrunc p1 C - phi4WindowTrunc p0 C) t a) ⊗ₜ[ℂ]
              (flow (phi4WindowTrunc p0 C) t b)) ⊗ₜ[ℂ]
            (flow (phi4WindowTrunc p0 C) t c) +
          (((flow (phi4WindowTrunc p0 C) t a) ⊗ₜ[ℂ]
                (firstOrderDysonTerm (phi4WindowTrunc p0 C)
                  (phi4WindowTrunc p1 C - phi4WindowTrunc p0 C) t b)) ⊗ₜ[ℂ]
              (flow (phi4WindowTrunc p0 C) t c))) +
          (((flow (phi4WindowTrunc p0 C) t a) ⊗ₜ[ℂ]
                (flow (phi4WindowTrunc p0 C) t b)) ⊗ₜ[ℂ]
              (firstOrderDysonTerm (phi4WindowTrunc p0 C)
                (phi4WindowTrunc p1 C - phi4WindowTrunc p0 C) t c))))‖ ≤
      (Real.sqrt (phi4LadderConst p1 (2 * k)) * M / (C + 1 : ℝ) ^ k * t) *
          (‖b‖ * ‖c‖) +
        ‖a‖ * (Real.sqrt (phi4LadderConst p1 (2 * k)) * M / (C + 1 : ℝ) ^ k * t) *
          ‖c‖ +
        ‖a‖ * ‖b‖ *
          (Real.sqrt (phi4LadderConst p1 (2 * k)) * M / (C + 1 : ℝ) ^ k * t) +
        ((9 / 2 : ℝ) * (‖phi4WindowTrunc p1 C - phi4WindowTrunc p0 C‖ * t) ^ 2 +
          (3 / 2 : ℝ) *
            (‖phi4WindowTrunc p1 C - phi4WindowTrunc p0 C‖ * t) ^ 3) *
          (‖a‖ * ‖b‖ * ‖c‖) := by
  have hra := cutoff_rate_of_uniformAllTime p1 hM ht haM hC ha
  have hrb := cutoff_rate_of_uniformAllTime p1 hM ht hbM hC hb
  have hrc := cutoff_rate_of_uniformAllTime p1 hM ht hcM hC hc
  have hUb : ‖innerStoneFlow p1 t b‖ = ‖b‖ :=
    (innerStoneFlow_isStoneFlow p1).2.2.1 t b
  have hUc : ‖innerStoneFlow p1 t c‖ = ‖c‖ :=
    (innerStoneFlow_isStoneFlow p1).2.2.1 t c
  have hWa : ‖flow (phi4WindowTrunc p1 C) t a‖ = ‖a‖ :=
    norm_flow_apply (phi4WindowTrunc_selfAdjoint p1 C) t a
  have hWb : ‖flow (phi4WindowTrunc p1 C) t b‖ = ‖b‖ :=
    norm_flow_apply (phi4WindowTrunc_selfAdjoint p1 C) t b
  exact tensor_flow_bound_three_abs (innerStoneFlow p1 t)
    (flow (phi4WindowTrunc p1 C) t) _ a b c hUb hUc hWa hWb hra hrb hrc
    (phi4_window_threeParticle_first_order_remainder p0 p1 C t ht a b c)

set_option maxHeartbeats 2000000 in
-- reason: instantiating the cutoff-rate triple tensor remainder on polynomial seeds.
/-- **Core-state cutoff-rate three-particle first-order remainder.** -/
theorem phi4_unbounded_flow_core_threeParticle_first_order_remainder_rate
    (p0 p1 : Parameters) (C k : ℕ) (hC : 4 ≤ C) (t : ℝ) (ht : 0 ≤ t)
    {q r s : MvPolynomial (Fin 4) ℂ}
    (hq : q.totalDegree ≤ C) (hr : r.totalDegree ≤ C)
    (hs : s.totalDegree ≤ C) {M : ℝ} (hM : 0 ≤ M)
    (hqM : IsUniformAllTimeWindowMomentBound p1 (pgLp q) k M)
    (hrM : IsUniformAllTimeWindowMomentBound p1 (pgLp r) k M)
    (hsM : IsUniformAllTimeWindowMomentBound p1 (pgLp s) k M) :
    ‖((innerStoneFlow p1 t (pgLp q) ⊗ₜ[ℂ] innerStoneFlow p1 t (pgLp r)) ⊗ₜ[ℂ]
          innerStoneFlow p1 t (pgLp s)) -
      (((flow (phi4WindowTrunc p0 C) t (pgLp q)) ⊗ₜ[ℂ]
            (flow (phi4WindowTrunc p0 C) t (pgLp r))) ⊗ₜ[ℂ]
          (flow (phi4WindowTrunc p0 C) t (pgLp s)) +
        ((((firstOrderDysonTerm (phi4WindowTrunc p0 C)
                (phi4WindowTrunc p1 C - phi4WindowTrunc p0 C) t (pgLp q)) ⊗ₜ[ℂ]
              (flow (phi4WindowTrunc p0 C) t (pgLp r))) ⊗ₜ[ℂ]
            (flow (phi4WindowTrunc p0 C) t (pgLp s)) +
          (((flow (phi4WindowTrunc p0 C) t (pgLp q)) ⊗ₜ[ℂ]
                (firstOrderDysonTerm (phi4WindowTrunc p0 C)
                  (phi4WindowTrunc p1 C - phi4WindowTrunc p0 C) t (pgLp r))) ⊗ₜ[ℂ]
              (flow (phi4WindowTrunc p0 C) t (pgLp s)))) +
          (((flow (phi4WindowTrunc p0 C) t (pgLp q)) ⊗ₜ[ℂ]
                (flow (phi4WindowTrunc p0 C) t (pgLp r))) ⊗ₜ[ℂ]
              (firstOrderDysonTerm (phi4WindowTrunc p0 C)
                (phi4WindowTrunc p1 C - phi4WindowTrunc p0 C) t (pgLp s)))))‖ ≤
      (Real.sqrt (phi4LadderConst p1 (2 * k)) * M / (C + 1 : ℝ) ^ k * t) *
          (‖pgLp r‖ * ‖pgLp s‖) +
        ‖pgLp q‖ * (Real.sqrt (phi4LadderConst p1 (2 * k)) * M / (C + 1 : ℝ) ^ k * t) *
          ‖pgLp s‖ +
        ‖pgLp q‖ * ‖pgLp r‖ *
          (Real.sqrt (phi4LadderConst p1 (2 * k)) * M / (C + 1 : ℝ) ^ k * t) +
        ((9 / 2 : ℝ) * (‖phi4WindowTrunc p1 C - phi4WindowTrunc p0 C‖ * t) ^ 2 +
          (3 / 2 : ℝ) *
            (‖phi4WindowTrunc p1 C - phi4WindowTrunc p0 C‖ * t) ^ 3) *
          (‖pgLp q‖ * ‖pgLp r‖ * ‖pgLp s‖) :=
  phi4_unbounded_flow_threeParticle_first_order_remainder_rate p0 p1 C k hC t ht
    (pgLp_mem_polyWindow hq) (pgLp_mem_polyWindow hr) (pgLp_mem_polyWindow hs)
    hM hqM hrM hsM

end WindowDyson

section ResolventFlow

open MeasureTheory Filter Topology BookProof.ChapterStoneResolvent BookProof.BrstUnboundedLeakage
open BookProof.HermiteProductCore BookProof.YangMillsHermite MvPolynomial BookProof.StoneBridge
open BookProof.HermiteLadder
open scoped ENNReal
open scoped InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma hasDerivAt_damped_stoneU_neg (T : UnboundedSelfAdjoint H) {l : ℝ}
    (ψ : T.domain) (s : ℝ) :
    HasDerivAt (fun r : ℝ => Complex.exp (-((l : ℂ) * (r : ℂ))) • T.stoneU (-r) (ψ : H))
      (Complex.I • (Complex.exp (-((l : ℂ) * (s : ℂ))) •
        T.stoneU (-s) (T.op ψ + ((l : ℂ) * Complex.I) • (ψ : H)))) s := by
  let phase : ℝ → ℂ := fun r => Complex.exp (-((l : ℂ) * (r : ℂ)))
  let v : H := T.op ψ + ((l : ℂ) * Complex.I) • (ψ : H)
  have hp : HasDerivAt phase (phase s * (-(l : ℂ))) s := by
    have h1 : HasDerivAt (fun r : ℝ => -((l : ℂ) * (r : ℂ))) (-(l : ℂ)) s := by
      simpa using ((Complex.ofRealCLM.hasDerivAt (x := s)).const_mul (-(l : ℂ)))
    simpa [phase] using h1.cexp
  have hu : HasDerivAt (fun r : ℝ => T.stoneU (-r) (ψ : H))
      (T.stoneU (-s) (Complex.I • T.op ψ)) s := by
    have h := (T.hasDerivAt_stoneU ψ (0 - s)).comp_const_sub 0 s
    have hvec : -(T.stoneU (0 - s) ((-Complex.I) • T.op ψ)) =
        T.stoneU (-s) (Complex.I • T.op ψ) := by
      rw [show (0 : ℝ) - s = -s by ring]
      simp only [map_neg, map_smul, neg_smul, neg_neg]
    simpa only [zero_sub] using h.congr_deriv hvec
  have h := hp.smul hu
  have hderiv_eq :
      phase s • T.stoneU (-s) (Complex.I • T.op ψ) +
        (phase s * (-(l : ℂ))) • T.stoneU (-s) (ψ : H)
      = Complex.I • (phase s • T.stoneU (-s) v) := by
    have h1 : T.stoneU (-s) (Complex.I • T.op ψ) =
        Complex.I • T.stoneU (-s) (T.op ψ) := by rw [map_smul]
    have h2 : T.stoneU (-s) v =
        T.stoneU (-s) (T.op ψ) +
          ((l : ℂ) * Complex.I) • T.stoneU (-s) (ψ : H) := by
      simp [v, map_add, map_smul]
    have hcoeff : (Complex.I : ℂ) * phase s * ((l : ℂ) * Complex.I) =
        phase s * (-(l : ℂ)) := by
      calc Complex.I * phase s * ((l : ℂ) * Complex.I)
          = phase s * (Complex.I * Complex.I) * (l : ℂ) := by ring
        _ = phase s * (-1) * (l : ℂ) := by rw [Complex.I_mul_I]
        _ = phase s * (-(l : ℂ)) := by ring
    rw [h1, h2]
    simp only [smul_add, smul_smul]
    rw [mul_comm (phase s) Complex.I, ← mul_assoc, hcoeff]
  exact h.congr_deriv hderiv_eq

set_option maxHeartbeats 400000 in
-- reason: the improper integral of the damped reversed Stone flow needs norm estimates.
theorem integral_damped_stoneU_neg_shift (T : UnboundedSelfAdjoint H) {l : ℝ} (hl : 0 < l)
    (ψ : T.domain) :
    (∫ s in Set.Ioi (0 : ℝ),
        Complex.exp (-((l : ℂ) * (s : ℂ))) •
          T.stoneU (-s) (T.op ψ + ((l : ℂ) * Complex.I) • (ψ : H))) =
      Complex.I • (ψ : H) := by
  set v : H := T.op ψ + ((l : ℂ) * Complex.I) • (ψ : H) with hv
  set F : ℝ → H := fun s => Complex.exp (-((l : ℂ) * (s : ℂ))) • T.stoneU (-s) (ψ : H)
    with hFdef
  set g : ℝ → H := fun s => Complex.exp (-((l : ℂ) * (s : ℂ))) • T.stoneU (-s) v
    with hgdef
  have hderiv : ∀ s : ℝ, HasDerivAt F (Complex.I • g s) s := fun s =>
    hasDerivAt_damped_stoneU_neg T ψ s
  have hcont_g : Continuous g := by
    have hph : Continuous (fun s : ℝ => Complex.exp (-((l : ℂ) * (s : ℂ)))) := by
      fun_prop
    have hU : Continuous (fun s : ℝ => T.stoneU (-s) v) :=
      (T.continuous_stoneU_apply v).comp continuous_neg
    exact hph.smul hU
  have hnorm_g : ∀ s : ℝ, ‖g s‖ = Real.exp (-l * s) * ‖v‖ := by
    intro s
    rw [hgdef]
    simp only [norm_smul, T.norm_stoneU_apply]
    have hnorm : ‖Complex.exp (-((l : ℂ) * (s : ℂ)))‖ = Real.exp (-l * s) := by
      rw [Complex.norm_exp]
      congr 1
      simp [Complex.mul_re]
    rw [hnorm]
  have hint_g : IntegrableOn g (Set.Ioi (0 : ℝ)) volume := by
    have hbound : IntegrableOn (fun s : ℝ => Real.exp (-l * s) * ‖v‖) (Set.Ioi (0 : ℝ)) volume :=
      (integrableOn_exp_mul_Ioi (by linarith : -l < 0) 0).mul_const ‖v‖
    refine hbound.mono' hcont_g.aestronglyMeasurable ?_
    filter_upwards with s
    exact (hnorm_g s).le
  have hint_i : IntegrableOn (fun s : ℝ => Complex.I • g s) (Set.Ioi (0 : ℝ)) volume := by
    have h := Integrable.smul (μ := volume.restrict (Set.Ioi (0 : ℝ))) Complex.I hint_g
    simpa using h
  have hFzero : F 0 = (ψ : H) := by
    rw [hFdef]
    simp only [Complex.ofReal_zero, mul_zero, neg_zero, Complex.exp_zero, one_smul]
    simpa using congrArg (fun L : H →L[ℂ] H => L (ψ : H)) T.stoneU_zero
  have htend : Tendsto F atTop (𝓝 0) := by
    have hnorm : ∀ s : ℝ, ‖F s‖ = Real.exp (-l * s) * ‖(ψ : H)‖ := by
      intro s
      simp only [F, norm_smul, T.norm_stoneU_apply]
      have hnorm' : ‖Complex.exp (-((l : ℂ) * (s : ℂ)))‖ = Real.exp (-l * s) := by
        rw [Complex.norm_exp]
        congr 1
        simp [Complex.mul_re]
      rw [hnorm']
    have hexp : Tendsto (fun s : ℝ => Real.exp (-(l * s))) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp (Tendsto.const_mul_atTop hl tendsto_id)
    have hmul : Tendsto (fun s : ℝ => Real.exp (-l * s) * ‖(ψ : H)‖) atTop (𝓝 0) := by
      have h' : Tendsto (fun s : ℝ => Real.exp (-(l * s)) * ‖(ψ : H)‖) atTop
          (𝓝 (0 * ‖(ψ : H)‖)) := hexp.mul tendsto_const_nhds
      rw [zero_mul] at h'
      simpa [neg_mul] using h'
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    simpa [hnorm] using hmul
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' (fun s _ => hderiv s) hint_i htend
  rw [integral_smul] at hftc
  have hI : Complex.I • (∫ s in Set.Ioi (0 : ℝ), g s) = -((ψ : H)) := by
    simpa [hFzero] using hftc
  calc (∫ s in Set.Ioi (0 : ℝ), g s)
      = ((-Complex.I) * Complex.I) • (∫ s in Set.Ioi (0 : ℝ), g s) := by
        simp
    _ = (-Complex.I) • (Complex.I • (∫ s in Set.Ioi (0 : ℝ), g s)) := by
        rw [smul_smul]
    _ = (-Complex.I) • (-((ψ : H))) := by rw [hI]
    _ = Complex.I • (ψ : H) := by
        simp [neg_smul]

private lemma integrableOn_damped_stoneU (T : UnboundedSelfAdjoint H) {l : ℝ} (hl : 0 < l)
    (x : H) :
    IntegrableOn (fun t : ℝ => Complex.exp (-((l : ℂ) * (t : ℂ))) • T.stoneU t x)
      (Set.Ioi (0 : ℝ)) volume := by
  have hcont : Continuous (fun t : ℝ => Complex.exp (-((l : ℂ) * (t : ℂ))) • T.stoneU t x) := by
    have hph : Continuous (fun t : ℝ => Complex.exp (-((l : ℂ) * (t : ℂ)))) := by fun_prop
    exact hph.smul (T.continuous_stoneU_apply x)
  have hnorm : ∀ t : ℝ, ‖Complex.exp (-((l : ℂ) * (t : ℂ))) • T.stoneU t x‖ =
      Real.exp (-l * t) * ‖x‖ := by
    intro t
    rw [norm_smul, T.norm_stoneU_apply]
    have h1 : ‖Complex.exp (-((l : ℂ) * (t : ℂ)))‖ = Real.exp (-l * t) := by
      rw [Complex.norm_exp]
      congr 1
      simp [Complex.mul_re]
    rw [h1]
  have hbound : IntegrableOn (fun t : ℝ => Real.exp (-l * t) * ‖x‖) (Set.Ioi (0 : ℝ)) volume :=
    (integrableOn_exp_mul_Ioi (by linarith : -l < 0) 0).mul_const ‖x‖
  refine hbound.mono' hcont.aestronglyMeasurable ?_
  filter_upwards with t
  exact (hnorm t).le

private lemma integrableOn_damped_stoneU_neg (T : UnboundedSelfAdjoint H) {l : ℝ} (hl : 0 < l)
    (v : H) :
    IntegrableOn (fun t : ℝ => Complex.exp (-((l : ℂ) * (t : ℂ))) • T.stoneU (-t) v)
      (Set.Ioi (0 : ℝ)) volume := by
  have hcont : Continuous (fun t : ℝ => Complex.exp (-((l : ℂ) * (t : ℂ))) • T.stoneU (-t) v) := by
    have hph : Continuous (fun t : ℝ => Complex.exp (-((l : ℂ) * (t : ℂ)))) := by fun_prop
    exact hph.smul ((T.continuous_stoneU_apply v).comp continuous_neg)
  have hnorm : ∀ t : ℝ, ‖Complex.exp (-((l : ℂ) * (t : ℂ))) • T.stoneU (-t) v‖ =
      Real.exp (-l * t) * ‖v‖ := by
    intro t
    rw [norm_smul, T.norm_stoneU_apply]
    have h1 : ‖Complex.exp (-((l : ℂ) * (t : ℂ)))‖ = Real.exp (-l * t) := by
      rw [Complex.norm_exp]
      congr 1
      simp [Complex.mul_re]
    rw [h1]
  have hbound : IntegrableOn (fun t : ℝ => Real.exp (-l * t) * ‖v‖) (Set.Ioi (0 : ℝ)) volume :=
    (integrableOn_exp_mul_Ioi (by linarith : -l < 0) 0).mul_const ‖v‖
  refine hbound.mono' hcont.aestronglyMeasurable ?_
  filter_upwards with t
  exact (hnorm t).le

set_option maxHeartbeats 800000 in
-- reason: the resolvent representation combines the damped Stone integral with the
-- self-adjoint domain test.
theorem resCLM_eq_integral_stoneFlow (T : UnboundedSelfAdjoint H) {l : ℝ} (hl : 0 < l)
    (x : H) :
    T.resCLM l x =
      Complex.I • (∫ t in Set.Ioi (0 : ℝ),
        Complex.exp (-((l : ℂ) * (t : ℂ))) • T.stoneU t x) := by
  set J : H := ∫ t in Set.Ioi (0 : ℝ),
    Complex.exp (-((l : ℂ) * (t : ℂ))) • T.stoneU t x with hJdef
  set z : H := Complex.I • J with hzdef
  have hint_f : IntegrableOn (fun t : ℝ => Complex.exp (-((l : ℂ) * (t : ℂ))) • T.stoneU t x)
      (Set.Ioi (0 : ℝ)) volume := integrableOn_damped_stoneU T hl x
  have hweak : ∀ ψ : T.domain,
      inner ℂ z (T.op ψ + ((l : ℂ) * Complex.I) • (ψ : H)) = inner ℂ x (ψ : H) := by
    intro ψ
    set w : H := T.op ψ + ((l : ℂ) * Complex.I) • (ψ : H) with hw
    have hcomm := (innerSL ℂ w).integral_comp_comm hint_f
    have hIinner : ⟪w, J⟫_ℂ =
        ∫ t in Set.Ioi (0 : ℝ),
          Complex.exp (-((l : ℂ) * (t : ℂ))) * ⟪w, T.stoneU t x⟫_ℂ := by
      change (innerSL ℂ w) J = _
      rw [← hcomm]
      refine integral_congr_ae (Eventually.of_forall fun t => ?_)
      dsimp only
      simp only [innerSL_apply_apply, inner_smul_right]
    have hsym : ∀ t : ℝ, ⟪w, T.stoneU t x⟫_ℂ = ⟪T.stoneU (-t) w, x⟫_ℂ := by
      intro t
      have h := BookProof.ChapterStoneMeasurable.WeakMeasurableUnitaryGroup.inner_stoneU_map_map
        T t (T.stoneU (-t) w) x
      rw [T.stoneU_apply_stoneU, show t + -t = 0 by ring, T.stoneU_zero] at h
      simpa using h
    have hstep : (∫ t in Set.Ioi (0 : ℝ),
          Complex.exp (-((l : ℂ) * (t : ℂ))) * ⟪w, T.stoneU t x⟫_ℂ) =
        ∫ t in Set.Ioi (0 : ℝ),
          Complex.exp (-((l : ℂ) * (t : ℂ))) * ⟪T.stoneU (-t) w, x⟫_ℂ := by
      refine integral_congr_ae (Eventually.of_forall fun t => ?_)
      dsimp only
      rw [hsym t]
    have hint_g : IntegrableOn (fun t : ℝ =>
        Complex.exp (-((l : ℂ) * (t : ℂ))) • T.stoneU (-t) w) (Set.Ioi (0 : ℝ)) volume :=
      integrableOn_damped_stoneU_neg T hl w
    have hIntX : (∫ t in Set.Ioi (0 : ℝ),
          Complex.exp (-((l : ℂ) * (t : ℂ))) * ⟪T.stoneU (-t) w, x⟫_ℂ) =
        starRingEnd ℂ (Complex.I * ⟪x, (ψ : H)⟫_ℂ) := by
      have hconj : (∫ t in Set.Ioi (0 : ℝ),
            Complex.exp (-((l : ℂ) * (t : ℂ))) * ⟪T.stoneU (-t) w, x⟫_ℂ) =
          starRingEnd ℂ (∫ t in Set.Ioi (0 : ℝ),
            Complex.exp (-((l : ℂ) * (t : ℂ))) * ⟪x, T.stoneU (-t) w⟫_ℂ) := by
        rw [← integral_conj]
        refine integral_congr_ae (Eventually.of_forall fun t => ?_)
        dsimp only
        have hreal : starRingEnd ℂ (Complex.exp (-((l : ℂ) * (t : ℂ)))) =
            Complex.exp (-((l : ℂ) * (t : ℂ))) := by
          rw [← Complex.exp_conj]
          congr 1
          simp [Complex.conj_ofReal]
        rw [map_mul, hreal, ← inner_conj_symm (T.stoneU (-t) w) x]
      have hshift := integral_damped_stoneU_neg_shift T hl ψ
      have hInt : (∫ t in Set.Ioi (0 : ℝ),
            Complex.exp (-((l : ℂ) * (t : ℂ))) * ⟪x, T.stoneU (-t) w⟫_ℂ) =
          Complex.I * ⟪x, (ψ : H)⟫_ℂ := by
        calc (∫ t in Set.Ioi (0 : ℝ),
              Complex.exp (-((l : ℂ) * (t : ℂ))) * ⟪x, T.stoneU (-t) w⟫_ℂ)
            = ∫ t in Set.Ioi (0 : ℝ),
                ⟪x, Complex.exp (-((l : ℂ) * (t : ℂ))) • T.stoneU (-t) w⟫_ℂ := by
              refine integral_congr_ae (Eventually.of_forall fun t => ?_)
              dsimp only
              rw [inner_smul_right]
          _ = ⟪x, ∫ t in Set.Ioi (0 : ℝ),
                Complex.exp (-((l : ℂ) * (t : ℂ))) • T.stoneU (-t) w⟫_ℂ := by
              exact (innerSL ℂ x).integral_comp_comm hint_g
          _ = ⟪x, Complex.I • (ψ : H)⟫_ℂ := by
              rw [hw, hshift]
          _ = Complex.I * ⟪x, (ψ : H)⟫_ℂ := by rw [inner_smul_right]
      rw [hconj, hInt]
    have hIz : ⟪w, z⟫_ℂ = Complex.I * ⟪w, J⟫_ℂ := by
      simp [z]
    have hwz : ⟪w, z⟫_ℂ = ⟪(ψ : H), x⟫_ℂ := by
      rw [hIz, hIinner, hstep, hIntX]
      simp only [map_mul, Complex.conj_I, inner_conj_symm]
      rw [← mul_assoc, mul_neg, Complex.I_mul_I]
      ring
    have hzw : ⟪z, w⟫_ℂ = ⟪x, (ψ : H)⟫_ℂ :=
      (by simpa only [inner_conj_symm] using congrArg (starRingEnd ℂ) hwz)
    simpa [hw] using hzw
  have hpair : ∀ ψ : T.domain,
      ⟪T.op ψ, z⟫_ℂ = ⟪(ψ : H), x + ((l : ℂ) * Complex.I) • z⟫_ℂ := by
    intro ψ
    have h := congrArg (starRingEnd ℂ) (hweak ψ)
    have h' : ⟪T.op ψ + ((l : ℂ) * Complex.I) • (ψ : H), z⟫_ℂ = ⟪(ψ : H), x⟫_ℂ := by
      simpa only [inner_conj_symm] using h
    have h2 : ⟪T.op ψ, z⟫_ℂ - ((l : ℂ) * Complex.I) * ⟪(ψ : H), z⟫_ℂ =
        ⟪(ψ : H), x⟫_ℂ := by
      simpa [inner_add_left, inner_smul_left, Complex.conj_I, mul_comm, mul_assoc] using h'
    have hgoal : ⟪(ψ : H), x + ((l : ℂ) * Complex.I) • z⟫_ℂ =
        ⟪(ψ : H), x⟫_ℂ + ((l : ℂ) * Complex.I) * ⟪(ψ : H), z⟫_ℂ := by
      conv_lhs =>
        rw [inner_add_right]
        rw [inner_smul_right]
    rw [hgoal]
    exact eq_add_of_sub_eq h2
  have hmem : z ∈ T.domain :=
    T.mem_domain_of_inner (phi := z) (eta := x + ((l : ℂ) * Complex.I) • z) hpair
  have hop : T.op ⟨z, hmem⟩ = x + ((l : ℂ) * Complex.I) • z :=
    T.op_eq_of_inner hmem hpair
  have hshift : T.shift l ⟨z, hmem⟩ = x := by
    rw [T.shift_apply, hop]
    module
  have hres : T.res l x = ⟨z, hmem⟩ := by
    have h := T.res_shift (ne_of_gt hl) ⟨z, hmem⟩
    rw [hshift] at h
    exact h
  have hval : T.resCLM l x = z := by
    simpa using congrArg (fun y : T.domain => (y : H)) hres
  simpa [z] using hval

/-- The unbounded scalar resolvent is the damped Stone-flow integral for positive shift. -/
theorem phi4_inner_resCLM_eq_integral_flow (p : Parameters) {l : ℝ} (hl : 0 < l)
    (x : L2d 4) :
    (innerSelfAdjoint p).resCLM l x =
      Complex.I • (∫ t in Set.Ioi (0 : ℝ),
        Complex.exp (-((l : ℂ) * (t : ℂ))) • innerStoneFlow p t x) := by
  have hflow_eq : ∀ t : ℝ, innerStoneFlow p t = (innerSelfAdjoint p).stoneU t := by
    intro t
    exact eq_stoneU_of_dense_core (T := innerSelfAdjoint p) (innerSelfAdjoint p).denseDomain
      (U := innerStoneFlow p) (innerStoneFlow_isStoneFlow p).1
      (fun x s => (innerStoneFlow_isStoneFlow p).2.2.2 (x : L2d 4) x.2 s) t
  have h := resCLM_eq_integral_stoneFlow (innerSelfAdjoint p) hl x
  simp_rw [← hflow_eq] at h
  exact h

private lemma norm_exp_neg_real_mul (l t : ℝ) :
    ‖Complex.exp (-((l : ℂ) * (t : ℂ)))‖ = Real.exp (-(l * t)) := by
  rw [Complex.norm_exp]
  have hre : (-((l : ℂ) * (t : ℂ))).re = -(l * t) := by
    simp [Complex.mul_re]
  rw [hre]

private lemma integrableOn_pow_mul_exp_neg_mul_Ioi (l : ℝ) (hl : 0 < l) (n : ℕ) :
    IntegrableOn (fun t : ℝ => t ^ n * Real.exp (-(l * t))) (Set.Ioi (0 : ℝ)) volume :=
  by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := (n : ℝ)) (b := l)
    (by linarith : -1 < (n : ℝ)) le_rfl hl
  simpa only [Real.rpow_one, Real.rpow_natCast, neg_mul] using h

private lemma integral_pow_mul_exp_neg_mul_Ioi (l : ℝ) (hl : 0 < l) (n : ℕ) :
    (∫ t in Set.Ioi (0 : ℝ), t ^ n * Real.exp (-(l * t))) =
      (n.factorial : ℝ) / l ^ (n + 1) := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := (n : ℝ) + 1) (r := l)
    (by positivity : 0 < (n : ℝ) + 1) hl
  have hsub : ((n : ℝ) + 1 - 1) = (n : ℝ) := by ring
  rw [hsub] at h
  have hcongr : (∫ t in Set.Ioi (0 : ℝ), t ^ n * Real.exp (-(l * t))) =
      ∫ t in Set.Ioi (0 : ℝ), t ^ (n : ℝ) * Real.exp (-(l * t)) := by
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    simp [Real.rpow_natCast]
  rw [hcongr, h]
  have hgamma : Real.Gamma ((n : ℝ) + 1) = (n.factorial : ℝ) := by
    simpa using Real.Gamma_nat_eq_factorial n
  rw [hgamma]
  have hpow : (1 / l) ^ ((n : ℝ) + 1) = 1 / l ^ (n + 1) := by
    rw [show ((n : ℝ) + 1) = ((n + 1 : ℕ) : ℝ) by norm_cast]
    simp only [Real.rpow_natCast, one_div, inv_pow]
  rw [hpow]
  have hlpow : l ^ (n + 1) ≠ 0 := pow_ne_zero _ (ne_of_gt hl)
  field_simp [hlpow]

private lemma integrableOn_majorant (l A B : ℝ) (hl : 0 < l) (K : ℕ) :
    IntegrableOn (fun t : ℝ => Real.exp (-(l * t)) * (A * t + B * t ^ (K + 1)))
      (Set.Ioi (0 : ℝ)) volume := by
  have h1 := integrableOn_pow_mul_exp_neg_mul_Ioi l hl 1
  have hK := integrableOn_pow_mul_exp_neg_mul_Ioi l hl (K + 1)
  have h1A : IntegrableOn (fun t : ℝ => A * (t ^ 1 * Real.exp (-(l * t))))
      (Set.Ioi (0 : ℝ)) volume :=
    h1.const_mul A
  have hKB : IntegrableOn (fun t : ℝ => B * (t ^ (K + 1) * Real.exp (-(l * t))))
      (Set.Ioi (0 : ℝ)) volume :=
    hK.const_mul B
  have hfun : (fun t : ℝ => Real.exp (-(l * t)) * (A * t + B * t ^ (K + 1))) =
      fun t : ℝ => A * (t ^ 1 * Real.exp (-(l * t))) +
        B * (t ^ (K + 1) * Real.exp (-(l * t))) := by
    funext t
    ring
  rw [hfun]
  exact h1A.add hKB

private lemma integral_majorant (l A B : ℝ) (hl : 0 < l) (K : ℕ) :
    (∫ t in Set.Ioi (0 : ℝ),
      Real.exp (-(l * t)) * (A * t + B * t ^ (K + 1))) =
      A / l ^ 2 + B * ((K + 1).factorial : ℝ) / l ^ (K + 2) := by
  have h1 := integrableOn_pow_mul_exp_neg_mul_Ioi l hl 1
  have hK := integrableOn_pow_mul_exp_neg_mul_Ioi l hl (K + 1)
  have h1A : IntegrableOn (fun t : ℝ => A * (t ^ 1 * Real.exp (-(l * t))))
      (Set.Ioi (0 : ℝ)) volume :=
    h1.const_mul A
  have hKB : IntegrableOn (fun t : ℝ => B * (t ^ (K + 1) * Real.exp (-(l * t))))
      (Set.Ioi (0 : ℝ)) volume :=
    hK.const_mul B
  have hfun : (fun t : ℝ => Real.exp (-(l * t)) * (A * t + B * t ^ (K + 1))) =
      fun t : ℝ => A * (t ^ 1 * Real.exp (-(l * t))) +
        B * (t ^ (K + 1) * Real.exp (-(l * t))) := by
    funext t
    ring
  rw [hfun, integral_add h1A hKB, integral_const_mul, integral_const_mul]
  rw [integral_pow_mul_exp_neg_mul_Ioi l hl 1,
    integral_pow_mul_exp_neg_mul_Ioi l hl (K + 1)]
  norm_num
  ring

private lemma integrableOn_windowDyson (p0 p1 : Parameters) (C K : ℕ)
    {l : ℝ} (hl : 0 < l) (x : L2d 4) :
    IntegrableOn (fun t : ℝ =>
      Complex.exp (-((l : ℂ) * (t : ℂ))) •
        (∑ k ∈ Finset.range (K + 1),
          dysonTerm (phi4WindowTrunc p0 C)
            (phi4WindowTrunc p1 C - phi4WindowTrunc p0 C) 1 k t) x)
      (Set.Ioi (0 : ℝ)) volume := by
  set W0 := phi4WindowTrunc p0 C with hW0def
  set D := phi4WindowTrunc p1 C - phi4WindowTrunc p0 C with hDdef
  have hW0 : IsSelfAdjoint W0 := phi4WindowTrunc_selfAdjoint p0 C
  have hterm : ∀ k : ℕ, IntegrableOn (fun t : ℝ =>
      Complex.exp (-((l : ℂ) * (t : ℂ))) • dysonTerm W0 D 1 k t x)
      (Set.Ioi (0 : ℝ)) volume := by
    intro k
    have hcont : Continuous (fun t : ℝ =>
        Complex.exp (-((l : ℂ) * (t : ℂ))) • dysonTerm W0 D 1 k t x) := by
      have hph : Continuous (fun t : ℝ => Complex.exp (-((l : ℂ) * (t : ℂ)))) := by
        fun_prop
      have hd : Continuous (fun t : ℝ => dysonTerm W0 D 1 k t) :=
        continuous_dysonTerm W0 D 1 k
      exact hph.smul (hd.clm_apply continuous_const)
    have hnorm : ∀ t ∈ Set.Ioi (0 : ℝ),
        ‖Complex.exp (-((l : ℂ) * (t : ℂ))) • dysonTerm W0 D 1 k t x‖ ≤
          (‖D‖ ^ k / (k.factorial : ℝ) * ‖x‖) *
            (t ^ k * Real.exp (-(l * t))) := by
      intro t ht
      have ht0 : 0 ≤ t := le_of_lt ht
      rw [norm_smul, norm_exp_neg_real_mul]
      have hdt := norm_dysonTerm_le W0 D hW0 1 k t ht0
      have hxnorm : ‖dysonTerm W0 D 1 k t x‖ ≤
          ‖dysonTerm W0 D 1 k t‖ * ‖x‖ := ContinuousLinearMap.le_opNorm _ x
      have hdt' : ‖dysonTerm W0 D 1 k t‖ ≤
          (‖D‖ * t) ^ k / (k.factorial : ℝ) := by
        have h1 : |(1 : ℝ)| * ‖D‖ * t = ‖D‖ * t := by rw [abs_one, one_mul]
        rwa [h1] at hdt
      have hpow : (‖D‖ * t) ^ k = ‖D‖ ^ k * t ^ k := by rw [mul_pow]
      calc Real.exp (-(l * t)) * ‖dysonTerm W0 D 1 k t x‖
          ≤ Real.exp (-(l * t)) * (‖dysonTerm W0 D 1 k t‖ * ‖x‖) :=
            mul_le_mul_of_nonneg_left hxnorm (Real.exp_pos _).le
        _ ≤ Real.exp (-(l * t)) *
              (((‖D‖ * t) ^ k / (k.factorial : ℝ)) * ‖x‖) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hdt' (norm_nonneg x))
              (Real.exp_pos _).le
        _ = (‖D‖ ^ k / (k.factorial : ℝ) * ‖x‖) *
              (t ^ k * Real.exp (-(l * t))) := by
            rw [hpow]
            ring
    have hbound : IntegrableOn (fun t : ℝ =>
        (‖D‖ ^ k / (k.factorial : ℝ) * ‖x‖) *
          (t ^ k * Real.exp (-(l * t)))) (Set.Ioi (0 : ℝ)) volume :=
      (integrableOn_pow_mul_exp_neg_mul_Ioi l hl k).const_mul _
    refine hbound.mono' hcont.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact hnorm t ht
  have hsum_int : IntegrableOn (fun t : ℝ =>
        ∑ k ∈ Finset.range (K + 1),
          Complex.exp (-((l : ℂ) * (t : ℂ))) • dysonTerm W0 D 1 k t x)
      (Set.Ioi (0 : ℝ)) volume :=
    integrable_finset_sum (Finset.range (K + 1)) fun k _ => hterm k
  refine hsum_int.congr_fun (fun t _ => ?_) measurableSet_Ioi
  rw [ContinuousLinearMap.sum_apply, Finset.smul_sum]

set_option maxHeartbeats 1200000 in
-- reason: the tail-bound resolvent error combines the damped Stone integral, the Dyson
-- sum integrability bound, and the factorial integral cancellation.
private lemma resCLM_window_dyson_error_of_tail_bound
    (p0 p1 : Parameters) (C K : ℕ) {l : ℝ} (hl : 0 < l) {x : L2d 4} {A B : ℝ}
    (hpoint : ∀ t : ℝ, 0 < t →
      ‖innerStoneFlow p1 t x -
        (∑ k ∈ Finset.range (K + 1),
          dysonTerm (phi4WindowTrunc p0 C)
            (phi4WindowTrunc p1 C - phi4WindowTrunc p0 C) 1 k t) x‖ ≤
        A * t + B * t ^ (K + 1)) :
    ‖(innerSelfAdjoint p1).resCLM l x -
      Complex.I • (∫ t in Set.Ioi (0 : ℝ),
        Complex.exp (-((l : ℂ) * (t : ℂ))) •
          (∑ k ∈ Finset.range (K + 1),
            dysonTerm (phi4WindowTrunc p0 C)
              (phi4WindowTrunc p1 C - phi4WindowTrunc p0 C) 1 k t) x)‖ ≤
      A / l ^ 2 + B * ((K + 1).factorial : ℝ) / l ^ (K + 2) := by
  set W0 := phi4WindowTrunc p0 C with hW0def
  set D := phi4WindowTrunc p1 C - phi4WindowTrunc p0 C with hDdef
  set S : ℝ → L2d 4 →L[ℂ] L2d 4 := fun t =>
    ∑ k ∈ Finset.range (K + 1), dysonTerm W0 D 1 k t with hSdef
  have hpoint' : ∀ t : ℝ, 0 < t →
      ‖innerStoneFlow p1 t x - S t x‖ ≤ A * t + B * t ^ (K + 1) := by
    intro t ht
    simpa only [S] using hpoint t ht
  have hf_int : IntegrableOn (fun t : ℝ =>
      Complex.exp (-((l : ℂ) * (t : ℂ))) • innerStoneFlow p1 t x)
      (Set.Ioi (0 : ℝ)) volume := by
    have h := integrableOn_damped_stoneU (innerSelfAdjoint p1) hl x
    have hflow_eq : ∀ t : ℝ, innerStoneFlow p1 t =
        (innerSelfAdjoint p1).stoneU t := by
      intro t
      exact eq_stoneU_of_dense_core (T := innerSelfAdjoint p1)
        (innerSelfAdjoint p1).denseDomain (U := innerStoneFlow p1)
        (innerStoneFlow_isStoneFlow p1).1
        (fun x s => (innerStoneFlow_isStoneFlow p1).2.2.2 (x : L2d 4) x.2 s) t
    simp_rw [← hflow_eq] at h
    exact h
  have hg_int : IntegrableOn (fun t : ℝ =>
      Complex.exp (-((l : ℂ) * (t : ℂ))) • S t x)
      (Set.Ioi (0 : ℝ)) volume := by
    have h := integrableOn_windowDyson p0 p1 C K hl x
    simpa only [S, W0, D] using h
  have hdiff_int : IntegrableOn (fun t : ℝ =>
      Complex.exp (-((l : ℂ) * (t : ℂ))) • innerStoneFlow p1 t x -
        Complex.exp (-((l : ℂ) * (t : ℂ))) • S t x)
      (Set.Ioi (0 : ℝ)) volume := hf_int.sub hg_int
  have hbound_ae : ∀ᵐ t : ℝ ∂(volume.restrict (Set.Ioi (0 : ℝ))),
      ‖Complex.exp (-((l : ℂ) * (t : ℂ))) • innerStoneFlow p1 t x -
        Complex.exp (-((l : ℂ) * (t : ℂ))) • S t x‖ ≤
      Real.exp (-(l * t)) * (A * t + B * t ^ (K + 1)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [← smul_sub, norm_smul, norm_exp_neg_real_mul]
    exact mul_le_mul_of_nonneg_left (hpoint' t ht) (Real.exp_pos _).le
  have hint_norm := norm_integral_le_of_norm_le
    (μ := volume.restrict (Set.Ioi (0 : ℝ)))
    (integrableOn_majorant l A B hl K) hbound_ae
  have hres := phi4_inner_resCLM_eq_integral_flow p1 hl x
  calc ‖(innerSelfAdjoint p1).resCLM l x -
        Complex.I • (∫ t in Set.Ioi (0 : ℝ),
          Complex.exp (-((l : ℂ) * (t : ℂ))) • S t x)‖
      = ‖(Complex.I • (∫ t in Set.Ioi (0 : ℝ),
            Complex.exp (-((l : ℂ) * (t : ℂ))) • innerStoneFlow p1 t x)) -
          Complex.I • (∫ t in Set.Ioi (0 : ℝ),
            Complex.exp (-((l : ℂ) * (t : ℂ))) • S t x)‖ := by
          rw [hres]
    _ = ‖Complex.I • ((∫ t in Set.Ioi (0 : ℝ),
            Complex.exp (-((l : ℂ) * (t : ℂ))) • innerStoneFlow p1 t x) -
          (∫ t in Set.Ioi (0 : ℝ),
            Complex.exp (-((l : ℂ) * (t : ℂ))) • S t x))‖ := by
          rw [smul_sub]
    _ = ‖(∫ t in Set.Ioi (0 : ℝ),
            Complex.exp (-((l : ℂ) * (t : ℂ))) • innerStoneFlow p1 t x) -
          (∫ t in Set.Ioi (0 : ℝ),
            Complex.exp (-((l : ℂ) * (t : ℂ))) • S t x)‖ := by
          rw [norm_smul, Complex.norm_I, one_mul]
    _ = ‖∫ t in Set.Ioi (0 : ℝ),
          (Complex.exp (-((l : ℂ) * (t : ℂ))) • innerStoneFlow p1 t x -
            Complex.exp (-((l : ℂ) * (t : ℂ))) • S t x)‖ := by
          rw [integral_sub hf_int hg_int]
    _ ≤ ∫ t in Set.Ioi (0 : ℝ),
          Real.exp (-(l * t)) * (A * t + B * t ^ (K + 1)) := hint_norm
    _ = A / l ^ 2 + B * ((K + 1).factorial : ℝ) / l ^ (K + 2) :=
          integral_majorant l A B hl K

set_option maxHeartbeats 1200000 in
-- reason: the tail-bound resolvent theorem elaborates the finite-window Dyson
-- operator sum on the polynomial window.
/-- **Window Dyson error for the reciprocal operator.**  The resolvent at positive
shift `l` is approximated by the damped integral of the finite-window Dyson partial
sum, with an explicit `O(l^{-2})` cutoff term and `O(l^{-(K+2)})` remainder term. -/
theorem phi4_resCLM_window_dyson_error (p0 p1 : Parameters) (C K : ℕ)
    {l : ℝ} (hl : 0 < l) {x : L2d 4} (hx : x ∈ polyWindow 4 C) :
    ‖(innerSelfAdjoint p1).resCLM l x -
      Complex.I • (∫ t in Set.Ioi (0 : ℝ),
        Complex.exp (-((l : ℂ) * (t : ℂ))) •
          (∑ k ∈ Finset.range (K + 1),
            dysonTerm (phi4WindowTrunc p0 C)
              (phi4WindowTrunc p1 C - phi4WindowTrunc p0 C) 1 k t) x)‖ ≤
      ‖truncDefect (innerSelfAdjoint p1) (polyWindow 4 C)
          (polyWindow_le_domain p1 C)‖ * ‖x‖ / l ^ 2 +
        ‖phi4WindowTrunc p1 C - phi4WindowTrunc p0 C‖ ^ (K + 1) * ‖x‖ /
          l ^ (K + 2) := by
  set W0 := phi4WindowTrunc p0 C with hW0def
  set D := phi4WindowTrunc p1 C - phi4WindowTrunc p0 C with hDdef
  set S : ℝ → L2d 4 →L[ℂ] L2d 4 := fun t =>
    ∑ k ∈ Finset.range (K + 1), dysonTerm W0 D 1 k t with hSdef
  let A : ℝ := ‖truncDefect (innerSelfAdjoint p1) (polyWindow 4 C)
      (polyWindow_le_domain p1 C)‖ * ‖x‖
  let B : ℝ := ‖D‖ ^ (K + 1) / ((K + 1).factorial : ℝ) * ‖x‖
  have hpoint : ∀ t : ℝ, 0 < t →
      ‖innerStoneFlow p1 t x - S t x‖ ≤ A * t + B * t ^ (K + 1) := by
    intro t ht
    have h := phi4_unbounded_flow_window_dyson_error p0 p1 C K t (le_of_lt ht) hx
    have htp : (‖D‖ * t) ^ (K + 1) = ‖D‖ ^ (K + 1) * t ^ (K + 1) := by
      rw [mul_pow]
    rw [htp] at h
    calc ‖innerStoneFlow p1 t x - S t x‖
        ≤ ‖truncDefect (innerSelfAdjoint p1) (polyWindow 4 C)
              (polyWindow_le_domain p1 C)‖ * ‖x‖ * t +
            (‖D‖ ^ (K + 1) * t ^ (K + 1)) /
              ((K + 1).factorial : ℝ) * ‖x‖ := by
          simpa only [S, W0, D] using h
      _ = A * t + B * t ^ (K + 1) := by
          dsimp only [A, B]
          ring
  have h := resCLM_window_dyson_error_of_tail_bound p0 p1 C K hl (x := x)
    (A := A) (B := B) (by
      intro t ht
      simpa only [S] using hpoint t ht)
  refine h.trans_eq ?_
  have hfac : ((K + 1).factorial : ℝ) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero (K + 1)
  dsimp only [A, B, D]
  field_simp [hfac, ne_of_gt hl]

set_option maxHeartbeats 1000000 in
-- reason: the cutoff-rate Dyson resolvent bound combines the window cutoff rate, the
-- finite-window Dyson remainder, and the tail-bound resolvent estimate.
/-- **Cutoff-rate Dyson error for the reciprocal operator.**  Under an all-time Hermite
moment bound on the windowed flow, the window cutoff term is replaced by the cutoff rate
`sqrt(phi4LadderConst p1 (2*k)) * M / (C+1)^k`, while the Dyson remainder stays
`O(l^{-(K+2)})`. -/
theorem phi4_resCLM_window_dyson_error_rate (p0 p1 : Parameters) (C k K : ℕ)
    (hC : 4 ≤ C) {l : ℝ} (hl : 0 < l) {x : L2d 4} (hx : x ∈ polyWindow 4 C)
    {M : ℝ} (hM : 0 ≤ M)
    (hmoment : ∀ s : ℝ, 0 ≤ s →
      hn (2 * k + phi4LadderOrder p1)
        (BookProof.BrstLeakage.flow
          (truncGen (innerSelfAdjoint p1) (polyWindow 4 C)
            (polyWindow_le_domain p1 C)) s x)
        ≤ ENNReal.ofReal (M ^ 2)) :
    ‖(innerSelfAdjoint p1).resCLM l x -
      Complex.I • (∫ t in Set.Ioi (0 : ℝ),
        Complex.exp (-((l : ℂ) * (t : ℂ))) •
          (∑ j ∈ Finset.range (K + 1),
            dysonTerm (phi4WindowTrunc p0 C)
              (phi4WindowTrunc p1 C - phi4WindowTrunc p0 C) 1 j t) x)‖ ≤
      Real.sqrt (phi4LadderConst p1 (2 * k)) * M / (C + 1 : ℝ) ^ k / l ^ 2 +
        ‖phi4WindowTrunc p1 C - phi4WindowTrunc p0 C‖ ^ (K + 1) * ‖x‖ /
          l ^ (K + 2) := by
  set D := phi4WindowTrunc p1 C - phi4WindowTrunc p0 C with hDdef
  set S : ℝ → L2d 4 →L[ℂ] L2d 4 := fun t =>
    ∑ j ∈ Finset.range (K + 1), dysonTerm (phi4WindowTrunc p0 C) D 1 j t
  let A : ℝ := Real.sqrt (phi4LadderConst p1 (2 * k)) * M / (C + 1 : ℝ) ^ k
  let B : ℝ := ‖D‖ ^ (K + 1) / ((K + 1).factorial : ℝ) * ‖x‖
  have hpoint : ∀ t : ℝ, 0 < t →
      ‖innerStoneFlow p1 t x - S t x‖ ≤ A * t + B * t ^ (K + 1) := by
    intro t ht
    have ht0 : 0 ≤ t := le_of_lt ht
    have hcut := phi4_window_cutoff_rate_of_hn_moment_bound p1 C k hC ht0 hx hM
      (fun s hs => hmoment s hs.1)
    have hcutA :
        ‖innerStoneFlow p1 t x -
          BookProof.BrstLeakage.flow (phi4WindowTrunc p1 C) t x‖ ≤ A * t := by
      have hW : BookProof.BrstLeakage.flow (phi4WindowTrunc p1 C) t x =
          BookProof.BrstLeakage.flow
            (truncGen (innerSelfAdjoint p1) (polyWindow 4 C)
              (polyWindow_le_domain p1 C)) t x := rfl
      rw [hW, norm_sub_rev]
      simpa only [A] using hcut
    have hdyson := phi4_window_dyson_remainder p0 p1 C K t ht0
    have hdysonB :
        ‖BookProof.BrstLeakage.flow (phi4WindowTrunc p1 C) t x - S t x‖ ≤
          B * t ^ (K + 1) := by
      have htp : (‖D‖ * t) ^ (K + 1) = ‖D‖ ^ (K + 1) * t ^ (K + 1) := by
        rw [mul_pow]
      calc ‖BookProof.BrstLeakage.flow (phi4WindowTrunc p1 C) t x - S t x‖
          = ‖(BookProof.BrstLeakage.flow (phi4WindowTrunc p1 C) t - S t) x‖ := rfl
        _ ≤ ‖BookProof.BrstLeakage.flow (phi4WindowTrunc p1 C) t - S t‖ * ‖x‖ :=
            ContinuousLinearMap.le_opNorm _ x
        _ ≤ ((‖D‖ * t) ^ (K + 1) / ((K + 1).factorial : ℝ)) * ‖x‖ :=
            mul_le_mul_of_nonneg_right hdyson (norm_nonneg x)
        _ = B * t ^ (K + 1) := by
            rw [htp]
            dsimp only [B]
            ring
    calc ‖innerStoneFlow p1 t x - S t x‖
        = ‖(innerStoneFlow p1 t x -
              BookProof.BrstLeakage.flow (phi4WindowTrunc p1 C) t x) +
            (BookProof.BrstLeakage.flow (phi4WindowTrunc p1 C) t x - S t x)‖ := by
            congr 1
            abel
      _ ≤ ‖innerStoneFlow p1 t x -
              BookProof.BrstLeakage.flow (phi4WindowTrunc p1 C) t x‖ +
            ‖BookProof.BrstLeakage.flow (phi4WindowTrunc p1 C) t x - S t x‖ :=
            norm_add_le _ _
      _ ≤ A * t + B * t ^ (K + 1) := add_le_add hcutA hdysonB
  have h := resCLM_window_dyson_error_of_tail_bound p0 p1 C K hl (x := x)
    (A := A) (B := B) (by
      intro t ht
      simpa only [S] using hpoint t ht)
  refine h.trans_eq ?_
  have hfac : ((K + 1).factorial : ℝ) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero (K + 1)
  dsimp only [A, B, D]
  field_simp [hfac, ne_of_gt hl]

private lemma phi4_window_allTime_hn_moment_bound (p : Parameters) (C k : ℕ)
    (hC : 4 ≤ C) {x : L2d 4} (hx : x ∈ polyWindow 4 C) :
    ∀ s : ℝ, 0 ≤ s →
      hn (2 * k + phi4LadderOrder p)
        (BookProof.BrstLeakage.flow
          (truncGen (innerSelfAdjoint p) (polyWindow 4 C)
            (polyWindow_le_domain p C)) s x)
        ≤ ENNReal.ofReal (((C + 1 : ℝ) ^ (2 * k + phi4LadderOrder p)) * ‖x‖ ^ 2) := by
  intro s hs
  exact phi4_window_hn_moment_bound p C k hC (t := s) hs hx s ⟨hs, le_rfl⟩

/-- **Unconditional cutoff-rate Dyson error for the reciprocal operator.**  The
all-time window moment bound `hn ≤ (C+1)^m ‖x‖^2` supplies an explicit `M` without a
moment hypothesis. -/
theorem phi4_resCLM_window_dyson_error_rate_unconditional
    (p0 p1 : Parameters) (C k K : ℕ) (hC : 4 ≤ C)
    {l : ℝ} (hl : 0 < l) {x : L2d 4} (hx : x ∈ polyWindow 4 C) :
    ‖(innerSelfAdjoint p1).resCLM l x -
      Complex.I • (∫ t in Set.Ioi (0 : ℝ),
        Complex.exp (-((l : ℂ) * (t : ℂ))) •
          (∑ j ∈ Finset.range (K + 1),
            dysonTerm (phi4WindowTrunc p0 C)
              (phi4WindowTrunc p1 C - phi4WindowTrunc p0 C) 1 j t) x)‖ ≤
      Real.sqrt (phi4LadderConst p1 (2 * k)) *
        Real.sqrt (((C + 1 : ℝ) ^ (2 * k + phi4LadderOrder p1)) * ‖x‖ ^ 2) /
        (C + 1 : ℝ) ^ k / l ^ 2 +
        ‖phi4WindowTrunc p1 C - phi4WindowTrunc p0 C‖ ^ (K + 1) * ‖x‖ /
          l ^ (K + 2) := by
  let M : ℝ := Real.sqrt (((C + 1 : ℝ) ^ (2 * k + phi4LadderOrder p1)) * ‖x‖ ^ 2)
  have hM : 0 ≤ M := Real.sqrt_nonneg _
  have hMsq : M ^ 2 =
      ((C + 1 : ℝ) ^ (2 * k + phi4LadderOrder p1)) * ‖x‖ ^ 2 :=
    Real.sq_sqrt (by positivity)
  refine phi4_resCLM_window_dyson_error_rate p0 p1 C k K hC hl hx hM ?_
  intro s hs
  have hbound := phi4_window_allTime_hn_moment_bound p1 C k hC hx s hs
  rwa [hMsq]

/-- **`C`-uniform cutoff-rate Dyson error for the reciprocal operator.**  The
`C`-independent moment bound replaces the `C`-dependent `M` and gives the
`C`-decaying cutoff term `O((C + 1)^{-k} / l^2)`. -/
theorem phi4_resCLM_window_dyson_error_rate_uniform
    (p0 p1 : Parameters) (C k K : ℕ) (hC : 4 ≤ C)
    {l : ℝ} (hl : 0 < l) {x : L2d 4} (hx : x ∈ polyWindow 4 C)
    {M : ℝ} (hM : 0 ≤ M)
    (hmoment : IsUniformAllTimeWindowMomentBound p1 x k M) :
    ‖(innerSelfAdjoint p1).resCLM l x -
      Complex.I • (∫ t in Set.Ioi (0 : ℝ),
        Complex.exp (-((l : ℂ) * (t : ℂ))) •
          (∑ j ∈ Finset.range (K + 1),
            dysonTerm (phi4WindowTrunc p0 C)
              (phi4WindowTrunc p1 C - phi4WindowTrunc p0 C) 1 j t) x)‖ ≤
      Real.sqrt (phi4LadderConst p1 (2 * k)) * M / (C + 1 : ℝ) ^ k / l ^ 2 +
        ‖phi4WindowTrunc p1 C - phi4WindowTrunc p0 C‖ ^ (K + 1) * ‖x‖ /
          l ^ (K + 2) := by
  refine phi4_resCLM_window_dyson_error_rate p0 p1 C k K hC hl hx hM ?_
  intro s hs
  simpa only [phi4WindowTrajectory] using hmoment C hC s hs

/-- **Core-state `C`-uniform cutoff-rate Dyson error for the reciprocal operator.** -/
theorem phi4_resCLM_core_dyson_error_rate_uniform
    (p0 p1 : Parameters) (C k K : ℕ) (hC : 4 ≤ C)
    {l : ℝ} (hl : 0 < l) {q : MvPolynomial (Fin 4) ℂ} (hq : q.totalDegree ≤ C)
    {M : ℝ} (hM : 0 ≤ M)
    (hmoment : IsUniformAllTimeWindowMomentBound p1 (pgLp q) k M) :
    ‖(innerSelfAdjoint p1).resCLM l (pgLp q) -
      Complex.I • (∫ t in Set.Ioi (0 : ℝ),
        Complex.exp (-((l : ℂ) * (t : ℂ))) •
          (∑ j ∈ Finset.range (K + 1),
            dysonTerm (phi4WindowTrunc p0 C)
              (phi4WindowTrunc p1 C - phi4WindowTrunc p0 C) 1 j t) (pgLp q))‖ ≤
      Real.sqrt (phi4LadderConst p1 (2 * k)) * M / (C + 1 : ℝ) ^ k / l ^ 2 +
        ‖phi4WindowTrunc p1 C - phi4WindowTrunc p0 C‖ ^ (K + 1) * ‖pgLp q‖ /
          l ^ (K + 2) :=
  phi4_resCLM_window_dyson_error_rate_uniform p0 p1 C k K hC hl
    (pgLp_mem_polyWindow hq) hM hmoment

private lemma integrableOn_damped_innerStoneFlow (p : Parameters) {l : ℝ} (hl : 0 < l)
    (x : L2d 4) :
    IntegrableOn (fun t : ℝ =>
      Complex.exp (-((l : ℂ) * (t : ℂ))) • innerStoneFlow p t x)
      (Set.Ioi (0 : ℝ)) volume := by
  have hflow_eq : ∀ t : ℝ, innerStoneFlow p t = (innerSelfAdjoint p).stoneU t := by
    intro t
    exact eq_stoneU_of_dense_core (T := innerSelfAdjoint p) (innerSelfAdjoint p).denseDomain
      (U := innerStoneFlow p) (innerStoneFlow_isStoneFlow p).1
      (fun y s => (innerStoneFlow_isStoneFlow p).2.2.2 (y : L2d 4) y.2 s) t
  have h := integrableOn_damped_stoneU (innerSelfAdjoint p) hl x
  refine h.congr_fun (fun t _ => ?_) measurableSet_Ioi
  simp only [hflow_eq]

set_option maxHeartbeats 1200000 in
-- reason: the finite-horizon truncated resolvent bound splits the damped integral
-- into the window interval and the exponentially small tail.
/-- **Finite-horizon truncated resolvent Dyson error.**  Only a `C`-uniform moment
bound on `[0, T]` is needed.  The resolvent is compared with the damped integral of
the finite-window Dyson partial sum over `(0, T]`; the omitted tail and the cutoff
term are bounded explicitly. -/
theorem phi4_resCLM_window_dyson_error_truncated_finite
    (p0 p1 : Parameters) (C k K : ℕ) (hC : 4 ≤ C)
    (T : ℝ) (hT : 0 ≤ T) {l : ℝ} (hl : 0 < l)
    {x : L2d 4} (hx : x ∈ polyWindow 4 C)
    {M : ℝ} (hM : 0 ≤ M)
    (hmoment : ∀ s ∈ Set.Icc (0 : ℝ) T,
      hn (2 * k + phi4LadderOrder p1)
        (BookProof.BrstLeakage.flow
          (truncGen (innerSelfAdjoint p1) (polyWindow 4 C)
            (polyWindow_le_domain p1 C)) s x)
        ≤ ENNReal.ofReal (M ^ 2)) :
    ‖(innerSelfAdjoint p1).resCLM l x -
      Complex.I • (∫ t in Set.Ioc (0 : ℝ) T,
        Complex.exp (-((l : ℂ) * (t : ℂ))) •
          (∑ j ∈ Finset.range (K + 1),
            dysonTerm (phi4WindowTrunc p0 C)
              (phi4WindowTrunc p1 C - phi4WindowTrunc p0 C) 1 j t) x)‖ ≤
      Real.sqrt (phi4LadderConst p1 (2 * k)) * M / (C + 1 : ℝ) ^ k * T ^ 2 +
        (‖phi4WindowTrunc p1 C - phi4WindowTrunc p0 C‖ ^ (K + 1) /
          ((K + 1).factorial : ℝ) * ‖x‖) * T ^ (K + 2) +
        ‖x‖ * Real.exp (-l * T) / l := by
  set W0 := phi4WindowTrunc p0 C
  set D := phi4WindowTrunc p1 C - phi4WindowTrunc p0 C
  set S : ℝ → L2d 4 →L[ℂ] L2d 4 := fun t =>
    ∑ j ∈ Finset.range (K + 1), dysonTerm W0 D 1 j t
  set f : ℝ → L2d 4 := fun t =>
    Complex.exp (-((l : ℂ) * (t : ℂ))) • innerStoneFlow p1 t x
  set g : ℝ → L2d 4 := fun t =>
    Complex.exp (-((l : ℂ) * (t : ℂ))) • S t x
  set a : ℝ := Real.sqrt (phi4LadderConst p1 (2 * k)) * M / (C + 1 : ℝ) ^ k
  set b : ℝ := ‖D‖ ^ (K + 1) / ((K + 1).factorial : ℝ) * ‖x‖
  have ha : 0 ≤ a := by
    dsimp only [a]
    positivity
  have hb : 0 ≤ b := by
    dsimp only [b]
    positivity
  have hpoint : ∀ t ∈ Set.Ioc (0 : ℝ) T,
      ‖innerStoneFlow p1 t x - S t x‖ ≤ a * t + b * t ^ (K + 1) := by
    intro t ht
    have ht0 : 0 ≤ t := le_of_lt ht.1
    have hmoment_t : ∀ s ∈ Set.Icc (0 : ℝ) t,
        hn (2 * k + phi4LadderOrder p1)
          (BookProof.BrstLeakage.flow
            (truncGen (innerSelfAdjoint p1) (polyWindow 4 C)
              (polyWindow_le_domain p1 C)) s x)
          ≤ ENNReal.ofReal (M ^ 2) :=
      fun s hs => hmoment s ⟨hs.1, le_trans hs.2 ht.2⟩
    have hd := phi4_unbounded_flow_window_dyson_error_rate_on
      p0 p1 C k K hC t ht0 hx hM hmoment_t
    have hRHS :
        Real.sqrt (phi4LadderConst p1 (2 * k)) * M / (C + 1 : ℝ) ^ k * t +
          (‖D‖ * t) ^ (K + 1) / ((K + 1).factorial : ℝ) * ‖x‖ =
        a * t + b * t ^ (K + 1) := by
      dsimp only [a, b]
      rw [mul_pow]
      ring
    simpa only [S, W0, D, hRHS] using hd
  have hf_int : IntegrableOn f (Set.Ioi (0 : ℝ)) volume :=
    integrableOn_damped_innerStoneFlow p1 hl x
  have hg_cont : Continuous g := by
    have hph : Continuous (fun t : ℝ => Complex.exp (-((l : ℂ) * (t : ℂ)))) := by
      fun_prop
    have hS : Continuous (fun t : ℝ => S t x) := by
      simp only [S, ContinuousLinearMap.sum_apply]
      refine continuous_finset_sum _ fun j _ => ?_
      exact (continuous_dysonTerm W0 D 1 j).clm_apply continuous_const
    exact hph.smul hS
  have hf_Ioc : IntegrableOn f (Set.Ioc (0 : ℝ) T) volume :=
    hf_int.mono_set (fun _ ht => ht.1)
  have hg_Ioc : IntegrableOn g (Set.Ioc (0 : ℝ) T) volume :=
    hg_cont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hf_tail : IntegrableOn f (Set.Ioi T) volume :=
    hf_int.mono_set (fun t (ht : t ∈ Set.Ioi T) => lt_of_le_of_lt hT ht)
  have hIoi_eq : Set.Ioi (0 : ℝ) = Set.Ioc (0 : ℝ) T ∪ Set.Ioi T := by
    ext t
    constructor
    · intro ht
      by_cases hle : t ≤ T
      · exact Or.inl ⟨ht, hle⟩
      · exact Or.inr (lt_of_not_ge hle)
    · rintro (ht | ht)
      · exact ht.1
      · exact lt_of_le_of_lt hT (show T < t from ht)
  have hdisj : Disjoint (Set.Ioc (0 : ℝ) T) (Set.Ioi T) := by
    rw [Set.disjoint_left]
    intro t ht hTt
    exact (not_lt_of_ge ht.2) hTt
  have hsplit : ∫ t in Set.Ioi (0 : ℝ), f t =
      (∫ t in Set.Ioc (0 : ℝ) T, f t) + ∫ t in Set.Ioi T, f t := by
    rw [hIoi_eq, setIntegral_union hdisj measurableSet_Ioi hf_Ioc hf_tail]
  have hdiff_norm : ∀ t ∈ Set.Ioc (0 : ℝ) T,
      ‖f t - g t‖ ≤ a * T + b * T ^ (K + 1) := by
    intro t ht
    have ht0 : 0 ≤ t := le_of_lt ht.1
    have hexp_le : Real.exp (-l * t) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      nlinarith [mul_pos hl ht.1]
    have hft : ‖innerStoneFlow p1 t x - S t x‖ ≤ a * t + b * t ^ (K + 1) :=
      hpoint t ht
    have hnorm : ‖f t - g t‖ =
        Real.exp (-l * t) * ‖innerStoneFlow p1 t x - S t x‖ := by
      dsimp only [f, g]
      rw [← smul_sub, norm_smul]
      congr 1
      rw [Complex.norm_exp]
      congr 1
      simp [Complex.mul_re]
    have h1 : a * t ≤ a * T := mul_le_mul_of_nonneg_left ht.2 ha
    have hpow : t ^ (K + 1) ≤ T ^ (K + 1) :=
      pow_le_pow_left₀ ht0 ht.2 (K + 1)
    have h2 : b * t ^ (K + 1) ≤ b * T ^ (K + 1) :=
      mul_le_mul_of_nonneg_left hpow hb
    have h3 : Real.exp (-l * t) * ‖innerStoneFlow p1 t x - S t x‖ ≤
        ‖innerStoneFlow p1 t x - S t x‖ :=
      mul_le_of_le_one_left (norm_nonneg _) hexp_le
    calc ‖f t - g t‖
        = Real.exp (-l * t) * ‖innerStoneFlow p1 t x - S t x‖ := hnorm
      _ ≤ ‖innerStoneFlow p1 t x - S t x‖ := h3
      _ ≤ a * t + b * t ^ (K + 1) := hft
      _ ≤ a * T + b * T ^ (K + 1) := add_le_add h1 h2
  have hconst_Ioc : IntegrableOn (fun _ : ℝ => a * T + b * T ^ (K + 1))
      (Set.Ioc (0 : ℝ) T) volume :=
    integrable_const _
  have hbound_Ioc : ‖(∫ t in Set.Ioc (0 : ℝ) T, f t) -
      (∫ t in Set.Ioc (0 : ℝ) T, g t)‖ ≤ a * T ^ 2 + b * T ^ (K + 2) := by
    have hdiff_int : (∫ t in Set.Ioc (0 : ℝ) T, f t) -
        (∫ t in Set.Ioc (0 : ℝ) T, g t) =
        ∫ t in Set.Ioc (0 : ℝ) T, (f t - g t) := by
      exact (integral_sub hf_Ioc hg_Ioc).symm
    rw [hdiff_int]
    have hnorm := norm_integral_le_of_norm_le hconst_Ioc
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        exact hdiff_norm t ht)
    have hval : ∫ _t in Set.Ioc (0 : ℝ) T, (a * T + b * T ^ (K + 1)) =
        (a * T + b * T ^ (K + 1)) * T := by
      rw [← intervalIntegral.integral_of_le hT, intervalIntegral.integral_const,
        smul_eq_mul]
      ring
    calc ‖∫ t in Set.Ioc (0 : ℝ) T, (f t - g t)‖
        ≤ ∫ _t in Set.Ioc (0 : ℝ) T, (a * T + b * T ^ (K + 1)) := hnorm
      _ = (a * T + b * T ^ (K + 1)) * T := hval
      _ = a * T ^ 2 + b * T ^ (K + 2) := by ring
  have hf_norm : ∀ t : ℝ, ‖f t‖ = Real.exp (-l * t) * ‖x‖ := by
    intro t
    dsimp only [f]
    rw [norm_smul, (innerStoneFlow_isStoneFlow p1).2.2.1 t x]
    congr 1
    rw [Complex.norm_exp]
    congr 1
    simp [Complex.mul_re]
  have htail_maj : IntegrableOn (fun t : ℝ => Real.exp (-l * t) * ‖x‖)
      (Set.Ioi T) volume :=
    (integrableOn_exp_mul_Ioi (by linarith : -l < 0) T).mul_const ‖x‖
  have htail_bound : ‖∫ t in Set.Ioi T, f t‖ ≤ ‖x‖ * Real.exp (-l * T) / l := by
    have hnorm := norm_integral_le_of_norm_le htail_maj
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
        rw [hf_norm t])
    have hval : ∫ t in Set.Ioi T, Real.exp (-l * t) * ‖x‖ =
        ‖x‖ * Real.exp (-l * T) / l := by
      rw [integral_mul_const, integral_exp_mul_Ioi (by linarith : -l < 0) T]
      field_simp [ne_of_gt hl]
    calc ‖∫ t in Set.Ioi T, f t‖
        ≤ ∫ t in Set.Ioi T, Real.exp (-l * t) * ‖x‖ := hnorm
      _ = ‖x‖ * Real.exp (-l * T) / l := hval
  have hmain : ‖(innerSelfAdjoint p1).resCLM l x -
      Complex.I • (∫ t in Set.Ioc (0 : ℝ) T, g t)‖ =
      ‖((∫ t in Set.Ioc (0 : ℝ) T, f t) -
        (∫ t in Set.Ioc (0 : ℝ) T, g t)) + (∫ t in Set.Ioi T, f t)‖ := by
    rw [phi4_inner_resCLM_eq_integral_flow p1 hl x, hsplit]
    have hsm : Complex.I • ((∫ t in Set.Ioc (0 : ℝ) T, f t) +
          ∫ t in Set.Ioi T, f t) - Complex.I • (∫ t in Set.Ioc (0 : ℝ) T, g t) =
        Complex.I • (((∫ t in Set.Ioc (0 : ℝ) T, f t) -
          ∫ t in Set.Ioc (0 : ℝ) T, g t) + ∫ t in Set.Ioi T, f t) := by
      simp only [smul_add, smul_sub]
      abel
    rw [hsm, norm_smul, Complex.norm_I, one_mul]
  have hcombine : ‖(innerSelfAdjoint p1).resCLM l x -
      Complex.I • (∫ t in Set.Ioc (0 : ℝ) T, g t)‖ ≤
      a * T ^ 2 + b * T ^ (K + 2) + ‖x‖ * Real.exp (-l * T) / l :=
    (hmain.le.trans (norm_add_le _ _)).trans (add_le_add hbound_Ioc htail_bound)
  simpa only [g, S, W0, D, a, b] using hcombine

/-- **Truncated resolvent Dyson error from the X2 generator estimate.** -/
theorem phi4_resCLM_window_dyson_error_truncated_finite_of_generator_estimate
    (p0 p1 : Parameters) (C k K : ℕ) (hC : 4 ≤ C)
    (T : ℝ) (hT : 0 ≤ T) {l : ℝ} (hl : 0 < l)
    {x : L2d 4} (hx : x ∈ polyWindow 4 C)
    {Kg : ℝ} (hKg : 0 ≤ Kg)
    (hgen : ∀ s ∈ Set.Icc (0 : ℝ) T,
      Real.sqrt (hn (2 * k + phi4LadderOrder p1)
        (BookProof.BrstUnboundedLeakage.truncGen (innerSelfAdjoint p1)
          (polyWindow 4 C) (polyWindow_le_domain p1 C)
          (phi4WindowTrajectory p1 x C s))).toReal ≤
      Kg * Real.sqrt (hn (2 * k + phi4LadderOrder p1)
        (phi4WindowTrajectory p1 x C s)).toReal) :
    ‖(innerSelfAdjoint p1).resCLM l x -
      Complex.I • (∫ t in Set.Ioc (0 : ℝ) T,
        Complex.exp (-((l : ℂ) * (t : ℂ))) •
          (∑ j ∈ Finset.range (K + 1),
            dysonTerm (phi4WindowTrunc p0 C)
              (phi4WindowTrunc p1 C - phi4WindowTrunc p0 C) 1 j t) x)‖ ≤
      Real.sqrt (phi4LadderConst p1 (2 * k)) *
        (Real.sqrt (hn (2 * k + phi4LadderOrder p1) x).toReal * Real.exp (Kg * T)) /
        (C + 1 : ℝ) ^ k * T ^ 2 +
        (‖phi4WindowTrunc p1 C - phi4WindowTrunc p0 C‖ ^ (K + 1) /
          ((K + 1).factorial : ℝ) * ‖x‖) * T ^ (K + 2) +
        ‖x‖ * Real.exp (-l * T) / l := by
  have hloc := phi4_window_hn_moment_bound_at_generator_estimate p1 x hKg hx hgen
  exact phi4_resCLM_window_dyson_error_truncated_finite p0 p1 C k K hC T hT hl hx
    (mul_nonneg (Real.sqrt_nonneg _) (Real.exp_nonneg _))
    (fun s hs => by simpa only [phi4WindowTrajectory] using hloc s hs)

/-- **Truncated resolvent Dyson error from the X2 static coercivity.** -/
theorem phi4_resCLM_window_dyson_error_truncated_finite_of_coercive
    (p0 p1 : Parameters) (C k K : ℕ) (hC : 4 ≤ C)
    (T : ℝ) (hT : 0 ≤ T) {l : ℝ} (hl : 0 < l)
    {x : L2d 4} (hx : x ∈ polyWindow 4 C)
    {A : ℝ} {q : ℕ} (hA : 0 ≤ A)
    (hcoerc : ∀ v ∈ polyWindow 4 C,
      hn (2 * k + phi4LadderOrder p1) v ≤
        ENNReal.ofReal A * ∑ j ∈ Finset.range q,
          hn 0 (((BookProof.BrstUnboundedLeakage.truncGen (innerSelfAdjoint p1)
            (polyWindow 4 C) (polyWindow_le_domain p1 C)) ^ j) v)) :
    ‖(innerSelfAdjoint p1).resCLM l x -
      Complex.I • (∫ t in Set.Ioc (0 : ℝ) T,
        Complex.exp (-((l : ℂ) * (t : ℂ))) •
          (∑ j ∈ Finset.range (K + 1),
            dysonTerm (phi4WindowTrunc p0 C)
              (phi4WindowTrunc p1 C - phi4WindowTrunc p0 C) 1 j t) x)‖ ≤
      Real.sqrt (phi4LadderConst p1 (2 * k)) *
        Real.sqrt (A * ∑ j ∈ Finset.range q,
          (∏ i ∈ Finset.range j,
            phi4LadderConst p1 (i * phi4LadderOrder p1)) *
            (hn (j * phi4LadderOrder p1) x).toReal) /
        (C + 1 : ℝ) ^ k * T ^ 2 +
        (‖phi4WindowTrunc p1 C - phi4WindowTrunc p0 C‖ ^ (K + 1) /
          ((K + 1).factorial : ℝ) * ‖x‖) * T ^ (K + 2) +
        ‖x‖ * Real.exp (-l * T) / l := by
  have hloc := phi4_window_hn_moment_bound_at_of_coercive (t := T) p1 x hA hx hcoerc
  exact phi4_resCLM_window_dyson_error_truncated_finite p0 p1 C k K hC T hT hl hx
    (Real.sqrt_nonneg _)
    (fun s hs => by simpa only [phi4WindowTrajectory] using hloc s hs)

/-- **Truncated resolvent Dyson error from the trajectory coercivity.** -/
theorem phi4_resCLM_window_dyson_error_truncated_finite_of_trajectory_coercive
    (p0 p1 : Parameters) (C k K : ℕ) (hC : 4 ≤ C)
    (T : ℝ) (hT : 0 ≤ T) {l : ℝ} (hl : 0 < l)
    {x : L2d 4} (hx : x ∈ polyWindow 4 C)
    {A : ℝ} {q : ℕ} (hA : 0 ≤ A)
    (hcoerc : ∀ s ∈ Set.Icc (0 : ℝ) T,
      hn (2 * k + phi4LadderOrder p1) (phi4WindowTrajectory p1 x C s) ≤
        ENNReal.ofReal A * ∑ j ∈ Finset.range q,
          hn 0 (((BookProof.BrstUnboundedLeakage.truncGen (innerSelfAdjoint p1)
            (polyWindow 4 C) (polyWindow_le_domain p1 C)) ^ j)
              (phi4WindowTrajectory p1 x C s))) :
    ‖(innerSelfAdjoint p1).resCLM l x -
      Complex.I • (∫ t in Set.Ioc (0 : ℝ) T,
        Complex.exp (-((l : ℂ) * (t : ℂ))) •
          (∑ j ∈ Finset.range (K + 1),
            dysonTerm (phi4WindowTrunc p0 C)
              (phi4WindowTrunc p1 C - phi4WindowTrunc p0 C) 1 j t) x)‖ ≤
      Real.sqrt (phi4LadderConst p1 (2 * k)) *
        Real.sqrt (A * ∑ j ∈ Finset.range q,
          (∏ i ∈ Finset.range j,
            phi4LadderConst p1 (i * phi4LadderOrder p1)) *
            (hn (j * phi4LadderOrder p1) x).toReal) /
        (C + 1 : ℝ) ^ k * T ^ 2 +
        (‖phi4WindowTrunc p1 C - phi4WindowTrunc p0 C‖ ^ (K + 1) /
          ((K + 1).factorial : ℝ) * ‖x‖) * T ^ (K + 2) +
        ‖x‖ * Real.exp (-l * T) / l := by
  have hloc := phi4_window_hn_moment_bound_at_of_trajectory_coercive (t := T)
    p1 x hA hx hcoerc
  exact phi4_resCLM_window_dyson_error_truncated_finite p0 p1 C k K hC T hT hl hx
    (Real.sqrt_nonneg _)
    (fun s hs => by simpa only [phi4WindowTrajectory] using hloc s hs)

/-- **Truncated resolvent Dyson error from the Taylor majorant.** -/
theorem phi4_resCLM_window_dyson_error_truncated_finite_of_taylor_majorant
    (p0 p1 : Parameters) (C k K : ℕ) (hC : 4 ≤ C)
    (T : ℝ) (hT : 0 ≤ T) {l : ℝ} (hl : 0 < l)
    {x : L2d 4} (hx : x ∈ polyWindow 4 C)
    (hmaj : Summable (phi4WindowTaylorMajorant p1 x k T)) :
    ‖(innerSelfAdjoint p1).resCLM l x -
      Complex.I • (∫ t in Set.Ioc (0 : ℝ) T,
        Complex.exp (-((l : ℂ) * (t : ℂ))) •
          (∑ j ∈ Finset.range (K + 1),
            dysonTerm (phi4WindowTrunc p0 C)
              (phi4WindowTrunc p1 C - phi4WindowTrunc p0 C) 1 j t) x)‖ ≤
      Real.sqrt (phi4LadderConst p1 (2 * k)) *
        (∑' n : ℕ, phi4WindowTaylorMajorant p1 x k T n) /
        (C + 1 : ℝ) ^ k * T ^ 2 +
        (‖phi4WindowTrunc p1 C - phi4WindowTrunc p0 C‖ ^ (K + 1) /
          ((K + 1).factorial : ℝ) * ‖x‖) * T ^ (K + 2) +
        ‖x‖ * Real.exp (-l * T) / l := by
  have hloc := phi4_window_hn_moment_bound_at_of_taylor_majorant p1 x hT hx hmaj
  have hM : 0 ≤ ∑' n : ℕ, phi4WindowTaylorMajorant p1 x k T n :=
    tsum_nonneg fun n => by
      unfold phi4WindowTaylorMajorant
      refine mul_nonneg (div_nonneg (pow_nonneg hT n) ?_) (Real.sqrt_nonneg _)
      positivity
  exact phi4_resCLM_window_dyson_error_truncated_finite p0 p1 C k K hC T hT hl hx hM
    (fun s hs => by simpa only [phi4WindowTrajectory] using hloc s hs)

/-- **Truncated resolvent Dyson error from the full Stone-flow moment bound.** -/
theorem phi4_resCLM_window_dyson_error_truncated_finite_of_full_moment
    (p0 p1 : Parameters) (C k K : ℕ) (hC : 4 ≤ C)
    (T : ℝ) (hT : 0 ≤ T) {l : ℝ} (hl : 0 < l)
    {x : L2d 4} (hx : x ∈ polyWindow 4 C)
    {Mfull : ℝ} (hMfull : 0 ≤ Mfull)
    (hfull : ∀ s ∈ Set.Icc (0 : ℝ) T,
      hn (2 * k + 2 * phi4LadderOrder p1)
        ((innerSelfAdjoint p1).stoneU s x) ≤ ENNReal.ofReal (Mfull ^ 2)) :
    ‖(innerSelfAdjoint p1).resCLM l x -
      Complex.I • (∫ t in Set.Ioc (0 : ℝ) T,
        Complex.exp (-((l : ℂ) * (t : ℂ))) •
          (∑ j ∈ Finset.range (K + 1),
            dysonTerm (phi4WindowTrunc p0 C)
              (phi4WindowTrunc p1 C - phi4WindowTrunc p0 C) 1 j t) x)‖ ≤
      Real.sqrt (phi4LadderConst p1 (2 * k)) *
        Real.sqrt (2 * Mfull ^ 2 +
          2 * (4 * (2 : ℝ) ^ phi4LadderOrder p1 *
            phi4LadderConst p1 0 * Mfull ^ 2 * T ^ 2)) /
        (C + 1 : ℝ) ^ k * T ^ 2 +
        (‖phi4WindowTrunc p1 C - phi4WindowTrunc p0 C‖ ^ (K + 1) /
          ((K + 1).factorial : ℝ) * ‖x‖) * T ^ (K + 2) +
        ‖x‖ * Real.exp (-l * T) / l := by
  have hloc := phi4_window_hn_moment_bound_at_of_full_moment p1 x
    hMfull hT hC hx hfull
  have hL := phi4LadderConst_nonneg p1 0
  have hX : 0 ≤ 2 * Mfull ^ 2 +
      2 * (4 * (2 : ℝ) ^ phi4LadderOrder p1 *
        phi4LadderConst p1 0 * Mfull ^ 2 * T ^ 2) := by positivity
  exact phi4_resCLM_window_dyson_error_truncated_finite p0 p1 C k K hC T hT hl hx
    (Real.sqrt_nonneg _)
    (fun s hs => by
      simpa [phi4WindowTrajectory, Real.sq_sqrt hX] using hloc s hs)

/-- **Truncated resolvent Dyson error from the named full-moment input.** -/
theorem phi4_resCLM_window_dyson_error_truncated_finite_of_fullStoneFlowMomentBound
    (p0 p1 : Parameters) (C k K : ℕ) (hC : 4 ≤ C)
    (T : ℝ) (hT : 0 ≤ T) {l : ℝ} (hl : 0 < l)
    {x : L2d 4} (hx : x ∈ polyWindow 4 C)
    {Mfull : ℝ} (hMfull : 0 ≤ Mfull)
    (hfull : IsFullStoneFlowMomentBound p1 x k T Mfull) :
    ‖(innerSelfAdjoint p1).resCLM l x -
      Complex.I • (∫ t in Set.Ioc (0 : ℝ) T,
        Complex.exp (-((l : ℂ) * (t : ℂ))) •
          (∑ j ∈ Finset.range (K + 1),
            dysonTerm (phi4WindowTrunc p0 C)
              (phi4WindowTrunc p1 C - phi4WindowTrunc p0 C) 1 j t) x)‖ ≤
      Real.sqrt (phi4LadderConst p1 (2 * k)) *
        Real.sqrt (2 * Mfull ^ 2 +
          2 * (4 * (2 : ℝ) ^ phi4LadderOrder p1 *
            phi4LadderConst p1 0 * Mfull ^ 2 * T ^ 2)) /
        (C + 1 : ℝ) ^ k * T ^ 2 +
        (‖phi4WindowTrunc p1 C - phi4WindowTrunc p0 C‖ ^ (K + 1) /
          ((K + 1).factorial : ℝ) * ‖x‖) * T ^ (K + 2) +
        ‖x‖ * Real.exp (-l * T) / l :=
  phi4_resCLM_window_dyson_error_truncated_finite_of_full_moment p0 p1 C k K hC T hT hl hx
    hMfull hfull

/-- **Core-state version of the resolvent window Dyson bound.**  Applies to every
polynomial-Gaussian core state `pgLp q` with window degree at least `q.totalDegree`. -/
theorem phi4_resCLM_core_dyson_error (p0 p1 : Parameters) (C K : ℕ)
    {l : ℝ} (hl : 0 < l) {q : MvPolynomial (Fin 4) ℂ} (hq : q.totalDegree ≤ C) :
    ‖(innerSelfAdjoint p1).resCLM l (pgLp q) -
      Complex.I • (∫ t in Set.Ioi (0 : ℝ),
        Complex.exp (-((l : ℂ) * (t : ℂ))) •
          (∑ k ∈ Finset.range (K + 1),
            dysonTerm (phi4WindowTrunc p0 C)
              (phi4WindowTrunc p1 C - phi4WindowTrunc p0 C) 1 k t) (pgLp q))‖ ≤
      ‖truncDefect (innerSelfAdjoint p1) (polyWindow 4 C)
          (polyWindow_le_domain p1 C)‖ * ‖pgLp q‖ / l ^ 2 +
        ‖phi4WindowTrunc p1 C - phi4WindowTrunc p0 C‖ ^ (K + 1) * ‖pgLp q‖ /
          l ^ (K + 2) :=
  phi4_resCLM_window_dyson_error p0 p1 C K hl (pgLp_mem_polyWindow hq)

private lemma integrableOn_damped_windowFlow (p : Parameters) (C : ℕ)
    {l : ℝ} (hl : 0 < l) (x : L2d 4) :
    IntegrableOn (fun t : ℝ => Complex.exp (-((l : ℂ) * (t : ℂ))) •
      BookProof.BrstLeakage.flow (phi4WindowTrunc p C) t x)
      (Set.Ioi (0 : ℝ)) volume := by
  have hcont : Continuous (fun t : ℝ =>
      Complex.exp (-((l : ℂ) * (t : ℂ))) •
        BookProof.BrstLeakage.flow (phi4WindowTrunc p C) t x) := by
    have hph : Continuous (fun t : ℝ => Complex.exp (-((l : ℂ) * (t : ℂ)))) := by
      fun_prop
    have hfl : Continuous (fun t : ℝ => BookProof.BrstLeakage.flow
        (phi4WindowTrunc p C) t) :=
      continuous_flow_const (phi4WindowTrunc p C)
    exact hph.smul (hfl.clm_apply continuous_const)
  have hnorm : ∀ t : ℝ,
      ‖Complex.exp (-((l : ℂ) * (t : ℂ))) •
        BookProof.BrstLeakage.flow (phi4WindowTrunc p C) t x‖ =
        Real.exp (-(l * t)) * ‖x‖ := by
    intro t
    rw [norm_smul, norm_exp_neg_real_mul,
      BookProof.BrstLeakage.norm_flow_apply (phi4WindowTrunc_selfAdjoint p C) t x]
  have hbound : IntegrableOn (fun t : ℝ => Real.exp (-(l * t)) * ‖x‖)
      (Set.Ioi (0 : ℝ)) volume := by
    have h := (integrableOn_exp_mul_Ioi (by linarith : -l < 0) 0).mul_const ‖x‖
    simpa [neg_mul] using h
  refine hbound.mono' hcont.aestronglyMeasurable ?_
  filter_upwards with t
  exact (hnorm t).le

set_option maxHeartbeats 1000000 in
-- reason: the bounded flow-tail version of the resolvent error needs the damped
-- Stone and window-flow integrals plus the real majorant calculation.
private lemma resCLM_window_flow_error_of_tail_bound (p : Parameters) (C : ℕ)
    {l : ℝ} (hl : 0 < l) {x : L2d 4} {A : ℝ}
    (hbound : ∀ t : ℝ, 0 ≤ t →
      ‖BookProof.BrstLeakage.flow (phi4WindowTrunc p C) t x - innerStoneFlow p t x‖ ≤
        A * t) :
    ‖(innerSelfAdjoint p).resCLM l x -
      Complex.I • (∫ t in Set.Ioi (0 : ℝ),
        Complex.exp (-((l : ℂ) * (t : ℂ))) •
          BookProof.BrstLeakage.flow (phi4WindowTrunc p C) t x)‖ ≤ A / l ^ 2 := by
  have hf_int : IntegrableOn (fun t : ℝ =>
      Complex.exp (-((l : ℂ) * (t : ℂ))) • innerStoneFlow p t x)
      (Set.Ioi (0 : ℝ)) volume := by
    have h := integrableOn_damped_stoneU (innerSelfAdjoint p) hl x
    have hflow_eq : ∀ t : ℝ, innerStoneFlow p t =
        (innerSelfAdjoint p).stoneU t := by
      intro t
      exact eq_stoneU_of_dense_core (T := innerSelfAdjoint p)
        (innerSelfAdjoint p).denseDomain (U := innerStoneFlow p)
        (innerStoneFlow_isStoneFlow p).1
        (fun x s => (innerStoneFlow_isStoneFlow p).2.2.2 (x : L2d 4) x.2 s) t
    simp_rw [← hflow_eq] at h
    exact h
  have hg_int := integrableOn_damped_windowFlow p C hl x
  have hdiff_int : IntegrableOn (fun t : ℝ =>
      Complex.exp (-((l : ℂ) * (t : ℂ))) • innerStoneFlow p t x -
        Complex.exp (-((l : ℂ) * (t : ℂ))) •
          BookProof.BrstLeakage.flow (phi4WindowTrunc p C) t x)
      (Set.Ioi (0 : ℝ)) volume := hf_int.sub hg_int
  have hmajor_int : IntegrableOn (fun t : ℝ => Real.exp (-(l * t)) * (A * t))
      (Set.Ioi (0 : ℝ)) volume := by
    have h := (integrableOn_pow_mul_exp_neg_mul_Ioi l hl 1).const_mul A
    have hfun : (fun t : ℝ => Real.exp (-(l * t)) * (A * t)) =
        fun t : ℝ => A * (t ^ 1 * Real.exp (-(l * t))) := by
      funext t
      ring
    rw [hfun]
    exact h
  have hbound_ae : ∀ᵐ t : ℝ ∂(volume.restrict (Set.Ioi (0 : ℝ))),
      ‖Complex.exp (-((l : ℂ) * (t : ℂ))) • innerStoneFlow p t x -
        Complex.exp (-((l : ℂ) * (t : ℂ))) •
          BookProof.BrstLeakage.flow (phi4WindowTrunc p C) t x‖ ≤
      Real.exp (-(l * t)) * (A * t) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [← smul_sub, norm_smul, norm_exp_neg_real_mul]
    calc Real.exp (-(l * t)) * ‖innerStoneFlow p t x -
            BookProof.BrstLeakage.flow (phi4WindowTrunc p C) t x‖
        = Real.exp (-(l * t)) *
            ‖BookProof.BrstLeakage.flow (phi4WindowTrunc p C) t x -
              innerStoneFlow p t x‖ := by rw [norm_sub_rev]
      _ ≤ Real.exp (-(l * t)) * (A * t) :=
            mul_le_mul_of_nonneg_left (hbound t (le_of_lt ht)) (Real.exp_pos _).le
  have hint_norm := norm_integral_le_of_norm_le
    (μ := volume.restrict (Set.Ioi (0 : ℝ))) hmajor_int hbound_ae
  have hres := phi4_inner_resCLM_eq_integral_flow p hl x
  calc ‖(innerSelfAdjoint p).resCLM l x -
        Complex.I • (∫ t in Set.Ioi (0 : ℝ),
          Complex.exp (-((l : ℂ) * (t : ℂ))) •
            BookProof.BrstLeakage.flow (phi4WindowTrunc p C) t x)‖
      = ‖(Complex.I • (∫ t in Set.Ioi (0 : ℝ),
            Complex.exp (-((l : ℂ) * (t : ℂ))) • innerStoneFlow p t x)) -
          Complex.I • (∫ t in Set.Ioi (0 : ℝ),
            Complex.exp (-((l : ℂ) * (t : ℂ))) •
              BookProof.BrstLeakage.flow (phi4WindowTrunc p C) t x)‖ := by
          rw [hres]
    _ = ‖Complex.I • ((∫ t in Set.Ioi (0 : ℝ),
            Complex.exp (-((l : ℂ) * (t : ℂ))) • innerStoneFlow p t x) -
          (∫ t in Set.Ioi (0 : ℝ),
            Complex.exp (-((l : ℂ) * (t : ℂ))) •
              BookProof.BrstLeakage.flow (phi4WindowTrunc p C) t x))‖ := by
          rw [smul_sub]
    _ = ‖(∫ t in Set.Ioi (0 : ℝ),
            Complex.exp (-((l : ℂ) * (t : ℂ))) • innerStoneFlow p t x) -
          (∫ t in Set.Ioi (0 : ℝ),
            Complex.exp (-((l : ℂ) * (t : ℂ))) •
              BookProof.BrstLeakage.flow (phi4WindowTrunc p C) t x)‖ := by
          rw [norm_smul, Complex.norm_I, one_mul]
    _ = ‖∫ t in Set.Ioi (0 : ℝ),
          (Complex.exp (-((l : ℂ) * (t : ℂ))) • innerStoneFlow p t x -
            Complex.exp (-((l : ℂ) * (t : ℂ))) •
              BookProof.BrstLeakage.flow (phi4WindowTrunc p C) t x)‖ := by
          rw [integral_sub hf_int hg_int]
    _ ≤ ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(l * t)) * (A * t) := hint_norm
    _ = A / l ^ 2 := by
          have hfun : (fun t : ℝ => Real.exp (-(l * t)) * (A * t)) =
              fun t : ℝ => A * (t ^ 1 * Real.exp (-(l * t))) := by
            funext t
            ring
          rw [hfun, integral_const_mul, integral_pow_mul_exp_neg_mul_Ioi l hl 1]
          norm_num
          ring

/-- **Finite-window flow error for the reciprocal operator.**  The resolvent
approximates the damped integral of the compressed finite-window flow up to the
single cutoff term `O(l^{-2})`. -/
theorem phi4_resCLM_window_flow_error (p : Parameters) (C K : ℕ)
    {l : ℝ} (hl : 0 < l) {x : L2d 4} (hx : x ∈ polyWindow 4 C) :
    ‖(innerSelfAdjoint p).resCLM l x -
      Complex.I • (∫ t in Set.Ioi (0 : ℝ),
        Complex.exp (-((l : ℂ) * (t : ℂ))) •
          BookProof.BrstLeakage.flow (phi4WindowTrunc p C) t x)‖ ≤
      ‖truncDefect (innerSelfAdjoint p) (polyWindow 4 C)
          (polyWindow_le_domain p C)‖ * ‖x‖ / l ^ 2 := by
  refine resCLM_window_flow_error_of_tail_bound p C hl (x := x)
    (A := ‖truncDefect (innerSelfAdjoint p) (polyWindow 4 C)
      (polyWindow_le_domain p C)‖ * ‖x‖) ?_
  intro t ht
  have h := phi4_window_flow_error_bound p (polyWindow 4 C)
    (polyWindow_le_domain p C) ht hx
  simpa only [phi4WindowTrunc, mul_assoc] using h

/-- **Cutoff-rate finite-window flow error for the reciprocal operator.**  Under an
all-time Hermite moment bound, the denominator `(C + 1)^k` from the flow cutoff rate
replaces the operator norm of `truncDefect`. -/
theorem phi4_resCLM_window_flow_error_rate (p : Parameters) (C k : ℕ) (hC : 4 ≤ C)
    {l : ℝ} (hl : 0 < l) {x : L2d 4} (hx : x ∈ polyWindow 4 C)
    {M : ℝ} (hM : 0 ≤ M)
    (hmoment : ∀ s : ℝ, 0 ≤ s →
      hn (2 * k + phi4LadderOrder p)
        (BookProof.BrstLeakage.flow
          (truncGen (innerSelfAdjoint p) (polyWindow 4 C)
            (polyWindow_le_domain p C)) s x)
        ≤ ENNReal.ofReal (M ^ 2)) :
    ‖(innerSelfAdjoint p).resCLM l x -
      Complex.I • (∫ t in Set.Ioi (0 : ℝ),
        Complex.exp (-((l : ℂ) * (t : ℂ))) •
          BookProof.BrstLeakage.flow (phi4WindowTrunc p C) t x)‖ ≤
      Real.sqrt (phi4LadderConst p (2 * k)) * M / (C + 1 : ℝ) ^ k / l ^ 2 := by
  refine resCLM_window_flow_error_of_tail_bound p C hl (x := x)
    (A := Real.sqrt (phi4LadderConst p (2 * k)) * M / (C + 1 : ℝ) ^ k) ?_
  intro t ht
  have hbound : ∀ s ∈ Set.Icc (0 : ℝ) t,
      hn (2 * k + phi4LadderOrder p)
        (BookProof.BrstLeakage.flow
          (truncGen (innerSelfAdjoint p) (polyWindow 4 C)
            (polyWindow_le_domain p C)) s x)
        ≤ ENNReal.ofReal (M ^ 2) := fun s hs => hmoment s hs.1
  have h := phi4_window_cutoff_rate_of_hn_moment_bound p C k hC ht hx hM hbound
  simpa only [phi4WindowTrunc] using h

/-- **Unconditional cutoff-rate finite-window flow error for the reciprocal operator.**
The all-time window moment bound supplies an explicit `M` without a moment hypothesis. -/
theorem phi4_resCLM_window_flow_error_rate_unconditional (p : Parameters) (C k : ℕ)
    (hC : 4 ≤ C) {l : ℝ} (hl : 0 < l) {x : L2d 4} (hx : x ∈ polyWindow 4 C) :
    ‖(innerSelfAdjoint p).resCLM l x -
      Complex.I • (∫ t in Set.Ioi (0 : ℝ),
        Complex.exp (-((l : ℂ) * (t : ℂ))) •
          BookProof.BrstLeakage.flow (phi4WindowTrunc p C) t x)‖ ≤
      Real.sqrt (phi4LadderConst p (2 * k)) *
        Real.sqrt (((C + 1 : ℝ) ^ (2 * k + phi4LadderOrder p)) * ‖x‖ ^ 2) /
        (C + 1 : ℝ) ^ k / l ^ 2 := by
  let M : ℝ := Real.sqrt (((C + 1 : ℝ) ^ (2 * k + phi4LadderOrder p)) * ‖x‖ ^ 2)
  have hM : 0 ≤ M := Real.sqrt_nonneg _
  have hMsq : M ^ 2 =
      ((C + 1 : ℝ) ^ (2 * k + phi4LadderOrder p)) * ‖x‖ ^ 2 :=
    Real.sq_sqrt (by positivity)
  refine phi4_resCLM_window_flow_error_rate p C k hC hl hx hM ?_
  intro s hs
  have hbound := phi4_window_allTime_hn_moment_bound p C k hC hx s hs
  rwa [hMsq]

/-- **`C`-uniform cutoff-rate finite-window flow error for the reciprocal operator.** -/
theorem phi4_resCLM_window_flow_error_rate_uniform (p : Parameters) (C k : ℕ)
    (hC : 4 ≤ C) {l : ℝ} (hl : 0 < l) {x : L2d 4} (hx : x ∈ polyWindow 4 C)
    {M : ℝ} (hM : 0 ≤ M)
    (hmoment : IsUniformAllTimeWindowMomentBound p x k M) :
    ‖(innerSelfAdjoint p).resCLM l x -
      Complex.I • (∫ t in Set.Ioi (0 : ℝ),
        Complex.exp (-((l : ℂ) * (t : ℂ))) •
          BookProof.BrstLeakage.flow (phi4WindowTrunc p C) t x)‖ ≤
      Real.sqrt (phi4LadderConst p (2 * k)) * M / (C + 1 : ℝ) ^ k / l ^ 2 := by
  refine phi4_resCLM_window_flow_error_rate p C k hC hl hx hM ?_
  intro s hs
  simpa only [phi4WindowTrajectory] using hmoment C hC s hs

/-- **Core-state `C`-uniform cutoff-rate finite-window flow error.** -/
theorem phi4_resCLM_core_flow_error_rate_uniform (p : Parameters) (C k : ℕ)
    (hC : 4 ≤ C) {l : ℝ} (hl : 0 < l) {q : MvPolynomial (Fin 4) ℂ}
    (hq : q.totalDegree ≤ C) {M : ℝ} (hM : 0 ≤ M)
    (hmoment : IsUniformAllTimeWindowMomentBound p (pgLp q) k M) :
    ‖(innerSelfAdjoint p).resCLM l (pgLp q) -
      Complex.I • (∫ t in Set.Ioi (0 : ℝ),
        Complex.exp (-((l : ℂ) * (t : ℂ))) •
          BookProof.BrstLeakage.flow (phi4WindowTrunc p C) t (pgLp q))‖ ≤
      Real.sqrt (phi4LadderConst p (2 * k)) * M / (C + 1 : ℝ) ^ k / l ^ 2 :=
  phi4_resCLM_window_flow_error_rate_uniform p C k hC hl
    (pgLp_mem_polyWindow hq) hM hmoment

/-- **Core-state finite-window flow resolvent error.** -/
theorem phi4_resCLM_core_flow_error (p : Parameters) (C K : ℕ)
    {l : ℝ} (hl : 0 < l) {q : MvPolynomial (Fin 4) ℂ} (hq : q.totalDegree ≤ C) :
    ‖(innerSelfAdjoint p).resCLM l (pgLp q) -
      Complex.I • (∫ t in Set.Ioi (0 : ℝ),
        Complex.exp (-((l : ℂ) * (t : ℂ))) •
          BookProof.BrstLeakage.flow (phi4WindowTrunc p C) t (pgLp q))‖ ≤
      ‖truncDefect (innerSelfAdjoint p) (polyWindow 4 C)
          (polyWindow_le_domain p C)‖ * ‖pgLp q‖ / l ^ 2 :=
  phi4_resCLM_window_flow_error p C K hl (pgLp_mem_polyWindow hq)

end ResolventFlow

end BookProof.Phi4.Perturbation
