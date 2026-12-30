import Mathlib
import BookProof.OSReconstruction.ChapterWeightedPositivePathMeasure
import BookProof.OSReconstruction.ChapterPathMeasureInduction

/-!
# Chapter StrangTransfer — P2 finite-`N` transfer identity for the Strang-weighted bridge

`cftproof.md` H3 / CF1 P2 asks for the transfer identity: cylinder expectations of the
interacting measure `mu_T^V` equal the interacting Feynman–Kac formula for `h_sigma` and the
H2 transfer.  The route chosen here is the finite-`N` Strang product route: first identify the
finite-`N` expectation with the `N`-fold iterated Strang-weighted Mehler transfer operator
`(e^{-εV/2} K_ε e^{-εV/2})^N`, then pass the limit through the H2 Trotter–Strang convergence
(whose required rate is recorded in the plan).

This module supplies the first half: the exact finite-`N` transfer identity for endpoint
observables,
```
∫ z, strangWeight ε V N (pathToSeq z) * φ (z (Fin.last N)) ∂ pathMeasure x (fun _ => ρ)
  = ((strangTransferStep ε V ρ)^[N] φ) x,
```
and its lift to the weighted positive-time path measure at the uniform grid.  The `N → ∞`
limit against the H2 semigroup matrix element is not proved here.
-/

set_option maxHeartbeats 800000

noncomputable section

namespace BookProof.StrangTransfer

open MeasureTheory Filter Topology
open BookProof.PathMeasureDyadic
open BookProof.StrangPotentialWeight
open BookProof.WeightedPathMeasure
open BookProof.WeightedPositivePathMeasure
open BookProof.FinitePathMeasure
open BookProof.PathMeasureMarginal
open BookProof.PathMeasureInduction
open BookProof.MehlerTransitionDensity

/-! ## Integrability of the Mehler kernel -/

/-- The Mehler kernel is integrable in its endpoint coordinate. -/
lemma integrable_mehlerKernel {ρ : ℝ} (hρ : ρ ^ 2 < 1) (x : ℝ) :
    Integrable (mehlerKernel ρ x) volume := by
  have hdenpos : 0 < 1 - ρ ^ 2 := by linarith
  let a : ℝ := (1 - ρ ^ 2)⁻¹
  have ha : 0 < a := inv_pos.mpr hdenpos
  have hInt0 : Integrable (fun y : ℝ => Real.exp (-a * y ^ 2)) :=
    integrable_exp_neg_mul_sq ha
  have hInt1 : Integrable (fun y : ℝ => Real.exp (-a * (y - ρ * x) ^ 2)) := by
    simpa [a] using hInt0.comp_sub_right (ρ * x)
  have hEq : mehlerKernel ρ x =
      fun y : ℝ => (Real.sqrt (Real.pi * (1 - ρ ^ 2)))⁻¹ *
        Real.exp (-a * (y - ρ * x) ^ 2) := by
    funext y
    dsimp [mehlerKernel]
    congr 2
    dsimp [a]
    field_simp [ne_of_gt hdenpos]
  rw [hEq]
  exact hInt1.const_mul _

/-! ## Splitting the Strang weight when one slice is appended -/

/-- **Strang weight one-slice recursion.**  Appending one slice to a path with `N ≥ 1` steps
multiplies the Strang weight by the two new half-step factors at the old and new endpoints. -/
lemma strangWeight_succ (ε : ℝ) (V : ℝ → ℝ) {N : ℕ} (hN : 1 ≤ N) (q : ℕ → ℝ) :
    strangWeight ε V (N + 1) q =
      strangWeight ε V N q *
        (Real.exp (-(ε / 2 * V (q N))) * Real.exp (-(ε / 2 * V (q (N + 1))))) := by
  unfold strangWeight
  rw [← Real.exp_add, ← Real.exp_add]
  congr 1
  have hsub : N + 1 - 1 = N := by omega
  rw [hsub]
  have hsplit : Finset.Icc 1 N = insert N (Finset.Icc 1 (N - 1)) := by
    ext j
    simp only [Finset.mem_Icc, Finset.mem_insert]
    constructor
    · intro hj
      by_cases h : j = N
      · exact Or.inl h
      · exact Or.inr ⟨by omega, by omega⟩
    · rintro (rfl | hj)
      · omega
      · omega
  have hnotmem : N ∉ Finset.Icc 1 (N - 1) := by
    simp only [Finset.mem_Icc]
    omega
  rw [hsplit, Finset.sum_insert hnotmem]
  ring

/-- Strang weights agree when the paths agree on the slices the weight reads. -/
lemma strangWeight_congr (ε : ℝ) (V : ℝ → ℝ) (N : ℕ) {q q' : ℕ → ℝ}
    (h0 : q 0 = q' 0) (hN : q N = q' N)
    (hmid : ∀ j ∈ Finset.Icc 1 (N - 1), q j = q' j) :
    strangWeight ε V N q = strangWeight ε V N q' := by
  unfold strangWeight
  apply congrArg Real.exp
  have hs : (Finset.Icc 1 (N - 1)).sum (fun j => ε * V (q j)) =
      (Finset.Icc 1 (N - 1)).sum (fun j => ε * V (q' j)) :=
    Finset.sum_congr rfl fun j hj => by rw [hmid j hj]
  rw [h0, hN, hs]

/-! ## One Strang-weighted Mehler transfer step -/

/-- One Strang-weighted Mehler transfer step: the half potential weight at the starting point,
the free Mehler step kernel `K_ρ`, and the half potential weight at the ending point. -/
def strangTransferStep (ε : ℝ) (V : ℝ → ℝ) (ρ : ℝ) (f : ℝ → ℝ) : ℝ → ℝ :=
  fun x => Real.exp (-(ε / 2 * V x)) *
    ∫ y : ℝ, Real.exp (-(ε / 2 * V y)) * mehlerKernel ρ x y * f y

lemma strangTransferStep_apply (ε : ℝ) (V : ℝ → ℝ) (ρ : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    strangTransferStep ε V ρ f x =
      Real.exp (-(ε / 2 * V x)) *
        ∫ y : ℝ, Real.exp (-(ε / 2 * V y)) * mehlerKernel ρ x y * f y := rfl

/-- **Measurability of one transfer step.** -/
lemma measurable_strangTransferStep (ε : ℝ) (V : ℝ → ℝ) (hV : Measurable V) (ρ : ℝ)
    (hρ : ρ ^ 2 < 1) {f : ℝ → ℝ} (hf : Measurable f) :
    Measurable (strangTransferStep ε V ρ f) := by
  have hpre : Measurable (fun x : ℝ => Real.exp (-(ε / 2 * V x))) :=
    Real.continuous_exp.measurable.comp ((measurable_const.mul hV).neg)
  have hbase : Measurable (fun x : ℝ =>
      ∫ y : ℝ, Real.exp (-(ε / 2 * V y)) * mehlerKernel ρ x y * f y) := by
    have hsm : StronglyMeasurable (fun x : ℝ =>
        ∫ y : ℝ, Real.exp (-(ε / 2 * V y)) * mehlerKernel ρ x y * f y) := by
      apply StronglyMeasurable.integral_prod_right
        (f := fun x y => Real.exp (-(ε / 2 * V y)) * mehlerKernel ρ x y * f y)
        (ν := volume)
      change StronglyMeasurable (fun p : ℝ × ℝ =>
        Real.exp (-(ε / 2 * V p.2)) * mehlerKernel ρ p.1 p.2 * f p.2)
      have h1 : Measurable (fun p : ℝ × ℝ =>
          Real.exp (-(ε / 2 * V p.2))) :=
        Real.continuous_exp.measurable.comp
          ((measurable_const.mul (hV.comp measurable_snd)).neg)
      have h2 : Continuous (fun p : ℝ × ℝ => mehlerKernel ρ p.1 p.2) := by
        unfold mehlerKernel
        fun_prop
      have h3 : Measurable (fun p : ℝ × ℝ => f p.2) := hf.comp measurable_snd
      exact ((h1.mul h2.measurable).mul h3).stronglyMeasurable
    exact hsm.measurable
  exact hpre.mul hbase

/-- **Boundedness of one transfer step.**  For `0 ≤ ε`, a potential bounded below by `m`, and a
bounded measurable observable, the transfer step is uniformly bounded. -/
theorem strangTransferStep_bounded (ε : ℝ) (hε : 0 ≤ ε) (V : ℝ → ℝ) (hV : Measurable V)
    (ρ : ℝ) (hρ : ρ ^ 2 < 1) {m : ℝ} (hfloor : ∀ q, m ≤ V q)
    {f : ℝ → ℝ} (hf : Measurable f) {C : ℝ} (hC : 0 ≤ C) (hfb : ∀ y, |f y| ≤ C) :
    ∃ C' : ℝ, 0 ≤ C' ∧ ∀ x, |strangTransferStep ε V ρ f x| ≤ C' := by
  refine ⟨Real.exp (-(ε / 2 * m)) * (Real.exp (-(ε / 2 * m)) * C), by positivity,
    fun x => ?_⟩
  have hhalf : 0 ≤ ε / 2 := by linarith
  have hpre_le : Real.exp (-(ε / 2 * V x)) ≤ Real.exp (-(ε / 2 * m)) := by
    apply Real.exp_le_exp.mpr
    have := mul_le_mul_of_nonneg_left (hfloor x) hhalf
    linarith
  have hpre_pos : 0 < Real.exp (-(ε / 2 * V x)) := Real.exp_pos _
  have hpre_le' : |Real.exp (-(ε / 2 * V x))| = Real.exp (-(ε / 2 * V x)) :=
    abs_of_pos hpre_pos
  have hinner_le : |∫ y : ℝ, Real.exp (-(ε / 2 * V y)) * mehlerKernel ρ x y * f y| ≤
      Real.exp (-(ε / 2 * m)) * C := by
    have hg_le : ∀ y : ℝ, |Real.exp (-(ε / 2 * V y)) * mehlerKernel ρ x y * f y| ≤
        Real.exp (-(ε / 2 * m)) * C * mehlerKernel ρ x y := by
      intro y
      have hVy : Real.exp (-(ε / 2 * V y)) ≤ Real.exp (-(ε / 2 * m)) := by
        apply Real.exp_le_exp.mpr
        have := mul_le_mul_of_nonneg_left (hfloor y) hhalf
        linarith
      have hKpos : 0 ≤ mehlerKernel ρ x y := le_of_lt (mehlerKernel_pos hρ x y)
      rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg hKpos]
      calc Real.exp (-(ε / 2 * V y)) * mehlerKernel ρ x y * |f y|
          ≤ Real.exp (-(ε / 2 * m)) * mehlerKernel ρ x y * C := by gcongr; exact hfb y
        _ = Real.exp (-(ε / 2 * m)) * C * mehlerKernel ρ x y := by ring
    have hg_int : Integrable (fun y : ℝ =>
        Real.exp (-(ε / 2 * V y)) * mehlerKernel ρ x y * f y) volume := by
      have hmeas : AEStronglyMeasurable (fun y : ℝ =>
          Real.exp (-(ε / 2 * V y)) * mehlerKernel ρ x y * f y) volume := by
        have h1 : Measurable (fun y : ℝ => Real.exp (-(ε / 2 * V y))) :=
          Real.continuous_exp.measurable.comp ((measurable_const.mul hV).neg)
        have h2 : Continuous (fun y : ℝ => mehlerKernel ρ x y) := by
          unfold mehlerKernel
          fun_prop
        exact ((h1.mul h2.measurable).mul hf).aestronglyMeasurable
      exact Integrable.mono' ((integrable_mehlerKernel hρ x).const_mul
        (Real.exp (-(ε / 2 * m)) * C)) hmeas
        (Filter.Eventually.of_forall hg_le)
    have hIntK : (∫ y : ℝ, mehlerKernel ρ x y) = 1 := mehlerKernel_integral hρ x
    calc |∫ y : ℝ, Real.exp (-(ε / 2 * V y)) * mehlerKernel ρ x y * f y|
        ≤ ∫ y : ℝ, |Real.exp (-(ε / 2 * V y)) * mehlerKernel ρ x y * f y| :=
          abs_integral_le_integral_abs
      _ ≤ ∫ y : ℝ, Real.exp (-(ε / 2 * m)) * C * mehlerKernel ρ x y :=
          integral_mono_ae hg_int.norm
            ((integrable_mehlerKernel hρ x).const_mul (Real.exp (-(ε / 2 * m)) * C))
            (Filter.Eventually.of_forall hg_le)
      _ = Real.exp (-(ε / 2 * m)) * C * 1 := by
          rw [integral_const_mul, hIntK]
      _ = Real.exp (-(ε / 2 * m)) * C := by ring
  rw [strangTransferStep_apply, abs_mul, hpre_le']
  calc Real.exp (-(ε / 2 * V x)) *
        |∫ y : ℝ, Real.exp (-(ε / 2 * V y)) * mehlerKernel ρ x y * f y|
      ≤ Real.exp (-(ε / 2 * m)) * (Real.exp (-(ε / 2 * m)) * C) :=
        mul_le_mul hpre_le hinner_le (abs_nonneg _) (le_of_lt (Real.exp_pos _))
    _ = Real.exp (-(ε / 2 * m)) * (Real.exp (-(ε / 2 * m)) * C) := rfl

/-! ## Splitting integrals against the finite path measure at the last coordinate -/

lemma pathToSeq_piFinSuccAbove_symm_le {N : ℕ}
    (p : ℝ × (Fin (N + 1) → ℝ)) (j : ℕ) (hj : j ≤ N) :
    pathToSeq ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (N + 2) => ℝ)
      (Fin.last (N + 1))).symm p) j = pathToSeq p.2 j := by
  unfold pathToSeq
  have h1 : j < N + 2 := by omega
  have h2 : j < N + 1 := by omega
  simp only [dif_pos h1, dif_pos h2]
  have hfin : (⟨j, h1⟩ : Fin (N + 2)) = (⟨j, h2⟩ : Fin (N + 1)).castSucc := by
    ext
    rfl
  rw [hfin]
  simp only [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, Equiv.coe_fn_mk]
  have hcast : (⟨j, h2⟩ : Fin (N + 1)).castSucc =
      (Fin.last (N + 1)).succAbove (⟨j, h2⟩ : Fin (N + 1)) :=
    (Fin.succAbove_of_castSucc_lt (Fin.last (N + 1)) ⟨j, h2⟩ (Fin.castSucc_lt_last ⟨j, h2⟩)).symm
  rw [hcast]
  exact @Fin.insertNth_apply_succAbove (N + 1) (fun _ : Fin (N + 2) => ℝ)
    (Fin.last (N + 1)) p.1 p.2 ⟨j, h2⟩

lemma pathToSeq_piFinSuccAbove_symm_last {N : ℕ}
    (p : ℝ × (Fin (N + 1) → ℝ)) :
    pathToSeq ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (N + 2) => ℝ)
      (Fin.last (N + 1))).symm p) (N + 1) = p.1 := by
  unfold pathToSeq
  have h1 : N + 1 < N + 2 := by omega
  simp only [dif_pos h1]
  have hfin : (⟨N + 1, h1⟩ : Fin (N + 2)) = Fin.last (N + 1) := by
    ext
    simp
  rw [hfin]
  simp [MeasurableEquiv.piFinSuccAbove_symm_apply]

lemma piFinSuccAbove_symm_apply_last {N : ℕ}
    (p : ℝ × (Fin (N + 1) → ℝ)) :
    ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (N + 2) => ℝ)
      (Fin.last (N + 1))).symm p) (Fin.last (N + 1)) = p.1 := by
  have h := pathToSeq_piFinSuccAbove_symm_last (N := N) p
  unfold pathToSeq at h
  have hlt : N + 1 < N + 2 := by omega
  simpa [hlt, Fin.last] using h

/-- **Splitting a real integral at the last coordinate.**  Pushing `pathMeasure x ρ` through
`piFinSuccAbove` at the last coordinate and converting the density gives the integral over
`volume × pathMeasure` against the final Mehler kernel. -/
lemma pathMeasure_integral_last_split {N : ℕ} (ρ : Fin (N + 1) → ℝ)
    (hρ : ∀ i, (ρ i) ^ 2 < 1) (x : ℝ)
    (F : (Fin (N + 2) → ℝ) → ℝ) (hF : Measurable F) :
    (∫ z : Fin (N + 2) → ℝ, F z ∂ pathMeasure x ρ) =
      ∫ p : ℝ × (Fin (N + 1) → ℝ),
        F ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (N + 2) => ℝ)
          (Fin.last (N + 1))).symm p) *
          mehlerKernel (ρ (Fin.last N)) (p.2 (Fin.last N)) p.1
        ∂(volume.prod (pathMeasure x (fun j : Fin N => ρ j.castSucc))) := by
  classical
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (N + 2) => ℝ) (Fin.last (N + 1))
  let ν := pathMeasure x (fun j : Fin N => ρ j.castSucc)
  let K : ℝ × (Fin (N + 1) → ℝ) → ENNReal := fun p =>
    ENNReal.ofReal (mehlerKernel (ρ (Fin.last N)) (p.2 (Fin.last N)) p.1)
  have hf_meas : Measurable (fun p : ℝ × (Fin (N + 1) → ℝ) => F (e.symm p)) :=
    hF.comp e.symm.measurable
  have hKmeas : Measurable K := by
    have hc : Continuous (fun p : ℝ × (Fin (N + 1) → ℝ) =>
        mehlerKernel (ρ (Fin.last N)) (p.2 (Fin.last N)) p.1) := by
      unfold mehlerKernel
      fun_prop
    exact hc.measurable.ennreal_ofReal
  have h1 : (∫ z : Fin (N + 2) → ℝ, F z ∂ pathMeasure x ρ) =
      ∫ p : ℝ × (Fin (N + 1) → ℝ), F (e.symm p)
        ∂(Measure.map e (pathMeasure x ρ)) := by
    have hcongr : (∫ z : Fin (N + 2) → ℝ, F z ∂ pathMeasure x ρ) =
        ∫ z : Fin (N + 2) → ℝ, F (e.symm (e z)) ∂ pathMeasure x ρ := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun z => by simp
    rw [hcongr]
    rw [← integral_map (μ := pathMeasure x ρ) e.measurable.aemeasurable
      hf_meas.aestronglyMeasurable]
  rw [h1, pathMeasure_split_last ρ hρ x]
  have hKtop : ∀ᵐ p ∂(volume.prod ν), K p < ⊤ :=
    Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  rw [integral_withDensity_eq_integral_toReal_smul hKmeas hKtop]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun p => ?_
  simp only [smul_eq_mul]
  rw [ENNReal.toReal_ofReal (le_of_lt (mehlerKernel_pos (hρ (Fin.last N)) _ _))]
  rw [mul_comm]

/-! ## Product integrability and the transfer identity -/

/-- The Mehler kernel is integrable on the product of the endpoint coordinate (Lebesgue)
and the prefix path measure. -/
lemma integrable_mehlerKernel_prod {N : ℕ} {ρ : ℝ} (hρ : ρ ^ 2 < 1) (x : ℝ) :
    Integrable (fun p : ℝ × (Fin (N + 1) → ℝ) =>
        mehlerKernel ρ (p.2 (Fin.last N)) p.1)
      (volume.prod (pathMeasure x (fun _ : Fin N => ρ))) := by
  let μ := pathMeasure x (fun _ : Fin N => ρ)
  haveI : IsProbabilityMeasure μ :=
    ⟨by dsimp [μ]; rw [pathMeasure_univ N (fun _ : Fin N => ρ) (fun _ => hρ) x]⟩
  let K : ℝ × (Fin (N + 1) → ℝ) → ℝ := fun p =>
    mehlerKernel ρ (p.2 (Fin.last N)) p.1
  have hmeas : AEStronglyMeasurable K (volume.prod μ) := by
    have hc : Continuous K := by
      dsimp [K]
      unfold mehlerKernel
      fun_prop
    exact hc.aestronglyMeasurable
  refine (integrable_prod_iff' hmeas).2 ⟨?_, ?_⟩
  · refine Filter.Eventually.of_forall fun b => ?_
    dsimp [K]
    exact integrable_mehlerKernel hρ _
  · have hconst : (fun b : Fin (N + 1) → ℝ =>
        ∫ y : ℝ, ‖K (y, b)‖ ∂volume) = fun _ => 1 := by
      funext b
      have hnn : ∀ y : ℝ, ‖K (y, b)‖ = mehlerKernel ρ (b (Fin.last N)) y := by
        intro y
        dsimp [K]
        rw [abs_of_pos (mehlerKernel_pos hρ _ _)]
      simp_rw [hnn]
      exact mehlerKernel_integral hρ _
    rw [hconst]
    exact integrable_const 1

/-- The full Strang-weighted product integrand is integrable for bounded measurable `φ`. -/
lemma integrable_strangWeight_mehler_prod (ε : ℝ) (hε : 0 ≤ ε) (V : ℝ → ℝ)
    (hV : Measurable V) {m : ℝ} (hfloor : ∀ q, m ≤ V q) (ρ : ℝ) (hρ : ρ ^ 2 < 1)
    (x : ℝ) (N : ℕ) {φ : ℝ → ℝ} (hφ : Measurable φ) {C : ℝ} (hC : 0 ≤ C)
    (hφb : ∀ y, |φ y| ≤ C) :
    Integrable (fun p : ℝ × (Fin (N + 1) → ℝ) =>
        strangWeight ε V (N + 1) (pathToSeq ((MeasurableEquiv.piFinSuccAbove
          (fun _ : Fin (N + 2) => ℝ) (Fin.last (N + 1))).symm p)) *
          φ p.1 * mehlerKernel ρ (p.2 (Fin.last N)) p.1)
      (volume.prod (pathMeasure x (fun _ : Fin N => ρ))) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (N + 2) => ℝ) (Fin.last (N + 1))
  let μ := pathMeasure x (fun _ : Fin N => ρ)
  have hKint : Integrable (fun p : ℝ × (Fin (N + 1) → ℝ) =>
      mehlerKernel ρ (p.2 (Fin.last N)) p.1) (volume.prod μ) :=
    integrable_mehlerKernel_prod (N := N) hρ x
  have hmeas : AEStronglyMeasurable (fun p : ℝ × (Fin (N + 1) → ℝ) =>
      strangWeight ε V (N + 1) (pathToSeq (e.symm p)) *
        φ p.1 * mehlerKernel ρ (p.2 (Fin.last N)) p.1) (volume.prod μ) := by
    have h1 : Measurable (fun p : ℝ × (Fin (N + 1) → ℝ) =>
        strangWeight ε V (N + 1) (pathToSeq (e.symm p))) :=
      (measurable_strangWeight_pathToSeq (ε := ε) (N := N + 1) (V := V) hV).comp
        e.symm.measurable
    have h2 : Measurable (fun p : ℝ × (Fin (N + 1) → ℝ) => φ p.1) :=
      hφ.comp measurable_fst
    have h3 : Continuous (fun p : ℝ × (Fin (N + 1) → ℝ) =>
        mehlerKernel ρ (p.2 (Fin.last N)) p.1) := by
      unfold mehlerKernel
      fun_prop
    exact ((h1.mul h2).mul h3.measurable).aestronglyMeasurable
  refine Integrable.mono'
    (hKint.const_mul (Real.exp (-(ε * (N + 1) * m)) * C)) hmeas ?_
  refine Filter.Eventually.of_forall fun p => ?_
  have hwpos : 0 < strangWeight ε V (N + 1) (pathToSeq (e.symm p)) :=
    strangWeight_pos _ _ _ _
  have hwle : strangWeight ε V (N + 1) (pathToSeq (e.symm p)) ≤
      Real.exp (-(ε * ((N : ℝ) + 1) * m)) := by
    simpa [Nat.cast_add] using
      (strangWeight_le_of_floor (N := N + 1) hε V (by omega) hfloor
        (pathToSeq (e.symm p)))
  have hKpos : 0 ≤ mehlerKernel ρ (p.2 (Fin.last N)) p.1 :=
    le_of_lt (mehlerKernel_pos hρ _ _)
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hwpos, abs_of_nonneg hKpos]
  calc strangWeight ε V (N + 1) (pathToSeq (e.symm p)) * |φ p.1| *
        mehlerKernel ρ (p.2 (Fin.last N)) p.1
      ≤ Real.exp (-(ε * ((N : ℝ) + 1) * m)) * C *
          mehlerKernel ρ (p.2 (Fin.last N)) p.1 := by
        gcongr
        exact hφb p.1

/-- **Recursion of the Strang weight after splitting the last coordinate.** -/
lemma strangWeight_pathToSeq_piFinSuccAbove_symm (ε : ℝ) (V : ℝ → ℝ) {N : ℕ}
    (hN : 1 ≤ N) (p : ℝ × (Fin (N + 1) → ℝ)) :
    strangWeight ε V (N + 1) (pathToSeq ((MeasurableEquiv.piFinSuccAbove
        (fun _ : Fin (N + 2) => ℝ) (Fin.last (N + 1))).symm p)) =
      strangWeight ε V N (pathToSeq p.2) *
        (Real.exp (-(ε / 2 * V (p.2 (Fin.last N)))) *
          Real.exp (-(ε / 2 * V p.1))) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (N + 2) => ℝ) (Fin.last (N + 1))
  have hpref : strangWeight ε V N (pathToSeq (e.symm p)) =
      strangWeight ε V N (pathToSeq p.2) := by
    apply strangWeight_congr
    · rw [pathToSeq_piFinSuccAbove_symm_le p 0 (by omega)]
    · rw [pathToSeq_piFinSuccAbove_symm_le p N (le_refl N)]
    · intro j hj
      rw [pathToSeq_piFinSuccAbove_symm_le p j (by simp only [Finset.mem_Icc] at hj; omega)]
  have hmid : pathToSeq (e.symm p) N = p.2 (Fin.last N) := by
    rw [pathToSeq_piFinSuccAbove_symm_le p N (le_refl N)]
    unfold pathToSeq
    simp [Fin.last]
  have hlast : pathToSeq (e.symm p) (N + 1) = p.1 :=
    pathToSeq_piFinSuccAbove_symm_last p
  rw [strangWeight_succ ε V hN, hpref, hmid, hlast]

/-- **Finite-`N` endpoint transfer identity.**  For `N ≥ 1` uniform slices of size
`ε`, the Strang-weighted expectation of a bounded measurable endpoint observable `φ`
under the finite path measure equals the `N`-fold application of the one-step
Strang-weighted Mehler transfer operator. -/
theorem pathMeasure_integral_strangWeight_endpoint
    (ε : ℝ) (hε : 0 ≤ ε) (V : ℝ → ℝ) (hV : Measurable V)
    {m : ℝ} (hfloor : ∀ q, m ≤ V q) (ρ : ℝ) (hρ : ρ ^ 2 < 1) (x : ℝ) :
    ∀ (N : ℕ), 1 ≤ N → ∀ (φ : ℝ → ℝ) (hφ : Measurable φ)
      {C : ℝ}, 0 ≤ C → (∀ y, |φ y| ≤ C) →
    (∫ z : Fin (N + 1) → ℝ,
      strangWeight ε V N (pathToSeq z) * φ (z (Fin.last N))
        ∂ pathMeasure x (fun _ : Fin N => ρ)) =
      ((strangTransferStep ε V ρ)^[N] φ) x := by
  intro N
  induction N with
  | zero => intro hN; omega
  | succ N ih =>
    intro _hN φ hφ C hC hφb
    by_cases hN0 : N = 0
    · subst hN0
      rw [Function.iterate_one]
      let F : (Fin 2 → ℝ) → ℝ := fun z =>
        strangWeight ε V 1 (pathToSeq z) * φ (z (Fin.last 1))
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 2 => ℝ) (Fin.last 1)
      let c : Fin 1 → ℝ := fun _ => x
      have hFmeas : Measurable F := by
        have h1 : Measurable (fun z : Fin 2 → ℝ =>
            strangWeight ε V 1 (pathToSeq z)) :=
          measurable_strangWeight_pathToSeq (ε := ε) (N := 1) (V := V) hV
        have h2 : Measurable (fun z : Fin 2 → ℝ => φ (z (Fin.last 1))) :=
          hφ.comp (measurable_pi_apply _)
        exact h1.mul h2
      have hsplit := pathMeasure_integral_last_split (N := 0)
        (ρ := fun _ : Fin 1 => ρ) (fun _ => hρ) x F hFmeas
      change (∫ z : Fin 2 → ℝ, F z ∂ pathMeasure x (fun _ : Fin 1 => ρ)) =
        strangTransferStep ε V ρ φ x
      rw [hsplit]
      have hprefix_fun : (fun j : Fin 0 => (fun _ : Fin 1 => ρ) j.castSucc) =
          (fun _ : Fin 0 => ρ) := by
        funext j
        exact Fin.elim0 j
      rw [hprefix_fun]
      have hF_eval : ∀ p : ℝ × (Fin 1 → ℝ),
          F (e.symm p) =
            strangWeight ε V 1 (pathToSeq (e.symm p)) * φ p.1 := by
        intro p
        dsimp [F]
        have hcoord : (e.symm p) (1 : Fin 2) = p.1 := by
          simpa [e, Fin.last] using piFinSuccAbove_symm_apply_last (N := 0) (p := p)
        rw [hcoord]
      have hGint : Integrable (fun p : ℝ × (Fin 1 → ℝ) =>
          F (e.symm p) * mehlerKernel ρ (p.2 (Fin.last 0)) p.1)
          (volume.prod (pathMeasure x (fun _ : Fin 0 => ρ))) := by
        rw [show (fun p : ℝ × (Fin 1 → ℝ) =>
              F (e.symm p) * mehlerKernel ρ (p.2 (Fin.last 0)) p.1) =
            fun p => strangWeight ε V 1 (pathToSeq (e.symm p)) * φ p.1 *
              mehlerKernel ρ (p.2 (Fin.last 0)) p.1 from by
          funext p
          rw [hF_eval p]]
        dsimp [e]
        exact integrable_strangWeight_mehler_prod (ε := ε) hε (V := V) hV
          (m := m) hfloor ρ hρ x 0 hφ hC hφb
      haveI : IsProbabilityMeasure (pathMeasure x (fun _ : Fin 0 => ρ)) :=
        ⟨by rw [pathMeasure_univ 0 (fun _ : Fin 0 => ρ) (fun _ => hρ) x]⟩
      rw [integral_prod_symm _ hGint]
      have hprefix_dirac : pathMeasure x (fun _ : Fin 0 => ρ) =
          Measure.dirac c := by
        dsimp [c]
        rw [show (fun _ : Fin 0 => ρ) = (fun i : Fin 0 => i.elim0) by
          funext j; exact Fin.elim0 j]
        exact pathMeasure_zero_eq_dirac x
      rw [hprefix_dirac]
      simp only [integral_dirac]
      have hclast : c (Fin.last 0) = x := by
        dsimp [c]
      rw [hclast]
      rw [strangTransferStep_apply, ← integral_const_mul (Real.exp (-(ε / 2 * V x)))]
      apply integral_congr_ae
      refine Filter.Eventually.of_forall fun y => ?_
      have hz0 : pathToSeq (e.symm (y, c)) 0 = x := by
        rw [pathToSeq_piFinSuccAbove_symm_le (N := 0) (p := (y, c)) 0 (le_refl 0)]
        simp [pathToSeq, c]
      have hz1 : pathToSeq (e.symm (y, c)) 1 = y :=
        pathToSeq_piFinSuccAbove_symm_last (N := 0) (p := (y, c))
      have hlast : (e.symm (y, c)) (1 : Fin 2) = y := by
        simpa [pathToSeq] using hz1
      dsimp [F]
      rw [strangWeight_one, hz0, hz1, hlast]
      rw [show -(ε / 2 * (V x + V y)) = -(ε / 2 * V x) + -(ε / 2 * V y) by ring]
      rw [Real.exp_add]
      ring
    · have hNge : 1 ≤ N := Nat.pos_of_ne_zero hN0
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (N + 2) => ℝ)
        (Fin.last (N + 1))
      let μ := pathMeasure x (fun _ : Fin N => ρ)
      let F : (Fin (N + 2) → ℝ) → ℝ := fun z =>
        strangWeight ε V (N + 1) (pathToSeq z) * φ (z (Fin.last (N + 1)))
      have hFmeas : Measurable F := by
        have h1 : Measurable (fun z : Fin (N + 2) → ℝ =>
            strangWeight ε V (N + 1) (pathToSeq z)) :=
          measurable_strangWeight_pathToSeq (ε := ε) (N := N + 1) (V := V) hV
        have h2 : Measurable (fun z : Fin (N + 2) → ℝ =>
            φ (z (Fin.last (N + 1)))) :=
          hφ.comp (measurable_pi_apply _)
        exact h1.mul h2
      have hsplit := pathMeasure_integral_last_split (N := N)
        (ρ := fun _ : Fin (N + 1) => ρ) (fun _ => hρ) x F hFmeas
      change (∫ z : Fin (N + 2) → ℝ, F z
          ∂ pathMeasure x (fun _ : Fin (N + 1) => ρ)) =
        ((strangTransferStep ε V ρ)^[N + 1]) φ x
      rw [hsplit]
      have hF_eval : ∀ p : ℝ × (Fin (N + 1) → ℝ),
          F (e.symm p) =
            strangWeight ε V (N + 1) (pathToSeq (e.symm p)) * φ p.1 := by
        intro p
        dsimp [F]
        rw [piFinSuccAbove_symm_apply_last (N := N)]
      have hGint : Integrable (fun p : ℝ × (Fin (N + 1) → ℝ) =>
          F (e.symm p) * mehlerKernel ρ (p.2 (Fin.last N)) p.1) (volume.prod μ) := by
        rw [show (fun p : ℝ × (Fin (N + 1) → ℝ) =>
              F (e.symm p) * mehlerKernel ρ (p.2 (Fin.last N)) p.1) =
            fun p => strangWeight ε V (N + 1) (pathToSeq (e.symm p)) * φ p.1 *
              mehlerKernel ρ (p.2 (Fin.last N)) p.1 from by
          funext p
          rw [hF_eval p]]
        dsimp [e, μ]
        exact integrable_strangWeight_mehler_prod (ε := ε) hε (V := V) hV
          (m := m) hfloor ρ hρ x N hφ hC hφb
      haveI : IsProbabilityMeasure μ :=
        ⟨by dsimp [μ]; rw [pathMeasure_univ N (fun _ : Fin N => ρ) (fun _ => hρ) x]⟩
      rw [integral_prod_symm _ hGint]
      have hinner : ∀ b : Fin (N + 1) → ℝ,
          (∫ y : ℝ, F (e.symm (y, b)) *
              mehlerKernel ρ (b (Fin.last N)) y ∂volume) =
            strangWeight ε V N (pathToSeq b) *
              strangTransferStep ε V ρ φ (b (Fin.last N)) := by
        intro b
        have hsplitw : ∀ y : ℝ,
            strangWeight ε V (N + 1) (pathToSeq (e.symm (y, b))) =
              strangWeight ε V N (pathToSeq b) *
                (Real.exp (-(ε / 2 * V (b (Fin.last N)))) *
                  Real.exp (-(ε / 2 * V y))) := by
          intro y
          exact strangWeight_pathToSeq_piFinSuccAbove_symm ε V hNge (y, b)
        have hlastcoord : ∀ y : ℝ, (e.symm (y, b)) (Fin.last (N + 1)) = y := by
          intro y
          exact piFinSuccAbove_symm_apply_last (N := N) (y, b)
        rw [show (fun y : ℝ => F (e.symm (y, b)) *
              mehlerKernel ρ (b (Fin.last N)) y) =
            fun y : ℝ => (strangWeight ε V N (pathToSeq b) *
              (Real.exp (-(ε / 2 * V (b (Fin.last N)))) *
                Real.exp (-(ε / 2 * V y)))) * φ y *
                mehlerKernel ρ (b (Fin.last N)) y from by
          funext y
          dsimp [F]
          rw [hsplitw y, hlastcoord y]]
        rw [show (fun y : ℝ => (strangWeight ε V N (pathToSeq b) *
              (Real.exp (-(ε / 2 * V (b (Fin.last N)))) *
                Real.exp (-(ε / 2 * V y)))) * φ y *
                mehlerKernel ρ (b (Fin.last N)) y) =
            fun y : ℝ => strangWeight ε V N (pathToSeq b) *
              (Real.exp (-(ε / 2 * V (b (Fin.last N)))) *
                (Real.exp (-(ε / 2 * V y)) *
                  mehlerKernel ρ (b (Fin.last N)) y * φ y)) from by
          funext y
          ring]
        rw [integral_const_mul, integral_const_mul]
        rw [strangTransferStep_apply]
      simp_rw [hinner]
      have hstep_meas : Measurable (strangTransferStep ε V ρ φ) :=
        measurable_strangTransferStep ε V hV ρ hρ hφ
      obtain ⟨C', hC'nonneg, hC'bound⟩ :=
        strangTransferStep_bounded ε hε V hV ρ hρ hfloor hφ hC hφb
      have hIH := ih hNge (strangTransferStep ε V ρ φ) hstep_meas hC'nonneg hC'bound
      rw [hIH]
      rw [Function.iterate_succ_apply]

/-- The last grid coordinate is the path value at time `T`. -/
lemma gridTuple_last (x T : ℝ) (hT : 0 < T) (N : ℕ) (hN : 0 < N)
    (ω : PositiveTime → ℝ) :
    gridTuple x T hT N hN ω (Fin.last N) = ω ⟨T, hT⟩ := by
  cases N with
  | zero => omega
  | succ n =>
    have hk : (Fin.last n).succ = (Fin.last (n + 1) : Fin (n + 2)) := by
      ext
      simp [Fin.last]
    rw [← hk, gridTuple_succ]
    congr 1
    apply Subtype.ext
    simp only [gridTime, Fin.last, Fin.val_mk]
    have hn : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp [hn]

/-- **Finite-`N` endpoint transfer identity for the weighted positive-time measure.**
For `N ≥ 1` uniform slices of horizon `T`, the endpoint expectation of a bounded measurable
observable under `weightedPositivePathMeasure` is the `N`-fold one-step Strang-weighted
Mehler transfer applied to the observable. -/
theorem weightedPositivePathMeasure_integral_strangWeight_endpoint
    (x T : ℝ) (hT : 0 < T) (V : ℝ → ℝ) (hV : Measurable V)
    {m : ℝ} (hfloor : ∀ q, m ≤ V q) (N : ℕ) (hN : 0 < N)
    (φ : ℝ → ℝ) (hφ : Measurable φ) {C : ℝ} (hC : 0 ≤ C)
    (hφb : ∀ y, |φ y| ≤ C) :
    (∫ ω : PositiveTime → ℝ, φ (ω ⟨T, hT⟩)
        ∂ weightedPositivePathMeasure x T hT V N hN) =
      ((strangTransferStep (T / (N : ℝ)) V
        (Real.exp (-(T / (N : ℝ)))))^[N] φ) x := by
  let F : (Fin (N + 1) → ℝ) → ℝ := fun z => φ (z (Fin.last N))
  have hFmeas : Measurable F :=
    hφ.comp (measurable_pi_apply (Fin.last N))
  have hF_eq : (fun ω : PositiveTime → ℝ => φ (ω ⟨T, hT⟩)) =
      fun ω => F (gridTuple x T hT N hN ω) := by
    funext ω
    dsimp [F]
    rw [gridTuple_last x T hT N hN ω]
  have hε : 0 ≤ T / (N : ℝ) :=
    le_of_lt (div_pos hT (Nat.cast_pos.mpr hN))
  let ρ : ℝ := Real.exp (-(T / (N : ℝ)))
  have hρpos : 0 < ρ := Real.exp_pos _
  have hρlt : ρ < 1 := by
    dsimp [ρ]
    rw [← Real.exp_zero]
    apply Real.exp_lt_exp.mpr
    have hTNpos : 0 < T / (N : ℝ) := div_pos hT (Nat.cast_pos.mpr hN)
    linarith
  have hρ2 : ρ ^ 2 < 1 := by
    nlinarith [hρpos, hρlt]
  rw [hF_eq, weightedPositivePathMeasure_integral_gridTuple_pathMeasure
    x T hT V hV N hN F hFmeas]
  calc (∫ z : Fin (N + 1) → ℝ, gridWeight T V N z * F z
        ∂ pathMeasure x (fun _ : Fin N => Real.exp (-(T / (N : ℝ)))))
      = ∫ z : Fin (N + 1) → ℝ,
          strangWeight (T / (N : ℝ)) V N (pathToSeq z) * φ (z (Fin.last N))
            ∂ pathMeasure x (fun _ : Fin N => Real.exp (-(T / (N : ℝ)))) := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun z => by dsimp [gridWeight, F]
    _ = ((strangTransferStep (T / (N : ℝ)) V
          (Real.exp (-(T / (N : ℝ)))))^[N] φ) x := by
        exact pathMeasure_integral_strangWeight_endpoint
          (ε := T / (N : ℝ)) (hε := hε) (V := V) (hV := hV)
          (m := m) (hfloor := hfloor) (ρ := Real.exp (-(T / (N : ℝ))))
          (hρ := by simpa [ρ] using hρ2) (x := x) N (by omega) φ hφ hC hφb


end BookProof.StrangTransfer
