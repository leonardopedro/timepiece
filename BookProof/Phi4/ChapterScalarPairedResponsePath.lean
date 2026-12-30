import BookProof.Phi4.ChapterScalarPairedResponseWide
import BookProof.Phi4.ChapterScalarChargeAlgebra

/-!
# Continuous residual paths for the paired-response cells (`X3c`)

The embedded matrix paths of `ChapterScalarPairedResponseWindow.lean` are
placed in the operator domain of the corresponding inner self-adjoint
operator:

* `base` uses `innerSelfAdjoint unitParams`,
* `coupled` uses `innerSelfAdjoint pairedCoupledParams`,
* `spread` uses `pairedWideSelfAdjoint unitParams (3 / 2)`.

For each cell this module defines the residual path
`w' + i H w` of the embedded path `w(s) = V exp(s G) c`, and proves the four
residual-path facts (domain membership, derivative, residual equation, and
continuity) that feed the signed Duhamel return-amplitude estimate.

Everything is `sorry`-free and `axiom`-free.
-/

namespace BookProof.Phi4.PairedResponsePath

open BookProof.Phi4
open BookProof.Phi4.LiveMatrix
open BookProof.Phi4.PairedResponse
open BookProof.Phi4.PairedResponseWindow
open BookProof.Phi4.PairedResponseWide
open BookProof.ChapterStoneResolvent BookProof.EsaClosure BookProof.StoneBridge
open BookProof.HermiteProductCore BookProof.HermiteProductBasis
open scoped InnerProductSpace Topology
open intervalIntegral

noncomputable section

/-- The `coupled` cell parameters (`λ = 11 / 10`, `v = 1`). -/
def pairedCoupledParams : Parameters where
  coupling := 11 / 10
  coupling_pos := by norm_num
  vev := 1
  vev_pos := by norm_num

/-! ## Generic embedded matrix path and residual -/

/-- The embedded finite-matrix path `s ↦ V exp(s G) c` in `L²(ℝ⁴)`. -/
noncomputable def pairedWindowPath {m : ℕ} (V : Fin m → Fin 450 → QI)
    (G : Mat m m) (c : Fin m → QI) (s : ℝ) : L2d 4 :=
  pairedWindowBasisCLM V (matrixExpVec G c s)

/-- Derivative of the embedded finite-matrix path. -/
noncomputable def pairedWindowPathDeriv {m : ℕ} (V : Fin m → Fin 450 → QI)
    (G : Mat m m) (c : Fin m → QI) (s : ℝ) : L2d 4 :=
  pairedWindowBasisCLM V (toCLin G (matrixExpVec G c s))

lemma pairedWindowPath_hasDerivAt {m : ℕ} (V : Fin m → Fin 450 → QI)
    (G : Mat m m) (c : Fin m → QI) (s : ℝ) :
    HasDerivAt (fun r => pairedWindowPath V G c r)
      (pairedWindowPathDeriv V G c s) s := by
  have h := ((pairedWindowBasisCLM V).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s
    (matrixExpVec_hasDerivAt G c s)
  simpa [pairedWindowPath, pairedWindowPathDeriv, Function.comp] using h

/-- A window basis vector lies in the domain of an extension of `M.innerHam`. -/
lemma pairedWindowBasis_mem_operatorDomain (M : Model 4 1 4)
    (T : UnboundedSelfAdjoint (L2d 4))
    (hext : IsSelfAdjointExtension M.innerHam T.op)
    {m : ℕ} (V : Fin m → Fin 450 → QI) (v : Fin m → ℂ) :
    pairedWindowBasisCLM V v ∈ T.domain := by
  change pairedWindowSpan (pairedWindowCoordsLM V v) ∈ T.domain
  let x : polyGaussCore (d := 4) := pairedWindowCore (pairedWindowCoordsLM V v)
  have hx : (x : L2d 4) = pairedWindowSpan (pairedWindowCoordsLM V v) := rfl
  obtain ⟨h, _⟩ := hext.1 x
  rwa [hx] at h

/-- The finite-dimensional operator action `v ↦ T.op (V v)` as a bounded map. -/
noncomputable def pairedWindowOpCLM (T : UnboundedSelfAdjoint (L2d 4)) {m : ℕ}
    (V : Fin m → Fin 450 → QI)
    (hdom : ∀ v : Fin m → ℂ, pairedWindowBasisCLM V v ∈ T.domain) :
    (Fin m → ℂ) →L[ℂ] L2d 4 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => T.op ⟨pairedWindowBasisCLM V v, hdom v⟩
      map_add' := by
        intro v w
        have hsub :
            (⟨pairedWindowBasisCLM V (v + w), hdom (v + w)⟩ : T.domain) =
              ⟨pairedWindowBasisCLM V v, hdom v⟩ +
                ⟨pairedWindowBasisCLM V w, hdom w⟩ := by
          apply Subtype.ext
          exact map_add (pairedWindowBasisCLM V) v w
        calc T.op ⟨pairedWindowBasisCLM V (v + w), hdom (v + w)⟩
            = T.op (⟨pairedWindowBasisCLM V v, hdom v⟩ +
                ⟨pairedWindowBasisCLM V w, hdom w⟩) := by rw [hsub]
          _ = T.op ⟨pairedWindowBasisCLM V v, hdom v⟩ +
                T.op ⟨pairedWindowBasisCLM V w, hdom w⟩ := by
              exact map_add T.op _ _
      map_smul' := by
        intro a v
        have hsub :
            (⟨pairedWindowBasisCLM V (a • v), hdom (a • v)⟩ : T.domain) =
              a • ⟨pairedWindowBasisCLM V v, hdom v⟩ := by
          apply Subtype.ext
          exact map_smul (pairedWindowBasisCLM V) a v
        calc T.op ⟨pairedWindowBasisCLM V (a • v), hdom (a • v)⟩
            = T.op (a • ⟨pairedWindowBasisCLM V v, hdom v⟩) := by rw [hsub]
          _ = a • T.op ⟨pairedWindowBasisCLM V v, hdom v⟩ := by
              exact map_smul T.op a _ }

/-- Residual `w'(s) + i T w(s)` of the embedded matrix path. -/
noncomputable def pairedWindowResidual (T : UnboundedSelfAdjoint (L2d 4)) {m : ℕ}
    (V : Fin m → Fin 450 → QI)
    (hdom : ∀ v : Fin m → ℂ, pairedWindowBasisCLM V v ∈ T.domain)
    (G : Mat m m) (c : Fin m → QI) (s : ℝ) : L2d 4 :=
  pairedWindowPathDeriv V G c s +
    Complex.I • pairedWindowOpCLM T V hdom (matrixExpVec G c s)

lemma pairedWindowResidual_continuous (T : UnboundedSelfAdjoint (L2d 4)) {m : ℕ}
    (V : Fin m → Fin 450 → QI)
    (hdom : ∀ v : Fin m → ℂ, pairedWindowBasisCLM V v ∈ T.domain)
    (G : Mat m m) (c : Fin m → QI) :
    Continuous (pairedWindowResidual T V hdom G c) := by
  have hv : Continuous (fun s : ℝ => matrixExpVec G c s) :=
    continuous_iff_continuousAt.mpr fun s =>
      (matrixExpVec_hasDerivAt G c s).continuousAt
  have h1 : Continuous (fun s : ℝ => pairedWindowPathDeriv V G c s) :=
    (pairedWindowBasisCLM V).continuous.comp ((toCLin G).continuous.comp hv)
  have h2 : Continuous (fun s : ℝ =>
      pairedWindowOpCLM T V hdom (matrixExpVec G c s)) :=
    (pairedWindowOpCLM T V hdom).continuous.comp hv
  exact h1.add (continuous_const.smul h2)

/-! ## `base` cell (`λ = 1`, `width_k = 1`) -/

lemma pairedBaseBasis_mem_operatorDomain (v : Fin 5 → ℂ) :
    pairedWindowBasisCLM pairedBaseBasis v ∈ (innerSelfAdjoint unitParams).domain :=
  pairedWindowBasis_mem_operatorDomain (momContModel unitParams)
    (innerSelfAdjoint unitParams) (innerStoneFlow_isSelfAdjointExtension unitParams)
    pairedBaseBasis v

lemma pairedBasePath_mem_domain (s : ℝ) :
    pairedBasePath s ∈ (innerSelfAdjoint unitParams).domain :=
  pairedBaseBasis_mem_operatorDomain (matrixExpVec pairedBaseG pairedBasec s)

lemma pairedBasePath_hasDerivAt (s : ℝ) :
    HasDerivAt pairedBasePath
      (pairedWindowPathDeriv pairedBaseBasis pairedBaseG pairedBasec s) s := by
  simpa [pairedWindowPath, pairedBasePath] using
    pairedWindowPath_hasDerivAt pairedBaseBasis pairedBaseG pairedBasec s

/-- Continuous residual of the embedded `base` path against `innerSelfAdjoint`. -/
noncomputable def pairedBaseContinuousResidual (s : ℝ) : L2d 4 :=
  pairedWindowResidual (innerSelfAdjoint unitParams) pairedBaseBasis
    pairedBaseBasis_mem_operatorDomain pairedBaseG pairedBasec s

lemma pairedBaseContinuousResidual_eq (s : ℝ) :
    pairedBaseContinuousResidual s =
      pairedWindowPathDeriv pairedBaseBasis pairedBaseG pairedBasec s +
        Complex.I • (innerSelfAdjoint unitParams).op
          ⟨pairedBasePath s, pairedBasePath_mem_domain s⟩ := rfl

lemma pairedBaseContinuousResidual_continuous :
    Continuous pairedBaseContinuousResidual :=
  pairedWindowResidual_continuous (innerSelfAdjoint unitParams) pairedBaseBasis
    pairedBaseBasis_mem_operatorDomain pairedBaseG pairedBasec

theorem pairedBase_residual_path_data (t : ℝ) :
    (∀ s ∈ Set.uIcc 0 t,
        pairedBasePath s ∈ (innerSelfAdjoint unitParams).domain) ∧
      (∀ s ∈ Set.uIcc 0 t,
        HasDerivAt pairedBasePath
          (pairedWindowPathDeriv pairedBaseBasis pairedBaseG pairedBasec s) s) ∧
      (∀ s (_hs : s ∈ Set.uIcc 0 t),
        pairedBaseContinuousResidual s =
          pairedWindowPathDeriv pairedBaseBasis pairedBaseG pairedBasec s +
            Complex.I • (innerSelfAdjoint unitParams).op
              ⟨pairedBasePath s, pairedBasePath_mem_domain s⟩) ∧
      ContinuousOn pairedBaseContinuousResidual (Set.uIcc 0 t) :=
  ⟨fun _ _ => pairedBasePath_mem_domain _,
    fun s _ => pairedBasePath_hasDerivAt s,
    fun s _ => pairedBaseContinuousResidual_eq s,
    pairedBaseContinuousResidual_continuous.continuousOn⟩

/-! ## `coupled` cell (`λ = 11 / 10`, `width_k = 1`) -/

lemma pairedCoupledBasis_mem_operatorDomain (v : Fin 5 → ℂ) :
    pairedWindowBasisCLM pairedCoupledBasis v ∈
      (innerSelfAdjoint pairedCoupledParams).domain :=
  pairedWindowBasis_mem_operatorDomain (momContModel pairedCoupledParams)
    (innerSelfAdjoint pairedCoupledParams)
    (innerStoneFlow_isSelfAdjointExtension pairedCoupledParams)
    pairedCoupledBasis v

lemma pairedCoupledPath_mem_domain (s : ℝ) :
    pairedCoupledPath s ∈ (innerSelfAdjoint pairedCoupledParams).domain :=
  pairedCoupledBasis_mem_operatorDomain (matrixExpVec pairedCoupledG pairedCoupledc s)

lemma pairedCoupledPath_hasDerivAt (s : ℝ) :
    HasDerivAt pairedCoupledPath
      (pairedWindowPathDeriv pairedCoupledBasis pairedCoupledG pairedCoupledc s) s := by
  simpa [pairedWindowPath, pairedCoupledPath] using
    pairedWindowPath_hasDerivAt pairedCoupledBasis pairedCoupledG pairedCoupledc s

/-- Continuous residual of the embedded `coupled` path against `innerSelfAdjoint`. -/
noncomputable def pairedCoupledContinuousResidual (s : ℝ) : L2d 4 :=
  pairedWindowResidual (innerSelfAdjoint pairedCoupledParams) pairedCoupledBasis
    pairedCoupledBasis_mem_operatorDomain pairedCoupledG pairedCoupledc s

lemma pairedCoupledContinuousResidual_eq (s : ℝ) :
    pairedCoupledContinuousResidual s =
      pairedWindowPathDeriv pairedCoupledBasis pairedCoupledG pairedCoupledc s +
        Complex.I • (innerSelfAdjoint pairedCoupledParams).op
          ⟨pairedCoupledPath s, pairedCoupledPath_mem_domain s⟩ := rfl

lemma pairedCoupledContinuousResidual_continuous :
    Continuous pairedCoupledContinuousResidual :=
  pairedWindowResidual_continuous (innerSelfAdjoint pairedCoupledParams)
    pairedCoupledBasis pairedCoupledBasis_mem_operatorDomain
    pairedCoupledG pairedCoupledc

theorem pairedCoupled_residual_path_data (t : ℝ) :
    (∀ s ∈ Set.uIcc 0 t,
        pairedCoupledPath s ∈ (innerSelfAdjoint pairedCoupledParams).domain) ∧
      (∀ s ∈ Set.uIcc 0 t,
        HasDerivAt pairedCoupledPath
          (pairedWindowPathDeriv pairedCoupledBasis pairedCoupledG pairedCoupledc s) s) ∧
      (∀ s (_hs : s ∈ Set.uIcc 0 t),
        pairedCoupledContinuousResidual s =
          pairedWindowPathDeriv pairedCoupledBasis pairedCoupledG pairedCoupledc s +
            Complex.I • (innerSelfAdjoint pairedCoupledParams).op
              ⟨pairedCoupledPath s, pairedCoupledPath_mem_domain s⟩) ∧
      ContinuousOn pairedCoupledContinuousResidual (Set.uIcc 0 t) :=
  ⟨fun _ _ => pairedCoupledPath_mem_domain _,
    fun s _ => pairedCoupledPath_hasDerivAt s,
    fun s _ => pairedCoupledContinuousResidual_eq s,
    pairedCoupledContinuousResidual_continuous.continuousOn⟩

/-! ## `spread` cell (`λ = 1`, `width_k = 3 / 2`) -/

lemma pairedSpreadBasis_mem_operatorDomain (v : Fin 5 → ℂ) :
    pairedWindowBasisCLM pairedSpreadBasis v ∈
      (pairedWideSelfAdjoint unitParams (3 / 2)).domain :=
  pairedWindowBasis_mem_operatorDomain (M := pairedWideModel unitParams (3 / 2))
    (T := pairedWideSelfAdjoint unitParams (3 / 2))
    (pairedWideStoneFlow_isSelfAdjointExtension unitParams (3 / 2))
    pairedSpreadBasis v

lemma pairedSpreadPath_mem_domain (s : ℝ) :
    pairedSpreadPath s ∈ (pairedWideSelfAdjoint unitParams (3 / 2)).domain :=
  pairedSpreadBasis_mem_operatorDomain (matrixExpVec pairedSpreadG pairedSpreadc s)

lemma pairedSpreadPath_hasDerivAt (s : ℝ) :
    HasDerivAt pairedSpreadPath
      (pairedWindowPathDeriv pairedSpreadBasis pairedSpreadG pairedSpreadc s) s := by
  simpa [pairedWindowPath, pairedSpreadPath] using
    pairedWindowPath_hasDerivAt pairedSpreadBasis pairedSpreadG pairedSpreadc s

/-- Continuous residual of the embedded `spread` path against the wide operator. -/
noncomputable def pairedSpreadContinuousResidual (s : ℝ) : L2d 4 :=
  pairedWindowResidual (pairedWideSelfAdjoint unitParams (3 / 2)) pairedSpreadBasis
    pairedSpreadBasis_mem_operatorDomain pairedSpreadG pairedSpreadc s

lemma pairedSpreadContinuousResidual_eq (s : ℝ) :
    pairedSpreadContinuousResidual s =
      pairedWindowPathDeriv pairedSpreadBasis pairedSpreadG pairedSpreadc s +
        Complex.I • (pairedWideSelfAdjoint unitParams (3 / 2)).op
          ⟨pairedSpreadPath s, pairedSpreadPath_mem_domain s⟩ := rfl

lemma pairedSpreadContinuousResidual_continuous :
    Continuous pairedSpreadContinuousResidual :=
  pairedWindowResidual_continuous (pairedWideSelfAdjoint unitParams (3 / 2))
    pairedSpreadBasis pairedSpreadBasis_mem_operatorDomain
    pairedSpreadG pairedSpreadc

theorem pairedSpread_residual_path_data (t : ℝ) :
    (∀ s ∈ Set.uIcc 0 t,
        pairedSpreadPath s ∈ (pairedWideSelfAdjoint unitParams (3 / 2)).domain) ∧
      (∀ s ∈ Set.uIcc 0 t,
        HasDerivAt pairedSpreadPath
          (pairedWindowPathDeriv pairedSpreadBasis pairedSpreadG pairedSpreadc s) s) ∧
      (∀ s (_hs : s ∈ Set.uIcc 0 t),
        pairedSpreadContinuousResidual s =
          pairedWindowPathDeriv pairedSpreadBasis pairedSpreadG pairedSpreadc s +
            Complex.I • (pairedWideSelfAdjoint unitParams (3 / 2)).op
              ⟨pairedSpreadPath s, pairedSpreadPath_mem_domain s⟩) ∧
      ContinuousOn pairedSpreadContinuousResidual (Set.uIcc 0 t) :=
  ⟨fun _ _ => pairedSpreadPath_mem_domain _,
    fun s _ => pairedSpreadPath_hasDerivAt s,
    fun s _ => pairedSpreadContinuousResidual_eq s,
    pairedSpreadContinuousResidual_continuous.continuousOn⟩

/-! ## Generic time reversal and Duhamel bound for any extension -/

theorem stoneU_time_reversal_of_extension {d k r : ℕ} (M : Model d k r)
    (T : UnboundedSelfAdjoint (L2d d))
    (hext : IsSelfAdjointExtension M.innerHam T.op) (τ : ℝ) :
    T.stoneU τ = conjTimeFlowCLM T τ := by
  symm
  refine eq_stoneU_of_dense_core (polyGaussCore_dense (d := d)) ?_ ?_ τ
  · ext x
    simp [conjTimeFlowCLM_apply]
  · intro x t
    exact conjTimeFlow_hasDerivAt_core M T hext x t

theorem stoneU_time_reversal_seed_of_extension {d k r : ℕ} (M : Model d k r)
    (T : UnboundedSelfAdjoint (L2d d))
    (hext : IsSelfAdjointExtension M.innerHam T.op)
    {ψ : L2d d} (hψ : conjL2 d ψ = ψ) (τ : ℝ) :
    T.stoneU (-τ) ψ = conjL2 d (T.stoneU τ ψ) := by
  rw [stoneU_time_reversal_of_extension M T hext (-τ)]
  simp only [conjTimeFlowCLM_apply, neg_neg]
  rw [hψ]

/-- Signed return-amplitude Duhamel bound for a real seed and any self-adjoint
extension `T` of a real-coefficient model. -/
theorem duhamel_signed_amplitude_bound_extension {d k r : ℕ} (M : Model d k r)
    (T : UnboundedSelfAdjoint (L2d d))
    (hext : IsSelfAdjointExtension M.innerHam T.op)
    {ψ : L2d d} (hψ : conjL2 d ψ = ψ)
    {t : ℝ} (ht : 0 ≤ t) {w w' r : ℝ → L2d d}
    (hw_dom : ∀ s ∈ Set.uIcc 0 t, w s ∈ T.domain)
    (hw_deriv : ∀ s ∈ Set.uIcc 0 t, HasDerivAt w (w' s) s)
    (hr_eq : ∀ s (hs : s ∈ Set.uIcc 0 t),
      r s = w' s + Complex.I • T.op ⟨w s, hw_dom s hs⟩)
    (hr_cont : ContinuousOn r (Set.uIcc 0 t)) :
    ‖⟪ψ, T.stoneU t ψ⟫_ℂ - ⟪ψ, w t⟫_ℂ‖ ≤
      ‖ψ - w 0‖ * ‖ψ‖ +
        ‖∫ s in (0 : ℝ)..t, ⟪conjL2 d (w (t - s)), r s⟫_ℂ‖ +
        ∫ s in (0 : ℝ)..t,
          (‖ψ - w 0‖ + ∫ u in (0 : ℝ)..(t - s), ‖r u‖) * ‖r s‖ := by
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
  let f1 : ℝ → ℂ := fun s => ⟪conjL2 d (w (t - s)), r s⟫_ℂ
  let f2 : ℝ → ℂ := fun s => ⟪conjL2 d (T.stoneU (t - s) ψ - w (t - s)), r s⟫_ℂ
  have hmap_ts : Set.MapsTo (fun s : ℝ => t - s) (Set.uIcc 0 t) (Set.uIcc 0 t) := by
    intro s hs
    rw [Set.uIcc_of_le ht] at hs ⊢
    exact ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hw_rev_cont : ContinuousOn (fun s => w (t - s)) (Set.uIcc 0 t) :=
    hw_cont.comp (continuous_const.sub continuous_id).continuousOn hmap_ts
  have hc1 : ContinuousOn f1 (Set.uIcc 0 t) :=
    ((conjL2CLM d).continuous.comp_continuousOn hw_rev_cont).inner hr_cont
  have hU_rev_cont : ContinuousOn (fun s => T.stoneU (t - s) ψ) (Set.uIcc 0 t) :=
    (((isStoneFlow_stoneU T).continuous ψ).comp
      (continuous_const.sub continuous_id)).continuousOn
  have hc2 : ContinuousOn f2 (Set.uIcc 0 t) :=
    ((conjL2CLM d).continuous.comp_continuousOn (hU_rev_cont.sub hw_rev_cont)).inner hr_cont
  have hfun_eq : (fun s => ⟪T.stoneU (s - t) ψ, r s⟫_ℂ) = fun s => f1 s + f2 s := by
    funext s
    have hrev : s - t = -(t - s) := by ring
    rw [hrev, stoneU_time_reversal_seed_of_extension M T hext hψ (t - s)]
    have hdecomp : T.stoneU (t - s) ψ = w (t - s) +
        (T.stoneU (t - s) ψ - w (t - s)) := by abel
    conv_lhs => rw [hdecomp, conjL2_add, inner_add_left]
  have hint_split : (∫ s in (0 : ℝ)..t, ⟪T.stoneU (s - t) ψ, r s⟫_ℂ) =
      (∫ s in (0 : ℝ)..t, f1 s) + ∫ s in (0 : ℝ)..t, f2 s := by
    rw [hfun_eq, intervalIntegral.integral_add hc1.intervalIntegrable hc2.intervalIntegrable]
  have hf2_le : ‖∫ s in (0 : ℝ)..t, f2 s‖ ≤
      ∫ s in (0 : ℝ)..t,
        (‖ψ - w 0‖ + ∫ u in (0 : ℝ)..(t - s), ‖r u‖) * ‖r s‖ := by
    let g : ℝ → ℝ := fun s =>
      (‖ψ - w 0‖ + ∫ u in (0 : ℝ)..(t - s), ‖r u‖) * ‖r s‖
    have hI_cont : ContinuousOn (fun x => ∫ u in (0 : ℝ)..x, ‖r u‖)
        (Set.uIcc 0 t) :=
      intervalIntegral.continuousOn_primitive_interval (a := 0) (b := t)
        (ContinuousOn.norm hr_cont).integrableOn_uIcc
    have hg_cont : ContinuousOn g (Set.uIcc 0 t) := by
      have hcI : ContinuousOn (fun s => ∫ u in (0 : ℝ)..(t - s), ‖r u‖)
          (Set.uIcc 0 t) :=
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
        ≤ ‖conjL2 d (T.stoneU (t - s) ψ - w (t - s))‖ * ‖r s‖ :=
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
          ‖∫ s in (0 : ℝ)..t, ⟪T.stoneU (s - t) ψ, r s⟫_ℂ‖ := norm_sub_le _ _
    _ ≤ ‖ψ - w 0‖ * ‖ψ‖ +
          (‖∫ s in (0 : ℝ)..t, f1 s‖ + ‖∫ s in (0 : ℝ)..t, f2 s‖) := by
        rw [hint_split]
        exact add_le_add hleak (norm_add_le _ _)
    _ ≤ ‖ψ - w 0‖ * ‖ψ‖ + ‖∫ s in (0 : ℝ)..t, f1 s‖ +
          ∫ s in (0 : ℝ)..t,
            (‖ψ - w 0‖ + ∫ u in (0 : ℝ)..(t - s), ‖r u‖) * ‖r s‖ := by
        linarith [hf2_le]

/-! ## Continuous seed and window path amplitudes -/

/-- The exported Mehler seed `[0, 0, 0, 0]` as a Hermite-window vector. -/
noncomputable def pairedWindowSeed : L2d 4 :=
  pairedWindowSpan (fun i : Fin 450 => if i = (0 : Fin 450) then (1 : ℂ) else 0)

private lemma pairedWindowSpan_single_zero :
    pairedWindowSpan (fun i : Fin 450 => if i = (0 : Fin 450) then (1 : ℂ) else 0) =
      hermiteMvLp (pairedWindowOcc 0) := by
  rw [pairedWindowSpan, hermiteSpanCLM_apply]
  rw [Finset.sum_eq_single (0 : Fin 450)]
  · simp
  · intro i _ hi0
    simp [hi0]
  · intro h
    exact absurd (Finset.mem_univ (0 : Fin 450)) h

lemma pairedWindowSeed_eq : pairedWindowSeed = hermiteMvLp (pairedWindowOcc 0) :=
  pairedWindowSpan_single_zero

lemma pairedWindowSeed_conjL2 : conjL2 4 pairedWindowSeed = pairedWindowSeed := by
  rw [pairedWindowSeed_eq, conjL2_hermiteMvLp]

lemma pairedWindowSeed_norm_sq : ‖pairedWindowSeed‖ ^ 2 = 1 := by
  rw [pairedWindowSeed_eq]
  have h : ‖hermiteMvLp (pairedWindowOcc 0)‖ = 1 :=
    orthonormal_hermiteMvLp.norm_eq_one (pairedWindowOcc 0)
  rw [h]
  norm_num

lemma inner_pairedWindowSeed_windowPath {m : ℕ} (V : Fin m → Fin 450 → QI)
    (G : Mat m m) (c : Fin m → QI) (t : ℝ)
    (hV0 : ∀ j, V j (0 : Fin 450) = star (c j)) :
    ⟪pairedWindowSeed, pairedWindowPath V G c t⟫_ℂ = matrixExpAmp G c t := by
  rw [pairedWindowSeed_eq, pairedWindowPath, pairedWindowBasisCLM,
    ContinuousLinearMap.comp_apply, hermiteSpanCLM_apply]
  change ⟪hermiteMvLp (pairedWindowOcc 0),
      ∑ i : Fin 450,
        pairedWindowCoordsLM V (matrixExpVec G c t) i •
          hermiteMvLp (pairedWindowOcc i)⟫_ℂ = matrixExpAmp G c t
  have hinner : ⟪hermiteMvLp (pairedWindowOcc 0),
      ∑ i : Fin 450,
        pairedWindowCoordsLM V (matrixExpVec G c t) i •
          hermiteMvLp (pairedWindowOcc i)⟫_ℂ =
      pairedWindowCoordsLM V (matrixExpVec G c t) (0 : Fin 450) := by
    rw [inner_sum, Finset.sum_eq_single (0 : Fin 450)]
    · rw [inner_smul_right, inner_hermiteMvLp]
      simp
    · intro i _ hi0
      rw [inner_smul_right, inner_hermiteMvLp]
      have hne : pairedWindowOcc 0 ≠ pairedWindowOcc i :=
        fun h => hi0 (pairedWindowOcc_injective h).symm
      simp [hne]
    · intro h
      exact absurd (Finset.mem_univ (0 : Fin 450)) h
  rw [hinner]
  have hcollapse :
      pairedWindowCoordsLM V (matrixExpVec G c t) (0 : Fin 450) =
        ∑ j : Fin m,
          matrixExpVec G c t j * toCVec (V j) (0 : Fin 450) :=
    rfl
  rw [hcollapse]
  have hconv : ∀ j : Fin m,
      toCVec (V j) (0 : Fin 450) = star (toCVec c j) := by
    intro j
    change BookProof.Phi4.MomRankTwo.toComplex (V j (0 : Fin 450)) =
      star (BookProof.Phi4.MomRankTwo.toComplex (c j))
    rw [hV0 j]
    exact BookProof.Phi4.MomRankTwo.toComplex_star (c j)
  rw [Finset.sum_congr rfl fun j _ => by rw [hconv j]]
  have hcomm :
      (∑ j : Fin m, matrixExpVec G c t j * star (toCVec c j)) =
        ∑ j : Fin m, star (toCVec c j) * matrixExpVec G c t j := by
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hcomm]
  simp [matrixExpAmp, dotProduct]

lemma pairedBaseBasis_row0 (j : Fin 5) :
    pairedBaseBasis j (0 : Fin 450) = star (pairedBasec j) := by
  fin_cases j <;> decide +kernel

lemma pairedCoupledBasis_row0 (j : Fin 5) :
    pairedCoupledBasis j (0 : Fin 450) = star (pairedCoupledc j) := by
  fin_cases j <;> decide +kernel

lemma pairedSpreadBasis_row0 (j : Fin 5) :
    pairedSpreadBasis j (0 : Fin 450) = star (pairedSpreadc j) := by
  fin_cases j <;> decide +kernel

/-! ## Leak coordinates of the embedded paths -/

def pairedSeedCoord : Fin 450 → QI :=
  fun i => if i = (0 : Fin 450) then q 1 else 0

def pairedVmul {m : ℕ} (V : Fin m → Fin 450 → QI) (c : Fin m → QI) :
    Fin 450 → QI :=
  fun i => ∑ j, c j * V j i

lemma toCVec_pairedVmul {m : ℕ} (V : Fin m → Fin 450 → QI) (c : Fin m → QI) :
    toCVec (pairedVmul V c) = pairedWindowCoordsLM V (toCVec c) := by
  funext i
  simp [toCVec, pairedVmul, pairedWindowCoordsLM, map_sum, map_mul]

lemma pairedWindowSeed_eq_span_seedCoord :
    pairedWindowSeed = pairedWindowSpan (toCVec (m := 450) pairedSeedCoord) := by
  unfold pairedWindowSeed pairedWindowSpan
  apply congrArg (hermiteSpanCLM pairedWindowOcc)
  funext i
  change (if i = (0 : Fin 450) then (1 : ℂ) else 0) =
    BookProof.Phi4.MomRankTwo.toComplex (pairedSeedCoord i)
  by_cases hi : i = (0 : Fin 450)
  · simp only [hi, if_true, pairedSeedCoord, toComplex_q]
    norm_num
  · simp only [hi, if_false, pairedSeedCoord, map_zero]

lemma pairedWindowSpan_sub (u v : Fin 450 → ℂ) :
    pairedWindowSpan (u - v) = pairedWindowSpan u - pairedWindowSpan v := by
  unfold pairedWindowSpan
  rw [hermiteSpanCLM_apply, hermiteSpanCLM_apply, hermiteSpanCLM_apply]
  simp only [Pi.sub_apply, sub_eq_add_neg, add_smul, neg_smul,
    Finset.sum_add_distrib, Finset.sum_neg_distrib]

lemma pairedWindowPath_zero_eq {m : ℕ} (V : Fin m → Fin 450 → QI)
    (G : Mat m m) (c : Fin m → QI) :
    pairedWindowPath V G c 0 = pairedWindowSpan (toCVec (m := 450) (pairedVmul V c)) := by
  unfold pairedWindowPath pairedWindowBasisCLM pairedWindowSpan
  rw [matrixExpVec_zero]
  change (hermiteSpanCLM pairedWindowOcc) (pairedWindowCoordsLM V (toCVec c)) =
    (hermiteSpanCLM pairedWindowOcc) (toCVec (m := 450) (pairedVmul V c))
  rw [← toCVec_pairedVmul]

lemma pairedWindowSeed_sub_path_zero_eq {m : ℕ} (V : Fin m → Fin 450 → QI)
    (G : Mat m m) (c : Fin m → QI) :
    pairedWindowSeed - pairedWindowPath V G c 0 =
      pairedWindowSpan (toCVec (m := 450) (pairedSeedCoord - pairedVmul V c)) := by
  rw [pairedWindowSeed_eq_span_seedCoord, pairedWindowPath_zero_eq,
    ← pairedWindowSpan_sub, ← toCVec_sub]

lemma pairedWindowSeed_sub_path_zero_norm_le {m : ℕ}
    (V : Fin m → Fin 450 → QI) (G : Mat m m) (c : Fin m → QI)
    (h : frobSqVec (pairedSeedCoord - pairedVmul V c) ≤
      (1 / 10 ^ 6 : ℚ) ^ 2) :
    ‖pairedWindowSeed - pairedWindowPath V G c 0‖ ≤ 1 / 10 ^ 6 := by
  rw [pairedWindowSeed_sub_path_zero_eq]
  have hsq : ‖pairedWindowSpan (toCVec (pairedSeedCoord - pairedVmul V c))‖ ^ 2 ≤
      (1 / 10 ^ 6 : ℝ) ^ 2 := by
    rw [pairedWindowSpan_norm_sq, BookProof.Phi4.InInLiveMatrix.sum_norm_sq_toCVec]
    have h' : (frobSqVec (pairedSeedCoord - pairedVmul V c) : ℝ) ≤
        ((1 / 10 ^ 6 : ℚ) ^ 2 : ℝ) := by exact_mod_cast h
    simpa using h'
  have hnn : 0 ≤ ‖pairedWindowSpan (toCVec (pairedSeedCoord - pairedVmul V c))‖ := norm_nonneg _
  nlinarith

set_option maxHeartbeats 4000000 in
lemma pairedBase_leak_frobSq :
    frobSqVec (pairedSeedCoord - pairedVmul pairedBaseBasis pairedBasec) ≤
      (1 / 10 ^ 6 : ℚ) ^ 2 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
lemma pairedCoupled_leak_frobSq :
    frobSqVec (pairedSeedCoord - pairedVmul pairedCoupledBasis pairedCoupledc) ≤
      (1 / 10 ^ 6 : ℚ) ^ 2 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
lemma pairedSpread_leak_frobSq :
    frobSqVec (pairedSeedCoord - pairedVmul pairedSpreadBasis pairedSpreadc) ≤
      (1 / 10 ^ 6 : ℚ) ^ 2 := by
  decide +kernel

lemma pairedBase_leak_le :
    ‖pairedWindowSeed - pairedBasePath 0‖ ≤ 1 / 10 ^ 6 :=
  pairedWindowSeed_sub_path_zero_norm_le _ _ _ pairedBase_leak_frobSq

lemma pairedCoupled_leak_le :
    ‖pairedWindowSeed - pairedCoupledPath 0‖ ≤ 1 / 10 ^ 6 :=
  pairedWindowSeed_sub_path_zero_norm_le _ _ _ pairedCoupled_leak_frobSq

lemma pairedSpread_leak_le :
    ‖pairedWindowSeed - pairedSpreadPath 0‖ ≤ 1 / 10 ^ 6 :=
  pairedWindowSeed_sub_path_zero_norm_le _ _ _ pairedSpread_leak_frobSq

/-! ## Signed Duhamel charges and continuous response bounds -/

noncomputable def pairedBaseCharge (t : ℝ) : ℝ :=
  ‖pairedWindowSeed - pairedBasePath 0‖ * ‖pairedWindowSeed‖ +
    ‖∫ s in (0 : ℝ)..t,
      ⟪conjL2 4 (pairedBasePath (t - s)), pairedBaseContinuousResidual s⟫_ℂ‖ +
    ∫ s in (0 : ℝ)..t,
      (‖pairedWindowSeed - pairedBasePath 0‖ +
        ∫ u in (0 : ℝ)..(t - s), ‖pairedBaseContinuousResidual u‖) *
        ‖pairedBaseContinuousResidual s‖

noncomputable def pairedCoupledCharge (t : ℝ) : ℝ :=
  ‖pairedWindowSeed - pairedCoupledPath 0‖ * ‖pairedWindowSeed‖ +
    ‖∫ s in (0 : ℝ)..t,
      ⟪conjL2 4 (pairedCoupledPath (t - s)), pairedCoupledContinuousResidual s⟫_ℂ‖ +
    ∫ s in (0 : ℝ)..t,
      (‖pairedWindowSeed - pairedCoupledPath 0‖ +
        ∫ u in (0 : ℝ)..(t - s), ‖pairedCoupledContinuousResidual u‖) *
        ‖pairedCoupledContinuousResidual s‖

noncomputable def pairedSpreadCharge (t : ℝ) : ℝ :=
  ‖pairedWindowSeed - pairedSpreadPath 0‖ * ‖pairedWindowSeed‖ +
    ‖∫ s in (0 : ℝ)..t,
      ⟪conjL2 4 (pairedSpreadPath (t - s)), pairedSpreadContinuousResidual s⟫_ℂ‖ +
    ∫ s in (0 : ℝ)..t,
      (‖pairedWindowSeed - pairedSpreadPath 0‖ +
        ∫ u in (0 : ℝ)..(t - s), ‖pairedSpreadContinuousResidual u‖) *
        ‖pairedSpreadContinuousResidual s‖

theorem pairedBase_continuous_amplitude_bound (t : ℝ) (ht : 0 ≤ t) :
    ‖⟪pairedWindowSeed, (innerSelfAdjoint unitParams).stoneU t pairedWindowSeed⟫_ℂ -
      matrixExpAmp pairedBaseG pairedBasec t‖ ≤ pairedBaseCharge t := by
  obtain ⟨hdom, hder, heq, hcont⟩ := pairedBase_residual_path_data t
  have hduh := duhamel_signed_amplitude_bound_extension (momContModel unitParams)
    (innerSelfAdjoint unitParams) (innerStoneFlow_isSelfAdjointExtension unitParams)
    pairedWindowSeed_conjL2 ht hdom hder heq hcont
  have hinner : ⟪pairedWindowSeed, pairedBasePath t⟫_ℂ =
      matrixExpAmp pairedBaseG pairedBasec t :=
    inner_pairedWindowSeed_windowPath pairedBaseBasis pairedBaseG pairedBasec t
      pairedBaseBasis_row0
  simpa [pairedBaseCharge, hinner] using hduh

theorem pairedCoupled_continuous_amplitude_bound (t : ℝ) (ht : 0 ≤ t) :
    ‖⟪pairedWindowSeed, (innerSelfAdjoint pairedCoupledParams).stoneU t
        pairedWindowSeed⟫_ℂ -
      matrixExpAmp pairedCoupledG pairedCoupledc t‖ ≤ pairedCoupledCharge t := by
  obtain ⟨hdom, hder, heq, hcont⟩ := pairedCoupled_residual_path_data t
  have hduh := duhamel_signed_amplitude_bound_extension (momContModel pairedCoupledParams)
    (innerSelfAdjoint pairedCoupledParams)
    (innerStoneFlow_isSelfAdjointExtension pairedCoupledParams)
    pairedWindowSeed_conjL2 ht hdom hder heq hcont
  have hinner : ⟪pairedWindowSeed, pairedCoupledPath t⟫_ℂ =
      matrixExpAmp pairedCoupledG pairedCoupledc t :=
    inner_pairedWindowSeed_windowPath pairedCoupledBasis pairedCoupledG pairedCoupledc t
      pairedCoupledBasis_row0
  simpa [pairedCoupledCharge, hinner] using hduh

theorem pairedSpread_continuous_amplitude_bound (t : ℝ) (ht : 0 ≤ t) :
    ‖⟪pairedWindowSeed, (pairedWideSelfAdjoint unitParams (3 / 2)).stoneU t
        pairedWindowSeed⟫_ℂ -
      matrixExpAmp pairedSpreadG pairedSpreadc t‖ ≤ pairedSpreadCharge t := by
  obtain ⟨hdom, hder, heq, hcont⟩ := pairedSpread_residual_path_data t
  have hduh := duhamel_signed_amplitude_bound_extension
    (pairedWideModel unitParams (3 / 2))
    (pairedWideSelfAdjoint unitParams (3 / 2))
    (pairedWideStoneFlow_isSelfAdjointExtension unitParams (3 / 2))
    pairedWindowSeed_conjL2 ht hdom hder heq hcont
  have hinner : ⟪pairedWindowSeed, pairedSpreadPath t⟫_ℂ =
      matrixExpAmp pairedSpreadG pairedSpreadc t :=
    inner_pairedWindowSeed_windowPath pairedSpreadBasis pairedSpreadG pairedSpreadc t
      pairedSpreadBasis_row0
  simpa [pairedSpreadCharge, hinner] using hduh

lemma pairedCharge_nonneg_of_path {path res : ℝ → L2d 4} {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ ‖pairedWindowSeed - path 0‖ * ‖pairedWindowSeed‖ +
      ‖∫ s in (0 : ℝ)..t, ⟪conjL2 4 (path (t - s)), res s⟫_ℂ‖ +
      ∫ s in (0 : ℝ)..t,
        (‖pairedWindowSeed - path 0‖ +
          ∫ u in (0 : ℝ)..(t - s), ‖res u‖) * ‖res s‖ := by
  have h1 : 0 ≤ ‖pairedWindowSeed - path 0‖ * ‖pairedWindowSeed‖ := by positivity
  have h2 : 0 ≤ ‖∫ s in (0 : ℝ)..t,
      ⟪conjL2 4 (path (t - s)), res s⟫_ℂ‖ := norm_nonneg _
  have h3 : 0 ≤ ∫ s in (0 : ℝ)..t,
      (‖pairedWindowSeed - path 0‖ +
        ∫ u in (0 : ℝ)..(t - s), ‖res u‖) * ‖res s‖ := by
    apply intervalIntegral.integral_nonneg ht
    intro s hs
    refine mul_nonneg ?_ (norm_nonneg _)
    refine add_nonneg (norm_nonneg _) ?_
    apply intervalIntegral.integral_nonneg
    · linarith [hs.2]
    · intro u _
      exact norm_nonneg _
  linarith

lemma pairedBaseCharge_nonneg (t : ℝ) (ht : 0 ≤ t) : 0 ≤ pairedBaseCharge t :=
  pairedCharge_nonneg_of_path (path := pairedBasePath)
    (res := pairedBaseContinuousResidual) ht

lemma pairedCoupledCharge_nonneg (t : ℝ) (ht : 0 ≤ t) :
    0 ≤ pairedCoupledCharge t :=
  pairedCharge_nonneg_of_path (path := pairedCoupledPath)
    (res := pairedCoupledContinuousResidual) ht

lemma pairedSpreadCharge_nonneg (t : ℝ) (ht : 0 ≤ t) :
    0 ≤ pairedSpreadCharge t :=
  pairedCharge_nonneg_of_path (path := pairedSpreadPath)
    (res := pairedSpreadContinuousResidual) ht

theorem pairedBase_continuous_response_close :
    ‖⟪pairedWindowSeed, (innerSelfAdjoint unitParams).stoneU (1 / 20 : ℝ)
        pairedWindowSeed⟫_ℂ -
      BookProof.Phi4.MomRankTwo.toComplex pairedBaseApproxAmp‖ ≤
      pairedBaseCharge (1 / 20 : ℝ) + 1 / 40000 := by
  have hcont := pairedBase_continuous_amplitude_bound (1 / 20 : ℝ) (by norm_num)
  have hmat : ‖matrixExpAmp pairedBaseG pairedBasec (1 / 20 : ℝ) -
      BookProof.Phi4.MomRankTwo.toComplex pairedBaseApproxAmp‖ ≤ 1 / 40000 := by
    simpa [pairedBaseApproxAmp] using paired_base_exp_amp_close
  have hsplit :
      ⟪pairedWindowSeed, (innerSelfAdjoint unitParams).stoneU (1 / 20 : ℝ)
        pairedWindowSeed⟫_ℂ -
        BookProof.Phi4.MomRankTwo.toComplex pairedBaseApproxAmp =
      (⟪pairedWindowSeed, (innerSelfAdjoint unitParams).stoneU (1 / 20 : ℝ)
        pairedWindowSeed⟫_ℂ -
        matrixExpAmp pairedBaseG pairedBasec (1 / 20 : ℝ)) +
      (matrixExpAmp pairedBaseG pairedBasec (1 / 20 : ℝ) -
        BookProof.Phi4.MomRankTwo.toComplex pairedBaseApproxAmp) := by ring
  rw [hsplit]
  exact (norm_add_le _ _).trans (add_le_add hcont hmat)

theorem pairedCoupled_continuous_response_close :
    ‖⟪pairedWindowSeed, (innerSelfAdjoint pairedCoupledParams).stoneU (1 / 20 : ℝ)
        pairedWindowSeed⟫_ℂ -
      BookProof.Phi4.MomRankTwo.toComplex pairedCoupledApproxAmp‖ ≤
      pairedCoupledCharge (1 / 20 : ℝ) + 1 / 40000 := by
  have hcont := pairedCoupled_continuous_amplitude_bound (1 / 20 : ℝ) (by norm_num)
  have hmat : ‖matrixExpAmp pairedCoupledG pairedCoupledc (1 / 20 : ℝ) -
      BookProof.Phi4.MomRankTwo.toComplex pairedCoupledApproxAmp‖ ≤ 1 / 40000 := by
    simpa [pairedCoupledApproxAmp] using paired_coupled_exp_amp_close
  have hsplit :
      ⟪pairedWindowSeed, (innerSelfAdjoint pairedCoupledParams).stoneU (1 / 20 : ℝ)
        pairedWindowSeed⟫_ℂ -
        BookProof.Phi4.MomRankTwo.toComplex pairedCoupledApproxAmp =
      (⟪pairedWindowSeed, (innerSelfAdjoint pairedCoupledParams).stoneU (1 / 20 : ℝ)
        pairedWindowSeed⟫_ℂ -
        matrixExpAmp pairedCoupledG pairedCoupledc (1 / 20 : ℝ)) +
      (matrixExpAmp pairedCoupledG pairedCoupledc (1 / 20 : ℝ) -
        BookProof.Phi4.MomRankTwo.toComplex pairedCoupledApproxAmp) := by ring
  rw [hsplit]
  exact (norm_add_le _ _).trans (add_le_add hcont hmat)

theorem pairedSpread_continuous_response_close :
    ‖⟪pairedWindowSeed, (pairedWideSelfAdjoint unitParams (3 / 2)).stoneU (1 / 20 : ℝ)
        pairedWindowSeed⟫_ℂ -
      BookProof.Phi4.MomRankTwo.toComplex pairedSpreadApproxAmp‖ ≤
      pairedSpreadCharge (1 / 20 : ℝ) + 1 / 40000 := by
  have hcont := pairedSpread_continuous_amplitude_bound (1 / 20 : ℝ) (by norm_num)
  have hmat : ‖matrixExpAmp pairedSpreadG pairedSpreadc (1 / 20 : ℝ) -
      BookProof.Phi4.MomRankTwo.toComplex pairedSpreadApproxAmp‖ ≤ 1 / 40000 := by
    simpa [pairedSpreadApproxAmp] using paired_spread_exp_amp_close
  have hsplit :
      ⟪pairedWindowSeed, (pairedWideSelfAdjoint unitParams (3 / 2)).stoneU (1 / 20 : ℝ)
        pairedWindowSeed⟫_ℂ -
        BookProof.Phi4.MomRankTwo.toComplex pairedSpreadApproxAmp =
      (⟪pairedWindowSeed, (pairedWideSelfAdjoint unitParams (3 / 2)).stoneU (1 / 20 : ℝ)
        pairedWindowSeed⟫_ℂ -
        matrixExpAmp pairedSpreadG pairedSpreadc (1 / 20 : ℝ)) +
      (matrixExpAmp pairedSpreadG pairedSpreadc (1 / 20 : ℝ) -
        BookProof.Phi4.MomRankTwo.toComplex pairedSpreadApproxAmp) := by ring
  rw [hsplit]
  exact (norm_add_le _ _).trans (add_le_add hcont hmat)

lemma pairedApproxNorm_le_one {a : QI} {prob probHi : ℚ}
    (hsq : ‖BookProof.Phi4.MomRankTwo.toComplex a‖ ^ 2 = (prob : ℝ))
    (hprob : prob ≤ probHi) (hhi : probHi < 1) :
    ‖BookProof.Phi4.MomRankTwo.toComplex a‖ ≤ 1 := by
  have hsq_le : ‖BookProof.Phi4.MomRankTwo.toComplex a‖ ^ 2 ≤ 1 := by
    rw [hsq]
    have hprob1 : prob ≤ 1 := le_of_lt (lt_of_le_of_lt hprob hhi)
    exact_mod_cast hprob1
  nlinarith [norm_nonneg (BookProof.Phi4.MomRankTwo.toComplex a)]

lemma pairedContinuousProbError {T : UnboundedSelfAdjoint (L2d 4)}
    {a : QI} {approxProb : ℚ} {charge : ℝ}
    (hcharge0 : 0 ≤ charge)
    (hclose : ‖⟪pairedWindowSeed, T.stoneU (1 / 20 : ℝ) pairedWindowSeed⟫_ℂ -
      BookProof.Phi4.MomRankTwo.toComplex a‖ ≤ charge)
    (hsq : ‖BookProof.Phi4.MomRankTwo.toComplex a‖ ^ 2 =
      (approxProb : ℝ))
    (hnorm : ‖BookProof.Phi4.MomRankTwo.toComplex a‖ ≤ 1) :
    |‖⟪pairedWindowSeed, T.stoneU (1 / 20 : ℝ) pairedWindowSeed⟫_ℂ‖ ^ 2 -
      (approxProb : ℝ)| ≤ charge * (2 + charge) := by
  have hb := paired_norm_sq_bounds_of_amp_close (z := _)
    (w := BookProof.Phi4.MomRankTwo.toComplex a)
    (ε := charge) hcharge0 hclose hnorm
  have habs : |‖⟪pairedWindowSeed, T.stoneU (1 / 20 : ℝ) pairedWindowSeed⟫_ℂ‖ ^ 2 -
      ‖BookProof.Phi4.MomRankTwo.toComplex a‖ ^ 2| ≤
      charge * (2 + charge) := by
    rw [abs_le]
    constructor <;> linarith [hb.1, hb.2]
  simpa [hsq] using habs

private lemma paired_mul_two_add_mono {x y : ℝ} (hx0 : 0 ≤ x) (hxy : x ≤ y) :
    x * (2 + x) ≤ y * (2 + y) := by
  have h1 : x * (2 + x) ≤ x * (2 + y) := by
    apply mul_le_mul_of_nonneg_left _ hx0
    linarith
  have h2 : x * (2 + y) ≤ y * (2 + y) := by
    apply mul_le_mul_of_nonneg_right hxy
    linarith
  exact h1.trans h2

theorem paired_exact_response_separated_of_charge
    (hb : pairedBaseCharge (1 / 20 : ℝ) + 1 / 40000 ≤ 1 / 4500)
    (hc : pairedCoupledCharge (1 / 20 : ℝ) + 1 / 40000 ≤ 1 / 4500)
    (hs : pairedSpreadCharge (1 / 20 : ℝ) + 1 / 40000 ≤ 1 / 250) :
    ‖⟪pairedWindowSeed, (innerSelfAdjoint unitParams).stoneU (1 / 20 : ℝ)
        pairedWindowSeed⟫_ℂ‖ ^ 2 >
      ‖⟪pairedWindowSeed, (innerSelfAdjoint pairedCoupledParams).stoneU (1 / 20 : ℝ)
        pairedWindowSeed⟫_ℂ‖ ^ 2 + 1 / 10000 ∧
    ‖⟪pairedWindowSeed, (innerSelfAdjoint unitParams).stoneU (1 / 20 : ℝ)
        pairedWindowSeed⟫_ℂ‖ ^ 2 >
      ‖⟪pairedWindowSeed, (pairedWideSelfAdjoint unitParams (3 / 2)).stoneU (1 / 20 : ℝ)
        pairedWindowSeed⟫_ℂ‖ ^ 2 + 1 / 40 := by
  let εB : ℝ := pairedBaseCharge (1 / 20 : ℝ) + 1 / 40000
  let εC : ℝ := pairedCoupledCharge (1 / 20 : ℝ) + 1 / 40000
  let εS : ℝ := pairedSpreadCharge (1 / 20 : ℝ) + 1 / 40000
  have ht0 : (0 : ℝ) ≤ 1 / 20 := by norm_num
  have hB0 : 0 ≤ εB := add_nonneg (pairedBaseCharge_nonneg _ ht0) (by norm_num)
  have hC0 : 0 ≤ εC := add_nonneg (pairedCoupledCharge_nonneg _ ht0) (by norm_num)
  have hS0 : 0 ≤ εS := add_nonneg (pairedSpreadCharge_nonneg _ ht0) (by norm_num)
  have hBsq : ‖BookProof.Phi4.MomRankTwo.toComplex pairedBaseApproxAmp‖ ^ 2 =
      (pairedBaseApproxProb : ℝ) :=
    by simpa [pairedBaseApproxProb] using norm_toCMat_entry_sq pairedBaseApproxAmp
  have hCsq : ‖BookProof.Phi4.MomRankTwo.toComplex pairedCoupledApproxAmp‖ ^ 2 =
      (pairedCoupledApproxProb : ℝ) :=
    by simpa [pairedCoupledApproxProb] using norm_toCMat_entry_sq pairedCoupledApproxAmp
  have hSsq : ‖BookProof.Phi4.MomRankTwo.toComplex pairedSpreadApproxAmp‖ ^ 2 =
      (pairedSpreadApproxProb : ℝ) :=
    by simpa [pairedSpreadApproxProb] using norm_toCMat_entry_sq pairedSpreadApproxAmp
  have hBle : ‖BookProof.Phi4.MomRankTwo.toComplex pairedBaseApproxAmp‖ ≤ 1 :=
    pairedApproxNorm_le_one hBsq (paired_base_matrix_bound).2.2.2
      (by norm_num [pairedBaseProbHi, qq])
  have hCle : ‖BookProof.Phi4.MomRankTwo.toComplex pairedCoupledApproxAmp‖ ≤ 1 :=
    pairedApproxNorm_le_one hCsq (paired_coupled_matrix_bound).2.2.2
      (by norm_num [pairedCoupledProbHi, qq])
  have hSle : ‖BookProof.Phi4.MomRankTwo.toComplex pairedSpreadApproxAmp‖ ≤ 1 :=
    pairedApproxNorm_le_one hSsq (paired_spread_matrix_bound).2.2.2
      (by norm_num [pairedSpreadProbHi, qq])
  have hBerr := pairedContinuousProbError (a := pairedBaseApproxAmp)
    (approxProb := pairedBaseApproxProb) (charge := εB) hB0
    pairedBase_continuous_response_close hBsq hBle
  have hCerr := pairedContinuousProbError (a := pairedCoupledApproxAmp)
    (approxProb := pairedCoupledApproxProb) (charge := εC) hC0
    pairedCoupled_continuous_response_close hCsq hCle
  have hSerr := pairedContinuousProbError (a := pairedSpreadApproxAmp)
    (approxProb := pairedSpreadApproxProb) (charge := εS) hS0
    pairedSpread_continuous_response_close hSsq hSle
  have hBl : εB * (2 + εB) ≤ (1 / 4500 : ℝ) * (2 + 1 / 4500) :=
    paired_mul_two_add_mono hB0 (by simpa [εB] using hb)
  have hCl : εC * (2 + εC) ≤ (1 / 4500 : ℝ) * (2 + 1 / 4500) :=
    paired_mul_two_add_mono hC0 (by simpa [εC] using hc)
  have hSl : εS * (2 + εS) ≤ (1 / 250 : ℝ) * (2 + 1 / 250) :=
    paired_mul_two_add_mono hS0 (by simpa [εS] using hs)
  let aB : ℝ := ‖⟪pairedWindowSeed, (innerSelfAdjoint unitParams).stoneU
    (1 / 20 : ℝ) pairedWindowSeed⟫_ℂ‖ ^ 2
  let aC : ℝ := ‖⟪pairedWindowSeed,
    (innerSelfAdjoint pairedCoupledParams).stoneU (1 / 20 : ℝ)
      pairedWindowSeed⟫_ℂ‖ ^ 2
  let aS : ℝ := ‖⟪pairedWindowSeed,
    (pairedWideSelfAdjoint unitParams (3 / 2)).stoneU (1 / 20 : ℝ)
      pairedWindowSeed⟫_ℂ‖ ^ 2
  have hBerr' : |aB - (pairedBaseApproxProb : ℝ)| ≤ εB * (2 + εB) := hBerr
  have hCerr' : |aC - (pairedCoupledApproxProb : ℝ)| ≤ εC * (2 + εC) := hCerr
  have hSerr' : |aS - (pairedSpreadApproxProb : ℝ)| ≤ εS * (2 + εS) := hSerr
  have hBabs := abs_le.mp hBerr'
  have hCabs := abs_le.mp hCerr'
  have hSabs := abs_le.mp hSerr'
  have hsepC : (pairedCoupledApproxProb : ℝ) + (1 / 1000 : ℝ) <
      (pairedBaseApproxProb : ℝ) := by
    have h : ((pairedCoupledApproxProb + 1 / 1000 : ℚ) : ℝ) <
        (pairedBaseApproxProb : ℝ) := by
      exact_mod_cast paired_lambda_matrix_separated
    simpa using h
  have hsepS : (pairedSpreadApproxProb : ℝ) + (1 / 20 : ℝ) <
      (pairedBaseApproxProb : ℝ) := by
    have h : ((pairedSpreadApproxProb + 1 / 20 : ℚ) : ℝ) <
        (pairedBaseApproxProb : ℝ) := by
      exact_mod_cast paired_spread_matrix_separated
    simpa using h
  constructor
  · have h1 : aB ≥ (pairedBaseApproxProb : ℝ) - ((1 / 4500 : ℝ) * (2 + 1 / 4500)) :=
      by linarith [hBabs.1, hBl]
    have h2 : aC ≤ (pairedCoupledApproxProb : ℝ) +
        ((1 / 4500 : ℝ) * (2 + 1 / 4500)) := by linarith [hCabs.2, hCl]
    show aB > aC + 1 / 10000
    linarith
  · have h1 : aB ≥ (pairedBaseApproxProb : ℝ) - ((1 / 4500 : ℝ) * (2 + 1 / 4500)) :=
      by linarith [hBabs.1, hBl]
    have h2 : aS ≤ (pairedSpreadApproxProb : ℝ) + (1 / 250 : ℝ) * (2 + 1 / 250) :=
      by linarith [hSabs.2, hSl]
    show aB > aS + 1 / 40
    linarith

end

end BookProof.Phi4.PairedResponsePath
