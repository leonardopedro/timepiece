import BookProof.Qym.ChapterYangMillsMagneticPacket
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

/-! # Spatial Lie brackets for the two Gaussian colour smearings

The orthogonal projection error is controlled by the omitted first tangents. At fixed
width a finite enlargement captures the full bracket on a given trial space. For the
Gaussian pair the signed gradient and its best longitudinal approximation can be
computed directly in the spatial measure.
-/

namespace BookProof.YangMillsMagneticPacket

open MeasureTheory Filter
open scoped Topology Real Matrix ENNReal

abbrev SpatialVector := EuclideanSpace ℝ (Fin 3)

abbrev SpatialL2 := Lp SpatialVector 2 (volume : Measure (Fin 3 → ℝ))

private theorem gaugeProfile_memLp_top :
    MemLp gaugeProfile ∞ (volume : Measure (Fin 3 → ℝ)) := by
  apply memLp_top_of_bound (C := 1)
  · unfold gaugeProfile
    exact (show Continuous _ by fun_prop).aestronglyMeasurable
  · apply Eventually.of_forall
    intro x
    simp only [gaugeProfile, Real.norm_eq_abs, abs_of_nonneg (Finset.prod_nonneg
      (fun i _ => (Real.exp_pos _).le))]
    apply Finset.prod_le_one (fun _ _ => (Real.exp_pos _).le)
    intro i _
    apply Real.exp_le_one_iff.mpr
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr Real.pi_pos.le) (sq_nonneg _)

/-- Multiplication by the actual Gaussian smearing on the spatial L² space. -/
noncomputable def gaussianMultiplier : SpatialL2 →L[ℝ] SpatialL2 :=
  (ContinuousLinearMap.lsmul ℝ ℝ (E := SpatialVector)).holderL volume ∞ 2 2
    (gaugeProfile_memLp_top.toLp gaugeProfile)

theorem gaussianMultiplier_apply_ae (v : SpatialL2) :
    (gaussianMultiplier v : (Fin 3 → ℝ) → SpatialVector) =ᵐ[volume]
      fun x => gaugeProfile x • v x := by
  filter_upwards [(ContinuousLinearMap.lsmul ℝ ℝ (E := SpatialVector)).coeFn_holder (r := 2)
    (gaugeProfile_memLp_top.toLp gaugeProfile) v, gaugeProfile_memLp_top.coeFn_toLp] with x hx hw
  exact hx.trans (by simp [hw])

theorem gaussianMultiplier_symmetric (u v : SpatialL2) :
    inner ℝ u (gaussianMultiplier v) = inner ℝ (gaussianMultiplier u) v := by
  rw [MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [gaussianMultiplier_apply_ae u, gaussianMultiplier_apply_ae v] with x hu hv
  rw [hu, hv]
  simp [real_inner_smul_left, real_inner_smul_right]

section ColourComponents

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The two signed colour rotations z × e₁ and z × e₂ for one spatial component.
The multiplier W includes the coupling. -/
def rotateFirst (W : E →L[ℝ] E) (z : Fin 3 → E) : Fin 3 → E := ![0, W (z 2), -W (z 1)]
def rotateSecond (W : E →L[ℝ] E) (z : Fin 3 → E) : Fin 3 → E := ![-W (z 2), 0, W (z 0)]

/-- D F₂ · F₁ − D F₁ · F₂ on colour-valued spatial fields, with translations along
the two axes given by the same spatial derivative d. -/
def colourBracket (W : E →L[ℝ] E) (d : E) (z : Fin 3 → E) : Fin 3 → E :=
  rotateSecond W (![d, 0, 0] + rotateFirst W z) -
    rotateFirst W (![0, d, 0] + rotateSecond W z)

/-- Directional derivative of the two affine fields in the order D F₂ · F₁ − D F₁ · F₂.
The translations enter through the directions in which the fields are differentiated. -/
theorem hasDerivAt_colourBracket (W : E →L[ℝ] E) (d : E) (z : Fin 3 → E) (s : ℝ) :
    let F₁ := fun y => ![d, 0, 0] + rotateFirst W y
    let F₂ := fun y => ![0, d, 0] + rotateSecond W y
    HasDerivAt (fun t : ℝ => F₂ (z + t • F₁ z) - F₁ (z + t • F₂ z)) (colourBracket W d z) s := by
  intro F₁ F₂
  have h : HasDerivAt (fun t : ℝ => (F₂ z - F₁ z) + t • colourBracket W d z)
      (colourBracket W d z) s := by
    simpa only [one_smul, id_eq] using
      (((hasDerivAt_id s).smul_const (colourBracket W d z)).const_add (F₂ z - F₁ z))
  convert h using 1
  ext t i
  fin_cases i <;> simp [F₁, F₂, colourBracket, rotateFirst, rotateSecond, smul_sub,
    Matrix.vecHead, Matrix.vecTail] <;> abel

/-- Compress the two vector fields to a common spatial span in every colour. -/
theorem colourBracket_projection_defect (K : Submodule ℝ E) [K.HasOrthogonalProjection]
    (W : E →L[ℝ] E) (d : E) (z : Fin 3 → E) :
    let P := K.starProjection
    let omitted := fun v : E => P (W (v - P v))
    (fun i => P (colourBracket W d z i)) - colourBracket (P.comp W) (P d) z =
      ![omitted (W (z 1)), -omitted (W (z 0)), 2 • omitted d] := by
  ext i
  fin_cases i <;> simp [colourBracket, rotateFirst, rotateSecond, map_sub, two_smul] <;> abel

/-- The returning rotation coefficient on a retained input is its omitted L² energy.
The smearing in W may include any real coupling. -/
theorem gaussian_rotation_defect_inner (K : Submodule ℝ SpatialL2) [K.HasOrthogonalProjection]
    (g : ℝ) (v : SpatialL2) (hv : v ∈ K) :
    let P := K.starProjection
    let W := g • gaussianMultiplier
    inner ℝ v (P (W (W v - P (W v)))) = ‖W v - P (W v)‖ ^ 2 := by
  intro P W
  rw [← K.inner_starProjection_left_eq_right, (K.starProjection_eq_self_iff).2 hv]
  have hsym (a b : SpatialL2) : inner ℝ a (W b) = inner ℝ (W a) b := by
    simp [W, real_inner_smul_right, real_inner_smul_left, gaussianMultiplier_symmetric a b]
  rw [hsym]
  have hperp : inner ℝ (P (W v)) (W v - P (W v)) = 0 :=
    K.sub_starProjection_mem_orthogonal (W v) _ (K.starProjection_apply_mem _)
  rw [← real_inner_self_eq_norm_sq, inner_sub_left, hperp, sub_zero]

/-- Directions needed between the two colour actions on a spatial trial space U. -/
def tangentSpan (U : Submodule ℝ E) (W : E →L[ℝ] E) (d : E) : Submodule ℝ E :=
  U.map W.toLinearMap ⊔ ℝ ∙ d

/-- Keep both intermediate tangents and final bracket outputs at the original width. -/
def bracketSpan (U : Submodule ℝ E) (W : E →L[ℝ] E) (d : E) : Submodule ℝ E :=
  U ⊔ tangentSpan U W d ⊔ (tangentSpan U W d).map W.toLinearMap

instance (U : Submodule ℝ E) [FiniteDimensional ℝ U] (W : E →L[ℝ] E) (d : E) :
    FiniteDimensional ℝ (tangentSpan U W d) := by unfold tangentSpan; infer_instance

instance (U : Submodule ℝ E) [FiniteDimensional ℝ U] (W : E →L[ℝ] E) (d : E) :
    FiniteDimensional ℝ (bracketSpan U W d) := by unfold bracketSpan; infer_instance

theorem finrank_bracketSpan (U : Submodule ℝ E) [FiniteDimensional ℝ U] (W : E →L[ℝ] E)
    (d : E) : Module.finrank ℝ (bracketSpan U W d) ≤ 3 * Module.finrank ℝ U + 2 := by
  have hs : Module.finrank ℝ (ℝ ∙ d) ≤ 1 := by
    simpa using (finrank_span_le_card ({d} : Set E) (R := ℝ))
  have h₁ := Submodule.finrank_add_le_finrank_add_finrank (U.map W.toLinearMap) (ℝ ∙ d)
  have h₂ := Submodule.finrank_map_le W.toLinearMap U
  have h₃ := Submodule.finrank_add_le_finrank_add_finrank U (tangentSpan U W d)
  have h₄ := Submodule.finrank_map_le W.toLinearMap (tangentSpan U W d)
  have h₅ := Submodule.finrank_add_le_finrank_add_finrank (U ⊔ tangentSpan U W d)
    ((tangentSpan U W d).map W.toLinearMap)
  unfold bracketSpan tangentSpan at *
  omega

/-- Every refinement containing the enriched span reproduces the unprojected field
bracket on every input from the original trial space. -/
theorem colourBracket_exact_on_enrichment (U K : Submodule ℝ E) [K.HasOrthogonalProjection]
    (W : E →L[ℝ] E) (d : E) (hK : bracketSpan U W d ≤ K)
    (z : Fin 3 → E) (hz : ∀ i, z i ∈ U) :
    colourBracket (K.starProjection.comp W) (K.starProjection d) z = colourBracket W d z := by
  have ht : tangentSpan U W d ≤ K := le_trans (le_trans le_sup_right le_sup_left) hK
  have hw (v : E) (hv : v ∈ tangentSpan U W d) : K.starProjection (W v) = W v :=
    K.starProjection_eq_self_iff.mpr (hK (le_sup_right (b := (tangentSpan U W d).map W.toLinearMap)
      (Submodule.mem_map_of_mem hv)))
  have hd : d ∈ tangentSpan U W d :=
    (le_sup_right : ℝ ∙ d ≤ tangentSpan U W d) (Submodule.mem_span_singleton_self d)
  have hz' (i : Fin 3) : W (z i) ∈ tangentSpan U W d :=
    (le_sup_left : U.map W.toLinearMap ≤ tangentSpan U W d) (Submodule.mem_map_of_mem (hz i))
  have hPz (i : Fin 3) := K.starProjection_eq_self_iff.mpr (ht (hz' i))
  have hPd := K.starProjection_eq_self_iff.mpr (ht hd)
  ext i
  fin_cases i <;>
    simp [colourBracket, rotateFirst, rotateSecond, hPz, hPd, hw d hd, hw _ (hz' _)]

end ColourComponents

section ProjectedLieBracket

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Bracket in the order D F₂ · F₁ − D F₁ · F₂ for Fᵢ(A) = tᵢ + Lᵢ A. -/
def tangentBracket (t₁ t₂ : E) (L₁ L₂ : E →L[ℝ] E) (A : E) : E :=
  L₂ (t₁ + L₁ A) - L₁ (t₂ + L₂ A)

/-- Difference between projecting the bracket and bracketing the projected fields,
evaluated at a retained input. -/
noncomputable def packetBracketDefect (K : Submodule ℝ E) [K.HasOrthogonalProjection]
    (t₁ t₂ : E) (L₁ L₂ : E →L[ℝ] E) (A : E) : E :=
  let P := K.starProjection
  P (tangentBracket t₁ t₂ L₁ L₂ A) -
    tangentBracket (P t₁) (P t₂) (P.comp L₁) (P.comp L₂) A

theorem packetBracketDefect_eq (K : Submodule ℝ E) [K.HasOrthogonalProjection]
    (t₁ t₂ : E) (L₁ L₂ : E →L[ℝ] E) (A : E) :
    packetBracketDefect K t₁ t₂ L₁ L₂ A =
      K.starProjection (L₂ ((t₁ + L₁ A) - K.starProjection (t₁ + L₁ A)) -
        L₁ ((t₂ + L₂ A) - K.starProjection (t₂ + L₂ A))) := by
  simp only [packetBracketDefect, tangentBracket, ContinuousLinearMap.comp_apply, map_sub, map_add]
  abel

theorem packetBracketDefect_bound (K : Submodule ℝ E) [K.HasOrthogonalProjection]
    (t₁ t₂ : E) (L₁ L₂ : E →L[ℝ] E) (A : E) :
    ‖packetBracketDefect K t₁ t₂ L₁ L₂ A‖ ≤
      ‖L₂‖ * ‖(t₁ + L₁ A) - K.starProjection (t₁ + L₁ A)‖ +
      ‖L₁‖ * ‖(t₂ + L₂ A) - K.starProjection (t₂ + L₂ A)‖ := by
  rw [packetBracketDefect_eq]
  exact (K.norm_starProjection_apply_le _).trans
    ((norm_sub_le _ _).trans (add_le_add (L₂.le_opNorm _) (L₁.le_opNorm _)))

/-- Dense nested spatial refinement removes the bracket defect on each fixed input. -/
theorem packetBracketDefect_tendsto (K : ℕ → Submodule ℝ E)
    [∀ n, (K n).HasOrthogonalProjection] (hK : Monotone K)
    (hd : ⊤ ≤ (⨆ n, K n).topologicalClosure) (t₁ t₂ : E) (L₁ L₂ : E →L[ℝ] E) (A : E) :
    Tendsto (fun n => packetBracketDefect (K n) t₁ t₂ L₁ L₂ A) atTop (𝓝 0) := by
  have h (v : E) : Tendsto (fun n => ‖v - (K n).starProjection v‖) atTop (𝓝 0) := by
    have hp := Submodule.starProjection_tendsto_self K hK v hd
    simpa using ((tendsto_const_nhds (x := v)).sub hp).norm
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero (fun _ => norm_nonneg _) (fun n => packetBracketDefect_bound (K n) ..)
  simpa using ((h (t₁ + L₁ A)).const_mul ‖L₂‖).add ((h (t₂ + L₂ A)).const_mul ‖L₁‖)

end ProjectedLieBracket

/-- Derivative in the i-th spatial coordinate of the actual bracket profile. -/
theorem hasDerivAt_gaugeProfile_sq_update (x : Fin 3 → ℝ) (i : Fin 3) :
    HasDerivAt (fun s => gaugeProfile (Function.update x i s) ^ 2)
      (2 * gaugeProfile x * gradW x i) (x i) := by
  have hi := ((hasDerivAt_id (x i)).pow 2).const_mul (-Real.pi)
  have h := hi.exp
  fin_cases i <;>
    simp [gaugeProfile, gradW, Fin.prod_univ_three, Function.update] at h ⊢ <;>
    first
    | convert (((h.mul_const _).mul_const _).pow 2) using 1 <;> ring
    | convert (((h.const_mul _).mul_const _).pow 2) using 1 <;> ring
    | convert ((h.const_mul _).pow 2) using 1; ring

/-- Signed colour bracket of the two actual Gaussian smearings at any field value. -/
theorem gaussian_tangent_lie_bracket (g : ℝ) (x : Fin 3 → ℝ) (i : Fin 3) (z : Fin 3 → ℝ) :
    let w := gaugeProfile x
    let d := gradW x i
    (g * w) • (affineSmearing g w d ax1 z ⨯₃ ax2) -
        (g * w) • (affineSmearing g w d ax2 z ⨯₃ ax1) =
      (g ^ 2 * w ^ 2) • (z ⨯₃ ax3) +
        (g * deriv (fun s => gaugeProfile (Function.update x i s) ^ 2) (x i)) • ax3 := by
  dsimp only
  rw [(hasDerivAt_gaugeProfile_sq_update x i).deriv]
  ext j
  fin_cases j <;> simp [affineSmearing, ax1, ax2, ax3, cross_apply] <;> ring

/-- The spatial gradient of the product profile, evaluated in the bracket above. -/
noncomputable def bracketGradient (x : Fin 3 → ℝ) (i : Fin 3) : ℝ :=
  deriv (fun s => gaugeProfile (Function.update x i s) ^ 2) (x i)

private theorem bracketGradient_apply (x : Fin 3 → ℝ) (i : Fin 3) :
    bracketGradient x i = 2 * gaugeProfile x * gradW x i :=
  (hasDerivAt_gaugeProfile_sq_update x i).deriv

/-- Both transverse outputs kill the signed gradient pointwise. -/
theorem transverse_bracketGradient (x : Fin 3 → ℝ) :
    (∑ i, transU x i * bracketGradient x i) = 0 ∧
    (∑ i, transV x i * bracketGradient x i) = 0 := by
  constructor <;> simp [bracketGradient_apply, Fin.sum_univ_three, transU, transV, gradW] <;> ring

private theorem gradW_sq (x : Fin 3 → ℝ) : ∑ i, (gradW x i)^2 = gradProfileSq x := by
  unfold gradProfileSq
  apply Finset.sum_congr rfl
  intro i _
  simp [gradW]

/-- Signed coefficient of the bracket gradient along the retained longitudinal mode. -/
theorem longitudinal_bracketGradient :
    (∫ x, ∑ i, gradW x i * bracketGradient x i) / gradProfileMass 0 =
      (8 / 9 : ℝ) * Real.sqrt (2 / 3) := by
  have h (x : Fin 3 → ℝ) : ∑ i, gradW x i * bracketGradient x i =
      2 * (gaugeProfile x ^ 1 * gradProfileSq x) := by
    rw [← gradW_sq, ← mul_assoc, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [bracketGradient_apply]
    ring
  simp_rw [h]
  rw [integral_const_mul]
  change 2 * gradProfileMass 1 / gradProfileMass 0 = _
  rw [mul_div_assoc, ← longitudinalA, longitudinalA_eq]
  ring

private theorem integrable_gradMoment (n : ℕ) (hn : gradProfileMass n ≠ 0) :
    Integrable (fun x => gaugeProfile x ^ n * gradProfileSq x) := by
  by_contra h
  exact hn (integral_undef h)

/-- Exact squared L² loss per unit longitudinal mass for every coefficient c. -/
theorem longitudinal_bracketGradient_error (c : ℝ) :
    (∫ x, ∑ i, (bracketGradient x i - c * gradW x i)^2) / gradProfileMass 0 =
      4 * (longitudinalB - longitudinalA^2) + (c - 2 * longitudinalA)^2 := by
  have h0 : gradProfileMass 0 ≠ 0 := by rw [gradProfileMass_zero]; positivity
  have h₀ := integrable_gradMoment 0 h0
  have h₁ := integrable_gradMoment 1 (by rw [gradProfileMass_one]; positivity)
  have h₂ := integrable_gradMoment 2 (by rw [gradProfileMass_two]; positivity)
  have expand (x : Fin 3 → ℝ) : ∑ i, (bracketGradient x i - c * gradW x i)^2 =
      4 * (gaugeProfile x^2 * gradProfileSq x) -
      (4*c) * (gaugeProfile x^1 * gradProfileSq x) +
      c^2 * (gaugeProfile x^0 * gradProfileSq x) := by
    simp only [← gradW_sq, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [bracketGradient_apply]
    ring
  simp_rw [expand]
  have hs : Integrable (fun x => 4 * (gaugeProfile x^2 * gradProfileSq x) -
      (4*c) * (gaugeProfile x^1 * gradProfileSq x)) := (h₂.const_mul 4).sub (h₁.const_mul (4*c))
  rw [integral_add hs (h₀.const_mul (c^2)),
    integral_sub (h₂.const_mul 4) (h₁.const_mul (4*c))]
  simp only [integral_const_mul]
  change (4 * gradProfileMass 2 - 4*c * gradProfileMass 1 + c^2 * gradProfileMass 0) /
    gradProfileMass 0 = _
  unfold longitudinalA longitudinalB
  field_simp
  ring

/-- The longitudinal translation belongs to the spatial field Hilbert space. -/
theorem gradW_memLp : MemLp (fun x => WithLp.toLp 2 (gradW x)) 2 volume := by
  have hm : AEStronglyMeasurable (fun x => WithLp.toLp 2 (gradW x)) volume := by
    apply Continuous.aestronglyMeasurable
    unfold gradW gaugeProfile
    fun_prop
  rw [memLp_two_iff_integrable_sq_norm hm]
  have h₀ := integrable_gradMoment 0 (by rw [gradProfileMass_zero]; positivity)
  simpa [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, gradW_sq] using h₀

/-- Exact spatial refinement for the actual Gaussian translations and colour rotations.
The same finite space works simultaneously for all three-colour fields over the trial U. -/
theorem gaussian_colourBracket_finite_refinement (U : Submodule ℝ SpatialL2)
    [FiniteDimensional ℝ U] (g : ℝ) :
    let W := g • gaussianMultiplier
    let d := gradW_memLp.toLp (fun x => WithLp.toLp 2 (gradW x))
    ∃ K : Submodule ℝ SpatialL2, U ≤ K ∧ FiniteDimensional ℝ K ∧
      Module.finrank ℝ K ≤ 3 * Module.finrank ℝ U + 2 ∧
      ∀ (J : Submodule ℝ SpatialL2) [J.HasOrthogonalProjection], K ≤ J →
        ∀ z : Fin 3 → SpatialL2, (∀ i, z i ∈ U) →
          colourBracket (J.starProjection.comp W) (J.starProjection d) z = colourBracket W d z := by
  intro W d
  exact ⟨bracketSpan U W d, le_trans le_sup_left le_sup_left, inferInstance,
    finrank_bracketSpan U W d, fun J _ hJ z hz => colourBracket_exact_on_enrichment U J W d hJ z hz⟩

end BookProof.YangMillsMagneticPacket
