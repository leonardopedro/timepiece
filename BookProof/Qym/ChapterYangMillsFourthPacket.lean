import BookProof.Qym.ChapterYangMillsWeightedSpectator

/-! # An independent first-colour packet in the full Gauss metric

The extra connection can change the angular infimum. Its own velocity is horizontal if its
spatial profile is divergence-free and pointwise orthogonal to the inner spatial stream.
-/

namespace BookProof.YangMillsGaussDilation

open MeasureTheory LineDeriv
open scoped SchwartzMap ContDiff Matrix Topology

noncomputable section

def firstPacket (Z : Fin 3 → Profile) (i : Fin 3) : Gauge := ![Z i, 0, 0]

def fourStream (Z : Fin 3 → Profile) (s t R b : ℝ) : Field :=
  streamChart s t R + b • firstPacket Z

/-- Spatial conditions on the new packet. Orthogonality to the outer packet is integrated. -/
structure IndependentStream (Z : Fin 3 → Profile) : Prop where
  divFree : DivergenceFree (firstPacket Z)
  innerPerp : ∀ x : Space, ∑ i, Z i x * streamField testStream i 1 x = 0
  outerPerp : fieldPair (firstPacket Z) (streamChart 1 0 0) = 0
  mass_pos : 0 < fieldMass (firstPacket Z)

private theorem pair_add_left (U V W : Field) :
    fieldPair (U+V) W = fieldPair U W + fieldPair V W := by
  have he : U+V-V = U := add_sub_cancel_right _ _
  have h := fieldPair_sub_left (U+V) V W
  rw [he] at h
  linarith

private theorem pair_comm (U V : Field) : fieldPair U V = fieldPair V U := by
  simp only [fieldPair_eq_integral]
  congr 1
  funext x
  simp_rw [mul_comm (U _ _ x) (V _ _ x)]

theorem IndependentStream.pair_velocity {Z : Fin 3 → Profile} (hZ : IndependentStream Z)
    (u v w : ℝ) : fieldPair (firstPacket Z) (streamChart u v w) = 0 := by
  have he : fieldPair (firstPacket Z) (streamChart u v w) =
      u * fieldPair (firstPacket Z) (streamChart 1 0 0) := by
    simp only [fieldPair_eq_integral, ← integral_const_mul]
    apply integral_congr_ae (ae_of_all _ fun x => ?_)
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp [Fin.sum_univ_three, firstPacket, streamChart, Matrix.cons_val]
    ring
  rw [he, hZ.outerPerp, mul_zero]

/-- The extra velocity pairs to zero with every local Gauss tangent at the enlarged connection. -/
theorem IndependentStream.pair_gauss {Z : Fin 3 → Profile} (hZ : IndependentStream Z)
    (g s t R b : ℝ) (η : Gauge) :
    fieldPair (firstPacket Z) (gauss g (fourStream Z s t R b) η) = 0 := by
  apply fieldPair_gauss_zero _ _ _ _ hZ.divFree
  intro x
  have he (i : Fin 3) : (∑ a, firstPacket Z i a x * bracket (fourStream Z s t R b i) η a x) =
      (t*η 2 x-R*η 1 x) * (Z i x * streamField testStream i 1 x) := by
    simp [firstPacket, fourStream, streamChart, bracket_apply, cross_apply, Fin.sum_univ_three,
      Matrix.cons_val]
    ring
  simp only [he, ← Finset.mul_sum, hZ.innerPerp, mul_zero]

/-- All three old velocities detect the same gauge pairing after adding the packet. -/
theorem IndependentStream.pair_original {Z : Fin 3 → Profile} (hZ : IndependentStream Z)
    (g s t R b u v w : ℝ) (η : Gauge) :
    fieldPair (streamChart u v w) (gauss g (fourStream Z s t R b) η) =
      fieldPair (streamChart u v w) (gauss g (streamChart s t R) η) := by
  simp only [fieldPair_gauss_of_divFree _ _ _ _ (streamChart_divFree u v w), fieldPair_eq_integral]
  congr 1
  apply integral_congr_ae (ae_of_all _ fun x => ?_)
  let C := b*(w*η 1 x-v*η 2 x)
  have he (i : Fin 3) : (∑ a, streamChart u v w i a x * bracket (fourStream Z s t R b i) η a x) =
      (∑ a, streamChart u v w i a x * bracket (streamChart s t R i) η a x) +
        C*(Z i x * streamField testStream i 1 x) := by
    simp [C, fourStream, firstPacket, streamChart, Fin.sum_univ_three, bracket_apply, cross_apply,
      Matrix.cons_val]
    ring
  simp only [he, Finset.sum_add_distrib, ← Finset.mul_sum, hZ.innerPerp, mul_zero, add_zero]

theorem IndependentStream.mass {Z : Fin 3 → Profile} (hZ : IndependentStream Z)
    (u v w q : ℝ) : fieldMass (fourStream Z u v w q) =
      fieldMass (streamChart u v w) + q^2 * fieldMass (firstPacket Z) := by
  let V := streamChart u v w
  let P := firstPacket Z
  change fieldMass (V + q • P) = _
  rw [show V + q • P = V - (-q) • P by simp]
  rw [fieldMass_sub, fieldMass_smul, pair_comm V, fieldPair_smul_left, hZ.pair_velocity]
  ring

/-- Exact squared horizontal length of every four-coordinate velocity. Only the angular
infimum in this formula is taken at the new connection. -/
theorem IndependentStream.horizontal {Z : Fin 3 → Profile} (hZ : IndependentStream Z)
    (g s t R b u v w q : ℝ) :
    let A := fourStream Z s t R b
    let W := streamChart 0 R (-t)
    let θ := (R*v-t*w)/(R^2+t^2)
    horizontalSq g A (fourStream Z u v w q) = fieldMass (streamChart u v w) +
      θ^2*(horizontalSq g A W - fieldMass W) + q^2*fieldMass (firstPacket Z) := by
  intro A W θ
  have hp (η : Gauge) : fieldPair (fourStream Z u v w q) (gauss g A η) =
      θ * fieldPair W (gauss g A η) := by
    unfold fourStream
    rw [pair_add_left, fieldPair_smul_left, hZ.pair_gauss, mul_zero, add_zero,
      hZ.pair_original, streamChart_pair_ratio, hZ.pair_original]
  rw [horizontalSq_of_pair_ratio _ _ _ _ _ hp, hZ.mass]
  ring

/-- The Gram matrix has the new mass as a fourth diagonal entry. -/
def fourStreamGram (S M t R h N : ℝ) : Matrix (Fin 3 ⊕ Fin 1) (Fin 3 ⊕ Fin 1) ℝ :=
  Matrix.fromBlocks (streamAngularGram S M t R h) 0 0 (fun _ _ => N)

theorem fourStreamGram_det (S M t R h N : ℝ) :
    (fourStreamGram S M t R h N).det = (streamAngularGram S M t R h).det * N := by
  rw [fourStreamGram, Matrix.det_fromBlocks_zero₂₁, Matrix.det_fin_one]

/-- The diagonal block matrix represents the Gauss infimum on all four velocities. -/
theorem IndependentStream.metric {Z : Fin 3 → Profile} (hZ : IndependentStream Z)
    (g s t R b : ℝ) (p : Fin 3 ⊕ Fin 1 → ℝ) :
    let A := fourStream Z s t R b
    let h := horizontalSq g A (streamChart 0 R (-t))
    let S := fieldMass (colourPart 0 (streamField outerStream))
    let M := fieldMass (colourPart 1 (streamField testStream))
    horizontalSq g A (fourStream Z (p (.inl 0)) (p (.inl 1)) (p (.inl 2)) (p (.inr 0))) =
      p ⬝ᵥ (fourStreamGram S M t R h (fieldMass (firstPacket Z))).mulVec p := by
  intro A h S M
  rw [hZ.horizontal, streamChart_mass, streamChart_mass]
  change _ + _ * (h - _) + _ = _
  simp [fourStreamGram, streamAngularGram, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
    Fin.sum_univ_three, Matrix.cons_val, div_eq_mul_inv, S, M]
  rw [← inv_pow]
  ring

private theorem fourStream_first (Z : Fin 3 → Profile) (g s t R b : ℝ) (η : Gauge) (i : Fin 3) :
    gauss g (fourStream Z s t R b) η i 0 = gauss g (streamChart s t R) η i 0 := by
  ext x
  simp [gauss, fourStream, streamChart, firstPacket, bracket_apply, cross_apply, Matrix.cons_val]

private theorem fourStream_rotation (Z : Fin 3 → Profile) (g s t R b q : ℝ) :
    gauss g (fourStream Z s t R b) (q • streamRotation) =
      gauss g (streamChart s t R) (q • streamRotation) := by
  funext i a
  ext x
  fin_cases a <;> simp [gauss, fourStream, streamChart, firstPacket, streamRotation, bracket_apply,
    cross_apply, Matrix.cons_val]

/-- The trace capacity and the one-generator upper test both survive the added connection. -/
theorem IndependentStream.angular_bounds {Z : Fin 3 → Profile} (hZ : IndependentStream Z)
    (g s t R b : ℝ) :
    let M := fieldMass (colourPart 1 (streamField testStream))
    let J := fieldMass streamTranslation
    let K := streamTraceCapacity
    let d := R^2+t^2
    let h := horizontalSq g (fourStream Z s t R b) (streamChart 0 R (-t))
    M*d*K/(K+M*g^2*d) ≤ h ∧ h ≤ M*d*J/(J+M*g^2*d) := by
  apply streamAngular_bounds_at _ g s t R _ streamTraceCapacity_pos
  · intro η
    have hp := (hZ.pair_original g s t R b 0 R (-t) η).trans (streamChart_angular_pair g s t R η)
    have hc := streamAngular_cost_split_at _ g t R η hp
    simp only [fourStream_first] at hc
    exact (add_le_add_right (streamFirstEnergy_controls_mean g s t R η) _).trans hc
  · intro q
    simp only [tangentCost, fourStream_rotation]

theorem IndependentStream.volume_bounds {Z : Fin 3 → Profile} (hZ : IndependentStream Z)
    (g s t R b : ℝ) :
    let S := fieldMass (colourPart 0 (streamField outerStream))
    let M := fieldMass (colourPart 1 (streamField testStream))
    let J := fieldMass streamTranslation
    let N := fieldMass (firstPacket Z)
    let h := horizontalSq g (fourStream Z s t R b) (streamChart 0 R (-t))
    let vol := Real.sqrt (fourStreamGram S M t R h N).det
    let refVol := Real.sqrt (streamRotationGram S M J g t R).det * Real.sqrt N
    Real.sqrt (streamTraceCapacity/J) * refVol ≤ vol ∧ vol ≤ refVol := by
  intro S M J N h vol refVol
  obtain ⟨hl, hu⟩ := streamAngular_density_bounds g t R _ h streamTraceCapacity_pos
    (min_le_left _ _) (hZ.angular_bounds g s t R b)
  dsimp only [vol, refVol]
  rw [fourStreamGram_det, Real.sqrt_mul' _ hZ.mass_pos.le, ← mul_assoc]
  exact ⟨mul_le_mul_of_nonneg_right hl (Real.sqrt_nonneg _),
    mul_le_mul_of_nonneg_right hu (Real.sqrt_nonneg _)⟩

/-- The inverse of the actual four-coordinate Gram controls all four ambient derivatives. -/
theorem IndependentStream.cotangent {Z : Fin 3 → Profile} (hZ : IndependentStream Z)
    (g s t R b : ℝ) (p : Fin 3 ⊕ Fin 1 → ℝ) :
    let S := fieldMass (colourPart 0 (streamField outerStream))
    let M := fieldMass (colourPart 1 (streamField testStream))
    let N := fieldMass (firstPacket Z)
    let h := horizontalSq g (fourStream Z s t R b) (streamChart 0 R (-t))
    (p (.inl 0))^2/S + ((p (.inl 1))^2+(p (.inl 2))^2)/M + (p (.inr 0))^2/N ≤
      p ⬝ᵥ ((fourStreamGram S M t R h N)⁻¹.mulVec p) := by
  intro S M N h
  let d := R^2+t^2
  let G := streamAngularGram S M t R h
  have hS : 0 < S := nestedStreamPlane_masses_pos.1
  have hM : 0 < M := nestedStreamPlane_masses_pos.2
  have hN : 0 < N := hZ.mass_pos
  have hd : 0 ≤ d := by dsimp [d]; positivity
  have lo : M*d*streamTraceCapacity/(streamTraceCapacity+M*g^2*d) ≤ h :=
    (hZ.angular_bounds g s t R b).1
  have hden : 0 < streamTraceCapacity+M*g^2*d :=
    add_pos_of_pos_of_nonneg streamTraceCapacity_pos (by positivity)
  have hh : 0 ≤ h := (div_nonneg (mul_nonneg (mul_nonneg hM.le hd) streamTraceCapacity_pos.le)
    hden.le).trans lo
  have hp (hd' : 0 < d) : 0 < h :=
    (div_pos (mul_pos (mul_pos hM hd') streamTraceCapacity_pos) hden).trans_le lo
  have hu : h ≤ M*d := by
    simpa [streamChart_mass, h, M, d] using
      horizontalSq_le_fieldMass g (fourStream Z s t R b) (streamChart 0 R (-t))
  have hg : IsUnit G.det := by
    apply isUnit_iff_ne_zero.mpr
    rw [show G.det = _ from streamAngularGram_det S M t R h]
    split_ifs with hz
    · positivity
    · have hd' : 0 < d := lt_of_le_of_ne hd (Ne.symm hz)
      exact (div_pos (mul_pos (mul_pos hS hM) (hp hd')) hd').ne'
  let C : Matrix (Fin 1) (Fin 1) ℝ := fun _ _ => N
  let D : Matrix (Fin 1) (Fin 1) ℝ := fun _ _ => N⁻¹
  let B : Matrix (Fin 3 ⊕ Fin 1) (Fin 3 ⊕ Fin 1) ℝ := Matrix.fromBlocks G⁻¹ 0 0 D
  have hNinv : C * D = 1 := by
    ext i j
    fin_cases i
    fin_cases j
    simp [C, D, Matrix.mul_apply, hN.ne']
  have hi : fourStreamGram S M t R h N * B = 1 := by
    change Matrix.fromBlocks G 0 0 C * Matrix.fromBlocks G⁻¹ 0 0 D = _
    simp [Matrix.fromBlocks_multiply, G.mul_nonsing_inv hg, hNinv]
  rw [Matrix.inv_eq_right_inv hi]
  have hb := streamAngularGram_cotangent_lower S M t R h hS hM hh hu hp (p ∘ Sum.inl)
  refine (add_le_add_left hb ((p (.inr 0))^2/N)).trans_eq ?_
  simp [B, D, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  ring

/-- Four-amplitude induced volume on the fibre with the last two amplitudes frozen. -/
def fourStreamVolume (Z : Fin 3 → Profile) (g R b : ℝ) (p : Plane) : ℝ :=
  let S := fieldMass (colourPart 0 (streamField outerStream))
  let M := fieldMass (colourPart 1 (streamField testStream))
  let h := horizontalSq g (fourStream Z p.1 p.2 R b) (streamChart 0 R (-p.2))
  Real.sqrt (fourStreamGram S M p.2 R h (fieldMass (firstPacket Z))).det

theorem IndependentStream.volume_measurable {Z : Fin 3 → Profile} (hZ : IndependentStream Z)
    (g R b : ℝ) : Measurable (fourStreamVolume Z g R b) := by
  unfold fourStreamVolume
  simp only [fourStreamGram_det, Real.sqrt_mul' _ hZ.mass_pos.le]
  exact (streamAngularVolume_measurable _ _ _ _ _ ((continuous_streamChart R).add
    (continuous_const (y := b • firstPacket Z)))).mul measurable_const

/-- A single energy constant works across the entire packet class and all frozen
amplitudes. The measure includes the fourth velocity before conditioning. -/
theorem fourStream_conditional_floor {g : ℝ} (hg : g ≠ 0) :
    let S := fieldMass (colourPart 0 (streamField outerStream))
    let M := fieldMass (colourPart 1 (streamField testStream))
    ∃ e : ℝ, 0 < e ∧ ∀ (Z : Fin 3 → Profile), IndependentStream Z →
      ∀ (R b : ℝ) (ψ : Plane → ℂ), ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
        e * (∫ p, fourStreamVolume Z g R b p * Complex.normSq (ψ p)) ≤
          ∫ p, fourStreamVolume Z g R b p *
            ((2*S)⁻¹ * Complex.normSq (complexPlaneDeriv (1,0) ψ p) +
             (2*M)⁻¹ * Complex.normSq (complexPlaneDeriv (0,1) ψ p) +
             magnetic g (fourStream Z p.1 p.2 R b) * Complex.normSq (ψ p)) := by
  intro S M
  obtain ⟨e, he, hf⟩ := stream_comparable_background_floor hg
  refine ⟨e, he, fun Z hZ R b ψ hψ hs => ?_⟩
  have heq (p : Plane) : fourStream Z p.1 p.2 R b =
      (b • firstPacket Z + R • frozenStreamColour) + p.1 • colourPart 0 (streamField outerStream) +
      p.2 • colourPart 1 (streamField testStream) := by
    rw [fourStream, streamChart_eq_plane]
    abel
  simp_rw [heq]
  exact hf _ R _ _ (Real.sqrt_pos.2 hZ.mass_pos) (hZ.volume_measurable g R b)
    (fun p => hZ.volume_bounds g p.1 p.2 R b) ψ hψ hs

/-- A compact curl inside the common support of the two original spatial streams. -/
def transverseCoreStream : Profile :=
  let b : ContDiffBump (0 : Space) := ⟨1/4, 1/2, by norm_num, by norm_num⟩
  let f : Space → ℝ := fun x => b x * x 0
  have hc : HasCompactSupport f := b.hasCompactSupport.mul_right
  hc.toSchwartzMap (b.contDiff.mul (contDiff_apply ℝ ℝ 0))

def transverseCorePacket (i : Fin 3) : Profile := streamField transverseCoreStream i 0

private theorem core_stream_out {x : Space} (hx : 1 / 2 < ‖x‖) :
    (transverseCoreStream : Space → ℝ) =ᶠ[nhds x] fun _ => 0 := by
  let b : ContDiffBump (0 : Space) := ⟨1/4, 1/2, by norm_num, by norm_num⟩
  filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hx] with y hy
  change b y * y 0 = 0
  rw [b.zero_of_le_dist (by simpa [b] using hy.le), zero_mul]

private theorem core_deriv_out {x : Space} (hx : 1 / 2 < ‖x‖) (i : Fin 3) :
    (∂_{axis i} transverseCoreStream) x = 0 := by
  rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, (core_stream_out hx).fderiv_eq]
  simp

private theorem test_deriv_on_ball {x : Space} (hx : ‖x‖ < 1) (i : Fin 3) :
    (∂_{axis i} testStream) x = axis i 1 := by
  let b : ContDiffBump (0 : Space) := ⟨1, 2, one_pos, by norm_num⟩
  let p : Space →L[ℝ] ℝ := ContinuousLinearMap.proj 1
  have he : (testStream : Space → ℝ) =ᶠ[nhds x] p := by
    filter_upwards [b.eventuallyEq_one_of_mem_ball (by simpa [b, Metric.mem_ball] using hx)]
      with y hy
    change b y * y 1 = y 1
    rw [show b y = 1 from hy, one_mul]
  rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, he.fderiv_eq, p.fderiv]
  rfl

theorem transverseCorePacket_origin : transverseCorePacket 1 0 = -1 := by
  let b : ContDiffBump (0 : Space) := ⟨1/4, 1/2, by norm_num, by norm_num⟩
  let p : Space →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  have he : (transverseCoreStream : Space → ℝ) =ᶠ[nhds 0] p := by
    filter_upwards [b.eventuallyEq_one] with y hy
    change b y * y 0 = y 0
    rw [show b y = 1 from hy, one_mul]
  change -((∂_{axis 0} transverseCoreStream) 0) = -1
  rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, he.fderiv_eq, p.fderiv]
  rfl

theorem transverseCorePacket_independent : IndependentStream transverseCorePacket := by
  have hdiv : firstPacket transverseCorePacket =
      colourPart 0 (streamField transverseCoreStream) := by
    funext i a
    fin_cases a <;> rfl
  constructor
  · rw [hdiv]
    exact colourPart_divergenceFree 0 (streamField_divergenceFree _)
  · intro x
    by_cases hx : ‖x‖ < 1
    · simp [transverseCorePacket, streamField, Fin.sum_univ_three, Matrix.cons_val,
        test_deriv_on_ball hx]
      simp [axis]
    · simp [transverseCorePacket, streamField, Fin.sum_univ_three, Matrix.cons_val,
        core_deriv_out (x := x) (by linarith : 1 / 2 < ‖x‖)]
  · rw [fieldPair_eq_integral]
    have he (x : Space) : (∑ i, ∑ a, firstPacket transverseCorePacket i a x *
        streamChart 1 0 0 i a x) = streamCutoff x * (∂_{axis 1} transverseCoreStream) x := by
      by_cases hx : ‖x‖ < 1
      · simp [transverseCorePacket, firstPacket, streamChart, streamField, Fin.sum_univ_three,
          Matrix.cons_val, outerStream_deriv (x := x) (by linarith : ‖x‖ < 3),
          streamCutoff_plateau x (by linarith)]
        simp [axis]
      · simp [transverseCorePacket, firstPacket, streamChart, streamField, Fin.sum_univ_three,
          Matrix.cons_val, core_deriv_out (x := x) (by linarith : 1 / 2 < ‖x‖)]
    simp_rw [he]
    rw [SchwartzMap.integral_mul_lineDerivOp_right_eq_neg_left]
    have hz (x : Space) : (∂_{axis 1} streamCutoff) x * transverseCoreStream x = 0 := by
      by_cases hx : ‖x‖ < 3
      · have hc : (streamCutoff : Space → ℝ) =ᶠ[nhds x] fun _ => 1 := by
          filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hx] with y hy
          exact streamCutoff_plateau y hy
        rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, hc.fderiv_eq]
        simp
      · rw [(core_stream_out (x := x) (by linarith)).eq_of_nhds]
        simp
    simp [hz]
  · apply fieldMass_pos_of_component _ 1 0 0
    change transverseCorePacket 1 0 ≠ 0
    rw [transverseCorePacket_origin]
    norm_num

/-- Without pointwise orthogonality the rotation pairing has two spatial weights.
The three scalar coefficients are the components of the cross product of the
velocity and background triples. -/
theorem fourStream_rotation_pair (Z : Fin 3 → Profile) (hdiv : DivergenceFree (firstPacket Z))
    (g s t R b u v w q : ℝ) (η : Gauge) :
    fieldPair (fourStream Z u v w q) (gauss g (fourStream Z s t R b) η) =
      g * ∫ x, ((v*R-w*t)*η 0 x)*streamWeight x +
        ((w*b-q*R)*η 1 x+(q*t-v*b)*η 2 x) * (∑ i, Z i x * streamField testStream i 1 x) := by
  have hv : DivergenceFree (fourStream Z u v w q) := by
    intro a
    simp only [fourStream, Pi.add_apply, Pi.smul_apply, lineDerivOp_add, lineDerivOp_smul,
      Finset.sum_add_distrib, ← Finset.smul_sum, hdiv a, streamChart_divFree u v w a,
      smul_zero, zero_add]
  rw [fieldPair_gauss_of_divFree _ _ _ _ hv, fieldPair_eq_integral]
  congr 1
  apply integral_congr_ae (ae_of_all _ fun x => ?_)
  let X i := streamField outerStream i 0 x
  let Y i := streamField testStream i 1 x
  let F := (v*R-w*t)*η 0 x
  let H := (w*b-q*R)*η 1 x+(q*t-v*b)*η 2 x
  let C := (w*s-u*R)*η 1 x+(u*t-v*s)*η 2 x
  have he (i : Fin 3) : (∑ a, fourStream Z u v w q i a x *
      bracket (fourStream Z s t R b i) η a x) = F*(Y i)^2 + H*(Z i x*Y i) + C*(X i*Y i) := by
    simp [fourStream, firstPacket, streamChart, Fin.sum_univ_three, Matrix.cons_val, bracket_apply,
      cross_apply, F, H, C, X, Y]
    ring
  simp only [he, Finset.sum_add_distrib, ← Finset.mul_sum,
    show ∑ i, X i*Y i = 0 from streamSpatial_pair_zero x, mul_zero, add_zero]
  rfl

/-- A compact colour rotation produces the angular velocity g times the cross product
of the aligned background and rotation amplitudes, up to its cutoff gradient. -/
theorem alignedStream_rotation_upper (g b t R j k l : ℝ) :
    let Z := fun i => streamField testStream i 1
    let A := fourStream Z 0 t R b
    let V := fourStream Z 0 (g*(R*j-b*l)) (g*(b*k-t*j)) (g*(t*l-R*k))
    horizontalSq g A V ≤ fieldMass streamTranslation * (j^2+k^2+l^2) := by
  intro Z A V
  let η : Gauge := ![j • streamCutoff, k • streamCutoff, l • streamCutoff]
  have hr (i : Fin 3) (a : Fin 3) : V i a - gauss g A η i a =
      (![-j • (∂_{axis i} streamCutoff), -k • (∂_{axis i} streamCutoff),
         -l • (∂_{axis i} streamCutoff)] : Gauge) a := by
    ext x
    have hc := streamCutoff_mul i x
    fin_cases a <;> simp [η, A, V, Z, gauss, fourStream, firstPacket, streamChart, bracket_apply,
      cross_apply, Matrix.cons_val, lineDerivOp_smul]
    · linear_combination -(g*(t*l-R*k))*hc
    · linear_combination -(g*(R*j-b*l))*hc
    · linear_combination -(g*(b*k-t*j))*hc
  have hn (θ : Gauge) : 0 ≤ tangentCost g A V θ := Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _
  apply ciInf_le_of_le ⟨0, Set.forall_mem_range.mpr hn⟩ η
  unfold tangentCost
  simp only [hr]
  have hs (r : ℝ) (f : Profile) : mass (r • f) = r^2 * mass f := by
    simp [mass, mul_pow, integral_const_mul]
  have hz : mass 0 = 0 := by simp [mass]
  have hneg (f : Profile) : mass (-f) = mass f := by simp [mass]
  apply le_of_eq
  simp [hneg, fieldMass, streamTranslation, streamRotation, Fin.sum_univ_three,
    Matrix.cons_val, hs, hz]
  ring

/-- Two collapsing angular directions as the frozen first-colour amplitude grows. -/
theorem alignedStream_angular_upper (g b : ℝ) (hgb : g * b ≠ 0) (v w : ℝ) :
    let Z := fun i => streamField testStream i 1
    horizontalSq g (fourStream Z 0 0 0 b) (streamChart 0 v w) ≤
      fieldMass streamTranslation * ((v^2+w^2)/(g*b)^2) := by
  have h := alignedStream_rotation_upper g b 0 0 0 (w/(g*b)) (-v/(g*b))
  have hv : g*(0*0 - b*(-v/(g*b))) = v := by
    rw [show (0:ℝ)*0 - b*(-v/(g*b)) = b*(v/(g*b)) by ring, ← mul_assoc, ← mul_div_assoc]
    exact mul_div_cancel_left₀ v hgb
  have hw : g*(b*(w/(g*b)) - 0*0) = w := by
    rw [show b*(w/(g*b)) - (0:ℝ)*0 = b*(w/(g*b)) by ring, ← mul_assoc, ← mul_div_assoc]
    exact mul_div_cancel_left₀ w hgb
  have h0 : g*(0*(-v/(g*b)) - 0*(w/(g*b))) = 0 := by ring
  rw [hv, hw, h0] at h
  rw [show fieldMass streamTranslation * ((0:ℝ)^2 + (w/(g*b))^2 + (-v/(g*b))^2) =
      fieldMass streamTranslation * ((v^2+w^2)/(g*b)^2) by
    congr 1
    rw [show (0:ℝ)^2 + (w/(g*b))^2 + (-v/(g*b))^2 = (v^2+w^2)/(g*b)^2 by
      field_simp
      ring]] at h
  simpa [fourStream] using h

/-- Both transverse angular lengths collapse along a single conditioned fibre with b=R=0. -/
theorem alignedStream_fibre_angular_upper (g t : ℝ) (hgt : g * t ≠ 0) (q w : ℝ) :
    let Z := fun i => streamField testStream i 1
    horizontalSq g (fourStream Z 0 t 0 0) (fourStream Z 0 0 w q) ≤
      fieldMass streamTranslation * ((q^2+w^2)/(g*t)^2) := by
  have h := alignedStream_rotation_upper g 0 t 0 (-w/(g*t)) 0 (q/(g*t))
  have h0v : g*(0*(-w/(g*t)) - 0*(q/(g*t))) = 0 := by ring
  have hw : g*(0*0 - t*(-w/(g*t))) = w := by
    rw [show (0:ℝ)*0 - t*(-w/(g*t)) = t*(w/(g*t)) by ring, ← mul_assoc, ← mul_div_assoc]
    exact mul_div_cancel_left₀ w hgt
  have hq : g*(t*(q/(g*t)) - 0*0) = q := by
    rw [show t*(q/(g*t)) - (0:ℝ)*0 = t*(q/(g*t)) by ring, ← mul_assoc, ← mul_div_assoc]
    exact mul_div_cancel_left₀ q hgt
  rw [h0v, hw, hq] at h
  rw [show fieldMass streamTranslation * ((-w/(g*t))^2 + (0:ℝ)^2 + (q/(g*t))^2) =
      fieldMass streamTranslation * ((q^2+w^2)/(g*t)^2) by
    congr 1
    rw [show (-w/(g*t))^2 + (0:ℝ)^2 + (q/(g*t))^2 = (q^2+w^2)/(g*t)^2 by
      field_simp
      ring]] at h
  simpa [fourStream] using h

end
end BookProof.YangMillsGaussDilation
