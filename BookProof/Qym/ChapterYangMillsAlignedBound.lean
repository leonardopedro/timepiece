import BookProof.Qym.ChapterYangMillsFourthPacket

/-! # Aligned-profile lower bound for the Gauss quotient

The aligned velocity `Y p` has first spatial component zero and is supported in the
radius-two ball, so the covariant trace estimate controls its weighted gauge mean.
Projecting the residual onto the three orthogonal test fields `Y T^j` then bounds the
horizontal quotient below by
`|p|² / (M^{-1/2} + 61 B |g| |a| / M)²`, uniformly in the outer amplitude `s`.
-/

namespace BookProof.YangMillsGaussDilation

open MeasureTheory LineDeriv
open scoped SchwartzMap Matrix Topology

noncomputable section

/-- The aligned spatial profile: the inner stream's colour-one profiles. -/
def alignedProfile : Fin 3 → Profile := fun i => streamField testStream i 1

/-- The aligned velocity `Y p`: colour `a` carries the spatial profile `p a · Y`. -/
def alignedVelocity (p : Fin 3 → ℝ) : Field := fun i a => p a • alignedProfile i

/-- The three orthogonal test fields `Y T^j`. -/
def alignedTest (j : Fin 3) : Field := fun i a => if a = j then alignedProfile i else 0

theorem alignedProfile_zero : alignedProfile 0 = 0 := rfl

private theorem testStream_deriv_eq_zero {x : Space} (hx : 2 < ‖x‖) (i : Fin 3) :
    (∂_{axis i} testStream) x = 0 := by
  let b : ContDiffBump (0 : Space) := ⟨1, 2, one_pos, by norm_num⟩
  have he : (testStream : Space → ℝ) =ᶠ[nhds x] fun _ => 0 := by
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hx] with z hz
    change b z * z 1 = 0
    rw [b.zero_of_le_dist (by simpa [b] using hz.le), zero_mul]
  rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, he.fderiv_eq]
  simp

theorem alignedProfile_apply_out {x : Space} (hx : 2 < x 0) (i : Fin 3) :
    alignedProfile i x = 0 := by
  have hn : 2 < ‖x‖ := hx.trans_le ((le_abs_self _).trans (norm_le_pi_norm x 0))
  fin_cases i <;> simp [alignedProfile, streamField, Matrix.cons_val,
    testStream_deriv_eq_zero hn]

theorem alignedTest_self (j : Fin 3) :
    fieldMass (alignedTest j) = ∑ i, mass (alignedProfile i) := by
  unfold fieldMass alignedTest
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single j]
  · simp
  · intro a _ ha
    simp [ha, mass]
  · intro hj
    exact absurd (Finset.mem_univ j) hj

theorem fieldPair_alignedTest_self (j : Fin 3) :
    fieldPair (alignedTest j) (alignedTest j) = ∑ i, mass (alignedProfile i) :=
  (fieldPair_self _).trans (alignedTest_self j)

theorem fieldPair_alignedTest_ne {j k : Fin 3} (hjk : j ≠ k) :
    fieldPair (alignedTest j) (alignedTest k) = 0 := by
  apply fieldPair_zero_of_pointwise
  intro x
  apply Finset.sum_eq_zero
  intro i _
  apply Finset.sum_eq_zero
  intro a _
  by_cases haj : a = j
  · subst haj
    simp [alignedTest, hjk]
  · simp [alignedTest, haj]

theorem fieldPair_alignedVelocity_test (p : Fin 3 → ℝ) (j : Fin 3) :
    fieldPair (alignedVelocity p) (alignedTest j) = p j * ∑ i, mass (alignedProfile i) := by
  rw [fieldPair_eq_integral]
  have hinner (i : Fin 3) (x : Space) :
      ∑ a, (p a • alignedProfile i) x * (if a = j then alignedProfile i else 0) x
        = p j * (alignedProfile i x)^2 := by
    rw [Finset.sum_eq_single j]
    · simp only [SchwartzMap.smul_apply, smul_eq_mul, if_true]
      ring
    · intro b _ hb
      rw [if_neg hb, SchwartzMap.zero_apply]
      ring
    · intro hj
      exact absurd (Finset.mem_univ j) hj
  simp only [alignedVelocity, alignedTest]
  simp_rw [hinner]
  rw [integral_finset_sum Finset.univ
    (fun i _ => ((alignedProfile i).memLp 2).integrable_sq.const_mul _)]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_const_mul]
  rfl

def alignedMass : ℝ := ∑ i, mass (alignedProfile i)

theorem colourPart_one_mass :
    fieldMass (colourPart 1 (streamField testStream)) = alignedMass := by
  unfold fieldMass alignedMass
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single 1]
  · simp [colourPart, alignedProfile]
  · intro a _ ha
    simp [colourPart, ha, mass]
  · intro h
    exact absurd (Finset.mem_univ 1) h

theorem alignedMass_pos : 0 < alignedMass := by
  rw [← colourPart_one_mass]
  exact nestedStreamPlane_masses_pos.2

theorem alignedMass_eq_integral : alignedMass = ∫ x, streamWeight x := by
  simp only [alignedMass, mass]
  rw [← integral_finset_sum Finset.univ
    (fun i _ => ((alignedProfile i).memLp 2).integrable_sq)]
  congr 1

theorem streamMean_mul_alignedMass (j : Fin 3) (η : Gauge) :
    streamMean (η j) * alignedMass = ∫ x, η j x * streamWeight x := by
  have h : fieldMass (colourPart 1 (streamField testStream)) = alignedMass :=
    colourPart_one_mass
  unfold streamMean
  rw [h, div_mul_cancel₀ _ alignedMass_pos.ne']

def alignedAmplitude (b t R : ℝ) : Fin 3 → ℝ := ![b, t, R]

def alignedMean (η : Gauge) : Fin 3 → ℝ := fun j => streamMean (η j)

private def smulProfile (u v : Profile) : Profile :=
  SchwartzMap.pairing (ContinuousLinearMap.mul ℝ ℝ) u v

private theorem integrable_profile_mul (u v : Profile) :
    Integrable fun x => u x * v x :=
  (smulProfile u v).integrable

private theorem smulProfile_apply (u v : Profile) (x : Space) :
    smulProfile u v x = u x * v x := rfl

theorem integral_deriv_aligned (η : Gauge) (j : Fin 3) :
    ∫ x, ∑ i, (∂_{axis i} (η j)) x * alignedProfile i x = 0 := by
  have h (i : Fin 3) : ∫ x, (∂_{axis i} (η j)) x * alignedProfile i x =
      -∫ x, (η j) x * (∂_{axis i} (alignedProfile i)) x := by
    have hb := SchwartzMap.integral_mul_lineDerivOp_right_eq_neg_left (μ := volume) (η j)
      (alignedProfile i) (axis i)
    have h2 : -(∫ x, (η j) x * (∂_{axis i} (alignedProfile i)) x) =
        ∫ x, (∂_{axis i} (η j)) x * alignedProfile i x := by
      rw [hb, neg_neg]
    exact h2.symm
  rw [integral_finset_sum Finset.univ
    (fun i _ => integrable_profile_mul (∂_{axis i} (η j)) (alignedProfile i))]
  simp_rw [h]
  rw [Finset.sum_neg_distrib, neg_eq_zero]
  rw [← integral_finset_sum Finset.univ
    (fun i _ => integrable_profile_mul (η j) (∂_{axis i} (alignedProfile i)))]
  have hdiv (x : Space) : ∑ i, (∂_{axis i} (alignedProfile i)) x = 0 := by
    have h := congrArg (fun u : Profile => u x) (streamField_divergenceFree testStream 1)
    simpa [alignedProfile] using h
  calc
    ∫ x, ∑ i, (η j) x * (∂_{axis i} (alignedProfile i)) x
        = ∫ x, (η j) x * ∑ i, (∂_{axis i} (alignedProfile i)) x := by
          congr 1
          funext x
          rw [Finset.mul_sum]
    _ = 0 := by simp [hdiv]

theorem bracket_aligned_pointwise (s t R b : ℝ) (η : Gauge) (j : Fin 3) (x : Space) :
    ∑ i, bracket (fourStream alignedProfile s t R b i) η j x * alignedProfile i x =
      (alignedAmplitude b t R ⨯₃ (fun a => η a x)) j * streamWeight x := by
  fin_cases j
  · simp [bracket_apply, cross_apply, fourStream, streamChart, firstPacket, alignedProfile,
      streamWeight, alignedAmplitude, Fin.sum_univ_three, Matrix.cons_val]
    ring
  · simp [bracket_apply, cross_apply, fourStream, streamChart, firstPacket, alignedProfile,
      streamWeight, alignedAmplitude, Fin.sum_univ_three, Matrix.cons_val]
    have hpair := streamSpatial_pair_zero x
    rw [Fin.sum_univ_three] at hpair
    linear_combination (-s * (η 2) x) * hpair
  · simp [bracket_apply, cross_apply, fourStream, streamChart, firstPacket, alignedProfile,
      streamWeight, alignedAmplitude, Fin.sum_univ_three, Matrix.cons_val]
    have hpair := streamSpatial_pair_zero x
    rw [Fin.sum_univ_three] at hpair
    linear_combination (s * (η 1) x) * hpair

theorem integrable_mul_streamWeight (f : Profile) :
    Integrable fun x => f x * streamWeight x := by
  have h : (fun x => f x * streamWeight x) =
      fun x => ∑ i, f x * ((alignedProfile i) x * (alignedProfile i) x) := by
    funext x
    rw [streamWeight, Finset.mul_sum]
    simp [alignedProfile, sq]
  rw [h]
  refine integrable_finset_sum _ fun i _ => ?_
  have hs : Integrable fun x =>
      smulProfile f (smulProfile (alignedProfile i) (alignedProfile i)) x := by
    unfold smulProfile
    exact (SchwartzMap.pairing (ContinuousLinearMap.mul ℝ ℝ) f
      (SchwartzMap.pairing (ContinuousLinearMap.mul ℝ ℝ) (alignedProfile i)
        (alignedProfile i))).integrable
  refine hs.congr (ae_of_all _ fun x => ?_)
  simp only [smulProfile_apply]

private theorem integral_cross_aligned (η : Gauge) (c d : ℝ) (k l : Fin 3) :
    ∫ x, (c * η k x - d * η l x) * streamWeight x =
      (c * streamMean (η k) - d * streamMean (η l)) * alignedMass := by
  have hk : Integrable fun x => η k x * streamWeight x := integrable_mul_streamWeight (η k)
  have hl : Integrable fun x => η l x * streamWeight x := integrable_mul_streamWeight (η l)
  rw [show (fun x => (c * η k x - d * η l x) * streamWeight x) =
      fun x => c * (η k x * streamWeight x) - d * (η l x * streamWeight x) by
        funext x
        ring]
  rw [integral_sub (hk.const_mul c) (hl.const_mul d), integral_const_mul, integral_const_mul,
    ← streamMean_mul_alignedMass, ← streamMean_mul_alignedMass]
  ring

theorem integral_bracket_aligned (s t R b : ℝ) (η : Gauge) (j : Fin 3) :
    ∫ x, ∑ i, bracket (fourStream alignedProfile s t R b i) η j x * alignedProfile i x =
      (alignedAmplitude b t R ⨯₃ alignedMean η) j * alignedMass := by
  simp_rw [bracket_aligned_pointwise s t R b η j]
  fin_cases j
  · simpa [cross_apply, alignedAmplitude, alignedMean, Fin.sum_univ_three, Matrix.cons_val]
      using integral_cross_aligned (η := η) t R 2 1
  · simpa [cross_apply, alignedAmplitude, alignedMean, Fin.sum_univ_three, Matrix.cons_val]
      using integral_cross_aligned (η := η) R b 0 2
  · simpa [cross_apply, alignedAmplitude, alignedMean, Fin.sum_univ_three, Matrix.cons_val]
      using integral_cross_aligned (η := η) b t 1 0

theorem fieldPair_gauss_alignedTest (g s t R b : ℝ) (η : Gauge) (j : Fin 3) :
    fieldPair (gauss g (fourStream alignedProfile s t R b) η) (alignedTest j) =
      g * (alignedAmplitude b t R ⨯₃ alignedMean η) j * alignedMass := by
  rw [fieldPair_eq_integral]
  have hcollapse (x : Space) :
      ∑ i, ∑ a, gauss g (fourStream alignedProfile s t R b) η i a x *
        (if a = j then alignedProfile i else 0) x =
      ∑ i, gauss g (fourStream alignedProfile s t R b) η i j x * alignedProfile i x := by
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_eq_single j]
    · simp
    · intro a _ ha
      rw [if_neg ha, SchwartzMap.zero_apply]
      ring
    · intro h
      exact absurd (Finset.mem_univ j) h
  simp only [alignedTest]
  simp_rw [hcollapse]
  have hsplit : (fun x => ∑ i, gauss g (fourStream alignedProfile s t R b) η i j x *
        alignedProfile i x) =
      fun x => (∑ i, (∂_{axis i} (η j)) x * alignedProfile i x) +
        g * ∑ i, bracket (fourStream alignedProfile s t R b i) η j x *
          alignedProfile i x := by
    funext x
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    congr 1
    funext i
    simp only [gauss, SchwartzMap.add_apply, SchwartzMap.smul_apply, smul_eq_mul]
    ring
  rw [hsplit, integral_add]
  · rw [integral_const_mul, integral_deriv_aligned, integral_bracket_aligned]
    ring
  · exact integrable_finset_sum Finset.univ
      (fun i _ => integrable_profile_mul (∂_{axis i} (η j)) (alignedProfile i))
  · have h := integrable_finset_sum Finset.univ
      (fun i _ => (integrable_profile_mul (bracket (fourStream alignedProfile s t R b i)
        η j) (alignedProfile i)).const_mul g)
    simpa only [Finset.mul_sum] using h

private theorem continuous_streamWeight : Continuous streamWeight :=
  continuous_finset_sum _ fun i _ => (streamField testStream i 1).continuous.pow 2

private theorem hasCompactSupport_streamWeight : HasCompactSupport streamWeight := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Space) 2)
  intro x hx
  by_contra hc
  exact hx (streamWeight_eq_zero_of_lt_norm (by simpa [Metric.mem_closedBall] using hc))

private theorem continuous_gaugeAbs (η : Gauge) :
    Continuous fun x => Real.sqrt (gaugeNormSq η x) := by
  apply Continuous.sqrt
  unfold gaugeNormSq
  exact continuous_finset_sum _ fun a _ => (η a).continuous.pow 2

private theorem integrable_streamWeight_gaugeAbs (η : Gauge) :
    Integrable fun x => streamWeight x * Real.sqrt (gaugeNormSq η x) := by
  have hw := continuous_streamWeight
  have hg := continuous_gaugeAbs η
  have hc : HasCompactSupport (fun x => streamWeight x * Real.sqrt (gaugeNormSq η x)) := by
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Space) 2)
    intro x hx
    by_contra hb
    have hz : streamWeight x = 0 :=
      streamWeight_eq_zero_of_lt_norm (by simpa [Metric.mem_closedBall] using hb)
    exact hx (by simp [hz])
  exact (hw.mul hg).integrable_of_hasCompactSupport hc

private theorem integrable_streamWeight_mul (j : Fin 3) (η : Gauge) :
    Integrable fun x => streamWeight x * η j x := by
  have h := integrable_mul_streamWeight (η j)
  refine h.congr (ae_of_all _ fun x => ?_)
  ring

theorem mean_vector_bound (η : Gauge) :
    Real.sqrt (∑ j, (streamMean (η j))^2) ≤
      (∫ x, streamWeight x * Real.sqrt (gaugeNormSq η x)) / alignedMass := by
  set a : Fin 3 → ℝ := fun j => ∫ x, η j x * streamWeight x with ha
  have hstream (j : Fin 3) : streamMean (η j) = a j / alignedMass := by
    unfold streamMean
    rw [colourPart_one_mass]
  let A := Real.sqrt (∑ j, (a j)^2)
  have hA0 : 0 ≤ A := Real.sqrt_nonneg _
  have hA2 : A^2 = ∑ j, (a j)^2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hpt (x : Space) : ∑ j, a j * η j x ≤ A * Real.sqrt (gaugeNormSq η x) := by
    have h := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ a (fun j => η j x)
    simpa [A, gaugeNormSq] using h
  have hweight (x : Space) : 0 ≤ streamWeight x :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hI0 : 0 ≤ ∫ x, streamWeight x * Real.sqrt (gaugeNormSq η x) :=
    integral_nonneg fun x => mul_nonneg (hweight x) (Real.sqrt_nonneg _)
  have hint : (∑ j, (a j)^2) ≤ A * ∫ x, streamWeight x * Real.sqrt (gaugeNormSq η x) := by
    have hleft : (∑ j, (a j)^2) =
        ∫ x, streamWeight x * ∑ j, a j * η j x := by
      rw [show (fun x => streamWeight x * ∑ j, a j * η j x) =
          fun x => ∑ j, a j * (η j x * streamWeight x) by
            funext x
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro j _
            ring]
      rw [integral_finset_sum Finset.univ
        (fun j _ => (integrable_mul_streamWeight (η j)).const_mul (a j))]
      simp only [ha]
      apply Finset.sum_congr rfl
      intro j _
      rw [integral_const_mul]
      ring
    rw [hleft]
    have hInt1 : Integrable fun x => streamWeight x * ∑ j, a j * η j x := by
      have h := integrable_finset_sum Finset.univ
        (fun j _ => (integrable_mul_streamWeight (η j)).const_mul (a j))
      refine h.congr (ae_of_all _ fun x => ?_)
      change (∑ i, a i * (η i x * streamWeight x)) =
        streamWeight x * ∑ j, a j * η j x
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    have hInt2 : Integrable fun x =>
        streamWeight x * (A * Real.sqrt (gaugeNormSq η x)) := by
      have h := (integrable_streamWeight_gaugeAbs η).const_mul A
      refine h.congr (ae_of_all _ fun x => ?_)
      ring
    have hmono : ∫ x, streamWeight x * ∑ j, a j * η j x ≤
        ∫ x, streamWeight x * (A * Real.sqrt (gaugeNormSq η x)) :=
      integral_mono hInt1 hInt2 (fun x => by
        have h := mul_le_mul_of_nonneg_left (hpt x) (hweight x)
        ring_nf at h ⊢
        exact h)
    refine hmono.trans_eq ?_
    rw [show (fun x => streamWeight x * (A * Real.sqrt (gaugeNormSq η x))) =
        fun x => A * (streamWeight x * Real.sqrt (gaugeNormSq η x)) by
          funext x
          ring]
    rw [integral_const_mul]
  have hAle : A ≤ ∫ x, streamWeight x * Real.sqrt (gaugeNormSq η x) := by
    by_cases hA : A = 0
    · simp [hA, hI0]
    · have hApos : 0 < A := lt_of_le_of_ne hA0 (Ne.symm hA)
      have hsq : A^2 ≤ A * ∫ x, streamWeight x * Real.sqrt (gaugeNormSq η x) := by
        rw [hA2]
        exact hint
      exact le_of_mul_le_mul_left (by simpa [sq] using hsq) hApos
  have hsq : (∑ j, (streamMean (η j))^2) = (A / alignedMass)^2 := by
    simp_rw [hstream]
    rw [show (∑ j, (a j / alignedMass)^2) = (∑ j, (a j)^2) / alignedMass^2 by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro j _
      rw [div_pow]]
    rw [← hA2]
    ring
  rw [hsq, Real.sqrt_sq (div_nonneg hA0 alignedMass_pos.le)]
  exact div_le_div_of_nonneg_right hAle alignedMass_pos.le

/-- The weighted `L²` norm `B = ‖|Y|²‖₂` used in the manuscript bound. -/
def alignedB : ℝ := Real.sqrt (∫ x in Metric.closedBall (0 : Space) 2, (streamWeight x)^2)

theorem alignedMean_norm_bound (g s t R b : ℝ) (p : Fin 3 → ℝ) (η : Gauge) :
    Real.sqrt (∑ j, (streamMean (η j))^2) ≤
      61 * alignedB / alignedMass *
        Real.sqrt (tangentCost g (fourStream alignedProfile s t R b)
          (alignedVelocity p) η) := by
  let A := fourStream alignedProfile s t R b
  let V := alignedVelocity p
  have hline : ∀ a, V 0 a = 0 := by
    intro a
    simp [V, alignedVelocity, alignedProfile_zero]
  have hext : ∀ x : Space, 2 < x 0 → ∀ i a, V i a x = 0 := by
    intro x hx i a
    simp [V, alignedVelocity, alignedProfile_apply_out hx i]
  have hbox := stream_covariant_modulus_trace g A V η hline hext
  have hfull : (∫ x in Metric.closedBall (0 : Space) 2,
      streamWeight x * Real.sqrt (gaugeNormSq η x)) =
      ∫ x, streamWeight x * Real.sqrt (gaugeNormSq η x) := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
    intro x hx
    have hout : 2 < ‖x‖ := by simpa [Metric.mem_closedBall] using hx
    rw [streamWeight_eq_zero_of_lt_norm hout, zero_mul]
  have hle : ∫ x, streamWeight x * Real.sqrt (gaugeNormSq η x) ≤
      61 * alignedB * Real.sqrt (tangentCost g A V η) := hfull ▸ hbox
  calc Real.sqrt (∑ j, (streamMean (η j))^2)
      ≤ (∫ x, streamWeight x * Real.sqrt (gaugeNormSq η x)) / alignedMass :=
        mean_vector_bound η
    _ ≤ (61 * alignedB * Real.sqrt (tangentCost g A V η)) / alignedMass :=
        div_le_div_of_nonneg_right hle alignedMass_pos.le
    _ = 61 * alignedB / alignedMass *
        Real.sqrt (tangentCost g (fourStream alignedProfile s t R b)
          (alignedVelocity p) η) := by
        ring

private theorem integrable_fieldPair_func (V W : Field) :
    Integrable fun x => ∑ i, ∑ a, V i a x * W i a x := by
  apply integrable_finset_sum
  intro i _
  apply integrable_finset_sum
  intro a _
  exact integrable_profile_mul (V i a) (W i a)

private theorem fieldPair_comm (V W : Field) : fieldPair V W = fieldPair W V := by
  rw [fieldPair_eq_integral, fieldPair_eq_integral]
  congr 1
  funext x
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro a _
  ring

private theorem fieldPair_add_left (U V W : Field) :
    fieldPair (U + V) W = fieldPair U W + fieldPair V W := by
  rw [fieldPair_eq_integral, fieldPair_eq_integral, fieldPair_eq_integral,
    ← integral_add (integrable_fieldPair_func U W) (integrable_fieldPair_func V W)]
  congr 1
  funext x
  rw [← Finset.sum_add_distrib]
  congr 1
  funext i
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  simp only [Pi.add_apply, SchwartzMap.add_apply]
  ring

private theorem fieldPair_add_right (U V W : Field) :
    fieldPair U (V + W) = fieldPair U V + fieldPair U W := by
  rw [fieldPair_eq_integral, fieldPair_eq_integral, fieldPair_eq_integral,
    ← integral_add (integrable_fieldPair_func U V) (integrable_fieldPair_func U W)]
  congr 1
  funext x
  rw [← Finset.sum_add_distrib]
  congr 1
  funext i
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  simp only [Pi.add_apply, SchwartzMap.add_apply]
  ring

private theorem fieldPair_smul_right' (r : ℝ) (V W : Field) :
    fieldPair V (r • W) = r * fieldPair V W := by
  rw [fieldPair_comm, fieldPair_smul_left, fieldPair_comm]

private theorem fieldPair_sum_left (q : Fin 3 → ℝ) (W : Fin 3 → Field) (r : Field) :
    fieldPair (∑ j, q j • W j) r = ∑ j, q j * fieldPair (W j) r := by
  rw [Fin.sum_univ_three, Fin.sum_univ_three]
  rw [fieldPair_add_left, fieldPair_add_left, fieldPair_smul_left, fieldPair_smul_left,
    fieldPair_smul_left]

private theorem fieldPair_sum_right (q : Fin 3 → ℝ) (W : Fin 3 → Field) (r : Field) :
    fieldPair r (∑ j, q j • W j) = ∑ j, q j * fieldPair r (W j) := by
  rw [fieldPair_comm, fieldPair_sum_left]
  apply Finset.sum_congr rfl
  intro j _
  rw [fieldPair_comm]

private theorem mass_smul_profile (c : ℝ) (u : Profile) : mass (c • u) = c^2 * mass u := by
  simp [mass, mul_pow, integral_const_mul]

theorem fieldMass_alignedVelocity (q : Fin 3 → ℝ) :
    fieldMass (alignedVelocity q) = (∑ j, (q j)^2) * alignedMass := by
  unfold fieldMass alignedVelocity alignedMass
  have hinner (i : Fin 3) : ∑ a, mass (q a • alignedProfile i) =
      (∑ a, (q a)^2) * mass (alignedProfile i) := by
    simp_rw [mass_smul_profile]
    rw [← Finset.sum_mul]
  simp_rw [hinner]
  rw [Finset.mul_sum]

/-- The residual velocity `p - g (a × m)` whose length the Gauss quotient sees. -/
def alignedQuery (g b t R : ℝ) (η : Gauge) (p : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun j => p j - g * (alignedAmplitude b t R ⨯₃ alignedMean η) j

theorem alignedVelocity_eq_sum (q : Fin 3 → ℝ) :
    alignedVelocity q = ∑ j, q j • alignedTest j := by
  funext i a
  simp only [alignedVelocity, alignedTest, Finset.sum_apply, Pi.smul_apply]
  rw [Finset.sum_eq_single a]
  · simp
  · intro b _ hb
    rw [if_neg (Ne.symm hb)]
    simp
  · intro h
    exact absurd (Finset.mem_univ a) h

theorem aligned_query_bound (g s t R b : ℝ) (p : Fin 3 → ℝ) (η : Gauge) :
    alignedMass * (∑ j, (alignedQuery g b t R η p j)^2) ≤
      tangentCost g (fourStream alignedProfile s t R b) (alignedVelocity p) η := by
  let A := fourStream alignedProfile s t R b
  let q := alignedQuery g b t R η p
  let r := alignedVelocity p - gauss g A η
  have hr : fieldMass r = tangentCost g A (alignedVelocity p) η := rfl
  have hpj (j : Fin 3) : fieldPair r (alignedTest j) = alignedMass * q j := by
    rw [show r = alignedVelocity p - gauss g A η from rfl, fieldPair_sub_left,
      fieldPair_alignedVelocity_test, fieldPair_gauss_alignedTest]
    simp only [q, alignedQuery, alignedMass]
    ring
  have hpair : fieldPair r (alignedVelocity q) = alignedMass * ∑ j, (q j)^2 := by
    rw [alignedVelocity_eq_sum, fieldPair_sum_right]
    simp_rw [hpj]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hmassW : fieldMass (alignedVelocity q) = alignedMass * ∑ j, (q j)^2 := by
    rw [fieldMass_alignedVelocity]
    ring
  have hnon : 0 ≤ fieldMass (r - alignedVelocity q) :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun a _ =>
      integral_nonneg fun _ => sq_nonneg _
  have hconv : 2 * fieldPair r (alignedVelocity q) ≤
      fieldMass r + fieldMass (alignedVelocity q) := by
    rw [fieldMass_sub] at hnon
    linarith
  rw [hpair, hmassW, hr] at hconv
  nlinarith only [hconv]

/-- Euclidean norm of a three-vector, written without the `EuclideanSpace` wrapper. -/
def vecNorm (v : Fin 3 → ℝ) : ℝ := Real.sqrt (∑ j, (v j)^2)

theorem vecNorm_nonneg (v : Fin 3 → ℝ) : 0 ≤ vecNorm v := Real.sqrt_nonneg _

theorem vecNorm_sq (v : Fin 3 → ℝ) : vecNorm v ^ 2 = ∑ j, (v j)^2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem vecNorm_add_le (u v : Fin 3 → ℝ) :
    vecNorm (u + v) ≤ vecNorm u + vecNorm v := by
  have hD : ∑ j, u j * v j ≤ vecNorm u * vecNorm v := by
    have h := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ u v
    simpa [vecNorm] using h
  have hexp : ∑ j, (u j + v j)^2 =
      (∑ j, (u j)^2) + 2 * (∑ j, u j * v j) + ∑ j, (v j)^2 := by
    simp only [add_sq]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.mul_sum]
    ring_nf
  have hsq : vecNorm (u + v)^2 ≤ (vecNorm u + vecNorm v)^2 := by
    rw [vecNorm_sq]
    simp only [Pi.add_apply]
    rw [hexp, add_sq, vecNorm_sq u, vecNorm_sq v]
    nlinarith only [hD]
  have h := sq_le_sq.mp hsq
  rwa [abs_of_nonneg (vecNorm_nonneg _),
    abs_of_nonneg (add_nonneg (vecNorm_nonneg u) (vecNorm_nonneg v))] at h

theorem vecNorm_smul (c : ℝ) (v : Fin 3 → ℝ) :
    vecNorm (c • v) = |c| * vecNorm v := by
  have h : (∑ j, (c • v) j ^ 2) = c^2 * ∑ j, (v j)^2 := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_pow]
    rw [Finset.mul_sum]
  unfold vecNorm
  rw [h, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

theorem vecNorm_cross_le (a m : Fin 3 → ℝ) :
    vecNorm (a ⨯₃ m) ≤ vecNorm a * vecNorm m := by
  have hdot : ∑ j, ((a ⨯₃ m) j)^2 =
      (∑ j, (a j)^2) * (∑ j, (m j)^2) - (∑ j, a j * m j)^2 := by
    have h := cross_dot_cross a m a m
    simp only [dotProduct] at h
    rw [show (∑ i, m i * a i) = ∑ i, a i * m i by
      apply Finset.sum_congr rfl
      intro i _
      ring] at h
    simpa only [sq] using h
  have hsq : vecNorm (a ⨯₃ m)^2 ≤ (vecNorm a * vecNorm m)^2 := by
    rw [vecNorm_sq, hdot, mul_pow, vecNorm_sq a, vecNorm_sq m]
    nlinarith only [sq_nonneg (∑ j, a j * m j)]
  have h := sq_le_sq.mp hsq
  rwa [abs_of_nonneg (vecNorm_nonneg _),
    abs_of_nonneg (mul_nonneg (vecNorm_nonneg a) (vecNorm_nonneg m))] at h

private theorem tangentCost_nonneg (g : ℝ) (A V : Field) (η : Gauge) :
    0 ≤ tangentCost g A V η :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    integral_nonneg fun _ => sq_nonneg _

/-- The aligned-profile lower bound `h_A(Yp) ≥ |p|² / (M^{-1/2} + 61 B |g| |a| / M)²`. -/
theorem alignedStream_lower_bound (g s t R b : ℝ) (p : Fin 3 → ℝ) :
    (∑ j, (p j)^2) /
      (1 / Real.sqrt alignedMass + 61 * alignedB * |g| *
        vecNorm (alignedAmplitude b t R) / alignedMass)^2 ≤
      horizontalSq g (fourStream alignedProfile s t R b) (alignedVelocity p) := by
  let A := fourStream alignedProfile s t R b
  let V := alignedVelocity p
  let D : ℝ := 1 / Real.sqrt alignedMass + 61 * alignedB * |g| *
    vecNorm (alignedAmplitude b t R) / alignedMass
  have hD : 0 < D := by
    have h : 0 < 1 / Real.sqrt alignedMass :=
      one_div_pos.mpr (Real.sqrt_pos.2 alignedMass_pos)
    have h2 : 0 ≤ 61 * alignedB * |g| * vecNorm (alignedAmplitude b t R) /
        alignedMass := by
      apply div_nonneg
      · exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
          (abs_nonneg g)) (vecNorm_nonneg _)
      · exact alignedMass_pos.le
    dsimp [D]
    exact add_pos_of_pos_of_nonneg h h2
  apply le_ciInf
  intro η
  let m := alignedMean η
  let cr := alignedAmplitude b t R ⨯₃ m
  let q := alignedQuery g b t R η p
  let E := tangentCost g A V η
  have hE0 : 0 ≤ E := tangentCost_nonneg g A V η
  have hpq : p = q + g • cr := by
    funext j
    simp only [q, cr, m, alignedQuery, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hqE : alignedMass * (∑ j, (q j)^2) ≤ E := aligned_query_bound g s t R b p η
  have hqsum : (∑ j, (q j)^2) ≤ E / alignedMass := by
    rw [le_div_iff₀ alignedMass_pos]
    nlinarith only [hqE]
  have hqnorm : vecNorm q ≤ Real.sqrt E / Real.sqrt alignedMass := by
    have h := Real.sqrt_le_sqrt hqsum
    rwa [Real.sqrt_div' E alignedMass_pos.le] at h
  have hmnorm : vecNorm m ≤ 61 * alignedB / alignedMass * Real.sqrt E := by
    simpa [vecNorm, m] using alignedMean_norm_bound g s t R b p η
  have hcross : vecNorm cr ≤ vecNorm (alignedAmplitude b t R) * vecNorm m :=
    vecNorm_cross_le _ _
  have hpnorm : vecNorm p ≤ vecNorm q + |g| *
      (vecNorm (alignedAmplitude b t R) * vecNorm m) := by
    rw [hpq]
    calc vecNorm (q + g • cr) ≤ vecNorm q + vecNorm (g • cr) := vecNorm_add_le _ _
      _ = vecNorm q + |g| * vecNorm cr := by rw [vecNorm_smul]
      _ ≤ vecNorm q + |g| * (vecNorm (alignedAmplitude b t R) * vecNorm m) := by
          have h := mul_le_mul_of_nonneg_left hcross (abs_nonneg g)
          linarith
  have hbound : vecNorm p ≤ Real.sqrt E * D := by
    have h1 : |g| * (vecNorm (alignedAmplitude b t R) * vecNorm m) ≤
        |g| * (vecNorm (alignedAmplitude b t R) *
          (61 * alignedB / alignedMass * Real.sqrt E)) := by
      have h : |g| * (vecNorm (alignedAmplitude b t R) * vecNorm m) ≤
          |g| * (vecNorm (alignedAmplitude b t R) *
            (61 * alignedB / alignedMass * Real.sqrt E)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hmnorm
            (vecNorm_nonneg (alignedAmplitude b t R))) (abs_nonneg g)
      exact h
    have h2 : vecNorm q ≤ Real.sqrt E / Real.sqrt alignedMass := hqnorm
    calc vecNorm p ≤ vecNorm q + |g| *
          (vecNorm (alignedAmplitude b t R) * vecNorm m) := hpnorm
      _ ≤ Real.sqrt E / Real.sqrt alignedMass + |g| *
          (vecNorm (alignedAmplitude b t R) *
            (61 * alignedB / alignedMass * Real.sqrt E)) := by linarith
      _ = Real.sqrt E * D := by
          dsimp [D]
          field_simp
  have hp2 : vecNorm p ^ 2 ≤ E * D^2 := by
    have h := pow_le_pow_left₀ (vecNorm_nonneg p) hbound 2
    simpa [mul_pow, vecNorm_sq, Real.sq_sqrt hE0] using h
  rw [div_le_iff₀ (sq_pos_of_pos hD)]
  simpa [vecNorm_sq, E] using hp2

end
end BookProof.YangMillsGaussDilation
