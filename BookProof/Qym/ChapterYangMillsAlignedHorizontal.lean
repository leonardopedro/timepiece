import BookProof.Qym.ChapterYangMillsAlignedVolume

/-! # The aligned chart's horizontal form at nonzero coupling

`alignedStream_four_horizontalSq_zero` computes the horizontal form only at `g = 0`. This
module settles its nonzero-coupling value along the chart's own direction. The aligned
velocity `Y p` pairs with a gauge tangent through the frozen colour amplitude
`a = (b,t,R)`: the pointwise cross pairing collapses to `streamWeight · (p ⨯₃ a)`
(`alignedVelocity_bracket_pointwise`), so the integrated pairing
`fieldPair (Y p) (gauss g A η)` is `g` times `streamWeight · (p ⨯₃ a) · η`
(`fieldPair_alignedVelocity_gauss`).

Two consequences follow. When `p` is parallel to `a` the pairing vanishes for every gauge
tangent, the velocity is horizontal, and the form keeps its full ambient value
(`horizontalSq_alignedVelocity_of_parallel`). When `p` is not parallel, some tangent pairs
nonzero with the velocity, and the one-parameter family `r • η` pushes the cost strictly
below the ambient mass (`horizontalSq_alignedVelocity_lt`). Together these give the sharp
criterion `horizontalSq g A (Y p) = fieldMass (Y p) ↔ p ⨯₃ a = 0` at every nonzero
coupling (`horizontalSq_alignedVelocity_eq_iff`). Off the connection line the form loses a
quantitative margin: at least the squared pairing over one plus the tangent's own mass
(`fieldMass_sub_horizontalSq_ge_pairMargin`), which the aligned cutoff tangent makes
explicit (`horizontalSq_alignedVelocity_margin`). On the exact line the pointwise density
squeeze of the volume chapter is an equality at every coupling
(`alignedStream_density_eq_ambient_iff`), and the line's own normalised volume is the
one-dimensional Gauss normalisation `√(π/M)/|a|` (`alignedStream_line_volume`). Off the
line the form is strictly smaller, but its value there is still not computed.
-/

namespace BookProof.YangMillsGaussDilation

open MeasureTheory LineDeriv
open scoped Matrix Topology

noncomputable section

/-- The aligned velocity is a colour multiple of one divergence-free spatial profile, so
it is divergence-free in every colour. -/
theorem alignedVelocity_divFree (p : Fin 3 → ℝ) : DivergenceFree (alignedVelocity p) := by
  intro a
  have hsum : ∑ i, ∂_{axis i} (alignedProfile i) = 0 := by
    simpa [alignedProfile] using streamField_divergenceFree testStream 1
  calc ∑ i, ∂_{axis i} (alignedVelocity p i a)
      = p a • ∑ i, ∂_{axis i} (alignedProfile i) := by
        rw [Finset.smul_sum]
        apply Finset.sum_congr rfl
        intro i _
        simp [alignedVelocity, lineDerivOp_smul]
    _ = 0 := by rw [hsum, smul_zero]

/-- The pointwise colour pairing of the aligned velocity with a gauge tangent is the
stream weight times the triple product of the amplitude with the connection amplitude. -/
theorem alignedVelocity_bracket_pointwise (s t R b : ℝ) (p : Fin 3 → ℝ) (η : Gauge)
    (x : Space) :
    ∑ i, ∑ a, alignedVelocity p i a x * bracket (fourStream alignedProfile s t R b i) η a x
      = streamWeight x * ∑ a, η a x * (p ⨯₃ alignedAmplitude b t R) a := by
  have hcyc : ∑ a, p a * (alignedAmplitude b t R ⨯₃ fun k => η k x) a =
      ∑ a, η a x * (p ⨯₃ alignedAmplitude b t R) a := by
    simp only [cross_apply]
    rw [Fin.sum_univ_three, Fin.sum_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val_two, Matrix.tail_cons]
    ring
  calc ∑ i, ∑ a,
        alignedVelocity p i a x * bracket (fourStream alignedProfile s t R b i) η a x
      = ∑ a, p a * (∑ i, bracket (fourStream alignedProfile s t R b i) η a x *
          alignedProfile i x) := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro a _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        simp only [alignedVelocity, SchwartzMap.smul_apply, smul_eq_mul]
        ring
    _ = ∑ a, p a * ((alignedAmplitude b t R ⨯₃ fun k => η k x) a * streamWeight x) := by
        apply Finset.sum_congr rfl
        intro a _
        rw [bracket_aligned_pointwise]
    _ = (∑ a, p a * (alignedAmplitude b t R ⨯₃ fun k => η k x) a) * streamWeight x := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro a _
        ring
    _ = (∑ a, η a x * (p ⨯₃ alignedAmplitude b t R) a) * streamWeight x := by
        rw [hcyc]
    _ = streamWeight x * ∑ a, η a x * (p ⨯₃ alignedAmplitude b t R) a := by
        ring

/-- The integrated pairing of the aligned velocity with a gauge tangent factors through the
stream weight and the triple product of the amplitudes. -/
theorem fieldPair_alignedVelocity_gauss (g s t R b : ℝ) (p : Fin 3 → ℝ) (η : Gauge) :
    fieldPair (alignedVelocity p) (gauss g (fourStream alignedProfile s t R b) η) =
      g * ∫ x, streamWeight x * ∑ a, η a x * (p ⨯₃ alignedAmplitude b t R) a := by
  rw [fieldPair_gauss_of_divFree _ _ _ _ (alignedVelocity_divFree p)]
  congr 1
  rw [fieldPair_eq_integral]
  apply integral_congr_ae
  filter_upwards with x
  exact alignedVelocity_bracket_pointwise s t R b p η x

/-- The cutoff gauge tangent in the triple-product direction pairs with the aligned
velocity at the explicit value `g · (|p × a|² · M)`. -/
private theorem fieldPair_alignedVelocity_cutoff (g s t R b : ℝ) (p : Fin 3 → ℝ) :
    fieldPair (alignedVelocity p)
        (gauss g (fourStream alignedProfile s t R b)
          (fun k => (p ⨯₃ alignedAmplitude b t R) k • streamCutoff)) =
      g * ((∑ a, (p ⨯₃ alignedAmplitude b t R) a ^ 2) * alignedMass) := by
  rw [fieldPair_alignedVelocity_gauss]
  congr 1
  have hpt : (fun x : Space => streamWeight x *
      ∑ a, (fun k => (p ⨯₃ alignedAmplitude b t R) k • streamCutoff) a x *
        (p ⨯₃ alignedAmplitude b t R) a) =
      fun x => (∑ a, (p ⨯₃ alignedAmplitude b t R) a ^ 2) *
        (streamWeight x * streamCutoff x) := by
    funext x
    rw [Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro a _
    simp only [SchwartzMap.smul_apply, smul_eq_mul]
    ring
  have hWχ (x : Space) : streamWeight x * streamCutoff x = streamWeight x := by
    rw [streamWeight, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    have h := streamCutoff_mul i x
    have h' : (streamField testStream i 1) x * streamCutoff x =
        (streamField testStream i 1) x := by
      rw [mul_comm]
      exact h
    linear_combination (streamField testStream i 1) x * h'
  rw [hpt, integral_const_mul]
  congr 1
  rw [alignedMass_eq_integral]
  apply integral_congr_ae
  filter_upwards with x
  exact hWχ x

/-- Along the connection direction the aligned velocity is exactly horizontal: the form
keeps its full ambient value at every coupling. -/
theorem horizontalSq_alignedVelocity_of_parallel (g s t R b : ℝ) (p : Fin 3 → ℝ)
    (hp : p ⨯₃ alignedAmplitude b t R = 0) :
    horizontalSq g (fourStream alignedProfile s t R b) (alignedVelocity p) =
      fieldMass (alignedVelocity p) := by
  apply horizontalSq_of_rotation_orthogonal g _ _ (alignedVelocity_divFree p)
  intro ω x
  rw [alignedVelocity_bracket_pointwise, hp]
  simp

private theorem fieldMass_nonneg' (A : Field) : 0 ≤ fieldMass A :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    integral_nonneg fun _ => sq_nonneg _

/-- A nonzero three-vector has a nonzero squared sum. -/
private theorem sum_sq_pos_of_ne {c : Fin 3 → ℝ} (hc : c ≠ 0) : 0 < ∑ a, c a ^ 2 := by
  obtain ⟨k, hk⟩ : ∃ k, c k ≠ 0 := by
    by_contra h
    exact hc (funext fun k => by
      by_contra hk
      exact h ⟨k, hk⟩)
  exact Finset.sum_pos' (fun a _ => sq_nonneg (c a)) ⟨k, Finset.mem_univ k, by positivity⟩

private theorem tangentCost_nonneg' (g : ℝ) (A V : Field) (η : Gauge) :
    0 ≤ tangentCost g A V η := by
  unfold tangentCost
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun a _ =>
    integral_nonneg fun x => sq_nonneg _

private theorem gauss_smul' (g r : ℝ) (A : Field) (ω : Gauge) :
    gauss g A (r • ω) = r • gauss g A ω := by
  funext i a
  ext x
  fin_cases a <;>
    simp [gauss, lineDerivOp_smul, bracket_apply, cross_apply, Matrix.cons_val] <;> ring

/-- Quantitative margin: every velocity loses at least the squared pairing, over one plus
the tangent's own mass, to the gauge quotient. The one-parameter family `δ/(F+1) • ω`
attains the value `fieldMass V - δ²(F+2)/(F+1)²`, and `(F+2)/(F+1)² ≥ 1/(F+1)`. -/
theorem fieldMass_sub_horizontalSq_ge_pairMargin (g : ℝ) (A V : Field) (ω : Gauge) :
    fieldMass V - horizontalSq g A V ≥
      (fieldPair V (gauss g A ω)) ^ 2 / (fieldMass (gauss g A ω) + 1) := by
  set δ := fieldPair V (gauss g A ω)
  set F := fieldMass (gauss g A ω)
  have hF0 : 0 ≤ F := fieldMass_nonneg' _
  have hcost : tangentCost g A V ((δ / (F + 1)) • ω) =
      fieldMass V - δ ^ 2 * (F + 2) / (F + 1) ^ 2 := by
    rw [tangentCost_eq_pair, gauss_smul', fieldMass_smul, fieldPair_smul_right']
    have hpos : (0 : ℝ) < F + 1 := by linarith
    field_simp
    ring
  have hle : horizontalSq g A V ≤ tangentCost g A V ((δ / (F + 1)) • ω) :=
    ciInf_le ⟨0, Set.forall_mem_range.mpr fun _ => tangentCost_nonneg' g A V _⟩ _
  have hstep : δ ^ 2 / (F + 1) ≤ δ ^ 2 * (F + 2) / (F + 1) ^ 2 := by
    have hpos : (0 : ℝ) < F + 1 := by linarith
    rw [div_le_iff₀ hpos]
    have hred : δ ^ 2 * (F + 2) / (F + 1) ^ 2 * (F + 1) =
        δ ^ 2 * (F + 2) / (F + 1) := by
      field_simp
    rw [hred, le_div_iff₀ hpos]
    nlinarith [sq_nonneg δ]
  linarith

/-- A chart velocity that pairs nonzero with some gauge tangent loses strictly more than
its length: the one-parameter family `r • ω` beats the ambient mass. -/
theorem horizontalSq_lt_fieldMass_of_pairing_ne (g : ℝ) (A V : Field) (ω : Gauge)
    (hω : fieldPair V (gauss g A ω) ≠ 0) :
    horizontalSq g A V < fieldMass V := by
  have hmargin := fieldMass_sub_horizontalSq_ge_pairMargin g A V ω
  have hpos : 0 < (fieldPair V (gauss g A ω)) ^ 2 / (fieldMass (gauss g A ω) + 1) := by
    refine div_pos (sq_pos_of_ne_zero hω) ?_
    have := fieldMass_nonneg' (gauss g A ω)
    linarith
  linarith

/-- Off the connection direction the aligned chart's velocity loses length to the gauge
quotient at nonzero coupling. -/
theorem horizontalSq_alignedVelocity_lt (g s t R b : ℝ) (p : Fin 3 → ℝ)
    (hg : g ≠ 0) (hp : p ⨯₃ alignedAmplitude b t R ≠ 0) :
    horizontalSq g (fourStream alignedProfile s t R b) (alignedVelocity p) <
      fieldMass (alignedVelocity p) := by
  have hsum_pos := sum_sq_pos_of_ne hp
  have hne : fieldPair (alignedVelocity p)
      (gauss g (fourStream alignedProfile s t R b)
        (fun k => (p ⨯₃ alignedAmplitude b t R) k • streamCutoff)) ≠ 0 := by
    rw [fieldPair_alignedVelocity_cutoff]
    exact mul_ne_zero hg (mul_ne_zero hsum_pos.ne' alignedMass_pos.ne')
  exact horizontalSq_lt_fieldMass_of_pairing_ne g _ _ _ hne

/-- The quantitative margin of the aligned chart: at nonzero coupling a non-parallel
aligned amplitude loses at least `(g |p × a|² M)² / (F + 1)` to the gauge quotient, where
`F` is the ambient mass of the cutoff tangent in the `p × a` direction. -/
theorem horizontalSq_alignedVelocity_margin (g s t R b : ℝ) (p : Fin 3 → ℝ) :
    horizontalSq g (fourStream alignedProfile s t R b) (alignedVelocity p) ≤
      fieldMass (alignedVelocity p) -
        (g * ((∑ a, (p ⨯₃ alignedAmplitude b t R) a ^ 2) * alignedMass)) ^ 2 /
          (fieldMass (gauss g (fourStream alignedProfile s t R b)
            (fun k => (p ⨯₃ alignedAmplitude b t R) k • streamCutoff)) + 1) := by
  have h := fieldMass_sub_horizontalSq_ge_pairMargin g (fourStream alignedProfile s t R b)
    (alignedVelocity p) (fun k => (p ⨯₃ alignedAmplitude b t R) k • streamCutoff)
  rw [fieldPair_alignedVelocity_cutoff] at h
  linarith

/-- The margin above is positive exactly when the pairing is: nonzero coupling and a
non-parallel aligned amplitude give an explicit positive loss. -/
theorem alignedVelocity_margin_pos (g s t R b : ℝ) (p : Fin 3 → ℝ)
    (hg : g ≠ 0) (hp : p ⨯₃ alignedAmplitude b t R ≠ 0) :
    0 < (g * ((∑ a, (p ⨯₃ alignedAmplitude b t R) a ^ 2) * alignedMass)) ^ 2 /
      (fieldMass (gauss g (fourStream alignedProfile s t R b)
        (fun k => (p ⨯₃ alignedAmplitude b t R) k • streamCutoff)) + 1) := by
  refine div_pos (sq_pos_of_ne_zero ?_) ?_
  · exact mul_ne_zero hg (mul_ne_zero (sum_sq_pos_of_ne hp).ne' alignedMass_pos.ne')
  · have := fieldMass_nonneg' (gauss g (fourStream alignedProfile s t R b)
      (fun k => (p ⨯₃ alignedAmplitude b t R) k • streamCutoff))
    linarith

/-- The aligned chart's horizontal form equals its ambient mass exactly when the aligned
amplitude is parallel to the connection amplitude, at every nonzero coupling. -/
theorem horizontalSq_alignedVelocity_eq_iff (g s t R b : ℝ) (p : Fin 3 → ℝ)
    (hg : g ≠ 0) :
    horizontalSq g (fourStream alignedProfile s t R b) (alignedVelocity p) =
        fieldMass (alignedVelocity p) ↔ p ⨯₃ alignedAmplitude b t R = 0 := by
  constructor
  · intro heq
    by_contra hp
    exact absurd heq (ne_of_lt (horizontalSq_alignedVelocity_lt g s t R b p hg hp))
  · intro hp
    exact horizontalSq_alignedVelocity_of_parallel g s t R b p hp

/-! ## The exact line of the normalised-volume squeeze -/

/-- On the connection line the four-coordinate form is the ambient mass at every
coupling, so the density squeeze is an equality there. -/
theorem alignedStream_four_horizontalSq_parallel (g s t R b u v w q : ℝ)
    (hp : (![q, v, w] : Fin 3 → ℝ) ⨯₃ alignedAmplitude b t R = 0) :
    horizontalSq g (fourStream alignedProfile s t R b) (fourStream alignedProfile u v w q) =
      fieldMass (colourPart 0 (streamField outerStream)) * u ^ 2 +
        alignedMass * (v ^ 2 + w ^ 2 + q ^ 2) := by
  rw [alignedStream_horizontalSq_split,
    horizontalSq_alignedVelocity_of_parallel g s t R b _ hp]
  have hs : fieldMass (streamChart u 0 0) =
      fieldMass (colourPart 0 (streamField outerStream)) * u ^ 2 := by
    simpa using streamChart_mass u 0 0
  have hsum : (∑ a : Fin 3, (![q, v, w] a) ^ 2) = q ^ 2 + v ^ 2 + w ^ 2 := by
    simp [Fin.sum_univ_three]
  rw [hs, fieldMass_alignedVelocity, hsum]
  ring

/-- The conditional density's upper bound is attained on the connection line, at every
coupling: the chart weight there is the ambient Gauss weight. -/
theorem alignedStream_density_parallel (g s t R b u v w q : ℝ)
    (hp : (![q, v, w] : Fin 3 → ℝ) ⨯₃ alignedAmplitude b t R = 0) :
    Real.exp (-horizontalSq g (fourStream alignedProfile s t R b)
        (fourStream alignedProfile u v w q)) =
      Real.exp (-(fieldMass (colourPart 0 (streamField outerStream)) * u ^ 2 +
        alignedMass * (v ^ 2 + w ^ 2 + q ^ 2))) := by
  rw [alignedStream_four_horizontalSq_parallel g s t R b u v w q hp]

/-- The pointwise volume squeeze is an equality exactly on the connection line. -/
theorem alignedStream_density_eq_ambient_iff (g s t R b u v w q : ℝ) (hg : g ≠ 0) :
    Real.exp (-horizontalSq g (fourStream alignedProfile s t R b)
        (fourStream alignedProfile u v w q)) =
      Real.exp (-(fieldMass (colourPart 0 (streamField outerStream)) * u ^ 2 +
        alignedMass * (v ^ 2 + w ^ 2 + q ^ 2))) ↔
      (![q, v, w] : Fin 3 → ℝ) ⨯₃ alignedAmplitude b t R = 0 := by
  rw [Real.exp_eq_exp, neg_inj, alignedStream_horizontalSq_split]
  have hs : fieldMass (streamChart u 0 0) =
      fieldMass (colourPart 0 (streamField outerStream)) * u ^ 2 := by
    simpa using streamChart_mass u 0 0
  have hm : fieldMass (alignedVelocity ![q, v, w]) =
      (∑ a : Fin 3, (![q, v, w] a) ^ 2) * alignedMass := fieldMass_alignedVelocity _
  have hsum : (∑ a : Fin 3, (![q, v, w] a) ^ 2) = q ^ 2 + v ^ 2 + w ^ 2 := by
    simp [Fin.sum_univ_three]
  rw [hs]
  constructor
  · intro he
    have he' : horizontalSq g (fourStream alignedProfile s t R b) (alignedVelocity ![q, v, w]) =
        fieldMass (alignedVelocity ![q, v, w]) := by
      rw [hm, hsum]
      linarith
    exact (horizontalSq_alignedVelocity_eq_iff g s t R b _ hg).mp he'
  · intro hp
    have he : horizontalSq g (fourStream alignedProfile s t R b) (alignedVelocity ![q, v, w]) =
        fieldMass (alignedVelocity ![q, v, w]) :=
      horizontalSq_alignedVelocity_of_parallel g s t R b _ hp
    rw [he, hm, hsum]
    ring_nf

/-- Along the connection line the density is the ambient Gaussian in the line parameter. -/
theorem alignedStream_line_density (g s t R b r : ℝ) :
    Real.exp (-horizontalSq g (fourStream alignedProfile s t R b)
        (fourStream alignedProfile 0 (r * t) (r * R) (r * b))) =
      Real.exp (-(alignedMass * vecNorm (alignedAmplitude b t R) ^ 2 * r ^ 2)) := by
  have hp : (![r * b, r * t, r * R] : Fin 3 → ℝ) ⨯₃ alignedAmplitude b t R = 0 := by
    funext k
    fin_cases k <;>
      simp [cross_apply, alignedAmplitude, Matrix.cons_val] <;> ring
  rw [alignedStream_density_parallel g s t R b 0 (r * t) (r * R) (r * b) hp]
  have hsq : (r * t) ^ 2 + (r * R) ^ 2 + (r * b) ^ 2 =
      vecNorm (alignedAmplitude b t R) ^ 2 * r ^ 2 := by
    rw [vecNorm_sq, Fin.sum_univ_three]
    simp [alignedAmplitude, Matrix.cons_val]
    ring
  rw [hsq]
  ring_nf

/-- A nonzero amplitude has a nonzero norm. -/
private theorem vecNorm_pos_of_ne {v : Fin 3 → ℝ} (hv : v ≠ 0) : 0 < vecNorm v := by
  rw [vecNorm, Real.sqrt_pos]
  by_contra h
  have hzero : ∑ j, (v j) ^ 2 = 0 :=
    le_antisymm (not_lt.mp h) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  apply hv
  funext j
  have hj := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg (v i)).mp hzero j
    (Finset.mem_univ j)
  simpa using hj

/-- Along the exact line the chart's normalised volume is the one-dimensional Gauss
normalisation `√(π/M)/|a|`: the squeeze's ambient endpoint is attained there. -/
theorem alignedStream_line_volume (_s t R b : ℝ) (ha : alignedAmplitude b t R ≠ 0) :
    ∫ r : ℝ, Real.exp (-(alignedMass * vecNorm (alignedAmplitude b t R) ^ 2 * r ^ 2)) =
      Real.sqrt (Real.pi / alignedMass) / vecNorm (alignedAmplitude b t R) := by
  rw [integral_exp_neg_sq_mul, Real.sqrt_div Real.pi_pos.le]
  have hM := alignedMass_pos
  have hN : 0 < vecNorm (alignedAmplitude b t R) := vecNorm_pos_of_ne ha
  rw [Real.sqrt_mul hM.le, Real.sqrt_sq_eq_abs, abs_of_pos hN]
  rw [Real.sqrt_div Real.pi_pos.le, div_div]

end
end BookProof.YangMillsGaussDilation
