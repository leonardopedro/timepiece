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
coupling (`horizontalSq_alignedVelocity_eq_iff`). Off the connection line the form is
strictly smaller, but its value there is still not computed.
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

/-- A chart velocity that pairs nonzero with some gauge tangent loses strictly more than
its length: the one-parameter family `r • ω` beats the ambient mass. -/
theorem horizontalSq_lt_fieldMass_of_pairing_ne (g : ℝ) (A V : Field) (ω : Gauge)
    (hω : fieldPair V (gauss g A ω) ≠ 0) :
    horizontalSq g A V < fieldMass V := by
  set δ := fieldPair V (gauss g A ω)
  set F := fieldMass (gauss g A ω)
  have hF0 : 0 ≤ F := fieldMass_nonneg' _
  have hcost : tangentCost g A V ((δ / (F + 1)) • ω) < fieldMass V := by
    rw [tangentCost_eq_pair, gauss_smul', fieldMass_smul, fieldPair_smul_right']
    have hpos : (0 : ℝ) < F + 1 := by linarith
    have hδ2 : 0 < δ ^ 2 := sq_pos_of_ne_zero hω
    have hkey : (δ / (F + 1)) ^ 2 * F - 2 * (δ / (F + 1) * δ) < 0 := by
      have hsq : (0 : ℝ) < (F + 1) ^ 2 := by positivity
      have hF2 : (0 : ℝ) < F + 2 := by linarith
      field_simp
      nlinarith [mul_pos hδ2 hsq, mul_pos hδ2 hF2]
    linarith
  calc horizontalSq g A V ≤ tangentCost g A V ((δ / (F + 1)) • ω) :=
        ciInf_le ⟨0, Set.forall_mem_range.mpr fun _ => tangentCost_nonneg' g A V _⟩ _
    _ < fieldMass V := hcost

/-- Off the connection direction the aligned chart's velocity loses length to the gauge
quotient at nonzero coupling. -/
theorem horizontalSq_alignedVelocity_lt (g s t R b : ℝ) (p : Fin 3 → ℝ)
    (hg : g ≠ 0) (hp : p ⨯₃ alignedAmplitude b t R ≠ 0) :
    horizontalSq g (fourStream alignedProfile s t R b) (alignedVelocity p) <
      fieldMass (alignedVelocity p) := by
  classical
  set c := p ⨯₃ alignedAmplitude b t R with hc
  have hcne : c ≠ 0 := hp
  have hsum_pos : 0 < ∑ a, c a ^ 2 := by
    obtain ⟨k, hk⟩ : ∃ k, c k ≠ 0 := by
      by_contra h
      exact hcne (funext fun k => by
        by_contra hk
        exact h ⟨k, hk⟩)
    exact Finset.sum_pos' (fun a _ => sq_nonneg (c a)) ⟨k, Finset.mem_univ k,
      by positivity⟩
  let η : Gauge := fun k => c k • streamCutoff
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
  have hpair : fieldPair (alignedVelocity p)
      (gauss g (fourStream alignedProfile s t R b) η) =
        g * ((∑ a, c a ^ 2) * alignedMass) := by
    rw [fieldPair_alignedVelocity_gauss]
    congr 1
    have hpt : (fun x : Space => streamWeight x * (∑ a, η a x * c a)) =
        fun x => (∑ a, c a ^ 2) * (streamWeight x * streamCutoff x) := by
      funext x
      rw [Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro a _
      simp only [η, SchwartzMap.smul_apply, smul_eq_mul]
      ring
    rw [hpt, integral_const_mul]
    congr 1
    rw [alignedMass_eq_integral]
    apply integral_congr_ae
    filter_upwards with x
    exact hWχ x
  have hne : fieldPair (alignedVelocity p)
      (gauss g (fourStream alignedProfile s t R b) η) ≠ 0 := by
    rw [hpair]
    exact mul_ne_zero hg (mul_ne_zero hsum_pos.ne' alignedMass_pos.ne')
  exact horizontalSq_lt_fieldMass_of_pairing_ne g _ _ η hne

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

end
end BookProof.YangMillsGaussDilation
