import BookProof.Qym.ChapterYangMillsAlignedBound

/-! # Two-sided comparison for the aligned four-coordinate chart

The aligned chart `fourStream alignedProfile s t R b` carries the four velocity
coordinates `(u, v, w, q)` of `(s, t, R, b)`. Its horizontal form splits off the outer
coordinate, and the three aligned colours keep the uniform lower bound of
`alignedStream_lower_bound` together with the ambient upper bound. Both sides hold at
every frozen amplitude, so the conditional-density comparison does not depend on a
one-generator reference that collapses along the fibre.
-/

namespace BookProof.YangMillsGaussDilation

open MeasureTheory LineDeriv
open scoped SchwartzMap Matrix Topology

noncomputable section

/-! ## Bilinearity of the ambient pairing -/

theorem fieldPair_comm (V W : Field) : fieldPair V W = fieldPair W V := by
  simp only [fieldPair_eq_integral]
  congr 1
  funext x
  simp_rw [mul_comm (V _ _ x) (W _ _ x)]

theorem fieldPair_add_left (V W Y : Field) :
    fieldPair (V + W) Y = fieldPair V Y + fieldPair W Y := by
  have he : (V + W) - W = V := by
    funext i a
    ext x
    simp
  have h := fieldPair_sub_left (V + W) W Y
  rw [he] at h
  linarith

theorem fieldPair_add_right (V W Y : Field) :
    fieldPair V (W + Y) = fieldPair V W + fieldPair V Y := by
  rw [fieldPair_comm V (W + Y), fieldPair_add_left, fieldPair_comm W V,
    fieldPair_comm Y V]

theorem fieldMass_add (V W : Field) :
    fieldMass (V + W) = fieldMass V + fieldMass W + 2 * fieldPair V W := by
  have he : (V + W) - W = V := by
    funext i a
    ext x
    simp
  have h := fieldMass_sub (V + W) W
  rw [he, fieldPair_add_left, fieldPair_self] at h
  linarith

private theorem gauss_zero (g : ℝ) (A : Field) : gauss g A (0 : Gauge) = 0 := by
  funext i a
  ext x
  fin_cases a <;> simp [gauss, bracket_apply, cross_apply, Matrix.cons_val]

theorem tangentCost_zero (g : ℝ) (A V : Field) : tangentCost g A V 0 = fieldMass V := by
  simp [tangentCost, gauss_zero, fieldMass, mass]

/-! ## The aligned four-coordinate chart -/

theorem alignedProfile_divergenceFree : DivergenceFree (firstPacket alignedProfile) := by
  intro a
  fin_cases a
  · simpa [firstPacket, Matrix.cons_val] using streamField_divergenceFree testStream 1
  · simp [firstPacket]
  · simp [firstPacket]

/-- The outer velocity pairs with nothing at the aligned connection. -/
theorem fieldPair_outer_aligned (g s t R b u : ℝ) (η : Gauge) :
    fieldPair (streamChart u 0 0) (gauss g (fourStream alignedProfile s t R b) η) = 0 := by
  have h0 : streamChart u 0 0 = fourStream alignedProfile u 0 0 0 := by
    funext i a
    fin_cases a <;> simp [fourStream, streamChart, Matrix.cons_val]
  rw [h0]
  have h := fourStream_rotation_pair (Z := alignedProfile) alignedProfile_divergenceFree
    g s t R b u 0 0 0 η
  simpa [alignedProfile, streamWeight, Fin.sum_univ_three] using h

/-- The outer velocity is ambiently orthogonal to the three aligned colours. -/
theorem fieldPair_outer_velocity (u v w q : ℝ) :
    fieldPair (streamChart u 0 0) (alignedVelocity ![q, v, w]) = 0 := by
  apply fieldPair_zero_of_pointwise
  intro x
  have h := streamSpatial_pair_zero x
  simp only [Fin.sum_univ_three] at h
  simp only [Fin.sum_univ_three, streamChart, alignedVelocity, alignedProfile,
    Matrix.cons_val, SchwartzMap.smul_apply, smul_eq_mul]
  linear_combination (u * q) * h

/-- The horizontal form of any four-coordinate aligned velocity splits off the outer
coordinate, whose gauge pairing vanishes. -/
theorem alignedStream_tangentCost_split (g s t R b u v w q : ℝ) (η : Gauge) :
    tangentCost g (fourStream alignedProfile s t R b) (fourStream alignedProfile u v w q) η =
      fieldMass (streamChart u 0 0) +
        tangentCost g (fourStream alignedProfile s t R b) (alignedVelocity ![q, v, w]) η := by
  have hV : fourStream alignedProfile u v w q =
      streamChart u 0 0 + alignedVelocity ![q, v, w] := by
    funext i a
    fin_cases a <;>
      simp [fourStream, firstPacket, streamChart, alignedVelocity, alignedProfile,
        Matrix.cons_val]
  rw [hV, tangentCost_eq_pair, tangentCost_eq_pair,
    fieldMass_add, fieldPair_add_left, fieldPair_outer_aligned, fieldPair_outer_velocity]
  ring

theorem alignedStream_horizontalSq_split (g s t R b u v w q : ℝ) :
    horizontalSq g (fourStream alignedProfile s t R b) (fourStream alignedProfile u v w q) =
      fieldMass (streamChart u 0 0) +
        horizontalSq g (fourStream alignedProfile s t R b) (alignedVelocity ![q, v, w]) := by
  let A := fourStream alignedProfile s t R b
  let V := alignedVelocity ![q, v, w]
  have hbdd : BddBelow (Set.range fun η : Gauge => tangentCost g A V η) :=
    ⟨0, Set.forall_mem_range.mpr fun η =>
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        integral_nonneg fun _ => sq_nonneg _⟩
  unfold horizontalSq
  rw [iInf_congr fun η => alignedStream_tangentCost_split g s t R b u v w q η]
  rw [show (fun η : Gauge => fieldMass (streamChart u 0 0) + tangentCost g A V η) =
      fun η => tangentCost g A V η + fieldMass (streamChart u 0 0) from
    funext fun _ => by ring]
  rw [← ciInf_add hbdd (fieldMass (streamChart u 0 0))]
  ring

/-- Ambient mass of a four-coordinate aligned velocity. The frozen outer and colour
normalisations `S` and `alignedMass` enter only through the coordinate squares. -/
theorem alignedStream_four_mass (u v w q : ℝ) :
    let S := fieldMass (colourPart 0 (streamField outerStream))
    fieldMass (fourStream alignedProfile u v w q) =
      S * u^2 + alignedMass * (v^2 + w^2 + q^2) := by
  intro S
  have hs : fieldMass (streamChart u 0 0) = S * u^2 := by
    simpa [S] using streamChart_mass u 0 0
  have h := alignedStream_tangentCost_split 0 0 0 0 0 u v w q (0 : Gauge)
  rw [tangentCost_zero, tangentCost_zero, hs, fieldMass_alignedVelocity,
    show (∑ a : Fin 3, (![q, v, w] a)^2) = q^2 + v^2 + w^2 by
      simp [Fin.sum_univ_three]] at h
  linarith

/-- Two-sided comparison of the aligned four-coordinate horizontal form at every frozen
amplitude: the uniform lower bound of `alignedStream_lower_bound` on one side, the
ambient mass of the same velocity on the other. -/
theorem alignedStream_four_direction_bounds (g s t R b u v w q : ℝ) :
    let S := fieldMass (colourPart 0 (streamField outerStream))
    let D := 1 / Real.sqrt alignedMass + 61 * alignedB * |g| *
      vecNorm (alignedAmplitude b t R) / alignedMass
    S * u^2 + (q^2 + v^2 + w^2) / D^2 ≤
        horizontalSq g (fourStream alignedProfile s t R b) (fourStream alignedProfile u v w q) ∧
      horizontalSq g (fourStream alignedProfile s t R b) (fourStream alignedProfile u v w q) ≤
        S * u^2 + alignedMass * (v^2 + w^2 + q^2) := by
  intro S D
  dsimp only [S, D]
  rw [alignedStream_horizontalSq_split]
  have hs : fieldMass (streamChart u 0 0) =
      fieldMass (colourPart 0 (streamField outerStream)) * u^2 := by
    simpa using streamChart_mass u 0 0
  constructor
  · have hlow := alignedStream_lower_bound g s t R b ![q, v, w]
    rw [show (∑ j, (![q, v, w] j)^2) = q^2 + v^2 + w^2 by
      simp [Fin.sum_univ_three]] at hlow
    linarith
  · have hub : horizontalSq g (fourStream alignedProfile s t R b) (alignedVelocity ![q, v, w]) ≤
        fieldMass (alignedVelocity ![q, v, w]) :=
      horizontalSq_le_fieldMass g (fourStream alignedProfile s t R b) _
    rw [fieldMass_alignedVelocity] at hub
    have hsum : (∑ a : Fin 3, (![q, v, w] a)^2) = q^2 + v^2 + w^2 := by
      simp [Fin.sum_univ_three]
    rw [hsum] at hub
    linarith

/-- The aligned chart's conditional density `exp(-h_A V)` compares two-sidedly over the
whole `(s,t)` fibre: it is at least the weight of the aligned lower form and at most the
weight of the ambient mass of the same four-coordinate velocity. -/
theorem alignedStream_density_bounds (g s t R b u v w q : ℝ) :
    let S := fieldMass (colourPart 0 (streamField outerStream))
    let D := 1 / Real.sqrt alignedMass + 61 * alignedB * |g| *
      vecNorm (alignedAmplitude b t R) / alignedMass
    Real.exp (-(S * u^2 + alignedMass * (v^2 + w^2 + q^2))) ≤
        Real.exp
          (-horizontalSq g (fourStream alignedProfile s t R b)
            (fourStream alignedProfile u v w q)) ∧
      Real.exp
          (-horizontalSq g (fourStream alignedProfile s t R b)
            (fourStream alignedProfile u v w q)) ≤
        Real.exp (-(S * u^2 + (q^2 + v^2 + w^2) / D^2)) := by
  intro S D
  obtain ⟨hlow, hup⟩ :=
    alignedStream_four_direction_bounds g s t R b u v w q
  exact ⟨Real.exp_le_exp.mpr (by linarith), Real.exp_le_exp.mpr (by linarith)⟩

end
end BookProof.YangMillsGaussDilation
