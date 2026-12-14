import BookProof.Qym.ChapterYangMillsAlignedDensity
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-! # The aligned chart's Gauss Gram and normalised volume

The two-sided comparison of `ChapterYangMillsAlignedDensity` bounds the aligned chart's
conditional density from both sides but leaves it unnormalised: the chart's own Gram matrix
was the open item. This module settles the Gram. The four chart coordinates are the outer
coordinate `u` and the three aligned colours `(q, v, w)`; their ambient pairings are computed
exactly (`fieldPair_chart_velocity`), so the Gram matrix is `diag(S, M, M, M)` with `S` the
outer packet mass and `M` the aligned mass, and its determinant is `S * M^3`
(`alignedChartGram_det`).

The Gaussian normalisation of that Gram is explicit: the four-dimensional integral of the
ambient weight is `π^2 / √det` (`alignedChart_normalisation`). Integrating the two-sided
density bound against this normalisation turns the comparison into one on normalised
volumes, between the chart volume of the ambient Gram and the chart volume of the aligned
lower form (`alignedStream_density_volume_bounds`). The horizontal form's own eigenvalues are
still only bounded, so the volume is squeezed rather than computed. At vanishing coupling the
squeeze is an equality: `alignedStream_four_horizontalSq_zero` computes the form there,
`h_A(V) = S u^2 + M (v^2+w^2+q^2)`, and `alignedStream_volume_zero_coupling` reads the
chart's normalised volume off as the ambient Gauss normalisation.
-/

namespace BookProof.YangMillsGaussDilation

open MeasureTheory
open scoped Matrix Topology

noncomputable section

theorem fieldPair_smul_right' (r : ℝ) (V W : Field) : fieldPair V (r • W) = r * fieldPair V W := by
  rw [fieldPair_comm V (r • W), fieldPair_smul_left, fieldPair_comm W V]

/-- Colour Gram of the aligned velocity: the pairing is the Euclidean product of the
coefficient vectors times the aligned mass. -/
theorem fieldPair_alignedVelocity (p q : Fin 3 → ℝ) :
    fieldPair (alignedVelocity p) (alignedVelocity q) = (∑ j, p j * q j) * alignedMass := by
  have h (j : Fin 3) : fieldPair (alignedVelocity p) (alignedTest j) = p j * alignedMass := by
    simpa [alignedMass] using fieldPair_alignedVelocity_test p j
  rw [show alignedVelocity q = ∑ j, q j • alignedTest j from alignedVelocity_eq_sum q,
    Fin.sum_univ_three]
  rw [fieldPair_add_right, fieldPair_add_right, fieldPair_smul_right', fieldPair_smul_right',
    fieldPair_smul_right', h, h, h]
  rw [Fin.sum_univ_three]
  ring

/-- The outer packet mass scales the pure outer direction. -/
theorem streamChart_eq_smul (u : ℝ) : streamChart u 0 0 = u • streamChart 1 0 0 := by
  funext i a
  fin_cases a <;> simp [streamChart, Matrix.cons_val]

/-- The outer packet pairs with no aligned colour velocity. -/
theorem fieldPair_outer_alignedVelocity (u : ℝ) (q : Fin 3 → ℝ) :
    fieldPair (streamChart u 0 0) (alignedVelocity q) = 0 := by
  have hsum : alignedVelocity q =
      ∑ j, q j • alignedTest j := alignedVelocity_eq_sum q
  rw [hsum, Fin.sum_univ_three]
  rw [fieldPair_add_right, fieldPair_add_right, fieldPair_smul_right', fieldPair_smul_right',
    fieldPair_smul_right']
  have h (j : Fin 3) : fieldPair (streamChart u 0 0) (alignedTest j) = 0 := by
    have hb : alignedTest j = alignedVelocity (fun k => if k = j then (1:ℝ) else 0) := by
      funext i a
      by_cases ha : a = j <;> simp [alignedTest, alignedVelocity, ha]
    rw [hb]
    have hv : (![if (0:Fin 3) = j then (1:ℝ) else 0, if (1:Fin 3) = j then 1 else 0,
        if (2:Fin 3) = j then 1 else 0] : Fin 3 → ℝ) = fun k => if k = j then 1 else 0 := by
      funext k
      fin_cases k <;> simp
    have hzero := fieldPair_outer_velocity (u := 1) (v := if (1:Fin 3) = j then (1:ℝ) else 0)
      (w := if (2:Fin 3) = j then 1 else 0) (q := if (0:Fin 3) = j then 1 else 0)
    rw [hv] at hzero
    rw [streamChart_eq_smul, fieldPair_smul_left, hzero, mul_zero]
  rw [h, h, h]
  ring

/-- The chart Gram form: outer coordinate times itself plus the aligned colour block. -/
theorem fieldPair_chart_velocity (u u' : ℝ) (p q : Fin 3 → ℝ) :
    fieldPair (streamChart u 0 0 + alignedVelocity p) (streamChart u' 0 0 + alignedVelocity q) =
      fieldMass (colourPart 0 (streamField outerStream)) * (u * u') +
        (∑ j, p j * q j) * alignedMass := by
  rw [fieldPair_add_left, fieldPair_add_right, fieldPair_add_right]
  have hs : fieldPair (streamChart u 0 0) (streamChart u' 0 0) =
      fieldMass (colourPart 0 (streamField outerStream)) * (u * u') := by
    have h0 : streamChart u 0 0 = u • streamChart 1 0 0 := streamChart_eq_smul u
    have h1 : streamChart u' 0 0 = u' • streamChart 1 0 0 := streamChart_eq_smul u'
    rw [h0, h1, fieldPair_smul_left, fieldPair_smul_right', fieldPair_self, streamChart_mass]
    ring
  have h1 : fieldPair (streamChart u 0 0) (alignedVelocity q) = 0 :=
    fieldPair_outer_alignedVelocity u q
  have h2 : fieldPair (alignedVelocity p) (streamChart u' 0 0) = 0 := by
    rw [fieldPair_comm]
    exact fieldPair_outer_alignedVelocity u' p
  have h3 : fieldPair (alignedVelocity p) (alignedVelocity q) = (∑ j, p j * q j) * alignedMass :=
    fieldPair_alignedVelocity p q
  rw [hs, h1, h2, h3]
  ring

/-- The aligned chart's Gauss Gram in the four chart coordinates: the outer packet mass
and three copies of the aligned mass. -/
def alignedChartGram (S M : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal ![S, M, M, M]

theorem alignedChartGram_det (S M : ℝ) :
    (alignedChartGram S M).det = S * M ^ 3 := by
  rw [alignedChartGram, Matrix.det_diagonal]
  simp [Fin.prod_univ_four]
  ring

/-! ## Gaussian normalisation of the chart -/

theorem integral_exp_neg_sq_mul (b : ℝ) :
    ∫ x : ℝ, Real.exp (-(b * x ^ 2)) = Real.sqrt (Real.pi / b) := by
  simpa [neg_mul] using integral_gaussian b

theorem integrable_exp_neg_sq_mul {b : ℝ} (hb : 0 < b) :
    Integrable fun x : ℝ => Real.exp (-(b * x ^ 2)) := by
  simpa [neg_mul] using integrable_exp_neg_mul_sq hb

theorem integral_exp_neg_two (c : ℝ) :
    ∫ z : ℝ × ℝ, Real.exp (-(c * (z.1 ^ 2 + z.2 ^ 2))) =
      Real.sqrt (Real.pi / c) ^ 2 := by
  have hsplit : (fun z : ℝ × ℝ => Real.exp (-(c * (z.1 ^ 2 + z.2 ^ 2)))) =
      fun z => Real.exp (-(c * z.1 ^ 2)) * Real.exp (-(c * z.2 ^ 2)) := by
    funext z
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hsplit]
  rw [show (volume : Measure (ℝ × ℝ)) = Measure.prod volume volume from rfl]
  rw [integral_prod_mul (f := fun x : ℝ => Real.exp (-(c * x ^ 2)))
    (g := fun y : ℝ => Real.exp (-(c * y ^ 2))), integral_exp_neg_sq_mul]
  ring

theorem integral_exp_neg_three (c : ℝ) :
    ∫ z : ℝ × (ℝ × ℝ), Real.exp (-(c * (z.1 ^ 2 + z.2.1 ^ 2 + z.2.2 ^ 2))) =
      Real.sqrt (Real.pi / c) ^ 3 := by
  have hsplit :
      (fun z : ℝ × (ℝ × ℝ) => Real.exp (-(c * (z.1 ^ 2 + z.2.1 ^ 2 + z.2.2 ^ 2)))) =
        fun z => Real.exp (-(c * z.1 ^ 2)) *
          Real.exp (-(c * (z.2.1 ^ 2 + z.2.2 ^ 2))) := by
    funext z
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hsplit]
  rw [show (volume : Measure (ℝ × (ℝ × ℝ))) = Measure.prod volume volume from rfl]
  rw [integral_prod_mul (f := fun x : ℝ => Real.exp (-(c * x ^ 2)))
    (g := fun y : ℝ × ℝ => Real.exp (-(c * (y.1 ^ 2 + y.2 ^ 2)))),
    integral_exp_neg_sq_mul, integral_exp_neg_two]
  ring

theorem integral_exp_neg_four (S M : ℝ) :
    ∫ z : ℝ × (ℝ × (ℝ × ℝ)),
      Real.exp (-(S * z.1 ^ 2 + M * (z.2.1 ^ 2 + z.2.2.1 ^ 2 + z.2.2.2 ^ 2))) =
      Real.sqrt (Real.pi / S) * Real.sqrt (Real.pi / M) ^ 3 := by
  have hsplit : (fun z : ℝ × (ℝ × (ℝ × ℝ)) =>
      Real.exp (-(S * z.1 ^ 2 + M * (z.2.1 ^ 2 + z.2.2.1 ^ 2 + z.2.2.2 ^ 2)))) =
      fun z => Real.exp (-(S * z.1 ^ 2)) *
        Real.exp (-(M * (z.2.1 ^ 2 + z.2.2.1 ^ 2 + z.2.2.2 ^ 2))) := by
    funext z
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hsplit]
  rw [show (volume : Measure (ℝ × (ℝ × (ℝ × ℝ)))) = Measure.prod volume volume from rfl]
  rw [integral_prod_mul (f := fun x : ℝ => Real.exp (-(S * x ^ 2)))
    (g := fun y : ℝ × (ℝ × ℝ) =>
      Real.exp (-(M * (y.1 ^ 2 + y.2.1 ^ 2 + y.2.2 ^ 2)))),
    integral_exp_neg_sq_mul, integral_exp_neg_three]

theorem integrable_exp_neg_two {c : ℝ} (hc : 0 < c) :
    Integrable (fun z : ℝ × ℝ => Real.exp (-(c * (z.1 ^ 2 + z.2 ^ 2)))) := by
  have hsplit : (fun z : ℝ × ℝ => Real.exp (-(c * (z.1 ^ 2 + z.2 ^ 2)))) =
      fun z => Real.exp (-(c * z.1 ^ 2)) * Real.exp (-(c * z.2 ^ 2)) := by
    funext z
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hsplit, show (volume : Measure (ℝ × ℝ)) = Measure.prod volume volume from rfl]
  exact Integrable.mul_prod (integrable_exp_neg_sq_mul hc) (integrable_exp_neg_sq_mul hc)

theorem integrable_exp_neg_three {c : ℝ} (hc : 0 < c) :
    Integrable (fun z : ℝ × (ℝ × ℝ) => Real.exp (-(c * (z.1 ^ 2 + z.2.1 ^ 2 + z.2.2 ^ 2)))) := by
  have hsplit :
      (fun z : ℝ × (ℝ × ℝ) => Real.exp (-(c * (z.1 ^ 2 + z.2.1 ^ 2 + z.2.2 ^ 2)))) =
        fun z => Real.exp (-(c * z.1 ^ 2)) *
          Real.exp (-(c * (z.2.1 ^ 2 + z.2.2 ^ 2))) := by
    funext z
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hsplit, show (volume : Measure (ℝ × (ℝ × ℝ))) = Measure.prod volume volume from rfl]
  exact Integrable.mul_prod (integrable_exp_neg_sq_mul hc) (integrable_exp_neg_two hc)

theorem integrable_exp_neg_four {S M : ℝ} (hS : 0 < S) (hM : 0 < M) :
    Integrable (fun z : ℝ × (ℝ × (ℝ × ℝ)) =>
      Real.exp (-(S * z.1 ^ 2 + M * (z.2.1 ^ 2 + z.2.2.1 ^ 2 + z.2.2.2 ^ 2)))) := by
  have hsplit : (fun z : ℝ × (ℝ × (ℝ × ℝ)) =>
      Real.exp (-(S * z.1 ^ 2 + M * (z.2.1 ^ 2 + z.2.2.1 ^ 2 + z.2.2.2 ^ 2)))) =
      fun z => Real.exp (-(S * z.1 ^ 2)) *
        Real.exp (-(M * (z.2.1 ^ 2 + z.2.2.1 ^ 2 + z.2.2.2 ^ 2))) := by
    funext z
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hsplit, show (volume : Measure (ℝ × (ℝ × (ℝ × ℝ)))) = Measure.prod volume volume
    from rfl]
  exact Integrable.mul_prod (integrable_exp_neg_sq_mul hS) (integrable_exp_neg_three hM)


/-! ## The chart's own normalised volume -/

theorem alignedChart_normalisation {S M : ℝ} (hS : 0 < S) (hM : 0 < M) :
    ∫ z : ℝ × (ℝ × (ℝ × ℝ)),
      Real.exp (-(S * z.1 ^ 2 + M * (z.2.1 ^ 2 + z.2.2.1 ^ 2 + z.2.2.2 ^ 2))) =
      Real.pi ^ 2 / Real.sqrt ((alignedChartGram S M).det) := by
  rw [integral_exp_neg_four, alignedChartGram_det]
  have hS' : (0 : ℝ) < Real.sqrt S := Real.sqrt_pos.mpr hS
  have hM' : (0 : ℝ) < Real.sqrt M := Real.sqrt_pos.mpr hM
  have hpi : (0 : ℝ) ≤ Real.pi := Real.pi_pos.le
  rw [show M ^ 3 = M * M ^ 2 by ring, Real.sqrt_mul hS.le, Real.sqrt_mul hM.le,
    Real.sqrt_sq_eq_abs, abs_of_pos hM]
  rw [Real.sqrt_div hpi, Real.sqrt_div hpi]
  field_simp
  have hp : Real.sqrt Real.pi ^ 2 = Real.pi := Real.sq_sqrt hpi
  have hp4 : Real.sqrt Real.pi ^ 4 = Real.pi ^ 2 := by nlinarith [hp]
  have hm : Real.sqrt M ^ 2 = M := Real.sq_sqrt hM.le
  rw [hp4, hm]
  ring

/-- The aligned chart's unnormalised conditional density, read as a normalised volume over
the four chart coordinates: the chart volume `π² / √det` of the ambient Gauss Gram bounds it
from below, and the chart volume of the aligned lower form bounds it from above. -/
theorem alignedStream_density_volume_bounds (g s t R b : ℝ) :
    let S := fieldMass (colourPart 0 (streamField outerStream))
    let M := alignedMass
    let D := 1 / Real.sqrt M + 61 * alignedB * |g| * vecNorm (alignedAmplitude b t R) / M
    ENNReal.ofReal (Real.pi ^ 2 / Real.sqrt ((alignedChartGram S M).det)) ≤
        ∫⁻ z : ℝ × (ℝ × (ℝ × ℝ)), ENNReal.ofReal
          (Real.exp (-horizontalSq g (fourStream alignedProfile s t R b)
            (fourStream alignedProfile z.1 z.2.1 z.2.2.1 z.2.2.2))) ∧
      (∫⁻ z : ℝ × (ℝ × (ℝ × ℝ)), ENNReal.ofReal
          (Real.exp (-horizontalSq g (fourStream alignedProfile s t R b)
            (fourStream alignedProfile z.1 z.2.1 z.2.2.1 z.2.2.2)))) ≤
        ENNReal.ofReal (Real.pi ^ 2 / Real.sqrt ((alignedChartGram S (1 / D ^ 2)).det)) := by
  intro S M D
  have hS : 0 < S := nestedStreamPlane_masses_pos.1
  have hM : 0 < M := alignedMass_pos
  have hD : 0 < D := by
    have h1 : 0 < 1 / Real.sqrt M := one_div_pos.mpr (Real.sqrt_pos.mpr hM)
    have hB : 0 ≤ alignedB := Real.sqrt_nonneg _
    have h2 : 0 ≤ 61 * alignedB * |g| * vecNorm (alignedAmplitude b t R) / M := by
      apply div_nonneg _ hM.le
      exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hB) (abs_nonneg g)) (vecNorm_nonneg _)
    linarith
  have hMpos : 0 < 1 / D ^ 2 := one_div_pos.mpr (pow_pos hD 2)
  have hle (z : ℝ × (ℝ × (ℝ × ℝ))) :
      Real.exp (-(S * z.1 ^ 2 + M * (z.2.1 ^ 2 + z.2.2.1 ^ 2 + z.2.2.2 ^ 2))) ≤
        Real.exp (-horizontalSq g (fourStream alignedProfile s t R b)
          (fourStream alignedProfile z.1 z.2.1 z.2.2.1 z.2.2.2)) :=
    Real.exp_le_exp.mpr (by
      dsimp only [S, M]
      linarith [(alignedStream_four_direction_bounds g s t R b z.1 z.2.1
        z.2.2.1 z.2.2.2).2])
  have hge (z : ℝ × (ℝ × (ℝ × ℝ))) :
      Real.exp (-horizontalSq g (fourStream alignedProfile s t R b)
          (fourStream alignedProfile z.1 z.2.1 z.2.2.1 z.2.2.2)) ≤
        Real.exp (-(S * z.1 ^ 2 +
          (1 / D ^ 2) * (z.2.1 ^ 2 + z.2.2.1 ^ 2 + z.2.2.2 ^ 2))) := by
    have hdiv : (z.2.2.2 ^ 2 + z.2.1 ^ 2 + z.2.2.1 ^ 2) / D ^ 2 =
        (1 / D ^ 2) * (z.2.1 ^ 2 + z.2.2.1 ^ 2 + z.2.2.2 ^ 2) := by
      rw [div_eq_mul_inv]
      ring
    have h := (alignedStream_four_direction_bounds g s t R b z.1 z.2.1 z.2.2.1 z.2.2.2).1
    rw [hdiv] at h
    exact Real.exp_le_exp.mpr (by dsimp only [S]; linarith)
  exact ⟨by
    calc ENNReal.ofReal (Real.pi ^ 2 / Real.sqrt ((alignedChartGram S M).det))
        = ENNReal.ofReal (∫ z : ℝ × (ℝ × (ℝ × ℝ)),
            Real.exp (-(S * z.1 ^ 2 + M * (z.2.1 ^ 2 + z.2.2.1 ^ 2 + z.2.2.2 ^ 2)))) := by
          rw [alignedChart_normalisation hS hM]
      _ = ∫⁻ z : ℝ × (ℝ × (ℝ × ℝ)), ENNReal.ofReal
            (Real.exp (-(S * z.1 ^ 2 + M * (z.2.1 ^ 2 + z.2.2.1 ^ 2 + z.2.2.2 ^ 2)))) :=
          ofReal_integral_eq_lintegral_ofReal (integrable_exp_neg_four hS hM)
            (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le)
      _ ≤ _ := lintegral_mono fun z => ENNReal.ofReal_le_ofReal (hle z), by
    calc (∫⁻ z : ℝ × (ℝ × (ℝ × ℝ)), ENNReal.ofReal
          (Real.exp (-horizontalSq g (fourStream alignedProfile s t R b)
            (fourStream alignedProfile z.1 z.2.1 z.2.2.1 z.2.2.2))))
        ≤ ∫⁻ z : ℝ × (ℝ × (ℝ × ℝ)), ENNReal.ofReal
            (Real.exp (-(S * z.1 ^ 2 +
              (1 / D ^ 2) * (z.2.1 ^ 2 + z.2.2.1 ^ 2 + z.2.2.2 ^ 2)))) :=
          lintegral_mono fun z => ENNReal.ofReal_le_ofReal (hge z)
      _ = ENNReal.ofReal (∫ z : ℝ × (ℝ × (ℝ × ℝ)),
            Real.exp (-(S * z.1 ^ 2 +
              (1 / D ^ 2) * (z.2.1 ^ 2 + z.2.2.1 ^ 2 + z.2.2.2 ^ 2)))) :=
          (ofReal_integral_eq_lintegral_ofReal (integrable_exp_neg_four hS hMpos)
            (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le)).symm
      _ = ENNReal.ofReal (Real.pi ^ 2 /
            Real.sqrt ((alignedChartGram S (1 / D ^ 2)).det)) := by
          rw [alignedChart_normalisation hS hMpos]⟩

/-! ## The horizontal form's own eigenvalue at vanishing coupling -/

theorem one_div_sqrt_alignedMass_sq :
    1 / (1 / Real.sqrt alignedMass) ^ 2 = alignedMass := by
  have hM := alignedMass_pos
  rw [div_pow, one_pow, Real.sq_sqrt hM.le, one_div_one_div]

theorem one_div_alignedLowerForm_sq (b t R : ℝ) :
    1 / (1 / Real.sqrt alignedMass + 61 * alignedB * |(0 : ℝ)| *
      vecNorm (alignedAmplitude b t R) / alignedMass) ^ 2 = alignedMass := by
  have hsum : 1 / Real.sqrt alignedMass + 61 * alignedB * |(0 : ℝ)| *
      vecNorm (alignedAmplitude b t R) / alignedMass = 1 / Real.sqrt alignedMass := by
    rw [abs_zero]
    ring
  rw [hsum]
  exact one_div_sqrt_alignedMass_sq

/-- At zero coupling the horizontal form is computed, not squeezed: the aligned gauge
quotient is the ambient mass of the same four-coordinate velocity. -/
theorem alignedStream_four_horizontalSq_zero (s t R b u v w q : ℝ) :
    horizontalSq 0 (fourStream alignedProfile s t R b)
        (fourStream alignedProfile u v w q) =
      fieldMass (colourPart 0 (streamField outerStream)) * u ^ 2 +
        alignedMass * (v ^ 2 + w ^ 2 + q ^ 2) := by
  have h := alignedStream_four_direction_bounds 0 s t R b u v w q
  dsimp only at h
  obtain ⟨hlow, hup⟩ := h
  have hD : (q ^ 2 + v ^ 2 + w ^ 2) /
      (1 / Real.sqrt alignedMass + 61 * alignedB * |(0 : ℝ)| *
        vecNorm (alignedAmplitude b t R) / alignedMass) ^ 2 =
      alignedMass * (q ^ 2 + v ^ 2 + w ^ 2) := by
    rw [div_eq_mul_inv, ← one_div, one_div_alignedLowerForm_sq b t R]
    ring
  rw [hD] at hlow
  linarith

/-- With the coupling switched off the normalised-volume squeeze collapses to one value:
the chart's conditional density integrates to the ambient Gauss normalisation. -/
theorem alignedStream_volume_zero_coupling (s t R b : ℝ) :
    ∫⁻ z : ℝ × (ℝ × (ℝ × ℝ)), ENNReal.ofReal
        (Real.exp (-horizontalSq 0 (fourStream alignedProfile s t R b)
          (fourStream alignedProfile z.1 z.2.1 z.2.2.1 z.2.2.2))) =
      ENNReal.ofReal (Real.pi ^ 2 / Real.sqrt
        ((alignedChartGram (fieldMass (colourPart 0 (streamField outerStream)))
          alignedMass).det)) := by
  have h := alignedStream_density_volume_bounds 0 s t R b
  dsimp only at h
  obtain ⟨hlow, hup⟩ := h
  rw [one_div_alignedLowerForm_sq b t R] at hup
  exact le_antisymm hup hlow

end
end BookProof.YangMillsGaussDilation
