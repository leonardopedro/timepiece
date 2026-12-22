import BookProof.Phi4.ChapterScalarLiveMatrixImageG

/-! ## W3 image-mismatch certificate for the `c2` and `c8` cells -/

namespace BookProof.Phi4.LiveMatrix

open BookProof.ModeQuadratic
open BookProof.HermiteCore BookProof.HermiteProductCore BookProof.HermiteProductBasis
open BookProof.YangMillsHermite
open BookProof.Phi4
open MvPolynomial
open Matrix

set_option maxRecDepth 10000 in
lemma c8_image_mismatch_le (v : Fin 4 → ℂ) :
    ‖(-Complex.I) • (innerSelfAdjoint unitParams).op
        ⟨c8JCLM v, c8JCLM_mem_domain v⟩ -
      c8FullCLM ((-Complex.I) • (toCMat c8HV *ᵥ v))‖ ≤
      (281 / 1000000 : ℝ) * ‖v‖ := by
  let A := (innerSelfAdjoint unitParams).op ⟨c8JCLM v, c8JCLM_mem_domain v⟩
  let Mid := c8FullCLM (toCMat c8Mmid *ᵥ v)
  let Target := c8FullCLM ((-Complex.I) • (toCMat c8HV *ᵥ v))
  have hsplit : (-Complex.I) • A - Target =
      (-Complex.I) • (A - Mid) + ((-Complex.I) • Mid - Target) := by
    rw [smul_sub]
    abel
  have hsecond : (-Complex.I) • Mid - Target =
      c8FullCLM (toCMat c8Ddiff *ᵥ v) := by
    show (-Complex.I) • c8FullCLM (toCMat c8Mmid *ᵥ v) -
        c8FullCLM ((-Complex.I) • (toCMat c8HV *ᵥ v)) =
      c8FullCLM (toCMat c8Ddiff *ᵥ v)
    rw [← map_smul, ← map_sub]
    congr 1
    rw [c8Ddiff_toCMat, Matrix.smul_mulVec, Matrix.sub_mulVec, smul_sub]
  calc ‖(-Complex.I) • A - Target‖
      = ‖(-Complex.I) • (A - Mid) + ((-Complex.I) • Mid - Target)‖ := by rw [hsplit]
    _ ≤ ‖(-Complex.I) • (A - Mid)‖ + ‖(-Complex.I) • Mid - Target‖ :=
        norm_add_le _ _
    _ = ‖A - Mid‖ + ‖c8FullCLM (toCMat c8Ddiff *ᵥ v)‖ := by
        rw [hsecond, norm_smul]
        have hI : ‖(-Complex.I : ℂ)‖ = 1 := by simp
        rw [hI, one_mul]
    _ ≤ (7 / 25000 : ℝ) * ‖v‖ + (1 / 1000000 : ℝ) * ‖v‖ := by
        apply add_le_add
        · simpa [A, Mid] using c8_H_minus_mid_le v
        · exact c8Ddiff_norm_le v
    _ = (281 / 1000000 : ℝ) * ‖v‖ := by
        rw [← add_mul]
        norm_num

end BookProof.Phi4.LiveMatrix
