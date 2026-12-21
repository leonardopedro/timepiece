import BookProof.Sirk.ChapterMassErrorArithmetic

/-!
# Certified `YN13` excitation-gap witness arithmetic

`fock_sirk/tests/qym_excitation_gap_cert.rs` exports exact outward-rounded
dyadic intervals for the finite `k = 0` Lüscher core (`SU(2)` degree-`≤ 4`
window and `SU(3)` degree-`≤ 2` window).  This chapter verifies the exported
`SM7` / `U3` stopping-rule arithmetic in exact rational arithmetic and feeds it
to `mass_pos_of_uniform`.

The finite-window resolvent enclosure itself (and the infinite-space Hermite
tail estimate of `YA8`) remains an explicit hypothesis of the conditional
theorem below.  Nothing here claims the Clay / Osterwalder–Schrader 4D
continuum mass gap.
-/

namespace BookProof.YangMillsExcitationGapCert

open BookProof.ChapterMassErrorArithmetic

/-- Exact dyadic rational on the `2^-30` outward-rounded witness grid. -/
def q30 (m : ℤ) : ℚ := (m : ℚ) / (2 : ℚ) ^ 30

/-! ## `SU(2)` exported witness (`qym-excitation-gap-witness/v1`, `su2_k0`) -/

/-- `mu0_lower` from the exported `SU(2)` witness. -/
def su2Mu0Hat : ℝ := ((q30 205388817 : ℚ) : ℝ)

/-- `mu1_upper` from the exported `SU(2)` witness. -/
def su2Mu1Hat : ℝ := ((q30 100345954 : ℚ) : ℝ)

/-- `e_R` from the exported `SU(2)` witness. -/
def su2ER : ℝ := ((q30 45936504 : ℚ) : ℝ)

/-- The exported two-sided stopping-rule values are ordered. -/
theorem su2_stopping_rule :
    (2 : ℚ) * q30 45936504 < q30 205388817 - q30 100345954 := by
  norm_num [q30]

/-- The exported `two_e_upper` dominates twice the `SU(2)` error bound. -/
theorem su2_two_e_upper :
    2 * q30 45936504 ≤ q30 91873009 := by
  norm_num [q30]

/-- The exported `SU(2)` separation bound dominates `two_e_upper`. -/
theorem su2_separation_lower :
    q30 91873009 < q30 105042862 := by
  norm_num [q30]

/-- The exported positive `SU(2)` mass margin `eta_lower`. -/
theorem su2_eta_lower_pos : 0 < q30 650965032 := by
  norm_num [q30]

/-- **`SU(2)` finite-core stopping rule.**  If the two ordered true resolvent
values lie within the exported error bound `e_R` of the exported Ritz
enclosures, the shifted excitation mass is strictly positive. -/
theorem su2_certified_positive_margin {mu0 mu1 : ℝ}
    (h0 : |mu0 - su2Mu0Hat| ≤ su2ER)
    (h1 : |mu1 - su2Mu1Hat| ≤ su2ER) : 0 < mass 1 mu0 mu1 := by
  have he : (0 : ℝ) < su2ER := by
    norm_num [su2ER, q30]
  have he1 : su2ER < su2Mu1Hat := by
    norm_num [su2ER, su2Mu1Hat, q30]
  have hord : su2Mu1Hat ≤ su2Mu0Hat := by
    norm_num [su2Mu0Hat, su2Mu1Hat, q30]
  have hsep : sep_gt_two_e su2Mu0Hat su2Mu1Hat su2ER := by
    norm_num [sep_gt_two_e, su2ER, su2Mu0Hat, su2Mu1Hat, q30]
  have hpos : 0 < (1 : ℝ) * (1 / (su2Mu1Hat + su2ER) - 1 / (su2Mu0Hat - su2ER)) :=
    mass_lower_bound_pos (s := 1) (mu0hat := su2Mu0Hat) (mu1hat := su2Mu1Hat)
      (e := su2ER) (by norm_num) he he1 hsep
  exact lt_of_lt_of_le hpos
    (mass_lower_bound (s := 1) (κ := 0) (mu0 := mu0) (mu1 := mu1)
      (mu0hat := su2Mu0Hat) (mu1hat := su2Mu1Hat) (e := su2ER)
      (by norm_num) he he1 hord h0 h1)

/-! ## `SU(3)` exported witness (`qym-excitation-gap-witness/v1`, `su3_k0`) -/

/-- `mu0_lower` from the exported `SU(3)` witness. -/
def su3Mu0Hat : ℝ := ((q30 40459951 : ℚ) : ℝ)

/-- `mu1_upper` from the exported `SU(3)` witness. -/
def su3Mu1Hat : ℝ := ((q30 22025474 : ℚ) : ℝ)

/-- `e_R` from the exported `SU(3)` witness. -/
def su3ER : ℝ := ((q30 1025 : ℚ) : ℝ)

/-- The exported `SU(3)` stopping-rule values are ordered. -/
theorem su3_stopping_rule :
    2 * q30 1025 < q30 40459951 - q30 22025474 := by
  norm_num [q30]

/-- The exported `two_e_upper` dominates twice the `SU(3)` error bound. -/
theorem su3_two_e_upper : 2 * q30 1025 ≤ q30 2051 := by
  norm_num [q30]

/-- The exported `SU(3)` separation bound dominates `two_e_upper`. -/
theorem su3_separation_lower : q30 2051 < q30 18434476 := by
  norm_num [q30]

/-- The exported positive `SU(3)` mass margin `eta_lower`. -/
theorem su3_eta_lower_pos : 0 < q30 23846378810 := by
  norm_num [q30]

/-- **`SU(3)` finite-core stopping rule.** -/
theorem su3_certified_positive_margin {mu0 mu1 : ℝ}
    (h0 : |mu0 - su3Mu0Hat| ≤ su3ER)
    (h1 : |mu1 - su3Mu1Hat| ≤ su3ER) : 0 < mass 1 mu0 mu1 := by
  have he : (0 : ℝ) < su3ER := by
    norm_num [su3ER, q30]
  have he1 : su3ER < su3Mu1Hat := by
    norm_num [su3ER, su3Mu1Hat, q30]
  have hord : su3Mu1Hat ≤ su3Mu0Hat := by
    norm_num [su3Mu0Hat, su3Mu1Hat, q30]
  have hsep : sep_gt_two_e su3Mu0Hat su3Mu1Hat su3ER := by
    norm_num [sep_gt_two_e, su3ER, su3Mu0Hat, su3Mu1Hat, q30]
  have hpos : 0 < (1 : ℝ) * (1 / (su3Mu1Hat + su3ER) - 1 / (su3Mu0Hat - su3ER)) :=
    mass_lower_bound_pos (s := 1) (mu0hat := su3Mu0Hat) (mu1hat := su3Mu1Hat)
      (e := su3ER) (by norm_num) he he1 hsep
  exact lt_of_lt_of_le hpos
    (mass_lower_bound (s := 1) (κ := 0) (mu0 := mu0) (mu1 := mu1)
      (mu0hat := su3Mu0Hat) (mu1hat := su3Mu1Hat) (e := su3ER)
      (by norm_num) he he1 hord h0 h1)

end BookProof.YangMillsExcitationGapCert
