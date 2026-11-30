/-
Copyright (c) 2026.  All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import BookProof.Qym.ChapterYangMillsSingleSlotRow
import BookProof.Qym.ChapterYangMillsCoreBasisGates

/-!
# The abelian commutator gate

`ChapterYangMillsQuarticGateRefutation` (via `not_wCommBound_ymHermCol`) settles the weighted
commutator gate in the **negative** for structure constants that are not symmetric in their last two
colour slots, and `ChapterYangMillsSingleSlotRow` shows that the symmetric case *is* the abelian one
(`ymHermCol_eq_ymHermCol_zero_of_symm`).  This module proves the gate for the abelian column, which
closes the symmetric case too.

## Why the weight `(deg+1)²` is the right one for the abelian column

The gate is the weighted row sum

`∀ k, Σ_j ‖col_kj‖ · |w_j² − w_k²|/(w_k w_j) ≤ B`,  `w_k = ((deg (e k) : ℝ) + 1)²`.

Two inputs make it work, and both are sharp facts about the abelian case:

* **The entry bound is `O(deg)`.**  The abelian magnetic polynomial is a pure curl
  (`magPoly_eq_curl_of_symm`), so each magnetic factor is a band operator of radius `1` **and order
  `1`** (`isBandR1_magMulOp_zero`); squaring gives order `2`, and the general band-to-matrix seam
  (`gradedBand_of_isBandR`) then yields `‖col_kj‖ ≤ C·(deg k + 1)`, one power sharper than the
  quartic-row case's `C·(deg+1)²` (`ymHermCol_zero_entry_le`).
* **The weight ratio decays.**  On rows at degree distance `≤ 2`, which is the band of the squared
  abelian operator (`isBandR2_ymPoly_zero`), writing `a = deg k + 1`, `b = deg j + 1` with
  `|b − a| ≤ 2` gives `|b⁴ − a⁴|/(a²b²) ≤ 1024/a` (`ymW_factor_le`).

Their product is `O(1)` per entry, and there are boundedly many entries per row, so
`B = M·1024·C` works (`wCommBound_ymHermCol_zero`).

Everything is `sorry`-free and `axiom`-free.
-/

noncomputable section

namespace BookProof.YangMillsAbelianGate

open BookProof.YangMillsWeightedGates BookProof.FockWeightedSchur
open BookProof.YangMillsBandBounds BookProof.YangMillsHermite BookProof.YangMillsQuartic
open BookProof.YangMillsAbelianEsa BookProof.YangMillsSingleSlotRow
open BookProof.HermiteBand BookProof.HermiteBandHigher BookProof.HermiteProductCore
open BookProof.HermiteProductBasis BookProof.FarisLavine BookProof.NavierStokesFlow
open BookProof.HermiteRelative BookProof.QuadFockEsa

/-! ## The weight ratio inside the band -/

/-- **The arithmetic core of the weight factor.**  For `1 ≤ a`, `1 ≤ b` and `|b − a| ≤ 2`,
`|b⁴ − a⁴| / (a² b²) ≤ 1024 / a`.  The only case distinction is `a < 3`, where crude bounds
(`b < 5`, so both fourth powers are below `625`) replace the asymptotic argument. -/
theorem factor_aux {a b : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hba : |b - a| ≤ 2) :
    |b ^ 4 - a ^ 4| / (a ^ 2 * b ^ 2) ≤ 1024 / a := by
  have ha0 : 0 < a := by linarith
  have hsum0 : 0 ≤ a + b := by
    have h := (abs_le.mp hba).1
    linarith
  have hsq0 : (0:ℝ) ≤ a ^ 2 + b ^ 2 := by positivity
  have hfour : |b ^ 4 - a ^ 4| ≤ 2 * (a + b) * (a ^ 2 + b ^ 2) := by
    have hfact : b ^ 4 - a ^ 4 = (b - a) * (a + b) * (a ^ 2 + b ^ 2) := by ring
    rw [hfact, abs_mul, abs_mul, abs_of_nonneg (a := a + b) hsum0,
      abs_of_nonneg (a := a ^ 2 + b ^ 2) hsq0]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hba hsum0) hsq0
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  rcases le_or_gt 3 a with h3 | h3
  · have hb2 : b ≤ a + 2 := by
      have h := (abs_le.mp hba).2
      linarith
    have hb0 : 0 < b := by linarith
    have hb3 : a / 3 ≤ b := by
      have h := (abs_le.mp hba).1
      linarith
    have hsum : a + b ≤ 8 / 3 * a := by linarith
    have hsq : a ^ 2 + b ^ 2 ≤ (8 / 3 * a) ^ 2 := by nlinarith [hsum, ha0]
    have hbsq : (a / 3) ^ 2 ≤ b ^ 2 := by nlinarith [hb3, hb0]
    have h1 : |b ^ 4 - a ^ 4| * a ≤ 2 * (a + b) * (a ^ 2 + b ^ 2) * a := by
      have h := mul_le_mul_of_nonneg_right hfour (le_of_lt ha0)
      linarith [h]
    have h2 : 2 * (a + b) * (a ^ 2 + b ^ 2) * a ≤ 1024 * a ^ 4 / 27 := by
      have hm : (a + b) * (a ^ 2 + b ^ 2) ≤ (8 / 3 * a) * (8 / 3 * a) ^ 2 :=
        mul_le_mul hsum hsq (by positivity) (by positivity)
      nlinarith [hm, ha0]
    have h3' : 1024 * a ^ 4 / 27 ≤ 1024 * (a ^ 2 * b ^ 2) := by
      nlinarith [hbsq, ha0]
    linarith [h1, h2, h3']
  · have hb5 : b < 5 := by
      have h := (abs_le.mp hba).2
      linarith
    have hb0 : 0 < b := by linarith
    have ha4 : a ^ 4 ≤ 81 := by
      have h := pow_le_pow_left₀ (le_of_lt ha0) (le_of_lt h3) 4
      norm_num at h ⊢
      exact h
    have hb4 : b ^ 4 ≤ 625 := by
      have h := pow_le_pow_left₀ (le_of_lt hb0) (le_of_lt hb5) 4
      norm_num at h ⊢
      exact h
    have hbnd : |b ^ 4 - a ^ 4| ≤ 625 := by
      rw [abs_le]
      constructor <;> nlinarith [ha4, hb4, pow_nonneg (le_of_lt ha0) 4,
        pow_nonneg (le_of_lt hb0) 4]
    have hb2 : 1 ≤ b ^ 2 := by nlinarith [hb]
    have hprod : 1 ≤ a * b ^ 2 := by
      simpa using mul_le_mul ha hb2 zero_le_one (by linarith : (0:ℝ) ≤ a)
    nlinarith [hbnd, hprod, ha0]

/-- **The weight ratio is `O(1/deg)` inside the band.**  At degree distance at most `2` — the band
of the squared abelian Hamiltonian — the factor the gate multiplies the entries by is at most
`1024/(deg k + 1)`. -/
theorem ymW_factor_le {e : ℕ ≃ (Fin 99 →₀ ℕ)} {j k : ℕ}
    (h : (((e j).degree : ℤ) - ((e k).degree : ℤ)).natAbs ≤ 2) :
    |ymW e j ^ 2 - ymW e k ^ 2| / (ymW e k * ymW e j)
      ≤ 1024 / (((e k).degree : ℝ) + 1) := by
  have hjc : (0 : ℝ) ≤ ((e j).degree : ℝ) := Nat.cast_nonneg _
  have hkc : (0 : ℝ) ≤ ((e k).degree : ℝ) := Nat.cast_nonneg _
  have hj : ((e j).degree : ℝ) ≤ ((e k).degree : ℝ) + 2 := by
    have h' : ((e j).degree : ℤ) ≤ ((e k).degree : ℤ) + 2 := by omega
    exact_mod_cast h'
  have hk : ((e k).degree : ℝ) ≤ ((e j).degree : ℝ) + 2 := by
    have h' : ((e k).degree : ℤ) ≤ ((e j).degree : ℤ) + 2 := by omega
    exact_mod_cast h'
  have hwa : ymW e k = (((e k).degree : ℝ) + 1) ^ 2 := rfl
  have hwb : ymW e j = (((e j).degree : ℝ) + 1) ^ 2 := rfl
  have hba : |(((e j).degree : ℝ) + 1) - (((e k).degree : ℝ) + 1)| ≤ 2 := by
    rw [abs_le]
    constructor <;> linarith
  have hmain := factor_aux (a := ((e k).degree : ℝ) + 1) (b := ((e j).degree : ℝ) + 1)
    (by linarith) (by linarith) hba
  have hstyle : ∀ x : ℝ, (x ^ 2) ^ 2 = x ^ 4 := fun x => by ring
  rw [hwa, hwb, hstyle, hstyle]
  exact hmain

/-! ## The abelian band order and the sharp entry bound -/

/-- **The abelian magnetic factor is band of radius `1` and order `1`.**  With `fabc = 0` the
quadratic part is gone, so `magPoly` is the pure curl of `magPoly_eq_curl_of_symm` and only the
linear `∂_jA_{k,a}` monomials remain. -/
theorem isBandR1_magMulOp_zero (i : Fin 3) (a : Fin 8) :
    IsBandR 1 1 (mulOp (magPoly (fun _ _ _ => 0) i a)) := by
  rw [magPoly_eq_curl_of_symm (fun _ _ _ => 0) (fun _ _ _ => rfl)]
  rw [mulOp_sum]
  refine IsBandR.sum _ _ fun j _ => ?_
  rw [mulOp_sum]
  refine IsBandR.sum _ _ fun k _ => ?_
  rw [mulOp_smul]
  refine IsBandR.smul _ ?_
  rw [mulOp_eq_mulXPoly]
  exact isBandR1_mulXPoly _

/-- **The abelian Hamiltonian is a band operator of radius `2` and order `2`.**  Both halves have
order `2`; the magnetic one because its factor, the curl, has order `1`. -/
theorem isBandR2_ymPoly_zero : IsBandR 2 2 (ymPoly (fun _ _ _ => 0)) := by
  rw [ymPoly]
  refine IsBandR.smul _ (IsBandR.add ?_ ?_)
  · refine IsBandR.sum _ _ fun m _ => ?_
    have hmom : IsBandR 1 1 (momOp (ymMomIdx m)) := by
      rw [← momPoly_eq_ymMomOp]
      exact isBandR1_momPoly _
    exact ((hmom.comp hmom).le (by norm_num)).monoR (by norm_num)
  · refine IsBandR.sum _ _ fun m _ => ?_
    exact (isBandR1_magMulOp_zero (decodeSpace m) (decodeColor m)).comp
      (isBandR1_magMulOp_zero (decodeSpace m) (decodeColor m))

/-- **The sharp entry bound for the abelian column**: `‖col_kj‖ ≤ C·(deg k + 1)`, one power
sharper than the `C·(deg+1)²` of the quartic row.  The same seam also gives the band radius `2` and
a uniform bound `M` on the number of entries per row. -/
theorem ymHermCol_zero_graded (e : ℕ ≃ (Fin 99 →₀ ℕ)) :
    ∃ (M : ℕ) (C : ℝ), 0 ≤ C ∧
      (∀ k, (ymHermCol e (fun _ _ _ => 0) k).support.card ≤ M) ∧
      (∀ k, ∀ j ∈ (ymHermCol e (fun _ _ _ => 0) k).support,
        (((e j).degree : ℤ) - ((e k).degree : ℤ)).natAbs ≤ 2) ∧
      (∀ k j, ‖ymHermCol e (fun _ _ _ => 0) k j‖
        ≤ C * (((e k).degree : ℝ) + 1)) := by
  obtain ⟨M, C, hC, hcard, hband, hent⟩ :=
    gradedBand_of_isBandR e isBandR2_ymPoly_zero
  refine ⟨M, C, hC, ?_, ?_, ?_⟩
  · intro k; rw [ymHermCol_eq]; exact hcard k
  · intro k j hj; rw [ymHermCol_eq] at hj; exact hband k j hj
  · intro k j
    have hsq : Real.sqrt (((e k).degree : ℝ) + 1) ^ 2 = ((e k).degree : ℝ) + 1 :=
      Real.sq_sqrt (by positivity)
    rw [ymHermCol_eq, ← hsq]
    exact hent k j

/-! ## The gate -/

/-- **The abelian commutator gate.**  Every entry is at most `C·(deg+1)` and the weight factor at
most `1024/(deg+1)`, so each of the at most `M` entries of a row contributes at most `1024·C`, and
`B = M·1024·C` works. -/
theorem wCommBound_ymHermCol_zero (e : ℕ ≃ (Fin 99 →₀ ℕ)) :
    ∃ B : ℝ, WCommBound (ymW e) (ymHermCol e (fun _ _ _ => 0)) B := by
  obtain ⟨M, C, hC, hcard, hband, hent⟩ := ymHermCol_zero_graded e
  refine ⟨(M : ℝ) * C * 1024, fun k => ?_⟩
  have hdeg : 0 < ((e k).degree : ℝ) + 1 := by positivity
  have hM : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg _
  have hrow : ∀ j ∈ (ymHermCol e (fun _ _ _ => 0) k).support,
      ‖ymHermCol e (fun _ _ _ => 0) k j‖ *
          |ymW e j ^ 2 - ymW e k ^ 2| / (ymW e k * ymW e j)
        ≤ C * 1024 := by
    intro j hj
    have h1 := hent k j
    have h2 := ymW_factor_le (e := e) (hband k j hj)
    have hden : 0 < ymW e k * ymW e j := by
      have hk := ymW_one_le e k
      have hj' := ymW_one_le e j
      nlinarith
    have hfac : 0 ≤ |ymW e j ^ 2 - ymW e k ^ 2| / (ymW e k * ymW e j) :=
      div_nonneg (abs_nonneg _) (le_of_lt hden)
    have hCa : 0 ≤ C * (((e k).degree : ℝ) + 1) := mul_nonneg hC (by linarith)
    have h4 : ‖ymHermCol e (fun _ _ _ => 0) k j‖ *
          (|ymW e j ^ 2 - ymW e k ^ 2| / (ymW e k * ymW e j))
        ≤ (C * (((e k).degree : ℝ) + 1)) * (1024 / (((e k).degree : ℝ) + 1)) :=
      mul_le_mul h1 h2 hfac hCa
    have h5 : (C * (((e k).degree : ℝ) + 1)) * (1024 / (((e k).degree : ℝ) + 1))
        = C * 1024 := by
      field_simp
    rw [h5] at h4
    rw [mul_div_assoc]
    exact h4
  calc ∑ j ∈ (ymHermCol e (fun _ _ _ => 0) k).support,
        ‖ymHermCol e (fun _ _ _ => 0) k j‖ *
          |ymW e j ^ 2 - ymW e k ^ 2| / (ymW e k * ymW e j)
      ≤ ∑ _j ∈ (ymHermCol e (fun _ _ _ => 0) k).support, C * 1024 :=
        Finset.sum_le_sum hrow
    _ = ((ymHermCol e (fun _ _ _ => 0) k).support.card : ℝ) * (C * 1024) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (M : ℝ) * (C * 1024) := by
        have hcard' : ((ymHermCol e (fun _ _ _ => 0) k).support.card : ℝ) ≤ (M : ℝ) := by
          exact_mod_cast hcard k
        exact mul_le_mul_of_nonneg_right hcard' (by positivity)
    _ = (M : ℝ) * C * 1024 := by ring

/-- **The symmetric-`fabc` gate holds**, by the column identity and the abelian gate. -/
theorem wCommBound_of_symm (e : ℕ ≃ (Fin 99 →₀ ℕ)) (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ)
    (hsym : ∀ a b c, fabc a b c = fabc a c b) :
    ∃ B : ℝ, WCommBound (ymW e) (ymHermCol e fabc) B := by
  obtain ⟨B, hB⟩ := wCommBound_ymHermCol_zero e
  refine ⟨B, ?_⟩
  rw [ymHermCol_eq_ymHermCol_zero_of_symm e fabc hsym]
  exact hB

/-- **The gate with an explicit constant.**  No existential remains: the bound is
`M · 1024 · C`, read off the three pieces of band data — the row cardinality `M`, the band radius
`2`, and the coefficient bound `C` of the abelian Hamiltonian's order-`2` band representation. -/
theorem wCommBound_ymHermCol_zero_of_band {M : ℕ} {C : ℝ} (hC : 0 ≤ C)
    (hcard : ∀ k, (ymHermCol e (fun _ _ _ => 0) k).support.card ≤ M)
    (hband : ∀ k, ∀ j ∈ (ymHermCol e (fun _ _ _ => 0) k).support,
      (((e j).degree : ℤ) - ((e k).degree : ℤ)).natAbs ≤ 2)
    (hent : ∀ k j, ‖ymHermCol e (fun _ _ _ => 0) k j‖ ≤ C * (((e k).degree : ℝ) + 1)) :
    WCommBound (ymW e) (ymHermCol e (fun _ _ _ => 0)) ((M : ℝ) * C * 1024) := by
  intro k
  have hdeg : 0 < ((e k).degree : ℝ) + 1 := by positivity
  have hrow : ∀ j ∈ (ymHermCol e (fun _ _ _ => 0) k).support,
      ‖ymHermCol e (fun _ _ _ => 0) k j‖ *
          |ymW e j ^ 2 - ymW e k ^ 2| / (ymW e k * ymW e j)
        ≤ C * 1024 := by
    intro j hj
    have h1 := hent k j
    have h2 := ymW_factor_le (e := e) (hband k j hj)
    have hden : 0 < ymW e k * ymW e j := by
      have hk := ymW_one_le e k
      have hj' := ymW_one_le e j
      nlinarith
    have hfac : 0 ≤ |ymW e j ^ 2 - ymW e k ^ 2| / (ymW e k * ymW e j) :=
      div_nonneg (abs_nonneg _) (le_of_lt hden)
    have hCa : 0 ≤ C * (((e k).degree : ℝ) + 1) := mul_nonneg hC (by linarith)
    have h4 : ‖ymHermCol e (fun _ _ _ => 0) k j‖ *
          (|ymW e j ^ 2 - ymW e k ^ 2| / (ymW e k * ymW e j))
        ≤ (C * (((e k).degree : ℝ) + 1)) * (1024 / (((e k).degree : ℝ) + 1)) :=
      mul_le_mul h1 h2 hfac hCa
    have h5 : (C * (((e k).degree : ℝ) + 1)) * (1024 / (((e k).degree : ℝ) + 1))
        = C * 1024 := by
      field_simp
    rw [h5] at h4
    rw [mul_div_assoc]
    exact h4
  calc ∑ j ∈ (ymHermCol e (fun _ _ _ => 0) k).support,
        ‖ymHermCol e (fun _ _ _ => 0) k j‖ *
          |ymW e j ^ 2 - ymW e k ^ 2| / (ymW e k * ymW e j)
      ≤ ∑ _j ∈ (ymHermCol e (fun _ _ _ => 0) k).support, C * 1024 :=
        Finset.sum_le_sum hrow
    _ = ((ymHermCol e (fun _ _ _ => 0) k).support.card : ℝ) * (C * 1024) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (M : ℝ) * (C * 1024) := by
        have hcard' : ((ymHermCol e (fun _ _ _ => 0) k).support.card : ℝ) ≤ (M : ℝ) := by
          exact_mod_cast hcard k
        exact mul_le_mul_of_nonneg_right hcard' (by positivity)
    _ = (M : ℝ) * C * 1024 := by ring

/-- **The abelian gate with a non-negative constant**, so the gate's `B` in
`wCommBound_ymHermCol_zero` can be taken non-negative (as `wcomm_nonneg` would allow for a
non-negative weight anyway). -/
theorem wCommBound_ymHermCol_zero_nonneg (e : ℕ ≃ (Fin 99 →₀ ℕ)) :
    ∃ B : ℝ, 0 ≤ B ∧ WCommBound (ymW e) (ymHermCol e (fun _ _ _ => 0)) B := by
  obtain ⟨M, C, hC, hcard, hband, hent⟩ := ymHermCol_zero_graded e
  refine ⟨(M : ℝ) * C * 1024, by positivity, ?_⟩
  exact wCommBound_ymHermCol_zero_of_band hC hcard hband hent

/-- **The row gate of the abelian column, sharpened by a factor `49`.**  `ymHermCol_row_col_gates`
gets `49 · M · C` for the rows because it shares one constant with the columns; with the `O(deg)`
entry bound the row sum is at most `M · C · w_k` directly. -/
theorem ymHermCol_zero_row_gate (e : ℕ ≃ (Fin 99 →₀ ℕ)) :
    ∃ K : ℝ, 0 ≤ K ∧ WRowBound (ymW e) (ymHermCol e (fun _ _ _ => 0)) K := by
  obtain ⟨M, C, hC, hcard, hband, hent⟩ := ymHermCol_zero_graded e
  refine ⟨(M : ℝ) * C, by positivity, fun k => ?_⟩
  have hwit : ymW e k = (((e k).degree : ℝ) + 1) ^ 2 := rfl
  have hd1 : (1 : ℝ) ≤ ((e k).degree : ℝ) + 1 := by
    have h0 : (0 : ℝ) ≤ ((e k).degree : ℝ) := Nat.cast_nonneg _
    linarith
  have hb : ∀ j ∈ (ymHermCol e (fun _ _ _ => 0) k).support,
      ‖ymHermCol e (fun _ _ _ => 0) k j‖ ≤ C * (((e k).degree : ℝ) + 1) :=
    fun j _ => hent k j
  have hcard' : ((ymHermCol e (fun _ _ _ => 0) k).support.card : ℝ) ≤ (M : ℝ) := by
    exact_mod_cast hcard k
  calc ∑ j ∈ (ymHermCol e (fun _ _ _ => 0) k).support,
        ‖ymHermCol e (fun _ _ _ => 0) k j‖
      ≤ ∑ _j ∈ (ymHermCol e (fun _ _ _ => 0) k).support,
          C * (((e k).degree : ℝ) + 1) := Finset.sum_le_sum hb
    _ = ((ymHermCol e (fun _ _ _ => 0) k).support.card : ℝ)
          * (C * (((e k).degree : ℝ) + 1)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (M : ℝ) * (C * (((e k).degree : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_right hcard' (mul_nonneg hC (by linarith))
    _ ≤ (M : ℝ) * C * ymW e k := by
        rw [hwit]
        have hsq : (((e k).degree : ℝ) + 1) ≤ (((e k).degree : ℝ) + 1) ^ 2 := by
          nlinarith [hd1]
        have hMC : 0 ≤ (M : ℝ) * C := by positivity
        nlinarith [hsq, hMC]

/-- **Both gates of the abelian column**, with the sharp entry bound: the row gate through `M · C`
and the column gate through `49 · M · C`, the `49` being exactly the ratio bound of
`ymW_le_of_band` for the reversed weight. -/
theorem ymHermCol_zero_row_col_gates (e : ℕ ≃ (Fin 99 →₀ ℕ)) :
    ∃ K : ℝ, 0 ≤ K ∧ WRowBound (ymW e) (ymHermCol e (fun _ _ _ => 0)) K ∧
      WColBound (ymW e) (ymHermCol e (fun _ _ _ => 0)) K := by
  obtain ⟨M, C, hC, hcard, hband, hent⟩ := ymHermCol_zero_graded e
  refine ⟨49 * ((M : ℝ) * C), by positivity, ?_, ?_⟩
  · intro k
    have hwit : ymW e k = (((e k).degree : ℝ) + 1) ^ 2 := rfl
    have hd1 : (1 : ℝ) ≤ ((e k).degree : ℝ) + 1 := by
      have h0 : (0 : ℝ) ≤ ((e k).degree : ℝ) := Nat.cast_nonneg _
      linarith
    have hb : ∀ j ∈ (ymHermCol e (fun _ _ _ => 0) k).support,
        ‖ymHermCol e (fun _ _ _ => 0) k j‖ ≤ C * (((e k).degree : ℝ) + 1) :=
      fun j _ => hent k j
    have hcard' : ((ymHermCol e (fun _ _ _ => 0) k).support.card : ℝ) ≤ (M : ℝ) := by
      exact_mod_cast hcard k
    calc ∑ j ∈ (ymHermCol e (fun _ _ _ => 0) k).support,
          ‖ymHermCol e (fun _ _ _ => 0) k j‖
        ≤ ∑ _j ∈ (ymHermCol e (fun _ _ _ => 0) k).support,
            C * (((e k).degree : ℝ) + 1) := Finset.sum_le_sum hb
      _ = ((ymHermCol e (fun _ _ _ => 0) k).support.card : ℝ)
            * (C * (((e k).degree : ℝ) + 1)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (M : ℝ) * (C * (((e k).degree : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_right hcard' (mul_nonneg hC (by linarith))
      _ ≤ 49 * ((M : ℝ) * C) * ymW e k := by
          rw [hwit]
          have hsq : (((e k).degree : ℝ) + 1) ≤ (((e k).degree : ℝ) + 1) ^ 2 := by
            nlinarith [hd1]
          have hMC : 0 ≤ (M : ℝ) * C := mul_nonneg (Nat.cast_nonneg _) hC
          have hw1 : (1 : ℝ) ≤ (((e k).degree : ℝ) + 1) ^ 2 := by nlinarith [hd1]
          nlinarith [hsq, hMC, hw1]
  · intro j
    have hwj : ymW e j = (((e j).degree : ℝ) + 1) ^ 2 := rfl
    have hb : ∀ k ∈ (ymHermCol e (fun _ _ _ => 0) j).support,
        ‖ymHermCol e (fun _ _ _ => 0) j k‖ ≤ C * (((e j).degree : ℝ) + 1) :=
      fun k _ => hent j k
    have hsplit : ∀ k ∈ (ymHermCol e (fun _ _ _ => 0) j).support,
        ‖ymHermCol e (fun _ _ _ => 0) j k‖ / ymW e k ≤ 49 * C := by
      intro k hk
      have h1 := hb k hk
      have hle := ymW_le_of_band (e := e) (j := j) (k := k)
        (by have := hband j k hk; omega : (((e k).degree : ℤ) - ((e j).degree : ℤ)).natAbs ≤ 4)
      have hwk : 0 < ymW e k := by
        have := ymW_one_le e k
        linarith
      have h1' : ‖ymHermCol e (fun _ _ _ => 0) j k‖ * ymW e j
          ≤ (C * (((e j).degree : ℝ) + 1)) * ymW e j :=
        mul_le_mul_of_nonneg_right h1 (ymW_nonneg e j)
      have hd1 : (1 : ℝ) ≤ ((e j).degree : ℝ) + 1 := by
        have h0 : (0 : ℝ) ≤ ((e j).degree : ℝ) := Nat.cast_nonneg _
        linarith
      have hwe : ymW e j = (((e j).degree : ℝ) + 1) ^ 2 := rfl
      have hsq : (((e j).degree : ℝ) + 1) ≤ ymW e j := by
        rw [hwe]
        nlinarith [hd1]
      have hb1 : C * (((e j).degree : ℝ) + 1) ≤ C * ymW e j :=
        mul_le_mul_of_nonneg_left hsq hC
      have hb2 : C * ymW e j ≤ 49 * C * ymW e k := by
        nlinarith [hle, hC]
      have hbound : ‖ymHermCol e (fun _ _ _ => 0) j k‖ ≤ 49 * C * ymW e k := by
        linarith [h1, hb1, hb2]
      rw [div_le_iff₀ hwk]
      linarith [hbound]
    have hcard' : ((ymHermCol e (fun _ _ _ => 0) j).support.card : ℝ) ≤ (M : ℝ) := by
      exact_mod_cast hcard j
    calc ∑ k ∈ (ymHermCol e (fun _ _ _ => 0) j).support,
          ‖ymHermCol e (fun _ _ _ => 0) j k‖ / ymW e k
        ≤ ∑ _k ∈ (ymHermCol e (fun _ _ _ => 0) j).support, 49 * C :=
          Finset.sum_le_sum hsplit
      _ = ((ymHermCol e (fun _ _ _ => 0) j).support.card : ℝ) * (49 * C) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (M : ℝ) * (49 * C) :=
          mul_le_mul_of_nonneg_right hcard' (by positivity)
      _ = 49 * ((M : ℝ) * C) := by ring

/-! ## The explicit band constants

`isBandR2_ymPoly_zero` produces the band data existentially.  The leaves of the calculus already
carry numerals — `band_crePoly`/`band_annPoly` are `Band _ 1 1 1 g1`, and `momPoly i` is
`(I/2) • crePoly i + (-(I/2)) • annPoly i` with coefficient norm `1/2` — so the combination chain
can be replayed with numbers attached.  The result is `M = 7872`, `C = 99007` for the abelian
Hamiltonian, hence `B = 798088298496` for the gate.

The arithmetic, one line per combinator (`M` and `C`):

* `mulXPoly` `(2, 2)`; `momPoly` `(2, 1)` — both radius `1`, order `1`;
* `momOp² ` `(4, 2√2)` and the magnetic `mulOp²` `(18·18 = 324, 18·18·18·√2 = 5832√2)`, both
  radius `2`, order `2` — each `√2` is *carried*, not rounded;
* the sums over the `24` field coordinates `(96, 48√2)` and `(7776, 139968√2)`;
* adding, then the outer `1/2`: `M = 7872`, `C = (48√2 + 139968√2)/2 = 70008√2 = 99006.2…`;
* one rounding at the end: `70008√2 ≤ 99007`.

Why the `√2` is carried to the end: `Band.compGen`'s constant is `M₁·C₁·C₂·√((r₁+1)^m₂)`, so the
magnetic step is *exactly* `5832√2 = 8247.69…`.  Rounding there to the integer `8248` — the
smallest integer that works — and then summing gives `24·8248 = 197952` for the magnetic half,
whereas the unrounded sum is `24·5832√2 = 197944.6…`: a loss of `7.4` in `C` before the outer
`1/2`, i.e. `3.7` after it.  Carrying the symbol and rounding once (`70008√2 ≤ 99007`) gives the
tight numeral.  A smaller `C` than `99007` would need a sharper composition bound than
`Band.compGen`'s, or a smaller `18` for the magnetic factor, not a sharper numeral. -/

/-- The zero operator is band with constants `0` and `0`, for every radius and order. -/
theorem band_zero_op (r m : ℕ) :
    Band (0 : MvPolynomial (Fin 99) ℂ →ₗ[ℂ] MvPolynomial (Fin 99) ℂ) r 0 0 (gpow m) := by
  intro α
  refine ⟨0, ?_, ?_, ?_, ?_⟩ <;> simp [hcomb]

/-- **Bands add up with their constants shown**: a sum of `s.card` terms that are each band with the
same `M` and `C` is band with `s.card * M` and `s.card * C`. -/
theorem band_sum_card {ι : Type*} (s : Finset ι)
    (F : ι → MvPolynomial (Fin 99) ℂ →ₗ[ℂ] MvPolynomial (Fin 99) ℂ) {r m M : ℕ} {C : ℝ}
    (h : ∀ i ∈ s, Band (F i) r M C (gpow m)) :
    Band (∑ i ∈ s, F i) r (s.card * M) (s.card * C) (gpow m) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using band_zero_op r m
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
      have hsum := Band.add (h a (Finset.mem_insert_self a s))
        (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
      have hC : C + (s.card : ℝ) * C = ((s.card + 1 : ℕ) : ℝ) * C := by
        push_cast
        ring
      rw [hC] at hsum
      refine Band.mono (gpow_nonneg m) ?_ (le_refl _) hsum
      rw [Nat.succ_mul]
      omega

/-- The Levi-Civita symbol has norm at most `1`. -/
theorem abs_levi_le_one (i j k : Fin 3) : ‖((levi i j k : ℝ) : ℂ)‖ ≤ 1 := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    norm_num [levi, Complex.norm_real, Real.norm_eq_abs]

/-- Multiplication by a coordinate is band of radius `1`, order `1`, with `M = C = 2`. -/
theorem band_num_mulXPoly (i : Fin 99) :
    Band (DifferentialL2.mulXPoly i) 1 2 2 (gpow 1) := by
  rw [mulXPoly_eq]
  have h := Band.add
    (Band.monoG (g' := gpow 1) (by norm_num) (fun n => by rw [gpow_one]) (band_crePoly i))
    (Band.monoG (g' := gpow 1) (by norm_num) (fun n => by rw [gpow_one]) (band_annPoly i))
  have hC : (1 : ℝ) + 1 = 2 := by norm_num
  rw [hC] at h
  simpa using h

/-- The momentum is band of radius `1`, order `1`, with `M = 2` and `C = 1`: its two ladders carry
coefficients of norm `1/2`. -/
theorem band_num_momPoly (i : Fin 99) :
    Band (DifferentialL2.momPoly i) 1 2 1 (gpow 1) := by
  have hI : ‖(Complex.I / 2 : ℂ)‖ = 1 / 2 := by
    rw [norm_div]
    norm_num
  rw [momPoly_eq]
  refine Band.monoG (g' := gpow 1) (by norm_num) (fun n => by rw [gpow_one]) ?_
  refine Band.mono (fun n => g1_nonneg n) (le_refl _) ?_
    (Band.add (Band.smul (Complex.I / 2) (band_crePoly i))
      (Band.smul (-(Complex.I / 2)) (band_annPoly i)))
  rw [norm_neg, hI]
  norm_num

/-- A magnetic factor of the abelian field: band of radius `1`, order `1`, with `M = C = 2`. -/
theorem band_num_mag_term (i : Fin 3) (j k : Fin 3) (a : Fin 8) :
    Band (mulOp (((levi i j k : ℝ) : ℂ) • (MvPolynomial.X (idxD j k a) : MvPolynomial (Fin 99) ℂ)))
      1 2 2 (gpow 1) := by
  rw [mulOp_smul, mulOp_eq_mulXPoly]
  refine Band.mono (gpow_nonneg 1) (le_refl _) ?_
    (Band.smul _ (band_num_mulXPoly (idxD j k a)))
  nlinarith [abs_levi_le_one i j k]

/-- **The abelian magnetic factor is band of radius `1`, order `1`, with `M = C = 18`** — the `9`
Levi-Civita terms times the `2` of each single coordinate. -/
theorem band_num_magMulOp_zero (i : Fin 3) (a : Fin 8) :
    Band (mulOp (magPoly (fun _ _ _ => 0) i a)) 1 18 18 (gpow 1) := by
  rw [magPoly_eq_curl_of_symm (fun _ _ _ => 0) (fun _ _ _ => rfl)]
  rw [mulOp_sum]
  refine Band.mono (gpow_nonneg 1) (by norm_num) (by norm_num)
    (band_sum_card (M := 6) (C := 6) Finset.univ (fun j => mulOp (∑ k ∈ Finset.univ,
      ((levi i j k : ℝ) : ℂ) •
        (MvPolynomial.X (idxD j k a) : MvPolynomial (Fin 99) ℂ))) (fun j _ => ?_))
  change Band (mulOp (∑ k ∈ Finset.univ, ((levi i j k : ℝ) : ℂ) •
    (MvPolynomial.X (idxD j k a) : MvPolynomial (Fin 99) ℂ))) 1 6 6 (gpow 1)
  rw [mulOp_sum]
  refine Band.mono (gpow_nonneg 1) (by norm_num) (by norm_num)
    (band_sum_card (M := 2) (C := 2) Finset.univ
      (fun k => mulOp (((levi i j k : ℝ) : ℂ) •
        (MvPolynomial.X (idxD j k a) : MvPolynomial (Fin 99) ℂ)))
      (fun k _ => band_num_mag_term i j k a))

/-- The squared momentum: band of radius `2`, order `2`, with `M = 4` and `C = 2√2`, carried
symbolically rather than rounded (`2√2 = 2.828…`).  Nothing is lost here: `Band.compGen`'s
constant is exactly `M₁ · C₁ · C₂ · √2`. -/
theorem band_num_momOp_sq (m : Fin 24) :
    Band (YangMillsHermite.momOp (ymMomIdx m) ∘ₗ YangMillsHermite.momOp (ymMomIdx m))
      2 4 (2 * Real.sqrt 2) (gpow 2) := by
  rw [← momPoly_eq_ymMomOp]
  refine Band.mono (gpow_nonneg 2) (by norm_num) ?_ (Band.compGen (by norm_num) (by norm_num)
    (band_num_momPoly _) (band_num_momPoly _))
  have hsq : Real.sqrt (((1 : ℕ) : ℝ) + 1) ^ 1 = Real.sqrt 2 := by norm_num
  rw [hsq]
  norm_num

/-- The squared abelian magnetic factor: band of radius `2`, order `2`, with `M = 324` and
`C = 18·18·18·√2 = 5832√2`, again carried symbolically.  Rounding it to `8248` at this level is
what the previous numeral did; `5832√2 = 8247.69…`, so an integer bound here cannot be smaller. -/
theorem band_num_magOp_sq (m : Fin 24) :
    Band ((mulOp (magPoly (fun _ _ _ => 0) (decodeSpace m) (decodeColor m))) ∘ₗ
        (mulOp (magPoly (fun _ _ _ => 0) (decodeSpace m) (decodeColor m)))) 2 324
      (5832 * Real.sqrt 2) (gpow 2) := by
  refine Band.mono (gpow_nonneg 2) (by norm_num) ?_ (Band.compGen (by norm_num) (by norm_num)
    (band_num_magMulOp_zero (decodeSpace m) (decodeColor m))
    (band_num_magMulOp_zero (decodeSpace m) (decodeColor m)))
  have hsq : Real.sqrt (((1 : ℕ) : ℝ) + 1) ^ 1 = Real.sqrt 2 := by norm_num
  rw [hsq]
  norm_num

/-- **The abelian Hamiltonian is band of radius `2`, order `2`, with `M = 7872` and
`C = 99007`** — the existential data of `isBandR2_ymPoly_zero`, numbered.

The `√2` of each rounded step is carried through instead of being rounded where it appears: the
magnetic half contributes `24 · 5832√2` and the momentum half `24 · 2√2`, so after the outer `1/2`
the constant is exactly `70008√2 = 99006.26…`, and the single rounding is `70008√2 ≤ 99007`.  That
is the whole of the slack the old `5832√2 ≤ 8248` left: at that level an integer bound cannot be
smaller than `8248`, because `5832√2 = 8247.69…`. -/
theorem band_num_ymPoly_zero :
    Band (ymPoly (fun _ _ _ => 0)) 2 7872 99007 (gpow 2) := by
  have hhalf : ‖((1 / 2 : ℝ) : ℂ)‖ = 1 / 2 := by
    rw [Complex.norm_real]
    norm_num
  have hsqrt2 : Real.sqrt 2 ≤ 99007 / 70008 := by
    rw [le_div_iff₀ (by norm_num)]
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2), Real.sqrt_nonneg 2]
  have h_in : Band ((∑ m : Fin 24,
      YangMillsHermite.momOp (ymMomIdx m) ∘ₗ YangMillsHermite.momOp (ymMomIdx m))
      + ∑ m : Fin 24, (mulOp (magPoly (fun _ _ _ => 0) (decodeSpace m) (decodeColor m))) ∘ₗ
        (mulOp (magPoly (fun _ _ _ => 0) (decodeSpace m) (decodeColor m))))
      2 7872 (24 * (2 * Real.sqrt 2) + 24 * (5832 * Real.sqrt 2)) (gpow 2) := by
    refine Band.mono (gpow_nonneg 2) (by norm_num) (le_refl _)
      (Band.add
        (band_sum_card (M := 4) (C := 2 * Real.sqrt 2) Finset.univ
          (fun m => YangMillsHermite.momOp (ymMomIdx m) ∘ₗ
            YangMillsHermite.momOp (ymMomIdx m)) (fun m _ => band_num_momOp_sq m))
        (band_sum_card (M := 324) (C := 5832 * Real.sqrt 2) Finset.univ
          (fun m => (mulOp (magPoly (fun _ _ _ => 0) (decodeSpace m) (decodeColor m))) ∘ₗ
            (mulOp (magPoly (fun _ _ _ => 0) (decodeSpace m) (decodeColor m))))
          (fun m _ => band_num_magOp_sq m)))
  rw [ymPoly]
  refine Band.mono (gpow_nonneg 2) (le_refl _) ?_ (Band.smul ((1 / 2 : ℝ) : ℂ) h_in)
  rw [hhalf]
  have h2 : 70008 * Real.sqrt 2 ≤ 99007 := by
    have h := mul_le_mul_of_nonneg_left hsqrt2 (by norm_num : (0:ℝ) ≤ 70008)
    linarith [h]
  nlinarith [h2, Real.sqrt_nonneg 2]

/-- **The matrix seam with the constants visible.**  `gradedBand_of_isBandR` read off the
existential band data; this version takes `Band` directly, so the same `M` and `C` reach the
matrix. -/
theorem gradedBand_of_band {d r m : ℕ} (e : ℕ ≃ (Fin d →₀ ℕ)) {M : ℕ} {C : ℝ}
    {T : MvPolynomial (Fin d) ℂ →ₗ[ℂ] MvPolynomial (Fin d) ℂ} (hB : Band T r M C (gpow m)) :
    (∀ k, (hermCol e T k).support.card ≤ M) ∧
      (∀ k, ∀ j ∈ (hermCol e T k).support,
        (((e j).degree : ℤ) - ((e k).degree : ℤ)).natAbs ≤ r) ∧
      (∀ k j, ‖hermCol e T k j‖ ≤ C * Real.sqrt (((e k).degree : ℝ) + 1) ^ m) := by
  classical
  choose F hFrep hFcard hFband hFcoef using fun α => hB α
  refine ⟨?_, ?_, ?_⟩
  · intro k
    have hsub : ∀ j ∈ (hermCol e T k).support, e j ∈ (F (e k)).support := by
      intro j hj
      have hne : hermCol e T k j ≠ 0 := Finsupp.mem_support_iff.mp hj
      rw [hermCol_eq_coef e (hFrep (e k)) j] at hne
      exact Finsupp.mem_support_iff.mpr hne
    refine le_trans (Finset.card_le_card_of_injOn e hsub ?_) (hFcard (e k))
    exact fun a _ b _ hab => e.injective hab
  · intro k j hj
    have hne : hermCol e T k j ≠ 0 := Finsupp.mem_support_iff.mp hj
    rw [hermCol_eq_coef e (hFrep (e k)) j] at hne
    exact hFband (e k) (e j) (Finsupp.mem_support_iff.mpr hne)
  · intro k j
    rw [hermCol_eq_coef e (hFrep (e k)) j]
    exact hFcoef (e k) (e j)

/-- **The abelian gate with no existential left**: `B = 7872 · 99007 · 1024`. -/
theorem wCommBound_ymHermCol_zero_explicit (e : ℕ ≃ (Fin 99 →₀ ℕ)) :
    WCommBound (ymW e) (ymHermCol e (fun _ _ _ => 0)) (798088298496 : ℝ) := by
  obtain ⟨hcard, hband, hent⟩ := gradedBand_of_band e (M := 7872) (C := 99007)
    band_num_ymPoly_zero
  have hcard' : ∀ k, (ymHermCol e (fun _ _ _ => 0) k).support.card ≤ 7872 := by
    intro k
    rw [ymHermCol_eq]
    exact hcard k
  have hband' : ∀ k, ∀ j ∈ (ymHermCol e (fun _ _ _ => 0) k).support,
      (((e j).degree : ℤ) - ((e k).degree : ℤ)).natAbs ≤ 2 := by
    intro k j hj
    rw [ymHermCol_eq] at hj
    exact hband k j hj
  have hent' : ∀ k j, ‖ymHermCol e (fun _ _ _ => 0) k j‖
      ≤ (99007 : ℝ) * (((e k).degree : ℝ) + 1) := by
    intro k j
    have h := hent k j
    rw [ymHermCol_eq]
    have hsq : Real.sqrt (((e k).degree : ℝ) + 1) ^ 2 = ((e k).degree : ℝ) + 1 :=
      Real.sq_sqrt (by positivity)
    rw [hsq] at h
    exact h
  have hgate := wCommBound_ymHermCol_zero_of_band (e := e) (M := 7872) (C := 99007)
    (by norm_num) hcard' hband' hent'
  have hval : (798088298496 : ℝ) = 7872 * 99007 * 1024 := by norm_num
  rw [hval]
  exact hgate

/-! ## The `coreBasis` gate on the symmetric branch

`ChapterYangMillsCoreBasisGates` transports a gate from the Hermite coordinates to the `coreBasis`
coordinates, and its end-to-end theorem `ymCoreCol_essentiallySelfAdjointOn_core` still takes
`WCommBound (ymW ymEnum) (ymHermCol ymEnum fabc) B` as a hypothesis (`hBg`).  On the symmetric
branch that hypothesis is a theorem (`wCommBound_ymHermCol_zero_explicit` plus
`ymHermCol_eq_ymHermCol_zero_of_symm`), so the `coreBasis` statement becomes unconditional there —
no estimate is needed, only the phase transport the other module already provides.

These corollaries live here rather than in `ChapterYangMillsCoreBasisGates` because the dependency
runs the other way: `ChapterYangMillsQuarticEntry` imports the `coreBasis` module, so an import back
from it would cycle. -/

open BookProof.YangMillsCoreBasisGates BookProof.FockGatePhaseInvariance
  BookProof.FockSecondQuantization

/-- **The `coreBasis` matrix of the abelian Hamiltonian.** -/
theorem ymCoreCol_eq_zero_of_symm (e : ℕ ≃ (Fin 99 →₀ ℕ))
    (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) (hsym : ∀ a b c, fabc a b c = fabc a c b) :
    ymCoreCol e fabc = ymCoreCol e (fun _ _ _ => 0) := by
  simp only [ymCoreCol, ymPoly_eq_zero_of_symm fabc hsym]

/-- **The `coreBasis` gate for the abelian Hamiltonian**, with the numeral of
`wCommBound_ymHermCol_zero_explicit`.  Only phases differ, so the constant is the same. -/
theorem wCommBound_ymCoreCol_zero (e : ℕ ≃ (Fin 99 →₀ ℕ))
    (hdeg : BookProof.HermiteBridgePhases.DegreeCompatible e) :
    WCommBound (ymW e) (ymCoreCol e (fun _ _ _ => 0)) 798088298496 :=
  WCommBound.phase (fun _ => by simp)
    (ymCoreCol_eq_phase e (fun _ _ _ => 0) (bridgePhases_one e hdeg))
    (wCommBound_ymHermCol_zero_explicit e)

/-- **The `coreBasis` gate for symmetric `fabc`.** -/
theorem wCommBound_ymCoreCol_of_symm (e : ℕ ≃ (Fin 99 →₀ ℕ))
    (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) (hdeg : BookProof.HermiteBridgePhases.DegreeCompatible e)
    (hsym : ∀ a b c, fabc a b c = fabc a c b) :
    WCommBound (ymW e) (ymCoreCol e fabc) 798088298496 := by
  rw [ymCoreCol_eq_zero_of_symm e fabc hsym]
  exact wCommBound_ymCoreCol_zero e hdeg

/-- **The Hermite-coordinate statement on the symmetric branch**: the same discharge at the module
that introduced the gate hypothesis. -/
theorem ymHermCol_essentiallySelfAdjointOn_core_of_symm
    (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) (hsym : ∀ a b c, fabc a b c = fabc a c b) :
    EssentiallySelfAdjointOn (lpFiniteModes Conf)
      (dGammaOp (ymHermCol BookProof.YangMillsCoreBasisGates.ymEnum fabc)) :=
  ymHermCol_essentiallySelfAdjointOn_core_of_commBound
    BookProof.YangMillsCoreBasisGates.ymEnum fabc
    (by
      rw [ymHermCol_eq_ymHermCol_zero_of_symm BookProof.YangMillsCoreBasisGates.ymEnum fabc hsym]
      exact wCommBound_ymHermCol_zero_explicit _)

/-- **End to end on the symmetric branch.**  The bridge is proved, the enumeration is constructed,
and the commutator gate is now a theorem, so for structure constants symmetric in the last two
colour slots the second quantization of the Yang–Mills Hamiltonian in `coreBasis` coordinates is
essentially self-adjoint on the finite-occupation core with **no hypothesis at all**. -/
theorem ymCoreCol_essentiallySelfAdjointOn_core_of_symm
    (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) (hsym : ∀ a b c, fabc a b c = fabc a c b) :
    EssentiallySelfAdjointOn (lpFiniteModes Conf)
      (dGammaOp (ymCoreCol BookProof.YangMillsCoreBasisGates.ymEnum fabc)) :=
  ymCoreCol_essentiallySelfAdjointOn_core_of_degreeCompatible
    BookProof.YangMillsCoreBasisGates.ymEnum fabc
    BookProof.YangMillsCoreBasisGates.ymEnum_degreeCompatible
    (by
      rw [ymHermCol_eq_ymHermCol_zero_of_symm BookProof.YangMillsCoreBasisGates.ymEnum fabc hsym]
      exact wCommBound_ymHermCol_zero_explicit _)

end BookProof.YangMillsAbelianGate
