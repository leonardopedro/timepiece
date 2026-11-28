import Mathlib
import BookProof.Toolbox.ChapterHermiteMvMatrixElement
import BookProof.Qym.ChapterYangMillsBandBounds
import BookProof.Qym.ChapterYangMillsQuarticCoeff
import BookProof.Qym.ChapterYangMillsCoreBasisGates

/-!
# The quartic coefficient as a matrix element of the squared magnetic field

`BookProof.YangMillsQuartic` computes the coefficient of one monomial in `(B_{ia})²`.  The
commutator gate does not read coefficients, it reads matrix elements: the entry of the column
`ymHermCol e fabc` at the row `e j` is `⟨ψ_{e j}, H ψ_{e k}⟩`, and `H` contains `½ Σ_m B_m²`.
This module puts the two together.

## Contents

* **`magPoly_sq_matrix_element`** — the matrix element of the squared magnetic component in the
  product Hermite basis, as the sum of its monomial coefficients against the product-form Hermite
  weights of `BookProof.HermiteMvEntries` (`entry_hermiteMvLp_prod`);
* `twoTwoAt_eq_singles`, `weight_twoTwoAt` — at the quartic monomial the weight is the explicit
  product `√((β_p+1)(β_p+2)) · √((β_q+1)(β_q+2))` of two quadratic entries (`entry_two_two`);
* **`magPoly_sq_entry_eq_coeff_mul_weight_add_rest`** — the entry splits into the quartic
  coefficient times that weight plus the sum over the remaining monomials;
* `totalDegree_magQuad_le_two`, `totalDegree_magPoly_le_two`, `totalDegree_magPoly_sq_le_four`,
  `degree_le_four_of_mem_support_magPoly_sq` — every monomial of `(B_{ia})²` has degree `≤ 4`;
* **`ymEnum_quartic_row`** — the degree correspondence: on a degree-compatible enumeration the
  quartic row sits strictly after the column, with degree gap at most `4`;
* **`ymHermCol_entry_decomposition`** — a column entry of `ymHermCol` is `½` (momentum sum +
  magnetic sum), so the matrix element above is a summand of a genuine column entry.

## Honest boundary

The decomposition is exact and unconditional; it is *not* a lower bound.  The entry is the
diagonal term **plus** the sum over the other monomials of `(B_{ia})²` (and the other `23`
magnetic components and the momentum half of `H`), and those terms can cancel the diagonal one.
Deciding the commutator gate for `ymHermCol` therefore needs an estimate on the complement of the
diagonal monomial, not only on its coefficient.  See `CONSOLIDATED_PLAN.md` §2026-11-28d.
-/

namespace BookProof.YangMillsQuarticEntry

open MvPolynomial BookProof.HermiteCore BookProof.HermiteProductCore
open BookProof.HermiteProductBasis BookProof.HermiteMvEntries BookProof.HermiteMvMatrixElement
open BookProof.HermiteBand BookProof.HermiteBandHigher BookProof.YangMillsHermite
open BookProof.YangMillsQuartic BookProof.YangMillsBandBounds BookProof.YangMillsAbelianEsa
open BookProof.QuadFockEsa

noncomputable section

/-! ## The matrix element of the squared magnetic component -/

/-- **The matrix element of `(B_{ia})²`**: the sum of its monomial coefficients against the
product-form Hermite weights.  This is the whole matrix element — no approximation. -/
theorem magPoly_sq_matrix_element (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) (i : Fin 3) (a : Fin 8)
    (α β : Fin 99 →₀ ℕ) :
    inner ℂ (hermiteMvLp α)
        (((hermiteMvNorm β : ℝ) : ℂ)⁻¹ •
          pgLp (mulOp ((magPoly fabc i a) ^ 2) (hermiteMv β)))
      = ∑ m ∈ ((magPoly fabc i a) ^ 2).support,
          coeff m ((magPoly fabc i a) ^ 2) *
            ((∏ j, gint (hermiteR (α j) * (Polynomial.X ^ (m j) * hermiteR (β j)))
              / (hermiteNorm (α j) * hermiteNorm (β j)) : ℝ) : ℂ) :=
  inner_mulOp_hermiteMv_eq_sum _ α β

/-! ## Degree bounds for the monomials of the magnetic square -/

/-- Every monomial of the quadratic part has degree at most `2`. -/
theorem totalDegree_magQuad_le_two (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) (j k : Fin 3) (a : Fin 8) :
    (magQuad fabc j k a).totalDegree ≤ 2 := by
  rw [magQuad]
  refine totalDegree_finsetSum_le fun b _ => totalDegree_finsetSum_le fun c _ => ?_
  refine (totalDegree_smul_le _ _).trans ?_
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_X, totalDegree_X]

/-- Every monomial of the magnetic component has degree at most `2`. -/
theorem totalDegree_magPoly_le_two (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) (i : Fin 3) (a : Fin 8) :
    (magPoly fabc i a).totalDegree ≤ 2 := by
  rw [magPoly]
  refine totalDegree_finsetSum_le fun j _ => totalDegree_finsetSum_le fun k _ => ?_
  refine (totalDegree_smul_le _ _).trans ?_
  refine (totalDegree_add _ _).trans ?_
  rw [totalDegree_X]
  exact max_le (by norm_num) (totalDegree_magQuad_le_two fabc j k a)

/-- Every monomial of the squared magnetic component has degree at most `4`. -/
theorem totalDegree_magPoly_sq_le_four (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) (i : Fin 3)
    (a : Fin 8) : ((magPoly fabc i a) ^ 2).totalDegree ≤ 4 := by
  refine (totalDegree_pow _ 2).trans ?_
  have h := totalDegree_magPoly_le_two fabc i a
  omega

/-- **A monomial of the magnetic square has degree at most `4`** — the band of the gate is the
degree window `[deg β, deg β + 4]`, and this is why. -/
theorem degree_le_four_of_mem_support_magPoly_sq (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) (i : Fin 3)
    (a : Fin 8) {m : Fin 99 →₀ ℕ} (hm : m ∈ ((magPoly fabc i a) ^ 2).support) :
    m.degree ≤ 4 := by
  refine (le_totalDegree hm).trans (totalDegree_magPoly_sq_le_four fabc i a)

/-! ## The quartic monomial and its Hermite weight -/

/-- The degree-four monomial as a sum of two double coordinate powers. -/
theorem twoTwoAt_eq_singles (j k : Fin 3) (b c : Fin 8) :
    twoTwoAt j k b c = Finsupp.single (idxA j b) 2 + Finsupp.single (idxA k c) 2 := by
  rw [twoTwoAt]
  ext i
  simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply]
  split_ifs <;> omega

/-- **The Hermite weight of the quartic monomial**: the product form of the entry at
`β + 2e_p + 2e_q` is the product of the two quadratic entries. -/
theorem weight_twoTwoAt (β : Fin 99 →₀ ℕ) {j k : Fin 3} (hjk : j ≠ k) (b₀ c₀ : Fin 8) :
    (∏ t, gint (hermiteR ((β + twoTwoAt j k b₀ c₀) t)
          * (Polynomial.X ^ ((twoTwoAt j k b₀ c₀) t) * hermiteR (β t)))
        / (hermiteNorm ((β + twoTwoAt j k b₀ c₀) t) * hermiteNorm (β t)) : ℝ)
      = Real.sqrt (((β (idxA j b₀) : ℝ) + 1) * ((β (idxA j b₀) : ℝ) + 2))
        * Real.sqrt (((β (idxA k c₀) : ℝ) + 1) * ((β (idxA k c₀) : ℝ) + 2)) := by
  classical
  have hpq : idxA j b₀ ≠ idxA k c₀ := by
    intro h
    exact hjk (congrArg Prod.fst (idxA_injective (a₁ := (j, b₀)) (a₂ := (k, c₀)) h))
  have hleft : (β + (Finsupp.single (idxA j b₀) 2 + Finsupp.single (idxA k c₀) 2) : Fin 99 →₀ ℕ)
      = (β + 2 • Finsupp.single (idxA j b₀) 1) + 2 • Finsupp.single (idxA k c₀) 1 := by
    rw [Finsupp.smul_single_one (idxA j b₀) 2, Finsupp.smul_single_one (idxA k c₀) 2,
      add_assoc]
  have h1 := entry_hermiteMvLp_prod (d := 99)
    (Finsupp.single (idxA j b₀) 2 + Finsupp.single (idxA k c₀) 2)
    (β + (Finsupp.single (idxA j b₀) 2 + Finsupp.single (idxA k c₀) 2)) β
  rw [hleft, prod_X_pow_two_two hpq, mul_assoc] at h1
  have h2 := entry_two_two (d := 99) hpq β
  rw [h1] at h2
  rw [twoTwoAt_eq_singles j k b₀ c₀, hleft]
  exact Complex.ofReal_injective h2

/-! ## The diagonal term and the rest of the matrix element -/

/-- **The quartic coefficient as the coefficient of a Hermite weight in the entry.**  At the row
`β + 2e_p + 2e_q` the matrix element of `(B_{ia})²` is the coefficient of that monomial times
the weight of `weight_twoTwoAt`, plus the sum over the other monomials of the square. -/
theorem magPoly_sq_entry_eq_coeff_mul_weight_add_rest (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ)
    (i : Fin 3) (a : Fin 8) {j k : Fin 3} (hjk : j ≠ k) (b₀ c₀ : Fin 8) (β : Fin 99 →₀ ℕ)
    (hm : twoTwoAt j k b₀ c₀ ∈ ((magPoly fabc i a) ^ 2).support) :
    inner ℂ (hermiteMvLp (β + twoTwoAt j k b₀ c₀))
        (((hermiteMvNorm β : ℝ) : ℂ)⁻¹ •
          pgLp (mulOp ((magPoly fabc i a) ^ 2) (hermiteMv β)))
      = coeff (twoTwoAt j k b₀ c₀) ((magPoly fabc i a) ^ 2) *
          (Real.sqrt (((β (idxA j b₀) : ℝ) + 1) * ((β (idxA j b₀) : ℝ) + 2))
            * Real.sqrt (((β (idxA k c₀) : ℝ) + 1) * ((β (idxA k c₀) : ℝ) + 2)) : ℂ)
        + ∑ m' ∈ (((magPoly fabc i a) ^ 2).support.erase (twoTwoAt j k b₀ c₀)),
            coeff m' ((magPoly fabc i a) ^ 2) *
              ((∏ t, gint (hermiteR ((β + twoTwoAt j k b₀ c₀) t)
                  * (Polynomial.X ^ (m' t) * hermiteR (β t)))
                / (hermiteNorm ((β + twoTwoAt j k b₀ c₀) t) * hermiteNorm (β t)) : ℝ) : ℂ) := by
  have hW := weight_twoTwoAt β hjk b₀ c₀
  rw [magPoly_sq_matrix_element]
  conv_lhs => rw [← Finset.add_sum_erase _ _ hm]
  rw [hW, Complex.ofReal_mul]

/-! ## The degree correspondence of the enumeration -/

/-- **The degree correspondence.**  On a degree-compatible enumeration a quartic row `β + m`
(`m ≠ 0`) sits strictly after the column and at degree distance at most `4`: the row index is
`e.symm (e k + m) > k`. -/
theorem degreeCompatible_quartic_row {e : ℕ ≃ (Fin 99 →₀ ℕ)}
    (hdeg : BookProof.HermiteBridgePhases.DegreeCompatible e)
    (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) (i : Fin 3) (a : Fin 8) {m : Fin 99 →₀ ℕ}
    (hm : m ∈ ((magPoly fabc i a) ^ 2).support) (hm0 : m ≠ 0) (k : ℕ) :
    k < e.symm (e k + m) ∧
      ((e (e.symm (e k + m))).degree : ℤ) - ((e k).degree : ℤ) ≤ 4 := by
  have hmdeg : m.degree ≤ 4 := degree_le_four_of_mem_support_magPoly_sq fabc i a hm
  have hmpos : 0 < m.degree := by
    rcases Nat.eq_zero_or_pos m.degree with h | h
    · exact absurd ((Finsupp.degree_eq_zero_iff m).mp h) hm0
    · exact h
  have hval : (e (e.symm (e k + m))).degree = (e k).degree + m.degree := by
    rw [Equiv.apply_symm_apply, map_add]
  constructor
  · by_contra hle
    have hjk : e.symm (e k + m) ≤ k := Nat.le_of_not_gt hle
    rcases lt_or_eq_of_le hjk with hlt | heq
    · have hmono := hdeg.degree_mono hlt
      have hdj : (e (e.symm (e k + m))).degree ≤ (e k).degree := by
        rw [Finsupp.degree_eq_sum, Finsupp.degree_eq_sum]
        exact hmono
      omega
    · have hkey : e k + m = e k := by
        rw [← Equiv.apply_symm_apply e (e k + m), heq]
      have h0 : e k + m = e k + 0 := by simpa using hkey
      exact hm0 (add_left_cancel h0)
  · omega

/-- The degree correspondence at the constructed enumeration `ymEnum` of
`BookProof.YangMillsCoreBasisGates`. -/
theorem ymEnum_quartic_row (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) (i : Fin 3) (a : Fin 8)
    {m : Fin 99 →₀ ℕ} (hm : m ∈ ((magPoly fabc i a) ^ 2).support) (hm0 : m ≠ 0) (k : ℕ) :
    k < BookProof.YangMillsCoreBasisGates.ymEnum.symm
        (BookProof.YangMillsCoreBasisGates.ymEnum k + m) ∧
      ((BookProof.YangMillsCoreBasisGates.ymEnum
            (BookProof.YangMillsCoreBasisGates.ymEnum.symm
              (BookProof.YangMillsCoreBasisGates.ymEnum k + m))).degree : ℤ)
        - ((BookProof.YangMillsCoreBasisGates.ymEnum k).degree : ℤ) ≤ 4 :=
  degreeCompatible_quartic_row BookProof.YangMillsCoreBasisGates.ymEnum_degreeCompatible
    fabc i a hm hm0 k

/-! ## The magnetic summand of a column entry of `ymHermCol` -/

/-- The polynomial-level Hamiltonian split by order, on an arbitrary polynomial. -/
theorem ymPoly_apply (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) (p : MvPolynomial (Fin 99) ℂ) :
    ymPoly fabc p
      = ((1 / 2 : ℝ) : ℂ) •
          ((∑ m : Fin 24, momOp (ymMomIdx m) (momOp (ymMomIdx m) p))
            + ∑ m : Fin 24, mulOp (magPoly fabc (decodeSpace m) (decodeColor m))
                (mulOp (magPoly fabc (decodeSpace m) (decodeColor m)) p)) :=
  by simp [ymPoly]

/-- **The magnetic square acting on the normalized polynomial**: `B² ψ_β` is the normalized
`(B² He_β)`. -/
theorem mulOp_sq_hpsi (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) (m : Fin 24) (β : Fin 99 →₀ ℕ) :
    mulOp (magPoly fabc (decodeSpace m) (decodeColor m))
        (mulOp (magPoly fabc (decodeSpace m) (decodeColor m)) (hpsi β))
      = ((hermiteMvNorm β : ℝ) : ℂ)⁻¹ •
          mulOp ((magPoly fabc (decodeSpace m) (decodeColor m)) ^ 2) (hermiteMv β) := by
  change ((mulOp (magPoly fabc (decodeSpace m) (decodeColor m))).comp
      (mulOp (magPoly fabc (decodeSpace m) (decodeColor m)))) (hpsi β)
    = ((hermiteMvNorm β : ℝ) : ℂ)⁻¹ •
        mulOp ((magPoly fabc (decodeSpace m) (decodeColor m)) ^ 2) (hermiteMv β)
  rw [← BookProof.HermiteBandHigher.mulOp_mul, mulOp_apply, hpsi, mulOp_apply, mul_smul_comm,
    pow_two]

/-- **A column entry of `ymHermCol` is half the momentum sum plus half the magnetic sum.** -/
theorem ymHermCol_entry_decomposition (e : ℕ ≃ (Fin 99 →₀ ℕ))
    (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) (k j : ℕ) :
    ymHermCol e fabc k j
      = ((1 / 2 : ℝ) : ℂ) *
          ((∑ m : Fin 24, inner ℂ (hermiteMvLp (e j))
              (pgLp (momOp (ymMomIdx m) (momOp (ymMomIdx m) (hpsi (e k))))))
            + ∑ m : Fin 24, inner ℂ (hermiteMvLp (e j))
                (((hermiteMvNorm (e k) : ℝ) : ℂ)⁻¹ •
                  pgLp (mulOp ((magPoly fabc (decodeSpace m) (decodeColor m)) ^ 2)
                    (hermiteMv (e k))))) := by
  have hmag : (∑ m : Fin 24, inner ℂ (hermiteMvLp (e j))
        (pgLp (mulOp (magPoly fabc (decodeSpace m) (decodeColor m))
          (mulOp (magPoly fabc (decodeSpace m) (decodeColor m)) (hpsi (e k))))))
      = ∑ m : Fin 24, inner ℂ (hermiteMvLp (e j))
          (((hermiteMvNorm (e k) : ℝ) : ℂ)⁻¹ •
            pgLp (mulOp ((magPoly fabc (decodeSpace m) (decodeColor m)) ^ 2)
              (hermiteMv (e k)))) :=
    Finset.sum_congr rfl fun m _ => by rw [mulOp_sq_hpsi, pgLp_smul]
  rw [ymHermCol_eq, hermCol_apply, ymPoly_apply, pgLp_smul, pgLp_add, pgLp_sum, pgLp_sum,
    inner_smul_right, inner_add_right, inner_sum, inner_sum, hmag]

/-- **The quartic coefficient is a summand of an actual column entry of `ymHermCol`.**  At the row
`e.symm (e k + 2e_p + 2e_q)` the magnetic summand of the column entry is the coefficient times
the explicit Hermite weight plus the rest; by `ymHermCol_entry_decomposition` that summand is
the `(i, a)` term of half the magnetic half of `ymHermCol e fabc k`. -/
theorem ymHermCol_quartic_summand (e : ℕ ≃ (Fin 99 →₀ ℕ))
    (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) (i : Fin 3) (a : Fin 8) {p q : Fin 3} (hpq : p ≠ q)
    (b₀ c₀ : Fin 8) (k : ℕ) (hm : twoTwoAt p q b₀ c₀ ∈ ((magPoly fabc i a) ^ 2).support) :
    inner ℂ (hermiteMvLp (e (e.symm (e k + twoTwoAt p q b₀ c₀))))
        (((hermiteMvNorm (e k) : ℝ) : ℂ)⁻¹ •
          pgLp (mulOp ((magPoly fabc i a) ^ 2) (hermiteMv (e k))))
      = coeff (twoTwoAt p q b₀ c₀) ((magPoly fabc i a) ^ 2) *
          (Real.sqrt (((e k (idxA p b₀) : ℝ) + 1) * ((e k (idxA p b₀) : ℝ) + 2))
            * Real.sqrt (((e k (idxA q c₀) : ℝ) + 1) * ((e k (idxA q c₀) : ℝ) + 2)) : ℂ)
        + ∑ m' ∈ (((magPoly fabc i a) ^ 2).support.erase (twoTwoAt p q b₀ c₀)),
            coeff m' ((magPoly fabc i a) ^ 2) *
              ((∏ t, gint (hermiteR ((e (e.symm (e k + twoTwoAt p q b₀ c₀))) t)
                  * (Polynomial.X ^ (m' t) * hermiteR (e k t)))
                / (hermiteNorm ((e (e.symm (e k + twoTwoAt p q b₀ c₀))) t)
                  * hermiteNorm (e k t)) : ℝ) : ℂ) := by
  have h := magPoly_sq_entry_eq_coeff_mul_weight_add_rest fabc i a hpq b₀ c₀ (e k) hm
  simpa using h

end

end BookProof.YangMillsQuarticEntry
