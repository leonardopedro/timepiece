import Mathlib
import BookProof.Toolbox.ChapterHermiteMvMatrixElement
import BookProof.Toolbox.ChapterHermiteQuarticEntry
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

### The complement of the diagonal summand is *zero*

* `gint_X_pow_mul_hermiteR_eq_zero`, `prod_weight_eq_zero_of_lt` — one-dimensional orthogonality
  at an exponent gap: a coordinate where `m'` has a smaller exponent than the row kills the
  whole product weight;
* `degree_twoTwoAt`, `eq_of_le_of_degree_le`, `neighbor_weight_eq_zero` — at total degree `4` a
  monomial that dominates the row coordinatewise *is* the row, so every other monomial of the
  square has a coordinate gap and zero weight;
* **`magPoly_sq_entry_eq_coeff_mul_weight`** — hence the entry of `(B_{ia})²` at the quartic row
  is *exactly* the quartic coefficient times the Hermite weight: no rest, no remainder;
* `magPoly_sq_rest_eq_zero` — the rest of the split `…_add_rest` is the zero sum, i.e. the bound
  on the complement in the vocabulary of that split.

### The three components and the magnetic half

* `magPair`, `magPair_ne` — the ordered spatial pair each component `B_{ia}` uses;
* **`magPoly_sq_entry_three`** — the three components of one colour at their own quartic rows sum
  to `Σᵢ (f_{ab₀c₀} − f_{ac₀b₀})² · weightᵢ`;
* `sum_fin24_decode`, **`ymHermCol_magnetic_half_three_components`** — the `24` magnetic
  components are the three spatial components at each of the eight colours, so the magnetic half
  of a column entry is a triple sum over `(colour, space)`;
* **`ymHermCol_entry_three_components`** — the column entry with the magnetic half so grouped;
* **`ymHermCol_magHalf_diagonal`**, **`ymHermCol_three_diagonal`** — the diagonal term of one
  component (resp. of the three components) is the corresponding summand of the magnetic half,
  with the other spatial components as the explicit complement.

### The momentum half is zero at the quartic row

* `momPoly_hpsi`, `inner_smul_hpsi_eq_zero` — the ladder form of `momOp` and the orthogonality
  of a shifted `hpsi` against a different row;
* **`momPoly_sq_entry_eq_zero_of_two_support`** — a square of one momentum direction changes only
  that coordinate (by `−2`, `0` or `+2`), so its entry vanishes at any row that raises two
  distinct coordinates;
* `momOp_sq_quartic_entry_eq_zero`, **`ymHermCol_momentum_half_eq_zero`** — every term of the
  momentum half vanishes at the quartic row `β + 2e_p + 2e_q`, hence so does the sum;
* **`ymHermCol_entry_eq_half_magnetic`**, `ymHermCol_entry_at_magPair_row` — at the quartic row
  the column entry of `ymHermCol` is exactly half the magnetic half.

### The other components contribute nothing at that row

* `slotDeg`, `slotDeg_add`, `slotDeg_single_zero`, `slotDeg_twoTwoAt` — how much exponent a
  monomial puts on one spatial slot: a single `X` puts `1` on its own slot and `0` elsewhere, and
  the quartic row puts `2` on each of its two slots;
* `mono_ne_twoTwoAt_of_slot_free` — hence a monomial of four `X`-factors that uses neither of the
  row's slots for one of those slots cannot *be* the row (the two sides disagree on `slotDeg`);
* `coeff_X_four_eq_zero_of_slot_free`, `coeff_magQuad_mul_eq_zero_of_slot_free` — the products of
  quadratic parts have no coefficient at the row when a row slot is missing;
* `coeff_pairForm_sq_eq_zero` — the linear (`idxD`) parts drop out, so the square of a component
  whose slots miss one of the row's slots has zero coefficient there;
* **`coeff_magPoly_sq_eq_zero_of_slot_free`** — the same for `(B_{ia})²`, and
  **`magPoly_sq_entry_eq_zero_of_slot_free`** — its matrix element at that row is **zero**;
* `coeff_magPoly_sq_of_magPair_left`, `..._right` — the matching component has the coefficient
  `(f_{ab₀c₀} − f_{ac₀b₀})²` at that row;
* `matchSpace`, `magPair_matchSpace`, `exists_slot_free` — the matching component and the free
  slot of every other one;
* **`magPoly_sq_offPair_coeff_eq_zero`**, **`ymHermCol_magHalf_offPair_eq_zero`** — the same
  statement summed over the off-pair components: the magnetic half has zero coefficient (and zero
  entry, `Finset.univ.erase (matchSpace p q)`) in every component whose pair is not the row's;
* **`ymHermCol_magHalf_entry_quartic`** — the magnetic half at a quartic row is
  `Σ_a (f_{ab₀c₀} − f_{ac₀b₀})²` times the row's Hermite weight;
* **`ymHermCol_entry_quartic`** — the exact column entry: half of that sum.

## Honest boundary
The decomposition is exact and unconditional: the magnetic square's entry at the quartic row has
**no** complement (`magPoly_sq_entry_eq_coeff_mul_weight`), and the momentum half of the column
entry is **zero** there (`ymHermCol_momentum_half_eq_zero`).  Nor is anything left undecided
inside the quartic row: all `24` magnetic components are evaluated there — the matching one by its
coefficient, the other `23` by `magPoly_sq_entry_eq_zero_of_slot_free` — so the magnetic half, and
hence the whole column entry, is the closed form `ymHermCol_entry_quartic`.  What the gate
`WCommBound (ymW e) (ymHermCol e fabc) B` still needs is not an entry computation at all: it is a
statement about the *weighted commutator*, in which this entry appears with a weight difference
`w_row − w_col` (the growth in `deg` of the closed form is exactly the quartic term that
`not_wCommBound_quartic` uses for the one-entry model), together with the entries away from the
quartic rows.  No bound on the commutator is proved here, and no gate claim is made.  See
`CONSOLIDATED_PLAN.md` §2026-11-28j.
-/

namespace BookProof.YangMillsQuarticEntry

open MvPolynomial BookProof.HermiteCore BookProof.HermiteProductCore
open BookProof.HermiteProductBasis BookProof.HermiteMvEntries BookProof.HermiteMvMatrixElement
open BookProof.HermiteBand BookProof.HermiteBandHigher BookProof.YangMillsHermite
open BookProof.YangMillsQuartic BookProof.YangMillsBandBounds BookProof.YangMillsAbelianEsa
open BookProof.QuadFockEsa BookProof.HermiteQuartic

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

/-! ## The complement of the diagonal summand vanishes

The split above keeps the other monomials of `(B_{ia})²` as an explicit "rest".  At the quartic
row that rest is **zero**: a monomial `m' ≠ 2e_p + 2e_q` of the square has a coordinate where
its exponent is below the row's (`m'` has no larger total degree, and it is not the row), and
the one-dimensional Hermite factor at that coordinate vanishes by orthogonality
(`gint_hermiteR_mul_eq_zero`).  So the entry is exactly its diagonal summand.
-/

/-- **One-dimensional orthogonality at an explicit exponent gap**: `∫ He_n · x^k He_b e^{-x²/2}`
vanishes when `k + b < n`. -/
theorem gint_X_pow_mul_hermiteR_eq_zero {b n k : ℕ} (h : k + b < n) :
    gint (hermiteR n * (Polynomial.X ^ k * hermiteR b)) = 0 := by
  refine gint_hermiteR_mul_eq_zero ?_
  have hb : hermiteR b ≠ 0 := (isMonicOfDegree_hermiteR b).ne_zero
  rw [Polynomial.natDegree_X_pow_mul k hb, natDegree_hermiteR]
  omega

/-- A Hermite factor whose exponent is below the row's is zero, hence the whole product weight
is zero. -/
theorem prod_weight_eq_zero_of_lt {d : ℕ} {m₀ m' β : Fin d →₀ ℕ} {t : Fin d}
    (h : m' t < m₀ t) :
    (∏ j, gint (hermiteR ((β + m₀) j) * (Polynomial.X ^ (m' j) * hermiteR (β j)))
        / (hermiteNorm ((β + m₀) j) * hermiteNorm (β j))) = 0 := by
  rw [Finset.prod_eq_zero_iff]
  refine ⟨t, Finset.mem_univ t, ?_⟩
  have hlt : m' t + β t < (β + m₀) t := by
    rw [Finsupp.coe_add, Pi.add_apply]
    omega
  rw [gint_X_pow_mul_hermiteR_eq_zero hlt, zero_div]

/-- **The quartic monomial has total degree four.** -/
theorem degree_twoTwoAt {j k : Fin 3} (hjk : j ≠ k) (b c : Fin 8) :
    (twoTwoAt j k b c).degree = 4 := by
  have hne : idxA j b ≠ idxA k c := by
    intro h
    exact hjk (congrArg Prod.fst (idxA_injective (a₁ := (j, b)) (a₂ := (k, c)) h))
  rw [twoTwoAt_eq_singles, map_add, Finsupp.degree_single, Finsupp.degree_single]

/-- **Rigidity at total degree four**: a multi-index of degree at most `4` that dominates, in
every coordinate, a multi-index of degree `4` *is* that multi-index. -/
theorem eq_of_le_of_degree_le {m₀ m' : Fin 99 →₀ ℕ} (hm₀ : m₀.degree = 4)
    (h₀ : m'.degree ≤ 4) (hle : ∀ t, m₀ t ≤ m' t) : m' = m₀ := by
  have hdeg : m₀.degree ≤ m'.degree := by
    rw [Finsupp.degree_eq_sum, Finsupp.degree_eq_sum]
    exact Finset.sum_le_sum fun t _ => hle t
  have hsum : ∑ t, m₀ t = ∑ t, m' t := by
    rw [← Finsupp.degree_eq_sum, ← Finsupp.degree_eq_sum]
    omega
  ext t
  exact ((Finset.sum_eq_sum_iff_of_le (fun t _ => hle t)).mp hsum t (Finset.mem_univ t)).symm

/-- **Every monomial of the magnetic square except the quartic one has zero weight at the
quartic row.** -/
theorem neighbor_weight_eq_zero (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) (i : Fin 3) (a : Fin 8)
    {j k : Fin 3} (hjk : j ≠ k) (b₀ c₀ : Fin 8) (β : Fin 99 →₀ ℕ) {m' : Fin 99 →₀ ℕ}
    (hm' : m' ∈ ((magPoly fabc i a) ^ 2).support) (hne : m' ≠ twoTwoAt j k b₀ c₀) :
    (∏ t, gint (hermiteR ((β + twoTwoAt j k b₀ c₀) t)
          * (Polynomial.X ^ (m' t) * hermiteR (β t)))
        / (hermiteNorm ((β + twoTwoAt j k b₀ c₀) t) * hermiteNorm (β t))) = 0 := by
  by_contra h
  have hall : ∀ t, (twoTwoAt j k b₀ c₀) t ≤ m' t := by
    intro t
    by_contra ht
    exact h (prod_weight_eq_zero_of_lt (t := t) (by omega))
  exact hne (eq_of_le_of_degree_le (degree_twoTwoAt hjk b₀ c₀)
    (degree_le_four_of_mem_support_magPoly_sq fabc i a hm') hall)

/-- **The matrix element of `(B_{ia})²` at the quartic row is exactly its diagonal summand.**
No hypothesis and no remainder: at the row `β + 2e_p + 2e_q` every other monomial of the square
contributes nothing, so the entry is the quartic coefficient times the Hermite weight. -/
theorem magPoly_sq_entry_eq_coeff_mul_weight (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) (i : Fin 3)
    (a : Fin 8) {j k : Fin 3} (hjk : j ≠ k) (b₀ c₀ : Fin 8) (β : Fin 99 →₀ ℕ) :
    inner ℂ (hermiteMvLp (β + twoTwoAt j k b₀ c₀))
        (((hermiteMvNorm β : ℝ) : ℂ)⁻¹ •
          pgLp (mulOp ((magPoly fabc i a) ^ 2) (hermiteMv β)))
      = coeff (twoTwoAt j k b₀ c₀) ((magPoly fabc i a) ^ 2) *
          ((Real.sqrt (((β (idxA j b₀) : ℝ) + 1) * ((β (idxA j b₀) : ℝ) + 2))
            * Real.sqrt (((β (idxA k c₀) : ℝ) + 1) * ((β (idxA k c₀) : ℝ) + 2)) : ℝ) : ℂ) := by
  rw [magPoly_sq_matrix_element, ← weight_twoTwoAt β hjk b₀ c₀]
  refine Finset.sum_eq_single (M := ℂ) (twoTwoAt j k b₀ c₀) ?_ ?_
  · intro m' hm' hne
    rw [neighbor_weight_eq_zero fabc i a hjk b₀ c₀ β hm' hne]
    simp
  · intro hmem
    have hc : coeff (twoTwoAt j k b₀ c₀) ((magPoly fabc i a) ^ 2) = 0 := by
      by_contra h
      exact hmem ((MvPolynomial.mem_support_iff).mpr h)
    rw [hc]
    simp

/-- **The complement bound.**  The rest of the split of
`magPoly_sq_entry_eq_coeff_mul_weight_add_rest` is not merely estimated: it is the zero sum.  This
is the statement "bound the complement of the quartic diagonal summand" in the vocabulary of that
split. -/
theorem magPoly_sq_rest_eq_zero (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) (i : Fin 3) (a : Fin 8)
    {j k : Fin 3} (hjk : j ≠ k) (b₀ c₀ : Fin 8) (β : Fin 99 →₀ ℕ) :
    (∑ m' ∈ (((magPoly fabc i a) ^ 2).support.erase (twoTwoAt j k b₀ c₀)),
        coeff m' ((magPoly fabc i a) ^ 2) *
          ((∏ t, gint (hermiteR ((β + twoTwoAt j k b₀ c₀) t)
              * (Polynomial.X ^ (m' t) * hermiteR (β t)))
            / (hermiteNorm ((β + twoTwoAt j k b₀ c₀) t) * hermiteNorm (β t)) : ℝ) : ℂ)) = 0 := by
  refine Finset.sum_eq_zero fun m' hm' => ?_
  rw [neighbor_weight_eq_zero fabc i a hjk b₀ c₀ β (Finset.mem_of_mem_erase hm')
    (Finset.ne_of_mem_erase hm')]
  simp

/-! ## The three magnetic components of one colour -/

/-- The ordered spatial pair each magnetic component uses in its quartic term: `B_{0a}` uses
`(1, 2)`, `B_{1a}` uses `(0, 2)` and `B_{2a}` uses `(0, 1)` (`magPoly_zero`, `magPoly_one`,
`magPoly_two`). -/
def magPair (i : Fin 3) : Fin 3 × Fin 3 :=
  match i with
  | 0 => (1, 2)
  | 1 => (0, 2)
  | 2 => (0, 1)

/-- The two slots of a magnetic component are distinct, so its quartic monomial has degree `4`. -/
theorem magPair_ne (i : Fin 3) : (magPair i).1 ≠ (magPair i).2 := by
  fin_cases i <;> decide

/-- **The three magnetic components of one colour, summed at their own quartic rows.**  The
quartic diagonal terms add up to `Σᵢ (f_{ab₀c₀} − f_{ac₀b₀})²` times the Hermite weight of the
`i`-th row.  Each term is exact: by `magPoly_sq_entry_eq_coeff_mul_weight` there is no rest. -/
theorem magPoly_sq_entry_three (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) (a : Fin 8) (b₀ c₀ : Fin 8)
    (β : Fin 99 →₀ ℕ) :
    ∑ i : Fin 3, inner ℂ
        (hermiteMvLp (β + twoTwoAt (magPair i).1 (magPair i).2 b₀ c₀))
        (((hermiteMvNorm β : ℝ) : ℂ)⁻¹ •
          pgLp (mulOp ((magPoly fabc i a) ^ 2) (hermiteMv β)))
      = ∑ i : Fin 3, (((fabc a b₀ c₀ : ℝ) : ℂ) - ((fabc a c₀ b₀ : ℝ) : ℂ)) ^ 2 *
          ((Real.sqrt (((β (idxA (magPair i).1 b₀) : ℝ) + 1)
              * ((β (idxA (magPair i).1 b₀) : ℝ) + 2))
            * Real.sqrt (((β (idxA (magPair i).2 c₀) : ℝ) + 1)
              * ((β (idxA (magPair i).2 c₀) : ℝ) + 2)) : ℝ) : ℂ) := by
  rw [Fin.sum_univ_three, Fin.sum_univ_three]
  simp only [magPair]
  rw [magPoly_sq_entry_eq_coeff_mul_weight fabc 0 a (j := 1) (k := 2) (by decide) b₀ c₀ β,
    coeff_magPoly_sq_zero,
    magPoly_sq_entry_eq_coeff_mul_weight fabc 1 a (j := 0) (k := 2) (by decide) b₀ c₀ β,
    ← twoTwo_def, coeff_magPoly_sq_one,
    magPoly_sq_entry_eq_coeff_mul_weight fabc 2 a (j := 0) (k := 1) (by decide) b₀ c₀ β,
    coeff_magPoly_sq_two]

/-! ## The magnetic half of a column of `ymHermCol` -/

/-- The `24` magnetic components are the three spatial components at each of the eight colours. -/
theorem sum_fin24_decode {M : Type*} [AddCommMonoid M] (F : Fin 3 → Fin 8 → M) :
    (∑ m : Fin 24, F (decodeSpace m) (decodeColor m)) = ∑ i : Fin 3, ∑ a : Fin 8, F i a := by
  rw [← Fintype.sum_prod_type (f := fun p : Fin 3 × Fin 8 => F p.1 p.2)]
  refine Finset.sum_bij (fun m _ => (decodeSpace m, decodeColor m)) ?_ ?_ ?_ ?_
  · intro m _
    exact Finset.mem_univ _
  · intro m _ n _ hmn
    have h1 : decodeSpace m = decodeSpace n := congrArg Prod.fst hmn
    have h2 : decodeColor m = decodeColor n := congrArg Prod.snd hmn
    have hv : m.val = (decodeSpace m).val * 8 + (decodeColor m).val := by
      rw [decodeSpace, decodeColor, Nat.mul_comm (m.val / 8) 8]
      exact (Nat.div_add_mod m.val 8).symm
    have hv' : n.val = (decodeSpace n).val * 8 + (decodeColor n).val := by
      rw [decodeSpace, decodeColor, Nat.mul_comm (n.val / 8) 8]
      exact (Nat.div_add_mod n.val 8).symm
    have h3 : (decodeSpace m).val = (decodeSpace n).val :=
      congrArg (fun p : Fin 3 × Fin 8 => p.1.val) hmn
    have h4 : (decodeColor m).val = (decodeColor n).val :=
      congrArg (fun p : Fin 3 × Fin 8 => p.2.val) hmn
    exact Fin.ext (by omega)
  · rintro ⟨i, a⟩ -
    refine ⟨⟨i.val * 8 + a.val, by have := i.isLt; have := a.isLt; omega⟩,
      Finset.mem_univ _, ?_⟩
    have ha : a.val < 8 := a.isLt
    ext
    · simp only [decodeSpace, Fin.val_mk]
      rw [Nat.mul_comm i.val 8, Nat.mul_add_div (by norm_num), Nat.div_eq_of_lt ha, Nat.add_zero]
    · simp only [decodeColor, Fin.val_mk]
      rw [Nat.mul_comm i.val 8, Nat.mul_add_mod, Nat.mod_eq_of_lt ha]
  · intro m _
    rfl

/-- **The magnetic half of a column entry, grouped into the three spatial components.**  The sum
over the `24` components of `½ Σ B_m²` is the sum over the eight colours of the sum over the
three spatial components of the magnetic field. -/
theorem ymHermCol_magnetic_half_three_components (e : ℕ ≃ (Fin 99 →₀ ℕ))
    (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) (k j : ℕ) :
    (∑ m : Fin 24, inner ℂ (hermiteMvLp (e j))
        (((hermiteMvNorm (e k) : ℝ) : ℂ)⁻¹ •
          pgLp (mulOp ((magPoly fabc (decodeSpace m) (decodeColor m)) ^ 2)
            (hermiteMv (e k)))))
      = ∑ i : Fin 3, ∑ a : Fin 8, inner ℂ (hermiteMvLp (e j))
          (((hermiteMvNorm (e k) : ℝ) : ℂ)⁻¹ •
            pgLp (mulOp ((magPoly fabc i a) ^ 2) (hermiteMv (e k)))) :=
  sum_fin24_decode fun i a => inner ℂ (hermiteMvLp (e j))
    (((hermiteMvNorm (e k) : ℝ) : ℂ)⁻¹ •
      pgLp (mulOp ((magPoly fabc i a) ^ 2) (hermiteMv (e k))))

/-- **The column entry of `ymHermCol` with its magnetic half split by component.** -/
theorem ymHermCol_entry_three_components (e : ℕ ≃ (Fin 99 →₀ ℕ))
    (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) (k j : ℕ) :
    ymHermCol e fabc k j
      = ((1 / 2 : ℝ) : ℂ) *
          ((∑ m : Fin 24, inner ℂ (hermiteMvLp (e j))
              (pgLp (momOp (ymMomIdx m) (momOp (ymMomIdx m) (hpsi (e k))))))
            + ∑ i : Fin 3, ∑ a : Fin 8, inner ℂ (hermiteMvLp (e j))
                (((hermiteMvNorm (e k) : ℝ) : ℂ)⁻¹ •
                  pgLp (mulOp ((magPoly fabc i a) ^ 2) (hermiteMv (e k))))) := by
  rw [ymHermCol_entry_decomposition, ymHermCol_magnetic_half_three_components]

/-- **The diagonal term of one component inside the magnetic half.**  At `B_{ia}`'s quartic row
the magnetic half of the column entry is the component's exact entry plus the sum over the other
spatial components (`Finset.univ.erase i`).  The component term is the coefficient times the
explicit Hermite weight, with no remainder, by
`magPoly_sq_entry_eq_coeff_mul_weight`. -/
theorem ymHermCol_magHalf_diagonal (e : ℕ ≃ (Fin 99 →₀ ℕ))
    (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) (i : Fin 3) (a : Fin 8) (b₀ c₀ : Fin 8) (k : ℕ) :
    (∑ i' : Fin 3, ∑ a' : Fin 8, inner ℂ
        (hermiteMvLp (e (e.symm (e k + twoTwoAt (magPair i).1 (magPair i).2 b₀ c₀))))
        (((hermiteMvNorm (e k) : ℝ) : ℂ)⁻¹ •
          pgLp (mulOp ((magPoly fabc i' a') ^ 2) (hermiteMv (e k)))))
      = coeff (twoTwoAt (magPair i).1 (magPair i).2 b₀ c₀) ((magPoly fabc i a) ^ 2) *
          ((Real.sqrt (((e k (idxA (magPair i).1 b₀) : ℝ) + 1)
              * ((e k (idxA (magPair i).1 b₀) : ℝ) + 2))
            * Real.sqrt (((e k (idxA (magPair i).2 c₀) : ℝ) + 1)
              * ((e k (idxA (magPair i).2 c₀) : ℝ) + 2)) : ℝ) : ℂ)
        + ∑ a' ∈ (Finset.univ.erase a), inner ℂ
            (hermiteMvLp (e (e.symm (e k + twoTwoAt (magPair i).1 (magPair i).2 b₀ c₀))))
            (((hermiteMvNorm (e k) : ℝ) : ℂ)⁻¹ •
              pgLp (mulOp ((magPoly fabc i a') ^ 2) (hermiteMv (e k))))
        + ∑ i' ∈ (Finset.univ.erase i), ∑ a' : Fin 8, inner ℂ
            (hermiteMvLp (e (e.symm (e k + twoTwoAt (magPair i).1 (magPair i).2 b₀ c₀))))
            (((hermiteMvNorm (e k) : ℝ) : ℂ)⁻¹ •
              pgLp (mulOp ((magPoly fabc i' a') ^ 2) (hermiteMv (e k)))) := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  rw [← Finset.add_sum_erase (Finset.univ : Finset (Fin 8))
    (fun a' => inner ℂ
      (hermiteMvLp (e (e.symm (e k + twoTwoAt (magPair i).1 (magPair i).2 b₀ c₀))))
      (((hermiteMvNorm (e k) : ℝ) : ℂ)⁻¹ •
        pgLp (mulOp ((magPoly fabc i a') ^ 2) (hermiteMv (e k))))) (Finset.mem_univ a)]
  rw [Equiv.apply_symm_apply, magPoly_sq_entry_eq_coeff_mul_weight fabc i a (magPair_ne i) b₀ c₀
    (e k)]

/-- **The three components' diagonal terms at the column `e k`.**  The sum of the three exact
matrix elements is the sum of the three coefficients times their weights. -/
theorem ymHermCol_three_diagonal (e : ℕ ≃ (Fin 99 →₀ ℕ))
    (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) (a : Fin 8) (b₀ c₀ : Fin 8) (k : ℕ) :
    ∑ i : Fin 3, inner ℂ
        (hermiteMvLp (e (e.symm (e k + twoTwoAt (magPair i).1 (magPair i).2 b₀ c₀))))
        (((hermiteMvNorm (e k) : ℝ) : ℂ)⁻¹ •
          pgLp (mulOp ((magPoly fabc i a) ^ 2) (hermiteMv (e k))))
      = ∑ i : Fin 3, (((fabc a b₀ c₀ : ℝ) : ℂ) - ((fabc a c₀ b₀ : ℝ) : ℂ)) ^ 2 *
          ((Real.sqrt (((e k (idxA (magPair i).1 b₀) : ℝ) + 1)
              * ((e k (idxA (magPair i).1 b₀) : ℝ) + 2))
            * Real.sqrt (((e k (idxA (magPair i).2 c₀) : ℝ) + 1)
              * ((e k (idxA (magPair i).2 c₀) : ℝ) + 2)) : ℝ) : ℂ) := by
  rw [← magPoly_sq_entry_three fabc a b₀ c₀ (e k)]
  exact Finset.sum_congr rfl fun i _ => by rw [Equiv.apply_symm_apply]

-- `momPoly` is the same operator as `momOp` (`momPoly_eq_ymMomOp`), used below for the ladder
-- form; the toolbox module is not opened wholesale because it also declares `pgLp_smul`.
local notation "momPoly" => BookProof.NavierStokesFlow.DifferentialL2.momPoly

/-! ## The momentum half vanishes at the quartic row

`momOp i ∘ momOp i` is the square of the momentum in one coordinate, so it changes only that
coordinate — by `−2`, `0` or `+2`.  A quartic row `β + 2e_p + 2e_q` raises *two* distinct
coordinates, so every term of the momentum half vanishes there.  This closes the last piece of the
column entry that §2026-11-28f left open: at the quartic row the entry is half the magnetic half.
-/

theorem momPoly_hpsi (i : Fin 99) (α : Fin 99 →₀ ℕ) :
    momPoly i (hpsi α)
      = ((Complex.I / 2) * ((Real.sqrt ((α i : ℝ) + 1) : ℝ) : ℂ)) • hpsi (α + Finsupp.single i 1)
        + ((-Complex.I / 2) * ((Real.sqrt (α i : ℝ) : ℝ) : ℂ)) • hpsi (α - Finsupp.single i 1) := by
  rw [momPoly_eq]
  simp only [LinearMap.add_apply, LinearMap.smul_apply, crePoly_hpsi, annPoly_hpsi, smul_smul]
  congr 1
  ring_nf

theorem inner_smul_hpsi_eq_zero {γ α : Fin 99 →₀ ℕ} (c : ℂ) (h : γ ≠ α) :
    inner ℂ (hermiteMvLp γ) (pgLp (c • hpsi α)) = 0 := by
  rw [BookProof.HermiteMvMatrixElement.pgLp_smul, pgLp_hpsi, inner_smul_right,
    inner_hermiteMvLp]
  simp [h]

theorem momPoly_sq_entry_eq_zero_of_two_support {m : Fin 99 →₀ ℕ} {j k : Fin 99} (hjk : j ≠ k)
    (hj : m j ≠ 0) (hk : m k ≠ 0) (i : Fin 99) (α : Fin 99 →₀ ℕ) :
    inner ℂ (hermiteMvLp (α + m)) (pgLp (momPoly i (momPoly i (hpsi α)))) = 0 := by
  set t : Fin 99 := if i = j then k else j with htdef
  have ht : t ≠ i := by
    by_cases hi : i = j
    · rw [htdef, if_pos hi, hi]; exact Ne.symm hjk
    · rw [htdef, if_neg hi]; exact Ne.symm hi
  have hmt : m t ≠ 0 := by
    by_cases hi : i = j
    · rw [htdef, if_pos hi]; exact hk
    · rw [htdef, if_neg hi]; exact hj
  have h1 : (α + Finsupp.single i (1 : ℕ) + Finsupp.single i (1 : ℕ)) t = α t := by
    rw [Finsupp.add_apply, Finsupp.add_apply, Finsupp.single_eq_of_ne ht, add_zero, add_zero]
  have h2 : (α + Finsupp.single i (1 : ℕ) - Finsupp.single i (1 : ℕ)) t = α t := by
    rw [Finsupp.tsub_apply, Finsupp.add_apply, Finsupp.single_eq_of_ne ht, Nat.add_sub_cancel]
  have h3 : (α - Finsupp.single i (1 : ℕ) + Finsupp.single i (1 : ℕ)) t = α t := by
    rw [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_of_ne ht, Nat.sub_zero, add_zero]
  have h4 : (α - Finsupp.single i (1 : ℕ) - Finsupp.single i (1 : ℕ)) t = α t := by
    rw [Finsupp.tsub_apply, Finsupp.tsub_apply, Finsupp.single_eq_of_ne ht, Nat.sub_zero,
      Nat.sub_zero]
  have hrow : (α + m) t = α t + m t := Finsupp.add_apply α m t
  have hne : ∀ {γ : Fin 99 →₀ ℕ}, γ t = α t → α + m ≠ γ := by
    intro γ hγ heq
    have hv := congrArg (fun v : Fin 99 →₀ ℕ => v t) heq
    change (α + m) t = γ t at hv
    rw [hrow, hγ] at hv
    have hpos : 0 < m t := Nat.pos_of_ne_zero hmt
    omega
  rw [momPoly_hpsi i α, LinearMap.map_add, LinearMap.map_smul, LinearMap.map_smul,
    momPoly_hpsi, momPoly_hpsi, smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul]
  simp only [BookProof.HermiteMvMatrixElement.pgLp_add,
    BookProof.HermiteMvMatrixElement.pgLp_smul, pgLp_hpsi, inner_add_right, inner_smul_right,
    inner_hermiteMvLp]
  rw [if_neg (hne h1), if_neg (hne h2), if_neg (hne h3), if_neg (hne h4)]
  ring

/-- `idxA p b₀ ≠ idxA q c₀` for distinct spatial slots. -/
theorem idxA_ne_of_ne {p q : Fin 3} (hpq : p ≠ q) (b₀ c₀ : Fin 8) :
    idxA p b₀ ≠ idxA q c₀ := by
  intro h
  exact hpq (congrArg Prod.fst (idxA_injective (a₁ := (p, b₀)) (a₂ := (q, c₀)) h))

/-- **The momentum square kills the quartic row.**  `momOp i ∘ momOp i` changes only coordinate
`i`, by `−2`, `0` or `+2`, so it cannot raise two distinct coordinates by `2`. -/
theorem momOp_sq_quartic_entry_eq_zero (i : Fin 99) (α : Fin 99 →₀ ℕ) {p q : Fin 3}
    (hpq : p ≠ q) (b₀ c₀ : Fin 8) :
    inner ℂ (hermiteMvLp (α + twoTwoAt p q b₀ c₀))
      (pgLp (momOp i (momOp i (hpsi α)))) = 0 := by
  rw [← BookProof.HermiteRelative.momPoly_eq_ymMomOp]
  refine momPoly_sq_entry_eq_zero_of_two_support (idxA_ne_of_ne hpq b₀ c₀) ?_ ?_ i α
  · rw [twoTwoAt_eq_singles, Finsupp.add_apply, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne (idxA_ne_of_ne hpq b₀ c₀)]
    norm_num
  · rw [twoTwoAt_eq_singles, Finsupp.add_apply, Finsupp.single_eq_of_ne
      (Ne.symm (idxA_ne_of_ne hpq b₀ c₀)), Finsupp.single_eq_same]
    norm_num

/-- **The momentum half of a `ymHermCol` column entry at the quartic row is zero.** -/
theorem ymHermCol_momentum_half_eq_zero (e : ℕ ≃ (Fin 99 →₀ ℕ)) (k : ℕ) {p q : Fin 3}
    (hpq : p ≠ q) (b₀ c₀ : Fin 8) :
    (∑ m : Fin 24, inner ℂ (hermiteMvLp (e (e.symm (e k + twoTwoAt p q b₀ c₀))))
        (pgLp (momOp (ymMomIdx m) (momOp (ymMomIdx m) (hpsi (e k)))))) = 0 := by
  refine Finset.sum_eq_zero (M := ℂ) fun m _ => ?_
  rw [Equiv.apply_symm_apply]
  exact momOp_sq_quartic_entry_eq_zero (ymMomIdx m) (e k) hpq b₀ c₀

/-- **At the quartic row the column entry of `ymHermCol` is half the magnetic half.**  The
momentum half vanishes (`ymHermCol_momentum_half_eq_zero`), so what is left is the magnetic sum. -/
theorem ymHermCol_entry_eq_half_magnetic (e : ℕ ≃ (Fin 99 →₀ ℕ))
    (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) (k : ℕ) {p q : Fin 3} (hpq : p ≠ q) (b₀ c₀ : Fin 8) :
    ymHermCol e fabc k (e.symm (e k + twoTwoAt p q b₀ c₀))
      = ((1 / 2 : ℝ) : ℂ) *
          (∑ i : Fin 3, ∑ a : Fin 8, inner ℂ
            (hermiteMvLp (e (e.symm (e k + twoTwoAt p q b₀ c₀))))
            (((hermiteMvNorm (e k) : ℝ) : ℂ)⁻¹ •
              pgLp (mulOp ((magPoly fabc i a) ^ 2) (hermiteMv (e k))))) := by
  rw [ymHermCol_entry_three_components e fabc k (e.symm (e k + twoTwoAt p q b₀ c₀)),
    ymHermCol_momentum_half_eq_zero e k hpq b₀ c₀, zero_add]

/-- **The quartic row of a magnetic component**: the column entry is half its magnetic half. -/
theorem ymHermCol_entry_at_magPair_row (e : ℕ ≃ (Fin 99 →₀ ℕ))
    (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) (i : Fin 3) (b₀ c₀ : Fin 8) (k : ℕ) :
    ymHermCol e fabc k (e.symm (e k + twoTwoAt (magPair i).1 (magPair i).2 b₀ c₀))
      = ((1 / 2 : ℝ) : ℂ) *
          (∑ i' : Fin 3, ∑ a' : Fin 8, inner ℂ
            (hermiteMvLp (e (e.symm (e k + twoTwoAt (magPair i).1 (magPair i).2 b₀ c₀))))
            (((hermiteMvNorm (e k) : ℝ) : ℂ)⁻¹ •
              pgLp (mulOp ((magPoly fabc i' a') ^ 2) (hermiteMv (e k))))) :=
  ymHermCol_entry_eq_half_magnetic e fabc k (magPair_ne i) b₀ c₀


/-! ## How much exponent a monomial puts on one spatial slot -/

/-- The total exponent a multi-index puts on the `8` colour coordinates of one spatial slot. -/
def slotDeg (l : Fin 3) (m : Fin 99 →₀ ℕ) : ℕ := ∑ a : Fin 8, m (idxA l a)

theorem slotDeg_add (l : Fin 3) (m m' : Fin 99 →₀ ℕ) :
    slotDeg l (m + m') = slotDeg l m + slotDeg l m' := by
  simp only [slotDeg, Finsupp.coe_add, Pi.add_apply, Finset.sum_add_distrib]

/-- A monomial carrying no exponent on slot `l` contributes nothing to `slotDeg l`. -/
theorem slotDeg_single_zero (l j : Fin 3) (h : l ≠ j) (b : Fin 8) :
    slotDeg l (Finsupp.single (idxA j b) (1 : ℕ)) = 0 := by
  refine Finset.sum_eq_zero fun a _ => ?_
  by_cases hab : a = b
  · subst hab
    rw [Finsupp.single_eq_of_ne]
    intro hh
    exact h ((idxA_eq_iff.mp hh).1)
  · rw [Finsupp.single_eq_of_ne]
    intro hh
    exact hab ((idxA_eq_iff.mp hh).2)

theorem slotDeg_single_self (l : Fin 3) (b : Fin 8) :
    slotDeg l (Finsupp.single (idxA l b) (1 : ℕ)) = 1 := by
  refine (Finset.sum_eq_single b ?_ ?_).trans ?_
  · intro a _ hab
    rw [Finsupp.single_eq_of_ne]
    intro hh
    exact hab ((idxA_eq_iff.mp hh).2)
  · intro hb
    exact absurd (Finset.mem_univ b) hb
  · rw [Finsupp.single_eq_same]

/-- The quartic monomial puts exponent `2` on each of the two slots it names. -/
theorem slotDeg_twoTwoAt_left {p q : Fin 3} (hpq : p ≠ q) (b₀ c₀ : Fin 8) :
    slotDeg p (twoTwoAt p q b₀ c₀) = 2 := by
  have hne : idxA p b₀ ≠ idxA q c₀ := idxA_ne_of_ne hpq b₀ c₀
  refine (Finset.sum_eq_single b₀ ?_ ?_).trans ?_
  · intro a _ hab
    rw [twoTwoAt_eq_singles, Finsupp.add_apply, Finsupp.single_eq_of_ne, Finsupp.single_eq_of_ne,
      add_zero]
    · intro hh
      exact hpq ((idxA_eq_iff.mp hh).1)
    · intro hh
      exact hab ((idxA_eq_iff.mp hh).2)
  · intro hb
    exact absurd (Finset.mem_univ b₀) hb
  · rw [twoTwoAt_eq_singles, Finsupp.add_apply, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne hne, add_zero]

theorem slotDeg_twoTwoAt {p q l : Fin 3} (hpq : p ≠ q) (hl : l = p ∨ l = q) (b₀ c₀ : Fin 8) :
    slotDeg l (twoTwoAt p q b₀ c₀) = 2 := by
  rcases hl with rfl | rfl
  · exact slotDeg_twoTwoAt_left hpq b₀ c₀
  · rw [twoTwoAt_swap]
    exact slotDeg_twoTwoAt_left (Ne.symm hpq) c₀ b₀

/-- **No monomial of four `X`-factors can miss a slot the row carries.**  If a slot `l` of the row
`2x_{A(p,b₀)} + 2x_{A(q,c₀)}` appears in none of the four factors, the two sides disagree on
`slotDeg l`. -/
theorem mono_ne_twoTwoAt_of_slot_free {p q l : Fin 3} (hpq : p ≠ q) (hl : l = p ∨ l = q)
    {j k j' k' : Fin 3} (hlj : l ≠ j) (hlk : l ≠ k) (hlj' : l ≠ j') (hlk' : l ≠ k')
    {b c b' c' b₀ c₀ : Fin 8} :
    (Finsupp.single (idxA j b) (1 : ℕ) + Finsupp.single (idxA k c) (1 : ℕ)
        + (Finsupp.single (idxA j' b') (1 : ℕ) + Finsupp.single (idxA k' c') (1 : ℕ)))
      ≠ twoTwoAt p q b₀ c₀ := by
  intro h
  have hd := congrArg (slotDeg l) h
  simp only [slotDeg_add, slotDeg_single_zero l j hlj, slotDeg_single_zero l k hlk,
    slotDeg_single_zero l j' hlj', slotDeg_single_zero l k' hlk', slotDeg_twoTwoAt hpq hl,
    add_zero] at hd
  omega

theorem coeff_X_four_eq_zero_of_slot_free {p q l : Fin 3} (hpq : p ≠ q) (hl : l = p ∨ l = q)
    {j k j' k' : Fin 3} (hlj : l ≠ j) (hlk : l ≠ k) (hlj' : l ≠ j') (hlk' : l ≠ k')
    {b c b' c' b₀ c₀ : Fin 8} :
    coeff (twoTwoAt p q b₀ c₀)
      ((X (idxA j b) * X (idxA k c)) * (X (idxA j' b') * X (idxA k' c'))
        : MvPolynomial (Fin 99) ℂ) = 0 := by
  rw [coeff_X_four, if_neg]
  intro hcon
  exact mono_ne_twoTwoAt_of_slot_free hpq hl hlj hlk hlj' hlk' hcon

theorem coeff_magQuad_mul_eq_zero_of_slot_free (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) (a : Fin 8)
    {p q l : Fin 3} (hpq : p ≠ q) (hl : l = p ∨ l = q) {j k j' k' : Fin 3} (hlj : l ≠ j)
    (hlk : l ≠ k) (hlj' : l ≠ j') (hlk' : l ≠ k') (b₀ c₀ : Fin 8) :
    coeff (twoTwoAt p q b₀ c₀) (magQuad fabc j k a * magQuad fabc j' k' a) = 0 := by
  rw [magQuad, magQuad,
    ← Finset.sum_product (f := fun x : Fin 8 × Fin 8 => ((fabc a x.1 x.2 : ℝ) : ℂ) •
      (X (idxA j x.1) * X (idxA k x.2))),
    ← Finset.sum_product (f := fun x : Fin 8 × Fin 8 => ((fabc a x.1 x.2 : ℝ) : ℂ) •
      (X (idxA j' x.1) * X (idxA k' x.2))),
    Finset.sum_mul_sum]
  simp only [Finset.univ_product_univ, coeff_sum]
  refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => ?_
  rw [smul_mul_smul, coeff_smul, smul_eq_mul,
    coeff_X_four_eq_zero_of_slot_free hpq hl hlj hlk hlj' hlk', mul_zero]

/-! ## The slot-free pair form -/

/-- **A slot of the row that the component does not use kills the square.**  If `l` is one of the
row's two slots but sits in neither of the component's slots, then every monomial of
`((Q_{jk} − Q_{kj}) + (X d₁ − X d₂))²` misses `l`'s coordinates and so is not the row. -/
theorem coeff_pairForm_sq_eq_zero (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) (a : Fin 8) {j k : Fin 3}
    {p q l : Fin 3} (hpq : p ≠ q) (hl : l = p ∨ l = q) (hlj : l ≠ j) (hlk : l ≠ k)
    (b₀ c₀ : Fin 8) {d₁ d₂ : Fin 99} (hd₁ : (twoTwoAt p q b₀ c₀) d₁ = 0)
    (hd₂ : (twoTwoAt p q b₀ c₀) d₂ = 0) :
    coeff (twoTwoAt p q b₀ c₀)
      (((magQuad fabc j k a - magQuad fabc k j a) + (X d₁ - X d₂)) ^ 2) = 0 := by
  have hA : coeff (twoTwoAt p q b₀ c₀) ((magQuad fabc j k a - magQuad fabc k j a) ^ 2) = 0 := by
    have h2 : ((2 : MvPolynomial (Fin 99) ℂ) * magQuad fabc j k a * magQuad fabc k j a)
        = magQuad fabc j k a * magQuad fabc k j a
          + magQuad fabc j k a * magQuad fabc k j a := by
      rw [two_mul, add_mul]
    rw [sub_sq, h2, pow_two (magQuad fabc j k a), pow_two (magQuad fabc k j a), coeff_add,
      coeff_sub, coeff_add,
      coeff_magQuad_mul_eq_zero_of_slot_free fabc a hpq hl (j := j) (k := k) (j' := j) (k' := k)
        hlj hlk hlj hlk b₀ c₀,
      coeff_magQuad_mul_eq_zero_of_slot_free fabc a hpq hl (j := j) (k := k) (j' := k) (k' := j)
        hlj hlk hlk hlj b₀ c₀,
      coeff_magQuad_mul_eq_zero_of_slot_free fabc a hpq hl (j := k) (k := j) (j' := k) (k' := j)
        hlk hlj hlk hlj b₀ c₀]
    ring
  have hAL : coeff (twoTwoAt p q b₀ c₀)
      (((2 : MvPolynomial (Fin 99) ℂ) * (magQuad fabc j k a - magQuad fabc k j a))
        * (X d₁ - X d₂)) = 0 := by
    rw [two_mul, add_mul, coeff_add,
      coeff_mul_lin_zero (twoTwoAt p q b₀ c₀) hd₁ hd₂ (magQuad fabc j k a - magQuad fabc k j a),
      add_zero]
  rw [add_sq, coeff_add, coeff_add, hA, hAL,
    coeff_lin_sq_zero (twoTwoAt p q b₀ c₀) hd₁ hd₂]
  ring

/-- **The coefficient of an off-slot component is zero, `i = 0`.**  The row's quartic monomial is
not a monomial of `(B_{0a})²` when one of the row's slots is unused by that component. -/
theorem coeff_magPoly_zero_sq_eq_zero_of_slot_free (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) (a : Fin 8)
    {p q l : Fin 3} (hpq : p ≠ q) (hl : l = p ∨ l = q) (h₁ : l ≠ 1) (h₂ : l ≠ 2)
    (b₀ c₀ : Fin 8) : coeff (twoTwoAt p q b₀ c₀) ((magPoly fabc 0 a) ^ 2) = 0 := by
  have hp : magPoly fabc 0 a
      = (magQuad fabc 1 2 a - magQuad fabc 2 1 a)
        + (X (idxD 1 2 a) - X (idxD 2 1 a)) := by
    rw [magPoly_zero]
    ring
  have hd₁ : (twoTwoAt p q b₀ c₀) (idxD 1 2 a) = 0 := twoTwoAt_idxD p q b₀ c₀ 1 2 a
  have hd₂ : (twoTwoAt p q b₀ c₀) (idxD 2 1 a) = 0 := twoTwoAt_idxD p q b₀ c₀ 2 1 a
  rw [hp]
  exact coeff_pairForm_sq_eq_zero (j := 1) (k := 2) fabc a hpq hl h₁ h₂ b₀ c₀ hd₁ hd₂

/-- **The coefficient of an off-slot component is zero, `i = 1`.** -/
theorem coeff_magPoly_one_sq_eq_zero_of_slot_free (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) (a : Fin 8)
    {p q l : Fin 3} (hpq : p ≠ q) (hl : l = p ∨ l = q) (h₁ : l ≠ 0) (h₂ : l ≠ 2)
    (b₀ c₀ : Fin 8) : coeff (twoTwoAt p q b₀ c₀) ((magPoly fabc 1 a) ^ 2) = 0 := by
  have hp : magPoly fabc 1 a
      = (magQuad fabc 2 0 a - magQuad fabc 0 2 a)
        + (X (idxD 2 0 a) - X (idxD 0 2 a)) := by
    rw [magPoly_one]
    ring
  have hd₁ : (twoTwoAt p q b₀ c₀) (idxD 2 0 a) = 0 := twoTwoAt_idxD p q b₀ c₀ 2 0 a
  have hd₂ : (twoTwoAt p q b₀ c₀) (idxD 0 2 a) = 0 := twoTwoAt_idxD p q b₀ c₀ 0 2 a
  rw [hp]
  exact coeff_pairForm_sq_eq_zero (j := 2) (k := 0) fabc a hpq hl h₂ h₁ b₀ c₀ hd₁ hd₂

/-- **The coefficient of an off-slot component is zero, `i = 2`.** -/
theorem coeff_magPoly_two_sq_eq_zero_of_slot_free (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) (a : Fin 8)
    {p q l : Fin 3} (hpq : p ≠ q) (hl : l = p ∨ l = q) (h₁ : l ≠ 0) (h₂ : l ≠ 1)
    (b₀ c₀ : Fin 8) : coeff (twoTwoAt p q b₀ c₀) ((magPoly fabc 2 a) ^ 2) = 0 := by
  have hp : magPoly fabc 2 a
      = (magQuad fabc 0 1 a - magQuad fabc 1 0 a)
        + (X (idxD 0 1 a) - X (idxD 1 0 a)) := by
    rw [magPoly_two]
    ring
  have hd₁ : (twoTwoAt p q b₀ c₀) (idxD 0 1 a) = 0 := twoTwoAt_idxD p q b₀ c₀ 0 1 a
  have hd₂ : (twoTwoAt p q b₀ c₀) (idxD 1 0 a) = 0 := twoTwoAt_idxD p q b₀ c₀ 1 0 a
  rw [hp]
  exact coeff_pairForm_sq_eq_zero (j := 0) (k := 1) fabc a hpq hl h₁ h₂ b₀ c₀ hd₁ hd₂

/-- **The coefficient of an off-slot component is zero.**  The row's quartic monomial is not a
monomial of `(B_{ia})²` when one of the row's slots is unused by component `i`. -/
theorem coeff_magPoly_sq_eq_zero_of_slot_free (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) (i : Fin 3)
    (a : Fin 8) {p q l : Fin 3} (hpq : p ≠ q) (hl : l = p ∨ l = q) (h₁ : l ≠ (magPair i).1)
    (h₂ : l ≠ (magPair i).2) (b₀ c₀ : Fin 8) :
    coeff (twoTwoAt p q b₀ c₀) ((magPoly fabc i a) ^ 2) = 0 := by
  fin_cases i
  · exact coeff_magPoly_zero_sq_eq_zero_of_slot_free fabc a hpq hl (by simpa [magPair] using h₁)
      (by simpa [magPair] using h₂) b₀ c₀
  · exact coeff_magPoly_one_sq_eq_zero_of_slot_free fabc a hpq hl (by simpa [magPair] using h₁)
      (by simpa [magPair] using h₂) b₀ c₀
  · exact coeff_magPoly_two_sq_eq_zero_of_slot_free fabc a hpq hl (by simpa [magPair] using h₁)
      (by simpa [magPair] using h₂) b₀ c₀

/-- **The matrix element of an off-slot component vanishes at the quartic row.**  With no
remainder anywhere (`magPoly_sq_entry_eq_coeff_mul_weight`) the entry *is* the coefficient times
the weight, and the coefficient is zero. -/
theorem magPoly_sq_entry_eq_zero_of_slot_free (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) (i : Fin 3)
    (a : Fin 8) {p q l : Fin 3} (hpq : p ≠ q) (hl : l = p ∨ l = q) (h₁ : l ≠ (magPair i).1)
    (h₂ : l ≠ (magPair i).2) (b₀ c₀ : Fin 8) (β : Fin 99 →₀ ℕ) :
    inner ℂ (hermiteMvLp (β + twoTwoAt p q b₀ c₀))
        (((hermiteMvNorm β : ℝ) : ℂ)⁻¹ •
          pgLp (mulOp ((magPoly fabc i a) ^ 2) (hermiteMv β))) = 0 := by
  rw [magPoly_sq_entry_eq_coeff_mul_weight fabc i a hpq b₀ c₀ β,
    coeff_magPoly_sq_eq_zero_of_slot_free fabc i a hpq hl h₁ h₂ b₀ c₀]
  simp

/-! ## The matching component -/

/-- **The component whose pair matches the row has the quartic coefficient** (same order). -/
theorem coeff_magPoly_sq_of_magPair_left (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) (i : Fin 3) (a : Fin 8)
    {p q : Fin 3} (h : magPair i = (p, q)) (b₀ c₀ : Fin 8) :
    coeff (twoTwoAt p q b₀ c₀) ((magPoly fabc i a) ^ 2)
      = (((fabc a b₀ c₀ : ℝ) : ℂ) - ((fabc a c₀ b₀ : ℝ) : ℂ)) ^ 2 := by
  fin_cases i
  · obtain ⟨rfl, rfl⟩ := h
    exact coeff_magPoly_sq_zero fabc a b₀ c₀
  · obtain ⟨rfl, rfl⟩ := h
    exact coeff_magPoly_sq_one fabc a b₀ c₀
  · obtain ⟨rfl, rfl⟩ := h
    exact coeff_magPoly_sq_two fabc a b₀ c₀

/-- **The component whose pair matches the row has the quartic coefficient** (swapped order). -/
theorem coeff_magPoly_sq_of_magPair_right (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) (i : Fin 3)
    (a : Fin 8) {p q : Fin 3} (h : magPair i = (q, p)) (b₀ c₀ : Fin 8) :
    coeff (twoTwoAt p q b₀ c₀) ((magPoly fabc i a) ^ 2)
      = (((fabc a b₀ c₀ : ℝ) : ℂ) - ((fabc a c₀ b₀ : ℝ) : ℂ)) ^ 2 := by
  rw [twoTwoAt_swap p q b₀ c₀,
    coeff_magPoly_sq_of_magPair_left fabc i a (p := q) (q := p) h c₀ b₀]
  ring

/-! ## The matching component at an arbitrary quartic row -/

/-- The spatial component whose pair is the row's pair `{p, q}` (for `p ≠ q`). -/
def matchSpace (p q : Fin 3) : Fin 3 :=
  if p = 0 then (if q = 1 then 2 else if q = 2 then 1 else 0)
  else if p = 1 then (if q = 0 then 2 else if q = 2 then 0 else 0)
  else (if q = 0 then 1 else if q = 1 then 0 else 0)

theorem magPair_matchSpace {p q : Fin 3} (hpq : p ≠ q) :
    magPair (matchSpace p q) = (p, q) ∨ magPair (matchSpace p q) = (q, p) := by
  fin_cases p <;> fin_cases q <;> simp_all [matchSpace, magPair]

theorem exists_slot_free {p q : Fin 3} (hpq : p ≠ q) {i : Fin 3} (h : i ≠ matchSpace p q) :
    ∃ l : Fin 3, (l = p ∨ l = q) ∧ l ≠ (magPair i).1 ∧ l ≠ (magPair i).2 := by
  fin_cases p <;> fin_cases q <;> fin_cases i <;> simp_all [matchSpace, magPair]

/-- **The magnetic half at a quartic row, exactly.**  Of the `24` magnetic components only the one
whose quartic pair is the row's pair contributes; every other coefficient at that monomial is zero
(`coeff_magPoly_sq_eq_zero_of_slot_free`). -/
theorem ymHermCol_magHalf_entry_quartic (e : ℕ ≃ (Fin 99 →₀ ℕ))
    (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) {p q : Fin 3} (hpq : p ≠ q) (b₀ c₀ : Fin 8) (k : ℕ) :
    (∑ i : Fin 3, ∑ a : Fin 8, inner ℂ
        (hermiteMvLp (e (e.symm (e k + twoTwoAt p q b₀ c₀))))
        (((hermiteMvNorm (e k) : ℝ) : ℂ)⁻¹ •
          pgLp (mulOp ((magPoly fabc i a) ^ 2) (hermiteMv (e k)))))
      = ∑ a : Fin 8,
          (((fabc a b₀ c₀ : ℝ) : ℂ) - ((fabc a c₀ b₀ : ℝ) : ℂ)) ^ 2 *
            ((Real.sqrt ((((e k) (idxA p b₀) : ℝ) + 1) * (((e k) (idxA p b₀) : ℝ) + 2))
              * Real.sqrt ((((e k) (idxA q c₀) : ℝ) + 1)
                * (((e k) (idxA q c₀) : ℝ) + 2)) : ℝ) : ℂ) := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single (matchSpace p q)]
  · rcases magPair_matchSpace hpq with hm | hm
    · rw [Equiv.apply_symm_apply,
        magPoly_sq_entry_eq_coeff_mul_weight fabc (matchSpace p q) a hpq b₀ c₀ (e k),
        coeff_magPoly_sq_of_magPair_left fabc (matchSpace p q) a hm b₀ c₀]
    · rw [Equiv.apply_symm_apply,
        magPoly_sq_entry_eq_coeff_mul_weight fabc (matchSpace p q) a hpq b₀ c₀ (e k),
        coeff_magPoly_sq_of_magPair_right fabc (matchSpace p q) a hm b₀ c₀]
  · intro i _ hne
    obtain ⟨l, hl, h₁, h₂⟩ := exists_slot_free hpq hne
    rw [Equiv.apply_symm_apply]
    exact magPoly_sq_entry_eq_zero_of_slot_free fabc i a hpq hl h₁ h₂ b₀ c₀ (e k)
  · intro hmem
    exact absurd (Finset.mem_univ _) hmem

/-- **The magnetic half has zero coefficient in the off-pair components.**  Summing the quartic
coefficient of every component whose pair is not the row's pair — i.e. everything except
`matchSpace p q` — gives zero. -/
theorem magPoly_sq_offPair_coeff_eq_zero (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) {p q : Fin 3}
    (hpq : p ≠ q) (b₀ c₀ : Fin 8) :
    (∑ i ∈ (Finset.univ.erase (matchSpace p q)), ∑ a : Fin 8,
        coeff (twoTwoAt p q b₀ c₀) ((magPoly fabc i a) ^ 2)) = 0 := by
  refine Finset.sum_eq_zero fun i hi => ?_
  obtain ⟨l, hl, h₁, h₂⟩ := exists_slot_free hpq (Finset.ne_of_mem_erase hi)
  exact Finset.sum_eq_zero fun a _ =>
    coeff_magPoly_sq_eq_zero_of_slot_free fabc i a hpq hl h₁ h₂ b₀ c₀

/-- **The off-pair part of the magnetic half vanishes at the quartic row.**  The same statement one
level up, in matrix elements: the magnetic half restricted to the components whose pair is not the
row's pair is the zero sum. -/
theorem ymHermCol_magHalf_offPair_eq_zero (e : ℕ ≃ (Fin 99 →₀ ℕ))
    (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) {p q : Fin 3} (hpq : p ≠ q) (b₀ c₀ : Fin 8) (k : ℕ) :
    (∑ i ∈ (Finset.univ.erase (matchSpace p q)), ∑ a : Fin 8, inner ℂ
        (hermiteMvLp (e (e.symm (e k + twoTwoAt p q b₀ c₀))))
        (((hermiteMvNorm (e k) : ℝ) : ℂ)⁻¹ •
          pgLp (mulOp ((magPoly fabc i a) ^ 2) (hermiteMv (e k))))) = 0 := by
  refine Finset.sum_eq_zero fun i hi => ?_
  obtain ⟨l, hl, h₁, h₂⟩ := exists_slot_free hpq (Finset.ne_of_mem_erase hi)
  refine Finset.sum_eq_zero fun a _ => ?_
  rw [Equiv.apply_symm_apply]
  exact magPoly_sq_entry_eq_zero_of_slot_free fabc i a hpq hl h₁ h₂ b₀ c₀ (e k)

/-- **The column entry of `ymHermCol` at a quartic row, exactly.**  The momentum half vanishes
(`ymHermCol_entry_eq_half_magnetic`) and the magnetic half is the matching component's quartic
term (`ymHermCol_magHalf_entry_quartic`), so the entry is one half of
`Σ_a (f_{ab₀c₀} − f_{ac₀b₀})²` times the Hermite weight of the row. -/
theorem ymHermCol_entry_quartic (e : ℕ ≃ (Fin 99 →₀ ℕ)) (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ)
    {p q : Fin 3} (hpq : p ≠ q) (b₀ c₀ : Fin 8) (k : ℕ) :
    ymHermCol e fabc k (e.symm (e k + twoTwoAt p q b₀ c₀))
      = ((1 / 2 : ℝ) : ℂ) *
          (∑ a : Fin 8,
            (((fabc a b₀ c₀ : ℝ) : ℂ) - ((fabc a c₀ b₀ : ℝ) : ℂ)) ^ 2 *
              ((Real.sqrt ((((e k) (idxA p b₀) : ℝ) + 1) * (((e k) (idxA p b₀) : ℝ) + 2))
                * Real.sqrt ((((e k) (idxA q c₀) : ℝ) + 1)
                  * (((e k) (idxA q c₀) : ℝ) + 2)) : ℝ) : ℂ)) := by
  rw [ymHermCol_entry_eq_half_magnetic e fabc k hpq b₀ c₀,
    ymHermCol_magHalf_entry_quartic e fabc hpq b₀ c₀ k]

end

end BookProof.YangMillsQuarticEntry
