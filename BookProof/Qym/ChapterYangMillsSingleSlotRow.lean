/-
Copyright (c) 2026.  All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import BookProof.Qym.ChapterYangMillsQuarticEntry
import BookProof.Qym.ChapterYangMillsWeightedGates

/-!
# The magnetic half at a row that raises a single coordinate

`ChapterYangMillsQuarticEntry` evaluates a column entry of `ymHermCol` at the *quartic* row
`2e_{A(p,b₀)} + 2e_{A(q,c₀)}`, which raises two distinct **field** slots.  This module evaluates
the magnetic half at a row of the opposite shape: a *single* coordinate raised by two, namely the
**derivative** slot `2e_{idxD j k a}`.

## Why a closed form exists

The linear part of `B_{ia}` uses only derivative slots `idxD j k a` (the range `[27, 99)`), the
quadratic part only field slots `idxA j b` (the range `[3, 27)`), and the two ranges are disjoint
(`idxA_ne_idxD`).  Three consequences, all proved here:

* a monomial of `B_{ia}` is either a single derivative slot `e_{idxD j k a}` or a field-slot pair,
  and no monomial carries exponent two on a derivative slot
  (`mem_support_magPoly_elim`, `exp_le_one_of_mem_support_magPoly`);
* hence a monomial of `(B_{ia})²` carries exponent at most two on a derivative slot, and it is
  exactly `2e_d` when the exponent is two (`exp_le_two_of_mem_support_sq`,
  `eq_single_two_of_mem_support_sq`);
* the coefficient of `(B_{ia'})²` at `2e_{idxD j k a}` therefore has only one source: the product
  of the two linear monomials, giving `coeff_magPoly_sq_single_two_col`, the square of the
  Levy-Civita entry, and zero for a different colour `a' ≠ a`.

So the matrix element at that row is again a **single monomial times an explicit weight**
(`magPoly_sq_entry_single`, `magPoly_sq_entry_single_col`), with no complement: this is the
single-coordinate analogue of `magPoly_sq_entry_eq_coeff_mul_weight`.

## The closed form

`sum_magPoly_sq_entry_single` sums the three spatial components of one colour: at the row
`β + 2e_{idxD j k a}` the total is `1` when `j ≠ k` and `0` when `j = k`, times
`√((β_d+1)(β_d+2))` with `d = idxD j k a` — because `Σ_i (ε_{ijk})²` is `1` for distinct `j, k`
and `0` otherwise.  Components of any other colour contribute nothing
(`magPoly_sq_entry_single_ne_col`): their derivative slots carry that colour, so the linear slot
never matches the row.

## The whole column entry

`Fin 24` is `3 × 8`, and every colour other than the row's vanishes, so the per-colour sum *is* the
whole magnetic half (`ymHermCol_magHalf_single_slot`).  The momentum half vanishes at this row
(`ymHermCol_momentum_half_eq_zero_single`): `momOp ∘ momOp` changes one coordinate by `±2` or `0`,
and the momentum directions are the *field* slots `idxA`, which the row does not raise
(`momPoly_sq_entry_eq_zero_of_single_two`).  Hence the column entry itself is in closed form
(`ymHermCol_entry_single_slot`), half the magnetic number above.

## The symmetric case: the quadratic part cancels

The quadratic part of `B_ia` is `Σ_j Σ_k ε_{ijk} magQuad_{jk}`, and symmetric structure constants
make `magQuad` symmetric in `(j, k)` (`magQuad_swap`).  A symmetric matrix contracted with `ε` is
zero, so for symmetric `fabc` every magnetic component is a **pure curl**
(`magPoly_eq_curl_of_symm`) — exactly the abelian field (`magPoly_eq_magPoly_zero_of_symm`).  Every
`fabc`-dependent coefficient of the magnetic half therefore vanishes in that case, at every degree.

## Boundary

* **Scope.**  The rows are `β + 2e_d` with `d` a *derivative* slot.  Nothing here bounds the
  weighted commutator at such a row, and nothing here says the symmetric-`fabc` gate holds: the
  reduction above says that gate *is* the abelian one, which is not stated in this module.
* **Why it matters.**  The quartic-row mechanism of `ChapterYangMillsQuarticGateRefutation` needs a
  row weight growing with the exponent.  A single-coordinate row gives the same kind of growth
  (`√((β_d+1)(β_d+2))`), so the magnetic half is nontrivial at these rows; the coefficient `1`
  rather than `(f_{ab₀c₀} - f_{ac₀b₀})²` is what makes them unsuitable as a probe: it needs no
  nonsymmetry, but it also cannot be pushed against the commutator weight in the same way, because
  raising one coordinate by two is exactly what the total degree of the row can absorb.
-/

noncomputable section
open MvPolynomial
open scoped BigOperators

namespace BookProof.YangMillsSingleSlotRow

open BookProof.HermiteBand BookProof.HermiteBandHigher BookProof.HermiteCore
open BookProof.HermiteMvEntries BookProof.HermiteMvMatrixElement BookProof.HermiteProductBasis
open BookProof.HermiteProductCore BookProof.HermiteQuartic
open BookProof.YangMillsHermite BookProof.YangMillsQuartic BookProof.YangMillsQuarticEntry
open BookProof.YangMillsAbelianEsa BookProof.YangMillsBandBounds
open BookProof.YangMillsWeightedGates BookProof.FockWeightedSchur

open BookProof.HermiteProductBasis BookProof.HermiteMvEntries BookProof.HermiteMvMatrixElement
open BookProof.HermiteBand BookProof.HermiteBandHigher BookProof.HermiteQuartic
open BookProof.HermiteProductCore BookProof.HermiteCore

/-- `2e_d = e_p + e_q` forces `p = q = d`. -/
theorem eq_of_single_two {d p q : Fin 99}
    (h : Finsupp.single d (2 : ℕ) = Finsupp.single p (1 : ℕ) + Finsupp.single q (1 : ℕ)) :
    p = d ∧ q = d := by
  have hle : ∀ r : Fin 99,
      (if d = r then 2 else 0) = (if p = r then 1 else 0) + (if q = r then 1 else 0) := by
    intro r
    have := congrArg (fun m : Fin 99 →₀ ℕ => m r) h
    simpa [Finsupp.single_apply, Finsupp.coe_add, Pi.add_apply] using this
  constructor
  · by_contra hpd
    have hp := hle p
    rw [if_neg (fun he : d = p => hpd he.symm)] at hp
    split_ifs at hp <;> omega
  · by_contra hqd
    have hq := hle q
    rw [if_neg (fun he : d = q => hqd he.symm)] at hq
    split_ifs at hq <;> omega

/-- The coefficient of the monomial `X p * X q`. -/
theorem coeff_X_mul_X {d : ℕ} (p q : Fin d) (m : Fin d →₀ ℕ) :
    coeff m (X p * X q : MvPolynomial (Fin d) ℂ)
      = if Finsupp.single p 1 + Finsupp.single q 1 = m then 1 else 0 := by
  rw [show (X p : MvPolynomial (Fin d) ℂ) = monomial (Finsupp.single p 1) 1 from by
      rw [← pow_one (X p), X_pow_eq_monomial],
    show (X q : MvPolynomial (Fin d) ℂ) = monomial (Finsupp.single q 1) 1 from by
      rw [← pow_one (X q), X_pow_eq_monomial],
    MvPolynomial.monomial_mul, coeff_monomial]
  simp

theorem idxD_inj {j k j' k' : Fin 3} {a a' : Fin 8} (h : idxD j k a = idxD j' k' a') :
    j = j' ∧ k = k' ∧ a = a' := by
  have hv := congrArg Fin.val h
  simp only [idxD] at hv
  have h1 := j.isLt
  have h2 := k.isLt
  have h3 := a.isLt
  have h4 := j'.isLt
  have h5 := k'.isLt
  have h6 := a'.isLt
  exact ⟨Fin.ext (by omega), Fin.ext (by omega), Fin.ext (by omega)⟩

theorem idxD_ne_of_ne {j k j' k' : Fin 3} {a : Fin 8} (h : (j', k') ≠ (j, k)) :
    idxD j' k' a ≠ idxD j k a := by
  intro he
  have hinj := idxD_inj he
  exact h (Prod.ext hinj.1 hinj.2.1)

/-- A monomial pair on field slots has no exponent on a derivative slot, so the quadratic part
has no coefficient at any monomial carrying one. -/
theorem coeff_magQuad_single_idxD (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) (j k : Fin 3) (a : Fin 8)
    (j' k' : Fin 3) (a' : Fin 8) {n : ℕ} (_hn : n ≠ 0) :
    coeff (Finsupp.single (idxD j k a) n) (magQuad fabc j' k' a') = 0 := by
  rw [magQuad]
  rw [coeff_sum]
  refine Finset.sum_eq_zero fun b _ => ?_
  rw [coeff_sum]
  refine Finset.sum_eq_zero fun c _ => ?_
  rw [coeff_smul, coeff_X_mul_X]
  have hne : (Finsupp.single (idxA j' b) 1 + Finsupp.single (idxA k' c) 1 : Fin 99 →₀ ℕ)
      ≠ Finsupp.single (idxD j k a) n := by
    intro h
    have hb := congrArg (fun m : Fin 99 →₀ ℕ => m (idxA j' b)) h
    simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne (idxA_ne_idxD j' b j k a)] at hb
    omega
  rw [if_neg hne, smul_zero]

/-- The quadratic part has no constant term. -/
theorem coeff_zero_magQuad (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) (j k : Fin 3) (a : Fin 8) :
    coeff 0 (magQuad fabc j k a) = 0 := by
  rw [magQuad]
  rw [coeff_sum]
  refine Finset.sum_eq_zero fun b _ => ?_
  rw [coeff_sum]
  refine Finset.sum_eq_zero fun c _ => ?_
  rw [coeff_smul, coeff_X_mul_X]
  have hne : (Finsupp.single (idxA j b) 1 + Finsupp.single (idxA k c) 1 : Fin 99 →₀ ℕ) ≠ 0 := by
    intro h
    have hb := congrArg (fun m : Fin 99 →₀ ℕ => m (idxA j b)) h
    simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same, Finsupp.coe_zero,
      Pi.zero_apply] at hb
    omega
  rw [if_neg hne, smul_zero]

theorem single_one_ne_single_one {p q : Fin 99} (h : p ≠ q) :
    (Finsupp.single p (1 : ℕ) : Fin 99 →₀ ℕ) ≠ Finsupp.single q (1 : ℕ) := by
  intro he
  have hp := congrArg (fun m : Fin 99 →₀ ℕ => m p) he
  simp only [Finsupp.single_eq_same, Finsupp.single_eq_of_ne h] at hp
  omega

theorem single_one_inj {p q : Fin 99}
    (h : (Finsupp.single p (1 : ℕ) : Fin 99 →₀ ℕ) = Finsupp.single q (1 : ℕ)) : p = q := by
  by_contra hne
  exact single_one_ne_single_one hne h

/-- The coefficient of the linear part at a single derivative slot. -/
theorem coeff_X_idxD (j k j' k' : Fin 3) (a : Fin 8) :
    coeff (Finsupp.single (idxD j k a) 1) (X (idxD j' k' a) : MvPolynomial (Fin 99) ℂ)
      = if (j', k') = (j, k) then 1 else 0 := by
  rw [show (X (idxD j' k' a) : MvPolynomial (Fin 99) ℂ)
      = monomial (Finsupp.single (idxD j' k' a) 1) 1 from by
    rw [← pow_one (X (idxD j' k' a)), X_pow_eq_monomial], coeff_monomial]
  by_cases h : (j', k') = (j, k)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    rw [if_pos rfl, if_pos rfl]
  · rw [if_neg h, if_neg]
    exact single_one_ne_single_one (idxD_ne_of_ne h)

/-- The linear part at a single derivative slot: one term unless the slot is its own. -/
theorem coeff_X_idxD_gen (j k j' k' : Fin 3) (a : Fin 8) {n : ℕ} (hn : n ≠ 1) :
    coeff (Finsupp.single (idxD j k a) n) (X (idxD j' k' a) : MvPolynomial (Fin 99) ℂ) = 0 := by
  rw [show (X (idxD j' k' a) : MvPolynomial (Fin 99) ℂ)
      = monomial (Finsupp.single (idxD j' k' a) 1) 1 from by
    rw [← pow_one (X (idxD j' k' a)), X_pow_eq_monomial], coeff_monomial]
  rw [if_neg]
  intro he
  have h1 := congrArg (fun m : Fin 99 →₀ ℕ => m (idxD j' k' a)) he
  simp only [Finsupp.single_eq_same, Finsupp.single_apply] at h1
  by_cases hq : idxD j k a = idxD j' k' a
  · rw [if_pos hq] at h1
    exact hn h1.symm
  · rw [if_neg hq] at h1
    omega

/-- **The coefficient of `B_{ia}` at a single derivative slot** is the Levy-Civita entry. -/
theorem coeff_magPoly_single_idxD (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) (i : Fin 3) (a : Fin 8)
    (j k : Fin 3) :
    coeff (Finsupp.single (idxD j k a) 1) (magPoly fabc i a) = ((levi i j k : ℝ) : ℂ) := by
  rw [magPoly_eq_sum, coeff_sum, Finset.sum_eq_single j]
  · rw [coeff_sum, Finset.sum_eq_single k]
    · rw [coeff_smul, coeff_add, coeff_X_idxD j k j k a, if_pos rfl,
        coeff_magQuad_single_idxD fabc j k a j k a (by norm_num), add_zero, smul_eq_mul, mul_one]
    · intro k' _ hne
      rw [coeff_smul, coeff_add, coeff_X_idxD j k j k' a,
        if_neg (fun h => hne (Prod.mk.inj h).2),
        coeff_magQuad_single_idxD fabc j k a j k' a (by norm_num), add_zero, smul_zero]
    · intro hmem
      exact absurd (Finset.mem_univ k) hmem
  · intro j' _ hne
    rw [coeff_sum]
    refine Finset.sum_eq_zero fun k' _ => ?_
    rw [coeff_smul, coeff_add, coeff_X_idxD j k j' k' a,
      if_neg (fun h => hne (Prod.mk.inj h).1),
      coeff_magQuad_single_idxD fabc j k a j' k' a (by norm_num), add_zero, smul_zero]
  · intro hmem
    exact absurd (Finset.mem_univ j) hmem

/-- **The coefficient of `B_{ia}` at a double derivative slot** is zero: no monomial of `B_{ia}`
raises a derivative slot twice. -/
theorem coeff_magPoly_two_idxD (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) (i : Fin 3) (a : Fin 8)
    (j k : Fin 3) :
    coeff (Finsupp.single (idxD j k a) 2) (magPoly fabc i a) = 0 := by
  rw [magPoly_eq_sum, coeff_sum]
  refine Finset.sum_eq_zero fun j' _ => ?_
  rw [coeff_sum]
  refine Finset.sum_eq_zero fun k' _ => ?_
  rw [coeff_smul, coeff_add,
    coeff_X_idxD_gen (n := 2) j k j' k' a (by norm_num),
    coeff_magQuad_single_idxD fabc j k a j' k' a (by norm_num), add_zero, smul_zero]

/-- **The coefficient of `B_{ia}` at the zero multi-index** is zero: no constant term. -/
theorem coeff_magPoly_zero (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) (i : Fin 3) (a : Fin 8) :
    coeff 0 (magPoly fabc i a) = 0 := by
  rw [magPoly_eq_sum, coeff_sum]
  refine Finset.sum_eq_zero fun j' _ => ?_
  rw [coeff_sum]
  refine Finset.sum_eq_zero fun k' _ => ?_
  rw [coeff_smul, coeff_add, coeff_zero_magQuad]
  rw [show (X (idxD j' k' a) : MvPolynomial (Fin 99) ℂ)
      = monomial (Finsupp.single (idxD j' k' a) 1) 1 from by
    rw [← pow_one (X (idxD j' k' a)), X_pow_eq_monomial], coeff_monomial]
  rw [if_neg]
  · rw [add_zero, smul_zero]
  · intro he
    have h1 := congrArg (fun m : Fin 99 →₀ ℕ => m (idxD j' k' a)) he
    simp at h1

/-- A multi-index bounded by `2e_d` lives on `d` alone. -/
theorem eq_single_self_of_le_single_two {x : Fin 99 →₀ ℕ} {d : Fin 99}
    (h : x ≤ Finsupp.single d 2) : x = Finsupp.single d (x d) := by
  ext t
  by_cases ht : t = d
  · subst ht
    rw [Finsupp.single_eq_same]
  · rw [Finsupp.single_apply, if_neg (fun hdt : d = t => ht hdt.symm)]
    have ht2 : (Finsupp.single d (2 : ℕ) : Fin 99 →₀ ℕ) t = 0 := by
      rw [Finsupp.single_apply, if_neg (fun hdt : d = t => ht hdt.symm)]
    have := h t
    rw [ht2] at this
    omega

theorem single_one_add_single_one (d : Fin 99) :
    (Finsupp.single d (1 : ℕ) + Finsupp.single d (1 : ℕ) : Fin 99 →₀ ℕ)
      = Finsupp.single d 2 := by
  rw [← Finsupp.single_add]

/-- **The coefficient of `(B_{ia})²` at `2e_d` is the square of the linear coefficient.**
Only three pairs of monomials can add up to `2e_d`, and two of them are impossible because
`B_{ia}` has no constant term and never raises a derivative slot twice. -/
theorem coeff_magPoly_sq_single_two (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) (i : Fin 3) (a : Fin 8)
    (j k : Fin 3) :
    coeff (Finsupp.single (idxD j k a) 2) ((magPoly fabc i a) ^ 2)
      = ((levi i j k : ℝ) : ℂ) * ((levi i j k : ℝ) : ℂ) := by
  have h : (∑ x ∈ Finset.antidiagonal (Finsupp.single (idxD j k a) 2),
        coeff x.1 (magPoly fabc i a) * coeff x.2 (magPoly fabc i a))
      = coeff (Finsupp.single (idxD j k a) 1) (magPoly fabc i a)
        * coeff (Finsupp.single (idxD j k a) 1) (magPoly fabc i a) := by
    refine Finset.sum_eq_single (Finsupp.single (idxD j k a) 1,
      Finsupp.single (idxD j k a) 1) ?_ ?_
    · rintro ⟨x1, x2⟩ hmem hne
      have hsum : x1 + x2 = Finsupp.single (idxD j k a) 2 := Finset.mem_antidiagonal.mp hmem
      have hle1 : x1 ≤ Finsupp.single (idxD j k a) 2 := by
        intro t
        by_cases ht : t = idxD j k a
        · rw [ht, Finsupp.single_eq_same]
          have hx := congrArg (fun m : Fin 99 →₀ ℕ => m (idxD j k a)) hsum
          simp at hx
          omega
        · have h0 : (Finsupp.single (idxD j k a) (2 : ℕ) : Fin 99 →₀ ℕ) t = 0 :=
            Finsupp.single_eq_of_ne ht
          rw [h0]
          have hx := congrArg (fun m : Fin 99 →₀ ℕ => m t) hsum
          simp only [Finsupp.coe_add, Pi.add_apply, h0] at hx
          omega
      have hle2 : x2 ≤ Finsupp.single (idxD j k a) 2 := by
        intro t
        by_cases ht : t = idxD j k a
        · rw [ht, Finsupp.single_eq_same]
          have hx := congrArg (fun m : Fin 99 →₀ ℕ => m (idxD j k a)) hsum
          simp at hx
          omega
        · have h0 : (Finsupp.single (idxD j k a) (2 : ℕ) : Fin 99 →₀ ℕ) t = 0 :=
            Finsupp.single_eq_of_ne ht
          rw [h0]
          have hx := congrArg (fun m : Fin 99 →₀ ℕ => m t) hsum
          simp only [Finsupp.coe_add, Pi.add_apply, h0] at hx
          omega
      have hd : x1 (idxD j k a) + x2 (idxD j k a) = 2 := by
        have ht := congrArg (fun m : Fin 99 →₀ ℕ => m (idxD j k a)) hsum
        simpa using ht
      have hx1 := eq_single_self_of_le_single_two hle1
      have hx2 := eq_single_self_of_le_single_two hle2
      by_cases htwo : x1 (idxD j k a) = 2
      · rw [hx1, htwo, coeff_magPoly_two_idxD, zero_mul]
      · rcases Nat.eq_zero_or_pos (x1 (idxD j k a)) with h0 | hpos
        · rw [hx1, h0,
            show (Finsupp.single (idxD j k a) (0 : ℕ) : Fin 99 →₀ ℕ) = 0 by simp,
            coeff_magPoly_zero, zero_mul]
        · have h1 : x1 (idxD j k a) = 1 := by omega
          have h2 : x2 (idxD j k a) = 1 := by
            rw [h1] at hd
            omega
          exact absurd (by rw [hx1, h1, hx2, h2]) hne
    · intro hnot
      have hmem : (Finsupp.single (idxD j k a) 1, Finsupp.single (idxD j k a) 1)
          ∈ Finset.antidiagonal (Finsupp.single (idxD j k a) 2) := by
        rw [Finset.mem_antidiagonal]
        exact single_one_add_single_one (idxD j k a)
      exact (hnot hmem).elim
  rw [pow_two, coeff_mul, h, coeff_magPoly_single_idxD]


/-- The linear part at its own slot. -/
theorem coeff_X_single_idxD (j' k' : Fin 3) (a : Fin 8) {m : Fin 99 →₀ ℕ} :
    coeff m (X (idxD j' k' a) : MvPolynomial (Fin 99) ℂ)
      = if m = Finsupp.single (idxD j' k' a) 1 then 1 else 0 := by
  rw [show (X (idxD j' k' a) : MvPolynomial (Fin 99) ℂ)
      = monomial (Finsupp.single (idxD j' k' a) 1) 1 from by
    rw [← pow_one (X (idxD j' k' a)), X_pow_eq_monomial], coeff_monomial]
  by_cases h : m = Finsupp.single (idxD j' k' a) 1
  · rw [if_pos h, if_pos h.symm]
  · rw [if_neg h, if_neg (Ne.symm h)]

theorem coeff_magQuad_eq_zero_of_not_pair (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) (j k : Fin 3)
    (a : Fin 8) {m : Fin 99 →₀ ℕ}
    (h2 : ∀ b c : Fin 8, m ≠ Finsupp.single (idxA j b) 1 + Finsupp.single (idxA k c) 1) :
    coeff m (magQuad fabc j k a) = 0 := by
  rw [magQuad]
  rw [coeff_sum]
  refine Finset.sum_eq_zero fun b _ => ?_
  rw [coeff_sum]
  refine Finset.sum_eq_zero fun c _ => ?_
  rw [coeff_smul, coeff_X_mul_X]
  rw [if_neg (Ne.symm (h2 b c)), smul_zero]

theorem coeff_magPoly_eq_zero_of_not_linear_not_pair (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ)
    (i : Fin 3) (a : Fin 8) {m : Fin 99 →₀ ℕ}
    (h1 : ∀ j k : Fin 3, m ≠ Finsupp.single (idxD j k a) 1)
    (h2 : ∀ (j k : Fin 3) (b c : Fin 8),
      m ≠ Finsupp.single (idxA j b) 1 + Finsupp.single (idxA k c) 1) :
    coeff m (magPoly fabc i a) = 0 := by
  rw [magPoly_eq_sum, coeff_sum]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [coeff_sum]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [coeff_smul, coeff_add, coeff_X_single_idxD, coeff_magQuad_eq_zero_of_not_pair fabc j k a]
  · rw [if_neg (h1 j k), add_zero, smul_zero]
  · exact fun b c => h2 j k b c

/-- **Every monomial of `B_{ia}` is a single derivative slot or a field-slot pair.** -/
theorem mem_support_magPoly_elim (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) (i : Fin 3) (a : Fin 8)
    {m : Fin 99 →₀ ℕ} (hm : m ∈ (magPoly fabc i a).support) :
    (∃ j k : Fin 3, m = Finsupp.single (idxD j k a) 1)
      ∨ (∃ (j k : Fin 3) (b c : Fin 8),
        m = Finsupp.single (idxA j b) 1 + Finsupp.single (idxA k c) 1) := by
  by_contra h
  push_neg at h
  exact ((MvPolynomial.mem_support_iff).mp hm)
    (coeff_magPoly_eq_zero_of_not_linear_not_pair fabc i a h.1 h.2)


theorem single_idxD_apply_le_one (j k j' k' : Fin 3) (a : Fin 8) :
    (Finsupp.single (idxD j' k' a) 1 : Fin 99 →₀ ℕ) (idxD j k a) ≤ 1 := by
  by_cases h : idxD j' k' a = idxD j k a
  · rw [h, Finsupp.single_eq_same]
  · rw [Finsupp.single_eq_of_ne (Ne.symm h)]
    omega

theorem pair_idxD_zero (j k j' k' : Fin 3) (a : Fin 8) (b c : Fin 8) :
    (Finsupp.single (idxA j' b) 1 + Finsupp.single (idxA k' c) 1 : Fin 99 →₀ ℕ)
        (idxD j k a) = 0 := by
  rw [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_of_ne (Ne.symm (idxA_ne_idxD j' b j k a)),
    Finsupp.single_eq_of_ne (Ne.symm (idxA_ne_idxD k' c j k a)), add_zero]

theorem coeff_magQuad_eq_zero_of_idxD_pos (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) (j k : Fin 3)
    (a : Fin 8) (j' k' : Fin 3) (a' : Fin 8) {m : Fin 99 →₀ ℕ}
    (hm : m (idxD j k a) ≠ 0) : coeff m (magQuad fabc j' k' a') = 0 := by
  rw [magQuad, coeff_sum]
  refine Finset.sum_eq_zero fun b _ => ?_
  rw [coeff_sum]
  refine Finset.sum_eq_zero fun c _ => ?_
  rw [coeff_smul, coeff_X_mul_X]
  rw [if_neg, smul_zero]
  intro he
  exact hm (by rw [← he]; exact pair_idxD_zero j k j' k' a b c)

theorem coeff_magPoly_eq_zero_of_idxD_two_le (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) (i : Fin 3)
    (a : Fin 8) (j k : Fin 3) {m : Fin 99 →₀ ℕ} (hm : 2 ≤ m (idxD j k a)) :
    coeff m (magPoly fabc i a) = 0 := by
  rw [magPoly_eq_sum, coeff_sum]
  refine Finset.sum_eq_zero fun j' _ => ?_
  rw [coeff_sum]
  refine Finset.sum_eq_zero fun k' _ => ?_
  rw [coeff_smul, coeff_add, coeff_X_single_idxD,
    coeff_magQuad_eq_zero_of_idxD_pos fabc j k a j' k' a (by omega)]
  · rw [if_neg, add_zero, smul_zero]
    intro he
    rw [he] at hm
    have := single_idxD_apply_le_one j k j' k' a
    omega

/-- A monomial of `B_{ia}` never raises a derivative slot twice. -/
theorem exp_le_one_of_mem_support_magPoly (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) (i : Fin 3)
    (a : Fin 8) {m : Fin 99 →₀ ℕ} (hm : m ∈ (magPoly fabc i a).support) (j k : Fin 3) :
    m (idxD j k a) ≤ 1 := by
  by_contra h
  exact ((MvPolynomial.mem_support_iff).mp hm)
    (coeff_magPoly_eq_zero_of_idxD_two_le fabc i a j k (by omega))

/-- **A monomial of `B_{ia}` that does raise a derivative slot is the linear monomial.** -/
theorem eq_single_idxD_of_mem_support (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) (i : Fin 3) (a : Fin 8)
    {m : Fin 99 →₀ ℕ} (hm : m ∈ (magPoly fabc i a).support) {j k : Fin 3}
    (hdk : m (idxD j k a) = 1) : m = Finsupp.single (idxD j k a) 1 := by
  rcases mem_support_magPoly_elim fabc i a hm with ⟨j', k', he⟩ | ⟨j', k', b, c, he⟩
  · rw [he] at hdk ⊢
    have hd : idxD j' k' a = idxD j k a := by
      by_contra hne
      rw [Finsupp.single_eq_of_ne (Ne.symm hne)] at hdk
      omega
    rw [hd]
  · rw [he] at hdk
    rw [pair_idxD_zero j k j' k' a b c] at hdk
    omega

/-- The two halves of a monomial of the square. -/
theorem exists_add_of_mem_support_sq {p : MvPolynomial (Fin 99) ℂ} {m : Fin 99 →₀ ℕ}
    (hm : m ∈ (p ^ 2).support) :
    ∃ x1 x2 : Fin 99 →₀ ℕ, x1 + x2 = m ∧ x1 ∈ p.support ∧ x2 ∈ p.support := by
  rw [pow_two] at hm
  have hc : coeff m (p * p) ≠ 0 := (MvPolynomial.mem_support_iff).mp hm
  rw [coeff_mul] at hc
  obtain ⟨x, hx, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hc
  exact ⟨x.1, x.2, Finset.mem_antidiagonal.mp hx,
    (MvPolynomial.mem_support_iff).mpr (fun h1 => hne (by rw [h1, zero_mul])),
    (MvPolynomial.mem_support_iff).mpr (fun h2 => hne (by rw [h2, mul_zero]))⟩

/-- A monomial of the square raises a derivative slot at most twice. -/
theorem exp_le_two_of_mem_support_sq (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) (i : Fin 3)
    (a : Fin 8) {m : Fin 99 →₀ ℕ} (hm : m ∈ ((magPoly fabc i a) ^ 2).support)
    (j k : Fin 3) : m (idxD j k a) ≤ 2 := by
  obtain ⟨x1, x2, hsum, h1, h2⟩ := exists_add_of_mem_support_sq hm
  have e1 := exp_le_one_of_mem_support_magPoly fabc i a h1 j k
  have e2 := exp_le_one_of_mem_support_magPoly fabc i a h2 j k
  have hs : x1 (idxD j k a) + x2 (idxD j k a) = m (idxD j k a) := by
    have := congrArg (fun z : Fin 99 →₀ ℕ => z (idxD j k a)) hsum
    simpa using this
  omega

/-- **A monomial of the square that raises a derivative slot twice is the row itself.** -/
theorem eq_single_two_of_mem_support_sq (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) (i : Fin 3)
    (a : Fin 8) {m : Fin 99 →₀ ℕ} (hm : m ∈ ((magPoly fabc i a) ^ 2).support)
    (j k : Fin 3) (h2 : m (idxD j k a) = 2) : m = Finsupp.single (idxD j k a) 2 := by
  obtain ⟨x1, x2, hsum, h1, h2mem⟩ := exists_add_of_mem_support_sq hm
  have e1 := exp_le_one_of_mem_support_magPoly fabc i a h1 j k
  have e2 := exp_le_one_of_mem_support_magPoly fabc i a h2mem j k
  have hs : x1 (idxD j k a) + x2 (idxD j k a) = 2 := by
    have := congrArg (fun z : Fin 99 →₀ ℕ => z (idxD j k a)) hsum
    simp only [Finsupp.coe_add, Pi.add_apply] at this
    omega
  have hx1 : x1 = Finsupp.single (idxD j k a) 1 :=
    eq_single_idxD_of_mem_support fabc i a h1 (by omega)
  have hx2 : x2 = Finsupp.single (idxD j k a) 1 :=
    eq_single_idxD_of_mem_support fabc i a h2mem (by omega)
  rw [← hsum, hx1, hx2, single_one_add_single_one]


/-- `⟨ψ_{β+2e_i}, x_i² ψ_β⟩`: the coordinates other than `i` contribute `1`. -/
theorem entry_two_pow (i : Fin 99) (b : Fin 99 →₀ ℕ) :
    inner ℂ (hermiteMvLp (b + 2 • Finsupp.single i 1))
        (((hermiteMvNorm b : ℝ) : ℂ)⁻¹ • pgLp (X i ^ 2 * hermiteMv b))
      = ((Real.sqrt (((b i : ℝ) + 1) * ((b i : ℝ) + 2)) : ℝ) : ℂ) := by
  have h2 : (2 • Finsupp.single i 1 : Fin 99 →₀ ℕ) = Finsupp.single i 2 :=
    Finsupp.smul_single_one i 2
  have hoff : ∀ j, j ≠ i →
      gint (hermiteR ((b + (Finsupp.single i 2 : Fin 99 →₀ ℕ)) j)
          * (Polynomial.X ^ ((Finsupp.single i 2 : Fin 99 →₀ ℕ) j) * hermiteR (b j)))
        / (hermiteNorm ((b + (Finsupp.single i 2 : Fin 99 →₀ ℕ)) j) * hermiteNorm (b j)) = 1 := by
    intro j hj
    refine one_of_zero_pow ?_ ?_
    · simp [Finsupp.single_eq_of_ne, hj]
    · rw [Finsupp.add_apply, show ((Finsupp.single i 2 : Fin 99 →₀ ℕ) j) = 0 by
        simp [Finsupp.single_eq_of_ne, hj], add_zero]
  rw [h2, ← prod_X_pow_single i 2, entry_hermiteMvLp_prod]
  rw [← Finset.mul_prod_erase Finset.univ (fun j =>
      gint (hermiteR ((b + (Finsupp.single i 2 : Fin 99 →₀ ℕ)) j)
        * (Polynomial.X ^ ((Finsupp.single i 2 : Fin 99 →₀ ℕ) j) * hermiteR (b j)))
      / (hermiteNorm ((b + (Finsupp.single i 2 : Fin 99 →₀ ℕ)) j) * hermiteNorm (b j)))
      (a := i) (Finset.mem_univ i)]
  rw [Finset.prod_eq_one (fun j hj => hoff j (Finset.ne_of_mem_erase hj)), mul_one]
  have hai : ((b + Finsupp.single i 2 : Fin 99 →₀ ℕ) i) = b i + 2 := by simp
  rw [hai, show ((Finsupp.single i 2 : Fin 99 →₀ ℕ) i) = 2 by simp]
  rw [quadratic_hermite_entry (b i)]

/-- **The Hermite weight of a single raised coordinate.** -/
theorem weight_single_two (β : Fin 99 →₀ ℕ) (i : Fin 99) :
    (∏ t, gint (hermiteR ((β + (Finsupp.single i 2 : Fin 99 →₀ ℕ)) t)
          * (Polynomial.X ^ ((Finsupp.single i 2 : Fin 99 →₀ ℕ) t) * hermiteR (β t)))
        / (hermiteNorm ((β + (Finsupp.single i 2 : Fin 99 →₀ ℕ)) t) * hermiteNorm (β t)) : ℝ)
      = Real.sqrt ((β i : ℝ) + 1) * Real.sqrt ((β i : ℝ) + 2) := by
  have h1 := entry_hermiteMvLp_prod (d := 99) (Finsupp.single i 2) (β + Finsupp.single i 2) β
  rw [prod_X_pow_single] at h1
  have h2 := entry_two_pow i β
  rw [Finsupp.smul_single_one i 2] at h2
  rw [h1] at h2
  rw [← Real.sqrt_mul (show (0 : ℝ) ≤ (β i : ℝ) + 1 by positivity)]
  exact Complex.ofReal_injective h2


/-- The linear part, with the colour of the polynomial made explicit. -/
theorem coeff_X_idxD_col (j k j' k' : Fin 3) (a a' : Fin 8) :
    coeff (Finsupp.single (idxD j k a) 1) (X (idxD j' k' a') : MvPolynomial (Fin 99) ℂ)
      = if (j', k', a') = (j, k, a) then 1 else 0 := by
  rw [show (X (idxD j' k' a') : MvPolynomial (Fin 99) ℂ)
      = monomial (Finsupp.single (idxD j' k' a') 1) 1 from by
    rw [← pow_one (X (idxD j' k' a')), X_pow_eq_monomial], coeff_monomial]
  by_cases h : (j', k', a') = (j, k, a)
  · obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj h
    rw [if_pos rfl, if_pos rfl]
  · rw [if_neg h, if_neg]
    intro he
    have hinj := idxD_inj (single_one_inj he)
    exact h (by rw [hinj.1, hinj.2.1, hinj.2.2])

/-- **The coefficient of `B_{ia'}` at a single derivative slot of colour `a`.** -/
theorem coeff_magPoly_single_idxD_col (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) (i : Fin 3)
    (a a' : Fin 8) (j k : Fin 3) :
    coeff (Finsupp.single (idxD j k a) 1) (magPoly fabc i a')
      = if a' = a then ((levi i j k : ℝ) : ℂ) else 0 := by
  rw [magPoly_eq_sum, coeff_sum]
  rw [Finset.sum_eq_single j]
  · rw [coeff_sum]
    rw [Finset.sum_eq_single k]
    · rw [coeff_smul, coeff_add, coeff_X_idxD_col]
      by_cases ha : a' = a
      · rw [if_pos (by rw [ha]), ha,
          coeff_magQuad_single_idxD fabc j k a j k a (by norm_num), add_zero,
          smul_eq_mul, mul_one, if_pos rfl]
      · have hne : ((j, k, a') : Fin 3 × Fin 3 × Fin 8) ≠ (j, k, a) := by
          intro hc
          exact ha (by simpa using congrArg (fun p : Fin 3 × Fin 3 × Fin 8 => p.2.2) hc)
        rw [if_neg hne, coeff_magQuad_single_idxD fabc j k a j k a' (by norm_num), add_zero,
          smul_zero, if_neg ha]
    · intro k' _ hne
      rw [coeff_smul, coeff_add, coeff_X_idxD_col,
        coeff_magQuad_single_idxD fabc j k a j k' a' (by norm_num)]
      have hne' : ((j, k', a') : Fin 3 × Fin 3 × Fin 8) ≠ (j, k, a) := by
        intro hc
        exact hne (by simpa using congrArg (fun p : Fin 3 × Fin 3 × Fin 8 => p.2.1) hc)
      rw [if_neg hne', add_zero, smul_zero]
    · intro hmem
      exact absurd (Finset.mem_univ k) hmem
  · intro j' _ hne
    rw [coeff_sum]
    refine Finset.sum_eq_zero fun k' _ => ?_
    rw [coeff_smul, coeff_add, coeff_X_idxD_col,
      coeff_magQuad_single_idxD fabc j k a j' k' a' (by norm_num)]
    have hne' : ((j', k', a') : Fin 3 × Fin 3 × Fin 8) ≠ (j, k, a) := by
      intro hc
      exact hne (by simpa using congrArg (fun p : Fin 3 × Fin 3 × Fin 8 => p.1) hc)
    rw [if_neg hne', add_zero, smul_zero]
  · intro hmem
    exact absurd (Finset.mem_univ j) hmem


theorem coeff_X_idxD_gen_col (j k j' k' : Fin 3) (a a' : Fin 8) {n : ℕ} (hn : n ≠ 1) :
    coeff (Finsupp.single (idxD j k a) n) (X (idxD j' k' a') : MvPolynomial (Fin 99) ℂ) = 0 := by
  rw [show (X (idxD j' k' a') : MvPolynomial (Fin 99) ℂ)
      = monomial (Finsupp.single (idxD j' k' a') 1) 1 from by
    rw [← pow_one (X (idxD j' k' a')), X_pow_eq_monomial], coeff_monomial]
  rw [if_neg]
  intro he
  have h1 := congrArg (fun m : Fin 99 →₀ ℕ => m (idxD j' k' a')) he
  simp only [Finsupp.single_eq_same, Finsupp.single_apply] at h1
  by_cases hq : idxD j k a = idxD j' k' a'
  · rw [if_pos hq] at h1
    exact hn h1.symm
  · rw [if_neg hq] at h1
    omega


/-- The linear part of `B_{ia'}` at a double derivative slot of colour `a`: zero. -/
theorem coeff_magPoly_two_idxD_col (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) (i : Fin 3) (a a' : Fin 8)
    (j k : Fin 3) : coeff (Finsupp.single (idxD j k a) 2) (magPoly fabc i a') = 0 := by
  rw [magPoly_eq_sum, coeff_sum]
  refine Finset.sum_eq_zero fun j' _ => ?_
  rw [coeff_sum]
  refine Finset.sum_eq_zero fun k' _ => ?_
  rw [coeff_smul, coeff_add, coeff_X_idxD_gen_col (n := 2) j k j' k' a a' (by norm_num),
    coeff_magQuad_single_idxD fabc j k a j' k' a' (by norm_num)]
  rw [add_zero, smul_zero]

theorem coeff_magPoly_zero_col (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) (i : Fin 3) (a' : Fin 8) :
    coeff 0 (magPoly fabc i a') = 0 :=
  coeff_magPoly_zero fabc i a'

/-- **The coefficient of `(B_{ia'})²` at `2e_d` of colour `a`.** -/
theorem coeff_magPoly_sq_single_two_col (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) (i : Fin 3)
    (a a' : Fin 8) (j k : Fin 3) :
    coeff (Finsupp.single (idxD j k a) 2) ((magPoly fabc i a') ^ 2)
      = (if a' = a then ((levi i j k : ℝ) : ℂ) else 0)
        * (if a' = a then ((levi i j k : ℝ) : ℂ) else 0) := by
  have h : (∑ x ∈ Finset.antidiagonal (Finsupp.single (idxD j k a) 2),
        coeff x.1 (magPoly fabc i a') * coeff x.2 (magPoly fabc i a'))
      = coeff (Finsupp.single (idxD j k a) 1) (magPoly fabc i a')
        * coeff (Finsupp.single (idxD j k a) 1) (magPoly fabc i a') := by
    refine Finset.sum_eq_single (Finsupp.single (idxD j k a) 1,
      Finsupp.single (idxD j k a) 1) ?_ ?_
    · rintro ⟨x1, x2⟩ hmem hne
      have hsum : x1 + x2 = Finsupp.single (idxD j k a) 2 := Finset.mem_antidiagonal.mp hmem
      have hle1 : x1 ≤ Finsupp.single (idxD j k a) 2 := by
        intro t
        by_cases ht : t = idxD j k a
        · rw [ht, Finsupp.single_eq_same]
          have hx := congrArg (fun m : Fin 99 →₀ ℕ => m (idxD j k a)) hsum
          simp at hx
          omega
        · have h0 : (Finsupp.single (idxD j k a) (2 : ℕ) : Fin 99 →₀ ℕ) t = 0 :=
            Finsupp.single_eq_of_ne ht
          rw [h0]
          have hx := congrArg (fun m : Fin 99 →₀ ℕ => m t) hsum
          simp only [Finsupp.coe_add, Pi.add_apply, h0] at hx
          omega
      have hd : x1 (idxD j k a) + x2 (idxD j k a) = 2 := by
        have hx := congrArg (fun m : Fin 99 →₀ ℕ => m (idxD j k a)) hsum
        simpa using hx
      have hx1 := eq_single_self_of_le_single_two hle1
      by_cases htwo : x1 (idxD j k a) = 2
      · rw [hx1, htwo, coeff_magPoly_two_idxD_col fabc i a a' j k, zero_mul]
      · rcases Nat.eq_zero_or_pos (x1 (idxD j k a)) with h0 | hpos
        · rw [hx1, h0,
            show (Finsupp.single (idxD j k a) (0 : ℕ) : Fin 99 →₀ ℕ) = 0 by simp,
            coeff_magPoly_zero_col, zero_mul]
        · have h1 : x1 (idxD j k a) = 1 := by omega
          have h2 : x2 (idxD j k a) = 1 := by
            rw [h1] at hd
            omega
          have hx2 : x2 = Finsupp.single (idxD j k a) (x2 (idxD j k a)) := by
            refine eq_single_self_of_le_single_two (x := x2) (d := idxD j k a) ?_
            intro t
            by_cases ht : t = idxD j k a
            · rw [ht, Finsupp.single_eq_same]
              have hx := congrArg (fun m : Fin 99 →₀ ℕ => m (idxD j k a)) hsum
              simp at hx
              omega
            · have h0 : (Finsupp.single (idxD j k a) (2 : ℕ) : Fin 99 →₀ ℕ) t = 0 :=
                Finsupp.single_eq_of_ne ht
              rw [h0]
              have hx := congrArg (fun m : Fin 99 →₀ ℕ => m t) hsum
              simp only [Finsupp.coe_add, Pi.add_apply, h0] at hx
              omega
          exact absurd (by rw [hx1, h1, hx2, h2]) hne
    · intro hnot
      have hmem : (Finsupp.single (idxD j k a) 1, Finsupp.single (idxD j k a) 1)
          ∈ Finset.antidiagonal (Finsupp.single (idxD j k a) 2) := by
        rw [Finset.mem_antidiagonal]
        exact single_one_add_single_one (idxD j k a)
      exact (hnot hmem).elim
  rw [pow_two, coeff_mul, h, coeff_magPoly_single_idxD_col]

/-- A monomial of `B_{ia'}` carries no exponent on a derivative slot of another colour. -/
theorem exp_eq_zero_of_mem_support_magPoly_ne_col (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) (i : Fin 3)
    (a a' : Fin 8) (ha : a' ≠ a) {m : Fin 99 →₀ ℕ} (hm : m ∈ (magPoly fabc i a').support)
    (j k : Fin 3) : m (idxD j k a) = 0 := by
  rcases mem_support_magPoly_elim fabc i a' hm with ⟨j', k', he⟩ | ⟨j', k', b, c, he⟩
  · rw [he, Finsupp.single_eq_of_ne]
    intro hD
    exact ha (idxD_inj hD.symm).2.2
  · rw [he, pair_idxD_zero j k j' k' a b c]


/-- **The entry of `(B_{ia'})²` at a single derivative slot of colour `a`** is its coefficient
times the Hermite weight: the analogue of the quartic-row identity at a one-coordinate row. -/
theorem magPoly_sq_entry_single (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) (i : Fin 3) (a a' : Fin 8)
    (j k : Fin 3) (β : Fin 99 →₀ ℕ) :
    inner ℂ (hermiteMvLp (β + (Finsupp.single (idxD j k a) 2 : Fin 99 →₀ ℕ)))
        (((hermiteMvNorm β : ℝ) : ℂ)⁻¹ •
          pgLp (mulOp ((magPoly fabc i a') ^ 2) (hermiteMv β)))
      = coeff (Finsupp.single (idxD j k a) 2) ((magPoly fabc i a') ^ 2) *
          ((Real.sqrt (((β (idxD j k a) : ℝ) + 1) * ((β (idxD j k a) : ℝ) + 2)) : ℝ) : ℂ) := by
  rw [Real.sqrt_mul (show (0 : ℝ) ≤ (β (idxD j k a) : ℝ) + 1 by positivity),
    magPoly_sq_matrix_element, ← weight_single_two β (idxD j k a)]
  refine Finset.sum_eq_single (Finsupp.single (idxD j k a) 2) ?_ ?_
  · intro m' hm' hne
    have hlt : m' (idxD j k a) < 2 := by
      by_cases ha : a' = a
      · have hle : m' (idxD j k a) ≤ 2 := by
          simpa [ha] using exp_le_two_of_mem_support_sq fabc i a' hm' j k
        by_contra h
        have h2 : m' (idxD j k a) = 2 := by omega
        have heq := eq_single_two_of_mem_support_sq fabc i a' hm' j k (by simpa [ha] using h2)
        exact hne (by rw [heq, ha])
      · obtain ⟨x1, x2, hsum, h1, h2⟩ := exists_add_of_mem_support_sq hm'
        have e1 := exp_eq_zero_of_mem_support_magPoly_ne_col fabc i a a' ha h1 j k
        have e2 := exp_eq_zero_of_mem_support_magPoly_ne_col fabc i a a' ha h2 j k
        have hx := congrArg (fun z : Fin 99 →₀ ℕ => z (idxD j k a)) hsum
        simp only [Finsupp.coe_add, Pi.add_apply, e1, e2, add_zero] at hx
        omega
    rw [prod_weight_eq_zero_of_lt (m₀ := Finsupp.single (idxD j k a) 2) (m' := m')
      (t := idxD j k a) (by simpa using hlt)]
    simp
  · intro hnot
    have hzero : coeff (Finsupp.single (idxD j k a) 2) ((magPoly fabc i a') ^ 2) = 0 := by
      by_contra hc
      exact hnot ((MvPolynomial.mem_support_iff).mpr hc)
    rw [hzero, zero_mul]

/-- **The entry at the single derivative slot, in closed form.** -/
theorem magPoly_sq_entry_single_col (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) (i : Fin 3) (a a' : Fin 8)
    (j k : Fin 3) (β : Fin 99 →₀ ℕ) :
    inner ℂ (hermiteMvLp (β + (Finsupp.single (idxD j k a) 2 : Fin 99 →₀ ℕ)))
        (((hermiteMvNorm β : ℝ) : ℂ)⁻¹ •
          pgLp (mulOp ((magPoly fabc i a') ^ 2) (hermiteMv β)))
      = (if a' = a then ((levi i j k : ℝ) : ℂ) else 0)
          * (if a' = a then ((levi i j k : ℝ) : ℂ) else 0)
          * ((Real.sqrt (((β (idxD j k a) : ℝ) + 1) * ((β (idxD j k a) : ℝ) + 2)) : ℝ) : ℂ) := by
  rw [magPoly_sq_entry_single fabc i a a' j k β, coeff_magPoly_sq_single_two_col]

/-- Components of another colour contribute nothing at that row. -/
theorem magPoly_sq_entry_single_ne_col (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) (i : Fin 3)
    (a a' : Fin 8) (ha : a' ≠ a) (j k : Fin 3) (β : Fin 99 →₀ ℕ) :
    inner ℂ (hermiteMvLp (β + (Finsupp.single (idxD j k a) 2 : Fin 99 →₀ ℕ)))
        (((hermiteMvNorm β : ℝ) : ℂ)⁻¹ •
          pgLp (mulOp ((magPoly fabc i a') ^ 2) (hermiteMv β))) = 0 := by
  rw [magPoly_sq_entry_single_col, if_neg ha]
  ring

/-- **The sum over the three spatial components of one colour**: `1` if the row's pair is
ordered, `0` if the two slots coincide, times the weight. -/
theorem sum_magPoly_sq_entry_single (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) (a : Fin 8)
    (j k : Fin 3) (β : Fin 99 →₀ ℕ) :
    (∑ i : Fin 3, inner ℂ (hermiteMvLp (β + (Finsupp.single (idxD j k a) 2 : Fin 99 →₀ ℕ)))
        (((hermiteMvNorm β : ℝ) : ℂ)⁻¹ •
          pgLp (mulOp ((magPoly fabc i a) ^ 2) (hermiteMv β))))
      = (if j = k then 0 else 1) *
          ((Real.sqrt (((β (idxD j k a) : ℝ) + 1) * ((β (idxD j k a) : ℝ) + 2)) : ℝ) : ℂ) := by
  rw [Fin.sum_univ_three, magPoly_sq_entry_single_col, magPoly_sq_entry_single_col,
    magPoly_sq_entry_single_col]
  all_goals (fin_cases j <;> fin_cases k <;> simp [levi])

/-- **The whole magnetic half of a column entry at the single-coordinate row.**  This is the
`Fin 24` sum of `ymHermCol_entry_decomposition`, not just one colour: the reindexing is
`sum_fin24_decode`, and every colour other than the row's vanishes, so the closed form of
`sum_magPoly_sq_entry_single` lifts unchanged. -/
theorem ymHermCol_magHalf_single_slot (e : ℕ ≃ (Fin 99 →₀ ℕ))
    (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) (k : ℕ) (j k₀ : Fin 3) (a : Fin 8) :
    (∑ m : Fin 24, inner ℂ
        (hermiteMvLp (e (e.symm (e k + (Finsupp.single (idxD j k₀ a) 2 : Fin 99 →₀ ℕ)))))
        (((hermiteMvNorm (e k) : ℝ) : ℂ)⁻¹ •
          pgLp (mulOp ((magPoly fabc (decodeSpace m) (decodeColor m)) ^ 2) (hermiteMv (e k)))))
      = (if j = k₀ then 0 else 1) *
          ((Real.sqrt (((e k (idxD j k₀ a) : ℝ) + 1) * ((e k (idxD j k₀ a) : ℝ) + 2)) : ℝ)
            : ℂ) := by
  rw [ymHermCol_magnetic_half_three_components e fabc k
    (e.symm (e k + (Finsupp.single (idxD j k₀ a) 2 : Fin 99 →₀ ℕ))), Finset.sum_comm]
  rw [Finset.sum_eq_single a]
  · rw [Equiv.apply_symm_apply, sum_magPoly_sq_entry_single]
  · intro a' _ hne
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [Equiv.apply_symm_apply]
    exact magPoly_sq_entry_single_ne_col fabc i a a' hne j k₀ (e k)
  · intro hmem
    exact absurd (Finset.mem_univ a) hmem

/-- **There is no coefficient above degree four.**  Every monomial of `(B_{ia})²` has total degree
at most `4` (`degree_le_four_of_mem_support_magPoly_sq`), so a row more than four degrees above the
column carries no coefficient at all — in particular there is no degree-six coefficient in
`ymHermCol` to compute, and the magnetic half can only see rows within that band. -/
theorem coeff_magPoly_sq_eq_zero_of_degree_ge_five (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) (i : Fin 3)
    (a : Fin 8) {m : Fin 99 →₀ ℕ} (hm : 5 ≤ m.degree) :
    coeff m ((magPoly fabc i a) ^ 2) = 0 := by
  by_contra hc
  have hmem : m ∈ ((magPoly fabc i a) ^ 2).support := (MvPolynomial.mem_support_iff).mpr hc
  have h4 := degree_le_four_of_mem_support_magPoly_sq fabc i a hmem
  omega

/-! ## The momentum half vanishes at the single-coordinate row

`momOp i ∘ momOp i` changes only coordinate `i`, by `−2`, `0` or `+2`.  The momentum directions are
the field slots `idxA` (`ymMomIdx`), so a row that raises a *derivative* slot by two cannot be
reached: each of the four terms of the double expansion is `hpsi` at `α + 2·1_i`, `α` or
`α − 2·1_i`, all of which have the row's derivative coordinate equal to `α d`, while the row has
`α d + 2` there. -/

local notation "momPoly" => BookProof.NavierStokesFlow.DifferentialL2.momPoly

/-- **The momentum square kills a row that raises one coordinate by two.** -/
theorem momPoly_sq_entry_eq_zero_of_single_two (i d : Fin 99) (hid : i ≠ d)
    (α : Fin 99 →₀ ℕ) :
    inner ℂ (hermiteMvLp (α + Finsupp.single d 2)) (pgLp (momPoly i (momPoly i (hpsi α))))
      = 0 := by
  have hd : d ≠ i := Ne.symm hid
  have h1 : ((α + Finsupp.single i (1 : ℕ) + Finsupp.single i (1 : ℕ)) : Fin 99 →₀ ℕ) d
      = α d := by
    rw [Finsupp.add_apply, Finsupp.add_apply, Finsupp.single_eq_of_ne hd, add_zero, add_zero]
  have h2 : ((α + Finsupp.single i (1 : ℕ) - Finsupp.single i (1 : ℕ)) : Fin 99 →₀ ℕ) d
      = α d := by
    rw [Finsupp.tsub_apply, Finsupp.add_apply, Finsupp.single_eq_of_ne hd, Nat.add_sub_cancel]
  have h3 : ((α - Finsupp.single i (1 : ℕ) + Finsupp.single i (1 : ℕ)) : Fin 99 →₀ ℕ) d
      = α d := by
    rw [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_of_ne hd, Nat.sub_zero,
      add_zero]
  have h4 : ((α - Finsupp.single i (1 : ℕ) - Finsupp.single i (1 : ℕ)) : Fin 99 →₀ ℕ) d
      = α d := by
    rw [Finsupp.tsub_apply, Finsupp.tsub_apply, Finsupp.single_eq_of_ne hd, Nat.sub_zero,
      Nat.sub_zero]
  have hrow : (α + (Finsupp.single d (2 : ℕ) : Fin 99 →₀ ℕ)) d = α d + 2 := by
    rw [Finsupp.add_apply, Finsupp.single_eq_same]
  have hne : ∀ {γ : Fin 99 →₀ ℕ}, γ d = α d →
      α + (Finsupp.single d (2 : ℕ) : Fin 99 →₀ ℕ) ≠ γ := by
    intro γ hγ heq
    have hv := congrArg (fun v : Fin 99 →₀ ℕ => v d) heq
    change (α + (Finsupp.single d (2 : ℕ) : Fin 99 →₀ ℕ)) d = γ d at hv
    rw [hrow, hγ] at hv
    omega
  rw [momPoly_hpsi i α, LinearMap.map_add, LinearMap.map_smul, LinearMap.map_smul,
    momPoly_hpsi, momPoly_hpsi, smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul]
  simp only [BookProof.HermiteMvMatrixElement.pgLp_add,
    BookProof.HermiteMvMatrixElement.pgLp_smul, pgLp_hpsi, inner_add_right, inner_smul_right,
    inner_hermiteMvLp]
  rw [if_neg (hne h1), if_neg (hne h2), if_neg (hne h3), if_neg (hne h4)]
  ring

/-- **The momentum half of the column entry at the single-coordinate row is zero.** -/
theorem ymHermCol_momentum_half_eq_zero_single (e : ℕ ≃ (Fin 99 →₀ ℕ)) (k : ℕ)
    (j k₀ : Fin 3) (a : Fin 8) :
    (∑ m : Fin 24, inner ℂ
        (hermiteMvLp (e (e.symm (e k + (Finsupp.single (idxD j k₀ a) 2 : Fin 99 →₀ ℕ)))))
        (pgLp (momOp (ymMomIdx m) (momOp (ymMomIdx m) (hpsi (e k)))))) = 0 := by
  refine Finset.sum_eq_zero (M := ℂ) fun m _ => ?_
  rw [Equiv.apply_symm_apply, ← BookProof.HermiteRelative.momPoly_eq_ymMomOp]
  refine momPoly_sq_entry_eq_zero_of_single_two (ymMomIdx m) (idxD j k₀ a) ?_ (e k)
  rw [ymMomIdx]
  exact idxA_ne_idxD _ _ j k₀ a

/-- **The column entry of `ymHermCol` at the single-coordinate row, in closed form.**  The momentum
half vanishes (`ymHermCol_momentum_half_eq_zero_single`), so the entry is half the magnetic half
(`ymHermCol_magHalf_single_slot`). -/
theorem ymHermCol_entry_single_slot (e : ℕ ≃ (Fin 99 →₀ ℕ))
    (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) (k : ℕ) (j k₀ : Fin 3) (a : Fin 8) :
    ymHermCol e fabc k (e.symm (e k + (Finsupp.single (idxD j k₀ a) 2 : Fin 99 →₀ ℕ)))
      = ((1 / 2 : ℝ) : ℂ) *
          ((if j = k₀ then 0 else 1) *
            ((Real.sqrt (((e k (idxD j k₀ a) : ℝ) + 1)
              * ((e k (idxD j k₀ a) : ℝ) + 2)) : ℝ) : ℂ)) := by
  rw [ymHermCol_entry_decomposition e fabc k
    (e.symm (e k + (Finsupp.single (idxD j k₀ a) 2 : Fin 99 →₀ ℕ))),
    ymHermCol_momentum_half_eq_zero_single e k j k₀ a, zero_add,
    ymHermCol_magHalf_single_slot]

/-! ## The symmetric case: the quadratic part of the magnetic field cancels

This closes the question the degree-three row was meant to answer.  The quadratic part of `B_ia` is
`Σ_j Σ_k ε_{ijk} magQuad_{jk}`, and symmetric structure constants make `magQuad_{jk}` symmetric in
`(j, k)` (`magQuad_swap`).  A symmetric matrix contracted with the totally antisymmetric symbol is
zero, so for symmetric `fabc` **the whole quadratic part of every magnetic component vanishes
identically** (`magPoly_eq_curl_of_symm`): the magnetic field is a pure curl,
`B_ia = Σ_j Σ_k ε_{ijk} ∂_j A_{k,a}`.

Consequently every `fabc`-dependent coefficient of the magnetic half vanishes in the symmetric
case — including the degree-three one, whose coefficient is `2 ε_{ijk} ε_{ipq} (f_{abc} − f_{acb})`
(`coeff_magPoly_sq_mixed_eq`) and hence zero exactly when `f` is symmetric in its last two slots.
There is no degree at which a symmetric coefficient survives. -/

/-- **Symmetric structure constants make the quadratic part symmetric in its spatial slots.**
`magQuad_{jk} = Σ_{bc} f_{abc} A_{jb} A_{kc}`, so swapping `(j, b) ↔ (k, c)` and using the symmetry
of `f` in its last two slots gives `magQuad_{jk} = magQuad_{kj}`. -/
theorem levi_swap_neg (i j k : Fin 3) : levi i k j = -levi i j k := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [levi]

/-- **Symmetric structure constants make the quadratic part symmetric in its spatial slots.**
`magQuad_{jk} = Σ_{bc} f_{abc} A_{jb} A_{kc}`, so swapping `(j, b) ↔ (k, c)` and using the symmetry
of `f` in its last two slots gives `magQuad_{jk} = magQuad_{kj}`. -/
theorem magQuad_swap (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ)
    (hsym : ∀ a b c, fabc a b c = fabc a c b) (j k : Fin 3) (a : Fin 8) :
    magQuad fabc j k a = magQuad fabc k j a := by
  have hB : (∑ b : Fin 8, ∑ c : Fin 8,
        ((fabc a b c : ℝ) : ℂ) • ((X (idxA k b) * X (idxA j c) : MvPolynomial (Fin 99) ℂ)))
      = ∑ b : Fin 8, ∑ c : Fin 8,
          ((fabc a c b : ℝ) : ℂ) • ((X (idxA j c) * X (idxA k b) : MvPolynomial (Fin 99) ℂ)) := by
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
    rw [hsym a c b, mul_comm (X (idxA k b) : MvPolynomial (Fin 99) ℂ)]
  have hswap : (∑ b : Fin 8, ∑ c : Fin 8,
        ((fabc a b c : ℝ) : ℂ) • ((X (idxA j b) * X (idxA k c) : MvPolynomial (Fin 99) ℂ)))
      = ∑ b : Fin 8, ∑ c : Fin 8,
          ((fabc a c b : ℝ) : ℂ) • ((X (idxA j c) * X (idxA k b) : MvPolynomial (Fin 99) ℂ)) := by
    simpa using (Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun (b c : Fin 8) =>
        ((fabc a b c : ℝ) : ℂ) • ((X (idxA j b) * X (idxA k c) : MvPolynomial (Fin 99) ℂ))))
  simp only [magQuad]
  rw [hB, ← hswap]

/-- **For symmetric structure constants the magnetic field is a pure curl.**  The quadratic part
contributes `Σ_{jk} ε_{ijk} magQuad_{jk}`, which vanishes because `magQuad` is symmetric in `(j, k)`
while `ε_{ijk}` is antisymmetric. -/
theorem magPoly_eq_curl_of_symm (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ)
    (hsym : ∀ a b c, fabc a b c = fabc a c b) (i : Fin 3) (a : Fin 8) :
    magPoly fabc i a
      = ∑ j : Fin 3, ∑ k : Fin 3, ((levi i j k : ℝ) : ℂ) • X (idxD j k a) := by
  have hzero : (∑ j : Fin 3, ∑ k : Fin 3,
      ((levi i j k : ℝ) : ℂ) • magQuad fabc j k a) = 0 := by
    have hS1 : (∑ j : Fin 3, ∑ k : Fin 3, ((levi i j k : ℝ) : ℂ) • magQuad fabc j k a)
        = ∑ j : Fin 3, ∑ k : Fin 3, ((levi i j k : ℝ) : ℂ) • magQuad fabc k j a := by
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
      rw [magQuad_swap fabc hsym j k a]
    have hS2 : (∑ j : Fin 3, ∑ k : Fin 3, ((levi i j k : ℝ) : ℂ) • magQuad fabc k j a)
        = ∑ j : Fin 3, ∑ k : Fin 3, ((levi i k j : ℝ) : ℂ) • magQuad fabc j k a :=
      Finset.sum_comm (f := fun x y => ((levi i x y : ℝ) : ℂ) • magQuad fabc y x a)
    have hS3 : (∑ j : Fin 3, ∑ k : Fin 3, ((levi i k j : ℝ) : ℂ) • magQuad fabc j k a)
        = -(∑ j : Fin 3, ∑ k : Fin 3,
            ((levi i j k : ℝ) : ℂ) • magQuad fabc j k a) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [levi_swap_neg i j k, Complex.ofReal_neg, neg_smul]
    have hneg : (∑ j : Fin 3, ∑ k : Fin 3, ((levi i j k : ℝ) : ℂ) • magQuad fabc j k a)
        = -(∑ j : Fin 3, ∑ k : Fin 3, ((levi i j k : ℝ) : ℂ) • magQuad fabc j k a) :=
      hS1.trans (hS2.trans hS3)
    have hsum : (∑ j : Fin 3, ∑ k : Fin 3, ((levi i j k : ℝ) : ℂ) • magQuad fabc j k a)
        + (∑ j : Fin 3, ∑ k : Fin 3, ((levi i j k : ℝ) : ℂ) • magQuad fabc j k a) = 0 := by
      nth_rewrite 1 [hneg]
      exact neg_add_cancel _
    have h4 : (2 : ℂ) • (∑ j : Fin 3, ∑ k : Fin 3,
        ((levi i j k : ℝ) : ℂ) • magQuad fabc j k a) = 0 := by
      rw [two_smul]
      exact hsum
    exact (smul_eq_zero.mp h4).resolve_left two_ne_zero
  rw [magPoly_eq_sum]
  simp only [smul_add, Finset.sum_add_distrib, hzero, add_zero]

/-- **The symmetric magnetic field has degree at most one.**  By
`magPoly_eq_curl_of_symm` it is a sum of single derivative coordinates, so its total degree is
`≤ 1`; its square therefore has degree `≤ 2`. -/
theorem totalDegree_magPoly_le_one_of_symm (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ)
    (hsym : ∀ a b c, fabc a b c = fabc a c b) (i : Fin 3) (a : Fin 8) :
    (magPoly fabc i a).totalDegree ≤ 1 := by
  rw [magPoly_eq_curl_of_symm fabc hsym]
  refine MvPolynomial.totalDegree_finsetSum_le fun j _ => ?_
  refine MvPolynomial.totalDegree_finsetSum_le fun k _ => ?_
  exact (MvPolynomial.totalDegree_smul_le _ _).trans (by rw [MvPolynomial.totalDegree_X])

/-- **The degree-three mixed `linear × quadratic` coefficient vanishes for symmetric structure
constants.**  At the row
`e_{idxD j k a} + e_{idxA p b} + e_{idxA q c}` — one derivative slot and two field slots, i.e.
exactly the mixed `∂A · AA` term of `(B_{ia})²` — the coefficient of the magnetic square is zero.

The reason is structural rather than a cancellation of the general value
`2 ε_{ijk} ε_{ipq} (f_{abc} − f_{acb})` (`coeff_magPoly_sq_mixed_eq`): for symmetric `fabc` the
quadratic part of the field is absent (`magPoly_eq_curl_of_symm`), so `B_{ia}` has degree `≤ 1`,
its square degree `≤ 2`, and no support element of degree `3` can occur. -/
theorem coeff_magPoly_sq_mixed_eq_zero_of_symm (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ)
    (hsym : ∀ a b c, fabc a b c = fabc a c b) (i : Fin 3) (a : Fin 8)
    (j k p q : Fin 3) (b c : Fin 8) :
    coeff (Finsupp.single (idxD j k a) 1 + Finsupp.single (idxA p b) 1
        + Finsupp.single (idxA q c) 1) ((magPoly fabc i a) ^ 2) = 0 := by
  by_contra hc
  have hmem : (Finsupp.single (idxD j k a) 1 + Finsupp.single (idxA p b) 1
      + Finsupp.single (idxA q c) 1) ∈ ((magPoly fabc i a) ^ 2).support :=
    (MvPolynomial.mem_support_iff).mpr hc
  have hmdeg : (Finsupp.single (idxD j k a) 1 + Finsupp.single (idxA p b) 1
      + Finsupp.single (idxA q c) 1 : Fin 99 →₀ ℕ).degree = 3 := by
    rw [map_add, map_add, Finsupp.degree_single]
    norm_num
  have hsq : ((magPoly fabc i a) ^ 2).totalDegree ≤ 2 := by
    rw [pow_two]
    have hmul := MvPolynomial.totalDegree_mul (magPoly fabc i a) (magPoly fabc i a)
    have h1 := totalDegree_magPoly_le_one_of_symm fabc hsym i a
    omega
  have hle : (Finsupp.single (idxD j k a) 1 + Finsupp.single (idxA p b) 1
      + Finsupp.single (idxA q c) 1 : Fin 99 →₀ ℕ).degree ≤ 2 :=
    (MvPolynomial.le_totalDegree hmem).trans hsq
  omega

/-- The linear (derivative) half of the magnetic component `B_{ia}`. -/
def magLin (i : Fin 3) (a : Fin 8) : MvPolynomial (Fin 99) ℂ :=
  ∑ j : Fin 3, ∑ k : Fin 3, ((levi i j k : ℝ) : ℂ) • X (idxD j k a)

/-- The quadratic (structure-constant) half of the magnetic component `B_{ia}`. -/
def magQuadSum (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) (i : Fin 3) (a : Fin 8) :
    MvPolynomial (Fin 99) ℂ :=
  ∑ j : Fin 3, ∑ k : Fin 3, ((levi i j k : ℝ) : ℂ) • magQuad fabc j k a

theorem magPoly_eq_lin_add_quad (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) (i : Fin 3) (a : Fin 8) :
    magPoly fabc i a = magLin i a + magQuadSum fabc i a := by
  rw [magPoly_eq_sum, magLin, magQuadSum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [smul_add]

theorem isHomogeneous_magLin (i : Fin 3) (a : Fin 8) : (magLin i a).IsHomogeneous 1 := by
  refine IsHomogeneous.sum _ _ 1 fun j _ => ?_
  refine IsHomogeneous.sum _ _ 1 fun k _ => ?_
  rw [smul_eq_C_mul]
  exact (isHomogeneous_X ℂ (idxD j k a)).C_mul _

theorem isHomogeneous_magQuad (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) (j k : Fin 3) (a : Fin 8) :
    (magQuad fabc j k a).IsHomogeneous 2 := by
  refine IsHomogeneous.sum _ _ 2 fun b _ => ?_
  refine IsHomogeneous.sum _ _ 2 fun c _ => ?_
  rw [smul_eq_C_mul]
  exact ((isHomogeneous_X ℂ (idxA j b)).mul (isHomogeneous_X ℂ (idxA k c))).C_mul _

theorem isHomogeneous_magQuadSum (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) (i : Fin 3) (a : Fin 8) :
    (magQuadSum fabc i a).IsHomogeneous 2 := by
  refine IsHomogeneous.sum _ _ 2 fun j _ => ?_
  refine IsHomogeneous.sum _ _ 2 fun k _ => ?_
  rw [smul_eq_C_mul]
  exact (isHomogeneous_magQuad fabc j k a).C_mul _

/-- The two single-coordinate multi-indices add up to `e_{A(p,b)} + e_{A(q,c)}` exactly in the
two orders one expects. -/
theorem single_add_single_two_field {p q : Fin 3} {b c : Fin 8} {u v : Fin 99}
    (hpq : p ≠ q) :
    (Finsupp.single u (1 : ℕ) + Finsupp.single v (1 : ℕ)
        = Finsupp.single (idxA p b) (1 : ℕ) + Finsupp.single (idxA q c) (1 : ℕ))
      ↔ ((u = idxA p b ∧ v = idxA q c) ∨ (u = idxA q c ∧ v = idxA p b)) := by
  have hne : idxA p b ≠ idxA q c := idxA_ne_of_ne hpq b c
  constructor
  · intro h
    have hsupp : ∀ w : Fin 99, w ≠ idxA p b → w ≠ idxA q c → w ≠ u ∧ w ≠ v := by
      intro w hw1 hw2
      have hw := congrArg (fun m : Fin 99 →₀ ℕ => m w) h
      change ((Finsupp.single u (1 : ℕ) + Finsupp.single v (1 : ℕ)) : Fin 99 →₀ ℕ) w
        = (Finsupp.single (idxA p b) (1 : ℕ) + Finsupp.single (idxA q c) (1 : ℕ)) w at hw
      rw [Finsupp.add_apply, Finsupp.add_apply, Finsupp.single_eq_of_ne hw1,
        Finsupp.single_eq_of_ne hw2, add_zero] at hw
      constructor
      · intro hwu
        rw [hwu, Finsupp.single_eq_same] at hw
        omega
      · intro hwv
        rw [hwv, Finsupp.single_eq_same] at hw
        omega
    have hu : u = idxA p b ∨ u = idxA q c := by
      by_contra hc
      push_neg at hc
      exact (hsupp u hc.1 hc.2).1 rfl
    have hv : v = idxA p b ∨ v = idxA q c := by
      by_contra hc
      push_neg at hc
      exact (hsupp v hc.1 hc.2).2 rfl
    rcases hu with hu | hu <;> rcases hv with hv | hv
    · subst hu; subst hv
      have h1 := congrArg (fun m : Fin 99 →₀ ℕ => m (idxA q c)) h
      simp [hne.symm] at h1
    · exact Or.inl ⟨hu, hv⟩
    · exact Or.inr ⟨hu, hv⟩
    · subst hu; subst hv
      have h1 := congrArg (fun m : Fin 99 →₀ ℕ => m (idxA p b)) h
      simp [hne] at h1
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · rw [add_comm]

/-- The coefficient of `X u * X v` at a row with two distinct field slots, as an indicator. -/
theorem coeff_X_mul_X_field {u v : Fin 99} {p q : Fin 3} {b c : Fin 8} (hpq : p ≠ q) :
    coeff (Finsupp.single (idxA p b) 1 + Finsupp.single (idxA q c) 1)
        (X u * X v : MvPolynomial (Fin 99) ℂ)
      = if (u = idxA p b ∧ v = idxA q c) ∨ (u = idxA q c ∧ v = idxA p b) then 1 else 0 := by
  rw [coeff_X_mul_X]
  by_cases h : (u = idxA p b ∧ v = idxA q c) ∨ (u = idxA q c ∧ v = idxA p b)
  · rw [if_pos ((single_add_single_two_field hpq).mpr h), if_pos h]
  · rw [if_neg (fun hc => h ((single_add_single_two_field hpq).mp hc)), if_neg h]

/-- A non-matching quadratic monomial has zero coefficient at the row. -/
theorem coeff_smul_X_mul_X_field_eq_zero {p q : Fin 3} (hpq : p ≠ q) {b c : Fin 8}
    {u v : Fin 99} (r : ℂ)
    (h : ¬((u = idxA p b ∧ v = idxA q c) ∨ (u = idxA q c ∧ v = idxA p b))) :
    coeff (Finsupp.single (idxA p b) 1 + Finsupp.single (idxA q c) 1)
      (r • (X u * X v : MvPolynomial (Fin 99) ℂ)) = 0 := by
  rw [coeff_smul, smul_eq_mul, coeff_X_mul_X_field hpq, if_neg h, mul_zero]

/-- A matching quadratic monomial has coefficient equal to its scalar. -/
theorem coeff_smul_X_mul_X_field_eq {p q : Fin 3} (hpq : p ≠ q) {b c : Fin 8}
    {u v : Fin 99} (r : ℂ)
    (h : (u = idxA p b ∧ v = idxA q c) ∨ (u = idxA q c ∧ v = idxA p b)) :
    coeff (Finsupp.single (idxA p b) 1 + Finsupp.single (idxA q c) 1)
      (r • (X u * X v : MvPolynomial (Fin 99) ℂ)) = r := by
  rw [coeff_smul, smul_eq_mul, coeff_X_mul_X_field hpq, if_pos h, mul_one]

/-- Coefficient of a four-fold quadratic sum at a row with two distinct field slots. -/
theorem coeff_four_sum_two_field (g : Fin 3 → Fin 3 → Fin 8 → Fin 8 → ℂ) {p q : Fin 3}
    (hpq : p ≠ q) (b c : Fin 8) :
    coeff (Finsupp.single (idxA p b) 1 + Finsupp.single (idxA q c) 1)
      (∑ j : Fin 3, ∑ k : Fin 3, ∑ b' : Fin 8, ∑ c' : Fin 8,
        g j k b' c' • (X (idxA j b') * X (idxA k c') : MvPolynomial (Fin 99) ℂ))
      = g p q b c + g q p c b := by
  have hP : coeff (Finsupp.single (idxA p b) 1 + Finsupp.single (idxA q c) 1)
      (∑ k : Fin 3, ∑ b' : Fin 8, ∑ c' : Fin 8,
        g p k b' c' • (X (idxA p b') * X (idxA k c') : MvPolynomial (Fin 99) ℂ))
      = g p q b c := by
    rw [coeff_sum, Finset.sum_eq_single_of_mem (s := Finset.univ) q (Finset.mem_univ _)]
    · rw [coeff_sum, Finset.sum_eq_single_of_mem (s := Finset.univ) b (Finset.mem_univ _)]
      · rw [coeff_sum, Finset.sum_eq_single_of_mem (s := Finset.univ) c (Finset.mem_univ _)]
        · exact coeff_smul_X_mul_X_field_eq hpq (g p q b c) (Or.inl ⟨rfl, rfl⟩)
        · intro c' _ hc'
          exact coeff_smul_X_mul_X_field_eq_zero hpq (g p q b c') (by
            intro hcon
            rcases hcon with ⟨hx1, hx2⟩ | ⟨hx1, hx2⟩
            · exact hc' (idxA_eq_iff.mp hx2).2
            · exact hpq (idxA_eq_iff.mp hx1).1)
      · intro b' _ hb'
        rw [coeff_sum]
        refine Finset.sum_eq_zero fun c' _ => ?_
        exact coeff_smul_X_mul_X_field_eq_zero hpq (g p q b' c') (by
          intro hcon
          rcases hcon with ⟨hx1, hx2⟩ | ⟨hx1, hx2⟩
          · exact hb' (idxA_eq_iff.mp hx1).2
          · exact hpq (idxA_eq_iff.mp hx1).1)
    · intro k' _ hk'
      rw [coeff_sum]
      refine Finset.sum_eq_zero fun b' _ => ?_
      rw [coeff_sum]
      refine Finset.sum_eq_zero fun c' _ => ?_
      exact coeff_smul_X_mul_X_field_eq_zero hpq (g p k' b' c') (by
        intro hcon
        rcases hcon with ⟨hx1, hx2⟩ | ⟨hx1, hx2⟩
        · exact hk' (idxA_eq_iff.mp hx2).1
        · exact hpq (idxA_eq_iff.mp hx1).1)
  have hQ : coeff (Finsupp.single (idxA p b) 1 + Finsupp.single (idxA q c) 1)
      (∑ k : Fin 3, ∑ b' : Fin 8, ∑ c' : Fin 8,
        g q k b' c' • (X (idxA q b') * X (idxA k c') : MvPolynomial (Fin 99) ℂ))
      = g q p c b := by
    rw [coeff_sum, Finset.sum_eq_single_of_mem (s := Finset.univ) p (Finset.mem_univ _)]
    · rw [coeff_sum, Finset.sum_eq_single_of_mem (s := Finset.univ) c (Finset.mem_univ _)]
      · rw [coeff_sum, Finset.sum_eq_single_of_mem (s := Finset.univ) b (Finset.mem_univ _)]
        · exact coeff_smul_X_mul_X_field_eq hpq (g q p c b) (Or.inr ⟨rfl, rfl⟩)
        · intro c' _ hc'
          exact coeff_smul_X_mul_X_field_eq_zero hpq (g q p c c') (by
            intro hcon
            rcases hcon with ⟨hx1, hx2⟩ | ⟨hx1, hx2⟩
            · exact hpq (idxA_eq_iff.mp hx1).1.symm
            · exact hc' (idxA_eq_iff.mp hx2).2)
      · intro b' _ hb'
        rw [coeff_sum]
        refine Finset.sum_eq_zero fun c' _ => ?_
        exact coeff_smul_X_mul_X_field_eq_zero hpq (g q p b' c') (by
          intro hcon
          rcases hcon with ⟨hx1, hx2⟩ | ⟨hx1, hx2⟩
          · exact hpq (idxA_eq_iff.mp hx1).1.symm
          · exact hb' (idxA_eq_iff.mp hx1).2)
    · intro k' _ hk'
      rw [coeff_sum]
      refine Finset.sum_eq_zero fun b' _ => ?_
      rw [coeff_sum]
      refine Finset.sum_eq_zero fun c' _ => ?_
      exact coeff_smul_X_mul_X_field_eq_zero hpq (g q k' b' c') (by
        intro hcon
        rcases hcon with ⟨hx1, hx2⟩ | ⟨hx1, hx2⟩
        · exact hpq (idxA_eq_iff.mp hx1).1.symm
        · exact hk' (idxA_eq_iff.mp hx2).1)
  have hzero : ∀ j ∈ (Finset.univ : Finset (Fin 3)), j ≠ p ∧ j ≠ q →
      coeff (Finsupp.single (idxA p b) 1 + Finsupp.single (idxA q c) 1)
        (∑ k : Fin 3, ∑ b' : Fin 8, ∑ c' : Fin 8,
          g j k b' c' • (X (idxA j b') * X (idxA k c') : MvPolynomial (Fin 99) ℂ)) = 0 := by
    intro j _ hj
    rw [coeff_sum]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [coeff_sum]
    refine Finset.sum_eq_zero fun b' _ => ?_
    rw [coeff_sum]
    refine Finset.sum_eq_zero fun c' _ => ?_
    exact coeff_smul_X_mul_X_field_eq_zero hpq (g j k b' c') (by
      intro hcon
      rcases hcon with ⟨hx1, hx2⟩ | ⟨hx1, hx2⟩
      · exact hj.1 (idxA_eq_iff.mp hx1).1
      · exact hj.2 (idxA_eq_iff.mp hx1).1)
  have hsum := Finset.sum_eq_add p q hpq hzero
    (fun h => absurd (Finset.mem_univ _) h) (fun h => absurd (Finset.mem_univ _) h)
  rw [coeff_sum, hsum, hP, hQ]

/-- Coefficient of `e_d`-shifted product of `X d`. -/
theorem coeff_X_mul_add (n : Fin 99 →₀ ℕ) (d : Fin 99) (p : MvPolynomial (Fin 99) ℂ) :
    coeff (Finsupp.single d 1 + n) (X d * p) = coeff n p := by
  rw [show (X d : MvPolynomial (Fin 99) ℂ) = monomial (Finsupp.single d 1) 1 from by
    rw [← pow_one (X d), X_pow_eq_monomial]]
  rw [coeff_monomial_mul, one_mul]

/-- A scaled non-matching product has zero coefficient. -/
theorem coeff_smul_X_mul_eq_zero (m : Fin 99 →₀ ℕ) (d : Fin 99) (r : ℂ)
    (p : MvPolynomial (Fin 99) ℂ) (hd : m d = 0) :
    coeff m (r • (X d * p)) = 0 := by
  rw [coeff_smul, smul_eq_mul, coeff_X_mul_eq_zero m d p hd, mul_zero]

/-- Coefficient of the quadratic magnetic half at a row with two distinct field slots. -/
theorem coeff_magQuadSum_two_field (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) (i : Fin 3) (a : Fin 8)
    {p q : Fin 3} (hpq : p ≠ q) (b c : Fin 8) :
    coeff (Finsupp.single (idxA p b) 1 + Finsupp.single (idxA q c) 1)
      (magQuadSum fabc i a)
      = ((levi i p q : ℝ) : ℂ) * (((fabc a b c - fabc a c b : ℝ)) : ℂ) := by
  have hpoly : magQuadSum fabc i a
      = ∑ j : Fin 3, ∑ k : Fin 3, ∑ b' : Fin 8, ∑ c' : Fin 8,
          (((levi i j k : ℝ) : ℂ) * ((fabc a b' c' : ℝ) : ℂ)) •
            (X (idxA j b') * X (idxA k c') : MvPolynomial (Fin 99) ℂ) := by
    simp only [magQuadSum, magQuad, Finset.smul_sum, smul_smul]
  rw [hpoly, coeff_four_sum_two_field (fun j k b' c' =>
    ((levi i j k : ℝ) : ℂ) * ((fabc a b' c' : ℝ) : ℂ)) hpq b c,
    levi_swap_neg i p q]
  push_cast
  ring

/-- Coefficient of the `linear × quadratic` product at a mixed row. -/
theorem coeff_magLin_mul_magQuadSum (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) (i j k : Fin 3)
    (a : Fin 8) (n : Fin 99 →₀ ℕ) (hn : ∀ j' k' : Fin 3, n (idxD j' k' a) = 0) :
    coeff (Finsupp.single (idxD j k a) 1 + n) (magLin i a * magQuadSum fabc i a)
      = ((levi i j k : ℝ) : ℂ) * coeff n (magQuadSum fabc i a) := by
  rw [magLin, Finset.sum_mul, coeff_sum,
    Finset.sum_eq_single_of_mem (s := Finset.univ) j (Finset.mem_univ _)]
  · rw [Finset.sum_mul, coeff_sum,
      Finset.sum_eq_single_of_mem (s := Finset.univ) k (Finset.mem_univ _)]
    · rw [smul_mul_assoc, coeff_smul, smul_eq_mul, coeff_X_mul_add]
    · intro k' _ hk'
      have hd : (Finsupp.single (idxD j k a) (1 : ℕ) + n : Fin 99 →₀ ℕ) (idxD j k' a) = 0 := by
        rw [Finsupp.add_apply,
          Finsupp.single_eq_of_ne (fun h => hk' (idxD_inj h).2.1), hn j k', add_zero]
      rw [smul_mul_assoc]
      exact coeff_smul_X_mul_eq_zero (Finsupp.single (idxD j k a) 1 + n)
        (idxD j k' a) ((levi i j k' : ℝ) : ℂ) (magQuadSum fabc i a) hd
  · intro j' _ hj'
    rw [Finset.sum_mul, coeff_sum]
    refine Finset.sum_eq_zero fun k' _ => ?_
    have hd : (Finsupp.single (idxD j k a) (1 : ℕ) + n : Fin 99 →₀ ℕ) (idxD j' k' a) = 0 := by
      rw [Finsupp.add_apply,
        Finsupp.single_eq_of_ne (fun h => hj' (idxD_inj h).1), hn j' k', add_zero]
    rw [smul_mul_assoc]
    exact coeff_smul_X_mul_eq_zero (Finsupp.single (idxD j k a) 1 + n)
      (idxD j' k' a) ((levi i j' k' : ℝ) : ℂ) (magQuadSum fabc i a) hd

/-- **The general antisymmetrized degree-three mixed coefficient.**  For arbitrary structure
constants, the coefficient of `(B_{ia})²` at the mixed row
`e_{idxD j k a} + e_{A(p,b)} + e_{A(q,c)}` with `p ≠ q` is
`2 ε_{ijk} ε_{ipq} (f_{abc} − f_{acb})`. -/
theorem coeff_magPoly_sq_mixed_eq (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) (i j k p q : Fin 3)
    (a b c : Fin 8) (hpq : p ≠ q) :
    coeff (Finsupp.single (idxD j k a) 1 + Finsupp.single (idxA p b) 1
        + Finsupp.single (idxA q c) 1) ((magPoly fabc i a) ^ 2)
      = 2 * (((levi i j k : ℝ) : ℂ) * ((levi i p q : ℝ) : ℂ)
          * (((fabc a b c - fabc a c b : ℝ)) : ℂ)) := by
  set n : Fin 99 →₀ ℕ := Finsupp.single (idxA p b) 1 + Finsupp.single (idxA q c) 1 with hn_def
  set m : Fin 99 →₀ ℕ := Finsupp.single (idxD j k a) 1 + n with hm_def
  have hmn : Finsupp.single (idxD j k a) 1 + Finsupp.single (idxA p b) 1
      + Finsupp.single (idxA q c) 1 = m := by
    rw [hm_def, hn_def, add_assoc]
  have hnD : ∀ j' k' : Fin 3, n (idxD j' k' a) = 0 := by
    intro j' k'
    rw [hn_def, Finsupp.add_apply,
      Finsupp.single_eq_of_ne (Ne.symm (idxA_ne_idxD p b j' k' a)),
      Finsupp.single_eq_of_ne (Ne.symm (idxA_ne_idxD q c j' k' a)), add_zero]
  have hmdeg : m.degree = 3 := by
    rw [hm_def, map_add, Finsupp.degree_single, hn_def, map_add, Finsupp.degree_single,
      Finsupp.degree_single]
  have hL2 : coeff m (magLin i a * magLin i a) = 0 :=
    IsHomogeneous.coeff_eq_zero ((isHomogeneous_magLin i a).mul (isHomogeneous_magLin i a))
      (by rw [hmdeg]; norm_num)
  have hQ2 : coeff m (magQuadSum fabc i a * magQuadSum fabc i a) = 0 :=
    IsHomogeneous.coeff_eq_zero
      ((isHomogeneous_magQuadSum fabc i a).mul (isHomogeneous_magQuadSum fabc i a))
      (by rw [hmdeg]; norm_num)
  have hLQ : coeff m (magLin i a * magQuadSum fabc i a)
      = ((levi i j k : ℝ) : ℂ) * coeff n (magQuadSum fabc i a) := by
    rw [hm_def]
    exact coeff_magLin_mul_magQuadSum fabc i j k a n hnD
  have hQn : coeff n (magQuadSum fabc i a)
      = ((levi i p q : ℝ) : ℂ) * (((fabc a b c - fabc a c b : ℝ)) : ℂ) := by
    rw [hn_def]
    exact coeff_magQuadSum_two_field fabc i a hpq b c
  rw [magPoly_eq_lin_add_quad, hmn]
  have hexp : (magLin i a + magQuadSum fabc i a) ^ 2
      = magLin i a * magLin i a + (magLin i a * magQuadSum fabc i a
          + magLin i a * magQuadSum fabc i a)
        + magQuadSum fabc i a * magQuadSum fabc i a := by ring
  rw [hexp, coeff_add, coeff_add, coeff_add, hL2, hQ2, hLQ, hQn]
  ring

/-- **Symmetric structure constants give exactly the abelian magnetic field.**  Since the quadratic
part vanishes (`magPoly_eq_curl_of_symm`) and the abelian field `fabc = 0` is the pure curl of the
same derivative slots, the two polynomials are identical — so the symmetric-`fabc` column entry is
the abelian one, and no structure-constant-dependent analysis is needed for it. -/
theorem magPoly_eq_magPoly_zero_of_symm (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ)
    (hsym : ∀ a b c, fabc a b c = fabc a c b) (i : Fin 3) (a : Fin 8) :
    magPoly fabc i a = magPoly (fun _ _ _ => 0) i a := by
  rw [magPoly_eq_curl_of_symm fabc hsym, magPoly_eq_sum]
  simp [magQuad]

/-- **Symmetric structure constants give the abelian polynomial Hamiltonian.**  Only the magnetic
squares see `fabc`, and each of them is the abelian one (`magPoly_eq_magPoly_zero_of_symm`). -/
theorem ymPoly_eq_zero_of_symm (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ)
    (hsym : ∀ a b c, fabc a b c = fabc a c b) :
    ymPoly fabc = ymPoly (fun _ _ _ => 0) := by
  have h : ∀ m : Fin 24, mulOp (magPoly fabc (decodeSpace m) (decodeColor m))
      = mulOp (magPoly (fun _ _ _ => 0) (decodeSpace m) (decodeColor m)) := fun m => by
    rw [magPoly_eq_magPoly_zero_of_symm fabc hsym]
  simp only [ymPoly, h]

/-- **The whole column of a symmetric case is the abelian column.**  The Hamiltonian polynomials
coincide (`ymPoly_eq_zero_of_symm`), so their Hermite matrices do. -/
theorem ymHermCol_eq_ymHermCol_zero_of_symm (e : ℕ ≃ (Fin 99 →₀ ℕ))
    (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) (hsym : ∀ a b c, fabc a b c = fabc a c b) :
    ymHermCol e fabc = ymHermCol e (fun _ _ _ => 0) := by
  rw [ymHermCol_eq e fabc, ymHermCol_eq e (fun _ _ _ => 0),
    ymPoly_eq_zero_of_symm fabc hsym]

/-- **The symmetric gate is the abelian gate.** -/
theorem wCommBound_symm_iff_abelian (e : ℕ ≃ (Fin 99 →₀ ℕ))
    (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) (hsym : ∀ a b c, fabc a b c = fabc a c b) (B : ℝ) :
    WCommBound (ymW e) (ymHermCol e fabc) B
      ↔ WCommBound (ymW e) (ymHermCol e (fun _ _ _ => 0)) B := by
  rw [ymHermCol_eq_ymHermCol_zero_of_symm e fabc hsym]

end BookProof.YangMillsSingleSlotRow
