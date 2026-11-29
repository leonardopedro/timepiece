/-
Copyright (c) 2026.  All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import BookProof.Qym.ChapterYangMillsQuarticEntry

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

## Boundary

* **Scope.**  This is a statement about rows of the shape `2e_d` with `d` a *derivative* slot.
  Such a row is invisible to the momentum half, since the momentum directions are the field slots
  `idxA` (`ymMomIdx`), but that step is not needed here and is not formalized in this module: only
  the magnetic half is evaluated.
* **Not the whole half.**  The magnetic half of `ymHermCol` sums over `Fin 24` components
  (`decodeSpace`, `decodeColor`).  The passage from the per-colour sum proved here to that `Fin 24`
  sum is a reindexing, not a new estimate; it is left to the caller.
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

end BookProof.YangMillsSingleSlotRow
