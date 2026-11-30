import Mathlib
import BookProof.Qym.ChapterYangMillsHermite

/-!
# The quartic coefficient of the squared magnetic field

The band calculus of `BookProof.ChapterYangMillsBandBounds` records that with non-zero structure
constants the magnetic field `B_{ia} = ε_{ijk}(∂_jA_{k,a} + f_{abc}A_{j,b}A_{k,c})` is cubic, so
`B²` is quartic — but it discards the *values* of the coefficients, which is exactly what the
commutator gate of `BookProof.FockWeightedGateSharpness` needs (see `CONSOLIDATED_PLAN.md`
§2026-11-13k).  This module computes them exactly, for all three magnetic components.

Write `B_{ia} = ∑_{j,k} ε_{ijk}(L_{jk} + Q_{jk})` with `L_{jk} = x_{D(j,k,a)}` linear and
`Q_{jk} = ∑_{b,c} f_{abc} x_{A(j,b)} x_{A(k,c)}` quadratic.  In the square only `Q²` can
contribute to a degree-four monomial.  For each `i` the Levi-Civita symbol leaves two terms:
`B_{1a} = (L_{20} + Q_{20}) - (L_{02} + Q_{02})`, `B_{0a} = (L_{12} + Q_{12}) - (L_{21} + Q_{21})`
and `B_{2a} = (L_{01} + Q_{01}) - (L_{10} + Q_{10})`, and at the monomial
`m = 2x_{A(j,b)} + 2x_{A(k,c)}` each of the three products contributes a single term, because
`idxA` is injective.  The result, for every `i` and every ordered pair `(j, k)` with
`levi i j k = 1`, is

`coeff m (B_{ia}²) = (f_{abc} - f_{acb})²`.

## Contents

* `idxA_eq_iff`, `idxA_ne_idxD`, `coeff_X_mul_eq_zero` — the index bookkeeping: `X d` cannot
  contribute to a monomial that does not contain `d`, which kills the linear parts;
* `magQuad`, `magPoly_eq_sum`, `magPoly_one`, `magPoly_zero`, `magPoly_two` — the magnetic field
  split by order, and the two-term form forced by the Levi-Civita symbol at `i = 0, 1, 2`;
* `twoTwoAt`, `eq_mono_iff`, `eq_cross_iff` — the index matching: a degree-four monomial built
  from `x_{A(j,b)}` factors determines the colours uniquely;
* `coeff_magQuad_sq`, `coeff_magQuad_cross` — the three coefficient computations, for any ordered
  pair `(j, k)` with `j ≠ k`;
* **`coeff_sq_two_terms`** — the assembly: the square of
  `(Q_{jk} + L_{jk}) - (Q_{kj} + L_{kj})` has coefficient `(f_{abc} - f_{acb})²` at
  `2x_{A(j,b)} + 2x_{A(k,c)}`;
* **`coeff_magPoly_sq_one`**, **`coeff_magPoly_sq_zero`**, **`coeff_magPoly_sq_two`** — the three
  magnetic components, at `2x_{A(0,b)} + 2x_{A(2,c)}`, `2x_{A(1,b)} + 2x_{A(2,c)}` and
  `2x_{A(0,b)} + 2x_{A(1,c)}` respectively;
* `exists_quartic_coeff`, `exists_quartic_coeff_zero`, `exists_quartic_coeff_two` — so the
  quartic coefficient is non-zero as soon as the structure constants are **not symmetric in
  their last two colour indices**.

## Honest boundary

The coefficient is a *perfect square of the antisymmetric part* `f_{abc} - f_{acb}`.  For totally
antisymmetric structure constants (the `SU(3)` ones) it is `4 f_{abc}²`, so it is non-zero
whenever `f_{abc} ≠ 0`; but for a structure constant that happens to be *symmetric* in the last
two colour indices the coefficient is zero, so the frequently quoted form “non-zero for
`f_{abc} ≠ 0`” is **false** without the antisymmetry hypothesis.  `exists_quartic_coeff` therefore
carries `f_{abc} ≠ f_{acb}`.

What this does *not* do is refute the commutator gate for `ymHermCol`: the gate reads a *weighted
commutator*, not an entry.  The column entry itself is now computed in
`BookProof.YangMillsQuarticEntry` at every quartic row — the momentum half and the off-pair
magnetic components vanish there, and the remaining eight-colour sum is a closed form
(`ymHermCol_entry_quartic`) — but the commutator entry also carries the weight difference between
the row and the column, so one non-zero coefficient is a necessary ingredient, not a sufficient
one.
The entry of `(B_{ia})²` itself is computed exactly in `BookProof.YangMillsQuarticEntry`: at the
quartic row it is *exactly* the coefficient found here times the Hermite weight
(`magPoly_sq_entry_eq_coeff_mul_weight` — every other monomial of the square has zero weight by
orthogonality).  See the boundary notes there and in
`BookProof.Toolbox.ChapterFockWeightedGateSharpness`.
-/

namespace BookProof.YangMillsQuartic

open MvPolynomial BookProof.YangMillsHermite

noncomputable section

/-! ## Index bookkeeping -/

theorem idxA_eq_iff {j j' : Fin 3} {b b' : Fin 8} :
    idxA j b = idxA j' b' ↔ (j = j' ∧ b = b') := by
  constructor
  · intro h
    have hinj := idxA_injective (a₁ := (j, b)) (a₂ := (j', b')) h
    exact ⟨congrArg Prod.fst hinj, congrArg Prod.snd hinj⟩
  · rintro ⟨rfl, rfl⟩
    rfl

theorem idxA_ne_idxD (j : Fin 3) (b : Fin 8) (j' k : Fin 3) (a : Fin 8) :
    idxA j b ≠ idxD j' k a := by
  intro h
  have hv := congrArg Fin.val h
  simp only [idxA, idxD] at hv
  have h1 := j.isLt
  have h2 := b.isLt
  have h3 := j'.isLt
  have h4 := k.isLt
  have h5 := a.isLt
  omega

/-- A monomial that contains the variable `d` does not contribute to a multi-index with
`m d = 0`. -/
theorem coeff_X_mul_eq_zero (m : Fin 99 →₀ ℕ) (d : Fin 99) (p : MvPolynomial (Fin 99) ℂ)
    (hd : m d = 0) : coeff m (X d * p) = 0 := by
  rw [show (X d : MvPolynomial (Fin 99) ℂ) = monomial (Finsupp.single d 1) 1 from by
    rw [← pow_one (X d), X_pow_eq_monomial], coeff_monomial_mul']
  rw [if_neg]
  intro hle
  have h1 : 1 ≤ m d := Finsupp.single_le_iff.mp hle
  omega

/-! ## The magnetic field split by order -/

/-- The quadratic part of the magnetic component `(j,k)`. -/
def magQuad (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) (j k : Fin 3) (a : Fin 8) :
    MvPolynomial (Fin 99) ℂ :=
  ∑ b : Fin 8, ∑ c : Fin 8, ((fabc a b c : ℝ) : ℂ) • (X (idxA j b) * X (idxA k c))

/-- The quadratic magnetic polynomial is additive in the structure constants. -/
theorem magQuad_add (f g : Fin 8 → Fin 8 → Fin 8 → ℝ) (j k : Fin 3) (a : Fin 8) :
    magQuad (f + g) j k a = magQuad f j k a + magQuad g j k a := by
  simp [magQuad, Pi.add_apply, add_smul, Finset.sum_add_distrib]

/-- The quadratic magnetic polynomial is odd in the structure constants. -/
theorem magQuad_neg (f : Fin 8 → Fin 8 → Fin 8 → ℝ) (j k : Fin 3) (a : Fin 8) :
    magQuad (-f) j k a = -magQuad f j k a := by
  simp [magQuad, Pi.neg_apply]

theorem magPoly_eq_sum (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) (i : Fin 3) (a : Fin 8) :
    magPoly fabc i a
      = ∑ j : Fin 3, ∑ k : Fin 3, ((levi i j k : ℝ) : ℂ) •
          (X (idxD j k a) + magQuad fabc j k a) := rfl

/-- **At `i = 1` the Levi-Civita symbol leaves two terms.** -/
theorem magPoly_one (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) (a : Fin 8) :
    magPoly fabc 1 a
      = (X (idxD 2 0 a) + magQuad fabc 2 0 a) - (X (idxD 0 2 a) + magQuad fabc 0 2 a) := by
  rw [magPoly_eq_sum]
  simp only [Fin.sum_univ_three]
  norm_num [levi]
  ring

/-! ## The monomial and its index matching -/

/-- The degree-four monomial `x²_{A(j,b)} x²_{A(k,c)}`. -/
def twoTwoAt (j k : Fin 3) (b c : Fin 8) : Fin 99 →₀ ℕ :=
  Finsupp.single (idxA j b) 1 + Finsupp.single (idxA k c) 1
    + (Finsupp.single (idxA j b) 1 + Finsupp.single (idxA k c) 1)

/-- At the two coordinates the square of one magnetic component uses. -/
def twoTwo (b c : Fin 8) : Fin 99 →₀ ℕ := twoTwoAt 0 2 b c

theorem twoTwo_def (b c : Fin 8) : twoTwo b c = twoTwoAt 0 2 b c := rfl

theorem twoTwoAt_idxD (j' k' : Fin 3) (b c : Fin 8) (j k : Fin 3) (a : Fin 8) :
    (twoTwoAt j' k' b c) (idxD j k a) = 0 := by
  rw [twoTwoAt]
  simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply]
  have h1 : idxA j' b ≠ idxD j k a := idxA_ne_idxD j' b j k a
  have h2 : idxA k' c ≠ idxD j k a := idxA_ne_idxD k' c j k a
  rw [if_neg h1, if_neg h2]
  norm_num

/-- Swapping the two spatial slots swaps the two colours with them. -/
theorem twoTwoAt_swap (j k : Fin 3) (b c : Fin 8) :
    twoTwoAt j k b c = twoTwoAt k j c b := by
  rw [twoTwoAt, twoTwoAt,
    add_comm (Finsupp.single (idxA k c) 1) (Finsupp.single (idxA j b) 1)]


/-- The four `idxA` factors of a degree-four monomial determine the colours. -/
theorem eq_mono_iff {j k : Fin 3} (hjk : j ≠ k) {b₀ c₀ b c b' c' : Fin 8} :
    (Finsupp.single (idxA j b) 1 + Finsupp.single (idxA k c) 1
        + (Finsupp.single (idxA j b') 1 + Finsupp.single (idxA k c') 1)
      = twoTwoAt j k b₀ c₀)
    ↔ (b = b₀ ∧ c = c₀ ∧ b' = b₀ ∧ c' = c₀) := by
  have hkj : ¬(k = j) := fun h => hjk h.symm
  change (Finsupp.single (idxA j b) 1 + Finsupp.single (idxA k c) 1
        + (Finsupp.single (idxA j b') 1 + Finsupp.single (idxA k c') 1)
      = Finsupp.single (idxA j b₀) 1 + Finsupp.single (idxA k c₀) 1
        + (Finsupp.single (idxA j b₀) 1 + Finsupp.single (idxA k c₀) 1))
    ↔ (b = b₀ ∧ c = c₀ ∧ b' = b₀ ∧ c' = c₀)
  constructor
  · intro h
    have h1 := congrArg (fun v : Fin 99 →₀ ℕ => v (idxA j b₀)) h
    have h2 := congrArg (fun v : Fin 99 →₀ ℕ => v (idxA k c₀)) h
    simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply, idxA_eq_iff, hkj,
      false_and, if_false, add_zero, if_true] at h1 h2
    split_ifs at h1 h2 <;> omega
  · rintro ⟨rfl, rfl, rfl, rfl⟩
    rfl

/-- The cross product `Q_{jk}Q_{kj}` matches the same monomial with the colours swapped. -/
theorem eq_cross_iff {j k : Fin 3} (hjk : j ≠ k) {b₀ c₀ b c b' c' : Fin 8} :
    (Finsupp.single (idxA j b) 1 + Finsupp.single (idxA k c) 1
        + (Finsupp.single (idxA k b') 1 + Finsupp.single (idxA j c') 1)
      = twoTwoAt j k b₀ c₀)
    ↔ (b = b₀ ∧ c = c₀ ∧ b' = c₀ ∧ c' = b₀) := by
  have hkj : ¬((k : Fin 3) = j) := fun h => hjk h.symm
  change (Finsupp.single (idxA j b) 1 + Finsupp.single (idxA k c) 1
        + (Finsupp.single (idxA k b') 1 + Finsupp.single (idxA j c') 1)
      = Finsupp.single (idxA j b₀) 1 + Finsupp.single (idxA k c₀) 1
        + (Finsupp.single (idxA j b₀) 1 + Finsupp.single (idxA k c₀) 1))
    ↔ (b = b₀ ∧ c = c₀ ∧ b' = c₀ ∧ c' = b₀)
  constructor
  · intro h
    have h1 := congrArg (fun v : Fin 99 →₀ ℕ => v (idxA k c₀)) h
    have h2 := congrArg (fun v : Fin 99 →₀ ℕ => v (idxA j b₀)) h
    simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply, idxA_eq_iff, hjk, hkj,
      false_and, if_false, add_zero, if_true] at h1 h2
    split_ifs at h1 h2 <;> omega
  · rintro ⟨rfl, rfl, rfl, rfl⟩
    simp only [add_comm (Finsupp.single _ 1) (Finsupp.single _ 1)]

/-! ## The coefficient computations -/

theorem coeff_X_four {ι : Type} [DecidableEq ι] (i j k l : ι) (m : ι →₀ ℕ) :
    coeff m ((X i * X j) * (X k * X l) : MvPolynomial ι ℂ)
      = if ((Finsupp.single i 1 + Finsupp.single j 1)
          + (Finsupp.single k 1 + Finsupp.single l 1) = m) then 1 else 0 := by
  rw [show (X i : MvPolynomial ι ℂ) = monomial (Finsupp.single i 1) 1 from by
      rw [← pow_one (X i), X_pow_eq_monomial],
    show (X j : MvPolynomial ι ℂ) = monomial (Finsupp.single j 1) 1 from by
      rw [← pow_one (X j), X_pow_eq_monomial],
    show (X k : MvPolynomial ι ℂ) = monomial (Finsupp.single k 1) 1 from by
      rw [← pow_one (X k), X_pow_eq_monomial],
    show (X l : MvPolynomial ι ℂ) = monomial (Finsupp.single l 1) 1 from by
      rw [← pow_one (X l), X_pow_eq_monomial],
    monomial_mul, monomial_mul, monomial_mul, coeff_monomial]
  by_cases h : ((Finsupp.single i 1 + Finsupp.single j 1)
      + (Finsupp.single k 1 + Finsupp.single l 1)) = m <;> simp [h]

/-- The diagonal coefficient: squaring one magnetic component puts `f_{abc}²` on
`2x_{A(j,b)} + 2x_{A(k,c)}`. -/
theorem coeff_magQuad_sq (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) (a : Fin 8) {j k : Fin 3}
    (hjk : j ≠ k) (b₀ c₀ : Fin 8) :
    coeff (twoTwoAt j k b₀ c₀) ((magQuad fabc j k a) ^ 2)
      = ((fabc a b₀ c₀ : ℝ) : ℂ) ^ 2 := by
  rw [magQuad, sq,
    ← Finset.sum_product (f := fun x : Fin 8 × Fin 8 => ((fabc a x.1 x.2 : ℝ) : ℂ) •
      (X (idxA j x.1) * X (idxA k x.2))),
    Finset.univ_product_univ, Finset.sum_mul_sum]
  simp only [coeff_sum]
  rw [Finset.sum_eq_single (b₀, c₀)]
  · rw [Finset.sum_eq_single (b₀, c₀)]
    · rw [smul_mul_smul, coeff_smul, smul_eq_mul, coeff_X_four,
        if_pos (show ((Finsupp.single (idxA j b₀) 1 + Finsupp.single (idxA k c₀) 1)
            + (Finsupp.single (idxA j b₀) 1 + Finsupp.single (idxA k c₀) 1))
            = twoTwoAt j k b₀ c₀ from by rw [twoTwoAt]), mul_one]
      push_cast
      ring
    · intro y _ hy
      rw [smul_mul_smul, coeff_smul, smul_eq_mul, coeff_X_four, if_neg, mul_zero]
      intro hcon
      exact hy (Prod.ext (eq_mono_iff hjk |>.mp hcon).2.2.1
        (eq_mono_iff hjk |>.mp hcon).2.2.2)
    · intro h
      exact absurd (Finset.mem_univ _) h
  · intro x _ hx
    rw [Finset.sum_eq_zero]
    intro y _
    rw [smul_mul_smul, coeff_smul, smul_eq_mul, coeff_X_four, if_neg, mul_zero]
    intro hcon
    exact hx (Prod.ext (eq_mono_iff hjk |>.mp hcon).1 (eq_mono_iff hjk |>.mp hcon).2.1)
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- The cross coefficient: `Q_{jk}Q_{kj}` puts `f_{ab₀c₀}f_{ac₀b₀}` on the same monomial. -/
theorem coeff_magQuad_cross (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) (a : Fin 8) {j k : Fin 3}
    (hjk : j ≠ k) (b₀ c₀ : Fin 8) :
    coeff (twoTwoAt j k b₀ c₀) (magQuad fabc j k a * magQuad fabc k j a)
      = ((fabc a b₀ c₀ : ℝ) : ℂ) * ((fabc a c₀ b₀ : ℝ) : ℂ) := by
  rw [magQuad, magQuad, ← Finset.sum_product (f := fun x : Fin 8 × Fin 8 =>
      ((fabc a x.1 x.2 : ℝ) : ℂ) • (X (idxA j x.1) * X (idxA k x.2))),
    ← Finset.sum_product (f := fun x : Fin 8 × Fin 8 =>
      ((fabc a x.1 x.2 : ℝ) : ℂ) • (X (idxA k x.1) * X (idxA j x.2))),
    Finset.sum_mul_sum]
  simp only [Finset.univ_product_univ, coeff_sum]
  rw [Finset.sum_eq_single (b₀, c₀)]
  · rw [Finset.sum_eq_single (c₀, b₀)]
    · rw [smul_mul_smul, coeff_smul, smul_eq_mul, coeff_X_four,
        if_pos (by simp only [twoTwoAt, add_comm (Finsupp.single _ 1)
          (Finsupp.single _ 1)]), mul_one]
    · intro y _ hy
      rw [smul_mul_smul, coeff_smul, smul_eq_mul, coeff_X_four, if_neg, mul_zero]
      intro hcon
      exact hy (Prod.ext (eq_cross_iff hjk |>.mp hcon).2.2.1
        (eq_cross_iff hjk |>.mp hcon).2.2.2)
    · intro h
      exact absurd (Finset.mem_univ _) h
  · intro x _ hx
    rw [Finset.sum_eq_zero]
    intro y _
    rw [smul_mul_smul, coeff_smul, smul_eq_mul, coeff_X_four, if_neg, mul_zero]
    intro hcon
    exact hx (Prod.ext (eq_cross_iff hjk |>.mp hcon).1 (eq_cross_iff hjk |>.mp hcon).2.1)
  · intro h
    exact absurd (Finset.mem_univ _) h

/-! ## The linear part drops out, and the assembly -/

theorem coeff_mul_X_eq_zero (m : Fin 99 →₀ ℕ) (d : Fin 99) (p : MvPolynomial (Fin 99) ℂ)
    (hd : m d = 0) : coeff m (p * X d) = 0 := by
  rw [mul_comm p (X d)]
  exact coeff_X_mul_eq_zero m d p hd

theorem coeff_mul_lin_zero (m : Fin 99 →₀ ℕ) {d₁ d₂ : Fin 99} (h₁ : m d₁ = 0) (h₂ : m d₂ = 0)
    (q : MvPolynomial (Fin 99) ℂ) : coeff m (q * (X d₁ - X d₂)) = 0 := by
  rw [mul_sub, coeff_sub, coeff_mul_X_eq_zero m d₁ q h₁, coeff_mul_X_eq_zero m d₂ q h₂, sub_zero]

theorem coeff_lin_mul_zero (m : Fin 99 →₀ ℕ) {d₁ d₂ : Fin 99} (h₁ : m d₁ = 0)
    (h₂ : m d₂ = 0) (q : MvPolynomial (Fin 99) ℂ) : coeff m ((X d₁ - X d₂) * q) = 0 := by
  rw [sub_mul, coeff_sub, coeff_X_mul_eq_zero m d₁ q h₁, coeff_X_mul_eq_zero m d₂ q h₂, sub_zero]

theorem coeff_lin_sq_zero (m : Fin 99 →₀ ℕ) {d₁ d₂ : Fin 99} (h₁ : m d₁ = 0) (h₂ : m d₂ = 0) :
    coeff m ((X d₁ - X d₂) ^ 2 : MvPolynomial (Fin 99) ℂ) = 0 := by
  rw [pow_two, mul_sub, coeff_sub, coeff_lin_mul_zero m h₁ h₂ (X d₁),
    coeff_lin_mul_zero m h₁ h₂ (X d₂), sub_zero]

/-- The diagonal coefficient of the *swapped* component `Q_{kj}²`, at the same monomial. -/
theorem coeff_magQuad_sq_swap (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) (a : Fin 8) {j k : Fin 3}
    (hjk : j ≠ k) (b₀ c₀ : Fin 8) :
    coeff (twoTwoAt j k b₀ c₀) ((magQuad fabc k j a) ^ 2)
      = ((fabc a c₀ b₀ : ℝ) : ℂ) ^ 2 := by
  rw [twoTwoAt_swap j k b₀ c₀]
  exact coeff_magQuad_sq fabc a (j := k) (k := j) (fun h => hjk h.symm) c₀ b₀

/-- **The coefficient of a squared pair of magnetic components**: for any ordered pair of distinct
spatial slots `(j, k)`, the square of `(Q_{jk} + L_{jk}) - (Q_{kj} + L_{kj})` has coefficient
`(f_{ab₀c₀} - f_{ac₀b₀})²` at `2x_{A(j,b₀)} + 2x_{A(k,c₀)}`. -/
theorem coeff_sq_two_terms (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) (a : Fin 8) {j k : Fin 3}
    (hjk : j ≠ k) (b₀ c₀ : Fin 8) :
    coeff (twoTwoAt j k b₀ c₀)
        (((magQuad fabc j k a - magQuad fabc k j a)
          + (X (idxD j k a) - X (idxD k j a))) ^ 2)
      = (((fabc a b₀ c₀ : ℝ) : ℂ) - ((fabc a c₀ b₀ : ℝ) : ℂ)) ^ 2 := by
  have h₁ : (twoTwoAt j k b₀ c₀) (idxD j k a) = 0 := twoTwoAt_idxD j k b₀ c₀ j k a
  have h₂ : (twoTwoAt j k b₀ c₀) (idxD k j a) = 0 := twoTwoAt_idxD j k b₀ c₀ k j a
  have hAL : coeff (twoTwoAt j k b₀ c₀) (((2 : MvPolynomial (Fin 99) ℂ)
      * (magQuad fabc j k a - magQuad fabc k j a))
      * (X (idxD j k a) - X (idxD k j a))) = 0 := by
    rw [two_mul, add_mul, coeff_add, coeff_mul_lin_zero (twoTwoAt j k b₀ c₀) h₁ h₂, add_zero]
  have hcross : coeff (twoTwoAt j k b₀ c₀)
      ((magQuad fabc j k a - magQuad fabc k j a) ^ 2)
      = ((fabc a c₀ b₀ : ℝ) : ℂ) ^ 2 - (((fabc a c₀ b₀ : ℝ) : ℂ)
          * ((fabc a b₀ c₀ : ℝ) : ℂ) + ((fabc a c₀ b₀ : ℝ) : ℂ)
            * ((fabc a b₀ c₀ : ℝ) : ℂ)) + ((fabc a b₀ c₀ : ℝ) : ℂ) ^ 2 := by
    have h2 : ((2 : MvPolynomial (Fin 99) ℂ) * magQuad fabc j k a * magQuad fabc k j a)
        = magQuad fabc j k a * magQuad fabc k j a
          + magQuad fabc j k a * magQuad fabc k j a := by
      rw [two_mul, add_mul]
    rw [sub_sq, h2, coeff_add, coeff_sub, coeff_add, coeff_magQuad_sq_swap fabc a hjk b₀ c₀,
      coeff_magQuad_cross fabc a hjk b₀ c₀, coeff_magQuad_sq fabc a hjk b₀ c₀]
    ring
  rw [add_sq, coeff_add, coeff_add, hAL,
    coeff_lin_sq_zero (twoTwoAt j k b₀ c₀) h₁ h₂, hcross]
  ring

/-- **At `i = 0` the Levi-Civita symbol leaves the slots `(1, 2)`.** -/
theorem magPoly_zero (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) (a : Fin 8) :
    magPoly fabc 0 a
      = (X (idxD 1 2 a) + magQuad fabc 1 2 a) - (X (idxD 2 1 a) + magQuad fabc 2 1 a) := by
  rw [magPoly_eq_sum]
  simp only [Fin.sum_univ_three]
  norm_num [levi]
  ring

/-- **At `i = 2` the Levi-Civita symbol leaves the slots `(0, 1)`.** -/
theorem magPoly_two (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) (a : Fin 8) :
    magPoly fabc 2 a
      = (X (idxD 0 1 a) + magQuad fabc 0 1 a) - (X (idxD 1 0 a) + magQuad fabc 1 0 a) := by
  rw [magPoly_eq_sum]
  simp only [Fin.sum_univ_three]
  norm_num [levi]
  ring

/-- **The quartic coefficient of the squared magnetic field**: at
`2x_{A(0,b)} + 2x_{A(2,c)}` the square of `B_{1a}` has coefficient `(f_{abc} - f_{acb})²`. -/
theorem coeff_magPoly_sq_one (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) (a : Fin 8) (b₀ c₀ : Fin 8) :
    coeff (twoTwo b₀ c₀) ((magPoly fabc 1 a) ^ 2)
      = (((fabc a b₀ c₀ : ℝ) : ℂ) - ((fabc a c₀ b₀ : ℝ) : ℂ)) ^ 2 := by
  have hp : magPoly fabc 1 a
      = (magQuad fabc 2 0 a - magQuad fabc 0 2 a)
        + (X (idxD 2 0 a) - X (idxD 0 2 a)) := by
    rw [magPoly_one]
    ring
  rw [hp, twoTwo_def]
  have h := coeff_sq_two_terms fabc a (j := 2) (k := 0) (by decide) c₀ b₀
  rw [twoTwoAt_swap 2 0 c₀ b₀] at h
  rw [h]
  ring

/-- **The `i = 0` component**: at `2x_{A(1,b)} + 2x_{A(2,c)}` the square of `B_{0a}` has
coefficient `(f_{abc} - f_{acb})²`. -/
theorem coeff_magPoly_sq_zero (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) (a : Fin 8) (b₀ c₀ : Fin 8) :
    coeff (twoTwoAt 1 2 b₀ c₀) ((magPoly fabc 0 a) ^ 2)
      = (((fabc a b₀ c₀ : ℝ) : ℂ) - ((fabc a c₀ b₀ : ℝ) : ℂ)) ^ 2 := by
  have hp : magPoly fabc 0 a
      = (magQuad fabc 1 2 a - magQuad fabc 2 1 a)
        + (X (idxD 1 2 a) - X (idxD 2 1 a)) := by
    rw [magPoly_zero]
    ring
  rw [hp]
  exact coeff_sq_two_terms fabc a (j := 1) (k := 2) (by decide) b₀ c₀

/-- **The `i = 2` component**: at `2x_{A(0,b)} + 2x_{A(1,c)}` the square of `B_{2a}` has
coefficient `(f_{abc} - f_{acb})²`. -/
theorem coeff_magPoly_sq_two (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) (a : Fin 8) (b₀ c₀ : Fin 8) :
    coeff (twoTwoAt 0 1 b₀ c₀) ((magPoly fabc 2 a) ^ 2)
      = (((fabc a b₀ c₀ : ℝ) : ℂ) - ((fabc a c₀ b₀ : ℝ) : ℂ)) ^ 2 := by
  have hp : magPoly fabc 2 a
      = (magQuad fabc 0 1 a - magQuad fabc 1 0 a)
        + (X (idxD 0 1 a) - X (idxD 1 0 a)) := by
    rw [magPoly_two]
    ring
  rw [hp]
  exact coeff_sq_two_terms fabc a (j := 0) (k := 1) (by decide) b₀ c₀

/-- The square of the antisymmetric combination `f_{ab₀c₀} - f_{ac₀b₀}` is non-zero once the two
structure constants differ. -/
theorem squareCoeff_ne_zero (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) (a b₀ c₀ : Fin 8)
    (h : fabc a b₀ c₀ ≠ fabc a c₀ b₀) :
    (((fabc a b₀ c₀ : ℝ) : ℂ) - ((fabc a c₀ b₀ : ℝ) : ℂ)) ^ 2 ≠ 0 := by
  have hne : ((fabc a b₀ c₀ : ℝ) : ℂ) ≠ ((fabc a c₀ b₀ : ℝ) : ℂ) := by
    intro hc
    exact h (by exact_mod_cast hc)
  exact pow_ne_zero 2 (sub_ne_zero.mpr hne)

/-- **A non-zero quartic coefficient.**  If the structure constants are not symmetric in their
last two colour indices at some entry, then the square of the magnetic component `B_{1a}` has a
non-zero quartic coefficient. -/
theorem exists_quartic_coeff (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) (a : Fin 8) {b₀ c₀ : Fin 8}
    (h : fabc a b₀ c₀ ≠ fabc a c₀ b₀) :
    ∃ m : Fin 99 →₀ ℕ, coeff m ((magPoly fabc 1 a) ^ 2) ≠ 0 := by
  refine ⟨twoTwo b₀ c₀, ?_⟩
  rw [coeff_magPoly_sq_one]
  exact squareCoeff_ne_zero fabc a b₀ c₀ h

/-- The same conclusion for the `i = 0` component. -/
theorem exists_quartic_coeff_zero (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) (a : Fin 8) {b₀ c₀ : Fin 8}
    (h : fabc a b₀ c₀ ≠ fabc a c₀ b₀) :
    ∃ m : Fin 99 →₀ ℕ, coeff m ((magPoly fabc 0 a) ^ 2) ≠ 0 := by
  refine ⟨twoTwoAt 1 2 b₀ c₀, ?_⟩
  rw [coeff_magPoly_sq_zero]
  exact squareCoeff_ne_zero fabc a b₀ c₀ h

/-- The same conclusion for the `i = 2` component. -/
theorem exists_quartic_coeff_two (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) (a : Fin 8) {b₀ c₀ : Fin 8}
    (h : fabc a b₀ c₀ ≠ fabc a c₀ b₀) :
    ∃ m : Fin 99 →₀ ℕ, coeff m ((magPoly fabc 2 a) ^ 2) ≠ 0 := by
  refine ⟨twoTwoAt 0 1 b₀ c₀, ?_⟩
  rw [coeff_magPoly_sq_two]
  exact squareCoeff_ne_zero fabc a b₀ c₀ h

end

end BookProof.YangMillsQuartic
