import Mathlib
import BookProof.Toolbox.ChapterHermiteMvEntries
import BookProof.Qym.ChapterYangMillsHermite

/-!
# The matrix element of a polynomial in the product Hermite basis

`BookProof.Toolbox.ChapterHermiteMvEntries` computes the entry of a *single monomial*,
`⟨ψ_{β+m}, x^m ψ_β⟩`, as a product of one-dimensional entries.  A magnetic component is not a
single monomial, however: it is a sum of them, and its square is a sum of many.  What the
commutator gate reads is the matrix element of the whole polynomial, so this module sums the
monomial entries against the coefficients.

## Contents

* `prod_X_pow_eq_prod_support`, `monomial_eq_smul_prod_X_pow` — the monomial
  `x^m = ∏ⱼ xⱼ^{mⱼ}` as a scalar times a product of coordinate powers;
* `inner_monomial_mul` — the entry of one monomial, `coeff · (∏ⱼ ⟨He, x^{mⱼ}He⟩ / norms)`;
* **`inner_mulOp_hermiteMv_eq_sum`** — the entry of an arbitrary polynomial `P` is the sum of
  those monomial entries against `coeff m P`.  No hypothesis, no approximation: this *is* the
  matrix element.

The formula is stated for the normalized right vector `ψ_β` and a general left vector `ψ_α`, so
it applies at every multi-index, not only at `α = β + m`.
-/

namespace BookProof.HermiteMvMatrixElement

open MvPolynomial BookProof.HermiteCore BookProof.HermiteProductCore
open BookProof.HermiteProductBasis
open BookProof.HermiteMvEntries BookProof.YangMillsHermite

noncomputable section

variable {d : ℕ}

/-! ## Monomials as products of coordinate powers -/

/-- A product over all coordinates is a product over the support of the exponent. -/
theorem prod_X_pow_eq_prod_support (m : Fin d →₀ ℕ) :
    (∏ j, (X j : MvPolynomial (Fin d) ℂ) ^ (m j))
      = ∏ j ∈ m.support, (X j : MvPolynomial (Fin d) ℂ) ^ (m j) :=
  (Finset.prod_subset (Finset.subset_univ m.support) fun x _ hx => by
    rw [Finsupp.notMem_support_iff.mp hx, pow_zero]).symm

/-- The monomial `x^m` is the product of the coordinate powers. -/
theorem monomial_eq_prod_X_pow (m : Fin d →₀ ℕ) :
    (monomial m (1 : ℂ) : MvPolynomial (Fin d) ℂ)
      = ∏ j, (X j : MvPolynomial (Fin d) ℂ) ^ (m j) := by
  rw [prod_X_pow_eq_prod_support, MvPolynomial.prod_X_pow_eq_monomial]

/-- A monomial is its coefficient times the product of the coordinate powers. -/
theorem monomial_eq_smul_prod_X_pow (c : ℂ) (m : Fin d →₀ ℕ) :
    (monomial m c : MvPolynomial (Fin d) ℂ)
      = c • ∏ j, (X j : MvPolynomial (Fin d) ℂ) ^ (m j) := by
  rw [← monomial_eq_prod_X_pow, smul_eq_C_mul, C_mul_monomial, mul_one]

/-! ## The entry of a single monomial -/

theorem pgLp_smul (c : ℂ) (P : MvPolynomial (Fin d) ℂ) : pgLp (c • P) = c • pgLp P := by
  rw [← HermiteProductCore.pgMap_apply, map_smul, HermiteProductCore.pgMap_apply]

theorem pgLp_add (P Q : MvPolynomial (Fin d) ℂ) : pgLp (P + Q) = pgLp P + pgLp Q := by
  rw [← HermiteProductCore.pgMap_apply, map_add, HermiteProductCore.pgMap_apply,
    HermiteProductCore.pgMap_apply]

theorem pgLp_sum {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial (Fin d) ℂ) :
    pgLp (∑ i ∈ s, f i) = ∑ i ∈ s, pgLp (f i) := by
  rw [← HermiteProductCore.pgMap_apply, map_sum]
  rfl

/-- A scalar inside the normalized factor is a scalar outside the entry. -/
theorem inner_smul_norm_smul (c : ℂ) (P : MvPolynomial (Fin d) ℂ) (a b : Fin d →₀ ℕ) :
    inner ℂ (hermiteMvLp a) (((hermiteMvNorm b : ℝ) : ℂ)⁻¹ • pgLp (c • P))
      = c * inner ℂ (hermiteMvLp a) (((hermiteMvNorm b : ℝ) : ℂ)⁻¹ • pgLp P) := by
  rw [pgLp_smul, smul_smul, inner_smul_right, inner_smul_right]
  ring

/-- **The entry of one monomial**: multiplying `ψ_β` by `c x^m` and pairing with `ψ_α` gives the
coefficient times the product of the one-dimensional entries. -/
theorem inner_monomial_mul (c : ℂ) (m a b : Fin d →₀ ℕ) :
    inner ℂ (hermiteMvLp a)
        (((hermiteMvNorm b : ℝ) : ℂ)⁻¹ • pgLp (monomial m c * hermiteMv b))
      = c * ((∏ j, gint (hermiteR (a j) * (Polynomial.X ^ (m j) * hermiteR (b j)))
          / (hermiteNorm (a j) * hermiteNorm (b j)) : ℝ) : ℂ) := by
  rw [monomial_eq_smul_prod_X_pow, smul_mul_assoc, inner_smul_norm_smul,
    entry_hermiteMvLp_prod]

/-! ## The entry of a polynomial -/

/-- **The matrix element of a polynomial**: in the product Hermite basis the entry of
multiplication by `P` is the sum of the monomial entries against the coefficients of `P`. -/
theorem inner_mulOp_hermiteMv_eq_sum (P : MvPolynomial (Fin d) ℂ) (a b : Fin d →₀ ℕ) :
    inner ℂ (hermiteMvLp a)
        (((hermiteMvNorm b : ℝ) : ℂ)⁻¹ • pgLp (mulOp P (hermiteMv b)))
      = ∑ m ∈ P.support, coeff m P *
          ((∏ j, gint (hermiteR (a j) * (Polynomial.X ^ (m j) * hermiteR (b j)))
            / (hermiteNorm (a j) * hermiteNorm (b j)) : ℝ) : ℂ) := by
  classical
  rw [mulOp_apply]
  conv_lhs => rw [MvPolynomial.as_sum P, Finset.sum_mul, pgLp_sum, Finset.smul_sum]
  rw [inner_sum]
  exact Finset.sum_congr rfl fun m _ => inner_monomial_mul (coeff m P) m a b

end

end BookProof.HermiteMvMatrixElement
