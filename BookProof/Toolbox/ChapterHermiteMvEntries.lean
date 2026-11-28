import Mathlib
import BookProof.Toolbox.ChapterHermiteProductBasis
import BookProof.Toolbox.ChapterHermiteQuarticEntry

/-!
# The `d`-dimensional Hermite entries of a monomial, by Fubini

`BookProof.Toolbox.ChapterHermiteQuarticEntry` computes the one-dimensional normalized entries
`⟨ψ_{n+4}, x⁴ ψ_n⟩ = √((n+1)(n+2)(n+3)(n+4))` and `⟨ψ_{n+2}, x² ψ_n⟩ = √((n+1)(n+2))` in the
Gaussian-weighted inner product.  The Yang–Mills operators act on `L²(ℝ⁹⁹)` and need the
`d`-dimensional analogues `⟨ψ_{β+4eᵢ}, xᵢ⁴ ψ_β⟩` and `⟨ψ_{β+2e_p+2e_q}, x_p²x_q² ψ_β⟩` in the
product basis.  They are *not* new integrals: the product Hermite function is a product of
one-dimensional ones and the Gaussian weight is a product of one-dimensional weights, so Fubini
splits the entry into a product over the coordinates.

## Contents

* `eval_hermiteMv_mul_prod_X_pow` — the integrand of `ψ_α · x^m · ψ_β` is a product over the
  coordinates of the one-dimensional integrands;
* `integral_hermiteMv_mul_prod_X_pow`, `gaussInt_hermiteMv_mul_prod_X_pow` — **Fubini**: the
  entry of `∏ⱼ xⱼ^{mⱼ}` is the product of the one-dimensional Gaussian integrals
  `gint (He_{aⱼ} · x^{mⱼ} · He_{bⱼ})`;
* `inner_pgLp_hermiteMv_mul_prod_X_pow`, `entry_hermiteMvLp` — the same statement for the `L²`
  inner product, and for the normalized basis `ψ_α`;
* `entry_four_pow` — `⟨ψ_{β+4eᵢ}, xᵢ⁴ ψ_β⟩ = √((βᵢ+1)(βᵢ+2)(βᵢ+3)(βᵢ+4))`;
* `entry_two_two` — for `p ≠ q`,
  `⟨ψ_{β+2e_p+2e_q}, x_p²x_q² ψ_β⟩ = √((β_p+1)(β_p+2)) · √((β_q+1)(β_q+2))`.

The last two are exactly the one-dimensional entries of `ChapterHermiteQuarticEntry`, so no
four-fold Gaussian moment is recomputed here: only the factorization.
-/

namespace BookProof.HermiteMvEntries

open MeasureTheory MvPolynomial BookProof.HermiteCore BookProof.HermiteProductCore
open BookProof.HermiteProductBasis BookProof.HermiteQuartic

noncomputable section

variable {d : ℕ}

/-! ## Fubini for the entries of a monomial -/

/-- **The pointwise factorization.**  The integrand of the `d`-dimensional Gaussian integral of
`ψ_α · x^m · ψ_β` is the product over the coordinates of the one-dimensional integrands. -/
theorem eval_hermiteMv_mul_prod_X_pow (m : Fin d →₀ ℕ) (a b : Fin d →₀ ℕ) (x : Vd d) :
    MvPolynomial.eval (fun i => ((x i : ℝ) : ℂ))
        (hermiteMv a * ((∏ j, X j ^ (m j)) * hermiteMv b)) * (gaussWD x : ℂ)
      = ∏ j, (((hermiteR (a j)).eval (x j) * (x j) ^ (m j) * (hermiteR (b j)).eval (x j)
          * Real.exp (-(x j) ^ 2 / 2) : ℝ) : ℂ) := by
  have hA : ∀ j : Fin d, MvPolynomial.eval (fun i => ((x i : ℝ) : ℂ)) (hermiteFactor j (a j))
      = (((hermiteR (a j)).eval (x j) : ℝ) : ℂ) := fun j => eval_hermiteFactor j (a j) x
  have hB : ∀ j : Fin d, MvPolynomial.eval (fun i => ((x i : ℝ) : ℂ)) (hermiteFactor j (b j))
      = (((hermiteR (b j)).eval (x j) : ℝ) : ℂ) := fun j => eval_hermiteFactor j (b j) x
  have hX : MvPolynomial.eval (fun i => ((x i : ℝ) : ℂ)) (∏ j, X j ^ (m j))
      = ∏ j, ((x j : ℝ) : ℂ) ^ (m j) := by
    rw [map_prod]
    exact Finset.prod_congr rfl fun j _ => by simp
  have hW : (gaussWD x : ℂ) = ∏ j, ((Real.exp (-(x j) ^ 2 / 2) : ℝ) : ℂ) := by
    rw [gaussWD_eq_prod, Complex.ofReal_prod]
  rw [hermiteMv, hermiteMv]
  simp only [map_mul, map_prod, hX, hW]
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [hA j, hB j]
  push_cast
  ring

/-- **Fubini for the entries of a monomial**: the `d`-dimensional Gaussian integral of
`ψ_α · x^m · ψ_β` factors into the one-dimensional integrals `gint (He_{aⱼ} x^{mⱼ} He_{bⱼ})`. -/
theorem integral_hermiteMv_mul_prod_X_pow (m : Fin d →₀ ℕ) (a b : Fin d →₀ ℕ) :
    ∫ x : Vd d, MvPolynomial.eval (fun i => ((x i : ℝ) : ℂ))
        (hermiteMv a * ((∏ j, X j ^ (m j)) * hermiteMv b)) * (gaussWD x : ℂ)
      = ((∏ j, gint (hermiteR (a j) * (Polynomial.X ^ (m j) * hermiteR (b j))) : ℝ) : ℂ) := by
  simp_rw [eval_hermiteMv_mul_prod_X_pow m a b]
  rw [integral_prod_coord (fun j t => (((hermiteR (a j)).eval t * t ^ (m j)
    * (hermiteR (b j)).eval t * Real.exp (-t ^ 2 / 2) : ℝ) : ℂ))]
  rw [Complex.ofReal_prod]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [gint, ← integral_complex_ofReal]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, gaussW]
  push_cast
  ring

/-- The `gaussInt` form of the Fubini identity. -/
theorem gaussInt_hermiteMv_mul_prod_X_pow (m : Fin d →₀ ℕ) (a b : Fin d →₀ ℕ) :
    gaussInt (hermiteMv a * ((∏ j, X j ^ (m j)) * hermiteMv b))
      = ((∏ j, gint (hermiteR (a j) * (Polynomial.X ^ (m j) * hermiteR (b j))) : ℝ) : ℂ) := by
  unfold gaussInt
  exact integral_hermiteMv_mul_prod_X_pow m a b

/-! ## The `L²` inner products -/

/-- The `L²` inner product form of the Fubini identity. -/
theorem inner_pgLp_hermiteMv_mul_prod_X_pow (m : Fin d →₀ ℕ) (a b : Fin d →₀ ℕ) :
    (inner ℂ (pgLp (hermiteMv a)) (pgLp ((∏ j, X j ^ (m j)) * hermiteMv b)) : ℂ)
      = ((∏ j, gint (hermiteR (a j) * (Polynomial.X ^ (m j) * hermiteR (b j))) : ℝ) : ℂ) := by
  have key : (∫ x : Vd d, (starRingEnd ℂ) (pgFun (hermiteMv a) x)
        * (pgLp ((∏ j, X j ^ (m j)) * hermiteMv b) : Vd d → ℂ) x)
      = ∫ x : Vd d, MvPolynomial.eval (fun i => ((x i : ℝ) : ℂ))
          (hermiteMv a * ((∏ j, X j ^ (m j)) * hermiteMv b)) * (gaussWD x : ℂ) := by
    refine integral_congr_ae ?_
    filter_upwards [pgLp_coeFn ((∏ j, X j ^ (m j)) * hermiteMv b)] with x hx
    rw [hx, pgFun_hermiteMv, Complex.conj_ofReal]
    have hpa : (((∏ j, hermiteFun (a j) (x j) : ℝ)) : ℂ)
        = MvPolynomial.eval (fun i => ((x i : ℝ) : ℂ)) (hermiteMv a) * (gaussD x : ℂ) := by
      rw [← pgFun_hermiteMv]
      rfl
    have hxw : (gaussWD x : ℂ) = (gaussD x : ℂ) * (gaussD x : ℂ) := by
      rw [gaussWD_eq_sq]
      push_cast
      ring
    rw [hpa, pgFun, hxw]
    simp only [map_mul, map_prod]
    ring
  rw [inner_pgLp, key]
  exact integral_hermiteMv_mul_prod_X_pow m a b

/-- **The normalized entry**: in the orthonormal basis `ψ_α`, the entry of the monomial `x^m` is
the product of the one-dimensional ones divided by the two norms. -/
theorem entry_hermiteMvLp (m : Fin d →₀ ℕ) (a b : Fin d →₀ ℕ) :
    inner ℂ (hermiteMvLp a)
        (((hermiteMvNorm b : ℝ) : ℂ)⁻¹ • pgLp ((∏ j, X j ^ (m j)) * hermiteMv b))
      = (((∏ j, gint (hermiteR (a j) * (Polynomial.X ^ (m j) * hermiteR (b j))))
          / (hermiteMvNorm a * hermiteMvNorm b) : ℝ) : ℂ) := by
  have hA : hermiteMvNorm a ≠ 0 := ne_of_gt (hermiteMvNorm_pos a)
  have hB : hermiteMvNorm b ≠ 0 := ne_of_gt (hermiteMvNorm_pos b)
  rw [hermiteMvLp, inner_smul_left, inner_smul_right, inner_pgLp_hermiteMv_mul_prod_X_pow]
  rw [map_inv₀, Complex.conj_ofReal, ← Complex.ofReal_inv, ← Complex.ofReal_inv,
    ← Complex.ofReal_mul, ← Complex.ofReal_mul]
  congr 1
  field_simp

/-! ## The entries the Yang–Mills quartic needs -/

/-- **The normalized entry in product form**: the entry of `x^m` is the product over the
coordinates of the one-dimensional normalized entries. -/
theorem entry_hermiteMvLp_prod (m : Fin d →₀ ℕ) (a b : Fin d →₀ ℕ) :
    inner ℂ (hermiteMvLp a)
        (((hermiteMvNorm b : ℝ) : ℂ)⁻¹ • pgLp ((∏ j, X j ^ (m j)) * hermiteMv b))
      = ((∏ j, gint (hermiteR (a j) * (Polynomial.X ^ (m j) * hermiteR (b j)))
          / (hermiteNorm (a j) * hermiteNorm (b j)) : ℝ) : ℂ) := by
  rw [entry_hermiteMvLp, hermiteMvNorm, hermiteMvNorm, ← Finset.prod_mul_distrib]
  congr 1
  rw [Finset.prod_div_distrib]

theorem prod_X_pow_single (i : Fin d) (k : ℕ) :
    (∏ j, (X j : MvPolynomial (Fin d) ℂ) ^ (Finsupp.single i k : Fin d →₀ ℕ) j) = X i ^ k := by
  classical
  rw [Finset.prod_eq_single (a := i) (f := fun j =>
    (X j : MvPolynomial (Fin d) ℂ) ^ ((Finsupp.single i k : Fin d →₀ ℕ) j))]
  · rw [Finsupp.single_eq_same]
  · intro j _ hj
    rw [show ((Finsupp.single i k : Fin d →₀ ℕ) j) = 0 by simp [Finsupp.single_eq_of_ne, hj],
      pow_zero]
  · intro h
    exact absurd (Finset.mem_univ i) h

/-- A coordinate that the monomial does not hit contributes the one-dimensional Hermite inner
product. -/
theorem gint_zero_pow (n m : ℕ) :
    gint (hermiteR n * (Polynomial.X ^ 0 * hermiteR m)) = hermiteInner n m := by
  rw [pow_zero, one_mul]
  rfl

/-- An untouched coordinate contributes the factor `1` to the product form of the entry. -/
theorem one_of_zero_pow {m : Fin d →₀ ℕ} {a b : Fin d →₀ ℕ}
    (hm : m j = 0) (ha : a j = b j) :
    gint (hermiteR (a j) * (Polynomial.X ^ (m j) * hermiteR (b j)))
      / (hermiteNorm (a j) * hermiteNorm (b j)) = 1 := by
  rw [ha, hm, gint_zero_pow, hermiteInner_eq, if_pos rfl, ← hermiteNorm_sq]
  exact div_self (mul_ne_zero (ne_of_gt (hermiteNorm_pos _)) (ne_of_gt (hermiteNorm_pos _)))

/-- `⟨ψ_{β+4eᵢ}, xᵢ⁴ ψ_β⟩ = √((βᵢ+1)(βᵢ+2)(βᵢ+3)(βᵢ+4))`: the coordinates other than `i`
contribute `1`, and the `i`-th coordinate contributes the one-dimensional quartic entry. -/
theorem entry_four_pow (i : Fin d) (b : Fin d →₀ ℕ) :
    inner ℂ (hermiteMvLp (b + 4 • Finsupp.single i 1))
        (((hermiteMvNorm b : ℝ) : ℂ)⁻¹ • pgLp (X i ^ 4 * hermiteMv b))
      = ((Real.sqrt (((b i : ℝ) + 1) * ((b i : ℝ) + 2) * ((b i : ℝ) + 3)
          * ((b i : ℝ) + 4)) : ℝ) : ℂ) := by
  have h4 : (4 • Finsupp.single i 1 : Fin d →₀ ℕ) = Finsupp.single i 4 :=
    Finsupp.smul_single_one i 4
  have hoff : ∀ j, j ≠ i →
      gint (hermiteR ((b + (Finsupp.single i 4 : Fin d →₀ ℕ)) j)
          * (Polynomial.X ^ ((Finsupp.single i 4 : Fin d →₀ ℕ) j) * hermiteR (b j)))
        / (hermiteNorm ((b + (Finsupp.single i 4 : Fin d →₀ ℕ)) j) * hermiteNorm (b j)) = 1 := by
    intro j hj
    refine one_of_zero_pow ?_ ?_
    · simp [Finsupp.single_eq_of_ne, hj]
    · rw [Finsupp.add_apply, show ((Finsupp.single i 4 : Fin d →₀ ℕ) j) = 0 by
        simp [Finsupp.single_eq_of_ne, hj], add_zero]
  rw [h4, ← prod_X_pow_single i 4, entry_hermiteMvLp_prod]
  rw [← Finset.mul_prod_erase Finset.univ (fun j =>
      gint (hermiteR ((b + (Finsupp.single i 4 : Fin d →₀ ℕ)) j)
        * (Polynomial.X ^ ((Finsupp.single i 4 : Fin d →₀ ℕ) j) * hermiteR (b j)))
      / (hermiteNorm ((b + (Finsupp.single i 4 : Fin d →₀ ℕ)) j) * hermiteNorm (b j)))
      (a := i) (Finset.mem_univ i)]
  rw [Finset.prod_eq_one (fun j hj => hoff j (Finset.ne_of_mem_erase hj)), mul_one]
  have hai : ((b + Finsupp.single i 4 : Fin d →₀ ℕ) i) = b i + 4 := by simp
  rw [hai, show ((Finsupp.single i 4 : Fin d →₀ ℕ) i) = 4 by simp]
  rw [quartic_hermite_entry (b i)]

/-- The product of `X_j^{m_j}` for the two-coordinate monomial `2e_p + 2e_q`. -/
theorem prod_X_pow_two_two {p q : Fin d} (hpq : p ≠ q) :
    (∏ j, (X j : MvPolynomial (Fin d) ℂ)
        ^ ((Finsupp.single p 2 + Finsupp.single q 2 : Fin d →₀ ℕ) j))
      = X p ^ 2 * X q ^ 2 := by
  classical
  have hqmem : q ∈ Finset.univ.erase p := by
    rw [Finset.mem_erase]
    exact ⟨hpq.symm, Finset.mem_univ q⟩
  rw [← Finset.mul_prod_erase Finset.univ (fun j =>
    (X j : MvPolynomial (Fin d) ℂ)
      ^ ((Finsupp.single p 2 + Finsupp.single q 2 : Fin d →₀ ℕ) j)) (a := p)
    (Finset.mem_univ p)]
  rw [show ((Finsupp.single p 2 + Finsupp.single q 2 : Fin d →₀ ℕ) p) = 2 by
    simp [hpq]]
  rw [← Finset.mul_prod_erase (Finset.univ.erase p) (fun j =>
    (X j : MvPolynomial (Fin d) ℂ)
      ^ ((Finsupp.single p 2 + Finsupp.single q 2 : Fin d →₀ ℕ) j)) (a := q) hqmem]
  rw [show ((Finsupp.single p 2 + Finsupp.single q 2 : Fin d →₀ ℕ) q) = 2 by simp [hpq]]
  rw [Finset.prod_eq_one (fun j hj => ?_), mul_one]
  rw [Finset.mem_erase] at hj
  have hjq : j ≠ q := hj.1
  have hjp : j ≠ p := (Finset.mem_erase.mp hj.2).1
  rw [show ((Finsupp.single p 2 + Finsupp.single q 2 : Fin d →₀ ℕ) j) = 0 by
    simp [Finsupp.single_eq_of_ne, hjp, hjq], pow_zero]

/-- For distinct coordinates, `⟨ψ_{β+2e_p+2e_q}, x_p²x_q² ψ_β⟩` is the product of the two
one-dimensional quadratic entries. -/
theorem entry_two_two {p q : Fin d} (hpq : p ≠ q) (b : Fin d →₀ ℕ) :
    inner ℂ (hermiteMvLp (b + 2 • Finsupp.single p 1 + 2 • Finsupp.single q 1))
        (((hermiteMvNorm b : ℝ) : ℂ)⁻¹ • pgLp (X p ^ 2 * (X q ^ 2 * hermiteMv b)))
      = ((Real.sqrt (((b p : ℝ) + 1) * ((b p : ℝ) + 2))
          * Real.sqrt (((b q : ℝ) + 1) * ((b q : ℝ) + 2)) : ℝ) : ℂ) := by
  classical
  have hm_eq : ((b + 2 • Finsupp.single p 1) + 2 • Finsupp.single q 1 : Fin d →₀ ℕ)
      = b + (Finsupp.single p 2 + Finsupp.single q 2) := by
    rw [Finsupp.smul_single_one p 2, Finsupp.smul_single_one q 2, add_assoc]
  rw [hm_eq, ← mul_assoc, ← prod_X_pow_two_two hpq, entry_hermiteMvLp_prod]
  rw [← Finset.mul_prod_erase Finset.univ (fun j =>
    gint (hermiteR ((b + (Finsupp.single p 2 + Finsupp.single q 2 : Fin d →₀ ℕ)) j)
      * (Polynomial.X ^ ((Finsupp.single p 2 + Finsupp.single q 2 : Fin d →₀ ℕ) j)
        * hermiteR (b j)))
      / (hermiteNorm ((b + (Finsupp.single p 2 + Finsupp.single q 2 : Fin d →₀ ℕ)) j)
        * hermiteNorm (b j))) (a := p) (Finset.mem_univ p)]
  have hqmem : q ∈ Finset.univ.erase p := by
    rw [Finset.mem_erase]
    exact ⟨hpq.symm, Finset.mem_univ q⟩
  rw [← Finset.mul_prod_erase (Finset.univ.erase p) (fun j =>
    gint (hermiteR ((b + (Finsupp.single p 2 + Finsupp.single q 2 : Fin d →₀ ℕ)) j)
      * (Polynomial.X ^ ((Finsupp.single p 2 + Finsupp.single q 2 : Fin d →₀ ℕ) j)
        * hermiteR (b j)))
      / (hermiteNorm ((b + (Finsupp.single p 2 + Finsupp.single q 2 : Fin d →₀ ℕ)) j)
        * hermiteNorm (b j))) (a := q) hqmem]
  have hoff : ∀ j ∈ (Finset.univ.erase p).erase q,
      gint (hermiteR ((b + (Finsupp.single p 2 + Finsupp.single q 2 : Fin d →₀ ℕ)) j)
        * (Polynomial.X ^ ((Finsupp.single p 2 + Finsupp.single q 2 : Fin d →₀ ℕ) j)
          * hermiteR (b j)))
        / (hermiteNorm ((b + (Finsupp.single p 2 + Finsupp.single q 2 : Fin d →₀ ℕ)) j)
          * hermiteNorm (b j)) = 1 := by
    intro j hj
    rw [Finset.mem_erase] at hj
    have hjq : j ≠ q := hj.1
    have hjp : j ≠ p := (Finset.mem_erase.mp hj.2).1
    refine one_of_zero_pow ?_ ?_
    · simp [Finsupp.single_eq_of_ne, hjp, hjq]
    · rw [Finsupp.add_apply, show ((Finsupp.single p 2 + Finsupp.single q 2 : Fin d →₀ ℕ) j) = 0 by
        simp [Finsupp.single_eq_of_ne, hjp, hjq], add_zero]
  rw [Finset.prod_eq_one hoff, mul_one]
  rw [show ((Finsupp.single p 2 + Finsupp.single q 2 : Fin d →₀ ℕ) p) = 2 by simp [hpq],
    show ((Finsupp.single p 2 + Finsupp.single q 2 : Fin d →₀ ℕ) q) = 2 by simp [hpq],
    show ((b + (Finsupp.single p 2 + Finsupp.single q 2 : Fin d →₀ ℕ)) p) = b p + 2 by
      rw [Finsupp.add_apply]
      norm_num [hpq, Finsupp.single_eq_of_ne],
    show ((b + (Finsupp.single p 2 + Finsupp.single q 2 : Fin d →₀ ℕ)) q) = b q + 2 by
      rw [Finsupp.add_apply]
      norm_num [hpq, Finsupp.single_eq_of_ne]]
  rw [quadratic_hermite_entry (b p), quadratic_hermite_entry (b q)]

end

end BookProof.HermiteMvEntries
