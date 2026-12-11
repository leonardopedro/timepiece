import Mathlib
import BookProof.ChapterSqueezedGaussStates
import BookProof.Qym.ChapterYangMillsHermite

/-!
# The abelian gauge-fixed Yang–Mills Hamiltonian has **no** one-particle form gap

`BookProof.ChapterYangMillsFockGapChain` lifts a one-particle form gap
`⟪x, H₁ x⟫ ≥ μ‖x‖²` (`μ > 0`) on the Gauss–polynomial core to a nested-Fock mass gap for
`dΓ(H₁)`.  The form gap itself is a *hypothesis* there, stated for an arbitrary family of
structure constants `fabc`.

This chapter settles the hypothesis in the **abelian case** `fabc = 0`, and settles it
negatively: for `fabc = 0`

`H₁ = ½ Σ_m π_m² + ½ Σ_{i,a} B_{i a}²`,  `B_{i a} = Σ_{j k} ε_{ijk} ∂_j A_{k,a}`,

the momenta act only in the `24` field coordinates `A_{j,a}` while the potential is a
*linear* function of the `72` independent derivative coordinates, which carry no momentum at
all.  Widening the state in the field coordinates and narrowing it in the derivative
coordinates therefore costs nothing, and the infimum of the quadratic form over the core is
`0`:

* `exists_core_state_small_energy` — for every `ε > 0` there is a nonzero core state with
  `⟪x, H₁ x⟫ ≤ ε‖x‖²`;
* `ym_abelian_no_one_particle_form_gap` — consequently the one-particle form gap fails for
  every `μ > 0`.

The two states used are the squeezed states of `BookProof.ChapterSqueezedGaussStates`: a
*wide* one (`v → ½`, small momentum) in every field coordinate and a *narrow* one
(`v → −½`, small position) in every derivative coordinate.

**Scope.**  Nothing here is claimed about the physical, non-abelian case `fabc ≠ 0`: with
non-zero structure constants the magnetic potential `ε_{ijk}(∂_jA_{k,a} + f_{abc}A_{j,b}A_{k,c})`
couples the two groups of coordinates and the above cancellation is destroyed.  What the
result does show is that no proof of the one-particle form gap can be uniform in `fabc`: the
structure constants are *essential*, and the abelian instance of the conditional chain is
vacuous.

## The weighted commutator at the abelian column

The magnetic field being a *pure curl* here is also what makes the weighted commutator gate hold.
`BookProof.Qym.ChapterYangMillsAbelianGate` proves `WCommBound (ymW e) (ymHermCol e 0) B` for this
column: the curl is a band operator of order `1` (`isBandR1_magMulOp_zero`), so squaring it keeps
order `2` (`isBandR2_ymPoly_zero`) and the entries are `O(deg)` rather than `O(deg²)`
(`ymHermCol_zero_graded`), which the weight ratio turns into a uniform bound
(`wCommBound_ymHermCol_zero`).  Since symmetric structure constants give *this* column
(`ymHermCol_eq_ymHermCol_zero_of_symm`), the same module settles their gate too
(`wCommBound_of_symm`), while `ChapterYangMillsQuarticGateRefutation` refutes it for the asymmetric
ones.  This chapter imports none of that — the reference is one hop, not a dependency.
-/

namespace BookProof.YangMillsAbelianNoGap

open MvPolynomial MeasureTheory
open BookProof.HermiteProductCore BookProof.GaussCoordCombo BookProof.SqueezedGaussStates
open BookProof.YangMillsHermite BookProof.FarisLavine BookProof.HermiteGalerkin

noncomputable section

variable {d : ℕ}

/-! ## Real coefficients of the states -/

theorem realCoeff_one : RealCoeff (1 : MvPolynomial (Fin d) ℂ) := by
  simp [RealCoeff, starP]

theorem realCoeff_hermiteFactor (i : Fin d) (n : ℕ) : RealCoeff (hermiteFactor i n) := by
  induction n with
  | zero => rw [hermiteFactor_zero]; exact realCoeff_one
  | succ n ih =>
      rw [hermiteFactor_succ_eq, RealCoeff, starP_sub, starP_mul, starP_X, starP_pderiv,
        show starP (hermiteFactor i n) = hermiteFactor i n from ih]

theorem realCoeff_coordCombo (i : Fin d) (c : ℕ → ℝ) (p K : ℕ) :
    RealCoeff (coordCombo i c p K) := by
  refine RealCoeff.sum fun k _ => ?_
  exact RealCoeff.smul (realCoeff_hermiteFactor i _)

theorem realCoeff_prod {S : Finset (Fin d)} {f : Fin d → MvPolynomial (Fin d) ℂ}
    (h : ∀ j ∈ S, RealCoeff (f j)) : RealCoeff (∏ j ∈ S, f j) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using realCoeff_one
  | insert a S ha ih =>
      rw [Finset.prod_insert ha]
      exact RealCoeff.mul (h a (Finset.mem_insert_self a S))
        (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-! ## The Gaussian normalisation constant -/

/-- `∫ e^{-‖x‖²/2} dx = (2π)^{d/2}`. -/
theorem gaussInt_one_eq :
    gaussInt (1 : MvPolynomial (Fin d) ℂ) = (((Real.sqrt (2 * Real.pi)) ^ d : ℝ) : ℂ) := by
  have h0 : (monomial (0 : Fin d →₀ ℕ) (1 : ℂ)) = 1 := by simp
  have h := gaussInt_monomial (0 : Fin d →₀ ℕ)
  rw [h0] at h
  have hm : gaussMoment 0 = Real.sqrt (2 * Real.pi) := by
    simpa [gaussMoment] using BookProof.HermiteCore.gint_one
  rw [h]
  simp [hm]

theorem gaussConst_pos : (0 : ℝ) < (Real.sqrt (2 * Real.pi)) ^ d := by
  have : (0 : ℝ) < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  positivity

/-! ## Norms of core states from Gaussian integrals -/

theorem norm_pgLp_sq {q : MvPolynomial (Fin d) ℂ} (hq : RealCoeff q) {r : ℝ}
    (h : gaussInt (q * q) = ((r : ℝ) : ℂ)) : ‖pgLp q‖ ^ 2 = r := by
  have hinner : (inner ℂ (pgLp q) (pgLp q) : ℂ) = gaussInt (starP q * q) := inner_pgLp_pgLp q q
  rw [show starP q = q from hq, h] at hinner
  have hnorm : (inner ℂ (pgLp q) (pgLp q) : ℂ) = ((‖pgLp q‖ ^ 2 : ℝ) : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K]
    norm_cast
  rw [hnorm] at hinner
  exact_mod_cast hinner

/-! ## A general norm comparison for non-independent factors

The factorisation below needs the factors to be coordinate-disjoint.  When they are not — when the
second factor acts on the same coordinates as the first — the exact product formula has no
analogue, but Cauchy–Schwarz still compares the two norms.  The two inner products
`⟪qR, qR⟫` and `⟪q², R²⟫` are the same Gaussian integral (the weight is invariant under `x ↦ −x`),
and the second is bounded by the product of the norms of `q²` and `R²`:

`‖pgLp (q * R)‖² ≤ ‖pgLp (q * q)‖ * ‖pgLp (R * R)‖`.

This is the comparison that survives without independence: an inequality rather than an equality,
valid for arbitrary real-coefficient factors. -/

/-- **A general norm comparison for non-independent factors.**  For real-coefficient polynomials
`q` and `R` — sharing coordinates or not — Cauchy–Schwarz bounds the norm of the product by the
norms of the two squares. -/
theorem norm_pgLp_mul_sq_le {q R : MvPolynomial (Fin d) ℂ} (hq : RealCoeff q) (hR : RealCoeff R) :
    ‖pgLp (q * R)‖ ^ 2 ≤ ‖pgLp (q * q)‖ * ‖pgLp (R * R)‖ := by
  have hqR : RealCoeff (q * R) := hq.mul hR
  have hqq : RealCoeff (q * q) := hq.mul hq
  -- the two inner products are the same Gaussian integral
  have hsame : (inner ℂ (pgLp (q * R)) (pgLp (q * R)) : ℂ)
      = (inner ℂ (pgLp (q * q)) (pgLp (R * R)) : ℂ) := by
    rw [inner_pgLp_pgLp, inner_pgLp_pgLp, show starP (q * R) = q * R from hqR,
      show starP (q * q) = q * q from hqq]
    congr 1
    ring
  have hnorm : (inner ℂ (pgLp (q * R)) (pgLp (q * R)) : ℂ)
      = ((‖pgLp (q * R)‖ ^ 2 : ℝ) : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K]
    norm_cast
  have hsq : (‖pgLp (q * R)‖ ^ 2 : ℝ)
      = ‖(inner ℂ (pgLp (q * q)) (pgLp (R * R)) : ℂ)‖ := by
    have hcast : ((‖pgLp (q * R)‖ ^ 2 : ℝ) : ℂ)
        = (inner ℂ (pgLp (q * q)) (pgLp (R * R)) : ℂ) := by
      rw [← hnorm, hsame]
    calc (‖pgLp (q * R)‖ ^ 2 : ℝ)
        = ‖((‖pgLp (q * R)‖ ^ 2 : ℝ) : ℂ)‖ := by
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      _ = ‖(inner ℂ (pgLp (q * q)) (pgLp (R * R)) : ℂ)‖ :=
          congrArg (fun z : ℂ => ‖z‖) hcast
  rw [hsq]
  exact norm_inner_le_norm (pgLp (q * q)) (pgLp (R * R))

/-! ## The norm factorisation of coordinate-disjoint products -/

theorem norm_pgLp_one_sq :
    ‖pgLp (1 : MvPolynomial (Fin d) ℂ)‖ ^ 2 = (Real.sqrt (2 * Real.pi)) ^ d :=
  norm_pgLp_sq realCoeff_one (by simpa using gaussInt_one_eq (d := d))

/-- The `gaussInt` form of the factorisation: the Gaussian integral of the square of a product of
coordinate factors is the product of their constants times the integral of `1`. -/
theorem gaussInt_prod_coordFactor_one {S : Finset (Fin d)} {W : Fin d → MvPolynomial (Fin d) ℂ}
    {s : Fin d → ℝ} (hW : ∀ j ∈ S, CoordFactor j (W j) (s j)) :
    gaussInt ((∏ j ∈ S, W j) * (∏ j ∈ S, W j))
      = (((∏ j ∈ S, s j) : ℝ) : ℂ) * gaussInt (1 : MvPolynomial (Fin d) ℂ) := by
  have h := gaussInt_prod_coordFactor (d := d) (W := W) (s := s) hW
    (R := (1 : MvPolynomial (Fin d) ℂ)) (fun j _ => by simp)
  simpa using h

/-- **The product-state norm factorisation.**  For coordinate-disjoint Gaussian-polynomial factors
— each a `CoordFactor` in its own coordinate, with real coefficients — the squared norm of the
product is the product of the factors' Gaussian constants times the squared norm of the Gaussian
seed: `‖pgLp (∏_{j∈S} W j)‖² = (∏_{j∈S} s j) · ‖pgLp 1‖²`.  This is the norm half of the
tensor factorisation: the cross terms of the Gaussian integral vanish because the factors are
coordinate-disjoint. -/
theorem norm_pgLp_prod_coordFactor {S : Finset (Fin d)} {W : Fin d → MvPolynomial (Fin d) ℂ}
    {s : Fin d → ℝ} (hW : ∀ j ∈ S, CoordFactor j (W j) (s j))
    (hReal : ∀ j ∈ S, RealCoeff (W j)) :
    ‖pgLp (∏ j ∈ S, W j)‖ ^ 2
      = (∏ j ∈ S, s j) * ‖pgLp (1 : MvPolynomial (Fin d) ℂ)‖ ^ 2 := by
  refine norm_pgLp_sq (realCoeff_prod hReal) ?_
  rw [gaussInt_prod_coordFactor_one hW, norm_pgLp_one_sq, gaussInt_one_eq (d := d)]
  push_cast
  ring

/-- The same relation solved for the product of the factors' own squared norms: for a nonempty
index set, `‖∏_j pgLp (W j)‖` is the product of the individual squared norms divided by the seed
once per factor beyond the first. -/
theorem norm_pgLp_prod_coordFactor_pow {S : Finset (Fin d)}
    {W : Fin d → MvPolynomial (Fin d) ℂ} {s : Fin d → ℝ} (hS : S.Nonempty)
    (hW : ∀ j ∈ S, CoordFactor j (W j) (s j)) (hReal : ∀ j ∈ S, RealCoeff (W j)) :
    ‖pgLp (∏ j ∈ S, W j)‖ ^ 2
        * ‖pgLp (1 : MvPolynomial (Fin d) ℂ)‖ ^ (2 * (S.card - 1))
      = ∏ j ∈ S, ‖pgLp (W j)‖ ^ 2 := by
  classical
  have hmain := norm_pgLp_prod_coordFactor (d := d) hW hReal
  have hsingle : ∀ j ∈ S,
      ‖pgLp (W j)‖ ^ 2 = s j * ‖pgLp (1 : MvPolynomial (Fin d) ℂ)‖ ^ 2 := by
    intro j hj
    have h := norm_pgLp_prod_coordFactor (S := {j}) (W := W) (s := s)
      (fun i hi => hW i (Finset.mem_singleton.1 hi ▸ hj))
      (fun i hi => hReal i (Finset.mem_singleton.1 hi ▸ hj))
    simpa using h
  have hcard : 1 ≤ S.card := Finset.card_pos.2 hS
  calc ‖pgLp (∏ j ∈ S, W j)‖ ^ 2
        * ‖pgLp (1 : MvPolynomial (Fin d) ℂ)‖ ^ (2 * (S.card - 1))
      = ((∏ j ∈ S, s j) * ‖pgLp (1 : MvPolynomial (Fin d) ℂ)‖ ^ 2)
          * ‖pgLp (1 : MvPolynomial (Fin d) ℂ)‖ ^ (2 * (S.card - 1)) := by rw [hmain]
    _ = (∏ j ∈ S, s j)
          * ‖pgLp (1 : MvPolynomial (Fin d) ℂ)‖ ^ (2 * S.card) := by
        rw [mul_assoc, ← pow_add, show 2 + 2 * (S.card - 1) = 2 * S.card by omega]
    _ = (∏ j ∈ S, s j) * (‖pgLp (1 : MvPolynomial (Fin d) ℂ)‖ ^ 2) ^ S.card := by
        rw [pow_mul]
    _ = ∏ j ∈ S, s j * ‖pgLp (1 : MvPolynomial (Fin d) ℂ)‖ ^ 2 := by
        rw [Finset.prod_mul_distrib, Finset.prod_const]
    _ = ∏ j ∈ S, ‖pgLp (W j)‖ ^ 2 := by
        exact Finset.prod_congr rfl fun j hj => (hsingle j hj).symm

/-! ## The product state -/

section ProductState

variable (vf : Fin d → ℝ) (Mf : Fin d → ℕ)

/-- The squeezed factor in the coordinate `j`. -/
def facW (j : Fin d) : MvPolynomial (Fin d) ℂ := squeezeState j (vf j) (Mf j)

/-- The Gaussian square norm of the factor in the coordinate `j`. -/
def facS (j : Fin d) : ℝ := coordComboSum (sqCoef (vf j) (Mf j)) 0 (Mf j)

/-- The product state: one squeezed factor per coordinate. -/
def bigP : MvPolynomial (Fin d) ℂ := ∏ j, facW vf Mf j

theorem facS_pos (j : Fin d) : 0 < facS vf Mf j := by
  have h : coordComboSum (sqCoef (vf j) (Mf j)) 0 (Mf j) = Vsum (vf j) (Mf j) :=
    coordComboSum_sqCoef _ _
  rw [facS, h]
  linarith [Vsum_ge_one (vf j) (Mf j)]

theorem coordFactor_facW (j : Fin d) : CoordFactor j (facW vf Mf j) (facS vf Mf j) :=
  coordFactor_coordCombo j (sqCoef (vf j) (Mf j)) 0 (Mf j)

theorem realCoeff_facW (j : Fin d) : RealCoeff (facW vf Mf j) :=
  realCoeff_coordCombo j _ _ _

theorem realCoeff_bigP : RealCoeff (bigP vf Mf) :=
  realCoeff_prod fun j _ => realCoeff_facW vf Mf j

theorem gaussInt_bigP :
    gaussInt (bigP vf Mf * bigP vf Mf)
      = (((∏ j, facS vf Mf j) * (Real.sqrt (2 * Real.pi)) ^ d : ℝ) : ℂ) := by
  have h := gaussInt_prod_coordFactor (S := (Finset.univ : Finset (Fin d)))
    (W := facW vf Mf) (s := facS vf Mf) (fun j _ => coordFactor_facW vf Mf j)
    (R := 1) (fun j _ => by simp)
  rw [mul_one] at h
  rw [bigP, h, gaussInt_one_eq]
  push_cast
  ring

theorem norm_bigP_sq :
    ‖pgLp (bigP vf Mf)‖ ^ 2 = (∏ j, facS vf Mf j) * (Real.sqrt (2 * Real.pi)) ^ d :=
  norm_pgLp_sq (realCoeff_bigP vf Mf) (gaussInt_bigP vf Mf)

theorem norm_bigP_pos : 0 < ‖pgLp (bigP vf Mf)‖ ^ 2 := by
  rw [norm_bigP_sq]
  have hprod : 0 < ∏ j, facS vf Mf j :=
    Finset.prod_pos fun j _ => facS_pos vf Mf j
  have := gaussConst_pos (d := d)
  positivity

/-- The image of the product state under `α x_c + γ ∂_c` is again a product state, with the
`c`-th factor replaced by an odd Hermite combination. -/
theorem op_bigP (c : Fin d) (α γ : ℝ) :
    ((α : ℝ) : ℂ) • (X c * bigP vf Mf) + ((γ : ℝ) : ℂ) • pderiv c (bigP vf Mf)
      = coordCombo c (opCoef α γ (vf c) (Mf c)) 1 (Mf c)
        * ∏ j ∈ Finset.univ.erase c, facW vf Mf j := by
  classical
  set R : MvPolynomial (Fin d) ℂ := ∏ j ∈ Finset.univ.erase c, facW vf Mf j with hR
  have hsplit : bigP vf Mf = facW vf Mf c * R := by
    rw [bigP, hR, ← Finset.mul_prod_erase _ _ (Finset.mem_univ c)]
  have hpR : pderiv c R = 0 := by
    refine pderiv_prod_eq_zero (fun j hj => ?_)
    exact (coordFactor_facW vf Mf j).1 c (fun h => (Finset.ne_of_mem_erase hj) h.symm)
  have hder : pderiv c (bigP vf Mf) = pderiv c (facW vf Mf c) * R := by
    rw [hsplit, Derivation.leibniz, hpR]
    simp [smul_eq_mul, mul_comm]
  rw [hder, hsplit, show facW vf Mf c = squeezeState c (vf c) (Mf c) from rfl,
    ← op_squeezeState c α γ (vf c) (Mf c)]
  simp only [smul_eq_C_mul]
  ring

theorem gaussInt_op_bigP (c : Fin d) (α γ : ℝ) :
    gaussInt ((((α : ℝ) : ℂ) • (X c * bigP vf Mf) + ((γ : ℝ) : ℂ) • pderiv c (bigP vf Mf))
        * (((α : ℝ) : ℂ) • (X c * bigP vf Mf) + ((γ : ℝ) : ℂ) • pderiv c (bigP vf Mf)))
      = (((coordComboSum (opCoef α γ (vf c) (Mf c)) 1 (Mf c))
          * (∏ j ∈ Finset.univ.erase c, facS vf Mf j)
          * (Real.sqrt (2 * Real.pi)) ^ d : ℝ) : ℂ) := by
  classical
  set u : MvPolynomial (Fin d) ℂ := coordCombo c (opCoef α γ (vf c) (Mf c)) 1 (Mf c) with hu
  set R : MvPolynomial (Fin d) ℂ := ∏ j ∈ Finset.univ.erase c, facW vf Mf j with hR
  have hCFu : CoordFactor c u (coordComboSum (opCoef α γ (vf c) (Mf c)) 1 (Mf c)) :=
    coordFactor_coordCombo c _ _ _
  have hRR : gaussInt (R * (R * 1))
      = (((∏ j ∈ Finset.univ.erase c, facS vf Mf j) : ℝ) : ℂ) * gaussInt 1 :=
    gaussInt_prod_coordFactor (fun j _ => coordFactor_facW vf Mf j) (fun j _ => by simp)
  have hpRR : pderiv c (R * (R * 1)) = 0 := by
    have hpR : pderiv c R = 0 := by
      refine pderiv_prod_eq_zero (fun j hj => ?_)
      exact (coordFactor_facW vf Mf j).1 c (fun h => (Finset.ne_of_mem_erase hj) h.symm)
    rw [Derivation.leibniz, hpR, Derivation.leibniz, hpR]
    simp
  have hkey := hCFu.2 (R * (R * 1)) hpRR
  rw [op_bigP vf Mf c α γ, ← hu, ← hR]
  have hrw : (u * R) * (u * R) = u * (u * (R * (R * 1))) := by ring
  rw [hrw, hkey, hRR, gaussInt_one_eq]
  push_cast
  ring

theorem norm_op_bigP_sq (c : Fin d) (α γ : ℝ) :
    ‖pgLp (((α : ℝ) : ℂ) • (X c * bigP vf Mf) + ((γ : ℝ) : ℂ) • pderiv c (bigP vf Mf))‖ ^ 2
      = (coordComboSum (opCoef α γ (vf c) (Mf c)) 1 (Mf c))
        * (∏ j ∈ Finset.univ.erase c, facS vf Mf j) * (Real.sqrt (2 * Real.pi)) ^ d := by
  refine norm_pgLp_sq ?_ (gaussInt_op_bigP vf Mf c α γ)
  refine RealCoeff.add (RealCoeff.smul ?_) (RealCoeff.smul ?_)
  · exact RealCoeff.mul (realCoeff_X c) (realCoeff_bigP vf Mf)
  · rw [RealCoeff, starP_pderiv, show starP (bigP vf Mf) = bigP vf Mf from realCoeff_bigP vf Mf]

/-- **The per-coordinate energy bound.** -/
theorem norm_op_bigP_le (c : Fin d) (α γ ε : ℝ)
    (h : coordComboSum (opCoef α γ (vf c) (Mf c)) 1 (Mf c) ≤ ε * facS vf Mf c) :
    ‖pgLp (((α : ℝ) : ℂ) • (X c * bigP vf Mf) + ((γ : ℝ) : ℂ) • pderiv c (bigP vf Mf))‖ ^ 2
      ≤ ε * ‖pgLp (bigP vf Mf)‖ ^ 2 := by
  classical
  have hprod : (∏ j, facS vf Mf j)
      = facS vf Mf c * ∏ j ∈ Finset.univ.erase c, facS vf Mf j :=
    (Finset.mul_prod_erase _ _ (Finset.mem_univ c)).symm
  have hrest : 0 ≤ ∏ j ∈ Finset.univ.erase c, facS vf Mf j :=
    Finset.prod_nonneg fun j _ => (facS_pos vf Mf j).le
  have hG : (0 : ℝ) ≤ (Real.sqrt (2 * Real.pi)) ^ d := (gaussConst_pos (d := d)).le
  rw [norm_op_bigP_sq, norm_bigP_sq, hprod]
  have hfactor : 0 ≤ (∏ j ∈ Finset.univ.erase c, facS vf Mf j)
      * (Real.sqrt (2 * Real.pi)) ^ d := mul_nonneg hrest hG
  nlinarith [h, hfactor]

end ProductState

theorem abs_levi_le_one (i j k : Fin 3) : |levi i j k| ≤ 1 := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> norm_num [levi]

/-- With vanishing structure constants the magnetic field is linear in the derivative
coordinates. -/
theorem magPoly_abelian (i : Fin 3) (a : Fin 8) :
    magPoly (fun _ _ _ => 0) i a
      = ∑ j : Fin 3, ∑ k : Fin 3, ((levi i j k : ℝ) : ℂ) • X (idxD j k a) := by
  rw [magPoly]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  simp

/-! ## The narrowing estimate for the linear magnetic form

One magnetic component is `B_{ia} = Σ_{jk} ε_{ijk} ∂_j A_{k,a}`, a linear combination of nine
coordinate multiplications.  On the squeezed product state its norm is therefore controlled by the
nine per-coordinate costs of `X`, and those are what the narrow derivative factors make small.  The
estimate is the one consumed by the abelian energy calculation, isolated and stated for an
arbitrary narrowness `s`: if every derivative coordinate carrying `B_{ia}` costs at most `s` times
its own factor's weight, then `‖B_{ia} ψ‖ ≤ 9 √s ‖ψ‖`. -/

section MagneticNarrowing

variable (vf : Fin 99 → ℝ) (Mf : Fin 99 → ℕ)

/-- **The narrowing estimate for one linear magnetic component.**  If each of the nine derivative
coordinates carrying `B_{ia}` has `X`-cost at most `s` times its squeezed factor's weight, then the
component's form is at most `9 √s` times the state's norm. -/
theorem norm_magPoly_zero_mul_bigP_le (i : Fin 3) (a : Fin 8) {s : ℝ} (hs : 0 ≤ s)
    (hX : ∀ j k : Fin 3,
      coordComboSum (opCoef 1 0 (vf (idxD j k a)) (Mf (idxD j k a))) 1 (Mf (idxD j k a))
        ≤ s * facS vf Mf (idxD j k a)) :
    ‖pgLp (magPoly (fun _ _ _ => (0 : ℝ)) i a * bigP vf Mf)‖
      ≤ 9 * (Real.sqrt s * ‖pgLp (bigP vf Mf)‖) := by
  have ht2 : Real.sqrt s ^ 2 = s := Real.sq_sqrt hs
  -- the cost of `X` in each of the nine derivative coordinates
  have hcoord : ∀ (j k : Fin 3),
      ‖pgLp (X (idxD j k a) * bigP vf Mf)‖ ≤ Real.sqrt s * ‖pgLp (bigP vf Mf)‖ := by
    intro j k
    set c : Fin 99 := idxD j k a with hc
    have hbound : ‖pgLp ((((1 : ℝ)) : ℂ) • (X c * bigP vf Mf)
        + (((0 : ℝ)) : ℂ) • pderiv c (bigP vf Mf))‖ ^ 2
        ≤ s * ‖pgLp (bigP vf Mf)‖ ^ 2 := by
      refine norm_op_bigP_le (d := 99) vf Mf c 1 0 s ?_
      rw [hc]
      exact hX j k
    have hsimp : (((1 : ℝ)) : ℂ) • (X c * bigP vf Mf) + (((0 : ℝ)) : ℂ) • pderiv c (bigP vf Mf)
        = X c * bigP vf Mf := by
      push_cast
      module
    rw [hsimp] at hbound
    refine le_of_sq_le_sq ?_ (by positivity)
    simpa [mul_pow, ht2] using hbound
  -- expand the component and bound the nine terms
  have hexp : magPoly (fun _ _ _ => (0 : ℝ)) i a * bigP vf Mf
      = ∑ j : Fin 3, ∑ k : Fin 3,
          ((levi i j k : ℝ) : ℂ) • (X (idxD j k a) * bigP vf Mf) := by
    rw [magPoly_abelian, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [smul_mul_assoc]
  have hsum : pgLp (∑ j : Fin 3, ∑ k : Fin 3,
        ((levi i j k : ℝ) : ℂ) • (X (idxD j k a) * bigP vf Mf))
      = ∑ j : Fin 3, ∑ k : Fin 3,
          ((levi i j k : ℝ) : ℂ) • pgLp (X (idxD j k a) * bigP vf Mf) := by
    rw [← pgMap_apply, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, pgMap_apply]
  rw [hexp, hsum]
  calc ‖∑ j : Fin 3, ∑ k : Fin 3,
        ((levi i j k : ℝ) : ℂ) • pgLp (X (idxD j k a) * bigP vf Mf)‖
      ≤ ∑ j : Fin 3, ‖∑ k : Fin 3,
          ((levi i j k : ℝ) : ℂ) • pgLp (X (idxD j k a) * bigP vf Mf)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ j : Fin 3, ∑ k : Fin 3,
        ‖((levi i j k : ℝ) : ℂ) • pgLp (X (idxD j k a) * bigP vf Mf)‖ :=
        Finset.sum_le_sum fun j _ => norm_sum_le _ _
    _ ≤ ∑ _j : Fin 3, ∑ _k : Fin 3,
        Real.sqrt s * ‖pgLp (bigP vf Mf)‖ := by
        refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => ?_
        rw [norm_smul]
        have h1 : ‖((levi i j k : ℝ) : ℂ)‖ ≤ 1 := by
          simpa [Complex.norm_real] using abs_levi_le_one i j k
        have h2 := hcoord j k
        have h3 : (0 : ℝ) ≤ ‖pgLp (X (idxD j k a) * bigP vf Mf)‖ := norm_nonneg _
        nlinarith [norm_nonneg ((((levi i j k : ℝ) : ℂ)))]
    _ = 9 * (Real.sqrt s * ‖pgLp (bigP vf Mf)‖) := by
        simp [Finset.sum_const, Finset.card_univ]; ring

end MagneticNarrowing

/-! ## The magnetic form of a general core state

The squeezed family is not the only state the Cauchy–Schwarz comparison applies to: it holds for
arbitrary real-coefficient factors, so it bounds a magnetic component of *any* core state.  The
price is the quartic norm `‖pgLp (q * q)‖` in place of `‖q‖²`, and that price is unavoidable —
multiplication by a coordinate is unbounded on `L²`, so no bound uniform in `q` and linear in
`‖q‖²` exists.

Per coordinate, Cauchy–Schwarz gives `‖X_c q‖² ≤ ‖X_c²‖ · ‖q²‖`, and `‖X_c²‖ = √3 ‖1‖`.  The nine
directions of one magnetic component then add by Cauchy–Schwarz on the sum:

`‖B_{ia} q‖² ≤ 81 √3 ‖1‖ ‖q²‖`.

Nothing here is specific to the squeezed product: the state `q` is an arbitrary polynomial with
real coefficients. -/

section GeneralStateMagnetic

/-- `M₄ = 3 M₀`, the two one-dimensional moments the coordinate square needs. -/
theorem gaussMoment_four : gaussMoment 4 = 3 * gaussMoment 0 := by
  have h2 : gaussMoment 2 = 1 * gaussMoment 0 := by
    simpa using gaussMoment_succ 1
  have h4 : gaussMoment 4 = 3 * gaussMoment 2 := by
    simpa using gaussMoment_succ 3
  rw [h4, h2]
  ring

/-- The Gaussian integral of a fourth power of one coordinate: `gaussInt (X_c⁴) = 3 gaussInt 1`. -/
theorem gaussInt_X_pow_four (c : Fin d) :
    gaussInt ((X c : MvPolynomial (Fin d) ℂ) ^ 4)
      = (3 : ℂ) * gaussInt (1 : MvPolynomial (Fin d) ℂ) := by
  have h4 : gaussInt ((X c : MvPolynomial (Fin d) ℂ) ^ 4)
      = ((gaussMoment 4 : ℝ) : ℂ)
        * ∏ j ∈ Finset.univ.erase c, ((gaussMoment 0 : ℝ) : ℂ) := by
    rw [X_pow_eq_monomial, gaussInt_monomial,
      ← Finset.mul_prod_erase (Finset.univ : Finset (Fin d))
        (fun j => ((gaussMoment ((Finsupp.single c 4 : Fin d →₀ ℕ) j) : ℝ) : ℂ))
        (Finset.mem_univ c), Finsupp.single_eq_same]
    congr 1
    exact Finset.prod_congr rfl fun j hj =>
      congrArg (fun n => ((gaussMoment n : ℝ) : ℂ))
        (Finsupp.single_eq_of_ne (Finset.mem_erase.1 hj).1)
  have h0 : gaussInt (1 : MvPolynomial (Fin d) ℂ)
      = ((gaussMoment 0 : ℝ) : ℂ)
        * ∏ j ∈ Finset.univ.erase c, ((gaussMoment 0 : ℝ) : ℂ) := by
    have h := gaussInt_monomial (d := d) (0 : Fin d →₀ ℕ)
    rw [show MvPolynomial.monomial (0 : Fin d →₀ ℕ) (1 : ℂ) = 1 by simp] at h
    rw [h, ← Finset.mul_prod_erase (Finset.univ : Finset (Fin d))
      (fun j => ((gaussMoment ((0 : Fin d →₀ ℕ) j) : ℝ) : ℂ)) (Finset.mem_univ c)]
    simp
  rw [h4, h0, gaussMoment_four]
  push_cast
  ring

/-- The squared norm of the square of one coordinate: `‖X_c²‖² = 3 ‖1‖²`. -/
theorem norm_X_mul_X_sq (c : Fin d) :
    ‖pgLp ((X c : MvPolynomial (Fin d) ℂ) * X c)‖ ^ 2
      = 3 * ‖pgLp (1 : MvPolynomial (Fin d) ℂ)‖ ^ 2 := by
  have hprod : ((X c : MvPolynomial (Fin d) ℂ) * X c) * (X c * X c) = X c ^ 4 := by ring
  refine norm_pgLp_sq (RealCoeff.mul (realCoeff_X c) (realCoeff_X c)) ?_
  rw [hprod, gaussInt_X_pow_four, norm_pgLp_one_sq, gaussInt_one_eq]
  push_cast
  ring

/-- `‖X_c²‖ = √3 ‖1‖`. -/
theorem norm_X_mul_X (c : Fin d) :
    ‖pgLp ((X c : MvPolynomial (Fin d) ℂ) * X c)‖
      = Real.sqrt 3 * ‖pgLp (1 : MvPolynomial (Fin d) ℂ)‖ := by
  have hsq : ‖pgLp ((X c : MvPolynomial (Fin d) ℂ) * X c)‖ ^ 2
      = (Real.sqrt 3 * ‖pgLp (1 : MvPolynomial (Fin d) ℂ)‖) ^ 2 := by
    rw [norm_X_mul_X_sq, mul_pow, Real.sq_sqrt (by norm_num)]
  have hb : (0 : ℝ) ≤ Real.sqrt 3 * ‖pgLp (1 : MvPolynomial (Fin d) ℂ)‖ := by positivity
  calc ‖pgLp ((X c : MvPolynomial (Fin d) ℂ) * X c)‖
      = Real.sqrt (‖pgLp ((X c : MvPolynomial (Fin d) ℂ) * X c)‖ ^ 2) :=
        (Real.sqrt_sq (norm_nonneg _)).symm
    _ = Real.sqrt ((Real.sqrt 3 * ‖pgLp (1 : MvPolynomial (Fin d) ℂ)‖) ^ 2) := by rw [hsq]
    _ = Real.sqrt 3 * ‖pgLp (1 : MvPolynomial (Fin d) ℂ)‖ := Real.sqrt_sq hb

/-- The Gaussian integral of the `k`-th power of one coordinate:
`gaussInt (X_c^k) = M_k · M_0^(d−1)`. -/
theorem gaussInt_X_pow_eq (c : Fin d) (k : ℕ) :
    gaussInt ((X c : MvPolynomial (Fin d) ℂ) ^ k)
      = ((gaussMoment k * gaussMoment 0 ^ (d - 1) : ℝ) : ℂ) := by
  rw [X_pow_eq_monomial, gaussInt_monomial,
    ← Finset.mul_prod_erase (Finset.univ : Finset (Fin d))
      (fun j => ((gaussMoment ((Finsupp.single c k : Fin d →₀ ℕ) j) : ℝ) : ℂ))
      (Finset.mem_univ c), Finsupp.single_eq_same]
  have hcard : (Finset.univ.erase c : Finset (Fin d)).card = d - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ c), Finset.card_univ, Fintype.card_fin]
  have hprod : ∏ j ∈ Finset.univ.erase c,
      ((gaussMoment ((Finsupp.single c k : Fin d →₀ ℕ) j) : ℝ) : ℂ)
      = ((gaussMoment 0 ^ (d - 1) : ℝ) : ℂ) := by
    have hzero : ∀ j ∈ Finset.univ.erase c,
        ((gaussMoment ((Finsupp.single c k : Fin d →₀ ℕ) j) : ℝ) : ℂ)
          = ((gaussMoment 0 : ℝ) : ℂ) := by
      intro j hj
      rw [Finsupp.single_eq_of_ne (Finset.mem_erase.1 hj).1]
    rw [Finset.prod_congr rfl hzero, Finset.prod_const, hcard]
    push_cast
    rfl
  rw [hprod]
  norm_cast

/-- The squared norm of a coordinate power: `‖X_c^k‖² = M_{2k} · M_0^(d−1)`. -/
theorem norm_X_pow_sq (c : Fin d) (k : ℕ) :
    ‖pgLp ((X c : MvPolynomial (Fin d) ℂ) ^ k)‖ ^ 2
      = gaussMoment (2 * k) * gaussMoment 0 ^ (d - 1) := by
  have hstar : starP ((X c : MvPolynomial (Fin d) ℂ) ^ k) = (X c) ^ k := by
    induction k with
    | zero => simp [starP]
    | succ n ih => rw [pow_succ, starP_mul, ih, starP_X]
  have hst : starP ((X c : MvPolynomial (Fin d) ℂ) ^ k) * (X c) ^ k = (X c) ^ (2 * k) := by
    rw [hstar, ← pow_add, show k + k = 2 * k by ring]
  have hinner : (inner ℂ (pgLp ((X c : MvPolynomial (Fin d) ℂ) ^ k))
      (pgLp ((X c) ^ k)) : ℂ)
      = gaussInt (starP ((X c : MvPolynomial (Fin d) ℂ) ^ k) * (X c) ^ k) :=
    inner_pgLp_pgLp _ _
  rw [hst, gaussInt_X_pow_eq] at hinner
  have hnorm : (inner ℂ (pgLp ((X c : MvPolynomial (Fin d) ℂ) ^ k))
      (pgLp ((X c) ^ k)) : ℂ) = ((‖pgLp ((X c : MvPolynomial (Fin d) ℂ) ^ k)‖ ^ 2 : ℝ) : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K]
    norm_cast
  rw [hnorm] at hinner
  exact_mod_cast hinner

/-- **The `X`-multiple of a coordinate power grows.**  `‖X_c · X_c^k‖² = (2k + 1) ‖X_c^k‖²`, the
one-dimensional oscillator relation `M_{2k+2} = (2k+1) M_{2k}` read on the norms. -/
theorem norm_X_mul_pow_sq (c : Fin d) (k : ℕ) :
    ‖pgLp (X c * (X c : MvPolynomial (Fin d) ℂ) ^ k)‖ ^ 2
      = (2 * (k : ℝ) + 1) * ‖pgLp ((X c : MvPolynomial (Fin d) ℂ) ^ k)‖ ^ 2 := by
  have hL : X c * (X c : MvPolynomial (Fin d) ℂ) ^ k = X c ^ (k + 1) := by
    rw [pow_succ']
  rw [hL, norm_X_pow_sq, norm_X_pow_sq]
  have hmom : gaussMoment (2 * (k + 1)) = (2 * (k : ℝ) + 1) * gaussMoment (2 * k) := by
    have h := gaussMoment_succ (2 * k + 1)
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring]
    simpa using h
  rw [hmom]
  ring

/-- **No uniform `L²` bound for a coordinate multiplication.**  For every constant `C` some
coordinate power has `‖X_c · X_c^k‖² > C ‖X_c^k‖²`: the quartic norm in
`norm_magPoly_zero_mul_le` cannot be replaced by `‖q‖²`. -/
theorem not_uniform_norm_X_mul (c : Fin d) (C : ℝ) :
    ∃ k : ℕ, ‖pgLp (X c * (X c : MvPolynomial (Fin d) ℂ) ^ k)‖ ^ 2
      > C * ‖pgLp ((X c : MvPolynomial (Fin d) ℂ) ^ k)‖ ^ 2 := by
  obtain ⟨k, hk⟩ := exists_nat_gt C
  have hk' : C < 2 * (k : ℝ) + 1 := by
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    linarith
  have hne : (X c : MvPolynomial (Fin d) ℂ) ^ k ≠ 0 :=
    pow_ne_zero _ (MvPolynomial.X_ne_zero c)
  have hpg : pgLp ((X c : MvPolynomial (Fin d) ℂ) ^ k) ≠ 0 := by
    intro h
    refine hne (pgMap_injective ?_)
    rw [pgMap_apply, h]
    exact (map_zero pgMap).symm
  have hnorm : 0 < ‖pgLp ((X c : MvPolynomial (Fin d) ℂ) ^ k)‖ ^ 2 :=
    pow_pos (norm_pos_iff.mpr hpg) 2
  refine ⟨k, ?_⟩
  rw [norm_X_mul_pow_sq]
  nlinarith

/-- **The magnetic form of an arbitrary real-coefficient state.**  For a vanishing
structure-constant column, one magnetic component is a sum of nine coordinate multiplications;
Cauchy–Schwarz bounds
each by the quartic norm of the state, and Cauchy–Schwarz on the sum of the nine bounds adds
`9 · 9 = 81`:

`‖B_{ia} q‖² ≤ 81 √3 ‖1‖ ‖q²‖`.

The state `q` is not assumed squeezed, nor a product: only real coefficients are used. -/
theorem norm_magPoly_zero_mul_le (i : Fin 3) (a : Fin 8)
    {q : MvPolynomial (Fin 99) ℂ} (hq : RealCoeff q) :
    ‖pgLp (magPoly (fun _ _ _ => (0 : ℝ)) i a * q)‖ ^ 2
      ≤ 81 * (Real.sqrt 3 * ‖pgLp (1 : MvPolynomial (Fin 99) ℂ)‖) * ‖pgLp (q * q)‖ := by
  set K : ℝ := Real.sqrt 3 * ‖pgLp (1 : MvPolynomial (Fin 99) ℂ)‖ with hKdef
  have hK : (0 : ℝ) ≤ K := by positivity
  -- one coordinate at a time, by the Cauchy–Schwarz comparison
  have hcoord : ∀ j k : Fin 3,
      ‖pgLp (X (idxD j k a) * q)‖ ≤ Real.sqrt (K * ‖pgLp (q * q)‖) := by
    intro j k
    have h := norm_pgLp_mul_sq_le
      (q := (X (idxD j k a) : MvPolynomial (Fin 99) ℂ)) (R := q) (realCoeff_X _) hq
    rw [norm_X_mul_X (idxD j k a), ← hKdef] at h
    have h' : ‖pgLp (X (idxD j k a) * q)‖ ^ 2 ≤ (Real.sqrt (K * ‖pgLp (q * q)‖)) ^ 2 := by
      rw [Real.sq_sqrt (by positivity)]
      exact h
    exact le_of_sq_le_sq h' (Real.sqrt_nonneg _)
  -- expand the component into its nine coordinate multiplications
  have hexp : magPoly (fun _ _ _ => (0 : ℝ)) i a * q
      = ∑ j : Fin 3, ∑ k : Fin 3,
          ((levi i j k : ℝ) : ℂ) • (X (idxD j k a) * q) := by
    rw [magPoly_abelian, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [smul_mul_assoc]
  have hsum : pgLp (∑ j : Fin 3, ∑ k : Fin 3,
        ((levi i j k : ℝ) : ℂ) • (X (idxD j k a) * q))
      = ∑ j : Fin 3, ∑ k : Fin 3,
          ((levi i j k : ℝ) : ℂ) • pgLp (X (idxD j k a) * q) := by
    rw [← pgMap_apply, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, pgMap_apply]
  rw [hexp, hsum]
  have hstep : ‖∑ j : Fin 3, ∑ k : Fin 3,
        ((levi i j k : ℝ) : ℂ) • pgLp (X (idxD j k a) * q)‖
      ≤ 9 * Real.sqrt (K * ‖pgLp (q * q)‖) := by
    calc ‖∑ j : Fin 3, ∑ k : Fin 3,
          ((levi i j k : ℝ) : ℂ) • pgLp (X (idxD j k a) * q)‖
        ≤ ∑ j : Fin 3, ‖∑ k : Fin 3,
            ((levi i j k : ℝ) : ℂ) • pgLp (X (idxD j k a) * q)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ j : Fin 3, ∑ k : Fin 3,
          ‖((levi i j k : ℝ) : ℂ) • pgLp (X (idxD j k a) * q)‖ :=
          Finset.sum_le_sum fun j _ => norm_sum_le _ _
      _ ≤ ∑ _j : Fin 3, ∑ _k : Fin 3, Real.sqrt (K * ‖pgLp (q * q)‖) := by
          refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => ?_
          rw [norm_smul]
          have h1 : ‖((levi i j k : ℝ) : ℂ)‖ ≤ 1 := by
            simpa [Complex.norm_real] using abs_levi_le_one i j k
          have h2 : (0 : ℝ) ≤ ‖pgLp (X (idxD j k a) * q)‖ := norm_nonneg _
          calc ‖((levi i j k : ℝ) : ℂ)‖ * ‖pgLp (X (idxD j k a) * q)‖
              ≤ 1 * ‖pgLp (X (idxD j k a) * q)‖ := by
                exact mul_le_mul_of_nonneg_right h1 h2
            _ ≤ Real.sqrt (K * ‖pgLp (q * q)‖) := by
                rw [one_mul]
                exact hcoord j k
      _ = 9 * Real.sqrt (K * ‖pgLp (q * q)‖) := by
          simp [Finset.sum_const, Finset.card_univ]
          ring
  have hsq : (9 * Real.sqrt (K * ‖pgLp (q * q)‖)) ^ 2
      = 81 * K * ‖pgLp (q * q)‖ := by
    have h2 : (Real.sqrt (K * ‖pgLp (q * q)‖)) ^ 2 = K * ‖pgLp (q * q)‖ :=
      Real.sq_sqrt (by positivity)
    calc (9 * Real.sqrt (K * ‖pgLp (q * q)‖)) ^ 2
        = 81 * (Real.sqrt (K * ‖pgLp (q * q)‖)) ^ 2 := by ring
      _ = 81 * (K * ‖pgLp (q * q)‖) := by rw [h2]
      _ = 81 * K * ‖pgLp (q * q)‖ := by ring
  calc ‖∑ j : Fin 3, ∑ k : Fin 3,
        ((levi i j k : ℝ) : ℂ) • pgLp (X (idxD j k a) * q)‖ ^ 2
      ≤ (9 * Real.sqrt (K * ‖pgLp (q * q)‖)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hstep 2
    _ = 81 * K * ‖pgLp (q * q)‖ := hsq

/-- **The same bound read on a core state.**  For an arbitrary core vector with real coefficients —
not necessarily a squeezed product — the colour-`a₀` magnetic component of the abelian
Hamiltonian is bounded by the quartic norm of its polynomial representative. -/
theorem magOps_zero_norm_le_q4 (e : ℕ ≃ (Fin 99 →₀ ℕ)) (m : Fin 24)
    {x : finiteModeDomain (coreBasis e)}
    (hP : RealCoeff ((coreRepBasis e).equiv.symm x)) :
    ‖((magOps (coreRepBasis e) (fun _ _ _ => (0 : ℝ)) m x :
        finiteModeDomain (coreBasis e)) : L2d 99)‖ ^ 2
      ≤ 81 * (Real.sqrt 3 * ‖pgLp (1 : MvPolynomial (Fin 99) ℂ)‖)
        * ‖pgLp (((coreRepBasis e).equiv.symm x) * ((coreRepBasis e).equiv.symm x))‖ := by
  have hcoe : ((magOps (coreRepBasis e) (fun _ _ _ => (0 : ℝ)) m x :
      finiteModeDomain (coreBasis e)) : L2d 99)
      = pgLp (magPoly (fun _ _ _ => (0 : ℝ)) (decodeSpace m) (decodeColor m)
          * (coreRepBasis e).equiv.symm x) := by
    rw [magOps, CoreRep.coe_op, mulOp_apply]
  rw [hcoe]
  exact norm_magPoly_zero_mul_le (decodeSpace m) (decodeColor m) hP

end GeneralStateMagnetic

/-! ## The abelian Yang–Mills energy of the product state -/

theorem idxA_lt (j : Fin 3) (a : Fin 8) : ((idxA j a : Fin 99) : ℕ) < 27 := by
  have hj : (j : ℕ) < 3 := j.isLt
  have ha : (a : ℕ) < 8 := a.isLt
  simp only [idxA]
  omega

theorem idxD_ge (j k : Fin 3) (a : Fin 8) : 27 ≤ ((idxD j k a : Fin 99) : ℕ) := by
  simp only [idxD]
  omega

/-- The parameter assignment: the *wide* squeezing parameter in the `3 + 24` spatial and field
coordinates, the *narrow* one in the `72` derivative coordinates. -/
def vsel (v₁ v₂ : ℝ) (j : Fin 99) : ℝ := if (j : ℕ) < 27 then v₁ else v₂

/-- The truncation order attached to each coordinate by `vsel`. -/
def Msel (M₁ M₂ : ℕ) (j : Fin 99) : ℕ := if (j : ℕ) < 27 then M₁ else M₂

theorem vsel_idxA (v₁ v₂ : ℝ) (j : Fin 3) (a : Fin 8) : vsel v₁ v₂ (idxA j a) = v₁ :=
  if_pos (idxA_lt j a)

theorem Msel_idxA (M₁ M₂ : ℕ) (j : Fin 3) (a : Fin 8) : Msel M₁ M₂ (idxA j a) = M₁ :=
  if_pos (idxA_lt j a)

theorem vsel_idxD (v₁ v₂ : ℝ) (j k : Fin 3) (a : Fin 8) : vsel v₁ v₂ (idxD j k a) = v₂ :=
  if_neg (by have := idxD_ge j k a; omega)

theorem Msel_idxD (M₁ M₂ : ℕ) (j k : Fin 3) (a : Fin 8) : Msel M₁ M₂ (idxD j k a) = M₂ :=
  if_neg (by have := idxD_ge j k a; omega)

/-- A square bound transfers to a bound on the norms. -/
theorem le_of_sq_le {a t b : ℝ} (ht : 0 ≤ t) (hb : 0 ≤ b)
    (h : a ^ 2 ≤ t ^ 2 * b ^ 2) : a ≤ t * b := by
  have h' : a ^ 2 ≤ (t * b) ^ 2 := by rw [mul_pow]; exact h
  exact le_of_sq_le_sq h' (by positivity)

set_option maxHeartbeats 2000000 in
-- The proof assembles 24 momentum and 24 magnetic coordinate bounds inside the 99-variable
-- Gauss-polynomial core, so the elaboration exceeds the default heartbeat budget.
/-- **The quadratic form of the abelian gauge-fixed Yang–Mills Hamiltonian has infimum `0` on
the Gauss–polynomial core.**  For every `ε > 0` there is a nonzero core state whose energy is
at most `ε‖x‖²`. -/
theorem exists_core_state_small_energy (e : ℕ ≃ (Fin 99 →₀ ℕ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ x : finiteModeDomain (coreBasis e), ((x : L2d 99) ≠ 0) ∧
      quadForm (ymHamiltonian (coreRepBasis e) (fun _ _ _ => (0 : ℝ))) x
        ≤ ε * ‖(x : L2d 99)‖ ^ 2 := by
  classical
  obtain ⟨v₁, M₁, -, h₁⟩ := exists_momentum_small (ε := ε / 24) (by positivity)
  obtain ⟨v₂, M₂, -, h₂⟩ := exists_position_small (ε := ε / 2000) (by positivity)
  set vf : Fin 99 → ℝ := vsel v₁ v₂ with hvf
  set Mf : Fin 99 → ℕ := Msel M₁ M₂ with hMf
  set P : MvPolynomial (Fin 99) ℂ := bigP vf Mf with hP
  set x : finiteModeDomain (coreBasis e) := (coreRepBasis e).equiv P with hx
  have hxc : ((x : finiteModeDomain (coreBasis e)) : L2d 99) = pgLp P :=
    (coreRepBasis e).coe_equiv P
  have hxs : (coreRepBasis e).equiv.symm x = P := LinearEquiv.symm_apply_apply _ _
  have hPpos : 0 < ‖pgLp P‖ ^ 2 := norm_bigP_pos vf Mf
  -- the momentum terms
  have hpi : ∀ m : Fin 24,
      ‖((piOps (coreRepBasis e) m x : finiteModeDomain (coreBasis e)) : L2d 99)‖ ^ 2
        ≤ (ε / 24) * ‖pgLp P‖ ^ 2 := by
    intro m
    set c : Fin 99 := idxA (decodeSpace m) (decodeColor m) with hc
    have hcoe : ((piOps (coreRepBasis e) m x : finiteModeDomain (coreBasis e)) : L2d 99)
        = pgLp (momOp c P) := by
      rw [piOps, CoreRep.coe_op, hxs]
    have hmom : momOp c P
        = (-Complex.I) • ((((-(1 / 2) : ℝ)) : ℂ) • (X c * P) + (((1 : ℝ)) : ℂ) • pderiv c P) := by
      rw [momOp_apply]
      push_cast
      module
    have hnorm : ‖pgLp (momOp c P)‖
        = ‖pgLp ((((-(1 / 2) : ℝ)) : ℂ) • (X c * P) + (((1 : ℝ)) : ℂ) • pderiv c P)‖ := by
      rw [hmom, ← pgMap_apply, map_smul, pgMap_apply, norm_smul]
      simp
    rw [hcoe, hnorm]
    refine norm_op_bigP_le vf Mf c (-(1 / 2)) 1 (ε / 24) ?_
    have hv : vf c = v₁ := by rw [hvf, hc, vsel_idxA]
    have hM : Mf c = M₁ := by rw [hMf, hc, Msel_idxA]
    rw [facS, hv, hM]
    exact h₁
  -- the magnetic terms
  set t : ℝ := Real.sqrt (ε / 2000) with ht
  have ht0 : 0 ≤ t := Real.sqrt_nonneg _
  have ht2 : t ^ 2 = ε / 2000 := Real.sq_sqrt (by positivity)
  have hXD : ∀ (j k : Fin 3) (a : Fin 8),
      ‖pgLp (X (idxD j k a) * P)‖ ≤ t * ‖pgLp P‖ := by
    intro j k a
    set c : Fin 99 := idxD j k a with hc
    have hbound : ‖pgLp ((((1 : ℝ)) : ℂ) • (X c * P) + (((0 : ℝ)) : ℂ) • pderiv c P)‖ ^ 2
        ≤ (ε / 2000) * ‖pgLp P‖ ^ 2 := by
      refine norm_op_bigP_le vf Mf c 1 0 (ε / 2000) ?_
      have hv : vf c = v₂ := by rw [hvf, hc, vsel_idxD]
      have hM : Mf c = M₂ := by rw [hMf, hc, Msel_idxD]
      rw [facS, hv, hM]
      exact h₂
    have hsimp : (((1 : ℝ)) : ℂ) • (X c * P) + (((0 : ℝ)) : ℂ) • pderiv c P = X c * P := by
      push_cast
      module
    rw [hsimp] at hbound
    refine le_of_sq_le ht0 (norm_nonneg _) ?_
    rw [ht2]
    exact hbound
  have hB : ∀ m : Fin 24,
      ‖((magOps (coreRepBasis e) (fun _ _ _ => (0 : ℝ)) m x :
          finiteModeDomain (coreBasis e)) : L2d 99)‖ ^ 2
        ≤ 81 * (ε / 2000) * ‖pgLp P‖ ^ 2 := by
    intro m
    set i : Fin 3 := decodeSpace m with hi
    set a : Fin 8 := decodeColor m with ha
    have hcoe : ((magOps (coreRepBasis e) (fun _ _ _ => (0 : ℝ)) m x :
        finiteModeDomain (coreBasis e)) : L2d 99)
        = pgLp (magPoly (fun _ _ _ => (0 : ℝ)) i a * P) := by
      rw [magOps, CoreRep.coe_op, hxs, mulOp_apply]
    have hexp : magPoly (fun _ _ _ => (0 : ℝ)) i a * P
        = ∑ j : Fin 3, ∑ k : Fin 3, ((levi i j k : ℝ) : ℂ) • (X (idxD j k a) * P) := by
      rw [magPoly_abelian, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [smul_mul_assoc]
    have hsum : pgLp (∑ j : Fin 3, ∑ k : Fin 3, ((levi i j k : ℝ) : ℂ) • (X (idxD j k a) * P))
        = ∑ j : Fin 3, ∑ k : Fin 3,
            ((levi i j k : ℝ) : ℂ) • pgLp (X (idxD j k a) * P) := by
      rw [← pgMap_apply, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_smul, pgMap_apply]
    have hnorm : ‖pgLp (magPoly (fun _ _ _ => (0 : ℝ)) i a * P)‖ ≤ 9 * (t * ‖pgLp P‖) := by
      rw [hexp, hsum]
      have hstep : ∀ j : Fin 3,
          ‖∑ k : Fin 3, ((levi i j k : ℝ) : ℂ) • pgLp (X (idxD j k a) * P)‖
            ≤ 3 * (t * ‖pgLp P‖) := by
        intro j
        refine le_trans (norm_sum_le _ _) ?_
        have hterm : ∀ k : Fin 3, ‖((levi i j k : ℝ) : ℂ) • pgLp (X (idxD j k a) * P)‖
            ≤ t * ‖pgLp P‖ := by
          intro k
          rw [norm_smul]
          have h1 : ‖((levi i j k : ℝ) : ℂ)‖ ≤ 1 := by
            simpa [Complex.norm_real] using abs_levi_le_one i j k
          have h2 : ‖pgLp (X (idxD j k a) * P)‖ ≤ t * ‖pgLp P‖ := hXD j k a
          have h3 : (0 : ℝ) ≤ ‖pgLp (X (idxD j k a) * P)‖ := norm_nonneg _
          nlinarith [norm_nonneg ((((levi i j k : ℝ) : ℂ))), h3]
        calc ∑ k : Fin 3, ‖((levi i j k : ℝ) : ℂ) • pgLp (X (idxD j k a) * P)‖
            ≤ ∑ _k : Fin 3, t * ‖pgLp P‖ := Finset.sum_le_sum fun k _ => hterm k
          _ = 3 * (t * ‖pgLp P‖) := by simp
      refine le_trans (norm_sum_le _ _) ?_
      calc ∑ j : Fin 3, ‖∑ k : Fin 3, ((levi i j k : ℝ) : ℂ) • pgLp (X (idxD j k a) * P)‖
          ≤ ∑ _j : Fin 3, 3 * (t * ‖pgLp P‖) := Finset.sum_le_sum fun j _ => hstep j
        _ = 9 * (t * ‖pgLp P‖) := by simp; ring
    rw [hcoe]
    have hnn : 0 ≤ ‖pgLp (magPoly (fun _ _ _ => (0 : ℝ)) i a * P)‖ := norm_nonneg _
    have hrhs : 0 ≤ 9 * (t * ‖pgLp P‖) := by positivity
    nlinarith [hnorm, hnn, ht2, norm_nonneg (pgLp P)]
  -- assemble
  refine ⟨x, ?_, ?_⟩
  · rw [hxc]
    intro hzero
    rw [hzero] at hPpos
    simp at hPpos
  · rw [ymHamiltonian_quadForm, hxc]
    have hs1 : (∑ m : Fin 24,
        ‖((piOps (coreRepBasis e) m x : finiteModeDomain (coreBasis e)) : L2d 99)‖ ^ 2)
          ≤ 24 * ((ε / 24) * ‖pgLp P‖ ^ 2) := by
      calc (∑ m : Fin 24,
          ‖((piOps (coreRepBasis e) m x : finiteModeDomain (coreBasis e)) : L2d 99)‖ ^ 2)
          ≤ ∑ _m : Fin 24, (ε / 24) * ‖pgLp P‖ ^ 2 := Finset.sum_le_sum fun m _ => hpi m
        _ = 24 * ((ε / 24) * ‖pgLp P‖ ^ 2) := by simp
    have hs2 : (∑ m : Fin 24,
        ‖((magOps (coreRepBasis e) (fun _ _ _ => (0 : ℝ)) m x :
            finiteModeDomain (coreBasis e)) : L2d 99)‖ ^ 2)
          ≤ 24 * (81 * (ε / 2000) * ‖pgLp P‖ ^ 2) := by
      calc (∑ m : Fin 24,
          ‖((magOps (coreRepBasis e) (fun _ _ _ => (0 : ℝ)) m x :
              finiteModeDomain (coreBasis e)) : L2d 99)‖ ^ 2)
          ≤ ∑ _m : Fin 24, 81 * (ε / 2000) * ‖pgLp P‖ ^ 2 := Finset.sum_le_sum fun m _ => hB m
        _ = 24 * (81 * (ε / 2000) * ‖pgLp P‖ ^ 2) := by simp
    nlinarith [hs1, hs2, hPpos]

/-- **The abelian one-particle form gap fails.**  For every `μ > 0` the hypothesis consumed by
`BookProof.YangMillsFockGapChain.ym_fock_mass_gap_of_one_particle_form_gap` is false when the
structure constants vanish. -/
theorem ym_abelian_no_one_particle_form_gap (e : ℕ ≃ (Fin 99 →₀ ℕ)) {mu : ℝ} (hmu : 0 < mu) :
    ¬ ∀ x : finiteModeDomain (coreBasis e),
      mu * ‖(x : L2d 99)‖ ^ 2
        ≤ quadForm (ymHamiltonian (coreRepBasis e) (fun _ _ _ => (0 : ℝ))) x := by
  intro hgap
  obtain ⟨x, hx0, hxle⟩ := exists_core_state_small_energy e (ε := mu / 2) (by positivity)
  have hnorm : 0 < ‖(x : L2d 99)‖ ^ 2 := by
    have : (0 : ℝ) < ‖(x : L2d 99)‖ := norm_pos_iff.mpr hx0
    positivity
  have h := hgap x
  nlinarith [h, hxle, hnorm]

/-! ## The colour-`a₀` magnetic energy against an arbitrary remainder

The narrowing estimate is stated on the full squeezed product, one squeezed factor in every
coordinate.  Its proof uses only the nine coordinates that carry `B_{ia}`, so the other ninety can
be replaced by an arbitrary polynomial: the colour-`a₀` magnetic energy stays bounded by `81 s`
times the state's squared norm however the remaining coordinates are chosen.  That is the coupling
between the two energies — with the exact split
`⟪x, H₁x⟫ = restForm x + ½ Σ_{colour a₀} ‖B_m x‖²` the total reads as the remaining colours'
energy plus an addend bounded uniformly in the remainder.  It is a bound, not additivity: nothing
here identifies the remainder with the bottom of `restForm`.
-/

section RemainderCoupling

variable (vf : Fin 99 → ℝ) (Mf : Fin 99 → ℕ)

/-- The nine derivative coordinates that carry the colour-`a` magnetic field. -/
def nineCoords (a : Fin 8) : Finset (Fin 99) :=
  (Finset.univ : Finset (Fin 3 × Fin 3)).image fun p => idxD p.1 p.2 a

theorem mem_nineCoords (a : Fin 8) (j k : Fin 3) : idxD j k a ∈ nineCoords a :=
  Finset.mem_image.mpr ⟨(j, k), Finset.mem_univ _, rfl⟩

/-- A product of squeezed factors over coordinates outside `S` is independent of every coordinate
of `S`. -/
theorem pderiv_prod_compl_facW {S : Finset (Fin 99)} {d : Fin 99} (hd : d ∈ S) :
    pderiv d (∏ e ∈ Sᶜ, facW vf Mf e) = 0 := by
  refine pderiv_prod_eq_zero fun e he => ?_
  exact (coordFactor_facW vf Mf e).1 d (fun h => Finset.mem_compl.1 he (h ▸ hd))

/-- The squeezed factor of coordinate `c` replaced by its `X`-multiple — still a coordinate factor,
with the `X`-cost as its constant. -/
def facWReplace (c : Fin 99) (d : Fin 99) : MvPolynomial (Fin 99) ℂ :=
  if d = c then coordCombo c (opCoef 1 0 (vf c) (Mf c)) 1 (Mf c) else facW vf Mf d

/-- The constant attached to `facWReplace`. -/
def facSReplace (c : Fin 99) (d : Fin 99) : ℝ :=
  if d = c then coordComboSum (opCoef 1 0 (vf c) (Mf c)) 1 (Mf c) else facS vf Mf d

theorem coordFactor_facWReplace (c d : Fin 99) :
    CoordFactor d (facWReplace vf Mf c d) (facSReplace vf Mf c d) := by
  unfold facWReplace facSReplace
  by_cases h : d = c
  · rw [if_pos h, if_pos h, h]
    exact coordFactor_coordCombo c (opCoef 1 0 (vf c) (Mf c)) 1 (Mf c)
  · rw [if_neg h, if_neg h]
    exact coordFactor_facW vf Mf d

theorem realCoeff_facWReplace (c d : Fin 99) : RealCoeff (facWReplace vf Mf c d) := by
  unfold facWReplace
  by_cases h : d = c
  · rw [if_pos h]
    exact realCoeff_coordCombo c _ _ _
  · rw [if_neg h]
    exact realCoeff_facW vf Mf d

/-- **The norm of a product of coordinate factors against an arbitrary remainder.**  For coordinate
factors in a finite set of coordinates and any real-coefficient remainder independent of them, the
squared norm is the product of the factors' constants times the remainder's squared norm. -/
theorem norm_prod_coordFactor_mul_rest_sq {S : Finset (Fin 99)}
    {W : Fin 99 → MvPolynomial (Fin 99) ℂ} {σ : Fin 99 → ℝ}
    (hW : ∀ d ∈ S, CoordFactor d (W d) (σ d))
    (hRealW : ∀ d ∈ S, RealCoeff (W d))
    {R : MvPolynomial (Fin 99) ℂ} (hReal : RealCoeff R)
    (hR : ∀ d ∈ S, pderiv d R = 0) :
    ‖pgLp ((∏ d ∈ S, W d) * R)‖ ^ 2 = (∏ d ∈ S, σ d) * ‖pgLp R‖ ^ 2 := by
  have hRR : ∀ d ∈ S, pderiv d (R * R) = 0 := by
    intro d hd
    rw [Derivation.leibniz, hR d hd]
    simp
  have h := gaussInt_prod_coordFactor (S := S) (W := W) (s := σ) hW hRR
  have hgR : gaussInt (R * R) = ((‖pgLp R‖ ^ 2 : ℝ) : ℂ) := by
    have hin : (inner ℂ (pgLp R) (pgLp R) : ℂ) = gaussInt (starP R * R) :=
      inner_pgLp_pgLp R R
    rw [show starP R = R from hReal] at hin
    rw [← hin, inner_self_eq_norm_sq_to_K]
    norm_cast
  refine norm_pgLp_sq ((realCoeff_prod hRealW).mul hReal) ?_
  have hring : ((∏ d ∈ S, W d) * R) * ((∏ d ∈ S, W d) * R)
      = (∏ d ∈ S, W d) * ((∏ d ∈ S, W d) * (R * R)) := by ring
  rw [hring, h, hgR]
  push_cast
  ring

/-- The product state split at the nine colour-`a` coordinates. -/
theorem bigP_mul_eq_prod_nine (a : Fin 8) (R : MvPolynomial (Fin 99) ℂ) :
    bigP vf Mf * R = (∏ d ∈ nineCoords a, facW vf Mf d)
      * ((∏ e ∈ (nineCoords a)ᶜ, facW vf Mf e) * R) := by
  rw [bigP, ← Finset.prod_mul_prod_compl (nineCoords a) (fun d => facW vf Mf d)]
  ring

/-- The `X`-multiple of the product state, split the same way with the `c`-th factor replaced. -/
theorem X_mul_bigP_eq_prod_replace {c : Fin 99} {a : Fin 8} (hcS : c ∈ nineCoords a)
    (R : MvPolynomial (Fin 99) ℂ) :
    X c * (bigP vf Mf * R)
      = (∏ d ∈ nineCoords a, facWReplace vf Mf c d)
        * ((∏ e ∈ (nineCoords a)ᶜ, facW vf Mf e) * R) := by
  have hop := op_bigP (d := 99) vf Mf c 1 0
  simp only [Complex.ofReal_one, Complex.ofReal_zero, one_smul, zero_smul, add_zero] at hop
  have hcompl : (∏ e ∈ (nineCoords a)ᶜ, facWReplace vf Mf c e)
      = ∏ e ∈ (nineCoords a)ᶜ, facW vf Mf e := by
    refine Finset.prod_congr rfl fun e he => ?_
    have hne : e ≠ c := fun h => Finset.mem_compl.1 he (h ▸ hcS)
    simp [facWReplace, hne]
  have huniv : (∏ d, facWReplace vf Mf c d)
      = coordCombo c (opCoef 1 0 (vf c) (Mf c)) 1 (Mf c)
        * ∏ d ∈ Finset.univ.erase c, facW vf Mf d := by
    have herase : (∏ d ∈ Finset.univ.erase c, facWReplace vf Mf c d)
        = ∏ d ∈ Finset.univ.erase c, facW vf Mf d := by
      refine Finset.prod_congr rfl fun d hd => ?_
      have hne : d ≠ c := (Finset.mem_erase.1 hd).1
      simp [facWReplace, hne]
    rw [← Finset.mul_prod_erase Finset.univ (fun d => facWReplace vf Mf c d)
      (Finset.mem_univ c), herase]
    simp [facWReplace]
  have hperm : (∏ d ∈ nineCoords a, facWReplace vf Mf c d)
      * ((∏ e ∈ (nineCoords a)ᶜ, facW vf Mf e) * R)
      = (∏ d, facWReplace vf Mf c d) * R := by
    rw [← hcompl, ← mul_assoc, Finset.prod_mul_prod_compl]
  rw [hperm, huniv, ← mul_assoc, hop]

/-- **The squared norm of the product state against an arbitrary remainder.** -/
theorem norm_bigP_mul_rest_sq (a : Fin 8) {R : MvPolynomial (Fin 99) ℂ} (hReal : RealCoeff R)
    (hR : ∀ d ∈ nineCoords a, pderiv d R = 0) :
    ‖pgLp (bigP vf Mf * R)‖ ^ 2
      = (∏ d ∈ nineCoords a, facS vf Mf d)
        * ‖pgLp ((∏ e ∈ (nineCoords a)ᶜ, facW vf Mf e) * R)‖ ^ 2 := by
  rw [bigP_mul_eq_prod_nine]
  refine norm_prod_coordFactor_mul_rest_sq (W := facW vf Mf) (σ := facS vf Mf)
    (fun d _ => coordFactor_facW vf Mf d) (fun d _ => realCoeff_facW vf Mf d) ?_ ?_
  · exact (realCoeff_prod (fun e _ => realCoeff_facW vf Mf e)).mul hReal
  · intro d hd
    simp [Derivation.leibniz, pderiv_prod_compl_facW vf Mf hd, hR d hd]

/-- **The squared norm of the `X`-multiple against an arbitrary remainder.** -/
theorem norm_X_mul_bigP_rest_sq {c : Fin 99} {a : Fin 8} (hcS : c ∈ nineCoords a)
    {R : MvPolynomial (Fin 99) ℂ} (hReal : RealCoeff R)
    (hR : ∀ d ∈ nineCoords a, pderiv d R = 0) :
    ‖pgLp (X c * (bigP vf Mf * R))‖ ^ 2
      = (∏ d ∈ nineCoords a, facSReplace vf Mf c d)
        * ‖pgLp ((∏ e ∈ (nineCoords a)ᶜ, facW vf Mf e) * R)‖ ^ 2 := by
  rw [X_mul_bigP_eq_prod_replace vf Mf hcS]
  refine norm_prod_coordFactor_mul_rest_sq (W := facWReplace vf Mf c)
    (σ := facSReplace vf Mf c) (fun d _ => coordFactor_facWReplace vf Mf c d)
    (fun d _ => realCoeff_facWReplace vf Mf c d) ?_ ?_
  · exact (realCoeff_prod (fun e _ => realCoeff_facW vf Mf e)).mul hReal
  · intro d hd
    simp [Derivation.leibniz, pderiv_prod_compl_facW vf Mf hd, hR d hd]

/-- The abelian magnetic component expanded into its nine coordinate multiplications, with the
state left arbitrary. -/
theorem magPoly_zero_mul_eq_sum (i : Fin 3) (a : Fin 8) (P : MvPolynomial (Fin 99) ℂ) :
    magPoly (fun _ _ _ => (0 : ℝ)) i a * P
      = ∑ j : Fin 3, ∑ k : Fin 3, ((levi i j k : ℝ) : ℂ) • (X (idxD j k a) * P) := by
  rw [magPoly_abelian, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [smul_mul_assoc]

set_option maxHeartbeats 2000000 in
-- The nine-coordinate product factors and the two norm identities exceed the default budget.
/-- **The narrowing estimate against an arbitrary remainder.**  If each of the nine coordinates
carrying `B_{ia}` costs at most `s` times its own factor's weight, then the component's form is at
most `9 √s` times the state's norm — for a state made of the squeezed `a`-factors times *any*
real-coefficient polynomial independent of those nine coordinates. -/
theorem norm_magPoly_zero_mul_bigP_mul_le (i : Fin 3) (a : Fin 8) {s : ℝ} (hs : 0 ≤ s)
    (hX : ∀ j k : Fin 3,
      coordComboSum (opCoef 1 0 (vf (idxD j k a)) (Mf (idxD j k a))) 1 (Mf (idxD j k a))
        ≤ s * facS vf Mf (idxD j k a))
    {R : MvPolynomial (Fin 99) ℂ} (hReal : RealCoeff R)
    (hR : ∀ j k : Fin 3, pderiv (idxD j k a) R = 0) :
    ‖pgLp (magPoly (fun _ _ _ => (0 : ℝ)) i a * (bigP vf Mf * R))‖
      ≤ 9 * (Real.sqrt s * ‖pgLp (bigP vf Mf * R)‖) := by
  have hR9 : ∀ d ∈ nineCoords a, pderiv d R = 0 := by
    intro d hd
    obtain ⟨p, -, hp⟩ := Finset.mem_image.1 hd
    rw [← hp]
    exact hR p.1 p.2
  have hcoord : ∀ j k : Fin 3,
      ‖pgLp (X (idxD j k a) * (bigP vf Mf * R))‖
        ≤ Real.sqrt s * ‖pgLp (bigP vf Mf * R)‖ := by
    intro j k
    have hA := norm_bigP_mul_rest_sq vf Mf a hReal hR9
    have hB := norm_X_mul_bigP_rest_sq vf Mf (mem_nineCoords a j k) hReal hR9
    have herase : (∏ d ∈ (nineCoords a).erase (idxD j k a), facSReplace vf Mf (idxD j k a) d)
        = ∏ d ∈ (nineCoords a).erase (idxD j k a), facS vf Mf d := by
      refine Finset.prod_congr rfl fun d hd => ?_
      have hne : d ≠ idxD j k a := (Finset.mem_erase.1 hd).1
      simp [facSReplace, hne]
    have hsplit : (∏ d ∈ nineCoords a, facSReplace vf Mf (idxD j k a) d)
        = coordComboSum (opCoef 1 0 (vf (idxD j k a)) (Mf (idxD j k a))) 1 (Mf (idxD j k a))
          * ∏ d ∈ (nineCoords a).erase (idxD j k a), facS vf Mf d := by
      rw [← Finset.mul_prod_erase (nineCoords a)
        (fun d => facSReplace vf Mf (idxD j k a) d) (mem_nineCoords a j k), herase]
      simp [facSReplace]
    have hsplitS : (∏ d ∈ nineCoords a, facS vf Mf d)
        = facS vf Mf (idxD j k a)
          * ∏ d ∈ (nineCoords a).erase (idxD j k a), facS vf Mf d :=
      (Finset.mul_prod_erase (nineCoords a) (fun d => facS vf Mf d)
        (mem_nineCoords a j k)).symm
    have hrest : 0 ≤ ∏ d ∈ (nineCoords a).erase (idxD j k a), facS vf Mf d :=
      Finset.prod_nonneg fun d _ => (facS_pos vf Mf d).le
    have hprod_le : (∏ d ∈ nineCoords a, facSReplace vf Mf (idxD j k a) d)
        ≤ s * ∏ d ∈ nineCoords a, facS vf Mf d := by
      rw [hsplit, hsplitS]
      nlinarith [mul_le_mul_of_nonneg_right (hX j k) hrest]
    have hsq : ‖pgLp (X (idxD j k a) * (bigP vf Mf * R))‖ ^ 2
        ≤ s * ‖pgLp (bigP vf Mf * R)‖ ^ 2 := by
      rw [hA, hB]
      nlinarith [hprod_le,
        sq_nonneg (‖pgLp ((∏ e ∈ (nineCoords a)ᶜ, facW vf Mf e) * R)‖)]
    refine le_of_sq_le (Real.sqrt_nonneg s) (norm_nonneg _) ?_
    rw [Real.sq_sqrt hs]
    exact hsq
  have hexp : magPoly (fun _ _ _ => (0 : ℝ)) i a * (bigP vf Mf * R)
      = ∑ j : Fin 3, ∑ k : Fin 3,
          ((levi i j k : ℝ) : ℂ) • (X (idxD j k a) * (bigP vf Mf * R)) :=
    magPoly_zero_mul_eq_sum i a (bigP vf Mf * R)
  have hsum : pgLp (∑ j : Fin 3, ∑ k : Fin 3,
        ((levi i j k : ℝ) : ℂ) • (X (idxD j k a) * (bigP vf Mf * R)))
      = ∑ j : Fin 3, ∑ k : Fin 3,
          ((levi i j k : ℝ) : ℂ) • pgLp (X (idxD j k a) * (bigP vf Mf * R)) := by
    rw [← pgMap_apply, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, pgMap_apply]
  rw [hexp, hsum]
  calc ‖∑ j : Fin 3, ∑ k : Fin 3,
        ((levi i j k : ℝ) : ℂ) • pgLp (X (idxD j k a) * (bigP vf Mf * R))‖
      ≤ ∑ j : Fin 3, ‖∑ k : Fin 3,
          ((levi i j k : ℝ) : ℂ) • pgLp (X (idxD j k a) * (bigP vf Mf * R))‖ :=
        norm_sum_le _ _
    _ ≤ ∑ j : Fin 3, ∑ k : Fin 3,
        ‖((levi i j k : ℝ) : ℂ) • pgLp (X (idxD j k a) * (bigP vf Mf * R))‖ :=
        Finset.sum_le_sum fun j _ => norm_sum_le _ _
    _ ≤ ∑ _j : Fin 3, ∑ _k : Fin 3,
        Real.sqrt s * ‖pgLp (bigP vf Mf * R)‖ := by
        refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => ?_
        rw [norm_smul]
        have h1 : ‖((levi i j k : ℝ) : ℂ)‖ ≤ 1 := by
          simpa [Complex.norm_real] using abs_levi_le_one i j k
        have h2 : (0 : ℝ) ≤ ‖pgLp (X (idxD j k a) * (bigP vf Mf * R))‖ := norm_nonneg _
        calc ‖((levi i j k : ℝ) : ℂ)‖ * ‖pgLp (X (idxD j k a) * (bigP vf Mf * R))‖
            ≤ 1 * ‖pgLp (X (idxD j k a) * (bigP vf Mf * R))‖ :=
              mul_le_mul_of_nonneg_right h1 h2
          _ ≤ Real.sqrt s * ‖pgLp (bigP vf Mf * R)‖ := by
              rw [one_mul]
              exact hcoord j k
    _ = 9 * (Real.sqrt s * ‖pgLp (bigP vf Mf * R)‖) := by
        simp [Finset.sum_const, Finset.card_univ]
        ring

set_option maxHeartbeats 2000000 in
-- The three-component sum reuses the nine-coordinate estimate three times.
/-- **The coupling bound: the colour-`a₀` magnetic energy adds to an arbitrary remainder.**  Half
the sum of the three colour-`a₀` magnetic squares is at most `(243 / 2) s` times the squared norm,
for a state made of the squeezed `a₀` factors times any real-coefficient remainder independent of
the nine `a₀` coordinates.  With the exact split of `quadForm_ymHamiltonian_eq_restForm_add` this
says the total form is the remaining colours' energy plus an addend controlled by the narrowness
`s` alone. -/
theorem magForm_zero_bigP_mul_le (a : Fin 8) {s : ℝ} (hs : 0 ≤ s)
    (hX : ∀ j k : Fin 3,
      coordComboSum (opCoef 1 0 (vf (idxD j k a)) (Mf (idxD j k a))) 1 (Mf (idxD j k a))
        ≤ s * facS vf Mf (idxD j k a))
    {R : MvPolynomial (Fin 99) ℂ} (hReal : RealCoeff R)
    (hR : ∀ j k : Fin 3, pderiv (idxD j k a) R = 0) :
    1 / 2 * (∑ i : Fin 3,
        ‖pgLp (magPoly (fun _ _ _ => (0 : ℝ)) i a * (bigP vf Mf * R))‖ ^ 2)
      ≤ 243 / 2 * s * ‖pgLp (bigP vf Mf * R)‖ ^ 2 := by
  have hterm : ∀ i : Fin 3,
      ‖pgLp (magPoly (fun _ _ _ => (0 : ℝ)) i a * (bigP vf Mf * R))‖ ^ 2
        ≤ (9 * (Real.sqrt s * ‖pgLp (bigP vf Mf * R)‖)) ^ 2 := by
    intro i
    exact pow_le_pow_left₀ (norm_nonneg _)
      (norm_magPoly_zero_mul_bigP_mul_le vf Mf i a hs hX hReal hR) 2
  calc 1 / 2 * (∑ i : Fin 3,
        ‖pgLp (magPoly (fun _ _ _ => (0 : ℝ)) i a * (bigP vf Mf * R))‖ ^ 2)
      ≤ 1 / 2 * (∑ _i : Fin 3,
          (9 * (Real.sqrt s * ‖pgLp (bigP vf Mf * R)‖)) ^ 2) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hterm i) (by norm_num)
    _ = 243 / 2 * s * ‖pgLp (bigP vf Mf * R)‖ ^ 2 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have h2 : (9 * (Real.sqrt s * ‖pgLp (bigP vf Mf * R)‖)) ^ 2
            = 81 * s * ‖pgLp (bigP vf Mf * R)‖ ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt hs]
          ring
        rw [h2]
        ring

end RemainderCoupling

/-! ## The cross-term (finite-sum) version of the coupling bound

`magForm_zero_bigP_mul_le` bounds the colour-`a₀` magnetic energy of a *single* product state.  A
general core state is a finite sum of products, and the form of a sum carries the cross terms
between its summands — the obstruction §7d of `ChapterYangMillsFockGapChain` names.  The sum does
not escape the estimate: the single-product bound is uniform in the remainder, so it applies to
every summand, and the cross terms cost exactly the number of summands.  For a finite family of
remainders independent of the nine `a₀` coordinates,

`½ Σ_i ‖B_{ia}(φ Σ_j R_j)‖² ≤ (card S) · (243/2) s · Σ_j ‖φ R_j‖²`.

The factor `card S` is why this is a *bound* and not the additivity the equality
`ritzInf = sInf restForm` would need: it does not improve as the summands are refined. -/

section FiniteSumCoupling

variable (vf : Fin 99 → ℝ) (Mf : Fin 99 → ℕ)

set_option maxHeartbeats 2000000 in
-- the summed estimate reuses the three-component bound once per summand
/-- **The coupling bound for a finite sum of remainders.**  Half the colour-`a₀` magnetic energy of
the summed state is at most the number of summands times the sum of their individual energies. -/
theorem magForm_zero_bigP_mul_finset_le {ι : Type*} (S : Finset ι) (a : Fin 8) {s : ℝ}
    (hs : 0 ≤ s)
    (hX : ∀ j k : Fin 3,
      coordComboSum (opCoef 1 0 (vf (idxD j k a)) (Mf (idxD j k a))) 1 (Mf (idxD j k a))
        ≤ s * facS vf Mf (idxD j k a))
    (R : ι → MvPolynomial (Fin 99) ℂ) (hReal : ∀ j ∈ S, RealCoeff (R j))
    (hR : ∀ j ∈ S, ∀ k l : Fin 3, pderiv (idxD k l a) (R j) = 0) :
    1 / 2 * (∑ i : Fin 3,
        ‖pgLp (magPoly (fun _ _ _ => (0 : ℝ)) i a * (bigP vf Mf * ∑ j ∈ S, R j))‖ ^ 2)
      ≤ (S.card : ℝ) *
          (243 / 2 * s * ∑ j ∈ S, ‖pgLp (bigP vf Mf * R j)‖ ^ 2) := by
  have hsingle : ∀ j ∈ S,
      1 / 2 * (∑ i : Fin 3,
          ‖pgLp (magPoly (fun _ _ _ => (0 : ℝ)) i a * (bigP vf Mf * R j))‖ ^ 2)
        ≤ 243 / 2 * s * ‖pgLp (bigP vf Mf * R j)‖ ^ 2 :=
    fun j hj => magForm_zero_bigP_mul_le vf Mf a hs hX (hReal j hj) (hR j hj)
  -- multiplying out puts each magnetic component on the summands
  have hsplit : ∀ i : Fin 3,
      pgLp (magPoly (fun _ _ _ => (0 : ℝ)) i a * (bigP vf Mf * ∑ j ∈ S, R j))
        = ∑ j ∈ S, pgLp (magPoly (fun _ _ _ => (0 : ℝ)) i a * (bigP vf Mf * R j)) := by
    intro i
    have hpoly : magPoly (fun _ _ _ => (0 : ℝ)) i a * (bigP vf Mf * ∑ j ∈ S, R j)
        = ∑ j ∈ S, magPoly (fun _ _ _ => (0 : ℝ)) i a * (bigP vf Mf * R j) := by
      simp only [Finset.mul_sum]
    rw [hpoly, ← pgMap_apply, map_sum]
    simp [pgMap_apply]
  -- the cross terms cost the cardinality, and nothing more
  have hcs : ∀ i : Fin 3,
      ‖pgLp (magPoly (fun _ _ _ => (0 : ℝ)) i a * (bigP vf Mf * ∑ j ∈ S, R j))‖ ^ 2
        ≤ (S.card : ℝ) * ∑ j ∈ S,
            ‖pgLp (magPoly (fun _ _ _ => (0 : ℝ)) i a * (bigP vf Mf * R j))‖ ^ 2 := by
    intro i
    have h1 : ‖∑ j ∈ S, pgLp (magPoly (fun _ _ _ => (0 : ℝ)) i a *
          (bigP vf Mf * R j))‖
        ≤ ∑ j ∈ S, ‖pgLp (magPoly (fun _ _ _ => (0 : ℝ)) i a * (bigP vf Mf * R j))‖ :=
      norm_sum_le _ _
    have h2 : ‖∑ j ∈ S, pgLp (magPoly (fun _ _ _ => (0 : ℝ)) i a *
          (bigP vf Mf * R j))‖ ^ 2
        ≤ (∑ j ∈ S, ‖pgLp (magPoly (fun _ _ _ => (0 : ℝ)) i a *
            (bigP vf Mf * R j))‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h1 2
    have h3 := Finset.sum_mul_sq_le_sq_mul_sq S
      (fun j => ‖pgLp (magPoly (fun _ _ _ => (0 : ℝ)) i a * (bigP vf Mf * R j))‖)
      (fun _ => (1 : ℝ))
    simp only [mul_one, one_pow, Finset.sum_const, nsmul_eq_mul] at h3
    rw [hsplit i]
    refine h2.trans ?_
    simpa [mul_comm] using h3
  calc 1 / 2 * (∑ i : Fin 3,
        ‖pgLp (magPoly (fun _ _ _ => (0 : ℝ)) i a * (bigP vf Mf * ∑ j ∈ S, R j))‖ ^ 2)
      ≤ 1 / 2 * (∑ i : Fin 3, (S.card : ℝ) * ∑ j ∈ S,
          ‖pgLp (magPoly (fun _ _ _ => (0 : ℝ)) i a * (bigP vf Mf * R j))‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hcs i) (by norm_num)
    _ = (S.card : ℝ) * (1 / 2 * ∑ i : Fin 3, ∑ j ∈ S,
          ‖pgLp (magPoly (fun _ _ _ => (0 : ℝ)) i a * (bigP vf Mf * R j))‖ ^ 2) := by
        rw [← Finset.mul_sum]
        ring
    _ = (S.card : ℝ) * (1 / 2 * ∑ j ∈ S, ∑ i : Fin 3,
          ‖pgLp (magPoly (fun _ _ _ => (0 : ℝ)) i a * (bigP vf Mf * R j))‖ ^ 2) := by
        rw [Finset.sum_comm]
    _ ≤ (S.card : ℝ) *
          ∑ j ∈ S, (243 / 2 * s * ‖pgLp (bigP vf Mf * R j)‖ ^ 2) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun j hj => hsingle j hj
    _ = (S.card : ℝ) *
          (243 / 2 * s * ∑ j ∈ S, ‖pgLp (bigP vf Mf * R j)‖ ^ 2) := by
        conv_rhs => rw [Finset.mul_sum]

/-- **Pairwise orthogonal summands add in squares.**  When the Gaussian inner products of distinct
summands vanish, the cross terms of the squared norm are absent and the square of the norm of the
sum is the sum of the squares.  This is the hypothesis under which the finite-sum coupling below
costs `1` instead of the number of summands. -/
theorem norm_sum_sq_of_pairwise_orthogonal {ι : Type*} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (S : Finset ι) (v : ι → E)
    (h : ∀ j ∈ S, ∀ k ∈ S, j ≠ k → inner ℂ (v j) (v k) = 0) :
    ‖∑ j ∈ S, v j‖ ^ 2 = ∑ j ∈ S, ‖v j‖ ^ 2 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      have horth : inner ℂ (v a) (∑ k ∈ S, v k) = 0 := by
        rw [inner_sum]
        exact Finset.sum_eq_zero fun k hk =>
          h a (Finset.mem_insert_self a S) k (Finset.mem_insert_of_mem hk)
            (fun hka => ha (hka ▸ hk))
      have hstep : ‖v a + ∑ k ∈ S, v k‖ ^ 2 = ‖v a‖ ^ 2 + ‖∑ k ∈ S, v k‖ ^ 2 := by
        rw [pow_two, pow_two, pow_two,
          norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth]
      rw [hstep, ih fun j hj k hk hjk =>
        h j (Finset.mem_insert_of_mem hj) k (Finset.mem_insert_of_mem hk) hjk]

set_option maxHeartbeats 2000000 in
-- the summed estimate reuses the three-component bound once per summand
/-- **The coupling bound for an orthogonal finite sum: the constant is `1`, not `card S`.**  If the
magnetic images of the summands are pairwise orthogonal in the Gaussian inner product, the cross
terms of the finite-sum bound vanish and
`½ Σ_i ‖B_{ia}(φ Σ_j R_j)‖² ≤ (243/2) s Σ_j ‖φ R_j‖²`.  For a family of at least two summands this
is strictly below the `card S` that `magForm_zero_bigP_mul_finset_le` costs. -/
theorem magForm_zero_bigP_mul_finset_orthogonal_le {ι : Type*} (S : Finset ι) (a : Fin 8) {s : ℝ}
    (hs : 0 ≤ s)
    (hX : ∀ j k : Fin 3,
      coordComboSum (opCoef 1 0 (vf (idxD j k a)) (Mf (idxD j k a))) 1 (Mf (idxD j k a))
        ≤ s * facS vf Mf (idxD j k a))
    (R : ι → MvPolynomial (Fin 99) ℂ) (hReal : ∀ j ∈ S, RealCoeff (R j))
    (hR : ∀ j ∈ S, ∀ k l : Fin 3, pderiv (idxD k l a) (R j) = 0)
    (hOrth : ∀ i : Fin 3, ∀ j ∈ S, ∀ k ∈ S, j ≠ k →
      inner ℂ (pgLp (magPoly (fun _ _ _ => (0 : ℝ)) i a * (bigP vf Mf * R j)))
        (pgLp (magPoly (fun _ _ _ => (0 : ℝ)) i a * (bigP vf Mf * R k))) = 0) :
    1 / 2 * (∑ i : Fin 3,
        ‖pgLp (magPoly (fun _ _ _ => (0 : ℝ)) i a * (bigP vf Mf * ∑ j ∈ S, R j))‖ ^ 2)
      ≤ 243 / 2 * s * ∑ j ∈ S, ‖pgLp (bigP vf Mf * R j)‖ ^ 2 := by
  have hsingle : ∀ j ∈ S,
      1 / 2 * (∑ i : Fin 3,
          ‖pgLp (magPoly (fun _ _ _ => (0 : ℝ)) i a * (bigP vf Mf * R j))‖ ^ 2)
        ≤ 243 / 2 * s * ‖pgLp (bigP vf Mf * R j)‖ ^ 2 :=
    fun j hj => magForm_zero_bigP_mul_le vf Mf a hs hX (hReal j hj) (hR j hj)
  have hsplit : ∀ i : Fin 3,
      pgLp (magPoly (fun _ _ _ => (0 : ℝ)) i a * (bigP vf Mf * ∑ j ∈ S, R j))
        = ∑ j ∈ S, pgLp (magPoly (fun _ _ _ => (0 : ℝ)) i a * (bigP vf Mf * R j)) := by
    intro i
    have hpoly : magPoly (fun _ _ _ => (0 : ℝ)) i a * (bigP vf Mf * ∑ j ∈ S, R j)
        = ∑ j ∈ S, magPoly (fun _ _ _ => (0 : ℝ)) i a * (bigP vf Mf * R j) := by
      simp only [Finset.mul_sum]
    rw [hpoly, ← pgMap_apply, map_sum]
    simp [pgMap_apply]
  -- orthogonality removes the cross terms: the norm adds in squares
  have hsq : ∀ i : Fin 3,
      ‖pgLp (magPoly (fun _ _ _ => (0 : ℝ)) i a * (bigP vf Mf * ∑ j ∈ S, R j))‖ ^ 2
        = ∑ j ∈ S,
            ‖pgLp (magPoly (fun _ _ _ => (0 : ℝ)) i a * (bigP vf Mf * R j))‖ ^ 2 := by
    intro i
    rw [hsplit i]
    exact norm_sum_sq_of_pairwise_orthogonal S _ (hOrth i)
  calc 1 / 2 * (∑ i : Fin 3,
        ‖pgLp (magPoly (fun _ _ _ => (0 : ℝ)) i a * (bigP vf Mf * ∑ j ∈ S, R j))‖ ^ 2)
      = 1 / 2 * (∑ i : Fin 3, ∑ j ∈ S,
          ‖pgLp (magPoly (fun _ _ _ => (0 : ℝ)) i a * (bigP vf Mf * R j))‖ ^ 2) :=
        congrArg (fun z => 1 / 2 * z) (Finset.sum_congr rfl fun i _ => hsq i)
    _ = 1 / 2 * (∑ j ∈ S, ∑ i : Fin 3,
          ‖pgLp (magPoly (fun _ _ _ => (0 : ℝ)) i a * (bigP vf Mf * R j))‖ ^ 2) := by
        rw [Finset.sum_comm]
    _ ≤ ∑ j ∈ S, (243 / 2 * s * ‖pgLp (bigP vf Mf * R j)‖ ^ 2) := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun j hj => hsingle j hj
    _ = 243 / 2 * s * ∑ j ∈ S, ‖pgLp (bigP vf Mf * R j)‖ ^ 2 := by
        rw [Finset.mul_sum]

/-! ## The cross term of a two-summand state, exactly

`magForm_zero_bigP_mul_finset_le` bounds the colour-`a₀` magnetic energy of a finite sum by
`card S` times the summed individual energies, and `magForm_zero_bigP_mul_finset_orthogonal_le`
removes the cardinality under pairwise orthogonality.  This section records what lies between
the two.  For two summands the energy of the sum is *exactly* the sum of the individual energies
plus the real part of the summed inner product of their magnetic images.  Orthogonality is
therefore sufficient but not necessary for the constant `1`: the condition the identity names is
that the cross term be non-positive, and the orthogonal case is its vanishing. -/

theorem magForm_zero_bigP_mul_pair_eq (a : Fin 8) (R₁ R₂ : MvPolynomial (Fin 99) ℂ) :
    1 / 2 * (∑ i : Fin 3,
        ‖pgLp (magPoly (fun _ _ _ => (0 : ℝ)) i a * (bigP vf Mf * (R₁ + R₂)))‖ ^ 2)
      = 1 / 2 * (∑ i : Fin 3,
            ‖pgLp (magPoly (fun _ _ _ => (0 : ℝ)) i a * (bigP vf Mf * R₁))‖ ^ 2)
          + 1 / 2 * (∑ i : Fin 3,
            ‖pgLp (magPoly (fun _ _ _ => (0 : ℝ)) i a * (bigP vf Mf * R₂))‖ ^ 2)
          + ∑ i : Fin 3,
            (inner ℂ (pgLp (magPoly (fun _ _ _ => (0 : ℝ)) i a * (bigP vf Mf * R₁)))
              (pgLp (magPoly (fun _ _ _ => (0 : ℝ)) i a * (bigP vf Mf * R₂)))).re := by
  have hsplit : ∀ i : Fin 3,
      pgLp (magPoly (fun _ _ _ => (0 : ℝ)) i a * (bigP vf Mf * (R₁ + R₂)))
        = pgLp (magPoly (fun _ _ _ => (0 : ℝ)) i a * (bigP vf Mf * R₁))
          + pgLp (magPoly (fun _ _ _ => (0 : ℝ)) i a * (bigP vf Mf * R₂)) := by
    intro i
    have hpoly : magPoly (fun _ _ _ => (0 : ℝ)) i a * (bigP vf Mf * (R₁ + R₂))
        = magPoly (fun _ _ _ => (0 : ℝ)) i a * (bigP vf Mf * R₁)
          + magPoly (fun _ _ _ => (0 : ℝ)) i a * (bigP vf Mf * R₂) := by ring
    rw [hpoly, ← pgMap_apply, map_add]
    simp [pgMap_apply]
  have hterm : ∀ i : Fin 3,
      ‖pgLp (magPoly (fun _ _ _ => (0 : ℝ)) i a * (bigP vf Mf * R₁))
        + pgLp (magPoly (fun _ _ _ => (0 : ℝ)) i a * (bigP vf Mf * R₂))‖ ^ 2
        = ‖pgLp (magPoly (fun _ _ _ => (0 : ℝ)) i a * (bigP vf Mf * R₁))‖ ^ 2
          + 2 * (inner ℂ (pgLp (magPoly (fun _ _ _ => (0 : ℝ)) i a * (bigP vf Mf * R₁)))
              (pgLp (magPoly (fun _ _ _ => (0 : ℝ)) i a * (bigP vf Mf * R₂)))).re
          + ‖pgLp (magPoly (fun _ _ _ => (0 : ℝ)) i a * (bigP vf Mf * R₂))‖ ^ 2 :=
    fun i => norm_add_sq (𝕜 := ℂ) _ _
  simp only [hsplit]
  rw [Finset.sum_congr rfl fun i _ => hterm i,
    Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

/-- **The constant `1` needs a non-positive cross term, not orthogonality.**  If the summed real
part of the inner products of the two magnetic images is `≤ 0`, the magnetic energy of the sum is
at most the sum of the two individual energies. -/
theorem magForm_zero_bigP_mul_pair_le_of_cross_nonpos (a : Fin 8)
    (R₁ R₂ : MvPolynomial (Fin 99) ℂ)
    (hcross : ∑ i : Fin 3,
      (inner ℂ (pgLp (magPoly (fun _ _ _ => (0 : ℝ)) i a * (bigP vf Mf * R₁)))
        (pgLp (magPoly (fun _ _ _ => (0 : ℝ)) i a * (bigP vf Mf * R₂)))).re ≤ 0) :
    1 / 2 * (∑ i : Fin 3,
        ‖pgLp (magPoly (fun _ _ _ => (0 : ℝ)) i a * (bigP vf Mf * (R₁ + R₂)))‖ ^ 2)
      ≤ 1 / 2 * (∑ i : Fin 3,
            ‖pgLp (magPoly (fun _ _ _ => (0 : ℝ)) i a * (bigP vf Mf * R₁))‖ ^ 2)
          + 1 / 2 * (∑ i : Fin 3,
            ‖pgLp (magPoly (fun _ _ _ => (0 : ℝ)) i a * (bigP vf Mf * R₂))‖ ^ 2) := by
  rw [magForm_zero_bigP_mul_pair_eq vf Mf a R₁ R₂]
  linarith

/-- **The two-summand coupling bound under a non-positive cross term.**  The conclusion of
`magForm_zero_bigP_mul_finset_orthogonal_le` at two summands, with orthogonality weakened to
`cross term ≤ 0`. -/
theorem magForm_zero_bigP_mul_pair_le (a : Fin 8) {s : ℝ} (hs : 0 ≤ s)
    (hX : ∀ j k : Fin 3,
      coordComboSum (opCoef 1 0 (vf (idxD j k a)) (Mf (idxD j k a))) 1 (Mf (idxD j k a))
        ≤ s * facS vf Mf (idxD j k a))
    (R₁ R₂ : MvPolynomial (Fin 99) ℂ) (hReal₁ : RealCoeff R₁) (hReal₂ : RealCoeff R₂)
    (hR₁ : ∀ j k : Fin 3, pderiv (idxD j k a) R₁ = 0)
    (hR₂ : ∀ j k : Fin 3, pderiv (idxD j k a) R₂ = 0)
    (hcross : ∑ i : Fin 3,
      (inner ℂ (pgLp (magPoly (fun _ _ _ => (0 : ℝ)) i a * (bigP vf Mf * R₁)))
        (pgLp (magPoly (fun _ _ _ => (0 : ℝ)) i a * (bigP vf Mf * R₂)))).re ≤ 0) :
    1 / 2 * (∑ i : Fin 3,
        ‖pgLp (magPoly (fun _ _ _ => (0 : ℝ)) i a * (bigP vf Mf * (R₁ + R₂)))‖ ^ 2)
      ≤ 243 / 2 * s * (‖pgLp (bigP vf Mf * R₁)‖ ^ 2 + ‖pgLp (bigP vf Mf * R₂)‖ ^ 2) := by
  refine (magForm_zero_bigP_mul_pair_le_of_cross_nonpos vf Mf a R₁ R₂ hcross).trans ?_
  have h1 := magForm_zero_bigP_mul_le vf Mf a hs hX hReal₁ hR₁
  have h2 := magForm_zero_bigP_mul_le vf Mf a hs hX hReal₂ hR₂
  linarith

end FiniteSumCoupling

/-! ## The graded dilation of the symbol

§7c of `ChapterYangMillsFockGapChain` records a hand computation that is not formalised there: the
substitution `(A, b) ↦ (λA, λ²b)` scales the momentum part of the form by `λ⁻²` and the quadratic
magnetic part by `λ⁴`, so the form along the affine graph is positive but proportional to the size
of the structure constants.  This section supplies the operator that statement is about.

The grading gives a field coordinate `A_{j,a}` weight `1` and a derivative coordinate
`∂_jA_{k,a}` weight `2` (`gradW`, with `gradW_idxA` and `gradW_idxD`), the symbol substitution
`X_c ↦ λ ^ gradW c · X_c` is the algebra endomorphism `dilPoly λ`, and its image on the core is
the `L²` operator `dilLp`.  The scaling law the form needs is the chain rule
`∂_c (dilPoly λ p) = λ ^ gradW c · dilPoly λ (∂_c p)` (`pderiv_dilPoly`), which on a weight-`2`
derivative coordinate is the `λ²` of the momentum part; for the abelian column it makes the whole
magnetic symbol homogeneous of degree `2` (`dilPoly_magPoly_zero`), hence the quadratic magnetic
energy `B_{ia}²` homogeneous of degree `4` (`dilPoly_magPoly_zero_sq`), while for `fabc ≠ 0` the
symbol also carries the degree-`3` and degree-`4` terms `∂A·A` and `A·A` and no single homogeneity
holds.

**The operator on `L²`, and its exact domain.**  `dilLp` is the same substitution read on a core
polynomial.  Its operator form is `dilOp`, a linear map on `L²` whose domain is exactly the
Gauss–polynomial core: the core is dense (`dilOp_domain_dense`) and invariant
(`dilOp_mem_core`), and no bounded operator on `L²` agrees with `dilOp` on it
(`dilOp_no_bounded_extension`) — a dilation is not measure-preserving for the Gaussian weight, so
it does not extend to the closure.  Nothing here is a statement about the spectrum, and the
minimisation along the affine graph remains the hand computation §7c records.
-/

section GradedDilation

/-- The grading of the `99` coordinates: a field coordinate `A_{j,a}` has weight `1`, a derivative
coordinate `∂_jA_{k,a}` has weight `2`. -/
def gradW (c : Fin 99) : ℕ := if (c : ℕ) < 27 then 1 else 2

theorem gradW_idxA (j : Fin 3) (a : Fin 8) : gradW (idxA j a) = 1 := by
  simp [gradW, idxA_lt]

theorem gradW_idxD (j k : Fin 3) (a : Fin 8) : gradW (idxD j k a) = 2 := by
  simp [gradW, Nat.not_lt.mpr (idxD_ge j k a)]

/-- **The graded dilation of the symbol**: the substitution `X_c ↦ t ^ gradW c · X_c`. -/
noncomputable def dilPoly (t : ℂ) :
    MvPolynomial (Fin 99) ℂ →ₐ[ℂ] MvPolynomial (Fin 99) ℂ :=
  MvPolynomial.aeval fun c => MvPolynomial.C (t ^ gradW c) * MvPolynomial.X c

theorem dilPoly_X (t : ℂ) (c : Fin 99) :
    dilPoly t (MvPolynomial.X c) = MvPolynomial.C (t ^ gradW c) * MvPolynomial.X c := by
  simp [dilPoly]

theorem dilPoly_C (t : ℂ) (a : ℂ) :
    dilPoly t (MvPolynomial.C a) = MvPolynomial.C a := by
  rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, MvPolynomial.algebraMap_eq]

/-- The dilation at `1` is the identity of the symbol algebra. -/
theorem dilPoly_one (p : MvPolynomial (Fin 99) ℂ) : dilPoly 1 p = p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [dilPoly_C]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp => rw [map_mul, hp, dilPoly_X]; simp

/-- **The dilations compose**: substituting `t` after substituting `s` is the dilation at `t * s`.
In particular `dilPoly t` and `dilPoly t⁻¹` are inverse on the symbol, so each nonzero dilation is
an algebra automorphism of the polynomial ring — the reason the substitution is reversible even
though it is unbounded on `L²` (`dilOp_no_bounded_extension`). -/
theorem dilPoly_comp (t s : ℂ) (p : MvPolynomial (Fin 99) ℂ) :
    dilPoly t (dilPoly s p) = dilPoly (t * s) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp =>
      have hR : dilPoly (t * s) (p * MvPolynomial.X i) =
          dilPoly (t * s) p *
            (MvPolynomial.C ((t * s) ^ gradW i) * MvPolynomial.X i) := by
        rw [map_mul, dilPoly_X]
      have hL : dilPoly t (dilPoly s (p * MvPolynomial.X i)) =
          dilPoly (t * s) p *
            (MvPolynomial.C (s ^ gradW i) *
              (MvPolynomial.C (t ^ gradW i) * MvPolynomial.X i)) := by
        rw [map_mul, dilPoly_X, map_mul, hp, map_mul, dilPoly_C, dilPoly_X]
      rw [hL, hR]
      congr 1
      rw [← mul_assoc, ← MvPolynomial.C_mul, ← mul_pow, mul_comm s t]

theorem dilPoly_comp_inv (t : ℂ) (ht : t ≠ 0) (p : MvPolynomial (Fin 99) ℂ) :
    dilPoly t (dilPoly t⁻¹ p) = p := by
  rw [dilPoly_comp, mul_inv_cancel₀ ht, dilPoly_one]

/-- **The chain rule for the graded dilation.**  A coordinate of weight `w` contributes the factor
`t ^ w` to its own derivative — the scaling law the momentum part of the form follows. -/
theorem pderiv_dilPoly (t : ℂ) (c : Fin 99) (p : MvPolynomial (Fin 99) ℂ) :
    pderiv c (dilPoly t p)
      = MvPolynomial.C (t ^ gradW c) * dilPoly t (pderiv c p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [map_add, hp, hq, mul_add]
  | mul_X p i hp =>
      have key : MvPolynomial.C (t ^ gradW i) * pderiv c (MvPolynomial.X i)
          = MvPolynomial.C (t ^ gradW c) *
              dilPoly t (pderiv c (MvPolynomial.X i)) := by
        by_cases h : c = i
        · subst h
          simp
        · rw [pderiv_X_of_ne (Ne.symm h)]
          simp
      rw [map_mul, dilPoly_X, pderiv_mul, hp, pderiv_C_mul]
      conv_rhs => rw [pderiv_mul, map_add, map_mul, map_mul, dilPoly_X, mul_add]
      rw [key]
      ring

/-- **The abelian magnetic symbol is homogeneous of degree `2`** under the graded dilation: it is
linear in the weight-`2` derivative coordinates. -/
theorem dilPoly_magPoly_zero (t : ℂ) (i : Fin 3) (a : Fin 8) :
    dilPoly t (magPoly (fun _ _ _ => (0 : ℝ)) i a)
      = MvPolynomial.C (t ^ 2) * magPoly (fun _ _ _ => (0 : ℝ)) i a := by
  have hterm : ∀ j k : Fin 3,
      dilPoly t (((levi i j k : ℝ) : ℂ) • MvPolynomial.X (idxD j k a))
        = MvPolynomial.C (t ^ 2) *
            (((levi i j k : ℝ) : ℂ) • MvPolynomial.X (idxD j k a)) := by
    intro j k
    rw [smul_eq_C_mul, map_mul, dilPoly_C, dilPoly_X, gradW_idxD]
    ring
  rw [magPoly_abelian]
  simp only [map_sum]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => hterm j k

/-- **The quadratic magnetic symbol is homogeneous of degree `4`** under the graded dilation: the
abelian magnetic energy `B_{ia}²` scales by `t⁴`. -/
theorem dilPoly_magPoly_zero_sq (t : ℂ) (i : Fin 3) (a : Fin 8) :
    dilPoly t (magPoly (fun _ _ _ => (0 : ℝ)) i a * magPoly (fun _ _ _ => (0 : ℝ)) i a)
      = MvPolynomial.C (t ^ 4) *
          (magPoly (fun _ _ _ => (0 : ℝ)) i a * magPoly (fun _ _ _ => (0 : ℝ)) i a) := by
  rw [map_mul, dilPoly_magPoly_zero t i a, mul_mul_mul_comm, ← MvPolynomial.C_mul,
    show t ^ 2 * t ^ 2 = t ^ 4 by ring]

/-- **The graded dilation read in `L²`**: its value on a core polynomial. -/
noncomputable def dilLp (t : ℂ) (p : MvPolynomial (Fin 99) ℂ) : L2d 99 := pgLp (dilPoly t p)

theorem dilLp_mem_core (t : ℂ) (p : MvPolynomial (Fin 99) ℂ) :
    dilLp t p ∈ polyGaussCore (d := 99) := pgLp_mem_core _

theorem dilLp_X (t : ℂ) (c : Fin 99) :
    dilLp t (MvPolynomial.X c) = pgLp (MvPolynomial.C (t ^ gradW c) * MvPolynomial.X c) :=
  congrArg pgLp (dilPoly_X t c)

/-- On a coordinate power the dilation is a scalar: `X_c^k ↦ t ^ (k · gradW c) · X_c^k`. -/
theorem dilPoly_X_pow (t : ℂ) (c : Fin 99) (k : ℕ) :
    dilPoly t ((MvPolynomial.X c : MvPolynomial (Fin 99) ℂ) ^ k)
      = MvPolynomial.C (t ^ (k * gradW c)) * (MvPolynomial.X c) ^ k := by
  induction k with
  | zero => simp
  | succ n ih =>
      rw [pow_succ, map_mul, ih, dilPoly_X, mul_mul_mul_comm, ← MvPolynomial.C_mul,
        ← pow_add, ← Nat.succ_mul]

/-- The Gauss–polynomial core of `L²(ℝ⁹⁹)`, coordinatized by polynomials. -/
noncomputable def dilCoreEquiv :
    MvPolynomial (Fin 99) ℂ ≃ₗ[ℂ] polyGaussCore (d := 99) :=
  LinearEquiv.ofInjective (pgMap (d := 99)) (pgMap_injective (d := 99))

theorem dilCoreEquiv_apply (p : MvPolynomial (Fin 99) ℂ) :
    ((dilCoreEquiv p : polyGaussCore (d := 99)) : L2d 99) = pgLp p := rfl

theorem dilCoreEquiv_symm_pgLp (p : MvPolynomial (Fin 99) ℂ) :
    dilCoreEquiv.symm ⟨pgLp p, pgLp_mem_core p⟩ = p := by
  apply dilCoreEquiv.injective
  rw [LinearEquiv.apply_symm_apply]
  exact Subtype.ext rfl

/-- **The graded dilation as an operator on `L²`, with exact domain the Gauss–polynomial core.**
The substitution `X_c ↦ t ^ gradW c · X_c` does not preserve the Gaussian weight, so the dilation
is unbounded and does not extend to the closure (`dilOp_no_bounded_extension`); the core is a dense
subspace of `L²` (`dilOp_domain_dense`) on which the formula is defined. -/
noncomputable def dilOp (t : ℂ) : polyGaussCore (d := 99) →ₗ[ℂ] L2d 99 :=
  (pgMap (d := 99)).comp ((dilPoly t).toLinearMap.comp dilCoreEquiv.symm.toLinearMap)

theorem dilOp_apply (t : ℂ) (p : MvPolynomial (Fin 99) ℂ) :
    dilOp t ⟨pgLp p, pgLp_mem_core p⟩ = pgLp (dilPoly t p) := by
  simp [dilOp, dilCoreEquiv_symm_pgLp]

theorem dilOp_polyCoreEquiv (t : ℂ) (p : MvPolynomial (Fin 99) ℂ) :
    dilOp t (dilCoreEquiv p) = dilLp t p := by
  have hp : dilCoreEquiv p = ⟨pgLp p, pgLp_mem_core p⟩ := rfl
  rw [hp, dilOp_apply]
  rfl

/-- The operator leaves its domain invariant: the dilation of a core polynomial is again a core
polynomial. -/
theorem dilOp_mem_core (t : ℂ) (v : polyGaussCore (d := 99)) :
    dilOp t v ∈ polyGaussCore (d := 99) := ⟨_, rfl⟩

/-- The operator at `1` fixes its domain pointwise. -/
theorem dilOp_one (v : polyGaussCore (d := 99)) : dilOp 1 v = v := by
  obtain ⟨p, hp⟩ := v.property
  have hv : v = ⟨pgLp p, pgLp_mem_core p⟩ := by
    apply Subtype.ext
    rw [← hp, pgMap_apply]
  rw [hv, dilOp_apply, dilPoly_one]

/-- **The operators compose on the core**: `dilOp t ∘ dilOp s = dilOp (t * s)`.  The inner value is
put back in the core by `dilOp_mem_core`, so the statement does not need a choice of representative.
Together with `dilOp_one` this is the operator-level image of the symbol identity; it does not
make the dilation bounded or extend it to the closure. -/
theorem dilOp_comp (t s : ℂ) (v : polyGaussCore (d := 99)) :
    dilOp t ⟨dilOp s v, dilOp_mem_core s v⟩ = dilOp (t * s) v := by
  obtain ⟨p, hp⟩ := v.property
  have hv : v = ⟨pgLp p, pgLp_mem_core p⟩ := by
    apply Subtype.ext
    rw [← hp, pgMap_apply]
  subst hv
  have hsub : (⟨dilOp s ⟨pgLp p, pgLp_mem_core p⟩,
      dilOp_mem_core s ⟨pgLp p, pgLp_mem_core p⟩⟩ : polyGaussCore (d := 99))
      = ⟨pgLp (dilPoly s p), pgLp_mem_core (dilPoly s p)⟩ := by
    apply Subtype.ext
    exact dilOp_apply s p
  rw [hsub, dilOp_apply, dilOp_apply, dilPoly_comp]

/-- **The nonzero dilations are invertible on the core**: `dilOp t⁻¹` undoes `dilOp t`, by
`dilOp_comp` and `dilOp_one`.  This is the operator-level counterpart of `dilPoly_comp_inv`; it
does not extend the operator past the core. -/
theorem dilOp_inv (t : ℂ) (ht : t ≠ 0) (v : polyGaussCore (d := 99)) :
    dilOp t⁻¹ ⟨dilOp t v, dilOp_mem_core t v⟩ = v := by
  rw [dilOp_comp, inv_mul_cancel₀ ht, dilOp_one]

/-- Each nonzero dilation is a linear automorphism of the Gauss–polynomial core, read as the
core-to-core map `v ↦ ⟨dilOp t v, dilOp_mem_core t v⟩`.  (`dilOp t` is not surjective onto `L²`;
this is a statement about the core only.) -/
theorem dilOpCore_bijective (t : ℂ) (ht : t ≠ 0) :
    Function.Bijective (fun v : polyGaussCore (d := 99) =>
      (⟨dilOp t v, dilOp_mem_core t v⟩ : polyGaussCore (d := 99))) := by
  constructor
  · intro v w h
    have h' := congrArg (fun u : polyGaussCore (d := 99) => dilOp t⁻¹ u) h
    exact Subtype.ext (by simpa only [dilOp_inv t ht v, dilOp_inv t ht w] using h')
  · intro w
    refine ⟨⟨dilOp t⁻¹ w, dilOp_mem_core t⁻¹ w⟩, ?_⟩
    apply Subtype.ext
    change dilOp t ⟨dilOp t⁻¹ w, dilOp_mem_core t⁻¹ w⟩ = w
    rw [dilOp_comp, mul_inv_cancel₀ ht, dilOp_one]

theorem dilOp_injective (t : ℂ) (ht : t ≠ 0) : Function.Injective (dilOp t) := by
  intro v w h
  have hpair : (⟨dilOp t v, dilOp_mem_core t v⟩ : polyGaussCore (d := 99)) =
      ⟨dilOp t w, dilOp_mem_core t w⟩ := Subtype.ext h
  have h' := congrArg (fun u : polyGaussCore (d := 99) => dilOp t⁻¹ u) hpair
  exact Subtype.ext (by simpa only [dilOp_inv t ht v, dilOp_inv t ht w] using h')

/-- The domain of `dilOp` is dense in `L²`. -/
theorem dilOp_domain_dense : Dense ((polyGaussCore (d := 99)) : Set (L2d 99)) :=
  polyGaussCore_dense

/-- On a coordinate power the operator is the scalar `t ^ (k · gradW c)`. -/
theorem dilOp_X_pow (t : ℂ) (c : Fin 99) (k : ℕ) :
    dilOp t ⟨pgLp ((MvPolynomial.X c : MvPolynomial (Fin 99) ℂ) ^ k), pgLp_mem_core _⟩
      = t ^ (k * gradW c) • pgLp ((MvPolynomial.X c : MvPolynomial (Fin 99) ℂ) ^ k) := by
  rw [dilOp_apply, dilPoly_X_pow, ← smul_eq_C_mul]
  exact map_smul (pgMap (d := 99)) _ _

/-- A nonzero polynomial has a nonzero image in `L²`. -/
theorem pgLp_ne_zero_of_ne_zero {p : MvPolynomial (Fin 99) ℂ} (hp : p ≠ 0) :
    pgLp p ≠ 0 := by
  intro h
  refine hp (pgMap_injective ?_)
  rw [pgMap_apply, h, map_zero]

set_option maxHeartbeats 800000 in
-- the typeclass search for the operator norm of `T` is expensive at the default budget
set_option synthInstance.maxHeartbeats 800000 in
/-- **The dilation is not bounded on `L²`.**  For a real factor `u > 1` no continuous linear map
agrees with `dilOp u` on the core: the coordinate powers `X_{A_{0,0}}^k` are scaled by `u^k` while
their norms are fixed, so the operator is unbounded.  The core is the exact domain the formula has
on `L²`, not a restriction chosen for convenience. -/
theorem dilOp_no_bounded_extension {u : ℝ} (hu : 1 < u) :
    ¬ ∃ (T : L2d 99 →L[ℂ] L2d 99), ∀ v : polyGaussCore (d := 99), T v = dilOp (u : ℂ) v := by
  rintro ⟨T, hT⟩
  set c : Fin 99 := idxA 0 0 with hc
  have hw : gradW c = 1 := by rw [hc]; exact gradW_idxA 0 0
  have hupos : (0 : ℝ) < u := lt_trans zero_lt_one hu
  have hscale : ∀ k : ℕ, u ^ k ≤ ‖T‖ := by
    intro k
    set n := ‖pgLp ((MvPolynomial.X c : MvPolynomial (Fin 99) ℂ) ^ k)‖ with hn
    set vk : polyGaussCore (d := 99) :=
      ⟨pgLp ((MvPolynomial.X c : MvPolynomial (Fin 99) ℂ) ^ k), pgLp_mem_core _⟩ with hvk
    have hne : pgLp ((MvPolynomial.X c : MvPolynomial (Fin 99) ℂ) ^ k) ≠ 0 :=
      pgLp_ne_zero_of_ne_zero (pow_ne_zero _ (MvPolynomial.X_ne_zero c))
    have hpos : 0 < n := by
      rw [hn]
      exact norm_pos_iff.mpr hne
    have hnorm : ‖dilOp (u : ℂ) vk‖ = u ^ k * n := by
      rw [hvk, dilOp_X_pow, hw, Nat.mul_one, norm_smul, norm_pow, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos hupos]
    have hmain : u ^ k * n ≤ ‖T‖ * n := by
      calc u ^ k * n = ‖dilOp (u : ℂ) vk‖ := hnorm.symm
        _ = ‖T vk‖ := congrArg norm (hT vk).symm
        _ ≤ ‖T‖ * ‖vk‖ := T.le_opNorm vk
        _ = ‖T‖ * n := rfl
    exact le_of_mul_le_mul_right hmain hpos
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt ‖T‖ hu
  exact absurd hk (not_lt.mpr (hscale k))

end GradedDilation

end

end BookProof.YangMillsAbelianNoGap
