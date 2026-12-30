import Mathlib
import BookProof.Qym.ChapterYangMillsLongitudinalBrstDensity
import BookProof.Sm.ChapterQcdWeylBrstDensity
import BookProof.Sm.ChapterSmWeylGaugeSinglet

/-!
# Stage 2 (Electroweak without Gluons): `SU(2)_L × U(1)_Y` + Higgs + 1-Gen Chiral Leptons,
# Positive-Definite CAR-Ghost BRST, Longitudinal Gauge Fixing, and Mandatory `A_∥`-Diagonal Density

Directly reusing Stage 1's pure-algebraic `TensorProduct` & CAR-ghost BRST infrastructure
(`BookProof.Sm.ChapterQcdWeylBrstDensity`) and the audited QYM longitudinal gauge-fixing package
(`BookProof.Qym.ChapterYangMillsLongitudinalBrstDensity`), this module formalizes the complete
single-mode direct-Fourier **Electroweak sector** (no gluons):

- Gauge group `SU(2)_L × U(1)_Y` (`Nc = 4`, indices `0..2 = W`, `3 = B`);
- Bosonic fields: `k : Fin 3`, `W : Fin 3 × Fin 3`, `B : Fin 3`, and 4 real Higgs components
  `φ : Fin 4` (`EwPoly := MvPolynomial (Fin 19) ℂ`), with full non-Abelian `W` Yang–Mills,
  Abelian `B` Maxwell, covariant Higgs kinetic `½ ∑ |D_j φ|²`, and quartic potential
  `(λ/4)(|φ|² - v²)²`;
- 1-generation chiral leptons (`FermiFock 8`: `ν_L, e_L` doublet `Y = -1/2`, `ν_R` singlet `Y = 0`,
  `e_R` singlet `Y = -1`, 2 Weyl spin components each), Weyl kinetic term, gauge currents, and all
  4 Hermitian Yukawa matrices (`yν, ye`) with exact `SU(2)_L × U(1)_Y` covariance;
- Opaque `EwInnerState` wrapper (1-level `EwBrstState := EwInnerState ⊗ F_CAR(4)`, zero `L2d d`
  blowups, fast elaboration);
- Positive-definite CAR-ghost BRST charge `Ω_EW`, nilpotency, `[Ω_EW, H_EW] = 0`, unique cohomology
  descent, longitudinal gauge fixing `Ψ_∥ = ∑_a β_a (k·A^a)`, exact Abelian `U(1)_Y` ghost-mass
  `|k|² β_B χ_B`, and the two-part longitudinal obstruction forcing `A_∥`-diagonal densities while
  transverse `W_⊥, B_⊥`, Higgs `φ`, and chiral leptons stay arbitrary.

## Reusable helpers exported for Stage 3 (1-Generation Full SM)

- `mvPoly_linDer_eq_of_X`, `mvPoly_linDer_bracket`, `mvPoly_linDer_comm_pderiv_sq`,
  `mvPoly_linDer_sum_sq_eq_zero`, `mvPoly_linDer_comm_mulOp`
- `ewGaugeAlgebra`, `ewLepGen1P`, `ewLepDirac1P`, `ewLepGaugeCurr1P`, `ewLepYukawa1P`
  and their exact closure/covariance theorems.
-/

namespace BookProof.EwWeylBrstDensity

open MvPolynomial Matrix Complex MeasureTheory
open BookProof.YangMillsMomCont
open BookProof.YangMillsSUNSymmetry
open BookProof.YangMillsHermite
open BookProof.YangMillsLongitudinalBrstDensity
open BookProof.QcdWeylBrstDensity
open BookProof.SmCar
open BookProof.SmBrstGhost
open BookProof.SmGaugeRep
open BookProof.SmWeylGaugeSinglet
open BookProof.BookBrstYangMills
open scoped BigOperators InnerProductSpace

noncomputable section

/-! ## Part 1 — Reusable `MvPolynomial` linear-derivation & Laplacian helpers -/

section MvPolyHelpers

/-- Two derivations on `MvPolynomial ι ℂ` agreeing on every generator `X i` are equal. -/
theorem mvPoly_der_eq_of_X {ι : Type*} (D₁ D₂ : Derivation ℂ (MvPolynomial ι ℂ) (MvPolynomial ι ℂ))
    (h : ∀ i : ι, D₁ (X i) = D₂ (X i)) : D₁ = D₂ :=
  MvPolynomial.derivation_ext fun i => h i

/-- Commutator `[D₁, D₂] = D₁ ∘ D₂ - D₂ ∘ D₁` as a `ℂ`-derivation. -/
def derComm {R : Type*} [CommRing R] [Algebra ℂ R] (D₁ D₂ : Derivation ℂ R R) :
    Derivation ℂ R R where
  toLinearMap := D₁.toLinearMap * D₂.toLinearMap - D₂.toLinearMap * D₁.toLinearMap
  map_one_eq_zero' := by simp [Module.End.mul_apply]
  leibniz' a b := by
    change D₁ (D₂ (a * b)) - D₂ (D₁ (a * b)) =
      a • (D₁ (D₂ b) - D₂ (D₁ b)) + b • (D₁ (D₂ a) - D₂ (D₁ a))
    simp only [Derivation.leibniz, map_add, smul_eq_mul]
    ring

@[simp] theorem derComm_apply {R : Type*} [CommRing R] [Algebra ℂ R]
    (D₁ D₂ : Derivation ℂ R R) (a : R) :
    derComm D₁ D₂ a = D₁ (D₂ a) - D₂ (D₁ a) := rfl

theorem der_sum_apply {R ι : Type*} [CommRing R] [Algebra ℂ R] (s : Finset ι)
    (f : ι → Derivation ℂ R R) (p : R) :
    (∑ k ∈ s, f k) p = ∑ k ∈ s, f k p := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert x s hx ih => simp [Finset.sum_insert hx, ih]

/-- Partial-derivative commutation `∂_i (∂_k p) = ∂_k (∂_i p)` on `MvPolynomial ι ℂ`. -/
theorem mvPoly_pderiv_comm {ι : Type*} [DecidableEq ι] (i k : ι) (p : MvPolynomial ι ℂ) :
    pderiv i (pderiv k p) = pderiv k (pderiv i p) := by
  let D₁ : Derivation ℂ (MvPolynomial ι ℂ) (MvPolynomial ι ℂ) := derComm (pderiv i) (pderiv k)
  have h0 : D₁ = 0 := by
    refine mvPoly_der_eq_of_X D₁ 0 fun j => ?_
    change pderiv (R := ℂ) (σ := ι) i (pderiv (R := ℂ) (σ := ι) k (X j)) -
        pderiv (R := ℂ) (σ := ι) k (pderiv (R := ℂ) (σ := ι) i (X j)) = 0
    by_cases hkj : j = k <;> by_cases hij : j = i
    · subst hkj; subst hij; simp [pderiv_X]
    · subst hkj; simp [pderiv_X, Pi.single_apply, hij]
    · subst hij; simp [pderiv_X, Pi.single_apply, hkj]
    · simp [pderiv_X, Pi.single_apply, hkj, hij, Ne.symm hkj, Ne.symm hij]
  have hp : D₁ p = 0 := by rw [h0]; rfl
  exact sub_eq_zero.mp hp

/-- Linear derivation `D(X_i) = ∑_j M_{ij} X_j` on `MvPolynomial (Fin n) ℂ`. -/
def mvLinDer {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) :
    Derivation ℂ (MvPolynomial (Fin n) ℂ) (MvPolynomial (Fin n) ℂ) :=
  mkDerivation ℂ (fun i => ∑ j : Fin n, M i j • X j)

@[simp] theorem mvLinDer_X {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (i : Fin n) :
    mvLinDer M (X i) = ∑ j : Fin n, M i j • X j :=
  mkDerivation_X ℂ _ i

/-- Exact Lie bracket of linear derivations:
`[mvLinDer M₁, mvLinDer M₂] = mvLinDer (M₂ * M₁ - M₁ * M₂)`. -/
theorem mvLinDer_bracket {n : ℕ} (M₁ M₂ M₃ : Matrix (Fin n) (Fin n) ℂ)
    (hM : M₂ * M₁ - M₁ * M₂ = M₃) :
    (mvLinDer M₁).toLinearMap * (mvLinDer M₂).toLinearMap -
      (mvLinDer M₂).toLinearMap * (mvLinDer M₁).toLinearMap =
      (mvLinDer M₃).toLinearMap := by
  have hd : derComm (mvLinDer M₁) (mvLinDer M₂) = mvLinDer M₃ := by
    refine mvPoly_der_eq_of_X _ _ fun i => ?_
    change mvLinDer M₁ (mvLinDer M₂ (X i)) - mvLinDer M₂ (mvLinDer M₁ (X i)) = mvLinDer M₃ (X i)
    simp only [mvLinDer_X, map_sum, Derivation.map_smul, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ)
      (f := fun j k => (M₁ i j * M₂ j k) • X k)]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.sum_smul, ← Finset.sum_smul, ← sub_smul]
    have hjk := congrFun (congrFun hM i) k
    simp only [Matrix.sub_apply, Matrix.mul_apply] at hjk
    rw [hjk]
  exact LinearMap.ext fun p => congrArg (fun D => D p) hd

/-- Commutator `[D, ∂_i] = ∑_k M_{ik} ∂_k` for any antisymmetric linear derivation `M_{ki} = -M_{ik}`. -/
theorem mvLinDer_comm_pderiv {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ)
    (hskew : ∀ i j : Fin n, M j i = -M i j) (i : Fin n) (p : MvPolynomial (Fin n) ℂ) :
    mvLinDer M (pderiv i p) - pderiv i (mvLinDer M p) =
      ∑ k : Fin n, M i k • pderiv k p := by
  let D₁ : Derivation ℂ (MvPolynomial (Fin n) ℂ) (MvPolynomial (Fin n) ℂ) :=
    derComm (mvLinDer M) (pderiv i)
  let D₂ : Derivation ℂ (MvPolynomial (Fin n) ℂ) (MvPolynomial (Fin n) ℂ) :=
    ∑ k : Fin n, M i k • pderiv k
  have heq : D₁ = D₂ := by
    refine mvPoly_der_eq_of_X D₁ D₂ fun j => ?_
    rw [show D₁ (X j) = mvLinDer M (pderiv i (X j)) - pderiv i (mvLinDer M (X j)) from rfl]
    rw [show D₂ (X j) = ∑ k : Fin n, M i k • pderiv k (X j) by
      rw [der_sum_apply]; rfl]
    have hp1 : mvLinDer M (pderiv i (X j)) = 0 := by
      rw [pderiv_X]
      by_cases hji : j = i
      · subst hji; simp
      · simp [hji]
    have hp2 : pderiv i (mvLinDer M (X j)) = M j i • (1 : MvPolynomial (Fin n) ℂ) := by
      rw [mvLinDer_X, map_sum]
      simp [pderiv_X, Pi.single_apply]
    have hp3 : ∑ k : Fin n, M i k • pderiv k (X j) = M i j • (1 : MvPolynomial (Fin n) ℂ) := by
      simp [pderiv_X, Pi.single_apply]
    rw [hp1, hp2, hp3, zero_sub, hskew i j, neg_smul, neg_neg]
  have hp : D₁ p = D₂ p := congrArg (fun D => D p) heq
  rw [show D₁ p = mvLinDer M (pderiv i p) - pderiv i (mvLinDer M p) from rfl,
      show D₂ p = ∑ k : Fin n, M i k • pderiv k p by rw [der_sum_apply]; rfl] at hp
  exact hp

/-- **Reusable Laplacian invariance:** every antisymmetric linear derivation `D(X_i) = ∑_j M_{ij} X_j`
(`M_{ji} = -M_{ij}`) commutes identically with `∑_i ∂_i²` on `MvPolynomial (Fin n) ℂ`. -/
theorem mvLinDer_comm_laplacian {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ)
    (hskew : ∀ i j : Fin n, M j i = -M i j) :
    (mvLinDer M).toLinearMap *
        (∑ i : Fin n, (pderiv i).toLinearMap * (pderiv i).toLinearMap) =
      (∑ i : Fin n, (pderiv i).toLinearMap * (pderiv i).toLinearMap) *
        (mvLinDer M).toLinearMap := by
  apply sub_eq_zero.mp
  refine LinearMap.ext fun p => ?_
  simp only [LinearMap.sub_apply, LinearMap.zero_apply, Module.End.mul_apply,
    LinearMap.sum_apply, Derivation.coeFn_coe]
  rw [map_sum, ← Finset.sum_sub_distrib]
  have hstep : ∀ i : Fin n,
      mvLinDer M (pderiv i (pderiv i p)) - pderiv i (pderiv i (mvLinDer M p)) =
      ∑ k : Fin n, M i k • (pderiv k (pderiv i p) + pderiv i (pderiv k p)) := fun i => by
    have h1 := mvLinDer_comm_pderiv M hskew i (pderiv i p)
    have h2 := congrArg (pderiv i) (mvLinDer_comm_pderiv M hskew i p)
    simp only [map_sub, map_sum, Derivation.map_smul] at h2
    calc mvLinDer M (pderiv i (pderiv i p)) - pderiv i (pderiv i (mvLinDer M p))
        = (mvLinDer M (pderiv i (pderiv i p)) - pderiv i (mvLinDer M (pderiv i p))) +
            (pderiv i (mvLinDer M (pderiv i p)) - pderiv i (pderiv i (mvLinDer M p))) := by abel
      _ = (∑ k : Fin n, M i k • pderiv k (pderiv i p)) +
            (∑ k : Fin n, M i k • pderiv i (pderiv k p)) := by rw [h1, h2]
      _ = ∑ k : Fin n, M i k • (pderiv k (pderiv i p) + pderiv i (pderiv k p)) := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun k _ => (smul_add _ _ _).symm
  rw [Finset.sum_congr rfl fun i _ => hstep i]
  have hneg : ∑ i : Fin n, ∑ k : Fin n, M i k • (pderiv k (pderiv i p) + pderiv i (pderiv k p)) =
      -(∑ i : Fin n, ∑ k : Fin n, M i k • (pderiv k (pderiv i p) + pderiv i (pderiv k p))) := by
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hskew i k, neg_smul, add_comm (pderiv i (pderiv k p))]
  have h2 : (2 : ℂ) • ∑ i : Fin n, ∑ k : Fin n,
      M i k • (pderiv k (pderiv i p) + pderiv i (pderiv k p)) = 0 := by
    rw [two_smul]
    exact eq_neg_iff_add_eq_zero.mp hneg
  exact (smul_eq_zero.mp h2).resolve_left (by norm_num)

/-- **Partial-sum Laplacian invariance:** if `S` is a subset of coordinates closed under `M`
(i.e. `M i j = 0` for `i ∈ S, j ∉ S`), then `mvLinDer M` commutes with `∑_{i ∈ S} (-i ∂_i)²`. -/
theorem mvLinDer_comm_momSq_subset {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ)
    (hskew : ∀ i j : Fin n, M j i = -M i j) (S : Finset (Fin n))
    (hclosed : ∀ i ∈ S, ∀ j, j ∉ S → M i j = 0) :
    (mvLinDer M).toLinearMap *
        (∑ i ∈ S, ((-Complex.I) • (pderiv i).toLinearMap) * ((-Complex.I) • (pderiv i).toLinearMap)) =
      (∑ i ∈ S, ((-Complex.I) • (pderiv i).toLinearMap) * ((-Complex.I) • (pderiv i).toLinearMap)) *
        (mvLinDer M).toLinearMap := by
  have hlap : ∑ i ∈ S, ((-Complex.I) • (pderiv (R := ℂ) (σ := Fin n) i).toLinearMap) *
        ((-Complex.I) • (pderiv (R := ℂ) (σ := Fin n) i).toLinearMap) =
      (-1 : ℂ) • ∑ i ∈ S, (pderiv (R := ℂ) (σ := Fin n) i).toLinearMap *
        (pderiv (R := ℂ) (σ := Fin n) i).toLinearMap := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_mul_smul_comm, show (-Complex.I) * (-Complex.I) = -1 by
      rw [neg_mul_neg, Complex.I_mul_I]]
  rw [hlap, mul_smul_comm, smul_mul_assoc]
  congr 1
  apply sub_eq_zero.mp
  refine LinearMap.ext fun p => ?_
  simp only [LinearMap.sub_apply, LinearMap.zero_apply, Module.End.mul_apply,
    LinearMap.sum_apply, Derivation.coeFn_coe]
  rw [map_sum, ← Finset.sum_sub_distrib]
  have hstep : ∀ i ∈ S,
      mvLinDer M (pderiv i (pderiv i p)) - pderiv i (pderiv i (mvLinDer M p)) =
      ∑ k ∈ S, M i k • (pderiv k (pderiv i p) + pderiv i (pderiv k p)) := fun i hi => by
    have h1 := mvLinDer_comm_pderiv M hskew i (pderiv i p)
    have h2 := congrArg (pderiv i) (mvLinDer_comm_pderiv M hskew i p)
    simp only [map_sub, map_sum, Derivation.map_smul] at h2
    have hr1 : ∑ k : Fin n, M i k • pderiv k (pderiv i p) =
        ∑ k ∈ S, M i k • pderiv k (pderiv i p) :=
      (Finset.sum_subset (Finset.subset_univ S) fun k _ hk => by simp [hclosed i hi k hk]).symm
    have hr2 : ∑ k : Fin n, M i k • pderiv i (pderiv k p) =
        ∑ k ∈ S, M i k • pderiv i (pderiv k p) :=
      (Finset.sum_subset (Finset.subset_univ S) fun k _ hk => by simp [hclosed i hi k hk]).symm
    calc mvLinDer M (pderiv i (pderiv i p)) - pderiv i (pderiv i (mvLinDer M p))
        = (mvLinDer M (pderiv i (pderiv i p)) - pderiv i (mvLinDer M (pderiv i p))) +
            (pderiv i (mvLinDer M (pderiv i p)) - pderiv i (pderiv i (mvLinDer M p))) := by abel
      _ = (∑ k ∈ S, M i k • pderiv k (pderiv i p)) +
            (∑ k ∈ S, M i k • pderiv i (pderiv k p)) := by rw [h1, h2, hr1, hr2]
      _ = ∑ k ∈ S, M i k • (pderiv k (pderiv i p) + pderiv i (pderiv k p)) := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun k _ => (smul_add _ _ _).symm
  rw [Finset.sum_congr rfl hstep]
  have hneg : ∑ i ∈ S, ∑ k ∈ S, M i k • (pderiv k (pderiv i p) + pderiv i (pderiv k p)) =
      -(∑ i ∈ S, ∑ k ∈ S, M i k • (pderiv k (pderiv i p) + pderiv i (pderiv k p))) := by
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hskew i k, neg_smul, add_comm (pderiv i (pderiv k p))]
  have h2 : (2 : ℂ) • ∑ i ∈ S, ∑ k ∈ S,
      M i k • (pderiv k (pderiv i p) + pderiv i (pderiv k p)) = 0 := by
    rw [two_smul]
    exact eq_neg_iff_add_eq_zero.mp hneg
  exact (smul_eq_zero.mp h2).resolve_left (by norm_num)

/-- **Reusable covariant sum-of-squares invariance:** if `D(v r) = ∑ s, M r s • v s` with
`M s r = -M r s`, then `D(∑ r, v r * v r) = 0`. -/
theorem der_sum_sq_eq_zero_of_cov {R ι : Type*} [CommRing R] [Algebra ℂ R] [Fintype ι]
    (D : Derivation ℂ R R) (M : Matrix ι ι ℂ) (hskew : ∀ r s : ι, M s r = -M r s)
    (v : ι → R) (hcov : ∀ r : ι, D (v r) = ∑ s : ι, M r s • v s) :
    D (∑ r : ι, v r * v r) = 0 := by
  rw [map_sum]
  have hexp : ∑ r : ι, D (v r * v r) =
      (2 : ℂ) • ∑ r : ι, ∑ s : ι, M r s • (v r * v s) := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp only [Derivation.leibniz, hcov r, smul_eq_mul, Finset.mul_sum, Finset.smul_sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [mul_smul_comm, ← two_smul ℂ (M r s • (v r * v s))]
  rw [hexp]
  have hneg : ∑ r : ι, ∑ s : ι, M r s • (v r * v s) =
      -(∑ r : ι, ∑ s : ι, M r s • (v r * v s)) := by
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [hskew r s, neg_smul, mul_comm (v s) (v r)]
  rw [two_smul]
  exact eq_neg_iff_add_eq_zero.mp hneg

/-- Commutator `[D, mulOp q] = mulOp (D q)` for any derivation `D` on `MvPolynomial (Fin n) ℂ`. -/
theorem mvDer_comm_mulOp {n : ℕ}
    (D : Derivation ℂ (MvPolynomial (Fin n) ℂ) (MvPolynomial (Fin n) ℂ))
    (q : MvPolynomial (Fin n) ℂ) :
    D.toLinearMap * mulOp q - mulOp q * D.toLinearMap = mulOp (D q) := by
  refine LinearMap.ext fun p => ?_
  change D (q * p) - q * D p = D q * p
  rw [Derivation.leibniz]; simp [smul_eq_mul]; ring

theorem mvDer_comm_mulOp_eq_zero {n : ℕ}
    (D : Derivation ℂ (MvPolynomial (Fin n) ℂ) (MvPolynomial (Fin n) ℂ))
    (q : MvPolynomial (Fin n) ℂ) (hq : D q = 0) :
    D.toLinearMap * mulOp q = mulOp q * D.toLinearMap := by
  apply sub_eq_zero.mp
  rw [mvDer_comm_mulOp, hq]
  exact LinearMap.ext fun p => by simp [mulOp_apply]

end MvPolyHelpers

/-! ## Part 2 — Electroweak gauge algebra `SU(2)_L × U(1)_Y` & Faddeev–Popov properties -/

/-- `SU(2)_L × U(1)_Y` structure constants on `Fin 4` (`0..2 = W`, `3 = B` abelian). -/
def ewStruct (a b c : Fin 4) : ℝ :=
  if h : a.val < 3 ∧ b.val < 3 ∧ c.val < 3 then
    su2Struct ⟨a.val, h.1⟩ ⟨b.val, h.2.1⟩ ⟨c.val, h.2.2⟩
  else 0

/-- Concrete `SU(2)_L × U(1)_Y` `GaugeAlgebra 4` bundle. -/
def ewGaugeAlgebra : GaugeAlgebra 4 where
  f := ewStruct
  antisymm a b c := by
    unfold ewStruct
    by_cases h : a.val < 3 ∧ b.val < 3 ∧ c.val < 3
    · have h' : b.val < 3 ∧ a.val < 3 ∧ c.val < 3 := ⟨h.2.1, h.1, h.2.2⟩
      rw [dif_pos h, dif_pos h', su2Struct_antisymm]
    · have h' : ¬(b.val < 3 ∧ a.val < 3 ∧ c.val < 3) := fun x => h ⟨x.2.1, x.1, x.2.2⟩
      rw [dif_neg h, dif_neg h', neg_zero]
  cyclic a b c := by
    unfold ewStruct
    by_cases h : a.val < 3 ∧ b.val < 3 ∧ c.val < 3
    · have h' : b.val < 3 ∧ c.val < 3 ∧ a.val < 3 := ⟨h.2.1, h.2.2, h.1⟩
      rw [dif_pos h, dif_pos h']
      exact su2GaugeAlgebra.cyclic ⟨a.val, h.1⟩ ⟨b.val, h.2.1⟩ ⟨c.val, h.2.2⟩
    · have h' : ¬(b.val < 3 ∧ c.val < 3 ∧ a.val < 3) := fun x => h ⟨x.2.2, x.1, x.2.1⟩
      rw [dif_neg h, dif_neg h']
  jacobi a b c d := by
    have hZ : ∀ a b c d : Fin 4,
        ∑ e : Fin 4,
          ((if h : a.val < 3 ∧ b.val < 3 ∧ e.val < 3 then
              epsZ ⟨a.val, h.1⟩ ⟨b.val, h.2.1⟩ ⟨e.val, h.2.2⟩ else 0) *
            (if h : e.val < 3 ∧ c.val < 3 ∧ d.val < 3 then
              epsZ ⟨e.val, h.1⟩ ⟨c.val, h.2.1⟩ ⟨d.val, h.2.2⟩ else 0) +
           (if h : b.val < 3 ∧ c.val < 3 ∧ e.val < 3 then
              epsZ ⟨b.val, h.1⟩ ⟨c.val, h.2.1⟩ ⟨e.val, h.2.2⟩ else 0) *
            (if h : e.val < 3 ∧ a.val < 3 ∧ d.val < 3 then
              epsZ ⟨e.val, h.1⟩ ⟨a.val, h.2.1⟩ ⟨d.val, h.2.2⟩ else 0) +
           (if h : c.val < 3 ∧ a.val < 3 ∧ e.val < 3 then
              epsZ ⟨c.val, h.1⟩ ⟨a.val, h.2.1⟩ ⟨e.val, h.2.2⟩ else 0) *
            (if h : e.val < 3 ∧ b.val < 3 ∧ d.val < 3 then
              epsZ ⟨e.val, h.1⟩ ⟨b.val, h.2.1⟩ ⟨d.val, h.2.2⟩ else 0)) = 0 := by
      decide
    have hR : ((∑ e : Fin 4,
          ((if h : a.val < 3 ∧ b.val < 3 ∧ e.val < 3 then
              epsZ ⟨a.val, h.1⟩ ⟨b.val, h.2.1⟩ ⟨e.val, h.2.2⟩ else 0) *
            (if h : e.val < 3 ∧ c.val < 3 ∧ d.val < 3 then
              epsZ ⟨e.val, h.1⟩ ⟨c.val, h.2.1⟩ ⟨d.val, h.2.2⟩ else 0) +
           (if h : b.val < 3 ∧ c.val < 3 ∧ e.val < 3 then
              epsZ ⟨b.val, h.1⟩ ⟨c.val, h.2.1⟩ ⟨e.val, h.2.2⟩ else 0) *
            (if h : e.val < 3 ∧ a.val < 3 ∧ d.val < 3 then
              epsZ ⟨e.val, h.1⟩ ⟨a.val, h.2.1⟩ ⟨d.val, h.2.2⟩ else 0) +
           (if h : c.val < 3 ∧ a.val < 3 ∧ e.val < 3 then
              epsZ ⟨c.val, h.1⟩ ⟨a.val, h.2.1⟩ ⟨e.val, h.2.2⟩ else 0) *
            (if h : e.val < 3 ∧ b.val < 3 ∧ d.val < 3 then
              epsZ ⟨e.val, h.1⟩ ⟨b.val, h.2.1⟩ ⟨d.val, h.2.2⟩ else 0)) : ℤ) : ℝ) = 0 := by
      exact_mod_cast hZ a b c d
    rw [← hR]
    push_cast
    refine Finset.sum_congr rfl fun e _ => ?_
    have hcast : ∀ x y z : Fin 4,
        ewStruct x y z =
          ((if h : x.val < 3 ∧ y.val < 3 ∧ z.val < 3 then
              epsZ ⟨x.val, h.1⟩ ⟨y.val, h.2.1⟩ ⟨z.val, h.2.2⟩ else 0 : ℤ) : ℝ) := fun x y z => by
      unfold ewStruct su2Struct
      split_ifs <;> simp
    simp only [hcast, Int.cast_add, Int.cast_mul]
  D := fun _ _ _ => 0
  leibniz _ _ _ _ := by simp

/-- **Global single-mode real Faddeev–Popov invertibility for `SU(2)_L × U(1)_Y`**
(direct 1-line reuse of QYM's `ymFpMat_det_ne_zero` / `ymFpMat_isUnit`). -/
theorem ewFpMat_det_ne_zero (gw : ℝ) {k : Fin 3 → ℝ} (hk : k ≠ 0) (A_par : Fin 4 → ℝ) :
    (ymFpMat ewGaugeAlgebra gw k A_par).det ≠ 0 ∧ IsUnit (ymFpMat ewGaugeAlgebra gw k A_par) :=
  ⟨ymFpMat_det_ne_zero ewGaugeAlgebra gw hk A_par,
    ymFpMat_isUnit ewGaugeAlgebra gw hk A_par⟩

/-- **Spurious imaginary Gribov zero in complexified `SU(2)_L × U(1)_Y` coherent-state FP matrix:**
at `α₂ = i |k| / (gw √2)` (all other components `0`), `ymCohFpMat` has nonzero null vector
`![1, i, 0, 0]` and `det = 0`. -/
theorem ewCohFpMat_singular_imag {gw : ℝ} (hgw : gw ≠ 0) {k : Fin 3 → ℝ} (_hk : k ≠ 0) :
    let α : Fin 4 → ℂ := fun a =>
      if a = 2 then Complex.I * ((Real.sqrt (vec3NormSq k) / (gw * Real.sqrt 2) : ℝ) : ℂ) else 0
    (ymCohFpMat ewGaugeAlgebra gw k α).det = 0 := by
  intro α
  let c : ℝ := Real.sqrt (vec3NormSq k) / Real.sqrt 2
  have hv_ne : (![1, Complex.I, 0, 0] : Fin 4 → ℂ) ≠ 0 := fun h => by
    have := congrFun h 0; norm_num at this
  have hre0 : (fun a : Fin 4 => (α a).re) = fun _ => 0 := by
    funext a
    by_cases ha : a = 2
    · subst ha; dsimp only [α]; rw [if_pos rfl, Complex.I_mul_re, Complex.ofReal_im, neg_zero]
    · dsimp only [α]; rw [if_neg ha, Complex.zero_re]
  have him : ∀ a : Fin 4, (α a).im = if a = 2 then c / gw else 0 := fun a => by
    by_cases ha : a = 2
    · subst ha
      dsimp only [α, c]
      rw [if_pos rfl, if_pos rfl, Complex.I_mul_im, Complex.ofReal_re, div_div, mul_comm]
    · dsimp only [α]; rw [if_neg ha, if_neg ha, Complex.zero_im]
  have hAdRe0 : ymFpAdMat ewGaugeAlgebra gw (fun a => (α a).re) = 0 := by
    rw [hre0]; ext a b; simp [ymFpAdMat]
  have hAdIm : ∀ a b : Fin 4,
      ymFpAdMat ewGaugeAlgebra gw (fun d => (α d).im) a b = ewStruct a 2 b * c := fun a b => by
    unfold ymFpAdMat ewGaugeAlgebra
    simp only [him, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    field_simp [hgw]
  refine Matrix.exists_mulVec_eq_zero_iff.mp ⟨![1, Complex.I, 0, 0], hv_ne, ?_⟩
  ext a
  simp only [Matrix.mulVec, dotProduct, ymCohFpMat, hAdRe0, Matrix.map_zero, sub_zero,
    Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.map_apply, smul_eq_mul,
    hAdIm, Pi.zero_apply, Fin.sum_univ_four]
  fin_cases a <;>
    simp [c, ewStruct, su2Struct, epsZ, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three] <;> ring_nf <;> simp [Complex.I_sq]

/-! ## Part 3 — Bosonic Electroweak + Higgs polynomial algebra `EwPoly` (`Fin 19`) -/

/-- `EwPoly := ℂ[k₀..k₂, W_{j,m}, B_j, φ_0..φ_3]` (19 real coordinates). -/
abbrev EwPoly : Type := MvPolynomial (Fin 19) ℂ

def ewKCoord (j : Fin 3) : Fin 19 := ⟨j.val, by omega⟩
def ewWCoord (j m : Fin 3) : Fin 19 := ⟨3 + 3 * j.val + m.val, by omega⟩
def ewBCoord (j : Fin 3) : Fin 19 := ⟨12 + j.val, by omega⟩
def ewPhiCoord (r : Fin 4) : Fin 19 := ⟨15 + r.val, by omega⟩

/-- Skew-symmetric `19 × 19` rotation matrix for Electroweak Gauss generator `a : Fin 4`. -/
def ewBosGaussMat (a : Fin 4) : Matrix (Fin 19) (Fin 19) ℂ :=
  fun i j =>
    if hi : 3 ≤ i.val ∧ i.val < 12 then
      if hj : 3 ≤ j.val ∧ j.val < 12 then
        let ji := (i.val - 3) / 3
        let mi := (i.val - 3) % 3
        let jj := (j.val - 3) / 3
        let mj := (j.val - 3) % 3
        if ji = jj then (ewStruct ⟨mi, by omega⟩ ⟨mj, by omega⟩ a : ℂ) else 0
      else 0
    else if hi : 15 ≤ i.val ∧ i.val < 19 then
      if hj : 15 ≤ j.val ∧ j.val < 19 then
        if ha : a.val < 3 then
          (smQuatTgen ⟨a.val, ha⟩ ⟨i.val - 15, by omega⟩ ⟨j.val - 15, by omega⟩ : ℂ)
        else
          (-smQuatYgen ⟨i.val - 15, by omega⟩ ⟨j.val - 15, by omega⟩ : ℂ)
      else 0
    else 0

theorem ewBosGaussMat_skew (a : Fin 4) (i j : Fin 19) :
    ewBosGaussMat a j i = -ewBosGaussMat a i j := by
  unfold ewBosGaussMat
  by_cases hiW : 3 ≤ i.val ∧ i.val < 12 <;> by_cases hjW : 3 ≤ j.val ∧ j.val < 12
  · simp only [hiW, hjW, dite_true, and_self]
    by_cases hji : (i.val - 3) / 3 = (j.val - 3) / 3
    · rw [if_pos hji.symm, if_pos hji]
      have hanti : ewStruct ⟨(j.val - 3) % 3, by omega⟩ ⟨(i.val - 3) % 3, by omega⟩ a =
          -ewStruct ⟨(i.val - 3) % 3, by omega⟩ ⟨(j.val - 3) % 3, by omega⟩ a :=
        ewGaugeAlgebra.antisymm _ _ _
      rw [hanti, Complex.ofReal_neg]
    · rw [if_neg (Ne.symm hji), if_neg hji, neg_zero]
  · have hniP : ¬(15 ≤ i.val ∧ i.val < 19) := by omega
    by_cases hjP : 15 ≤ j.val ∧ j.val < 19
    · rw [dif_neg hjW, dif_pos hjP, dif_neg hniP, dif_pos hiW, dif_neg hjW, neg_zero]
    · rw [dif_neg hjW, dif_neg hjP, dif_pos hiW, dif_neg hjW, neg_zero]
  · have hnjP : ¬(15 ≤ j.val ∧ j.val < 19) := by omega
    by_cases hiP : 15 ≤ i.val ∧ i.val < 19
    · rw [dif_pos hjW, dif_neg hiW, dif_neg hiW, dif_pos hiP, dif_neg hnjP, neg_zero]
    · rw [dif_pos hjW, dif_neg hiW, dif_neg hiW, dif_neg hiP, neg_zero]
  · by_cases hiP : 15 ≤ i.val ∧ i.val < 19 <;> by_cases hjP : 15 ≤ j.val ∧ j.val < 19
    · simp only [hiW, hjW, hiP, hjP, dite_false, dite_true, and_self, and_false, false_and]
      by_cases ha : a.val < 3
      · simp only [ha, dite_true]
        rw [smQuatTgen_antisymm, Complex.ofReal_neg]
      · simp only [ha, dite_false]
        rw [smQuatYgen_antisymm]; push_cast; ring
    · rw [dif_neg hjW, dif_neg hjP, dif_neg hiW, dif_pos hiP, dif_neg hjP, neg_zero]
    · rw [dif_neg hjW, dif_pos hjP, dif_neg hiP, dif_neg hiW, dif_neg hiP, neg_zero]
    · rw [dif_neg hjW, dif_neg hjP, dif_neg hiW, dif_neg hiP, neg_zero]

/-- Bosonic Electroweak Gauss derivation `G_a^bos` on `EwPoly`. -/
def ewBosGaussDer (a : Fin 4) : Derivation ℂ EwPoly EwPoly :=
  mvLinDer (ewBosGaussMat a)

def ewBosGaussPoly (a : Fin 4) : Module.End ℂ EwPoly :=
  (ewBosGaussDer a).toLinearMap

@[simp] theorem ewBosGaussDer_k (a : Fin 4) (j : Fin 3) :
    ewBosGaussDer a (X (ewKCoord j)) = 0 := by
  unfold ewBosGaussDer
  rw [mvLinDer_X]
  refine Finset.sum_eq_zero fun t _ => ?_
  have hj : j.val < 3 := j.isLt
  have : ewBosGaussMat a (ewKCoord j) t = 0 := by
    unfold ewBosGaussMat ewKCoord; dsimp
    rw [if_neg (by omega), dif_neg (by omega)]
  simp [this]

@[simp] theorem ewBosGaussDer_B (a : Fin 4) (j : Fin 3) :
    ewBosGaussDer a (X (ewBCoord j)) = 0 := by
  unfold ewBosGaussDer
  rw [mvLinDer_X]
  refine Finset.sum_eq_zero fun t _ => ?_
  have hj : j.val < 3 := j.isLt
  have : ewBosGaussMat a (ewBCoord j) t = 0 := by
    unfold ewBosGaussMat ewBCoord; dsimp
    rw [if_neg (by omega), dif_neg (by omega)]
  simp [this]

theorem ewBosGaussDer_W (a : Fin 4) (j m : Fin 3) :
    ewBosGaussDer a (X (ewWCoord j m)) =
      ∑ n : Fin 3, (ewStruct ⟨m.val, by omega⟩ ⟨n.val, by omega⟩ a : ℂ) • X (ewWCoord j n) := by
  unfold ewBosGaussDer
  rw [mvLinDer_X]
  have hj_lt : j.val < 3 := j.isLt
  have hm_lt : m.val < 3 := m.isLt
  have hzero : ∀ t : Fin 19, (∀ n : Fin 3, t ≠ ewWCoord j n) →
      ewBosGaussMat a (ewWCoord j m) t = 0 := fun t ht => by
    unfold ewBosGaussMat
    have hi : 3 ≤ (ewWCoord j m).val ∧ (ewWCoord j m).val < 12 := by
      unfold ewWCoord; dsimp; omega
    rw [dif_pos hi]
    by_cases hj : 3 ≤ t.val ∧ t.val < 12
    · rw [dif_pos hj]
      have hne : ((ewWCoord j m).val - 3) / 3 ≠ (t.val - 3) / 3 := by
        intro heq
        refine ht ⟨(t.val - 3) % 3, by omega⟩ ?_
        apply Fin.ext; unfold ewWCoord at heq ⊢; dsimp at heq ⊢; omega
      simp [hne]
    · rw [dif_neg hj]
  rw [← Finset.sum_subset (s₁ := Finset.image (ewWCoord j) Finset.univ) (Finset.subset_univ _)]
  · rw [Finset.sum_image]
    · refine Finset.sum_congr rfl fun n _ => ?_
      have hn_lt : n.val < 3 := n.isLt
      have hval : ewBosGaussMat a (ewWCoord j m) (ewWCoord j n) =
          (ewStruct ⟨m.val, by omega⟩ ⟨n.val, by omega⟩ a : ℂ) := by
        unfold ewBosGaussMat ewWCoord; dsimp
        rw [if_pos (by omega), if_pos (by omega), if_pos (by omega)]
        have h1 : (3 + 3 * j.val + m.val - 3) % 3 = m.val := by omega
        have h2 : (3 + 3 * j.val + n.val - 3) % 3 = n.val := by omega
        simp only [h1, h2]
      rw [hval]
    · intro x _ y _ hxy
      apply Fin.ext; unfold ewWCoord at hxy; have := congrArg Fin.val hxy; dsimp at this; omega
  · intro t _ ht
    have hnot : ∀ n : Fin 3, t ≠ ewWCoord j n := fun n hn =>
      ht (Finset.mem_image.mpr ⟨n, Finset.mem_univ _, hn.symm⟩)
    simp [hzero t hnot]

theorem ewBosGaussDer_phi_su2 (a : Fin 4) (ha : a.val < 3) (r : Fin 4) :
    ewBosGaussDer a (X (ewPhiCoord r)) =
      ∑ s : Fin 4, (smQuatTgen ⟨a.val, ha⟩ r s : ℂ) • X (ewPhiCoord s) := by
  unfold ewBosGaussDer
  rw [mvLinDer_X]
  have hr_lt : r.val < 4 := r.isLt
  rw [← Finset.sum_subset (s₁ := Finset.image ewPhiCoord Finset.univ) (Finset.subset_univ _)]
  · rw [Finset.sum_image]
    · refine Finset.sum_congr rfl fun s _ => ?_
      have hs_lt : s.val < 4 := s.isLt
      have hval : ewBosGaussMat a (ewPhiCoord r) (ewPhiCoord s) =
          (smQuatTgen ⟨a.val, ha⟩ r s : ℂ) := by
        unfold ewBosGaussMat ewPhiCoord; dsimp
        rw [if_neg (by omega), dif_pos (by omega), dif_pos (by omega), dif_pos ha]
        have hr' : (⟨15 + r.val - 15, by omega⟩ : Fin 4) = r := Fin.ext (by dsimp; omega)
        have hs' : (⟨15 + s.val - 15, by omega⟩ : Fin 4) = s := Fin.ext (by dsimp; omega)
        rw [hr', hs']
      rw [hval]
    · intro x _ y _ hxy
      apply Fin.ext; unfold ewPhiCoord at hxy; have := congrArg Fin.val hxy; dsimp at this; omega
  · intro t _ ht
    have hnot : ¬(15 ≤ t.val ∧ t.val < 19) := fun h =>
      ht (Finset.mem_image.mpr ⟨⟨t.val - 15, by omega⟩, Finset.mem_univ _, by
        apply Fin.ext; unfold ewPhiCoord; dsimp; omega⟩)
    have h0 : ewBosGaussMat a (ewPhiCoord r) t = 0 := by
      unfold ewBosGaussMat ewPhiCoord; dsimp
      rw [if_neg (by omega), dif_pos (by omega), dif_neg hnot]
    simp [h0]

theorem ewBosGaussDer_phi_u1 (r : Fin 4) :
    ewBosGaussDer 3 (X (ewPhiCoord r)) =
      ∑ s : Fin 4, (-smQuatYgen r s : ℂ) • X (ewPhiCoord s) := by
  unfold ewBosGaussDer
  rw [mvLinDer_X]
  have hr_lt : r.val < 4 := r.isLt
  rw [← Finset.sum_subset (s₁ := Finset.image ewPhiCoord Finset.univ) (Finset.subset_univ _)]
  · rw [Finset.sum_image]
    · refine Finset.sum_congr rfl fun s _ => ?_
      have hs_lt : s.val < 4 := s.isLt
      have hval : ewBosGaussMat 3 (ewPhiCoord r) (ewPhiCoord s) =
          (-smQuatYgen r s : ℂ) := by
        unfold ewBosGaussMat ewPhiCoord; dsimp
        rw [if_neg (by omega), dif_pos (by omega), dif_pos (by omega)]
        have hr' : (⟨15 + r.val - 15, by omega⟩ : Fin 4) = r := Fin.ext (by dsimp; omega)
        have hs' : (⟨15 + s.val - 15, by omega⟩ : Fin 4) = s := Fin.ext (by dsimp; omega)
        rw [hr', hs']
      rw [hval]
    · intro x _ y _ hxy
      apply Fin.ext; unfold ewPhiCoord at hxy; have := congrArg Fin.val hxy; dsimp at this; omega
  · intro t _ ht
    have hnot : ¬(15 ≤ t.val ∧ t.val < 19) := fun h =>
      ht (Finset.mem_image.mpr ⟨⟨t.val - 15, by omega⟩, Finset.mem_univ _, by
        apply Fin.ext; unfold ewPhiCoord; dsimp; omega⟩)
    have h0 : ewBosGaussMat 3 (ewPhiCoord r) t = 0 := by
      unfold ewBosGaussMat ewPhiCoord; dsimp
      split_ifs <;> first | omega | rfl
    simp [h0]

set_option maxHeartbeats 600000 in
-- Reason: Finset.sum_comm across 4-index EwPoly coordinate sums
/-- **Exact `SU(2)_L × U(1)_Y` Lie bracket of bosonic Gauss generators.** -/
theorem ewBosGaussPoly_bracket (a b : Fin 4) :
    ewBosGaussPoly a * ewBosGaussPoly b - ewBosGaussPoly b * ewBosGaussPoly a =
      ∑ c : Fin 4, (ewGaugeAlgebra.f a b c : ℂ) • ewBosGaussPoly c := by
  have hd : derComm (ewBosGaussDer a) (ewBosGaussDer b) =
      ∑ c : Fin 4, (ewGaugeAlgebra.f a b c : ℂ) • ewBosGaussDer c := by
    refine mvPoly_der_eq_of_X _ _ fun i => ?_
    change ewBosGaussDer a (ewBosGaussDer b (X i)) - ewBosGaussDer b (ewBosGaussDer a (X i)) =
      ∑ c : Fin 4, (ewGaugeAlgebra.f a b c : ℂ) • ewBosGaussDer c (X i)
    by_cases hk : i.val < 3
    · have hi : i = ewKCoord ⟨i.val, hk⟩ := by apply Fin.ext; rfl
      rw [hi]; simp
    · by_cases hW : i.val < 12
      · let j : Fin 3 := ⟨(i.val - 3) / 3, by omega⟩
        let m : Fin 3 := ⟨(i.val - 3) % 3, by omega⟩
        have hi : i = ewWCoord j m := by apply Fin.ext; unfold ewWCoord j m; dsimp; omega
        rw [hi]
        simp only [ewBosGaussDer_W, map_sum, Derivation.map_smul, Finset.smul_sum, smul_smul]
        rw [Finset.sum_comm]
        conv_lhs =>
          arg 2; rw [Finset.sum_comm]
        conv_rhs => rw [Finset.sum_comm]
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [← Finset.sum_smul, ← Finset.sum_smul, ← sub_smul, ← Finset.sum_smul]
        congr 1
        have hZ : ∀ a b : Fin 4, ∀ m p : Fin 3,
            ∑ n : Fin 3,
              ((if h : b.val < 3 then epsZ m n ⟨b.val, h⟩ else 0) *
                  (if h : a.val < 3 then epsZ n p ⟨a.val, h⟩ else 0) -
                (if h : a.val < 3 then epsZ m n ⟨a.val, h⟩ else 0) *
                  (if h : b.val < 3 then epsZ n p ⟨b.val, h⟩ else 0)) =
              ∑ c : Fin 4,
                (if h : a.val < 3 ∧ b.val < 3 ∧ c.val < 3 then
                    epsZ ⟨a.val, h.1⟩ ⟨b.val, h.2.1⟩ ⟨c.val, h.2.2⟩ else 0) *
                  (if h : c.val < 3 then epsZ m p ⟨c.val, h⟩ else 0) := by decide
        have hR : ((∑ n : Fin 3,
              ((if h : b.val < 3 then epsZ m n ⟨b.val, h⟩ else 0) *
                  (if h : a.val < 3 then epsZ n p ⟨a.val, h⟩ else 0) -
                (if h : a.val < 3 then epsZ m n ⟨a.val, h⟩ else 0) *
                  (if h : b.val < 3 then epsZ n p ⟨b.val, h⟩ else 0)) : ℤ) : ℂ) =
              ((∑ c : Fin 4,
                (if h : a.val < 3 ∧ b.val < 3 ∧ c.val < 3 then
                    epsZ ⟨a.val, h.1⟩ ⟨b.val, h.2.1⟩ ⟨c.val, h.2.2⟩ else 0) *
                  (if h : c.val < 3 then epsZ m p ⟨c.val, h⟩ else 0) : ℤ) : ℂ) := by
          exact_mod_cast hZ a b m p
        have hrew : ∀ (x y : Fin 3) (z : Fin 4),
            (ewStruct ⟨x.val, by omega⟩ ⟨y.val, by omega⟩ z : ℂ) =
              ((if h : z.val < 3 then epsZ x y ⟨z.val, h⟩ else 0 : ℤ) : ℂ) := fun x y z => by
          unfold ewStruct su2Struct
          by_cases hz : z.val < 3 <;> simp [hz, x.isLt, y.isLt]
        have hfrew : ∀ (c : Fin 4),
            (ewGaugeAlgebra.f a b c : ℂ) =
              ((if h : a.val < 3 ∧ b.val < 3 ∧ c.val < 3 then
                  epsZ ⟨a.val, h.1⟩ ⟨b.val, h.2.1⟩ ⟨c.val, h.2.2⟩ else 0 : ℤ) : ℂ) := fun c => by
          change (ewStruct a b c : ℂ) = _
          unfold ewStruct su2Struct; split_ifs <;> simp
        simp only [hrew, hfrew]
        push_cast at hR ⊢
        simpa [mul_comm, mul_left_comm, mul_assoc] using hR
      · by_cases hB : i.val < 15
        · have hi : i = ewBCoord ⟨i.val - 12, by omega⟩ := by
            apply Fin.ext; unfold ewBCoord; dsimp; omega
          rw [hi]; simp
        · let r : Fin 4 := ⟨i.val - 15, by omega⟩
          have hi : i = ewPhiCoord r := by apply Fin.ext; unfold ewPhiCoord r; dsimp; omega
          rw [hi]
          by_cases ha : a.val < 3 <;> by_cases hb : b.val < 3
          · simp only [ewBosGaussDer_phi_su2 a ha, ewBosGaussDer_phi_su2 b hb,
              map_sum, Derivation.map_smul, Finset.smul_sum, smul_smul]
            rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ)
                (f := fun s t => ((smQuatTgen ⟨a.val, ha⟩ r s : ℂ) *
                  (smQuatTgen ⟨b.val, hb⟩ s t : ℂ)) • X (ewPhiCoord t))]
            have hrhs : ∑ c : Fin 4,
                (ewGaugeAlgebra.f a b c : ℂ) • ewBosGaussDer c (X (ewPhiCoord r)) =
                ∑ t : Fin 4,
                  (∑ c : Fin 3, (su2Struct ⟨a.val, ha⟩ ⟨b.val, hb⟩ c : ℂ) *
                    (smQuatTgen c r t : ℂ)) • X (ewPhiCoord t) := by
              rw [Fin.sum_univ_four]
              have h3 : ewGaugeAlgebra.f a b 3 = 0 := by
                change ewStruct a b 3 = 0; unfold ewStruct; simp
              simp only [h3, Complex.ofReal_zero, zero_smul, add_zero]
              rw [ewBosGaussDer_phi_su2 0 (by decide) r,
                  ewBosGaussDer_phi_su2 1 (by decide) r,
                  ewBosGaussDer_phi_su2 2 (by decide) r]
              have hf0 : ewGaugeAlgebra.f a b 0 = su2Struct ⟨a.val, ha⟩ ⟨b.val, hb⟩ 0 := by
                change ewStruct a b 0 = _; unfold ewStruct; simp [ha, hb]
              have hf1 : ewGaugeAlgebra.f a b 1 = su2Struct ⟨a.val, ha⟩ ⟨b.val, hb⟩ 1 := by
                change ewStruct a b 1 = _; unfold ewStruct; simp [ha, hb]
              have hf2 : ewGaugeAlgebra.f a b 2 = su2Struct ⟨a.val, ha⟩ ⟨b.val, hb⟩ 2 := by
                change ewStruct a b 2 = _; unfold ewStruct; simp [ha, hb]
              rw [hf0, hf1, hf2]
              simp only [Finset.smul_sum, smul_smul, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun t _ => ?_
              rw [← add_smul, ← add_smul, Fin.sum_univ_three]
              rfl
            rw [hrhs, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun t _ => ?_
            rw [← Finset.sum_smul, ← Finset.sum_smul, ← sub_smul]
            congr 1
            have hbkt := congrFun (congrFun (smQuatTgen_bracket ⟨a.val, ha⟩ ⟨b.val, hb⟩) r) t
            simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.neg_apply, Matrix.sum_apply,
              Matrix.smul_apply, smul_eq_mul, Matrix.of_apply] at hbkt
            have hR : (∑ s : Fin 4, smQuatTgen ⟨b.val, hb⟩ r s * smQuatTgen ⟨a.val, ha⟩ s t) -
                (∑ s : Fin 4, smQuatTgen ⟨a.val, ha⟩ r s * smQuatTgen ⟨b.val, hb⟩ s t) =
                ∑ c : Fin 3, su2Struct ⟨a.val, ha⟩ ⟨b.val, hb⟩ c * smQuatTgen c r t := by
              linarith
            exact_mod_cast hR
          · have hb3 : b = 3 := by apply Fin.ext; omega
            subst hb3
            have hrhs : ∑ c : Fin 4, (ewGaugeAlgebra.f a 3 c : ℂ) • ewBosGaussDer c (X (ewPhiCoord r)) = 0 :=
              Finset.sum_eq_zero fun c _ => by
                have : ewGaugeAlgebra.f a 3 c = 0 := by
                  change ewStruct a 3 c = 0; unfold ewStruct; simp
                simp [this]
            rw [hrhs]
            simp only [ewBosGaussDer_phi_su2 a ha, ewBosGaussDer_phi_u1, map_sum, Derivation.map_smul,
              Finset.smul_sum, smul_smul]
            rw [Finset.sum_comm]
            conv_lhs => arg 2; rw [Finset.sum_comm]
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_eq_zero fun t _ => ?_
            rw [← Finset.sum_smul, ← Finset.sum_smul, ← sub_smul]
            have hcm := congrFun (congrFun (smQuatTgen_comm_smQuatYgen ⟨a.val, ha⟩) r) t
            simp only [Matrix.mul_apply, Matrix.of_apply] at hcm
            have hR : (∑ s : Fin 4, (-smQuatYgen r s) * smQuatTgen ⟨a.val, ha⟩ s t) -
                (∑ s : Fin 4, smQuatTgen ⟨a.val, ha⟩ r s * (-smQuatYgen s t)) = 0 := by
              simp only [neg_mul, mul_neg, Finset.sum_neg_distrib]; linarith
            have hC : (∑ s : Fin 4, (-smQuatYgen r s : ℂ) * (smQuatTgen ⟨a.val, ha⟩ s t : ℂ)) -
                (∑ s : Fin 4, (smQuatTgen ⟨a.val, ha⟩ r s : ℂ) * (-smQuatYgen s t : ℂ)) = 0 := by
              exact_mod_cast hR
            rw [hC, zero_smul]
          · have ha3 : a = 3 := by apply Fin.ext; omega
            subst ha3
            have hrhs : ∑ c : Fin 4, (ewGaugeAlgebra.f 3 b c : ℂ) • ewBosGaussDer c (X (ewPhiCoord r)) = 0 :=
              Finset.sum_eq_zero fun c _ => by
                have : ewGaugeAlgebra.f 3 b c = 0 := by
                  change ewStruct 3 b c = 0; unfold ewStruct; simp
                simp [this]
            rw [hrhs]
            simp only [ewBosGaussDer_phi_su2 b hb, ewBosGaussDer_phi_u1, map_sum, Derivation.map_smul,
              Finset.smul_sum, smul_smul]
            rw [Finset.sum_comm]
            conv_lhs => arg 2; rw [Finset.sum_comm]
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_eq_zero fun t _ => ?_
            rw [← Finset.sum_smul, ← Finset.sum_smul, ← sub_smul]
            have hcm := congrFun (congrFun (smQuatTgen_comm_smQuatYgen ⟨b.val, hb⟩) r) t
            simp only [Matrix.mul_apply, Matrix.of_apply] at hcm
            have hR : (∑ s : Fin 4, smQuatTgen ⟨b.val, hb⟩ r s * (-smQuatYgen s t)) -
                (∑ s : Fin 4, (-smQuatYgen r s) * smQuatTgen ⟨b.val, hb⟩ s t) = 0 := by
              simp only [neg_mul, mul_neg, Finset.sum_neg_distrib]; linarith
            have hC : (∑ s : Fin 4, (smQuatTgen ⟨b.val, hb⟩ r s : ℂ) * (-smQuatYgen s t : ℂ)) -
                (∑ s : Fin 4, (-smQuatYgen r s : ℂ) * (smQuatTgen ⟨b.val, hb⟩ s t : ℂ)) = 0 := by
              exact_mod_cast hR
            rw [hC, zero_smul]
          · have ha3 : a = 3 := by apply Fin.ext; omega
            have hb3 : b = 3 := by apply Fin.ext; omega
            subst ha3; subst hb3
            have hrhs : ∑ c : Fin 4, (ewGaugeAlgebra.f 3 3 c : ℂ) • ewBosGaussDer c (X (ewPhiCoord r)) = 0 :=
              Finset.sum_eq_zero fun c _ => by
                have : ewGaugeAlgebra.f 3 3 c = 0 := by
                  change ewStruct 3 3 c = 0; unfold ewStruct; simp
                simp [this]
            rw [hrhs, sub_self]
  exact LinearMap.ext fun p => by
    have hp := congrArg (fun D => D p) hd
    simpa [ewBosGaussPoly, LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.smul_apply] using hp

/-- Abelian/non-Abelian cross product `(k × W^m)_i`. -/
def ewWCross (i m : Fin 3) : EwPoly :=
  ∑ j : Fin 3, ∑ l : Fin 3, (levi i j l : ℂ) • (X (ewKCoord j) * X (ewWCoord l m))

/-- Non-Abelian `W` commutator magnetic term `(gw/2) ∑_{p,q,j,l} ε_{mpq} ε_{ijl} W_j^p W_l^q`. -/
def ewWComm (gw : ℝ) (i m : Fin 3) : EwPoly :=
  ((gw / 2 : ℝ) : ℂ) • ∑ p : Fin 3, ∑ q : Fin 3, ∑ j : Fin 3, ∑ l : Fin 3,
    ((su2Struct m p q * levi i j l : ℝ) : ℂ) • (X (ewWCoord j p) * X (ewWCoord l q))

/-- Total `W` field strength `F_{W,i}^m = (k × W^m)_i + ewWComm gw i m`. -/
def ewWField (gw : ℝ) (i m : Fin 3) : EwPoly :=
  ewWCross i m + ewWComm gw i m

/-- Abelian `U(1)_Y` magnetic curl `(k × B)_i`. -/
def ewBCross (i : Fin 3) : EwPoly :=
  ∑ j : Fin 3, ∑ l : Fin 3, (levi i j l : ℂ) • (X (ewKCoord j) * X (ewBCoord l))

/-- Higgs covariant derivative `D_j φ_r = k_j φ_r + gw ∑_{m,s} W_j^m T^m_{rs} φ_s + gY B_j ∑_s (-Y_{rs}) φ_s`. -/
def ewCovPhi (gw gY : ℝ) (j : Fin 3) (r : Fin 4) : EwPoly :=
  X (ewKCoord j) * X (ewPhiCoord r) +
  (gw : ℂ) • ∑ m : Fin 3, ∑ s : Fin 4, (smQuatTgen m r s : ℂ) • (X (ewWCoord j m) * X (ewPhiCoord s)) +
  (gY : ℂ) • (X (ewBCoord j) * ∑ s : Fin 4, (-smQuatYgen r s : ℂ) • X (ewPhiCoord s))

/-- Higgs norm squared `|φ|² = ∑_r φ_r²`. -/
def ewPhiNormSq : EwPoly := ∑ r : Fin 4, X (ewPhiCoord r) * X (ewPhiCoord r)

/-- **Full bosonic Electroweak + Higgs Weyl-gauge Hamiltonian** on `EwPoly`. -/
def ewBosHamPoly (gw gY lam v : ℝ) : Module.End ℂ EwPoly :=
  ((1 / 2 : ℝ) : ℂ) •
    ((∑ j : Fin 3, ∑ m : Fin 3, ((-Complex.I) • (pderiv (ewWCoord j m)).toLinearMap) *
        ((-Complex.I) • (pderiv (ewWCoord j m)).toLinearMap)) +
     (∑ j : Fin 3, ((-Complex.I) • (pderiv (ewBCoord j)).toLinearMap) *
        ((-Complex.I) • (pderiv (ewBCoord j)).toLinearMap)) +
     (∑ r : Fin 4, ((-Complex.I) • (pderiv (ewPhiCoord r)).toLinearMap) *
        ((-Complex.I) • (pderiv (ewPhiCoord r)).toLinearMap))) +
  ((1 / 2 : ℝ) : ℂ) • mulOp (∑ i : Fin 3, ∑ m : Fin 3, ewWField gw i m * ewWField gw i m) +
  ((1 / 2 : ℝ) : ℂ) • mulOp (∑ i : Fin 3, ewBCross i * ewBCross i) +
  ((1 / 2 : ℝ) : ℂ) • mulOp (∑ j : Fin 3, ∑ r : Fin 4, ewCovPhi gw gY j r * ewCovPhi gw gY j r) +
  ((lam / 4 : ℝ) : ℂ) • mulOp ((ewPhiNormSq - C ((v ^ 2 : ℝ) : ℂ)) * (ewPhiNormSq - C ((v ^ 2 : ℝ) : ℂ)))

/-- Matrix form of the `SU(2)_L` structure constants acting on `Fin 3` colour/weak indices. -/
def ewWStruct (a : Fin 4) : Matrix (Fin 3) (Fin 3) ℂ :=
  fun m n => (ewStruct ⟨m.val, by omega⟩ ⟨n.val, by omega⟩ a : ℂ)

set_option maxHeartbeats 600000 in
-- Reason: Finset.sum_comm across 5-index SU(2)_L Jacobi identity on EwPoly
theorem ewBosGaussDer_WField (a : Fin 4) (gw : ℝ) (i m : Fin 3) :
    ewBosGaussDer a (ewWField gw i m) =
      ∑ n : Fin 3, ewWStruct a m n • ewWField gw i n := by
  have hcross : ewBosGaussDer a (ewWCross i m) =
      ∑ n : Fin 3, (ewStruct ⟨m.val, by omega⟩ ⟨n.val, by omega⟩ a : ℂ) • ewWCross i n := by
    unfold ewWCross
    simp only [map_sum, Derivation.map_smul, Derivation.leibniz, ewBosGaussDer_k, ewBosGaussDer_W,
      smul_eq_mul, mul_zero, add_zero, Finset.mul_sum, mul_smul_comm, Finset.smul_sum, smul_smul]
    calc ∑ j : Fin 3, ∑ l : Fin 3, ∑ n : Fin 3,
          ((levi i j l : ℂ) * (ewStruct ⟨m.val, by omega⟩ ⟨n.val, by omega⟩ a : ℂ)) •
            (X (ewKCoord j) * X (ewWCoord l n))
        = ∑ j : Fin 3, ∑ n : Fin 3, ∑ l : Fin 3,
            ((levi i j l : ℂ) * (ewStruct ⟨m.val, by omega⟩ ⟨n.val, by omega⟩ a : ℂ)) •
              (X (ewKCoord j) * X (ewWCoord l n)) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ n : Fin 3, ∑ j : Fin 3, ∑ l : Fin 3,
            ((ewStruct ⟨m.val, by omega⟩ ⟨n.val, by omega⟩ a : ℂ) * (levi i j l : ℂ)) •
              (X (ewKCoord j) * X (ewWCoord l n)) := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
            Finset.sum_congr rfl fun _ _ => by rw [mul_comm]
  have hcomm : ewBosGaussDer a (ewWComm gw i m) =
      ∑ n : Fin 3, (ewStruct ⟨m.val, by omega⟩ ⟨n.val, by omega⟩ a : ℂ) • ewWComm gw i n := by
    by_cases ha : a.val < 3
    · let a3 : Fin 3 := ⟨a.val, ha⟩
      have hstr : ∀ x y : Fin 3, ewStruct ⟨x.val, by omega⟩ ⟨y.val, by omega⟩ a = su2Struct x y a3 := by
        intro x y; unfold ewStruct; simp [ha, x.isLt, y.isLt, a3]
      unfold ewWComm
      simp only [Derivation.map_smul, map_sum, Derivation.leibniz, ewBosGaussDer_W, hstr, smul_eq_mul,
        Finset.smul_sum, Finset.mul_sum, Finset.sum_mul, smul_smul]
      have hjac : ∀ m p q : Fin 3,
          (∑ r : Fin 3, su2Struct m r q * su2Struct r p a3) +
          (∑ r : Fin 3, su2Struct m p r * su2Struct r q a3) =
          ∑ n : Fin 3, su2Struct m n a3 * su2Struct n p q := by
        have hZ : ∀ a' m' p' q' : Fin 3,
            (∑ r : Fin 3, epsZ m' r q' * epsZ r p' a') +
            (∑ r : Fin 3, epsZ m' p' r * epsZ r q' a') =
            ∑ n : Fin 3, epsZ m' n a' * epsZ n p' q' := by decide
        intro m' p' q'
        have := hZ a3 m' p' q'
        unfold su2Struct; exact_mod_cast this
      -- Re-index directly over `j, l` and `p, q`
      have : ∑ p : Fin 3, ∑ q : Fin 3, ∑ j : Fin 3, ∑ l : Fin 3,
          ((gw / 2 : ℝ) : ℂ) • (((su2Struct m p q * levi i j l : ℝ) : ℂ) •
            ((X (ewWCoord j p) : EwPoly) *
                ∑ n : Fin 3, (su2Struct q n a3 : ℂ) • (X (ewWCoord l n) : EwPoly) +
             (X (ewWCoord l q) : EwPoly) *
                ∑ n : Fin 3, (su2Struct p n a3 : ℂ) • (X (ewWCoord j n) : EwPoly))) =
          ∑ n : Fin 3, (su2Struct m n a3 : ℂ) • (((gw / 2 : ℝ) : ℂ) •
            ∑ p : Fin 3, ∑ q : Fin 3, ∑ j : Fin 3, ∑ l : Fin 3,
              ((su2Struct n p q * levi i j l : ℝ) : ℂ) •
                ((X (ewWCoord j p) : EwPoly) * (X (ewWCoord l q) : EwPoly))) := by
        -- Pull sums out and match coefficients of X (ewWCoord j p) * X (ewWCoord l q)
        simp only [Finset.mul_sum, mul_smul_comm, smul_add, Finset.smul_sum, smul_smul]
        simp_rw [Finset.sum_add_distrib]
        have hLHS1 :
            ∑ p : Fin 3, ∑ q : Fin 3, ∑ j : Fin 3, ∑ l : Fin 3, ∑ n : Fin 3,
              (((gw / 2 : ℝ) : ℂ) * ((su2Struct m p q * levi i j l : ℝ) : ℂ) * (su2Struct q n a3 : ℂ)) •
                ((X (ewWCoord j p) : EwPoly) * (X (ewWCoord l n) : EwPoly)) =
            ∑ j : Fin 3, ∑ l : Fin 3, ∑ p : Fin 3, ∑ n : Fin 3,
              (((gw / 2 : ℝ) : ℂ) * (levi i j l : ℂ) *
                (∑ q : Fin 3, (su2Struct m p q : ℂ) * (su2Struct q n a3 : ℂ))) •
                ((X (ewWCoord j p) : EwPoly) * (X (ewWCoord l n) : EwPoly)) := by
          trans ∑ j : Fin 3, ∑ l : Fin 3, ∑ p : Fin 3, ∑ n : Fin 3, ∑ q : Fin 3,
              (((gw / 2 : ℝ) : ℂ) * ((su2Struct m p q * levi i j l : ℝ) : ℂ) * (su2Struct q n a3 : ℂ)) •
                ((X (ewWCoord j p) : EwPoly) * (X (ewWCoord l n) : EwPoly))
          · have perm : ∀ (f : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → EwPoly),
                ∑ p, ∑ q, ∑ j, ∑ l, ∑ n, f p q j l n =
                  ∑ j, ∑ l, ∑ p, ∑ n, ∑ q, f p q j l n := fun f => by
              calc ∑ p, ∑ q, ∑ j, ∑ l, ∑ n, f p q j l n
                  = ∑ p, ∑ j, ∑ q, ∑ l, ∑ n, f p q j l n :=
                    Finset.sum_congr rfl fun _ _ => Finset.sum_comm
                _ = ∑ j, ∑ p, ∑ q, ∑ l, ∑ n, f p q j l n := Finset.sum_comm
                _ = ∑ j, ∑ p, ∑ l, ∑ q, ∑ n, f p q j l n :=
                    Finset.sum_congr rfl fun _ _ =>
                      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
                _ = ∑ j, ∑ l, ∑ p, ∑ q, ∑ n, f p q j l n :=
                    Finset.sum_congr rfl fun _ _ => Finset.sum_comm
                _ = ∑ j, ∑ l, ∑ p, ∑ n, ∑ q, f p q j l n :=
                    Finset.sum_congr rfl fun _ _ =>
                      Finset.sum_congr rfl fun _ _ =>
                        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            exact perm (fun p q j l n =>
              (((gw / 2 : ℝ) : ℂ) * ((su2Struct m p q * levi i j l : ℝ) : ℂ) *
                (su2Struct q n a3 : ℂ)) •
                ((X (ewWCoord j p) : EwPoly) * (X (ewWCoord l n) : EwPoly)))
          · refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ =>
              Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun n _ => ?_
            rw [← Finset.sum_smul, Finset.mul_sum]
            congr 1; refine Finset.sum_congr rfl fun q _ => by push_cast; ring
        have hLHS2 :
            ∑ p : Fin 3, ∑ q : Fin 3, ∑ j : Fin 3, ∑ l : Fin 3, ∑ n : Fin 3,
              (((gw / 2 : ℝ) : ℂ) * ((su2Struct m p q * levi i j l : ℝ) : ℂ) * (su2Struct p n a3 : ℂ)) •
                ((X (ewWCoord l q) : EwPoly) * (X (ewWCoord j n) : EwPoly)) =
            ∑ j : Fin 3, ∑ l : Fin 3, ∑ n : Fin 3, ∑ q : Fin 3,
              (((gw / 2 : ℝ) : ℂ) * (levi i j l : ℂ) *
                (∑ p : Fin 3, (su2Struct m p q : ℂ) * (su2Struct p n a3 : ℂ))) •
                ((X (ewWCoord j n) : EwPoly) * (X (ewWCoord l q) : EwPoly)) := by
          trans ∑ j : Fin 3, ∑ l : Fin 3, ∑ n : Fin 3, ∑ q : Fin 3, ∑ p : Fin 3,
              (((gw / 2 : ℝ) : ℂ) * ((su2Struct m p q * levi i j l : ℝ) : ℂ) * (su2Struct p n a3 : ℂ)) •
                ((X (ewWCoord j n) : EwPoly) * (X (ewWCoord l q) : EwPoly))
          · have hprod : (∑ p : Fin 3, ∑ q : Fin 3, ∑ j : Fin 3, ∑ l : Fin 3, ∑ n : Fin 3,
                (((gw / 2 : ℝ) : ℂ) * ((su2Struct m p q * levi i j l : ℝ) : ℂ) *
                  (su2Struct p n a3 : ℂ)) •
                  ((X (ewWCoord l q) : EwPoly) * (X (ewWCoord j n) : EwPoly))) =
                ∑ p : Fin 3, ∑ q : Fin 3, ∑ j : Fin 3, ∑ l : Fin 3, ∑ n : Fin 3,
                  (((gw / 2 : ℝ) : ℂ) * ((su2Struct m p q * levi i j l : ℝ) : ℂ) *
                    (su2Struct p n a3 : ℂ)) •
                    ((X (ewWCoord j n) : EwPoly) * (X (ewWCoord l q) : EwPoly)) := by
              refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ =>
                Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ =>
                  Finset.sum_congr rfl fun n _ => ?_
              rw [mul_comm (X (ewWCoord l q) : EwPoly) (X (ewWCoord j n) : EwPoly)]
            rw [hprod]
            have perm : ∀ (f : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → EwPoly),
                ∑ p, ∑ q, ∑ j, ∑ l, ∑ n, f p q j l n =
                  ∑ j, ∑ l, ∑ n, ∑ q, ∑ p, f p q j l n := fun f => by
              calc ∑ p, ∑ q, ∑ j, ∑ l, ∑ n, f p q j l n
                  = ∑ p, ∑ j, ∑ q, ∑ l, ∑ n, f p q j l n :=
                    Finset.sum_congr rfl fun p _ => Finset.sum_comm
                _ = ∑ j, ∑ p, ∑ q, ∑ l, ∑ n, f p q j l n := Finset.sum_comm
                _ = ∑ j, ∑ p, ∑ l, ∑ q, ∑ n, f p q j l n :=
                    Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun p _ =>
                      Finset.sum_comm
                _ = ∑ j, ∑ l, ∑ p, ∑ q, ∑ n, f p q j l n :=
                    Finset.sum_congr rfl fun j _ => Finset.sum_comm
                _ = ∑ j, ∑ l, ∑ p, ∑ n, ∑ q, f p q j l n :=
                    Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ =>
                      Finset.sum_congr rfl fun p _ => Finset.sum_comm
                _ = ∑ j, ∑ l, ∑ n, ∑ p, ∑ q, f p q j l n :=
                    Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ =>
                      Finset.sum_comm
                _ = ∑ j, ∑ l, ∑ n, ∑ q, ∑ p, f p q j l n :=
                    Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ =>
                      Finset.sum_congr rfl fun n _ => Finset.sum_comm
            exact perm _
          · refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ =>
              Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun q _ => ?_
            rw [← Finset.sum_smul, Finset.mul_sum]
            congr 1; refine Finset.sum_congr rfl fun p _ => by push_cast; ring
        have hRHS :
            ∑ n : Fin 3, ∑ p : Fin 3, ∑ q : Fin 3, ∑ j : Fin 3, ∑ l : Fin 3,
              ((su2Struct m n a3 : ℂ) * ((gw / 2 : ℝ) : ℂ) * ((su2Struct n p q * levi i j l : ℝ) : ℂ)) •
                ((X (ewWCoord j p) : EwPoly) * (X (ewWCoord l q) : EwPoly)) =
            ∑ j : Fin 3, ∑ l : Fin 3, ∑ p : Fin 3, ∑ q : Fin 3,
              (((gw / 2 : ℝ) : ℂ) * (levi i j l : ℂ) *
                (∑ n : Fin 3, (su2Struct m n a3 : ℂ) * (su2Struct n p q : ℂ))) •
                ((X (ewWCoord j p) : EwPoly) * (X (ewWCoord l q) : EwPoly)) := by
          trans ∑ j : Fin 3, ∑ l : Fin 3, ∑ p : Fin 3, ∑ q : Fin 3, ∑ n : Fin 3,
              ((su2Struct m n a3 : ℂ) * ((gw / 2 : ℝ) : ℂ) * ((su2Struct n p q * levi i j l : ℝ) : ℂ)) •
                ((X (ewWCoord j p) : EwPoly) * (X (ewWCoord l q) : EwPoly))
          · calc ∑ n, ∑ p, ∑ q, ∑ j, ∑ l, _
                = ∑ p, ∑ n, ∑ q, ∑ j, ∑ l, _ := Finset.sum_comm
              _ = ∑ p, ∑ q, ∑ n, ∑ j, ∑ l, _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
              _ = ∑ p, ∑ q, ∑ j, ∑ n, ∑ l, _ := Finset.sum_congr rfl fun _ _ =>
                    Finset.sum_congr rfl fun _ _ => Finset.sum_comm
              _ = ∑ p, ∑ q, ∑ j, ∑ l, ∑ n, _ := Finset.sum_congr rfl fun _ _ =>
                    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
              _ = ∑ p, ∑ j, ∑ q, ∑ l, ∑ n, _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
              _ = ∑ j, ∑ p, ∑ q, ∑ l, ∑ n, _ := Finset.sum_comm
              _ = ∑ j, ∑ p, ∑ l, ∑ q, ∑ n, _ := Finset.sum_congr rfl fun _ _ =>
                    Finset.sum_congr rfl fun _ _ => Finset.sum_comm
              _ = ∑ j, ∑ l, ∑ p, ∑ q, ∑ n, _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          · refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ =>
              Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
            rw [← Finset.sum_smul, Finset.mul_sum]
            congr 1; refine Finset.sum_congr rfl fun n _ => by push_cast; ring
        have hLHS1' := by simpa only [mul_assoc] using hLHS1
        have hLHS2' := by simpa only [mul_assoc] using hLHS2
        have hRHS' := by simpa only [mul_assoc] using hRHS
        rw [hLHS1', hLHS2', hRHS', ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [← add_smul]
        congr 1
        have hJ : (∑ r : Fin 3, (su2Struct m p r : ℂ) * (su2Struct r q a3 : ℂ)) +
            (∑ r : Fin 3, (su2Struct m r q : ℂ) * (su2Struct r p a3 : ℂ)) =
            ∑ n : Fin 3, (su2Struct m n a3 : ℂ) * (su2Struct n p q : ℂ) := by
          exact_mod_cast (by linarith [hjac m p q] : _)
        linear_combination ((gw / 2 : ℝ) : ℂ) * (levi i j l : ℂ) * hJ
      simpa only [Finset.smul_sum, smul_add, Finset.mul_sum, smul_smul] using this
    · have ha3 : a = 3 := by apply Fin.ext; omega
      subst ha3
      unfold ewWComm
      have h0 : ∀ j x : Fin 3, ewBosGaussDer 3 (X (ewWCoord j x)) = 0 := fun j x => by
        rw [ewBosGaussDer_W]
        exact Finset.sum_eq_zero fun n _ => by unfold ewStruct; simp
      have hR0 : ∀ x y : Fin 3, ewStruct ⟨x.val, by omega⟩ ⟨y.val, by omega⟩ 3 = 0 := fun x y => by
        unfold ewStruct; simp
      simp [h0, hR0]
  unfold ewWField
  rw [map_add, hcross, hcomm, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun n _ => (smul_add _ _ _).symm

set_option maxHeartbeats 600000 in
-- Reason: Finset.sum_comm across 4-index Higgs covariant derivative on EwPoly
theorem ewBosGaussDer_covPhi (a : Fin 4) (gw gY : ℝ) (j : Fin 3) (r : Fin 4) :
    ewBosGaussDer a (ewCovPhi gw gY j r) =
      ∑ s : Fin 4,
        (if ha : a.val < 3 then (smQuatTgen ⟨a.val, ha⟩ r s : ℂ) else (-smQuatYgen r s : ℂ)) •
          ewCovPhi gw gY j s := by
  by_cases ha : a.val < 3
  · let a3 : Fin 3 := ⟨a.val, ha⟩
    have ha_eq : a = ⟨a3.val, by omega⟩ := rfl
    have hstr : ∀ x y : Fin 3, ewStruct ⟨x.val, by omega⟩ ⟨y.val, by omega⟩ a = su2Struct x y a3 := by
      intro x y; unfold ewStruct; simp [ha, x.isLt, y.isLt, a3]
    simp only [ha, dite_true]
    unfold ewCovPhi
    have h1 : ewBosGaussDer a (X (ewKCoord j) * X (ewPhiCoord r)) =
        ∑ s : Fin 4, (smQuatTgen a3 r s : ℂ) • (X (ewKCoord j) * X (ewPhiCoord s)) := by
      rw [Derivation.leibniz, ewBosGaussDer_k, ewBosGaussDer_phi_su2 a ha, smul_eq_mul, smul_eq_mul,
        mul_zero, add_zero, Finset.mul_sum]
      exact Finset.sum_congr rfl fun s _ => by rw [mul_smul_comm]
    have h3 : ewBosGaussDer a
          ((gY : ℂ) • (X (ewBCoord j) * ∑ s : Fin 4, (-smQuatYgen r s : ℂ) • X (ewPhiCoord s))) =
        ∑ t : Fin 4, (smQuatTgen a3 r t : ℂ) •
          ((gY : ℂ) • (X (ewBCoord j) * ∑ s : Fin 4, (-smQuatYgen t s : ℂ) • X (ewPhiCoord s))) := by
      simp only [Derivation.map_smul, Derivation.leibniz, ewBosGaussDer_B, map_sum,
        ewBosGaussDer_phi_su2 a ha, smul_eq_mul, mul_zero, add_zero, Finset.smul_sum,
        Finset.mul_sum, mul_smul_comm, smul_smul]
      rw [Finset.sum_comm]
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => ?_
      simp_rw [← Finset.sum_smul]
      congr 1
      have hcm := congrFun (congrFun (smQuatTgen_comm_smQuatYgen a3) r) u
      simp only [Matrix.mul_apply, Matrix.of_apply] at hcm
      have hR : ∑ s : Fin 4, (-smQuatYgen r s) * smQuatTgen a3 s u =
          ∑ t : Fin 4, smQuatTgen a3 r t * (-smQuatYgen t u) := by
        simp only [neg_mul, mul_neg, Finset.sum_neg_distrib]; linarith
      have hC : ∑ s : Fin 4, (-smQuatYgen r s : ℂ) * (smQuatTgen a3 s u : ℂ) =
          ∑ t : Fin 4, (smQuatTgen a3 r t : ℂ) * (-smQuatYgen t u : ℂ) := by
        exact_mod_cast hR
      simp_rw [mul_assoc]
      calc ∑ s : Fin 4, (gY : ℂ) * ((-smQuatYgen r s : ℂ) * (smQuatTgen a3 s u : ℂ))
          = (gY : ℂ) * ∑ s : Fin 4, (-smQuatYgen r s : ℂ) * (smQuatTgen a3 s u : ℂ) := by
              rw [Finset.mul_sum]
        _ = (gY : ℂ) * ∑ t : Fin 4, (smQuatTgen a3 r t : ℂ) * (-smQuatYgen t u : ℂ) := by rw [hC]
        _ = ∑ t : Fin 4, (smQuatTgen a3 r t : ℂ) * ((gY : ℂ) * (-smQuatYgen t u : ℂ)) := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun t _ => by ring
    have h2 : ewBosGaussDer a
          ((gw : ℂ) • ∑ m : Fin 3, ∑ s : Fin 4, (smQuatTgen m r s : ℂ) •
            (X (ewWCoord j m) * X (ewPhiCoord s))) =
        ∑ t : Fin 4, (smQuatTgen a3 r t : ℂ) •
          ((gw : ℂ) • ∑ m : Fin 3, ∑ u : Fin 4, (smQuatTgen m t u : ℂ) •
            (X (ewWCoord j m) * X (ewPhiCoord u))) := by
      simp only [Derivation.map_smul, map_sum, Derivation.leibniz, ewBosGaussDer_W, hstr,
        ewBosGaussDer_phi_su2 a ha, smul_eq_mul, Finset.mul_sum, Finset.sum_mul, Finset.smul_sum,
        smul_add, smul_smul, mul_smul_comm, Finset.sum_add_distrib]
      have hA : ∑ m : Fin 3, ∑ s : Fin 4, ∑ n : Fin 3,
          ((gw : ℂ) * (smQuatTgen m r s : ℂ) * (su2Struct m n a3 : ℂ)) •
            ((X (ewPhiCoord s) : EwPoly) * (X (ewWCoord j n) : EwPoly)) =
          ∑ n : Fin 3, ∑ s : Fin 4,
            ((gw : ℂ) * ∑ m : Fin 3, (su2Struct m n a3 : ℂ) * (smQuatTgen m r s : ℂ)) •
              ((X (ewWCoord j n) : EwPoly) * (X (ewPhiCoord s) : EwPoly)) := by
        trans ∑ n : Fin 3, ∑ s : Fin 4, ∑ m : Fin 3,
            ((gw : ℂ) * (smQuatTgen m r s : ℂ) * (su2Struct m n a3 : ℂ)) •
              ((X (ewWCoord j n) : EwPoly) * (X (ewPhiCoord s) : EwPoly))
        · simp_rw [mul_comm ((X (ewPhiCoord _)) : EwPoly) ((X (ewWCoord _ _)) : EwPoly)]
          calc ∑ m, ∑ s, ∑ n, _
              = ∑ m, ∑ n, ∑ s, _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            _ = ∑ n, ∑ m, ∑ s, _ := Finset.sum_comm
            _ = ∑ n, ∑ s, ∑ m, _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        · refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun s _ => ?_
          rw [← Finset.sum_smul, Finset.mul_sum]
          congr 1; refine Finset.sum_congr rfl fun m _ => by ring
      have hB : ∑ m : Fin 3, ∑ s : Fin 4, ∑ u : Fin 4,
          ((gw : ℂ) * (smQuatTgen m r s : ℂ) * (smQuatTgen a3 s u : ℂ)) •
            ((X (ewWCoord j m) : EwPoly) * (X (ewPhiCoord u) : EwPoly)) =
          ∑ m : Fin 3, ∑ u : Fin 4,
            ((gw : ℂ) * ∑ s : Fin 4, (smQuatTgen m r s : ℂ) * (smQuatTgen a3 s u : ℂ)) •
              ((X (ewWCoord j m) : EwPoly) * (X (ewPhiCoord u) : EwPoly)) := by
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [← Finset.sum_smul, Finset.mul_sum]
        congr 1; refine Finset.sum_congr rfl fun s _ => by ring
      have hR : ∑ t : Fin 4, ∑ m : Fin 3, ∑ u : Fin 4,
          ((smQuatTgen a3 r t : ℂ) * (gw : ℂ) * (smQuatTgen m t u : ℂ)) •
            ((X (ewWCoord j m) : EwPoly) * (X (ewPhiCoord u) : EwPoly)) =
          ∑ m : Fin 3, ∑ u : Fin 4,
            ((gw : ℂ) * ∑ t : Fin 4, (smQuatTgen a3 r t : ℂ) * (smQuatTgen m t u : ℂ)) •
              ((X (ewWCoord j m) : EwPoly) * (X (ewPhiCoord u) : EwPoly)) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [← Finset.sum_smul, Finset.mul_sum]
        congr 1; refine Finset.sum_congr rfl fun t _ => by ring
      have hR' := by simpa only [mul_assoc] using hR
      rw [hA, hB, hR', ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [← add_smul]
      congr 1
      have hbkt := congrFun (congrFun (smQuatTgen_bracket a3 m) r) u
      simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.neg_apply, Matrix.sum_apply,
        Matrix.smul_apply, smul_eq_mul, Matrix.of_apply] at hbkt
      have hcyc : ∀ n : Fin 3, su2Struct n m a3 = -su2Struct a3 m n := fun n => by
        have h1 : su2Struct n m a3 = su2Struct m a3 n :=
          su2GaugeAlgebra.cyclic n m a3
        have h2 : su2Struct m a3 n = -su2Struct a3 m n :=
          su2GaugeAlgebra.antisymm m a3 n
        linarith
      have hreal : (∑ n : Fin 3, su2Struct n m a3 * smQuatTgen n r u) +
          (∑ s : Fin 4, smQuatTgen m r s * smQuatTgen a3 s u) =
          ∑ t : Fin 4, smQuatTgen a3 r t * smQuatTgen m t u := by
        have : ∑ n : Fin 3, su2Struct n m a3 * smQuatTgen n r u =
            -(∑ n : Fin 3, su2Struct a3 m n * smQuatTgen n r u) := by
          rw [← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun n _ => by rw [hcyc n, neg_mul]
        linarith
      have hcomp : (∑ n : Fin 3, (su2Struct n m a3 : ℂ) * (smQuatTgen n r u : ℂ)) +
          (∑ s : Fin 4, (smQuatTgen m r s : ℂ) * (smQuatTgen a3 s u : ℂ)) =
          ∑ t : Fin 4, (smQuatTgen a3 r t : ℂ) * (smQuatTgen m t u : ℂ) := by
        exact_mod_cast hreal
      linear_combination (gw : ℂ) * hcomp
    rw [map_add, map_add, h1, h2, h3, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun s _ => by rw [← smul_add, ← smul_add]
  · have ha3 : a = 3 := by apply Fin.ext; omega
    subst ha3
    simp only [show ¬((3 : Fin 4).val < 3) by decide, dite_false]
    unfold ewCovPhi
    have hW0 : ∀ m : Fin 3, ewBosGaussDer 3 (X (ewWCoord j m)) = 0 := fun m => by
      rw [ewBosGaussDer_W]; exact Finset.sum_eq_zero fun n _ => by unfold ewStruct; simp
    have h1 : ewBosGaussDer 3 (X (ewKCoord j) * X (ewPhiCoord r)) =
        ∑ s : Fin 4, (-smQuatYgen r s : ℂ) • (X (ewKCoord j) * X (ewPhiCoord s)) := by
      rw [Derivation.leibniz, ewBosGaussDer_k, ewBosGaussDer_phi_u1, smul_eq_mul, smul_eq_mul,
        mul_zero, add_zero, Finset.mul_sum]
      exact Finset.sum_congr rfl fun s _ => by rw [mul_smul_comm]
    have h2 : ewBosGaussDer 3
          ((gw : ℂ) • ∑ m : Fin 3, ∑ s : Fin 4, (smQuatTgen m r s : ℂ) •
            (X (ewWCoord j m) * X (ewPhiCoord s))) =
        ∑ t : Fin 4, (-smQuatYgen r t : ℂ) •
          ((gw : ℂ) • ∑ m : Fin 3, ∑ u : Fin 4, (smQuatTgen m t u : ℂ) •
            (X (ewWCoord j m) * X (ewPhiCoord u))) := by
      simp only [Derivation.map_smul, map_sum, Derivation.leibniz, hW0, ewBosGaussDer_phi_u1,
        smul_eq_mul, mul_zero, add_zero, Finset.smul_sum, Finset.mul_sum, mul_smul_comm, smul_smul]
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Finset.sum_comm]
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => ?_
      simp_rw [← Finset.sum_smul]
      congr 1
      have hcm := congrFun (congrFun (smQuatTgen_comm_smQuatYgen m) r) u
      simp only [Matrix.mul_apply, Matrix.of_apply] at hcm
      have hR : ∑ s : Fin 4, smQuatTgen m r s * (-smQuatYgen s u) =
          ∑ t : Fin 4, (-smQuatYgen r t) * smQuatTgen m t u := by
        simp only [neg_mul, mul_neg, Finset.sum_neg_distrib]; linarith
      have hC : ∑ s : Fin 4, (smQuatTgen m r s : ℂ) * (-smQuatYgen s u : ℂ) =
          ∑ t : Fin 4, (-smQuatYgen r t : ℂ) * (smQuatTgen m t u : ℂ) := by
        exact_mod_cast hR
      simp_rw [mul_assoc]
      calc ∑ s : Fin 4, (gw : ℂ) * ((smQuatTgen m r s : ℂ) * (-smQuatYgen s u : ℂ))
          = (gw : ℂ) * ∑ s : Fin 4, (smQuatTgen m r s : ℂ) * (-smQuatYgen s u : ℂ) := by
              rw [Finset.mul_sum]
        _ = (gw : ℂ) * ∑ t : Fin 4, (-smQuatYgen r t : ℂ) * (smQuatTgen m t u : ℂ) := by rw [hC]
        _ = ∑ t : Fin 4, (-smQuatYgen r t : ℂ) * ((gw : ℂ) * (smQuatTgen m t u : ℂ)) := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun t _ => by ring
    have h3 : ewBosGaussDer 3
          ((gY : ℂ) • (X (ewBCoord j) * ∑ s : Fin 4, (-smQuatYgen r s : ℂ) • X (ewPhiCoord s))) =
        ∑ t : Fin 4, (-smQuatYgen r t : ℂ) •
          ((gY : ℂ) • (X (ewBCoord j) * ∑ s : Fin 4, (-smQuatYgen t s : ℂ) • X (ewPhiCoord s))) := by
      simp only [Derivation.map_smul, Derivation.leibniz, ewBosGaussDer_B, map_sum, ewBosGaussDer_phi_u1,
        smul_eq_mul, mul_zero, add_zero, Finset.smul_sum, Finset.mul_sum, mul_smul_comm, smul_smul]
      rw [Finset.sum_comm]
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => ?_
      simp_rw [← Finset.sum_smul]
      congr 1
      exact Finset.sum_congr rfl fun t _ => by ring
    rw [map_add, map_add, h1, h2, h3, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun s _ => by rw [← smul_add, ← smul_add]

theorem ewBosGaussDer_phiNormSq (a : Fin 4) : ewBosGaussDer a ewPhiNormSq = 0 := by
  by_cases ha : a.val < 3
  · refine der_sum_sq_eq_zero_of_cov (ewBosGaussDer a)
      (fun r s => (smQuatTgen ⟨a.val, ha⟩ r s : ℂ))
      (fun r s => by dsimp only; rw [smQuatTgen_antisymm, Complex.ofReal_neg])
      (fun r => X (ewPhiCoord r)) (fun r => ewBosGaussDer_phi_su2 a ha r)
  · have ha3 : a = 3 := by apply Fin.ext; omega
    subst ha3
    refine der_sum_sq_eq_zero_of_cov (ewBosGaussDer 3)
      (fun r s => (-smQuatYgen r s : ℂ))
      (fun r s => by dsimp only; rw [smQuatYgen_antisymm]; push_cast; ring)
      (fun r => X (ewPhiCoord r)) (fun r => ewBosGaussDer_phi_u1 r)

set_option maxHeartbeats 2000000 in
-- Reason: combining 3 kinetic + 4 potential commutators on Fin 19 EwPoly
/-- **Exact bosonic Electroweak Gauss commutation:** `[G_a^bos, H_bos] = 0` for all `a : Fin 4`
and all couplings `gw, gY, lam, v : ℝ`. -/
theorem ewBosGaussPoly_comm_ham (a : Fin 4) (gw gY lam v : ℝ) :
    ewBosGaussPoly a * ewBosHamPoly gw gY lam v = ewBosHamPoly gw gY lam v * ewBosGaussPoly a := by
  have hkinW : ewBosGaussPoly a *
      (∑ j : Fin 3, ∑ m : Fin 3, ((-Complex.I) • (pderiv (R := ℂ) (σ := Fin 19) (ewWCoord j m)).toLinearMap) *
        ((-Complex.I) • (pderiv (R := ℂ) (σ := Fin 19) (ewWCoord j m)).toLinearMap)) =
      (∑ j : Fin 3, ∑ m : Fin 3, ((-Complex.I) • (pderiv (R := ℂ) (σ := Fin 19) (ewWCoord j m)).toLinearMap) *
        ((-Complex.I) • (pderiv (R := ℂ) (σ := Fin 19) (ewWCoord j m)).toLinearMap)) * ewBosGaussPoly a := by
    let SW : Finset (Fin 19) := Finset.univ.filter fun i => 3 ≤ i.val ∧ i.val < 12
    have hsum : ∑ j : Fin 3, ∑ m : Fin 3,
          ((-Complex.I) • (pderiv (R := ℂ) (σ := Fin 19) (ewWCoord j m)).toLinearMap) *
            ((-Complex.I) • (pderiv (R := ℂ) (σ := Fin 19) (ewWCoord j m)).toLinearMap) =
        ∑ i ∈ SW, ((-Complex.I) • (pderiv (R := ℂ) (σ := Fin 19) i).toLinearMap) *
            ((-Complex.I) • (pderiv (R := ℂ) (σ := Fin 19) i).toLinearMap) := by
      rw [← Fintype.sum_prod_type']
      refine Finset.sum_bij (fun p _ => ewWCoord p.1 p.2)
        (fun p _ => by simp only [SW, Finset.mem_filter, Finset.mem_univ, true_and, ewWCoord]; omega)
        (fun p₁ _ p₂ _ h => by
          have hv := congrArg Fin.val h; unfold ewWCoord at hv; dsimp at hv
          exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))
        (fun i hi => by
          simp only [SW, Finset.mem_filter, Finset.mem_univ, true_and] at hi
          exact ⟨(⟨(i.val - 3) / 3, by omega⟩, ⟨(i.val - 3) % 3, by omega⟩), Finset.mem_univ _, by
            apply Fin.ext; unfold ewWCoord; dsimp; omega⟩)
        (fun _ _ => rfl)
    rw [hsum]
    exact mvLinDer_comm_momSq_subset (ewBosGaussMat a) (ewBosGaussMat_skew a) SW fun i hi j hj => by
      simp only [SW, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
      unfold ewBosGaussMat; rw [dif_pos hi, dif_neg hj]
  have hkinB : ewBosGaussPoly a *
      (∑ j : Fin 3, ((-Complex.I) • (pderiv (R := ℂ) (σ := Fin 19) (ewBCoord j)).toLinearMap) *
        ((-Complex.I) • (pderiv (R := ℂ) (σ := Fin 19) (ewBCoord j)).toLinearMap)) =
      (∑ j : Fin 3, ((-Complex.I) • (pderiv (R := ℂ) (σ := Fin 19) (ewBCoord j)).toLinearMap) *
        ((-Complex.I) • (pderiv (R := ℂ) (σ := Fin 19) (ewBCoord j)).toLinearMap)) *
        ewBosGaussPoly a := by
    let SB : Finset (Fin 19) := Finset.univ.filter fun i => 12 ≤ i.val ∧ i.val < 15
    have hsum : ∑ j : Fin 3,
          ((-Complex.I) • (pderiv (R := ℂ) (σ := Fin 19) (ewBCoord j)).toLinearMap) *
            ((-Complex.I) • (pderiv (R := ℂ) (σ := Fin 19) (ewBCoord j)).toLinearMap) =
        ∑ i ∈ SB, ((-Complex.I) • (pderiv (R := ℂ) (σ := Fin 19) i).toLinearMap) *
            ((-Complex.I) • (pderiv (R := ℂ) (σ := Fin 19) i).toLinearMap) := by
      refine Finset.sum_bij (fun j _ => ewBCoord j)
        (fun j _ => by simp only [SB, Finset.mem_filter, Finset.mem_univ, true_and, ewBCoord]; omega)
        (fun j₁ _ j₂ _ h => by
          have hv := congrArg Fin.val h; unfold ewBCoord at hv; dsimp at hv
          exact Fin.ext (by omega))
        (fun i hi => by
          simp only [SB, Finset.mem_filter, Finset.mem_univ, true_and] at hi
          exact ⟨⟨i.val - 12, by omega⟩, Finset.mem_univ _, by
            apply Fin.ext; unfold ewBCoord; dsimp; omega⟩)
        (fun _ _ => rfl)
    rw [hsum]
    exact mvLinDer_comm_momSq_subset (ewBosGaussMat a) (ewBosGaussMat_skew a) SB fun i hi j _ => by
      simp only [SB, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      unfold ewBosGaussMat; rw [dif_neg (by omega), dif_neg (by omega)]
  have hkinP : ewBosGaussPoly a *
      (∑ r : Fin 4, ((-Complex.I) • (pderiv (R := ℂ) (σ := Fin 19) (ewPhiCoord r)).toLinearMap) *
        ((-Complex.I) • (pderiv (R := ℂ) (σ := Fin 19) (ewPhiCoord r)).toLinearMap)) =
      (∑ r : Fin 4, ((-Complex.I) • (pderiv (R := ℂ) (σ := Fin 19) (ewPhiCoord r)).toLinearMap) *
        ((-Complex.I) • (pderiv (R := ℂ) (σ := Fin 19) (ewPhiCoord r)).toLinearMap)) *
        ewBosGaussPoly a := by
    let SP : Finset (Fin 19) := Finset.univ.filter fun i => 15 ≤ i.val ∧ i.val < 19
    have hsum : ∑ r : Fin 4,
          ((-Complex.I) • (pderiv (R := ℂ) (σ := Fin 19) (ewPhiCoord r)).toLinearMap) *
            ((-Complex.I) • (pderiv (R := ℂ) (σ := Fin 19) (ewPhiCoord r)).toLinearMap) =
        ∑ i ∈ SP, ((-Complex.I) • (pderiv (R := ℂ) (σ := Fin 19) i).toLinearMap) *
            ((-Complex.I) • (pderiv (R := ℂ) (σ := Fin 19) i).toLinearMap) := by
      refine Finset.sum_bij (fun r _ => ewPhiCoord r)
        (fun r _ => by simp only [SP, Finset.mem_filter, Finset.mem_univ, true_and, ewPhiCoord]; omega)
        (fun r₁ _ r₂ _ h => by
          have hv := congrArg Fin.val h; unfold ewPhiCoord at hv; dsimp at hv
          exact Fin.ext (by omega))
        (fun i hi => by
          simp only [SP, Finset.mem_filter, Finset.mem_univ, true_and] at hi
          exact ⟨⟨i.val - 15, by omega⟩, Finset.mem_univ _, by
            apply Fin.ext; unfold ewPhiCoord; dsimp; omega⟩)
        (fun _ _ => rfl)
    rw [hsum]
    exact mvLinDer_comm_momSq_subset (ewBosGaussMat a) (ewBosGaussMat_skew a) SP fun i hi j hj => by
      simp only [SP, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
      unfold ewBosGaussMat; rw [dif_neg (by omega), dif_pos hi, dif_neg hj]
  have hFW : ewBosGaussDer a (∑ i : Fin 3, ∑ m : Fin 3, ewWField gw i m * ewWField gw i m) = 0 := by
    rw [map_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    have hskew : ∀ r s : Fin 3, ewWStruct a s r = -ewWStruct a r s := fun r s => by
      dsimp only [ewWStruct]
      change (ewGaugeAlgebra.f ⟨s.val, by omega⟩ ⟨r.val, by omega⟩ a : ℂ) =
        -((ewGaugeAlgebra.f ⟨r.val, by omega⟩ ⟨s.val, by omega⟩ a : ℂ))
      rw [ewGaugeAlgebra.antisymm, Complex.ofReal_neg]
    have hWF : ∀ m : Fin 3,
        ewBosGaussDer a (ewWField gw i m) = ∑ n : Fin 3, ewWStruct a m n • ewWField gw i n :=
      fun m => ewBosGaussDer_WField a gw i m
    exact der_sum_sq_eq_zero_of_cov (ewBosGaussDer a) (ewWStruct a) hskew
      (fun m => ewWField gw i m) hWF
  have hBC : ∀ i : Fin 3, ewBosGaussDer a (ewBCross i) = 0 := fun i => by
    unfold ewBCross
    simp only [map_sum, Derivation.map_smul, Derivation.leibniz, ewBosGaussDer_k, ewBosGaussDer_B,
      smul_zero, add_zero, Finset.sum_const_zero]
  have hFB : ewBosGaussDer a (∑ i : Fin 3, ewBCross i * ewBCross i) = 0 := by
    rw [map_sum]
    exact Finset.sum_eq_zero fun i _ => by rw [Derivation.leibniz, hBC i, smul_zero, add_zero]
  have hDP : ewBosGaussDer a (∑ j : Fin 3, ∑ r : Fin 4, ewCovPhi gw gY j r * ewCovPhi gw gY j r) = 0 := by
    rw [map_sum]
    refine Finset.sum_eq_zero fun j _ =>
      der_sum_sq_eq_zero_of_cov (ewBosGaussDer a)
        (fun r s =>
          if ha : a.val < 3 then (smQuatTgen ⟨a.val, ha⟩ r s : ℂ) else (-smQuatYgen r s : ℂ))
        (fun r s => by
          dsimp only
          split_ifs
          · rw [smQuatTgen_antisymm, Complex.ofReal_neg]
          · rw [smQuatYgen_antisymm]; push_cast; ring)
        (fun r => ewCovPhi gw gY j r)
        (fun r => ewBosGaussDer_covPhi a gw gY j r)
  have hPot : ewBosGaussDer a
      ((ewPhiNormSq - C ((v ^ 2 : ℝ) : ℂ)) * (ewPhiNormSq - C ((v ^ 2 : ℝ) : ℂ))) = 0 := by
    have hd0 : ewBosGaussDer a (ewPhiNormSq - C ((v ^ 2 : ℝ) : ℂ)) = 0 := by
      rw [map_sub, ewBosGaussDer_phiNormSq, ← MvPolynomial.algebraMap_eq, Derivation.map_algebraMap, sub_zero]
    rw [Derivation.leibniz, hd0]; simp
  have hFW' : ewBosGaussPoly a *
      mulOp (∑ i : Fin 3, ∑ m : Fin 3, ewWField gw i m * ewWField gw i m) =
      mulOp (∑ i : Fin 3, ∑ m : Fin 3, ewWField gw i m * ewWField gw i m) *
        ewBosGaussPoly a := by
    simpa [ewBosGaussPoly] using
      mvDer_comm_mulOp_eq_zero (ewBosGaussDer a)
        (∑ i : Fin 3, ∑ m : Fin 3, ewWField gw i m * ewWField gw i m) hFW
  have hFB' : ewBosGaussPoly a * mulOp (∑ i : Fin 3, ewBCross i * ewBCross i) =
      mulOp (∑ i : Fin 3, ewBCross i * ewBCross i) * ewBosGaussPoly a := by
    simpa [ewBosGaussPoly] using
      mvDer_comm_mulOp_eq_zero (ewBosGaussDer a)
        (∑ i : Fin 3, ewBCross i * ewBCross i) hFB
  have hDP' : ewBosGaussPoly a *
      mulOp (∑ j : Fin 3, ∑ r : Fin 4, ewCovPhi gw gY j r * ewCovPhi gw gY j r) =
      mulOp (∑ j : Fin 3, ∑ r : Fin 4, ewCovPhi gw gY j r * ewCovPhi gw gY j r) *
        ewBosGaussPoly a := by
    simpa [ewBosGaussPoly] using
      mvDer_comm_mulOp_eq_zero (ewBosGaussDer a)
        (∑ j : Fin 3, ∑ r : Fin 4, ewCovPhi gw gY j r * ewCovPhi gw gY j r) hDP
  have hPot' : ewBosGaussPoly a *
      mulOp ((ewPhiNormSq - C ((v ^ 2 : ℝ) : ℂ)) *
        (ewPhiNormSq - C ((v ^ 2 : ℝ) : ℂ))) =
      mulOp ((ewPhiNormSq - C ((v ^ 2 : ℝ) : ℂ)) *
        (ewPhiNormSq - C ((v ^ 2 : ℝ) : ℂ))) * ewBosGaussPoly a := by
    simpa [ewBosGaussPoly] using
      mvDer_comm_mulOp_eq_zero (ewBosGaussDer a)
        ((ewPhiNormSq - C ((v ^ 2 : ℝ) : ℂ)) *
          (ewPhiNormSq - C ((v ^ 2 : ℝ) : ℂ))) hPot
  unfold ewBosHamPoly
  have hkin : ewBosGaussPoly a *
      ((∑ j : Fin 3, ∑ m : Fin 3, ((-Complex.I) • (pderiv (R := ℂ) (σ := Fin 19) (ewWCoord j m)).toLinearMap) *
          ((-Complex.I) • (pderiv (R := ℂ) (σ := Fin 19) (ewWCoord j m)).toLinearMap)) +
       (∑ j : Fin 3, ((-Complex.I) • (pderiv (R := ℂ) (σ := Fin 19) (ewBCoord j)).toLinearMap) *
          ((-Complex.I) • (pderiv (R := ℂ) (σ := Fin 19) (ewBCoord j)).toLinearMap)) +
       (∑ r : Fin 4, ((-Complex.I) • (pderiv (R := ℂ) (σ := Fin 19) (ewPhiCoord r)).toLinearMap) *
          ((-Complex.I) • (pderiv (R := ℂ) (σ := Fin 19) (ewPhiCoord r)).toLinearMap))) =
      ((∑ j : Fin 3, ∑ m : Fin 3, ((-Complex.I) • (pderiv (R := ℂ) (σ := Fin 19) (ewWCoord j m)).toLinearMap) *
          ((-Complex.I) • (pderiv (R := ℂ) (σ := Fin 19) (ewWCoord j m)).toLinearMap)) +
       (∑ j : Fin 3, ((-Complex.I) • (pderiv (R := ℂ) (σ := Fin 19) (ewBCoord j)).toLinearMap) *
          ((-Complex.I) • (pderiv (R := ℂ) (σ := Fin 19) (ewBCoord j)).toLinearMap)) +
       (∑ r : Fin 4, ((-Complex.I) • (pderiv (R := ℂ) (σ := Fin 19) (ewPhiCoord r)).toLinearMap) *
          ((-Complex.I) • (pderiv (R := ℂ) (σ := Fin 19) (ewPhiCoord r)).toLinearMap))) *
      ewBosGaussPoly a := by
    rw [mul_add, mul_add, add_mul, add_mul, hkinW, hkinB, hkinP]
  rw [mul_add, mul_add, mul_add, mul_add, add_mul, add_mul, add_mul, add_mul]
  rw [mul_smul_comm, mul_smul_comm, mul_smul_comm, mul_smul_comm, mul_smul_comm,
      smul_mul_assoc, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc]
  rw [hkin, hFW', hFB', hDP', hPot']

/-! ## Part 4 — 1-generation chiral leptons on `FermiFock 8` -/

/-- Equivalence `Fin 8 ≃ Fin 2 × Fin 4` (2 Weyl spin × 4 lepton species: `ν_L, e_L, ν_R, e_R`). -/
def ewLepIdx : Fin 8 ≃ Fin 2 × Fin 4 := (@finProdFinEquiv 2 4).symm

/-- Kronecker product `S ⊗ F` on `Fin 8`. -/
def ewLepKron (S : Matrix (Fin 2) (Fin 2) ℂ) (F : Matrix (Fin 4) (Fin 4) ℂ) :
    Matrix (Fin 8) (Fin 8) ℂ :=
  fun r c => S (ewLepIdx r).1 (ewLepIdx c).1 * F (ewLepIdx r).2 (ewLepIdx c).2

theorem ewLepKron_mul (S₁ S₂ : Matrix (Fin 2) (Fin 2) ℂ) (F₁ F₂ : Matrix (Fin 4) (Fin 4) ℂ) :
    ewLepKron S₁ F₁ * ewLepKron S₂ F₂ = ewLepKron (S₁ * S₂) (F₁ * F₂) := by
  ext r c
  simp only [Matrix.mul_apply, ewLepKron]
  calc ∑ k : Fin 8,
        S₁ (ewLepIdx r).1 (ewLepIdx k).1 * F₁ (ewLepIdx r).2 (ewLepIdx k).2 *
          (S₂ (ewLepIdx k).1 (ewLepIdx c).1 * F₂ (ewLepIdx k).2 (ewLepIdx c).2)
      = ∑ p : Fin 2 × Fin 4,
          (S₁ (ewLepIdx r).1 p.1 * S₂ p.1 (ewLepIdx c).1) *
            (F₁ (ewLepIdx r).2 p.2 * F₂ p.2 (ewLepIdx c).2) :=
          Fintype.sum_equiv ewLepIdx _ _ fun k => by ring
    _ = ∑ s : Fin 2, ∑ t : Fin 4,
          (S₁ (ewLepIdx r).1 s * S₂ s (ewLepIdx c).1) *
            (F₁ (ewLepIdx r).2 t * F₂ t (ewLepIdx c).2) := Fintype.sum_prod_type _
    _ = (∑ s : Fin 2, S₁ (ewLepIdx r).1 s * S₂ s (ewLepIdx c).1) *
          (∑ t : Fin 4, F₁ (ewLepIdx r).2 t * F₂ t (ewLepIdx c).2) := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun s _ => (Finset.mul_sum _ _ _).symm

theorem ewLepKron_smul_right (c : ℂ) (S : Matrix (Fin 2) (Fin 2) ℂ) (F : Matrix (Fin 4) (Fin 4) ℂ) :
    ewLepKron S (c • F) = c • ewLepKron S F := by
  ext r t; simp [ewLepKron, smul_eq_mul]; ring

theorem ewLepKron_sub_right (S : Matrix (Fin 2) (Fin 2) ℂ) (F₁ F₂ : Matrix (Fin 4) (Fin 4) ℂ) :
    ewLepKron S (F₁ - F₂) = ewLepKron S F₁ - ewLepKron S F₂ := by
  ext r t; simp [ewLepKron, mul_sub]

theorem ewLepKron_sum_right {ι : Type*} (s : Finset ι) (S : Matrix (Fin 2) (Fin 2) ℂ)
    (F : ι → Matrix (Fin 4) (Fin 4) ℂ) :
    ewLepKron S (∑ i ∈ s, F i) = ∑ i ∈ s, ewLepKron S (F i) := by
  ext r t; simp [ewLepKron, Matrix.sum_apply, Finset.mul_sum]

/-- Block-diagonal `4 × 4` matrix `diag(A, B)` from two `2 × 2` blocks (reused in Stage 3). -/
def blockDiag2 (A B : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  fun i j =>
    if hi : i.val < 2 then
      if hj : j.val < 2 then A ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0
    else
      if hj : 2 ≤ j.val then B ⟨i.val - 2, by omega⟩ ⟨j.val - 2, by omega⟩ else 0

/-- Block-off-diagonal `4 × 4` matrix `[[0, X], [Y, 0]]` from two `2 × 2` blocks. -/
def blockOff2 (X Y : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  fun i j =>
    if hi : i.val < 2 then
      if hj : 2 ≤ j.val then X ⟨i.val, hi⟩ ⟨j.val - 2, by omega⟩ else 0
    else
      if hj : j.val < 2 then Y ⟨i.val - 2, by omega⟩ ⟨j.val, hj⟩ else 0

theorem blockDiag2_mul_blockDiag2 (A₁ B₁ A₂ B₂ : Matrix (Fin 2) (Fin 2) ℂ) :
    blockDiag2 A₁ B₁ * blockDiag2 A₂ B₂ = blockDiag2 (A₁ * A₂) (B₁ * B₂) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [blockDiag2, Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_two]

theorem blockDiag2_mul_blockOff2 (A B X Y : Matrix (Fin 2) (Fin 2) ℂ) :
    blockDiag2 A B * blockOff2 X Y = blockOff2 (A * X) (B * Y) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [blockDiag2, blockOff2, Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_two]

theorem blockOff2_mul_blockDiag2 (X Y A B : Matrix (Fin 2) (Fin 2) ℂ) :
    blockOff2 X Y * blockDiag2 A B = blockOff2 (X * B) (Y * A) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [blockDiag2, blockOff2, Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_two]

theorem blockDiag2_sub (A₁ B₁ A₂ B₂ : Matrix (Fin 2) (Fin 2) ℂ) :
    blockDiag2 A₁ B₁ - blockDiag2 A₂ B₂ = blockDiag2 (A₁ - A₂) (B₁ - B₂) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [blockDiag2]

theorem blockOff2_sub (X₁ Y₁ X₂ Y₂ : Matrix (Fin 2) (Fin 2) ℂ) :
    blockOff2 X₁ Y₁ - blockOff2 X₂ Y₂ = blockOff2 (X₁ - X₂) (Y₁ - Y₂) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [blockOff2]

theorem blockDiag2_smul (c : ℂ) (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    c • blockDiag2 A B = blockDiag2 (c • A) (c • B) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [blockDiag2]

theorem blockOff2_smul (c : ℂ) (X Y : Matrix (Fin 2) (Fin 2) ℂ) :
    c • blockOff2 X Y = blockOff2 (c • X) (c • Y) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [blockOff2]

theorem blockDiag2_sum {ι : Type*} (s : Finset ι)
    (A B : ι → Matrix (Fin 2) (Fin 2) ℂ) :
    ∑ i ∈ s, blockDiag2 (A i) (B i) = blockDiag2 (∑ i ∈ s, A i) (∑ i ∈ s, B i) := by
  ext r c; fin_cases r <;> fin_cases c <;> simp [blockDiag2, Matrix.sum_apply]

theorem blockOff2_sum {ι : Type*} (s : Finset ι)
    (X Y : ι → Matrix (Fin 2) (Fin 2) ℂ) :
    ∑ i ∈ s, blockOff2 (X i) (Y i) = blockOff2 (∑ i ∈ s, X i) (∑ i ∈ s, Y i) := by
  ext r c; fin_cases r <;> fin_cases c <;> simp [blockOff2, Matrix.sum_apply]

/-- **Reusable Hermitian `SU(2)_L × U(1)_Y` Yukawa matrix** on 4 species `(U_L, D_L, U_R, D_R)`
with top-right `L×R` block `smQuatHiggsGen r * diag(yU, yD)` and bottom-left `R×L` block its
conjugate transpose. Works identically for leptons `(yν, ye)` and quarks `(yu, yd)`. -/
def ewDoubletYukawaSpec (yU yD : ℝ) (r : Fin 4) : Matrix (Fin 4) (Fin 4) ℂ :=
  let B : Matrix (Fin 2) (Fin 2) ℂ :=
    smQuatHiggsGen r * (Matrix.of ![![(yU : ℂ), 0], ![0, (yD : ℂ)]])
  blockOff2 B Bᴴ

/-- Generic `4 × 4` species generator with `SU(2)_L` on `L` and hypercharges `(yL, yL, yU, yD)`. -/
def ewDoubletSpecGen (yL yU yD : ℝ) (a : Fin 4) : Matrix (Fin 4) (Fin 4) ℂ :=
  if ha : a.val < 3 then
    blockDiag2 (su2gen ⟨a.val, ha⟩) 0
  else
    blockDiag2 (Matrix.of ![![(yL : ℂ), 0], ![0, (yL : ℂ)]])
      (Matrix.of ![![(yU : ℂ), 0], ![0, (yD : ℂ)]])

theorem ewDoubletSpecGen_closes (yL yU yD : ℝ) (a b : Fin 4) :
    ewDoubletSpecGen yL yU yD a * ewDoubletSpecGen yL yU yD b -
      ewDoubletSpecGen yL yU yD b * ewDoubletSpecGen yL yU yD a =
      Complex.I • ∑ c : Fin 4, (ewGaugeAlgebra.f a b c : ℂ) • ewDoubletSpecGen yL yU yD c := by
  by_cases ha : a.val < 3 <;> by_cases hb : b.val < 3
  · simp only [ewDoubletSpecGen, ha, hb, dite_true, blockDiag2_mul_blockDiag2,
      blockDiag2_sub, mul_zero, sub_zero]
    rw [su2gen_closes ⟨a.val, ha⟩ ⟨b.val, hb⟩]
    rw [Fin.sum_univ_four]
    have hf3 : ewGaugeAlgebra.f a b 3 = 0 := by change ewStruct a b 3 = 0; unfold ewStruct; simp
    simp only [hf3, Complex.ofReal_zero, zero_smul, add_zero]
    have hsub : ∀ d : Fin 3, ewGaugeAlgebra.f a b ⟨d.val, by omega⟩ =
        su2Struct ⟨a.val, ha⟩ ⟨b.val, hb⟩ d := fun d => by
      change ewStruct a b ⟨d.val, by omega⟩ = _; unfold ewStruct; simp [ha, hb, d.isLt]
    have hsum : ∑ d : Fin 3, (su2Struct ⟨a.val, ha⟩ ⟨b.val, hb⟩ d : ℂ) •
        blockDiag2 (su2gen d) 0 =
        blockDiag2 (∑ d : Fin 3, (su2Struct ⟨a.val, ha⟩ ⟨b.val, hb⟩ d : ℂ) • su2gen d) 0 := by
      simp_rw [blockDiag2_smul, smul_zero, blockDiag2_sum, Finset.sum_const_zero]
    rw [show (0 : Matrix (Fin 2) (Fin 2) ℂ) = Complex.I • (0 : Matrix (Fin 2) (Fin 2) ℂ) from
          (smul_zero Complex.I).symm,
        ← blockDiag2_smul, ← hsum, Fin.sum_univ_three]
    simp only [ewDoubletSpecGen, show (0 : Fin 4).val < 3 by decide,
      show (1 : Fin 4).val < 3 by decide, show (2 : Fin 4).val < 3 by decide, dite_true]
    rw [show ewGaugeAlgebra.f a b 0 = su2Struct ⟨a.val, ha⟩ ⟨b.val, hb⟩ 0 from hsub 0,
        show ewGaugeAlgebra.f a b 1 = su2Struct ⟨a.val, ha⟩ ⟨b.val, hb⟩ 1 from hsub 1,
        show ewGaugeAlgebra.f a b 2 = su2Struct ⟨a.val, ha⟩ ⟨b.val, hb⟩ 2 from hsub 2]
    simp only [smul_zero]
    congr 1
  · have hb3 : b = 3 := by apply Fin.ext; omega
    subst hb3
    have hf0 : ∀ c : Fin 4, ewGaugeAlgebra.f a 3 c = 0 := fun c => by
      change ewStruct a 3 c = 0; unfold ewStruct; simp
    simp only [hf0, Complex.ofReal_zero, zero_smul, Finset.sum_const_zero, smul_zero,
      ewDoubletSpecGen, ha, show ¬((3 : Fin 4).val < 3) by decide, dite_true, dite_false,
      blockDiag2_mul_blockDiag2, blockDiag2_sub, zero_mul, mul_zero, sub_self]
    have hc : su2gen ⟨a.val, ha⟩ * Matrix.of ![![(yL : ℂ), 0], ![0, (yL : ℂ)]] =
        Matrix.of ![![(yL : ℂ), 0], ![0, (yL : ℂ)]] * su2gen ⟨a.val, ha⟩ := by
      ext p q; fin_cases p <;> fin_cases q <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring
    rw [hc, sub_self]
    ext r c; fin_cases r <;> fin_cases c <;> simp [blockDiag2]
  · have ha3 : a = 3 := by apply Fin.ext; omega
    subst ha3
    have hf0 : ∀ c : Fin 4, ewGaugeAlgebra.f 3 b c = 0 := fun c => by
      change ewStruct 3 b c = 0; unfold ewStruct; simp
    simp only [hf0, Complex.ofReal_zero, zero_smul, Finset.sum_const_zero, smul_zero,
      ewDoubletSpecGen, hb, show ¬((3 : Fin 4).val < 3) by decide, dite_true, dite_false,
      blockDiag2_mul_blockDiag2, blockDiag2_sub, zero_mul, mul_zero, sub_self]
    have hc : Matrix.of ![![(yL : ℂ), 0], ![0, (yL : ℂ)]] * su2gen ⟨b.val, hb⟩ =
        su2gen ⟨b.val, hb⟩ * Matrix.of ![![(yL : ℂ), 0], ![0, (yL : ℂ)]] := by
      ext p q; fin_cases p <;> fin_cases q <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring
    rw [hc, sub_self]
    ext r c; fin_cases r <;> fin_cases c <;> simp [blockDiag2]
  · have ha3 : a = 3 := by apply Fin.ext; omega
    have hb3 : b = 3 := by apply Fin.ext; omega
    subst ha3; subst hb3
    have hf0 : ∀ c : Fin 4, ewGaugeAlgebra.f 3 3 c = 0 := fun c => by
      change ewStruct 3 3 c = 0; unfold ewStruct; simp
    simp [hf0]

/-- **Universal Hermitian `SU(2)_L × U(1)_Y` Yukawa covariance** for any doublet/singlet charges
`(yL, yU, yD)` satisfying `yL - yU = -1/2` and `yL - yD = 1/2` (covers both leptons
`(-1/2, 0, -1)` and quarks `(1/6, 2/3, -1/3)`!). -/
theorem ewDoubletSpecGen_comm_yukawa (yL yU yD y1 y2 : ℝ)
    (hU : yL - yU = -1 / 2) (hD : yL - yD = 1 / 2) (a s : Fin 4) :
    (-Complex.I) • (ewDoubletSpecGen yL yU yD a * ewDoubletYukawaSpec y1 y2 s -
        ewDoubletYukawaSpec y1 y2 s * ewDoubletSpecGen yL yU yD a) =
      ∑ r : Fin 4,
        (if ha : a.val < 3 then (smQuatTgen ⟨a.val, ha⟩ s r : ℂ) else (-smQuatYgen s r : ℂ)) •
          ewDoubletYukawaSpec y1 y2 r := by
  let D : Matrix (Fin 2) (Fin 2) ℂ := ![![(y1 : ℂ), 0], ![0, (y2 : ℂ)]]
  by_cases ha : a.val < 3
  · let a3 : Fin 3 := ⟨a.val, ha⟩
    have hL : (Complex.I • su2gen a3) * smQuatHiggsGen s =
        ∑ r : Fin 4, ((smQuatTgen a3 r s : ℝ) : ℂ) • smQuatHiggsGen r :=
      smQuatHiggsGen_mul_left a3 s
    have hneg : ∀ r : Fin 4, smQuatTgen a3 r s = -smQuatTgen a3 s r :=
      fun r => smQuatTgen_antisymm a3 s r
    have htop : (-Complex.I) • (su2gen a3 * (smQuatHiggsGen s * D)) =
        ∑ r : Fin 4, (smQuatTgen a3 s r : ℂ) • (smQuatHiggsGen r * D) := by
      have h1 : (-Complex.I) • (su2gen a3 * smQuatHiggsGen s) =
          ∑ r : Fin 4, (smQuatTgen a3 s r : ℂ) • smQuatHiggsGen r := by
        have hI : (-Complex.I) • (su2gen a3 * smQuatHiggsGen s) =
            -((Complex.I • su2gen a3) * smQuatHiggsGen s) := by
          rw [Matrix.smul_mul, neg_smul]
        rw [hI, hL, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun r _ => by rw [hneg r, Complex.ofReal_neg, neg_smul, neg_neg]
      rw [← Matrix.mul_assoc, ← Matrix.smul_mul, h1, Finset.sum_mul]
      exact Finset.sum_congr rfl fun r _ => Matrix.smul_mul _ _ _
    have hsu2H : ∀ x : Fin 3, (su2gen x)ᴴ = su2gen x := fun x => by
      ext p q; fin_cases x <;> fin_cases p <;> fin_cases q <;> simp [su2gen, pauli]
    have hbot : (-Complex.I) • (-(smQuatHiggsGen s * D)ᴴ * su2gen a3) =
        ∑ r : Fin 4, (smQuatTgen a3 s r : ℂ) • (smQuatHiggsGen r * D)ᴴ := by
      have hct := congrArg Matrix.conjTranspose htop
      rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, hsu2H a3,
        Matrix.conjTranspose_sum] at hct
      have hsc : star (-Complex.I) = Complex.I := by simp
      rw [hsc] at hct
      have hlhs : (-Complex.I) • (-(smQuatHiggsGen s * D)ᴴ * su2gen a3) =
          Complex.I • ((smQuatHiggsGen s * D)ᴴ * su2gen a3) := by
        rw [Matrix.neg_mul, smul_neg, neg_smul, neg_neg]
      rw [hlhs, hct]
      exact Finset.sum_congr rfl fun r _ => by simp [Matrix.conjTranspose_smul]
    simp only [ewDoubletSpecGen, ewDoubletYukawaSpec, ha, dite_true,
      blockDiag2_mul_blockOff2, blockOff2_mul_blockDiag2, blockOff2_sub, blockOff2_smul,
      blockOff2_sum, zero_mul, mul_zero, sub_zero, zero_sub]
    have hneg_bot : (-Complex.I) • -((smQuatHiggsGen s * D)ᴴ * su2gen a3) =
        (-Complex.I) • (-(smQuatHiggsGen s * D)ᴴ * su2gen a3) := by rw [Matrix.neg_mul]
    rw [show ((-Complex.I) • (su2gen ⟨a.val, ha⟩ * (smQuatHiggsGen s *
          Matrix.of ![![(y1 : ℂ), 0], ![0, (y2 : ℂ)]]))) =
        (-Complex.I) • (su2gen a3 * (smQuatHiggsGen s * D)) from rfl,
      show ((-Complex.I) • -((smQuatHiggsGen s *
          Matrix.of ![![(y1 : ℂ), 0], ![0, (y2 : ℂ)]])ᴴ * su2gen ⟨a.val, ha⟩)) =
        (-Complex.I) • (-(smQuatHiggsGen s * D)ᴴ * su2gen a3) from hneg_bot,
      htop, hbot]
    rfl
  · have ha3 : a = 3 := by apply Fin.ext; omega
    subst ha3
    let YL : Matrix (Fin 2) (Fin 2) ℂ := ![![(yL : ℂ), 0], ![0, (yL : ℂ)]]
    let YR : Matrix (Fin 2) (Fin 2) ℂ := ![![(yU : ℂ), 0], ![0, (yD : ℂ)]]
    have hR : smQuatHiggsGen s * (Complex.I • su2gen 2) =
        ∑ r : Fin 4, ((smQuatYgen r s : ℝ) : ℂ) • smQuatHiggsGen r :=
      smQuatHiggsGen_mul_right s
    have hneg : ∀ r : Fin 4, smQuatYgen r s = -smQuatYgen s r :=
      fun r => smQuatYgen_antisymm s r
    have hdiff : YL * (smQuatHiggsGen s * D) - (smQuatHiggsGen s * D) * YR =
        -(smQuatHiggsGen s * su2gen 2) * D := by
      have hDY : D * YR = YR * D := by
        ext p q; fin_cases p <;> fin_cases q <;> simp [D, YR, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
      have hLY : YL * smQuatHiggsGen s = smQuatHiggsGen s * YL := by
        ext p q; fin_cases p <;> fin_cases q <;> simp [YL, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
      have hsub : YL - YR = -su2gen 2 := by
        ext p q; fin_cases p <;> fin_cases q <;> simp [YL, YR, su2gen, pauli]
        · have : ((yL - yU : ℝ) : ℂ) = ((-1 / 2 : ℝ) : ℂ) := by exact_mod_cast hU
          push_cast at this; norm_num at this ⊢; exact this
        · have : ((yL - yD : ℝ) : ℂ) = ((1 / 2 : ℝ) : ℂ) := by exact_mod_cast hD
          push_cast at this; norm_num at this ⊢; exact this
      calc YL * (smQuatHiggsGen s * D) - (smQuatHiggsGen s * D) * YR
          = (YL * smQuatHiggsGen s) * D - smQuatHiggsGen s * (D * YR) := by
              simp only [Matrix.mul_assoc]
        _ = (smQuatHiggsGen s * YL) * D - smQuatHiggsGen s * (YR * D) := by rw [hLY, hDY]
        _ = (smQuatHiggsGen s * (YL - YR)) * D := by
              rw [← Matrix.mul_assoc (smQuatHiggsGen s) YR D, ← Matrix.sub_mul, ← Matrix.mul_sub]
        _ = -(smQuatHiggsGen s * su2gen 2) * D := by rw [hsub, Matrix.mul_neg]
    have htop : (-Complex.I) • (YL * (smQuatHiggsGen s * D) - (smQuatHiggsGen s * D) * YR) =
        ∑ r : Fin 4, (-smQuatYgen s r : ℂ) • (smQuatHiggsGen r * D) := by
      rw [hdiff, Matrix.neg_mul, smul_neg, neg_smul, neg_neg, ← Matrix.smul_mul,
        ← Matrix.mul_smul, hR, Finset.sum_mul]
      exact Finset.sum_congr rfl fun r _ => by rw [hneg r, Complex.ofReal_neg, Matrix.smul_mul]
    have hbot : (-Complex.I) • (YR * (smQuatHiggsGen s * D)ᴴ - (smQuatHiggsGen s * D)ᴴ * YL) =
        ∑ r : Fin 4, (-smQuatYgen s r : ℂ) • (smQuatHiggsGen r * D)ᴴ := by
      have hYLH : YLᴴ = YL := by ext p q; fin_cases p <;> fin_cases q <;> simp [YL]
      have hYRH : YRᴴ = YR := by ext p q; fin_cases p <;> fin_cases q <;> simp [YR]
      have hct := congrArg Matrix.conjTranspose htop
      rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sub,
        Matrix.conjTranspose_mul YL (smQuatHiggsGen s * D),
        Matrix.conjTranspose_mul (smQuatHiggsGen s * D) YR,
        hYLH, hYRH, Matrix.conjTranspose_sum] at hct
      have hsc : star (-Complex.I) = Complex.I := by simp
      rw [hsc] at hct
      have hlhs : (-Complex.I) • (YR * (smQuatHiggsGen s * D)ᴴ - (smQuatHiggsGen s * D)ᴴ * YL) =
          Complex.I • ((smQuatHiggsGen s * D)ᴴ * YL - YR * (smQuatHiggsGen s * D)ᴴ) := by
        rw [← neg_sub ((smQuatHiggsGen s * D)ᴴ * YL) (YR * (smQuatHiggsGen s * D)ᴴ),
          smul_neg, neg_smul, neg_neg]
      rw [hlhs, hct]
      exact Finset.sum_congr rfl fun r _ => by simp [Matrix.conjTranspose_smul]
    simp only [ewDoubletSpecGen, ewDoubletYukawaSpec,
      show ¬((3 : Fin 4).val < 3) by decide, dite_false,
      blockDiag2_mul_blockOff2, blockOff2_mul_blockDiag2, blockOff2_sub, blockOff2_smul,
      blockOff2_sum]
    change blockOff2 ((-Complex.I) • (YL * (smQuatHiggsGen s * D) - (smQuatHiggsGen s * D) * YR))
        ((-Complex.I) • (YR * (smQuatHiggsGen s * D)ᴴ - (smQuatHiggsGen s * D)ᴴ * YL)) =
      blockOff2 (∑ r : Fin 4, (-smQuatYgen s r : ℂ) • (smQuatHiggsGen r * D))
        (∑ r : Fin 4, (-smQuatYgen s r : ℂ) • (smQuatHiggsGen r * D)ᴴ)
    rw [htop, hbot]

/-- Species-space `SU(2)_L × U(1)_Y` generator `4 × 4` matrix on `(ν_L, e_L, ν_R, e_R)`. -/
def ewLepSpecGen (a : Fin 4) : Matrix (Fin 4) (Fin 4) ℂ :=
  ewDoubletSpecGen (-1 / 2) 0 (-1) a

/-- Species-space chirality matrix `diag(+1, +1, -1, -1)` (left-handed `+1`, right-handed `-1`). -/
def ewLepChiralSpec : Matrix (Fin 4) (Fin 4) ℂ :=
  blockDiag2 1 (-1)

/-- Species-space Hermitian Yukawa matrix `Y_r(yν, ye)` on `(ν_L, e_L, ν_R, e_R)`. -/
def ewLepYukawaSpec (yν ye : ℝ) (r : Fin 4) : Matrix (Fin 4) (Fin 4) ℂ :=
  ewDoubletYukawaSpec yν ye r

theorem ewLepSpecGen_closes (a b : Fin 4) :
    ewLepSpecGen a * ewLepSpecGen b - ewLepSpecGen b * ewLepSpecGen a =
      Complex.I • ∑ c : Fin 4, (ewGaugeAlgebra.f a b c : ℂ) • ewLepSpecGen c :=
  ewDoubletSpecGen_closes (-1 / 2) 0 (-1) a b

theorem ewLepSpecGen_comm_chiral (a : Fin 4) :
    ewLepSpecGen a * ewLepChiralSpec = ewLepChiralSpec * ewLepSpecGen a := by
  by_cases ha : a.val < 3 <;>
    simp [ewLepSpecGen, ewDoubletSpecGen, ewLepChiralSpec, ha, blockDiag2_mul_blockDiag2]

/-- **Exact Hermitian `SU(2)_L × U(1)_Y` covariance of all 4 lepton Yukawa matrices.** -/
theorem ewLepSpecGen_comm_yukawa (yν ye : ℝ) (a : Fin 4) (s : Fin 4) :
    (-Complex.I) • (ewLepSpecGen a * ewLepYukawaSpec yν ye s -
        ewLepYukawaSpec yν ye s * ewLepSpecGen a) =
      ∑ r : Fin 4,
        (if ha : a.val < 3 then (smQuatTgen ⟨a.val, ha⟩ s r : ℂ) else (-smQuatYgen s r : ℂ)) •
          ewLepYukawaSpec yν ye r :=
  ewDoubletSpecGen_comm_yukawa (-1 / 2) 0 (-1) yν ye (by norm_num) (by norm_num) a s

/-- 1-particle lepton gauge generator `I₂ ⊗ ewLepSpecGen a` on `Fin 8`. -/
def ewLepGen1P (a : Fin 4) : Matrix (Fin 8) (Fin 8) ℂ := ewLepKron 1 (ewLepSpecGen a)

/-- 1-particle chiral Weyl kinetic matrix `σ_j ⊗ diag(+1,+1,-1,-1)` on `Fin 8`. -/
def ewLepDirac1P (j : Fin 3) : Matrix (Fin 8) (Fin 8) ℂ := ewLepKron (pauli j) ewLepChiralSpec

/-- 1-particle lepton gauge-current coupling `σ_j ⊗ (diag(+1,+1,-1,-1) * ewLepSpecGen a)`. -/
def ewLepGaugeCurr1P (j : Fin 3) (a : Fin 4) : Matrix (Fin 8) (Fin 8) ℂ :=
  ewLepKron (pauli j) (ewLepChiralSpec * ewLepSpecGen a)

/-- 1-particle lepton Yukawa matrix `I₂ ⊗ ewLepYukawaSpec yν ye r` on `Fin 8`. -/
def ewLepYukawa1P (yν ye : ℝ) (r : Fin 4) : Matrix (Fin 8) (Fin 8) ℂ :=
  ewLepKron 1 (ewLepYukawaSpec yν ye r)

theorem ewLepGen1P_closes (a b : Fin 4) :
    ewLepGen1P a * ewLepGen1P b - ewLepGen1P b * ewLepGen1P a =
      Complex.I • ∑ c : Fin 4, (ewGaugeAlgebra.f a b c : ℂ) • ewLepGen1P c := by
  unfold ewLepGen1P
  rw [ewLepKron_mul, ewLepKron_mul, one_mul, ← ewLepKron_sub_right, ewLepSpecGen_closes,
    ewLepKron_smul_right, ewLepKron_sum_right]
  congr 1; exact Finset.sum_congr rfl fun c _ => ewLepKron_smul_right _ _ _

theorem ewLepGen1P_comm_dirac (a : Fin 4) (j : Fin 3) :
    ewLepGen1P a * ewLepDirac1P j = ewLepDirac1P j * ewLepGen1P a := by
  unfold ewLepGen1P ewLepDirac1P
  rw [ewLepKron_mul, ewLepKron_mul, one_mul, mul_one, ewLepSpecGen_comm_chiral]

theorem ewLepGen1P_comm_curr (a b : Fin 4) (j : Fin 3) :
    (-Complex.I) • (ewLepGen1P a * ewLepGaugeCurr1P j b - ewLepGaugeCurr1P j b * ewLepGen1P a) =
      ∑ c : Fin 4, (ewGaugeAlgebra.f a b c : ℂ) • ewLepGaugeCurr1P j c := by
  unfold ewLepGen1P ewLepGaugeCurr1P
  rw [ewLepKron_mul, ewLepKron_mul, one_mul, mul_one, ← ewLepKron_sub_right]
  have hspec : ewLepSpecGen a * (ewLepChiralSpec * ewLepSpecGen b) -
      (ewLepChiralSpec * ewLepSpecGen b) * ewLepSpecGen a =
      ewLepChiralSpec * (ewLepSpecGen a * ewLepSpecGen b - ewLepSpecGen b * ewLepSpecGen a) := by
    rw [← Matrix.mul_assoc, ewLepSpecGen_comm_chiral, Matrix.mul_assoc, Matrix.mul_assoc, mul_sub]
  rw [hspec, ewLepSpecGen_closes, Matrix.mul_smul, ewLepKron_smul_right, smul_smul,
    show (-Complex.I) * Complex.I = 1 by rw [neg_mul, Complex.I_mul_I, neg_neg],
    one_smul, Finset.mul_sum, ewLepKron_sum_right]
  exact Finset.sum_congr rfl fun c _ => by rw [Matrix.mul_smul, ewLepKron_smul_right]

theorem ewLepGen1P_comm_yukawa (yν ye : ℝ) (a s : Fin 4) :
    (-Complex.I) • (ewLepGen1P a * ewLepYukawa1P yν ye s - ewLepYukawa1P yν ye s * ewLepGen1P a) =
      ∑ r : Fin 4,
        (if ha : a.val < 3 then (smQuatTgen ⟨a.val, ha⟩ s r : ℂ) else (-smQuatYgen s r : ℂ)) •
          ewLepYukawa1P yν ye r := by
  unfold ewLepGen1P ewLepYukawa1P
  rw [ewLepKron_mul, ewLepKron_mul, one_mul, ← ewLepKron_sub_right, ← ewLepKron_smul_right,
    ewLepSpecGen_comm_yukawa, ewLepKron_sum_right]
  exact Finset.sum_congr rfl fun r _ => ewLepKron_smul_right _ _ _

/-! ## Part 5 — Coupled Electroweak Hamiltonian, CAR-ghost BRST & longitudinal gauge fixing -/

/-- Raw Electroweak inner state `EwPoly ⊗ F_CAR(8)` (zero `L2d`). -/
abbrev EwInnerRaw : Type := TensorProduct ℂ EwPoly (FermiFock 8)

/-- Opaque wrapper keeping `EwBrstState` 1-level deep (prevents nested `TensorProduct` blowups). -/
def EwInnerState : Type := EwInnerRaw

instance : AddCommGroup EwInnerState := inferInstanceAs (AddCommGroup EwInnerRaw)
instance : Module ℂ EwInnerState := inferInstanceAs (Module ℂ EwInnerRaw)

/-- Raw Electroweak BRST state `EwInnerState ⊗ F_CAR(4)`. -/
abbrev EwBrstRaw : Type := TensorProduct ℂ EwInnerState (FermiFock 4)

/-- Opaque BRST state wrapper preventing the Mathlib `TensorProduct.addCommMonoid` diamond
inside `Submodule.Quotient`. -/
def EwBrstState : Type := EwBrstRaw

instance : AddCommGroup EwBrstState := inferInstanceAs (AddCommGroup EwBrstRaw)
instance : Module ℂ EwBrstState := inferInstanceAs (Module ℂ EwBrstRaw)

/-- Second-quantized lepton `SU(2)_L × U(1)_Y` generator `K_a^ℓ = -i dΓ(ewLepGen1P a)`. -/
def ewLepGen (a : Fin 4) : Module.End ℂ (FermiFock 8) :=
  (-Complex.I) • fermiBilin (ewLepGen1P a)

theorem ewLepGen_lie (a b : Fin 4) :
    ewLepGen a * ewLepGen b - ewLepGen b * ewLepGen a =
      ∑ c : Fin 4, (ewGaugeAlgebra.f a b c : ℂ) • ewLepGen c := by
  unfold ewLepGen
  rw [smul_mul_smul_comm, smul_mul_smul_comm, ← end_smul_sub, fermiBilin_lie, ewLepGen1P_closes,
    fermiBilin_smul, fermiBilin_sum, smul_smul,
    show (-Complex.I) * (-Complex.I) * Complex.I = -Complex.I by
      rw [neg_mul_neg, Complex.I_mul_I, neg_one_mul],
    Finset.smul_sum]
  exact Finset.sum_congr rfl fun c _ => by rw [fermiBilin_smul, smul_comm (-Complex.I)]

/-- Coupled Electroweak Gauss generator `K_a = G_a^bos ⊗ 1 + 1 ⊗ K_a^ℓ` on `EwInnerRaw`. -/
def ewCoupledGen (a : Fin 4) : Module.End ℂ EwInnerRaw :=
  tpLeft (ewBosGaussPoly a) + tpRight (ewLepGen a)

theorem ewCoupledGen_lie (a b : Fin 4) :
    ewCoupledGen a * ewCoupledGen b - ewCoupledGen b * ewCoupledGen a =
      ∑ c : Fin 4, ewGaugeAlgebra.f a b c • ewCoupledGen c :=
  coupledGen_bracket ewGaugeAlgebra.f ewBosGaussPoly ewLepGen
    ewBosGaussPoly_bracket ewLepGen_lie a b

/-- Helper: gauge field coordinate `W_j^m` (`a : Fin 3`) or `B_j` (`a = 3`). -/
def ewGaugeCoord (j : Fin 3) (a : Fin 4) : Fin 19 :=
  if ha : a.val < 3 then ewWCoord j ⟨a.val, ha⟩ else ewBCoord j

/-- Coupling constant `gw` for `W` (`a < 3`) and `gY` for `B` (`a = 3`). -/
def ewCoupling (gw gY : ℝ) (a : Fin 4) : ℝ :=
  if a.val < 3 then gw else gY

/-- **Complete single-mode direct-Fourier Electroweak Weyl-gauge Hamiltonian**
(gauge bosons `W, B` + Higgs doublet + quartic potential + 1-gen chiral leptons + all 4 Yukawas). -/
def ewInnerH (gw gY lam v yν ye : ℝ) : Module.End ℂ EwInnerRaw :=
  tpLeft (ewBosHamPoly gw gY lam v) +
  (∑ j : Fin 3, tpLeft (mulOp (X (ewKCoord j))) * tpRight (fermiBilin (ewLepDirac1P j))) +
  (∑ j : Fin 3, ∑ b : Fin 4, (ewCoupling gw gY b : ℂ) •
    (tpLeft (mulOp (X (ewGaugeCoord j b))) * tpRight (fermiBilin (ewLepGaugeCurr1P j b)))) +
  (∑ r : Fin 4, tpLeft (mulOp (X (ewPhiCoord r))) * tpRight (fermiBilin (ewLepYukawa1P yν ye r)))

set_option maxHeartbeats 600000 in
/-- **Headline Electroweak theorem:** every `SU(2)_L × U(1)_Y` Gauss generator commutes identically
with the full Weyl-gauge Electroweak Hamiltonian (bosons + Higgs + chiral leptons + Yukawa). -/
theorem ewCoupledGen_comm_H (a : Fin 4) (gw gY lam v yν ye : ℝ) :
    ewCoupledGen a * ewInnerH gw gY lam v yν ye = ewInnerH gw gY lam v yν ye * ewCoupledGen a := by
  apply sub_eq_zero.mp
  let Ga := ewBosGaussPoly a
  let Ka := ewLepGen a
  have hBos : (tpLeft Ga + tpRight Ka) * tpLeft (ewBosHamPoly gw gY lam v) -
      tpLeft (ewBosHamPoly gw gY lam v) * (tpLeft Ga + tpRight Ka) = 0 := by
    rw [add_mul, mul_add, tpLeft_tpRight_comm, ← tpLeft_mul, ← tpLeft_mul,
      ewBosGaussPoly_comm_ham a gw gY lam v]; abel
  have hDirac : ∀ j : Fin 3,
      (tpLeft Ga + tpRight Ka) *
        (tpLeft (mulOp (X (ewKCoord j))) * tpRight (fermiBilin (ewLepDirac1P j))) -
      (tpLeft (mulOp (X (ewKCoord j))) * tpRight (fermiBilin (ewLepDirac1P j))) *
        (tpLeft Ga + tpRight Ka) = 0 := fun j => by
    have hGk : Ga * mulOp (X (ewKCoord j)) = mulOp (X (ewKCoord j)) * Ga :=
      mvDer_comm_mulOp_eq_zero (ewBosGaussDer a) (X (ewKCoord j)) (ewBosGaussDer_k a j)
    have hKa : Ka * fermiBilin (ewLepDirac1P j) = fermiBilin (ewLepDirac1P j) * Ka :=
      sub_eq_zero.mp (by
        unfold Ka ewLepGen
        rw [smul_mul_assoc, mul_smul_comm, ← end_smul_sub, fermiBilin_lie,
          ewLepGen1P_comm_dirac, sub_self]
        ext w; simp [fermiBilin])
    have hL : tpLeft (B := FermiFock 8) Ga *
        (tpLeft (mulOp (X (ewKCoord j))) * tpRight (fermiBilin (ewLepDirac1P j))) =
        (tpLeft (mulOp (X (ewKCoord j))) * tpRight (fermiBilin (ewLepDirac1P j))) * tpLeft Ga := by
      rw [← mul_assoc, ← tpLeft_mul, hGk, tpLeft_mul, mul_assoc, tpLeft_tpRight_comm, ← mul_assoc]
    have hR : tpRight (A := EwPoly) Ka *
        (tpLeft (mulOp (X (ewKCoord j))) * tpRight (fermiBilin (ewLepDirac1P j))) =
        (tpLeft (mulOp (X (ewKCoord j))) * tpRight (fermiBilin (ewLepDirac1P j))) * tpRight Ka := by
      rw [← mul_assoc, ← tpLeft_tpRight_comm, mul_assoc, ← tpRight_mul, hKa, tpRight_mul, ← mul_assoc]
    rw [add_mul, mul_add, hL, hR]; abel
  have hGauge : ∀ j : Fin 3,
      (tpLeft Ga + tpRight Ka) *
        (∑ b : Fin 4, (ewCoupling gw gY b : ℂ) •
          (tpLeft (mulOp (X (ewGaugeCoord j b))) * tpRight (fermiBilin (ewLepGaugeCurr1P j b)))) -
      (∑ b : Fin 4, (ewCoupling gw gY b : ℂ) •
          (tpLeft (mulOp (X (ewGaugeCoord j b))) * tpRight (fermiBilin (ewLepGaugeCurr1P j b)))) *
        (tpLeft Ga + tpRight Ka) = 0 := fun j => by
    have hBder : ∀ b : Fin 4,
        ewBosGaussDer a (X (ewGaugeCoord j b)) =
          ∑ c : Fin 4, (ewGaugeAlgebra.f b c a : ℂ) • X (ewGaugeCoord j c) := fun b => by
      by_cases hb : b.val < 3
      · simp only [ewGaugeCoord, hb, dite_true, ewBosGaussDer_W]
        rw [Fin.sum_univ_four]
        have hf3 : ewGaugeAlgebra.f b 3 a = 0 := by change ewStruct b 3 a = 0; unfold ewStruct; simp
        simp only [hf3, Complex.ofReal_zero, zero_smul, add_zero]
        rw [Fin.sum_univ_three]
        simp only [ewGaugeCoord, show (0 : Fin 4).val < 3 by decide,
          show (1 : Fin 4).val < 3 by decide, show (2 : Fin 4).val < 3 by decide, dite_true]
        rfl
      · have hb3 : b = 3 := by apply Fin.ext; omega
        subst hb3
        simp only [ewGaugeCoord, show ¬((3 : Fin 4).val < 3) by decide, dite_false, ewBosGaussDer_B]
        exact (Finset.sum_eq_zero fun c _ => by
          have : ewGaugeAlgebra.f 3 c a = 0 := by change ewStruct 3 c a = 0; unfold ewStruct; simp
          simp [this]).symm
    have hfcoup : ∀ b c : Fin 4, ewGaugeAlgebra.f b c a ≠ 0 →
        ewCoupling gw gY b = ewCoupling gw gY c := fun b c hne => by
      by_contra hc
      apply hne; change ewStruct b c a = 0; unfold ewStruct; unfold ewCoupling at hc
      split_ifs at hc ⊢ with h1 h2 h3 <;> simp_all
    have hBpart : ∑ b : Fin 4,
        (tpLeft Ga * ((ewCoupling gw gY b : ℂ) •
            (tpLeft (mulOp (X (ewGaugeCoord j b))) * tpRight (fermiBilin (ewLepGaugeCurr1P j b)))) -
         ((ewCoupling gw gY b : ℂ) •
            (tpLeft (mulOp (X (ewGaugeCoord j b))) * tpRight (fermiBilin (ewLepGaugeCurr1P j b)))) * tpLeft Ga) =
        ∑ b : Fin 4, ∑ c : Fin 4, ((ewCoupling gw gY b : ℂ) * (ewGaugeAlgebra.f b c a : ℂ)) •
          (tpLeft (mulOp (X (ewGaugeCoord j c))) * tpRight (fermiBilin (ewLepGaugeCurr1P j b))) := by
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [mul_smul_comm, smul_mul_assoc, ← end_smul_sub, ← mul_assoc, ← tpLeft_mul,
        mul_assoc (tpLeft (mulOp (X (ewGaugeCoord j b)))), ← tpLeft_tpRight_comm, ← mul_assoc,
        ← tpLeft_mul, ← end_sub_mul, ← tpLeft_sub,
        show Ga * mulOp (X (ewGaugeCoord j b)) - mulOp (X (ewGaugeCoord j b)) * Ga =
          mulOp (ewBosGaussDer a (X (ewGaugeCoord j b))) from mvDer_comm_mulOp _ _,
        hBder b]
      have hms : mulOp (∑ c : Fin 4, (ewGaugeAlgebra.f b c a : ℂ) • X (ewGaugeCoord j c)) =
          ∑ c : Fin 4, (ewGaugeAlgebra.f b c a : ℂ) • mulOp (X (ewGaugeCoord j c)) :=
        LinearMap.ext fun p => by
          simp only [mulOp_apply, Finset.sum_mul, LinearMap.sum_apply, LinearMap.smul_apply]
          refine Finset.sum_congr rfl fun c _ => by
            rw [MvPolynomial.smul_eq_C_mul, mul_assoc, ← MvPolynomial.smul_eq_C_mul]
      rw [hms, tpLeft_sum, Finset.sum_mul, Finset.smul_sum]
      exact Finset.sum_congr rfl fun c _ => by rw [tpLeft_smul, smul_mul_assoc, smul_smul]
    have hFpart : ∑ b : Fin 4,
        (tpRight Ka * ((ewCoupling gw gY b : ℂ) •
            (tpLeft (mulOp (X (ewGaugeCoord j b))) * tpRight (fermiBilin (ewLepGaugeCurr1P j b)))) -
         ((ewCoupling gw gY b : ℂ) •
            (tpLeft (mulOp (X (ewGaugeCoord j b))) * tpRight (fermiBilin (ewLepGaugeCurr1P j b)))) * tpRight Ka) =
        ∑ b : Fin 4, ∑ c : Fin 4, ((ewCoupling gw gY b : ℂ) * (ewGaugeAlgebra.f a b c : ℂ)) •
          (tpLeft (mulOp (X (ewGaugeCoord j b))) * tpRight (fermiBilin (ewLepGaugeCurr1P j c))) := by
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [mul_smul_comm, smul_mul_assoc, ← end_smul_sub, ← mul_assoc, ← tpLeft_tpRight_comm,
        mul_assoc, ← tpRight_mul, mul_assoc, ← tpRight_mul, ← end_mul_sub, ← tpRight_sub]
      rw [show Ka * fermiBilin (ewLepGaugeCurr1P j b) - fermiBilin (ewLepGaugeCurr1P j b) * Ka =
          ∑ c : Fin 4, (ewGaugeAlgebra.f a b c : ℂ) • fermiBilin (ewLepGaugeCurr1P j c) from by
        unfold Ka ewLepGen
        rw [smul_mul_assoc, mul_smul_comm, ← end_smul_sub, fermiBilin_lie, ← fermiBilin_smul,
          ewLepGen1P_comm_curr, fermiBilin_sum]
        exact Finset.sum_congr rfl fun c _ => fermiBilin_smul _ _]
      rw [tpRight_sum, Finset.mul_sum, Finset.smul_sum]
      exact Finset.sum_congr rfl fun c _ => by rw [tpRight_smul, mul_smul_comm, smul_smul]
    rw [Finset.mul_sum, Finset.sum_mul, end_sum_sub]
    have hsplit : ∑ b : Fin 4,
        ((tpLeft Ga + tpRight Ka) * ((ewCoupling gw gY b : ℂ) •
            (tpLeft (mulOp (X (ewGaugeCoord j b))) * tpRight (fermiBilin (ewLepGaugeCurr1P j b)))) -
         ((ewCoupling gw gY b : ℂ) •
            (tpLeft (mulOp (X (ewGaugeCoord j b))) * tpRight (fermiBilin (ewLepGaugeCurr1P j b)))) *
           (tpLeft Ga + tpRight Ka)) =
        (∑ b : Fin 4, (tpLeft Ga * ((ewCoupling gw gY b : ℂ) •
            (tpLeft (mulOp (X (ewGaugeCoord j b))) * tpRight (fermiBilin (ewLepGaugeCurr1P j b)))) -
          ((ewCoupling gw gY b : ℂ) •
            (tpLeft (mulOp (X (ewGaugeCoord j b))) * tpRight (fermiBilin (ewLepGaugeCurr1P j b)))) * tpLeft Ga)) +
        (∑ b : Fin 4, (tpRight Ka * ((ewCoupling gw gY b : ℂ) •
            (tpLeft (mulOp (X (ewGaugeCoord j b))) * tpRight (fermiBilin (ewLepGaugeCurr1P j b)))) -
          ((ewCoupling gw gY b : ℂ) •
            (tpLeft (mulOp (X (ewGaugeCoord j b))) * tpRight (fermiBilin (ewLepGaugeCurr1P j b)))) * tpRight Ka)) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun b _ => by simp only [add_mul, mul_add]; abel
    rw [hsplit, hBpart, hFpart, Finset.sum_comm, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun c _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [← add_smul]
    by_cases h0 : ewGaugeAlgebra.f b c a = 0
    · have h1 : ewGaugeAlgebra.f a c b = 0 := by
        have hc := ewGaugeAlgebra.cyclic b c a
        have ha' := ewGaugeAlgebra.antisymm c a b
        linarith
      simp [h0, h1]
    · have hceq := hfcoup b c h0
      have hcancel : ewGaugeAlgebra.f b c a + ewGaugeAlgebra.f a c b = 0 := by
        have hc := ewGaugeAlgebra.cyclic b c a
        have ha' := ewGaugeAlgebra.antisymm c a b
        linarith
      rw [hceq, ← mul_add, ← Complex.ofReal_add, hcancel, Complex.ofReal_zero, mul_zero, zero_smul]
  have hYuk : (tpLeft Ga + tpRight Ka) *
        (∑ r : Fin 4, tpLeft (mulOp (X (ewPhiCoord r))) * tpRight (fermiBilin (ewLepYukawa1P yν ye r))) -
      (∑ r : Fin 4, tpLeft (mulOp (X (ewPhiCoord r))) * tpRight (fermiBilin (ewLepYukawa1P yν ye r))) *
        (tpLeft Ga + tpRight Ka) = 0 := by
    let M : Fin 4 → Fin 4 → ℂ := fun r s =>
      if ha : a.val < 3 then (smQuatTgen ⟨a.val, ha⟩ r s : ℂ) else (-smQuatYgen r s : ℂ)
    have hMskew : ∀ r s : Fin 4, M s r = -M r s := fun r s => by
      dsimp only [M]; split_ifs
      · rw [smQuatTgen_antisymm, Complex.ofReal_neg]
      · rw [smQuatYgen_antisymm]; push_cast; ring
    have hBder : ∀ r : Fin 4,
        ewBosGaussDer a (X (ewPhiCoord r)) = ∑ s : Fin 4, M r s • X (ewPhiCoord s) := fun r => by
      dsimp only [M]
      by_cases ha : a.val < 3
      · simp only [ha, dite_true]; exact ewBosGaussDer_phi_su2 a ha r
      · have ha3 : a = 3 := by apply Fin.ext; omega
        subst ha3; simp only [show ¬((3 : Fin 4).val < 3) by decide, dite_false]
        exact ewBosGaussDer_phi_u1 r
    have hBpart : ∑ r : Fin 4,
        (tpLeft Ga * (tpLeft (mulOp (X (ewPhiCoord r))) * tpRight (fermiBilin (ewLepYukawa1P yν ye r))) -
         (tpLeft (mulOp (X (ewPhiCoord r))) * tpRight (fermiBilin (ewLepYukawa1P yν ye r))) * tpLeft Ga) =
        ∑ r : Fin 4, ∑ s : Fin 4, M r s •
          (tpLeft (mulOp (X (ewPhiCoord s))) * tpRight (fermiBilin (ewLepYukawa1P yν ye r))) := by
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [← mul_assoc, ← tpLeft_mul, mul_assoc (tpLeft (mulOp (X (ewPhiCoord r)))),
        ← tpLeft_tpRight_comm, ← mul_assoc, ← tpLeft_mul, ← end_sub_mul, ← tpLeft_sub,
        show Ga * mulOp (X (ewPhiCoord r)) - mulOp (X (ewPhiCoord r)) * Ga =
          mulOp (ewBosGaussDer a (X (ewPhiCoord r))) from mvDer_comm_mulOp _ _, hBder r]
      have hms : mulOp (∑ s : Fin 4, M r s • X (ewPhiCoord s)) =
          ∑ s : Fin 4, M r s • mulOp (X (ewPhiCoord s)) :=
        LinearMap.ext fun p => by
          simp only [mulOp_apply, Finset.sum_mul, LinearMap.sum_apply, LinearMap.smul_apply]
          refine Finset.sum_congr rfl fun s _ => by
            rw [MvPolynomial.smul_eq_C_mul, mul_assoc, ← MvPolynomial.smul_eq_C_mul]
      rw [hms, tpLeft_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun s _ => by rw [tpLeft_smul, smul_mul_assoc]
    have hFpart : ∑ s : Fin 4,
        (tpRight Ka * (tpLeft (mulOp (X (ewPhiCoord s))) * tpRight (fermiBilin (ewLepYukawa1P yν ye s))) -
         (tpLeft (mulOp (X (ewPhiCoord s))) * tpRight (fermiBilin (ewLepYukawa1P yν ye s))) * tpRight Ka) =
        ∑ s : Fin 4, ∑ r : Fin 4, M s r •
          (tpLeft (mulOp (X (ewPhiCoord s))) * tpRight (fermiBilin (ewLepYukawa1P yν ye r))) := by
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [← mul_assoc, ← tpLeft_tpRight_comm, mul_assoc, ← tpRight_mul, mul_assoc,
        ← tpRight_mul, ← end_mul_sub, ← tpRight_sub]
      rw [show Ka * fermiBilin (ewLepYukawa1P yν ye s) - fermiBilin (ewLepYukawa1P yν ye s) * Ka =
          ∑ r : Fin 4, M s r • fermiBilin (ewLepYukawa1P yν ye r) from by
        unfold Ka ewLepGen
        rw [smul_mul_assoc, mul_smul_comm, ← end_smul_sub, fermiBilin_lie, ← fermiBilin_smul,
          ewLepGen1P_comm_yukawa, fermiBilin_sum]
        exact Finset.sum_congr rfl fun r _ => fermiBilin_smul _ _]
      rw [tpRight_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun r _ => by rw [tpRight_smul, mul_smul_comm]
    rw [Finset.mul_sum, Finset.sum_mul, end_sum_sub]
    have hsplit : ∑ r : Fin 4,
        ((tpLeft Ga + tpRight Ka) * (tpLeft (mulOp (X (ewPhiCoord r))) * tpRight (fermiBilin (ewLepYukawa1P yν ye r))) -
         (tpLeft (mulOp (X (ewPhiCoord r))) * tpRight (fermiBilin (ewLepYukawa1P yν ye r))) * (tpLeft Ga + tpRight Ka)) =
        (∑ r : Fin 4, (tpLeft Ga * (tpLeft (mulOp (X (ewPhiCoord r))) * tpRight (fermiBilin (ewLepYukawa1P yν ye r))) -
          (tpLeft (mulOp (X (ewPhiCoord r))) * tpRight (fermiBilin (ewLepYukawa1P yν ye r))) * tpLeft Ga)) +
        (∑ r : Fin 4, (tpRight Ka * (tpLeft (mulOp (X (ewPhiCoord r))) * tpRight (fermiBilin (ewLepYukawa1P yν ye r))) -
          (tpLeft (mulOp (X (ewPhiCoord r))) * tpRight (fermiBilin (ewLepYukawa1P yν ye r))) * tpRight Ka)) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun r _ => by simp only [add_mul, mul_add]; abel
    rw [hsplit, hBpart, hFpart, Finset.sum_comm, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun s _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun r _ => by rw [← add_smul, hMskew r s, add_neg_cancel, zero_smul]
  have hDsum : (tpLeft Ga + tpRight Ka) *
      (∑ j : Fin 3, tpLeft (mulOp (X (ewKCoord j))) * tpRight (fermiBilin (ewLepDirac1P j))) -
      (∑ j : Fin 3, tpLeft (mulOp (X (ewKCoord j))) * tpRight (fermiBilin (ewLepDirac1P j))) *
        (tpLeft Ga + tpRight Ka) = 0 := by
    rw [Finset.mul_sum, Finset.sum_mul, end_sum_sub]
    exact Finset.sum_eq_zero fun j _ => hDirac j
  have hGsum : (tpLeft Ga + tpRight Ka) *
      (∑ j : Fin 3, ∑ b : Fin 4, (ewCoupling gw gY b : ℂ) •
        (tpLeft (mulOp (X (ewGaugeCoord j b))) * tpRight (fermiBilin (ewLepGaugeCurr1P j b)))) -
      (∑ j : Fin 3, ∑ b : Fin 4, (ewCoupling gw gY b : ℂ) •
        (tpLeft (mulOp (X (ewGaugeCoord j b))) * tpRight (fermiBilin (ewLepGaugeCurr1P j b)))) *
        (tpLeft Ga + tpRight Ka) = 0 := by
    rw [Finset.mul_sum, Finset.sum_mul, end_sum_sub]
    exact Finset.sum_eq_zero fun j _ => hGauge j
  have hcombine : ∀ (X₁ X₂ X₃ X₄ : Module.End ℂ EwInnerRaw),
      (tpLeft Ga + tpRight Ka) * (X₁ + X₂ + X₃ + X₄) -
        (X₁ + X₂ + X₃ + X₄) * (tpLeft Ga + tpRight Ka) =
      ((tpLeft Ga + tpRight Ka) * X₁ - X₁ * (tpLeft Ga + tpRight Ka)) +
      ((tpLeft Ga + tpRight Ka) * X₂ - X₂ * (tpLeft Ga + tpRight Ka)) +
      ((tpLeft Ga + tpRight Ka) * X₃ - X₃ * (tpLeft Ga + tpRight Ka)) +
      ((tpLeft Ga + tpRight Ka) * X₄ - X₄ * (tpLeft Ga + tpRight Ka)) := fun _ _ _ _ => by
    simp only [mul_add, add_mul]; abel
  unfold ewCoupledGen ewInnerH
  change (tpLeft Ga + tpRight Ka) * _ - _ * (tpLeft Ga + tpRight Ka) = 0
  rw [hcombine, hBos, hDsum, hGsum, hYuk]; abel

/-- Coupled Electroweak Gauss generator lifted to opaque `EwInnerState`. -/
def ewCoupledGenOp (a : Fin 4) : Module.End ℂ EwInnerState := ewCoupledGen a

/-- Complete Electroweak Weyl-gauge Hamiltonian lifted to opaque `EwInnerState`. -/
def ewInnerHOp (gw gY lam v yν ye : ℝ) : Module.End ℂ EwInnerState := ewInnerH gw gY lam v yν ye

/-- Longitudinal gauge-fixing operator `k·A^a` (`W` for `a < 3`, `B` for `a = 3`). -/
def ewLongGaugePoly (a : Fin 4) : EwPoly :=
  ∑ j : Fin 3, X (ewKCoord j) * X (ewGaugeCoord j a)

def ewLongGaugeOp (a : Fin 4) : Module.End ℂ EwInnerState :=
  (tpLeft (mulOp (ewLongGaugePoly a)) : Module.End ℂ EwInnerRaw)

/-- Positive-definite CAR-ghost Electroweak BRST charge `Ω_EW` on `EwBrstRaw`. -/
def ewBrstOmega : Module.End ℂ EwBrstRaw :=
  genBrstOmega ewGaugeAlgebra ewCoupledGenOp

/-- Longitudinal Electroweak BRST gauge-fixing fermion `Ψ_∥ = ∑_a β_a (k·A^a)`. -/
def ewLongGaugeFixFermion : Module.End ℂ EwBrstRaw :=
  genLongGaugeFixFermion ewLongGaugeOp

/-- BRST-exact longitudinal Electroweak gauge-fixing operator `S_gf = {Ω_EW, Ψ_∥}`. -/
def ewLongBrstGaugeFix : Module.End ℂ EwBrstRaw :=
  genLongBrstGaugeFix ewGaugeAlgebra ewCoupledGenOp ewLongGaugeOp

theorem ewBrstOmega_nilpotent : ewBrstOmega * ewBrstOmega = 0 :=
  genBrstOmega_nilpotent ewGaugeAlgebra ewCoupledGenOp ewCoupledGen_lie

theorem ewBrstOmega_comm_H (gw gY lam v yν ye : ℝ) :
    ewBrstOmega * tpLeft (B := FermiFock 4) (ewInnerHOp gw gY lam v yν ye) =
      tpLeft (B := FermiFock 4) (ewInnerHOp gw gY lam v yν ye) * ewBrstOmega :=
  genBrstOmega_comm_H ewGaugeAlgebra ewCoupledGenOp (ewInnerHOp gw gY lam v yν ye)
    fun a => ewCoupledGen_comm_H a gw gY lam v yν ye

theorem ewBrst_ghostVac_iff_gauss_zero (u : EwInnerState) :
    ewBrstOmega (u ⊗ₜ[ℂ] genGhostVac 4) = 0 ↔ ∀ a : Fin 4, ewCoupledGenOp a u = 0 :=
  genBrst_ghostVac_iff_gauss_zero ewGaugeAlgebra ewCoupledGenOp u

theorem ewLongBrstGaugeFix_brst_closed :
    ewBrstOmega * ewLongBrstGaugeFix = ewLongBrstGaugeFix * ewBrstOmega :=
  genLongBrstGaugeFix_brst_closed ewGaugeAlgebra ewCoupledGenOp ewLongGaugeOp ewCoupledGen_lie

theorem ewLongBrstGaugeFix_on_ghostVac (u : EwInnerState) :
    ewLongBrstGaugeFix (u ⊗ₜ[ℂ] genGhostVac 4) =
      Complex.I • (∑ a : Fin 4, ewLongGaugeOp a (ewCoupledGenOp a u)) ⊗ₜ[ℂ] genGhostVac 4 :=
  genLongBrstGaugeFix_on_ghostVac ewGaugeAlgebra ewCoupledGenOp ewLongGaugeOp u

theorem ewLongBrstGaugeFix_kills_singlet_ghostVac (u : EwInnerState)
    (hu : ewBrstOmega (u ⊗ₜ[ℂ] genGhostVac 4) = 0) :
    ewLongBrstGaugeFix (u ⊗ₜ[ℂ] genGhostVac 4) = 0 := by
  have hall := (ewBrst_ghostVac_iff_gauss_zero u).mp hu
  rw [ewLongBrstGaugeFix_on_ghostVac]
  simp [hall]

/-- `Ω_EW` lifted to the opaque `EwBrstState` for diamond-free cohomology quotients. -/
def ewBrstOmegaOp : Module.End ℂ EwBrstState := ewBrstOmega

/-- `H_EW ⊗ 1` lifted to the opaque `EwBrstState`. -/
def ewBrstHamOp (gw gY lam v yν ye : ℝ) : Module.End ℂ EwBrstState :=
  (tpLeft (B := FermiFock 4) (ewInnerHOp gw gY lam v yν ye) : Module.End ℂ EwBrstRaw)

theorem ewBrstOmegaOp_comm_H (gw gY lam v yν ye : ℝ) :
    ewBrstOmegaOp * ewBrstHamOp gw gY lam v yν ye =
      ewBrstHamOp gw gY lam v yν ye * ewBrstOmegaOp :=
  ewBrstOmega_comm_H gw gY lam v yν ye

theorem ewBrstHam_descends_unique (gw gY lam v yν ye : ℝ) :
    let Ω := ewBrstOmegaOp
    let Htot := ewBrstHamOp gw gY lam v yν ye
    let kerΩ := LinearMap.ker Ω
    let imΩ : Submodule ℂ kerΩ := (LinearMap.range Ω).comap kerΩ.subtype
    let Hcoh := kerΩ ⧸ imΩ
    ∃! Hbar : Module.End ℂ Hcoh,
      ∀ x : kerΩ, Hbar (imΩ.mkQ x) =
        imΩ.mkQ ⟨Htot x.1, by
          change Ω (Htot x.1) = 0
          have hc := LinearMap.congr_fun (ewBrstOmegaOp_comm_H gw gY lam v yν ye) x.1
          simp only [Module.End.mul_apply] at hc
          rw [hc, show Ω x.1 = 0 from x.2, map_zero]⟩ :=
  end_descends_unique ewBrstOmegaOp (ewBrstHamOp gw gY lam v yν ye)
    (ewBrstOmegaOp_comm_H gw gY lam v yν ye)

/-- **Abelian `U(1)_Y` ghost-mass specialization:** in the `a = 3` (`B`) sector, the Faddeev–Popov
determinant entry is the exact constant `|k|`, yielding the free ghost mass `|k|²`. -/
theorem ewU1Y_ghost_mass_eq (gw : ℝ) (k : Fin 3 → ℝ) (A_par : Fin 4 → ℝ) :
    ymFpMat ewGaugeAlgebra gw k A_par 3 3 = Real.sqrt (vec3NormSq k) ∧
    (∀ b : Fin 4, b ≠ 3 → ymFpMat ewGaugeAlgebra gw k A_par 3 b = 0) := by
  refine ⟨?_, fun b hb => ?_⟩
  · unfold ymFpMat ymFpAdMat ewGaugeAlgebra ewStruct; simp
  · unfold ymFpMat ymFpAdMat ewGaugeAlgebra ewStruct; simp [hb.symm]

/-! ## Part 6 — Longitudinal two-part obstruction & master Electroweak package -/

/-- **4-boson longitudinal coherent-state momentum floor:**
any product of longitudinal coherent states across `W¹, W², W³, B` has `∑_a ⟨(π_∥^a)²⟩ ≥ 2 > 0`. -/
theorem ewLongCoh_4mode_longMomSq_ge_two (α : Fin 4 → ℂ) :
    (2 : ℝ) ≤ ∑ a : Fin 4, ∫ x : ℝ, ‖cohWavefn1D_momAction (α a) x‖ ^ 2 := by
  have h := cohMultiMode_longMomSq_ge 4 α
  norm_num at h
  exact h

/-- **Transverse `W_⊥, B_⊥`, Higgs `φ`, and lepton freedom under mandatory `A_∥`-diagonal density.** -/
theorem ewLongDiagMixedDensity_allows_transverse_higgs_leptons {m : ℕ} {H_perp : Type*}
    [NormedAddCommGroup H_perp] [InnerProductSpace ℂ H_perp]
    (p : (Fin 3 → ℝ) × (Fin 4 → ℝ) → ℝ)
    (hp_nn : ∀ z, 0 ≤ p z) (hp_int : Integrable p volume) (hp_one : ∫ z, p z = 1)
    (w : Fin m → ℝ) (hw_nn : ∀ j, 0 ≤ w j) (hw_one : ∑ j : Fin m, w j = 1)
    (ψ_perp : Fin m → H_perp) (hψ_norm : ∀ j, ‖ψ_perp j‖ = 1)
    (O_perp : H_perp →L[ℂ] H_perp) :
    ∃ ρ : YmLongDiagMixedDensity 4 m H_perp,
      (∀ z, ρ.prob z = p z) ∧
      ρ.exp (fun _ => O_perp) =
        ∑ j : Fin m, (w j : ℂ) * ⟪ψ_perp j, O_perp (ψ_perp j)⟫_ℂ := by
  obtain ⟨ρ, hp, _, _, hexp⟩ :=
    ymLongDiagMixedDensity_allows_transverse_cohState p hp_nn hp_int hp_one w hw_nn hw_one
      ψ_perp hψ_norm O_perp
  exact ⟨ρ, hp, hexp⟩

/-- **Master Electroweak Weyl-gauge BRST & longitudinal gauge-fixing package** (`SU(2)_L × U(1)_Y`
+ Higgs + 1-gen chiral leptons + all 4 Yukawas, no gluons). -/
theorem ew_weyl_brst_longitudinal_package (gw gY lam v yν ye : ℝ)
    {k : Fin 3 → ℝ} (hk : k ≠ 0) :
    (∀ A_par : Fin 4 → ℝ,
      (ymFpMat ewGaugeAlgebra gw k A_par).det ≠ 0 ∧ IsUnit (ymFpMat ewGaugeAlgebra gw k A_par)) ∧
    ewBrstOmega * ewBrstOmega = 0 ∧
    ewBrstOmega * tpLeft (B := FermiFock 4) (ewInnerHOp gw gY lam v yν ye) =
      tpLeft (B := FermiFock 4) (ewInnerHOp gw gY lam v yν ye) * ewBrstOmega ∧
    ewBrstOmega * ewLongBrstGaugeFix = ewLongBrstGaugeFix * ewBrstOmega ∧
    (∀ a : Fin 4,
      ymLongAnnihPoly 4 k a * ymLongCreatPoly 4 k a ≠
        ymLongCreatPoly 4 k a * ymLongAnnihPoly 4 k a) ∧
    (∀ α : Fin 4 → ℂ, (2 : ℝ) ≤ ∑ a : Fin 4, ∫ x : ℝ, ‖cohWavefn1D_momAction (α a) x‖ ^ 2) :=
  ⟨fun A_par => ewFpMat_det_ne_zero gw hk A_par,
    ewBrstOmega_nilpotent,
    ewBrstOmega_comm_H gw gY lam v yν ye,
    ewLongBrstGaugeFix_brst_closed,
    fun a => ymLongAnnih_nonNormal 4 hk a,
    ewLongCoh_4mode_longMomSq_ge_two⟩

end

end BookProof.EwWeylBrstDensity
