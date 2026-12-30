import BookProof.Phi4.ChapterScalarPairedRmatLit

/-!
# Gram matrices for the paired-response finite residual

For a residual matrix `R = paired*RLit`, the squared norm of the window-span
residual for a coordinate vector `y` is `y† (R† R) y`, and the inner product
between the path span and residual span is `y† (V† R) z`.
-/

namespace BookProof.Phi4.PairedAction

open BookProof.Phi4
open BookProof.Phi4.LiveMatrix
open BookProof.Phi4.PairedResponseWindow
open BookProof.Phi4.PairedResponseSupport
open BookProof.Phi4.PairedResponsePath
open BookProof.Phi4.PairedResponse
open MvPolynomial Matrix
open scoped InnerProductSpace

noncomputable def pairedVMat (V : Fin 5 → Fin 450 → QI) : Mat 450 5 :=
  fun i j => V j i

noncomputable def pairedRLitS (R : Mat 450 5) : Mat 5 5 :=
  R.conjTranspose * R

noncomputable def pairedRLitP (V : Fin 5 → Fin 450 → QI) (R : Mat 450 5) : Mat 5 5 :=
  (pairedVMat V).conjTranspose * R

noncomputable def pairedRLitPT (V : Fin 5 → Fin 450 → QI) (R : Mat 450 5) : Mat 5 5 :=
  (pairedVMat V).transpose * R

noncomputable def pairedBaseS : Mat 5 5 := pairedRLitS pairedBaseRLit
noncomputable def pairedCoupledS : Mat 5 5 := pairedRLitS pairedCoupledRLit
noncomputable def pairedSpreadS : Mat 5 5 := pairedRLitS pairedSpreadRLit

noncomputable def pairedBasePT : Mat 5 5 :=
  pairedRLitPT pairedBaseBasis pairedBaseRLit
noncomputable def pairedCoupledPT : Mat 5 5 :=
  pairedRLitPT pairedCoupledBasis pairedCoupledRLit
noncomputable def pairedSpreadPT : Mat 5 5 :=
  pairedRLitPT pairedSpreadBasis pairedSpreadRLit

noncomputable def pairedBaseP : Mat 5 5 :=
  pairedRLitP pairedBaseBasis pairedBaseRLit
noncomputable def pairedCoupledP : Mat 5 5 :=
  pairedRLitP pairedCoupledBasis pairedCoupledRLit
noncomputable def pairedSpreadP : Mat 5 5 :=
  pairedRLitP pairedSpreadBasis pairedSpreadRLit

lemma toCMat_pairedVMat_apply (V : Fin 5 → Fin 450 → QI)
    (i : Fin 450) (j : Fin 5) :
    toCMat (pairedVMat V) i j = toCVec (V j) i := rfl

lemma toCMat_pairedRLitS_eq (R : Mat 450 5) :
    toCMat (pairedRLitS R) = (toCMat R).conjTranspose * toCMat R := by
  unfold pairedRLitS
  have h := BookProof.Phi4.MomRankTwo.toCMat_mul R.conjTranspose R
  rw [BookProof.Phi4.MomRankTwo.toCMat_conjTranspose] at h
  exact h

lemma pairedWindowSpan_norm_sq_coeff (z : Fin 450 → ℂ) :
    ‖pairedWindowSpan z‖ ^ 2 = (star z ⬝ᵥ z).re := by
  rw [pairedWindowSpan_norm_sq]
  simp only [dotProduct, Pi.star_apply]
  rw [Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Complex.star_def, mul_comm, Complex.mul_conj',
    ← Complex.ofReal_pow, Complex.ofReal_re]

lemma star_mulVec_eq_vecMul_conjTranspose {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ)
    (y : Fin n → ℂ) :
    star (A *ᵥ y) = star y ᵥ* A.conjTranspose := by
  funext i
  simp only [Pi.star_apply, Matrix.mulVec, dotProduct, Matrix.vecMul,
    Matrix.conjTranspose_apply]
  change (starRingEnd ℂ) (∑ x, A i x * y x) = ∑ x, star (y x) * star (A i x)
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_mul]
  simp only [Complex.star_def]
  ring

lemma pairedWindowSpan_norm_sq_mulVec (R : Mat 450 5) (y : Fin 5 → ℂ) :
    ‖pairedWindowSpan (toCMat R *ᵥ y)‖ ^ 2 =
      (star y ⬝ᵥ (toCMat (pairedRLitS R) *ᵥ y)).re := by
  rw [pairedWindowSpan_norm_sq_coeff]
  let A : Matrix (Fin 450) (Fin 5) ℂ := toCMat R
  change (star (A *ᵥ y) ⬝ᵥ (A *ᵥ y)).re =
    (star y ⬝ᵥ (toCMat (pairedRLitS R) *ᵥ y)).re
  rw [toCMat_pairedRLitS_eq]
  have hstar := star_mulVec_eq_vecMul_conjTranspose A y
  rw [hstar, ← Matrix.dotProduct_mulVec]
  rw [← Matrix.mulVec_mulVec]


lemma inner_pairedWindowSpan (u v : Fin 450 → ℂ) :
    ⟪pairedWindowSpan u, pairedWindowSpan v⟫_ℂ = star u ⬝ᵥ v := by
  rw [pairedWindowSpan, pairedWindowSpan,
    BookProof.Phi4.LiveMatrix.hermiteSpanCLM_apply,
    BookProof.Phi4.LiveMatrix.hermiteSpanCLM_apply]
  rw [inner_hermite_sum pairedWindowOcc pairedWindowOcc_injective]
  rfl

lemma toCMat_pairedRLitP_eq (V : Fin 5 → Fin 450 → QI) (R : Mat 450 5) :
    toCMat (pairedRLitP V R) =
      (toCMat (pairedVMat V)).conjTranspose * toCMat R := by
  unfold pairedRLitP
  have h := BookProof.Phi4.MomRankTwo.toCMat_mul (pairedVMat V).conjTranspose R
  rw [BookProof.Phi4.MomRankTwo.toCMat_conjTranspose] at h
  exact h

lemma toCMat_transpose_eq {m n : ℕ} (A : Mat m n) :
    toCMat A.transpose = (toCMat A).transpose := by
  ext i j
  simp [toCMat, BookProof.Phi4.MomRankTwo.toCMat, Matrix.transpose_apply]

lemma toCMat_pairedRLitPT_eq (V : Fin 5 → Fin 450 → QI) (R : Mat 450 5) :
    toCMat (pairedRLitPT V R) =
      (toCMat (pairedVMat V)).transpose * toCMat R := by
  ext i j
  simp only [pairedRLitPT, toCMat, BookProof.Phi4.MomRankTwo.toCMat,
    Matrix.map_apply, Matrix.mul_apply, Matrix.transpose_apply,
    map_sum, map_mul]

lemma inner_pairedPathResidual (V : Fin 5 → Fin 450 → QI) (R : Mat 450 5)
    (y z : Fin 5 → ℂ) :
    ⟪pairedWindowSpan (toCMat (pairedVMat V) *ᵥ y),
      pairedWindowSpan (toCMat R *ᵥ z)⟫_ℂ =
      star y ⬝ᵥ (toCMat (pairedRLitP V R) *ᵥ z) := by
  rw [inner_pairedWindowSpan]
  let A : Matrix (Fin 450) (Fin 5) ℂ := toCMat (pairedVMat V)
  have hstar := star_mulVec_eq_vecMul_conjTranspose A y
  change star (A *ᵥ y) ⬝ᵥ (toCMat R *ᵥ z) = _
  rw [hstar, ← Matrix.dotProduct_mulVec]
  rw [Matrix.mulVec_mulVec, toCMat_pairedRLitP_eq]

end BookProof.Phi4.PairedAction
