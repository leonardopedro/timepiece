import BookProof.Phi4.ChapterScalarChargeData
import BookProof.Phi4.ChapterScalarLiveMatrix
import BookProof.Phi4.ChapterScalarChargeCertR
import BookProof.Phi4.ChapterScalarChargeCertH

namespace BookProof.Phi4.LiveMatrix

open Finset BigOperators Matrix MeasureTheory
open BookProof.Phi4
open BookProof.HermiteProductCore BookProof.HermiteProductBasis
open scoped InnerProductSpace

/-! ## Basic complexification lemmas -/

lemma toComplex_re (z : QI) :
    (BookProof.Phi4.MomRankTwo.toComplex z).re = z.re := by
  simp [BookProof.Phi4.MomRankTwo.toComplex]

lemma toCVec_add {m : ℕ} (u v : Fin m → QI) :
    toCVec (u + v) = toCVec u + toCVec v := by
  funext i
  simp [toCVec, map_add]

lemma toCVec_neg {m : ℕ} (v : Fin m → QI) :
    toCVec (-v) = -toCVec v := by
  funext i
  simp [toCVec, map_neg]

lemma toCVec_sub {m : ℕ} (u v : Fin m → QI) :
    toCVec (u - v) = toCVec u - toCVec v := by
  funext i
  simp [toCVec, map_sub]

lemma toCVec_smul {m : ℕ} (z : QI) (v : Fin m → QI) :
    toCVec (z • v) = BookProof.Phi4.MomRankTwo.toComplex z • toCVec v := by
  funext i
  simp [toCVec, Pi.smul_apply, map_mul]

lemma toCVec_sum {m : ℕ} {ι : Type*} (s : Finset ι) (f : ι → Fin m → QI) :
    toCVec (∑ i ∈ s, f i) = ∑ i ∈ s, toCVec (f i) := by
  funext a
  simp [toCVec, map_sum]

lemma toCMat_transpose {m n : ℕ} (A : Mat m n) :
    toCMat A.transpose = (toCMat A).transpose := by
  ext i j
  simp [toCMat, BookProof.Phi4.MomRankTwo.toCMat, Matrix.transpose_apply]

/-! ## Conjugation of the real Hermite basis -/

lemma conjL2_pgLp_hermiteMv (a : Fin 4 →₀ ℕ) :
    conjL2 4 (pgLp (hermiteMv a)) = pgLp (hermiteMv a) := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_star (pgLp (hermiteMv a)),
    pgLp_coeFn (hermiteMv a)] with x hs hp
  rw [conjL2_def, hs]
  change starRingEnd ℂ ((pgLp (hermiteMv a)) x) = (pgLp (hermiteMv a)) x
  rw [hp, pgFun_hermiteMv]
  simp

lemma conjL2_hermiteMvLp (a : Fin 4 →₀ ℕ) :
    conjL2 4 (hermiteMvLp a) = hermiteMvLp a := by
  rw [hermiteMvLp, conjL2_smul, conjL2_pgLp_hermiteMv]
  have hstar : starRingEnd ℂ
      (((hermiteMvNorm a : ℝ) : ℂ)⁻¹) = ((hermiteMvNorm a : ℝ) : ℂ)⁻¹ := by
    simp
  rw [hstar]

lemma conjL2_zero (d : ℕ) : conjL2 d 0 = (0 : L2d d) := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_star (0 : L2d d), Lp.coeFn_zero ℂ 2 volume] with x hs hz
  rw [conjL2_def, hs, hz]
  simp

lemma conjL2_sum {ι : Type*} (s : Finset ι) (f : ι → L2d 4) :
    conjL2 4 (∑ i ∈ s, f i) = ∑ i ∈ s, conjL2 4 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, conjL2_zero]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, conjL2_add, ih]

lemma conjL2_hermiteSpanCLM {n : ℕ} (occ : Fin n → (Fin 4 →₀ ℕ))
    (v : Fin n → ℂ) :
    conjL2 4 (hermiteSpanCLM occ v) =
      hermiteSpanCLM occ (star v) := by
  rw [hermiteSpanCLM_apply, hermiteSpanCLM_apply, conjL2_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [conjL2_smul, conjL2_hermiteMvLp]
  rfl

lemma inner_conjL2_hermiteSpan {n : ℕ} (occ : Fin n → (Fin 4 →₀ ℕ))
    (hocc : Function.Injective occ) (x y : Fin n → ℂ) :
    ⟪conjL2 4 (hermiteSpanCLM occ x), hermiteSpanCLM occ y⟫_ℂ =
      x ⬝ᵥ y := by
  rw [conjL2_hermiteSpanCLM, hermiteSpanCLM_apply, hermiteSpanCLM_apply,
    inner_hermite_sum occ hocc]
  simp [dotProduct, Pi.star_apply]

/-! ## Polynomial evaluation helpers -/

noncomputable def polyEval4 (m : Fin 4 → ℚ) (x : ℝ) : ℝ :=
  ∑ i : Fin 4, (m i : ℝ) * x ^ (i : ℕ)

lemma polyEvalQ_sub {D : ℕ} (a b : Fin (D + 1) → ℚ) (x : ℝ) :
    @polyEvalQ D (fun j => a j - b j) x =
      @polyEvalQ D a x - @polyEvalQ D b x := by
  unfold polyEvalQ
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [Rat.cast_sub]
  ring

lemma sum_fin_ite_eq {D a : ℕ} (h : a < D + 1) (A : ℕ → ℝ) :
    (∑ j : Fin (D + 1), if a = (j : ℕ) then A (j : ℕ) else 0) = A a := by
  rw [Fin.sum_univ_eq_sum_range (fun j => if a = j then A j else 0) (D + 1)]
  rw [Finset.sum_eq_single a]
  · simp
  · intro b _ hb
    simp [Ne.symm hb]
  · intro hnot
    exact absurd (Finset.mem_range.mpr h) hnot

lemma cast_sum_range_ite {N : ℕ} (f : ℕ → ℕ → ℚ) (j : ℕ) :
    ((∑ i ∈ Finset.range (N + 1), ∑ l ∈ Finset.range (N + 1),
        if i + l = j then f i l else 0 : ℚ) : ℝ) =
      ∑ i ∈ Finset.range (N + 1), ∑ l ∈ Finset.range (N + 1),
        if i + l = j then (f i l : ℝ) else 0 := by
  rw [Rat.cast_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Rat.cast_sum]
  apply Finset.sum_congr rfl
  intro l _
  by_cases h : i + l = j <;> simp [h]

lemma polyEvalQ_sqCoeff4 {D : ℕ} (hD : 6 ≤ D) (m : Fin 4 → ℚ) (x : ℝ) :
    @polyEvalQ D (fun j : Fin (D + 1) => sqCoeff4 m (j : ℕ)) x =
      (polyEval4 m x) ^ 2 := by
  unfold polyEvalQ polyEval4
  have hsq : (∑ i : Fin 4, (m i : ℝ) * x ^ (i : ℕ)) ^ 2 =
      ∑ i : Fin 4, ∑ l : Fin 4,
        ((m i * m l : ℚ) : ℝ) * x ^ ((i : ℕ) + (l : ℕ)) := by
    rw [sq, Finset.sum_mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro l _
    push_cast
    rw [pow_add]
    ring
  rw [hsq]
  -- unfold the coefficient function
  have hleft : (∑ j : Fin (D + 1),
      (↑(sqCoeff4 m (j : ℕ)) : ℝ) * x ^ (j : ℕ)) =
      ∑ j : Fin (D + 1), (∑ i : Fin 4, ∑ l : Fin 4,
        if (i : ℕ) + (l : ℕ) = (j : ℕ) then m i * m l else 0 : ℚ) * x ^ (j : ℕ) := by
    rfl
  rw [hleft]
  simp_rw [Rat.cast_sum, Finset.sum_mul]
  -- rewrite casts of the if-then terms
  have hterm : ∀ j : Fin (D + 1),
      (∑ i : Fin 4, ∑ l : Fin 4,
        ((if (i : ℕ) + (l : ℕ) = (j : ℕ) then m i * m l else 0 : ℚ) : ℝ) *
          x ^ (j : ℕ)) =
      ∑ i : Fin 4, ∑ l : Fin 4,
        if (i : ℕ) + (l : ℕ) = (j : ℕ) then
          ((m i * m l : ℚ) : ℝ) * x ^ (j : ℕ) else 0 := by
    intro j
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro l _
    by_cases h : (i : ℕ) + (l : ℕ) = (j : ℕ) <;> simp [h]
  simp_rw [hterm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro l _
  have h := sum_fin_ite_eq (D := D) (a := (i : ℕ) + (l : ℕ))
    (by omega) (fun j => ((m i * m l : ℚ) : ℝ) * x ^ j)
  simpa [eq_comm] using h

lemma polyEvalQ_pair_coeff {N D : ℕ} (hD : 2 * N ≤ D)
    (f : ℕ → ℕ → ℚ) (x : ℝ) :
    @polyEvalQ D (fun j : Fin (D + 1) =>
      ∑ i ∈ Finset.range (N + 1), ∑ l ∈ Finset.range (N + 1),
        if i + l = (j : ℕ) then f i l else 0) x =
    ∑ i ∈ Finset.range (N + 1), ∑ l ∈ Finset.range (N + 1),
      (f i l : ℝ) * x ^ (i + l) := by
  unfold polyEvalQ
  simp_rw [cast_sum_range_ite, Finset.sum_mul]
  have hterm : ∀ j : Fin (D + 1),
      (∑ i ∈ Finset.range (N + 1), ∑ l ∈ Finset.range (N + 1),
        (if i + l = (j : ℕ) then (f i l : ℝ) else 0) * x ^ (j : ℕ)) =
      ∑ i ∈ Finset.range (N + 1), ∑ l ∈ Finset.range (N + 1),
        if i + l = (j : ℕ) then (f i l : ℝ) * x ^ (j : ℕ) else 0 := by
    intro j
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro l _
    by_cases h : i + l = (j : ℕ) <;> simp [h]
  simp_rw [hterm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i himem
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro l hlmem
  have hi : i < N + 1 := Finset.mem_range.mp himem
  have hl : l < N + 1 := Finset.mem_range.mp hlmem
  have h := sum_fin_ite_eq (D := D) (a := i + l)
    (by omega) (fun j => (f i l : ℝ) * x ^ j)
  simpa [eq_comm] using h

/-! ## Truncated orbit coefficients -/

def UtOf {m : ℕ} (A : Mat m m) (c : Fin m → QI) : ℕ → Fin m → QI
  | 0 => c
  | k + 1 => q (1 / ((k + 1 : ℕ) : ℚ)) • (A *ᵥ UtOf A c k)

lemma c2Ut_eq_UtOf : c2Ut = UtOf c2At c2c := by
  funext k
  induction k with
  | zero => rfl
  | succ k ih =>
      simp only [c2Ut, UtOf]
      rw [ih]

lemma c8Ut_eq_UtOf : c8Ut = UtOf c8At c8c := by
  funext k
  induction k with
  | zero => rfl
  | succ k ih =>
      simp only [c8Ut, UtOf]
      rw [ih]

lemma toCVec_UtOf {m : ℕ} (A : Mat m m) (c : Fin m → QI) (k : ℕ) :
    toCVec (UtOf A c k) =
      ((k.factorial : ℂ)⁻¹) • ((toCMat A) ^ k *ᵥ toCVec c) := by
  induction k with
  | zero =>
      simp [UtOf]
  | succ k ih =>
      simp only [UtOf]
      rw [toCVec_smul, toComplex_q, ← toCMat_mulVec_toCVec, ih]
      rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec]
      rw [pow_succ']
      rw [Nat.factorial_succ]
      push_cast
      rw [smul_smul]
      congr 1
      field_simp

lemma toCMat_c2At : toCMat c2At = (1 / 100 : ℂ) • toCMat c2G := by
  simp [c2At, toCMat_smul, toComplex_q]

lemma toCMat_c8At : toCMat c8At = (1 / 20 : ℂ) • toCMat c8G := by
  simp [c8At, toCMat_smul, toComplex_q]

lemma toCMat_smul_pow {m : ℕ} (z : ℂ) (A : Matrix (Fin m) (Fin m) ℂ) (k : ℕ) :
    (z • A) ^ k = z ^ k • A ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [pow_succ, ih, pow_succ', Matrix.mul_smul, Matrix.smul_mul, smul_smul,
        pow_succ, mul_comm z (z ^ k)]

lemma c2_toCVec_Ut (k : ℕ) :
    toCVec (c2Ut k) =
      ((((1 / 100 : ℂ) ^ k) / (k.factorial : ℂ)) •
        (((toCMat c2G) ^ k) *ᵥ toCVec c2c)) := by
  rw [c2Ut_eq_UtOf, toCVec_UtOf, toCMat_c2At, toCMat_smul_pow]
  rw [Matrix.smul_mulVec, smul_smul]
  congr 1
  field_simp

lemma c8_toCVec_Ut (k : ℕ) :
    toCVec (c8Ut k) =
      ((((1 / 20 : ℂ) ^ k) / (k.factorial : ℂ)) •
        (((toCMat c8G) ^ k) *ᵥ toCVec c8c)) := by
  rw [c8Ut_eq_UtOf, toCVec_UtOf, toCMat_c8At, toCMat_smul_pow]
  rw [Matrix.smul_mulVec, smul_smul]
  congr 1
  field_simp

/-! ## Polynomial trajectory and coefficient form -/

noncomputable def c2PolyVec (x : ℝ) : Fin 2 → ℂ :=
  ∑ k : Fin (c2ChargeDeg + 1), ((x : ℂ) ^ (k : ℕ)) • toCVec (c2Ut (k : ℕ))

noncomputable def c8PolyVec (x : ℝ) : Fin 4 → ℂ :=
  ∑ k : Fin (c8ChargeDeg + 1), ((x : ℂ) ^ (k : ℕ)) • toCVec (c8Ut (k : ℕ))

lemma c2PolyVec_eq_taylor (x : ℝ) :
    c2PolyVec x = matrixTaylorVec c2G c2c (1 / 100 * x) 6 := by
  unfold c2PolyVec matrixTaylorVec matrixTaylorVecC
  rw [Fin.sum_univ_eq_sum_range (fun k =>
    ((x : ℂ) ^ k) • toCVec (c2Ut k)) (c2ChargeDeg + 1)]
  change (∑ k ∈ Finset.range 7, ((x : ℂ) ^ k) • toCVec (c2Ut k)) =
    ∑ k ∈ Finset.range (6 + 1),
      (((↑(1 / 100 * x) : ℂ) ^ k / (k.factorial : ℂ)) •
        (((toCLin c2G) ^ k) (toCVec c2c)))
  apply Finset.sum_congr rfl
  intro k hk
  rw [toCLin_pow_apply, c2_toCVec_Ut k, smul_smul]
  congr 1
  push_cast
  rw [mul_pow]
  field_simp

lemma c8PolyVec_eq_taylor (x : ℝ) :
    c8PolyVec x = matrixTaylorVec c8G c8c (1 / 20 * x) 10 := by
  unfold c8PolyVec matrixTaylorVec matrixTaylorVecC
  rw [Fin.sum_univ_eq_sum_range (fun k =>
    ((x : ℂ) ^ k) • toCVec (c8Ut k)) (c8ChargeDeg + 1)]
  change (∑ k ∈ Finset.range 11, ((x : ℂ) ^ k) • toCVec (c8Ut k)) =
    ∑ k ∈ Finset.range (10 + 1),
      (((↑(1 / 20 * x) : ℂ) ^ k / (k.factorial : ℂ)) •
        (((toCLin c8G) ^ k) (toCVec c8c)))
  apply Finset.sum_congr rfl
  intro k hk
  rw [toCLin_pow_apply, c8_toCVec_Ut k, smul_smul]
  congr 1
  push_cast
  rw [mul_pow]
  field_simp

lemma toComplex_qform_mulVec {m n : ℕ} (D : Mat n m) (u v : Fin m → QI) :
    (∑ a : Fin m, ∑ b : Fin m,
      star (u a) * ((D.conjTranspose * D) a b) * v b).re =
    (star (toCMat D *ᵥ toCVec u) ⬝ᵥ (toCMat D *ᵥ toCVec v)).re := by
  let Q : QI := ∑ a : Fin m, ∑ b : Fin m,
    star (u a) * ((D.conjTranspose * D) a b) * v b
  have hQ : Q = qdot u ((D.conjTranspose * D) *ᵥ v) := by
    simp only [Q, qdot, Matrix.mulVec, dotProduct]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    ring
  have h1 : BookProof.Phi4.MomRankTwo.toComplex Q =
      star (toCVec u) ⬝ᵥ (toCMat (D.conjTranspose * D) *ᵥ toCVec v) := by
    rw [hQ, toComplex_qdot, toCMat_mulVec_toCVec]
  have h2 : toCMat (D.conjTranspose * D) =
      (toCMat D).conjTranspose * toCMat D := by
    change BookProof.Phi4.MomRankTwo.toCMat (D.conjTranspose * D) =
      (BookProof.Phi4.MomRankTwo.toCMat D).conjTranspose *
        BookProof.Phi4.MomRankTwo.toCMat D
    rw [BookProof.Phi4.MomRankTwo.toCMat_mul,
      BookProof.Phi4.MomRankTwo.toCMat_conjTranspose]
  have hmatrix : star (toCVec u) ⬝ᵥ
      (toCMat (D.conjTranspose * D) *ᵥ toCVec v) =
      star (toCMat D *ᵥ toCVec u) ⬝ᵥ (toCMat D *ᵥ toCVec v) := by
    rw [h2, ← Matrix.mulVec_mulVec]
    exact BookProof.Phi4.MomRankTwo.dot_mulVec_conjTranspose
      (toCMat D) (toCVec u) (toCMat D *ᵥ toCVec v)
  calc ((∑ a, ∑ b, star (u a) * ((D.conjTranspose * D) a b) * v b).re)
      = (BookProof.Phi4.MomRankTwo.toComplex Q).re := by
          rw [show (∑ a, ∑ b, star (u a) * ((D.conjTranspose * D) a b) * v b) = Q
            from rfl]
          simp [toComplex_re]
    _ = (star (toCVec u) ⬝ᵥ
          (toCMat (D.conjTranspose * D) *ᵥ toCVec v)).re := by rw [h1]
    _ = (star (toCMat D *ᵥ toCVec u) ⬝ᵥ
          (toCMat D *ᵥ toCVec v)).re := by rw [hmatrix]

/-! ## Majorant positivity and polynomial differences -/

lemma c2_Mr_nonneg {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    0 ≤ polyEval4 c2Mr x := by
  have h := poly_nonneg_of_bernstein (D := 3) c2Mr c2_Mr_bernstein_nonneg hx0 hx1
  simpa [polyEval4, polyEvalQ] using h

lemma c8_Mr_nonneg {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    0 ≤ polyEval4 c8Mr x := by
  have h := poly_nonneg_of_bernstein (D := 3) c8Mr c8_Mr_bernstein_nonneg hx0 hx1
  simpa [polyEval4, polyEvalQ] using h

lemma c2_Mh_nonneg {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    0 ≤ polyEval4 c2Mh x := by
  have h := poly_nonneg_of_bernstein (D := 3) c2Mh c2_Mh_bernstein_nonneg hx0 hx1
  simpa [polyEval4, polyEvalQ] using h

lemma c8_Mh_nonneg {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    0 ≤ polyEval4 c8Mh x := by
  have h := poly_nonneg_of_bernstein (D := 3) c8Mh c8_Mh_bernstein_nonneg hx0 hx1
  simpa [polyEval4, polyEvalQ] using h

lemma c2_diffR_eval (x : ℝ) :
    @polyEvalQ 12 c2DiffR x =
      (polyEval4 c2Mr x) ^ 2 -
        @polyEvalQ 12 (fun j : Fin 13 => c2qCoeff (j : ℕ)) x := by
  have h : c2DiffR = fun j : Fin 13 =>
      sqCoeff4 c2Mr (j : ℕ) - c2qCoeff (j : ℕ) := rfl
  rw [h, polyEvalQ_sub, polyEvalQ_sqCoeff4 (D := 12) (by norm_num)]

lemma c8_diffR_eval (x : ℝ) :
    @polyEvalQ 20 c8DiffR x =
      (polyEval4 c8Mr x) ^ 2 -
        @polyEvalQ 20 (fun j : Fin 21 => c8qCoeff (j : ℕ)) x := by
  have h : c8DiffR = fun j : Fin 21 =>
      sqCoeff4 c8Mr (j : ℕ) - c8qCoeff (j : ℕ) := rfl
  rw [h, polyEvalQ_sub, polyEvalQ_sqCoeff4 (D := 20) (by norm_num)]

lemma c2_Mr_sq_ge_q {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    @polyEvalQ 12 (fun j : Fin 13 => c2qCoeff (j : ℕ)) x ≤
      (polyEval4 c2Mr x) ^ 2 := by
  have h := poly_nonneg_of_bernstein (D := 12) c2DiffR c2_diffR_bernstein_nonneg hx0 hx1
  rw [c2_diffR_eval] at h
  linarith

lemma c8_Mr_sq_ge_q {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    @polyEvalQ 20 (fun j : Fin 21 => c8qCoeff (j : ℕ)) x ≤
      (polyEval4 c8Mr x) ^ 2 := by
  have h := poly_nonneg_of_bernstein (D := 20) c8DiffR c8_diffR_bernstein_nonneg hx0 hx1
  rw [c8_diffR_eval] at h
  linarith

/-! ## Squared norm of polynomial vector sums -/

noncomputable def sqNormVec {m : ℕ} (v : Fin m → ℂ) : ℝ :=
  ∑ i : Fin m, ‖v i‖ ^ 2

lemma star_dot_self_eq {m : ℕ} (v : Fin m → ℂ) :
    star v ⬝ᵥ v = ((sqNormVec v : ℝ) : ℂ) := by
  rw [dotProduct]
  simp only [sqNormVec, Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Pi.star_apply, Complex.star_def, mul_comm, Complex.mul_conj']
  simp

lemma sqNormVec_eq_dot_re {m : ℕ} (v : Fin m → ℂ) :
    sqNormVec v = (star v ⬝ᵥ v).re := by
  rw [star_dot_self_eq v, Complex.ofReal_re]

lemma star_real_pow (x : ℝ) (k : ℕ) :
    star ((x : ℂ) ^ k) = (x : ℂ) ^ k := by
  rw [show (x : ℂ) ^ k = ((x ^ k : ℝ) : ℂ) from (Complex.ofReal_pow x k).symm]
  simp

lemma re_real_pow_mul (x : ℝ) (k : ℕ) (z : ℂ) :
    (((x : ℂ) ^ k) * z).re = x ^ k * z.re := by
  rw [show (x : ℂ) ^ k = ((x ^ k : ℝ) : ℂ) from (Complex.ofReal_pow x k).symm]
  rw [Complex.re_ofReal_mul]

lemma star_sum_smul_dot {m N : ℕ} (A : Fin (N + 1) → Fin m → ℂ) (x : ℝ)
    (v : Fin m → ℂ) :
    star (∑ k : Fin (N + 1), ((x : ℂ) ^ (k : ℕ)) • A k) ⬝ᵥ v =
      ∑ k : Fin (N + 1),
        star (((x : ℂ) ^ (k : ℕ))) * (star (A k) ⬝ᵥ v) := by
  have hstar : star (∑ k : Fin (N + 1), ((x : ℂ) ^ (k : ℕ)) • A k) =
      ∑ k : Fin (N + 1), star (((x : ℂ) ^ (k : ℕ))) • star (A k) := by
    simp [star_sum, star_smul]
  rw [hstar, dotProduct]
  simp only [dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro i _
  ring

lemma dot_sum_smul {m N : ℕ} (w : Fin m → ℂ)
    (A : Fin (N + 1) → Fin m → ℂ) (x : ℝ) :
    w ⬝ᵥ (∑ k : Fin (N + 1), ((x : ℂ) ^ (k : ℕ)) • A k) =
      ∑ k : Fin (N + 1),
        ((x : ℂ) ^ (k : ℕ)) * (w ⬝ᵥ A k) := by
  simp only [dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro i _
  ring

lemma re_dot_poly_sum {m N : ℕ} (A : Fin (N + 1) → Fin m → ℂ) (x : ℝ) :
    (star (∑ k : Fin (N + 1), ((x : ℂ) ^ (k : ℕ)) • A k) ⬝ᵥ
      (∑ l : Fin (N + 1), ((x : ℂ) ^ (l : ℕ)) • A l)).re =
    ∑ i : Fin (N + 1), ∑ j : Fin (N + 1),
      (star (A i) ⬝ᵥ A j).re * x ^ ((i : ℕ) + (j : ℕ)) := by
  rw [star_sum_smul_dot]
  have hterm : ∀ i : Fin (N + 1),
      star (((x : ℂ) ^ (i : ℕ))) *
        (star (A i) ⬝ᵥ (∑ l : Fin (N + 1), ((x : ℂ) ^ (l : ℕ)) • A l)) =
      ∑ j : Fin (N + 1),
        star (((x : ℂ) ^ (i : ℕ))) *
          (((x : ℂ) ^ (j : ℕ)) * (star (A i) ⬝ᵥ A j)) := by
    intro i
    rw [dot_sum_smul, Finset.mul_sum]
  simp_rw [hterm]
  rw [Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Complex.re_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [star_real_pow, ← mul_assoc, ← pow_add, ← Complex.ofReal_pow,
    Complex.re_ofReal_mul]
  ring

lemma sqNormVec_poly_sum {m N : ℕ} (A : Fin (N + 1) → Fin m → ℂ) (x : ℝ) :
    sqNormVec (∑ k : Fin (N + 1), ((x : ℂ) ^ (k : ℕ)) • A k) =
      ∑ i : Fin (N + 1), ∑ j : Fin (N + 1),
        (star (A i) ⬝ᵥ A j).re * x ^ ((i : ℕ) + (j : ℕ)) := by
  rw [sqNormVec_eq_dot_re, re_dot_poly_sum]

lemma qPoly_eq_sqNorm_generic {m n N D : ℕ} (hD : 2 * N ≤ D)
    (Dmat : Mat n m) (Ut : ℕ → Fin m → QI) (qCoeff : ℕ → ℚ)
    (hq : ∀ r : ℕ, qCoeff r =
      ∑ i ∈ Finset.range (N + 1), ∑ l ∈ Finset.range (N + 1),
        if i + l = r then
          (∑ a : Fin m, ∑ b : Fin m,
            star (Ut i a) * ((Dmat.conjTranspose * Dmat) a b) * Ut l b).re
        else 0)
    (x : ℝ) :
    @polyEvalQ D (fun j : Fin (D + 1) => qCoeff (j : ℕ)) x =
      sqNormVec (∑ k : Fin (N + 1),
        ((x : ℂ) ^ (k : ℕ)) • (toCMat Dmat *ᵥ toCVec (Ut (k : ℕ)))) := by
  let f : ℕ → ℕ → ℚ := fun i l =>
    (∑ a : Fin m, ∑ b : Fin m,
      star (Ut i a) * ((Dmat.conjTranspose * Dmat) a b) * Ut l b).re
  have hL : @polyEvalQ D (fun j : Fin (D + 1) => qCoeff (j : ℕ)) x =
      @polyEvalQ D (fun j : Fin (D + 1) =>
        ∑ i ∈ Finset.range (N + 1), ∑ l ∈ Finset.range (N + 1),
          if i + l = (j : ℕ) then f i l else 0) x := by
    congr 1
    funext j
    exact hq (j : ℕ)
  rw [hL, polyEvalQ_pair_coeff hD f x, sqNormVec_poly_sum]
  have hR : (∑ i : Fin (N + 1), ∑ j : Fin (N + 1),
      (star (toCMat Dmat *ᵥ toCVec (Ut (i : ℕ))) ⬝ᵥ
        (toCMat Dmat *ᵥ toCVec (Ut (j : ℕ)))).re *
        x ^ ((i : ℕ) + (j : ℕ))) =
      ∑ i ∈ Finset.range (N + 1), ∑ l ∈ Finset.range (N + 1),
        (star (toCMat Dmat *ᵥ toCVec (Ut i)) ⬝ᵥ
          (toCMat Dmat *ᵥ toCVec (Ut l))).re * x ^ (i + l) := by
    rw [Fin.sum_univ_eq_sum_range
      (fun i => ∑ j : Fin (N + 1),
        (star (toCMat Dmat *ᵥ toCVec (Ut i)) ⬝ᵥ
          (toCMat Dmat *ᵥ toCVec (Ut (j : ℕ)))).re *
          x ^ (i + (j : ℕ))) (N + 1)]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Fin.sum_univ_eq_sum_range
      (fun l => (star (toCMat Dmat *ᵥ toCVec (Ut i)) ⬝ᵥ
        (toCMat Dmat *ᵥ toCVec (Ut l))).re * x ^ (i + l)) (N + 1)]
  rw [hR]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro l hl
  congr 1
  have hcast : ((f i l : ℚ) : ℝ) =
      (∑ a : Fin m, ∑ b : Fin m,
        star (Ut i a) * ((Dmat.conjTranspose * Dmat) a b) * Ut l b).re := by
    rfl
  rw [hcast]
  exact toComplex_qform_mulVec Dmat (Ut i) (Ut l)

lemma c2_qPoly_eq_sqNorm (x : ℝ) :
    @polyEvalQ 12 (fun j : Fin 13 => c2qCoeff (j : ℕ)) x =
      sqNormVec (toCMat c2IntertwineDefect *ᵥ c2PolyVec x) := by
  have hP : c2PolyVec x =
      ∑ k : Fin (6 + 1), ((x : ℂ) ^ (k : ℕ)) • toCVec (c2Ut k) := rfl
  have hdist : toCMat c2IntertwineDefect *ᵥ c2PolyVec x =
      ∑ k : Fin (6 + 1),
        ((x : ℂ) ^ (k : ℕ)) •
          (toCMat c2IntertwineDefect *ᵥ toCVec (c2Ut (k : ℕ))) := by
    rw [hP]
    simp [Matrix.mulVec_sum, Matrix.mulVec_smul]
  rw [hdist]
  exact qPoly_eq_sqNorm_generic (m := 2) (N := 6) (D := 12) (by norm_num)
    c2IntertwineDefect c2Ut c2qCoeff (fun r => rfl) x

lemma c8_qPoly_eq_sqNorm (x : ℝ) :
    @polyEvalQ 20 (fun j : Fin 21 => c8qCoeff (j : ℕ)) x =
      sqNormVec (toCMat c8IntertwineDefect *ᵥ c8PolyVec x) := by
  have hP : c8PolyVec x =
      ∑ k : Fin (10 + 1), ((x : ℂ) ^ (k : ℕ)) • toCVec (c8Ut k) := rfl
  have hdist : toCMat c8IntertwineDefect *ᵥ c8PolyVec x =
      ∑ k : Fin (10 + 1),
        ((x : ℂ) ^ (k : ℕ)) •
          (toCMat c8IntertwineDefect *ᵥ toCVec (c8Ut (k : ℕ))) := by
    rw [hP]
    simp [Matrix.mulVec_sum, Matrix.mulVec_smul]
  rw [hdist]
  exact qPoly_eq_sqNorm_generic (m := 4) (N := 10) (D := 20) (by norm_num)
    c8IntertwineDefect c8Ut c8qCoeff (fun r => rfl) x

/-! ## Binomial re-expansion for the reverse path -/

def WOf {m : ℕ} (N : ℕ) (Ut : ℕ → Fin m → QI) (j : ℕ) : Fin m → QI :=
  ∑ k ∈ Finset.range (N + 1),
    if j ≤ k then q ((Nat.choose k j : ℚ) * (-1 : ℚ) ^ j) • Ut k else 0

lemma c2W_eq_WOf : c2W = WOf c2ChargeDeg c2Ut := by
  funext j a
  unfold c2W WOf
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro k _
  split_ifs <;> simp

lemma c8W_eq_WOf : c8W = WOf c8ChargeDeg c8Ut := by
  funext j a
  unfold c8W WOf
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro k _
  split_ifs <;> simp

lemma toCVec_zero {m : ℕ} : toCVec (0 : Fin m → QI) = (0 : Fin m → ℂ) := by
  funext i
  simp [toCVec]

lemma toCVec_WOf {m : ℕ} (N : ℕ) (Ut : ℕ → Fin m → QI) (j : ℕ) :
    toCVec (WOf N Ut j) =
      ∑ k ∈ Finset.range (N + 1),
        if j ≤ k then
          ((((Nat.choose k j : ℚ) * (-1 : ℚ) ^ j : ℚ) : ℂ)) • toCVec (Ut k)
        else 0 := by
  unfold WOf
  rw [toCVec_sum]
  apply Finset.sum_congr rfl
  intro k _
  split_ifs with h
  · rw [toCVec_smul, toComplex_q]
  · exact toCVec_zero

lemma sum_binomial_neg (k : ℕ) (x : ℂ) :
    (∑ j ∈ Finset.range (k + 1),
      (x ^ j) * ((((Nat.choose k j : ℚ) * (-1 : ℚ) ^ j : ℚ) : ℂ))) =
      (1 - x) ^ k := by
  have h := add_pow (-x) (1 : ℂ) k
  rw [show (1 - x : ℂ) = (-x + 1) by ring, h]
  apply Finset.sum_congr rfl
  intro j hj
  have hjlt : j < k + 1 := Finset.mem_range.mp hj
  rw [one_pow, mul_one, neg_pow]
  push_cast
  ring

lemma polyVec_comp_eq_W_generic {m : ℕ} (N : ℕ)
    (Ut : ℕ → Fin m → QI) (x : ℝ) :
    (∑ j : Fin (N + 1),
        ((x : ℂ) ^ (j : ℕ)) • toCVec (WOf N Ut (j : ℕ))) =
      ∑ k : Fin (N + 1),
        ((1 - (x : ℂ)) ^ (k : ℕ)) • toCVec (Ut (k : ℕ)) := by
  rw [Fin.sum_univ_eq_sum_range
    (fun j => ((x : ℂ) ^ j) • toCVec (WOf N Ut j)) (N + 1)]
  rw [Fin.sum_univ_eq_sum_range
    (fun k => ((1 - (x : ℂ)) ^ k) • toCVec (Ut k)) (N + 1)]
  have hL : (∑ j ∈ Finset.range (N + 1),
      ((x : ℂ) ^ j) • toCVec (WOf N Ut j)) =
      ∑ j ∈ Finset.range (N + 1), ∑ k ∈ Finset.range (N + 1),
        if j ≤ k then
          ((x : ℂ) ^ j) •
            (((((Nat.choose k j : ℚ) * (-1 : ℚ) ^ j : ℚ) : ℂ)) •
              toCVec (Ut k))
        else 0 := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [toCVec_WOf, smul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    split_ifs
    · rw [smul_smul]
    · simp
  rw [hL, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k hk
  have hklt : k < N + 1 := Finset.mem_range.mp hk
  have hinner : (∑ j ∈ Finset.range (N + 1),
      if j ≤ k then
        ((x : ℂ) ^ j) •
          (((((Nat.choose k j : ℚ) * (-1 : ℚ) ^ j : ℚ) : ℂ)) •
            toCVec (Ut k))
      else 0) =
      ((∑ j ∈ Finset.range (N + 1),
        if j ≤ k then
          (x : ℂ) ^ j * ((((Nat.choose k j : ℚ) * (-1 : ℚ) ^ j : ℚ) : ℂ))
        else 0) : ℂ) • toCVec (Ut k) := by
    rw [Finset.sum_smul]
    apply Finset.sum_congr rfl
    intro j hj
    split_ifs
    · rw [smul_smul]
    · simp
  rw [hinner]
  have hsum : (∑ j ∈ Finset.range (N + 1),
      if j ≤ k then
        (x : ℂ) ^ j * ((((Nat.choose k j : ℚ) * (-1 : ℚ) ^ j : ℚ) : ℂ))
      else 0) = (1 - (x : ℂ)) ^ k := by
    have hfilt : (Finset.range (N + 1)).filter (fun j => j ≤ k) =
        Finset.range (k + 1) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_range]
      constructor
      · intro h; omega
      · intro h; exact ⟨by omega, by omega⟩
    rw [← Finset.sum_filter]
    simp only [hfilt]
    exact sum_binomial_neg k (x : ℂ)
  rw [hsum]

/-! ## Transpose and bilinear-form bridges -/

lemma dot_mulVec_transpose {m n : ℕ}
    (A : Matrix (Fin n) (Fin m) ℂ) (a : Fin m → ℂ) (b : Fin n → ℂ) :
    (A *ᵥ a) ⬝ᵥ b = a ⬝ᵥ (A.transpose *ᵥ b) := by
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.sum_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  ring

lemma toComplex_hTerm_eq_dot {m : ℕ} (Kt : Mat m m) (w u : Fin m → QI) :
    BookProof.Phi4.MomRankTwo.toComplex
      (∑ a : Fin m, ∑ b : Fin m, w a * Kt a b * u b) =
    toCVec w ⬝ᵥ (toCMat Kt *ᵥ toCVec u) := by
  simp only [map_sum, map_mul, Matrix.mulVec, dotProduct, toCVec, toCMat,
    BookProof.Phi4.MomRankTwo.toCMat, Matrix.map_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

lemma c2Kt_toCMat :
    toCMat c2Kt =
      (toCMat c2V).transpose * (-toCMat c2IntertwineDefect) := by
  change BookProof.Phi4.MomRankTwo.toCMat (c2V.transpose * (-c2IntertwineDefect)) =
    (toCMat c2V).transpose * (-toCMat c2IntertwineDefect)
  have ht : BookProof.Phi4.MomRankTwo.toCMat c2V.transpose =
      (toCMat c2V).transpose := toCMat_transpose c2V
  rw [BookProof.Phi4.MomRankTwo.toCMat_mul,
    BookProof.Phi4.MomRankTwo.toCMat_neg, ht]
  rfl

lemma c8Kt_toCMat :
    toCMat c8Kt =
      (toCMat c8V).transpose * (-toCMat c8IntertwineDefect) := by
  change BookProof.Phi4.MomRankTwo.toCMat (c8V.transpose * (-c8IntertwineDefect)) =
    (toCMat c8V).transpose * (-toCMat c8IntertwineDefect)
  have ht : BookProof.Phi4.MomRankTwo.toCMat c8V.transpose =
      (toCMat c8V).transpose := toCMat_transpose c8V
  rw [BookProof.Phi4.MomRankTwo.toCMat_mul,
    BookProof.Phi4.MomRankTwo.toCMat_neg, ht]
  rfl

lemma sum_smul_dot_left {m N : ℕ} (A : Fin (N + 1) → Fin m → ℂ) (x : ℝ)
    (v : Fin m → ℂ) :
    (∑ k : Fin (N + 1), ((x : ℂ) ^ (k : ℕ)) • A k) ⬝ᵥ v =
      ∑ k : Fin (N + 1),
        ((x : ℂ) ^ (k : ℕ)) * (A k ⬝ᵥ v) := by
  simp only [dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

lemma pair_complex_poly {N D : ℕ} (hD : 2 * N ≤ D)
    (g : ℕ → ℕ → ℂ) (x : ℝ) :
    (∑ r ∈ Finset.range (2 * N + 1),
      (∑ i ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (N + 1),
        if i + j = r then g i j else 0) * (x : ℂ) ^ r) =
      ∑ i ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (N + 1),
        g i j * (x : ℂ) ^ (i + j) := by
  have hL : (∑ r ∈ Finset.range (2 * N + 1),
      (∑ i ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (N + 1),
        if i + j = r then g i j else 0) * (x : ℂ) ^ r) =
      ∑ r ∈ Finset.range (2 * N + 1),
        ∑ i ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (N + 1),
          if i + j = r then g i j * (x : ℂ) ^ r else 0 := by
    apply Finset.sum_congr rfl
    intro r hr
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j hj
    split_ifs <;> simp
  rw [hL, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  have hiN : i < N + 1 := Finset.mem_range.mp hi
  have hjN : j < N + 1 := Finset.mem_range.mp hj
  rw [Finset.sum_eq_single (i + j)]
  · simp
  · intro r hr hne
    have hne' : i + j ≠ r := fun h => hne h.symm
    simp [hne']
  · intro hnot
    exfalso
    apply hnot
    exact Finset.mem_range.mpr (by omega)

lemma hPoly_eval_pair_generic {m N D : ℕ} (hD : 2 * N ≤ D)
    (Kt : Mat m m) (Ut W : ℕ → Fin m → QI) (hQ : ℕ → QI)
    (hQdef : ∀ r : ℕ, hQ r =
      ∑ i ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (N + 1),
        if i + j = r then
          ∑ a : Fin m, ∑ b : Fin m, W i a * Kt a b * Ut j b
        else 0)
    (x : ℝ) :
    (∑ r ∈ Finset.range (2 * N + 1),
      BookProof.Phi4.MomRankTwo.toComplex (hQ r) * (x : ℂ) ^ r) =
      ∑ i ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (N + 1),
        (toCVec (W i) ⬝ᵥ (toCMat Kt *ᵥ toCVec (Ut j))) *
          (x : ℂ) ^ (i + j) := by
  let g : ℕ → ℕ → ℂ := fun i j =>
    toCVec (W i) ⬝ᵥ (toCMat Kt *ᵥ toCVec (Ut j))
  have hcoeff : ∀ r : ℕ,
      BookProof.Phi4.MomRankTwo.toComplex (hQ r) =
        ∑ i ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (N + 1),
          if i + j = r then g i j else 0 := by
    intro r
    rw [hQdef r]
    simp only [map_sum]
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    split_ifs with h
    · exact toComplex_hTerm_eq_dot Kt (W i) (Ut j)
    · simp
  calc
    (∑ r ∈ Finset.range (2 * N + 1),
        BookProof.Phi4.MomRankTwo.toComplex (hQ r) * (x : ℂ) ^ r)
        = ∑ r ∈ Finset.range (2 * N + 1),
          (∑ i ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (N + 1),
            if i + j = r then g i j else 0) * (x : ℂ) ^ r := by
            apply Finset.sum_congr rfl
            intro r hr
            rw [hcoeff r]
    _ = ∑ i ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (N + 1),
          g i j * (x : ℂ) ^ (i + j) := pair_complex_poly hD g x

noncomputable def c2HPoly (x : ℝ) : ℂ :=
  ∑ r ∈ Finset.range (2 * c2ChargeDeg + 1),
    BookProof.Phi4.MomRankTwo.toComplex (c2hQ r) * (x : ℂ) ^ r

noncomputable def c8HPoly (x : ℝ) : ℂ :=
  ∑ r ∈ Finset.range (2 * c8ChargeDeg + 1),
    BookProof.Phi4.MomRankTwo.toComplex (c8hQ r) * (x : ℂ) ^ r

lemma c2_polyVec_one_sub_eq_W (x : ℝ) :
    c2PolyVec (1 - x) =
      ∑ j : Fin (6 + 1), ((x : ℂ) ^ (j : ℕ)) • toCVec (c2W (j : ℕ)) := by
  unfold c2PolyVec
  have hcast : (∑ k : Fin (6 + 1),
      (((1 - x : ℝ) : ℂ) ^ (k : ℕ)) • toCVec (c2Ut (k : ℕ))) =
      ∑ k : Fin (6 + 1),
        ((1 - (x : ℂ)) ^ (k : ℕ)) • toCVec (c2Ut (k : ℕ)) := by
    apply Finset.sum_congr rfl
    intro k hk
    congr 1
    push_cast
    ring
  rw [hcast]
  rw [(polyVec_comp_eq_W_generic (m := 2) (N := 6) c2Ut x).symm]
  rw [c2W_eq_WOf]

lemma c8_polyVec_one_sub_eq_W (x : ℝ) :
    c8PolyVec (1 - x) =
      ∑ j : Fin (10 + 1), ((x : ℂ) ^ (j : ℕ)) • toCVec (c8W (j : ℕ)) := by
  unfold c8PolyVec
  have hcast : (∑ k : Fin (10 + 1),
      (((1 - x : ℝ) : ℂ) ^ (k : ℕ)) • toCVec (c8Ut (k : ℕ))) =
      ∑ k : Fin (10 + 1),
        ((1 - (x : ℂ)) ^ (k : ℕ)) • toCVec (c8Ut (k : ℕ)) := by
    apply Finset.sum_congr rfl
    intro k hk
    congr 1
    push_cast
    ring
  rw [hcast]
  rw [(polyVec_comp_eq_W_generic (m := 4) (N := 10) c8Ut x).symm]
  rw [c8W_eq_WOf]

lemma c2HPoly_eq_W_dot (x : ℝ) :
    c2HPoly x =
      ∑ i : Fin (6 + 1), ∑ j : Fin (6 + 1),
        (toCVec (c2W (i : ℕ)) ⬝ᵥ
          (toCMat c2Kt *ᵥ toCVec (c2Ut (j : ℕ)))) *
          (x : ℂ) ^ ((i : ℕ) + (j : ℕ)) := by
  unfold c2HPoly
  rw [hPoly_eval_pair_generic (m := 2) (N := 6) (D := 12) (by norm_num)
    c2Kt c2Ut c2W c2hQ (fun r => rfl) x]
  rw [← Fin.sum_univ_eq_sum_range
    (fun i => ∑ j ∈ Finset.range (6 + 1),
      (toCVec (c2W i) ⬝ᵥ (toCMat c2Kt *ᵥ toCVec (c2Ut j))) *
        (x : ℂ) ^ (i + j)) (6 + 1)]
  apply Finset.sum_congr rfl
  intro i hi
  rw [← Fin.sum_univ_eq_sum_range
    (fun j => (toCVec (c2W i) ⬝ᵥ (toCMat c2Kt *ᵥ toCVec (c2Ut j))) *
      (x : ℂ) ^ (i + j)) (6 + 1)]

lemma c8HPoly_eq_W_dot (x : ℝ) :
    c8HPoly x =
      ∑ i : Fin (10 + 1), ∑ j : Fin (10 + 1),
        (toCVec (c8W (i : ℕ)) ⬝ᵥ
          (toCMat c8Kt *ᵥ toCVec (c8Ut (j : ℕ)))) *
          (x : ℂ) ^ ((i : ℕ) + (j : ℕ)) := by
  unfold c8HPoly
  rw [hPoly_eval_pair_generic (m := 4) (N := 10) (D := 20) (by norm_num)
    c8Kt c8Ut c8W c8hQ (fun r => rfl) x]
  rw [← Fin.sum_univ_eq_sum_range
    (fun i => ∑ j ∈ Finset.range (10 + 1),
      (toCVec (c8W i) ⬝ᵥ (toCMat c8Kt *ᵥ toCVec (c8Ut j))) *
        (x : ℂ) ^ (i + j)) (10 + 1)]
  apply Finset.sum_congr rfl
  intro i hi
  rw [← Fin.sum_univ_eq_sum_range
    (fun j => (toCVec (c8W i) ⬝ᵥ (toCMat c8Kt *ᵥ toCVec (c8Ut j))) *
      (x : ℂ) ^ (i + j)) (10 + 1)]

lemma c2_main_poly_eq_HPoly (x : ℝ) :
    (toCMat c2V *ᵥ c2PolyVec (1 - x)) ⬝ᵥ
      ((-toCMat c2IntertwineDefect) *ᵥ c2PolyVec x) = c2HPoly x := by
  rw [dot_mulVec_transpose (toCMat c2V) (c2PolyVec (1 - x))
    ((-toCMat c2IntertwineDefect) *ᵥ c2PolyVec x)]
  rw [Matrix.mulVec_mulVec, ← c2Kt_toCMat]
  rw [c2_polyVec_one_sub_eq_W x]
  rw [sum_smul_dot_left (fun j : Fin (6 + 1) => toCVec (c2W (j : ℕ))) x
    (toCMat c2Kt *ᵥ c2PolyVec x)]
  have hdot : ∀ j : Fin (6 + 1),
      toCVec (c2W (j : ℕ)) ⬝ᵥ (toCMat c2Kt *ᵥ c2PolyVec x) =
        ∑ k : Fin (6 + 1),
          ((x : ℂ) ^ (k : ℕ)) *
            (toCVec (c2W (j : ℕ)) ⬝ᵥ
              (toCMat c2Kt *ᵥ toCVec (c2Ut (k : ℕ)))) := by
    intro j
    unfold c2PolyVec
    rw [show toCMat c2Kt *ᵥ
          (∑ k : Fin (6 + 1), ((x : ℂ) ^ (k : ℕ)) • toCVec (c2Ut (k : ℕ))) =
        ∑ k : Fin (6 + 1),
          ((x : ℂ) ^ (k : ℕ)) •
            (toCMat c2Kt *ᵥ toCVec (c2Ut (k : ℕ))) by
      simp [Matrix.mulVec_sum, Matrix.mulVec_smul]]
    rw [dot_sum_smul]
  simp_rw [hdot]
  rw [c2HPoly_eq_W_dot x]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [pow_add]
  ring

lemma c8_main_poly_eq_HPoly (x : ℝ) :
    (toCMat c8V *ᵥ c8PolyVec (1 - x)) ⬝ᵥ
      ((-toCMat c8IntertwineDefect) *ᵥ c8PolyVec x) = c8HPoly x := by
  rw [dot_mulVec_transpose (toCMat c8V) (c8PolyVec (1 - x))
    ((-toCMat c8IntertwineDefect) *ᵥ c8PolyVec x)]
  rw [Matrix.mulVec_mulVec, ← c8Kt_toCMat]
  rw [c8_polyVec_one_sub_eq_W x]
  rw [sum_smul_dot_left (fun j : Fin (10 + 1) => toCVec (c8W (j : ℕ))) x
    (toCMat c8Kt *ᵥ c8PolyVec x)]
  have hdot : ∀ j : Fin (10 + 1),
      toCVec (c8W (j : ℕ)) ⬝ᵥ (toCMat c8Kt *ᵥ c8PolyVec x) =
        ∑ k : Fin (10 + 1),
          ((x : ℂ) ^ (k : ℕ)) *
            (toCVec (c8W (j : ℕ)) ⬝ᵥ
              (toCMat c8Kt *ᵥ toCVec (c8Ut (k : ℕ)))) := by
    intro j
    unfold c8PolyVec
    rw [show toCMat c8Kt *ᵥ
          (∑ k : Fin (10 + 1), ((x : ℂ) ^ (k : ℕ)) • toCVec (c8Ut (k : ℕ))) =
        ∑ k : Fin (10 + 1),
          ((x : ℂ) ^ (k : ℕ)) •
            (toCMat c8Kt *ᵥ toCVec (c8Ut (k : ℕ))) by
      simp [Matrix.mulVec_sum, Matrix.mulVec_smul]]
    rw [dot_sum_smul]
  simp_rw [hdot]
  rw [c8HPoly_eq_W_dot x]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [pow_add]
  ring

lemma norm_sq_eq_re_star_mul (z : ℂ) : ‖z‖ ^ 2 = (star z * z).re := by
  rw [Complex.star_def, mul_comm, Complex.mul_conj']
  rw [← Complex.ofReal_pow, Complex.ofReal_re]

lemma term_re_toComplex (u v : QI) (x : ℝ) (i j : ℕ) :
    ((BookProof.Phi4.MomRankTwo.toComplex (star u) * (x : ℂ) ^ i) *
      (BookProof.Phi4.MomRankTwo.toComplex v * (x : ℂ) ^ j)).re =
    ((star u * v).re : ℝ) * x ^ (i + j) := by
  have hprod : BookProof.Phi4.MomRankTwo.toComplex (star u) *
      BookProof.Phi4.MomRankTwo.toComplex v =
      BookProof.Phi4.MomRankTwo.toComplex (star u * v) := by rw [map_mul]
  have hre : ((BookProof.Phi4.MomRankTwo.toComplex (star u * v)).re) =
      ((star u * v).re : ℝ) := toComplex_re (star u * v)
  calc
    ((BookProof.Phi4.MomRankTwo.toComplex (star u) * (x : ℂ) ^ i) *
        (BookProof.Phi4.MomRankTwo.toComplex v * (x : ℂ) ^ j)).re
        = ((BookProof.Phi4.MomRankTwo.toComplex (star u) *
            BookProof.Phi4.MomRankTwo.toComplex v) *
              ((x : ℂ) ^ i * (x : ℂ) ^ j)).re := by
            congr 1
            ring
    _ = (((x : ℂ) ^ (i + j)) *
          BookProof.Phi4.MomRankTwo.toComplex (star u * v)).re := by
            rw [pow_add, hprod]
            congr 1
            ring
    _ = x ^ (i + j) *
          (BookProof.Phi4.MomRankTwo.toComplex (star u * v)).re :=
            re_real_pow_mul x (i + j) _
    _ = ((star u * v).re : ℝ) * x ^ (i + j) := by
            rw [hre]
            ring

lemma h2Poly_eq_normSq_generic {M D : ℕ} (hD : 2 * M ≤ D)
    (h : ℕ → QI) (coeff : ℕ → ℚ)
    (hcoeff : ∀ r : ℕ, coeff r =
      ∑ i ∈ Finset.range (M + 1), ∑ j ∈ Finset.range (M + 1),
        if i + j = r then (star (h i) * h j).re else 0)
    (x : ℝ) :
    @polyEvalQ D (fun j : Fin (D + 1) => coeff (j : ℕ)) x =
      ‖∑ r : Fin (M + 1),
        BookProof.Phi4.MomRankTwo.toComplex (h (r : ℕ)) *
          (x : ℂ) ^ (r : ℕ)‖ ^ 2 := by
  let f : ℕ → ℕ → ℚ := fun i j => (star (h i) * h j).re
  have hL : @polyEvalQ D (fun j : Fin (D + 1) => coeff (j : ℕ)) x =
      @polyEvalQ D (fun j : Fin (D + 1) =>
        ∑ i ∈ Finset.range (M + 1), ∑ l ∈ Finset.range (M + 1),
          if i + l = (j : ℕ) then f i l else 0) x := by
    congr 1
    funext j
    exact hcoeff (j : ℕ)
  rw [hL, polyEvalQ_pair_coeff hD f x]
  have hrange : (∑ i ∈ Finset.range (M + 1), ∑ l ∈ Finset.range (M + 1),
      (f i l : ℝ) * x ^ (i + l)) =
      ∑ i : Fin (M + 1), ∑ j : Fin (M + 1),
        ((star (h (i : ℕ)) * h (j : ℕ)).re : ℝ) *
          x ^ ((i : ℕ) + (j : ℕ)) := by
    rw [← Fin.sum_univ_eq_sum_range
      (fun i => ∑ l ∈ Finset.range (M + 1),
        (f i l : ℝ) * x ^ (i + l)) (M + 1)]
    apply Finset.sum_congr rfl
    intro i hi
    rw [← Fin.sum_univ_eq_sum_range
      (fun j => (f (i : ℕ) j : ℝ) * x ^ ((i : ℕ) + j)) (M + 1)]
  rw [hrange, norm_sq_eq_re_star_mul]
  let a : Fin (M + 1) → ℂ := fun r =>
    BookProof.Phi4.MomRankTwo.toComplex (h (r : ℕ)) * (x : ℂ) ^ (r : ℕ)
  have hstar : star (∑ r : Fin (M + 1), a r) =
      ∑ r : Fin (M + 1),
        BookProof.Phi4.MomRankTwo.toComplex (star (h (r : ℕ))) *
          (x : ℂ) ^ (r : ℕ) := by
    simp only [star_sum, a, StarMul.star_mul]
    apply Finset.sum_congr rfl
    intro r hr
    rw [← BookProof.Phi4.MomRankTwo.toComplex_star, star_real_pow, mul_comm]
  change (∑ i : Fin (M + 1), ∑ j : Fin (M + 1),
      ((star (h (i : ℕ)) * h (j : ℕ)).re : ℝ) *
        x ^ ((i : ℕ) + (j : ℕ))) =
    (star (∑ r : Fin (M + 1), a r) *
      ∑ r : Fin (M + 1), a r).re
  rw [hstar, Finset.sum_mul_sum]
  rw [Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Complex.re_sum]
  apply Finset.sum_congr rfl
  intro j hj
  simp only [a]
  exact (term_re_toComplex (h (i : ℕ)) (h (j : ℕ)) x (i : ℕ) (j : ℕ)).symm

lemma c2_diffH_eval (x : ℝ) :
    @polyEvalQ 24 c2DiffH x =
      (polyEval4 c2Mh x) ^ 2 -
        @polyEvalQ 24 (fun j : Fin 25 => c2h2Coeff (j : ℕ)) x := by
  have h : c2DiffH = fun j : Fin 25 =>
      sqCoeff4 c2Mh (j : ℕ) - c2h2Coeff (j : ℕ) := rfl
  rw [h, polyEvalQ_sub, polyEvalQ_sqCoeff4 (D := 24) (by norm_num)]

lemma c8_diffH_eval (x : ℝ) :
    @polyEvalQ 40 c8DiffH x =
      (polyEval4 c8Mh x) ^ 2 -
        @polyEvalQ 40 (fun j : Fin 41 => c8h2Coeff (j : ℕ)) x := by
  have h : c8DiffH = fun j : Fin 41 =>
      sqCoeff4 c8Mh (j : ℕ) - c8h2Coeff (j : ℕ) := rfl
  rw [h, polyEvalQ_sub, polyEvalQ_sqCoeff4 (D := 40) (by norm_num)]

lemma c2_h2Poly_eq_normSq (x : ℝ) :
    @polyEvalQ 24 (fun j : Fin 25 => c2h2Coeff (j : ℕ)) x =
      ‖c2HPoly x‖ ^ 2 := by
  have hgen := h2Poly_eq_normSq_generic (M := 12) (D := 24) (by norm_num)
    c2hQ c2h2Coeff (fun r => rfl) x
  have hpoly : c2HPoly x =
      ∑ r : Fin (2 * c2ChargeDeg + 1),
        BookProof.Phi4.MomRankTwo.toComplex (c2hQ (r : ℕ)) *
          (x : ℂ) ^ (r : ℕ) := by
    unfold c2HPoly
    rw [← Fin.sum_univ_eq_sum_range
      (fun r => BookProof.Phi4.MomRankTwo.toComplex (c2hQ r) *
        (x : ℂ) ^ r) (2 * c2ChargeDeg + 1)]
  rw [hgen]
  exact congrArg (fun z : ℂ => ‖z‖ ^ 2) hpoly.symm

lemma c8_h2Poly_eq_normSq (x : ℝ) :
    @polyEvalQ 40 (fun j : Fin 41 => c8h2Coeff (j : ℕ)) x =
      ‖c8HPoly x‖ ^ 2 := by
  have hgen := h2Poly_eq_normSq_generic (M := 20) (D := 40) (by norm_num)
    c8hQ c8h2Coeff (fun r => rfl) x
  have hpoly : c8HPoly x =
      ∑ r : Fin (2 * c8ChargeDeg + 1),
        BookProof.Phi4.MomRankTwo.toComplex (c8hQ (r : ℕ)) *
          (x : ℂ) ^ (r : ℕ) := by
    unfold c8HPoly
    rw [← Fin.sum_univ_eq_sum_range
      (fun r => BookProof.Phi4.MomRankTwo.toComplex (c8hQ r) *
        (x : ℂ) ^ r) (2 * c8ChargeDeg + 1)]
  rw [hgen]
  exact congrArg (fun z : ℂ => ‖z‖ ^ 2) hpoly.symm

lemma c2_h2_le_Mh_sq {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ‖c2HPoly x‖ ^ 2 ≤ (polyEval4 c2Mh x) ^ 2 := by
  have h := poly_nonneg_of_bernstein (D := 24) c2DiffH
    c2_diffH_bernstein_nonneg hx0 hx1
  rw [c2_diffH_eval] at h
  rw [c2_h2Poly_eq_normSq] at h
  linarith

lemma c8_h2_le_Mh_sq {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ‖c8HPoly x‖ ^ 2 ≤ (polyEval4 c8Mh x) ^ 2 := by
  have h := poly_nonneg_of_bernstein (D := 40) c8DiffH
    c8_diffH_bernstein_nonneg hx0 hx1
  rw [c8_diffH_eval] at h
  rw [c8_h2Poly_eq_normSq] at h
  linarith

lemma c2_norm_HPoly_le_Mh {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ‖c2HPoly x‖ ≤ polyEval4 c2Mh x :=
  (sq_le_sq₀ (norm_nonneg _) (c2_Mh_nonneg hx0 hx1)).mp
    (c2_h2_le_Mh_sq hx0 hx1)

lemma c8_norm_HPoly_le_Mh {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ‖c8HPoly x‖ ≤ polyEval4 c8Mh x :=
  (sq_le_sq₀ (norm_nonneg _) (c8_Mh_nonneg hx0 hx1)).mp
    (c8_h2_le_Mh_sq hx0 hx1)

lemma c2_fullD_sq_le_Mr_sq {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ‖c2FullCLM (toCMat c2IntertwineDefect *ᵥ c2PolyVec x)‖ ^ 2 ≤
      (polyEval4 c2Mr x) ^ 2 := by
  rw [c2FullCLM]
  rw [hermiteSpanCLM_norm_sq c2FullOcc_injective]
  change sqNormVec (toCMat c2IntertwineDefect *ᵥ c2PolyVec x) ≤
    (polyEval4 c2Mr x) ^ 2
  rw [← c2_qPoly_eq_sqNorm x]
  exact c2_Mr_sq_ge_q hx0 hx1

lemma c8_fullD_sq_le_Mr_sq {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ‖c8FullCLM (toCMat c8IntertwineDefect *ᵥ c8PolyVec x)‖ ^ 2 ≤
      (polyEval4 c8Mr x) ^ 2 := by
  rw [c8FullCLM]
  rw [hermiteSpanCLM_norm_sq c8FullOcc_injective]
  change sqNormVec (toCMat c8IntertwineDefect *ᵥ c8PolyVec x) ≤
    (polyEval4 c8Mr x) ^ 2
  rw [← c8_qPoly_eq_sqNorm x]
  exact c8_Mr_sq_ge_q hx0 hx1

lemma c2_fullD_norm_le_Mr {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ‖c2FullCLM (toCMat c2IntertwineDefect *ᵥ c2PolyVec x)‖ ≤
      polyEval4 c2Mr x :=
  (sq_le_sq₀ (norm_nonneg _) (c2_Mr_nonneg hx0 hx1)).mp
    (c2_fullD_sq_le_Mr_sq hx0 hx1)

lemma c8_fullD_norm_le_Mr {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ‖c8FullCLM (toCMat c8IntertwineDefect *ᵥ c8PolyVec x)‖ ≤
      polyEval4 c8Mr x :=
  (sq_le_sq₀ (norm_nonneg _) (c8_Mr_nonneg hx0 hx1)).mp
    (c8_fullD_sq_le_Mr_sq hx0 hx1)

end BookProof.Phi4.LiveMatrix
