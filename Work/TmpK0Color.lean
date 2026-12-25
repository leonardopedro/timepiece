import BookProof.Qym.ChapterYangMillsK0ExcitationGap

open Matrix MvPolynomial
open scoped BigOperators

noncomputable section

namespace BookProof.YangMillsK0ExcitationGap

open BookProof.QuadraticRotation
open BookProof.BookBrstYangMills
open BookProof.YangMillsHermite
open BookProof.HermiteProductCore
open BookProof.Phi4
open BookProof.YangMillsNonAbelianEsa
open BookProof.YangMillsSpectralPvm
open BookProof.SecondQuantizationFriedrichs
open BookProof.YangMillsSUNSymmetry

/-- The `3 Nc × 3 Nc` orthogonal colour-rotation matrix on `ℝ^{3 Nc}_A`:
`adFlow G d t` on each spatial colour multiplet `A_{j,·}`. -/
def ymK0ColorMat {Nc : ℕ} (G : GaugeAlgebra Nc) (d : Fin Nc) (t : ℝ) :
    Matrix (Fin (3 * Nc)) (Fin (3 * Nc)) ℝ :=
  fun m n =>
    let p := finProdFinEquiv.symm m
    let q := finProdFinEquiv.symm n
    if p.1 = q.1 then adFlow G d t p.2 q.2 else 0

@[simp] theorem ymK0ColorMat_coord {Nc : ℕ} (G : GaugeAlgebra Nc) (d : Fin Nc) (t : ℝ)
    (j l : Fin 3) (a b : Fin Nc) :
    ymK0ColorMat G d t (ymK0Coord Nc j a) (ymK0Coord Nc l b) =
      if j = l then adFlow G d t a b else 0 := by
  simp [ymK0ColorMat, ymK0Coord]

@[simp] theorem ymK0ColorMat_zero {Nc : ℕ} (G : GaugeAlgebra Nc) (d : Fin Nc) :
    ymK0ColorMat G d 0 = 1 := by
  ext m n
  let p := finProdFinEquiv.symm m
  let q := finProdFinEquiv.symm n
  have hm : m = ymK0Coord Nc p.1 p.2 := by
    simpa [ymK0Coord, p] using (Equiv.apply_symm_apply finProdFinEquiv m).symm
  have hn : n = ymK0Coord Nc q.1 q.2 := by
    simpa [ymK0Coord, q] using (Equiv.apply_symm_apply finProdFinEquiv n).symm
  rw [hm, hn, ymK0ColorMat_coord, Matrix.one_apply]
  simp only [adFlow_zero, Matrix.one_apply]
  by_cases h : p.1 = q.1
  · rw [if_pos h]
    by_cases h2 : p.2 = q.2
    · rw [if_pos h2, if_pos]
      unfold ymK0Coord
      rw [h, h2]
    · rw [if_neg h2, if_neg]
      intro he
      unfold ymK0Coord at he
      exact h2 (Prod.ext_iff.mp (finProdFinEquiv.injective he)).2
  · rw [if_neg h, if_neg]
    intro he
    unfold ymK0Coord at he
    exact h (Prod.ext_iff.mp (finProdFinEquiv.injective he)).1

theorem ymK0ColorMat_add {Nc : ℕ} (G : GaugeAlgebra Nc) (d : Fin Nc) (s t : ℝ) :
    ymK0ColorMat G d s * ymK0ColorMat G d t = ymK0ColorMat G d (s + t) := by
  ext m n
  let p := finProdFinEquiv.symm m
  let q := finProdFinEquiv.symm n
  have hm : m = ymK0Coord Nc p.1 p.2 := by
    simpa [ymK0Coord, p] using (Equiv.apply_symm_apply finProdFinEquiv m).symm
  have hn : n = ymK0Coord Nc q.1 q.2 := by
    simpa [ymK0Coord, q] using (Equiv.apply_symm_apply finProdFinEquiv n).symm
  rw [hm, hn, Matrix.mul_apply]
  rw [← Equiv.sum_comp (finProdFinEquiv (m := 3) (n := Nc))]
  rw [Fintype.sum_prod_type]
  change (∑ l : Fin 3, ∑ b : Fin Nc,
      ymK0ColorMat G d s (ymK0Coord Nc p.1 p.2) (ymK0Coord Nc l b) *
        ymK0ColorMat G d t (ymK0Coord Nc l b) (ymK0Coord Nc q.1 q.2)) =
    ymK0ColorMat G d (s + t) (ymK0Coord Nc p.1 p.2) (ymK0Coord Nc q.1 q.2)
  simp only [ymK0ColorMat_coord]
  by_cases h12 : p.1 = q.1
  · have hmain : (∑ l : Fin 3, ∑ b : Fin Nc,
        (if p.1 = l then adFlow G d s p.2 b else 0) *
          (if l = q.1 then adFlow G d t b q.2 else 0)) =
        adFlow G d (s + t) p.2 q.2 := by
      calc
        (∑ l : Fin 3, ∑ b : Fin Nc,
            (if p.1 = l then adFlow G d s p.2 b else 0) *
              (if l = q.1 then adFlow G d t b q.2 else 0))
            = ∑ b : Fin Nc, (if p.1 = p.1 then adFlow G d s p.2 b else 0) *
                (if p.1 = q.1 then adFlow G d t b q.2 else 0) := by
              refine Finset.sum_eq_single p.1 ?_ ?_
              · intro l _ hl
                refine Finset.sum_eq_zero fun b _ => ?_
                rw [if_neg (Ne.symm hl), zero_mul]
              · intro hmem; exact absurd (Finset.mem_univ _) hmem
        _ = adFlow G d (s + t) p.2 q.2 := by
              simp [h12]
              simpa [Matrix.mul_apply] using congrFun (congrFun (adFlow_add G d s t) p.2) q.2
    rw [if_pos h12, hmain]
  · rw [if_neg h12]
    refine Finset.sum_eq_zero fun l _ => ?_
    by_cases hl : p.1 = l
    · have hlq : l ≠ q.1 := fun h => h12 (hl.trans h)
      refine Finset.sum_eq_zero fun b _ => ?_
      rw [if_pos hl, if_neg hlq, mul_zero]
    · refine Finset.sum_eq_zero fun b _ => ?_
      rw [if_neg hl, zero_mul]

theorem ymK0ColorMat_transpose {Nc : ℕ} (G : GaugeAlgebra Nc) (d : Fin Nc) (t : ℝ) :
    Matrix.transpose (ymK0ColorMat G d t) = ymK0ColorMat G d (-t) := by
  have had_inv : Matrix.transpose (adFlow G d t) = adFlow G d (-t) := by
    calc Matrix.transpose (adFlow G d t)
        = Matrix.transpose (adFlow G d t) * (adFlow G d t * adFlow G d (-t)) := by
            rw [adFlow_add, add_neg_cancel, adFlow_zero, mul_one]
      _ = (Matrix.transpose (adFlow G d t) * adFlow G d t) * adFlow G d (-t) :=
            (Matrix.mul_assoc _ _ _).symm
      _ = adFlow G d (-t) := by rw [adFlow_transpose_mul, one_mul]
  ext m n
  let p := finProdFinEquiv.symm m
  let q := finProdFinEquiv.symm n
  have hm : m = ymK0Coord Nc p.1 p.2 := by
    simpa [ymK0Coord, p] using (Equiv.apply_symm_apply finProdFinEquiv m).symm
  have hn : n = ymK0Coord Nc q.1 q.2 := by
    simpa [ymK0Coord, q] using (Equiv.apply_symm_apply finProdFinEquiv n).symm
  rw [Matrix.transpose_apply, hm, hn]
  simp only [ymK0ColorMat_coord]
  by_cases h : q.1 = p.1
  · rw [if_pos h, if_pos h.symm]
    simpa [Matrix.transpose_apply] using
      congrFun (congrFun had_inv p.2) q.2
  · rw [if_neg h, if_neg (Ne.symm h)]

theorem ymK0ColorMat_transpose_mul {Nc : ℕ} (G : GaugeAlgebra Nc) (d : Fin Nc) (t : ℝ) :
    Matrix.transpose (ymK0ColorMat G d t) * ymK0ColorMat G d t = 1 := by
  rw [ymK0ColorMat_transpose, ymK0ColorMat_add, neg_add_cancel, ymK0ColorMat_zero]

theorem ymK0ColorMat_mul_transpose {Nc : ℕ} (G : GaugeAlgebra Nc) (d : Fin Nc) (t : ℝ) :
    ymK0ColorMat G d t * Matrix.transpose (ymK0ColorMat G d t) = 1 := by
  rw [ymK0ColorMat_transpose, ymK0ColorMat_add, add_neg_cancel, ymK0ColorMat_zero]

theorem rotPoly_ymK0Color_X {Nc : ℕ} (G : GaugeAlgebra Nc) (d : Fin Nc) (t : ℝ)
    (j : Fin 3) (a : Fin Nc) :
    rotPoly (ymK0ColorMat G d t) (X (ymK0Coord Nc j a) : MvPolynomial (Fin (3 * Nc)) ℂ) =
      ∑ b : Fin Nc, ((adFlow G d t b a : ℝ) : ℂ) • X (ymK0Coord Nc j b) := by
  rw [rotPoly_X, ← Equiv.sum_comp (finProdFinEquiv (m := 3) (n := Nc))]
  rw [Fintype.sum_prod_type]
  change (∑ l : Fin 3, ∑ b : Fin Nc,
      C ((ymK0ColorMat G d t (ymK0Coord Nc l b) (ymK0Coord Nc j a) : ℝ) : ℂ) *
        X (ymK0Coord Nc l b)) = _
  simp only [ymK0ColorMat_coord]
  rw [Finset.sum_eq_single j]
  · refine Finset.sum_congr rfl fun b _ => ?_
    rw [if_pos rfl, smul_eq_C_mul]
  · intro l _ hl
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [if_neg hl]
    simp
  · intro hmem; exact absurd (Finset.mem_univ _) hmem


private theorem rotPoly_ymK0Color_commForm {Nc : ℕ} (G : GaugeAlgebra Nc) (g : ℝ)
    (d : Fin Nc) (t : ℝ) (i : Fin 3) (a : Fin Nc) :
    rotPoly (ymK0ColorMat G d t) (ymK0CommForm Nc g G.f i a) =
      ∑ a' : Fin Nc, ((adFlow G d t a' a : ℝ) : ℂ) •
        ymK0CommForm Nc g G.f i a' := by
  have hinner : ∀ j l : Fin 3,
      rotPoly (ymK0ColorMat G d t) (∑ b : Fin Nc, ∑ c : Fin Nc, ((G.f a b c : ℝ) : ℂ) •
          ((X (ymK0Coord Nc j b) : MvPolynomial (Fin (3 * Nc)) ℂ) *
            X (ymK0Coord Nc l c))) =
        ∑ a' : Fin Nc, ((adFlow G d t a' a : ℝ) : ℂ) •
          (∑ b' : Fin Nc, ∑ c' : Fin Nc, ((G.f a' b' c' : ℝ) : ℂ) •
            ((X (ymK0Coord Nc j b') : MvPolynomial (Fin (3 * Nc)) ℂ) *
              X (ymK0Coord Nc l c'))) := by
    intro j l
    simp only [map_sum, map_smul, map_mul, rotPoly_ymK0Color_X]
    have hprod : ∀ b c : Fin Nc, ((G.f a b c : ℝ) : ℂ) •
        ((∑ b' : Fin Nc, ((adFlow G d t b' b : ℝ) : ℂ) •
            (X (ymK0Coord Nc j b') : MvPolynomial (Fin (3 * Nc)) ℂ)) *
          (∑ c' : Fin Nc, ((adFlow G d t c' c : ℝ) : ℂ) •
            (X (ymK0Coord Nc l c') : MvPolynomial (Fin (3 * Nc)) ℂ))) =
        ∑ b' : Fin Nc, ∑ c' : Fin Nc,
          ((G.f a b c * adFlow G d t b' b * adFlow G d t c' c : ℝ) : ℂ) •
          ((X (ymK0Coord Nc j b') : MvPolynomial (Fin (3 * Nc)) ℂ) *
            X (ymK0Coord Nc l c')) := by
      intro b c
      rw [Finset.sum_mul, Finset.smul_sum]
      refine Finset.sum_congr rfl fun b' _ => ?_
      rw [Finset.mul_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun c' _ => ?_
      rw [smul_mul_assoc, mul_smul_comm, smul_smul, smul_smul]
      exact congrArg (fun z : ℂ =>
        z • ((X (ymK0Coord Nc j b') : MvPolynomial (Fin (3 * Nc)) ℂ) *
          X (ymK0Coord Nc l c'))) (by push_cast; ring)
    simp_rw [hprod]
    have hswap1 : ∀ b : Fin Nc, (∑ c : Fin Nc, ∑ b' : Fin Nc, ∑ c' : Fin Nc,
          ((G.f a b c * adFlow G d t b' b * adFlow G d t c' c : ℝ) : ℂ) •
            ((X (ymK0Coord Nc j b') : MvPolynomial (Fin (3 * Nc)) ℂ) *
              X (ymK0Coord Nc l c'))) =
        ∑ b' : Fin Nc, ∑ c' : Fin Nc, ∑ c : Fin Nc,
          ((G.f a b c * adFlow G d t b' b * adFlow G d t c' c : ℝ) : ℂ) •
            ((X (ymK0Coord Nc j b') : MvPolynomial (Fin (3 * Nc)) ℂ) *
              X (ymK0Coord Nc l c')) := by
      intro b
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b' _ => Finset.sum_comm
    simp_rw [hswap1]
    rw [Finset.sum_comm]
    have hL : (∑ b' : Fin Nc, ∑ b : Fin Nc, ∑ c' : Fin Nc, ∑ c : Fin Nc,
          ((G.f a b c * adFlow G d t b' b * adFlow G d t c' c : ℝ) : ℂ) •
            ((X (ymK0Coord Nc j b') : MvPolynomial (Fin (3 * Nc)) ℂ) *
              X (ymK0Coord Nc l c'))) =
        ∑ b' : Fin Nc, ∑ c' : Fin Nc,
          ((∑ b : Fin Nc, ∑ c : Fin Nc,
            G.f a b c * adFlow G d t b' b * adFlow G d t c' c : ℝ) : ℂ) •
            ((X (ymK0Coord Nc j b') : MvPolynomial (Fin (3 * Nc)) ℂ) *
              X (ymK0Coord Nc l c')) := by
      refine Finset.sum_congr rfl fun b' _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c' _ => ?_
      have hs : (∑ x : Fin Nc, ∑ x_1 : Fin Nc,
            ((G.f a x x_1 * adFlow G d t b' x * adFlow G d t c' x_1 : ℝ) : ℂ) •
              ((X (ymK0Coord Nc j b') : MvPolynomial (Fin (3 * Nc)) ℂ) *
                X (ymK0Coord Nc l c'))) =
          ((∑ b : Fin Nc, ∑ c : Fin Nc,
              G.f a b c * adFlow G d t b' b * adFlow G d t c' c : ℝ) : ℂ) •
            ((X (ymK0Coord Nc j b') : MvPolynomial (Fin (3 * Nc)) ℂ) *
              X (ymK0Coord Nc l c')) := by
        simp_rw [← Finset.sum_smul]
        exact congrArg (fun z : ℂ =>
          z • ((X (ymK0Coord Nc j b') : MvPolynomial (Fin (3 * Nc)) ℂ) *
            X (ymK0Coord Nc l c'))) (by push_cast; rfl)
      exact hs
    have hR : (∑ a' : Fin Nc, ((adFlow G d t a' a : ℝ) : ℂ) •
          ∑ b' : Fin Nc, ∑ c' : Fin Nc, ((G.f a' b' c' : ℝ) : ℂ) •
            ((X (ymK0Coord Nc j b') : MvPolynomial (Fin (3 * Nc)) ℂ) *
              X (ymK0Coord Nc l c'))) =
        ∑ b' : Fin Nc, ∑ c' : Fin Nc,
          ((∑ a' : Fin Nc, adFlow G d t a' a * G.f a' b' c' : ℝ) : ℂ) •
            ((X (ymK0Coord Nc j b') : MvPolynomial (Fin (3 * Nc)) ℂ) *
              X (ymK0Coord Nc l c')) := by
      have hs : ∀ a' : Fin Nc, ((adFlow G d t a' a : ℝ) : ℂ) •
            (∑ b' : Fin Nc, ∑ c' : Fin Nc, ((G.f a' b' c' : ℝ) : ℂ) •
              ((X (ymK0Coord Nc j b') : MvPolynomial (Fin (3 * Nc)) ℂ) *
                X (ymK0Coord Nc l c'))) =
          ∑ b' : Fin Nc, ∑ c' : Fin Nc,
            ((adFlow G d t a' a * G.f a' b' c' : ℝ) : ℂ) •
              ((X (ymK0Coord Nc j b') : MvPolynomial (Fin (3 * Nc)) ℂ) *
                X (ymK0Coord Nc l c')) := by
        intro a'
        simp_rw [Finset.smul_sum, smul_smul]
        refine Finset.sum_congr rfl fun b' _ => Finset.sum_congr rfl fun c' _ => ?_
        push_cast; rfl
      simp_rw [hs]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b' _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c' _ => ?_
      rw [← Finset.sum_smul]
      exact congrArg (fun z : ℂ =>
        z • ((X (ymK0Coord Nc j b') : MvPolynomial (Fin (3 * Nc)) ℂ) *
          X (ymK0Coord Nc l c'))) (by push_cast; rfl)
    rw [hL, hR]
    refine Finset.sum_congr rfl fun b' _ => Finset.sum_congr rfl fun c' _ => ?_
    rw [adFlow_comm_f G d t a b' c']
  simp only [ymK0CommForm, map_smul, map_sum, hinner]
  have hswap1 : ∀ j : Fin 3, (∑ l : Fin 3, ((levi i j l : ℝ) : ℂ) •
      (∑ a' : Fin Nc, ((adFlow G d t a' a : ℝ) : ℂ) •
        ∑ b' : Fin Nc, ∑ c' : Fin Nc, ((G.f a' b' c' : ℝ) : ℂ) •
          ((X (ymK0Coord Nc j b') : MvPolynomial (Fin (3 * Nc)) ℂ) *
            X (ymK0Coord Nc l c')))) =
      ∑ a' : Fin Nc, ∑ l : Fin 3, ((adFlow G d t a' a : ℝ) : ℂ) • (((levi i j l : ℝ) : ℂ) •
        ∑ b' : Fin Nc, ∑ c' : Fin Nc, ((G.f a' b' c' : ℝ) : ℂ) •
          ((X (ymK0Coord Nc j b') : MvPolynomial (Fin (3 * Nc)) ℂ) *
            X (ymK0Coord Nc l c'))) := by
    intro j
    have hs : ∀ l : Fin 3, ((levi i j l : ℝ) : ℂ) •
        (∑ a' : Fin Nc, ((adFlow G d t a' a : ℝ) : ℂ) •
          ∑ b' : Fin Nc, ∑ c' : Fin Nc, ((G.f a' b' c' : ℝ) : ℂ) •
            ((X (ymK0Coord Nc j b') : MvPolynomial (Fin (3 * Nc)) ℂ) *
              X (ymK0Coord Nc l c'))) =
        ∑ a' : Fin Nc, ((adFlow G d t a' a : ℝ) : ℂ) • (((levi i j l : ℝ) : ℂ) •
          ∑ b' : Fin Nc, ∑ c' : Fin Nc, ((G.f a' b' c' : ℝ) : ℂ) •
            ((X (ymK0Coord Nc j b') : MvPolynomial (Fin (3 * Nc)) ℂ) *
              X (ymK0Coord Nc l c'))) := by
      intro l
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun a' _ => smul_comm _ _ _
    rw [Finset.sum_congr rfl fun l _ => hs l, Finset.sum_comm]
  have hstep1 : (∑ j : Fin 3, ∑ l : Fin 3, ((levi i j l : ℝ) : ℂ) •
      ∑ a' : Fin Nc, ((adFlow G d t a' a : ℝ) : ℂ) •
        ∑ b' : Fin Nc, ∑ c' : Fin Nc, ((G.f a' b' c' : ℝ) : ℂ) •
          ((X (ymK0Coord Nc j b') : MvPolynomial (Fin (3 * Nc)) ℂ) *
            X (ymK0Coord Nc l c'))) =
      ∑ j : Fin 3, ∑ a' : Fin Nc, ∑ l : Fin 3, ((adFlow G d t a' a : ℝ) : ℂ) •
        (((levi i j l : ℝ) : ℂ) • ∑ b' : Fin Nc, ∑ c' : Fin Nc, ((G.f a' b' c' : ℝ) : ℂ) •
          ((X (ymK0Coord Nc j b') : MvPolynomial (Fin (3 * Nc)) ℂ) *
            X (ymK0Coord Nc l c'))) :=
    Finset.sum_congr rfl fun j _ => hswap1 j
  rw [hstep1, Finset.sum_comm, Finset.smul_sum]
  refine Finset.sum_congr rfl fun a' _ => ?_
  symm
  rw [smul_comm]
  congr 1
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.smul_sum]

def ymK0HamPoly (Nc : ℕ) (g : ℝ) (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) :
    Module.End ℂ (MvPolynomial (Fin (3 * Nc)) ℂ) :=
  ((1 / 2 : ℝ) : ℂ) •
    ((∑ m : Fin (3 * Nc), momOp m * momOp m) +
      (∑ r : Fin (3 * Nc),
        mulOp (ymK0CommForm Nc g fabc (finProdFinEquiv.symm r).1
            (finProdFinEquiv.symm r).2) *
          mulOp (ymK0CommForm Nc g fabc (finProdFinEquiv.symm r).1
            (finProdFinEquiv.symm r).2)))

theorem ymK0Model_innerHam_pgLp (Nc : ℕ) (g : ℝ) (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ)
    (p : MvPolynomial (Fin (3 * Nc)) ℂ) :
    (ymK0Model Nc g fabc).innerHam ⟨pgLp p, pgLp_mem_core p⟩ =
      pgLp (ymK0HamPoly Nc g fabc p) := by
  rw [Model.innerHam_pgLp (M := ymK0Model Nc g fabc) p]
  congr 1
  simp only [ymK0HamPoly, ymK0Model, LinearMap.smul_apply, LinearMap.add_apply,
    LinearMap.sum_apply, Module.End.mul_apply, mulOp_apply, id]


private theorem momOp_rotPoly_ymK0Color {Nc : ℕ} (G : GaugeAlgebra Nc) (d : Fin Nc) (t : ℝ)
    (j : Fin 3) (a : Fin Nc) (p : MvPolynomial (Fin (3 * Nc)) ℂ) :
    momOp (ymK0Coord Nc j a) (rotPoly (ymK0ColorMat G d t) p) =
      ∑ b : Fin Nc, ((adFlow G d t a b : ℝ) : ℂ) •
        rotPoly (ymK0ColorMat G d t) (momOp (ymK0Coord Nc j b) p) := by
  rw [momOp_rotPoly _ (ymK0ColorMat_mul_transpose G d t),
    ← Equiv.sum_comp (finProdFinEquiv (m := 3) (n := Nc))]
  rw [Fintype.sum_prod_type]
  change (∑ l : Fin 3, ∑ b : Fin Nc,
      C ((ymK0ColorMat G d t (ymK0Coord Nc j a) (ymK0Coord Nc l b) : ℝ) : ℂ) *
        rotPoly (ymK0ColorMat G d t) (momOp (ymK0Coord Nc l b) p)) =
    ∑ b : Fin Nc, ((adFlow G d t a b : ℝ) : ℂ) •
      rotPoly (ymK0ColorMat G d t) (momOp (ymK0Coord Nc j b) p)
  simp only [ymK0ColorMat_coord]
  rw [Finset.sum_eq_single j]
  · refine Finset.sum_congr rfl fun b _ => ?_
    change C ((if j = j then adFlow G d t a b else 0 : ℝ) : ℂ) *
        rotPoly (ymK0ColorMat G d t) (momOp (ymK0Coord Nc j b) p) =
      ((adFlow G d t a b : ℝ) : ℂ) •
        rotPoly (ymK0ColorMat G d t) (momOp (ymK0Coord Nc j b) p)
    rw [if_pos rfl, smul_eq_C_mul]
  · intro l _ hl
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [if_neg (Ne.symm hl)]
    simp
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

private theorem ymK0_hsq_collapse_orth {Nc : ℕ}
    (O : Matrix (Fin (3 * Nc)) (Fin (3 * Nc)) ℝ)
    (R : Matrix (Fin Nc) (Fin Nc) ℝ)
    (hM_orth : ∀ a1 a2 : Fin Nc,
      (∑ a : Fin Nc, R a1 a * R a2 a) = if a1 = a2 then 1 else 0)
    (F : Fin Nc → MvPolynomial (Fin (3 * Nc)) ℂ)
    (p : MvPolynomial (Fin (3 * Nc)) ℂ) :
    (∑ a : Fin Nc, (∑ a' : Fin Nc, ((R a' a : ℝ) : ℂ) • F a') *
        ((∑ a'' : Fin Nc, ((R a'' a : ℝ) : ℂ) • F a'') * rotPoly O p)) =
      ∑ a' : Fin Nc, F a' * (F a' * rotPoly O p) := by
  have h1 : ∀ a : Fin Nc, (∑ a' : Fin Nc, ((R a' a : ℝ) : ℂ) • F a') *
      ((∑ a'' : Fin Nc, ((R a'' a : ℝ) : ℂ) • F a'') * rotPoly O p) =
      ∑ a' : Fin Nc, ∑ a'' : Fin Nc, ((R a' a * R a'' a : ℝ) : ℂ) •
        (F a' * (F a'' * rotPoly O p)) := by
    intro a
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a' _ => ?_
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a'' _ => ?_
    rw [smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul]
    exact congrArg (fun z : ℂ => z • (F a' * (F a'' * rotPoly O p)))
      (by push_cast; rfl)
  have hs1 : (∑ a : Fin Nc, (∑ a' : Fin Nc, ((R a' a : ℝ) : ℂ) • F a') *
        ((∑ a'' : Fin Nc, ((R a'' a : ℝ) : ℂ) • F a'') * rotPoly O p)) =
      ∑ a' : Fin Nc, ∑ a : Fin Nc, ∑ a'' : Fin Nc, ((R a' a * R a'' a : ℝ) : ℂ) •
        (F a' * (F a'' * rotPoly O p)) := by
    rw [Finset.sum_congr rfl fun a _ => h1 a, Finset.sum_comm]
  have hs2 : ∀ a' : Fin Nc,
      (∑ a : Fin Nc, ∑ a'' : Fin Nc, ((R a' a * R a'' a : ℝ) : ℂ) •
        (F a' * (F a'' * rotPoly O p))) =
      F a' * (F a' * rotPoly O p) := by
    intro a'
    rw [Finset.sum_comm]
    rw [Finset.sum_eq_single a']
    · simp_rw [← Finset.sum_smul]
      have hc : ((∑ x : Fin Nc, ((R a' x * R a' x : ℝ) : ℂ))) = 1 := by
        rw [← Complex.ofReal_sum, hM_orth a' a', if_pos rfl, Complex.ofReal_one]
      rw [hc, one_smul]
    · intro a'' _ ha''
      simp_rw [← Finset.sum_smul]
      have hc : ((∑ x : Fin Nc, ((R a' x * R a'' x : ℝ) : ℂ))) = 0 := by
        rw [← Complex.ofReal_sum, hM_orth a' a'', if_neg ha''.symm, Complex.ofReal_zero]
      rw [hc, zero_smul]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  rw [hs1, Finset.sum_congr rfl fun a' _ => hs2 a']

private theorem ymK0_comm_collapse {Nc : ℕ} (G : GaugeAlgebra Nc) (g : ℝ)
    (d : Fin Nc) (t : ℝ) (i : Fin 3) (p : MvPolynomial (Fin (3 * Nc)) ℂ) :
    (∑ a : Fin Nc, mulOp (ymK0CommForm Nc g G.f i a)
        (mulOp (ymK0CommForm Nc g G.f i a) (rotPoly (ymK0ColorMat G d t) p))) =
      rotPoly (ymK0ColorMat G d t)
        (∑ a : Fin Nc, mulOp (ymK0CommForm Nc g G.f i a)
          (mulOp (ymK0CommForm Nc g G.f i a) p)) := by
  have hM_orth : ∀ a1 a2 : Fin Nc,
      (∑ a : Fin Nc, adFlow G d t a1 a * adFlow G d t a2 a) = if a1 = a2 then 1 else 0 :=
    fun a1 a2 => by
      simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using
        congrFun (congrFun (adFlow_mul_transpose G d t) a1) a2
  simp only [mulOp_apply]
  have hR : rotPoly (ymK0ColorMat G d t)
        (∑ a : Fin Nc, ymK0CommForm Nc g G.f i a *
          (ymK0CommForm Nc g G.f i a * p)) =
      ∑ a : Fin Nc,
        (∑ a' : Fin Nc, ((adFlow G d t a' a : ℝ) : ℂ) • ymK0CommForm Nc g G.f i a') *
          ((∑ a'' : Fin Nc, ((adFlow G d t a'' a : ℝ) : ℂ) • ymK0CommForm Nc g G.f i a'') *
            rotPoly (ymK0ColorMat G d t) p) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_mul, map_mul, rotPoly_ymK0Color_commForm]
  exact (ymK0_hsq_collapse_orth (ymK0ColorMat G d t) (adFlow G d t) hM_orth
    (ymK0CommForm Nc g G.f i) p).symm.trans hR.symm

private theorem ymK0_mom_collapse_orth {Nc : ℕ} (G : GaugeAlgebra Nc) (d : Fin Nc) (t : ℝ)
    (hT_orth : ∀ b1 b2 : Fin Nc,
      (∑ a : Fin Nc, adFlow G d t a b1 * adFlow G d t a b2) = if b1 = b2 then 1 else 0)
    (j : Fin 3) (p : MvPolynomial (Fin (3 * Nc)) ℂ) :
    (∑ a : Fin Nc, momOp (ymK0Coord Nc j a)
        (momOp (ymK0Coord Nc j a) (rotPoly (ymK0ColorMat G d t) p))) =
      rotPoly (ymK0ColorMat G d t)
        (∑ a : Fin Nc, momOp (ymK0Coord Nc j a) (momOp (ymK0Coord Nc j a) p)) := by
  have hstep : ∀ a : Fin Nc, momOp (ymK0Coord Nc j a)
        (momOp (ymK0Coord Nc j a) (rotPoly (ymK0ColorMat G d t) p)) =
      ∑ b1 : Fin Nc, ∑ b2 : Fin Nc, ((adFlow G d t a b1 * adFlow G d t a b2 : ℝ) : ℂ) •
        rotPoly (ymK0ColorMat G d t)
          (momOp (ymK0Coord Nc j b1) (momOp (ymK0Coord Nc j b2) p)) := by
    intro a
    rw [momOp_rotPoly_ymK0Color G d t j a p, map_sum]
    have hstep_inner : (∑ b2 : Fin Nc, momOp (ymK0Coord Nc j a)
          (((adFlow G d t a b2 : ℝ) : ℂ) •
            rotPoly (ymK0ColorMat G d t) (momOp (ymK0Coord Nc j b2) p))) =
        ∑ b2 : Fin Nc, ∑ b1 : Fin Nc,
          ((adFlow G d t a b1 * adFlow G d t a b2 : ℝ) : ℂ) •
            rotPoly (ymK0ColorMat G d t)
              (momOp (ymK0Coord Nc j b1) (momOp (ymK0Coord Nc j b2) p)) := by
      refine Finset.sum_congr rfl fun b2 _ => ?_
      rw [LinearMap.map_smul, momOp_rotPoly_ymK0Color G d t j a, Finset.smul_sum]
      refine Finset.sum_congr rfl fun b1 _ => ?_
      have hscalar : ((adFlow G d t a b2 : ℝ) : ℂ) * ((adFlow G d t a b1 : ℝ) : ℂ) =
          ((adFlow G d t a b1 * adFlow G d t a b2 : ℝ) : ℂ) := by
        push_cast; ring
      rw [smul_smul, hscalar]
    rw [hstep_inner, Finset.sum_comm]
  have hs1 : (∑ a : Fin Nc, momOp (ymK0Coord Nc j a)
        (momOp (ymK0Coord Nc j a) (rotPoly (ymK0ColorMat G d t) p))) =
      ∑ b1 : Fin Nc, ∑ a : Fin Nc, ∑ b2 : Fin Nc,
        ((adFlow G d t a b1 * adFlow G d t a b2 : ℝ) : ℂ) •
          rotPoly (ymK0ColorMat G d t)
            (momOp (ymK0Coord Nc j b1) (momOp (ymK0Coord Nc j b2) p)) := by
    rw [Finset.sum_congr rfl fun a _ => hstep a, Finset.sum_comm]
  have hs2 : ∀ b1 : Fin Nc,
      (∑ a : Fin Nc, ∑ b2 : Fin Nc,
        ((adFlow G d t a b1 * adFlow G d t a b2 : ℝ) : ℂ) •
          rotPoly (ymK0ColorMat G d t)
            (momOp (ymK0Coord Nc j b1) (momOp (ymK0Coord Nc j b2) p))) =
      rotPoly (ymK0ColorMat G d t)
        (momOp (ymK0Coord Nc j b1) (momOp (ymK0Coord Nc j b1) p)) := by
    intro b1
    rw [Finset.sum_comm]
    rw [Finset.sum_eq_single b1]
    · simp_rw [← Finset.sum_smul]
      have hc : ((∑ x : Fin Nc, ((adFlow G d t x b1 * adFlow G d t x b1 : ℝ) : ℂ))) = 1 := by
        rw [← Complex.ofReal_sum, hT_orth b1 b1, if_pos rfl, Complex.ofReal_one]
      rw [hc, one_smul]
    · intro b2 _ hb2
      simp_rw [← Finset.sum_smul]
      have hc : ((∑ x : Fin Nc, ((adFlow G d t x b1 * adFlow G d t x b2 : ℝ) : ℂ))) = 0 := by
        rw [← Complex.ofReal_sum, hT_orth b1 b2, if_neg hb2.symm, Complex.ofReal_zero]
      rw [hc, zero_smul]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  rw [hs1, Finset.sum_congr rfl fun b1 _ => hs2 b1, ← map_sum]

private lemma ymK0_sum_reindex {M : Type*} [AddCommMonoid M] {Nc : ℕ}
    (f : Fin 3 → Fin Nc → M) :
    (∑ r : Fin (3 * Nc), f (finProdFinEquiv.symm r).1 (finProdFinEquiv.symm r).2) =
      ∑ i : Fin 3, ∑ a : Fin Nc, f i a := by
  rw [← Equiv.sum_comp (finProdFinEquiv (m := 3) (n := Nc)), Fintype.sum_prod_type]
  simp

private theorem ymK0_mom_collapse {Nc : ℕ} (G : GaugeAlgebra Nc) (d : Fin Nc) (t : ℝ)
    (p : MvPolynomial (Fin (3 * Nc)) ℂ) :
    (∑ m : Fin (3 * Nc), momOp m (momOp m (rotPoly (ymK0ColorMat G d t) p))) =
      rotPoly (ymK0ColorMat G d t)
        (∑ m : Fin (3 * Nc), momOp m (momOp m p)) := by
  have hT_orth : ∀ b1 b2 : Fin Nc,
      (∑ a : Fin Nc, adFlow G d t a b1 * adFlow G d t a b2) = if b1 = b2 then 1 else 0 :=
    fun b1 b2 => by
      simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using
        congrFun (congrFun (adFlow_transpose_mul G d t) b1) b2
  let O := ymK0ColorMat G d t
  have hleft : (∑ m : Fin (3 * Nc), momOp m (momOp m (rotPoly O p))) =
      ∑ j : Fin 3, ∑ a : Fin Nc,
        momOp (ymK0Coord Nc j a) (momOp (ymK0Coord Nc j a) (rotPoly O p)) := by
    rw [← Equiv.sum_comp (finProdFinEquiv (m := 3) (n := Nc)), Fintype.sum_prod_type]
    rfl
  have hsum : (∑ m : Fin (3 * Nc), momOp m (momOp m p)) =
      ∑ j : Fin 3, ∑ a : Fin Nc,
        momOp (ymK0Coord Nc j a) (momOp (ymK0Coord Nc j a) p) := by
    rw [← Equiv.sum_comp (finProdFinEquiv (m := 3) (n := Nc)), Fintype.sum_prod_type]
    rfl
  rw [hleft, hsum]
  have hstep : (∑ j : Fin 3, ∑ a : Fin Nc,
        momOp (ymK0Coord Nc j a) (momOp (ymK0Coord Nc j a) (rotPoly O p))) =
      ∑ j : Fin 3, rotPoly O
        (∑ a : Fin Nc, momOp (ymK0Coord Nc j a) (momOp (ymK0Coord Nc j a) p)) :=
    Finset.sum_congr rfl fun j _ => ymK0_mom_collapse_orth G d t hT_orth j p
  rw [hstep, ← map_sum]

private theorem ymK0_pot_collapse {Nc : ℕ} (G : GaugeAlgebra Nc) (g : ℝ)
    (d : Fin Nc) (t : ℝ) (p : MvPolynomial (Fin (3 * Nc)) ℂ) :
    (∑ r : Fin (3 * Nc),
        mulOp (ymK0CommForm Nc g G.f (finProdFinEquiv.symm r).1
            (finProdFinEquiv.symm r).2)
          (mulOp (ymK0CommForm Nc g G.f (finProdFinEquiv.symm r).1
            (finProdFinEquiv.symm r).2) (rotPoly (ymK0ColorMat G d t) p))) =
      rotPoly (ymK0ColorMat G d t)
        (∑ r : Fin (3 * Nc),
          mulOp (ymK0CommForm Nc g G.f (finProdFinEquiv.symm r).1
              (finProdFinEquiv.symm r).2)
            (mulOp (ymK0CommForm Nc g G.f (finProdFinEquiv.symm r).1
              (finProdFinEquiv.symm r).2) p)) := by
  let O := ymK0ColorMat G d t
  let F : Fin 3 → Fin Nc → MvPolynomial (Fin (3 * Nc)) ℂ :=
    fun i a => ymK0CommForm Nc g G.f i a
  change (∑ r : Fin (3 * Nc),
      mulOp (F (finProdFinEquiv.symm r).1 (finProdFinEquiv.symm r).2)
        (mulOp (F (finProdFinEquiv.symm r).1 (finProdFinEquiv.symm r).2)
          (rotPoly O p))) =
    rotPoly O (∑ r : Fin (3 * Nc),
      mulOp (F (finProdFinEquiv.symm r).1 (finProdFinEquiv.symm r).2)
        (mulOp (F (finProdFinEquiv.symm r).1 (finProdFinEquiv.symm r).2) p))
  rw [ymK0_sum_reindex (fun i a => mulOp (F i a) (mulOp (F i a) (rotPoly O p)))]
  rw [ymK0_sum_reindex (fun i a => mulOp (F i a) (mulOp (F i a) p))]
  have hstep : (∑ i : Fin 3, ∑ a : Fin Nc,
        mulOp (F i a) (mulOp (F i a) (rotPoly O p))) =
      ∑ i : Fin 3, rotPoly O (∑ a : Fin Nc, mulOp (F i a) (mulOp (F i a) p)) :=
    Finset.sum_congr rfl fun i _ => ymK0_comm_collapse G g d t i p
  rw [hstep, ← map_sum]

private theorem rotPoly_ymK0HamPoly {Nc : ℕ} (G : GaugeAlgebra Nc) (g : ℝ)
    (d : Fin Nc) (t : ℝ) (p : MvPolynomial (Fin (3 * Nc)) ℂ) :
    rotPoly (ymK0ColorMat G d t) (ymK0HamPoly Nc g G.f p) =
      ymK0HamPoly Nc g G.f (rotPoly (ymK0ColorMat G d t) p) := by
  have hmom := ymK0_mom_collapse G d t p
  have hpot := ymK0_pot_collapse G g d t p
  simp only [ymK0HamPoly, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.sum_apply,
    Module.End.mul_apply, map_smul, map_add]
  rw [← hmom, ← hpot]


def ymK0ColorFlowOp {Nc : ℕ} (G : GaugeAlgebra Nc) (d : Fin Nc) (t : ℝ) :
    L2d (3 * Nc) ≃ₗᵢ[ℂ] L2d (3 * Nc) where
  toFun := parityL2 (ymK0ColorMat_transpose_mul G d t)
  invFun := parityL2 (ymK0ColorMat_transpose_mul G d (-t))
  map_add' := (parityL2 (ymK0ColorMat_transpose_mul G d t)).map_add
  map_smul' := (parityL2 (ymK0ColorMat_transpose_mul G d t)).map_smul
  norm_map' := (parityL2 (ymK0ColorMat_transpose_mul G d t)).norm_map
  left_inv x := by
    have hcont₁ : Continuous fun y : L2d (3 * Nc) =>
        parityL2 (ymK0ColorMat_transpose_mul G d (-t))
          (parityL2 (ymK0ColorMat_transpose_mul G d t) y) :=
      (parityL2 _).continuous.comp (parityL2 _).continuous
    have hcore : Set.EqOn (fun y : L2d (3 * Nc) =>
        parityL2 (ymK0ColorMat_transpose_mul G d (-t))
          (parityL2 (ymK0ColorMat_transpose_mul G d t) y)) id
        (polyGaussCore (d := 3 * Nc)) := by
      intro y ⟨p, hp⟩
      rw [← hp]
      change parityL2 (ymK0ColorMat_transpose_mul G d (-t))
        (parityL2 (ymK0ColorMat_transpose_mul G d t) (pgLp p)) = pgLp p
      rw [parityL2_pgLp, parityL2_pgLp, rotPoly_mul, ymK0ColorMat_add, neg_add_cancel,
        ymK0ColorMat_zero, rotPoly_one]
      rfl
    exact congrFun (Continuous.ext_on polyGaussCore_dense hcont₁ continuous_id hcore) x
  right_inv x := by
    have hcont₁ : Continuous fun y : L2d (3 * Nc) =>
        parityL2 (ymK0ColorMat_transpose_mul G d t)
          (parityL2 (ymK0ColorMat_transpose_mul G d (-t)) y) :=
      (parityL2 _).continuous.comp (parityL2 _).continuous
    have hcore : Set.EqOn (fun y : L2d (3 * Nc) =>
        parityL2 (ymK0ColorMat_transpose_mul G d t)
          (parityL2 (ymK0ColorMat_transpose_mul G d (-t)) y)) id
        (polyGaussCore (d := 3 * Nc)) := by
      intro y ⟨p, hp⟩
      rw [← hp]
      change parityL2 (ymK0ColorMat_transpose_mul G d t)
        (parityL2 (ymK0ColorMat_transpose_mul G d (-t)) (pgLp p)) = pgLp p
      rw [parityL2_pgLp, parityL2_pgLp, rotPoly_mul, ymK0ColorMat_add, add_neg_cancel,
        ymK0ColorMat_zero, rotPoly_one]
      rfl
    exact congrFun (Continuous.ext_on polyGaussCore_dense hcont₁ continuous_id hcore) x

theorem ymK0ColorFlowOp_pgLp {Nc : ℕ} (G : GaugeAlgebra Nc) (d : Fin Nc) (t : ℝ)
    (p : MvPolynomial (Fin (3 * Nc)) ℂ) :
    ymK0ColorFlowOp G d t (pgLp p) =
      pgLp (rotPoly (ymK0ColorMat G d t) p) :=
  parityL2_pgLp (ymK0ColorMat_transpose_mul G d t) p

theorem ymK0ColorFlowOp_mem_core {Nc : ℕ} (G : GaugeAlgebra Nc) (d : Fin Nc) (t : ℝ)
    (v : polyGaussCore (d := 3 * Nc)) :
    ymK0ColorFlowOp G d t (v : L2d (3 * Nc)) ∈ polyGaussCore (d := 3 * Nc) := by
  obtain ⟨p, hp⟩ := v.2
  have hp' : (v : L2d (3 * Nc)) = pgLp p := hp.symm
  rw [hp', ymK0ColorFlowOp_pgLp]
  exact pgLp_mem_core _

theorem ymK0ColorFlowOp_symm_mem_core {Nc : ℕ} (G : GaugeAlgebra Nc) (d : Fin Nc) (t : ℝ)
    (v : polyGaussCore (d := 3 * Nc)) :
    (ymK0ColorFlowOp G d t).symm (v : L2d (3 * Nc)) ∈ polyGaussCore (d := 3 * Nc) := by
  obtain ⟨p, hp⟩ := v.2
  have hp' : (v : L2d (3 * Nc)) = pgLp p := hp.symm
  rw [hp']
  change parityL2 (ymK0ColorMat_transpose_mul G d (-t)) (pgLp p) ∈ polyGaussCore (d := 3 * Nc)
  rw [parityL2_pgLp]
  exact pgLp_mem_core _

private theorem ymK0ColorFlowOp_comm_innerHam_pgLp {Nc : ℕ} (G : GaugeAlgebra Nc) (g : ℝ)
    (d : Fin Nc) (t : ℝ) (p : MvPolynomial (Fin (3 * Nc)) ℂ) :
    ymK0ColorFlowOp G d t
        ((ymK0Model Nc g G.f).innerHam ⟨pgLp p, pgLp_mem_core p⟩) =
      (ymK0Model Nc g G.f).innerHam
        ⟨pgLp (rotPoly (ymK0ColorMat G d t) p), pgLp_mem_core _⟩ := by
  rw [ymK0Model_innerHam_pgLp, ymK0ColorFlowOp_pgLp,
    ymK0Model_innerHam_pgLp, rotPoly_ymK0HamPoly]

theorem ymK0ColorFlowOp_comm_innerHam {Nc : ℕ} (G : GaugeAlgebra Nc) (g : ℝ) (d : Fin Nc)
    (t : ℝ) (v : polyGaussCore (d := 3 * Nc)) :
    ymK0ColorFlowOp G d t ((ymK0Model Nc g G.f).innerHam v) =
      (ymK0Model Nc g G.f).innerHam
        ⟨ymK0ColorFlowOp G d t (v : L2d (3 * Nc)), ymK0ColorFlowOp_mem_core G d t v⟩ := by
  obtain ⟨p, hp⟩ := v.2
  have hv1 : (v : L2d (3 * Nc)) = pgLp p := hp.symm
  have hv : v = ⟨pgLp p, pgLp_mem_core p⟩ := Subtype.ext hv1
  have hL : ymK0ColorFlowOp G d t ((ymK0Model Nc g G.f).innerHam v) =
      ymK0ColorFlowOp G d t ((ymK0Model Nc g G.f).innerHam ⟨pgLp p, pgLp_mem_core p⟩) :=
    congrArg (fun u : polyGaussCore (d := 3 * Nc) =>
      ymK0ColorFlowOp G d t ((ymK0Model Nc g G.f).innerHam u)) hv
  have hpg : ymK0ColorFlowOp G d t (v : L2d (3 * Nc)) =
      pgLp (rotPoly (ymK0ColorMat G d t) p) :=
    (congrArg (ymK0ColorFlowOp G d t) hv1).trans (ymK0ColorFlowOp_pgLp G d t p)
  have hR : (ymK0Model Nc g G.f).innerHam
        ⟨ymK0ColorFlowOp G d t (v : L2d (3 * Nc)), ymK0ColorFlowOp_mem_core G d t v⟩ =
      (ymK0Model Nc g G.f).innerHam
        ⟨pgLp (rotPoly (ymK0ColorMat G d t) p), pgLp_mem_core _⟩ :=
    congrArg (ymK0Model Nc g G.f).innerHam (Subtype.ext hpg)
  exact hL.trans ((ymK0ColorFlowOp_comm_innerHam_pgLp G g d t p).trans hR.symm)

/-- **Unconditional colour-rotation commutation with the `k = 0` inner Friedrichs
Stone flow**: for every `G : GaugeAlgebra Nc`, `d : Fin Nc`, and `t, s : ℝ`,
`ymK0ColorFlowOp G d t` commutes with `exp(-i s (h(0))_F)`. -/
theorem ymK0ColorFlowOp_comm_stoneFlows {Nc : ℕ} (G : GaugeAlgebra Nc) (g : ℝ)
    (d : Fin Nc) (t : ℝ) :
    (∀ s : ℝ,
      (ymK0ColorFlowOp G d t).toLinearIsometry.toContinuousLinearMap.comp
          ((ymK0InnerFriedrichsUSA Nc g G.f).stoneU s) =
        ((ymK0InnerFriedrichsUSA Nc g G.f).stoneU s).comp
          (ymK0ColorFlowOp G d t).toLinearIsometry.toContinuousLinearMap) ∧
    (∀ s : ℝ,
      (gammaBosonicEquiv (L2dSpace (3 * Nc)) (ymK0ColorFlowOp G d t)).toLinearIsometry.toContinuousLinearMap.comp
          ((hbosonicFriedrichsUSA (ymK0PosSymOp Nc g G.f)
            (ymK0PosSymOp_dense Nc g G.f)).stoneU s) =
        ((hbosonicFriedrichsUSA (ymK0PosSymOp Nc g G.f)
            (ymK0PosSymOp_dense Nc g G.f)).stoneU s).comp
          (gammaBosonicEquiv (L2dSpace (3 * Nc)) (ymK0ColorFlowOp G d t)).toLinearIsometry.toContinuousLinearMap) :=
  unitary_comm_friedrichsStoneFlow_of_core (Hs := L2dSpace (3 * Nc))
    (ymK0PosSymOp Nc g G.f) (ymK0PosSymOp_dense Nc g G.f)
    (ymK0_inner_esa Nc g G.f) (ymK0ColorFlowOp G d t)
    (ymK0ColorFlowOp_mem_core G d t) (ymK0ColorFlowOp_symm_mem_core G d t)
    (ymK0ColorFlowOp_comm_innerHam G g d t)

theorem ymK0ColorFlowOp_comm_innerStoneFlow {Nc : ℕ} (G : GaugeAlgebra Nc) (g : ℝ)
    (d : Fin Nc) (t s : ℝ) :
    (ymK0ColorFlowOp G d t).toLinearIsometry.toContinuousLinearMap.comp
        ((ymK0InnerFriedrichsUSA Nc g G.f).stoneU s) =
      ((ymK0InnerFriedrichsUSA Nc g G.f).stoneU s).comp
        (ymK0ColorFlowOp G d t).toLinearIsometry.toContinuousLinearMap :=
  (ymK0ColorFlowOp_comm_stoneFlows G g d t).1 s

/-- **The global colour rotation commutes with the `k = 0` inner spectral PVM.** -/
theorem ymK0ColorFlowOp_comm_ymK0InnerPvm {Nc : ℕ} (G : GaugeAlgebra Nc) (g : ℝ)
    (d : Fin Nc) (t : ℝ) {E : Set ℝ} (hE : MeasurableSet E) :
    (ymK0ColorFlowOp G d t).toLinearIsometry.toContinuousLinearMap.comp
        ((ymK0InnerPvm Nc g G.f).p E) =
      ((ymK0InnerPvm Nc g G.f).p E).comp
        (ymK0ColorFlowOp G d t).toLinearIsometry.toContinuousLinearMap := by
  have h := ym_pvm_comm_of_comm_stoneFlow (ymK0InnerFriedrichsUSA Nc g G.f)
    (ymK0ColorFlowOp G d t) (ymK0ColorFlowOp_comm_innerStoneFlow G g d t)
    (E := E) hE
  simpa [ymK0InnerPvm, ymK0InnerCayleyCLM, ymK0InnerCayley_isStarNormal,
    ymK0InnerEnergy, measurable_ymK0InnerEnergy] using h


end BookProof.YangMillsK0ExcitationGap
