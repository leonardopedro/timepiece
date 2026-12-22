import BookProof.Phi4.ChapterScalarLiveMatrixPrelude

namespace BookProof.Phi4.LiveMatrix
open Finset BigOperators

noncomputable def polyEvalQ {D : ℕ} (a : Fin (D + 1) → ℚ) (x : ℝ) : ℝ :=
  ∑ j : Fin (D + 1), (a j : ℝ) * x ^ (j : ℕ)

def bernsteinCoeffQ (D : ℕ) (a : Fin (D + 1) → ℚ) (k : Fin (D + 1)) : ℚ :=
  ∑ j : Fin (D + 1), if (j : ℕ) ≤ (k : ℕ) then
    a j * ((Nat.choose (k : ℕ) (j : ℕ) : ℚ) / (Nat.choose D (j : ℕ) : ℚ))
  else 0

lemma pow_eq_bernstein_sum (D j : ℕ) (hj : j ≤ D) (x : ℝ) :
    x ^ j = ∑ k ∈ Finset.range (D + 1), if j ≤ k then
      ((Nat.choose k j : ℝ) / (Nat.choose D j : ℝ)) *
        ((Nat.choose D k : ℝ) * x ^ k * (1 - x) ^ (D - k))
      else 0 := by
  have hchoose_pos : (0 : ℝ) < (Nat.choose D j : ℝ) := by
    exact_mod_cast Nat.choose_pos hj
  have hinner : (∑ k ∈ Finset.range (D + 1), if j ≤ k then
      (Nat.choose k j : ℝ) * (Nat.choose D k : ℝ) * x ^ k * (1 - x) ^ (D - k)
      else 0) = (Nat.choose D j : ℝ) * x ^ j := by
    have hfilt : (Finset.range (D + 1)).filter (fun k => j ≤ k) = Finset.Ico j (D + 1) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
      exact ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩
    have hstep : (∑ k ∈ Finset.range (D + 1), if j ≤ k then
        (Nat.choose k j : ℝ) * (Nat.choose D k : ℝ) * x ^ k * (1 - x) ^ (D - k)
        else 0) =
        ∑ k ∈ Finset.Ico j (D + 1),
          (Nat.choose k j : ℝ) * (Nat.choose D k : ℝ) * x ^ k * (1 - x) ^ (D - k) := by
      rw [← Finset.sum_filter]
      simp only [hfilt]
    rw [hstep, Finset.sum_Ico_eq_sum_range]
    have hjm : ∀ m, m ≤ D - j → j + m ≤ D := by intro m hm; omega
    have hshift : (∑ m ∈ Finset.range (D + 1 - j),
        (Nat.choose (j + m) j : ℝ) * (Nat.choose D (j + m) : ℝ) *
          x ^ (j + m) * (1 - x) ^ (D - (j + m))) =
        ∑ m ∈ Finset.range (D + 1 - j),
        (Nat.choose D j : ℝ) * ((Nat.choose (D - j) m : ℝ) *
          x ^ (j + m) * (1 - x) ^ (D - j - m)) := by
      apply Finset.sum_congr rfl
      intro m hm
      have hmle : m ≤ D - j := by have := Finset.mem_range.mp hm; omega
      have hch : Nat.choose (j + m) j * Nat.choose D (j + m) =
          Nat.choose D j * Nat.choose (D - j) m := by
        have h := Nat.choose_mul (n := D) (k := j + m) (s := j) (by omega)
        calc Nat.choose (j + m) j * Nat.choose D (j + m)
            = Nat.choose D (j + m) * Nat.choose (j + m) j := by ring
          _ = Nat.choose D j * Nat.choose (D - j) ((j + m) - j) := h
          _ = Nat.choose D j * Nat.choose (D - j) m := by
              congr 2; omega
      have hchR : (Nat.choose (j + m) j : ℝ) * (Nat.choose D (j + m) : ℝ) =
          (Nat.choose D j : ℝ) * (Nat.choose (D - j) m : ℝ) := by
        exact_mod_cast hch
      have hsubexp : D - (j + m) = D - j - m := by omega
      rw [hsubexp, hchR]
      ring
    rw [hshift, ← Finset.mul_sum]
    have hpow : (∑ m ∈ Finset.range (D + 1 - j),
        (Nat.choose (D - j) m : ℝ) * x ^ (j + m) * (1 - x) ^ (D - j - m)) =
        x ^ j * (x + (1 - x)) ^ (D - j) := by
      have hlen : D + 1 - j = D - j + 1 := by omega
      rw [hlen, add_pow]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro m hm
      rw [show j + m = m + j by omega, pow_add]
      ring_nf
    rw [hpow]
    have hone : x + (1 - x) = (1 : ℝ) := by ring
    rw [hone, one_pow, mul_one]
  have hrewrite : (∑ k ∈ Finset.range (D + 1), if j ≤ k then
      ((Nat.choose k j : ℝ) / (Nat.choose D j : ℝ)) *
        ((Nat.choose D k : ℝ) * x ^ k * (1 - x) ^ (D - k))
      else 0) =
      (1 / (Nat.choose D j : ℝ)) *
        ∑ k ∈ Finset.range (D + 1), if j ≤ k then
          (Nat.choose k j : ℝ) * (Nat.choose D k : ℝ) *
            x ^ k * (1 - x) ^ (D - k)
          else 0 := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    split_ifs <;> ring
  rw [hrewrite, hinner]
  field_simp [hchoose_pos.ne']

lemma poly_nonneg_of_bernstein {D : ℕ} (a : Fin (D + 1) → ℚ)
    (hb : ∀ k : Fin (D + 1), 0 ≤ bernsteinCoeffQ D a k)
    {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : 0 ≤ polyEvalQ a x := by
  have h1x : 0 ≤ 1 - x := by linarith
  have heq : polyEvalQ a x =
      ∑ k : Fin (D + 1), (bernsteinCoeffQ D a k : ℝ) *
        ((Nat.choose D (k : ℕ) : ℝ) * x ^ (k : ℕ) * (1 - x) ^ (D - (k : ℕ))) := by
    unfold polyEvalQ
    have h1 : (∑ j : Fin (D + 1), (a j : ℝ) * x ^ (j : ℕ)) =
        ∑ j : Fin (D + 1), (a j : ℝ) *
          ∑ k : Fin (D + 1), if (j : ℕ) ≤ (k : ℕ) then
            ((Nat.choose (k : ℕ) (j : ℕ) : ℝ) /
              (Nat.choose D (j : ℕ) : ℝ)) *
              ((Nat.choose D (k : ℕ) : ℝ) * x ^ (k : ℕ) * (1 - x) ^ (D - (k : ℕ)))
            else 0 := by
      apply Finset.sum_congr rfl
      intro j hj
      have hpow := pow_eq_bernstein_sum D (j : ℕ) (Nat.lt_succ_iff.mp j.isLt) x
      have hfin : (∑ k : Fin (D + 1), if (j : ℕ) ≤ (k : ℕ) then
          ((Nat.choose (k : ℕ) (j : ℕ) : ℝ) /
            (Nat.choose D (j : ℕ) : ℝ)) *
            ((Nat.choose D (k : ℕ) : ℝ) * x ^ (k : ℕ) * (1 - x) ^ (D - (k : ℕ)))
          else 0) =
          ∑ k ∈ Finset.range (D + 1), if (j : ℕ) ≤ k then
            ((Nat.choose k (j : ℕ) : ℝ) / (Nat.choose D (j : ℕ) : ℝ)) *
              ((Nat.choose D k : ℝ) * x ^ k * (1 - x) ^ (D - k))
            else 0 := by
        exact Fin.sum_univ_eq_sum_range (fun k : ℕ =>
          if (j : ℕ) ≤ k then
            ((Nat.choose k (j : ℕ) : ℝ) / (Nat.choose D (j : ℕ) : ℝ)) *
              ((Nat.choose D k : ℝ) * x ^ k * (1 - x) ^ (D - k))
          else 0) (D + 1)
      rw [hfin, ← hpow]
    rw [h1]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k hk
    have hbern : ((bernsteinCoeffQ D a k : ℚ) : ℝ) =
        ∑ j : Fin (D + 1), if (j : ℕ) ≤ (k : ℕ) then
          (a j : ℝ) * ((Nat.choose (k : ℕ) (j : ℕ) : ℝ) /
            (Nat.choose D (j : ℕ) : ℝ))
        else 0 := by
      simp only [bernsteinCoeffQ]
      push_cast
      apply Finset.sum_congr rfl
      intro j hj
      split_ifs <;> simp
    rw [hbern, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j hj
    split_ifs <;> ring
  rw [heq]
  apply Finset.sum_nonneg
  intro k hk
  have hbk : (0 : ℝ) ≤ (bernsteinCoeffQ D a k : ℝ) := by exact_mod_cast hb k
  have hB : 0 ≤ (Nat.choose D (k : ℕ) : ℝ) * x ^ (k : ℕ) *
      (1 - x) ^ (D - (k : ℕ)) :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hx0 _)) (pow_nonneg h1x _)
  exact mul_nonneg hbk hB

end BookProof.Phi4.LiveMatrix
