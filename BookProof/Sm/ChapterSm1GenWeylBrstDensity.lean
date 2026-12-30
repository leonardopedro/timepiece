import Mathlib
import BookProof.Qym.ChapterYangMillsLongitudinalBrstDensity
import BookProof.Sm.ChapterQcdWeylBrstDensity
import BookProof.Sm.ChapterEwWeylBrstDensity
import BookProof.Sm.ChapterSmWeylGaugeSinglet

/-!
# Stage 3 (1-Generation Full Standard Model): `SU(3)_C × SU(2)_L × U(1)_Y` + Higgs + 32 Chiral
# Fermions (`u, d, e, ν_e`), Exact Anomaly Cancellation, Positive-Definite CAR-Ghost BRST,
# Longitudinal Gauge Fixing, and Mandatory `A_∥`-Diagonal Density

Directly reusing:
- QYM longitudinal gauge fixing (`BookProof.Qym.ChapterYangMillsLongitudinalBrstDensity`),
- Stage 1 pure-algebraic `TensorProduct` & CAR-ghost BRST (`BookProof.Sm.ChapterQcdWeylBrstDensity`),
- Stage 2 `MvPolynomial` derivation/Laplacian helpers, `ewDoubletSpecGen`/`ewDoubletYukawaSpec`,
  and lepton sector `ewLep*` (`BookProof.Sm.ChapterEwWeylBrstDensity`),

this module formalizes the complete single-mode direct-Fourier **1-generation Full Standard Model**
(no 2nd/3rd generations; 3-generation extension is a block-diagonal `Fin 3` copy plus CKM/PMNS):

- Gauge group `SU(3)_C × SU(2)_L × U(1)_Y` (`Nc = 12`: `0..7 = G`, `8..10 = W`, `11 = B`),
  multi-coupling `sm1GenScaledAlgebra (gs gw : ℝ)`, global real FP invertibility, spurious
  imaginary `SU(2)_L` Gribov zero in coherent-state FP matrix, and exact free `U(1)_Y` ghost mass;
- 43-variable bosonic polynomial algebra `Sm1GenPoly := MvPolynomial (Fin 43) ℂ` (`k : 0..2`,
  `G : 3..26`, `W : 27..35`, `B : 36..38`, `φ : 39..42`), generic `GaugeAlgebra` field-strength
  covariance (zero `decide` on `Fin 8`), full bosonic Hamiltonian, and exact `[G_a^bos, H_bos] = 0`;
- 32-mode 1-generation chiral fermions on `FermiFock 32` (`Fin 24` quarks + `Fin 8` leptons),
  **all 4 exact chiral anomaly cancellations** (`Tr(γ₅ Y) = 0`, `Tr(γ₅ Y³) = 0`,
  `Tr(γ₅ T_a² Y) = 0`, `Tr(γ₅ τ_m² Y) = 0`), full Weyl kinetic / gauge current / Yukawa
  covariance (all 4 Yukawas `yu, yd, yν, ye`);
- Opaque 2-stage wrappers `Sm1GenInnerState` and `Sm1GenBrstState`, full `[K_a, H_SM] = 0`,
  positive-definite CAR-ghost BRST nilpotency, `[Ω_SM, H_SM] = 0`, unique cohomology descent,
  longitudinal gauge fixing `Ψ_∥ = ∑_a β_a (k·A^a)`, 12-mode coherent-state floor `≥ 6`,
  arbitrary transverse/Higgs/fermion density freedom, and the master theorem
  `sm1Gen_weyl_brst_longitudinal_package`.
-/

namespace BookProof.Sm1GenWeylBrstDensity

open MvPolynomial Matrix Complex MeasureTheory
open BookProof.YangMillsMomCont
open BookProof.YangMillsSUNSymmetry
open BookProof.ChapterGellMann
open BookProof.YangMillsHermite
open BookProof.YangMillsLongitudinalBrstDensity
open BookProof.QcdWeylBrstDensity
open BookProof.EwWeylBrstDensity
open BookProof.SmCar
open BookProof.SmBrstGhost
open BookProof.SmGaugeRep
open BookProof.SmWeylGaugeSinglet
open BookProof.BookBrstYangMills
open scoped BigOperators InnerProductSpace

noncomputable section

/-! ## Part 1 — `SU(3)_C × SU(2)_L × U(1)_Y` gauge algebra (`Nc = 12`) & FP invertibility -/

/-- Combined structure constants for `SU(3)_C` (`0..7`), `SU(2)_L` (`8..10`), and `U(1)_Y` (`11`). -/
def sm1GenStruct (a b c : Fin 12) : ℝ :=
  if ha : a.val < 8 then
    if hb : b.val < 8 then
      if hc : c.val < 8 then
        su3GaugeAlgebra.f ⟨a.val, ha⟩ ⟨b.val, hb⟩ ⟨c.val, hc⟩
      else 0
    else 0
  else if ha' : a.val < 11 then
    if hb' : 8 ≤ b.val ∧ b.val < 11 then
      if hc' : 8 ≤ c.val ∧ c.val < 11 then
        su2Struct ⟨a.val - 8, by omega⟩ ⟨b.val - 8, by omega⟩ ⟨c.val - 8, by omega⟩
      else 0
    else 0
  else 0

/-- Scaled structure constants embedding distinct couplings `(gs, gw, 0)` into `GaugeAlgebra 12`. -/
def sm1GenScaledStruct (gs gw : ℝ) (a b c : Fin 12) : ℝ :=
  if a.val < 8 then gs * sm1GenStruct a b c
  else if a.val < 11 then gw * sm1GenStruct a b c
  else 0

private lemma sm1GenStruct_of_lt8 {a b c : Fin 12}
    (ha : a.val < 8) (hb : b.val < 8) (hc : c.val < 8) :
    sm1GenStruct a b c = su3GaugeAlgebra.f ⟨a.val, ha⟩ ⟨b.val, hb⟩ ⟨c.val, hc⟩ := by
  unfold sm1GenStruct; rw [dif_pos ha, dif_pos hb, dif_pos hc]

private lemma sm1GenStruct_of_su2 {a b c : Fin 12}
    (ha : 8 ≤ a.val ∧ a.val < 11) (hb : 8 ≤ b.val ∧ b.val < 11) (hc : 8 ≤ c.val ∧ c.val < 11) :
    sm1GenStruct a b c = su2Struct ⟨a.val - 8, by omega⟩ ⟨b.val - 8, by omega⟩ ⟨c.val - 8, by omega⟩ := by
  unfold sm1GenStruct
  rw [dif_neg (show ¬a.val < 8 by omega), dif_pos ha.2, dif_pos hb, dif_pos hc]

private lemma sm1GenStruct_eq_zero_of_not_block {a b c : Fin 12}
    (h1 : ¬(a.val < 8 ∧ b.val < 8 ∧ c.val < 8))
    (h2 : ¬((8 ≤ a.val ∧ a.val < 11) ∧ (8 ≤ b.val ∧ b.val < 11) ∧ (8 ≤ c.val ∧ c.val < 11))) :
    sm1GenStruct a b c = 0 := by
  unfold sm1GenStruct
  split_ifs <;> first | rfl | (exfalso; omega)

private lemma sm1GenStruct_antisymm (a b c : Fin 12) :
    sm1GenStruct a b c = -sm1GenStruct b a c := by
  by_cases h1 : a.val < 8 ∧ b.val < 8 ∧ c.val < 8
  · rw [sm1GenStruct_of_lt8 h1.1 h1.2.1 h1.2.2, sm1GenStruct_of_lt8 h1.2.1 h1.1 h1.2.2]
    exact su3GaugeAlgebra.antisymm _ _ _
  · by_cases h2 : (8 ≤ a.val ∧ a.val < 11) ∧ (8 ≤ b.val ∧ b.val < 11) ∧ (8 ≤ c.val ∧ c.val < 11)
    · rw [sm1GenStruct_of_su2 h2.1 h2.2.1 h2.2.2, sm1GenStruct_of_su2 h2.2.1 h2.1 h2.2.2]
      exact su2GaugeAlgebra.antisymm _ _ _
    · rw [sm1GenStruct_eq_zero_of_not_block h1 h2,
          sm1GenStruct_eq_zero_of_not_block (fun h => h1 ⟨h.2.1, h.1, h.2.2⟩)
            (fun h => h2 ⟨h.2.1, h.1, h.2.2⟩), neg_zero]

private lemma sm1GenStruct_cyclic (a b c : Fin 12) :
    sm1GenStruct a b c = sm1GenStruct b c a := by
  by_cases h1 : a.val < 8 ∧ b.val < 8 ∧ c.val < 8
  · rw [sm1GenStruct_of_lt8 h1.1 h1.2.1 h1.2.2, sm1GenStruct_of_lt8 h1.2.1 h1.2.2 h1.1]
    exact su3GaugeAlgebra.cyclic _ _ _
  · by_cases h2 : (8 ≤ a.val ∧ a.val < 11) ∧ (8 ≤ b.val ∧ b.val < 11) ∧ (8 ≤ c.val ∧ c.val < 11)
    · rw [sm1GenStruct_of_su2 h2.1 h2.2.1 h2.2.2, sm1GenStruct_of_su2 h2.2.1 h2.2.2 h2.1]
      exact su2GaugeAlgebra.cyclic _ _ _
    · rw [sm1GenStruct_eq_zero_of_not_block h1 h2,
          sm1GenStruct_eq_zero_of_not_block (fun h => h1 ⟨h.2.2, h.1, h.2.1⟩)
            (fun h => h2 ⟨h.2.2, h.1, h.2.1⟩)]

private lemma sm1GenStruct_zero_cross_su3 {a b c : Fin 12} (ha : a.val < 8)
    (h : ¬(b.val < 8 ∧ c.val < 8)) : sm1GenStruct a b c = 0 := by
  unfold sm1GenStruct
  by_cases hb : b.val < 8 <;> by_cases hc : c.val < 8 <;> simp_all

private lemma sm1GenStruct_zero_cross_su2 {a b c : Fin 12} (ha : 8 ≤ a.val ∧ a.val < 11)
    (h : ¬((8 ≤ b.val ∧ b.val < 11) ∧ (8 ≤ c.val ∧ c.val < 11))) :
    sm1GenStruct a b c = 0 := by
  unfold sm1GenStruct
  have hna : ¬a.val < 8 := by omega
  simp only [hna, dite_false, ha.2, dite_true]
  split_ifs with hb hc
  · exfalso; exact h ⟨hb, hc⟩
  · rfl
  · rfl

private lemma sm1GenStruct_zero_u1 {a b c : Fin 12} (ha : a = 11) :
    sm1GenStruct a b c = 0 := by
  subst ha; unfold sm1GenStruct; simp

private lemma sm1GenStruct_jacobi (a b c d : Fin 12) :
    ∑ e : Fin 12, (sm1GenStruct a b e * sm1GenStruct e c d +
      sm1GenStruct b c e * sm1GenStruct e a d +
      sm1GenStruct c a e * sm1GenStruct e b d) = 0 := by
  have hterm0 : ∀ (x y z w : Fin 12) (hx : x.val < 8) (hy : y.val < 8)
      (hz : z.val < 8) (hw : w.val < 8),
      ∑ e : Fin 12, sm1GenStruct x y e * sm1GenStruct e z w =
        ∑ e : Fin 8, su3GaugeAlgebra.f ⟨x.val, hx⟩ ⟨y.val, hy⟩ e *
          su3GaugeAlgebra.f e ⟨z.val, hz⟩ ⟨w.val, hw⟩ := by
    intro x y z w hx hy hz hw
    refine (Finset.sum_subset (Finset.subset_univ (Finset.univ.filter fun e : Fin 12 => e.val < 8))
      fun e _ he => ?_).symm.trans ?_
    · have hne : ¬e.val < 8 := by simpa using he
      rw [sm1GenStruct_zero_cross_su3 hx (fun h => hne h.2), zero_mul]
    · refine Finset.sum_bij (fun e he => ⟨e.val, (Finset.mem_filter.mp he).2⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
        (fun e _ => ⟨⟨e.val, by omega⟩, by simp [e.isLt], rfl⟩)
        (fun e he => by
          have he8 : e.val < 8 := (Finset.mem_filter.mp he).2
          simp [sm1GenStruct, hx, hy, he8, hz, hw])
  by_cases ha : a.val < 8
  · by_cases hb : b.val < 8 <;> by_cases hc : c.val < 8 <;> by_cases hd : d.val < 8
    · simp only [Finset.sum_add_distrib]
      rw [hterm0 a b c d ha hb hc hd, hterm0 b c a d hb hc ha hd, hterm0 c a b d hc ha hb hd]
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact su3GaugeAlgebra.jacobi ⟨a.val, ha⟩ ⟨b.val, hb⟩ ⟨c.val, hc⟩ ⟨d.val, hd⟩
    · refine Finset.sum_eq_zero fun e _ => ?_
      have h1' : sm1GenStruct a b e * sm1GenStruct e c d = 0 := by
        by_cases he : e.val < 8
        · rw [sm1GenStruct_zero_cross_su3 he (fun h => hd h.2), mul_zero]
        · rw [sm1GenStruct_zero_cross_su3 ha (fun h => he h.2), zero_mul]
      have h2' : sm1GenStruct b c e * sm1GenStruct e a d = 0 := by
        by_cases he : e.val < 8
        · rw [sm1GenStruct_zero_cross_su3 he (fun h => hd h.2), mul_zero]
        · rw [sm1GenStruct_zero_cross_su3 hb (fun h => he h.2), zero_mul]
      have h3' : sm1GenStruct c a e * sm1GenStruct e b d = 0 := by
        by_cases he : e.val < 8
        · rw [sm1GenStruct_zero_cross_su3 he (fun h => hd h.2), mul_zero]
        · rw [sm1GenStruct_cyclic c a e, sm1GenStruct_zero_cross_su3 ha (fun h => he h.1), zero_mul]
      rw [h1', h2', h3', add_zero, add_zero]
    · refine Finset.sum_eq_zero fun e _ => ?_
      have h1 : sm1GenStruct a b e * sm1GenStruct e c d = 0 := by
        by_cases he : e.val < 8
        · rw [sm1GenStruct_zero_cross_su3 he (fun h => hc h.1), mul_zero]
        · rw [sm1GenStruct_zero_cross_su3 ha (fun h => he h.2), zero_mul]
      have h2 : sm1GenStruct b c e * sm1GenStruct e a d = 0 := by
        rw [sm1GenStruct_zero_cross_su3 hb (fun h => hc h.1), zero_mul]
      have h3 : sm1GenStruct c a e * sm1GenStruct e b d = 0 := by
        rw [sm1GenStruct_cyclic c a e, sm1GenStruct_zero_cross_su3 ha (fun h => hc h.2), zero_mul]
      rw [h1, h2, h3, add_zero, add_zero]
    · refine Finset.sum_eq_zero fun e _ => ?_
      have h1 : sm1GenStruct a b e * sm1GenStruct e c d = 0 := by
        by_cases he : e.val < 8
        · rw [sm1GenStruct_zero_cross_su3 he (fun h => hc h.1), mul_zero]
        · rw [sm1GenStruct_zero_cross_su3 ha (fun h => he h.2), zero_mul]
      have h2 : sm1GenStruct b c e * sm1GenStruct e a d = 0 := by
        rw [sm1GenStruct_zero_cross_su3 hb (fun h => hc h.1), zero_mul]
      have h3 : sm1GenStruct c a e * sm1GenStruct e b d = 0 := by
        rw [sm1GenStruct_cyclic c a e, sm1GenStruct_zero_cross_su3 ha (fun h => hc h.2), zero_mul]
      rw [h1, h2, h3, add_zero, add_zero]
    · refine Finset.sum_eq_zero fun e _ => ?_
      have h1 : sm1GenStruct a b e * sm1GenStruct e c d = 0 := by
        rw [sm1GenStruct_zero_cross_su3 ha (fun h => hb h.1), zero_mul]
      have h2 : sm1GenStruct b c e * sm1GenStruct e a d = 0 := by
        by_cases he : e.val < 8
        · rw [sm1GenStruct_cyclic b c e, sm1GenStruct_cyclic c e b,
            sm1GenStruct_zero_cross_su3 he (fun h => hb h.1), zero_mul]
        · rw [sm1GenStruct_cyclic e a d, sm1GenStruct_zero_cross_su3 ha (fun h => he h.2), mul_zero]
      have h3 : sm1GenStruct c a e * sm1GenStruct e b d = 0 := by
        by_cases he : e.val < 8
        · rw [sm1GenStruct_zero_cross_su3 he (fun h => hb h.1), mul_zero]
        · rw [sm1GenStruct_cyclic c a e, sm1GenStruct_zero_cross_su3 ha (fun h => he h.1), zero_mul]
      rw [h1, h2, h3, add_zero, add_zero]
    · refine Finset.sum_eq_zero fun e _ => ?_
      have h1 : sm1GenStruct a b e * sm1GenStruct e c d = 0 := by
        rw [sm1GenStruct_zero_cross_su3 ha (fun h => hb h.1), zero_mul]
      have h2 : sm1GenStruct b c e * sm1GenStruct e a d = 0 := by
        by_cases he : e.val < 8
        · rw [sm1GenStruct_cyclic b c e, sm1GenStruct_cyclic c e b,
            sm1GenStruct_zero_cross_su3 he (fun h => hb h.1), zero_mul]
        · rw [sm1GenStruct_cyclic e a d, sm1GenStruct_zero_cross_su3 ha (fun h => he h.2), mul_zero]
      have h3 : sm1GenStruct c a e * sm1GenStruct e b d = 0 := by
        by_cases he : e.val < 8
        · rw [sm1GenStruct_zero_cross_su3 he (fun h => hb h.1), mul_zero]
        · rw [sm1GenStruct_cyclic c a e, sm1GenStruct_zero_cross_su3 ha (fun h => he h.1), zero_mul]
      rw [h1, h2, h3, add_zero, add_zero]
    · refine Finset.sum_eq_zero fun e _ => ?_
      have h1 : sm1GenStruct a b e * sm1GenStruct e c d = 0 := by
        rw [sm1GenStruct_zero_cross_su3 ha (fun h => hb h.1), zero_mul]
      have h2 : sm1GenStruct b c e * sm1GenStruct e a d = 0 := by
        by_cases he : e.val < 8
        · rw [sm1GenStruct_cyclic b c e, sm1GenStruct_cyclic c e b,
            sm1GenStruct_zero_cross_su3 he (fun h => hb h.1), zero_mul]
        · rw [sm1GenStruct_cyclic e a d, sm1GenStruct_zero_cross_su3 ha (fun h => he h.2), mul_zero]
      have h3 : sm1GenStruct c a e * sm1GenStruct e b d = 0 := by
        by_cases he : e.val < 8
        · rw [sm1GenStruct_zero_cross_su3 he (fun h => hb h.1), mul_zero]
        · rw [sm1GenStruct_cyclic c a e, sm1GenStruct_zero_cross_su3 ha (fun h => he h.1), zero_mul]
      rw [h1, h2, h3, add_zero, add_zero]
    · refine Finset.sum_eq_zero fun e _ => ?_
      have h1 : sm1GenStruct a b e * sm1GenStruct e c d = 0 := by
        rw [sm1GenStruct_zero_cross_su3 ha (fun h => hb h.1), zero_mul]
      have h2 : sm1GenStruct b c e * sm1GenStruct e a d = 0 := by
        by_cases he : e.val < 8
        · rw [sm1GenStruct_cyclic b c e, sm1GenStruct_cyclic c e b,
            sm1GenStruct_zero_cross_su3 he (fun h => hb h.1), zero_mul]
        · rw [sm1GenStruct_cyclic e a d, sm1GenStruct_zero_cross_su3 ha (fun h => he h.2), mul_zero]
      have h3 : sm1GenStruct c a e * sm1GenStruct e b d = 0 := by
        by_cases he : e.val < 8
        · rw [sm1GenStruct_zero_cross_su3 he (fun h => hb h.1), mul_zero]
        · rw [sm1GenStruct_cyclic c a e, sm1GenStruct_zero_cross_su3 ha (fun h => he h.1), zero_mul]
      rw [h1, h2, h3, add_zero, add_zero]
  · by_cases ha' : a.val < 11
    · have ha2 : 8 ≤ a.val ∧ a.val < 11 := by omega
      by_cases hb2 : 8 ≤ b.val ∧ b.val < 11
      · by_cases hc2 : 8 ≤ c.val ∧ c.val < 11
        · by_cases hd2 : 8 ≤ d.val ∧ d.val < 11
          · have hterm2 : ∀ (x y z w : Fin 12)
                (hx : 8 ≤ x.val ∧ x.val < 11) (hy : 8 ≤ y.val ∧ y.val < 11)
                (hz : 8 ≤ z.val ∧ z.val < 11) (hw : 8 ≤ w.val ∧ w.val < 11),
                ∑ e : Fin 12, sm1GenStruct x y e * sm1GenStruct e z w =
                  ∑ e : Fin 3, su2Struct ⟨x.val - 8, by omega⟩ ⟨y.val - 8, by omega⟩ e *
                    su2Struct e ⟨z.val - 8, by omega⟩ ⟨w.val - 8, by omega⟩ := by
              intro x y z w hx hy hz hw
              refine (Finset.sum_subset
                (Finset.subset_univ (Finset.univ.filter fun e : Fin 12 => 8 ≤ e.val ∧ e.val < 11))
                fun e _ he => ?_).symm.trans ?_
              · have hne : ¬(8 ≤ e.val ∧ e.val < 11) := by simpa using he
                rw [sm1GenStruct_zero_cross_su2 hx (fun h => hne h.2), zero_mul]
              · refine Finset.sum_bij (fun e he => ⟨e.val - 8, by have := (Finset.mem_filter.mp he).2; omega⟩)
                  (fun _ _ => Finset.mem_univ _)
                  (fun e₁ he₁ e₂ he₂ h => by
                    have h1 := (Finset.mem_filter.mp he₁).2
                    have h2 := (Finset.mem_filter.mp he₂).2
                    have hv : e₁.val - 8 = e₂.val - 8 := congrArg Fin.val h
                    apply Fin.ext; omega)
                  (fun e _ => ⟨⟨e.val + 8, by omega⟩, by simp; omega, by apply Fin.ext; simp⟩)
                  (fun e he => by
                    have he2 := (Finset.mem_filter.mp he).2
                    simp [sm1GenStruct, show ¬x.val < 8 by omega, show ¬e.val < 8 by omega,
                      hx.2, hy, he2, hz, hw])
            simp only [Finset.sum_add_distrib]
            rw [hterm2 a b c d ha2 hb2 hc2 hd2, hterm2 b c a d hb2 hc2 ha2 hd2,
              hterm2 c a b d hc2 ha2 hb2 hd2, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
            exact su2GaugeAlgebra.jacobi ⟨a.val - 8, by omega⟩ ⟨b.val - 8, by omega⟩
              ⟨c.val - 8, by omega⟩ ⟨d.val - 8, by omega⟩
          · refine Finset.sum_eq_zero fun e _ => ?_
            have h1 : sm1GenStruct a b e * sm1GenStruct e c d = 0 := by
              by_cases he : 8 ≤ e.val ∧ e.val < 11
              · rw [sm1GenStruct_zero_cross_su2 he (fun h => hd2 h.2), mul_zero]
              · rw [sm1GenStruct_zero_cross_su2 ha2 (fun h => he h.2), zero_mul]
            have h2 : sm1GenStruct b c e * sm1GenStruct e a d = 0 := by
              by_cases he : 8 ≤ e.val ∧ e.val < 11
              · rw [sm1GenStruct_zero_cross_su2 he (fun h => hd2 h.2), mul_zero]
              · rw [sm1GenStruct_zero_cross_su2 hb2 (fun h => he h.2), zero_mul]
            have h3 : sm1GenStruct c a e * sm1GenStruct e b d = 0 := by
              by_cases he : 8 ≤ e.val ∧ e.val < 11
              · rw [sm1GenStruct_zero_cross_su2 he (fun h => hd2 h.2), mul_zero]
              · rw [sm1GenStruct_cyclic c a e, sm1GenStruct_zero_cross_su2 ha2 (fun h => he h.1), zero_mul]
            rw [h1, h2, h3, add_zero, add_zero]
        · refine Finset.sum_eq_zero fun e _ => ?_
          have h1 : sm1GenStruct a b e * sm1GenStruct e c d = 0 := by
            by_cases he : 8 ≤ e.val ∧ e.val < 11
            · rw [sm1GenStruct_zero_cross_su2 he (fun h => hc2 h.1), mul_zero]
            · rw [sm1GenStruct_zero_cross_su2 ha2 (fun h => he h.2), zero_mul]
          have h2 : sm1GenStruct b c e * sm1GenStruct e a d = 0 := by
            rw [sm1GenStruct_zero_cross_su2 hb2 (fun h => hc2 h.1), zero_mul]
          have h3 : sm1GenStruct c a e * sm1GenStruct e b d = 0 := by
            rw [sm1GenStruct_cyclic c a e, sm1GenStruct_zero_cross_su2 ha2 (fun h => hc2 h.2), zero_mul]
          rw [h1, h2, h3, add_zero, add_zero]
      · refine Finset.sum_eq_zero fun e _ => ?_
        have h1 : sm1GenStruct a b e * sm1GenStruct e c d = 0 := by
          rw [sm1GenStruct_zero_cross_su2 ha2 (fun h => hb2 h.1), zero_mul]
        have h2 : sm1GenStruct b c e * sm1GenStruct e a d = 0 := by
          by_cases he : 8 ≤ e.val ∧ e.val < 11
          · rw [sm1GenStruct_cyclic b c e, sm1GenStruct_cyclic c e b,
              sm1GenStruct_zero_cross_su2 he (fun h => hb2 h.1), zero_mul]
          · rw [sm1GenStruct_cyclic e a d, sm1GenStruct_zero_cross_su2 ha2 (fun h => he h.2), mul_zero]
        have h3 : sm1GenStruct c a e * sm1GenStruct e b d = 0 := by
          by_cases he : 8 ≤ e.val ∧ e.val < 11
          · rw [sm1GenStruct_zero_cross_su2 he (fun h => hb2 h.1), mul_zero]
          · rw [sm1GenStruct_cyclic c a e, sm1GenStruct_zero_cross_su2 ha2 (fun h => he h.1), zero_mul]
        rw [h1, h2, h3, add_zero, add_zero]
    · have ha11 : a = 11 := Fin.ext (by omega)
      refine Finset.sum_eq_zero fun e _ => ?_
      rw [sm1GenStruct_zero_u1 ha11,
        sm1GenStruct_cyclic e a d, sm1GenStruct_zero_u1 ha11,
        sm1GenStruct_cyclic c a e, sm1GenStruct_zero_u1 ha11]
      ring

/-- Unscaled `GaugeAlgebra 12` for `SU(3)_C × SU(2)_L × U(1)_Y`. -/
def sm1GenGaugeAlgebra : GaugeAlgebra 12 where
  f := sm1GenStruct
  antisymm := sm1GenStruct_antisymm
  cyclic := sm1GenStruct_cyclic
  jacobi := sm1GenStruct_jacobi
  D := fun _ _ _ => 0
  leibniz := fun _ _ _ _ => by simp

/-- Distinct-coupling `GaugeAlgebra 12` scaling `SU(3)_C` by `gs`, `SU(2)_L` by `gw`, `U(1)_Y` by `0`. -/
def sm1GenScaledAlgebra (gs gw : ℝ) : GaugeAlgebra 12 where
  f := sm1GenScaledStruct gs gw
  antisymm := fun a b c => by
    unfold sm1GenScaledStruct
    by_cases ha : a.val < 8 <;> by_cases hb : b.val < 8
    · rw [if_pos ha, if_pos hb, sm1GenStruct_antisymm]; ring
    · rw [if_pos ha, if_neg hb]
      have h0 : sm1GenStruct a b c = 0 := sm1GenStruct_zero_cross_su3 ha (fun h => hb h.1)
      have h0' : sm1GenStruct b a c = 0 := by rw [sm1GenStruct_antisymm, h0, neg_zero]
      simp [h0, h0']
    · rw [if_neg ha, if_pos hb]
      have h0 : sm1GenStruct b a c = 0 := sm1GenStruct_zero_cross_su3 hb (fun h => ha h.1)
      have h0' : sm1GenStruct a b c = 0 := by rw [sm1GenStruct_antisymm, h0, neg_zero]
      simp [h0, h0']
    · by_cases ha' : a.val < 11 <;> by_cases hb' : b.val < 11
      · rw [if_neg ha, if_pos ha', if_neg hb, if_pos hb', sm1GenStruct_antisymm]; ring
      · have h0 : sm1GenStruct a b c = 0 :=
          sm1GenStruct_zero_cross_su2 ⟨by omega, ha'⟩ (fun h => hb' h.1.2)
        have h0' : sm1GenStruct b a c = 0 := by rw [sm1GenStruct_antisymm, h0, neg_zero]
        simp [ha, hb, ha', hb', h0, h0']
      · have h0 : sm1GenStruct b a c = 0 :=
          sm1GenStruct_zero_cross_su2 ⟨by omega, hb'⟩ (fun h => ha' h.1.2)
        have h0' : sm1GenStruct a b c = 0 := by rw [sm1GenStruct_antisymm, h0, neg_zero]
        simp [ha, hb, ha', hb', h0, h0']
      · simp [ha, hb, ha', hb']
  cyclic := fun a b c => by
    unfold sm1GenScaledStruct
    by_cases ha : a.val < 8 <;> by_cases hb : b.val < 8
    · rw [if_pos ha, if_pos hb, sm1GenStruct_cyclic]
    · have h0 : sm1GenStruct a b c = 0 := sm1GenStruct_zero_cross_su3 ha (fun h => hb h.1)
      have h0' : sm1GenStruct b c a = 0 := by rw [← sm1GenStruct_cyclic, h0]
      simp [ha, hb, h0, h0']
    · have h0 : sm1GenStruct b c a = 0 := sm1GenStruct_zero_cross_su3 hb (fun h => ha h.2)
      have h0' : sm1GenStruct a b c = 0 := by rw [sm1GenStruct_cyclic, h0]
      simp [ha, hb, h0, h0']
    · by_cases ha' : a.val < 11 <;> by_cases hb' : b.val < 11
      · rw [if_neg ha, if_pos ha', if_neg hb, if_pos hb', sm1GenStruct_cyclic]
      · have h0 : sm1GenStruct a b c = 0 :=
          sm1GenStruct_zero_cross_su2 ⟨by omega, ha'⟩ (fun h => hb' h.1.2)
        have h0' : sm1GenStruct b c a = 0 := by rw [← sm1GenStruct_cyclic, h0]
        simp [ha, hb, ha', hb', h0, h0']
      · have h0 : sm1GenStruct b c a = 0 :=
          sm1GenStruct_zero_cross_su2 ⟨by omega, hb'⟩ (fun h => ha' h.2.2)
        have h0' : sm1GenStruct a b c = 0 := by rw [sm1GenStruct_cyclic, h0]
        simp [ha, hb, ha', hb', h0, h0']
      · simp [ha, hb, ha', hb']
  jacobi := fun a b c d => by
    unfold sm1GenScaledStruct
    by_cases ha : a.val < 8
    · have : ∀ e : Fin 12,
          (if a.val < 8 then gs * sm1GenStruct a b e else if a.val < 11 then gw * sm1GenStruct a b e else 0) *
            (if e.val < 8 then gs * sm1GenStruct e c d else if e.val < 11 then gw * sm1GenStruct e c d else 0) +
          (if b.val < 8 then gs * sm1GenStruct b c e else if b.val < 11 then gw * sm1GenStruct b c e else 0) *
            (if e.val < 8 then gs * sm1GenStruct e a d else if e.val < 11 then gw * sm1GenStruct e a d else 0) +
          (if c.val < 8 then gs * sm1GenStruct c a e else if c.val < 11 then gw * sm1GenStruct c a e else 0) *
            (if e.val < 8 then gs * sm1GenStruct e b d else if e.val < 11 then gw * sm1GenStruct e b d else 0) =
          (gs * gs) * (sm1GenStruct a b e * sm1GenStruct e c d +
            sm1GenStruct b c e * sm1GenStruct e a d +
            sm1GenStruct c a e * sm1GenStruct e b d) := fun e => by
        by_cases hb : b.val < 8 <;> by_cases hc : c.val < 8 <;> by_cases he : e.val < 8
        · simp [ha, hb, hc, he]; ring
        · rw [sm1GenStruct_zero_cross_su3 ha (fun h => he h.2),
              sm1GenStruct_zero_cross_su3 hb (fun h => he h.2),
              sm1GenStruct_cyclic c a e, sm1GenStruct_zero_cross_su3 ha (fun h => he h.1)]
          simp
        · rw [sm1GenStruct_zero_cross_su3 he (fun h => hc h.1),
              sm1GenStruct_zero_cross_su3 hb (fun h => hc h.1),
              sm1GenStruct_cyclic c a e, sm1GenStruct_zero_cross_su3 ha (fun h => hc h.2)]
          simp
        · rw [sm1GenStruct_zero_cross_su3 ha (fun h => he h.2),
              sm1GenStruct_zero_cross_su3 hb (fun h => hc h.1),
              sm1GenStruct_cyclic c a e, sm1GenStruct_zero_cross_su3 ha (fun h => hc h.2)]
          simp
        · rw [sm1GenStruct_zero_cross_su3 ha (fun h => hb h.1),
              sm1GenStruct_cyclic b c e, sm1GenStruct_cyclic c e b,
              sm1GenStruct_zero_cross_su3 he (fun h => hb h.1),
              sm1GenStruct_zero_cross_su3 he (fun h => hb h.1)]
          rw [if_pos ha, if_pos he, if_pos hc]
          simp
        · rw [sm1GenStruct_zero_cross_su3 ha (fun h => hb h.1),
              sm1GenStruct_cyclic e a d, sm1GenStruct_zero_cross_su3 ha (fun h => he h.2),
              sm1GenStruct_cyclic c a e, sm1GenStruct_zero_cross_su3 ha (fun h => he h.1)]
          simp
        · rw [sm1GenStruct_zero_cross_su3 ha (fun h => hb h.1),
              sm1GenStruct_cyclic b c e, sm1GenStruct_cyclic c e b,
              sm1GenStruct_zero_cross_su3 he (fun h => hb h.1),
              sm1GenStruct_cyclic c a e, sm1GenStruct_zero_cross_su3 ha (fun h => hc h.2)]
          simp
        · rw [sm1GenStruct_zero_cross_su3 ha (fun h => hb h.1),
              sm1GenStruct_cyclic e a d, sm1GenStruct_zero_cross_su3 ha (fun h => he h.2),
              sm1GenStruct_cyclic c a e, sm1GenStruct_zero_cross_su3 ha (fun h => hc h.2)]
          simp
      simp_rw [this, ← Finset.mul_sum, sm1GenStruct_jacobi, mul_zero]
    · by_cases ha' : a.val < 11
      · have ha2 : 8 ≤ a.val ∧ a.val < 11 := by omega
        have : ∀ e : Fin 12,
            (if a.val < 8 then gs * sm1GenStruct a b e else if a.val < 11 then gw * sm1GenStruct a b e else 0) *
              (if e.val < 8 then gs * sm1GenStruct e c d else if e.val < 11 then gw * sm1GenStruct e c d else 0) +
            (if b.val < 8 then gs * sm1GenStruct b c e else if b.val < 11 then gw * sm1GenStruct b c e else 0) *
              (if e.val < 8 then gs * sm1GenStruct e a d else if e.val < 11 then gw * sm1GenStruct e a d else 0) +
            (if c.val < 8 then gs * sm1GenStruct c a e else if c.val < 11 then gw * sm1GenStruct c a e else 0) *
              (if e.val < 8 then gs * sm1GenStruct e b d else if e.val < 11 then gw * sm1GenStruct e b d else 0) =
            (gw * gw) * (sm1GenStruct a b e * sm1GenStruct e c d +
              sm1GenStruct b c e * sm1GenStruct e a d +
              sm1GenStruct c a e * sm1GenStruct e b d) := fun e => by
          by_cases hb2 : 8 ≤ b.val ∧ b.val < 11
          · by_cases hc2 : 8 ≤ c.val ∧ c.val < 11
            · by_cases he2 : 8 ≤ e.val ∧ e.val < 11
              · simp [ha, ha', hb2.2, hc2.2, he2.2,
                  show ¬b.val < 8 by omega, show ¬c.val < 8 by omega, show ¬e.val < 8 by omega]
                ring
              · rw [sm1GenStruct_zero_cross_su2 ha2 (fun h => he2 h.2),
                    sm1GenStruct_zero_cross_su2 hb2 (fun h => he2 h.2),
                    sm1GenStruct_cyclic c a e, sm1GenStruct_zero_cross_su2 ha2 (fun h => he2 h.1)]
                simp
            · rw [sm1GenStruct_zero_cross_su2 hb2 (fun h => hc2 h.1),
                  sm1GenStruct_cyclic c a e, sm1GenStruct_zero_cross_su2 ha2 (fun h => hc2 h.2)]
              by_cases he2 : 8 ≤ e.val ∧ e.val < 11
              · rw [sm1GenStruct_zero_cross_su2 he2 (fun h => hc2 h.1)]; simp
              · rw [sm1GenStruct_zero_cross_su2 ha2 (fun h => he2 h.2)]; simp
          · rw [sm1GenStruct_zero_cross_su2 ha2 (fun h => hb2 h.1)]
            by_cases he2 : 8 ≤ e.val ∧ e.val < 11
            · rw [sm1GenStruct_cyclic b c e, sm1GenStruct_cyclic c e b,
                sm1GenStruct_zero_cross_su2 he2 (fun h => hb2 h.1),
                sm1GenStruct_zero_cross_su2 he2 (fun h => hb2 h.1)]
              simp
            · rw [sm1GenStruct_cyclic e a d, sm1GenStruct_zero_cross_su2 ha2 (fun h => he2 h.2),
                sm1GenStruct_cyclic c a e, sm1GenStruct_zero_cross_su2 ha2 (fun h => he2 h.1)]
              simp
        simp_rw [this, ← Finset.mul_sum, sm1GenStruct_jacobi, mul_zero]
      · have ha11 : a = 11 := Fin.ext (by omega)
        refine Finset.sum_eq_zero fun e _ => ?_
        rw [sm1GenStruct_zero_u1 ha11,
          sm1GenStruct_cyclic e a d, sm1GenStruct_zero_u1 ha11,
          sm1GenStruct_cyclic c a e, sm1GenStruct_zero_u1 ha11]
        simp
  D := fun _ _ _ => 0
  leibniz := fun _ _ _ _ => by simp

/-- **Global real Faddeev–Popov invertibility for the full `SU(3)_C × SU(2)_L × U(1)_Y` gauge group**
with independent couplings `(gs, gw)` and arbitrary real `A_∥ : Fin 12 → ℝ` (for every `k ≠ 0`). -/
theorem sm1GenFpMat_det_ne_zero (gs gw : ℝ) {k : Fin 3 → ℝ} (hk : k ≠ 0) (A_par : Fin 12 → ℝ) :
    (ymFpMat (sm1GenScaledAlgebra gs gw) 1 k A_par).det ≠ 0 ∧
      IsUnit (ymFpMat (sm1GenScaledAlgebra gs gw) 1 k A_par) :=
  ⟨ymFpMat_det_ne_zero (sm1GenScaledAlgebra gs gw) 1 hk A_par,
    ymFpMat_isUnit (sm1GenScaledAlgebra gs gw) 1 hk A_par⟩

/-- **Exact Abelian `U(1)_Y` ghost-mass specialization (`a = 11`):**
the `B` row of the 12×12 FP matrix is identically `|k| δ_{11,b}` (free ghost mass `|k|²`). -/
theorem sm1GenU1Y_ghost_mass_eq (gs gw : ℝ) (k : Fin 3 → ℝ) (A_par : Fin 12 → ℝ) :
    ymFpMat (sm1GenScaledAlgebra gs gw) 1 k A_par 11 11 = Real.sqrt (vec3NormSq k) ∧
    (∀ b : Fin 12, b ≠ 11 → ymFpMat (sm1GenScaledAlgebra gs gw) 1 k A_par 11 b = 0) := by
  refine ⟨?_, fun b hb => ?_⟩
  · unfold ymFpMat ymFpAdMat sm1GenScaledAlgebra sm1GenScaledStruct; simp
  · unfold ymFpMat ymFpAdMat sm1GenScaledAlgebra sm1GenScaledStruct; simp [hb.symm]

/-- **Spurious imaginary Gribov zero in the `SU(2)_L` sector of the 12×12 coherent-state FP matrix:**
at `α_{10} = i |k| / (gw √2)`, `ymCohFpMat` has null vector `e_8 + i e_9` and `det = 0`. -/
theorem sm1GenCohFpMat_singular_imag_su2 (gs : ℝ) {gw : ℝ} (hgw : gw ≠ 0)
    {k : Fin 3 → ℝ} (_hk : k ≠ 0) :
    let α : Fin 12 → ℂ := fun a =>
      if a = 10 then Complex.I * ((Real.sqrt (vec3NormSq k) / (gw * Real.sqrt 2) : ℝ) : ℂ) else 0
    (ymCohFpMat (sm1GenScaledAlgebra gs gw) 1 k α).det = 0 := by
  intro α
  let c : ℝ := Real.sqrt (vec3NormSq k) / Real.sqrt 2
  let v : Fin 12 → ℂ := fun i => if i = 8 then 1 else if i = 9 then Complex.I else 0
  have hv_ne : v ≠ 0 := fun h => by have := congrFun h 8; simp [v] at this
  have hre0 : (fun a : Fin 12 => (α a).re) = fun _ => 0 := by
    funext a
    by_cases ha : a = 10
    · subst ha; dsimp only [α]; rw [if_pos rfl, Complex.I_mul_re, Complex.ofReal_im, neg_zero]
    · dsimp only [α]; rw [if_neg ha, Complex.zero_re]
  have him : ∀ a : Fin 12, (α a).im = if a = 10 then c / gw else 0 := fun a => by
    by_cases ha : a = 10
    · subst ha; dsimp only [α, c]
      rw [if_pos rfl, if_pos rfl, Complex.I_mul_im, Complex.ofReal_re, div_div, mul_comm]
    · dsimp only [α]; rw [if_neg ha, if_neg ha, Complex.zero_im]
  have hAdRe0 : ymFpAdMat (sm1GenScaledAlgebra gs gw) 1 (fun a => (α a).re) = 0 := by
    rw [hre0]; ext a b; simp [ymFpAdMat]
  have hAdIm : ∀ a b : Fin 12,
      ymFpAdMat (sm1GenScaledAlgebra gs gw) 1 (fun d => (α d).im) a b =
        sm1GenScaledStruct gs gw a 10 b * (c / gw) := fun a b => by
    unfold ymFpAdMat sm1GenScaledAlgebra
    simp only [one_mul, him, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  refine Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, hv_ne, ?_⟩
  ext a
  simp only [Matrix.mulVec, dotProduct, ymCohFpMat, hAdRe0, Matrix.map_zero, sub_zero,
    Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.map_apply, smul_eq_mul,
    hAdIm, Pi.zero_apply]
  have hsum : ∀ f : Fin 12 → ℂ, (∀ i, i ≠ 8 → i ≠ 9 → f i = 0) →
      ∑ i : Fin 12, f i = f 8 + f 9 := fun f hf => by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (8 : Fin 12)),
      ← Finset.add_sum_erase _ _ (by simp : (9 : Fin 12) ∈ Finset.univ.erase 8),
      Finset.sum_eq_zero fun i hi => hf i (by simp_all) (by simp_all), add_zero]
  rw [hsum _ fun i h8 h9 => by
    have hai : a ≠ i ∨ i ≠ 8 := Or.inr h8
    simp [v, h8, h9]]
  fin_cases a <;>
    simp [v, c, sm1GenScaledStruct, sm1GenStruct, su2Struct, epsZ] <;>
    field_simp [hgw] <;> ring_nf <;> simp [Complex.I_sq]

/-! ## Part 2 — 43-variable bosonic SM polynomial algebra `Sm1GenPoly` (`Fin 43`) -/

/-- `Sm1GenPoly := ℂ[k₀..k₂, G_{j,a}, W_{j,m}, B_j, φ_0..φ_3]` (43 real coordinates). -/
abbrev Sm1GenPoly : Type := MvPolynomial (Fin 43) ℂ

def sm1GenKCoord (j : Fin 3) : Fin 43 := ⟨j.val, by omega⟩
def sm1GenGCoord (j : Fin 3) (a : Fin 8) : Fin 43 := ⟨3 + 8 * j.val + a.val, by omega⟩
def sm1GenWCoord (j : Fin 3) (m : Fin 3) : Fin 43 := ⟨27 + 3 * j.val + m.val, by omega⟩
def sm1GenBCoord (j : Fin 3) : Fin 43 := ⟨36 + j.val, by omega⟩
def sm1GenPhiCoord (r : Fin 4) : Fin 43 := ⟨39 + r.val, by omega⟩

/-- Skew-symmetric `43 × 43` generator matrix of `SU(3)_C × SU(2)_L × U(1)_Y` on
`(k, G, W, B, φ)`. -/
def sm1GenBosGaussMat (a : Fin 12) : Matrix (Fin 43) (Fin 43) ℂ := fun i j =>
  if ha : a.val < 8 then
    if hi : 3 ≤ i.val ∧ i.val < 27 then
      if hj : 3 ≤ j.val ∧ j.val < 27 then
        if (i.val - 3) / 8 = (j.val - 3) / 8 then
          (su3GaugeAlgebra.f ⟨(i.val - 3) % 8, by omega⟩ ⟨(j.val - 3) % 8, by omega⟩
            ⟨a.val, ha⟩ : ℂ)
        else 0
      else 0
    else 0
  else if ha' : a.val < 11 then
    if hiW : 27 ≤ i.val ∧ i.val < 36 then
      if hjW : 27 ≤ j.val ∧ j.val < 36 then
        if (i.val - 27) / 3 = (j.val - 27) / 3 then
          (su2Struct ⟨(i.val - 27) % 3, by omega⟩ ⟨(j.val - 27) % 3, by omega⟩
            ⟨a.val - 8, by omega⟩ : ℂ)
        else 0
      else 0
    else if hiP : 39 ≤ i.val then
      if hjP : 39 ≤ j.val then
        (smQuatTgen ⟨a.val - 8, by omega⟩ ⟨i.val - 39, by omega⟩ ⟨j.val - 39, by omega⟩ : ℂ)
      else 0
    else 0
  else
    if hiP : 39 ≤ i.val then
      if hjP : 39 ≤ j.val then
        (-smQuatYgen ⟨i.val - 39, by omega⟩ ⟨j.val - 39, by omega⟩ : ℂ)
      else 0
    else 0

theorem sm1GenBosGaussMat_skew (a : Fin 12) (i j : Fin 43) :
    sm1GenBosGaussMat a j i = -sm1GenBosGaussMat a i j := by
  unfold sm1GenBosGaussMat
  by_cases ha : a.val < 8
  · simp only [ha, dite_true]
    by_cases hi : 3 ≤ i.val ∧ i.val < 27 <;> by_cases hj : 3 ≤ j.val ∧ j.val < 27
    · by_cases hsp : (i.val - 3) / 8 = (j.val - 3) / 8
      · rw [dif_pos hj, dif_pos hi, dif_pos hi, dif_pos hj, if_pos hsp.symm, if_pos hsp,
          su3GaugeAlgebra.antisymm]; push_cast; ring
      · rw [dif_pos hj, dif_pos hi, dif_pos hi, dif_pos hj, if_neg (Ne.symm hsp), if_neg hsp,
          neg_zero]
    · simp [hi, hj]
    · simp [hi, hj]
    · simp [hi, hj]
  · simp only [ha, dite_false]
    by_cases ha' : a.val < 11
    · simp only [ha', dite_true]
      by_cases hiW : 27 ≤ i.val ∧ i.val < 36 <;> by_cases hjW : 27 ≤ j.val ∧ j.val < 36
      · by_cases hsp : (i.val - 27) / 3 = (j.val - 27) / 3
        · rw [dif_pos hjW, dif_pos hiW, dif_pos hiW, dif_pos hjW, if_pos hsp.symm, if_pos hsp]
          change (su2GaugeAlgebra.f _ _ _ : ℂ) = -(su2GaugeAlgebra.f _ _ _ : ℂ)
          rw [su2GaugeAlgebra.antisymm]; push_cast; ring
        · rw [dif_pos hjW, dif_pos hiW, dif_pos hiW, dif_pos hjW, if_neg (Ne.symm hsp), if_neg hsp,
            neg_zero]
      · simp [hiW, hjW, show ¬39 ≤ i.val by omega]
      · simp [hiW, hjW, show ¬39 ≤ j.val by omega]
      · simp only [hiW, hjW, dite_false]
        by_cases hiP : 39 ≤ i.val <;> by_cases hjP : 39 ≤ j.val
        · rw [dif_pos hjP, dif_pos hiP, dif_pos hiP, dif_pos hjP, smQuatTgen_antisymm]; push_cast; ring
        · simp [hiP, hjP]
        · simp [hiP, hjP]
        · simp [hiP, hjP]
    · simp only [ha', dite_false]
      by_cases hiP : 39 ≤ i.val <;> by_cases hjP : 39 ≤ j.val
      · rw [dif_pos hjP, dif_pos hiP, dif_pos hiP, dif_pos hjP, smQuatYgen_antisymm]; push_cast; ring
      · simp [hiP, hjP]
      · simp [hiP, hjP]
      · simp [hiP, hjP]

/-- Bosonic Gauss derivation `D_a` on `Sm1GenPoly`. -/
def sm1GenBosGaussDer (a : Fin 12) : Derivation ℂ Sm1GenPoly Sm1GenPoly :=
  mvLinDer (sm1GenBosGaussMat a)

/-- Bosonic Gauss operator `G_a^bos` as an endomorphism of `Sm1GenPoly`. -/
def sm1GenBosGaussPoly (a : Fin 12) : Module.End ℂ Sm1GenPoly :=
  (sm1GenBosGaussDer a).toLinearMap

@[simp] theorem sm1GenBosGaussDer_k (a : Fin 12) (j : Fin 3) :
    sm1GenBosGaussDer a (X (sm1GenKCoord j)) = 0 := by
  unfold sm1GenBosGaussDer; rw [mvLinDer_X]
  refine Finset.sum_eq_zero fun l _ => ?_
  have hj := j.isLt
  unfold sm1GenBosGaussMat sm1GenKCoord
  simp [show ¬(3 ≤ j.val ∧ j.val < 27) by omega,
    show ¬(27 ≤ j.val ∧ j.val < 36) by omega, show ¬(39 ≤ j.val) by omega]

@[simp] theorem sm1GenBosGaussDer_B (a : Fin 12) (j : Fin 3) :
    sm1GenBosGaussDer a (X (sm1GenBCoord j)) = 0 := by
  unfold sm1GenBosGaussDer; rw [mvLinDer_X]
  refine Finset.sum_eq_zero fun l _ => ?_
  have hj := j.isLt
  unfold sm1GenBosGaussMat sm1GenBCoord
  simp [show ¬(3 ≤ 36 + j.val ∧ 36 + j.val < 27) by omega,
    show ¬(27 ≤ 36 + j.val ∧ 36 + j.val < 36) by omega, show ¬(39 ≤ 36 + j.val) by omega]

theorem sm1GenBosGaussDer_G (a : Fin 12) (j : Fin 3) (c : Fin 8) :
    sm1GenBosGaussDer a (X (sm1GenGCoord j c)) =
      ∑ d : Fin 8, (sm1GenStruct ⟨c.val, by omega⟩ ⟨d.val, by omega⟩ a : ℂ) •
        X (sm1GenGCoord j d) := by
  unfold sm1GenBosGaussDer; rw [mvLinDer_X]
  by_cases ha : a.val < 8
  · have hsub : Finset.univ.filter (fun l : Fin 43 => 3 + 8 * j.val ≤ l.val ∧ l.val < 3 + 8 * (j.val + 1)) ⊆
        Finset.univ := Finset.subset_univ _
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_bij (fun l hl => ⟨l.val - (3 + 8 * j.val), by
        have := (Finset.mem_filter.mp hl).2; omega⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun l₁ hl₁ l₂ hl₂ h => by
          have h1 := (Finset.mem_filter.mp hl₁).2
          have h2 := (Finset.mem_filter.mp hl₂).2
          have hv : l₁.val - (3 + 8 * j.val) = l₂.val - (3 + 8 * j.val) := congrArg Fin.val h
          apply Fin.ext; omega)
        (fun d _ => ⟨sm1GenGCoord j d, by simp [sm1GenGCoord]; omega,
          by apply Fin.ext; simp [sm1GenGCoord]⟩)
        (fun l hl => by
          have hl2 := (Finset.mem_filter.mp hl).2
          have hc := c.isLt; have hj := j.isLt
          simp [sm1GenBosGaussMat, sm1GenGCoord, sm1GenStruct, ha, hc,
            show 3 ≤ 3 + 8 * j.val + c.val ∧ 3 + 8 * j.val + c.val < 27 by omega,
            show 3 ≤ l.val ∧ l.val < 27 by omega,
            show (3 + 8 * j.val + c.val - 3) / 8 = (l.val - 3) / 8 by omega,
            show (3 + 8 * j.val + c.val - 3) % 8 = c.val by omega,
            show (l.val - 3) % 8 = l.val - (3 + 8 * j.val) by omega,
            show l.val - (3 + 8 * j.val) < 8 by omega]
          congr 1; congr 1; exact Fin.ext (by dsimp only; omega))
    · intro l _ hl
      have hne : ¬(3 + 8 * j.val ≤ l.val ∧ l.val < 3 + 8 * (j.val + 1)) := by simpa using hl
      have hc := c.isLt; have hj := j.isLt
      unfold sm1GenBosGaussMat sm1GenGCoord
      simp only [ha, dite_true,
        show 3 ≤ 3 + 8 * j.val + c.val ∧ 3 + 8 * j.val + c.val < 27 by omega]
      split_ifs <;> first | (exfalso; omega) | simp
  · have hRHS : ∀ d : Fin 8, sm1GenStruct ⟨c.val, by omega⟩ ⟨d.val, by omega⟩ a = 0 := fun d => by
      unfold sm1GenStruct; simp [c.isLt, d.isLt, ha]
    simp_rw [hRHS, Complex.ofReal_zero, zero_smul, Finset.sum_const_zero]
    refine Finset.sum_eq_zero fun l _ => ?_
    have hc := c.isLt; have hj := j.isLt
    unfold sm1GenBosGaussMat sm1GenGCoord
    simp [ha, show ¬(27 ≤ 3 + 8 * j.val + c.val ∧ 3 + 8 * j.val + c.val < 36) by omega,
      show ¬(39 ≤ 3 + 8 * j.val + c.val) by omega]

theorem sm1GenBosGaussDer_W (a : Fin 12) (j m : Fin 3) :
    sm1GenBosGaussDer a (X (sm1GenWCoord j m)) =
      ∑ n : Fin 3, (sm1GenStruct ⟨8 + m.val, by omega⟩ ⟨8 + n.val, by omega⟩ a : ℂ) •
        X (sm1GenWCoord j n) := by
  unfold sm1GenBosGaussDer; rw [mvLinDer_X]
  by_cases ha2 : 8 ≤ a.val ∧ a.val < 11
  · have hsub : Finset.univ.filter (fun l : Fin 43 => 27 + 3 * j.val ≤ l.val ∧ l.val < 27 + 3 * (j.val + 1)) ⊆
        Finset.univ := Finset.subset_univ _
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_bij (fun l hl => ⟨l.val - (27 + 3 * j.val), by
        have := (Finset.mem_filter.mp hl).2; omega⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun l₁ hl₁ l₂ hl₂ h => by
          have h1 := (Finset.mem_filter.mp hl₁).2
          have h2 := (Finset.mem_filter.mp hl₂).2
          have hv : l₁.val - (27 + 3 * j.val) = l₂.val - (27 + 3 * j.val) := congrArg Fin.val h
          apply Fin.ext; omega)
        (fun n _ => ⟨sm1GenWCoord j n, by simp [sm1GenWCoord]; omega,
          by apply Fin.ext; simp [sm1GenWCoord]⟩)
        (fun l hl => by
          have hl2 := (Finset.mem_filter.mp hl).2
          have hm := m.isLt; have hj := j.isLt
          simp [sm1GenBosGaussMat, sm1GenWCoord, sm1GenStruct,
            show ¬a.val < 8 by omega, ha2.2,
            show ¬(8 + m.val < 8) by omega,
            show 8 + m.val < 11 by omega,
            show 8 ≤ 8 + (l.val - (27 + 3 * j.val)) ∧ 8 + (l.val - (27 + 3 * j.val)) < 11 by omega,
            show 27 ≤ 27 + 3 * j.val + m.val ∧ 27 + 3 * j.val + m.val < 36 by omega,
            show 27 ≤ l.val ∧ l.val < 36 by omega,
            show (27 + 3 * j.val + m.val - 27) / 3 = (l.val - 27) / 3 by omega,
            show (27 + 3 * j.val + m.val - 27) % 3 = m.val by omega,
            show (l.val - 27) % 3 = l.val - (27 + 3 * j.val) by omega,
            show 8 ≤ a.val by omega]
          congr 1; congr 1; exact Fin.ext (by dsimp only; omega))
    · intro l _ hl
      have hne : ¬(27 + 3 * j.val ≤ l.val ∧ l.val < 27 + 3 * (j.val + 1)) := by simpa using hl
      have hm := m.isLt; have hj := j.isLt
      unfold sm1GenBosGaussMat sm1GenWCoord
      simp only [show ¬a.val < 8 by omega, ha2.2, dite_false, dite_true,
        show 27 ≤ 27 + 3 * j.val + m.val ∧ 27 + 3 * j.val + m.val < 36 by omega,
        show ¬(39 ≤ 27 + 3 * j.val + m.val) by omega]
      split_ifs <;> first | (exfalso; omega) | simp
  · have hRHS : ∀ n : Fin 3, sm1GenStruct ⟨8 + m.val, by omega⟩ ⟨8 + n.val, by omega⟩ a = 0 :=
      fun n => by
        unfold sm1GenStruct
        have ha' : a.val < 8 ∨ a.val = 11 := by omega
        rcases ha' with h | h <;> simp [h, show ¬(8 + m.val < 8) by omega,
          show 8 + m.val < 11 by omega, show ¬(8 ≤ a.val ∧ a.val < 11) by omega]
    simp_rw [hRHS, Complex.ofReal_zero, zero_smul, Finset.sum_const_zero]
    refine Finset.sum_eq_zero fun l _ => ?_
    have hm := m.isLt; have hj := j.isLt
    have ha' : a.val < 8 ∨ a.val = 11 := by omega
    unfold sm1GenBosGaussMat sm1GenWCoord
    rcases ha' with h | h <;> simp [h, show ¬(3 ≤ 27 + 3 * j.val + m.val ∧ 27 + 3 * j.val + m.val < 27) by omega,
      show ¬(39 ≤ 27 + 3 * j.val + m.val) by omega]

theorem sm1GenBosGaussDer_phi_su3 (a : Fin 12) (ha : a.val < 8) (r : Fin 4) :
    sm1GenBosGaussDer a (X (sm1GenPhiCoord r)) = 0 := by
  unfold sm1GenBosGaussDer; rw [mvLinDer_X]
  refine Finset.sum_eq_zero fun l _ => ?_
  unfold sm1GenBosGaussMat sm1GenPhiCoord
  have hr := r.isLt
  split_ifs <;> ((try dsimp only at *); (try omega); (try simp))

theorem sm1GenBosGaussDer_phi_su2 (a : Fin 12) (ha : 8 ≤ a.val ∧ a.val < 11) (r : Fin 4) :
    sm1GenBosGaussDer a (X (sm1GenPhiCoord r)) =
      ∑ s : Fin 4, (smQuatTgen ⟨a.val - 8, by omega⟩ r s : ℂ) • X (sm1GenPhiCoord s) := by
  unfold sm1GenBosGaussDer; rw [mvLinDer_X]
  have hsub : Finset.univ.filter (fun l : Fin 43 => 39 ≤ l.val) ⊆ Finset.univ :=
    Finset.subset_univ _
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_bij (fun l hl => ⟨l.val - 39, by have := (Finset.mem_filter.mp hl).2; omega⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun l₁ hl₁ l₂ hl₂ h => by
        have h1 := (Finset.mem_filter.mp hl₁).2
        have h2 := (Finset.mem_filter.mp hl₂).2
        have hv : l₁.val - 39 = l₂.val - 39 := congrArg Fin.val h
        apply Fin.ext; omega)
      (fun s _ => ⟨sm1GenPhiCoord s, by simp [sm1GenPhiCoord],
        by apply Fin.ext; simp [sm1GenPhiCoord]⟩)
      (fun l hl => by
        have hl2 : 39 ≤ l.val := (Finset.mem_filter.mp hl).2
        have hr := r.isLt
        simp [sm1GenBosGaussMat, sm1GenPhiCoord, show ¬a.val < 8 by omega, ha.2,
          show ¬(27 ≤ 39 + r.val ∧ 39 + r.val < 36) by omega, hl2])
  · intro l _ hl
    have hne : ¬39 ≤ l.val := by simpa using hl
    have hr := r.isLt
    unfold sm1GenBosGaussMat sm1GenPhiCoord
    split_ifs <;> ((try dsimp only at *); (try omega); (try simp))

theorem sm1GenBosGaussDer_phi_u1 (r : Fin 4) :
    sm1GenBosGaussDer 11 (X (sm1GenPhiCoord r)) =
      ∑ s : Fin 4, (-smQuatYgen r s : ℂ) • X (sm1GenPhiCoord s) := by
  unfold sm1GenBosGaussDer; rw [mvLinDer_X]
  have hsub : Finset.univ.filter (fun l : Fin 43 => 39 ≤ l.val) ⊆ Finset.univ :=
    Finset.subset_univ _
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_bij (fun l hl => ⟨l.val - 39, by have := (Finset.mem_filter.mp hl).2; omega⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun l₁ hl₁ l₂ hl₂ h => by
        have h1 := (Finset.mem_filter.mp hl₁).2
        have h2 := (Finset.mem_filter.mp hl₂).2
        have hv : l₁.val - 39 = l₂.val - 39 := congrArg Fin.val h
        apply Fin.ext; omega)
      (fun s _ => ⟨sm1GenPhiCoord s, by simp [sm1GenPhiCoord],
        by apply Fin.ext; simp [sm1GenPhiCoord]⟩)
      (fun l hl => by
        have hl2 : 39 ≤ l.val := (Finset.mem_filter.mp hl).2
        have hr := r.isLt
        simp [sm1GenBosGaussMat, sm1GenPhiCoord, hl2])
  · intro l _ hl
    have hne : ¬39 ≤ l.val := by simpa using hl
    have hr := r.isLt
    unfold sm1GenBosGaussMat sm1GenPhiCoord
    split_ifs <;> ((try dsimp only at *); (try omega); (try simp))

/-- Generic Jacobi identity consequence for ANY `GaugeAlgebra N`:
`∑_r f_{mpr} f_{rqa} + ∑_r f_{mrq} f_{rpa} = ∑_n f_{mna} f_{npq}`. -/
theorem gaugeAlgebra_jacobi_field {N : ℕ} (G : GaugeAlgebra N) (a m p q : Fin N) :
    (∑ r : Fin N, G.f m p r * G.f r q a) + (∑ r : Fin N, G.f m r q * G.f r p a) =
      ∑ n : Fin N, G.f m n a * G.f n p q := by
  have hJ := G.jacobi p q a m
  have h1 : ∀ r, G.f p q r * G.f r a m = G.f m r a * G.f r p q := fun r => by
    have hp : G.f p q r = G.f r p q := by rw [G.cyclic p q r, G.cyclic q r p]
    have ha : G.f r a m = G.f m r a := by rw [G.cyclic r a m, G.cyclic a m r]
    rw [hp, ha]; ring
  have h2 : ∀ r, G.f q a r * G.f r p m = -(G.f m p r * G.f r q a) := fun r => by
    have hq : G.f q a r = G.f r q a := by rw [G.cyclic q a r, G.cyclic a r q]
    have hp : G.f r p m = -G.f m p r := by rw [G.cyclic r p m, G.antisymm p m r]
    rw [hq, hp]; ring
  have h3 : ∀ r, G.f a p r * G.f r q m = -(G.f m r q * G.f r p a) := fun r => by
    have ha : G.f a p r = -G.f r p a := by rw [G.antisymm a p r, G.cyclic p a r, G.cyclic a r p]
    have hq : G.f r q m = G.f m r q := by rw [G.cyclic r q m, G.cyclic q m r]
    rw [ha, hq]; ring
  simp_rw [h1, h2, h3] at hJ
  simp only [Finset.sum_add_distrib, Finset.sum_neg_distrib] at hJ
  linarith

/-- Generic non-Abelian bosonic cross term `∑_{j,l} ε_{ijl} A_j^p A_l^q`. -/
def ncBosCross {N n : ℕ} (coord : Fin 3 → Fin N → Fin n) (i : Fin 3) (p : Fin N) :
    MvPolynomial (Fin n) ℂ :=
  ∑ j : Fin 3, ∑ l : Fin 3, (levi i j l : ℂ) • (X (coord j p) * X (coord l p))

/-- Generic non-Abelian field-strength commutator `(g/2) ∑_{p,q,j,l} f_{mpq} ε_{ijl} A_j^p A_l^q`. -/
def ncBosComm {N n : ℕ} (G : GaugeAlgebra N) (coord : Fin 3 → Fin N → Fin n)
    (g : ℝ) (i : Fin 3) (m : Fin N) : MvPolynomial (Fin n) ℂ :=
  ((g / 2 : ℝ) : ℂ) • ∑ p : Fin N, ∑ q : Fin N, ∑ j : Fin 3, ∑ l : Fin 3,
    ((G.f m p q * levi i j l : ℝ) : ℂ) • (X (coord j p) * X (coord l q))

/-- Generic non-Abelian field-strength component `F_i^m = (k × A^m)_i + (g/2) [A × A]_i^m`. -/
def ncBosField {N n : ℕ} (G : GaugeAlgebra N) (kCoord : Fin 3 → Fin n)
    (coord : Fin 3 → Fin N → Fin n) (g : ℝ) (i : Fin 3) (m : Fin N) : MvPolynomial (Fin n) ℂ :=
  (∑ j : Fin 3, ∑ l : Fin 3, (levi i j l : ℂ) • (X (kCoord j) * X (coord l m))) +
  ncBosComm G coord g i m

set_option maxHeartbeats 800000 in
-- Reason: Finset.sum_comm across 5-index generic GaugeAlgebra Jacobi identity
/-- **Universal non-Abelian field-strength covariance** for ANY `GaugeAlgebra N`
(reused verbatim for both `SU(3)_C` gluons and `SU(2)_L` weak bosons; zero `decide` on `Fin 8`!). -/
theorem ncBosField_der_cov {N n : ℕ} (G : GaugeAlgebra N)
    (D : Derivation ℂ (MvPolynomial (Fin n) ℂ) (MvPolynomial (Fin n) ℂ))
    (kCoord : Fin 3 → Fin n) (coord : Fin 3 → Fin N → Fin n)
    (a : Fin N) (g : ℝ) (i m : Fin 3) (idx : Fin N)
    (hDk : ∀ j : Fin 3, D (X (kCoord j)) = 0)
    (hDA : ∀ j : Fin 3, ∀ x : Fin N,
      D (X (coord j x)) = ∑ y : Fin N, (G.f x y a : ℂ) • X (coord j y)) :
    D (ncBosField G kCoord coord g i idx) =
      ∑ y : Fin N, (G.f idx y a : ℂ) • ncBosField G kCoord coord g i y := by
  have hcross : D (∑ j : Fin 3, ∑ l : Fin 3, (levi i j l : ℂ) •
        (X (kCoord j) * X (coord l idx))) =
      ∑ y : Fin N, (G.f idx y a : ℂ) •
        (∑ j : Fin 3, ∑ l : Fin 3, (levi i j l : ℂ) • (X (kCoord j) * X (coord l y))) := by
    simp only [map_sum, Derivation.map_smul, Derivation.leibniz, hDk, hDA, smul_eq_mul,
      mul_zero, Finset.mul_sum, Finset.smul_sum, mul_smul_comm, smul_smul, smul_add, add_zero]
    calc ∑ j : Fin 3, ∑ l : Fin 3, ∑ y : Fin N,
            ((levi i j l : ℂ) * (G.f idx y a : ℂ)) •
              ((X (kCoord j) : MvPolynomial (Fin n) ℂ) * (X (coord l y) : MvPolynomial (Fin n) ℂ))
        = ∑ j : Fin 3, ∑ y : Fin N, ∑ l : Fin 3,
            ((levi i j l : ℂ) * (G.f idx y a : ℂ)) •
              ((X (kCoord j) : MvPolynomial (Fin n) ℂ) * (X (coord l y) : MvPolynomial (Fin n) ℂ)) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ y : Fin N, ∑ j : Fin 3, ∑ l : Fin 3,
            ((levi i j l : ℂ) * (G.f idx y a : ℂ)) •
              ((X (kCoord j) : MvPolynomial (Fin n) ℂ) * (X (coord l y) : MvPolynomial (Fin n) ℂ)) :=
            Finset.sum_comm
      _ = ∑ y : Fin N, ∑ j : Fin 3, ∑ l : Fin 3,
            ((G.f idx y a : ℂ) * (levi i j l : ℂ)) •
              ((X (kCoord j) : MvPolynomial (Fin n) ℂ) * (X (coord l y) : MvPolynomial (Fin n) ℂ)) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
              Finset.sum_congr rfl fun _ _ => by rw [mul_comm]
  have hcomm : D (ncBosComm G coord g i idx) =
      ∑ y : Fin N, (G.f idx y a : ℂ) • ncBosComm G coord g i y := by
    unfold ncBosComm
    simp only [Derivation.map_smul, map_sum, Derivation.leibniz, hDA, smul_eq_mul,
      Finset.smul_sum, Finset.mul_sum, mul_smul_comm, smul_add, smul_smul]
    simp_rw [Finset.sum_add_distrib]
    have hLHS1 :
        ∑ p : Fin N, ∑ q : Fin N, ∑ j : Fin 3, ∑ l : Fin 3, ∑ y : Fin N,
          (((g / 2 : ℝ) : ℂ) * (((G.f idx p q * levi i j l : ℝ) : ℂ) * (G.f q y a : ℂ))) •
            ((X (coord j p) : MvPolynomial (Fin n) ℂ) * (X (coord l y) : MvPolynomial (Fin n) ℂ)) =
        ∑ j : Fin 3, ∑ l : Fin 3, ∑ p : Fin N, ∑ y : Fin N,
          (((g / 2 : ℝ) : ℂ) * (levi i j l : ℂ) *
            (∑ q : Fin N, (G.f idx p q : ℂ) * (G.f q y a : ℂ))) •
            ((X (coord j p) : MvPolynomial (Fin n) ℂ) * (X (coord l y) : MvPolynomial (Fin n) ℂ)) := by
      trans ∑ j : Fin 3, ∑ l : Fin 3, ∑ p : Fin N, ∑ y : Fin N, ∑ q : Fin N,
          (((g / 2 : ℝ) : ℂ) * (((G.f idx p q * levi i j l : ℝ) : ℂ) * (G.f q y a : ℂ))) •
            ((X (coord j p) : MvPolynomial (Fin n) ℂ) * (X (coord l y) : MvPolynomial (Fin n) ℂ))
      · calc ∑ p, ∑ q, ∑ j, ∑ l, ∑ y, _
            = ∑ p, ∑ j, ∑ q, ∑ l, ∑ y, _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ j, ∑ p, ∑ q, ∑ l, ∑ y, _ := Finset.sum_comm
          _ = ∑ j, ∑ p, ∑ l, ∑ q, ∑ y, _ :=
                Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ j, ∑ l, ∑ p, ∑ q, ∑ y, _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ j, ∑ l, ∑ p, ∑ y, ∑ q, _ :=
                Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
                  Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      · refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ =>
          Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun y _ => ?_
        rw [← Finset.sum_smul, Finset.mul_sum]
        congr 1; refine Finset.sum_congr rfl fun q _ => by push_cast; ring
    have hLHS2 :
        ∑ p : Fin N, ∑ q : Fin N, ∑ j : Fin 3, ∑ l : Fin 3, ∑ y : Fin N,
          (((g / 2 : ℝ) : ℂ) * (((G.f idx p q * levi i j l : ℝ) : ℂ) * (G.f p y a : ℂ))) •
            ((X (coord l q) : MvPolynomial (Fin n) ℂ) * (X (coord j y) : MvPolynomial (Fin n) ℂ)) =
        ∑ j : Fin 3, ∑ l : Fin 3, ∑ y : Fin N, ∑ q : Fin N,
          (((g / 2 : ℝ) : ℂ) * (levi i j l : ℂ) *
            (∑ p : Fin N, (G.f idx p q : ℂ) * (G.f p y a : ℂ))) •
            ((X (coord j y) : MvPolynomial (Fin n) ℂ) * (X (coord l q) : MvPolynomial (Fin n) ℂ)) := by
      trans ∑ j : Fin 3, ∑ l : Fin 3, ∑ y : Fin N, ∑ q : Fin N, ∑ p : Fin N,
          (((g / 2 : ℝ) : ℂ) * (((G.f idx p q * levi i j l : ℝ) : ℂ) * (G.f p y a : ℂ))) •
            ((X (coord j y) : MvPolynomial (Fin n) ℂ) * (X (coord l q) : MvPolynomial (Fin n) ℂ))
      · trans ∑ p : Fin N, ∑ q : Fin N, ∑ j : Fin 3, ∑ l : Fin 3, ∑ y : Fin N,
            (((g / 2 : ℝ) : ℂ) * (((G.f idx p q * levi i j l : ℝ) : ℂ) * (G.f p y a : ℂ))) •
              ((X (coord j y) : MvPolynomial (Fin n) ℂ) * (X (coord l q) : MvPolynomial (Fin n) ℂ))
        · refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ =>
            Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ =>
              Finset.sum_congr rfl fun y _ => ?_
          rw [mul_comm (X (coord l q) : MvPolynomial (Fin n) ℂ) (X (coord j y) : MvPolynomial (Fin n) ℂ)]
        · calc ∑ p, ∑ q, ∑ j, ∑ l, ∑ y, _
              = ∑ p, ∑ j, ∑ q, ∑ l, ∑ y, _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            _ = ∑ j, ∑ p, ∑ q, ∑ l, ∑ y, _ := Finset.sum_comm
            _ = ∑ j, ∑ p, ∑ l, ∑ q, ∑ y, _ :=
                  Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            _ = ∑ j, ∑ l, ∑ p, ∑ q, ∑ y, _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            _ = ∑ j, ∑ l, ∑ p, ∑ y, ∑ q, _ :=
                  Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
                    Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            _ = ∑ j, ∑ l, ∑ y, ∑ p, ∑ q, _ :=
                  Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            _ = ∑ j, ∑ l, ∑ y, ∑ q, ∑ p, _ :=
                  Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
                    Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      · refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ =>
          Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun q _ => ?_
        rw [← Finset.sum_smul, Finset.mul_sum]
        congr 1; refine Finset.sum_congr rfl fun p _ => by push_cast; ring
    have hRHS :
        ∑ y : Fin N, ∑ p : Fin N, ∑ q : Fin N, ∑ j : Fin 3, ∑ l : Fin 3,
          ((G.f idx y a : ℂ) * (((g / 2 : ℝ) : ℂ) * ((G.f y p q * levi i j l : ℝ) : ℂ))) •
            ((X (coord j p) : MvPolynomial (Fin n) ℂ) * (X (coord l q) : MvPolynomial (Fin n) ℂ)) =
        ∑ j : Fin 3, ∑ l : Fin 3, ∑ p : Fin N, ∑ q : Fin N,
          (((g / 2 : ℝ) : ℂ) * (levi i j l : ℂ) *
            (∑ y : Fin N, (G.f idx y a : ℂ) * (G.f y p q : ℂ))) •
            ((X (coord j p) : MvPolynomial (Fin n) ℂ) * (X (coord l q) : MvPolynomial (Fin n) ℂ)) := by
      trans ∑ j : Fin 3, ∑ l : Fin 3, ∑ p : Fin N, ∑ q : Fin N, ∑ y : Fin N,
          ((G.f idx y a : ℂ) * (((g / 2 : ℝ) : ℂ) * ((G.f y p q * levi i j l : ℝ) : ℂ))) •
            ((X (coord j p) : MvPolynomial (Fin n) ℂ) * (X (coord l q) : MvPolynomial (Fin n) ℂ))
      · calc ∑ y, ∑ p, ∑ q, ∑ j, ∑ l, _
            = ∑ p, ∑ y, ∑ q, ∑ j, ∑ l, _ := Finset.sum_comm
          _ = ∑ p, ∑ q, ∑ y, ∑ j, ∑ l, _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ p, ∑ q, ∑ j, ∑ y, ∑ l, _ :=
                Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ p, ∑ q, ∑ j, ∑ l, ∑ y, _ :=
                Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
                  Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ p, ∑ j, ∑ q, ∑ l, ∑ y, _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ j, ∑ p, ∑ q, ∑ l, ∑ y, _ := Finset.sum_comm
          _ = ∑ j, ∑ p, ∑ l, ∑ q, ∑ y, _ :=
                Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ j, ∑ l, ∑ p, ∑ q, ∑ y, _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      · refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ =>
          Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
        rw [← Finset.sum_smul, Finset.mul_sum]
        congr 1; refine Finset.sum_congr rfl fun y _ => by push_cast; ring
    have hL1 : (∑ p : Fin N, ∑ q : Fin N, ∑ j : Fin 3, ∑ l : Fin 3, ∑ y : Fin N,
          (((g / 2 : ℝ) : ℂ) * ((G.f idx p q * levi i j l : ℝ) : ℂ) * (G.f q y a : ℂ)) •
            ((X (coord j p) : MvPolynomial (Fin n) ℂ) * (X (coord l y) : MvPolynomial (Fin n) ℂ))) =
        ∑ j : Fin 3, ∑ l : Fin 3, ∑ p : Fin N, ∑ y : Fin N,
          (((g / 2 : ℝ) : ℂ) * (levi i j l : ℂ) *
            (∑ q : Fin N, (G.f idx p q : ℂ) * (G.f q y a : ℂ))) •
            ((X (coord j p) : MvPolynomial (Fin n) ℂ) * (X (coord l y) : MvPolynomial (Fin n) ℂ)) := by
      simpa only [mul_assoc] using hLHS1
    have hL2 : (∑ p : Fin N, ∑ q : Fin N, ∑ j : Fin 3, ∑ l : Fin 3, ∑ y : Fin N,
          (((g / 2 : ℝ) : ℂ) * ((G.f idx p q * levi i j l : ℝ) : ℂ) * (G.f p y a : ℂ)) •
            ((X (coord l q) : MvPolynomial (Fin n) ℂ) * (X (coord j y) : MvPolynomial (Fin n) ℂ))) =
        ∑ j : Fin 3, ∑ l : Fin 3, ∑ y : Fin N, ∑ q : Fin N,
          (((g / 2 : ℝ) : ℂ) * (levi i j l : ℂ) *
            (∑ p : Fin N, (G.f idx p q : ℂ) * (G.f p y a : ℂ))) •
            ((X (coord j y) : MvPolynomial (Fin n) ℂ) * (X (coord l q) : MvPolynomial (Fin n) ℂ)) := by
      simpa only [mul_assoc] using hLHS2
    have hR' : (∑ y : Fin N, ∑ p : Fin N, ∑ q : Fin N, ∑ j : Fin 3, ∑ l : Fin 3,
          ((G.f idx y a : ℂ) * ((g / 2 : ℝ) : ℂ) * ((G.f y p q * levi i j l : ℝ) : ℂ)) •
            ((X (coord j p) : MvPolynomial (Fin n) ℂ) * (X (coord l q) : MvPolynomial (Fin n) ℂ))) =
        ∑ j : Fin 3, ∑ l : Fin 3, ∑ p : Fin N, ∑ q : Fin N,
          (((g / 2 : ℝ) : ℂ) * (levi i j l : ℂ) *
            (∑ y : Fin N, (G.f idx y a : ℂ) * (G.f y p q : ℂ))) •
            ((X (coord j p) : MvPolynomial (Fin n) ℂ) * (X (coord l q) : MvPolynomial (Fin n) ℂ)) := by
      simpa only [mul_assoc] using hRHS
    rw [hL1, hL2, hRHS, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [← add_smul]; congr 1
    have hJ : (∑ r : Fin N, (G.f idx p r : ℂ) * (G.f r q a : ℂ)) +
        (∑ r : Fin N, (G.f idx r q : ℂ) * (G.f r p a : ℂ)) =
        ∑ y : Fin N, (G.f idx y a : ℂ) * (G.f y p q : ℂ) := by
      exact_mod_cast gaugeAlgebra_jacobi_field G a idx p q
    linear_combination ((g / 2 : ℝ) : ℂ) * (levi i j l : ℂ) * hJ
  unfold ncBosField
  rw [map_add, hcross, hcomm, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun y _ => (smul_add _ _ _).symm

/-- Exact bosonic Gauss Lie bracket `[G_a^bos, G_b^bos] = ∑_c f_{abc} G_c^bos` on `Sm1GenPoly`
(splits block-diagonally across `SU(3)_C`, `SU(2)_L`, and `U(1)_Y`; zero `decide` on `Fin 8`!). -/
theorem sm1GenBosGaussPoly_bracket (a b : Fin 12) :
    sm1GenBosGaussPoly a * sm1GenBosGaussPoly b - sm1GenBosGaussPoly b * sm1GenBosGaussPoly a =
      ∑ c : Fin 12, (sm1GenGaugeAlgebra.f a b c : ℂ) • sm1GenBosGaussPoly c := by
  have hD : derComm (sm1GenBosGaussDer a) (sm1GenBosGaussDer b) =
      ∑ c : Fin 12, (sm1GenStruct a b c : ℂ) • sm1GenBosGaussDer c := by
    refine mvPoly_der_eq_of_X _ _ fun i => ?_
    rw [derComm_apply, der_sum_apply]
    by_cases hk : i.val < 3
    · have hi : i = sm1GenKCoord ⟨i.val, hk⟩ := Fin.ext rfl
      rw [hi]; simp
    · by_cases hG : i.val < 27
      · have hi : i = sm1GenGCoord ⟨(i.val - 3) / 8, by omega⟩ ⟨(i.val - 3) % 8, by omega⟩ :=
          Fin.ext (by simp [sm1GenGCoord]; omega)
        rw [hi]
        simp only [Derivation.smul_apply, sm1GenBosGaussDer_G, map_sum, Derivation.map_smul,
          Finset.smul_sum, smul_smul]
        rw [Finset.sum_comm (f := fun (d e : Fin 8) =>
            ((sm1GenStruct ⟨(i.val - 3) % 8, by omega⟩ ⟨d.val, by omega⟩ b : ℂ) *
              (sm1GenStruct ⟨d.val, by omega⟩ ⟨e.val, by omega⟩ a : ℂ)) •
              X (sm1GenGCoord ⟨(i.val - 3) / 8, by omega⟩ e)),
          Finset.sum_comm (f := fun (d e : Fin 8) =>
            ((sm1GenStruct ⟨(i.val - 3) % 8, by omega⟩ ⟨d.val, by omega⟩ a : ℂ) *
              (sm1GenStruct ⟨d.val, by omega⟩ ⟨e.val, by omega⟩ b : ℂ)) •
              X (sm1GenGCoord ⟨(i.val - 3) / 8, by omega⟩ e)),
          Finset.sum_comm (f := fun (c : Fin 12) (e : Fin 8) =>
            ((sm1GenStruct a b c : ℂ) *
              (sm1GenStruct ⟨(i.val - 3) % 8, by omega⟩ ⟨e.val, by omega⟩ c : ℂ)) •
              X (sm1GenGCoord ⟨(i.val - 3) / 8, by omega⟩ e)),
          ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [← Finset.sum_smul, ← Finset.sum_smul, ← Finset.sum_smul, ← sub_smul]
        congr 1
        by_cases ha : a.val < 8 <;> by_cases hb : b.val < 8
        · have hsub : ∑ c : Fin 12, (sm1GenStruct a b c : ℂ) *
              (sm1GenStruct ⟨(i.val - 3) % 8, by omega⟩ ⟨e.val, by omega⟩ c : ℂ) =
            ∑ c : Fin 8, (su3GaugeAlgebra.f ⟨a.val, ha⟩ ⟨b.val, hb⟩ c : ℂ) *
              (su3GaugeAlgebra.f ⟨(i.val - 3) % 8, by omega⟩ ⟨e.val, by omega⟩ c : ℂ) := by
            refine (Finset.sum_subset
              (Finset.subset_univ (Finset.univ.filter fun c : Fin 12 => c.val < 8))
              fun c _ hc => ?_).symm.trans ?_
            · have : ¬c.val < 8 := by simpa using hc
              rw [sm1GenStruct_zero_cross_su3 ha (fun h => this h.2)]; simp
            · refine Finset.sum_bij (fun c hc => (⟨c.val, (Finset.mem_filter.mp hc).2⟩ : Fin 8))
                (fun _ _ => Finset.mem_univ _)
                (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
                (fun c _ => ⟨⟨c.val, by omega⟩, by simp [c.isLt], rfl⟩)
                (fun c hc => by
                  have hc8 : c.val < 8 := (Finset.mem_filter.mp hc).2
                  rw [sm1GenStruct_of_lt8 ha hb hc8,
                    sm1GenStruct_of_lt8 (show (i.val - 3) % 8 < 8 by omega) e.isLt hc8])
          rw [hsub]
          have hreal : (∑ d : Fin 8, su3GaugeAlgebra.f ⟨(i.val - 3) % 8, by omega⟩ d ⟨b.val, hb⟩ *
                su3GaugeAlgebra.f d ⟨e.val, by omega⟩ ⟨a.val, ha⟩) -
              (∑ d : Fin 8, su3GaugeAlgebra.f ⟨(i.val - 3) % 8, by omega⟩ d ⟨a.val, ha⟩ *
                su3GaugeAlgebra.f d ⟨e.val, by omega⟩ ⟨b.val, hb⟩) =
              ∑ c : Fin 8, su3GaugeAlgebra.f ⟨a.val, ha⟩ ⟨b.val, hb⟩ c *
                su3GaugeAlgebra.f ⟨(i.val - 3) % 8, by omega⟩ ⟨e.val, by omega⟩ c := by
            have hJ := gaugeAlgebra_jacobi_field su3GaugeAlgebra ⟨b.val, hb⟩
              ⟨(i.val - 3) % 8, by omega⟩ ⟨e.val, by omega⟩ ⟨a.val, ha⟩
            have hS : ∀ r : Fin 8,
                su3GaugeAlgebra.f ⟨(i.val - 3) % 8, by omega⟩ ⟨e.val, by omega⟩ r *
                  su3GaugeAlgebra.f r ⟨a.val, ha⟩ ⟨b.val, hb⟩ =
                su3GaugeAlgebra.f ⟨a.val, ha⟩ ⟨b.val, hb⟩ r *
                  su3GaugeAlgebra.f ⟨(i.val - 3) % 8, by omega⟩ ⟨e.val, by omega⟩ r := fun r => by
              rw [su3GaugeAlgebra.cyclic r ⟨a.val, ha⟩ ⟨b.val, hb⟩]; ring
            simp_rw [hS] at hJ
            linarith
          have hL1 : ∀ d : Fin 8,
              sm1GenStruct ⟨(i.val - 3) % 8, by omega⟩ ⟨d.val, by omega⟩ a =
                su3GaugeAlgebra.f ⟨(i.val - 3) % 8, by omega⟩ d ⟨a.val, ha⟩ := fun d =>
            sm1GenStruct_of_lt8 (show (i.val - 3) % 8 < 8 by omega) d.isLt ha
          have hL2 : ∀ d : Fin 8,
              sm1GenStruct ⟨d.val, by omega⟩ ⟨e.val, by omega⟩ b =
                su3GaugeAlgebra.f d ⟨e.val, by omega⟩ ⟨b.val, hb⟩ := fun d =>
            sm1GenStruct_of_lt8 d.isLt e.isLt hb
          have hL3 : ∀ d : Fin 8,
              sm1GenStruct ⟨(i.val - 3) % 8, by omega⟩ ⟨d.val, by omega⟩ b =
                su3GaugeAlgebra.f ⟨(i.val - 3) % 8, by omega⟩ d ⟨b.val, hb⟩ := fun d =>
            sm1GenStruct_of_lt8 (show (i.val - 3) % 8 < 8 by omega) d.isLt hb
          have hL4 : ∀ d : Fin 8,
              sm1GenStruct ⟨d.val, by omega⟩ ⟨e.val, by omega⟩ a =
                su3GaugeAlgebra.f d ⟨e.val, by omega⟩ ⟨a.val, ha⟩ := fun d =>
            sm1GenStruct_of_lt8 d.isLt e.isLt ha
          simp_rw [hL1, hL2, hL3, hL4]
          have hC : (∑ d : Fin 8, (su3GaugeAlgebra.f ⟨(i.val - 3) % 8, by omega⟩ d ⟨b.val, hb⟩ : ℂ) *
                (su3GaugeAlgebra.f d ⟨e.val, by omega⟩ ⟨a.val, ha⟩ : ℂ)) -
              (∑ d : Fin 8, (su3GaugeAlgebra.f ⟨(i.val - 3) % 8, by omega⟩ d ⟨a.val, ha⟩ : ℂ) *
                (su3GaugeAlgebra.f d ⟨e.val, by omega⟩ ⟨b.val, hb⟩ : ℂ)) =
              ∑ c : Fin 8, (su3GaugeAlgebra.f ⟨a.val, ha⟩ ⟨b.val, hb⟩ c : ℂ) *
                (su3GaugeAlgebra.f ⟨(i.val - 3) % 8, by omega⟩ ⟨e.val, by omega⟩ c : ℂ) := by
            exact_mod_cast hreal
          exact hC
        · have h0b : ∀ d : Fin 8, sm1GenStruct ⟨d.val, by omega⟩ ⟨e.val, by omega⟩ b = 0 :=
            fun d => by unfold sm1GenStruct; simp [hb]
          have h0b' : ∀ d : Fin 8,
              sm1GenStruct ⟨(i.val - 3) % 8, by omega⟩ ⟨d.val, by omega⟩ b = 0 :=
            fun d => by unfold sm1GenStruct; simp [hb]
          have h0ab : ∀ c : Fin 12, sm1GenStruct a b c = 0 := fun c =>
            sm1GenStruct_zero_cross_su3 ha (fun h => hb h.1)
          simp [h0b, h0b', h0ab]
        · have h0a : ∀ d : Fin 8, sm1GenStruct ⟨d.val, by omega⟩ ⟨e.val, by omega⟩ a = 0 :=
            fun d => by unfold sm1GenStruct; simp [ha]
          have h0a' : ∀ d : Fin 8,
              sm1GenStruct ⟨(i.val - 3) % 8, by omega⟩ ⟨d.val, by omega⟩ a = 0 :=
            fun d => by unfold sm1GenStruct; simp [ha]
          have h0ab : ∀ c : Fin 12, sm1GenStruct a b c = 0 := fun c => by
            rw [sm1GenStruct_antisymm, sm1GenStruct_zero_cross_su3 hb (fun h => ha h.1), neg_zero]
          simp [h0a, h0a', h0ab]
        · have h0a : ∀ d : Fin 8, sm1GenStruct ⟨d.val, by omega⟩ ⟨e.val, by omega⟩ a = 0 :=
            fun d => by unfold sm1GenStruct; simp [ha]
          have h0b : ∀ d : Fin 8, sm1GenStruct ⟨d.val, by omega⟩ ⟨e.val, by omega⟩ b = 0 :=
            fun d => by unfold sm1GenStruct; simp [hb]
          have h0c : ∀ c : Fin 12, c.val < 8 → sm1GenStruct a b c = 0 := fun c hc => by
            rw [sm1GenStruct_cyclic, sm1GenStruct_cyclic,
              sm1GenStruct_zero_cross_su3 hc (fun h => ha h.1)]
          have hRHS0 : ∀ c : Fin 12, sm1GenStruct a b c *
              sm1GenStruct ⟨(i.val - 3) % 8, by omega⟩ ⟨e.val, by omega⟩ c = 0 := fun c => by
            by_cases hc : c.val < 8
            · rw [h0c c hc, zero_mul]
            · rw [sm1GenStruct_cyclic, sm1GenStruct_cyclic,
                sm1GenStruct_zero_cross_su3 (show (i.val - 3) % 8 < 8 by omega)
                  (fun h => hc h.2), mul_zero]
          simp only [h0a, h0b, Complex.ofReal_zero, mul_zero, Finset.sum_const_zero, sub_self]
          exact (Finset.sum_eq_zero fun c _ => by
            rw [← Complex.ofReal_mul, hRHS0 c, Complex.ofReal_zero]).symm
      · by_cases hW : i.val < 36
        · have hi : i = sm1GenWCoord ⟨(i.val - 27) / 3, by omega⟩ ⟨(i.val - 27) % 3, by omega⟩ :=
            Fin.ext (by simp [sm1GenWCoord]; omega)
          rw [hi]
          simp only [Derivation.smul_apply, sm1GenBosGaussDer_W, map_sum, Derivation.map_smul,
            Finset.smul_sum, smul_smul]
          rw [Finset.sum_comm (f := fun (n p : Fin 3) =>
              ((sm1GenStruct ⟨8 + (i.val - 27) % 3, by omega⟩ ⟨8 + n.val, by omega⟩ b : ℂ) *
                (sm1GenStruct ⟨8 + n.val, by omega⟩ ⟨8 + p.val, by omega⟩ a : ℂ)) •
                X (sm1GenWCoord ⟨(i.val - 27) / 3, by omega⟩ p)),
            Finset.sum_comm (f := fun (n p : Fin 3) =>
              ((sm1GenStruct ⟨8 + (i.val - 27) % 3, by omega⟩ ⟨8 + n.val, by omega⟩ a : ℂ) *
                (sm1GenStruct ⟨8 + n.val, by omega⟩ ⟨8 + p.val, by omega⟩ b : ℂ)) •
                X (sm1GenWCoord ⟨(i.val - 27) / 3, by omega⟩ p)),
            Finset.sum_comm (f := fun (c : Fin 12) (p : Fin 3) =>
              ((sm1GenStruct a b c : ℂ) *
                (sm1GenStruct ⟨8 + (i.val - 27) % 3, by omega⟩ ⟨8 + p.val, by omega⟩ c : ℂ)) •
                X (sm1GenWCoord ⟨(i.val - 27) / 3, by omega⟩ p)),
            ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [← Finset.sum_smul, ← Finset.sum_smul, ← Finset.sum_smul, ← sub_smul]
          congr 1
          by_cases ha2 : 8 ≤ a.val ∧ a.val < 11 <;> by_cases hb2 : 8 ≤ b.val ∧ b.val < 11
          · have hZ : ∀ a' b' m' p' : Fin 3,
                (∑ n : Fin 3, epsZ m' n b' * epsZ n p' a') -
                (∑ n : Fin 3, epsZ m' n a' * epsZ n p' b') =
                ∑ c : Fin 3, epsZ a' b' c * epsZ m' p' c := by decide
            have hsub : ∑ c : Fin 12, (sm1GenStruct a b c : ℂ) *
                (sm1GenStruct ⟨8 + (i.val - 27) % 3, by omega⟩ ⟨8 + p.val, by omega⟩ c : ℂ) =
              ∑ c : Fin 3, (su2Struct ⟨a.val - 8, by omega⟩ ⟨b.val - 8, by omega⟩ c : ℂ) *
                (su2Struct ⟨(i.val - 27) % 3, by omega⟩ p c : ℂ) := by
              refine (Finset.sum_subset
                (Finset.subset_univ (Finset.univ.filter fun c : Fin 12 => 8 ≤ c.val ∧ c.val < 11))
                fun c _ hc => ?_).symm.trans ?_
              · have hnc : ¬(8 ≤ c.val ∧ c.val < 11) := by simpa using hc
                rw [sm1GenStruct_zero_cross_su2 ha2 (fun h => hnc h.2)]; simp
              · refine Finset.sum_bij
                  (fun c hc => ⟨c.val - 8, by have := (Finset.mem_filter.mp hc).2; omega⟩)
                  (fun _ _ => Finset.mem_univ _)
                  (fun c₁ hc₁ c₂ hc₂ h => by
                    have h1 := (Finset.mem_filter.mp hc₁).2
                    have h2 := (Finset.mem_filter.mp hc₂).2
                    have hv := congrArg Fin.val h; simp only [Fin.val_mk] at hv; exact Fin.ext (by omega))
                  (fun c _ => ⟨⟨c.val + 8, by omega⟩, by simp; omega, by apply Fin.ext; simp⟩)
                  (fun c hc => by
                    have hc2 := (Finset.mem_filter.mp hc).2
                    rw [sm1GenStruct_of_su2 ha2 hb2 hc2,
                      sm1GenStruct_of_su2
                        ⟨by change 8 ≤ 8 + (i.val - 27) % 3; omega,
                         by change 8 + (i.val - 27) % 3 < 11; omega⟩
                        ⟨by change 8 ≤ 8 + p.val; omega,
                         by change 8 + p.val < 11; omega⟩ hc2]
                    have hx : (⟨(⟨8 + (i.val - 27) % 3, by omega⟩ : Fin 12).val - 8, by dsimp only; omega⟩ : Fin 3) =
                        ⟨(i.val - 27) % 3, by omega⟩ := Fin.ext (Nat.add_sub_cancel_left 8 _)
                    have hy : (⟨(⟨8 + p.val, by omega⟩ : Fin 12).val - 8, by dsimp only; omega⟩ : Fin 3) = p :=
                      Fin.ext (Nat.add_sub_cancel_left 8 _)
                    rw [hx, hy])
            rw [hsub]
            have hval := hZ ⟨a.val - 8, by omega⟩ ⟨b.val - 8, by omega⟩
              ⟨(i.val - 27) % 3, by omega⟩ p
            have hL1 : ∀ n : Fin 3,
                sm1GenStruct ⟨8 + (i.val - 27) % 3, by omega⟩ ⟨8 + n.val, by omega⟩ a =
                  su2Struct ⟨(i.val - 27) % 3, by omega⟩ n ⟨a.val - 8, by omega⟩ := fun n => by
              rw [sm1GenStruct_of_su2
                ⟨by simp only [Fin.val_mk]; omega, by simp only [Fin.val_mk]; omega⟩
                ⟨by simp only [Fin.val_mk]; omega, by simp only [Fin.val_mk]; omega⟩ ha2]
              congr 1 <;> exact Fin.ext (by simp)
            have hL2 : ∀ n : Fin 3,
                sm1GenStruct ⟨8 + n.val, by omega⟩ ⟨8 + p.val, by omega⟩ b =
                  su2Struct n p ⟨b.val - 8, by omega⟩ := fun n => by
              rw [sm1GenStruct_of_su2
                ⟨by simp only [Fin.val_mk]; omega, by simp only [Fin.val_mk]; omega⟩
                ⟨by simp only [Fin.val_mk]; omega, by simp only [Fin.val_mk]; omega⟩ hb2]
              congr 1 <;> exact Fin.ext (by simp)
            have hL3 : ∀ n : Fin 3,
                sm1GenStruct ⟨8 + (i.val - 27) % 3, by omega⟩ ⟨8 + n.val, by omega⟩ b =
                  su2Struct ⟨(i.val - 27) % 3, by omega⟩ n ⟨b.val - 8, by omega⟩ := fun n => by
              rw [sm1GenStruct_of_su2
                ⟨by simp only [Fin.val_mk]; omega, by simp only [Fin.val_mk]; omega⟩
                ⟨by simp only [Fin.val_mk]; omega, by simp only [Fin.val_mk]; omega⟩ hb2]
              congr 1 <;> exact Fin.ext (by simp)
            have hL4 : ∀ n : Fin 3,
                sm1GenStruct ⟨8 + n.val, by omega⟩ ⟨8 + p.val, by omega⟩ a =
                  su2Struct n p ⟨a.val - 8, by omega⟩ := fun n => by
              rw [sm1GenStruct_of_su2
                ⟨by simp only [Fin.val_mk]; omega, by simp only [Fin.val_mk]; omega⟩
                ⟨by simp only [Fin.val_mk]; omega, by simp only [Fin.val_mk]; omega⟩ ha2]
              congr 1 <;> exact Fin.ext (by simp)
            simp_rw [hL1, hL2, hL3, hL4]
            unfold su2Struct; exact_mod_cast hval
          · have h0b : ∀ n : Fin 3,
                sm1GenStruct ⟨8 + n.val, by omega⟩ ⟨8 + p.val, by omega⟩ b = 0 :=
              fun n => by unfold sm1GenStruct; simp [show ¬(8 + n.val < 8) by omega, hb2]
            have h0b' : ∀ n : Fin 3,
                sm1GenStruct ⟨8 + (i.val - 27) % 3, by omega⟩ ⟨8 + n.val, by omega⟩ b = 0 :=
              fun n => by unfold sm1GenStruct; simp [show ¬(8 + (i.val - 27) % 3 < 8) by omega, hb2]
            have h0ab : ∀ c : Fin 12, sm1GenStruct a b c = 0 := fun c =>
              sm1GenStruct_zero_cross_su2 ha2 (fun h => hb2 h.1)
            simp [h0b, h0b', h0ab]
          · have h0a : ∀ n : Fin 3,
                sm1GenStruct ⟨8 + n.val, by omega⟩ ⟨8 + p.val, by omega⟩ a = 0 :=
              fun n => by unfold sm1GenStruct; simp [show ¬(8 + n.val < 8) by omega, ha2]
            have h0a' : ∀ n : Fin 3,
                sm1GenStruct ⟨8 + (i.val - 27) % 3, by omega⟩ ⟨8 + n.val, by omega⟩ a = 0 :=
              fun n => by unfold sm1GenStruct; simp [show ¬(8 + (i.val - 27) % 3 < 8) by omega, ha2]
            have h0ab : ∀ c : Fin 12, sm1GenStruct a b c = 0 := fun c => by
              rw [sm1GenStruct_antisymm, sm1GenStruct_zero_cross_su2 hb2 (fun h => ha2 h.1), neg_zero]
            simp [h0a, h0a', h0ab]
          · have h0a : ∀ n : Fin 3,
                sm1GenStruct ⟨8 + n.val, by omega⟩ ⟨8 + p.val, by omega⟩ a = 0 :=
              fun n => by unfold sm1GenStruct; simp [show ¬(8 + n.val < 8) by omega, ha2]
            have h0b : ∀ n : Fin 3,
                sm1GenStruct ⟨8 + n.val, by omega⟩ ⟨8 + p.val, by omega⟩ b = 0 :=
              fun n => by unfold sm1GenStruct; simp [show ¬(8 + n.val < 8) by omega, hb2]
            have hRHS0 : ∀ c : Fin 12, sm1GenStruct a b c *
                sm1GenStruct ⟨8 + (i.val - 27) % 3, by omega⟩ ⟨8 + p.val, by omega⟩ c = 0 := fun c => by
              by_cases hc : 8 ≤ c.val ∧ c.val < 11
              · rw [sm1GenStruct_eq_zero_of_not_block
                  (fun h => by have := h.2.2; omega)
                  (fun h => ha2 h.1), zero_mul]
              · have h2 : sm1GenStruct ⟨8 + (i.val - 27) % 3, by omega⟩ ⟨8 + p.val, by omega⟩ c = 0 :=
                  sm1GenStruct_zero_cross_su2
                    ⟨by dsimp only; omega, by dsimp only; omega⟩ (fun h => hc h.2)
                rw [h2, mul_zero]
            simp only [h0a, h0b, Complex.ofReal_zero, mul_zero, Finset.sum_const_zero, sub_self]
            exact (Finset.sum_eq_zero fun c _ => by
              rw [← Complex.ofReal_mul, hRHS0 c, Complex.ofReal_zero]).symm
        · by_cases hB : i.val < 39
          · have hi : i = sm1GenBCoord ⟨i.val - 36, by omega⟩ := Fin.ext (by simp [sm1GenBCoord]; omega)
            rw [hi]; simp
          · have hi : i = sm1GenPhiCoord ⟨i.val - 39, by omega⟩ :=
              Fin.ext (by simp [sm1GenPhiCoord]; omega)
            rw [hi]
            let r : Fin 4 := ⟨i.val - 39, by omega⟩
            let M (g : Fin 12) (s t : Fin 4) : ℂ :=
              if hg : g.val < 8 then 0
              else if hg' : g.val < 11 then (smQuatTgen ⟨g.val - 8, by omega⟩ s t : ℂ)
              else (-smQuatYgen s t : ℂ)
            have hphi : ∀ g : Fin 12, ∀ s : Fin 4,
                sm1GenBosGaussDer g (X (sm1GenPhiCoord s)) =
                  ∑ t : Fin 4, M g s t • X (sm1GenPhiCoord t) := fun g s => by
              dsimp only [M]
              by_cases hg : g.val < 8
              · simp [hg, sm1GenBosGaussDer_phi_su3 g hg s]
              · by_cases hg' : g.val < 11
                · simp [hg, hg', sm1GenBosGaussDer_phi_su2 g ⟨by omega, hg'⟩ s]
                · have hg11 : g = 11 := Fin.ext (by omega)
                  subst hg11; simp [sm1GenBosGaussDer_phi_u1 s]
            change sm1GenBosGaussDer a (sm1GenBosGaussDer b (X (sm1GenPhiCoord r))) -
                sm1GenBosGaussDer b (sm1GenBosGaussDer a (X (sm1GenPhiCoord r))) =
                ∑ c : Fin 12, (sm1GenStruct a b c : ℂ) • sm1GenBosGaussDer c (X (sm1GenPhiCoord r))
            simp_rw [hphi]
            simp only [map_sum, Derivation.map_smul]
            simp_rw [hphi]
            simp only [Finset.smul_sum, smul_smul]
            rw [Finset.sum_comm (f := fun (s t : Fin 4) =>
                (M b r s * M a s t) • X (sm1GenPhiCoord t)),
              Finset.sum_comm (f := fun (s t : Fin 4) =>
                (M a r s * M b s t) • X (sm1GenPhiCoord t)),
              Finset.sum_comm (f := fun (c : Fin 12) (t : Fin 4) =>
                ((sm1GenStruct a b c : ℂ) * M c r t) • X (sm1GenPhiCoord t)),
              ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun t _ => ?_
            rw [← Finset.sum_smul, ← Finset.sum_smul, ← Finset.sum_smul, ← sub_smul]
            congr 1
            by_cases ha8 : a.val < 8
            · simp [M, ha8, sm1GenStruct_zero_cross_su3 ha8]
              exact (Finset.sum_eq_zero fun c _ => by
                by_cases hc : c.val < 8
                · simp [hc]
                · rw [sm1GenStruct_zero_cross_su3 ha8 (fun h => hc h.2)]; simp).symm
            · by_cases hb8 : b.val < 8
              · simp [M, hb8]
                exact (Finset.sum_eq_zero fun c _ => by
                  by_cases hc : c.val < 8
                  · simp [hc]
                  · rw [sm1GenStruct_antisymm,
                      sm1GenStruct_zero_cross_su3 hb8 (fun h => hc h.2)]; simp).symm
              · by_cases ha' : a.val < 11 <;> by_cases hb' : b.val < 11
                · have hsub : ∑ c : Fin 12, (sm1GenStruct a b c : ℂ) * M c r t =
                      ∑ c : Fin 3, (su2Struct ⟨a.val - 8, by omega⟩ ⟨b.val - 8, by omega⟩ c : ℂ) *
                        (smQuatTgen c r t : ℂ) := by
                    refine (Finset.sum_subset
                      (Finset.subset_univ (Finset.univ.filter fun c : Fin 12 => 8 ≤ c.val ∧ c.val < 11))
                      fun c _ hc => ?_).symm.trans ?_
                    · have hnc : ¬(8 ≤ c.val ∧ c.val < 11) := by simpa using hc
                      rw [sm1GenStruct_zero_cross_su2 ⟨by omega, ha'⟩ (fun h => hnc h.2)]; simp
                    · refine Finset.sum_bij
                        (fun c hc => ⟨c.val - 8, by have := (Finset.mem_filter.mp hc).2; omega⟩)
                        (fun _ _ => Finset.mem_univ _)
                        (fun c₁ hc₁ c₂ hc₂ h => by
                          have h1 := (Finset.mem_filter.mp hc₁).2
                          have h2 := (Finset.mem_filter.mp hc₂).2
                          have hv := congrArg Fin.val h; simp only [Fin.val_mk] at hv; exact Fin.ext (by omega))
                        (fun c _ => ⟨⟨c.val + 8, by omega⟩, by simp; omega, by apply Fin.ext; simp⟩)
                        (fun c hc => by
                          have hc2 := (Finset.mem_filter.mp hc).2
                          have hb8' : 8 ≤ b.val := by omega
                          rw [sm1GenStruct_of_su2 ⟨by omega, ha'⟩ ⟨hb8', hb'⟩ hc2]
                          simp [M, hc2, show ¬c.val < 8 by omega])
                  rw [hsub]
                  have hbkt := congrFun (congrFun (smQuatTgen_bracket
                    ⟨a.val - 8, by omega⟩ ⟨b.val - 8, by omega⟩) r) t
                  simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.neg_apply,
                    Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply] at hbkt
                  have hreal : (∑ s : Fin 4, smQuatTgen ⟨b.val - 8, by omega⟩ r s *
                        smQuatTgen ⟨a.val - 8, by omega⟩ s t) -
                      (∑ s : Fin 4, smQuatTgen ⟨a.val - 8, by omega⟩ r s *
                        smQuatTgen ⟨b.val - 8, by omega⟩ s t) =
                      ∑ c : Fin 3, su2Struct ⟨a.val - 8, by omega⟩ ⟨b.val - 8, by omega⟩ c *
                        smQuatTgen c r t := by linarith
                  simp only [M, ha8, hb8, ha', hb', dite_false, dite_true]
                  exact_mod_cast hreal
                · have hb11 : b = 11 := Fin.ext (by omega)
                  subst hb11
                  have hcomm := congrFun (congrFun (smQuatTgen_comm_smQuatYgen
                    ⟨a.val - 8, by omega⟩) r) t
                  simp only [Matrix.mul_apply, Matrix.of_apply] at hcomm
                  have h0c : ∀ c : Fin 12, sm1GenStruct a 11 c = 0 := fun c => by
                    rw [sm1GenStruct_cyclic, sm1GenStruct_zero_u1 rfl]
                  simp only [M, ha8, ha', show ¬(11 : Fin 12).val < 8 by decide,
                    show ¬(11 : Fin 12).val < 11 by decide, dite_false, dite_true, h0c,
                    Complex.ofReal_zero, zero_mul, Finset.sum_const_zero]
                  have hreal : (∑ s : Fin 4, (-smQuatYgen r s) * smQuatTgen ⟨a.val - 8, by omega⟩ s t) -
                      (∑ s : Fin 4, smQuatTgen ⟨a.val - 8, by omega⟩ r s * (-smQuatYgen s t)) = 0 := by
                    simp only [neg_mul, mul_neg, Finset.sum_neg_distrib]; linarith
                  exact_mod_cast hreal
                · have ha11 : a = 11 := Fin.ext (by omega)
                  subst ha11
                  have hcomm := congrFun (congrFun (smQuatTgen_comm_smQuatYgen
                    ⟨b.val - 8, by omega⟩) r) t
                  simp only [Matrix.mul_apply, Matrix.of_apply] at hcomm
                  have h0c : ∀ c : Fin 12, sm1GenStruct 11 b c = 0 := fun c =>
                    sm1GenStruct_zero_u1 rfl
                  simp only [M, hb8, hb', show ¬(11 : Fin 12).val < 8 by decide,
                    show ¬(11 : Fin 12).val < 11 by decide, dite_false, dite_true, h0c,
                    Complex.ofReal_zero, zero_mul, Finset.sum_const_zero]
                  have hreal : (∑ s : Fin 4, smQuatTgen ⟨b.val - 8, by omega⟩ r s * (-smQuatYgen s t)) -
                      (∑ s : Fin 4, (-smQuatYgen r s) * smQuatTgen ⟨b.val - 8, by omega⟩ s t) = 0 := by
                    simp only [neg_mul, mul_neg, Finset.sum_neg_distrib]; linarith
                  exact_mod_cast hreal
                · have ha11 : a = 11 := Fin.ext (by omega)
                  have hb11 : b = 11 := Fin.ext (by omega)
                  subst ha11; subst hb11
                  simp [sm1GenStruct_zero_u1 rfl]
  change (derComm (sm1GenBosGaussDer a) (sm1GenBosGaussDer b)).toLinearMap =
    ∑ c : Fin 12, sm1GenStruct a b c • (sm1GenBosGaussDer c).toLinearMap
  refine LinearMap.ext fun p => ?_
  have hp := congrArg (fun D : Derivation ℂ Sm1GenPoly Sm1GenPoly => D p) hD
  simp only [der_sum_apply, Derivation.smul_apply] at hp
  change derComm (sm1GenBosGaussDer a) (sm1GenBosGaussDer b) p =
    ∑ c : Fin 12, (sm1GenStruct a b c : ℂ) • sm1GenBosGaussDer c p
  exact hp

/-- Non-Abelian `SU(3)_C` gluon field-strength component `G_i^a`. -/
def sm1GenGField (gs : ℝ) (i : Fin 3) (a : Fin 8) : Sm1GenPoly :=
  ncBosField su3GaugeAlgebra sm1GenKCoord sm1GenGCoord gs i a

/-- Non-Abelian `SU(2)_L` weak field-strength component `W_i^m`. -/
def sm1GenWField (gw : ℝ) (i m : Fin 3) : Sm1GenPoly :=
  ncBosField su2GaugeAlgebra sm1GenKCoord sm1GenWCoord gw i m

/-- Abelian `U(1)_Y` hypercharge magnetic field `(k × B)_i`. -/
def sm1GenBCross (i : Fin 3) : Sm1GenPoly :=
  ∑ j : Fin 3, ∑ l : Fin 3, (levi i j l : ℂ) • (X (sm1GenKCoord j) * X (sm1GenBCoord l))

/-- Covariant Higgs derivative `D_j φ_r = k_j φ_r + gw ∑ W_{j,m} (T_m φ)_r + gY B_j (-Y φ)_r`. -/
def sm1GenCovPhi (gw gY : ℝ) (j : Fin 3) (r : Fin 4) : Sm1GenPoly :=
  X (sm1GenKCoord j) * X (sm1GenPhiCoord r) +
  (gw : ℂ) • (∑ m : Fin 3, ∑ s : Fin 4,
    (smQuatTgen m r s : ℂ) • (X (sm1GenWCoord j m) * X (sm1GenPhiCoord s))) +
  (gY : ℂ) • (X (sm1GenBCoord j) * ∑ s : Fin 4, (-smQuatYgen r s : ℂ) • X (sm1GenPhiCoord s))

/-- Higgs norm-squared `|φ|² = ∑_r φ_r²`. -/
def sm1GenPhiNormSq : Sm1GenPoly :=
  ∑ r : Fin 4, X (sm1GenPhiCoord r) * X (sm1GenPhiCoord r)

/-- **Complete 43-coordinate bosonic 1-gen SM Hamiltonian**
(gluon, weak, hypercharge, Higgs kinetic + `GField²` + `WField²` + `BCross²` + `|Dφ|²` + wall). -/
def sm1GenBosHamPoly (gs gw gY lam v : ℝ) : Module.End ℂ Sm1GenPoly :=
  ((1 / 2 : ℝ) : ℂ) •
    ((∑ j : Fin 3, ∑ a : Fin 8,
        ((-Complex.I) • (pderiv (R := ℂ) (σ := Fin 43) (sm1GenGCoord j a)).toLinearMap) *
        ((-Complex.I) • (pderiv (R := ℂ) (σ := Fin 43) (sm1GenGCoord j a)).toLinearMap)) +
     (∑ j : Fin 3, ∑ m : Fin 3,
        ((-Complex.I) • (pderiv (R := ℂ) (σ := Fin 43) (sm1GenWCoord j m)).toLinearMap) *
        ((-Complex.I) • (pderiv (R := ℂ) (σ := Fin 43) (sm1GenWCoord j m)).toLinearMap)) +
     (∑ j : Fin 3,
        ((-Complex.I) • (pderiv (R := ℂ) (σ := Fin 43) (sm1GenBCoord j)).toLinearMap) *
        ((-Complex.I) • (pderiv (R := ℂ) (σ := Fin 43) (sm1GenBCoord j)).toLinearMap)) +
     (∑ r : Fin 4,
        ((-Complex.I) • (pderiv (R := ℂ) (σ := Fin 43) (sm1GenPhiCoord r)).toLinearMap) *
        ((-Complex.I) • (pderiv (R := ℂ) (σ := Fin 43) (sm1GenPhiCoord r)).toLinearMap))) +
  ((1 / 2 : ℝ) : ℂ) • mulOp (∑ i : Fin 3, ∑ a : Fin 8, sm1GenGField gs i a * sm1GenGField gs i a) +
  ((1 / 2 : ℝ) : ℂ) • mulOp (∑ i : Fin 3, ∑ m : Fin 3, sm1GenWField gw i m * sm1GenWField gw i m) +
  ((1 / 2 : ℝ) : ℂ) • mulOp (∑ i : Fin 3, sm1GenBCross i * sm1GenBCross i) +
  ((1 / 2 : ℝ) : ℂ) • mulOp (∑ j : Fin 3, ∑ r : Fin 4, sm1GenCovPhi gw gY j r * sm1GenCovPhi gw gY j r) +
  ((lam / 4 : ℝ) : ℂ) •
    mulOp ((sm1GenPhiNormSq - C ((v ^ 2 : ℝ) : ℂ)) * (sm1GenPhiNormSq - C ((v ^ 2 : ℝ) : ℂ)))

theorem sm1GenBosGaussDer_phiNormSq (a : Fin 12) :
    sm1GenBosGaussDer a sm1GenPhiNormSq = 0 := by
  by_cases ha : a.val < 8
  · unfold sm1GenPhiNormSq; rw [map_sum]
    exact Finset.sum_eq_zero fun r _ => by
      rw [Derivation.leibniz, sm1GenBosGaussDer_phi_su3 a ha r, smul_zero, add_zero]
  · by_cases ha' : a.val < 11
    · exact der_sum_sq_eq_zero_of_cov (sm1GenBosGaussDer a)
        (fun r s => (smQuatTgen ⟨a.val - 8, by omega⟩ r s : ℂ))
        (fun r s => by dsimp only; rw [smQuatTgen_antisymm, Complex.ofReal_neg])
        (fun r => X (sm1GenPhiCoord r)) (fun r => sm1GenBosGaussDer_phi_su2 a ⟨by omega, ha'⟩ r)
    · have ha11 : a = 11 := Fin.ext (by omega)
      subst ha11
      exact der_sum_sq_eq_zero_of_cov (sm1GenBosGaussDer 11)
        (fun r s => (-smQuatYgen r s : ℂ))
        (fun r s => by dsimp only; rw [smQuatYgen_antisymm]; push_cast; ring)
        (fun r => X (sm1GenPhiCoord r)) (fun r => sm1GenBosGaussDer_phi_u1 r)

theorem sm1GenBosGaussDer_covPhi_su3 (a : Fin 12) (ha : a.val < 8) (gw gY : ℝ)
    (j : Fin 3) (r : Fin 4) :
    sm1GenBosGaussDer a (sm1GenCovPhi gw gY j r) = 0 := by
  unfold sm1GenCovPhi
  have hW0 : ∀ m : Fin 3, sm1GenBosGaussDer a (X (sm1GenWCoord j m)) = 0 := fun m => by
    rw [sm1GenBosGaussDer_W]
    exact Finset.sum_eq_zero fun n _ => by
      simp [sm1GenStruct, ha, show ¬8 + m.val < 8 by omega, show 8 + m.val < 11 by omega]
  simp [map_add, map_sum, Derivation.map_smul, Derivation.leibniz, sm1GenBosGaussDer_k,
    sm1GenBosGaussDer_B, sm1GenBosGaussDer_phi_su3 a ha, hW0]

set_option maxHeartbeats 600000 in
-- Reason: standalone SU(2)_L Higgs covariant-derivative covariance (mirrors ewBosGaussDer_covPhi)
theorem sm1GenBosGaussDer_covPhi_su2 (a : Fin 12) (ha : 8 ≤ a.val ∧ a.val < 11) (gw gY : ℝ)
    (j : Fin 3) (r : Fin 4) :
    sm1GenBosGaussDer a (sm1GenCovPhi gw gY j r) =
      ∑ t : Fin 4, (smQuatTgen ⟨a.val - 8, by omega⟩ r t : ℂ) • sm1GenCovPhi gw gY j t := by
  let a3 : Fin 3 := ⟨a.val - 8, by omega⟩
  change sm1GenBosGaussDer a (sm1GenCovPhi gw gY j r) =
      ∑ t : Fin 4, (smQuatTgen a3 r t : ℂ) • sm1GenCovPhi gw gY j t
  have h1 : sm1GenBosGaussDer a (X (sm1GenKCoord j) * X (sm1GenPhiCoord r)) =
      ∑ t : Fin 4, (smQuatTgen a3 r t : ℂ) • (X (sm1GenKCoord j) * X (sm1GenPhiCoord t)) := by
    simp only [Derivation.leibniz, sm1GenBosGaussDer_k, sm1GenBosGaussDer_phi_su2 a ha,
      smul_eq_mul, mul_zero, add_zero, Finset.mul_sum, mul_smul_comm]
    rfl
  have h3 : sm1GenBosGaussDer a
        ((gY : ℂ) • (X (sm1GenBCoord j) * ∑ s : Fin 4, (-smQuatYgen r s : ℂ) • X (sm1GenPhiCoord s))) =
      ∑ t : Fin 4, (smQuatTgen a3 r t : ℂ) •
        ((gY : ℂ) • (X (sm1GenBCoord j) * ∑ s : Fin 4, (-smQuatYgen t s : ℂ) • X (sm1GenPhiCoord s))) := by
    simp only [Derivation.map_smul, Derivation.leibniz, sm1GenBosGaussDer_B, map_sum,
      sm1GenBosGaussDer_phi_su2 a ha, smul_eq_mul, mul_zero, add_zero,
      Finset.mul_sum, Finset.smul_sum, mul_smul_comm, smul_smul]
    rw [Finset.sum_comm]
    trans ∑ u : Fin 4,
        ((gY : ℂ) * ∑ s : Fin 4, (-smQuatYgen r s : ℂ) * (smQuatTgen a3 s u : ℂ)) •
          ((X (sm1GenBCoord j) : Sm1GenPoly) * (X (sm1GenPhiCoord u) : Sm1GenPoly))
    · refine Finset.sum_congr rfl fun u _ => ?_
      rw [← Finset.sum_smul, Finset.mul_sum]
      congr 1; exact Finset.sum_congr rfl fun s _ => by ring
    · symm; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [← Finset.sum_smul, Finset.mul_sum]
      have hcomm := congrFun (congrFun (smQuatTgen_comm_smQuatYgen a3) r) u
      simp only [Matrix.mul_apply, Matrix.of_apply] at hcomm
      have hR : ∑ t : Fin 4, smQuatTgen a3 r t * (-smQuatYgen t u) =
          ∑ s : Fin 4, (-smQuatYgen r s) * smQuatTgen a3 s u := by
        simp only [neg_mul, mul_neg, Finset.sum_neg_distrib]; linarith
      have hC : ∑ t : Fin 4, (smQuatTgen a3 r t : ℂ) * (-smQuatYgen t u : ℂ) =
          ∑ s : Fin 4, (-smQuatYgen r s : ℂ) * (smQuatTgen a3 s u : ℂ) := by
        exact_mod_cast hR
      congr 1
      calc ∑ t : Fin 4, (smQuatTgen a3 r t : ℂ) * ((gY : ℂ) * (-smQuatYgen t u : ℂ))
          = (gY : ℂ) * ∑ t : Fin 4, (smQuatTgen a3 r t : ℂ) * (-smQuatYgen t u : ℂ) := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
        _ = (gY : ℂ) * ∑ s : Fin 4, (-smQuatYgen r s : ℂ) * (smQuatTgen a3 s u : ℂ) := by
              rw [hC]
        _ = ∑ s : Fin 4, (gY : ℂ) * ((-smQuatYgen r s : ℂ) * (smQuatTgen a3 s u : ℂ)) := by
              rw [Finset.mul_sum]
  have h2 : sm1GenBosGaussDer a
        ((gw : ℂ) • ∑ m : Fin 3, ∑ s : Fin 4,
          (smQuatTgen m r s : ℂ) • (X (sm1GenWCoord j m) * X (sm1GenPhiCoord s))) =
      ∑ t : Fin 4, (smQuatTgen a3 r t : ℂ) •
        ((gw : ℂ) • ∑ m : Fin 3, ∑ u : Fin 4,
          (smQuatTgen m t u : ℂ) • (X (sm1GenWCoord j m) * X (sm1GenPhiCoord u))) := by
    have hWstr : ∀ x y : Fin 3,
        sm1GenStruct ⟨8 + x.val, by omega⟩ ⟨8 + y.val, by omega⟩ a = su2Struct x y a3 :=
      fun x y => by
        rw [sm1GenStruct_of_su2
          ⟨by simp only [Fin.val_mk]; omega, by simp only [Fin.val_mk]; omega⟩
          ⟨by simp only [Fin.val_mk]; omega, by simp only [Fin.val_mk]; omega⟩ ha]
        congr 1 <;> exact Fin.ext (by simp [a3])
    simp only [Derivation.map_smul, map_sum, Derivation.leibniz, sm1GenBosGaussDer_W, hWstr,
      sm1GenBosGaussDer_phi_su2 a ha, smul_eq_mul, Finset.mul_sum,
      Finset.smul_sum, mul_smul_comm, smul_add, smul_smul]
    simp_rw [Finset.sum_add_distrib]
    have hA : ∑ m : Fin 3, ∑ s : Fin 4, ∑ n : Fin 3,
        ((gw : ℂ) * (smQuatTgen m r s : ℂ) * (su2Struct m n a3 : ℂ)) •
          ((X (sm1GenPhiCoord s) : Sm1GenPoly) * (X (sm1GenWCoord j n) : Sm1GenPoly)) =
        ∑ n : Fin 3, ∑ s : Fin 4,
          ((gw : ℂ) * ∑ m : Fin 3, (su2Struct m n a3 : ℂ) * (smQuatTgen m r s : ℂ)) •
            ((X (sm1GenWCoord j n) : Sm1GenPoly) * (X (sm1GenPhiCoord s) : Sm1GenPoly)) := by
      trans ∑ n : Fin 3, ∑ s : Fin 4, ∑ m : Fin 3,
          ((gw : ℂ) * (smQuatTgen m r s : ℂ) * (su2Struct m n a3 : ℂ)) •
            ((X (sm1GenWCoord j n) : Sm1GenPoly) * (X (sm1GenPhiCoord s) : Sm1GenPoly))
      · trans ∑ m : Fin 3, ∑ s : Fin 4, ∑ n : Fin 3,
            ((gw : ℂ) * (smQuatTgen m r s : ℂ) * (su2Struct m n a3 : ℂ)) •
              ((X (sm1GenWCoord j n) : Sm1GenPoly) * (X (sm1GenPhiCoord s) : Sm1GenPoly))
        · refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun s _ =>
            Finset.sum_congr rfl fun n _ => ?_
          rw [mul_comm (X (sm1GenPhiCoord s) : Sm1GenPoly) (X (sm1GenWCoord j n) : Sm1GenPoly)]
        · calc ∑ m, ∑ s, ∑ n, _
              = ∑ m, ∑ n, ∑ s, _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            _ = ∑ n, ∑ m, ∑ s, _ := Finset.sum_comm
            _ = ∑ n, ∑ s, ∑ m, _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      · refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun s _ => ?_
        rw [← Finset.sum_smul, Finset.mul_sum]
        congr 1; exact Finset.sum_congr rfl fun m _ => by ring
    have hB : ∑ m : Fin 3, ∑ s : Fin 4, ∑ u : Fin 4,
        ((gw : ℂ) * (smQuatTgen m r s : ℂ) * (smQuatTgen a3 s u : ℂ)) •
          ((X (sm1GenWCoord j m) : Sm1GenPoly) * (X (sm1GenPhiCoord u) : Sm1GenPoly)) =
        ∑ m : Fin 3, ∑ u : Fin 4,
          ((gw : ℂ) * ∑ s : Fin 4, (smQuatTgen m r s : ℂ) * (smQuatTgen a3 s u : ℂ)) •
            ((X (sm1GenWCoord j m) : Sm1GenPoly) * (X (sm1GenPhiCoord u) : Sm1GenPoly)) := by
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun u _ => ?_
      rw [← Finset.sum_smul, Finset.mul_sum]
      congr 1; exact Finset.sum_congr rfl fun s _ => by ring
    have hR : ∑ t : Fin 4, ∑ m : Fin 3, ∑ u : Fin 4,
        ((smQuatTgen a3 r t : ℂ) * ((gw : ℂ) * (smQuatTgen m t u : ℂ))) •
          ((X (sm1GenWCoord j m) : Sm1GenPoly) * (X (sm1GenPhiCoord u) : Sm1GenPoly)) =
        ∑ m : Fin 3, ∑ u : Fin 4,
          ((gw : ℂ) * ∑ t : Fin 4, (smQuatTgen a3 r t : ℂ) * (smQuatTgen m t u : ℂ)) •
            ((X (sm1GenWCoord j m) : Sm1GenPoly) * (X (sm1GenPhiCoord u) : Sm1GenPoly)) := by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun m _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun u _ => ?_
      rw [← Finset.sum_smul, Finset.mul_sum]
      congr 1; exact Finset.sum_congr rfl fun t _ => by ring
    rw [hB, hA, hR, add_comm, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun u _ => ?_
    rw [← add_smul]; congr 1
    have hbkt := congrFun (congrFun (smQuatTgen_bracket a3 m) r) u
    simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.neg_apply, Matrix.sum_apply,
      Matrix.smul_apply, smul_eq_mul, Matrix.of_apply] at hbkt
    have hcyc : ∀ n : Fin 3, su2Struct n m a3 = -su2Struct a3 m n := fun n => by
      change su2GaugeAlgebra.f n m a3 = -su2GaugeAlgebra.f a3 m n
      rw [su2GaugeAlgebra.cyclic n m a3, su2GaugeAlgebra.antisymm m a3 n]
    have hreal : (∑ n : Fin 3, su2Struct n m a3 * smQuatTgen n r u) +
        (∑ s : Fin 4, smQuatTgen m r s * smQuatTgen a3 s u) =
        ∑ t : Fin 4, smQuatTgen a3 r t * smQuatTgen m t u := by
      have : ∑ n : Fin 3, su2Struct n m a3 * smQuatTgen n r u =
          -(∑ n : Fin 3, su2Struct a3 m n * smQuatTgen n r u) := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun n _ => by rw [hcyc n, neg_mul]
      linarith
    have hC : (∑ n : Fin 3, (su2Struct n m a3 : ℂ) * (smQuatTgen n r u : ℂ)) +
        (∑ s : Fin 4, (smQuatTgen m r s : ℂ) * (smQuatTgen a3 s u : ℂ)) =
        ∑ t : Fin 4, (smQuatTgen a3 r t : ℂ) * (smQuatTgen m t u : ℂ) := by
      exact_mod_cast hreal
    linear_combination (gw : ℂ) * hC
  dsimp only [sm1GenCovPhi]
  rw [map_add, map_add, h1, h2, h3, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun t _ => by simp only [smul_add]

theorem sm1GenBosGaussDer_covPhi_u1 (gw gY : ℝ) (j : Fin 3) (r : Fin 4) :
    sm1GenBosGaussDer 11 (sm1GenCovPhi gw gY j r) =
      ∑ t : Fin 4, (-smQuatYgen r t : ℂ) • sm1GenCovPhi gw gY j t := by
  have hW0 : ∀ m : Fin 3, sm1GenBosGaussDer 11 (X (sm1GenWCoord j m)) = 0 := fun m => by
    rw [sm1GenBosGaussDer_W]
    exact Finset.sum_eq_zero fun n _ => by
      simp [sm1GenStruct, show ¬8 + m.val < 8 by omega, show 8 + m.val < 11 by omega]
  have h1 : sm1GenBosGaussDer 11 (X (sm1GenKCoord j) * X (sm1GenPhiCoord r)) =
      ∑ t : Fin 4, (-smQuatYgen r t : ℂ) • (X (sm1GenKCoord j) * X (sm1GenPhiCoord t)) := by
    simp only [Derivation.leibniz, sm1GenBosGaussDer_k, sm1GenBosGaussDer_phi_u1,
      smul_eq_mul, mul_zero, add_zero, Finset.mul_sum, mul_smul_comm]
  have h3 : sm1GenBosGaussDer 11
        ((gY : ℂ) • (X (sm1GenBCoord j) * ∑ s : Fin 4, (-smQuatYgen r s : ℂ) • X (sm1GenPhiCoord s))) =
      ∑ t : Fin 4, (-smQuatYgen r t : ℂ) •
        ((gY : ℂ) • (X (sm1GenBCoord j) * ∑ s : Fin 4, (-smQuatYgen t s : ℂ) • X (sm1GenPhiCoord s))) := by
    simp only [Derivation.map_smul, Derivation.leibniz, sm1GenBosGaussDer_B, map_sum,
      sm1GenBosGaussDer_phi_u1, smul_eq_mul, mul_zero, add_zero,
      Finset.mul_sum, Finset.smul_sum, mul_smul_comm, smul_smul]
    rw [Finset.sum_comm]
    symm; rw [Finset.sum_comm]; symm
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Finset.sum_smul, ← Finset.sum_smul]
    congr 1; exact Finset.sum_congr rfl fun s _ => by ring
  have h2 : sm1GenBosGaussDer 11
        ((gw : ℂ) • ∑ m : Fin 3, ∑ s : Fin 4,
          (smQuatTgen m r s : ℂ) • (X (sm1GenWCoord j m) * X (sm1GenPhiCoord s))) =
      ∑ t : Fin 4, (-smQuatYgen r t : ℂ) •
        ((gw : ℂ) • ∑ m : Fin 3, ∑ u : Fin 4,
          (smQuatTgen m t u : ℂ) • (X (sm1GenWCoord j m) * X (sm1GenPhiCoord u))) := by
    simp only [Derivation.map_smul, map_sum, Derivation.leibniz, hW0,
      sm1GenBosGaussDer_phi_u1, smul_eq_mul, mul_zero, add_zero,
      Finset.mul_sum, Finset.smul_sum, mul_smul_comm, smul_smul]
    trans ∑ m : Fin 3, ∑ u : Fin 4,
        ((gw : ℂ) * ∑ s : Fin 4, (smQuatTgen m r s : ℂ) * (-smQuatYgen s u : ℂ)) •
          ((X (sm1GenWCoord j m) : Sm1GenPoly) * (X (sm1GenPhiCoord u) : Sm1GenPoly))
    · refine Finset.sum_congr rfl fun m _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun u _ => ?_
      rw [← Finset.sum_smul, Finset.mul_sum]
      congr 1; exact Finset.sum_congr rfl fun s _ => by ring
    · symm
      trans ∑ m : Fin 3, ∑ t : Fin 4, ∑ u : Fin 4,
          ((-smQuatYgen r t : ℂ) * ((gw : ℂ) * (smQuatTgen m t u : ℂ))) •
            ((X (sm1GenWCoord j m) : Sm1GenPoly) * (X (sm1GenPhiCoord u) : Sm1GenPoly))
      · exact Finset.sum_comm
      · refine Finset.sum_congr rfl fun m _ => ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun u _ => ?_
        rw [← Finset.sum_smul, Finset.mul_sum]
        have hcomm := congrFun (congrFun (smQuatTgen_comm_smQuatYgen m) r) u
        simp only [Matrix.mul_apply, Matrix.of_apply] at hcomm
        have hR : ∑ t : Fin 4, (-smQuatYgen r t) * smQuatTgen m t u =
            ∑ s : Fin 4, smQuatTgen m r s * (-smQuatYgen s u) := by
          simp only [neg_mul, mul_neg, Finset.sum_neg_distrib]; linarith
        have hC : ∑ t : Fin 4, (-smQuatYgen r t : ℂ) * (smQuatTgen m t u : ℂ) =
            ∑ s : Fin 4, (smQuatTgen m r s : ℂ) * (-smQuatYgen s u : ℂ) := by
          exact_mod_cast hR
        congr 1
        calc ∑ t : Fin 4, (-smQuatYgen r t : ℂ) * ((gw : ℂ) * (smQuatTgen m t u : ℂ))
            = (gw : ℂ) * ∑ t : Fin 4, (-smQuatYgen r t : ℂ) * (smQuatTgen m t u : ℂ) := by
                rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
          _ = (gw : ℂ) * ∑ s : Fin 4, (smQuatTgen m r s : ℂ) * (-smQuatYgen s u : ℂ) := by
                rw [hC]
          _ = ∑ s : Fin 4, (gw : ℂ) * ((smQuatTgen m r s : ℂ) * (-smQuatYgen s u : ℂ)) := by
                rw [Finset.mul_sum]
  unfold sm1GenCovPhi
  rw [map_add, map_add, h1, h2, h3, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun t _ => by simp only [smul_add]

set_option maxHeartbeats 400000 in
-- Reason: combining 4 kinetic + 5 potential commutators on Fin 43 Sm1GenPoly
/-- **Exact bosonic 1-gen SM Gauss commutation:** `[G_a^bos, H_bos] = 0` for all `a : Fin 12`
and all couplings `gs, gw, gY, lam, v : ℝ`. -/
theorem sm1GenBosGaussPoly_comm_ham (a : Fin 12) (gs gw gY lam v : ℝ) :
    sm1GenBosGaussPoly a * sm1GenBosHamPoly gs gw gY lam v =
      sm1GenBosHamPoly gs gw gY lam v * sm1GenBosGaussPoly a := by
  have hkinG : sm1GenBosGaussPoly a *
      (∑ j : Fin 3, ∑ c : Fin 8,
        ((-Complex.I) • (pderiv (R := ℂ) (σ := Fin 43) (sm1GenGCoord j c)).toLinearMap) *
        ((-Complex.I) • (pderiv (R := ℂ) (σ := Fin 43) (sm1GenGCoord j c)).toLinearMap)) =
      (∑ j : Fin 3, ∑ c : Fin 8,
        ((-Complex.I) • (pderiv (R := ℂ) (σ := Fin 43) (sm1GenGCoord j c)).toLinearMap) *
        ((-Complex.I) • (pderiv (R := ℂ) (σ := Fin 43) (sm1GenGCoord j c)).toLinearMap)) *
      sm1GenBosGaussPoly a := by
    let SG : Finset (Fin 43) := Finset.univ.filter fun i => 3 ≤ i.val ∧ i.val < 27
    have hsum : ∑ j : Fin 3, ∑ c : Fin 8,
          ((-Complex.I) • (pderiv (R := ℂ) (σ := Fin 43) (sm1GenGCoord j c)).toLinearMap) *
          ((-Complex.I) • (pderiv (R := ℂ) (σ := Fin 43) (sm1GenGCoord j c)).toLinearMap) =
        ∑ i ∈ SG, ((-Complex.I) • (pderiv (R := ℂ) (σ := Fin 43) i).toLinearMap) *
          ((-Complex.I) • (pderiv (R := ℂ) (σ := Fin 43) i).toLinearMap) := by
      rw [← Fintype.sum_prod_type']
      refine Finset.sum_bij (fun p _ => sm1GenGCoord p.1 p.2)
        (fun p _ => by simp [SG, sm1GenGCoord]; omega)
        (fun p₁ _ p₂ _ h => by
          have hv := congrArg Fin.val h; simp [sm1GenGCoord] at hv
          exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))
        (fun i hi => by
          have hi2 := (Finset.mem_filter.mp hi).2
          exact ⟨(⟨(i.val - 3) / 8, by omega⟩, ⟨(i.val - 3) % 8, by omega⟩),
            Finset.mem_univ _, Fin.ext (by simp [sm1GenGCoord]; omega)⟩)
        (fun _ _ => rfl)
    rw [hsum]
    exact mvLinDer_comm_momSq_subset (sm1GenBosGaussMat a) (sm1GenBosGaussMat_skew a) SG
      (fun i hi j hj => by
        have h1 := (Finset.mem_filter.mp hi).2
        have h2 : ¬(3 ≤ j.val ∧ j.val < 27) := by simpa [SG] using hj
        unfold sm1GenBosGaussMat; split_ifs <;> first | omega | rfl)
  have hkinW : sm1GenBosGaussPoly a *
      (∑ j : Fin 3, ∑ m : Fin 3,
        ((-Complex.I) • (pderiv (R := ℂ) (σ := Fin 43) (sm1GenWCoord j m)).toLinearMap) *
        ((-Complex.I) • (pderiv (R := ℂ) (σ := Fin 43) (sm1GenWCoord j m)).toLinearMap)) =
      (∑ j : Fin 3, ∑ m : Fin 3,
        ((-Complex.I) • (pderiv (R := ℂ) (σ := Fin 43) (sm1GenWCoord j m)).toLinearMap) *
        ((-Complex.I) • (pderiv (R := ℂ) (σ := Fin 43) (sm1GenWCoord j m)).toLinearMap)) *
      sm1GenBosGaussPoly a := by
    let SW : Finset (Fin 43) := Finset.univ.filter fun i => 27 ≤ i.val ∧ i.val < 36
    have hsum : ∑ j : Fin 3, ∑ m : Fin 3,
          ((-Complex.I) • (pderiv (R := ℂ) (σ := Fin 43) (sm1GenWCoord j m)).toLinearMap) *
          ((-Complex.I) • (pderiv (R := ℂ) (σ := Fin 43) (sm1GenWCoord j m)).toLinearMap) =
        ∑ i ∈ SW, ((-Complex.I) • (pderiv (R := ℂ) (σ := Fin 43) i).toLinearMap) *
          ((-Complex.I) • (pderiv (R := ℂ) (σ := Fin 43) i).toLinearMap) := by
      rw [← Fintype.sum_prod_type']
      refine Finset.sum_bij (fun p _ => sm1GenWCoord p.1 p.2)
        (fun p _ => by simp [SW, sm1GenWCoord]; omega)
        (fun p₁ _ p₂ _ h => by
          have hv := congrArg Fin.val h; simp [sm1GenWCoord] at hv
          exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))
        (fun i hi => by
          have hi2 := (Finset.mem_filter.mp hi).2
          exact ⟨(⟨(i.val - 27) / 3, by omega⟩, ⟨(i.val - 27) % 3, by omega⟩),
            Finset.mem_univ _, Fin.ext (by simp [sm1GenWCoord]; omega)⟩)
        (fun _ _ => rfl)
    rw [hsum]
    exact mvLinDer_comm_momSq_subset (sm1GenBosGaussMat a) (sm1GenBosGaussMat_skew a) SW
      (fun i hi j hj => by
        have h1 := (Finset.mem_filter.mp hi).2
        have h2 : ¬(27 ≤ j.val ∧ j.val < 36) := by simpa [SW] using hj
        unfold sm1GenBosGaussMat; split_ifs <;> first | omega | rfl)
  have hkinB : sm1GenBosGaussPoly a *
      (∑ j : Fin 3,
        ((-Complex.I) • (pderiv (R := ℂ) (σ := Fin 43) (sm1GenBCoord j)).toLinearMap) *
        ((-Complex.I) • (pderiv (R := ℂ) (σ := Fin 43) (sm1GenBCoord j)).toLinearMap)) =
      (∑ j : Fin 3,
        ((-Complex.I) • (pderiv (R := ℂ) (σ := Fin 43) (sm1GenBCoord j)).toLinearMap) *
        ((-Complex.I) • (pderiv (R := ℂ) (σ := Fin 43) (sm1GenBCoord j)).toLinearMap)) *
      sm1GenBosGaussPoly a := by
    let SB : Finset (Fin 43) := Finset.univ.filter fun i => 36 ≤ i.val ∧ i.val < 39
    have hsum : ∑ j : Fin 3,
          ((-Complex.I) • (pderiv (R := ℂ) (σ := Fin 43) (sm1GenBCoord j)).toLinearMap) *
          ((-Complex.I) • (pderiv (R := ℂ) (σ := Fin 43) (sm1GenBCoord j)).toLinearMap) =
        ∑ i ∈ SB, ((-Complex.I) • (pderiv (R := ℂ) (σ := Fin 43) i).toLinearMap) *
          ((-Complex.I) • (pderiv (R := ℂ) (σ := Fin 43) i).toLinearMap) := by
      refine Finset.sum_bij (fun j _ => sm1GenBCoord j)
        (fun j _ => by simp [SB, sm1GenBCoord]; omega)
        (fun j₁ _ j₂ _ h => by have hv := congrArg Fin.val h; simp [sm1GenBCoord] at hv; exact Fin.ext hv)
        (fun i hi => by
          have hi2 := (Finset.mem_filter.mp hi).2
          exact ⟨⟨i.val - 36, by omega⟩, Finset.mem_univ _, Fin.ext (by simp [sm1GenBCoord]; omega)⟩)
        (fun _ _ => rfl)
    rw [hsum]
    exact mvLinDer_comm_momSq_subset (sm1GenBosGaussMat a) (sm1GenBosGaussMat_skew a) SB
      (fun i hi _ _ => by
        have h1 := (Finset.mem_filter.mp hi).2
        unfold sm1GenBosGaussMat; split_ifs <;> first | omega | rfl)
  have hkinP : sm1GenBosGaussPoly a *
      (∑ r : Fin 4,
        ((-Complex.I) • (pderiv (R := ℂ) (σ := Fin 43) (sm1GenPhiCoord r)).toLinearMap) *
        ((-Complex.I) • (pderiv (R := ℂ) (σ := Fin 43) (sm1GenPhiCoord r)).toLinearMap)) =
      (∑ r : Fin 4,
        ((-Complex.I) • (pderiv (R := ℂ) (σ := Fin 43) (sm1GenPhiCoord r)).toLinearMap) *
        ((-Complex.I) • (pderiv (R := ℂ) (σ := Fin 43) (sm1GenPhiCoord r)).toLinearMap)) *
      sm1GenBosGaussPoly a := by
    let SP : Finset (Fin 43) := Finset.univ.filter fun i => 39 ≤ i.val
    have hsum : ∑ r : Fin 4,
          ((-Complex.I) • (pderiv (R := ℂ) (σ := Fin 43) (sm1GenPhiCoord r)).toLinearMap) *
          ((-Complex.I) • (pderiv (R := ℂ) (σ := Fin 43) (sm1GenPhiCoord r)).toLinearMap) =
        ∑ i ∈ SP, ((-Complex.I) • (pderiv (R := ℂ) (σ := Fin 43) i).toLinearMap) *
          ((-Complex.I) • (pderiv (R := ℂ) (σ := Fin 43) i).toLinearMap) := by
      refine Finset.sum_bij (fun r _ => sm1GenPhiCoord r)
        (fun r _ => by simp [SP, sm1GenPhiCoord])
        (fun r₁ _ r₂ _ h => by have hv := congrArg Fin.val h; simp [sm1GenPhiCoord] at hv; exact Fin.ext hv)
        (fun i hi => by
          have hi2 : 39 ≤ i.val := (Finset.mem_filter.mp hi).2
          exact ⟨⟨i.val - 39, by omega⟩, Finset.mem_univ _, Fin.ext (by simp [sm1GenPhiCoord]; omega)⟩)
        (fun _ _ => rfl)
    rw [hsum]
    exact mvLinDer_comm_momSq_subset (sm1GenBosGaussMat a) (sm1GenBosGaussMat_skew a) SP
      (fun i hi j hj => by
        have h1 : 39 ≤ i.val := (Finset.mem_filter.mp hi).2
        have h2 : ¬39 ≤ j.val := by simpa [SP] using hj
        unfold sm1GenBosGaussMat; split_ifs <;> first | omega | rfl)
  have hFG : sm1GenBosGaussDer a (∑ i : Fin 3, ∑ c : Fin 8, sm1GenGField gs i c * sm1GenGField gs i c) = 0 := by
    rw [map_sum]; refine Finset.sum_eq_zero fun i _ => ?_
    by_cases ha : a.val < 8
    · exact der_sum_sq_eq_zero_of_cov (sm1GenBosGaussDer a)
        (fun c d => (su3GaugeAlgebra.f c d ⟨a.val, ha⟩ : ℂ))
        (fun c d => by dsimp only; rw [su3GaugeAlgebra.antisymm, Complex.ofReal_neg])
        (fun c => sm1GenGField gs i c)
        (fun c => ncBosField_der_cov su3GaugeAlgebra (sm1GenBosGaussDer a) sm1GenKCoord sm1GenGCoord
          ⟨a.val, ha⟩ gs i i c (sm1GenBosGaussDer_k a)
          (fun j x => by simpa [sm1GenStruct, ha] using sm1GenBosGaussDer_G a j x))
    · rw [map_sum]; refine Finset.sum_eq_zero fun c _ => ?_
      have h0 : sm1GenBosGaussDer a (sm1GenGField gs i c) = 0 := by
        unfold sm1GenGField ncBosField ncBosComm
        have hG0 : ∀ j x : Fin 8, sm1GenBosGaussDer a (X (sm1GenGCoord (⟨j.val % 3, by omega⟩) x)) = 0 :=
          fun _ _ => by simp [sm1GenBosGaussDer_G, sm1GenStruct, ha]
        have hG0' : ∀ (j : Fin 3) (x : Fin 8), sm1GenBosGaussDer a (X (sm1GenGCoord j x)) = 0 :=
          fun j x => by
            rw [sm1GenBosGaussDer_G]
            exact Finset.sum_eq_zero fun d _ => by simp [sm1GenStruct, ha]
        simp [map_add, map_sum, Derivation.map_smul, Derivation.leibniz, sm1GenBosGaussDer_k, hG0']
      rw [Derivation.leibniz, h0, smul_zero, add_zero]
  have hFW : sm1GenBosGaussDer a (∑ i : Fin 3, ∑ m : Fin 3, sm1GenWField gw i m * sm1GenWField gw i m) = 0 := by
    rw [map_sum]; refine Finset.sum_eq_zero fun i _ => ?_
    by_cases ha2 : 8 ≤ a.val ∧ a.val < 11
    · exact der_sum_sq_eq_zero_of_cov (sm1GenBosGaussDer a)
        (fun m n => (su2GaugeAlgebra.f m n ⟨a.val - 8, by omega⟩ : ℂ))
        (fun m n => by dsimp only; rw [su2GaugeAlgebra.antisymm, Complex.ofReal_neg])
        (fun m => sm1GenWField gw i m)
        (fun m => ncBosField_der_cov su2GaugeAlgebra (sm1GenBosGaussDer a) sm1GenKCoord sm1GenWCoord
          ⟨a.val - 8, by omega⟩ gw i i m (sm1GenBosGaussDer_k a)
          (fun j x => by
            rw [sm1GenBosGaussDer_W]
            exact Finset.sum_congr rfl fun y _ => by
              have hxy : sm1GenStruct ⟨8 + x.val, by omega⟩ ⟨8 + y.val, by omega⟩ a =
                  su2GaugeAlgebra.f x y ⟨a.val - 8, by omega⟩ := by
                rw [sm1GenStruct_of_su2
                  ⟨by simp only [Fin.val_mk]; omega, by simp only [Fin.val_mk]; omega⟩
                  ⟨by simp only [Fin.val_mk]; omega, by simp only [Fin.val_mk]; omega⟩ ha2]
                change su2Struct ⟨8 + x.val - 8, _⟩ ⟨8 + y.val - 8, _⟩ ⟨a.val - 8, _⟩ =
                  su2Struct x y ⟨a.val - 8, _⟩
                congr 1 <;> (apply Fin.ext; simp)
              rw [hxy]))
    · rw [map_sum]; refine Finset.sum_eq_zero fun m _ => ?_
      have h0 : sm1GenBosGaussDer a (sm1GenWField gw i m) = 0 := by
        unfold sm1GenWField ncBosField ncBosComm
        have hW0 : ∀ (j : Fin 3) (x : Fin 3), sm1GenBosGaussDer a (X (sm1GenWCoord j x)) = 0 :=
          fun j x => by
            rw [sm1GenBosGaussDer_W]
            refine Finset.sum_eq_zero fun n _ => ?_
            have hs : sm1GenStruct ⟨8 + x.val, by omega⟩ ⟨8 + n.val, by omega⟩ a = 0 := by
              unfold sm1GenStruct
              have ha' : a.val < 8 ∨ a.val = 11 := by omega
              rcases ha' with h | h <;> simp [h, show ¬8 + x.val < 8 by omega,
                show 8 + x.val < 11 by omega, show ¬(8 ≤ a.val ∧ a.val < 11) by omega]
            simp [hs]
        simp [map_add, map_sum, Derivation.map_smul, Derivation.leibniz, sm1GenBosGaussDer_k, hW0]
      rw [Derivation.leibniz, h0, smul_zero, add_zero]
  have hFB : sm1GenBosGaussDer a (∑ i : Fin 3, sm1GenBCross i * sm1GenBCross i) = 0 := by
    have hBC : ∀ i : Fin 3, sm1GenBosGaussDer a (sm1GenBCross i) = 0 := fun i => by
      unfold sm1GenBCross
      simp [map_sum, Derivation.map_smul, Derivation.leibniz, sm1GenBosGaussDer_k, sm1GenBosGaussDer_B]
    rw [map_sum]; exact Finset.sum_eq_zero fun i _ => by rw [Derivation.leibniz, hBC i, smul_zero, add_zero]
  have hDP : sm1GenBosGaussDer a
      (∑ j : Fin 3, ∑ r : Fin 4, sm1GenCovPhi gw gY j r * sm1GenCovPhi gw gY j r) = 0 := by
    rw [map_sum]; refine Finset.sum_eq_zero fun j _ => ?_
    by_cases ha : a.val < 8
    · rw [map_sum]; refine Finset.sum_eq_zero fun r _ => by
        rw [Derivation.leibniz, sm1GenBosGaussDer_covPhi_su3 a ha, smul_zero, add_zero]
    · by_cases ha' : a.val < 11
      · exact der_sum_sq_eq_zero_of_cov (sm1GenBosGaussDer a)
          (fun r s => (smQuatTgen ⟨a.val - 8, by omega⟩ r s : ℂ))
          (fun r s => by dsimp only; rw [smQuatTgen_antisymm, Complex.ofReal_neg])
          (fun r => sm1GenCovPhi gw gY j r)
          (fun r => sm1GenBosGaussDer_covPhi_su2 a ⟨by omega, ha'⟩ gw gY j r)
      · have ha11 : a = 11 := Fin.ext (by omega)
        subst ha11
        exact der_sum_sq_eq_zero_of_cov (sm1GenBosGaussDer 11)
          (fun r s => (-smQuatYgen r s : ℂ))
          (fun r s => by dsimp only; rw [smQuatYgen_antisymm]; push_cast; ring)
          (fun r => sm1GenCovPhi gw gY j r)
          (fun r => sm1GenBosGaussDer_covPhi_u1 gw gY j r)
  have hPot : sm1GenBosGaussDer a
      ((sm1GenPhiNormSq - C ((v ^ 2 : ℝ) : ℂ)) * (sm1GenPhiNormSq - C ((v ^ 2 : ℝ) : ℂ))) = 0 := by
    have hd0 : sm1GenBosGaussDer a (sm1GenPhiNormSq - C ((v ^ 2 : ℝ) : ℂ)) = 0 := by
      rw [map_sub, sm1GenBosGaussDer_phiNormSq, ← MvPolynomial.algebraMap_eq,
        Derivation.map_algebraMap, sub_zero]
    rw [Derivation.leibniz, hd0]; simp
  have hFG' : sm1GenBosGaussPoly a *
      mulOp (∑ i : Fin 3, ∑ c : Fin 8, sm1GenGField gs i c * sm1GenGField gs i c) =
      mulOp (∑ i : Fin 3, ∑ c : Fin 8, sm1GenGField gs i c * sm1GenGField gs i c) *
      sm1GenBosGaussPoly a := by
    simpa [sm1GenBosGaussPoly] using mvDer_comm_mulOp_eq_zero (sm1GenBosGaussDer a) _ hFG
  have hFW' : sm1GenBosGaussPoly a *
      mulOp (∑ i : Fin 3, ∑ m : Fin 3, sm1GenWField gw i m * sm1GenWField gw i m) =
      mulOp (∑ i : Fin 3, ∑ m : Fin 3, sm1GenWField gw i m * sm1GenWField gw i m) *
      sm1GenBosGaussPoly a := by
    simpa [sm1GenBosGaussPoly] using mvDer_comm_mulOp_eq_zero (sm1GenBosGaussDer a) _ hFW
  have hFB' : sm1GenBosGaussPoly a * mulOp (∑ i : Fin 3, sm1GenBCross i * sm1GenBCross i) =
      mulOp (∑ i : Fin 3, sm1GenBCross i * sm1GenBCross i) * sm1GenBosGaussPoly a := by
    simpa [sm1GenBosGaussPoly] using mvDer_comm_mulOp_eq_zero (sm1GenBosGaussDer a) _ hFB
  have hDP' : sm1GenBosGaussPoly a *
      mulOp (∑ j : Fin 3, ∑ r : Fin 4, sm1GenCovPhi gw gY j r * sm1GenCovPhi gw gY j r) =
      mulOp (∑ j : Fin 3, ∑ r : Fin 4, sm1GenCovPhi gw gY j r * sm1GenCovPhi gw gY j r) *
      sm1GenBosGaussPoly a := by
    simpa [sm1GenBosGaussPoly] using mvDer_comm_mulOp_eq_zero (sm1GenBosGaussDer a) _ hDP
  have hPot' : sm1GenBosGaussPoly a *
      mulOp ((sm1GenPhiNormSq - C ((v ^ 2 : ℝ) : ℂ)) * (sm1GenPhiNormSq - C ((v ^ 2 : ℝ) : ℂ))) =
      mulOp ((sm1GenPhiNormSq - C ((v ^ 2 : ℝ) : ℂ)) * (sm1GenPhiNormSq - C ((v ^ 2 : ℝ) : ℂ))) *
      sm1GenBosGaussPoly a := by
    simpa [sm1GenBosGaussPoly] using mvDer_comm_mulOp_eq_zero (sm1GenBosGaussDer a) _ hPot
  unfold sm1GenBosHamPoly
  have hkin : sm1GenBosGaussPoly a *
      ((∑ j : Fin 3, ∑ c : Fin 8,
          ((-Complex.I) • (pderiv (R := ℂ) (σ := Fin 43) (sm1GenGCoord j c)).toLinearMap) *
          ((-Complex.I) • (pderiv (R := ℂ) (σ := Fin 43) (sm1GenGCoord j c)).toLinearMap)) +
       (∑ j : Fin 3, ∑ m : Fin 3,
          ((-Complex.I) • (pderiv (R := ℂ) (σ := Fin 43) (sm1GenWCoord j m)).toLinearMap) *
          ((-Complex.I) • (pderiv (R := ℂ) (σ := Fin 43) (sm1GenWCoord j m)).toLinearMap)) +
       (∑ j : Fin 3,
          ((-Complex.I) • (pderiv (R := ℂ) (σ := Fin 43) (sm1GenBCoord j)).toLinearMap) *
          ((-Complex.I) • (pderiv (R := ℂ) (σ := Fin 43) (sm1GenBCoord j)).toLinearMap)) +
       (∑ r : Fin 4,
          ((-Complex.I) • (pderiv (R := ℂ) (σ := Fin 43) (sm1GenPhiCoord r)).toLinearMap) *
          ((-Complex.I) • (pderiv (R := ℂ) (σ := Fin 43) (sm1GenPhiCoord r)).toLinearMap))) =
      ((∑ j : Fin 3, ∑ c : Fin 8,
          ((-Complex.I) • (pderiv (R := ℂ) (σ := Fin 43) (sm1GenGCoord j c)).toLinearMap) *
          ((-Complex.I) • (pderiv (R := ℂ) (σ := Fin 43) (sm1GenGCoord j c)).toLinearMap)) +
       (∑ j : Fin 3, ∑ m : Fin 3,
          ((-Complex.I) • (pderiv (R := ℂ) (σ := Fin 43) (sm1GenWCoord j m)).toLinearMap) *
          ((-Complex.I) • (pderiv (R := ℂ) (σ := Fin 43) (sm1GenWCoord j m)).toLinearMap)) +
       (∑ j : Fin 3,
          ((-Complex.I) • (pderiv (R := ℂ) (σ := Fin 43) (sm1GenBCoord j)).toLinearMap) *
          ((-Complex.I) • (pderiv (R := ℂ) (σ := Fin 43) (sm1GenBCoord j)).toLinearMap)) +
       (∑ r : Fin 4,
          ((-Complex.I) • (pderiv (R := ℂ) (σ := Fin 43) (sm1GenPhiCoord r)).toLinearMap) *
          ((-Complex.I) • (pderiv (R := ℂ) (σ := Fin 43) (sm1GenPhiCoord r)).toLinearMap))) *
      sm1GenBosGaussPoly a := by
    rw [mul_add, mul_add, mul_add, add_mul, add_mul, add_mul, hkinG, hkinW, hkinB, hkinP]
  rw [mul_add, mul_add, mul_add, mul_add, mul_add, add_mul, add_mul, add_mul, add_mul, add_mul]
  rw [mul_smul_comm, mul_smul_comm, mul_smul_comm, mul_smul_comm, mul_smul_comm, mul_smul_comm,
      smul_mul_assoc, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc]
  rw [hkin, hFG', hFW', hFB', hDP', hPot']

/-! ## Part 3 — 32-mode 1-generation chiral fermions (`FermiFock 32`) & exact anomaly cancellation -/

/-- Block-diagonal matrix on `Fin 32` (`0..23` quarks, `24..31` leptons). -/
def sm1GenFermiBlock (Q : Matrix (Fin 24) (Fin 24) ℂ) (L : Matrix (Fin 8) (Fin 8) ℂ) :
    Matrix (Fin 32) (Fin 32) ℂ := fun r c =>
  if hr : r.val < 24 then
    if hc : c.val < 24 then Q ⟨r.val, hr⟩ ⟨c.val, hc⟩ else 0
  else
    if hc : c.val < 24 then 0 else L ⟨r.val - 24, by omega⟩ ⟨c.val - 24, by omega⟩

theorem sm1GenFermiBlock_mul (Q₁ Q₂ : Matrix (Fin 24) (Fin 24) ℂ) (L₁ L₂ : Matrix (Fin 8) (Fin 8) ℂ) :
    sm1GenFermiBlock Q₁ L₁ * sm1GenFermiBlock Q₂ L₂ = sm1GenFermiBlock (Q₁ * Q₂) (L₁ * L₂) := by
  ext r c
  simp only [Matrix.mul_apply, sm1GenFermiBlock]
  have hsplit : ∀ f : Fin 32 → ℂ,
      ∑ k : Fin 32, f k =
        (∑ k : Fin 24, f ⟨k.val, by omega⟩) + (∑ k : Fin 8, f ⟨24 + k.val, by omega⟩) := fun f => by
    have h1 := Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin 32 => k.val < 24) f
    rw [← h1]
    refine congrArg₂ (· + ·) ?_ ?_
    · refine Finset.sum_bij (fun k hk => ⟨k.val, (Finset.mem_filter.mp hk).2⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
        (fun k _ => ⟨⟨k.val, by omega⟩, by simp [k.isLt], rfl⟩) (fun _ _ => rfl)
    · refine Finset.sum_bij (fun k hk => ⟨k.val - 24, by
        have := (Finset.mem_filter.mp hk).2; omega⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun k₁ hk₁ k₂ hk₂ h => by
          have h1 := (Finset.mem_filter.mp hk₁).2
          have h2 := (Finset.mem_filter.mp hk₂).2
          have hv : k₁.val - 24 = k₂.val - 24 := congrArg Fin.val h
          apply Fin.ext; omega)
        (fun k _ => ⟨⟨24 + k.val, by omega⟩, by simp, by apply Fin.ext; simp⟩)
        (fun k hk => by
          have hk2 := (Finset.mem_filter.mp hk).2
          congr 1; apply Fin.ext; dsimp only; omega)
  rw [hsplit]
  by_cases hr : r.val < 24 <;> by_cases hc : c.val < 24 <;> simp [hr, hc]

theorem sm1GenFermiBlock_zero :
    sm1GenFermiBlock (0 : Matrix (Fin 24) (Fin 24) ℂ) (0 : Matrix (Fin 8) (Fin 8) ℂ) = 0 := by
  ext r c; by_cases hr : r.val < 24 <;> by_cases hc : c.val < 24 <;> simp [sm1GenFermiBlock, hr, hc]

theorem sm1GenFermiBlock_sub (Q₁ Q₂ : Matrix (Fin 24) (Fin 24) ℂ) (L₁ L₂ : Matrix (Fin 8) (Fin 8) ℂ) :
    sm1GenFermiBlock Q₁ L₁ - sm1GenFermiBlock Q₂ L₂ = sm1GenFermiBlock (Q₁ - Q₂) (L₁ - L₂) := by
  ext r c; by_cases hr : r.val < 24 <;> by_cases hc : c.val < 24 <;> simp [sm1GenFermiBlock, hr, hc]

theorem sm1GenFermiBlock_smul (z : ℂ) (Q : Matrix (Fin 24) (Fin 24) ℂ) (L : Matrix (Fin 8) (Fin 8) ℂ) :
    z • sm1GenFermiBlock Q L = sm1GenFermiBlock (z • Q) (z • L) := by
  ext r c; by_cases hr : r.val < 24 <;> by_cases hc : c.val < 24 <;> simp [sm1GenFermiBlock, hr, hc]

theorem sm1GenFermiBlock_sum {ι : Type*} (s : Finset ι)
    (Q : ι → Matrix (Fin 24) (Fin 24) ℂ) (L : ι → Matrix (Fin 8) (Fin 8) ℂ) :
    ∑ i ∈ s, sm1GenFermiBlock (Q i) (L i) = sm1GenFermiBlock (∑ i ∈ s, Q i) (∑ i ∈ s, L i) := by
  ext r c; by_cases hr : r.val < 24 <;> by_cases hc : c.val < 24 <;>
    simp [sm1GenFermiBlock, hr, hc, Matrix.sum_apply]

/-- Equivalence `Fin 24 ≃ Fin 3 × Fin 8` (3 color × 8 Weyl-spin-species for quarks). -/
def sm1GenQuarkIdx : Fin 24 ≃ Fin 3 × Fin 8 := (@finProdFinEquiv 3 8).symm

/-- Quark Kronecker product `C ⊗ E` on `Fin 24`. -/
def sm1GenQuarkKron (C : Matrix (Fin 3) (Fin 3) ℂ) (E : Matrix (Fin 8) (Fin 8) ℂ) :
    Matrix (Fin 24) (Fin 24) ℂ :=
  fun r c => C (sm1GenQuarkIdx r).1 (sm1GenQuarkIdx c).1 * E (sm1GenQuarkIdx r).2 (sm1GenQuarkIdx c).2

theorem sm1GenQuarkKron_mul (C₁ C₂ : Matrix (Fin 3) (Fin 3) ℂ) (E₁ E₂ : Matrix (Fin 8) (Fin 8) ℂ) :
    sm1GenQuarkKron C₁ E₁ * sm1GenQuarkKron C₂ E₂ = sm1GenQuarkKron (C₁ * C₂) (E₁ * E₂) := by
  ext r c; simp only [Matrix.mul_apply, sm1GenQuarkKron]
  calc ∑ k : Fin 24,
          C₁ (sm1GenQuarkIdx r).1 (sm1GenQuarkIdx k).1 * E₁ (sm1GenQuarkIdx r).2 (sm1GenQuarkIdx k).2 *
          (C₂ (sm1GenQuarkIdx k).1 (sm1GenQuarkIdx c).1 * E₂ (sm1GenQuarkIdx k).2 (sm1GenQuarkIdx c).2)
      = ∑ p : Fin 3 × Fin 8,
          (C₁ (sm1GenQuarkIdx r).1 p.1 * C₂ p.1 (sm1GenQuarkIdx c).1) *
          (E₁ (sm1GenQuarkIdx r).2 p.2 * E₂ p.2 (sm1GenQuarkIdx c).2) :=
          Fintype.sum_equiv sm1GenQuarkIdx _ _ fun k => by ring
    _ = ∑ i : Fin 3, ∑ j : Fin 8,
          (C₁ (sm1GenQuarkIdx r).1 i * C₂ i (sm1GenQuarkIdx c).1) *
          (E₁ (sm1GenQuarkIdx r).2 j * E₂ j (sm1GenQuarkIdx c).2) := Fintype.sum_prod_type _
    _ = (∑ i : Fin 3, C₁ (sm1GenQuarkIdx r).1 i * C₂ i (sm1GenQuarkIdx c).1) *
        (∑ j : Fin 8, E₁ (sm1GenQuarkIdx r).2 j * E₂ j (sm1GenQuarkIdx c).2) := by
          simp_rw [← Finset.mul_sum, ← Finset.sum_mul]

theorem sm1GenQuarkKron_sub_left (C₁ C₂ : Matrix (Fin 3) (Fin 3) ℂ) (E : Matrix (Fin 8) (Fin 8) ℂ) :
    sm1GenQuarkKron C₁ E - sm1GenQuarkKron C₂ E = sm1GenQuarkKron (C₁ - C₂) E := by
  ext r c; simp [sm1GenQuarkKron, sub_mul]

theorem sm1GenQuarkKron_sub_right (C : Matrix (Fin 3) (Fin 3) ℂ) (E₁ E₂ : Matrix (Fin 8) (Fin 8) ℂ) :
    sm1GenQuarkKron C E₁ - sm1GenQuarkKron C E₂ = sm1GenQuarkKron C (E₁ - E₂) := by
  ext r c; simp [sm1GenQuarkKron, mul_sub]

theorem sm1GenQuarkKron_smul_left (z : ℂ) (C : Matrix (Fin 3) (Fin 3) ℂ) (E : Matrix (Fin 8) (Fin 8) ℂ) :
    sm1GenQuarkKron (z • C) E = z • sm1GenQuarkKron C E := by
  ext r c; simp [sm1GenQuarkKron, mul_assoc]

theorem sm1GenQuarkKron_smul_right (z : ℂ) (C : Matrix (Fin 3) (Fin 3) ℂ) (E : Matrix (Fin 8) (Fin 8) ℂ) :
    sm1GenQuarkKron C (z • E) = z • sm1GenQuarkKron C E := by
  ext r c; simp [sm1GenQuarkKron]; ring

theorem sm1GenQuarkKron_sum_left {ι : Type*} (s : Finset ι)
    (C : ι → Matrix (Fin 3) (Fin 3) ℂ) (E : Matrix (Fin 8) (Fin 8) ℂ) :
    sm1GenQuarkKron (∑ i ∈ s, C i) E = ∑ i ∈ s, sm1GenQuarkKron (C i) E := by
  ext r c; simp [sm1GenQuarkKron, Matrix.sum_apply, Finset.sum_mul]

theorem sm1GenQuarkKron_sum_right {ι : Type*} (s : Finset ι)
    (C : Matrix (Fin 3) (Fin 3) ℂ) (E : ι → Matrix (Fin 8) (Fin 8) ℂ) :
    sm1GenQuarkKron C (∑ i ∈ s, E i) = ∑ i ∈ s, sm1GenQuarkKron C (E i) := by
  ext r c; simp [sm1GenQuarkKron, Matrix.sum_apply, Finset.mul_sum]

/-- Quark EW species generator (`Y = (1/6, 1/6, 2/3, -1/3)`), reusing `ewDoubletSpecGen`. -/
def sm1GenQuarkEwSpec (a : Fin 4) : Matrix (Fin 4) (Fin 4) ℂ :=
  ewDoubletSpecGen (1 / 6) (2 / 3) (-1 / 3) a

/-- Quark EW 1-particle generator on `Fin 8`. -/
def sm1GenQuarkEw1P (a : Fin 4) : Matrix (Fin 8) (Fin 8) ℂ :=
  ewLepKron 1 (sm1GenQuarkEwSpec a)

/-- Quark Weyl Dirac matrix on `Fin 24`. -/
def sm1GenQuarkDirac1P (j : Fin 3) : Matrix (Fin 24) (Fin 24) ℂ :=
  sm1GenQuarkKron 1 (ewLepKron (pauli j) ewLepChiralSpec)

/-- Quark Yukawa matrix on `Fin 24`, reusing `ewDoubletYukawaSpec yu yd`. -/
def sm1GenQuarkYukawa1P (yu yd : ℝ) (r : Fin 4) : Matrix (Fin 24) (Fin 24) ℂ :=
  sm1GenQuarkKron 1 (ewLepKron 1 (ewDoubletYukawaSpec yu yd r))

/-- Quark `SU(3)_C × SU(2)_L × U(1)_Y` generator on `Fin 24`. -/
def sm1GenQuarkGen1P (a : Fin 12) : Matrix (Fin 24) (Fin 24) ℂ :=
  if ha : a.val < 8 then sm1GenQuarkKron (su3gen ⟨a.val, ha⟩) 1
  else sm1GenQuarkKron 1 (sm1GenQuarkEw1P ⟨a.val - 8, by omega⟩)

/-- Quark gauge-current coupling matrix on `Fin 24`. -/
def sm1GenQuarkCurr1P (j : Fin 3) (a : Fin 12) : Matrix (Fin 24) (Fin 24) ℂ :=
  if ha : a.val < 8 then sm1GenQuarkKron (su3gen ⟨a.val, ha⟩) (ewLepKron (pauli j) ewLepChiralSpec)
  else sm1GenQuarkKron 1 (ewLepKron (pauli j) (ewLepChiralSpec * sm1GenQuarkEwSpec ⟨a.val - 8, by omega⟩))

/-- Full 1-gen SM 1-particle gauge generator on `Fin 32` (`24` quarks + `8` leptons). -/
def sm1GenFermiGen1P (a : Fin 12) : Matrix (Fin 32) (Fin 32) ℂ :=
  sm1GenFermiBlock (sm1GenQuarkGen1P a)
    (if ha : a.val < 8 then 0 else ewLepGen1P ⟨a.val - 8, by omega⟩)

/-- Full 1-gen SM 1-particle chiral Weyl Dirac matrix on `Fin 32`. -/
def sm1GenFermiDirac1P (j : Fin 3) : Matrix (Fin 32) (Fin 32) ℂ :=
  sm1GenFermiBlock (sm1GenQuarkDirac1P j) (ewLepDirac1P j)

/-- Full 1-gen SM 1-particle gauge-current matrix on `Fin 32`. -/
def sm1GenFermiCurr1P (j : Fin 3) (a : Fin 12) : Matrix (Fin 32) (Fin 32) ℂ :=
  sm1GenFermiBlock (sm1GenQuarkCurr1P j a)
    (if ha : a.val < 8 then 0 else ewLepGaugeCurr1P j ⟨a.val - 8, by omega⟩)

/-- Full 1-gen SM 1-particle Hermitian Yukawa matrix on `Fin 32` (all 4 Yukawas `yu, yd, yν, ye`). -/
def sm1GenFermiYukawa1P (yu yd yν ye : ℝ) (r : Fin 4) : Matrix (Fin 32) (Fin 32) ℂ :=
  sm1GenFermiBlock (sm1GenQuarkYukawa1P yu yd r) (ewLepYukawa1P yν ye r)

/-! ### Exact 4-way 1-generation chiral anomaly cancellation on `FermiFock 32` -/

/-- Hypercharge `Y` diagonal matrix on all 32 Weyl modes. -/
def sm1GenHypercharge1P : Matrix (Fin 32) (Fin 32) ℂ := sm1GenFermiGen1P 11

/-- Chirality `γ₅` (`+1` left-handed, `-1` right-handed) on all 32 Weyl modes. -/
def sm1GenChirality1P : Matrix (Fin 32) (Fin 32) ℂ :=
  sm1GenFermiBlock (sm1GenQuarkKron 1 (ewLepKron 1 ewLepChiralSpec)) (ewLepKron 1 ewLepChiralSpec)

private lemma sm1Gen_trace_block (Q : Matrix (Fin 24) (Fin 24) ℂ) (L : Matrix (Fin 8) (Fin 8) ℂ) :
    (sm1GenFermiBlock Q L).trace = Q.trace + L.trace := by
  simp only [Matrix.trace, Matrix.diag]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin 32 => k.val < 24)]
  refine congrArg₂ (· + ·) ?_ ?_
  · refine Finset.sum_bij (fun k hk => ⟨k.val, (Finset.mem_filter.mp hk).2⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
      (fun k _ => ⟨⟨k.val, by omega⟩, by simp [k.isLt], rfl⟩)
      (fun k hk => by simp [sm1GenFermiBlock, (Finset.mem_filter.mp hk).2])
  · refine Finset.sum_bij (fun k hk => ⟨k.val - 24, by have := (Finset.mem_filter.mp hk).2; omega⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun k₁ hk₁ k₂ hk₂ h => by
        have h1 := (Finset.mem_filter.mp hk₁).2
        have h2 := (Finset.mem_filter.mp hk₂).2
        have hv : k₁.val - 24 = k₂.val - 24 := congrArg Fin.val h
        apply Fin.ext; omega)
      (fun k _ => ⟨⟨24 + k.val, by omega⟩, by simp, by apply Fin.ext; simp⟩)
      (fun k hk => by simp [sm1GenFermiBlock, (Finset.mem_filter.mp hk).2])

private lemma sm1Gen_trace_quarkKron (C : Matrix (Fin 3) (Fin 3) ℂ) (S : Matrix (Fin 2) (Fin 2) ℂ)
    (F : Matrix (Fin 4) (Fin 4) ℂ) :
    (sm1GenQuarkKron C (ewLepKron S F)).trace = C.trace * (S.trace * F.trace) := by
  simp only [Matrix.trace, Matrix.diag, sm1GenQuarkKron, ewLepKron]
  rw [Fintype.sum_equiv sm1GenQuarkIdx _ (fun p =>
    C p.1 p.1 * (S (ewLepIdx p.2).1 (ewLepIdx p.2).1 * F (ewLepIdx p.2).2 (ewLepIdx p.2).2))
    (fun _ => rfl), Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum]
  rw [← Finset.sum_mul]; congr 1
  rw [Fintype.sum_equiv ewLepIdx _ (fun q => S q.1 q.1 * F q.2 q.2) (fun _ => rfl),
    Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum]; rw [← Finset.sum_mul]

private lemma sm1Gen_trace_ewLepKron (S : Matrix (Fin 2) (Fin 2) ℂ) (F : Matrix (Fin 4) (Fin 4) ℂ) :
    (ewLepKron S F).trace = S.trace * F.trace := by
  simp only [Matrix.trace, Matrix.diag, ewLepKron]
  rw [Fintype.sum_equiv ewLepIdx _ (fun q => S q.1 q.1 * F q.2 q.2) (fun _ => rfl),
    Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum]; rw [← Finset.sum_mul]

/-- **Anomaly 1 (gravitational–`U(1)_Y`):** `Tr(γ₅ Y) = 0`. -/
theorem sm1Gen_anomaly_grav_U1Y :
    (sm1GenChirality1P * sm1GenHypercharge1P).trace = 0 := by
  simp only [sm1GenChirality1P, sm1GenHypercharge1P, sm1GenFermiGen1P,
    show ¬(11 : Fin 12).val < 8 by decide, dite_false, sm1GenFermiBlock_mul,
    sm1GenQuarkGen1P, sm1GenQuarkEw1P, ewLepGen1P, sm1GenQuarkKron_mul, ewLepKron_mul, one_mul,
    sm1Gen_trace_block, sm1Gen_trace_quarkKron, sm1Gen_trace_ewLepKron]
  rw [show (⟨(11 : Fin 12).val - 8, by decide⟩ : Fin 4) = 3 from rfl]
  simp [Matrix.trace, Matrix.diag, sm1GenQuarkEwSpec, ewLepSpecGen, ewDoubletSpecGen,
    ewLepChiralSpec, blockDiag2, Matrix.mul_apply, Fin.sum_univ_four]
  norm_num

/-- **Anomaly 2 (cubic `U(1)_Y³`):** `Tr(γ₅ Y³) = 0` (`-3/2 + 3/2 = 0`). -/
theorem sm1Gen_anomaly_U1Y_cubed :
    (sm1GenChirality1P * (sm1GenHypercharge1P * sm1GenHypercharge1P * sm1GenHypercharge1P)).trace = 0 := by
  simp only [sm1GenChirality1P, sm1GenHypercharge1P, sm1GenFermiGen1P,
    show ¬(11 : Fin 12).val < 8 by decide, dite_false, sm1GenFermiBlock_mul,
    sm1GenQuarkGen1P, sm1GenQuarkEw1P, ewLepGen1P, sm1GenQuarkKron_mul, ewLepKron_mul, one_mul,
    sm1Gen_trace_block, sm1Gen_trace_quarkKron, sm1Gen_trace_ewLepKron]
  simp [Matrix.trace, Matrix.diag, sm1GenQuarkEwSpec, ewLepSpecGen, ewDoubletSpecGen,
    ewLepChiralSpec, blockDiag2, Matrix.mul_apply, Fin.sum_univ_four]
  norm_num

/-- **Anomaly 3 (`SU(3)_C² × U(1)_Y`):** `∀ a : Fin 8, Tr(γ₅ T_a² Y) = 0`. -/
theorem sm1Gen_anomaly_SU3_sq_U1Y (a : Fin 8) :
    (sm1GenChirality1P * (sm1GenFermiGen1P ⟨a.val, by omega⟩ *
      sm1GenFermiGen1P ⟨a.val, by omega⟩ * sm1GenHypercharge1P)).trace = 0 := by
  simp only [sm1GenChirality1P, sm1GenHypercharge1P, sm1GenFermiGen1P, a.isLt, dite_true,
    show ¬(11 : Fin 12).val < 8 by decide, dite_false, sm1GenFermiBlock_mul,
    mul_zero, zero_mul, sm1GenQuarkGen1P, sm1GenQuarkEw1P, sm1GenQuarkKron_mul,
    ewLepKron_mul, one_mul, mul_one, sm1Gen_trace_block, sm1Gen_trace_quarkKron,
    Matrix.trace_zero, add_zero]
  have hQ0 : (ewLepChiralSpec * sm1GenQuarkEwSpec 3).trace = 0 := by
    simp [Matrix.trace, Matrix.diag, sm1GenQuarkEwSpec, ewDoubletSpecGen, ewLepChiralSpec,
      blockDiag2, Matrix.mul_apply, Fin.sum_univ_four]
    norm_num
  rw [show (⟨(11 : Fin 12).val - 8, by decide⟩ : Fin 4) = 3 from rfl, hQ0, mul_zero, mul_zero]

/-- **Anomaly 4 (`SU(2)_L² × U(1)_Y`):** `∀ m : Fin 3, Tr(γ₅ τ_m² Y) = 0`. -/
theorem sm1Gen_anomaly_SU2_sq_U1Y (m : Fin 3) :
    (sm1GenChirality1P * (sm1GenFermiGen1P ⟨8 + m.val, by omega⟩ *
      sm1GenFermiGen1P ⟨8 + m.val, by omega⟩ * sm1GenHypercharge1P)).trace = 0 := by
  have hnm : ¬(8 + m.val < 8) := by omega
  have hsub : (⟨8 + m.val - 8, by omega⟩ : Fin 4) = ⟨m.val, by omega⟩ :=
    Fin.ext (by simp only [Fin.val_mk]; omega)
  simp only [sm1GenChirality1P, sm1GenHypercharge1P, sm1GenFermiGen1P, hnm, dite_false,
    show ¬(11 : Fin 12).val < 8 by decide, sm1GenFermiBlock_mul,
    sm1GenQuarkGen1P, sm1GenQuarkEw1P, ewLepGen1P, sm1GenQuarkKron_mul, ewLepKron_mul,
    one_mul, sm1Gen_trace_block, sm1Gen_trace_quarkKron, sm1Gen_trace_ewLepKron, hsub]
  rw [show (⟨(11 : Fin 12).val - 8, by decide⟩ : Fin 4) = 3 from rfl]
  have hsu2 : (su2gen m * su2gen m).trace = (1 / 2 : ℂ) := by
    fin_cases m
    · simp [su2gen, pauli, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
    · simp [su2gen, pauli, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two]
      ring_nf; rw [Complex.I_sq]; norm_num
    · simp [su2gen, pauli, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  have htr2 : (su2gen m * su2gen m) 0 0 + (su2gen m * su2gen m) 1 1 = (1 / 2 : ℂ) := by
    simpa [Matrix.trace, Matrix.diag, Fin.sum_univ_two] using hsu2
  have hQ : (ewLepChiralSpec * (sm1GenQuarkEwSpec ⟨m.val, by omega⟩ *
      sm1GenQuarkEwSpec ⟨m.val, by omega⟩ * sm1GenQuarkEwSpec 3)).trace = (1 / 12 : ℂ) := by
    simp only [sm1GenQuarkEwSpec, ewDoubletSpecGen, m.isLt, dite_true,
      show ¬(3 : Fin 4).val < 3 by decide, dite_false, ewLepChiralSpec,
      blockDiag2_mul_blockDiag2, zero_mul, mul_zero]
    simp [Matrix.trace, Matrix.diag, blockDiag2, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_four]
    rw [show (su2gen m 0 0 * su2gen m 0 0 + su2gen m 0 1 * su2gen m 1 0) = (su2gen m * su2gen m) 0 0 by
          simp [Matrix.mul_apply, Fin.sum_univ_two],
        show (su2gen m 1 0 * su2gen m 0 1 + su2gen m 1 1 * su2gen m 1 1) = (su2gen m * su2gen m) 1 1 by
          simp [Matrix.mul_apply, Fin.sum_univ_two]]
    linear_combination (1 / 6 : ℂ) * htr2
  have hL : (ewLepChiralSpec * (ewLepSpecGen ⟨m.val, by omega⟩ *
      ewLepSpecGen ⟨m.val, by omega⟩ * ewLepSpecGen 3)).trace = (-1 / 4 : ℂ) := by
    simp only [ewLepSpecGen, ewDoubletSpecGen, m.isLt, dite_true,
      show ¬(3 : Fin 4).val < 3 by decide, dite_false, ewLepChiralSpec,
      blockDiag2_mul_blockDiag2, zero_mul, mul_zero]
    simp [Matrix.trace, Matrix.diag, blockDiag2, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_four]
    rw [show (su2gen m 0 0 * su2gen m 0 0 + su2gen m 0 1 * su2gen m 1 0) = (su2gen m * su2gen m) 0 0 by
          simp [Matrix.mul_apply, Fin.sum_univ_two],
        show (su2gen m 1 0 * su2gen m 0 1 + su2gen m 1 1 * su2gen m 1 1) = (su2gen m * su2gen m) 1 1 by
          simp [Matrix.mul_apply, Fin.sum_univ_two]]
    linear_combination (-1 / 2 : ℂ) * htr2
  rw [hQ, hL]
  simp [Matrix.trace, Matrix.diag, Fin.sum_univ_three, Fin.sum_univ_two]
  norm_num

/-! ### Exact Lie closure and Dirac / current / Yukawa covariance on `Fin 32` -/

theorem sm1GenFermiGen1P_closes (a b : Fin 12) :
    sm1GenFermiGen1P a * sm1GenFermiGen1P b - sm1GenFermiGen1P b * sm1GenFermiGen1P a =
      Complex.I • ∑ c : Fin 12, (sm1GenGaugeAlgebra.f a b c : ℂ) • sm1GenFermiGen1P c := by
  have hsubQ : ∀ C : Matrix (Fin 3) (Fin 3) ℂ, ∀ E₁ E₂ : Matrix (Fin 8) (Fin 8) ℂ,
      sm1GenQuarkKron C E₁ - sm1GenQuarkKron C E₂ = sm1GenQuarkKron C (E₁ - E₂) :=
    sm1GenQuarkKron_sub_right
  by_cases ha : a.val < 8 <;> by_cases hb : b.val < 8
  · simp only [sm1GenFermiGen1P, ha, hb, dite_true, sm1GenFermiBlock_mul, sm1GenFermiBlock_sub,
      mul_zero, sub_self, sm1GenQuarkGen1P, sm1GenQuarkKron_mul, one_mul, sm1GenQuarkKron_sub_left]
    rw [show su3gen ⟨a.val, ha⟩ * su3gen ⟨b.val, hb⟩ - su3gen ⟨b.val, hb⟩ * su3gen ⟨a.val, ha⟩ =
        Complex.I • ∑ c : Fin 8, (su3Fabc ⟨a.val, ha⟩ ⟨b.val, hb⟩ c : ℂ) • su3gen c from
        su3gen_closes ⟨a.val, ha⟩ ⟨b.val, hb⟩,
      sm1GenQuarkKron_smul_left, sm1GenQuarkKron_sum_left]
    simp_rw [sm1GenFermiBlock_smul, sm1GenFermiBlock_sum]
    have hL : (0 : Matrix (Fin 8) (Fin 8) ℂ) =
        ∑ c : Fin 12, (sm1GenGaugeAlgebra.f a b c : ℂ) •
          (if hc : c.val < 8 then 0 else ewLepGen1P ⟨c.val - 8, by omega⟩) := by
      symm; refine Finset.sum_eq_zero fun c _ => ?_
      by_cases hc : c.val < 8
      · simp [hc]
      · have hf0 : sm1GenGaugeAlgebra.f a b c = 0 :=
          sm1GenStruct_zero_cross_su3 ha (fun h => hc h.2)
        simp [hf0]
    have hsumQ : ∑ c : Fin 8, (su3Fabc ⟨a.val, ha⟩ ⟨b.val, hb⟩ c : ℂ) • sm1GenQuarkKron (su3gen c) 1 =
        ∑ c : Fin 12, (sm1GenGaugeAlgebra.f a b c : ℂ) • sm1GenQuarkGen1P c := by
      refine (Finset.sum_subset
        (Finset.subset_univ (Finset.univ.filter fun c : Fin 12 => c.val < 8))
        fun c _ hc => ?_).symm.trans ?_ |> Eq.symm
      · have : ¬c.val < 8 := by simpa using hc
        have hf0 : sm1GenGaugeAlgebra.f a b c = 0 :=
          sm1GenStruct_zero_cross_su3 ha (fun h => this h.2)
        simp [hf0]
      · refine Finset.sum_bij (fun c hc => ⟨c.val, (Finset.mem_filter.mp hc).2⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
          (fun c _ => ⟨⟨c.val, by omega⟩, by simp [c.isLt], rfl⟩)
          (fun c hc => by
            have hc8 : c.val < 8 := (Finset.mem_filter.mp hc).2
            simp only [sm1GenQuarkGen1P, hc8, dite_true]
            change (sm1GenStruct a b c : ℂ) • _ = _
            rw [sm1GenStruct_of_lt8 ha hb hc8]; rfl)
    congr 1
    rw [← sm1GenFermiBlock_sum]
    rw [show ∑ c : Fin 8, sm1GenQuarkKron ((su3Fabc ⟨a.val, ha⟩ ⟨b.val, hb⟩ c : ℂ) • su3gen c) 1 =
        ∑ c : Fin 8, (su3Fabc ⟨a.val, ha⟩ ⟨b.val, hb⟩ c : ℂ) • sm1GenQuarkKron (su3gen c) 1 from
      Finset.sum_congr rfl fun c _ => sm1GenQuarkKron_smul_left _ _ _, hsumQ]
    rw [show sm1GenFermiBlock
          (Complex.I • ∑ c : Fin 12, (sm1GenGaugeAlgebra.f a b c : ℂ) • sm1GenQuarkGen1P c) 0 =
        Complex.I • sm1GenFermiBlock
          (∑ c : Fin 12, (sm1GenGaugeAlgebra.f a b c : ℂ) • sm1GenQuarkGen1P c) 0 from by
      rw [sm1GenFermiBlock_smul, smul_zero]]
    congr 1
    conv_lhs => rw [hL]
    rw [← sm1GenFermiBlock_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    by_cases hc : c.val < 8
    · simp only [sm1GenQuarkGen1P, hc, dite_true]
    · have hf0 : sm1GenGaugeAlgebra.f a b c = 0 :=
        sm1GenStruct_zero_cross_su3 ha (fun h => hc h.2)
      simp [hf0]
  · simp only [sm1GenFermiGen1P, ha, hb, dite_true, dite_false, sm1GenFermiBlock_mul,
      zero_mul, mul_zero, sub_self, sm1GenQuarkGen1P, sm1GenQuarkKron_mul,
      one_mul, mul_one]
    have h0 : ∀ c : Fin 12, sm1GenGaugeAlgebra.f a b c = 0 := fun c =>
      sm1GenStruct_zero_cross_su3 ha (fun h => hb h.1)
    simp only [h0, Complex.ofReal_zero, zero_smul, Finset.sum_const_zero, smul_zero]
  · simp only [sm1GenFermiGen1P, ha, hb, dite_true, dite_false, sm1GenFermiBlock_mul,
      zero_mul, mul_zero, sub_self, sm1GenQuarkGen1P, sm1GenQuarkKron_mul,
      one_mul, mul_one]
    have h0 : ∀ c : Fin 12, sm1GenGaugeAlgebra.f a b c = 0 := fun c => by
      change sm1GenStruct a b c = 0
      rw [sm1GenStruct_antisymm, sm1GenStruct_zero_cross_su3 hb (fun h => ha h.1), neg_zero]
    simp only [h0, Complex.ofReal_zero, zero_smul, Finset.sum_const_zero, smul_zero]
  · simp only [sm1GenFermiGen1P, ha, hb, dite_false, sm1GenFermiBlock_mul, sm1GenFermiBlock_sub,
      sm1GenQuarkGen1P, sm1GenQuarkKron_mul, one_mul, hsubQ]
    have hq_closes : sm1GenQuarkEw1P ⟨a.val - 8, by omega⟩ * sm1GenQuarkEw1P ⟨b.val - 8, by omega⟩ -
        sm1GenQuarkEw1P ⟨b.val - 8, by omega⟩ * sm1GenQuarkEw1P ⟨a.val - 8, by omega⟩ =
        Complex.I • ∑ c : Fin 4,
          (ewGaugeAlgebra.f ⟨a.val - 8, by omega⟩ ⟨b.val - 8, by omega⟩ c : ℂ) •
            sm1GenQuarkEw1P c := by
      unfold sm1GenQuarkEw1P
      rw [ewLepKron_mul, ewLepKron_mul, one_mul, ← ewLepKron_sub_right,
        show sm1GenQuarkEwSpec ⟨a.val - 8, by omega⟩ * sm1GenQuarkEwSpec ⟨b.val - 8, by omega⟩ -
          sm1GenQuarkEwSpec ⟨b.val - 8, by omega⟩ * sm1GenQuarkEwSpec ⟨a.val - 8, by omega⟩ =
          Complex.I • ∑ c : Fin 4, (ewGaugeAlgebra.f ⟨a.val - 8, by omega⟩ ⟨b.val - 8, by omega⟩ c : ℂ) •
            sm1GenQuarkEwSpec c from ewDoubletSpecGen_closes (1 / 6) (2 / 3) (-1 / 3) _ _,
        ewLepKron_smul_right, ewLepKron_sum_right]
      congr 1; exact Finset.sum_congr rfl fun c _ => ewLepKron_smul_right _ _ _
    have hL_closes := ewLepGen1P_closes ⟨a.val - 8, by omega⟩ ⟨b.val - 8, by omega⟩
    rw [hq_closes, hL_closes, sm1GenQuarkKron_smul_right, sm1GenQuarkKron_sum_right,
      ← sm1GenFermiBlock_smul]
    congr 1
    rw [← sm1GenFermiBlock_sum]
    have hf_match : ∀ c : Fin 12,
        sm1GenGaugeAlgebra.f a b c =
          if hc : c.val < 8 then 0
          else ewGaugeAlgebra.f ⟨a.val - 8, by omega⟩ ⟨b.val - 8, by omega⟩ ⟨c.val - 8, by omega⟩ :=
      fun c => by
        change sm1GenStruct a b c = _
        by_cases hc : c.val < 8
        · simp only [hc, dite_true]
          rw [sm1GenStruct_cyclic, sm1GenStruct_cyclic,
            sm1GenStruct_zero_cross_su3 hc (fun h => ha h.1)]
        · simp only [hc, dite_false]; unfold sm1GenStruct ewGaugeAlgebra ewStruct
          by_cases ha' : a.val < 11 <;> by_cases hb' : b.val < 11 <;> by_cases hc' : c.val < 11 <;>
            simp [ha, ha', hb', hc',
              show 8 ≤ b.val by omega, show 8 ≤ c.val by omega,
              show a.val - 8 < 3 ↔ a.val < 11 by omega,
              show b.val - 8 < 3 ↔ b.val < 11 by omega,
              show c.val - 8 < 3 ↔ c.val < 11 by omega]
    have hsum_eq : ∀ (f : Fin 4 → Matrix (Fin 32) (Fin 32) ℂ),
        ∑ c : Fin 12, (sm1GenGaugeAlgebra.f a b c : ℂ) •
          (if hc : c.val < 8 then 0 else f ⟨c.val - 8, by omega⟩) =
        ∑ c : Fin 4, (ewGaugeAlgebra.f ⟨a.val - 8, by omega⟩ ⟨b.val - 8, by omega⟩ c : ℂ) • f c :=
      fun f => by
        refine (Finset.sum_subset
          (Finset.subset_univ (Finset.univ.filter fun c : Fin 12 => ¬c.val < 8))
          fun c _ hc => ?_).symm.trans ?_
        · have hc8 : c.val < 8 := by simpa using hc
          simp [hc8]
        · refine Finset.sum_bij (fun c hc => ⟨c.val - 8, by
            have := (Finset.mem_filter.mp hc).2; omega⟩)
            (fun _ _ => Finset.mem_univ _)
            (fun c₁ hc₁ c₂ hc₂ h => by
              have h1 := (Finset.mem_filter.mp hc₁).2
              have h2 := (Finset.mem_filter.mp hc₂).2
              have hv := congrArg Fin.val h; simp only [Fin.val_mk] at hv; exact Fin.ext (by omega))
            (fun c _ => ⟨⟨8 + c.val, by omega⟩, by simp, by apply Fin.ext; simp⟩)
            (fun c hc => by
              have hc8 : ¬c.val < 8 := (Finset.mem_filter.mp hc).2
              simp [hc8, hf_match c])
    have hR := hsum_eq (fun c => sm1GenFermiBlock (sm1GenQuarkKron 1 (sm1GenQuarkEw1P c)) (ewLepGen1P c))
    rw [show ∑ i : Fin 4, sm1GenFermiBlock
          (sm1GenQuarkKron 1 ((ewGaugeAlgebra.f ⟨a.val - 8, by omega⟩ ⟨b.val - 8, by omega⟩ i : ℂ) •
            sm1GenQuarkEw1P i))
          ((ewGaugeAlgebra.f ⟨a.val - 8, by omega⟩ ⟨b.val - 8, by omega⟩ i : ℂ) • ewLepGen1P i) =
        ∑ i : Fin 4, (ewGaugeAlgebra.f ⟨a.val - 8, by omega⟩ ⟨b.val - 8, by omega⟩ i : ℂ) •
          sm1GenFermiBlock (sm1GenQuarkKron 1 (sm1GenQuarkEw1P i)) (ewLepGen1P i) from
      Finset.sum_congr rfl fun i _ => by rw [sm1GenQuarkKron_smul_right, ← sm1GenFermiBlock_smul]]
    rw [← hR]
    refine Finset.sum_congr rfl fun c _ => ?_
    by_cases hc : c.val < 8
    · simp [hc, hf_match c]
    · simp [hc, sm1GenQuarkGen1P]

theorem sm1GenFermiGen1P_comm_dirac (a : Fin 12) (j : Fin 3) :
    sm1GenFermiGen1P a * sm1GenFermiDirac1P j = sm1GenFermiDirac1P j * sm1GenFermiGen1P a := by
  by_cases ha : a.val < 8
  · simp [sm1GenFermiGen1P, sm1GenFermiDirac1P, sm1GenQuarkGen1P, sm1GenQuarkDirac1P,
      ha, sm1GenFermiBlock_mul, sm1GenQuarkKron_mul]
  · simp only [sm1GenFermiGen1P, sm1GenFermiDirac1P, sm1GenQuarkGen1P, sm1GenQuarkDirac1P,
      sm1GenQuarkEw1P, ha, dite_false, sm1GenFermiBlock_mul, sm1GenQuarkKron_mul,
      one_mul, mul_one, ewLepKron_mul, ewLepGen1P_comm_dirac]
    congr 3
    by_cases h3 : a.val - 8 < 3 <;>
      simp [sm1GenQuarkEwSpec, ewDoubletSpecGen, ewLepChiralSpec, h3, blockDiag2_mul_blockDiag2]

theorem sm1GenFermiGen1P_comm_curr (a b : Fin 12) (j : Fin 3) :
    (-Complex.I) • (sm1GenFermiGen1P a * sm1GenFermiCurr1P j b -
        sm1GenFermiCurr1P j b * sm1GenFermiGen1P a) =
      ∑ c : Fin 12, (sm1GenGaugeAlgebra.f a b c : ℂ) • sm1GenFermiCurr1P j c := by
  by_cases ha : a.val < 8 <;> by_cases hb : b.val < 8
  · simp only [sm1GenFermiGen1P, sm1GenFermiCurr1P, ha, hb, dite_true, sm1GenFermiBlock_mul,
      sm1GenFermiBlock_sub, sm1GenFermiBlock_smul, mul_zero, sub_self, smul_zero,
      sm1GenQuarkGen1P, sm1GenQuarkCurr1P, sm1GenQuarkKron_mul, one_mul, mul_one,
      sm1GenQuarkKron_sub_left]
    rw [show su3gen ⟨a.val, ha⟩ * su3gen ⟨b.val, hb⟩ - su3gen ⟨b.val, hb⟩ * su3gen ⟨a.val, ha⟩ =
        Complex.I • ∑ c : Fin 8, (su3Fabc ⟨a.val, ha⟩ ⟨b.val, hb⟩ c : ℂ) • su3gen c from
        su3gen_closes ⟨a.val, ha⟩ ⟨b.val, hb⟩,
      sm1GenQuarkKron_smul_left, smul_smul,
      show (-Complex.I) * Complex.I = 1 by simp [Complex.I_mul_I], one_smul,
      sm1GenQuarkKron_sum_left]
    symm
    refine (Finset.sum_subset
      (Finset.subset_univ (Finset.univ.filter fun c : Fin 12 => c.val < 8))
      fun c _ hc => ?_).symm.trans ?_
    · have : ¬c.val < 8 := by simpa using hc
      have hf0 : sm1GenGaugeAlgebra.f a b c = 0 :=
        sm1GenStruct_zero_cross_su3 ha (fun h => this h.2)
      simp [hf0, sm1GenFermiBlock_zero]
    · rw [sm1GenFermiBlock_sum]
      congr 1
      · simp_rw [sm1GenQuarkKron_smul_left]
        refine Finset.sum_bij (fun c hc => ⟨c.val, (Finset.mem_filter.mp hc).2⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
          (fun c _ => ⟨⟨c.val, by omega⟩, by simp [c.isLt], rfl⟩)
          (fun c hc => by
            have hc8 : c.val < 8 := (Finset.mem_filter.mp hc).2
            simp only [hc8, dite_true]
            change (sm1GenStruct a b c : ℂ) • _ = _
            rw [sm1GenStruct_of_lt8 ha hb hc8]; rfl)
      · exact Finset.sum_eq_zero fun c hc => by simp [(Finset.mem_filter.mp hc).2]
  · simp only [sm1GenFermiGen1P, sm1GenFermiCurr1P, ha, hb, dite_true, dite_false,
      sm1GenFermiBlock_mul, sm1GenFermiBlock_sub, sm1GenFermiBlock_smul, zero_mul, mul_zero,
      sub_self, smul_zero, sm1GenQuarkGen1P, sm1GenQuarkCurr1P, sm1GenQuarkKron_mul, one_mul, mul_one]
    have h0 : ∀ c : Fin 12, sm1GenGaugeAlgebra.f a b c = 0 := fun c =>
      sm1GenStruct_zero_cross_su3 ha (fun h => hb h.1)
    simp only [h0, Complex.ofReal_zero, zero_smul, Finset.sum_const_zero]
    ext r c; by_cases hr : r.val < 24 <;> by_cases hc : c.val < 24 <;> simp [sm1GenFermiBlock, hr, hc]
  · simp only [sm1GenFermiGen1P, sm1GenFermiCurr1P, ha, hb, dite_true, dite_false,
      sm1GenFermiBlock_mul, sm1GenFermiBlock_sub, sm1GenFermiBlock_smul, zero_mul, mul_zero,
      sub_self, smul_zero, sm1GenQuarkGen1P, sm1GenQuarkCurr1P, sm1GenQuarkKron_mul, one_mul, mul_one]
    have h0 : ∀ c : Fin 12, sm1GenGaugeAlgebra.f a b c = 0 := fun c => by
      change sm1GenStruct a b c = 0
      rw [sm1GenStruct_antisymm, sm1GenStruct_zero_cross_su3 hb (fun h => ha h.1), neg_zero]
    simp only [h0, Complex.ofReal_zero, zero_smul, Finset.sum_const_zero]
    have hch : sm1GenQuarkEwSpec ⟨a.val - 8, by omega⟩ * ewLepChiralSpec =
        ewLepChiralSpec * sm1GenQuarkEwSpec ⟨a.val - 8, by omega⟩ := by
      by_cases hx : (⟨a.val - 8, by omega⟩ : Fin 4).val < 3 <;>
        simp [sm1GenQuarkEwSpec, ewDoubletSpecGen, ewLepChiralSpec, hx, blockDiag2_mul_blockDiag2]
    have hcomm : sm1GenQuarkEw1P ⟨a.val - 8, by omega⟩ * ewLepKron (pauli j) ewLepChiralSpec =
        ewLepKron (pauli j) ewLepChiralSpec * sm1GenQuarkEw1P ⟨a.val - 8, by omega⟩ := by
      simp [sm1GenQuarkEw1P, ewLepKron_mul, hch]
    ext r c; by_cases hr : r.val < 24 <;> by_cases hc : c.val < 24 <;>
      simp [sm1GenFermiBlock, hr, hc, hcomm]
  · simp only [sm1GenFermiGen1P, sm1GenFermiCurr1P, ha, hb, dite_false, sm1GenFermiBlock_mul,
      sm1GenFermiBlock_sub, sm1GenFermiBlock_smul, sm1GenQuarkGen1P, sm1GenQuarkCurr1P,
      sm1GenQuarkEw1P, sm1GenQuarkKron_mul, one_mul, mul_one, ewLepKron_mul,
      sm1GenQuarkKron_sub_right, ← ewLepKron_sub_right]
    have hq_spec : sm1GenQuarkEwSpec ⟨a.val - 8, by omega⟩ *
          (ewLepChiralSpec * sm1GenQuarkEwSpec ⟨b.val - 8, by omega⟩) -
        (ewLepChiralSpec * sm1GenQuarkEwSpec ⟨b.val - 8, by omega⟩) *
          sm1GenQuarkEwSpec ⟨a.val - 8, by omega⟩ =
        ewLepChiralSpec * (sm1GenQuarkEwSpec ⟨a.val - 8, by omega⟩ * sm1GenQuarkEwSpec ⟨b.val - 8, by omega⟩ -
          sm1GenQuarkEwSpec ⟨b.val - 8, by omega⟩ * sm1GenQuarkEwSpec ⟨a.val - 8, by omega⟩) := by
      have hch : ∀ x : Fin 4, sm1GenQuarkEwSpec x * ewLepChiralSpec = ewLepChiralSpec * sm1GenQuarkEwSpec x :=
        fun x => by by_cases hx : x.val < 3 <;> simp [sm1GenQuarkEwSpec, ewDoubletSpecGen, ewLepChiralSpec, hx, blockDiag2_mul_blockDiag2]
      rw [← Matrix.mul_assoc, hch, Matrix.mul_assoc, Matrix.mul_assoc, mul_sub]
    rw [hq_spec,
      show sm1GenQuarkEwSpec ⟨a.val - 8, by omega⟩ * sm1GenQuarkEwSpec ⟨b.val - 8, by omega⟩ -
          sm1GenQuarkEwSpec ⟨b.val - 8, by omega⟩ * sm1GenQuarkEwSpec ⟨a.val - 8, by omega⟩ =
          Complex.I • ∑ c : Fin 4, (ewGaugeAlgebra.f ⟨a.val - 8, by omega⟩ ⟨b.val - 8, by omega⟩ c : ℂ) •
            sm1GenQuarkEwSpec c from ewDoubletSpecGen_closes (1 / 6) (2 / 3) (-1 / 3) _ _,
      Matrix.mul_smul, Finset.mul_sum, ewLepKron_smul_right, sm1GenQuarkKron_smul_right,
      smul_smul, show (-Complex.I) * Complex.I = 1 by simp [Complex.I_mul_I], one_smul,
      ewLepGen1P_comm_curr]
    symm
    refine (Finset.sum_subset
      (Finset.subset_univ (Finset.univ.filter fun c : Fin 12 => ¬c.val < 8))
      fun c _ hc => ?_).symm.trans ?_
    · have hc8 : c.val < 8 := by simpa using hc
      have hf0 : sm1GenGaugeAlgebra.f a b c = 0 := by
        change sm1GenStruct a b c = 0
        rw [sm1GenStruct_cyclic, sm1GenStruct_cyclic, sm1GenStruct_zero_cross_su3 hc8 (fun h => ha h.1)]
      simp [hf0, sm1GenFermiBlock_zero]
    · rw [sm1GenFermiBlock_sum]
      have hf_match : ∀ c : Fin 12, ¬c.val < 8 →
          sm1GenGaugeAlgebra.f a b c =
            ewGaugeAlgebra.f ⟨a.val - 8, by omega⟩ ⟨b.val - 8, by omega⟩ ⟨c.val - 8, by omega⟩ :=
        fun c hc => by
          change sm1GenStruct a b c = _; unfold sm1GenStruct ewGaugeAlgebra ewStruct
          by_cases ha' : a.val < 11 <;> by_cases hb' : b.val < 11 <;> by_cases hc' : c.val < 11 <;>
            simp [ha, ha', hb', hc',
              show 8 ≤ b.val by omega, show 8 ≤ c.val by omega,
              show a.val - 8 < 3 ↔ a.val < 11 by omega,
              show b.val - 8 < 3 ↔ b.val < 11 by omega,
              show c.val - 8 < 3 ↔ c.val < 11 by omega]
      congr 1
      · rw [ewLepKron_sum_right, sm1GenQuarkKron_sum_right]
        refine Finset.sum_bij (fun c hc => ⟨c.val - 8, by have := (Finset.mem_filter.mp hc).2; omega⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun c₁ hc₁ c₂ hc₂ h => by
            have h1 := (Finset.mem_filter.mp hc₁).2
            have h2 := (Finset.mem_filter.mp hc₂).2
            have hv := congrArg Fin.val h; simp only [Fin.val_mk] at hv; exact Fin.ext (by omega))
          (fun c _ => ⟨⟨8 + c.val, by omega⟩, by simp, by apply Fin.ext; simp⟩)
          (fun c hc => by
            have hc8 : ¬c.val < 8 := (Finset.mem_filter.mp hc).2
            simp only [hc8, dite_false, hf_match c hc8, Matrix.mul_smul,
              ewLepKron_smul_right, sm1GenQuarkKron_smul_right])
      · refine Finset.sum_bij (fun c hc => ⟨c.val - 8, by have := (Finset.mem_filter.mp hc).2; omega⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun c₁ hc₁ c₂ hc₂ h => by
            have h1 := (Finset.mem_filter.mp hc₁).2
            have h2 := (Finset.mem_filter.mp hc₂).2
            have hv := congrArg Fin.val h; simp only [Fin.val_mk] at hv; exact Fin.ext (by omega))
          (fun c _ => ⟨⟨8 + c.val, by omega⟩, by simp, by apply Fin.ext; simp⟩)
          (fun c hc => by
            have hc8 : ¬c.val < 8 := (Finset.mem_filter.mp hc).2
            simp [hc8, hf_match c hc8])

/-- **Exact Hermitian `SU(3)_C × SU(2)_L × U(1)_Y` Yukawa covariance** for all 4 Yukawas
`(yu, yd, yν, ye)` on `Fin 32`. -/
theorem sm1GenFermiGen1P_comm_yukawa (yu yd yν ye : ℝ) (a : Fin 12) (s : Fin 4) :
    (-Complex.I) • (sm1GenFermiGen1P a * sm1GenFermiYukawa1P yu yd yν ye s -
        sm1GenFermiYukawa1P yu yd yν ye s * sm1GenFermiGen1P a) =
      ∑ r : Fin 4,
        (if ha : a.val < 8 then 0
         else if ha' : a.val < 11 then (smQuatTgen ⟨a.val - 8, by omega⟩ s r : ℂ)
         else (-smQuatYgen s r : ℂ)) • sm1GenFermiYukawa1P yu yd yν ye r := by
  by_cases ha : a.val < 8
  · simp [sm1GenFermiGen1P, sm1GenFermiYukawa1P, sm1GenQuarkGen1P, sm1GenQuarkYukawa1P,
      ha, sm1GenFermiBlock_mul, sm1GenFermiBlock_sub, sm1GenQuarkKron_mul]
  · simp only [sm1GenFermiGen1P, sm1GenFermiYukawa1P, sm1GenQuarkGen1P, sm1GenQuarkYukawa1P,
      sm1GenQuarkEw1P, ha, dite_false, sm1GenFermiBlock_mul, sm1GenFermiBlock_sub,
      sm1GenFermiBlock_smul, sm1GenQuarkKron_mul, one_mul, mul_one, ewLepKron_mul,
      sm1GenQuarkKron_sub_right, ← ewLepKron_sub_right, ← ewLepKron_smul_right,
      ← sm1GenQuarkKron_smul_right]
    have hq := ewDoubletSpecGen_comm_yukawa (1 / 6) (2 / 3) (-1 / 3) yu yd (by norm_num) (by norm_num)
      ⟨a.val - 8, by omega⟩ s
    have hl := ewLepGen1P_comm_yukawa yν ye ⟨a.val - 8, by omega⟩ s
    have hcond : ∀ r : Fin 4,
        (if h3 : (⟨a.val - 8, by omega⟩ : Fin 4).val < 3 then
          (smQuatTgen ⟨(⟨a.val - 8, by omega⟩ : Fin 4).val, h3⟩ s r : ℂ)
         else (-smQuatYgen s r : ℂ)) =
        (if ha' : a.val < 11 then (smQuatTgen ⟨a.val - 8, by omega⟩ s r : ℂ)
         else (-smQuatYgen s r : ℂ)) := fun r => by
      by_cases ha' : a.val < 11 <;> simp [ha', show a.val - 8 < 3 ↔ a.val < 11 by omega]
    rw [sm1GenFermiBlock_sum]
    congr 1
    · rw [show sm1GenQuarkEwSpec ⟨a.val - 8, by omega⟩ =
          ewDoubletSpecGen (1 / 6) (2 / 3) (-1 / 3) ⟨a.val - 8, by omega⟩ from rfl,
        hq, ewLepKron_sum_right, sm1GenQuarkKron_sum_right]
      exact Finset.sum_congr rfl fun r _ => by rw [hcond r]
    · rw [hl]
      exact Finset.sum_congr rfl fun r _ => by rw [hcond r]

/-! ## Part 4 — Opaque 2-stage coupled inner space, CAR-ghost BRST, longitudinal obstruction & master package -/

/-- Raw 1-gen SM inner state `Sm1GenPoly ⊗ F_CAR(32)`. -/
abbrev Sm1GenInnerRaw : Type := TensorProduct ℂ Sm1GenPoly (FermiFock 32)

/-- Opaque inner state wrapper preventing deep `TensorProduct` unification inside `Module.End`. -/
def Sm1GenInnerState : Type := Sm1GenInnerRaw

instance : AddCommGroup Sm1GenInnerState := inferInstanceAs (AddCommGroup Sm1GenInnerRaw)
instance : Module ℂ Sm1GenInnerState := inferInstanceAs (Module ℂ Sm1GenInnerRaw)

/-- Raw 1-gen SM BRST state `Sm1GenInnerState ⊗ F_CAR(12)`. -/
abbrev Sm1GenBrstRaw : Type := TensorProduct ℂ Sm1GenInnerState (FermiFock 12)

/-- Opaque BRST state wrapper preventing the Mathlib `TensorProduct.addCommMonoid` diamond
inside `Submodule.Quotient`. -/
def Sm1GenBrstState : Type := Sm1GenBrstRaw

instance : AddCommGroup Sm1GenBrstState := inferInstanceAs (AddCommGroup Sm1GenBrstRaw)
instance : Module ℂ Sm1GenBrstState := inferInstanceAs (Module ℂ Sm1GenBrstRaw)

/-- Second-quantized 1-gen SM fermion gauge generator `K_a^f = -i dΓ(sm1GenFermiGen1P a)`. -/
def sm1GenFermiGen (a : Fin 12) : Module.End ℂ (FermiFock 32) :=
  (-Complex.I) • fermiBilin (sm1GenFermiGen1P a)

theorem sm1GenFermiGen_lie (a b : Fin 12) :
    sm1GenFermiGen a * sm1GenFermiGen b - sm1GenFermiGen b * sm1GenFermiGen a =
      ∑ c : Fin 12, (sm1GenGaugeAlgebra.f a b c : ℂ) • sm1GenFermiGen c := by
  unfold sm1GenFermiGen
  rw [smul_mul_smul_comm, smul_mul_smul_comm, ← end_smul_sub, fermiBilin_lie,
    sm1GenFermiGen1P_closes, fermiBilin_smul, fermiBilin_sum, smul_smul,
    show (-Complex.I) * (-Complex.I) * Complex.I = -Complex.I by
      rw [neg_mul_neg, Complex.I_mul_I, neg_one_mul],
    Finset.smul_sum]
  exact Finset.sum_congr rfl fun c _ => by rw [fermiBilin_smul, smul_comm (-Complex.I)]

/-- Coupled 1-gen SM Gauss generator `K_a = G_a^bos ⊗ 1 + 1 ⊗ K_a^f` on `Sm1GenInnerRaw`. -/
def sm1GenCoupledGen (a : Fin 12) : Module.End ℂ Sm1GenInnerRaw :=
  tpLeft (sm1GenBosGaussPoly a) + tpRight (sm1GenFermiGen a)

private theorem sm1Gen_coupledGen_bracket {Nc : ℕ} (f : Fin Nc → Fin Nc → Fin Nc → ℝ)
    (KB : Fin Nc → Module.End ℂ Sm1GenPoly) (KF : Fin Nc → Module.End ℂ (FermiFock 32))
    (hB : ∀ a b, KB a * KB b - KB b * KB a = ∑ c : Fin Nc, (f a b c : ℂ) • KB c)
    (hF : ∀ a b, KF a * KF b - KF b * KF a = ∑ c : Fin Nc, (f a b c : ℂ) • KF c)
    (a b : Fin Nc) :
    (tpLeft (B := FermiFock 32) (KB a) + tpRight (A := Sm1GenPoly) (KF a)) *
        (tpLeft (B := FermiFock 32) (KB b) + tpRight (A := Sm1GenPoly) (KF b)) -
      (tpLeft (B := FermiFock 32) (KB b) + tpRight (A := Sm1GenPoly) (KF b)) *
        (tpLeft (B := FermiFock 32) (KB a) + tpRight (A := Sm1GenPoly) (KF a)) =
      ∑ c : Fin Nc, f a b c •
        (tpLeft (B := FermiFock 32) (KB c) + tpRight (A := Sm1GenPoly) (KF c)) :=
  coupledGen_bracket f KB KF hB hF a b

theorem sm1GenCoupledGen_lie (a b : Fin 12) :
    sm1GenCoupledGen a * sm1GenCoupledGen b - sm1GenCoupledGen b * sm1GenCoupledGen a =
      ∑ c : Fin 12, sm1GenGaugeAlgebra.f a b c • sm1GenCoupledGen c :=
  sm1Gen_coupledGen_bracket sm1GenGaugeAlgebra.f sm1GenBosGaussPoly sm1GenFermiGen
    sm1GenBosGaussPoly_bracket sm1GenFermiGen_lie a b

/-- Gauge field coordinate `G_j^a` (`a < 8`), `W_j^m` (`8 ≤ a < 11`), or `B_j` (`a = 11`). -/
def sm1GenGaugeCoord (j : Fin 3) (a : Fin 12) : Fin 43 :=
  if ha : a.val < 8 then sm1GenGCoord j ⟨a.val, ha⟩
  else if ha' : a.val < 11 then sm1GenWCoord j ⟨a.val - 8, by omega⟩
  else sm1GenBCoord j

/-- Gauge coupling `gs` (`G`), `gw` (`W`), or `gY` (`B`). -/
def sm1GenCoupling (gs gw gY : ℝ) (a : Fin 12) : ℝ :=
  if a.val < 8 then gs else if a.val < 11 then gw else gY

/-- **Complete single-mode direct-Fourier 1-generation Full Standard Model Weyl-gauge Hamiltonian**
(`SU(3)_C × SU(2)_L × U(1)_Y` gauge bosons + Higgs doublet + quartic potential + 32 chiral
fermions `u, d, e, ν_e` + all 4 Yukawas `yu, yd, yν, ye`). -/
def sm1GenInnerH (gs gw gY lam v yu yd yν ye : ℝ) : Module.End ℂ Sm1GenInnerRaw :=
  tpLeft (sm1GenBosHamPoly gs gw gY lam v) +
  (∑ j : Fin 3, tpLeft (mulOp (X (sm1GenKCoord j))) * tpRight (fermiBilin (sm1GenFermiDirac1P j))) +
  (∑ j : Fin 3, ∑ b : Fin 12, (sm1GenCoupling gs gw gY b : ℂ) •
    (tpLeft (mulOp (X (sm1GenGaugeCoord j b))) * tpRight (fermiBilin (sm1GenFermiCurr1P j b)))) +
  (∑ r : Fin 4, tpLeft (mulOp (X (sm1GenPhiCoord r))) * tpRight (fermiBilin (sm1GenFermiYukawa1P yu yd yν ye r)))

set_option maxHeartbeats 800000 in
/-- **Headline 1-Generation Full SM theorem:** every `SU(3)_C × SU(2)_L × U(1)_Y` Gauss generator
commutes identically with the complete Weyl-gauge 1-gen SM Hamiltonian. -/
theorem sm1GenCoupledGen_comm_H (a : Fin 12) (gs gw gY lam v yu yd yν ye : ℝ) :
    sm1GenCoupledGen a * sm1GenInnerH gs gw gY lam v yu yd yν ye =
      sm1GenInnerH gs gw gY lam v yu yd yν ye * sm1GenCoupledGen a := by
  apply sub_eq_zero.mp
  let Ga := sm1GenBosGaussPoly a
  let Ka := sm1GenFermiGen a
  have hBos : (tpLeft Ga + tpRight Ka) * tpLeft (sm1GenBosHamPoly gs gw gY lam v) -
      tpLeft (sm1GenBosHamPoly gs gw gY lam v) * (tpLeft Ga + tpRight Ka) = 0 := by
    rw [add_mul, mul_add, tpLeft_tpRight_comm, ← tpLeft_mul, ← tpLeft_mul,
      sm1GenBosGaussPoly_comm_ham a gs gw gY lam v]; abel
  have hDirac : ∀ j : Fin 3,
      (tpLeft Ga + tpRight Ka) *
        (tpLeft (mulOp (X (sm1GenKCoord j))) * tpRight (fermiBilin (sm1GenFermiDirac1P j))) -
      (tpLeft (mulOp (X (sm1GenKCoord j))) * tpRight (fermiBilin (sm1GenFermiDirac1P j))) *
        (tpLeft Ga + tpRight Ka) = 0 := fun j => by
    have hGk : Ga * mulOp (X (sm1GenKCoord j)) = mulOp (X (sm1GenKCoord j)) * Ga :=
      mvDer_comm_mulOp_eq_zero (sm1GenBosGaussDer a) _ (sm1GenBosGaussDer_k a j)
    have hKa : Ka * fermiBilin (sm1GenFermiDirac1P j) = fermiBilin (sm1GenFermiDirac1P j) * Ka :=
      sub_eq_zero.mp (by
        unfold Ka sm1GenFermiGen
        rw [smul_mul_assoc, mul_smul_comm, ← end_smul_sub, fermiBilin_lie,
          sm1GenFermiGen1P_comm_dirac, sub_self]
        ext w; simp [fermiBilin])
    have hL : tpLeft (B := FermiFock 32) Ga *
        (tpLeft (mulOp (X (sm1GenKCoord j))) * tpRight (fermiBilin (sm1GenFermiDirac1P j))) =
        (tpLeft (mulOp (X (sm1GenKCoord j))) * tpRight (fermiBilin (sm1GenFermiDirac1P j))) * tpLeft Ga := by
      rw [← mul_assoc, ← tpLeft_mul, hGk, tpLeft_mul, mul_assoc, tpLeft_tpRight_comm, ← mul_assoc]
    have hR : tpRight (A := Sm1GenPoly) Ka *
        (tpLeft (mulOp (X (sm1GenKCoord j))) * tpRight (fermiBilin (sm1GenFermiDirac1P j))) =
        (tpLeft (mulOp (X (sm1GenKCoord j))) * tpRight (fermiBilin (sm1GenFermiDirac1P j))) * tpRight Ka := by
      rw [← mul_assoc, ← tpLeft_tpRight_comm, mul_assoc, ← tpRight_mul, hKa, tpRight_mul, ← mul_assoc]
    rw [add_mul, mul_add, hL, hR]; abel
  have hGauge : ∀ j : Fin 3,
      (tpLeft Ga + tpRight Ka) *
        (∑ b : Fin 12, (sm1GenCoupling gs gw gY b : ℂ) •
          (tpLeft (mulOp (X (sm1GenGaugeCoord j b))) * tpRight (fermiBilin (sm1GenFermiCurr1P j b)))) -
      (∑ b : Fin 12, (sm1GenCoupling gs gw gY b : ℂ) •
          (tpLeft (mulOp (X (sm1GenGaugeCoord j b))) * tpRight (fermiBilin (sm1GenFermiCurr1P j b)))) *
        (tpLeft Ga + tpRight Ka) = 0 := fun j => by
    have hBder : ∀ b : Fin 12,
        sm1GenBosGaussDer a (X (sm1GenGaugeCoord j b)) =
          ∑ c : Fin 12, (sm1GenGaugeAlgebra.f b c a : ℂ) • X (sm1GenGaugeCoord j c) := fun b => by
      by_cases hb : b.val < 8
      · simp only [sm1GenGaugeCoord, hb, dite_true, sm1GenBosGaussDer_G]
        symm
        refine (Finset.sum_subset
          (Finset.subset_univ (Finset.univ.filter fun c : Fin 12 => c.val < 8))
          fun c _ hc => ?_).symm.trans ?_
        · have hnc : ¬c.val < 8 := by simpa using hc
          have hf0 : sm1GenGaugeAlgebra.f b c a = 0 := sm1GenStruct_zero_cross_su3 hb (fun h => hnc h.1)
          simp [hf0, sm1GenFermiBlock_zero]
        · refine Finset.sum_bij (fun c hc => ⟨c.val, (Finset.mem_filter.mp hc).2⟩)
            (fun _ _ => Finset.mem_univ _)
            (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
            (fun c _ => ⟨⟨c.val, by omega⟩, by simp [c.isLt], rfl⟩)
            (fun c hc => by simp [(Finset.mem_filter.mp hc).2, sm1GenGaugeAlgebra])
      · by_cases hb' : b.val < 11
        · simp only [sm1GenGaugeCoord, hb, hb', dite_false, dite_true, sm1GenBosGaussDer_W]
          symm
          refine (Finset.sum_subset
            (Finset.subset_univ (Finset.univ.filter fun c : Fin 12 => 8 ≤ c.val ∧ c.val < 11))
            fun c _ hc => ?_).symm.trans ?_
          · have hnc : ¬(8 ≤ c.val ∧ c.val < 11) := by simpa using hc
            have hf0 : sm1GenGaugeAlgebra.f b c a = 0 :=
              sm1GenStruct_zero_cross_su2 ⟨by omega, hb'⟩ (fun h => hnc h.1)
            simp [hf0]
          · refine Finset.sum_bij (fun c hc => ⟨c.val - 8, by have := (Finset.mem_filter.mp hc).2; omega⟩)
              (fun _ _ => Finset.mem_univ _)
              (fun c₁ hc₁ c₂ hc₂ h => by
                have h1 := (Finset.mem_filter.mp hc₁).2
                have h2 := (Finset.mem_filter.mp hc₂).2
                have hv : c₁.val - 8 = c₂.val - 8 := congrArg (Fin.val (n := 3)) h
                apply Fin.ext; omega)
              (fun c _ => ⟨⟨8 + c.val, by omega⟩, by simp; omega, by apply Fin.ext; simp⟩)
              (fun c hc => by
                have hc2 := (Finset.mem_filter.mp hc).2
                simp only [sm1GenGaugeCoord, show ¬c.val < 8 by omega, hc2.2, dite_false, dite_true]
                change (sm1GenStruct b c a : ℂ) • _ = _
                congr 1; congr 1
                congr 1 <;> exact Fin.ext (by simp only [Fin.val_mk]; omega))
        · have hb11 : b = 11 := Fin.ext (by omega)
          subst hb11
          simp only [sm1GenGaugeCoord, show ¬(11 : Fin 12).val < 8 by decide,
            show ¬(11 : Fin 12).val < 11 by decide, dite_false, sm1GenBosGaussDer_B]
          exact (Finset.sum_eq_zero fun c _ => by
            have : sm1GenGaugeAlgebra.f 11 c a = 0 := sm1GenStruct_zero_u1 (b := c) (c := a) rfl
            rw [this, Complex.ofReal_zero, zero_smul]).symm
    have hfcoup : ∀ b c : Fin 12, sm1GenGaugeAlgebra.f b c a ≠ 0 →
        sm1GenCoupling gs gw gY b = sm1GenCoupling gs gw gY c := fun b c hne => by
      by_contra hc; apply hne
      unfold sm1GenCoupling at hc
      by_cases hb : b.val < 8
      · exact sm1GenStruct_zero_cross_su3 hb (fun h => by simp [hb, h.1] at hc)
      · by_cases hb' : b.val < 11
        · exact sm1GenStruct_zero_cross_su2 ⟨by omega, hb'⟩ (fun h => by
            simp [hb, hb', show ¬c.val < 8 by omega, h.1.2] at hc)
        · exact sm1GenStruct_zero_u1 (Fin.ext (by omega))
    have hBpart : ∑ b : Fin 12, (sm1GenCoupling gs gw gY b : ℂ) •
        (tpLeft Ga * (tpLeft (mulOp (X (sm1GenGaugeCoord j b))) * tpRight (fermiBilin (sm1GenFermiCurr1P j b))) -
         (tpLeft (mulOp (X (sm1GenGaugeCoord j b))) * tpRight (fermiBilin (sm1GenFermiCurr1P j b))) * tpLeft Ga) =
        ∑ b : Fin 12, ∑ c : Fin 12, ((sm1GenCoupling gs gw gY c : ℂ) * (sm1GenGaugeAlgebra.f b c a : ℂ)) •
          (tpLeft (mulOp (X (sm1GenGaugeCoord j c))) * tpRight (fermiBilin (sm1GenFermiCurr1P j b))) := by
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [← mul_assoc, ← tpLeft_mul, mul_assoc (tpLeft (mulOp (X (sm1GenGaugeCoord j b)))),
        ← tpLeft_tpRight_comm, ← mul_assoc, ← tpLeft_mul, ← end_sub_mul, ← tpLeft_sub,
        show Ga * mulOp (X (sm1GenGaugeCoord j b)) - mulOp (X (sm1GenGaugeCoord j b)) * Ga =
          mulOp (sm1GenBosGaussDer a (X (sm1GenGaugeCoord j b))) from mvDer_comm_mulOp _ _, hBder b]
      have hms : mulOp (∑ c : Fin 12, (sm1GenGaugeAlgebra.f b c a : ℂ) • X (sm1GenGaugeCoord j c)) =
          ∑ c : Fin 12, (sm1GenGaugeAlgebra.f b c a : ℂ) • mulOp (X (sm1GenGaugeCoord j c)) :=
        LinearMap.ext fun p => by
          simp only [mulOp_apply, Finset.sum_mul, LinearMap.sum_apply, LinearMap.smul_apply]
          exact Finset.sum_congr rfl fun c _ => by
            rw [MvPolynomial.smul_eq_C_mul, mul_assoc, ← MvPolynomial.smul_eq_C_mul]
      rw [hms, tpLeft_sum, Finset.sum_mul, Finset.smul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [tpLeft_smul, smul_mul_assoc, smul_smul]
      by_cases hf : sm1GenGaugeAlgebra.f b c a = 0
      · simp [hf]
      · rw [hfcoup b c hf]
    have hFpart : ∑ c : Fin 12, (sm1GenCoupling gs gw gY c : ℂ) •
        (tpRight Ka * (tpLeft (mulOp (X (sm1GenGaugeCoord j c))) * tpRight (fermiBilin (sm1GenFermiCurr1P j c))) -
         (tpLeft (mulOp (X (sm1GenGaugeCoord j c))) * tpRight (fermiBilin (sm1GenFermiCurr1P j c))) * tpRight Ka) =
        ∑ c : Fin 12, ∑ b : Fin 12, ((sm1GenCoupling gs gw gY c : ℂ) * (sm1GenGaugeAlgebra.f a c b : ℂ)) •
          (tpLeft (mulOp (X (sm1GenGaugeCoord j c))) * tpRight (fermiBilin (sm1GenFermiCurr1P j b))) := by
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [← mul_assoc, ← tpLeft_tpRight_comm, mul_assoc, ← tpRight_mul, mul_assoc,
        ← tpRight_mul, ← end_mul_sub, ← tpRight_sub]
      rw [show Ka * fermiBilin (sm1GenFermiCurr1P j c) - fermiBilin (sm1GenFermiCurr1P j c) * Ka =
          ∑ b : Fin 12, (sm1GenGaugeAlgebra.f a c b : ℂ) • fermiBilin (sm1GenFermiCurr1P j b) from by
        unfold Ka sm1GenFermiGen
        rw [smul_mul_assoc, mul_smul_comm, ← end_smul_sub, fermiBilin_lie, ← fermiBilin_smul,
          sm1GenFermiGen1P_comm_curr, fermiBilin_sum]
        exact Finset.sum_congr rfl fun b _ => fermiBilin_smul _ _]
      rw [tpRight_sum, Finset.mul_sum, Finset.smul_sum]
      exact Finset.sum_congr rfl fun b _ => by rw [tpRight_smul, mul_smul_comm, smul_smul]
    rw [Finset.mul_sum, Finset.sum_mul, end_sum_sub]
    have hsplit : ∑ b : Fin 12,
        ((tpLeft Ga + tpRight Ka) *
            ((sm1GenCoupling gs gw gY b : ℂ) •
              (tpLeft (mulOp (X (sm1GenGaugeCoord j b))) * tpRight (fermiBilin (sm1GenFermiCurr1P j b)))) -
         ((sm1GenCoupling gs gw gY b : ℂ) •
              (tpLeft (mulOp (X (sm1GenGaugeCoord j b))) * tpRight (fermiBilin (sm1GenFermiCurr1P j b)))) *
            (tpLeft Ga + tpRight Ka)) =
        (∑ b : Fin 12, (sm1GenCoupling gs gw gY b : ℂ) •
          (tpLeft Ga * (tpLeft (mulOp (X (sm1GenGaugeCoord j b))) * tpRight (fermiBilin (sm1GenFermiCurr1P j b))) -
           (tpLeft (mulOp (X (sm1GenGaugeCoord j b))) * tpRight (fermiBilin (sm1GenFermiCurr1P j b))) * tpLeft Ga)) +
        (∑ b : Fin 12, (sm1GenCoupling gs gw gY b : ℂ) •
          (tpRight Ka * (tpLeft (mulOp (X (sm1GenGaugeCoord j b))) * tpRight (fermiBilin (sm1GenFermiCurr1P j b))) -
           (tpLeft (mulOp (X (sm1GenGaugeCoord j b))) * tpRight (fermiBilin (sm1GenFermiCurr1P j b))) * tpRight Ka)) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun b _ => by
        rw [mul_smul_comm, smul_mul_assoc]
        ext v; simp [mul_add, add_mul, smul_add, smul_sub]; abel
    rw [hsplit, hBpart, hFpart, Finset.sum_comm, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun c _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [← add_smul]
    have hanti : sm1GenGaugeAlgebra.f b c a + sm1GenGaugeAlgebra.f a c b = 0 := by
      rw [sm1GenGaugeAlgebra.cyclic b c a, sm1GenGaugeAlgebra.antisymm c a b]; ring
    have hc0 : (sm1GenCoupling gs gw gY c : ℂ) * (sm1GenGaugeAlgebra.f b c a : ℂ) +
        (sm1GenCoupling gs gw gY c : ℂ) * (sm1GenGaugeAlgebra.f a c b : ℂ) = 0 := by
      rw [← mul_add]; exact_mod_cast (by rw [hanti, mul_zero] : _)
    rw [hc0, zero_smul]
  have hYuk : (tpLeft Ga + tpRight Ka) *
      (∑ r : Fin 4, tpLeft (mulOp (X (sm1GenPhiCoord r))) *
        tpRight (fermiBilin (sm1GenFermiYukawa1P yu yd yν ye r))) -
      (∑ r : Fin 4, tpLeft (mulOp (X (sm1GenPhiCoord r))) *
        tpRight (fermiBilin (sm1GenFermiYukawa1P yu yd yν ye r))) *
        (tpLeft Ga + tpRight Ka) = 0 := by
    let M (r s : Fin 4) : ℂ :=
      if ha : a.val < 8 then 0
      else if ha' : a.val < 11 then (smQuatTgen ⟨a.val - 8, by omega⟩ r s : ℂ)
      else (-smQuatYgen r s : ℂ)
    have hMskew : ∀ r s : Fin 4, M s r = -M r s := fun r s => by
      dsimp only [M]; split_ifs
      · ring
      · rw [smQuatTgen_antisymm, Complex.ofReal_neg]
      · rw [smQuatYgen_antisymm]; push_cast; ring
    have hBder : ∀ r : Fin 4,
        sm1GenBosGaussDer a (X (sm1GenPhiCoord r)) = ∑ s : Fin 4, M r s • X (sm1GenPhiCoord s) :=
      fun r => by
        dsimp only [M]
        by_cases ha : a.val < 8
        · simp [ha, sm1GenBosGaussDer_phi_su3 a ha r]
        · by_cases ha' : a.val < 11
          · simp [ha, ha', sm1GenBosGaussDer_phi_su2 a ⟨by omega, ha'⟩ r]
          · have ha11 : a = 11 := Fin.ext (by omega)
            subst ha11; simp [sm1GenBosGaussDer_phi_u1 r]
    have hBpart : ∑ r : Fin 4,
        (tpLeft Ga * (tpLeft (mulOp (X (sm1GenPhiCoord r))) * tpRight (fermiBilin (sm1GenFermiYukawa1P yu yd yν ye r))) -
         (tpLeft (mulOp (X (sm1GenPhiCoord r))) * tpRight (fermiBilin (sm1GenFermiYukawa1P yu yd yν ye r))) * tpLeft Ga) =
        ∑ r : Fin 4, ∑ s : Fin 4, M r s •
          (tpLeft (mulOp (X (sm1GenPhiCoord s))) * tpRight (fermiBilin (sm1GenFermiYukawa1P yu yd yν ye r))) := by
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [← mul_assoc, ← tpLeft_mul, mul_assoc (tpLeft (mulOp (X (sm1GenPhiCoord r)))),
        ← tpLeft_tpRight_comm, ← mul_assoc, ← tpLeft_mul, ← end_sub_mul, ← tpLeft_sub,
        show Ga * mulOp (X (sm1GenPhiCoord r)) - mulOp (X (sm1GenPhiCoord r)) * Ga =
          mulOp (sm1GenBosGaussDer a (X (sm1GenPhiCoord r))) from mvDer_comm_mulOp _ _, hBder r]
      have hms : mulOp (∑ s : Fin 4, M r s • X (sm1GenPhiCoord s)) =
          ∑ s : Fin 4, M r s • mulOp (X (sm1GenPhiCoord s)) :=
        LinearMap.ext fun p => by
          simp only [mulOp_apply, Finset.sum_mul, LinearMap.sum_apply, LinearMap.smul_apply]
          exact Finset.sum_congr rfl fun s _ => by
            rw [MvPolynomial.smul_eq_C_mul, mul_assoc, ← MvPolynomial.smul_eq_C_mul]
      rw [hms, tpLeft_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun s _ => by rw [tpLeft_smul, smul_mul_assoc]
    have hFpart : ∑ s : Fin 4,
        (tpRight Ka * (tpLeft (mulOp (X (sm1GenPhiCoord s))) * tpRight (fermiBilin (sm1GenFermiYukawa1P yu yd yν ye s))) -
         (tpLeft (mulOp (X (sm1GenPhiCoord s))) * tpRight (fermiBilin (sm1GenFermiYukawa1P yu yd yν ye s))) * tpRight Ka) =
        ∑ s : Fin 4, ∑ r : Fin 4, M s r •
          (tpLeft (mulOp (X (sm1GenPhiCoord s))) * tpRight (fermiBilin (sm1GenFermiYukawa1P yu yd yν ye r))) := by
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [← mul_assoc, ← tpLeft_tpRight_comm, mul_assoc, ← tpRight_mul, mul_assoc,
        ← tpRight_mul, ← end_mul_sub, ← tpRight_sub]
      rw [show Ka * fermiBilin (sm1GenFermiYukawa1P yu yd yν ye s) -
            fermiBilin (sm1GenFermiYukawa1P yu yd yν ye s) * Ka =
          ∑ r : Fin 4, M s r • fermiBilin (sm1GenFermiYukawa1P yu yd yν ye r) from by
        unfold Ka sm1GenFermiGen
        rw [smul_mul_assoc, mul_smul_comm, ← end_smul_sub, fermiBilin_lie, ← fermiBilin_smul,
          sm1GenFermiGen1P_comm_yukawa, fermiBilin_sum]
        exact Finset.sum_congr rfl fun r _ => fermiBilin_smul _ _]
      rw [tpRight_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun r _ => by rw [tpRight_smul, mul_smul_comm]
    rw [Finset.mul_sum, Finset.sum_mul, end_sum_sub]
    have hsplit : ∑ r : Fin 4,
        ((tpLeft Ga + tpRight Ka) * (tpLeft (mulOp (X (sm1GenPhiCoord r))) * tpRight (fermiBilin (sm1GenFermiYukawa1P yu yd yν ye r))) -
         (tpLeft (mulOp (X (sm1GenPhiCoord r))) * tpRight (fermiBilin (sm1GenFermiYukawa1P yu yd yν ye r))) * (tpLeft Ga + tpRight Ka)) =
        (∑ r : Fin 4, (tpLeft Ga * (tpLeft (mulOp (X (sm1GenPhiCoord r))) * tpRight (fermiBilin (sm1GenFermiYukawa1P yu yd yν ye r))) -
          (tpLeft (mulOp (X (sm1GenPhiCoord r))) * tpRight (fermiBilin (sm1GenFermiYukawa1P yu yd yν ye r))) * tpLeft Ga)) +
        (∑ r : Fin 4, (tpRight Ka * (tpLeft (mulOp (X (sm1GenPhiCoord r))) * tpRight (fermiBilin (sm1GenFermiYukawa1P yu yd yν ye r))) -
          (tpLeft (mulOp (X (sm1GenPhiCoord r))) * tpRight (fermiBilin (sm1GenFermiYukawa1P yu yd yν ye r))) * tpRight Ka)) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun r _ => by simp only [add_mul, mul_add]; abel
    rw [hsplit, hBpart, hFpart, Finset.sum_comm, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun s _ => ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun r _ => by rw [← add_smul, hMskew r s, add_neg_cancel, zero_smul]
  have hDsum : (tpLeft Ga + tpRight Ka) *
      (∑ j : Fin 3, tpLeft (mulOp (X (sm1GenKCoord j))) * tpRight (fermiBilin (sm1GenFermiDirac1P j))) -
      (∑ j : Fin 3, tpLeft (mulOp (X (sm1GenKCoord j))) * tpRight (fermiBilin (sm1GenFermiDirac1P j))) *
        (tpLeft Ga + tpRight Ka) = 0 := by
    rw [Finset.mul_sum, Finset.sum_mul, end_sum_sub]; exact Finset.sum_eq_zero fun j _ => hDirac j
  have hGsum : (tpLeft Ga + tpRight Ka) *
      (∑ j : Fin 3, ∑ b : Fin 12, (sm1GenCoupling gs gw gY b : ℂ) •
        (tpLeft (mulOp (X (sm1GenGaugeCoord j b))) * tpRight (fermiBilin (sm1GenFermiCurr1P j b)))) -
      (∑ j : Fin 3, ∑ b : Fin 12, (sm1GenCoupling gs gw gY b : ℂ) •
        (tpLeft (mulOp (X (sm1GenGaugeCoord j b))) * tpRight (fermiBilin (sm1GenFermiCurr1P j b)))) *
        (tpLeft Ga + tpRight Ka) = 0 := by
    rw [Finset.mul_sum, Finset.sum_mul, end_sum_sub]; exact Finset.sum_eq_zero fun j _ => hGauge j
  have hcombine : ∀ (X₁ X₂ X₃ X₄ : Module.End ℂ Sm1GenInnerRaw),
      (tpLeft Ga + tpRight Ka) * (X₁ + X₂ + X₃ + X₄) -
        (X₁ + X₂ + X₃ + X₄) * (tpLeft Ga + tpRight Ka) =
      ((tpLeft Ga + tpRight Ka) * X₁ - X₁ * (tpLeft Ga + tpRight Ka)) +
      ((tpLeft Ga + tpRight Ka) * X₂ - X₂ * (tpLeft Ga + tpRight Ka)) +
      ((tpLeft Ga + tpRight Ka) * X₃ - X₃ * (tpLeft Ga + tpRight Ka)) +
      ((tpLeft Ga + tpRight Ka) * X₄ - X₄ * (tpLeft Ga + tpRight Ka)) := fun _ _ _ _ => by
    simp only [mul_add, add_mul]; abel
  unfold sm1GenCoupledGen sm1GenInnerH
  change (tpLeft Ga + tpRight Ka) * _ - _ * (tpLeft Ga + tpRight Ka) = 0
  rw [hcombine, hBos, hDsum, hGsum, hYuk]; abel

/-- Coupled 1-gen SM Gauss generator lifted to opaque `Sm1GenInnerState`. -/
def sm1GenCoupledGenOp (a : Fin 12) : Module.End ℂ Sm1GenInnerState := sm1GenCoupledGen a

/-- Complete 1-gen SM Weyl-gauge Hamiltonian lifted to opaque `Sm1GenInnerState`. -/
def sm1GenInnerHOp (gs gw gY lam v yu yd yν ye : ℝ) : Module.End ℂ Sm1GenInnerState :=
  sm1GenInnerH gs gw gY lam v yu yd yν ye

/-- Longitudinal gauge-fixing operator `k·A^a` (`G`, `W`, or `B`). -/
def sm1GenLongGaugePoly (a : Fin 12) : Sm1GenPoly :=
  ∑ j : Fin 3, X (sm1GenKCoord j) * X (sm1GenGaugeCoord j a)

def sm1GenLongGaugeOp (a : Fin 12) : Module.End ℂ Sm1GenInnerState :=
  (tpLeft (B := FermiFock 32) (mulOp (sm1GenLongGaugePoly a)) : Module.End ℂ Sm1GenInnerRaw)

/-- Positive-definite CAR-ghost BRST charge `Ω_SM` on `Sm1GenBrstRaw`. -/
def sm1GenBrstOmega : Module.End ℂ Sm1GenBrstRaw :=
  genBrstOmega sm1GenGaugeAlgebra sm1GenCoupledGenOp

/-- Longitudinal gauge-fixing fermion `Ψ_∥ = ∑_a β_a (k·A^a)`. -/
def sm1GenLongGaugeFixFermion : Module.End ℂ Sm1GenBrstRaw :=
  genLongGaugeFixFermion sm1GenLongGaugeOp

/-- BRST-exact longitudinal gauge-fixing term `{Ω_SM, Ψ_∥}`. -/
def sm1GenLongBrstGaugeFix : Module.End ℂ Sm1GenBrstRaw :=
  genLongBrstGaugeFix sm1GenGaugeAlgebra sm1GenCoupledGenOp sm1GenLongGaugeOp

theorem sm1GenBrstOmega_nilpotent : sm1GenBrstOmega * sm1GenBrstOmega = 0 :=
  genBrstOmega_nilpotent sm1GenGaugeAlgebra sm1GenCoupledGenOp sm1GenCoupledGen_lie

theorem sm1GenBrstOmega_comm_H (gs gw gY lam v yu yd yν ye : ℝ) :
    sm1GenBrstOmega * tpLeft (B := FermiFock 12) (sm1GenInnerHOp gs gw gY lam v yu yd yν ye) =
      tpLeft (B := FermiFock 12) (sm1GenInnerHOp gs gw gY lam v yu yd yν ye) * sm1GenBrstOmega :=
  genBrstOmega_comm_H sm1GenGaugeAlgebra sm1GenCoupledGenOp
    (sm1GenInnerHOp gs gw gY lam v yu yd yν ye)
    fun a => sm1GenCoupledGen_comm_H a gs gw gY lam v yu yd yν ye

theorem sm1GenBrst_ghostVac_iff_gauss_zero (u : Sm1GenInnerState) :
    sm1GenBrstOmega (u ⊗ₜ[ℂ] genGhostVac 12) = 0 ↔ ∀ a : Fin 12, sm1GenCoupledGenOp a u = 0 :=
  genBrst_ghostVac_iff_gauss_zero sm1GenGaugeAlgebra sm1GenCoupledGenOp u

theorem sm1GenLongBrstGaugeFix_brst_closed :
    sm1GenBrstOmega * sm1GenLongBrstGaugeFix = sm1GenLongBrstGaugeFix * sm1GenBrstOmega :=
  genLongBrstGaugeFix_brst_closed sm1GenGaugeAlgebra sm1GenCoupledGenOp sm1GenLongGaugeOp
    sm1GenCoupledGen_lie

theorem sm1GenLongBrstGaugeFix_on_ghostVac (u : Sm1GenInnerState) :
    sm1GenLongBrstGaugeFix (u ⊗ₜ[ℂ] genGhostVac 12) =
      Complex.I • (∑ a : Fin 12, sm1GenLongGaugeOp a (sm1GenCoupledGenOp a u)) ⊗ₜ[ℂ]
        genGhostVac 12 :=
  genLongBrstGaugeFix_on_ghostVac sm1GenGaugeAlgebra sm1GenCoupledGenOp sm1GenLongGaugeOp u

theorem sm1GenLongBrstGaugeFix_kills_singlet_ghostVac (u : Sm1GenInnerState)
    (hu : sm1GenBrstOmega (u ⊗ₜ[ℂ] genGhostVac 12) = 0) :
    sm1GenLongBrstGaugeFix (u ⊗ₜ[ℂ] genGhostVac 12) = 0 := by
  have hall := (sm1GenBrst_ghostVac_iff_gauss_zero u).mp hu
  rw [sm1GenLongBrstGaugeFix_on_ghostVac]; simp [hall]

/-- `Ω_SM` lifted to opaque `Sm1GenBrstState` for diamond-free cohomology quotients. -/
def sm1GenBrstOmegaOp : Module.End ℂ Sm1GenBrstState := sm1GenBrstOmega

/-- `H_SM ⊗ 1` lifted to opaque `Sm1GenBrstState`. -/
def sm1GenBrstHamOp (gs gw gY lam v yu yd yν ye : ℝ) : Module.End ℂ Sm1GenBrstState :=
  (tpLeft (B := FermiFock 12) (sm1GenInnerHOp gs gw gY lam v yu yd yν ye) :
    Module.End ℂ Sm1GenBrstRaw)

theorem sm1GenBrstOmegaOp_comm_H (gs gw gY lam v yu yd yν ye : ℝ) :
    sm1GenBrstOmegaOp * sm1GenBrstHamOp gs gw gY lam v yu yd yν ye =
      sm1GenBrstHamOp gs gw gY lam v yu yd yν ye * sm1GenBrstOmegaOp :=
  sm1GenBrstOmega_comm_H gs gw gY lam v yu yd yν ye

private theorem sm1Gen_ker_mem_of_comm {E : Type*} [AddCommGroup E] [Module ℂ E]
    {Ω H : Module.End ℂ E} (hc : Ω * H = H * Ω) (x : LinearMap.ker Ω) :
    H x.1 ∈ LinearMap.ker Ω := by
  change Ω (H x.1) = 0
  have h := LinearMap.congr_fun hc x.1
  simp only [Module.End.mul_apply] at h
  rw [h, show Ω x.1 = 0 from x.2, map_zero]

theorem sm1GenBrstHam_descends_unique (gs gw gY lam v yu yd yν ye : ℝ) :
    let Ω := sm1GenBrstOmegaOp
    let Htot := sm1GenBrstHamOp gs gw gY lam v yu yd yν ye
    let kerΩ := LinearMap.ker Ω
    let imΩ : Submodule ℂ kerΩ := (LinearMap.range Ω).comap kerΩ.subtype
    let Hcoh := kerΩ ⧸ imΩ
    ∃! Hbar : Module.End ℂ Hcoh,
      ∀ x : kerΩ, Hbar (imΩ.mkQ x) =
        imΩ.mkQ ⟨Htot x.1, sm1Gen_ker_mem_of_comm (sm1GenBrstOmegaOp_comm_H gs gw gY lam v yu yd yν ye) x⟩ :=
  end_descends_unique sm1GenBrstOmegaOp (sm1GenBrstHamOp gs gw gY lam v yu yd yν ye)
    (sm1GenBrstOmegaOp_comm_H gs gw gY lam v yu yd yν ye)

/-- **12-boson longitudinal coherent-state momentum floor:**
any product of longitudinal coherent states across `G¹..G⁸, W¹..W³, B` has
`∑_{a : Fin 12} ⟨(π_∥^a)²⟩ ≥ 6 > 0`. -/
theorem sm1GenLongCoh_12mode_longMomSq_ge_six (α : Fin 12 → ℂ) :
    (6 : ℝ) ≤ ∑ a : Fin 12, ∫ x : ℝ, ‖cohWavefn1D_momAction (α a) x‖ ^ 2 := by
  have h := cohMultiMode_longMomSq_ge 12 α
  norm_num at h
  exact h

/-- **Transverse `G_⊥, W_⊥, B_⊥`, Higgs `φ`, and all 32 chiral fermions stay arbitrary**
under the mandatory `A_∥`-diagonal mixed density matrix. -/
theorem sm1GenLongDiagMixedDensity_allows_transverse_higgs_fermions {m : ℕ} {H_perp : Type*}
    [NormedAddCommGroup H_perp] [InnerProductSpace ℂ H_perp]
    (p : (Fin 3 → ℝ) × (Fin 12 → ℝ) → ℝ)
    (hp_nn : ∀ z, 0 ≤ p z) (hp_int : Integrable p volume) (hp_one : ∫ z, p z = 1)
    (w : Fin m → ℝ) (hw_nn : ∀ j, 0 ≤ w j) (hw_one : ∑ j : Fin m, w j = 1)
    (ψ_perp : Fin m → H_perp) (hψ_norm : ∀ j, ‖ψ_perp j‖ = 1)
    (O_perp : H_perp →L[ℂ] H_perp) :
    ∃ ρ : YmLongDiagMixedDensity 12 m H_perp,
      (∀ z, ρ.prob z = p z) ∧
      ρ.exp (fun _ => O_perp) =
        ∑ j : Fin m, (w j : ℂ) * ⟪ψ_perp j, O_perp (ψ_perp j)⟫_ℂ := by
  obtain ⟨ρ, hp, _, _, hexp⟩ :=
    ymLongDiagMixedDensity_allows_transverse_cohState p hp_nn hp_int hp_one w hw_nn hw_one
      ψ_perp hψ_norm O_perp
  exact ⟨ρ, hp, hexp⟩

/-- **Master 1-Generation Full Standard Model Weyl-gauge BRST & longitudinal gauge-fixing package**
(`SU(3)_C × SU(2)_L × U(1)_Y` + Higgs + 32 chiral fermions + all 4 Yukawas + exact 4-way
anomaly cancellation). -/
theorem sm1Gen_weyl_brst_longitudinal_package (gs gw gY lam v yu yd yν ye : ℝ)
    {k : Fin 3 → ℝ} (hk : k ≠ 0) :
    (∀ A_par : Fin 12 → ℝ,
      (ymFpMat (sm1GenScaledAlgebra gs gw) 1 k A_par).det ≠ 0 ∧
        IsUnit (ymFpMat (sm1GenScaledAlgebra gs gw) 1 k A_par)) ∧
    sm1GenBrstOmega * sm1GenBrstOmega = 0 ∧
    sm1GenBrstOmega * tpLeft (B := FermiFock 12) (sm1GenInnerHOp gs gw gY lam v yu yd yν ye) =
      tpLeft (B := FermiFock 12) (sm1GenInnerHOp gs gw gY lam v yu yd yν ye) * sm1GenBrstOmega ∧
    sm1GenBrstOmega * sm1GenLongBrstGaugeFix = sm1GenLongBrstGaugeFix * sm1GenBrstOmega ∧
    (sm1GenChirality1P * sm1GenHypercharge1P).trace = 0 ∧
    (sm1GenChirality1P * (sm1GenHypercharge1P * sm1GenHypercharge1P * sm1GenHypercharge1P)).trace = 0 ∧
    (∀ a : Fin 12,
      ymLongAnnihPoly 12 k a * ymLongCreatPoly 12 k a ≠
        ymLongCreatPoly 12 k a * ymLongAnnihPoly 12 k a) ∧
    (∀ α : Fin 12 → ℂ, (6 : ℝ) ≤ ∑ a : Fin 12, ∫ x : ℝ, ‖cohWavefn1D_momAction (α a) x‖ ^ 2) :=
  ⟨fun A_par => sm1GenFpMat_det_ne_zero gs gw hk A_par,
    sm1GenBrstOmega_nilpotent,
    sm1GenBrstOmega_comm_H gs gw gY lam v yu yd yν ye,
    sm1GenLongBrstGaugeFix_brst_closed,
    sm1Gen_anomaly_grav_U1Y,
    sm1Gen_anomaly_U1Y_cubed,
    fun a => ymLongAnnih_nonNormal 12 hk a,
    sm1GenLongCoh_12mode_longMomSq_ge_six⟩

end

end BookProof.Sm1GenWeylBrstDensity

