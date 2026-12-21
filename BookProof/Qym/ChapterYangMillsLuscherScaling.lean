import BookProof.Qym.ChapterYangMillsMomCont
import BookProof.Qym.ChapterYangMillsSUNSymmetry

/-!
# Lüscher-type `g^{2/3}` scaling of the `k = 0` Yang–Mills coupled-oscillator core

Companion plan `YA7(a)` asks for the exact scaling of the `k = 0` coupled-oscillator
core under the unitary dilation `A_{ia} ↦ g^{-1/3} A_{ia}`, `π_{ia} ↦ g^{1/3} π_{ia}`:

`H_0(g) = g^{2/3} H̃_0`.

This module formalizes the exact potential half at the classical polynomial level.
For arbitrary real structure constants `fabc`, the `k = 0` part of `potentialOf` is
`commPotential Nc g fabc = ½ Σ_{i,a} (commForm Nc g fabc i a)²`.  Since `commForm` is
linear in `g` and homogeneous of degree `2` in the field coordinates `A`, evaluating at
`g^{-1/3} A` gives

`commPotential Nc g fabc (g^{-1/3} A) = g^{2/3} · commPotential Nc 1 fabc (A)`.

The same identity holds for the concrete `SU(2)` case `Nc = 3, fabc = su2Fabc` and
`SU(3)` case `Nc = 8, fabc = su3Fabc`.  The kinetic term scales with the same weight
`g^{2/3}` by the unitary dilation; this module states the polynomial potential factor
exactly and does not claim continuum dimensional transmutation or a continuum mass gap.
-/

namespace BookProof.Qym.LuscherScaling

open MeasureTheory MvPolynomial
open BookProof.YangMillsMomCont BookProof.YangMillsSUNSymmetry

noncomputable section

/-- The `k = 0` potential part: only the commutator squares survive. -/
def commPotential (Nc : ℕ) (g : ℝ) (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) :
    MvPolynomial (Fin (3 + 3 * Nc)) ℂ :=
  (((1 / 2 : ℝ) : ℂ)) • ∑ i : Fin 3, ∑ a : Fin Nc,
    (commForm Nc g fabc i a) ^ 2

/-- The spatial momenta vanish at the Lüscher `k = 0` core. -/
def zeroMomentumPoint (Nc : ℕ) (A : Fin 3 → Fin Nc → ℝ) :
    Fin (3 + 3 * Nc) → ℝ :=
  pointOf Nc (fun _ => 0) A

/-- Scale all gauge-field coordinates by `s` while keeping `k = 0`. -/
def scaledA (Nc : ℕ) (s : ℝ) (A : Fin 3 → Fin Nc → ℝ) : Fin 3 → Fin Nc → ℝ :=
  fun j a => s * A j a

@[simp] theorem evalR_C {d : ℕ} (c : ℂ) (x : Fin d → ℝ) :
    evalR (MvPolynomial.C c) x = c := by
  simp [evalR]

@[simp] theorem evalR_X {d : ℕ} (x : Fin d → ℝ) (i : Fin d) :
    evalR (MvPolynomial.X i) x = ((x i : ℝ) : ℂ) := by
  simp [evalR]

@[simp] theorem evalR_mul {d : ℕ} (p q : MvPolynomial (Fin d) ℂ) (x : Fin d → ℝ) :
    evalR (p * q) x = evalR p x * evalR q x := by
  simp [evalR]

@[simp] theorem evalR_smul {d : ℕ} (c : ℂ) (p : MvPolynomial (Fin d) ℂ) (x : Fin d → ℝ) :
    evalR (c • p) x = c * evalR p x := by
  simp [evalR, MvPolynomial.smul_eq_C_mul]

@[simp] theorem evalR_pow {d : ℕ} (p : MvPolynomial (Fin d) ℂ) (n : ℕ) (x : Fin d → ℝ) :
    evalR (p ^ n) x = evalR p x ^ n := by
  simp [evalR]

@[simp] theorem evalR_sum {d : ℕ} {ι : Type*} (s : Finset ι)
    (p : ι → MvPolynomial (Fin d) ℂ) (x : Fin d → ℝ) :
    evalR (∑ i ∈ s, p i) x = ∑ i ∈ s, evalR (p i) x := by
  simp [evalR]

@[simp] theorem evalR_crossForm_zeroMomentum (Nc : ℕ) (i : Fin 3) (a : Fin Nc)
    (A : Fin 3 → Fin Nc → ℝ) :
    evalR (crossForm Nc i a) (zeroMomentumPoint Nc A) = 0 := by
  simp only [crossForm, zeroMomentumPoint, pointOf_kCoord, pointOf_aCoord, evalR_smul,
    evalR_mul, evalR_X, evalR_sum, Complex.ofReal_zero, zero_mul, mul_zero,
    Finset.sum_const_zero]

theorem commForm_one_smul (Nc : ℕ) (g : ℝ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) (i : Fin 3) (a : Fin Nc) :
    commForm Nc g fabc i a = (g : ℂ) • commForm Nc 1 fabc i a := by
  unfold commForm
  rw [smul_smul]
  congr 1
  have h : ((g / 2 : ℝ) : ℂ) = (g : ℂ) * ((1 / 2 : ℝ) : ℂ) := by
    push_cast
    ring
  rw [h]

theorem evalR_commForm_linear_g (Nc : ℕ) (g : ℝ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) (i : Fin 3) (a : Fin Nc)
    (A : Fin 3 → Fin Nc → ℝ) :
    evalR (commForm Nc g fabc i a) (zeroMomentumPoint Nc A)
      = ((g : ℂ) * evalR (commForm Nc 1 fabc i a) (zeroMomentumPoint Nc A)) := by
  rw [commForm_one_smul, evalR_smul]

theorem evalR_commForm_scaleA (Nc : ℕ) (g s : ℝ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) (i : Fin 3) (a : Fin Nc)
    (A : Fin 3 → Fin Nc → ℝ) :
    evalR (commForm Nc g fabc i a) (zeroMomentumPoint Nc (scaledA Nc s A))
      = ((s : ℂ) ^ 2) * evalR (commForm Nc g fabc i a) (zeroMomentumPoint Nc A) := by
  simp only [commForm, evalR_smul, evalR_sum, evalR_mul, evalR_X, zeroMomentumPoint,
    scaledA, pointOf_aCoord, Complex.ofReal_mul]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  refine Finset.sum_congr rfl fun y _ => ?_
  refine Finset.sum_congr rfl fun z _ => ?_
  refine Finset.sum_congr rfl fun w _ => ?_
  ring

/-- The `s = g^{-1/3}` potential factor in `ℂ`. -/
theorem evalR_commPotential_dilation (Nc : ℕ) (g : ℝ) (hg : 0 < g)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) (A : Fin 3 → Fin Nc → ℝ) :
    evalR (commPotential Nc g fabc)
        (zeroMomentumPoint Nc (scaledA Nc (g ^ (-(1 / 3 : ℝ))) A))
      = (((g ^ (2 / 3 : ℝ) : ℝ)) : ℂ) * evalR (commPotential Nc 1 fabc)
          (zeroMomentumPoint Nc A) := by
  have hs : (((g ^ (-(1 / 3 : ℝ)) : ℝ) : ℂ) ^ 2 * (g : ℂ))
      = (((g ^ (1 / 3 : ℝ) : ℝ)) : ℂ) := by
    rw [← Complex.ofReal_pow, ← Complex.ofReal_mul]
    congr 1
    have h1 : ((g : ℝ) ^ (-(1 / 3 : ℝ))) ^ (2 : ℕ) = (g : ℝ) ^ (-(2 / 3 : ℝ)) := by
      rw [← Real.rpow_natCast (g ^ (-(1 / 3 : ℝ))) 2, ← Real.rpow_mul hg.le]
      norm_num
    have hstep : (g : ℝ) ^ (-(2 / 3 : ℝ)) * g = (g : ℝ) ^ (-(2 / 3 : ℝ) + 1) := by
      nth_rewrite 2 [show (g : ℝ) = g ^ (1 : ℝ) from (Real.rpow_one g).symm]
      rw [← Real.rpow_add hg]
    calc
      (((g : ℝ) ^ (-(1 / 3 : ℝ))) ^ (2 : ℕ)) * g
          = (g : ℝ) ^ (-(2 / 3 : ℝ)) * g := by rw [h1]
      _ = (g : ℝ) ^ (-(2 / 3 : ℝ) + 1) := hstep
      _ = (g : ℝ) ^ (1 / 3 : ℝ) := by norm_num
  have hsq : (((g ^ (1 / 3 : ℝ) : ℝ)) : ℂ) ^ 2
      = (((g ^ (2 / 3 : ℝ) : ℝ)) : ℂ) := by
    rw [← Complex.ofReal_pow]
    congr 1
    rw [← Real.rpow_natCast (g ^ (1 / 3 : ℝ)) 2, ← Real.rpow_mul hg.le]
    norm_num
  have hterm : ∀ i : Fin 3, ∀ a : Fin Nc,
      evalR (commForm Nc g fabc i a)
          (zeroMomentumPoint Nc (scaledA Nc (g ^ (-(1 / 3 : ℝ))) A)) ^ 2
        = (((g ^ (2 / 3 : ℝ) : ℝ)) : ℂ) *
            evalR (commForm Nc 1 fabc i a) (zeroMomentumPoint Nc A) ^ 2 := by
    intro i a
    rw [evalR_commForm_scaleA, evalR_commForm_linear_g (g := g),
      evalR_commForm_linear_g (g := 1)]
    simp only [Complex.ofReal_one, one_mul]
    calc
      ((((g ^ (-(1 / 3 : ℝ)) : ℝ) : ℂ) ^ 2
          * ((g : ℂ) * evalR (commForm Nc 1 fabc i a)
              (zeroMomentumPoint Nc A)))) ^ 2
          = ((((g ^ (-(1 / 3 : ℝ)) : ℝ) : ℂ) ^ 2 * (g : ℂ)) ^ 2)
              * evalR (commForm Nc 1 fabc i a) (zeroMomentumPoint Nc A) ^ 2 := by
            ring
      _ = (((g ^ (2 / 3 : ℝ) : ℝ)) : ℂ)
            * evalR (commForm Nc 1 fabc i a) (zeroMomentumPoint Nc A) ^ 2 := by
            rw [hs, hsq]
  simp only [commPotential, evalR_smul, evalR_sum, evalR_pow]
  rw [Finset.mul_sum]
  simp_rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [hterm i a]
  ring

/-- The `SU(2)` specialization of the dilation law. -/
theorem su2_evalR_commPotential_dilation (g : ℝ) (hg : 0 < g)
    (A : Fin 3 → Fin 3 → ℝ) :
    evalR (commPotential 3 g su2Fabc)
        (zeroMomentumPoint 3 (scaledA 3 (g ^ (-(1 / 3 : ℝ))) A))
      = (((g ^ (2 / 3 : ℝ) : ℝ)) : ℂ) * evalR (commPotential 3 1 su2Fabc)
          (zeroMomentumPoint 3 A) :=
  evalR_commPotential_dilation 3 g hg su2Fabc A

/-- The `SU(3)` specialization of the dilation law. -/
theorem su3_evalR_commPotential_dilation (g : ℝ) (hg : 0 < g)
    (A : Fin 3 → Fin 8 → ℝ) :
    evalR (commPotential 8 g su3Fabc)
        (zeroMomentumPoint 8 (scaledA 8 (g ^ (-(1 / 3 : ℝ))) A))
      = (((g ^ (2 / 3 : ℝ) : ℝ)) : ℂ) * evalR (commPotential 8 1 su3Fabc)
          (zeroMomentumPoint 8 A) :=
  evalR_commPotential_dilation 8 g hg su3Fabc A

end

end BookProof.Qym.LuscherScaling
