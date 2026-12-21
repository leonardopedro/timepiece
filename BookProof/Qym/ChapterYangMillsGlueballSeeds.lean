import BookProof.ChapterBookBrstInstances
import BookProof.Qym.ChapterYangMillsHermite
import BookProof.Qym.ChapterYangMillsSUNSymmetry

/-!
# Colour-singlet Yang–Mills glueball seeds (`YA7(b)`)

For the `k = 0` coupled-oscillator core, this module defines explicit colour-singlet
polynomial seeds on `ColorPoly N = ℂ[A_{ia} : i : Fin 3, a : Fin N]` and proves the
global colour invariance of the quadratic channels:

* `seed0pp N = Σ_{i,a} A_{ia}²` — the scalar `0++` seed;
* `seed2pp N i j = Σ_a A_{ia} A_{ja}` — the symmetric `2++` tensor components;
* `seed2ppTraceless N i j` — the traceless symmetric combination.

The global colour generator is the derivation `colorDer G c` that sends `A_{ia}` to
`Σ_g f_{a g c} A_{ig}`.  Its action on any quadratic colour pair vanishes by antisymmetry
of `f_{abc}` (`colorDer_quadPair`).  The cubic parity-odd seed
`seed0mp G = Σ ε_{ijk} f_{abc} A_{ia}A_{jb}A_{kc}` is also colour invariant; its proof
reduces to the Jacobi identity (`colorDer_seed0mp`).  The `YA7(c)` ratio conventions
are also recorded: `nestedFockRatio`, `excitationRatio`, and the dimensionful `lambdaYM`
are three distinct objects.
The nested-Fock and excitation ratios are scale invariant, while the excitation
ratio is also shift invariant; `lambdaYM` is homogeneous in the renormalization
scale `mu` and is not a dimensionless ratio.  No numerical energy or physical
GeV scale is claimed.
-/

namespace BookProof.Qym.GlueballSeeds

open MvPolynomial
open BookProof.BookBrstYangMills BookProof.BookBrstInstances BookProof.YangMillsHermite
open BookProof.YangMillsSUNSymmetry

noncomputable section

/-- Polynomial ring of the three spatial Yang–Mills field components. -/
abbrev ColorPoly (N : ℕ) : Type := MvPolynomial (Fin 3 × Fin N) ℂ

/-- Coefficient vector field of the global colour generator on `A_{ia}`. -/
def colorVec (G : GaugeAlgebra N) (c : Fin N) : Fin 3 × Fin N → ColorPoly N :=
  fun i => ∑ g : Fin N, ((G.f i.2 g c : ℝ) : ℂ) • MvPolynomial.X (i.1, g)

/-- The global colour generator as a derivation of the field algebra. -/
def colorDer (G : GaugeAlgebra N) (c : Fin N) :
    Derivation ℂ (ColorPoly N) (ColorPoly N) :=
  MvPolynomial.mkDerivation ℂ (colorVec G c)

@[simp] theorem colorDer_X (G : GaugeAlgebra N) (c : Fin N) (i : Fin 3 × Fin N) :
    colorDer G c (MvPolynomial.X i) = colorVec G c i :=
  MvPolynomial.mkDerivation_X (R := ℂ) (colorVec G c) i

/-- The scalar `0++` quadratic seed. -/
def seed0pp (N : ℕ) : ColorPoly N :=
  ∑ i : Fin 3, ∑ a : Fin N,
    (MvPolynomial.X (i, a) : ColorPoly N) * MvPolynomial.X (i, a)

/-- The symmetric `2++` quadratic tensor components. -/
def seed2pp (N : ℕ) (i j : Fin 3) : ColorPoly N :=
  ∑ a : Fin N, (MvPolynomial.X (i, a) : ColorPoly N) * MvPolynomial.X (j, a)

/-- The traceless symmetric `2++` combination. -/
def seed2ppTraceless (N : ℕ) (i j : Fin 3) : ColorPoly N :=
  seed2pp N i j - if i = j then ((1 / 3 : ℝ) : ℂ) • seed0pp N else 0

/-- The parity-odd cubic candidate `ε_{ijk} f_{abc} A_{ia} A_{jb} A_{kc}`. -/
def seed0mp (G : GaugeAlgebra N) : ColorPoly N :=
  ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
    ∑ a : Fin N, ∑ b : Fin N, ∑ c : Fin N,
      (((levi i j k : ℝ) * (G.f a b c : ℝ) : ℂ) •
        ((MvPolynomial.X (i, a) : ColorPoly N) * MvPolynomial.X (j, b) *
          MvPolynomial.X (k, c)))

/-- The fixed-spatial-index cubic colour tensor `Σ f_{abc} A_{ia} A_{jb} A_{kc}`. -/
def seedTriple (G : GaugeAlgebra N) (i j k : Fin 3) : ColorPoly N :=
  ∑ a : Fin N, ∑ b : Fin N, ∑ c : Fin N,
    (((G.f a b c : ℝ) : ℂ) •
      ((MvPolynomial.X (i, a) : ColorPoly N) * MvPolynomial.X (j, b) *
        MvPolynomial.X (k, c)))

/-- The color generator acts on the pair `Σ_a A_{ia}A_{ja}` by an antisymmetric colour
sum, hence annihilates it. -/
theorem colorDer_quadPair (G : GaugeAlgebra N) (q : Fin N) (i j : Fin 3) :
    colorDer G q (∑ a : Fin N, (MvPolynomial.X (i, a) : ColorPoly N) *
      MvPolynomial.X (j, a)) = 0 := by
  classical
  have hcol : ∀ (r : Fin 3) (a : Fin N),
      colorDer G q (MvPolynomial.X (r, a) : ColorPoly N)
        = ∑ g : Fin N, ((G.f a g q : ℝ) : ℂ) • (MvPolynomial.X (r, g) : ColorPoly N) := by
    intro r a
    rw [colorDer_X]
    rfl
  have hterm : ∀ a : Fin N,
      colorDer G q ((MvPolynomial.X (i, a) : ColorPoly N) * MvPolynomial.X (j, a))
        = ∑ g : Fin N, ((G.f a g q : ℝ) : ℂ) •
            ((MvPolynomial.X (i, g) : ColorPoly N) * MvPolynomial.X (j, a) +
              (MvPolynomial.X (i, a) : ColorPoly N) * MvPolynomial.X (j, g)) := by
    intro a
    rw [Derivation.leibniz, hcol i a, hcol j a]
    simp only [smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [MvPolynomial.smul_eq_C_mul, MvPolynomial.smul_eq_C_mul,
      MvPolynomial.smul_eq_C_mul]
    ring
  rw [map_sum]
  have htot : (∑ a : Fin N,
        colorDer G q ((MvPolynomial.X (i, a) : ColorPoly N) * MvPolynomial.X (j, a)))
      = ∑ a : Fin N, ∑ g : Fin N, ((G.f a g q : ℝ) : ℂ) •
          ((MvPolynomial.X (i, g) : ColorPoly N) * MvPolynomial.X (j, a) +
            (MvPolynomial.X (i, a) : ColorPoly N) * MvPolynomial.X (j, g)) :=
    Finset.sum_congr rfl fun a _ => hterm a
  rw [htot]
  have hsplit : (∑ a : Fin N, ∑ g : Fin N, ((G.f a g q : ℝ) : ℂ) •
          ((MvPolynomial.X (i, g) : ColorPoly N) * MvPolynomial.X (j, a) +
            (MvPolynomial.X (i, a) : ColorPoly N) * MvPolynomial.X (j, g)))
        = (∑ a : Fin N, ∑ g : Fin N, ((G.f a g q : ℝ) : ℂ) •
              ((MvPolynomial.X (i, g) : ColorPoly N) * MvPolynomial.X (j, a)))
          + (∑ a : Fin N, ∑ g : Fin N, ((G.f a g q : ℝ) : ℂ) •
              ((MvPolynomial.X (i, a) : ColorPoly N) * MvPolynomial.X (j, g))) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [smul_add]
  rw [hsplit]
  have hfirst : (∑ a : Fin N, ∑ g : Fin N, ((G.f a g q : ℝ) : ℂ) •
        ((MvPolynomial.X (i, g) : ColorPoly N) * MvPolynomial.X (j, a)))
      = - (∑ a : Fin N, ∑ g : Fin N, ((G.f a g q : ℝ) : ℂ) •
        ((MvPolynomial.X (i, a) : ColorPoly N) * MvPolynomial.X (j, g))) := by
    rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [← neg_smul]
    congr 1
    rw [G.antisymm g a q]
    norm_cast
  rw [hfirst, neg_add_cancel]

/-- The `0++` quadratic seed is globally colour invariant. -/
theorem colorDer_seed0pp (G : GaugeAlgebra N) (q : Fin N) :
    colorDer G q (seed0pp N) = 0 := by
  rw [seed0pp, map_sum]
  exact Finset.sum_eq_zero fun i _ => colorDer_quadPair G q i i

/-- The `2++` symmetric components are globally colour invariant. -/
theorem colorDer_seed2pp (G : GaugeAlgebra N) (q : Fin N) (i j : Fin 3) :
    colorDer G q (seed2pp N i j) = 0 :=
  colorDer_quadPair G q i j

/-- The traceless symmetric `2++` combination is globally colour invariant. -/
theorem colorDer_seed2ppTraceless (G : GaugeAlgebra N) (q : Fin N) (i j : Fin 3) :
    colorDer G q (seed2ppTraceless N i j) = 0 := by
  rw [seed2ppTraceless, map_sub, colorDer_seed2pp]
  by_cases h : i = j
  · simp [h, colorDer_seed0pp]
  · simp [h]

/-- The color generator on a triple monomial expands through the three factors. -/
theorem colorDer_tripleMon (G : GaugeAlgebra N) (q : Fin N) (i j k : Fin 3)
    (a b c : Fin N) :
    colorDer G q ((MvPolynomial.X (i, a) : ColorPoly N) * MvPolynomial.X (j, b) *
        MvPolynomial.X (k, c))
      = (∑ r : Fin N, ((G.f a r q : ℝ) : ℂ) •
          ((MvPolynomial.X (i, r) : ColorPoly N) * MvPolynomial.X (j, b) *
            MvPolynomial.X (k, c)))
        + (∑ r : Fin N, ((G.f b r q : ℝ) : ℂ) •
          ((MvPolynomial.X (i, a) : ColorPoly N) * MvPolynomial.X (j, r) *
            MvPolynomial.X (k, c)))
        + (∑ r : Fin N, ((G.f c r q : ℝ) : ℂ) •
          ((MvPolynomial.X (i, a) : ColorPoly N) * MvPolynomial.X (j, b) *
            MvPolynomial.X (k, r))) := by
  simp only [Derivation.leibniz, colorDer_X, colorVec, MvPolynomial.smul_eq_C_mul,
    smul_eq_mul, Finset.mul_sum]
  rw [mul_add]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  ring

private theorem sum_swap34 {R : Type*} [AddCommMonoid R]
    (f : Fin N → Fin N → Fin N → Fin N → R) :
    (∑ a : Fin N, ∑ b : Fin N, ∑ c : Fin N, ∑ r : Fin N, f a b c r)
      = ∑ a : Fin N, ∑ b : Fin N, ∑ r : Fin N, ∑ c : Fin N, f a b c r := by
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => Finset.sum_comm

private theorem sum_swap24 {R : Type*} [AddCommMonoid R]
    (f : Fin N → Fin N → Fin N → Fin N → R) :
    (∑ a : Fin N, ∑ b : Fin N, ∑ c : Fin N, ∑ r : Fin N, f a b c r)
      = ∑ a : Fin N, ∑ r : Fin N, ∑ b : Fin N, ∑ c : Fin N, f a b c r := by
  calc
    (∑ a : Fin N, ∑ b : Fin N, ∑ c : Fin N, ∑ r : Fin N, f a b c r)
        = ∑ a : Fin N, ∑ b : Fin N, ∑ r : Fin N, ∑ c : Fin N,
            f a b c r := sum_swap34 f
    _ = ∑ a : Fin N, ∑ r : Fin N, ∑ b : Fin N, ∑ c : Fin N,
            f a b c r := by
          refine Finset.sum_congr rfl fun a _ => ?_
          exact Finset.sum_comm

private theorem sum_swap14 {R : Type*} [AddCommMonoid R]
    (f : Fin N → Fin N → Fin N → Fin N → R) :
    (∑ a : Fin N, ∑ b : Fin N, ∑ c : Fin N, ∑ r : Fin N, f a b c r)
      = ∑ r : Fin N, ∑ a : Fin N, ∑ b : Fin N, ∑ c : Fin N, f a b c r := by
  calc
    (∑ a : Fin N, ∑ b : Fin N, ∑ c : Fin N, ∑ r : Fin N, f a b c r)
        = ∑ a : Fin N, ∑ r : Fin N, ∑ b : Fin N, ∑ c : Fin N,
            f a b c r := sum_swap24 f
    _ = ∑ r : Fin N, ∑ a : Fin N, ∑ b : Fin N, ∑ c : Fin N,
            f a b c r := Finset.sum_comm

private theorem sum_rotate_second_to_last {R : Type*} [AddCommMonoid R]
    (f : Fin N → Fin N → Fin N → R) :
    (∑ x : Fin N, ∑ b : Fin N, ∑ c : Fin N, f x b c)
      = ∑ b : Fin N, ∑ c : Fin N, ∑ x : Fin N, f x b c := by
  calc
    (∑ x : Fin N, ∑ b : Fin N, ∑ c : Fin N, f x b c)
        = ∑ b : Fin N, ∑ x : Fin N, ∑ c : Fin N, f x b c := Finset.sum_comm
    _ = ∑ b : Fin N, ∑ c : Fin N, ∑ x : Fin N, f x b c := by
          refine Finset.sum_congr rfl fun b _ => ?_
          exact Finset.sum_comm

private theorem reindex_first (G : GaugeAlgebra N) (q : Fin N) (i j k : Fin 3) :
    (∑ a : Fin N, ∑ b : Fin N, ∑ c : Fin N, ∑ r : Fin N,
      (((G.f a b c : ℝ) : ℂ) * ((G.f a r q : ℝ) : ℂ)) •
        ((MvPolynomial.X (i, r) : ColorPoly N) * MvPolynomial.X (j, b) *
          MvPolynomial.X (k, c)))
    = ∑ p : Fin N, ∑ b : Fin N, ∑ c : Fin N,
        (∑ x : Fin N, (((G.f x b c : ℝ) : ℂ) * ((G.f x p q : ℝ) : ℂ))) •
          ((MvPolynomial.X (i, p) : ColorPoly N) * MvPolynomial.X (j, b) *
            MvPolynomial.X (k, c)) := by
  simp only [Finset.sum_smul]
  let f : Fin N → Fin N → Fin N → Fin N → ℂ := fun a b c r =>
    ((G.f a b c : ℝ) : ℂ) * ((G.f a r q : ℝ) : ℂ)
  let M : Fin N → Fin N → Fin N → ColorPoly N := fun p b c =>
    (MvPolynomial.X (i, p) : ColorPoly N) * MvPolynomial.X (j, b) *
      MvPolynomial.X (k, c)
  change (∑ a : Fin N, ∑ b : Fin N, ∑ c : Fin N, ∑ r : Fin N,
      f a b c r • M r b c)
    = ∑ p : Fin N, ∑ b : Fin N, ∑ c : Fin N, ∑ x : Fin N,
      f x b c p • M p b c
  calc
    (∑ a : Fin N, ∑ b : Fin N, ∑ c : Fin N, ∑ r : Fin N, f a b c r • M r b c)
        = ∑ r : Fin N, ∑ a : Fin N, ∑ b : Fin N, ∑ c : Fin N,
            f a b c r • M r b c := sum_swap14 (fun a b c r => f a b c r • M r b c)
    _ = ∑ p : Fin N, ∑ x : Fin N, ∑ b : Fin N, ∑ c : Fin N,
            f x b c p • M p b c := rfl
    _ = ∑ p : Fin N, ∑ b : Fin N, ∑ c : Fin N, ∑ x : Fin N,
            f x b c p • M p b c := by
          refine Finset.sum_congr rfl fun p _ => ?_
          exact sum_rotate_second_to_last (fun x b c => f x b c p • M p b c)

private theorem reindex_second (G : GaugeAlgebra N) (q : Fin N) (i j k : Fin 3) :
    (∑ a : Fin N, ∑ b : Fin N, ∑ c : Fin N, ∑ r : Fin N,
      (((G.f a b c : ℝ) : ℂ) * ((G.f b r q : ℝ) : ℂ)) •
        ((MvPolynomial.X (i, a) : ColorPoly N) * MvPolynomial.X (j, r) *
          MvPolynomial.X (k, c)))
    = ∑ a : Fin N, ∑ p : Fin N, ∑ c : Fin N,
        (∑ x : Fin N, (((G.f a x c : ℝ) : ℂ) * ((G.f x p q : ℝ) : ℂ))) •
          ((MvPolynomial.X (i, a) : ColorPoly N) * MvPolynomial.X (j, p) *
            MvPolynomial.X (k, c)) := by
  simp only [Finset.sum_smul]
  let f : Fin N → Fin N → Fin N → Fin N → ℂ := fun a b c r =>
    ((G.f a b c : ℝ) : ℂ) * ((G.f b r q : ℝ) : ℂ)
  let M : Fin N → Fin N → Fin N → ColorPoly N := fun a p c =>
    (MvPolynomial.X (i, a) : ColorPoly N) * MvPolynomial.X (j, p) *
      MvPolynomial.X (k, c)
  let h : Fin N → Fin N → Fin N → Fin N → ColorPoly N :=
    fun a b c r => f a b c r • M a r c
  change (∑ a : Fin N, ∑ b : Fin N, ∑ c : Fin N, ∑ r : Fin N, h a b c r)
    = ∑ a : Fin N, ∑ p : Fin N, ∑ c : Fin N, ∑ x : Fin N,
      f a x c p • M a p c
  calc
    (∑ a : Fin N, ∑ b : Fin N, ∑ c : Fin N, ∑ r : Fin N, h a b c r)
        = ∑ a : Fin N, ∑ r : Fin N, ∑ b : Fin N, ∑ c : Fin N,
            h a b c r := sum_swap24 h
    _ = ∑ a : Fin N, ∑ r : Fin N, ∑ c : Fin N, ∑ b : Fin N,
            h a b c r := by
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun r _ => ?_
          exact Finset.sum_comm
    _ = ∑ a : Fin N, ∑ p : Fin N, ∑ c : Fin N, ∑ x : Fin N,
            f a x c p • M a p c := rfl

private theorem reindex_third (G : GaugeAlgebra N) (q : Fin N) (i j k : Fin 3) :
    (∑ a : Fin N, ∑ b : Fin N, ∑ c : Fin N, ∑ r : Fin N,
      (((G.f a b c : ℝ) : ℂ) * ((G.f c r q : ℝ) : ℂ)) •
        ((MvPolynomial.X (i, a) : ColorPoly N) * MvPolynomial.X (j, b) *
          MvPolynomial.X (k, r)))
    = ∑ a : Fin N, ∑ b : Fin N, ∑ p : Fin N,
        (∑ x : Fin N, (((G.f a b x : ℝ) : ℂ) * ((G.f x p q : ℝ) : ℂ))) •
          ((MvPolynomial.X (i, a) : ColorPoly N) * MvPolynomial.X (j, b) *
            MvPolynomial.X (k, p)) := by
  simp only [Finset.sum_smul]
  let f : Fin N → Fin N → Fin N → Fin N → ℂ := fun a b c r =>
    ((G.f a b c : ℝ) : ℂ) * ((G.f c r q : ℝ) : ℂ)
  let M : Fin N → Fin N → Fin N → ColorPoly N := fun a b p =>
    (MvPolynomial.X (i, a) : ColorPoly N) * MvPolynomial.X (j, b) *
      MvPolynomial.X (k, p)
  let h : Fin N → Fin N → Fin N → Fin N → ColorPoly N :=
    fun a b c r => f a b c r • M a b r
  change (∑ a : Fin N, ∑ b : Fin N, ∑ c : Fin N, ∑ r : Fin N, h a b c r)
    = ∑ a : Fin N, ∑ b : Fin N, ∑ p : Fin N, ∑ x : Fin N,
      f a b x p • M a b p
  calc
    (∑ a : Fin N, ∑ b : Fin N, ∑ c : Fin N, ∑ r : Fin N, h a b c r)
        = ∑ a : Fin N, ∑ b : Fin N, ∑ r : Fin N, ∑ c : Fin N,
            h a b c r := sum_swap34 h
    _ = ∑ a : Fin N, ∑ b : Fin N, ∑ p : Fin N, ∑ x : Fin N,
            f a b x p • M a b p := rfl

/-- The fixed-spatial-index cubic colour tensor is globally colour invariant. -/
theorem colorDer_seedTriple (G : GaugeAlgebra N) (q : Fin N) (i j k : Fin 3) :
    colorDer G q (seedTriple G i j k) = 0 := by
  simp only [seedTriple, map_sum, Derivation.map_smul, colorDer_tripleMon, smul_add,
    Finset.smul_sum, smul_smul]
  simp only [Finset.sum_add_distrib]
  rw [reindex_first, reindex_second, reindex_third]
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ =>
    Finset.sum_eq_zero fun c _ => ?_
  have hc : (∑ e : Fin N, ((G.f e b c : ℝ) : ℂ) * ((G.f e a q : ℝ) : ℂ)) +
      (∑ e : Fin N, ((G.f a e c : ℝ) : ℂ) * ((G.f e b q : ℝ) : ℂ)) +
      (∑ e : Fin N, ((G.f a b e : ℝ) : ℂ) * ((G.f e c q : ℝ) : ℂ)) = 0 := by
    have h1 : (∑ e : Fin N, ((G.f e b c : ℝ) : ℂ) * ((G.f e a q : ℝ) : ℂ)) =
        ∑ e : Fin N, ((G.f b c e : ℝ) : ℂ) * ((G.f e a q : ℝ) : ℂ) := by
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [G.cyclic e b c]
    have h2 : (∑ e : Fin N, ((G.f a e c : ℝ) : ℂ) * ((G.f e b q : ℝ) : ℂ)) =
        ∑ e : Fin N, ((G.f c a e : ℝ) : ℂ) * ((G.f e b q : ℝ) : ℂ) := by
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [G.cyclic a e c, G.cyclic e c a]
    rw [h1, h2, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    simp only [← Complex.ofReal_mul, ← Complex.ofReal_add]
    rw [← Complex.ofReal_sum, G.jacobi b c a q, Complex.ofReal_zero]
  rw [← add_smul, ← add_smul, hc, zero_smul]

/-- The cubic seed is the `levi`-weighted sum of the fixed-spatial-index tensors. -/
theorem seed0mp_eq_sum_seedTriple (G : GaugeAlgebra N) :
    seed0mp G = ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
      ((levi i j k : ℝ) : ℂ) • seedTriple G i j k := by
  simp [seed0mp, seedTriple, Finset.smul_sum, smul_smul, ← Complex.ofReal_mul]

/-- The cubic `0^{-+}` candidate is globally colour invariant by Jacobi. -/
theorem colorDer_seed0mp (G : GaugeAlgebra N) (q : Fin N) :
    colorDer G q (seed0mp G) = 0 := by
  rw [seed0mp_eq_sum_seedTriple, map_sum]
  simp only [map_sum, Derivation.map_smul, colorDer_seedTriple, smul_zero,
    Finset.sum_const_zero]

/-- Spatial parity acts by negating every gauge-field coordinate. -/
def parityMap (N : ℕ) : ColorPoly N →ₐ[ℂ] ColorPoly N :=
  MvPolynomial.aeval (fun idx => -(MvPolynomial.X idx : ColorPoly N))

@[simp] theorem parityMap_X (N : ℕ) (i : Fin 3 × Fin N) :
    parityMap N (MvPolynomial.X i) = -(MvPolynomial.X i) := by
  simp [parityMap]

/-- The quadratic `0++` seed is parity even. -/
theorem parityMap_seed0pp (N : ℕ) : parityMap N (seed0pp N) = seed0pp N := by
  simp [seed0pp, parityMap]

/-- The quadratic `2++` seeds are parity even. -/
theorem parityMap_seed2pp (N : ℕ) (i j : Fin 3) :
    parityMap N (seed2pp N i j) = seed2pp N i j := by
  simp [seed2pp, parityMap]

/-- The cubic `0^{-+}` candidate is parity odd. -/
theorem parityMap_seed0mp (G : GaugeAlgebra N) :
    parityMap N (seed0mp G) = -seed0mp G := by
  simp [seed0mp, parityMap]

/-- Evaluation of a colour polynomial at a field configuration. -/
def evalAt (N : ℕ) (A : Fin 3 → Fin N → ℂ) (p : ColorPoly N) : ℂ :=
  MvPolynomial.eval (fun idx => A idx.1 idx.2) p

/-- The scalar and off-diagonal symmetric `2++` seeds are linearly independent. -/
theorem seed0pp_seed2pp_linearIndependent :
    ∀ a b : ℂ, a • seed0pp 3 + b • seed2pp 3 0 1 = 0 → a = 0 ∧ b = 0 := by
  intro a b h
  have h1 := congrArg (evalAt 3 (fun i j => if i.val = 0 ∧ j.val = 0 then 1 else 0)) h
  have h2 := congrArg (evalAt 3 (fun i j => if (i.val = 0 ∧ j.val = 0) ∨
    (i.val = 1 ∧ j.val = 0) then 1 else 0)) h
  norm_num [evalAt, seed0pp, seed2pp, Fin.sum_univ_three] at h1 h2
  have ha : a = 0 := by simpa using h1
  have hb : a + a + b = 0 := by simpa using h2
  constructor
  · exact ha
  · simpa [ha] using hb

/-- The concrete `SU(2)` quadratic seeds are colour singlets. -/
theorem su2_seed0pp_colorInvariant (q : Fin 3) :
    colorDer (su2BookAlgebra 0) q (seed0pp 3) = 0 :=
  colorDer_seed0pp (su2BookAlgebra 0) q

/-- The concrete `SU(3)` quadratic seeds are colour singlets. -/
theorem su3_seed0pp_colorInvariant (q : Fin 8) :
    colorDer (suNGaugeAlgebra 3 (by norm_num)) q (seed0pp 8) = 0 :=
  colorDer_seed0pp (suNGaugeAlgebra 3 (by norm_num)) q

/-- The concrete `SU(2)` cubic seed is a colour singlet. -/
theorem su2_seed0mp_colorInvariant (q : Fin 3) :
    colorDer (su2BookAlgebra 0) q (seed0mp (su2BookAlgebra 0)) = 0 :=
  colorDer_seed0mp (su2BookAlgebra 0) q

/-- The concrete `SU(3)` cubic seed is a colour singlet. -/
theorem su3_seed0mp_colorInvariant (q : Fin 8) :
    colorDer (suNGaugeAlgebra 3 (by norm_num)) q
      (seed0mp (suNGaugeAlgebra 3 (by norm_num))) = 0 :=
  colorDer_seed0mp (suNGaugeAlgebra 3 (by norm_num)) q

/-! ## `YA7(c)` ratio conventions and the threefold distinction

The `book.tex` nested-Fock ratio, the Lüscher/lattice excitation ratio, and the
continuum dimensional-transmutation scale are three different objects.  The
definitions below state their algebraic differences.  They say nothing about the
physical value of any energy or of a dimensionful GeV scale. -/

/-- Nested-Fock energy ratio `E_J / E_{0++}` when the outer vacuum has energy `0`. -/
def nestedFockRatio (E0pp EJ : ℝ) : ℝ :=
  EJ / E0pp

/-- Lüscher/lattice excitation ratio `(E_J - E_0) / (E_{0++} - E_0)`. -/
def excitationRatio (E0 E0pp EJ : ℝ) : ℝ :=
  (EJ - E0) / (E0pp - E0)

/-- The one-loop dimensional-transmutation scale
`Λ_YM = μ · exp(-1 / (2 β₀ g²))`.  It carries the dimension of `μ`. -/
noncomputable def lambdaYM (mu g beta0 : ℝ) : ℝ :=
  mu * Real.exp (-(1 / (2 * beta0 * g ^ 2)))

/-- A common rescaling of all channel energies leaves the nested-Fock ratio unchanged. -/
theorem nestedFockRatio_scale (s E0pp EJ : ℝ) (hs : s ≠ 0) :
    nestedFockRatio (s * E0pp) (s * EJ) = nestedFockRatio E0pp EJ := by
  unfold nestedFockRatio
  by_cases h : E0pp = 0
  · have h' : s * E0pp = 0 := by simp [h]
    simp [h, h']
  · field_simp [hs, h]

/-- Shifting all channel energies changes the nested-Fock ratio in general. -/
theorem nestedFockRatio_shift_counterexample :
    nestedFockRatio 2 5 ≠ nestedFockRatio 3 6 := by
  norm_num [nestedFockRatio]

/-- With zero vacuum energy the nested-Fock ratio is the excitation ratio. -/
theorem nestedFockRatio_eq_excitationRatio_zero (E0pp EJ : ℝ) :
    nestedFockRatio E0pp EJ = excitationRatio 0 E0pp EJ := by
  simp [nestedFockRatio, excitationRatio]

/-- A common rescaling of all channel energies leaves the excitation ratio unchanged. -/
theorem excitationRatio_scale (s E0 E0pp EJ : ℝ) (hs : s ≠ 0) :
    excitationRatio (s * E0) (s * E0pp) (s * EJ) = excitationRatio E0 E0pp EJ := by
  unfold excitationRatio
  have hn : s * EJ - s * E0 = s * (EJ - E0) := by ring
  have hd : s * E0pp - s * E0 = s * (E0pp - E0) := by ring
  rw [hn, hd]
  by_cases h : E0pp - E0 = 0
  · simp [h]
  · field_simp [hs, h]

/-- A common shift of all channel energies leaves the excitation ratio unchanged. -/
theorem excitationRatio_shift (c E0 E0pp EJ : ℝ) :
    excitationRatio (E0 + c) (E0pp + c) (EJ + c) = excitationRatio E0 E0pp EJ := by
  unfold excitationRatio
  have hn : EJ + c - (E0 + c) = EJ - E0 := by ring
  have hd : E0pp + c - (E0 + c) = E0pp - E0 := by ring
  rw [hn, hd]

/-- `lambdaYM` is positive for positive scale, coupling, and `β₀`. -/
theorem lambdaYM_pos (mu g beta0 : ℝ) (hmu : 0 < mu) (hg : 0 < g)
    (hb : 0 < beta0) : 0 < lambdaYM mu g beta0 := by
  unfold lambdaYM
  exact mul_pos hmu (Real.exp_pos _)

/-- `lambdaYM` is homogeneous in the renormalization scale `mu`. -/
theorem lambdaYM_scale_mu (c mu g beta0 : ℝ) :
    lambdaYM (c * mu) g beta0 = c * lambdaYM mu g beta0 := by
  unfold lambdaYM
  ring

/-- Rescaling `mu` changes `lambdaYM`, so it is not a dimensionless ratio. -/
theorem lambdaYM_scale_mu_ne (mu g beta0 : ℝ) (hmu : 0 < mu) :
    lambdaYM (2 * mu) g beta0 ≠ lambdaYM mu g beta0 := by
  unfold lambdaYM
  have hpos : 0 < Real.exp (-(1 / (2 * beta0 * g ^ 2))) := Real.exp_pos _
  have hprod : 0 < mu * Real.exp (-(1 / (2 * beta0 * g ^ 2))) :=
    mul_pos hmu hpos
  intro h
  have hzero : mu * Real.exp (-(1 / (2 * beta0 * g ^ 2))) = 0 := by
    linarith
  exact (ne_of_gt hprod) hzero

end

end BookProof.Qym.GlueballSeeds
