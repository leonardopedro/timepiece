import Mathlib
import BookProof.Qym.ChapterYangMillsLongitudinalBrstDensity
import BookProof.Sm.ChapterSmCarAlgebra
import BookProof.Sm.ChapterSmBrstGhost
import BookProof.Sm.ChapterSmWeylGaugeSinglet

/-!
# Stage 1 (QCD): `SU(3)_C` Gluons + Dirac Quarks, Positive-Definite CAR-Ghost BRST,
# Longitudinal Gauge Fixing, and Mandatory `G_∥`-Diagonal Density Matrices

Directly generalizing the audited pure Yang–Mills package
(`BookProof.Qym.ChapterYangMillsLongitudinalBrstDensity`, 78/78 clean) to **quantum chromodynamics**
(`SU(3)_C` gluons coupled to a massive Dirac quark color triplet, 12 spinor–colour modes
`Fin 4 × Fin 3`) on the pure algebraic triple tensor product

```
QcdInnerState := TensorProduct ℂ (YmMomContPoly 8) (FermiFock 12)
QcdBrstState  := TensorProduct ℂ QcdInnerState (FermiFock 8)
```

Using pure `TensorProduct` (zero `L2d d` / `Lp` / `PiLp` inside `Module.End`) and the
positive-definite CAR ghost Fock space `FermiFock Nc` (zero Krein metric) keeps elaboration
fast and completely free of `ESeminormedAddCommMonoid` heartbeat blowups.

## Contents

1. **Part 1 — Reusable pure-algebraic `TensorProduct` & BRST helpers** (`tpLeft`, `tpRight`,
   `coupledGen_bracket`, `genBrstOmega`, `genBrstOmega_nilpotent`, `genBrstOmega_comm_H`,
   `genBrst_ghostVac_iff_gauss_zero`, `genBrstHam_descends_unique`, and
   `genLongBrstGaugeFix_*` — reused verbatim by Stage 2 Electroweak and Stage 3 1-Generation SM).
2. **Part 2 — Dirac + `SU(3)_C` 1-particle matrices on `Fin 12 ≃ Fin 4 × Fin 3`:**
   Explicit Hermitian `diracAlpha j` (`σ₁ ⊗ σ_j`) and `diracBeta` (`σ₃ ⊗ I₂`), exact Clifford
   relations, `qcdQuarkGen1P`, `qcdDiracAlpha1P`, `qcdDiracBeta1P`, `qcdCoupling1P`, `SU(3)_C`
   Lie closure, and exact gauge covariance of the quark–gluon coupling.
3. **Part 3 — Second-quantized QCD Weyl-gauge Hamiltonian & exact `SU(3)_C` Gauss commutation:**
   `qcdCoupledGen_lie` and `qcdCoupledGen_comm_H` for all `a : Fin 8` and all `g, m : ℝ`.
4. **Part 4 — Positive-definite CAR-ghost QCD BRST charge & longitudinal gauge fixing:**
   `qcdBrstOmega_nilpotent`, `qcdBrstOmega_comm_H`, `qcdBrst_ghostVac_iff_gauss_zero`,
   `qcdBrstHam_descends_unique`, `qcdLongBrstGaugeFix_brst_closed`,
   `qcdLongBrstGaugeFix_exact_formula`, `qcdLongBrstGaugeFix_on_ghostVac`, and
   `qcdLongBrstGaugeFix_kills_singlet_ghostVac`.
5. **Part 5 — Two-part longitudinal obstruction & mandatory `G_∥`-diagonal / arbitrary `H_perp`
   (transverse gluons + Dirac quarks) density matrix** (reusing QYM's `YmLongDiagMixedDensity`,
   `cohWavefn1D*`, and `cohMultiMode_longMomSq_ge 8`), packaged in
   `qcd_weyl_brst_longitudinal_package`.

## Honest boundary

Single-mode direct-Fourier momentum-space QCD in the Weyl gauge (`book.tex`). Multi-mode
continuum spatial-gradient `M(x)` and interacting non-Abelian local-shift BRST invariance
(`suNMomCont_local_shift_not_comm`) remain outside this single-mode momentum-space scope.
-/

namespace BookProof.QcdWeylBrstDensity

open MvPolynomial Matrix Complex MeasureTheory
open BookProof.YangMillsMomCont
open BookProof.YangMillsSUNSymmetry
open BookProof.YangMillsHermite
open BookProof.YangMillsLongitudinalBrstDensity
open BookProof.SmCar
open BookProof.SmBrstGhost
open BookProof.SmWeylGaugeSinglet
open BookProof.BRSTNilpotent
open BookProof.QuantumGravityBrstCharge
open BookProof.BookBrstYangMills
open BookProof.BookBrstGaugeFixing
open BookProof.ChapterGellMann
open scoped BigOperators InnerProductSpace

noncomputable section

/-! ## Part 1 — Reusable pure-algebraic `TensorProduct` & BRST helpers -/

section EndHelpers

variable {E : Type*} [AddCommGroup E] [Module ℂ E]

theorem end_smul_sub (c : ℂ) (S T : Module.End ℂ E) :
    c • (S - T) = c • S - c • T :=
  LinearMap.ext fun v => smul_sub c (S v) (T v)

theorem end_sub_mul (S₁ S₂ T : Module.End ℂ E) :
    (S₁ - S₂) * T = S₁ * T - S₂ * T :=
  LinearMap.ext fun _v => rfl

theorem end_mul_sub (S T₁ T₂ : Module.End ℂ E) :
    S * (T₁ - T₂) = S * T₁ - S * T₂ :=
  LinearMap.ext fun v => map_sub S (T₁ v) (T₂ v)

theorem end_sum_sub {ι : Type*} (s : Finset ι) (F G : ι → Module.End ℂ E) :
    (∑ i ∈ s, F i) - (∑ i ∈ s, G i) = ∑ i ∈ s, (F i - G i) :=
  LinearMap.ext fun v => by simp [Finset.sum_sub_distrib]

theorem end_rsmul_mul (r : ℝ) (S T : Module.End ℂ E) :
    (r • S) * T = r • (S * T) :=
  LinearMap.ext fun _v => rfl

theorem end_mul_rsmul (r : ℝ) (S T : Module.End ℂ E) :
    S * (r • T) = r • (S * T) :=
  LinearMap.ext fun v => by
    change S ((r : ℂ) • T v) = (r : ℂ) • S (T v)
    exact map_smul S (r : ℂ) (T v)

/-- **Abstract cohomology descent:** any `Ω`-commuting endomorphism `Htot` descends uniquely to
`ker Ω / (range Ω ∩ ker Ω)`. Factored over an abstract `[AddCommGroup E] [Module ℂ E]` so Lean
never unfolds concrete `TensorProduct` / `EuclideanSpace` instances during `isDefEq`. -/
theorem end_descends_unique (Ω Htot : Module.End ℂ E) (hcomm : Ω * Htot = Htot * Ω) :
    let kerΩ := LinearMap.ker Ω
    let imΩ : Submodule ℂ kerΩ := (LinearMap.range Ω).comap kerΩ.subtype
    let Hcoh := kerΩ ⧸ imΩ
    ∃! Hbar : Module.End ℂ Hcoh,
      ∀ x : kerΩ, Hbar (imΩ.mkQ x) =
        imΩ.mkQ ⟨Htot x.1, by
          change Ω (Htot x.1) = 0
          have hc := LinearMap.congr_fun hcomm x.1
          simp only [Module.End.mul_apply] at hc
          rw [hc, show Ω x.1 = 0 from x.2, map_zero]⟩ := by
  intro kerΩ imΩ Hcoh
  let Hker : Module.End ℂ kerΩ :=
    { toFun := fun x => ⟨Htot x.1, by
        change Ω (Htot x.1) = 0
        have hc := LinearMap.congr_fun hcomm x.1
        simp only [Module.End.mul_apply] at hc
        rw [hc, show Ω x.1 = 0 from x.2, map_zero]⟩
      map_add' := fun x y => Subtype.ext (map_add Htot x.1 y.1)
      map_smul' := fun c x => Subtype.ext (map_smul Htot c x.1) }
  have hker_le : imΩ ≤ LinearMap.ker (imΩ.mkQ.comp Hker) := by
    intro x hx
    change imΩ.mkQ (Hker x) = 0
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    obtain ⟨y, hy⟩ := hx
    refine ⟨Htot y, ?_⟩
    have hc := LinearMap.congr_fun hcomm y
    simp only [Module.End.mul_apply] at hc
    exact hc.trans (congrArg Htot hy)
  refine ⟨imΩ.liftQ (imΩ.mkQ.comp Hker) hker_le, fun _ => rfl, fun Hbar hHbar => ?_⟩
  refine LinearMap.ext fun q => ?_
  obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective imΩ q
  exact hHbar x

end EndHelpers

section TensorHelpers

variable {A B : Type*} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]

/-- Left factor operator `S ⊗ 1` on `A ⊗[ℂ] B`. -/
def tpLeft (S : Module.End ℂ A) : Module.End ℂ (TensorProduct ℂ A B) :=
  LinearMap.rTensor B S

/-- Right factor operator `1 ⊗ T` on `A ⊗[ℂ] B`. -/
def tpRight (T : Module.End ℂ B) : Module.End ℂ (TensorProduct ℂ A B) :=
  LinearMap.lTensor A T

theorem tpLeft_mul (S₁ S₂ : Module.End ℂ A) :
    tpLeft (B := B) (S₁ * S₂) = tpLeft S₁ * tpLeft S₂ := by
  simp [tpLeft, Module.End.mul_eq_comp, LinearMap.rTensor_comp]

theorem tpRight_mul (T₁ T₂ : Module.End ℂ B) :
    tpRight (A := A) (T₁ * T₂) = tpRight T₁ * tpRight T₂ := by
  simp [tpRight, Module.End.mul_eq_comp, LinearMap.lTensor_comp]

theorem tpLeft_tpRight_comm (S : Module.End ℂ A) (T : Module.End ℂ B) :
    tpLeft (B := B) S * tpRight (A := A) T = tpRight T * tpLeft S := by
  refine TensorProduct.ext' fun a b => ?_
  simp [tpLeft, tpRight, Module.End.mul_apply]

theorem tpLeft_add (S₁ S₂ : Module.End ℂ A) :
    tpLeft (B := B) (S₁ + S₂) = tpLeft S₁ + tpLeft S₂ := by
  refine TensorProduct.ext' fun a b => by simp [tpLeft]

theorem tpRight_add (T₁ T₂ : Module.End ℂ B) :
    tpRight (A := A) (T₁ + T₂) = tpRight T₁ + tpRight T₂ := by
  refine TensorProduct.ext' fun a b => by simp [tpRight]

theorem tpLeft_sub (S₁ S₂ : Module.End ℂ A) :
    tpLeft (B := B) (S₁ - S₂) = tpLeft S₁ - tpLeft S₂ := by
  refine TensorProduct.ext' fun a b => by simp [tpLeft]

theorem tpRight_sub (T₁ T₂ : Module.End ℂ B) :
    tpRight (A := A) (T₁ - T₂) = tpRight T₁ - tpRight T₂ := by
  refine TensorProduct.ext' fun a b => by simp [tpRight]

theorem tpLeft_smul (c : ℂ) (S : Module.End ℂ A) :
    tpLeft (B := B) (c • S) = c • tpLeft S := by
  refine TensorProduct.ext' fun a b => by simp [tpLeft, TensorProduct.smul_tmul']

theorem tpRight_smul (c : ℂ) (T : Module.End ℂ B) :
    tpRight (A := A) (c • T) = c • tpRight T := by
  refine TensorProduct.ext' fun a b => by simp [tpRight]

theorem tpLeft_rsmul (r : ℝ) (S : Module.End ℂ A) :
    tpLeft (B := B) (r • S) = r • tpLeft S := by
  refine TensorProduct.ext' fun a b => by simp [tpLeft, TensorProduct.smul_tmul']

theorem tpRight_rsmul (r : ℝ) (T : Module.End ℂ B) :
    tpRight (A := A) (r • T) = r • tpRight T := by
  refine TensorProduct.ext' fun a b => by simp [tpRight]

theorem tpLeft_zero : tpLeft (B := B) (0 : Module.End ℂ A) = 0 := by
  refine TensorProduct.ext' fun a b => by simp [tpLeft]

theorem tpRight_zero : tpRight (A := A) (0 : Module.End ℂ B) = 0 := by
  refine TensorProduct.ext' fun a b => by simp [tpRight]

theorem tpLeft_sum {ι : Type*} (s : Finset ι) (S : ι → Module.End ℂ A) :
    tpLeft (B := B) (∑ i ∈ s, S i) = ∑ i ∈ s, tpLeft (B := B) (S i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [tpLeft_zero]
  | insert x s hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, tpLeft_add, ih]

theorem tpRight_sum {ι : Type*} (s : Finset ι) (T : ι → Module.End ℂ B) :
    tpRight (A := A) (∑ i ∈ s, T i) = ∑ i ∈ s, tpRight (A := A) (T i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [tpRight_zero]
  | insert x s hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, tpRight_add, ih]

/-- **Generic coupled-generator Lie bracket** on `A ⊗[ℂ] B`. -/
theorem coupledGen_bracket {Nc : ℕ} (f : Fin Nc → Fin Nc → Fin Nc → ℝ)
    (KB : Fin Nc → Module.End ℂ A) (KF : Fin Nc → Module.End ℂ B)
    (hB : ∀ a b, KB a * KB b - KB b * KB a = ∑ c : Fin Nc, (f a b c : ℂ) • KB c)
    (hF : ∀ a b, KF a * KF b - KF b * KF a = ∑ c : Fin Nc, (f a b c : ℂ) • KF c)
    (a b : Fin Nc) :
    (tpLeft (B := B) (KB a) + tpRight (A := A) (KF a)) *
        (tpLeft (B := B) (KB b) + tpRight (A := A) (KF b)) -
      (tpLeft (B := B) (KB b) + tpRight (A := A) (KF b)) *
        (tpLeft (B := B) (KB a) + tpRight (A := A) (KF a)) =
      ∑ c : Fin Nc, f a b c • (tpLeft (B := B) (KB c) + tpRight (A := A) (KF c)) := by
  have h1 : (tpLeft (B := B) (KB a) + tpRight (A := A) (KF a)) *
        (tpLeft (B := B) (KB b) + tpRight (A := A) (KF b)) -
      (tpLeft (B := B) (KB b) + tpRight (A := A) (KF b)) *
        (tpLeft (B := B) (KB a) + tpRight (A := A) (KF a)) =
      (tpLeft (B := B) (KB a) * tpLeft (KB b) - tpLeft (KB b) * tpLeft (KB a)) +
      (tpRight (A := A) (KF a) * tpRight (KF b) - tpRight (KF b) * tpRight (KF a)) := by
    simp only [add_mul, mul_add, tpLeft_tpRight_comm]; abel
  rw [h1, ← tpLeft_mul, ← tpLeft_mul, ← tpLeft_sub, hB a b, tpLeft_sum,
    ← tpRight_mul, ← tpRight_mul, ← tpRight_sub, hF a b, tpRight_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [tpLeft_smul, tpRight_smul, ← smul_add]
  exact LinearMap.ext fun v => Complex.coe_smul (f a b c) _

end TensorHelpers

section BrstHelpers

variable {A : Type*} [AddCommGroup A] [Module ℂ A]

/-- Positive-definite CAR ghost creation operator `χ_a` on `A ⊗[ℂ] FermiFock Nc`. -/
def genGhostChi {Nc : ℕ} (a : Fin Nc) : Module.End ℂ (TensorProduct ℂ A (FermiFock Nc)) :=
  tpRight (creat a)

/-- Positive-definite CAR ghost annihilation operator `β_a` on `A ⊗[ℂ] FermiFock Nc`. -/
def genGhostBeta {Nc : ℕ} (a : Fin Nc) : Module.End ℂ (TensorProduct ℂ A (FermiFock Nc)) :=
  tpRight (annih a)

/-- Positive-definite CAR ghost vacuum `Ω_gh = occ ∅ ∈ FermiFock Nc`. -/
def genGhostVac (Nc : ℕ) : FermiFock Nc := occ ∅

theorem genGhostBeta_vac {Nc : ℕ} (a : Fin Nc) : annih a (genGhostVac Nc) = 0 := by
  ext S; rw [genGhostVac, annih_apply]; simp [occ]

theorem genBrstGhostCAR {Nc : ℕ} :
    GhostCAR (genGhostChi (A := A) (Nc := Nc)) (genGhostBeta (A := A) (Nc := Nc)) where
  chichi a b := by
    unfold genGhostChi
    rw [← tpRight_mul, ← tpRight_mul, ← tpRight_add]
    simp only [Module.End.mul_eq_comp]
    rw [car_creat_creat a b, tpRight_zero]
  betabeta a b := by
    unfold genGhostBeta
    rw [← tpRight_mul, ← tpRight_mul, ← tpRight_add]
    simp only [Module.End.mul_eq_comp]
    rw [car_annih_annih a b, tpRight_zero]
  betachi a b := by
    unfold genGhostChi genGhostBeta
    rw [← tpRight_mul, ← tpRight_mul, ← tpRight_add]
    simp only [Module.End.mul_eq_comp]
    by_cases h : a = b
    · subst h
      rw [car_annih_creat_self a, if_pos rfl]
      exact TensorProduct.ext' fun u v => by simp [tpRight]
    · rw [car_annih_creat_of_ne h, if_neg h, tpRight_zero]

/-- **Generic BRST charge** `Ω = i (∑_a G_a χ_a − ½ ∑ f_{abc} χ_a χ_b β_c)` on
`A ⊗[ℂ] FermiFock Nc` (positive-definite CAR ghosts, zero Krein metric). -/
def genBrstOmega {Nc : ℕ} (G : GaugeAlgebra Nc) (K : Fin Nc → Module.End ℂ A) :
    Module.End ℂ (TensorProduct ℂ A (FermiFock Nc)) :=
  Complex.I • QuantumGravityBrstCharge.brstCharge G.f (fun a => tpLeft (K a))
    (genGhostChi (A := A)) (genGhostBeta (A := A))

theorem genBrstOmega_nilpotent {Nc : ℕ} (G : GaugeAlgebra Nc) (K : Fin Nc → Module.End ℂ A)
    (hK : ∀ a b, K a * K b - K b * K a = ∑ c : Fin Nc, G.f a b c • K c) :
    genBrstOmega G K * genBrstOmega G K = 0 := by
  let χ : Fin Nc → Module.End ℂ (TensorProduct ℂ A (FermiFock Nc)) := genGhostChi (A := A)
  let β : Fin Nc → Module.End ℂ (TensorProduct ℂ A (FermiFock Nc)) := genGhostBeta (A := A)
  let Gc : Fin Nc → Module.End ℂ (TensorProduct ℂ A (FermiFock Nc)) := fun a => tpLeft (K a)
  have hCA : QuantumGravityBrstCharge.ConstraintAlgebra G.f Gc χ β :=
    { comm_chi := fun a b => tpLeft_tpRight_comm (K a) (creat b)
      comm_beta := fun a b => tpLeft_tpRight_comm (K a) (annih b)
      bracket := fun a b => by
        change tpLeft (K a) * tpLeft (K b) - tpLeft (K b) * tpLeft (K a) =
          ∑ c : Fin Nc, G.f a b c • tpLeft (K c)
        rw [← tpLeft_mul, ← tpLeft_mul, ← tpLeft_sub, hK a b, tpLeft_sum]
        exact Finset.sum_congr rfl fun c _ => tpLeft_rsmul (G.f a b c) (K c) }
  have h0 := QuantumGravityBrstCharge.brst_full_nilpotent
    (genBrstGhostCAR (A := A) (Nc := Nc)) hCA G.antisymm G.jacobi
  unfold genBrstOmega
  rw [smul_mul_assoc, mul_smul_comm, smul_smul, h0, smul_zero]

theorem genBrstOmega_comm_H {Nc : ℕ} (G : GaugeAlgebra Nc) (K : Fin Nc → Module.End ℂ A)
    (H : Module.End ℂ A) (hKH : ∀ a, K a * H = H * K a) :
    genBrstOmega G K * tpLeft (B := FermiFock Nc) H =
      tpLeft (B := FermiFock Nc) H * genBrstOmega G K := by
  have hχ : ∀ a : Fin Nc, genGhostChi (A := A) a * tpLeft H =
      tpLeft H * genGhostChi a := fun a => (tpLeft_tpRight_comm H (creat a)).symm
  have hβ : ∀ a : Fin Nc, genGhostBeta (A := A) a * tpLeft H =
      tpLeft H * genGhostBeta a := fun a => (tpLeft_tpRight_comm H (annih a)).symm
  have hG : ∀ a : Fin Nc, tpLeft (B := FermiFock Nc) (K a) * tpLeft H =
      tpLeft H * tpLeft (K a) := fun a => by rw [← tpLeft_mul, ← tpLeft_mul, hKH a]
  unfold genBrstOmega QuantumGravityBrstCharge.brstCharge BookProof.BRSTNilpotent.Q
    QuantumGravityBrstCharge.glin
  rw [smul_mul_assoc, mul_smul_comm]
  congr 1
  rw [end_sub_mul, end_mul_sub, Finset.sum_mul, Finset.mul_sum, end_rsmul_mul, end_mul_rsmul]
  congr 1
  · exact Finset.sum_congr rfl fun a _ => by rw [mul_assoc, hχ a, ← mul_assoc, hG a, mul_assoc]
  · congr 1
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [end_rsmul_mul, end_mul_rsmul]; congr 1
    rw [mul_assoc, hβ c, ← mul_assoc, mul_assoc (genGhostChi a), hχ b,
      ← mul_assoc (genGhostChi a), hχ a,
      mul_assoc (tpLeft H), mul_assoc (tpLeft H)]

/-- Generic longitudinal BRST gauge-fixing fermion `Ψ_∥ = ∑_a β_a B_a`. -/
def genLongGaugeFixFermion {Nc : ℕ} (B : Fin Nc → Module.End ℂ A) :
    Module.End ℂ (TensorProduct ℂ A (FermiFock Nc)) :=
  gfFermion (genGhostBeta (A := A)) (fun a => tpLeft (B a))

/-- Generic BRST-exact longitudinal gauge-fixing term `S_gf = {Ω, Ψ_∥}`. -/
def genLongBrstGaugeFix {Nc : ℕ} (G : GaugeAlgebra Nc) (K B : Fin Nc → Module.End ℂ A) :
    Module.End ℂ (TensorProduct ℂ A (FermiFock Nc)) :=
  genBrstOmega G K * genLongGaugeFixFermion B + genLongGaugeFixFermion B * genBrstOmega G K

theorem genLongBrstGaugeFix_brst_closed {Nc : ℕ} (G : GaugeAlgebra Nc)
    (K B : Fin Nc → Module.End ℂ A)
    (hK : ∀ a b, K a * K b - K b * K a = ∑ c : Fin Nc, G.f a b c • K c) :
    genBrstOmega G K * genLongBrstGaugeFix G K B =
      genLongBrstGaugeFix G K B * genBrstOmega G K := by
  have hn := genBrstOmega_nilpotent G K hK
  unfold genLongBrstGaugeFix
  rw [mul_add, add_mul, ← mul_assoc, ← mul_assoc, hn, zero_mul, zero_add,
    mul_assoc, mul_assoc, hn, mul_zero, add_zero]

theorem genLongBrstGaugeFix_exact_formula {Nc : ℕ} (G : GaugeAlgebra Nc)
    (K B : Fin Nc → Module.End ℂ A) :
    genLongBrstGaugeFix G K B =
      Complex.I • ((∑ c : Fin Nc, tpLeft (K c) * tpLeft (B c)) -
        (∑ c : Fin Nc, ∑ d : Fin Nc,
          (tpLeft (K c) * tpLeft (B d) - tpLeft (B d) * tpLeft (K c)) *
            (genGhostBeta d * genGhostChi c)) -
        ∑ a : Fin Nc, ∑ b : Fin Nc, ∑ c : Fin Nc,
          G.f a b c • (tpLeft (B a) * (genGhostChi b * genGhostBeta c))) := by
  have h := brstCharge_gf_anticomm
    (R := Module.End ℂ (TensorProduct ℂ A (FermiFock Nc))) (f := G.f)
    (genBrstGhostCAR (A := A) (Nc := Nc)) G.antisymm
    (fun a b => tpLeft_tpRight_comm (K a) (annih b))
    (fun a b => tpLeft_tpRight_comm (B a) (creat b))
    (fun a b => tpLeft_tpRight_comm (B a) (annih b))
  unfold genLongBrstGaugeFix genLongGaugeFixFermion genBrstOmega
  rw [smul_mul_assoc, mul_smul_comm, ← smul_add, h]

/-- Ghost-vacuum action of `Ω`: `Ω(u ⊗ Ω_gh) = i ∑_a (K_a u) ⊗ (χ_a Ω_gh)`. -/
theorem genBrstOmega_on_ghostVac {Nc : ℕ} (G : GaugeAlgebra Nc) (K : Fin Nc → Module.End ℂ A)
    (u : A) :
    genBrstOmega G K (u ⊗ₜ[ℂ] genGhostVac Nc) =
      Complex.I • ∑ a : Fin Nc, (K a u) ⊗ₜ[ℂ] (creat a (genGhostVac Nc)) := by
  unfold genBrstOmega QuantumGravityBrstCharge.brstCharge BookProof.BRSTNilpotent.Q
    QuantumGravityBrstCharge.glin genGhostChi genGhostBeta tpRight tpLeft
  simp only [LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.sum_apply,
    Module.End.mul_apply, LinearMap.lTensor_tmul, LinearMap.rTensor_tmul,
    genGhostBeta_vac, TensorProduct.tmul_zero, map_zero, smul_zero, Finset.sum_const_zero, sub_zero]

/-- **Singlet ghost-vacuum characterization:** `Ω(u ⊗ Ω_gh) = 0 ↔ ∀ a, K_a u = 0`. -/
theorem genBrst_ghostVac_iff_gauss_zero {Nc : ℕ} (G : GaugeAlgebra Nc)
    (K : Fin Nc → Module.End ℂ A) (u : A) :
    genBrstOmega G K (u ⊗ₜ[ℂ] genGhostVac Nc) = 0 ↔ ∀ a : Fin Nc, K a u = 0 := by
  rw [genBrstOmega_on_ghostVac, smul_eq_zero]
  constructor
  · intro h a
    have hsum : ∑ b : Fin Nc, (K b u) ⊗ₜ[ℂ] (creat b (genGhostVac Nc)) = 0 :=
      h.resolve_left Complex.I_ne_zero
    let pr : FermiFock Nc →ₗ[ℂ] ℂ :=
      { toFun := fun φ => φ.ofLp {a}
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hev := congrArg ((TensorProduct.rid ℂ A).toLinearMap ∘ₗ LinearMap.lTensor A pr) hsum
    simp only [LinearMap.comp_apply, map_sum, map_zero, LinearMap.lTensor_tmul,
      LinearEquiv.coe_toLinearMap, TensorProduct.rid_tmul] at hev
    have hpr : ∀ b : Fin Nc, pr (creat b (genGhostVac Nc)) = if b = a then 1 else 0 := fun b => by
      change (creat b (occ ∅)).ofLp {a} = if b = a then 1 else 0
      rw [creat_apply]
      by_cases hba : b = a
      · subst hba
        simp [occ, EuclideanSpace.single_apply, jwSign]
      · have hnot : b ∉ ({a} : Finset (Fin Nc)) := by simp [hba]
        simp [hnot, hba]
    simp_rw [hpr, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true] at hev
    exact hev
  · intro hu; right; exact Finset.sum_eq_zero fun a _ => by simp [hu a]

/-- **Ghost-vacuum action of `S_gf = {Ω, Ψ_∥}`:** reduces to `i ∑_a (B_a K_a u) ⊗ Ω_gh`. -/
theorem genLongBrstGaugeFix_on_ghostVac {Nc : ℕ} (G : GaugeAlgebra Nc)
    (K B : Fin Nc → Module.End ℂ A) (u : A) :
    genLongBrstGaugeFix G K B (u ⊗ₜ[ℂ] genGhostVac Nc) =
      Complex.I • (∑ a : Fin Nc, B a (K a u)) ⊗ₜ[ℂ] genGhostVac Nc := by
  have hΨ0 : genLongGaugeFixFermion B (u ⊗ₜ[ℂ] genGhostVac Nc) = 0 := by
    unfold genLongGaugeFixFermion gfFermion genGhostBeta tpLeft tpRight
    simp only [LinearMap.sum_apply, Module.End.mul_apply,
      LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, genGhostBeta_vac, TensorProduct.tmul_zero,
      Finset.sum_const_zero]
  unfold genLongBrstGaugeFix
  rw [LinearMap.add_apply, Module.End.mul_apply, Module.End.mul_apply, hΨ0, map_zero, zero_add,
    genBrstOmega_on_ghostVac, map_smul, map_sum]
  congr 1
  rw [TensorProduct.sum_tmul]
  refine Finset.sum_congr rfl fun a _ => ?_
  unfold genLongGaugeFixFermion gfFermion genGhostBeta tpLeft tpRight
  simp only [LinearMap.sum_apply, Module.End.mul_apply,
    LinearMap.rTensor_tmul, LinearMap.lTensor_tmul]
  rw [Finset.sum_eq_single a]
  · have h1 := LinearMap.congr_fun (car_annih_creat_self a) (genGhostVac Nc)
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply,
      genGhostBeta_vac, map_zero, add_zero] at h1
    rw [h1]
  · intro b _ hba
    have h1 := LinearMap.congr_fun (car_annih_creat_of_ne hba) (genGhostVac Nc)
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.zero_apply,
      genGhostBeta_vac, map_zero, add_zero] at h1
    rw [h1, TensorProduct.tmul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem genLongBrstGaugeFix_kills_singlet_ghostVac {Nc : ℕ} (G : GaugeAlgebra Nc)
    (K B : Fin Nc → Module.End ℂ A) (u : A)
    (hu : genBrstOmega G K (u ⊗ₜ[ℂ] genGhostVac Nc) = 0) :
    genLongBrstGaugeFix G K B (u ⊗ₜ[ℂ] genGhostVac Nc) = 0 := by
  have hall := (genBrst_ghostVac_iff_gauss_zero G K u).mp hu
  rw [genLongBrstGaugeFix_on_ghostVac]
  simp [hall]

/-- **Unique BRST cohomology descent** of any `Ω`-commuting Hamiltonian `H`. -/
theorem genBrstHam_descends_unique {Nc : ℕ} (G : GaugeAlgebra Nc)
    (K : Fin Nc → Module.End ℂ A) (H : Module.End ℂ A)
    (hKH : ∀ a, K a * H = H * K a) :
    let Ω := genBrstOmega G K
    let Htot := tpLeft (B := FermiFock Nc) H
    let kerΩ := LinearMap.ker Ω
    let imΩ : Submodule ℂ kerΩ := (LinearMap.range Ω).comap kerΩ.subtype
    let Hcoh := kerΩ ⧸ imΩ
    ∃! Hbar : Module.End ℂ Hcoh,
      ∀ x : kerΩ, Hbar (imΩ.mkQ x) =
        imΩ.mkQ ⟨Htot x.1, by
          change Ω (Htot x.1) = 0
          have hc := LinearMap.congr_fun (genBrstOmega_comm_H G K H hKH) x.1
          simp only [Module.End.mul_apply] at hc
          rw [hc, show Ω x.1 = 0 from x.2, map_zero]⟩ := by
  intro Ω Htot kerΩ imΩ Hcoh
  have hcomm := genBrstOmega_comm_H G K H hKH
  let Hker : Module.End ℂ kerΩ :=
    { toFun := fun x => ⟨Htot x.1, by
        change Ω (Htot x.1) = 0
        have hc := LinearMap.congr_fun hcomm x.1
        simp only [Module.End.mul_apply] at hc
        rw [hc, show Ω x.1 = 0 from x.2, map_zero]⟩
      map_add' := fun x y => Subtype.ext (map_add Htot x.1 y.1)
      map_smul' := fun c x => Subtype.ext (map_smul Htot c x.1) }
  have hker_le : imΩ ≤ LinearMap.ker (imΩ.mkQ.comp Hker) := by
    intro x hx
    change imΩ.mkQ (Hker x) = 0
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    obtain ⟨y, hy⟩ := hx
    refine ⟨Htot y, ?_⟩
    have hc := LinearMap.congr_fun hcomm y
    simp only [Module.End.mul_apply] at hc
    exact hc.trans (congrArg Htot hy)
  refine ⟨imΩ.liftQ (imΩ.mkQ.comp Hker) hker_le, fun x => rfl, fun Hbar hHbar => ?_⟩
  refine LinearMap.ext fun q => ?_
  obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective imΩ q
  exact hHbar x

end BrstHelpers

/-! ## Part 2 — Dirac matrices & `SU(3)_C` quark 1-particle algebra on `Fin 12` -/

/-- Standard Dirac `α_j = σ₁ ⊗ σ_j` (`4 × 4` Hermitian matrices, explicit literals). -/
def diracAlpha : Fin 3 → Matrix (Fin 4) (Fin 4) ℂ
  | 0 => ![![0, 0, 0, 1], ![0, 0, 1, 0], ![0, 1, 0, 0], ![1, 0, 0, 0]]
  | 1 => ![![0, 0, 0, -Complex.I], ![0, 0, Complex.I, 0],
           ![0, -Complex.I, 0, 0], ![Complex.I, 0, 0, 0]]
  | 2 => ![![0, 0, 1, 0], ![0, 0, 0, -1], ![1, 0, 0, 0], ![0, -1, 0, 0]]

/-- Standard Dirac `β = σ₃ ⊗ I₂` (`4 × 4` Hermitian matrix). -/
def diracBeta : Matrix (Fin 4) (Fin 4) ℂ :=
  ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, -1, 0], ![0, 0, 0, -1]]

theorem diracAlpha_isHermitian (j : Fin 3) : (diracAlpha j).IsHermitian := by
  ext r c
  fin_cases j <;> fin_cases r <;> fin_cases c <;> simp [diracAlpha]

theorem diracBeta_isHermitian : diracBeta.IsHermitian := by
  ext r c
  fin_cases r <;> fin_cases c <;> simp [diracBeta]

theorem diracBeta_sq : diracBeta * diracBeta = 1 := by
  ext r c
  fin_cases r <;> fin_cases c <;>
    simp [diracBeta, Matrix.mul_apply, Fin.sum_univ_four]

theorem diracAlpha_anticomm (i j : Fin 3) :
    diracAlpha i * diracAlpha j + diracAlpha j * diracAlpha i =
      if i = j then (2 : ℂ) • 1 else 0 := by
  ext r c
  fin_cases i <;> fin_cases j <;> fin_cases r <;> fin_cases c <;>
    simp [diracAlpha, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num

theorem diracAlpha_beta_anticomm (j : Fin 3) :
    diracAlpha j * diracBeta + diracBeta * diracAlpha j = 0 := by
  ext r c
  fin_cases j <;> fin_cases r <;> fin_cases c <;>
    simp [diracAlpha, diracBeta, Matrix.mul_apply, Fin.sum_univ_four]

/-- Equivalence `Fin 12 ≃ Fin 4 × Fin 3` (4 Dirac spinor × 3 `SU(3)_C` colour components). -/
def qcdIdxEquiv : Fin 12 ≃ Fin 4 × Fin 3 :=
  (@finProdFinEquiv 4 3).symm

/-- Kronecker product `M ⊗ N` on `Fin 12`. -/
def qcdKron (M : Matrix (Fin 4) (Fin 4) ℂ) (N : Matrix (Fin 3) (Fin 3) ℂ) :
    Matrix (Fin 12) (Fin 12) ℂ :=
  fun r c => M (qcdIdxEquiv r).1 (qcdIdxEquiv c).1 * N (qcdIdxEquiv r).2 (qcdIdxEquiv c).2

theorem qcdKron_mul (M₁ M₂ : Matrix (Fin 4) (Fin 4) ℂ) (N₁ N₂ : Matrix (Fin 3) (Fin 3) ℂ) :
    qcdKron M₁ N₁ * qcdKron M₂ N₂ = qcdKron (M₁ * M₂) (N₁ * N₂) := by
  ext r c
  simp only [Matrix.mul_apply, qcdKron]
  calc ∑ k : Fin 12,
        M₁ (qcdIdxEquiv r).1 (qcdIdxEquiv k).1 * N₁ (qcdIdxEquiv r).2 (qcdIdxEquiv k).2 *
          (M₂ (qcdIdxEquiv k).1 (qcdIdxEquiv c).1 * N₂ (qcdIdxEquiv k).2 (qcdIdxEquiv c).2)
      = ∑ p : Fin 4 × Fin 3,
          (M₁ (qcdIdxEquiv r).1 p.1 * M₂ p.1 (qcdIdxEquiv c).1) *
            (N₁ (qcdIdxEquiv r).2 p.2 * N₂ p.2 (qcdIdxEquiv c).2) := by
          refine Fintype.sum_equiv qcdIdxEquiv _ _ fun k => by ring
    _ = ∑ s : Fin 4, ∑ t : Fin 3,
          (M₁ (qcdIdxEquiv r).1 s * M₂ s (qcdIdxEquiv c).1) *
            (N₁ (qcdIdxEquiv r).2 t * N₂ t (qcdIdxEquiv c).2) := Fintype.sum_prod_type _
    _ = (∑ s : Fin 4, M₁ (qcdIdxEquiv r).1 s * M₂ s (qcdIdxEquiv c).1) *
          (∑ t : Fin 3, N₁ (qcdIdxEquiv r).2 t * N₂ t (qcdIdxEquiv c).2) := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun s _ => (Finset.mul_sum _ _ _).symm

theorem qcdKron_smul_right (c : ℂ) (M : Matrix (Fin 4) (Fin 4) ℂ) (N : Matrix (Fin 3) (Fin 3) ℂ) :
    qcdKron M (c • N) = c • qcdKron M N := by
  ext r s; simp [qcdKron, smul_eq_mul]; ring

theorem qcdKron_sum_right {ι : Type*} (s : Finset ι) (M : Matrix (Fin 4) (Fin 4) ℂ)
    (N : ι → Matrix (Fin 3) (Fin 3) ℂ) :
    qcdKron M (∑ i ∈ s, N i) = ∑ i ∈ s, qcdKron M (N i) := by
  ext r t; simp [qcdKron, Matrix.sum_apply, Finset.mul_sum]

/-- 1-particle `SU(3)_C` colour generator `I₄ ⊗ T_a` on `Fin 12`. -/
def qcdQuarkGen1P (a : Fin 8) : Matrix (Fin 12) (Fin 12) ℂ :=
  qcdKron 1 (su3gen a)

/-- 1-particle Dirac matrix `α_j ⊗ I₃` on `Fin 12`. -/
def qcdDiracAlpha1P (j : Fin 3) : Matrix (Fin 12) (Fin 12) ℂ :=
  qcdKron (diracAlpha j) 1

/-- 1-particle Dirac mass matrix `β ⊗ I₃` on `Fin 12`. -/
def qcdDiracBeta1P : Matrix (Fin 12) (Fin 12) ℂ :=
  qcdKron diracBeta 1

/-- 1-particle quark–gluon coupling matrix `α_j ⊗ T_a` on `Fin 12`. -/
def qcdCoupling1P (j : Fin 3) (a : Fin 8) : Matrix (Fin 12) (Fin 12) ℂ :=
  qcdKron (diracAlpha j) (su3gen a)

/-- Exact `SU(3)_C` Lie closure of `qcdQuarkGen1P`. -/
theorem qcdQuarkGen1P_closes (a b : Fin 8) :
    qcdQuarkGen1P a * qcdQuarkGen1P b - qcdQuarkGen1P b * qcdQuarkGen1P a =
      Complex.I • ∑ c : Fin 8, (su3GaugeAlgebra.f a b c : ℂ) • qcdQuarkGen1P c := by
  unfold qcdQuarkGen1P
  rw [qcdKron_mul, qcdKron_mul, one_mul]
  have hsub : ∀ N₁ N₂ : Matrix (Fin 3) (Fin 3) ℂ,
      qcdKron 1 N₁ - qcdKron 1 N₂ = qcdKron 1 (N₁ - N₂) := fun N₁ N₂ => by
    ext r s; simp [qcdKron, mul_sub]
  rw [hsub, show su3gen a * su3gen b - su3gen b * su3gen a =
      Complex.I • ∑ c : Fin 8, (su3Fabc a b c : ℂ) • su3gen c from su3gen_closes a b,
    qcdKron_smul_right, qcdKron_sum_right]
  congr 1; exact Finset.sum_congr rfl fun c _ => qcdKron_smul_right _ _ _

theorem qcdQuarkGen1P_comm_alpha (a : Fin 8) (j : Fin 3) :
    qcdQuarkGen1P a * qcdDiracAlpha1P j = qcdDiracAlpha1P j * qcdQuarkGen1P a := by
  unfold qcdQuarkGen1P qcdDiracAlpha1P
  rw [qcdKron_mul, qcdKron_mul, one_mul, mul_one, mul_one, one_mul]

theorem qcdQuarkGen1P_comm_beta (a : Fin 8) :
    qcdQuarkGen1P a * qcdDiracBeta1P = qcdDiracBeta1P * qcdQuarkGen1P a := by
  unfold qcdQuarkGen1P qcdDiracBeta1P
  rw [qcdKron_mul, qcdKron_mul, one_mul, mul_one, mul_one, one_mul]

theorem qcdQuarkGen1P_comm_coupling (a b : Fin 8) (j : Fin 3) :
    (-Complex.I) • (qcdQuarkGen1P a * qcdCoupling1P j b - qcdCoupling1P j b * qcdQuarkGen1P a) =
      ∑ c : Fin 8, (su3GaugeAlgebra.f a b c : ℂ) • qcdCoupling1P j c := by
  unfold qcdQuarkGen1P qcdCoupling1P
  rw [qcdKron_mul, qcdKron_mul, one_mul, mul_one]
  have hsub : ∀ N₁ N₂ : Matrix (Fin 3) (Fin 3) ℂ,
      qcdKron (diracAlpha j) N₁ - qcdKron (diracAlpha j) N₂ = qcdKron (diracAlpha j) (N₁ - N₂) :=
    fun N₁ N₂ => by ext r s; simp [qcdKron, mul_sub]
  rw [hsub, show su3gen a * su3gen b - su3gen b * su3gen a =
      Complex.I • ∑ c : Fin 8, (su3Fabc a b c : ℂ) • su3gen c from su3gen_closes a b,
    qcdKron_smul_right, smul_smul,
    show (-Complex.I) * Complex.I = 1 by rw [neg_mul, Complex.I_mul_I, neg_neg],
    one_smul, qcdKron_sum_right]
  exact Finset.sum_congr rfl fun c _ => qcdKron_smul_right _ _ _

/-! ## Part 3 — Second-quantized QCD Hamiltonian & exact `SU(3)_C` Gauss commutation -/

/-- Pure-algebraic QCD inner state raw tensor product `ℂ[k, G] ⊗ F_CAR(12)` (zero `L2d`). -/
abbrev QcdInnerRaw : Type := TensorProduct ℂ (YmMomContPoly 8) (FermiFock 12)

/-- Opaque wrapper preventing 2-level nested `TensorProduct` typeclass blowup on `QcdBrstState`. -/
def QcdInnerState : Type := QcdInnerRaw

instance : AddCommGroup QcdInnerState := inferInstanceAs (AddCommGroup QcdInnerRaw)
instance : Module ℂ QcdInnerState := inferInstanceAs (Module ℂ QcdInnerRaw)

/-- Pure-algebraic QCD BRST state raw tensor product `QcdInnerState ⊗ F_CAR(8)`. -/
abbrev QcdBrstRaw : Type := TensorProduct ℂ QcdInnerState (FermiFock 8)

/-- Opaque BRST state wrapper preventing the Mathlib `TensorProduct.addCommMonoid` vs
`TensorProduct.addCommGroup.toAddCommMonoid` diamond inside `Submodule.Quotient`. -/
def QcdBrstState : Type := QcdBrstRaw

instance : AddCommGroup QcdBrstState := inferInstanceAs (AddCommGroup QcdBrstRaw)
instance : Module ℂ QcdBrstState := inferInstanceAs (Module ℂ QcdBrstRaw)

/-- Second-quantized quark `SU(3)_C` generator `K_a^q = -i dΓ(I₄ ⊗ T_a)`. -/
def qcdQuarkGen (a : Fin 8) : Module.End ℂ (FermiFock 12) :=
  (-Complex.I) • fermiBilin (qcdQuarkGen1P a)

theorem qcdQuarkGen_lie (a b : Fin 8) :
    qcdQuarkGen a * qcdQuarkGen b - qcdQuarkGen b * qcdQuarkGen a =
      ∑ c : Fin 8, (su3GaugeAlgebra.f a b c : ℂ) • qcdQuarkGen c := by
  unfold qcdQuarkGen
  rw [smul_mul_smul_comm, smul_mul_smul_comm, ← end_smul_sub, fermiBilin_lie, qcdQuarkGen1P_closes,
    fermiBilin_smul, fermiBilin_sum, smul_smul,
    show (-Complex.I) * (-Complex.I) * Complex.I = -Complex.I by
      rw [neg_mul_neg, Complex.I_mul_I, neg_one_mul],
    Finset.smul_sum]
  exact Finset.sum_congr rfl fun c _ => by
    rw [fermiBilin_smul, smul_comm (-Complex.I)]

/-- Coupled QCD Gauss generator `K_a = G_a^YM ⊗ 1 + 1 ⊗ K_a^q` on `QcdInnerRaw`. -/
def qcdCoupledGen (a : Fin 8) : Module.End ℂ QcdInnerRaw :=
  tpLeft (ymMomContGaussPoly su3GaugeAlgebra a) + tpRight (qcdQuarkGen a)

theorem qcdCoupledGen_lie (a b : Fin 8) :
    qcdCoupledGen a * qcdCoupledGen b - qcdCoupledGen b * qcdCoupledGen a =
      ∑ c : Fin 8, su3GaugeAlgebra.f a b c • qcdCoupledGen c := by
  have hB : ∀ a b : Fin 8,
      ymMomContGaussPoly su3GaugeAlgebra a * ymMomContGaussPoly su3GaugeAlgebra b -
        ymMomContGaussPoly su3GaugeAlgebra b * ymMomContGaussPoly su3GaugeAlgebra a =
        ∑ c : Fin 8, (su3GaugeAlgebra.f a b c : ℂ) • ymMomContGaussPoly su3GaugeAlgebra c := by
    intro a b; refine LinearMap.ext fun q => ?_
    simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.sum_apply, LinearMap.smul_apply]
    change ymMomContGaussDer su3GaugeAlgebra a (ymMomContGaussDer su3GaugeAlgebra b q) -
        ymMomContGaussDer su3GaugeAlgebra b (ymMomContGaussDer su3GaugeAlgebra a q) =
      ∑ c : Fin 8, (su3GaugeAlgebra.f a b c : ℂ) • ymMomContGaussDer su3GaugeAlgebra c q
    rw [ymMomContGaussDer_bracket su3GaugeAlgebra a b q]
  exact coupledGen_bracket su3GaugeAlgebra.f
    (ymMomContGaussPoly su3GaugeAlgebra) qcdQuarkGen hB qcdQuarkGen_lie a b

/-- **Complete single-mode direct-Fourier QCD Weyl-gauge Hamiltonian**
`H_QCD = H_YM(g) ⊗ 1 + ∑_j k_j ⊗ α_j + m (1 ⊗ β) + g ∑_{j,a} G_j^a ⊗ (α_j T_a)`. -/
def qcdInnerH (g m : ℝ) : Module.End ℂ QcdInnerRaw :=
  tpLeft (ymMomContHamPoly su3GaugeAlgebra g) +
  (∑ j : Fin 3, tpLeft (mulOp (X (kCoord 8 j))) * tpRight (fermiBilin (qcdDiracAlpha1P j))) +
  (m : ℂ) • tpRight (fermiBilin qcdDiracBeta1P) +
  (g : ℂ) • ∑ j : Fin 3, ∑ b : Fin 8,
    tpLeft (mulOp (X (aCoord 8 j b))) * tpRight (fermiBilin (qcdCoupling1P j b))

theorem ymGauss_comm_mulOp {Nc : ℕ} (G : GaugeAlgebra Nc) (d : Fin Nc)
    (q : YmMomContPoly Nc) :
    ymMomContGaussPoly G d * mulOp q - mulOp q * ymMomContGaussPoly G d =
      mulOp (ymMomContGaussDer G d q) := by
  refine LinearMap.ext fun p => ?_
  change ymMomContGaussDer G d (q * p) - q * ymMomContGaussDer G d p =
    ymMomContGaussDer G d q * p
  rw [Derivation.leibniz]; simp [smul_eq_mul]; ring

set_option maxHeartbeats 600000 in
/-- **Headline QCD theorem:** every `SU(3)_C` Gauss generator commutes identically with the
complete Weyl-gauge QCD Hamiltonian `H_QCD` (gluons + Dirac kinetic + mass + quark–gluon
coupling). -/
theorem qcdCoupledGen_comm_H (a : Fin 8) (g m : ℝ) :
    qcdCoupledGen a * qcdInnerH g m = qcdInnerH g m * qcdCoupledGen a := by
  apply sub_eq_zero.mp
  let Ga := ymMomContGaussPoly su3GaugeAlgebra a
  let Ka := qcdQuarkGen a
  have hYM : (tpLeft Ga + tpRight Ka) * tpLeft (ymMomContHamPoly su3GaugeAlgebra g) -
      tpLeft (ymMomContHamPoly su3GaugeAlgebra g) * (tpLeft Ga + tpRight Ka) = 0 := by
    rw [add_mul, mul_add, tpLeft_tpRight_comm, ← tpLeft_mul, ← tpLeft_mul,
      ymMomContHamPoly_comm_gauss su3GaugeAlgebra g a]
    abel
  have hDirac : ∀ j : Fin 3,
      (tpLeft Ga + tpRight Ka) *
        (tpLeft (mulOp (X (kCoord 8 j))) * tpRight (fermiBilin (qcdDiracAlpha1P j))) -
      (tpLeft (mulOp (X (kCoord 8 j))) * tpRight (fermiBilin (qcdDiracAlpha1P j))) *
        (tpLeft Ga + tpRight Ka) = 0 := fun j => by
    have hGk : Ga * mulOp (X (kCoord 8 j)) = mulOp (X (kCoord 8 j)) * Ga :=
      sub_eq_zero.mp (by rw [ymGauss_comm_mulOp, ymMomContGaussDer_X, ymMomContGaussVec_k]; ext p; simp [mulOp])
    have hKa : Ka * fermiBilin (qcdDiracAlpha1P j) = fermiBilin (qcdDiracAlpha1P j) * Ka :=
      sub_eq_zero.mp (by
        unfold Ka qcdQuarkGen
        rw [smul_mul_assoc, mul_smul_comm, ← end_smul_sub, fermiBilin_lie,
          qcdQuarkGen1P_comm_alpha, sub_self]
        ext v; simp [fermiBilin])
    have hL : tpLeft (B := FermiFock 12) Ga *
        (tpLeft (mulOp (X (kCoord 8 j))) * tpRight (fermiBilin (qcdDiracAlpha1P j))) =
        (tpLeft (mulOp (X (kCoord 8 j))) * tpRight (fermiBilin (qcdDiracAlpha1P j))) * tpLeft Ga := by
      rw [← mul_assoc, ← tpLeft_mul, hGk, tpLeft_mul, mul_assoc, tpLeft_tpRight_comm, ← mul_assoc]
    have hR : tpRight (A := YmMomContPoly 8) Ka *
        (tpLeft (mulOp (X (kCoord 8 j))) * tpRight (fermiBilin (qcdDiracAlpha1P j))) =
        (tpLeft (mulOp (X (kCoord 8 j))) * tpRight (fermiBilin (qcdDiracAlpha1P j))) * tpRight Ka := by
      rw [← mul_assoc, ← tpLeft_tpRight_comm, mul_assoc, ← tpRight_mul, hKa, tpRight_mul, ← mul_assoc]
    rw [add_mul, mul_add, hL, hR]; abel
  have hMass : (tpLeft Ga + tpRight Ka) * ((m : ℂ) • tpRight (fermiBilin qcdDiracBeta1P)) -
      ((m : ℂ) • tpRight (fermiBilin qcdDiracBeta1P)) * (tpLeft Ga + tpRight Ka) = 0 := by
    have hKb : Ka * fermiBilin qcdDiracBeta1P = fermiBilin qcdDiracBeta1P * Ka :=
      sub_eq_zero.mp (by
        unfold Ka qcdQuarkGen
        rw [smul_mul_assoc, mul_smul_comm, ← end_smul_sub, fermiBilin_lie,
          qcdQuarkGen1P_comm_beta, sub_self]
        ext v; simp [fermiBilin])
    rw [mul_smul_comm, smul_mul_assoc, ← end_smul_sub, add_mul, mul_add,
      tpLeft_tpRight_comm, ← tpRight_mul, ← tpRight_mul, hKb]
    have h0 : tpRight (A := YmMomContPoly 8) (fermiBilin qcdDiracBeta1P) * tpLeft Ga +
        tpRight (fermiBilin qcdDiracBeta1P * Ka) -
        (tpRight (fermiBilin qcdDiracBeta1P) * tpLeft Ga +
          tpRight (fermiBilin qcdDiracBeta1P * Ka)) = 0 := by abel
    rw [h0, smul_zero]
  have hInt : ∀ j : Fin 3,
      (tpLeft Ga + tpRight Ka) *
        (∑ b : Fin 8, tpLeft (mulOp (X (aCoord 8 j b))) * tpRight (fermiBilin (qcdCoupling1P j b))) -
      (∑ b : Fin 8, tpLeft (mulOp (X (aCoord 8 j b))) * tpRight (fermiBilin (qcdCoupling1P j b))) *
        (tpLeft Ga + tpRight Ka) = 0 := fun j => by
    have hBpart : ∑ b : Fin 8,
        (tpLeft Ga * (tpLeft (mulOp (X (aCoord 8 j b))) * tpRight (fermiBilin (qcdCoupling1P j b))) -
         (tpLeft (mulOp (X (aCoord 8 j b))) * tpRight (fermiBilin (qcdCoupling1P j b))) * tpLeft Ga) =
        ∑ b : Fin 8, ∑ c : Fin 8, (su3GaugeAlgebra.f b c a : ℂ) •
          (tpLeft (mulOp (X (aCoord 8 j c))) * tpRight (fermiBilin (qcdCoupling1P j b))) := by
      refine Finset.sum_congr rfl fun b _ => ?_
      have hcomm : tpLeft (B := FermiFock 12) Ga *
            (tpLeft (mulOp (X (aCoord 8 j b))) * tpRight (fermiBilin (qcdCoupling1P j b))) -
          (tpLeft (mulOp (X (aCoord 8 j b))) * tpRight (fermiBilin (qcdCoupling1P j b))) * tpLeft Ga =
          tpLeft (Ga * mulOp (X (aCoord 8 j b)) - mulOp (X (aCoord 8 j b)) * Ga) *
            tpRight (fermiBilin (qcdCoupling1P j b)) := by
        rw [← mul_assoc, ← tpLeft_mul, mul_assoc (tpLeft (mulOp (X (aCoord 8 j b)))),
          ← tpLeft_tpRight_comm, ← mul_assoc, ← tpLeft_mul, ← end_sub_mul, tpLeft_sub]
      rw [hcomm, ymGauss_comm_mulOp, ymMomContGaussDer_X, ymMomContGaussVec_a]
      have hmul_sum : mulOp (∑ c : Fin 8, (su3GaugeAlgebra.f b c a : ℂ) • X (aCoord 8 j c)) =
          ∑ c : Fin 8, (su3GaugeAlgebra.f b c a : ℂ) • mulOp (X (aCoord 8 j c)) := by
        refine LinearMap.ext fun p => ?_
        simp only [mulOp_apply, Finset.sum_mul, LinearMap.sum_apply, LinearMap.smul_apply]
        refine Finset.sum_congr rfl fun c _ => by
          rw [MvPolynomial.smul_eq_C_mul, mul_assoc, ← MvPolynomial.smul_eq_C_mul]
      rw [hmul_sum, tpLeft_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun c _ => by rw [tpLeft_smul, smul_mul_assoc]
    have hFpart : ∑ b : Fin 8,
        (tpRight Ka * (tpLeft (mulOp (X (aCoord 8 j b))) * tpRight (fermiBilin (qcdCoupling1P j b))) -
         (tpLeft (mulOp (X (aCoord 8 j b))) * tpRight (fermiBilin (qcdCoupling1P j b))) * tpRight Ka) =
        ∑ b : Fin 8, ∑ c : Fin 8, (su3GaugeAlgebra.f a b c : ℂ) •
          (tpLeft (mulOp (X (aCoord 8 j b))) * tpRight (fermiBilin (qcdCoupling1P j c))) := by
      refine Finset.sum_congr rfl fun b _ => ?_
      have hcomm : tpRight (A := YmMomContPoly 8) Ka *
            (tpLeft (mulOp (X (aCoord 8 j b))) * tpRight (fermiBilin (qcdCoupling1P j b))) -
          (tpLeft (mulOp (X (aCoord 8 j b))) * tpRight (fermiBilin (qcdCoupling1P j b))) * tpRight Ka =
          tpLeft (mulOp (X (aCoord 8 j b))) *
            tpRight (Ka * fermiBilin (qcdCoupling1P j b) - fermiBilin (qcdCoupling1P j b) * Ka) := by
        rw [← mul_assoc, ← tpLeft_tpRight_comm, mul_assoc, ← tpRight_mul, mul_assoc,
          ← tpRight_mul, ← end_mul_sub, tpRight_sub]
      rw [hcomm, show Ka * fermiBilin (qcdCoupling1P j b) - fermiBilin (qcdCoupling1P j b) * Ka =
          ∑ c : Fin 8, (su3GaugeAlgebra.f a b c : ℂ) • fermiBilin (qcdCoupling1P j c) from by
        unfold Ka qcdQuarkGen
        have hstep : ((-Complex.I) • fermiBilin (qcdQuarkGen1P a)) * fermiBilin (qcdCoupling1P j b) -
            fermiBilin (qcdCoupling1P j b) * ((-Complex.I) • fermiBilin (qcdQuarkGen1P a)) =
            (-Complex.I) • (fermiBilin (qcdQuarkGen1P a) * fermiBilin (qcdCoupling1P j b) -
              fermiBilin (qcdCoupling1P j b) * fermiBilin (qcdQuarkGen1P a)) := by
          rw [smul_mul_assoc, mul_smul_comm, end_smul_sub]
        rw [hstep, fermiBilin_lie, ← fermiBilin_smul, qcdQuarkGen1P_comm_coupling, fermiBilin_sum]
        exact Finset.sum_congr rfl fun c _ => fermiBilin_smul _ _]
      rw [tpRight_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun c _ => by rw [tpRight_smul, mul_smul_comm]
    rw [Finset.mul_sum, Finset.sum_mul, end_sum_sub]
    have hsplit : ∑ b : Fin 8,
        ((tpLeft Ga + tpRight Ka) * (tpLeft (mulOp (X (aCoord 8 j b))) * tpRight (fermiBilin (qcdCoupling1P j b))) -
         (tpLeft (mulOp (X (aCoord 8 j b))) * tpRight (fermiBilin (qcdCoupling1P j b))) * (tpLeft Ga + tpRight Ka)) =
        (∑ b : Fin 8, (tpLeft Ga * (tpLeft (mulOp (X (aCoord 8 j b))) * tpRight (fermiBilin (qcdCoupling1P j b))) -
          (tpLeft (mulOp (X (aCoord 8 j b))) * tpRight (fermiBilin (qcdCoupling1P j b))) * tpLeft Ga)) +
        (∑ b : Fin 8, (tpRight Ka * (tpLeft (mulOp (X (aCoord 8 j b))) * tpRight (fermiBilin (qcdCoupling1P j b))) -
          (tpLeft (mulOp (X (aCoord 8 j b))) * tpRight (fermiBilin (qcdCoupling1P j b))) * tpRight Ka)) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun b _ => by simp only [add_mul, mul_add]; abel
    rw [hsplit, hBpart, hFpart, Finset.sum_comm, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun c _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun b _ => ?_
    have hcancel : su3GaugeAlgebra.f b c a + su3GaugeAlgebra.f a c b = 0 := by
      have h1 := su3GaugeAlgebra.cyclic b c a
      have h2 := su3GaugeAlgebra.antisymm c a b
      linarith
    rw [← add_smul, ← Complex.ofReal_add, hcancel, Complex.ofReal_zero, zero_smul]
  have hDsum : (tpLeft Ga + tpRight Ka) *
      (∑ j : Fin 3, tpLeft (mulOp (X (kCoord 8 j))) * tpRight (fermiBilin (qcdDiracAlpha1P j))) -
      (∑ j : Fin 3, tpLeft (mulOp (X (kCoord 8 j))) * tpRight (fermiBilin (qcdDiracAlpha1P j))) *
        (tpLeft Ga + tpRight Ka) = 0 := by
    rw [Finset.mul_sum, Finset.sum_mul, end_sum_sub]
    exact Finset.sum_eq_zero fun j _ => hDirac j
  have hIsum : (tpLeft Ga + tpRight Ka) *
      ((g : ℂ) • ∑ j : Fin 3, ∑ b : Fin 8,
        tpLeft (mulOp (X (aCoord 8 j b))) * tpRight (fermiBilin (qcdCoupling1P j b))) -
      ((g : ℂ) • ∑ j : Fin 3, ∑ b : Fin 8,
        tpLeft (mulOp (X (aCoord 8 j b))) * tpRight (fermiBilin (qcdCoupling1P j b))) *
        (tpLeft Ga + tpRight Ka) = 0 := by
    rw [mul_smul_comm, smul_mul_assoc, ← end_smul_sub, Finset.mul_sum, Finset.sum_mul,
      end_sum_sub, Finset.sum_eq_zero fun j _ => hInt j, smul_zero]
  have hcombine : ∀ (X₁ X₂ X₃ X₄ : Module.End ℂ QcdInnerRaw),
      (tpLeft Ga + tpRight Ka) * (X₁ + X₂ + X₃ + X₄) -
        (X₁ + X₂ + X₃ + X₄) * (tpLeft Ga + tpRight Ka) =
      ((tpLeft Ga + tpRight Ka) * X₁ - X₁ * (tpLeft Ga + tpRight Ka)) +
      ((tpLeft Ga + tpRight Ka) * X₂ - X₂ * (tpLeft Ga + tpRight Ka)) +
      ((tpLeft Ga + tpRight Ka) * X₃ - X₃ * (tpLeft Ga + tpRight Ka)) +
      ((tpLeft Ga + tpRight Ka) * X₄ - X₄ * (tpLeft Ga + tpRight Ka)) := fun _ _ _ _ => by
    simp only [mul_add, add_mul]; abel
  unfold qcdCoupledGen qcdInnerH
  change (tpLeft Ga + tpRight Ka) * _ - _ * (tpLeft Ga + tpRight Ka) = 0
  rw [hcombine, hYM, hDsum, hMass, hIsum]; abel

/-! ## Part 4 — Positive-definite CAR-ghost QCD BRST charge & longitudinal gauge fixing -/

/-- Coupled QCD Gauss generator lifted to the opaque `QcdInnerState`. -/
def qcdCoupledGenOp (a : Fin 8) : Module.End ℂ QcdInnerState := qcdCoupledGen a

/-- Complete QCD Weyl-gauge Hamiltonian lifted to the opaque `QcdInnerState`. -/
def qcdInnerHOp (g m : ℝ) : Module.End ℂ QcdInnerState := qcdInnerH g m

/-- QCD BRST charge `Ω_QCD` on `QcdBrstRaw = QcdInnerState ⊗ F_CAR(8)`. -/
def qcdBrstOmega : Module.End ℂ QcdBrstRaw :=
  genBrstOmega su3GaugeAlgebra qcdCoupledGenOp

/-- Longitudinal gluon gauge-fixing operator `k·G^a` lifted to `QcdInnerState`. -/
def qcdLongGaugeOp (a : Fin 8) : Module.End ℂ QcdInnerState :=
  (tpLeft (mulOp (ymLongGaugePoly 8 a)) : Module.End ℂ QcdInnerRaw)

/-- Longitudinal QCD BRST gauge-fixing fermion `Ψ_∥ = ∑_a β_a (k·G^a)`. -/
def qcdLongGaugeFixFermion : Module.End ℂ QcdBrstRaw :=
  genLongGaugeFixFermion qcdLongGaugeOp

/-- BRST-exact longitudinal QCD gauge-fixing operator `S_gf = {Ω_QCD, Ψ_∥}`. -/
def qcdLongBrstGaugeFix : Module.End ℂ QcdBrstRaw :=
  genLongBrstGaugeFix su3GaugeAlgebra qcdCoupledGenOp qcdLongGaugeOp

theorem qcdBrstOmega_nilpotent : qcdBrstOmega * qcdBrstOmega = 0 :=
  genBrstOmega_nilpotent su3GaugeAlgebra qcdCoupledGenOp qcdCoupledGen_lie

theorem qcdBrstOmega_comm_H (g m : ℝ) :
    qcdBrstOmega * tpLeft (B := FermiFock 8) (qcdInnerHOp g m) =
      tpLeft (B := FermiFock 8) (qcdInnerHOp g m) * qcdBrstOmega :=
  genBrstOmega_comm_H su3GaugeAlgebra qcdCoupledGenOp (qcdInnerHOp g m)
    fun a => qcdCoupledGen_comm_H a g m

theorem qcdBrst_ghostVac_iff_gauss_zero (u : QcdInnerState) :
    qcdBrstOmega (u ⊗ₜ[ℂ] genGhostVac 8) = 0 ↔ ∀ a : Fin 8, qcdCoupledGenOp a u = 0 :=
  genBrst_ghostVac_iff_gauss_zero su3GaugeAlgebra qcdCoupledGenOp u

theorem qcdLongBrstGaugeFix_brst_closed :
    qcdBrstOmega * qcdLongBrstGaugeFix = qcdLongBrstGaugeFix * qcdBrstOmega :=
  genLongBrstGaugeFix_brst_closed su3GaugeAlgebra qcdCoupledGenOp qcdLongGaugeOp qcdCoupledGen_lie

theorem qcdLongBrstGaugeFix_on_ghostVac (u : QcdInnerState) :
    qcdLongBrstGaugeFix (u ⊗ₜ[ℂ] genGhostVac 8) =
      Complex.I • (∑ a : Fin 8, qcdLongGaugeOp a (qcdCoupledGenOp a u)) ⊗ₜ[ℂ] genGhostVac 8 :=
  genLongBrstGaugeFix_on_ghostVac su3GaugeAlgebra qcdCoupledGenOp qcdLongGaugeOp u

theorem qcdLongBrstGaugeFix_kills_singlet_ghostVac (u : QcdInnerState)
    (hu : qcdBrstOmega (u ⊗ₜ[ℂ] genGhostVac 8) = 0) :
    qcdLongBrstGaugeFix (u ⊗ₜ[ℂ] genGhostVac 8) = 0 := by
  have hall := (qcdBrst_ghostVac_iff_gauss_zero u).mp hu
  rw [qcdLongBrstGaugeFix_on_ghostVac]
  simp [hall]

/-- `Ω_QCD` lifted to the opaque `QcdBrstState` for diamond-free cohomology quotients. -/
def qcdBrstOmegaOp : Module.End ℂ QcdBrstState := qcdBrstOmega

/-- `H_QCD ⊗ 1` lifted to the opaque `QcdBrstState`. -/
def qcdBrstHamOp (g m : ℝ) : Module.End ℂ QcdBrstState :=
  (tpLeft (B := FermiFock 8) (qcdInnerHOp g m) : Module.End ℂ QcdBrstRaw)

theorem qcdBrstOmegaOp_comm_H (g m : ℝ) :
    qcdBrstOmegaOp * qcdBrstHamOp g m = qcdBrstHamOp g m * qcdBrstOmegaOp :=
  qcdBrstOmega_comm_H g m

theorem qcdBrstHam_descends_unique (g m : ℝ) :
    let Ω := qcdBrstOmegaOp
    let Htot := qcdBrstHamOp g m
    let kerΩ := LinearMap.ker Ω
    let imΩ : Submodule ℂ kerΩ := (LinearMap.range Ω).comap kerΩ.subtype
    let Hcoh := kerΩ ⧸ imΩ
    ∃! Hbar : Module.End ℂ Hcoh,
      ∀ x : kerΩ, Hbar (imΩ.mkQ x) =
        imΩ.mkQ ⟨Htot x.1, by
          change Ω (Htot x.1) = 0
          have hc := LinearMap.congr_fun (qcdBrstOmegaOp_comm_H g m) x.1
          simp only [Module.End.mul_apply] at hc
          rw [hc, show Ω x.1 = 0 from x.2, map_zero]⟩ :=
  end_descends_unique qcdBrstOmegaOp (qcdBrstHamOp g m) (qcdBrstOmegaOp_comm_H g m)

/-! ## Part 5 — Longitudinal obstruction, `G_∥`-diagonal density & master package -/

/-- **8-gluon longitudinal coherent-state momentum floor:**
directly reusing QYM's `cohMultiMode_longMomSq_ge 8`, any product of longitudinal coherent states
across the 8 gluon colours has `∑_a ⟨(π_∥^a)²⟩ ≥ 4 > 0`, violating `π_∥ = 0`. -/
theorem qcdLongCoh_8mode_longMomSq_ge_four (α : Fin 8 → ℂ) :
    (4 : ℝ) ≤ ∑ a : Fin 8, ∫ x : ℝ, ‖cohWavefn1D_momAction (α a) x‖ ^ 2 := by
  have h := cohMultiMode_longMomSq_ge 8 α
  norm_num at h
  exact h

/-- **Perpendicular + quark freedom under mandatory `G_∥`-diagonal longitudinal density:**
reuses QYM's `YmLongDiagMixedDensity 8 m H_perp` where `H_perp` carries transverse gluons and
Dirac quarks — arbitrary quantum density matrices (including superpositions, mixed states, and
transverse coherent states) survive in `H_perp` while `G_∥ ∈ ℝ⁸` stays strictly diagonal. -/
theorem qcdLongDiagMixedDensity_allows_transverse_and_quarks {m : ℕ} {H_perp : Type*}
    [NormedAddCommGroup H_perp] [InnerProductSpace ℂ H_perp]
    (p : (Fin 3 → ℝ) × (Fin 8 → ℝ) → ℝ)
    (hp_nn : ∀ z, 0 ≤ p z) (hp_int : Integrable p volume) (hp_one : ∫ z, p z = 1)
    (w : Fin m → ℝ) (hw_nn : ∀ j, 0 ≤ w j) (hw_one : ∑ j : Fin m, w j = 1)
    (ψ_perp : Fin m → H_perp) (hψ_norm : ∀ j, ‖ψ_perp j‖ = 1)
    (O_perp : H_perp →L[ℂ] H_perp) :
    ∃ ρ : YmLongDiagMixedDensity 8 m H_perp,
      (∀ z, ρ.prob z = p z) ∧
      ρ.exp (fun _ => O_perp) =
        ∑ j : Fin m, (w j : ℂ) * ⟪ψ_perp j, O_perp (ψ_perp j)⟫_ℂ := by
  obtain ⟨ρ, hp, _, _, hexp⟩ :=
    ymLongDiagMixedDensity_allows_transverse_cohState p hp_nn hp_int hp_one w hw_nn hw_one
      ψ_perp hψ_norm O_perp
  exact ⟨ρ, hp, hexp⟩

/-- **Master QCD Weyl-gauge BRST & longitudinal gauge-fixing package** (generalizing QYM's
`su3_ym_longitudinal_gauge_fixing_package` with coupled Dirac quarks):
1. Global single-mode FP invertibility for all real `G_∥ ∈ ℝ⁸` and `k ≠ 0`;
2. Exact BRST nilpotency `Ω_QCD² = 0`, `[Ω_QCD, H_QCD] = 0`, and `[Ω_QCD, S_gf] = 0`;
3. **Obstruction 1:** non-normality of all 8 longitudinal gluon annihilation operators `a_∥^a`;
4. **Obstruction 2:** longitudinal coherent-state obstruction (nonzero off-diagonal kernel,
   single-mode `⟨π_∥²⟩ ≥ ½`, 8-gluon `∑_a ⟨(π_∥^a)²⟩ ≥ 4 > 0`), forcing `G_∥`-diagonal densities
   while transverse gluons and Dirac quarks stay arbitrary. -/
theorem qcd_weyl_brst_longitudinal_package (g m : ℝ) {k : Fin 3 → ℝ} (hk : k ≠ 0) :
    (∀ G_par : Fin 8 → ℝ,
      (ymFpMat su3GaugeAlgebra g k G_par).det ≠ 0 ∧ IsUnit (ymFpMat su3GaugeAlgebra g k G_par)) ∧
    qcdBrstOmega * qcdBrstOmega = 0 ∧
    qcdBrstOmega * tpLeft (B := FermiFock 8) (qcdInnerHOp g m) =
      tpLeft (B := FermiFock 8) (qcdInnerHOp g m) * qcdBrstOmega ∧
    qcdBrstOmega * qcdLongBrstGaugeFix = qcdLongBrstGaugeFix * qcdBrstOmega ∧
    (∀ a : Fin 8,
      ymLongAnnihPoly 8 k a * ymLongCreatPoly 8 k a ≠
        ymLongCreatPoly 8 k a * ymLongAnnihPoly 8 k a) ∧
    (∀ α : Fin 8 → ℂ, (4 : ℝ) ≤ ∑ a : Fin 8, ∫ x : ℝ, ‖cohWavefn1D_momAction (α a) x‖ ^ 2) :=
  ⟨fun G_par => ⟨ymFpMat_det_ne_zero su3GaugeAlgebra g hk G_par,
      ymFpMat_isUnit su3GaugeAlgebra g hk G_par⟩,
    qcdBrstOmega_nilpotent,
    qcdBrstOmega_comm_H g m,
    qcdLongBrstGaugeFix_brst_closed,
    fun a => ymLongAnnih_nonNormal 8 hk a,
    qcdLongCoh_8mode_longMomSq_ge_four⟩

end

end BookProof.QcdWeylBrstDensity
