import BookProof.Qed.ChapterQedAbelianConsolidation
import BookProof.ChapterFockDegreesOfFreedom
import BookProof.ChapterFullQuadraticEsa

/-!
# The free electromagnetic quadratic flow on the book's `99`-coordinate core

This chapter records task `D1` of `PLAN_LEAN_SPECIALIST_QED_FLOW.md`: the abelian
(`f_abc = 0`) gauge-fixed Yang–Mills operator on the book's 3D field-space core
`L²(ℝ⁹⁹)` is the free Maxwell quadratic Hamiltonian, with its Weyl ordering
explicit and with its exact action on the product Hermite core.

## What is proved

* `qedOneParticleHamiltonian` — the abelian one-particle operator
  `ymHamiltonian (coreRepPoly 99) 0`.
* `qedOneParticleHamiltonian_eq_ymHamiltonian` — the definitional identification.
* `qedOneParticlePoly_apply` — on the polynomial core,
  `H = ½ Σ_m π_m² + ½ Σ_m B_m²` with `B_m = magPoly 0 (decodeSpace m) (decodeColor m)`,
  the Weyl-ordered sum of squares of the `24` momenta and `24` abelian magnetic-field
  linear forms.
* `qedOneParticlePoly_eq_fqPoly`, `qedOneParticleHamiltonian_eq_fqOp` — the same
  operator is the general real quadratic Hamiltonian `fqOp ymFqP ymFqQ 0 0 0`
  (no cross term, no first-order term).
* `qed_hermite_action` — the exact core action of the operator on product Hermite
  states: a constant diagonal plus pair-creation, pair-annihilation and mode-exchange
  hops, with the explicit coefficients.  This is the exact quadratic/Weyl evolution
  data behind the book's "exactly solvable" sentence.
* `qed_3d_4d_counts` — the book's `99`/`31` 3D count and `164`/`39` 4D count.

## Honest boundary

The 4D `164`/`39` free-field section is represented here only by its coordinate
counts.  No 4D free-field Hamiltonian, no time-slice map, and no BRST reduction
between the 3D `99`/`31` Lean object and the 4D `164`/`39` section is constructed
in this tree.  The exact missing bridge is a pair of intertwiners: a time-slice
identification of the 3D and 4D field cores, and a BRST-cohomology identification
of their respective ghost sectors, preserving the free flow.  This gap is recorded,
not assumed.  No photon gap is claimed; `ChapterQedFockGapChain` proves the
infrared obstruction.

Everything is `sorry`-free and `axiom`-free.
-/

namespace BookProof.QedFreeFieldFlow

open BookProof.HermiteProductCore BookProof.HermiteProductBasis
open BookProof.YangMillsHermite BookProof.YangMillsAbelianEsa
open BookProof.QuadratureEsa BookProof.CarlemanSimplex
open BookProof.FullQuadratic BookProof.FockDegreesOfFreedom
open MvPolynomial Finset

noncomputable section

/-! ## 1. The abelian one-particle Hamiltonian -/

/-- The abelian (`f_abc = 0`) gauge-fixed one-particle Hamiltonian on the book's
3D field-space core `L²(ℝ⁹⁹)`: the free Maxwell/quadratic QED field operator. -/
def qedOneParticleHamiltonian : polyGaussCore (d := 99) →ₗ[ℂ] L2d 99 :=
  ymHamiltonian (coreRepPoly 99) 0

/-- The abelian QED Hamiltonian is definitionally `ymHamiltonian (coreRepPoly 99) 0`. -/
theorem qedOneParticleHamiltonian_eq_ymHamiltonian :
    qedOneParticleHamiltonian = ymHamiltonian (coreRepPoly 99) 0 := rfl

/-! ## 2. The Weyl-ordered quadratic identity on the polynomial core -/

/-- The polynomial-level abelian Hamiltonian `½ Σ_m π_m² + ½ Σ_m B_m²`. -/
def qedOneParticlePoly : MvPolynomial (Fin 99) ℂ →ₗ[ℂ] MvPolynomial (Fin 99) ℂ :=
  ymAbelianPoly

/-- On polynomials the abelian Hamiltonian is the Weyl-ordered sum of squares of the
`24` momenta `π_m` and the `24` abelian magnetic-field linear forms `B_m`. -/
theorem qedOneParticlePoly_apply (p : MvPolynomial (Fin 99) ℂ) :
    qedOneParticlePoly p
      = ((1 / 2 : ℝ) : ℂ)
        • ((∑ m : Fin 24,
              YangMillsHermite.momOp (ymMomIdx m)
                (YangMillsHermite.momOp (ymMomIdx m) p))
            + ∑ m : Fin 24, mulOp (magPoly 0 (decodeSpace m) (decodeColor m))
                (mulOp (magPoly 0 (decodeSpace m) (decodeColor m)) p)) :=
  ymAbelianPoly_apply p

/-- At polynomial level the abelian Hamiltonian is the general real quadratic symbol
`fqPoly ymFqP ymFqQ 0 0 0`: no cross term, no first-order term. -/
theorem qedOneParticlePoly_eq_fqPoly :
    qedOneParticlePoly = fqPoly ymFqP ymFqQ 0 0 0 :=
  ymAbelianPoly_eq_fqPoly

/-- On the Gauss–polynomial core the abelian QED Hamiltonian is
`fqOp ymFqP ymFqQ 0 0 0`. -/
theorem qedOneParticleHamiltonian_eq_fqOp :
    qedOneParticleHamiltonian = fqOp ymFqP ymFqQ 0 0 0 :=
  ymAbelian_eq_fqOp

/-! ## 3. Exact action on the product Hermite core -/

/-- **The exact core action.**  On the product Hermite state `hermiteMvLp a`, the
abelian QED one-particle Hamiltonian is the constant diagonal `fqSymbol ymFqP ymFqQ`
plus pair-creation, pair-annihilation and mode-exchange hops with the explicit
quadratic coefficients.  The first-order term vanishes because the free Maxwell
operator has no linear term. -/
theorem qed_hermite_action (a : Fin 99 →₀ ℕ) :
    qedOneParticleHamiltonian (hermiteCore a)
      = ((fqSymbol ymFqP ymFqQ : ℝ) : ℂ) • hermiteMvLp a
        + (∑ i : Fin 99, ∑ j : Fin 99,
            ((fqAmp ymFqP ymFqQ 0 i j * ((rcp a i j : ℝ) : ℂ))
                • hermiteMvLp (a + pvec i j)
              + ((starRingEnd ℂ) (fqAmp ymFqP ymFqQ 0 i j)
                  * ((lcp a i j : ℝ) : ℂ)) • hermiteMvLp (a - pvec i j)
              + (fqExch ymFqP ymFqQ 0 i j * ((rcm a i j : ℝ) : ℂ))
                  • hermiteMvLp (shiftm a i j))) := by
  rw [qedOneParticleHamiltonian_eq_fqOp,
    fqOp_hermiteCore ymFqP ymFqQ (0 : Fin 99 → Fin 99 → ℝ) 0 0 a]
  simp [foAmp]

/-! ## 4. The 3D/4D coordinate counts and the missing bridge -/

/-- The book's 3D `SU(3)` jet count `99` and raw ghost count `31 + 1`, and the 4D
`SU(3)` jet count `164` and raw ghost count `39 + 1`, proved together. -/
theorem qed_3d_4d_counts :
    Fintype.card YangMills3D.Jet = 99 ∧
      Fintype.card YangMills3D.GhostRaw = 31 + 1 ∧
      Fintype.card YangMills4D.Jet = 164 ∧
      Fintype.card YangMills4D.GhostRaw = 39 + 1 :=
  ⟨YangMills3D.jetCard, YangMills3D.ghostRawCard_yangMills3D,
    YangMills4D.jetCard, YangMills4D.ghostRawCard_yangMills4D⟩

end

end BookProof.QedFreeFieldFlow
