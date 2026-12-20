import BookProof.Qed.ChapterQedAbelianConsolidation
import BookProof.Toolbox.ChapterTensorGraphCore

/-!
# The charged-matter QED boundary

This chapter records task `D2` of `PLAN_LEAN_SPECIALIST_QED_FLOW.md`: the exact
interface an interacting charged-matter QED inner operator would have to satisfy
before it can be lifted to the outer Fock Hamiltonian.

No charged-matter QED Hamiltonian is constructed here.  The free-photon and
abelian theorems of `ChapterQedAbelianConsolidation` and `ChapterQedFockGapChain`
do not mention, assume, or depend on this interface.  In particular, `f_abc = 0`
pure gauge is not presented as full interacting QED.

## What an interacting charged-matter inner operator would require

1. An explicit matter field space and a common core in that space.  The original
   `D2` target was `polyGaussCore (d := 99)` on `L2d 99`; `D10` supplies the
   continuous-momentum spinor arena `PiLp 2 (Fin 4 → L2d 6)` with the componentwise
   Gauss-polynomial core.
2. Every kinetic, minimal-coupling and ordering term inside one inner linear
   operator `h`, with its domain specified.
3. A proved symmetry bridge on that common core.
4. A proved positivity or self-adjointness bridge before any outer lift
   `dΓ(h)`.
5. No number-changing quartic exchange lifted outside `h`:
   `packetExchangeFam_two_unbounded_below` refutes that route.

The structure `ChargedMatterQedInterface` below names these data in a bundled
inner-product space.  This module builds no inhabitant; the concrete D10
inhabitant is in `BookProof.QedDiracMatter` (`ChapterQedDiracMatter.lean`).  The
interface is not an assumption used by any free-photon theorem.
-/

namespace BookProof.QedChargedMatter

open BookProof.HermiteProductCore BookProof.FarisLavine
open BookProof.YangMillsHermite
open BookProof.QedFockGapChain BookProof.FockSecondQuantization
open BookProof.HermiteCore BookProof.FockOneParticleGap BookProof.FockDiagonalGapChain

noncomputable section

/-- **The named missing interface for interacting charged-matter QED.**

A candidate charged-matter inner operator must supply a common core carrying the
gauge and matter degrees of freedom, an explicit inner operator `h` containing
every matter and minimal-coupling term, symmetry on that core, and
nonnegativity of its quadratic form.  Only after these fields are supplied may
the outer lift `dΓ(h)` be considered. -/
structure ChargedMatterQedInterface where
  /-- The bundled inner-product space carrying gauge and matter degrees of freedom. -/
  E : BookProof.TensorCore.IPSpace
  /-- The common gauge-plus-matter core inside `E`. -/
  core : Submodule ℂ E.carrier
  /-- The complete inner operator, including every matter and coupling term. -/
  h : core →ₗ[ℂ] E.carrier
  /-- Symmetry on the specified common core. -/
  symmetric : SymmetricOn core h
  /-- Nonnegative quadratic form on the specified common core. -/
  positive : ∀ x : core, 0 ≤ quadForm h x

/-- **The boundary statement.**  Any free-photon theorem remains independent of
the charged-matter interface: the photon positivity statement is the existing
unconditional theorem, with no charged-matter hypothesis. -/
theorem qed_free_photon_independent_of_charged_matter :
    ∀ p : ℕ → ℝ,
      dGamma (opCol hermiteBasis (diagOnePart hermiteBasis (photonDispersion p))) vac = 0 := by
  intro p
  exact (photon_fock_positivity p).1

end

end BookProof.QedChargedMatter
