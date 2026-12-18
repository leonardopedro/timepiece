import BookProof.Qed.ChapterQedAbelianConsolidation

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

1. An explicit matter field space and a common core `polyGaussCore (d := 99)`
   tensored with the matter states (or a named common-core equivalent).
2. Every kinetic, minimal-coupling and ordering term inside one inner linear
   operator `h`, with its domain specified.
3. A proved symmetry bridge on that common core.
4. A proved positivity or self-adjointness bridge before any outer lift
   `dΓ(h)`.
5. No number-changing quartic exchange lifted outside `h`:
   `packetExchangeFam_two_unbounded_below` refutes that route.

The structure `ChargedMatterQedInterface` below names exactly these data.  It has
no inhabitant in this tree.  It is an interface statement, not an assumption used
by any free-photon theorem.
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
  /-- The common gauge-plus-matter core. -/
  core : Submodule ℂ (L2d 99)
  /-- The complete inner operator, including every matter and coupling term. -/
  h : core →ₗ[ℂ] L2d 99
  /-- The core is the book's 99-coordinate Gauss–polynomial core. -/
  core_eq : core = polyGaussCore (d := 99)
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
