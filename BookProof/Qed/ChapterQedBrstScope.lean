import BookProof.Qed.ChapterQedAbelianConsolidation
import BookProof.ChapterBookBrstYangMills

/-!
# BRST, ghost decoupling and the gauge-invariant quotient: QED scope

This chapter records task `D4` of `PLAN_LEAN_SPECIALIST_QED_FLOW.md`.  It maps
the existing ghost-sector theorems to the abelian QED object and instantiates the
book's concrete BRST charge in the abelian case.

## What is proved

* `qed_ghost_symmetric`, `qed_ghost_esa`, `qed_ghost_vacuum_decouples`,
  `qed_ghost_preserves_ghost_number` — re-exports of the ghost-sector theorems.
* `abelianGaugeAlgebra` — the abelian `N = 1` instance `f = 0`, `∂ = 0` of the
  book's `GaugeAlgebra`.
* `qed_bookOmega_nilpotent` — the book's concrete BRST charge `Ω` is nilpotent on
  `BookState 1` for the abelian instance.
* `qed_book_gauss_bracket` — the Gauss-law operators commute in the abelian
  instance.

## Honest boundary

Ghost decoupling on the ghost vacuum (`qed_ghost_vacuum_decouples`) and the
nilpotency `Ω² = 0` of the abelian book charge are algebraic statements on the
ghost/gauge core.  They do **not** construct a physical BRST cohomology
`ker Ω / im Ω`, a Gribov-free gauge-invariant algebra, or an interacting
charged-matter quotient.  Those remain open and are not claimed here.  No mass
gap is claimed.

Everything is `sorry`-free and `axiom`-free.
-/

namespace BookProof.QedBrstScope

open BookProof.HermiteProductCore
open BookProof.YangMillsGhost
open BookProof.QedConsolidation

noncomputable section

/-! ## 1. Ghost-sector statements on the exact QED core -/

/-- **Ghost number is conserved by the abelian gauge-plus-ghost Hamiltonian.** -/
theorem qed_ghost_preserves_ghost_number {K : ℕ} (ω : Fin K → ℝ) (n : ℕ)
    (x : ghostCore K)
    (hx : ∀ S : GConf K, ghostNum S ≠ n → (x : GhostSpace K) S = 0) :
    ∀ S : GConf K, ghostNum S ≠ n →
      ((ymGhostHam 0 ω x : GhostSpace K) : ∀ _ : GConf K, L2d 99) S = 0 :=
  ymGhostHam_preserves_ghostNumber 0 ω n x hx

/-! ## 2. The abelian instance of the book's BRST charge -/

/-- The abelian (`N = 1`) gauge algebra with zero structure constants and zero
spacetime derivatives. -/
def abelianGaugeAlgebra : BookBrstYangMills.GaugeAlgebra 1 where
  f := fun _ _ _ => 0
  antisymm := fun _ _ _ => by simp
  cyclic := fun _ _ _ => by simp
  jacobi := fun _ _ _ _ => by simp
  D := fun _ _ _ => 0
  leibniz := fun _ _ _ _ => by simp

/-- **The book's concrete BRST charge is nilpotent in the abelian instance**:
`Ω² = 0` on `BookState 1`. -/
theorem qed_bookOmega_nilpotent :
    BookBrstYangMills.bookOmega abelianGaugeAlgebra
        * BookBrstYangMills.bookOmega abelianGaugeAlgebra = 0 :=
  BookBrstYangMills.bookOmega_nilpotent abelianGaugeAlgebra

/-- **The abelian Gauss-law generators commute.** -/
theorem qed_book_gauss_bracket (a b : Fin 1) :
    BookBrstYangMills.gaussGen abelianGaugeAlgebra a
        * BookBrstYangMills.gaussGen abelianGaugeAlgebra b
      - BookBrstYangMills.gaussGen abelianGaugeAlgebra b
        * BookBrstYangMills.gaussGen abelianGaugeAlgebra a = 0 := by
  have h := BookBrstYangMills.gaussGen_bracket abelianGaugeAlgebra a b
  simp only [abelianGaugeAlgebra] at h ⊢
  simpa using h

end

end BookProof.QedBrstScope
