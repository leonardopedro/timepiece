import BookProof.Qym.ChapterYangMillsSecondQuantizationSum

/-!
# A basis-free finite-support occupation sector

Every construction of the occupation model so far is conditional on a one-particle Hilbert
basis.  `BookProof.OccupationGeneral` spans the symmetric sector by the orbit sums of such a
basis, `BookProof.OccupationBasis` normalises them with the multinomial count, and
`BookProof.OccupationBasis.sectorIsometryGen` identifies the sector with `ℓ²` of the
occupation vectors — all of it over an `OrthonormalBasis ι ℂ Hs.carrier`.  For the `99`-mode
QYM space no such basis is available in the corpus, so the question is whether the sector
itself can be *constructed* without one.

It can.  The symmetrizer is a linear operator on `H^{⊗n}` and does not need a basis, so
*symmetrised pure tensors* `symPure f = (n!)⁻¹ Σ_σ U_σ (x₀ ⊗ ⋯ ⊗ xₙ₋₁)` are available for
every finite family `f : Fin n → H`, and this module proves that they span the sector:

> `sector (bosonicProj Hs n) = ⨆ {finite spans of symmetrised pure tensors}`

more precisely `sector = Submodule.span ℂ (range (symPure Hs n))`.  Since a `Submodule.span`
is by definition the set of *finite* linear combinations, this is the finite-support
construction of the occupation sector: every symmetric tensor is a finite sum of symmetrised
pure tensors, with no basis and no normalising count.

## Contents

* `symPure` — the symmetrised pure tensor of a finite family, as an element of the sector.
* `symPure_mem` — it lies in the sector (by construction, it is in the range of `bosonicProj`).
* `sector_le_span_symPure` — every symmetric tensor is a finite combination of them: write it
  as `bosonicProj x`, use that pure tensors span `H^{⊗n}`, and push `bosonicProj` through the
  finite combination.
* **`span_symPure_eq_sector`** — the two spaces coincide; this is the basis-free description
  of the occupation sector.
* `finiteSupport` — the same span packaged as the finite-support core, with
  `mem_finiteSupport_iff`.
* `dGammaSum_finiteSupport_mapsTo` — the sum-form second quantization of any one-particle
  operator preserves it, because `dΓ(A)` preserves the sector
  (`BookProof.SecondQuantSum.dGammaSum_mem_sector`).
* `symPure_powVec_mem_span_orbitSum` — when a basis *is* present, a symmetrised basis tensor
  lies in the span of the orbit sums, so the basis-free pieces are exactly the summands the
  occupation construction groups; the identification with the *normalised* orbit sums
  additionally needs the multinomial count and lives in `BookProof.OccupationBasis`.
* `occVecGen_mem_finiteSupport` — the normalised occupation states of that module are in the
  finite-support sector.

## Honest boundary

This is a construction of the sector as a span, and a finite-support statement about it; it is
not an orthonormal basis and it carries no normalisation.  Without a one-particle Hilbert
basis there is no notion of "occupation number of a label", so no isometry to an `ℓ²` space
and no diagonalisation of `dΓ(A)` is claimed here — those remain the basis-conditional results
of `BookProof.OccupationBasis` and `BookProof.SecondQuantSum`.  Nothing is instantiated at the
`99`-mode space; the statement is uniform in the one-particle space.

Nothing is assumed: the module contains no `axiom` and no `sorry`.
-/

namespace BookProof.OccupationBasisFree

open scoped TensorProduct
open BookProof.TensorCore BookProof.TensorPerm BookProof.TensorOnb BookProof.PermSector
open BookProof.ReducedEsa BookProof.SecondQuantSum

noncomputable section

universe u

variable (Hs : BookProof.TensorCore.IPSpace)

/-- **The symmetrised pure tensor** of a finite family of one-particle vectors: the
symmetrizer applied to the pure tensor `x₀ ⊗ ⋯ ⊗ xₙ₋₁`.  No basis is involved. -/
def symPure (n : ℕ) (f : Fin n → Hs.carrier) : (Hs.pow n).carrier :=
  bosonicProj Hs n (purePow Hs n f)

/-- A symmetrised pure tensor is a symmetric tensor. -/
theorem symPure_mem (n : ℕ) (f : Fin n → Hs.carrier) :
    symPure Hs n f ∈ sector (bosonicProj Hs n) :=
  LinearMap.mem_range.mpr ⟨_, rfl⟩

/-- **Every symmetric tensor is a finite combination of symmetrised pure tensors.**  Write `x`
as `P x`, use that pure tensors span the tensor power, and push the linear `P` through the
finite combination. -/
theorem sector_le_span_symPure (n : ℕ) :
    sector (bosonicProj Hs n) ≤ Submodule.span ℂ (Set.range (symPure Hs n)) := by
  rintro x ⟨u, rfl⟩
  have hspan : u ∈ Submodule.span ℂ (Set.range (purePow Hs n)) := by
    rw [span_purePow_eq_top]
    exact Submodule.mem_top
  have hidem : ∀ y : (Hs.pow n).carrier,
      bosonicProj Hs n (bosonicProj Hs n y) = bosonicProj Hs n y :=
    fun y => (isReducingProjection_bosonicProj Hs n).idem y
  refine Submodule.span_induction
    (p := fun z _ => bosonicProj Hs n z ∈ Submodule.span ℂ (Set.range (symPure Hs n)))
    ?_ ?_ ?_ ?_ hspan
  · rintro z ⟨f, rfl⟩
    exact Submodule.subset_span ⟨f, rfl⟩
  · simp
  · intro a b _ _ ha hb
    rw [map_add]
    exact Submodule.add_mem _ ha hb
  · intro c a _ ha
    rw [map_smul]
    exact Submodule.smul_mem _ c ha

/-- The finite-support span is contained in the sector. -/
theorem span_symPure_le_sector (n : ℕ) :
    Submodule.span ℂ (Set.range (symPure Hs n)) ≤ sector (bosonicProj Hs n) :=
  Submodule.span_le.mpr (by rintro _ ⟨f, rfl⟩; exact symPure_mem Hs n f)

/-- **The basis-free description of the symmetric sector**: it is exactly the span of the
symmetrised pure tensors, i.e. the finite-support occupation sector. -/
theorem span_symPure_eq_sector (n : ℕ) :
    Submodule.span ℂ (Set.range (symPure Hs n)) = sector (bosonicProj Hs n) :=
  le_antisymm (span_symPure_le_sector Hs n) (sector_le_span_symPure Hs n)

/-- **The finite-support occupation sector**: the span of the symmetrised pure tensors.  It is
defined without any one-particle Hilbert basis, and by `span_symPure_eq_sector` it is the
sector itself. -/
def finiteSupport (n : ℕ) : Submodule ℂ (Hs.pow n).carrier :=
  Submodule.span ℂ (Set.range (symPure Hs n))

theorem finiteSupport_eq_sector (n : ℕ) :
    finiteSupport Hs n = sector (bosonicProj Hs n) :=
  span_symPure_eq_sector Hs n

/-- Membership in the finite-support sector is membership in the sector. -/
theorem mem_finiteSupport_iff {n : ℕ} {x : (Hs.pow n).carrier} :
    x ∈ finiteSupport Hs n ↔ x ∈ sector (bosonicProj Hs n) := by
  rw [finiteSupport_eq_sector]

/-- **The sum-form second quantization preserves the finite-support sector**, for every
one-particle operator: it preserves the symmetric sector, and the two descriptions of the
sector agree. -/
theorem dGammaSum_finiteSupport_mapsTo (A : Hs.carrier →ₗ[ℂ] Hs.carrier) (n : ℕ) :
    ∀ x ∈ finiteSupport Hs n, dGammaSum Hs A n x ∈ finiteSupport Hs n := by
  intro x hx
  rw [mem_finiteSupport_iff] at hx ⊢
  exact dGammaSum_mem_sector Hs A n hx

/-! ## Relation to the orbit sums of a Hilbert basis -/

section Basis

variable {ι : Type u} [Fintype ι] [DecidableEq ι]

/-- **A symmetrised basis tensor lies in the span of the orbit sums**: when a one-particle
Hilbert basis is available, the basis-free pieces are finite combinations of exactly the
vectors the occupation construction groups by occupation. -/
theorem symPure_powVec_mem_span_orbitSum (b : OrthonormalBasis ι ℂ Hs.carrier) (n : ℕ)
    (f : Fin n → ι) :
    symPure Hs n (fun i => b (f i)) ∈
      Submodule.span ℂ
        (Set.range fun k : ι → ℕ => BookProof.OccupationGeneral.orbitSum Hs b n k) :=
  BookProof.OccupationGeneral.mem_span_orbitSum Hs b n (symPure_mem Hs n (fun i => b (f i)))

/-- **The normalised occupation states lie in the finite-support sector.** -/
theorem occVecGen_mem_finiteSupport (b : OrthonormalBasis ι ℂ Hs.carrier) (n : ℕ)
    (k : BookProof.OccupationBasis.occIndex (ι := ι) n) :
    ((BookProof.OccupationBasis.occVecGen Hs b n k : sector (bosonicProj Hs n))
        : (Hs.pow n).carrier) ∈ finiteSupport Hs n :=
  (mem_finiteSupport_iff Hs).mpr (BookProof.OccupationBasis.occVecGen Hs b n k).2

end Basis

end

end BookProof.OccupationBasisFree
