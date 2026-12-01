import BookProof.Qym.ChapterYangMillsSecondQuantizationSum
import BookProof.Qym.ChapterYangMillsOccupationBasisFree
import BookProof.Qym.ChapterYangMillsFockSymmetric

/-!
# The sum form `dΓ(A)` and the occupation sector at the `99`-mode Yang–Mills space

`BookProof.SecondQuantSum.dGammaSum` defines the sum form `dΓ(A) = Σⱼ A` on the nested tensor
power of an arbitrary one-particle space, and `BookProof.OccupationBasisFree` describes the
symmetric sector of that space without any one-particle Hilbert basis.  Neither touches the
space the Yang–Mills chapters actually use.  This module instantiates both at

> `Hs99 = L²(ℝ⁹⁹)`,

the one-particle space of `BookProof.YangMillsFockSymmetric`, whose one-particle operator is the
Yang–Mills Hamiltonian `A99 fabc` acting from the Gauss-polynomial core `D99`.

What is proved:

* **`dGammaSum99_eq_derPow`** — on the algebraic tensor power `D99^{⊗n}` of the core, the sum
  form of **any** linear extension `A'` of `A99 fabc` to the whole one-particle space agrees with
  the core derivation `derPow`.  So the choice of extension is immaterial where the Yang–Mills
  operator is actually defined, and every domain/core statement already proved for `derPow`
  (`exists_core_approx`, `essentiallySelfAdjointOn_sectorCore`) transports to `dΓ(A')`.
* **`dGammaSum99_eq_sectorOp`** — consequently the sum form, restricted to the sector domain
  `sectorDom Hs99 D99 n` inside `H^{⊗n}`, *is* `sectorOp`: the operator whose essential
  self-adjointness is the second-quantized Yang–Mills statement.  This is the precise sense in
  which `dΓ` at the `99`-mode space coincides with the existing corpus operator.
* `dGammaSum99_id_apply` — `dΓ(1)` is the degree operator `n • id`, so the number operator is
  instantiated too, for every `n`.
* `dGammaSum99_mem_sector`, `dGammaSector99` — the sum form preserves the symmetric sector at
  `Hs99` for an arbitrary extension (no symmetry of `fabc` needed), hence descends to an operator
  on the sector.
* `dGammaSum99_finiteSupport_mapsTo` — the same for the basis-free finite-support sector
  `finiteSupport Hs99 n`, and `finiteSupport99_eq_sector` records that this description is the
  sector itself.

## Honest boundary

The *occupation-basis* results (`occOnbGen`, `sectorIsometryGen`, `dGammaSector_occVecGen`)
are **not** instantiated here, and cannot be: they need an orthonormal basis of the one-particle
space, and `L²(ℝ⁹⁹)` has none that the corpus constructs.  That is exactly why
`BookProof.OccupationBasisFree` exists, and its sector statement is the one used above.  Nothing
is claimed here about boundedness, closedness or a self-adjoint extension of `dΓ(A99)` on the
whole tensor power; the essential-self-adjointness result `ym_bosonicFock_esa` is a statement
about `bosonicFockOp`, not about `dGammaSum`, and no equality between the two is proved.

Nothing is assumed: the module contains no `axiom` and no `sorry`.
-/

namespace BookProof.SecondQuant99

open scoped TensorProduct
open BookProof.TensorCore BookProof.TensorPerm BookProof.PermSector BookProof.ReducedEsa
open BookProof.SecondQuantSum
open BookProof.OccupationBasisFree BookProof.YangMillsFockSymmetric

noncomputable section

/-- **The sum form of an extension of the Yang–Mills Hamiltonian, on the core tensor power.**
On `D99^{⊗n}` the sum form depends only on `A99 fabc`, not on how the extension `A'` behaves off
the core: it is the core derivation `derPow`. -/
theorem dGammaSum99_eq_derPow (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ)
    (A' : Hs99.carrier →ₗ[ℂ] Hs99.carrier)
    (hA : ∀ a : D99, A' (a : Hs99.carrier) = A99 fabc a) (n : ℕ)
    (x : (domSpace Hs99 D99).pow n) :
    dGammaSum Hs99 A' n (inclPow Hs99 D99 n x) = derPow Hs99 D99 (A99 fabc) n x :=
  dGammaSum_inclPow Hs99 D99 (A99 fabc) A' hA n x

/-- **The sum form on the sector domain is the sector operator.**  Restricted to
`sectorDom Hs99 D99 n` — the image of `D99^{⊗n}` inside `H^{⊗n}` — the sum form of any extension
of `A99 fabc` is `sectorOp Hs99 D99 (A99 fabc) n`, the operator the core-transfer theory acts on.
-/
theorem dGammaSum99_eq_sectorOp (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ)
    (A' : Hs99.carrier →ₗ[ℂ] Hs99.carrier)
    (hA : ∀ a : D99, A' (a : Hs99.carrier) = A99 fabc a) (n : ℕ)
    (x : sectorDom Hs99 D99 n) :
    dGammaSum Hs99 A' n (x : (Hs99.pow n).carrier) = sectorOp Hs99 D99 (A99 fabc) n x := by
  obtain ⟨x₀, hx₀⟩ := x.2
  have hsum : dGammaSum Hs99 A' n ((inclPow Hs99 D99 n).toLinearMap x₀)
      = derPow Hs99 D99 (A99 fabc) n x₀ := dGammaSum99_eq_derPow fabc A' hA n x₀
  rw [← hx₀, hsum]
  exact (sectorOp_apply Hs99 D99 (A99 fabc) n x x₀ hx₀.symm).symm

/-- **`dΓ(1)` at the `99`-mode space is the number operator**: on the `n`-particle space it
multiplies by `n`. -/
theorem dGammaSum99_id_apply (n : ℕ) (x : (Hs99.pow n).carrier) :
    dGammaSum Hs99 (LinearMap.id : Hs99.carrier →ₗ[ℂ] Hs99.carrier) n x = (n : ℂ) • x :=
  dGammaSum_id_apply Hs99 n x

/-- **The sum form preserves the symmetric sector at the `99`-mode space**, for every extension
of the Yang–Mills Hamiltonian — no symmetry hypothesis on `fabc` enters. -/
theorem dGammaSum99_mem_sector (A' : Hs99.carrier →ₗ[ℂ] Hs99.carrier) (n : ℕ)
    {x : (Hs99.pow n).carrier} (hx : x ∈ sector (bosonicProj Hs99 n)) :
    dGammaSum Hs99 A' n x ∈ sector (bosonicProj Hs99 n) :=
  dGammaSum_mem_sector Hs99 A' n hx

/-- **The sum form on the `n`-particle symmetric sector of the `99`-mode space.** -/
def dGammaSector99 (A' : Hs99.carrier →ₗ[ℂ] Hs99.carrier) (n : ℕ) :
    sector (bosonicProj Hs99 n) →ₗ[ℂ] sector (bosonicProj Hs99 n) :=
  dGammaSector Hs99 A' n

/-- The sector sum form is additive in the one-particle operator. -/
theorem dGammaSector99_add (A B : Hs99.carrier →ₗ[ℂ] Hs99.carrier) (n : ℕ) :
    dGammaSector99 (A + B) n = dGammaSector99 A n + dGammaSector99 B n := by
  ext x
  simp [dGammaSector99, dGammaSector, dGammaSum_add]

/-- **The basis-free finite-support sector at the `99`-mode space** is the symmetric sector. -/
theorem finiteSupport99_eq_sector (n : ℕ) :
    finiteSupport Hs99 n = sector (bosonicProj Hs99 n) :=
  finiteSupport_eq_sector Hs99 n

/-- **The sum form preserves the basis-free finite-support sector at the `99`-mode space.** -/
theorem dGammaSum99_finiteSupport_mapsTo (A' : Hs99.carrier →ₗ[ℂ] Hs99.carrier) (n : ℕ) :
    ∀ x ∈ finiteSupport Hs99 n, dGammaSum Hs99 A' n x ∈ finiteSupport Hs99 n :=
  dGammaSum_finiteSupport_mapsTo Hs99 A' n

/-- The sum form at the `99`-mode space, read on a pure tensor: it is the sum over slots of the
pure tensors with that slot acted on. -/
theorem dGammaSum99_purePow (A' : Hs99.carrier →ₗ[ℂ] Hs99.carrier) (n : ℕ)
    (f : Fin n → Hs99.carrier) :
    dGammaSum Hs99 A' n (purePow Hs99 n f)
      = ∑ j : Fin n, purePow Hs99 n (Function.update f j (A' (f j))) :=
  dGammaSum_purePow Hs99 A' n f

end

end BookProof.SecondQuant99
