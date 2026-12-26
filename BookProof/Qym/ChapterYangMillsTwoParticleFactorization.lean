import BookProof.Qym.ChapterYangMillsDysonPerturbation
import BookProof.Qym.ChapterYangMillsSecondQuantizationSymmetricFock

/-!
# Two-particle `Sym²` Dyson factorization (`Y17` continuation)

Lifts the ordered two-particle first-order Dyson factorization
`twoParticle_first_order_factorization` from pure tensors to the full two-particle
tensor power, to the symmetric sector, and to the symmetric Fock assembly.

The statement is the `n = 2` identity
`dΓ(A) = A ∨ id + id ∨ A` where `A ∨ B` replaces one slot by `A` and the other by
`B`.  No higher-order Dyson remainder or unbounded global-domain statement is made.
-/

namespace BookProof.YangMillsTwoParticleFactor

open scoped TensorProduct
open BookProof.YangMillsDysonPerturbation
open BookProof.SecondQuantFockSym
open BookProof.TensorCore BookProof.TensorPerm BookProof.SecondQuantSum
open BookProof.FockStatistics BookProof.ReducedEsa BookProof.PermSector

noncomputable section

/-- **Operator form of the two-particle first-order Dyson factorization**:
on all of `H^{⊗2}`, `id ∨ A + A ∨ id = dΓ(A)`. -/
theorem twoParticleProductSum_eq_dGammaSum (Hs : IPSpace)
    (A : Hs.carrier →ₗ[ℂ] Hs.carrier) :
    twoParticleProductSum Hs (LinearMap.id : Hs.carrier →ₗ[ℂ] Hs.carrier) A =
      dGammaSum Hs A 2 := by
  refine linearMap_ext_purePow (E := Hs) (u := twoParticleProductSum Hs
      (LinearMap.id : Hs.carrier →ₗ[ℂ] Hs.carrier) A)
    (v := dGammaSum Hs A 2) fun f => ?_
  exact twoParticle_first_order_factorization Hs A f

/-- **Symmetric two-particle sector factorization**:
on `Sym² H`, the sector derivation `dΓ(A)` is `id ∨ A + A ∨ id`. -/
theorem dGammaSector_twoParticle_factorization (Hs : IPSpace)
    (A : Hs.carrier →ₗ[ℂ] Hs.carrier) (x : sector (bosonicProj Hs 2)) :
    ((dGammaSector Hs A 2 x : sector (bosonicProj Hs 2)) : (Hs.pow 2).carrier) =
      twoParticleProductSum Hs (LinearMap.id : Hs.carrier →ₗ[ℂ] Hs.carrier) A
        (x : (Hs.pow 2).carrier) := by
  rw [dGammaSector_apply, ← twoParticleProductSum_eq_dGammaSum]

/-- **Symmetric Fock two-particle level factorization**:
the two-particle coordinate of the assembled Fock derivation `dΓ(A)` factors as
`id ∨ A + A ∨ id` on `Sym² H`. -/
theorem dGammaBosonicFockOp_twoParticle_factorization (Hs : IPSpace)
    (A : Hs.carrier →ₗ[ℂ] Hs.carrier) (x : bosonicFockFin Hs) :
    (((dGammaBosonicFockOp Hs A x : bosonicFock Hs) 2 :
        sector (bosonicProj Hs 2)) : (Hs.pow 2).carrier) =
      twoParticleProductSum Hs (LinearMap.id : Hs.carrier →ₗ[ℂ] Hs.carrier) A
        (bosonicCoords Hs x 2 : (Hs.pow 2).carrier) := by
  rw [dGammaBosonicFockOp_coe, ← twoParticleProductSum_eq_dGammaSum]

end

end BookProof.YangMillsTwoParticleFactor
