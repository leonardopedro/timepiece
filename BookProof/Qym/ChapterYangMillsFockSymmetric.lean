import Mathlib
import BookProof.Qym.ChapterYangMillsNonAbelianEsa
import BookProof.Qym.ChapterYangMillsCoreComparison
import BookProof.Toolbox.ChapterFockStatisticsEsa
import BookProof.ChapterGraphCoreTransfer

/-!
# Yang–Mills on the symmetric Fock space, and the one identification still missing

`BookProof.YangMillsNonAbelianEsa.ym_h_esa` proves the one-particle Yang–Mills Hamiltonian
`H₁ = ½ Σ π² + ½ Σ B²` essentially self-adjoint on the Gauss-polynomial core, for **arbitrary**
real `fabc` — the asymmetric case included.  This module second-quantizes that statement in the
symmetric Fock space, which is the model `BookProof.FockStatistics.bosonicFock_esa` handles with
no gate hypothesis, and then states exactly what is missing to move the conclusion to the
occupation-number picture used by the gate chapters.

## What is proved here

* **`ym_bosonicFock_esa`** — for every `fabc`, `dΓ(H₁)` is essentially self-adjoint on the
  finite-particle domain of the **symmetric** Fock space over `L²(ℝ⁹⁹)`.  No gate, no symmetry of
  `fabc`, nothing beyond `ym_h_esa`.  The proof is the instantiation of `bosonicFock_esa` at
  `Hs99`, `D99`, `A99`; the one-particle inputs are `ym_h_esa`, `ymHamiltonian_symmetricOn` and
  `polyGaussCore_dense`.
* **`ymFockCol_esa_of_bridge`** — the transfer: if an isometric isomorphism
  `ℓ²(Conf) ≃ₗᵢ bosonicFock (L2dSpace 99)` carries the constructed operator to the symmetric-Fock
  one on the pushed domain, then the occupation-picture statement
  `EssentiallySelfAdjointOn (lpFiniteModes Conf) (dGammaOp (ymFockCol e fabc))` holds.

## What is **not** proved here

The isometry itself, `ℓ²(Conf) ≃ₗᵢ bosonicFock (L2dSpace 99)`, together with its intertwining
law.  Two different Hilbert spaces are involved — `dGammaOp` lives on `ℓ²(Conf)` (occupation
numbers), `bosonicFockOp` on the `ℓ²` direct sum of the *symmetric* tensor sectors — so neither a
domain inclusion nor a graph-norm comparison can move between them.  Building that isometry needs
three pieces the corpus does not have: an orthonormal basis of `H^{⊗n}` indexed by
`Fin n → modes` (`IPSpace.pow` is the *algebraic* tensor power carrying a norm), the symmetrization
that quotients it to multisets, and the `lp` reindexing `Conf ≃ Σ n, {α // α.degree = n}`.  Until
those exist the occupation statement has no route from `ym_h_esa`, and the weighted gate that
would give one is false for asymmetric `fabc` (`not_wCommBound_ymHermCol`).

Everything here is `sorry`-free and `axiom`-free.
-/

namespace BookProof.YangMillsFockSymmetric

open BookProof.FarisLavine BookProof.FockStatistics BookProof.YangMillsNonAbelianEsa
open BookProof.HermiteProductCore BookProof.YangMillsHermite BookProof.FockSecondQuantization
open BookProof.NavierStokesFlow BookProof.GraphCore BookProof.SecondQuantizationCore

noncomputable section

/-- The one-particle space of the Yang–Mills enclosure: `L²(ℝ⁹⁹)`.  Named so that the wholesale
type of the Fock space stays out of every statement below. -/
def Hs99 : BookProof.TensorCore.IPSpace := L2dSpace 99

/-- The one-particle core: the Gauss-polynomial core. -/
def D99 : Submodule ℂ Hs99.carrier := polyGaussCore (d := 99)

/-- The one-particle Yang–Mills Hamiltonian at structure constants `fabc`. -/
def A99 (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) : D99 →ₗ[ℂ] Hs99.carrier :=
  ymHamiltonian (coreRepPoly 99) fabc

instance : CompleteSpace Hs99.carrier := by
  change CompleteSpace (L2d 99)
  infer_instance

set_option maxHeartbeats 4000000 in
/-- **The second-quantized Yang–Mills Hamiltonian is essentially self-adjoint on the symmetric
Fock space, for arbitrary structure constants.**  The one-particle input is `ym_h_esa`; the
symmetric lift `bosonicFock_esa` needs no gate, so nothing about `fabc` enters beyond the
one-particle statement. -/
theorem ym_bosonicFock_esa (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) :
    EssentiallySelfAdjointOn (bosonicFockDom Hs99 D99) (bosonicFockOp Hs99 D99 (A99 fabc)) :=
  bosonicFock_esa (A99 fabc) polyGaussCore_dense
    (ymHamiltonian_symmetricOn (coreRepPoly 99) fabc) (ym_h_esa fabc)

/-- **The transfer the missing identification would feed.**  If an isometric isomorphism
`U : ℓ²(Conf) ≃ₗᵢ bosonicFock Hs99` pushes `lpFiniteModes Conf` to a domain on which the pushed
`dGammaOp (ymFockCol e fabc)` is the symmetric-Fock operator of `ym_bosonicFock_esa`, then the
occupation-picture statement follows — from `ym_h_esa` alone, with no symmetry on `fabc`.

`hpush` is the only hypothesis.  It is the intertwining law, and it is exactly what the missing
isometry (see the module header) would supply; it is *not* derivable from the band calculus,
because for asymmetric `fabc` the commutator gate is a theorem's negation
(`not_wCommBound_ymHermCol`). -/
theorem ymFockCol_esa_of_bridge (e : ℕ ≃ (Fin 99 →₀ ℕ)) (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ)
    (U : Fock ≃ₗᵢ[ℂ] bosonicFock Hs99)
    (hpush : EssentiallySelfAdjointOn
      (pushDom U.toLinearIsometry (lpFiniteModes Conf))
      (pushOp U.toLinearIsometry (dGammaOp (ymFockCol e fabc)))) :
    EssentiallySelfAdjointOn (lpFiniteModes Conf) (dGammaOp (ymFockCol e fabc)) :=
  essentiallySelfAdjointOn_of_pushOp U.toLinearIsometry _ hpush

end

end BookProof.YangMillsFockSymmetric
