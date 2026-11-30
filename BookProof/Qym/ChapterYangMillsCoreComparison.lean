import Mathlib
import BookProof.Qym.ChapterYangMillsAbelianGate
import BookProof.Qym.ChapterYangMillsBandBounds
import BookProof.Qym.ChapterYangMillsGaussSkew
import BookProof.Toolbox.ChapterFockSecondQuantization

/-!
# The one-particle core comparison behind the Yang–Mills Fock Hamiltonian

The `coreBasis` gate chain (`BookProof/YangMillsCoreBasisGates.lean`) states essential
self-adjointness of `dΓ` of the matrix `ymCoreCol e fabc`, whose entries are read through the
`coreRepBasis e` representation of `ymPoly fabc`.  The Fock/`F.11` chain
(`BookProof/Toolbox/ChapterFockSecondQuantization.lean`) states the same objects through
`ymFockCol e fabc`, whose entries are read through the one-particle operator `ymOnePart e fabc`
(a `weylOpDom` of the momentum and magnetic-field operators).  The two matrices are the same
object, and this module proves it:

* `ymHamiltonian_eq_subtype_comp_op` — the Weyl operator `½ Σ π² + ½ Σ B²` is the
  `coreRep` transport of the polynomial `ymPoly`, `ymHamiltonian Φ fabc = (Φ.op (ymPoly fabc))`
  composed with the subtype;
* `ymOnePart_eq_op` — hence `ymOnePart e fabc = (coreRepBasis e).op (ymPoly fabc)` as an
  endomorphism of the `coreBasis` finite-mode domain;
* **`ymCoreCol_eq_ymFockCol`** — `ymCoreCol e fabc = ymFockCol e fabc` for every `fabc`: the
  gate matrix and the Fock matrix are one matrix;
* `ymFockCol_essentiallySelfAdjointOn_core_of_symm` — the symmetric-branch theorem of
  `ChapterYangMillsAbelianGate`, restated in the `ymFockCol` vocabulary the Friedrichs and
  gap chains use.

## What this module does *not* prove, and why

The target recorded in `CONSOLIDATED_PLAN.md` §2026-11-29ab is essential self-adjointness of
`dGammaOp (ymCoreCol ymEnum fabc)` on the **finite-occupation core** `lpFiniteModes Conf` for
*asymmetric* `fabc`, derived from `ym_h_esa`.  That derivation is **not** a core comparison of
two domains inside one Hilbert space, and this module does not claim it:

* `ym_h_esa` is a statement about `ymHamiltonian` on `polyGaussCore (d := 99)` inside
  `L²(ℝ⁹⁹)`;
* `dGammaOp` lives on `Fock = ℓ²(Conf)`, the bosonic occupation-number Fock space;
* the second-quantization lift that consumes `ym_h_esa` (`EsaOneParticle.dGamma_…`) lives on
  `dsCore (fockSectorCore …)`, the ℓ²-direct sum of the **full** (unsymmetrized) tensor powers
  `L²(ℝ⁹⁹)^{⊗n}`.

The last two spaces are not the same space (symmetric versus full tensor Fock), so no transport
along a domain inclusion can relate them.

It is worth recording *why* the comparison cannot be a one-particle statement: the one-particle
cores already coincide.  `finiteModeDomain (coreBasis e) = polyGaussCore (d := 99)` is a theorem
(`finiteModeDomain_coreBasis`), and `ymOnePart_eq_op` below identifies the `F.11` operator with
the `coreRepBasis` transport of `ymPoly`.  So the whole content of the missing step is the Fock
identification: the standard unitary `ℓ²(ℕ →₀ ℕ) ≃ₗᵢ bosonicFock (L2dSpace 99)` together with
the statement that it carries `dGammaOp` to `bosonicFockOp`.

Since this module was written the symmetric-Fock half of that has become a theorem:
`BookProof.YangMillsFockSymmetric.ym_bosonicFock_esa` proves, for **arbitrary** `fabc`,
`EssentiallySelfAdjointOn (bosonicFockDom Hs99 D99) (bosonicFockOp Hs99 D99 (A99 fabc))` — the
second quantization of `ym_h_esa` in the symmetric Fock space — and
`ymFockCol_esa_of_bridge` is the transfer from an intertwining isometry to the occupation
statement.  What is still missing is that isometry and its intertwining law, which needs a
Hilbert tensor-power basis, its symmetrization and an `lp` reindexing that the corpus does not
have; the header of `ChapterYangMillsFockSymmetric` records the three pieces.  For asymmetric
`fabc` the weighted commutator gate is *false* (`not_wCommBound_ymHermCol`), so the gate route
cannot substitute for it.
-/

namespace BookProof.YangMillsCoreComparison

noncomputable section

open BookProof.YangMillsHermite BookProof.YangMillsBandBounds
open BookProof.HermiteProductCore BookProof.FockSecondQuantization BookProof.FarisLavine
open BookProof.YangMillsCoreBasisGates BookProof.Qym.GaussSkew BookProof.NavierStokesFlow

set_option maxHeartbeats 1000000 in
-- unfolding the Weyl operator and the core transport takes more than the default budget
/-- **The Weyl operator is the `coreRep` transport of `ymPoly`.**  Both sides are
`½ • (Σ_m π_m² + Σ_m B_m²)` read on the core: the left through the operator-level
`weylOpDom`, the right through `CoreRep.op` of the polynomial `ymPoly`. -/
theorem ymHamiltonian_eq_subtype_comp_op {D : Submodule ℂ (L2d 99)} (Φ : CoreRep 99 D)
    (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) :
    ymHamiltonian Φ fabc = D.subtype.comp (Φ.op (ymPoly fabc)) := by
  simp only [ymHamiltonian, YangMillsFriedrichs.weylOp, YangMillsFriedrichs.weylOpDom,
    ymPoly, piOps, magOps, YangMillsAbelianEsa.ymMomIdx, coreRep_op_smul,
    coreRep_op_add, coreRep_op_sum, ← Module.End.mul_eq_comp, coreRep_op_mul]

/-- **The `F.11` one-particle operator is the `coreRepBasis` transport of `ymPoly`.** -/
theorem ymOnePart_eq_op (e : ℕ ≃ (Fin 99 →₀ ℕ)) (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) :
    ymOnePart e fabc = (coreRepBasis e).op (ymPoly fabc) := by
  refine LinearMap.ext fun x => Subtype.ext ?_
  rw [coe_ymOnePart, ymHamiltonian_eq_subtype_comp_op]
  rfl

/-- **The gate matrix and the Fock matrix are one matrix.**  `ymCoreCol` (the `coreBasis`
coordinates of `ChapterYangMillsCoreBasisGates`) and `ymFockCol` (the matrix of the one-particle
operator on the finite-mode domain, used by the Friedrichs and gap chains) have the same entries
for every enumeration and every `fabc`. -/
theorem ymCoreCol_eq_ymFockCol (e : ℕ ≃ (Fin 99 →₀ ℕ))
    (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) :
    ymCoreCol e fabc = ymFockCol e fabc := by
  simp only [ymCoreCol, ymFockCol, ymOnePart_eq_op]

/-- **The symmetric-branch `coreBasis` theorem in `ymFockCol` form.**  For structure constants
symmetric in the last two colour slots, the second quantization of the `F.11` one-particle
operator is essentially self-adjoint on the finite-occupation core, with no hypothesis left. -/
theorem ymFockCol_essentiallySelfAdjointOn_core_of_symm
    (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) (hsym : ∀ a b c, fabc a b c = fabc a c b) :
    EssentiallySelfAdjointOn (lpFiniteModes Conf)
      (dGammaOp (ymFockCol BookProof.YangMillsCoreBasisGates.ymEnum fabc)) := by
  rw [← ymCoreCol_eq_ymFockCol]
  exact BookProof.YangMillsAbelianGate.ymCoreCol_essentiallySelfAdjointOn_core_of_symm fabc hsym

end

end BookProof.YangMillsCoreComparison
