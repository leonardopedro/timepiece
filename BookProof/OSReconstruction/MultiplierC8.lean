import Mathlib
import BookProof.OSReconstruction.ContinuumManifest
import BookProof.OSReconstruction.MultiplierSelfAdjoint
import BookProof.OSReconstruction.OneParticleBridge

/-!
# A concrete witness for `C8`: the multiplier model

`cftproof.md` **C8** asks to "reconstruct and bridge one selected hierarchy", and the acceptance
surface of that item is `ContinuumManifest.C8Diagram` — the five clauses (intertwining,
unitarity, inner products, gap invariance, generator transport) assembled by `c8_diagram`.  Until
now the diagram was a statement *about* a bridge; this module supplies bridges.

Two things are constructed, and they are different in strength:

* **The multiplier model** (`MultiplierSelfAdjoint.MulModel`) packages exactly the data
  `L2Multiplier.osFockBridgeOfMulModel` consumes: the isometry `U : ℋ →ₗᵢ L²(ν)`, its dense
  range, and the multiplier law `U (P τ x) = expFlow τ (U x)`.  From that data
  `MulModel.bridge` is a bridge, so `c8_diagram_mulModel` is the C8 diagram for the model — and
  the accompanying theorems show the two things the model additionally has: the resolvent
  `(λ + H)⁻¹` is a `C7`-shaped `ResolventAt` (`resolventAt_mulModel`) and the transported
  generator is `A = −H` on the resolvent range (`c8_generator_mulModel`).  What is *not*
  constructed is `U` itself: the multiplier law remains the spectral input, as
  `MultiplierSelfAdjoint`'s boundary says.
* **The one-particle sector of the point-evaluation state**
  (`OneParticleBridge.oneParticleBridge`): there `U = evalHphysU` is constructed — it is the
  evaluation functional on the one-dimensional OS Hilbert space — so `c8_closed_oneParticle`
  is a C8 diagram with **no bridge hypothesis at all**.  This is the concrete witness: the
  bundle is not only consistent (`OsFockBridge.id`) but realizable on a state where every field
  of the bridge is a definition.

The distinction is the honest one.  The multiplier model closes C8 *conditionally on its flow*;
the one-particle sector closes it unconditionally, at the price of a one-dimensional Fock space.
-/

namespace BookProof.OSReconstruction

open BookProof.OSReconstruction.ContinuumManifest
open MeasureTheory
open scoped RealInnerProductSpace

noncomputable section

variable {Λ : OSState} {T : TimeTranslation}
variable {X : Type*} [MeasurableSpace X] {ν : Measure X}

/-! ## The multiplier model -/

/-- **The `C8` acceptance diagram for the multiplier model.**  The bridge is
`MulModel.bridge`, built from the model's isometry and multiplier law, so every clause of
`C8Diagram` is an instance of the abstract diagram rather than a new hypothesis. -/
theorem c8_diagram_mulModel (D : MulModel X ν Λ T) : C8Diagram D.bridge :=
  c8_diagram D.bridge

/-- **The `C7` resolvent of the multiplier model is a `ResolventAt`**: the bounded operator
`(λ + H)⁻¹` of `MultiplierSelfAdjoint` is injective with dense range, which is exactly C7's
acceptance shape (and the form `zero_not_resolventAt` forbids from degenerating). -/
def resolventAt_mulModel (D : MulModel X ν Λ T) {lam : ℝ} (hlam : 0 < lam) :
    ResolventAt (Hphys Λ) where
  R := resolventMulModel D hlam
  injective := resolventMulModel_injective D hlam
  dense_range := by
    simpa [DenseRange] using dense_range_resolventMulModel D hlam

/-- **C8's generator clause, concretely for the multiplier model**: on the range of the
resolvent the forward generator of the transfer semigroup exists, and its image is `−H`'s
image.  This is `generatorRight_eq_neg_hamiltonianMulModel` read as the diagram's fifth
clause for the constructed `H`. -/
theorem c8_generator_mulModel (D : MulModel X ν Λ T) {lam : ℝ} (hlam : 0 < lam)
    (a : Hphys Λ) :
    ∃ hz : HasGenRight D.hinv (resolventMulModel D hlam a),
      D.U (generatorRight D.hinv ⟨resolventMulModel D hlam a, hz⟩)
        = -D.U (hamiltonianMulModel D hlam
            ⟨resolventMulModel D hlam a, mem_domain_hamiltonianMulModel D hlam a⟩) :=
  generatorRight_eq_neg_hamiltonianMulModel D hlam a

/-- **`C7` and `C8` together for the multiplier model**: one statement carrying the acceptance
diagram, the constructed resolvent in C7's shape, and the identification `A = −H` of the
generator on the resolvent range. -/
theorem c7_c8_mulModel (D : MulModel X ν Λ T) {lam : ℝ} (hlam : 0 < lam) :
    C8Diagram D.bridge ∧
      (∃ R : ResolventAt (Hphys Λ), R.R = resolventMulModel D hlam) ∧
      (∀ a : Hphys Λ,
        ∃ hz : HasGenRight D.hinv (resolventMulModel D hlam a),
          D.U (generatorRight D.hinv ⟨resolventMulModel D hlam a, hz⟩)
            = -D.U (hamiltonianMulModel D hlam
                ⟨resolventMulModel D hlam a,
                  mem_domain_hamiltonianMulModel D hlam a⟩)) :=
  ⟨c8_diagram_mulModel D, ⟨resolventAt_mulModel D hlam, rfl⟩,
    fun a => c8_generator_mulModel D hlam a⟩

/-! ## The unconditional one-particle witness -/

/-- **`C8` with no bridge hypothesis, on the one-particle sector of the point-evaluation
state**: the identification is `evalHphysU`, which is a definition, and the Fock flow is the
scalar flow it induces. -/
theorem c8_diagram_oneParticle (P : ℝ → Hphys evalZeroState →L[ℝ] Hphys evalZeroState) :
    C8Diagram (oneParticleBridge P) :=
  c8_diagram (oneParticleBridge P)

/-- **The concrete `C8` witness**: a pair `(Q, B)` with `B : OsFockBridge ℝ P Q` satisfying the
whole acceptance diagram, for every transfer semigroup `P` on the point-evaluation state.  No
field of the bridge is assumed — `U`, its density and the intertwining are the evaluation
functional and its consequences. -/
theorem c8_closed_oneParticle (P : ℝ → Hphys evalZeroState →L[ℝ] Hphys evalZeroState) :
    ∃ Q : ℝ → ℝ →L[ℝ] ℝ, ∃ B : OsFockBridge ℝ P Q, C8Diagram B :=
  ⟨oneParticleFlow P, oneParticleBridge P, c8_diagram_oneParticle P⟩

end

end BookProof.OSReconstruction
