import BookProof.OSReconstruction.ReflectionKernel

/-!
# Rest-frame restriction of a translation-invariant OS state (EF3)

Plan: `cftproof.md`, gate `EF3` — "the rest-frame restriction
`ω₀ = ω|_{𝔄₀}` with `𝔄₀ = {A | U(a) A U(a)^* = A}` is positive and preserves
every OS form on `𝔄₀`".

An abstract spatial-translation action `S : SpatialTranslation` on the
observable algebra is a linear algebra endomorphism for each `a : Fin 3 → ℝ`.
It preserves multiplication and the identity, and it commutes with the time
reflection `thetaObs`.  The translation-invariant observables form the
subalgebra `restFrameAlgebra S`.  The restriction of a state `ω` to this
subalgebra is `restFrameFunctional S ω`.  Positivity, time-reflection
invariance, OS positivity, and symmetry of the OS form all restrict without
extra hypotheses.

This file does not construct `S` for a specific model.  It proves the
restriction step that applies to any model with such an action.
-/

noncomputable section

namespace BookProof.OSReconstruction

open BookProof.ReflectionPositivity

/-- A spatial-translation action on the observable algebra. -/
structure SpatialTranslation where
  /-- Linear action of a spatial shift on observables. -/
  toFun : (Fin 3 → ℝ) → (Observable →ₗ[ℝ] Observable)
  /-- The zero shift is the identity. -/
  map_zero : toFun 0 = LinearMap.id
  /-- Shifts preserve multiplication. -/
  map_mul : ∀ a F G, toFun a (F * G) = toFun a F * toFun a G
  /-- Shifts preserve the unit. -/
  map_one : ∀ a, toFun a (1 : Observable) = 1
  /-- Shifts commute with time reflection. -/
  commute_theta : ∀ a F, thetaObs (toFun a F) = toFun a (thetaObs F)

/-- An observable is invariant under all spatial shifts when `S a F = F`. -/
def IsSpatialInvariant (S : SpatialTranslation) (F : Observable) : Prop :=
  ∀ a, S.toFun a F = F

theorem isSpatialInvariant_add (S : SpatialTranslation) {F G : Observable}
    (hF : IsSpatialInvariant S F) (hG : IsSpatialInvariant S G) :
    IsSpatialInvariant S (F + G) := by
  intro a
  rw [map_add, hF a, hG a]

theorem isSpatialInvariant_zero (S : SpatialTranslation) :
    IsSpatialInvariant S (0 : Observable) := by
  intro a
  rw [map_zero]

theorem isSpatialInvariant_mul (S : SpatialTranslation) {F G : Observable}
    (hF : IsSpatialInvariant S F) (hG : IsSpatialInvariant S G) :
    IsSpatialInvariant S (F * G) := by
  intro a
  rw [S.map_mul, hF a, hG a]

theorem isSpatialInvariant_one (S : SpatialTranslation) :
    IsSpatialInvariant S (1 : Observable) := by
  intro a
  exact S.map_one a

theorem isSpatialInvariant_algebraMap (S : SpatialTranslation) (c : ℝ) :
    IsSpatialInvariant S (algebraMap ℝ Observable c) := by
  intro a
  rw [Algebra.algebraMap_eq_smul_one, map_smul, S.map_one]

/-- The translation-invariant observables form an `ℝ`-subalgebra. -/
def restFrameAlgebra (S : SpatialTranslation) : Subalgebra ℝ Observable where
  carrier := {F | IsSpatialInvariant S F}
  add_mem' := fun hF hG => isSpatialInvariant_add S hF hG
  zero_mem' := isSpatialInvariant_zero S
  one_mem' := isSpatialInvariant_one S
  mul_mem' := fun hF hG => isSpatialInvariant_mul S hF hG
  algebraMap_mem' := isSpatialInvariant_algebraMap S

theorem isSpatialInvariant_thetaObs (S : SpatialTranslation) {F : Observable}
    (hF : IsSpatialInvariant S F) :
    IsSpatialInvariant S (thetaObs F) := by
  intro a
  rw [← S.commute_theta a F, hF a]

/-- The restriction of a linear functional to the translation-invariant algebra. -/
def restFrameFunctional (S : SpatialTranslation) (ω : LinearFunctional) :
    restFrameAlgebra S →ₗ[ℝ] ℝ where
  toFun F := ω.toFun (F : Observable)
  map_add' F G := by
    change ω.toFun ((F : Observable) + (G : Observable)) = _
    exact ω.map_add _ _
  map_smul' c F := by
    change ω.toFun (c • (F : Observable)) = c • ω.toFun (F : Observable)
    simpa [smul_eq_mul] using ω.map_smul c (F : Observable)

/-- The restricted functional keeps time-reflection invariance. -/
theorem restFrameFunctional_theta (S : SpatialTranslation) (ω : LinearFunctional)
    (F : restFrameAlgebra S) :
    restFrameFunctional S ω
      (⟨thetaObs (F : Observable), isSpatialInvariant_thetaObs S F.property⟩ :
        restFrameAlgebra S) = restFrameFunctional S ω F := by
  change ω.toFun (thetaObs (F : Observable)) = ω.toFun (F : Observable)
  exact ω.map_theta (F : Observable)

/-- Positivity restricts to the translation-invariant algebra. -/
theorem restFrameFunctional_positive (S : SpatialTranslation) (ω : LinearFunctional)
    (hpos : IsPositiveFunctional (fun F => ω.toFun F))
    (F : restFrameAlgebra S) :
    0 ≤ restFrameFunctional S ω (F * F) := by
  change 0 ≤ ω.toFun ((F : Observable) * (F : Observable))
  exact hpos _

/-- Reflection positivity restricts to the translation-invariant algebra. -/
theorem restFrameFunctional_reflectionPositive (S : SpatialTranslation)
    (ω : LinearFunctional)
    (hRP : IsReflectionPositive (fun F => ω.toFun F))
    (F : restFrameAlgebra S) :
    0 ≤ restFrameFunctional S ω
      (⟨thetaObs (F : Observable) * (F : Observable),
        isSpatialInvariant_mul S (isSpatialInvariant_thetaObs S F.property) F.property⟩ :
          restFrameAlgebra S) := by
  change 0 ≤ osForm (fun G => ω.toFun G) (F : Observable) (F : Observable)
  exact hRP (F : Observable)

/-- The OS form stays symmetric on the translation-invariant algebra. -/
theorem restFrameFunctional_osForm_symm (S : SpatialTranslation)
    (ω : LinearFunctional) (F G : restFrameAlgebra S) :
    restFrameFunctional S ω
      (⟨thetaObs (F : Observable) * (G : Observable),
        isSpatialInvariant_mul S (isSpatialInvariant_thetaObs S F.property) G.property⟩ :
          restFrameAlgebra S) =
    restFrameFunctional S ω
      (⟨thetaObs (G : Observable) * (F : Observable),
        isSpatialInvariant_mul S (isSpatialInvariant_thetaObs S G.property) F.property⟩ :
          restFrameAlgebra S) := by
  change ω.toFun (thetaObs (F : Observable) * (G : Observable)) =
    ω.toFun (thetaObs (G : Observable) * (F : Observable))
  exact osForm_symm (fun H => ω.map_theta H) (F : Observable) (G : Observable)

end BookProof.OSReconstruction
