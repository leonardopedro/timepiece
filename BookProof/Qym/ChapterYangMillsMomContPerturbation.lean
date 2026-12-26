import BookProof.Qym.ChapterYangMillsMomCont
import BookProof.Qym.ChapterYangMillsFockAlgebra
import BookProof.Phi4.ChapterScalarAmplitudeDefect

/-!
# Continuous-momentum perturbation algebra (`Y17` start)

This module records the first piece of the unbounded `SU(2)` perturbation
program on `polyGaussCore (d := 3 + 3 Nc)`: the core one-particle operators of
the free Hamiltonian `h₀` and the unit-coupling quartic interaction `V₄`, and
the Fock-space Lie-homomorphism identity
`[dΓ(h₀), dΓ(V₄)] = dΓ([h₀, V₄])` on the completed bosonic Fock domain.

It is an algebraic identity only.  The Duhamel/Dyson `O(g²)` and `O(g⁴)`
remainder bounds on unbounded `polyGaussCore` operators remain open.
-/

namespace BookProof.YangMillsMomContPerturbation

open BookProof.YangMillsMomCont
open BookProof.YangMillsHermite
open BookProof.YangMillsFriedrichs BookProof.YangMillsNonAbelianEsa
open BookProof.HermiteProductCore BookProof.SecondQuantizationCore
open BookProof.FockStatistics BookProof.TensorCore
open BookProof.Phi4 BookProof.Phi4.Model BookProof.EsaClosure
open BookProof.ChapterStoneResolvent BookProof.FarisLavine
open intervalIntegral

noncomputable section

abbrev HsMC (Nc : ℕ) : BookProof.TensorCore.IPSpace := L2dSpace (3 + 3 * Nc)
abbrev DMC (Nc : ℕ) : Submodule ℂ (L2d (3 + 3 * Nc)) :=
  polyGaussCore (d := 3 + 3 * Nc)

/-- The core operator of the free continuous-momentum Yang–Mills Hamiltonian `h₀`. -/
def ymMomContFreeCoreOp (Nc : ℕ) (g : ℝ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) :
    DMC Nc →ₗ[ℂ] DMC Nc :=
  weylOpDom
    (fun m => (coreRepPoly (3 + 3 * Nc)).op
      (momOp ((ymMomContModel Nc g fabc).momentum m)))
    (fun q => (coreRepPoly (3 + 3 * Nc)).op (mulOp (freeForm Nc q)))

/-- The core operator of the unit-coupling quartic interaction `V₄`. -/
def ymMomContQuarticCoreOp (Nc : ℕ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) :
    DMC Nc →ₗ[ℂ] DMC Nc :=
  weylOpDom (fun i : Fin 0 => i.elim0)
    (fun q => (coreRepPoly (3 + 3 * Nc)).op (mulOp (unitCommForm Nc fabc q)))

/-- The completed Fock lift of the free core operator `h₀`. -/
def ymMomContFreeFock (Nc : ℕ) (g : ℝ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) :
    hbosonicFockDom (HsMC Nc) (DMC Nc) →ₗ[ℂ] hbosonicFock (HsMC Nc) :=
  hbosonicFockOp (HsMC Nc) (DMC Nc)
    ((DMC Nc).subtype.comp (ymMomContFreeCoreOp Nc g fabc))

/-- The completed Fock lift of the quartic core operator `V₄`. -/
def ymMomContQuarticFock (Nc : ℕ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) :
    hbosonicFockDom (HsMC Nc) (DMC Nc) →ₗ[ℂ] hbosonicFock (HsMC Nc) :=
  hbosonicFockOp (HsMC Nc) (DMC Nc)
    ((DMC Nc).subtype.comp (ymMomContQuarticCoreOp Nc fabc))

set_option maxHeartbeats 1000000 in
-- unfolding the core abbreviation in the domain type needs extra beats
theorem ymMomContFreeFock_mem_dom (Nc : ℕ) (g : ℝ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ)
    (Φ : hbosonicFockDom (HsMC Nc) (DMC Nc)) :
    ymMomContFreeFock Nc g fabc Φ ∈ hbosonicFockDom (HsMC Nc) (DMC Nc) :=
  hbosonicFockOp_mem_dom (Hs := HsMC Nc) (D := DMC Nc)
    (ymMomContFreeCoreOp Nc g fabc) Φ

set_option maxHeartbeats 1000000 in
-- unfolding the core abbreviation in the domain type needs extra beats
theorem ymMomContQuarticFock_mem_dom (Nc : ℕ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ)
    (Φ : hbosonicFockDom (HsMC Nc) (DMC Nc)) :
    ymMomContQuarticFock Nc fabc Φ ∈ hbosonicFockDom (HsMC Nc) (DMC Nc) :=
  hbosonicFockOp_mem_dom (Hs := HsMC Nc) (D := DMC Nc)
    (ymMomContQuarticCoreOp Nc fabc) Φ

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
-- the completed Fock lifts unfold through the sector sum form
/-- **Fock-space commutator lift on the continuous-momentum model**:
`[dΓ(h₀), dΓ(V₄)] = dΓ([h₀, V₄])` on the completed bosonic Fock domain. -/
theorem ymMomContFock_comm_free_quartic (Nc : ℕ) (g : ℝ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ)
    (Φ : hbosonicFockDom (HsMC Nc) (DMC Nc)) :
    ymMomContFreeFock Nc g fabc
        ⟨ymMomContQuarticFock Nc fabc Φ,
          ymMomContQuarticFock_mem_dom Nc fabc Φ⟩
      - ymMomContQuarticFock Nc fabc
        ⟨ymMomContFreeFock Nc g fabc Φ,
          ymMomContFreeFock_mem_dom Nc g fabc Φ⟩
      = hbosonicFockOp (HsMC Nc) (DMC Nc)
          ((DMC Nc).subtype.comp
            ((ymMomContFreeCoreOp Nc g fabc).comp (ymMomContQuarticCoreOp Nc fabc) -
              (ymMomContQuarticCoreOp Nc fabc).comp
                (ymMomContFreeCoreOp Nc g fabc))) Φ := by
  simpa only [ymMomContFreeFock, ymMomContQuarticFock] using
    hbosonicFockOp_comm (Hs := HsMC Nc) (D := DMC Nc)
      (ymMomContFreeCoreOp Nc g fabc)
      (ymMomContQuarticCoreOp Nc fabc) Φ

set_option maxHeartbeats 1000000 in
-- the core operator split goes through the subtype coercion and the form split
/-- **Operator-level perturbation split on the core**: the core operator of the
free Hamiltonian plus `g²` times the core operator of `V₄` is exactly the core
restriction of `ymMomContModel.innerHam`. -/
theorem ymMomCont_coreOp_add_g_sq_eq_innerHam (Nc : ℕ) (g : ℝ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) :
    (DMC Nc).subtype.comp
        (ymMomContFreeCoreOp Nc g fabc +
          ((g ^ 2 : ℝ) : ℂ) • ymMomContQuarticCoreOp Nc fabc)
      = (ymMomContModel Nc g fabc).innerHam := by
  refine LinearMap.ext fun x => ?_
  have happly : ((DMC Nc).subtype.comp
        (ymMomContFreeCoreOp Nc g fabc +
          ((g ^ 2 : ℝ) : ℂ) • ymMomContQuarticCoreOp Nc fabc)) x =
      ymMomContFreeHam Nc g fabc x +
        ((g ^ 2 : ℝ) : ℂ) • ymMomContQuarticHam Nc fabc x := by
    simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smul_apply,
      Submodule.subtype_apply, Submodule.coe_add, Submodule.coe_smul_of_tower]
    rfl
  rw [happly]
  exact (DFunLike.congr_fun
    (ymMomCont_innerHam_eq_free_add_g_sq_quartic Nc g fabc) x).symm

theorem ymMomContFreeCoreOp_symmetricOn (Nc : ℕ) (g : ℝ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) :
    SymmetricOn (DMC Nc)
      ((DMC Nc).subtype.comp (ymMomContFreeCoreOp Nc g fabc)) := by
  unfold ymMomContFreeCoreOp
  apply weylOpDom_symmetricOn
  · intro i
    exact (coreRepPoly (3 + 3 * Nc)).symmetricOn_op
      (momOp_polySym ((ymMomContModel Nc g fabc).momentum i))
  · intro q
    exact (coreRepPoly (3 + 3 * Nc)).symmetricOn_op
      (mulOp_polySym (realCoeff_crossForm Nc
        (finProdFinEquiv.symm q).1 (finProdFinEquiv.symm q).2))

theorem ymMomContQuarticCoreOp_symmetricOn (Nc : ℕ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) :
    SymmetricOn (DMC Nc)
      ((DMC Nc).subtype.comp (ymMomContQuarticCoreOp Nc fabc)) := by
  unfold ymMomContQuarticCoreOp
  apply weylOpDom_symmetricOn
  · intro i
    exact i.elim0
  · intro q
    exact (coreRepPoly (3 + 3 * Nc)).symmetricOn_op
      (mulOp_polySym (realCoeff_commForm Nc 1 fabc
        (finProdFinEquiv.symm q).1 (finProdFinEquiv.symm q).2))

/-! ## Unbounded Stone-flow Duhamel state error (`Y17` continuation) -/

/-- **Unbounded Duhamel state error bound on `ymMomContModel`**: there is a
self-adjoint extension `T` of the continuous-momentum inner Hamiltonian with
Stone flow `t ↦ T.stoneU t`, and for any differentiable curve `w` in `T.domain`
with continuous defect `r(s) = w'(s) + i T w(s)`,
`‖T.stoneU t ψ - w t‖ ≤ ‖ψ - w 0‖ + ∫₀ᵗ ‖r s‖ ds`.
This is the unbounded identity behind the `O(g²)` / `O(g⁴)` remainder estimates;
it uses no bounded-CLM restriction on the perturbation. -/
theorem ymMomCont_exists_unbounded_duhamel_state_error (Nc : ℕ) (g : ℝ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) :
    ∃ T : UnboundedSelfAdjoint (L2d (3 + 3 * Nc)),
      IsSelfAdjointExtension (ymMomContModel Nc g fabc).innerHam T.op ∧
        ∀ {ψ : L2d (3 + 3 * Nc)} {t : ℝ}, 0 ≤ t →
          ∀ {w w' r : ℝ → L2d (3 + 3 * Nc)}
            (hw_dom : ∀ s ∈ Set.uIcc 0 t, w s ∈ T.domain)
            (hw_deriv : ∀ s ∈ Set.uIcc 0 t, HasDerivAt w (w' s) s)
            (hr_eq : ∀ s (hs : s ∈ Set.uIcc 0 t),
              r s = w' s + Complex.I • T.op ⟨w s, hw_dom s hs⟩)
            (hr_cont : ContinuousOn r (Set.uIcc 0 t)),
          ‖T.stoneU t ψ - w t‖ ≤ ‖ψ - w 0‖ + ∫ s in (0 : ℝ)..t, ‖r s‖ := by
  obtain ⟨T, _U, hT, _hU⟩ := ymMomCont_inner_flow Nc g fabc
  refine ⟨T, hT, ?_⟩
  intro ψ t ht w w' r hw_dom hw_deriv hr_eq hr_cont
  exact duhamel_state_error_bound T ht hw_dom hw_deriv hr_eq hr_cont ψ

end

end BookProof.YangMillsMomContPerturbation
