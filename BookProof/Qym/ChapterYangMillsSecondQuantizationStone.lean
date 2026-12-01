import BookProof.Qym.ChapterYangMillsSecondQuantizationBridge
import BookProof.Qym.ChapterYangMillsFockSymmetric
import BookProof.Toolbox.ChapterStoneBridge

/-!
# The unbounded bridge: `dΓ(A) = d/dt Γ(e^{-itA})|_{t=0}` from Stone's theorem

`BookProof.SecondQuantRoute.hasDerivAt_gammaExp` proves the sum/product bridge
`dΓ(A) = d/dt Γ(e^{tA})|_{t=0}` for a **bounded** one-particle operator `A`, where `e^{tA}` is
`NormedSpace.exp` in the Banach algebra of bounded operators.  The Yang–Mills operator `A99` is
unbounded, so that is not its exponential: what generates the dynamics of an unbounded
self-adjoint operator is the **strongly continuous one-parameter unitary group** `U t = e^{-itA}`
of Stone's theorem, which the corpus proves in full generality
(`BookProof.ChapterStoneTheorem`, packaged as `BookProof.StoneBridge.IsStoneFlow`).

This module replaces `exp` by that group.  The price is that the group is differentiable only on
the domain: `t ↦ U t v` has derivative `-i A v` at `0` for `v` in the domain of `A` and is not
differentiable elsewhere.  Hence the bridge is proved on the **domain sector**: the
`n`-particle vectors in `D^{⊗n}`, where every slot carries a domain vector.

## Contents

* **`GammaProd_hasDerivAt_dom`** — the core-bridge: for a family of one-particle operators
  `B t` with `B 0 = 1` whose action on the *core* `D` has derivative `B'` at `0`, the curve
  `t ↦ Γ(B t)⁽ⁿ⁾ x` has derivative `dΓ(B')⁽ⁿ⁾ x` at `0` for every `x` in the domain sector
  `D^{⊗n} → H^{⊗n}`.  This is `GammaProd_hasDerivAt` with the differentiability hypothesis
  weakened from all vectors to the core — exactly what an unbounded generator can supply.
* **`GammaProd_stoneFlow_hasDerivAt`** — the bridge for a Stone flow: if `U` solves the
  Schrödinger equation for the self-adjoint `T` on its domain, and `T` extends the core operator
  `Hc`, then for every `n` and every `x` in the domain sector,
  `HasDerivAt (fun t => Γ(U t)⁽ⁿ⁾ x) (dΓ(-i A)⁽ⁿ⁾ x) 0`, for any linear extension `A` of `Hc`.
* **`yangMills_stone_gammaBridge`** — the instantiation at the `99`-mode Yang–Mills space: from
  `ym_h_esa` (essential self-adjointness of `A99`) Stone's theorem produces the unitary group and
  the bridge holds on the domain sector at every particle number.

## Honest boundaries

* The extension `A'` of the core operator `A99` is a **hypothesis**, not a construction: the
  algebraic sum form `dΓ` consumes a linear map on the whole one-particle space, and the choice of
  extension is immaterial on the domain sector (all slots are domain vectors) — the same
  convention as `BookProof.SecondQuant99`.  Extending a linear map off a submodule needs a
  complement, which Mathlib does not provide for a non-closed core.
* The statement is on the **domain sector** of the algebraic tensor power, not on the closed
  `n`-particle space: away from the domain the curve `t ↦ U t v` is not differentiable at `0`
  (Stone's theorem gives a generator only on its domain), so no bridge statement can hold there.
* The flow `U` produced at `A99` acts on the one-particle space `L²(ℝ⁹⁹)`; assembling it into a
  flow on the symmetric Fock space is the separate `bosonicFock` statement
  (`ym_bosonicFock_esa` gives the essential self-adjointness there), which is not carried out
  here.

Nothing is assumed: the module contains no `axiom` and no `sorry`.
-/

namespace BookProof.SecondQuantStone

open scoped TensorProduct Topology
open BookProof.TensorCore BookProof.SecondQuantSum BookProof.SecondQuantRoute
open BookProof.StoneBridge BookProof.ChapterStoneResolvent

noncomputable section

/-! ## The bridge on a core -/

variable (Hs : BookProof.TensorCore.IPSpace) (D : Submodule ℂ Hs.carrier)

/-- **`Γ` differentiates to `dΓ` on the core.**  For a family of one-particle operators with
`B 0 = 1` whose action on the core `D` has derivative `B' v` at `0`, the product form `Γ(B t)⁽ⁿ⁾`
has derivative the sum form `dΓ(B')⁽ⁿ⁾` at `0`, on every vector of the domain sector `D^{⊗n}`. -/
theorem GammaProd_hasDerivAt_dom (B : ℝ → Hs.carrier →ₗ[ℂ] Hs.carrier)
    (B' : Hs.carrier →ₗ[ℂ] Hs.carrier) (hB0 : B 0 = LinearMap.id)
    (hB : ∀ v : D, HasDerivAt (fun t : ℝ => B t (v : Hs.carrier)) (B' (v : Hs.carrier)) 0) :
    ∀ (n : ℕ) (y : ((domSpace Hs D).pow n).carrier),
      HasDerivAt (fun t : ℝ => GammaProd Hs (B t) n (inclPow Hs D n y))
        (dGammaSum Hs B' n (inclPow Hs D n y)) 0
  | 0, y => by
      have hconst : (fun t : ℝ => GammaProd Hs (B t) 0 (inclPow Hs D 0 y)) = fun _ => y := by
        funext t
        exact GammaProd_id_apply Hs 0 y
      rw [hconst, dGammaSum_zero]
      exact hasDerivAt_const (x := (0 : ℝ)) y
  | n + 1, y => by
      refine TensorProduct.induction_on y ?_ ?_ ?_
      · have hzero : (fun t : ℝ => GammaProd Hs (B t) (n + 1) (inclPow Hs D (n + 1) 0))
            = fun _ => (0 : (Hs.pow (n + 1)).carrier) := by
          funext t
          simp
        rw [hzero]
        simpa using hasDerivAt_const (x := (0 : ℝ)) (c := (0 : (Hs.pow (n + 1)).carrier))
      · intro a b
        have h := hasDerivAt_tmul (Hs := Hs)
          (u := fun t : ℝ => B t a.1)
          (v := fun t : ℝ => GammaProd Hs (B t) n (inclPow Hs D n b))
          (hu := hB a) (hv := GammaProd_hasDerivAt_dom B B' hB0 hB n b)
        have hfun : (fun t : ℝ => GammaProd Hs (B t) (n + 1)
              (inclPow Hs D (n + 1) (a ⊗ₜ[ℂ] b)))
            = fun t : ℝ => B t a.1 ⊗ₜ[ℂ] GammaProd Hs (B t) n
                (inclPow Hs D n b) := by
          funext t
          rw [inclPow_tmul]
          rfl
        have hval : B' a.1 ⊗ₜ[ℂ] (GammaProd Hs (B 0) n (inclPow Hs D n b))
              + B 0 a.1 ⊗ₜ[ℂ] dGammaSum Hs B' n (inclPow Hs D n b)
            = dGammaSum Hs B' (n + 1) (inclPow Hs D (n + 1) (a ⊗ₜ[ℂ] b)) := by
          rw [inclPow_tmul, hB0, GammaProd_id_apply, dGammaSum_tmul]
          rfl
        rw [hval] at h
        rw [hfun]
        exact h
      · intro u v hu hv
        have h := hu.add hv
        have hfun : (fun t : ℝ => GammaProd Hs (B t) (n + 1)
              (inclPow Hs D (n + 1) (u + v)))
            = fun t : ℝ => GammaProd Hs (B t) (n + 1) (inclPow Hs D (n + 1) u)
                + GammaProd Hs (B t) (n + 1) (inclPow Hs D (n + 1) v) := by
          funext t
          have h1 : (inclPow Hs D (n + 1)) (u + v)
              = (inclPow Hs D (n + 1)) u + (inclPow Hs D (n + 1)) v := map_add _ _ _
          rw [h1]
          exact map_add _ _ _
        have hval : dGammaSum Hs B' (n + 1) (inclPow Hs D (n + 1) u)
              + dGammaSum Hs B' (n + 1) (inclPow Hs D (n + 1) v)
            = dGammaSum Hs B' (n + 1) (inclPow Hs D (n + 1) (u + v)) := by
          have h1 : (inclPow Hs D (n + 1)) (u + v)
              = (inclPow Hs D (n + 1)) u + (inclPow Hs D (n + 1)) v := map_add _ _ _
          rw [h1]
          exact (map_add _ _ _).symm
        rw [hval] at h
        rw [hfun]
        exact h

/-! ## The bridge from a Stone flow -/

section Stone

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- The one-particle space as a bundled `IPSpace`, which is what the tensor chapters consume. -/
def ipSpaceOf : BookProof.TensorCore.IPSpace where
  carrier := F

/-- A Stone flow read as a family of one-particle linear maps, which is what `Γ` consumes. -/
def stoneMap (U : ℝ → F →L[ℂ] F) (t : ℝ) : F →ₗ[ℂ] F :=
  (U t : F →ₗ[ℂ] F)

omit [CompleteSpace F] in
/-- `stoneMap` at time zero is the identity when the flow is. -/
theorem stoneMap_zero {U : ℝ → F →L[ℂ] F} (hU0 : U 0 = 1) :
    stoneMap U 0 = LinearMap.id := by
  ext x
  change U 0 x = x
  rw [hU0]
  rfl

omit [CompleteSpace F] in
/-- **The unbounded bridge.**  Let `T` be a self-adjoint operator on a Hilbert space and `U` a
Stone flow for it (`IsStoneFlow T U`: `U 0 = 1`, `U` is a group of isometries, and
`d/dt (U t x) = -i T x` on the domain).  If `T` extends a core operator `Hc` on `D`, then for
every linear extension `A'` of `Hc`, every `n` and every `x` in the domain sector,
`t ↦ Γ(U t)⁽ⁿ⁾ x` has derivative `dΓ(-i A')⁽ⁿ⁾ x` at `0`. -/
theorem GammaProd_stoneFlow_hasDerivAt (T : UnboundedSelfAdjoint F) (U : ℝ → F →L[ℂ] F)
    (hflow : IsStoneFlow T U) (D : Submodule ℂ F) (Hc : D →ₗ[ℂ] F)
    (hext : ∀ v : D, ∃ hv : (v : F) ∈ T.domain, T.op ⟨(v : F), hv⟩ = Hc v)
    (A' : F →ₗ[ℂ] F) (hA' : ∀ v : D, A' (v : F) = Hc v) (n : ℕ)
    (y : ((domSpace (ipSpaceOf : BookProof.TensorCore.IPSpace) D).pow n).carrier) :
    HasDerivAt
      (fun t : ℝ => GammaProd (ipSpaceOf : BookProof.TensorCore.IPSpace) (stoneMap U t) n
        (inclPow (ipSpaceOf : BookProof.TensorCore.IPSpace) D n y))
      (dGammaSum (ipSpaceOf : BookProof.TensorCore.IPSpace) ((-Complex.I) • A') n
        (inclPow (ipSpaceOf : BookProof.TensorCore.IPSpace) D n y)) 0 := by
  have hB0 : stoneMap U 0 = (LinearMap.id : F →ₗ[ℂ] F) := by
    rw [stoneMap, hflow.1]
    rfl
  have hB : ∀ v : D, HasDerivAt
      (fun t : ℝ => stoneMap U t (v : F))
      (((-Complex.I) • A') (v : F)) 0 := by
    intro v
    obtain ⟨hv, hop⟩ := hext v
    obtain ⟨h, hder⟩ := hflow.2.2.2 (v : F) hv 0
    have hU0 : U 0 (v : F) = (v : F) := by
      rw [hflow.1]
      rfl
    have hsub : (⟨U 0 (v : F), h⟩ : T.domain) = ⟨(v : F), hv⟩ := Subtype.ext hU0
    rw [hsub, hop] at hder
    have hder' : HasDerivAt (fun t : ℝ => stoneMap U t (v : F)) ((-Complex.I) • Hc v) 0 := by
      simpa using hder
    have hval : ((-Complex.I) • A') (v : F) = (-Complex.I) • Hc v := by
      rw [LinearMap.smul_apply, hA' v]
    rw [hval]
    exact hder'
  exact GammaProd_hasDerivAt_dom (ipSpaceOf : BookProof.TensorCore.IPSpace) D
    (stoneMap U) ((-Complex.I) • A') hB0 hB n y

end Stone

/-! ## The `99`-mode Yang–Mills instantiation -/

section YangMills

open BookProof.YangMillsFockSymmetric BookProof.YangMillsNonAbelianEsa
open BookProof.YangMillsHermite BookProof.HermiteProductCore

/-- **The unbounded bridge at the `99`-mode Yang–Mills space.**  From `ym_h_esa` — essential
self-adjointness of the one-particle Yang–Mills Hamiltonian `A99` on the Gauss-polynomial core —
Stone's theorem produces the strongly continuous unitary group `U t = e^{-it A99}`, and for every
`n` the product form `Γ(U t)⁽ⁿ⁾` differentiates to the sum form `dΓ(-i A99)⁽ⁿ⁾` at `t = 0` on the
domain sector.  The extra hypothesis `A'` is any linear extension of `A99` to the whole
one-particle space; all vectors in the sector are core vectors, so the choice is immaterial
there. -/
theorem yangMills_stone_gammaBridge (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ)
    (A' : Hs99.carrier →ₗ[ℂ] Hs99.carrier)
    (hA' : ∀ v : D99, A' (v : Hs99.carrier) = A99 fabc v) :
    ∃ U : ℝ → Hs99.carrier →L[ℂ] Hs99.carrier,
      U 0 = 1 ∧ (∀ t x, ‖U t x‖ = ‖x‖) ∧
        ∀ (n : ℕ) (y : ((domSpace Hs99 D99).pow n).carrier),
          HasDerivAt
            (fun t : ℝ => GammaProd Hs99 (stoneMap U t) n (inclPow Hs99 D99 n y))
            (dGammaSum Hs99 ((-Complex.I) • A') n (inclPow Hs99 D99 n y)) 0 := by
  obtain ⟨T, U, hext, hflow⟩ := exists_stone_flow_of_esa (A99 fabc) (polyGaussCore_dense (d := 99))
    (ymHamiltonian_symmetricOn (coreRepPoly 99) fabc) (ym_h_esa fabc)
  refine ⟨U, hflow.1, hflow.2.2.1, fun n y => ?_⟩
  exact GammaProd_stoneFlow_hasDerivAt T U hflow D99 (A99 fabc) hext.1 A' hA' n y

end YangMills

end

end BookProof.SecondQuantStone
