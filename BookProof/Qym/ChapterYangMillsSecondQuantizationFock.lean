/-
Copyright (c) 2026 Leonard Pedro. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonard Pedro
-/
import BookProof.Qym.ChapterYangMillsSecondQuantizationStone

/-!
# The product flow assembled on the Fock space

`ChapterYangMillsSecondQuantizationStone` proves the bridge one particle number at a time: for the
strongly continuous unitary group `U t` of Stone's theorem, the level-`n` product form
`Γ(U t)⁽ⁿ⁾` differentiates at `t = 0` to the level-`n` sum form `dΓ(-iA)⁽ⁿ⁾` on the domain
sector.  This chapter assembles the levels into a single object on the `ℓ²` direct sum of the
tensor powers, the (tensor) Fock space `tensorFock H = ⊕̂ₙ H^{⊗n}`:

* `tensorFockFin` — the finite-particle subspace, the algebraic direct sum of the levels, on which
  the assembly is a genuine linear map (`gammaFockOp`) with the coordinate formula
  `(Γ(U) x) n = Γ(U)⁽ⁿ⁾ (x n)` (`gammaFockOp_coe`);
* `gammaProdIsometry`, `GammaProd_norm_eq` — **each level of the product form of an isometric
  one-particle map is an isometry**, so the assembly preserves the norm of every finite-particle
  vector level by level.  This is the ingredient that makes the assembly contractive once the
  `ℓ²` estimate is added;
* `gammaFockOp_stoneFlow_hasDerivAt`, `yangMills_fock_gammaBridge` — **the bridge on the Fock
  space**: the derivative of the assembled family at `t = 0` is the assembled sum form, coordinate
  by coordinate, and hence (the support being finite) the derivative of the `ℓ²`-valued curve.

## Boundaries

* The assembly is defined on the finite-particle subspace, not on all of `tensorFock H`: making
  `gammaFockOp` a continuous linear map on the whole space needs the `ℓ²` bound
  `‖Γ(U) x‖ ≤ ‖x‖` from `GammaProd_norm_eq` together with the summability of `∑ₙ ‖x n‖²`, and
  making it a *flow* needs strong continuity in `ℓ²` (a tail estimate: the levelwise convergence
  has to be made uniform by discarding finitely many particle numbers).  Neither is proved here,
  so `gammaFockOp` is **not** claimed to be a strongly continuous unitary group on `tensorFock H`.
* The statement is on the tensor Fock space.  Passing to the symmetric (bosonic) Fock space needs
  `Γ(U)` to preserve each symmetric sector, i.e. `permOp σ ∘ Γ(U)⁽ⁿ⁾ = Γ(U)⁽ⁿ⁾ ∘ permOp σ`; the
  corpus has the analogous commutation for the sum form (`dGammaSum_permOp`) but not for the
  product form, and that is the missing lemma.
* The `A99` instantiation inherits the Stone chapter's hypothesis: `A'` is any linear extension of
  `A99` off the core, and the bridge holds on the domain sector, where every vector is a core
  vector.
-/

namespace BookProof.SecondQuantFock

open BookProof.TensorCore BookProof.TensorPerm BookProof.SecondQuantRoute
open BookProof.SecondQuantSum BookProof.SecondQuantStone BookProof.DirectSumEsa
open BookProof.StoneBridge BookProof.ChapterStoneResolvent

open scoped TensorProduct

noncomputable section

/-! ## The tensor Fock space and the assembly -/

/-- **The tensor Fock space** over a one-particle space: the `ℓ²` direct sum of its tensor powers,
`⊕̂ₙ H^{⊗n}`.  (`bosonicFock` in `ChapterFockStatisticsEsa` is the same construction with the
symmetric sector in each fibre.) -/
abbrev tensorFock (Hs : IPSpace) : Type := lp (fun n : ℕ => (Hs.pow n).carrier) 2

/-- **The finite-particle subspace** of the tensor Fock space: the algebraic direct sum of the
levels, i.e. the vectors supported on finitely many particle numbers. -/
def tensorFockFin (Hs : IPSpace) : Submodule ℂ (tensorFock Hs) :=
  dsCore (fun n : ℕ => (⊤ : Submodule ℂ (Hs.pow n).carrier))

/-- The coordinates of a vector of the tensor Fock space. -/
def coordsOf (Hs : IPSpace) (x : tensorFock Hs) : ∀ k : ℕ, (Hs.pow k).carrier := fun k => x k

/-- The coordinates of a finite-particle vector. -/
def coords (Hs : IPSpace) (x : tensorFockFin Hs) : ∀ k : ℕ, (Hs.pow k).carrier :=
  coordsOf Hs (x : tensorFock Hs)

/-- **The product form assembled on the finite-particle subspace.**  On the coordinate `n` it is
the level-`n` product form `Γ(B)⁽ⁿ⁾`. -/
def gammaFockOp (Hs : IPSpace) (B : Hs.carrier →ₗ[ℂ] Hs.carrier) :
    tensorFockFin Hs →ₗ[ℂ] tensorFock Hs :=
  dsOp (fun n : ℕ =>
    (GammaProd Hs B n).comp (Submodule.topEquiv (M := (Hs.pow n).carrier)).toLinearMap)

/-- The assembly is the levelwise product form, coordinate by coordinate. -/
@[simp] theorem gammaFockOp_coe (Hs : IPSpace) (B : Hs.carrier →ₗ[ℂ] Hs.carrier)
    (x : tensorFockFin Hs) (n : ℕ) :
    coordsOf Hs (gammaFockOp Hs B x) n = GammaProd Hs B n (coords Hs x n) := by
  unfold gammaFockOp coordsOf coords
  rfl

/-! ## Each level of the product form is an isometry -/

/-- **The level-`n` product form of an isometric one-particle map**, as a linear isometry: the
recursion `Γ⁽⁰⁾ = 1`, `Γ⁽ⁿ⁺¹⁾ = U ⊗ Γ⁽ⁿ⁾` of `GammaProd` with `TensorProduct.mapIsometry` in place
of `TensorProduct.map`. -/
def gammaProdIsometry (Hs : IPSpace) (U : Hs.carrier →ₗᵢ[ℂ] Hs.carrier) :
    ∀ n : ℕ, (Hs.pow n).carrier →ₗᵢ[ℂ] (Hs.pow n).carrier
  | 0 => LinearIsometry.id
  | (n + 1) => TensorProduct.mapIsometry U (gammaProdIsometry Hs U n)

/-- The isometry recursion is the product-form recursion. -/
theorem gammaProdIsometry_coe (Hs : IPSpace) (U : Hs.carrier →ₗᵢ[ℂ] Hs.carrier) (n : ℕ) :
    ((gammaProdIsometry Hs U n).toLinearMap : (Hs.pow n).carrier →ₗ[ℂ] (Hs.pow n).carrier)
      = GammaProd Hs (U : Hs.carrier →ₗ[ℂ] Hs.carrier) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [gammaProdIsometry, TensorProduct.toLinearMap_mapIsometry, GammaProd_succ, ih]
      rfl

/-- A norm-preserving continuous linear map, as a linear isometry. -/
def linIsometryOf {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (U : E →L[ℂ] E) (hU : ∀ x : E, ‖U x‖ = ‖x‖) : E →ₗᵢ[ℂ] E where
  toLinearMap := U.toLinearMap
  norm_map' := hU

/-- **The product form of an isometric one-particle map preserves the norm on every particle
number**: `‖Γ(U)⁽ⁿ⁾ x‖ = ‖x‖`. -/
theorem GammaProd_norm_eq (Hs : IPSpace) (U : Hs.carrier →L[ℂ] Hs.carrier)
    (hU : ∀ x : Hs.carrier, ‖U x‖ = ‖x‖) (n : ℕ) (x : (Hs.pow n).carrier) :
    ‖GammaProd Hs (U : Hs.carrier →ₗ[ℂ] Hs.carrier) n x‖ = ‖x‖ := by
  have hcoe : ((linIsometryOf U hU : Hs.carrier →ₗᵢ[ℂ] Hs.carrier) :
      Hs.carrier →ₗ[ℂ] Hs.carrier) = (U : Hs.carrier →ₗ[ℂ] Hs.carrier) := rfl
  rw [← hcoe, ← gammaProdIsometry_coe Hs (linIsometryOf U hU) n]
  exact (gammaProdIsometry Hs (linIsometryOf U hU) n).norm_map x

/-! ## The bridge on the Fock space -/

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

omit [CompleteSpace F] in
/-- **The bridge assembled on the Fock space.**  If `U` is a Stone flow for `T`, `T` extends the
core operator `Hc` on `D`, and `A'` extends `Hc` off the core, then the derivative at `t = 0` of
the assembled family `Γ(U t)` is the assembled sum form `dΓ(-iA')`, coordinate by coordinate: for a
finite-particle vector `x` whose every level is a domain vector, every coordinate of the curve
`t ↦ Γ(U t) x` is differentiable at `0` with the corresponding coordinate of `dΓ(-iA') x` as
derivative. -/
theorem gammaFockOp_stoneFlow_hasDerivAt (T : UnboundedSelfAdjoint F) (U : ℝ → F →L[ℂ] F)
    (hflow : IsStoneFlow T U) (D : Submodule ℂ F) (Hc : D →ₗ[ℂ] F)
    (hext : ∀ v : D, ∃ hv : (v : F) ∈ T.domain, T.op ⟨(v : F), hv⟩ = Hc v)
    (A' : F →ₗ[ℂ] F) (hA' : ∀ v : D, A' (v : F) = Hc v)
    (x : tensorFockFin (ipSpaceOf : IPSpace))
    (hx : ∀ n : ℕ, coords (ipSpaceOf : IPSpace) x n
      ∈ LinearMap.range (inclPow (ipSpaceOf : IPSpace) D n).toLinearMap) (n : ℕ) :
    HasDerivAt
      (fun t : ℝ => coordsOf (ipSpaceOf : IPSpace)
        (gammaFockOp (ipSpaceOf : IPSpace) (stoneMap U t) x) n)
      (dGammaSum (ipSpaceOf : IPSpace) ((-Complex.I) • A') n
        (coords (ipSpaceOf : IPSpace) x n)) 0 := by
  obtain ⟨y, hy⟩ := hx n
  have hy' : (inclPow (ipSpaceOf : IPSpace) D n) y = coords (ipSpaceOf : IPSpace) x n := by
    simpa using hy
  have hfun : (fun t : ℝ => coordsOf (ipSpaceOf : IPSpace)
      (gammaFockOp (ipSpaceOf : IPSpace) (stoneMap U t) x) n)
      = fun t : ℝ => GammaProd (ipSpaceOf : IPSpace) (stoneMap U t) n
          (inclPow (ipSpaceOf : IPSpace) D n y) := by
    funext t
    rw [gammaFockOp_coe, hy']
  rw [hfun, ← hy']
  exact GammaProd_stoneFlow_hasDerivAt T U hflow D Hc hext A' hA' n y

/-! ## The `99`-mode Yang–Mills instantiation -/

section YangMills

open BookProof.YangMillsFockSymmetric BookProof.YangMillsNonAbelianEsa
open BookProof.YangMillsHermite BookProof.HermiteProductCore

/-- **The Fock-space bridge at the `99`-mode Yang–Mills space.**  Stone's theorem gives the
strongly continuous unitary group `U t = e^{-it A99}` of the one-particle Yang–Mills Hamiltonian,
and on the finite-particle Fock space every coordinate of `t ↦ Γ(U t) x` differentiates at `t = 0`
to the corresponding coordinate of `dΓ(-i A99) x`, for `x` whose levels all lie in the domain
sector. -/
theorem yangMills_fock_gammaBridge (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ)
    (A' : Hs99.carrier →ₗ[ℂ] Hs99.carrier)
    (hA' : ∀ v : D99, A' (v : Hs99.carrier) = A99 fabc v) :
    ∃ U : ℝ → Hs99.carrier →L[ℂ] Hs99.carrier,
      U 0 = 1 ∧ (∀ t x, ‖U t x‖ = ‖x‖) ∧
        ∀ (x : tensorFockFin (ipSpaceOf : IPSpace))
          (_hx : ∀ n : ℕ, coords (ipSpaceOf : IPSpace) x n
            ∈ LinearMap.range (inclPow (ipSpaceOf : IPSpace) D99 n).toLinearMap) (n : ℕ),
          HasDerivAt
            (fun t : ℝ => coordsOf (ipSpaceOf : IPSpace)
              (gammaFockOp (ipSpaceOf : IPSpace) (stoneMap U t) x) n)
            (dGammaSum (ipSpaceOf : IPSpace) ((-Complex.I) • A') n
              (coords (ipSpaceOf : IPSpace) x n)) 0 := by
  obtain ⟨T, U, hext, hflow⟩ := exists_stone_flow_of_esa (A99 fabc) (polyGaussCore_dense (d := 99))
    (ymHamiltonian_symmetricOn (coreRepPoly 99) fabc) (ym_h_esa fabc)
  refine ⟨U, hflow.1, hflow.2.2.1, ?_⟩
  intro x hx n
  exact gammaFockOp_stoneFlow_hasDerivAt T U hflow D99 (A99 fabc) hext.1 A' hA' x hx n

end YangMills

end

end BookProof.SecondQuantFock
