import BookProof.Qym.ChapterYangMillsSecondQuantizationStone
import BookProof.Toolbox.ChapterFockStatisticsEsa

/-!
# The product form on the symmetric Fock space

`ChapterYangMillsSecondQuantizationFock` assembles the product form
`Γ(U t) = ⊕ₙ Γ(U t)⁽ⁿ⁾` on the *tensor* Fock space `tensorFock H = ⊕̂ₙ H^{⊗n}`.  The
physically relevant one is the **symmetric** (bosonic) Fock space, where each level is the
range of the symmetriser `bosonicProj n = |Sₙ|⁻¹ Σ_σ permOp σ`.  For the assembly to live
there, the product form has to preserve that range; this chapter proves it does.

* **`GammaProd_permOp`** — **the product form commutes with the permutation action**, for an
  arbitrary one-particle operator: `permOp σ ∘ Γ(B)⁽ⁿ⁾ = Γ(B)⁽ⁿ⁾ ∘ permOp σ`.  The proof is
  one line on pure tensors, where both sides are `purePow (fun i => B (f (σ i)))`, and pure
  tensors span the tensor power (`linearMap_ext_purePow`).  No hypothesis on `B` is needed,
  because the product form treats every slot in the same way — the same reason
  `dGammaSum_permOp` holds for the sum form.
* `GammaProd_permOp_apply` — the pointwise form.
* **`GammaProd_mem_sector`** — the product form preserves the symmetric sector: a vector
  fixed by every `permOp σ` stays fixed after applying `Γ(B)⁽ⁿ⁾`.
* `GammaProdSector` — the product form descended to the sector, as an operator
  `sector (bosonicProj n) →ₗ sector (bosonicProj n)`.
* `bosonicFockFin`, `gammaBosonicFockOp`, `gammaBosonicFockOp_coe` — the assembly on the
  finite-particle subspace of `bosonicFock Hs`, coordinatewise `Γ(B)⁽ⁿ⁾` on the sectors.
* **`gammaBosonicFockOp_stoneFlow_hasDerivAt`** — the bridge on the bosonic Fock space: for a
  Stone flow `U` and a vector whose levels are symmetric *and* lie in a core sector, the
  derivative of the assembled family at `t = 0` is the assembled sum form, in the ambient
  tensor-power coordinates.
* `yangMills_bosonicFock_gammaBridge` — the instantiation at the `99`-mode Yang–Mills space.

## Boundaries

* This is the *sector-preservation* half of the bosonic story, not a boundedness statement:
  `gammaBosonicFockOp` is defined on the finite-particle subspace `bosonicFockFin`, exactly
  as `gammaFockOp` is on `tensorFockFin`.  Nothing here says it is a continuous linear map on
  `bosonicFock Hs`; the `ℓ²` estimate is carried out on the tensor Fock space
  (`gammaFockCLM` in `ChapterYangMillsSecondQuantizationFock`), and transferring it to the
  sectors needs the same fibrewise argument with `sector` in place of `⊤`.
* The derivative is stated in the ambient coordinates of `H^{⊗n}` rather than inside the
  subtype `sector (bosonicProj n)`.  That the derivative *is* a sector vector is
  `dGammaSum_mem_sector`, so the two statements carry the same content; the coordinate form
  is what the finite-sum argument of the assembly consumes.

Nothing is assumed: the module contains no `axiom` and no `sorry`.
-/

namespace BookProof.SecondQuantFockSym

open scoped TensorProduct
open BookProof.TensorCore BookProof.TensorPerm BookProof.SecondQuantRoute
open BookProof.SecondQuantSum BookProof.SecondQuantStone BookProof.DirectSumEsa
open BookProof.PermSector BookProof.FockStatistics BookProof.ReducedEsa
open BookProof.StoneBridge BookProof.ChapterStoneResolvent

noncomputable section

/-! ## The product form commutes with the permutation action -/

variable (Hs : BookProof.TensorCore.IPSpace)

/-- **The product form commutes with the permutation action**, for every one-particle
operator `B`: relabelling the slots before or after applying `Γ(B)⁽ⁿ⁾` gives the same
result, because `Γ` acts on each slot in the same way. -/
theorem GammaProd_permOp (B : Hs.carrier →ₗ[ℂ] Hs.carrier) (n : ℕ)
    (σ : Equiv.Perm (Fin n)) :
    (GammaProd Hs B n).comp (permOp Hs n σ).toLinearMap
      = (permOp Hs n σ).toLinearMap.comp (GammaProd Hs B n) := by
  have hperm : ∀ g : Fin n → Hs.carrier,
      (permOp Hs n σ).toLinearMap (purePow Hs n g) = purePow Hs n (g ∘ σ) :=
    fun g => permOp_purePow Hs n σ g
  refine linearMap_ext_purePow Hs (fun f => ?_)
  rw [LinearMap.comp_apply, LinearMap.comp_apply, hperm, GammaProd_purePow, GammaProd_purePow,
    hperm]
  rfl

/-- The pointwise form of the commutation with the permutation action. -/
theorem GammaProd_permOp_apply (B : Hs.carrier →ₗ[ℂ] Hs.carrier) (n : ℕ)
    (σ : Equiv.Perm (Fin n)) (x : (Hs.pow n).carrier) :
    GammaProd Hs B n (permOp Hs n σ x) = permOp Hs n σ (GammaProd Hs B n x) :=
  LinearMap.congr_fun (GammaProd_permOp Hs B n σ) x

/-- **The product form preserves the symmetric sector**, for every one-particle operator. -/
theorem GammaProd_mem_sector (B : Hs.carrier →ₗ[ℂ] Hs.carrier) (n : ℕ)
    {x : (Hs.pow n).carrier} (hx : x ∈ sector (bosonicProj Hs n)) :
    GammaProd Hs B n x ∈ sector (bosonicProj Hs n) := by
  rw [mem_bosonicSector_iff] at hx ⊢
  intro σ
  rw [← GammaProd_permOp_apply Hs B n σ x, hx]

/-- **The product form on the symmetric sector.** -/
def GammaProdSector (B : Hs.carrier →ₗ[ℂ] Hs.carrier) (n : ℕ) :
    sector (bosonicProj Hs n) →ₗ[ℂ] sector (bosonicProj Hs n) where
  toFun x := ⟨GammaProd Hs B n x.1, GammaProd_mem_sector Hs B n x.2⟩
  map_add' x y := Subtype.ext (map_add (GammaProd Hs B n) x.1 y.1)
  map_smul' c x := Subtype.ext (map_smul (GammaProd Hs B n) c x.1)

@[simp] theorem GammaProdSector_apply (B : Hs.carrier →ₗ[ℂ] Hs.carrier) (n : ℕ)
    (x : sector (bosonicProj Hs n)) :
    ((GammaProdSector Hs B n x : sector (bosonicProj Hs n)) : (Hs.pow n).carrier)
      = GammaProd Hs B n x.1 := rfl

/-! ## The assembly on the bosonic Fock space -/

/-- **The finite-particle subspace** of the symmetric Fock space: the algebraic direct sum of
the symmetric sectors. -/
def bosonicFockFin (Hs : BookProof.TensorCore.IPSpace) : Submodule ℂ (bosonicFock Hs) :=
  dsCore (fun n : ℕ => (⊤ : Submodule ℂ (sector (bosonicProj Hs n))))

/-- The coordinates of a finite-particle vector of the symmetric Fock space. -/
def bosonicCoords (Hs : BookProof.TensorCore.IPSpace) (x : bosonicFockFin Hs) :
    ∀ k : ℕ, sector (bosonicProj Hs k) := fun k => (x : bosonicFock Hs) k

/-- **The product form assembled on the symmetric Fock space**, on the finite-particle
subspace: on the coordinate `n` it is the product form of the sector operator
`Γ(B)⁽ⁿ⁾ : sector n → sector n`. -/
def gammaBosonicFockOp (Hs : BookProof.TensorCore.IPSpace)
    (B : Hs.carrier →ₗ[ℂ] Hs.carrier) :
    bosonicFockFin Hs →ₗ[ℂ] bosonicFock Hs :=
  dsOp (fun n : ℕ => (GammaProdSector Hs B n).comp
    (Submodule.topEquiv (M := sector (bosonicProj Hs n))).toLinearMap)

/-- The bosonic assembly is the levelwise product form, coordinate by coordinate. -/
@[simp] theorem gammaBosonicFockOp_coe (Hs : BookProof.TensorCore.IPSpace)
    (B : Hs.carrier →ₗ[ℂ] Hs.carrier) (x : bosonicFockFin Hs) (n : ℕ) :
    ((gammaBosonicFockOp Hs B x : bosonicFock Hs) n : (Hs.pow n).carrier)
      = GammaProd Hs B n ((bosonicCoords Hs x n : sector (bosonicProj Hs n)) :
        (Hs.pow n).carrier) := by
  unfold gammaBosonicFockOp bosonicCoords
  rfl

/-! ## The bridge on the bosonic Fock space -/

section Stone

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

omit [CompleteSpace F] in
/-- **The bridge assembled on the symmetric Fock space.**  If `U` is a Stone flow for `T`,
`T` extends the core operator `Hc` on `D`, and `A'` extends `Hc` off the core, then for a
finite-particle symmetric vector `x` whose every level lies in the core sector, every
coordinate of `t ↦ Γ(U t) x` is differentiable at `0` with the corresponding coordinate of
`dΓ(-iA') x` as derivative.  The derivative is a sector vector by `dGammaSum_mem_sector`. -/
theorem gammaBosonicFockOp_stoneFlow_hasDerivAt (T : UnboundedSelfAdjoint F)
    (U : ℝ → F →L[ℂ] F) (hflow : IsStoneFlow T U) (D : Submodule ℂ F) (Hc : D →ₗ[ℂ] F)
    (hext : ∀ v : D, ∃ hv : (v : F) ∈ T.domain, T.op ⟨(v : F), hv⟩ = Hc v)
    (A' : F →ₗ[ℂ] F) (hA' : ∀ v : D, A' (v : F) = Hc v)
    (x : bosonicFockFin (ipSpaceOf : BookProof.TensorCore.IPSpace))
    (hx : ∀ n : ℕ,
      (((bosonicCoords (ipSpaceOf : BookProof.TensorCore.IPSpace) x n :
          sector (bosonicProj (ipSpaceOf : BookProof.TensorCore.IPSpace) n)) :
        ((ipSpaceOf : BookProof.TensorCore.IPSpace).pow n).carrier))
        ∈ sectorDom (ipSpaceOf : BookProof.TensorCore.IPSpace) D n) (n : ℕ) :
    HasDerivAt
      (fun t : ℝ => (((gammaBosonicFockOp (ipSpaceOf : BookProof.TensorCore.IPSpace)
          (stoneMap U t) x : bosonicFock (ipSpaceOf : BookProof.TensorCore.IPSpace)) n :
            sector (bosonicProj (ipSpaceOf : BookProof.TensorCore.IPSpace) n)) :
        ((ipSpaceOf : BookProof.TensorCore.IPSpace).pow n).carrier))
      (dGammaSum (ipSpaceOf : BookProof.TensorCore.IPSpace) ((-Complex.I) • A') n
        ((bosonicCoords (ipSpaceOf : BookProof.TensorCore.IPSpace) x n :
          sector (bosonicProj (ipSpaceOf : BookProof.TensorCore.IPSpace) n)) :
            ((ipSpaceOf : BookProof.TensorCore.IPSpace).pow n).carrier)) 0 := by
  obtain ⟨y, hy⟩ := hx n
  have hy' : inclPow (ipSpaceOf : BookProof.TensorCore.IPSpace) D n y
      = ((bosonicCoords (ipSpaceOf : BookProof.TensorCore.IPSpace) x n :
          sector (bosonicProj (ipSpaceOf : BookProof.TensorCore.IPSpace) n)) :
            ((ipSpaceOf : BookProof.TensorCore.IPSpace).pow n).carrier) := by
    simpa using hy
  have hfun : (fun t : ℝ =>
        (((gammaBosonicFockOp (ipSpaceOf : BookProof.TensorCore.IPSpace)
            (stoneMap U t) x : bosonicFock (ipSpaceOf : BookProof.TensorCore.IPSpace)) n :
              sector (bosonicProj (ipSpaceOf : BookProof.TensorCore.IPSpace) n)) :
          ((ipSpaceOf : BookProof.TensorCore.IPSpace).pow n).carrier))
      = fun t : ℝ => GammaProd (ipSpaceOf : BookProof.TensorCore.IPSpace) (stoneMap U t) n
          (inclPow (ipSpaceOf : BookProof.TensorCore.IPSpace) D n y) := by
    funext t
    rw [gammaBosonicFockOp_coe, hy']
  rw [hfun, ← hy']
  exact GammaProd_stoneFlow_hasDerivAt T U hflow D Hc hext A' hA' n y

end Stone

/-! ## The `99`-mode Yang–Mills instantiation -/

section YangMills

open BookProof.YangMillsFockSymmetric BookProof.YangMillsNonAbelianEsa
open BookProof.YangMillsHermite BookProof.HermiteProductCore

set_option maxHeartbeats 800000 in
-- the conclusion quantifies over a `sector` subtype at every particle number, and elaborating
-- the existential over `U` with those coercions exceeds the default elaboration budget.
/-- **The bridge on the symmetric Fock space at the `99`-mode Yang–Mills space.**  Stone's
theorem gives the strongly continuous unitary group `U t = e^{-it A99}` of the one-particle
Yang–Mills Hamiltonian; on the finite-particle symmetric Fock space every coordinate of
`t ↦ Γ(U t) x` differentiates at `t = 0` to the corresponding coordinate of `dΓ(-i A99) x`,
for `x` whose levels are symmetric and lie in the domain sector. -/
theorem yangMills_bosonicFock_gammaBridge (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ)
    (A' : Hs99.carrier →ₗ[ℂ] Hs99.carrier)
    (hA' : ∀ v : D99, A' (v : Hs99.carrier) = A99 fabc v) :
    ∃ U : ℝ → Hs99.carrier →L[ℂ] Hs99.carrier,
      U 0 = 1 ∧ (∀ t x, ‖U t x‖ = ‖x‖) ∧
        ∀ (x : bosonicFockFin (ipSpaceOf : BookProof.TensorCore.IPSpace))
          (_hx : ∀ n : ℕ,
            (((bosonicCoords (ipSpaceOf : BookProof.TensorCore.IPSpace) x n :
                sector (bosonicProj (ipSpaceOf : BookProof.TensorCore.IPSpace) n)) :
              ((ipSpaceOf : BookProof.TensorCore.IPSpace).pow n).carrier))
              ∈ sectorDom (ipSpaceOf : BookProof.TensorCore.IPSpace) D99 n) (n : ℕ),
          HasDerivAt
            (fun t : ℝ => (((gammaBosonicFockOp (ipSpaceOf : BookProof.TensorCore.IPSpace)
                (stoneMap U t) x :
                  bosonicFock (ipSpaceOf : BookProof.TensorCore.IPSpace)) n :
                    sector (bosonicProj (ipSpaceOf : BookProof.TensorCore.IPSpace) n)) :
              ((ipSpaceOf : BookProof.TensorCore.IPSpace).pow n).carrier))
            (dGammaSum (ipSpaceOf : BookProof.TensorCore.IPSpace) ((-Complex.I) • A') n
              ((bosonicCoords (ipSpaceOf : BookProof.TensorCore.IPSpace) x n :
                sector (bosonicProj (ipSpaceOf : BookProof.TensorCore.IPSpace) n)) :
                  ((ipSpaceOf : BookProof.TensorCore.IPSpace).pow n).carrier)) 0 := by
  obtain ⟨T, U, hext, hflow⟩ := exists_stone_flow_of_esa (A99 fabc) (polyGaussCore_dense (d := 99))
    (ymHamiltonian_symmetricOn (coreRepPoly 99) fabc) (ym_h_esa fabc)
  refine ⟨U, hflow.1, hflow.2.2.1, ?_⟩
  intro x hx n
  exact gammaBosonicFockOp_stoneFlow_hasDerivAt T U hflow D99 (A99 fabc) hext.1 A' hA' x hx n

end YangMills

end

end BookProof.SecondQuantFockSym
