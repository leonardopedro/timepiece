import BookProof.Qym.ChapterYangMillsSecondQuantizationFock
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
* `gammaProdSectorIsometry`, **`gammaBosonicFockIsometry`**, **`gammaBosonicFockCLM`** — **the
  `ℓ²` estimate carried over to the symmetric sectors**: since the norm of a sector vector is the
  norm of the underlying tensor, every level `Γ(U)⁽ⁿ⁾` restricts to an isometry of the sector, so
  the assembly of an isometric one-particle map is a linear isometry of `bosonicFock`, hence a
  continuous linear map with `‖Γ(U) x‖ = ‖x‖` (`gammaBosonicFockCLM_norm_eq`), given
  coordinatewise by the sector product form (`gammaBosonicFockCLM_coe`) and agreeing with
  `gammaBosonicFockOp` on finite-particle vectors
  (`gammaBosonicFockCLM_eq_gammaBosonicFockOp`);
* `GammaProdSector_comp`, `gammaBosonicFockCLM_comp`, `gammaBosonicFockCLM_one`,
  `gammaBosonicFockCLM_group` — the sector assembly is multiplicative, and `Γ(U s) ∘ Γ(U t) =
  Γ(U (s+t))`, `Γ(U 0) = 1`;
* `tendsto_GammaProdSector_zero`, `gammaBosonicFockCLM_single`,
  **`gammaBosonicFockCLM_tendsto_zero`**, `gammaBosonicFockCLM_continuous` — **strong continuity
  on the whole symmetric Fock space**: the same tail estimate as on the tensor Fock space, with
  `sector` in place of `⊤`;
* **`gammaFockCLM_mem_bosonic`** — **the assembled tensor-Fock operator acts on the bosonic Fock
  space at every time**: a vector whose every level is symmetric has every level of `Γ(U) x`
  symmetric again, so `Γ(U t)` preserves `bosonicFock` for every `t`;
* `gammaBosonicFockCLM_flow` — the package: **the product form of a Stone flow is a strongly
  continuous one-parameter group of isometries on the whole symmetric Fock space**;
* **`gammaBosonicFockOp_stoneFlow_hasDerivAt`** — the bridge on the bosonic Fock space: for a
  Stone flow `U` and a vector whose levels are symmetric *and* lie in a core sector, the
  derivative of the assembled family at `t = 0` is the assembled sum form, in the ambient
  tensor-power coordinates.
* `yangMills_bosonicFock_gammaBridge` — the instantiation at the `99`-mode Yang–Mills space.

## Boundaries

* The boundedness statement is on `bosonicFock` for an **isometric** one-particle map: the
  `ℓ²` estimate uses the levelwise norm equality, so it does not give a bound for a general
  bounded `U`.  The assembly of a general `B` is only the algebraic `gammaBosonicFockOp` on the
  finite-particle subspace.
* The derivative is stated in the ambient coordinates of `H^{⊗n}` rather than inside the
  subtype `sector (bosonicProj n)`.  That the derivative *is* a sector vector is
  `dGammaSum_mem_sector`, so the two statements carry the same content; the coordinate form
  is what the finite-sum argument of the assembly consumes.  The `ℓ²`-valued derivative of
  `t ↦ Γ(U t) x` on the sectors (the analogue of `gammaFockCLM_hasDerivAt` on the tensor Fock
  space) is not restated here.

Nothing is assumed: the module contains no `axiom` and no `sorry`.
-/

namespace BookProof.SecondQuantFockSym

open scoped TensorProduct Topology
open Filter
open BookProof.TensorCore BookProof.TensorPerm BookProof.SecondQuantRoute
open BookProof.SecondQuantSum BookProof.SecondQuantStone BookProof.DirectSumEsa
open BookProof.PermSector BookProof.FockStatistics BookProof.ReducedEsa
open BookProof.SecondQuantFock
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

/-! ## The `ℓ²` estimate on the symmetric Fock space -/

/-- **Each level of the product form, restricted to the symmetric sector**, as a linear
isometry: the sector norm is the norm of the underlying tensor, so the level isometry
`gammaProdIsometry` restricts. -/
def gammaProdSectorIsometry (U : Hs.carrier →ₗᵢ[ℂ] Hs.carrier) (n : ℕ) :
    sector (bosonicProj Hs n) →ₗᵢ[ℂ] sector (bosonicProj Hs n) where
  toLinearMap := GammaProdSector Hs (U : Hs.carrier →ₗ[ℂ] Hs.carrier) n
  norm_map' := fun x => by
    have h := (gammaProdIsometry Hs U n).norm_map (x : (Hs.pow n).carrier)
    have h' : ‖GammaProd Hs (U : Hs.carrier →ₗ[ℂ] Hs.carrier) n (x : (Hs.pow n).carrier)‖
        = ‖(x : (Hs.pow n).carrier)‖ := by
      rw [← gammaProdIsometry_coe Hs U n]
      exact h
    show ‖(GammaProdSector Hs (U : Hs.carrier →ₗ[ℂ] Hs.carrier) n x :
      (Hs.pow n).carrier)‖ = ‖(x : (Hs.pow n).carrier)‖
    rw [GammaProdSector_apply]
    exact h'

/-- The sector isometry is the sector product form. -/
theorem gammaProdSectorIsometry_coe (U : Hs.carrier →ₗᵢ[ℂ] Hs.carrier) (n : ℕ) :
    ((gammaProdSectorIsometry Hs U n).toLinearMap : sector (bosonicProj Hs n) →ₗ[ℂ]
      sector (bosonicProj Hs n)) = GammaProdSector Hs (U : Hs.carrier →ₗ[ℂ] Hs.carrier) n :=
  rfl

/-- **The assembled product form of an isometric one-particle map**, as a linear isometry of
the symmetric Fock space: on the coordinate `n` it is the sector product form `Γ(U)⁽ⁿ⁾`, and
the `ℓ²` norm is preserved because every level is. -/
def gammaBosonicFockIsometry (U : Hs.carrier →ₗᵢ[ℂ] Hs.carrier) :
    bosonicFock Hs →ₗᵢ[ℂ] bosonicFock Hs where
  toLinearMap :=
    { toFun := fun x =>
        ⟨fun n => gammaProdSectorIsometry Hs U n (x n),
          memℓp_fiberwise (fun n => gammaProdSectorIsometry Hs U n)
            (fun n y => (gammaProdSectorIsometry Hs U n).norm_map y) x⟩
      map_add' := fun x y => by
        refine lp.ext (funext fun n => ?_)
        simp only [lp.coeFn_add, Pi.add_apply, map_add]
      map_smul' := fun c x => by
        refine lp.ext (funext fun n => ?_)
        simp only [lp.coeFn_smul, Pi.smul_apply, map_smul, RingHom.id_apply] }
  norm_map' := fun x => by
    have hp : 0 < (2 : ENNReal).toReal := by norm_num
    change ‖(⟨fun n => gammaProdSectorIsometry Hs U n (x n), _⟩ : bosonicFock Hs)‖ = ‖x‖
    rw [lp.norm_eq_tsum_rpow hp, lp.norm_eq_tsum_rpow hp]
    simp only [LinearIsometry.norm_map]

/-- **The assembly as a continuous linear map on the whole symmetric Fock space**, for an
isometric one-particle map: the `ℓ²` estimate on the sectors. -/
def gammaBosonicFockCLM (U : Hs.carrier →L[ℂ] Hs.carrier)
    (hU : ∀ x : Hs.carrier, ‖U x‖ = ‖x‖) : bosonicFock Hs →L[ℂ] bosonicFock Hs :=
  (gammaBosonicFockIsometry Hs (linIsometryOf U hU)).toContinuousLinearMap

/-- The continuous bosonic assembly is the sector product form, coordinate by coordinate. -/
theorem gammaBosonicFockCLM_coe (U : Hs.carrier →L[ℂ] Hs.carrier)
    (hU : ∀ x : Hs.carrier, ‖U x‖ = ‖x‖) (x : bosonicFock Hs) (n : ℕ) :
    ((gammaBosonicFockCLM Hs U hU x n : sector (bosonicProj Hs n)) : (Hs.pow n).carrier)
      = GammaProd Hs (U : Hs.carrier →ₗ[ℂ] Hs.carrier) n (x n : (Hs.pow n).carrier) := by
  unfold gammaBosonicFockCLM gammaBosonicFockIsometry linIsometryOf
    gammaProdSectorIsometry GammaProdSector
  rfl

/-- The continuous bosonic assembly is an isometry. -/
theorem gammaBosonicFockCLM_norm_eq (U : Hs.carrier →L[ℂ] Hs.carrier)
    (hU : ∀ x : Hs.carrier, ‖U x‖ = ‖x‖) (x : bosonicFock Hs) :
    ‖gammaBosonicFockCLM Hs U hU x‖ = ‖x‖ :=
  (gammaBosonicFockIsometry Hs (linIsometryOf U hU)).norm_map x

/-- On finite-particle symmetric vectors the continuous assembly is the algebraic one. -/
theorem gammaBosonicFockCLM_eq_gammaBosonicFockOp (U : Hs.carrier →L[ℂ] Hs.carrier)
    (hU : ∀ x : Hs.carrier, ‖U x‖ = ‖x‖) (x : bosonicFockFin Hs) :
    gammaBosonicFockCLM Hs U hU (x : bosonicFock Hs)
      = gammaBosonicFockOp Hs (U : Hs.carrier →ₗ[ℂ] Hs.carrier) x := by
  refine lp.ext (funext fun n => ?_)
  refine Subtype.ext ?_
  rw [gammaBosonicFockCLM_coe, gammaBosonicFockOp_coe]
  rfl

/-- **The product form on the sectors is multiplicative**. -/
theorem GammaProdSector_comp (B C : Hs.carrier →ₗ[ℂ] Hs.carrier) (n : ℕ) :
    (GammaProdSector Hs B n).comp (GammaProdSector Hs C n)
      = GammaProdSector Hs (B.comp C) n := by
  refine LinearMap.ext fun x => Subtype.ext ?_
  simp only [LinearMap.comp_apply, GammaProdSector_apply]
  exact LinearMap.congr_fun (GammaProd_comp Hs B C n) (x : (Hs.pow n).carrier)

/-- The assembled bosonic family is multiplicative in the one-particle map. -/
theorem gammaBosonicFockCLM_comp (U V : Hs.carrier →L[ℂ] Hs.carrier)
    (hU : ∀ x : Hs.carrier, ‖U x‖ = ‖x‖) (hV : ∀ x : Hs.carrier, ‖V x‖ = ‖x‖) :
    (gammaBosonicFockCLM Hs U hU).comp (gammaBosonicFockCLM Hs V hV)
      = gammaBosonicFockCLM Hs (U.comp V) (fun x => by
          rw [ContinuousLinearMap.comp_apply, hU, hV]) := by
  refine ContinuousLinearMap.ext fun x => lp.ext (funext fun n => ?_)
  show GammaProdSector Hs (U : Hs.carrier →ₗ[ℂ] Hs.carrier) n
      (GammaProdSector Hs (V : Hs.carrier →ₗ[ℂ] Hs.carrier) n (x n))
    = GammaProdSector Hs ((U : Hs.carrier →ₗ[ℂ] Hs.carrier).comp
        (V : Hs.carrier →ₗ[ℂ] Hs.carrier)) n (x n)
  exact LinearMap.congr_fun (GammaProdSector_comp Hs (U : Hs.carrier →ₗ[ℂ] Hs.carrier)
    (V : Hs.carrier →ₗ[ℂ] Hs.carrier) n) (x n)

/-- The assembly of the identity is the identity. -/
theorem gammaBosonicFockCLM_one :
    gammaBosonicFockCLM Hs (1 : Hs.carrier →L[ℂ] Hs.carrier) (fun x => by simp) = 1 := by
  refine ContinuousLinearMap.ext fun x => lp.ext (funext fun n => ?_)
  refine Subtype.ext ?_
  rw [gammaBosonicFockCLM_coe, ContinuousLinearMap.one_apply]
  show GammaProd Hs (1 : Hs.carrier →ₗ[ℂ] Hs.carrier) n (x n : (Hs.pow n).carrier)
    = (x n : (Hs.pow n).carrier)
  exact GammaProd_id_apply Hs n (x n : (Hs.pow n).carrier)

/-- **The assembled product form acts on the bosonic Fock space at every time**: for a vector
whose every level is symmetric, every level of `Γ(U) x` is symmetric again. -/
theorem gammaFockCLM_mem_bosonic (U : Hs.carrier →L[ℂ] Hs.carrier)
    (hU : ∀ x : Hs.carrier, ‖U x‖ = ‖x‖) (x : tensorFock Hs)
    (hx : ∀ n : ℕ, x n ∈ sector (bosonicProj Hs n)) (n : ℕ) :
    gammaFockCLM Hs U hU x n ∈ sector (bosonicProj Hs n) := by
  rw [gammaFockCLM_coe]
  exact GammaProd_mem_sector Hs (U : Hs.carrier →ₗ[ℂ] Hs.carrier) n (hx n)

/-! ## Strong continuity on the symmetric Fock space -/

/-- Convergence inside a submodule is convergence of the underlying vectors. -/
theorem tendsto_sector_of_ambient {V : Type*} [NormedAddCommGroup V] [Module ℂ V]
    {p : Submodule ℂ V}
    {g : ℝ → p} {x : p} (h : Tendsto (fun t : ℝ => (g t : V)) (𝓝 0) (𝓝 (x : V))) :
    Tendsto g (𝓝 0) (𝓝 x) := by
  rw [tendsto_iff_norm_sub_tendsto_zero] at h ⊢
  simpa using h

section StoneFlow

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-- **The level-`n` sector product form is strongly continuous at the origin**, being the
restriction of the strongly continuous level product form to a closed sector. -/
theorem tendsto_GammaProdSector_zero (T : UnboundedSelfAdjoint F) (U : ℝ → F →L[ℂ] F)
    (hflow : IsStoneFlow T U) (n : ℕ)
    (x : sector (bosonicProj (ipSpaceOf : BookProof.TensorCore.IPSpace) n)) :
    Tendsto (fun t : ℝ => GammaProdSector (ipSpaceOf : BookProof.TensorCore.IPSpace)
      (stoneMap U t) n x) (𝓝 0) (𝓝 x) := by
  refine tendsto_sector_of_ambient ?_
  have hfun : (fun t : ℝ => ((GammaProdSector (ipSpaceOf : BookProof.TensorCore.IPSpace)
        (stoneMap U t) n x : sector (bosonicProj
          (ipSpaceOf : BookProof.TensorCore.IPSpace) n)) :
      ((ipSpaceOf : BookProof.TensorCore.IPSpace).pow n).carrier))
      = fun t : ℝ => GammaProd (ipSpaceOf : BookProof.TensorCore.IPSpace) (stoneMap U t) n
          (x : ((ipSpaceOf : BookProof.TensorCore.IPSpace).pow n).carrier) := by
    funext t
    rfl
  rw [hfun]
  exact tendsto_GammaProd_zero T U hflow n _

/-- The assembly sends an elementary `ℓ²` `single` of the symmetric Fock space to the
corresponding sector `single`. -/
theorem gammaBosonicFockCLM_single (U : F →L[ℂ] F) (hU : ∀ x : F, ‖U x‖ = ‖x‖) (n : ℕ)
    (a : sector (bosonicProj (ipSpaceOf : BookProof.TensorCore.IPSpace) n)) :
    gammaBosonicFockCLM (ipSpaceOf : BookProof.TensorCore.IPSpace) U hU (lp.single 2 n a)
      = lp.single 2 n (GammaProdSector (ipSpaceOf : BookProof.TensorCore.IPSpace)
          (U : F →ₗ[ℂ] F) n a) := by
  classical
  refine lp.ext (funext fun m => ?_)
  refine Subtype.ext ?_
  rw [gammaBosonicFockCLM_coe]
  by_cases hm : m = n
  · subst hm
    rw [lp.single_apply, Pi.single_eq_same, lp.single_apply, Pi.single_eq_same]
    rfl
  · rw [lp.single_apply, Pi.single_eq_of_ne hm, lp.single_apply, Pi.single_eq_of_ne hm]
    simp

/-- **The assembled bosonic family is strongly continuous at the origin** on the whole
symmetric Fock space: the same tail estimate as on the tensor Fock space, with `sector` in
place of `⊤`. -/
theorem gammaBosonicFockCLM_tendsto_zero (T : UnboundedSelfAdjoint F)
    (U : ℝ → F →L[ℂ] F) (hflow : IsStoneFlow T U)
    (x : bosonicFock (ipSpaceOf : BookProof.TensorCore.IPSpace)) :
    Tendsto (fun t : ℝ =>
      gammaBosonicFockCLM (ipSpaceOf : BookProof.TensorCore.IPSpace) (U t) (hflow.2.2.1 t) x)
      (𝓝 0) (𝓝 x) := by
  classical
  rw [Metric.tendsto_nhds_nhds]
  intro ε hε
  have hsum := lp.hasSum_single (p := (2 : ENNReal))
    (E := fun k : ℕ => sector (bosonicProj (ipSpaceOf : BookProof.TensorCore.IPSpace) k))
    (by norm_num : (2 : ENNReal) ≠ ⊤) x
  have hev : ∀ᶠ s : Finset ℕ in Filter.atTop,
      (∑ i ∈ s, lp.single 2 i (x i)) ∈ Metric.ball x (ε / 4) :=
    hsum (Metric.ball_mem_nhds x (by linarith))
  obtain ⟨s, hs⟩ := hev.exists
  have hsdist : ‖(∑ i ∈ s, lp.single 2 i (x i)) - x‖ < ε / 4 := by
    simpa [Metric.mem_ball, dist_eq_norm] using hs
  set z : bosonicFock (ipSpaceOf : BookProof.TensorCore.IPSpace) :=
    ∑ i ∈ s, lp.single 2 i (x i) with hz
  -- each surviving coordinate is continuous, in the sector norm
  have hcoord : ∀ i ∈ s, Tendsto (fun t : ℝ =>
      ‖GammaProdSector (ipSpaceOf : BookProof.TensorCore.IPSpace) (U t : F →ₗ[ℂ] F) i (x i)
        - x i‖) (𝓝 0) (𝓝 0) := by
    intro i _
    simpa only [stoneMap] using tendsto_iff_norm_sub_tendsto_zero.mp
      (tendsto_GammaProdSector_zero T U hflow i (x i))
  have hfin : Tendsto (fun t : ℝ => ‖gammaBosonicFockCLM
      (ipSpaceOf : BookProof.TensorCore.IPSpace) (U t) (hflow.2.2.1 t) z - z‖)
      (𝓝 0) (𝓝 0) := by
    have hle : ∀ t : ℝ, ‖gammaBosonicFockCLM (ipSpaceOf : BookProof.TensorCore.IPSpace)
          (U t) (hflow.2.2.1 t) z - z‖
        ≤ ∑ i ∈ s, ‖GammaProdSector (ipSpaceOf : BookProof.TensorCore.IPSpace)
            (U t : F →ₗ[ℂ] F) i (x i) - x i‖ := by
      intro t
      have hrew : gammaBosonicFockCLM (ipSpaceOf : BookProof.TensorCore.IPSpace)
            (U t) (hflow.2.2.1 t) z - z
          = ∑ i ∈ s, (gammaBosonicFockCLM (ipSpaceOf : BookProof.TensorCore.IPSpace)
              (U t) (hflow.2.2.1 t) (lp.single 2 i (x i)) - lp.single 2 i (x i)) := by
        rw [hz, map_sum, Finset.sum_sub_distrib]
      rw [hrew]
      refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun i _ => ?_)
      rw [gammaBosonicFockCLM_single, ← lp.single_sub, lp.norm_single (by norm_num)]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
      (fun t => norm_nonneg _) hle
    simpa using tendsto_finset_sum s (fun i hi => hcoord i hi)
  obtain ⟨δ, hδ, hδz⟩ := Metric.tendsto_nhds_nhds.1 hfin (ε / 2) (by linarith)
  refine ⟨δ, hδ, fun t ht => ?_⟩
  have hsplit : gammaBosonicFockCLM (ipSpaceOf : BookProof.TensorCore.IPSpace) (U t)
        (hflow.2.2.1 t) x - x
      = gammaBosonicFockCLM (ipSpaceOf : BookProof.TensorCore.IPSpace) (U t)
          (hflow.2.2.1 t) (x - z)
        + (gammaBosonicFockCLM (ipSpaceOf : BookProof.TensorCore.IPSpace) (U t)
            (hflow.2.2.1 t) z - z)
        + (z - x) := by
    rw [map_sub]
    abel
  have hzx : ‖z - x‖ = ‖x - z‖ := norm_sub_rev z x
  have htz : ‖gammaBosonicFockCLM (ipSpaceOf : BookProof.TensorCore.IPSpace) (U t)
      (hflow.2.2.1 t) z - z‖ < ε / 2 := by
    have hd := hδz ht
    rw [dist_eq_norm] at hd
    simpa using hd
  rw [dist_eq_norm]
  calc ‖gammaBosonicFockCLM (ipSpaceOf : BookProof.TensorCore.IPSpace) (U t) (hflow.2.2.1 t)
          x - x‖
      ≤ ‖gammaBosonicFockCLM (ipSpaceOf : BookProof.TensorCore.IPSpace) (U t)
            (hflow.2.2.1 t) (x - z)‖
          + ‖gammaBosonicFockCLM (ipSpaceOf : BookProof.TensorCore.IPSpace) (U t)
              (hflow.2.2.1 t) z - z‖
          + ‖z - x‖ := by
        rw [hsplit]
        exact (norm_add_le _ _).trans (by gcongr; exact norm_add_le _ _)
    _ = ‖x - z‖ + ‖gammaBosonicFockCLM (ipSpaceOf : BookProof.TensorCore.IPSpace) (U t)
            (hflow.2.2.1 t) z - z‖ + ‖z - x‖ := by
        rw [gammaBosonicFockCLM_norm_eq]
    _ < ε := by rw [hzx]; linarith

end StoneFlow

section StoneFlowContinuous

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

omit [CompleteSpace F] in
/-- **The assembly is a one-parameter group**: `Γ(U s) ∘ Γ(U t) = Γ(U (s+t))` on the symmetric
Fock space. -/
theorem gammaBosonicFockCLM_group {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (T : UnboundedSelfAdjoint F) (U : ℝ → F →L[ℂ] F) (hflow : IsStoneFlow T U) (s t : ℝ) :
    (gammaBosonicFockCLM (ipSpaceOf : BookProof.TensorCore.IPSpace) (U s)
        (hflow.2.2.1 s)).comp
      (gammaBosonicFockCLM (ipSpaceOf : BookProof.TensorCore.IPSpace) (U t)
        (hflow.2.2.1 t))
      = gammaBosonicFockCLM (ipSpaceOf : BookProof.TensorCore.IPSpace) (U (s + t))
        (hflow.2.2.1 (s + t)) := by
  refine ContinuousLinearMap.ext fun x => lp.ext (funext fun n => ?_)
  show GammaProdSector (ipSpaceOf : BookProof.TensorCore.IPSpace) (U s : F →ₗ[ℂ] F) n
      (GammaProdSector (ipSpaceOf : BookProof.TensorCore.IPSpace) (U t : F →ₗ[ℂ] F) n (x n))
    = GammaProdSector (ipSpaceOf : BookProof.TensorCore.IPSpace) (U (s + t) : F →ₗ[ℂ] F) n (x n)
  have h : (↑(U (s + t)) : F →ₗ[ℂ] F) = (↑(U s) : F →ₗ[ℂ] F).comp (↑(U t) : F →ₗ[ℂ] F) := by
    rw [hflow.2.1 s t, ContinuousLinearMap.mul_def]
    rfl
  rw [h]
  exact LinearMap.congr_fun (GammaProdSector_comp (ipSpaceOf : BookProof.TensorCore.IPSpace)
    (↑(U s) : F →ₗ[ℂ] F) (↑(U t) : F →ₗ[ℂ] F) n) (x n)

omit [CompleteSpace F] in
/-- **The assembled bosonic family is strongly continuous in time at every time**: the group
law moves the question to the origin, where `gammaBosonicFockCLM_tendsto_zero` answers it. -/
theorem gammaBosonicFockCLM_continuous (T : UnboundedSelfAdjoint F)
    (U : ℝ → F →L[ℂ] F) (hflow : IsStoneFlow T U)
    (x : bosonicFock (ipSpaceOf : BookProof.TensorCore.IPSpace)) :
    Continuous (fun t : ℝ =>
      gammaBosonicFockCLM (ipSpaceOf : BookProof.TensorCore.IPSpace) (U t) (hflow.2.2.1 t) x) := by
  set G : ℝ → (bosonicFock (ipSpaceOf : BookProof.TensorCore.IPSpace) →L[ℂ]
      bosonicFock (ipSpaceOf : BookProof.TensorCore.IPSpace)) := fun t =>
    gammaBosonicFockCLM (ipSpaceOf : BookProof.TensorCore.IPSpace) (U t) (hflow.2.2.1 t) with hG
  have hcomp : ∀ a b : ℝ, (G a).comp (G b) = G (a + b) := fun a b =>
    gammaBosonicFockCLM_group T U hflow a b
  have hgroup : ∀ a b : ℝ, ∀ y, G (a + b) y = G a (G b y) := fun a b y => by
    rw [← hcomp a b]
    rfl
  refine continuous_iff_continuousAt.2 fun t₀ => ?_
  have h1 : Tendsto (fun t : ℝ => t - t₀) (𝓝 t₀) (𝓝 0) := by
    simpa using (continuous_sub_right t₀).tendsto t₀
  have h2 : Tendsto (fun t : ℝ => G (t - t₀) (G t₀ x)) (𝓝 t₀) (𝓝 (G t₀ x)) :=
    (gammaBosonicFockCLM_tendsto_zero T U hflow (G t₀ x)).comp h1
  have heq : (fun t : ℝ => G (t - t₀) (G t₀ x)) = fun t : ℝ => G t x := by
    funext t
    rw [← hgroup (t - t₀) t₀]
    have harg : t - t₀ + t₀ = t := by ring
    rw [harg]
  rw [heq] at h2
  exact h2

omit [CompleteSpace F] in
/-- **The product form of a Stone flow assembles into a strongly continuous one-parameter
group of isometries on the whole symmetric Fock space**: `Γ(U 0) = 1`, the group law, the norm
equality at every time, and strong continuity at the origin. -/
theorem gammaBosonicFockCLM_flow (T : UnboundedSelfAdjoint F)
    (U : ℝ → F →L[ℂ] F) (hflow : IsStoneFlow T U) :
    gammaBosonicFockCLM (ipSpaceOf : BookProof.TensorCore.IPSpace) (U 0) (hflow.2.2.1 0) = 1 ∧
      (∀ s t : ℝ, (gammaBosonicFockCLM (ipSpaceOf : BookProof.TensorCore.IPSpace) (U s)
          (hflow.2.2.1 s)).comp (gammaBosonicFockCLM
            (ipSpaceOf : BookProof.TensorCore.IPSpace) (U t) (hflow.2.2.1 t))
          = gammaBosonicFockCLM (ipSpaceOf : BookProof.TensorCore.IPSpace) (U (s + t))
            (hflow.2.2.1 (s + t))) ∧
      (∀ (t : ℝ) (x : bosonicFock (ipSpaceOf : BookProof.TensorCore.IPSpace)),
        ‖gammaBosonicFockCLM (ipSpaceOf : BookProof.TensorCore.IPSpace) (U t)
          (hflow.2.2.1 t) x‖ = ‖x‖) ∧
      (∀ x : bosonicFock (ipSpaceOf : BookProof.TensorCore.IPSpace), Tendsto
        (fun t : ℝ => gammaBosonicFockCLM (ipSpaceOf : BookProof.TensorCore.IPSpace) (U t)
          (hflow.2.2.1 t) x) (𝓝 0) (𝓝 x)) := by
  refine ⟨?_, fun s t => gammaBosonicFockCLM_group T U hflow s t,
    fun t x => gammaBosonicFockCLM_norm_eq (ipSpaceOf : BookProof.TensorCore.IPSpace)
      (U t) (hflow.2.2.1 t) x,
    fun x => gammaBosonicFockCLM_tendsto_zero T U hflow x⟩
  refine ContinuousLinearMap.ext fun x => lp.ext (funext fun n => ?_)
  refine Subtype.ext ?_
  rw [gammaBosonicFockCLM_coe, ContinuousLinearMap.one_apply]
  have h : (↑(U 0) : F →ₗ[ℂ] F) = LinearMap.id := by
    rw [hflow.1]
    rfl
  rw [h]
  exact GammaProd_id_apply (ipSpaceOf : BookProof.TensorCore.IPSpace) n _

end StoneFlowContinuous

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
