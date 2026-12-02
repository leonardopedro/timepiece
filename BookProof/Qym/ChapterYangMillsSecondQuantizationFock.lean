/-
Copyright (c) 2026 Leonard Pedro. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonard Pedro
-/
import BookProof.Qym.ChapterYangMillsSecondQuantizationStone
import BookProof.Qym.ChapterYangMillsSecondQuantizationTensorCLM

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
  one-particle map is an isometry**, and hence so is the assembly on every finite-particle
  vector;
* `memℓp_fiberwise`, `gammaFockIsometry`, **`gammaFockCLM`** — **the `ℓ²` estimate**: a family of
  norm-preserving fibre maps acts on the `ℓ²` direct sum, so the assembly of an isometric
  one-particle map is a linear isometry of the whole tensor Fock space, and in particular a
  continuous linear map with `‖Γ(U) x‖ = ‖x‖` (`gammaFockCLM_norm_eq`), given coordinatewise by
  `GammaProd` (`gammaFockCLM_coe`) and agreeing with `gammaFockOp` on finite-particle vectors
  (`gammaFockCLM_eq_gammaFockOp`);
* `GammaProd_comp`, `gammaFockCLM_comp`, `gammaFockCLM_one`, `gammaFockCLM_group` — the assembly
  is multiplicative, and `Γ(U s) ∘ Γ(U t) = Γ(U (s+t))`, `Γ(U 0) = 1`;
* `tendsto_GammaProd_zero`, **`gammaFockCLM_tendsto_zero`**, `gammaFockCLM_continuous` — **strong
  continuity on the whole tensor Fock space**, at every time.  The tail estimate is the
  `ℓ²` one: approximate the vector by a finite sum of `single`s (`lp.hasSum_single`), apply the
  levelwise continuity to the finitely many surviving coordinates, and control the discarded
  tail by the isometry;
* `gammaFockCLM_flow` — the package: **the product form of a Stone flow is a strongly continuous
  one-parameter group of isometries on the whole tensor Fock space**;
* `GammaProd_inner_adjoint` — **the product form is adjoint to the product form of the adjoint
  one-particle map**, on every level: `⟨Γ(U)⁽ⁿ⁾ x, y⟩ = ⟨x, Γ(U')⁽ⁿ⁾ y⟩` for an adjoint pair
  `U`, `U'`, by the same induction as `dGammaSum_inner_adjoint`;
* **`dGammaFockOp_norm_le_number`** — **the assembled bound against the number operator** on the
  tensor Fock space: `‖dΓ(A) x‖ ≤ ‖A‖ ‖dΓ(1) x‖` for a bounded `A` and a finite-particle `x`,
  the tensor-Fock analogue of `dGammaBosonicFockOp_norm_le_number`;
* **`dGammaFockOp_inner_adjoint`** — **the adjoint identity on finite-particle tensor-Fock
  vectors**: `⟨dΓ(A) x, y⟩ = ⟨x, dΓ(A*) y⟩` for an adjoint pair of one-particle linear maps;
* `gammaFockOp_stoneFlow_hasDerivAt`, `yangMills_fock_gammaBridge` — **the bridge on the Fock
  space**, one coordinate at a time: the derivative of the assembled family at `t = 0` is the
  assembled sum form;
* `fockSingle`, `lp_single_sum_eq` (with `fockSingle_sum_eq` as its special case),
  **`hasDerivAt_fockSingle`**, `dGammaFockOp`, **`gammaFockCLM_hasDerivAt`** — **the bridge in the
  Fock norm**: a finite-particle vector is the finite sum of its coordinate `single`s, `lp.single`
  is an isometric embedding so it carries derivatives, and hence the derivative at `t = 0` of
  `t ↦ Γ(U t) x` is `dΓ(-i A') x` as a `HasDerivAt` in `tensorFock H` itself, not coordinate by
  coordinate;
* **`hasDerivAt_of_group_shift`**, **`gammaFockCLM_hasDerivAt_at`** — **the bridge at every
  time**: a derivative at the origin propagates along a one-parameter group (`G (s+t) =
  G s ∘ G t`), so `t ↦ Γ(U t) x` is differentiable at every `a`, with derivative `Γ(U a)`
  applied to `dΓ(-i A') x`.  Only `Γ(U a)` is evaluated, so the group law is all that is needed
  — nothing about the differentiated operator has to be continuous.

## Boundaries

* The derivative is taken on a finite-particle vector all of whose levels are domain vectors (the
  hypothesis `hx`); the all-time statement moves the base point, not the hypothesis, because the
  group law reduces `t ↦ Γ(U t) x` at `a` to `Γ(U a)` applied to the curve at the origin.
  `dGammaFockOp` assembles the level sum forms on the finite-particle subspace; it is **not**
  proved to be a continuous linear map of the whole tensor Fock space, and it is **not** shown to
  be closable or to have a closed extension.  Two of the inputs such an argument needs are now
  available, and the remaining one is named:
  * **the level norm bound exists**: for a bounded one-particle operator `A`,
    `BookProof.SecondQuantTensorCLM.dGammaSum_opNorm_le` proves
    `‖dΓ(A)⁽ⁿ⁾ x‖ ≤ n ‖A‖ ‖x‖` on every level, with the operator-norm form
    `dGammaSumCLM_opNorm_le` and the sector form `dGammaSector_opNorm_le` (this module imports
    that chapter precisely for this reason);
  * **the adjoint identity exists**: `BookProof.SecondQuantBounded.dGammaSum_inner_adjoint`
    proves `⟨dΓ(A)⁽ⁿ⁾ x, y⟩ = ⟨x, dΓ(A*)⁽ⁿ⁾ y⟩` for an adjoint pair of one-particle maps, in the
    sector form `dGammaSector_inner_adjoint` and with the Hilbert adjoint in
    `dGammaSum_inner_adjointCLM`; the assembled version on finite-particle bosonic vectors is
    `dGammaBosonicFockOp_inner_adjoint` in the symmetric chapter.  So `dΓ` is adjoint to `dΓ` of
    the adjoint whenever the one-particle maps are;
  * **what is still missing** is the passage from the levels to a closed operator:
    `tensorFockFin` is the algebraic direct sum, and the domain of a closed extension would have
    to be described by a graph-norm completion of it (equivalently, a core on which
    `Σₙ n² ‖x n‖²` converges), which is a separate construction (a `Liggett`/quadratic-form or
    Kato–Rellich argument) that does not exist here.  For the *symmetric* Fock space that
    completion *is* now built, together with the extension of `dΓ(A)` to it:
    `BookProof/Qym/ChapterYangMillsSecondQuantizationGraphNorm.lean` constructs the graph domain,
    the bound `‖dΓ(A) x‖ ≤ ‖A‖ ‖dΓ(1) x‖` there, and the extension to the graph-norm completion
    (`dGammaGraphCompletion`, with `opNorm_dGammaGraphCompletion_le`).
  So the honest state is: the generator is known as a **sum form on the finite-particle
  subspace, differentiable at every time through `Γ`**, with the adjoint identity and the
  per-level `n ‖A‖` bound in hand, but neither closedness, closability nor essential
  self-adjointness of `dΓ` on `tensorFock H` is available, because the graph-norm domain is not
  constructed.  What *is* available is that
  the flow is not merely formally generated by it: `gammaFockCLM_hasDerivAt_at` proves the two
  curves differ by `o(t - a)` in the Fock norm.
* The symmetric (bosonic) Fock space version is
  `BookProof/Qym/ChapterYangMillsSecondQuantizationSymmetricFock.lean`, which proves
  `permOp σ ∘ Γ(B)⁽ⁿ⁾ = Γ(B)⁽ⁿ⁾ ∘ permOp σ` (`GammaProd_permOp`), sector preservation, the
  assembly on `bosonicFock`, the `ℓ²` estimate on the sectors (`gammaBosonicFockCLM`), and its
  strong continuity and one-parameter-group package (`gammaBosonicFockCLM_flow`).
* The `A99` instantiation inherits the Stone chapter's hypothesis: `A'` is any linear extension of
  `A99` off the core, and the bridge holds on the domain sector, where every vector is a core
  vector.
-/

namespace BookProof.SecondQuantFock

open BookProof.TensorCore BookProof.TensorPerm BookProof.SecondQuantRoute
open BookProof.SecondQuantSum BookProof.SecondQuantStone BookProof.DirectSumEsa
open BookProof.StoneBridge BookProof.ChapterStoneResolvent

open scoped TensorProduct Topology

open Filter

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

/-- **The product form is adjoint to the product form of the adjoint one-particle map**: if
`U` and `U'` are adjoint to each other on the one-particle space, then `Γ(U)⁽ⁿ⁾` and `Γ(U')⁽ⁿ⁾`
are adjoint to each other on `H^{⊗n}`, `⟨Γ(U)⁽ⁿ⁾ x, y⟩ = ⟨x, Γ(U')⁽ⁿ⁾ y⟩`.  The proof is the
same induction as `BookProof.SecondQuantBounded.dGammaSum_inner_adjoint`: on elementary tensors
the head is paired by `hU` and the tail by the induction hypothesis.  No boundedness or
completeness hypothesis is used, so `U` may be any one-particle map. -/
theorem GammaProd_inner_adjoint (Hs : BookProof.TensorCore.IPSpace)
    (U U' : Hs.carrier →ₗ[ℂ] Hs.carrier)
    (hU : ∀ x y : Hs.carrier, (inner ℂ (U x) y : ℂ) = inner ℂ x (U' y)) :
    ∀ (n : ℕ) (x y : (Hs.pow n).carrier),
      (inner ℂ (GammaProd Hs U n x) y : ℂ) = inner ℂ x (GammaProd Hs U' n y)
  | 0, x, y => by simp
  | n + 1, x, y => by
      refine TensorProduct.induction_on x ?_ ?_ ?_
      · simp
      · intro a b
        refine TensorProduct.induction_on y ?_ ?_ ?_
        · simp
        · intro c d
          rw [GammaProd_tmul Hs U n a b, GammaProd_tmul Hs U' n c d,
            BookProof.SecondQuantBounded.inner_tmul_pow Hs n (U a) c (GammaProd Hs U n b) d,
            BookProof.SecondQuantBounded.inner_tmul_pow Hs n a (U' c) b (GammaProd Hs U' n d),
            GammaProd_inner_adjoint Hs U U' hU n b d, hU a c]
        · intro u v hu hv
          rw [map_add, inner_add_right, hu, hv, inner_add_right]
      · intro u v hu hv
        rw [map_add, inner_add_left, hu, hv, inner_add_left]

/-! ## The assembly as a continuous linear map -/

/-- A family of norm-preserving maps between the fibres acts on the `ℓ²` direct sum: the
summands of `∑' n, ‖x n‖²` are unchanged. -/
theorem memℓp_fiberwise {ι : Type*} {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)]
    (e : ∀ i, E i → E i) (he : ∀ i x, ‖e i x‖ = ‖x‖) (f : lp E 2) :
    Memℓp (fun i => e i (f i)) 2 :=
  memℓp_gen (by
    simpa only [he] using (lp.memℓp f).summable (by norm_num : 0 < (2 : ENNReal).toReal))

/-- **The assembled product form of an isometric one-particle map**, as a linear isometry of
the tensor Fock space: on the coordinate `n` it is the level-`n` product form, and the
`ℓ²` norm is preserved because every level is. -/
def gammaFockIsometry (Hs : BookProof.TensorCore.IPSpace)
    (U : Hs.carrier →ₗᵢ[ℂ] Hs.carrier) : tensorFock Hs →ₗᵢ[ℂ] tensorFock Hs where
  toLinearMap :=
    { toFun := fun x =>
        ⟨fun n => gammaProdIsometry Hs U n (x n),
          memℓp_fiberwise (fun n => gammaProdIsometry Hs U n)
            (fun n x => (gammaProdIsometry Hs U n).norm_map x) x⟩
      map_add' := fun x y => by
        refine lp.ext (funext fun n => ?_)
        simp only [lp.coeFn_add, Pi.add_apply, map_add]
      map_smul' := fun c x => by
        refine lp.ext (funext fun n => ?_)
        simp only [lp.coeFn_smul, Pi.smul_apply, map_smul, RingHom.id_apply] }
  norm_map' := fun x => by
    have hp : 0 < (2 : ENNReal).toReal := by norm_num
    change ‖(⟨fun n => gammaProdIsometry Hs U n (x n), _⟩ : tensorFock Hs)‖ = ‖x‖
    rw [lp.norm_eq_tsum_rpow hp, lp.norm_eq_tsum_rpow hp]
    simp only [LinearIsometry.norm_map]

/-- **The assembly as a continuous linear map on the whole tensor Fock space**, for an
isometric one-particle map.  This is the `ℓ²` bound: the levelwise norm equality
`GammaProd_norm_eq` makes the summands of the Fock norm invariant. -/
def gammaFockCLM (Hs : BookProof.TensorCore.IPSpace) (U : Hs.carrier →L[ℂ] Hs.carrier)
    (hU : ∀ x : Hs.carrier, ‖U x‖ = ‖x‖) : tensorFock Hs →L[ℂ] tensorFock Hs :=
  (gammaFockIsometry Hs (linIsometryOf U hU)).toContinuousLinearMap

/-- The continuous assembly is the levelwise product form, coordinate by coordinate. -/
theorem gammaFockCLM_coe (Hs : BookProof.TensorCore.IPSpace)
    (U : Hs.carrier →L[ℂ] Hs.carrier) (hU : ∀ x : Hs.carrier, ‖U x‖ = ‖x‖)
    (x : tensorFock Hs) (n : ℕ) :
    gammaFockCLM Hs U hU x n = GammaProd Hs (U : Hs.carrier →ₗ[ℂ] Hs.carrier) n (x n) := by
  exact LinearMap.congr_fun (gammaProdIsometry_coe Hs (linIsometryOf U hU) n) (x n)

/-- The continuous assembly is an isometry: `‖Γ(U) x‖ = ‖x‖`. -/
theorem gammaFockCLM_norm_eq (Hs : BookProof.TensorCore.IPSpace)
    (U : Hs.carrier →L[ℂ] Hs.carrier) (hU : ∀ x : Hs.carrier, ‖U x‖ = ‖x‖)
    (x : tensorFock Hs) : ‖gammaFockCLM Hs U hU x‖ = ‖x‖ :=
  (gammaFockIsometry Hs (linIsometryOf U hU)).norm_map x

/-- On finite-particle vectors the continuous assembly is the algebraic one. -/
theorem gammaFockCLM_eq_gammaFockOp (Hs : BookProof.TensorCore.IPSpace)
    (U : Hs.carrier →L[ℂ] Hs.carrier) (hU : ∀ x : Hs.carrier, ‖U x‖ = ‖x‖)
    (x : tensorFockFin Hs) :
    gammaFockCLM Hs U hU (x : tensorFock Hs)
      = gammaFockOp Hs (U : Hs.carrier →ₗ[ℂ] Hs.carrier) x := by
  refine lp.ext (funext fun n => ?_)
  rw [gammaFockCLM_coe]
  exact (gammaFockOp_coe Hs (U : Hs.carrier →ₗ[ℂ] Hs.carrier) x n).symm

/-- **The product form is multiplicative**: `Γ(B)⁽ⁿ⁾ ∘ Γ(C)⁽ⁿ⁾ = Γ(B ∘ C)⁽ⁿ⁾`. -/
theorem GammaProd_comp (Hs : BookProof.TensorCore.IPSpace)
    (B C : Hs.carrier →ₗ[ℂ] Hs.carrier) (n : ℕ) :
    (GammaProd Hs B n).comp (GammaProd Hs C n) = GammaProd Hs (B.comp C) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [GammaProd_succ]
      rw [← ih]
      exact (TensorProduct.map_comp B (GammaProd Hs B n) C (GammaProd Hs C n)).symm

/-- The assembled family is multiplicative in the one-particle map. -/
theorem gammaFockCLM_comp (Hs : BookProof.TensorCore.IPSpace)
    (U V : Hs.carrier →L[ℂ] Hs.carrier) (hU : ∀ x : Hs.carrier, ‖U x‖ = ‖x‖)
    (hV : ∀ x : Hs.carrier, ‖V x‖ = ‖x‖) :
    (gammaFockCLM Hs U hU).comp (gammaFockCLM Hs V hV)
      = gammaFockCLM Hs (U.comp V) (fun x => by
          rw [ContinuousLinearMap.comp_apply, hU, hV]) := by
  refine ContinuousLinearMap.ext fun x => lp.ext (funext fun n => ?_)
  rw [ContinuousLinearMap.comp_apply, gammaFockCLM_coe, gammaFockCLM_coe, gammaFockCLM_coe]
  exact LinearMap.congr_fun (GammaProd_comp Hs (U : Hs.carrier →ₗ[ℂ] Hs.carrier)
    (V : Hs.carrier →ₗ[ℂ] Hs.carrier) n) (x n)

/-! ## Strong continuity on the tensor Fock space -/

/-- **The level-`n` product form is strongly continuous at the origin**, for every vector of
the tensor power: pure tensors follow from strong continuity of the one-particle flow and
the continuity of the tensor pairing, and the general case is linearity. -/
theorem tendsto_GammaProd_zero {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (T : UnboundedSelfAdjoint F) (U : ℝ → F →L[ℂ] F) (hflow : IsStoneFlow T U) :
    ∀ (n : ℕ) (x : ((ipSpaceOf : BookProof.TensorCore.IPSpace).pow n).carrier),
      Tendsto (fun t : ℝ =>
        GammaProd (ipSpaceOf : BookProof.TensorCore.IPSpace) (stoneMap U t) n x) (𝓝 0) (𝓝 x)
  | 0, x => by
      have hconst : (fun t : ℝ =>
          GammaProd (ipSpaceOf : BookProof.TensorCore.IPSpace) (stoneMap U t) 0 x)
          = fun _ => x := by
        funext t
        exact GammaProd_id_apply _ 0 x
      rw [hconst]
      exact tendsto_const_nhds
  | n + 1, x => by
      have hpure : ∀ (a : F) (b : ((ipSpaceOf : BookProof.TensorCore.IPSpace).pow n).carrier),
          Tendsto (fun t : ℝ =>
            GammaProd (ipSpaceOf : BookProof.TensorCore.IPSpace) (stoneMap U t) (n + 1)
              (a ⊗ₜ[ℂ] b)) (𝓝 0) (𝓝 (a ⊗ₜ[ℂ] b)) := by
        intro a b
        have h := tendsto_tmul (Hs := (ipSpaceOf : BookProof.TensorCore.IPSpace))
          (x := fun t : ℝ => stoneMap U t a)
          (y := fun t : ℝ =>
            GammaProd (ipSpaceOf : BookProof.TensorCore.IPSpace) (stoneMap U t) n b)
          (hflow.tendsto_zero a) (tendsto_GammaProd_zero T U hflow n b)
        simpa only [GammaProd_tmul] using h
      have hspan : x ∈ Submodule.span ℂ
          {t : F ⊗[ℂ] ((ipSpaceOf : BookProof.TensorCore.IPSpace).pow n).carrier |
            ∃ (p : F) (q : ((ipSpaceOf : BookProof.TensorCore.IPSpace).pow n).carrier),
              p ⊗ₜ[ℂ] q = t} := by
        rw [TensorProduct.span_tmul_eq_top]
        trivial
      induction hspan using Submodule.span_induction with
      | mem z hz =>
          obtain ⟨a, b, rfl⟩ := hz
          exact hpure a b
      | zero =>
          have h0 : (fun t : ℝ => GammaProd (ipSpaceOf : BookProof.TensorCore.IPSpace)
              (stoneMap U t) (n + 1) (0 : F ⊗[ℂ]
                ((ipSpaceOf : BookProof.TensorCore.IPSpace).pow n).carrier))
              = fun _ => (0 : F ⊗[ℂ]
                ((ipSpaceOf : BookProof.TensorCore.IPSpace).pow n).carrier) := by
            funext t
            simp
          rw [h0]
          exact tendsto_const_nhds
      | add u v _ _ hu hv =>
          have h : (fun t : ℝ =>
              GammaProd (ipSpaceOf : BookProof.TensorCore.IPSpace) (stoneMap U t) (n + 1)
                (u + v))
              = fun t : ℝ =>
                GammaProd (ipSpaceOf : BookProof.TensorCore.IPSpace) (stoneMap U t) (n + 1) u
                + GammaProd (ipSpaceOf : BookProof.TensorCore.IPSpace) (stoneMap U t)
                    (n + 1) v := by
            funext t
            exact map_add _ _ _
          rw [h]
          exact hu.add hv
      | smul c u _ hu =>
          have h : (fun t : ℝ =>
              GammaProd (ipSpaceOf : BookProof.TensorCore.IPSpace) (stoneMap U t) (n + 1)
                (c • u))
              = fun t : ℝ =>
                c • GammaProd (ipSpaceOf : BookProof.TensorCore.IPSpace) (stoneMap U t) (n + 1) u :=
            by
            funext t
            exact map_smul _ _ _
          rw [h]
          exact hu.const_smul c

/-- The assembly sends an elementary `ℓ²` `single` to the corresponding `single`. -/
theorem gammaFockCLM_single {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (U : F →L[ℂ] F) (hU : ∀ x : F, ‖U x‖ = ‖x‖) (n : ℕ)
    (a : ((ipSpaceOf : BookProof.TensorCore.IPSpace).pow n).carrier) :
    gammaFockCLM (ipSpaceOf : BookProof.TensorCore.IPSpace) U hU
        (lp.single 2 n a)
      = lp.single 2 n
        (GammaProd (ipSpaceOf : BookProof.TensorCore.IPSpace) (U : F →ₗ[ℂ] F) n a) := by
  classical
  refine lp.ext (funext fun m => ?_)
  rw [gammaFockCLM_coe]
  by_cases hm : m = n
  · subst hm
    simp [lp.single_apply]
  · simp [lp.single_apply, hm]

/-! ## Strong continuity of the assembly -/

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

omit [CompleteSpace F] in
/-- **The assembled family is strongly continuous at the origin on the whole tensor Fock
space.**  The estimate is the tail estimate: approximate the Fock vector by a finite sum of
`single`s, apply the levelwise continuity to the finitely many surviving coordinates, and
control the discarded tail by the isometry `gammaFockCLM_norm_eq`. -/
theorem gammaFockCLM_tendsto_zero (T : UnboundedSelfAdjoint F) (U : ℝ → F →L[ℂ] F)
    (hflow : IsStoneFlow T U) (x : tensorFock (ipSpaceOf : BookProof.TensorCore.IPSpace)) :
    Tendsto (fun t : ℝ =>
      gammaFockCLM (ipSpaceOf : BookProof.TensorCore.IPSpace) (U t) (hflow.2.2.1 t) x)
      (𝓝 0) (𝓝 x) := by
  classical
  rw [Metric.tendsto_nhds_nhds]
  intro ε hε
  -- a finite sum of `single`s close to `x`
  have hsum := lp.hasSum_single (p := (2 : ENNReal)) (E := fun k : ℕ =>
    ((ipSpaceOf : BookProof.TensorCore.IPSpace).pow k).carrier)
    (by norm_num : (2 : ENNReal) ≠ ⊤) x
  have hev : ∀ᶠ s : Finset ℕ in Filter.atTop,
      (∑ i ∈ s, lp.single 2 i (x i)) ∈ Metric.ball x (ε / 4) :=
    hsum (Metric.ball_mem_nhds x (by linarith))
  obtain ⟨s, hs⟩ := hev.exists
  have hsdist : ‖(∑ i ∈ s, lp.single 2 i (x i)) - x‖ < ε / 4 := by
    simpa [Metric.mem_ball, dist_eq_norm] using hs
  set z : tensorFock (ipSpaceOf : BookProof.TensorCore.IPSpace) :=
    ∑ i ∈ s, lp.single 2 i (x i) with hz
  -- finitely many coordinates, each continuous
  have hcoord : ∀ i ∈ s, Tendsto (fun t : ℝ =>
      ‖GammaProd (ipSpaceOf : BookProof.TensorCore.IPSpace) (stoneMap U t) i (x i)
        - x i‖) (𝓝 0) (𝓝 0) := by
    intro i _
    have h := tendsto_iff_norm_sub_tendsto_zero.mp
      (tendsto_GammaProd_zero T U hflow i (x i))
    simpa using h
  have hfin : Tendsto (fun t : ℝ =>
      ‖gammaFockCLM (ipSpaceOf : BookProof.TensorCore.IPSpace) (U t) (hflow.2.2.1 t) z - z‖)
      (𝓝 0) (𝓝 0) := by
    have hle : ∀ t : ℝ,
        ‖gammaFockCLM (ipSpaceOf : BookProof.TensorCore.IPSpace) (U t) (hflow.2.2.1 t) z - z‖
          ≤ ∑ i ∈ s, ‖GammaProd (ipSpaceOf : BookProof.TensorCore.IPSpace) (stoneMap U t) i
              (x i) - x i‖ := by
      intro t
      have hrew : gammaFockCLM (ipSpaceOf : BookProof.TensorCore.IPSpace) (U t)
            (hflow.2.2.1 t) z - z
          = ∑ i ∈ s, (gammaFockCLM (ipSpaceOf : BookProof.TensorCore.IPSpace) (U t)
              (hflow.2.2.1 t) (lp.single 2 i (x i)) - lp.single 2 i (x i)) := by
        rw [hz, map_sum, Finset.sum_sub_distrib]
      rw [hrew]
      refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun i _ => ?_)
      rw [gammaFockCLM_single, ← lp.single_sub, lp.norm_single (by norm_num)]
      exact le_rfl
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
      (fun t => norm_nonneg _) hle
    simpa using tendsto_finset_sum s (fun i hi => hcoord i hi)
  obtain ⟨δ, hδ, hδz⟩ := Metric.tendsto_nhds_nhds.1 hfin (ε / 2) (by linarith)
  refine ⟨δ, hδ, fun t ht => ?_⟩
  have hsplit : gammaFockCLM (ipSpaceOf : BookProof.TensorCore.IPSpace) (U t)
        (hflow.2.2.1 t) x - x
      = gammaFockCLM (ipSpaceOf : BookProof.TensorCore.IPSpace) (U t) (hflow.2.2.1 t) (x - z)
        + (gammaFockCLM (ipSpaceOf : BookProof.TensorCore.IPSpace) (U t) (hflow.2.2.1 t) z - z)
        + (z - x) := by
    rw [map_sub]
    abel
  have hzx : ‖z - x‖ = ‖x - z‖ := norm_sub_rev z x
  have htz : ‖gammaFockCLM (ipSpaceOf : BookProof.TensorCore.IPSpace) (U t) (hflow.2.2.1 t) z
      - z‖ < ε / 2 := by
    have hd := hδz ht
    rw [dist_eq_norm] at hd
    simpa using hd
  rw [dist_eq_norm]
  calc ‖gammaFockCLM (ipSpaceOf : BookProof.TensorCore.IPSpace) (U t) (hflow.2.2.1 t) x - x‖
      ≤ ‖gammaFockCLM (ipSpaceOf : BookProof.TensorCore.IPSpace) (U t) (hflow.2.2.1 t)
            (x - z)‖
          + ‖gammaFockCLM (ipSpaceOf : BookProof.TensorCore.IPSpace) (U t) (hflow.2.2.1 t) z - z‖
          + ‖z - x‖ := by
        rw [hsplit]
        exact (norm_add_le _ _).trans (by gcongr; exact norm_add_le _ _)
    _ = ‖x - z‖ + ‖gammaFockCLM (ipSpaceOf : BookProof.TensorCore.IPSpace) (U t)
            (hflow.2.2.1 t) z - z‖ + ‖z - x‖ := by
        rw [gammaFockCLM_norm_eq]
    _ < ε := by rw [hzx]; linarith

/-! ## The one-parameter group package -/

/-- `Γ(1) = 1` on the whole tensor Fock space. -/
theorem gammaFockCLM_one (Hs : BookProof.TensorCore.IPSpace) :
    gammaFockCLM Hs (1 : Hs.carrier →L[ℂ] Hs.carrier) (fun x => by simp) = 1 := by
  refine ContinuousLinearMap.ext fun x => lp.ext (funext fun n => ?_)
  rw [gammaFockCLM_coe, ContinuousLinearMap.one_apply]
  have h : (↑(1 : Hs.carrier →L[ℂ] Hs.carrier) : Hs.carrier →ₗ[ℂ] Hs.carrier)
      = LinearMap.id := rfl
  rw [h, GammaProd_id_apply]

/-- **The assembly is a one-parameter group**: `Γ(U s) ∘ Γ(U t) = Γ(U (s+t))`. -/
theorem gammaFockCLM_group (Hs : BookProof.TensorCore.IPSpace)
    (T : UnboundedSelfAdjoint Hs.carrier) (U : ℝ → Hs.carrier →L[ℂ] Hs.carrier)
    (hflow : IsStoneFlow T U) (s t : ℝ) :
    (gammaFockCLM Hs (U s) (hflow.2.2.1 s)).comp
        (gammaFockCLM Hs (U t) (hflow.2.2.1 t))
      = gammaFockCLM Hs (U (s + t)) (hflow.2.2.1 (s + t)) := by
  refine ContinuousLinearMap.ext fun x => lp.ext (funext fun n => ?_)
  rw [ContinuousLinearMap.comp_apply, gammaFockCLM_coe, gammaFockCLM_coe, gammaFockCLM_coe]
  have h : ((U (s + t) : Hs.carrier →L[ℂ] Hs.carrier) : Hs.carrier →ₗ[ℂ] Hs.carrier)
      = ((U s : Hs.carrier →L[ℂ] Hs.carrier) : Hs.carrier →ₗ[ℂ] Hs.carrier).comp
          ((U t : Hs.carrier →L[ℂ] Hs.carrier) : Hs.carrier →ₗ[ℂ] Hs.carrier) := by
    rw [hflow.2.1 s t, ContinuousLinearMap.mul_def]
    rfl
  rw [h]
  exact LinearMap.congr_fun (GammaProd_comp Hs
    ((U s : Hs.carrier →L[ℂ] Hs.carrier) : Hs.carrier →ₗ[ℂ] Hs.carrier)
    ((U t : Hs.carrier →L[ℂ] Hs.carrier) : Hs.carrier →ₗ[ℂ] Hs.carrier) n) (x n)

/-- **The assembled family is strongly continuous in time** on the whole tensor Fock space,
at every time: the group law moves the question to the origin, where
`gammaFockCLM_tendsto_zero` answers it. -/
theorem gammaFockCLM_continuous (Hs : BookProof.TensorCore.IPSpace)
    (T : UnboundedSelfAdjoint Hs.carrier) (U : ℝ → Hs.carrier →L[ℂ] Hs.carrier)
    (hflow : IsStoneFlow T U) (x : tensorFock Hs) :
    Continuous (fun t : ℝ => gammaFockCLM Hs (U t) (hflow.2.2.1 t) x) := by
  have hgroup : ∀ a b : ℝ,
      gammaFockCLM Hs (U (a + b)) (hflow.2.2.1 (a + b)) x
        = gammaFockCLM Hs (U a) (hflow.2.2.1 a)
            (gammaFockCLM Hs (U b) (hflow.2.2.1 b) x) := by
    intro a b
    rw [← gammaFockCLM_group Hs T U hflow a b]
    rfl
  refine continuous_iff_continuousAt.2 fun t₀ => ?_
  have h1 : Tendsto (fun t : ℝ => t - t₀) (𝓝 t₀) (𝓝 0) := by
    simpa using (continuous_sub_right t₀).tendsto t₀
  have h2 : Tendsto
      (fun t : ℝ => gammaFockCLM Hs (U (t - t₀)) (hflow.2.2.1 (t - t₀))
        (gammaFockCLM Hs (U t₀) (hflow.2.2.1 t₀) x)) (𝓝 t₀)
      (𝓝 (gammaFockCLM Hs (U t₀) (hflow.2.2.1 t₀) x)) :=
    (gammaFockCLM_tendsto_zero T U hflow (gammaFockCLM Hs (U t₀) (hflow.2.2.1 t₀) x)).comp h1
  have heq : (fun t : ℝ => gammaFockCLM Hs (U (t - t₀)) (hflow.2.2.1 (t - t₀))
        (gammaFockCLM Hs (U t₀) (hflow.2.2.1 t₀) x))
      = fun t : ℝ => gammaFockCLM Hs (U t) (hflow.2.2.1 t) x := by
    funext t
    rw [← hgroup (t - t₀) t₀]
    have harg : t - t₀ + t₀ = t := by ring
    rw [harg]
  rw [heq] at h2
  exact h2

/-- **The product form of a Stone flow assembles into a strongly continuous one-parameter
group of isometries on the whole tensor Fock space**: `Γ(U 0) = 1`, the group law, the norm
equality at every time, and strong continuity at the origin.  (Surjectivity of every `Γ(U t)`
follows from `Γ(U t) ∘ Γ(U (-t)) = 1`, i.e. from the group law at `t + (-t) = 0`.) -/
theorem gammaFockCLM_flow (Hs : BookProof.TensorCore.IPSpace)
    (T : UnboundedSelfAdjoint Hs.carrier) (U : ℝ → Hs.carrier →L[ℂ] Hs.carrier)
    (hflow : IsStoneFlow T U) :
    gammaFockCLM Hs (U 0) (hflow.2.2.1 0) = 1 ∧
      (∀ s t : ℝ, (gammaFockCLM Hs (U s) (hflow.2.2.1 s)).comp
        (gammaFockCLM Hs (U t) (hflow.2.2.1 t))
          = gammaFockCLM Hs (U (s + t)) (hflow.2.2.1 (s + t))) ∧
      (∀ (t : ℝ) (x : tensorFock Hs), ‖gammaFockCLM Hs (U t) (hflow.2.2.1 t) x‖ = ‖x‖) ∧
      (∀ x : tensorFock Hs, Tendsto
        (fun t : ℝ => gammaFockCLM Hs (U t) (hflow.2.2.1 t) x) (𝓝 0) (𝓝 x)) := by
  refine ⟨?_, gammaFockCLM_group Hs T U hflow, fun t x => gammaFockCLM_norm_eq Hs (U t)
    (hflow.2.2.1 t) x, fun x => gammaFockCLM_tendsto_zero T U hflow x⟩
  refine ContinuousLinearMap.ext fun x => lp.ext (funext fun n => ?_)
  rw [gammaFockCLM_coe, ContinuousLinearMap.one_apply]
  have h : (↑(U 0) : Hs.carrier →ₗ[ℂ] Hs.carrier) = LinearMap.id := by
    rw [hflow.1]
    rfl
  rw [h, GammaProd_id_apply]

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

/-! ## The derivative in the Fock norm -/

/-- **The sum form assembled on the finite-particle subspace**: on the coordinate `n` it is the
level-`n` sum form `dΓ(A)⁽ⁿ⁾`.  This is the operator the assembled product flow differentiates
to (`gammaFockCLM_hasDerivAt`), exactly as `dΓ` is the derivative of `Γ` one level at a time. -/
def dGammaFockOp (Hs : BookProof.TensorCore.IPSpace)
    (A : Hs.carrier →ₗ[ℂ] Hs.carrier) : tensorFockFin Hs →ₗ[ℂ] tensorFock Hs :=
  dsOp (fun n : ℕ =>
    (dGammaSum Hs A n).comp (Submodule.topEquiv (M := (Hs.pow n).carrier)).toLinearMap)

/-- The assembled sum form is the levelwise sum form, coordinate by coordinate. -/
@[simp] theorem dGammaFockOp_coe (Hs : BookProof.TensorCore.IPSpace)
    (A : Hs.carrier →ₗ[ℂ] Hs.carrier) (x : tensorFockFin Hs) (n : ℕ) :
    coordsOf Hs (dGammaFockOp Hs A x) n = dGammaSum Hs A n (coords Hs x n) := by
  unfold dGammaFockOp coordsOf
  rfl

/-- The assembled sum form, stated on the coordinates of the tensor Fock space itself. -/
theorem dGammaFockOp_apply (Hs : BookProof.TensorCore.IPSpace)
    (A : Hs.carrier →ₗ[ℂ] Hs.carrier) (x : tensorFockFin Hs) (n : ℕ) :
    (dGammaFockOp Hs A x : tensorFock Hs) n = dGammaSum Hs A n (coords Hs x n) := by
  unfold dGammaFockOp coords
  rfl

omit [CompleteSpace F] in
/-- **The assembled bound against the number operator on the tensor Fock space**: on
finite-particle vectors the assembled sum form obeys `‖dΓ(A) x‖ ≤ ‖A‖ ‖dΓ(1) x‖`, where `dΓ(1)`
is the number operator (`dGammaSum_id_apply`).  This is the tensor-Fock analogue of
`dGammaBosonicFockOp_norm_le_number`: summing the level bound
`BookProof.SecondQuantTensorCLM.dGammaSum_opNorm_le` over the `ℓ²` coordinates, with
`‖n • y‖ = n ‖y‖` on each level, moves the whole growth of the level bound into `dΓ(1) x`.  The
estimate therefore controls `dΓ(A)` on the graph-norm domain `{x | Σₙ n²‖x n‖² < ∞}`. -/
theorem dGammaFockOp_norm_le_number (A : F →L[ℂ] F)
    (x : tensorFockFin (ipSpaceOf : BookProof.TensorCore.IPSpace)) :
    ‖(dGammaFockOp (ipSpaceOf : BookProof.TensorCore.IPSpace)
        (A : F →ₗ[ℂ] F) x : tensorFock (ipSpaceOf : BookProof.TensorCore.IPSpace))‖
      ≤ ‖A‖ * ‖(dGammaFockOp (ipSpaceOf : BookProof.TensorCore.IPSpace)
        (LinearMap.id : F →ₗ[ℂ] F) x : tensorFock
          (ipSpaceOf : BookProof.TensorCore.IPSpace))‖ := by
  classical
  have hp : 0 < (2 : ENNReal).toReal := by norm_num
  have h2 : ((2 : ENNReal).toReal) = 2 := by norm_num
  set s : Finset ℕ := x.2.1.toFinset with hs
  have hsupp : ∀ n : ℕ, n ∉ s → coords (ipSpaceOf : BookProof.TensorCore.IPSpace) x n = 0 := by
    intro n hn
    by_contra hne
    exact hn (hs ▸ (Set.Finite.mem_toFinset (hs := x.2.1)).mpr hne)
  have hlev : ∀ n : ℕ,
      ‖((dGammaFockOp (ipSpaceOf : BookProof.TensorCore.IPSpace)
          (A : F →ₗ[ℂ] F) x : tensorFock (ipSpaceOf : BookProof.TensorCore.IPSpace)) n)‖
        ≤ ‖A‖ * ‖((dGammaFockOp (ipSpaceOf : BookProof.TensorCore.IPSpace)
          (LinearMap.id : F →ₗ[ℂ] F) x : tensorFock
            (ipSpaceOf : BookProof.TensorCore.IPSpace)) n)‖ := by
    intro n
    rw [dGammaFockOp_apply, dGammaFockOp_apply, dGammaSum_id_apply, norm_smul,
      RCLike.norm_natCast]
    exact (BookProof.SecondQuantTensorCLM.dGammaSum_opNorm_le
      (ipSpaceOf : BookProof.TensorCore.IPSpace) A n
      (coords (ipSpaceOf : BookProof.TensorCore.IPSpace) x n)).trans_eq (by ring)
  have hD0 : ∀ n : ℕ, n ∉ s → ((dGammaFockOp (ipSpaceOf : BookProof.TensorCore.IPSpace)
      (A : F →ₗ[ℂ] F) x : tensorFock (ipSpaceOf : BookProof.TensorCore.IPSpace)) n) = 0 := by
    intro n hn
    rw [dGammaFockOp_apply, hsupp n hn, map_zero]
  have hN0 : ∀ n : ℕ, n ∉ s → ((dGammaFockOp (ipSpaceOf : BookProof.TensorCore.IPSpace)
      (LinearMap.id : F →ₗ[ℂ] F) x : tensorFock
        (ipSpaceOf : BookProof.TensorCore.IPSpace)) n) = 0 := by
    intro n hn
    rw [dGammaFockOp_apply, hsupp n hn, map_zero]
  have hDsum : ‖(dGammaFockOp (ipSpaceOf : BookProof.TensorCore.IPSpace)
        (A : F →ₗ[ℂ] F) x : tensorFock (ipSpaceOf : BookProof.TensorCore.IPSpace))‖ ^ 2
      = ∑ n ∈ s, ‖((dGammaFockOp (ipSpaceOf : BookProof.TensorCore.IPSpace)
        (A : F →ₗ[ℂ] F) x : tensorFock
          (ipSpaceOf : BookProof.TensorCore.IPSpace)) n)‖ ^ 2 := by
    have h := lp.norm_rpow_eq_tsum hp (dGammaFockOp
      (ipSpaceOf : BookProof.TensorCore.IPSpace) (A : F →ₗ[ℂ] F) x)
    simp only [h2, Real.rpow_two] at h
    rw [h, tsum_eq_sum (s := s) (fun n hn => by rw [hD0 n hn, norm_zero]; norm_num)]
  have hNsum : ‖(dGammaFockOp (ipSpaceOf : BookProof.TensorCore.IPSpace)
        (LinearMap.id : F →ₗ[ℂ] F) x : tensorFock
          (ipSpaceOf : BookProof.TensorCore.IPSpace))‖ ^ 2
      = ∑ n ∈ s, ‖((dGammaFockOp (ipSpaceOf : BookProof.TensorCore.IPSpace)
        (LinearMap.id : F →ₗ[ℂ] F) x : tensorFock
          (ipSpaceOf : BookProof.TensorCore.IPSpace)) n)‖ ^ 2 := by
    have h := lp.norm_rpow_eq_tsum hp (dGammaFockOp
      (ipSpaceOf : BookProof.TensorCore.IPSpace) (LinearMap.id : F →ₗ[ℂ] F) x)
    simp only [h2, Real.rpow_two] at h
    rw [h, tsum_eq_sum (s := s) (fun n hn => by rw [hN0 n hn, norm_zero]; norm_num)]
  have hmom : ‖(dGammaFockOp (ipSpaceOf : BookProof.TensorCore.IPSpace)
        (A : F →ₗ[ℂ] F) x : tensorFock (ipSpaceOf : BookProof.TensorCore.IPSpace))‖ ^ 2
      ≤ ‖A‖ ^ 2 * ‖(dGammaFockOp (ipSpaceOf : BookProof.TensorCore.IPSpace)
        (LinearMap.id : F →ₗ[ℂ] F) x : tensorFock
          (ipSpaceOf : BookProof.TensorCore.IPSpace))‖ ^ 2 := by
    rw [hDsum, hNsum, Finset.mul_sum]
    refine Finset.sum_le_sum (fun n _ => ?_)
    exact (pow_le_pow_left₀ (norm_nonneg _) (hlev n) 2).trans_eq (mul_pow _ _ 2)
  have hs : ‖(dGammaFockOp (ipSpaceOf : BookProof.TensorCore.IPSpace)
        (A : F →ₗ[ℂ] F) x : tensorFock (ipSpaceOf : BookProof.TensorCore.IPSpace))‖ ^ 2
      ≤ (‖A‖ * ‖(dGammaFockOp (ipSpaceOf : BookProof.TensorCore.IPSpace)
        (LinearMap.id : F →ₗ[ℂ] F) x : tensorFock
          (ipSpaceOf : BookProof.TensorCore.IPSpace))‖) ^ 2 := by
    rw [mul_pow]
    exact hmom
  have h := Real.sqrt_le_sqrt hs
  rwa [Real.sqrt_sq (norm_nonneg _),
    Real.sqrt_sq (mul_nonneg (norm_nonneg _) (norm_nonneg _))] at h

omit [CompleteSpace F] in
/-- **The adjoint identity on finite-particle tensor-Fock vectors**: if `A` and `A'` are
adjoint to each other on the one-particle space, then the assembled sum forms are adjoint to
each other on `tensorFock`, `⟨dΓ(A) x, y⟩ = ⟨x, dΓ(A') y⟩` for finite-particle `x`, `y` — the
tensor-Fock analogue of `dGammaBosonicFockOp_inner_adjoint`.  The `ℓ²` inner product is the sum
of the fibrewise ones (`lp.inner_eq_tsum`); both vectors have finite support, so only finitely
many coordinates contribute, and there the level identity
`BookProof.SecondQuantBounded.dGammaSum_inner_adjoint` applies. -/
theorem dGammaFockOp_inner_adjoint (A A' : F →ₗ[ℂ] F)
    (hA : ∀ x y : F, (inner ℂ (A x) y : ℂ) = inner ℂ x (A' y))
    (x y : tensorFockFin (ipSpaceOf : BookProof.TensorCore.IPSpace)) :
    (inner ℂ (dGammaFockOp (ipSpaceOf : BookProof.TensorCore.IPSpace) A x :
        tensorFock (ipSpaceOf : BookProof.TensorCore.IPSpace))
        (y : tensorFock (ipSpaceOf : BookProof.TensorCore.IPSpace)) : ℂ)
      = inner ℂ (x : tensorFock (ipSpaceOf : BookProof.TensorCore.IPSpace))
          (dGammaFockOp (ipSpaceOf : BookProof.TensorCore.IPSpace) A' y :
            tensorFock (ipSpaceOf : BookProof.TensorCore.IPSpace)) := by
  classical
  set s : Finset ℕ := x.2.1.toFinset with hs
  set t : Finset ℕ := y.2.1.toFinset with ht
  have hxs : ∀ n : ℕ, n ∉ s → x.1 n = 0 := by
    intro n hn
    by_contra hne
    exact hn (hs ▸ (Set.Finite.mem_toFinset (hs := x.2.1)).mpr hne)
  have hys : ∀ n : ℕ, n ∉ t → y.1 n = 0 := by
    intro n hn
    by_contra hne
    exact hn (ht ▸ (Set.Finite.mem_toFinset (hs := y.2.1)).mpr hne)
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  rw [tsum_eq_sum (s := s ∪ t) (fun n hn => ?_),
    tsum_eq_sum (s := s ∪ t) (fun n hn => ?_)]
  · refine Finset.sum_congr rfl fun n _ => ?_
    rw [dGammaFockOp_apply, dGammaFockOp_apply]
    exact BookProof.SecondQuantBounded.dGammaSum_inner_adjoint (Hs := ipSpaceOf) A A' hA n
      (x.1 n) (y.1 n)
  · have hx0 : x.1 n = 0 := hxs n (fun h => hn (Finset.mem_union_left _ h))
    simp only [hx0, inner_zero_left]
  · have hy0 : y.1 n = 0 := hys n (fun h => hn (Finset.mem_union_right _ h))
    simp only [dGammaFockOp_apply, hy0, inner_zero_right]

/-- The coordinate of an `ℓ²` `single` at its own index. -/
theorem lp_single_coe_same {ι : Type*} {E : ι → Type*}
    [∀ i, NormedAddCommGroup (E i)] [DecidableEq ι] (n : ι) (a : E n) :
    ((lp.single 2 n a : lp E 2) : ∀ k, E k) n = a := by
  rw [lp.single_apply, Pi.single_eq_same]

/-- The coordinate of an `ℓ²` `single` at another index. -/
theorem lp_single_coe_of_ne {ι : Type*} {E : ι → Type*}
    [∀ i, NormedAddCommGroup (E i)] [DecidableEq ι] {n m : ι} (h : m ≠ n) (a : E n) :
    ((lp.single 2 n a : lp E 2) : ∀ k, E k) m = 0 := by
  rw [lp.single_apply, Pi.single_eq_of_ne h]

/-- The `ℓ²` `single` of the tensor Fock space supported at particle number `n`. -/
def fockSingle (Hs : IPSpace) (n : ℕ) (a : (Hs.pow n).carrier) : tensorFock Hs :=
  lp.single 2 n a

/-- `lp.single` is a linear isometric embedding, so it carries derivatives. -/
theorem hasDerivAt_lp_single {ι : Type*} {E : ι → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℂ (E i)] [DecidableEq ι]
    (n : ι) {g : ℝ → E n} {g' : E n} (h : HasDerivAt g g' 0) :
    HasDerivAt (fun t : ℝ => lp.single 2 n (g t)) (lp.single 2 n g') 0 := by
  let L : E n →ₗ[ℂ] lp E 2 :=
    { toFun := fun a => lp.single 2 n a
      map_add' := fun a b => lp.single_add 2 n a b
      map_smul' := fun c a => lp.single_smul 2 n c a }
  have hL : ∀ a : E n, ‖L a‖ = ‖a‖ := fun a => lp.norm_single (by norm_num) n a
  let Lc : E n →L[ℂ] lp E 2 := L.mkContinuous 1 fun a => by rw [hL a]; simp
  let Lr : E n →L[ℝ] lp E 2 := Lc.restrictScalars ℝ
  have hFr : HasFDerivAt (fun a => Lr a) Lr (g 0) := Lr.hasFDerivAt
  have hcomp : HasDerivAt (fun t : ℝ => Lc (g t)) (Lc g') 0 := by
    have := HasFDerivAt.comp_hasDerivAt (x := (0 : ℝ)) (f := g) (f' := g')
      (l := fun a => Lr a) (l' := Lr) (hl := hFr) (hf := h)
    simpa [Lr, Lc] using this
  have happ : ∀ a : E n, Lc a = lp.single 2 n a := fun a => by
    rw [LinearMap.mkContinuous_apply]
    rfl
  have hcoe : (fun t : ℝ => lp.single 2 n (g t)) = fun t : ℝ => Lc (g t) := by
    funext t
    exact (happ (g t)).symm
  rw [hcoe, ← happ g']
  exact hcomp

/-- `fockSingle` is an isometric embedding, so it carries derivatives. -/
theorem hasDerivAt_fockSingle (Hs : IPSpace) (n : ℕ)
    {g : ℝ → (Hs.pow n).carrier} {g' : (Hs.pow n).carrier} (h : HasDerivAt g g' 0) :
    HasDerivAt (fun t : ℝ => fockSingle Hs n (g t)) (fockSingle Hs n g') 0 :=
  hasDerivAt_lp_single n h

/-- A vector of an `ℓ²` direct sum supported in a finite set is the finite sum of its
coordinate `single`s.  This is the abstract form of `fockSingle_sum_eq`, used on the tensor Fock
space and again on the symmetric one (whose fibres are the sectors). -/
theorem lp_single_sum_eq {ι : Type*} {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)]
    [DecidableEq ι] (s : Finset ι) (f : lp E 2) (hf : ∀ n : ι, n ∉ s → f n = 0) :
    (∑ n ∈ s, lp.single 2 n (f n)) = f := by
  classical
  refine lp.ext (funext fun m => ?_)
  rw [lp.coeFn_sum, Finset.sum_apply]
  have hterm : ∀ n ∈ s, ((lp.single 2 n (f n) : lp E 2) : ∀ k, E k) m
      = if m = n then (f : ∀ k, E k) m else 0 := by
    intro n _
    by_cases h : m = n
    · subst h
      rw [if_pos rfl]
      exact lp_single_coe_same m (f m)
    · rw [if_neg h]
      exact lp_single_coe_of_ne h (f n)
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq s m (fun _ : ι => (f : ∀ k, E k) m)]
  by_cases hm : m ∈ s
  · simp [hm]
  · simp [hm, hf m hm]

/-- A finite-particle vector is the finite sum of its coordinate `single`s. -/
theorem fockSingle_sum_eq (Hs : IPSpace) (s : Finset ℕ) (f : tensorFock Hs)
    (hf : ∀ n : ℕ, n ∉ s → f n = 0) :
    (∑ n ∈ s, fockSingle Hs n (f n)) = f :=
  lp_single_sum_eq s f hf

omit [CompleteSpace F] in
/-- **The bridge in the Fock norm.**  On a finite-particle vector whose every level is a domain
vector, the derivative at `t = 0` of `t ↦ Γ(U t) x` is the assembled sum form
`dΓ(-i A') x` — a `HasDerivAt` in `tensorFock H`, not coordinate by coordinate. -/
theorem gammaFockCLM_hasDerivAt (T : UnboundedSelfAdjoint F) (U : ℝ → F →L[ℂ] F)
    (hflow : IsStoneFlow T U) (D : Submodule ℂ F) (Hc : D →ₗ[ℂ] F)
    (hext : ∀ v : D, ∃ hv : (v : F) ∈ T.domain, T.op ⟨(v : F), hv⟩ = Hc v)
    (A' : F →ₗ[ℂ] F) (hA' : ∀ v : D, A' (v : F) = Hc v)
    (x : tensorFockFin (ipSpaceOf : BookProof.TensorCore.IPSpace))
    (hx : ∀ n : ℕ, coords (ipSpaceOf : BookProof.TensorCore.IPSpace) x n
      ∈ LinearMap.range (inclPow (ipSpaceOf : BookProof.TensorCore.IPSpace) D n).toLinearMap) :
    HasDerivAt
      (fun t : ℝ => gammaFockCLM (ipSpaceOf : BookProof.TensorCore.IPSpace) (U t)
        (hflow.2.2.1 t) (x : tensorFock (ipSpaceOf : BookProof.TensorCore.IPSpace)))
      (dGammaFockOp (ipSpaceOf : BookProof.TensorCore.IPSpace) ((-Complex.I) • A') x) 0 := by
  classical
  set s : Finset ℕ := x.2.1.toFinset with hs
  have hsupp : ∀ n : ℕ, n ∉ s → coords (ipSpaceOf : BookProof.TensorCore.IPSpace) x n = 0 := by
    intro n hn
    by_contra hne
    exact hn ((Set.Finite.mem_toFinset (hs := x.2.1)).mpr hne)
  let xamb : tensorFock (ipSpaceOf : BookProof.TensorCore.IPSpace) := x.1
  have hxamb : ∀ n : ℕ, coords (ipSpaceOf : BookProof.TensorCore.IPSpace) x n = xamb n :=
    fun n => rfl
  have hdecomp : (∑ n ∈ s, fockSingle (ipSpaceOf : BookProof.TensorCore.IPSpace) n
      (coords (ipSpaceOf : BookProof.TensorCore.IPSpace) x n)) = xamb :=
    fockSingle_sum_eq _ s xamb (fun n hn => by simpa only [hxamb n] using hsupp n hn)
  have hcurve : (fun t : ℝ => gammaFockCLM (ipSpaceOf : BookProof.TensorCore.IPSpace) (U t)
        (hflow.2.2.1 t) xamb)
      = fun t : ℝ => ∑ n ∈ s, fockSingle (ipSpaceOf : BookProof.TensorCore.IPSpace) n
          (GammaProd (ipSpaceOf : BookProof.TensorCore.IPSpace) (stoneMap U t) n
            (coords (ipSpaceOf : BookProof.TensorCore.IPSpace) x n)) := by
    funext t
    rw [← hdecomp, map_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    change gammaFockCLM (ipSpaceOf : BookProof.TensorCore.IPSpace) (U t) (hflow.2.2.1 t)
        (lp.single 2 n (coords (ipSpaceOf : BookProof.TensorCore.IPSpace) x n))
      = lp.single 2 n (GammaProd (ipSpaceOf : BookProof.TensorCore.IPSpace) (stoneMap U t) n
          (coords (ipSpaceOf : BookProof.TensorCore.IPSpace) x n))
    rw [gammaFockCLM_single]
    rfl
  rw [show (fun t : ℝ => gammaFockCLM (ipSpaceOf : BookProof.TensorCore.IPSpace) (U t)
        (hflow.2.2.1 t) (x : tensorFock (ipSpaceOf : BookProof.TensorCore.IPSpace)))
      = fun t : ℝ => gammaFockCLM (ipSpaceOf : BookProof.TensorCore.IPSpace) (U t)
          (hflow.2.2.1 t) xamb from rfl, hcurve]
  have hterm : ∀ n ∈ s, HasDerivAt
      (fun t : ℝ => fockSingle (ipSpaceOf : BookProof.TensorCore.IPSpace) n
        (GammaProd (ipSpaceOf : BookProof.TensorCore.IPSpace) (stoneMap U t) n
          (coords (ipSpaceOf : BookProof.TensorCore.IPSpace) x n)))
      (fockSingle (ipSpaceOf : BookProof.TensorCore.IPSpace) n
        (dGammaSum (ipSpaceOf : BookProof.TensorCore.IPSpace) ((-Complex.I) • A') n
          (coords (ipSpaceOf : BookProof.TensorCore.IPSpace) x n))) 0 := by
    intro n _
    refine hasDerivAt_fockSingle _ n ?_
    simpa only [gammaFockOp_coe] using
      gammaFockOp_stoneFlow_hasDerivAt T U hflow D Hc hext A' hA' x hx n
  have hval : (∑ n ∈ s, fockSingle (ipSpaceOf : BookProof.TensorCore.IPSpace) n
        (dGammaSum (ipSpaceOf : BookProof.TensorCore.IPSpace) ((-Complex.I) • A') n
          (coords (ipSpaceOf : BookProof.TensorCore.IPSpace) x n)))
      = dGammaFockOp (ipSpaceOf : BookProof.TensorCore.IPSpace) ((-Complex.I) • A') x := by
    refine fockSingle_sum_eq _ s
      (dGammaFockOp (ipSpaceOf : BookProof.TensorCore.IPSpace) ((-Complex.I) • A') x)
      (fun n hn => ?_)
    change coordsOf (ipSpaceOf : BookProof.TensorCore.IPSpace)
      (dGammaFockOp (ipSpaceOf : BookProof.TensorCore.IPSpace) ((-Complex.I) • A') x) n = 0
    rw [dGammaFockOp_coe, hsupp n hn, map_zero]
  have hfun : (∑ n ∈ s, fun t : ℝ => fockSingle (ipSpaceOf : BookProof.TensorCore.IPSpace) n
        (GammaProd (ipSpaceOf : BookProof.TensorCore.IPSpace) (stoneMap U t) n
          (coords (ipSpaceOf : BookProof.TensorCore.IPSpace) x n)))
      = fun t : ℝ => ∑ n ∈ s, fockSingle (ipSpaceOf : BookProof.TensorCore.IPSpace) n
        (GammaProd (ipSpaceOf : BookProof.TensorCore.IPSpace) (stoneMap U t) n
          (coords (ipSpaceOf : BookProof.TensorCore.IPSpace) x n)) := by
    funext t
    rw [Finset.sum_apply]
  have hmain := HasDerivAt.sum hterm
  rw [hval, hfun] at hmain
  exact hmain

/-! ## The bridge at every time -/

/-- **A derivative at the origin propagates along a one-parameter group**: if a family of
continuous linear maps satisfies `G (s + t) = G s ∘ G t` and the curve `t ↦ G t x` is
differentiable at the origin, then the curve is differentiable at every time `a`, with
derivative `G a` applied to the derivative at the origin.  Only `G a` is ever evaluated, so
the group law is all that is needed — no continuity of the differentiated operator. -/
theorem hasDerivAt_of_group_shift {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (G : ℝ → (E →L[ℂ] E)) (hG : ∀ s t : ℝ, G (s + t) = (G s).comp (G t))
    {x y : E} (h0 : HasDerivAt (fun t : ℝ => G t x) y 0) (a : ℝ) :
    HasDerivAt (fun t : ℝ => G t x) (G a y) a := by
  have hfun : (fun t : ℝ => G t x) = fun t : ℝ => G a (G (t - a) x) := by
    funext t
    have h1 : a + (t - a) = t := by ring
    show G t x = G a (G (t - a) x)
    conv_lhs => rw [← h1]
    rw [hG a (t - a)]
    rfl
  rw [hfun]
  have hshift : HasDerivAt (fun t : ℝ => G (t - a) x) y a := by
    have h := HasDerivAt.comp_add_const (x := a) (a := -a) (f := fun u : ℝ => G u x)
      (f' := y) (by simpa using h0)
    simpa [sub_eq_add_neg] using h
  have hstep : HasDerivAt (fun t : ℝ => G a (G (t - a) x)) (G a y) a := by
    have h := ((G a).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt (x := a) hshift
    simpa using h
  exact hstep

omit [CompleteSpace F] in
/-- **The bridge at every time, not only at `t = 0`.**  The derivative at the origin
(`gammaFockCLM_hasDerivAt`) transported by the group law gives the derivative at an arbitrary
time `a`: `Γ(U a)` applied to the derivative at the origin.  The hypothesis on the vector is
unchanged — the domain vectors are only ever differentiated at `t = 0`. -/
theorem gammaFockCLM_hasDerivAt_at (T : UnboundedSelfAdjoint F) (U : ℝ → F →L[ℂ] F)
    (hflow : IsStoneFlow T U) (D : Submodule ℂ F) (Hc : D →ₗ[ℂ] F)
    (hext : ∀ v : D, ∃ hv : (v : F) ∈ T.domain, T.op ⟨(v : F), hv⟩ = Hc v)
    (A' : F →ₗ[ℂ] F) (hA' : ∀ v : D, A' (v : F) = Hc v)
    (x : tensorFockFin (ipSpaceOf : BookProof.TensorCore.IPSpace))
    (hx : ∀ n : ℕ, coords (ipSpaceOf : BookProof.TensorCore.IPSpace) x n
      ∈ LinearMap.range (inclPow (ipSpaceOf : BookProof.TensorCore.IPSpace) D n).toLinearMap)
    (a : ℝ) :
    HasDerivAt
      (fun t : ℝ => gammaFockCLM (ipSpaceOf : BookProof.TensorCore.IPSpace) (U t)
        (hflow.2.2.1 t) (x : tensorFock (ipSpaceOf : BookProof.TensorCore.IPSpace)))
      (gammaFockCLM (ipSpaceOf : BookProof.TensorCore.IPSpace) (U a) (hflow.2.2.1 a)
        (dGammaFockOp (ipSpaceOf : BookProof.TensorCore.IPSpace) ((-Complex.I) • A') x)) a := by
  let G : ℝ → (tensorFock (ipSpaceOf : BookProof.TensorCore.IPSpace) →L[ℂ]
      tensorFock (ipSpaceOf : BookProof.TensorCore.IPSpace)) := fun t =>
    gammaFockCLM (ipSpaceOf : BookProof.TensorCore.IPSpace) (U t) (hflow.2.2.1 t)
  have hG : ∀ s t : ℝ, G (s + t) = (G s).comp (G t) := fun s t =>
    (gammaFockCLM_group (ipSpaceOf : BookProof.TensorCore.IPSpace) T U hflow s t).symm
  have h0 : HasDerivAt (fun t : ℝ => G t
      (x : tensorFock (ipSpaceOf : BookProof.TensorCore.IPSpace)))
      (dGammaFockOp (ipSpaceOf : BookProof.TensorCore.IPSpace) ((-Complex.I) • A') x) 0 :=
    gammaFockCLM_hasDerivAt T U hflow D Hc hext A' hA' x hx
  simpa [G] using hasDerivAt_of_group_shift G hG h0 a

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
