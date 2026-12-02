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
* `gammaFockOp_stoneFlow_hasDerivAt`, `yangMills_fock_gammaBridge` — **the bridge on the Fock
  space**: the derivative of the assembled family at `t = 0` is the assembled sum form, coordinate
  by coordinate, and hence (the support being finite) the derivative of the `ℓ²`-valued curve.

## Boundaries

* The derivative in the last bullet is stated coordinate by coordinate.  Because a
  finite-particle vector is supported on finitely many coordinates, the `ℓ²`-valued derivative
  follows by a finite-sum argument, but that restatement is not carried out here: the module
  proves the group structure (`gammaFockCLM_flow`) and the coordinatewise generator
  identification, not a `HasDerivAt` of `t ↦ Γ(U t) x` in the Fock norm.
* The statement is on the tensor Fock space.  The symmetric (bosonic) Fock space version is
  `BookProof/Qym/ChapterYangMillsSecondQuantizationSymmetricFock.lean`, which proves
  `permOp σ ∘ Γ(B)⁽ⁿ⁾ = Γ(B)⁽ⁿ⁾ ∘ permOp σ` (`GammaProd_permOp`), sector preservation, and the
  assembly on `bosonicFock`; the `ℓ²` estimate there is not carried over.
* The `A99` instantiation inherits the Stone chapter's hypothesis: `A'` is any linear extension of
  `A99` off the core, and the bridge holds on the domain sector, where every vector is a core
  vector.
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
