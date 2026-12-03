/-
Copyright (c) 2026 Leonard Opedro. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import BookProof.Qym.ChapterYangMillsSecondQuantizationGraphNorm

/-!
# The graph-norm domain and its completion on the tensor Fock space

`ChapterYangMillsSecondQuantizationGraphNorm` builds the graph-norm domain of the number operator
on the *symmetric* Fock space, together with the extension of `dΓ(A)` to its completion.  This
module is the same construction on the tensor Fock space `tensorFock Hs = lp (fun n => H^{⊗n}) 2`,
where the level operator is the sum form `dGammaSum` itself rather than its symmetric restriction
`dGammaSector`.  The level bounds and the coordinatewise identities are the tensor-Fock ones
already available (`dGammaSum_id_apply`, `dGammaSum_opNorm_le`); the graph domain, the bounded
graph operator, its completion, and — ported from the symmetric module — the truncation argument,
the closure of the finite-particle graph, its closability and the characterization of its domain
are stated here for the tensor space, so the QYM second-quantization track has the same
operator-closure layer on both assembly routes.

## Main results

* `numberFun`, `norm_numberFun` — the number operator `dΓ(1)` on the tensor Fock space, and its
  norm `‖N x n‖ = n ‖x n‖`;
* `graphDom` — the graph-norm domain as a submodule of `tensorFock Hs × tensorFock Hs`, carrying
  the product norm, so it is exactly the pairs `(x, N)` with `Σₙ n²‖x n‖² < ∞`;
* `norm_dGamma_le_number`, **`norm_dGammaGraph_le`**, `dGammaGraphCLM` — **the sum form is
  bounded on the graph domain**, by `‖A‖` against the number coordinate;
* `graphFstCLM`, `graphFstCompletion`, `dGammaGraphCompletion` — the first coordinate and the
  extension of `dΓ(A)` to the completion of the graph domain, landing in
  `UniformSpace.Completion (tensorFock Hs)`;
* `inner_dGammaGraph_adjoint`, `inner_dGammaGraph_adjointCLM`, `inner_dGammaGraph_self` —
  **symmetry on the graph domain**: an adjoint pair `(A, A')` gives
  `⟨dΓ(A)x, y⟩ = ⟨x, dΓ(A')y⟩` for all `x, y` in the tensor-Fock graph domain (the `ℓ²` inner
  product as a sum of the fibrewise ones, termwise `dGammaSum_inner_adjoint`), in particular
  `A† = A` gives a symmetric form — the hypothesis a self-adjointness criterion consumes;
* `inner_dGammaGraphCompletion_adjoint`, `inner_dGammaGraphCompletion_self` — **symmetry
  survives the completion**: the adjoint identity holds on the completion of the graph domain,
  read against the completed first coordinate, because it holds on a dense set and `⟪·,·⟫` is
  continuous;
* `dGammaGraphCompletion_graphOfFin` — **the completion restricts to `dGammaFockOp`** on
  finite-particle vectors, with `dense_tensorFockFin` the density that makes it the extension;
* `trunc`, `tendsto_trunc`, `numberFun_trunc`, `dense_range_graphOfFin` — **truncation at
  particle number**: a tensor-Fock vector truncated at `k` is finite-particle, its number operator
  truncates with it, and the truncated graph pairs are dense in the graph domain;
* `finGraph`, `complGraph`, `complGraph_subset_closure` — **the closure of the graph of `dΓ(A)`**
  and the containment of the graph of the completed map in it;
* `finGraphLin`, `finGraph_eq_range`, `closure_finGraph_eq_topologicalClosure`,
  **`closure_finGraph_single_valued`**, `closure_finGraph_single_valued_adjoint` — **closability of
  the tensor sum form**: the finite-particle graph is the range of a linear map, hence its closure
  is a closed subspace, and single-valuedness reduces to the origin, where the adjoint identity
  `⟨dΓ(A)x, y⟩ = ⟨x, dΓ(A')y⟩` and density of the finite-particle vectors force the second
  coordinate to vanish.  With `A' = A†` this holds for every bounded `A`;
* `closureDom`, **`mem_closureDom_iff`**, `mem_closureDom_iff_seq` — **the domain of the closure**
  as the first-coordinate projection of the closed finite-particle graph, dense and containing the
  completion images of the finite-particle vectors;
* `closureOp`, **`closure_finGraph_eq_graph`**, `closureOp_coe_fin` — **the closure as an operator
  on its domain**: the chosen second coordinate is linear, the closure is exactly its graph over
  `closureDom`, and on finite-particle vectors it is `dGammaFockOp` written in the completion;
* `isClosed_graph_closureOp` — the closure is a **closed** operator: its graph over `closureDom`
  is closed in the product, being the closure of the finite-particle graph;
* `dense_range_completion_coe_fin`, `dense_closureDom` — the density inputs the closure argument
  uses, stated for the tensor Fock space.

## Boundaries

As on the symmetric side, the extension is valued in the completion of the Fock space: the levels
are algebraic tensor powers, which are pre-Hilbert but not complete, so `tensorFock Hs` itself has
no completeness available here.  The truncation, closure and domain statements are the tensor-Fock
forms of the symmetric ones, with `dGammaSum` in place of `dGammaSector`; as there, the completed
map is **not** the whole closure of `dΓ(A)` (for `A = 0` the closure is `F̃ × {0}` while
`complGraph` is `range (graphFstCompletion) × {0}`, and a vector with `Σₙ n²‖uₙ‖² = ∞` is not in
that range), the domain is characterized only as the first-coordinate projection (no criterion
beyond the approximating sequence), and self-adjointness, essential self-adjointness and
boundedness below are **not** claimed.  Nothing is assumed: the module contains no `axiom` and no
`sorry`.
-/

namespace BookProof.SecondQuantFockGraphNorm

open BookProof.FockStatistics BookProof.TensorCore BookProof.ReducedEsa BookProof.TensorPerm
open BookProof.SecondQuantSum BookProof.DirectSumEsa BookProof.SecondQuantFock
open BookProof.SecondQuantGraphNorm (completionCoeCLM completionCoeCLM_apply
  norm_completionCoeCLM opNorm_completionCoeCLM_le)
open Filter Topology

noncomputable section

variable {Hs : IPSpace}

/-! ## The number operator and the graph domain -/

/-- **The number operator as a family of level vectors**: on the coordinate `n` it multiplies by
the particle number.  This is the second coordinate in the graph of `dΓ(1)`. -/
def numberFun (Hs : IPSpace) (x : tensorFock Hs) : ∀ n : ℕ, (Hs.pow n).carrier :=
  fun n => dGammaSum Hs (LinearMap.id : Hs.carrier →ₗ[ℂ] Hs.carrier) n (x n)

/-- The number operator multiplies the `n`-th coordinate by the particle number. -/
theorem numberFun_apply_eq_smul (Hs : IPSpace) (x : tensorFock Hs) (n : ℕ) :
    numberFun Hs x n = (n : ℂ) • (x n) :=
  dGammaSum_id_apply Hs n (x n)

/-- The number operator multiplies the `n`-th coordinate by `n` in norm. -/
theorem norm_numberFun (Hs : IPSpace) (x : tensorFock Hs) (n : ℕ) :
    ‖numberFun Hs x n‖ = (n : ℝ) * ‖x n‖ := by
  rw [numberFun_apply_eq_smul, norm_smul, RCLike.norm_natCast]

/-- **The graph-norm domain of the number operator on the tensor Fock space**: the pairs `(x, N)`
whose second coordinate is the coordinatewise number operator of the first.  As a submodule of the
product it inherits the product norm, and the first coordinate is exactly a vector with
`Σₙ n²‖x n‖² < ∞`. -/
def graphDom (Hs : IPSpace) : Submodule ℂ (tensorFock Hs × tensorFock Hs) where
  carrier := {p | ∀ n : ℕ, p.2 n = numberFun Hs p.1 n}
  add_mem' := by
    rintro p q hp hq n
    simp only [Prod.fst_add, Prod.snd_add, lp.coeFn_add, Pi.add_apply, hp n, hq n, numberFun,
      map_add]
  zero_mem' := by
    intro n
    simp only [Prod.fst_zero, Prod.snd_zero, lp.coeFn_zero, Pi.zero_apply, numberFun, map_zero]
  smul_mem' := by
    rintro c p hp n
    simp only [Prod.smul_fst, Prod.smul_snd, lp.coeFn_smul, Pi.smul_apply, hp n, numberFun,
      map_smul]

@[simp] theorem graphDom_snd {p : graphDom Hs} {n : ℕ} : (p.1.2 n) = numberFun Hs p.1.1 n :=
  p.2 n

/-! ## The sum form on the graph domain -/

/-- **The level bound against the number operator**: the sum form of a bounded `A` on the `n`-th
coordinate is at most `‖A‖` times the `n`-th coordinate of the number operator. -/
theorem norm_dGammaSum_le_number (Hs : IPSpace) (A : Hs.carrier →L[ℂ] Hs.carrier)
    (x : tensorFock Hs) (n : ℕ) :
    ‖dGammaSum Hs (A : Hs.carrier →ₗ[ℂ] Hs.carrier) n (x n)‖
      ≤ ‖A‖ * ‖numberFun Hs x n‖ := by
  rw [norm_numberFun]
  refine
    (BookProof.SecondQuantTensorCLM.dGammaSum_opNorm_le Hs A n (x n)).trans_eq ?_
  ring

/-- **The number coordinates of a vector in the graph domain are square summable**: they are just
the second coordinate of the pair. -/
theorem memℓp_numberFun_of_mem {p : graphDom Hs} : Memℓp (numberFun Hs p.1.1) 2 := by
  have hfun : (⇑p.1.2 : ∀ n, (Hs.pow n).carrier) = numberFun Hs p.1.1 :=
    funext fun n => p.2 n
  simpa only [hfun] using lp.memℓp p.1.2

/-- The number coordinates are square summable as soon as some `ℓ²` vector has those
coordinates. -/
theorem memℓp_numberFun_of_eq {x N : tensorFock Hs}
    (hN : ∀ n : ℕ, N n = numberFun Hs x n) : Memℓp (numberFun Hs x) 2 := by
  have hfun : (⇑N : ∀ n, (Hs.pow n).carrier) = numberFun Hs x := funext hN
  simpa only [hfun] using lp.memℓp N

/-- **The sum form is square summable on the graph domain**: the level bound against the number
operator plus square summability of the number coordinates. -/
theorem memℓp_dGammaSum (Hs : IPSpace) (A : Hs.carrier →L[ℂ] Hs.carrier)
    (x : tensorFock Hs) (hx : Memℓp (numberFun Hs x) 2) :
    Memℓp (fun n => dGammaSum Hs (A : Hs.carrier →ₗ[ℂ] Hs.carrier) n (x n)) 2 := by
  have hp : 0 < (2 : ENNReal).toReal := by norm_num
  have h2 : ((2 : ENNReal).toReal) = (2 : ℝ) := by norm_num
  refine memℓp_gen ?_
  have hNsq : Summable (fun n => ‖numberFun Hs x n‖ ^ 2) := by
    have h := hx.summable hp
    simpa only [h2, Real.rpow_two] using h
  have hsq : Summable (fun n =>
      ‖dGammaSum Hs (A : Hs.carrier →ₗ[ℂ] Hs.carrier) n (x n)‖ ^ 2) := by
    refine Summable.of_nonneg_of_le (f := fun n =>
      ‖A‖ ^ 2 * ‖numberFun Hs x n‖ ^ 2) (fun n => by positivity) (fun n => ?_)
      (Summable.mul_left (‖A‖ ^ 2) hNsq)
    refine (pow_le_pow_left₀ (norm_nonneg _)
      (norm_dGammaSum_le_number Hs A x n) 2).trans_eq ?_
    simp only [mul_pow]
  simpa only [h2, Real.rpow_two] using hsq

/-- **The bound in the `ℓ²` norm on the graph domain**: the assembled sum form of `A` is at most
`‖A‖` times the number coordinate, by summing the level bound termwise. -/
theorem norm_dGamma_le_number {x N : tensorFock Hs}
    (hN : ∀ n : ℕ, N n = numberFun Hs x n) (A : Hs.carrier →L[ℂ] Hs.carrier) :
    ‖(⟨fun n => dGammaSum Hs (A : Hs.carrier →ₗ[ℂ] Hs.carrier) n (x n),
        memℓp_dGammaSum Hs A x (memℓp_numberFun_of_eq hN)⟩ : tensorFock Hs)‖
      ≤ ‖A‖ * ‖N‖ := by
  have hp : 0 < (2 : ENNReal).toReal := by norm_num
  have h2 : ((2 : ENNReal).toReal) = (2 : ℝ) := by norm_num
  have hxmem : Memℓp (numberFun Hs x) 2 := memℓp_numberFun_of_eq hN
  set D : tensorFock Hs := ⟨fun n =>
    dGammaSum Hs (A : Hs.carrier →ₗ[ℂ] Hs.carrier) n (x n),
    memℓp_dGammaSum Hs A x hxmem⟩ with hD
  have hDapp : ∀ n : ℕ, D n
      = dGammaSum Hs (A : Hs.carrier →ₗ[ℂ] Hs.carrier) n (x n) := fun n => rfl
  have hDsum : ‖D‖ ^ 2 = ∑' n, ‖D n‖ ^ 2 := by
    have h := lp.norm_rpow_eq_tsum hp D
    simpa only [h2, Real.rpow_two] using h
  have hNsum : ‖N‖ ^ 2 = ∑' n, ‖N n‖ ^ 2 := by
    have h := lp.norm_rpow_eq_tsum hp N
    simpa only [h2, Real.rpow_two] using h
  have hterm : ∀ n : ℕ, ‖D n‖ ^ 2 ≤ ‖A‖ ^ 2 * ‖N n‖ ^ 2 := by
    intro n
    rw [hDapp, hN n]
    calc ‖dGammaSum Hs (A : Hs.carrier →ₗ[ℂ] Hs.carrier) n (x n)‖ ^ 2
        ≤ (‖A‖ * ‖numberFun Hs x n‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (norm_dGammaSum_le_number Hs A x n) 2
      _ = ‖A‖ ^ 2 * ‖numberFun Hs x n‖ ^ 2 := by ring
  have hDsummable : Summable (fun n => ‖D n‖ ^ 2) := by
    have h := (lp.memℓp D).summable hp
    simpa only [h2, Real.rpow_two] using h
  have hNsummable : Summable (fun n => ‖N n‖ ^ 2) := by
    have h := (lp.memℓp N).summable hp
    simpa only [h2, Real.rpow_two] using h
  have hsum : ∑' n, ‖D n‖ ^ 2 ≤ ∑' n, ‖A‖ ^ 2 * ‖N n‖ ^ 2 :=
    Summable.tsum_le_tsum hterm hDsummable (Summable.mul_left (‖A‖ ^ 2) hNsummable)
  have hfinal : ‖D‖ ^ 2 ≤ (‖A‖ * ‖N‖) ^ 2 := by
    rw [hDsum]
    calc ∑' n, ‖D n‖ ^ 2 ≤ ∑' n, ‖A‖ ^ 2 * ‖N n‖ ^ 2 := hsum
      _ = ‖A‖ ^ 2 * ‖N‖ ^ 2 := by rw [tsum_mul_left, hNsum]
      _ = (‖A‖ * ‖N‖) ^ 2 := by ring
  have h := Real.sqrt_le_sqrt hfinal
  rw [Real.sqrt_sq (norm_nonneg _),
    Real.sqrt_sq (mul_nonneg (norm_nonneg _) (norm_nonneg _))] at h
  exact h

/-! ## The operator on the graph domain -/

/-- **The sum form off the algebraic direct sum**: on a pair `(x, N)` of the graph domain with
`N = dΓ(1) x` coordinatewise, the coordinatewise sum form is square summable, so it is an element
of `tensorFock Hs`.  This linear map is the extension of `dGammaFockOp` past finite particle
number. -/
def dGammaGraph (Hs : IPSpace) (A : Hs.carrier →L[ℂ] Hs.carrier) :
    graphDom Hs →ₗ[ℂ] tensorFock Hs where
  toFun p :=
    ⟨fun n => dGammaSum Hs (A : Hs.carrier →ₗ[ℂ] Hs.carrier) n (p.1.1 n),
      memℓp_dGammaSum Hs A p.1.1 memℓp_numberFun_of_mem⟩
  map_add' p q := by
    refine lp.ext (funext fun n => ?_)
    exact map_add (dGammaSum Hs (A : Hs.carrier →ₗ[ℂ] Hs.carrier) n) _ _
  map_smul' c p := by
    refine lp.ext (funext fun n => ?_)
    exact map_smul (dGammaSum Hs (A : Hs.carrier →ₗ[ℂ] Hs.carrier) n) c _

/-- The sum form on the graph domain is the coordinatewise sum form. -/
@[simp] theorem dGammaGraph_apply (Hs : IPSpace) (A : Hs.carrier →L[ℂ] Hs.carrier)
    (p : graphDom Hs) (n : ℕ) :
    dGammaGraph Hs A p n
      = dGammaSum Hs (A : Hs.carrier →ₗ[ℂ] Hs.carrier) n (p.1.1 n) := rfl

/-- **The bound on the graph domain**: the sum form is at most `‖A‖` times the number
coordinate. -/
theorem norm_dGammaGraph_le (Hs : IPSpace) (A : Hs.carrier →L[ℂ] Hs.carrier)
    (p : graphDom Hs) :
    ‖dGammaGraph Hs A p‖ ≤ ‖A‖ * ‖p.1.2‖ :=
  norm_dGamma_le_number (Hs := Hs) (x := p.1.1) (N := p.1.2) (fun n => p.2 n) A

/-- The number coordinate of a pair in the graph domain is bounded by the product norm. -/
theorem norm_snd_graphDom (p : graphDom Hs) : ‖p.1.2‖ ≤ ‖p‖ :=
  norm_snd_le p.1

/-- **The sum form on the graph domain, as a bounded operator**: the graph norm dominates the
number coordinate, so `dGammaGraph` is bounded by `‖A‖` in the product norm. -/
def dGammaGraphCLM (Hs : IPSpace) (A : Hs.carrier →L[ℂ] Hs.carrier) :
    graphDom Hs →L[ℂ] tensorFock Hs :=
  (dGammaGraph Hs A).mkContinuous ‖A‖ fun p =>
    (norm_dGammaGraph_le Hs A p).trans
      (mul_le_mul_of_nonneg_left (norm_snd_graphDom p) (norm_nonneg A))

@[simp] theorem dGammaGraphCLM_apply (Hs : IPSpace) (A : Hs.carrier →L[ℂ] Hs.carrier)
    (p : graphDom Hs) : dGammaGraphCLM Hs A p = dGammaGraph Hs A p := rfl

theorem norm_dGammaGraphCLM_le (Hs : IPSpace) (A : Hs.carrier →L[ℂ] Hs.carrier) :
    ‖dGammaGraphCLM Hs A‖ ≤ ‖A‖ :=
  LinearMap.mkContinuous_norm_le _ (norm_nonneg A) _

/-! ## Agreement with the algebraic direct sum -/

/-- **The graph pair of a finite-particle tensor-Fock vector**: the number coordinates are
supported on the same finite set, so they form an `ℓ²` vector and the pair lies in the graph
domain. -/
def graphOfFin (Hs : IPSpace) (x : tensorFockFin Hs) : graphDom Hs :=
  ⟨(x.1, ⟨numberFun Hs x.1, memLp_of_finite_support
      (Set.Finite.subset x.2.1 (fun n hn => by
        simp only [Set.mem_setOf_eq] at hn ⊢
        intro h0
        exact hn (by rw [numberFun, h0, map_zero])))⟩),
    fun _ => rfl⟩

/-- **The graph-domain operator extends the algebraic one**: on the graph pair of a
finite-particle vector it is exactly `dGammaFockOp`, coordinate by coordinate. -/
theorem dGammaGraph_graphOfFin (Hs : IPSpace) (A : Hs.carrier →L[ℂ] Hs.carrier)
    (x : tensorFockFin Hs) :
    dGammaGraph Hs A (graphOfFin Hs x)
      = dGammaFockOp Hs (A : Hs.carrier →ₗ[ℂ] Hs.carrier) x := by
  refine lp.ext (funext fun n => ?_)
  rw [dGammaGraph_apply, dGammaFockOp_apply]
  rfl

/-- **The finite-particle vectors are dense** in the tensor Fock space: `tensorFockFin` is the
algebraic direct sum of the levels, and the direct sum of dense fibre cores is dense
(`dsCore_dense`). -/
theorem dense_tensorFockFin (Hs : IPSpace) :
    Dense ((tensorFockFin Hs : Submodule ℂ (tensorFock Hs)) : Set (tensorFock Hs)) :=
  dsCore_dense (D := fun n : ℕ => (⊤ : Submodule ℂ (Hs.pow n).carrier)) (fun _ => by simp)

/-! ## The extension to the graph-norm completion -/

/-- **The extension of `dΓ(A)` to the graph-norm completion**: the bounded operator
`dGammaGraphCLM` on the graph domain, read in the completions, extends along the dense embedding
of the graph domain into its completion.  The target is the completion of the tensor Fock space. -/
def dGammaGraphCompletion (Hs : IPSpace) (A : Hs.carrier →L[ℂ] Hs.carrier) :
    UniformSpace.Completion (graphDom Hs) →L[ℂ] UniformSpace.Completion (tensorFock Hs) :=
  ContinuousLinearMap.extend
    ((completionCoeCLM (tensorFock Hs)).comp (dGammaGraphCLM Hs A))
    (completionCoeCLM (graphDom Hs))

/-- On the dense image of the graph domain the extension is the graph-domain operator. -/
theorem dGammaGraphCompletion_coe (Hs : IPSpace) (A : Hs.carrier →L[ℂ] Hs.carrier)
    (p : graphDom Hs) :
    dGammaGraphCompletion Hs A (completionCoeCLM (graphDom Hs) p)
      = completionCoeCLM (tensorFock Hs) (dGammaGraphCLM Hs A p) :=
  ContinuousLinearMap.extend_eq _ UniformSpace.Completion.denseRange_coe
    (UniformSpace.Completion.isUniformInducing_coe _) p

/-- **The first coordinate of the graph domain**, as a bounded map: a projection of the product,
hence a contraction. -/
def graphFstCLM (Hs : IPSpace) : graphDom Hs →L[ℂ] tensorFock Hs :=
  LinearMap.mkContinuous
    ((LinearMap.fst ℂ (tensorFock Hs) (tensorFock Hs)).comp (graphDom Hs).subtype) 1
    fun p => by
      rw [LinearMap.comp_apply, LinearMap.fst_apply]
      simpa only [one_mul] using norm_fst_le p.1

@[simp] theorem graphFstCLM_apply (Hs : IPSpace) (p : graphDom Hs) :
    graphFstCLM Hs p = p.1.1 := rfl

/-- **The first coordinate on the graph-norm completion**: the contraction `graphFstCLM` read in
the completions. -/
def graphFstCompletion (Hs : IPSpace) :
    UniformSpace.Completion (graphDom Hs) →L[ℂ] UniformSpace.Completion (tensorFock Hs) :=
  ContinuousLinearMap.extend
    ((completionCoeCLM (tensorFock Hs)).comp (graphFstCLM Hs))
    (completionCoeCLM (graphDom Hs))

@[simp] theorem graphFstCompletion_coe (Hs : IPSpace) (p : graphDom Hs) :
    graphFstCompletion Hs (completionCoeCLM (graphDom Hs) p)
      = completionCoeCLM (tensorFock Hs) p.1.1 :=
  ContinuousLinearMap.extend_eq _ UniformSpace.Completion.denseRange_coe
    (UniformSpace.Completion.isUniformInducing_coe _) p

/-- **The extension restricts to the algebraic operator**: on the completion image of the graph
pair of a finite-particle vector, the extension is the completion image of `dGammaFockOp`.
Together with `dense_tensorFockFin` this says that the extended operator is the extension of the
sum form defined on the finite-particle subspace. -/
theorem dGammaGraphCompletion_graphOfFin (Hs : IPSpace) (A : Hs.carrier →L[ℂ] Hs.carrier)
    (x : tensorFockFin Hs) :
    dGammaGraphCompletion Hs A (completionCoeCLM (graphDom Hs) (graphOfFin Hs x))
      = completionCoeCLM (tensorFock Hs)
          (dGammaFockOp Hs (A : Hs.carrier →ₗ[ℂ] Hs.carrier) x) := by
  rw [dGammaGraphCompletion_coe, dGammaGraphCLM_apply, dGammaGraph_graphOfFin]

/-! ## Symmetry on the graph domain -/

/-- **The adjoint identity on the graph domain**: if `A` and `A'` are adjoint on the one-particle
space, the tensor-Fock graph-domain sum forms are adjoint on the graph domain,
`⟨dΓ(A)x, y⟩ = ⟨x, dΓ(A')y⟩`.  The `ℓ²` inner product is the sum of the fibrewise ones
(`lp.inner_eq_tsum`) and the identity is the level identity `dGammaSum_inner_adjoint` termwise — no
finite-support hypothesis is needed, because both sides sum over the same particle-number index. -/
theorem inner_dGammaGraph_adjoint (Hs : IPSpace) (A A' : Hs.carrier →L[ℂ] Hs.carrier)
    (hA : ∀ x y : Hs.carrier, (inner ℂ (A x) y : ℂ) = inner ℂ x (A' y)) (p q : graphDom Hs) :
    (inner ℂ (dGammaGraph Hs A p) q.1.1 : ℂ) = inner ℂ p.1.1 (dGammaGraph Hs A' q) := by
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  exact tsum_congr fun n => by
    rw [dGammaGraph_apply, dGammaGraph_apply]
    exact BookProof.SecondQuantBounded.dGammaSum_inner_adjoint Hs A A' hA n
      (p.1.1 n) (q.1.1 n)

/-- **The graph-domain operator is adjoint to the graph-domain operator of the Hilbert adjoint**:
the general identity with `A' = A†`. -/
theorem inner_dGammaGraph_adjointCLM (Hs : IPSpace) [CompleteSpace Hs.carrier]
    (A : Hs.carrier →L[ℂ] Hs.carrier) (p q : graphDom Hs) :
    (inner ℂ (dGammaGraph Hs A p) q.1.1 : ℂ)
      = inner ℂ p.1.1 (dGammaGraph Hs (ContinuousLinearMap.adjoint A) q) :=
  inner_dGammaGraph_adjoint Hs A (ContinuousLinearMap.adjoint A)
    (fun x y => (ContinuousLinearMap.adjoint_inner_right A x y).symm) p q

/-- **Self-adjoint inputs give a symmetric form on the graph domain**: for a bounded self-adjoint
`A` the graph-domain sum form is symmetric, `⟨dΓ(A)x, y⟩ = ⟨x, dΓ(A)y⟩`.  This is the form a
self-adjointness criterion consumes on the tensor-Fock route, and it matches
`BookProof.SecondQuantGraphNorm.inner_dGammaGraph_self` on the symmetric route. -/
theorem inner_dGammaGraph_self (Hs : IPSpace) [CompleteSpace Hs.carrier]
    (A : Hs.carrier →L[ℂ] Hs.carrier) (hA : ContinuousLinearMap.adjoint A = A)
    (p q : graphDom Hs) :
    (inner ℂ (dGammaGraph Hs A p) q.1.1 : ℂ) = inner ℂ p.1.1 (dGammaGraph Hs A q) := by
  refine inner_dGammaGraph_adjoint Hs A A ?_ p q
  intro x y
  have h := ContinuousLinearMap.adjoint_inner_right A x y
  rw [hA] at h
  exact h.symm

/-- **The adjoint identity on the graph-norm completion**: the extension of `dΓ(A)` and the
extension of `dΓ(A')` are adjoint to each other on the completion of the graph domain, read
against the completed first coordinate.  The identity is proved on the dense set of completion
images of the graph domain and transported by continuity of the inner product. -/
theorem inner_dGammaGraphCompletion_adjoint (Hs : IPSpace)
    (A A' : Hs.carrier →L[ℂ] Hs.carrier)
    (hA : ∀ x y : Hs.carrier, (inner ℂ (A x) y : ℂ) = inner ℂ x (A' y))
    (p q : UniformSpace.Completion (graphDom Hs)) :
    (inner ℂ (dGammaGraphCompletion Hs A p) (graphFstCompletion Hs q) : ℂ)
      = inner ℂ (graphFstCompletion Hs p) (dGammaGraphCompletion Hs A' q) := by
  classical
  let f : UniformSpace.Completion (graphDom Hs) ×
      UniformSpace.Completion (graphDom Hs) → ℂ :=
    fun r => inner ℂ (dGammaGraphCompletion Hs A r.1) (graphFstCompletion Hs r.2)
  let g : UniformSpace.Completion (graphDom Hs) ×
      UniformSpace.Completion (graphDom Hs) → ℂ :=
    fun r => inner ℂ (graphFstCompletion Hs r.1) (dGammaGraphCompletion Hs A' r.2)
  have hf : Continuous f :=
    continuous_inner.comp
      ((((dGammaGraphCompletion Hs A).continuous).comp continuous_fst).prodMk
        (((graphFstCompletion Hs).continuous).comp continuous_snd))
  have hg : Continuous g :=
    continuous_inner.comp
      ((((graphFstCompletion Hs).continuous).comp continuous_fst).prodMk
        (((dGammaGraphCompletion Hs A').continuous).comp continuous_snd))
  have hdense : Dense (Set.range (completionCoeCLM (graphDom Hs)) ×ˢ
      Set.range (completionCoeCLM (graphDom Hs))) :=
    UniformSpace.Completion.denseRange_coe.prod UniformSpace.Completion.denseRange_coe
  have heq : f = g := by
    refine Continuous.ext_on hdense hf hg ?_
    rintro ⟨p, q⟩ ⟨⟨p₀, rfl⟩, q₀, rfl⟩
    simp only [f, g, dGammaGraphCompletion_coe, graphFstCompletion_coe]
    simp only [completionCoeCLM_apply]
    rw [UniformSpace.Completion.inner_coe, UniformSpace.Completion.inner_coe]
    exact inner_dGammaGraph_adjoint Hs A A' hA p₀ q₀
  exact congrFun heq (p, q)

/-- **The completed operator is symmetric for a self-adjoint one-particle operator**: the
completion-level form reads `⟨dΓ(A)p, q⟩ = ⟨p, dΓ(A)q⟩` against the completed first coordinate, so
passing to the graph-norm completion does not lose the symmetry. -/
theorem inner_dGammaGraphCompletion_self (Hs : IPSpace) [CompleteSpace Hs.carrier]
    (A : Hs.carrier →L[ℂ] Hs.carrier) (hA : ContinuousLinearMap.adjoint A = A)
    (p q : UniformSpace.Completion (graphDom Hs)) :
    (inner ℂ (dGammaGraphCompletion Hs A p) (graphFstCompletion Hs q) : ℂ)
      = inner ℂ (graphFstCompletion Hs p) (dGammaGraphCompletion Hs A q) := by
  refine inner_dGammaGraphCompletion_adjoint Hs A A ?_ p q
  intro x y
  have h := ContinuousLinearMap.adjoint_inner_right A x y
  rw [hA] at h
  exact h.symm

/-- **The extension has the same bound**: `‖dΓ(A)‖ ≤ ‖A‖` on the graph-norm completion, from the
bound on the graph domain and the fact that the completion embedding is an isometry. -/
theorem opNorm_dGammaGraphCompletion_le (Hs : IPSpace) (A : Hs.carrier →L[ℂ] Hs.carrier) :
    ‖dGammaGraphCompletion Hs A‖ ≤ ‖A‖ := by
  have h := ContinuousLinearMap.opNorm_extend_le
    (f := (completionCoeCLM (tensorFock Hs)).comp (dGammaGraphCLM Hs A))
    (e := completionCoeCLM (graphDom Hs)) (N := 1)
    UniformSpace.Completion.denseRange_coe (fun x => by
      rw [norm_completionCoeCLM]
      norm_num)
  refine h.trans ?_
  calc (1 : ℝ) * ‖(completionCoeCLM (tensorFock Hs)).comp (dGammaGraphCLM Hs A)‖
      ≤ 1 * (1 * ‖A‖) := by
        refine mul_le_mul_of_nonneg_left ?_ zero_le_one
        calc ‖(completionCoeCLM (tensorFock Hs)).comp (dGammaGraphCLM Hs A)‖
            ≤ ‖completionCoeCLM (tensorFock Hs)‖ * ‖dGammaGraphCLM Hs A‖ :=
              ContinuousLinearMap.opNorm_comp_le _ _
          _ ≤ 1 * ‖A‖ := by
              refine mul_le_mul (opNorm_completionCoeCLM_le _) (norm_dGammaGraphCLM_le Hs A)
                (norm_nonneg _) zero_le_one
    _ = ‖A‖ := by rw [one_mul, one_mul]

/-- **The finite-particle vectors are dense in the completion** of the tensor Fock space, the
tensor-Fock analogue of `BookProof.SecondQuantGraphNorm.dense_range_completion_coe_fin`. -/
theorem dense_range_completion_coe_fin (Hs : IPSpace) :
    Dense (Set.range fun y : tensorFockFin Hs =>
      completionCoeCLM (tensorFock Hs) (y : tensorFock Hs)) := by
  have himg := image_closure_subset_closure_image (completionCoeCLM (tensorFock Hs)).continuous
    (s := ((tensorFockFin Hs : Submodule ℂ (tensorFock Hs)) : Set (tensorFock Hs)))
  rw [(dense_tensorFockFin Hs).closure_eq, Set.image_univ] at himg
  have hset : completionCoeCLM (tensorFock Hs) ''
      ((tensorFockFin Hs : Submodule ℂ (tensorFock Hs)) : Set (tensorFock Hs))
      = Set.range fun y : tensorFockFin Hs =>
          completionCoeCLM (tensorFock Hs) (y : tensorFock Hs) := by
    ext u
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ⟨⟨a, ha⟩, rfl⟩
    · rintro ⟨a, rfl⟩
      exact ⟨(a : tensorFock Hs), a.2, rfl⟩
  rw [hset] at himg
  rw [dense_iff_closure_eq]
  refine le_antisymm (Set.subset_univ _) ?_
  calc (Set.univ : Set (UniformSpace.Completion (tensorFock Hs)))
      = closure (Set.range fun x : tensorFock Hs =>
          (x : UniformSpace.Completion (tensorFock Hs))) := by
        exact (UniformSpace.Completion.denseRange_coe.closure_range).symm
    _ ⊆ closure (closure (Set.range fun y : tensorFockFin Hs =>
          completionCoeCLM (tensorFock Hs) (y : tensorFock Hs))) := closure_mono himg
    _ = closure (Set.range fun y : tensorFockFin Hs =>
          completionCoeCLM (tensorFock Hs) (y : tensorFock Hs)) :=
        isClosed_closure.closure_eq

/-! ## Truncations, and the density of the finite-particle graph pairs -/

/-- The `ℓ²` coordinates of a tensor-Fock vector have summable squared norms. -/
theorem summable_norm_sq (Hs : IPSpace) (x : tensorFock Hs) :
    Summable (fun n : ℕ => ‖x n‖ ^ 2) := by
  have hp : 0 < (2 : ENNReal).toReal := by norm_num
  have h := (lp.memℓp x).summable hp
  simpa only [show ((2 : ENNReal).toReal) = (2 : ℝ) by norm_num, Real.rpow_two] using h

/-- Truncation of a tensor-Fock vector at particle number `k`, coordinatewise. -/
def truncFun (Hs : IPSpace) (k : ℕ) (x : tensorFock Hs) :
    ∀ n : ℕ, (Hs.pow n).carrier :=
  fun n => if n ≤ k then x n else 0

/-- The truncation is supported below the truncation order. -/
theorem finite_support_truncFun (Hs : IPSpace) (k : ℕ) (x : tensorFock Hs) :
    {n : ℕ | truncFun Hs k x n ≠ 0}.Finite :=
  (Set.finite_Iic k).subset fun n hn => by
    by_contra hnk
    have hnk' : ¬ n ≤ k := hnk
    exact hn (by simp only [truncFun, if_neg hnk'])

/-- **The truncation of a tensor-Fock vector at particle number `k`**: the component with finitely
many particles.  It is a finite-particle vector and converges to `x` in the norm of
`tensorFock Hs` as `k → ∞` (`tendsto_trunc`). -/
def trunc (Hs : IPSpace) (k : ℕ) (x : tensorFock Hs) : tensorFock Hs :=
  ⟨truncFun Hs k x, memLp_of_finite_support (finite_support_truncFun Hs k x)⟩

@[simp] theorem trunc_apply (Hs : IPSpace) (k : ℕ) (x : tensorFock Hs) (n : ℕ) :
    trunc Hs k x n = if n ≤ k then x n else 0 := rfl

/-- The truncation is a finite-particle vector. -/
theorem trunc_mem_fin (Hs : IPSpace) (k : ℕ) (x : tensorFock Hs) :
    trunc Hs k x ∈ tensorFockFin Hs :=
  ⟨finite_support_truncFun Hs k x, fun _ => Submodule.mem_top⟩

/-- The truncation as an element of the finite-particle submodule. -/
def truncFin (Hs : IPSpace) (k : ℕ) (x : tensorFock Hs) : tensorFockFin Hs :=
  ⟨trunc Hs k x, trunc_mem_fin Hs k x⟩

/-- **The squared distance to the truncation is a tail sum**: truncating at `k` removes exactly
the coordinates with `n > k`. -/
theorem norm_sub_trunc_sq (Hs : IPSpace) (k : ℕ) (x : tensorFock Hs) :
    ‖x - trunc Hs k x‖ ^ 2 = ∑' n : ℕ, (if n ≤ k then 0 else ‖x n‖ ^ 2) := by
  have hp : 0 < (2 : ENNReal).toReal := by norm_num
  have h2 : ((2 : ENNReal).toReal) = (2 : ℝ) := by norm_num
  have hnorm : ‖x - trunc Hs k x‖ ^ 2 = ∑' n, ‖(x - trunc Hs k x) n‖ ^ 2 := by
    have h := lp.norm_rpow_eq_tsum hp (x - trunc Hs k x)
    simpa only [h2, Real.rpow_two] using h
  rw [hnorm]
  refine tsum_congr fun n => ?_
  simp only [lp.coeFn_sub, Pi.sub_apply, trunc_apply]
  by_cases hnk : n ≤ k
  · rw [if_pos hnk, if_pos hnk, sub_self, norm_zero, zero_pow (by norm_num)]
  · rw [if_neg hnk, if_neg hnk, sub_zero]

/-- **The truncations converge to the vector** in the norm of `tensorFock Hs`: the squared distance
is a tail of the summable family `‖x n‖²`, hence tends to `0`. -/
theorem tendsto_trunc (Hs : IPSpace) (x : tensorFock Hs) :
    Tendsto (fun k => trunc Hs k x) atTop (𝓝 x) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsq : Tendsto (fun k => ‖x - trunc Hs k x‖ ^ 2) atTop (𝓝 0) := by
    set f : ℕ → ℝ := fun n => ‖x n‖ ^ 2 with hf
    have hsum : Summable f := summable_norm_sq Hs x
    set S : ℝ := ∑' n, f n with hS
    have hpart : Tendsto (fun k => ∑ n ∈ Finset.range k, f n) atTop (𝓝 S) :=
      hsum.hasSum.tendsto_sum_nat
    have htail : Tendsto (fun k => S - ∑ n ∈ Finset.range (k + 1), f n) atTop (𝓝 0) := by
      have hcomp : Tendsto (fun k => ∑ n ∈ Finset.range (k + 1), f n) atTop (𝓝 S) :=
        hpart.comp (Filter.tendsto_add_atTop_nat 1)
      simpa only [sub_self] using (tendsto_const_nhds (x := S)).sub hcomp
    have hval : ∀ k : ℕ, ‖x - trunc Hs k x‖ ^ 2 = S - ∑ n ∈ Finset.range (k + 1), f n := by
      intro k
      rw [norm_sub_trunc_sq]
      have hfin : HasSum (fun n : ℕ => if n ≤ k then f n else 0)
          (∑ n ∈ Finset.range (k + 1), f n) := by
        have hraw := hasSum_sum_of_ne_finset_zero (L := SummationFilter.unconditional ℕ)
          (f := fun n : ℕ => if n ≤ k then f n else 0) (s := Finset.range (k + 1))
          (by
            intro n hn
            have hkn : ¬ n ≤ k := by
              simp only [Finset.mem_range, not_lt] at hn
              omega
            simp only [if_neg hkn])
        have hfs : (∑ b ∈ Finset.range (k + 1), (if b ≤ k then f b else 0))
            = ∑ n ∈ Finset.range (k + 1), f n := by
          refine Finset.sum_congr rfl fun n hn => ?_
          have hnk : n ≤ k := by
            simp only [Finset.mem_range] at hn
            omega
          simp only [if_pos hnk]
        rw [hfs] at hraw
        exact hraw
      have hsub := hsum.hasSum.sub hfin
      have hfun : (fun n : ℕ => f n - (if n ≤ k then f n else 0))
          = fun n : ℕ => if n ≤ k then (0 : ℝ) else f n := by
        funext n
        by_cases hnk : n ≤ k
        · simp only [if_pos hnk, sub_self]
        · simp only [if_neg hnk, sub_zero]
      rw [hfun] at hsub
      exact hsub.tsum_eq
    simpa only [hval] using htail
  have hsqrt : Tendsto (fun k => Real.sqrt (‖x - trunc Hs k x‖ ^ 2)) atTop (𝓝 (Real.sqrt 0)) :=
    Real.continuous_sqrt.tendsto 0 |>.comp hsq
  simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero, norm_sub_rev] using hsqrt

/-- **The number operator commutes with truncation**, coordinatewise. -/
theorem numberFun_trunc (Hs : IPSpace) (k : ℕ) (x : tensorFock Hs)
    (hx : Memℓp (numberFun Hs x) 2) (n : ℕ) :
    numberFun Hs (trunc Hs k x) n
      = (trunc Hs k (⟨numberFun Hs x, hx⟩ : tensorFock Hs) : tensorFock Hs) n := by
  rw [numberFun_apply_eq_smul Hs (trunc Hs k x) n, trunc_apply, trunc_apply]
  by_cases hnk : n ≤ k
  · rw [if_pos hnk, if_pos hnk]
    exact (numberFun_apply_eq_smul Hs x n).symm
  · rw [if_neg hnk, if_neg hnk, smul_zero]

/-- The graph pair of a vector whose number coordinates are square summable. -/
def graphPoint (Hs : IPSpace) (x : tensorFock Hs) (hx : Memℓp (numberFun Hs x) 2) :
    graphDom Hs :=
  ⟨(x, ⟨numberFun Hs x, hx⟩), fun _ => rfl⟩

@[simp] theorem graphPoint_val (Hs : IPSpace) (x : tensorFock Hs)
    (hx : Memℓp (numberFun Hs x) 2) :
    ((graphPoint Hs x hx : graphDom Hs) : tensorFock Hs × tensorFock Hs)
      = (x, ⟨numberFun Hs x, hx⟩) := rfl

/-- The truncation pair of the graph domain, as a point of the product. -/
theorem graphOfFin_trunc_val (Hs : IPSpace) (k : ℕ) (x : tensorFock Hs)
    (hx : Memℓp (numberFun Hs x) 2) :
    ((graphOfFin Hs (truncFin Hs k x) : graphDom Hs) : tensorFock Hs × tensorFock Hs)
      = (trunc Hs k x, trunc Hs k (⟨numberFun Hs x, hx⟩ : tensorFock Hs)) := by
  refine Prod.ext rfl ?_
  refine Subtype.ext (funext fun n => ?_)
  exact numberFun_trunc Hs k x hx n

/-- **The finite-particle graph pairs are dense in the graph domain**: truncating a vector
approximates it in both coordinates of the product, hence in the graph norm. -/
theorem tendsto_graphOfFin_trunc (Hs : IPSpace) (x : tensorFock Hs)
    (hx : Memℓp (numberFun Hs x) 2) :
    Tendsto (fun k => graphOfFin Hs (truncFin Hs k x)) atTop (𝓝 (graphPoint Hs x hx)) := by
  have hprod : Tendsto (fun k => ((trunc Hs k x,
      trunc Hs k (⟨numberFun Hs x, hx⟩ : tensorFock Hs)) :
        tensorFock Hs × tensorFock Hs)) atTop (𝓝 (x, ⟨numberFun Hs x, hx⟩)) :=
    (Prod.tendsto_iff _ _).mpr ⟨tendsto_trunc Hs x, tendsto_trunc Hs _⟩
  rw [tendsto_subtype_rng]
  exact Filter.Tendsto.congr (fun k => (graphOfFin_trunc_val Hs k x hx).symm) hprod

/-- **The finite-particle graph pairs are dense in the graph domain**, in the form used by the
closure argument. -/
theorem dense_range_graphOfFin (Hs : IPSpace) : Dense (Set.range (graphOfFin Hs)) := by
  rw [dense_iff_closure_eq]
  refine Set.eq_univ_of_forall fun q => ?_
  have hq : graphPoint Hs q.1.1 (memℓp_numberFun_of_mem (p := q)) = q :=
    Subtype.ext (Prod.ext rfl (Subtype.ext (funext fun n => (graphDom_snd (p := q)).symm)))
  refine mem_closure_of_tendsto (b := atTop)
    (f := fun k => graphOfFin Hs (truncFin Hs k q.1.1)) ?_ ?_
  · simpa only [hq] using tendsto_graphOfFin_trunc Hs q.1.1 (memℓp_numberFun_of_mem (p := q))
  · exact Filter.Eventually.of_forall fun k => ⟨truncFin Hs k q.1.1, rfl⟩

/-! ## The closure of the graph of `dΓ(A)` -/

/-- The map sending a graph-domain pair to its coordinates in the completion of the tensor Fock
space: `p ↦ (x, N x) ↦ (x, dΓ(A)x)`, read in the completions. -/
def graphPairMap (Hs : IPSpace) (A : Hs.carrier →L[ℂ] Hs.carrier) (p : graphDom Hs) :
    UniformSpace.Completion (tensorFock Hs) × UniformSpace.Completion (tensorFock Hs) :=
  (completionCoeCLM (tensorFock Hs) p.1.1,
    completionCoeCLM (tensorFock Hs) (dGammaGraph Hs A p))

/-- `graphPairMap` is continuous. -/
theorem continuous_graphPairMap (Hs : IPSpace) (A : Hs.carrier →L[ℂ] Hs.carrier) :
    Continuous (graphPairMap Hs A) :=
  Continuous.prodMk
    ((completionCoeCLM (tensorFock Hs)).continuous.comp
      (continuous_fst.comp continuous_subtype_val))
    (((completionCoeCLM (tensorFock Hs)).continuous.comp (dGammaGraphCLM Hs A).continuous))

/-- **The graph of the sum form on finite-particle vectors**, as a subset of the completion of the
tensor Fock space squared. -/
def finGraph (Hs : IPSpace) (A : Hs.carrier →L[ℂ] Hs.carrier) :
    Set (UniformSpace.Completion (tensorFock Hs) ×
      UniformSpace.Completion (tensorFock Hs)) :=
  graphPairMap Hs A '' Set.range (graphOfFin Hs)

/-- **The graph of the completed map**, as a subset of the completion of the tensor Fock space
squared. -/
def complGraph (Hs : IPSpace) (A : Hs.carrier →L[ℂ] Hs.carrier) :
    Set (UniformSpace.Completion (tensorFock Hs) ×
      UniformSpace.Completion (tensorFock Hs)) :=
  Set.range fun p : UniformSpace.Completion (graphDom Hs) =>
    (graphFstCompletion Hs p, dGammaGraphCompletion Hs A p)

/-- The finite-particle vectors are justified as points of the graph domain. -/
theorem graphPairMap_graphOfFin (Hs : IPSpace) (A : Hs.carrier →L[ℂ] Hs.carrier)
    (x : tensorFockFin Hs) :
    graphPairMap Hs A (graphOfFin Hs x)
      = (completionCoeCLM (tensorFock Hs) x.1,
          completionCoeCLM (tensorFock Hs)
            (dGammaFockOp Hs (A : Hs.carrier →ₗ[ℂ] Hs.carrier) x)) := by
  rw [graphPairMap, dGammaGraph_graphOfFin]
  exact Prod.ext rfl rfl

/-- **The graph of the completed map lies in the closure of the graph of `dΓ(A)`**: every point of
`complGraph` is a limit of finite-particle graph pairs.  Hence the completed map is a restriction
of the closure of `dΓ(A)` to the completion of the graph domain. -/
theorem complGraph_subset_closure (Hs : IPSpace) (A : Hs.carrier →L[ℂ] Hs.carrier) :
    complGraph Hs A ⊆ closure (finGraph Hs A) := by
  have hdense : Dense (Set.range (graphOfFin Hs)) := dense_range_graphOfFin Hs
  have hfin : ∀ q : graphDom Hs, graphPairMap Hs A q ∈ closure (finGraph Hs A) := by
    intro q
    have hq : q ∈ closure (Set.range (graphOfFin Hs)) := by
      rw [hdense.closure_eq]
      exact Set.mem_univ q
    exact image_closure_subset_closure_image (continuous_graphPairMap Hs A) ⟨q, hq, rfl⟩
  rintro _ ⟨p, rfl⟩
  obtain ⟨r, hqr⟩ : ∃ r : ℕ → graphDom Hs,
      Tendsto (fun j => completionCoeCLM (graphDom Hs) (r j)) atTop (𝓝 p) := by
    have hd : DenseRange (completionCoeCLM (graphDom Hs)) :=
      UniformSpace.Completion.denseRange_coe
    have hp : p ∈ closure (Set.range (completionCoeCLM (graphDom Hs))) := by
      rw [hd.closure_range]
      exact Set.mem_univ p
    obtain ⟨q, hq, hqp⟩ := mem_closure_iff_seq_limit.mp hp
    choose r hr using hq
    exact ⟨r, by simpa only [hr] using hqp⟩
  have hlim : Tendsto (fun j => ((graphFstCompletion Hs) (completionCoeCLM (graphDom Hs) (r j)),
      dGammaGraphCompletion Hs A (completionCoeCLM (graphDom Hs) (r j))))
      atTop (𝓝 (graphFstCompletion Hs p, dGammaGraphCompletion Hs A p)) := by
    refine (Prod.tendsto_iff _ _).mpr ⟨?_, ?_⟩
    · exact ((graphFstCompletion Hs).continuous.tendsto p).comp hqr
    · exact ((dGammaGraphCompletion Hs A).continuous.tendsto p).comp hqr
  refine isClosed_closure.mem_of_tendsto hlim (Filter.Eventually.of_forall fun j => ?_)
  simpa only [graphFstCompletion_coe, dGammaGraphCompletion_coe] using hfin (r j)

/-! ## Closability of the tensor sum form -/

/-- **The finite-particle graph as the range of a linear map**: `x ↦ (x, dΓ(A)x)`, read in the
completion of the tensor Fock space.  Its range is exactly `finGraph`, so the finite-particle graph
is a linear subspace of `F̃ × F̃` and its closure is a closed subspace. -/
def finGraphLin (Hs : IPSpace) (A : Hs.carrier →L[ℂ] Hs.carrier) :
    tensorFockFin Hs →ₗ[ℂ] UniformSpace.Completion (tensorFock Hs) ×
      UniformSpace.Completion (tensorFock Hs) :=
  LinearMap.prod
    ((completionCoeCLM (tensorFock Hs) : tensorFock Hs →ₗ[ℂ]
      UniformSpace.Completion (tensorFock Hs)).comp (tensorFockFin Hs).subtype)
    ((completionCoeCLM (tensorFock Hs) : tensorFock Hs →ₗ[ℂ]
      UniformSpace.Completion (tensorFock Hs)).comp
      (dGammaFockOp Hs (A : Hs.carrier →ₗ[ℂ] Hs.carrier)))

/-- The finite-particle graph map on a point: the pair of the vector and of `dΓ(A)` on it, both
read in the completion of the tensor Fock space. -/
@[simp] theorem finGraphLin_apply (Hs : IPSpace) (A : Hs.carrier →L[ℂ] Hs.carrier)
    (x : tensorFockFin Hs) :
    finGraphLin Hs A x =
      (completionCoeCLM (tensorFock Hs) (x : tensorFock Hs),
        completionCoeCLM (tensorFock Hs)
          (dGammaFockOp Hs (A : Hs.carrier →ₗ[ℂ] Hs.carrier) x)) := by
  simp only [finGraphLin]
  rfl

/-- **`finGraph` is the range of `finGraphLin`**. -/
theorem finGraph_eq_range (Hs : IPSpace) (A : Hs.carrier →L[ℂ] Hs.carrier) :
    finGraph Hs A = Set.range (finGraphLin Hs A) := by
  ext p
  constructor
  · rintro ⟨q, ⟨x, rfl⟩, hq⟩
    exact ⟨x, by rw [← hq, graphPairMap_graphOfFin, finGraphLin_apply]⟩
  · rintro ⟨x, rfl⟩
    refine ⟨graphOfFin Hs x, ⟨x, rfl⟩, ?_⟩
    rw [graphPairMap_graphOfFin, finGraphLin_apply]

/-- **The closure of the finite-particle graph is the closure of a subspace**. -/
theorem closure_finGraph_eq_topologicalClosure (Hs : IPSpace)
    (A : Hs.carrier →L[ℂ] Hs.carrier) :
    closure (finGraph Hs A) =
      ((LinearMap.range (finGraphLin Hs A)).topologicalClosure :
        Set (UniformSpace.Completion (tensorFock Hs) ×
          UniformSpace.Completion (tensorFock Hs))) := by
  rw [finGraph_eq_range]
  refine congrArg closure ?_
  ext q
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨x, rfl⟩
  · rintro ⟨x, rfl⟩
    exact ⟨x, rfl⟩

/-- **The closure is single-valued at the origin**, the tensor-Fock form of closability: if
`(0, v)` is a limit of finite-particle graph pairs, then `v = 0`, by the adjoint identity
`⟨dΓ(A)x, y⟩ = ⟨x, dΓ(A')y⟩` and density of the finite-particle vectors. -/
theorem eq_zero_of_mem_closure_finGraph (Hs : IPSpace) (A A' : Hs.carrier →L[ℂ] Hs.carrier)
    (hA : ∀ x y : Hs.carrier, (inner ℂ (A x) y : ℂ) = inner ℂ x (A' y))
    {v : UniformSpace.Completion (tensorFock Hs)}
    (hv : ((0 : UniformSpace.Completion (tensorFock Hs)), v) ∈ closure (finGraph Hs A)) :
    v = 0 := by
  classical
  rw [finGraph_eq_range] at hv
  obtain ⟨p, hp, hpv⟩ := mem_closure_iff_seq_limit.mp hv
  have hpv' : Tendsto p atTop (𝓝 (0 : UniformSpace.Completion (tensorFock Hs)) ×ˢ 𝓝 v) := by
    rwa [nhds_prod_eq] at hpv
  choose x hx using hp
  have hfin : ∀ a b : tensorFockFin Hs,
      (inner ℂ (dGammaFockOp Hs (A : Hs.carrier →ₗ[ℂ] Hs.carrier) a :
          tensorFock Hs) (b : tensorFock Hs) : ℂ)
        = inner ℂ (a : tensorFock Hs)
            (dGammaFockOp Hs (A' : Hs.carrier →ₗ[ℂ] Hs.carrier) b : tensorFock Hs) := by
    intro a b
    have h := inner_dGammaGraph_adjoint Hs A A' hA (graphOfFin Hs a) (graphOfFin Hs b)
    simpa only [dGammaGraph_graphOfFin, graphOfFin] using h
  have hzero : ∀ y : tensorFockFin Hs,
      (inner ℂ v (completionCoeCLM (tensorFock Hs) (y : tensorFock Hs)) : ℂ) = 0 := by
    intro y
    have hpair : ∀ k : ℕ, (inner ℂ ((p k).2)
        (completionCoeCLM (tensorFock Hs) (y : tensorFock Hs)) : ℂ)
        = inner ℂ ((p k).1) (completionCoeCLM (tensorFock Hs)
            (dGammaFockOp Hs (A' : Hs.carrier →ₗ[ℂ] Hs.carrier) y)) := by
      intro k
      have h1 : (p k).1 = completionCoeCLM (tensorFock Hs) (x k : tensorFock Hs) := by
        rw [← hx k, finGraphLin_apply]
      have h2 : (p k).2 = completionCoeCLM (tensorFock Hs)
          (dGammaFockOp Hs (A : Hs.carrier →ₗ[ℂ] Hs.carrier) (x k)) := by
        rw [← hx k, finGraphLin_apply]
      simp only [h1, h2, completionCoeCLM_apply, UniformSpace.Completion.inner_coe]
      exact hfin (x k) y
    have hlimL : Tendsto (fun k => (inner ℂ ((p k).2)
        (completionCoeCLM (tensorFock Hs) (y : tensorFock Hs)) : ℂ)) atTop
        (𝓝 (inner ℂ v (completionCoeCLM (tensorFock Hs) (y : tensorFock Hs)) : ℂ)) := by
      have hcont : Continuous fun u : UniformSpace.Completion (tensorFock Hs) =>
          (inner ℂ u (completionCoeCLM (tensorFock Hs) (y : tensorFock Hs)) : ℂ) :=
        continuous_inner.comp (continuous_id.prodMk continuous_const)
      exact hcont.tendsto v |>.comp hpv'.snd
    have hlimR : Tendsto (fun k => (inner ℂ ((p k).1)
        (completionCoeCLM (tensorFock Hs)
          (dGammaFockOp Hs (A' : Hs.carrier →ₗ[ℂ] Hs.carrier) y)) : ℂ)) atTop (𝓝 0) := by
      have hcont : Continuous fun u : UniformSpace.Completion (tensorFock Hs) =>
          (inner ℂ u (completionCoeCLM (tensorFock Hs)
            (dGammaFockOp Hs (A' : Hs.carrier →ₗ[ℂ] Hs.carrier) y)) : ℂ) :=
        continuous_inner.comp (continuous_id.prodMk continuous_const)
      have h0 : (inner ℂ (0 : UniformSpace.Completion (tensorFock Hs)) (completionCoeCLM
          (tensorFock Hs) (dGammaFockOp Hs (A' : Hs.carrier →ₗ[ℂ] Hs.carrier) y)) : ℂ) = 0 := by
        simp
      simpa only [h0] using hcont.tendsto 0 |>.comp hpv'.fst
    have hR' : Tendsto (fun k => (inner ℂ ((p k).2)
        (completionCoeCLM (tensorFock Hs) (y : tensorFock Hs)) : ℂ)) atTop (𝓝 0) := by
      simpa only [← hpair] using hlimR
    exact tendsto_nhds_unique hlimL hR'
  have hdense := dense_range_completion_coe_fin Hs
  have hvan : ∀ u : UniformSpace.Completion (tensorFock Hs), (inner ℂ v u : ℂ) = 0 := by
    have hclosed : IsClosed {u : UniformSpace.Completion (tensorFock Hs) |
        (inner ℂ v u : ℂ) = 0} :=
      isClosed_eq (continuous_inner.comp (continuous_const.prodMk continuous_id))
        continuous_const
    have hsub : (Set.range fun y : tensorFockFin Hs =>
        completionCoeCLM (tensorFock Hs) (y : tensorFock Hs))
        ⊆ {u : UniformSpace.Completion (tensorFock Hs) | (inner ℂ v u : ℂ) = 0} := by
      rintro _ ⟨y, rfl⟩
      exact hzero y
    intro u
    have huniv : (Set.univ : Set (UniformSpace.Completion (tensorFock Hs)))
        ⊆ {u : UniformSpace.Completion (tensorFock Hs) | (inner ℂ v u : ℂ) = 0} := by
      rw [← hdense.closure_eq]
      exact (closure_mono hsub).trans_eq hclosed.closure_eq
    exact huniv (Set.mem_univ u)
  exact inner_self_eq_zero.mp (hvan v)

/-- **Closability of the tensor sum form**: the closure of the finite-particle graph is
single-valued, so `dΓ(A)` on finite-particle vectors is a closable operator. -/
theorem closure_finGraph_single_valued (Hs : IPSpace) (A A' : Hs.carrier →L[ℂ] Hs.carrier)
    (hA : ∀ x y : Hs.carrier, (inner ℂ (A x) y : ℂ) = inner ℂ x (A' y))
    {u v v' : UniformSpace.Completion (tensorFock Hs)}
    (hv : (u, v) ∈ closure (finGraph Hs A)) (hv' : (u, v') ∈ closure (finGraph Hs A)) :
    v = v' := by
  have hmem : ((0 : UniformSpace.Completion (tensorFock Hs)), v - v')
      ∈ closure (finGraph Hs A) := by
    rw [closure_finGraph_eq_topologicalClosure Hs A] at hv hv' ⊢
    have hdiff := ((LinearMap.range (finGraphLin Hs A)).topologicalClosure).sub_mem hv hv'
    simpa using hdiff
  exact sub_eq_zero.mp (eq_zero_of_mem_closure_finGraph Hs A A' hA hmem)

/-- **Every bounded sum form is closable on the tensor Fock space**: with `A' = A†` no symmetry of
the one-particle operator is needed. -/
theorem closure_finGraph_single_valued_adjoint (Hs : IPSpace) [CompleteSpace Hs.carrier]
    (A : Hs.carrier →L[ℂ] Hs.carrier)
    {u v v' : UniformSpace.Completion (tensorFock Hs)}
    (hv : (u, v) ∈ closure (finGraph Hs A)) (hv' : (u, v') ∈ closure (finGraph Hs A)) :
    v = v' :=
  closure_finGraph_single_valued Hs A (ContinuousLinearMap.adjoint A)
    (fun x y => (ContinuousLinearMap.adjoint_inner_right A x y).symm) hv hv'

/-! ## The domain of the closure -/

/-- **The domain of the closure of `dΓ(A)`**: the first-coordinate projection of the closed
finite-particle graph.  It is a submodule of the completion of the tensor Fock space, and `u` lies
in it exactly when it is the first coordinate of some point of the closure. -/
def closureDom (Hs : IPSpace) (A : Hs.carrier →L[ℂ] Hs.carrier) :
    Submodule ℂ (UniformSpace.Completion (tensorFock Hs)) :=
  ((LinearMap.range (finGraphLin Hs A)).topologicalClosure).map (LinearMap.fst ℂ _ _)

/-- **The domain is the first-coordinate projection of the closure**. -/
theorem mem_closureDom_iff (Hs : IPSpace) (A : Hs.carrier →L[ℂ] Hs.carrier)
    (u : UniformSpace.Completion (tensorFock Hs)) :
    u ∈ closureDom Hs A ↔ ∃ w, (u, w) ∈ closure (finGraph Hs A) := by
  have hset : ((LinearMap.range (finGraphLin Hs A)).topologicalClosure :
      Set (UniformSpace.Completion (tensorFock Hs) ×
        UniformSpace.Completion (tensorFock Hs))) = closure (finGraph Hs A) :=
    (closure_finGraph_eq_topologicalClosure Hs A).symm
  rw [closureDom]
  constructor
  · intro hu
    rw [Submodule.mem_map] at hu
    obtain ⟨p, hp, hp1⟩ := hu
    refine ⟨p.2, ?_⟩
    rw [← hp1]
    exact hset ▸ hp
  · rintro ⟨w, hw⟩
    rw [Submodule.mem_map]
    refine ⟨(u, w), ?_, rfl⟩
    change (u, w) ∈ ((LinearMap.range (finGraphLin Hs A)).topologicalClosure :
      Set (UniformSpace.Completion (tensorFock Hs) ×
        UniformSpace.Completion (tensorFock Hs)))
    exact hset.symm ▸ hw

/-- The completion images of the finite-particle vectors lie in the domain of the closure. -/
theorem subset_closureDom_coe_fin (Hs : IPSpace) (A : Hs.carrier →L[ℂ] Hs.carrier) :
    Set.range (fun x : tensorFockFin Hs =>
      completionCoeCLM (tensorFock Hs) (x : tensorFock Hs)) ⊆ (closureDom Hs A : Set _) := by
  rintro _ ⟨x, rfl⟩
  refine (mem_closureDom_iff Hs A (completionCoeCLM (tensorFock Hs) (x : tensorFock Hs))).mpr
    ⟨completionCoeCLM (tensorFock Hs)
      (dGammaFockOp Hs (A : Hs.carrier →ₗ[ℂ] Hs.carrier) x), ?_⟩
  have hm : finGraphLin Hs A x ∈ closure (finGraph Hs A) := by
    rw [finGraph_eq_range]
    exact subset_closure (Set.mem_range_self x)
  simpa only [finGraphLin_apply] using hm

/-- **The domain of the closure is dense**: it contains the completion images of the finite-particle
vectors, which are dense in the completion of the tensor Fock space. -/
theorem dense_closureDom (Hs : IPSpace) (A : Hs.carrier →L[ℂ] Hs.carrier) :
    Dense (closureDom Hs A : Set (UniformSpace.Completion (tensorFock Hs))) := by
  have hsub := subset_closureDom_coe_fin Hs A
  have hdense := dense_range_completion_coe_fin Hs
  rw [dense_iff_closure_eq]
  refine Set.eq_univ_of_forall fun u => ?_
  have hu : u ∈ closure (Set.range fun y : tensorFockFin Hs =>
      completionCoeCLM (tensorFock Hs) (y : tensorFock Hs)) := by
    rw [hdense.closure_eq]
    exact Set.mem_univ u
  exact closure_mono hsub hu

/-- A choice of second coordinate for a point of the domain of the closure. -/
noncomputable def closureOpFun (Hs : IPSpace) (A : Hs.carrier →L[ℂ] Hs.carrier)
    (u : closureDom Hs A) : UniformSpace.Completion (tensorFock Hs) :=
  Classical.choose
    ((mem_closureDom_iff Hs A (u : UniformSpace.Completion (tensorFock Hs))).mp u.2)

/-- The chosen coordinate really is the second coordinate of a point of the closure. -/
theorem closureOpFun_spec (Hs : IPSpace) (A : Hs.carrier →L[ℂ] Hs.carrier)
    (u : closureDom Hs A) :
    ((u : UniformSpace.Completion (tensorFock Hs)), closureOpFun Hs A u)
      ∈ closure (finGraph Hs A) :=
  Classical.choose_spec
    ((mem_closureDom_iff Hs A (u : UniformSpace.Completion (tensorFock Hs))).mp u.2)

/-- The chosen second coordinate is additive. -/
theorem closureOpFun_add (Hs : IPSpace) (A A' : Hs.carrier →L[ℂ] Hs.carrier)
    (hA : ∀ x y : Hs.carrier, (inner ℂ (A x) y : ℂ) = inner ℂ x (A' y))
    (u v : closureDom Hs A) :
    closureOpFun Hs A (u + v) = closureOpFun Hs A u + closureOpFun Hs A v := by
  refine closure_finGraph_single_valued Hs A A' hA
    (u := ((u : UniformSpace.Completion (tensorFock Hs)) +
      (v : UniformSpace.Completion (tensorFock Hs))))
    (closureOpFun_spec Hs A (u + v)) ?_
  have h1 := closureOpFun_spec Hs A u
  have h2 := closureOpFun_spec Hs A v
  rw [closure_finGraph_eq_topologicalClosure Hs A] at h1 h2 ⊢
  have h := ((LinearMap.range (finGraphLin Hs A)).topologicalClosure).add_mem h1 h2
  simpa using h

/-- The chosen second coordinate is homogeneous. -/
theorem closureOpFun_smul (Hs : IPSpace) (A A' : Hs.carrier →L[ℂ] Hs.carrier)
    (hA : ∀ x y : Hs.carrier, (inner ℂ (A x) y : ℂ) = inner ℂ x (A' y))
    (c : ℂ) (u : closureDom Hs A) :
    closureOpFun Hs A (c • u) = c • closureOpFun Hs A u := by
  refine closure_finGraph_single_valued Hs A A' hA
    (u := (c • (u : UniformSpace.Completion (tensorFock Hs))))
    (closureOpFun_spec Hs A (c • u)) ?_
  have h1 := closureOpFun_spec Hs A u
  rw [closure_finGraph_eq_topologicalClosure Hs A] at h1 ⊢
  have h := ((LinearMap.range (finGraphLin Hs A)).topologicalClosure).smul_mem c h1
  simpa using h

/-- **The closure of `dΓ(A)`, as an operator on its domain**. -/
noncomputable def closureOp (Hs : IPSpace) (A A' : Hs.carrier →L[ℂ] Hs.carrier)
    (hA : ∀ x y : Hs.carrier, (inner ℂ (A x) y : ℂ) = inner ℂ x (A' y)) :
    closureDom Hs A →ₗ[ℂ] UniformSpace.Completion (tensorFock Hs) where
  toFun := closureOpFun Hs A
  map_add' := closureOpFun_add Hs A A' hA
  map_smul' := closureOpFun_smul Hs A A' hA

@[simp] theorem closureOp_apply (Hs : IPSpace) (A A' : Hs.carrier →L[ℂ] Hs.carrier)
    (hA : ∀ x y : Hs.carrier, (inner ℂ (A x) y : ℂ) = inner ℂ x (A' y))
    (u : closureDom Hs A) :
    closureOp Hs A A' hA u = closureOpFun Hs A u := rfl

/-- **The closure is the graph of `closureOp`**. -/
theorem closure_finGraph_eq_graph (Hs : IPSpace) (A A' : Hs.carrier →L[ℂ] Hs.carrier)
    (hA : ∀ x y : Hs.carrier, (inner ℂ (A x) y : ℂ) = inner ℂ x (A' y)) :
    closure (finGraph Hs A) = Set.range fun u : closureDom Hs A =>
      ((u : UniformSpace.Completion (tensorFock Hs)), closureOp Hs A A' hA u) := by
  ext q
  constructor
  · rintro hq
    refine ⟨⟨q.1, (mem_closureDom_iff Hs A q.1).mpr ⟨q.2, hq⟩⟩, ?_⟩
    refine Prod.ext rfl ?_
    exact (closure_finGraph_single_valued Hs A A' hA hq (closureOpFun_spec Hs A
      ⟨q.1, (mem_closureDom_iff Hs A q.1).mpr ⟨q.2, hq⟩⟩)).symm
  · rintro ⟨u, rfl⟩
    have h := closureOpFun_spec Hs A u
    simpa only [closureOp_apply] using h

/-- **The closure is a closed operator**: its graph over `closureDom` is closed in the product,
since it is exactly the closure of the finite-particle graph. -/
theorem isClosed_graph_closureOp (Hs : IPSpace) (A A' : Hs.carrier →L[ℂ] Hs.carrier)
    (hA : ∀ x y : Hs.carrier, (inner ℂ (A x) y : ℂ) = inner ℂ x (A' y)) :
    IsClosed (Set.range fun u : closureDom Hs A =>
      ((u : UniformSpace.Completion (tensorFock Hs)), closureOp Hs A A' hA u)) := by
  rw [← closure_finGraph_eq_graph Hs A A' hA]
  exact isClosed_closure

/-- **The closure agrees with `dΓ(A)` on finite-particle vectors**. -/
theorem closureOp_coe_fin (Hs : IPSpace) (A A' : Hs.carrier →L[ℂ] Hs.carrier)
    (hA : ∀ x y : Hs.carrier, (inner ℂ (A x) y : ℂ) = inner ℂ x (A' y))
    (x : tensorFockFin Hs)
    (hx : completionCoeCLM (tensorFock Hs) (x : tensorFock Hs) ∈ closureDom Hs A) :
    closureOp Hs A A' hA
        ⟨completionCoeCLM (tensorFock Hs) (x : tensorFock Hs), hx⟩
      = completionCoeCLM (tensorFock Hs)
          (dGammaFockOp Hs (A : Hs.carrier →ₗ[ℂ] Hs.carrier) x) := by
  refine closure_finGraph_single_valued Hs A A' hA
    (u := completionCoeCLM (tensorFock Hs) (x : tensorFock Hs)) ?_ ?_
  · simpa only [closureOp_apply] using
      closureOpFun_spec Hs A ⟨completionCoeCLM (tensorFock Hs) (x : tensorFock Hs), hx⟩
  · exact subset_closure ⟨graphOfFin Hs x, ⟨x, rfl⟩, graphPairMap_graphOfFin Hs A x⟩

/-- **The completed map is defined on part of the closure's domain**. -/
theorem range_graphFstCompletion_subset_closureDom (Hs : IPSpace)
    (A : Hs.carrier →L[ℂ] Hs.carrier) :
    Set.range (graphFstCompletion Hs) ⊆ (closureDom Hs A : Set _) := by
  intro u hu
  obtain ⟨p, rfl⟩ := hu
  refine (mem_closureDom_iff Hs A _).mpr ⟨dGammaGraphCompletion Hs A p, ?_⟩
  exact complGraph_subset_closure Hs A (by
    rw [complGraph]
    exact Set.mem_range_self p)

/-- **The domain as a sequential projection**: `u` is in the domain of the closure exactly when it
is the limit of finite-particle vectors whose `dΓ(A)`-images converge. -/
theorem mem_closureDom_iff_seq (Hs : IPSpace) (A : Hs.carrier →L[ℂ] Hs.carrier)
    (u : UniformSpace.Completion (tensorFock Hs)) :
    u ∈ closureDom Hs A ↔ ∃ x : ℕ → tensorFockFin Hs,
      Tendsto (fun k => completionCoeCLM (tensorFock Hs) (x k : tensorFock Hs)) atTop (𝓝 u) ∧
      ∃ w, Tendsto (fun k => completionCoeCLM (tensorFock Hs)
        (dGammaFockOp Hs (A : Hs.carrier →ₗ[ℂ] Hs.carrier) (x k))) atTop (𝓝 w) := by
  classical
  constructor
  · rw [mem_closureDom_iff]
    rintro ⟨w, hw⟩
    rw [finGraph_eq_range] at hw
    obtain ⟨p, hp, hpw⟩ := mem_closure_iff_seq_limit.mp hw
    choose x hx using hp
    have hpw' : Tendsto p atTop (𝓝 u ×ˢ 𝓝 w) := by rwa [nhds_prod_eq] at hpw
    refine ⟨x, ?_, w, ?_⟩
    · simpa only [← hx, finGraphLin_apply] using hpw'.fst
    · simpa only [← hx, finGraphLin_apply] using hpw'.snd
  · rintro ⟨x, hx, w, hw⟩
    refine (mem_closureDom_iff Hs A u).mpr ⟨w, ?_⟩
    rw [finGraph_eq_range]
    have hp : Tendsto (fun k => finGraphLin Hs A (x k)) atTop (𝓝 (u, w)) :=
      (Prod.tendsto_iff _ _).mpr ⟨by simpa only [finGraphLin_apply] using hx,
        by simpa only [finGraphLin_apply] using hw⟩
    exact isClosed_closure.mem_of_tendsto hp
      (Filter.Eventually.of_forall fun k => subset_closure (Set.mem_range_self _))

end

end BookProof.SecondQuantFockGraphNorm
