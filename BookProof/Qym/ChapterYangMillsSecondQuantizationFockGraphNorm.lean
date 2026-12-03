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
`dGammaSector`.  Nothing new is proved analytically — the level bounds and the coordinatewise
identities are the tensor-Fock ones already available (`dGammaSum_id_apply`,
`dGammaSum_opNorm_le`) — but the graph domain, the bounded graph operator and its completion are
stated here for the tensor space, so the QYM second-quantization track has the same domain-and-
completion layer on both assembly routes.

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
* `dGammaGraphCompletion_graphOfFin` — **the completion restricts to `dGammaFockOp`** on
  finite-particle vectors, with `dense_tensorFockFin` the density that makes it the extension.

## Boundaries

As on the symmetric side, the extension is valued in the completion of the Fock space: the levels
are algebraic tensor powers, which are pre-Hilbert but not complete, so `tensorFock Hs` itself has
no completeness available here.  Not proved here: symmetry of the graph operator (that needs the
inner product and the adjoint identity `dGammaFockOp_inner_adjoint`), and the truncation/closure
statements of the symmetric module, which are not repeated.  Nothing is assumed: the module
contains no `axiom` and no `sorry`.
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

end

end BookProof.SecondQuantFockGraphNorm
