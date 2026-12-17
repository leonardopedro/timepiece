import Mathlib
import BookProof.Toolbox.ChapterFriedrichsCanonical
import BookProof.ChapterFlowDGammaEsa
import BookProof.Toolbox.ChapterFockStatisticsCompletion
import BookProof.Toolbox.ChapterTensorLowerBound
import BookProof.ChapterDirectSumEdge
import BookProof.Toolbox.ChapterStoneBridge
import BookProof.Toolbox.ChapterEsaClosure

/-!
# Second quantization conserves the Friedrichs extension

Let `h` be a densely defined, symmetric, positive one-particle operator `P : PosSymOp Hs.carrier`
on a complete inner product space `Hs.carrier` (with no boundedness assumption and no
essential self-adjointness assumption), and let `h_F = friedrichsOp P hdense` be its canonical
Friedrichs extension.  This module proves that second quantization `h ↦ dΓ(h)` and its
multiplicative unitary flow `t ↦ Γ(e^{-it h_F})` conserve the Friedrichs extension, on both:

1. the completed tensor Fock space `FockH Hs = ℓ²(n, fockSector Hs n)`; and
2. the completed symmetric (bosonic) Fock space `hbosonicFock Hs`.

Specifically:

* **`dGamma_friedrichs_eq_closure`** — on `FockH Hs`, the Friedrichs extension of `dΓ(h)`
  coincides (same domain, same values) with the closure of `dΓ(h_F)` on
  `⊕ₐₗ𝓰 fockSectorDom (Dom h_F)`: `(dΓ(h))_F = clExt (dΓ(h_F))`.
* **`gammaFock_stoneU_eq_friedrichs_stoneU`** — on `FockH Hs`, the second-quantized unitary
  group built from the one-particle Friedrichs flow equals the Stone flow of `(dΓ(h))_F`:
  `Γ(e^{-it h_F}) = e^{-it (dΓ(h))_F}`.
* **`hbosonic_dGamma_friedrichs_eq_closure`** and **`gammaBosonic_stoneU_eq_friedrichs_stoneU`** —
  the exact same conservation and flow identity on the physical symmetric (bosonic) Fock space
  `hbosonicFock Hs`.

## Mechanism

Three proved ingredients combine without any boundedness or one-particle ESA hypothesis:

1. **Product form-norm inequality** (`norm_mkSectorFormDom_tmul_le`): on `a ⊗ₜ b` in `D ⊗ D^{⊗n}`,
   `‖a ⊗ₜ b‖_{Q(dΓ)} ≤ ‖a‖_{Q(h)} · ‖b‖_{Q(dΓ)}` because `h ≥ 0` and `dΓ(h)⁽ⁿ⁾ ≥ 0`.  Induction
   on `n` shows `(formDomain h)^{⊗n} ⊆ formDomain (dΓ(h)⁽ⁿ⁾)`, and `ℓ²`-assembly puts the
   finite-particle domain over `Dom(h_F) ⊆ formDomain(h)` inside `formDomain (dΓ(h))`.
2. **Flow ESA for `dΓ(h_F)`**: by `ChapterFlowDGammaEsa` (applied to the self-adjoint operator
   `h_F`, which always has a Stone flow), `dΓ(h_F)` is essentially self-adjoint on the
   finite-particle domain over `Dom(h_F)`.
3. **Canonicity** (`friedrichs_canonical` + `isSelfAdjointExtension_unique_of_esa`): `(dΓ(h))_F`
   extends `dΓ(h_F)`, hence equals the unique self-adjoint extension `clExt (dΓ(h_F))`, and
   `eq_stoneU_of_dense_core` identifies `Γ(e^{-it h_F})` with `e^{-it (dΓ(h))_F}`.

Nothing is assumed: the module contains no `axiom` and no `sorry`.
-/

namespace BookProof.SecondQuantizationFriedrichs

open Filter Topology
open scoped TensorProduct ENNReal
open BookProof.FarisLavine BookProof.GraphCore BookProof.TensorCore
  BookProof.SecondQuantizationCore BookProof.DirectSumEsa BookProof.DirectSumEdge
  BookProof.YangMillsFriedrichs BookProof.FriedrichsExtension
  BookProof.FriedrichsExtension.FormDom BookProof.FriedrichsCanonical
  BookProof.EsaClosure BookProof.ChapterStoneResolvent BookProof.StoneBridge
  BookProof.FlowDGamma BookProof.TensorBound BookProof.ReducedEsa
  BookProof.GroupAverage BookProof.TensorPerm BookProof.FockStatistics
  BookProof.DiagonalDGamma

noncomputable section

/-- The completed tensor Fock space `ℓ²(n, fockSector Hs n)`. -/
abbrev FockH (Hs : IPSpace) : Type := lp (fun n : ℕ => fockSector Hs n) 2

instance completeSpace_fockH (Hs : IPSpace) : CompleteSpace (FockH Hs) := by
  infer_instance

/-- The bundled unbounded self-adjoint operator of the Friedrichs extension of `P`. -/
def friedrichsUSA {Hs : IPSpace} [CompleteSpace Hs.carrier]
    (P : PosSymOp Hs.carrier) (hdense : Dense (P.dom : Set Hs.carrier)) :
    UnboundedSelfAdjoint Hs.carrier :=
  unboundedSelfAdjointOf hdense
    (isSelfAdjointExtension_of_positive (friedrichsOp_isPositiveSelfAdjointExtension P hdense))

@[simp] theorem friedrichsUSA_domain {Hs : IPSpace} [CompleteSpace Hs.carrier]
    (P : PosSymOp Hs.carrier) (hdense : Dense (P.dom : Set Hs.carrier)) :
    (friedrichsUSA P hdense).domain = friedrichsDomain P := rfl

@[simp] theorem friedrichsUSA_op {Hs : IPSpace} [CompleteSpace Hs.carrier]
    (P : PosSymOp Hs.carrier) (hdense : Dense (P.dom : Set Hs.carrier)) :
    (friedrichsUSA P hdense).op = friedrichsOp P hdense := rfl

/-! ## Section 1 — Positivity and density of `dΓ` on sectors and `FockH` -/

/-- Finite orthonormal expansion in the first tensor factor. -/
theorem exists_orthonormal_expansion_left {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [NormedAddCommGroup F] [InnerProductSpace ℂ F] (z : E ⊗[ℂ] F) :
    ∃ (m : ℕ) (e : Fin m → E) (v : Fin m → F),
      (∀ i j : Fin m, inner ℂ (e i) (e j) = if i = j then (1 : ℂ) else 0) ∧
        z = ∑ i, e i ⊗ₜ[ℂ] v i := by
  obtain ⟨m, e, v, he, hcomm⟩ := exists_orthonormal_expansion (TensorProduct.comm ℂ E F z)
  refine ⟨m, e, v, he, ?_⟩
  have hz := congrArg (TensorProduct.comm ℂ E F).symm hcomm
  rw [LinearEquiv.symm_apply_apply, map_sum] at hz
  exact hz.trans (Finset.sum_congr rfl fun i _ => rfl)

/-- **Sectorwise positivity of `dΓ(A)⁽ⁿ⁾`**: a nonnegative one-particle quadratic form induces a
nonnegative quadratic form on every algebraic tensor power `D^{⊗n}`. -/
theorem derPow_quadForm_nonneg (Hs : IPSpace) {D : Submodule ℂ Hs.carrier} (A : D →ₗ[ℂ] Hs.carrier)
    (hpos : ∀ u : D, 0 ≤ quadForm A u) :
    ∀ (n : ℕ) (z : ((domSpace Hs D).pow n).carrier),
      0 ≤ (inner ℂ (inclPow Hs D n z) (derPow Hs D A n z) : ℂ).re
  | 0, z => by simp [derPow_zero]
  | n + 1, z => by
      have ih := derPow_quadForm_nonneg Hs A hpos n
      have hsplit : derPow Hs D A (n + 1) z
          = TensorProduct.map A (inclPow Hs D n).toLinearMap z
            + TensorProduct.map D.subtype (derPow Hs D A n) z := rfl
      rw [hsplit, inner_add_right, Complex.add_re]
      -- first term: `A ⊗ inclPow n`
      have h1 : 0 ≤ (inner ℂ (inclPow Hs D (n + 1) z)
          (TensorProduct.map A (inclPow Hs D n).toLinearMap z) : ℂ).re := by
        obtain ⟨m, f, u, hf, rfl⟩ := exists_orthonormal_expansion z
        let u' : Fin m → D := u
        have hincl : inclPow Hs D (n + 1) (∑ j, u' j ⊗ₜ[ℂ] f j)
            = ∑ j, (u' j : Hs.carrier) ⊗ₜ[ℂ] inclPow Hs D n (f j) := by
          rw [map_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [inclPow_tmul]
        have hmap : TensorProduct.map A (inclPow Hs D n).toLinearMap (∑ j, u' j ⊗ₜ[ℂ] f j)
            = ∑ j, (A (u' j)) ⊗ₜ[ℂ] inclPow Hs D n (f j) := by
          rw [map_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          simp [TensorProduct.map_tmul]
        have horth : ∀ i j : Fin m,
            inner ℂ (inclPow Hs D n (f i)) (inclPow Hs D n (f j)) =
              if i = j then (1 : ℂ) else 0 := fun i j => by
          rw [LinearIsometry.inner_map_map, hf i j]
        rw [hincl, hmap, inner_sum]
        have heq : ∑ j : Fin m, inner ℂ (∑ i, (u' i : Hs.carrier) ⊗ₜ[ℂ] inclPow Hs D n (f i))
            ((A (u' j)) ⊗ₜ[ℂ] inclPow Hs D n (f j))
            = ∑ j : Fin m, inner ℂ (u' j : Hs.carrier) (A (u' j)) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [sum_inner, Finset.sum_eq_single j]
          · rw [TensorProduct.inner_tmul, horth j j, if_pos rfl, mul_one]
          · intro i _ hij
            rw [TensorProduct.inner_tmul, horth i j, if_neg hij, mul_zero]
          · intro hj
            simp at hj
        rw [heq, Complex.re_sum]
        exact Finset.sum_nonneg fun j _ => hpos (u' j)
      -- second term: `subtype ⊗ derPow n`
      have h2 : 0 ≤ (inner ℂ (inclPow Hs D (n + 1) z)
          (TensorProduct.map D.subtype (derPow Hs D A n) z) : ℂ).re := by
        obtain ⟨m, e, v, he, rfl⟩ := exists_orthonormal_expansion_left z
        let e' : Fin m → D := e
        have hincl : inclPow Hs D (n + 1) (∑ i, e' i ⊗ₜ[ℂ] v i)
            = ∑ i, (e' i : Hs.carrier) ⊗ₜ[ℂ] inclPow Hs D n (v i) := by
          rw [map_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [inclPow_tmul]
        have hmap : TensorProduct.map D.subtype (derPow Hs D A n) (∑ i, e' i ⊗ₜ[ℂ] v i)
            = ∑ i, (e' i : Hs.carrier) ⊗ₜ[ℂ] derPow Hs D A n (v i) := by
          rw [map_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp [TensorProduct.map_tmul]
        have horth : ∀ i j : Fin m,
            inner ℂ (e' i : Hs.carrier) (e' j : Hs.carrier) =
              if i = j then (1 : ℂ) else 0 := fun i j => by
          simpa [Submodule.coe_inner] using he i j
        rw [hincl, hmap, inner_sum]
        have heq : ∑ j : Fin m, inner ℂ (∑ i, (e' i : Hs.carrier) ⊗ₜ[ℂ] inclPow Hs D n (v i))
            ((e' j : Hs.carrier) ⊗ₜ[ℂ] derPow Hs D A n (v j))
            = ∑ j : Fin m, inner ℂ (inclPow Hs D n (v j)) (derPow Hs D A n (v j)) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [sum_inner, Finset.sum_eq_single j]
          · rw [TensorProduct.inner_tmul, horth j j, if_pos rfl, one_mul]
          · intro i _ hij
            rw [TensorProduct.inner_tmul, horth i j, if_neg hij, zero_mul]
          · intro hj
            simp at hj
        rw [heq, Complex.re_sum]
        exact Finset.sum_nonneg fun j _ => ih (v j)
      exact add_nonneg h1 h2

/-- `fockSectorOp Hs D A n` has a nonnegative quadratic form whenever `A` does. -/
theorem fockSectorOp_quadForm_nonneg (Hs : IPSpace) {D : Submodule ℂ Hs.carrier}
    (A : D →ₗ[ℂ] Hs.carrier) (hpos : ∀ u : D, 0 ≤ quadForm A u)
    (n : ℕ) (x : fockSectorDom Hs D n) :
    0 ≤ quadForm (fockSectorOp Hs D A n) x := by
  obtain ⟨z, hz, hx⟩ := x.2
  set z' : sectorDom Hs D n := ⟨z, hz⟩
  have hx' : (x : fockSector Hs n) = sectorEmb Hs n (z' : (Hs.pow n).carrier) := hx.symm
  have hop : fockSectorOp Hs D A n x = sectorEmb Hs n (sectorOp Hs D A n z') :=
    pushOp_apply (sectorEmb Hs n) (sectorOp Hs D A n) x z' hx'
  obtain ⟨s, hs⟩ := hz
  have hs' : inclPow Hs D n s = z := hs
  have h1 : quadForm (fockSectorOp Hs D A n) x
      = (inner ℂ (inclPow Hs D n s) (derPow Hs D A n s) : ℂ).re := by
    rw [quadForm, hx', hop, LinearIsometry.inner_map_map,
      sectorOp_apply Hs D A n z' s hs'.symm, show (z' : (Hs.pow n).carrier) = z from rfl, ← hs']
  rw [h1]
  exact derPow_quadForm_nonneg Hs A hpos n s

/-- The `n`-particle sector operator as a `PosSymOp` on `fockSector Hs n`. -/
def sectorPosSymOp {Hs : IPSpace} (P : PosSymOp Hs.carrier) (n : ℕ) :
    PosSymOp (fockSector Hs n) where
  dom := fockSectorDom Hs P.dom n
  op := fockSectorOp Hs P.dom P.op n
  sym := symmetricOn_fockSectorOp Hs P.dom P.op P.sym n
  pos := fockSectorOp_quadForm_nonneg Hs P.op P.pos n

/-- `dΓ(h)` on `FockH Hs` as a `PosSymOp`. -/
def dGammaPosSymOp {Hs : IPSpace} (P : PosSymOp Hs.carrier) : PosSymOp (FockH Hs) where
  dom := dsCore (fun n : ℕ => fockSectorDom Hs P.dom n)
  op := dsOp (fun n : ℕ => fockSectorOp Hs P.dom P.op n)
  sym := dsOp_symmetricOn _ (fun n => symmetricOn_fockSectorOp Hs P.dom P.op P.sym n)
  pos := fun x => by
    rw [quadForm_dsOp_eq_sum]
    exact Finset.sum_nonneg fun n _ => fockSectorOp_quadForm_nonneg Hs P.op P.pos n _

/-- Density of `fockSectorDom Hs D n` from density of `D`. -/
theorem dense_fockSectorDom (Hs : IPSpace) (D : Submodule ℂ Hs.carrier)
    (hd : Dense (D : Set Hs.carrier)) (n : ℕ) :
    Dense (fockSectorDom Hs D n : Set (fockSector Hs n)) := by
  have hspan : Dense (Submodule.span ℂ (Set.range fun x : D => (x : Hs.carrier)) :
      Set Hs.carrier) := by
    simpa using hd
  refine (dense_span_fockEigVec Hs D id hspan n).mono ?_
  refine SetLike.coe_subset_coe.mpr (Submodule.span_le.mpr ?_)
  rintro _ ⟨f, rfl⟩
  exact fockEigVec_mem Hs D id n f

/-- Density of `(dGammaPosSymOp P).dom` in `FockH Hs`. -/
theorem dense_dGammaDom {Hs : IPSpace} (P : PosSymOp Hs.carrier)
    (hdense : Dense (P.dom : Set Hs.carrier)) :
    Dense ((dGammaPosSymOp P).dom : Set (FockH Hs)) :=
  dsCore_dense (fun n => dense_fockSectorDom Hs P.dom hdense n)

/-! ## Section 2 — Extension compatibility (`dΓ(A₂)` extends `dΓ(A₁)`) -/

section Extensions

/-- Inclusion of algebraic tensor powers `D₁^{⊗n} → D₂^{⊗n}`. -/
def liftDom (Hs : IPSpace) {D₁ D₂ : Submodule ℂ Hs.carrier} (hsub : D₁ ≤ D₂) :
    ∀ n : ℕ, ((domSpace Hs D₁).pow n).carrier →ₗ[ℂ] ((domSpace Hs D₂).pow n).carrier
  | 0 => LinearMap.id
  | n + 1 => TensorProduct.map (Submodule.inclusion hsub) (liftDom Hs hsub n)

@[simp] theorem liftDom_tmul (Hs : IPSpace) {D₁ D₂ : Submodule ℂ Hs.carrier} (hsub : D₁ ≤ D₂)
    (n : ℕ) (a : D₁) (b : ((domSpace Hs D₁).pow n).carrier) :
    liftDom Hs hsub (n + 1) (a ⊗ₜ[ℂ] b)
      = (Submodule.inclusion hsub a) ⊗ₜ[ℂ] (liftDom Hs hsub n b) :=
  rfl

theorem inclPow_liftDom (Hs : IPSpace) {D₁ D₂ : Submodule ℂ Hs.carrier} (hsub : D₁ ≤ D₂) :
    ∀ (n : ℕ) (z : ((domSpace Hs D₁).pow n).carrier),
      inclPow Hs D₂ n (liftDom Hs hsub n z) = inclPow Hs D₁ n z
  | 0, _ => rfl
  | n + 1, z => by
      induction z using TensorProduct.induction_on with
      | zero => simp
      | tmul a b =>
          rw [liftDom_tmul, inclPow_tmul, inclPow_tmul, inclPow_liftDom Hs hsub n b]
          rfl
      | add x y hx hy => simp only [map_add, hx, hy]

theorem derPow_liftDom (Hs : IPSpace) {D₁ D₂ : Submodule ℂ Hs.carrier} (hsub : D₁ ≤ D₂)
    {A₁ : D₁ →ₗ[ℂ] Hs.carrier} {A₂ : D₂ →ₗ[ℂ] Hs.carrier}
    (hext : ∀ x : D₁, A₂ (Submodule.inclusion hsub x) = A₁ x) :
    ∀ (n : ℕ) (z : ((domSpace Hs D₁).pow n).carrier),
      derPow Hs D₂ A₂ n (liftDom Hs hsub n z) = derPow Hs D₁ A₁ n z
  | 0, _ => rfl
  | n + 1, z => by
      induction z using TensorProduct.induction_on with
      | zero => simp
      | tmul a b =>
          rw [liftDom_tmul, derPow_tmul, derPow_tmul, inclPow_liftDom Hs hsub n b,
            derPow_liftDom Hs hsub hext n b, hext a]
          rfl
      | add x y hx hy => simp only [map_add, hx, hy]

theorem fockSectorDom_mono (Hs : IPSpace) {D₁ D₂ : Submodule ℂ Hs.carrier} (hsub : D₁ ≤ D₂)
    (n : ℕ) : fockSectorDom Hs D₁ n ≤ fockSectorDom Hs D₂ n := by
  rintro x ⟨z, ⟨s, rfl⟩, rfl⟩
  refine ⟨inclPow Hs D₂ n (liftDom Hs hsub n s), ⟨liftDom Hs hsub n s, rfl⟩, ?_⟩
  change sectorEmb Hs n ((inclPow Hs D₂ n) (liftDom Hs hsub n s))
    = sectorEmb Hs n ((inclPow Hs D₁ n) s)
  rw [inclPow_liftDom]

theorem fockSectorOp_extends (Hs : IPSpace) {D₁ D₂ : Submodule ℂ Hs.carrier} (hsub : D₁ ≤ D₂)
    {A₁ : D₁ →ₗ[ℂ] Hs.carrier} {A₂ : D₂ →ₗ[ℂ] Hs.carrier}
    (hext : ∀ x : D₁, A₂ (Submodule.inclusion hsub x) = A₁ x) (n : ℕ)
    (x : fockSectorDom Hs D₁ n) :
    fockSectorOp Hs D₂ A₂ n ⟨x, fockSectorDom_mono Hs hsub n x.2⟩ = fockSectorOp Hs D₁ A₁ n x := by
  obtain ⟨z, ⟨s, hs⟩, hx⟩ := x.2
  have hs' : (inclPow Hs D₁ n) s = z := hs
  have h1 : fockSectorOp Hs D₁ A₁ n x = sectorEmb Hs n (derPow Hs D₁ A₁ n s) := by
    have h0 := pushOp_apply (sectorEmb Hs n) (sectorOp Hs D₁ A₁ n) x ⟨z, ⟨s, hs⟩⟩ hx.symm
    rw [sectorOp_apply Hs D₁ A₁ n _ s hs'.symm] at h0
    exact h0
  have hx' : (x : fockSector Hs n) = sectorEmb Hs n (inclPow Hs D₂ n (liftDom Hs hsub n s)) := by
    change _ = (sectorEmb Hs n).toLinearMap (inclPow Hs D₂ n (liftDom Hs hsub n s))
    rw [inclPow_liftDom, LinearIsometry.coe_toLinearMap, hs']
    exact hx.symm
  have h2 : fockSectorOp Hs D₂ A₂ n ⟨x, fockSectorDom_mono Hs hsub n x.2⟩
      = sectorEmb Hs n (derPow Hs D₂ A₂ n (liftDom Hs hsub n s)) := by
    have h0 := pushOp_apply (sectorEmb Hs n) (sectorOp Hs D₂ A₂ n)
      ⟨x, fockSectorDom_mono Hs hsub n x.2⟩ ⟨_, ⟨liftDom Hs hsub n s, rfl⟩⟩ hx'
    rw [sectorOp_apply Hs D₂ A₂ n _ (liftDom Hs hsub n s) rfl] at h0
    exact h0
  rw [h1, h2, derPow_liftDom Hs hsub hext n s]

end Extensions

/-! ## Section 3 — Form-domain conservation across `dΓ` -/

section FormDomainTools

private theorem exists_norm_le_of_cauchySeq {E : Type*} [NormedAddCommGroup E] {f : ℕ → E}
    (hf : CauchySeq f) : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, ‖f n‖ ≤ C := by
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hf 1 one_pos
  let S : Finset ℝ := (Finset.range (N + 1)).image (fun i => ‖f i‖)
  let M : ℝ :=
    S.sup' ⟨‖f 0‖, Finset.mem_image_of_mem _ (Finset.mem_range.mpr (Nat.zero_lt_succ N))⟩ id
  refine ⟨max (‖f N‖ + 1) (max M 1),
    lt_of_lt_of_le zero_lt_one (le_trans (le_max_right M 1) (le_max_right _ _)), fun n => ?_⟩
  by_cases hn : N ≤ n
  · have hd : ‖f n - f N‖ < 1 := by simpa [dist_eq_norm] using hN n hn N le_rfl
    have h1 := norm_sub_norm_le (f n) (f N)
    linarith [le_max_left (‖f N‖ + 1) (max M 1)]
  · have hlt : n < N + 1 := Nat.lt_succ_of_lt (Nat.lt_of_not_ge hn)
    have hmem : ‖f n‖ ∈ S := Finset.mem_image_of_mem _ (Finset.mem_range.mpr hlt)
    have hle : ‖f n‖ ≤ M := Finset.le_sup' id hmem
    exact le_trans hle (le_trans (le_max_left M 1) (le_max_right _ _))

private theorem tendsto_of_isometry_tendsto {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (e : E →ₗᵢ[ℂ] F) {u : ℕ → E} {x : E} (h : Tendsto (fun m => e (u m)) atTop (𝓝 (e x))) :
    Tendsto u atTop (𝓝 x) := by
  rw [Metric.tendsto_atTop] at h ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := h ε hε
  refine ⟨N, fun n hn => ?_⟩
  have hd : dist (u n) x = dist (e (u n)) (e x) := (e.isometry.dist_eq (u n) x).symm
  rw [hd]
  exact hN n hn

variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]

/-- A Cauchy sequence in `FormDom Q` whose ambient values converge to `w` witnesses `w ∈ formDomain Q`. -/
theorem mem_formDomain_of_cauchy (Q : PosSymOp G) {u : ℕ → FormDom Q}
    (hcau : CauchySeq u) {w : G} (htend : Tendsto (fun m => FormDom.toAmbient (u m)) atTop (𝓝 w)) :
    w ∈ formDomain Q := by
  have hcau' : CauchySeq (fun m => (u m : FormSpace Q)) :=
    (UniformSpace.Completion.uniformContinuous_coe (FormDom Q)).comp_cauchySeq hcau
  obtain ⟨k, hk⟩ := cauchySeq_tendsto_of_complete hcau'
  have hcont : Tendsto (fun m => formExt Q (u m : FormSpace Q)) atTop (𝓝 (formExt Q k)) :=
    ((formExt Q).continuous.tendsto k).comp hk
  have heq : (fun m => formExt Q (u m : FormSpace Q)) = fun m => FormDom.toAmbient (u m) := by
    funext m
    exact formExt_coe Q (u m)
  rw [heq] at hcont
  exact ⟨k, tendsto_nhds_unique hcont htend⟩

/-- Every vector in `formDomain Q` is the ambient limit of a form-Cauchy sequence in `FormDom Q`. -/
theorem exists_seq_formDom (Q : PosSymOp G) {w : G} (hw : w ∈ formDomain Q) :
    ∃ u : ℕ → FormDom Q,
      CauchySeq u ∧ Tendsto (fun m => FormDom.toAmbient (u m)) atTop (𝓝 w) := by
  obtain ⟨k, rfl⟩ := hw
  have hdense : DenseRange (fun x : FormDom Q => (x : FormSpace Q)) :=
    UniformSpace.Completion.denseRange_coe
  have hpick : ∀ m : ℕ, ∃ x : FormDom Q, dist (x : FormSpace Q) k < (1 : ℝ) / ((m : ℝ) + 1) := by
    intro m
    obtain ⟨x, hx⟩ :=
      hdense.exists_dist_lt k (div_pos one_pos (add_pos_of_nonneg_of_pos (Nat.cast_nonneg m) one_pos))
    exact ⟨x, by simpa [dist_comm] using hx⟩
  choose u hu using hpick
  have hk : Tendsto (fun m => (u m : FormSpace Q)) atTop (𝓝 k) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine ⟨N, fun m hm => lt_trans (hu m) ?_⟩
    have hle : (1 : ℝ) / ((m : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hm)
    exact lt_of_le_of_lt hle hN
  have hcau' : CauchySeq (fun m => (u m : FormSpace Q)) := hk.cauchySeq
  have hcau : CauchySeq u := by
    rw [Metric.cauchySeq_iff] at hcau' ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hcau' ε hε
    refine ⟨N, fun p hp q hq => ?_⟩
    simpa [UniformSpace.Completion.dist_eq] using hN p hp q hq
  have htend : Tendsto (fun m => FormDom.toAmbient (u m)) atTop (𝓝 (formExt Q k)) := by
    have hc := ((formExt Q).continuous.tendsto k).comp hk
    simpa [Function.comp_def, formExt_coe] using hc
  exact ⟨u, hcau, htend⟩

end FormDomainTools

/-- Map a tensor-power vector `z ∈ P.dom^{⊗n}` into `FormDom (sectorPosSymOp P n)`. -/
def mkSectorFormDom {Hs : IPSpace} (P : PosSymOp Hs.carrier) (n : ℕ) :
    ((domSpace Hs P.dom).pow n).carrier →ₗ[ℂ] FormDom (sectorPosSymOp P n) where
  toFun z := ⟨sectorEmb Hs n (inclPow Hs P.dom n z),
    ⟨inclPow Hs P.dom n z, ⟨z, rfl⟩, rfl⟩⟩
  map_add' x y := by
    apply FormDom.toDom_injective
    apply Subtype.ext
    change sectorEmb Hs n (inclPow Hs P.dom n (x + y))
      = sectorEmb Hs n (inclPow Hs P.dom n x) + sectorEmb Hs n (inclPow Hs P.dom n y)
    rw [map_add, map_add]
  map_smul' c x := by
    apply FormDom.toDom_injective
    apply Subtype.ext
    change sectorEmb Hs n (inclPow Hs P.dom n (c • x))
      = c • sectorEmb Hs n (inclPow Hs P.dom n x)
    rw [map_smul, map_smul]

@[simp] theorem toAmbient_mkSectorFormDom {Hs : IPSpace} (P : PosSymOp Hs.carrier) (n : ℕ)
    (z : ((domSpace Hs P.dom).pow n).carrier) :
    FormDom.toAmbient (mkSectorFormDom P n z) = sectorEmb Hs n (inclPow Hs P.dom n z) := rfl

theorem norm_sq_mkSectorFormDom {Hs : IPSpace} (P : PosSymOp Hs.carrier) (n : ℕ)
    (z : ((domSpace Hs P.dom).pow n).carrier) :
    ‖mkSectorFormDom P n z‖ ^ 2 =
      ‖inclPow Hs P.dom n z‖ ^ 2 +
        (inner ℂ (inclPow Hs P.dom n z) (derPow Hs P.dom P.op n z) : ℂ).re := by
  rw [FormDom.norm_sq_eq, toAmbient_mkSectorFormDom, (sectorEmb Hs n).norm_map]
  congr 1
  have hop : (sectorPosSymOp P n).op (FormDom.toDom (mkSectorFormDom P n z))
      = sectorEmb Hs n (derPow Hs P.dom P.op n z) := by
    have h1 := pushOp_apply (sectorEmb Hs n) (sectorOp Hs P.dom P.op n)
      (FormDom.toDom (mkSectorFormDom P n z)) ⟨inclPow Hs P.dom n z, ⟨z, rfl⟩⟩ rfl
    rw [sectorOp_apply Hs P.dom P.op n _ z rfl] at h1
    exact h1
  rw [hop, LinearIsometry.inner_map_map]

/-- **Product form-norm inequality**: on `a ⊗ₜ b ∈ P.dom ⊗ P.dom^{⊗n}`,
`‖a ⊗ₜ b‖_{Q(dΓ)} ≤ ‖a‖_{Q(h)} · ‖b‖_{Q(dΓ)}`. -/
theorem norm_mkSectorFormDom_tmul_le {Hs : IPSpace} (P : PosSymOp Hs.carrier) (n : ℕ)
    (a : FormDom P) (b : ((domSpace Hs P.dom).pow n).carrier) :
    ‖mkSectorFormDom P (n + 1) ((FormDom.toDom a) ⊗ₜ[ℂ] b)‖
      ≤ ‖a‖ * ‖mkSectorFormDom P n b‖ := by
  have hsq : ‖mkSectorFormDom P (n + 1) ((FormDom.toDom a) ⊗ₜ[ℂ] b)‖ ^ 2
      ≤ (‖a‖ * ‖mkSectorFormDom P n b‖) ^ 2 := by
    rw [mul_pow, norm_sq_mkSectorFormDom, FormDom.norm_sq_eq a, norm_sq_mkSectorFormDom]
    have ha_eq : (FormDom.toDom a : Hs.carrier) = FormDom.toAmbient a := rfl
    have hnorm : ‖inclPow Hs P.dom (n + 1) ((FormDom.toDom a) ⊗ₜ[ℂ] b)‖ ^ 2
        = ‖FormDom.toAmbient a‖ ^ 2 * ‖inclPow Hs P.dom n b‖ ^ 2 := by
      rw [inclPow_tmul, ha_eq, TensorProduct.norm_tmul, mul_pow]
    have hder : (inner ℂ (inclPow Hs P.dom (n + 1) ((FormDom.toDom a) ⊗ₜ[ℂ] b))
          (derPow Hs P.dom P.op (n + 1) ((FormDom.toDom a) ⊗ₜ[ℂ] b)) : ℂ).re
        = (inner ℂ (FormDom.toAmbient a) (P.op (FormDom.toDom a)) : ℂ).re
            * ‖inclPow Hs P.dom n b‖ ^ 2
          + ‖FormDom.toAmbient a‖ ^ 2
            * (inner ℂ (inclPow Hs P.dom n b) (derPow Hs P.dom P.op n b) : ℂ).re := by
      have hna : (inner ℂ (FormDom.toAmbient a) (FormDom.toAmbient a) : ℂ)
          = ((‖FormDom.toAmbient a‖ ^ 2 : ℝ) : ℂ) := by
        simp [inner_self_eq_norm_sq_to_K]
      have hnb : (inner ℂ (inclPow Hs P.dom n b) (inclPow Hs P.dom n b) : ℂ)
          = ((‖inclPow Hs P.dom n b‖ ^ 2 : ℝ) : ℂ) := by
        simp [inner_self_eq_norm_sq_to_K]
      rw [inclPow_tmul, derPow_tmul, ha_eq, inner_add_right, TensorProduct.inner_tmul,
        TensorProduct.inner_tmul, Complex.add_re, hna, hnb, Complex.mul_re, Complex.mul_re]
      simp only [Complex.ofReal_re, Complex.ofReal_im]
      ring
    rw [hnorm, hder]
    have hpa : 0 ≤ (inner ℂ (FormDom.toAmbient a) (P.op (FormDom.toDom a)) : ℂ).re := by
      have hp := P.pos (FormDom.toDom a)
      simpa [quadForm, ha_eq] using hp
    have hpb : 0 ≤ (inner ℂ (inclPow Hs P.dom n b) (derPow Hs P.dom P.op n b) : ℂ).re :=
      derPow_quadForm_nonneg Hs P.op P.pos n b
    nlinarith [mul_nonneg hpa hpb]
  have h1 : 0 ≤ ‖mkSectorFormDom P (n + 1) ((FormDom.toDom a) ⊗ₜ[ℂ] b)‖ := norm_nonneg _
  have h2 : 0 ≤ ‖a‖ * ‖mkSectorFormDom P n b‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  nlinarith

/-- **Sector form-domain inclusion**: `(formDomain P)^{⊗n}` inside `fockSector Hs n` lies in
`formDomain (sectorPosSymOp P n)`. -/
theorem fockSectorDom_formDomain_le {Hs : IPSpace} [CompleteSpace Hs.carrier]
    (P : PosSymOp Hs.carrier) :
    ∀ n : ℕ, fockSectorDom Hs (formDomain P) n ≤ formDomain (sectorPosSymOp P n) := by
  intro n
  rintro _ ⟨z, ⟨s, rfl⟩, rfl⟩
  change sectorEmb Hs n (inclPow Hs (formDomain P) n s) ∈ formDomain (sectorPosSymOp P n)
  induction n with
  | zero =>
      refine dom_le_formDomain (sectorPosSymOp P 0) ?_
      exact ⟨inclPow Hs P.dom 0 s, ⟨s, rfl⟩, rfl⟩
  | succ n ih =>
      induction s using TensorProduct.induction_on with
      | zero =>
          simp only [map_zero]
          exact Submodule.zero_mem _
      | add x y hx hy =>
          simp only [map_add]
          exact Submodule.add_mem _ hx hy
      | tmul a₀ b₀ =>
          obtain ⟨a, haCau, haTend⟩ := exists_seq_formDom P a₀.2
          obtain ⟨u, huCau, huTend⟩ := exists_seq_formDom (sectorPosSymOp P n) (ih b₀)
          have hmem : ∀ m : ℕ, ∃ b : ((domSpace Hs P.dom).pow n).carrier,
              mkSectorFormDom P n b = u m := by
            intro m
            obtain ⟨z, ⟨b, rfl⟩, hzu⟩ := (u m).2
            refine ⟨b, ?_⟩
            apply FormDom.toDom_injective
            apply Subtype.ext
            exact hzu
          choose b hb using hmem
          let w : ℕ → FormDom (sectorPosSymOp P (n + 1)) := fun m =>
            mkSectorFormDom P (n + 1) ((FormDom.toDom (a m)) ⊗ₜ[ℂ] (b m))
          have hwCau : CauchySeq w := by
            rw [Metric.cauchySeq_iff]
            intro ε hε
            obtain ⟨Ca, hCa_pos, hCa⟩ := exists_norm_le_of_cauchySeq haCau
            obtain ⟨Cu, hCu_pos, hCu⟩ := exists_norm_le_of_cauchySeq huCau
            obtain ⟨Na, hNa⟩ :=
              Metric.cauchySeq_iff.mp haCau (ε / (2 * Cu)) (div_pos hε (mul_pos two_pos hCu_pos))
            obtain ⟨Nu, hNu⟩ :=
              Metric.cauchySeq_iff.mp huCau (ε / (2 * Ca)) (div_pos hε (mul_pos two_pos hCa_pos))
            refine ⟨max Na Nu, fun p hp q hq => ?_⟩
            have hdiff : w p - w q
                = mkSectorFormDom P (n + 1) ((FormDom.toDom (a p - a q)) ⊗ₜ[ℂ] (b p))
                  + mkSectorFormDom P (n + 1) ((FormDom.toDom (a q)) ⊗ₜ[ℂ] (b p - b q)) := by
              have htm : (FormDom.toDom (a p)) ⊗ₜ[ℂ] (b p) - (FormDom.toDom (a q)) ⊗ₜ[ℂ] (b q)
                  = (FormDom.toDom (a p - a q)) ⊗ₜ[ℂ] (b p)
                    + (FormDom.toDom (a q)) ⊗ₜ[ℂ] (b p - b q) := by
                have had : FormDom.toDom (a p - a q) = FormDom.toDom (a p) - FormDom.toDom (a q) :=
                  rfl
                rw [had, TensorProduct.sub_tmul, TensorProduct.tmul_sub]
                abel
              calc w p - w q
                  = mkSectorFormDom P (n + 1)
                      ((FormDom.toDom (a p)) ⊗ₜ[ℂ] (b p) - (FormDom.toDom (a q)) ⊗ₜ[ℂ] (b q)) := by
                    rw [map_sub]
                _ = mkSectorFormDom P (n + 1) ((FormDom.toDom (a p - a q)) ⊗ₜ[ℂ] (b p)
                      + (FormDom.toDom (a q)) ⊗ₜ[ℂ] (b p - b q)) := by rw [htm]
                _ = _ := map_add _ _ _
            have h1 : ‖mkSectorFormDom P (n + 1) ((FormDom.toDom (a p - a q)) ⊗ₜ[ℂ] (b p))‖
                ≤ ‖a p - a q‖ * ‖u p‖ := by
              have hle := norm_mkSectorFormDom_tmul_le P n (a p - a q) (b p)
              rwa [hb p] at hle
            have h2 : ‖mkSectorFormDom P (n + 1) ((FormDom.toDom (a q)) ⊗ₜ[ℂ] (b p - b q))‖
                ≤ ‖a q‖ * ‖u p - u q‖ := by
              have hle := norm_mkSectorFormDom_tmul_le P n (a q) (b p - b q)
              rwa [map_sub, hb p, hb q] at hle
            have hapq : ‖a p - a q‖ < ε / (2 * Cu) := by
              simpa [dist_eq_norm] using hNa p (le_trans (le_max_left _ _) hp)
                q (le_trans (le_max_left _ _) hq)
            have hupq : ‖u p - u q‖ < ε / (2 * Ca) := by
              simpa [dist_eq_norm] using hNu p (le_trans (le_max_right _ _) hp)
                q (le_trans (le_max_right _ _) hq)
            have hb1 : ‖a p - a q‖ * ‖u p‖ < ε / 2 := by
              calc ‖a p - a q‖ * ‖u p‖
                  ≤ ‖a p - a q‖ * Cu := mul_le_mul_of_nonneg_left (hCu p) (norm_nonneg _)
                _ < (ε / (2 * Cu)) * Cu := mul_lt_mul_of_pos_right hapq hCu_pos
                _ = ε / 2 := by field_simp
            have hb2 : ‖a q‖ * ‖u p - u q‖ < ε / 2 := by
              calc ‖a q‖ * ‖u p - u q‖
                  ≤ Ca * ‖u p - u q‖ := mul_le_mul_of_nonneg_right (hCa q) (norm_nonneg _)
                _ < Ca * (ε / (2 * Ca)) := mul_lt_mul_of_pos_left hupq hCa_pos
                _ = ε / 2 := by field_simp
            rw [dist_eq_norm, hdiff]
            calc ‖mkSectorFormDom P (n + 1) ((FormDom.toDom (a p - a q)) ⊗ₜ[ℂ] (b p))
                    + mkSectorFormDom P (n + 1) ((FormDom.toDom (a q)) ⊗ₜ[ℂ] (b p - b q))‖
                ≤ ‖mkSectorFormDom P (n + 1) ((FormDom.toDom (a p - a q)) ⊗ₜ[ℂ] (b p))‖
                    + ‖mkSectorFormDom P (n + 1) ((FormDom.toDom (a q)) ⊗ₜ[ℂ] (b p - b q))‖ :=
                  norm_add_le _ _
              _ ≤ ‖a p - a q‖ * ‖u p‖ + ‖a q‖ * ‖u p - u q‖ := add_le_add h1 h2
              _ < ε / 2 + ε / 2 := add_lt_add hb1 hb2
              _ = ε := by ring
          -- ambient convergence
          have hb_tend : Tendsto (fun m => inclPow Hs P.dom n (b m)) atTop
              (𝓝 (inclPow Hs (formDomain P) n b₀)) := by
            refine tendsto_of_isometry_tendsto (sectorEmb Hs n) ?_
            have heq : (fun m => sectorEmb Hs n (inclPow Hs P.dom n (b m)))
                = fun m => FormDom.toAmbient (u m) := by
              funext m
              rw [← hb m]
              rfl
            rw [heq]
            exact huTend
          have hten_tend : Tendsto
              (fun m => (FormDom.toAmbient (a m)) ⊗ₜ[ℂ] inclPow Hs P.dom n (b m)) atTop
              (𝓝 (a₀.1 ⊗ₜ[ℂ] inclPow Hs (formDomain P) n b₀)) := by
            rw [Metric.tendsto_atTop]
            intro ε hε
            obtain ⟨Cb, hCb_pos, hCb⟩ := exists_norm_le_of_cauchySeq hb_tend.cauchySeq
            set Ca₀ : ℝ := ‖a₀.1‖ + 1 with hCa₀
            have hCa₀_pos : 0 < Ca₀ := by rw [hCa₀]; positivity
            obtain ⟨Na, hNa⟩ :=
              Metric.tendsto_atTop.mp haTend (ε / (2 * Cb)) (div_pos hε (mul_pos two_pos hCb_pos))
            obtain ⟨Nb, hNb⟩ :=
              Metric.tendsto_atTop.mp hb_tend (ε / (2 * Ca₀)) (div_pos hε (mul_pos two_pos hCa₀_pos))
            refine ⟨max Na Nb, fun m hm => ?_⟩
            have ha_m : ‖FormDom.toAmbient (a m) - a₀.1‖ < ε / (2 * Cb) := by
              simpa [dist_eq_norm] using hNa m (le_trans (le_max_left _ _) hm)
            have hb_m : ‖inclPow Hs P.dom n (b m) - inclPow Hs (formDomain P) n b₀‖
                < ε / (2 * Ca₀) := by
              simpa [dist_eq_norm] using hNb m (le_trans (le_max_right _ _) hm)
            have h1 : ‖FormDom.toAmbient (a m) - a₀.1‖
                * ‖inclPow Hs P.dom n (b m)‖ < ε / 2 := by
              calc ‖FormDom.toAmbient (a m) - a₀.1‖ * ‖inclPow Hs P.dom n (b m)‖
                  ≤ ‖FormDom.toAmbient (a m) - a₀.1‖ * Cb :=
                    mul_le_mul_of_nonneg_left (hCb m) (norm_nonneg _)
                _ < (ε / (2 * Cb)) * Cb := mul_lt_mul_of_pos_right ha_m hCb_pos
                _ = ε / 2 := by field_simp
            have h2 : ‖a₀.1‖
                * ‖inclPow Hs P.dom n (b m) - inclPow Hs (formDomain P) n b₀‖ < ε / 2 := by
              calc ‖a₀.1‖
                    * ‖inclPow Hs P.dom n (b m) - inclPow Hs (formDomain P) n b₀‖
                  ≤ Ca₀ * ‖inclPow Hs P.dom n (b m) - inclPow Hs (formDomain P) n b₀‖ :=
                    mul_le_mul_of_nonneg_right (by rw [hCa₀]; linarith) (norm_nonneg _)
                _ < Ca₀ * (ε / (2 * Ca₀)) := mul_lt_mul_of_pos_left hb_m hCa₀_pos
                _ = ε / 2 := by field_simp
            rw [dist_eq_norm]
            have hnorm := norm_tmul_sub_le (FormDom.toAmbient (a m)) a₀.1
              (inclPow Hs P.dom n (b m)) (inclPow Hs (formDomain P) n b₀)
            calc ‖FormDom.toAmbient (a m) ⊗ₜ[ℂ] inclPow Hs P.dom n (b m)
                    - a₀.1 ⊗ₜ[ℂ] inclPow Hs (formDomain P) n b₀‖
                ≤ ‖FormDom.toAmbient (a m) - a₀.1‖ * ‖inclPow Hs P.dom n (b m)‖
                    + ‖a₀.1‖
                        * ‖inclPow Hs P.dom n (b m) - inclPow Hs (formDomain P) n b₀‖ := by
                  simpa using hnorm
              _ < ε / 2 + ε / 2 := add_lt_add h1 h2
              _ = ε := by ring
          have hwTend : Tendsto (fun m => FormDom.toAmbient (w m)) atTop
              (𝓝 (sectorEmb Hs (n + 1) (inclPow Hs (formDomain P) (n + 1) (a₀ ⊗ₜ[ℂ] b₀)))) := by
            have hc := ((sectorEmb Hs (n + 1)).continuous.tendsto _).comp hten_tend
            change Tendsto (fun m => sectorEmb Hs (n + 1)
                (FormDom.toAmbient (a m) ⊗ₜ[ℂ] inclPow Hs P.dom n (b m))) atTop
              (𝓝 (sectorEmb Hs (n + 1) (a₀.1 ⊗ₜ[ℂ] inclPow Hs (formDomain P) n b₀))) at hc
            have hlhs : (fun m => sectorEmb Hs (n + 1)
                (FormDom.toAmbient (a m) ⊗ₜ[ℂ] inclPow Hs P.dom n (b m)))
                = fun m => FormDom.toAmbient (w m) := by
              funext m
              change _ = sectorEmb Hs (n + 1)
                (inclPow Hs P.dom (n + 1) ((FormDom.toDom (a m)) ⊗ₜ[ℂ] (b m)))
              rw [inclPow_tmul]
              rfl
            rw [hlhs] at hc
            simpa [inclPow_tmul] using hc
          exact mem_formDomain_of_cauchy (sectorPosSymOp P (n + 1)) hwCau hwTend

/-- Isometric single-sector embedding `fockSector Hs n →L[ℂ] FockH Hs`. -/
def singleCLM (Hs : IPSpace) (n : ℕ) : fockSector Hs n →L[ℂ] FockH Hs :=
  LinearMap.mkContinuous
    { toFun := fun v => lp.single 2 n v
      map_add' := fun a b => lp.single_add 2 n a b
      map_smul' := fun c a => lp.single_smul 2 n c a }
    1 (fun x => by
      change ‖lp.single (E := fun k => fockSector Hs k) 2 n x‖ ≤ 1 * ‖x‖
      rw [one_mul, lp.norm_single (by norm_num)])

@[simp] theorem singleCLM_apply (Hs : IPSpace) (n : ℕ) (v : fockSector Hs n) :
    singleCLM Hs n v = lp.single 2 n v := rfl

private def singleFormDom {Hs : IPSpace} (P : PosSymOp Hs.carrier) (n : ℕ)
    (u : FormDom (sectorPosSymOp P n)) : FormDom (dGammaPosSymOp P) :=
  ⟨lp.single 2 n (FormDom.toAmbient u), single_mem_dsCore n (FormDom.toDom u)⟩

private theorem norm_singleFormDom_sub {Hs : IPSpace} (P : PosSymOp Hs.carrier) (n : ℕ)
    (u v : FormDom (sectorPosSymOp P n)) :
    ‖singleFormDom P n u - singleFormDom P n v‖ = ‖u - v‖ := by
  have hsq : ‖singleFormDom P n u - singleFormDom P n v‖ ^ 2 = ‖u - v‖ ^ 2 := by
    rw [FormDom.norm_sq_eq, FormDom.norm_sq_eq]
    have hdiff : FormDom.toDom (singleFormDom P n u - singleFormDom P n v)
        = ⟨lp.single 2 n ((FormDom.toAmbient (u - v) : fockSector Hs n)),
            single_mem_dsCore n (FormDom.toDom (u - v))⟩ := by
      apply Subtype.ext
      change lp.single 2 n (FormDom.toAmbient u) - lp.single 2 n (FormDom.toAmbient v)
        = lp.single 2 n (FormDom.toAmbient u - FormDom.toAmbient v)
      exact (map_sub (singleCLM Hs n) (FormDom.toAmbient u) (FormDom.toAmbient v)).symm
    have h1 : ‖FormDom.toAmbient (singleFormDom P n u - singleFormDom P n v)‖
        = ‖FormDom.toAmbient (u - v)‖ := by
      change ‖((FormDom.toDom (singleFormDom P n u - singleFormDom P n v) :
          (dGammaPosSymOp P).dom) : FockH Hs)‖ = _
      rw [hdiff, lp.norm_single (by norm_num)]
    have h3 : (inner ℂ (FormDom.toAmbient (singleFormDom P n u - singleFormDom P n v))
          ((dGammaPosSymOp P).op (FormDom.toDom (singleFormDom P n u - singleFormDom P n v))) : ℂ)
        = inner ℂ (FormDom.toAmbient (u - v)) ((sectorPosSymOp P n).op (FormDom.toDom (u - v))) := by
      rw [FormDom.toAmbient_eq, hdiff]
      change (inner ℂ (lp.single 2 n (FormDom.toAmbient (u - v)))
          ((dGammaPosSymOp P).op ⟨lp.single 2 n (FormDom.toAmbient (u - v)),
            single_mem_dsCore n (FormDom.toDom (u - v))⟩) : ℂ) = _
      rw [show (dGammaPosSymOp P).op ⟨lp.single 2 n (FormDom.toAmbient (u - v)),
          single_mem_dsCore n (FormDom.toDom (u - v))⟩
          = lp.single 2 n ((sectorPosSymOp P n).op (FormDom.toDom (u - v)))
        from dsOp_single _ n (FormDom.toDom (u - v))]
      rw [lp.inner_eq_tsum]
      refine (tsum_eq_single n ?_).trans ?_
      · intro k hk
        simp [lp.single_apply, hk]
      · simp [lp.single_apply, FormDom.toAmbient_eq]
    rw [h1, h3]
  have h1 : 0 ≤ ‖singleFormDom P n u - singleFormDom P n v‖ := norm_nonneg _
  have h2 : 0 ≤ ‖u - v‖ := norm_nonneg _
  nlinarith

/-- Embedding a form-domain element of sector `n` into `FockH Hs` lands in `formDomain (dGammaPosSymOp P)`. -/
theorem single_mem_formDomain_dGamma {Hs : IPSpace} [CompleteSpace Hs.carrier]
    (P : PosSymOp Hs.carrier) (n : ℕ) {v : fockSector Hs n}
    (hv : v ∈ formDomain (sectorPosSymOp P n)) :
    lp.single 2 n v ∈ formDomain (dGammaPosSymOp P) := by
  obtain ⟨u, huCau, huTend⟩ := exists_seq_formDom (sectorPosSymOp P n) hv
  have hsCau : CauchySeq (fun m => singleFormDom P n (u m)) := by
    rw [Metric.cauchySeq_iff] at huCau ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := huCau ε hε
    refine ⟨N, fun p hp q hq => ?_⟩
    rw [dist_eq_norm, norm_singleFormDom_sub]
    simpa [dist_eq_norm] using hN p hp q hq
  have hsTend : Tendsto (fun m => FormDom.toAmbient (singleFormDom P n (u m))) atTop
      (𝓝 (lp.single 2 n v)) := by
    have hc := ((singleCLM Hs n).continuous.tendsto v).comp huTend
    simpa [Function.comp_def, singleFormDom] using hc
  exact mem_formDomain_of_cauchy (dGammaPosSymOp P) hsCau hsTend

private theorem coe_lp_sum {ι : Type*} {G : ι → Type*}
    [∀ i, NormedAddCommGroup (G i)] [∀ i, InnerProductSpace ℂ (G i)]
    (s : Finset ι) (f : ι → lp G 2) (j : ι) :
    ((∑ i ∈ s, f i : lp G 2) : ∀ k, G k) j = ∑ i ∈ s, ((f i : lp G 2) : ∀ k, G k) j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, lp.coeFn_add, Pi.add_apply, ih]

theorem dsCore_eq_sum_single {ι : Type*} [DecidableEq ι] {G : ι → Type*}
    [∀ i, NormedAddCommGroup (G i)] [∀ i, InnerProductSpace ℂ (G i)]
    {D : ∀ i, Submodule ℂ (G i)} (x : dsCore D) :
    (x : lp G 2) = ∑ i ∈ supportFinset x, lp.single 2 i ((x : lp G 2) i) := by
  refine lp.ext (funext fun j => ?_)
  rw [coe_lp_sum]
  have hsum : ∑ i ∈ supportFinset x, (lp.single 2 i ((x : lp G 2) i) : ∀ k, G k) j
      = ((x : lp G 2) : ∀ k, G k) j := by
    by_cases hj : j ∈ supportFinset x
    · rw [Finset.sum_eq_single j]
      · simp [lp.single_apply]
      · intro i _ hij
        simp [lp.single_apply, Ne.symm hij]
      · intro hnot; exact absurd hj hnot
    · have h0 : ((x : lp G 2) : ∀ k, G k) j = 0 := coe_eq_zero_of_notMem_supportFinset hj
      rw [h0]
      refine Finset.sum_eq_zero fun i hi => ?_
      have hij : i ≠ j := fun h => hj (h ▸ hi)
      simp [lp.single_apply, hij]
  exact hsum.symm

/-- The finite-particle domain of `dΓ(h_F)` on `FockH Hs`. -/
def dGammaFDom {Hs : IPSpace} [CompleteSpace Hs.carrier]
    (P : PosSymOp Hs.carrier) : Submodule ℂ (FockH Hs) :=
  dsCore (fun n : ℕ => fockSectorDom Hs (friedrichsDomain P) n)

/-- `dΓ(h_F)` on `dGammaFDom P`. -/
def dGammaFOp {Hs : IPSpace} [CompleteSpace Hs.carrier]
    (P : PosSymOp Hs.carrier) (hdense : Dense (P.dom : Set Hs.carrier)) :
    dGammaFDom P →ₗ[ℂ] FockH Hs :=
  dsOp (fun n : ℕ => fockSectorOp Hs (friedrichsDomain P) (friedrichsOp P hdense) n)

theorem dGammaFDom_le_formDomain {Hs : IPSpace} [CompleteSpace Hs.carrier]
    (P : PosSymOp Hs.carrier) :
    dGammaFDom P ≤ formDomain (dGammaPosSymOp P) := by
  intro x hx
  set x' : dGammaFDom P := ⟨x, hx⟩
  change (x' : FockH Hs) ∈ formDomain (dGammaPosSymOp P)
  rw [dsCore_eq_sum_single x']
  refine Submodule.sum_mem _ fun n _ => ?_
  have hmem : ((x' : FockH Hs) n) ∈ formDomain (sectorPosSymOp P n) :=
    fockSectorDom_formDomain_le P n
      (fockSectorDom_mono Hs (friedrichsDomain_le_formDomain P) n (x'.2.2 n))
  exact single_mem_formDomain_dGamma P n hmem

/-! ## Section 4 — Conservation on `FockH`: `(dΓ(h))_F = clExt (dΓ(h_F))` -/

theorem dense_dGammaFDom {Hs : IPSpace} [CompleteSpace Hs.carrier]
    (P : PosSymOp Hs.carrier) (hdense : Dense (P.dom : Set Hs.carrier)) :
    Dense (dGammaFDom P : Set (FockH Hs)) := by
  have hdom : Dense ((friedrichsDomain P : Submodule ℂ Hs.carrier) : Set Hs.carrier) :=
    dense_domain_of_isSelfAdjointExtension hdense
      (isSelfAdjointExtension_of_positive (friedrichsOp_isPositiveSelfAdjointExtension P hdense))
  exact dsCore_dense (fun n => dense_fockSectorDom Hs (friedrichsDomain P) hdom n)

theorem dGammaFOp_symmetricOn {Hs : IPSpace} [CompleteSpace Hs.carrier]
    (P : PosSymOp Hs.carrier) (hdense : Dense (P.dom : Set Hs.carrier)) :
    SymmetricOn (dGammaFDom P) (dGammaFOp P hdense) :=
  dsOp_symmetricOn _ (fun n => symmetricOn_fockSectorOp Hs (friedrichsDomain P)
    (friedrichsOp P hdense) (friedrichsOp_symmetricOn P hdense) n)

theorem dGammaFOp_extends_dGammaPosSymOp {Hs : IPSpace} [CompleteSpace Hs.carrier]
    (P : PosSymOp Hs.carrier) (hdense : Dense (P.dom : Set Hs.carrier)) :
    ∀ x : (dGammaPosSymOp P).dom,
      ∃ h : (x : FockH Hs) ∈ dGammaFDom P,
        dGammaFOp P hdense ⟨(x : FockH Hs), h⟩ = (dGammaPosSymOp P).op x := by
  have hdom : P.dom ≤ friedrichsDomain P := fun x hx =>
    (friedrichsOp_isPositiveSelfAdjointExtension P hdense).1 ⟨x, hx⟩ |>.choose
  have hext : ∀ y : P.dom,
      friedrichsOp P hdense (Submodule.inclusion hdom y) = P.op y := fun y =>
    (friedrichsOp_isPositiveSelfAdjointExtension P hdense).1 y |>.choose_spec
  intro x
  have hxF : (x : FockH Hs) ∈ dGammaFDom P :=
    ⟨x.2.1, fun n => fockSectorDom_mono Hs hdom n (x.2.2 n)⟩
  refine ⟨hxF, ?_⟩
  refine lp.ext (funext fun n => ?_)
  exact fockSectorOp_extends Hs hdom hext n ⟨((x : FockH Hs) n), x.2.2 n⟩

/-- **`dΓ(h_F)` is essentially self-adjoint on `dGammaFDom P`**, with no one-particle ESA
hypothesis, by Stone's theorem + `ChapterFlowDGammaEsa` + `ChapterDirectSumEsa`. -/
theorem dGammaFOp_esa {Hs : IPSpace} [CompleteSpace Hs.carrier]
    (P : PosSymOp Hs.carrier) (hdense : Dense (P.dom : Set Hs.carrier)) :
    EssentiallySelfAdjointOn (dGammaFDom P) (dGammaFOp P hdense) :=
  dsOp_essentiallySelfAdjointOn _ fun n =>
    essentiallySelfAdjointOn_fockSectorDom_selfAdjoint (friedrichsUSA P hdense) n

/-- **`(dΓ(h))_F` extends `dΓ(h_F)`**: by `friedrichs_canonical`, every vector of `dGammaFDom P`
lies in `friedrichsDomain (dGammaPosSymOp P)` and agrees with `dGammaFOp P hdense`. -/
theorem friedrichsOp_dGamma_extends_dGammaFOp {Hs : IPSpace} [CompleteSpace Hs.carrier]
    (P : PosSymOp Hs.carrier) (hdense : Dense (P.dom : Set Hs.carrier)) :
    IsSelfAdjointExtension (dGammaFOp P hdense)
      (friedrichsOp (dGammaPosSymOp P) (dense_dGammaDom P hdense)) := by
  have hpsa := friedrichsOp_isPositiveSelfAdjointExtension (dGammaPosSymOp P)
    (dense_dGammaDom P hdense)
  refine ⟨?_, hpsa.2.1, hpsa.2.2.2⟩
  intro x
  obtain ⟨hmem, hval⟩ := friedrichs_canonical (dGammaPosSymOp P) (dense_dGammaDom P hdense)
    (dGammaFOp P hdense) (dGammaFOp_extends_dGammaPosSymOp P hdense)
    (dGammaFOp_symmetricOn P hdense) (dGammaFDom_le_formDomain P) (x : FockH Hs) x.2
  exact ⟨hmem, hval⟩

/-- **Headline Theorem 1 (Friedrichs conservation on `FockH`)**:
second quantization `h ↦ dΓ(h)` conserves the Friedrichs extension — `(dΓ(h))_F` has the exact
same domain and values as the closure of `dΓ(h_F)` on `dGammaFDom P`, with no boundedness and no
one-particle ESA hypothesis. -/
theorem dGamma_friedrichs_eq_closure {Hs : IPSpace} [CompleteSpace Hs.carrier]
    (P : PosSymOp Hs.carrier) (hdense : Dense (P.dom : Set Hs.carrier)) :
    friedrichsDomain (dGammaPosSymOp P) = clDom (dGammaFOp P hdense) ∧
      ∀ (x : FockH Hs) (hx : x ∈ friedrichsDomain (dGammaPosSymOp P))
        (hx' : x ∈ clDom (dGammaFOp P hdense)),
        friedrichsOp (dGammaPosSymOp P) (dense_dGammaDom P hdense) ⟨x, hx⟩
          = clExt (dGammaFOp P hdense) (dense_dGammaFDom P hdense)
              (dGammaFOp_symmetricOn P hdense) ⟨x, hx'⟩ :=
  isSelfAdjointExtension_unique_of_esa (dGammaFOp_esa P hdense)
    (friedrichsOp_dGamma_extends_dGammaFOp P hdense)
    ⟨fun v => ⟨coe_mem_clDom (dGammaFOp P hdense) v,
        clExt_extends (dGammaFOp P hdense) (dense_dGammaFDom P hdense)
          (dGammaFOp_symmetricOn P hdense) v⟩,
      clExt_symmetricOn (dGammaFOp P hdense) (dense_dGammaFDom P hdense)
        (dGammaFOp_symmetricOn P hdense),
      clExt_selfAdjointCriterion (dGammaFOp P hdense) (dense_dGammaFDom P hdense)
        (dGammaFOp_symmetricOn P hdense) (dGammaFOp_esa P hdense)⟩

/-! ## Section 5 — Unitary flow conservation on `FockH`: `Γ(e^{-it h_F}) = e^{-it (dΓ(h))_F}` -/

/-- The `n`-fold algebraic tensor power of a one-particle linear isometry. -/
def gammaPowIsometry (Hs : IPSpace) (U : Hs.carrier →L[ℂ] Hs.carrier)
    (hU : ∀ x : Hs.carrier, ‖U x‖ = ‖x‖) :
    ∀ n : ℕ, (Hs.pow n).carrier →ₗᵢ[ℂ] (Hs.pow n).carrier
  | 0 => LinearIsometry.id
  | n + 1 => TensorProduct.mapIsometry ⟨U.toLinearMap, hU⟩ (gammaPowIsometry Hs U hU n)

@[simp] theorem gammaPowIsometry_tmul (Hs : IPSpace) (U : Hs.carrier →L[ℂ] Hs.carrier)
    (hU : ∀ x : Hs.carrier, ‖U x‖ = ‖x‖) (n : ℕ)
    (a : Hs.carrier) (b : (Hs.pow n).carrier) :
    gammaPowIsometry Hs U hU (n + 1) (a ⊗ₜ[ℂ] b) = (U a) ⊗ₜ[ℂ] (gammaPowIsometry Hs U hU n b) :=
  rfl

/-- Extension of `gammaPowIsometry` to the completed `n`-particle sector `fockSector Hs n`. -/
def gammaSectorCLM (Hs : IPSpace) (U : Hs.carrier →L[ℂ] Hs.carrier)
    (hU : ∀ x : Hs.carrier, ‖U x‖ = ‖x‖) (n : ℕ) :
    fockSector Hs n →L[ℂ] fockSector Hs n :=
  (gammaPowIsometry Hs U hU n).toContinuousLinearMap.completion

theorem gammaSectorCLM_coe (Hs : IPSpace) (U : Hs.carrier →L[ℂ] Hs.carrier)
    (hU : ∀ x : Hs.carrier, ‖U x‖ = ‖x‖) (n : ℕ) (y : (Hs.pow n).carrier) :
    gammaSectorCLM Hs U hU n (sectorEmb Hs n y)
      = sectorEmb Hs n (gammaPowIsometry Hs U hU n y) := by
  change (gammaPowIsometry Hs U hU n).toContinuousLinearMap.completion
      (y : UniformSpace.Completion ((Hs.pow n).carrier)) = _
  rw [ContinuousLinearMap.completion_apply_coe]
  rfl

theorem norm_gammaSectorCLM (Hs : IPSpace) (U : Hs.carrier →L[ℂ] Hs.carrier)
    (hU : ∀ x : Hs.carrier, ‖U x‖ = ‖x‖) (n : ℕ) (x : fockSector Hs n) :
    ‖gammaSectorCLM Hs U hU n x‖ = ‖x‖ := by
  refine UniformSpace.Completion.induction_on x
    (isClosed_eq ((gammaSectorCLM Hs U hU n).continuous.norm) continuous_norm) (fun y => ?_)
  change ‖gammaSectorCLM Hs U hU n (sectorEmb Hs n y)‖ = ‖sectorEmb Hs n y‖
  rw [gammaSectorCLM_coe, (sectorEmb Hs n).norm_map, (sectorEmb Hs n).norm_map,
    (gammaPowIsometry Hs U hU n).norm_map]

theorem gammaSectorCLM_one (Hs : IPSpace) (n : ℕ) :
    gammaSectorCLM Hs (1 : Hs.carrier →L[ℂ] Hs.carrier) (fun _ => rfl) n = 1 := by
  have hind : ∀ (m : ℕ) (y : (Hs.pow m).carrier),
      gammaPowIsometry Hs (1 : Hs.carrier →L[ℂ] Hs.carrier) (fun _ => rfl) m y = y := by
    intro m
    induction m with
    | zero => intro y; rfl
    | succ m ih =>
        intro y
        induction y using TensorProduct.induction_on with
        | zero => simp
        | tmul a b =>
            rw [gammaPowIsometry_tmul, ih b]
            rfl
        | add u v hu hv => simp only [map_add, hu, hv]
  ext x
  refine UniformSpace.Completion.induction_on x
    (isClosed_eq (gammaSectorCLM Hs _ _ n).continuous continuous_id) (fun y => ?_)
  change gammaSectorCLM Hs _ _ n (sectorEmb Hs n y) = sectorEmb Hs n y
  rw [gammaSectorCLM_coe, hind n y]

/-- The product flow `Γ(U)` as a bounded linear isometry on the completed tensor Fock space
`FockH Hs`. -/
def gammaFockCompleteCLM (Hs : IPSpace) (U : Hs.carrier →L[ℂ] Hs.carrier)
    (hU : ∀ x : Hs.carrier, ‖U x‖ = ‖x‖) : FockH Hs →L[ℂ] FockH Hs :=
  LinearMap.mkContinuous
    { toFun := fun x => ⟨fun n => gammaSectorCLM Hs U hU n (x n), by
        refine memℓp_gen ?_
        have hx := (lp.memℓp x).summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
        exact hx.congr fun n => by rw [norm_gammaSectorCLM]⟩
      map_add' := fun x y => by refine lp.ext (funext fun n => ?_); simp
      map_smul' := fun c x => by refine lp.ext (funext fun n => ?_); simp }
    1 (fun x => by
      rw [one_mul]
      refine lp.norm_le_of_tsum_le (by norm_num) (norm_nonneg x) ?_
      have hx := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) x
      rw [hx]
      refine le_of_eq (tsum_congr fun n => ?_)
      change ‖gammaSectorCLM Hs U hU n (x n)‖ ^ (2 : ℝ≥0∞).toReal = ‖x n‖ ^ (2 : ℝ≥0∞).toReal
      rw [norm_gammaSectorCLM])

@[simp] theorem gammaFockCompleteCLM_apply (Hs : IPSpace) (U : Hs.carrier →L[ℂ] Hs.carrier)
    (hU : ∀ x : Hs.carrier, ‖U x‖ = ‖x‖) (x : FockH Hs) (n : ℕ) :
    gammaFockCompleteCLM Hs U hU x n = gammaSectorCLM Hs U hU n (x n) := rfl

theorem gammaFockCompleteCLM_one (Hs : IPSpace) :
    gammaFockCompleteCLM Hs (1 : Hs.carrier →L[ℂ] Hs.carrier) (fun _ => rfl) = 1 := by
  refine ContinuousLinearMap.ext fun x => lp.ext (funext fun n => ?_)
  rw [gammaFockCompleteCLM_apply, gammaSectorCLM_one]
  simp

theorem gammaFockCompleteCLM_single (Hs : IPSpace) (U : Hs.carrier →L[ℂ] Hs.carrier)
    (hU : ∀ x : Hs.carrier, ‖U x‖ = ‖x‖) (n : ℕ) (v : fockSector Hs n) :
    gammaFockCompleteCLM Hs U hU (lp.single (E := fun k => fockSector Hs k) 2 n v)
      = lp.single (E := fun k => fockSector Hs k) 2 n (gammaSectorCLM Hs U hU n v) := by
  refine lp.ext (funext fun k => ?_)
  rw [gammaFockCompleteCLM_apply, lp.single_apply, lp.single_apply]
  by_cases hk : k = n
  · subst hk; simp
  · simp [hk]

theorem gammaPowIsometry_inclPow_tpow {Hs : IPSpace} [CompleteSpace Hs.carrier]
    (T : UnboundedSelfAdjoint Hs.carrier) (t : ℝ) :
    ∀ (n : ℕ) (z : ((domSpace Hs T.domain).pow n).carrier),
      gammaPowIsometry Hs (T.stoneU t) (T.norm_stoneU_apply t) n (inclPow Hs T.domain n z)
        = inclPow Hs T.domain n (OneParticleFlow.tpow (ofSelfAdjoint T) t n z)
  | 0, z => rfl
  | n + 1, z => by
      induction z using TensorProduct.induction_on with
      | zero => simp
      | tmul a b =>
          rw [inclPow_tmul, gammaPowIsometry_tmul, OneParticleFlow.tpow_tmul, inclPow_tmul,
            gammaPowIsometry_inclPow_tpow T t n b]
          rfl
      | add x y hx hy => simp only [map_add, hx, hy]

theorem gammaSectorCLM_fockOrbit {Hs : IPSpace} [CompleteSpace Hs.carrier]
    (T : UnboundedSelfAdjoint Hs.carrier) (t : ℝ) (n : ℕ)
    (z : ((domSpace Hs T.domain).pow n).carrier) :
    gammaSectorCLM Hs (T.stoneU t) (T.norm_stoneU_apply t) n
        (sectorEmb Hs n (inclPow Hs T.domain n z))
      = ((OneParticleFlow.fockOrbit (ofSelfAdjoint T) n z t : fockSectorDom Hs T.domain n) :
          fockSector Hs n) := by
  rw [gammaSectorCLM_coe, gammaPowIsometry_inclPow_tpow]
  rfl

/-- The bundled unbounded self-adjoint operator for the outer Friedrichs extension `(dΓ(h))_F` on
`FockH Hs`. -/
def outerFriedrichsUSA {Hs : IPSpace} [CompleteSpace Hs.carrier]
    (P : PosSymOp Hs.carrier) (hdense : Dense (P.dom : Set Hs.carrier)) :
    UnboundedSelfAdjoint (FockH Hs) :=
  unboundedSelfAdjointOf (dense_dGammaDom P hdense)
    (isSelfAdjointExtension_of_positive
      (friedrichsOp_isPositiveSelfAdjointExtension (dGammaPosSymOp P) (dense_dGammaDom P hdense)))

/-- **Headline Theorem 2 (Unitary flow conservation on `FockH`)**:
the second-quantized Stone flow of the one-particle Friedrichs extension equals the Stone flow of
the outer Friedrichs extension: `Γ(e^{-it h_F}) = e^{-it (dΓ(h))_F}`. -/
theorem gammaFock_stoneU_eq_friedrichs_stoneU {Hs : IPSpace} [CompleteSpace Hs.carrier]
    (P : PosSymOp Hs.carrier) (hdense : Dense (P.dom : Set Hs.carrier)) (t : ℝ) :
    gammaFockCompleteCLM Hs ((friedrichsUSA P hdense).stoneU t)
        ((friedrichsUSA P hdense).norm_stoneU_apply t)
      = (outerFriedrichsUSA P hdense).stoneU t := by
  refine eq_stoneU_of_dense_core (T := outerFriedrichsUSA P hdense)
    (U := fun r => gammaFockCompleteCLM Hs ((friedrichsUSA P hdense).stoneU r)
      ((friedrichsUSA P hdense).norm_stoneU_apply r))
    (dense_dGammaFDom P hdense) ?_ ?_ t
  · simp only [(friedrichsUSA P hdense).stoneU_zero, gammaFockCompleteCLM_one]
  · intro x s
    let S : Finset ℕ := supportFinset x
    have hx_sum : (x : FockH Hs) = ∑ n ∈ S, lp.single 2 n ((x : FockH Hs) n) :=
      dsCore_eq_sum_single x
    have hcurve : (fun r : ℝ =>
        gammaFockCompleteCLM Hs ((friedrichsUSA P hdense).stoneU r)
          ((friedrichsUSA P hdense).norm_stoneU_apply r) (x : FockH Hs))
        = fun r : ℝ => ∑ n ∈ S, singleCLM Hs n
            (gammaSectorCLM Hs ((friedrichsUSA P hdense).stoneU r)
              ((friedrichsUSA P hdense).norm_stoneU_apply r) n ((x : FockH Hs) n)) := by
      funext r
      conv_lhs => rw [hx_sum, map_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      exact gammaFockCompleteCLM_single Hs _ _ n ((x : FockH Hs) n)
    have hz_ex : ∀ n : ℕ, ∃ z : ((domSpace Hs (friedrichsUSA P hdense).domain).pow n).carrier,
        ((x : FockH Hs) n) = sectorEmb Hs n (inclPow Hs (friedrichsUSA P hdense).domain n z) := by
      intro n
      obtain ⟨y, ⟨z, hz0⟩, hy⟩ := x.2.2 n
      refine ⟨z, ?_⟩
      change _ = (sectorEmb Hs n).toLinearMap (inclPow Hs (friedrichsUSA P hdense).domain n z)
      rw [← hy, ← hz0]
      rfl
    choose z hz using hz_ex
    let yF : dGammaFDom P := ⟨gammaFockCompleteCLM Hs ((friedrichsUSA P hdense).stoneU s)
      ((friedrichsUSA P hdense).norm_stoneU_apply s) (x : FockH Hs), by
      constructor
      · refine Set.Finite.subset x.2.1 (fun n hn => ?_)
        simp only [Set.mem_setOf_eq, gammaFockCompleteCLM_apply] at hn ⊢
        intro h0
        exact hn (by rw [h0, map_zero])
      · intro n
        rw [gammaFockCompleteCLM_apply, hz n, gammaSectorCLM_fockOrbit]
        exact (OneParticleFlow.fockOrbit (ofSelfAdjoint (friedrichsUSA P hdense)) n (z n) s).2⟩
    have hs_mem : (yF : FockH Hs) ∈ (outerFriedrichsUSA P hdense).domain :=
      (friedrichsOp_dGamma_extends_dGammaFOp P hdense).1 yF |>.choose
    have hy_op : (outerFriedrichsUSA P hdense).op ⟨(yF : FockH Hs), hs_mem⟩
        = dGammaFOp P hdense yF :=
      (friedrichsOp_dGamma_extends_dGammaFOp P hdense).1 yF |>.choose_spec
    refine ⟨hs_mem, ?_⟩
    rw [hcurve]
    have hterm : ∀ n ∈ S, HasDerivAt
        (fun r : ℝ => singleCLM Hs n
          (gammaSectorCLM Hs ((friedrichsUSA P hdense).stoneU r)
            ((friedrichsUSA P hdense).norm_stoneU_apply r) n ((x : FockH Hs) n)))
        ((-Complex.I) • lp.single (E := fun k => fockSector Hs k) 2 n
          (fockSectorOp Hs (friedrichsDomain P) (friedrichsOp P hdense) n
            ⟨(yF : FockH Hs) n, yF.2.2 n⟩)) s := by
      intro n _
      have heq_f : (fun r : ℝ => gammaSectorCLM Hs ((friedrichsUSA P hdense).stoneU r)
            ((friedrichsUSA P hdense).norm_stoneU_apply r) n ((x : FockH Hs) n))
          = fun r : ℝ => ((OneParticleFlow.fockOrbit (ofSelfAdjoint (friedrichsUSA P hdense))
              n (z n) r : fockSectorDom Hs (friedrichsUSA P hdense).domain n) :
              fockSector Hs n) := by
        funext r
        rw [hz n]
        exact gammaSectorCLM_fockOrbit (friedrichsUSA P hdense) r n (z n)
      have hder := OneParticleFlow.hasDerivAt_fockOrbit (ofSelfAdjoint (friedrichsUSA P hdense)) n (z n) s
      rw [← heq_f] at hder
      let Lr : fockSector Hs n →L[ℝ] FockH Hs := (singleCLM Hs n).restrictScalars ℝ
      have hFr : HasFDerivAt (fun a => Lr a) Lr
          (gammaSectorCLM Hs ((friedrichsUSA P hdense).stoneU s)
            ((friedrichsUSA P hdense).norm_stoneU_apply s) n ((x : FockH Hs) n)) :=
        Lr.hasFDerivAt
      have hcomp := HasFDerivAt.comp_hasDerivAt (x := s) (hl := hFr) (hf := hder)
      have hmatch : Lr
            ((-Complex.I) • fockSectorOp Hs (friedrichsUSA P hdense).domain
              (friedrichsUSA P hdense).op n
              (OneParticleFlow.fockOrbit (ofSelfAdjoint (friedrichsUSA P hdense)) n (z n) s))
          = (-Complex.I) • lp.single (E := fun k => fockSector Hs k) 2 n
              (fockSectorOp Hs (friedrichsDomain P) (friedrichsOp P hdense) n
                ⟨(yF : FockH Hs) n, yF.2.2 n⟩) := by
        change singleCLM Hs n _ = _
        rw [map_smul, singleCLM_apply]
        congr 2
        change fockSectorOp Hs (friedrichsDomain P) (friedrichsOp P hdense) n
            (OneParticleFlow.fockOrbit (ofSelfAdjoint (friedrichsUSA P hdense)) n (z n) s) = _
        congr 1
        apply Subtype.ext
        change _ = (gammaFockCompleteCLM Hs ((friedrichsUSA P hdense).stoneU s)
          ((friedrichsUSA P hdense).norm_stoneU_apply s) (x : FockH Hs)) n
        rw [gammaFockCompleteCLM_apply, hz n, gammaSectorCLM_fockOrbit]
      rw [hmatch] at hcomp
      exact hcomp
    have hfun : (∑ n ∈ S, fun r : ℝ => singleCLM Hs n
          (gammaSectorCLM Hs ((friedrichsUSA P hdense).stoneU r)
            ((friedrichsUSA P hdense).norm_stoneU_apply r) n ((x : FockH Hs) n)))
        = fun r : ℝ => ∑ n ∈ S, singleCLM Hs n
            (gammaSectorCLM Hs ((friedrichsUSA P hdense).stoneU r)
              ((friedrichsUSA P hdense).norm_stoneU_apply r) n ((x : FockH Hs) n)) := by
      funext r
      rw [Finset.sum_apply]
    have hsum_deriv : HasDerivAt (fun r : ℝ => ∑ n ∈ S, singleCLM Hs n
          (gammaSectorCLM Hs ((friedrichsUSA P hdense).stoneU r)
            ((friedrichsUSA P hdense).norm_stoneU_apply r) n ((x : FockH Hs) n)))
        (∑ n ∈ S, (-Complex.I) • lp.single (E := fun k => fockSector Hs k) 2 n
          (fockSectorOp Hs (friedrichsDomain P) (friedrichsOp P hdense) n
            ⟨(yF : FockH Hs) n, yF.2.2 n⟩)) s := by
      rw [← hfun]
      exact HasDerivAt.sum hterm
    have hval_eq : (∑ n ∈ S, (-Complex.I) • lp.single 2 n
          (fockSectorOp Hs (friedrichsDomain P) (friedrichsOp P hdense) n
            ⟨(yF : FockH Hs) n, yF.2.2 n⟩))
        = (-Complex.I) • (outerFriedrichsUSA P hdense).op ⟨(yF : FockH Hs), hs_mem⟩ := by
      rw [hy_op, ← Finset.smul_sum]
      congr 1
      refine lp.ext (funext fun k => ?_)
      rw [coe_lp_sum]
      by_cases hk : k ∈ S
      · rw [Finset.sum_eq_single k]
        · rw [lp.single_apply, Pi.single_eq_same]
          rfl
        · intro n _ hnk; simp [lp.single_apply, Ne.symm hnk]
        · intro hnot; exact absurd hk hnot
      · have hx0 : ((x : FockH Hs) k) = 0 := coe_eq_zero_of_notMem_supportFinset hk
        have hy0 : ((yF : FockH Hs) k) = 0 := by
          change gammaSectorCLM Hs _ _ k ((x : FockH Hs) k) = 0
          rw [hx0, map_zero]
        have hzero_dom : (⟨(yF : FockH Hs) k, yF.2.2 k⟩ :
            fockSectorDom Hs (friedrichsDomain P) k) = 0 := Subtype.ext hy0
        have hop0 : (dGammaFOp P hdense yF k) = 0 := by
          change fockSectorOp Hs (friedrichsDomain P) (friedrichsOp P hdense) k
            ⟨(yF : FockH Hs) k, yF.2.2 k⟩ = 0
          rw [hzero_dom, map_zero]
        rw [hop0]
        refine Finset.sum_eq_zero fun n hn => ?_
        have hnk : n ≠ k := fun h => hk (h ▸ hn)
        simp [lp.single_apply, hnk]
    rwa [hval_eq] at hsum_deriv

/-- Corollary: `t ↦ Γ(e^{-it h_F})` is a Stone flow for the Friedrichs extension `(dΓ(h))_F`. -/
theorem gammaFock_isStoneFlow_friedrichs {Hs : IPSpace} [CompleteSpace Hs.carrier]
    (P : PosSymOp Hs.carrier) (hdense : Dense (P.dom : Set Hs.carrier)) :
    IsStoneFlow (outerFriedrichsUSA P hdense)
      (fun t => gammaFockCompleteCLM Hs ((friedrichsUSA P hdense).stoneU t)
        ((friedrichsUSA P hdense).norm_stoneU_apply t)) := by
  have heq : (fun t => gammaFockCompleteCLM Hs ((friedrichsUSA P hdense).stoneU t)
      ((friedrichsUSA P hdense).norm_stoneU_apply t))
      = (outerFriedrichsUSA P hdense).stoneU := by
    funext t
    exact gammaFock_stoneU_eq_friedrichs_stoneU P hdense t
  rw [heq]
  exact isStoneFlow_stoneU _

/-! ## Section 6 — Symmetric (bosonic) Hilbert Fock space `hbosonicFock` -/

/-- Bounded projection `fockSector Hs n →L[ℂ] sector (cbosonicProj Hs n)`. -/
def cbosonicProjCLM (Hs : IPSpace) (n : ℕ) :
    fockSector Hs n →L[ℂ] sector (cbosonicProj Hs n) :=
  LinearMap.mkContinuous
    (LinearMap.codRestrict (sector (cbosonicProj Hs n)) (cbosonicProj Hs n)
      (fun x => ⟨x, rfl⟩))
    1 (fun x => by
      have hP := isReducingProjection_cbosonicProj Hs n
      have hsq : ‖cbosonicProj Hs n x‖ ^ 2 ≤ ‖x‖ * ‖cbosonicProj Hs n x‖ := by
        have h1 : (inner ℂ (cbosonicProj Hs n x) (cbosonicProj Hs n x) : ℂ)
            = inner ℂ x (cbosonicProj Hs n (cbosonicProj Hs n x)) :=
          hP.symm x (cbosonicProj Hs n x)
        rw [hP.idem] at h1
        have h2 : ‖cbosonicProj Hs n x‖ ^ 2 = (inner ℂ x (cbosonicProj Hs n x) : ℂ).re := by
          have hself : ‖cbosonicProj Hs n x‖ ^ 2
              = (inner ℂ (cbosonicProj Hs n x) (cbosonicProj Hs n x) : ℂ).re :=
            (inner_self_eq_norm_sq (𝕜 := ℂ) _).symm
          rw [hself, h1]
        rw [h2]
        exact le_trans (Complex.re_le_norm _) (norm_inner_le_norm _ _)
      change ‖cbosonicProj Hs n x‖ ≤ 1 * ‖x‖
      rcases eq_or_lt_of_le (norm_nonneg (cbosonicProj Hs n x)) with h0 | hpos
      · rw [← h0]; positivity
      · nlinarith)

@[simp] theorem cbosonicProjCLM_coe (Hs : IPSpace) (n : ℕ) (x : fockSector Hs n) :
    ((cbosonicProjCLM Hs n x : sector (cbosonicProj Hs n)) : fockSector Hs n)
      = cbosonicProj Hs n x := rfl

/-- The `n`-particle bosonic sector operator as a `PosSymOp`. -/
def cbosonicSectorPosSymOp {Hs : IPSpace} (P : PosSymOp Hs.carrier) (n : ℕ) :
    PosSymOp (sector (cbosonicProj Hs n)) where
  dom := redDom (cbosonicProj Hs n) (fockSectorDom Hs P.dom n)
  op := cbosonicSectorOp Hs P.dom P.op n
  sym := symmetricOn_cbosonic P.op P.sym n
  pos := fun x => by
    have h := fockSectorOp_quadForm_nonneg Hs P.op P.pos n
      (redIncl (cbosonicProj Hs n) (fockSectorDom Hs P.dom n) x)
    simpa [quadForm, cbosonicSectorOp, redOp_coe, Submodule.coe_inner] using h

/-- `dΓ(h)` on `hbosonicFock Hs` as a `PosSymOp`. -/
def hbosonicDGammaPosSymOp {Hs : IPSpace} (P : PosSymOp Hs.carrier) :
    PosSymOp (hbosonicFock Hs) where
  dom := hbosonicFockDom Hs P.dom
  op := hbosonicFockOp Hs P.dom P.op
  sym := hbosonicFock_symmetricOn P.op P.sym
  pos := fun x => by
    rw [hbosonicFockOp, quadForm_dsOp_eq_sum]
    exact Finset.sum_nonneg fun n _ => (cbosonicSectorPosSymOp P n).pos _

/-- Density of `redDom (cbosonicProj Hs n) (fockSectorDom Hs D n)` from density of `D`. -/
theorem dense_cbosonicSectorDom (Hs : IPSpace) (D : Submodule ℂ Hs.carrier)
    (hd : Dense (D : Set Hs.carrier)) (n : ℕ) :
    Dense (redDom (cbosonicProj Hs n) (fockSectorDom Hs D n) :
      Set (sector (cbosonicProj Hs n))) := by
  have hfull := dense_fockSectorDom Hs D hd n
  let f : fockSector Hs n → sector (cbosonicProj Hs n) := cbosonicProjCLM Hs n
  have hsur : Function.Surjective f := by
    rintro ⟨y, x, rfl⟩
    exact ⟨x, rfl⟩
  have hcont : Continuous f := (cbosonicProjCLM Hs n).continuous
  refine (hsur.denseRange.dense_image hcont hfull).mono ?_
  rintro _ ⟨y, hy, rfl⟩
  exact (cpermRep Hs n).avgProj_mem (cpermRep_mem_fockSectorDom Hs D n) y hy

/-- Density of `hbosonicFockDom Hs D` in `hbosonicFock Hs`. -/
theorem dense_hbosonicFockDom (Hs : IPSpace) (D : Submodule ℂ Hs.carrier)
    (hd : Dense (D : Set Hs.carrier)) :
    Dense (hbosonicFockDom Hs D : Set (hbosonicFock Hs)) :=
  dsCore_dense (fun n => dense_cbosonicSectorDom Hs D hd n)

theorem dense_hbosonicDGammaDom {Hs : IPSpace} (P : PosSymOp Hs.carrier)
    (hdense : Dense (P.dom : Set Hs.carrier)) :
    Dense ((hbosonicDGammaPosSymOp P).dom : Set (hbosonicFock Hs)) :=
  dense_hbosonicFockDom Hs P.dom hdense

private def cbosonicProjFormDom {Hs : IPSpace} (P : PosSymOp Hs.carrier) (n : ℕ) :
    FormDom (sectorPosSymOp P n) →ₗ[ℂ] FormDom (cbosonicSectorPosSymOp P n) where
  toFun u := ⟨cbosonicProjCLM Hs n (FormDom.toAmbient u),
    (cpermRep Hs n).avgProj_mem (cpermRep_mem_fockSectorDom Hs P.dom n)
      (FormDom.toAmbient u) (FormDom.toDom u).2⟩
  map_add' u v := by
    apply FormDom.toDom_injective
    apply Subtype.ext
    change cbosonicProjCLM Hs n (FormDom.toAmbient u + FormDom.toAmbient v)
      = cbosonicProjCLM Hs n (FormDom.toAmbient u) + cbosonicProjCLM Hs n (FormDom.toAmbient v)
    exact map_add (cbosonicProjCLM Hs n) _ _
  map_smul' c u := by
    apply FormDom.toDom_injective
    apply Subtype.ext
    change cbosonicProjCLM Hs n (c • FormDom.toAmbient u) = c • cbosonicProjCLM Hs n (FormDom.toAmbient u)
    exact map_smul (cbosonicProjCLM Hs n) _ _

/-- `cbosonicProj` is a contraction in the form norm of `sectorPosSymOp P n`. -/
private theorem norm_cbosonicProjFormDom_le {Hs : IPSpace} (P : PosSymOp Hs.carrier) (n : ℕ)
    (u : FormDom (sectorPosSymOp P n)) :
    ‖cbosonicProjFormDom P n u‖ ≤ ‖u‖ := by
  have hsq : ‖cbosonicProjFormDom P n u‖ ^ 2 ≤ ‖u‖ ^ 2 := by
    have hP := isReducingProjection_cbosonicProj Hs n
    have hC := (cpermRep Hs n).commutes_avgProj
      (hD := cpermRep_mem_fockSectorDom Hs P.dom n)
      (cpermRep_commutes_fockSectorDom Hs P.dom P.op n)
    set T := fockSectorOp Hs P.dom P.op n
    let x : fockSectorDom Hs P.dom n := FormDom.toDom u
    have hp_mem : cbosonicProj Hs n (x : fockSector Hs n) ∈ fockSectorDom Hs P.dom n :=
      (cpermRep Hs n).avgProj_mem (cpermRep_mem_fockSectorDom Hs P.dom n) _ x.2
    let px : fockSectorDom Hs P.dom n := ⟨cbosonicProj Hs n (x : fockSector Hs n), hp_mem⟩
    let qx : fockSectorDom Hs P.dom n := x - px
    have hPq : cbosonicProj Hs n (qx : fockSector Hs n) = 0 := by
      have hqx : (qx : fockSector Hs n) = (x : fockSector Hs n) - cbosonicProj Hs n (x : fockSector Hs n) := rfl
      rw [hqx, map_sub, hP.idem, sub_self]
    have h_inner_pq : (inner ℂ (px : fockSector Hs n) (qx : fockSector Hs n) : ℂ) = 0 := by
      change inner ℂ (cbosonicProj Hs n (x : fockSector Hs n)) (qx : fockSector Hs n) = 0
      rw [hP.symm, hPq, inner_zero_right]
    have h_inner_pTq : (inner ℂ (px : fockSector Hs n) (T qx) : ℂ) = 0 := by
      have hPp : cbosonicProj Hs n (px : fockSector Hs n) = (px : fockSector Hs n) :=
        hP.idem (x : fockSector Hs n)
      calc (inner ℂ (px : fockSector Hs n) (T qx) : ℂ)
          = inner ℂ (cbosonicProj Hs n (px : fockSector Hs n)) (T qx) := by rw [hPp]
        _ = inner ℂ (px : fockSector Hs n) ((cpermRep Hs n).avgProj (T qx)) := hP.symm _ _
        _ = inner ℂ (px : fockSector Hs n)
              (T ⟨(cpermRep Hs n).avgProj (qx : fockSector Hs n),
                (cpermRep Hs n).avgProj_mem (cpermRep_mem_fockSectorDom Hs P.dom n) _ qx.2⟩) := by
              rw [hC.comm qx]
        _ = 0 := by
              have hq0 : (⟨(cpermRep Hs n).avgProj (qx : fockSector Hs n),
                  (cpermRep Hs n).avgProj_mem (cpermRep_mem_fockSectorDom Hs P.dom n) _ qx.2⟩ :
                  fockSectorDom Hs P.dom n) = 0 := Subtype.ext hPq
              rw [hq0, map_zero, inner_zero_right]
    have h_inner_qTp : (inner ℂ (qx : fockSector Hs n) (T px) : ℂ) = 0 := by
      have hsym := (sectorPosSymOp P n).sym px qx
      have h0 : (inner ℂ (T px) (qx : fockSector Hs n) : ℂ) = 0 := hsym.trans h_inner_pTq
      rw [← inner_conj_symm, h0, map_zero]
    have hx_decomp : (x : fockSector Hs n) = (px : fockSector Hs n) + (qx : fockSector Hs n) := by
      have hqx : (qx : fockSector Hs n) = (x : fockSector Hs n) - (px : fockSector Hs n) := rfl
      rw [hqx]
      abel
    have hTx_decomp : T x = T px + T qx := by
      rw [show x = px + qx from by apply Subtype.ext; exact hx_decomp, map_add]
    have h_norm_sq : ‖(x : fockSector Hs n)‖ ^ 2
        = ‖(px : fockSector Hs n)‖ ^ 2 + ‖(qx : fockSector Hs n)‖ ^ 2 := by
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ← inner_self_eq_norm_sq (𝕜 := ℂ),
        ← inner_self_eq_norm_sq (𝕜 := ℂ), hx_decomp, inner_add_left, inner_add_right,
        inner_add_right, h_inner_pq, show (inner ℂ (qx : fockSector Hs n) (px : fockSector Hs n) : ℂ)
          = 0 from by rw [← inner_conj_symm, h_inner_pq, map_zero]]
      simp
    have h_qf_decomp : (inner ℂ (x : fockSector Hs n) (T x) : ℂ).re
        = (inner ℂ (px : fockSector Hs n) (T px) : ℂ).re
          + (inner ℂ (qx : fockSector Hs n) (T qx) : ℂ).re := by
      rw [hx_decomp, hTx_decomp, inner_add_left, inner_add_right, inner_add_right,
        h_inner_pTq, h_inner_qTp]
      simp
    have hp_lhs : ‖cbosonicProjFormDom P n u‖ ^ 2
        = ‖(px : fockSector Hs n)‖ ^ 2 + (inner ℂ (px : fockSector Hs n) (T px) : ℂ).re := by
      rw [FormDom.norm_sq_eq]
      have hambient : ‖FormDom.toAmbient (cbosonicProjFormDom P n u)‖ = ‖(px : fockSector Hs n)‖ := rfl
      have h_op : ((cbosonicSectorPosSymOp P n).op (FormDom.toDom (cbosonicProjFormDom P n u)) :
          fockSector Hs n) = T px := by
        change ((cbosonicSectorOp Hs P.dom P.op n _ : sector (cbosonicProj Hs n)) : fockSector Hs n) = _
        rw [cbosonicSectorOp, redOp_coe]
        congr 1
      have h_in : (inner ℂ (FormDom.toAmbient (cbosonicProjFormDom P n u))
            ((cbosonicSectorPosSymOp P n).op (FormDom.toDom (cbosonicProjFormDom P n u))) : ℂ)
          = inner ℂ (px : fockSector Hs n) (T px) := by
        change inner ℂ ((cbosonicProjCLM Hs n (FormDom.toAmbient u) : sector (cbosonicProj Hs n)) :
            fockSector Hs n) ((_ : sector (cbosonicProj Hs n)) : fockSector Hs n) = _
        rw [h_op]
        rfl
      rw [hambient, h_in]
    have hq_nonneg : 0 ≤ (inner ℂ (qx : fockSector Hs n) (T qx) : ℂ).re :=
      (sectorPosSymOp P n).pos qx
    have hrhs : ‖u‖ ^ 2
        = ‖(px : fockSector Hs n)‖ ^ 2 + ‖(qx : fockSector Hs n)‖ ^ 2
          + ((inner ℂ (px : fockSector Hs n) (T px) : ℂ).re
            + (inner ℂ (qx : fockSector Hs n) (T qx) : ℂ).re) := by
      rw [FormDom.norm_sq_eq u, FormDom.toAmbient_eq]
      change ‖(x : fockSector Hs n)‖ ^ 2 + (inner ℂ (x : fockSector Hs n) (T x) : ℂ).re = _
      rw [h_norm_sq, h_qf_decomp]
    rw [hp_lhs, hrhs]
    linarith [sq_nonneg ‖(qx : fockSector Hs n)‖, hq_nonneg]
  have h1 : 0 ≤ ‖cbosonicProjFormDom P n u‖ := norm_nonneg _
  have h2 : 0 ≤ ‖u‖ := norm_nonneg _
  nlinarith

/-- If `v ∈ sector (cbosonicProj Hs n)` lies in `formDomain (sectorPosSymOp P n)`, then
`v ∈ formDomain (cbosonicSectorPosSymOp P n)`. -/
theorem mem_formDomain_cbosonicSector {Hs : IPSpace} [CompleteSpace Hs.carrier]
    (P : PosSymOp Hs.carrier) (n : ℕ) {v : sector (cbosonicProj Hs n)}
    (hv : (v : fockSector Hs n) ∈ formDomain (sectorPosSymOp P n)) :
    v ∈ formDomain (cbosonicSectorPosSymOp P n) := by
  obtain ⟨u, huCau, huTend⟩ := exists_seq_formDom (sectorPosSymOp P n) hv
  have hbCau : CauchySeq (fun m => cbosonicProjFormDom P n (u m)) := by
    rw [Metric.cauchySeq_iff] at huCau ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := huCau ε hε
    refine ⟨N, fun p hp q hq => ?_⟩
    rw [dist_eq_norm, ← map_sub]
    exact lt_of_le_of_lt (norm_cbosonicProjFormDom_le P n (u p - u q))
      (by simpa [dist_eq_norm] using hN p hp q hq)
  have hPv : cbosonicProjCLM Hs n (v : fockSector Hs n) = v := by
    apply Subtype.ext
    rw [cbosonicProjCLM_coe]
    exact (isReducingProjection_cbosonicProj Hs n).apply_of_mem_range v.2
  have hbTend : Tendsto (fun m => FormDom.toAmbient (cbosonicProjFormDom P n (u m))) atTop (𝓝 v) := by
    have hc := ((cbosonicProjCLM Hs n).continuous.tendsto (v : fockSector Hs n)).comp huTend
    rw [hPv] at hc
    simpa [Function.comp_def, cbosonicProjFormDom] using hc
  exact mem_formDomain_of_cauchy (cbosonicSectorPosSymOp P n) hbCau hbTend

private def singleBosonicCLM (Hs : IPSpace) (n : ℕ) :
    sector (cbosonicProj Hs n) →L[ℂ] hbosonicFock Hs :=
  LinearMap.mkContinuous
    { toFun := fun v => lp.single (E := fun k => ↥(sector (cbosonicProj Hs k))) 2 n v
      map_add' := fun a b =>
        lp.single_add (E := fun k => ↥(sector (cbosonicProj Hs k))) 2 n a b
      map_smul' := fun c a => by
        simp [lp.single_smul (E := fun k => ↥(sector (cbosonicProj Hs k))) 2 n c a] }
    1 (fun x => by
      change ‖lp.single (E := fun k => ↥(sector (cbosonicProj Hs k))) 2 n x‖ ≤ 1 * ‖x‖
      rw [one_mul, lp.norm_single (by norm_num)])

@[simp] private theorem singleBosonicCLM_apply (Hs : IPSpace) (n : ℕ)
    (v : sector (cbosonicProj Hs n)) :
    singleBosonicCLM Hs n v
      = lp.single (E := fun k => ↥(sector (cbosonicProj Hs k))) 2 n v := rfl

private def singleBosonicFormDom {Hs : IPSpace} (P : PosSymOp Hs.carrier) (n : ℕ)
    (u : FormDom (cbosonicSectorPosSymOp P n)) : FormDom (hbosonicDGammaPosSymOp P) :=
  ⟨lp.single (E := fun k => ↥(sector (cbosonicProj Hs k))) 2 n (FormDom.toAmbient u),
    show lp.single (E := fun k => ↥(sector (cbosonicProj Hs k))) 2 n (FormDom.toAmbient u)
        ∈ hbosonicFockDom Hs P.dom from
      single_mem_dsCore (D := fun k => redDom (cbosonicProj Hs k) (fockSectorDom Hs P.dom k))
        n (FormDom.toDom u)⟩

private theorem norm_singleBosonicFormDom_sub {Hs : IPSpace} (P : PosSymOp Hs.carrier) (n : ℕ)
    (u v : FormDom (cbosonicSectorPosSymOp P n)) :
    ‖singleBosonicFormDom P n u - singleBosonicFormDom P n v‖ = ‖u - v‖ := by
  have hsq : ‖singleBosonicFormDom P n u - singleBosonicFormDom P n v‖ ^ 2 = ‖u - v‖ ^ 2 := by
    rw [FormDom.norm_sq_eq, FormDom.norm_sq_eq]
    have hdiff : FormDom.toDom (singleBosonicFormDom P n u - singleBosonicFormDom P n v)
        = ⟨lp.single (E := fun k => ↥(sector (cbosonicProj Hs k))) 2 n
              ((FormDom.toAmbient (u - v) : sector (cbosonicProj Hs n))),
            show lp.single (E := fun k => ↥(sector (cbosonicProj Hs k))) 2 n
                (FormDom.toAmbient (u - v)) ∈ hbosonicFockDom Hs P.dom from
              single_mem_dsCore (D := fun k => redDom (cbosonicProj Hs k) (fockSectorDom Hs P.dom k))
                n (FormDom.toDom (u - v))⟩ := by
      apply Subtype.ext
      change lp.single (E := fun k => ↥(sector (cbosonicProj Hs k))) 2 n (FormDom.toAmbient u)
          - lp.single (E := fun k => ↥(sector (cbosonicProj Hs k))) 2 n (FormDom.toAmbient v)
        = lp.single (E := fun k => ↥(sector (cbosonicProj Hs k))) 2 n
            (FormDom.toAmbient u - FormDom.toAmbient v)
      have hsub := (map_sub (singleBosonicCLM Hs n) (FormDom.toAmbient u) (FormDom.toAmbient v)).symm
      simp only [singleBosonicCLM_apply] at hsub
      exact hsub
    have h1 : ‖FormDom.toAmbient (singleBosonicFormDom P n u - singleBosonicFormDom P n v)‖
        = ‖FormDom.toAmbient (u - v)‖ := by
      change ‖((FormDom.toDom (singleBosonicFormDom P n u - singleBosonicFormDom P n v) :
          (hbosonicDGammaPosSymOp P).dom) : hbosonicFock Hs)‖ = _
      rw [hdiff, lp.norm_single (by norm_num)]
    have h3 : (inner ℂ (FormDom.toAmbient (singleBosonicFormDom P n u - singleBosonicFormDom P n v))
          ((hbosonicDGammaPosSymOp P).op
            (FormDom.toDom (singleBosonicFormDom P n u - singleBosonicFormDom P n v))) : ℂ)
        = inner ℂ (FormDom.toAmbient (u - v))
            ((cbosonicSectorPosSymOp P n).op (FormDom.toDom (u - v))) := by
      rw [FormDom.toAmbient_eq, hdiff]
      change (inner ℂ (lp.single (E := fun k => ↥(sector (cbosonicProj Hs k))) 2 n
            (FormDom.toAmbient (u - v)))
          ((hbosonicDGammaPosSymOp P).op ⟨lp.single (E := fun k => ↥(sector (cbosonicProj Hs k))) 2 n
            (FormDom.toAmbient (u - v)),
            single_mem_dsCore (D := fun k => redDom (cbosonicProj Hs k) (fockSectorDom Hs P.dom k))
              n (FormDom.toDom (u - v))⟩) : ℂ) = _
      rw [show (hbosonicDGammaPosSymOp P).op
            ⟨lp.single (E := fun k => ↥(sector (cbosonicProj Hs k))) 2 n (FormDom.toAmbient (u - v)),
              single_mem_dsCore (D := fun k => redDom (cbosonicProj Hs k) (fockSectorDom Hs P.dom k))
                n (FormDom.toDom (u - v))⟩
          = lp.single (E := fun k => ↥(sector (cbosonicProj Hs k))) 2 n
              ((cbosonicSectorPosSymOp P n).op (FormDom.toDom (u - v)))
        from dsOp_single (fun k => cbosonicSectorOp Hs P.dom P.op k) n (FormDom.toDom (u - v))]
      rw [lp.inner_eq_tsum]
      refine (tsum_eq_single n ?_).trans ?_
      · intro k hk
        simp [lp.single_apply, hk]
      · simp [lp.single_apply, FormDom.toAmbient_eq]
    rw [h1, h3]
  have h1 : 0 ≤ ‖singleBosonicFormDom P n u - singleBosonicFormDom P n v‖ := norm_nonneg _
  have h2 : 0 ≤ ‖u - v‖ := norm_nonneg _
  nlinarith

theorem single_mem_formDomain_hbosonic {Hs : IPSpace} [CompleteSpace Hs.carrier]
    (P : PosSymOp Hs.carrier) (n : ℕ) {v : sector (cbosonicProj Hs n)}
    (hv : v ∈ formDomain (cbosonicSectorPosSymOp P n)) :
    lp.single 2 n v ∈ formDomain (hbosonicDGammaPosSymOp P) := by
  obtain ⟨u, huCau, huTend⟩ := exists_seq_formDom (cbosonicSectorPosSymOp P n) hv
  have hsCau : CauchySeq (fun m => singleBosonicFormDom P n (u m)) := by
    rw [Metric.cauchySeq_iff] at huCau ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := huCau ε hε
    refine ⟨N, fun p hp q hq => ?_⟩
    rw [dist_eq_norm, norm_singleBosonicFormDom_sub]
    simpa [dist_eq_norm] using hN p hp q hq
  have hsTend : Tendsto (fun m => FormDom.toAmbient (singleBosonicFormDom P n (u m))) atTop
      (𝓝 (lp.single 2 n v)) := by
    change Tendsto (fun m => singleBosonicCLM Hs n (FormDom.toAmbient (u m))) atTop
      (𝓝 (singleBosonicCLM Hs n v))
    exact ((singleBosonicCLM Hs n).continuous.tendsto v).comp huTend
  exact mem_formDomain_of_cauchy (hbosonicDGammaPosSymOp P) hsCau hsTend

theorem hbosonicDGammaFDom_le_formDomain {Hs : IPSpace} [CompleteSpace Hs.carrier]
    (P : PosSymOp Hs.carrier) :
    hbosonicFockDom Hs (friedrichsDomain P) ≤ formDomain (hbosonicDGammaPosSymOp P) := by
  intro x hx
  set x' : hbosonicFockDom Hs (friedrichsDomain P) := ⟨x, hx⟩
  change (x' : hbosonicFock Hs) ∈ formDomain (hbosonicDGammaPosSymOp P)
  rw [dsCore_eq_sum_single x']
  refine Submodule.sum_mem _ fun n _ => ?_
  have hsec : (((x' : hbosonicFock Hs) n : sector (cbosonicProj Hs n)) : fockSector Hs n)
      ∈ formDomain (sectorPosSymOp P n) :=
    fockSectorDom_formDomain_le P n
      (fockSectorDom_mono Hs (friedrichsDomain_le_formDomain P) n (x'.2.2 n))
  exact single_mem_formDomain_hbosonic P n (mem_formDomain_cbosonicSector P n hsec)

theorem hbosonicDGammaFOp_extends {Hs : IPSpace} [CompleteSpace Hs.carrier]
    (P : PosSymOp Hs.carrier) (hdense : Dense (P.dom : Set Hs.carrier)) :
    ∀ x : (hbosonicDGammaPosSymOp P).dom,
      ∃ h : (x : hbosonicFock Hs) ∈ hbosonicFockDom Hs (friedrichsDomain P),
        hbosonicFockOp Hs (friedrichsDomain P) (friedrichsOp P hdense)
          ⟨(x : hbosonicFock Hs), h⟩ = (hbosonicDGammaPosSymOp P).op x := by
  have hdom : P.dom ≤ friedrichsDomain P := fun x hx =>
    (friedrichsOp_isPositiveSelfAdjointExtension P hdense).1 ⟨x, hx⟩ |>.choose
  have hext : ∀ y : P.dom,
      friedrichsOp P hdense (Submodule.inclusion hdom y) = P.op y := fun y =>
    (friedrichsOp_isPositiveSelfAdjointExtension P hdense).1 y |>.choose_spec
  intro x
  have hxF : (x : hbosonicFock Hs) ∈ hbosonicFockDom Hs (friedrichsDomain P) :=
    ⟨x.2.1, fun n => fockSectorDom_mono Hs hdom n (x.2.2 n)⟩
  refine ⟨hxF, ?_⟩
  refine lp.ext (funext fun n => ?_)
  apply Subtype.ext
  change ((cbosonicSectorOp Hs (friedrichsDomain P) (friedrichsOp P hdense) n _ :
      sector (cbosonicProj Hs n)) : fockSector Hs n)
    = ((cbosonicSectorOp Hs P.dom P.op n _ : sector (cbosonicProj Hs n)) : fockSector Hs n)
  rw [cbosonicSectorOp, cbosonicSectorOp, redOp_coe, redOp_coe]
  exact fockSectorOp_extends Hs hdom hext n
    ⟨(((x : hbosonicFock Hs) n : sector (cbosonicProj Hs n)) : fockSector Hs n), x.2.2 n⟩

theorem hbosonicDGammaFOp_esa {Hs : IPSpace} [CompleteSpace Hs.carrier]
    (P : PosSymOp Hs.carrier) (hdense : Dense (P.dom : Set Hs.carrier)) :
    EssentiallySelfAdjointOn (hbosonicFockDom Hs (friedrichsDomain P))
      (hbosonicFockOp Hs (friedrichsDomain P) (friedrichsOp P hdense)) :=
  dsOp_essentiallySelfAdjointOn _ fun n =>
    essentiallySelfAdjointOn_red _ _
      (essentiallySelfAdjointOn_fockSectorDom_selfAdjoint (friedrichsUSA P hdense) n)

theorem dense_hbosonicDGammaFDom {Hs : IPSpace} [CompleteSpace Hs.carrier]
    (P : PosSymOp Hs.carrier) (hdense : Dense (P.dom : Set Hs.carrier)) :
    Dense (hbosonicFockDom Hs (friedrichsDomain P) : Set (hbosonicFock Hs)) :=
  dense_hbosonicFockDom Hs (friedrichsDomain P)
    (dense_domain_of_isSelfAdjointExtension hdense
      (isSelfAdjointExtension_of_positive (friedrichsOp_isPositiveSelfAdjointExtension P hdense)))

theorem friedrichsOp_hbosonic_extends {Hs : IPSpace} [CompleteSpace Hs.carrier]
    (P : PosSymOp Hs.carrier) (hdense : Dense (P.dom : Set Hs.carrier)) :
    IsSelfAdjointExtension (hbosonicFockOp Hs (friedrichsDomain P) (friedrichsOp P hdense))
      (friedrichsOp (hbosonicDGammaPosSymOp P) (dense_hbosonicDGammaDom P hdense)) := by
  have hpsa := friedrichsOp_isPositiveSelfAdjointExtension (hbosonicDGammaPosSymOp P)
    (dense_hbosonicDGammaDom P hdense)
  refine ⟨?_, hpsa.2.1, hpsa.2.2.2⟩
  intro x
  obtain ⟨hmem, hval⟩ := friedrichs_canonical (hbosonicDGammaPosSymOp P)
    (dense_hbosonicDGammaDom P hdense)
    (hbosonicFockOp Hs (friedrichsDomain P) (friedrichsOp P hdense))
    (hbosonicDGammaFOp_extends P hdense)
    (hbosonicFock_symmetricOn (friedrichsOp P hdense) (friedrichsOp_symmetricOn P hdense))
    (hbosonicDGammaFDom_le_formDomain P) (x : hbosonicFock Hs) x.2
  exact ⟨hmem, hval⟩

/-- **Headline Theorem 3 (Friedrichs conservation on the bosonic Fock space)**:
`dΓ(h)` on `hbosonicFock Hs` satisfies `(dΓ(h))_F = clExt (dΓ(h_F))`, with no boundedness and no
one-particle ESA hypothesis. -/
theorem hbosonic_dGamma_friedrichs_eq_closure {Hs : IPSpace} [CompleteSpace Hs.carrier]
    (P : PosSymOp Hs.carrier) (hdense : Dense (P.dom : Set Hs.carrier)) :
    friedrichsDomain (hbosonicDGammaPosSymOp P)
        = clDom (hbosonicFockOp Hs (friedrichsDomain P) (friedrichsOp P hdense)) ∧
      ∀ (x : hbosonicFock Hs)
        (hx : x ∈ friedrichsDomain (hbosonicDGammaPosSymOp P))
        (hx' : x ∈ clDom (hbosonicFockOp Hs (friedrichsDomain P) (friedrichsOp P hdense))),
        friedrichsOp (hbosonicDGammaPosSymOp P) (dense_hbosonicDGammaDom P hdense) ⟨x, hx⟩
          = clExt (hbosonicFockOp Hs (friedrichsDomain P) (friedrichsOp P hdense))
              (dense_hbosonicDGammaFDom P hdense)
              (hbosonicFock_symmetricOn (friedrichsOp P hdense) (friedrichsOp_symmetricOn P hdense))
              ⟨x, hx'⟩ :=
  isSelfAdjointExtension_unique_of_esa (hbosonicDGammaFOp_esa P hdense)
    (friedrichsOp_hbosonic_extends P hdense)
    ⟨fun v => ⟨coe_mem_clDom _ v, clExt_extends _ _ _ v⟩,
      clExt_symmetricOn _ _ _,
      clExt_selfAdjointCriterion _ _ _ (hbosonicDGammaFOp_esa P hdense)⟩

/-! ### Bosonic product flow `Γ(e^{-it h_F}) = e^{-it (dΓ(h))_F}` -/

private theorem gammaPowIsometry_purePow (Hs : IPSpace) (U : Hs.carrier →L[ℂ] Hs.carrier)
    (hU : ∀ x : Hs.carrier, ‖U x‖ = ‖x‖) :
    ∀ (n : ℕ) (f : Fin n → Hs.carrier),
      gammaPowIsometry Hs U hU n (purePow Hs n f) = purePow Hs n (fun i => U (f i))
  | 0, f => rfl
  | n + 1, f => by
      rw [purePow_succ, gammaPowIsometry_tmul, gammaPowIsometry_purePow Hs U hU n (Fin.tail f),
        purePow_succ]
      rfl

theorem gammaPowIsometry_comm_permOp (Hs : IPSpace) (U : Hs.carrier →L[ℂ] Hs.carrier)
    (hU : ∀ x : Hs.carrier, ‖U x‖ = ‖x‖) (n : ℕ) (σ : Equiv.Perm (Fin n))
    (y : (Hs.pow n).carrier) :
    gammaPowIsometry Hs U hU n (permOp Hs n σ y)
      = permOp Hs n σ (gammaPowIsometry Hs U hU n y) := by
  have heq : (gammaPowIsometry Hs U hU n).toLinearMap.comp (permOp Hs n σ).toLinearEquiv.toLinearMap
      = (permOp Hs n σ).toLinearEquiv.toLinearMap.comp (gammaPowIsometry Hs U hU n).toLinearMap := by
    refine linearMap_ext_purePow Hs (fun f => ?_)
    change gammaPowIsometry Hs U hU n (permOp Hs n σ (purePow Hs n f))
      = permOp Hs n σ (gammaPowIsometry Hs U hU n (purePow Hs n f))
    rw [permOp_purePow, gammaPowIsometry_purePow, gammaPowIsometry_purePow, permOp_purePow]
    rfl
  exact congrArg (fun M : (Hs.pow n).carrier →ₗ[ℂ] (Hs.pow n).carrier => M y) heq

theorem gammaSectorCLM_comm_cpermRep (Hs : IPSpace) (U : Hs.carrier →L[ℂ] Hs.carrier)
    (hU : ∀ x : Hs.carrier, ‖U x‖ = ‖x‖) (n : ℕ) (σ : Equiv.Perm (Fin n))
    (x : fockSector Hs n) :
    gammaSectorCLM Hs U hU n ((cpermRep Hs n).act σ x)
      = (cpermRep Hs n).act σ (gammaSectorCLM Hs U hU n x) := by
  refine UniformSpace.Completion.induction_on x
    (isClosed_eq
      ((gammaSectorCLM Hs U hU n).continuous.comp
        (ContinuousLinearMap.continuous ((permRep Hs n).actL σ).completion))
      ((ContinuousLinearMap.continuous ((permRep Hs n).actL σ).completion).comp
        (gammaSectorCLM Hs U hU n).continuous))
    (fun y => ?_)
  change gammaSectorCLM Hs U hU n ((cpermRep Hs n).act σ (sectorEmb Hs n y))
    = (cpermRep Hs n).act σ (gammaSectorCLM Hs U hU n (sectorEmb Hs n y))
  rw [show (cpermRep Hs n).act σ (sectorEmb Hs n y) = sectorEmb Hs n ((permRep Hs n).act σ y)
      from (permRep Hs n).completionRep_act_coe σ y,
    gammaSectorCLM_coe, gammaSectorCLM_coe,
    show (cpermRep Hs n).act σ (sectorEmb Hs n (gammaPowIsometry Hs U hU n y))
      = sectorEmb Hs n ((permRep Hs n).act σ (gammaPowIsometry Hs U hU n y))
      from (permRep Hs n).completionRep_act_coe σ _,
    permRep_act, permRep_act]
  exact congrArg (sectorEmb Hs n) (gammaPowIsometry_comm_permOp Hs U hU n σ⁻¹ y)

theorem gammaSectorCLM_mem_cbosonic (Hs : IPSpace) (U : Hs.carrier →L[ℂ] Hs.carrier)
    (hU : ∀ x : Hs.carrier, ‖U x‖ = ‖x‖) (n : ℕ) (x : sector (cbosonicProj Hs n)) :
    gammaSectorCLM Hs U hU n (x : fockSector Hs n) ∈ sector (cbosonicProj Hs n) := by
  change gammaSectorCLM Hs U hU n (x : fockSector Hs n) ∈ LinearMap.range (cpermRep Hs n).avgProj
  rw [BookProof.GroupAverage.UnitaryRep.mem_range_avgProj_iff]
  intro σ
  have hx2 : (x : fockSector Hs n) ∈ LinearMap.range (cpermRep Hs n).avgProj := x.2
  rw [BookProof.GroupAverage.UnitaryRep.mem_range_avgProj_iff] at hx2
  have hx := hx2 σ
  rw [← gammaSectorCLM_comm_cpermRep, hx]

/-- Restriction of `gammaSectorCLM` to `sector (cbosonicProj Hs n)`. -/
def gammaBosonicSectorCLM (Hs : IPSpace) (U : Hs.carrier →L[ℂ] Hs.carrier)
    (hU : ∀ x : Hs.carrier, ‖U x‖ = ‖x‖) (n : ℕ) :
    sector (cbosonicProj Hs n) →L[ℂ] sector (cbosonicProj Hs n) :=
  LinearMap.mkContinuous
    { toFun := fun x =>
        ⟨gammaSectorCLM Hs U hU n (x : fockSector Hs n), gammaSectorCLM_mem_cbosonic Hs U hU n x⟩
      map_add' := fun x y => Subtype.ext (map_add (gammaSectorCLM Hs U hU n) _ _)
      map_smul' := fun c x => Subtype.ext (map_smul (gammaSectorCLM Hs U hU n) _ _) }
    1 (fun x => by
      change ‖gammaSectorCLM Hs U hU n (x : fockSector Hs n)‖ ≤ 1 * ‖(x : fockSector Hs n)‖
      rw [one_mul, norm_gammaSectorCLM])

@[simp] theorem gammaBosonicSectorCLM_coe (Hs : IPSpace) (U : Hs.carrier →L[ℂ] Hs.carrier)
    (hU : ∀ x : Hs.carrier, ‖U x‖ = ‖x‖) (n : ℕ) (x : sector (cbosonicProj Hs n)) :
    ((gammaBosonicSectorCLM Hs U hU n x : sector (cbosonicProj Hs n)) : fockSector Hs n)
      = gammaSectorCLM Hs U hU n (x : fockSector Hs n) := rfl

theorem norm_gammaBosonicSectorCLM (Hs : IPSpace) (U : Hs.carrier →L[ℂ] Hs.carrier)
    (hU : ∀ x : Hs.carrier, ‖U x‖ = ‖x‖) (n : ℕ) (x : sector (cbosonicProj Hs n)) :
    ‖gammaBosonicSectorCLM Hs U hU n x‖ = ‖x‖ :=
  norm_gammaSectorCLM Hs U hU n (x : fockSector Hs n)

/-- The product flow `Γ(U)` on the completed bosonic Fock space `hbosonicFock Hs`. -/
def gammaBosonicCompleteCLM (Hs : IPSpace) (U : Hs.carrier →L[ℂ] Hs.carrier)
    (hU : ∀ x : Hs.carrier, ‖U x‖ = ‖x‖) : hbosonicFock Hs →L[ℂ] hbosonicFock Hs :=
  LinearMap.mkContinuous
    { toFun := fun x => ⟨fun n => gammaBosonicSectorCLM Hs U hU n (x n), by
        refine memℓp_gen ?_
        have hx := (lp.memℓp x).summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
        exact hx.congr fun n => by rw [norm_gammaBosonicSectorCLM]⟩
      map_add' := fun x y => by refine lp.ext (funext fun n => ?_); simp
      map_smul' := fun c x => by refine lp.ext (funext fun n => ?_); simp }
    1 (fun x => by
      rw [one_mul]
      refine lp.norm_le_of_tsum_le (by norm_num) (norm_nonneg x) ?_
      have hx := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) x
      rw [hx]
      refine le_of_eq (tsum_congr fun n => ?_)
      change ‖gammaBosonicSectorCLM Hs U hU n (x n)‖ ^ (2 : ℝ≥0∞).toReal
        = ‖x n‖ ^ (2 : ℝ≥0∞).toReal
      rw [norm_gammaBosonicSectorCLM])

@[simp] theorem gammaBosonicCompleteCLM_apply (Hs : IPSpace) (U : Hs.carrier →L[ℂ] Hs.carrier)
    (hU : ∀ x : Hs.carrier, ‖U x‖ = ‖x‖) (x : hbosonicFock Hs) (n : ℕ) :
    gammaBosonicCompleteCLM Hs U hU x n = gammaBosonicSectorCLM Hs U hU n (x n) := rfl

theorem gammaBosonicCompleteCLM_one (Hs : IPSpace) :
    gammaBosonicCompleteCLM Hs (1 : Hs.carrier →L[ℂ] Hs.carrier) (fun _ => rfl) = 1 := by
  refine ContinuousLinearMap.ext fun x => lp.ext (funext fun n => ?_)
  apply Subtype.ext
  change gammaSectorCLM Hs 1 (fun _ => rfl) n (x n : fockSector Hs n) = (x n : fockSector Hs n)
  rw [gammaSectorCLM_one]
  rfl

theorem gammaBosonicCompleteCLM_single (Hs : IPSpace) (U : Hs.carrier →L[ℂ] Hs.carrier)
    (hU : ∀ x : Hs.carrier, ‖U x‖ = ‖x‖) (n : ℕ) (v : sector (cbosonicProj Hs n)) :
    gammaBosonicCompleteCLM Hs U hU
        (lp.single (E := fun k => ↥(sector (cbosonicProj Hs k))) 2 n v)
      = lp.single (E := fun k => ↥(sector (cbosonicProj Hs k))) 2 n
          (gammaBosonicSectorCLM Hs U hU n v) := by
  refine lp.ext (funext fun k => ?_)
  rw [gammaBosonicCompleteCLM_apply, lp.single_apply, lp.single_apply]
  by_cases hk : k = n
  · subst hk; simp
  · simp [hk]

/-- The bundled unbounded self-adjoint operator for the outer Friedrichs extension `(dΓ(h))_F` on
`hbosonicFock Hs`. -/
def hbosonicFriedrichsUSA {Hs : IPSpace} [CompleteSpace Hs.carrier]
    (P : PosSymOp Hs.carrier) (hdense : Dense (P.dom : Set Hs.carrier)) :
    UnboundedSelfAdjoint (hbosonicFock Hs) :=
  unboundedSelfAdjointOf (dense_hbosonicDGammaDom P hdense)
    (isSelfAdjointExtension_of_positive
      (friedrichsOp_isPositiveSelfAdjointExtension (hbosonicDGammaPosSymOp P)
        (dense_hbosonicDGammaDom P hdense)))

private theorem hasDerivAt_comp_clm_of_ips {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (L : E →L[ℂ] F) {f : ℝ → E} {f' : E} {s : ℝ}
    (hf : HasDerivAt f f' s) :
    HasDerivAt (fun r : ℝ => L (f r)) (L f') s := by
  let Lr : E →L[ℝ] F := L.restrictScalars ℝ
  exact Lr.hasFDerivAt.comp_hasDerivAt s hf

private theorem hasDerivAt_sum_of_ips {ι F : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    {s : Finset ι} {f : ι → ℝ → F} {f' : ι → F} {t : ℝ}
    (hf : ∀ i ∈ s, HasDerivAt (f i) (f' i) t) :
    HasDerivAt (fun r : ℝ => ∑ i ∈ s, f i r) (∑ i ∈ s, f' i) t := by
  have hfun : (∑ i ∈ s, f i) = fun r : ℝ => ∑ i ∈ s, f i r := by
    funext r
    rw [Finset.sum_apply]
  rw [← hfun]
  exact HasDerivAt.sum hf

/-- **Headline Theorem 4 (Unitary flow conservation on the bosonic Fock space)**:
on `hbosonicFock Hs`, `Γ(e^{-it h_F}) = e^{-it (dΓ(h))_F}` with no boundedness and no
one-particle ESA hypothesis. -/
theorem gammaBosonic_stoneU_eq_friedrichs_stoneU {Hs : IPSpace} [CompleteSpace Hs.carrier]
    (P : PosSymOp Hs.carrier) (hdense : Dense (P.dom : Set Hs.carrier)) (t : ℝ) :
    gammaBosonicCompleteCLM Hs ((friedrichsUSA P hdense).stoneU t)
        ((friedrichsUSA P hdense).norm_stoneU_apply t)
      = (hbosonicFriedrichsUSA P hdense).stoneU t := by
  refine eq_stoneU_of_dense_core (T := hbosonicFriedrichsUSA P hdense)
    (U := fun r => gammaBosonicCompleteCLM Hs ((friedrichsUSA P hdense).stoneU r)
      ((friedrichsUSA P hdense).norm_stoneU_apply r))
    (dense_hbosonicDGammaFDom P hdense) ?_ ?_ t
  · simp only [(friedrichsUSA P hdense).stoneU_zero, gammaBosonicCompleteCLM_one]
  · intro x s
    let S : Finset ℕ := supportFinset x
    have hx_sum : (x : hbosonicFock Hs) = ∑ n ∈ S, lp.single 2 n ((x : hbosonicFock Hs) n) :=
      dsCore_eq_sum_single x
    have hcurve : (fun r : ℝ =>
        gammaBosonicCompleteCLM Hs ((friedrichsUSA P hdense).stoneU r)
          ((friedrichsUSA P hdense).norm_stoneU_apply r) (x : hbosonicFock Hs))
        = fun r : ℝ => ∑ n ∈ S, singleBosonicCLM Hs n
            (gammaBosonicSectorCLM Hs ((friedrichsUSA P hdense).stoneU r)
              ((friedrichsUSA P hdense).norm_stoneU_apply r) n ((x : hbosonicFock Hs) n)) := by
      funext r
      conv_lhs => rw [hx_sum, map_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [singleBosonicCLM_apply]
      exact gammaBosonicCompleteCLM_single Hs _ _ n ((x : hbosonicFock Hs) n)
    have hz_ex : ∀ n : ℕ, ∃ z : ((domSpace Hs (friedrichsUSA P hdense).domain).pow n).carrier,
        (((x : hbosonicFock Hs) n : sector (cbosonicProj Hs n)) : fockSector Hs n)
          = sectorEmb Hs n (inclPow Hs (friedrichsUSA P hdense).domain n z) := by
      intro n
      obtain ⟨y, ⟨z, hz0⟩, hy⟩ := x.2.2 n
      refine ⟨z, ?_⟩
      have hy' : (((x : hbosonicFock Hs) n : sector (cbosonicProj Hs n)) : fockSector Hs n)
          = sectorEmb Hs n y := hy.symm
      rw [← hz0] at hy'
      exact hy'
    choose z hz using hz_ex
    let yF : hbosonicFockDom Hs (friedrichsDomain P) :=
      ⟨gammaBosonicCompleteCLM Hs ((friedrichsUSA P hdense).stoneU s)
          ((friedrichsUSA P hdense).norm_stoneU_apply s) (x : hbosonicFock Hs), by
        constructor
        · refine Set.Finite.subset x.2.1 (fun n hn => ?_)
          simp only [Set.mem_setOf_eq, gammaBosonicCompleteCLM_apply] at hn ⊢
          intro h0
          exact hn (by rw [h0, map_zero])
        · intro n
          change ((gammaBosonicSectorCLM Hs ((friedrichsUSA P hdense).stoneU s)
              ((friedrichsUSA P hdense).norm_stoneU_apply s) n ((x : hbosonicFock Hs) n) :
              sector (cbosonicProj Hs n)) : fockSector Hs n)
            ∈ fockSectorDom Hs (friedrichsDomain P) n
          rw [gammaBosonicSectorCLM_coe, hz n, gammaSectorCLM_fockOrbit]
          exact (OneParticleFlow.fockOrbit (ofSelfAdjoint (friedrichsUSA P hdense)) n (z n) s).2⟩
    have hs_mem : (yF : hbosonicFock Hs) ∈ (hbosonicFriedrichsUSA P hdense).domain :=
      (friedrichsOp_hbosonic_extends P hdense).1 yF |>.choose
    have hy_op : (hbosonicFriedrichsUSA P hdense).op ⟨(yF : hbosonicFock Hs), hs_mem⟩
        = hbosonicFockOp Hs (friedrichsDomain P) (friedrichsOp P hdense) yF :=
      (friedrichsOp_hbosonic_extends P hdense).1 yF |>.choose_spec
    refine ⟨hs_mem, ?_⟩
    rw [hcurve]
    have hval_eq : (∑ n ∈ S, (-Complex.I) • lp.single (E := fun k => ↥(sector (cbosonicProj Hs k))) 2 n
          (cbosonicSectorOp Hs (friedrichsDomain P) (friedrichsOp P hdense) n
            ⟨(yF : hbosonicFock Hs) n, yF.2.2 n⟩))
        = (-Complex.I) • (hbosonicFriedrichsUSA P hdense).op ⟨(yF : hbosonicFock Hs), hs_mem⟩ := by
      rw [hy_op, ← Finset.smul_sum]
      congr 1
      refine lp.ext (funext fun k => ?_)
      rw [coe_lp_sum]
      by_cases hk : k ∈ S
      · rw [Finset.sum_eq_single k]
        · rw [lp.single_apply, Pi.single_eq_same]
          rfl
        · intro n _ hnk; simp [lp.single_apply, Ne.symm hnk]
        · intro hnot; exact absurd hk hnot
      · have hx0 : ((x : hbosonicFock Hs) k) = 0 := coe_eq_zero_of_notMem_supportFinset hk
        have hy0 : ((yF : hbosonicFock Hs) k) = 0 := by
          change gammaBosonicSectorCLM Hs _ _ k ((x : hbosonicFock Hs) k) = 0
          rw [hx0, map_zero]
        have hzero_dom : (⟨(yF : hbosonicFock Hs) k, yF.2.2 k⟩ :
            redDom (cbosonicProj Hs k) (fockSectorDom Hs (friedrichsDomain P) k)) = 0 :=
          Subtype.ext hy0
        have hop0 : (hbosonicFockOp Hs (friedrichsDomain P) (friedrichsOp P hdense) yF k) = 0 := by
          change cbosonicSectorOp Hs (friedrichsDomain P) (friedrichsOp P hdense) k
            ⟨(yF : hbosonicFock Hs) k, yF.2.2 k⟩ = 0
          rw [hzero_dom, map_zero]
        rw [hop0]
        refine Finset.sum_eq_zero fun n hn => ?_
        have hnk : n ≠ k := fun h => hk (h ▸ hn)
        simp [lp.single_apply, hnk]
    rw [← hval_eq]
    refine hasDerivAt_sum_of_ips fun n _ => ?_
    have heq_f : (fun r : ℝ => ((gammaBosonicSectorCLM Hs ((friedrichsUSA P hdense).stoneU r)
          ((friedrichsUSA P hdense).norm_stoneU_apply r) n ((x : hbosonicFock Hs) n) :
          sector (cbosonicProj Hs n)) : fockSector Hs n))
        = fun r : ℝ => ((OneParticleFlow.fockOrbit (ofSelfAdjoint (friedrichsUSA P hdense))
            n (z n) r : fockSectorDom Hs (friedrichsUSA P hdense).domain n) :
            fockSector Hs n) := by
      funext r
      rw [gammaBosonicSectorCLM_coe, hz n]
      exact gammaSectorCLM_fockOrbit (friedrichsUSA P hdense) r n (z n)
    have hder := OneParticleFlow.hasDerivAt_fockOrbit (ofSelfAdjoint (friedrichsUSA P hdense)) n (z n) s
    rw [← heq_f] at hder
    let Lcomp : fockSector Hs n →L[ℂ] hbosonicFock Hs :=
      (singleBosonicCLM Hs n).comp (cbosonicProjCLM Hs n)
    have hcomp := hasDerivAt_comp_clm_of_ips Lcomp hder
    have hfix_curve : (fun r : ℝ => Lcomp
          ((gammaBosonicSectorCLM Hs ((friedrichsUSA P hdense).stoneU r)
            ((friedrichsUSA P hdense).norm_stoneU_apply r) n ((x : hbosonicFock Hs) n) :
            sector (cbosonicProj Hs n)) : fockSector Hs n))
        = fun r : ℝ => singleBosonicCLM Hs n
            (gammaBosonicSectorCLM Hs ((friedrichsUSA P hdense).stoneU r)
              ((friedrichsUSA P hdense).norm_stoneU_apply r) n ((x : hbosonicFock Hs) n)) := by
      funext r
      dsimp [Lcomp]
      congr 1
      apply Subtype.ext
      rw [cbosonicProjCLM_coe]
      exact (isReducingProjection_cbosonicProj Hs n).apply_of_mem_range
        (gammaBosonicSectorCLM Hs _ _ n _).2
    have hmatch : Lcomp
          ((-Complex.I) • fockSectorOp Hs (friedrichsUSA P hdense).domain
            (friedrichsUSA P hdense).op n
            (OneParticleFlow.fockOrbit (ofSelfAdjoint (friedrichsUSA P hdense)) n (z n) s))
        = (-Complex.I) • lp.single (E := fun k => ↥(sector (cbosonicProj Hs k))) 2 n
            (cbosonicSectorOp Hs (friedrichsDomain P) (friedrichsOp P hdense) n
              ⟨(yF : hbosonicFock Hs) n, yF.2.2 n⟩) := by
      rw [ContinuousLinearMap.comp_apply, map_smul, map_smul, singleBosonicCLM_apply]
      congr 2
      apply Subtype.ext
      rw [cbosonicProjCLM_coe]
      have hmem_s : (OneParticleFlow.fockOrbit (ofSelfAdjoint (friedrichsUSA P hdense))
          n (z n) s : fockSector Hs n) = ((yF : hbosonicFock Hs) n : fockSector Hs n) := by
        change _ = ((gammaBosonicSectorCLM Hs ((friedrichsUSA P hdense).stoneU s)
          ((friedrichsUSA P hdense).norm_stoneU_apply s) n ((x : hbosonicFock Hs) n) :
          sector (cbosonicProj Hs n)) : fockSector Hs n)
        rw [gammaBosonicSectorCLM_coe, hz n, gammaSectorCLM_fockOrbit]
      have heq_dom : OneParticleFlow.fockOrbit (ofSelfAdjoint (friedrichsUSA P hdense)) n (z n) s
          = redIncl (cbosonicProj Hs n) (fockSectorDom Hs (friedrichsDomain P) n)
              ⟨(yF : hbosonicFock Hs) n, yF.2.2 n⟩ := by
        apply Subtype.ext
        exact hmem_s
      rw [heq_dom]
      have h1 : fockSectorOp Hs (friedrichsDomain P) (friedrichsOp P hdense) n
          (redIncl (cbosonicProj Hs n) (fockSectorDom Hs (friedrichsDomain P) n)
            ⟨(yF : hbosonicFock Hs) n, yF.2.2 n⟩)
          = ((cbosonicSectorOp Hs (friedrichsDomain P) (friedrichsOp P hdense) n
              ⟨(yF : hbosonicFock Hs) n, yF.2.2 n⟩ : sector (cbosonicProj Hs n)) :
              fockSector Hs n) := by
        rw [cbosonicSectorOp, redOp_coe]
      change cbosonicProj Hs n (fockSectorOp Hs (friedrichsDomain P) (friedrichsOp P hdense) n _)
        = _
      rw [h1, (isReducingProjection_cbosonicProj Hs n).apply_of_mem_range
        (cbosonicSectorOp Hs (friedrichsDomain P) (friedrichsOp P hdense) n _).2]
    rw [hfix_curve, hmatch] at hcomp
    exact hcomp

end

end BookProof.SecondQuantizationFriedrichs
