import Mathlib
import BookProof.Qym.ChapterYangMillsFockSymmetric
import BookProof.Toolbox.ChapterFockStatisticsCompletion
import BookProof.Qym.ChapterYangMillsOccupationBasis
import BookProof.Qym.ChapterYangMillsOccupationGeneral
import BookProof.Toolbox.ChapterHermiteProductCore
import BookProof.MCMC.GaussianProductBasis
import BookProof.ChapterL2TensorPowerUnitary
import BookProof.ChapterSecondQuantizationFriedrichs
import BookProof.ChapterDirectSumEsa
import BookProof.ChapterReducingSubspaceEsa

/-!
# The countable occupation basis and the completed bosonic Fock isometry

`ChapterYangMillsFockSymmetric` listed three pieces missing before the
occupation-number Fock space `ℓ²(Conf)` could be identified with the symmetric
Fock space over `L²(ℝ⁹⁹)`: an orthonormal basis of the tensor power indexed by
`Fin n → modes`, the symmetrisation to multisets, and the `lp` reindexing by
`Conf`.  The literal target `ℓ²(Conf) ≃ₗᵢ bosonicFock (L2dSpace 99)` cannot be
reached with the *algebraic* `bosonicFock`, because each fibre sector there is a
subtype of an algebraic tensor power rather than a complete Hilbert space and the
completion of the algebraic Fock space is not an algebraic direct sum.  The
canonical codomain is the complete symmetric Fock space `hbosonicFock Hs99`.

This module constructs it:

* `tensorBasis` — the product basis of the completed `n`-particle sector,
  transported from `piBasis` along `tensorPowUnitary`;
* `tensorBasis_apply` — its vectors are the completed pure tensors of the
  one-particle Hilbert basis `coreBasis e`;
* `occFockVec` — the normalised orbit vectors in `hbosonicFock Hs99`, indexed
  by the countable occupation space `Conf = ℕ →₀ ℕ`;
* `orthonormal_occFockVec` and `occFockBasis` — they form a Hilbert basis;
* `fockEquivHbosonicFock` — the resulting isometric equivalence
  `Fock ≃ₗᵢ[ℂ] hbosonicFock Hs99` on the book's countable occupation space.

The non-diagonal `dΓ(A)` lift on domains remains recorded as the boundary.
-/

namespace BookProof.YangMillsFockOccupation

open scoped TensorProduct BigOperators
open MeasureTheory BookProof.TensorCore BookProof.TensorPerm BookProof.PermSector
open BookProof.FockStatistics BookProof.SecondQuantizationCore
open BookProof.SecondQuantizationFriedrichs BookProof.DirectSumEsa
open BookProof.ReducedEsa BookProof.L2TensorPower BookProof.GroupAverage
open BookProof.OccupationGeneral BookProof.OccupationBasis
open BookProof.MCMC BookProof.HermiteProductCore
open BookProof.FockSecondQuantization BookProof.YangMillsFockSymmetric

noncomputable section

/-! ## The tensor-power basis of the completed sector -/

/-- Pointwise formula for `embPow` on a pure tensor of basis vectors. -/
theorem embPow_purePow_coreBasis (e : ℕ ≃ (Fin 99 →₀ ℕ)) :
    ∀ (n : ℕ) (f : Fin n → ℕ),
      embPow (volume : Measure (Vd 99)) n
          (purePow (L2Space (volume : Measure (Vd 99))) n
            (fun i => coreBasis e (f i)))
        = piBasis (volume : Measure (Vd 99)) (coreBasis e) n f
  | 0, f => by
      rw [show purePow (L2Space (volume : Measure (Vd 99))) 0
          (fun i => coreBasis e (f i)) = (1 : ℂ) from rfl]
      have h2 : embPow (volume : Measure (Vd 99)) 0 (1 : ℂ)
          = onePt (volume : Measure (Vd 99)) := by
        change LinearIsometry.toSpanSingleton ℂ
          (Lp ℂ 2 (piMeasure (volume : Measure (Vd 99)) 0))
          (norm_onePt (volume : Measure (Vd 99))) (1 : ℂ) = onePt (volume : Measure (Vd 99))
        rw [LinearIsometry.toSpanSingleton_apply]
        simp
      rw [h2]
      have h3 : piBasis (volume : Measure (Vd 99)) (coreBasis e) 0 f
          = onePow (volume : Measure (Vd 99)) := by
        simp only [piBasis, piBasisZero, HilbertBasis.coe_mk]
      rw [h3, onePt, onePow]
  | n + 1, f => by
      rw [purePow_succ]
      simp only [Fin.tail_def]
      refine Lp.ext ?_
      have hleft := embPow_succ_tmul_ae (volume : Measure (Vd 99)) n
        (coreBasis e (f 0))
        (purePow (L2Space (volume : Measure (Vd 99))) n
          (fun i => coreBasis e (f i.succ)))
      have hright := piBasis_succ_coeFn (volume : Measure (Vd 99)) (coreBasis e) n f
      filter_upwards [hleft, hright] with x hx1 hx2
      rw [hx1, hx2]
      have ih := embPow_purePow_coreBasis e n (Fin.tail f)
      simpa only [Fin.tail_def] using congrArg
        (fun v : Lp ℂ 2 (piMeasure (volume : Measure (Vd 99)) n) =>
          ((coreBasis e (f 0) : Lp ℂ 2 (volume : Measure (Vd 99))) : Vd 99 → ℂ) (x 0) *
            (v : (Fin n → Vd 99) → ℂ) (Fin.tail x)) ih

/-- The `n`-particle product basis of the completed sector, indexed by
`Fin n → ℕ`, transported from the `L²` product basis along `tensorPowUnitary`. -/
def tensorBasis (e : ℕ ≃ (Fin 99 →₀ ℕ)) (n : ℕ) :
    HilbertBasis (Fin n → ℕ) ℂ (fockSector Hs99 n) :=
  mapBasis (piBasis (volume : Measure (Vd 99)) (coreBasis e) n)
    (tensorPowUnitary (volume : Measure (Vd 99)) n).symm

@[simp] theorem tensorBasis_apply (e : ℕ ≃ (Fin 99 →₀ ℕ)) (n : ℕ) (f : Fin n → ℕ) :
    tensorBasis e n f =
      (tensorPowUnitary (volume : Measure (Vd 99)) n).symm
        (piBasis (volume : Measure (Vd 99)) (coreBasis e) n f) := by
  rw [tensorBasis, mapBasis_apply]; rfl

/-- The transported tensor basis vectors are the completed pure tensors of the
one-particle Hilbert basis. -/
theorem tensorBasis_eq_sectorEmb (e : ℕ ≃ (Fin 99 →₀ ℕ)) (n : ℕ) (f : Fin n → ℕ) :
    tensorBasis e n f =
      sectorEmb Hs99 n (purePow Hs99 n (fun i => coreBasis e (f i))) := by
  apply (tensorPowUnitary (volume : Measure (Vd 99)) n).injective
  rw [tensorBasis_apply, LinearIsometryEquiv.apply_symm_apply]
  have hcoe : tensorPowUnitary (volume : Measure (Vd 99)) n
      (sectorEmb Hs99 n (purePow Hs99 n (fun i => coreBasis e (f i))))
      = embPow (volume : Measure (Vd 99)) n
        (purePow (L2Space (volume : Measure (Vd 99))) n (fun i => coreBasis e (f i))) := by
    change tensorPowUnitary (volume : Measure (Vd 99)) n
      (sectorEmb (L2Space (volume : Measure (Vd 99))) n
        (purePow (L2Space (volume : Measure (Vd 99))) n (fun i => coreBasis e (f i))))
      = embPow (volume : Measure (Vd 99)) n
        (purePow (L2Space (volume : Measure (Vd 99))) n (fun i => coreBasis e (f i)))
    exact tensorPowUnitary_coe (volume : Measure (Vd 99)) n _
  rw [hcoe]
  exact (embPow_purePow_coreBasis e n f).symm

/-! ## Occupation vectors on the countable occupation space -/

/-- The total occupation degree of a configuration `α : Conf`. -/
def occDegree (α : Conf) : ℕ := ∑ i ∈ α.support, α i

/-- The finite set of `n`-slot label families with occupation `α`. -/
def occFamilies (n : ℕ) (α : Conf) : Finset (Fin n → α.support) :=
  Finset.univ.filter fun f =>
    occFun f = fun i : α.support => α (i : ℕ)

@[simp] theorem mem_occFamilies {n : ℕ} {α : Conf} {f : Fin n → α.support} :
    f ∈ occFamilies n α ↔ occFun f = fun i : α.support => α (i : ℕ) := by
  simp [occFamilies]

theorem occFamilies_nonempty (α : Conf) : (occFamilies (occDegree α) α).Nonempty := by
  classical
  have hsum : ∑ i : α.support, α (i : ℕ) = occDegree α := by
    simpa [occDegree] using Finset.sum_coe_sort α.support (fun i => α i)
  obtain ⟨f, hf⟩ := exists_occFun_eq (ι := α.support) hsum
  exact ⟨f, by rw [mem_occFamilies]; exact hf⟩

/-- The inner product of two basis pure tensors of the countable Hilbert basis. -/
theorem inner_purePow_coreBasis (e : ℕ ≃ (Fin 99 →₀ ℕ)) (n : ℕ) (f g : Fin n → ℕ) :
    (inner ℂ (purePow Hs99 n (fun j => coreBasis e (f j)))
      (purePow Hs99 n (fun j => coreBasis e (g j))) : ℂ) = if f = g then 1 else 0 := by
  rw [inner_purePow]
  by_cases hfg : f = g
  · subst hfg
    rw [if_pos rfl]
    refine Finset.prod_eq_one fun j _ => ?_
    have hb := orthonormal_iff_ite.mp (coreBasis e).orthonormal (f j) (f j)
    simpa using hb
  · rw [if_neg hfg]
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hfg
    refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
    have hb := orthonormal_iff_ite.mp (coreBasis e).orthonormal (f j) (g j)
    rw [hb, if_neg hj]

/-- The algebraic orbit sum of the occupation configuration `α` at particle number `n`. -/
def orbitAlg (e : ℕ ≃ (Fin 99 →₀ ℕ)) (n : ℕ) (α : Conf) : (Hs99.pow n).carrier :=
  ∑ f ∈ occFamilies n α,
    purePow Hs99 n (fun j => coreBasis e ((f j : α.support) : ℕ))

/-- Permuting the slots preserves the occupation fibre. -/
theorem orbitAlg_perm (e : ℕ ≃ (Fin 99 →₀ ℕ)) (n : ℕ) (α : Conf)
    (σ : Equiv.Perm (Fin n)) :
    permOp Hs99 n σ (orbitAlg e n α) = orbitAlg e n α := by
  classical
  rw [orbitAlg, map_sum]
  simp only [permOp_purePow]
  refine Finset.sum_bij (fun f _ => f ∘ σ) ?_ ?_ ?_ ?_
  · intro f hf
    rw [mem_occFamilies] at hf ⊢
    rw [occFun_comp, hf]
  · intro f₁ _ f₂ _ h
    funext j
    have := congrFun h (σ.symm j)
    simpa [Function.comp_apply] using this
  · intro g hg
    refine ⟨g ∘ σ.symm, ?_, ?_⟩
    · rw [mem_occFamilies] at hg ⊢
      rw [occFun_comp, hg]
    · funext j
      simp [Function.comp_apply]
  · intro f _
    simp only [Function.comp_apply]
    rfl

/-- The orbit sum lies in the algebraic symmetric sector. -/
theorem orbitAlg_mem_sector (e : ℕ ≃ (Fin 99 →₀ ℕ)) (n : ℕ) (α : Conf) :
    orbitAlg e n α ∈ sector (bosonicProj Hs99 n) := by
  rw [mem_bosonicSector_iff]
  intro σ
  exact orbitAlg_perm e n α σ

/-- The inner product of two orbit sums with the same occupation is the cardinality of the
occupation fibre. -/
theorem inner_orbitAlg_self (e : ℕ ≃ (Fin 99 →₀ ℕ)) (n : ℕ) (α : Conf) :
    (inner ℂ (orbitAlg e n α) (orbitAlg e n α) : ℂ) = ((occFamilies n α).card : ℂ) := by
  classical
  have hsingle : ∀ f g : Fin n → α.support,
      (inner ℂ (purePow Hs99 n
          (fun j => coreBasis e ((f j : α.support) : ℕ)))
        (purePow Hs99 n
          (fun j => coreBasis e ((g j : α.support) : ℕ))) : ℂ) = if f = g then 1 else 0 := by
    intro f g
    rw [inner_purePow_coreBasis]
    by_cases h : f = g
    · subst h
      simp
    · rw [if_neg h]
      have hne : (fun j => (((f j : α.support) : ℕ))) ≠
          fun j => (((g j : α.support) : ℕ)) := by
        intro heq
        exact h (funext fun j => Subtype.ext (congrFun heq j))
      rw [if_neg hne]
  have hstep : ∀ f : Fin n → α.support,
      (inner ℂ (purePow Hs99 n
          (fun j => coreBasis e ((f j : α.support) : ℕ)))
        (∑ g ∈ occFamilies n α,
          purePow Hs99 n (fun j => coreBasis e ((g j : α.support) : ℕ))) : ℂ)
        = if f ∈ occFamilies n α then 1 else 0 := by
    intro f
    rw [inner_sum]
    simp only [hsingle]
    rw [Finset.sum_ite_eq]
  unfold orbitAlg
  rw [sum_inner]
  simp only [hstep]
  rw [Finset.sum_ite_mem, Finset.inter_self, Finset.sum_const, nsmul_eq_mul, mul_one]

/-- The occupation count of a coerced family equals the cardinality of its fibre over a
subtype label. -/
theorem card_filter_coe_eq_occFun {n : ℕ} {α : Conf}
    (f : Fin n → α.support) (i : α.support) :
    (Finset.univ.filter fun j : Fin n =>
      ((f j : α.support) : ℕ) = (i : ℕ)).card = occFun f i := by
  classical
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact Subtype.ext_iff.symm

/-- Two occupied families with the same coerced label function have the same occupation. -/
theorem eq_of_coe_family_eq {n : ℕ} {α β : Conf}
    {f : Fin n → α.support} {g : Fin n → β.support}
    (hf : f ∈ occFamilies n α) (hg : g ∈ occFamilies n β)
    (hfun : (fun j => ((f j : α.support) : ℕ)) =
      fun j => ((g j : β.support) : ℕ)) : α = β := by
  classical
  rw [mem_occFamilies] at hf hg
  apply Finsupp.ext
  intro i
  by_cases hi : i ∈ α.support
  · have hpos : 0 < α i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
    have hocc : 0 < occFun f ⟨i, hi⟩ := by
      have := congrFun hf ⟨i, hi⟩
      simpa [this] using hpos
    change 0 < (Finset.univ.filter fun j : Fin n => f j = ⟨i, hi⟩).card at hocc
    obtain ⟨j, hj⟩ := Finset.card_pos.mp hocc
    rw [Finset.mem_filter] at hj
    have hfj : ((f j : α.support) : ℕ) = i := by rw [hj.2]
    have hgj : ((g j : β.support) : ℕ) = i := by
      rw [← congrFun hfun j, hfj]
    have hiβ : i ∈ β.support := by
      have := (g j).property
      simpa [hgj] using this
    have hcount := card_filter_coe_eq_occFun f ⟨i, hi⟩
    have hcount' := card_filter_coe_eq_occFun g ⟨i, hiβ⟩
    have hfilter : (Finset.univ.filter fun j : Fin n =>
        ((f j : α.support) : ℕ) = i) =
        (Finset.univ.filter fun j : Fin n =>
          ((g j : β.support) : ℕ) = i) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [show ((f j : α.support) : ℕ) = ((g j : β.support) : ℕ) from congrFun hfun j]
    have hα : occFun f ⟨i, hi⟩ = α i := by
      have := congrFun hf ⟨i, hi⟩; simpa using this
    have hβ : occFun g ⟨i, hiβ⟩ = β i := by
      have := congrFun hg ⟨i, hiβ⟩; simpa using this
    have : occFun f ⟨i, hi⟩ = occFun g ⟨i, hiβ⟩ := by
      rw [← hcount, ← hcount', hfilter]
    rw [hα, hβ] at this
    exact this
  · have hα0 : α i = 0 := Finsupp.notMem_support_iff.mp hi
    have hβ0 : β i = 0 := by
      by_contra hne
      have hiβ : i ∈ β.support := Finsupp.mem_support_iff.mpr hne
      have hpos : 0 < β i := Nat.pos_of_ne_zero hne
      have hocc : 0 < occFun g ⟨i, hiβ⟩ := by
        have := congrFun hg ⟨i, hiβ⟩
        simpa [this] using hpos
      change 0 < (Finset.univ.filter fun j : Fin n => g j = ⟨i, hiβ⟩).card at hocc
      obtain ⟨j, hj⟩ := Finset.card_pos.mp hocc
      rw [Finset.mem_filter] at hj
      have hgj : ((g j : β.support) : ℕ) = i := by rw [hj.2]
      have hfj : ((f j : α.support) : ℕ) = i := by
        rw [congrFun hfun j, hgj]
      exact hi (hfj ▸ (f j).property)
    rw [hα0, hβ0]

/-- Distinct occupation configurations have orthogonal orbit sums at the same particle
number. -/
theorem inner_orbitAlg_ne (e : ℕ ≃ (Fin 99 →₀ ℕ)) (n : ℕ) {α β : Conf}
    (hne : α ≠ β) :
    (inner ℂ (orbitAlg e n α) (orbitAlg e n β) : ℂ) = 0 := by
  classical
  unfold orbitAlg
  rw [sum_inner]
  refine Finset.sum_eq_zero fun f hf => ?_
  rw [inner_sum]
  refine Finset.sum_eq_zero fun g hg => ?_
  rw [inner_purePow_coreBasis]
  by_cases h : (fun j => ((f j : α.support) : ℕ)) =
      fun j => ((g j : β.support) : ℕ)
  · rw [if_pos h]
    exact absurd (eq_of_coe_family_eq hf hg h) hne
  · rw [if_neg h]

/-- The normalising scalar of an orbit sum at particle number `n`. -/
def occWeightAt (n : ℕ) (α : Conf) : ℂ :=
  ((Real.sqrt ((occFamilies n α).card : ℝ) : ℝ) : ℂ)⁻¹

theorem occWeightAt_conj (n : ℕ) (α : Conf) :
    (starRingEnd ℂ) (occWeightAt n α) = occWeightAt n α := by
  simp [occWeightAt]

theorem occWeightAt_sq_mul (n : ℕ) (α : Conf) (hpos : 0 < (occFamilies n α).card) :
    (starRingEnd ℂ) (occWeightAt n α)
        * (occWeightAt n α * ((occFamilies n α).card : ℂ)) = 1 := by
  have hnn : (0 : ℝ) ≤ ((occFamilies n α).card : ℝ) := by positivity
  have hsqrtpos : (0 : ℝ) < Real.sqrt ((occFamilies n α).card : ℝ) :=
    Real.sqrt_pos.mpr (by exact_mod_cast hpos)
  have hsqrt : ((Real.sqrt ((occFamilies n α).card : ℝ) : ℝ) : ℂ)
      * ((Real.sqrt ((occFamilies n α).card : ℝ) : ℝ) : ℂ)
      = ((occFamilies n α).card : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hnn, Complex.ofReal_natCast]
  have hc : ((Real.sqrt ((occFamilies n α).card : ℝ) : ℝ) : ℂ) ≠ 0 := by
    simpa using hsqrtpos.ne'
  rw [occWeightAt_conj]
  simp only [occWeightAt]
  rw [← hsqrt]
  field_simp

/-- The normalised algebraic occupation vector at particle number `n`. -/
def occAlgVecAt (e : ℕ ≃ (Fin 99 →₀ ℕ)) (n : ℕ) (α : Conf) :
    (Hs99.pow n).carrier :=
  occWeightAt n α • orbitAlg e n α

theorem occAlgVecAt_inner_eq (e : ℕ ≃ (Fin 99 →₀ ℕ)) (n : ℕ) (α β : Conf)
    (hposα : 0 < (occFamilies n α).card)
    (hposβ : 0 < (occFamilies n β).card) :
    (inner ℂ (occAlgVecAt e n α) (occAlgVecAt e n β) : ℂ) =
      if α = β then 1 else 0 := by
  classical
  rw [occAlgVecAt, occAlgVecAt, inner_smul_left, inner_smul_right]
  by_cases hαβ : α = β
  · subst hαβ
    rw [if_pos rfl, inner_orbitAlg_self]
    exact occWeightAt_sq_mul n α hposα
  · rw [if_neg hαβ, inner_orbitAlg_ne e n hαβ, mul_zero, mul_zero]

/-- Positivity of the occupation-fibre cardinality at the matching degree. -/
theorem occFamilies_card_pos (α : Conf) :
    0 < (occFamilies (occDegree α) α).card :=
  Finset.card_pos.mpr (occFamilies_nonempty α)

/-- The completed symmetric occupation vector at an explicit particle number `n`. -/
def occSectorVecAt (e : ℕ ≃ (Fin 99 →₀ ℕ)) (n : ℕ) (α : Conf) :
    sector (cbosonicProj Hs99 n) :=
  ⟨sectorEmb Hs99 n (occAlgVecAt e n α),
    sectorEmb_mem_cbosonicSector (Hs := Hs99) (n := n)
      (by
        rw [occAlgVecAt]
        exact Submodule.smul_mem _ _ (orbitAlg_mem_sector e n α))⟩

/-- The occupation vector at an explicit particle number `n` in `hbosonicFock`. -/
def occFockVecAt (e : ℕ ≃ (Fin 99 →₀ ℕ)) (n : ℕ) (α : Conf) : hbosonicFock Hs99 :=
  lp.single 2 n (occSectorVecAt e n α)

theorem inner_occFockVecAt (e : ℕ ≃ (Fin 99 →₀ ℕ)) (n : ℕ) (α β : Conf)
    (hposα : 0 < (occFamilies n α).card) (hposβ : 0 < (occFamilies n β).card) :
    (inner ℂ (occFockVecAt e n α) (occFockVecAt e n β) : ℂ) =
      if α = β then 1 else 0 := by
  classical
  unfold occFockVecAt occSectorVecAt
  rw [lp.inner_single_left, lp.single_apply_self]
  change (inner ℂ (sectorEmb Hs99 n (occAlgVecAt e n α))
    (sectorEmb Hs99 n (occAlgVecAt e n β)) : ℂ) = if α = β then 1 else 0
  rw [(sectorEmb Hs99 n).inner_map_map]
  exact occAlgVecAt_inner_eq e n α β hposα hposβ

/-- Reindexing the countable occupation space by degree. -/
def occIndexEquiv : Conf ≃ (Σ n : ℕ, {α : Conf // occDegree α = n}) where
  toFun α := ⟨occDegree α, ⟨α, rfl⟩⟩
  invFun x := x.2.1
  left_inv α := rfl
  right_inv x := by
    rcases x with ⟨n, α, h⟩
    dsimp
    subst n
    rfl

/-- The degree-indexed family of occupation vectors in `hbosonicFock Hs99`. -/
def occFockFamily (e : ℕ ≃ (Fin 99 →₀ ℕ))
    (x : Σ n : ℕ, {α : Conf // occDegree α = n}) : hbosonicFock Hs99 :=
  occFockVecAt e x.1 x.2.1

theorem orthonormal_occFockFamily (e : ℕ ≃ (Fin 99 →₀ ℕ)) :
    Orthonormal ℂ (occFockFamily e) := by
  classical
  rw [orthonormal_iff_ite]
  rintro ⟨n, α, hα⟩ ⟨m, β, hβ⟩
  by_cases hnm : n = m
  · subst hnm
    have hposα : 0 < (occFamilies n α).card := by
      rw [← hα]
      exact occFamilies_card_pos α
    have hposβ : 0 < (occFamilies n β).card := by
      rw [← hβ]
      exact occFamilies_card_pos β
    rw [occFockFamily, occFockFamily, inner_occFockVecAt e n α β hposα hposβ]
    have hsigma : (⟨n, α, hα⟩ : Σ n : ℕ, {α : Conf // occDegree α = n}) =
        ⟨n, β, hβ⟩ ↔ α = β := by
      constructor
      · intro h
        exact congrArg (fun x => x.2.1) h
      · intro h
        subst h
        rfl
    by_cases hab : α = β
    · rw [if_pos hab, if_pos (hsigma.mpr hab)]
    · rw [if_neg hab, if_neg (fun h => hab (hsigma.mp h))]
  · have hne : (⟨n, α, hα⟩ : Σ n : ℕ, {α : Conf // occDegree α = n}) ≠
        ⟨m, β, hβ⟩ := by
      intro h
      exact hnm (congrArg Sigma.fst h)
    rw [if_neg hne]
    unfold occFockFamily occFockVecAt
    rw [lp.inner_single_left, lp.single_apply_ne 2 m _ hnm, inner_zero_right]

/-! ## The occupation configuration of a label family -/

/-- The occupation configuration (as a finitely supported function) of a label family. -/
def occConf {n : ℕ} (f : Fin n → ℕ) : Conf :=
  Finsupp.onFinset (Finset.univ.image f) (occFun f) (by
    classical
    intro i hi
    unfold occFun at hi
    obtain ⟨j, hj⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hi)
    rw [Finset.mem_filter] at hj
    exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, hj.2⟩)

@[simp] theorem occConf_apply {n : ℕ} (f : Fin n → ℕ) (i : ℕ) :
    occConf f i = occFun f i := rfl

theorem support_occConf {n : ℕ} (f : Fin n → ℕ) :
    (occConf f).support = Finset.univ.image f := by
  classical
  change (Finsupp.onFinset (Finset.univ.image f) (occFun f) _).support =
    Finset.univ.image f
  rw [Finsupp.support_onFinset]
  ext i
  simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · exact fun h => h.1
  · rintro ⟨j, rfl⟩
    refine ⟨⟨j, rfl⟩, ?_⟩
    unfold occFun
    exact Finset.card_ne_zero.mpr ⟨j, by simp⟩

theorem occDegree_occConf {n : ℕ} (f : Fin n → ℕ) :
    occDegree (occConf f) = n := by
  classical
  rw [occDegree]
  have hsub : (occConf f).support ⊆ Finset.univ.image f := by
    rw [support_occConf]
  have hsumimage : ∑ i ∈ Finset.univ.image f, occConf f i = n := by
    rw [show (Finset.univ.image f) = (Finset.univ : Finset (Fin n)).image f from rfl]
    -- double count the pairs (i, j) with f j = i
    calc ∑ i ∈ Finset.univ.image f, occConf f i
        = ∑ i ∈ Finset.univ.image f, (Finset.univ.filter fun j : Fin n => f j = i).card := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [occConf_apply, occFun]
      _ = ∑ i ∈ Finset.univ.image f, ∑ j : Fin n, if f j = i then (1 : ℕ) else 0 := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.card_eq_sum_ones, Finset.sum_filter]
      _ = ∑ j : Fin n, ∑ i ∈ Finset.univ.image f, if f j = i then (1 : ℕ) else 0 := by
          rw [Finset.sum_comm]
      _ = ∑ j : Fin n, 1 := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_ite_eq]
          simp [Finset.mem_image]
      _ = n := by simp
  calc ∑ i ∈ (occConf f).support, occConf f i
      = ∑ i ∈ Finset.univ.image f, occConf f i := by
        refine Finset.sum_subset hsub fun i _ hi => ?_
        rw [Finsupp.notMem_support_iff.mp hi]
    _ = n := hsumimage

/-- The subtype family read off from `f ∘ σ` in the support of `occConf f`. -/
def permFamily {n : ℕ} (f : Fin n → ℕ) (σ : Equiv.Perm (Fin n)) :
    Fin n → (occConf f).support :=
  fun j => ⟨f (σ j), by
    rw [support_occConf]
    exact Finset.mem_image.mpr ⟨σ j, Finset.mem_univ _, rfl⟩⟩

theorem occFun_permFamily {n : ℕ} (f : Fin n → ℕ) (σ : Equiv.Perm (Fin n))
    (i : (occConf f).support) :
    occFun (permFamily f σ) i = occConf f i := by
  classical
  unfold occFun
  rw [occConf_apply]
  refine Finset.card_bij (fun j _ => σ j) ?_ ?_ ?_
  · intro j hj
    rw [Finset.mem_filter] at hj ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    exact congrArg Subtype.val hj.2
  · intro j _ k _ hjk
    exact σ.injective hjk
  · intro k hk
    rw [Finset.mem_filter] at hk
    refine ⟨σ.symm k, ?_, by simp⟩
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    apply Subtype.ext
    simp [permFamily, hk.2]

theorem permFamily_mem {n : ℕ} (f : Fin n → ℕ) (σ : Equiv.Perm (Fin n)) :
    permFamily f σ ∈ occFamilies n (occConf f) := by
  rw [mem_occFamilies]
  funext i
  exact occFun_permFamily f σ i

theorem card_filter_permFamily_eq {n : ℕ} (f : Fin n → ℕ) (σ0 : Equiv.Perm (Fin n)) :
    (Finset.univ.filter fun σ : Equiv.Perm (Fin n) =>
      permFamily f σ = permFamily f σ0).card
      = (Finset.univ.filter fun σ : Equiv.Perm (Fin n) =>
        permFamily f σ = permFamily f 1).card := by
  classical
  refine Finset.card_bij (fun τ _ => τ * σ0.symm) ?_ ?_ ?_
  · intro τ hτ
    have hτ' : permFamily f τ = permFamily f σ0 := by simpa using hτ
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    funext j
    apply Subtype.ext
    simp only [permFamily, Equiv.Perm.mul_apply]
    have h1 : f (τ (σ0.symm j)) = f (σ0 (σ0.symm j)) := by
      exact congrArg Subtype.val (congrFun hτ' (σ0.symm j))
    rw [h1, Equiv.apply_symm_apply]
    rfl
  · intro τ₁ _ τ₂ _ h
    have h' := congrArg (fun x : Equiv.Perm (Fin n) => x * σ0) h
    simpa [mul_assoc] using h'
  · intro s hs
    have hs' : permFamily f s = permFamily f 1 := by simpa using hs
    refine ⟨s * σ0, ?_, ?_⟩
    · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      funext j
      apply Subtype.ext
      simp only [permFamily, Equiv.Perm.mul_apply]
      have h1 : f (s (σ0 j)) = f (σ0 j) := by
        exact congrArg Subtype.val (congrFun hs' (σ0 j))
      rw [h1]
    · apply Equiv.ext
      intro j
      simp [Equiv.Perm.mul_apply]

theorem exists_perm_permFamily_eq {n : ℕ} (f : Fin n → ℕ)
    {g : Fin n → (occConf f).support} (hg : g ∈ occFamilies n (occConf f)) :
    ∃ σ : Equiv.Perm (Fin n), permFamily f σ = g := by
  classical
  rw [mem_occFamilies] at hg
  have h1 : permFamily f 1 ∈ occFamilies n (occConf f) := permFamily_mem f 1
  rw [mem_occFamilies] at h1
  obtain ⟨σ, hσ⟩ := OccupationGeneral.exists_perm_comp (f := permFamily f 1) (g := g)
    (h1.trans hg.symm)
  refine ⟨σ, ?_⟩
  have hσ' : g = permFamily f 1 ∘ σ := hσ
  funext j
  apply Subtype.ext
  have hj := congrFun hσ' j
  have hv : (g j : ℕ) = (permFamily f 1 (σ j) : ℕ) := congrArg Subtype.val hj
  simpa [permFamily, Function.comp_apply] using hv.symm

/-- The permutation average of a pure basis tensor is a scalar multiple of the orbit sum
of its occupation configuration. -/
theorem sum_perm_purePow_eq (e : ℕ ≃ (Fin 99 →₀ ℕ)) {n : ℕ} (f : Fin n → ℕ) :
    (∑ σ : Equiv.Perm (Fin n),
      purePow Hs99 n (fun j => coreBasis e (f (σ j))))
      = ((Finset.univ.filter fun σ : Equiv.Perm (Fin n) =>
            permFamily f σ = permFamily f 1).card : ℂ) •
        orbitAlg e n (occConf f) := by
  classical
  let φ : Equiv.Perm (Fin n) → (Fin n → (occConf f).support) :=
    fun σ => permFamily f σ
  let stab : Finset (Equiv.Perm (Fin n)) :=
    Finset.univ.filter fun σ => φ σ = φ 1
  let T : (Fin n → (occConf f).support) → (Hs99.pow n).carrier :=
    fun g => purePow Hs99 n (fun j => coreBasis e ((g j : (occConf f).support) : ℕ))
  have hterm : ∀ σ : Equiv.Perm (Fin n),
      purePow Hs99 n (fun j => coreBasis e (f (σ j))) = T (φ σ) := fun σ => rfl
  have hmap : ∀ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))),
      φ σ ∈ occFamilies n (occConf f) := fun σ _ => permFamily_mem f σ
  have hcard : ∀ g ∈ occFamilies n (occConf f),
      (Finset.univ.filter fun σ : Equiv.Perm (Fin n) => φ σ = g).card = stab.card := by
    intro g hg
    obtain ⟨σ0, hσ0⟩ := exists_perm_permFamily_eq f hg
    have hfilt : (Finset.univ.filter fun σ : Equiv.Perm (Fin n) => φ σ = g) =
        (Finset.univ.filter fun σ : Equiv.Perm (Fin n) =>
          permFamily f σ = permFamily f σ0) := by
      simp only [φ, hσ0]
    rw [hfilt]
    exact card_filter_permFamily_eq f σ0
  calc
    (∑ σ : Equiv.Perm (Fin n),
        purePow Hs99 n (fun j => coreBasis e (f (σ j))))
        = ∑ σ : Equiv.Perm (Fin n), T (φ σ) := by
          simp only [hterm]
    _ = ∑ g ∈ occFamilies n (occConf f),
          ∑ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))).filter (fun σ => φ σ = g),
            T (φ σ) := by
          rw [Finset.sum_fiberwise_of_maps_to hmap]
    _ = ∑ g ∈ occFamilies n (occConf f), (stab.card : ℂ) • T g := by
          refine Finset.sum_congr rfl fun g hg => ?_
          have hconst : ∀ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))).filter
              (fun σ => φ σ = g), T (φ σ) = T g := by
            intro σ hσ
            have hσ' : φ σ = g := (Finset.mem_filter.mp hσ).2
            rw [hσ']
          rw [Finset.sum_congr rfl hconst, Finset.sum_const,
            ← Nat.cast_smul_eq_nsmul ℂ
              (Finset.univ.filter fun σ : Equiv.Perm (Fin n) => φ σ = g).card,
            hcard g hg]
    _ = (stab.card : ℂ) • ∑ g ∈ occFamilies n (occConf f), T g := by
          rw [Finset.smul_sum]
    _ = (stab.card : ℂ) • orbitAlg e n (occConf f) := rfl

theorem occWeightAt_ne_zero (n : ℕ) (α : Conf) (hpos : 0 < (occFamilies n α).card) :
    occWeightAt n α ≠ 0 := by
  have hsqrtpos : (0 : ℝ) < Real.sqrt ((occFamilies n α).card : ℝ) :=
    Real.sqrt_pos.mpr (by exact_mod_cast hpos)
  have hc : ((Real.sqrt ((occFamilies n α).card : ℝ) : ℝ) : ℂ) ≠ 0 := by
    simpa using hsqrtpos.ne'
  simp only [occWeightAt]
  exact inv_ne_zero hc

/-- The projected tensor basis vector is a scalar multiple of the occupation vector of its
occupation configuration. -/
theorem cbosonicProj_tensorBasis_eq_smul (e : ℕ ≃ (Fin 99 →₀ ℕ)) (n : ℕ) (f : Fin n → ℕ) :
    cbosonicProjCLM Hs99 n (tensorBasis e n f) =
      (((Fintype.card (Equiv.Perm (Fin n)) : ℂ))⁻¹ *
        ((Finset.univ.filter fun σ : Equiv.Perm (Fin n) =>
          permFamily f σ = permFamily f 1).card : ℂ) *
        (occWeightAt n (occConf f))⁻¹) •
      occSectorVecAt e n (occConf f) := by
  classical
  let α0 : Conf := occConf f
  let c : ℂ := ((Fintype.card (Equiv.Perm (Fin n)) : ℂ))⁻¹ *
    ((Finset.univ.filter fun σ : Equiv.Perm (Fin n) =>
      permFamily f σ = permFamily f 1).card : ℂ) *
    (occWeightAt n α0)⁻¹
  apply Subtype.ext
  have hlhs : ((cbosonicProjCLM Hs99 n (tensorBasis e n f) :
      sector (cbosonicProj Hs99 n)) : fockSector Hs99 n) =
      sectorEmb Hs99 n (bosonicProj Hs99 n
        (purePow Hs99 n (fun j => coreBasis e (f j)))) := by
    change cbosonicProj Hs99 n (tensorBasis e n f) = _
    rw [tensorBasis_eq_sectorEmb, cbosonicProj_sectorEmb]
  rw [hlhs]
  change sectorEmb Hs99 n (bosonicProj Hs99 n
      (purePow Hs99 n (fun j => coreBasis e (f j)))) =
    c • sectorEmb Hs99 n (occAlgVecAt e n α0)
  rw [← map_smul]
  have hinner : (bosonicProj Hs99 n (purePow Hs99 n (fun j => coreBasis e (f j)))) =
      c • occAlgVecAt e n α0 := by
    have hperm : ∀ σ : Equiv.Perm (Fin n),
        (permRep Hs99 n).act σ
            (purePow Hs99 n (fun j => coreBasis e (f j))) =
          purePow Hs99 n (fun j => coreBasis e (f (σ⁻¹ j))) := by
      intro σ
      rw [permRep_act, permOp_purePow]
      rfl
    have hsum : (∑ σ : Equiv.Perm (Fin n),
        (permRep Hs99 n).act σ (purePow Hs99 n (fun j => coreBasis e (f j)))) =
        ∑ σ : Equiv.Perm (Fin n),
          purePow Hs99 n (fun j => coreBasis e (f (σ j))) := by
      simp only [hperm]
      exact Fintype.sum_bijective (fun σ : Equiv.Perm (Fin n) => σ⁻¹)
        (Equiv.inv (Equiv.Perm (Fin n))).bijective _ _ (fun σ => rfl)
    rw [bosonicProj, UnitaryRep.avgProj_apply]
    simp only [hsum, sum_perm_purePow_eq e f]
    let w : ℂ := occWeightAt n α0
    have hw : w ≠ 0 := by
      refine occWeightAt_ne_zero n α0 ?_
      rw [← occDegree_occConf f]
      exact occFamilies_card_pos α0
    have hc : c * w =
        ((Fintype.card (Equiv.Perm (Fin n)) : ℂ))⁻¹ *
          (((Finset.univ.filter fun σ : Equiv.Perm (Fin n) =>
            permFamily f σ = permFamily f 1).card : ℂ)) := by
      simp only [c, w]
      field_simp [hw]
      exact div_self hw
    have hrhs : c • occAlgVecAt e n α0 =
        (c * w) • orbitAlg e n α0 := by
      rw [occAlgVecAt, smul_smul]
    rw [hrhs, hc, smul_smul]
  rw [hinner]

/-- The occupation vectors span a dense subspace of each symmetric sector. -/
theorem dense_span_occSectorVecAt (e : ℕ ≃ (Fin 99 →₀ ℕ)) (n : ℕ) :
    Dense ((Submodule.span ℂ (Set.range fun α : {α : Conf // occDegree α = n} =>
      occSectorVecAt e n α.1) : Submodule ℂ (sector (cbosonicProj Hs99 n))) :
        Set (sector (cbosonicProj Hs99 n))) := by
  classical
  let f : fockSector Hs99 n → sector (cbosonicProj Hs99 n) := cbosonicProjCLM Hs99 n
  have hsur : Function.Surjective f := by
    rintro ⟨y, x, rfl⟩
    exact ⟨x, rfl⟩
  have hcont : Continuous f := (cbosonicProjCLM Hs99 n).continuous
  have hfull : Dense ((Submodule.span ℂ (Set.range (tensorBasis e n)) :
      Submodule ℂ (fockSector Hs99 n)) : Set (fockSector Hs99 n)) := by
    rw [Submodule.dense_iff_topologicalClosure_eq_top]
    exact (tensorBasis e n).dense_span
  have hsub : f '' ((Submodule.span ℂ (Set.range (tensorBasis e n)) :
      Submodule ℂ (fockSector Hs99 n)) : Set (fockSector Hs99 n)) ⊆
      (Submodule.span ℂ (Set.range fun α : {α : Conf // occDegree α = n} =>
        occSectorVecAt e n α.1) :
          Submodule ℂ (sector (cbosonicProj Hs99 n))) := by
    rintro _ ⟨x, hx, rfl⟩
    refine Submodule.span_induction
      (p := fun x _ => f x ∈ Submodule.span ℂ
        (Set.range fun α : {α : Conf // occDegree α = n} =>
          occSectorVecAt e n α.1)) ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨g, rfl⟩
      change cbosonicProjCLM Hs99 n (tensorBasis e n g) ∈ _
      rw [cbosonicProj_tensorBasis_eq_smul e n g]
      exact Submodule.smul_mem _ _
        (Submodule.subset_span ⟨⟨occConf g, occDegree_occConf g⟩, rfl⟩)
    · change f 0 ∈ Submodule.span ℂ
        (Set.range fun α : {α : Conf // occDegree α = n} => occSectorVecAt e n α.1)
      rw [show f 0 = 0 from map_zero (cbosonicProjCLM Hs99 n)]
      exact Submodule.zero_mem _
    · intro x y _ _ hx hy
      rw [show f (x + y) = f x + f y from map_add (cbosonicProjCLM Hs99 n) x y]
      exact Submodule.add_mem _ hx hy
    · intro c x _ hx
      rw [show f (c • x) = c • f x from map_smul (cbosonicProjCLM Hs99 n) c x]
      exact Submodule.smul_mem _ c hx
  exact (hsur.denseRange.dense_image hcont hfull).mono hsub

/-- A finitely supported element of an `ℓ²` direct sum is the sum of its `single` terms. -/
theorem eq_sum_single_of_finite {x : hbosonicFock Hs99}
    (hfin : {n | (x : ∀ n : ℕ, sector (cbosonicProj Hs99 n)) n ≠ 0}.Finite) :
    x = ∑ n ∈ hfin.toFinset, lp.single 2 n (x n) := by
  classical
  refine lp.ext (funext fun m => ?_)
  simp only [lp.coeFn_sum, Finset.sum_apply]
  rw [Finset.sum_eq_single m]
  · simp only [lp.single_apply]
    rw [Pi.single_eq_same]
  · intro n _ hnm
    exact lp.single_apply_ne 2 n _ (j := m) hnm.symm
  · intro hm
    have hzero : (x : ∀ n : ℕ, sector (cbosonicProj Hs99 n)) m = 0 := by
      by_contra hne
      exact hm (hfin.mem_toFinset.mpr hne)
    rw [hzero]
    simp

/-- The degree-indexed occupation Fock vectors span a dense subspace of
`hbosonicFock Hs99`. -/
theorem dense_span_occFockFamily (e : ℕ ≃ (Fin 99 →₀ ℕ)) :
    (⊤ : Submodule ℂ (hbosonicFock Hs99)) ≤
      (Submodule.span ℂ (Set.range (occFockFamily e))).topologicalClosure := by
  classical
  let D : ∀ n : ℕ, Submodule ℂ (sector (cbosonicProj Hs99 n)) :=
    fun n => Submodule.span ℂ (Set.range fun α : {α : Conf // occDegree α = n} =>
      occSectorVecAt e n α.1)
  have hDdense : Dense ((dsCore D : Submodule ℂ (hbosonicFock Hs99)) :
      Set (hbosonicFock Hs99)) :=
    dsCore_dense (fun n => dense_span_occSectorVecAt e n)
  have hDsub : dsCore D ≤ Submodule.span ℂ (Set.range (occFockFamily e)) := by
    intro x hx
    obtain ⟨hfin, hD⟩ := mem_dsCore.mp hx
    rw [eq_sum_single_of_finite hfin]
    refine Submodule.sum_mem _ fun n _ => ?_
    have hsingle : ∀ y ∈ D n,
        lp.single 2 n y ∈ Submodule.span ℂ (Set.range (occFockFamily e)) := by
      intro y hy
      refine Submodule.span_induction
        (p := fun y _ => lp.single 2 n y ∈
          Submodule.span ℂ (Set.range (occFockFamily e))) ?_ ?_ ?_ ?_ hy
      · rintro _ ⟨α, rfl⟩
        exact Submodule.subset_span ⟨⟨n, α⟩, rfl⟩
      · change lp.single 2 n 0 ∈ Submodule.span ℂ (Set.range (occFockFamily e))
        rw [lp.single_zero]
        exact Submodule.zero_mem _
      · intro a b _ _ ha hb
        rw [lp.single_add]
        exact Submodule.add_mem _ ha hb
      · intro c a _ ha
        rw [lp.single_smul]
        exact Submodule.smul_mem _ c ha
    exact hsingle (x n) (hD n)
  intro x _
  exact closure_mono hDsub (hDdense x)

/-- The countable occupation Hilbert basis of the complete bosonic Fock space. -/
def occFockBasis (e : ℕ ≃ (Fin 99 →₀ ℕ)) :
    HilbertBasis Conf ℂ (hbosonicFock Hs99) :=
  reindexBasis
    (HilbertBasis.mk (orthonormal_occFockFamily e) (dense_span_occFockFamily e))
    occIndexEquiv

@[simp] theorem occFockBasis_apply (e : ℕ ≃ (Fin 99 →₀ ℕ)) (α : Conf) :
    occFockBasis e α = occFockVecAt e (occDegree α) α := by
  simp [occFockBasis, reindexBasis_apply, occFockFamily, occIndexEquiv]

/-- **The occupation/Fock isometry** on the book's countable occupation space:
`Fock = ℓ²(Conf)` is isometrically equivalent to the complete symmetric Fock space
`hbosonicFock Hs99`. -/
def fockEquivHbosonicFock (e : ℕ ≃ (Fin 99 →₀ ℕ)) :
    Fock ≃ₗᵢ[ℂ] hbosonicFock Hs99 :=
  (occFockBasis e).repr.symm

end
end BookProof.YangMillsFockOccupation
