import Mathlib
import BookProof.Qym.ChapterYangMillsFockOccupation
import BookProof.Qym.ChapterYangMillsSecondQuantizationSum

/-!
# The non-diagonal `dΓ(A)` lift on the completed bosonic Fock space

This module extends `ChapterYangMillsFockOccupation` with the naturality of the
countable occupation/Fock isometry under the non-diagonal sum form `dΓ(A)`.
It identifies the finite-occupation domain `lpFiniteModes Conf` with the
symmetric-Fock core domain and proves that the occupation operator
`dGammaOp (ymFockCol e fabc)` is transported by `fockEquivHbosonicFock e` to the
completed bosonic Fock operator `hbosonicFockOp Hs99 D99 (A99 fabc)`.

Everything here is `sorry`-free and `axiom`-free.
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
open BookProof.NavierStokesFlow
open BookProof.FarisLavine BookProof.YangMillsNonAbelianEsa
open BookProof.SecondQuantSum BookProof.YangMillsHermite BookProof.YangMillsCoreComparison
open BookProof.HermiteGalerkin BookProof.GraphCore BookProof.YangMillsBandBounds

noncomputable section

attribute [local instance] Classical.propDecidable

/-! ## The core and the one-particle matrix -/

theorem coreBasis_mem_D99 (e : ℕ ≃ (Fin 99 →₀ ℕ)) (k : ℕ) :
    coreBasis (d := 99) e k ∈ D99 := by
  have h := finiteModeDomain_coreBasis (d := 99) e
  change coreBasis (d := 99) e k ∈ polyGaussCore (d := 99)
  rw [← h]
  exact Submodule.subset_span ⟨k, rfl⟩

theorem purePow_inclPow :
    ∀ (n : ℕ) (a : Fin n → D99),
      inclPow Hs99 D99 n (purePow (domSpace Hs99 D99) n a)
        = purePow Hs99 n (fun j => (a j : Hs99)) := by
  intro n
  induction n with
  | zero =>
      intro a
      rfl
  | succ n ih =>
      intro a
      rw [purePow_succ, purePow_succ, inclPow_tmul]
      congr 1
      exact ih (Fin.tail a)

theorem occAlgVecAt_mem_sectorDom (e : ℕ ≃ (Fin 99 →₀ ℕ)) (n : ℕ) (α : Conf) :
    occAlgVecAt e n α ∈ sectorDom Hs99 D99 n := by
  rw [occAlgVecAt, orbitAlg]
  refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun f _ => ?_)
  rw [sectorDom, LinearMap.mem_range]
  refine ⟨purePow (domSpace Hs99 D99) n
      (fun j => ⟨coreBasis (d := 99) e ((f j : α.support) : ℕ),
        coreBasis_mem_D99 e _⟩), ?_⟩
  exact purePow_inclPow n (fun j => ⟨coreBasis (d := 99) e ((f j : α.support) : ℕ),
    coreBasis_mem_D99 e _⟩)

theorem occSectorVecAt_coe_mem_fockSectorDom (e : ℕ ≃ (Fin 99 →₀ ℕ)) (n : ℕ) (α : Conf) :
    (occSectorVecAt e n α : fockSector Hs99 n) ∈ fockSectorDom Hs99 D99 n := by
  rw [fockSectorDom]
  have h := mem_pushDom (sectorEmb Hs99 n)
    ⟨occAlgVecAt e n α, occAlgVecAt_mem_sectorDom e n α⟩
  simpa [occSectorVecAt] using h

theorem occFockVecAt_mem_hbosonicFockDom (e : ℕ ≃ (Fin 99 →₀ ℕ)) (n : ℕ) (α : Conf) :
    occFockVecAt e n α ∈ hbosonicFockDom Hs99 D99 := by
  rw [hbosonicFockDom, occFockVecAt]
  exact single_mem_dsCore
    (D := fun n => redDom (cbosonicProj Hs99 n) (fockSectorDom Hs99 D99 n)) n
    ⟨occSectorVecAt e n α, occSectorVecAt_coe_mem_fockSectorDom e n α⟩

def coreRepBasisD99 (e : ℕ ≃ (Fin 99 →₀ ℕ)) : CoreRep 99 D99 where
  equiv := (coreRepBasis e).equiv.trans
    (LinearEquiv.ofEq _ _ (finiteModeDomain_coreBasis (d := 99) e))
  coe_equiv := fun p => (coreRepBasis e).coe_equiv p

theorem op_coreRepBasisD99_coe (e : ℕ ≃ (Fin 99 →₀ ℕ))
    (T : Module.End ℂ (MvPolynomial (Fin 99) ℂ))
    (x : finiteModeDomain (coreBasis (d := 99) e)) :
    (((coreRepBasisD99 e).op T
        (⟨(x : L2d 99), by
          change (x : L2d 99) ∈ polyGaussCore (d := 99)
          rw [← finiteModeDomain_coreBasis (d := 99) e]
          exact x.2⟩ : D99)) : L2d 99)
      = (((coreRepBasis e).op T x : finiteModeDomain (coreBasis (d := 99) e)) :
          L2d 99) := by
  rw [CoreRep.coe_op, CoreRep.coe_op]
  rfl

set_option maxHeartbeats 1000000 in
-- unfolding the core representation transport needs more than the default budget
theorem A99_eq_ymOnePart_coe (e : ℕ ≃ (Fin 99 →₀ ℕ))
    (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) (x : finiteModeDomain (coreBasis (d := 99) e)) :
    A99 fabc (⟨(x : L2d 99), by
      change (x : L2d 99) ∈ polyGaussCore (d := 99)
      rw [← finiteModeDomain_coreBasis (d := 99) e]
      exact x.2⟩ : D99)
      = (ymOnePart e fabc x : L2d 99) := by
  rw [coe_ymOnePart]
  have hA : A99 fabc = D99.subtype.comp ((coreRepPoly 99).op (ymPoly fabc)) := by
    simpa [A99] using ymHamiltonian_eq_subtype_comp_op (D := D99)
      (coreRepPoly 99) fabc
  rw [hA]
  change (((coreRepPoly 99).op (ymPoly fabc)
      ⟨(x : L2d 99), _⟩ : D99) : L2d 99) = _
  rw [Subsingleton.elim (coreRepPoly 99) (coreRepBasisD99 e)]
  rw [ymHamiltonian_eq_subtype_comp_op (D := finiteModeDomain (coreBasis (d := 99) e))
    (coreRepBasis e) fabc]
  exact op_coreRepBasisD99_coe e (ymPoly fabc) x

theorem opCol_expand {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (b : HilbertBasis ℕ ℂ F) (A : finiteModeDomain b →ₗ[ℂ] finiteModeDomain b) (k : ℕ) :
    (∑ j ∈ (opCol b A k).support, (opCol b A k j) • b j)
      = ((A ⟨b k, Submodule.subset_span ⟨k, rfl⟩⟩ : finiteModeDomain b) : F) := by
  classical
  set y : F := ((A ⟨b k, Submodule.subset_span ⟨k, rfl⟩⟩ : finiteModeDomain b) : F) with hy
  have hyM : y ∈ finiteModeDomain b := by
    rw [hy]
    exact (A ⟨b k, Submodule.subset_span ⟨k, rfl⟩⟩).2
  have hrep : ∀ j : ℕ, b.repr y j = opCol b A k j := by
    intro j
    rw [HilbertBasis.repr_apply_apply, opCol_apply]
  have hsum : HasSum (fun j : ℕ => opCol b A k j • b j) y := by
    have h := b.hasSum_repr y
    simpa only [hrep] using h
  rw [← hsum.tsum_eq]
  exact (tsum_eq_sum (s := (opCol b A k).support) fun j hj => by
    rw [Finsupp.notMem_support_iff.mp hj, zero_smul]).symm

noncomputable def A99Ext (_e : ℕ ≃ (Fin 99 →₀ ℕ))
    (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) : Hs99.carrier →ₗ[ℂ] Hs99.carrier :=
  Classical.choose (LinearMap.exists_extend (A99 fabc))

theorem A99Ext_apply_D99 (e : ℕ ≃ (Fin 99 →₀ ℕ))
    (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) (x : D99) :
    A99Ext e fabc (x : Hs99.carrier) = A99 fabc x := by
  have hspec := Classical.choose_spec (LinearMap.exists_extend (A99 fabc))
  exact congrArg (fun g : D99 →ₗ[ℂ] Hs99.carrier => g x) hspec

theorem A99Ext_coreBasis_eq_sum (e : ℕ ≃ (Fin 99 →₀ ℕ))
    (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) (k : ℕ) :
    A99Ext e fabc (coreBasis (d := 99) e k) =
      ∑ j ∈ (ymFockCol e fabc k).support,
        (ymFockCol e fabc k j) • coreBasis (d := 99) e j := by
  change A99Ext e fabc ((⟨coreBasis (d := 99) e k, coreBasis_mem_D99 e k⟩ : D99) :
    Hs99.carrier) = _
  rw [A99Ext_apply_D99]
  have hk : coreBasis (d := 99) e k ∈ finiteModeDomain (coreBasis (d := 99) e) :=
    Submodule.subset_span ⟨k, rfl⟩
  have hcoeeq : A99 fabc ⟨coreBasis (d := 99) e k, coreBasis_mem_D99 e k⟩ =
      (ymOnePart e fabc ⟨coreBasis (d := 99) e k, hk⟩ : L2d 99) := by
    simpa using A99_eq_ymOnePart_coe e fabc ⟨coreBasis (d := 99) e k, hk⟩
  rw [hcoeeq]
  simpa [ymFockCol] using
    (opCol_expand (coreBasis (d := 99) e) (ymOnePart e fabc) k).symm

/-! ## The coordinate formula for the occupation second quantization -/

/-- The algebraic Fock basis vector at the configuration `α`. -/
def basisVec (α : Conf) : FockAlg := Finsupp.single α (1 : ℂ)

theorem modes_basisVec (α : Conf) : modes (basisVec α) = α.support := by
  classical
  ext k
  simp only [modes, basisVec, Finsupp.support_single_ne_zero _ one_ne_zero,
    Finset.mem_singleton, Finset.mem_biUnion]
  constructor
  · rintro ⟨β, hβ, hk⟩
    rwa [hβ] at hk
  · intro hk
    exact ⟨α, rfl, hk⟩

theorem creA_single_basis_coord (j : ℕ) (β : Conf) (c : ℂ) (γ : Conf) :
    creA j (Finsupp.single β c) γ =
      if γ = up j β then c * ((Real.sqrt ((β j : ℝ) + 1) : ℝ) : ℂ) else 0 := by
  rw [creA_single]
  simp only [Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul]
  by_cases h : γ = up j β
  · subst h
    simp
  · rw [if_neg h]
    have h' : up j β ≠ γ := fun he => h he.symm
    rw [if_neg h']
    ring

theorem creVec_single_basis_coord (v : ℕ →₀ ℂ) (β : Conf) (c : ℂ) (γ : Conf) :
    creVec v (Finsupp.single β c) γ =
      ∑ j ∈ v.support, v j *
        (if γ = up j β then c * ((Real.sqrt ((β j : ℝ) + 1) : ℝ) : ℂ) else 0) := by
  rw [creVec_apply]
  simp only [Finsupp.finset_sum_apply, Finsupp.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [creA_single_basis_coord]

theorem dGamma_basisVec_apply (col : ℕ → (ℕ →₀ ℂ)) (α γ : Conf) :
    dGamma col (basisVec α) γ =
      ∑ k ∈ α.support, ∑ j ∈ (col k).support,
        if γ = up j (dn k α) then
          ((Real.sqrt ((α k : ℝ)) : ℝ) : ℂ) *
            ((Real.sqrt (((dn k α) j : ℝ) + 1) : ℝ) : ℂ) * col k j
        else 0 := by
  classical
  have hK : modes (basisVec α) ⊆ α.support := by rw [modes_basisVec]
  rw [dGamma_eq_sum col hK]
  simp only [Finsupp.finset_sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [basisVec, annA_single]
  simp only [one_smul]
  rw [creVec_single_basis_coord]
  -- pull the fixed scalar factor out of each term and reorder
  have hterm : ∀ j ∈ (col k).support,
      col k j *
        (if γ = up j (dn k α) then
          ((Real.sqrt ((α k : ℝ)) : ℝ) : ℂ) *
            ((Real.sqrt (((dn k α) j : ℝ) + 1) : ℝ) : ℂ) else 0)
      = (if γ = up j (dn k α) then
          ((Real.sqrt ((α k : ℝ)) : ℝ) : ℂ) *
            ((Real.sqrt (((dn k α) j : ℝ) + 1) : ℝ) : ℂ) * col k j
        else 0) := by
    intro j _
    by_cases h : γ = up j (dn k α)
    · simp [h]
      ring
    · simp [h]
  rw [Finset.sum_congr rfl hterm]

theorem inner_orbitAlg_purePow_label (e : ℕ ≃ (Fin 99 →₀ ℕ)) (n : ℕ) (γ : Conf)
    (h : Fin n → ℕ) :
    (inner ℂ (orbitAlg e n γ)
      (purePow Hs99 n (fun i => coreBasis (d := 99) e (h i))) : ℂ)
    = if occFun h = fun i => (γ i : ℕ) then 1 else 0 := by
  classical
  have hterm : ∀ g : Fin n → γ.support,
      (inner ℂ (purePow Hs99 n
          (fun i => coreBasis (d := 99) e ((g i : γ.support) : ℕ)))
        (purePow Hs99 n (fun i => coreBasis (d := 99) e (h i))) : ℂ)
      = if (fun i => ((g i : γ.support) : ℕ)) = h then 1 else 0 := by
    intro g
    rw [inner_purePow_coreBasis]
  unfold orbitAlg
  rw [sum_inner]
  rw [Finset.sum_congr rfl (fun g _ => hterm g)]
  by_cases hcond : occFun h = fun i => (γ i : ℕ)
  · rw [if_pos hcond]
    have hmem : ∀ i : Fin n, h i ∈ γ.support := by
      intro i
      rw [Finsupp.mem_support_iff]
      have hpos : 0 < occFun h (h i) := by
        rw [occFun]
        exact Finset.card_pos.mpr ⟨i, by simp⟩
      have hv := congrFun hcond (h i)
      omega
    let g0 : Fin n → γ.support := fun i => ⟨h i, hmem i⟩
    have hg0mem : g0 ∈ occFamilies n γ := by
      rw [mem_occFamilies]
      funext i
      calc occFun g0 i = occFun h (i : ℕ) := by
            unfold occFun
            congr 1
            ext j
            simp [g0, Subtype.ext_iff]
        _ = γ (i : ℕ) := congrFun hcond (i : ℕ)
    rw [Finset.sum_eq_single g0]
    · have : (fun i => ((g0 i : γ.support) : ℕ)) = h := rfl
      rw [if_pos this]
    · intro g _ hne
      rw [if_neg]
      intro heq
      apply hne
      funext i
      apply Subtype.ext
      exact congrFun heq i
    · intro hnot
      exact absurd hg0mem hnot
  · rw [if_neg hcond]
    refine Finset.sum_eq_zero fun g hg => ?_
    rw [if_neg]
    intro heq
    apply hcond
    have hgocc := mem_occFamilies.mp hg
    have hcoeeq : ∀ i : ℕ, occFun (fun j => ((g j : γ.support) : ℕ)) i = γ i := by
      intro i
      by_cases hi : i ∈ γ.support
      · have h1 : occFun (fun j => ((g j : γ.support) : ℕ)) i = occFun g ⟨i, hi⟩ := by
          unfold occFun
          congr 1
          ext j
          simp [Subtype.ext_iff]
        rw [h1, congrFun hgocc ⟨i, hi⟩]
      · have hzero : occFun (fun j => ((g j : γ.support) : ℕ)) i = 0 := by
          rw [occFun]
          refine Finset.card_eq_zero.mpr ?_
          rw [Finset.filter_eq_empty_iff]
          intro j _ hxj
          have hsupp : ((g j : γ.support) : ℕ) ∈ γ.support := (g j).property
          rw [hxj] at hsupp
          exact hi hsupp
        rw [hzero, Finsupp.notMem_support_iff.mp hi]
    funext i
    calc occFun h i = occFun (fun j => ((g j : γ.support) : ℕ)) i := by rw [heq]
      _ = γ i := hcoeeq i

theorem occFun_coe_family {n : ℕ} {α : Conf} {f : Fin n → α.support}
    (hf : f ∈ occFamilies n α) :
    occFun (fun i => ((f i : α.support) : ℕ)) = fun i => α i := by
  classical
  funext i
  by_cases hi : i ∈ α.support
  · have h1 : occFun (fun j => ((f j : α.support) : ℕ)) i = occFun f ⟨i, hi⟩ := by
      unfold occFun
      congr 1
      ext j
      simp [Subtype.ext_iff]
    rw [h1]
    have := congrFun (mem_occFamilies.mp hf) ⟨i, hi⟩
    simpa using this
  · have hzero : occFun (fun j => ((f j : α.support) : ℕ)) i = 0 := by
      unfold occFun
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro j _ hxj
      have hsupp : ((f j : α.support) : ℕ) ∈ α.support := (f j).property
      change ((f j : α.support) : ℕ) = i at hxj
      rw [hxj] at hsupp
      exact hi hsupp
    rw [hzero, Finsupp.notMem_support_iff.mp hi]

theorem occFun_update_ne {n : ℕ} (h : Fin n → ℕ) (p : Fin n) (k : ℕ) (hp : h p = k)
    {j : ℕ} (hjk : j ≠ k) (i : ℕ) :
    occFun (Function.update h p j) i =
      if i = j then occFun h i + 1
      else if i = k then occFun h i - 1
      else occFun h i := by
  classical
  unfold occFun
  by_cases hij : i = j
  · subst i
    rw [if_pos rfl]
    have hfilter : (Finset.univ.filter fun t : Fin n =>
        Function.update h p j t = j) =
        insert p (Finset.univ.filter fun t : Fin n => h t = j) := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      by_cases ht : t = p
      · subst t
        simp [Function.update_self, hp]
      · simp [ht]
    have hpnot : p ∉ Finset.univ.filter fun t : Fin n => h t = j := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hp]
      exact fun hkj => hjk hkj.symm
    rw [hfilter, Finset.card_insert_of_notMem hpnot]
  · rw [if_neg hij]
    by_cases hik : i = k
    · subst i
      rw [if_pos rfl]
      have hfilter : (Finset.univ.filter fun t : Fin n =>
          Function.update h p j t = k) =
          (Finset.univ.filter fun t : Fin n => h t = k).erase p := by
        ext t
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
        by_cases ht : t = p
        · subst t
          rw [Function.update_self, hp]
          constructor
          · intro hjk'; exact absurd hjk' hjk
          · intro hcon; exact absurd rfl hcon.1
        · simp [ht]
      have hpmem : p ∈ Finset.univ.filter fun t : Fin n => h t = k := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact hp
      rw [hfilter, Finset.card_erase_of_mem hpmem]
    · rw [if_neg hik]
      have hfilter : (Finset.univ.filter fun t : Fin n =>
          Function.update h p j t = i) =
          (Finset.univ.filter fun t : Fin n => h t = i) := by
        ext t
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases ht : t = p
        · subst t
          rw [Function.update_self, hp]
          constructor
          · intro hji
            exact absurd hji.symm hij
          · intro hki
            exact absurd hki.symm hik
        · simp only [Function.update_of_ne ht]
      rw [hfilter]

theorem occFun_update_eq_iff (f : Fin n → α.support) (hf : f ∈ occFamilies n α)
    (p : Fin n) (j : ℕ) (γ : Conf) :
    (occFun (Function.update (fun i => ((f i : α.support) : ℕ)) p j)
        = fun i => (γ i : ℕ))
      ↔ γ = up j (dn ((f p : α.support) : ℕ) α) := by
  classical
  set k : ℕ := ((f p : α.support) : ℕ) with hkdef
  have hk : k ∈ α.support := by rw [hkdef]; exact (f p).property
  have hkpos : 0 < α k := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hk)
  have hfold := occFun_coe_family hf
  by_cases hjk : j = k
  · subst k
    have hupd : Function.update (fun i => ((f i : α.support) : ℕ)) p j =
        fun i => ((f i : α.support) : ℕ) := by
      funext t
      by_cases ht : t = p
      · subst t
        simp only [Function.update_self]
        exact hjk
      · simp [Function.update, ht]
    have hkposj : 0 < α j := by simpa [hjk] using hkpos
    have hαeq : up j (dn ((f p : α.support) : ℕ) α) = α := by
      rw [← hjk]
      exact up_dn j (by omega)
    constructor
    · intro h
      rw [hupd, hfold] at h
      have hγα : γ = α := by
        apply Finsupp.ext
        intro i
        exact (congrFun h i).symm
      rw [hγα, hαeq]
    · intro h
      rw [hαeq] at h
      rw [hupd, hfold, h]
  · have hjk' : j ≠ k := hjk
    set hcoef : Fin n → ℕ := fun i => ((f i : α.support) : ℕ) with hcoefdef
    have hpcoef : hcoef p = k := hkdef
    have hcoord : ∀ i : ℕ, (up j (dn k α)) i =
        if i = j then α i + 1 else if i = k then α i - 1 else α i := by
      intro i
      by_cases hij : i = j
      · subst i
        rw [if_pos rfl, up_self, dn_of_ne _ hjk]
      · rw [if_neg hij]
        by_cases hik : i = k
        · subst i
          rw [if_pos rfl, up_of_ne _ (fun h => hjk h.symm), dn_self]
        · rw [if_neg hik, up_of_ne _ hij, dn_of_ne _ hik]
    constructor
    · intro h
      apply Finsupp.ext
      intro i
      have hi := congrFun h i
      have hstep := occFun_update_ne hcoef p k hpcoef hjk' i
      have hval : occFun hcoef i = α i := congrFun hfold i
      rw [hstep, hval] at hi
      rw [hcoord i]
      by_cases hij : i = j
      · rw [if_pos hij]
        rw [if_pos hij] at hi
        exact hi.symm
      · rw [if_neg hij]
        rw [if_neg hij] at hi
        by_cases hik : i = k
        · rw [if_pos hik]
          rw [if_pos hik] at hi
          exact hi.symm
        · rw [if_neg hik]
          rw [if_neg hik] at hi
          exact hi.symm
    · intro h
      funext i
      have hstep := occFun_update_ne hcoef p k hpcoef hjk' i
      have hval : occFun hcoef i = α i := congrFun hfold i
      rw [hstep, hval]
      rw [h]
      exact (hcoord i).symm

theorem dGammaSum_A99Ext_purePow_coreBasis (e : ℕ ≃ (Fin 99 →₀ ℕ))
    (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) (n : ℕ) (f : Fin n → ℕ) :
    dGammaSum Hs99 (A99Ext e fabc) n
        (purePow Hs99 n (fun i => coreBasis (d := 99) e (f i)))
      = ∑ p : Fin n, ∑ j ∈ (ymFockCol e fabc (f p)).support,
          (ymFockCol e fabc (f p) j) •
            purePow Hs99 n (Function.update (fun i => coreBasis (d := 99) e (f i))
              p (coreBasis (d := 99) e j)) := by
  classical
  rw [dGammaSum_purePow]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [A99Ext_coreBasis_eq_sum]
  let T : Hs99.carrier →ₗ[ℂ] (Hs99.pow n).carrier :=
    purePowUpdate Hs99 (fun i => coreBasis (d := 99) e (f i)) p
  change T (∑ j ∈ (ymFockCol e fabc (f p)).support,
      (ymFockCol e fabc (f p) j) • coreBasis (d := 99) e j) = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul]
  rfl

theorem inner_orbitAlg_dGammaSum_purePow (e : ℕ ≃ (Fin 99 →₀ ℕ))
    (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) (n : ℕ) (γ : Conf) (h : Fin n → ℕ) :
    (inner ℂ (orbitAlg e n γ)
        (dGammaSum Hs99 (A99Ext e fabc) n
          (purePow Hs99 n (fun i => coreBasis (d := 99) e (h i)))) : ℂ)
      = ∑ p : Fin n, ∑ j ∈ (ymFockCol e fabc (h p)).support,
          if occFun (Function.update h p j) = fun i => (γ i : ℕ) then
            (ymFockCol e fabc (h p) j) else 0 := by
  classical
  rw [dGammaSum_A99Ext_purePow_coreBasis]
  rw [inner_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [inner_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hupd : Function.update (fun i => coreBasis (d := 99) e (h i))
        p (coreBasis (d := 99) e j)
      = fun i => coreBasis (d := 99) e ((Function.update h p j) i) := by
    funext i
    by_cases hi : i = p
    · subst i; simp
    · simp [Function.update, hi]
  rw [hupd]
  rw [inner_smul_right]
  rw [inner_orbitAlg_purePow_label]
  by_cases hcond : occFun (Function.update h p j) = fun i => (γ i : ℕ)
  · rw [if_pos hcond, if_pos hcond, mul_one]
  · rw [if_neg hcond, if_neg hcond, mul_zero]

theorem sum_fiber_positions_coord {n : ℕ} {α : Conf} {f : Fin n → α.support}
    (hf : f ∈ occFamilies n α) (G : ℕ → ℂ) :
    (∑ p : Fin n, G ((f p : α.support) : ℕ))
      = ∑ k ∈ α.support, ((α k : ℕ) : ℂ) * G k := by
  classical
  have hmap : ∀ p ∈ (Finset.univ : Finset (Fin n)),
      ((f p : α.support) : ℕ) ∈ α.support := fun p _ => (f p).property
  rw [← Finset.sum_fiberwise_of_maps_to hmap]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hconst : ∀ p ∈ (Finset.univ : Finset (Fin n)).filter
      (fun p => ((f p : α.support) : ℕ) = k), G ((f p : α.support) : ℕ) = G k := by
    intro p hp
    rw [(Finset.mem_filter.mp hp).2]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
  have hcard : ((Finset.univ : Finset (Fin n)).filter
      (fun p => ((f p : α.support) : ℕ) = k)).card = α k := by
    have h1 := card_filter_coe_eq_occFun f ⟨k, hk⟩
    have h2 := congrFun (mem_occFamilies.mp hf) ⟨k, hk⟩
    rw [h1]
    simp [h2]
  rw [hcard]

theorem inner_orbitAlg_dGammaSum_orbitAlg (e : ℕ ≃ (Fin 99 →₀ ℕ))
    (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) (n : ℕ) (α γ : Conf) :
    (inner ℂ (orbitAlg e n γ)
        (dGammaSum Hs99 (A99Ext e fabc) n (orbitAlg e n α)) : ℂ)
      = ((occFamilies n α).card : ℂ) *
          ∑ k ∈ α.support, ((α k : ℕ) : ℂ) *
            ∑ j ∈ (ymFockCol e fabc k).support,
              if γ = up j (dn k α) then (ymFockCol e fabc k j) else 0 := by
  classical
  have hsecond : dGammaSum Hs99 (A99Ext e fabc) n (orbitAlg e n α) =
      ∑ f ∈ occFamilies n α, dGammaSum Hs99 (A99Ext e fabc) n
        (purePow Hs99 n (fun i => coreBasis (d := 99) e ((f i : α.support) : ℕ))) := by
    rw [orbitAlg, map_sum]
  rw [hsecond, inner_sum]
  have hterm : ∀ f ∈ occFamilies n α,
      (inner ℂ (orbitAlg e n γ)
        (dGammaSum Hs99 (A99Ext e fabc) n
          (purePow Hs99 n (fun i => coreBasis (d := 99) e ((f i : α.support) : ℕ)))) : ℂ)
        = ∑ p : Fin n, ∑ j ∈ (ymFockCol e fabc ((f p : α.support) : ℕ)).support,
            if γ = up j (dn ((f p : α.support) : ℕ) α) then
              (ymFockCol e fabc ((f p : α.support) : ℕ) j) else 0 := by
    intro f hf
    rw [inner_orbitAlg_dGammaSum_purePow]
    refine Finset.sum_congr rfl fun p _ => ?_
    refine Finset.sum_congr rfl fun j _ => ?_
    have hiff := occFun_update_eq_iff f hf p j γ
    by_cases hc : γ = up j (dn ((f p : α.support) : ℕ) α)
    · have hc' : occFun (Function.update (fun i => ((f i : α.support) : ℕ)) p j)
          = fun i => (γ i : ℕ) := hiff.mpr hc
      rw [if_pos hc, if_pos hc']
    · have hc' : ¬ (occFun (Function.update (fun i => ((f i : α.support) : ℕ)) p j)
          = fun i => (γ i : ℕ)) := fun h => hc (hiff.mp h)
      rw [if_neg hc, if_neg hc']
  rw [Finset.sum_congr rfl hterm]
  have hgroup : ∀ f ∈ occFamilies n α,
      (∑ p : Fin n, ∑ j ∈ (ymFockCol e fabc ((f p : α.support) : ℕ)).support,
        if γ = up j (dn ((f p : α.support) : ℕ) α) then
          (ymFockCol e fabc ((f p : α.support) : ℕ) j) else 0)
        = ∑ k ∈ α.support, ((α k : ℕ) : ℂ) *
            ∑ j ∈ (ymFockCol e fabc k).support,
              if γ = up j (dn k α) then (ymFockCol e fabc k j) else 0 := by
    intro f hf
    exact sum_fiber_positions_coord hf (fun k =>
      ∑ j ∈ (ymFockCol e fabc k).support,
        if γ = up j (dn k α) then (ymFockCol e fabc k j) else 0)
  rw [Finset.sum_congr rfl hgroup]
  rw [Finset.sum_const, nsmul_eq_mul]

theorem occDegree_eq_finsupp_sum (α : Conf) :
    occDegree α = α.sum (fun _ n => n) := by
  simp [occDegree, Finsupp.sum]

theorem occDegree_dn (α : Conf) (k : ℕ) :
    occDegree (dn k α) + α k = occDegree α + (α k - 1) := by
  have h := Finsupp.sum_update_add α k (α k - 1) (fun _ n => n)
    (by intro i; rfl) (by intro i a b; rfl)
  change occDegree (dn k α) + α k = occDegree α + (α k - 1)
  rw [occDegree_eq_finsupp_sum, occDegree_eq_finsupp_sum]
  exact h

theorem occDegree_up (α : Conf) (j : ℕ) :
    occDegree (up j α) + α j = occDegree α + (α j + 1) := by
  have h := Finsupp.sum_update_add α j (α j + 1) (fun _ n => n)
    (by intro i; rfl) (by intro i a b; rfl)
  change occDegree (up j α) + α j = occDegree α + (α j + 1)
  rw [occDegree_eq_finsupp_sum, occDegree_eq_finsupp_sum]
  exact h

theorem occDegree_up_dn {α : Conf} {k j : ℕ} (hk : 0 < α k) :
    occDegree (up j (dn k α)) = occDegree α := by
  have h1 := occDegree_dn α k
  have h2 := occDegree_up (dn k α) j
  omega

theorem card_occFamilies_mul_prod_factorial (α : Conf) :
    (occFamilies (occDegree α) α).card *
        (∏ i : α.support, Nat.factorial (α (i : ℕ)))
      = Nat.factorial (occDegree α) := by
  classical
  have hf : occFamilies (occDegree α) α =
      fib (occDegree α) (fun i : α.support => α (i : ℕ)) := by
    ext f
    simp [occFamilies, fib]
  rw [hf]
  obtain ⟨f₀, hf₀⟩ := occFamilies_nonempty α
  have hf₀' : occFun f₀ = fun i : α.support => α (i : ℕ) :=
    mem_occFamilies.mp hf₀
  exact card_fib_mul_prod_factorial (n := occDegree α)
    (k := fun i : α.support => α (i : ℕ)) hf₀'

theorem prod_factorial_up_dn_mul (α : Conf) {k j : ℕ} (hk : k ∈ α.support)
    (hjk : j ≠ k) :
    (∏ i ∈ insert j α.support, Nat.factorial ((up j (dn k α)) i)) * α k
      = (∏ i ∈ insert j α.support, Nat.factorial (α i)) * (α j + 1) := by
  classical
  set γ : Conf := up j (dn k α) with hγdef
  change (∏ i ∈ insert j α.support, Nat.factorial (γ i)) * α k
      = (∏ i ∈ insert j α.support, Nat.factorial (α i)) * (α j + 1)
  have hkpos : 0 < α k := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hk)
  have hjk' : k ≠ j := fun h => hjk h.symm
  have hS : j ∈ insert j α.support := Finset.mem_insert_self j α.support
  have hkinS : k ∈ insert j α.support := Finset.mem_insert_of_mem hk
  have hkinErase : k ∈ (insert j α.support).erase j :=
    Finset.mem_erase.mpr ⟨hjk', hkinS⟩
  let R : Finset ℕ := ((insert j α.support).erase j).erase k
  have hγj : γ j = α j + 1 := by
    rw [hγdef]
    simp [up_self, dn_of_ne _ hjk]
  have hRprod : (∏ i ∈ R, Nat.factorial (γ i))
      = ∏ i ∈ R, Nat.factorial (α i) := by
    refine Finset.prod_congr rfl fun i hi => ?_
    have hi_notk : i ≠ k := (Finset.mem_erase.mp hi).1
    have hi_notj : i ≠ j := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
    have hγi : γ i = α i := by
      rw [hγdef, up_of_ne _ hi_notj, dn_of_ne _ hi_notk]
    rw [hγi]
  have hprodγ : (∏ i ∈ insert j α.support, Nat.factorial (γ i))
      = Nat.factorial (γ j) * (Nat.factorial (γ k) * ∏ i ∈ R, Nat.factorial (γ i)) := by
    rw [← Finset.mul_prod_erase (insert j α.support) (fun i => Nat.factorial (γ i)) hS]
    change Nat.factorial (γ j) *
      ∏ i ∈ (insert j α.support).erase j, Nat.factorial (γ i) = _
    rw [← Finset.mul_prod_erase ((insert j α.support).erase j)
      (fun i => Nat.factorial (γ i)) hkinErase]
  have hprodα : (∏ i ∈ insert j α.support, Nat.factorial (α i))
      = Nat.factorial (α j) * (Nat.factorial (α k) * ∏ i ∈ R, Nat.factorial (α i)) := by
    rw [← Finset.mul_prod_erase (insert j α.support) (fun i => Nat.factorial (α i)) hS]
    change Nat.factorial (α j) *
      ∏ i ∈ (insert j α.support).erase j, Nat.factorial (α i) = _
    rw [← Finset.mul_prod_erase ((insert j α.support).erase j)
      (fun i => Nat.factorial (α i)) hkinErase]
  rw [hprodγ, hprodα, hRprod, hγj]
  have hγk' : γ k = α k - 1 := by
    rw [hγdef, up_of_ne _ (fun h => hjk h.symm), dn_self]
  rw [hγk']
  have hkfac : Nat.factorial (α k) = α k * Nat.factorial (α k - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel (show 1 ≤ α k by omega)]
    rw [Nat.factorial_succ]
    rw [Nat.sub_add_cancel (show 1 ≤ α k by omega)]
  rw [Nat.factorial_succ (α j), hkfac]
  ring

theorem card_occFamilies_up_dn_mul (α : Conf) {k j : ℕ} (hk : k ∈ α.support) :
    (occFamilies (occDegree α) α).card * α k
      = (occFamilies (occDegree (up j (dn k α))) (up j (dn k α))).card *
          (up j (dn k α)) j := by
  classical
  have hkpos : 0 < α k := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hk)
  by_cases hjk : j = k
  · subst j
    have hγeq : up k (dn k α) = α := by
      ext i
      by_cases hi : i = k
      · subst hi
        simp [up, dn]
        omega
      · simp [up, dn, hi]
    rw [hγeq]
  · have hjk' : j ≠ k := hjk
    set γ : Conf := up j (dn k α) with hγdef
    change (occFamilies (occDegree α) α).card * α k
      = (occFamilies (occDegree γ) γ).card * γ j
    have hdeg : occDegree γ = occDegree α := occDegree_up_dn hkpos
    have hγj : γ j = α j + 1 := by
      rw [hγdef]
      simp [up_self, dn_of_ne _ hjk']
    have hcardA := card_occFamilies_mul_prod_factorial α
    have hcardG := card_occFamilies_mul_prod_factorial γ
    have hcardA' : (occFamilies (occDegree α) α).card *
        (∏ i ∈ α.support, Nat.factorial (α i)) = Nat.factorial (occDegree α) := by
      rw [← Finset.prod_coe_sort α.support (fun i : ℕ => Nat.factorial (α i))]
      exact hcardA
    have hcardG' : (occFamilies (occDegree γ) γ).card *
        (∏ i ∈ γ.support, Nat.factorial (γ i)) = Nat.factorial (occDegree α) := by
      rw [← hdeg, ← Finset.prod_coe_sort γ.support (fun i : ℕ => Nat.factorial (γ i))]
      exact hcardG
    have hprodAins : (∏ i ∈ insert j α.support, Nat.factorial (α i))
        = ∏ i ∈ α.support, Nat.factorial (α i) := by
      by_cases hj : j ∈ α.support
      · rw [Finset.insert_eq_of_mem hj]
      · rw [Finset.prod_insert hj]
        have hzero : α j = 0 := Finsupp.notMem_support_iff.mp hj
        simp [hzero]
    have hprodGins : (∏ i ∈ insert j α.support, Nat.factorial (γ i))
        = ∏ i ∈ γ.support, Nat.factorial (γ i) := by
      have hsub : γ.support ⊆ insert j α.support := by
        intro i hi
        rw [hγdef] at hi
        have h1 := support_up j (dn k α) hi
        rcases Finset.mem_insert.mp h1 with hEq | h2
        · exact Finset.mem_insert.mpr (Or.inl hEq)
        · exact Finset.mem_insert.mpr (Or.inr (support_dn k α h2))
      refine (Finset.prod_subset hsub fun i _ hinot => ?_).symm
      have hzero : γ i = 0 := Finsupp.notMem_support_iff.mp hinot
      simp [hzero]
    have hrel : (∏ i ∈ γ.support, Nat.factorial (γ i)) * α k
        = (∏ i ∈ α.support, Nat.factorial (α i)) * γ j := by
      have h := prod_factorial_up_dn_mul α hk hjk'
      change (∏ i ∈ insert j α.support, Nat.factorial (γ i)) * α k
          = (∏ i ∈ insert j α.support, Nat.factorial (α i)) * (α j + 1) at h
      rw [hprodGins, hprodAins, ← hγj] at h
      exact h
    have hcards : (occFamilies (occDegree α) α).card *
        (∏ i ∈ α.support, Nat.factorial (α i))
        = (occFamilies (occDegree γ) γ).card *
          (∏ i ∈ γ.support, Nat.factorial (γ i)) := by
      rw [hcardA', hcardG']
    have hprodpos : 0 < ∏ i ∈ γ.support, Nat.factorial (γ i) :=
      Finset.prod_pos fun i _ => Nat.factorial_pos _
    have hmul : ((occFamilies (occDegree α) α).card * α k) *
          (∏ i ∈ γ.support, Nat.factorial (γ i))
        = ((occFamilies (occDegree γ) γ).card * γ j) *
          (∏ i ∈ γ.support, Nat.factorial (γ i)) := by
      calc
        ((occFamilies (occDegree α) α).card * α k) *
            (∏ i ∈ γ.support, Nat.factorial (γ i))
            = (occFamilies (occDegree α) α).card *
                ((∏ i ∈ γ.support, Nat.factorial (γ i)) * α k) := by ring
        _ = (occFamilies (occDegree α) α).card *
                ((∏ i ∈ α.support, Nat.factorial (α i)) * γ j) := by rw [hrel]
        _ = ((occFamilies (occDegree α) α).card *
                (∏ i ∈ α.support, Nat.factorial (α i))) * γ j := by ring
        _ = ((occFamilies (occDegree γ) γ).card *
                (∏ i ∈ γ.support, Nat.factorial (γ i))) * γ j := by rw [hcards]
        _ = ((occFamilies (occDegree γ) γ).card * γ j) *
              (∏ i ∈ γ.support, Nat.factorial (γ i)) := by ring
    exact Nat.mul_right_cancel hprodpos hmul

theorem occWeight_mul_card_sqrt (n : ℕ) (α γ : Conf) {k j : ℕ}
    (hApos : 0 < (occFamilies n α).card)
    (hCpos : 0 < (occFamilies n γ).card)
    (hcard : (occFamilies n α).card * α k
      = (occFamilies n γ).card * γ j) :
    occWeightAt n γ * occWeightAt n α *
        ((occFamilies n α).card : ℂ) * (α k : ℂ)
      = ((Real.sqrt (α k : ℝ) : ℝ) : ℂ) *
        ((Real.sqrt (γ j : ℝ) : ℝ) : ℂ) := by
  classical
  let A : ℕ := (occFamilies n α).card
  let C : ℕ := (occFamilies n γ).card
  let a : ℕ := α k
  let c : ℕ := γ j
  change A * a = C * c at hcard
  let RA : ℂ := (((Real.sqrt (A : ℝ) : ℝ) : ℂ))
  let RC : ℂ := (((Real.sqrt (C : ℝ) : ℝ) : ℂ))
  let Ra : ℂ := (((Real.sqrt (a : ℝ) : ℝ) : ℂ))
  let Rc : ℂ := (((Real.sqrt (c : ℝ) : ℝ) : ℂ))
  have hcardR : (A : ℝ) * (a : ℝ) = (C : ℝ) * (c : ℝ) := by
    exact_mod_cast hcard
  have hsqrtR : Real.sqrt (A : ℝ) * Real.sqrt (a : ℝ)
      = Real.sqrt (C : ℝ) * Real.sqrt (c : ℝ) := by
    rw [← Real.sqrt_mul (Nat.cast_nonneg A), ← Real.sqrt_mul (Nat.cast_nonneg C), hcardR]
  have hsqrtC : RA * Ra = RC * Rc := by
    dsimp only [RA, Ra, RC, Rc]
    exact_mod_cast hsqrtR
  have hAsq : RA * RA = (A : ℂ) := by
    dsimp only [RA]
    exact_mod_cast (Real.mul_self_sqrt (Nat.cast_nonneg A))
  have hasq : Ra * Ra = (a : ℂ) := by
    dsimp only [Ra]
    exact_mod_cast (Real.mul_self_sqrt (Nat.cast_nonneg a))
  have hRAne : RA ≠ 0 := by
    dsimp only [RA]
    have hpos : (0 : ℝ) < Real.sqrt (A : ℝ) :=
      Real.sqrt_pos.mpr (by exact_mod_cast hApos)
    exact_mod_cast hpos.ne'
  have hRCne : RC ≠ 0 := by
    dsimp only [RC]
    have hpos : (0 : ℝ) < Real.sqrt (C : ℝ) :=
      Real.sqrt_pos.mpr (by exact_mod_cast hCpos)
    exact_mod_cast hpos.ne'
  change RC⁻¹ * RA⁻¹ * (A : ℂ) * (a : ℂ) = Ra * Rc
  rw [← hAsq, ← hasq]
  field_simp [hRAne, hRCne]
  calc
    RA * Ra ^ 2 = (RA * Ra) * Ra := by ring
    _ = (RC * Rc) * Ra := by rw [hsqrtC]
    _ = RC * Ra * Rc := by ring

theorem sectorOp_occAlgVecAt (e : ℕ ≃ (Fin 99 →₀ ℕ))
    (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) (n : ℕ) (α : Conf) :
    sectorOp Hs99 D99 (A99 fabc) n
        ⟨occAlgVecAt e n α, occAlgVecAt_mem_sectorDom e n α⟩
      = dGammaSum Hs99 (A99Ext e fabc) n (occAlgVecAt e n α) := by
  classical
  let x₀ : ((domSpace Hs99 D99).pow n) :=
    occWeightAt n α •
      ∑ f ∈ occFamilies n α,
        purePow (domSpace Hs99 D99) n
          (fun j => ⟨coreBasis (d := 99) e ((f j : α.support) : ℕ),
            coreBasis_mem_D99 e _⟩)
  have hincl : inclPow Hs99 D99 n x₀ = occAlgVecAt e n α := by
    rw [occAlgVecAt, orbitAlg]
    dsimp only [x₀]
    rw [map_smul, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun f _ => ?_
    exact purePow_inclPow n (fun j =>
      ⟨coreBasis (d := 99) e ((f j : α.support) : ℕ), coreBasis_mem_D99 e _⟩)
  rw [sectorOp_apply Hs99 D99 (A99 fabc) n
    ⟨occAlgVecAt e n α, occAlgVecAt_mem_sectorDom e n α⟩ x₀ hincl.symm]
  rw [← hincl]
  exact (dGammaSum_inclPow Hs99 D99 (A99 fabc) (A99Ext e fabc)
    (A99Ext_apply_D99 e fabc) n x₀).symm

theorem inner_occAlgVecAt_dGammaSum_eq (e : ℕ ≃ (Fin 99 →₀ ℕ))
    (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) (n : ℕ) (α γ : Conf)
    (hα : occDegree α = n) (hγ : occDegree γ = n) :
    (inner ℂ (occAlgVecAt e n γ)
        (dGammaSum Hs99 (A99Ext e fabc) n (occAlgVecAt e n α)) : ℂ)
      = ∑ k ∈ α.support, ∑ j ∈ (ymFockCol e fabc k).support,
          if γ = up j (dn k α) then
            ((Real.sqrt (α k : ℝ) : ℝ) : ℂ) *
              ((Real.sqrt (((dn k α) j : ℝ) + 1) : ℝ) : ℂ) *
              (ymFockCol e fabc k j)
          else 0 := by
  classical
  have hposA : 0 < (occFamilies n α).card := by
    rw [← hα]
    exact occFamilies_card_pos α
  have hposG : 0 < (occFamilies n γ).card := by
    rw [← hγ]
    exact occFamilies_card_pos γ
  have hscalar : (inner ℂ (occAlgVecAt e n γ)
        (dGammaSum Hs99 (A99Ext e fabc) n (occAlgVecAt e n α)) : ℂ)
      = occWeightAt n γ * occWeightAt n α * ((occFamilies n α).card : ℂ) *
          ∑ k ∈ α.support, ((α k : ℕ) : ℂ) *
            ∑ j ∈ (ymFockCol e fabc k).support,
              if γ = up j (dn k α) then (ymFockCol e fabc k j) else 0 := by
    rw [occAlgVecAt, occAlgVecAt, map_smul, inner_smul_left, inner_smul_right,
      occWeightAt_conj, inner_orbitAlg_dGammaSum_orbitAlg]
    ring
  rw [hscalar]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [← mul_assoc, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  by_cases hcond : γ = up j (dn k α)
  · rw [if_pos hcond, if_pos hcond]
    have hcard0 := card_occFamilies_up_dn_mul (α := α) (k := k) (j := j) hk
    rw [← hcond, hα, hγ] at hcard0
    have hw := occWeight_mul_card_sqrt n α γ hposA hposG hcard0
    have hγj : (γ j : ℝ) = ((dn k α) j : ℝ) + 1 := by
      rw [hcond, up_self]
      push_cast
      rfl
    rw [hγj] at hw
    rw [hw]
  · simp [hcond]

theorem hbosonicFockOp_occFockVecAt (e : ℕ ≃ (Fin 99 →₀ ℕ))
    (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) (n : ℕ) (α : Conf) :
    hbosonicFockOp Hs99 D99 (A99 fabc)
        ⟨occFockVecAt e n α, occFockVecAt_mem_hbosonicFockDom e n α⟩
      = lp.single 2 n (cbosonicSectorOp Hs99 D99 (A99 fabc) n
          ⟨occSectorVecAt e n α, occSectorVecAt_coe_mem_fockSectorDom e n α⟩) := by
  classical
  have h := dsOp_single
    (D := fun n => redDom (cbosonicProj Hs99 n) (fockSectorDom Hs99 D99 n))
    (H := fun n => cbosonicSectorOp Hs99 D99 (A99 fabc) n) n
    ⟨occSectorVecAt e n α, occSectorVecAt_coe_mem_fockSectorDom e n α⟩
  simpa [hbosonicFockOp, occFockVecAt] using h

theorem inner_occFockVecAt_hbosonicFockOp (e : ℕ ≃ (Fin 99 →₀ ℕ))
    (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) (n : ℕ) (γ α : Conf) :
    (inner ℂ (occFockVecAt e n γ)
        (hbosonicFockOp Hs99 D99 (A99 fabc)
          ⟨occFockVecAt e n α, occFockVecAt_mem_hbosonicFockDom e n α⟩) : ℂ)
      = (inner ℂ (occAlgVecAt e n γ)
          (dGammaSum Hs99 (A99Ext e fabc) n (occAlgVecAt e n α)) : ℂ) := by
  classical
  rw [hbosonicFockOp_occFockVecAt]
  unfold occFockVecAt
  rw [lp.inner_single_left, lp.single_apply_self]
  rw [Submodule.coe_inner]
  change (inner ℂ ((occSectorVecAt e n γ : sector (cbosonicProj Hs99 n)) :
      fockSector Hs99 n)
    ((cbosonicSectorOp Hs99 D99 (A99 fabc) n
      ⟨occSectorVecAt e n α, occSectorVecAt_coe_mem_fockSectorDom e n α⟩ :
        sector (cbosonicProj Hs99 n)) : fockSector Hs99 n) : ℂ) = _
  rw [cbosonicSectorOp, redOp_coe]
  have hpush : fockSectorOp Hs99 D99 (A99 fabc) n
      (redIncl (cbosonicProj Hs99 n) (fockSectorDom Hs99 D99 n)
        ⟨occSectorVecAt e n α, occSectorVecAt_coe_mem_fockSectorDom e n α⟩)
      = sectorEmb Hs99 n (sectorOp Hs99 D99 (A99 fabc) n
          ⟨occAlgVecAt e n α, occAlgVecAt_mem_sectorDom e n α⟩) := by
    rw [fockSectorOp]
    refine pushOp_apply (sectorEmb Hs99 n) (sectorOp Hs99 D99 (A99 fabc) n)
      (redIncl (cbosonicProj Hs99 n) (fockSectorDom Hs99 D99 n)
        ⟨occSectorVecAt e n α, occSectorVecAt_coe_mem_fockSectorDom e n α⟩)
      ⟨occAlgVecAt e n α, occAlgVecAt_mem_sectorDom e n α⟩ ?_
    rfl
  rw [hpush]
  change (inner ℂ (sectorEmb Hs99 n (occAlgVecAt e n γ))
    (sectorEmb Hs99 n (sectorOp Hs99 D99 (A99 fabc) n
      ⟨occAlgVecAt e n α, occAlgVecAt_mem_sectorDom e n α⟩)) : ℂ) = _
  rw [(sectorEmb Hs99 n).inner_map_map]
  rw [sectorOp_occAlgVecAt]

theorem occFockBasis_mem_hbosonicFockDom (e : ℕ ≃ (Fin 99 →₀ ℕ)) (α : Conf) :
    occFockBasis e α ∈ hbosonicFockDom Hs99 D99 := by
  rw [occFockBasis_apply]
  exact occFockVecAt_mem_hbosonicFockDom e (occDegree α) α

theorem inner_occFockVec_hbosonicFockOp_eq_dGamma_of_deg_eq
    (e : ℕ ≃ (Fin 99 →₀ ℕ)) (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ)
    (α γ : Conf) (hdeg : occDegree γ = occDegree α) :
    (inner ℂ (occFockVecAt e (occDegree γ) γ)
        (hbosonicFockOp Hs99 D99 (A99 fabc)
          ⟨occFockVecAt e (occDegree α) α,
            occFockVecAt_mem_hbosonicFockDom e (occDegree α) α⟩) : ℂ)
      = dGamma (ymFockCol e fabc) (basisVec α) γ := by
  classical
  rw [hdeg]
  rw [inner_occFockVecAt_hbosonicFockOp e fabc (occDegree α) γ α]
  rw [inner_occAlgVecAt_dGammaSum_eq e fabc (occDegree α) α γ rfl hdeg]
  rw [dGamma_basisVec_apply]

theorem dGamma_basisVec_apply_eq_zero_of_deg_ne (e : ℕ ≃ (Fin 99 →₀ ℕ))
    (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) (α γ : Conf)
    (hdeg : occDegree γ ≠ occDegree α) :
    dGamma (ymFockCol e fabc) (basisVec α) γ = 0 := by
  classical
  rw [dGamma_basisVec_apply]
  refine Finset.sum_eq_zero fun k hk => ?_
  refine Finset.sum_eq_zero fun j hj => ?_
  have hkpos : 0 < α k := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hk)
  by_cases hcond : γ = up j (dn k α)
  · exfalso
    apply hdeg
    rw [hcond]
    exact occDegree_up_dn hkpos
  · rw [if_neg hcond]

theorem inner_occFockVec_hbosonicFockOp_eq_zero_of_deg_ne
    (e : ℕ ≃ (Fin 99 →₀ ℕ)) (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ)
    (α γ : Conf) (hdeg : occDegree γ ≠ occDegree α) :
    (inner ℂ (occFockVecAt e (occDegree γ) γ)
        (hbosonicFockOp Hs99 D99 (A99 fabc)
          ⟨occFockVecAt e (occDegree α) α,
            occFockVecAt_mem_hbosonicFockDom e (occDegree α) α⟩) : ℂ) = 0 := by
  classical
  rw [hbosonicFockOp_occFockVecAt]
  unfold occFockVecAt
  rw [lp.inner_single_left, lp.single_apply]
  rw [Pi.single_eq_of_ne (by simpa [eq_comm] using hdeg)]
  simp

theorem fockEquiv_basisVec_coe (α : Conf) :
    ((fockEquiv (basisVec α) : lpFiniteModes Conf) : Fock) = fockConfBasis α := by
  classical
  rw [coe_fockEquiv, fockConfBasis_apply]
  refine lp.ext (funext fun β => ?_)
  rw [toLp_apply, basisVec, lp.single_apply]
  by_cases h : α = β
  · subst h
    simp [Finsupp.single_eq_same]
  · have h' : β ≠ α := fun hh => h hh.symm
    simp [Finsupp.single_eq_of_ne h', Pi.single_eq_of_ne h']

theorem fockEquivHbosonicFock_fockConfBasis (e : ℕ ≃ (Fin 99 →₀ ℕ)) (α : Conf) :
    fockEquivHbosonicFock e (fockConfBasis α) = occFockBasis e α := by
  rw [fockConfBasis_apply]
  exact HilbertBasis.repr_symm_single (occFockBasis e) α

theorem inner_occFockBasis_hbosonicFockOp_eq_dGamma
    (e : ℕ ≃ (Fin 99 →₀ ℕ)) (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ)
    (α γ : Conf) :
    (inner ℂ (occFockBasis e γ)
        (hbosonicFockOp Hs99 D99 (A99 fabc)
          ⟨occFockBasis e α,
            occFockBasis_mem_hbosonicFockDom e α⟩) : ℂ)
      = dGamma (ymFockCol e fabc) (basisVec α) γ := by
  classical
  simp only [occFockBasis_apply]
  by_cases hdeg : occDegree γ = occDegree α
  · exact inner_occFockVec_hbosonicFockOp_eq_dGamma_of_deg_eq e fabc α γ hdeg
  · rw [dGamma_basisVec_apply_eq_zero_of_deg_ne e fabc α γ hdeg]
    exact inner_occFockVec_hbosonicFockOp_eq_zero_of_deg_ne e fabc α γ hdeg

theorem inner_occFockBasis_fockEquiv_dGammaOp
    (e : ℕ ≃ (Fin 99 →₀ ℕ)) (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ)
    (α γ : Conf) :
    (inner ℂ (occFockBasis e γ)
        (fockEquivHbosonicFock e
          (dGammaOp (ymFockCol e fabc) (fockEquiv (basisVec α)))) : ℂ)
      = dGamma (ymFockCol e fabc) (basisVec α) γ := by
  classical
  rw [← fockEquivHbosonicFock_fockConfBasis e γ]
  rw [(fockEquivHbosonicFock e).inner_map_map]
  rw [fockConfBasis_apply]
  rw [coe_dGammaOp]
  rw [LinearEquiv.symm_apply_apply]
  rw [lp.inner_single_left]
  simp [toLp_apply]

theorem fockEquivHbosonicFock_dGammaOp_basisVec
    (e : ℕ ≃ (Fin 99 →₀ ℕ)) (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ)
    (α : Conf) :
    fockEquivHbosonicFock e
        (dGammaOp (ymFockCol e fabc) (fockEquiv (basisVec α)))
      = hbosonicFockOp Hs99 D99 (A99 fabc)
          ⟨occFockBasis e α,
            occFockBasis_mem_hbosonicFockDom e α⟩ := by
  classical
  apply (occFockBasis e).repr.injective
  refine lp.ext (funext fun γ => ?_)
  rw [HilbertBasis.repr_apply_apply, HilbertBasis.repr_apply_apply]
  rw [inner_occFockBasis_fockEquiv_dGammaOp]
  rw [inner_occFockBasis_hbosonicFockOp_eq_dGamma]

theorem D99_eq_span_coreBasis (e : ℕ ≃ (Fin 99 →₀ ℕ)) :
    D99 = Submodule.span ℂ (Set.range (coreBasis (d := 99) e)) := by
  change polyGaussCore (d := 99) = _
  rw [← finiteModeDomain_coreBasis (d := 99) e]
  rfl

theorem purePow_mem_span_coreBasis (e : ℕ ≃ (Fin 99 →₀ ℕ)) :
    ∀ (n : ℕ) (g : Fin n → Hs99.carrier),
      (∀ i, g i ∈ D99) →
      purePow Hs99 n g ∈ Submodule.span ℂ
        (Set.range fun f : Fin n → ℕ =>
          purePow Hs99 n (fun i => coreBasis (d := 99) e (f i))) := by
  intro n
  induction n with
  | zero =>
      intro g hg
      refine Submodule.subset_span ⟨fun i => Fin.elim0 i, ?_⟩
      rfl
  | succ n ih =>
      intro g hg
      let W : Submodule ℂ (Hs99.pow (n + 1)).carrier :=
        Submodule.span ℂ (Set.range fun f : Fin (n + 1) → ℕ =>
          purePow Hs99 (n + 1) (fun i => coreBasis (d := 99) e (f i)))
      have htail : purePow Hs99 n (Fin.tail g) ∈ Submodule.span ℂ
          (Set.range fun f : Fin n → ℕ =>
            purePow Hs99 n (fun i => coreBasis (d := 99) e (f i))) :=
        ih (Fin.tail g) (fun i => hg i.succ)
      have hraw : ∀ (j : ℕ) (y : (Hs99.pow n).carrier),
          y ∈ Submodule.span ℂ (Set.range fun f : Fin n → ℕ =>
            purePow Hs99 n (fun i => coreBasis (d := 99) e (f i))) →
          coreBasis (d := 99) e j ⊗ₜ[ℂ] y ∈ W := by
        intro j y hy
        refine Submodule.span_induction
          (p := fun y _ => coreBasis (d := 99) e j ⊗ₜ[ℂ] y ∈ W) ?_ ?_ ?_ ?_ hy
        · rintro _ ⟨f, rfl⟩
          refine Submodule.subset_span ⟨Fin.cons j f, ?_⟩
          simp [purePow_succ, Fin.tail_def, Fin.cons_succ]
        · change coreBasis (d := 99) e j ⊗ₜ[ℂ] (0 : (Hs99.pow n).carrier) ∈ W
          rw [TensorProduct.tmul_zero]
          exact Submodule.zero_mem W
        · intro a b _ _ ha hb
          rw [TensorProduct.tmul_add]
          exact Submodule.add_mem W ha hb
        · intro c a _ ha
          rw [TensorProduct.tmul_smul]
          exact Submodule.smul_mem W c ha
      have hg0mem : g 0 ∈ D99 := hg 0
      rw [D99_eq_span_coreBasis e] at hg0mem
      have hxmem : g 0 ⊗ₜ[ℂ] purePow Hs99 n (Fin.tail g) ∈ W := by
        refine Submodule.span_induction
          (p := fun x _ => x ⊗ₜ[ℂ] purePow Hs99 n (Fin.tail g) ∈ W) ?_ ?_ ?_ ?_ hg0mem
        · rintro _ ⟨j, rfl⟩
          exact hraw j (purePow Hs99 n (Fin.tail g)) htail
        · change (0 : Hs99.carrier) ⊗ₜ[ℂ] purePow Hs99 n (Fin.tail g) ∈ W
          rw [TensorProduct.zero_tmul]
          exact Submodule.zero_mem W
        · intro a b _ _ ha hb
          rw [TensorProduct.add_tmul]
          exact Submodule.add_mem W ha hb
        · intro c a _ ha
          rw [← TensorProduct.smul_tmul']
          exact Submodule.smul_mem W c ha
      simpa [purePow_succ] using hxmem

theorem sectorDom_le_span_purePow_coreBasis (e : ℕ ≃ (Fin 99 →₀ ℕ))
    (n : ℕ) :
    sectorDom Hs99 D99 n ≤ Submodule.span ℂ
      (Set.range fun f : Fin n → ℕ =>
        purePow Hs99 n (fun i => coreBasis (d := 99) e (f i))) := by
  classical
  intro x hx
  obtain ⟨z, rfl⟩ := hx
  have hz : z ∈ Submodule.span ℂ
      (Set.range (purePow (domSpace Hs99 D99) n)) := by
    rw [span_purePow_eq_top]
    exact Submodule.mem_top
  refine Submodule.span_induction
    (p := fun z _ => inclPow Hs99 D99 n z ∈ Submodule.span ℂ
      (Set.range fun f : Fin n → ℕ =>
        purePow Hs99 n (fun i => coreBasis (d := 99) e (f i)))) ?_ ?_ ?_ ?_ hz
  · rintro _ ⟨a, rfl⟩
    rw [purePow_inclPow]
    exact purePow_mem_span_coreBasis e n (fun i => (show D99 from a i).val)
      (fun i => (show D99 from a i).2)
  · simp
  · intro u v _ _ hu hv
    rw [map_add]
    exact Submodule.add_mem _ hu hv
  · intro c u _ hu
    rw [map_smul]
    exact Submodule.smul_mem _ c hu

theorem fockSectorDom_le_span_sectorEmb_purePow_coreBasis
    (e : ℕ ≃ (Fin 99 →₀ ℕ)) (n : ℕ) :
    fockSectorDom Hs99 D99 n ≤ Submodule.span ℂ
      (Set.range fun f : Fin n → ℕ =>
        sectorEmb Hs99 n
          (purePow Hs99 n (fun i => coreBasis (d := 99) e (f i)))) := by
  classical
  intro x hx
  obtain ⟨u, hu, rfl⟩ := hx
  have huspan := sectorDom_le_span_purePow_coreBasis e n hu
  refine Submodule.span_induction
    (p := fun u _ => sectorEmb Hs99 n u ∈ Submodule.span ℂ
      (Set.range fun f : Fin n → ℕ =>
        sectorEmb Hs99 n
          (purePow Hs99 n (fun i => coreBasis (d := 99) e (f i))))) ?_ ?_ ?_ ?_ huspan
  · rintro _ ⟨f, rfl⟩
    exact Submodule.subset_span ⟨f, rfl⟩
  · simp
  · intro u v _ _ hu hv
    rw [map_add]
    exact Submodule.add_mem _ hu hv
  · intro c u _ hu
    rw [map_smul]
    exact Submodule.smul_mem _ c hu

theorem cbosonicProj_sectorEmb_purePow_coreBasis_mem (e : ℕ ≃ (Fin 99 →₀ ℕ))
    (n : ℕ) (f : Fin n → ℕ) :
    cbosonicProj Hs99 n (sectorEmb Hs99 n
        (purePow Hs99 n (fun i => coreBasis (d := 99) e (f i))))
      ∈ Submodule.span ℂ
        (Set.range fun α : {α : Conf // occDegree α = n} =>
          (occSectorVecAt e n α.1 : fockSector Hs99 n)) := by
  classical
  let α : Conf := occConf f
  have hα : occDegree α = n := occDegree_occConf f
  have hsum : (∑ σ : Equiv.Perm (Fin n),
      (permRep Hs99 n).act σ
        (purePow Hs99 n (fun i => coreBasis (d := 99) e (f i))))
      = ∑ σ : Equiv.Perm (Fin n),
        purePow Hs99 n (fun j => coreBasis (d := 99) e (f (σ j))) := by
    refine Fintype.sum_bijective (fun σ : Equiv.Perm (Fin n) => σ⁻¹)
      ⟨fun a b h => by simpa using congrArg Inv.inv h,
        fun b => ⟨b⁻¹, by simp⟩⟩ _ _ (fun σ => ?_)
    rw [permRep_act, permOp_purePow]
    rfl
  let c : ℂ := (Fintype.card (Equiv.Perm (Fin n)) : ℂ)⁻¹ *
      ((Finset.univ.filter fun σ : Equiv.Perm (Fin n) =>
        permFamily f σ = permFamily f 1).card : ℂ)
  have hproj : cbosonicProj Hs99 n (sectorEmb Hs99 n
        (purePow Hs99 n (fun i => coreBasis (d := 99) e (f i))))
      = c • sectorEmb Hs99 n (orbitAlg e n α) := by
    rw [cbosonicProj_sectorEmb]
    rw [bosonicProj, UnitaryRep.avgProj_apply]
    rw [map_smul]
    rw [hsum]
    rw [sum_perm_purePow_eq e f]
    rw [map_smul, smul_smul]
  rw [hproj]
  have hpos : 0 < (occFamilies n α).card := by
    rw [← hα]
    exact occFamilies_card_pos α
  have hwne : occWeightAt n α ≠ 0 := occWeightAt_ne_zero n α hpos
  have hocc : (occSectorVecAt e n α : fockSector Hs99 n)
      = occWeightAt n α • sectorEmb Hs99 n (orbitAlg e n α) := by
    rw [occSectorVecAt]
    change sectorEmb Hs99 n (occAlgVecAt e n α) = _
    rw [occAlgVecAt, map_smul]
  have hsc : sectorEmb Hs99 n (orbitAlg e n α)
      = (occWeightAt n α)⁻¹ • (occSectorVecAt e n α : fockSector Hs99 n) := by
    rw [hocc, smul_smul, inv_mul_cancel₀ hwne, one_smul]
  rw [hsc, smul_smul]
  refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
  exact ⟨⟨α, hα⟩, rfl⟩

theorem mem_span_sector_of_coe_mem_span {F : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (P : F →ₗ[ℂ] F) (S : Set (sector P)) (x : sector P)
    (h : (x : F) ∈ Submodule.span ℂ
      ((fun s : sector P => (s : F)) '' S)) :
    x ∈ Submodule.span ℂ S := by
  have hm := h
  change (x : F) ∈ Submodule.span ℂ ((sector P).subtype '' S) at hm
  rw [← Submodule.map_span (sector P).subtype S] at hm
  obtain ⟨y, hy, hyx⟩ := hm
  have hyeq : y = x := Subtype.ext hyx
  rwa [hyeq] at hy

theorem redDom_eq_span_occSectorVecAt (e : ℕ ≃ (Fin 99 →₀ ℕ)) (n : ℕ) :
    redDom (cbosonicProj Hs99 n) (fockSectorDom Hs99 D99 n)
      = Submodule.span ℂ
        (Set.range fun α : {α : Conf // occDegree α = n} =>
          occSectorVecAt e n α.1) := by
  classical
  refine le_antisymm ?_ ?_
  · intro x hx
    let xs : sector (cbosonicProj Hs99 n) := x
    let S : Set (sector (cbosonicProj Hs99 n)) :=
      Set.range fun α : {α : Conf // occDegree α = n} => occSectorVecAt e n α.1
    have hfix : cbosonicProj Hs99 n (xs : fockSector Hs99 n) =
        (xs : fockSector Hs99 n) :=
      (isReducingProjection_cbosonicProj (Hs := Hs99) n).apply_of_mem_range xs.2
    have hxspan := fockSectorDom_le_span_sectorEmb_purePow_coreBasis e n hx
    have hmem : cbosonicProj Hs99 n (xs : fockSector Hs99 n) ∈
        Submodule.span ℂ
          (Set.range fun α : {α : Conf // occDegree α = n} =>
            (occSectorVecAt e n α.1 : fockSector Hs99 n)) := by
      refine Submodule.span_induction
        (p := fun y _ => cbosonicProj Hs99 n y ∈ Submodule.span ℂ
          (Set.range fun α : {α : Conf // occDegree α = n} =>
            (occSectorVecAt e n α.1 : fockSector Hs99 n))) ?_ ?_ ?_ ?_ hxspan
      · rintro _ ⟨f, rfl⟩
        exact cbosonicProj_sectorEmb_purePow_coreBasis_mem e n f
      · simp
      · intro y z _ _ hy hz
        rw [map_add]
        exact Submodule.add_mem _ hy hz
      · intro c y _ hy
        rw [map_smul]
        exact Submodule.smul_mem _ c hy
    rw [hfix] at hmem
    have hmem' : (xs : fockSector Hs99 n) ∈ Submodule.span ℂ
        ((fun s : sector (cbosonicProj Hs99 n) => (s : fockSector Hs99 n)) '' S) := by
      rw [show S = Set.range (fun α : {α : Conf // occDegree α = n} =>
        occSectorVecAt e n α.1) from rfl]
      rw [← Set.range_comp]
      exact hmem
    exact mem_span_sector_of_coe_mem_span (cbosonicProj Hs99 n) S xs hmem'
  · rw [Submodule.span_le]
    rintro x ⟨α, rfl⟩
    exact occSectorVecAt_coe_mem_fockSectorDom e n α.1

theorem fockConfBasis_mem_lpFiniteModes (α : Conf) :
    fockConfBasis α ∈ lpFiniteModes Conf := by
  rw [fockConfBasis_apply]
  exact lpSingle_mem_lpFiniteModes α (1 : ℂ)

theorem Fock_eq_sum_fockConfBasis_of_mem {y : Fock} (hy : y ∈ lpFiniteModes Conf) :
    y = ∑ α ∈ (mem_lpFiniteModes.mp hy).toFinset,
      ((y : Conf → ℂ) α) • fockConfBasis α := by
  classical
  have hfin := mem_lpFiniteModes.mp hy
  refine lp.ext (funext fun β => ?_)
  rw [lp.coeFn_sum, Finset.sum_apply]
  simp only [lp.coeFn_smul, Pi.smul_apply, fockConfBasis_apply, lp.single_apply,
    Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq hfin.toFinset β (fun α => ((y : Conf → ℂ) α))]
  by_cases hβ : β ∈ hfin.toFinset
  · rw [if_pos hβ]
  · have h0 : ((y : Conf → ℂ) β) = 0 := by
      by_contra hne
      exact hβ (hfin.mem_toFinset.mpr hne)
    rw [if_neg hβ, h0]

theorem pushDom_lpFiniteModes_le_hbosonicFockDom (e : ℕ ≃ (Fin 99 →₀ ℕ)) :
    pushDom (fockEquivHbosonicFock e).toLinearIsometry (lpFiniteModes Conf)
      ≤ hbosonicFockDom Hs99 D99 := by
  classical
  intro x hx
  obtain ⟨y, hy, rfl⟩ := hx
  rw [Fock_eq_sum_fockConfBasis_of_mem hy]
  rw [map_sum]
  refine Submodule.sum_mem _ fun α _ => ?_
  rw [map_smul]
  refine Submodule.smul_mem _ _ ?_
  change fockEquivHbosonicFock e (fockConfBasis α) ∈ hbosonicFockDom Hs99 D99
  rw [fockEquivHbosonicFock_fockConfBasis]
  exact occFockBasis_mem_hbosonicFockDom e α

theorem single_occSectorVec_mem_pushDom (e : ℕ ≃ (Fin 99 →₀ ℕ)) (n : ℕ)
    (α : {α : Conf // occDegree α = n}) :
    lp.single 2 n (occSectorVecAt e n α.1) ∈
      pushDom (fockEquivHbosonicFock e).toLinearIsometry (lpFiniteModes Conf) := by
  classical
  have heq : lp.single 2 n (occSectorVecAt e n α.1) = occFockBasis e α.1 := by
    rw [occFockBasis_apply, occFockVecAt, α.2]
  rw [heq, ← fockEquivHbosonicFock_fockConfBasis e α.1]
  exact mem_pushDom (fockEquivHbosonicFock e).toLinearIsometry
    ⟨fockConfBasis α.1, fockConfBasis_mem_lpFiniteModes α.1⟩

theorem single_mem_pushDom_of_mem_span_occ (e : ℕ ≃ (Fin 99 →₀ ℕ)) (n : ℕ)
    {y : sector (cbosonicProj Hs99 n)}
    (hy : y ∈ Submodule.span ℂ
      (Set.range fun α : {α : Conf // occDegree α = n} => occSectorVecAt e n α.1)) :
    lp.single 2 n y ∈
      pushDom (fockEquivHbosonicFock e).toLinearIsometry (lpFiniteModes Conf) := by
  classical
  refine Submodule.span_induction
    (p := fun y _ => lp.single 2 n y ∈
      pushDom (fockEquivHbosonicFock e).toLinearIsometry (lpFiniteModes Conf))
    ?_ ?_ ?_ ?_ hy
  · rintro _ ⟨α, rfl⟩
    exact single_occSectorVec_mem_pushDom e n α
  · change (lp.single (E := fun m : ℕ => sector (cbosonicProj Hs99 m)) 2 n
        (0 : sector (cbosonicProj Hs99 n))) ∈ _
    rw [lp.single_zero]
    exact Submodule.zero_mem _
  · intro u v _ _ hu hv
    rw [lp.single_add]
    exact Submodule.add_mem _ hu hv
  · intro c u _ hu
    rw [lp.single_smul]
    exact Submodule.smul_mem _ c hu

theorem hbosonicFockDom_le_pushDom_lpFiniteModes (e : ℕ ≃ (Fin 99 →₀ ℕ)) :
    hbosonicFockDom Hs99 D99 ≤
      pushDom (fockEquivHbosonicFock e).toLinearIsometry (lpFiniteModes Conf) := by
  classical
  intro x hx
  have hfin : {n | (x : ∀ n : ℕ, sector (cbosonicProj Hs99 n)) n ≠ 0}.Finite := hx.1
  rw [eq_sum_single_of_finite hfin]
  refine Submodule.sum_mem _ fun n hn => ?_
  have hspan : (x : hbosonicFock Hs99) n ∈ Submodule.span ℂ
      (Set.range fun α : {α : Conf // occDegree α = n} => occSectorVecAt e n α.1) := by
    have hmem := hx.2 n
    dsimp only at hmem
    rw [redDom_eq_span_occSectorVecAt e n] at hmem
    exact hmem
  exact single_mem_pushDom_of_mem_span_occ e n hspan

theorem pushDom_lpFiniteModes_eq_span_occFockBasis (e : ℕ ≃ (Fin 99 →₀ ℕ)) :
    pushDom (fockEquivHbosonicFock e).toLinearIsometry (lpFiniteModes Conf)
      = Submodule.span ℂ (Set.range fun α : Conf => occFockBasis e α) := by
  classical
  refine le_antisymm ?_ ?_
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := hx
    rw [Fock_eq_sum_fockConfBasis_of_mem hy]
    rw [map_sum]
    refine Submodule.sum_mem _ fun α _ => ?_
    rw [map_smul]
    have hU : (fockEquivHbosonicFock e).toLinearIsometry.toLinearMap (fockConfBasis α)
        = occFockBasis e α := by
      change fockEquivHbosonicFock e (fockConfBasis α) = occFockBasis e α
      rw [fockEquivHbosonicFock_fockConfBasis]
    rw [hU]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨α, rfl⟩)
  · rw [Submodule.span_le]
    rintro x ⟨α, rfl⟩
    change occFockBasis e α ∈ pushDom (fockEquivHbosonicFock e).toLinearIsometry
      (lpFiniteModes Conf)
    have hU : (fockEquivHbosonicFock e).toLinearIsometry.toLinearMap (fockConfBasis α)
        = occFockBasis e α := by
      change fockEquivHbosonicFock e (fockConfBasis α) = occFockBasis e α
      rw [fockEquivHbosonicFock_fockConfBasis]
    rw [← hU]
    exact mem_pushDom (fockEquivHbosonicFock e).toLinearIsometry
      ⟨fockConfBasis α, fockConfBasis_mem_lpFiniteModes α⟩

theorem pushDom_lpFiniteModes_eq_hbosonicFockDom (e : ℕ ≃ (Fin 99 →₀ ℕ)) :
    pushDom (fockEquivHbosonicFock e).toLinearIsometry (lpFiniteModes Conf)
      = hbosonicFockDom Hs99 D99 :=
  le_antisymm (pushDom_lpFiniteModes_le_hbosonicFockDom e)
    (hbosonicFockDom_le_pushDom_lpFiniteModes e)

theorem pushOp_dGammaOp_apply (e : ℕ ≃ (Fin 99 →₀ ℕ))
    (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ)
    (x : pushDom (fockEquivHbosonicFock e).toLinearIsometry (lpFiniteModes Conf)) :
    pushOp (fockEquivHbosonicFock e).toLinearIsometry (dGammaOp (ymFockCol e fabc)) x
      = hbosonicFockOp Hs99 D99 (A99 fabc)
          ⟨(x : hbosonicFock Hs99), by
            rw [← pushDom_lpFiniteModes_eq_hbosonicFockDom e]
            exact x.2⟩ := by
  classical
  obtain ⟨y, hy, hyx⟩ := x.2
  have hyD : (⟨y, hy⟩ : lpFiniteModes Conf) =
      ∑ α ∈ (mem_lpFiniteModes.mp hy).toFinset,
        ((y : Conf → ℂ) α) • fockEquiv (basisVec α) := by
    apply Subtype.ext
    have hF := Fock_eq_sum_fockConfBasis_of_mem hy
    simpa [← fockEquiv_basisVec_coe] using hF
  have hL : pushOp (fockEquivHbosonicFock e).toLinearIsometry
        (dGammaOp (ymFockCol e fabc)) x
      = ∑ α ∈ (mem_lpFiniteModes.mp hy).toFinset,
          ((y : Conf → ℂ) α) • hbosonicFockOp Hs99 D99 (A99 fabc)
            ⟨occFockBasis e α, occFockBasis_mem_hbosonicFockDom e α⟩ := by
    have h1 := pushOp_apply (fockEquivHbosonicFock e).toLinearIsometry
      (dGammaOp (ymFockCol e fabc)) x ⟨y, hy⟩ hyx.symm
    rw [h1]
    have h2 : dGammaOp (ymFockCol e fabc) ⟨y, hy⟩
        = ∑ α ∈ (mem_lpFiniteModes.mp hy).toFinset,
            ((y : Conf → ℂ) α) • dGammaOp (ymFockCol e fabc) (fockEquiv (basisVec α)) := by
      conv_lhs => rw [hyD]
      simp [map_sum, map_smul]
    rw [h2]
    simp only [map_sum, map_smul]
    refine Finset.sum_congr rfl fun α _ => ?_
    change ((y : Conf → ℂ) α) • fockEquivHbosonicFock e
        (dGammaOp (ymFockCol e fabc) (fockEquiv (basisVec α)))
      = ((y : Conf → ℂ) α) • hbosonicFockOp Hs99 D99 (A99 fabc)
          ⟨occFockBasis e α, occFockBasis_mem_hbosonicFockDom e α⟩
    rw [fockEquivHbosonicFock_dGammaOp_basisVec]
  have hxU : (x : hbosonicFock Hs99) =
      fockEquivHbosonicFock e (y : Fock) := hyx.symm
  have hx2sum : (⟨(x : hbosonicFock Hs99), by
        rw [← pushDom_lpFiniteModes_eq_hbosonicFockDom e]
        exact x.2⟩ : hbosonicFockDom Hs99 D99) =
      ∑ α ∈ (mem_lpFiniteModes.mp hy).toFinset,
        ((y : Conf → ℂ) α) • (⟨occFockBasis e α,
          occFockBasis_mem_hbosonicFockDom e α⟩ : hbosonicFockDom Hs99 D99) := by
    apply Subtype.ext
    rw [hxU]
    have hFU : fockEquivHbosonicFock e (y : Fock)
        = fockEquivHbosonicFock e
            (∑ α ∈ (mem_lpFiniteModes.mp hy).toFinset,
              ((y : Conf → ℂ) α) • fockConfBasis α) :=
      congrArg (fun v => fockEquivHbosonicFock e v)
        (Fock_eq_sum_fockConfBasis_of_mem hy)
    rw [hFU]
    simp only [map_sum, map_smul, fockEquivHbosonicFock_fockConfBasis]
    simp
  have hR : hbosonicFockOp Hs99 D99 (A99 fabc)
        ⟨(x : hbosonicFock Hs99), by
          rw [← pushDom_lpFiniteModes_eq_hbosonicFockDom e]
          exact x.2⟩
      = ∑ α ∈ (mem_lpFiniteModes.mp hy).toFinset,
          ((y : Conf → ℂ) α) • hbosonicFockOp Hs99 D99 (A99 fabc)
            ⟨occFockBasis e α, occFockBasis_mem_hbosonicFockDom e α⟩ := by
    rw [hx2sum, map_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [map_smul]
  rw [hL, hR]

theorem essentiallySelfAdjointOn_congr_op {F : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    {D : Submodule ℂ F} {T₁ T₂ : D →ₗ[ℂ] F}
    (hT : ∀ x : D, T₁ x = T₂ x)
    (h : EssentiallySelfAdjointOn D T₂) :
    EssentiallySelfAdjointOn D T₁ := by
  constructor
  · intro w hw
    apply h.1 w
    intro v
    rw [← hT v]
    exact hw v
  · intro w hw
    apply h.2 w
    intro v
    rw [← hT v]
    exact hw v

theorem essentiallySelfAdjointOn_of_eq_dom {F : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    {D₁ D₂ : Submodule ℂ F} (hD : D₁ = D₂)
    {T₁ : D₁ →ₗ[ℂ] F} {T₂ : D₂ →ₗ[ℂ] F}
    (hT : ∀ x : D₁, T₁ x = T₂ ⟨(x : F), by simpa [hD] using x.2⟩)
    (h : EssentiallySelfAdjointOn D₂ T₂) :
    EssentiallySelfAdjointOn D₁ T₁ := by
  subst D₂
  exact essentiallySelfAdjointOn_congr_op (fun x => by simpa using hT x) h

theorem ymFockCol_esa_hbosonic_bridge (e : ℕ ≃ (Fin 99 →₀ ℕ))
    (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) :
    EssentiallySelfAdjointOn
      (pushDom (fockEquivHbosonicFock e).toLinearIsometry (lpFiniteModes Conf))
      (pushOp (fockEquivHbosonicFock e).toLinearIsometry
        (dGammaOp (ymFockCol e fabc))) := by
  have hb : EssentiallySelfAdjointOn (hbosonicFockDom Hs99 D99)
      (hbosonicFockOp Hs99 D99 (A99 fabc)) :=
    hbosonicFock_esa (A99 fabc) polyGaussCore_dense
      (ymHamiltonian_symmetricOn (coreRepPoly 99) fabc) (ym_h_esa fabc)
  exact essentiallySelfAdjointOn_of_eq_dom
    (pushDom_lpFiniteModes_eq_hbosonicFockDom e)
    (fun x => pushOp_dGammaOp_apply e fabc x) hb

theorem ymFockCol_esa_of_hbosonic (e : ℕ ≃ (Fin 99 →₀ ℕ))
    (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) :
    EssentiallySelfAdjointOn (lpFiniteModes Conf) (dGammaOp (ymFockCol e fabc)) :=
  essentiallySelfAdjointOn_of_pushOp (fockEquivHbosonicFock e).toLinearIsometry
    (dGammaOp (ymFockCol e fabc)) (ymFockCol_esa_hbosonic_bridge e fabc)

end

end BookProof.YangMillsFockOccupation
