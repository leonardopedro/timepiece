import BookProof.Phi4.ChapterScalarPairedPathAction

/-!
# Action mismatch for supported window vectors (`X3c`)

The `5` Krylov columns of each paired-response cell are supported on the
`210` support rows.  This module lifts the per-row action error to the whole
support sum and gives the mismatch between the exact inner-adjoint action and
the rational `pairedMmid` matrix action.
-/

namespace BookProof.Phi4.PairedAction

open BookProof.Phi4
open BookProof.Phi4.LiveMatrix
open BookProof.Phi4.PairedResponseWindow
open BookProof.Phi4.PairedResponseSupport
open BookProof.Phi4.PairedResponsePath
open BookProof.Phi4.PairedResponseWide
open BookProof.ChapterStoneResolvent BookProof.EsaClosure BookProof.StoneBridge
open BookProof.HermiteCore BookProof.HermiteProductCore BookProof.HermiteProductBasis
open BookProof.YangMillsHermite
open MvPolynomial Matrix
open scoped InnerProductSpace

lemma pairedWindowBasisCLM_mem_domain_of_occ {V : Fin 5 → Fin 450 → QI}
    (hzero : pairedColZeroOffOK V = true) {T : UnboundedSelfAdjoint (L2d 4)}
    (hdom : ∀ a : Occ, hermiteMvLp (toF a) ∈ T.domain) (v : Fin 5 → ℂ) :
    pairedWindowBasisCLM V v ∈ T.domain := by
  rw [pairedWindowBasisCLM_eq_support_sum hzero v]
  exact Submodule.sum_mem _ fun r _ =>
    Submodule.smul_mem _ _ (hdom (pairedSupportFun r))

lemma pairedMmid_mulVec_eq_support_sum (lam wq : ℚ)
    (V : Fin 5 → Fin 450 → QI) (v : Fin 5 → ℂ) :
    toCMat (pairedMmid lam wq V) *ᵥ v =
      ∑ r : Fin 210,
        ((toCMat (pairedVs V) *ᵥ v) r) •
          (fun i : Fin 450 =>
            BookProof.Phi4.MomRankTwo.toComplex (pairedBmidQI lam wq i r)) := by
  funext i
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  change (BookProof.Phi4.MomRankTwo.toCMat
      (pairedBmidQI lam wq * pairedVs V) *ᵥ v) i = _
  rw [BookProof.Phi4.MomRankTwo.toCMat_mul]
  rw [← Matrix.mulVec_mulVec v (BookProof.Phi4.MomRankTwo.toCMat (pairedBmidQI lam wq))
    (BookProof.Phi4.MomRankTwo.toCMat (pairedVs V))]
  simp only [Matrix.mulVec, dotProduct]
  apply Finset.sum_congr rfl
  intro r _
  exact mul_comm _ _

lemma pairedWindowSpan_sum_smul {ι : Type*} (s : Finset ι)
    (a : ι → ℂ) (u : ι → Fin 450 → ℂ) :
    pairedWindowSpan (∑ r ∈ s, a r • u r) =
      ∑ r ∈ s, a r • pairedWindowSpan (u r) := by
  unfold pairedWindowSpan
  rw [map_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [map_smul]

set_option maxHeartbeats 1000000 in
lemma pairedWindowOp_sub_pairedMmid_le
    {V : Fin 5 → Fin 450 → QI} (hzero : pairedColZeroOffOK V = true)
    (hVnorm : ∀ j : Fin 5, frobSqVec (V j) ≤ (1 : ℚ) + 1 / 10 ^ 12)
    {T : UnboundedSelfAdjoint (L2d 4)} {lam wq : ℚ}
    (hdom : ∀ a : Occ, hermiteMvLp (toF a) ∈ T.domain)
    (hcol : ∀ r : Fin 210,
      ‖T.op ⟨hermiteMvLp (toF (pairedSupportFun r)), hdom (pairedSupportFun r)⟩ -
        pairedWindowSpan (fun i : Fin 450 =>
          BookProof.Phi4.MomRankTwo.toComplex (pairedBmidQI lam wq i r))‖ ≤
        (1 / 10 ^ 12 : ℝ))
    (v : Fin 5 → ℂ) :
    ‖T.op ⟨pairedWindowBasisCLM V v,
        pairedWindowBasisCLM_mem_domain_of_occ hzero hdom v⟩ -
      pairedWindowSpan (toCMat (pairedMmid lam wq V) *ᵥ v)‖ ≤
      (2100 / 10 ^ 12 : ℝ) * ‖v‖ := by
  let α : Fin 210 → ℂ := fun r => (toCMat (pairedVs V) *ᵥ v) r
  let e : Fin 210 → L2d 4 := fun r => hermiteMvLp (toF (pairedSupportFun r))
  let bcol : Fin 210 → L2d 4 := fun r =>
    pairedWindowSpan (fun i : Fin 450 =>
      BookProof.Phi4.MomRankTwo.toComplex (pairedBmidQI lam wq i r))
  have hW := pairedWindowBasisCLM_eq_support_sum hzero v
  have hsub : (⟨pairedWindowBasisCLM V v,
      pairedWindowBasisCLM_mem_domain_of_occ hzero hdom v⟩ : T.domain) =
      ∑ r : Fin 210, α r • (⟨e r, hdom (pairedSupportFun r)⟩ : T.domain) := by
    apply Subtype.ext
    simpa [α, e, Submodule.coe_sum, Submodule.coe_smul] using hW
  have hTsum : T.op ⟨pairedWindowBasisCLM V v,
      pairedWindowBasisCLM_mem_domain_of_occ hzero hdom v⟩ =
      ∑ r : Fin 210, α r •
        T.op ⟨e r, hdom (pairedSupportFun r)⟩ := by
    rw [hsub]
    simp only [map_sum, map_smul]
  have hMsum : pairedWindowSpan (toCMat (pairedMmid lam wq V) *ᵥ v) =
      ∑ r : Fin 210, α r • bcol r := by
    rw [pairedMmid_mulVec_eq_support_sum lam wq V v]
    exact pairedWindowSpan_sum_smul Finset.univ α
      (fun r i => BookProof.Phi4.MomRankTwo.toComplex (pairedBmidQI lam wq i r))
  rw [hTsum, hMsum]
  have hdiff : (∑ r : Fin 210, α r • T.op ⟨e r, hdom (pairedSupportFun r)⟩) -
      (∑ r : Fin 210, α r • bcol r) =
      ∑ r : Fin 210, α r •
        (T.op ⟨e r, hdom (pairedSupportFun r)⟩ - bcol r) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro r _
    rw [smul_sub]
  rw [hdiff]
  have hsum : ‖∑ r : Fin 210, α r •
        (T.op ⟨e r, hdom (pairedSupportFun r)⟩ - bcol r)‖ ≤
      ∑ r : Fin 210, ‖α r‖ *
        ‖T.op ⟨e r, hdom (pairedSupportFun r)⟩ - bcol r‖ := by
    refine (norm_sum_le _ _).trans ?_
    apply Finset.sum_le_sum
    intro r _
    rw [norm_smul]
  refine hsum.trans ?_
  have hα : ∀ r : Fin 210, ‖α r‖ ≤ 10 * ‖v‖ := by
    intro r
    dsimp [α]
    rw [Matrix.mulVec, dotProduct]
    have hrow : ∑ j : Fin 5,
        ‖toCMat (pairedVs V) r j * v j‖ ≤ 10 * ‖v‖ := by
      have hterm : ∀ j : Fin 5,
          ‖toCMat (pairedVs V) r j‖ ≤ 2 := by
        intro j
        have hmem : normSqQI (pairedVs V r j) ≤ frobSqVec (V j) := by
          have hv : pairedVs V r j = V j (pairedSupportRows r) := rfl
          rw [hv]
          unfold frobSqVec
          exact Finset.single_le_sum (f := fun i : Fin 450 => normSqQI (V j i))
            (fun i _ => by unfold normSqQI; positivity)
            (Finset.mem_univ (pairedSupportRows r))
        have hsqQ : normSqQI (pairedVs V r j) ≤ (1 : ℚ) + 1 / 10 ^ 12 :=
          hmem.trans (hVnorm j)
        have hsqR : ‖toCMat (pairedVs V) r j‖ ^ 2 ≤ (2 : ℝ) := by
          change ‖BookProof.Phi4.MomRankTwo.toComplex (pairedVs V r j)‖ ^ 2 ≤ 2
          rw [norm_toCMat_entry_sq]
          have h1 : ((normSqQI (pairedVs V r j) : ℚ) : ℝ) ≤
              ((1 : ℚ) + 1 / 10 ^ 12 : ℚ) := by exact_mod_cast hsqQ
          norm_num at h1 ⊢
          linarith
        have hnorm_nonneg : 0 ≤ ‖toCMat (pairedVs V) r j‖ := norm_nonneg _
        have hle_sqrt : ‖toCMat (pairedVs V) r j‖ ≤ Real.sqrt 2 := by
          rw [← Real.sqrt_sq hnorm_nonneg]
          exact Real.sqrt_le_sqrt hsqR
        have hsqrt_le : Real.sqrt 2 ≤ 2 := by
          rw [Real.sqrt_le_iff]
          constructor <;> norm_num
        exact hle_sqrt.trans hsqrt_le
      have hvterm : ∀ j : Fin 5, ‖v j‖ ≤ ‖v‖ := fun j => norm_le_pi_norm v j
      calc ∑ j : Fin 5, ‖toCMat (pairedVs V) r j * v j‖
          = ∑ j : Fin 5, ‖toCMat (pairedVs V) r j‖ * ‖v j‖ := by
            apply Finset.sum_congr rfl
            intro j _
            rw [norm_mul]
        _ ≤ ∑ j : Fin 5, 2 * ‖v‖ := by
            apply Finset.sum_le_sum
            intro j _
            exact mul_le_mul (hterm j) (hvterm j) (norm_nonneg _) (by norm_num)
        _ = 10 * ‖v‖ := by
            simp [Fin.sum_univ_five]
            ring
    calc ‖∑ j : Fin 5, toCMat (pairedVs V) r j * v j‖
        ≤ ∑ j : Fin 5, ‖toCMat (pairedVs V) r j * v j‖ :=
          norm_sum_le _ _
      _ ≤ 10 * ‖v‖ := hrow
  calc ∑ r : Fin 210, ‖α r‖ *
        ‖T.op ⟨e r, hdom (pairedSupportFun r)⟩ - bcol r‖
      ≤ ∑ r : Fin 210, (10 * ‖v‖) * (1 / 10 ^ 12 : ℝ) := by
        apply Finset.sum_le_sum
        intro r _
        exact mul_le_mul (hα r) (by simpa [e, bcol] using hcol r)
          (norm_nonneg _) (by positivity)
    _ = (2100 / 10 ^ 12 : ℝ) * ‖v‖ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
        norm_num
        ring

-- Specialized mismatch lemmas for the three paired-response cells.
lemma pairedBaseWindowOp_sub_mmid_le (v : Fin 5 → ℂ) :
    ‖(innerSelfAdjoint unitParams).op
        ⟨pairedWindowBasisCLM pairedBaseBasis v,
          pairedWindowBasisCLM_mem_domain_of_occ pairedBase_colZeroOff
            (fun a => pairedMom_hermiteMvLp_mem_domain (p := unitParams) a) v⟩ -
      pairedWindowSpan (toCMat (pairedMmid 1 1 pairedBaseBasis) *ᵥ v)‖ ≤
      (2100 / 10 ^ 12 : ℝ) * ‖v‖ :=
  pairedWindowOp_sub_pairedMmid_le pairedBase_colZeroOff
    (fun j => (paired_base_col_normSq_bounds j).2)
    (fun a => pairedMom_hermiteMvLp_mem_domain (p := unitParams) a)
    pairedBase_action_col_err_le v

lemma pairedCoupledWindowOp_sub_mmid_le (v : Fin 5 → ℂ) :
    ‖(innerSelfAdjoint pairedCoupledParams).op
        ⟨pairedWindowBasisCLM pairedCoupledBasis v,
          pairedWindowBasisCLM_mem_domain_of_occ pairedCoupled_colZeroOff
            (fun a => pairedMom_hermiteMvLp_mem_domain (p := pairedCoupledParams) a) v⟩ -
      pairedWindowSpan (toCMat (pairedMmid (11 / 10) 1 pairedCoupledBasis) *ᵥ v)‖ ≤
      (2100 / 10 ^ 12 : ℝ) * ‖v‖ :=
  pairedWindowOp_sub_pairedMmid_le pairedCoupled_colZeroOff
    (fun j => (paired_coupled_col_normSq_bounds j).2)
    (fun a => pairedMom_hermiteMvLp_mem_domain (p := pairedCoupledParams) a)
    pairedCoupled_action_col_err_le v

lemma pairedSpreadWindowOp_sub_mmid_le (v : Fin 5 → ℂ) :
    ‖(pairedWideSelfAdjoint unitParams (3 / 2)).op
        ⟨pairedWindowBasisCLM pairedSpreadBasis v,
          pairedWindowBasisCLM_mem_domain_of_occ pairedSpread_colZeroOff
            (fun a => paired_hermiteMvLp_mem_domain (p := unitParams) (3 / 2) a) v⟩ -
      pairedWindowSpan (toCMat (pairedMmid 1 (3 / 2) pairedSpreadBasis) *ᵥ v)‖ ≤
      (2100 / 10 ^ 12 : ℝ) * ‖v‖ :=
  pairedWindowOp_sub_pairedMmid_le pairedSpread_colZeroOff
    (fun j => (paired_spread_col_normSq_bounds j).2)
    (fun a => paired_hermiteMvLp_mem_domain (p := unitParams) (3 / 2) a)
    pairedSpread_action_col_err_le v

end BookProof.Phi4.PairedAction
