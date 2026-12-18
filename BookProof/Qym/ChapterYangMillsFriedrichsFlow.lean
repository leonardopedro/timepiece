import BookProof.ChapterSecondQuantizationFriedrichs
import BookProof.Qym.ChapterYangMillsNonAbelianEsa

/-!
# Unconditional Friedrichs/Stone-flow `n`-particle factorization for Yang–Mills

Workstream `Y6` of `PLAN_LEAN_SPECIALIST_QYM_FLOW.md`.  The abstract conservation
theorems of `BookProof.SecondQuantizationFriedrichs` are instantiated directly on
the gauge-fixed one-particle Yang–Mills Hamiltonian `ymHamiltonian`.

* `ymPosSymOp` — `H₁ = ½Σπ² + ½ΣB²` on the Gauss–polynomial core of `L²(ℝ⁹⁹)` as a
  positive symmetric operator.
* `ym_outerStoneFlow_eq_gammaBosonic` — the outer Stone flow is the second
  quantization of the one-particle Friedrichs Stone flow:
  `Γ(e^{-it h_F}) = e^{-it (dΓ(h))_F}` on `hbosonicFock (L²(ℝ⁹⁹))`.
* `ym_outer_purePow_return_amplitude` — the pure-product return amplitude factors as
  the `n`-th power of the one-particle return amplitude.
* `ym_outer_return_prob_error` and `ym_outer_return_prob_power_error` — the
  `n`-particle return-probability error from one-particle approximations.

No mass gap, continuum limit, or global existence is claimed.  The module is
`sorry`-free and `axiom`-free.
-/

namespace BookProof.YangMillsFriedrichsFlow

open scoped TensorProduct InnerProductSpace Complex
open BookProof.YangMillsHermite
open BookProof.HermiteProductCore
open BookProof.YangMillsNonAbelianEsa
open BookProof.FriedrichsExtension
open BookProof.SecondQuantizationFriedrichs
open BookProof.StoneBridge
open BookProof.TensorCore
open BookProof.TensorPerm
open BookProof.FockStatistics
open BookProof.SecondQuantizationCore
open BookProof.ChapterStoneResolvent
open BookProof.ReducedEsa

noncomputable section

/-! ## The one-particle positive symmetric operator -/

/-- The gauge-fixed one-particle Yang–Mills Hamiltonian `H₁ = ½Σπ² + ½ΣB²` on
the dense Gauss–polynomial core of `L²(ℝ⁹⁹)`, as a `PosSymOp`. -/
def ymPosSymOp (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) :
    PosSymOp (L2dSpace 99).carrier where
  dom := polyGaussCore (d := 99)
  op := ymHamiltonian (coreRepPoly 99) fabc
  sym := ymHamiltonian_symmetricOn (coreRepPoly 99) fabc
  pos := ymHamiltonian_quadForm_nonneg (coreRepPoly 99) fabc

/-- The Gauss–polynomial core is dense in `L²(ℝ⁹⁹)`. -/
theorem ymPosSymOp_dense (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) :
    Dense ((ymPosSymOp fabc).dom : Set (L2dSpace 99).carrier) := by
  simpa [ymPosSymOp] using polyGaussCore_dense (d := 99)

/-- The bundled self-adjoint Friedrichs extension of the one-particle
Yang–Mills Hamiltonian. -/
def ymInnerFriedrichsUSA (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) :
    UnboundedSelfAdjoint (L2d 99) :=
  friedrichsUSA (ymPosSymOp fabc) (ymPosSymOp_dense fabc)

/-- The bundled self-adjoint Friedrichs extension of the second-quantized
Yang–Mills Hamiltonian on `hbosonicFock (L²(ℝ⁹⁹))`. -/
def ymOuterFriedrichsUSA (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) :
    UnboundedSelfAdjoint (hbosonicFock (L2dSpace 99)) :=
  hbosonicFriedrichsUSA (ymPosSymOp fabc) (ymPosSymOp_dense fabc)

/-- The one-particle Friedrichs Stone flow `e^{-it h_F}`. -/
def ymInnerStoneFlow (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) (t : ℝ) :
    L2d 99 →L[ℂ] L2d 99 :=
  (ymInnerFriedrichsUSA fabc).stoneU t

/-- The outer Friedrichs Stone flow `e^{-it (dΓ(h))_F}`. -/
def ymOuterStoneFlow (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) (t : ℝ) :
    hbosonicFock (L2dSpace 99) →L[ℂ] hbosonicFock (L2dSpace 99) :=
  (ymOuterFriedrichsUSA fabc).stoneU t

/-- **Outer Stone flow as `Γ` of the one-particle flow**:
`Γ(e^{-it h_F}) = e^{-it (dΓ(h))_F}` on the bosonic Fock space of `L²(ℝ⁹⁹)`. -/
theorem ym_outerStoneFlow_eq_gammaBosonic (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) (t : ℝ) :
    ymOuterStoneFlow fabc t =
      gammaBosonicCompleteCLM (L2dSpace 99) (ymInnerStoneFlow fabc t)
        ((ymInnerFriedrichsUSA fabc).norm_stoneU_apply t) := by
  unfold ymOuterStoneFlow ymInnerStoneFlow ymOuterFriedrichsUSA ymInnerFriedrichsUSA
  exact (gammaBosonic_stoneU_eq_friedrichs_stoneU (ymPosSymOp fabc)
    (ymPosSymOp_dense fabc) t).symm

/-! ## Pure-product states and return amplitudes -/

private theorem mem_cbosonic_purePow (n : ℕ) (ψ : L2d 99) :
    sectorEmb (L2dSpace 99) n (purePow (L2dSpace 99) n (fun _ => ψ)) ∈
      sector (cbosonicProj (L2dSpace 99) n) := by
  rw [mem_cbosonicSector_iff (L2dSpace 99) n]
  intro σ
  rw [show (cpermRep (L2dSpace 99) n).act σ
        (sectorEmb (L2dSpace 99) n (purePow (L2dSpace 99) n (fun _ => ψ))) =
      sectorEmb (L2dSpace 99) n
        ((permRep (L2dSpace 99) n).act σ (purePow (L2dSpace 99) n (fun _ => ψ))) from
      (permRep (L2dSpace 99) n).completionRep_act_coe σ _,
    permRep_act, permOp_purePow]
  rfl

/-- Symmetric `n`-particle pure product state `ψ^{⊗ n}` in sector `n` of
`hbosonicFock (L²(ℝ⁹⁹))`. -/
def ymPurePowBosonicState (n : ℕ) (ψ : L2d 99) :
    hbosonicFock (L2dSpace 99) :=
  lp.single (E := fun k => ↥(sector (cbosonicProj (L2dSpace 99) k))) 2 n
    ⟨sectorEmb (L2dSpace 99) n (purePow (L2dSpace 99) n (fun _ => ψ)),
      mem_cbosonic_purePow n ψ⟩

private theorem gammaSectorCLM_sectorEmb_purePow
    (U : L2d 99 →L[ℂ] L2d 99) (hU : ∀ x, ‖U x‖ = ‖x‖) (n : ℕ) (ψ : L2d 99) :
    gammaSectorCLM (L2dSpace 99) U hU n
        (sectorEmb (L2dSpace 99) n (purePow (L2dSpace 99) n (fun _ => ψ))) =
      sectorEmb (L2dSpace 99) n (purePow (L2dSpace 99) n (fun _ => U ψ)) := by
  rw [gammaSectorCLM_coe]
  congr 1
  induction n with
  | zero => rfl
  | succ m ih =>
      rw [purePow_succ, purePow_succ, gammaPowIsometry_tmul]
      exact congrArg (U ψ ⊗ₜ[ℂ] ·) ih

private theorem gammaBosonicCompleteCLM_ymPurePowBosonicState
    (U : L2d 99 →L[ℂ] L2d 99) (hU : ∀ x, ‖U x‖ = ‖x‖) (n : ℕ) (ψ : L2d 99) :
    gammaBosonicCompleteCLM (L2dSpace 99) U hU (ymPurePowBosonicState n ψ) =
      ymPurePowBosonicState n (U ψ) := by
  unfold ymPurePowBosonicState
  rw [gammaBosonicCompleteCLM_single]
  congr 1
  apply Subtype.ext
  exact gammaSectorCLM_sectorEmb_purePow U hU n ψ

/-- **Tensor-power factorization of the outer Yang–Mills return amplitude**:
for any one-particle state `ψ` and time `t`,
`⟪ψ^{⊗ n}, e^{-it H_out} ψ^{⊗ n}⟫ = ⟪ψ, e^{-it H_in} ψ⟫ ^ n`. -/
theorem ym_outer_purePow_return_amplitude (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) (t : ℝ)
    (n : ℕ) (ψ : L2d 99) :
    ⟪ymPurePowBosonicState n ψ, ymOuterStoneFlow fabc t (ymPurePowBosonicState n ψ)⟫_ℂ =
      (⟪ψ, ymInnerStoneFlow fabc t ψ⟫_ℂ) ^ n := by
  rw [ym_outerStoneFlow_eq_gammaBosonic fabc t,
    gammaBosonicCompleteCLM_ymPurePowBosonicState]
  unfold ymPurePowBosonicState ymInnerStoneFlow
  rw [lp.inner_single_left, lp.single_apply_self]
  change ⟪sectorEmb (L2dSpace 99) n (purePow (L2dSpace 99) n (fun _ => ψ)),
      sectorEmb (L2dSpace 99) n
        (purePow (L2dSpace 99) n (fun _ => (ymInnerFriedrichsUSA fabc).stoneU t ψ))⟫_ℂ =
    (⟪ψ, (ymInnerFriedrichsUSA fabc).stoneU t ψ⟫_ℂ) ^ n
  rw [(sectorEmb (L2dSpace 99) n).inner_map_map, inner_purePow]
  simp

/-! ## Return probabilities and their error bounds -/

/-- The `n`-particle outer return probability of the pure product state `ψ^{⊗ n}`. -/
def ymOuterReturnProb (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) (t : ℝ) (n : ℕ)
    (ψ : L2d 99) : ℝ :=
  ‖⟪ymPurePowBosonicState n ψ,
    ymOuterStoneFlow fabc t (ymPurePowBosonicState n ψ)⟫_ℂ‖ ^ 2

/-- The exact one-particle return probability of `ψ` under `e^{-it h_F}`. -/
def ymInnerReturnProb (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) (t : ℝ)
    (ψ : L2d 99) : ℝ :=
  ‖⟪ψ, ymInnerStoneFlow fabc t ψ⟫_ℂ‖ ^ 2

/-- The return probability of the pure product state factors exactly. -/
theorem ym_outer_purePow_return_prob_eq (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) (t : ℝ)
    (n : ℕ) (ψ : L2d 99) :
    ymOuterReturnProb fabc t n ψ = (ymInnerReturnProb fabc t ψ) ^ n := by
  unfold ymOuterReturnProb ymInnerReturnProb
  rw [ym_outer_purePow_return_amplitude, norm_pow]
  rw [← pow_mul, ← pow_mul, Nat.mul_comm n 2]

private theorem pow_sub_pow_norm_le (a b : ℂ) (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) :
    ∀ n : ℕ, ‖a ^ n - b ^ n‖ ≤ (n : ℝ) * ‖a - b‖
  | 0 => by simp
  | n + 1 => by
      have ih := pow_sub_pow_norm_le a b ha hb n
      have hsplit : a ^ (n + 1) - b ^ (n + 1) =
          a * (a ^ n - b ^ n) + (a - b) * b ^ n := by
        ring
      have hbn : ‖b ^ n‖ ≤ 1 := by
        rw [norm_pow]
        exact pow_le_one₀ (norm_nonneg b) hb
      rw [hsplit]
      calc ‖a * (a ^ n - b ^ n) + (a - b) * b ^ n‖
          ≤ ‖a * (a ^ n - b ^ n)‖ + ‖(a - b) * b ^ n‖ := norm_add_le _ _
        _ = ‖a‖ * ‖a ^ n - b ^ n‖ + ‖a - b‖ * ‖b ^ n‖ := by
            rw [norm_mul, norm_mul]
        _ ≤ 1 * ((n : ℝ) * ‖a - b‖) + ‖a - b‖ * 1 := by
            gcongr
        _ = ((n + 1 : ℕ) : ℝ) * ‖a - b‖ := by
            push_cast
            ring

/-- **`n`-particle outer return-probability error**: if `b` approximates the
one-particle amplitude `⟪ψ, e^{-it h_F} ψ⟫` within `η`, then the `n`-particle
return probability is within `2 (n η) + (n η)^2` of `|b^n|²`. -/
theorem ym_outer_return_prob_error (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) (t : ℝ)
    (n : ℕ) (ψ : L2d 99) (hψ : ‖ψ‖ ≤ 1) (b : ℂ) (hb : ‖b‖ ≤ 1) {η : ℝ}
    (hamp : ‖⟪ψ, ymInnerStoneFlow fabc t ψ⟫_ℂ - b‖ ≤ η) :
    |ymOuterReturnProb fabc t n ψ - ‖b ^ n‖ ^ 2| ≤
      2 * ((n : ℝ) * η) + ((n : ℝ) * η) ^ 2 := by
  rw [ymOuterReturnProb, ym_outer_purePow_return_amplitude]
  set a : ℂ := ⟪ψ, ymInnerStoneFlow fabc t ψ⟫_ℂ
  have ha : ‖a‖ ≤ 1 := by
    calc ‖a‖ = ‖⟪ψ, ymInnerStoneFlow fabc t ψ⟫_ℂ‖ := rfl
      _ ≤ ‖ψ‖ * ‖ymInnerStoneFlow fabc t ψ‖ := norm_inner_le_norm _ _
      _ = ‖ψ‖ * ‖ψ‖ := by
          rw [ymInnerStoneFlow, (ymInnerFriedrichsUSA fabc).norm_stoneU_apply t ψ]
      _ ≤ 1 * 1 := mul_le_mul hψ hψ (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have han : ‖a ^ n‖ ≤ 1 := by
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg a) ha
  have hbn : ‖b ^ n‖ ≤ 1 := by
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg b) hb
  have hpow : ‖a ^ n - b ^ n‖ ≤ (n : ℝ) * η :=
    (pow_sub_pow_norm_le a b ha hb n).trans
      (mul_le_mul_of_nonneg_left hamp (Nat.cast_nonneg n))
  have hη0 : 0 ≤ η := le_trans (norm_nonneg _) hamp
  have hdiff : |‖a ^ n‖ - ‖b ^ n‖| ≤ ‖a ^ n - b ^ n‖ :=
    abs_norm_sub_norm_le _ _
  have hsum : ‖a ^ n‖ + ‖b ^ n‖ ≤ 2 := by linarith
  have hprod : |‖a ^ n‖ ^ 2 - ‖b ^ n‖ ^ 2| ≤ |‖a ^ n‖ - ‖b ^ n‖| * 2 :=
    by
      have hsplit : ‖a ^ n‖ ^ 2 - ‖b ^ n‖ ^ 2 =
          (‖a ^ n‖ - ‖b ^ n‖) * (‖a ^ n‖ + ‖b ^ n‖) := by ring
      rw [hsplit, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
      exact mul_le_mul_of_nonneg_left hsum (abs_nonneg _)
  have hprod2 : |‖a ^ n‖ ^ 2 - ‖b ^ n‖ ^ 2| ≤ 2 * ((n : ℝ) * η) := by
    calc |‖a ^ n‖ ^ 2 - ‖b ^ n‖ ^ 2|
        ≤ |‖a ^ n‖ - ‖b ^ n‖| * 2 := hprod
      _ ≤ ‖a ^ n - b ^ n‖ * 2 := mul_le_mul_of_nonneg_right hdiff (by norm_num)
      _ ≤ ((n : ℝ) * η) * 2 := mul_le_mul_of_nonneg_right hpow (by norm_num)
      _ = 2 * ((n : ℝ) * η) := by ring
  have hsq : 0 ≤ ((n : ℝ) * η) ^ 2 := sq_nonneg _
  linarith

/-- **Power form of the return-probability bound**: if `b` is a one-particle
approximation whose probability differs from the exact one-particle return
probability `P₁` by at most `ε₁`, then the `n`-th power `Pₙ := (‖b‖²)ⁿ` differs
from `P₁ⁿ` by at most `n ε₁`. -/
theorem ym_outer_return_prob_power_error (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) (t : ℝ)
    (n : ℕ) (ψ : L2d 99) (b : ℂ) {ε₁ : ℝ}
    (hb0 : 0 ≤ ‖b‖ ^ 2) (hb1 : ‖b‖ ^ 2 ≤ 1)
    (hp0 : 0 ≤ ymInnerReturnProb fabc t ψ) (hp1 : ymInnerReturnProb fabc t ψ ≤ 1)
    (hprob : |‖b‖ ^ 2 - ymInnerReturnProb fabc t ψ| ≤ ε₁) :
    |(‖b‖ ^ 2) ^ n - (ymInnerReturnProb fabc t ψ) ^ n| ≤ (n : ℝ) * ε₁ := by
  have hstep : ∀ (a c : ℝ) (n : ℕ), 0 ≤ a → 0 ≤ c → a ≤ 1 → c ≤ 1 →
      |a ^ n - c ^ n| ≤ (n : ℝ) * |a - c| := by
    intro a c n ha hc ha1 hc1
    induction n with
    | zero => simp
    | succ n ih =>
        have hsplit : a ^ (n + 1) - c ^ (n + 1) = a * (a ^ n - c ^ n) + (a - c) * c ^ n := by
          ring
        have hcn : 0 ≤ c ^ n := pow_nonneg hc n
        have hcn1 : c ^ n ≤ 1 := pow_le_one₀ hc hc1
        rw [hsplit]
        calc |a * (a ^ n - c ^ n) + (a - c) * c ^ n|
            ≤ |a * (a ^ n - c ^ n)| + |(a - c) * c ^ n| := abs_add_le _ _
          _ = |a| * |a ^ n - c ^ n| + |a - c| * |c ^ n| := by
              rw [abs_mul, abs_mul]
          _ = a * |a ^ n - c ^ n| + |a - c| * c ^ n := by
              rw [abs_of_nonneg ha, abs_of_nonneg hcn]
          _ ≤ 1 * ((n : ℝ) * |a - c|) + |a - c| * 1 := by
              gcongr
          _ = ((n + 1 : ℕ) : ℝ) * |a - c| := by
              push_cast
              ring
  have h := hstep (‖b‖ ^ 2) (ymInnerReturnProb fabc t ψ) n hb0 hp0 hb1 hp1
  exact h.trans (mul_le_mul_of_nonneg_left hprob (Nat.cast_nonneg n))

end

end BookProof.YangMillsFriedrichsFlow
