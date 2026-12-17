import BookProof.ChapterKopperman
import BookProof.Sirk.ChapterSirkCrtPrecision

/-!
# Chapter KoppermanBridge — Ultrafinitist `2M` `±1`-Commutator Formalism & ZFC Compatibility

This module packages the unifying bridge showing that the `2M`-dimensional `±1`-commutator
ultrafinitist Mehler–Kopperman–Hashimoto–SIRK formalism (`BookProof/Ultrafinitism/`) is a
viable, self-contained foundational framework for mathematics involving **Quantum Hamiltonians**,
while being **approximately numerically compatible with ZFC** for large enough `M` (and large
enough CRT scale `S`) through the Kopperman formalism:

1. **Ultrafinitist `2M` `±1`-commutator core (`tent2M_core_summary`):** global zero trace,
   uniform unit commutator bound `‖[a_M, a_M†]‖_op ≤ 1`, physical-sector agreement with `a_M† a_M`,
   and logarithmic Krylov feasibility `⌊log₂ M⌋ + 3 ≤ M`.
2. **Exact horizon coherence (`tent2M_horizon_enlargement_coherent`):** zero-padded physical-sector
   embeddings `M₁ ≤ M₂` preserve inner products and cleared ladder words identically.
3. **Kopperman–CRT numerical compatibility (`exists_tent2M_horizon_for_tol`,
   `exists_tent2M_mirror_contraction_lt`, `exists_gegenbauer_param_for_pm_one_commutator`,
   `kopperman_bridge_substrate_and_invariance`, `exists_crt_scale_for_tent2M_seed_tol`,
   `kopperman_tent2M_zfc_numerical_compatibility`, `kopperman_tent2M_exact_rational_agreement`):**
   connects the separable Kopperman substrate and `Π⁰₂` arithmetic invariance (`ZFSet`-agnostic) to
   CRT finite precision and ZFC Hilbert-space resolvent/SIRK predictions.

## Honest boundary

This module establishes approximate numerical compatibility specifically for **Quantum-Hamiltonian
resolvent and spectral computations** on finite-horizon physical sectors `0 ≤ k < M` as `M`
and CRT precision `S` grow; it does **not** claim equivalence with all of general ZFC set theory
(uncountable cardinals, non-measurable sets, or arbitrary non-Hamiltonian foundations), and
`standard_pi02_truth_invariant` is the checked arithmetic invariance proxy over Lean's standard `ℕ`.

Everything is `sorry`-free and uses only Lean's standard axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

namespace BookProof.Ultrafinitism.ChapterKoppermanBridge

open scoped BigOperators Matrix
open BookProof.ChapterKopperman
open BookProof.ChapterSirkEndToEnd
open BookProof.SirkCrtPrecision
open BookProof.Ultrafinitism.ChapterGegenbauerCCR
open BookProof.Ultrafinitism.ChapterUltrafinitistSirk

/-- **Self-contained `2M` `±1`-commutator U-SIRK core:** packages unit commutator bound
`OpBound (tentCommMat M) 1`, exact zero trace, physical-sector Hamiltonian equality with
`a_M† a_M`, and logarithmic Krylov order feasibility `⌊log₂ M⌋ + 3 ≤ M`. -/
theorem tent2M_core_summary (M : ℕ) (hM : 8 ≤ M) :
    OpBound (tentCommMat M) 1 ∧
      (∑ k : Fin (2 * M), tentCommOp M (Pi.single k 1) k) = 0 ∧
      (∀ (v : Fin (2 * M) → ℚ) (k : Fin (2 * M)),
        (k : ℕ) ≤ M → (tentNumMat M).mulVec v k = tentCreOp M (tentAnnOp M v) k) ∧
      Nat.log 2 M + 3 ≤ M := by
  obtain ⟨_, _, _, hm_le, _⟩ := tent_uSirk_order_mehler_feasible M hM
  exact ⟨tentCommMat_opBound_one M, trace_tent_ccr_eq_zero M,
    fun v k hk => tentNumMat_eq_tentCre_tentAnn_physical M v k hk, hm_le⟩

/-- **Exact horizon enlargement coherence:** passing from horizon `M₁` to any `M₂ ≥ M₁` via
`tentEmbedHorizon` preserves inner products on physical-sector vectors (`k < M₁`) and
intertwines cleared ladder words identically. -/
theorem tent2M_horizon_enlargement_coherent {M₁ M₂ : ℕ} (hM : M₁ ≤ M₂) (w : List Bool)
    (u v : Fin (2 * M₁) → ℚ) (c : ℕ) (hcM : c ≤ M₁) (hc : w.count true ≤ c)
    (hu : ∀ k : Fin (2 * M₁), M₁ ≤ (k : ℕ) → u k = 0)
    (hv : ∀ k : Fin (2 * M₁), M₁ - c ≤ (k : ℕ) → v k = 0) :
    tentDot (tentEmbedHorizon hM u) (tentEmbedHorizon hM v) = tentDot u v ∧
      tentWordApply M₂ w (tentEmbedHorizon hM v) =
        tentEmbedHorizon hM (tentWordApply M₁ w v) :=
  ⟨tentDot_tentEmbedHorizon hM u v hu fun k hk => hv k (Nat.le_trans (Nat.sub_le M₁ c) hk),
   tentWordApply_tentEmbedHorizon hM w v c hcM hc hv⟩

/-- **Horizon threshold for arbitrary precision `ε > 0`:** for every `ε > 0`, there is an
ultrafinitist horizon `M₀ ≥ 8` above which every `M ≥ M₀` achieves relative `U-SIRK` error
`1 / M < ε` inside the ZFC complex Hilbert space norm on `Fin (2 * M)` in `⌊log₂ M⌋ + 3`
steps. -/
theorem exists_tent2M_horizon_for_tol {ε : ℝ} (hε : 0 < ε) :
    ∃ M₀ : ℕ, 8 ≤ M₀ ∧ ∀ M : ℕ, M₀ ≤ M →
      (1 / (M : ℝ) < ε) ∧
      ∀ (dim : ℕ) (V : Matrix (Fin (2 * M)) (Fin dim) ℚ)
        (ΨB : Matrix (Fin dim) (Fin dim) ℚ) (v : Fin (2 * M) → ℚ),
        Vᵀ * V = 1 →
        (1 - (1 : ℚ) • uCompress V (tentShiftInvert M 2)) * ΨB = 1 →
        ΨB * (1 - (1 : ℚ) • uCompress V (tentShiftInvert M 2)) = 1 →
        InKrylovRange V (tentShiftInvert M 2) (Nat.log 2 M + 3) v →
        ‖ratMatToCLM (tentShiftedProp M 2 1) (ratToEuclidC v) -
            sirkApprox (ratMatToCLM V) (ratMatToCLM ΨB) (ratToEuclidC v)‖ ≤
          (1 / (M : ℝ)) * ‖ratToEuclidC v‖ := by
  refine ⟨max 8 (Nat.ceil (1 / ε) + 1), le_max_left _ _, fun M hM => ?_⟩
  have hM8 : 8 ≤ M := le_trans (le_max_left _ _) hM
  have hMpos : (0 : ℝ) < (M : ℝ) := by positivity
  have hceil : 1 / ε ≤ (Nat.ceil (1 / ε) : ℝ) := Nat.le_ceil (1 / ε)
  have hMgt : 1 / ε < (M : ℝ) := by
    have h1 : (Nat.ceil (1 / ε) + 1 : ℕ) ≤ M := le_trans (le_max_right _ _) hM
    have h2 : (Nat.ceil (1 / ε) : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast h1
    linarith
  have htol : 1 / (M : ℝ) < ε := by
    rw [div_lt_iff₀ hMpos]
    have := (div_lt_iff₀ hε).mp hMgt
    linarith
  exact ⟨htol, fun dim V ΨB v hV hΨ1 hΨ2 hK =>
    tent_uSirk_to_real_sirk_exact M dim hM8 V ΨB v hV hΨ1 hΨ2 hK⟩

/-- **Arbitrary mirror-sector resolvent contraction:** for `ε > 0` and shift `γ > 0`, large
enough horizon `M` forces the mirror-mode resolvent factor `(M + γ)⁻¹ < ε` (matching
`tentShiftInvert_mirror_bound`). -/
theorem exists_tent2M_mirror_contraction_lt {ε γ : ℝ} (hε : 0 < ε) (hγ : 0 < γ) :
    ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M → 1 / ((M : ℝ) + γ) < ε := by
  refine ⟨Nat.ceil (1 / ε) + 1, fun M hM => ?_⟩
  have hceil : 1 / ε ≤ (Nat.ceil (1 / ε) : ℝ) := Nat.le_ceil (1 / ε)
  have hMreal : (Nat.ceil (1 / ε) : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast hM
  have hpos : (0 : ℝ) < (M : ℝ) + γ := by positivity
  rw [div_lt_iff₀ hpos]
  have h1 : 1 / ε < (M : ℝ) + γ := by linarith
  have h2 := (div_lt_iff₀ hε).mp h1
  linarith

/-- **Gegenbauer-to-`±1` approximation at any tolerance:** for fixed horizon `M` and rational
tolerance `ε > 0`, a large enough hypersphere parameter `λ > 0` keeps the finite-sphere
commutator diagonal within `ε` of `+1` on physical modes and `-1` on mirror modes. -/
theorem exists_gegenbauer_param_for_pm_one_commutator (M : ℕ) {ε : ℚ} (hε : 0 < ε) :
    ∃ lam : ℚ, 0 < lam ∧ ∀ k : Fin (2 * M),
      ((k : ℕ) < M → |tentGegenbauerCommDiag lam M k - 1| < ε) ∧
      (M ≤ (k : ℕ) → |tentGegenbauerCommDiag lam M k + 1| < ε) := by
  let B : ℚ := 4 * (((2 * M + 2 : ℕ) : ℚ) ^ 2) + 1
  have hB : 0 < B := by positivity
  let lam : ℚ := B / ε
  have hlam : 0 < lam := div_pos hB hε
  refine ⟨lam, hlam, fun k => ?_⟩
  have hdiag := tentGegenbauerCommDiag_tendsto_pm_one hlam k
  constructor
  · intro hk
    have hnum1 : (((k : ℕ) + 2 : ℕ) : ℚ) ≤ ((2 * M + 2 : ℕ) : ℚ) := by
      exact_mod_cast Nat.add_le_add_right (Nat.le_of_lt (Nat.lt_trans hk (by omega))) 2
    have hnum_sq : (((k : ℕ) + 2 : ℕ) : ℚ) ^ 2 ≤ ((2 * M + 2 : ℕ) : ℚ) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hnum1 2
    have hltB : 4 * (((k : ℕ) + 2 : ℕ) : ℚ) ^ 2 < B := by
      dsimp only [B]
      linarith
    have hdiv : 4 * (((k : ℕ) + 2 : ℕ) : ℚ) ^ 2 / lam < B / lam :=
      div_lt_div_of_pos_right hltB hlam
    have hBlam : B / lam = ε := by
      dsimp only [lam]
      field_simp [hε.ne', hB.ne']
    exact lt_of_le_of_lt (hdiag.1 hk) (hBlam ▸ hdiv)
  · intro hk
    have hsub : 2 * M - (k : ℕ) + 1 ≤ 2 * M + 2 := by omega
    have hnum1 : ((2 * M - (k : ℕ) + 1 : ℕ) : ℚ) ≤ ((2 * M + 2 : ℕ) : ℚ) := by
      exact_mod_cast hsub
    have hnum_sq : ((2 * M - (k : ℕ) + 1 : ℕ) : ℚ) ^ 2 ≤ ((2 * M + 2 : ℕ) : ℚ) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hnum1 2
    have hltB : 4 * ((2 * M - (k : ℕ) + 1 : ℕ) : ℚ) ^ 2 < B := by
      dsimp only [B]
      linarith
    have hdiv : 4 * ((2 * M - (k : ℕ) + 1 : ℕ) : ℚ) ^ 2 / lam < B / lam :=
      div_lt_div_of_pos_right hltB hlam
    have hBlam : B / lam = ε := by
      dsimp only [lam]
      field_simp [hε.ne', hB.ne']
    exact lt_of_le_of_lt (hdiag.2 hk) (hBlam ▸ hdiv)

section SubstrateBridge

local instance : MeasurableSpace PhysMehler.Substrate := borel _

/-- **Kopperman substrate & invariance package:** collects separability of `PhysMehler.Substrate`,
nonemptiness of `Formalism Substrate`, existence of a countable dense decidable skeleton
(`substrate_decidable_skeleton`), and `ZFSet`-independent invariance of `Π⁰₂` arithmetic truth
across formalism models. -/
theorem kopperman_bridge_substrate_and_invariance :
    TopologicalSpace.SeparableSpace PhysMehler.Substrate ∧
      Nonempty (PhysMehler.Formalism PhysMehler.Substrate) ∧
      (∃ D : Set PhysMehler.Substrate, D.Countable ∧ Dense D) ∧
      (∀ (p : ℕ → ℕ → Bool) (F₁ F₂ : PhysMehler.Formalism PhysMehler.Substrate)
        (z₁ z₂ : ZFSet), PhysMehler.interpPi02 p F₁ z₁ ↔ PhysMehler.interpPi02 p F₂ z₂) :=
  ⟨kopperman_substrate_separable, PhysMehler.nonempty_formalism_substrate,
    PhysMehler.substrate_decidable_skeleton,
    fun p F₁ F₂ z₁ z₂ => standard_pi02_truth_invariant p F₁ F₂ z₁ z₂⟩

end SubstrateBridge

/-- **CRT seed quantization threshold for `Fin (2 * M)`:** for any real seed vector `v_real` on
`Fin (2 * M)` and any accuracy `η > 0`, there exist an unbounded-range CRT system and scale `S`
whose rational quantization lies within `η` of `v_real` in complex Hilbert-space norm. -/
theorem exists_crt_scale_for_tent2M_seed_tol (M : ℕ) (v_real : Fin (2 * M) → ℝ)
    {η : ℝ} (hη : 0 < η) :
    ∃ (k : ℕ) (sys : CrtSystem k) (S : ℕ),
      0 < S ∧
      (∀ i, 2 * (S : ℝ) * |v_real i| + 1 < (sys.modulus : ℝ)) ∧
      ‖WithLp.toLp 2 (fun i => (v_real i : ℂ)) -
          ratToEuclidC (crtQuantRealVec sys S v_real)‖ < η := by
  let S : ℕ := Nat.ceil (Real.sqrt ((2 * M : ℕ) : ℝ) / (2 * η)) + 1
  have hS : 0 < S := Nat.succ_pos _
  let Vmax : ℝ := ∑ i : Fin (2 * M), |v_real i|
  let B : ℕ := Nat.ceil (2 * (S : ℝ) * Vmax + 2)
  obtain ⟨k, sys, hmod⟩ := exists_crtSystem_gt B
  have hmod_real : (B : ℝ) < (sys.modulus : ℝ) := by exact_mod_cast hmod
  have hceilB : 2 * (S : ℝ) * Vmax + 2 ≤ (B : ℝ) := Nat.le_ceil _
  have hrange : ∀ i : Fin (2 * M), 2 * (S : ℝ) * |v_real i| + 1 < (sys.modulus : ℝ) := by
    intro i
    have hi : |v_real i| ≤ Vmax :=
      Finset.single_le_sum (fun j _ => abs_nonneg (v_real j)) (Finset.mem_univ i)
    have hS0 : (0 : ℝ) ≤ (S : ℝ) := Nat.cast_nonneg _
    have hmul : 2 * (S : ℝ) * |v_real i| ≤ 2 * (S : ℝ) * Vmax := by nlinarith
    linarith
  have hbound := crtQuantRealVec_error_le sys hS v_real hrange
  have hSceil : Real.sqrt ((2 * M : ℕ) : ℝ) / (2 * η) ≤ (Nat.ceil
      (Real.sqrt ((2 * M : ℕ) : ℝ) / (2 * η)) : ℝ) := Nat.le_ceil _
  have hSgt : Real.sqrt ((2 * M : ℕ) : ℝ) / (2 * η) < (S : ℝ) := by
    have h1 : (Nat.ceil (Real.sqrt ((2 * M : ℕ) : ℝ) / (2 * η)) : ℝ) + 1 = (S : ℝ) := by
      simp [S]
    linarith
  have hSpos : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr hS
  have herr_lt : Real.sqrt ((2 * M : ℕ) : ℝ) / (2 * (S : ℝ)) < η := by
    rw [div_lt_iff₀ (by positivity)]
    have h2 : Real.sqrt ((2 * M : ℕ) : ℝ) < (S : ℝ) * (2 * η) :=
      (div_lt_iff₀ (by positivity)).mp hSgt
    linarith
  exact ⟨k, sys, S, hS, hrange, lt_of_le_of_lt hbound herr_lt⟩

/-- **Headline Kopperman–CRT–`Tent2M` numerical compatibility theorem for Quantum Hamiltonians:**
under large enough horizon `M` and sufficiently accurate CRT/rational representation of a ZFC
resolvent flow and seed vector, the `2M` `±1`-commutator ultrafinitist U-SIRK computation agrees
with the ZFC complex Hilbert-space result within any target tolerance `ε > 0`. -/
theorem kopperman_tent2M_zfc_numerical_compatibility {M dim : ℕ} (hM : 8 ≤ M) {ε : ℝ}
    (flow : EuclideanSpace ℂ (Fin (2 * M)) →L[ℂ] EuclideanSpace ℂ (Fin (2 * M)))
    (V : Matrix (Fin (2 * M)) (Fin dim) ℚ) (ΨB : Matrix (Fin dim) (Fin dim) ℚ)
    (v_real : EuclideanSpace ℂ (Fin (2 * M))) (v_q : Fin (2 * M) → ℚ) (δ_op δ_seed : ℝ)
    (hV : Vᵀ * V = 1)
    (hΨB1 : (1 - (1 : ℚ) • uCompress V (tentShiftInvert M 2)) * ΨB = 1)
    (hΨB2 : ΨB * (1 - (1 : ℚ) • uCompress V (tentShiftInvert M 2)) = 1)
    (hK : InKrylovRange V (tentShiftInvert M 2) (Nat.log 2 M + 3) v_q)
    (hδ_op : ‖flow - ratMatToCLM (tentShiftedProp M 2 1)‖ ≤ δ_op)
    (hδ_seed : ‖v_real - ratToEuclidC v_q‖ ≤ δ_seed)
    (hM_tol : (1 / (M : ℝ)) * ‖ratToEuclidC v_q‖ < ε / 3)
    (hop_tol : δ_op * ‖v_real‖ < ε / 3)
    (hseed_tol :
      (‖ratMatToCLM (tentShiftedProp M 2 1)‖ +
        ‖sirkApprox (ratMatToCLM V) (ratMatToCLM ΨB)‖) * δ_seed < ε / 3) :
    ‖flow v_real - sirkApprox (ratMatToCLM V) (ratMatToCLM ΨB) v_real‖ < ε := by
  have hbridge := real_sirk_vs_ultrafinitist_crt_bridge hM flow V ΨB v_real v_q δ_op δ_seed
    hV hΨB1 hΨB2 hK hδ_op hδ_seed
  linarith

/-- **Exact rational agreement at compatible CRT scales:** when the Hamiltonian resolvent data and
seed `v_q : Fin (2 * M) → ℚ` satisfy `(v_q i).den ∣ S` within CRT dynamic range, ZFC complex
SIRK evaluation agrees identically with the `2M` `±1`-commutator rational U-SIRK error. -/
theorem kopperman_tent2M_exact_rational_agreement {k M dim : ℕ} (sys : CrtSystem k) {S : ℕ}
    (hS : 0 < S) (V_q : Matrix (Fin (2 * M)) (Fin dim) ℚ) (ΨB_q : Matrix (Fin dim) (Fin dim) ℚ)
    (v_q : Fin (2 * M) → ℚ) (hdvd : ∀ i, (v_q i).den ∣ S)
    (hrange : ∀ i, 2 * (S : ℝ) * |(v_q i : ℝ)| + 1 < (sys.modulus : ℝ)) :
    ‖ratMatToCLM (tentShiftedProp M 2 1)
          (ratToEuclidC (crtQuantRealVec sys S (fun i => (v_q i : ℝ)))) -
        sirkApprox (ratMatToCLM V_q) (ratMatToCLM ΨB_q)
          (ratToEuclidC (crtQuantRealVec sys S (fun i => (v_q i : ℝ))))‖ =
      ‖ratMatToCLM (tentShiftedProp M 2 1) (ratToEuclidC v_q) -
        sirkApprox (ratMatToCLM V_q) (ratMatToCLM ΨB_q) (ratToEuclidC v_q)‖ :=
  real_eq_uSirk_error_of_exact_crt sys hS (tentShiftedProp M 2 1) V_q ΨB_q v_q hdvd hrange

end BookProof.Ultrafinitism.ChapterKoppermanBridge
