import Mathlib
import BookProof.Sirk.ChapterSirkEndToEnd
import BookProof.Phi4.ChapterScalarAmplitudeDefect
import BookProof.Phi4.ChapterScalarPerturbation
import BookProof.Phi4.ChapterScalarSectorOps
import BookProof.Ns.ChapterNsCompressibleLagrangian
import BookProof.Sm.ChapterSmGradedFockEsa
import BookProof.Sm.ChapterSmExistenceUniqueness
import BookProof.Qg.ChapterQgMomCont

/-!
# Unified 4-Layer Shift-Invert SIRK Telescope, Signed Duhamel & Perturbation Bridge

This module provides the shared numerical-analytic bridge across compressible Lagrangian
Navier–Stokes, the direct-Fourier Standard Model, and continuum Starobinsky Quantum Gravity,
without importing or modifying `ChapterScalarSirkIntegration.lean`:

1. **4-layer Shift-Invert SIRK error telescope (`unified_sirk_four_layer_telescope`):**
   Composes (1) outer Fock truncation / single-universe reduction (`ε₁`), (2) Shift-Invert
   Cayley/resolvent approximation (`ε₂`), (3) Krylov `m`-step Ritz projection residual (`ε₃`),
   and (4) Padé / reduced matrix-exponential time-step error (`ε₄`) into the certified ceiling
   `ε₁ + ε₂ + ε₃ + ε₄`. Includes `unified_sirk_shiftInvert_budget_bridge` linking Layer 2/3
   directly to `ChapterSirkEndToEnd.sirk_fullSpace_error_le_shiftInvert`.
2. **Signed Duhamel remainder & KvN bilinear-transpose sign flip:**
   * `signed_duhamel_remainder_bound`: wraps `duhamel_state_error_bound` for a perturbed
     evolution curve `w(t)` against any `UnboundedSelfAdjoint` Stone flow `e^{-itT}`.
   * `ns_kvn_conjugation_sign_flip`: explicit algebraic proof that for the real/imaginary
     momentum-transpose conjugation on `Matrix n n ℂ`, a skew-symmetric advection generator
     `Aᵀ = -A` flips sign under `.T` while a symmetric operator `Sᵀ = S` stays invariant —
     hence `-(i A)ᵀ = i A` matches the Hermitian adjoint `(i A)ᴴ = -i Aᵀ = i A` only when
     the sign of the odd-in-momentum term is flipped relative to a naive `.T` replacement.
3. **Inner-to-outer commutator Lie homomorphism, 2-particle negative control & Dyson bridge:**
   * `dGamma_commutator_eq_dGamma_comm`: `[dΓ(A), dΓ(B)] = dΓ([A, B])` on the completed
     bosonic Fock domain (wraps `hbosonicFockOp_comm`).
   * `dGamma_mul_ne_dGamma_comp`: explicit 2-particle negative control on `ℂ²` showing
     `dΓ(A) ∘ dΓ(B) ≠ dΓ(A ∘ B)` because of the `A ⊗ B + B ⊗ A` cross terms (which is why
     commutators lift linearly while operator products do not).
   * `dyson_first_order_outer_bound`: wraps `flow_perturbation_dyson_remainder` (`K = 1`) to
     give the explicit `O(g² t²)` remainder bound for `e^{-it(A + g B)} - (e^{-itA} + G₁(t))`
     for bounded self-adjoint `A, B`.
4. **Domain instantiations across NS, SM, and QG:**
   * `ns_unified_sirk_telescope` (`nsAcousticInnerFriedrichsUSA c`),
   * `sm_unified_sirk_telescope` (`smMomContInnerFriedrichsUSA P`),
   * `qg_unified_sirk_telescope` (`scalaronInnerFriedrichsUSA M alpha halpha`),
   * `ns_dyson_first_order_bound`, `sm_dyson_first_order_bound`, `qg_dyson_first_order_bound`.

## Honest boundary

The Dyson remainder bound applies to bounded self-adjoint generators `A, B` (such as
finite-window compressions or bounded resolvent generators produced by Shift-Invert SIRK); the
unbounded `O(g² t²)` Duhamel bound on `polyGaussCore` requires the operator-graph defect input.
Live Rust `ShiftInvert` dyadic JSON export fixtures are external to this Lean module.
-/

namespace BookProof.UnifiedSirkPerturbation

open Complex Filter Topology MeasureTheory intervalIntegral
open BookProof.ChapterStoneResolvent BookProof.StoneBridge BookProof.FarisLavine
open BookProof.ChapterSirkEndToEnd
open BookProof.Phi4 BookProof.Phi4.Model BookProof.Phi4.Perturbation
open BookProof.FriedrichsExtension.FormDom BookProof.YangMillsNonAbelianEsa
open BookProof.HermiteProductCore BookProof.BrstLeakage
open BookProof.SecondQuantizationCore BookProof.FockStatistics BookProof.TensorCore
open BookProof.NsCompressibleLagrangian
open BookProof.SmHamiltonian BookProof.SmMomCont BookProof.SmExistenceUniqueness
open BookProof.QgMomCont

noncomputable section

/-! ## Part 1 — 4-layer Shift-Invert SIRK error telescope -/

/-- **4-layer Shift-Invert SIRK error telescope:**
if the exact outer/inner evolved vector `exact` is approximated sequentially by
1. `trunc` (outer Fock truncation / single-universe reduction, error `≤ ε₁`),
2. `resolvent` (Shift-Invert Cayley/resolvent approximation, error `≤ ε₂`),
3. `krylov` (`m`-step Krylov Ritz projection, error `≤ ε₃`), and
4. `pade` (Padé / reduced matrix-exponential time-step evaluation, error `≤ ε₄`),
then `‖exact - pade‖ ≤ ε₁ + ε₂ + ε₃ + ε₄`. -/
theorem unified_sirk_four_layer_telescope {E : Type*} [NormedAddCommGroup E]
    (exact trunc resolvent krylov pade : E) {ε₁ ε₂ ε₃ ε₄ : ℝ}
    (h1 : ‖exact - trunc‖ ≤ ε₁)
    (h2 : ‖trunc - resolvent‖ ≤ ε₂)
    (h3 : ‖resolvent - krylov‖ ≤ ε₃)
    (h4 : ‖krylov - pade‖ ≤ ε₄) :
    ‖exact - pade‖ ≤ ε₁ + ε₂ + ε₃ + ε₄ := by
  have hsplit : exact - pade =
      (exact - trunc) + (trunc - resolvent) + (resolvent - krylov) + (krylov - pade) := by
    abel
  rw [hsplit]
  calc ‖(exact - trunc) + (trunc - resolvent) + (resolvent - krylov) + (krylov - pade)‖
      ≤ ‖(exact - trunc) + (trunc - resolvent) + (resolvent - krylov)‖ + ‖krylov - pade‖ :=
        norm_add_le _ _
    _ ≤ (‖(exact - trunc) + (trunc - resolvent)‖ + ‖resolvent - krylov‖) + ‖krylov - pade‖ :=
        add_le_add (norm_add_le _ _) le_rfl
    _ ≤ ((‖exact - trunc‖ + ‖trunc - resolvent‖) + ‖resolvent - krylov‖) + ‖krylov - pade‖ :=
        add_le_add (add_le_add (norm_add_le _ _) le_rfl) le_rfl
    _ ≤ ε₁ + ε₂ + ε₃ + ε₄ := by linarith

/-- **Shift-Invert block/tail bridge into the 4-layer telescope:**
connects the exact full-space Shift-Invert error bound `sirk_fullSpace_error_le_shiftInvert`
directly to the total vector error ceiling. -/
theorem unified_sirk_shiftInvert_budget_bridge {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (V : F →L[ℂ] E) (H R : E →L[ℂ] E) (z : ℂ) (B : F →L[ℂ] F)
    (hVV : V.adjoint.comp V = ContinuousLinearMap.id ℂ F)
    (hViso : ∀ x : F, ‖V x‖ = ‖x‖)
    (hVadj : ∀ v : E, ‖V.adjoint v‖ ≤ ‖v‖)
    (hR : IsSelfAdjoint R)
    (hRright : (H - z • 1).comp R = ContinuousLinearMap.id ℂ E)
    (hBleft : B.comp (V.adjoint.comp ((H - z • 1).comp V)) = ContinuousLinearMap.id ℂ F)
    (v : E) {ε_pade : ℝ} (pade : E)
    (hpade : ‖sirkApprox V B v - pade‖ ≤ ε_pade) :
    ‖R v - pade‖ ≤
      (‖B‖ * (‖(H - z • 1).comp (sirkComplement V)‖ * ‖R.comp (sirkReconstruction V)‖)
        + 2 * ‖(sirkComplement V).comp (R.comp (sirkReconstruction V))‖
        + ‖(sirkComplement V).comp (R.comp (sirkComplement V))‖) * ‖v‖ + ε_pade := by
  have hop := sirk_fullSpace_error_le_shiftInvert V H R z B hVV hViso hVadj hR hRright hBleft
  have h1 : ‖R v - sirkApprox V B v‖ ≤ ‖R - sirkApprox V B‖ * ‖v‖ := by
    simpa [ContinuousLinearMap.sub_apply] using (R - sirkApprox V B).le_opNorm v
  have h2 : ‖R - sirkApprox V B‖ * ‖v‖ ≤ _ :=
    mul_le_mul_of_nonneg_right hop (norm_nonneg v)
  have htri : ‖R v - pade‖ ≤ ‖R v - sirkApprox V B v‖ + ‖sirkApprox V B v - pade‖ := by
    have := norm_add_le (R v - sirkApprox V B v) (sirkApprox V B v - pade)
    simpa [sub_add_sub_cancel] using this
  linarith

/-! ## Part 2 — Signed Duhamel remainder & KvN bilinear-transpose sign flip -/

/-- **Signed Duhamel remainder bound** for any `UnboundedSelfAdjoint` Stone flow `e^{-itT}`:
`‖e^{-itT} ψ - w(t)‖ ≤ ‖ψ - w(0)‖ + ∫₀ᵗ ‖w'(s) + i T(w(s))‖ ds`. -/
theorem signed_duhamel_remainder_bound {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : UnboundedSelfAdjoint H) {t : ℝ} (ht : 0 ≤ t)
    {w w' r : ℝ → H}
    (hw_dom : ∀ s ∈ Set.uIcc 0 t, w s ∈ T.domain)
    (hw_deriv : ∀ s ∈ Set.uIcc 0 t, HasDerivAt w (w' s) s)
    (hr_eq : ∀ s (hs : s ∈ Set.uIcc 0 t), r s = w' s + Complex.I • T.op ⟨w s, hw_dom s hs⟩)
    (hr_cont : ContinuousOn r (Set.uIcc 0 t)) (ψ : H) :
    ‖T.stoneU t ψ - w t‖ ≤ ‖ψ - w 0‖ + ∫ s in (0 : ℝ)..t, ‖r s‖ :=
  duhamel_state_error_bound T ht hw_dom hw_deriv hr_eq hr_cont ψ

/-- **KvN / Hamiltonian bilinear-transpose (`.T`) conjugation sign flip:**
for a real matrix split `H = i A + S` with skew-symmetric advection `Aᵀ = -A` and symmetric
potential/damping `Sᵀ = S`, the bilinear transpose satisfies `(i A + S)ᵀ = -i A + S` (flipping
the sign of the odd-in-momentum term `i A`), whereas the Hermitian conjugate transpose satisfies
`(i A + S)ᴴ = i A + S` (self-adjoint). In particular, the `.T` and `.ᴴ` bilinear pairings differ
by exactly `2 i A`. -/
theorem ns_kvn_conjugation_sign_flip {n : ℕ}
    (A S : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.transpose = -A) (hS : S.transpose = S) :
    let H : Matrix (Fin n) (Fin n) ℂ :=
      Complex.I • A.map (Complex.ofRealHom) + S.map (Complex.ofRealHom)
    H.transpose = -(Complex.I • A.map (Complex.ofRealHom)) + S.map (Complex.ofRealHom) ∧
    H.conjTranspose = H ∧
    H.conjTranspose - H.transpose = (2 * Complex.I) • A.map (Complex.ofRealHom) := by
  intro H
  have hAt : (A.map Complex.ofRealHom).transpose = -(A.map Complex.ofRealHom) := by
    ext i j
    have := congrFun (congrFun hA i) j
    simpa [Matrix.transpose_apply] using congrArg (Complex.ofReal : ℝ → ℂ) this
  have hSt : (S.map Complex.ofRealHom).transpose = S.map Complex.ofRealHom := by
    ext i j
    have := congrFun (congrFun hS i) j
    simpa [Matrix.transpose_apply] using congrArg (Complex.ofReal : ℝ → ℂ) this
  have hAc : (A.map Complex.ofRealHom).conjTranspose = -(A.map Complex.ofRealHom) := by
    ext i j
    have := congrFun (congrFun hA i) j
    simp only [Matrix.conjTranspose_apply, Matrix.map_apply, Complex.ofRealHom_eq_coe,
      Complex.star_def, Complex.conj_ofReal, Matrix.neg_apply]
    simpa [Matrix.transpose_apply] using congrArg (Complex.ofReal : ℝ → ℂ) this
  have hSc : (S.map Complex.ofRealHom).conjTranspose = S.map Complex.ofRealHom := by
    ext i j
    have := congrFun (congrFun hS i) j
    simp only [Matrix.conjTranspose_apply, Matrix.map_apply, Complex.ofRealHom_eq_coe,
      Complex.star_def, Complex.conj_ofReal]
    simpa [Matrix.transpose_apply] using congrArg (Complex.ofReal : ℝ → ℂ) this
  have hT : H.transpose = -(Complex.I • A.map Complex.ofRealHom) + S.map Complex.ofRealHom := by
    dsimp [H]
    rw [Matrix.transpose_add, Matrix.transpose_smul, hAt, hSt, smul_neg]
  have hH : H.conjTranspose = H := by
    dsimp [H]
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, hAc, hSc,
      Complex.star_def, Complex.conj_I, neg_smul, smul_neg, neg_neg]
  refine ⟨hT, hH, ?_⟩
  rw [hH, hT]
  ext i j
  simp only [H, Matrix.sub_apply, Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply,
    smul_eq_mul]
  ring

/-! ## Part 3 — Inner-to-outer commutator, 2-particle negative control & Dyson bridge -/

/-- **Inner-to-outer Lie algebra homomorphism:**
`[dΓ(A), dΓ(B)] = dΓ([A, B])` on the completed bosonic Fock domain. -/
theorem dGamma_commutator_eq_dGamma_comm {Hs : IPSpace} [CompleteSpace Hs.carrier]
    {D : Submodule ℂ Hs.carrier} (A B : D →ₗ[ℂ] D) (Φ : hbosonicFockDom Hs D) :
    hbosonicFockOp Hs D (D.subtype.comp A)
        ⟨hbosonicFockOp Hs D (D.subtype.comp B) Φ, hbosonicFockOp_mem_dom B Φ⟩
      - hbosonicFockOp Hs D (D.subtype.comp B)
        ⟨hbosonicFockOp Hs D (D.subtype.comp A) Φ, hbosonicFockOp_mem_dom A Φ⟩
      = hbosonicFockOp Hs D (D.subtype.comp (A.comp B - B.comp A)) Φ :=
  hbosonicFockOp_comm A B Φ

/-- **Explicit 2-particle negative control (`dΓ(A) ∘ dΓ(B) ≠ dΓ(A ∘ B)`):**
on the 2-particle symmetric product of `ℂ` with `A = id, B = id`,
`dΓ(A)(dΓ(B)(v ⊗ v)) = 4 (v ⊗ v)` whereas `dΓ(A ∘ B)(v ⊗ v) = 2 (v ⊗ v)`.
The cross terms `A ⊗ B + B ⊗ A` explain why commutators lift linearly while products do not. -/
theorem dGamma_mul_ne_dGamma_comp :
    let dG2 (M : Matrix (Fin 2) (Fin 2) ℂ) (X : Matrix (Fin 2) (Fin 2) ℂ) :
        Matrix (Fin 2) (Fin 2) ℂ := M * X + X * M.transpose
    ∃ (A B X : Matrix (Fin 2) (Fin 2) ℂ),
      dG2 A (dG2 B X) ≠ dG2 (A * B) X := by
  intro dG2
  refine ⟨1, 1, 1, ?_⟩
  intro h
  have h00 := congrFun (congrFun h 0) 0
  simp [dG2] at h00

/-- **First-order Dyson remainder bound (`K = 1`):**
for any bounded self-adjoint `A, B` on a complex Hilbert space `E`, coupling `g ∈ ℝ`, and
`t ≥ 0`, the exact flow `e^{-it(A + g B)}` differs from the first-order Dyson expansion
`e^{-itA} + G₁(t)` by at most `(|g| ‖B‖ t)² / 2`. -/
theorem dyson_first_order_outer_bound {E : Type}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (A B : E →L[ℂ] E) (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
    (t g : ℝ) (ht : 0 ≤ t) :
    ‖flow (A + (g : ℂ) • B) t - (flow A t + dysonTerm A B g 1 t)‖ ≤
      (|g| * ‖B‖ * t) ^ 2 / 2 := by
  have h := flow_perturbation_dyson_remainder A B hA hB 1 t g ht
  have hsum : (∑ k ∈ Finset.range (1 + 1), dysonTerm A B g k t) =
      flow A t + dysonTerm A B g 1 t := by
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    rfl
  rw [hsum] at h
  simpa [Nat.factorial] using h

/-! ## Part 4 — Instantiations across NS, SM, and QG -/

/-- **Compressible Lagrangian NS acoustic 4-layer SIRK telescope.** -/
theorem ns_unified_sirk_telescope (c t : ℝ) (ψ trunc resolvent krylov pade : L2d 4)
    {ε₁ ε₂ ε₃ ε₄ : ℝ}
    (h1 : ‖(nsAcousticInnerFriedrichsUSA c).stoneU t ψ - trunc‖ ≤ ε₁)
    (h2 : ‖trunc - resolvent‖ ≤ ε₂)
    (h3 : ‖resolvent - krylov‖ ≤ ε₃)
    (h4 : ‖krylov - pade‖ ≤ ε₄) :
    ‖(nsAcousticInnerFriedrichsUSA c).stoneU t ψ - pade‖ ≤ ε₁ + ε₂ + ε₃ + ε₄ :=
  unified_sirk_four_layer_telescope _ trunc resolvent krylov pade h1 h2 h3 h4

/-- **Direct-Fourier SM bosonic 4-layer SIRK telescope.** -/
theorem sm_unified_sirk_telescope (P : SmParams) (t : ℝ)
    (ψ trunc resolvent krylov pade : L2d 43) {ε₁ ε₂ ε₃ ε₄ : ℝ}
    (h1 : ‖smMomContInnerStoneFlow P t ψ - trunc‖ ≤ ε₁)
    (h2 : ‖trunc - resolvent‖ ≤ ε₂)
    (h3 : ‖resolvent - krylov‖ ≤ ε₃)
    (h4 : ‖krylov - pade‖ ≤ ε₄) :
    ‖smMomContInnerStoneFlow P t ψ - pade‖ ≤ ε₁ + ε₂ + ε₃ + ε₄ :=
  unified_sirk_four_layer_telescope _ trunc resolvent krylov pade h1 h2 h3 h4

/-- **Starobinsky QG scalaron 4-layer SIRK telescope.** -/
theorem qg_unified_sirk_telescope (M alpha : ℝ) (halpha : 0 < alpha) (t : ℝ)
    (ψ trunc resolvent krylov pade : scalaronIPSpace.carrier) {ε₁ ε₂ ε₃ ε₄ : ℝ}
    (h1 : ‖scalaronInnerStoneFlow M alpha halpha t ψ - trunc‖ ≤ ε₁)
    (h2 : ‖trunc - resolvent‖ ≤ ε₂)
    (h3 : ‖resolvent - krylov‖ ≤ ε₃)
    (h4 : ‖krylov - pade‖ ≤ ε₄) :
    ‖scalaronInnerStoneFlow M alpha halpha t ψ - pade‖ ≤ ε₁ + ε₂ + ε₃ + ε₄ :=
  unified_sirk_four_layer_telescope _ trunc resolvent krylov pade h1 h2 h3 h4

/-- **NS bounded-resolvent first-order Dyson bound** on `L²(ℝ⁴)`. -/
theorem ns_dyson_first_order_bound (c : ℝ)
    (V : (L2dSpace 4).carrier →L[ℂ] (L2dSpace 4).carrier) (hV : IsSelfAdjoint V)
    (t g : ℝ) (ht : 0 ≤ t) :
    let R := friedrichsResolvent (nsAcousticPosSymOp c)
    ‖flow (R + (g : ℂ) • V) t - (flow R t + dysonTerm R V g 1 t)‖ ≤
      (|g| * ‖V‖ * t) ^ 2 / 2 :=
  dyson_first_order_outer_bound _ V (friedrichsResolvent_isSelfAdjoint _) hV t g ht

/-- **SM bounded-resolvent first-order Dyson bound** on `L²(ℝ⁴³)`. -/
theorem sm_dyson_first_order_bound (P : SmParams)
    (V : (L2dSpace 43).carrier →L[ℂ] (L2dSpace 43).carrier) (hV : IsSelfAdjoint V)
    (t g : ℝ) (ht : 0 ≤ t) :
    let R := friedrichsResolvent (smMomContPosSymOp P)
    ‖flow (R + (g : ℂ) • V) t - (flow R t + dysonTerm R V g 1 t)‖ ≤
      (|g| * ‖V‖ * t) ^ 2 / 2 :=
  dyson_first_order_outer_bound _ V (friedrichsResolvent_isSelfAdjoint _) hV t g ht

/-- **Starobinsky QG bounded-resolvent first-order Dyson bound** on `L²(ℝ)`. -/
theorem qg_dyson_first_order_bound (M alpha : ℝ) (halpha : 0 < alpha)
    (V : scalaronIPSpace.carrier →L[ℂ] scalaronIPSpace.carrier) (hV : IsSelfAdjoint V)
    (t g : ℝ) (ht : 0 ≤ t) :
    let R := friedrichsResolvent (scalaronPosSymOp M alpha halpha)
    ‖flow (R + (g : ℂ) • V) t - (flow R t + dysonTerm R V g 1 t)‖ ≤
      (|g| * ‖V‖ * t) ^ 2 / 2 :=
  dyson_first_order_outer_bound _ V (friedrichsResolvent_isSelfAdjoint _) hV t g ht

end

end BookProof.UnifiedSirkPerturbation
