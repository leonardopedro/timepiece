import BookProof.Qed.ChapterQedMomCont
import BookProof.Phi4.ChapterScalarSectorOps
import BookProof.Phi4.ChapterScalarPerturbation
import BookProof.Qym.ChapterYangMillsSecondQuantizationSum
import BookProof.Qym.ChapterYangMillsFockAlgebra

/-!
# QED Fock-space algebra (`D9`)

This chapter records workstream `D9` of
[`PLAN_LEAN_SPECIALIST_QED_FLOW.md`](../../PLAN_LEAN_SPECIALIST_QED_FLOW.md)
for the continuous-momentum Maxwell fibre `qedMomContModel` on
`L²(ℝ³_k × ℝ³_A)`.

It proves:

* the Lie-bracket homomorphism `[dΓ(A), dΓ(B)] = dΓ([A, B])` on the completed
  bosonic Fock domain `hbosonicFockDom (L²(ℝ³_k × ℝ³_A)) (polyGaussCore 6)`,
  transported from `BookProof.Phi4.Model.hbosonicFockOp_comm`;
* the specific instance `[dΓ(h₀), dΓ(A₀ · J)] = dΓ([h₀, A₀ · J])` for the
  static-charge current `A₀` (`J = (1, 0, 0)`), written with the QED core
  endomorphisms `qedInnerEndo` and `qedCurrentEndo`;
* outer `U(1)` Gauss invariance `[dΓ(h_QED^cont), dΓ(k · π_A)] = 0` on the
  completed bosonic Fock core;
* the contrast `dΓ(A) dΓ(B) ≠ dΓ(A B)` on a two-particle QED product state;
* the bounded-generator `O(e^{K+1})` Dyson remainder bound, specialized to the
  weak coupling `e = 1/1000` and the physical coupling
  `e = √(4π α)` with `α = 1/137` (proved to lie in `(0.3028, 0.3029)`).

The Dyson remainder is stated for bounded self-adjoint one-particle generators,
matching the `10`-mode scalar transfer `flow_perturbation_dyson_remainder`.  The
unbounded `h₀ + e A₀ · J` remainder on the polynomial core remains an explicit
open boundary.  No photon mass gap, continuum limit, or physical QED existence
is claimed.
-/

namespace BookProof.QedFockAlgebra

open scoped TensorProduct InnerProductSpace Complex
open BookProof.QedMomCont
open BookProof.YangMillsNonAbelianEsa
open BookProof.Phi4.Model
open BookProof.HermiteProductCore
open BookProof.YangMillsHermite
open BookProof.SecondQuantSum
open BookProof.TensorCore
open BookProof.TensorPerm
open BookProof.FockStatistics
open BookProof.SecondQuantizationCore
open BookProof.BrstLeakage

noncomputable section

/-! ## The QED one-particle core and its Fock lift -/

/-- The QED six-coordinate direct-Fourier one-particle space `L²(ℝ³_k × ℝ³_A)`. -/
abbrev Hs6 : IPSpace := L2dSpace 6

/-- The QED Gauss-polynomial one-particle core. -/
abbrev D6 : Submodule ℂ (L2d 6) := polyGaussCore (d := 6)

set_option maxHeartbeats 2000000 in
-- reason: unfolding the Fock-domain abbreviation needs extra elaboration budget
/-- `dΓ(A)` preserves the completed bosonic Fock core domain. -/
theorem qedFockOp_mem_dom (A : D6 →ₗ[ℂ] D6) (Φ : hbosonicFockDom Hs6 D6) :
    hbosonicFockOp Hs6 D6 (D6.subtype.comp A) Φ ∈ hbosonicFockDom Hs6 D6 :=
  hbosonicFockOp_mem_dom (Hs := L2dSpace 6) (D := polyGaussCore (d := 6)) A Φ

/-- The outer QED Hamiltonian `dΓ(h_QED^cont)` on the completed bosonic Fock
core. -/
def qedFockHam : hbosonicFockDom Hs6 D6 →ₗ[ℂ] hbosonicFock Hs6 :=
  hbosonicFockOp Hs6 D6 (D6.subtype.comp qedInnerEndo)

/-- The outer abelian Gauss generator `dΓ(k · π_A)` on the completed bosonic
Fock core. -/
def qedFockGauss : hbosonicFockDom Hs6 D6 →ₗ[ℂ] hbosonicFock Hs6 :=
  hbosonicFockOp Hs6 D6 (D6.subtype.comp qedGaussEndo)

/-- `qedFockHam` preserves the completed Fock core domain. -/
theorem qedFockHam_mem_dom (Φ : hbosonicFockDom Hs6 D6) :
    qedFockHam Φ ∈ hbosonicFockDom Hs6 D6 :=
  qedFockOp_mem_dom qedInnerEndo Φ

/-- `qedFockGauss` preserves the completed Fock core domain. -/
theorem qedFockGauss_mem_dom (Φ : hbosonicFockDom Hs6 D6) :
    qedFockGauss Φ ∈ hbosonicFockDom Hs6 D6 :=
  qedFockOp_mem_dom qedGaussEndo Φ

set_option maxHeartbeats 1000000 in
-- reason: unfolding the Fock-domain abbreviation needs extra elaboration budget
/-- The Fock lift `qedFockHam` is the model outer Hamiltonian
`qedMomContModel.outerHam`. -/
theorem qedFockHam_eq_outerHam : qedFockHam = qedMomContModel.outerHam := by
  unfold qedFockHam BookProof.Phi4.Model.outerHam
  congr 1

/-- The zero core endomorphism lifts to the zero Fock derivation. -/
theorem qedFockHam_zero (Φ : hbosonicFockDom Hs6 D6) :
    hbosonicFockOp Hs6 D6 (D6.subtype.comp (0 : D6 →ₗ[ℂ] D6)) Φ = 0 :=
  BookProof.YangMillsFockAlgebra.hbosonicFockOp_zero (Hs := Hs6) (D := D6) Φ

/-! ## The Lie-bracket homomorphism on the QED Fock core -/

set_option maxHeartbeats 1000000 in
-- reason: unfolding the Fock-domain abbreviation needs extra elaboration budget
/-- **Commutator homomorphism** `[dΓ(A), dΓ(B)] = dΓ([A, B])` on the completed
bosonic Fock domain of `L²(ℝ³_k × ℝ³_A)`. -/
theorem qedFockOp_comm (A B : D6 →ₗ[ℂ] D6) (Φ : hbosonicFockDom Hs6 D6) :
    hbosonicFockOp Hs6 D6 (D6.subtype.comp A)
        ⟨hbosonicFockOp Hs6 D6 (D6.subtype.comp B) Φ,
          qedFockOp_mem_dom B Φ⟩ -
        hbosonicFockOp Hs6 D6 (D6.subtype.comp B)
          ⟨hbosonicFockOp Hs6 D6 (D6.subtype.comp A) Φ,
            qedFockOp_mem_dom A Φ⟩ =
      hbosonicFockOp Hs6 D6 (D6.subtype.comp (A.comp B - B.comp A)) Φ :=
  hbosonicFockOp_comm (Hs := L2dSpace 6) (D := polyGaussCore (d := 6)) A B Φ

/-- The static-charge current polynomial `A₀ · J` with `J = (1, 0, 0)`: the
field coordinate `A₀ = qedACoord 0`. -/
def qedCurrentPoly : MvPolynomial (Fin 6) ℂ :=
  MvPolynomial.X (qedACoord 0)

/-- The static-charge current as a core-preserving endomorphism of
`polyGaussCore (d := 6)`. -/
def qedCurrentEndo : D6 →ₗ[ℂ] D6 :=
  (coreRepPoly 6).op (mulOp qedCurrentPoly)

set_option maxHeartbeats 1000000 in
-- reason: unfolding the Fock-domain abbreviation needs extra elaboration budget
/-- **QED inner-to-outer commutator**:
`[dΓ(h₀), dΓ(A₀ · J)] = dΓ([h₀, A₀ · J])` on the completed bosonic Fock
domain. -/
theorem qedFock_h0_current_comm (Φ : hbosonicFockDom Hs6 D6) :
    qedFockHam ⟨hbosonicFockOp Hs6 D6 (D6.subtype.comp qedCurrentEndo) Φ,
        qedFockOp_mem_dom qedCurrentEndo Φ⟩ -
      hbosonicFockOp Hs6 D6 (D6.subtype.comp qedCurrentEndo) ⟨qedFockHam Φ,
        qedFockOp_mem_dom qedInnerEndo Φ⟩ =
      hbosonicFockOp Hs6 D6
        (D6.subtype.comp (qedInnerEndo.comp qedCurrentEndo -
          qedCurrentEndo.comp qedInnerEndo)) Φ :=
  qedFockOp_comm qedInnerEndo qedCurrentEndo Φ

set_option maxHeartbeats 1000000 in
-- reason: unfolding the Fock-domain abbreviation needs extra elaboration budget
/-- **Outer `U(1)` Gauss invariance**:
`[dΓ(h_QED^cont), dΓ(k · π_A)] = 0` on the completed bosonic Fock core. -/
theorem qedFockHam_comm_gauss (Φ : hbosonicFockDom Hs6 D6) :
    qedFockHam ⟨qedFockGauss Φ, qedFockGauss_mem_dom Φ⟩ -
      qedFockGauss ⟨qedFockHam Φ, qedFockHam_mem_dom Φ⟩ = 0 := by
  have hzero : qedInnerEndo.comp qedGaussEndo -
      qedGaussEndo.comp qedInnerEndo = 0 := by
    apply LinearMap.ext
    intro x
    exact sub_eq_zero.mpr (qedGauss_comm_innerHam x).symm
  have h := hbosonicFockOp_comm (Hs := L2dSpace 6) (D := polyGaussCore (d := 6))
    qedInnerEndo qedGaussEndo Φ
  rw [hzero] at h
  have hsub0 : D6.subtype.comp (0 : D6 →ₗ[ℂ] D6) = 0 := by
    apply LinearMap.ext
    intro x
    simp
  rw [hsub0] at h
  exact h.trans (qedFockHam_zero Φ)

/-! ## The contrast `dΓ(A) dΓ(B) ≠ dΓ(A B)` -/

/-- **Composition does not factor through `dΓ`**: on the two-particle QED
product state `u ⊗ u` with `u ≠ 0`, `dΓ(1) dΓ(1) = 4 · id` while
`dΓ(1 ∘ 1) = dΓ(1) = 2 · id`. -/
theorem qed_dGamma_id_sq_ne_id_comp (u : L2d 6) (hu : u ≠ 0) :
    dGammaSum (L2dSpace 6) (LinearMap.id : L2d 6 →ₗ[ℂ] L2d 6) 2
        (dGammaSum (L2dSpace 6) (LinearMap.id : L2d 6 →ₗ[ℂ] L2d 6) 2
          (purePow (L2dSpace 6) 2 (fun _ => u)))
      ≠ dGammaSum (L2dSpace 6)
          ((LinearMap.id : L2d 6 →ₗ[ℂ] L2d 6).comp
            (LinearMap.id : L2d 6 →ₗ[ℂ] L2d 6)) 2
          (purePow (L2dSpace 6) 2 (fun _ => u)) := by
  intro h
  have hx : purePow (L2dSpace 6) 2 (fun _ => u) ≠ 0 :=
    purePow_ne_zero (L2dSpace 6) (fun _ => hu)
  let x : (L2dSpace 6).pow 2 |>.carrier := purePow (L2dSpace 6) 2 (fun _ => u)
  have hleft : dGammaSum (L2dSpace 6) (LinearMap.id : L2d 6 →ₗ[ℂ] L2d 6) 2
        (dGammaSum (L2dSpace 6) (LinearMap.id : L2d 6 →ₗ[ℂ] L2d 6) 2 x)
      = (4 : ℂ) • x := by
    rw [dGammaSum_id_apply]
    rw [show dGammaSum (L2dSpace 6) (LinearMap.id : L2d 6 →ₗ[ℂ] L2d 6) 2 x
        = (2 : ℂ) • x from dGammaSum_id_apply (L2dSpace 6) 2 x]
    rw [smul_smul]
    norm_num
  have hright : dGammaSum (L2dSpace 6)
        ((LinearMap.id : L2d 6 →ₗ[ℂ] L2d 6).comp
          (LinearMap.id : L2d 6 →ₗ[ℂ] L2d 6)) 2 x
      = (2 : ℂ) • x := by
    change dGammaSum (L2dSpace 6)
        (LinearMap.id : L2d 6 →ₗ[ℂ] L2d 6) 2 x = (2 : ℂ) • x
    exact dGammaSum_id_apply (L2dSpace 6) 2 x
  rw [hleft, hright] at h
  have hsub : ((4 : ℂ) - 2) • x = 0 := by
    have h' : (4 : ℂ) • x - (2 : ℂ) • x = 0 := sub_eq_zero.mpr h
    rwa [← sub_smul] at h'
  have hcoef : ((4 : ℂ) - 2) ≠ 0 := by norm_num
  exact hx ((smul_eq_zero.mp hsub).resolve_left hcoef)

/-- A concrete nonzero QED one-particle vector: the polynomial `1` in
`L²(ℝ³_k × ℝ³_A)`. -/
theorem qed_pgLp_one_ne_zero : pgLp (1 : MvPolynomial (Fin 6) ℂ) ≠ 0 := by
  intro h
  have hnorm : ‖pgLp (1 : MvPolynomial (Fin 6) ℂ)‖ ^ 2 =
      (Real.sqrt (2 * Real.pi)) ^ 6 :=
    BookProof.YangMillsAbelianNoGap.norm_pgLp_one_sq (d := 6)
  have hzero : ‖pgLp (1 : MvPolynomial (Fin 6) ℂ)‖ ^ 2 = 0 := by
    rw [h]
    simp
  have hpos : 0 < (Real.sqrt (2 * Real.pi)) ^ 6 := by positivity
  linarith

/-! ## Bounded-generator Dyson remainder at weak and physical coupling -/

/-- The weak test coupling `e = 1/1000`. -/
def qedWeakCoupling : ℝ := 1 / 1000

/-- The fine-structure normalization `α = 1/137`. -/
def qedFineStructure : ℝ := 1 / 137

/-- The physical coupling `e = √(4π α)` with `α = 1/137`. -/
def qedPhysicalCoupling : ℝ := Real.sqrt (4 * Real.pi * qedFineStructure)

theorem qedWeakCoupling_pos : 0 < qedWeakCoupling := by
  norm_num [qedWeakCoupling]

theorem qedPhysicalCoupling_pos : 0 < qedPhysicalCoupling := by
  unfold qedPhysicalCoupling qedFineStructure
  exact Real.sqrt_pos.mpr (by positivity)

/-- The physical coupling lies in `(0.3028, 0.3029)`, matching the
`≈ 0.3028` cross-check value of `../unfer/docs/QED_NUMERICAL_PLAN.md`. -/
theorem qedPhysicalCoupling_bounds :
    (0.3028 : ℝ) < qedPhysicalCoupling ∧ qedPhysicalCoupling < (0.3029 : ℝ) := by
  unfold qedPhysicalCoupling qedFineStructure
  have hπlo : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hπhi : Real.pi < (3.1416 : ℝ) := Real.pi_lt_d4
  have hradlo : (0.3028 : ℝ) ^ 2 < 4 * Real.pi * (1 / 137 : ℝ) := by
    nlinarith [hπlo, Real.pi_pos]
  have hradhi : 4 * Real.pi * (1 / 137 : ℝ) < (0.3029 : ℝ) ^ 2 := by
    nlinarith [hπhi, Real.pi_pos]
  constructor
  · exact (Real.lt_sqrt (by norm_num)).mpr hradlo
  · exact (Real.sqrt_lt (by positivity) (by norm_num)).mpr hradhi

/-- **Dyson remainder** at the weak coupling `e = 1/1000`: for bounded
self-adjoint one-particle generators `A` and `B`, the `K`-th order
interaction-picture expansion of `e^{-it(A + eB)}` has error at most
`(e ‖B‖ t)^{K+1} / (K+1)!`. -/
theorem qed_dyson_remainder_weak
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (A B : E →L[ℂ] E) (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
    (K : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    ‖flow (A + (qedWeakCoupling : ℂ) • B) t -
        ∑ k ∈ Finset.range (K + 1),
          BookProof.Phi4.Perturbation.dysonTerm A B qedWeakCoupling k t‖ ≤
      (qedWeakCoupling * ‖B‖ * t) ^ (K + 1) / ((K + 1).factorial : ℝ) := by
  have h := BookProof.Phi4.Perturbation.flow_perturbation_dyson_remainder
    A B hA hB K t qedWeakCoupling ht
  simpa [abs_of_pos qedWeakCoupling_pos] using h

/-- **Dyson remainder** at the physical coupling `e = √(4π α)`: same
`O(e^{K+1})` bound at the cross-checked physical charge. -/
theorem qed_dyson_remainder_physical
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (A B : E →L[ℂ] E) (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
    (K : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    ‖flow (A + (qedPhysicalCoupling : ℂ) • B) t -
        ∑ k ∈ Finset.range (K + 1),
          BookProof.Phi4.Perturbation.dysonTerm A B qedPhysicalCoupling k t‖ ≤
      (qedPhysicalCoupling * ‖B‖ * t) ^ (K + 1) /
        ((K + 1).factorial : ℝ) := by
  have h := BookProof.Phi4.Perturbation.flow_perturbation_dyson_remainder
    A B hA hB K t qedPhysicalCoupling ht
  simpa [abs_of_pos qedPhysicalCoupling_pos] using h

end

end BookProof.QedFockAlgebra
