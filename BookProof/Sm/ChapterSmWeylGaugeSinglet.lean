import Mathlib
import BookProof.Sm.ChapterSmGradedFockEsa
import BookProof.Sm.ChapterSmExistenceUniqueness
import BookProof.Sm.ChapterSmBrstGhost
import BookProof.Sm.ChapterSmGaugeRepresentation
import BookProof.Qym.ChapterYangMillsSUNSymmetry
import BookProof.ChapterQuadraticRotationEsa

/-!
# Positive-Definite Weyl-Gauge `SU(3)_C × SU(2)_L × U(1)_Y` Singlet Hilbert Space

In `book.tex`'s Weyl (temporal) gauge `G_0^a = W_0^m = B_0 = 0`, all twelve temporal gauge
bosons are eliminated and the BRST gauge-fixing term `{Ω, Ψ}` vanishes identically on the slice
(`bookGfTerm_eq_zero_of_Afield0`).  Just as in pure Yang–Mills (`ChapterYangMillsExistenceUniqueness`),
the direct-Fourier Standard Model on `L²(ℝ³_k × ℝ⁴⁰_Q) ⊗ FermiFock 96` and its Koszul-signed
graded outer Fock space `Γ_s(H_even) ⊗̂ Γ_a(H_odd)` are therefore **already strictly
positive-definite Hilbert spaces** — no ghosts and no indefinite Krein metric are required.

This module constructs:

1. **General ESA unitary–Stone-flow commutation** (`unitary_comm_esaStoneFlow_of_core`):
   no positivity or Friedrichs assumption required (covers the unbounded-below chiral Dirac SM).
2. **Exact `SU(2)_L × U(1)_Y`-covariant quaternionic Higgs bidoublet** (`smQuatHiggsGen`,
   `smQuatTgen`, `smQuatYgen`, `smQuatHiggsGen_mul_left`, `smQuatHiggsGen_mul_right`,
   `IsPhysicalGaugeParams`, `smPhysicalParams`, `smWeylCouplings`), with unconditional inner and
   graded-outer ESA and Stone flows (`smWeyl96_momCont_h_esa`, `smWeyl96_gradedOuter_esa`,
   `smWeyl96_gradedOuter_stone_flow`).
3. **Global bosonic `SU(3)_C × SU(2)_L × U(1)_Y` rotation flow** (`smWeylBosMat`, `smWeylBosU`)
   acting on `L²(ℝ³_k × ℝ⁴⁰_Q)` and commuting with the full 94-form bosonic Hamiltonian.
4. **Global fermionic `SU(3)_C × SU(2)_L × U(1)_Y` unitary flow** (`smWeylGen1P`,
   `smWeylFermiCLM`, `smWeylFermiMat`) on `FermiFock 96`, proved covariant on all 3 Dirac and
   40 field couplings via `fermiBilin_lie`, parity-preserving, and fixing `occ ∅` and `occ {ν_R}`.
5. **Full coupled positive-definite inner singlet Hilbert space** (`smWeylInnerSinglet`):
   closed, Stone-flow invariant, containing both nonzero even (`vac`) and odd (`ν_R`) states.
6. **Full graded outer singlet Hilbert space** (`smWeylGradedOuterSinglet`):
   closed subspace of `Γ_s(H_even) ⊗̂ Γ_a(H_odd)`, Stone-flow invariant, containing the nonzero
   outer vacuum `Ω_s ⊗ Ω_a`.

## Honest boundary

This settles the **global** `SU(3)_C × SU(2)_L × U(1)_Y` Weyl-gauge singlet physical Hilbert
space with zero ghosts and zero Krein metric.  The residual **local** non-Abelian Gauss
constraint at `k ≠ 0` remains the same local-vs-global boundary as in QYM
(`smMomCont_gluon_local_shift_not_comm`, `smMomCont_weak_local_shift_not_comm`).  An indefinite
BRST Krein metric is needed only for an optional ghost-extended BRST cohomology comparison,
not for the Weyl-gauge SM itself.
-/

namespace BookProof.SmWeylGaugeSinglet

open MeasureTheory Complex MvPolynomial Filter Topology Matrix
open scoped TensorProduct BigOperators InnerProductSpace Matrix ENNReal Norms.Operator
open BookProof.HermiteProductCore BookProof.FarisLavine BookProof.YangMillsHermite
open BookProof.QuadraticRotation
open BookProof.EsaClosure BookProof.StoneBridge BookProof.ChapterStoneResolvent
open BookProof.SmHamiltonian BookProof.SmMomCont BookProof.SmMomContFullEsa
open BookProof.SmGradedFockEsa
open BookProof.SmCar BookProof.SmMatter BookProof.SmGaugeRep BookProof.SmFullYukawa
open BookProof.SmBrstGhost (su2Struct su2Struct_antisymm su2Struct_jacobi fermiBilin_lie
  fermiBilin_eq4 fermiBilin_add' fermiBilin_smul)
open BookProof.ChapterGellMann
open BookProof.BookBrstYangMills (GaugeAlgebra)
open BookProof.YangMillsNonAbelianEsa (mem_clDom_of_bounded_intertwines
  clExt_comp_of_bounded_intertwines)
open BookProof.Phi4 (parityL2 parityL2_pgLp)
open BookProof.YangMillsSUNSymmetry (su3Fabc su3GaugeAlgebra su3gen_closes
  adMat adFlow adFlow_zero adFlow_add adFlow_transpose_mul adFlow_mul_transpose
  adFlow_hasDerivAt_right adFlow_preserves_f rotPoly_mulX_cov gammaBosonicEquiv)
open BookProof.TensorCore BookProof.DirectSumEsa BookProof.SecondQuantizationCore
open BookProof.FockStatistics BookProof.ReducedEsa BookProof.TensorSumEsa
open BookProof.GroupAverage BookProof.FlowDGamma BookProof.SecondQuantizationFriedrichs
open BookProof.GraphCore BookProof.TensorPerm

noncomputable section

/-! ## Part 1 — General ESA unitary–Stone-flow commutation (no positivity required) -/

set_option maxHeartbeats 1200000 in
/-- **Unitary–Stone-flow commutation for any essentially self-adjoint operator:**
no semiboundedness or Friedrichs hypothesis is needed.  If `U` is a unitary preserving the
dense core `D` (both ways) and commuting with `H₀` on `D`, then `U` commutes with `T.stoneU s`
for every self-adjoint extension `T` of `H₀`. -/
theorem unitary_comm_esaStoneFlow_of_core {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} (H₀ : D →ₗ[ℂ] H)
    (hdense : Dense (D : Set H)) (hsym : SymmetricOn D H₀)
    (hesa : EssentiallySelfAdjointOn D H₀)
    (T : UnboundedSelfAdjoint H) (hT : IsSelfAdjointExtension H₀ T.op)
    (U : H ≃ₗᵢ[ℂ] H)
    (hU_core : ∀ v : D, U (v : H) ∈ D)
    (hU_symm_core : ∀ v : D, U.symm (v : H) ∈ D)
    (hU_comm : ∀ v : D, U (H₀ v) = H₀ ⟨U (v : H), hU_core v⟩) :
    ∀ s : ℝ,
      U.toLinearIsometry.toContinuousLinearMap.comp (T.stoneU s) =
        (T.stoneU s).comp U.toLinearIsometry.toContinuousLinearMap := by
  let Uc := U.toLinearIsometry.toContinuousLinearMap
  let Ucinv := U.symm.toLinearIsometry.toContinuousLinearMap
  have hext_cl : IsSelfAdjointExtension H₀ (clExt H₀ hdense hsym) :=
    ⟨fun v => ⟨coe_mem_clDom _ v, clExt_extends _ _ _ v⟩,
      clExt_symmetricOn _ _ _,
      clExt_selfAdjointCriterion _ _ _ hesa⟩
  have hmem_cl : ∀ {x : H}, x ∈ clDom H₀ → Uc x ∈ clDom H₀ :=
    fun hx => mem_clDom_of_bounded_intertwines H₀ H₀ Uc hU_core (fun v => hU_comm v) hx
  have hclExt_intertwine : ∀ x : clDom H₀,
      clExt H₀ hdense hsym ⟨Uc (x : H), hmem_cl x.2⟩ = Uc (clExt H₀ hdense hsym x) :=
    fun x => clExt_comp_of_bounded_intertwines H₀ H₀ hdense hsym hsym Uc hU_core
      (fun v => hU_comm v) x
  let W : ℝ → H →L[ℂ] H := fun s => Uc.comp ((T.stoneU s).comp Ucinv)
  have hUUinv : Uc.comp Ucinv = 1 := ContinuousLinearMap.ext fun x => U.apply_symm_apply x
  have hUinvU : Ucinv.comp Uc = 1 := ContinuousLinearMap.ext fun x => U.symm_apply_apply x
  have hW_eq : ∀ s : ℝ, W s = T.stoneU s := by
    refine eq_stoneU_of_dense_core (T := T) (D := D) hdense ?_ ?_
    · change Uc * (T.stoneU 0 * Ucinv) = 1
      rw [T.stoneU_zero, one_mul]
      exact hUUinv
    · intro x s
      let Ux : D := ⟨Ucinv (x : H), hU_symm_core x⟩
      have hUx_coe : (Ux : H) = Ucinv (x : H) := rfl
      obtain ⟨hUx_dom, _⟩ := hT.1 Ux
      have hflow := isStoneFlow_stoneU T
      obtain ⟨h_ut, hder⟩ := hflow.2.2.2 (Ux : H) hUx_dom s
      obtain ⟨hdom_eq, hval_eq⟩ := isSelfAdjointExtension_unique_of_esa hesa hT hext_cl
      have hut_cl : T.stoneU s (Ux : H) ∈ clDom H₀ := hdom_eq ▸ h_ut
      have hW_val : W s (x : H) = Uc (T.stoneU s (Ux : H)) := by
        simp only [W, ContinuousLinearMap.comp_apply, hUx_coe]
      have hW_cl : Uc (T.stoneU s (Ux : H)) ∈ clDom H₀ := hmem_cl hut_cl
      have hW_dom : W s (x : H) ∈ T.domain := by
        rw [hdom_eq, hW_val]; exact hW_cl
      have hval_ut : T.op ⟨T.stoneU s (Ux : H), h_ut⟩ =
          clExt H₀ hdense hsym ⟨T.stoneU s (Ux : H), hut_cl⟩ := hval_eq _ h_ut hut_cl
      have hval_W : T.op ⟨W s (x : H), hW_dom⟩ =
          clExt H₀ hdense hsym ⟨Uc (T.stoneU s (Ux : H)), hW_cl⟩ := by
        have hmem : W s (x : H) ∈ clDom H₀ := by rw [hW_val]; exact hW_cl
        simpa [hW_val] using hval_eq (W s (x : H)) hW_dom hmem
      have hop_Uc : Uc ((-Complex.I) • T.op ⟨T.stoneU s (Ux : H), h_ut⟩) =
          (-Complex.I) • T.op ⟨W s (x : H), hW_dom⟩ := by
        rw [map_smul, hval_ut, hval_W]
        exact congrArg ((-Complex.I) • ·) (hclExt_intertwine ⟨_, hut_cl⟩).symm
      have hW_der : HasDerivAt (fun r : ℝ => W r (x : H))
          ((-Complex.I) • T.op ⟨W s (x : H), hW_dom⟩) s := by
        have h1 : HasDerivAt (fun r : ℝ => Uc (T.stoneU r (Ux : H)))
            (Uc ((-Complex.I) • T.op ⟨T.stoneU s (Ux : H), h_ut⟩)) s :=
          (Uc.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s hder
        rw [hop_Uc] at h1
        simpa only [W, ContinuousLinearMap.comp_apply, hUx_coe] using h1
      exact ⟨hW_dom, hW_der⟩
  intro s
  calc Uc.comp (T.stoneU s)
      = (Uc.comp (T.stoneU s)).comp (Ucinv.comp Uc) := by
          rw [hUinvU]; exact ContinuousLinearMap.ext fun _ => rfl
    _ = (W s).comp Uc := by simp only [W, ContinuousLinearMap.comp_assoc]
    _ = (T.stoneU s).comp Uc := by rw [hW_eq s]

/-! ## Part 2 — Quaternionic Higgs bidoublet & physical gauge parameters -/

/-- **Quaternionic `SU(2)_L × U(1)_Y`-covariant Higgs bidoublet basis**
`q_0 = 1, q_1 = i σ₁, q_2 = i σ₂, q_3 = i σ₃`.
A real combination `Φ(φ) = ∑_a φ_a q_a` has column 0 `= H̃` (`Y = -1/2`) and column 1 `= H`
(`Y = +1/2`), so left `SU(2)_L` and right `U(1)_Y` preserve the real 4-component span. -/
def smQuatHiggsGen : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![1, Complex.I • pauli 0, Complex.I • pauli 1, Complex.I • pauli 2]

/-- Real antisymmetric `4 × 4` matrices representing left multiplication by `i τ_m / 2` on
the quaternionic Higgs basis `smQuatHiggsGen`. -/
def smQuatTgen : Fin 3 → Fin 4 → Fin 4 → ℝ
  | 0, 0, 1 => -1 / 2 | 0, 1, 0 => 1 / 2 | 0, 2, 3 => 1 / 2 | 0, 3, 2 => -1 / 2
  | 1, 0, 2 => -1 / 2 | 1, 2, 0 => 1 / 2 | 1, 1, 3 => -1 / 2 | 1, 3, 1 => 1 / 2
  | 2, 0, 3 => -1 / 2 | 2, 3, 0 => 1 / 2 | 2, 1, 2 => 1 / 2 | 2, 2, 1 => -1 / 2
  | _, _, _ => 0

/-- Real antisymmetric `4 × 4` matrix representing right multiplication by `i σ₃ / 2` on
the quaternionic Higgs basis `smQuatHiggsGen`. -/
def smQuatYgen : Fin 4 → Fin 4 → ℝ
  | 0, 3 => -1 / 2 | 3, 0 => 1 / 2 | 1, 2 => -1 / 2 | 2, 1 => 1 / 2
  | _, _ => 0

theorem smQuatTgen_antisymm (m : Fin 3) (a b : Fin 4) :
    smQuatTgen m b a = -smQuatTgen m a b := by
  fin_cases m <;> fin_cases a <;> fin_cases b <;> norm_num [smQuatTgen]

theorem smQuatYgen_antisymm (a b : Fin 4) :
    smQuatYgen b a = -smQuatYgen a b := by
  fin_cases a <;> fin_cases b <;> norm_num [smQuatYgen]

theorem smQuatTgen_transpose (m : Fin 3) :
    Matrix.transpose (Matrix.of (smQuatTgen m)) = -Matrix.of (smQuatTgen m) := by
  ext a b; exact smQuatTgen_antisymm m a b

theorem smQuatYgen_transpose :
    Matrix.transpose (Matrix.of smQuatYgen) = -Matrix.of smQuatYgen := by
  ext a b; exact smQuatYgen_antisymm a b

theorem smQuatTgen_comm_smQuatYgen (m : Fin 3) :
    Matrix.of (smQuatTgen m) * Matrix.of smQuatYgen =
      Matrix.of smQuatYgen * Matrix.of (smQuatTgen m) := by
  ext a b
  simp only [Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_four]
  fin_cases m <;> fin_cases a <;> fin_cases b <;> norm_num [smQuatTgen, smQuatYgen]

theorem smQuatTgen_bracket (w m : Fin 3) :
    Matrix.of (smQuatTgen w) * Matrix.of (smQuatTgen m) -
      Matrix.of (smQuatTgen m) * Matrix.of (smQuatTgen w) =
      -(∑ n : Fin 3, su2Struct w m n • Matrix.of (smQuatTgen n)) := by
  have hcyc : ∀ (w' m' : Fin 3),
      (w' = 0 ∧ m' = 1) ∨ (w' = 1 ∧ m' = 2) ∨ (w' = 2 ∧ m' = 0) →
      Matrix.of (smQuatTgen w') * Matrix.of (smQuatTgen m') -
        Matrix.of (smQuatTgen m') * Matrix.of (smQuatTgen w') =
        -(∑ n : Fin 3, su2Struct w' m' n • Matrix.of (smQuatTgen n)) := by
    rintro w' m' (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
    · ext a b
      simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.neg_apply, Matrix.sum_apply,
        Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, Fin.sum_univ_four, Fin.sum_univ_three]
      fin_cases a <;> fin_cases b <;>
        simp [smQuatTgen, su2Struct, BookProof.SmBrstGhost.epsZ] <;> norm_num
  have hswap : ∀ (w' m' : Fin 3),
      (Matrix.of (smQuatTgen w') * Matrix.of (smQuatTgen m') -
        Matrix.of (smQuatTgen m') * Matrix.of (smQuatTgen w') =
        -(∑ n : Fin 3, su2Struct w' m' n • Matrix.of (smQuatTgen n))) →
      Matrix.of (smQuatTgen m') * Matrix.of (smQuatTgen w') -
        Matrix.of (smQuatTgen w') * Matrix.of (smQuatTgen m') =
        -(∑ n : Fin 3, su2Struct m' w' n • Matrix.of (smQuatTgen n)) := fun w' m' h => by
    have hanti : ∑ n : Fin 3, su2Struct m' w' n • Matrix.of (smQuatTgen n) =
        -(∑ n : Fin 3, su2Struct w' m' n • Matrix.of (smQuatTgen n)) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun n _ => by rw [su2Struct_antisymm m' w' n, neg_smul]
    rw [hanti, neg_neg, ← neg_sub, h, neg_neg]
  have hdiag : ∀ a : Fin 3, ∑ n : Fin 3, su2Struct a a n • Matrix.of (smQuatTgen n) = 0 := fun a =>
    Finset.sum_eq_zero fun n _ => by
      have : su2Struct a a n = 0 := by fin_cases a <;> fin_cases n <;> simp [su2Struct, BookProof.SmBrstGhost.epsZ]
      simp [this]
  fin_cases w <;> fin_cases m
  · change _ - _ = -(∑ n : Fin 3, su2Struct 0 0 n • Matrix.of (smQuatTgen n))
    rw [sub_self, hdiag 0, neg_zero]
  · exact hcyc 0 1 (Or.inl ⟨rfl, rfl⟩)
  · exact hswap 2 0 (hcyc 2 0 (Or.inr (Or.inr ⟨rfl, rfl⟩)))
  · exact hswap 0 1 (hcyc 0 1 (Or.inl ⟨rfl, rfl⟩))
  · change _ - _ = -(∑ n : Fin 3, su2Struct 1 1 n • Matrix.of (smQuatTgen n))
    rw [sub_self, hdiag 1, neg_zero]
  · exact hcyc 1 2 (Or.inr (Or.inl ⟨rfl, rfl⟩))
  · exact hcyc 2 0 (Or.inr (Or.inr ⟨rfl, rfl⟩))
  · exact hswap 1 2 (hcyc 1 2 (Or.inr (Or.inl ⟨rfl, rfl⟩)))
  · change _ - _ = -(∑ n : Fin 3, su2Struct 2 2 n • Matrix.of (smQuatTgen n))
    rw [sub_self, hdiag 2, neg_zero]

/-- **Left `SU(2)_L` covariance of the quaternionic Higgs basis:**
`(i τ_m / 2) q_a = ∑_b (smQuatTgen m b a) q_b`. -/
theorem smQuatHiggsGen_mul_left (m : Fin 3) (a : Fin 4) :
    (Complex.I • su2gen m) * smQuatHiggsGen a =
      ∑ b : Fin 4, ((smQuatTgen m b a : ℝ) : ℂ) • smQuatHiggsGen b := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Fin.sum_univ_two, Fin.sum_univ_four]
  fin_cases m <;> fin_cases a <;> fin_cases i <;> fin_cases j <;>
    simp [Fin.isValue, smQuatHiggsGen, smQuatTgen, su2gen, pauli, Complex.ext_iff] <;> norm_num

/-- **Right `U(1)_Y` covariance of the quaternionic Higgs basis:**
`q_a (i σ₃ / 2) = ∑_b (smQuatYgen b a) q_b`. -/
theorem smQuatHiggsGen_mul_right (a : Fin 4) :
    smQuatHiggsGen a * (Complex.I • su2gen 2) =
      ∑ b : Fin 4, ((smQuatYgen b a : ℝ) : ℂ) • smQuatHiggsGen b := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Fin.sum_univ_two, Fin.sum_univ_four]
  fin_cases a <;> fin_cases i <;> fin_cases j <;>
    simp [Fin.isValue, smQuatHiggsGen, smQuatYgen, su2gen, pauli, Complex.ext_iff] <;> norm_num

/-- Concrete `SU(2)_L` `GaugeAlgebra 3` bundle using `su2Struct`. -/
def su2GaugeAlgebra : GaugeAlgebra 3 where
  f := su2Struct
  antisymm := su2Struct_antisymm
  cyclic a b c := by
    fin_cases a <;> fin_cases b <;> fin_cases c <;>
      simp [su2Struct, BookProof.SmBrstGhost.epsZ]
  jacobi := su2Struct_jacobi
  D := fun _ _ _ => 0
  leibniz _ _ _ _ := by simp

/-- Predicate identifying the physical `SU(3)_C × SU(2)_L × U(1)_Y` structure constants and
quaternionic Higgs generators inside `SmParams`. -/
structure IsPhysicalGaugeParams (P : SmParams) : Prop where
  fabc_eq : P.fabc = su3Fabc
  eabc_eq : P.eabc = su2Struct
  tgen_eq : P.tgen = smQuatTgen
  ygen_eq : P.ygen = smQuatYgen

/-- Concrete physical `SmParams` constructor with exact `SU(3)_C × SU(2)_L × U(1)_Y` tables. -/
def smPhysicalParams (gs gw gy lam vev : ℝ) (hlam : 0 ≤ lam) : SmParams where
  gs := gs
  gw := gw
  gy := gy
  lam := lam
  vev := vev
  fabc := su3Fabc
  eabc := su2Struct
  tgen := smQuatTgen
  ygen := smQuatYgen
  lam_nonneg := hlam

theorem smPhysicalParams_isPhysical (gs gw gy lam vev : ℝ) (hlam : 0 ≤ lam) :
    IsPhysicalGaugeParams (smPhysicalParams gs gw gy lam vev hlam) :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Quaternionic-Higgs raw chiral Yukawa block (3 generations, 3 right-handed neutrinos). -/
def smQuatYukawaRaw (Y : SmYukawaData) (a : Fin 4) : Matrix SmMatterIndex SmMatterIndex ℂ :=
  fun x y =>
    if x.2.2 = y.2.2 then
      match x.2.1, y.2.1 with
      | .Q c₁ s, .uR c₂ => if c₁ = c₂ then smQuatHiggsGen a s 0 * Y.Yu x.1 y.1 else 0
      | .Q c₁ s, .dR c₂ => if c₁ = c₂ then smQuatHiggsGen a s 1 * Y.Yd x.1 y.1 else 0
      | .L s, .nuR => smQuatHiggsGen a s 0 * Y.Ynu x.1 y.1
      | .L s, .eR => smQuatHiggsGen a s 1 * Y.Ye x.1 y.1
      | _, _ => 0
    else 0

/-- Hermitianized 4-component quaternionic Yukawa matrix `M_a + M_aᴴ`. -/
def smQuatYukawa1P (Y : SmYukawaData) (a : Fin 4) : Matrix SmMatterIndex SmMatterIndex ℂ :=
  smQuatYukawaRaw Y a + (smQuatYukawaRaw Y a)ᴴ

theorem smQuatYukawa1P_hermitian (Y : SmYukawaData) (a : Fin 4) :
    (smQuatYukawa1P Y a)ᴴ = smQuatYukawa1P Y a := by
  unfold smQuatYukawa1P
  rw [Matrix.conjTranspose_add, Matrix.conjTranspose_conjTranspose, add_comm]

/-- Field-slot coupling matrices using the `SU(2)_L × U(1)_Y`-covariant quaternionic Higgs
bidoublet in slots `36..39`. -/
def smQuatField1P (P : SmParams) (Y : SmYukawaData) (m : Fin 40) :
    Matrix SmMatterIndex SmMatterIndex ℂ :=
  if _h1 : m.val < 24 then
    smGluon1P P ⟨m.val / 3, by omega⟩ ⟨m.val % 3, by omega⟩
  else if _h2 : m.val < 33 then
    smWeak1P P ⟨(m.val - 24) / 3, by omega⟩ ⟨(m.val - 24) % 3, by omega⟩
  else if _h3 : m.val < 36 then
    smHyper1P P ⟨m.val - 33, by omega⟩
  else
    smQuatYukawa1P Y ⟨m.val - 36, by omega⟩

theorem smQuatField1P_hermitian (P : SmParams) (Y : SmYukawaData) (m : Fin 40) :
    (smQuatField1P P Y m)ᴴ = smQuatField1P P Y m := by
  unfold smQuatField1P
  split_ifs
  · exact smGluon1P_hermitian P _ _
  · exact smWeak1P_hermitian P _ _
  · exact smHyper1P_hermitian P _
  · exact smQuatYukawa1P_hermitian Y _

/-- Weyl-gauge-covariant 3-generation, 96-mode SM coupling bundle. -/
def smWeylCouplings (P : SmParams) (Y : SmYukawaData) :
    SmCoupledCouplings (Finset (Fin 96)) where
  diracA j := toFermiMatrix (smDirac1P j)
  diracA_herm j := toFermiMatrix_hermitian (smDirac1P_hermitian j)
  fieldJ m := toFermiMatrix (smQuatField1P P Y m)
  fieldJ_herm m := toFermiMatrix_hermitian (smQuatField1P_hermitian P Y m)
  massM0 := 0
  massM0_herm := by simp

/-- **Unconditional ESA of the Weyl-gauge-covariant 96-mode SM inner Hamiltonian.** -/
theorem smWeyl96_momCont_h_esa (P : SmParams) (Y : SmYukawaData) :
    EssentiallySelfAdjointOn (coupledCore (polyGaussCore (d := 43)) (Finset (Fin 96)))
      (smMomContFullHam P (smWeylCouplings P Y)) :=
  sm96_momCont_h_esa P (smWeylCouplings P Y)

/-- **Unique self-adjoint extension and inner Stone flow of the Weyl-gauge 96-mode SM.** -/
theorem smWeyl96_momCont_inner_flow (P : SmParams) (Y : SmYukawaData) :
    ∃ (T : UnboundedSelfAdjoint (CoupledSpace (L2d 43) (Finset (Fin 96))))
      (U : ℝ → (CoupledSpace (L2d 43) (Finset (Fin 96)) →L[ℂ]
        CoupledSpace (L2d 43) (Finset (Fin 96)))),
      IsSelfAdjointExtension (smMomContFullHam P (smWeylCouplings P Y)) T.op ∧
        IsStoneFlow T U :=
  sm96_momCont_inner_flow P (smWeylCouplings P Y)

theorem smWeyl96_momCont_even_esa (P : SmParams) (Y : SmYukawaData) :
    EssentiallySelfAdjointOn (coupledCore (polyGaussCore (d := 43)) EvenOcc)
      (smMomContFullHam P (restrictEven (smWeylCouplings P Y))) :=
  sm96_momCont_even_esa P (smWeylCouplings P Y)

theorem smWeyl96_momCont_odd_esa (P : SmParams) (Y : SmYukawaData) :
    EssentiallySelfAdjointOn (coupledCore (polyGaussCore (d := 43)) OddOcc)
      (smMomContFullHam P (restrictOdd (smWeylCouplings P Y))) :=
  sm96_momCont_odd_esa P (smWeylCouplings P Y)

/-- **Unconditional ESA of the Weyl-gauge 96-mode SM on `Γ_s(H_even) ⊗̂ Γ_a(H_odd)`.** -/
theorem smWeyl96_gradedOuter_esa (P : SmParams) (Y : SmYukawaData) :
    EssentiallySelfAdjointOn
      (gradedOuterDom SmEvenSpace SmOddSpace
        (coupledCore (polyGaussCore (d := 43)) EvenOcc)
        (coupledCore (polyGaussCore (d := 43)) OddOcc))
      (dGammaGraded SmEvenSpace SmOddSpace
        (coupledCore (polyGaussCore (d := 43)) EvenOcc)
        (coupledCore (polyGaussCore (d := 43)) OddOcc)
        (smMomContFullHam P (restrictEven (smWeylCouplings P Y)))
        (smMomContFullHam P (restrictOdd (smWeylCouplings P Y)))) :=
  dGammaGraded_esa SmEvenSpace SmOddSpace _ _
    (coupledCore_dense polyGaussCore_dense)
    (coupledCore_dense polyGaussCore_dense)
    (coupledFullHam_symmetricOn (smMomContScalarData P) _)
    (coupledFullHam_symmetricOn (smMomContScalarData P) _)
    (smWeyl96_momCont_even_esa P Y)
    (smWeyl96_momCont_odd_esa P Y)

/-- **Unique self-adjoint extension and unitary Stone flow on `Γ_s(H_even) ⊗̂ Γ_a(H_odd)`.** -/
theorem smWeyl96_gradedOuter_stone_flow (P : SmParams) (Y : SmYukawaData) :
    ∃ (T : UnboundedSelfAdjoint (GradedOuterFock SmEvenSpace SmOddSpace))
      (U : ℝ → (GradedOuterFock SmEvenSpace SmOddSpace →L[ℂ]
        GradedOuterFock SmEvenSpace SmOddSpace)),
      IsSelfAdjointExtension
        (dGammaGraded SmEvenSpace SmOddSpace
          (coupledCore (polyGaussCore (d := 43)) EvenOcc)
          (coupledCore (polyGaussCore (d := 43)) OddOcc)
          (smMomContFullHam P (restrictEven (smWeylCouplings P Y)))
          (smMomContFullHam P (restrictOdd (smWeylCouplings P Y)))) T.op ∧
      IsStoneFlow T U :=
  dGammaGraded_stone_flow SmEvenSpace SmOddSpace _ _
    (coupledCore_dense polyGaussCore_dense)
    (coupledCore_dense polyGaussCore_dense)
    (coupledFullHam_symmetricOn (smMomContScalarData P) _)
    (coupledFullHam_symmetricOn (smMomContScalarData P) _)
    (smWeyl96_momCont_even_esa P Y)
    (smWeyl96_momCont_odd_esa P Y)

/-! ## Part 3 — Bosonic global `SU(3)_C × SU(2)_L × U(1)_Y` rotation flow on `L²(ℝ⁴³)` -/

/-- Real antisymmetric Higgs rotation generator `exp(-t T_w)` (`SU(2)_L`). -/
def smPhiWeakFlow (w : Fin 3) (t : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  NormedSpace.exp ((-t) • Matrix.of (smQuatTgen w))

/-- Real antisymmetric Higgs rotation generator `exp(+t Y)` (`U(1)_Y`). -/
def smPhiHyperFlow (t : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  NormedSpace.exp (t • Matrix.of smQuatYgen)

private theorem exp_skew_zero {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    NormedSpace.exp ((0 : ℝ) • A) = 1 := by simp

private theorem exp_skew_add {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (s t : ℝ) :
    NormedSpace.exp (s • A) * NormedSpace.exp (t • A) = NormedSpace.exp ((s + t) • A) := by
  have hc : Commute (s • A) (t • A) := ((Commute.refl A).smul_left s).smul_right t
  calc NormedSpace.exp (s • A) * NormedSpace.exp (t • A)
      = NormedSpace.exp (s • A + t • A) := (NormedSpace.exp_add_of_commute hc).symm
    _ = NormedSpace.exp ((s + t) • A) := by rw [← add_smul]

private theorem exp_skew_transpose {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : Aᵀ = -A)
    (t : ℝ) : Matrix.transpose (NormedSpace.exp (t • A)) = NormedSpace.exp ((-t) • A) := by
  rw [← Matrix.exp_transpose, Matrix.transpose_smul, hA, smul_neg, neg_smul]

@[simp] theorem smPhiWeakFlow_zero (w : Fin 3) : smPhiWeakFlow w 0 = 1 := by
  simp [smPhiWeakFlow]

theorem smPhiWeakFlow_add (w : Fin 3) (s t : ℝ) :
    smPhiWeakFlow w s * smPhiWeakFlow w t = smPhiWeakFlow w (s + t) := by
  have := exp_skew_add (Matrix.of (smQuatTgen w)) (-s) (-t)
  rw [← neg_add] at this; exact this

theorem smPhiWeakFlow_transpose (w : Fin 3) (t : ℝ) :
    Matrix.transpose (smPhiWeakFlow w t) = smPhiWeakFlow w (-t) := by
  simpa [smPhiWeakFlow] using exp_skew_transpose (smQuatTgen_transpose w) (-t)

theorem smPhiWeakFlow_transpose_mul (w : Fin 3) (t : ℝ) :
    Matrix.transpose (smPhiWeakFlow w t) * smPhiWeakFlow w t = 1 := by
  rw [smPhiWeakFlow_transpose, smPhiWeakFlow_add, neg_add_cancel, smPhiWeakFlow_zero]

theorem smPhiWeakFlow_mul_transpose (w : Fin 3) (t : ℝ) :
    smPhiWeakFlow w t * Matrix.transpose (smPhiWeakFlow w t) = 1 := by
  rw [smPhiWeakFlow_transpose, smPhiWeakFlow_add, add_neg_cancel, smPhiWeakFlow_zero]

@[simp] theorem smPhiHyperFlow_zero : smPhiHyperFlow 0 = 1 := by
  simp [smPhiHyperFlow]

theorem smPhiHyperFlow_add (s t : ℝ) :
    smPhiHyperFlow s * smPhiHyperFlow t = smPhiHyperFlow (s + t) :=
  exp_skew_add (Matrix.of smQuatYgen) s t

theorem smPhiHyperFlow_transpose (t : ℝ) :
    Matrix.transpose (smPhiHyperFlow t) = smPhiHyperFlow (-t) :=
  exp_skew_transpose smQuatYgen_transpose t

theorem smPhiHyperFlow_transpose_mul (t : ℝ) :
    Matrix.transpose (smPhiHyperFlow t) * smPhiHyperFlow t = 1 := by
  rw [smPhiHyperFlow_transpose, smPhiHyperFlow_add, neg_add_cancel, smPhiHyperFlow_zero]

theorem smPhiHyperFlow_mul_transpose (t : ℝ) :
    smPhiHyperFlow t * Matrix.transpose (smPhiHyperFlow t) = 1 := by
  rw [smPhiHyperFlow_transpose, smPhiHyperFlow_add, add_neg_cancel, smPhiHyperFlow_zero]

/-- Auxiliary: `O(t) * M * O(t)ᵀ = M` whenever `A` commutes with `M`. -/
private theorem exp_conj_const_eq {n : ℕ} {A M : Matrix (Fin n) (Fin n) ℝ}
    (hA : Aᵀ = -A) (hc : A * M = M * A) (t : ℝ) :
    NormedSpace.exp (t • A) * M * (NormedSpace.exp (t • A))ᵀ = M := by
  have hcomm : Commute (NormedSpace.exp (t • A)) M :=
    Commute.exp_left (show Commute (t • A) M from (show Commute A M from hc).smul_left t)
  rw [hcomm.eq, mul_assoc, exp_skew_transpose hA t, exp_skew_add, add_neg_cancel,
    zero_smul, NormedSpace.exp_zero, mul_one]

/-- **`U(1)_Y` invariance of `smQuatTgen` and `smQuatYgen`.** -/
theorem smPhiHyperFlow_conj_tgen (m : Fin 3) (t : ℝ) :
    smPhiHyperFlow t * Matrix.of (smQuatTgen m) * (smPhiHyperFlow t)ᵀ =
      Matrix.of (smQuatTgen m) :=
  exp_conj_const_eq smQuatYgen_transpose (smQuatTgen_comm_smQuatYgen m).symm t

theorem smPhiHyperFlow_conj_ygen (t : ℝ) :
    smPhiHyperFlow t * Matrix.of smQuatYgen * (smPhiHyperFlow t)ᵀ =
      Matrix.of smQuatYgen :=
  exp_conj_const_eq smQuatYgen_transpose rfl t

/-- **`SU(2)_L` invariance of `smQuatYgen`.** -/
theorem smPhiWeakFlow_conj_ygen (w : Fin 3) (t : ℝ) :
    smPhiWeakFlow w t * Matrix.of smQuatYgen * (smPhiWeakFlow w t)ᵀ =
      Matrix.of smQuatYgen :=
  exp_conj_const_eq (smQuatTgen_transpose w) (smQuatTgen_comm_smQuatYgen w) (-t)

/-- **`SU(2)_L` adjoint covariance of `smQuatTgen`:**
`∑_m (adFlow w t)_{n,m} (O_φ(t) T_m O_φ(t)ᵀ) = T_n`. -/
theorem smPhiWeakFlow_cov_tgen (w n : Fin 3) (t : ℝ) :
    ∑ m : Fin 3, adFlow su2GaugeAlgebra w t n m •
        (smPhiWeakFlow w t * Matrix.of (smQuatTgen m) * (smPhiWeakFlow w t)ᵀ) =
      Matrix.of (smQuatTgen n) := by
  let F : ℝ → Matrix (Fin 4) (Fin 4) ℝ := fun s =>
    ∑ m : Fin 3, adFlow su2GaugeAlgebra w s n m •
      (smPhiWeakFlow w s * Matrix.of (smQuatTgen m) * (smPhiWeakFlow w s)ᵀ)
  have hF0 : F 0 = Matrix.of (smQuatTgen n) := by
    simp [F, Matrix.one_apply]
  have hder : ∀ s : ℝ, HasDerivAt F 0 s := fun s => by
    have hsum : HasDerivAt F
        (∑ m : Fin 3,
          ((-(adFlow su2GaugeAlgebra w s * adMat su2GaugeAlgebra w) n m) •
              (smPhiWeakFlow w s * Matrix.of (smQuatTgen m) * (smPhiWeakFlow w s)ᵀ) +
            adFlow su2GaugeAlgebra w s n m •
              (smPhiWeakFlow w s *
                (-(Matrix.of (smQuatTgen w) * Matrix.of (smQuatTgen m) -
                    Matrix.of (smQuatTgen m) * Matrix.of (smQuatTgen w))) *
                (smPhiWeakFlow w s)ᵀ))) s := by
      dsimp only [F]
      refine HasDerivAt.fun_sum (u := Finset.univ) fun m _ => ?_
      have h_ad : HasDerivAt (fun r => adFlow su2GaugeAlgebra w r n m)
          (-(adFlow su2GaugeAlgebra w s * adMat su2GaugeAlgebra w) n m) s := by
        exact (hasDerivAt_pi.mp (hasDerivAt_pi.mp (adFlow_hasDerivAt_right su2GaugeAlgebra w s) n)) m
      have hL : HasDerivAt (fun r => smPhiWeakFlow w r)
          (-(smPhiWeakFlow w s * Matrix.of (smQuatTgen w))) s := by
        have h1 := hasDerivAt_exp_smul_const' (-(Matrix.of (smQuatTgen w))) s
        have hc : Commute (Matrix.of (smQuatTgen w)) (smPhiWeakFlow w s) :=
          Commute.exp_right ((Commute.refl (Matrix.of (smQuatTgen w))).smul_right (-s))
        have heq : (-(Matrix.of (smQuatTgen w))) * smPhiWeakFlow w s =
            -(smPhiWeakFlow w s * Matrix.of (smQuatTgen w)) := by
          rw [neg_mul, hc.eq]
        convert h1 using 1
        · funext r; simp only [smPhiWeakFlow, smul_neg, neg_smul]
        · simpa only [smPhiWeakFlow, smul_neg, neg_smul] using heq.symm
      have hR : HasDerivAt (fun r => (smPhiWeakFlow w r)ᵀ)
          (Matrix.of (smQuatTgen w) * (smPhiWeakFlow w s)ᵀ) s := by
        have ht : HasDerivAt (fun r => (smPhiWeakFlow w r)ᵀ)
            (-(smPhiWeakFlow w s * Matrix.of (smQuatTgen w)))ᵀ s := by
          let trCLM : Matrix (Fin 4) (Fin 4) ℝ →L[ℝ] Matrix (Fin 4) (Fin 4) ℝ :=
            LinearMap.toContinuousLinearMap
              { toFun := Matrix.transpose
                map_add' := Matrix.transpose_add
                map_smul' := fun r A => Matrix.transpose_smul r A }
          exact trCLM.hasFDerivAt.comp_hasDerivAt s hL
        convert ht using 1
        rw [Matrix.transpose_neg, Matrix.transpose_mul, smQuatTgen_transpose, neg_mul, neg_neg]
      have hmid : HasDerivAt
          (fun r => smPhiWeakFlow w r * Matrix.of (smQuatTgen m) * (smPhiWeakFlow w r)ᵀ)
          (smPhiWeakFlow w s *
            (-(Matrix.of (smQuatTgen w) * Matrix.of (smQuatTgen m) -
                Matrix.of (smQuatTgen m) * Matrix.of (smQuatTgen w))) *
            (smPhiWeakFlow w s)ᵀ) s := by
        have h1 := (hL.mul_const (Matrix.of (smQuatTgen m))).mul hR
        convert h1 using 1
        noncomm_ring
      convert h_ad.smul hmid using 1
      exact add_comm _ _
    convert hsum using 1
    -- Cancel using `smQuatTgen_bracket`: `-[T_w, T_m] = ∑_p su2Struct w m p • T_p`.
    have hstep1 : ∀ m : Fin 3,
        adFlow su2GaugeAlgebra w s n m •
          (smPhiWeakFlow w s *
            (-(Matrix.of (smQuatTgen w) * Matrix.of (smQuatTgen m) -
                Matrix.of (smQuatTgen m) * Matrix.of (smQuatTgen w))) *
            (smPhiWeakFlow w s)ᵀ) =
        ∑ p : Fin 3, (adFlow su2GaugeAlgebra w s n m * su2Struct w m p) •
          (smPhiWeakFlow w s * Matrix.of (smQuatTgen p) * (smPhiWeakFlow w s)ᵀ) := by
      intro m
      rw [smQuatTgen_bracket w m, neg_neg, Finset.mul_sum, Finset.sum_mul, Finset.smul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Matrix.mul_smul, Matrix.smul_mul, smul_smul]
    rw [Finset.sum_add_distrib, Finset.sum_congr rfl fun m _ => hstep1 m, Finset.sum_comm]
    rw [← Finset.sum_add_distrib]
    symm
    refine Finset.sum_eq_zero fun p _ => ?_
    rw [← Finset.sum_smul, ← add_smul]
    have hcoeff :
        -(adFlow su2GaugeAlgebra w s * adMat su2GaugeAlgebra w) n p +
          ∑ m : Fin 3, adFlow su2GaugeAlgebra w s n m * su2Struct w m p = 0 := by
      simp only [Matrix.neg_apply, Matrix.mul_apply, adMat, su2GaugeAlgebra]
      rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun m _ => ?_
      have hc : su2Struct m p w = su2Struct w m p := by
        fin_cases w <;> fin_cases m <;> fin_cases p <;>
          simp [su2Struct, BookProof.SmBrstGhost.epsZ]
      rw [hc]; ring
    rw [hcoeff, zero_smul]
  ext i j
  have hconst := is_const_of_deriv_eq_zero
    (f := fun s => F s i j)
    (fun s => ((hasDerivAt_pi.mp (hasDerivAt_pi.mp (hder s) i)) j).differentiableAt)
    (fun s => ((hasDerivAt_pi.mp (hasDerivAt_pi.mp (hder s) i)) j).deriv) t 0
  exact hconst.trans (congrFun (congrFun hF0 i) j)

/-- **`43 × 43` orthogonal block matrix** representing the `12` global `SU(3)_C × SU(2)_L × U(1)_Y`
generators (`0..7` colour, `8..10` weak, `11` hypercharge) on `ℝ³_k × ℝ⁴⁰_Q`. -/
def smWeylBosMat (g : Fin 12) (t : ℝ) : Matrix (Fin 43) (Fin 43) ℝ :=
  fun r c =>
    if hrk : r.val < 3 then
      if r = c then 1 else 0
    else if hrg : r.val < 27 then
      if hcg : 3 ≤ c.val ∧ c.val < 27 then
        if (r.val - 3) % 3 = (c.val - 3) % 3 then
          if hg : g.val < 8 then
            adFlow su3GaugeAlgebra ⟨g.val, hg⟩ t ⟨(r.val - 3) / 3, by omega⟩
              ⟨(c.val - 3) / 3, by omega⟩
          else if r = c then 1 else 0
        else 0
      else 0
    else if hrw : r.val < 36 then
      if hcw : 27 ≤ c.val ∧ c.val < 36 then
        if (r.val - 27) % 3 = (c.val - 27) % 3 then
          if hg : 8 ≤ g.val ∧ g.val < 11 then
            adFlow su2GaugeAlgebra ⟨g.val - 8, by omega⟩ t ⟨(r.val - 27) / 3, by omega⟩
              ⟨(c.val - 27) / 3, by omega⟩
          else if r = c then 1 else 0
        else 0
      else 0
    else if hrb : r.val < 39 then
      if r = c then 1 else 0
    else
      if hcφ : 39 ≤ c.val then
        if hg : 8 ≤ g.val ∧ g.val < 11 then
          smPhiWeakFlow ⟨g.val - 8, by omega⟩ t ⟨r.val - 39, by omega⟩ ⟨c.val - 39, by omega⟩
        else if g.val = 11 then
          smPhiHyperFlow t ⟨r.val - 39, by omega⟩ ⟨c.val - 39, by omega⟩
        else if r = c then 1 else 0
      else 0

/-- Helper: `smWeylBosMat` is identity on `smKCoord`. -/
@[simp] theorem smWeylBosMat_k_left (g : Fin 12) (t : ℝ) (i : Fin 3) (c : Fin 43) :
    smWeylBosMat g t (smKCoord i) c = if smKCoord i = c then 1 else 0 := by
  have hi : (smKCoord i).val < 3 := by dsimp [smKCoord]; omega
  simp [smWeylBosMat, hi]

@[simp] theorem smWeylBosMat_B_left (g : Fin 12) (t : ℝ) (i : Fin 3) (c : Fin 43) :
    smWeylBosMat g t (smBCoord i) c = if smBCoord i = c then 1 else 0 := by
  have h1 : ¬ (smBCoord i).val < 3 := by dsimp [smBCoord]; omega
  have h2 : ¬ (smBCoord i).val < 27 := by dsimp [smBCoord]; omega
  have h3 : ¬ (smBCoord i).val < 36 := by dsimp [smBCoord]; omega
  have h4 : (smBCoord i).val < 39 := by dsimp [smBCoord]; omega
  simp [smWeylBosMat, h1, h2, h3, h4]

private def smBosColorBlock (g : Fin 12) (t : ℝ) : Matrix (Fin 8) (Fin 8) ℝ :=
  if hg : g.val < 8 then adFlow su3GaugeAlgebra ⟨g.val, hg⟩ t else 1

private def smBosWeakBlock (g : Fin 12) (t : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  if hg : 8 ≤ g.val ∧ g.val < 11 then adFlow su2GaugeAlgebra ⟨g.val - 8, by omega⟩ t else 1

private def smBosPhiBlock (g : Fin 12) (t : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  if hg : 8 ≤ g.val ∧ g.val < 11 then smPhiWeakFlow ⟨g.val - 8, by omega⟩ t
  else if g.val = 11 then smPhiHyperFlow t else 1

private theorem smBosColorBlock_zero (g : Fin 12) : smBosColorBlock g 0 = 1 := by
  unfold smBosColorBlock; split_ifs <;> simp

private theorem smBosWeakBlock_zero (g : Fin 12) : smBosWeakBlock g 0 = 1 := by
  unfold smBosWeakBlock; split_ifs <;> simp

private theorem smBosPhiBlock_zero (g : Fin 12) : smBosPhiBlock g 0 = 1 := by
  unfold smBosPhiBlock; split_ifs <;> simp

private theorem smBosColorBlock_add (g : Fin 12) (s t : ℝ) :
    smBosColorBlock g s * smBosColorBlock g t = smBosColorBlock g (s + t) := by
  unfold smBosColorBlock; split_ifs <;> simp [adFlow_add]

private theorem smBosWeakBlock_add (g : Fin 12) (s t : ℝ) :
    smBosWeakBlock g s * smBosWeakBlock g t = smBosWeakBlock g (s + t) := by
  unfold smBosWeakBlock; split_ifs <;> simp [adFlow_add]

private theorem smBosPhiBlock_add (g : Fin 12) (s t : ℝ) :
    smBosPhiBlock g s * smBosPhiBlock g t = smBosPhiBlock g (s + t) := by
  unfold smBosPhiBlock
  split_ifs
  · exact smPhiWeakFlow_add _ s t
  · exact smPhiHyperFlow_add s t
  · simp

private theorem smBosColorBlock_transpose (g : Fin 12) (t : ℝ) :
    (smBosColorBlock g t)ᵀ = smBosColorBlock g (-t) := by
  unfold smBosColorBlock
  split_ifs with hg
  · have h := adFlow_transpose_mul su3GaugeAlgebra ⟨g.val, hg⟩ t
    calc (adFlow su3GaugeAlgebra ⟨g.val, hg⟩ t)ᵀ
        = (adFlow su3GaugeAlgebra ⟨g.val, hg⟩ t)ᵀ *
            (adFlow su3GaugeAlgebra ⟨g.val, hg⟩ t * adFlow su3GaugeAlgebra ⟨g.val, hg⟩ (-t)) := by
              rw [adFlow_add, add_neg_cancel, adFlow_zero, mul_one]
      _ = ((adFlow su3GaugeAlgebra ⟨g.val, hg⟩ t)ᵀ * adFlow su3GaugeAlgebra ⟨g.val, hg⟩ t) *
            adFlow su3GaugeAlgebra ⟨g.val, hg⟩ (-t) := (Matrix.mul_assoc _ _ _).symm
      _ = adFlow su3GaugeAlgebra ⟨g.val, hg⟩ (-t) := by rw [h, one_mul]
  · simp

private theorem smBosWeakBlock_transpose (g : Fin 12) (t : ℝ) :
    (smBosWeakBlock g t)ᵀ = smBosWeakBlock g (-t) := by
  unfold smBosWeakBlock
  split_ifs with hg
  · have h := adFlow_transpose_mul su2GaugeAlgebra ⟨g.val - 8, by omega⟩ t
    calc (adFlow su2GaugeAlgebra ⟨g.val - 8, by omega⟩ t)ᵀ
        = (adFlow su2GaugeAlgebra ⟨g.val - 8, by omega⟩ t)ᵀ *
            (adFlow su2GaugeAlgebra ⟨g.val - 8, by omega⟩ t *
              adFlow su2GaugeAlgebra ⟨g.val - 8, by omega⟩ (-t)) := by
              rw [adFlow_add, add_neg_cancel, adFlow_zero, mul_one]
      _ = ((adFlow su2GaugeAlgebra ⟨g.val - 8, by omega⟩ t)ᵀ *
              adFlow su2GaugeAlgebra ⟨g.val - 8, by omega⟩ t) *
            adFlow su2GaugeAlgebra ⟨g.val - 8, by omega⟩ (-t) := (Matrix.mul_assoc _ _ _).symm
      _ = adFlow su2GaugeAlgebra ⟨g.val - 8, by omega⟩ (-t) := by rw [h, one_mul]
  · simp

private theorem smBosPhiBlock_transpose (g : Fin 12) (t : ℝ) :
    (smBosPhiBlock g t)ᵀ = smBosPhiBlock g (-t) := by
  unfold smBosPhiBlock
  split_ifs
  · exact smPhiWeakFlow_transpose _ t
  · exact smPhiHyperFlow_transpose t
  · simp

private theorem fin43_sum_split {M : Type*} [AddCommMonoid M] (f : Fin 43 → M) :
    ∑ x : Fin 43, f x =
      (∑ i : Fin 3, f (smKCoord i)) +
      (∑ a : Fin 8, ∑ j : Fin 3, f (smGCoord a j)) +
      (∑ m : Fin 3, ∑ j : Fin 3, f (smWCoord m j)) +
      (∑ i : Fin 3, f (smBCoord i)) +
      (∑ a : Fin 4, f (smPhiCoord a)) := by
  let e : (Fin 3 ⊕ (Fin 8 × Fin 3) ⊕ (Fin 3 × Fin 3) ⊕ Fin 3 ⊕ Fin 4) ≃ Fin 43 :=
    { toFun := fun x => match x with
        | .inl i => smKCoord i
        | .inr (.inl p) => smGCoord p.1 p.2
        | .inr (.inr (.inl p)) => smWCoord p.1 p.2
        | .inr (.inr (.inr (.inl i))) => smBCoord i
        | .inr (.inr (.inr (.inr a))) => smPhiCoord a
      invFun := fun r =>
        if h1 : r.val < 3 then .inl ⟨r.val, h1⟩
        else if h2 : r.val < 27 then
          .inr (.inl (⟨(r.val - 3) / 3, by omega⟩, ⟨(r.val - 3) % 3, by omega⟩))
        else if h3 : r.val < 36 then
          .inr (.inr (.inl (⟨(r.val - 27) / 3, by omega⟩, ⟨(r.val - 27) % 3, by omega⟩)))
        else if h4 : r.val < 39 then .inr (.inr (.inr (.inl ⟨r.val - 36, by omega⟩)))
        else .inr (.inr (.inr (.inr ⟨r.val - 39, by omega⟩)))
      left_inv := by
        rintro (i | ⟨a, j⟩ | ⟨m, j⟩ | i | a) <;> dsimp only [smKCoord, smGCoord, smWCoord, smBCoord, smPhiCoord]
        · rw [dif_pos i.isLt]
        · rw [dif_neg (by omega), dif_pos (by omega)]
          exact congrArg (Sum.inr ∘ Sum.inl) (Prod.ext (Fin.ext (by have := j.isLt; dsimp; omega))
            (Fin.ext (by have := j.isLt; dsimp; omega)))
        · rw [dif_neg (by omega), dif_neg (by omega), dif_pos (by omega)]
          exact congrArg (Sum.inr ∘ Sum.inr ∘ Sum.inl)
            (Prod.ext (Fin.ext (by have := j.isLt; dsimp; omega))
              (Fin.ext (by have := j.isLt; dsimp; omega)))
        · rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_pos (by omega)]
          exact congrArg (Sum.inr ∘ Sum.inr ∘ Sum.inr ∘ Sum.inl) (Fin.ext (by dsimp; omega))
        · rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_neg (by omega)]
          exact congrArg (Sum.inr ∘ Sum.inr ∘ Sum.inr ∘ Sum.inr) (Fin.ext (by dsimp; omega))
      right_inv := by
        intro r
        dsimp only
        by_cases h1 : r.val < 3
        · rw [dif_pos h1]; exact Fin.ext rfl
        · rw [dif_neg h1]
          by_cases h2 : r.val < 27
          · rw [dif_pos h2]; exact Fin.ext (by dsimp [smGCoord]; omega)
          · rw [dif_neg h2]
            by_cases h3 : r.val < 36
            · rw [dif_pos h3]; exact Fin.ext (by dsimp [smWCoord]; omega)
            · rw [dif_neg h3]
              by_cases h4 : r.val < 39
              · rw [dif_pos h4]; exact Fin.ext (by dsimp [smBCoord]; omega)
              · rw [dif_neg h4]; exact Fin.ext (by dsimp [smPhiCoord]; omega) }
  rw [← Equiv.sum_comp e]
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, Equiv.coe_fn_mk, e, add_assoc]

@[simp] theorem smWeylBosMat_G_G (g : Fin 12) (t : ℝ) (a b : Fin 8) (j l : Fin 3) :
    smWeylBosMat g t (smGCoord a j) (smGCoord b l) =
      if j = l then smBosColorBlock g t a b else 0 := by
  have h1 : ¬ (smGCoord a j).val < 3 := by dsimp [smGCoord]; omega
  have h2 : (smGCoord a j).val < 27 := by dsimp [smGCoord]; omega
  have h3 : 3 ≤ (smGCoord b l).val ∧ (smGCoord b l).val < 27 := by dsimp [smGCoord]; omega
  have hdiv1 : ((smGCoord a j).val - 3) / 3 = a.val := by dsimp [smGCoord]; omega
  have hdiv2 : ((smGCoord b l).val - 3) / 3 = b.val := by dsimp [smGCoord]; omega
  have hmod1 : ((smGCoord a j).val - 3) % 3 = j.val := by dsimp [smGCoord]; omega
  have hmod2 : ((smGCoord b l).val - 3) % 3 = l.val := by dsimp [smGCoord]; omega
  simp only [smWeylBosMat, h1, h2, h3, hmod1, hmod2, hdiv1, hdiv2, dite_false, dite_true,
    smBosColorBlock, smGCoord_eq_iff]
  by_cases hjl : j = l
  · subst hjl
    simp only [if_true, Fin.ext_iff, and_true, true_and]
    split_ifs with hg h1' <;> simp_all [Matrix.one_apply, Fin.ext_iff]
  · have : j.val ≠ l.val := fun h => hjl (Fin.ext h)
    simp [hjl, this]

@[simp] theorem smWeylBosMat_W_W (g : Fin 12) (t : ℝ) (m n : Fin 3) (j l : Fin 3) :
    smWeylBosMat g t (smWCoord m j) (smWCoord n l) =
      if j = l then smBosWeakBlock g t m n else 0 := by
  have h1 : ¬ (smWCoord m j).val < 3 := by dsimp [smWCoord]; omega
  have h2 : ¬ (smWCoord m j).val < 27 := by dsimp [smWCoord]; omega
  have h3 : (smWCoord m j).val < 36 := by dsimp [smWCoord]; omega
  have h4 : 27 ≤ (smWCoord n l).val ∧ (smWCoord n l).val < 36 := by dsimp [smWCoord]; omega
  have hdiv1 : ((smWCoord m j).val - 27) / 3 = m.val := by dsimp [smWCoord]; omega
  have hdiv2 : ((smWCoord n l).val - 27) / 3 = n.val := by dsimp [smWCoord]; omega
  have hmod1 : ((smWCoord m j).val - 27) % 3 = j.val := by dsimp [smWCoord]; omega
  have hmod2 : ((smWCoord n l).val - 27) % 3 = l.val := by dsimp [smWCoord]; omega
  simp only [smWeylBosMat, h1, h2, h3, h4, hmod1, hmod2, hdiv1, hdiv2, dite_false, dite_true,
    smBosWeakBlock, smWCoord_eq_iff]
  by_cases hjl : j = l
  · subst hjl
    simp only [if_true, Fin.ext_iff, and_true, true_and]
    split_ifs with hg h1' <;> simp_all [Matrix.one_apply, Fin.ext_iff]
  · have : j.val ≠ l.val := fun h => hjl (Fin.ext h)
    simp [hjl, this]

@[simp] theorem smWeylBosMat_Phi_Phi (g : Fin 12) (t : ℝ) (a b : Fin 4) :
    smWeylBosMat g t (smPhiCoord a) (smPhiCoord b) = smBosPhiBlock g t a b := by
  have h1 : ¬ (smPhiCoord a).val < 3 := by dsimp [smPhiCoord]; omega
  have h2 : ¬ (smPhiCoord a).val < 27 := by dsimp [smPhiCoord]; omega
  have h3 : ¬ (smPhiCoord a).val < 36 := by dsimp [smPhiCoord]; omega
  have h4 : ¬ (smPhiCoord a).val < 39 := by dsimp [smPhiCoord]; omega
  have h5 : 39 ≤ (smPhiCoord b).val := by dsimp [smPhiCoord]; omega
  have hsub1 : (smPhiCoord a).val - 39 = a.val := by dsimp [smPhiCoord]; omega
  have hsub2 : (smPhiCoord b).val - 39 = b.val := by dsimp [smPhiCoord]; omega
  have heq : (smPhiCoord a = smPhiCoord b) ↔ (a = b) := by
    simp [smPhiCoord, Fin.ext_iff]
  simp only [smWeylBosMat, h1, h2, h3, h4, h5, hsub1, hsub2, dite_false, dite_true,
    smBosPhiBlock, heq]
  split_ifs with h1' h2' <;> simp_all [Matrix.one_apply]

private theorem smWeylBosMat_cases (g : Fin 12) (t : ℝ) (r c : Fin 43) :
    (r.val < 3 ∧ smWeylBosMat g t r c = if r = c then 1 else 0) ∨
    (3 ≤ r.val ∧ r.val < 27 ∧
      (¬ (3 ≤ c.val ∧ c.val < 27) → smWeylBosMat g t r c = 0)) ∨
    (27 ≤ r.val ∧ r.val < 36 ∧
      (¬ (27 ≤ c.val ∧ c.val < 36) → smWeylBosMat g t r c = 0)) ∨
    (36 ≤ r.val ∧ r.val < 39 ∧ smWeylBosMat g t r c = if r = c then 1 else 0) ∨
    (39 ≤ r.val ∧ (¬ (39 ≤ c.val) → smWeylBosMat g t r c = 0)) := by
  by_cases h1 : r.val < 3
  · left; exact ⟨h1, by simp [smWeylBosMat, h1]⟩
  by_cases h2 : r.val < 27
  · right; left; exact ⟨by omega, h2, fun hc => by simp [smWeylBosMat, h1, h2, hc]⟩
  by_cases h3 : r.val < 36
  · right; right; left; exact ⟨by omega, h3, fun hc => by simp [smWeylBosMat, h1, h2, h3, hc]⟩
  by_cases h4 : r.val < 39
  · right; right; right; left; exact ⟨by omega, h4, by simp [smWeylBosMat, h1, h2, h3, h4]⟩
  · right; right; right; right; exact ⟨by omega, fun hc => by simp [smWeylBosMat, h1, h2, h3, h4, hc]⟩

private theorem fin43_forall_block {P : Fin 43 → Prop}
    (hk : ∀ i : Fin 3, P (smKCoord i))
    (hG : ∀ a : Fin 8, ∀ j : Fin 3, P (smGCoord a j))
    (hW : ∀ m : Fin 3, ∀ j : Fin 3, P (smWCoord m j))
    (hB : ∀ i : Fin 3, P (smBCoord i))
    (hP : ∀ a : Fin 4, P (smPhiCoord a)) (r : Fin 43) : P r := by
  by_cases h1 : r.val < 3
  · have : r = smKCoord ⟨r.val, h1⟩ := Fin.ext rfl; rw [this]; exact hk _
  by_cases h2 : r.val < 27
  · have : r = smGCoord ⟨(r.val - 3) / 3, by omega⟩ ⟨(r.val - 3) % 3, by omega⟩ :=
      Fin.ext (by dsimp [smGCoord]; omega)
    rw [this]; exact hG _ _
  by_cases h3 : r.val < 36
  · have : r = smWCoord ⟨(r.val - 27) / 3, by omega⟩ ⟨(r.val - 27) % 3, by omega⟩ :=
      Fin.ext (by dsimp [smWCoord]; omega)
    rw [this]; exact hW _ _
  by_cases h4 : r.val < 39
  · have : r = smBCoord ⟨r.val - 36, by omega⟩ := Fin.ext (by dsimp [smBCoord]; omega)
    rw [this]; exact hB _
  · have : r = smPhiCoord ⟨r.val - 39, by omega⟩ := Fin.ext (by dsimp [smPhiCoord]; omega)
    rw [this]; exact hP _

private theorem smWeylBosMat_off_G (g : Fin 12) (t : ℝ) (a : Fin 8) (j : Fin 3) {c : Fin 43}
    (hc : ¬ (3 ≤ c.val ∧ c.val < 27)) : smWeylBosMat g t (smGCoord a j) c = 0 := by
  have h1 : ¬ (smGCoord a j).val < 3 := by dsimp [smGCoord]; omega
  have h2 : (smGCoord a j).val < 27 := by dsimp [smGCoord]; omega
  simp [smWeylBosMat, h1, h2, hc]

private theorem smWeylBosMat_off_W (g : Fin 12) (t : ℝ) (m : Fin 3) (j : Fin 3) {c : Fin 43}
    (hc : ¬ (27 ≤ c.val ∧ c.val < 36)) : smWeylBosMat g t (smWCoord m j) c = 0 := by
  have h1 : ¬ (smWCoord m j).val < 3 := by dsimp [smWCoord]; omega
  have h2 : ¬ (smWCoord m j).val < 27 := by dsimp [smWCoord]; omega
  have h3 : (smWCoord m j).val < 36 := by dsimp [smWCoord]; omega
  simp [smWeylBosMat, h1, h2, h3, hc]

private theorem smWeylBosMat_off_Phi (g : Fin 12) (t : ℝ) (a : Fin 4) {c : Fin 43}
    (hc : ¬ (39 ≤ c.val)) : smWeylBosMat g t (smPhiCoord a) c = 0 := by
  have h1 : ¬ (smPhiCoord a).val < 3 := by dsimp [smPhiCoord]; omega
  have h2 : ¬ (smPhiCoord a).val < 27 := by dsimp [smPhiCoord]; omega
  have h3 : ¬ (smPhiCoord a).val < 36 := by dsimp [smPhiCoord]; omega
  have h4 : ¬ (smPhiCoord a).val < 39 := by dsimp [smPhiCoord]; omega
  simp [smWeylBosMat, h1, h2, h3, h4, hc]

@[simp] theorem smWeylBosMat_zero (g : Fin 12) : smWeylBosMat g 0 = 1 := by
  ext r c
  refine fin43_forall_block (P := fun r => smWeylBosMat g 0 r c = (1 : Matrix (Fin 43) (Fin 43) ℝ) r c)
    ?_ ?_ ?_ ?_ ?_ r
  · intro i; simp [smWeylBosMat_k_left, Matrix.one_apply]
  · intro a j
    apply fin43_forall_block (r := c)
    · intro i; rw [smWeylBosMat_off_G g 0 a j (by dsimp [smKCoord]; omega), Matrix.one_apply, if_neg]
      intro h; have := congrArg Fin.val h; dsimp [smGCoord, smKCoord] at this; omega
    · intro b l; simp only [smWeylBosMat_G_G, smBosColorBlock_zero, Matrix.one_apply,
        smGCoord_eq_iff]; by_cases h1 : a = b <;> by_cases h2 : j = l <;> simp [h1, h2]
    · intro m l; rw [smWeylBosMat_off_G g 0 a j (by dsimp [smWCoord]; omega), Matrix.one_apply, if_neg]
      intro h; have := congrArg Fin.val h; dsimp [smGCoord, smWCoord] at this; omega
    · intro i; rw [smWeylBosMat_off_G g 0 a j (by dsimp [smBCoord]; omega), Matrix.one_apply, if_neg]
      intro h; have := congrArg Fin.val h; dsimp [smGCoord, smBCoord] at this; omega
    · intro b; rw [smWeylBosMat_off_G g 0 a j (by dsimp [smPhiCoord]; omega), Matrix.one_apply, if_neg]
      intro h; have := congrArg Fin.val h; dsimp [smGCoord, smPhiCoord] at this; omega
  · intro m j
    apply fin43_forall_block (r := c)
    · intro i; rw [smWeylBosMat_off_W g 0 m j (by dsimp [smKCoord]; omega), Matrix.one_apply, if_neg]
      intro h; have := congrArg Fin.val h; dsimp [smWCoord, smKCoord] at this; omega
    · intro a l; rw [smWeylBosMat_off_W g 0 m j (by dsimp [smGCoord]; omega), Matrix.one_apply, if_neg]
      intro h; have := congrArg Fin.val h; dsimp [smWCoord, smGCoord] at this; omega
    · intro n l; simp only [smWeylBosMat_W_W, smBosWeakBlock_zero, Matrix.one_apply,
        smWCoord_eq_iff]; by_cases h1 : m = n <;> by_cases h2 : j = l <;> simp [h1, h2]
    · intro i; rw [smWeylBosMat_off_W g 0 m j (by dsimp [smBCoord]; omega), Matrix.one_apply, if_neg]
      intro h; have := congrArg Fin.val h; dsimp [smWCoord, smBCoord] at this; omega
    · intro b; rw [smWeylBosMat_off_W g 0 m j (by dsimp [smPhiCoord]; omega), Matrix.one_apply, if_neg]
      intro h; have := congrArg Fin.val h; dsimp [smWCoord, smPhiCoord] at this; omega
  · intro i; simp [smWeylBosMat_B_left, Matrix.one_apply]
  · intro a
    apply fin43_forall_block (r := c)
    · intro i; rw [smWeylBosMat_off_Phi g 0 a (by dsimp [smKCoord]; omega), Matrix.one_apply, if_neg]
      intro h; have := congrArg Fin.val h; dsimp [smPhiCoord, smKCoord] at this; omega
    · intro b l; rw [smWeylBosMat_off_Phi g 0 a (by dsimp [smGCoord]; omega), Matrix.one_apply, if_neg]
      intro h; have := congrArg Fin.val h; dsimp [smPhiCoord, smGCoord] at this; omega
    · intro m l; rw [smWeylBosMat_off_Phi g 0 a (by dsimp [smWCoord]; omega), Matrix.one_apply, if_neg]
      intro h; have := congrArg Fin.val h; dsimp [smPhiCoord, smWCoord] at this; omega
    · intro i; rw [smWeylBosMat_off_Phi g 0 a (by dsimp [smBCoord]; omega), Matrix.one_apply, if_neg]
      intro h; have := congrArg Fin.val h; dsimp [smPhiCoord, smBCoord] at this; omega
    · intro b
      change smWeylBosMat g 0 (smPhiCoord a) (smPhiCoord b) =
        (1 : Matrix (Fin 43) (Fin 43) ℝ) (smPhiCoord a) (smPhiCoord b)
      rw [smWeylBosMat_Phi_Phi, smBosPhiBlock_zero, Matrix.one_apply, Matrix.one_apply]
      by_cases h : a = b
      · subst h; simp [smPhiCoord]
      · simp [h, smPhiCoord, Fin.ext_iff]; exact fun hv => h (Fin.ext hv)

theorem smWeylBosMat_transpose (g : Fin 12) (t : ℝ) :
    (smWeylBosMat g t)ᵀ = smWeylBosMat g (-t) := by
  ext r c
  rw [Matrix.transpose_apply]
  apply fin43_forall_block (r := r)
  · intro i
    apply fin43_forall_block (r := c)
    · intro j; simp [smWeylBosMat_k_left, eq_comm]
    · intro a j; rw [smWeylBosMat_off_G g t a j (by dsimp [smKCoord]; omega), smWeylBosMat_k_left,
        if_neg (by intro h; have := congrArg Fin.val h; dsimp [smKCoord, smGCoord] at this; omega)]
    · intro m j; rw [smWeylBosMat_off_W g t m j (by dsimp [smKCoord]; omega), smWeylBosMat_k_left,
        if_neg (by intro h; have := congrArg Fin.val h; dsimp [smKCoord, smWCoord] at this; omega)]
    · intro j; rw [smWeylBosMat_B_left, smWeylBosMat_k_left,
        if_neg (by intro h; have := congrArg Fin.val h; dsimp [smBCoord, smKCoord] at this; omega),
        if_neg (by intro h; have := congrArg Fin.val h; dsimp [smKCoord, smBCoord] at this; omega)]
    · intro b; rw [smWeylBosMat_off_Phi g t b (by dsimp [smKCoord]; omega), smWeylBosMat_k_left,
        if_neg (by intro h; have := congrArg Fin.val h; dsimp [smKCoord, smPhiCoord] at this; omega)]
  · intro a j
    apply fin43_forall_block (r := c)
    · intro i; rw [smWeylBosMat_k_left, smWeylBosMat_off_G g (-t) a j (by dsimp [smKCoord]; omega),
        if_neg (by intro h; have := congrArg Fin.val h; dsimp [smKCoord, smGCoord] at this; omega)]
    · intro b l; rw [smWeylBosMat_G_G, smWeylBosMat_G_G]
      by_cases hjl : j = l
      · subst hjl; simp only [if_true]
        simpa [Matrix.transpose_apply] using congrFun (congrFun (smBosColorBlock_transpose g t) a) b
      · simp [hjl, Ne.symm hjl]
    · intro m l; rw [smWeylBosMat_off_W g t m l (by dsimp [smGCoord]; omega),
        smWeylBosMat_off_G g (-t) a j (by dsimp [smWCoord]; omega)]
    · intro i; rw [smWeylBosMat_B_left, smWeylBosMat_off_G g (-t) a j (by dsimp [smBCoord]; omega),
        if_neg (by intro h; have := congrArg Fin.val h; dsimp [smBCoord, smGCoord] at this; omega)]
    · intro b; rw [smWeylBosMat_off_Phi g t b (by dsimp [smGCoord]; omega),
        smWeylBosMat_off_G g (-t) a j (by dsimp [smPhiCoord]; omega)]
  · intro m j
    apply fin43_forall_block (r := c)
    · intro i; rw [smWeylBosMat_k_left, smWeylBosMat_off_W g (-t) m j (by dsimp [smKCoord]; omega),
        if_neg (by intro h; have := congrArg Fin.val h; dsimp [smKCoord, smWCoord] at this; omega)]
    · intro a l; rw [smWeylBosMat_off_G g t a l (by dsimp [smWCoord]; omega),
        smWeylBosMat_off_W g (-t) m j (by dsimp [smGCoord]; omega)]
    · intro n l; rw [smWeylBosMat_W_W, smWeylBosMat_W_W]
      by_cases hjl : j = l
      · subst hjl; simp only [if_true]
        simpa [Matrix.transpose_apply] using congrFun (congrFun (smBosWeakBlock_transpose g t) m) n
      · simp [hjl, Ne.symm hjl]
    · intro i; rw [smWeylBosMat_B_left, smWeylBosMat_off_W g (-t) m j (by dsimp [smBCoord]; omega),
        if_neg (by intro h; have := congrArg Fin.val h; dsimp [smBCoord, smWCoord] at this; omega)]
    · intro b; rw [smWeylBosMat_off_Phi g t b (by dsimp [smWCoord]; omega),
        smWeylBosMat_off_W g (-t) m j (by dsimp [smPhiCoord]; omega)]
  · intro i
    apply fin43_forall_block (r := c)
    · intro j; rw [smWeylBosMat_k_left, smWeylBosMat_B_left,
        if_neg (by intro h; have := congrArg Fin.val h; dsimp [smKCoord, smBCoord] at this; omega),
        if_neg (by intro h; have := congrArg Fin.val h; dsimp [smBCoord, smKCoord] at this; omega)]
    · intro a j; rw [smWeylBosMat_off_G g t a j (by dsimp [smBCoord]; omega), smWeylBosMat_B_left,
        if_neg (by intro h; have := congrArg Fin.val h; dsimp [smBCoord, smGCoord] at this; omega)]
    · intro m j; rw [smWeylBosMat_off_W g t m j (by dsimp [smBCoord]; omega), smWeylBosMat_B_left,
        if_neg (by intro h; have := congrArg Fin.val h; dsimp [smBCoord, smWCoord] at this; omega)]
    · intro j; simp [smWeylBosMat_B_left, eq_comm]
    · intro b; rw [smWeylBosMat_off_Phi g t b (by dsimp [smBCoord]; omega), smWeylBosMat_B_left,
        if_neg (by intro h; have := congrArg Fin.val h; dsimp [smBCoord, smPhiCoord] at this; omega)]
  · intro a
    apply fin43_forall_block (r := c)
    · intro i; rw [smWeylBosMat_k_left, smWeylBosMat_off_Phi g (-t) a (by dsimp [smKCoord]; omega),
        if_neg (by intro h; have := congrArg Fin.val h; dsimp [smKCoord, smPhiCoord] at this; omega)]
    · intro b l; rw [smWeylBosMat_off_G g t b l (by dsimp [smPhiCoord]; omega),
        smWeylBosMat_off_Phi g (-t) a (by dsimp [smGCoord]; omega)]
    · intro m l; rw [smWeylBosMat_off_W g t m l (by dsimp [smPhiCoord]; omega),
        smWeylBosMat_off_Phi g (-t) a (by dsimp [smWCoord]; omega)]
    · intro i; rw [smWeylBosMat_B_left, smWeylBosMat_off_Phi g (-t) a (by dsimp [smBCoord]; omega),
        if_neg (by intro h; have := congrArg Fin.val h; dsimp [smBCoord, smPhiCoord] at this; omega)]
    · intro b; rw [smWeylBosMat_Phi_Phi, smWeylBosMat_Phi_Phi]
      simpa [Matrix.transpose_apply] using congrFun (congrFun (smBosPhiBlock_transpose g t) a) b

theorem smWeylBosMat_add (g : Fin 12) (s t : ℝ) :
    smWeylBosMat g s * smWeylBosMat g t = smWeylBosMat g (s + t) := by
  ext r c
  rw [Matrix.mul_apply, fin43_sum_split]
  apply fin43_forall_block (r := r)
  · intro i
    have h1 : ∑ j : Fin 3, smWeylBosMat g s (smKCoord i) (smKCoord j) *
        smWeylBosMat g t (smKCoord j) c = smWeylBosMat g t (smKCoord i) c := by
      rw [Finset.sum_eq_single i]
      · simp [smWeylBosMat_k_left]
      · intro j _ hj; simp [smWeylBosMat_k_left, smKCoord_injective.eq_iff, Ne.symm hj]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hz : ∀ x : Fin 43, smKCoord i ≠ x → smWeylBosMat g s (smKCoord i) x = 0 := fun x hx => by
      simp [smWeylBosMat_k_left, hx]
    rw [h1]
    have hG0 : ∑ a : Fin 8, ∑ j : Fin 3, smWeylBosMat g s (smKCoord i) (smGCoord a j) *
        smWeylBosMat g t (smGCoord a j) c = 0 :=
      Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun j _ => by
        rw [hz _ (by intro h; have := congrArg Fin.val h; dsimp [smKCoord, smGCoord] at this; omega), zero_mul]
    have hW0 : ∑ m : Fin 3, ∑ j : Fin 3, smWeylBosMat g s (smKCoord i) (smWCoord m j) *
        smWeylBosMat g t (smWCoord m j) c = 0 :=
      Finset.sum_eq_zero fun m _ => Finset.sum_eq_zero fun j _ => by
        rw [hz _ (by intro h; have := congrArg Fin.val h; dsimp [smKCoord, smWCoord] at this; omega), zero_mul]
    have hB0 : ∑ j : Fin 3, smWeylBosMat g s (smKCoord i) (smBCoord j) *
        smWeylBosMat g t (smBCoord j) c = 0 :=
      Finset.sum_eq_zero fun j _ => by
        rw [hz _ (by intro h; have := congrArg Fin.val h; dsimp [smKCoord, smBCoord] at this; omega), zero_mul]
    have hP0 : ∑ a : Fin 4, smWeylBosMat g s (smKCoord i) (smPhiCoord a) *
        smWeylBosMat g t (smPhiCoord a) c = 0 :=
      Finset.sum_eq_zero fun a _ => by
        rw [hz _ (by intro h; have := congrArg Fin.val h; dsimp [smKCoord, smPhiCoord] at this; omega), zero_mul]
    rw [hG0, hW0, hB0, hP0]
    simp [smWeylBosMat_k_left]
  · intro a j
    have hk : ∑ i : Fin 3, smWeylBosMat g s (smGCoord a j) (smKCoord i) *
        smWeylBosMat g t (smKCoord i) c = 0 :=
      Finset.sum_eq_zero fun i _ => by rw [smWeylBosMat_off_G g s a j (by dsimp [smKCoord]; omega), zero_mul]
    have hW : ∑ m : Fin 3, ∑ l : Fin 3, smWeylBosMat g s (smGCoord a j) (smWCoord m l) *
        smWeylBosMat g t (smWCoord m l) c = 0 :=
      Finset.sum_eq_zero fun m _ => Finset.sum_eq_zero fun l _ => by
        rw [smWeylBosMat_off_G g s a j (by dsimp [smWCoord]; omega), zero_mul]
    have hB : ∑ i : Fin 3, smWeylBosMat g s (smGCoord a j) (smBCoord i) *
        smWeylBosMat g t (smBCoord i) c = 0 :=
      Finset.sum_eq_zero fun i _ => by rw [smWeylBosMat_off_G g s a j (by dsimp [smBCoord]; omega), zero_mul]
    have hP : ∑ b : Fin 4, smWeylBosMat g s (smGCoord a j) (smPhiCoord b) *
        smWeylBosMat g t (smPhiCoord b) c = 0 :=
      Finset.sum_eq_zero fun b _ => by rw [smWeylBosMat_off_G g s a j (by dsimp [smPhiCoord]; omega), zero_mul]
    rw [hk, hW, hB, hP]; simp only [zero_add, add_zero]
    apply fin43_forall_block (r := c)
    · intro i; rw [smWeylBosMat_off_G g (s + t) a j (by dsimp [smKCoord]; omega)]
      exact Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun l _ => by
        rw [smWeylBosMat_off_G g t b l (by dsimp [smKCoord]; omega), mul_zero]
    · intro d l'
      rw [smWeylBosMat_G_G]
      have hterm : ∀ b : Fin 8, (∑ l : Fin 3,
          smWeylBosMat g s (smGCoord a j) (smGCoord b l) *
            smWeylBosMat g t (smGCoord b l) (smGCoord d l')) =
          if j = l' then smBosColorBlock g s a b * smBosColorBlock g t b d else 0 := by
        intro b
        rw [Finset.sum_eq_single j]
        · simp [smWeylBosMat_G_G]
        · intro l _ hl; simp [smWeylBosMat_G_G, Ne.symm hl]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [Finset.sum_congr rfl fun b _ => hterm b]
      by_cases hjl : j = l'
      · simp only [hjl, if_true]
        simpa [Matrix.mul_apply] using congrFun (congrFun (smBosColorBlock_add g s t) a) d
      · simp [hjl]
    · intro m l'; rw [smWeylBosMat_off_G g (s + t) a j (by dsimp [smWCoord]; omega)]
      exact Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun l _ => by
        rw [smWeylBosMat_off_G g t b l (by dsimp [smWCoord]; omega), mul_zero]
    · intro i; rw [smWeylBosMat_off_G g (s + t) a j (by dsimp [smBCoord]; omega)]
      exact Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun l _ => by
        rw [smWeylBosMat_off_G g t b l (by dsimp [smBCoord]; omega), mul_zero]
    · intro b'; rw [smWeylBosMat_off_G g (s + t) a j (by dsimp [smPhiCoord]; omega)]
      exact Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun l _ => by
        rw [smWeylBosMat_off_G g t b l (by dsimp [smPhiCoord]; omega), mul_zero]
  · intro m j
    have hk : ∑ i : Fin 3, smWeylBosMat g s (smWCoord m j) (smKCoord i) *
        smWeylBosMat g t (smKCoord i) c = 0 :=
      Finset.sum_eq_zero fun i _ => by rw [smWeylBosMat_off_W g s m j (by dsimp [smKCoord]; omega), zero_mul]
    have hG : ∑ a : Fin 8, ∑ l : Fin 3, smWeylBosMat g s (smWCoord m j) (smGCoord a l) *
        smWeylBosMat g t (smGCoord a l) c = 0 :=
      Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun l _ => by
        rw [smWeylBosMat_off_W g s m j (by dsimp [smGCoord]; omega), zero_mul]
    have hB : ∑ i : Fin 3, smWeylBosMat g s (smWCoord m j) (smBCoord i) *
        smWeylBosMat g t (smBCoord i) c = 0 :=
      Finset.sum_eq_zero fun i _ => by rw [smWeylBosMat_off_W g s m j (by dsimp [smBCoord]; omega), zero_mul]
    have hP : ∑ b : Fin 4, smWeylBosMat g s (smWCoord m j) (smPhiCoord b) *
        smWeylBosMat g t (smPhiCoord b) c = 0 :=
      Finset.sum_eq_zero fun b _ => by rw [smWeylBosMat_off_W g s m j (by dsimp [smPhiCoord]; omega), zero_mul]
    rw [hk, hG, hB, hP]; simp only [zero_add, add_zero]
    apply fin43_forall_block (r := c)
    · intro i; rw [smWeylBosMat_off_W g (s + t) m j (by dsimp [smKCoord]; omega)]
      exact Finset.sum_eq_zero fun n _ => Finset.sum_eq_zero fun l _ => by
        rw [smWeylBosMat_off_W g t n l (by dsimp [smKCoord]; omega), mul_zero]
    · intro a l'; rw [smWeylBosMat_off_W g (s + t) m j (by dsimp [smGCoord]; omega)]
      exact Finset.sum_eq_zero fun n _ => Finset.sum_eq_zero fun l _ => by
        rw [smWeylBosMat_off_W g t n l (by dsimp [smGCoord]; omega), mul_zero]
    · intro p l'
      rw [smWeylBosMat_W_W]
      have hterm : ∀ n : Fin 3, (∑ l : Fin 3,
          smWeylBosMat g s (smWCoord m j) (smWCoord n l) *
            smWeylBosMat g t (smWCoord n l) (smWCoord p l')) =
          if j = l' then smBosWeakBlock g s m n * smBosWeakBlock g t n p else 0 := by
        intro n
        rw [Finset.sum_eq_single j]
        · simp [smWeylBosMat_W_W]
        · intro l _ hl; simp [smWeylBosMat_W_W, Ne.symm hl]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [Finset.sum_congr rfl fun n _ => hterm n]
      by_cases hjl : j = l'
      · simp only [hjl, if_true]
        simpa [Matrix.mul_apply] using congrFun (congrFun (smBosWeakBlock_add g s t) m) p
      · simp [hjl]
    · intro i; rw [smWeylBosMat_off_W g (s + t) m j (by dsimp [smBCoord]; omega)]
      exact Finset.sum_eq_zero fun n _ => Finset.sum_eq_zero fun l _ => by
        rw [smWeylBosMat_off_W g t n l (by dsimp [smBCoord]; omega), mul_zero]
    · intro b'; rw [smWeylBosMat_off_W g (s + t) m j (by dsimp [smPhiCoord]; omega)]
      exact Finset.sum_eq_zero fun n _ => Finset.sum_eq_zero fun l _ => by
        rw [smWeylBosMat_off_W g t n l (by dsimp [smPhiCoord]; omega), mul_zero]
  · intro i
    have h1 : ∑ j : Fin 3, smWeylBosMat g s (smBCoord i) (smBCoord j) *
        smWeylBosMat g t (smBCoord j) c = smWeylBosMat g t (smBCoord i) c := by
      rw [Finset.sum_eq_single i]
      · simp [smWeylBosMat_B_left]
      · intro j _ hj; simp [smWeylBosMat_B_left, smBCoord_injective.eq_iff, Ne.symm hj]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hz : ∀ x : Fin 43, smBCoord i ≠ x → smWeylBosMat g s (smBCoord i) x = 0 := fun x hx => by
      simp [smWeylBosMat_B_left, hx]
    rw [h1]
    have hK0 : ∑ j : Fin 3, smWeylBosMat g s (smBCoord i) (smKCoord j) *
        smWeylBosMat g t (smKCoord j) c = 0 :=
      Finset.sum_eq_zero fun j _ => by
        rw [hz _ (by intro h; have := congrArg Fin.val h; dsimp [smBCoord, smKCoord] at this; omega), zero_mul]
    have hG0 : ∑ a : Fin 8, ∑ j : Fin 3, smWeylBosMat g s (smBCoord i) (smGCoord a j) *
        smWeylBosMat g t (smGCoord a j) c = 0 :=
      Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun j _ => by
        rw [hz _ (by intro h; have := congrArg Fin.val h; dsimp [smBCoord, smGCoord] at this; omega), zero_mul]
    have hW0 : ∑ m : Fin 3, ∑ j : Fin 3, smWeylBosMat g s (smBCoord i) (smWCoord m j) *
        smWeylBosMat g t (smWCoord m j) c = 0 :=
      Finset.sum_eq_zero fun m _ => Finset.sum_eq_zero fun j _ => by
        rw [hz _ (by intro h; have := congrArg Fin.val h; dsimp [smBCoord, smWCoord] at this; omega), zero_mul]
    have hP0 : ∑ a : Fin 4, smWeylBosMat g s (smBCoord i) (smPhiCoord a) *
        smWeylBosMat g t (smPhiCoord a) c = 0 :=
      Finset.sum_eq_zero fun a _ => by
        rw [hz _ (by intro h; have := congrArg Fin.val h; dsimp [smBCoord, smPhiCoord] at this; omega), zero_mul]
    rw [hK0, hG0, hW0, hP0]
    simp [smWeylBosMat_B_left]
  · intro a
    have hk : ∑ i : Fin 3, smWeylBosMat g s (smPhiCoord a) (smKCoord i) *
        smWeylBosMat g t (smKCoord i) c = 0 :=
      Finset.sum_eq_zero fun i _ => by rw [smWeylBosMat_off_Phi g s a (by dsimp [smKCoord]; omega), zero_mul]
    have hG : ∑ d : Fin 8, ∑ l : Fin 3, smWeylBosMat g s (smPhiCoord a) (smGCoord d l) *
        smWeylBosMat g t (smGCoord d l) c = 0 :=
      Finset.sum_eq_zero fun d _ => Finset.sum_eq_zero fun l _ => by
        rw [smWeylBosMat_off_Phi g s a (by dsimp [smGCoord]; omega), zero_mul]
    have hW : ∑ m : Fin 3, ∑ l : Fin 3, smWeylBosMat g s (smPhiCoord a) (smWCoord m l) *
        smWeylBosMat g t (smWCoord m l) c = 0 :=
      Finset.sum_eq_zero fun m _ => Finset.sum_eq_zero fun l _ => by
        rw [smWeylBosMat_off_Phi g s a (by dsimp [smWCoord]; omega), zero_mul]
    have hB : ∑ i : Fin 3, smWeylBosMat g s (smPhiCoord a) (smBCoord i) *
        smWeylBosMat g t (smBCoord i) c = 0 :=
      Finset.sum_eq_zero fun i _ => by rw [smWeylBosMat_off_Phi g s a (by dsimp [smBCoord]; omega), zero_mul]
    rw [hk, hG, hW, hB]; simp only [zero_add, add_zero]
    apply fin43_forall_block (r := c)
    · intro i; rw [smWeylBosMat_off_Phi g (s + t) a (by dsimp [smKCoord]; omega)]
      exact Finset.sum_eq_zero fun b _ => by rw [smWeylBosMat_off_Phi g t b (by dsimp [smKCoord]; omega), mul_zero]
    · intro d l; rw [smWeylBosMat_off_Phi g (s + t) a (by dsimp [smGCoord]; omega)]
      exact Finset.sum_eq_zero fun b _ => by rw [smWeylBosMat_off_Phi g t b (by dsimp [smGCoord]; omega), mul_zero]
    · intro m l; rw [smWeylBosMat_off_Phi g (s + t) a (by dsimp [smWCoord]; omega)]
      exact Finset.sum_eq_zero fun b _ => by rw [smWeylBosMat_off_Phi g t b (by dsimp [smWCoord]; omega), mul_zero]
    · intro i; rw [smWeylBosMat_off_Phi g (s + t) a (by dsimp [smBCoord]; omega)]
      exact Finset.sum_eq_zero fun b _ => by rw [smWeylBosMat_off_Phi g t b (by dsimp [smBCoord]; omega), mul_zero]
    · intro b'
      rw [smWeylBosMat_Phi_Phi]
      simp only [smWeylBosMat_Phi_Phi]
      simpa [Matrix.mul_apply] using congrFun (congrFun (smBosPhiBlock_add g s t) a) b'

theorem smWeylBosMat_transpose_mul (g : Fin 12) (t : ℝ) :
    (smWeylBosMat g t)ᵀ * smWeylBosMat g t = 1 := by
  rw [smWeylBosMat_transpose, smWeylBosMat_add, neg_add_cancel, smWeylBosMat_zero]

theorem smWeylBosMat_mul_transpose (g : Fin 12) (t : ℝ) :
    smWeylBosMat g t * (smWeylBosMat g t)ᵀ = 1 := by
  rw [smWeylBosMat_transpose, smWeylBosMat_add, add_neg_cancel, smWeylBosMat_zero]

/-- **Unitary bosonic `SU(3)_C × SU(2)_L × U(1)_Y` rotation flow on `L²(ℝ³_k × ℝ⁴⁰_Q)`.** -/
def smWeylBosU (g : Fin 12) (t : ℝ) : L2d 43 ≃ₗᵢ[ℂ] L2d 43 where
  toFun := parityL2 (smWeylBosMat_transpose_mul g t)
  invFun := parityL2 (smWeylBosMat_transpose_mul g (-t))
  map_add' := (parityL2 (smWeylBosMat_transpose_mul g t)).map_add
  map_smul' := (parityL2 (smWeylBosMat_transpose_mul g t)).map_smul
  norm_map' := (parityL2 (smWeylBosMat_transpose_mul g t)).norm_map
  left_inv x := by
    have hcont : Continuous fun y : L2d 43 =>
        parityL2 (smWeylBosMat_transpose_mul g (-t))
          (parityL2 (smWeylBosMat_transpose_mul g t) y) :=
      (parityL2 _).continuous.comp (parityL2 _).continuous
    have hcore : Set.EqOn (fun y : L2d 43 =>
        parityL2 (smWeylBosMat_transpose_mul g (-t))
          (parityL2 (smWeylBosMat_transpose_mul g t) y)) id (polyGaussCore (d := 43)) := by
      intro y ⟨p, hp⟩; rw [← hp]
      change parityL2 _ (parityL2 _ (pgLp p)) = pgLp p
      rw [parityL2_pgLp, parityL2_pgLp, rotPoly_mul, smWeylBosMat_add, neg_add_cancel,
        smWeylBosMat_zero, rotPoly_one]
      rfl
    exact congrFun (Continuous.ext_on polyGaussCore_dense hcont continuous_id hcore) x
  right_inv x := by
    have hcont : Continuous fun y : L2d 43 =>
        parityL2 (smWeylBosMat_transpose_mul g t)
          (parityL2 (smWeylBosMat_transpose_mul g (-t)) y) :=
      (parityL2 _).continuous.comp (parityL2 _).continuous
    have hcore : Set.EqOn (fun y : L2d 43 =>
        parityL2 (smWeylBosMat_transpose_mul g t)
          (parityL2 (smWeylBosMat_transpose_mul g (-t)) y)) id (polyGaussCore (d := 43)) := by
      intro y ⟨p, hp⟩; rw [← hp]
      change parityL2 _ (parityL2 _ (pgLp p)) = pgLp p
      rw [parityL2_pgLp, parityL2_pgLp, rotPoly_mul, smWeylBosMat_add, add_neg_cancel,
        smWeylBosMat_zero, rotPoly_one]
      rfl
    exact congrFun (Continuous.ext_on polyGaussCore_dense hcont continuous_id hcore) x

theorem smWeylBosU_pgLp (g : Fin 12) (t : ℝ) (p : MvPolynomial (Fin 43) ℂ) :
    smWeylBosU g t (pgLp p) = pgLp (rotPoly (smWeylBosMat g t) p) :=
  parityL2_pgLp (smWeylBosMat_transpose_mul g t) p

theorem smWeylBosU_symm (g : Fin 12) (t : ℝ) : (smWeylBosU g t).symm = smWeylBosU g (-t) :=
  LinearIsometryEquiv.ext fun _ => rfl

/-- Action of `rotPoly (smWeylBosMat g t)` on each coordinate block. -/
theorem rotPoly_smKCoord (g : Fin 12) (t : ℝ) (i : Fin 3) :
    rotPoly (smWeylBosMat g t) (X (smKCoord i)) = X (smKCoord i) := by
  rw [rotPoly_X, fin43_sum_split]
  have h1 : ∑ j : Fin 3, C ((smWeylBosMat g t (smKCoord j) (smKCoord i) : ℝ) : ℂ) * X (smKCoord j) =
      X (smKCoord i) := by
    rw [Finset.sum_eq_single i]
    · simp [smWeylBosMat_k_left]
    · intro j _ hj; simp [smWeylBosMat_k_left, smKCoord_injective.eq_iff, hj]
    · intro h; exact absurd (Finset.mem_univ _) h
  have h2 : ∑ a : Fin 8, ∑ j : Fin 3,
      C ((smWeylBosMat g t (smGCoord a j) (smKCoord i) : ℝ) : ℂ) * X (smGCoord a j) = 0 :=
    Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun j _ => by
      rw [smWeylBosMat_off_G g t a j (by dsimp [smKCoord]; omega)]; simp
  have h3 : ∑ m : Fin 3, ∑ j : Fin 3,
      C ((smWeylBosMat g t (smWCoord m j) (smKCoord i) : ℝ) : ℂ) * X (smWCoord m j) = 0 :=
    Finset.sum_eq_zero fun m _ => Finset.sum_eq_zero fun j _ => by
      rw [smWeylBosMat_off_W g t m j (by dsimp [smKCoord]; omega)]; simp
  have h4 : ∑ j : Fin 3, C ((smWeylBosMat g t (smBCoord j) (smKCoord i) : ℝ) : ℂ) * X (smBCoord j) = 0 :=
    Finset.sum_eq_zero fun j _ => by
      have hne : smBCoord j ≠ smKCoord i := fun h => by
        have := congrArg Fin.val h; dsimp [smBCoord, smKCoord] at this; omega
      simp [smWeylBosMat_B_left, hne]
  have h5 : ∑ a : Fin 4, C ((smWeylBosMat g t (smPhiCoord a) (smKCoord i) : ℝ) : ℂ) * X (smPhiCoord a) = 0 :=
    Finset.sum_eq_zero fun a _ => by
      rw [smWeylBosMat_off_Phi g t a (by dsimp [smKCoord]; omega)]; simp
  rw [h1, h2, h3, h4, h5]; simp

theorem rotPoly_smBCoord (g : Fin 12) (t : ℝ) (i : Fin 3) :
    rotPoly (smWeylBosMat g t) (X (smBCoord i)) = X (smBCoord i) := by
  rw [rotPoly_X, fin43_sum_split]
  have h1 : ∑ j : Fin 3, C ((smWeylBosMat g t (smKCoord j) (smBCoord i) : ℝ) : ℂ) * X (smKCoord j) = 0 :=
    Finset.sum_eq_zero fun j _ => by
      have hne : smKCoord j ≠ smBCoord i := fun h => by
        have := congrArg Fin.val h; dsimp [smKCoord, smBCoord] at this; omega
      simp [smWeylBosMat_k_left, hne]
  have h2 : ∑ a : Fin 8, ∑ j : Fin 3,
      C ((smWeylBosMat g t (smGCoord a j) (smBCoord i) : ℝ) : ℂ) * X (smGCoord a j) = 0 :=
    Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun j _ => by
      rw [smWeylBosMat_off_G g t a j (by dsimp [smBCoord]; omega)]; simp
  have h3 : ∑ m : Fin 3, ∑ j : Fin 3,
      C ((smWeylBosMat g t (smWCoord m j) (smBCoord i) : ℝ) : ℂ) * X (smWCoord m j) = 0 :=
    Finset.sum_eq_zero fun m _ => Finset.sum_eq_zero fun j _ => by
      rw [smWeylBosMat_off_W g t m j (by dsimp [smBCoord]; omega)]; simp
  have h4 : ∑ j : Fin 3, C ((smWeylBosMat g t (smBCoord j) (smBCoord i) : ℝ) : ℂ) * X (smBCoord j) =
      X (smBCoord i) := by
    rw [Finset.sum_eq_single i]
    · simp [smWeylBosMat_B_left]
    · intro j _ hj; simp [smWeylBosMat_B_left, smBCoord_injective.eq_iff, hj]
    · intro h; exact absurd (Finset.mem_univ _) h
  have h5 : ∑ a : Fin 4, C ((smWeylBosMat g t (smPhiCoord a) (smBCoord i) : ℝ) : ℂ) * X (smPhiCoord a) = 0 :=
    Finset.sum_eq_zero fun a _ => by
      rw [smWeylBosMat_off_Phi g t a (by dsimp [smBCoord]; omega)]; simp
  rw [h1, h2, h3, h4, h5]; simp

theorem rotPoly_smGCoord (g : Fin 12) (t : ℝ) (a : Fin 8) (j : Fin 3) :
    rotPoly (smWeylBosMat g t) (X (smGCoord a j)) =
      ∑ b : Fin 8, C ((smBosColorBlock g t b a : ℝ) : ℂ) * X (smGCoord b j) := by
  rw [rotPoly_X, fin43_sum_split]
  have h1 : ∑ i : Fin 3, C ((smWeylBosMat g t (smKCoord i) (smGCoord a j) : ℝ) : ℂ) * X (smKCoord i) = 0 :=
    Finset.sum_eq_zero fun i _ => by
      have hne : smKCoord i ≠ smGCoord a j := fun h => by
        have := congrArg Fin.val h; dsimp [smKCoord, smGCoord] at this; omega
      simp [smWeylBosMat_k_left, hne]
  have h3 : ∑ m : Fin 3, ∑ l : Fin 3,
      C ((smWeylBosMat g t (smWCoord m l) (smGCoord a j) : ℝ) : ℂ) * X (smWCoord m l) = 0 :=
    Finset.sum_eq_zero fun m _ => Finset.sum_eq_zero fun l _ => by
      rw [smWeylBosMat_off_W g t m l (by dsimp [smGCoord]; omega)]; simp
  have h4 : ∑ i : Fin 3, C ((smWeylBosMat g t (smBCoord i) (smGCoord a j) : ℝ) : ℂ) * X (smBCoord i) = 0 :=
    Finset.sum_eq_zero fun i _ => by
      have hne : smBCoord i ≠ smGCoord a j := fun h => by
        have := congrArg Fin.val h; dsimp [smBCoord, smGCoord] at this; omega
      simp [smWeylBosMat_B_left, hne]
  have h5 : ∑ b : Fin 4, C ((smWeylBosMat g t (smPhiCoord b) (smGCoord a j) : ℝ) : ℂ) * X (smPhiCoord b) = 0 :=
    Finset.sum_eq_zero fun b _ => by
      rw [smWeylBosMat_off_Phi g t b (by dsimp [smGCoord]; omega)]; simp
  rw [h1, h3, h4, h5]; simp only [zero_add, add_zero]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_eq_single j]
  · simp [smWeylBosMat_G_G]
  · intro l _ hl; simp [smWeylBosMat_G_G, hl]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem rotPoly_smWCoord (g : Fin 12) (t : ℝ) (m : Fin 3) (j : Fin 3) :
    rotPoly (smWeylBosMat g t) (X (smWCoord m j)) =
      ∑ n : Fin 3, C ((smBosWeakBlock g t n m : ℝ) : ℂ) * X (smWCoord n j) := by
  rw [rotPoly_X, fin43_sum_split]
  have h1 : ∑ i : Fin 3, C ((smWeylBosMat g t (smKCoord i) (smWCoord m j) : ℝ) : ℂ) * X (smKCoord i) = 0 :=
    Finset.sum_eq_zero fun i _ => by
      have hne : smKCoord i ≠ smWCoord m j := fun h => by
        have := congrArg Fin.val h; dsimp [smKCoord, smWCoord] at this; omega
      simp [smWeylBosMat_k_left, hne]
  have h2 : ∑ a : Fin 8, ∑ l : Fin 3,
      C ((smWeylBosMat g t (smGCoord a l) (smWCoord m j) : ℝ) : ℂ) * X (smGCoord a l) = 0 :=
    Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun l _ => by
      rw [smWeylBosMat_off_G g t a l (by dsimp [smWCoord]; omega)]; simp
  have h4 : ∑ i : Fin 3, C ((smWeylBosMat g t (smBCoord i) (smWCoord m j) : ℝ) : ℂ) * X (smBCoord i) = 0 :=
    Finset.sum_eq_zero fun i _ => by
      have hne : smBCoord i ≠ smWCoord m j := fun h => by
        have := congrArg Fin.val h; dsimp [smBCoord, smWCoord] at this; omega
      simp [smWeylBosMat_B_left, hne]
  have h5 : ∑ b : Fin 4, C ((smWeylBosMat g t (smPhiCoord b) (smWCoord m j) : ℝ) : ℂ) * X (smPhiCoord b) = 0 :=
    Finset.sum_eq_zero fun b _ => by
      rw [smWeylBosMat_off_Phi g t b (by dsimp [smWCoord]; omega)]; simp
  rw [h1, h2, h4, h5]; simp only [zero_add, add_zero]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [Finset.sum_eq_single j]
  · simp [smWeylBosMat_W_W]
  · intro l _ hl; simp [smWeylBosMat_W_W, hl]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem rotPoly_smPhiCoord (g : Fin 12) (t : ℝ) (a : Fin 4) :
    rotPoly (smWeylBosMat g t) (X (smPhiCoord a)) =
      ∑ b : Fin 4, C ((smBosPhiBlock g t b a : ℝ) : ℂ) * X (smPhiCoord b) := by
  rw [rotPoly_X, fin43_sum_split]
  have h1 : ∑ i : Fin 3, C ((smWeylBosMat g t (smKCoord i) (smPhiCoord a) : ℝ) : ℂ) * X (smKCoord i) = 0 :=
    Finset.sum_eq_zero fun i _ => by
      have hne : smKCoord i ≠ smPhiCoord a := fun h => by
        have := congrArg Fin.val h; dsimp [smKCoord, smPhiCoord] at this; omega
      simp [smWeylBosMat_k_left, hne]
  have h2 : ∑ d : Fin 8, ∑ l : Fin 3,
      C ((smWeylBosMat g t (smGCoord d l) (smPhiCoord a) : ℝ) : ℂ) * X (smGCoord d l) = 0 :=
    Finset.sum_eq_zero fun d _ => Finset.sum_eq_zero fun l _ => by
      rw [smWeylBosMat_off_G g t d l (by dsimp [smPhiCoord]; omega)]; simp
  have h3 : ∑ m : Fin 3, ∑ l : Fin 3,
      C ((smWeylBosMat g t (smWCoord m l) (smPhiCoord a) : ℝ) : ℂ) * X (smWCoord m l) = 0 :=
    Finset.sum_eq_zero fun m _ => Finset.sum_eq_zero fun l _ => by
      rw [smWeylBosMat_off_W g t m l (by dsimp [smPhiCoord]; omega)]; simp
  have h4 : ∑ i : Fin 3, C ((smWeylBosMat g t (smBCoord i) (smPhiCoord a) : ℝ) : ℂ) * X (smBCoord i) = 0 :=
    Finset.sum_eq_zero fun i _ => by
      have hne : smBCoord i ≠ smPhiCoord a := fun h => by
        have := congrArg Fin.val h; dsimp [smBCoord, smPhiCoord] at this; omega
      simp [smWeylBosMat_B_left, hne]
  rw [h1, h2, h3, h4]; simp only [zero_add, add_zero, smWeylBosMat_Phi_Phi]

/-- Helper: sum of squares of an orthogonally transformed family of polynomials is invariant. -/
private theorem sum_sq_orth_inv {ι : Type*} [Fintype ι] [DecidableEq ι]
    (O : Matrix ι ι ℝ) (hOO : Oᵀ * O = 1) (f : ι → MvPolynomial (Fin 43) ℂ) :
    ∑ a : ι, (∑ b : ι, C ((O b a : ℝ) : ℂ) * f b) ^ 2 = ∑ b : ι, f b ^ 2 := by
  calc ∑ a : ι, (∑ b : ι, C ((O b a : ℝ) : ℂ) * f b) ^ 2
      = ∑ a : ι, ∑ b : ι, ∑ c : ι, C ((O b a * O c a : ℝ) : ℂ) * (f b * f c) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [sq, Finset.sum_mul]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [Complex.ofReal_mul, map_mul]; ring
    _ = ∑ b : ι, ∑ c : ι, (∑ a : ι, C ((O b a * O c a : ℝ) : ℂ)) * (f b * f c) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun c _ => (Finset.sum_mul _ _ _).symm
    _ = ∑ b : ι, f b ^ 2 := by
          have hOO' : O * Oᵀ = 1 := mul_eq_one_comm.mp hOO
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.sum_eq_single b]
          · have h1 := congrFun (congrFun hOO' b) b
            have hsum : ∑ a : ι, O b a * O b a = 1 := by
              simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using h1
            have hc : (∑ a : ι, C ((O b a * O b a : ℝ) : ℂ) : MvPolynomial (Fin 43) ℂ) = 1 := by
              rw [← map_sum, ← Complex.ofReal_sum, hsum]; simp
            rw [hc, one_mul, sq]
          · intro c _ hcb
            have h1 := congrFun (congrFun hOO' b) c
            have hsum : ∑ a : ι, O b a * O c a = 0 := by
              simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, Ne.symm hcb] using h1
            have hc : (∑ a : ι, C ((O b a * O c a : ℝ) : ℂ) : MvPolynomial (Fin 43) ℂ) = 0 := by
              rw [← map_sum, ← Complex.ofReal_sum, hsum]; simp
            rw [hc, zero_mul]
          · intro h; exact absurd (Finset.mem_univ _) h

private theorem smBosColorBlock_orth (g : Fin 12) (t : ℝ) :
    (smBosColorBlock g t)ᵀ * smBosColorBlock g t = 1 := by
  rw [smBosColorBlock_transpose, smBosColorBlock_add, neg_add_cancel, smBosColorBlock_zero]

private theorem smBosWeakBlock_orth (g : Fin 12) (t : ℝ) :
    (smBosWeakBlock g t)ᵀ * smBosWeakBlock g t = 1 := by
  rw [smBosWeakBlock_transpose, smBosWeakBlock_add, neg_add_cancel, smBosWeakBlock_zero]

private theorem smBosPhiBlock_orth (g : Fin 12) (t : ℝ) :
    (smBosPhiBlock g t)ᵀ * smBosPhiBlock g t = 1 := by
  rw [smBosPhiBlock_transpose, smBosPhiBlock_add, neg_add_cancel, smBosPhiBlock_zero]

/-- **Structure-constant covariance for `smBosColorBlock` / `smBosWeakBlock`:**
`∑_{b,c} f_{abc} O_{b' b} O_{c' c} = ∑_d O_{d a} f_{d b' c'}`. -/
private theorem block_ad_cov {Nc : ℕ} (G : GaugeAlgebra Nc) (O : Matrix (Fin Nc) (Fin Nc) ℝ)
    (hOO : Oᵀ * O = 1)
    (hpres : ∀ a' b' c',
      ∑ a, ∑ b, ∑ c, G.f a b c * O a' a * O b' b * O c' c = G.f a' b' c')
    (a : Fin Nc) (b' c' : Fin Nc) :
    ∑ b, ∑ c, G.f a b c * O b' b * O c' c = ∑ a', O a' a * G.f a' b' c' := by
  calc ∑ b, ∑ c, G.f a b c * O b' b * O c' c
      = ∑ d, (∑ a', O a' a * O a' d) * (∑ b, ∑ c, G.f d b c * O b' b * O c' c) := by
          symm
          rw [Finset.sum_eq_single a]
          · have h1 := congrFun (congrFun hOO a) a
            have hs : ∑ a', O a' a * O a' a = 1 := by
              simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using h1
            rw [hs, one_mul]
          · intro d _ hda
            have h1 := congrFun (congrFun hOO a) d
            have hs : ∑ a', O a' a * O a' d = 0 := by
              simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, Ne.symm hda] using h1
            rw [hs, zero_mul]
          · intro h; exact absurd (Finset.mem_univ _) h
    _ = ∑ a', O a' a * (∑ d, ∑ b, ∑ c, G.f d b c * O a' d * O b' b * O c' c) := by
          simp_rw [Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a' _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun d _ => ?_
          simp_rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => by ring
    _ = ∑ a', O a' a * G.f a' b' c' :=
          Finset.sum_congr rfl fun a' _ => by rw [hpres]

private theorem smBosColorBlock_preserves_f (g : Fin 12) (t : ℝ) (a' b' c' : Fin 8) :
    ∑ a, ∑ b, ∑ c, su3Fabc a b c *
      smBosColorBlock g t a' a * smBosColorBlock g t b' b * smBosColorBlock g t c' c =
      su3Fabc a' b' c' := by
  unfold smBosColorBlock
  split_ifs with hg
  · exact adFlow_preserves_f su3GaugeAlgebra ⟨g.val, hg⟩ t a' b' c'
  · simp [Matrix.one_apply]

private theorem smBosWeakBlock_preserves_f (g : Fin 12) (t : ℝ) (a' b' c' : Fin 3) :
    ∑ a, ∑ b, ∑ c, su2Struct a b c *
      smBosWeakBlock g t a' a * smBosWeakBlock g t b' b * smBosWeakBlock g t c' c =
      su2Struct a' b' c' := by
  unfold smBosWeakBlock
  split_ifs with hg
  · exact adFlow_preserves_f su2GaugeAlgebra ⟨g.val - 8, by omega⟩ t a' b' c'
  · simp [Matrix.one_apply]

private theorem rotPoly_smGCross_sum_sq (g : Fin 12) (t : ℝ) (i : Fin 3) :
    ∑ a : Fin 8, (rotPoly (smWeylBosMat g t) (smGCross a i)) ^ 2 =
      ∑ a : Fin 8, (smGCross a i) ^ 2 := by
  have htr : ∀ a : Fin 8, rotPoly (smWeylBosMat g t) (smGCross a i) =
      ∑ b : Fin 8, C ((smBosColorBlock g t b a : ℝ) : ℂ) * smGCross b i := by
    intro a; unfold smGCross
    simp only [map_sum, map_smul, map_mul, rotPoly_C, rotPoly_smKCoord, rotPoly_smGCoord,
      MvPolynomial.smul_eq_C_mul]
    calc ∑ j : Fin 3, ∑ l : Fin 3, C ((levi i j l : ℝ) : ℂ) *
            (X (smKCoord j) * ∑ b : Fin 8, C ((smBosColorBlock g t b a : ℝ) : ℂ) * X (smGCoord b l))
        = ∑ j : Fin 3, ∑ l : Fin 3, ∑ b : Fin 8,
            C ((smBosColorBlock g t b a : ℝ) : ℂ) *
              (C ((levi i j l : ℝ) : ℂ) * (X (smKCoord j) * X (smGCoord b l))) := by
            refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum]
            exact Finset.sum_congr rfl fun b _ => by ring
      _ = ∑ j : Fin 3, ∑ b : Fin 8, ∑ l : Fin 3,
            C ((smBosColorBlock g t b a : ℝ) : ℂ) *
              (C ((levi i j l : ℝ) : ℂ) * (X (smKCoord j) * X (smGCoord b l))) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ b : Fin 8, ∑ j : Fin 3, ∑ l : Fin 3,
            C ((smBosColorBlock g t b a : ℝ) : ℂ) *
              (C ((levi i j l : ℝ) : ℂ) * (X (smKCoord j) * X (smGCoord b l))) :=
            Finset.sum_comm
      _ = ∑ b : Fin 8, C ((smBosColorBlock g t b a : ℝ) : ℂ) *
            ∑ j : Fin 3, ∑ l : Fin 3,
              C ((levi i j l : ℝ) : ℂ) * (X (smKCoord j) * X (smGCoord b l)) := by
            refine Finset.sum_congr rfl fun b _ => ?_
            simp_rw [← Finset.mul_sum]
  simp_rw [htr]
  exact sum_sq_orth_inv (smBosColorBlock g t) (smBosColorBlock_orth g t) (fun b => smGCross b i)

private theorem rotPoly_smWCross_sum_sq (g : Fin 12) (t : ℝ) (i : Fin 3) :
    ∑ m : Fin 3, (rotPoly (smWeylBosMat g t) (smWCross m i)) ^ 2 =
      ∑ m : Fin 3, (smWCross m i) ^ 2 := by
  have htr : ∀ m : Fin 3, rotPoly (smWeylBosMat g t) (smWCross m i) =
      ∑ n : Fin 3, C ((smBosWeakBlock g t n m : ℝ) : ℂ) * smWCross n i := by
    intro m; unfold smWCross
    simp only [map_sum, map_smul, map_mul, rotPoly_C, rotPoly_smKCoord, rotPoly_smWCoord,
      MvPolynomial.smul_eq_C_mul]
    calc ∑ j : Fin 3, ∑ l : Fin 3, C ((levi i j l : ℝ) : ℂ) *
            (X (smKCoord j) * ∑ n : Fin 3, C ((smBosWeakBlock g t n m : ℝ) : ℂ) * X (smWCoord n l))
        = ∑ j : Fin 3, ∑ l : Fin 3, ∑ n : Fin 3,
            C ((smBosWeakBlock g t n m : ℝ) : ℂ) *
              (C ((levi i j l : ℝ) : ℂ) * (X (smKCoord j) * X (smWCoord n l))) := by
            refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum]
            exact Finset.sum_congr rfl fun n _ => by ring
      _ = ∑ j : Fin 3, ∑ n : Fin 3, ∑ l : Fin 3,
            C ((smBosWeakBlock g t n m : ℝ) : ℂ) *
              (C ((levi i j l : ℝ) : ℂ) * (X (smKCoord j) * X (smWCoord n l))) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ n : Fin 3, ∑ j : Fin 3, ∑ l : Fin 3,
            C ((smBosWeakBlock g t n m : ℝ) : ℂ) *
              (C ((levi i j l : ℝ) : ℂ) * (X (smKCoord j) * X (smWCoord n l))) :=
            Finset.sum_comm
      _ = ∑ n : Fin 3, C ((smBosWeakBlock g t n m : ℝ) : ℂ) *
            ∑ j : Fin 3, ∑ l : Fin 3,
              C ((levi i j l : ℝ) : ℂ) * (X (smKCoord j) * X (smWCoord n l)) := by
            refine Finset.sum_congr rfl fun n _ => ?_
            simp_rw [← Finset.mul_sum]
  simp_rw [htr]
  exact sum_sq_orth_inv (smBosWeakBlock g t) (smBosWeakBlock_orth g t) (fun n => smWCross n i)

private theorem rotPoly_smBCross_eq (g : Fin 12) (t : ℝ) (i : Fin 3) :
    rotPoly (smWeylBosMat g t) (smBCross i) = smBCross i := by
  unfold smBCross
  simp only [map_sum, map_smul, map_mul, rotPoly_smKCoord, rotPoly_smBCoord]

private theorem rotPoly_smHiggsGrad_sum_sq (g : Fin 12) (t : ℝ) (i : Fin 3) :
    ∑ a : Fin 4, (rotPoly (smWeylBosMat g t) (smHiggsGrad a i)) ^ 2 =
      ∑ a : Fin 4, (smHiggsGrad a i) ^ 2 := by
  have htr : ∀ a : Fin 4, rotPoly (smWeylBosMat g t) (smHiggsGrad a i) =
      ∑ b : Fin 4, C ((smBosPhiBlock g t b a : ℝ) : ℂ) * smHiggsGrad b i := by
    intro a; unfold smHiggsGrad
    simp only [map_mul, rotPoly_smKCoord, rotPoly_smPhiCoord, Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by ring
  simp_rw [htr]
  exact sum_sq_orth_inv (smBosPhiBlock g t) (smBosPhiBlock_orth g t) (fun b => smHiggsGrad b i)

private theorem rotPoly_smGComm_sum_sq (P : SmParams) (hP : IsPhysicalGaugeParams P)
    (g : Fin 12) (t : ℝ) (i : Fin 3) :
    ∑ a : Fin 8, (rotPoly (smWeylBosMat g t) (smGComm P a i)) ^ 2 =
      ∑ a : Fin 8, (smGComm P a i) ^ 2 := by
  have htr : ∀ a : Fin 8, rotPoly (smWeylBosMat g t) (smGComm P a i) =
      ∑ a' : Fin 8, C ((smBosColorBlock g t a' a : ℝ) : ℂ) * smGComm P a' i := by
    intro a; unfold smGComm; rw [hP.fabc_eq]
    simp only [map_sum, map_smul, map_mul, rotPoly_C, rotPoly_smGCoord, MvPolynomial.smul_eq_C_mul]
    have hterm : ∀ j l : Fin 3,
        (∑ b : Fin 8, ∑ c : Fin 8, C ((su3Fabc a b c : ℝ) : ℂ) *
          ((∑ b' : Fin 8, C ((smBosColorBlock g t b' b : ℝ) : ℂ) * X (smGCoord b' j)) *
            (∑ c' : Fin 8, C ((smBosColorBlock g t c' c : ℝ) : ℂ) * X (smGCoord c' l)))) =
        ∑ a' : Fin 8, C ((smBosColorBlock g t a' a : ℝ) : ℂ) *
          ∑ b' : Fin 8, ∑ c' : Fin 8, C ((su3Fabc a' b' c' : ℝ) : ℂ) *
            (X (smGCoord b' j) * X (smGCoord c' l)) := by
      intro j l
      calc ∑ b : Fin 8, ∑ c : Fin 8, C ((su3Fabc a b c : ℝ) : ℂ) *
              ((∑ b' : Fin 8, C ((smBosColorBlock g t b' b : ℝ) : ℂ) * X (smGCoord b' j)) *
                (∑ c' : Fin 8, C ((smBosColorBlock g t c' c : ℝ) : ℂ) * X (smGCoord c' l)))
          = ∑ b : Fin 8, ∑ c : Fin 8, ∑ b' : Fin 8, ∑ c' : Fin 8,
              C ((su3Fabc a b c * smBosColorBlock g t b' b *
                smBosColorBlock g t c' c : ℝ) : ℂ) * (X (smGCoord b' j) * X (smGCoord c' l)) := by
              refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
              simp_rw [Finset.sum_mul, Finset.mul_sum]
              refine Finset.sum_congr rfl fun b' _ => Finset.sum_congr rfl fun c' _ => ?_
              simp only [Complex.ofReal_mul, map_mul]; ring
        _ = ∑ b' : Fin 8, ∑ c' : Fin 8,
              C (((∑ b : Fin 8, ∑ c : Fin 8, su3Fabc a b c *
                smBosColorBlock g t b' b * smBosColorBlock g t c' c : ℝ) : ℂ)) *
                (X (smGCoord b' j) * X (smGCoord c' l)) := by
              simp_rw [show ∀ b,
                (∑ c : Fin 8, ∑ b' : Fin 8, ∑ c' : Fin 8,
                  C ((su3Fabc a b c * smBosColorBlock g t b' b *
                    smBosColorBlock g t c' c : ℝ) : ℂ) * (X (smGCoord b' j) * X (smGCoord c' l))) =
                ∑ b' : Fin 8, ∑ c : Fin 8, ∑ c' : Fin 8,
                  C ((su3Fabc a b c * smBosColorBlock g t b' b *
                    smBosColorBlock g t c' c : ℝ) : ℂ) * (X (smGCoord b' j) * X (smGCoord c' l))
                from fun _ => Finset.sum_comm]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun b' _ => ?_
              simp_rw [show ∀ b,
                (∑ c : Fin 8, ∑ c' : Fin 8,
                  C ((su3Fabc a b c * smBosColorBlock g t b' b *
                    smBosColorBlock g t c' c : ℝ) : ℂ) * (X (smGCoord b' j) * X (smGCoord c' l))) =
                ∑ c' : Fin 8, ∑ c : Fin 8,
                  C ((su3Fabc a b c * smBosColorBlock g t b' b *
                    smBosColorBlock g t c' c : ℝ) : ℂ) * (X (smGCoord b' j) * X (smGCoord c' l))
                from fun _ => Finset.sum_comm]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun c' _ => ?_
              simp_rw [Complex.ofReal_sum, map_sum, Finset.sum_mul]
        _ = ∑ b' : Fin 8, ∑ c' : Fin 8,
              (∑ a' : Fin 8, C ((smBosColorBlock g t a' a : ℝ) : ℂ) *
                C ((su3Fabc a' b' c' : ℝ) : ℂ)) * (X (smGCoord b' j) * X (smGCoord c' l)) := by
              refine Finset.sum_congr rfl fun b' _ => Finset.sum_congr rfl fun c' _ => ?_
              have hcov := block_ad_cov su3GaugeAlgebra (smBosColorBlock g t)
                (smBosColorBlock_orth g t) (smBosColorBlock_preserves_f g t) a b' c'
              change (∑ b, ∑ c, su3Fabc a b c * smBosColorBlock g t b' b * smBosColorBlock g t c' c) =
                ∑ a', smBosColorBlock g t a' a * su3Fabc a' b' c' at hcov
              rw [hcov]
              congr 1; simp_rw [Complex.ofReal_sum, map_sum, Complex.ofReal_mul, map_mul]
        _ = ∑ a' : Fin 8, C ((smBosColorBlock g t a' a : ℝ) : ℂ) *
              ∑ b' : Fin 8, ∑ c' : Fin 8, C ((su3Fabc a' b' c' : ℝ) : ℂ) *
                (X (smGCoord b' j) * X (smGCoord c' l)) := by
              simp_rw [Finset.sum_mul]
              trans ∑ b' : Fin 8, ∑ a' : Fin 8, ∑ c' : Fin 8,
                  C ((smBosColorBlock g t a' a : ℝ) : ℂ) * C ((su3Fabc a' b' c' : ℝ) : ℂ) *
                    (X (smGCoord b' j) * X (smGCoord c' l))
              · exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
              · rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun a' _ => ?_
                simp_rw [Finset.mul_sum]
                exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    have hpull :
        (∑ j : Fin 3, ∑ l : Fin 3, C ((levi i j l : ℝ) : ℂ) *
          ∑ b : Fin 8, ∑ c : Fin 8, C ((su3Fabc a b c : ℝ) : ℂ) *
            ((∑ b' : Fin 8, C ((smBosColorBlock g t b' b : ℝ) : ℂ) * X (smGCoord b' j)) *
              (∑ c' : Fin 8, C ((smBosColorBlock g t c' c : ℝ) : ℂ) * X (smGCoord c' l)))) =
        ∑ a' : Fin 8, C ((smBosColorBlock g t a' a : ℝ) : ℂ) *
          ∑ j : Fin 3, ∑ l : Fin 3, C ((levi i j l : ℝ) : ℂ) *
            ∑ b' : Fin 8, ∑ c' : Fin 8, C ((su3Fabc a' b' c' : ℝ) : ℂ) *
              (X (smGCoord b' j) * X (smGCoord c' l)) := by
      simp_rw [hterm]
      trans ∑ j : Fin 3, ∑ a' : Fin 8, ∑ l : Fin 3,
          C ((smBosColorBlock g t a' a : ℝ) : ℂ) *
            (C ((levi i j l : ℝ) : ℂ) * ∑ b' : Fin 8, ∑ c' : Fin 8,
              C ((su3Fabc a' b' c' : ℝ) : ℂ) * (X (smGCoord b' j) * X (smGCoord c' l)))
      · refine Finset.sum_congr rfl fun j _ => ?_
        trans ∑ l : Fin 3, ∑ a' : Fin 8,
            C ((smBosColorBlock g t a' a : ℝ) : ℂ) *
              (C ((levi i j l : ℝ) : ℂ) * ∑ b' : Fin 8, ∑ c' : Fin 8,
                C ((su3Fabc a' b' c' : ℝ) : ℂ) * (X (smGCoord b' j) * X (smGCoord c' l)))
        · refine Finset.sum_congr rfl fun l _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun a' _ => by ring
        · exact Finset.sum_comm
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a' _ => ?_
        simp_rw [Finset.mul_sum]
    rw [hpull, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a' _ => by ring
  simp_rw [htr]
  exact sum_sq_orth_inv (smBosColorBlock g t) (smBosColorBlock_orth g t) (fun b => smGComm P b i)

private theorem rotPoly_smWComm_sum_sq (P : SmParams) (hP : IsPhysicalGaugeParams P)
    (g : Fin 12) (t : ℝ) (i : Fin 3) :
    ∑ m : Fin 3, (rotPoly (smWeylBosMat g t) (smWComm P m i)) ^ 2 =
      ∑ m : Fin 3, (smWComm P m i) ^ 2 := by
  have htr : ∀ m : Fin 3, rotPoly (smWeylBosMat g t) (smWComm P m i) =
      ∑ m' : Fin 3, C ((smBosWeakBlock g t m' m : ℝ) : ℂ) * smWComm P m' i := by
    intro m; unfold smWComm; rw [hP.eabc_eq]
    simp only [map_sum, map_smul, map_mul, rotPoly_C, rotPoly_smWCoord, MvPolynomial.smul_eq_C_mul]
    have hterm : ∀ j l : Fin 3,
        (∑ b : Fin 3, ∑ c : Fin 3, C ((su2Struct m b c : ℝ) : ℂ) *
          ((∑ b' : Fin 3, C ((smBosWeakBlock g t b' b : ℝ) : ℂ) * X (smWCoord b' j)) *
            (∑ c' : Fin 3, C ((smBosWeakBlock g t c' c : ℝ) : ℂ) * X (smWCoord c' l)))) =
        ∑ m' : Fin 3, C ((smBosWeakBlock g t m' m : ℝ) : ℂ) *
          ∑ b' : Fin 3, ∑ c' : Fin 3, C ((su2Struct m' b' c' : ℝ) : ℂ) *
            (X (smWCoord b' j) * X (smWCoord c' l)) := by
      intro j l
      calc ∑ b : Fin 3, ∑ c : Fin 3, C ((su2Struct m b c : ℝ) : ℂ) *
              ((∑ b' : Fin 3, C ((smBosWeakBlock g t b' b : ℝ) : ℂ) * X (smWCoord b' j)) *
                (∑ c' : Fin 3, C ((smBosWeakBlock g t c' c : ℝ) : ℂ) * X (smWCoord c' l)))
          = ∑ b : Fin 3, ∑ c : Fin 3, ∑ b' : Fin 3, ∑ c' : Fin 3,
              C ((su2Struct m b c * smBosWeakBlock g t b' b *
                smBosWeakBlock g t c' c : ℝ) : ℂ) * (X (smWCoord b' j) * X (smWCoord c' l)) := by
              refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
              simp_rw [Finset.sum_mul, Finset.mul_sum]
              refine Finset.sum_congr rfl fun b' _ => Finset.sum_congr rfl fun c' _ => ?_
              simp only [Complex.ofReal_mul, map_mul]; ring
        _ = ∑ b' : Fin 3, ∑ c' : Fin 3,
              C (((∑ b : Fin 3, ∑ c : Fin 3, su2Struct m b c *
                smBosWeakBlock g t b' b * smBosWeakBlock g t c' c : ℝ) : ℂ)) *
                (X (smWCoord b' j) * X (smWCoord c' l)) := by
              simp_rw [show ∀ b,
                (∑ c : Fin 3, ∑ b' : Fin 3, ∑ c' : Fin 3,
                  C ((su2Struct m b c * smBosWeakBlock g t b' b *
                    smBosWeakBlock g t c' c : ℝ) : ℂ) * (X (smWCoord b' j) * X (smWCoord c' l))) =
                ∑ b' : Fin 3, ∑ c : Fin 3, ∑ c' : Fin 3,
                  C ((su2Struct m b c * smBosWeakBlock g t b' b *
                    smBosWeakBlock g t c' c : ℝ) : ℂ) * (X (smWCoord b' j) * X (smWCoord c' l))
                from fun _ => Finset.sum_comm]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun b' _ => ?_
              simp_rw [show ∀ b,
                (∑ c : Fin 3, ∑ c' : Fin 3,
                  C ((su2Struct m b c * smBosWeakBlock g t b' b *
                    smBosWeakBlock g t c' c : ℝ) : ℂ) * (X (smWCoord b' j) * X (smWCoord c' l))) =
                ∑ c' : Fin 3, ∑ c : Fin 3,
                  C ((su2Struct m b c * smBosWeakBlock g t b' b *
                    smBosWeakBlock g t c' c : ℝ) : ℂ) * (X (smWCoord b' j) * X (smWCoord c' l))
                from fun _ => Finset.sum_comm]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun c' _ => ?_
              simp_rw [Complex.ofReal_sum, map_sum, Finset.sum_mul]
        _ = ∑ b' : Fin 3, ∑ c' : Fin 3,
              (∑ m' : Fin 3, C ((smBosWeakBlock g t m' m : ℝ) : ℂ) *
                C ((su2Struct m' b' c' : ℝ) : ℂ)) * (X (smWCoord b' j) * X (smWCoord c' l)) := by
              refine Finset.sum_congr rfl fun b' _ => Finset.sum_congr rfl fun c' _ => ?_
              have hcov := block_ad_cov su2GaugeAlgebra (smBosWeakBlock g t)
                (smBosWeakBlock_orth g t) (smBosWeakBlock_preserves_f g t) m b' c'
              change (∑ b, ∑ c, su2Struct m b c * smBosWeakBlock g t b' b * smBosWeakBlock g t c' c) =
                ∑ m', smBosWeakBlock g t m' m * su2Struct m' b' c' at hcov
              rw [hcov]
              congr 1; simp_rw [Complex.ofReal_sum, map_sum, Complex.ofReal_mul, map_mul]
        _ = ∑ m' : Fin 3, C ((smBosWeakBlock g t m' m : ℝ) : ℂ) *
              ∑ b' : Fin 3, ∑ c' : Fin 3, C ((su2Struct m' b' c' : ℝ) : ℂ) *
                (X (smWCoord b' j) * X (smWCoord c' l)) := by
              simp_rw [Finset.sum_mul]
              trans ∑ b' : Fin 3, ∑ m' : Fin 3, ∑ c' : Fin 3,
                  C ((smBosWeakBlock g t m' m : ℝ) : ℂ) * C ((su2Struct m' b' c' : ℝ) : ℂ) *
                    (X (smWCoord b' j) * X (smWCoord c' l))
              · exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
              · rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun m' _ => ?_
                simp_rw [Finset.mul_sum]
                exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    have hpull :
        (∑ j : Fin 3, ∑ l : Fin 3, C ((levi i j l : ℝ) : ℂ) *
          ∑ b : Fin 3, ∑ c : Fin 3, C ((su2Struct m b c : ℝ) : ℂ) *
            ((∑ b' : Fin 3, C ((smBosWeakBlock g t b' b : ℝ) : ℂ) * X (smWCoord b' j)) *
              (∑ c' : Fin 3, C ((smBosWeakBlock g t c' c : ℝ) : ℂ) * X (smWCoord c' l)))) =
        ∑ m' : Fin 3, C ((smBosWeakBlock g t m' m : ℝ) : ℂ) *
          ∑ j : Fin 3, ∑ l : Fin 3, C ((levi i j l : ℝ) : ℂ) *
            ∑ b' : Fin 3, ∑ c' : Fin 3, C ((su2Struct m' b' c' : ℝ) : ℂ) *
              (X (smWCoord b' j) * X (smWCoord c' l)) := by
      simp_rw [hterm]
      trans ∑ j : Fin 3, ∑ m' : Fin 3, ∑ l : Fin 3,
          C ((smBosWeakBlock g t m' m : ℝ) : ℂ) *
            (C ((levi i j l : ℝ) : ℂ) * ∑ b' : Fin 3, ∑ c' : Fin 3,
              C ((su2Struct m' b' c' : ℝ) : ℂ) * (X (smWCoord b' j) * X (smWCoord c' l)))
      · refine Finset.sum_congr rfl fun j _ => ?_
        trans ∑ l : Fin 3, ∑ m' : Fin 3,
            C ((smBosWeakBlock g t m' m : ℝ) : ℂ) *
              (C ((levi i j l : ℝ) : ℂ) * ∑ b' : Fin 3, ∑ c' : Fin 3,
                C ((su2Struct m' b' c' : ℝ) : ℂ) * (X (smWCoord b' j) * X (smWCoord c' l)))
        · refine Finset.sum_congr rfl fun l _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun m' _ => by ring
        · exact Finset.sum_comm
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun m' _ => ?_
        simp_rw [Finset.mul_sum]
    rw [hpull, Finset.mul_sum]
    exact Finset.sum_congr rfl fun m' _ => by ring
  simp_rw [htr]
  exact sum_sq_orth_inv (smBosWeakBlock g t) (smBosWeakBlock_orth g t) (fun b => smWComm P b i)

private theorem rotPoly_smHiggsConn_sum_sq (P : SmParams) (hP : IsPhysicalGaugeParams P)
    (g : Fin 12) (t : ℝ) (i : Fin 3) :
    ∑ a : Fin 4, (rotPoly (smWeylBosMat g t) (smHiggsConn P a i)) ^ 2 =
      ∑ a : Fin 4, (smHiggsConn P a i) ^ 2 := by
  have hcov_t : ∀ n : Fin 3,
      ∑ m : Fin 3, smBosWeakBlock g t n m •
        (smBosPhiBlock g t * Matrix.of (smQuatTgen m) * (smBosPhiBlock g t)ᵀ) =
      Matrix.of (smQuatTgen n) := by
    intro n
    unfold smBosWeakBlock smBosPhiBlock
    split_ifs with h1 h2
    · exact smPhiWeakFlow_cov_tgen ⟨g.val - 8, by omega⟩ n t
    · simp only [smPhiHyperFlow_conj_tgen, Matrix.one_apply, ite_smul, one_smul, zero_smul,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    · simp only [Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one, Matrix.one_apply,
        ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have hcov_y : smBosPhiBlock g t * Matrix.of smQuatYgen * (smBosPhiBlock g t)ᵀ =
      Matrix.of smQuatYgen := by
    unfold smBosPhiBlock
    split_ifs
    · exact smPhiWeakFlow_conj_ygen _ t
    · exact smPhiHyperFlow_conj_ygen t
    · simp
  have hmat_t : ∀ n : Fin 3, ∀ a c : Fin 4,
      ∑ m : Fin 3, ∑ b : Fin 4, smBosWeakBlock g t n m * smQuatTgen m a b * smBosPhiBlock g t c b =
      ∑ d : Fin 4, smBosPhiBlock g t d a * smQuatTgen n d c := by
    intro n a c
    have h1 : (smBosPhiBlock g t)ᵀ * Matrix.of (smQuatTgen n) =
        ∑ m : Fin 3, smBosWeakBlock g t n m • (Matrix.of (smQuatTgen m) * (smBosPhiBlock g t)ᵀ) := by
      calc (smBosPhiBlock g t)ᵀ * Matrix.of (smQuatTgen n)
          = (smBosPhiBlock g t)ᵀ * ∑ m : Fin 3, smBosWeakBlock g t n m •
              (smBosPhiBlock g t * Matrix.of (smQuatTgen m) * (smBosPhiBlock g t)ᵀ) := by
                rw [hcov_t n]
        _ = ∑ m : Fin 3, smBosWeakBlock g t n m •
              (((smBosPhiBlock g t)ᵀ * smBosPhiBlock g t) *
                (Matrix.of (smQuatTgen m) * (smBosPhiBlock g t)ᵀ)) := by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun m _ => by
                rw [Matrix.mul_smul, Matrix.mul_assoc, Matrix.mul_assoc]
        _ = ∑ m : Fin 3, smBosWeakBlock g t n m •
              (Matrix.of (smQuatTgen m) * (smBosPhiBlock g t)ᵀ) := by
              rw [smBosPhiBlock_orth g t]; simp
    have hac := congrFun (congrFun h1 a) c
    symm
    simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.sum_apply, Matrix.smul_apply,
      Finset.mul_sum, mul_assoc] using hac
  have hmat_y : ∀ a c : Fin 4,
      ∑ b : Fin 4, smQuatYgen a b * smBosPhiBlock g t c b =
      ∑ d : Fin 4, smBosPhiBlock g t d a * smQuatYgen d c := by
    intro a c
    have h1 : (smBosPhiBlock g t)ᵀ * Matrix.of smQuatYgen =
        Matrix.of smQuatYgen * (smBosPhiBlock g t)ᵀ := by
      calc (smBosPhiBlock g t)ᵀ * Matrix.of smQuatYgen
          = (smBosPhiBlock g t)ᵀ * (smBosPhiBlock g t * Matrix.of smQuatYgen *
              (smBosPhiBlock g t)ᵀ) := by rw [hcov_y]
        _ = ((smBosPhiBlock g t)ᵀ * smBosPhiBlock g t) *
              (Matrix.of smQuatYgen * (smBosPhiBlock g t)ᵀ) := by
                simp only [Matrix.mul_assoc]
        _ = Matrix.of smQuatYgen * (smBosPhiBlock g t)ᵀ := by
              rw [smBosPhiBlock_orth g t, one_mul]
    have hac := congrFun (congrFun h1 a) c
    symm
    simpa [Matrix.mul_apply, Matrix.transpose_apply] using hac
  have htr : ∀ a : Fin 4, rotPoly (smWeylBosMat g t) (smHiggsConn P a i) =
      ∑ d : Fin 4, C ((smBosPhiBlock g t d a : ℝ) : ℂ) * smHiggsConn P d i := by
    intro a
    unfold smHiggsConn
    rw [hP.tgen_eq, hP.ygen_eq]
    simp only [map_add, map_sum, map_smul, map_mul, rotPoly_C, rotPoly_smWCoord, rotPoly_smBCoord,
      rotPoly_smPhiCoord, MvPolynomial.smul_eq_C_mul]
    have hW :
        C ((P.gw : ℝ) : ℂ) * ∑ m : Fin 3, ∑ b : Fin 4, C ((smQuatTgen m a b : ℝ) : ℂ) *
            ((∑ n : Fin 3, C ((smBosWeakBlock g t n m : ℝ) : ℂ) * X (smWCoord n i)) *
              (∑ c : Fin 4, C ((smBosPhiBlock g t c b : ℝ) : ℂ) * X (smPhiCoord c))) =
        ∑ d : Fin 4, C ((smBosPhiBlock g t d a : ℝ) : ℂ) *
          (C ((P.gw : ℝ) : ℂ) * ∑ n : Fin 3, ∑ c : Fin 4, C ((smQuatTgen n d c : ℝ) : ℂ) *
            (X (smWCoord n i) * X (smPhiCoord c))) := by
      calc C ((P.gw : ℝ) : ℂ) * ∑ m : Fin 3, ∑ b : Fin 4, C ((smQuatTgen m a b : ℝ) : ℂ) *
              ((∑ n : Fin 3, C ((smBosWeakBlock g t n m : ℝ) : ℂ) * X (smWCoord n i)) *
                (∑ c : Fin 4, C ((smBosPhiBlock g t c b : ℝ) : ℂ) * X (smPhiCoord c)))
          = C ((P.gw : ℝ) : ℂ) * ∑ m : Fin 3, ∑ b : Fin 4, ∑ n : Fin 3, ∑ c : Fin 4,
              C ((smBosWeakBlock g t n m * smQuatTgen m a b *
                smBosPhiBlock g t c b : ℝ) : ℂ) * (X (smWCoord n i) * X (smPhiCoord c)) := by
              congr 1
              refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun b _ => ?_
              simp_rw [Finset.sum_mul, Finset.mul_sum]
              refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun c _ => ?_
              simp only [Complex.ofReal_mul, map_mul]; ring
        _ = C ((P.gw : ℝ) : ℂ) * ∑ n : Fin 3, ∑ c : Fin 4,
              C (((∑ m : Fin 3, ∑ b : Fin 4,
                smBosWeakBlock g t n m * smQuatTgen m a b * smBosPhiBlock g t c b : ℝ) : ℂ)) *
                (X (smWCoord n i) * X (smPhiCoord c)) := by
              congr 1
              simp_rw [show ∀ m,
                (∑ b : Fin 4, ∑ n : Fin 3, ∑ c : Fin 4,
                  C ((smBosWeakBlock g t n m * smQuatTgen m a b *
                    smBosPhiBlock g t c b : ℝ) : ℂ) * (X (smWCoord n i) * X (smPhiCoord c))) =
                ∑ n : Fin 3, ∑ b : Fin 4, ∑ c : Fin 4,
                  C ((smBosWeakBlock g t n m * smQuatTgen m a b *
                    smBosPhiBlock g t c b : ℝ) : ℂ) * (X (smWCoord n i) * X (smPhiCoord c))
                from fun _ => Finset.sum_comm]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun n _ => ?_
              simp_rw [show ∀ m,
                (∑ b : Fin 4, ∑ c : Fin 4,
                  C ((smBosWeakBlock g t n m * smQuatTgen m a b *
                    smBosPhiBlock g t c b : ℝ) : ℂ) * (X (smWCoord n i) * X (smPhiCoord c))) =
                ∑ c : Fin 4, ∑ b : Fin 4,
                  C ((smBosWeakBlock g t n m * smQuatTgen m a b *
                    smBosPhiBlock g t c b : ℝ) : ℂ) * (X (smWCoord n i) * X (smPhiCoord c))
                from fun _ => Finset.sum_comm]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun c _ => ?_
              simp_rw [Complex.ofReal_sum, map_sum, Finset.sum_mul]
        _ = C ((P.gw : ℝ) : ℂ) * ∑ n : Fin 3, ∑ c : Fin 4,
              (∑ d : Fin 4, C ((smBosPhiBlock g t d a : ℝ) : ℂ) *
                C ((smQuatTgen n d c : ℝ) : ℂ)) * (X (smWCoord n i) * X (smPhiCoord c)) := by
              congr 1
              refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun c _ => ?_
              rw [hmat_t n a c]
              congr 1; simp_rw [Complex.ofReal_sum, map_sum, Complex.ofReal_mul, map_mul]
        _ = ∑ d : Fin 4, C ((smBosPhiBlock g t d a : ℝ) : ℂ) *
              (C ((P.gw : ℝ) : ℂ) * ∑ n : Fin 3, ∑ c : Fin 4, C ((smQuatTgen n d c : ℝ) : ℂ) *
                (X (smWCoord n i) * X (smPhiCoord c))) := by
              rw [Finset.mul_sum]
              trans ∑ n : Fin 3, ∑ d : Fin 4, ∑ c : Fin 4,
                  C ((smBosPhiBlock g t d a : ℝ) : ℂ) *
                    (C ((P.gw : ℝ) : ℂ) * (C ((smQuatTgen n d c : ℝ) : ℂ) *
                      (X (smWCoord n i) * X (smPhiCoord c))))
              · refine Finset.sum_congr rfl fun n _ => ?_
                simp_rw [Finset.sum_mul, Finset.mul_sum]
                rw [Finset.sum_comm]
                exact Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun c _ => by ring
              · rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun d _ => ?_
                simp_rw [Finset.mul_sum]
    have hY :
        C ((P.gy : ℝ) : ℂ) * ∑ b : Fin 4, C ((smQuatYgen a b : ℝ) : ℂ) *
            (X (smBCoord i) * ∑ c : Fin 4, C ((smBosPhiBlock g t c b : ℝ) : ℂ) * X (smPhiCoord c)) =
        ∑ d : Fin 4, C ((smBosPhiBlock g t d a : ℝ) : ℂ) *
          (C ((P.gy : ℝ) : ℂ) * ∑ c : Fin 4, C ((smQuatYgen d c : ℝ) : ℂ) *
            (X (smBCoord i) * X (smPhiCoord c))) := by
      calc C ((P.gy : ℝ) : ℂ) * ∑ b : Fin 4, C ((smQuatYgen a b : ℝ) : ℂ) *
              (X (smBCoord i) * ∑ c : Fin 4, C ((smBosPhiBlock g t c b : ℝ) : ℂ) * X (smPhiCoord c))
          = C ((P.gy : ℝ) : ℂ) * ∑ c : Fin 4,
              C (((∑ b : Fin 4, smQuatYgen a b * smBosPhiBlock g t c b : ℝ) : ℂ)) *
                (X (smBCoord i) * X (smPhiCoord c)) := by
              congr 1
              trans ∑ b : Fin 4, ∑ c : Fin 4,
                  C ((smQuatYgen a b * smBosPhiBlock g t c b : ℝ) : ℂ) *
                    (X (smBCoord i) * X (smPhiCoord c))
              · refine Finset.sum_congr rfl fun b _ => ?_
                rw [Finset.mul_sum, Finset.mul_sum]
                refine Finset.sum_congr rfl fun c _ => ?_
                simp only [Complex.ofReal_mul, map_mul]; ring
              · rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun c _ => ?_
                simp_rw [Complex.ofReal_sum, map_sum, Finset.sum_mul]
        _ = C ((P.gy : ℝ) : ℂ) * ∑ c : Fin 4,
              (∑ d : Fin 4, C ((smBosPhiBlock g t d a : ℝ) : ℂ) *
                C ((smQuatYgen d c : ℝ) : ℂ)) * (X (smBCoord i) * X (smPhiCoord c)) := by
              congr 1
              refine Finset.sum_congr rfl fun c _ => ?_
              rw [hmat_y a c]
              congr 1; simp_rw [Complex.ofReal_sum, map_sum, Complex.ofReal_mul, map_mul]
        _ = ∑ d : Fin 4, C ((smBosPhiBlock g t d a : ℝ) : ℂ) *
              (C ((P.gy : ℝ) : ℂ) * ∑ c : Fin 4, C ((smQuatYgen d c : ℝ) : ℂ) *
                (X (smBCoord i) * X (smPhiCoord c))) := by
              simp_rw [Finset.sum_mul, Finset.mul_sum]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun c _ => by ring
    rw [hW, hY, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun d _ => (mul_add _ _ _).symm
  simp_rw [htr]
  exact sum_sq_orth_inv (smBosPhiBlock g t) (smBosPhiBlock_orth g t) (fun d => smHiggsConn P d i)

private theorem rotPoly_smMomWall (P : SmParams) (g : Fin 12) (t : ℝ) :
    rotPoly (smWeylBosMat g t) (smMomWall P) = smMomWall P := by
  unfold smMomWall
  have hnorm : rotPoly (smWeylBosMat g t) (∑ a : Fin 4, X (smPhiCoord a) * X (smPhiCoord a)) =
      ∑ a : Fin 4, X (smPhiCoord a) * X (smPhiCoord a) := by
    simp_rw [← sq]
    rw [map_sum]
    simp_rw [map_pow, rotPoly_smPhiCoord]
    exact sum_sq_orth_inv (smBosPhiBlock g t) (smBosPhiBlock_orth g t) (fun b => X (smPhiCoord b))
  simp [map_smul, map_sub, rotPoly_C, hnorm]

private theorem fin94_sum_split {α : Type*} [AddCommMonoid α] (f : Fin 94 → α) :
    ∑ r : Fin 94, f r =
      (∑ i : Fin 3, ∑ a : Fin 8, f (gCrossIdx a i)) +
      (∑ i : Fin 3, ∑ a : Fin 8, f (gCommIdx a i)) +
      (∑ i : Fin 3, ∑ m : Fin 3, f (wCrossIdx m i)) +
      (∑ i : Fin 3, ∑ m : Fin 3, f (wCommIdx m i)) +
      (∑ i : Fin 3, f (bCrossIdx i)) +
      (∑ i : Fin 3, ∑ a : Fin 4, f (higgsGradIdx a i)) +
      (∑ i : Fin 3, ∑ a : Fin 4, f (higgsConnIdx a i)) +
      f wallFormIdx := by
  let e : ((Fin 3 × Fin 8) ⊕ (Fin 3 × Fin 8) ⊕ (Fin 3 × Fin 3) ⊕ (Fin 3 × Fin 3) ⊕
      Fin 3 ⊕ (Fin 3 × Fin 4) ⊕ (Fin 3 × Fin 4) ⊕ Unit) ≃ Fin 94 :=
    { toFun := fun x => match x with
        | .inl p => gCrossIdx p.2 p.1
        | .inr (.inl p) => gCommIdx p.2 p.1
        | .inr (.inr (.inl p)) => wCrossIdx p.2 p.1
        | .inr (.inr (.inr (.inl p))) => wCommIdx p.2 p.1
        | .inr (.inr (.inr (.inr (.inl i)))) => bCrossIdx i
        | .inr (.inr (.inr (.inr (.inr (.inl p))))) => higgsGradIdx p.2 p.1
        | .inr (.inr (.inr (.inr (.inr (.inr (.inl p)))))) => higgsConnIdx p.2 p.1
        | .inr (.inr (.inr (.inr (.inr (.inr (.inr _)))))) => wallFormIdx
      invFun := fun r =>
        if h1 : r.val < 24 then .inl (⟨r.val % 3, by omega⟩, ⟨r.val / 3, by omega⟩)
        else if h2 : r.val < 48 then
          .inr (.inl (⟨(r.val - 24) % 3, by omega⟩, ⟨(r.val - 24) / 3, by omega⟩))
        else if h3 : r.val < 57 then
          .inr (.inr (.inl (⟨(r.val - 48) % 3, by omega⟩, ⟨(r.val - 48) / 3, by omega⟩)))
        else if h4 : r.val < 66 then
          .inr (.inr (.inr (.inl (⟨(r.val - 57) % 3, by omega⟩, ⟨(r.val - 57) / 3, by omega⟩))))
        else if h5 : r.val < 69 then
          .inr (.inr (.inr (.inr (.inl ⟨r.val - 66, by omega⟩))))
        else if h6 : r.val < 81 then
          .inr (.inr (.inr (.inr (.inr (.inl (⟨(r.val - 69) % 3, by omega⟩, ⟨(r.val - 69) / 3, by omega⟩))))))
        else if h7 : r.val < 93 then
          .inr (.inr (.inr (.inr (.inr (.inr (.inl (⟨(r.val - 81) % 3, by omega⟩, ⟨(r.val - 81) / 3, by omega⟩)))))))
        else .inr (.inr (.inr (.inr (.inr (.inr (.inr ()))))))
      left_inv := by
        rintro (⟨i, a⟩ | ⟨i, a⟩ | ⟨i, m⟩ | ⟨i, m⟩ | i | ⟨i, a⟩ | ⟨i, a⟩ | ⟨⟩) <;>
          dsimp only [gCrossIdx, gCommIdx, wCrossIdx, wCommIdx, bCrossIdx,
            higgsGradIdx, higgsConnIdx, wallFormIdx]
        · rw [dif_pos (by omega)]
          exact congrArg Sum.inl (Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega)))
        · rw [dif_neg (by omega), dif_pos (by omega)]
          exact congrArg (Sum.inr ∘ Sum.inl)
            (Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega)))
        · rw [dif_neg (by omega), dif_neg (by omega), dif_pos (by omega)]
          exact congrArg (Sum.inr ∘ Sum.inr ∘ Sum.inl)
            (Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega)))
        · rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_pos (by omega)]
          exact congrArg (Sum.inr ∘ Sum.inr ∘ Sum.inr ∘ Sum.inl)
            (Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega)))
        · rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_neg (by omega),
            dif_pos (by omega)]
          exact congrArg (Sum.inr ∘ Sum.inr ∘ Sum.inr ∘ Sum.inr ∘ Sum.inl)
            (Fin.ext (by dsimp; omega))
        · rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_neg (by omega),
            dif_neg (by omega), dif_pos (by omega)]
          exact congrArg (Sum.inr ∘ Sum.inr ∘ Sum.inr ∘ Sum.inr ∘ Sum.inr ∘ Sum.inl)
            (Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega)))
        · rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_neg (by omega),
            dif_neg (by omega), dif_neg (by omega), dif_pos (by omega)]
          exact congrArg (Sum.inr ∘ Sum.inr ∘ Sum.inr ∘ Sum.inr ∘ Sum.inr ∘ Sum.inr ∘ Sum.inl)
            (Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega)))
        · rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_neg (by omega),
            dif_neg (by omega), dif_neg (by omega), dif_neg (by omega)]
      right_inv := by
        intro r; dsimp only
        by_cases h1 : r.val < 24
        · rw [dif_pos h1]; exact Fin.ext (by dsimp [gCrossIdx]; omega)
        · rw [dif_neg h1]
          by_cases h2 : r.val < 48
          · rw [dif_pos h2]; exact Fin.ext (by dsimp [gCommIdx]; omega)
          · rw [dif_neg h2]
            by_cases h3 : r.val < 57
            · rw [dif_pos h3]; exact Fin.ext (by dsimp [wCrossIdx]; omega)
            · rw [dif_neg h3]
              by_cases h4 : r.val < 66
              · rw [dif_pos h4]; exact Fin.ext (by dsimp [wCommIdx]; omega)
              · rw [dif_neg h4]
                by_cases h5 : r.val < 69
                · rw [dif_pos h5]; exact Fin.ext (by dsimp [bCrossIdx]; omega)
                · rw [dif_neg h5]
                  by_cases h6 : r.val < 81
                  · rw [dif_pos h6]; exact Fin.ext (by dsimp [higgsGradIdx]; omega)
                  · rw [dif_neg h6]
                    by_cases h7 : r.val < 93
                    · rw [dif_pos h7]; exact Fin.ext (by dsimp [higgsConnIdx]; omega)
                    · rw [dif_neg h7]; exact Fin.ext (by dsimp [wallFormIdx]; omega) }
  rw [← Equiv.sum_comp e]
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_unique, Equiv.coe_fn_mk, e,
    add_assoc]

/-- **`smMomForm` sum of squares is invariant under all 12 global rotations.** -/
theorem rotPoly_smMomForm_sum_sq (P : SmParams) (hP : IsPhysicalGaugeParams P)
    (g : Fin 12) (t : ℝ) :
    rotPoly (smWeylBosMat g t) (∑ r : Fin 94, (smMomForm P r) ^ 2) =
      ∑ r : Fin 94, (smMomForm P r) ^ 2 := by
  rw [fin94_sum_split]
  simp only [smMomForm_gCrossIdx, smMomForm_gCommIdx, smMomForm_wCrossIdx, smMomForm_wCommIdx,
    smMomForm_bCrossIdx, smMomForm_higgsGradIdx, smMomForm_higgsConnIdx, smMomForm_wallFormIdx,
    map_add, map_sum, map_pow,
    rotPoly_smGCross_sum_sq g t, rotPoly_smGComm_sum_sq P hP g t,
    rotPoly_smWCross_sum_sq g t, rotPoly_smWComm_sum_sq P hP g t,
    rotPoly_smBCross_eq g t, rotPoly_smHiggsGrad_sum_sq g t,
    rotPoly_smHiggsConn_sum_sq P hP g t, rotPoly_smMomWall P g t]

/-- **`smMomPotential` is invariant under all 12 global `SU(3)_C × SU(2)_L × U(1)_Y` rotations.** -/
theorem rotPoly_smMomPotential (P : SmParams) (hP : IsPhysicalGaugeParams P)
    (g : Fin 12) (t : ℝ) :
    rotPoly (smWeylBosMat g t) (smMomPotential P) = smMomPotential P := by
  unfold smMomPotential
  rw [map_smul, rotPoly_smMomForm_sum_sq P hP g t]

/-- **`smWeylBosU` preserves `polyGaussCore 43` and commutes with `smMomContModel.innerHam`.** -/
theorem smWeylBosU_mem_core (g : Fin 12) (t : ℝ) (u : polyGaussCore (d := 43)) :
    smWeylBosU g t (u : L2d 43) ∈ polyGaussCore (d := 43) := by
  obtain ⟨p, hp⟩ := u.2
  rw [← hp]
  exact ⟨rotPoly (smWeylBosMat g t) p, (smWeylBosU_pgLp g t p).symm⟩

private theorem fin40_sum_split {α : Type*} [AddCommMonoid α] (f : Fin 40 → α) :
    ∑ n : Fin 40, f n =
      (∑ a : Fin 8, ∑ j : Fin 3, f ⟨3 * a.val + j.val, by omega⟩) +
      (∑ m : Fin 3, ∑ j : Fin 3, f ⟨24 + 3 * m.val + j.val, by omega⟩) +
      (∑ j : Fin 3, f ⟨33 + j.val, by omega⟩) +
      (∑ a : Fin 4, f ⟨36 + a.val, by omega⟩) := by
  let e : ((Fin 8 × Fin 3) ⊕ (Fin 3 × Fin 3) ⊕ Fin 3 ⊕ Fin 4) ≃ Fin 40 :=
    { toFun := fun x => match x with
        | .inl p => ⟨3 * p.1.val + p.2.val, by omega⟩
        | .inr (.inl p) => ⟨24 + 3 * p.1.val + p.2.val, by omega⟩
        | .inr (.inr (.inl j)) => ⟨33 + j.val, by omega⟩
        | .inr (.inr (.inr a)) => ⟨36 + a.val, by omega⟩
      invFun := fun n =>
        if h1 : n.val < 24 then .inl (⟨n.val / 3, by omega⟩, ⟨n.val % 3, by omega⟩)
        else if h2 : n.val < 33 then
          .inr (.inl (⟨(n.val - 24) / 3, by omega⟩, ⟨(n.val - 24) % 3, by omega⟩))
        else if h3 : n.val < 36 then .inr (.inr (.inl ⟨n.val - 33, by omega⟩))
        else .inr (.inr (.inr ⟨n.val - 36, by omega⟩))
      left_inv := by
        rintro (⟨a, j⟩ | ⟨n, j⟩ | j | a) <;> dsimp only
        · rw [dif_pos (by have := a.isLt; have := j.isLt; omega)]
          exact congrArg Sum.inl (Prod.ext (Fin.ext (by have := j.isLt; dsimp; omega))
            (Fin.ext (by have := j.isLt; dsimp; omega)))
        · rw [dif_neg (by have := j.isLt; omega), dif_pos (by have := n.isLt; have := j.isLt; omega)]
          exact congrArg (Sum.inr ∘ Sum.inl) (Prod.ext (Fin.ext (by have := j.isLt; dsimp; omega))
            (Fin.ext (by have := j.isLt; dsimp; omega)))
        · rw [dif_neg (by omega), dif_neg (by omega), dif_pos (by have := j.isLt; omega)]
          exact congrArg (Sum.inr ∘ Sum.inr ∘ Sum.inl) (Fin.ext (by dsimp; omega))
        · rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega)]
          exact congrArg (Sum.inr ∘ Sum.inr ∘ Sum.inr) (Fin.ext (by dsimp; omega))
      right_inv := by
        intro n
        dsimp only
        by_cases h1 : n.val < 24
        · rw [dif_pos h1]; exact Fin.ext (by dsimp; omega)
        · rw [dif_neg h1]
          by_cases h2 : n.val < 33
          · rw [dif_pos h2]; exact Fin.ext (by dsimp; omega)
          · rw [dif_neg h2]
            by_cases h3 : n.val < 36
            · rw [dif_pos h3]; exact Fin.ext (by dsimp; omega)
            · rw [dif_neg h3]; exact Fin.ext (by dsimp; omega) }
  rw [← Equiv.sum_comp e]
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, Equiv.coe_fn_mk, e, add_assoc]

set_option maxHeartbeats 800000 in
private theorem smWeylBosMat_kin_comm (g : Fin 12) (t : ℝ) (p : MvPolynomial (Fin 43) ℂ) :
    ∑ m : Fin 40, momOp (smQCoord m) (momOp (smQCoord m) (rotPoly (smWeylBosMat g t) p)) =
      rotPoly (smWeylBosMat g t) (∑ m : Fin 40, momOp (smQCoord m) (momOp (smQCoord m) p)) := by
  have hQ_only : ∀ (m : Fin 40) (i : Fin 43),
      smWeylBosMat g t (smQCoord m) i ≠ 0 → ∃ n : Fin 40, i = smQCoord n := by
    intro m i
    apply fin43_forall_block (r := i)
    · intro k hne
      rcases smWeylBosMat_cases g t (smQCoord m) (smKCoord k) with ⟨h, _⟩ | ⟨_, _, hz⟩ |
          ⟨_, _, hz⟩ | ⟨_, h, hz⟩ | ⟨_, hz⟩
      · have hge : 3 ≤ (smQCoord m).val := by dsimp [smQCoord]; omega
        omega
      · exact absurd (hz (by dsimp [smKCoord]; omega)) hne
      · exact absurd (hz (by dsimp [smKCoord]; omega)) hne
      · have hne' : smQCoord m ≠ smKCoord k := (smKCoord_ne_smQCoord k m).symm
        simp [hne'] at hz; exact absurd hz hne
      · exact absurd (hz (by dsimp [smKCoord]; omega)) hne
    · intro a j _; exact ⟨⟨3 * a.val + j.val, by omega⟩, smGCoord_eq_smQCoord a j⟩
    · intro n j _; exact ⟨⟨24 + 3 * n.val + j.val, by omega⟩, smWCoord_eq_smQCoord n j⟩
    · intro j _; exact ⟨⟨33 + j.val, by omega⟩, smBCoord_eq_smQCoord j⟩
    · intro a _; exact ⟨⟨36 + a.val, by omega⟩, smPhiCoord_eq_smQCoord a⟩
  have hmom : ∀ m : Fin 40, ∀ q : MvPolynomial (Fin 43) ℂ,
      momOp (smQCoord m) (rotPoly (smWeylBosMat g t) q) =
        ∑ n : Fin 40, C ((smWeylBosMat g t (smQCoord m) (smQCoord n) : ℝ) : ℂ) *
          rotPoly (smWeylBosMat g t) (momOp (smQCoord n) q) := by
    intro m q
    simp only [momOp_apply, pderiv_rotPoly, Finset.mul_sum]
    rw [fin43_sum_split]
    have hsplit_Q : ∑ n : Fin 40, C ((smWeylBosMat g t (smQCoord m) (smQCoord n) : ℝ) : ℂ) *
        rotPoly (smWeylBosMat g t) (pderiv (smQCoord n) q) =
      (∑ a : Fin 8, ∑ j : Fin 3, C ((smWeylBosMat g t (smQCoord m) (smGCoord a j) : ℝ) : ℂ) *
        rotPoly (smWeylBosMat g t) (pderiv (smGCoord a j) q)) +
      (∑ n : Fin 3, ∑ j : Fin 3, C ((smWeylBosMat g t (smQCoord m) (smWCoord n j) : ℝ) : ℂ) *
        rotPoly (smWeylBosMat g t) (pderiv (smWCoord n j) q)) +
      (∑ j : Fin 3, C ((smWeylBosMat g t (smQCoord m) (smBCoord j) : ℝ) : ℂ) *
        rotPoly (smWeylBosMat g t) (pderiv (smBCoord j) q)) +
      (∑ a : Fin 4, C ((smWeylBosMat g t (smQCoord m) (smPhiCoord a) : ℝ) : ℂ) *
        rotPoly (smWeylBosMat g t) (pderiv (smPhiCoord a) q)) := by
      rw [fin40_sum_split]
      simp only [← smGCoord_eq_smQCoord, ← smWCoord_eq_smQCoord,
        ← smBCoord_eq_smQCoord, ← smPhiCoord_eq_smQCoord]
    have hk0 : ∑ i : Fin 3, C ((smWeylBosMat g t (smQCoord m) (smKCoord i) : ℝ) : ℂ) *
        rotPoly (smWeylBosMat g t) (pderiv (smKCoord i) q) = 0 :=
      Finset.sum_eq_zero fun i _ => by
        by_contra hne
        have hnz : smWeylBosMat g t (smQCoord m) (smKCoord i) ≠ 0 := by
          intro h0; exact hne (by simp [h0])
        obtain ⟨n, hn⟩ := hQ_only m (smKCoord i) hnz
        exact smKCoord_ne_smQCoord i n hn
    have hX_rot : ∑ n : Fin 40, C ((smWeylBosMat g t (smQCoord m) (smQCoord n) : ℝ) : ℂ) *
        rotPoly (smWeylBosMat g t) (X (smQCoord n)) = X (smQCoord m) := by
      have hrot : ∀ n : Fin 40, rotPoly (smWeylBosMat g t) (X (smQCoord n)) =
          ∑ r : Fin 40, C ((smWeylBosMat g t (smQCoord r) (smQCoord n) : ℝ) : ℂ) * X (smQCoord r) := by
        intro n
        rw [rotPoly_X, fin43_sum_split]
        have hk : ∑ i : Fin 3, C ((smWeylBosMat g t (smKCoord i) (smQCoord n) : ℝ) : ℂ) *
            X (smKCoord i) = 0 := Finset.sum_eq_zero fun i _ => by
          simp [smWeylBosMat_k_left, smKCoord_ne_smQCoord i n]
        rw [hk, zero_add]
        rw [fin40_sum_split]
        have hWsum : (∑ m' : Fin 3, ∑ j' : Fin 3,
              C ((smWeylBosMat g t (smWCoord m' j') (smQCoord n) : ℝ) : ℂ) * X (smWCoord m' j')) =
            ∑ m' : Fin 3, ∑ j' : Fin 3,
              C ((smWeylBosMat g t (smQCoord ⟨24 + (3 * m'.val + j'.val), by omega⟩) (smQCoord n) : ℝ) : ℂ) *
                X (smQCoord ⟨24 + (3 * m'.val + j'.val), by omega⟩) :=
          Finset.sum_congr rfl fun m' _ => Finset.sum_congr rfl fun j' _ => by
            have hweq : smWCoord m' j' = smQCoord ⟨24 + (3 * m'.val + j'.val), by omega⟩ :=
              Fin.ext (by dsimp [smWCoord, smQCoord]; omega)
            rw [hweq]
        simp only [← smGCoord_eq_smQCoord, ← smBCoord_eq_smQCoord, ← smPhiCoord_eq_smQCoord,
          add_assoc, hWsum]
      simp_rw [hrot, Finset.mul_sum]
      rw [Finset.sum_comm]
      trans ∑ r : Fin 40,
          (∑ n : Fin 40, C ((smWeylBosMat g t (smQCoord m) (smQCoord n) *
              smWeylBosMat g t (smQCoord r) (smQCoord n) : ℝ) : ℂ)) * X (smQCoord r)
      · refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun n _ => ?_
        simp only [Complex.ofReal_mul, map_mul]; ring
      · rw [Finset.sum_eq_single m]
        · have h1 := congrFun (congrFun (smWeylBosMat_mul_transpose g t) (smQCoord m)) (smQCoord m)
          rw [Matrix.mul_apply, fin43_sum_split] at h1
          have hk : ∑ i : Fin 3, smWeylBosMat g t (smQCoord m) (smKCoord i) *
              (smWeylBosMat g t)ᵀ (smKCoord i) (smQCoord m) = 0 :=
            Finset.sum_eq_zero fun i _ => by
              have h0 : smWeylBosMat g t (smQCoord m) (smKCoord i) = 0 := by
                by_contra hne
                obtain ⟨n, hn⟩ := hQ_only m (smKCoord i) hne
                exact smKCoord_ne_smQCoord i n hn
              rw [h0, zero_mul]
          have hQsum : ∑ n : Fin 40, smWeylBosMat g t (smQCoord m) (smQCoord n) *
              smWeylBosMat g t (smQCoord m) (smQCoord n) = 1 := by
            rw [hk, zero_add, Matrix.one_apply_eq] at h1
            rw [fin40_sum_split]
            simp only [← smGCoord_eq_smQCoord, ← smWCoord_eq_smQCoord,
              ← smBCoord_eq_smQCoord, ← smPhiCoord_eq_smQCoord]
            simpa only [Matrix.transpose_apply, add_assoc] using h1
          rw [← map_sum, ← Complex.ofReal_sum, hQsum]; simp
        · intro r _ hr
          have h1 := congrFun (congrFun (smWeylBosMat_mul_transpose g t) (smQCoord m)) (smQCoord r)
          rw [Matrix.mul_apply, fin43_sum_split] at h1
          have hk : ∑ i : Fin 3, smWeylBosMat g t (smQCoord m) (smKCoord i) *
              (smWeylBosMat g t)ᵀ (smKCoord i) (smQCoord r) = 0 :=
            Finset.sum_eq_zero fun i _ => by
              have h0 : smWeylBosMat g t (smQCoord m) (smKCoord i) = 0 := by
                by_contra hne
                obtain ⟨n, hn⟩ := hQ_only m (smKCoord i) hne
                exact smKCoord_ne_smQCoord i n hn
              rw [h0, zero_mul]
          have hneQ : smQCoord m ≠ smQCoord r := fun h => hr (smQCoord_injective h).symm
          rw [hk, zero_add, Matrix.one_apply_ne hneQ] at h1
          have hQsum : ∑ n : Fin 40, smWeylBosMat g t (smQCoord m) (smQCoord n) *
              smWeylBosMat g t (smQCoord r) (smQCoord n) = 0 := by
            rw [fin40_sum_split]
            simp only [← smGCoord_eq_smQCoord, ← smWCoord_eq_smQCoord,
              ← smBCoord_eq_smQCoord, ← smPhiCoord_eq_smQCoord]
            simpa only [Matrix.transpose_apply, add_assoc] using h1
          rw [← map_sum, ← Complex.ofReal_sum, hQsum]; simp
        · intro h; exact absurd (Finset.mem_univ _) h
    rw [hk0, zero_add, ← hsplit_Q]
    simp only [map_smul, map_sub, map_mul, MvPolynomial.smul_eq_C_mul, rotPoly_C]
    calc C (-Complex.I) * (∑ n : Fin 40, C ((smWeylBosMat g t (smQCoord m) (smQCoord n) : ℝ) : ℂ) *
            rotPoly (smWeylBosMat g t) (pderiv (smQCoord n) q) -
          C ((1 / 2 : ℝ) : ℂ) * (X (smQCoord m) * rotPoly (smWeylBosMat g t) q))
        = C (-Complex.I) * (∑ n : Fin 40, C ((smWeylBosMat g t (smQCoord m) (smQCoord n) : ℝ) : ℂ) *
            rotPoly (smWeylBosMat g t) (pderiv (smQCoord n) q) -
          C ((1 / 2 : ℝ) : ℂ) *
            ((∑ n : Fin 40, C ((smWeylBosMat g t (smQCoord m) (smQCoord n) : ℝ) : ℂ) *
              rotPoly (smWeylBosMat g t) (X (smQCoord n))) * rotPoly (smWeylBosMat g t) q)) := by
            rw [hX_rot]
      _ = ∑ n : Fin 40, C ((smWeylBosMat g t (smQCoord m) (smQCoord n) : ℝ) : ℂ) *
            (C (-Complex.I) * (rotPoly (smWeylBosMat g t) (pderiv (smQCoord n) q) -
              C ((1 / 2 : ℝ) : ℂ) * (rotPoly (smWeylBosMat g t) (X (smQCoord n)) *
                rotPoly (smWeylBosMat g t) q))) := by
            rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
            exact Finset.sum_congr rfl fun n _ => by ring
  calc ∑ m : Fin 40, momOp (smQCoord m) (momOp (smQCoord m) (rotPoly (smWeylBosMat g t) p))
      = ∑ m : Fin 40, ∑ n : Fin 40, ∑ n' : Fin 40,
          C ((smWeylBosMat g t (smQCoord m) (smQCoord n) *
              smWeylBosMat g t (smQCoord m) (smQCoord n') : ℝ) : ℂ) *
            rotPoly (smWeylBosMat g t) (momOp (smQCoord n') (momOp (smQCoord n) p)) := by
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [hmom m p, map_sum]
          refine Finset.sum_congr rfl fun n _ => ?_
          have hsc : momOp (smQCoord m)
              (C ((smWeylBosMat g t (smQCoord m) (smQCoord n) : ℝ) : ℂ) *
                rotPoly (smWeylBosMat g t) (momOp (smQCoord n) p)) =
            C ((smWeylBosMat g t (smQCoord m) (smQCoord n) : ℝ) : ℂ) *
              momOp (smQCoord m) (rotPoly (smWeylBosMat g t) (momOp (smQCoord n) p)) := by
            simp only [momOp_apply, pderiv_mul, pderiv_C, zero_mul, add_zero,
              MvPolynomial.smul_eq_C_mul]; ring
          rw [hsc, hmom m (momOp (smQCoord n) p), Finset.mul_sum]
          exact Finset.sum_congr rfl fun n' _ => by
            simp only [Complex.ofReal_mul, map_mul]; ring
    _ = ∑ n : Fin 40, ∑ n' : Fin 40,
          (∑ m : Fin 40, C ((smWeylBosMat g t (smQCoord m) (smQCoord n) *
              smWeylBosMat g t (smQCoord m) (smQCoord n') : ℝ) : ℂ)) *
            rotPoly (smWeylBosMat g t) (momOp (smQCoord n') (momOp (smQCoord n) p)) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun n _ => ?_
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun n' _ => (Finset.sum_mul _ _ _).symm
    _ = ∑ n : Fin 40, rotPoly (smWeylBosMat g t) (momOp (smQCoord n) (momOp (smQCoord n) p)) := by
          refine Finset.sum_congr rfl fun n _ => ?_
          rw [Finset.sum_eq_single n]
          · have h1 := congrFun (congrFun (smWeylBosMat_transpose_mul g t) (smQCoord n)) (smQCoord n)
            rw [Matrix.mul_apply, fin43_sum_split] at h1
            have hk : ∑ i : Fin 3, (smWeylBosMat g t)ᵀ (smQCoord n) (smKCoord i) *
                smWeylBosMat g t (smKCoord i) (smQCoord n) = 0 :=
              Finset.sum_eq_zero fun i _ => by
                have hne : smKCoord i ≠ smQCoord n := smKCoord_ne_smQCoord i n
                simp [smWeylBosMat_k_left, hne]
            have hQsum : ∑ m : Fin 40, smWeylBosMat g t (smQCoord m) (smQCoord n) *
                smWeylBosMat g t (smQCoord m) (smQCoord n) = 1 := by
              rw [hk, zero_add, Matrix.one_apply_eq] at h1
              rw [fin40_sum_split]
              simp only [← smGCoord_eq_smQCoord, ← smWCoord_eq_smQCoord,
                ← smBCoord_eq_smQCoord, ← smPhiCoord_eq_smQCoord]
              simpa only [Matrix.transpose_apply, add_assoc] using h1
            have hc : (∑ m : Fin 40, C ((smWeylBosMat g t (smQCoord m) (smQCoord n) *
                smWeylBosMat g t (smQCoord m) (smQCoord n) : ℝ) : ℂ) : MvPolynomial (Fin 43) ℂ) = 1 := by
              rw [← map_sum, ← Complex.ofReal_sum, hQsum]; simp
            rw [hc, one_mul]
          · intro n' _ hn'
            have h1 := congrFun (congrFun (smWeylBosMat_transpose_mul g t) (smQCoord n)) (smQCoord n')
            rw [Matrix.mul_apply, fin43_sum_split] at h1
            have hk : ∑ i : Fin 3, (smWeylBosMat g t)ᵀ (smQCoord n) (smKCoord i) *
                smWeylBosMat g t (smKCoord i) (smQCoord n') = 0 :=
              Finset.sum_eq_zero fun i _ => by
                have hne : smKCoord i ≠ smQCoord n' := smKCoord_ne_smQCoord i n'
                simp [smWeylBosMat_k_left, hne]
            have hneQ : smQCoord n ≠ smQCoord n' := fun h => hn' (smQCoord_injective h).symm
            rw [hk, zero_add, Matrix.one_apply_ne hneQ] at h1
            have hQsum : ∑ m : Fin 40, smWeylBosMat g t (smQCoord m) (smQCoord n) *
                smWeylBosMat g t (smQCoord m) (smQCoord n') = 0 := by
              rw [fin40_sum_split]
              simp only [← smGCoord_eq_smQCoord, ← smWCoord_eq_smQCoord,
                ← smBCoord_eq_smQCoord, ← smPhiCoord_eq_smQCoord]
              simpa only [Matrix.transpose_apply, add_assoc] using h1
            have hc : (∑ m : Fin 40, C ((smWeylBosMat g t (smQCoord m) (smQCoord n) *
                smWeylBosMat g t (smQCoord m) (smQCoord n') : ℝ) : ℂ) : MvPolynomial (Fin 43) ℂ) = 0 := by
              rw [← map_sum, ← Complex.ofReal_sum, hQsum]; simp
            rw [hc, zero_mul]
          · intro h; exact absurd (Finset.mem_univ _) h
    _ = rotPoly (smWeylBosMat g t) (∑ n : Fin 40, momOp (smQCoord n) (momOp (smQCoord n) p)) := by
          rw [map_sum]

set_option maxHeartbeats 800000 in
/-- **Exact bosonic gauge invariance:** `smWeylBosU g t` commutes with `h_B^cont` on
`polyGaussCore (d := 43)` for all `g : Fin 12`, `t : ℝ`. -/
theorem smWeylBosU_comm_innerHam (P : SmParams) (hP : IsPhysicalGaugeParams P)
    (g : Fin 12) (t : ℝ) (u : polyGaussCore (d := 43)) :
    smWeylBosU g t ((smMomContModel P).innerHam u) =
      (smMomContModel P).innerHam ⟨smWeylBosU g t (u : L2d 43), smWeylBosU_mem_core g t u⟩ := by
  obtain ⟨p, hp⟩ := u.2
  have hop_pgLp : ∀ (T : Module.End ℂ (MvPolynomial (Fin 43) ℂ)) (q : MvPolynomial (Fin 43) ℂ),
      (((coreRepPoly 43).op T ⟨pgLp q, ⟨q, rfl⟩⟩ : polyGaussCore (d := 43)) : L2d 43) =
        pgLp (T q) := fun T q => by
    change pgMap (T ((coreRepPoly 43).equiv.symm ⟨pgLp q, ⟨q, rfl⟩⟩)) = pgMap (T q)
    congr 2
    have hinv : (coreRepPoly 43).equiv q = ⟨pgLp q, ⟨q, rfl⟩⟩ :=
      Subtype.ext ((coreRepPoly 43).coe_equiv q)
    rw [← hinv, LinearEquiv.symm_apply_apply]
  have hval : ∀ q : MvPolynomial (Fin 43) ℂ,
      (smMomContModel P).innerHam ⟨pgLp q, ⟨q, rfl⟩⟩ =
        pgLp (((1 / 2 : ℝ) : ℂ) •
          ((∑ m : Fin 40, momOp (smQCoord m) (momOp (smQCoord m) q)) +
            (∑ j : Fin 94, (smMomForm P j) ^ 2) * q)) := by
    intro q
    rw [BookProof.SmMomContFullEsa.model_innerHam_apply]
    have hpi : ∀ m : Fin 40,
        piL (smMomContModel P) m (piOp (smMomContModel P) m ⟨pgLp q, ⟨q, rfl⟩⟩) =
          pgLp (momOp (smQCoord m) (momOp (smQCoord m) q)) := fun m => by
      have h1 : piOp (smMomContModel P) m ⟨pgLp q, ⟨q, rfl⟩⟩ =
          ⟨pgLp (momOp (smQCoord m) q), ⟨_, rfl⟩⟩ := Subtype.ext (hop_pgLp _ q)
      rw [h1, piL, LinearMap.comp_apply, piOp, Submodule.subtype_apply]
      exact hop_pgLp _ (momOp (smQCoord m) q)
    have hpot : ∑ j : Fin 94,
        ((fieldOp (smMomContModel P) j (fieldOp (smMomContModel P) j ⟨pgLp q, ⟨q, rfl⟩⟩) :
          polyGaussCore (d := 43)) : L2d 43) =
        pgLp ((∑ j : Fin 94, (smMomForm P j) ^ 2) * q) := by
      have hf : ∀ j : Fin 94,
          ((fieldOp (smMomContModel P) j (fieldOp (smMomContModel P) j ⟨pgLp q, ⟨q, rfl⟩⟩) :
            polyGaussCore (d := 43)) : L2d 43) = pgLp ((smMomForm P j) ^ 2 * q) := fun j => by
        have h1 : fieldOp (smMomContModel P) j ⟨pgLp q, ⟨q, rfl⟩⟩ =
            ⟨pgLp (smMomForm P j * q), ⟨_, rfl⟩⟩ := Subtype.ext (hop_pgLp _ q)
        rw [h1, fieldOp, hop_pgLp]
        congr 1; change smMomForm P j * (smMomForm P j * q) = (smMomForm P j) ^ 2 * q; ring
      simp_rw [hf]
      change ∑ j : Fin 94, pgMap ((smMomForm P j) ^ 2 * q) = _
      rw [← map_sum, Finset.sum_mul]; rfl
    simp_rw [hpi, hpot]
    change ((1 / 2 : ℝ) : ℂ) • (∑ m : Fin 40, pgMap _ + pgMap _) = pgMap _
    rw [← map_sum, ← map_add, ← map_smul]
  have hu : u = ⟨pgLp p, ⟨p, rfl⟩⟩ := Subtype.ext hp.symm
  rw [hu]
  have hUu : (⟨smWeylBosU g t (pgLp p), smWeylBosU_mem_core g t ⟨pgLp p, ⟨p, rfl⟩⟩⟩ :
        polyGaussCore (d := 43)) =
      ⟨pgLp (rotPoly (smWeylBosMat g t) p), ⟨_, rfl⟩⟩ :=
    Subtype.ext (smWeylBosU_pgLp g t p)
  rw [show (⟨smWeylBosU g t ↑(⟨pgLp p, ⟨p, rfl⟩⟩ : polyGaussCore (d := 43)), _⟩ :
        polyGaussCore (d := 43)) =
      ⟨pgLp (rotPoly (smWeylBosMat g t) p), ⟨_, rfl⟩⟩ from hUu,
    hval p, hval (rotPoly (smWeylBosMat g t) p), smWeylBosU_pgLp]
  congr 1
  simp only [map_smul, map_add, map_mul, smWeylBosMat_kin_comm, rotPoly_smMomForm_sum_sq P hP]

/-! ## Part 4 — Fermionic global `SU(3)_C × SU(2)_L × U(1)_Y` unitary flow on `FermiFock 96` -/

/-- The `12` Hermitian one-particle `SU(3)_C × SU(2)_L × U(1)_Y` generators on all `96` complex
chiral matter modes (`0..7` colour, `8..10` weak, `11` hypercharge; `ν_R` has `0` in all 12!). -/
def smWeylGen1P (g : Fin 12) : Matrix SmMatterIndex SmMatterIndex ℂ :=
  fun x y =>
    if x.1 = y.1 ∧ x.2.2 = y.2.2 then
      if hg : g.val < 8 then
        match x.2.1, y.2.1 with
        | .Q c₁ s₁, .Q c₂ s₂ => if s₁ = s₂ then su3gen ⟨g.val, hg⟩ c₁ c₂ else 0
        | .uR c₁, .uR c₂ => su3gen ⟨g.val, hg⟩ c₁ c₂
        | .dR c₁, .dR c₂ => su3gen ⟨g.val, hg⟩ c₁ c₂
        | _, _ => 0
      else if hg2 : g.val < 11 then
        match x.2.1, y.2.1 with
        | .Q c₁ s₁, .Q c₂ s₂ => if c₁ = c₂ then su2gen ⟨g.val - 8, by omega⟩ s₁ s₂ else 0
        | .L s₁, .L s₂ => su2gen ⟨g.val - 8, by omega⟩ s₁ s₂
        | _, _ => 0
      else
        if x.2.1 = y.2.1 then ((weylHypercharge x.2.1 : ℝ) : ℂ) else 0
    else 0

theorem smWeylGen1P_hermitian (g : Fin 12) : (smWeylGen1P g)ᴴ = smWeylGen1P g := by
  ext x y
  change (starRingEnd ℂ) (smWeylGen1P g y x) = smWeylGen1P g x y
  unfold smWeylGen1P
  by_cases h : x.1 = y.1 ∧ x.2.2 = y.2.2
  · have h' : y.1 = x.1 ∧ y.2.2 = x.2.2 := ⟨h.1.symm, h.2.symm⟩
    rw [if_pos h', if_pos h]
    split_ifs with hg hg2
    · cases x.2.1 <;> cases y.2.1 <;> dsimp
      all_goals try (exact map_zero _)
      · rename_i c₁ s₁ c₂ s₂
        by_cases hs : s₁ = s₂
        · have hh := congrFun (congrFun (su3gen_isHermitian ⟨g.val, hg⟩).eq c₁) c₂
          rw [if_pos hs, if_pos hs.symm]
          simpa [Matrix.conjTranspose_apply, Complex.star_def] using hh
        · rw [if_neg hs, if_neg (Ne.symm hs)]; exact map_zero _
      · simpa [Matrix.conjTranspose_apply, Complex.star_def] using
          congrFun (congrFun (su3gen_isHermitian ⟨g.val, hg⟩).eq _) _
      · simpa [Matrix.conjTranspose_apply, Complex.star_def] using
          congrFun (congrFun (su3gen_isHermitian ⟨g.val, hg⟩).eq _) _
    · cases x.2.1 <;> cases y.2.1 <;> dsimp
      all_goals try (exact map_zero _)
      · rename_i c₁ s₁ c₂ s₂
        by_cases hc : c₁ = c₂
        · have hh := congrFun (congrFun (su2gen_hermitian ⟨g.val - 8, by omega⟩) s₁) s₂
          rw [if_pos hc, if_pos hc.symm]
          simpa [Matrix.conjTranspose_apply, Complex.star_def] using hh
        · rw [if_neg hc, if_neg (Ne.symm hc)]; exact map_zero _
      · simpa [Matrix.conjTranspose_apply, Complex.star_def] using
          congrFun (congrFun (su2gen_hermitian ⟨g.val - 8, by omega⟩) _) _
    · rw [‹y.2.1 = x.2.1›]; exact Complex.conj_ofReal _
    · exfalso; exact ‹¬ x.2.1 = y.2.1› ‹y.2.1 = x.2.1›.symm
    · exfalso; exact ‹¬ y.2.1 = x.2.1› ‹x.2.1 = y.2.1›.symm
    · exact map_zero _
  · have h' : ¬ (y.1 = x.1 ∧ y.2.2 = x.2.2) := fun ⟨a, b⟩ => h ⟨a.symm, b.symm⟩
    rw [if_neg h', if_neg h, map_zero]

/-- **Every generator commutes with all 3 spatial Dirac matrices.** -/
theorem smWeylGen1P_comm_dirac (g : Fin 12) (j : Fin 3) :
    smWeylGen1P g * smDirac1P j - smDirac1P j * smWeylGen1P g = 0 := by
  ext x y
  simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.zero_apply]
  suffices ∑ z : SmMatterIndex, smWeylGen1P g x z * smDirac1P j z y =
      ∑ z : SmMatterIndex, smDirac1P j x z * smWeylGen1P g z y from sub_eq_zero.mpr this
  by_cases hg : x.1 = y.1
  · have hchi : weylChirality x.2.1 = weylChirality y.2.1 ∨
        smWeylGen1P g x ⟨x.1, y.2.1, x.2.2⟩ = 0 := by
      unfold smWeylGen1P
      by_cases hf : weylChirality x.2.1 = weylChirality y.2.1
      · exact Or.inl hf
      · right
        rcases x with ⟨gx, fx, sx⟩; rcases y with ⟨gy, fy, sy⟩
        dsimp at hg hf ⊢; subst hg
        rw [if_pos ⟨rfl, rfl⟩]
        split_ifs
        · cases fx <;> cases fy <;> simp [weylChirality, isRightHanded] at hf ⊢
        · cases fx <;> cases fy <;> simp [weylChirality, isRightHanded] at hf ⊢
        · exact absurd (congrArg weylChirality ‹fx = fy›) hf
        · rfl
    rw [Finset.sum_eq_single (x.1, y.2.1, x.2.2)]
    · rw [Finset.sum_eq_single (x.1, x.2.1, y.2.2)]
      · rcases hchi with hc | hz
        · simp only [smDirac1P, smWeylGen1P, hg, true_and, and_true, hc, ite_true]
          ring
        · have hz2 : smWeylGen1P g ⟨x.1, x.2.1, y.2.2⟩ y = 0 := by
            unfold smWeylGen1P at hz ⊢
            simp only [hg, true_and, and_true, ite_true] at hz ⊢
            exact hz
          rcases x with ⟨gx, fx, sx⟩; rcases y with ⟨gy, fy, sy⟩
          dsimp at hg hz hz2 ⊢; subst hg
          rw [hz, hz2, zero_mul, mul_zero]
      · intro z _ hz
        by_cases h1 : z.1 = x.1 ∧ z.2.1 = x.2.1
        · have h2 : z.2.2 ≠ y.2.2 := fun hs => hz (by
            rcases z with ⟨g', f', s'⟩; dsimp at h1 hs; rw [h1.1, h1.2, hs])
          simp [smWeylGen1P, h2]
        · have h1' : ¬ (x.1 = z.1 ∧ x.2.1 = z.2.1) := fun ⟨a, b⟩ => h1 ⟨a.symm, b.symm⟩
          simp [smDirac1P, h1']
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro z _ hz
      by_cases h1 : z.1 = x.1 ∧ z.2.2 = x.2.2
      · have h2 : z.2.1 ≠ y.2.1 := fun hf => hz (by
          rcases z with ⟨g', f', s'⟩; dsimp at h1 hf; rw [h1.1, hf, h1.2])
        simp [smDirac1P, h2]
      · simp [smWeylGen1P, show ¬ (x.1 = z.1 ∧ x.2.2 = z.2.2) from
          fun ⟨a, b⟩ => h1 ⟨a.symm, b.symm⟩]
    · intro h; exact absurd (Finset.mem_univ _) h
  · have hL : ∑ z : SmMatterIndex, smWeylGen1P g x z * smDirac1P j z y = 0 :=
      Finset.sum_eq_zero fun z _ => by
        by_cases h1 : x.1 = z.1
        · simp [smDirac1P, show z.1 ≠ y.1 from fun h => hg (h1.trans h)]
        · simp [smWeylGen1P, h1]
    have hR : ∑ z : SmMatterIndex, smDirac1P j x z * smWeylGen1P g z y = 0 :=
      Finset.sum_eq_zero fun z _ => by
        by_cases h1 : x.1 = z.1
        · simp [smWeylGen1P, show z.1 ≠ y.1 from fun h => hg (h1.trans h)]
        · simp [smDirac1P, h1]
    rw [hL, hR]

private theorem smWeylField_sum_split {M : Type*} [AddCommMonoid M] (F : SmWeylField → M) :
    ∑ f : SmWeylField, F f =
      (∑ c : Fin 3, ∑ s : Fin 2, F (.Q c s)) +
      (∑ c : Fin 3, F (.uR c)) +
      (∑ c : Fin 3, F (.dR c)) +
      (∑ s : Fin 2, F (.L s)) + F .eR + F .nuR := by
  let e : ((Fin 3 × Fin 2) ⊕ Fin 3 ⊕ Fin 3 ⊕ Fin 2 ⊕ Unit ⊕ Unit) ≃ SmWeylField :=
    { toFun := fun x => match x with
        | .inl p => .Q p.1 p.2
        | .inr (.inl c) => .uR c
        | .inr (.inr (.inl c)) => .dR c
        | .inr (.inr (.inr (.inl s))) => .L s
        | .inr (.inr (.inr (.inr (.inl ())))) => .eR
        | .inr (.inr (.inr (.inr (.inr ())))) => .nuR
      invFun := fun f => match f with
        | .Q c s => .inl (c, s)
        | .uR c => .inr (.inl c)
        | .dR c => .inr (.inr (.inl c))
        | .L s => .inr (.inr (.inr (.inl s)))
        | .eR => .inr (.inr (.inr (.inr (.inl ()))))
        | .nuR => .inr (.inr (.inr (.inr (.inr ()))))
      left_inv := by rintro (⟨c, s⟩ | c | c | s | ⟨⟩ | ⟨⟩) <;> rfl
      right_inv := by rintro (⟨c, s⟩ | c | c | s | ⟨⟩ | ⟨⟩) <;> rfl }
  rw [← Equiv.sum_comp e]
  simp [Fintype.sum_sum_type, Fintype.sum_prod_type, e, add_assoc]

private theorem smMatter_mul_gen_diag (A B : Matrix SmMatterIndex SmMatterIndex ℂ)
    (hA : ∀ x y, x.1 ≠ y.1 → A x y = 0)
    (hB : ∀ x y, x.1 ≠ y.1 → B x y = 0)
    (u v : SmMatterIndex) :
    (A * B) u v = if u.1 = v.1 then
      ∑ f : SmWeylField, ∑ s : Fin 2, A u (u.1, f, s) * B (u.1, f, s) v
    else 0 := by
  rw [Matrix.mul_apply, show (Finset.univ : Finset SmMatterIndex) =
    Finset.univ ×ˢ (Finset.univ ×ˢ Finset.univ) from rfl]
  simp_rw [Finset.sum_product]
  by_cases hg : u.1 = v.1
  · rw [if_pos hg]
    rw [Finset.sum_eq_single u.1]
    · intro g' _ hg'; exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by
        rw [hA u (g', _, _) (Ne.symm hg'), zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [if_neg hg]
    refine Finset.sum_eq_zero fun g' _ => Finset.sum_eq_zero fun f _ =>
      Finset.sum_eq_zero fun s _ => ?_
    by_cases h1 : u.1 = g'
    · rw [hB (g', f, s) v (fun h => hg (h1.trans h)), mul_zero]
    · rw [hA u (g', f, s) h1, zero_mul]

private theorem smWeylGen1P_gen_diag (g : Fin 12) (x y : SmMatterIndex) (h : x.1 ≠ y.1) :
    smWeylGen1P g x y = 0 := by simp [smWeylGen1P, h]

private theorem smGluon1P_gen_diag (P : SmParams) (a : Fin 8) (j : Fin 3)
    (x y : SmMatterIndex) (h : x.1 ≠ y.1) : smGluon1P P a j x y = 0 := by simp [smGluon1P, h]

private theorem smWeak1P_gen_diag (P : SmParams) (w : Fin 3) (j : Fin 3)
    (x y : SmMatterIndex) (h : x.1 ≠ y.1) : smWeak1P P w j x y = 0 := by simp [smWeak1P, h]

private theorem smHyper1P_gen_diag (P : SmParams) (j : Fin 3)
    (x y : SmMatterIndex) (h : x.1 ≠ y.1) : smHyper1P P j x y = 0 := by simp [smHyper1P, h]

private theorem smWeylGen1P_comm_gluon (P : SmParams) (g : Fin 12) (a : Fin 8) (j : Fin 3) :
    (-Complex.I) • (smWeylGen1P g * smGluon1P P a j - smGluon1P P a j * smWeylGen1P g) =
      if hg : g.val < 8 then
        ∑ b : Fin 8, ((-adMat su3GaugeAlgebra ⟨g.val, hg⟩ b a : ℝ) : ℂ) • smGluon1P P b j
      else 0 := by
  ext u v
  rw [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul,
    smMatter_mul_gen_diag _ _ (smWeylGen1P_gen_diag g) (smGluon1P_gen_diag P a j),
    smMatter_mul_gen_diag _ _ (smGluon1P_gen_diag P a j) (smWeylGen1P_gen_diag g)]
  by_cases hgen : u.1 = v.1
  · rw [if_pos hgen, if_pos hgen]
    have hL : ∑ f : SmWeylField, ∑ s : Fin 2, smWeylGen1P g u (u.1, f, s) * smGluon1P P a j (u.1, f, s) v =
        ∑ f : SmWeylField, smWeylGen1P g u (u.1, f, u.2.2) * smGluon1P P a j (u.1, f, u.2.2) v :=
      Finset.sum_congr rfl fun f _ => by
        rw [Finset.sum_eq_single u.2.2]
        · intro s' _ hs'; simp [smWeylGen1P, Ne.symm hs']
        · intro h; exact absurd (Finset.mem_univ _) h
    have hR : ∑ f : SmWeylField, ∑ s : Fin 2, smGluon1P P a j u (u.1, f, s) * smWeylGen1P g (u.1, f, s) v =
        ∑ f : SmWeylField, smGluon1P P a j u (u.1, f, v.2.2) * smWeylGen1P g (u.1, f, v.2.2) v :=
      Finset.sum_congr rfl fun f _ => by
        rw [Finset.sum_eq_single v.2.2]
        · intro s' _ hs'; simp [smWeylGen1P, hs']
        · intro h; exact absurd (Finset.mem_univ _) h
    rw [hL, hR, smWeylField_sum_split, smWeylField_sum_split]
    by_cases hg : g.val < 8
    · rw [dif_pos hg, Matrix.sum_apply]
      simp only [Matrix.smul_apply, smul_eq_mul]
      have h3 : ∀ c₁ c₂ : Fin 3,
          (-Complex.I) * ((∑ c' : Fin 3, su3gen ⟨g.val, hg⟩ c₁ c' * su3gen a c' c₂) -
            (∑ c' : Fin 3, su3gen a c₁ c' * su3gen ⟨g.val, hg⟩ c' c₂)) =
          ∑ b : Fin 8, ((-adMat su3GaugeAlgebra ⟨g.val, hg⟩ b a : ℝ) : ℂ) * su3gen b c₁ c₂ := by
        intro c₁ c₂
        have he := congrFun (congrFun (su3gen_closes ⟨g.val, hg⟩ a) c₁) c₂
        simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.mul_apply, Matrix.sum_apply,
          smul_eq_mul] at he
        have he' := congrArg (fun z : ℂ => (-Complex.I) * z) he
        dsimp only at he'
        rw [he', ← mul_assoc, show (-Complex.I) * Complex.I = 1 by simp [Complex.I_sq], one_mul]
        refine Finset.sum_congr rfl fun b _ => ?_
        have hf : -adMat su3GaugeAlgebra ⟨g.val, hg⟩ b a = su3Fabc ⟨g.val, hg⟩ a b := by
          have h1 := su3GaugeAlgebra.cyclic ⟨g.val, hg⟩ a b
          have h2 := su3GaugeAlgebra.cyclic a b ⟨g.val, hg⟩
          have h3' := su3GaugeAlgebra.antisymm b a ⟨g.val, hg⟩
          simp only [adMat, su3GaugeAlgebra,
            YangMillsSUNSymmetry.gaugeAlgebraOfTraceOrthonormal] at h1 h2 h3' ⊢; linarith
        rw [hf]
      rcases hu : u.2.1 with ⟨c₁, s₁⟩ | c₁ | c₁ | s₁ | _ | _ <;>
        rcases hv : v.2.1 with ⟨c₂, s₂⟩ | c₂ | c₂ | s₂ | _ | _ <;>
        simp [smWeylGen1P, smGluon1P, smGluonBlock, hg, hu, hv, hgen]
      · by_cases hs : s₁ = s₂
        · subst hs
          have h := h3 c₁ c₂
          simp only [if_true, Fin.sum_univ_three, Fin.sum_univ_eight, Complex.ofReal_neg] at h ⊢
          linear_combination (((P.gs : ℝ) : ℂ) * pauli j u.2.2 v.2.2) * h
        · simp [hs]
      · have h := h3 c₁ c₂
        simp only [Fin.sum_univ_three, Fin.sum_univ_eight, Complex.ofReal_neg] at h ⊢
        linear_combination -(((P.gs : ℝ) : ℂ) * pauli j u.2.2 v.2.2) * h
      · have h := h3 c₁ c₂
        simp only [Fin.sum_univ_three, Fin.sum_univ_eight, Complex.ofReal_neg] at h ⊢
        linear_combination -(((P.gs : ℝ) : ℂ) * pauli j u.2.2 v.2.2) * h
    · rw [dif_neg hg, Matrix.zero_apply]
      by_cases hg2 : g.val < 11
      · rcases hu : u.2.1 with ⟨c₁, s₁⟩ | c₁ | c₁ | s₁ | _ | _ <;>
          rcases hv : v.2.1 with ⟨c₂, s₂⟩ | c₂ | c₂ | s₂ | _ | _ <;>
          simp [smWeylGen1P, smGluon1P, smGluonBlock, hg, hg2, hu, hv, hgen]
        all_goals try ring
        all_goals
          (rw [Finset.sum_eq_single s₂]
           · rw [Finset.sum_eq_single s₁]; · simp; ring
             · intro s _ hs; simp [hs]
             · intro h; exact absurd (Finset.mem_univ _) h
           · intro s _ hs; simp [hs]
           · intro h; exact absurd (Finset.mem_univ _) h)
      · rcases hu : u.2.1 with ⟨c₁, s₁⟩ | c₁ | c₁ | s₁ | _ | _ <;>
          rcases hv : v.2.1 with ⟨c₂, s₂⟩ | c₂ | c₂ | s₂ | _ | _ <;>
          simp [smWeylGen1P, smGluon1P, smGluonBlock, weylHypercharge, hg, hg2, hu, hv, hgen]
        all_goals try ring
        · by_cases hs : s₁ = s₂
          · subst hs; fin_cases s₁ <;> (simp [Fin.sum_univ_three]; ring)
          · fin_cases s₁ <;> fin_cases s₂ <;> (try exact absurd rfl hs) <;> simp
  · rw [if_neg hgen, if_neg hgen, sub_self, mul_zero]
    split_ifs
    · rw [Matrix.sum_apply]; exact (Finset.sum_eq_zero fun x _ => by simp [smGluon1P, hgen]).symm
    · rfl

private theorem smWeylGen1P_comm_weak (P : SmParams) (g : Fin 12) (w : Fin 3) (j : Fin 3) :
    (-Complex.I) • (smWeylGen1P g * smWeak1P P w j - smWeak1P P w j * smWeylGen1P g) =
      if hg : 8 ≤ g.val ∧ g.val < 11 then
        ∑ n : Fin 3, ((-adMat su2GaugeAlgebra ⟨g.val - 8, by omega⟩ n w : ℝ) : ℂ) • smWeak1P P n j
      else 0 := by
  ext u v
  rw [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul,
    smMatter_mul_gen_diag _ _ (smWeylGen1P_gen_diag g) (smWeak1P_gen_diag P w j),
    smMatter_mul_gen_diag _ _ (smWeak1P_gen_diag P w j) (smWeylGen1P_gen_diag g)]
  by_cases hgen : u.1 = v.1
  · rw [if_pos hgen, if_pos hgen]
    have hL : ∑ f : SmWeylField, ∑ s : Fin 2, smWeylGen1P g u (u.1, f, s) * smWeak1P P w j (u.1, f, s) v =
        ∑ f : SmWeylField, smWeylGen1P g u (u.1, f, u.2.2) * smWeak1P P w j (u.1, f, u.2.2) v :=
      Finset.sum_congr rfl fun f _ => by
        rw [Finset.sum_eq_single u.2.2]
        · intro s' _ hs'; simp [smWeylGen1P, Ne.symm hs']
        · intro h; exact absurd (Finset.mem_univ _) h
    have hR : ∑ f : SmWeylField, ∑ s : Fin 2, smWeak1P P w j u (u.1, f, s) * smWeylGen1P g (u.1, f, s) v =
        ∑ f : SmWeylField, smWeak1P P w j u (u.1, f, v.2.2) * smWeylGen1P g (u.1, f, v.2.2) v :=
      Finset.sum_congr rfl fun f _ => by
        rw [Finset.sum_eq_single v.2.2]
        · intro s' _ hs'; simp [smWeylGen1P, hs']
        · intro h; exact absurd (Finset.mem_univ _) h
    rw [hL, hR, smWeylField_sum_split, smWeylField_sum_split]
    by_cases hg : 8 ≤ g.val ∧ g.val < 11
    · have hg1 : ¬ g.val < 8 := by omega
      have hg2 : g.val < 11 := hg.2
      rw [dif_pos hg, Matrix.sum_apply]
      simp only [Matrix.smul_apply, smul_eq_mul]
      have h2 : ∀ s₁ s₂ : Fin 2,
          (-Complex.I) * ((∑ s' : Fin 2, su2gen ⟨g.val - 8, by omega⟩ s₁ s' * su2gen w s' s₂) -
            (∑ s' : Fin 2, su2gen w s₁ s' * su2gen ⟨g.val - 8, by omega⟩ s' s₂)) =
          ∑ n : Fin 3, ((-adMat su2GaugeAlgebra ⟨g.val - 8, by omega⟩ n w : ℝ) : ℂ) * su2gen n s₁ s₂ := by
        intro s₁ s₂
        have he := congrFun (congrFun (su2gen_closes ⟨g.val - 8, by omega⟩ w) s₁) s₂
        simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.mul_apply, Matrix.sum_apply,
          smul_eq_mul] at he
        have he' := congrArg (fun z : ℂ => (-Complex.I) * z) he
        dsimp only at he'
        rw [he', ← mul_assoc, show (-Complex.I) * Complex.I = 1 by simp [Complex.I_sq], one_mul]
        refine Finset.sum_congr rfl fun n _ => ?_
        have hf : -adMat su2GaugeAlgebra ⟨g.val - 8, by omega⟩ n w =
            su2Struct ⟨g.val - 8, by omega⟩ w n := by
          have h1 := su2GaugeAlgebra.cyclic ⟨g.val - 8, by omega⟩ w n
          have h2' := su2GaugeAlgebra.cyclic w n ⟨g.val - 8, by omega⟩
          have h3' := su2GaugeAlgebra.antisymm n w ⟨g.val - 8, by omega⟩
          simp only [adMat, su2GaugeAlgebra] at h1 h2' h3' ⊢; linarith
        rw [hf]
      rcases hu : u.2.1 with ⟨c₁, s₁⟩ | c₁ | c₁ | s₁ | _ | _ <;>
        rcases hv : v.2.1 with ⟨c₂, s₂⟩ | c₂ | c₂ | s₂ | _ | _ <;>
        simp [smWeylGen1P, smWeak1P, smWeakBlock, hg1, hg2, hu, hv, hgen]
      · by_cases hc : c₁ = c₂
        · subst hc
          have h := h2 s₁ s₂
          simp only [if_true, Fin.sum_univ_two, Fin.sum_univ_three, Complex.ofReal_neg] at h ⊢
          linear_combination (((P.gw : ℝ) : ℂ) * pauli j u.2.2 v.2.2) * h
        · simp [hc]
      · have h := h2 s₁ s₂
        simp only [Fin.sum_univ_two, Fin.sum_univ_three, Complex.ofReal_neg] at h ⊢
        linear_combination -(((P.gw : ℝ) : ℂ) * pauli j u.2.2 v.2.2) * h
    · rw [dif_neg hg, Matrix.zero_apply]
      by_cases hg1 : g.val < 8
      · rcases hu : u.2.1 with ⟨c₁, s₁⟩ | c₁ | c₁ | s₁ | _ | _ <;>
          rcases hv : v.2.1 with ⟨c₂, s₂⟩ | c₂ | c₂ | s₂ | _ | _ <;>
          simp [smWeylGen1P, smWeak1P, smWeakBlock, hg1, hu, hv, hgen]
        · ring
      · have hg2 : ¬ g.val < 11 := by omega
        rcases hu : u.2.1 with ⟨c₁, s₁⟩ | c₁ | c₁ | s₁ | _ | _ <;>
          rcases hv : v.2.1 with ⟨c₂, s₂⟩ | c₂ | c₂ | s₂ | _ | _ <;>
          simp [smWeylGen1P, smWeak1P, smWeakBlock, weylHypercharge, hg1, hg2, hu, hv, hgen]
        · by_cases hc : c₁ = c₂
          · subst hc; fin_cases s₁ <;> fin_cases s₂ <;> simp [Fin.sum_univ_two] <;> ring
          · fin_cases c₁ <;> fin_cases c₂ <;> (try exact absurd rfl hc) <;>
              fin_cases s₁ <;> fin_cases s₂ <;> simp [Fin.sum_univ_two] <;> ring
        · fin_cases s₁ <;> fin_cases s₂ <;> simp [Fin.sum_univ_two] <;> ring
  · rw [if_neg hgen, if_neg hgen, sub_self, mul_zero]
    split_ifs
    · rw [Matrix.sum_apply]; exact (Finset.sum_eq_zero fun x _ => by simp [smWeak1P, hgen]).symm
    · rfl

private theorem smWeylGen1P_comm_hyper (P : SmParams) (g : Fin 12) (j : Fin 3) :
    (-Complex.I) • (smWeylGen1P g * smHyper1P P j - smHyper1P P j * smWeylGen1P g) = 0 := by
  ext u v
  rw [Matrix.smul_apply, Matrix.sub_apply, Matrix.zero_apply, smul_eq_mul,
    smMatter_mul_gen_diag _ _ (smWeylGen1P_gen_diag g) (smHyper1P_gen_diag P j),
    smMatter_mul_gen_diag _ _ (smHyper1P_gen_diag P j) (smWeylGen1P_gen_diag g)]
  by_cases hgen : u.1 = v.1
  · rw [if_pos hgen, if_pos hgen]
    suffices ∑ f : SmWeylField, ∑ s : Fin 2, smWeylGen1P g u (u.1, f, s) * smHyper1P P j (u.1, f, s) v =
        ∑ f : SmWeylField, ∑ s : Fin 2, smHyper1P P j u (u.1, f, s) * smWeylGen1P g (u.1, f, s) v by
      rw [this, sub_self, mul_zero]
    have hL : ∑ f : SmWeylField, ∑ s : Fin 2, smWeylGen1P g u (u.1, f, s) * smHyper1P P j (u.1, f, s) v =
        smWeylGen1P g u (u.1, v.2.1, u.2.2) * smHyper1P P j (u.1, v.2.1, u.2.2) v := by
      rw [Finset.sum_eq_single v.2.1]
      · rw [Finset.sum_eq_single u.2.2]
        · intro s' _ hs'; simp [smWeylGen1P, Ne.symm hs']
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro f _ hf; exact Finset.sum_eq_zero fun _ _ => by simp [smHyper1P, hf]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hR : ∑ f : SmWeylField, ∑ s : Fin 2, smHyper1P P j u (u.1, f, s) * smWeylGen1P g (u.1, f, s) v =
        smHyper1P P j u (u.1, u.2.1, v.2.2) * smWeylGen1P g (u.1, u.2.1, v.2.2) v := by
      rw [Finset.sum_eq_single u.2.1]
      · rw [Finset.sum_eq_single v.2.2]
        · intro s' _ hs'; simp [smWeylGen1P, hs']
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro f _ hf; exact Finset.sum_eq_zero fun _ _ => by simp [smHyper1P, Ne.symm hf]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hL, hR]
    by_cases hy : weylHypercharge u.2.1 = weylHypercharge v.2.1
    · simp only [smHyper1P, smWeylGen1P, hgen, hy, true_and, and_true, ite_true]; ring
    · have hz : smWeylGen1P g u (u.1, v.2.1, u.2.2) = 0 := by
        unfold smWeylGen1P; rw [if_pos ⟨rfl, rfl⟩]
        by_cases h1 : g.val < 8
        · rw [dif_pos h1]
          rcases hu : u.2.1 with ⟨_, _⟩ | _ | _ | _ | _ | _ <;>
            rcases hv : v.2.1 with ⟨_, _⟩ | _ | _ | _ | _ | _ <;>
            (simp [weylHypercharge, hu, hv] at hy ⊢; try norm_num at hy)
        · rw [dif_neg h1]
          by_cases h2 : g.val < 11
          · rw [dif_pos h2]
            rcases hu : u.2.1 with ⟨_, _⟩ | _ | _ | _ | _ | _ <;>
              rcases hv : v.2.1 with ⟨_, _⟩ | _ | _ | _ | _ | _ <;>
              (simp [weylHypercharge, hu, hv] at hy ⊢; try norm_num at hy)
          · rw [dif_neg h2]
            have hne : u.2.1 ≠ v.2.1 := fun h => hy (congrArg weylHypercharge h)
            simp [hne]
      have hz2 : smWeylGen1P g (u.1, u.2.1, v.2.2) v = 0 := by
        unfold smWeylGen1P at hz ⊢; simp only [hgen, true_and, and_true, ite_true] at hz ⊢; exact hz
      rw [hz, hz2, zero_mul, mul_zero]
  · rw [if_neg hgen, if_neg hgen, sub_self, mul_zero]

/-- **Global `SU(3)_C × SU(2)_L × U(1)_Y` covariance of `smQuatYukawaRaw`.** -/
private theorem smWeylGen1P_comm_yukawaRaw (Y : SmYukawaData) (g : Fin 12) (a : Fin 4) :
    (-Complex.I) • (smWeylGen1P g * smQuatYukawaRaw Y a - smQuatYukawaRaw Y a * smWeylGen1P g) =
      if hg : g.val < 8 then 0
      else if hg2 : g.val < 11 then
        ∑ b : Fin 4, ((-smQuatTgen ⟨g.val - 8, by omega⟩ b a : ℝ) : ℂ) • smQuatYukawaRaw Y b
      else
        ∑ b : Fin 4, ((smQuatYgen b a : ℝ) : ℂ) • smQuatYukawaRaw Y b := by
  ext u v
  by_cases hspin : u.2.2 = v.2.2
  · have hL : (smWeylGen1P g * smQuatYukawaRaw Y a) u v =
        ∑ f : SmWeylField, smWeylGen1P g u (u.1, f, u.2.2) * smQuatYukawaRaw Y a (u.1, f, u.2.2) v := by
      rw [Matrix.mul_apply]
      trans ∑ x : Fin 3, ∑ f : SmWeylField, ∑ s : Fin 2,
          smWeylGen1P g u (x, f, s) * smQuatYukawaRaw Y a (x, f, s) v
      · exact Fintype.sum_prod_type _ |>.trans (Finset.sum_congr rfl fun _ _ => Fintype.sum_prod_type _)
      rw [Finset.sum_eq_single u.1]
      · refine Finset.sum_congr rfl fun f _ => ?_
        rw [Finset.sum_eq_single u.2.2]
        · intro s _ hs; simp [smWeylGen1P, Ne.symm hs]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro x _ hx; exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by
          simp [smWeylGen1P, Ne.symm hx]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hR : (smQuatYukawaRaw Y a * smWeylGen1P g) u v =
        ∑ f : SmWeylField, smQuatYukawaRaw Y a u (v.1, f, v.2.2) * smWeylGen1P g (v.1, f, v.2.2) v := by
      rw [Matrix.mul_apply]
      trans ∑ x : Fin 3, ∑ f : SmWeylField, ∑ s : Fin 2,
          smQuatYukawaRaw Y a u (x, f, s) * smWeylGen1P g (x, f, s) v
      · exact Fintype.sum_prod_type _ |>.trans (Finset.sum_congr rfl fun _ _ => Fintype.sum_prod_type _)
      rw [Finset.sum_eq_single v.1]
      · refine Finset.sum_congr rfl fun f _ => ?_
        rw [Finset.sum_eq_single v.2.2]
        · intro s _ hs; simp [smWeylGen1P, hs]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro x _ hx; exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by
          simp [smWeylGen1P, hx]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, hL, hR,
      smWeylField_sum_split, smWeylField_sum_split]
    have hleft_eq : ∀ (m : Fin 3) (s : Fin 2) (k : Fin 2),
        (-Complex.I) * (∑ s' : Fin 2, su2gen m s s' * smQuatHiggsGen a s' k) =
          ∑ b : Fin 4, ((-smQuatTgen m b a : ℝ) : ℂ) * smQuatHiggsGen b s k := fun m s k => by
      have h := congrFun (congrFun (smQuatHiggsGen_mul_left m a) s) k
      simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul] at h
      calc (-Complex.I) * (∑ s' : Fin 2, su2gen m s s' * smQuatHiggsGen a s' k)
          = -((∑ s' : Fin 2, (Complex.I * su2gen m s s') * smQuatHiggsGen a s' k)) := by
              simp only [Fin.sum_univ_two]; ring
        _ = -(∑ b : Fin 4, ((smQuatTgen m b a : ℝ) : ℂ) * smQuatHiggsGen b s k) := by rw [h]
        _ = ∑ b : Fin 4, ((-smQuatTgen m b a : ℝ) : ℂ) * smQuatHiggsGen b s k := by
              rw [← Finset.sum_neg_distrib]
              exact Finset.sum_congr rfl fun b _ => by push_cast; ring
    have hright_eq : ∀ (s : Fin 2) (k : Fin 2),
        (-Complex.I) * ((if k = 0 then (-(1 / 2 : ℝ) : ℂ) else (1 / 2 : ℝ)) * smQuatHiggsGen a s k) =
          ∑ b : Fin 4, ((smQuatYgen b a : ℝ) : ℂ) * smQuatHiggsGen b s k := fun s k => by
      have h := congrFun (congrFun (smQuatHiggsGen_mul_right a) s) k
      simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul,
        Fin.sum_univ_two] at h
      rw [← h]
      fin_cases k <;> simp [su2gen, pauli] <;> ring
    by_cases hg : g.val < 8
    · rw [dif_pos hg, Matrix.zero_apply]
      rcases hu : u.2.1 with ⟨c₁, s₁⟩ | c₁ | c₁ | s₁ | _ | _ <;>
        rcases hv : v.2.1 with ⟨c₂, s₂⟩ | c₂ | c₂ | s₂ | _ | _ <;>
        simp [smWeylGen1P, smQuatYukawaRaw, hg, hu, hv, hspin]
      all_goals ring
    · rw [dif_neg hg]
      by_cases hg2 : g.val < 11
      · rw [dif_pos hg2, Matrix.sum_apply]
        simp only [Matrix.smul_apply, smul_eq_mul]
        rcases hu : u.2.1 with ⟨c₁, s₁⟩ | c₁ | c₁ | s₁ | _ | _ <;>
          rcases hv : v.2.1 with ⟨c₂, s₂⟩ | c₂ | c₂ | s₂ | _ | _ <;>
          simp [smWeylGen1P, smQuatYukawaRaw, hg, hg2, hu, hv, hspin]
        · by_cases hc : c₁ = c₂
          · subst hc
            have h := hleft_eq ⟨g.val - 8, by omega⟩ s₁ 0
            simp only [if_true, Fin.sum_univ_two, Fin.sum_univ_four, Complex.ofReal_neg] at h ⊢
            linear_combination Y.Yu u.1 v.1 * h
          · simp [hc]
        · by_cases hc : c₁ = c₂
          · subst hc
            have h := hleft_eq ⟨g.val - 8, by omega⟩ s₁ 1
            simp only [if_true, Fin.sum_univ_two, Fin.sum_univ_four, Complex.ofReal_neg] at h ⊢
            linear_combination Y.Yd u.1 v.1 * h
          · simp [hc]
        · have h := hleft_eq ⟨g.val - 8, by omega⟩ s₁ 1
          simp only [Fin.sum_univ_two, Fin.sum_univ_four, Complex.ofReal_neg] at h ⊢
          linear_combination -Y.Ye u.1 v.1 * h
        · have h := hleft_eq ⟨g.val - 8, by omega⟩ s₁ 0
          simp only [Fin.sum_univ_two, Fin.sum_univ_four, Complex.ofReal_neg] at h ⊢
          linear_combination -Y.Ynu u.1 v.1 * h
      · rw [dif_neg hg2, Matrix.sum_apply]
        simp only [Matrix.smul_apply, smul_eq_mul]
        rcases hu : u.2.1 with ⟨c₁, s₁⟩ | c₁ | c₁ | s₁ | _ | _ <;>
          rcases hv : v.2.1 with ⟨c₂, s₂⟩ | c₂ | c₂ | s₂ | _ | _ <;>
          simp [smWeylGen1P, smQuatYukawaRaw, weylHypercharge, hg, hg2, hu, hv, hspin]
        · by_cases hc : c₁ = c₂
          · subst hc
            have h := hright_eq s₁ 0
            simp only [if_true, Fin.sum_univ_four] at h ⊢
            push_cast at h ⊢
            fin_cases s₁ <;>
            · dsimp only at h ⊢
              simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, true_and, if_true, if_false,
                one_ne_zero, zero_ne_one] at h ⊢
              linear_combination Y.Yu u.1 v.1 * h
          · simp [hc]
        · by_cases hc : c₁ = c₂
          · subst hc
            have h := hright_eq s₁ 1
            simp only [if_true, if_false, Fin.sum_univ_four] at h ⊢
            push_cast at h ⊢
            fin_cases s₁ <;>
            · dsimp only at h ⊢
              simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, true_and, if_true, if_false,
                one_ne_zero, zero_ne_one] at h ⊢
              linear_combination Y.Yd u.1 v.1 * h
          · simp [hc]
        · have h := hright_eq s₁ 1
          simp only [if_false, Fin.sum_univ_four] at h ⊢
          push_cast at h ⊢
          fin_cases s₁ <;>
          · dsimp only at h ⊢
            simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, true_and, if_true, if_false,
              one_ne_zero, zero_ne_one] at h ⊢
            linear_combination Y.Ye u.1 v.1 * h
        · have h := hright_eq s₁ 0
          simp only [if_true, Fin.sum_univ_four] at h ⊢
          push_cast at h ⊢
          fin_cases s₁ <;>
          · dsimp only at h ⊢
            simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, true_and, if_true, if_false,
              one_ne_zero, zero_ne_one] at h ⊢
            linear_combination Y.Ynu u.1 v.1 * h
  · have hzL : (smWeylGen1P g * smQuatYukawaRaw Y a) u v = 0 := by
      rw [Matrix.mul_apply]; exact Finset.sum_eq_zero fun z _ => by
        by_cases h : u.2.2 = z.2.2
        · simp [smQuatYukawaRaw, show z.2.2 ≠ v.2.2 from fun hs => hspin (h.trans hs)]
        · simp [smWeylGen1P, h]
    have hzR : (smQuatYukawaRaw Y a * smWeylGen1P g) u v = 0 := by
      rw [Matrix.mul_apply]; exact Finset.sum_eq_zero fun z _ => by
        by_cases h : u.2.2 = z.2.2
        · simp [smWeylGen1P, show z.2.2 ≠ v.2.2 from fun hs => hspin (h.trans hs)]
        · simp [smQuatYukawaRaw, h]
    rw [Matrix.smul_apply, Matrix.sub_apply, hzL, hzR, sub_self, smul_zero]
    split_ifs <;> simp [Matrix.sum_apply, Matrix.smul_apply, smQuatYukawaRaw, hspin]

private theorem smWeylGen1P_comm_yukawa (Y : SmYukawaData) (g : Fin 12) (a : Fin 4) :
    (-Complex.I) • (smWeylGen1P g * smQuatYukawa1P Y a - smQuatYukawa1P Y a * smWeylGen1P g) =
      if hg : g.val < 8 then 0
      else if hg2 : g.val < 11 then
        ∑ b : Fin 4, ((-smQuatTgen ⟨g.val - 8, by omega⟩ b a : ℝ) : ℂ) • smQuatYukawa1P Y b
      else
        ∑ b : Fin 4, ((smQuatYgen b a : ℝ) : ℂ) • smQuatYukawa1P Y b := by
  have hraw := smWeylGen1P_comm_yukawaRaw Y g a
  have hdag : (-Complex.I) •
      (smWeylGen1P g * (smQuatYukawaRaw Y a)ᴴ - (smQuatYukawaRaw Y a)ᴴ * smWeylGen1P g) =
      ((-Complex.I) • (smWeylGen1P g * smQuatYukawaRaw Y a -
        smQuatYukawaRaw Y a * smWeylGen1P g))ᴴ := by
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_mul, smWeylGen1P_hermitian]
    simp only [Complex.star_def, map_neg, Complex.conj_I, neg_neg]
    rw [show Complex.I • ((smQuatYukawaRaw Y a)ᴴ * smWeylGen1P g -
        smWeylGen1P g * (smQuatYukawaRaw Y a)ᴴ) =
      (-Complex.I) • (smWeylGen1P g * (smQuatYukawaRaw Y a)ᴴ -
        (smQuatYukawaRaw Y a)ᴴ * smWeylGen1P g) by
        rw [← neg_sub (smWeylGen1P g * (smQuatYukawaRaw Y a)ᴴ), smul_neg, neg_smul]]
  unfold smQuatYukawa1P
  have hsplit : (-Complex.I) •
      (smWeylGen1P g * (smQuatYukawaRaw Y a + (smQuatYukawaRaw Y a)ᴴ) -
        (smQuatYukawaRaw Y a + (smQuatYukawaRaw Y a)ᴴ) * smWeylGen1P g) =
      (-Complex.I) • (smWeylGen1P g * smQuatYukawaRaw Y a - smQuatYukawaRaw Y a * smWeylGen1P g) +
      (-Complex.I) • (smWeylGen1P g * (smQuatYukawaRaw Y a)ᴴ -
        (smQuatYukawaRaw Y a)ᴴ * smWeylGen1P g) := by
    rw [mul_add, add_mul, ← smul_add]; congr 1; abel
  rw [hsplit, hdag, hraw]
  split_ifs with hg hg2
  · simp
  · rw [Matrix.conjTranspose_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Matrix.conjTranspose_smul, show star (((-smQuatTgen ⟨g.val - 8, by omega⟩ b a : ℝ) : ℂ)) =
        ((-smQuatTgen ⟨g.val - 8, by omega⟩ b a : ℝ) : ℂ) from Complex.conj_ofReal _, ← smul_add]
  · rw [Matrix.conjTranspose_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Matrix.conjTranspose_smul, show star (((smQuatYgen b a : ℝ) : ℂ)) =
        ((smQuatYgen b a : ℝ) : ℂ) from Complex.conj_ofReal _, ← smul_add]

/-- **One-particle Lie bracket generator matrix** `d/dt|_0 smWeylBosMat g t (smQCoord l) (smQCoord m)`. -/
def smWeylFieldDeriv (g : Fin 12) (l m : Fin 40) : ℝ :=
  if hg : g.val < 8 then
    if hml : m.val < 24 ∧ l.val < 24 ∧ m.val % 3 = l.val % 3 then
      -adMat su3GaugeAlgebra ⟨g.val, hg⟩ ⟨l.val / 3, by omega⟩ ⟨m.val / 3, by omega⟩
    else 0
  else if hg2 : g.val < 11 then
    if hml : 24 ≤ m.val ∧ m.val < 33 ∧ 24 ≤ l.val ∧ l.val < 33 ∧
        (m.val - 24) % 3 = (l.val - 24) % 3 then
      -adMat su2GaugeAlgebra ⟨g.val - 8, by omega⟩
        ⟨(l.val - 24) / 3, by omega⟩ ⟨(m.val - 24) / 3, by omega⟩
    else if hφ : 36 ≤ m.val ∧ 36 ≤ l.val then
      -smQuatTgen ⟨g.val - 8, by omega⟩ ⟨l.val - 36, by omega⟩ ⟨m.val - 36, by omega⟩
    else 0
  else
    if hφ : 36 ≤ m.val ∧ 36 ≤ l.val then
      smQuatYgen ⟨l.val - 36, by omega⟩ ⟨m.val - 36, by omega⟩
    else 0

theorem smWeylGen1P_comm_field (P : SmParams) (Y : SmYukawaData) (g : Fin 12) (m : Fin 40) :
    (-Complex.I) • (smWeylGen1P g * smQuatField1P P Y m - smQuatField1P P Y m * smWeylGen1P g) =
      ∑ l : Fin 40, (smWeylFieldDeriv g l m : ℂ) • smQuatField1P P Y l := by
  unfold smQuatField1P
  split_ifs with h1 h2 h3
  · rw [smWeylGen1P_comm_gluon P g _ _]
    by_cases hg : g.val < 8
    · rw [dif_pos hg]
      symm
      let emb : Fin 8 → Fin 40 := fun b => ⟨3 * b.val + m.val % 3, by omega⟩
      have hemb_inj : Function.Injective emb := fun b₁ b₂ h =>
        Fin.ext (by have := congrArg Fin.val h; dsimp [emb] at this; omega)
      rw [← Finset.sum_subset (s₁ := Finset.univ.image emb) (Finset.subset_univ _)]
      · rw [Finset.sum_image (fun a _ b _ h => hemb_inj h)]
        refine Finset.sum_congr rfl fun b _ => ?_
        have hlt : (emb b).val < 24 := by dsimp [emb]; omega
        have hmod : (emb b).val % 3 = m.val % 3 := by dsimp [emb]; omega
        have hdiv : (emb b).val / 3 = b.val := by dsimp [emb]; omega
        simp [smWeylFieldDeriv, hg, h1, hlt, hmod, hdiv]
      · intro l _ hl
        by_cases hlt : l.val < 24
        · by_cases hmod : m.val % 3 = l.val % 3
          · exfalso; apply hl
            refine Finset.mem_image.mpr ⟨⟨l.val / 3, by omega⟩, Finset.mem_univ _, ?_⟩
            exact Fin.ext (by dsimp [emb]; omega)
          · simp [smWeylFieldDeriv, hg, h1, hlt, hmod]
        · simp [smWeylFieldDeriv, hg, h1, hlt]
    · rw [dif_neg hg]; symm
      refine Finset.sum_eq_zero fun l _ => ?_
      have hz : smWeylFieldDeriv g l m = 0 := by
        unfold smWeylFieldDeriv; rw [dif_neg hg]
        split_ifs <;> try rfl
        all_goals omega
      simp [hz]
  · rw [smWeylGen1P_comm_weak P g _ _]
    by_cases hg : 8 ≤ g.val ∧ g.val < 11
    · have hg1 : ¬ g.val < 8 := by omega
      have hg2 : g.val < 11 := hg.2
      rw [dif_pos hg]; symm
      let emb : Fin 3 → Fin 40 := fun n => ⟨24 + 3 * n.val + (m.val - 24) % 3, by omega⟩
      have hemb_inj : Function.Injective emb := fun a b h =>
        Fin.ext (by have := congrArg Fin.val h; dsimp [emb] at this; omega)
      rw [← Finset.sum_subset (s₁ := Finset.univ.image emb) (Finset.subset_univ _)]
      · rw [Finset.sum_image (fun a _ b _ h => hemb_inj h)]
        refine Finset.sum_congr rfl fun n _ => ?_
        have hge : 24 ≤ (emb n).val := by dsimp [emb]; omega
        have hlt : (emb n).val < 33 := by dsimp [emb]; omega
        have hnot24 : ¬ (emb n).val < 24 := by omega
        have hmod : ((emb n).val - 24) % 3 = (m.val - 24) % 3 := by dsimp [emb]; omega
        have hdiv : ((emb n).val - 24) / 3 = n.val := by dsimp [emb]; omega
        simp [smWeylFieldDeriv, hg1, hg2, show 24 ≤ m.val by omega, h2, hge, hlt, hnot24, hmod, hdiv]
      · intro l _ hl
        by_cases hlt : 24 ≤ l.val ∧ l.val < 33
        · by_cases hmod : (m.val - 24) % 3 = (l.val - 24) % 3
          · exfalso; apply hl
            refine Finset.mem_image.mpr ⟨⟨(l.val - 24) / 3, by omega⟩, Finset.mem_univ _, ?_⟩
            exact Fin.ext (by dsimp [emb]; omega)
          · simp [smWeylFieldDeriv, hg1, hg2, show 24 ≤ m.val by omega, h2, hlt.1, hlt.2, hmod,
              show ¬ (36 ≤ m.val ∧ 36 ≤ l.val) by omega]
        · have hz : smWeylFieldDeriv g l m = 0 := by
            unfold smWeylFieldDeriv; rw [dif_neg hg1, dif_pos hg2]
            rw [dif_neg (fun hh => hlt ⟨hh.2.2.1, hh.2.2.2.1⟩), dif_neg (by omega)]
          simp [hz]
    · rw [dif_neg hg]; symm
      refine Finset.sum_eq_zero fun l _ => ?_
      have hz : smWeylFieldDeriv g l m = 0 := by
        unfold smWeylFieldDeriv; split_ifs <;> try rfl
        all_goals omega
      simp [hz]
  · rw [smWeylGen1P_comm_hyper P g _]; symm
    refine Finset.sum_eq_zero fun l _ => ?_
    have hz : smWeylFieldDeriv g l m = 0 := by
      unfold smWeylFieldDeriv; split_ifs <;> try rfl
      all_goals omega
    simp [hz]
  · rw [smWeylGen1P_comm_yukawa Y g _]; symm
    let emb : Fin 4 → Fin 40 := fun b => ⟨36 + b.val, by omega⟩
    have hemb_inj : Function.Injective emb := fun a b h =>
      Fin.ext (by have := congrArg Fin.val h; dsimp [emb] at this; omega)
    rw [← Finset.sum_subset (s₁ := Finset.univ.image emb) (Finset.subset_univ _)]
    · rw [Finset.sum_image (fun a _ b _ h => hemb_inj h)]
      by_cases hg : g.val < 8
      · rw [dif_pos hg]
        refine Finset.sum_eq_zero fun b _ => ?_
        have h1' : ¬ (emb b).val < 24 := by dsimp [emb]; omega
        have h2' : ¬ (emb b).val < 33 := by dsimp [emb]; omega
        have h3' : ¬ (emb b).val < 36 := by dsimp [emb]; omega
        have hz : smWeylFieldDeriv g (emb b) m = 0 := by
          unfold smWeylFieldDeriv; simp [hg, show ¬ m.val < 24 by omega, h1']
        simp [hz]
      · by_cases hg2 : g.val < 11
        · rw [dif_neg hg, dif_pos hg2]
          refine Finset.sum_congr rfl fun b _ => ?_
          have hge : 36 ≤ (emb b).val := by dsimp [emb]; omega
          have hsub : (emb b).val - 36 = b.val := by dsimp [emb]; omega
          have h1' : ¬ (emb b).val < 24 := by omega
          have h2' : ¬ (emb b).val < 33 := by omega
          have h3' : ¬ (emb b).val < 36 := by omega
          simp only [h1', h2', h3', dite_false, hsub]
          congr 1; unfold smWeylFieldDeriv
          simp [hg, hg2, show ¬ m.val < 33 by omega, show 36 ≤ m.val by omega, hge, hsub]
        · rw [dif_neg hg, dif_neg hg2]
          refine Finset.sum_congr rfl fun b _ => ?_
          have hge : 36 ≤ (emb b).val := by dsimp [emb]; omega
          have hsub : (emb b).val - 36 = b.val := by dsimp [emb]; omega
          have h1' : ¬ (emb b).val < 24 := by omega
          have h2' : ¬ (emb b).val < 33 := by omega
          have h3' : ¬ (emb b).val < 36 := by omega
          simp only [h1', h2', h3', dite_false, hsub]
          congr 1; unfold smWeylFieldDeriv
          simp [hg, hg2, show 36 ≤ m.val by omega, hge, hsub]
    · intro l _ hl
      have hl' : ¬ 36 ≤ l.val := fun hge => hl <| Finset.mem_image.mpr
        ⟨⟨l.val - 36, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp [emb]; omega)⟩
      have hz : smWeylFieldDeriv g l m = 0 := by
        unfold smWeylFieldDeriv; split_ifs <;> try rfl
        all_goals omega
      simp [hz]

/-- Derivative of the bosonic `40 × 40` Q-block matrix `smWeylBosMat g t (smQCoord l) (smQCoord m)`. -/
private theorem smWeylBosMat_Q_hasDerivAt (g : Fin 12) (l m : Fin 40) (t : ℝ) :
    HasDerivAt (fun s => smWeylBosMat g s (smQCoord l) (smQCoord m))
      (∑ r : Fin 40, smWeylBosMat g t (smQCoord l) (smQCoord r) * smWeylFieldDeriv g r m) t := by
  -- Use `M(s) = O_Q(s)`, `M'(s) = M(s) * D` where `D_{r,m} = smWeylFieldDeriv g r m`
  have hQ_block : ∀ (s : ℝ) (r c : Fin 40),
      smWeylBosMat g s (smQCoord r) (smQCoord c) =
      if hr1 : r.val < 24 then
        if hc1 : c.val < 24 ∧ r.val % 3 = c.val % 3 then
          smBosColorBlock g s ⟨r.val / 3, by omega⟩ ⟨c.val / 3, by omega⟩
        else 0
      else if hr2 : r.val < 33 then
        if hc2 : 24 ≤ c.val ∧ c.val < 33 ∧ (r.val - 24) % 3 = (c.val - 24) % 3 then
          smBosWeakBlock g s ⟨(r.val - 24) / 3, by omega⟩ ⟨(c.val - 24) / 3, by omega⟩
        else 0
      else if r.val < 36 then
        if r = c then 1 else 0
      else
        if 36 ≤ c.val then
          smBosPhiBlock g s ⟨r.val - 36, by omega⟩ ⟨c.val - 36, by omega⟩
        else 0 := by
    intro s r c
    by_cases hr1 : r.val < 24
    · have hreq : smQCoord r = smGCoord ⟨r.val / 3, by omega⟩ ⟨r.val % 3, by omega⟩ :=
        Fin.ext (by dsimp [smQCoord, smGCoord]; omega)
      rw [dif_pos hr1, hreq]
      by_cases hc1 : c.val < 24
      · have hceq : smQCoord c = smGCoord ⟨c.val / 3, by omega⟩ ⟨c.val % 3, by omega⟩ :=
          Fin.ext (by dsimp [smQCoord, smGCoord]; omega)
        rw [hceq, smWeylBosMat_G_G]
        by_cases hmod : r.val % 3 = c.val % 3
        · simp [hc1, hmod, Fin.ext_iff]
        · simp [hc1, hmod, Fin.ext_iff]
      · rw [smWeylBosMat_off_G g s _ _ (by dsimp [smQCoord]; omega)]
        simp [hc1]
    · by_cases hr2 : r.val < 33
      · have hreq : smQCoord r = smWCoord ⟨(r.val - 24) / 3, by omega⟩ ⟨(r.val - 24) % 3, by omega⟩ :=
          Fin.ext (by dsimp [smQCoord, smWCoord]; omega)
        rw [dif_neg hr1, dif_pos hr2, hreq]
        by_cases hc2 : 24 ≤ c.val ∧ c.val < 33
        · have hceq : smQCoord c = smWCoord ⟨(c.val - 24) / 3, by omega⟩ ⟨(c.val - 24) % 3, by omega⟩ :=
            Fin.ext (by dsimp [smQCoord, smWCoord]; omega)
          rw [hceq, smWeylBosMat_W_W]
          by_cases hmod : (r.val - 24) % 3 = (c.val - 24) % 3
          · simp [hc2.1, hc2.2, hmod, Fin.ext_iff]
          · simp [hc2.1, hc2.2, hmod, Fin.ext_iff]
        · rw [smWeylBosMat_off_W g s _ _ (by dsimp [smQCoord]; omega)]
          rw [dif_neg (fun hh => hc2 ⟨hh.1, hh.2.1⟩)]
      · by_cases hr3 : r.val < 36
        · have hreq : smQCoord r = smBCoord ⟨r.val - 33, by omega⟩ :=
            Fin.ext (by dsimp [smQCoord, smBCoord]; omega)
          rw [dif_neg hr1, dif_neg hr2, if_pos hr3, hreq, smWeylBosMat_B_left]
          by_cases hrc : r = c
          · subst hrc; simp [hreq.symm]
          · simp [hrc, show smBCoord ⟨r.val - 33, by omega⟩ ≠ smQCoord c from
              fun h => hrc (smQCoord_injective (hreq.trans h))]
        · have hreq : smQCoord r = smPhiCoord ⟨r.val - 36, by omega⟩ :=
            Fin.ext (by dsimp [smQCoord, smPhiCoord]; omega)
          rw [dif_neg hr1, dif_neg hr2, if_neg hr3, hreq]
          by_cases hc3 : 36 ≤ c.val
          · have hceq : smQCoord c = smPhiCoord ⟨c.val - 36, by omega⟩ :=
              Fin.ext (by dsimp [smQCoord, smPhiCoord]; omega)
            rw [hceq, smWeylBosMat_Phi_Phi, if_pos hc3]
          · rw [smWeylBosMat_off_Phi g s _ (by dsimp [smQCoord]; omega), if_neg hc3]
  have hcol_d : ∀ (a b : Fin 8),
      HasDerivAt (fun s => smBosColorBlock g s a b)
        (if hg : g.val < 8 then
          -(adFlow su3GaugeAlgebra ⟨g.val, hg⟩ t * adMat su3GaugeAlgebra ⟨g.val, hg⟩) a b
         else 0) t := by
    intro a b; unfold smBosColorBlock
    split_ifs with hg
    · have h1 := adFlow_hasDerivAt_right su3GaugeAlgebra ⟨g.val, hg⟩ t
      exact (hasDerivAt_pi.mp (hasDerivAt_pi.mp h1 a)) b
    · exact hasDerivAt_const t _
  have hweak_d : ∀ (a b : Fin 3),
      HasDerivAt (fun s => smBosWeakBlock g s a b)
        (if hg : 8 ≤ g.val ∧ g.val < 11 then
          -(adFlow su2GaugeAlgebra ⟨g.val - 8, by omega⟩ t *
              adMat su2GaugeAlgebra ⟨g.val - 8, by omega⟩) a b
         else 0) t := by
    intro a b; unfold smBosWeakBlock
    split_ifs with hg
    · have h1 := adFlow_hasDerivAt_right su2GaugeAlgebra ⟨g.val - 8, by omega⟩ t
      exact (hasDerivAt_pi.mp (hasDerivAt_pi.mp h1 a)) b
    · exact hasDerivAt_const t _
  have hphi_d : ∀ (a b : Fin 4),
      HasDerivAt (fun s => smBosPhiBlock g s a b)
        (if hg : 8 ≤ g.val ∧ g.val < 11 then
          -(smPhiWeakFlow ⟨g.val - 8, by omega⟩ t * Matrix.of (smQuatTgen ⟨g.val - 8, by omega⟩)) a b
         else if g.val = 11 then
          (smPhiHyperFlow t * Matrix.of smQuatYgen) a b
         else 0) t := by
    intro a b; unfold smBosPhiBlock
    split_ifs with hg1 hg2
    · have h1 := hasDerivAt_exp_smul_const' (-(Matrix.of (smQuatTgen ⟨g.val - 8, by omega⟩))) t
      have hc : Commute (Matrix.of (smQuatTgen ⟨g.val - 8, by omega⟩))
          (smPhiWeakFlow ⟨g.val - 8, by omega⟩ t) :=
        Commute.exp_right ((Commute.refl _).smul_right (-t))
      have heq : (-(Matrix.of (smQuatTgen ⟨g.val - 8, by omega⟩))) *
            smPhiWeakFlow ⟨g.val - 8, by omega⟩ t =
          -(smPhiWeakFlow ⟨g.val - 8, by omega⟩ t *
            Matrix.of (smQuatTgen ⟨g.val - 8, by omega⟩)) := by rw [neg_mul, hc.eq]
      have hL : HasDerivAt (fun s => smPhiWeakFlow ⟨g.val - 8, by omega⟩ s)
          (-(smPhiWeakFlow ⟨g.val - 8, by omega⟩ t *
            Matrix.of (smQuatTgen ⟨g.val - 8, by omega⟩))) t := by
        convert h1 using 1
        · funext s; simp only [smPhiWeakFlow, smul_neg, neg_smul]
        · simpa only [smPhiWeakFlow, smul_neg, neg_smul] using heq.symm
      exact (hasDerivAt_pi.mp (hasDerivAt_pi.mp hL a)) b
    · have h1 := hasDerivAt_exp_smul_const' (Matrix.of smQuatYgen) t
      have hc : Commute (Matrix.of smQuatYgen) (smPhiHyperFlow t) :=
        Commute.exp_right ((Commute.refl _).smul_right t)
      have hL : HasDerivAt (fun s => smPhiHyperFlow s)
          (smPhiHyperFlow t * Matrix.of smQuatYgen) t := by
        convert h1 using 1
        exact hc.eq.symm
      exact (hasDerivAt_pi.mp (hasDerivAt_pi.mp hL a)) b
    · exact hasDerivAt_const t _
  have hfn : (fun s => smWeylBosMat g s (smQCoord l) (smQCoord m)) = _ :=
    funext fun s => hQ_block s l m
  rw [hfn]
  by_cases hl1 : l.val < 24
  · simp only [hl1, ite_true]
    by_cases hm1 : m.val < 24 ∧ l.val % 3 = m.val % 3
    · simp only [hm1.1, hm1.2, and_self, ite_true]
      convert hcol_d ⟨l.val / 3, by omega⟩ ⟨m.val / 3, by omega⟩ using 1
      by_cases hg : g.val < 8
      · rw [dif_pos hg, Matrix.mul_apply, ← Finset.sum_neg_distrib]
        let emb : Fin 8 → Fin 40 := fun k => ⟨3 * k.val + m.val % 3, by omega⟩
        have hemb_inj : Function.Injective emb := fun a b h =>
          Fin.ext (by have := congrArg Fin.val h; dsimp [emb] at this; omega)
        symm
        rw [← Finset.sum_subset (s₁ := Finset.univ.image emb) (Finset.subset_univ _)]
        · rw [Finset.sum_image (fun a _ b _ h => hemb_inj h)]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [hQ_block t l (emb k)]
          have hk1 : (emb k).val < 24 := by dsimp [emb]; omega
          have hk2 : (emb k).val % 3 = m.val % 3 := by dsimp [emb]; omega
          have hk3 : (emb k).val / 3 = k.val := by dsimp [emb]; omega
          simp [hl1, hk1, hk2, hk3, hm1.1, hm1.2, smWeylFieldDeriv, hg, smBosColorBlock]
        · intro r _ hr
          have hz : smWeylFieldDeriv g r m = 0 := by
            unfold smWeylFieldDeriv; rw [dif_pos hg]
            by_cases hcond : m.val < 24 ∧ r.val < 24 ∧ m.val % 3 = r.val % 3
            · exfalso; apply hr; exact Finset.mem_image.mpr
                ⟨⟨r.val / 3, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp [emb]; omega)⟩
            · rw [dif_neg hcond]
          simp [hz]
      · rw [dif_neg hg]
        refine Finset.sum_eq_zero fun r _ => ?_
        have hz : smWeylFieldDeriv g r m = 0 := by
          unfold smWeylFieldDeriv; rw [dif_neg hg]; split_ifs <;> try rfl
          all_goals omega
        simp [hz]
    · simp only [show ¬ (m.val < 24 ∧ l.val % 3 = m.val % 3) from hm1, ite_false]
      convert hasDerivAt_const t (0 : ℝ) using 1
      refine Finset.sum_eq_zero fun r _ => ?_
      rw [hQ_block t l r]
      by_cases hr : r.val < 24 ∧ l.val % 3 = r.val % 3
      · have hz : smWeylFieldDeriv g r m = 0 := by
          unfold smWeylFieldDeriv; split_ifs <;> try rfl
          all_goals omega
        simp [hl1, hr.1, hr.2, hz]
      · simp [hl1, hr]
  · by_cases hl2 : l.val < 33
    · simp only [hl1, hl2, ite_false, ite_true]
      by_cases hm2 : 24 ≤ m.val ∧ m.val < 33 ∧ (l.val - 24) % 3 = (m.val - 24) % 3
      · simp only [hm2.1, hm2.2.1, hm2.2.2, and_self, ite_true]
        convert hweak_d ⟨(l.val - 24) / 3, by omega⟩ ⟨(m.val - 24) / 3, by omega⟩ using 1
        by_cases hg : 8 ≤ g.val ∧ g.val < 11
        · have hg1 : ¬ g.val < 8 := by omega
          have hg2 : g.val < 11 := hg.2
          rw [dif_pos hg, Matrix.mul_apply, ← Finset.sum_neg_distrib]
          let emb : Fin 3 → Fin 40 := fun k => ⟨24 + 3 * k.val + (m.val - 24) % 3, by omega⟩
          have hemb_inj : Function.Injective emb := fun a b h =>
            Fin.ext (by have := congrArg Fin.val h; dsimp [emb] at this; omega)
          symm
          rw [← Finset.sum_subset (s₁ := Finset.univ.image emb) (Finset.subset_univ _)]
          · rw [Finset.sum_image (fun a _ b _ h => hemb_inj h)]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [hQ_block t l (emb k)]
            have hk1 : 24 ≤ (emb k).val := by dsimp [emb]; omega
            have hk2 : (emb k).val < 33 := by dsimp [emb]; omega
            have hk3 : ((emb k).val - 24) % 3 = (m.val - 24) % 3 := by dsimp [emb]; omega
            have hk4 : ((emb k).val - 24) / 3 = k.val := by dsimp [emb]; omega
            simp [hl1, hl2, hk1, hk2, hk3, hk4, hm2.1, hm2.2.1, hm2.2.2,
              smWeylFieldDeriv, hg1, hg2, smBosWeakBlock, hg]
          · intro r _ hr
            have hz : smWeylFieldDeriv g r m = 0 := by
              unfold smWeylFieldDeriv; rw [dif_neg hg1, dif_pos hg2]
              by_cases hcond : 24 ≤ m.val ∧ m.val < 33 ∧ 24 ≤ r.val ∧ r.val < 33 ∧
                  (m.val - 24) % 3 = (r.val - 24) % 3
              · exfalso; apply hr; exact Finset.mem_image.mpr
                  ⟨⟨(r.val - 24) / 3, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp [emb]; omega)⟩
              · rw [dif_neg hcond, dif_neg (by omega)]
            simp [hz]
        · rw [dif_neg hg]
          refine Finset.sum_eq_zero fun r _ => ?_
          have hz : smWeylFieldDeriv g r m = 0 := by
            unfold smWeylFieldDeriv; split_ifs <;> try rfl
            all_goals omega
          simp [hz]
      · simp only [show ¬ (24 ≤ m.val ∧ m.val < 33 ∧ (l.val - 24) % 3 = (m.val - 24) % 3) from hm2,
          ite_false]
        convert hasDerivAt_const t (0 : ℝ) using 1
        refine Finset.sum_eq_zero fun r _ => ?_
        rw [hQ_block t l r]
        by_cases hr : 24 ≤ r.val ∧ r.val < 33 ∧ (l.val - 24) % 3 = (r.val - 24) % 3
        · have hz : smWeylFieldDeriv g r m = 0 := by
            unfold smWeylFieldDeriv; split_ifs <;> try rfl
            all_goals omega
          simp [hl1, hl2, hr.1, hr.2.1, hr.2.2, hz]
        · rw [dif_neg hl1, dif_pos hl2, dif_neg hr, zero_mul]
    · by_cases hl3 : l.val < 36
      · simp only [hl1, hl2, hl3, dite_false, ite_true]
        convert hasDerivAt_const t (if l = m then (1 : ℝ) else 0) using 1
        refine Finset.sum_eq_zero fun r _ => ?_
        rw [hQ_block t l r, dif_neg hl1, dif_neg hl2, if_pos hl3]
        by_cases hlr : l = r
        · subst hlr
          have hz : smWeylFieldDeriv g l m = 0 := by
            unfold smWeylFieldDeriv; split_ifs <;> try rfl
            all_goals omega
          simp [hz]
        · simp [hlr]
      · simp only [hl1, hl2, hl3, dite_false, ite_false]
        by_cases hm3 : 36 ≤ m.val
        · simp only [hm3, ite_true]
          convert hphi_d ⟨l.val - 36, by omega⟩ ⟨m.val - 36, by omega⟩ using 1
          let emb : Fin 4 → Fin 40 := fun k => ⟨36 + k.val, by omega⟩
          have hemb_inj : Function.Injective emb := fun a b h =>
            Fin.ext (by have := congrArg Fin.val h; dsimp [emb] at this; omega)
          symm
          rw [← Finset.sum_subset (s₁ := Finset.univ.image emb) (Finset.subset_univ _)]
          · rw [Finset.sum_image (fun a _ b _ h => hemb_inj h)]
            by_cases hg1 : g.val < 8
            · rw [dif_neg (by omega), if_neg (by omega)]
              symm; refine Finset.sum_eq_zero fun k _ => ?_
              have hz : smWeylFieldDeriv g (emb k) m = 0 := by
                unfold smWeylFieldDeriv; rw [dif_pos hg1, dif_neg (by omega)]
              simp [hz]
            · by_cases hg2 : g.val < 11
              · rw [dif_pos ⟨by omega, hg2⟩, Matrix.mul_apply, ← Finset.sum_neg_distrib]
                refine Finset.sum_congr rfl fun k _ => ?_
                rw [hQ_block t l (emb k)]
                have hk1 : 36 ≤ (emb k).val := by dsimp [emb]; omega
                have hk2 : (emb k).val - 36 = k.val := by dsimp [emb]; omega
                simp [hl1, hl2, hl3, hk1, hk2, smWeylFieldDeriv, hg1, hg2, hm3,
                  show ¬ m.val < 33 by omega, smBosPhiBlock, show 8 ≤ g.val by omega]
              · have hg11 : g.val = 11 := by omega
                rw [dif_neg (by omega), if_pos hg11, Matrix.mul_apply]
                refine Finset.sum_congr rfl fun k _ => ?_
                rw [hQ_block t l (emb k)]
                have hk1 : 36 ≤ (emb k).val := by dsimp [emb]; omega
                have hk2 : (emb k).val - 36 = k.val := by dsimp [emb]; omega
                simp [hl1, hl2, hl3, hk1, hk2, smWeylFieldDeriv, hg1, hg2, hm3,
                  smBosPhiBlock, hg11]
          · intro r _ hr
            have hr' : ¬ 36 ≤ r.val := fun hge => hr <| Finset.mem_image.mpr
              ⟨⟨r.val - 36, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp [emb]; omega)⟩
            rw [hQ_block t l r, dif_neg hl1, dif_neg hl2, if_neg hl3, if_neg hr', zero_mul]
        · simp only [hm3, ite_false]
          convert hasDerivAt_const t (0 : ℝ) using 1
          refine Finset.sum_eq_zero fun r _ => ?_
          rw [hQ_block t l r, dif_neg hl1, dif_neg hl2, if_neg hl3]
          by_cases hr : 36 ≤ r.val
          · have hz : smWeylFieldDeriv g r m = 0 := by
              unfold smWeylFieldDeriv; split_ifs <;> try rfl
              all_goals omega
            simp [hr, hz]
          · simp [hr]

/-- **One-particle fermionic unitary group** `exp(-i t G_g)` on `SmMatterIndex`. -/
def smWeylGen1PExp (g : Fin 12) (t : ℝ) : Matrix SmMatterIndex SmMatterIndex ℂ :=
  NormedSpace.exp ((-Complex.I * (t : ℂ)) • smWeylGen1P g)

private theorem smWeylGen1PExp_add (g : Fin 12) (s t : ℝ) :
    smWeylGen1PExp g s * smWeylGen1PExp g t = smWeylGen1PExp g (s + t) := by
  have hc : Commute ((-Complex.I * (s : ℂ)) • smWeylGen1P g)
      ((-Complex.I * (t : ℂ)) • smWeylGen1P g) :=
    ((Commute.refl _).smul_left _).smul_right _
  simp only [smWeylGen1PExp, ← NormedSpace.exp_add_of_commute hc, ← add_smul]
  congr 1; push_cast; ring

private theorem smWeylGen1PExp_zero (g : Fin 12) : smWeylGen1PExp g 0 = 1 := by
  simp [smWeylGen1PExp]

private theorem smWeylGen1PExp_hasDerivAt (g : Fin 12) (t : ℝ) :
    HasDerivAt (fun s => smWeylGen1PExp g s)
      (((-Complex.I) • smWeylGen1P g) * smWeylGen1PExp g t) t := by
  have h1 := hasDerivAt_exp_smul_const' ((-Complex.I) • smWeylGen1P g) t
  have hsc : ∀ s : ℝ, ((-Complex.I * (s : ℂ)) • smWeylGen1P g) =
      s • ((-Complex.I) • smWeylGen1P g) := fun s => by
    change ((-Complex.I * (s : ℂ)) • smWeylGen1P g) =
      (s : ℂ) • ((-Complex.I) • smWeylGen1P g)
    rw [smul_smul, mul_comm]
  convert h1 using 1
  · funext s; exact congrArg NormedSpace.exp (hsc s)
  · exact congrArg (fun X => ((-Complex.I) • smWeylGen1P g) * NormedSpace.exp X) (hsc t)

private theorem smWeylGen1PExp_conj_const {g : Fin 12} {M : Matrix SmMatterIndex SmMatterIndex ℂ}
    (hc : smWeylGen1P g * M - M * smWeylGen1P g = 0) (t : ℝ) :
    smWeylGen1PExp g t * M * smWeylGen1PExp g (-t) = M := by
  have hcomm : Commute (smWeylGen1P g) M := sub_eq_zero.mp hc
  have hce : Commute (smWeylGen1PExp g t) M :=
    Commute.exp_left (hcomm.smul_left (-Complex.I * (t : ℂ)))
  rw [hce.eq, mul_assoc, smWeylGen1PExp_add, add_neg_cancel, smWeylGen1PExp_zero, mul_one]

/-- **One-particle covariance of all 3 Dirac matrices.** -/
theorem smWeylGen1PExp_conj_dirac (g : Fin 12) (j : Fin 3) (t : ℝ) :
    smWeylGen1PExp g t * smDirac1P j * smWeylGen1PExp g (-t) = smDirac1P j :=
  smWeylGen1PExp_conj_const (smWeylGen1P_comm_dirac g j) t

private theorem smWeylBosMat_Q_deriv_comm (g : Fin 12) (l m : Fin 40) (t : ℝ) :
    ∑ r : Fin 40, smWeylBosMat g t (smQCoord l) (smQCoord r) * smWeylFieldDeriv g r m =
    ∑ r : Fin 40, smWeylFieldDeriv g l r * smWeylBosMat g t (smQCoord r) (smQCoord m) := by
  have hQ_mul : ∀ (s u : ℝ) (a b : Fin 40),
      ∑ r : Fin 40, smWeylBosMat g s (smQCoord a) (smQCoord r) *
        smWeylBosMat g u (smQCoord r) (smQCoord b) =
      smWeylBosMat g (s + u) (smQCoord a) (smQCoord b) := by
    intro s u a b
    have h1 := congrFun (congrFun (smWeylBosMat_add g s u) (smQCoord a)) (smQCoord b)
    rw [Matrix.mul_apply, fin43_sum_split] at h1
    have hk : ∑ i : Fin 3, smWeylBosMat g s (smQCoord a) (smKCoord i) *
        smWeylBosMat g u (smKCoord i) (smQCoord b) = 0 :=
      Finset.sum_eq_zero fun i _ => by
        rw [smWeylBosMat_k_left, if_neg (smKCoord_ne_smQCoord i b), mul_zero]
    rw [hk, zero_add] at h1
    rw [fin40_sum_split]
    have hW : (∑ m' : Fin 3, ∑ j' : Fin 3,
          smWeylBosMat g s (smQCoord a) (smQCoord ⟨24 + 3 * m'.val + j'.val, by omega⟩) *
            smWeylBosMat g u (smQCoord ⟨24 + 3 * m'.val + j'.val, by omega⟩) (smQCoord b)) =
        ∑ m' : Fin 3, ∑ j' : Fin 3,
          smWeylBosMat g s (smQCoord a) (smWCoord m' j') *
            smWeylBosMat g u (smWCoord m' j') (smQCoord b) :=
      Finset.sum_congr rfl fun m' _ => Finset.sum_congr rfl fun j' _ => by
        rw [← smWCoord_eq_smQCoord]
    have hW2 : (∑ m' : Fin 3, ∑ j' : Fin 3,
          smWeylBosMat g s (smQCoord a) (smQCoord ⟨24 + (3 * m'.val + j'.val), by omega⟩) *
            smWeylBosMat g u (smQCoord ⟨24 + (3 * m'.val + j'.val), by omega⟩) (smQCoord b)) =
        ∑ m' : Fin 3, ∑ j' : Fin 3,
          smWeylBosMat g s (smQCoord a) (smWCoord m' j') *
            smWeylBosMat g u (smWCoord m' j') (smQCoord b) :=
      Finset.sum_congr rfl fun m' _ => Finset.sum_congr rfl fun j' _ => by
        have hw : smWCoord m' j' = smQCoord ⟨24 + (3 * m'.val + j'.val), by omega⟩ :=
          Fin.ext (by dsimp [smWCoord, smQCoord]; omega)
        rw [hw]
    simp only [← smGCoord_eq_smQCoord, ← smBCoord_eq_smQCoord, ← smPhiCoord_eq_smQCoord, hW2]
    simpa only [add_assoc] using h1
  have hD0 : ∀ (a b : Fin 40),
      HasDerivAt (fun s => smWeylBosMat g s (smQCoord a) (smQCoord b))
        (smWeylFieldDeriv g a b) 0 := fun a b => by
    have h0 := smWeylBosMat_Q_hasDerivAt g a b 0
    convert h0 using 1
    rw [Finset.sum_eq_single a]
    · simp [smWeylBosMat_zero, Matrix.one_apply]
    · intro r _ hr; simp [smWeylBosMat_zero, Matrix.one_apply, smQCoord_injective.eq_iff, Ne.symm hr]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hL : HasDerivAt (fun s => smWeylBosMat g (t + s) (smQCoord l) (smQCoord m))
      (∑ r : Fin 40, smWeylBosMat g t (smQCoord l) (smQCoord r) * smWeylFieldDeriv g r m) 0 := by
    have hfn : (fun s => smWeylBosMat g (t + s) (smQCoord l) (smQCoord m)) =
        fun s => ∑ r : Fin 40, smWeylBosMat g t (smQCoord l) (smQCoord r) *
          smWeylBosMat g s (smQCoord r) (smQCoord m) := funext fun s => (hQ_mul t s l m).symm
    rw [hfn]
    exact HasDerivAt.fun_sum fun r _ => (hD0 r m).const_mul _
  have hR : HasDerivAt (fun s => smWeylBosMat g (s + t) (smQCoord l) (smQCoord m))
      (∑ r : Fin 40, smWeylFieldDeriv g l r * smWeylBosMat g t (smQCoord r) (smQCoord m)) 0 := by
    have hfn : (fun s => smWeylBosMat g (s + t) (smQCoord l) (smQCoord m)) =
        fun s => ∑ r : Fin 40, smWeylBosMat g s (smQCoord l) (smQCoord r) *
          smWeylBosMat g t (smQCoord r) (smQCoord m) := funext fun s => (hQ_mul s t l m).symm
    rw [hfn]
    exact HasDerivAt.fun_sum fun r _ => (hD0 l r).mul_const _
  have heq : (fun s => smWeylBosMat g (t + s) (smQCoord l) (smQCoord m)) =
      fun s => smWeylBosMat g (s + t) (smQCoord l) (smQCoord m) := funext fun s => by rw [add_comm]
  rw [heq] at hL
  exact hL.unique hR

/-- **One-particle covariance of all 40 field coupling matrices.** -/
theorem smWeylGen1PExp_conj_field (P : SmParams) (Y : SmYukawaData) (g : Fin 12)
    (m : Fin 40) (t : ℝ) :
    smWeylGen1PExp g t * smQuatField1P P Y m * smWeylGen1PExp g (-t) =
      ∑ l : Fin 40, (smWeylBosMat g t (smQCoord l) (smQCoord m) : ℂ) • smQuatField1P P Y l := by
  let G : ℝ → Matrix SmMatterIndex SmMatterIndex ℂ := fun s =>
    ∑ l : Fin 40, (smWeylBosMat g s (smQCoord l) (smQCoord m) : ℂ) •
      (smWeylGen1PExp g (-s) * smQuatField1P P Y l * smWeylGen1PExp g s)
  have hG0 : G 0 = smQuatField1P P Y m := by
    simp only [G, neg_zero, smWeylGen1PExp_zero, one_mul, mul_one, smWeylBosMat_zero,
      Matrix.one_apply]
    rw [Finset.sum_eq_single m]
    · simp
    · intro l _ hl; simp [smQCoord_injective.eq_iff, hl]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hder : ∀ s : ℝ, HasDerivAt G 0 s := fun s => by
    have hL : HasDerivAt (fun r => smWeylGen1PExp g (-r))
        (smWeylGen1PExp g (-s) * (Complex.I • smWeylGen1P g)) s := by
      have h1 := (smWeylGen1PExp_hasDerivAt g (-s)).scomp s (hasDerivAt_neg s)
      have hc : Commute (smWeylGen1P g) (smWeylGen1PExp g (-s)) :=
        Commute.exp_right ((Commute.refl _).smul_right _)
      have heq1 : (-1 : ℝ) • (((-Complex.I) • smWeylGen1P g) * smWeylGen1PExp g (-s)) =
          smWeylGen1PExp g (-s) * (Complex.I • smWeylGen1P g) := by
        rw [neg_smul, one_smul, smul_mul_assoc, ← neg_smul, neg_neg, mul_smul_comm, hc.eq]
      exact heq1 ▸ h1
    have hR : HasDerivAt (fun r => smWeylGen1PExp g r)
        (((-Complex.I) • smWeylGen1P g) * smWeylGen1PExp g s) s :=
      smWeylGen1PExp_hasDerivAt g s
    have hsum : HasDerivAt G
        (∑ l : Fin 40,
          (((∑ r : Fin 40, smWeylFieldDeriv g l r *
              smWeylBosMat g s (smQCoord r) (smQCoord m) : ℝ) : ℂ) •
            (smWeylGen1PExp g (-s) * smQuatField1P P Y l * smWeylGen1PExp g s) -
          (smWeylBosMat g s (smQCoord l) (smQCoord m) : ℂ) •
            (smWeylGen1PExp g (-s) *
              (∑ r : Fin 40, (smWeylFieldDeriv g r l : ℂ) • smQuatField1P P Y r) *
              smWeylGen1PExp g s))) s := by
      refine HasDerivAt.fun_sum fun l _ => ?_
      have hc : HasDerivAt (fun r : ℝ => (smWeylBosMat g r (smQCoord l) (smQCoord m) : ℂ))
          (((∑ r : Fin 40, smWeylFieldDeriv g l r *
            smWeylBosMat g s (smQCoord r) (smQCoord m) : ℝ) : ℂ)) s := by
        have h0 := smWeylBosMat_Q_hasDerivAt g l m s
        rw [smWeylBosMat_Q_deriv_comm g l m s] at h0
        exact Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s h0
      have hconj : HasDerivAt
          (fun r => smWeylGen1PExp g (-r) * smQuatField1P P Y l * smWeylGen1PExp g r)
          (-(smWeylGen1PExp g (-s) *
            (∑ r : Fin 40, (smWeylFieldDeriv g r l : ℂ) • smQuatField1P P Y r) *
            smWeylGen1PExp g s)) s := by
        have h1 := (hL.mul_const (smQuatField1P P Y l)).mul hR
        rw [← smWeylGen1P_comm_field P Y g l]
        convert h1 using 1
        ext x y
        simp only [Matrix.neg_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply,
          Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul, smul_eq_mul,
          Matrix.mul_assoc]
        ring
      convert hc.smul hconj using 1
      rw [smul_neg, sub_eq_add_neg, add_comm]
    convert hsum using 1
    rw [Finset.sum_sub_distrib]
    refine (sub_eq_zero.mpr ?_).symm
    trans ∑ l : Fin 40, ∑ r : Fin 40,
        ((smWeylFieldDeriv g l r * smWeylBosMat g s (smQCoord r) (smQCoord m) : ℝ) : ℂ) •
          (smWeylGen1PExp g (-s) * smQuatField1P P Y l * smWeylGen1PExp g s)
    · refine Finset.sum_congr rfl fun l _ => ?_
      simp_rw [Complex.ofReal_sum, Finset.sum_smul]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => ?_
      simp_rw [Finset.mul_sum, Finset.sum_mul, Finset.smul_sum, Matrix.mul_smul, Matrix.smul_mul,
        smul_smul]
      exact Finset.sum_congr rfl fun l _ => by push_cast; rw [mul_comm]
  have hconst := is_const_of_deriv_eq_zero (fun s => (hder s).differentiableAt)
    (fun s => (hder s).deriv) t 0
  have hGt : G t = smQuatField1P P Y m := hconst.trans hG0
  calc smWeylGen1PExp g t * smQuatField1P P Y m * smWeylGen1PExp g (-t)
      = smWeylGen1PExp g t * G t * smWeylGen1PExp g (-t) := by rw [hGt]
    _ = ∑ l : Fin 40, (smWeylBosMat g t (smQCoord l) (smQCoord m) : ℂ) •
          ((smWeylGen1PExp g t * smWeylGen1PExp g (-t)) * smQuatField1P P Y l *
            (smWeylGen1PExp g t * smWeylGen1PExp g (-t))) := by
          simp only [G, Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
            Matrix.mul_assoc]
    _ = ∑ l : Fin 40, (smWeylBosMat g t (smQCoord l) (smQCoord m) : ℂ) • smQuatField1P P Y l := by
          rw [smWeylGen1PExp_add, add_neg_cancel, smWeylGen1PExp_zero]
          simp only [one_mul, mul_one]

set_option maxRecDepth 4000 in
/-- Fermionic second-quantized generator as a continuous linear map on `FermiFock 96`. -/
def smWeylFermiGenCLM (g : Fin 12) : FermiFock 96 →L[ℂ] FermiFock 96 :=
  (matterBilin (smWeylGen1P g)).toContinuousLinearMap

/-- **Fermionic global `SU(3)_C × SU(2)_L × U(1)_Y` unitary flow on `FermiFock 96`.** -/
def smWeylFermiCLM (g : Fin 12) (t : ℝ) : FermiFock 96 →L[ℂ] FermiFock 96 :=
  NormedSpace.exp ((-Complex.I * (t : ℂ)) • smWeylFermiGenCLM g)

/-- Occupation-basis matrix of `smWeylFermiCLM g t` (`Finset (Fin 96)`). -/
def smWeylFermiMat (g : Fin 12) (t : ℝ) : Matrix (Finset (Fin 96)) (Finset (Fin 96)) ℂ :=
  fermiOpMatrix (smWeylFermiCLM g t).toLinearMap

theorem smWeylFermiCLM_zero (g : Fin 12) : smWeylFermiCLM g 0 = 1 := by
  simp [smWeylFermiCLM]

theorem smWeylFermiCLM_add (g : Fin 12) (s t : ℝ) :
    smWeylFermiCLM g s * smWeylFermiCLM g t = smWeylFermiCLM g (s + t) := by
  letI : NormedAlgebra ℚ (FermiFock 96 →L[ℂ] FermiFock 96) :=
    NormedAlgebra.restrictScalars ℚ ℂ _
  have hc : Commute ((-Complex.I * (s : ℂ)) • smWeylFermiGenCLM g)
      ((-Complex.I * (t : ℂ)) • smWeylFermiGenCLM g) :=
    ((Commute.refl _).smul_left _).smul_right _
  simp only [smWeylFermiCLM, ← NormedSpace.exp_add_of_commute hc, ← add_smul]
  congr 1; push_cast; ring

theorem smWeylFermiGenCLM_isSelfAdjoint (g : Fin 12) :
    IsSelfAdjoint (smWeylFermiGenCLM g) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro ψ φ
  exact matterBilin_symmetric (smWeylGen1P_hermitian g) ψ φ

private theorem exp_neg_I_smul_adjoint {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E]
    (G : E →L[ℂ] E) (hG : IsSelfAdjoint G) (t : ℝ) :
    ContinuousLinearMap.adjoint (NormedSpace.exp ((-Complex.I * (t : ℂ)) • G)) =
      NormedSpace.exp ((-Complex.I * ((-t : ℝ) : ℂ)) • G) := by
  letI : NormedAlgebra ℚ (E →L[ℂ] E) := NormedAlgebra.restrictScalars ℚ ℂ _
  let U : ℝ → (E →L[ℂ] E) := fun r => NormedSpace.exp ((-Complex.I * (r : ℂ)) • G)
  have hU_add : ∀ a b : ℝ, U a * U b = U (a + b) := fun a b => by
    have hc : Commute ((-Complex.I * (a : ℂ)) • G) ((-Complex.I * (b : ℂ)) • G) :=
      ((Commute.refl G).smul_left _).smul_right _
    simp only [U, ← NormedSpace.exp_add_of_commute hc, ← add_smul]
    congr 1; push_cast; ring
  have hU0 : U 0 = 1 := by simp [U]
  have hG_adj : ContinuousLinearMap.adjoint G = G := by
    rw [← ContinuousLinearMap.star_eq_adjoint]; exact hG.star_eq
  let adjCLM : (E →L[ℂ] E) →L[ℝ] (E →L[ℂ] E) :=
    LinearIsometry.toContinuousLinearMap
      { toFun := ContinuousLinearMap.adjoint
        map_add' := fun A B => map_add ContinuousLinearMap.adjoint A B
        map_smul' := fun r A => by
          change ContinuousLinearMap.adjoint ((r : ℂ) • A) = (r : ℂ) • ContinuousLinearMap.adjoint A
          rw [map_smulₛₗ, Complex.conj_ofReal]
        norm_map' := fun A => ContinuousLinearMap.adjoint.norm_map A }
  have hU_der : ∀ s : ℝ, HasDerivAt U (((-Complex.I) • G) * U s) s := fun s => by
    have h1 := hasDerivAt_exp_smul_const' ((-Complex.I) • G) s
    have hsc : ∀ r : ℝ, ((-Complex.I * (r : ℂ)) • G) = r • ((-Complex.I) • G) := fun r => by
      change ((-Complex.I * (r : ℂ)) • G) = (r : ℂ) • ((-Complex.I) • G)
      rw [smul_smul, mul_comm]
    convert h1 using 1
    · funext r; exact congrArg NormedSpace.exp (hsc r)
    · exact congrArg (fun X => ((-Complex.I) • G) * NormedSpace.exp X) (hsc s)
  let F : ℝ → (E →L[ℂ] E) := fun s => ContinuousLinearMap.adjoint (U s) * U s
  have hF0 : F 0 = 1 := by
    show ContinuousLinearMap.adjoint (U 0) * U 0 = 1
    rw [hU0, mul_one]; exact ContinuousLinearMap.adjoint_id
  have hder : ∀ s : ℝ, HasDerivAt F 0 s := fun s => by
    have hL : HasDerivAt (fun r => ContinuousLinearMap.adjoint (U r))
        (ContinuousLinearMap.adjoint (U s) * (Complex.I • G)) s := by
      have h1 := adjCLM.hasFDerivAt.comp_hasDerivAt s (hU_der s)
      convert h1 using 1
      change ContinuousLinearMap.adjoint (U s) * (Complex.I • G) =
        ContinuousLinearMap.adjoint (((-Complex.I) • G).comp (U s))
      rw [ContinuousLinearMap.adjoint_comp, map_smulₛₗ, hG_adj, map_neg, Complex.conj_I, neg_neg]
      rfl
    convert hL.mul (hU_der s) using 1
    have hcancel :
        ContinuousLinearMap.adjoint (U s) * (Complex.I • G) * U s +
          ContinuousLinearMap.adjoint (U s) * (((-Complex.I) • G) * U s) = 0 := by
      rw [mul_smul_comm, smul_mul_assoc, neg_smul, neg_mul, mul_neg,
        smul_mul_assoc, mul_smul_comm, ← mul_assoc, add_neg_cancel]
    exact hcancel.symm
  have hFt : ContinuousLinearMap.adjoint (U t) * U t = 1 :=
    (is_const_of_deriv_eq_zero (fun s => (hder s).differentiableAt)
      (fun s => (hder s).deriv) t 0).trans hF0
  calc ContinuousLinearMap.adjoint (U t)
      = (ContinuousLinearMap.adjoint (U t) * U t) * U (-t) := by
          rw [mul_assoc, hU_add, add_neg_cancel, hU0, mul_one]
    _ = U (-t) := by rw [hFt, one_mul]

private theorem exp_neg_I_smul_fix_of_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E]
    (G : E →L[ℂ] E) (ψ : E) (h0 : G ψ = 0) (t : ℝ) :
    NormedSpace.exp ((-Complex.I * (t : ℂ)) • G) ψ = ψ := by
  let U : ℝ → (E →L[ℂ] E) := fun r => NormedSpace.exp ((-Complex.I * (r : ℂ)) • G)
  have hder : ∀ s : ℝ, HasDerivAt (fun r => U r ψ) 0 s := fun s => by
    have h1 := hasDerivAt_exp_smul_const' ((-Complex.I) • G) s
    have hsc : ∀ r : ℝ, ((-Complex.I * (r : ℂ)) • G) = r • ((-Complex.I) • G) := fun r => by
      change ((-Complex.I * (r : ℂ)) • G) = (r : ℂ) • ((-Complex.I) • G)
      rw [smul_smul, mul_comm]
    have hU_der : HasDerivAt U (((-Complex.I) • G) * U s) s := by
      convert h1 using 1
      · funext r; exact congrArg NormedSpace.exp (hsc r)
      · exact congrArg (fun X => ((-Complex.I) • G) * NormedSpace.exp X) (hsc s)
    have hc : Commute ((-Complex.I) • G) (U s) :=
      (Commute.exp_right ((Commute.refl G).smul_right _)).smul_left _
    have hev := ((ContinuousLinearMap.apply ℂ E ψ).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s
      hU_der
    convert hev using 1
    symm
    change (((-Complex.I) • G) * U s) ψ = 0
    rw [hc.eq]
    change U s ((-Complex.I) • G ψ) = 0
    rw [h0, smul_zero, map_zero]
  exact (is_const_of_deriv_eq_zero (fun s => (hder s).differentiableAt)
    (fun s => (hder s).deriv) t 0).trans (by simp [U])

private theorem exp_neg_I_smul_comm {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E]
    (G P : E →L[ℂ] E) (h : Commute G P) (t : ℝ) :
    NormedSpace.exp ((-Complex.I * (t : ℂ)) • G) * P =
      P * NormedSpace.exp ((-Complex.I * (t : ℂ)) • G) :=
  Commute.exp_left (h.smul_left (-Complex.I * (t : ℂ)))

set_option maxHeartbeats 400000 in
private theorem fermiExpCLM_conj_fermiBilin {n : ℕ}
    (G M : Matrix (Fin n) (Fin n) ℂ) (t : ℝ) :
    let Gclm : FermiFock n →L[ℂ] FermiFock n := (fermiBilin G).toContinuousLinearMap
    let U : ℝ → (FermiFock n →L[ℂ] FermiFock n) :=
      fun r => NormedSpace.exp ((-Complex.I * (r : ℂ)) • Gclm)
    let E : ℝ → Matrix (Fin n) (Fin n) ℂ :=
      fun r => NormedSpace.exp ((-Complex.I * (r : ℂ)) • G)
    U t * (fermiBilin M).toContinuousLinearMap * U (-t) =
      (fermiBilin (E t * M * E (-t))).toContinuousLinearMap := by
  intro Gclm U E
  letI : NormedAlgebra ℚ (FermiFock n →L[ℂ] FermiFock n) := NormedAlgebra.restrictScalars ℚ ℂ _
  letI : NormedAlgebra ℚ (Matrix (Fin n) (Fin n) ℂ) := NormedAlgebra.restrictScalars ℚ ℂ _
  have hU_add : ∀ a b : ℝ, U a * U b = U (a + b) := fun a b => by
    have hc : Commute ((-Complex.I * (a : ℂ)) • Gclm) ((-Complex.I * (b : ℂ)) • Gclm) :=
      ((Commute.refl Gclm).smul_left _).smul_right _
    simp only [U, ← NormedSpace.exp_add_of_commute hc, ← add_smul]
    congr 1; push_cast; ring
  have hE_add : ∀ a b : ℝ, E a * E b = E (a + b) := fun a b => by
    have hc : Commute ((-Complex.I * (a : ℂ)) • G) ((-Complex.I * (b : ℂ)) • G) :=
      ((Commute.refl G).smul_left _).smul_right _
    simp only [E, ← NormedSpace.exp_add_of_commute hc, ← add_smul]
    congr 1; push_cast; ring
  have hU0 : U 0 = 1 := by simp [U]
  have hE0 : E 0 = 1 := by simp [E]
  have hU_der : ∀ s : ℝ, HasDerivAt U (((-Complex.I) • Gclm) * U s) s := fun s => by
    have h1 := hasDerivAt_exp_smul_const' ((-Complex.I) • Gclm) s
    have hsc : ∀ r : ℝ, ((-Complex.I * (r : ℂ)) • Gclm) = r • ((-Complex.I) • Gclm) := fun r => by
      change ((-Complex.I * (r : ℂ)) • Gclm) = (r : ℂ) • ((-Complex.I) • Gclm)
      rw [smul_smul, mul_comm]
    convert h1 using 1
    · funext r; exact congrArg NormedSpace.exp (hsc r)
    · exact congrArg (fun X => ((-Complex.I) • Gclm) * NormedSpace.exp X) (hsc s)
  have hE_der : ∀ s : ℝ, HasDerivAt E (((-Complex.I) • G) * E s) s := fun s => by
    have h1 := hasDerivAt_exp_smul_const' ((-Complex.I) • G) s
    have hsc : ∀ r : ℝ, ((-Complex.I * (r : ℂ)) • G) = r • ((-Complex.I) • G) := fun r => by
      change ((-Complex.I * (r : ℂ)) • G) = (r : ℂ) • ((-Complex.I) • G)
      rw [smul_smul, mul_comm]
    convert h1 using 1
    · funext r; exact congrArg NormedSpace.exp (hsc r)
    · exact congrArg (fun X => ((-Complex.I) • G) * NormedSpace.exp X) (hsc s)
  let mbCLM : Matrix (Fin n) (Fin n) ℂ →L[ℂ] (FermiFock n →L[ℂ] FermiFock n) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun A => (fermiBilin A).toContinuousLinearMap
        map_add' := fun A B => ContinuousLinearMap.ext fun ψ => by
          exact congrArg (fun L : Module.End ℂ (FermiFock n) => L ψ) (fermiBilin_add' A B)
        map_smul' := fun c A => ContinuousLinearMap.ext fun ψ => by
          exact congrArg (fun L : Module.End ℂ (FermiFock n) => L ψ) (fermiBilin_smul c A) }
  have hlie : ∀ A B : Matrix (Fin n) (Fin n) ℂ,
      mbCLM A * mbCLM B - mbCLM B * mbCLM A = mbCLM (A * B - B * A) := fun A B =>
    ContinuousLinearMap.ext fun ψ =>
      congrArg (fun L : Module.End ℂ (FermiFock n) => L ψ) (fermiBilin_lie A B)
  let F : ℝ → (FermiFock n →L[ℂ] FermiFock n) := fun s =>
    U (-s) * mbCLM (E s * M * E (-s)) * U s
  have hF0 : F 0 = mbCLM M := by simp [F, hU0, hE0]
  have hder : ∀ s : ℝ, HasDerivAt F 0 s := fun s => by
    have hUL : HasDerivAt (fun r => U (-r)) (U (-s) * (Complex.I • Gclm)) s := by
      have h1 := (hU_der (-s)).scomp s (hasDerivAt_neg s)
      have hc : Commute Gclm (U (-s)) := Commute.exp_right ((Commute.refl Gclm).smul_right _)
      have heq1 : (-1 : ℝ) • (((-Complex.I) • Gclm) * U (-s)) =
          U (-s) * (Complex.I • Gclm) := by
        rw [neg_smul, one_smul, smul_mul_assoc, ← neg_smul, neg_neg, mul_smul_comm, hc.eq]
      exact heq1 ▸ h1
    have hER : HasDerivAt (fun r => E (-r)) (E (-s) * (Complex.I • G)) s := by
      have h1 := (hE_der (-s)).scomp s (hasDerivAt_neg s)
      have hc : Commute G (E (-s)) := Commute.exp_right ((Commute.refl G).smul_right _)
      have heq1 : (-1 : ℝ) • (((-Complex.I) • G) * E (-s)) = E (-s) * (Complex.I • G) := by
        rw [neg_smul, one_smul, smul_mul_assoc, ← neg_smul, neg_neg, mul_smul_comm, hc.eq]
      exact heq1 ▸ h1
    set Ms : Matrix (Fin n) (Fin n) ℂ := E s * M * E (-s)
    have hM_der : HasDerivAt (fun r => E r * M * E (-r))
        ((-Complex.I) • (G * Ms - Ms * G)) s := by
      have h1 := ((hE_der s).mul_const M).mul hER
      convert h1 using 1
      ext x y
      simp only [Ms, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply,
        Matrix.mul_smul, Matrix.smul_mul, smul_eq_mul, Matrix.mul_assoc]
      ring
    have hmb_der : HasDerivAt (fun r => mbCLM (E r * M * E (-r)))
        ((-Complex.I) • (mbCLM G * mbCLM Ms - mbCLM Ms * mbCLM G)) s := by
      have h1 := (mbCLM.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s hM_der
      convert h1 using 1
      change (-Complex.I) • (mbCLM G * mbCLM Ms - mbCLM Ms * mbCLM G) =
        mbCLM ((-Complex.I) • (G * Ms - Ms * G))
      rw [map_smul, ← hlie]
    have hmid := (hUL.mul hmb_der).mul (hU_der s)
    convert hmid using 1
    set M1 := mbCLM Ms
    have hzero : (Complex.I • Gclm) * M1 + (-Complex.I) • (Gclm * M1 - M1 * Gclm) +
        M1 * ((-Complex.I) • Gclm) = 0 := by
      rw [smul_mul_assoc, mul_smul_comm, smul_sub, neg_smul, neg_smul, sub_eq_add_neg, neg_neg]
      abel
    have hG1 : mbCLM G = Gclm := rfl
    rw [hG1]
    have heq_f : U (-s) * (Complex.I • Gclm) * M1 * U s +
        U (-s) * ((-Complex.I) • (Gclm * M1 - M1 * Gclm)) * U s +
        U (-s) * M1 * ((-Complex.I) • Gclm) * U s =
        U (-s) * ((Complex.I • Gclm) * M1 + (-Complex.I) • (Gclm * M1 - M1 * Gclm) +
          M1 * ((-Complex.I) • Gclm)) * U s := by noncomm_ring
    have hzero_all : U (-s) * (Complex.I • Gclm) * M1 * U s +
        U (-s) * ((-Complex.I) • (Gclm * M1 - M1 * Gclm)) * U s +
        U (-s) * M1 * ((-Complex.I) • Gclm) * U s = 0 :=
      heq_f.trans (by rw [hzero, mul_zero, zero_mul])
    exact hzero_all.symm
  have hFt : F t = mbCLM M :=
    (is_const_of_deriv_eq_zero (fun s => (hder s).differentiableAt)
      (fun s => (hder s).deriv) t 0).trans hF0
  calc U t * mbCLM M * U (-t)
      = U t * F t * U (-t) := by rw [hFt]
    _ = (U t * U (-t)) * mbCLM (E t * M * E (-t)) * (U t * U (-t)) := by simp only [F, mul_assoc]
    _ = mbCLM (E t * M * E (-t)) := by rw [hU_add, add_neg_cancel, hU0, one_mul, mul_one]

theorem smWeylFermiCLM_adjoint (g : Fin 12) (t : ℝ) :
    ContinuousLinearMap.adjoint (smWeylFermiCLM g t) = smWeylFermiCLM g (-t) := by
  simpa [smWeylFermiCLM, Complex.ofReal_neg] using
    exp_neg_I_smul_adjoint (smWeylFermiGenCLM g) (smWeylFermiGenCLM_isSelfAdjoint g) t

theorem smWeylFermiCLM_norm_map (g : Fin 12) (t : ℝ) (ψ : FermiFock 96) :
    ‖smWeylFermiCLM g t ψ‖ = ‖ψ‖ := by
  have h1 : (smWeylFermiCLM g (-t)).comp (smWeylFermiCLM g t) = 1 := by
    change smWeylFermiCLM g (-t) * smWeylFermiCLM g t = 1
    rw [smWeylFermiCLM_add, neg_add_cancel, smWeylFermiCLM_zero]
  have hinner : (inner ℂ (smWeylFermiCLM g t ψ) (smWeylFermiCLM g t ψ) : ℂ) = inner ℂ ψ ψ := by
    rw [← ContinuousLinearMap.adjoint_inner_right, smWeylFermiCLM_adjoint]
    change inner ℂ ψ (((smWeylFermiCLM g (-t)).comp (smWeylFermiCLM g t)) ψ) = inner ℂ ψ ψ
    rw [h1]; rfl
  have hsq : ‖smWeylFermiCLM g t ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
    have hr := congrArg Complex.re hinner
    simp only [inner_self_eq_norm_sq_to_K, Complex.coe_algebraMap, ← Complex.ofReal_pow,
      Complex.ofReal_re] at hr
    exact hr
  nlinarith [norm_nonneg (smWeylFermiCLM g t ψ), norm_nonneg ψ]

/-- **Exact Lie-homomorphism conjugation on `FermiFock 96`:**
`exp(-it dΓ(G_g)) dΓ(M) exp(it dΓ(G_g)) = dΓ(exp(-it G_g) M exp(it G_g))`. -/
theorem smWeylFermiCLM_conj_matterBilin (g : Fin 12)
    (M : Matrix SmMatterIndex SmMatterIndex ℂ) (t : ℝ) :
    smWeylFermiCLM g t * (matterBilin M).toContinuousLinearMap * smWeylFermiCLM g (-t) =
      (matterBilin (smWeylGen1PExp g t * M * smWeylGen1PExp g (-t))).toContinuousLinearMap := by
  let e : Matrix SmMatterIndex SmMatterIndex ℂ ≃ₐ[ℂ] Matrix (Fin 96) (Fin 96) ℂ :=
    Matrix.reindexAlgEquiv ℂ ℂ smMatterMode
  have he_apply : ∀ A : Matrix SmMatterIndex SmMatterIndex ℂ,
      e A = A.submatrix smMatterMode.symm smMatterMode.symm := fun _ => rfl
  have hsub_exp : ∀ s : ℝ,
      NormedSpace.exp ((-Complex.I * (s : ℂ)) • e (smWeylGen1P g)) = e (smWeylGen1PExp g s) :=
    fun s => by
      letI : NormedAlgebra ℚ (Matrix SmMatterIndex SmMatterIndex ℂ) :=
        NormedAlgebra.restrictScalars ℚ ℂ _
      letI : NormedAlgebra ℚ (Matrix (Fin 96) (Fin 96) ℂ) :=
        NormedAlgebra.restrictScalars ℚ ℂ _
      have hcont : Continuous e := LinearMap.continuous_of_finiteDimensional e.toLinearMap
      have h := NormedSpace.map_exp e.toRingHom hcont ((-Complex.I * (s : ℂ)) • smWeylGen1P g)
      simpa [smWeylGen1PExp, map_smul] using h.symm
  have h := fermiExpCLM_conj_fermiBilin (e (smWeylGen1P g)) (e M) t
  dsimp only at h
  rw [hsub_exp t, hsub_exp (-t), ← map_mul, ← map_mul] at h
  simpa [smWeylFermiCLM, smWeylFermiGenCLM, matterBilin, he_apply] using h

private theorem fermiExpCLM_comm_of_comm {n : ℕ}
    (G P : FermiFock n →L[ℂ] FermiFock n) (hc : Commute G P) (t : ℝ) :
    NormedSpace.exp ((-Complex.I * (t : ℂ)) • G) * P =
      P * NormedSpace.exp ((-Complex.I * (t : ℂ)) • G) :=
  exp_neg_I_smul_comm G P hc t

private theorem comm_toContinuousLinearMap {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (A B : E →ₗ[ℂ] E) (h : B ∘ₗ A = A ∘ₗ B) :
    Commute A.toContinuousLinearMap B.toContinuousLinearMap :=
  ContinuousLinearMap.ext fun ψ => (LinearMap.congr_fun h ψ).symm

/-- **`smWeylFermiCLM` preserves fermion-number parity (`EvenOcc`/`OddOcc`).** -/
theorem smWeylFermiCLM_comm_fockParity (g : Fin 12) (t : ℝ) :
    smWeylFermiCLM g t * BookProof.SmFullMatter.fockParity.toContinuousLinearMap =
      BookProof.SmFullMatter.fockParity.toContinuousLinearMap * smWeylFermiCLM g t := by
  have hc0 : Commute (smWeylFermiGenCLM g)
      BookProof.SmFullMatter.fockParity.toContinuousLinearMap :=
    comm_toContinuousLinearMap
      (fermiBilin ((smWeylGen1P g).submatrix smMatterMode.symm smMatterMode.symm))
      BookProof.SmFullMatter.fockParity
      (BookProof.SmFullMatter.fockParity_fermiBilin _)
  exact fermiExpCLM_comm_of_comm (smWeylFermiGenCLM g)
    BookProof.SmFullMatter.fockParity.toContinuousLinearMap hc0 t

set_option maxRecDepth 4000 in
theorem smWeylFermiMat_preserves_parity (g : Fin 12) (t : ℝ)
    {S T : Finset (Fin 96)} (h : S.card % 2 ≠ T.card % 2) :
    smWeylFermiMat g t S T = 0 := by
  have hcomm := congrArg (fun L : FermiFock 96 →L[ℂ] FermiFock 96 => (L (occ T)) S)
    (smWeylFermiCLM_comm_fockParity g t)
  simp only [ContinuousLinearMap.mul_apply, LinearMap.coe_toContinuousLinearMap',
    BookProof.SmFullMatter.fockParity_apply] at hcomm
  have hsT : BookProof.SmFullMatter.fockSign T = (-1 : ℂ) ^ (T.card % 2) := by
    unfold BookProof.SmFullMatter.fockSign
    rw [← Nat.div_add_mod T.card 2, pow_add, pow_mul]; norm_num
  have hsS : BookProof.SmFullMatter.fockSign S = (-1 : ℂ) ^ (S.card % 2) := by
    unfold BookProof.SmFullMatter.fockSign
    rw [← Nat.div_add_mod S.card 2, pow_add, pow_mul]; norm_num
  have hpt : BookProof.SmFullMatter.fockParity (occ T) =
      BookProof.SmFullMatter.fockSign T • occ T := by
    ext U; rw [BookProof.SmFullMatter.fockParity_apply, occ]
    by_cases hU : U = T <;> simp [hU]
  rw [hpt, map_smul, PiLp.smul_apply, smul_eq_mul] at hcomm
  have hneg : BookProof.SmFullMatter.fockSign S = -BookProof.SmFullMatter.fockSign T := by
    rw [hsS, hsT]
    have h1 := Nat.mod_lt S.card (by norm_num : 0 < 2)
    have h2 := Nat.mod_lt T.card (by norm_num : 0 < 2)
    interval_cases S.card % 2 <;> interval_cases T.card % 2 <;> simp_all
  have h2 : (2 : ℂ) * (BookProof.SmFullMatter.fockSign T * (smWeylFermiCLM g t (occ T)) S) = 0 := by
    rw [hneg] at hcomm; linear_combination hcomm
  have hsT_ne : BookProof.SmFullMatter.fockSign T ≠ 0 := by
    rw [hsT]; exact pow_ne_zero _ (by norm_num)
  have hzero : (smWeylFermiCLM g t (occ T)) S = 0 := by
    have := (mul_eq_zero.mp h2).resolve_left (by norm_num)
    exact (mul_eq_zero.mp this).resolve_left hsT_ne
  have hinner : (inner ℂ (occ S) (smWeylFermiCLM g t (occ T)) : ℂ) =
      (smWeylFermiCLM g t (occ T)) S := by
    change inner ℂ (EuclideanSpace.single S (1 : ℂ)) (smWeylFermiCLM g t (occ T)) = _
    rw [EuclideanSpace.inner_single_left]; simp
  simpa [smWeylFermiMat, fermiOpMatrix, hinner] using hzero

/-- **Both the fermionic vacuum `occ ∅` and any single right-handed neutrino `occ {ν_R}` are
exact `SU(3)_C × SU(2)_L × U(1)_Y` singlets.** -/
private theorem smWeylFermiCLM_fix_of_gen_zero (g : Fin 12) (t : ℝ) (ψ : FermiFock 96)
    (h0 : smWeylFermiGenCLM g ψ = 0) : smWeylFermiCLM g t ψ = ψ :=
  exp_neg_I_smul_fix_of_zero (smWeylFermiGenCLM g) ψ h0 t

theorem smWeylFermiCLM_fix_vac (g : Fin 12) (t : ℝ) :
    smWeylFermiCLM g t (occ (∅ : Finset (Fin 96))) = occ ∅ := by
  refine smWeylFermiCLM_fix_of_gen_zero g t _ ?_
  change matterBilin (smWeylGen1P g) (occ ∅) = 0
  rw [matterBilin_apply]
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
  have hz : matterAnnih (smMatterMode.symm j) (occ ∅) = 0 := by
    ext S; simp [matterAnnih, annih_apply, occ]
  rw [hz, map_zero, smul_zero]

/-- Canonical right-handed neutrino mode index (generation 0, spin 0). -/
def smNuRMode : Fin 96 := smMatterMode (0, .nuR, 0)

theorem smWeylFermiCLM_fix_nuR (g : Fin 12) (t : ℝ) :
    smWeylFermiCLM g t (occ {smNuRMode}) = occ {smNuRMode} := by
  refine smWeylFermiCLM_fix_of_gen_zero g t _ ?_
  change matterBilin (smWeylGen1P g) (occ {smNuRMode}) = 0
  rw [matterBilin_apply]
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
  by_cases hj : j = smNuRMode
  · subst hj
    have hcol : smWeylGen1P g (smMatterMode.symm i) (0, .nuR, 0) = 0 := by
      unfold smWeylGen1P
      by_cases hgen : (smMatterMode.symm i).1 = 0 ∧ (smMatterMode.symm i).2.2 = 0
      · rw [if_pos hgen]
        by_cases h1 : g.val < 8
        · rw [dif_pos h1]
          rcases hmi : (smMatterMode.symm i).2.1 with ⟨_, _⟩ | _ | _ | _ | _ | _ <;> simp
        · rw [dif_neg h1]
          by_cases h2 : g.val < 11
          · rw [dif_pos h2]
            rcases hmi : (smMatterMode.symm i).2.1 with ⟨_, _⟩ | _ | _ | _ | _ | _ <;> simp
          · rw [dif_neg h2]
            by_cases hf : (smMatterMode.symm i).2.1 = .nuR
            · rw [if_pos hf]; simp [weylHypercharge, hf]
            · rw [if_neg hf]
      · rw [if_neg hgen]
    rw [show smMatterMode.symm smNuRMode = (0, .nuR, 0) from Equiv.symm_apply_apply _ _,
      hcol, zero_smul]
  · have hann : matterAnnih (smMatterMode.symm j) (occ {smNuRMode}) = 0 := by
      ext S
      simp only [matterAnnih, Equiv.apply_symm_apply, annih_apply, occ,
        EuclideanSpace.single_apply, PiLp.zero_apply]
      split_ifs with h1 h2
      · rfl
      · exfalso; exact hj (by
          have : j ∈ ({smNuRMode} : Finset (Fin 96)) := h2 ▸ Finset.mem_insert_self j S
          exact Finset.mem_singleton.mp this)
      · exact mul_zero _
    rw [hann, map_zero, smul_zero]

/-! ## Part 5 — Full Coupled Positive-Definite Weyl-Gauge Inner Singlet Hilbert Space -/

set_option maxRecDepth 4000 in
set_option maxHeartbeats 600000 in
/-- Lift a bosonic unitary `UB` and a fermionic unitary `UF` preserving a subset `ι ⊆ Finset (Fin n)`
(such as `Finset (Fin 96)`, `EvenOcc`, or `OddOcc`) to a joint unitary on `CoupledSpace (L2d d) ι`. -/
def coupledUnitary {d n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (UB : L2d d ≃ₗᵢ[ℂ] L2d d)
    (U : FermiFock n →L[ℂ] FermiFock n)
    (Uinv : FermiFock n →L[ℂ] FermiFock n)
    (hUL : Uinv * U = 1) (hUR : U * Uinv = 1)
    (hUadj : ContinuousLinearMap.adjoint U = Uinv)
    (f : ι → Finset (Fin n)) (hf_inj : Function.Injective f)
    (hpres : ∀ (A : ι) (S : Finset (Fin n)), (∀ B : ι, S ≠ f B) → (U (occ (f A))) S = 0)
    (hpres_inv : ∀ (A : ι) (S : Finset (Fin n)), (∀ B : ι, S ≠ f B) → (Uinv (occ (f A))) S = 0) :
    CoupledSpace (L2d d) ι ≃ₗᵢ[ℂ] CoupledSpace (L2d d) ι :=
  let fwd : CoupledSpace (L2d d) ι →ₗ[ℂ] CoupledSpace (L2d d) ι :=
    { toFun := fun v => WithLp.toLp 2 fun A => ∑ B : ι, (U (occ (f B))) (f A) • UB (v B)
      map_add' := fun u v => by
        refine PiLp.ext fun A => ?_
        simp [PiLp.add_apply, map_add, smul_add, Finset.sum_add_distrib]
      map_smul' := fun c v => by
        refine PiLp.ext fun A => ?_
        simp [PiLp.smul_apply, map_smul, Finset.smul_sum, smul_comm c] }
  let bwd : CoupledSpace (L2d d) ι →ₗ[ℂ] CoupledSpace (L2d d) ι :=
    { toFun := fun v => WithLp.toLp 2 fun A => ∑ B : ι, (Uinv (occ (f B))) (f A) • UB.symm (v B)
      map_add' := fun u v => by
        refine PiLp.ext fun A => ?_
        simp [PiLp.add_apply, map_add, smul_add, Finset.sum_add_distrib]
      map_smul' := fun c v => by
        refine PiLp.ext fun A => ?_
        simp [PiLp.smul_apply, map_smul, Finset.smul_sum, smul_comm c] }
  have hexpand : ∀ (W : FermiFock n →L[ℂ] FermiFock n) (S : Finset (Fin n)),
      W (occ S) = ∑ T : Finset (Fin n), (W (occ S)) T • occ T := fun W S => by
    ext T; simp only [occ, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul,
      EuclideanSpace.single_apply]
    rw [Finset.sum_eq_single T]
    · simp
    · intro x _ hx; rw [if_neg hx.symm, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hcomp_id : ∀ (W1 W2 : FermiFock n →L[ℂ] FermiFock n), W1 * W2 = 1 →
      (∀ (A : ι) (S : Finset (Fin n)), (∀ B : ι, S ≠ f B) → (W2 (occ (f A))) S = 0) →
      ∀ A B : ι, ∑ C : ι, (W1 (occ (f C))) (f A) * (W2 (occ (f B))) (f C) =
        if A = B then 1 else 0 := by
    intro W1 W2 h12 hp A B
    have h1 := congrArg (fun L : FermiFock n →L[ℂ] FermiFock n => (L (occ (f B))) (f A)) h12
    dsimp only at h1
    rw [show (W1 * W2) (occ (f B)) = W1 (W2 (occ (f B))) from rfl, hexpand W2 (f B),
      map_sum] at h1
    simp only [map_smul, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul,
      ContinuousLinearMap.one_apply, hf_inj.eq_iff] at h1
    rw [← Finset.sum_subset (s₁ := Finset.univ.image f) (Finset.subset_univ _)] at h1
    · rw [Finset.sum_image (fun a _ b _ h => hf_inj h)] at h1
      simpa [mul_comm, occ, EuclideanSpace.single_apply, hf_inj.eq_iff] using h1
    · intro S _ hS
      have hall : ∀ C : ι, S ≠ f C := fun C h => hS (Finset.mem_image.mpr ⟨C, Finset.mem_univ _, h.symm⟩)
      rw [hp B S hall, zero_mul]
  have hnorm_orth : ∀ B C : ι,
      ∑ A : ι, (starRingEnd ℂ) ((U (occ (f B))) (f A)) * (U (occ (f C))) (f A) =
        if B = C then 1 else 0 := by
    intro B C
    have hinner : (inner ℂ (U (occ (f B))) (U (occ (f C))) : ℂ) = inner ℂ (occ (f B)) (occ (f C)) := by
      rw [← ContinuousLinearMap.adjoint_inner_right, hUadj]
      change inner ℂ (occ (f B)) ((Uinv * U) (occ (f C))) = _
      rw [hUL]; rfl
    rw [inner_eq_sum] at hinner
    rw [← Finset.sum_subset (s₁ := Finset.univ.image f) (Finset.subset_univ _)] at hinner
    · rw [Finset.sum_image (fun a _ b _ h => hf_inj h)] at hinner
      have hr : (inner ℂ (occ (f B)) (occ (f C)) : ℂ) = if B = C then 1 else 0 := by
        rw [inner_eq_sum]; simp [occ, EuclideanSpace.single_apply, hf_inj.eq_iff, eq_comm]
      exact hinner.trans hr
    · intro S _ hS
      have hall : ∀ A : ι, S ≠ f A := fun A h => hS (Finset.mem_image.mpr ⟨A, Finset.mem_univ _, h.symm⟩)
      rw [hpres B S hall, map_zero, zero_mul]
  { toLinearEquiv := LinearEquiv.ofLinear fwd bwd
      (LinearMap.ext fun v => PiLp.ext fun A => by
        change ∑ C : ι, (U (occ (f C))) (f A) •
            UB (∑ B : ι, (Uinv (occ (f B))) (f C) • UB.symm (v B)) = v A
        simp_rw [map_sum, map_smul, UB.apply_symm_apply, Finset.smul_sum, smul_smul]
        rw [Finset.sum_comm]
        simp_rw [← Finset.sum_smul, hcomp_id U Uinv hUR hpres_inv A]
        simp)
      (LinearMap.ext fun v => PiLp.ext fun A => by
        change ∑ C : ι, (Uinv (occ (f C))) (f A) •
            UB.symm (∑ B : ι, (U (occ (f B))) (f C) • UB (v B)) = v A
        simp_rw [map_sum, map_smul, UB.symm_apply_apply, Finset.smul_sum, smul_smul]
        rw [Finset.sum_comm]
        simp_rw [← Finset.sum_smul, hcomp_id Uinv U hUL hpres A]
        simp)
    norm_map' := fun v => by
      have hsq : ‖fwd v‖ ^ 2 = ‖v‖ ^ 2 := by
        have hl : ((‖fwd v‖ ^ 2 : ℝ) : ℂ) = inner ℂ (fwd v) (fwd v) := by
          simp [inner_self_eq_norm_sq_to_K]
        have hr : ((‖v‖ ^ 2 : ℝ) : ℂ) = inner ℂ v v := by
          simp [inner_self_eq_norm_sq_to_K]
        have heq : (inner ℂ (fwd v) (fwd v) : ℂ) = inner ℂ v v := by
          simp only [fwd, LinearMap.coe_mk, AddHom.coe_mk, PiLp.inner_apply, inner_sum,
            sum_inner, inner_smul_left, inner_smul_right, UB.inner_map_map]
          have hrearr :
              ∑ A : ι, ∑ C : ι, (U (occ (f C))) (f A) *
                ∑ B : ι, (starRingEnd ℂ) ((U (occ (f B))) (f A)) * inner ℂ (v B) (v C)
              = ∑ B : ι, ∑ C : ι,
                  (∑ A : ι, (starRingEnd ℂ) ((U (occ (f B))) (f A)) * (U (occ (f C))) (f A)) *
                    inner ℂ (v B) (v C) := by
            trans ∑ A : ι, ∑ C : ι, ∑ B : ι,
                (starRingEnd ℂ) ((U (occ (f B))) (f A)) * (U (occ (f C))) (f A) *
                  inner ℂ (v B) (v C)
            · refine Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun C _ => ?_
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun B _ => by ring
            · trans ∑ A : ι, ∑ B : ι, ∑ C : ι,
                  (starRingEnd ℂ) ((U (occ (f B))) (f A)) * (U (occ (f C))) (f A) *
                    inner ℂ (v B) (v C)
              · exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
              · rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun B _ => ?_
                rw [Finset.sum_comm]
                exact Finset.sum_congr rfl fun C _ => (Finset.sum_mul _ _ _).symm
          rw [hrearr]
          refine Finset.sum_congr rfl fun B _ => ?_
          simp_rw [hnorm_orth B]
          simp
        have hc := hl.trans (heq.trans hr.symm)
        exact_mod_cast hc
      change ‖fwd v‖ = ‖v‖
      nlinarith [norm_nonneg (fwd v), norm_nonneg v] }

private theorem coupledUnitary_apply {d n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (UB : L2d d ≃ₗᵢ[ℂ] L2d d)
    (U : FermiFock n →L[ℂ] FermiFock n)
    (Uinv : FermiFock n →L[ℂ] FermiFock n)
    (hUL : Uinv * U = 1) (hUR : U * Uinv = 1)
    (hUadj : ContinuousLinearMap.adjoint U = Uinv)
    (f : ι → Finset (Fin n)) (hf_inj : Function.Injective f)
    (hpres : ∀ (A : ι) (S : Finset (Fin n)), (∀ B : ι, S ≠ f B) → (U (occ (f A))) S = 0)
    (hpres_inv : ∀ (A : ι) (S : Finset (Fin n)), (∀ B : ι, S ≠ f B) → (Uinv (occ (f A))) S = 0)
    (v : CoupledSpace (L2d d) ι) (A : ι) :
    coupledUnitary UB U Uinv hUL hUR hUadj f hf_inj hpres hpres_inv v A =
      ∑ B : ι, (U (occ (f B))) (f A) • UB (v B) := rfl

private theorem coupledUnitary_symm_apply {d n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (UB : L2d d ≃ₗᵢ[ℂ] L2d d)
    (U : FermiFock n →L[ℂ] FermiFock n)
    (Uinv : FermiFock n →L[ℂ] FermiFock n)
    (hUL : Uinv * U = 1) (hUR : U * Uinv = 1)
    (hUadj : ContinuousLinearMap.adjoint U = Uinv)
    (f : ι → Finset (Fin n)) (hf_inj : Function.Injective f)
    (hpres : ∀ (A : ι) (S : Finset (Fin n)), (∀ B : ι, S ≠ f B) → (U (occ (f A))) S = 0)
    (hpres_inv : ∀ (A : ι) (S : Finset (Fin n)), (∀ B : ι, S ≠ f B) → (Uinv (occ (f A))) S = 0)
    (v : CoupledSpace (L2d d) ι) (A : ι) :
    (coupledUnitary UB U Uinv hUL hUR hUadj f hf_inj hpres hpres_inv).symm v A =
      ∑ B : ι, (Uinv (occ (f B))) (f A) • UB.symm (v B) := rfl

set_option maxRecDepth 4000 in
/-- Full coupled `SU(3)_C × SU(2)_L × U(1)_Y` unitary flow on `L²(ℝ⁴³) ⊗ FermiFock 96`. -/
def smWeylGaugeU (g : Fin 12) (t : ℝ) :
    CoupledSpace (L2d 43) (Finset (Fin 96)) ≃ₗᵢ[ℂ] CoupledSpace (L2d 43) (Finset (Fin 96)) :=
  coupledUnitary (smWeylBosU g t) (smWeylFermiCLM g t) (smWeylFermiCLM g (-t))
    (by rw [smWeylFermiCLM_add, neg_add_cancel, smWeylFermiCLM_zero])
    (by rw [smWeylFermiCLM_add, add_neg_cancel, smWeylFermiCLM_zero])
    (smWeylFermiCLM_adjoint g t) id Function.injective_id
    (fun _ S h => absurd rfl (h S))
    (fun _ S h => absurd rfl (h S))

private theorem smWeylGaugeU_apply (g : Fin 12) (t : ℝ)
    (v : CoupledSpace (L2d 43) (Finset (Fin 96))) (A : Finset (Fin 96)) :
    smWeylGaugeU g t v A =
      ∑ B : Finset (Fin 96), (smWeylFermiCLM g t (occ B)) A • smWeylBosU g t (v B) :=
  coupledUnitary_apply _ _ _ _ _ _ _ _ _ _ v A

theorem smWeylGaugeU_symm (g : Fin 12) (t : ℝ) :
    (smWeylGaugeU g t).symm = smWeylGaugeU g (-t) := by
  refine LinearIsometryEquiv.ext fun v => PiLp.ext fun A => ?_
  rw [show (smWeylGaugeU g t).symm v A =
      ∑ B : Finset (Fin 96), (smWeylFermiCLM g (-t) (occ B)) A • (smWeylBosU g t).symm (v B)
      from coupledUnitary_symm_apply _ _ _ _ _ _ _ _ _ _ v A,
    smWeylGaugeU_apply, smWeylBosU_symm]

set_option maxRecDepth 4000 in
theorem smWeylGaugeU_mem_core (g : Fin 12) (t : ℝ)
    (u : coupledCore (polyGaussCore (d := 43)) (Finset (Fin 96))) :
    smWeylGaugeU g t (u : CoupledSpace (L2d 43) (Finset (Fin 96))) ∈
      coupledCore (polyGaussCore (d := 43)) (Finset (Fin 96)) := by
  intro A
  change ∑ B : Finset (Fin 96),
    (smWeylFermiCLM g t (occ B)) A • smWeylBosU g t (u.val B) ∈ polyGaussCore (d := 43)
  exact Submodule.sum_mem _ fun B _ =>
    Submodule.smul_mem _ _ (smWeylBosU_mem_core g t ⟨u.val B, u.2 B⟩)

/-- Polymorphic matrix-conjugation identity for a bounded operator on `FermiFock n`. -/
private theorem fermiCLM_mat_conj {n : ℕ}
    (U : FermiFock n →L[ℂ] FermiFock n)
    (A A' : FermiFock n →ₗ[ℂ] FermiFock n)
    (hmul : U * A.toContinuousLinearMap = A'.toContinuousLinearMap * U)
    (S T : Finset (Fin n)) :
    ∑ C : Finset (Fin n), (U (occ C)) S * fermiOpMatrix A C T =
      ∑ D : Finset (Fin n), fermiOpMatrix A' S D * (U (occ T)) D := by
  have hST := congrArg (fun L : FermiFock n →L[ℂ] FermiFock n => (L (occ T)) S) hmul
  have hexpand : ∀ (v : FermiFock n), v = ∑ U' : Finset (Fin n), v U' • occ U' := fun v => by
    ext U'
    simp only [occ, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul,
      EuclideanSpace.single_apply]
    rw [Finset.sum_eq_single U']
    · simp
    · intro x _ hx; rw [if_neg hx.symm, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hL : (U (A (occ T))) S =
      ∑ C : Finset (Fin n), (U (occ C)) S * fermiOpMatrix A C T := by
    conv_lhs => rw [hexpand (A (occ T)), map_sum]
    simp only [map_smul, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul,
      fermiOpMatrix]
    refine Finset.sum_congr rfl fun C _ => ?_
    rw [mul_comm]; congr 1
    change (A (occ T)) C = inner ℂ (EuclideanSpace.single C (1 : ℂ)) (A (occ T))
    rw [EuclideanSpace.inner_single_left]; simp
  have hR : (A' (U (occ T))) S =
      ∑ D : Finset (Fin n), fermiOpMatrix A' S D * (U (occ T)) D := by
    conv_lhs => rw [hexpand (U (occ T)), map_sum]
    simp only [map_smul, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul,
      fermiOpMatrix]
    refine Finset.sum_congr rfl fun D _ => ?_
    rw [mul_comm]; congr 1
    change (A' (occ D)) S = inner ℂ (EuclideanSpace.single S (1 : ℂ)) (A' (occ D))
    rw [EuclideanSpace.inner_single_left]; simp
  exact hL.symm.trans (hST.trans hR)

/-- Polymorphic conjugation identity for `tensorMatOp` under a coupled unitary operator. -/
private theorem coupledUnitary_conj_tensorMatOp
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (D : Submodule ℂ H)
    (Ub : H ≃ₗᵢ[ℂ] H) (hUb : ∀ v : D, Ub v.1 ∈ D)
    (Uf : ι → ι → ℂ)
    (Uc : CoupledSpace H ι ≃ₗᵢ[ℂ] CoupledSpace H ι)
    (hUc_eq : ∀ v A, Uc v A = ∑ B : ι, Uf A B • Ub (v B))
    (hUc_mem : ∀ u : coupledCore D ι, Uc u.1 ∈ coupledCore D ι)
    (M M' : Matrix ι ι ℂ)
    (hmat : ∀ A B : ι, ∑ C : ι, Uf A C * M C B = ∑ D' : ι, M' A D' * Uf D' B)
    (T T' : D →ₗ[ℂ] H)
    (hT : ∀ v : D, Ub (T v) = T' ⟨Ub v.1, hUb v⟩)
    (u : coupledCore D ι) :
    Uc (tensorMatOp T M u) = tensorMatOp T' M' ⟨Uc u.1, hUc_mem u⟩ := by
  refine PiLp.ext fun A => ?_
  rw [hUc_eq]
  change ∑ C : ι, Uf A C • Ub (∑ B : ι, M C B • T ⟨u.val B, u.2 B⟩) =
    ∑ D' : ι, M' A D' • T' ⟨Uc u.1 D', hUc_mem u D'⟩
  have hT'_sum : ∀ D' : ι,
      T' ⟨Uc u.1 D', hUc_mem u D'⟩ =
      ∑ B : ι, Uf D' B • T' ⟨Ub (u.val B), hUb ⟨u.val B, u.2 B⟩⟩ := fun D' => by
    have hsub : (⟨Uc u.1 D', hUc_mem u D'⟩ : D) =
        ∑ B : ι, Uf D' B • ⟨Ub (u.val B), hUb ⟨u.val B, u.2 B⟩⟩ := by
      apply Subtype.ext; dsimp only; rw [hUc_eq]; simp
    rw [hsub, map_sum]
    exact Finset.sum_congr rfl fun _ _ => map_smul _ _ _
  simp_rw [map_sum, map_smul, hT, hT'_sum, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm, show (∑ D' : ι, ∑ B : ι,
      (M' A D' * Uf D' B) • T' ⟨Ub (u.val B), hUb ⟨u.val B, u.2 B⟩⟩) =
      ∑ B : ι, ∑ D' : ι,
      (M' A D' * Uf D' B) • T' ⟨Ub (u.val B), hUb ⟨u.val B, u.2 B⟩⟩
      from Finset.sum_comm]
  refine Finset.sum_congr rfl fun B _ => ?_
  rw [← Finset.sum_smul, ← Finset.sum_smul, hmat A B]

/-- Helper: action of coordinate multiplication `xL α` on a `pgLp` core vector. -/
private theorem xL_pgLp {d : ℕ} (α : Fin d) (p : MvPolynomial (Fin d) ℂ) :
    xL α ⟨pgLp p, ⟨p, rfl⟩⟩ = pgLp (X α * p) := by
  change pgMap (mulOp (X α) ((coreRepPoly d).equiv.symm ⟨pgLp p, ⟨p, rfl⟩⟩)) = pgMap (X α * p)
  have hinv : (coreRepPoly d).equiv p = ⟨pgLp p, ⟨p, rfl⟩⟩ := rfl
  rw [← hinv, LinearEquiv.symm_apply_apply]; rfl

/-- Helper: linearity of `matterBilin` over finite linear combinations. -/
private theorem matterBilin_sum_smul {α : Type} [Fintype α]
    (c : α → ℂ) (M : α → Matrix SmMatterIndex SmMatterIndex ℂ) :
    matterBilin (∑ l : α, c l • M l) = ∑ l : α, c l • matterBilin (M l) := by
  have hsub : (∑ l : α, c l • M l).submatrix smMatterMode.symm smMatterMode.symm =
      ∑ l : α, c l • (M l).submatrix smMatterMode.symm smMatterMode.symm := by
    ext i j; simp [Matrix.submatrix_apply, Matrix.sum_apply, Matrix.smul_apply]
  refine LinearMap.ext fun ψ => ?_
  simp only [matterBilin, LinearMap.sum_apply, LinearMap.smul_apply, hsub,
    BookProof.SmBrstGhost.fermiBilin_sum]
  exact Finset.sum_congr rfl fun l _ => by rw [fermiBilin_smul]; rfl

/-- Helper: `smMomContFullHam` simplifies when the constant mass matrix vanishes. -/
private theorem smMomContFullHam_eq_of_mass_zero {ι : Type} [Fintype ι] [DecidableEq ι]
    (P : SmParams) (C : SmCoupledCouplings ι) (hM0 : C.massM0 = 0)
    (v : coupledCore (polyGaussCore (d := 43)) ι) :
    smMomContFullHam P C v =
      compOp (smMomContModel P).innerHam v +
        (∑ j : Fin 3, tensorMatOp (xL (smKCoord j)) (C.diracA j) v) +
        (∑ m : Fin 40, tensorMatOp (xL (smQCoord m)) (C.fieldJ m) v) := by
  refine PiLp.ext fun A => ?_
  simp only [smMomContFullHam, coupledFullHam, smMomContScalarData,
    LinearMap.add_apply, LinearMap.sum_apply, LinearMap.comp_apply,
    Submodule.subtype_apply, PiLp.add_apply, WithLp.ofLp_sum, Finset.sum_apply,
    hM0, matAct, LinearMap.coe_mk, AddHom.coe_mk, Matrix.zero_apply, zero_smul,
    Finset.sum_const_zero, add_zero]

private theorem smWeylCouplings_massM0 (P : SmParams) (Y : SmYukawaData) :
    (smWeylCouplings P Y).massM0 = 0 := rfl

/-- Helper: matrix-conjugation identity for `tensorMatOp` under `smWeylGaugeU`. -/
private theorem smWeylGaugeU_conj_mat (g : Fin 12) (t : ℝ)
    (M : Matrix SmMatterIndex SmMatterIndex ℂ)
    (T : polyGaussCore (d := 43) →ₗ[ℂ] L2d 43)
    (T' : polyGaussCore (d := 43) →ₗ[ℂ] L2d 43)
    (hT : ∀ v : polyGaussCore (d := 43),
      smWeylBosU g t (T v) = T' ⟨smWeylBosU g t (v : L2d 43), smWeylBosU_mem_core g t v⟩)
    (u : coupledCore (polyGaussCore (d := 43)) (Finset (Fin 96))) :
    smWeylGaugeU g t (tensorMatOp T (toFermiMatrix M) u) =
      tensorMatOp T' (toFermiMatrix (smWeylGen1PExp g t * M * smWeylGen1PExp g (-t)))
        ⟨smWeylGaugeU g t (u : CoupledSpace (L2d 43) (Finset (Fin 96))),
          smWeylGaugeU_mem_core g t u⟩ := by
  have hmul : smWeylFermiCLM g t * (matterBilin M).toContinuousLinearMap =
      (matterBilin (smWeylGen1PExp g t * M * smWeylGen1PExp g (-t))).toContinuousLinearMap *
        smWeylFermiCLM g t := by
    calc smWeylFermiCLM g t * (matterBilin M).toContinuousLinearMap
        = (smWeylFermiCLM g t * (matterBilin M).toContinuousLinearMap * smWeylFermiCLM g (-t)) *
            smWeylFermiCLM g t := by
              rw [mul_assoc, smWeylFermiCLM_add, neg_add_cancel, smWeylFermiCLM_zero, mul_one]
      _ = _ := by rw [smWeylFermiCLM_conj_matterBilin g M t]
  exact coupledUnitary_conj_tensorMatOp
    (polyGaussCore (d := 43)) (smWeylBosU g t) (smWeylBosU_mem_core g t)
    (fun A B => (smWeylFermiCLM g t (occ B)) A)
    (smWeylGaugeU g t) (smWeylGaugeU_apply g t) (smWeylGaugeU_mem_core g t)
    (toFermiMatrix M) (toFermiMatrix (smWeylGen1PExp g t * M * smWeylGen1PExp g (-t)))
    (fermiCLM_mat_conj (smWeylFermiCLM g t) (matterBilin M)
      (matterBilin (smWeylGen1PExp g t * M * smWeylGen1PExp g (-t))) hmul)
    T T' hT u

/-- `smWeylBosU` commutes with spatial momentum multiplication `xL (smKCoord j)`. -/
private theorem smWeylBosU_comm_xK (g : Fin 12) (t : ℝ) (j : Fin 3)
    (v : polyGaussCore (d := 43)) :
    smWeylBosU g t (xL (smKCoord j) v) =
      xL (smKCoord j) ⟨smWeylBosU g t (v : L2d 43), smWeylBosU_mem_core g t v⟩ := by
  rcases v with ⟨_, ⟨p, rfl⟩⟩
  have hsub : (⟨smWeylBosU g t (pgMap p), smWeylBosU_mem_core g t ⟨pgMap p, ⟨p, rfl⟩⟩⟩ :
      polyGaussCore (d := 43)) = ⟨pgLp (rotPoly (smWeylBosMat g t) p), ⟨_, rfl⟩⟩ :=
    Subtype.ext (smWeylBosU_pgLp g t p)
  rw [hsub,
    show xL (smKCoord j) ⟨pgMap p, ⟨p, rfl⟩⟩ = pgLp (X (smKCoord j) * p)
      from xL_pgLp (smKCoord j) p,
    smWeylBosU_pgLp, xL_pgLp, map_mul, rotPoly_smKCoord]

/-- Equivalence splitting `Fin 40` into `(G, W, B, Φ)` indices. -/
private def smQCoordEquiv : ((Fin 8 × Fin 3) ⊕ (Fin 3 × Fin 3) ⊕ Fin 3 ⊕ Fin 4) ≃ Fin 40 where
  toFun := fun x => match x with
    | .inl p => ⟨3 * p.1.val + p.2.val, by omega⟩
    | .inr (.inl p) => ⟨24 + 3 * p.1.val + p.2.val, by omega⟩
    | .inr (.inr (.inl j)) => ⟨33 + j.val, by omega⟩
    | .inr (.inr (.inr a)) => ⟨36 + a.val, by omega⟩
  invFun := fun n =>
    if h1 : n.val < 24 then .inl (⟨n.val / 3, by omega⟩, ⟨n.val % 3, by omega⟩)
    else if h2 : n.val < 33 then
      .inr (.inl (⟨(n.val - 24) / 3, by omega⟩, ⟨(n.val - 24) % 3, by omega⟩))
    else if h3 : n.val < 36 then .inr (.inr (.inl ⟨n.val - 33, by omega⟩))
    else .inr (.inr (.inr ⟨n.val - 36, by omega⟩))
  left_inv := by
    rintro (⟨a, j⟩ | ⟨n, j⟩ | j | a)
    · have ha := a.isLt; have hj := j.isLt
      dsimp only
      rw [dif_pos (by omega : 3 * a.val + j.val < 24)]
      exact congrArg Sum.inl (Prod.ext (Fin.ext (by dsimp only; omega)) (Fin.ext (by dsimp only; omega)))
    · have hn := n.isLt; have hj := j.isLt
      dsimp only
      rw [dif_neg (by omega : ¬ 24 + 3 * n.val + j.val < 24),
        dif_pos (by omega : 24 + 3 * n.val + j.val < 33)]
      exact congrArg (Sum.inr ∘ Sum.inl)
        (Prod.ext (Fin.ext (by dsimp only; omega)) (Fin.ext (by dsimp only; omega)))
    · have hj := j.isLt
      dsimp only
      rw [dif_neg (by omega : ¬ 33 + j.val < 24),
        dif_neg (by omega : ¬ 33 + j.val < 33),
        dif_pos (by omega : 33 + j.val < 36)]
      exact congrArg (Sum.inr ∘ Sum.inr ∘ Sum.inl) (Fin.ext (by dsimp only; omega))
    · have ha := a.isLt
      dsimp only
      rw [dif_neg (by omega : ¬ 36 + a.val < 24),
        dif_neg (by omega : ¬ 36 + a.val < 33),
        dif_neg (by omega : ¬ 36 + a.val < 36)]
      exact congrArg (Sum.inr ∘ Sum.inr ∘ Sum.inr) (Fin.ext (by dsimp only; omega))
  right_inv := by
    intro n; have hn := n.isLt; dsimp only; split_ifs <;> (apply Fin.ext; dsimp only; omega)

private theorem smWeylBosMat_k_right (g : Fin 12) (t : ℝ) (i : Fin 3) (r : Fin 40) :
    smWeylBosMat g t (smQCoord r) (smKCoord i) = 0 := by
  have h := congrFun (congrFun (smWeylBosMat_transpose g t) (smKCoord i)) (smQCoord r)
  simp only [Matrix.transpose_apply, smWeylBosMat_k_left, smKCoord_ne_smQCoord i r,
    ite_false] at h
  exact h

private theorem smWeylBosMat_Q_orth (g : Fin 12) (t : ℝ) (r l : Fin 40) :
    ∑ m : Fin 40, smWeylBosMat g t (smQCoord r) (smQCoord m) *
      smWeylBosMat g t (smQCoord l) (smQCoord m) = if r = l then 1 else 0 := by
  have h1 := congrFun (congrFun (smWeylBosMat_mul_transpose g t) (smQCoord r)) (smQCoord l)
  rw [Matrix.mul_apply, fin43_sum_split] at h1
  have hk : ∑ i : Fin 3, smWeylBosMat g t (smQCoord r) (smKCoord i) *
      (smWeylBosMat g t)ᵀ (smKCoord i) (smQCoord l) = 0 :=
    Finset.sum_eq_zero fun i _ => by
      rw [smWeylBosMat_k_right g t i r, zero_mul]
  rw [hk, zero_add] at h1
  rw [← Equiv.sum_comp smQCoordEquiv]
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, smQCoordEquiv,
    Equiv.coe_fn_mk, ← smGCoord_eq_smQCoord, ← smWCoord_eq_smQCoord,
    ← smBCoord_eq_smQCoord, ← smPhiCoord_eq_smQCoord]
  have heq : (if r = l then (1 : ℝ) else 0) =
      (1 : Matrix (Fin 43) (Fin 43) ℝ) (smQCoord r) (smQCoord l) := by
    by_cases h : r = l
    · subst h; simp
    · rw [if_neg h, Matrix.one_apply_ne (fun h' => h (smQCoord_injective h'))]
  rw [heq]; simpa [Matrix.transpose_apply, add_assoc] using h1

private theorem rotPoly_X_smQCoord (g : Fin 12) (t : ℝ) (m : Fin 40) :
    rotPoly (smWeylBosMat g t) (X (smQCoord m)) =
      ∑ r : Fin 40, C ((smWeylBosMat g t (smQCoord r) (smQCoord m) : ℝ) : ℂ) * X (smQCoord r) := by
  rw [rotPoly_X, fin43_sum_split]
  have hk0 : ∑ i : Fin 3, C ((smWeylBosMat g t (smKCoord i) (smQCoord m) : ℝ) : ℂ) *
      X (smKCoord i) = 0 :=
    Finset.sum_eq_zero fun i _ => by
      simp [smWeylBosMat_k_left, smKCoord_ne_smQCoord i m]
  have hW : ∀ (x y : Fin 3),
      smQCoord ⟨24 + (3 * x.val + y.val), by have := x.isLt; have := y.isLt; omega⟩ =
        smWCoord x y := fun x y => by
    apply Fin.ext; dsimp only [smQCoord, smWCoord]; omega
  rw [hk0, zero_add]
  symm; rw [← Equiv.sum_comp smQCoordEquiv]
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, smQCoordEquiv, Equiv.coe_fn_mk,
    ← smGCoord_eq_smQCoord, hW, ← smBCoord_eq_smQCoord, ← smPhiCoord_eq_smQCoord, add_assoc]

private theorem pgLp_smul_43 (c : ℂ) (p : MvPolynomial (Fin 43) ℂ) :
    pgLp (c • p) = c • pgLp p := map_smul pgMap c p

private theorem pgLp_sum_43 {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial (Fin 43) ℂ) :
    pgLp (∑ i ∈ s, f i) = ∑ i ∈ s, pgLp (f i) := map_sum pgMap f s

set_option maxHeartbeats 600000 in
-- reason: sum over Fin 40 with smWeylBosMat and rotPoly_X_smQCoord
private theorem smWeylBosU_comm_xQ (g : Fin 12) (t : ℝ) (m : Fin 40)
    (v : polyGaussCore (d := 43)) :
    smWeylBosU g t (xL (smQCoord m) v) =
      (∑ r : Fin 40, (smWeylBosMat g t (smQCoord r) (smQCoord m) : ℂ) • xL (smQCoord r))
        ⟨smWeylBosU g t (v : L2d 43), smWeylBosU_mem_core g t v⟩ := by
  rcases v with ⟨_, ⟨p, rfl⟩⟩
  have hsub : (⟨smWeylBosU g t (pgMap p), smWeylBosU_mem_core g t ⟨pgMap p, ⟨p, rfl⟩⟩⟩ :
      polyGaussCore (d := 43)) =
      ⟨pgLp (rotPoly (smWeylBosMat g t) p), ⟨rotPoly (smWeylBosMat g t) p, rfl⟩⟩ :=
    Subtype.ext (smWeylBosU_pgLp g t p)
  rw [hsub,
    show xL (smQCoord m) ⟨pgMap p, ⟨p, rfl⟩⟩ = pgLp (X (smQCoord m) * p)
      from xL_pgLp (smQCoord m) p,
    smWeylBosU_pgLp, LinearMap.sum_apply, map_mul, rotPoly_X_smQCoord, Finset.sum_mul, pgLp_sum_43]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [LinearMap.smul_apply, xL_pgLp, mul_assoc, ← MvPolynomial.smul_eq_C_mul, pgLp_smul_43]

/-- Polymorphic helper expanding `tensorMatOp (∑ c_r T_r) (fermiOpMatrix (∑ d_l A_l))`. -/
private theorem tensorMatOp_sum_fermi_sum
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {n : ℕ} {α β : Type} [Fintype α] [Fintype β]
    (D : Submodule ℂ H)
    (c : α → ℂ) (T : α → D →ₗ[ℂ] H)
    (d : β → ℂ) (Aop : β → FermiFock n →ₗ[ℂ] FermiFock n)
    (u : coupledCore D (Finset (Fin n))) :
    tensorMatOp (∑ r : α, c r • T r) (fermiOpMatrix (∑ l : β, d l • Aop l)) u =
      ∑ r : α, ∑ l : β, (c r * d l) • tensorMatOp (T r) (fermiOpMatrix (Aop l)) u := by
  refine PiLp.ext fun S => ?_
  have hL : (tensorMatOp (∑ r : α, c r • T r) (fermiOpMatrix (∑ l : β, d l • Aop l)) u) S =
      ∑ B : Finset (Fin n), ∑ r : α, ∑ l : β,
        (c r * d l * fermiOpMatrix (Aop l) S B) • T r ⟨u.val B, u.2 B⟩ := by
    change ∑ B : Finset (Fin n),
        fermiOpMatrix (∑ l : β, d l • Aop l) S B • (∑ r : α, c r • T r) ⟨u.val B, u.2 B⟩ = _
    refine Finset.sum_congr rfl fun B _ => ?_
    have hf : fermiOpMatrix (∑ l : β, d l • Aop l) S B =
        ∑ l : β, d l * fermiOpMatrix (Aop l) S B := by
      simp [fermiOpMatrix, inner_sum, inner_smul_right]
    rw [hf, LinearMap.sum_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [LinearMap.smul_apply, Finset.sum_smul]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [smul_smul]; congr 1; ring
  have hR : (∑ r : α, ∑ l : β, (c r * d l) • tensorMatOp (T r) (fermiOpMatrix (Aop l)) u) S =
      ∑ B : Finset (Fin n), ∑ r : α, ∑ l : β,
        (c r * d l * fermiOpMatrix (Aop l) S B) • T r ⟨u.val B, u.2 B⟩ := by
    simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply]
    change ∑ r : α, ∑ l : β, (c r * d l) •
        ∑ B : Finset (Fin n), fermiOpMatrix (Aop l) S B • T r ⟨u.val B, u.2 B⟩ = _
    simp_rw [Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    calc ∑ l : β, ∑ r : α, ∑ B : Finset (Fin n),
          (c r * d l * fermiOpMatrix (Aop l) S B) • T r ⟨u.val B, u.2 B⟩
        = ∑ l : β, ∑ B : Finset (Fin n), ∑ r : α,
          (c r * d l * fermiOpMatrix (Aop l) S B) • T r ⟨u.val B, u.2 B⟩ :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ B : Finset (Fin n), ∑ l : β, ∑ r : α,
          (c r * d l * fermiOpMatrix (Aop l) S B) • T r ⟨u.val B, u.2 B⟩ := Finset.sum_comm
      _ = ∑ B : Finset (Fin n), ∑ r : α, ∑ l : β,
          (c r * d l * fermiOpMatrix (Aop l) S B) • T r ⟨u.val B, u.2 B⟩ :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  exact hL.trans hR.symm

set_option maxHeartbeats 600000 in
-- reason: expands Fin 40 sum over matterBilin and xL
private theorem smWeylGaugeU_conj_xQ_step (P : SmParams) (Y : SmYukawaData)
    (g : Fin 12) (t : ℝ) (m : Fin 40)
    (u : coupledCore (polyGaussCore (d := 43)) (Finset (Fin 96))) :
    smWeylGaugeU g t (tensorMatOp (xL (smQCoord m)) (toFermiMatrix (smQuatField1P P Y m)) u) =
    ∑ r : Fin 40, ∑ l : Fin 40,
      ((smWeylBosMat g t (smQCoord r) (smQCoord m) *
        smWeylBosMat g t (smQCoord l) (smQCoord m) : ℝ) : ℂ) •
      tensorMatOp (xL (smQCoord r)) (toFermiMatrix (smQuatField1P P Y l))
        ⟨smWeylGaugeU g t u.1, smWeylGaugeU_mem_core g t u⟩ := by
  have h1 := smWeylGaugeU_conj_mat g t (smQuatField1P P Y m) (xL (smQCoord m))
    (∑ r : Fin 40, (smWeylBosMat g t (smQCoord r) (smQCoord m) : ℂ) • xL (smQCoord r))
    (smWeylBosU_comm_xQ g t m) u
  have h2 : toFermiMatrix (smWeylGen1PExp g t * smQuatField1P P Y m * smWeylGen1PExp g (-t)) =
      fermiOpMatrix (∑ l : Fin 40, (smWeylBosMat g t (smQCoord l) (smQCoord m) : ℂ) •
        matterBilin (smQuatField1P P Y l)) := by
    rw [smWeylGen1PExp_conj_field P Y g m t, toFermiMatrix, matterBilin_sum_smul]
  refine h1.trans ?_
  rw [h2]
  simpa only [Complex.ofReal_mul] using
    tensorMatOp_sum_fermi_sum (polyGaussCore (d := 43))
      (fun r => (smWeylBosMat g t (smQCoord r) (smQCoord m) : ℂ)) (fun r => xL (smQCoord r))
      (fun l => (smWeylBosMat g t (smQCoord l) (smQCoord m) : ℂ))
      (fun l => matterBilin (smQuatField1P P Y l))
      ⟨smWeylGaugeU g t u.1, smWeylGaugeU_mem_core g t u⟩

private theorem orth_double_sum_collapse {V : Type} [AddCommGroup V] [Module ℂ V]
    {α : Type} [Fintype α] [DecidableEq α]
    (R : α → α → ℝ) (hR : ∀ r l, ∑ m, R r m * R l m = if r = l then 1 else 0)
    (T : α → α → V) :
    ∑ m, ∑ r, ∑ l, ((R r m * R l m : ℝ) : ℂ) • T r l = ∑ r, T r r := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.sum_comm]
  trans ∑ l, (∑ m, ((R r m * R l m : ℝ) : ℂ)) • T r l
  · exact Finset.sum_congr rfl fun l _ => (Finset.sum_smul).symm
  · rw [Finset.sum_eq_single r]
    · rw [← Complex.ofReal_sum, hR r r, if_pos rfl, Complex.ofReal_one, one_smul]
    · intro l _ hl
      rw [← Complex.ofReal_sum, hR r l, if_neg hl.symm, Complex.ofReal_zero, zero_smul]
    · intro h; exact absurd (Finset.mem_univ _) h

private theorem map_add_add_sum {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {α β : Type} [Fintype α] [Fintype β]
    (U : V ≃ₗᵢ[ℂ] V) (x : V) (f : α → V) (g : β → V) :
    U (x + (∑ i : α, f i) + (∑ j : β, g j)) =
      U x + (∑ i : α, U (f i)) + (∑ j : β, U (g j)) := by
  rw [map_add, map_add, map_sum, map_sum]

private theorem smWeylCouplings_diracA (P : SmParams) (Y : SmYukawaData) (j : Fin 3) :
    (smWeylCouplings P Y).diracA j = toFermiMatrix (smDirac1P j) := rfl

private theorem smWeylCouplings_fieldJ (P : SmParams) (Y : SmYukawaData) (m : Fin 40) :
    (smWeylCouplings P Y).fieldJ m = toFermiMatrix (smQuatField1P P Y m) := rfl

set_option maxRecDepth 4000 in
set_option maxHeartbeats 600000 in
/-- **`smWeylGaugeU g t` commutes with the complete coupled `h_SM^cont` on the core.** -/
theorem smWeylGaugeU_comm_fullHam (P : SmParams) (hP : IsPhysicalGaugeParams P)
    (Y : SmYukawaData) (g : Fin 12) (t : ℝ)
    (u : coupledCore (polyGaussCore (d := 43)) (Finset (Fin 96))) :
    smWeylGaugeU g t (smMomContFullHam P (smWeylCouplings P Y) u) =
      smMomContFullHam P (smWeylCouplings P Y)
        ⟨smWeylGaugeU g t (u : CoupledSpace (L2d 43) (Finset (Fin 96))),
          smWeylGaugeU_mem_core g t u⟩ := by
  let u' : coupledCore (polyGaussCore (d := 43)) (Finset (Fin 96)) :=
    ⟨smWeylGaugeU g t (u : CoupledSpace (L2d 43) (Finset (Fin 96))),
      smWeylGaugeU_mem_core g t u⟩
  have hB : smWeylGaugeU g t (compOp (smMomContModel P).innerHam u) =
      compOp (smMomContModel P).innerHam u' := by
    refine PiLp.ext fun A => ?_
    rw [smWeylGaugeU_apply]
    have hsub : (⟨u'.val A, u'.2 A⟩ : polyGaussCore (d := 43)) =
      ∑ B : Finset (Fin 96), (smWeylFermiCLM g t (occ B)) A •
        ⟨smWeylBosU g t (u.val B), smWeylBosU_mem_core g t ⟨u.val B, u.2 B⟩⟩ := by
      apply Subtype.ext; dsimp only [u']; rw [smWeylGaugeU_apply]; simp
    change ∑ B : Finset (Fin 96), (smWeylFermiCLM g t (occ B)) A •
        smWeylBosU g t ((smMomContModel P).innerHam ⟨u.val B, u.2 B⟩) =
      (smMomContModel P).innerHam ⟨u'.val A, u'.2 A⟩
    rw [hsub, map_sum]
    exact Finset.sum_congr rfl fun B _ => by
      rw [map_smul, smWeylBosU_comm_innerHam P hP g t ⟨u.val B, u.2 B⟩]
  have hK : ∀ j : Fin 3,
      smWeylGaugeU g t (tensorMatOp (xL (smKCoord j)) (toFermiMatrix (smDirac1P j)) u) =
        tensorMatOp (xL (smKCoord j)) (toFermiMatrix (smDirac1P j)) u' := fun j => by
    have h := smWeylGaugeU_conj_mat g t (smDirac1P j) (xL (smKCoord j)) (xL (smKCoord j))
      (smWeylBosU_comm_xK g t j) u
    rwa [smWeylGen1PExp_conj_dirac g j t] at h
  have hQ : ∑ m : Fin 40, smWeylGaugeU g t
        (tensorMatOp (xL (smQCoord m)) (toFermiMatrix (smQuatField1P P Y m)) u) =
      ∑ l : Fin 40, tensorMatOp (xL (smQCoord l)) (toFermiMatrix (smQuatField1P P Y l)) u' := by
    simp_rw [smWeylGaugeU_conj_xQ_step P Y g t _ u]
    exact orth_double_sum_collapse
      (fun r m => smWeylBosMat g t (smQCoord r) (smQCoord m))
      (smWeylBosMat_Q_orth g t)
      (fun r l => tensorMatOp (xL (smQCoord r)) (toFermiMatrix (smQuatField1P P Y l)) u')
  refine (congrArg (smWeylGaugeU g t)
    (smMomContFullHam_eq_of_mass_zero P (smWeylCouplings P Y) (smWeylCouplings_massM0 P Y) u)).trans ?_
  refine Eq.trans ?_
    (smMomContFullHam_eq_of_mass_zero P (smWeylCouplings P Y) (smWeylCouplings_massM0 P Y) u').symm
  have hmap := map_add_add_sum (smWeylGaugeU g t)
    (compOp (smMomContModel P).innerHam u)
    (fun j : Fin 3 => tensorMatOp (xL (smKCoord j)) ((smWeylCouplings P Y).diracA j) u)
    (fun m : Fin 40 => tensorMatOp (xL (smQCoord m)) ((smWeylCouplings P Y).fieldJ m) u)
  have hK' : ∑ j : Fin 3, smWeylGaugeU g t
        (tensorMatOp (xL (smKCoord j)) ((smWeylCouplings P Y).diracA j) u) =
      ∑ j : Fin 3, tensorMatOp (xL (smKCoord j)) ((smWeylCouplings P Y).diracA j) u' :=
    Finset.sum_congr rfl fun j _ => by
      simpa only [smWeylCouplings_diracA] using hK j
  have hQ' : ∑ m : Fin 40, smWeylGaugeU g t
        (tensorMatOp (xL (smQCoord m)) ((smWeylCouplings P Y).fieldJ m) u) =
      ∑ m : Fin 40, tensorMatOp (xL (smQCoord m)) ((smWeylCouplings P Y).fieldJ m) u' := by
    simpa only [smWeylCouplings_fieldJ] using hQ
  exact hmap.trans (congrArg₂ (· + ·) (congrArg₂ (· + ·) hB hK') hQ')

set_option maxRecDepth 4000 in
/-- **Unconditional Stone-flow commutation on the full coupled inner space**
`L²(ℝ³_k × ℝ⁴⁰_Q) ⊗ FermiFock 96` (all 12 global `SU(3)_C × SU(2)_L × U(1)_Y` generators). -/
theorem smWeylGaugeU_comm_innerStoneFlow (P : SmParams) (hP : IsPhysicalGaugeParams P)
    (Y : SmYukawaData)
    (T : UnboundedSelfAdjoint (CoupledSpace (L2d 43) (Finset (Fin 96))))
    (hT : IsSelfAdjointExtension (smMomContFullHam P (smWeylCouplings P Y)) T.op)
    (g : Fin 12) (t s : ℝ) :
    (smWeylGaugeU g t).toLinearIsometry.toContinuousLinearMap.comp (T.stoneU s) =
      (T.stoneU s).comp (smWeylGaugeU g t).toLinearIsometry.toContinuousLinearMap :=
  unitary_comm_esaStoneFlow_of_core
    (smMomContFullHam P (smWeylCouplings P Y))
    (coupledCore_dense polyGaussCore_dense)
    (coupledFullHam_symmetricOn (smMomContScalarData P) _)
    (smWeyl96_momCont_h_esa P Y)
    T hT (smWeylGaugeU g t)
    (smWeylGaugeU_mem_core g t)
    (fun v => by rw [smWeylGaugeU_symm]; exact smWeylGaugeU_mem_core g (-t) v)
    (smWeylGaugeU_comm_fullHam P hP Y g t) s

/-- **Positive-definite Weyl-gauge inner `SU(3)_C × SU(2)_L × U(1)_Y` singlet Hilbert space:**
a closed subspace of `L²(ℝ³_k × ℝ⁴⁰_Q) ⊗ FermiFock 96` — zero ghosts, zero Krein metric. -/
def smWeylInnerSinglet : Submodule ℂ (CoupledSpace (L2d 43) (Finset (Fin 96))) :=
  ⨅ (g : Fin 12) (t : ℝ),
    LinearMap.ker ((smWeylGaugeU g t).toLinearIsometry.toContinuousLinearMap.toLinearMap -
      LinearMap.id)

private theorem isClosed_fixedSubmodule {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (U : Fin 12 → ℝ → (H ≃ₗᵢ[ℂ] H)) :
    IsClosed ((⨅ (g : Fin 12) (t : ℝ),
      LinearMap.ker ((U g t).toLinearIsometry.toContinuousLinearMap.toLinearMap -
        LinearMap.id) : Submodule ℂ H) : Set H) := by
  have hset : ((⨅ (g : Fin 12) (t : ℝ),
      LinearMap.ker ((U g t).toLinearIsometry.toContinuousLinearMap.toLinearMap -
        LinearMap.id) : Submodule ℂ H) : Set H) =
      ⋂ (g : Fin 12) (t : ℝ), {v | U g t v - v = 0} := by
    ext v; simp [LinearMap.mem_ker]
  rw [hset]
  exact isClosed_iInter fun g => isClosed_iInter fun t =>
    isClosed_eq ((U g t).continuous.sub continuous_id) continuous_const

theorem isClosed_smWeylInnerSinglet :
    IsClosed (smWeylInnerSinglet : Set (CoupledSpace (L2d 43) (Finset (Fin 96)))) :=
  isClosed_fixedSubmodule smWeylGaugeU

/-- Nontrivial even-parity singlet state: Gaussian ground packet × fermionic vacuum `|∅⟩`. -/
def smWeylInnerVac : CoupledSpace (L2d 43) (Finset (Fin 96)) :=
  WithLp.toLp 2 fun A => if A = ∅ then pgLp 1 else 0

private theorem pgLp_one_ne_zero_43 : pgLp (1 : MvPolynomial (Fin 43) ℂ) ≠ 0 := by
  intro h1
  have hpos : (0 : ℝ) < ‖pgLp (1 : MvPolynomial (Fin 43) ℂ)‖ ^ 2 := by
    have hhm := BookProof.HermiteProductBasis.inner_pgLp_hermiteMv
      (0 : Fin 43 →₀ ℕ) (0 : Fin 43 →₀ ℕ)
    have h1eq : BookProof.HermiteProductCore.hermiteMv (0 : Fin 43 →₀ ℕ) = 1 := by
      simp [BookProof.HermiteProductCore.hermiteMv, BookProof.HermiteProductCore.hermiteFactor_zero]
    rw [h1eq] at hhm
    have hr := congrArg Complex.re hhm
    simp only [inner_self_eq_norm_sq_to_K, Complex.coe_algebraMap, ← Complex.ofReal_pow,
      Complex.ofReal_re, Finsupp.coe_zero, Pi.zero_apply] at hr
    rw [hr]
    refine Finset.prod_pos fun _ _ => ?_
    rw [BookProof.HermiteCore.hermiteInner, BookProof.HermiteCore.hermiteR_zero, mul_one,
      BookProof.HermiteCore.gint_one]
    exact Real.sqrt_pos.mpr (by positivity)
  rw [h1] at hpos; simp at hpos

set_option maxRecDepth 4000 in
theorem smWeylInnerVac_ne_zero : smWeylInnerVac ≠ 0 := by
  intro h0
  have h1 := congrArg (fun v : CoupledSpace (L2d 43) (Finset (Fin 96)) => v ∅) h0
  simp only [smWeylInnerVac, ite_true, PiLp.zero_apply] at h1
  exact pgLp_one_ne_zero_43 h1

set_option maxRecDepth 4000 in
theorem smWeylInnerSinglet_mem_vac : smWeylInnerVac ∈ smWeylInnerSinglet := by
  refine (Submodule.mem_iInf _).mpr fun g => (Submodule.mem_iInf _).mpr fun t => ?_
  change smWeylGaugeU g t smWeylInnerVac - smWeylInnerVac = 0
  refine sub_eq_zero.mpr (PiLp.ext fun A => ?_)
  change ∑ B : Finset (Fin 96), (smWeylFermiCLM g t (occ B)) A •
      smWeylBosU g t (if B = ∅ then pgLp 1 else 0) = if A = ∅ then pgLp 1 else 0
  rw [Finset.sum_eq_single ∅]
  · rw [if_pos rfl, smWeylBosU_pgLp,
      show (rotPoly (smWeylBosMat g t)) (1 : MvPolynomial (Fin 43) ℂ) = 1 from map_one _,
      show smWeylFermiCLM g t (occ ∅) = occ ∅ from smWeylFermiCLM_fix_vac g t]
    simp only [occ, EuclideanSpace.single_apply]
    split_ifs <;> simp
  · intro B _ hB; simp [hB]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Nontrivial odd-parity singlet state: Gaussian ground packet × single right-handed neutrino `|ν_R⟩`. -/
def smWeylInnerNuR : CoupledSpace (L2d 43) (Finset (Fin 96)) :=
  WithLp.toLp 2 fun A => if A = {smNuRMode} then pgLp 1 else 0

set_option maxRecDepth 4000 in
theorem smWeylInnerNuR_ne_zero : smWeylInnerNuR ≠ 0 := by
  intro h0
  have h1 := congrArg (fun v : CoupledSpace (L2d 43) (Finset (Fin 96)) => v {smNuRMode}) h0
  simp only [smWeylInnerNuR, ite_true, PiLp.zero_apply] at h1
  exact pgLp_one_ne_zero_43 h1

set_option maxRecDepth 4000 in
theorem smWeylInnerSinglet_mem_nuR : smWeylInnerNuR ∈ smWeylInnerSinglet := by
  refine (Submodule.mem_iInf _).mpr fun g => (Submodule.mem_iInf _).mpr fun t => ?_
  change smWeylGaugeU g t smWeylInnerNuR - smWeylInnerNuR = 0
  refine sub_eq_zero.mpr (PiLp.ext fun A => ?_)
  change ∑ B : Finset (Fin 96), (smWeylFermiCLM g t (occ B)) A •
      smWeylBosU g t (if B = {smNuRMode} then pgLp 1 else 0) =
    if A = {smNuRMode} then pgLp 1 else 0
  rw [Finset.sum_eq_single {smNuRMode}]
  · rw [if_pos rfl, smWeylBosU_pgLp,
      show rotPoly (smWeylBosMat g t) (1 : MvPolynomial (Fin 43) ℂ) = 1 from map_one _,
      show smWeylFermiCLM g t (occ {smNuRMode}) = occ {smNuRMode} from
        smWeylFermiCLM_fix_nuR g t]
    simp only [occ, EuclideanSpace.single_apply]
    split_ifs <;> simp
  · intro B _ hB; simp [hB]
  · intro h; exact absurd (Finset.mem_univ _) h

set_option maxRecDepth 4000 in
/-- **Unitary flow invariance of `smWeylInnerSinglet`.** -/
theorem smWeylInnerSinglet_stoneU_mem (P : SmParams) (hP : IsPhysicalGaugeParams P)
    (Y : SmYukawaData)
    (T : UnboundedSelfAdjoint (CoupledSpace (L2d 43) (Finset (Fin 96))))
    (hT : IsSelfAdjointExtension (smMomContFullHam P (smWeylCouplings P Y)) T.op)
    (s : ℝ) {v : CoupledSpace (L2d 43) (Finset (Fin 96))}
    (hv : v ∈ smWeylInnerSinglet) :
    T.stoneU s v ∈ smWeylInnerSinglet := by
  refine (Submodule.mem_iInf _).mpr fun g => (Submodule.mem_iInf _).mpr fun t => ?_
  have hgv : smWeylGaugeU g t v = v :=
    sub_eq_zero.mp (LinearMap.mem_ker.mp ((Submodule.mem_iInf _).mp
      ((Submodule.mem_iInf _).mp hv g) t))
  have hcomm := congrArg (fun L => L v) (smWeylGaugeU_comm_innerStoneFlow P hP Y T hT g t s)
  change smWeylGaugeU g t (T.stoneU s v) - T.stoneU s v = 0
  refine sub_eq_zero.mpr ?_
  simpa only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometryEquiv.coe_toLinearIsometry, hgv] using hcomm

/-! ## Part 6 — Graded Outer Fock Space `Γ_s(H_even) ⊗̂ Γ_a(H_odd)` Weyl-Gauge Singlet -/

/-- Fermionic sector unitary lift `Γ^a_n(U)` preserving `cfermionicProj`. -/
theorem gammaSectorCLM_comm_csignRep (Hs : IPSpace) (U : Hs.carrier →L[ℂ] Hs.carrier)
    (hU : ∀ x : Hs.carrier, ‖U x‖ = ‖x‖) (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    (gammaSectorCLM Hs U hU n).toLinearMap.comp ((csignRep Hs n).act σ) =
      ((csignRep Hs n).act σ).comp (gammaSectorCLM Hs U hU n).toLinearMap := by
  have hact : ∀ (y : (Hs.pow n).carrier),
      (csignRep Hs n).act σ (sectorEmb Hs n y) =
        ((Equiv.Perm.sign σ : ℤ) : ℂ) • sectorEmb Hs n ((permRep Hs n).act σ y) := by
    intro y
    change (signRep Hs n).completionRep.act σ (y : fockSector Hs n) = _
    rw [(signRep Hs n).completionRep_act_coe σ y]
    change ((((Equiv.Perm.sign σ : ℤ) : ℂ) • ((permRep Hs n).act σ y) : (Hs.pow n).carrier) :
      fockSector Hs n) = _
    rw [UniformSpace.Completion.coe_smul]; rfl
  have hcont : Continuous ((csignRep Hs n).act σ) :=
    (LinearIsometry.mk ((csignRep Hs n).act σ) fun x => by
      have hi := (csignRep Hs n).act_inner σ x x
      have hr := congrArg Complex.re hi
      simp only [inner_self_eq_norm_sq_to_K, Complex.coe_algebraMap, ← Complex.ofReal_pow,
        Complex.ofReal_re] at hr
      nlinarith [norm_nonneg ((csignRep Hs n).act σ x), norm_nonneg x]).continuous
  refine LinearMap.ext fun z => ?_
  refine congrFun (Continuous.ext_on UniformSpace.Completion.denseRange_coe
    ((gammaSectorCLM Hs U hU n).continuous.comp hcont)
    (hcont.comp (gammaSectorCLM Hs U hU n).continuous) ?_) z
  rintro _ ⟨y, rfl⟩
  change gammaSectorCLM Hs U hU n ((csignRep Hs n).act σ (sectorEmb Hs n y)) =
    (csignRep Hs n).act σ (gammaSectorCLM Hs U hU n (sectorEmb Hs n y))
  rw [hact y, map_smul, gammaSectorCLM_coe, gammaSectorCLM_coe, hact]
  have hcomm := gammaSectorCLM_comm_cpermRep Hs U hU n σ (sectorEmb Hs n y)
  simp only [
    show (cpermRep Hs n).act σ (sectorEmb Hs n y) = sectorEmb Hs n ((permRep Hs n).act σ y)
      from (permRep Hs n).completionRep_act_coe σ y,
    gammaSectorCLM_coe,
    show (cpermRep Hs n).act σ (sectorEmb Hs n (gammaPowIsometry Hs U hU n y)) =
      sectorEmb Hs n ((permRep Hs n).act σ (gammaPowIsometry Hs U hU n y))
      from (permRep Hs n).completionRep_act_coe σ _] at hcomm
  rw [hcomm]

theorem gammaSectorCLM_mem_cfermionic (Hs : IPSpace) (U : Hs.carrier →L[ℂ] Hs.carrier)
    (hU : ∀ x : Hs.carrier, ‖U x‖ = ‖x‖) (n : ℕ) (x : sector (cfermionicProj Hs n)) :
    gammaSectorCLM Hs U hU n (x : fockSector Hs n) ∈ sector (cfermionicProj Hs n) := by
  change gammaSectorCLM Hs U hU n (x : fockSector Hs n) ∈ LinearMap.range (csignRep Hs n).avgProj
  rw [BookProof.GroupAverage.UnitaryRep.mem_range_avgProj_iff]
  intro σ
  have hx := (BookProof.GroupAverage.UnitaryRep.mem_range_avgProj_iff (csignRep Hs n)).mp x.2 σ
  have hc := congrArg (fun L => L (x : fockSector Hs n)) (gammaSectorCLM_comm_csignRep Hs U hU n σ)
  change gammaSectorCLM Hs U hU n ((csignRep Hs n).act σ (x : fockSector Hs n)) =
    (csignRep Hs n).act σ (gammaSectorCLM Hs U hU n (x : fockSector Hs n)) at hc
  rw [← hc, hx]

/-- Restriction of `gammaSectorCLM` to the antisymmetric sector `sector (cfermionicProj Hs n)`. -/
def gammaFermionicSectorCLM (Hs : IPSpace) (U : Hs.carrier →L[ℂ] Hs.carrier)
    (hU : ∀ x : Hs.carrier, ‖U x‖ = ‖x‖) (n : ℕ) :
    sector (cfermionicProj Hs n) →L[ℂ] sector (cfermionicProj Hs n) :=
  LinearMap.mkContinuous
    { toFun := fun x =>
        ⟨gammaSectorCLM Hs U hU n (x : fockSector Hs n), gammaSectorCLM_mem_cfermionic Hs U hU n x⟩
      map_add' := fun x y => Subtype.ext (map_add (gammaSectorCLM Hs U hU n) _ _)
      map_smul' := fun c x => Subtype.ext (map_smul (gammaSectorCLM Hs U hU n) _ _) }
    1 (fun x => by
      change ‖gammaSectorCLM Hs U hU n (x : fockSector Hs n)‖ ≤ 1 * ‖(x : fockSector Hs n)‖
      rw [one_mul, norm_gammaSectorCLM])

/-- Second-quantized unitary `Γ^a(U)` on `hfermionicFock Hs`. -/
def gammaFermionicCompleteCLM (Hs : IPSpace) (U : Hs.carrier →L[ℂ] Hs.carrier)
    (hU : ∀ x : Hs.carrier, ‖U x‖ = ‖x‖) : hfermionicFock Hs →L[ℂ] hfermionicFock Hs :=
  LinearMap.mkContinuous
    { toFun := fun x => ⟨fun n => gammaFermionicSectorCLM Hs U hU n (x n), by
        refine memℓp_gen ?_
        have hx := (lp.memℓp x).summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
        exact hx.congr fun n => by
          symm
          change ‖gammaSectorCLM Hs U hU n (x n : fockSector Hs n)‖ ^ (2 : ℝ≥0∞).toReal = _
          rw [norm_gammaSectorCLM]; rfl⟩
      map_add' := fun x y => lp.ext (funext fun n => by simp)
      map_smul' := fun c x => lp.ext (funext fun n => by simp) }
    1 (fun x => by
      rw [one_mul]
      refine lp.norm_le_of_tsum_le (by norm_num) (norm_nonneg x) ?_
      rw [lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) x]
      refine le_of_eq (tsum_congr fun n => ?_)
      change ‖gammaSectorCLM Hs U hU n (x n : fockSector Hs n)‖ ^ (2 : ℝ≥0∞).toReal = _
      rw [norm_gammaSectorCLM]; rfl)

/-- Unitary equivalence `Γ^a(U) : hfermionicFock Hs ≃ₗᵢ[ℂ] hfermionicFock Hs`. -/
def gammaFermionicEquiv (Hs : IPSpace) (U : Hs.carrier ≃ₗᵢ[ℂ] Hs.carrier) :
    hfermionicFock Hs ≃ₗᵢ[ℂ] hfermionicFock Hs :=
  let Uc := U.toLinearIsometry.toContinuousLinearMap
  let Ucinv := U.symm.toLinearIsometry.toContinuousLinearMap
  let F := gammaFermionicCompleteCLM Hs Uc U.norm_map
  let G := gammaFermionicCompleteCLM Hs Ucinv U.symm.norm_map
  have hcomp_pow : ∀ (V₁ V₂ : Hs.carrier →L[ℂ] Hs.carrier) (h1 : ∀ x, ‖V₁ x‖ = ‖x‖)
      (h2 : ∀ x, ‖V₂ x‖ = ‖x‖) (h12 : V₁.comp V₂ = 1) (n : ℕ),
      (gammaSectorCLM Hs V₁ h1 n).comp (gammaSectorCLM Hs V₂ h2 n) = 1 := by
    intro V₁ V₂ h1 h2 h12 n
    refine ContinuousLinearMap.ext fun z => ?_
    refine congrFun (Continuous.ext_on UniformSpace.Completion.denseRange_coe
      ((gammaSectorCLM Hs V₁ h1 n).continuous.comp (gammaSectorCLM Hs V₂ h2 n).continuous)
      continuous_id ?_) z
    rintro _ ⟨y, rfl⟩
    change gammaSectorCLM Hs V₁ h1 n (gammaSectorCLM Hs V₂ h2 n (sectorEmb Hs n y)) =
      sectorEmb Hs n y
    rw [gammaSectorCLM_coe, gammaSectorCLM_coe]
    have hpow_comp : ∀ (k : ℕ) (y : (Hs.pow k).carrier),
        gammaPowIsometry Hs V₁ h1 k (gammaPowIsometry Hs V₂ h2 k y) = y := by
      intro k
      induction k with
      | zero => intro y; rfl
      | succ k ih =>
        intro y
        induction y using TensorProduct.induction_on with
        | zero => simp
        | tmul a b =>
          change (V₁ (V₂ a)) ⊗ₜ[ℂ] gammaPowIsometry Hs V₁ h1 k (gammaPowIsometry Hs V₂ h2 k b) =
            a ⊗ₜ[ℂ] b
          have ha : V₁ (V₂ a) = a := congrArg (fun L => L a) h12
          rw [ha, ih b]
        | add x y hx hy => simp [map_add, hx, hy]
    exact congrArg (sectorEmb Hs n) (hpow_comp n y)
  { toFun := F
    invFun := G
    map_add' := F.map_add
    map_smul' := F.map_smul
    left_inv := fun x => lp.ext (funext fun n => Subtype.ext <| by
      change (gammaSectorCLM Hs Ucinv U.symm.norm_map n)
        (gammaSectorCLM Hs Uc U.norm_map n (x n : fockSector Hs n)) = (x n : fockSector Hs n)
      exact congrArg (fun L => L (x n : fockSector Hs n))
        (hcomp_pow Ucinv Uc U.symm.norm_map U.norm_map
          (ContinuousLinearMap.ext fun y => U.symm_apply_apply y) n))
    right_inv := fun x => lp.ext (funext fun n => Subtype.ext <| by
      change (gammaSectorCLM Hs Uc U.norm_map n)
        (gammaSectorCLM Hs Ucinv U.symm.norm_map n (x n : fockSector Hs n)) = (x n : fockSector Hs n)
      exact congrArg (fun L => L (x n : fockSector Hs n))
        (hcomp_pow Uc Ucinv U.norm_map U.symm.norm_map
          (ContinuousLinearMap.ext fun y => U.apply_symm_apply y) n))
    norm_map' := fun x => by
      have h1 : ‖F x‖ ≤ ‖x‖ := (F.le_opNorm x).trans (by
        have hle : ‖F‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y => by
          rw [one_mul]
          refine lp.norm_le_of_tsum_le (by norm_num) (norm_nonneg y) ?_
          rw [lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) y]
          refine le_of_eq (tsum_congr fun n => ?_)
          change ‖gammaSectorCLM Hs Uc U.norm_map n (y n : fockSector Hs n)‖ ^ (2 : ℝ≥0∞).toReal = _
          rw [norm_gammaSectorCLM]; rfl
        nlinarith [norm_nonneg x])
      have h2 : ‖G (F x)‖ ≤ ‖F x‖ := by
        have hle : ‖G‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y => by
          rw [one_mul]
          refine lp.norm_le_of_tsum_le (by norm_num) (norm_nonneg y) ?_
          rw [lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) y]
          refine le_of_eq (tsum_congr fun n => ?_)
          change ‖gammaSectorCLM Hs Ucinv U.symm.norm_map n (y n : fockSector Hs n)‖ ^
            (2 : ℝ≥0∞).toReal = _
          rw [norm_gammaSectorCLM]; rfl
        exact (G.le_opNorm (F x)).trans (by nlinarith [norm_nonneg (F x)])
      have heq : G (F x) = x := lp.ext (funext fun n => Subtype.ext <| by
        change (gammaSectorCLM Hs Ucinv U.symm.norm_map n)
          (gammaSectorCLM Hs Uc U.norm_map n (x n : fockSector Hs n)) = (x n : fockSector Hs n)
        exact congrArg (fun L => L (x n : fockSector Hs n))
          (hcomp_pow Ucinv Uc U.symm.norm_map U.norm_map
            (ContinuousLinearMap.ext fun y => U.symm_apply_apply y) n))
      rw [heq] at h2
      change ‖F x‖ = ‖x‖
      linarith }

/-- Completed Hilbert tensor product of two unitary equivalences. -/
def ctensorEquiv (H1 H2 : IPSpace)
    (U1 : H1.carrier ≃ₗᵢ[ℂ] H1.carrier) (U2 : H2.carrier ≃ₗᵢ[ℂ] H2.carrier) :
    ctensor H1 H2 ≃ₗᵢ[ℂ] ctensor H1 H2 :=
  let m12 := TensorProduct.mapIsometry U1.toLinearIsometry U2.toLinearIsometry
  let m21 := TensorProduct.mapIsometry U1.symm.toLinearIsometry U2.symm.toLinearIsometry
  let F : ctensor H1 H2 → ctensor H1 H2 := UniformSpace.Completion.map (⇑m12)
  let G : ctensor H1 H2 → ctensor H1 H2 := UniformSpace.Completion.map (⇑m21)
  have h12_uc : UniformContinuous (⇑m12) := m12.isometry.uniformContinuous
  have h21_uc : UniformContinuous (⇑m21) := m21.isometry.uniformContinuous
  have hlin_add : ∀ x y : ctensor H1 H2, F (x + y) = F x + F y := fun x y => by
    refine UniformSpace.Completion.induction_on₂ x y
      (isClosed_eq ((UniformSpace.Completion.continuous_map (f := ⇑m12)).comp continuous_add)
        (((UniformSpace.Completion.continuous_map (f := ⇑m12)).comp continuous_fst).add
          ((UniformSpace.Completion.continuous_map (f := ⇑m12)).comp continuous_snd)))
      fun a b => ?_
    show UniformSpace.Completion.map (⇑m12) (↑a + ↑b) =
      UniformSpace.Completion.map (⇑m12) ↑a + UniformSpace.Completion.map (⇑m12) ↑b
    rw [← UniformSpace.Completion.coe_add, UniformSpace.Completion.map_coe h12_uc,
      UniformSpace.Completion.map_coe h12_uc, UniformSpace.Completion.map_coe h12_uc,
      map_add, UniformSpace.Completion.coe_add]
  have hlin_smul : ∀ (c : ℂ) (x : ctensor H1 H2), F (c • x) = c • F x := fun c x => by
    refine UniformSpace.Completion.induction_on x
      (isClosed_eq ((UniformSpace.Completion.continuous_map (f := ⇑m12)).comp (continuous_const_smul c))
        ((continuous_const_smul c).comp (UniformSpace.Completion.continuous_map (f := ⇑m12))))
      fun a => ?_
    show UniformSpace.Completion.map (⇑m12) (c • ↑a) = c • UniformSpace.Completion.map (⇑m12) ↑a
    rw [← UniformSpace.Completion.coe_smul, UniformSpace.Completion.map_coe h12_uc,
      UniformSpace.Completion.map_coe h12_uc, map_smul, UniformSpace.Completion.coe_smul]
  { toFun := F
    invFun := G
    map_add' := hlin_add
    map_smul' := hlin_smul
    left_inv := fun x => by
      refine UniformSpace.Completion.induction_on x
        (isClosed_eq ((UniformSpace.Completion.continuous_map (f := ⇑m21)).comp
          (UniformSpace.Completion.continuous_map (f := ⇑m12))) continuous_id) fun y => ?_
      change UniformSpace.Completion.map (⇑m21) (UniformSpace.Completion.map (⇑m12) ↑y) = ↑y
      rw [UniformSpace.Completion.map_coe h12_uc, UniformSpace.Completion.map_coe h21_uc]
      congr 1
      induction y using TensorProduct.induction_on with
      | zero => simp
      | tmul a b => simp [m12, m21]
      | add u v hu hv => simp [map_add, hu, hv]
    right_inv := fun x => by
      refine UniformSpace.Completion.induction_on x
        (isClosed_eq ((UniformSpace.Completion.continuous_map (f := ⇑m12)).comp
          (UniformSpace.Completion.continuous_map (f := ⇑m21))) continuous_id) fun y => ?_
      change UniformSpace.Completion.map (⇑m12) (UniformSpace.Completion.map (⇑m21) ↑y) = ↑y
      rw [UniformSpace.Completion.map_coe h21_uc, UniformSpace.Completion.map_coe h12_uc]
      congr 1
      induction y using TensorProduct.induction_on with
      | zero => simp
      | tmul a b => simp [m12, m21]
      | add u v hu hv => simp [map_add, hu, hv]
    norm_map' := fun x => by
      refine UniformSpace.Completion.induction_on x
        (isClosed_eq (continuous_norm.comp (UniformSpace.Completion.continuous_map (f := ⇑m12)))
          continuous_norm)
        fun y => ?_
      change ‖UniformSpace.Completion.map (⇑m12) ↑y‖ = ‖(↑y : ctensor H1 H2)‖
      rw [UniformSpace.Completion.map_coe h12_uc, UniformSpace.Completion.norm_coe,
        UniformSpace.Completion.norm_coe, m12.norm_map] }

private theorem smWeylFermiCLM_occ_preserves_parity (g : Fin 12) (t : ℝ)
    {S T : Finset (Fin 96)} (h : S.card % 2 ≠ T.card % 2) :
    (smWeylFermiCLM g t (occ T)) S = 0 := by
  have hm := smWeylFermiMat_preserves_parity g t h
  have hinner : (inner ℂ (occ S) (smWeylFermiCLM g t (occ T)) : ℂ) =
      (smWeylFermiCLM g t (occ T)) S := by
    change inner ℂ (EuclideanSpace.single S (1 : ℂ)) (smWeylFermiCLM g t (occ T)) = _
    rw [EuclideanSpace.inner_single_left]; simp
  simpa [smWeylFermiMat, fermiOpMatrix, hinner] using hm

set_option maxRecDepth 4000 in
/-- Parity-even restriction of `smWeylGaugeU`. -/
def smWeylEvenU (g : Fin 12) (t : ℝ) :
    SmEvenSpace.carrier ≃ₗᵢ[ℂ] SmEvenSpace.carrier :=
  coupledUnitary (smWeylBosU g t) (smWeylFermiCLM g t) (smWeylFermiCLM g (-t))
    (by rw [smWeylFermiCLM_add, neg_add_cancel, smWeylFermiCLM_zero])
    (by rw [smWeylFermiCLM_add, add_neg_cancel, smWeylFermiCLM_zero])
    (smWeylFermiCLM_adjoint g t) Subtype.val Subtype.val_injective
    (fun A S h => smWeylFermiCLM_occ_preserves_parity g t (fun heq => by
      have hAe : A.1.card % 2 = 0 := by have := A.2; exact Nat.even_iff.mp this
      have hSe : Even S.card := Nat.even_iff.mpr (heq.trans hAe)
      exact h ⟨S, hSe⟩ rfl))
    (fun A S h => smWeylFermiCLM_occ_preserves_parity g (-t) (fun heq => by
      have hAe : A.1.card % 2 = 0 := by have := A.2; exact Nat.even_iff.mp this
      have hSe : Even S.card := Nat.even_iff.mpr (heq.trans hAe)
      exact h ⟨S, hSe⟩ rfl))

set_option maxRecDepth 4000 in
/-- Parity-odd restriction of `smWeylGaugeU`. -/
def smWeylOddU (g : Fin 12) (t : ℝ) :
    SmOddSpace.carrier ≃ₗᵢ[ℂ] SmOddSpace.carrier :=
  coupledUnitary (smWeylBosU g t) (smWeylFermiCLM g t) (smWeylFermiCLM g (-t))
    (by rw [smWeylFermiCLM_add, neg_add_cancel, smWeylFermiCLM_zero])
    (by rw [smWeylFermiCLM_add, add_neg_cancel, smWeylFermiCLM_zero])
    (smWeylFermiCLM_adjoint g t) Subtype.val Subtype.val_injective
    (fun A S h => smWeylFermiCLM_occ_preserves_parity g t (fun heq => by
      have hAo : A.1.card % 2 = 1 := Nat.odd_iff.mp A.2
      have hSo : Odd S.card := Nat.odd_iff.mpr (heq.trans hAo)
      exact h ⟨S, hSo⟩ rfl))
    (fun A S h => smWeylFermiCLM_occ_preserves_parity g (-t) (fun heq => by
      have hAo : A.1.card % 2 = 1 := Nat.odd_iff.mp A.2
      have hSo : Odd S.card := Nat.odd_iff.mpr (heq.trans hAo)
      exact h ⟨S, hSo⟩ rfl))

private theorem smWeylEvenU_apply (g : Fin 12) (t : ℝ)
    (v : CoupledSpace (L2d 43) EvenOcc) (A : EvenOcc) :
    (smWeylEvenU g t v).ofLp A =
      ∑ B : EvenOcc, (smWeylFermiCLM g t (occ B.1)) A.1 • smWeylBosU g t (v.ofLp B) :=
  coupledUnitary_apply _ _ _ _ _ _ _ _ _ _ v A

private theorem smWeylEvenU_symm (g : Fin 12) (t : ℝ) :
    (smWeylEvenU g t).symm = smWeylEvenU g (-t) := by
  refine LinearIsometryEquiv.ext fun (v : CoupledSpace (L2d 43) EvenOcc) =>
    PiLp.ext fun (A : EvenOcc) => ?_
  have h1 : ((smWeylEvenU g t).symm v).ofLp A =
      ∑ B : EvenOcc, (smWeylFermiCLM g (-t) (occ B.1)) A.1 • (smWeylBosU g t).symm (v.ofLp B) :=
    coupledUnitary_symm_apply _ _ _ _ _ _ _ _ _ _ v A
  have h2 := smWeylEvenU_apply g (-t) v A
  rw [h1, h2, smWeylBosU_symm]

private theorem smWeylOddU_apply (g : Fin 12) (t : ℝ)
    (v : CoupledSpace (L2d 43) OddOcc) (A : OddOcc) :
    (smWeylOddU g t v).ofLp A =
      ∑ B : OddOcc, (smWeylFermiCLM g t (occ B.1)) A.1 • smWeylBosU g t (v.ofLp B) :=
  coupledUnitary_apply _ _ _ _ _ _ _ _ _ _ v A

private theorem smWeylOddU_symm (g : Fin 12) (t : ℝ) :
    (smWeylOddU g t).symm = smWeylOddU g (-t) := by
  refine LinearIsometryEquiv.ext fun (v : CoupledSpace (L2d 43) OddOcc) =>
    PiLp.ext fun (A : OddOcc) => ?_
  have h1 : ((smWeylOddU g t).symm v).ofLp A =
      ∑ B : OddOcc, (smWeylFermiCLM g (-t) (occ B.1)) A.1 • (smWeylBosU g t).symm (v.ofLp B) :=
    coupledUnitary_symm_apply _ _ _ _ _ _ _ _ _ _ v A
  have h2 := smWeylOddU_apply g (-t) v A
  rw [h1, h2, smWeylBosU_symm]

set_option maxRecDepth 4000 in
/-- **Global `SU(3)_C × SU(2)_L × U(1)_Y` unitary on the graded outer Fock space**
`Γ_s(H_even) ⊗̂ Γ_a(H_odd)`. -/
def smWeylGradedOuterU (g : Fin 12) (t : ℝ) :
    GradedOuterFock SmEvenSpace SmOddSpace ≃ₗᵢ[ℂ] GradedOuterFock SmEvenSpace SmOddSpace :=
  ctensorEquiv (hbosonicFockIP SmEvenSpace) (hfermionicFockIP SmOddSpace)
    (gammaBosonicEquiv SmEvenSpace (smWeylEvenU g t))
    (gammaFermionicEquiv SmOddSpace (smWeylOddU g t))

set_option maxRecDepth 4000 in
/-- Helper: `smWeylEvenU` / `smWeylOddU` preserve core and commute with the parity-restricted SM
inner Hamiltonian. -/
theorem smWeylEvenU_mem_core (g : Fin 12) (t : ℝ)
    (u : coupledCore (polyGaussCore (d := 43)) EvenOcc) :
    smWeylEvenU g t u.1 ∈ coupledCore (polyGaussCore (d := 43)) EvenOcc := by
  intro A
  change ∑ B : EvenOcc, (smWeylFermiCLM g t (occ B.1)) A.1 • smWeylBosU g t (u.1 B) ∈
    polyGaussCore (d := 43)
  exact Submodule.sum_mem _ fun B _ =>
    Submodule.smul_mem _ _ (smWeylBosU_mem_core g t ⟨u.1 B, u.2 B⟩)

set_option maxRecDepth 4000 in
theorem smWeylOddU_mem_core (g : Fin 12) (t : ℝ)
    (u : coupledCore (polyGaussCore (d := 43)) OddOcc) :
    smWeylOddU g t u.1 ∈ coupledCore (polyGaussCore (d := 43)) OddOcc := by
  intro A
  change ∑ B : OddOcc, (smWeylFermiCLM g t (occ B.1)) A.1 • smWeylBosU g t (u.1 B) ∈
    polyGaussCore (d := 43)
  exact Submodule.sum_mem _ fun B _ =>
    Submodule.smul_mem _ _ (smWeylBosU_mem_core g t ⟨u.1 B, u.2 B⟩)

/-- **Polymorphic parity-restricted commutation:** derived from full-space commutation via
zero-extension into `CoupledSpace H ι`. -/
private theorem sector_comm_smMomContFullHam
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (D : Submodule ℂ H) (B : D →ₗ[ℂ] H)
    (Tdirac : Fin 3 → D →ₗ[ℂ] H) (Tfield : Fin 40 → D →ₗ[ℂ] H)
    (Adirac : Fin 3 → Matrix ι ι ℂ) (Afield : Fin 40 → Matrix ι ι ℂ)
    (Ub : H ≃ₗᵢ[ℂ] H) (Uf : ι → ι → ℂ)
    (U_full : CoupledSpace H ι ≃ₗᵢ[ℂ] CoupledSpace H ι)
    (hUf_eq : ∀ v S, U_full v S = ∑ T : ι, Uf S T • Ub (v T))
    (hUf_mem : ∀ w : coupledCore D ι, U_full w.1 ∈ coupledCore D ι)
    (p : ι → Prop) [DecidablePred p]
    (hpar : ∀ S T : ι, p T → ¬ p S → Uf S T = 0)
    (hpar_d : ∀ j S (T : {x // p x}), Adirac j S T.1 = 0 ∨ p S)
    (hpar_f : ∀ m S (T : {x // p x}), Afield m S T.1 = 0 ∨ p S)
    (U_sec : CoupledSpace H {x // p x} ≃ₗᵢ[ℂ] CoupledSpace H {x // p x})
    (hUs_eq : ∀ v A, U_sec v A = ∑ B : {x // p x}, Uf A.1 B.1 • Ub (v B))
    (hUs_mem : ∀ u : coupledCore D {x // p x}, U_sec u.1 ∈ coupledCore D {x // p x})
    (hfull_comm : ∀ w : coupledCore D ι,
      U_full (compOp B w + (∑ j, tensorMatOp (Tdirac j) (Adirac j) w) +
          (∑ m, tensorMatOp (Tfield m) (Afield m) w)) =
        compOp B ⟨U_full w.1, hUf_mem w⟩ +
          (∑ j, tensorMatOp (Tdirac j) (Adirac j) ⟨U_full w.1, hUf_mem w⟩) +
          (∑ m, tensorMatOp (Tfield m) (Afield m) ⟨U_full w.1, hUf_mem w⟩))
    (u : coupledCore D {x // p x}) :
    U_sec (compOp B u +
        (∑ j, tensorMatOp (Tdirac j) (fun a b => Adirac j a.1 b.1) u) +
        (∑ m, tensorMatOp (Tfield m) (fun a b => Afield m a.1 b.1) u)) =
      compOp B ⟨U_sec u.1, hUs_mem u⟩ +
        (∑ j, tensorMatOp (Tdirac j) (fun a b => Adirac j a.1 b.1) ⟨U_sec u.1, hUs_mem u⟩) +
        (∑ m, tensorMatOp (Tfield m) (fun a b => Afield m a.1 b.1) ⟨U_sec u.1, hUs_mem u⟩) := by
  let emb : CoupledSpace H {x // p x} → CoupledSpace H ι :=
    fun v => WithLp.toLp 2 fun S => if hS : p S then v ⟨S, hS⟩ else 0
  have hemb_core : emb u.1 ∈ coupledCore D ι := fun S => by
    dsimp [emb]; split_ifs with hS
    · exact u.2 ⟨S, hS⟩
    · exact Submodule.zero_mem _
  have hsum_sub : ∀ (f : ι → H), (∀ S, ¬ p S → f S = 0) →
      ∑ S : ι, f S = ∑ S : {x // p x}, f S.1 := fun f hf => by
    rw [← Finset.sum_subset (s₁ := Finset.univ.filter p) (Finset.subset_univ _)]
    · rw [Finset.sum_subtype (Finset.univ.filter p) (p := p) (fun _ => by simp)]
    · intro S _ hS; exact hf S (by simpa using hS)
  have hemb_U : ∀ S : ι, U_full (emb u.1) S = emb (U_sec u.1) S := fun S => by
    rw [hUf_eq]
    dsimp only [emb]
    split_ifs with hS
    · rw [hUs_eq]
      exact (hsum_sub _ fun T hT => by simp [emb, hT]).trans
        (Finset.sum_congr rfl fun T _ => by simp [emb, T.2])
    · exact Finset.sum_eq_zero fun T _ => by
        by_cases hT : p T
        · rw [hpar S T hT hS, zero_smul]
        · simp [emb, hT]
  let w : coupledCore D ι := ⟨emb u.1, hemb_core⟩
  refine PiLp.ext fun A => ?_
  have hpt := congrArg (fun v : CoupledSpace H ι => v.ofLp A.1) (hfull_comm w)
  have hL : U_full (compOp B w + (∑ j, tensorMatOp (Tdirac j) (Adirac j) w) +
        (∑ m, tensorMatOp (Tfield m) (Afield m) w)) A.1 =
      U_sec (compOp B u +
        (∑ j, tensorMatOp (Tdirac j) (fun a b => Adirac j a.1 b.1) u) +
        (∑ m, tensorMatOp (Tfield m) (fun a b => Afield m a.1 b.1) u)) A := by
    rw [hUf_eq, hUs_eq]
    refine (hsum_sub _ fun S hS => ?_).trans (Finset.sum_congr rfl fun S _ => ?_)
    · have hz1 : compOp B w S = 0 := by
        have hsub : (⟨w.1 S, w.2 S⟩ : D) = 0 := Subtype.ext (by simp [w, emb, hS])
        change B ⟨w.1 S, w.2 S⟩ = 0; rw [hsub, map_zero]
      have hz2 : ∀ j, tensorMatOp (Tdirac j) (Adirac j) w S = 0 := fun j =>
        Finset.sum_eq_zero fun T _ => by
          by_cases hT : p T
          · rw [(hpar_d j S ⟨T, hT⟩).resolve_right hS, zero_smul]
          · have hsub : (⟨w.1 T, w.2 T⟩ : D) = 0 := Subtype.ext (by simp [w, emb, hT])
            change Adirac j S T • Tdirac j ⟨w.1 T, w.2 T⟩ = 0; rw [hsub, map_zero, smul_zero]
      have hz3 : ∀ m, tensorMatOp (Tfield m) (Afield m) w S = 0 := fun m =>
        Finset.sum_eq_zero fun T _ => by
          by_cases hT : p T
          · rw [(hpar_f m S ⟨T, hT⟩).resolve_right hS, zero_smul]
          · have hsub : (⟨w.1 T, w.2 T⟩ : D) = 0 := Subtype.ext (by simp [w, emb, hT])
            change Afield m S T • Tfield m ⟨w.1 T, w.2 T⟩ = 0; rw [hsub, map_zero, smul_zero]
      have hz : (compOp B w + (∑ j, tensorMatOp (Tdirac j) (Adirac j) w) +
          (∑ m, tensorMatOp (Tfield m) (Afield m) w)) S = 0 := by
        simp only [PiLp.add_apply, WithLp.ofLp_sum, Finset.sum_apply, hz1, hz2, hz3,
          Finset.sum_const_zero, add_zero]
      rw [hz, map_zero, smul_zero]
    · congr 2
      simp only [PiLp.add_apply, WithLp.ofLp_sum, Finset.sum_apply]
      congr 1
      · congr 1
        · change B ⟨w.1 S.1, w.2 S.1⟩ = B ⟨u.1 S, u.2 S⟩
          congr 1; exact Subtype.ext (by simp [w, emb, S.2])
        · refine Finset.sum_congr rfl fun j _ => ?_
          change ∑ T : ι, Adirac j S.1 T • Tdirac j ⟨w.1 T, w.2 T⟩ =
            ∑ T : {x // p x}, Adirac j S.1 T.1 • Tdirac j ⟨u.1 T, u.2 T⟩
          refine (hsum_sub _ fun T hT => ?_).trans (Finset.sum_congr rfl fun T _ => ?_)
          · have hsub : (⟨w.1 T, w.2 T⟩ : D) = 0 := Subtype.ext (by simp [w, emb, hT])
            rw [hsub, map_zero, smul_zero]
          · congr 2; exact Subtype.ext (by simp [w, emb, T.2])
      · refine Finset.sum_congr rfl fun m _ => ?_
        change ∑ T : ι, Afield m S.1 T • Tfield m ⟨w.1 T, w.2 T⟩ =
          ∑ T : {x // p x}, Afield m S.1 T.1 • Tfield m ⟨u.1 T, u.2 T⟩
        refine (hsum_sub _ fun T hT => ?_).trans (Finset.sum_congr rfl fun T _ => ?_)
        · have hsub : (⟨w.1 T, w.2 T⟩ : D) = 0 := Subtype.ext (by simp [w, emb, hT])
          rw [hsub, map_zero, smul_zero]
        · congr 2; exact Subtype.ext (by simp [w, emb, T.2])
  have hR : (compOp B ⟨U_full w.1, hUf_mem w⟩ +
        (∑ j, tensorMatOp (Tdirac j) (Adirac j) ⟨U_full w.1, hUf_mem w⟩) +
        (∑ m, tensorMatOp (Tfield m) (Afield m) ⟨U_full w.1, hUf_mem w⟩)) A.1 =
      (compOp B ⟨U_sec u.1, hUs_mem u⟩ +
        (∑ j, tensorMatOp (Tdirac j) (fun a b => Adirac j a.1 b.1) ⟨U_sec u.1, hUs_mem u⟩) +
        (∑ m, tensorMatOp (Tfield m) (fun a b => Afield m a.1 b.1) ⟨U_sec u.1, hUs_mem u⟩)) A := by
    simp only [PiLp.add_apply, WithLp.ofLp_sum, Finset.sum_apply]
    congr 1
    · congr 1
      · change B ⟨U_full w.1 A.1, hUf_mem w A.1⟩ = B ⟨U_sec u.1 A, hUs_mem u A⟩
        congr 1; exact Subtype.ext (by change U_full (emb u.1) A.1 = _; rw [hemb_U A.1]; simp [emb, A.2])
      · refine Finset.sum_congr rfl fun j _ => ?_
        change ∑ T : ι, Adirac j A.1 T • Tdirac j ⟨U_full w.1 T, hUf_mem w T⟩ =
          ∑ T : {x // p x}, Adirac j A.1 T.1 • Tdirac j ⟨U_sec u.1 T, hUs_mem u T⟩
        refine (hsum_sub _ fun T hT => ?_).trans (Finset.sum_congr rfl fun T _ => ?_)
        · have hsub : (⟨U_full w.1 T, hUf_mem w T⟩ : D) = 0 :=
            Subtype.ext (by change U_full (emb u.1) T = 0; rw [hemb_U T]; simp [emb, hT])
          rw [hsub, map_zero, smul_zero]
        · congr 2; exact Subtype.ext (by change U_full (emb u.1) T.1 = _; rw [hemb_U T.1]; simp [emb, T.2])
    · refine Finset.sum_congr rfl fun m _ => ?_
      change ∑ T : ι, Afield m A.1 T • Tfield m ⟨U_full w.1 T, hUf_mem w T⟩ =
        ∑ T : {x // p x}, Afield m A.1 T.1 • Tfield m ⟨U_sec u.1 T, hUs_mem u T⟩
      refine (hsum_sub _ fun T hT => ?_).trans (Finset.sum_congr rfl fun T _ => ?_)
      · have hsub : (⟨U_full w.1 T, hUf_mem w T⟩ : D) = 0 :=
          Subtype.ext (by change U_full (emb u.1) T = 0; rw [hemb_U T]; simp [emb, hT])
        rw [hsub, map_zero, smul_zero]
      · congr 2; exact Subtype.ext (by change U_full (emb u.1) T.1 = _; rw [hemb_U T.1]; simp [emb, T.2])
  exact hL.symm.trans (hpt.trans hR)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 600000 in
/-- **Parity-restricted commutation:** derived directly from `smWeylGaugeU_comm_fullHam`. -/
private theorem smWeylSector_comm_fullHam (P : SmParams) (hP : IsPhysicalGaugeParams P)
    (Y : SmYukawaData) (g : Fin 12) (t : ℝ)
    (p : Finset (Fin 96) → Prop) [DecidablePred p]
    (hpar : ∀ A B : Finset (Fin 96), p B → ¬ p A → (smWeylFermiCLM g t (occ B)) A = 0)
    (u : coupledCore (polyGaussCore (d := 43)) {S : Finset (Fin 96) // p S})
    (U_sec : CoupledSpace (L2d 43) {S : Finset (Fin 96) // p S} ≃ₗᵢ[ℂ]
      CoupledSpace (L2d 43) {S : Finset (Fin 96) // p S})
    (hU_eq : ∀ v (A : {S : Finset (Fin 96) // p S}),
      U_sec v A = ∑ B : {S : Finset (Fin 96) // p S},
        (smWeylFermiCLM g t (occ B.1)) A.1 • smWeylBosU g t (v B))
    (hU_mem : ∀ v : coupledCore (polyGaussCore (d := 43)) {S : Finset (Fin 96) // p S},
      U_sec v.1 ∈ coupledCore (polyGaussCore (d := 43)) {S : Finset (Fin 96) // p S})
    (C_sec : SmCoupledCouplings {S : Finset (Fin 96) // p S})
    (hC_dirac : ∀ j (A B : {S : Finset (Fin 96) // p S}),
      C_sec.diracA j A B = (smWeylCouplings P Y).diracA j A.1 B.1)
    (hC_field : ∀ m (A B : {S : Finset (Fin 96) // p S}),
      C_sec.fieldJ m A B = (smWeylCouplings P Y).fieldJ m A.1 B.1)
    (hC_mass : C_sec.massM0 = 0)
    (hC_par_d : ∀ j A (B : {S : Finset (Fin 96) // p S}),
      (smWeylCouplings P Y).diracA j A B.1 = 0 ∨ p A)
    (hC_par_f : ∀ m A (B : {S : Finset (Fin 96) // p S}),
      (smWeylCouplings P Y).fieldJ m A B.1 = 0 ∨ p A) :
    U_sec (smMomContFullHam P C_sec u) =
      smMomContFullHam P C_sec ⟨U_sec u.1, hU_mem u⟩ := by
  have hm0_sec : ∀ v : coupledCore (polyGaussCore (d := 43)) {S : Finset (Fin 96) // p S},
      smMomContFullHam P C_sec v =
        compOp (smMomContModel P).innerHam v +
          (∑ j, tensorMatOp (xL (smKCoord j)) (fun a b => (smWeylCouplings P Y).diracA j a.1 b.1) v) +
          (∑ m, tensorMatOp (xL (smQCoord m)) (fun a b => (smWeylCouplings P Y).fieldJ m a.1 b.1) v) := by
    intro v
    rw [smMomContFullHam_eq_of_mass_zero P C_sec hC_mass v]
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) rfl ?_) ?_
    · exact Finset.sum_congr rfl fun j _ => PiLp.ext fun A => by
        simp only [tensorMatOp, matAct, LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk]
        exact Finset.sum_congr rfl fun B _ => by rw [hC_dirac]
    · exact Finset.sum_congr rfl fun m _ => PiLp.ext fun A => by
        simp only [tensorMatOp, matAct, LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk]
        exact Finset.sum_congr rfl fun B _ => by rw [hC_field]
  refine (congrArg U_sec (hm0_sec u)).trans
    (Eq.trans ?_ (hm0_sec ⟨U_sec u.1, hU_mem u⟩).symm)
  refine sector_comm_smMomContFullHam (polyGaussCore (d := 43)) (smMomContModel P).innerHam
    (fun j => xL (smKCoord j)) (fun m => xL (smQCoord m))
    (smWeylCouplings P Y).diracA (smWeylCouplings P Y).fieldJ
    (smWeylBosU g t) (fun A B => (smWeylFermiCLM g t (occ B)) A)
    (smWeylGaugeU g t) (smWeylGaugeU_apply g t) (smWeylGaugeU_mem_core g t)
    p hpar hC_par_d hC_par_f U_sec hU_eq hU_mem ?_ u
  intro w
  exact (congrArg (smWeylGaugeU g t)
    (smMomContFullHam_eq_of_mass_zero P (smWeylCouplings P Y) (smWeylCouplings_massM0 P Y) w)).symm.trans
    ((smWeylGaugeU_comm_fullHam P hP Y g t w).trans
      (smMomContFullHam_eq_of_mass_zero P (smWeylCouplings P Y) (smWeylCouplings_massM0 P Y)
        ⟨smWeylGaugeU g t w.1, smWeylGaugeU_mem_core g t w⟩))

/-- Helper: a unitary equivalence preserving a one-particle domain `D` lifts to a linear
automorphism of `((domSpace Hs D).pow n)` intertwining `inclPow` and `derPow` with
`gammaPowIsometry`. -/
private def domPowMap (Hs : IPSpace) (D : Submodule ℂ Hs.carrier)
    (U : Hs.carrier ≃ₗᵢ[ℂ] Hs.carrier) (hU : ∀ x : D, U x.1 ∈ D) :
    ∀ n : ℕ, ((domSpace Hs D).pow n).carrier →ₗ[ℂ] ((domSpace Hs D).pow n).carrier
  | 0 => LinearMap.id
  | n + 1 =>
      TensorProduct.map
        { toFun := fun a : D => ⟨U a.1, hU a⟩
          map_add' := fun a b => Subtype.ext (U.map_add a.1 b.1)
          map_smul' := fun c a => Subtype.ext (U.map_smul c a.1) }
        (domPowMap Hs D U hU n)

private theorem inclPow_domPowMap (Hs : IPSpace) (D : Submodule ℂ Hs.carrier)
    (U : Hs.carrier ≃ₗᵢ[ℂ] Hs.carrier) (hU : ∀ x : D, U x.1 ∈ D) :
    ∀ (n : ℕ) (w : ((domSpace Hs D).pow n).carrier),
      inclPow Hs D n (domPowMap Hs D U hU n w) =
        gammaPowIsometry Hs U.toLinearIsometry.toContinuousLinearMap U.norm_map n
          (inclPow Hs D n w)
  | 0, _ => rfl
  | n + 1, w => by
      induction w using TensorProduct.induction_on with
      | zero => simp
      | tmul a b =>
        change U a.1 ⊗ₜ[ℂ] inclPow Hs D n (domPowMap Hs D U hU n b) =
          U a.1 ⊗ₜ[ℂ] gammaPowIsometry Hs _ _ n (inclPow Hs D n b)
        rw [inclPow_domPowMap Hs D U hU n b]
      | add x y hx hy => simp [map_add, hx, hy]

private theorem derPow_domPowMap (Hs : IPSpace) (D : Submodule ℂ Hs.carrier)
    (A : D →ₗ[ℂ] Hs.carrier) (U : Hs.carrier ≃ₗᵢ[ℂ] Hs.carrier)
    (hU : ∀ x : D, U x.1 ∈ D)
    (hcomm : ∀ x : D, U (A x) = A ⟨U x.1, hU x⟩) :
    ∀ (n : ℕ) (w : ((domSpace Hs D).pow n).carrier),
      derPow Hs D A n (domPowMap Hs D U hU n w) =
        gammaPowIsometry Hs U.toLinearIsometry.toContinuousLinearMap U.norm_map n
          (derPow Hs D A n w)
  | 0, _ => by simp
  | n + 1, w => by
      induction w using TensorProduct.induction_on with
      | zero => simp
      | tmul a b =>
        simp only [domPowMap, TensorProduct.map_tmul, derPow_tmul, map_add,
          gammaPowIsometry_tmul]
        change A ⟨U a.1, hU a⟩ ⊗ₜ[ℂ] inclPow Hs D n (domPowMap Hs D U hU n b) +
            U a.1 ⊗ₜ[ℂ] derPow Hs D A n (domPowMap Hs D U hU n b) =
          U (A a) ⊗ₜ[ℂ] gammaPowIsometry Hs _ _ n (inclPow Hs D n b) +
            U a.1 ⊗ₜ[ℂ] gammaPowIsometry Hs _ _ n (derPow Hs D A n b)
        rw [hcomm a, inclPow_domPowMap Hs D U hU n b, derPow_domPowMap Hs D A U hU hcomm n b]
      | add x y hx hy => simp [map_add, hx, hy]

private theorem gammaBosonicEquiv_mem_dom (Hs : IPSpace) (D : Submodule ℂ Hs.carrier)
    (U : Hs.carrier ≃ₗᵢ[ℂ] Hs.carrier) (hU : ∀ x : D, U x.1 ∈ D)
    (v : hbosonicFockDom Hs D) :
    gammaBosonicEquiv Hs U (v : hbosonicFock Hs) ∈ hbosonicFockDom Hs D := by
  refine ⟨Set.Finite.subset v.2.1 fun n hn => ?_, fun n => ?_⟩
  · intro hv0
    apply hn
    apply Subtype.ext
    change gammaSectorCLM Hs _ _ n (v.val n : fockSector Hs n) = 0
    have : (v.val n : fockSector Hs n) = 0 := congrArg Subtype.val hv0
    rw [this, map_zero]
  · obtain ⟨w, ⟨w0, hw0⟩, hwe⟩ := v.2.2 n
    change sectorEmb Hs n w = (v.val n : fockSector Hs n) at hwe
    refine ⟨inclPow Hs D n (domPowMap Hs D U hU n w0),
      ⟨domPowMap Hs D U hU n w0, rfl⟩, ?_⟩
    change sectorEmb Hs n (inclPow Hs D n (domPowMap Hs D U hU n w0)) =
      gammaSectorCLM Hs _ _ n (v.val n : fockSector Hs n)
    rw [← hwe, gammaSectorCLM_coe, ← hw0]
    exact congrArg (sectorEmb Hs n) (inclPow_domPowMap Hs D U hU n w0)

private theorem gammaBosonicEquiv_comm_op (Hs : IPSpace) (D : Submodule ℂ Hs.carrier)
    (A : D →ₗ[ℂ] Hs.carrier) (U : Hs.carrier ≃ₗᵢ[ℂ] Hs.carrier)
    (hU : ∀ x : D, U x.1 ∈ D)
    (hcomm : ∀ x : D, U (A x) = A ⟨U x.1, hU x⟩)
    (v : hbosonicFockDom Hs D) :
    gammaBosonicEquiv Hs U (hbosonicFockOp Hs D A v) =
      hbosonicFockOp Hs D A ⟨gammaBosonicEquiv Hs U (v : hbosonicFock Hs),
        gammaBosonicEquiv_mem_dom Hs D U hU v⟩ := by
  refine lp.ext (funext fun n => Subtype.ext ?_)
  obtain ⟨w, ⟨w0, hw0⟩, hwe⟩ := v.2.2 n
  have hL : ((gammaBosonicEquiv Hs U (hbosonicFockOp Hs D A v) : hbosonicFock Hs) n :
      fockSector Hs n) =
      gammaSectorCLM Hs _ _ n (fockSectorOp Hs D A n ⟨(v.val n : fockSector Hs n), v.2.2 n⟩) := rfl
  have hR : ((hbosonicFockOp Hs D A ⟨gammaBosonicEquiv Hs U (v : hbosonicFock Hs),
        gammaBosonicEquiv_mem_dom Hs D U hU v⟩ : hbosonicFock Hs) n : fockSector Hs n) =
      fockSectorOp Hs D A n
        ⟨gammaSectorCLM Hs _ _ n (v.val n : fockSector Hs n),
          (gammaBosonicEquiv_mem_dom Hs D U hU v).2 n⟩ := rfl
  rw [hL, hR]
  have h1 : fockSectorOp Hs D A n ⟨(v.val n : fockSector Hs n), v.2.2 n⟩ =
      sectorEmb Hs n (derPow Hs D A n w0) := by
    change sectorEmb Hs n w = (v.val n : fockSector Hs n) at hwe
    have hv_eq : (v.val n : fockSector Hs n) = sectorEmb Hs n (inclPow Hs D n w0) :=
      hwe.symm.trans (congrArg (sectorEmb Hs n) hw0.symm)
    let x0 : ↥(LinearMap.range (inclPow Hs D n).toLinearMap) := ⟨inclPow Hs D n w0, ⟨w0, rfl⟩⟩
    rw [show fockSectorOp Hs D A n _ = pushOp (sectorEmb Hs n) (sectorOp Hs D A n) _ from rfl,
      pushOp_apply (sectorEmb Hs n) (sectorOp Hs D A n) _ x0 hv_eq,
      sectorOp_apply Hs D A n x0 w0 rfl]
  have h2 : gammaSectorCLM Hs U.toLinearIsometry.toContinuousLinearMap U.norm_map n
        (v.val n : fockSector Hs n) =
      sectorEmb Hs n (inclPow Hs D n (domPowMap Hs D U hU n w0)) := by
    change sectorEmb Hs n w = (v.val n : fockSector Hs n) at hwe
    rw [← hwe, gammaSectorCLM_coe, ← hw0]
    exact congrArg (sectorEmb Hs n) (inclPow_domPowMap Hs D U hU n w0).symm
  let x1 : ↥(LinearMap.range (inclPow Hs D n).toLinearMap) :=
    ⟨inclPow Hs D n (domPowMap Hs D U hU n w0), ⟨domPowMap Hs D U hU n w0, rfl⟩⟩
  rw [h1, gammaSectorCLM_coe,
    show fockSectorOp Hs D A n _ = pushOp (sectorEmb Hs n) (sectorOp Hs D A n) _ from rfl,
    pushOp_apply (sectorEmb Hs n) (sectorOp Hs D A n) _ x1 h2,
    sectorOp_apply Hs D A n x1 (domPowMap Hs D U hU n w0) rfl,
    derPow_domPowMap Hs D A U hU hcomm n w0]

private theorem gammaFermionicEquiv_mem_dom (Hs : IPSpace) (D : Submodule ℂ Hs.carrier)
    (U : Hs.carrier ≃ₗᵢ[ℂ] Hs.carrier) (hU : ∀ x : D, U x.1 ∈ D)
    (v : hfermionicFockDom Hs D) :
    gammaFermionicEquiv Hs U (v : hfermionicFock Hs) ∈ hfermionicFockDom Hs D := by
  refine ⟨Set.Finite.subset v.2.1 fun n hn => ?_, fun n => ?_⟩
  · intro hv0
    apply hn
    apply Subtype.ext
    change gammaSectorCLM Hs U.toLinearIsometry.toContinuousLinearMap U.norm_map n
      (v.val n : fockSector Hs n) = 0
    have : (v.val n : fockSector Hs n) = 0 := congrArg Subtype.val hv0
    rw [this, map_zero]
  · obtain ⟨w, ⟨w0, hw0⟩, hwe⟩ := v.2.2 n
    change sectorEmb Hs n w = (v.val n : fockSector Hs n) at hwe
    refine ⟨inclPow Hs D n (domPowMap Hs D U hU n w0),
      ⟨domPowMap Hs D U hU n w0, rfl⟩, ?_⟩
    change sectorEmb Hs n (inclPow Hs D n (domPowMap Hs D U hU n w0)) =
      gammaSectorCLM Hs U.toLinearIsometry.toContinuousLinearMap U.norm_map n
        (v.val n : fockSector Hs n)
    rw [← hwe, gammaSectorCLM_coe, ← hw0]
    exact congrArg (sectorEmb Hs n) (inclPow_domPowMap Hs D U hU n w0)

private theorem gammaFermionicEquiv_comm_op (Hs : IPSpace) (D : Submodule ℂ Hs.carrier)
    (A : D →ₗ[ℂ] Hs.carrier) (U : Hs.carrier ≃ₗᵢ[ℂ] Hs.carrier)
    (hU : ∀ x : D, U x.1 ∈ D)
    (hcomm : ∀ x : D, U (A x) = A ⟨U x.1, hU x⟩)
    (v : hfermionicFockDom Hs D) :
    gammaFermionicEquiv Hs U (hfermionicFockOp Hs D A v) =
      hfermionicFockOp Hs D A ⟨gammaFermionicEquiv Hs U (v : hfermionicFock Hs),
        gammaFermionicEquiv_mem_dom Hs D U hU v⟩ := by
  refine lp.ext (funext fun n => Subtype.ext ?_)
  obtain ⟨w, ⟨w0, hw0⟩, hwe⟩ := v.2.2 n
  have hL : ((gammaFermionicEquiv Hs U (hfermionicFockOp Hs D A v) : hfermionicFock Hs) n :
      fockSector Hs n) =
      gammaSectorCLM Hs U.toLinearIsometry.toContinuousLinearMap U.norm_map n
        (fockSectorOp Hs D A n ⟨(v.val n : fockSector Hs n), v.2.2 n⟩) := rfl
  have hR : ((hfermionicFockOp Hs D A ⟨gammaFermionicEquiv Hs U (v : hfermionicFock Hs),
        gammaFermionicEquiv_mem_dom Hs D U hU v⟩ : hfermionicFock Hs) n : fockSector Hs n) =
      fockSectorOp Hs D A n
        ⟨gammaSectorCLM Hs U.toLinearIsometry.toContinuousLinearMap U.norm_map n
          (v.val n : fockSector Hs n),
          (gammaFermionicEquiv_mem_dom Hs D U hU v).2 n⟩ := rfl
  rw [hL, hR]
  have h1 : fockSectorOp Hs D A n ⟨(v.val n : fockSector Hs n), v.2.2 n⟩ =
      sectorEmb Hs n (derPow Hs D A n w0) := by
    change sectorEmb Hs n w = (v.val n : fockSector Hs n) at hwe
    have hv_eq : (v.val n : fockSector Hs n) = sectorEmb Hs n (inclPow Hs D n w0) :=
      hwe.symm.trans (congrArg (sectorEmb Hs n) hw0.symm)
    let x0 : ↥(LinearMap.range (inclPow Hs D n).toLinearMap) := ⟨inclPow Hs D n w0, ⟨w0, rfl⟩⟩
    rw [show fockSectorOp Hs D A n _ = pushOp (sectorEmb Hs n) (sectorOp Hs D A n) _ from rfl,
      pushOp_apply (sectorEmb Hs n) (sectorOp Hs D A n) _ x0 hv_eq,
      sectorOp_apply Hs D A n x0 w0 rfl]
  have h2 : gammaSectorCLM Hs U.toLinearIsometry.toContinuousLinearMap U.norm_map n
        (v.val n : fockSector Hs n) =
      sectorEmb Hs n (inclPow Hs D n (domPowMap Hs D U hU n w0)) := by
    change sectorEmb Hs n w = (v.val n : fockSector Hs n) at hwe
    rw [← hwe, gammaSectorCLM_coe, ← hw0]
    exact congrArg (sectorEmb Hs n) (inclPow_domPowMap Hs D U hU n w0).symm
  let x1 : ↥(LinearMap.range (inclPow Hs D n).toLinearMap) :=
    ⟨inclPow Hs D n (domPowMap Hs D U hU n w0), ⟨domPowMap Hs D U hU n w0, rfl⟩⟩
  rw [h1, gammaSectorCLM_coe,
    show fockSectorOp Hs D A n _ = pushOp (sectorEmb Hs n) (sectorOp Hs D A n) _ from rfl,
    pushOp_apply (sectorEmb Hs n) (sectorOp Hs D A n) _ x1 h2,
    sectorOp_apply Hs D A n x1 (domPowMap Hs D U hU n w0) rfl,
    derPow_domPowMap Hs D A U hU hcomm n w0]

private theorem ctensorEquiv_mem_cpairDom (H1 H2 : IPSpace)
    (D1 : Submodule ℂ H1.carrier) (D2 : Submodule ℂ H2.carrier)
    (U1 : H1.carrier ≃ₗᵢ[ℂ] H1.carrier) (U2 : H2.carrier ≃ₗᵢ[ℂ] H2.carrier)
    (h1 : ∀ x : D1, U1 x.1 ∈ D1) (h2 : ∀ x : D2, U2 x.1 ∈ D2)
    (u : cpairDom H1 H2 D1 D2) :
    ctensorEquiv H1 H2 U1 U2 (u : ctensor H1 H2) ∈ cpairDom H1 H2 D1 D2 := by
  obtain ⟨_, ⟨x0, rfl⟩, hu⟩ := u.2
  have hmap : ∀ z : D1 ⊗[ℂ] D2,
      TensorProduct.mapIsometry U1.toLinearIsometry U2.toLinearIsometry (inclPair H1 H2 D1 D2 z) ∈
        LinearMap.range (inclPair H1 H2 D1 D2).toLinearMap := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => exact ⟨0, by simp⟩
    | tmul a b =>
      refine ⟨⟨U1 a.1, h1 a⟩ ⊗ₜ[ℂ] ⟨U2 b.1, h2 b⟩, rfl⟩
    | add x y hx hy =>
      obtain ⟨x', hx'⟩ := hx; obtain ⟨y', hy'⟩ := hy
      exact ⟨x' + y', by simp [map_add, hx', hy']⟩
  obtain ⟨y0, hy0⟩ := hmap x0
  refine ⟨inclPair H1 H2 D1 D2 y0, ⟨y0, rfl⟩, ?_⟩
  change pairEmb H1 H2 (inclPair H1 H2 D1 D2 y0) = ctensorEquiv H1 H2 U1 U2 (u : ctensor H1 H2)
  change pairEmb H1 H2 (inclPair H1 H2 D1 D2 x0) = (u : ctensor H1 H2) at hu
  rw [← hu]
  change pairEmb H1 H2 (inclPair H1 H2 D1 D2 y0) =
    UniformSpace.Completion.map
      (TensorProduct.mapIsometry U1.toLinearIsometry U2.toLinearIsometry)
      (inclPair H1 H2 D1 D2 x0 : UniformSpace.Completion (H1.carrier ⊗[ℂ] H2.carrier))
  rw [UniformSpace.Completion.map_coe
    (TensorProduct.mapIsometry U1.toLinearIsometry U2.toLinearIsometry).isometry.uniformContinuous]
  exact congrArg (pairEmb H1 H2) hy0

private theorem ctensorEquiv_comm_cpairOp (H1 H2 : IPSpace)
    (D1 : Submodule ℂ H1.carrier) (D2 : Submodule ℂ H2.carrier)
    (A1 : D1 →ₗ[ℂ] H1.carrier) (A2 : D2 →ₗ[ℂ] H2.carrier)
    (U1 : H1.carrier ≃ₗᵢ[ℂ] H1.carrier) (U2 : H2.carrier ≃ₗᵢ[ℂ] H2.carrier)
    (h1 : ∀ x : D1, U1 x.1 ∈ D1) (h2 : ∀ x : D2, U2 x.1 ∈ D2)
    (hc1 : ∀ x : D1, U1 (A1 x) = A1 ⟨U1 x.1, h1 x⟩)
    (hc2 : ∀ x : D2, U2 (A2 x) = A2 ⟨U2 x.1, h2 x⟩)
    (u : cpairDom H1 H2 D1 D2) :
    ctensorEquiv H1 H2 U1 U2 (cpairOp H1 H2 D1 D2 A1 A2 u) =
      cpairOp H1 H2 D1 D2 A1 A2
        ⟨ctensorEquiv H1 H2 U1 U2 (u : ctensor H1 H2),
          ctensorEquiv_mem_cpairDom H1 H2 D1 D2 U1 U2 h1 h2 u⟩ := by
  let m12 := TensorProduct.mapIsometry U1.toLinearIsometry U2.toLinearIsometry
  let d12 : (D1 ⊗[ℂ] D2) →ₗ[ℂ] (D1 ⊗[ℂ] D2) :=
    TensorProduct.map
      { toFun := fun a : D1 => ⟨U1 a.1, h1 a⟩
        map_add' := fun a b => Subtype.ext (U1.map_add a.1 b.1)
        map_smul' := fun c a => Subtype.ext (U1.map_smul c a.1) }
      { toFun := fun b : D2 => ⟨U2 b.1, h2 b⟩
        map_add' := fun a b => Subtype.ext (U2.map_add a.1 b.1)
        map_smul' := fun c a => Subtype.ext (U2.map_smul c a.1) }
  have hincl : ∀ z : D1 ⊗[ℂ] D2,
      inclPair H1 H2 D1 D2 (d12 z) = m12 (inclPair H1 H2 D1 D2 z) := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => rfl
    | add x y hx hy => simp [map_add, hx, hy]
  have hsum : ∀ z : D1 ⊗[ℂ] D2,
      sumPoly H1 H2 D1 D2 A1 A2 (d12 z) = m12 (sumPoly H1 H2 D1 D2 A1 A2 z) := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      simp only [d12, TensorProduct.map_tmul, sumPoly_tmul, map_add]
      change A1 ⟨U1 a.1, h1 a⟩ ⊗ₜ[ℂ] U2 b.1 + U1 a.1 ⊗ₜ[ℂ] A2 ⟨U2 b.1, h2 b⟩ =
        U1 (A1 a) ⊗ₜ[ℂ] U2 b.1 + U1 a.1 ⊗ₜ[ℂ] U2 (A2 b)
      rw [hc1 a, hc2 b]
    | add x y hx hy => simp [map_add, hx, hy]
  obtain ⟨_, ⟨x0, rfl⟩, hu⟩ := u.2
  have hL : cpairOp H1 H2 D1 D2 A1 A2 u = pairEmb H1 H2 (sumPoly H1 H2 D1 D2 A1 A2 x0) :=
    cpairOp_apply H1 H2 D1 D2 A1 A2 u x0 (by rw [← hu]; rfl)
  have hUx : ctensorEquiv H1 H2 U1 U2 (u : ctensor H1 H2) =
      pairEmb H1 H2 (inclPair H1 H2 D1 D2 (d12 x0)) := by
    rw [← hu, hincl x0]
    change UniformSpace.Completion.map m12
        (inclPair H1 H2 D1 D2 x0 : UniformSpace.Completion (H1.carrier ⊗[ℂ] H2.carrier)) =
      pairEmb H1 H2 (m12 (inclPair H1 H2 D1 D2 x0))
    rw [UniformSpace.Completion.map_coe m12.isometry.uniformContinuous]
    rfl
  rw [hL, cpairOp_apply H1 H2 D1 D2 A1 A2 _ (d12 x0) hUx, hsum x0]
  change UniformSpace.Completion.map m12
      (sumPoly H1 H2 D1 D2 A1 A2 x0 : UniformSpace.Completion (H1.carrier ⊗[ℂ] H2.carrier)) =
    pairEmb H1 H2 (m12 (sumPoly H1 H2 D1 D2 A1 A2 x0))
  rw [UniformSpace.Completion.map_coe m12.isometry.uniformContinuous]
  rfl

private theorem toFermiMatrix_parity_zero
    (M : Matrix SmMatterIndex SmMatterIndex ℂ) {A B : Finset (Fin 96)}
    (hne : A.card % 2 ≠ B.card % 2) : toFermiMatrix M A B = 0 := by
  have hcomm := congrArg (fun L : FermiFock 96 →ₗ[ℂ] FermiFock 96 => (L (occ B)) A)
    (BookProof.SmFullMatter.fockParity_fermiBilin
      (M.submatrix smMatterMode.symm smMatterMode.symm))
  have hpt : ∀ S : Finset (Fin 96), BookProof.SmFullMatter.fockParity (occ S) =
      BookProof.SmFullMatter.fockSign S • occ S := fun S => by
    ext U; rw [BookProof.SmFullMatter.fockParity_apply, occ]
    by_cases hU : U = S <;> simp [hU]
  simp only [LinearMap.comp_apply, BookProof.SmFullMatter.fockParity_apply, hpt,
    map_smul, PiLp.smul_apply, smul_eq_mul] at hcomm
  have hsA : BookProof.SmFullMatter.fockSign A = (-1 : ℂ) ^ (A.card % 2) := by
    unfold BookProof.SmFullMatter.fockSign
    rw [← Nat.div_add_mod A.card 2, pow_add, pow_mul]; norm_num
  have hsB : BookProof.SmFullMatter.fockSign B = (-1 : ℂ) ^ (B.card % 2) := by
    unfold BookProof.SmFullMatter.fockSign
    rw [← Nat.div_add_mod B.card 2, pow_add, pow_mul]; norm_num
  have hneg : BookProof.SmFullMatter.fockSign A = -BookProof.SmFullMatter.fockSign B := by
    rw [hsA, hsB]
    have h1 := Nat.mod_lt A.card (by norm_num : 0 < 2)
    have h2 := Nat.mod_lt B.card (by norm_num : 0 < 2)
    interval_cases A.card % 2 <;> interval_cases B.card % 2 <;> simp_all
  have h2 : (2 : ℂ) * (BookProof.SmFullMatter.fockSign B * (matterBilin M (occ B)) A) = 0 := by
    rw [hneg] at hcomm
    dsimp only [matterBilin] at *
    linear_combination -hcomm
  have hsB_ne : BookProof.SmFullMatter.fockSign B ≠ 0 := by
    rw [hsB]; exact pow_ne_zero _ (by norm_num)
  have hz : (matterBilin M (occ B)) A = 0 :=
    (mul_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left (by norm_num))).resolve_left hsB_ne
  have hinner : (inner ℂ (occ A) (matterBilin M (occ B)) : ℂ) = (matterBilin M (occ B)) A := by
    change inner ℂ (EuclideanSpace.single A (1 : ℂ)) (matterBilin M (occ B)) = _
    rw [EuclideanSpace.inner_single_left]; simp
  simpa [toFermiMatrix, fermiOpMatrix, hinner] using hz

private theorem restrictEven_diracA (C : SmCoupledCouplings (Finset (Fin 96)))
    (j : Fin 3) (A B : EvenOcc) : (restrictEven C).diracA j A B = C.diracA j A.1 B.1 := rfl
private theorem restrictEven_fieldJ (C : SmCoupledCouplings (Finset (Fin 96)))
    (m : Fin 40) (A B : EvenOcc) : (restrictEven C).fieldJ m A B = C.fieldJ m A.1 B.1 := rfl
private theorem restrictEven_massM0 (C : SmCoupledCouplings (Finset (Fin 96)))
    (h : C.massM0 = 0) : (restrictEven C).massM0 = 0 := by
  ext A B; change C.massM0 A.1 B.1 = 0; rw [h]; rfl

private theorem restrictOdd_diracA (C : SmCoupledCouplings (Finset (Fin 96)))
    (j : Fin 3) (A B : OddOcc) : (restrictOdd C).diracA j A B = C.diracA j A.1 B.1 := rfl
private theorem restrictOdd_fieldJ (C : SmCoupledCouplings (Finset (Fin 96)))
    (m : Fin 40) (A B : OddOcc) : (restrictOdd C).fieldJ m A B = C.fieldJ m A.1 B.1 := rfl
private theorem restrictOdd_massM0 (C : SmCoupledCouplings (Finset (Fin 96)))
    (h : C.massM0 = 0) : (restrictOdd C).massM0 = 0 := by
  ext A B; change C.massM0 A.1 B.1 = 0; rw [h]; rfl

set_option maxRecDepth 4000 in
set_option maxHeartbeats 600000 in
-- reason: instantiates smWeylSector_comm_fullHam on EvenOcc
private theorem smWeylEvenU_comm_fullHam (P : SmParams) (hP : IsPhysicalGaugeParams P)
    (Y : SmYukawaData) (g : Fin 12) (t : ℝ)
    (u : coupledCore (polyGaussCore (d := 43)) EvenOcc) :
    smWeylEvenU g t (smMomContFullHam P (restrictEven (smWeylCouplings P Y)) u) =
      smMomContFullHam P (restrictEven (smWeylCouplings P Y))
        ⟨smWeylEvenU g t u.1, smWeylEvenU_mem_core g t u⟩ := by
  have heven_par : ∀ A B : Finset (Fin 96), Even B.card → ¬ Even A.card → A.card % 2 ≠ B.card % 2 :=
    fun A B hB hA heq => hA (Nat.even_iff.mpr (heq.trans (Nat.even_iff.mp hB)))
  exact smWeylSector_comm_fullHam P hP Y g t (fun S => Even S.card)
    (fun A B hB hA => smWeylFermiCLM_occ_preserves_parity g t (heven_par A B hB hA))
    u (smWeylEvenU g t) (smWeylEvenU_apply g t) (smWeylEvenU_mem_core g t)
    (restrictEven (smWeylCouplings P Y))
    (restrictEven_diracA _) (restrictEven_fieldJ _)
    (restrictEven_massM0 _ (smWeylCouplings_massM0 P Y))
    (fun j A B => by
      by_cases hA : Even A.card
      · exact Or.inr hA
      · exact Or.inl (toFermiMatrix_parity_zero (smDirac1P j) (heven_par A B.1 B.2 hA)))
    (fun m A B => by
      by_cases hA : Even A.card
      · exact Or.inr hA
      · exact Or.inl (toFermiMatrix_parity_zero (smQuatField1P P Y m) (heven_par A B.1 B.2 hA)))

set_option maxRecDepth 4000 in
set_option maxHeartbeats 600000 in
-- reason: instantiates smWeylSector_comm_fullHam on OddOcc
private theorem smWeylOddU_comm_fullHam (P : SmParams) (hP : IsPhysicalGaugeParams P)
    (Y : SmYukawaData) (g : Fin 12) (t : ℝ)
    (u : coupledCore (polyGaussCore (d := 43)) OddOcc) :
    smWeylOddU g t (smMomContFullHam P (restrictOdd (smWeylCouplings P Y)) u) =
      smMomContFullHam P (restrictOdd (smWeylCouplings P Y))
        ⟨smWeylOddU g t u.1, smWeylOddU_mem_core g t u⟩ := by
  have hodd_par : ∀ A B : Finset (Fin 96), Odd B.card → ¬ Odd A.card → A.card % 2 ≠ B.card % 2 :=
    fun A B hB hA heq => hA (Nat.odd_iff.mpr (heq.trans (Nat.odd_iff.mp hB)))
  exact smWeylSector_comm_fullHam P hP Y g t (fun S => Odd S.card)
    (fun A B hB hA => smWeylFermiCLM_occ_preserves_parity g t (hodd_par A B hB hA))
    u (smWeylOddU g t) (smWeylOddU_apply g t) (smWeylOddU_mem_core g t)
    (restrictOdd (smWeylCouplings P Y))
    (restrictOdd_diracA _) (restrictOdd_fieldJ _)
    (restrictOdd_massM0 _ (smWeylCouplings_massM0 P Y))
    (fun j A B => by
      by_cases hA : Odd A.card
      · exact Or.inr hA
      · exact Or.inl (toFermiMatrix_parity_zero (smDirac1P j) (hodd_par A B.1 B.2 hA)))
    (fun m A B => by
      by_cases hA : Odd A.card
      · exact Or.inr hA
      · exact Or.inl (toFermiMatrix_parity_zero (smQuatField1P P Y m) (hodd_par A B.1 B.2 hA)))

set_option maxRecDepth 4000 in
set_option maxHeartbeats 600000 in
/-- **Graded outer `SU(3)_C × SU(2)_L × U(1)_Y` unitary commutes with the unique graded outer
Stone flow on `Γ_s(H_even) ⊗̂ Γ_a(H_odd)`.** -/
theorem smWeylGradedOuterU_comm_outerStoneFlow (P : SmParams) (hP : IsPhysicalGaugeParams P)
    (Y : SmYukawaData)
    (T : UnboundedSelfAdjoint (GradedOuterFock SmEvenSpace SmOddSpace))
    (hT : IsSelfAdjointExtension
      (dGammaGraded SmEvenSpace SmOddSpace
        (coupledCore (polyGaussCore (d := 43)) EvenOcc)
        (coupledCore (polyGaussCore (d := 43)) OddOcc)
        (smMomContFullHam P (restrictEven (smWeylCouplings P Y)))
        (smMomContFullHam P (restrictOdd (smWeylCouplings P Y)))) T.op)
    (g : Fin 12) (t s : ℝ) :
    (smWeylGradedOuterU g t).toLinearIsometry.toContinuousLinearMap.comp (T.stoneU s) =
      (T.stoneU s).comp (smWeylGradedOuterU g t).toLinearIsometry.toContinuousLinearMap := by
  have hcomm_even := smWeylEvenU_comm_fullHam P hP Y g t
  have hcomm_odd := smWeylOddU_comm_fullHam P hP Y g t
  have hsymm_even := smWeylEvenU_symm g t
  have hsymm_odd := smWeylOddU_symm g t
  have hmem_even : ∀ v : hbosonicFockDom SmEvenSpace (coupledCore (polyGaussCore (d := 43)) EvenOcc),
      gammaBosonicEquiv SmEvenSpace (smWeylEvenU g t) (v : hbosonicFock SmEvenSpace) ∈
        hbosonicFockDom SmEvenSpace (coupledCore (polyGaussCore (d := 43)) EvenOcc) :=
    gammaBosonicEquiv_mem_dom SmEvenSpace _ (smWeylEvenU g t) (smWeylEvenU_mem_core g t)
  have hmem_odd : ∀ v : hfermionicFockDom SmOddSpace (coupledCore (polyGaussCore (d := 43)) OddOcc),
      gammaFermionicEquiv SmOddSpace (smWeylOddU g t) (v : hfermionicFock SmOddSpace) ∈
        hfermionicFockDom SmOddSpace (coupledCore (polyGaussCore (d := 43)) OddOcc) :=
    gammaFermionicEquiv_mem_dom SmOddSpace _ (smWeylOddU g t) (smWeylOddU_mem_core g t)
  have hmem_even_inv : ∀ v : hbosonicFockDom SmEvenSpace (coupledCore (polyGaussCore (d := 43)) EvenOcc),
      (gammaBosonicEquiv SmEvenSpace (smWeylEvenU g t)).symm (v : hbosonicFock SmEvenSpace) ∈
        hbosonicFockDom SmEvenSpace (coupledCore (polyGaussCore (d := 43)) EvenOcc) := by
    intro v
    have heq : (gammaBosonicEquiv SmEvenSpace (smWeylEvenU g t)).symm =
        gammaBosonicEquiv SmEvenSpace (smWeylEvenU g (-t)) := by
      refine LinearIsometryEquiv.ext fun x => ?_
      change gammaBosonicCompleteCLM SmEvenSpace (smWeylEvenU g t).symm.toLinearIsometry.toContinuousLinearMap
          (smWeylEvenU g t).symm.norm_map x =
        gammaBosonicCompleteCLM SmEvenSpace (smWeylEvenU g (-t)).toLinearIsometry.toContinuousLinearMap
          (smWeylEvenU g (-t)).norm_map x
      rw [hsymm_even]
    rw [heq]
    exact gammaBosonicEquiv_mem_dom SmEvenSpace _ (smWeylEvenU g (-t)) (smWeylEvenU_mem_core g (-t)) v
  have hmem_odd_inv : ∀ v : hfermionicFockDom SmOddSpace (coupledCore (polyGaussCore (d := 43)) OddOcc),
      (gammaFermionicEquiv SmOddSpace (smWeylOddU g t)).symm (v : hfermionicFock SmOddSpace) ∈
        hfermionicFockDom SmOddSpace (coupledCore (polyGaussCore (d := 43)) OddOcc) := by
    intro v
    have heq : (gammaFermionicEquiv SmOddSpace (smWeylOddU g t)).symm =
        gammaFermionicEquiv SmOddSpace (smWeylOddU g (-t)) := by
      refine LinearIsometryEquiv.ext fun x => ?_
      change gammaFermionicCompleteCLM SmOddSpace (smWeylOddU g t).symm.toLinearIsometry.toContinuousLinearMap
          (smWeylOddU g t).symm.norm_map x =
        gammaFermionicCompleteCLM SmOddSpace (smWeylOddU g (-t)).toLinearIsometry.toContinuousLinearMap
          (smWeylOddU g (-t)).norm_map x
      rw [hsymm_odd]
    rw [heq]
    exact gammaFermionicEquiv_mem_dom SmOddSpace _ (smWeylOddU g (-t)) (smWeylOddU_mem_core g (-t)) v
  refine unitary_comm_esaStoneFlow_of_core _
    (dense_cpairDom (hbosonicFockIP SmEvenSpace) (hfermionicFockIP SmOddSpace) _ _
      (dense_hbosonicFockDom _ _ (coupledCore_dense polyGaussCore_dense))
      (dense_hfermionicFockDom _ _ (coupledCore_dense polyGaussCore_dense)))
    (dGammaGraded_symmetricOn SmEvenSpace SmOddSpace _ _
      (coupledFullHam_symmetricOn (smMomContScalarData P) _)
      (coupledFullHam_symmetricOn (smMomContScalarData P) _))
    (smWeyl96_gradedOuter_esa P Y) T hT (smWeylGradedOuterU g t) ?_ ?_ ?_ s
  · intro u
    exact ctensorEquiv_mem_cpairDom (hbosonicFockIP SmEvenSpace) (hfermionicFockIP SmOddSpace)
      _ _ (gammaBosonicEquiv SmEvenSpace (smWeylEvenU g t))
      (gammaFermionicEquiv SmOddSpace (smWeylOddU g t)) hmem_even hmem_odd u
  · intro u
    exact ctensorEquiv_mem_cpairDom (hbosonicFockIP SmEvenSpace) (hfermionicFockIP SmOddSpace)
      _ _ (gammaBosonicEquiv SmEvenSpace (smWeylEvenU g t)).symm
      (gammaFermionicEquiv SmOddSpace (smWeylOddU g t)).symm hmem_even_inv hmem_odd_inv u
  · intro u
    exact ctensorEquiv_comm_cpairOp (hbosonicFockIP SmEvenSpace) (hfermionicFockIP SmOddSpace)
      _ _ _ _ (gammaBosonicEquiv SmEvenSpace (smWeylEvenU g t))
      (gammaFermionicEquiv SmOddSpace (smWeylOddU g t)) hmem_even hmem_odd
      (gammaBosonicEquiv_comm_op SmEvenSpace _ _ (smWeylEvenU g t) (smWeylEvenU_mem_core g t) hcomm_even)
      (gammaFermionicEquiv_comm_op SmOddSpace _ _ (smWeylOddU g t) (smWeylOddU_mem_core g t) hcomm_odd) u

/-- **Positive-definite Weyl-gauge graded outer `SU(3)_C × SU(2)_L × U(1)_Y` singlet Hilbert
space:** closed subspace of `Γ_s(H_even) ⊗̂ Γ_a(H_odd)` — zero ghosts, zero Krein metric. -/
def smWeylGradedOuterSinglet : Submodule ℂ (GradedOuterFock SmEvenSpace SmOddSpace) :=
  ⨅ (g : Fin 12) (t : ℝ),
    LinearMap.ker ((smWeylGradedOuterU g t).toLinearIsometry.toContinuousLinearMap.toLinearMap -
      LinearMap.id)

theorem isClosed_smWeylGradedOuterSinglet :
    IsClosed (smWeylGradedOuterSinglet : Set (GradedOuterFock SmEvenSpace SmOddSpace)) := by
  have hset : (smWeylGradedOuterSinglet : Set (GradedOuterFock SmEvenSpace SmOddSpace)) =
      ⋂ (g : Fin 12) (t : ℝ), {v | smWeylGradedOuterU g t v - v = 0} := by
    ext v; simp [smWeylGradedOuterSinglet, LinearMap.mem_ker]
  rw [hset]
  exact isClosed_iInter fun g => isClosed_iInter fun t =>
    isClosed_eq ((smWeylGradedOuterU g t).continuous.sub continuous_id) continuous_const

/-- The graded outer vacuum `Ω_s ⊗ Ω_a` as a vector in `GradedOuterFock SmEvenSpace SmOddSpace`. -/
def smWeylGradedOuterVac : GradedOuterFock SmEvenSpace SmOddSpace :=
  pairEmb (hbosonicFockIP SmEvenSpace) (hfermionicFockIP SmOddSpace)
    ((bosonicVac SmEvenSpace (coupledCore (polyGaussCore (d := 43)) EvenOcc) :
        hbosonicFock SmEvenSpace) ⊗ₜ[ℂ]
      (fermionicVac SmOddSpace (coupledCore (polyGaussCore (d := 43)) OddOcc) :
        hfermionicFock SmOddSpace))

theorem smWeylGradedOuterSinglet_mem_outerVac :
    smWeylGradedOuterVac ∈ smWeylGradedOuterSinglet := by
  let De := coupledCore (polyGaussCore (d := 43)) EvenOcc
  let Do := coupledCore (polyGaussCore (d := 43)) OddOcc
  refine (Submodule.mem_iInf _).mpr fun g => (Submodule.mem_iInf _).mpr fun t => ?_
  change smWeylGradedOuterU g t smWeylGradedOuterVac - smWeylGradedOuterVac = 0
  refine sub_eq_zero.mpr ?_
  change UniformSpace.Completion.map
      (⇑(TensorProduct.mapIsometry
        (gammaBosonicEquiv SmEvenSpace (smWeylEvenU g t)).toLinearIsometry
        (gammaFermionicEquiv SmOddSpace (smWeylOddU g t)).toLinearIsometry))
      (((bosonicVac SmEvenSpace De : hbosonicFock SmEvenSpace) ⊗ₜ[ℂ]
        (fermionicVac SmOddSpace Do : hfermionicFock SmOddSpace)) :
        UniformSpace.Completion (hbosonicFock SmEvenSpace ⊗[ℂ] hfermionicFock SmOddSpace)) = _
  rw [UniformSpace.Completion.map_coe (TensorProduct.mapIsometry _ _).isometry.uniformContinuous]
  congr 1
  change (gammaBosonicEquiv SmEvenSpace (smWeylEvenU g t) (bosonicVac SmEvenSpace De)) ⊗ₜ[ℂ]
      (gammaFermionicEquiv SmOddSpace (smWeylOddU g t) (fermionicVac SmOddSpace Do)) = _
  have hb : gammaBosonicEquiv SmEvenSpace (smWeylEvenU g t) (bosonicVac SmEvenSpace De) =
      (bosonicVac SmEvenSpace De : hbosonicFock SmEvenSpace) := by
    refine lp.ext (funext fun n => Subtype.ext ?_)
    cases n with
    | zero =>
      change gammaSectorCLM SmEvenSpace _ _ 0 (sectorEmb SmEvenSpace 0 ((1 : ℂ) : (SmEvenSpace.pow 0).carrier)) =
        sectorEmb SmEvenSpace 0 ((1 : ℂ) : (SmEvenSpace.pow 0).carrier)
      rw [gammaSectorCLM_coe]; rfl
    | succ n =>
      change gammaSectorCLM SmEvenSpace _ _ (n + 1) 0 = 0
      exact map_zero _
  have hf : gammaFermionicEquiv SmOddSpace (smWeylOddU g t) (fermionicVac SmOddSpace Do) =
      (fermionicVac SmOddSpace Do : hfermionicFock SmOddSpace) := by
    refine lp.ext (funext fun n => Subtype.ext ?_)
    cases n with
    | zero =>
      change gammaSectorCLM SmOddSpace _ _ 0 (sectorEmb SmOddSpace 0 ((1 : ℂ) : (SmOddSpace.pow 0).carrier)) =
        sectorEmb SmOddSpace 0 ((1 : ℂ) : (SmOddSpace.pow 0).carrier)
      rw [gammaSectorCLM_coe]; rfl
    | succ n =>
      change gammaSectorCLM SmOddSpace _ _ (n + 1) 0 = 0
      exact map_zero _
  rw [hb, hf]

/-- **Unitary flow invariance of `smWeylGradedOuterSinglet` under the unique graded outer SM
Stone flow.** -/
theorem smWeylGradedOuterSinglet_stoneU_mem (P : SmParams) (hP : IsPhysicalGaugeParams P)
    (Y : SmYukawaData)
    (T : UnboundedSelfAdjoint (GradedOuterFock SmEvenSpace SmOddSpace))
    (hT : IsSelfAdjointExtension
      (dGammaGraded SmEvenSpace SmOddSpace
        (coupledCore (polyGaussCore (d := 43)) EvenOcc)
        (coupledCore (polyGaussCore (d := 43)) OddOcc)
        (smMomContFullHam P (restrictEven (smWeylCouplings P Y)))
        (smMomContFullHam P (restrictOdd (smWeylCouplings P Y)))) T.op)
    (s : ℝ) {v : GradedOuterFock SmEvenSpace SmOddSpace}
    (hv : v ∈ smWeylGradedOuterSinglet) :
    T.stoneU s v ∈ smWeylGradedOuterSinglet := by
  refine (Submodule.mem_iInf _).mpr fun g => (Submodule.mem_iInf _).mpr fun t => ?_
  have hgv : smWeylGradedOuterU g t v = v :=
    sub_eq_zero.mp (LinearMap.mem_ker.mp ((Submodule.mem_iInf _).mp
      ((Submodule.mem_iInf _).mp hv g) t))
  have hcomm := congrArg (fun L => L v) (smWeylGradedOuterU_comm_outerStoneFlow P hP Y T hT g t s)
  change smWeylGradedOuterU g t (T.stoneU s v) - T.stoneU s v = 0
  refine sub_eq_zero.mpr ?_
  simpa only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometryEquiv.coe_toLinearIsometry, hgv] using hcomm

end

end BookProof.SmWeylGaugeSinglet


