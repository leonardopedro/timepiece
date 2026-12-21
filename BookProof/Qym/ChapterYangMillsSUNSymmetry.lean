import Mathlib
import BookProof.Qym.ChapterYangMillsMomContGap
import BookProof.Qym.ChapterYangMillsSU3
import BookProof.ChapterGellMann
import BookProof.ChapterBrstYmCommute
import BookProof.Qym.ChapterYangMillsGaussCasimir
import BookProof.Qym.ChapterYangMillsGaussGenerator
import BookProof.Qym.ChapterYangMillsSpectralPvm
import BookProof.ChapterQuadraticRotationEsa
import BookProof.ChapterSecondQuantizationFriedrichs

/-!
# Arbitrary `SU(N)` gauge symmetry, concrete `SU(3)` closure, and unconditional Stone/PVM commutation

This module verifies that `book.tex`'s Weyl-gauge `SU(N)` symmetry (arbitrary `N ≥ 2`, `N_c = N² - 1`,
plus the concrete Gell-Mann `SU(3)` realization and `U(1)` abelian limit `f = 0`) is faithfully
implemented on both nested-Fock Yang–Mills models (`ymMomContModel` on `L²(ℝ³_k × ℝ^{3 Nc}_A)` and
`ymHamiltonian` on `L²(ℝ⁹⁹)`):

1. **Generalized `SU(N)` (`N ≥ 2`) Gell-Mann basis and concrete `SU(3)` closure:**
   `suNGen N hN : Fin (N ^ 2 - 1) → Matrix (Fin N) (Fin N) ℂ` satisfies `TraceOrthonormal` and
   `ClosesWithStructureConstants (suNGen N hN) (suNFabc N hN)`, producing `suNGaugeAlgebra N hN`
   with non-vanishing structure constants (`suNFabc_nonabelian`). On `SU(3)` (`Fin 8`),
   `su3gen_closes` discharges `ClosesWithStructureConstants su3gen su3Fabc`, yielding
   `su3GaugeAlgebra : GaugeAlgebra 8`, `su3_ymHamiltonian_inner_gap`, and
   `su3_ym_fock_mass_gap_unconditional` with explicit gap `1 / 2` and spectral void `(0, 1 / 2)`.
2. **Adjoint automorphism flow `adFlow`:**
   For any `G : GaugeAlgebra Nc`, `adFlow G d t := exp((-t) • adMat G d)` is orthogonal and
   preserves `G.f` identically for all `t : ℝ` (`adFlow_preserves_f`, proved via `G.jacobi`).
3. **Exact global `SU(N)` symmetry, BRST, and unconditional Friedrichs/Stone/PVM commutation on
   `ymMomContModel`:**
   `ymMomContGaussPoly`, `ymMomContOmega_nilpotent`, `ymMomContOmega_comm_H`, the unitary
   `ymMomContColorFlowOp G d t : L2d (3 + 3 * Nc) ≃ₗᵢ[ℂ] L2d (3 + 3 * Nc)`, and unconditional
   commutation with both inner and outer Friedrichs Stone flows (`ymMomContColorFlowOp_comm_innerStoneFlow`,
   `ymMomContOuterColorFlowOp_comm_outerStoneFlow`), assembled into `suNMomCont_gauge_invariant_mass_gap`
   together with `book.tex`'s incomplete-unconstrained-gauge observable invariance.
4. **Unconditional `SU(3)` colour-rotation Stone/PVM commutation on `L²(ℝ⁹⁹)`:**
   `gaussFlow_eq_blockAdFlow`, `rotPoly_ymHamPoly`, `ymColourRotationU_comm_ymInnerStoneFlow`,
   `ymColourRotationU_comm_ymInnerPvm`, `ymGaussStone_comm_ymInnerStone`, and
   `ymOuterColourRotationU_comm_ymOuterPvm`.
5. **Sharp local-vs-global boundary on decoupled `(k, A)`:**
   `ymMomCont_abelian_local_gauss_comm` proves `[G_a^{(0)}, h_QYM^cont(0)] = 0` at `g = 0` (`U(1)`),
   whereas `ymMomCont_local_shift_not_comm_of_nonabelian` proves `[G_b^{(0)}, h_QYM^cont(g)] ≠ 0`
   on `polyGaussCore` whenever `g ≠ 0` and `fabc a b c ≠ fabc a c b`.

`HamControlsChargeOnCore` (`dom H̄ ⊆ dom Ā`) is refuted on the `99`-coordinate jet core
by `not_hamControlsChargeOnCore` (`ChapterYangMillsGaussDominationBoundary`); no claim is
made about the physical Clay Millennium / Osterwalder–Schrader 4D continuum Yang–Mills
mass gap.
-/

namespace BookProof.YangMillsSUNSymmetry

open Matrix MvPolynomial MeasureTheory Complex Filter
open scoped BigOperators InnerProductSpace TensorProduct ENNReal Norms.Operator
open BookProof.YangMillsSU3
open BookProof.ChapterGellMann BookProof.ChapterParity
open BookProof.BookBrstYangMills BookProof.BookBrstGaugeFixing BookProof.BRSTNilpotent
open BookProof.QuantumGravityBrstCharge
open BookProof.YangMillsHermite BookProof.HermiteProductCore
open BookProof.YangMillsNonAbelianEsa BookProof.YangMillsFriedrichs
open BookProof.YangMillsFriedrichsFlow BookProof.YangMillsSpectralPvm
open BookProof.YangMillsMehlerBridge BookProof.YangMillsFieldStrengthSplit
open BookProof.FockSecondQuantization BookProof.FockOneParticleGap
open BookProof.SecondQuantizationFriedrichs FockStatistics SecondQuantizationCore ReducedEsa
open BookProof.YangMillsMomCont BookProof.YangMillsMomContGap
open BookProof.BrstYmCommute BookProof.Qym.GaussCasimir
open BookProof.Qym.GaussRotationFlow BookProof.Qym.GaussGenerator
open BookProof.QuadraticRotation BookProof.Phi4
open BookProof.EsaClosure BookProof.StoneBridge BookProof.ChapterStoneResolvent
open BookProof.FarisLavine BookProof.FriedrichsCanonical
open BookProof.FriedrichsExtension BookProof.SecondQuantizationFriedrichs
open BookProof.FockStatistics BookProof.ChapterPvmMeasure BookProof.ChapterSpectralPvmGeneral
open BookProof.ChapterBorelFunctionalCalculus BookProof.ChapterCayleyTransform
open BookProof.Qym.GaussSkew BookProof.Qym.GaussClosure BookProof.Qym.GaussSkewAdjoint
open BookProof.SecondQuantizationCore BookProof.TensorCore BookProof.TensorPerm

noncomputable section

/-! ## 1. `GaugeAlgebra` constructor, generalized `SU(N)` (`N ≥ 2`), and concrete `SU(3)` -/

/-- Build a constant-multiplet `GaugeAlgebra d` (`D = 0`) from any trace-orthonormal family of
matrices closing with real structure constants `f`. -/
def gaugeAlgebraOfTraceOrthonormal {n d : ℕ}
    (T : Fin d → Matrix (Fin n) (Fin n) ℂ) (f : Fin d → Fin d → Fin d → ℝ)
    (hT : TraceOrthonormal T) (hf : ClosesWithStructureConstants T f) :
    GaugeAlgebra d where
  f := f
  antisymm := fun a b c => structureConstant_antisymm_swap hT hf a b c
  cyclic := fun a b c => by
    calc f a b c = -f a c b := structureConstant_antisymm_rotate hT hf a b c
      _ = -(-f c a b) := by rw [structureConstant_antisymm_swap hT hf a c b]
      _ = f c a b := neg_neg _
      _ = -f c b a := structureConstant_antisymm_rotate hT hf c a b
      _ = -(-f b c a) := by rw [structureConstant_antisymm_swap hT hf c b a]
      _ = f b c a := neg_neg _
  jacobi := fun a b c h => by
    have hJ := structureConstant_jacobi hT hf a b c h
    simpa [mul_comm] using hJ
  D := fun _ _ _ => 0
  leibniz := fun _ _ _ _ => by simp

/-- Index type for the generalized Gell-Mann basis of `su(N)`: strictly upper-triangular
symmetric pairs, strictly upper-triangular antisymmetric pairs, and `N - 1` diagonal generators. -/
inductive SUNIdx (N : ℕ) where
  | sym (i j : Fin N) (h : i < j)
  | antisym (i j : Fin N) (h : i < j)
  | diag (m : Fin (N - 1))
  deriving DecidableEq

private def sunUpperSet (N : ℕ) : Type := { p : Fin N × Fin N // p.1 < p.2 }

private instance (N : ℕ) : Fintype (sunUpperSet N) :=
  Subtype.fintype (fun p : Fin N × Fin N => p.1 < p.2)

private def sunIdxSumEquiv (N : ℕ) :
    SUNIdx N ≃ sunUpperSet N ⊕ sunUpperSet N ⊕ Fin (N - 1) where
  toFun
    | .sym i j h => Sum.inl ⟨(i, j), h⟩
    | .antisym i j h => Sum.inr (Sum.inl ⟨(i, j), h⟩)
    | .diag m => Sum.inr (Sum.inr m)
  invFun
    | Sum.inl ⟨(i, j), h⟩ => .sym i j h
    | Sum.inr (Sum.inl ⟨(i, j), h⟩) => .antisym i j h
    | Sum.inr (Sum.inr m) => .diag m
  left_inv x := by cases x <;> rfl
  right_inv x := by
    rcases x with ⟨⟨i, j⟩, h⟩ | ⟨⟨i, j⟩, h⟩ | m <;> rfl

private instance (N : ℕ) : Fintype (SUNIdx N) :=
  Fintype.ofEquiv _ (sunIdxSumEquiv N).symm

private theorem card_sunUpperSet_eq (N : ℕ) :
    2 * Fintype.card (sunUpperSet N) + N = N * N := by
  classical
  let sLt : Finset (Fin N × Fin N) := Finset.univ.filter (fun p => p.1 < p.2)
  let sGt : Finset (Fin N × Fin N) := Finset.univ.filter (fun p => p.2 < p.1)
  let sEq : Finset (Fin N × Fin N) := Finset.univ.filter (fun p => p.1 = p.2)
  have hdisj12 : Disjoint sLt sGt := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    rw [Finset.mem_filter] at hp1 hp2
    exact (lt_asymm hp1.2 hp2.2).elim
  have hdisj123 : Disjoint (sLt ∪ sGt) sEq := by
    rw [Finset.disjoint_left]
    intro p hp12 hp3
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter] at hp12
    rw [Finset.mem_filter] at hp3
    rcases hp12 with hp1 | hp2
    · exact ne_of_lt hp1.2 hp3.2
    · exact ne_of_gt hp2.2 hp3.2
  have huniv : (sLt ∪ sGt) ∪ sEq = Finset.univ := by
    ext p
    simp only [sLt, sGt, sEq, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      iff_true]
    rcases lt_trichotomy p.1 p.2 with h | h | h <;> tauto
  have hcard_swap : sGt.card = sLt.card := by
    refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
    · intro p hp
      rw [Finset.mem_filter] at hp ⊢
      exact ⟨Finset.mem_univ _, hp.2⟩
    · intro p _ q _ h
      ext <;> simp only [Prod.mk.injEq] at h <;> tauto
    · intro p hp
      rw [Finset.mem_filter] at hp
      exact ⟨(p.2, p.1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp.2⟩, rfl⟩
  have hcard_eq : sEq.card = N := by
    have hbij : sEq.card = (Finset.univ : Finset (Fin N)).card := by
      refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
      · intro p _; exact Finset.mem_univ _
      · intro p hp q hq h
        rw [Finset.mem_filter] at hp hq
        exact Prod.ext h (hp.2.symm.trans (h.trans hq.2))
      · intro i _
        exact ⟨(i, i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
    simpa using hbij
  have hsum : sLt.card + sGt.card + sEq.card = N * N := by
    rw [← Finset.card_union_of_disjoint hdisj12, ← Finset.card_union_of_disjoint hdisj123, huniv]
    simp [Fintype.card_prod]
  have hlt : Fintype.card (sunUpperSet N) = sLt.card := by
    simp [sunUpperSet, sLt, Fintype.card_subtype]
  rw [hlt]
  omega

theorem card_sunIdx (N : ℕ) (hN : 1 ≤ N) :
    Fintype.card (SUNIdx N) = N ^ 2 - 1 := by
  have h1 : Fintype.card (SUNIdx N) =
      Fintype.card (sunUpperSet N ⊕ sunUpperSet N ⊕ Fin (N - 1)) :=
    Fintype.card_congr (sunIdxSumEquiv N)
  rw [h1, Fintype.card_sum, Fintype.card_sum, Fintype.card_fin]
  have h2 := card_sunUpperSet_eq N
  have hsq : N ^ 2 = N * N := sq N
  omega

/-- Canonical enumeration of the `N² - 1` basis elements of `su(N)`. -/
def sunIdxEquiv (N : ℕ) (hN : 1 ≤ N) : Fin (N ^ 2 - 1) ≃ SUNIdx N :=
  (Fintype.equivFinOfCardEq (card_sunIdx N hN)).symm

/-- Matrix units `E_{ij}` with `1` at `(i, j)` and `0` elsewhere. -/
private def matUnit (N : ℕ) (i j : Fin N) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun r s => if r = i ∧ s = j then 1 else 0

private theorem matUnit_apply (N : ℕ) (i j r s : Fin N) :
    matUnit N i j r s = if r = i ∧ s = j then 1 else 0 := rfl

/-- Raw generalized Gell-Mann generator attached to a `SUNIdx N` label (`tr(T_a T_b) = ½ δ_{ab}`). -/
def suNGenRaw (N : ℕ) : SUNIdx N → Matrix (Fin N) (Fin N) ℂ
  | .sym i j _ => (1 / 2 : ℂ) • (matUnit N i j + matUnit N j i)
  | .antisym i j _ => (1 / 2 : ℂ) • ((-Complex.I) • matUnit N i j + Complex.I • matUnit N j i)
  | .diag m =>
      let k : ℕ := m.val + 1
      let norm : ℂ := ((1 / Real.sqrt (2 * (k : ℝ) * ((k : ℝ) + 1)) : ℝ) : ℂ)
      Matrix.diagonal fun r : Fin N =>
        if r.val < k then norm
        else if r.val = k then norm * (-((k : ℝ) : ℂ))
        else 0

/-- Generalized Gell-Mann matrices for arbitrary `SU(N)` (`N ≥ 2`), indexed by `Fin (N² - 1)`. -/
def suNGen (N : ℕ) (hN : 2 ≤ N) (a : Fin (N ^ 2 - 1)) : Matrix (Fin N) (Fin N) ℂ :=
  suNGenRaw N (sunIdxEquiv N (by omega) a)

theorem suNGenRaw_isHermitian (N : ℕ) (idx : SUNIdx N) :
    (suNGenRaw N idx).IsHermitian := by
  cases idx with
  | sym i j h =>
      ext r s
      have hij : i ≠ j := ne_of_lt h
      have hstar2 : (starRingEnd ℂ) (2 : ℂ) = 2 := by
        rw [← Complex.ofReal_ofNat 2, Complex.conj_ofReal]
      simp only [suNGenRaw, Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.add_apply,
        matUnit_apply, smul_eq_mul, star_add, star_mul', Complex.star_def, hstar2,
        and_comm (a := s = i) (b := r = j), and_comm (a := s = j) (b := r = i)]
      by_cases h1 : r = j ∧ s = i <;> by_cases h2 : r = i ∧ s = j <;>
        simp [h1, h2, hij, hij.symm, hstar2] <;> ring
  | antisym i j h =>
      ext r s
      have hij : i ≠ j := ne_of_lt h
      have hstar2 : (starRingEnd ℂ) (2 : ℂ) = 2 := by
        rw [← Complex.ofReal_ofNat 2, Complex.conj_ofReal]
      simp only [suNGenRaw, Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.add_apply,
        matUnit_apply, smul_eq_mul, star_add, star_mul', Complex.star_def, Complex.conj_I, hstar2,
        and_comm (a := s = i) (b := r = j), and_comm (a := s = j) (b := r = i)]
      by_cases h1 : r = j ∧ s = i <;> by_cases h2 : r = i ∧ s = j <;>
        simp [h1, h2, hij, hij.symm, hstar2] <;> ring
  | diag m =>
      ext r s
      simp only [suNGenRaw, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
      by_cases hrs : r = s
      · subst hrs
        split_ifs <;> simp [Complex.conj_ofReal]
      · simp [hrs, Ne.symm hrs]

theorem suNGen_isHermitian (N : ℕ) (hN : 2 ≤ N) (a : Fin (N ^ 2 - 1)) :
    (suNGen N hN a).IsHermitian :=
  suNGenRaw_isHermitian N _

private theorem fin_lt_sum_eq_const {N : ℕ} (k : ℕ) (_hk : k < N) (c : ℂ) :
    (∑ r : Fin N, if r.val < k then c else (0 : ℂ)) = (k : ℂ) * c := by
  have hsub : (Finset.univ.filter (fun r : Fin N => r.val < k)).card = k := by
    have hbij : (Finset.univ.filter (fun r : Fin N => r.val < k)).card =
        (Finset.univ : Finset (Fin k)).card := by
      refine Finset.card_bij (fun r hr => ⟨r.val, (Finset.mem_filter.mp hr).2⟩) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro r _ s _ h; exact Fin.ext (Fin.mk.inj h)
      · intro j _; exact ⟨⟨j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, rfl⟩
    simpa using hbij
  rw [← Finset.sum_filter, Finset.sum_const, hsub, nsmul_eq_mul]

private theorem fin_eq_sum_eq_single {N : ℕ} (k : ℕ) (hk : k < N) (c : ℂ) :
    (∑ r : Fin N, if r.val = k then c else (0 : ℂ)) = c := by
  rw [Finset.sum_eq_single ⟨k, hk⟩]
  · simp
  · intro r _ hr
    have hrk : r.val ≠ k := fun h => hr (Fin.ext h)
    simp [hrk]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

theorem suNGenRaw_trace_zero (N : ℕ) (idx : SUNIdx N) :
    (suNGenRaw N idx).trace = 0 := by
  cases idx with
  | sym i j h =>
      simp only [suNGenRaw, Matrix.trace, Matrix.diag, Matrix.smul_apply, Matrix.add_apply,
        matUnit_apply, smul_eq_mul]
      refine Finset.sum_eq_zero fun r _ => ?_
      have hij : i ≠ j := ne_of_lt h
      by_cases h1 : r = i <;> by_cases h2 : r = j <;> simp [h1, h2, hij, hij.symm]
  | antisym i j h =>
      simp only [suNGenRaw, Matrix.trace, Matrix.diag, Matrix.smul_apply, Matrix.add_apply,
        matUnit_apply, smul_eq_mul]
      refine Finset.sum_eq_zero fun r _ => ?_
      have hij : i ≠ j := ne_of_lt h
      by_cases h1 : r = i <;> by_cases h2 : r = j <;> simp [h1, h2, hij, hij.symm]
  | diag m =>
      have hk : m.val + 1 < N := by omega
      simp only [suNGenRaw, Matrix.trace, Matrix.diag, Matrix.diagonal_apply, ↓reduceIte]
      have hsplit : ∀ r : Fin N,
          (if r.val < m.val + 1 then
              ((1 / Real.sqrt (2 * ((m.val + 1 : ℕ) : ℝ) * (((m.val + 1 : ℕ) : ℝ) + 1)) : ℝ) : ℂ)
            else if r.val = m.val + 1 then
              ((1 / Real.sqrt (2 * ((m.val + 1 : ℕ) : ℝ) * (((m.val + 1 : ℕ) : ℝ) + 1)) : ℝ) : ℂ)
                * (-(((m.val + 1 : ℕ) : ℝ) : ℂ))
            else 0) =
          (if r.val < m.val + 1 then
              ((1 / Real.sqrt (2 * ((m.val + 1 : ℕ) : ℝ) * (((m.val + 1 : ℕ) : ℝ) + 1)) : ℝ) : ℂ)
            else 0) +
          (if r.val = m.val + 1 then
              ((1 / Real.sqrt (2 * ((m.val + 1 : ℕ) : ℝ) * (((m.val + 1 : ℕ) : ℝ) + 1)) : ℝ) : ℂ)
                * (-(((m.val + 1 : ℕ) : ℝ) : ℂ))
            else 0) := by
        intro r
        by_cases h1 : r.val < m.val + 1
        · have h2 : r.val ≠ m.val + 1 := ne_of_lt h1
          simp [h1, h2]
        · by_cases h2 : r.val = m.val + 1 <;> simp [h1, h2]
      rw [Finset.sum_congr rfl fun r _ => hsplit r, Finset.sum_add_distrib,
        fin_lt_sum_eq_const (m.val + 1) hk _, fin_eq_sum_eq_single (m.val + 1) hk _]
      push_cast
      ring

theorem suNGen_trace_zero (N : ℕ) (hN : 2 ≤ N) (a : Fin (N ^ 2 - 1)) :
    (suNGen N hN a).trace = 0 :=
  suNGenRaw_trace_zero N _

private theorem trace_mul_matUnit {N : ℕ} (M : Matrix (Fin N) (Fin N) ℂ) (i j : Fin N) :
    (M * matUnit N i j).trace = M j i := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, matUnit_apply]
  rw [Finset.sum_eq_single j]
  · simp only [and_true]
    rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hk; simp [hk]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · intro r _ hr
    refine Finset.sum_eq_zero fun k _ => ?_
    simp [hr]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

private theorem trace_mul_sym {N : ℕ} (M : Matrix (Fin N) (Fin N) ℂ) (i j : Fin N) (_h : i < j) :
    (M * suNGenRaw N (.sym i j _h)).trace = (1 / 2 : ℂ) * (M j i + M i j) := by
  have h1 : M * suNGenRaw N (.sym i j _h) =
      (1 / 2 : ℂ) • (M * matUnit N i j + M * matUnit N j i) := by
    simp [suNGenRaw, Matrix.mul_smul, Matrix.mul_add]
  rw [h1, Matrix.trace_smul, Matrix.trace_add, trace_mul_matUnit, trace_mul_matUnit]
  simp [smul_eq_mul]

private theorem trace_mul_antisym {N : ℕ} (M : Matrix (Fin N) (Fin N) ℂ) (i j : Fin N) (_h : i < j) :
    (M * suNGenRaw N (.antisym i j _h)).trace =
      (1 / 2 : ℂ) * (-Complex.I * M j i + Complex.I * M i j) := by
  have h1 : M * suNGenRaw N (.antisym i j _h) =
      (1 / 2 : ℂ) • ((-Complex.I) • (M * matUnit N i j) + Complex.I • (M * matUnit N j i)) := by
    simp [suNGenRaw, Matrix.mul_smul, Matrix.mul_add]
  rw [h1, Matrix.trace_smul, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul,
    trace_mul_matUnit, trace_mul_matUnit]
  simp [smul_eq_mul]

private theorem trace_mul_diag {N : ℕ} (M : Matrix (Fin N) (Fin N) ℂ) (m : Fin (N - 1)) :
    (M * suNGenRaw N (.diag m)).trace =
      ((1 / Real.sqrt (2 * ((m.val + 1 : ℕ) : ℝ) * (((m.val + 1 : ℕ) : ℝ) + 1)) : ℝ) : ℂ) *
        ((∑ r : Fin N, if r.val < m.val + 1 then M r r else 0) -
          ((m.val + 1 : ℕ) : ℂ) * M ⟨m.val + 1, by omega⟩ ⟨m.val + 1, by omega⟩) := by
  let k := m.val + 1
  let norm : ℂ := ((1 / Real.sqrt (2 * (k : ℝ) * ((k : ℝ) + 1)) : ℝ) : ℂ)
  have hk : k < N := by omega
  have hmul : ∀ r : Fin N, (M * suNGenRaw N (.diag m)) r r =
      norm * ((if r.val < k then M r r else 0) +
        (if r.val = k then -((k : ℝ) : ℂ) * M r r else 0)) := by
    intro r
    simp only [suNGenRaw, Matrix.mul_apply, Matrix.diagonal_apply]
    rw [Finset.sum_eq_single r]
    · simp only [if_true]
      by_cases h1 : r.val < k
      · have h2 : r.val ≠ k := ne_of_lt h1
        simp [norm, k, h1, h2]
        ring
      · by_cases h2 : r.val = k <;> simp [norm, k, h1, h2] <;> ring
    · intro s _ hs
      by_cases hsr : s = r
      · exact absurd hsr hs
      · simp [hsr]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  simp only [Matrix.trace, Matrix.diag]
  rw [Finset.sum_congr rfl fun r _ => hmul r, ← Finset.mul_sum, Finset.sum_add_distrib]
  congr 1
  have hs2 : (∑ r : Fin N, if r.val = k then -((k : ℝ) : ℂ) * M r r else 0) =
      -((k : ℂ) * M ⟨k, hk⟩ ⟨k, hk⟩) := by
    rw [Finset.sum_eq_single ⟨k, hk⟩]
    · rw [if_pos rfl]
      push_cast
      ring
    · intro r _ hr
      have hrk : r.val ≠ k := fun h => hr (Fin.ext h)
      simp [hrk]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  rw [hs2, sub_eq_add_neg]

private theorem sun_sym_antisym_diag_orth (N : ℕ) :
    ∀ a b : SUNIdx N,
      (suNGenRaw N a * suNGenRaw N b).trace = (if a = b then (1 / 2 : ℂ) else 0) := by
  intro a b
  cases a with
  | sym i j hij =>
      rw [Matrix.trace_mul_comm, trace_mul_sym]
      cases b with
      | sym p q hpq =>
          have hij' : i ≠ j := ne_of_lt hij
          simp only [suNGenRaw, Matrix.smul_apply, Matrix.add_apply, matUnit_apply, smul_eq_mul]
          by_cases h : (i = p ∧ j = q)
          · rcases h with ⟨rfl, rfl⟩
            simp [hij', hij'.symm]
            norm_num
          · have hne : (SUNIdx.sym i j hij : SUNIdx N) ≠ SUNIdx.sym p q hpq := by
              intro heq; cases heq; exact h ⟨rfl, rfl⟩
            rw [if_neg hne]
            have h1 : ¬ (j = p ∧ i = q) := fun ⟨hjp, hiq⟩ =>
              absurd (lt_trans (hjp ▸ hij) (hiq.symm ▸ hpq)) (lt_irrefl i)
            have h2 : ¬ (i = q ∧ j = p) := fun ⟨hiq, hjp⟩ =>
              absurd (lt_trans (hiq ▸ hpq) (hjp.symm ▸ hij)) (lt_irrefl p)
            have h5 : ¬ (j = q ∧ i = p) := fun ⟨hjq, hip⟩ => h ⟨hip, hjq⟩
            simp [h, h1, h2, h5]
      | antisym p q hpq =>
          have hne : (SUNIdx.sym i j hij : SUNIdx N) ≠ SUNIdx.antisym p q hpq := by intro h; cases h
          rw [if_neg hne]
          simp only [suNGenRaw, Matrix.smul_apply, Matrix.add_apply, matUnit_apply, smul_eq_mul]
          have hskew : ∀ r s : Fin N,
              ((if s = p ∧ r = q then (1 : ℂ) else 0) * (-Complex.I) +
                (if s = q ∧ r = p then (1 : ℂ) else 0) * Complex.I) +
              ((if r = p ∧ s = q then (1 : ℂ) else 0) * (-Complex.I) +
                (if r = q ∧ s = p then (1 : ℂ) else 0) * Complex.I) = 0 := by
            intro r s
            simp only [and_comm (a := s = p) (b := r = q), and_comm (a := s = q) (b := r = p)]
            by_cases h1 : r = q ∧ s = p <;> by_cases h2 : r = p ∧ s = q <;> simp [h1, h2] <;> ring
          have hz := hskew i j
          calc (1 / 2 : ℂ) *
                ((1 / 2 : ℂ) * ((-Complex.I) * (if j = p ∧ i = q then 1 else 0) +
                  Complex.I * (if j = q ∧ i = p then 1 else 0)) +
                 (1 / 2 : ℂ) * ((-Complex.I) * (if i = p ∧ j = q then 1 else 0) +
                  Complex.I * (if i = q ∧ j = p then 1 else 0)))
              = (1 / 4 : ℂ) *
                  (((if j = p ∧ i = q then (1 : ℂ) else 0) * (-Complex.I) +
                    (if j = q ∧ i = p then (1 : ℂ) else 0) * Complex.I) +
                   ((if i = p ∧ j = q then (1 : ℂ) else 0) * (-Complex.I) +
                    (if i = q ∧ j = p then (1 : ℂ) else 0) * Complex.I)) := by ring
            _ = 0 := by rw [hz, mul_zero]
      | diag m =>
          have hij' : i ≠ j := ne_of_lt hij
          have hne : (SUNIdx.sym i j hij : SUNIdx N) ≠ SUNIdx.diag m := by intro h; cases h
          rw [if_neg hne]
          simp [suNGenRaw, Matrix.diagonal_apply, hij', hij'.symm]
  | antisym i j hij =>
      rw [Matrix.trace_mul_comm, trace_mul_antisym]
      cases b with
      | sym p q hpq =>
          have hne : (SUNIdx.antisym i j hij : SUNIdx N) ≠ SUNIdx.sym p q hpq := by intro h; cases h
          rw [if_neg hne]
          simp only [suNGenRaw, Matrix.smul_apply, Matrix.add_apply, matUnit_apply, smul_eq_mul]
          have hsymm :
              ((if j = p ∧ i = q then (1 : ℂ) else 0) + (if j = q ∧ i = p then (1 : ℂ) else 0)) =
              ((if i = p ∧ j = q then (1 : ℂ) else 0) + (if i = q ∧ j = p then (1 : ℂ) else 0)) := by
            simp only [and_comm (a := j = p) (b := i = q), and_comm (a := j = q) (b := i = p)]
            ring
          rw [hsymm]
          ring
      | antisym p q hpq =>
          simp only [suNGenRaw, Matrix.smul_apply, Matrix.add_apply, matUnit_apply, smul_eq_mul]
          by_cases h : (i = p ∧ j = q)
          · rcases h with ⟨rfl, rfl⟩
            have hij' : i ≠ j := ne_of_lt hij
            simp [hij', hij'.symm]
            have hstep : -(Complex.I * (2⁻¹ * Complex.I)) + -(Complex.I * (2⁻¹ * Complex.I)) =
                -(Complex.I * Complex.I) := by ring
            rw [hstep, Complex.I_mul_I]
            norm_num
          · have hne : (SUNIdx.antisym i j hij : SUNIdx N) ≠ SUNIdx.antisym p q hpq := by
              intro heq; cases heq; exact h ⟨rfl, rfl⟩
            rw [if_neg hne]
            have h1 : ¬ (j = p ∧ i = q) := fun ⟨hjp, hiq⟩ =>
              absurd (lt_trans (hjp ▸ hij) (hiq.symm ▸ hpq)) (lt_irrefl i)
            have h4 : ¬ (i = q ∧ j = p) := fun ⟨hiq, hjp⟩ =>
              absurd (lt_trans (hiq ▸ hpq) (hjp.symm ▸ hij)) (lt_irrefl p)
            have h2 : ¬ (j = q ∧ i = p) := fun ⟨hjq, hip⟩ => h ⟨hip, hjq⟩
            simp [h, h1, h2, h4]
      | diag m =>
          have hij' : i ≠ j := ne_of_lt hij
          have hne : (SUNIdx.antisym i j hij : SUNIdx N) ≠ SUNIdx.diag m := by intro h; cases h
          rw [if_neg hne]
          simp [suNGenRaw, Matrix.diagonal_apply, hij', hij'.symm]
  | diag m =>
      rw [Matrix.trace_mul_comm, trace_mul_diag]
      cases b with
      | sym p q hpq =>
          have hne : (SUNIdx.diag m : SUNIdx N) ≠ SUNIdx.sym p q hpq := by intro h; cases h
          rw [if_neg hne]
          have hpq_ne : p ≠ q := ne_of_lt hpq
          have hdiag_z : ∀ x : Fin N, ¬(x = p ∧ x = q) ∧ ¬(x = q ∧ x = p) := fun x =>
            ⟨fun ⟨h1, h2⟩ => hpq_ne (h1.symm.trans h2), fun ⟨h1, h2⟩ => hpq_ne (h2.symm.trans h1)⟩
          simp only [suNGenRaw, Matrix.smul_apply, Matrix.add_apply, matUnit_apply, smul_eq_mul]
          simp [hdiag_z]
      | antisym p q hpq =>
          have hne : (SUNIdx.diag m : SUNIdx N) ≠ SUNIdx.antisym p q hpq := by intro h; cases h
          rw [if_neg hne]
          have hpq_ne : p ≠ q := ne_of_lt hpq
          have hdiag_z : ∀ x : Fin N, ¬(x = p ∧ x = q) ∧ ¬(x = q ∧ x = p) := fun x =>
            ⟨fun ⟨h1, h2⟩ => hpq_ne (h1.symm.trans h2), fun ⟨h1, h2⟩ => hpq_ne (h2.symm.trans h1)⟩
          simp only [suNGenRaw, Matrix.smul_apply, Matrix.add_apply, matUnit_apply, smul_eq_mul]
          simp [hdiag_z]
      | diag n =>
          let k1 := m.val + 1
          let k2 := n.val + 1
          have hk1 : k1 < N := by omega
          have hk2 : k2 < N := by omega
          by_cases hmn : m = n
          · subst hmn
            rw [if_pos rfl]
            have hdiag : ∀ r : Fin N,
                (if r.val < k1 then (suNGenRaw N (.diag m)) r r else 0) =
                  (if r.val < k1 then
                    ((1 / Real.sqrt (2 * (k1 : ℝ) * ((k1 : ℝ) + 1)) : ℝ) : ℂ) else 0) := by
              intro r
              by_cases hr : r.val < k1
              · rw [if_pos hr, if_pos hr]
                dsimp only [suNGenRaw]
                rw [Matrix.diagonal_apply, if_pos rfl, if_pos hr]
              · simp [hr]
            rw [Finset.sum_congr rfl fun r _ => hdiag r, fin_lt_sum_eq_const k1 hk1]
            have hkk : (suNGenRaw N (.diag m)) ⟨k1, hk1⟩ ⟨k1, hk1⟩ =
                ((1 / Real.sqrt (2 * (k1 : ℝ) * ((k1 : ℝ) + 1)) : ℝ) : ℂ) * (-((k1 : ℝ) : ℂ)) := by
              dsimp only [suNGenRaw]
              rw [Matrix.diagonal_apply, if_pos rfl, if_neg (lt_irrefl k1), if_pos rfl]
            rw [hkk]
            have hpos : (0 : ℝ) < 2 * (k1 : ℝ) * ((k1 : ℝ) + 1) := by positivity
            have hsq : (Real.sqrt (2 * (k1 : ℝ) * ((k1 : ℝ) + 1)) : ℂ) ^ 2 =
                ((2 * (k1 : ℝ) * ((k1 : ℝ) + 1) : ℝ) : ℂ) := by
              rw [← Complex.ofReal_pow, Real.sq_sqrt hpos.le]
            have hcomb :
                ((1 / Real.sqrt (2 * (k1 : ℝ) * ((k1 : ℝ) + 1)) : ℝ) : ℂ) *
                  ((k1 : ℂ) * ((1 / Real.sqrt (2 * (k1 : ℝ) * ((k1 : ℝ) + 1)) : ℝ) : ℂ) -
                    (k1 : ℂ) * (((1 / Real.sqrt (2 * (k1 : ℝ) * ((k1 : ℝ) + 1)) : ℝ) : ℂ) *
                      (-((k1 : ℝ) : ℂ)))) =
                ((1 : ℂ) / (Real.sqrt (2 * (k1 : ℝ) * ((k1 : ℝ) + 1)) : ℂ) ^ 2) *
                  ((k1 : ℂ) * ((k1 : ℂ) + 1)) := by
              push_cast; ring
            rw [hcomb, hsq]
            have hk1c : (k1 : ℂ) ≠ 0 := by exact_mod_cast (show k1 ≠ 0 by simp [k1])
            have hk2c : (k1 : ℂ) + 1 ≠ 0 := by
              exact_mod_cast (show (k1 : ℝ) + 1 ≠ 0 by positivity)
            push_cast
            field_simp [hk1c, hk2c]
          · have hne : (SUNIdx.diag m : SUNIdx N) ≠ SUNIdx.diag n := by
              intro h; cases h; exact hmn rfl
            rw [if_neg hne]
            rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hmn) with hlt | hgt
            · have hk1lt2 : k1 < k2 := by omega
              have hs1 : ∀ r : Fin N, (if r.val < k1 then (suNGenRaw N (.diag n)) r r else 0) =
                  if r.val < k1 then
                    ((1 / Real.sqrt (2 * (k2 : ℝ) * ((k2 : ℝ) + 1)) : ℝ) : ℂ) else 0 := by
                intro r; by_cases hr : r.val < k1
                · have hr2 : r.val < k2 := lt_trans hr hk1lt2
                  dsimp only [suNGenRaw]
                  rw [Matrix.diagonal_apply, if_pos rfl, if_pos hr2, if_pos hr]
                · rw [if_neg hr, if_neg hr]
              have hk1val : (suNGenRaw N (.diag n)) ⟨k1, hk1⟩ ⟨k1, hk1⟩ =
                  ((1 / Real.sqrt (2 * (k2 : ℝ) * ((k2 : ℝ) + 1)) : ℝ) : ℂ) := by
                dsimp only [suNGenRaw]
                rw [Matrix.diagonal_apply, if_pos rfl, if_pos hk1lt2]
              rw [Finset.sum_congr rfl fun r _ => hs1 r, fin_lt_sum_eq_const k1 hk1, hk1val]
              ring
            · have hk2lt1 : k2 < k1 := by omega
              have hrest : (∑ r : Fin N, if r.val < k1 then (suNGenRaw N (.diag n)) r r else 0) =
                  0 := by
                have hsplit : ∀ r : Fin N,
                    (if r.val < k1 then (suNGenRaw N (.diag n)) r r else 0) =
                    (if r.val < k2 then
                      ((1 / Real.sqrt (2 * (k2 : ℝ) * ((k2 : ℝ) + 1)) : ℝ) : ℂ) else 0) +
                    (if r.val = k2 then
                      ((1 / Real.sqrt (2 * (k2 : ℝ) * ((k2 : ℝ) + 1)) : ℝ) : ℂ) *
                        (-((k2 : ℝ) : ℂ)) else 0) := by
                  intro r
                  by_cases hr1 : r.val < k1
                  · rw [if_pos hr1]; dsimp only [suNGenRaw]; rw [Matrix.diagonal_apply, if_pos rfl]
                    by_cases hr2 : r.val < k2
                    · rw [if_pos hr2, if_pos hr2, if_neg (ne_of_lt hr2), add_zero]
                    · rw [if_neg hr2, if_neg hr2, zero_add]
                  · have hr2 : ¬ r.val < k2 := fun h => hr1 (lt_trans h hk2lt1)
                    have heq2 : r.val ≠ k2 := fun h => hr1 (h ▸ hk2lt1)
                    rw [if_neg hr1, if_neg hr2, if_neg heq2, add_zero]
                rw [Finset.sum_congr rfl fun r _ => hsplit r, Finset.sum_add_distrib,
                  fin_lt_sum_eq_const k2 hk2, fin_eq_sum_eq_single k2 hk2]
                push_cast; ring
              have hk1zero : (suNGenRaw N (.diag n)) ⟨k1, hk1⟩ ⟨k1, hk1⟩ = 0 := by
                have h1 : ¬ k1 < k2 := by omega
                have h2 : k1 ≠ k2 := by omega
                dsimp only [suNGenRaw]
                rw [Matrix.diagonal_apply, if_pos rfl, if_neg h1, if_neg h2]
              rw [hrest, hk1zero]
              ring

theorem suNGen_traceOrthonormal (N : ℕ) (hN : 2 ≤ N) :
    TraceOrthonormal (suNGen N hN) := by
  intro a b
  rw [suNGen, suNGen, sun_sym_antisym_diag_orth]
  by_cases hab : a = b
  · subst hab; simp
  · have hne : sunIdxEquiv N (by omega) a ≠ sunIdxEquiv N (by omega) b :=
      fun h => hab ((sunIdxEquiv N (by omega)).injective h)
    simp [hab, hne]

private theorem eq_zero_of_trace_and_suNGenRaw_trace_zero {N : ℕ} (hN : 2 ≤ N)
    (Δ : Matrix (Fin N) (Fin N) ℂ) (htr : Δ.trace = 0)
    (hgen : ∀ idx : SUNIdx N, (Δ * suNGenRaw N idx).trace = 0) : Δ = 0 := by
  have hoff : ∀ i j : Fin N, i < j → Δ i j = 0 ∧ Δ j i = 0 := by
    intro i j hij
    have hs := hgen (.sym i j hij)
    have ha := hgen (.antisym i j hij)
    rw [trace_mul_sym] at hs
    rw [trace_mul_antisym] at ha
    have h1 : Δ j i + Δ i j = 0 := by
      have := congrArg (2 * ·) hs
      simpa [mul_assoc] using this
    have h2 : -Complex.I * Δ j i + Complex.I * Δ i j = 0 := by
      have := congrArg (2 * ·) ha
      simpa [mul_assoc] using this
    have h3 : Δ j i - Δ i j = 0 := by
      have hII : Complex.I * Complex.I = -1 := Complex.I_mul_I
      calc Δ j i - Δ i j
          = (-(Complex.I * Complex.I)) * Δ j i + (Complex.I * Complex.I) * Δ i j := by
              rw [hII]; ring
        _ = Complex.I * (-Complex.I * Δ j i + Complex.I * Δ i j) := by ring
        _ = 0 := by rw [h2, mul_zero]
    exact ⟨by linear_combination (h1 - h3) / 2, by linear_combination (h1 + h3) / 2⟩
  have hdiag_step : ∀ (k : ℕ) (hk : k < N), Δ ⟨k, hk⟩ ⟨k, hk⟩ = Δ ⟨0, by omega⟩ ⟨0, by omega⟩ := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
        intro hk
        cases k with
        | zero => rfl
        | succ m =>
            have hm : m < N - 1 := by omega
            have hd := hgen (.diag ⟨m, hm⟩)
            rw [trace_mul_diag] at hd
            have hpos : (0 : ℝ) < 2 * (((⟨m, hm⟩ : Fin (N - 1)).val + 1 : ℕ) : ℝ) *
                ((((⟨m, hm⟩ : Fin (N - 1)).val + 1 : ℕ) : ℝ) + 1) := by positivity
            have hnorm_ne : ((1 / Real.sqrt (2 * (((⟨m, hm⟩ : Fin (N - 1)).val + 1 : ℕ) : ℝ) *
                ((((⟨m, hm⟩ : Fin (N - 1)).val + 1 : ℕ) : ℝ) + 1)) : ℝ) : ℂ) ≠ 0 :=
              Complex.ofReal_ne_zero.mpr (one_div_ne_zero (Real.sqrt_pos.mpr hpos).ne')
            have hsum_eq : (∑ r : Fin N, if r.val < m + 1 then Δ r r else 0) =
                ((m + 1 : ℕ) : ℂ) * Δ ⟨m + 1, hk⟩ ⟨m + 1, hk⟩ := by
              have hz := (mul_eq_zero.mp hd).resolve_left hnorm_ne
              exact sub_eq_zero.mp hz
            have hsum_const : (∑ r : Fin N, if r.val < m + 1 then Δ r r else 0) =
                ((m + 1 : ℕ) : ℂ) * Δ ⟨0, by omega⟩ ⟨0, by omega⟩ := by
              have hcongr : ∀ r : Fin N, (if r.val < m + 1 then Δ r r else 0) =
                  (if r.val < m + 1 then Δ ⟨0, by omega⟩ ⟨0, by omega⟩ else 0) := by
                intro r
                by_cases hr : r.val < m + 1
                · have hih := ih r.val hr (by omega)
                  simpa [hr] using hih
                · simp [hr]
              rw [Finset.sum_congr rfl fun r _ => hcongr r, fin_lt_sum_eq_const (m + 1) hk]
            have hm1_ne : ((m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
            exact mul_left_cancel₀ hm1_ne (hsum_eq.symm.trans hsum_const)
  have hdiag0 : Δ ⟨0, by omega⟩ ⟨0, by omega⟩ = 0 := by
    have htr' : (∑ r : Fin N, Δ r r) = (N : ℂ) * Δ ⟨0, by omega⟩ ⟨0, by omega⟩ := by
      have hcongr : ∀ r : Fin N, Δ r r = Δ ⟨0, by omega⟩ ⟨0, by omega⟩ := fun r =>
        hdiag_step r.val r.isLt
      rw [Finset.sum_congr rfl fun r _ => hcongr r, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
    have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have htr_sum : (∑ r : Fin N, Δ r r) = 0 := htr
    exact mul_left_cancel₀ hN0 (by rw [← htr', htr_sum, mul_zero])
  ext r s
  rcases lt_trichotomy r s with hrs | rfl | hrs
  · exact (hoff r s hrs).1
  · rw [hdiag_step r.val r.isLt, hdiag0]; rfl
  · exact (hoff s r hrs).2

/-- The canonical real structure constants `f_{abc} = -2i · tr([T_a, T_b] T_c)` of `SU(N)`
(`N ≥ 2`). -/
def suNFabc (N : ℕ) (hN : 2 ≤ N) (a b c : Fin (N ^ 2 - 1)) : ℝ :=
  (-2 * Complex.I * ((suNGen N hN a * suNGen N hN b - suNGen N hN b * suNGen N hN a) *
    suNGen N hN c).trace).re

theorem suNGen_closes (N : ℕ) (hN : 2 ≤ N) :
    ClosesWithStructureConstants (suNGen N hN) (suNFabc N hN) := by
  intro a b
  let M : Matrix (Fin N) (Fin N) ℂ :=
    (-Complex.I) • (suNGen N hN a * suNGen N hN b - suNGen N hN b * suNGen N hN a)
  have hM_herm : M.IsHermitian := by
    have hTa := suNGen_isHermitian N hN a
    have hTb := suNGen_isHermitian N hN b
    rw [Matrix.IsHermitian]
    calc Mᴴ = ((-Complex.I) • (suNGen N hN a * suNGen N hN b - suNGen N hN b * suNGen N hN a))ᴴ := rfl
      _ = star (-Complex.I) • (suNGen N hN a * suNGen N hN b - suNGen N hN b * suNGen N hN a)ᴴ := by
          rw [Matrix.conjTranspose_smul]
      _ = Complex.I • ((suNGen N hN a * suNGen N hN b)ᴴ - (suNGen N hN b * suNGen N hN a)ᴴ) := by
          simp [Complex.conj_I, Matrix.conjTranspose_sub]
      _ = Complex.I • (suNGen N hN b * suNGen N hN a - suNGen N hN a * suNGen N hN b) := by
          rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hTa, hTb]
      _ = M := by simp [M, smul_sub, sub_eq_add_neg]; abel
  have hM_tr : M.trace = 0 := by
    simp only [M, Matrix.trace_smul, Matrix.trace_sub]
    rw [Matrix.trace_mul_comm (suNGen N hN a) (suNGen N hN b), sub_self, smul_zero]
  have hcoeff_real : ∀ c : Fin (N ^ 2 - 1),
      ((suNFabc N hN a b c : ℝ) : ℂ) = 2 * (M * suNGen N hN c).trace := by
    intro c
    have him : (2 * (M * suNGen N hN c).trace).im = 0 := by
      have hconj : star (M * suNGen N hN c).trace = (M * suNGen N hN c).trace := by
        calc star (M * suNGen N hN c).trace
            = (M * suNGen N hN c)ᴴ.trace := (Matrix.trace_conjTranspose _).symm
          _ = (suNGen N hN c * M).trace := by
              rw [Matrix.conjTranspose_mul, (suNGen_isHermitian N hN c).eq, hM_herm.eq]
          _ = (M * suNGen N hN c).trace := Matrix.trace_mul_comm _ _
      have htr_im : (M * suNGen N hN c).trace.im = 0 := by
        have := congrArg Complex.im hconj
        simp only [Complex.star_def, Complex.conj_im] at this
        linarith
      simp [htr_im]
    have heq : 2 * (M * suNGen N hN c).trace =
        -2 * Complex.I * ((suNGen N hN a * suNGen N hN b - suNGen N hN b * suNGen N hN a) *
          suNGen N hN c).trace := by
      simp only [M, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
      ring
    rw [suNFabc, ← heq]
    apply Complex.ext
    · rfl
    · simp [him]
  let Δ : Matrix (Fin N) (Fin N) ℂ :=
    M - ∑ c : Fin (N ^ 2 - 1), (suNFabc N hN a b c : ℂ) • suNGen N hN c
  have hΔ_tr : Δ.trace = 0 := by
    simp only [Δ, Matrix.trace_sub, hM_tr, zero_sub, Matrix.trace_sum, Matrix.trace_smul,
      suNGen_trace_zero, smul_zero, Finset.sum_const_zero, neg_zero]
  have hΔ_gen : ∀ idx : SUNIdx N, (Δ * suNGenRaw N idx).trace = 0 := by
    intro idx
    let d := (sunIdxEquiv N (by omega)).symm idx
    have hraw : suNGenRaw N idx = suNGen N hN d := by
      simp [suNGen, d]
    rw [hraw]
    have htr_x : ∀ x : Fin (N ^ 2 - 1),
        (suNGen N hN x * suNGen N hN d).trace = if x = d then (1 / 2 : ℂ) else 0 :=
      fun x => suNGen_traceOrthonormal N hN x d
    simp only [Δ, Matrix.sub_mul, Matrix.trace_sub, Finset.sum_mul, Matrix.smul_mul,
      Matrix.trace_sum, Matrix.trace_smul]
    simp_rw [htr_x]
    simp only [smul_eq_mul, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [hcoeff_real d]
    ring
  have hΔ0 : Δ = 0 := eq_zero_of_trace_and_suNGenRaw_trace_zero hN Δ hΔ_tr hΔ_gen
  have hM_eq : M = ∑ c : Fin (N ^ 2 - 1), (suNFabc N hN a b c : ℂ) • suNGen N hN c :=
    sub_eq_zero.mp hΔ0
  have hcomm : suNGen N hN a * suNGen N hN b - suNGen N hN b * suNGen N hN a =
      Complex.I • M := by
    simp [M, smul_smul, Complex.I_mul_I]
  rw [hcomm, hM_eq]

/-- **The `SU(N)` gauge algebra** for every `N ≥ 2` (`N_c = N² - 1` colours). -/
def suNGaugeAlgebra (N : ℕ) (hN : 2 ≤ N) : GaugeAlgebra (N ^ 2 - 1) :=
  gaugeAlgebraOfTraceOrthonormal (suNGen N hN) (suNFabc N hN)
    (suNGen_traceOrthonormal N hN) (suNGen_closes N hN)

private theorem suNFabc_eq_of_indices {N : ℕ} (hN : 2 ≤ N)
    {a b c : Fin (N ^ 2 - 1)} (ia ib ic : SUNIdx N)
    (ha : sunIdxEquiv N (by omega) a = ia)
    (hb : sunIdxEquiv N (by omega) b = ib)
    (hc : sunIdxEquiv N (by omega) c = ic) :
    suNFabc N hN a b c =
      (-2 * Complex.I * ((suNGenRaw N ia * suNGenRaw N ib - suNGenRaw N ib * suNGenRaw N ia) *
        suNGenRaw N ic).trace).re := by
  simp [suNFabc, suNGen, ha, hb, hc]

/-- Every `SU(N)` (`N ≥ 2`) has a non-abelian Pauli triple `(a, b, c)` with `f_{abc} = 1` and
`f_{acb} = -1`, built from `sym 0 1`, `antisym 0 1`, `diag 0`. -/
theorem suNFabc_pauli_triple (N : ℕ) (hN : 2 ≤ N) :
    ∃ a b c : Fin (N ^ 2 - 1), suNFabc N hN a b c = 1 ∧ suNFabc N hN a c b = -1 := by
  let i0 : Fin N := ⟨0, by omega⟩
  let i1 : Fin N := ⟨1, by omega⟩
  have h01 : i0 < i1 := by change (0 : ℕ) < 1; decide
  let m0 : Fin (N - 1) := ⟨0, by omega⟩
  let a := (sunIdxEquiv N (by omega)).symm (.sym i0 i1 h01)
  let b := (sunIdxEquiv N (by omega)).symm (.antisym i0 i1 h01)
  let c := (sunIdxEquiv N (by omega)).symm (.diag m0)
  have ha : sunIdxEquiv N (by omega) a = .sym i0 i1 h01 := Equiv.apply_symm_apply _ _
  have hb : sunIdxEquiv N (by omega) b = .antisym i0 i1 h01 := Equiv.apply_symm_apply _ _
  have hc : sunIdxEquiv N (by omega) c = .diag m0 := Equiv.apply_symm_apply _ _
  have hsqrt4 : Real.sqrt (2 * (1 : ℝ) * (1 + 1)) = 2 := by
    rw [show (2 * (1 : ℝ) * (1 + 1) : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hm0_val : (m0.val + 1 : ℕ) = 1 := rfl
  have hnorm_c : ((1 / Real.sqrt (2 * (((m0.val + 1 : ℕ) : ℝ)) *
      ((((m0.val + 1 : ℕ) : ℝ)) + 1)) : ℝ) : ℂ) = (1 / 2 : ℂ) := by
    rw [hm0_val]
    push_cast
    rw [hsqrt4]
    norm_num
  have htr : ((suNGenRaw N (.sym i0 i1 h01) * suNGenRaw N (.antisym i0 i1 h01) -
      suNGenRaw N (.antisym i0 i1 h01) * suNGenRaw N (.sym i0 i1 h01)) *
      suNGenRaw N (.diag m0)).trace = Complex.I / 2 := by
    have hdiag_mul : ∀ M : Matrix (Fin N) (Fin N) ℂ,
        (M * suNGenRaw N (.diag m0)).trace = (1 / 2 : ℂ) * (M i0 i0 - M i1 i1) := by
      intro M
      rw [trace_mul_diag]
      have hm0 : m0.val + 1 = 1 := rfl
      have hs : (∑ r : Fin N, if r.val < m0.val + 1 then M r r else 0) = M i0 i0 := by
        rw [Finset.sum_eq_single i0]
        · simp [i0, hm0]
        · intro r _ hr
          have hr0 : r.val ≠ 0 := fun h => hr (Fin.ext h)
          have hnot : ¬ r.val < 1 := by omega
          simp [hm0, hnot]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      have hi1_eq : (⟨m0.val + 1, by omega⟩ : Fin N) = i1 := Fin.ext rfl
      rw [hs, hi1_eq, hnorm_c, hm0]
      push_cast
      ring
    rw [hdiag_mul]
    have hi01 : i0 ≠ i1 := ne_of_lt h01
    have hprod00 : (suNGenRaw N (.sym i0 i1 h01) * suNGenRaw N (.antisym i0 i1 h01)) i0 i0 =
        Complex.I / 4 := by
      simp only [suNGenRaw, Matrix.mul_apply, Matrix.smul_apply, Matrix.add_apply,
        matUnit_apply, smul_eq_mul]
      rw [Finset.sum_eq_single i1]
      · simp [hi01, hi01.symm]; ring
      · intro k _ hk; simp [hi01, hi01.symm, hk, Ne.symm hk]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    have hprod00' : (suNGenRaw N (.antisym i0 i1 h01) * suNGenRaw N (.sym i0 i1 h01)) i0 i0 =
        -Complex.I / 4 := by
      simp only [suNGenRaw, Matrix.mul_apply, Matrix.smul_apply, Matrix.add_apply,
        matUnit_apply, smul_eq_mul]
      rw [Finset.sum_eq_single i1]
      · simp [hi01, hi01.symm]; ring
      · intro k _ hk; simp [hi01, hi01.symm, hk, Ne.symm hk]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    have hprod11 : (suNGenRaw N (.sym i0 i1 h01) * suNGenRaw N (.antisym i0 i1 h01)) i1 i1 =
        -Complex.I / 4 := by
      simp only [suNGenRaw, Matrix.mul_apply, Matrix.smul_apply, Matrix.add_apply,
        matUnit_apply, smul_eq_mul]
      rw [Finset.sum_eq_single i0]
      · simp [hi01, hi01.symm]; ring
      · intro k _ hk; simp [hi01, hi01.symm, hk, Ne.symm hk]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    have hprod11' : (suNGenRaw N (.antisym i0 i1 h01) * suNGenRaw N (.sym i0 i1 h01)) i1 i1 =
        Complex.I / 4 := by
      simp only [suNGenRaw, Matrix.mul_apply, Matrix.smul_apply, Matrix.add_apply,
        matUnit_apply, smul_eq_mul]
      rw [Finset.sum_eq_single i0]
      · simp [hi01, hi01.symm]; ring
      · intro k _ hk; simp [hi01, hi01.symm, hk, Ne.symm hk]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    simp only [Matrix.sub_apply]
    rw [hprod00, hprod00', hprod11, hprod11']
    ring
  have habc : suNFabc N hN a b c = 1 := by
    rw [suNFabc_eq_of_indices hN _ _ _ ha hb hc, htr]
    have h1 : -2 * Complex.I * (Complex.I / 2) = 1 := by
      calc -2 * Complex.I * (Complex.I / 2) = -(Complex.I * Complex.I) := by ring
        _ = 1 := by rw [Complex.I_mul_I]; norm_num
    rw [h1]
    simp
  have hacb : suNFabc N hN a c b = -1 := by
    have hrot := structureConstant_antisymm_rotate (suNGen_traceOrthonormal N hN)
      (suNGen_closes N hN) a b c
    linarith
  exact ⟨a, b, c, habc, hacb⟩

/-- Every `SU(N)` (`N ≥ 2`) has non-symmetric structure constants `∃ a b c, f_{abc} ≠ f_{acb}`. -/
theorem suNFabc_nonabelian (N : ℕ) (hN : 2 ≤ N) :
    ∃ a b c : Fin (N ^ 2 - 1), suNFabc N hN a b c ≠ suNFabc N hN a c b := by
  obtain ⟨a, b, c, h1, h2⟩ := suNFabc_pauli_triple N hN
  exact ⟨a, b, c, by linarith⟩

/-! ### Concrete `SU(3)` Gell-Mann closure and unconditional mass gap -/

/-- The canonical structure constants of `ChapterGellMann.su3gen` (`T_a = ½ λ^a`). -/
def su3Fabc (a b c : Fin 8) : ℝ :=
  (-2 * Complex.I * ((su3gen a * su3gen b - su3gen b * su3gen a) * su3gen c).trace).re

private theorem gellMann_eq_zero_of_trace_and_su3gen_trace_zero
    (Δ : Matrix (Fin 3) (Fin 3) ℂ) (htr : Δ.trace = 0)
    (hgen : ∀ c : Fin 8, (Δ * su3gen c).trace = 0) : Δ = 0 := by
  have htr' : Δ 0 0 + Δ 1 1 + Δ 2 2 = 0 := by
    simpa [Matrix.trace, Matrix.diag, Fin.sum_univ_three] using htr
  have ht : ∀ c : Fin 8, (Δ * gellMann c).trace = 0 := by
    intro c
    have hc := hgen c
    have hsm : Δ * su3gen c = (1 / 2 : ℂ) • (Δ * gellMann c) := by
      rw [su3gen, Matrix.mul_smul]
    rw [hsm, Matrix.trace_smul] at hc
    exact (smul_eq_zero.mp hc).resolve_left (by norm_num)
  have h0 := ht 0
  have h1 := ht 1
  have h2 := ht 2
  have h3 := ht 3
  have h4 := ht 4
  have h5 := ht 5
  have h6 := ht 6
  have h7 := ht 7
  simp [gellMann, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_three]
    at h0 h1 h2 h3 h4 h5 h6 h7
  have h0' : Δ 1 0 + Δ 0 1 = 0 := by linear_combination h0
  have h1' : -Complex.I * Δ 1 0 + Complex.I * Δ 0 1 = 0 := by linear_combination h1
  have h2' : Δ 0 0 - Δ 1 1 = 0 := by linear_combination h2
  have h3' : Δ 2 0 + Δ 0 2 = 0 := by linear_combination h3
  have h4' : -Complex.I * Δ 2 0 + Complex.I * Δ 0 2 = 0 := by linear_combination h4
  have h5' : Δ 2 1 + Δ 1 2 = 0 := by linear_combination h5
  have h6' : -Complex.I * Δ 2 1 + Complex.I * Δ 1 2 = 0 := by linear_combination h6
  have h7_sub : Δ 0 0 + Δ 1 1 - 2 * Δ 2 2 = 0 := by
    have hsqrt_ne : ((Real.sqrt 3 : ℂ)⁻¹) ≠ 0 :=
      inv_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne')
    have heq : ((Real.sqrt 3 : ℂ)⁻¹) * (Δ 0 0 + Δ 1 1 - 2 * Δ 2 2) = 0 := by
      linear_combination h7
    exact (mul_eq_zero.mp heq).resolve_left hsqrt_ne
  have hpair : ∀ x y : ℂ, x + y = 0 → -Complex.I * x + Complex.I * y = 0 → x = 0 ∧ y = 0 := by
    intro x y s d
    have hmul : Complex.I * (-Complex.I * x + Complex.I * y) = x - y := by
      calc Complex.I * (-Complex.I * x + Complex.I * y)
          = -(Complex.I * Complex.I) * x + (Complex.I * Complex.I) * y := by ring
        _ = -(-1 : ℂ) * x + (-1 : ℂ) * y := by rw [Complex.I_mul_I]
        _ = x - y := by ring
    have hxy : x - y = 0 := by rw [← hmul, d, mul_zero]
    exact ⟨by linear_combination (s + hxy) / 2, by linear_combination (s - hxy) / 2⟩
  obtain ⟨e10, e01⟩ := hpair _ _ h0' h1'
  obtain ⟨e20, e02⟩ := hpair _ _ h3' h4'
  obtain ⟨e21, e12⟩ := hpair _ _ h5' h6'
  have e22 : Δ 2 2 = 0 := by linear_combination (htr' - h7_sub) / 3
  have e11 : Δ 1 1 = 0 := by linear_combination (htr' - h2' - e22) / 2
  have e00 : Δ 0 0 = 0 := by linear_combination htr' - e11 - e22
  ext i j
  fin_cases i <;> fin_cases j <;> simp [e00, e01, e02, e10, e11, e12, e20, e21, e22]

theorem su3gen_closes : ClosesWithStructureConstants su3gen su3Fabc := by
  intro a b
  let M : Matrix (Fin 3) (Fin 3) ℂ := (-Complex.I) • (su3gen a * su3gen b - su3gen b * su3gen a)
  have hM_herm : M.IsHermitian := by
    have hTa := su3gen_isHermitian a
    have hTb := su3gen_isHermitian b
    rw [Matrix.IsHermitian]
    calc Mᴴ = ((-Complex.I) • (su3gen a * su3gen b - su3gen b * su3gen a))ᴴ := rfl
      _ = star (-Complex.I) • (su3gen a * su3gen b - su3gen b * su3gen a)ᴴ := by
          rw [Matrix.conjTranspose_smul]
      _ = Complex.I • (su3gen b * su3gen a - su3gen a * su3gen b) := by
          simp [Complex.conj_I, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, hTa.eq, hTb.eq]
      _ = M := by simp [M, smul_sub, sub_eq_add_neg]; abel
  have hM_tr : M.trace = 0 := by
    simp only [M, Matrix.trace_smul, Matrix.trace_sub]
    rw [Matrix.trace_mul_comm (su3gen a) (su3gen b), sub_self, smul_zero]
  have hcoeff_real : ∀ c : Fin 8, (su3Fabc a b c : ℂ) = 2 * (M * su3gen c).trace := by
    intro c
    have him : (2 * (M * su3gen c).trace).im = 0 := by
      have hconj : star (M * su3gen c).trace = (M * su3gen c).trace := by
        calc star (M * su3gen c).trace = (M * su3gen c)ᴴ.trace := (Matrix.trace_conjTranspose _).symm
          _ = (su3gen c * M).trace := by
              rw [Matrix.conjTranspose_mul, (su3gen_isHermitian c).eq, hM_herm.eq]
          _ = (M * su3gen c).trace := Matrix.trace_mul_comm _ _
      have htr_im : (M * su3gen c).trace.im = 0 := by
        have := congrArg Complex.im hconj
        simp only [Complex.star_def, Complex.conj_im] at this
        linarith
      simp [htr_im]
    have heq : 2 * (M * su3gen c).trace =
        -2 * Complex.I * ((su3gen a * su3gen b - su3gen b * su3gen a) * su3gen c).trace := by
      simp only [M, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
      ring
    rw [su3Fabc, ← heq]
    apply Complex.ext
    · rfl
    · simp [him]
  have hΔ_gen_su3 : ∀ c : Fin 8,
      ((M - ∑ k : Fin 8, (su3Fabc a b k : ℂ) • su3gen k) * su3gen c).trace = 0 := by
    intro c
    have htr_x : ∀ k : Fin 8, (su3gen k * su3gen c).trace = if k = c then (1 / 2 : ℂ) else 0 :=
      fun k => su3gen_traceOrthonormal k c
    simp only [Matrix.sub_mul, Matrix.trace_sub, Finset.sum_mul, Matrix.smul_mul,
      Matrix.trace_sum, Matrix.trace_smul]
    simp_rw [htr_x]
    simp only [smul_eq_mul, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [hcoeff_real c]
    ring
  have hΔ0 := gellMann_eq_zero_of_trace_and_su3gen_trace_zero
    (M - ∑ c : Fin 8, (su3Fabc a b c : ℂ) • su3gen c)
    (by simp only [Matrix.trace_sub, hM_tr, zero_sub, Matrix.trace_sum, Matrix.trace_smul,
        su3gen_trace_zero, smul_zero, Finset.sum_const_zero, neg_zero])
    hΔ_gen_su3
  have hM_eq : M = ∑ c : Fin 8, (su3Fabc a b c : ℂ) • su3gen c := sub_eq_zero.mp hΔ0
  have hcomm : su3gen a * su3gen b - su3gen b * su3gen a = Complex.I • M := by
    simp [M, smul_smul, Complex.I_mul_I]
  rw [hcomm, hM_eq]

/-- Concrete `SU(3)` `GaugeAlgebra 8` built from `ChapterGellMann.su3gen`. -/
def su3GaugeAlgebra : GaugeAlgebra 8 :=
  gaugeAlgebraOfTraceOrthonormal su3gen su3Fabc su3gen_traceOrthonormal su3gen_closes

theorem su3Fabc_zero_one_two : su3Fabc 0 1 2 = 1 := by
  have hcomm01 : su3gen 0 * su3gen 1 - su3gen 1 * su3gen 0 = Complex.I • su3gen 2 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [su3gen, gellMann, Matrix.mul_apply, Fin.sum_univ_three, smul_eq_mul] <;> ring
  have htr : ((su3gen 0 * su3gen 1 - su3gen 1 * su3gen 0) * su3gen 2).trace = Complex.I / 2 := by
    rw [hcomm01, Matrix.smul_mul, Matrix.trace_smul, su3gen_traceOrthonormal 2 2]
    simp [smul_eq_mul]
    ring
  rw [su3Fabc, htr]
  have h1 : -2 * Complex.I * (Complex.I / 2) = 1 := by
    calc -2 * Complex.I * (Complex.I / 2) = -(Complex.I * Complex.I) := by ring
      _ = 1 := by rw [Complex.I_mul_I]; norm_num
  rw [h1]
  simp

theorem su3Fabc_zero_two_one : su3Fabc 0 2 1 = -1 := by
  have hrot := structureConstant_antisymm_rotate su3gen_traceOrthonormal su3gen_closes 0 1 2
  rw [su3Fabc_zero_one_two] at hrot
  linarith

/-- **Unconditional `99`-coordinate `SU(3)` one-particle form gap** with explicit floor `μ = 1/2`. -/
theorem su3_ymHamiltonian_inner_gap :
    HasOneParticleFormGapPoly su3Fabc (1 / 2 : ℝ) := by
  have hgap := ymHamiltonian_inner_gap su3Fabc (a := 0) (b := 1) (c := 2) (by
    rw [su3Fabc_zero_one_two, su3Fabc_zero_two_one]; norm_num)
  have h3 : ((1 / 2 : ℝ) ^ (3 : ℝ)) = 1 / 8 := by
    rw [Real.rpow_ofNat]; norm_num
  have h8 : ((su3Fabc 0 1 2 - su3Fabc 0 2 1) ^ 2 / 32 : ℝ) = (1 / 2 : ℝ) ^ (3 : ℝ) := by
    rw [su3Fabc_zero_one_two, su3Fabc_zero_two_one, h3]; norm_num
  have hval : (((su3Fabc 0 1 2 - su3Fabc 0 2 1) ^ 2 / 32 : ℝ) ^ (1 / 3 : ℝ)) = 1 / 2 := by
    rw [h8, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    norm_num
  simpa only [hval] using hgap

/-- **Unconditional `SU(3)` nested-Fock mass gap and spectral PVM void on `(0, 1/2)`** for the
concrete Gell-Mann structure constants `su3Fabc`. -/
theorem su3_ym_fock_mass_gap_unconditional (e : ℕ ≃ (Fin 99 →₀ ℕ)) :
    (∃ (Dom : Submodule ℂ Fock) (A : Dom →ₗ[ℂ] Fock),
        IsPositiveSelfAdjointExtension (dGammaOp (ymFockCol e su3Fabc)) A) ∧
      dGamma (ymFockCol e su3Fabc) vac = 0 ∧
      (∀ u : FockAlg, u 0 = 0 → u ≠ 0 →
        0 < (inner ℂ (toLp u) (toLp (dGamma (ymFockCol e su3Fabc) u)) : ℂ).re) ∧
      (ymInnerPvm su3Fabc).p (Set.Ioo 0 (1 / 2 : ℝ)) = 0 := by
  have h := ym_fock_mass_gap_unconditional e su3Fabc (a := 0) (b := 1) (c := 2) (by
    rw [su3Fabc_zero_one_two, su3Fabc_zero_two_one]; norm_num)
  have h3 : ((1 / 2 : ℝ) ^ (3 : ℝ)) = 1 / 8 := by
    rw [Real.rpow_ofNat]; norm_num
  have h8 : ((su3Fabc 0 1 2 - su3Fabc 0 2 1) ^ 2 / 32 : ℝ) = (1 / 2 : ℝ) ^ (3 : ℝ) := by
    rw [su3Fabc_zero_one_two, su3Fabc_zero_two_one, h3]; norm_num
  have hval : (((su3Fabc 0 1 2 - su3Fabc 0 2 1) ^ 2 / 32 : ℝ) ^ (1 / 3 : ℝ)) = 1 / 2 := by
    rw [h8, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    norm_num
  simpa only [hval] using h

/-! ## 2. Adjoint automorphism flow `adFlow` for arbitrary `GaugeAlgebra Nc` -/

/-- The adjoint-action matrix `(M_d)_{bc} = f_{bcd}` of colour generator `d`. -/
def adMat {Nc : ℕ} (G : GaugeAlgebra Nc) (d : Fin Nc) : Matrix (Fin Nc) (Fin Nc) ℝ :=
  fun b c => G.f b c d

theorem adMat_antisymm {Nc : ℕ} (G : GaugeAlgebra Nc) (d b c : Fin Nc) :
    adMat G d c b = -adMat G d b c :=
  G.antisymm c b d

theorem adMat_transpose {Nc : ℕ} (G : GaugeAlgebra Nc) (d : Fin Nc) :
    Matrix.transpose (adMat G d) = -adMat G d := by
  ext b c
  exact adMat_antisymm G d b c

/-- One-parameter adjoint colour-rotation group `R(t) = exp((-t) • M_d)`. -/
def adFlow {Nc : ℕ} (G : GaugeAlgebra Nc) (d : Fin Nc) (t : ℝ) : Matrix (Fin Nc) (Fin Nc) ℝ :=
  NormedSpace.exp ((-t) • adMat G d)

@[simp] theorem adFlow_zero {Nc : ℕ} (G : GaugeAlgebra Nc) (d : Fin Nc) :
    adFlow G d 0 = 1 := by
  simp [adFlow]

theorem adFlow_add {Nc : ℕ} (G : GaugeAlgebra Nc) (d : Fin Nc) (s t : ℝ) :
    adFlow G d s * adFlow G d t = adFlow G d (s + t) := by
  have hcomm : Commute ((-s) • adMat G d) ((-t) • adMat G d) :=
    ((Commute.refl (adMat G d)).smul_left (-s)).smul_right (-t)
  simp only [adFlow]
  calc NormedSpace.exp ((-s) • adMat G d) * NormedSpace.exp ((-t) • adMat G d)
      = NormedSpace.exp ((-s) • adMat G d + (-t) • adMat G d) :=
        (NormedSpace.exp_add_of_commute hcomm).symm
    _ = NormedSpace.exp ((-(s + t)) • adMat G d) := by
        rw [← add_smul, show (-(s + t) : ℝ) = -s + -t by ring]

theorem adFlow_transpose_mul {Nc : ℕ} (G : GaugeAlgebra Nc) (d : Fin Nc) (t : ℝ) :
    Matrix.transpose (adFlow G d t) * adFlow G d t = 1 := by
  have hM : Matrix.transpose ((-t) • adMat G d) = -((-t) • adMat G d) := by
    rw [Matrix.transpose_smul, adMat_transpose, smul_neg]
  have htrans : Matrix.transpose (adFlow G d t) = NormedSpace.exp (Matrix.transpose ((-t) • adMat G d)) := by
    rw [adFlow]
    exact (Matrix.exp_transpose ((-t) • adMat G d)).symm
  rw [htrans, hM]
  change NormedSpace.exp (-((-t) • adMat G d)) * NormedSpace.exp ((-t) • adMat G d) = 1
  rw [← NormedSpace.exp_add_of_commute (Commute.neg_left (Commute.refl ((-t) • adMat G d))),
    neg_add_cancel, NormedSpace.exp_zero]

theorem adFlow_mul_transpose {Nc : ℕ} (G : GaugeAlgebra Nc) (d : Fin Nc) (t : ℝ) :
    adFlow G d t * Matrix.transpose (adFlow G d t) = 1 :=
  mul_eq_one_comm.mp (adFlow_transpose_mul G d t)

theorem adFlow_hasDerivAt_right {Nc : ℕ} (G : GaugeAlgebra Nc) (d : Fin Nc) (t : ℝ) :
    HasDerivAt (fun s : ℝ => adFlow G d s) (-(adFlow G d t * adMat G d)) t := by
  have h1 : HasDerivAt (fun s : ℝ => NormedSpace.exp (s • (-(adMat G d))))
      ((-(adMat G d)) * NormedSpace.exp (t • (-(adMat G d)))) t :=
    hasDerivAt_exp_smul_const' (-(adMat G d)) t
  have hcomm : Commute (adMat G d) (NormedSpace.exp (t • (-(adMat G d)))) := by
    have hc : Commute (-(adMat G d)) (NormedSpace.exp (t • (-(adMat G d)))) :=
      Commute.exp_right ((Commute.refl (-(adMat G d))).smul_right t)
    simpa using hc.neg_left
  have heq : (-(adMat G d)) * NormedSpace.exp (t • (-(adMat G d))) =
      -(adFlow G d t * adMat G d) := by
    rw [neg_mul, hcomm.eq]
    simp [adFlow, smul_neg, neg_smul]
  rw [heq] at h1
  simpa [adFlow, smul_neg, neg_smul] using h1

private theorem jacobi_adFlow_coeff {Nc : ℕ} (G : GaugeAlgebra Nc) (d a1 b1 c1 : Fin Nc) :
    (∑ a : Fin Nc, G.f a b1 c1 * adMat G d a1 a) +
      (∑ b : Fin Nc, G.f a1 b c1 * adMat G d b1 b) +
      (∑ c : Fin Nc, G.f a1 b1 c * adMat G d c1 c) = 0 := by
  have hJ := G.jacobi b1 c1 a1 d
  rw [← neg_zero, ← hJ, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  have e1 : G.f e b1 c1 * adMat G d a1 e = -(G.f b1 c1 e * G.f e a1 d) := by
    rw [adMat, ← (G.cyclic b1 c1 e).trans (G.cyclic c1 e b1), G.antisymm a1 e d]; ring
  have e2 : G.f a1 e c1 * adMat G d b1 e = -(G.f c1 a1 e * G.f e b1 d) := by
    rw [adMat, ← G.cyclic c1 a1 e, G.antisymm b1 e d]; ring
  have e3 : G.f a1 b1 e * adMat G d c1 e = -(G.f a1 b1 e * G.f e c1 d) := by
    rw [adMat, G.antisymm c1 e d]; ring
  rw [e1, e2, e3]
  ring

private theorem sum_quad_swap14 {Nc : ℕ} (F : Fin Nc → Fin Nc → Fin Nc → Fin Nc → ℝ) :
    (∑ a : Fin Nc, ∑ b : Fin Nc, ∑ c : Fin Nc, ∑ x : Fin Nc, F a b c x) =
      ∑ x : Fin Nc, ∑ b : Fin Nc, ∑ c : Fin Nc, ∑ a : Fin Nc, F a b c x := by
  have h1 : ∀ a b : Fin Nc,
      (∑ c : Fin Nc, ∑ x : Fin Nc, F a b c x) = ∑ x : Fin Nc, ∑ c : Fin Nc, F a b c x :=
    fun _ _ => Finset.sum_comm
  simp_rw [h1]
  have h2 : ∀ a : Fin Nc,
      (∑ b : Fin Nc, ∑ x : Fin Nc, ∑ c : Fin Nc, F a b c x) =
        ∑ x : Fin Nc, ∑ b : Fin Nc, ∑ c : Fin Nc, F a b c x :=
    fun _ => Finset.sum_comm
  simp_rw [h2]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  exact Finset.sum_comm

/-- **Every adjoint colour rotation preserves the structure constants**:
`Σ_{a,b,c} f_{abc} R(t)_{a' a} R(t)_{b' b} R(t)_{c' c} = f_{a' b' c'}`. -/
theorem adFlow_preserves_f {Nc : ℕ} (G : GaugeAlgebra Nc) (d : Fin Nc) (t : ℝ)
    (a' b' c' : Fin Nc) :
    (∑ a : Fin Nc, ∑ b : Fin Nc, ∑ c : Fin Nc,
        G.f a b c * adFlow G d t a' a * adFlow G d t b' b * adFlow G d t c' c) =
      G.f a' b' c' := by
  let F : ℝ → ℝ := fun s =>
    ∑ a : Fin Nc, ∑ b : Fin Nc, ∑ c : Fin Nc,
      G.f a b c * adFlow G d s a' a * adFlow G d s b' b * adFlow G d s c' c
  have hF0 : F 0 = G.f a' b' c' := by
    simp only [F, adFlow_zero, Matrix.one_apply]
    rw [Finset.sum_eq_single a']
    · rw [Finset.sum_eq_single b']
      · rw [Finset.sum_eq_single c']
        · simp
        · intro c _ hcc; simp [Ne.symm hcc]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      · intro b _ hbb
        refine Finset.sum_eq_zero fun c _ => ?_
        simp [Ne.symm hbb]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · intro a _ haa
      refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun c _ => ?_
      simp [Ne.symm haa]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  have hderiv : ∀ s : ℝ, HasDerivAt F 0 s := by
    intro s
    have hR : ∀ p q : Fin Nc,
        HasDerivAt (fun u : ℝ => adFlow G d u p q)
          (-(∑ x : Fin Nc, adFlow G d s p x * adMat G d x q)) s := by
      intro p q
      have hd := (hasDerivAt_pi.1 ((hasDerivAt_pi.1 (adFlow_hasDerivAt_right G d s)) p)) q
      simpa [Matrix.mul_apply] using hd
    have hterm : ∀ a b c : Fin Nc,
        HasDerivAt (fun u : ℝ => G.f a b c * adFlow G d u a' a * adFlow G d u b' b * adFlow G d u c' c)
          (-((G.f a b c * (∑ x, adFlow G d s a' x * adMat G d x a) * adFlow G d s b' b * adFlow G d s c' c)
           + (G.f a b c * adFlow G d s a' a * (∑ y, adFlow G d s b' y * adMat G d y b) * adFlow G d s c' c)
           + (G.f a b c * adFlow G d s a' a * adFlow G d s b' b * (∑ z, adFlow G d s c' z * adMat G d z c)))) s := by
      intro a b c
      have hd1 := ((hR a' a).const_mul (G.f a b c)).mul (hR b' b)
      have hd2 := hd1.mul (hR c' c)
      refine hd2.congr_deriv ?_
      dsimp only [Pi.mul_apply]
      ring
    have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun a _ =>
      HasDerivAt.fun_sum (u := Finset.univ) fun b _ =>
        HasDerivAt.fun_sum (u := Finset.univ) fun c _ => hterm a b c
    let R := adFlow G d s
    have hT1 : (∑ a : Fin Nc, ∑ b : Fin Nc, ∑ c : Fin Nc,
        G.f a b c * (∑ x, R a' x * adMat G d x a) * R b' b * R c' c) =
        ∑ a1 : Fin Nc, ∑ b1 : Fin Nc, ∑ c1 : Fin Nc,
          (∑ a : Fin Nc, G.f a b1 c1 * adMat G d a1 a) * R a' a1 * R b' b1 * R c' c1 := by
      have h1 : ∀ a b c : Fin Nc,
          G.f a b c * (∑ x, R a' x * adMat G d x a) * R b' b * R c' c =
          ∑ x : Fin Nc, (G.f a b c * adMat G d x a) * R a' x * R b' b * R c' c := by
        intro a b c; rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ => ?_; ring
      simp_rw [h1]
      rw [sum_quad_swap14]
      refine Finset.sum_congr rfl fun a1 _ => Finset.sum_congr rfl fun b1 _ =>
        Finset.sum_congr rfl fun c1 _ => ?_
      simp_rw [Finset.sum_mul]
    have hT2 : (∑ a : Fin Nc, ∑ b : Fin Nc, ∑ c : Fin Nc,
        G.f a b c * R a' a * (∑ y, R b' y * adMat G d y b) * R c' c) =
        ∑ a1 : Fin Nc, ∑ b1 : Fin Nc, ∑ c1 : Fin Nc,
          (∑ b : Fin Nc, G.f a1 b c1 * adMat G d b1 b) * R a' a1 * R b' b1 * R c' c1 := by
      refine Finset.sum_congr rfl fun a1 _ => ?_
      have h2 : ∀ b c : Fin Nc,
          G.f a1 b c * R a' a1 * (∑ y, R b' y * adMat G d y b) * R c' c =
          ∑ y : Fin Nc, (G.f a1 b c * adMat G d y b) * R a' a1 * R b' y * R c' c := by
        intro b c; rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun y _ => ?_; ring
      simp_rw [h2]
      have hswap : ∀ b : Fin Nc,
          (∑ c : Fin Nc, ∑ y : Fin Nc, (G.f a1 b c * adMat G d y b) * R a' a1 * R b' y * R c' c) =
            ∑ y : Fin Nc, ∑ c : Fin Nc, (G.f a1 b c * adMat G d y b) * R a' a1 * R b' y * R c' c :=
        fun _ => Finset.sum_comm
      simp_rw [hswap]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b1 _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c1 _ => ?_
      simp_rw [Finset.sum_mul]
    have hT3 : (∑ a : Fin Nc, ∑ b : Fin Nc, ∑ c : Fin Nc,
        G.f a b c * R a' a * R b' b * (∑ z, R c' z * adMat G d z c)) =
        ∑ a1 : Fin Nc, ∑ b1 : Fin Nc, ∑ c1 : Fin Nc,
          (∑ c : Fin Nc, G.f a1 b1 c * adMat G d c1 c) * R a' a1 * R b' b1 * R c' c1 := by
      refine Finset.sum_congr rfl fun a1 _ => Finset.sum_congr rfl fun b1 _ => ?_
      have h3 : ∀ c : Fin Nc,
          G.f a1 b1 c * R a' a1 * R b' b1 * (∑ z, R c' z * adMat G d z c) =
          ∑ z : Fin Nc, (G.f a1 b1 c * adMat G d z c) * R a' a1 * R b' b1 * R c' z := by
        intro c; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun z _ => ?_; ring
      simp_rw [h3]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c1 _ => ?_
      simp_rw [Finset.sum_mul]
    have hzero : (∑ a : Fin Nc, ∑ b : Fin Nc, ∑ c : Fin Nc,
        -((G.f a b c * (∑ x, R a' x * adMat G d x a) * R b' b * R c' c)
         + (G.f a b c * R a' a * (∑ y, R b' y * adMat G d y b) * R c' c)
         + (G.f a b c * R a' a * R b' b * (∑ z, R c' z * adMat G d z c)))) = 0 := by
      simp_rw [Finset.sum_neg_distrib, Finset.sum_add_distrib]
      rw [hT1, hT2, hT3, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      have hmid : (∑ a1 : Fin Nc,
          ((∑ b1, ∑ c1, (∑ a, G.f a b1 c1 * adMat G d a1 a) * R a' a1 * R b' b1 * R c' c1) +
           (∑ b1, ∑ c1, (∑ b, G.f a1 b c1 * adMat G d b1 b) * R a' a1 * R b' b1 * R c' c1) +
           (∑ b1, ∑ c1, (∑ c, G.f a1 b1 c * adMat G d c1 c) * R a' a1 * R b' b1 * R c' c1))) = 0 := by
        refine Finset.sum_eq_zero fun a1 _ => ?_
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_eq_zero fun b1 _ => ?_
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_eq_zero fun c1 _ => ?_
        have hsum_f :
            (∑ a, G.f a b1 c1 * adMat G d a1 a) * R a' a1 * R b' b1 * R c' c1 +
            (∑ b, G.f a1 b c1 * adMat G d b1 b) * R a' a1 * R b' b1 * R c' c1 +
            (∑ c, G.f a1 b1 c * adMat G d c1 c) * R a' a1 * R b' b1 * R c' c1 =
            ((∑ a, G.f a b1 c1 * adMat G d a1 a) +
              (∑ b, G.f a1 b c1 * adMat G d b1 b) +
              (∑ c, G.f a1 b1 c * adMat G d c1 c)) * R a' a1 * R b' b1 * R c' c1 := by ring
        rw [hsum_f, jacobi_adFlow_coeff G d a1 b1 c1, zero_mul, zero_mul, zero_mul]
      rw [hmid, neg_zero]
    rw [hzero] at hsum
    exact hsum
  exact (is_const_of_deriv_eq_zero (fun s => (hderiv s).differentiableAt)
    (fun s => (hderiv s).deriv) t 0).trans hF0

/-- Intertwining form of structure-constant preservation:
`Σ_{b,c} f_{abc} R(t)_{b' b} R(t)_{c' c} = Σ_{a'} R(t)_{a' a} f_{a' b' c'}`. -/
theorem adFlow_comm_f {Nc : ℕ} (G : GaugeAlgebra Nc) (d : Fin Nc) (t : ℝ)
    (a b' c' : Fin Nc) :
    (∑ b : Fin Nc, ∑ c : Fin Nc, G.f a b c * adFlow G d t b' b * adFlow G d t c' c) =
      ∑ a' : Fin Nc, adFlow G d t a' a * G.f a' b' c' := by
  let R := adFlow G d t
  have horth : ∀ a1 : Fin Nc, ∑ a' : Fin Nc, R a' a * R a' a1 = if a = a1 then 1 else 0 := by
    intro a1
    have h := congrFun (congrFun (adFlow_transpose_mul G d t) a) a1
    simpa [R, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using h
  have hpres : ∀ a' : Fin Nc,
      (∑ a1 : Fin Nc, R a' a1 * (∑ b, ∑ c, G.f a1 b c * R b' b * R c' c)) = G.f a' b' c' := by
    intro a'
    calc (∑ a1 : Fin Nc, R a' a1 * (∑ b, ∑ c, G.f a1 b c * R b' b * R c' c))
        = ∑ a1 : Fin Nc, ∑ b : Fin Nc, ∑ c : Fin Nc,
            G.f a1 b c * R a' a1 * R b' b * R c' c := by
          refine Finset.sum_congr rfl fun a1 _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun c _ => by ring
      _ = G.f a' b' c' := adFlow_preserves_f G d t a' b' c'
  calc (∑ b : Fin Nc, ∑ c : Fin Nc, G.f a b c * R b' b * R c' c)
      = ∑ a1 : Fin Nc, (if a = a1 then (1 : ℝ) else 0) *
          (∑ b : Fin Nc, ∑ c : Fin Nc, G.f a1 b c * R b' b * R c' c) := by
          simp
    _ = ∑ a1 : Fin Nc, (∑ a' : Fin Nc, R a' a * R a' a1) *
          (∑ b : Fin Nc, ∑ c : Fin Nc, G.f a1 b c * R b' b * R c' c) := by
          refine Finset.sum_congr rfl fun a1 _ => by rw [horth a1]
    _ = ∑ a' : Fin Nc, R a' a *
          (∑ a1 : Fin Nc, R a' a1 * (∑ b, ∑ c, G.f a1 b c * R b' b * R c' c)) := by
          simp_rw [Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a' _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a1 _ => by rw [mul_assoc]
    _ = ∑ a' : Fin Nc, R a' a * G.f a' b' c' := by
          refine Finset.sum_congr rfl fun a' _ => by rw [hpres a']

/-! ## 3. Generic unitary–Friedrichs Stone commutation & `ymMomContModel` `SU(N)` symmetry -/

private theorem gammaPowIsometry_purePow_loc (Hs : IPSpace) (U : Hs.carrier →L[ℂ] Hs.carrier)
    (hU : ∀ x, ‖U x‖ = ‖x‖) :
    ∀ (n : ℕ) (f : Fin n → Hs.carrier),
      gammaPowIsometry Hs U hU n (purePow Hs n f) = purePow Hs n (fun i => U (f i))
  | 0, _ => rfl
  | n + 1, f => by
      rw [purePow_succ, gammaPowIsometry_tmul, gammaPowIsometry_purePow_loc Hs U hU n (Fin.tail f)]
      symm
      rw [purePow_succ]
      rfl

private theorem gammaPowIsometry_comp' (Hs : IPSpace)
    (U V : Hs.carrier →L[ℂ] Hs.carrier)
    (hU : ∀ x, ‖U x‖ = ‖x‖) (hV : ∀ x, ‖V x‖ = ‖x‖)
    (hUV : ∀ x, ‖(U.comp V) x‖ = ‖x‖) (n : ℕ) (y : (Hs.pow n).carrier) :
    gammaPowIsometry Hs (U.comp V) hUV n y =
      gammaPowIsometry Hs U hU n (gammaPowIsometry Hs V hV n y) := by
  have heq : (gammaPowIsometry Hs (U.comp V) hUV n).toLinearMap =
      (gammaPowIsometry Hs U hU n).toLinearMap.comp (gammaPowIsometry Hs V hV n).toLinearMap := by
    refine linearMap_ext_purePow Hs fun f => ?_
    change gammaPowIsometry Hs (U.comp V) hUV n (purePow Hs n f) =
      gammaPowIsometry Hs U hU n (gammaPowIsometry Hs V hV n (purePow Hs n f))
    rw [gammaPowIsometry_purePow_loc, gammaPowIsometry_purePow_loc, gammaPowIsometry_purePow_loc]
    rfl
  exact congrArg (fun L : (Hs.pow n).carrier →ₗ[ℂ] (Hs.pow n).carrier => L y) heq

/-- General composition law for `gammaBosonicCompleteCLM`. -/
theorem gammaBosonicCompleteCLM_comp' (Hs : IPSpace)
    (U V : Hs.carrier →L[ℂ] Hs.carrier)
    (hU : ∀ x, ‖U x‖ = ‖x‖) (hV : ∀ x, ‖V x‖ = ‖x‖)
    (hUV : ∀ x, ‖(U.comp V) x‖ = ‖x‖) :
    gammaBosonicCompleteCLM Hs (U.comp V) hUV =
      (gammaBosonicCompleteCLM Hs U hU).comp (gammaBosonicCompleteCLM Hs V hV) := by
  refine ContinuousLinearMap.ext fun x => lp.ext (funext fun n => Subtype.ext ?_)
  change gammaSectorCLM Hs (U.comp V) hUV n (x n : fockSector Hs n) =
    gammaSectorCLM Hs U hU n (gammaSectorCLM Hs V hV n (x n : fockSector Hs n))
  refine UniformSpace.Completion.induction_on (x n : fockSector Hs n)
    (isClosed_eq (gammaSectorCLM Hs _ _ n).continuous
      ((gammaSectorCLM Hs U hU n).continuous.comp (gammaSectorCLM Hs V hV n).continuous))
    fun y => ?_
  change gammaSectorCLM Hs (U.comp V) hUV n (sectorEmb Hs n y) =
    gammaSectorCLM Hs U hU n (gammaSectorCLM Hs V hV n (sectorEmb Hs n y))
  rw [gammaSectorCLM_coe, gammaSectorCLM_coe, gammaSectorCLM_coe,
    gammaPowIsometry_comp' Hs U V hU hV hUV n y]

private theorem gammaBosonicCompleteCLM_congr {Hs : IPSpace}
    {U₁ U₂ : Hs.carrier →L[ℂ] Hs.carrier}
    {h₁ : ∀ x, ‖U₁ x‖ = ‖x‖} {h₂ : ∀ x, ‖U₂ x‖ = ‖x‖} (h : U₁ = U₂) :
    gammaBosonicCompleteCLM Hs U₁ h₁ = gammaBosonicCompleteCLM Hs U₂ h₂ := by
  subst h
  rfl

/-- Build a linear isometry equivalence on `hbosonicFock Hs` from `U : Hs.carrier ≃ₗᵢ[ℂ] Hs.carrier`. -/
def gammaBosonicEquiv (Hs : IPSpace) (U : Hs.carrier ≃ₗᵢ[ℂ] Hs.carrier) :
    hbosonicFock Hs ≃ₗᵢ[ℂ] hbosonicFock Hs :=
  let gU := gammaBosonicCompleteCLM Hs U.toLinearIsometry.toContinuousLinearMap U.norm_map
  let gV := gammaBosonicCompleteCLM Hs U.symm.toLinearIsometry.toContinuousLinearMap U.symm.norm_map
  have hUV : U.toLinearIsometry.toContinuousLinearMap.comp
      U.symm.toLinearIsometry.toContinuousLinearMap = 1 :=
    ContinuousLinearMap.ext fun x => U.apply_symm_apply x
  have hVU : U.symm.toLinearIsometry.toContinuousLinearMap.comp
      U.toLinearIsometry.toContinuousLinearMap = 1 :=
    ContinuousLinearMap.ext fun x => U.symm_apply_apply x
  { toLinearEquiv :=
      { toFun := gU
        invFun := gV
        left_inv := fun x => by
          have hc := gammaBosonicCompleteCLM_comp' Hs
            U.symm.toLinearIsometry.toContinuousLinearMap
            U.toLinearIsometry.toContinuousLinearMap
            U.symm.norm_map U.norm_map (fun y => by simp [hVU])
          change (gV.comp gU) x = x
          rw [← hc, gammaBosonicCompleteCLM_congr (h₂ := fun y => by simp) hVU,
            gammaBosonicCompleteCLM_one Hs]
          rfl
        right_inv := fun x => by
          have hc := gammaBosonicCompleteCLM_comp' Hs
            U.toLinearIsometry.toContinuousLinearMap
            U.symm.toLinearIsometry.toContinuousLinearMap
            U.norm_map U.symm.norm_map (fun y => by simp [hUV])
          change (gU.comp gV) x = x
          rw [← hc, gammaBosonicCompleteCLM_congr (h₂ := fun y => by simp) hUV,
            gammaBosonicCompleteCLM_one Hs]
          rfl
        map_add' := gU.map_add
        map_smul' := gU.map_smul }
    norm_map' := fun x => by
      refine le_antisymm ?_ ?_
      · exact gU.le_opNorm x |>.trans (mul_le_of_le_one_left (norm_nonneg x)
          (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y => by
            rw [one_mul]
            refine lp.norm_le_of_tsum_le (by norm_num) (norm_nonneg y) ?_
            have hy := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) y
            rw [hy]
            exact le_of_eq (tsum_congr fun n => by
              change ‖gammaBosonicSectorCLM Hs _ _ n (y n)‖ ^ (2 : ℝ≥0∞).toReal =
                ‖y n‖ ^ (2 : ℝ≥0∞).toReal
              rw [norm_gammaBosonicSectorCLM])))
      · refine lp.norm_le_of_tsum_le (by norm_num) (norm_nonneg _) ?_
        have hLHS := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) (gU x)
        change ∑' n : ℕ, ‖x n‖ ^ (2 : ℝ≥0∞).toReal ≤ ‖gU x‖ ^ (2 : ℝ≥0∞).toReal
        rw [hLHS]
        exact le_of_eq (tsum_congr fun n => by
          change ‖x n‖ ^ (2 : ℝ≥0∞).toReal =
            ‖gammaBosonicSectorCLM Hs _ _ n (x n)‖ ^ (2 : ℝ≥0∞).toReal
          rw [norm_gammaBosonicSectorCLM]) }

private theorem clExt_selfAdjointExtension_of_esa {Hs : IPSpace} [CompleteSpace Hs.carrier]
    (P : PosSymOp Hs.carrier)
    (hdense : Dense (P.dom : Set Hs.carrier))
    (hesa : EssentiallySelfAdjointOn P.dom P.op) :
    IsSelfAdjointExtension P.op (clExt P.op hdense P.sym) :=
  ⟨fun v => ⟨coe_mem_clDom _ v, clExt_extends _ _ _ v⟩,
    clExt_symmetricOn _ _ _,
    clExt_selfAdjointCriterion _ _ _ hesa⟩

set_option maxHeartbeats 1500000 in
-- Conjugated Stone-flow uniqueness through `clExt` needs extra heartbeats.
/-- **Generic unitary–Friedrichs Stone-flow commutation**:
If `P : PosSymOp Hs.carrier` is essentially self-adjoint on `P.dom`
and a unitary `U` preserves `P.dom` and commutes with `P.op` there, then `U` commutes
unconditionally with `(friedrichsUSA P hdense).stoneU s`, and `Γ(U)` commutes unconditionally
with `(hbosonicFriedrichsUSA P hdense).stoneU s`. -/
theorem unitary_comm_friedrichsStoneFlow_of_core {Hs : IPSpace} [CompleteSpace Hs.carrier]
    (P : PosSymOp Hs.carrier)
    (hdense : Dense (P.dom : Set Hs.carrier))
    (hesa : EssentiallySelfAdjointOn P.dom P.op)
    (U : Hs.carrier ≃ₗᵢ[ℂ] Hs.carrier)
    (hU_core : ∀ v : P.dom, U (v : Hs.carrier) ∈ P.dom)
    (hU_symm_core : ∀ v : P.dom, U.symm (v : Hs.carrier) ∈ P.dom)
    (hU_comm : ∀ v : P.dom, U (P.op v) = P.op ⟨U (v : Hs.carrier), hU_core v⟩) :
    (∀ s : ℝ,
      U.toLinearIsometry.toContinuousLinearMap.comp ((friedrichsUSA P hdense).stoneU s) =
        ((friedrichsUSA P hdense).stoneU s).comp U.toLinearIsometry.toContinuousLinearMap) ∧
    (∀ s : ℝ,
      (gammaBosonicEquiv Hs U).toLinearIsometry.toContinuousLinearMap.comp
          ((hbosonicFriedrichsUSA P hdense).stoneU s) =
        ((hbosonicFriedrichsUSA P hdense).stoneU s).comp
          (gammaBosonicEquiv Hs U).toLinearIsometry.toContinuousLinearMap) := by
  let Uc := U.toLinearIsometry.toContinuousLinearMap
  let Ucinv := U.symm.toLinearIsometry.toContinuousLinearMap
  let T := friedrichsUSA P hdense
  have hext₁ : IsSelfAdjointExtension P.op T.op := by
    simpa [T, friedrichsUSA, friedrichsUSA_op] using
      isSelfAdjointExtension_of_positive (friedrichsOp_isPositiveSelfAdjointExtension P hdense)
  have hext_cl : IsSelfAdjointExtension P.op (clExt P.op hdense P.sym) :=
    clExt_selfAdjointExtension_of_esa P hdense hesa
  have hmem_cl : ∀ {x : Hs.carrier}, x ∈ clDom P.op → Uc x ∈ clDom P.op :=
    fun hx => mem_clDom_of_bounded_intertwines P.op P.op Uc hU_core (fun v => hU_comm v) hx
  have hclExt_intertwine : ∀ x : clDom P.op,
      clExt P.op hdense P.sym ⟨Uc (x : Hs.carrier), hmem_cl x.2⟩ = Uc (clExt P.op hdense P.sym x) :=
    fun x => clExt_comp_of_bounded_intertwines P.op P.op hdense P.sym P.sym Uc hU_core
      (fun v => hU_comm v) x
  let W : ℝ → Hs.carrier →L[ℂ] Hs.carrier := fun s => Uc.comp ((T.stoneU s).comp Ucinv)
  have hUUinv : Uc.comp Ucinv = 1 := ContinuousLinearMap.ext fun x => U.apply_symm_apply x
  have hUinvU : Ucinv.comp Uc = 1 := ContinuousLinearMap.ext fun x => U.symm_apply_apply x
  have hW_eq : ∀ s : ℝ, W s = T.stoneU s := by
    refine eq_stoneU_of_dense_core (T := T) (D := P.dom) hdense ?_ ?_
    · change Uc * (T.stoneU 0 * Ucinv) = 1
      rw [T.stoneU_zero, one_mul]
      exact hUUinv
    · intro x s
      let Ux : P.dom := ⟨Ucinv (x : Hs.carrier), hU_symm_core x⟩
      have hUx_coe : (Ux : Hs.carrier) = Ucinv (x : Hs.carrier) := rfl
      obtain ⟨hUx_dom, _⟩ := hext₁.1 Ux
      have hflow := isStoneFlow_stoneU T
      obtain ⟨h_ut, hder⟩ := hflow.2.2.2 (Ux : Hs.carrier) hUx_dom s
      obtain ⟨hdom_eq, hval_eq⟩ := isSelfAdjointExtension_unique_of_esa hesa hext₁ hext_cl
      have hut_cl : T.stoneU s (Ux : Hs.carrier) ∈ clDom P.op := hdom_eq ▸ h_ut
      have hW_val : W s (x : Hs.carrier) = Uc (T.stoneU s (Ux : Hs.carrier)) := by
        simp only [W, ContinuousLinearMap.comp_apply, hUx_coe]
      have hW_cl : Uc (T.stoneU s (Ux : Hs.carrier)) ∈ clDom P.op := hmem_cl hut_cl
      have hW_dom : W s (x : Hs.carrier) ∈ T.domain := by
        rw [hdom_eq, hW_val]
        exact hW_cl
      have hval_ut : T.op ⟨T.stoneU s (Ux : Hs.carrier), h_ut⟩ =
          clExt P.op hdense P.sym ⟨T.stoneU s (Ux : Hs.carrier), hut_cl⟩ :=
        hval_eq _ h_ut hut_cl
      have hval_W : T.op ⟨W s (x : Hs.carrier), hW_dom⟩ =
          clExt P.op hdense P.sym ⟨Uc (T.stoneU s (Ux : Hs.carrier)), hW_cl⟩ := by
        have hmem : W s (x : Hs.carrier) ∈ clDom P.op := by rw [hW_val]; exact hW_cl
        have := hval_eq (W s (x : Hs.carrier)) hW_dom hmem
        simpa [hW_val] using this
      have hop_Uc : Uc ((-Complex.I) • T.op ⟨T.stoneU s (Ux : Hs.carrier), h_ut⟩) =
          (-Complex.I) • T.op ⟨W s (x : Hs.carrier), hW_dom⟩ := by
        rw [map_smul, hval_ut, hval_W]
        exact congrArg ((-Complex.I) • ·) (hclExt_intertwine ⟨_, hut_cl⟩).symm
      have hW_der : HasDerivAt (fun r : ℝ => W r (x : Hs.carrier))
          ((-Complex.I) • T.op ⟨W s (x : Hs.carrier), hW_dom⟩) s := by
        have h1 : HasDerivAt (fun r : ℝ => Uc (T.stoneU r (Ux : Hs.carrier)))
            (Uc ((-Complex.I) • T.op ⟨T.stoneU s (Ux : Hs.carrier), h_ut⟩)) s :=
          (Uc.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s hder
        rw [hop_Uc] at h1
        simpa only [W, ContinuousLinearMap.comp_apply, hUx_coe] using h1
      exact ⟨hW_dom, hW_der⟩
  have hinner : ∀ s : ℝ, Uc.comp (T.stoneU s) = (T.stoneU s).comp Uc := by
    intro s
    calc Uc.comp (T.stoneU s)
        = (Uc.comp (T.stoneU s)).comp (Ucinv.comp Uc) := by
            rw [hUinvU]
            exact ContinuousLinearMap.ext fun y => rfl
      _ = (W s).comp Uc := by simp only [W, ContinuousLinearMap.comp_assoc]
      _ = (T.stoneU s).comp Uc := by rw [hW_eq s]
  refine ⟨hinner, fun s => ?_⟩
  let gU := (gammaBosonicEquiv Hs U).toLinearIsometry.toContinuousLinearMap
  have hgU_eq : gU = gammaBosonicCompleteCLM Hs Uc U.norm_map := rfl
  change gU.comp ((hbosonicFriedrichsUSA P hdense).stoneU s) =
    ((hbosonicFriedrichsUSA P hdense).stoneU s).comp gU
  rw [hgU_eq, ← gammaBosonic_stoneU_eq_friedrichs_stoneU P hdense s]
  have hn1 : ∀ y : Hs.carrier, ‖(Uc.comp (T.stoneU s)) y‖ = ‖y‖ := fun y => by
    simp only [Uc, ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
      LinearIsometryEquiv.coe_toLinearIsometry, U.norm_map, T.norm_stoneU_apply]
  have hn2 : ∀ y : Hs.carrier, ‖((T.stoneU s).comp Uc) y‖ = ‖y‖ := fun y => by
    simp only [Uc, ContinuousLinearMap.comp_apply, T.norm_stoneU_apply,
      LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
      U.norm_map]
  rw [← gammaBosonicCompleteCLM_comp' Hs Uc (T.stoneU s) U.norm_map
        (T.norm_stoneU_apply s) hn1,
      ← gammaBosonicCompleteCLM_comp' Hs (T.stoneU s) Uc (T.norm_stoneU_apply s)
        U.norm_map hn2]
  exact gammaBosonicCompleteCLM_congr (hinner s)

/-- Generic adjoint cancellation for sums of squares of `Module.End ℂ V`. -/
theorem sum_sq_comm_of_adjoint_end {ι V : Type*} [Fintype ι] [AddCommGroup V] [Module ℂ V]
    (T : ι → Module.End ℂ V) (D : Module.End ℂ V) (C : ι → ι → ℂ)
    (hanti : ∀ i b, C b i = -C i b)
    (h : ∀ i, T i * D = D * T i + ∑ b, C b i • T b) :
    (∑ i, T i * T i) * D = D * (∑ i, T i * T i) := by
  have hstep : ∀ i, T i * T i * D =
      D * (T i * T i) + ∑ b, C b i • (T i * T b + T b * T i) := by
    intro i
    have hTD := h i
    calc T i * T i * D = T i * (D * T i) + ∑ b, C b i • (T i * T b) := by
          rw [mul_assoc, hTD, mul_add, Finset.mul_sum]
          congr 1; exact Finset.sum_congr rfl fun b _ => by rw [mul_smul_comm]
      _ = (D * T i) * T i + (∑ b, C b i • T b) * T i + ∑ b, C b i • (T i * T b) := by
          rw [← mul_assoc, hTD, add_mul]
      _ = D * (T i * T i) + (∑ b, C b i • (T b * T i)) + ∑ b, C b i • (T i * T b) := by
          rw [← mul_assoc, Finset.sum_mul]; simp only [smul_mul_assoc]
      _ = D * (T i * T i) + ∑ b, C b i • (T i * T b + T b * T i) := by
          rw [add_assoc, ← Finset.sum_add_distrib]
          congr 1; exact Finset.sum_congr rfl fun b _ => by rw [smul_add]; abel
  set S := ∑ i, ∑ b, C b i • (T i * T b + T b * T i) with hSdef
  have hsym : ∀ i b, C b i • (T i * T b + T b * T i) =
      -(C i b • (T b * T i + T i * T b)) := by
    intro i b
    have hAB : T b * T i + T i * T b = T i * T b + T b * T i := by abel
    conv_lhs => rw [hanti i b]
    conv_rhs => rw [hAB]
    rw [neg_smul]
  have hS : S = -S := by
    calc S = ∑ i, ∑ b, -(C i b • (T b * T i + T i * T b)) :=
          Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun b _ => hsym i b
      _ = -(∑ i, ∑ b, C i b • (T b * T i + T i * T b)) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_; rw [← Finset.sum_neg_distrib]
      _ = -(∑ b, ∑ i, C i b • (T b * T i + T i * T b)) := by rw [Finset.sum_comm]
      _ = -S := rfl
  have hzero : S = 0 := by
    have h2 : (2 : ℂ) • S = 0 := by rw [two_smul]; nth_rewrite 1 [hS]; exact neg_add_cancel S
    exact (smul_eq_zero.mp h2).resolve_left (by norm_num)
  have hsum : (∑ i, T i * T i * D) = (∑ i, D * (T i * T i)) + S := by
    rw [show (∑ i, T i * T i * D) =
        ∑ i, (D * (T i * T i) + ∑ b, C b i • (T i * T b + T b * T i)) from
      Finset.sum_congr rfl fun i _ => hstep i, Finset.sum_add_distrib, hSdef]
  rw [Finset.sum_mul, Finset.mul_sum, hsum, hzero, add_zero]

/-! ### `ymMomContModel` global `SU(N)` Gauss–BRST algebra & unitary flow -/

abbrev YmMomContPoly (Nc : ℕ) : Type := MvPolynomial (Fin (3 + 3 * Nc)) ℂ

abbrev YmMomContState (Nc : ℕ) : Type := TensorProduct ℂ (YmMomContPoly Nc) (GhostSpace Nc)

def mcBos {Nc : ℕ} (T : Module.End ℂ (YmMomContPoly Nc)) : Module.End ℂ (YmMomContState Nc) :=
  LinearMap.rTensor (GhostSpace Nc) T

def mcGh {Nc : ℕ} (T : Module.End ℂ (GhostSpace Nc)) : Module.End ℂ (YmMomContState Nc) :=
  LinearMap.lTensor (YmMomContPoly Nc) T

private theorem mcBos_mul {Nc : ℕ} (S T : Module.End ℂ (YmMomContPoly Nc)) :
    mcBos (S * T) = mcBos S * mcBos T := by
  simp [mcBos, Module.End.mul_eq_comp, LinearMap.rTensor_comp]

private theorem mcBos_sub {Nc : ℕ} (S T : Module.End ℂ (YmMomContPoly Nc)) :
    mcBos (S - T) = mcBos S - mcBos T := by simp [mcBos]

private theorem mcBos_sum {Nc n : ℕ} (T : Fin n → Module.End ℂ (YmMomContPoly Nc)) :
    mcBos (∑ e, T e) = ∑ e, mcBos (T e) := by
  classical
  induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
  | empty => simp [mcBos]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha,
        show mcBos (T a + ∑ e ∈ s, T e) = mcBos (T a) + mcBos (∑ e ∈ s, T e) from by simp [mcBos],
        ih]

private theorem mcBos_smul {Nc : ℕ} (c : ℂ) (T : Module.End ℂ (YmMomContPoly Nc)) :
    mcBos (c • T) = c • mcBos T := by
  refine LinearMap.ext fun x => ?_
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp [mcBos, TensorProduct.smul_tmul']
  | add x y hx hy => simp [hx, hy]

private theorem mcBos_rsmul {Nc : ℕ} (r : ℝ) (T : Module.End ℂ (YmMomContPoly Nc)) :
    mcBos (r • T) = r • mcBos T := by
  have h1 : (r : ℝ) • T = ((r : ℂ)) • T := by ext p; simp [Complex.real_smul]
  have h2 : ((r : ℂ)) • mcBos T = (r : ℝ) • mcBos T := by ext x; simp
  rw [h1, mcBos_smul, h2]

private theorem mcBos_mcGh_comm {Nc : ℕ} (S : Module.End ℂ (YmMomContPoly Nc))
    (T : Module.End ℂ (GhostSpace Nc)) : mcBos S * mcGh T = mcGh T * mcBos S := by
  simp [mcBos, mcGh, Module.End.mul_eq_comp, LinearMap.lTensor_comp_rTensor,
    LinearMap.rTensor_comp_lTensor]

def ymMomContChi {Nc : ℕ} (a : Fin Nc) : Module.End ℂ (YmMomContState Nc) := mcGh (ghostCreN a)
def ymMomContBeta {Nc : ℕ} (a : Fin Nc) : Module.End ℂ (YmMomContState Nc) := mcGh (ghostAnnN a)

theorem ymMomContGhostCar (Nc : ℕ) :
    GhostCAR (ymMomContChi (Nc := Nc)) (ymMomContBeta (Nc := Nc)) := by
  constructor
  · intro a b
    rw [ymMomContChi, ymMomContChi]
    have hm : ∀ S T : Module.End ℂ (GhostSpace Nc), mcGh (S * T) = mcGh S * mcGh T :=
      fun S T => by simp [mcGh, Module.End.mul_eq_comp, LinearMap.lTensor_comp]
    have ha : ∀ S T : Module.End ℂ (GhostSpace Nc), mcGh (S + T) = mcGh S + mcGh T :=
      fun S T => by simp [mcGh]
    rw [← hm, ← hm, ← ha, (ghostN_car (N := Nc)).chichi a b]
    simp [mcGh]
  · intro a b
    rw [ymMomContBeta, ymMomContBeta]
    have hm : ∀ S T : Module.End ℂ (GhostSpace Nc), mcGh (S * T) = mcGh S * mcGh T :=
      fun S T => by simp [mcGh, Module.End.mul_eq_comp, LinearMap.lTensor_comp]
    have ha : ∀ S T : Module.End ℂ (GhostSpace Nc), mcGh (S + T) = mcGh S + mcGh T :=
      fun S T => by simp [mcGh]
    rw [← hm, ← hm, ← ha, (ghostN_car (N := Nc)).betabeta a b]
    simp [mcGh]
  · intro a b
    rw [ymMomContBeta, ymMomContChi]
    have hm : ∀ S T : Module.End ℂ (GhostSpace Nc), mcGh (S * T) = mcGh S * mcGh T :=
      fun S T => by simp [mcGh, Module.End.mul_eq_comp, LinearMap.lTensor_comp]
    have ha : ∀ S T : Module.End ℂ (GhostSpace Nc), mcGh (S + T) = mcGh S + mcGh T :=
      fun S T => by simp [mcGh]
    rw [← hm, ← hm, ← ha, (ghostN_car (N := Nc)).betachi a b]
    by_cases h : a = b
    · subst h; simp [mcGh, Module.End.one_eq_id, LinearMap.lTensor_id]
    · simp [h, mcGh]

/-- Vector field of the global `SU(N)` colour rotation `𝒢_d` on `YmMomContPoly Nc`. -/
def ymMomContGaussVec {Nc : ℕ} (G : GaugeAlgebra Nc) (d : Fin Nc)
    (m : Fin (3 + 3 * Nc)) : YmMomContPoly Nc :=
  match finSumFinEquiv.symm m with
  | Sum.inl _ => 0
  | Sum.inr q =>
      ∑ g : Fin Nc, ((G.f (finProdFinEquiv.symm q).2 g d : ℝ) : ℂ) •
        X (aCoord Nc (finProdFinEquiv.symm q).1 g)

@[simp] theorem ymMomContGaussVec_k {Nc : ℕ} (G : GaugeAlgebra Nc) (d : Fin Nc) (i : Fin 3) :
    ymMomContGaussVec G d (kCoord Nc i) = 0 := by
  simp [ymMomContGaussVec, kCoord]

@[simp] theorem ymMomContGaussVec_a {Nc : ℕ} (G : GaugeAlgebra Nc) (d : Fin Nc)
    (j : Fin 3) (b : Fin Nc) :
    ymMomContGaussVec G d (aCoord Nc j b) =
      ∑ g : Fin Nc, ((G.f b g d : ℝ) : ℂ) • X (aCoord Nc j g) := by
  simp [ymMomContGaussVec, aCoord]

/-- Global `SU(N)` Gauss-rotation derivation `𝒢_d` on `YmMomContPoly Nc`. -/
def ymMomContGaussDer {Nc : ℕ} (G : GaugeAlgebra Nc) (d : Fin Nc) :
    Derivation ℂ (YmMomContPoly Nc) (YmMomContPoly Nc) :=
  mkDerivation ℂ (ymMomContGaussVec G d)

def ymMomContGaussPoly {Nc : ℕ} (G : GaugeAlgebra Nc) (d : Fin Nc) :
    Module.End ℂ (YmMomContPoly Nc) :=
  (ymMomContGaussDer G d).toLinearMap

def ymMomContGauss {Nc : ℕ} (G : GaugeAlgebra Nc) (d : Fin Nc) :
    Module.End ℂ (YmMomContState Nc) :=
  mcBos (ymMomContGaussPoly G d)

@[simp] theorem ymMomContGaussDer_X {Nc : ℕ} (G : GaugeAlgebra Nc) (d : Fin Nc)
    (m : Fin (3 + 3 * Nc)) :
    ymMomContGaussDer G d (X m) = ymMomContGaussVec G d m :=
  mkDerivation_X ℂ _ m

private theorem ymMomContGaussDer_apply {Nc : ℕ} (G : GaugeAlgebra Nc) (d : Fin Nc)
    (p : YmMomContPoly Nc) :
    ymMomContGaussDer G d p = ∑ m : Fin (3 + 3 * Nc), ymMomContGaussVec G d m * pderiv m p := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a =>
      rw [show (C a : YmMomContPoly Nc) = algebraMap ℂ _ a from rfl, Derivation.map_algebraMap]
      simp
  | add p q hp hq =>
      rw [map_add, hp, hq, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun m _ => by rw [map_add, mul_add]
  | mul_X p m hp =>
      rw [Derivation.leibniz, hp, ymMomContGaussDer_X]
      have hstep : ∀ n : Fin (3 + 3 * Nc), ymMomContGaussVec G d n * pderiv n (p * X m) =
          ymMomContGaussVec G d n * pderiv n p * X m +
            if n = m then ymMomContGaussVec G d n * p else 0 := by
        intro n
        rw [Derivation.leibniz, MvPolynomial.pderiv_X]
        by_cases h : n = m <;> simp [h, Pi.single_apply, smul_eq_mul] <;> ring
      rw [Finset.sum_congr rfl fun n _ => hstep n, Finset.sum_add_distrib, ← Finset.sum_mul,
        Finset.sum_ite_eq']
      simp only [Finset.mem_univ, ↓reduceIte, smul_eq_mul]
      ring

/-- Bracket closure of the global `SU(N)` colour generators:
`[𝒢_c, 𝒢_e] = Σ_h f_{ceh} 𝒢_h` on `YmMomContPoly Nc`. -/
theorem ymMomContGaussDer_bracket {Nc : ℕ} (G : GaugeAlgebra Nc) (c e : Fin Nc)
    (p : YmMomContPoly Nc) :
    ymMomContGaussDer G c (ymMomContGaussDer G e p) -
        ymMomContGaussDer G e (ymMomContGaussDer G c p) =
      ∑ h : Fin Nc, ((G.f c e h : ℝ) : ℂ) • ymMomContGaussDer G h p := by
  induction p using MvPolynomial.induction_on with
  | C a =>
      have h0 : ∀ d : Fin Nc, ymMomContGaussDer G d (C a) = 0 := fun d => by
        rw [show (C a : YmMomContPoly Nc) = algebraMap ℂ _ a from rfl, Derivation.map_algebraMap]
      simp [h0]
  | add p q hp hq =>
      rw [map_add, map_add, map_add, map_add,
        show (∑ h : Fin Nc, ((G.f c e h : ℝ) : ℂ) • ymMomContGaussDer G h (p + q)) =
          (∑ h : Fin Nc, ((G.f c e h : ℝ) : ℂ) • ymMomContGaussDer G h p) +
          (∑ h : Fin Nc, ((G.f c e h : ℝ) : ℂ) • ymMomContGaussDer G h q) by
            simp_rw [map_add, smul_add, Finset.sum_add_distrib],
        ← hp, ← hq]
      abel
  | mul_X p m hp =>
      have hD : ∀ (D E : Derivation ℂ (YmMomContPoly Nc) (YmMomContPoly Nc)),
          D (E (p * X m)) - E (D (p * X m)) =
            (D (E p) - E (D p)) * X m + p * (D (E (X m)) - E (D (X m))) := by
        intro D E
        simp only [Derivation.leibniz, map_add, smul_eq_mul]
        ring
      rw [hD (ymMomContGaussDer G c) (ymMomContGaussDer G e), hp]
      have hX : ymMomContGaussDer G c (ymMomContGaussDer G e (X m)) -
          ymMomContGaussDer G e (ymMomContGaussDer G c (X m)) =
          ∑ h : Fin Nc, ((G.f c e h : ℝ) : ℂ) • ymMomContGaussDer G h (X m) := by
        rcases hsym : finSumFinEquiv.symm m with i | q
        · have hm : m = kCoord Nc i := by
            apply finSumFinEquiv.symm.injective
            simp [kCoord, hsym]
          subst hm
          simp
        · have hm : m = aCoord Nc (finProdFinEquiv.symm q).1 (finProdFinEquiv.symm q).2 := by
            apply finSumFinEquiv.symm.injective
            rw [aCoord, finSumFinEquiv.symm_apply_apply, Prod.mk.eta,
              Equiv.apply_symm_apply, hsym]
          rw [hm]
          set j := (finProdFinEquiv.symm q).1
          set a := (finProdFinEquiv.symm q).2
          have expand : ∀ d1 d2 : Fin Nc,
              ymMomContGaussDer G d1 (ymMomContGaussDer G d2 (X (aCoord Nc j a))) =
                ∑ g : Fin Nc, ((∑ b : Fin Nc, G.f a b d2 * G.f b g d1 : ℝ) : ℂ) •
                  X (aCoord Nc j g) := by
            intro d1 d2
            rw [ymMomContGaussDer_X, ymMomContGaussVec_a, map_sum]
            have hm1 : ∀ b : Fin Nc, ymMomContGaussDer G d1
                (((G.f a b d2 : ℝ) : ℂ) • X (aCoord Nc j b)) =
                ∑ g : Fin Nc, (((G.f a b d2 : ℝ) : ℂ) * ((G.f b g d1 : ℝ) : ℂ)) •
                  X (aCoord Nc j g) := by
              intro b
              rw [Derivation.map_smul, ymMomContGaussDer_X, ymMomContGaussVec_a, Finset.smul_sum]
              refine Finset.sum_congr rfl fun g _ => ?_
              rw [smul_smul]
            rw [Finset.sum_congr rfl fun b _ => hm1 b, Finset.sum_comm]
            refine Finset.sum_congr rfl fun g _ => ?_
            rw [← Finset.sum_smul]
            exact congrArg (fun c : ℂ => c • X (aCoord Nc j g)) (by push_cast; rfl)
          rw [expand c e, expand e c, ← Finset.sum_sub_distrib]
          have hR : (∑ h : Fin Nc, ((G.f c e h : ℝ) : ℂ) •
              ymMomContGaussDer G h (X (aCoord Nc j a))) =
              ∑ g : Fin Nc, ((∑ h : Fin Nc, G.f c e h * G.f a g h : ℝ) : ℂ) •
                (X (aCoord Nc j g) : YmMomContPoly Nc) := by
            have hr1 : ∀ h : Fin Nc, ((G.f c e h : ℝ) : ℂ) •
                ymMomContGaussDer G h (X (aCoord Nc j a)) =
                ∑ g : Fin Nc, (((G.f c e h : ℝ) : ℂ) * ((G.f a g h : ℝ) : ℂ)) •
                  (X (aCoord Nc j g) : YmMomContPoly Nc) := by
              intro h
              rw [ymMomContGaussDer_X, ymMomContGaussVec_a, Finset.smul_sum]
              refine Finset.sum_congr rfl fun g _ => ?_; rw [smul_smul]
            rw [Finset.sum_congr rfl fun h _ => hr1 h, Finset.sum_comm]
            refine Finset.sum_congr rfl fun g _ => ?_
            rw [← Finset.sum_smul]
            exact congrArg (fun c : ℂ => c • (X (aCoord Nc j g) : YmMomContPoly Nc))
              (by push_cast; rfl)
          have hgoal : (∑ g : Fin Nc,
              (((∑ b : Fin Nc, G.f a b e * G.f b g c : ℝ) : ℂ) -
                ((∑ b : Fin Nc, G.f a b c * G.f b g e : ℝ) : ℂ)) •
                (X (aCoord Nc j g) : YmMomContPoly Nc)) =
              ∑ g : Fin Nc, (((∑ h : Fin Nc, G.f c e h * G.f a g h : ℝ) : ℂ)) •
                (X (aCoord Nc j g) : YmMomContPoly Nc) := by
            refine Finset.sum_congr rfl fun g _ => ?_
            rw [← Complex.ofReal_sub, gauss_field_identity G a c e g]
          have hLsub : (∑ g : Fin Nc,
                (((∑ b : Fin Nc, G.f a b e * G.f b g c : ℝ) : ℂ) •
                  (X (aCoord Nc j g) : YmMomContPoly Nc) -
                ((∑ b : Fin Nc, G.f a b c * G.f b g e : ℝ) : ℂ) •
                  (X (aCoord Nc j g) : YmMomContPoly Nc))) =
              ∑ h : Fin Nc, ((G.f c e h : ℝ) : ℂ) • ymMomContGaussDer G h (X (aCoord Nc j a)) := by
            refine (Finset.sum_congr rfl fun g _ => (sub_smul _ _ _).symm).trans ?_
            exact hgoal.trans hR.symm
          exact hLsub
      rw [hX, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun h _ => ?_
      rw [Derivation.leibniz, smul_add, smul_mul_assoc, mul_smul_comm]
      simp [smul_eq_mul, add_comm, mul_comm]

theorem ymMomContGauss_bracket {Nc : ℕ} (G : GaugeAlgebra Nc) (c e : Fin Nc) :
    ymMomContGauss G c * ymMomContGauss G e - ymMomContGauss G e * ymMomContGauss G c =
      ∑ h : Fin Nc, G.f c e h • ymMomContGauss G h := by
  have hp : ymMomContGaussPoly G c * ymMomContGaussPoly G e -
      ymMomContGaussPoly G e * ymMomContGaussPoly G c =
      ∑ h : Fin Nc, G.f c e h • ymMomContGaussPoly G h := by
    refine LinearMap.ext fun q => ?_
    simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.sum_apply, LinearMap.smul_apply]
    change ymMomContGaussDer G c (ymMomContGaussDer G e q) -
        ymMomContGaussDer G e (ymMomContGaussDer G c q) =
      ∑ h : Fin Nc, G.f c e h • ymMomContGaussDer G h q
    rw [ymMomContGaussDer_bracket G c e q]
    refine Finset.sum_congr rfl fun h _ => ?_
    simp [Complex.real_smul]
  rw [ymMomContGauss, ymMomContGauss, ← mcBos_mul, ← mcBos_mul, ← mcBos_sub, hp, mcBos_sum]
  exact Finset.sum_congr rfl fun h _ => mcBos_rsmul (G.f c e h) (ymMomContGaussPoly G h)

/-- The BRST charge on `YmMomContState Nc`. -/
def ymMomContOmega {Nc : ℕ} (G : GaugeAlgebra Nc) : Module.End ℂ (YmMomContState Nc) :=
  Complex.I • brstCharge G.f (ymMomContGauss G) ymMomContChi ymMomContBeta

theorem ymMomContConstraintAlgebra {Nc : ℕ} (G : GaugeAlgebra Nc) :
    ConstraintAlgebra G.f (ymMomContGauss G) ymMomContChi ymMomContBeta where
  comm_chi := fun a b => mcBos_mcGh_comm (ymMomContGaussPoly G a) (ghostCreN b)
  comm_beta := fun a b => mcBos_mcGh_comm (ymMomContGaussPoly G a) (ghostAnnN b)
  bracket := ymMomContGauss_bracket G

/-- **Nilpotency `Ω² = 0`** of the BRST charge on `YmMomContState Nc` for arbitrary `SU(N)`. -/
theorem ymMomContOmega_nilpotent {Nc : ℕ} (G : GaugeAlgebra Nc) :
    ymMomContOmega G * ymMomContOmega G = 0 := by
  have h0 := brst_full_nilpotent (ymMomContGhostCar Nc) (ymMomContConstraintAlgebra G)
    G.antisymm G.jacobi
  rw [ymMomContOmega, smul_mul_assoc, mul_smul_comm, smul_smul, h0, smul_zero]

/-- The polynomial Hamiltonian of `ymMomContModel Nc g G.f`. -/
def ymMomContHamPoly {Nc : ℕ} (G : GaugeAlgebra Nc) (g : ℝ) : Module.End ℂ (YmMomContPoly Nc) :=
  ((1 / 2 : ℝ) : ℂ) •
    ((∑ p : Fin 3 × Fin Nc, momOp (aCoord Nc p.1 p.2) * momOp (aCoord Nc p.1 p.2)) +
      ((∑ p : Fin 3 × Fin Nc, mulOp (crossForm Nc p.1 p.2) * mulOp (crossForm Nc p.1 p.2)) +
        (∑ p : Fin 3 × Fin Nc,
          mulOp (commForm Nc g G.f p.1 p.2) * mulOp (commForm Nc g G.f p.1 p.2))))

theorem ymMomContModel_innerHam_pgLp {Nc : ℕ} (G : GaugeAlgebra Nc) (g : ℝ)
    (p : YmMomContPoly Nc) :
    (ymMomContModel Nc g G.f).innerHam ⟨pgLp p, pgLp_mem_core p⟩ =
      pgLp (ymMomContHamPoly G g p) := by
  rw [Model.innerHam_pgLp]
  congr 1
  simp only [ymMomContHamPoly, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.sum_apply,
    Module.End.mul_apply, mulOp_apply, ymMomContModel, Complex.real_smul]
  congr 1
  have hm : (∑ q : Fin (3 * Nc),
      momOp (aCoord Nc (finProdFinEquiv.symm q).1 (finProdFinEquiv.symm q).2)
        (momOp (aCoord Nc (finProdFinEquiv.symm q).1 (finProdFinEquiv.symm q).2) p)) =
      ∑ q : Fin 3 × Fin Nc, momOp (aCoord Nc q.1 q.2) (momOp (aCoord Nc q.1 q.2) p) :=
    (Equiv.sum_comp (finProdFinEquiv (m := 3) (n := Nc)).symm
      (fun q : Fin 3 × Fin Nc => momOp (aCoord Nc q.1 q.2) (momOp (aCoord Nc q.1 q.2) p)))
  have hf : (∑ r : Fin (3 * Nc + 3 * Nc),
      formOf Nc g G.f r * (formOf Nc g G.f r * p)) =
      (∑ q : Fin 3 × Fin Nc, crossForm Nc q.1 q.2 * (crossForm Nc q.1 q.2 * p)) +
      (∑ q : Fin 3 × Fin Nc, commForm Nc g G.f q.1 q.2 * (commForm Nc g G.f q.1 q.2 * p)) := by
    let Gsum : Fin (3 * Nc) ⊕ Fin (3 * Nc) → YmMomContPoly Nc := fun s =>
      match s with
      | Sum.inl q => crossForm Nc (finProdFinEquiv.symm q).1 (finProdFinEquiv.symm q).2 *
          (crossForm Nc (finProdFinEquiv.symm q).1 (finProdFinEquiv.symm q).2 * p)
      | Sum.inr q => commForm Nc g G.f (finProdFinEquiv.symm q).1 (finProdFinEquiv.symm q).2 *
          (commForm Nc g G.f (finProdFinEquiv.symm q).1 (finProdFinEquiv.symm q).2 * p)
    have hsplit : (∑ r : Fin (3 * Nc + 3 * Nc), formOf Nc g G.f r * (formOf Nc g G.f r * p)) =
        ∑ r : Fin (3 * Nc + 3 * Nc), Gsum (finSumFinEquiv.symm r) := by
      refine Finset.sum_congr rfl fun r _ => ?_
      simp only [Gsum, formOf]
      cases finSumFinEquiv.symm r <;> rfl
    rw [hsplit, Equiv.sum_comp (finSumFinEquiv (m := 3 * Nc) (n := 3 * Nc)).symm Gsum,
      Fintype.sum_sum_type]
    congr 1
    · exact Equiv.sum_comp (finProdFinEquiv (m := 3) (n := Nc)).symm
        (fun q : Fin 3 × Fin Nc => crossForm Nc q.1 q.2 * (crossForm Nc q.1 q.2 * p))
    · exact Equiv.sum_comp (finProdFinEquiv (m := 3) (n := Nc)).symm
        (fun q : Fin 3 × Fin Nc => commForm Nc g G.f q.1 q.2 * (commForm Nc g G.f q.1 q.2 * p))
  rw [hm, hf]

private theorem pderiv_ymMomContGaussVec_a {Nc : ℕ} (G : GaugeAlgebra Nc) (d : Fin Nc)
    (j0 : Fin 3) (a : Fin Nc) (m : Fin (3 + 3 * Nc)) :
    pderiv (aCoord Nc j0 a) (ymMomContGaussVec G d m) =
      if h : ∃ b : Fin Nc, aCoord Nc j0 b = m then
        C ((G.f h.choose a d : ℝ) : ℂ) else 0 := by
  rcases hsym : finSumFinEquiv.symm m with i | q
  · have hm : m = kCoord Nc i := finSumFinEquiv.symm.injective (by simp [kCoord, hsym])
    rw [hm, ymMomContGaussVec_k, map_zero]
    rw [dif_neg]
    rintro ⟨b, hb⟩
    unfold aCoord kCoord at hb
    exact Sum.inr_ne_inl (finSumFinEquiv.injective hb)
  · have hm : m = aCoord Nc (finProdFinEquiv.symm q).1 (finProdFinEquiv.symm q).2 := by
      apply finSumFinEquiv.symm.injective
      rw [aCoord, finSumFinEquiv.symm_apply_apply, Prod.mk.eta, Equiv.apply_symm_apply, hsym]
    rw [hm, ymMomContGaussVec_a, map_sum]
    set j1 := (finProdFinEquiv.symm q).1
    set b1 := (finProdFinEquiv.symm q).2
    have hterm : ∀ g : Fin Nc,
        pderiv (aCoord Nc j0 a) (((G.f b1 g d : ℝ) : ℂ) • X (aCoord Nc j1 g)) =
          if j1 = j0 ∧ g = a then C ((G.f b1 a d : ℝ) : ℂ) else 0 := by
      intro g
      rw [smul_eq_C_mul, pderiv_C_mul, pderiv_X]
      by_cases h : j1 = j0 ∧ g = a
      · rcases h with ⟨rfl, rfl⟩
        rw [Pi.single_eq_same, if_pos ⟨rfl, rfl⟩, mul_one]
      · rw [if_neg h]
        have hne : aCoord Nc j1 g ≠ aCoord Nc j0 a := by
          intro he
          unfold aCoord at he
          have he' := Prod.ext_iff.mp (finProdFinEquiv.injective (Sum.inr.inj (finSumFinEquiv.injective he)))
          exact h he'
        rw [Pi.single_eq_of_ne' (Ne.symm hne), mul_zero]
    rw [Finset.sum_congr rfl fun g _ => hterm g]
    by_cases hj : j1 = j0
    · have hex : ∃ b : Fin Nc, aCoord Nc j0 b = aCoord Nc j1 b1 := ⟨b1, by rw [hj]⟩
      rw [dif_pos hex]
      have hb_eq : hex.choose = b1 := by
        have heq := hex.choose_spec
        unfold aCoord at heq
        exact (Prod.ext_iff.mp (finProdFinEquiv.injective (Sum.inr.inj (finSumFinEquiv.injective heq)))).2
      rw [hb_eq, hj, Finset.sum_eq_single a]
      · simp
      · intro g _ hga; simp [hga]
      · intro ha; exact absurd (Finset.mem_univ a) ha
    · have hnex : ¬ ∃ b : Fin Nc, aCoord Nc j0 b = aCoord Nc j1 b1 := by
        rintro ⟨b, hb⟩
        unfold aCoord at hb
        exact hj (Prod.ext_iff.mp (finProdFinEquiv.injective (Sum.inr.inj (finSumFinEquiv.injective hb)))).1.symm
      rw [dif_neg hnex]
      refine Finset.sum_eq_zero fun g _ => ?_
      simp [hj]

private def mcRotCoeff {Nc : ℕ} (G : GaugeAlgebra Nc) (d : Fin Nc) :
    Fin 3 × Fin Nc → Fin 3 × Fin Nc → ℂ :=
  fun p q => if p.1 = q.1 then ((G.f p.2 q.2 d : ℝ) : ℂ) else 0

private theorem mcRotCoeff_anticomm {Nc : ℕ} (G : GaugeAlgebra Nc) (d : Fin Nc)
    (p q : Fin 3 × Fin Nc) : mcRotCoeff G d q p = -mcRotCoeff G d p q := by
  unfold mcRotCoeff
  by_cases h : p.1 = q.1
  · rw [if_pos h, if_pos h.symm, G.antisymm]; push_cast; ring
  · rw [if_neg h, if_neg (Ne.symm h)]; simp

private theorem momOp_comm_ymMomContGaussDer {Nc : ℕ} (G : GaugeAlgebra Nc) (d : Fin Nc)
    (p : Fin 3 × Fin Nc) :
    momOp (aCoord Nc p.1 p.2) * ymMomContGaussPoly G d =
      ymMomContGaussPoly G d * momOp (aCoord Nc p.1 p.2) +
        ∑ q : Fin 3 × Fin Nc, mcRotCoeff G d q p • momOp (aCoord Nc q.1 q.2) := by
  have hpderiv : (pderiv (aCoord Nc p.1 p.2)).toLinearMap * ymMomContGaussPoly G d =
      ymMomContGaussPoly G d * (pderiv (aCoord Nc p.1 p.2)).toLinearMap +
        ∑ b : Fin Nc, ((G.f b p.2 d : ℝ) : ℂ) • (pderiv (aCoord Nc p.1 b)).toLinearMap := by
    refine LinearMap.ext fun f => ?_
    simp only [Module.End.mul_apply, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply]
    change pderiv (aCoord Nc p.1 p.2) (ymMomContGaussDer G d f) =
      ymMomContGaussDer G d (pderiv (aCoord Nc p.1 p.2) f) +
        ∑ b : Fin Nc, ((G.f b p.2 d : ℝ) : ℂ) • pderiv (aCoord Nc p.1 b) f
    rw [ymMomContGaussDer_apply, map_sum]
    have hprod : ∀ m : Fin (3 + 3 * Nc),
        pderiv (aCoord Nc p.1 p.2) (ymMomContGaussVec G d m * pderiv m f) =
          ymMomContGaussVec G d m * pderiv m (pderiv (aCoord Nc p.1 p.2) f) +
            pderiv (aCoord Nc p.1 p.2) (ymMomContGaussVec G d m) * pderiv m f := by
      intro m
      rw [pderiv_mul, pderiv_pderiv (aCoord Nc p.1 p.2) m f]
      ring
    rw [Finset.sum_congr rfl fun m _ => hprod m, Finset.sum_add_distrib, ← ymMomContGaussDer_apply]
    congr 1
    have hvec : ∀ m : Fin (3 + 3 * Nc),
        pderiv (aCoord Nc p.1 p.2) (ymMomContGaussVec G d m) =
          ∑ b : Fin Nc, if aCoord Nc p.1 b = m then C ((G.f b p.2 d : ℝ) : ℂ) else 0 := by
      intro m
      rw [pderiv_ymMomContGaussVec_a]
      split_ifs with h
      · rw [Finset.sum_eq_single h.choose]
        · rw [if_pos h.choose_spec]
        · intro b _ hne
          rw [if_neg]
          intro he
          unfold aCoord at he
          have h1 := he.trans h.choose_spec.symm
          exact hne (Prod.ext_iff.mp (finProdFinEquiv.injective (Sum.inr.inj (finSumFinEquiv.injective h1)))).2
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      · rw [Finset.sum_eq_zero]
        intro b _
        rw [if_neg (fun he => h ⟨b, he⟩)]
    simp_rw [hvec, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_eq_single (aCoord Nc p.1 b)]
    · rw [if_pos rfl, C_mul']
    · intro m _ hm; rw [if_neg (Ne.symm hm), zero_mul]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  have hX : (mulOp (X (aCoord Nc p.1 p.2)) : Module.End ℂ (YmMomContPoly Nc)) * ymMomContGaussPoly G d =
      ymMomContGaussPoly G d * mulOp (X (aCoord Nc p.1 p.2)) +
        ∑ b : Fin Nc, ((G.f b p.2 d : ℝ) : ℂ) • mulOp (X (aCoord Nc p.1 b)) := by
    refine LinearMap.ext fun f => ?_
    simp only [Module.End.mul_apply, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply,
      mulOp_apply]
    change X (aCoord Nc p.1 p.2) * ymMomContGaussDer G d f =
      ymMomContGaussDer G d (X (aCoord Nc p.1 p.2) * f) +
        ∑ b : Fin Nc, ((G.f b p.2 d : ℝ) : ℂ) • (X (aCoord Nc p.1 b) * f)
    rw [Derivation.leibniz, ymMomContGaussDer_X, ymMomContGaussVec_a]
    simp_rw [smul_eq_mul]
    rw [Finset.mul_sum]
    have hs : ∀ b : Fin Nc, f * (((G.f p.2 b d : ℝ) : ℂ) • X (aCoord Nc p.1 b)) =
        -(((G.f b p.2 d : ℝ) : ℂ) • (X (aCoord Nc p.1 b) * f)) := by
      intro b
      rw [G.antisymm p.2 b d]
      simp only [Complex.ofReal_neg, neg_smul, mul_neg, mul_smul_comm, smul_neg, neg_inj]
      rw [mul_comm f (X (aCoord Nc p.1 b))]
    rw [Finset.sum_congr rfl fun b _ => hs b, Finset.sum_neg_distrib]
    ring
  have hmom_op : ∀ b : Fin Nc, momOp (aCoord Nc p.1 b) =
      (-Complex.I) • ((pderiv (aCoord Nc p.1 b)).toLinearMap -
        ((1 / 2 : ℝ) : ℂ) • mulOp (X (aCoord Nc p.1 b))) := by
    intro b; ext f; simp [momOp_apply, mulOp_apply]
  have hsum : (∑ q : Fin 3 × Fin Nc, mcRotCoeff G d q p • momOp (aCoord Nc q.1 q.2)) =
      ∑ b : Fin Nc, ((G.f b p.2 d : ℝ) : ℂ) • momOp (aCoord Nc p.1 b) := by
    rw [← Finset.univ_product_univ, Finset.sum_product, Finset.sum_eq_single p.1]
    · refine Finset.sum_congr rfl fun b _ => by simp [mcRotCoeff]
    · intro j _ hj; exact Finset.sum_eq_zero fun b _ => by simp [mcRotCoeff, hj]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  rw [hsum, hmom_op p.2, smul_mul_assoc, mul_smul_comm, sub_mul, mul_sub,
    smul_mul_assoc, mul_smul_comm, hpderiv, hX]
  have hlin : ∀ D_p D_x S_p S_x : Module.End ℂ (YmMomContPoly Nc),
      (-Complex.I) • ((D_p + S_p) - (((1 / 2 : ℝ) : ℂ) • D_x + ((1 / 2 : ℝ) : ℂ) • S_x)) =
      (-Complex.I) • (D_p - ((1 / 2 : ℝ) : ℂ) • D_x) +
        (-Complex.I) • (S_p - ((1 / 2 : ℝ) : ℂ) • S_x) := by
    intro D_p D_x S_p S_x
    rw [add_sub_add_comm, smul_add]
  rw [smul_add ((1 / 2 : ℝ) : ℂ), hlin]
  congr 1
  simp only [hmom_op, smul_sub, Finset.smul_sum, smul_smul]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [mul_comm (((1 / 2 : ℝ) : ℂ)) ((G.f b p.2 d : ℝ) : ℂ)]
  congr 1
  · exact congrArg (fun z : ℂ => z • (pderiv (aCoord Nc p.1 b)).toLinearMap) (by ring)
  · exact congrArg (fun z : ℂ => z • (mulOp (X (aCoord Nc p.1 b)) : Module.End ℂ (YmMomContPoly Nc)))
      (by ring)

private theorem ymMomContGaussDer_crossForm {Nc : ℕ} (G : GaugeAlgebra Nc) (d : Fin Nc)
    (i : Fin 3) (a : Fin Nc) :
    ymMomContGaussDer G d (crossForm Nc i a) =
      ∑ b : Fin Nc, ((G.f a b d : ℝ) : ℂ) • crossForm Nc i b := by
  have hl : ∀ j l : Fin 3,
      ymMomContGaussDer G d (((levi i j l : ℝ) : ℂ) • (X (kCoord Nc j) * X (aCoord Nc l a))) =
        ∑ b : Fin Nc, ((G.f a b d : ℝ) : ℂ) •
          (((levi i j l : ℝ) : ℂ) • (X (kCoord Nc j) * X (aCoord Nc l b))) := by
    intro j l
    rw [Derivation.map_smul, Derivation.leibniz, ymMomContGaussDer_X, ymMomContGaussDer_X,
      ymMomContGaussVec_k, ymMomContGaussVec_a, smul_zero, add_zero, smul_eq_mul,
      Finset.mul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [mul_smul_comm, smul_comm]
  have hrhs : (∑ b : Fin Nc, ((G.f a b d : ℝ) : ℂ) • crossForm Nc i b) =
      ∑ b : Fin Nc, ∑ j : Fin 3, ∑ l : Fin 3,
        ((G.f a b d : ℝ) : ℂ) • (((levi i j l : ℝ) : ℂ) • (X (kCoord Nc j) * X (aCoord Nc l b))) := by
    simp only [crossForm, Finset.smul_sum]
  rw [hrhs]
  simp only [crossForm, map_sum]
  rw [Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => hl j l]
  have hswap1 : ∀ j : Fin 3,
      (∑ l : Fin 3, ∑ b : Fin Nc, ((G.f a b d : ℝ) : ℂ) •
          (((levi i j l : ℝ) : ℂ) • ((X (kCoord Nc j) : YmMomContPoly Nc) * X (aCoord Nc l b)))) =
        ∑ b : Fin Nc, ∑ l : Fin 3, ((G.f a b d : ℝ) : ℂ) •
          (((levi i j l : ℝ) : ℂ) • ((X (kCoord Nc j) : YmMomContPoly Nc) * X (aCoord Nc l b))) :=
    fun _ => Finset.sum_comm
  simp_rw [hswap1]
  exact Finset.sum_comm

private theorem magJacobi_gen {Nc : ℕ} (G : GaugeAlgebra Nc) (a d b' c' : Fin Nc) :
    (∑ b : Fin Nc, G.f a b c' * G.f b b' d) + (∑ c : Fin Nc, G.f a b' c * G.f c c' d) =
      ∑ a' : Fin Nc, G.f a a' d * G.f a' b' c' := by
  have hJ := G.jacobi b' c' a d
  have hsum : (∑ e : Fin Nc,
      (G.f a e c' * G.f e b' d + G.f a b' e * G.f e c' d - G.f a e d * G.f e b' c')) = 0 := by
    rw [← hJ]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [G.cyclic c' a e, G.cyclic b' c' e, G.cyclic c' e b', G.antisymm a e d]
    ring
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib] at hsum
  linarith

private theorem ymMomContGaussDer_commForm {Nc : ℕ} (G : GaugeAlgebra Nc) (g : ℝ) (d : Fin Nc)
    (i : Fin 3) (a : Fin Nc) :
    ymMomContGaussDer G d (YangMillsMomCont.commForm Nc g G.f i a) =
      ∑ a' : Fin Nc, ((G.f a a' d : ℝ) : ℂ) • YangMillsMomCont.commForm Nc g G.f i a' := by
  have hterm : ∀ j l : Fin 3, ∀ b c : Fin Nc,
      ymMomContGaussDer G d (((G.f a b c : ℝ) : ℂ) • (X (aCoord Nc j b) * X (aCoord Nc l c))) =
        (∑ b' : Fin Nc, (((G.f a b c * G.f b b' d : ℝ) : ℂ)) •
            (X (aCoord Nc j b') * X (aCoord Nc l c))) +
          (∑ c' : Fin Nc, (((G.f a b c * G.f c c' d : ℝ) : ℂ)) •
            (X (aCoord Nc j b) * X (aCoord Nc l c'))) := by
    intro j l b c
    rw [Derivation.map_smul, Derivation.leibniz, ymMomContGaussDer_X, ymMomContGaussDer_X,
      ymMomContGaussVec_a, ymMomContGaussVec_a, smul_add, add_comm]
    congr 1
    · rw [smul_eq_mul, Finset.mul_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun b' _ => ?_
      rw [mul_smul_comm, smul_smul, mul_comm (X (aCoord Nc l c)) (X (aCoord Nc j b'))]; push_cast; rfl
    · rw [smul_eq_mul, Finset.mul_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun c' _ => ?_
      rw [mul_smul_comm, smul_smul]; push_cast; rfl
  have hinner : ∀ j l : Fin 3,
      ymMomContGaussDer G d (∑ b : Fin Nc, ∑ c : Fin Nc, ((G.f a b c : ℝ) : ℂ) •
          (X (aCoord Nc j b) * X (aCoord Nc l c))) =
        ∑ a' : Fin Nc, ((G.f a a' d : ℝ) : ℂ) •
          ∑ b' : Fin Nc, ∑ c' : Fin Nc, ((G.f a' b' c' : ℝ) : ℂ) •
            (X (aCoord Nc j b') * X (aCoord Nc l c')) := by
    intro j l
    simp only [map_sum]
    have h1 : ∀ b : Fin Nc, (∑ c : Fin Nc,
        ymMomContGaussDer G d (((G.f a b c : ℝ) : ℂ) •
          (X (aCoord Nc j b) * X (aCoord Nc l c)))) =
        (∑ c : Fin Nc, ∑ b' : Fin Nc, (((G.f a b c * G.f b b' d : ℝ) : ℂ)) •
            (X (aCoord Nc j b') * X (aCoord Nc l c))) +
          (∑ c : Fin Nc, ∑ c' : Fin Nc, (((G.f a b c * G.f c c' d : ℝ) : ℂ)) •
            (X (aCoord Nc j b) * X (aCoord Nc l c'))) := by
      intro b
      simp_rw [hterm j l b]
      exact Finset.sum_add_distrib
    rw [Finset.sum_congr rfl fun b _ => h1 b, Finset.sum_add_distrib]
    have hA : (∑ b : Fin Nc, ∑ c' : Fin Nc, ∑ b' : Fin Nc,
          (((G.f a b c' * G.f b b' d : ℝ) : ℂ)) •
            ((X (aCoord Nc j b') : YmMomContPoly Nc) * X (aCoord Nc l c'))) =
        ∑ b' : Fin Nc, ∑ c' : Fin Nc, ((∑ b : Fin Nc, G.f a b c' * G.f b b' d : ℝ) : ℂ) •
          ((X (aCoord Nc j b') : YmMomContPoly Nc) * X (aCoord Nc l c')) := by
      have hs : ∀ b : Fin Nc, (∑ c' : Fin Nc, ∑ b' : Fin Nc,
            (((G.f a b c' * G.f b b' d : ℝ) : ℂ)) •
              ((X (aCoord Nc j b') : YmMomContPoly Nc) * X (aCoord Nc l c'))) =
          ∑ b' : Fin Nc, ∑ c' : Fin Nc, (((G.f a b c' * G.f b b' d : ℝ) : ℂ)) •
            ((X (aCoord Nc j b') : YmMomContPoly Nc) * X (aCoord Nc l c')) := fun _ => Finset.sum_comm
      simp_rw [hs]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b' _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c' _ => ?_
      rw [← Finset.sum_smul]
      exact congrArg (fun z : ℂ => z • ((X (aCoord Nc j b') : YmMomContPoly Nc) * X (aCoord Nc l c')))
        (by push_cast; rfl)
    have hB : (∑ b' : Fin Nc, ∑ c : Fin Nc, ∑ c' : Fin Nc,
          (((G.f a b' c * G.f c c' d : ℝ) : ℂ)) •
            ((X (aCoord Nc j b') : YmMomContPoly Nc) * X (aCoord Nc l c'))) =
        ∑ b' : Fin Nc, ∑ c' : Fin Nc, ((∑ c : Fin Nc, G.f a b' c * G.f c c' d : ℝ) : ℂ) •
          ((X (aCoord Nc j b') : YmMomContPoly Nc) * X (aCoord Nc l c')) := by
      refine Finset.sum_congr rfl fun b' _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c' _ => ?_
      rw [← Finset.sum_smul]
      exact congrArg (fun z : ℂ => z • ((X (aCoord Nc j b') : YmMomContPoly Nc) * X (aCoord Nc l c')))
        (by push_cast; rfl)
    have hRHS : (∑ a' : Fin Nc, ((G.f a a' d : ℝ) : ℂ) •
          ∑ b' : Fin Nc, ∑ c' : Fin Nc, ((G.f a' b' c' : ℝ) : ℂ) •
            ((X (aCoord Nc j b') : YmMomContPoly Nc) * X (aCoord Nc l c'))) =
        ∑ b' : Fin Nc, ∑ c' : Fin Nc, ((∑ a' : Fin Nc, G.f a a' d * G.f a' b' c' : ℝ) : ℂ) •
          ((X (aCoord Nc j b') : YmMomContPoly Nc) * X (aCoord Nc l c')) := by
      have hs : ∀ a' : Fin Nc, ((G.f a a' d : ℝ) : ℂ) •
            (∑ b' : Fin Nc, ∑ c' : Fin Nc, ((G.f a' b' c' : ℝ) : ℂ) •
              ((X (aCoord Nc j b') : YmMomContPoly Nc) * X (aCoord Nc l c'))) =
          ∑ b' : Fin Nc, ∑ c' : Fin Nc, (((G.f a a' d * G.f a' b' c' : ℝ) : ℂ)) •
            ((X (aCoord Nc j b') : YmMomContPoly Nc) * X (aCoord Nc l c')) := by
        intro a'
        simp_rw [Finset.smul_sum, smul_smul]
        refine Finset.sum_congr rfl fun b' _ => Finset.sum_congr rfl fun c' _ => ?_
        push_cast; rfl
      simp_rw [hs]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b' _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c' _ => ?_
      rw [← Finset.sum_smul]
      exact congrArg (fun z : ℂ => z • ((X (aCoord Nc j b') : YmMomContPoly Nc) * X (aCoord Nc l c')))
        (by push_cast; rfl)
    rw [hA, hB, hRHS, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b' _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c' _ => ?_
    rw [← add_smul, ← Complex.ofReal_add, magJacobi_gen G a d b' c']
  unfold YangMillsMomCont.commForm
  rw [Derivation.map_smul, map_sum]
  have hswap0 : ∀ j l : Fin 3,
      ymMomContGaussDer G d (((levi i j l : ℝ) : ℂ) •
        ∑ b : Fin Nc, ∑ c : Fin Nc, ((G.f a b c : ℝ) : ℂ) • (X (aCoord Nc j b) * X (aCoord Nc l c))) =
      ∑ a' : Fin Nc, ((G.f a a' d : ℝ) : ℂ) • (((levi i j l : ℝ) : ℂ) •
        ∑ b' : Fin Nc, ∑ c' : Fin Nc, ((G.f a' b' c' : ℝ) : ℂ) •
          (X (aCoord Nc j b') * X (aCoord Nc l c'))) := by
    intro j l
    rw [Derivation.map_smul, hinner j l, Finset.smul_sum]
    exact Finset.sum_congr rfl fun a' _ => smul_comm _ _ _
  have hstep1 : ∀ j : Fin 3,
      ymMomContGaussDer G d (∑ l : Fin 3, ((levi i j l : ℝ) : ℂ) •
        ∑ b : Fin Nc, ∑ c : Fin Nc, ((G.f a b c : ℝ) : ℂ) • (X (aCoord Nc j b) * X (aCoord Nc l c))) =
      ∑ a' : Fin Nc, ∑ l : Fin 3, ((G.f a a' d : ℝ) : ℂ) •
        (((levi i j l : ℝ) : ℂ) • ∑ b' : Fin Nc, ∑ c' : Fin Nc, ((G.f a' b' c' : ℝ) : ℂ) •
          (X (aCoord Nc j b') * X (aCoord Nc l c'))) := by
    intro j
    rw [map_sum]
    simp_rw [hswap0 j]
    exact Finset.sum_comm
  simp_rw [hstep1]
  rw [Finset.sum_comm, Finset.smul_sum]
  refine Finset.sum_congr rfl fun a' _ => ?_
  symm
  rw [smul_comm]
  congr 1
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.smul_sum]

private theorem mc_mulOp_comm_gauss {Nc : ℕ} (G : GaugeAlgebra Nc) (d : Fin Nc)
    (P : YmMomContPoly Nc) :
    (mulOp P : Module.End ℂ (YmMomContPoly Nc)) * ymMomContGaussPoly G d =
      ymMomContGaussPoly G d * mulOp P - mulOp (ymMomContGaussDer G d P) := by
  refine LinearMap.ext fun q => ?_
  change P * ymMomContGaussDer G d q = ymMomContGaussDer G d (P * q) - ymMomContGaussDer G d P * q
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  ring

private def mcNegRotCoeff {Nc : ℕ} (G : GaugeAlgebra Nc) (d : Fin Nc) :
    Fin 3 × Fin Nc → Fin 3 × Fin Nc → ℂ :=
  fun q p => if q.1 = p.1 then -((G.f p.2 q.2 d : ℝ) : ℂ) else 0

private theorem mcNegRotCoeff_anticomm {Nc : ℕ} (G : GaugeAlgebra Nc) (d : Fin Nc)
    (p q : Fin 3 × Fin Nc) : mcNegRotCoeff G d q p = -mcNegRotCoeff G d p q := by
  unfold mcNegRotCoeff
  by_cases h : q.1 = p.1
  · rw [if_pos h, if_pos h.symm, G.antisymm p.2 q.2 d]; push_cast; ring
  · rw [if_neg h, if_neg (Ne.symm h)]; simp

/-- **Global `SU(N)` Gauss constraint commutes with `ymMomContHamPoly` on polynomials**:
`[ymMomContHamPoly G g, ymMomContGaussPoly G d] = 0` for arbitrary `Nc` and `G : GaugeAlgebra Nc`. -/
theorem ymMomContHamPoly_comm_gauss {Nc : ℕ} (G : GaugeAlgebra Nc) (g : ℝ) (d : Fin Nc) :
    ymMomContHamPoly G g * ymMomContGaussPoly G d =
      ymMomContGaussPoly G d * ymMomContHamPoly G g := by
  have hmom : (∑ p : Fin 3 × Fin Nc, momOp (aCoord Nc p.1 p.2) * momOp (aCoord Nc p.1 p.2)) *
      ymMomContGaussPoly G d =
      ymMomContGaussPoly G d *
        ∑ p : Fin 3 × Fin Nc, momOp (aCoord Nc p.1 p.2) * momOp (aCoord Nc p.1 p.2) :=
    @sum_sq_comm_of_adjoint_end (Fin 3 × Fin Nc) (YmMomContPoly Nc) _ _ _
      (fun p => momOp (aCoord Nc p.1 p.2))
      (ymMomContGaussPoly G d) (mcRotCoeff G d) (mcRotCoeff_anticomm G d)
      (momOp_comm_ymMomContGaussDer G d)
  have hcross_step : ∀ p : Fin 3 × Fin Nc,
      (mulOp (crossForm Nc p.1 p.2) : Module.End ℂ (YmMomContPoly Nc)) * ymMomContGaussPoly G d =
        ymMomContGaussPoly G d * mulOp (crossForm Nc p.1 p.2) +
          ∑ q : Fin 3 × Fin Nc, mcNegRotCoeff G d q p • mulOp (crossForm Nc q.1 q.2) := by
    intro p
    rw [mc_mulOp_comm_gauss, ymMomContGaussDer_crossForm, sub_eq_add_neg]
    congr 1
    have hmul : (mulOp (∑ b : Fin Nc, ((G.f p.2 b d : ℝ) : ℂ) • crossForm Nc p.1 b) :
          Module.End ℂ (YmMomContPoly Nc)) =
        ∑ b : Fin Nc, ((G.f p.2 b d : ℝ) : ℂ) • mulOp (crossForm Nc p.1 b) := by
      refine LinearMap.ext fun f => ?_
      simp only [mulOp_apply, LinearMap.sum_apply, LinearMap.smul_apply, Finset.sum_mul,
        smul_mul_assoc]
    rw [hmul, ← Finset.sum_neg_distrib, ← Finset.univ_product_univ, Finset.sum_product,
      Finset.sum_eq_single p.1]
    · refine Finset.sum_congr rfl fun b _ => ?_
      rw [mcNegRotCoeff, if_pos rfl]
      exact (neg_smul _ _).symm
    · intro j _ hj; exact Finset.sum_eq_zero fun b _ => by simp [mcNegRotCoeff, hj]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  have hcross : (∑ p : Fin 3 × Fin Nc, mulOp (crossForm Nc p.1 p.2) * mulOp (crossForm Nc p.1 p.2)) *
      ymMomContGaussPoly G d =
      ymMomContGaussPoly G d *
        ∑ p : Fin 3 × Fin Nc, mulOp (crossForm Nc p.1 p.2) * mulOp (crossForm Nc p.1 p.2) :=
    @sum_sq_comm_of_adjoint_end (Fin 3 × Fin Nc) (YmMomContPoly Nc) _ _ _
      (fun p => mulOp (crossForm Nc p.1 p.2))
      (ymMomContGaussPoly G d) (mcNegRotCoeff G d) (mcNegRotCoeff_anticomm G d) hcross_step
  have hcomm_step : ∀ p : Fin 3 × Fin Nc,
      (mulOp (YangMillsMomCont.commForm Nc g G.f p.1 p.2) : Module.End ℂ (YmMomContPoly Nc)) *
          ymMomContGaussPoly G d =
        ymMomContGaussPoly G d * mulOp (YangMillsMomCont.commForm Nc g G.f p.1 p.2) +
          ∑ q : Fin 3 × Fin Nc, mcNegRotCoeff G d q p •
            mulOp (YangMillsMomCont.commForm Nc g G.f q.1 q.2) := by
    intro p
    rw [mc_mulOp_comm_gauss, ymMomContGaussDer_commForm, sub_eq_add_neg]
    congr 1
    have hmul : (mulOp (∑ b : Fin Nc, ((G.f p.2 b d : ℝ) : ℂ) •
          YangMillsMomCont.commForm Nc g G.f p.1 b) :
          Module.End ℂ (YmMomContPoly Nc)) =
        ∑ b : Fin Nc, ((G.f p.2 b d : ℝ) : ℂ) •
          mulOp (YangMillsMomCont.commForm Nc g G.f p.1 b) := by
      refine LinearMap.ext fun f => ?_
      simp only [mulOp_apply, LinearMap.sum_apply, LinearMap.smul_apply, Finset.sum_mul,
        smul_mul_assoc]
    rw [hmul, ← Finset.sum_neg_distrib, ← Finset.univ_product_univ, Finset.sum_product,
      Finset.sum_eq_single p.1]
    · refine Finset.sum_congr rfl fun b _ => ?_
      rw [mcNegRotCoeff, if_pos rfl]
      exact (neg_smul _ _).symm
    · intro j _ hj; exact Finset.sum_eq_zero fun b _ => by simp [mcNegRotCoeff, hj]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  have hcomm : (∑ p : Fin 3 × Fin Nc, mulOp (YangMillsMomCont.commForm Nc g G.f p.1 p.2) *
        mulOp (YangMillsMomCont.commForm Nc g G.f p.1 p.2)) * ymMomContGaussPoly G d =
      ymMomContGaussPoly G d *
        ∑ p : Fin 3 × Fin Nc, mulOp (YangMillsMomCont.commForm Nc g G.f p.1 p.2) *
          mulOp (YangMillsMomCont.commForm Nc g G.f p.1 p.2) :=
    @sum_sq_comm_of_adjoint_end (Fin 3 × Fin Nc) (YmMomContPoly Nc) _ _ _
      (fun p => mulOp (YangMillsMomCont.commForm Nc g G.f p.1 p.2))
      (ymMomContGaussPoly G d) (mcNegRotCoeff G d) (mcNegRotCoeff_anticomm G d) hcomm_step
  rw [ymMomContHamPoly, smul_mul_assoc, mul_smul_comm, add_mul, add_mul, mul_add, mul_add,
    hmom, hcross, hcomm]

/-- The graded `ymMomContModel` Hamiltonian on `YmMomContState Nc`. -/
def ymMomContH {Nc : ℕ} (G : GaugeAlgebra Nc) (g : ℝ) : Module.End ℂ (YmMomContState Nc) :=
  mcBos (ymMomContHamPoly G g)

/-- **`[Ω, H] = 0` on `YmMomContState Nc` for arbitrary `SU(N)` (`N ≥ 2` and any `G`)**. -/
theorem ymMomContOmega_comm_H {Nc : ℕ} (G : GaugeAlgebra Nc) (g : ℝ) :
    ymMomContOmega G * ymMomContH G g = ymMomContH G g * ymMomContOmega G := by
  have hGc : ∀ a : Fin Nc, ymMomContGauss G a * ymMomContH G g =
      ymMomContH G g * ymMomContGauss G a := fun a => by
    change mcBos (ymMomContGaussPoly G a) * mcBos (ymMomContHamPoly G g) =
      mcBos (ymMomContHamPoly G g) * mcBos (ymMomContGaussPoly G a)
    rw [← mcBos_mul, ← mcBos_mul, ymMomContHamPoly_comm_gauss]
  have hχ : ∀ a : Fin Nc, ymMomContChi a * ymMomContH G g = ymMomContH G g * ymMomContChi a :=
    fun a => (mcBos_mcGh_comm (ymMomContHamPoly G g) (ghostCreN a)).symm
  have hβ : ∀ a : Fin Nc, ymMomContBeta a * ymMomContH G g = ymMomContH G g * ymMomContBeta a :=
    fun a => (mcBos_mcGh_comm (ymMomContHamPoly G g) (ghostAnnN a)).symm
  have h := brstCharge_comm_of_comm (R := Module.End ℂ (YmMomContState Nc)) (f := G.f)
    (Gc := ymMomContGauss G) (χ := ymMomContChi) (β := ymMomContBeta) hGc hχ hβ
  rw [ymMomContOmega, smul_mul_assoc, mul_smul_comm, h]

/-! ### Orthogonal colour flow `ymMomContColorFlowOp` & unconditional Friedrichs/Stone commutation -/

/-- The `(3 + 3 Nc) × (3 + 3 Nc)` orthogonal colour-rotation matrix on `ℝ³_k × ℝ^{3 Nc}_A`:
identity on `k`, and `adFlow G d t` on each spatial colour multiplet `A_{j,·}`. -/
def ymMomContColorMat {Nc : ℕ} (G : GaugeAlgebra Nc) (d : Fin Nc) (t : ℝ) :
    Matrix (Fin (3 + 3 * Nc)) (Fin (3 + 3 * Nc)) ℝ :=
  fun m n =>
    match finSumFinEquiv.symm m, finSumFinEquiv.symm n with
    | Sum.inl i, Sum.inl j => if i = j then 1 else 0
    | Sum.inr p, Sum.inr q =>
        let p' := finProdFinEquiv.symm p
        let q' := finProdFinEquiv.symm q
        if p'.1 = q'.1 then adFlow G d t p'.2 q'.2 else 0
    | _, _ => 0

@[simp] theorem ymMomContColorMat_kk {Nc : ℕ} (G : GaugeAlgebra Nc) (d : Fin Nc) (t : ℝ)
    (i j : Fin 3) :
    ymMomContColorMat G d t (kCoord Nc i) (kCoord Nc j) = if i = j then 1 else 0 := by
  simp [ymMomContColorMat, kCoord]

@[simp] theorem ymMomContColorMat_ka {Nc : ℕ} (G : GaugeAlgebra Nc) (d : Fin Nc) (t : ℝ)
    (i j : Fin 3) (b : Fin Nc) :
    ymMomContColorMat G d t (kCoord Nc i) (aCoord Nc j b) = 0 := by
  simp [ymMomContColorMat, kCoord, aCoord]

@[simp] theorem ymMomContColorMat_ak {Nc : ℕ} (G : GaugeAlgebra Nc) (d : Fin Nc) (t : ℝ)
    (j : Fin 3) (a : Fin Nc) (i : Fin 3) :
    ymMomContColorMat G d t (aCoord Nc j a) (kCoord Nc i) = 0 := by
  simp [ymMomContColorMat, kCoord, aCoord]

@[simp] theorem ymMomContColorMat_aa {Nc : ℕ} (G : GaugeAlgebra Nc) (d : Fin Nc) (t : ℝ)
    (j1 j2 : Fin 3) (a b : Fin Nc) :
    ymMomContColorMat G d t (aCoord Nc j1 a) (aCoord Nc j2 b) =
      if j1 = j2 then adFlow G d t a b else 0 := by
  simp [ymMomContColorMat, aCoord]

theorem ymMomContColorMat_add {Nc : ℕ} (G : GaugeAlgebra Nc) (d : Fin Nc) (s t : ℝ) :
    ymMomContColorMat G d s * ymMomContColorMat G d t = ymMomContColorMat G d (s + t) := by
  ext m n
  rw [Matrix.mul_apply, ← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]
  rcases hms : finSumFinEquiv.symm m with i1 | p1 <;>
    rcases hns : finSumFinEquiv.symm n with i2 | p2
  · have hm : m = kCoord Nc i1 := finSumFinEquiv.symm.injective (by simp [kCoord, hms])
    have hn : n = kCoord Nc i2 := finSumFinEquiv.symm.injective (by simp [kCoord, hns])
    subst hm hn
    have h1 : (∑ x : Fin 3, ymMomContColorMat G d s (kCoord Nc i1) (finSumFinEquiv (Sum.inl x)) *
        ymMomContColorMat G d t (finSumFinEquiv (Sum.inl x)) (kCoord Nc i2)) =
        if i1 = i2 then 1 else 0 := by
      simp only [show ∀ x, finSumFinEquiv (Sum.inl x) = kCoord Nc x from fun _ => rfl,
        ymMomContColorMat_kk]
      rw [Finset.sum_eq_single i1]
      · simp
      · intro x _ hx; simp [Ne.symm hx]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    have h2 : (∑ x : Fin (3 * Nc),
        ymMomContColorMat G d s (kCoord Nc i1) (finSumFinEquiv (Sum.inr x)) *
          ymMomContColorMat G d t (finSumFinEquiv (Sum.inr x)) (kCoord Nc i2)) = 0 :=
      Finset.sum_eq_zero fun x _ => by simp [ymMomContColorMat, kCoord]
    rw [h1, h2, add_zero, ymMomContColorMat_kk]
  · have hm : m = kCoord Nc i1 := finSumFinEquiv.symm.injective (by simp [kCoord, hms])
    have hn : n = aCoord Nc (finProdFinEquiv.symm p2).1 (finProdFinEquiv.symm p2).2 := by
      apply finSumFinEquiv.symm.injective
      rw [aCoord, finSumFinEquiv.symm_apply_apply, Prod.mk.eta, Equiv.apply_symm_apply, hns]
    subst hm; rw [hn]
    have h1 : (∑ x : Fin 3, ymMomContColorMat G d s (kCoord Nc i1) (finSumFinEquiv (Sum.inl x)) *
        ymMomContColorMat G d t (finSumFinEquiv (Sum.inl x))
          (aCoord Nc (finProdFinEquiv.symm p2).1 (finProdFinEquiv.symm p2).2)) = 0 :=
      Finset.sum_eq_zero fun x _ => by
        change ymMomContColorMat G d s (kCoord Nc i1) (kCoord Nc x) *
          ymMomContColorMat G d t (kCoord Nc x) _ = 0
        rw [ymMomContColorMat_ka, mul_zero]
    have h2 : (∑ x : Fin (3 * Nc), ymMomContColorMat G d s (kCoord Nc i1) (finSumFinEquiv (Sum.inr x)) *
        ymMomContColorMat G d t (finSumFinEquiv (Sum.inr x))
          (aCoord Nc (finProdFinEquiv.symm p2).1 (finProdFinEquiv.symm p2).2)) = 0 :=
      Finset.sum_eq_zero fun x _ => by simp [ymMomContColorMat, kCoord]
    rw [h1, h2, add_zero, ymMomContColorMat_ka]
  · have hm : m = aCoord Nc (finProdFinEquiv.symm p1).1 (finProdFinEquiv.symm p1).2 := by
      apply finSumFinEquiv.symm.injective
      rw [aCoord, finSumFinEquiv.symm_apply_apply, Prod.mk.eta, Equiv.apply_symm_apply, hms]
    have hn : n = kCoord Nc i2 := finSumFinEquiv.symm.injective (by simp [kCoord, hns])
    rw [hm, hn]
    have h1 : (∑ x : Fin 3,
        ymMomContColorMat G d s (aCoord Nc (finProdFinEquiv.symm p1).1 (finProdFinEquiv.symm p1).2)
          (finSumFinEquiv (Sum.inl x)) *
        ymMomContColorMat G d t (finSumFinEquiv (Sum.inl x)) (kCoord Nc i2)) = 0 :=
      Finset.sum_eq_zero fun x _ => by
        change ymMomContColorMat G d s _ (kCoord Nc x) * _ = 0
        rw [ymMomContColorMat_ak, zero_mul]
    have h2 : (∑ x : Fin (3 * Nc),
        ymMomContColorMat G d s (aCoord Nc (finProdFinEquiv.symm p1).1 (finProdFinEquiv.symm p1).2)
          (finSumFinEquiv (Sum.inr x)) *
        ymMomContColorMat G d t (finSumFinEquiv (Sum.inr x)) (kCoord Nc i2)) = 0 :=
      Finset.sum_eq_zero fun x _ => by simp [ymMomContColorMat, kCoord]
    rw [h1, h2, add_zero, ymMomContColorMat_ak]
  · have hm : m = aCoord Nc (finProdFinEquiv.symm p1).1 (finProdFinEquiv.symm p1).2 := by
      apply finSumFinEquiv.symm.injective
      rw [aCoord, finSumFinEquiv.symm_apply_apply, Prod.mk.eta, Equiv.apply_symm_apply, hms]
    have hn : n = aCoord Nc (finProdFinEquiv.symm p2).1 (finProdFinEquiv.symm p2).2 := by
      apply finSumFinEquiv.symm.injective
      rw [aCoord, finSumFinEquiv.symm_apply_apply, Prod.mk.eta, Equiv.apply_symm_apply, hns]
    rw [hm, hn]
    set j1 := (finProdFinEquiv.symm p1).1
    set a1 := (finProdFinEquiv.symm p1).2
    set j2 := (finProdFinEquiv.symm p2).1
    set a2 := (finProdFinEquiv.symm p2).2
    have h1 : (∑ x : Fin 3, ymMomContColorMat G d s (aCoord Nc j1 a1) (finSumFinEquiv (Sum.inl x)) *
        ymMomContColorMat G d t (finSumFinEquiv (Sum.inl x)) (aCoord Nc j2 a2)) = 0 :=
      Finset.sum_eq_zero fun x _ => by
        change ymMomContColorMat G d s (aCoord Nc j1 a1) (kCoord Nc x) * _ = 0
        rw [ymMomContColorMat_ak, zero_mul]
    rw [h1, zero_add, ← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
    have hterm : ∀ j : Fin 3, (∑ b : Fin Nc,
        ymMomContColorMat G d s (aCoord Nc j1 a1) (aCoord Nc j b) *
          ymMomContColorMat G d t (aCoord Nc j b) (aCoord Nc j2 a2)) =
        if j = j1 ∧ j1 = j2 then adFlow G d (s + t) a1 a2 else 0 := by
      intro j
      by_cases hj1 : j1 = j
      · by_cases hj2 : j1 = j2
        · have hj2' : j = j2 := hj1.symm.trans hj2
          simp only [ymMomContColorMat_aa, if_pos hj1, if_pos hj2', if_pos (And.intro hj1.symm hj2)]
          simpa [Matrix.mul_apply] using congrFun (congrFun (adFlow_add G d s t) a1) a2
        · have hne : ¬ (j = j1 ∧ j1 = j2) := fun ⟨_, h⟩ => hj2 h
          rw [if_neg hne]
          refine Finset.sum_eq_zero fun b _ => ?_
          have hj2' : j ≠ j2 := fun h => hj2 (hj1.trans h)
          simp [ymMomContColorMat_aa, hj2']
      · have hne : ¬ (j = j1 ∧ j1 = j2) := fun ⟨h, _⟩ => hj1 h.symm
        rw [if_neg hne]
        refine Finset.sum_eq_zero fun b _ => ?_
        simp [ymMomContColorMat_aa, hj1]
    have heq : (∑ x : Fin 3, ∑ x_1 : Fin Nc,
        ymMomContColorMat G d s (aCoord Nc j1 a1) (finSumFinEquiv (Sum.inr (finProdFinEquiv (x, x_1)))) *
          ymMomContColorMat G d t (finSumFinEquiv (Sum.inr (finProdFinEquiv (x, x_1))))
            (aCoord Nc j2 a2)) =
        ∑ j : Fin 3, ∑ b : Fin Nc,
          ymMomContColorMat G d s (aCoord Nc j1 a1) (aCoord Nc j b) *
            ymMomContColorMat G d t (aCoord Nc j b) (aCoord Nc j2 a2) := rfl
    rw [heq, Finset.sum_congr rfl fun j _ => hterm j, ymMomContColorMat_aa]
    by_cases hj12 : j1 = j2
    · rw [if_pos hj12, Finset.sum_eq_single j1]
      · simp [hj12]
      · intro j _ hj; simp [hj]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · rw [if_neg hj12]
      exact Finset.sum_eq_zero fun j _ => by simp [hj12]

theorem ymMomContColorMat_transpose {Nc : ℕ} (G : GaugeAlgebra Nc) (d : Fin Nc) (t : ℝ) :
    Matrix.transpose (ymMomContColorMat G d t) = ymMomContColorMat G d (-t) := by
  have had_inv : Matrix.transpose (adFlow G d t) = adFlow G d (-t) := by
    calc Matrix.transpose (adFlow G d t)
        = Matrix.transpose (adFlow G d t) * (adFlow G d t * adFlow G d (-t)) := by
            rw [adFlow_add, add_neg_cancel, adFlow_zero, mul_one]
      _ = (Matrix.transpose (adFlow G d t) * adFlow G d t) * adFlow G d (-t) :=
            (Matrix.mul_assoc _ _ _).symm
      _ = adFlow G d (-t) := by rw [adFlow_transpose_mul, one_mul]
  ext m n
  rw [Matrix.transpose_apply]
  rcases hms : finSumFinEquiv.symm m with i1 | p1 <;>
    rcases hns : finSumFinEquiv.symm n with i2 | p2
  · have hm : m = kCoord Nc i1 := finSumFinEquiv.symm.injective (by simp [kCoord, hms])
    have hn : n = kCoord Nc i2 := finSumFinEquiv.symm.injective (by simp [kCoord, hns])
    subst hm hn; simp [ymMomContColorMat_kk, eq_comm]
  · have hm : m = kCoord Nc i1 := finSumFinEquiv.symm.injective (by simp [kCoord, hms])
    have hn : n = aCoord Nc (finProdFinEquiv.symm p2).1 (finProdFinEquiv.symm p2).2 := by
      apply finSumFinEquiv.symm.injective
      rw [aCoord, finSumFinEquiv.symm_apply_apply, Prod.mk.eta, Equiv.apply_symm_apply, hns]
    subst hm; rw [hn]; simp
  · have hm : m = aCoord Nc (finProdFinEquiv.symm p1).1 (finProdFinEquiv.symm p1).2 := by
      apply finSumFinEquiv.symm.injective
      rw [aCoord, finSumFinEquiv.symm_apply_apply, Prod.mk.eta, Equiv.apply_symm_apply, hms]
    have hn : n = kCoord Nc i2 := finSumFinEquiv.symm.injective (by simp [kCoord, hns])
    rw [hm, hn]; simp
  · have hm : m = aCoord Nc (finProdFinEquiv.symm p1).1 (finProdFinEquiv.symm p1).2 := by
      apply finSumFinEquiv.symm.injective
      rw [aCoord, finSumFinEquiv.symm_apply_apply, Prod.mk.eta, Equiv.apply_symm_apply, hms]
    have hn : n = aCoord Nc (finProdFinEquiv.symm p2).1 (finProdFinEquiv.symm p2).2 := by
      apply finSumFinEquiv.symm.injective
      rw [aCoord, finSumFinEquiv.symm_apply_apply, Prod.mk.eta, Equiv.apply_symm_apply, hns]
    rw [hm, hn, ymMomContColorMat_aa, ymMomContColorMat_aa]
    by_cases h : (finProdFinEquiv.symm p1).1 = (finProdFinEquiv.symm p2).1
    · rw [if_pos h.symm, if_pos h]
      exact congrFun (congrFun had_inv (finProdFinEquiv.symm p1).2) (finProdFinEquiv.symm p2).2
    · rw [if_neg (Ne.symm h), if_neg h]

@[simp] theorem ymMomContColorMat_zero {Nc : ℕ} (G : GaugeAlgebra Nc) (d : Fin Nc) :
    ymMomContColorMat G d 0 = 1 := by
  ext m n
  rcases hms : finSumFinEquiv.symm m with i1 | p1 <;>
    rcases hns : finSumFinEquiv.symm n with i2 | p2
  · have hm : m = kCoord Nc i1 := finSumFinEquiv.symm.injective (by simp [kCoord, hms])
    have hn : n = kCoord Nc i2 := finSumFinEquiv.symm.injective (by simp [kCoord, hns])
    rw [hm, hn, ymMomContColorMat_kk, Matrix.one_apply]
    simp [kCoord]
  · have hm : m = kCoord Nc i1 := finSumFinEquiv.symm.injective (by simp [kCoord, hms])
    have hn : n = aCoord Nc (finProdFinEquiv.symm p2).1 (finProdFinEquiv.symm p2).2 := by
      apply finSumFinEquiv.symm.injective
      rw [aCoord, finSumFinEquiv.symm_apply_apply, Prod.mk.eta, Equiv.apply_symm_apply, hns]
    rw [hm, hn, ymMomContColorMat_ka, Matrix.one_apply, if_neg]
    intro he
    exact Sum.inl_ne_inr (finSumFinEquiv.injective (by simpa [kCoord, aCoord] using he))
  · have hm : m = aCoord Nc (finProdFinEquiv.symm p1).1 (finProdFinEquiv.symm p1).2 := by
      apply finSumFinEquiv.symm.injective
      rw [aCoord, finSumFinEquiv.symm_apply_apply, Prod.mk.eta, Equiv.apply_symm_apply, hms]
    have hn : n = kCoord Nc i2 := finSumFinEquiv.symm.injective (by simp [kCoord, hns])
    rw [hm, hn, ymMomContColorMat_ak, Matrix.one_apply, if_neg]
    intro he
    exact Sum.inr_ne_inl (finSumFinEquiv.injective (by simpa [kCoord, aCoord] using he))
  · have hm : m = aCoord Nc (finProdFinEquiv.symm p1).1 (finProdFinEquiv.symm p1).2 := by
      apply finSumFinEquiv.symm.injective
      rw [aCoord, finSumFinEquiv.symm_apply_apply, Prod.mk.eta, Equiv.apply_symm_apply, hms]
    have hn : n = aCoord Nc (finProdFinEquiv.symm p2).1 (finProdFinEquiv.symm p2).2 := by
      apply finSumFinEquiv.symm.injective
      rw [aCoord, finSumFinEquiv.symm_apply_apply, Prod.mk.eta, Equiv.apply_symm_apply, hns]
    rw [hm, hn, ymMomContColorMat_aa, adFlow_zero, Matrix.one_apply, Matrix.one_apply]
    by_cases h1 : (finProdFinEquiv.symm p1).1 = (finProdFinEquiv.symm p2).1
    · rw [if_pos h1]
      by_cases h2 : (finProdFinEquiv.symm p1).2 = (finProdFinEquiv.symm p2).2
      · rw [if_pos h2, if_pos (by unfold aCoord; rw [h1, h2])]
      · rw [if_neg h2, if_neg]
        intro he
        unfold aCoord at he
        exact h2 (Prod.ext_iff.mp (finProdFinEquiv.injective (Sum.inr.inj (finSumFinEquiv.injective he)))).2
    · rw [if_neg h1, if_neg]
      intro he
      unfold aCoord at he
      exact h1 (Prod.ext_iff.mp (finProdFinEquiv.injective (Sum.inr.inj (finSumFinEquiv.injective he)))).1

theorem ymMomContColorMat_transpose_mul {Nc : ℕ} (G : GaugeAlgebra Nc) (d : Fin Nc) (t : ℝ) :
    Matrix.transpose (ymMomContColorMat G d t) * ymMomContColorMat G d t = 1 := by
  rw [ymMomContColorMat_transpose, ymMomContColorMat_add, neg_add_cancel, ymMomContColorMat_zero]

theorem ymMomContColorMat_mul_transpose {Nc : ℕ} (G : GaugeAlgebra Nc) (d : Fin Nc) (t : ℝ) :
    ymMomContColorMat G d t * Matrix.transpose (ymMomContColorMat G d t) = 1 := by
  rw [ymMomContColorMat_transpose, ymMomContColorMat_add, add_neg_cancel, ymMomContColorMat_zero]

/-- **Unitary `SU(N)` colour-rotation flow on `L²(ℝ³_k × ℝ^{3 Nc}_A)`**. -/
def ymMomContColorFlowOp {Nc : ℕ} (G : GaugeAlgebra Nc) (d : Fin Nc) (t : ℝ) :
    L2d (3 + 3 * Nc) ≃ₗᵢ[ℂ] L2d (3 + 3 * Nc) where
  toFun := parityL2 (ymMomContColorMat_transpose_mul G d t)
  invFun := parityL2 (ymMomContColorMat_transpose_mul G d (-t))
  map_add' := (parityL2 (ymMomContColorMat_transpose_mul G d t)).map_add
  map_smul' := (parityL2 (ymMomContColorMat_transpose_mul G d t)).map_smul
  norm_map' := (parityL2 (ymMomContColorMat_transpose_mul G d t)).norm_map
  left_inv x := by
    have hcont₁ : Continuous fun y : L2d (3 + 3 * Nc) =>
        parityL2 (ymMomContColorMat_transpose_mul G d (-t))
          (parityL2 (ymMomContColorMat_transpose_mul G d t) y) :=
      (parityL2 _).continuous.comp (parityL2 _).continuous
    have hcore : Set.EqOn (fun y : L2d (3 + 3 * Nc) =>
        parityL2 (ymMomContColorMat_transpose_mul G d (-t))
          (parityL2 (ymMomContColorMat_transpose_mul G d t) y)) id
        (polyGaussCore (d := 3 + 3 * Nc)) := by
      intro y ⟨p, hp⟩
      rw [← hp]
      change parityL2 (ymMomContColorMat_transpose_mul G d (-t))
        (parityL2 (ymMomContColorMat_transpose_mul G d t) (pgLp p)) = pgLp p
      rw [parityL2_pgLp, parityL2_pgLp, rotPoly_mul, ymMomContColorMat_add, neg_add_cancel,
        ymMomContColorMat_zero, rotPoly_one]
      rfl
    exact congrFun (Continuous.ext_on polyGaussCore_dense hcont₁ continuous_id hcore) x
  right_inv x := by
    have hcont₁ : Continuous fun y : L2d (3 + 3 * Nc) =>
        parityL2 (ymMomContColorMat_transpose_mul G d t)
          (parityL2 (ymMomContColorMat_transpose_mul G d (-t)) y) :=
      (parityL2 _).continuous.comp (parityL2 _).continuous
    have hcore : Set.EqOn (fun y : L2d (3 + 3 * Nc) =>
        parityL2 (ymMomContColorMat_transpose_mul G d t)
          (parityL2 (ymMomContColorMat_transpose_mul G d (-t)) y)) id
        (polyGaussCore (d := 3 + 3 * Nc)) := by
      intro y ⟨p, hp⟩
      rw [← hp]
      change parityL2 (ymMomContColorMat_transpose_mul G d t)
        (parityL2 (ymMomContColorMat_transpose_mul G d (-t)) (pgLp p)) = pgLp p
      rw [parityL2_pgLp, parityL2_pgLp, rotPoly_mul, ymMomContColorMat_add, add_neg_cancel,
        ymMomContColorMat_zero, rotPoly_one]
      rfl
    exact congrFun (Continuous.ext_on polyGaussCore_dense hcont₁ continuous_id hcore) x

theorem ymMomContColorFlowOp_pgLp {Nc : ℕ} (G : GaugeAlgebra Nc) (d : Fin Nc) (t : ℝ)
    (p : YmMomContPoly Nc) :
    ymMomContColorFlowOp G d t (pgLp p) = pgLp (rotPoly (ymMomContColorMat G d t) p) :=
  parityL2_pgLp (ymMomContColorMat_transpose_mul G d t) p

theorem rotPoly_mulX_cov {dim : ℕ} (O : Matrix (Fin dim) (Fin dim) ℝ) (hOO : O * Oᵀ = 1)
    (k : Fin dim) (p : MvPolynomial (Fin dim) ℂ) :
    X k * rotPoly O p = ∑ i : Fin dim, C ((O k i : ℝ) : ℂ) * rotPoly O (X i * p) := by
  have hgen : ∑ i : Fin dim, C ((O k i : ℝ) : ℂ) * rotPoly O (X i) = X k := by
    simp_rw [rotPoly_X, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hcollect : (∑ m : Fin dim, ∑ i : Fin dim,
          C ((O k i : ℝ) : ℂ) * (C ((O m i : ℝ) : ℂ) * X m)) =
        ∑ m : Fin dim, (∑ i : Fin dim, C ((O k i : ℝ) : ℂ) * C ((O m i : ℝ) : ℂ)) * X m := by
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => (mul_assoc _ _ _).symm
    have hk : ∀ m : Fin dim, (∑ i : Fin dim, C ((O k i : ℝ) : ℂ) * C ((O m i : ℝ) : ℂ)) * X m =
          (if k = m then 1 else 0) * X m := by
      intro m
      congr 1
      have h1 := congrFun (congrFun hOO k) m
      have h2 : ∑ i : Fin dim, O k i * O m i = if k = m then (1 : ℝ) else 0 := by
        simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using h1
      have hc : (∑ i : Fin dim, C ((O k i : ℝ) : ℂ) * C ((O m i : ℝ) : ℂ) :
            MvPolynomial (Fin dim) ℂ) =
          (C (((∑ i : Fin dim, O k i * O m i : ℝ) : ℂ)) : MvPolynomial (Fin dim) ℂ) := by
        simp_rw [← map_mul, ← map_sum]
        push_cast; rfl
      rw [hc, h2]
      split_ifs <;> simp
    rw [hcollect, Finset.sum_congr rfl fun m _ => hk m]
    simp
  calc X k * rotPoly O p
      = (∑ i : Fin dim, C ((O k i : ℝ) : ℂ) * rotPoly O (X i)) * rotPoly O p := by rw [hgen]
    _ = ∑ i : Fin dim, C ((O k i : ℝ) : ℂ) * rotPoly O (X i * p) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [map_mul, mul_assoc]

/-- **Generic orthogonal covariance of Hermite momentum operators `momOp`**:
for any orthogonal matrix `O` (`O * Oᵀ = 1`), `momOp k (rotPoly O p) = ∑ i, C (O k i) * rotPoly O (momOp i p)`. -/
theorem momOp_rotPoly {dim : ℕ} (O : Matrix (Fin dim) (Fin dim) ℝ) (hOO : O * Oᵀ = 1)
    (k : Fin dim) (p : MvPolynomial (Fin dim) ℂ) :
    momOp k (rotPoly O p) = ∑ i : Fin dim, C ((O k i : ℝ) : ℂ) * rotPoly O (momOp i p) := by
  have hmom : ∀ (m : Fin dim) (q : MvPolynomial (Fin dim) ℂ),
      momOp m q = (-Complex.I) • (pderiv m q - ((1 / 2 : ℝ) : ℂ) • (X m * q)) :=
    fun _ _ => rfl
  rw [hmom k (rotPoly O p), pderiv_rotPoly O k p, rotPoly_mulX_cov O hOO k p]
  simp only [hmom _ p, map_smul, map_sub, map_add, map_neg, map_mul, smul_eq_C_mul, rotPoly_C,
    Finset.smul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

private theorem rotPoly_ymMomContColor_X_k {Nc : ℕ} (G : GaugeAlgebra Nc) (d : Fin Nc) (t : ℝ)
    (i : Fin 3) :
    rotPoly (ymMomContColorMat G d t) (X (kCoord Nc i) : YmMomContPoly Nc) = X (kCoord Nc i) := by
  rw [rotPoly_X, ← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]
  have h1 : (∑ j : Fin 3, C ((ymMomContColorMat G d t (finSumFinEquiv (Sum.inl j)) (kCoord Nc i) : ℝ) : ℂ) *
      X (finSumFinEquiv (Sum.inl j))) = X (kCoord Nc i) := by
    rw [Finset.sum_eq_single i]
    · change C ((ymMomContColorMat G d t (kCoord Nc i) (kCoord Nc i) : ℝ) : ℂ) * X (kCoord Nc i) = _
      rw [ymMomContColorMat_kk, if_pos rfl, Complex.ofReal_one, map_one, one_mul]
    · intro j _ hj
      change C ((ymMomContColorMat G d t (kCoord Nc j) (kCoord Nc i) : ℝ) : ℂ) * X (kCoord Nc j) = 0
      simp [ymMomContColorMat_kk, hj]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  have h2 : (∑ q : Fin (3 * Nc),
      C ((ymMomContColorMat G d t (finSumFinEquiv (Sum.inr q)) (kCoord Nc i) : ℝ) : ℂ) *
        X (finSumFinEquiv (Sum.inr q))) = 0 :=
    Finset.sum_eq_zero fun q _ => by
      have hq : finSumFinEquiv (Sum.inr q) =
          aCoord Nc (finProdFinEquiv.symm q).1 (finProdFinEquiv.symm q).2 := by
        unfold aCoord
        rw [Prod.mk.eta, Equiv.apply_symm_apply]
      rw [hq, ymMomContColorMat_ak]
      simp
  rw [h1, h2, add_zero]

private theorem rotPoly_ymMomContColor_X_a {Nc : ℕ} (G : GaugeAlgebra Nc) (d : Fin Nc) (t : ℝ)
    (j : Fin 3) (a : Fin Nc) :
    rotPoly (ymMomContColorMat G d t) (X (aCoord Nc j a) : YmMomContPoly Nc) =
      ∑ b : Fin Nc, ((adFlow G d t b a : ℝ) : ℂ) • X (aCoord Nc j b) := by
  rw [rotPoly_X, ← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]
  have h1 : (∑ i : Fin 3,
      C ((ymMomContColorMat G d t (finSumFinEquiv (Sum.inl i)) (aCoord Nc j a) : ℝ) : ℂ) *
        X (finSumFinEquiv (Sum.inl i))) = 0 :=
    Finset.sum_eq_zero fun i _ => by
      change C ((ymMomContColorMat G d t (kCoord Nc i) (aCoord Nc j a) : ℝ) : ℂ) *
        (X (kCoord Nc i) : YmMomContPoly Nc) = 0
      simp [ymMomContColorMat_ka]
  rw [h1, zero_add, ← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type, Finset.sum_eq_single j]
  · refine Finset.sum_congr rfl fun b _ => ?_
    change C ((ymMomContColorMat G d t (aCoord Nc j b) (aCoord Nc j a) : ℝ) : ℂ) *
      X (aCoord Nc j b) = _
    rw [ymMomContColorMat_aa, if_pos rfl, smul_eq_C_mul]
  · intro l _ hl
    refine Finset.sum_eq_zero fun b _ => ?_
    change C ((ymMomContColorMat G d t (aCoord Nc l b) (aCoord Nc j a) : ℝ) : ℂ) *
      X (aCoord Nc l b) = 0
    rw [ymMomContColorMat_aa, if_neg hl, Complex.ofReal_zero, map_zero, zero_mul]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

private theorem rotPoly_ymMomContColor_crossForm {Nc : ℕ} (G : GaugeAlgebra Nc) (d : Fin Nc)
    (t : ℝ) (i : Fin 3) (a : Fin Nc) :
    rotPoly (ymMomContColorMat G d t) (crossForm Nc i a) =
      ∑ a' : Fin Nc, ((adFlow G d t a' a : ℝ) : ℂ) • crossForm Nc i a' := by
  simp only [crossForm, map_sum, map_smul, map_mul, rotPoly_ymMomContColor_X_k,
    rotPoly_ymMomContColor_X_a]
  have h1 : ∀ j l : Fin 3, ((levi i j l : ℝ) : ℂ) •
      ((X (kCoord Nc j) : YmMomContPoly Nc) *
        ∑ a' : Fin Nc, ((adFlow G d t a' a : ℝ) : ℂ) • X (aCoord Nc l a')) =
      ∑ a' : Fin Nc, ((adFlow G d t a' a : ℝ) : ℂ) •
        (((levi i j l : ℝ) : ℂ) • ((X (kCoord Nc j) : YmMomContPoly Nc) * X (aCoord Nc l a'))) := by
    intro j l
    rw [Finset.mul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun a' _ => ?_
    rw [mul_smul_comm, smul_comm]
  simp_rw [h1]
  have hswap : ∀ j : Fin 3, (∑ l : Fin 3, ∑ a' : Fin Nc, ((adFlow G d t a' a : ℝ) : ℂ) •
      (((levi i j l : ℝ) : ℂ) • ((X (kCoord Nc j) : YmMomContPoly Nc) * X (aCoord Nc l a')))) =
      ∑ a' : Fin Nc, ∑ l : Fin 3, ((adFlow G d t a' a : ℝ) : ℂ) •
        (((levi i j l : ℝ) : ℂ) • ((X (kCoord Nc j) : YmMomContPoly Nc) * X (aCoord Nc l a'))) :=
    fun _ => Finset.sum_comm
  simp_rw [hswap]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a' _ => ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.smul_sum]

private theorem rotPoly_ymMomContColor_commForm {Nc : ℕ} (G : GaugeAlgebra Nc) (g : ℝ)
    (d : Fin Nc) (t : ℝ) (i : Fin 3) (a : Fin Nc) :
    rotPoly (ymMomContColorMat G d t) (YangMillsMomCont.commForm Nc g G.f i a) =
      ∑ a' : Fin Nc, ((adFlow G d t a' a : ℝ) : ℂ) •
        YangMillsMomCont.commForm Nc g G.f i a' := by
  have hinner : ∀ j l : Fin 3,
      rotPoly (ymMomContColorMat G d t) (∑ b : Fin Nc, ∑ c : Fin Nc, ((G.f a b c : ℝ) : ℂ) •
          ((X (aCoord Nc j b) : YmMomContPoly Nc) * X (aCoord Nc l c))) =
        ∑ a' : Fin Nc, ((adFlow G d t a' a : ℝ) : ℂ) •
          (∑ b' : Fin Nc, ∑ c' : Fin Nc, ((G.f a' b' c' : ℝ) : ℂ) •
            ((X (aCoord Nc j b') : YmMomContPoly Nc) * X (aCoord Nc l c'))) := by
    intro j l
    simp only [map_sum, map_smul, map_mul, rotPoly_ymMomContColor_X_a]
    have hprod : ∀ b c : Fin Nc, ((G.f a b c : ℝ) : ℂ) •
        ((∑ b' : Fin Nc, ((adFlow G d t b' b : ℝ) : ℂ) • (X (aCoord Nc j b') : YmMomContPoly Nc)) *
          (∑ c' : Fin Nc, ((adFlow G d t c' c : ℝ) : ℂ) • (X (aCoord Nc l c') : YmMomContPoly Nc))) =
        ∑ b' : Fin Nc, ∑ c' : Fin Nc, ((G.f a b c * adFlow G d t b' b * adFlow G d t c' c : ℝ) : ℂ) •
          ((X (aCoord Nc j b') : YmMomContPoly Nc) * X (aCoord Nc l c')) := by
      intro b c
      rw [Finset.sum_mul, Finset.smul_sum]
      refine Finset.sum_congr rfl fun b' _ => ?_
      rw [Finset.mul_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun c' _ => ?_
      rw [smul_mul_assoc, mul_smul_comm, smul_smul, smul_smul]
      exact congrArg (fun z : ℂ => z • ((X (aCoord Nc j b') : YmMomContPoly Nc) * X (aCoord Nc l c')))
        (by push_cast; ring)
    simp_rw [hprod]
    have hswap1 : ∀ b : Fin Nc, (∑ c : Fin Nc, ∑ b' : Fin Nc, ∑ c' : Fin Nc,
          ((G.f a b c * adFlow G d t b' b * adFlow G d t c' c : ℝ) : ℂ) •
            ((X (aCoord Nc j b') : YmMomContPoly Nc) * X (aCoord Nc l c'))) =
        ∑ b' : Fin Nc, ∑ c' : Fin Nc, ∑ c : Fin Nc,
          ((G.f a b c * adFlow G d t b' b * adFlow G d t c' c : ℝ) : ℂ) •
            ((X (aCoord Nc j b') : YmMomContPoly Nc) * X (aCoord Nc l c')) := by
      intro b
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b' _ => Finset.sum_comm
    simp_rw [hswap1]
    rw [Finset.sum_comm]
    have hL : (∑ b' : Fin Nc, ∑ b : Fin Nc, ∑ c' : Fin Nc, ∑ c : Fin Nc,
          ((G.f a b c * adFlow G d t b' b * adFlow G d t c' c : ℝ) : ℂ) •
            ((X (aCoord Nc j b') : YmMomContPoly Nc) * X (aCoord Nc l c'))) =
        ∑ b' : Fin Nc, ∑ c' : Fin Nc,
          ((∑ b : Fin Nc, ∑ c : Fin Nc, G.f a b c * adFlow G d t b' b * adFlow G d t c' c : ℝ) : ℂ) •
            ((X (aCoord Nc j b') : YmMomContPoly Nc) * X (aCoord Nc l c')) := by
      refine Finset.sum_congr rfl fun b' _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c' _ => ?_
      have hs : (∑ x : Fin Nc, ∑ x_1 : Fin Nc,
            ((G.f a x x_1 * adFlow G d t b' x * adFlow G d t c' x_1 : ℝ) : ℂ) •
              ((X (aCoord Nc j b') : YmMomContPoly Nc) * X (aCoord Nc l c'))) =
          ((∑ b : Fin Nc, ∑ c : Fin Nc, G.f a b c * adFlow G d t b' b * adFlow G d t c' c : ℝ) : ℂ) •
            ((X (aCoord Nc j b') : YmMomContPoly Nc) * X (aCoord Nc l c')) := by
        simp_rw [← Finset.sum_smul]
        exact congrArg (fun z : ℂ => z • ((X (aCoord Nc j b') : YmMomContPoly Nc) * X (aCoord Nc l c')))
          (by push_cast; rfl)
      exact hs
    have hR : (∑ a' : Fin Nc, ((adFlow G d t a' a : ℝ) : ℂ) •
          ∑ b' : Fin Nc, ∑ c' : Fin Nc, ((G.f a' b' c' : ℝ) : ℂ) •
            ((X (aCoord Nc j b') : YmMomContPoly Nc) * X (aCoord Nc l c'))) =
        ∑ b' : Fin Nc, ∑ c' : Fin Nc,
          ((∑ a' : Fin Nc, adFlow G d t a' a * G.f a' b' c' : ℝ) : ℂ) •
            ((X (aCoord Nc j b') : YmMomContPoly Nc) * X (aCoord Nc l c')) := by
      have hs : ∀ a' : Fin Nc, ((adFlow G d t a' a : ℝ) : ℂ) •
            (∑ b' : Fin Nc, ∑ c' : Fin Nc, ((G.f a' b' c' : ℝ) : ℂ) •
              ((X (aCoord Nc j b') : YmMomContPoly Nc) * X (aCoord Nc l c'))) =
          ∑ b' : Fin Nc, ∑ c' : Fin Nc, ((adFlow G d t a' a * G.f a' b' c' : ℝ) : ℂ) •
            ((X (aCoord Nc j b') : YmMomContPoly Nc) * X (aCoord Nc l c')) := by
        intro a'
        simp_rw [Finset.smul_sum, smul_smul]
        refine Finset.sum_congr rfl fun b' _ => Finset.sum_congr rfl fun c' _ => ?_
        push_cast; rfl
      simp_rw [hs]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b' _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c' _ => ?_
      rw [← Finset.sum_smul]
      exact congrArg (fun z : ℂ => z • ((X (aCoord Nc j b') : YmMomContPoly Nc) * X (aCoord Nc l c')))
        (by push_cast; rfl)
    rw [hL, hR]
    refine Finset.sum_congr rfl fun b' _ => Finset.sum_congr rfl fun c' _ => ?_
    rw [adFlow_comm_f G d t a b' c']
  simp only [YangMillsMomCont.commForm, map_smul, map_sum, hinner]
  have hswap1 : ∀ j : Fin 3, (∑ l : Fin 3, ((levi i j l : ℝ) : ℂ) •
      (∑ a' : Fin Nc, ((adFlow G d t a' a : ℝ) : ℂ) •
        ∑ b' : Fin Nc, ∑ c' : Fin Nc, ((G.f a' b' c' : ℝ) : ℂ) •
          ((X (aCoord Nc j b') : YmMomContPoly Nc) * X (aCoord Nc l c')))) =
      ∑ a' : Fin Nc, ∑ l : Fin 3, ((adFlow G d t a' a : ℝ) : ℂ) • (((levi i j l : ℝ) : ℂ) •
        ∑ b' : Fin Nc, ∑ c' : Fin Nc, ((G.f a' b' c' : ℝ) : ℂ) •
          ((X (aCoord Nc j b') : YmMomContPoly Nc) * X (aCoord Nc l c'))) := by
    intro j
    have hs : ∀ l : Fin 3, ((levi i j l : ℝ) : ℂ) •
        (∑ a' : Fin Nc, ((adFlow G d t a' a : ℝ) : ℂ) •
          ∑ b' : Fin Nc, ∑ c' : Fin Nc, ((G.f a' b' c' : ℝ) : ℂ) •
            ((X (aCoord Nc j b') : YmMomContPoly Nc) * X (aCoord Nc l c'))) =
        ∑ a' : Fin Nc, ((adFlow G d t a' a : ℝ) : ℂ) • (((levi i j l : ℝ) : ℂ) •
          ∑ b' : Fin Nc, ∑ c' : Fin Nc, ((G.f a' b' c' : ℝ) : ℂ) •
            ((X (aCoord Nc j b') : YmMomContPoly Nc) * X (aCoord Nc l c'))) := by
      intro l
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun a' _ => smul_comm _ _ _
    rw [Finset.sum_congr rfl fun l _ => hs l, Finset.sum_comm]
  have hstep1 : (∑ j : Fin 3, ∑ l : Fin 3, ((levi i j l : ℝ) : ℂ) •
      ∑ a' : Fin Nc, ((adFlow G d t a' a : ℝ) : ℂ) •
        ∑ b' : Fin Nc, ∑ c' : Fin Nc, ((G.f a' b' c' : ℝ) : ℂ) •
          ((X (aCoord Nc j b') : YmMomContPoly Nc) * X (aCoord Nc l c'))) =
      ∑ j : Fin 3, ∑ a' : Fin Nc, ∑ l : Fin 3, ((adFlow G d t a' a : ℝ) : ℂ) •
        (((levi i j l : ℝ) : ℂ) • ∑ b' : Fin Nc, ∑ c' : Fin Nc, ((G.f a' b' c' : ℝ) : ℂ) •
          ((X (aCoord Nc j b') : YmMomContPoly Nc) * X (aCoord Nc l c'))) :=
    Finset.sum_congr rfl fun j _ => hswap1 j
  rw [hstep1, Finset.sum_comm, Finset.smul_sum]
  refine Finset.sum_congr rfl fun a' _ => ?_
  symm
  rw [smul_comm]
  congr 1
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.smul_sum]

private theorem momOp_rotPoly_ymMomCont {Nc : ℕ} (G : GaugeAlgebra Nc) (d : Fin Nc) (t : ℝ)
    (j : Fin 3) (a : Fin Nc) (p : YmMomContPoly Nc) :
    momOp (aCoord Nc j a) (rotPoly (ymMomContColorMat G d t) p) =
      ∑ b : Fin Nc, ((adFlow G d t a b : ℝ) : ℂ) •
        rotPoly (ymMomContColorMat G d t) (momOp (aCoord Nc j b) p) := by
  rw [momOp_rotPoly _ (ymMomContColorMat_mul_transpose G d t),
    ← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]
  have h1 : (∑ i : Fin 3, C ((ymMomContColorMat G d t (aCoord Nc j a) (kCoord Nc i) : ℝ) : ℂ) *
      rotPoly (ymMomContColorMat G d t) (momOp (kCoord Nc i) p)) = 0 :=
    Finset.sum_eq_zero fun i _ => by simp
  have h1' : (∑ i : Fin 3, C ((ymMomContColorMat G d t (aCoord Nc j a) (finSumFinEquiv (Sum.inl i)) : ℝ) : ℂ) *
      rotPoly (ymMomContColorMat G d t) (momOp (finSumFinEquiv (Sum.inl i)) p)) = 0 := h1
  rw [h1', zero_add, ← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type, Finset.sum_eq_single j]
  · refine Finset.sum_congr rfl fun b _ => ?_
    change C ((ymMomContColorMat G d t (aCoord Nc j a) (aCoord Nc j b) : ℝ) : ℂ) * _ = _
    rw [ymMomContColorMat_aa, if_pos rfl, smul_eq_C_mul]
    rfl
  · intro l _ hl
    refine Finset.sum_eq_zero fun b _ => ?_
    change C ((ymMomContColorMat G d t (aCoord Nc j a) (aCoord Nc l b) : ℝ) : ℂ) * _ = 0
    rw [ymMomContColorMat_aa, if_neg hl.symm, Complex.ofReal_zero, map_zero, zero_mul]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

private theorem hsq_collapse_orth {Nc : ℕ} (O : Matrix (Fin (3 + 3 * Nc)) (Fin (3 + 3 * Nc)) ℝ)
    (R : Matrix (Fin Nc) (Fin Nc) ℝ)
    (hM_orth : ∀ a1 a2 : Fin Nc, (∑ a : Fin Nc, R a1 a * R a2 a) = if a1 = a2 then 1 else 0)
    (F : Fin Nc → YmMomContPoly Nc) (p : YmMomContPoly Nc) :
    (∑ a : Fin Nc, (∑ a' : Fin Nc, ((R a' a : ℝ) : ℂ) • F a') *
        ((∑ a'' : Fin Nc, ((R a'' a : ℝ) : ℂ) • F a'') * rotPoly O p)) =
      ∑ a' : Fin Nc, F a' * (F a' * rotPoly O p) := by
  have h1 : ∀ a : Fin Nc, (∑ a' : Fin Nc, ((R a' a : ℝ) : ℂ) • F a') *
      ((∑ a'' : Fin Nc, ((R a'' a : ℝ) : ℂ) • F a'') * rotPoly O p) =
      ∑ a' : Fin Nc, ∑ a'' : Fin Nc, ((R a' a * R a'' a : ℝ) : ℂ) •
        (F a' * (F a'' * rotPoly O p)) := by
    intro a
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a' _ => ?_
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a'' _ => ?_
    rw [smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul]
    exact congrArg (fun z : ℂ => z • (F a' * (F a'' * rotPoly O p))) (by push_cast; rfl)
  have hs1 : (∑ a : Fin Nc, (∑ a' : Fin Nc, ((R a' a : ℝ) : ℂ) • F a') *
        ((∑ a'' : Fin Nc, ((R a'' a : ℝ) : ℂ) • F a'') * rotPoly O p)) =
      ∑ a' : Fin Nc, ∑ a : Fin Nc, ∑ a'' : Fin Nc, ((R a' a * R a'' a : ℝ) : ℂ) •
        (F a' * (F a'' * rotPoly O p)) := by
    rw [Finset.sum_congr rfl fun a _ => h1 a, Finset.sum_comm]
  have hs2 : ∀ a' : Fin Nc, (∑ a : Fin Nc, ∑ a'' : Fin Nc, ((R a' a * R a'' a : ℝ) : ℂ) •
        (F a' * (F a'' * rotPoly O p))) =
      F a' * (F a' * rotPoly O p) := by
    intro a'
    rw [Finset.sum_comm, Finset.sum_eq_single a']
    · simp_rw [← Finset.sum_smul]
      have hc : ((∑ x : Fin Nc, ((R a' x * R a' x : ℝ) : ℂ))) = 1 := by
        rw [← Complex.ofReal_sum, hM_orth a' a', if_pos rfl, Complex.ofReal_one]
      rw [hc, one_smul]
    · intro a'' _ ha''
      simp_rw [← Finset.sum_smul]
      have hc : ((∑ x : Fin Nc, ((R a' x * R a'' x : ℝ) : ℂ))) = 0 := by
        rw [← Complex.ofReal_sum, hM_orth a' a'', if_neg ha''.symm, Complex.ofReal_zero]
      rw [hc, zero_smul]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  rw [hs1, Finset.sum_congr rfl fun a' _ => hs2 a']

private theorem hmom_collapse_orth {Nc : ℕ} (G : GaugeAlgebra Nc) (d : Fin Nc) (t : ℝ)
    (hT_orth : ∀ b1 b2 : Fin Nc,
      (∑ a : Fin Nc, adFlow G d t a b1 * adFlow G d t a b2) = if b1 = b2 then 1 else 0)
    (j : Fin 3) (p : YmMomContPoly Nc) :
    (∑ a : Fin Nc, momOp (aCoord Nc j a) (momOp (aCoord Nc j a) (rotPoly (ymMomContColorMat G d t) p))) =
      rotPoly (ymMomContColorMat G d t) (∑ a : Fin Nc, momOp (aCoord Nc j a) (momOp (aCoord Nc j a) p)) := by
  have hstep : ∀ a : Fin Nc, momOp (aCoord Nc j a) (momOp (aCoord Nc j a) (rotPoly (ymMomContColorMat G d t) p)) =
      ∑ b1 : Fin Nc, ∑ b2 : Fin Nc, ((adFlow G d t a b1 * adFlow G d t a b2 : ℝ) : ℂ) •
        rotPoly (ymMomContColorMat G d t) (momOp (aCoord Nc j b1) (momOp (aCoord Nc j b2) p)) := by
    intro a
    rw [momOp_rotPoly_ymMomCont G d t j a p, map_sum]
    have hstep_inner : (∑ b2 : Fin Nc, momOp (aCoord Nc j a)
          (((adFlow G d t a b2 : ℝ) : ℂ) • rotPoly (ymMomContColorMat G d t) (momOp (aCoord Nc j b2) p))) =
        ∑ b2 : Fin Nc, ∑ b1 : Fin Nc, ((adFlow G d t a b1 * adFlow G d t a b2 : ℝ) : ℂ) •
          rotPoly (ymMomContColorMat G d t) (momOp (aCoord Nc j b1) (momOp (aCoord Nc j b2) p)) := by
      refine Finset.sum_congr rfl fun b2 _ => ?_
      rw [LinearMap.map_smul, momOp_rotPoly_ymMomCont G d t j a, Finset.smul_sum]
      refine Finset.sum_congr rfl fun b1 _ => ?_
      have hscalar : ((adFlow G d t a b2 : ℝ) : ℂ) * ((adFlow G d t a b1 : ℝ) : ℂ) =
          ((adFlow G d t a b1 * adFlow G d t a b2 : ℝ) : ℂ) := by
        push_cast; ring
      rw [smul_smul, hscalar]
    rw [hstep_inner, Finset.sum_comm]
  have hs1 : (∑ a : Fin Nc, momOp (aCoord Nc j a) (momOp (aCoord Nc j a) (rotPoly (ymMomContColorMat G d t) p))) =
      ∑ b1 : Fin Nc, ∑ a : Fin Nc, ∑ b2 : Fin Nc, ((adFlow G d t a b1 * adFlow G d t a b2 : ℝ) : ℂ) •
        rotPoly (ymMomContColorMat G d t) (momOp (aCoord Nc j b1) (momOp (aCoord Nc j b2) p)) := by
    rw [Finset.sum_congr rfl fun a _ => hstep a, Finset.sum_comm]
  have hs2 : ∀ b1 : Fin Nc, (∑ a : Fin Nc, ∑ b2 : Fin Nc,
        ((adFlow G d t a b1 * adFlow G d t a b2 : ℝ) : ℂ) •
          rotPoly (ymMomContColorMat G d t) (momOp (aCoord Nc j b1) (momOp (aCoord Nc j b2) p))) =
      rotPoly (ymMomContColorMat G d t) (momOp (aCoord Nc j b1) (momOp (aCoord Nc j b1) p)) := by
    intro b1
    rw [Finset.sum_comm, Finset.sum_eq_single b1]
    · simp_rw [← Finset.sum_smul]
      have hc : ((∑ x : Fin Nc, ((adFlow G d t x b1 * adFlow G d t x b1 : ℝ) : ℂ))) = 1 := by
        rw [← Complex.ofReal_sum, hT_orth b1 b1, if_pos rfl, Complex.ofReal_one]
      rw [hc, one_smul]
    · intro b2 _ hb2
      simp_rw [← Finset.sum_smul]
      have hc : ((∑ x : Fin Nc, ((adFlow G d t x b1 * adFlow G d t x b2 : ℝ) : ℂ))) = 0 := by
        rw [← Complex.ofReal_sum, hT_orth b1 b2, if_neg hb2.symm, Complex.ofReal_zero]
      rw [hc, zero_smul]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  rw [hs1, Finset.sum_congr rfl fun b1 _ => hs2 b1, ← map_sum]

theorem rotPoly_ymMomContHamPoly {Nc : ℕ} (G : GaugeAlgebra Nc) (g : ℝ) (d : Fin Nc) (t : ℝ)
    (p : YmMomContPoly Nc) :
    rotPoly (ymMomContColorMat G d t) (ymMomContHamPoly G g p) =
      ymMomContHamPoly G g (rotPoly (ymMomContColorMat G d t) p) := by
  have hT_orth : ∀ b1 b2 : Fin Nc,
      (∑ a : Fin Nc, adFlow G d t a b1 * adFlow G d t a b2) = if b1 = b2 then 1 else 0 :=
    fun b1 b2 => by
      simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using
        congrFun (congrFun (adFlow_transpose_mul G d t) b1) b2
  have hM_orth : ∀ a1 a2 : Fin Nc,
      (∑ a : Fin Nc, adFlow G d t a1 a * adFlow G d t a2 a) = if a1 = a2 then 1 else 0 :=
    fun a1 a2 => by
      simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using
        congrFun (congrFun (adFlow_mul_transpose G d t) a1) a2
  have hmom : (∑ q : Fin 3 × Fin Nc, momOp (aCoord Nc q.1 q.2)
        (momOp (aCoord Nc q.1 q.2) (rotPoly (ymMomContColorMat G d t) p))) =
      rotPoly (ymMomContColorMat G d t)
        (∑ q : Fin 3 × Fin Nc, momOp (aCoord Nc q.1 q.2) (momOp (aCoord Nc q.1 q.2) p)) := by
    rw [Fintype.sum_prod_type]
    have hsum_j : (∑ x : Fin 3, ∑ y : Fin Nc, momOp (aCoord Nc x y)
          (momOp (aCoord Nc x y) (rotPoly (ymMomContColorMat G d t) p))) =
        ∑ x : Fin 3, rotPoly (ymMomContColorMat G d t)
          (∑ y : Fin Nc, momOp (aCoord Nc x y) (momOp (aCoord Nc x y) p)) :=
      Finset.sum_congr rfl fun j _ => hmom_collapse_orth G d t hT_orth j p
    rw [hsum_j, ← map_sum]
    exact congrArg (rotPoly (ymMomContColorMat G d t))
      (Fintype.sum_prod_type (fun q : Fin 3 × Fin Nc =>
        momOp (aCoord Nc q.1 q.2) (momOp (aCoord Nc q.1 q.2) p))).symm
  have hcross_i : ∀ i : Fin 3,
      (∑ a : Fin Nc, mulOp (crossForm Nc i a) (mulOp (crossForm Nc i a) (rotPoly (ymMomContColorMat G d t) p))) =
        rotPoly (ymMomContColorMat G d t) (∑ a : Fin Nc, mulOp (crossForm Nc i a) (mulOp (crossForm Nc i a) p)) := by
    intro i
    simp only [mulOp_apply]
    have hR : rotPoly (ymMomContColorMat G d t) (∑ a : Fin Nc, crossForm Nc i a * (crossForm Nc i a * p)) =
        ∑ a : Fin Nc,
          (∑ a' : Fin Nc, ((adFlow G d t a' a : ℝ) : ℂ) • crossForm Nc i a') *
            ((∑ a'' : Fin Nc, ((adFlow G d t a'' a : ℝ) : ℂ) • crossForm Nc i a'') *
              rotPoly (ymMomContColorMat G d t) p) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [map_mul, map_mul, rotPoly_ymMomContColor_crossForm]
    exact (hsq_collapse_orth (ymMomContColorMat G d t) (adFlow G d t) hM_orth (crossForm Nc i) p).symm.trans hR.symm
  have hcross : (∑ q : Fin 3 × Fin Nc, mulOp (crossForm Nc q.1 q.2)
        (mulOp (crossForm Nc q.1 q.2) (rotPoly (ymMomContColorMat G d t) p))) =
      rotPoly (ymMomContColorMat G d t)
        (∑ q : Fin 3 × Fin Nc, mulOp (crossForm Nc q.1 q.2) (mulOp (crossForm Nc q.1 q.2) p)) := by
    rw [Fintype.sum_prod_type, Finset.sum_congr rfl fun i _ => hcross_i i, ← map_sum]
    exact congrArg (rotPoly (ymMomContColorMat G d t))
      (Fintype.sum_prod_type (fun q : Fin 3 × Fin Nc =>
        mulOp (crossForm Nc q.1 q.2) (mulOp (crossForm Nc q.1 q.2) p))).symm
  have hcomm_i : ∀ i : Fin 3,
      (∑ a : Fin Nc, mulOp (YangMillsMomCont.commForm Nc g G.f i a)
          (mulOp (YangMillsMomCont.commForm Nc g G.f i a) (rotPoly (ymMomContColorMat G d t) p))) =
        rotPoly (ymMomContColorMat G d t)
          (∑ a : Fin Nc, mulOp (YangMillsMomCont.commForm Nc g G.f i a)
            (mulOp (YangMillsMomCont.commForm Nc g G.f i a) p)) := by
    intro i
    simp only [mulOp_apply]
    have hR : rotPoly (ymMomContColorMat G d t)
          (∑ a : Fin Nc, YangMillsMomCont.commForm Nc g G.f i a *
            (YangMillsMomCont.commForm Nc g G.f i a * p)) =
        ∑ a : Fin Nc,
          (∑ a' : Fin Nc, ((adFlow G d t a' a : ℝ) : ℂ) • YangMillsMomCont.commForm Nc g G.f i a') *
            ((∑ a'' : Fin Nc, ((adFlow G d t a'' a : ℝ) : ℂ) • YangMillsMomCont.commForm Nc g G.f i a'') *
              rotPoly (ymMomContColorMat G d t) p) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [map_mul, map_mul, rotPoly_ymMomContColor_commForm]
    exact (hsq_collapse_orth (ymMomContColorMat G d t) (adFlow G d t) hM_orth
      (YangMillsMomCont.commForm Nc g G.f i) p).symm.trans hR.symm
  have hcomm : (∑ q : Fin 3 × Fin Nc, mulOp (YangMillsMomCont.commForm Nc g G.f q.1 q.2)
        (mulOp (YangMillsMomCont.commForm Nc g G.f q.1 q.2) (rotPoly (ymMomContColorMat G d t) p))) =
      rotPoly (ymMomContColorMat G d t)
        (∑ q : Fin 3 × Fin Nc, mulOp (YangMillsMomCont.commForm Nc g G.f q.1 q.2)
          (mulOp (YangMillsMomCont.commForm Nc g G.f q.1 q.2) p)) := by
    rw [Fintype.sum_prod_type, Finset.sum_congr rfl fun i _ => hcomm_i i, ← map_sum]
    exact congrArg (rotPoly (ymMomContColorMat G d t))
      (Fintype.sum_prod_type (fun q : Fin 3 × Fin Nc =>
        mulOp (YangMillsMomCont.commForm Nc g G.f q.1 q.2)
          (mulOp (YangMillsMomCont.commForm Nc g G.f q.1 q.2) p))).symm
  simp only [ymMomContHamPoly, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.sum_apply,
    Module.End.mul_apply, map_smul, map_add]
  have hmom' : (∑ q : Fin 3 × Fin Nc, momOp (aCoord Nc q.1 q.2)
        (momOp (aCoord Nc q.1 q.2) (rotPoly (ymMomContColorMat G d t) p))) =
      rotPoly (ymMomContColorMat G d t)
        (∑ q : Fin 3 × Fin Nc, momOp (aCoord Nc q.1 q.2) (momOp (aCoord Nc q.1 q.2) p)) := hmom
  have hcross' : (∑ q : Fin 3 × Fin Nc, mulOp (crossForm Nc q.1 q.2)
        (mulOp (crossForm Nc q.1 q.2) (rotPoly (ymMomContColorMat G d t) p))) =
      rotPoly (ymMomContColorMat G d t)
        (∑ q : Fin 3 × Fin Nc, mulOp (crossForm Nc q.1 q.2) (mulOp (crossForm Nc q.1 q.2) p)) := hcross
  have hcomm' : (∑ q : Fin 3 × Fin Nc, mulOp (YangMillsMomCont.commForm Nc g G.f q.1 q.2)
        (mulOp (YangMillsMomCont.commForm Nc g G.f q.1 q.2) (rotPoly (ymMomContColorMat G d t) p))) =
      rotPoly (ymMomContColorMat G d t)
        (∑ q : Fin 3 × Fin Nc, mulOp (YangMillsMomCont.commForm Nc g G.f q.1 q.2)
          (mulOp (YangMillsMomCont.commForm Nc g G.f q.1 q.2) p)) := hcomm
  rw [← hmom', ← hcross', ← hcomm']

/-- Positive symmetric operator of `ymMomContModel Nc g fabc` on `L²(ℝ³_k × ℝ^{3 Nc}_A)`. -/
def ymMomContPosSymOp (Nc : ℕ) (g : ℝ) (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) :
    PosSymOp (L2dSpace (3 + 3 * Nc)).carrier where
  dom := polyGaussCore (d := 3 + 3 * Nc)
  op := (ymMomContModel Nc g fabc).innerHam
  sym := ymMomCont_inner_symmetric Nc g fabc
  pos := ymMomCont_inner_nonneg Nc g fabc

/-- Inner Friedrichs self-adjoint operator for `ymMomContModel Nc g fabc`. -/
def ymMomContInnerFriedrichsUSA (Nc : ℕ) (g : ℝ) (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) :
    UnboundedSelfAdjoint (L2d (3 + 3 * Nc)) :=
  friedrichsUSA (ymMomContPosSymOp Nc g fabc) polyGaussCore_dense

/-- Outer Friedrichs self-adjoint operator `(dΓ(h_QYM^cont))_F` on bosonic Fock space. -/
def ymMomContOuterFriedrichsUSA (Nc : ℕ) (g : ℝ) (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) :
    UnboundedSelfAdjoint (hbosonicFock (L2dSpace (3 + 3 * Nc))) :=
  hbosonicFriedrichsUSA (ymMomContPosSymOp Nc g fabc) polyGaussCore_dense

/-- Outer unitary `SU(N)` colour-rotation flow `Γ(ymMomContColorFlowOp G d t)`. -/
def ymMomContOuterColorFlowOp {Nc : ℕ} (G : GaugeAlgebra Nc) (d : Fin Nc) (t : ℝ) :
    hbosonicFock (L2dSpace (3 + 3 * Nc)) ≃ₗᵢ[ℂ] hbosonicFock (L2dSpace (3 + 3 * Nc)) :=
  gammaBosonicEquiv (L2dSpace (3 + 3 * Nc)) (ymMomContColorFlowOp G d t)

theorem ymMomContColorFlowOp_mem_core {Nc : ℕ} (G : GaugeAlgebra Nc) (d : Fin Nc) (t : ℝ)
    (v : polyGaussCore (d := 3 + 3 * Nc)) :
    ymMomContColorFlowOp G d t (v : L2d (3 + 3 * Nc)) ∈ polyGaussCore (d := 3 + 3 * Nc) := by
  obtain ⟨p, hp⟩ := v.2
  have hp' : (v : L2d (3 + 3 * Nc)) = pgLp p := hp.symm
  rw [hp', ymMomContColorFlowOp_pgLp]
  exact pgLp_mem_core _

theorem ymMomContColorFlowOp_symm_mem_core {Nc : ℕ} (G : GaugeAlgebra Nc) (d : Fin Nc) (t : ℝ)
    (v : polyGaussCore (d := 3 + 3 * Nc)) :
    (ymMomContColorFlowOp G d t).symm (v : L2d (3 + 3 * Nc)) ∈ polyGaussCore (d := 3 + 3 * Nc) := by
  obtain ⟨p, hp⟩ := v.2
  have hp' : (v : L2d (3 + 3 * Nc)) = pgLp p := hp.symm
  rw [hp']
  change parityL2 (ymMomContColorMat_transpose_mul G d (-t)) (pgLp p) ∈ polyGaussCore (d := 3 + 3 * Nc)
  rw [parityL2_pgLp]
  exact pgLp_mem_core _

private theorem ymMomContColorFlowOp_comm_innerHam_pgLp {Nc : ℕ} (G : GaugeAlgebra Nc) (g : ℝ)
    (d : Fin Nc) (t : ℝ) (p : YmMomContPoly Nc) :
    ymMomContColorFlowOp G d t
        ((ymMomContModel Nc g G.f).innerHam ⟨pgLp p, pgLp_mem_core p⟩) =
      (ymMomContModel Nc g G.f).innerHam
        ⟨pgLp (rotPoly (ymMomContColorMat G d t) p), pgLp_mem_core _⟩ := by
  rw [ymMomContModel_innerHam_pgLp, ymMomContColorFlowOp_pgLp,
    ymMomContModel_innerHam_pgLp, rotPoly_ymMomContHamPoly]

theorem ymMomContColorFlowOp_comm_innerHam {Nc : ℕ} (G : GaugeAlgebra Nc) (g : ℝ) (d : Fin Nc)
    (t : ℝ) (v : polyGaussCore (d := 3 + 3 * Nc)) :
    ymMomContColorFlowOp G d t ((ymMomContModel Nc g G.f).innerHam v) =
      (ymMomContModel Nc g G.f).innerHam
        ⟨ymMomContColorFlowOp G d t (v : L2d (3 + 3 * Nc)), ymMomContColorFlowOp_mem_core G d t v⟩ := by
  obtain ⟨p, hp⟩ := v.2
  have hv1 : (v : L2d (3 + 3 * Nc)) = pgLp p := hp.symm
  have hv : v = ⟨pgLp p, pgLp_mem_core p⟩ := Subtype.ext hv1
  have hL : ymMomContColorFlowOp G d t ((ymMomContModel Nc g G.f).innerHam v) =
      ymMomContColorFlowOp G d t ((ymMomContModel Nc g G.f).innerHam ⟨pgLp p, pgLp_mem_core p⟩) :=
    congrArg (fun u : polyGaussCore (d := 3 + 3 * Nc) =>
      ymMomContColorFlowOp G d t ((ymMomContModel Nc g G.f).innerHam u)) hv
  have hpg : ymMomContColorFlowOp G d t (v : L2d (3 + 3 * Nc)) =
      pgLp (rotPoly (ymMomContColorMat G d t) p) :=
    (congrArg (ymMomContColorFlowOp G d t) hv1).trans (ymMomContColorFlowOp_pgLp G d t p)
  have hR : (ymMomContModel Nc g G.f).innerHam
        ⟨ymMomContColorFlowOp G d t (v : L2d (3 + 3 * Nc)), ymMomContColorFlowOp_mem_core G d t v⟩ =
      (ymMomContModel Nc g G.f).innerHam
        ⟨pgLp (rotPoly (ymMomContColorMat G d t) p), pgLp_mem_core _⟩ :=
    congrArg (ymMomContModel Nc g G.f).innerHam (Subtype.ext hpg)
  exact hL.trans ((ymMomContColorFlowOp_comm_innerHam_pgLp G g d t p).trans hR.symm)

/-- **Unconditional `SU(N)` colour-rotation commutation with the inner and outer Friedrichs Stone
flows of `ymMomContModel`**: for every `N`, every `G : GaugeAlgebra Nc`, `d : Fin Nc`, and `t, s : ℝ`,
the global `SU(N)` colour rotation commutes unconditionally with `exp(-i s (h_QYM^cont)_F)` and
`exp(-i s (dΓ(h_QYM^cont))_F)`. -/
theorem ymMomContColorFlowOp_comm_stoneFlows {Nc : ℕ} (G : GaugeAlgebra Nc) (g : ℝ) (d : Fin Nc)
    (t : ℝ) :
    (∀ s : ℝ,
      (ymMomContColorFlowOp G d t).toLinearIsometry.toContinuousLinearMap.comp
          ((ymMomContInnerFriedrichsUSA Nc g G.f).stoneU s) =
        ((ymMomContInnerFriedrichsUSA Nc g G.f).stoneU s).comp
          (ymMomContColorFlowOp G d t).toLinearIsometry.toContinuousLinearMap) ∧
    (∀ s : ℝ,
      (ymMomContOuterColorFlowOp G d t).toLinearIsometry.toContinuousLinearMap.comp
          ((ymMomContOuterFriedrichsUSA Nc g G.f).stoneU s) =
        ((ymMomContOuterFriedrichsUSA Nc g G.f).stoneU s).comp
          (ymMomContOuterColorFlowOp G d t).toLinearIsometry.toContinuousLinearMap) :=
  unitary_comm_friedrichsStoneFlow_of_core (ymMomContPosSymOp Nc g G.f) polyGaussCore_dense
    (ymMomCont_inner_esa Nc g G.f) (ymMomContColorFlowOp G d t)
    (ymMomContColorFlowOp_mem_core G d t) (ymMomContColorFlowOp_symm_mem_core G d t)
    (ymMomContColorFlowOp_comm_innerHam G g d t)

theorem ymMomContColorFlowOp_comm_innerStoneFlow {Nc : ℕ} (G : GaugeAlgebra Nc) (g : ℝ)
    (d : Fin Nc) (t s : ℝ) :
    (ymMomContColorFlowOp G d t).toLinearIsometry.toContinuousLinearMap.comp
        ((ymMomContInnerFriedrichsUSA Nc g G.f).stoneU s) =
      ((ymMomContInnerFriedrichsUSA Nc g G.f).stoneU s).comp
        (ymMomContColorFlowOp G d t).toLinearIsometry.toContinuousLinearMap :=
  (ymMomContColorFlowOp_comm_stoneFlows G g d t).1 s

theorem ymMomContOuterColorFlowOp_comm_outerStoneFlow {Nc : ℕ} (G : GaugeAlgebra Nc) (g : ℝ)
    (d : Fin Nc) (t s : ℝ) :
    (ymMomContOuterColorFlowOp G d t).toLinearIsometry.toContinuousLinearMap.comp
        ((ymMomContOuterFriedrichsUSA Nc g G.f).stoneU s) =
      ((ymMomContOuterFriedrichsUSA Nc g G.f).stoneU s).comp
        (ymMomContOuterColorFlowOp G d t).toLinearIsometry.toContinuousLinearMap :=
  (ymMomContColorFlowOp_comm_stoneFlows G g d t).2 s

/-- Gauge invariance of the normalized ground Gaussian state `pgLp 1` under `ymMomContColorFlowOp`
(contrast with `book.tex:2288–2320`'s Dirac non-normalizability of full pointwise gauge orbits). -/
theorem ymMomCont_pgLp_one_invariant {Nc : ℕ} (G : GaugeAlgebra Nc) (d : Fin Nc) (t : ℝ) :
    ymMomContColorFlowOp G d t (pgLp (1 : YmMomContPoly Nc)) = pgLp (1 : YmMomContPoly Nc) := by
  rw [ymMomContColorFlowOp_pgLp, map_one]

/-- The empty outer Fock vacuum on `hbosonicFock (L2dSpace (3 + 3 * Nc))`. -/
def ymMomContOuterVacuum (Nc : ℕ) : hbosonicFock (L2dSpace (3 + 3 * Nc)) :=
  lp.single (E := fun n => ↥(sector (cbosonicProj (L2dSpace (3 + 3 * Nc)) n))) 2 0
    ⟨sectorEmb (L2dSpace (3 + 3 * Nc)) 0 (1 : ℂ),
      (mem_cbosonicSector_iff (L2dSpace (3 + 3 * Nc)) 0).mpr fun σ => by
        rw [Subsingleton.elim σ 1, (cpermRep (L2dSpace (3 + 3 * Nc)) 0).act_one]⟩

/-- Invariance of the empty outer Fock vacuum `ymMomContOuterVacuum Nc` under `Γ(U(t))`. -/
theorem ymMomCont_outerVac_invariant {Nc : ℕ} (G : GaugeAlgebra Nc) (d : Fin Nc) (t : ℝ) :
    ymMomContOuterColorFlowOp G d t (ymMomContOuterVacuum Nc) =
      ymMomContOuterVacuum Nc := by
  refine lp.ext (funext fun n => Subtype.ext ?_)
  change gammaSectorCLM (L2dSpace (3 + 3 * Nc)) _ _ n
      ((ymMomContOuterVacuum Nc n :
        ↥(sector (cbosonicProj (L2dSpace (3 + 3 * Nc)) n))) :
        fockSector (L2dSpace (3 + 3 * Nc)) n) = _
  by_cases hn : n = 0
  · subst hn
    have hv : ((ymMomContOuterVacuum Nc 0 :
          ↥(sector (cbosonicProj (L2dSpace (3 + 3 * Nc)) 0))) :
          fockSector (L2dSpace (3 + 3 * Nc)) 0) =
        sectorEmb (L2dSpace (3 + 3 * Nc)) 0 (1 : ℂ) := by
      simp [ymMomContOuterVacuum]
    rw [hv, gammaSectorCLM_coe]
    change sectorEmb (L2dSpace (3 + 3 * Nc)) 0 (LinearIsometry.id (1 : ℂ)) = _
    exact hv.symm
  · have hv : ((ymMomContOuterVacuum Nc n :
          ↥(sector (cbosonicProj (L2dSpace (3 + 3 * Nc)) n))) :
          fockSector (L2dSpace (3 + 3 * Nc)) n) = 0 := by
      simp [ymMomContOuterVacuum, hn]
    rw [hv, map_zero]

/-- **Main arbitrary-`SU(N)` (`N ≥ 2`) continuous-momentum nested-Fock theorem**:
combining `suNGaugeAlgebra N hN`, non-abelian `suNFabc_nonabelian`, exact BRST nilpotency +
`[Ω, H] = 0`, positive one-particle & outer Fock gap, unconditional inner & outer colour-flow
Stone commutation, and gauge-invariant expectation values (`book.tex:2203–2545` incomplete
unconstrained Weyl-gauge doctrine). -/
theorem suNMomCont_gauge_invariant_mass_gap (N : ℕ) (hN : 2 ≤ N) {g : ℝ} (hg : g ≠ 0) :
    let G := suNGaugeAlgebra N hN
    (∃ a b c : Fin (N ^ 2 - 1),
      0 < ymMomContGap g G.f a b c ∧
      (∀ ψ : polyGaussCore (d := 3 + 3 * (N ^ 2 - 1)),
        ymMomContGap g G.f a b c * ‖ψ.1‖ ^ 2 ≤
          quadForm (ymMomContModel (N ^ 2 - 1) g G.f).innerHam ψ) ∧
      (∀ x : FockStatistics.hbosonicFockDom (L2dSpace (3 + 3 * (N ^ 2 - 1))) polyGaussCore,
        (x : FockStatistics.hbosonicFock (L2dSpace (3 + 3 * (N ^ 2 - 1)))) 0 = 0 →
        ymMomContGap g G.f a b c *
            ‖(x : FockStatistics.hbosonicFock (L2dSpace (3 + 3 * (N ^ 2 - 1))))‖ ^ 2 ≤
          quadForm (ymMomContModel (N ^ 2 - 1) g G.f).outerHam x)) ∧
    ymMomContOmega G * ymMomContOmega G = 0 ∧
    ymMomContOmega G * ymMomContH G g = ymMomContH G g * ymMomContOmega G ∧
    (∀ d : Fin (N ^ 2 - 1), ∀ t s : ℝ,
      (ymMomContColorFlowOp G d t).toLinearIsometry.toContinuousLinearMap.comp
          ((ymMomContInnerFriedrichsUSA (N ^ 2 - 1) g G.f).stoneU s) =
        ((ymMomContInnerFriedrichsUSA (N ^ 2 - 1) g G.f).stoneU s).comp
          (ymMomContColorFlowOp G d t).toLinearIsometry.toContinuousLinearMap) ∧
    (∀ d : Fin (N ^ 2 - 1), ∀ t s : ℝ,
      (ymMomContOuterColorFlowOp G d t).toLinearIsometry.toContinuousLinearMap.comp
          ((ymMomContOuterFriedrichsUSA (N ^ 2 - 1) g G.f).stoneU s) =
        ((ymMomContOuterFriedrichsUSA (N ^ 2 - 1) g G.f).stoneU s).comp
          (ymMomContOuterColorFlowOp G d t).toLinearIsometry.toContinuousLinearMap) := by
  dsimp only
  let G := suNGaugeAlgebra N hN
  refine ⟨?_, ymMomContOmega_nilpotent G, ymMomContOmega_comm_H G g,
    fun d t s => ymMomContColorFlowOp_comm_innerStoneFlow G g d t s,
    fun d t s => ymMomContOuterColorFlowOp_comm_outerStoneFlow G g d t s⟩
  obtain ⟨a, b, c, hne⟩ := suNFabc_nonabelian N hN
  have hne' : G.f a b c ≠ G.f a c b := hne
  exact ⟨a, b, c, ymMomContGap_pos hg hne',
    ymMomCont_inner_gap (N ^ 2 - 1) hg G.f hne',
    ymMomCont_outer_gap (N ^ 2 - 1) hg G.f hne'⟩

end
end BookProof.YangMillsSUNSymmetry
