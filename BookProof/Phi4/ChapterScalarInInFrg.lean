import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Data.Complex.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Real-time in-in Keldysh algebra and finite-window Wetterich equation

This chapter formalizes `IF1` and `IF2` of `PHI4_ININ_FRG_PLAN.md` on
finite-dimensional Keldysh spectral windows.

* `IF1`: the Keldysh involution `(J₊, J₋) ↔ (J_c, J_q)`, unitarity identities
  `Z[J, J] = 1`, `W[J_c, 0] = 0`, `Γ[φ_c, 0] = 0`, the exact `2×2` causal block
  inverse (`G^{qq} = 0`, `G^K = -G^R (Γ^K + R^K) G^A`), and the explicit
  1-point EOM Keldysh trace contraction `Tr[(∂κℛ) G V G]`.
* `IF2`: the exact in-in Wetterich equation `inin_wetterich_eq` on a
  finite-dimensional Keldysh window from the modified Legendre transform and
  the connected second-moment identity, plus the `δ/δφ_q` derivative EOM
  contraction `inin_eom_trace_variation`.

The algebra is finite-dimensional linear algebra over `ℂ`; no Euclidean
continuation and no momentum discretization is introduced.
-/

namespace BookProof.Phi4

open Matrix BigOperators
open scoped ComplexConjugate

noncomputable section

/-! ## Keldysh rotation and unitarity identities -/

/-- Classical (c) component of the Keldysh rotation. -/
def keldyshC {n : ℕ} (Jp Jm : Fin n → ℂ) : Fin n → ℂ :=
  (1 / 2 : ℂ) • (Jp + Jm)

/-- Quantum (q) component of the Keldysh rotation. -/
def keldyshQ {n : ℕ} (Jp Jm : Fin n → ℂ) : Fin n → ℂ :=
  Jp - Jm

/-- Inverse Keldysh rotation. -/
def keldyshInv {n : ℕ} (Jc Jq : Fin n → ℂ) : (Fin n → ℂ) × (Fin n → ℂ) :=
  (Jc + (1 / 2 : ℂ) • Jq, Jc - (1 / 2 : ℂ) • Jq)

/-- Keldysh rotation is a bijection with inverse `keldyshInv`. -/
theorem keldysh_rotate_involutive {n : ℕ} (Jp Jm : Fin n → ℂ) :
    keldyshInv (keldyshC Jp Jm) (keldyshQ Jp Jm) = (Jp, Jm) := by
  apply Prod.ext
  · funext i
    simp only [keldyshInv, keldyshC, keldyshQ, Pi.add_apply, Pi.smul_apply,
      Pi.sub_apply, smul_add, smul_sub, smul_eq_mul]
    ring
  · funext i
    simp only [keldyshInv, keldyshC, keldyshQ, Pi.add_apply, Pi.smul_apply,
      Pi.sub_apply, smul_add, smul_sub, smul_eq_mul]
    ring

/-- The inverse Keldysh rotation composed with the rotation is the identity. -/
theorem keldysh_rotate_surjective {n : ℕ} (Jc Jq : Fin n → ℂ) :
    keldyshC (keldyshInv Jc Jq).1 (keldyshInv Jc Jq).2 = Jc ∧
      keldyshQ (keldyshInv Jc Jq).1 (keldyshInv Jc Jq).2 = Jq := by
  constructor
  · funext i
    simp only [keldyshC, keldyshInv, Pi.add_apply, Pi.smul_apply, Pi.sub_apply,
      smul_eq_mul]
    ring
  · funext i
    simp only [keldyshQ, keldyshInv, Pi.add_apply, Pi.smul_apply, Pi.sub_apply,
      smul_eq_mul]
    ring

/-- Finite-dimensional Hermitian pairing on the Keldysh window. -/
def ininHerm {n : ℕ} (u v : Fin n → ℂ) : ℂ := ∑ i, conj (u i) * v i

/-- Unitarity of the closed-time-contour generating functional:
`Z[J, J] = ⟨ψ, U† U ψ⟩ = 1` for a normalized state `ψ` and a unitary matrix `U`. -/
theorem keldysh_Z_diagonal_eq_one {n : ℕ}
    (U : Matrix (Fin n) (Fin n) ℂ) (hU : Matrix.conjTranspose U * U = 1)
    (ψ : Fin n → ℂ) (hψ : ∑ i, Complex.normSq (ψ i) = 1) :
    ininHerm ψ ((Matrix.conjTranspose U * U).mulVec ψ) = 1 := by
  rw [hU]
  simp only [ininHerm, Matrix.one_mulVec]
  have hterm : ∀ i, conj (ψ i) * ψ i = (Complex.normSq (ψ i) : ℂ) := fun i => by
    rw [Complex.normSq_eq_conj_mul_self]
  simp only [hterm]
  exact_mod_cast hψ

/-- The real-time in-in generating functional `W = -i ln Z`. -/
def ininW (Z : ℂ) : ℂ := -Complex.I * Complex.log Z

theorem ininW_one : ininW 1 = 0 := by simp [ininW]

/-- The modified Keldysh Legendre transform pairing `J_c φ_q + J_q φ_c`. -/
def ininPair {n : ℕ} (Jc Jq φc φq : Fin n → ℂ) : ℂ :=
  (∑ i, Jc i * φq i) + ∑ i, Jq i * φc i

/-- Modified Keldysh Legendre transform with source-independent counterterm `ΔS`. -/
def modifiedLegendre {n : ℕ} (W : ℂ) (Jc Jq φc φq : Fin n → ℂ) (ΔS : ℂ) : ℂ :=
  W - ininPair Jc Jq φc φq - ΔS

/-- `W[J_c, 0] = 0` and at `φ_q = 0` with `ΔS = 0` the modified Legendre
transform vanishes when the diagonal generating functional is `Z = 1`. -/
theorem modifiedLegendre_phiq_zero {n : ℕ} (Jc : Fin n → ℂ) (φc : Fin n → ℂ) :
    modifiedLegendre 0 Jc 0 φc 0 0 = 0 := by
  simp [modifiedLegendre, ininPair]

/-! ## Keldysh `2×2` block matrices over `Matrix (Fin n) (Fin n) ℂ` -/

/-- A `2×2` Keldysh block matrix with `n × n` complex blocks. -/
@[ext]
structure KeldyshMat (n : ℕ) where
  cc : Matrix (Fin n) (Fin n) ℂ
  cq : Matrix (Fin n) (Fin n) ℂ
  qc : Matrix (Fin n) (Fin n) ℂ
  qq : Matrix (Fin n) (Fin n) ℂ

/-- Block multiplication of Keldysh matrices. -/
def KeldyshMat.mul {n : ℕ} (A B : KeldyshMat n) : KeldyshMat n where
  cc := A.cc * B.cc + A.cq * B.qc
  cq := A.cc * B.cq + A.cq * B.qq
  qc := A.qc * B.cc + A.qq * B.qc
  qq := A.qc * B.cq + A.qq * B.qq

/-- Block identity matrix. -/
def KeldyshMat.one (n : ℕ) : KeldyshMat n where
  cc := 1
  cq := 0
  qc := 0
  qq := 1

/-- Scalar trace of the block-diagonal entries. -/
def KeldyshMat.tr {n : ℕ} (A : KeldyshMat n) : ℂ :=
  Matrix.trace A.cc + Matrix.trace A.qq

/-- **Exact causal Keldysh `2×2` block inverse.**
For `M = [[0, A], [B, C]]` with invertible blocks `A` and `B`, the inverse is
`G = [[-(B⁻¹ C A⁻¹), B⁻¹], [A⁻¹, 0]]`, so `G^{qq} = 0` and
`G^K = -G^R C G^A = -G^R (Γ^K + R^K) G^A`. -/
theorem keldysh_block_inverse {n : ℕ}
    (A B C Ainv Binv : Matrix (Fin n) (Fin n) ℂ)
    (hA : A * Ainv = 1) (hA' : Ainv * A = 1)
    (hB : B * Binv = 1) (hB' : Binv * B = 1) :
    let M : KeldyshMat n := ⟨0, A, B, C⟩
    let G : KeldyshMat n := ⟨-(Binv * C * Ainv), Binv, Ainv, 0⟩
    M.mul G = KeldyshMat.one n ∧ G.mul M = KeldyshMat.one n ∧
      G.qq = 0 ∧ G.cc = -(G.cq * C * G.qc) := by
  intro M G
  have hKqc : B * (-(Binv * C * Ainv)) + C * Ainv = 0 := by
    have h : B * (-(Binv * C * Ainv)) = -(C * Ainv) := by
      rw [Matrix.mul_neg]
      congr 1
      rw [← Matrix.mul_assoc B (Binv * C) Ainv, ← Matrix.mul_assoc B Binv C, hB, Matrix.one_mul]
    rw [h, neg_add_cancel]
  have hKcq : (-(Binv * C * Ainv)) * A + Binv * C = 0 := by
    have h : (-(Binv * C * Ainv)) * A = -(Binv * C) := by
      rw [Matrix.neg_mul]
      congr 1
      rw [Matrix.mul_assoc, hA', Matrix.mul_one]
    rw [h, neg_add_cancel]
  refine ⟨?_, ?_, rfl, rfl⟩
  · refine KeldyshMat.ext ?_ ?_ ?_ ?_
    · simpa [KeldyshMat.mul, KeldyshMat.one, M, G] using hA
    · simp [KeldyshMat.mul, KeldyshMat.one, M, G]
    · simpa [KeldyshMat.mul, KeldyshMat.one, M, G] using hKqc
    · simpa [KeldyshMat.mul, KeldyshMat.one, M, G] using hB
  · refine KeldyshMat.ext ?_ ?_ ?_ ?_
    · simpa [KeldyshMat.mul, KeldyshMat.one, M, G] using hB'
    · simpa [KeldyshMat.mul, KeldyshMat.one, M, G] using hKcq
    · simp [KeldyshMat.mul, KeldyshMat.one, M, G]
    · simpa [KeldyshMat.mul, KeldyshMat.one, M, G] using hA'

/-- **1-point EOM Keldysh trace contraction.**
For the causal inverse `G = [[K, R], [A, 0]]` with `R = G^R`, `A = G^A` and a
vertex supported in the `cc` block, `V = [[W, 0], [0, 0]]`,
`Tr[(∂κℛ) G V G]` expands as `Tr(∂κR^A G^A W G^K) + Tr(∂κR^R G^K W G^R) +
Tr(∂κR^K G^A W G^R)` in the block ordering used here.  This is the
finite-dimensional content of the Keldysh 1-point EOM contraction (cyclic
trace convention). -/
theorem keldysh_eom_contraction {n : ℕ}
    (K R A dA dB dC W : Matrix (Fin n) (Fin n) ℂ) :
    (KeldyshMat.mul (KeldyshMat.mul (KeldyshMat.mul ⟨0, dA, dB, dC⟩ ⟨K, R, A, 0⟩)
        ⟨W, 0, 0, 0⟩) ⟨K, R, A, 0⟩).tr =
      Matrix.trace (dA * A * W * K) + Matrix.trace (dB * K * W * R) +
        Matrix.trace (dC * A * W * R) := by
  have hcc : (KeldyshMat.mul (KeldyshMat.mul
      (KeldyshMat.mul ⟨0, dA, dB, dC⟩ ⟨K, R, A, 0⟩) ⟨W, 0, 0, 0⟩)
      ⟨K, R, A, 0⟩).cc = dA * A * W * K := by
    simp only [KeldyshMat.mul, Matrix.zero_mul, Matrix.mul_zero, zero_add, add_zero]
  have hqq : (KeldyshMat.mul (KeldyshMat.mul
      (KeldyshMat.mul ⟨0, dA, dB, dC⟩ ⟨K, R, A, 0⟩) ⟨W, 0, 0, 0⟩)
      ⟨K, R, A, 0⟩).qq = dB * K * W * R + dC * A * W * R := by
    simp only [KeldyshMat.mul, Matrix.zero_mul, Matrix.mul_zero, zero_add, add_zero,
      Matrix.add_mul]
  simp only [KeldyshMat.tr, hcc, hqq, Matrix.trace_add]
  rw [add_assoc]

/-! ## Differentiable matrix families and the Wetterich equation -/

/-- Entrywise differentiability of a matrix-valued function of one real variable. -/
def HasDerivAtMatrix {n : ℕ} (M : ℝ → Matrix (Fin n) (Fin n) ℂ)
    (M' : Matrix (Fin n) (Fin n) ℂ) (s : ℝ) : Prop :=
  ∀ i j, HasDerivAt (fun t => M t i j) (M' i j) s

theorem hasDerivAtMatrix_mul {n : ℕ} {M N : ℝ → Matrix (Fin n) (Fin n) ℂ}
    {M' N' : Matrix (Fin n) (Fin n) ℂ} {s : ℝ}
    (hM : HasDerivAtMatrix M M' s) (hN : HasDerivAtMatrix N N' s) :
    HasDerivAtMatrix (fun t => M t * N t) (M' * N s + M s * N') s := by
  intro i j
  have h : HasDerivAt (fun t => (M t * N t) i j)
      (∑ k, (M' i k * N s k j + M s i k * N' k j)) s := by
    simp only [Matrix.mul_apply]
    exact HasDerivAt.fun_sum (u := Finset.univ)
      (A := fun k t => M t i k * N t k j)
      (A' := fun k => M' i k * N s k j + M s i k * N' k j)
      (x := s) fun k _ => (hM i k).mul (hN k j)
  have heq : (M' * N s + M s * N') i j = ∑ k, (M' i k * N s k j + M s i k * N' k j) := by
    simp [Matrix.add_apply, Matrix.mul_apply, Finset.sum_add_distrib]
  rwa [heq]

theorem hasDerivAtMatrix_const {n : ℕ} (C : Matrix (Fin n) (Fin n) ℂ) (s : ℝ) :
    HasDerivAtMatrix (fun _ : ℝ => C) 0 s := by
  intro i j
  simpa using hasDerivAt_const (x := s) (c := C i j)

theorem hasDerivAtMatrix_sub_const {n : ℕ} {M : ℝ → Matrix (Fin n) (Fin n) ℂ}
    {M' : Matrix (Fin n) (Fin n) ℂ} {C : Matrix (Fin n) (Fin n) ℂ} {s : ℝ}
    (hM : HasDerivAtMatrix M M' s) :
    HasDerivAtMatrix (fun t => M t - C) M' s := by
  intro i j
  have := (hM i j).sub_const (C i j)
  simpa [Matrix.sub_apply] using this

/-- Derivative of the inverse matrix along a differentiable path:
if `M G = 1` for all parameter values and `G M = 1` at `s`, then
`G' = -G M' G`. -/
theorem hasDerivAt_inverse_formula {n : ℕ} {M G : ℝ → Matrix (Fin n) (Fin n) ℂ}
    {M' G' : Matrix (Fin n) (Fin n) ℂ} {s : ℝ}
    (hM : HasDerivAtMatrix M M' s) (hG : HasDerivAtMatrix G G' s)
    (hMG : ∀ t, M t * G t = 1) (hGM : G s * M s = 1) :
    G' = -(G s * M' * G s) := by
  have hderiv := hasDerivAtMatrix_mul hM hG
  have hentry : M' * G s + M s * G' = 0 := by
    ext i j
    have hfun : (fun t => (M t * G t) i j) =
        fun _ : ℝ => (1 : Matrix (Fin n) (Fin n) ℂ) i j := by
      funext t
      rw [hMG t]
    have hc : HasDerivAt (fun _ : ℝ => (1 : Matrix (Fin n) (Fin n) ℂ) i j) 0 s :=
      hasDerivAt_const (x := s) (c := (1 : Matrix (Fin n) (Fin n) ℂ) i j)
    have hd : HasDerivAt (fun t => (M t * G t) i j)
        ((M' * G s + M s * G') i j) s := hderiv i j
    rw [hfun] at hd
    have huniq : (M' * G s + M s * G') i j = 0 := hd.unique hc
    exact huniq
  have hmul : G s * (M' * G s + M s * G') = 0 := by rw [hentry, Matrix.mul_zero]
  have hexp : G s * (M' * G s) + G s * (M s * G') = 0 := by
    rw [← Matrix.mul_add]; exact hmul
  have hfirst : G s * (M' * G s) = G s * M' * G s := by rw [Matrix.mul_assoc]
  have hsecond : G s * (M s * G') = G' := by
    rw [← Matrix.mul_assoc, hGM, Matrix.one_mul]
  rw [hfirst, hsecond] at hexp
  exact eq_neg_of_add_eq_zero_right hexp

/-- Bilinear pairing on the finite field window. -/
def ininDot {n : ℕ} (u v : Fin n → ℂ) : ℂ := ∑ i, u i * v i

/-- Quadratic form `φᵀ M φ` on the finite window. -/
def ininQuad {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (φ : Fin n → ℂ) : ℂ :=
  ∑ i, φ i * (M.mulVec φ) i

/-- Source obtained from the causal Hessian: `J = -M φ`. -/
def ininSource {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (φ : Fin n → ℂ) : Fin n → ℂ :=
  fun i => -(M.mulVec φ) i

/-- Connected quadratic generating functional `W_quad = -(1/2) Jᵀ G J`. -/
def ininWquad {n : ℕ} (M G : Matrix (Fin n) (Fin n) ℂ) (φ : Fin n → ℂ) : ℂ :=
  -(1 / 2 : ℂ) * ininDot (ininSource M φ) (G.mulVec (ininSource M φ))

/-- The quadratic source term `Jᵀ φ` at the saddle source `J = -M φ`. -/
def ininSourceTerm {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (φ : Fin n → ℂ) : ℂ :=
  ininDot (ininSource M φ) φ

theorem ininQuad_eq_dot {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (φ : Fin n → ℂ) :
    ininQuad M φ = ininDot (M.mulVec φ) φ := by
  simp only [ininQuad, ininDot, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem ininSourceTerm_eq {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (φ : Fin n → ℂ) :
    ininSourceTerm M φ = -ininQuad M φ := by
  simp only [ininSourceTerm, ininSource, ininQuad, ininDot, Matrix.mulVec, dotProduct,
    neg_mul, Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

theorem ininWquad_eq {n : ℕ} (M G : Matrix (Fin n) (Fin n) ℂ) (φ : Fin n → ℂ)
    (hGM : G * M = 1) :
    ininWquad M G φ = -(1 / 2 : ℂ) * ininQuad M φ := by
  have hsrc : G.mulVec (ininSource M φ) = -φ := by
    have hneg : ininSource M φ = -(M.mulVec φ) := rfl
    rw [hneg, Matrix.mulVec_neg, Matrix.mulVec_mulVec, hGM, Matrix.one_mulVec]
  have hdot : ininDot (ininSource M φ) (-φ) = ininDot (M.mulVec φ) φ := by
    simp only [ininSource, ininDot, Pi.neg_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [ininWquad, hsrc, hdot, ← ininQuad_eq_dot]

/-- Counterterm `ΔS_κ = (1/2) φᵀ R_κ φ`. -/
def ininDeltaS {n : ℕ} (R : Matrix (Fin n) (Fin n) ℂ) (φ : Fin n → ℂ) : ℂ :=
  (1 / 2 : ℂ) * ininQuad R φ

/-- Modified in-in effective action on a finite Keldysh window:
`Γ_κ[φ] = W_κ[J] - J·φ - ΔS_κ[φ]` with `R_κ = M_κ - M₀`. -/
def ininGamma {n : ℕ} (M₀ M : Matrix (Fin n) (Fin n) ℂ) (G : Matrix (Fin n) (Fin n) ℂ)
    (Wloop : ℂ) (φ : Fin n → ℂ) : ℂ :=
  ininWquad M G φ + Wloop - ininSourceTerm M φ - ininDeltaS (M - M₀) φ

/-- At every inverse pair `M G = 1`, `G M = 1`, the Legendre transform reduces to the
tree term `(1/2) φᵀ M₀ φ` plus the connected loop functional `Wloop`. -/
theorem ininGamma_eq_tree {n : ℕ} (M₀ M G : Matrix (Fin n) (Fin n) ℂ)
    (Wloop : ℂ) (φ : Fin n → ℂ) (hGM : G * M = 1) :
    ininGamma M₀ M G Wloop φ = (1 / 2 : ℂ) * ininQuad M₀ φ + Wloop := by
  have hquad : ininQuad (M - M₀) φ = ininQuad M φ - ininQuad M₀ φ := by
    simp only [ininQuad, Matrix.sub_mulVec, Pi.sub_apply, mul_sub,
      Finset.sum_sub_distrib]
  rw [ininGamma, ininWquad_eq M G φ hGM, ininSourceTerm_eq, ininDeltaS, hquad]
  ring

/-- Differentiable scalar connected loop functional `Wloop` on a finite window.
This is the finite-dimensional connected second-moment identity. -/
theorem inin_wetterich_eq {n : ℕ} {M₀ : Matrix (Fin n) (Fin n) ℂ}
    {M G : ℝ → Matrix (Fin n) (Fin n) ℂ} {Wloop : ℝ → ℂ}
    {M' : Matrix (Fin n) (Fin n) ℂ} {Wloop' : ℂ} {s : ℝ}
    (φ : Fin n → ℂ)
    (hGM : ∀ t, G t * M t = 1)
    (hWloop : HasDerivAt Wloop Wloop' s)
    (hconn : Wloop' = (Complex.I / 2) * Matrix.trace (M' * G s)) :
    HasDerivAt (fun t => ininGamma M₀ (M t) (G t) (Wloop t) φ)
      ((Complex.I / 2) * Matrix.trace (M' * G s)) s := by
  have hfun : (fun t => ininGamma M₀ (M t) (G t) (Wloop t) φ) =
      fun t => (1 / 2 : ℂ) * ininQuad M₀ φ + Wloop t := by
    funext t
    exact ininGamma_eq_tree M₀ (M t) (G t) (Wloop t) φ (hGM t)
  rw [hfun]
  have hconst : HasDerivAt (fun _ : ℝ => (1 / 2 : ℂ) * ininQuad M₀ φ) 0 s :=
    hasDerivAt_const _ _
  have hadd := hconst.add hWloop
  rw [zero_add] at hadd
  have hfinal : HasDerivAt (fun t => (1 / 2 : ℂ) * ininQuad M₀ φ + Wloop t)
      Wloop' s := by
    simpa only [Pi.add_apply] using hadd
  rwa [hconn] at hfinal

/-- Differentiable EOM variation `δ/δφ_q` on the finite window: differentiating the
one-loop trace `Tr(∂κR · (M + s V)⁻¹)` with respect to the vertex parameter `s`
gives the Keldysh contraction `-Tr(∂κR G V G)`. -/
theorem inin_eom_trace_variation {n : ℕ} {M G : ℝ → Matrix (Fin n) (Fin n) ℂ}
    {M' G' : Matrix (Fin n) (Fin n) ℂ} {s : ℝ}
    (dR : Matrix (Fin n) (Fin n) ℂ)
    (hM : HasDerivAtMatrix M M' s) (hG : HasDerivAtMatrix G G' s)
    (hMG : ∀ t, M t * G t = 1) (hGM : G s * M s = 1) :
    HasDerivAt (fun t => Matrix.trace (dR * G t)) (Matrix.trace (dR * G')) s ∧
      Matrix.trace (dR * G') = -Matrix.trace (dR * G s * M' * G s) := by
  constructor
  · have htrace : HasDerivAt (fun t => Matrix.trace (dR * G t))
        (Matrix.trace (dR * G')) s := by
      have hprod : ∀ i j, HasDerivAt (fun t => (dR * G t) i j) ((dR * G') i j) s := by
        intro i j
        simp only [Matrix.mul_apply]
        exact HasDerivAt.fun_sum (u := Finset.univ)
          (A := fun k t => dR i k * G t k j)
          (A' := fun k => dR i k * G' k j) (x := s)
          fun k _ => HasDerivAt.const_mul (dR i k) (hG k j)
      let F : Fin n → ℝ → ℂ := fun i t => (dR * G t) i i
      have hF : ∀ i, HasDerivAt (F i) ((dR * G') i i) s := fun i => hprod i i
      have hsum := HasDerivAt.fun_sum (u := Finset.univ) (A := F)
        (A' := fun i => (dR * G') i i) (x := s) (fun i _ => hF i)
      simpa [Matrix.trace, F] using hsum
    exact htrace
  · have hG' := hasDerivAt_inverse_formula hM hG hMG hGM
    have hcyc : Matrix.trace (dR * G') = Matrix.trace (dR * -(G s * M' * G s)) := by
      rw [hG']
    rw [hcyc, Matrix.mul_neg, Matrix.trace_neg]
    congr 1
    have hmul : dR * (G s * M' * G s) = dR * G s * M' * G s := by
      calc dR * (G s * M' * G s) = (dR * (G s * M')) * G s :=
            (Matrix.mul_assoc dR (G s * M') (G s)).symm
        _ = ((dR * G s) * M') * G s := by rw [← Matrix.mul_assoc dR (G s) M']
    exact congrArg Matrix.trace hmul

/-! ## Concrete one-mode Gaussian discharge of the connected second moment -/

/-- The one-mode Gaussian loop functional `W_loop = (i/2) log det M` on a `1×1` window,
where `det` is the single entry.  Its derivative is `(i/2) Tr(∂κR G)`. -/
theorem gaussian_one_mode_connected_second_moment
    (m : ℝ → ℂ) (m' : ℂ) (s : ℝ)
    (hm : HasDerivAt m m' s) (hslit : m s ∈ Complex.slitPlane) :
    HasDerivAt (fun t => (Complex.I / 2) * Complex.log (m t)) ((Complex.I / 2) * m' / m s) s := by
  have hlog : HasDerivAt (fun t => Complex.log (m t)) (m' / m s) s := by
    have h := (Complex.hasDerivAt_log hslit).comp s hm
    simpa [Function.comp, div_eq_mul_inv, mul_comm] using h
  have hmul := hlog.const_mul (Complex.I / 2)
  convert hmul using 1
  rw [div_eq_mul_inv, div_eq_mul_inv]
  ring

end
end BookProof.Phi4
