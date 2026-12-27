import Mathlib
import BookProof.Sm.ChapterSmMomCont
import BookProof.Sm.ChapterSmFarisLavine
import BookProof.Sm.ChapterSmComparisonEsa
import BookProof.Sm.ChapterSmDiracYukawa
import BookProof.Sm.ChapterSmFullMatterHamiltonian
import BookProof.ChapterEsaOneParticleDGamma
import BookProof.Toolbox.ChapterHermiteGraphApprox

/-!
# Complete coupled direct-Fourier Standard-Model ESA (`SM-DF2` & parity-graded `SM-DF3` core)

On `book.tex`'s direct-Fourier continuous-momentum space `L²(ℝ³_k × ℝ⁴⁰_Q) ⊗ F_internal`,
the complete coupled inner operator is

`h_SM^cont = h_B^cont ⊗ I + Σ_{j=1}^3 k_j ⊗ α^j + Σ_{m=1}^{40} Q_m ⊗ J_m + I ⊗ M₀`,

where `α^j` are Hermitian spatial Dirac matrices, `J_m` are Hermitian internal matrices
covering all `36` gauge-current couplings `(G_j^a, W_j^m, B_j)` and all `4` real Higgs
Yukawa components `(φ₀, φ₁, φ₂, φ₃)`, and `M₀` is any Hermitian internal mass/constant matrix.

The proof is structured in three clean, reusable layers:

1. **Layer A (`GenericModel`):** For *any* `M : Model d k r`, the comparison operator
   `modelFlN M c₀ = 2 M.innerHam + Σ_α x_α² + c₀` is unconditionally essentially self-adjoint
   on `polyGaussCore (d := d)` (via `hamCoreS_esa`), commutes identically with every
   non-momentum coordinate `x_α` (`model_nonMom_comm_flN`), satisfies
   `⟪x_{M.momentum m} v, N w⟫ - ⟪N v, x_{M.momentum m} w⟫ = 2i ⟪π_m v, w⟫`
   (`model_mom_comm_flN`), and obeys the Faris–Lavine bounds `model_commForm_le`,
   `model_norm_le_shift`, and `model_coord_norm_le_shift`.
2. **Layer B (`AbstractCoupled`):** For *any* Hilbert space `H`, dense core `D`, finite
   internal index `ι`, `CoupledScalarData H D nK nQ`, and Hermitian `CoupledMatrixData ι nK nQ`,
   `coupledFullHam` is unconditionally essentially self-adjoint on `coupledCore D ι`
   (`coupledFull_h_esa`), has a unique self-adjoint extension and unitary Stone flow
   (`coupledFull_inner_flow`), and lifts to `dΓ(coupledFullHam)` on the finite-particle outer
   Fock domain (`coupledFull_dGamma_esa`, `coupledFull_dGamma_symmetricOn`).
3. **Layer C (Concrete direct-Fourier SM & `FermiFock 96`):** Instantiates Layers A and B for
   `smMomContModel P : Model 43 40 94` (`nK = 3`, `nQ = 40`), yielding:
   * `smMomFlN_esa`, `smMom_k_comm_flN`, `smMom_q_comm_flN`;
   * `smMomContFull_h_esa`, `smMomContFull_inner_flow`, `smMomContFull_dGamma_esa`,
     `smMomContFull_dGamma_symmetricOn`;
   * `fermiOpMatrix_hermitian` transporting every symmetric operator on `FermiFock n` to a
     Hermitian matrix, and concrete `96`-mode SM specializations `sm96_momCont_h_esa`,
     `sm96_momCont_inner_flow`, `sm96_momCont_dGamma_esa`, `sm96_momCont_dGamma_symmetricOn`;
   * even/odd fermion-parity sector ESA and outer `dΓ` ESA: `sm96_momCont_even_esa`,
     `sm96_momCont_odd_esa`, `sm96_momCont_even_dGamma_esa`, `sm96_momCont_odd_dGamma_esa`.

## Honest boundary

This proves unconditional ESA, unique unitary inner Stone flows, outer `dΓ` ESA, and
parity-graded sector ESA for the complete coupled direct-Fourier inner operator with finite
internal CAR space `FermiFock 96`.  Because the chiral spatial Dirac symbol `k · α` is
unbounded below, `h_SM^cont` is **not** claimed to be bounded below (so Friedrichs alone
cannot replace Faris–Lavine here, and `Ω_out` is not claimed to be a ground state of the
unprojected Dirac sea).  The Koszul-signed mixed graded outer lift `Γ_s(H_even) ⊗ Γ_a(H_odd)`
(full `SM-DF3`), momentum-constraint/BRST descent (`SM-DF4`), Tier-3 rest-frame excitation
gaps (`SM-DF5`), and live Shift-Invert SIRK certificates (`SM-DF6`) remain open.
-/

namespace BookProof.SmMomContFullEsa

open MeasureTheory MvPolynomial Complex
open BookProof.SmMomCont
open BookProof.SmHamiltonian
open BookProof.SmFarisLavine
open BookProof.SmComparisonEsa
open BookProof.SmCar
open BookProof.Phi4
open BookProof.HermiteProductCore
open BookProof.FarisLavine
open BookProof.DegSchrodinger BookProof.HermiteGraphApprox
open BookProof.YangMillsHermite BookProof.YangMillsFriedrichs BookProof.YangMillsNonAbelianEsa
open BookProof.QgHermiteFriedrichs (coreD)
open BookProof.QgOuterFockFL BookProof.QgOuterFockCoreFL
open BookProof.FriedrichsExtension
open BookProof.EsaClosure BookProof.StoneBridge BookProof.ChapterStoneResolvent
open BookProof.DirectSumEsa BookProof.SecondQuantizationCore BookProof.TensorCore
open scoped InnerProductSpace BigOperators

noncomputable section

/-! ## Layer A — Generic `Model d k r` Faris–Lavine comparison operator -/

section GenericModel

set_option maxHeartbeats 2000000

variable {d k r : ℕ}

private theorem mulOp_comp_d (a b : MvPolynomial (Fin d) ℂ) :
    (mulOp a).comp (mulOp b) = mulOp (a * b) := by
  refine LinearMap.ext fun p => ?_; simp [mulOp_apply, mul_assoc]

private theorem momOp_mulOp_d (j : Fin d) (a : MvPolynomial (Fin d) ℂ) :
    (momOp j).comp (mulOp a) =
      (mulOp a).comp (momOp j) + (-Complex.I) • mulOp (pderiv j a) := by
  refine LinearMap.ext fun p => ?_
  have hleib : pderiv j (a * p) = a * pderiv j p + pderiv j a * p := by
    rw [Derivation.leibniz]; simp only [smul_eq_mul]; ring
  simp only [LinearMap.comp_apply, mulOp_apply, momOp_apply, LinearMap.add_apply,
    LinearMap.neg_apply, LinearMap.smul_apply, hleib, neg_smul, smul_eq_C_mul]
  ring

/-- Core multiplication by coordinate `x_α` (`α : Fin d`). -/
def xOp (α : Fin d) : polyGaussCore (d := d) →ₗ[ℂ] polyGaussCore (d := d) :=
  (coreRepPoly d).op (mulOp (X α))

/-- Coordinate multiplication `x_α` into `L²(ℝᵈ)`. -/
def xL (α : Fin d) : polyGaussCore (d := d) →ₗ[ℂ] L2d d :=
  (polyGaussCore (d := d)).subtype.comp (xOp α)

/-- Core momentum operator `π_m = -i ∂_{M.momentum m}` (`m : Fin k`). -/
def piOp (M : Model d k r) (m : Fin k) : polyGaussCore (d := d) →ₗ[ℂ] polyGaussCore (d := d) :=
  (coreRepPoly d).op (momOp (M.momentum m))

/-- Momentum operator `π_m` into `L²(ℝᵈ)`. -/
def piL (M : Model d k r) (m : Fin k) : polyGaussCore (d := d) →ₗ[ℂ] L2d d :=
  (polyGaussCore (d := d)).subtype.comp (piOp M m)

/-- Core multiplication by the `j`-th squared form `M.form j`. -/
def fieldOp (M : Model d k r) (j : Fin r) : polyGaussCore (d := d) →ₗ[ℂ] polyGaussCore (d := d) :=
  (coreRepPoly d).op (mulOp (M.form j))

theorem xL_symmetricOn (α : Fin d) : SymmetricOn (polyGaussCore (d := d)) (xL α) :=
  (coreRepPoly d).symmetricOn_op (mulOp_polySym (realCoeff_X α))

theorem piL_symmetricOn (M : Model d k r) (m : Fin k) :
    SymmetricOn (polyGaussCore (d := d)) (piL M m) :=
  (coreRepPoly d).symmetricOn_op (momOp_polySym (M.momentum m))

theorem fieldOp_symmetricOn (M : Model d k r) (j : Fin r) :
    SymmetricOn (polyGaussCore (d := d)) ((polyGaussCore (d := d)).subtype.comp (fieldOp M j)) :=
  (coreRepPoly d).symmetricOn_op (mulOp_polySym (M.real_form j))

/-- Full harmonic polynomial `Σ_{α : Fin d} x_α²`. -/
def qAllPoly (d : ℕ) : MvPolynomial (Fin d) ℂ := ∑ α : Fin d, X α * X α

theorem realCoeff_qAllPoly (d : ℕ) : RealCoeff (qAllPoly d) :=
  RealCoeff.sum fun _ _ => (realCoeff_X _).mul (realCoeff_X _)

theorem pderiv_qAllPoly (α : Fin d) : pderiv α (qAllPoly d) = (2 : ℂ) • X α := by
  classical
  rw [qAllPoly, map_sum, Finset.sum_eq_single α]
  · rw [Derivation.leibniz]; simp [two_smul]
  · intro β _ hβ
    rw [Derivation.leibniz]; simp [pderiv_X, hβ.symm]
  · intro h; exact absurd (Finset.mem_univ α) h

/-- Core harmonic operator `Σ_α x_α²`. -/
def qAllOp (d : ℕ) : polyGaussCore (d := d) →ₗ[ℂ] polyGaussCore (d := d) :=
  (coreRepPoly d).op (mulOp (qAllPoly d))

/-- Harmonic operator `Σ_α x_α²` into `L²(ℝᵈ)`. -/
def qAllL (d : ℕ) : polyGaussCore (d := d) →ₗ[ℂ] L2d d :=
  (polyGaussCore (d := d)).subtype.comp (qAllOp d)

theorem qAllL_symmetricOn (d : ℕ) : SymmetricOn (polyGaussCore (d := d)) (qAllL d) :=
  (coreRepPoly d).symmetricOn_op (mulOp_polySym (realCoeff_qAllPoly d))

private theorem core_pgLp_op_comp (S T : Module.End ℂ (MvPolynomial (Fin d) ℂ))
    (x : polyGaussCore (d := d)) :
    (coreRepPoly d).op S ((coreRepPoly d).op T x) = (coreRepPoly d).op (S.comp T) x := by
  obtain ⟨p, hp⟩ := x.2
  have hx : x = ⟨pgLp p, pgLp_mem_core p⟩ := Subtype.ext hp.symm
  subst hx
  apply Subtype.ext
  rw [op_pgLp_d, op_pgLp_d, op_pgLp_d, LinearMap.comp_apply]

theorem qAllOp_eq_sum (x : polyGaussCore (d := d)) :
    qAllOp d x = ∑ α : Fin d, xOp α (xOp α x) := by
  obtain ⟨p, hp⟩ := x.2
  have hx : x = ⟨pgLp p, pgLp_mem_core p⟩ := Subtype.ext hp.symm
  subst hx
  apply Subtype.ext
  rw [qAllOp, op_pgLp_d, Submodule.coe_sum]
  have hr : ∀ α : Fin d, ((xOp α (xOp α ⟨pgLp p, pgLp_mem_core p⟩) : polyGaussCore (d := d)) : L2d d) =
      pgLp (X α * (X α * p)) := fun α => by
    rw [xOp, op_pgLp_d, op_pgLp_d, mulOp_apply, mulOp_apply]
  rw [Finset.sum_congr rfl fun α _ => hr α]
  change pgMap (d := d) (qAllPoly d * p) = ∑ α : Fin d, pgMap (d := d) (X α * (X α * p))
  rw [← map_sum]
  congr 1
  simp only [qAllPoly, Finset.sum_mul, mul_assoc]

theorem qAllL_quadForm (x : polyGaussCore (d := d)) :
    quadForm (qAllL d) x = ∑ α : Fin d, ‖xL α x‖ ^ 2 := by
  have hval : qAllL d x = ∑ α : Fin d, xL α (xOp α x) := by
    change ((qAllOp d x : polyGaussCore (d := d)) : L2d d) = _
    rw [qAllOp_eq_sum, Submodule.coe_sum]; rfl
  rw [quadForm, hval, inner_sum]
  have hterm : ∀ α : Fin d, (inner ℂ (x : L2d d) (xL α (xOp α x)) : ℂ) =
      ((‖xL α x‖ ^ 2 : ℝ) : ℂ) := fun α => by
    have hs : (inner ℂ (xL α x) (xL α x) : ℂ) = inner ℂ (x : L2d d) (xL α (xOp α x)) :=
      xL_symmetricOn α x (xOp α x)
    rw [← hs, inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]; norm_cast
  rw [Finset.sum_congr rfl fun α _ => hterm α, ← Complex.ofReal_sum]
  exact Complex.ofReal_re _

theorem qAllL_quadForm_nonneg (x : polyGaussCore (d := d)) : 0 ≤ quadForm (qAllL d) x := by
  rw [qAllL_quadForm]; positivity

theorem model_innerHam_apply (M : Model d k r) (x : polyGaussCore (d := d)) :
    M.innerHam x = ((1 / 2 : ℝ) : ℂ) •
      ((∑ i : Fin k, piL M i (piOp M i x)) +
        ∑ j : Fin r, ((fieldOp M j (fieldOp M j x) : polyGaussCore (d := d)) : L2d d)) :=
  weylOp_apply (fun i => piOp M i) (fun j => fieldOp M j) x

theorem model_innerHam_quadForm (M : Model d k r) (x : polyGaussCore (d := d)) :
    quadForm M.innerHam x =
      (1 / 2 : ℝ) * (∑ i : Fin k, ‖piL M i x‖ ^ 2) +
        (1 / 2 : ℝ) * (∑ j : Fin r, ‖((fieldOp M j x : polyGaussCore (d := d)) : L2d d)‖ ^ 2) := by
  rw [quadForm, model_innerHam_apply M x, inner_smul_right, inner_add_right,
    inner_sum, inner_sum]
  have hp : ∀ i : Fin k, (inner ℂ (x : L2d d) (piL M i (piOp M i x)) : ℂ) =
      ((‖piL M i x‖ ^ 2 : ℝ) : ℂ) := fun i => by
    have hs : (inner ℂ (piL M i x) (piL M i x) : ℂ) =
        inner ℂ (x : L2d d) (piL M i (piOp M i x)) := piL_symmetricOn M i x (piOp M i x)
    rw [← hs, inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]; norm_cast
  have hf : ∀ j : Fin r,
      (inner ℂ (x : L2d d) ((fieldOp M j (fieldOp M j x) : polyGaussCore (d := d)) : L2d d) : ℂ) =
      ((‖((fieldOp M j x : polyGaussCore (d := d)) : L2d d)‖ ^ 2 : ℝ) : ℂ) := fun j => by
    have hs := fieldOp_symmetricOn M j x (fieldOp M j x)
    simp only [LinearMap.comp_apply, Submodule.subtype_apply] at hs
    rw [← hs, inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]; norm_cast
  rw [Finset.sum_congr rfl fun i _ => hp i, Finset.sum_congr rfl fun j _ => hf j,
    ← Complex.ofReal_sum, ← Complex.ofReal_sum, ← Complex.ofReal_add, ← Complex.ofReal_mul,
    Complex.ofReal_re]
  ring

/-- The Faris–Lavine comparison operator `N = 2 M.innerHam + Σ_α x_α² + c₀` for any
`Model d k r`. -/
def modelFlN (M : Model d k r) (c0 : ℝ) : polyGaussCore (d := d) →ₗ[ℂ] L2d d :=
  (2 : ℂ) • M.innerHam + qAllL d + ((c0 : ℝ) : ℂ) • (polyGaussCore (d := d)).subtype

theorem modelFlN_apply (M : Model d k r) (c0 : ℝ) (x : polyGaussCore (d := d)) :
    modelFlN M c0 x = (2 : ℂ) • M.innerHam x + qAllL d x + ((c0 : ℝ) : ℂ) • (x : L2d d) := rfl

theorem modelFlN_symmetricOn (M : Model d k r) (c0 : ℝ) :
    SymmetricOn (polyGaussCore (d := d)) (modelFlN M c0) := by
  intro x y
  simp only [modelFlN_apply, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    Complex.conj_ofReal, map_ofNat]
  rw [M.symmetric x y, qAllL_symmetricOn d x y]

theorem modelFlN_quadForm (M : Model d k r) (c0 : ℝ) (x : polyGaussCore (d := d)) :
    quadForm (modelFlN M c0) x =
      2 * quadForm M.innerHam x + quadForm (qAllL d) x + c0 * ‖(x : L2d d)‖ ^ 2 := by
  have hself : (inner ℂ (x : L2d d) (x : L2d d) : ℂ) = ((‖(x : L2d d)‖ ^ 2 : ℝ) : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]; norm_cast
  rw [quadForm, modelFlN_apply, inner_add_right, inner_add_right, inner_smul_right,
    inner_smul_right, hself, Complex.add_re, Complex.add_re, Complex.mul_re, Complex.mul_re]
  simp only [Complex.re_ofNat, Complex.im_ofNat, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero]
  rw [quadForm, quadForm]

theorem modelFlN_quadForm_nonneg (M : Model d k r) {c0 : ℝ} (hc0 : 0 ≤ c0)
    (x : polyGaussCore (d := d)) : 0 ≤ quadForm (modelFlN M c0) x := by
  rw [modelFlN_quadForm]
  have h1 := M.nonneg x
  have h2 := qAllL_quadForm_nonneg x
  have h3 : 0 ≤ c0 * ‖(x : L2d d)‖ ^ 2 := by positivity
  linarith

/-- The momentum-carrying coordinate set of `M`. -/
def modelS (M : Model d k r) : Finset (Fin d) := Finset.image M.momentum Finset.univ

/-- The potential `Σ_j (M.form j)² + Σ_α x_α² + c₀` of `modelFlN M c0`. -/
def modelPotPoly (M : Model d k r) (c0 : ℝ) : MvPolynomial (Fin d) ℂ :=
  (∑ j : Fin r, M.form j * M.form j) + qAllPoly d + C ((c0 : ℝ) : ℂ)

theorem realCoeff_modelPotPoly (M : Model d k r) (c0 : ℝ) : RealCoeff (modelPotPoly M c0) :=
  ((RealCoeff.sum fun j _ => (M.real_form j).mul (M.real_form j)).add
    (realCoeff_qAllPoly d)).add (realCoeff_C_ofReal c0)

theorem polyW_modelPotPoly (M : Model d k r) (c0 : ℝ) (x : Vd d) :
    polyW (modelPotPoly M c0) x =
      (∑ j : Fin r, (polyW (M.form j) x) ^ 2) + (∑ α : Fin d, (x α) ^ 2) + c0 := by
  have hphi : ∀ j : Fin r, MvPolynomial.eval (fun i => ((x i : ℝ) : ℂ)) (M.form j) =
      ((polyW (M.form j) x : ℝ) : ℂ) :=
    fun j => (polyW_ofReal (M.real_form j) x).symm
  have key : MvPolynomial.eval (fun i => ((x i : ℝ) : ℂ)) (modelPotPoly M c0) =
      (∑ j : Fin r, ((polyW (M.form j) x : ℝ) : ℂ) ^ 2) +
        (∑ α : Fin d, ((x α : ℝ) : ℂ) ^ 2) + ((c0 : ℝ) : ℂ) := by
    simp only [modelPotPoly, map_add, map_sum, map_mul, MvPolynomial.eval_C,
      qAllPoly, MvPolynomial.eval_X, hphi, sq]
  have hcast : (∑ j : Fin r, ((polyW (M.form j) x : ℝ) : ℂ) ^ 2) +
        (∑ α : Fin d, ((x α : ℝ) : ℂ) ^ 2) + ((c0 : ℝ) : ℂ) =
      (((∑ j : Fin r, (polyW (M.form j) x) ^ 2) + (∑ α : Fin d, (x α) ^ 2) + c0 : ℝ) : ℂ) := by
    push_cast; ring
  rw [polyW, key, hcast, Complex.ofReal_re]

theorem one_le_polyW_modelPotPoly (M : Model d k r) {c0 : ℝ} (hc0 : 1 ≤ c0) (x : Vd d) :
    1 ≤ polyW (modelPotPoly M c0) x := by
  rw [polyW_modelPotPoly]
  have h1 : (0 : ℝ) ≤ ∑ j : Fin r, (polyW (M.form j) x) ^ 2 := by positivity
  have h2 : (0 : ℝ) ≤ ∑ α : Fin d, (x α) ^ 2 := by positivity
  linarith

/-- On `polyGaussCore (d := d)`, `modelFlN M c₀` equals the degenerate Schrödinger operator
`-Δ_{modelS M} + modelPotPoly M c₀`. -/
theorem modelFlN_eq_hamCoreS (M : Model d k r) (c0 : ℝ) :
    modelFlN M c0 =
      hamCoreS (polyW (modelPotPoly M c0)) (continuous_polyW _) (expBounded_polyW _) (modelS M) := by
  refine LinearMap.ext fun x => ?_
  obtain ⟨p, hp⟩ := x.2
  have hx : x = ⟨pgLp p, pgLp_mem_core p⟩ := Subtype.ext hp.symm
  subst hx
  have hH := M.innerHam_pgLp p
  have hQ : qAllL d ⟨pgLp p, pgLp_mem_core p⟩ = pgLp (qAllPoly d * p) := by
    rw [qAllL, LinearMap.comp_apply, qAllOp, op_pgLp_d]; rfl
  have hlhs : modelFlN M c0 ⟨pgLp p, pgLp_mem_core p⟩ =
      pgLp ((∑ i : Fin k, momOp (M.momentum i) (momOp (M.momentum i) p)) +
        (∑ j : Fin r, M.form j * (M.form j * p)) + qAllPoly d * p + ((c0 : ℝ) : ℂ) • p) := by
    rw [modelFlN_apply, hH, hQ]
    change (2 : ℂ) • pgMap _ + pgMap _ + ((c0 : ℝ) : ℂ) • pgMap p = pgMap _
    simp only [← map_smul, ← map_add]
    congr 1; push_cast; module
  have hrhs : hamCoreS (polyW (modelPotPoly M c0)) (continuous_polyW _) (expBounded_polyW _)
        (modelS M) ⟨pgLp p, pgLp_mem_core p⟩ =
      pgLp (kinPolyS (modelS M) p + modelPotPoly M c0 * p) := by
    rw [hamCoreS_pgLp, hamPolyS, potLp_polyW (realCoeff_modelPotPoly M c0)]
    rw [← HermiteProductCore.pgMap_apply, ← HermiteProductCore.pgMap_apply, ← map_add]; rfl
  rw [hlhs, hrhs]; congr 1
  have hkin : (∑ i : Fin k, momOp (M.momentum i) (momOp (M.momentum i) p)) =
      kinPolyS (modelS M) p := by
    rw [Finset.sum_congr rfl fun i _ => momOp_momOp_d (M.momentum i) p,
      kinPolyS, modelS, Finset.sum_image (fun a _ b _ h => M.distinct h)]
    simp only [Finset.sum_neg_distrib]
  rw [← hkin, modelPotPoly]
  simp only [add_mul, Finset.sum_mul, mul_assoc, MvPolynomial.smul_eq_C_mul]
  ring

/-- **Unconditional ESA of `modelFlN M c₀` on `polyGaussCore (d := d)` for every `c₀ : ℝ`.** -/
theorem modelFlN_esa (M : Model d k r) (c0 : ℝ) :
    EssentiallySelfAdjointOn (polyGaussCore (d := d)) (modelFlN M c0) := by
  have hbase : EssentiallySelfAdjointOn (polyGaussCore (d := d)) (modelFlN M 1) := by
    rw [modelFlN_eq_hamCoreS M 1]
    exact hamCoreS_esa (modelPotPoly M 1) (realCoeff_modelPotPoly M 1)
      (one_le_polyW_modelPotPoly M le_rfl) (modelS M)
  have hkey := BookProof.KatoRellich.essentiallySelfAdjointOn_add_bounded
    (modelFlN M 1) (modelFlN_symmetricOn M 1) hbase
    (((c0 - 1 : ℝ) : ℂ) • ContinuousLinearMap.id ℂ (L2d d)) (fun u v => by
      simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply,
        inner_smul_left, inner_smul_right, Complex.conj_ofReal])
  have hid : modelFlN M 1 +
      ((((c0 - 1 : ℝ) : ℂ) • ContinuousLinearMap.id ℂ (L2d d)).toLinearMap ∘ₗ
        (polyGaussCore (d := d)).subtype) = modelFlN M c0 := by
    refine LinearMap.ext fun x => ?_
    simp only [LinearMap.add_apply, LinearMap.coe_comp, Function.comp_apply,
      Submodule.subtype_apply, ContinuousLinearMap.coe_coe, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.id_apply, modelFlN_apply]
    push_cast; module
  rwa [hid] at hkey

/-! ### Generic core commutators and Faris–Lavine inequalities -/

private theorem piOp_comm_xOp (M : Model d k r) (i : Fin k) (α : Fin d)
    (x : polyGaussCore (d := d)) :
    piOp M i (xOp α x) = xOp α (piOp M i x) +
      if M.momentum i = α then (-Complex.I) • x else 0 := by
  obtain ⟨p, hp⟩ := x.2
  have hx : x = ⟨pgLp p, pgLp_mem_core p⟩ := Subtype.ext hp.symm
  subst hx
  apply Subtype.ext
  have hL : ((piOp M i (xOp α ⟨pgLp p, pgLp_mem_core p⟩) : polyGaussCore (d := d)) : L2d d) =
      pgLp (momOp (M.momentum i) (mulOp (X α) p)) := by
    rw [piOp, xOp, op_pgLp_d, op_pgLp_d]
  have hR : ((xOp α (piOp M i ⟨pgLp p, pgLp_mem_core p⟩) : polyGaussCore (d := d)) : L2d d) =
      pgLp (mulOp (X α) (momOp (M.momentum i) p)) := by
    rw [xOp, piOp, op_pgLp_d, op_pgLp_d]
  have hpoly := congrArg (fun T : Module.End ℂ (MvPolynomial (Fin d) ℂ) => T p)
    (momOp_mulOp_d (M.momentum i) (X α))
  simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smul_apply, mulOp_apply] at hpoly
  rw [Submodule.coe_add, hL, hR]
  by_cases h : M.momentum i = α
  · rw [if_pos h, SetLike.val_smul]
    rw [h, pderiv_X_self, one_mul] at hpoly
    rw [h]
    change pgMap _ = pgMap _ + (-Complex.I) • pgMap p
    simp only [mulOp_apply, ← map_smul, ← map_add, hpoly]
  · rw [if_neg h, Submodule.coe_zero, add_zero]
    rw [pderiv_X_of_ne (Ne.symm h), zero_mul, smul_zero, add_zero] at hpoly
    exact congrArg pgLp hpoly

private theorem piOp_comm_qAllOp (M : Model d k r) (i : Fin k) (x : polyGaussCore (d := d)) :
    piOp M i (qAllOp d x) =
      qAllOp d (piOp M i x) + ((-2 : ℂ) * Complex.I) • xOp (M.momentum i) x := by
  obtain ⟨p, hp⟩ := x.2
  have hx : x = ⟨pgLp p, pgLp_mem_core p⟩ := Subtype.ext hp.symm
  subst hx
  apply Subtype.ext
  have hL : ((piOp M i (qAllOp d ⟨pgLp p, pgLp_mem_core p⟩) : polyGaussCore (d := d)) : L2d d) =
      pgLp (momOp (M.momentum i) (mulOp (qAllPoly d) p)) := by
    rw [piOp, qAllOp, op_pgLp_d, op_pgLp_d]
  have hR : ((qAllOp d (piOp M i ⟨pgLp p, pgLp_mem_core p⟩) : polyGaussCore (d := d)) : L2d d) =
      pgLp (mulOp (qAllPoly d) (momOp (M.momentum i) p)) := by
    rw [qAllOp, piOp, op_pgLp_d, op_pgLp_d]
  have hX : ((xOp (M.momentum i) ⟨pgLp p, pgLp_mem_core p⟩ : polyGaussCore (d := d)) : L2d d) =
      pgLp (X (M.momentum i) * p) := by
    rw [xOp, op_pgLp_d, mulOp_apply]
  have hpoly := congrArg (fun T : Module.End ℂ (MvPolynomial (Fin d) ℂ) => T p)
    (momOp_mulOp_d (M.momentum i) (qAllPoly d))
  simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smul_apply, mulOp_apply] at hpoly
  rw [pderiv_qAllPoly] at hpoly
  rw [Submodule.coe_add, SetLike.val_smul, hL, hR, hX]
  change pgMap _ = pgMap _ + ((-2 : ℂ) * Complex.I) • pgMap _
  rw [← map_smul, ← map_add]
  congr 1; simp only [mulOp_apply, hpoly]
  simp only [smul_eq_C_mul, map_mul, map_neg, map_ofNat]; ring

private theorem fieldOp_comm_xOp (M : Model d k r) (j : Fin r) (α : Fin d)
    (x : polyGaussCore (d := d)) :
    fieldOp M j (xOp α x) = xOp α (fieldOp M j x) := by
  obtain ⟨p, hp⟩ := x.2
  have hx : x = ⟨pgLp p, pgLp_mem_core p⟩ := Subtype.ext hp.symm
  subst hx
  apply Subtype.ext
  rw [fieldOp, xOp, op_pgLp_d, op_pgLp_d, op_pgLp_d, op_pgLp_d,
    mulOp_apply, mulOp_apply, mulOp_apply, mulOp_apply]
  exact congrArg pgLp (by ring)

private theorem fieldOp_comm_qAllOp (M : Model d k r) (j : Fin r) (x : polyGaussCore (d := d)) :
    fieldOp M j (qAllOp d x) = qAllOp d (fieldOp M j x) := by
  obtain ⟨p, hp⟩ := x.2
  have hx : x = ⟨pgLp p, pgLp_mem_core p⟩ := Subtype.ext hp.symm
  subst hx
  apply Subtype.ext
  rw [fieldOp, qAllOp, op_pgLp_d, op_pgLp_d, op_pgLp_d, op_pgLp_d,
    mulOp_apply, mulOp_apply, mulOp_apply, mulOp_apply]
  exact congrArg pgLp (by ring)

private theorem xOp_comm_qAllOp (α : Fin d) (x : polyGaussCore (d := d)) :
    xOp α (qAllOp d x) = qAllOp d (xOp α x) := by
  obtain ⟨p, hp⟩ := x.2
  have hx : x = ⟨pgLp p, pgLp_mem_core p⟩ := Subtype.ext hp.symm
  subst hx
  apply Subtype.ext
  rw [xOp, qAllOp, op_pgLp_d, op_pgLp_d, op_pgLp_d, op_pgLp_d,
    mulOp_apply, mulOp_apply, mulOp_apply, mulOp_apply]
  exact congrArg pgLp (by ring)

/-- Every non-momentum coordinate `x_α` commutes identically with `modelFlN M c₀`. -/
theorem model_nonMom_comm_flN (M : Model d k r) (c0 : ℝ) (α : Fin d)
    (hα : ∀ i : Fin k, M.momentum i ≠ α) (v w : polyGaussCore (d := d)) :
    (inner ℂ (xL α v) (modelFlN M c0 w) : ℂ) = inner ℂ (modelFlN M c0 v) (xL α w) := by
  have hact : M.innerHam (xOp α w) = ((1 / 2 : ℝ) : ℂ) •
      ((∑ i : Fin k, xL α (piOp M i (piOp M i w))) +
        ∑ j : Fin r, xL α (fieldOp M j (fieldOp M j w))) := by
    rw [model_innerHam_apply M (xOp α w)]
    congr 1; congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      change ((piOp M i (piOp M i (xOp α w)) : polyGaussCore (d := d)) : L2d d) = _
      rw [piOp_comm_xOp M i α w, if_neg (hα i), add_zero,
        piOp_comm_xOp M i α (piOp M i w), if_neg (hα i), add_zero]; rfl
    · refine Finset.sum_congr rfl fun j _ => ?_
      change ((fieldOp M j (fieldOp M j (xOp α w)) : polyGaussCore (d := d)) : L2d d) = _
      rw [fieldOp_comm_xOp, fieldOp_comm_xOp]; rfl
  have hH : (inner ℂ (xL α v) (M.innerHam w) : ℂ) = inner ℂ (M.innerHam v) (xL α w) := by
    have h1 : (inner ℂ (xL α v) (M.innerHam w) : ℂ) =
        inner ℂ (v : L2d d) (M.innerHam (xOp α w)) := by
      rw [hact, model_innerHam_apply M w,
        inner_smul_right, inner_smul_right, inner_add_right, inner_add_right,
        inner_sum, inner_sum, inner_sum, inner_sum]
      congr 1; congr 1
      · exact Finset.sum_congr rfl fun i _ => xL_symmetricOn α v _
      · exact Finset.sum_congr rfl fun j _ => xL_symmetricOn α v _
    exact h1.trans (M.symmetric v (xOp α w)).symm
  have hQ : (inner ℂ (xL α v) (qAllL d w) : ℂ) = inner ℂ (qAllL d v) (xL α w) := by
    have h1 := xL_symmetricOn α v (qAllOp d w)
    have h2 : xL α (qAllOp d w) = qAllL d (xOp α w) := congrArg Subtype.val (xOp_comm_qAllOp α w)
    exact h1.trans ((congrArg (inner ℂ (v : L2d d)) h2).trans (qAllL_symmetricOn d v (xOp α w)).symm)
  simp only [modelFlN_apply, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    Complex.conj_ofReal, map_ofNat]
  rw [hH, hQ, xL_symmetricOn α v w]

set_option maxHeartbeats 4000000 in
/-- Every momentum coordinate `x_{M.momentum m}` satisfies
`⟪x v, N w⟫ - ⟪N v, x w⟫ = 2i ⟪π_m v, w⟫`. -/
theorem model_mom_comm_flN (M : Model d k r) (c0 : ℝ) (m : Fin k)
    (v w : polyGaussCore (d := d)) :
    (inner ℂ (xL (M.momentum m) v) (modelFlN M c0 w) : ℂ) -
      inner ℂ (modelFlN M c0 v) (xL (M.momentum m) w) =
      (2 * Complex.I) * inner ℂ (piL M m v) (w : L2d d) := by
  have hpi_comm : ∀ i : Fin k,
      (inner ℂ (xL (M.momentum m) v) (piL M i (piOp M i w)) : ℂ) -
        inner ℂ (piL M i (piOp M i v)) (xL (M.momentum m) w) =
        if i = m then (2 * Complex.I) * inner ℂ (piL M m v) (w : L2d d) else 0 := by
    intro i
    have hL : (inner ℂ (xL (M.momentum m) v) (piL M i (piOp M i w)) : ℂ) =
        inner ℂ (piL M i (xOp (M.momentum m) v)) (piL M i w) :=
      (piL_symmetricOn M i (xOp (M.momentum m) v) (piOp M i w)).symm
    have hR : (inner ℂ (piL M i (piOp M i v)) (xL (M.momentum m) w) : ℂ) =
        inner ℂ (piL M i v) (piL M i (xOp (M.momentum m) w)) :=
      piL_symmetricOn M i (piOp M i v) (xOp (M.momentum m) w)
    calc (inner ℂ (xL (M.momentum m) v) (piL M i (piOp M i w)) : ℂ) -
            inner ℂ (piL M i (piOp M i v)) (xL (M.momentum m) w)
        = inner ℂ (piL M i (xOp (M.momentum m) v)) (piL M i w) -
            inner ℂ (piL M i v) (piL M i (xOp (M.momentum m) w)) := by rw [hL, hR]
      _ = inner ℂ ((piOp M i (xOp (M.momentum m) v) : polyGaussCore (d := d)) : L2d d)
            (piL M i w) -
          inner ℂ (piL M i v)
            ((piOp M i (xOp (M.momentum m) w) : polyGaussCore (d := d)) : L2d d) := rfl
      _ = _ := by
        rw [piOp_comm_xOp M i (M.momentum m) v, piOp_comm_xOp M i (M.momentum m) w]
        by_cases him : i = m
        · subst him
          rw [if_pos rfl, if_pos rfl, if_pos rfl]
          push_cast
          rw [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right]
          have hmid : (inner ℂ (xL (M.momentum i) (piOp M i v)) (piL M i w) : ℂ) =
              inner ℂ (piL M i v) (xL (M.momentum i) (piOp M i w)) :=
            xL_symmetricOn (M.momentum i) (piOp M i v) (piOp M i w)
          have hconj : starRingEnd ℂ (-Complex.I) = Complex.I := by simp
          have hpi_sym := (piL_symmetricOn M i v w).symm
          change inner ℂ (xL (M.momentum i) (piOp M i v)) (piL M i w) +
              starRingEnd ℂ (-Complex.I) * inner ℂ (v : L2d d) (piL M i w) -
              (inner ℂ (piL M i v) (xL (M.momentum i) (piOp M i w)) +
                (-Complex.I) * inner ℂ (piL M i v) (w : L2d d)) = _
          rw [hmid, hconj, hpi_sym]; ring
        · have hne : M.momentum i ≠ M.momentum m := fun h => him (M.distinct h)
          rw [if_neg hne, if_neg hne, if_neg him, add_zero, add_zero]
          exact sub_eq_zero.mpr (xL_symmetricOn (M.momentum m) (piOp M i v) (piOp M i w))
  have hH_comm :
      (inner ℂ (xL (M.momentum m) v) (M.innerHam w) : ℂ) -
        inner ℂ (M.innerHam v) (xL (M.momentum m) w) =
        Complex.I * inner ℂ (piL M m v) (w : L2d d) := by
    rw [model_innerHam_apply M v, model_innerHam_apply M w,
      inner_smul_right, inner_smul_left, Complex.conj_ofReal,
      inner_add_right, inner_add_left, inner_sum, sum_inner, inner_sum, sum_inner]
    have hfld : ∀ j : Fin r,
        (inner ℂ (xL (M.momentum m) v)
          ((fieldOp M j (fieldOp M j w) : polyGaussCore (d := d)) : L2d d) : ℂ) =
        inner ℂ ((fieldOp M j (fieldOp M j v) : polyGaussCore (d := d)) : L2d d)
          (xL (M.momentum m) w) := by
      intro j
      have h1 := xL_symmetricOn (M.momentum m) v (fieldOp M j (fieldOp M j w))
      have hcomm : xL (M.momentum m) (fieldOp M j (fieldOp M j w)) =
          ((fieldOp M j (fieldOp M j (xOp (M.momentum m) w)) : polyGaussCore (d := d)) : L2d d) := by
        change ((xOp (M.momentum m) (fieldOp M j (fieldOp M j w)) : polyGaussCore (d := d)) : L2d d) = _
        rw [← fieldOp_comm_xOp, ← fieldOp_comm_xOp]
      have hs1 := fieldOp_symmetricOn M j v (fieldOp M j (xOp (M.momentum m) w))
      have hs2 := fieldOp_symmetricOn M j (fieldOp M j v) (xOp (M.momentum m) w)
      simp only [LinearMap.comp_apply, Submodule.subtype_apply] at hs1 hs2
      rw [h1, hcomm, ← hs1, ← hs2]; rfl
    have hsum_fld :
        (∑ j : Fin r, (inner ℂ (xL (M.momentum m) v)
          ((fieldOp M j (fieldOp M j w) : polyGaussCore (d := d)) : L2d d) : ℂ)) =
        ∑ j : Fin r, inner ℂ
          ((fieldOp M j (fieldOp M j v) : polyGaussCore (d := d)) : L2d d)
          (xL (M.momentum m) w) := Finset.sum_congr rfl fun j _ => hfld j
    rw [hsum_fld]
    have hsum_pi :
        (∑ i : Fin k, (inner ℂ (xL (M.momentum m) v) (piL M i (piOp M i w)) : ℂ)) -
          (∑ i : Fin k, inner ℂ (piL M i (piOp M i v)) (xL (M.momentum m) w)) =
        (2 * Complex.I) * inner ℂ (piL M m v) (w : L2d d) := by
      rw [← Finset.sum_sub_distrib, Finset.sum_congr rfl fun i _ => hpi_comm i]; simp
    have hhalf : ((1 / 2 : ℝ) : ℂ) * (2 * Complex.I) = Complex.I := by push_cast; ring
    calc ((1 / 2 : ℝ) : ℂ) *
            ((∑ i : Fin k, inner ℂ (xL (M.momentum m) v) (piL M i (piOp M i w))) +
              ∑ j : Fin r, inner ℂ ((fieldOp M j (fieldOp M j v) : polyGaussCore (d := d)) : L2d d)
                (xL (M.momentum m) w)) -
          ((1 / 2 : ℝ) : ℂ) *
            ((∑ i : Fin k, inner ℂ (piL M i (piOp M i v)) (xL (M.momentum m) w)) +
              ∑ j : Fin r, inner ℂ ((fieldOp M j (fieldOp M j v) : polyGaussCore (d := d)) : L2d d)
                (xL (M.momentum m) w))
        = ((1 / 2 : ℝ) : ℂ) *
            ((∑ i : Fin k, inner ℂ (xL (M.momentum m) v) (piL M i (piOp M i w))) -
              ∑ i : Fin k, inner ℂ (piL M i (piOp M i v)) (xL (M.momentum m) w)) := by ring
      _ = ((1 / 2 : ℝ) : ℂ) * ((2 * Complex.I) * inner ℂ (piL M m v) (w : L2d d)) := by
          rw [hsum_pi]
      _ = Complex.I * inner ℂ (piL M m v) (w : L2d d) := by rw [← mul_assoc, hhalf]
  have hQ_comm : (inner ℂ (xL (M.momentum m) v) (qAllL d w) : ℂ) =
      inner ℂ (qAllL d v) (xL (M.momentum m) w) := by
    have h1 := xL_symmetricOn (M.momentum m) v (qAllOp d w)
    have h2 : xL (M.momentum m) (qAllOp d w) = qAllL d (xOp (M.momentum m) w) :=
      congrArg Subtype.val (xOp_comm_qAllOp (M.momentum m) w)
    exact h1.trans ((congrArg (inner ℂ (v : L2d d)) h2).trans
      (qAllL_symmetricOn d v (xOp (M.momentum m) w)).symm)
  simp only [modelFlN_apply, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    Complex.conj_ofReal, map_ofNat]
  rw [hQ_comm, xL_symmetricOn (M.momentum m) v w]
  linear_combination (2 : ℂ) * hH_comm

private theorem inner_modelH_qAll (M : Model d k r) (x : polyGaussCore (d := d)) :
    (inner ℂ (M.innerHam x) (qAllL d x) : ℂ) =
      ((1 / 2 : ℝ) : ℂ) *
        ((∑ i : Fin k, (((quadForm (qAllL d) (piOp M i x) : ℝ) : ℂ) +
            ((-2 : ℂ) * Complex.I) * (inner ℂ (piL M i x) (xL (M.momentum i) x) : ℂ))) +
          ∑ j : Fin r, ((quadForm (qAllL d) (fieldOp M j x) : ℝ) : ℂ)) := by
  have hpi : ∀ i : Fin k, (inner ℂ (piL M i (piOp M i x)) (qAllL d x) : ℂ) =
      ((quadForm (qAllL d) (piOp M i x) : ℝ) : ℂ) +
        ((-2 : ℂ) * Complex.I) * (inner ℂ (piL M i x) (xL (M.momentum i) x) : ℂ) := by
    intro i
    have hsym := piL_symmetricOn M i (piOp M i x) (qAllOp d x)
    have hsplit : piL M i (qAllOp d x) =
        qAllL d (piOp M i x) + ((-2 : ℂ) * Complex.I) • xL (M.momentum i) x := by
      change ((piOp M i (qAllOp d x) : polyGaussCore (d := d)) : L2d d) = _
      rw [piOp_comm_qAllOp M i x]; push_cast; rfl
    change inner ℂ (piL M i (piOp M i x)) ((qAllOp d x : polyGaussCore (d := d)) : L2d d) = _
    rw [hsym, hsplit, inner_add_right, inner_smul_right]
    congr 1
    exact Complex.ext (by simp [quadForm])
      (by simpa using quadForm_im (qAllL d) (qAllL_symmetricOn d) (piOp M i x))
  have hfld : ∀ j : Fin r,
      (inner ℂ ((fieldOp M j (fieldOp M j x) : polyGaussCore (d := d)) : L2d d) (qAllL d x) : ℂ) =
      ((quadForm (qAllL d) (fieldOp M j x) : ℝ) : ℂ) := by
    intro j
    have hs := fieldOp_symmetricOn M j (fieldOp M j x) (qAllOp d x)
    simp only [LinearMap.comp_apply, Submodule.subtype_apply] at hs
    have hc : ((fieldOp M j (qAllOp d x) : polyGaussCore (d := d)) : L2d d) =
        qAllL d (fieldOp M j x) := congrArg Subtype.val (fieldOp_comm_qAllOp M j x)
    change inner ℂ ((fieldOp M j (fieldOp M j x) : polyGaussCore (d := d)) : L2d d)
      ((qAllOp d x : polyGaussCore (d := d)) : L2d d) = _
    rw [hs, hc]
    exact Complex.ext (by simp [quadForm])
      (by simpa using quadForm_im (qAllL d) (qAllL_symmetricOn d) (fieldOp M j x))
  rw [model_innerHam_apply M x, inner_smul_left, Complex.conj_ofReal,
    inner_add_left, sum_inner, sum_inner]
  congr 1; congr 1
  · exact Finset.sum_congr rfl fun i _ => hpi i
  · exact Finset.sum_congr rfl fun j _ => hfld j

private theorem abs_re_im_inner_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (a b : E) :
    |(inner ℂ a b : ℂ).re| ≤ (1 / 2 : ℝ) * (‖a‖ ^ 2 + ‖b‖ ^ 2) ∧
    |(inner ℂ a b : ℂ).im| ≤ (1 / 2 : ℝ) * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
  have hre := (Complex.abs_re_le_norm (inner ℂ a b : ℂ)).trans (norm_inner_le_norm a b)
  have him := (Complex.abs_im_le_norm (inner ℂ a b : ℂ)).trans (norm_inner_le_norm a b)
  constructor <;> nlinarith [sq_nonneg (‖a‖ - ‖b‖)]

private theorem sum_mom_xL_le_qAll (M : Model d k r) (x : polyGaussCore (d := d)) :
    ∑ i : Fin k, ‖xL (M.momentum i) x‖ ^ 2 ≤ quadForm (qAllL d) x := by
  rw [qAllL_quadForm]
  have hsub := Finset.sum_le_sum_of_subset_of_nonneg (s := modelS M)
    (Finset.subset_univ _) (fun α _ _ => sq_nonneg (‖xL α x‖))
    (f := fun α => ‖xL α x‖ ^ 2)
  rwa [modelS, Finset.sum_image (fun a _ b _ h => M.distinct h)] at hsub

/-- **Generic Faris–Lavine commutator bound:** `|i[M.innerHam, modelFlN M c₀]| ≤ modelFlN M c₀`. -/
theorem model_commForm_le (M : Model d k r) {c0 : ℝ} (hc0 : 0 ≤ c0)
    (x : polyGaussCore (d := d)) :
    |commForm M.innerHam (modelFlN M c0) x| ≤ 1 * quadForm (modelFlN M c0) x := by
  have h1 : (inner ℂ (M.innerHam x) (M.innerHam x) : ℂ).im = 0 := by
    rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]; norm_cast
  have h2 : (inner ℂ (M.innerHam x) (x : L2d d) : ℂ).im = 0 :=
    inner_apply_self_im _ M.symmetric x
  have himN : (inner ℂ (M.innerHam x) (modelFlN M c0 x) : ℂ).im =
      (inner ℂ (M.innerHam x) (qAllL d x) : ℂ).im := by
    rw [modelFlN_apply, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right,
      Complex.add_im, Complex.add_im, Complex.mul_im, Complex.mul_im, h1, h2]
    simp
  have himQ : (inner ℂ (M.innerHam x) (qAllL d x) : ℂ).im =
      -(∑ i : Fin k, (inner ℂ (piL M i x) (xL (M.momentum i) x) : ℂ).re) := by
    rw [inner_modelH_qAll M x, Complex.mul_im]
    simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
      Complex.add_im, Complex.im_sum, Finset.sum_const_zero, im_neg_two_I_mul, zero_add]
    rw [← Finset.mul_sum]; ring
  set kin : ℝ := ∑ i : Fin k, ‖piL M i x‖ ^ 2
  set harM : ℝ := ∑ i : Fin k, ‖xL (M.momentum i) x‖ ^ 2
  have hS : |∑ i : Fin k, (inner ℂ (piL M i x) (xL (M.momentum i) x) : ℂ).re| ≤
      (1 / 2 : ℝ) * (kin + harM) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [show (1 / 2 : ℝ) * (kin + harM) =
        ∑ i : Fin k, (1 / 2 : ℝ) * (‖piL M i x‖ ^ 2 + ‖xL (M.momentum i) x‖ ^ 2) by
      simp [kin, harM, ← Finset.sum_add_distrib, Finset.mul_sum]]
    exact Finset.sum_le_sum fun i _ => (abs_re_im_inner_le _ _).1
  have hquad : kin + harM ≤ quadForm (modelFlN M c0) x := by
    rw [modelFlN_quadForm, model_innerHam_quadForm]
    have hf : (0 : ℝ) ≤ ∑ j : Fin r, ‖((fieldOp M j x : polyGaussCore (d := d)) : L2d d)‖ ^ 2 := by
      positivity
    have hx : 0 ≤ c0 * ‖(x : L2d d)‖ ^ 2 := by positivity
    linarith [sum_mom_xL_le_qAll M x]
  rw [commForm_eq, himN, himQ, one_mul]
  rw [show -2 * -(∑ i : Fin k, (inner ℂ (piL M i x) (xL (M.momentum i) x) : ℂ).re) =
      2 * (∑ i : Fin k, (inner ℂ (piL M i x) (xL (M.momentum i) x) : ℂ).re) by ring]
  rw [abs_mul, abs_two]
  linarith

set_option maxHeartbeats 4000000 in
/-- **Generic relative bound:** `‖M.innerHam x‖ ≤ ‖(modelFlN M c₀ + 1) x‖`. -/
theorem model_norm_le_shift (M : Model d k r) {c0 : ℝ} (hc0 : 0 ≤ c0)
    (x : polyGaussCore (d := d)) :
    ‖M.innerHam x‖ ≤ 1 * ‖modelFlN M c0 x + (x : L2d d)‖ := by
  set kin : ℝ := ∑ i : Fin k, ‖piL M i x‖ ^ 2
  set harM : ℝ := ∑ i : Fin k, ‖xL (M.momentum i) x‖ ^ 2
  set harAll : ℝ := quadForm (qAllL d) x
  set fld : ℝ := ∑ j : Fin r, ‖((fieldOp M j x : polyGaussCore (d := d)) : L2d d)‖ ^ 2
  set nx : ℝ := ‖(x : L2d d)‖
  set nH : ℝ := ‖M.innerHam x‖
  set b : L2d d := qAllL d x + (((c0 + 1 : ℝ)) : ℂ) • (x : L2d d)
  have hsum : modelFlN M c0 x + (x : L2d d) = (2 : ℂ) • M.innerHam x + b := by
    rw [modelFlN_apply]; dsimp [b]; push_cast; module
  have hHself : (inner ℂ (M.innerHam x) (x : L2d d) : ℂ).re = quadForm M.innerHam x := by
    rw [quadForm, ← M.symmetric x x]
  have hhar_le : harM ≤ harAll := sum_mom_xL_le_qAll M x
  have hcrossge : -(1 / 2 : ℝ) * (kin + harM) ≤
      (inner ℂ (M.innerHam x) (qAllL d x) : ℂ).re := by
    rw [inner_modelH_qAll M x, Complex.mul_re]
    simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.add_re, Complex.re_sum, re_neg_two_I_mul]
    have h1 : ∀ i : Fin k, -(‖piL M i x‖ ^ 2 + ‖xL (M.momentum i) x‖ ^ 2) ≤
        quadForm (qAllL d) (piOp M i x) +
          2 * (inner ℂ (piL M i x) (xL (M.momentum i) x) : ℂ).im := fun i => by
      have ha := abs_re_im_inner_le (piL M i x) (xL (M.momentum i) x)
      have hq := qAllL_quadForm_nonneg (piOp M i x)
      linarith [neg_abs_le (inner ℂ (piL M i x) (xL (M.momentum i) x) : ℂ).im, ha.2]
    have h2 : -(kin + harM) ≤ ∑ i : Fin k, (quadForm (qAllL d) (piOp M i x) +
        2 * (inner ℂ (piL M i x) (xL (M.momentum i) x) : ℂ).im) := by
      have heq : ∑ i : Fin k, -(‖piL M i x‖ ^ 2 + ‖xL (M.momentum i) x‖ ^ 2) =
          -(kin + harM) := by rw [Finset.sum_neg_distrib, Finset.sum_add_distrib]
      rw [← heq]; exact Finset.sum_le_sum fun i _ => h1 i
    have h3 : (0 : ℝ) ≤ ∑ j : Fin r, quadForm (qAllL d) (fieldOp M j x) :=
      Finset.sum_nonneg fun j _ => qAllL_quadForm_nonneg _
    linarith
  have hQself : (inner ℂ (qAllL d x) (x : L2d d) : ℂ).re = harAll := by
    dsimp only [harAll, quadForm]; rw [qAllL_symmetricOn d x x]
  have hbsq : 2 * harAll + nx ^ 2 ≤ ‖b‖ ^ 2 := by
    have hsm : ((c0 + 1 : ℝ) : ℂ) • (x : L2d d) = (c0 + 1 : ℝ) • (x : L2d d) :=
      Complex.coe_smul (c0 + 1) (x : L2d d)
    have hexp : ‖b‖ ^ 2 = ‖qAllL d x‖ ^ 2 +
        2 * ((c0 + 1) * (inner ℂ (qAllL d x) (x : L2d d) : ℂ).re) +
        (c0 + 1) ^ 2 * nx ^ 2 := by
      dsimp [b]
      rw [norm_add_sq_re]
      have hre_s : (inner ℂ (qAllL d x) ((c0 + 1 : ℝ) • (x : L2d d)) : ℂ).re =
          (c0 + 1) * (inner ℂ (qAllL d x) (x : L2d d) : ℂ).re := by
        rw [← hsm, inner_smul_right, Complex.re_ofReal_mul]
      have hnorm_s : ‖(c0 + 1 : ℝ) • (x : L2d d)‖ ^ 2 = (c0 + 1) ^ 2 * nx ^ 2 := by
        rw [← hsm, norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
      rw [hre_s, hnorm_s]
    rw [hexp, hQself]
    have h1 : 0 ≤ ‖qAllL d x‖ ^ 2 := sq_nonneg _
    have h2 : 0 ≤ harAll := qAllL_quadForm_nonneg x
    nlinarith [sq_nonneg nx, mul_nonneg hc0 h2, mul_nonneg hc0 (sq_nonneg nx),
      mul_nonneg (sq_nonneg c0) (sq_nonneg nx)]
  have hkinle : kin ≤ nH ^ 2 + nx ^ 2 := by
    have hcs0 : (inner ℂ (M.innerHam x) (x : L2d d) : ℂ).re ≤ nH * nx :=
      (Complex.re_le_norm (inner ℂ (M.innerHam x) (x : L2d d) : ℂ)).trans
        (norm_inner_le_norm (M.innerHam x) (x : L2d d))
    have hqeq := model_innerHam_quadForm M x
    have hf0 : 0 ≤ ∑ j : Fin r, ‖((fieldOp M j x : polyGaussCore (d := d)) : L2d d)‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hkin_le_2q : kin ≤ 2 * quadForm M.innerHam x := by
      rw [hqeq]; change kin ≤ _; linarith
    nlinarith [sq_nonneg (nH - nx), hHself, hcs0, hkin_le_2q]
  have hmain : 2 * nH ^ 2 - nx ^ 2 ≤ ‖modelFlN M c0 x + (x : L2d d)‖ ^ 2 := by
    rw [hsum, norm_add_sq_re]
    have hcross : (inner ℂ ((2 : ℂ) • M.innerHam x) b : ℂ).re =
        2 * ((inner ℂ (M.innerHam x) (qAllL d x) : ℂ).re +
          (c0 + 1) * (inner ℂ (M.innerHam x) (x : L2d d) : ℂ).re) := by
      dsimp [b]
      rw [inner_smul_left, inner_add_right,
        show (c0 + 1 : ℝ) • (x : L2d d) = ((c0 + 1 : ℝ) : ℂ) • (x : L2d d) from
          (Complex.coe_smul (c0 + 1) (x : L2d d)).symm,
        inner_smul_right]
      simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
        map_ofNat, Complex.re_ofNat, Complex.im_ofNat, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero, add_zero]
    have hnormsq : ‖(2 : ℂ) • M.innerHam x‖ ^ 2 = 4 * nH ^ 2 := by
      rw [norm_smul, mul_pow]; norm_num; rfl
    rw [hnormsq, hcross, hHself]
    have hq0 : 0 ≤ quadForm M.innerHam x := M.nonneg x
    nlinarith [hcrossge, hhar_le, hbsq, hkinle, mul_nonneg hc0 hq0]
  have hxle : nx ≤ ‖modelFlN M c0 x + (x : L2d d)‖ :=
    norm_le_norm_shift (modelFlN M c0) (modelFlN_quadForm_nonneg M hc0) x
  rw [one_mul]
  nlinarith [hmain, hxle, norm_nonneg (x : L2d d), norm_nonneg (M.innerHam x),
    norm_nonneg (modelFlN M c0 x + (x : L2d d))]

/-- Every coordinate multiplier `x_α` is bounded by `‖(modelFlN M c₀ + 1) x‖`. -/
theorem model_coord_norm_le_shift (M : Model d k r) {c0 : ℝ} (hc0 : 0 ≤ c0)
    (α : Fin d) (x : polyGaussCore (d := d)) :
    ‖xL α x‖ ≤ ‖modelFlN M c0 x + (x : L2d d)‖ := by
  have h1 : ‖xL α x‖ ^ 2 ≤ quadForm (modelFlN M c0) x := by
    rw [modelFlN_quadForm, qAllL_quadForm]
    have hα := Finset.single_le_sum (f := fun β : Fin d => ‖xL β x‖ ^ 2)
      (fun β _ => sq_nonneg _) (Finset.mem_univ α)
    have hH := M.nonneg x
    have hc : 0 ≤ c0 * ‖(x : L2d d)‖ ^ 2 := by positivity
    linarith
  have h2 : quadForm (modelFlN M c0) x ≤
      ‖(x : L2d d)‖ * ‖modelFlN M c0 x + (x : L2d d)‖ := by
    have hq : quadForm (modelFlN M c0) x + ‖(x : L2d d)‖ ^ 2 =
        (inner ℂ (x : L2d d) (modelFlN M c0 x + (x : L2d d)) : ℂ).re := by
      rw [quadForm, inner_add_right, Complex.add_re]
      congr 1
      rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]; norm_cast
    have hcs := (Complex.re_le_norm
      (inner ℂ (x : L2d d) (modelFlN M c0 x + (x : L2d d)) : ℂ)).trans (norm_inner_le_norm _ _)
    nlinarith [sq_nonneg ‖(x : L2d d)‖]
  have h3 : ‖(x : L2d d)‖ ≤ ‖modelFlN M c0 x + (x : L2d d)‖ :=
    norm_le_norm_shift (modelFlN M c0) (modelFlN_quadForm_nonneg M hc0) x
  nlinarith [h1, h2, h3, norm_nonneg (xL α x), norm_nonneg (x : L2d d),
    norm_nonneg (modelFlN M c0 x + (x : L2d d))]

theorem model_pi_sq_le_quadForm (M : Model d k r) {c0 : ℝ} (hc0 : 0 ≤ c0)
    (i : Fin k) (x : polyGaussCore (d := d)) :
    ‖piL M i x‖ ^ 2 ≤ quadForm (modelFlN M c0) x := by
  rw [modelFlN_quadForm, model_innerHam_quadForm]
  have hi := Finset.single_le_sum (f := fun m : Fin k => ‖piL M m x‖ ^ 2)
    (fun m _ => sq_nonneg _) (Finset.mem_univ i)
  have hf : (0 : ℝ) ≤ ∑ j : Fin r, ‖((fieldOp M j x : polyGaussCore (d := d)) : L2d d)‖ ^ 2 := by
    positivity
  have hq := qAllL_quadForm_nonneg x
  have hc : 0 ≤ c0 * ‖(x : L2d d)‖ ^ 2 := by positivity
  linarith

theorem model_norm_sq_le_quadForm (M : Model d k r) {c0 : ℝ} (hc0 : 1 ≤ c0)
    (x : polyGaussCore (d := d)) :
    ‖(x : L2d d)‖ ^ 2 ≤ quadForm (modelFlN M c0) x := by
  rw [modelFlN_quadForm]
  have hH := M.nonneg x
  have hQ := qAllL_quadForm_nonneg x
  nlinarith [sq_nonneg ‖(x : L2d d)‖]

end GenericModel

/-! ## Layer B — Abstract coupled Hilbert-space Faris–Lavine theorem -/

section AbstractCoupled

/-- The coupled Hilbert space `H ⊗ ℓ²(ι)`. -/
abbrev CoupledSpace (H ι : Type) [Fintype ι] : Type := PiLp 2 (fun _ : ι => H)

/-- The dense coupled core: every internal component lies in `D`. -/
def coupledCore {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (D : Submodule ℂ H) (ι : Type) [Fintype ι] : Submodule ℂ (CoupledSpace H ι) where
  carrier := {u | ∀ s : ι, u.ofLp s ∈ D}
  add_mem' ha hb s := Submodule.add_mem _ (ha s) (hb s)
  zero_mem' _ := Submodule.zero_mem _
  smul_mem' c _ ha s := Submodule.smul_mem _ c (ha s)

theorem coupledSpace_norm_sq {H ι : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [Fintype ι] (u : CoupledSpace H ι) :
    ‖u‖ ^ 2 = ∑ s : ι, ‖u.ofLp s‖ ^ 2 := by
  rw [PiLp.norm_eq_of_L2]
  exact Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem coupledCore_dense {H ι : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [Fintype ι] [Nonempty ι] {D : Submodule ℂ H} (hd : Dense (D : Set H)) :
    Dense (coupledCore D ι : Set (CoupledSpace H ι)) := by
  rw [Metric.dense_iff]
  intro g r hr
  set n : ℝ := (Fintype.card ι : ℝ) + 1
  have hn : 0 < n := by positivity
  have hδ : 0 < r / n := div_pos hr hn
  have hex : ∀ s : ι, ∃ f : H, f ∈ (D : Set H) ∧ dist f (g.ofLp s) < r / n := by
    intro s
    obtain ⟨f, hf⟩ := Metric.dense_iff.mp hd (g.ofLp s) (r / n) hδ
    rw [Set.mem_inter_iff, Metric.mem_ball] at hf
    exact ⟨f, hf.2, hf.1⟩
  choose f hfmem hfdist using hex
  refine ⟨WithLp.toLp 2 f, ?_, fun s => hfmem s⟩
  rw [Metric.mem_ball, dist_eq_norm]
  have hsq : ‖WithLp.toLp 2 f - g‖ ^ 2 < r ^ 2 := by
    rw [coupledSpace_norm_sq]
    have hle : ∑ s : ι, ‖f s - g.ofLp s‖ ^ 2 ≤ (Fintype.card ι : ℝ) * (r / n) ^ 2 := by
      calc ∑ s : ι, ‖f s - g.ofLp s‖ ^ 2
          ≤ ∑ _s : ι, (r / n) ^ 2 := Finset.sum_le_sum fun s _ =>
            pow_le_pow_left₀ (norm_nonneg _) (by simpa [dist_eq_norm] using (hfdist s).le) 2
        _ = (Fintype.card ι : ℝ) * (r / n) ^ 2 := by simp
    have hlt : (Fintype.card ι : ℝ) * (r / n) ^ 2 < r ^ 2 := by
      have hcard : (Fintype.card ι : ℝ) < n ^ 2 := by
        dsimp [n]
        have hpos : (1 : ℝ) ≤ (Fintype.card ι : ℝ) := by
          exact_mod_cast Fintype.card_pos (α := ι)
        nlinarith
      calc (Fintype.card ι : ℝ) * (r / n) ^ 2
          = (Fintype.card ι : ℝ) * (r ^ 2 / n ^ 2) := by rw [div_pow]
        _ < n ^ 2 * (r ^ 2 / n ^ 2) := mul_lt_mul_of_pos_right hcard (by positivity)
        _ = r ^ 2 := by field_simp
    exact lt_of_le_of_lt hle hlt
  nlinarith [norm_nonneg (WithLp.toLp 2 f - g)]

/-- Action of a finite complex matrix `M` on the internal factor of `CoupledSpace H ι`. -/
def matAct {H ι : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Fintype ι]
    (M : Matrix ι ι ℂ) : CoupledSpace H ι →ₗ[ℂ] CoupledSpace H ι where
  toFun u := WithLp.toLp 2 fun s => ∑ t : ι, M s t • u.ofLp t
  map_add' u v := by
    apply WithLp.ofLp_injective; funext s; simp [smul_add, Finset.sum_add_distrib]
  map_smul' c u := by
    apply WithLp.ofLp_injective; funext s
    simp only [WithLp.ofLp_smul, Pi.smul_apply, RingHom.id_apply, Finset.smul_sum]
    exact Finset.sum_congr rfl fun t _ => (smul_comm c (M s t) (u.ofLp t)).symm

@[simp] theorem matAct_ofLp {H ι : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [Fintype ι] (M : Matrix ι ι ℂ) (u : CoupledSpace H ι) (s : ι) :
    (matAct M u).ofLp s = ∑ t : ι, M s t • u.ofLp t := rfl

/-- Frobenius norm of a finite complex matrix. -/
def frobNorm {ι : Type} [Fintype ι] (M : Matrix ι ι ℂ) : ℝ :=
  Real.sqrt (∑ s : ι, ∑ t : ι, ‖M s t‖ ^ 2)

theorem frobNorm_nonneg {ι : Type} [Fintype ι] (M : Matrix ι ι ℂ) : 0 ≤ frobNorm M :=
  Real.sqrt_nonneg _

theorem norm_matAct_le {H ι : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Fintype ι]
    (M : Matrix ι ι ℂ) (u : CoupledSpace H ι) :
    ‖matAct M u‖ ≤ frobNorm M * ‖u‖ := by
  have hsq : ‖matAct M u‖ ^ 2 ≤ frobNorm M ^ 2 * ‖u‖ ^ 2 := by
    rw [coupledSpace_norm_sq, frobNorm,
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _),
      coupledSpace_norm_sq, Finset.sum_mul]
    refine Finset.sum_le_sum fun s _ => ?_
    have htri : ‖∑ t : ι, M s t • u.ofLp t‖ ≤ ∑ t : ι, ‖M s t‖ * ‖u.ofLp t‖ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun t _ => by rw [norm_smul])
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun t => ‖M s t‖) (fun t => ‖u.ofLp t‖)
    exact (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans hcs
  have hr : 0 ≤ frobNorm M * ‖u‖ := mul_nonneg (frobNorm_nonneg M) (norm_nonneg u)
  nlinarith [norm_nonneg (matAct M u), hsq, hr]

theorem matAct_symmetric_of_hermitian {H ι : Type} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [Fintype ι] (M : Matrix ι ι ℂ) (hM : M.conjTranspose = M)
    (u v : CoupledSpace H ι) :
    (inner ℂ (matAct M u) v : ℂ) = inner ℂ u (matAct M v) := by
  simp only [PiLp.inner_apply, matAct_ofLp, sum_inner, inner_sum, inner_smul_left, inner_smul_right]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun s _ => ?_
  have hentry : starRingEnd ℂ (M s t) = M t s := by
    have := congrFun (congrFun hM t) s; simpa [Matrix.conjTranspose_apply] using this
  rw [hentry]

/-- Componentwise action `T ⊗ I` of a core operator `T : D →ₗ[ℂ] H`. -/
def compOp {H ι : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Fintype ι]
    {D : Submodule ℂ H} (T : D →ₗ[ℂ] H) :
    coupledCore D ι →ₗ[ℂ] CoupledSpace H ι where
  toFun u := WithLp.toLp 2 fun s => T ⟨u.1.ofLp s, u.2 s⟩
  map_add' u v := by
    apply WithLp.ofLp_injective; funext s
    exact map_add T ⟨u.1.ofLp s, u.2 s⟩ ⟨v.1.ofLp s, v.2 s⟩
  map_smul' c u := by
    apply WithLp.ofLp_injective; funext s
    exact map_smul T c ⟨u.1.ofLp s, u.2 s⟩

@[simp] theorem compOp_ofLp {H ι : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [Fintype ι] {D : Submodule ℂ H} (T : D →ₗ[ℂ] H) (u : coupledCore D ι) (s : ι) :
    (compOp T u).ofLp s = T ⟨u.1.ofLp s, u.2 s⟩ := rfl

/-- Product operator `T ⊗ M = (I ⊗ M)(T ⊗ I)` on `coupledCore D ι`. -/
def tensorMatOp {H ι : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Fintype ι]
    {D : Submodule ℂ H} (T : D →ₗ[ℂ] H) (M : Matrix ι ι ℂ) :
    coupledCore D ι →ₗ[ℂ] CoupledSpace H ι :=
  matAct M ∘ₗ compOp T

@[simp] theorem tensorMatOp_ofLp {H ι : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [Fintype ι] {D : Submodule ℂ H} (T : D →ₗ[ℂ] H) (M : Matrix ι ι ℂ)
    (u : coupledCore D ι) (s : ι) :
    (tensorMatOp T M u).ofLp s = ∑ t : ι, M s t • T ⟨u.1.ofLp t, u.2 t⟩ := rfl

theorem compOp_symmetricOn {H ι : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [Fintype ι] {D : Submodule ℂ H} (T : D →ₗ[ℂ] H) (hT : SymmetricOn D T) :
    SymmetricOn (coupledCore D ι) (compOp T) := by
  intro u v
  simp only [PiLp.inner_apply, compOp_ofLp]
  exact Finset.sum_congr rfl fun s _ => hT ⟨u.1.ofLp s, u.2 s⟩ ⟨v.1.ofLp s, v.2 s⟩

theorem tensorMatOp_symmetricOn {H ι : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [Fintype ι] {D : Submodule ℂ H} (T : D →ₗ[ℂ] H) (hT : SymmetricOn D T)
    (M : Matrix ι ι ℂ) (hM : M.conjTranspose = M) :
    SymmetricOn (coupledCore D ι) (tensorMatOp T M) := by
  intro u v
  simp only [PiLp.inner_apply, tensorMatOp_ofLp, sum_inner, inner_sum,
    inner_smul_left, inner_smul_right]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun s _ => ?_
  have hentry : starRingEnd ℂ (M s t) = M t s := by
    have := congrFun (congrFun hM t) s; simpa [Matrix.conjTranspose_apply] using this
  rw [hentry, hT ⟨u.1.ofLp t, u.2 t⟩ ⟨v.1.ofLp s, v.2 s⟩]

/-- Abstract scalar data satisfying the direct-Fourier Faris–Lavine hypotheses. -/
structure CoupledScalarData (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (D : Submodule ℂ H) (nK nQ : ℕ) where
  dense : Dense (D : Set H)
  H_B : D →ₗ[ℂ] H
  N_B : D →ₗ[ℂ] H
  K_ops : Fin nK → D →ₗ[ℂ] H
  Q_ops : Fin nQ → D →ₗ[ℂ] H
  P_ops : Fin nQ → D →ₗ[ℂ] H
  H_B_sym : SymmetricOn D H_B
  N_B_sym : SymmetricOn D N_B
  N_B_nonneg : ∀ x : D, 0 ≤ quadForm N_B x
  N_B_esa : EssentiallySelfAdjointOn D N_B
  K_sym : ∀ j, SymmetricOn D (K_ops j)
  Q_sym : ∀ m, SymmetricOn D (Q_ops m)
  K_comm_N : ∀ j (v w : D), (inner ℂ (K_ops j v) (N_B w) : ℂ) = inner ℂ (N_B v) (K_ops j w)
  Q_comm_N : ∀ m (v w : D),
    (inner ℂ (Q_ops m v) (N_B w) : ℂ) - inner ℂ (N_B v) (Q_ops m w) =
      (2 * Complex.I) * inner ℂ (P_ops m v) (w : H)
  H_B_comm_le : ∀ x : D, |commForm H_B N_B x| ≤ quadForm N_B x
  H_B_norm_le : ∀ x : D, ‖H_B x‖ ≤ ‖N_B x + (x : H)‖
  K_norm_le : ∀ j (x : D), ‖K_ops j x‖ ≤ ‖N_B x + (x : H)‖
  Q_norm_le : ∀ m (x : D), ‖Q_ops m x‖ ≤ ‖N_B x + (x : H)‖
  P_sq_le : ∀ m (x : D), ‖P_ops m x‖ ^ 2 ≤ quadForm N_B x
  norm_sq_le : ∀ x : D, ‖(x : H)‖ ^ 2 ≤ quadForm N_B x

/-- Hermitian internal coupling matrices: `nK` Dirac matrices, `nQ` field-coupling matrices,
and internal mass matrix `M₀`. -/
structure CoupledMatrixData (ι : Type) [Fintype ι] (nK nQ : ℕ) where
  diracA : Fin nK → Matrix ι ι ℂ
  diracA_herm : ∀ j, (diracA j).conjTranspose = diracA j
  fieldJ : Fin nQ → Matrix ι ι ℂ
  fieldJ_herm : ∀ m, (fieldJ m).conjTranspose = fieldJ m
  massM0 : Matrix ι ι ℂ
  massM0_herm : massM0.conjTranspose = massM0

variable {H ι : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable [Fintype ι] [DecidableEq ι] {D : Submodule ℂ H} {nK nQ : ℕ}

/-- The abstract coupled Hamiltonian `H_B ⊗ I + Σ K_j ⊗ α^j + Σ Q_m ⊗ J_m + I ⊗ M₀`. -/
def coupledFullHam (S : CoupledScalarData H D nK nQ) (C : CoupledMatrixData ι nK nQ) :
    coupledCore D ι →ₗ[ℂ] CoupledSpace H ι :=
  compOp S.H_B +
    (∑ j : Fin nK, tensorMatOp (S.K_ops j) (C.diracA j)) +
    (∑ m : Fin nQ, tensorMatOp (S.Q_ops m) (C.fieldJ m)) +
    (matAct C.massM0 ∘ₗ (coupledCore D ι).subtype)

/-- The abstract coupled comparison operator `N_B ⊗ I`. -/
def coupledFullN (S : CoupledScalarData H D nK nQ) :
    coupledCore D ι →ₗ[ℂ] CoupledSpace H ι :=
  compOp S.N_B

omit [DecidableEq ι] in
theorem coupledFullHam_symmetricOn (S : CoupledScalarData H D nK nQ)
    (C : CoupledMatrixData ι nK nQ) :
    SymmetricOn (coupledCore D ι) (coupledFullHam S C) := by
  intro u v
  simp only [coupledFullHam, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.comp_apply,
    Submodule.subtype_apply, sum_inner, inner_sum, inner_add_left, inner_add_right]
  rw [compOp_symmetricOn _ S.H_B_sym u v,
    matAct_symmetric_of_hermitian C.massM0 C.massM0_herm u.1 v.1]
  congr 1; congr 1
  · congr 1
    exact Finset.sum_congr rfl fun j _ =>
      tensorMatOp_symmetricOn _ (S.K_sym j) (C.diracA j) (C.diracA_herm j) u v
  · exact Finset.sum_congr rfl fun m _ =>
      tensorMatOp_symmetricOn _ (S.Q_sym m) (C.fieldJ m) (C.fieldJ_herm m) u v

omit [DecidableEq ι] in
theorem coupledFullN_symmetricOn (S : CoupledScalarData H D nK nQ) :
    SymmetricOn (coupledCore D ι) (coupledFullN (ι := ι) S) :=
  compOp_symmetricOn _ S.N_B_sym

omit [DecidableEq ι] in
theorem coupledFullN_quadForm (S : CoupledScalarData H D nK nQ) (u : coupledCore D ι) :
    quadForm (coupledFullN S) u = ∑ s : ι, quadForm S.N_B ⟨u.1.ofLp s, u.2 s⟩ := by
  rw [quadForm, coupledFullN, PiLp.inner_apply, Complex.re_sum]; rfl

omit [DecidableEq ι] in
theorem coupledFullN_quadForm_nonneg (S : CoupledScalarData H D nK nQ) (u : coupledCore D ι) :
    0 ≤ quadForm (coupledFullN S) u := by
  rw [coupledFullN_quadForm]
  exact Finset.sum_nonneg fun s _ => S.N_B_nonneg ⟨u.1.ofLp s, u.2 s⟩

theorem coupledFullN_esa (S : CoupledScalarData H D nK nQ) :
    EssentiallySelfAdjointOn (coupledCore D ι) (coupledFullN (ι := ι) S) := by
  have hdef : ∀ z : ℂ, DeficiencyTrivialAt D S.N_B z →
      DeficiencyTrivialAt (coupledCore D ι) (coupledFullN S) z := by
    intro z hz w hw
    apply WithLp.ofLp_injective; funext s
    refine hz (w.ofLp s) fun v => ?_
    let u : coupledCore D ι :=
      ⟨WithLp.toLp 2 (fun t => if t = s then (v : H) else 0), fun t => by
        by_cases h : t = s
        · simp [h, v.2]
        · simp [h]⟩
    have hwu := hw u
    simp only [coupledFullN, PiLp.inner_apply, compOp_ofLp] at hwu
    rw [Finset.sum_eq_single s] at hwu
    · rw [Finset.sum_eq_single s] at hwu
      · simpa [u] using hwu
      · intro t _ ht; simp [u, ht]
      · intro hs; exact absurd (Finset.mem_univ s) hs
    · intro t _ ht
      have hu0 : (⟨u.1.ofLp t, u.2 t⟩ : D) = 0 := Subtype.ext (by simp [u, ht])
      rw [hu0, map_zero, inner_zero_left]
    · intro hs; exact absurd (Finset.mem_univ s) hs
  exact ⟨hdef _ S.N_B_esa.1, hdef _ S.N_B_esa.2⟩

omit [DecidableEq ι] in
private theorem norm_compOp_le_shift_abs (S : CoupledScalarData H D nK nQ) (T : D →ₗ[ℂ] H)
    (hT : ∀ x : D, ‖T x‖ ≤ ‖S.N_B x + (x : H)‖) (u : coupledCore D ι) :
    ‖compOp T u‖ ≤ ‖coupledFullN S u + (u : CoupledSpace H ι)‖ := by
  have hsq : ‖compOp T u‖ ^ 2 ≤ ‖coupledFullN S u + (u : CoupledSpace H ι)‖ ^ 2 := by
    rw [coupledSpace_norm_sq, coupledSpace_norm_sq]
    exact Finset.sum_le_sum fun s _ =>
      pow_le_pow_left₀ (norm_nonneg _) (hT ⟨u.1.ofLp s, u.2 s⟩) 2
  nlinarith [norm_nonneg (compOp T u), norm_nonneg (coupledFullN S u + (u : CoupledSpace H ι))]

omit [DecidableEq ι] in
theorem coupledFull_norm_le_shift (S : CoupledScalarData H D nK nQ)
    (C : CoupledMatrixData ι nK nQ) (u : coupledCore D ι) :
    ‖coupledFullHam S C u‖ ≤
      (1 + (∑ j : Fin nK, frobNorm (C.diracA j)) +
        (∑ m : Fin nQ, frobNorm (C.fieldJ m)) + frobNorm C.massM0) *
      ‖coupledFullN S u + (u : CoupledSpace H ι)‖ := by
  set R : ℝ := ‖coupledFullN S u + (u : CoupledSpace H ι)‖
  have hH : ‖compOp S.H_B u‖ ≤ R := norm_compOp_le_shift_abs S S.H_B S.H_B_norm_le u
  have hA : ∀ j : Fin nK, ‖tensorMatOp (S.K_ops j) (C.diracA j) u‖ ≤ frobNorm (C.diracA j) * R :=
    fun j => (norm_matAct_le _ _).trans (mul_le_mul_of_nonneg_left
      (norm_compOp_le_shift_abs S (S.K_ops j) (S.K_norm_le j) u) (frobNorm_nonneg _))
  have hJ : ∀ m : Fin nQ, ‖tensorMatOp (S.Q_ops m) (C.fieldJ m) u‖ ≤ frobNorm (C.fieldJ m) * R :=
    fun m => (norm_matAct_le _ _).trans (mul_le_mul_of_nonneg_left
      (norm_compOp_le_shift_abs S (S.Q_ops m) (S.Q_norm_le m) u) (frobNorm_nonneg _))
  have hu : ‖(u : CoupledSpace H ι)‖ ≤ R :=
    norm_le_norm_shift (coupledFullN S) (coupledFullN_quadForm_nonneg S) u
  have hM : ‖matAct C.massM0 (u : CoupledSpace H ι)‖ ≤ frobNorm C.massM0 * R :=
    (norm_matAct_le _ _).trans (mul_le_mul_of_nonneg_left hu (frobNorm_nonneg _))
  have htri : ‖coupledFullHam S C u‖ ≤
      ‖compOp S.H_B u‖ + ‖∑ j : Fin nK, tensorMatOp (S.K_ops j) (C.diracA j) u‖ +
        ‖∑ m : Fin nQ, tensorMatOp (S.Q_ops m) (C.fieldJ m) u‖ +
        ‖matAct C.massM0 (u : CoupledSpace H ι)‖ := by
    simp only [coupledFullHam, LinearMap.add_apply, LinearMap.sum_apply,
      LinearMap.comp_apply, Submodule.subtype_apply]
    have t1 := norm_add_le
      (compOp S.H_B u + (∑ j : Fin nK, tensorMatOp (S.K_ops j) (C.diracA j) u) +
        (∑ m : Fin nQ, tensorMatOp (S.Q_ops m) (C.fieldJ m) u))
      (matAct C.massM0 u.1)
    have t2 := norm_add_le
      (compOp S.H_B u + ∑ j : Fin nK, tensorMatOp (S.K_ops j) (C.diracA j) u)
      (∑ m : Fin nQ, tensorMatOp (S.Q_ops m) (C.fieldJ m) u)
    have t3 := norm_add_le (compOp S.H_B u)
      (∑ j : Fin nK, tensorMatOp (S.K_ops j) (C.diracA j) u)
    linarith
  have hSA : ‖∑ j : Fin nK, tensorMatOp (S.K_ops j) (C.diracA j) u‖ ≤
      (∑ j : Fin nK, frobNorm (C.diracA j)) * R := by
    rw [Finset.sum_mul]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => hA j)
  have hSJ : ‖∑ m : Fin nQ, tensorMatOp (S.Q_ops m) (C.fieldJ m) u‖ ≤
      (∑ m : Fin nQ, frobNorm (C.fieldJ m)) * R := by
    rw [Finset.sum_mul]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => hJ m)
  linarith

set_option maxHeartbeats 1000000 in
omit [DecidableEq ι] in
theorem coupledFull_commForm_le (S : CoupledScalarData H D nK nQ)
    (C : CoupledMatrixData ι nK nQ) (u : coupledCore D ι) :
    |commForm (coupledFullHam S C) (coupledFullN S) u| ≤
      (1 + 2 * ∑ m : Fin nQ, frobNorm (C.fieldJ m)) * quadForm (coupledFullN S) u := by
  have hterm_comm : ∀ (T : coupledCore D ι →ₗ[ℂ] CoupledSpace H ι),
      commForm T (coupledFullN S) u =
        -(inner ℂ (T u) (coupledFullN S u) - inner ℂ (coupledFullN S u) (T u)).im := fun T => by
    have h : starRingEnd ℂ (inner ℂ (coupledFullN S u) (T u)) =
        inner ℂ (T u) (coupledFullN S u) := inner_conj_symm _ _
    rw [commForm_eq, ← h, Complex.sub_im, Complex.conj_im]
    ring
  have hA_zero : ∀ j : Fin nK,
      commForm (tensorMatOp (S.K_ops j) (C.diracA j)) (coupledFullN S) u = 0 := by
    intro j
    rw [hterm_comm]
    have heq : (inner ℂ (tensorMatOp (S.K_ops j) (C.diracA j) u) (coupledFullN S u) : ℂ) =
        inner ℂ (coupledFullN S u) (tensorMatOp (S.K_ops j) (C.diracA j) u) := by
      simp only [coupledFullN, PiLp.inner_apply, tensorMatOp_ofLp, compOp_ofLp,
        sum_inner, inner_sum, inner_smul_left, inner_smul_right]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun s _ => ?_
      have hentry : starRingEnd ℂ (C.diracA j s t) = C.diracA j t s := by
        have := congrFun (congrFun (C.diracA_herm j) t) s
        simpa [Matrix.conjTranspose_apply] using this
      rw [hentry, S.K_comm_N j ⟨u.1.ofLp t, u.2 t⟩ ⟨u.1.ofLp s, u.2 s⟩]
    rw [heq, sub_self, Complex.zero_im, neg_zero]
  have hM_zero :
      commForm (matAct C.massM0 ∘ₗ (coupledCore D ι).subtype) (coupledFullN S) u = 0 := by
    rw [hterm_comm]
    dsimp only [LinearMap.comp_apply, Submodule.subtype_apply]
    have heq : (inner ℂ (matAct C.massM0 u.1) (coupledFullN S u) : ℂ) =
        inner ℂ (coupledFullN S u) (matAct C.massM0 u.1) := by
      simp only [coupledFullN, PiLp.inner_apply, matAct_ofLp, compOp_ofLp,
        sum_inner, inner_sum, inner_smul_left, inner_smul_right]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun s _ => ?_
      have hentry : starRingEnd ℂ (C.massM0 s t) = C.massM0 t s := by
        have := congrFun (congrFun C.massM0_herm t) s
        simpa [Matrix.conjTranspose_apply] using this
      rw [hentry, S.N_B_sym ⟨u.1.ofLp t, u.2 t⟩ ⟨u.1.ofLp s, u.2 s⟩]
    rw [heq, sub_self, Complex.zero_im, neg_zero]
  have hB_bound : |commForm (compOp S.H_B) (coupledFullN S) u| ≤ quadForm (coupledFullN S) u := by
    have hsplit : commForm (compOp S.H_B) (coupledFullN S) u =
        ∑ s : ι, commForm S.H_B S.N_B ⟨u.1.ofLp s, u.2 s⟩ := by
      rw [commForm_eq, coupledFullN, PiLp.inner_apply, Complex.im_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun s _ => (commForm_eq _ _ _).symm
    rw [hsplit, coupledFullN_quadForm]
    exact (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun s _ => S.H_B_comm_le ⟨u.1.ofLp s, u.2 s⟩)
  have hJ_bound : ∀ m : Fin nQ,
      |commForm (tensorMatOp (S.Q_ops m) (C.fieldJ m)) (coupledFullN S) u| ≤
        2 * frobNorm (C.fieldJ m) * quadForm (coupledFullN S) u := by
    intro m
    rw [hterm_comm, abs_neg]
    have hdiff :
        (inner ℂ (tensorMatOp (S.Q_ops m) (C.fieldJ m) u) (coupledFullN S u) : ℂ) -
          inner ℂ (coupledFullN S u) (tensorMatOp (S.Q_ops m) (C.fieldJ m) u) =
        (2 * Complex.I) * inner ℂ (matAct (C.fieldJ m) (compOp (S.P_ops m) u)) u.1 := by
      simp only [coupledFullN, PiLp.inner_apply, tensorMatOp_ofLp, matAct_ofLp, compOp_ofLp,
        sum_inner, inner_sum, inner_smul_left, inner_smul_right]
      have hlhs :
          (∑ s : ι, ∑ t : ι, starRingEnd ℂ (C.fieldJ m s t) *
              inner ℂ (S.Q_ops m ⟨u.1.ofLp t, u.2 t⟩) (S.N_B ⟨u.1.ofLp s, u.2 s⟩)) -
            (∑ s : ι, ∑ t : ι, C.fieldJ m s t *
              inner ℂ (S.N_B ⟨u.1.ofLp s, u.2 s⟩) (S.Q_ops m ⟨u.1.ofLp t, u.2 t⟩)) =
          ∑ t : ι, ∑ s : ι, C.fieldJ m t s *
              ((2 * Complex.I) * inner ℂ (S.P_ops m ⟨u.1.ofLp t, u.2 t⟩) (u.1.ofLp s)) := by
        rw [Finset.sum_comm (f := fun s t =>
          starRingEnd ℂ (C.fieldJ m s t) *
            inner ℂ (S.Q_ops m ⟨u.1.ofLp t, u.2 t⟩) (S.N_B ⟨u.1.ofLp s, u.2 s⟩))]
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun s _ => ?_
        have hentry : starRingEnd ℂ (C.fieldJ m s t) = C.fieldJ m t s := by
          have := congrFun (congrFun (C.fieldJ_herm m) t) s
          simpa [Matrix.conjTranspose_apply] using this
        rw [hentry, ← mul_sub, S.Q_comm_N m ⟨u.1.ofLp t, u.2 t⟩ ⟨u.1.ofLp s, u.2 s⟩]
      have hrhs :
          (2 * Complex.I) * ∑ s : ι, ∑ t : ι, starRingEnd ℂ (C.fieldJ m s t) *
              inner ℂ (S.P_ops m ⟨u.1.ofLp t, u.2 t⟩) (u.1.ofLp s) =
          ∑ t : ι, ∑ s : ι, C.fieldJ m t s *
              ((2 * Complex.I) * inner ℂ (S.P_ops m ⟨u.1.ofLp t, u.2 t⟩) (u.1.ofLp s)) := by
        rw [Finset.sum_comm (f := fun s t =>
          starRingEnd ℂ (C.fieldJ m s t) *
            inner ℂ (S.P_ops m ⟨u.1.ofLp t, u.2 t⟩) (u.1.ofLp s))]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        have hentry : starRingEnd ℂ (C.fieldJ m s t) = C.fieldJ m t s := by
          have := congrFun (congrFun (C.fieldJ_herm m) t) s
          simpa [Matrix.conjTranspose_apply] using this
        rw [hentry]; ring
      exact hlhs.trans hrhs.symm
    rw [hdiff]
    have him2 : ((2 * Complex.I) *
        inner ℂ (matAct (C.fieldJ m) (compOp (S.P_ops m) u)) u.1).im =
        2 * (inner ℂ (matAct (C.fieldJ m) (compOp (S.P_ops m) u)) u.1).re := by
      simp [Complex.mul_im, Complex.mul_re]
    rw [him2, abs_mul, abs_two]
    have hcs : |(inner ℂ (matAct (C.fieldJ m) (compOp (S.P_ops m) u)) u.1).re| ≤
        frobNorm (C.fieldJ m) * ‖compOp (S.P_ops m) u‖ * ‖u.1‖ :=
      ((Complex.abs_re_le_norm _).trans (norm_inner_le_norm _ _)).trans
        (mul_le_mul_of_nonneg_right (norm_matAct_le _ _) (norm_nonneg _))
    have hpi_u : ‖compOp (S.P_ops m) u‖ * ‖u.1‖ ≤ quadForm (coupledFullN S) u := by
      have h1 : ‖compOp (S.P_ops m) u‖ ^ 2 ≤ quadForm (coupledFullN S) u := by
        rw [coupledSpace_norm_sq, coupledFullN_quadForm]
        exact Finset.sum_le_sum fun s _ => S.P_sq_le m ⟨u.1.ofLp s, u.2 s⟩
      have h2 : ‖u.1‖ ^ 2 ≤ quadForm (coupledFullN S) u := by
        rw [coupledSpace_norm_sq, coupledFullN_quadForm]
        exact Finset.sum_le_sum fun s _ => S.norm_sq_le ⟨u.1.ofLp s, u.2 s⟩
      nlinarith [sq_nonneg (‖compOp (S.P_ops m) u‖ - ‖u.1‖)]
    nlinarith [hcs, hpi_u, frobNorm_nonneg (C.fieldJ m)]
  have hadd_comm : commForm (coupledFullHam S C) (coupledFullN S) u =
      commForm (compOp S.H_B) (coupledFullN S) u +
        (∑ j : Fin nK, commForm (tensorMatOp (S.K_ops j) (C.diracA j)) (coupledFullN S) u) +
        (∑ m : Fin nQ, commForm (tensorMatOp (S.Q_ops m) (C.fieldJ m)) (coupledFullN S) u) +
        commForm (matAct C.massM0 ∘ₗ (coupledCore D ι).subtype) (coupledFullN S) u := by
    simp only [commForm_eq, coupledFullHam, LinearMap.add_apply, LinearMap.sum_apply,
      LinearMap.comp_apply, Submodule.subtype_apply, sum_inner, Complex.im_sum,
      inner_add_left, Complex.add_im]
    simp only [← Finset.mul_sum]
    ring
  rw [hadd_comm, Finset.sum_eq_zero fun j _ => hA_zero j, hM_zero, add_zero, add_zero]
  calc |commForm (compOp S.H_B) (coupledFullN S) u +
          ∑ m : Fin nQ, commForm (tensorMatOp (S.Q_ops m) (C.fieldJ m)) (coupledFullN S) u|
      ≤ |commForm (compOp S.H_B) (coupledFullN S) u| +
          |∑ m : Fin nQ, commForm (tensorMatOp (S.Q_ops m) (C.fieldJ m)) (coupledFullN S) u| :=
        abs_add_le _ _
    _ ≤ |commForm (compOp S.H_B) (coupledFullN S) u| +
          ∑ m : Fin nQ, |commForm (tensorMatOp (S.Q_ops m) (C.fieldJ m)) (coupledFullN S) u| :=
        add_le_add le_rfl (Finset.abs_sum_le_sum_abs _ _)
    _ ≤ quadForm (coupledFullN S) u +
          ∑ m : Fin nQ, 2 * frobNorm (C.fieldJ m) * quadForm (coupledFullN S) u :=
        add_le_add hB_bound (Finset.sum_le_sum fun m _ => hJ_bound m)
    _ = (1 + 2 * ∑ m : Fin nQ, frobNorm (C.fieldJ m)) * quadForm (coupledFullN S) u := by
        simp only [← Finset.sum_mul, ← Finset.mul_sum]; ring

/-- **Abstract coupled Faris–Lavine ESA theorem.** -/
theorem coupledFull_h_esa [Nonempty ι] (S : CoupledScalarData H D nK nQ)
    (C : CoupledMatrixData ι nK nQ) :
    EssentiallySelfAdjointOn (coupledCore D ι) (coupledFullHam S C) := by
  have hd : Dense (coupledCore D ι : Set (CoupledSpace H ι)) := coupledCore_dense S.dense
  let posN : PosSymOp (CoupledSpace H ι) :=
    ⟨coupledCore D ι, coupledFullN S, coupledFullN_symmetricOn S, coupledFullN_quadForm_nonneg S⟩
  let comp : Comparison (CoupledSpace H ι) := friedrichsComparison posN hd
  have hgc : IsGraphCore comp (coupledCore D ι) :=
    isGraphCore_of_esa posN hd (coupledFullN_esa S)
  let Kval : ℝ := 1 + (∑ j : Fin nK, frobNorm (C.diracA j)) +
    (∑ m : Fin nQ, frobNorm (C.fieldJ m)) + frobNorm C.massM0
  have hKnn : 0 ≤ Kval := by
    dsimp [Kval]
    have h1 : 0 ≤ ∑ j : Fin nK, frobNorm (C.diracA j) :=
      Finset.sum_nonneg fun _ _ => frobNorm_nonneg _
    have h2 : 0 ≤ ∑ m : Fin nQ, frobNorm (C.fieldJ m) :=
      Finset.sum_nonneg fun _ _ => frobNorm_nonneg _
    have h3 : 0 ≤ frobNorm C.massM0 := frobNorm_nonneg _
    linarith
  let data : CoreData (CoupledSpace H ι) := {
    C := comp
    C₀ := coupledCore D ι
    gc := hgc
    H₀ := coupledFullHam S C
    K := Kval
    hK := hKnn
    rel := by
      intro u
      obtain ⟨h, hx⟩ := friedrichsComparison_extends posN hd u
      have hpt : comp.op ⟨(u : CoupledSpace H ι), hgc.le u.2⟩ = coupledFullN S u := hx
      rw [hpt]
      exact coupledFull_norm_le_shift S C u
  }
  have hc : 0 ≤ 1 + 2 * ∑ m : Fin nQ, frobNorm (C.fieldJ m) := by
    have := Finset.sum_nonneg fun m (_ : m ∈ Finset.univ) => frobNorm_nonneg (C.fieldJ m)
    linarith
  refine CoreData.esa_core data (coupledFullHam_symmetricOn S C) hc fun u => ?_
  obtain ⟨h, hx⟩ := friedrichsComparison_extends posN hd u
  have hcoreN : data.coreN u = coupledFullN S u := hx
  have h1 : commForm data.H₀ data.coreN u = commForm (coupledFullHam S C) (coupledFullN S) u :=
    commForm_congr _ _ _ _ _ _ rfl hcoreN
  have h2 : quadForm data.coreN u = quadForm (coupledFullN S) u := by simp only [quadForm, hcoreN]
  rw [h1, h2]
  exact coupledFull_commForm_le S C u

/-- **Unique self-adjoint extension and unitary inner Stone flow** for `coupledFullHam`. -/
theorem coupledFull_inner_flow [Nonempty ι] (S : CoupledScalarData H D nK nQ)
    (C : CoupledMatrixData ι nK nQ) :
    ∃ (T : UnboundedSelfAdjoint (CoupledSpace H ι))
      (U : ℝ → (CoupledSpace H ι →L[ℂ] CoupledSpace H ι)),
      IsSelfAdjointExtension (coupledFullHam S C) T.op ∧ IsStoneFlow T U :=
  exists_stone_flow_of_esa (coupledFullHam S C) (coupledCore_dense S.dense)
    (coupledFullHam_symmetricOn S C) (coupledFull_h_esa S C)

/-- Bundled Hilbert space `H ⊗ ℓ²(ι)` for second quantization. -/
def coupledIPSpace (H ι : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [Fintype ι] : IPSpace := ⟨CoupledSpace H ι⟩

instance (H ι : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [Fintype ι] : CompleteSpace (coupledIPSpace H ι).carrier :=
  inferInstanceAs (CompleteSpace (CoupledSpace H ι))

/-- **Unconditional ESA of `dΓ(coupledFullHam)`** on the finite-particle outer Fock domain. -/
theorem coupledFull_dGamma_esa [Nonempty ι] (S : CoupledScalarData H D nK nQ)
    (C : CoupledMatrixData ι nK nQ) :
    EssentiallySelfAdjointOn
      (dsCore (fun n : ℕ =>
        fockSectorCore (coupledIPSpace H ι) (coupledCore D ι) (coupledCore D ι) n))
      (dGammaCoreOp (coupledIPSpace H ι) (coupledCore D ι)
        (coupledFullHam S C) (coupledCore D ι)) :=
  EsaOneParticle.dGamma_essentiallySelfAdjointOn_of_esa (Hs := coupledIPSpace H ι)
    (coupledFullHam S C) (coupledCore_dense S.dense)
    (coupledFullHam_symmetricOn S C) (coupledFull_h_esa S C)

omit [DecidableEq ι] in
/-- Symmetry of `dΓ(coupledFullHam)` on the finite-particle outer Fock domain. -/
theorem coupledFull_dGamma_symmetricOn [Nonempty ι] (S : CoupledScalarData H D nK nQ)
    (C : CoupledMatrixData ι nK nQ) :
    SymmetricOn
      (dsCore (fun n : ℕ =>
        fockSectorCore (coupledIPSpace H ι) (coupledCore D ι) (coupledCore D ι) n))
      (dGammaCoreOp (coupledIPSpace H ι) (coupledCore D ι)
        (coupledFullHam S C) (coupledCore D ι)) :=
  EsaOneParticle.symmetricOn_dGammaCoreOp_of_esa (Hs := coupledIPSpace H ι)
    (coupledFullHam S C) (coupledFullHam_symmetricOn S C)

end AbstractCoupled

/-! ## Layer C — Concrete direct-Fourier SM (`d = 43`, `nK = 3`, `nQ = 40`) & `FermiFock 96` -/

/-- The direct-Fourier bosonic comparison operator `N_B^cont = 2 h_B^cont + |k|² + |Q|² + c₀`. -/
def smMomFlN (P : SmParams) (c0 : ℝ) : polyGaussCore (d := 43) →ₗ[ℂ] L2d 43 :=
  modelFlN (smMomContModel P) c0

/-- **Unconditional ESA of `N_B^cont` on `polyGaussCore (d := 43)` for every `c₀ : ℝ`.** -/
theorem smMomFlN_esa (P : SmParams) (c0 : ℝ) :
    EssentiallySelfAdjointOn (polyGaussCore (d := 43)) (smMomFlN P c0) :=
  modelFlN_esa (smMomContModel P) c0

/-- **Exact commutation `[k_j, N_B^cont] = 0`** on `polyGaussCore (d := 43)`. -/
theorem smMom_k_comm_flN (P : SmParams) (c0 : ℝ) (j : Fin 3)
    (v w : polyGaussCore (d := 43)) :
    (inner ℂ (xL (smKCoord j) v) (smMomFlN P c0 w) : ℂ) =
      inner ℂ (smMomFlN P c0 v) (xL (smKCoord j) w) :=
  model_nonMom_comm_flN (smMomContModel P) c0 (smKCoord j)
    (fun m => (smKCoord_ne_smQCoord j m).symm) v w

/-- **Field-coordinate commutator:** `⟪Q_m v, N_B^cont w⟫ - ⟪N_B^cont v, Q_m w⟫ = 2i ⟪π_m v, w⟫`. -/
theorem smMom_q_comm_flN (P : SmParams) (c0 : ℝ) (m : Fin 40)
    (v w : polyGaussCore (d := 43)) :
    (inner ℂ (xL (smQCoord m) v) (smMomFlN P c0 w) : ℂ) -
      inner ℂ (smMomFlN P c0 v) (xL (smQCoord m) w) =
      (2 * Complex.I) * inner ℂ (piL (smMomContModel P) m v) (w : L2d 43) :=
  model_mom_comm_flN (smMomContModel P) c0 m v w

/-- Direct-Fourier scalar data bundle at `c₀ = 1`. -/
def smMomContScalarData (P : SmParams) :
    CoupledScalarData (L2d 43) (polyGaussCore (d := 43)) 3 40 where
  dense := polyGaussCore_dense
  H_B := (smMomContModel P).innerHam
  N_B := smMomFlN P 1
  K_ops j := xL (smKCoord j)
  Q_ops m := xL (smQCoord m)
  P_ops m := piL (smMomContModel P) m
  H_B_sym := smMomCont_inner_symmetric P
  N_B_sym := modelFlN_symmetricOn (smMomContModel P) 1
  N_B_nonneg := modelFlN_quadForm_nonneg (smMomContModel P) zero_le_one
  N_B_esa := smMomFlN_esa P 1
  K_sym j := xL_symmetricOn (smKCoord j)
  Q_sym m := xL_symmetricOn (smQCoord m)
  K_comm_N j := smMom_k_comm_flN P 1 j
  Q_comm_N m := smMom_q_comm_flN P 1 m
  H_B_comm_le x := by simpa using model_commForm_le (smMomContModel P) zero_le_one x
  H_B_norm_le x := by simpa using model_norm_le_shift (smMomContModel P) zero_le_one x
  K_norm_le j x := model_coord_norm_le_shift (smMomContModel P) zero_le_one (smKCoord j) x
  Q_norm_le m x := model_coord_norm_le_shift (smMomContModel P) zero_le_one (smQCoord m) x
  P_sq_le m x := model_pi_sq_le_quadForm (smMomContModel P) zero_le_one m x
  norm_sq_le x := model_norm_sq_le_quadForm (smMomContModel P) le_rfl x

/-- Hermitian internal couplings for the full direct-Fourier Standard Model. -/
abbrev SmCoupledCouplings (ι : Type) [Fintype ι] : Type := CoupledMatrixData ι 3 40

/-- The coupled direct-Fourier Standard-Model inner Hamiltonian `h_SM^cont`. -/
def smMomContFullHam {ι : Type} [Fintype ι] [DecidableEq ι]
    (P : SmParams) (C : SmCoupledCouplings ι) :
    coupledCore (polyGaussCore (d := 43)) ι →ₗ[ℂ] CoupledSpace (L2d 43) ι :=
  coupledFullHam (smMomContScalarData P) C

/-- **Unconditional ESA of the complete coupled direct-Fourier SM inner Hamiltonian.** -/
theorem smMomContFull_h_esa {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (P : SmParams) (C : SmCoupledCouplings ι) :
    EssentiallySelfAdjointOn (coupledCore (polyGaussCore (d := 43)) ι)
      (smMomContFullHam P C) :=
  coupledFull_h_esa (smMomContScalarData P) C

/-- **Unique self-adjoint extension and unitary inner Stone flow of `h_SM^cont`.** -/
theorem smMomContFull_inner_flow {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (P : SmParams) (C : SmCoupledCouplings ι) :
    ∃ (T : UnboundedSelfAdjoint (CoupledSpace (L2d 43) ι))
      (U : ℝ → (CoupledSpace (L2d 43) ι →L[ℂ] CoupledSpace (L2d 43) ι)),
      IsSelfAdjointExtension (smMomContFullHam P C) T.op ∧ IsStoneFlow T U :=
  coupledFull_inner_flow (smMomContScalarData P) C

/-- **Unconditional ESA of outer `dΓ(h_SM^cont)` on the finite-particle Fock domain.** -/
theorem smMomContFull_dGamma_esa {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (P : SmParams) (C : SmCoupledCouplings ι) :
    EssentiallySelfAdjointOn
      (dsCore (fun n : ℕ =>
        fockSectorCore (coupledIPSpace (L2d 43) ι)
          (coupledCore (polyGaussCore (d := 43)) ι)
          (coupledCore (polyGaussCore (d := 43)) ι) n))
      (dGammaCoreOp (coupledIPSpace (L2d 43) ι)
        (coupledCore (polyGaussCore (d := 43)) ι)
        (smMomContFullHam P C)
        (coupledCore (polyGaussCore (d := 43)) ι)) :=
  coupledFull_dGamma_esa (smMomContScalarData P) C

/-- **Symmetry of outer `dΓ(h_SM^cont)`.** -/
theorem smMomContFull_dGamma_symmetricOn {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (P : SmParams) (C : SmCoupledCouplings ι) :
    SymmetricOn
      (dsCore (fun n : ℕ =>
        fockSectorCore (coupledIPSpace (L2d 43) ι)
          (coupledCore (polyGaussCore (d := 43)) ι)
          (coupledCore (polyGaussCore (d := 43)) ι) n))
      (dGammaCoreOp (coupledIPSpace (L2d 43) ι)
        (coupledCore (polyGaussCore (d := 43)) ι)
        (smMomContFullHam P C)
        (coupledCore (polyGaussCore (d := 43)) ι)) :=
  coupledFull_dGamma_symmetricOn (smMomContScalarData P) C

/-! ### Concrete `96`-mode SM matter Fock instantiation & parity-graded sector ESA -/

/-- Matrix elements of any operator on `FermiFock n` in the orthonormal occupation basis. -/
def fermiOpMatrix {n : ℕ} (L : FermiFock n →ₗ[ℂ] FermiFock n) :
    Matrix (Finset (Fin n)) (Finset (Fin n)) ℂ :=
  fun S T => inner ℂ (occ S) (L (occ T))

/-- Every symmetric operator on `FermiFock n` (`smDirac`, `smYukawa`, `matterBilin`,
`fermiBilin`) yields a Hermitian occupation-basis matrix. -/
theorem fermiOpMatrix_hermitian {n : ℕ} (L : FermiFock n →ₗ[ℂ] FermiFock n)
    (hL : ∀ x y : FermiFock n, (inner ℂ (L x) y : ℂ) = inner ℂ x (L y)) :
    (fermiOpMatrix L).conjTranspose = fermiOpMatrix L := by
  ext S T
  simp only [Matrix.conjTranspose_apply, fermiOpMatrix, RCLike.star_def]
  rw [inner_conj_symm, hL]

/-- **Concrete `96`-mode SM inner ESA** on `L²(ℝ³_k × ℝ⁴⁰_Q) ⊗ FermiFock 96`. -/
theorem sm96_momCont_h_esa (P : SmParams) (C : SmCoupledCouplings (Finset (Fin 96))) :
    EssentiallySelfAdjointOn (coupledCore (polyGaussCore (d := 43)) (Finset (Fin 96)))
      (smMomContFullHam P C) :=
  smMomContFull_h_esa P C

/-- **Concrete `96`-mode SM unique inner unitary Stone flow.** -/
theorem sm96_momCont_inner_flow (P : SmParams) (C : SmCoupledCouplings (Finset (Fin 96))) :
    ∃ (T : UnboundedSelfAdjoint (CoupledSpace (L2d 43) (Finset (Fin 96))))
      (U : ℝ → (CoupledSpace (L2d 43) (Finset (Fin 96)) →L[ℂ]
        CoupledSpace (L2d 43) (Finset (Fin 96)))),
      IsSelfAdjointExtension (smMomContFullHam P C) T.op ∧ IsStoneFlow T U :=
  smMomContFull_inner_flow P C

/-- **Concrete `96`-mode SM outer `dΓ(h_SM^cont)` ESA.** -/
theorem sm96_momCont_dGamma_esa (P : SmParams) (C : SmCoupledCouplings (Finset (Fin 96))) :
    EssentiallySelfAdjointOn
      (dsCore (fun n : ℕ =>
        fockSectorCore (coupledIPSpace (L2d 43) (Finset (Fin 96)))
          (coupledCore (polyGaussCore (d := 43)) (Finset (Fin 96)))
          (coupledCore (polyGaussCore (d := 43)) (Finset (Fin 96))) n))
      (dGammaCoreOp (coupledIPSpace (L2d 43) (Finset (Fin 96)))
        (coupledCore (polyGaussCore (d := 43)) (Finset (Fin 96)))
        (smMomContFullHam P C)
        (coupledCore (polyGaussCore (d := 43)) (Finset (Fin 96)))) :=
  smMomContFull_dGamma_esa P C

/-- **Concrete `96`-mode SM outer `dΓ(h_SM^cont)` symmetry.** -/
theorem sm96_momCont_dGamma_symmetricOn (P : SmParams)
    (C : SmCoupledCouplings (Finset (Fin 96))) :
    SymmetricOn
      (dsCore (fun n : ℕ =>
        fockSectorCore (coupledIPSpace (L2d 43) (Finset (Fin 96)))
          (coupledCore (polyGaussCore (d := 43)) (Finset (Fin 96)))
          (coupledCore (polyGaussCore (d := 43)) (Finset (Fin 96))) n))
      (dGammaCoreOp (coupledIPSpace (L2d 43) (Finset (Fin 96)))
        (coupledCore (polyGaussCore (d := 43)) (Finset (Fin 96)))
        (smMomContFullHam P C)
        (coupledCore (polyGaussCore (d := 43)) (Finset (Fin 96)))) :=
  smMomContFull_dGamma_symmetricOn P C

/-- Even fermion-number occupation configurations of `FermiFock 96`. -/
abbrev EvenOcc : Type := {S : Finset (Fin 96) // Even S.card}

/-- Odd fermion-number occupation configurations of `FermiFock 96`. -/
abbrev OddOcc : Type := {S : Finset (Fin 96) // Odd S.card}

instance : Nonempty EvenOcc := ⟨⟨∅, ⟨0, rfl⟩⟩⟩
instance : Nonempty OddOcc := ⟨⟨{0}, by simp⟩⟩

theorem submatrix_hermitian {α β : Type} (M : Matrix α α ℂ) (hM : M.conjTranspose = M)
    (f : β → α) : (M.submatrix f f).conjTranspose = M.submatrix f f := by
  ext i j
  have := congrFun (congrFun hM (f i)) (f j)
  simpa [Matrix.conjTranspose_apply] using this

def restrictEven (C : SmCoupledCouplings (Finset (Fin 96))) : SmCoupledCouplings EvenOcc where
  diracA j := (C.diracA j).submatrix Subtype.val Subtype.val
  diracA_herm j := submatrix_hermitian _ (C.diracA_herm j) _
  fieldJ m := (C.fieldJ m).submatrix Subtype.val Subtype.val
  fieldJ_herm m := submatrix_hermitian _ (C.fieldJ_herm m) _
  massM0 := C.massM0.submatrix Subtype.val Subtype.val
  massM0_herm := submatrix_hermitian _ C.massM0_herm _

def restrictOdd (C : SmCoupledCouplings (Finset (Fin 96))) : SmCoupledCouplings OddOcc where
  diracA j := (C.diracA j).submatrix Subtype.val Subtype.val
  diracA_herm j := submatrix_hermitian _ (C.diracA_herm j) _
  fieldJ m := (C.fieldJ m).submatrix Subtype.val Subtype.val
  fieldJ_herm m := submatrix_hermitian _ (C.fieldJ_herm m) _
  massM0 := C.massM0.submatrix Subtype.val Subtype.val
  massM0_herm := submatrix_hermitian _ C.massM0_herm _

/-- **Parity-even sector inner ESA** (`SM-DF3` bosonic-parity half). -/
theorem sm96_momCont_even_esa (P : SmParams) (C : SmCoupledCouplings (Finset (Fin 96))) :
    EssentiallySelfAdjointOn (coupledCore (polyGaussCore (d := 43)) EvenOcc)
      (smMomContFullHam P (restrictEven C)) :=
  smMomContFull_h_esa P (restrictEven C)

/-- **Parity-odd sector inner ESA** (`SM-DF3` fermionic-parity half). -/
theorem sm96_momCont_odd_esa (P : SmParams) (C : SmCoupledCouplings (Finset (Fin 96))) :
    EssentiallySelfAdjointOn (coupledCore (polyGaussCore (d := 43)) OddOcc)
      (smMomContFullHam P (restrictOdd C)) :=
  smMomContFull_h_esa P (restrictOdd C)

/-- **Parity-even sector outer `dΓ` ESA.** -/
theorem sm96_momCont_even_dGamma_esa (P : SmParams) (C : SmCoupledCouplings (Finset (Fin 96))) :
    EssentiallySelfAdjointOn
      (dsCore (fun n : ℕ =>
        fockSectorCore (coupledIPSpace (L2d 43) EvenOcc)
          (coupledCore (polyGaussCore (d := 43)) EvenOcc)
          (coupledCore (polyGaussCore (d := 43)) EvenOcc) n))
      (dGammaCoreOp (coupledIPSpace (L2d 43) EvenOcc)
        (coupledCore (polyGaussCore (d := 43)) EvenOcc)
        (smMomContFullHam P (restrictEven C))
        (coupledCore (polyGaussCore (d := 43)) EvenOcc)) :=
  smMomContFull_dGamma_esa P (restrictEven C)

/-- **Parity-odd sector outer `dΓ` ESA.** -/
theorem sm96_momCont_odd_dGamma_esa (P : SmParams) (C : SmCoupledCouplings (Finset (Fin 96))) :
    EssentiallySelfAdjointOn
      (dsCore (fun n : ℕ =>
        fockSectorCore (coupledIPSpace (L2d 43) OddOcc)
          (coupledCore (polyGaussCore (d := 43)) OddOcc)
          (coupledCore (polyGaussCore (d := 43)) OddOcc) n))
      (dGammaCoreOp (coupledIPSpace (L2d 43) OddOcc)
        (coupledCore (polyGaussCore (d := 43)) OddOcc)
        (smMomContFullHam P (restrictOdd C))
        (coupledCore (polyGaussCore (d := 43)) OddOcc)) :=
  smMomContFull_dGamma_esa P (restrictOdd C)

end

end BookProof.SmMomContFullEsa
