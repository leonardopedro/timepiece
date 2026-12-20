import BookProof.Qed.ChapterQedChargedMatterBoundary
import BookProof.Qed.ChapterQedMomCont
import BookProof.ChapterCPTHamiltonian

/-!
# Minimal-coupling Dirac–Maxwell charged-matter operator (`D10`)

This chapter records workstream `D10` of
[`PLAN_LEAN_SPECIALIST_QED_FLOW.md`](../../PLAN_LEAN_SPECIALIST_QED_FLOW.md).

It constructs a concrete charged-matter inner operator on the continuous-momentum
Maxwell arena tensored with the four-component Majorana/Dirac spinor fibre:

`L²(ℝ³_k × ℝ³_A) ⊗ ℂ⁴ = PiLp 2 (Fin 4 → L2d 6)`.

The operator is assembled from the `book.tex` Majorana matrices, using
`α^j = Kin j` (the Hermitian velocity matrices `(iγ^0)(iγ^j)`) and the Hermitian
mass matrix `β = i (iγ^0)`.  On the Gauss-polynomial spinor core the first-order
minimal-coupling Dirac symbol is

`D = Σ_j α^j (k_j − e A_j) + β m`,

where `k_j` and `A_j` are the continuous momentum and field coordinates.  The
outer Hamiltonian `h` used below is

`h = ½|π_A|² + ½|k × A|² + D²`.

Every minimal-coupling term is inside `h`.  `D²` is written as a square because
the first-order symbol `D` is not semibounded on the continuous `k` coordinate,
whereas `D²` is symmetric and nonnegative.  The resulting `h` is the explicit
inhabitant of `BookProof.QedChargedMatter.ChargedMatterQedInterface`.  No outer
`dΓ(h)` lift or photon mass gap is claimed here.

Everything is `sorry`-free and `axiom`-free.
-/

namespace BookProof.QedDiracMatter

open MvPolynomial
open BookProof.QedMomCont
open BookProof.QedChargedMatter
open BookProof.HermiteProductCore BookProof.FarisLavine
open BookProof.YangMillsHermite
open BookProof.ChapterCPTHamiltonian

noncomputable section

/-! ## Generic core lemmas -/

section GenericCore

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  {D : Submodule ℂ F}

/-- The quadratic form is additive in the operator. -/
theorem qedQuadForm_add (S T : D →ₗ[ℂ] F) (x : D) :
    quadForm (S + T) x = quadForm S x + quadForm T x := by
  simp [quadForm, LinearMap.add_apply, inner_add_right, Complex.add_re]

/-- The sum of two symmetric operators is symmetric. -/
theorem qedSymmetricOn_add {S T : D →ₗ[ℂ] F}
    (hS : SymmetricOn D S) (hT : SymmetricOn D T) :
    SymmetricOn D (S + T) := by
  intro x y
  simp only [LinearMap.add_apply, inner_add_left, inner_add_right, hS x y, hT x y]

/-- A finite sum of symmetric operators is symmetric. -/
theorem qedSymmetricOn_sum {ι : Type*} (s : Finset ι) (T : ι → D →ₗ[ℂ] F)
    (h : ∀ i ∈ s, SymmetricOn D (T i)) :
    SymmetricOn D (∑ i ∈ s, T i) := by
  classical
  induction s using Finset.induction_on with
  | empty => intro x y; simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact qedSymmetricOn_add (h a (Finset.mem_insert_self a s))
        (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem qedSymmetricOn_univ_sum {ι : Type*} [Fintype ι] (T : ι → D →ₗ[ℂ] F)
    (h : ∀ i, SymmetricOn D (T i)) :
    SymmetricOn D (∑ i : ι, T i) := by
  simpa using qedSymmetricOn_sum Finset.univ T (fun i _ => h i)

/-- The quadratic form of the square of a symmetric core operator is `‖T x‖²`. -/
theorem qedQuadForm_comp_self (T : D →ₗ[ℂ] D)
    (hT : SymmetricOn D (D.subtype.comp T)) (x : D) :
    quadForm (D.subtype.comp (T.comp T)) x = ‖((T x : D) : F)‖ ^ 2 := by
  have hkey : (inner ℂ ((T (T x) : D) : F) ((x : D) : F) : ℂ)
      = inner ℂ ((T x : D) : F) ((T x : D) : F) := hT (T x) x
  have hval : (D.subtype.comp (T.comp T)) x = ((T (T x) : D) : F) := rfl
  rw [quadForm, hval, ← inner_conj_symm (𝕜 := ℂ) ((x : D) : F) ((T (T x) : D) : F),
    Complex.conj_re, hkey]
  simpa using inner_self_eq_norm_sq (𝕜 := ℂ) ((T x : D) : F)

theorem qedSymmetricOn_comp_self (T : D →ₗ[ℂ] D)
    (hT : SymmetricOn D (D.subtype.comp T)) :
    SymmetricOn D (D.subtype.comp (T.comp T)) := by
  intro x y
  simp only [LinearMap.comp_apply, Submodule.subtype_apply]
  have h1 := hT (T x) y
  have h2 := hT x (T y)
  exact h1.trans h2

end GenericCore

/-! ## The four-component spinor space and its core -/

/-- The continuous-momentum QED bosonic space `L²(ℝ³_k × ℝ³_A)`. -/
abbrev QedBosonSpace : Type := L2d 6

/-- The scalar six-coordinate Gauss-polynomial core. -/
abbrev QedBosonCore : Submodule ℂ QedBosonSpace := polyGaussCore (d := 6)

/-- The four-component spinor space `L²(ℝ³_k × ℝ³_A) ⊗ ℂ⁴`. -/
abbrev QedSpinSpace : Type := PiLp 2 (fun _ : Fin 4 => QedBosonSpace)

/-- The bundled spinor Hilbert space. -/
def QedSpinIPSpace : BookProof.TensorCore.IPSpace := ⟨QedSpinSpace⟩

/-- The spinor Gauss-polynomial core: every spinor component lies in the scalar core. -/
def QedSpinCore : Submodule ℂ QedSpinSpace where
  carrier := {u | ∀ r : Fin 4, WithLp.ofLp u r ∈ (QedBosonCore : Set QedBosonSpace)}
  zero_mem' := by
    intro r
    rw [PiLp.zero_apply]
    exact QedBosonCore.zero_mem
  add_mem' := by
    intro u v hu hv r
    rw [PiLp.add_apply]
    exact QedBosonCore.add_mem (hu r) (hv r)
  smul_mem' := by
    intro c u hu r
    rw [PiLp.smul_apply]
    exact QedBosonCore.smul_mem c (hu r)

/-- The `r`-th spinor component of a core element, as a scalar core element. -/
def qedSpinComponent (u : QedSpinCore) (r : Fin 4) : QedBosonCore :=
  ⟨WithLp.ofLp (u : QedSpinSpace) r, u.2 r⟩

@[simp] theorem qedSpinComponent_coe (u : QedSpinCore) (r : Fin 4) :
    ((qedSpinComponent u r : QedBosonCore) : QedBosonSpace) =
      WithLp.ofLp (u : QedSpinSpace) r := rfl

theorem qedSpinComponent_add (u v : QedSpinCore) (r : Fin 4) :
    qedSpinComponent (u + v) r = qedSpinComponent u r + qedSpinComponent v r :=
  Subtype.ext (by simp [qedSpinComponent])

theorem qedSpinComponent_smul (c : ℂ) (u : QedSpinCore) (r : Fin 4) :
    qedSpinComponent (c • u) r = c • qedSpinComponent u r :=
  Subtype.ext (by simp [qedSpinComponent])

/-- The ambient spinor action of a scalar core endomorphism and a `4 × 4` matrix. -/
def qedSpinTensorAmbient (T : QedBosonCore →ₗ[ℂ] QedBosonCore)
    (M : Matrix (Fin 4) (Fin 4) ℂ) : QedSpinCore →ₗ[ℂ] QedSpinSpace where
  toFun u :=
    WithLp.toLp 2 (fun r =>
      ∑ s : Fin 4, M r s •
        ((T (qedSpinComponent u s) : QedBosonCore) : QedBosonSpace))
  map_add' u v := by
    apply WithLp.ofLp_injective
    funext r
    simp only [PiLp.add_apply, qedSpinComponent_add, map_add, Submodule.coe_add,
      smul_add, Finset.sum_add_distrib]
  map_smul' c u := by
    apply WithLp.ofLp_injective
    funext r
    simp only [PiLp.smul_apply, RingHom.id_apply, qedSpinComponent_smul, map_smul,
      Submodule.coe_smul, Finset.smul_sum, smul_smul]
    exact Finset.sum_congr rfl fun s _ => by rw [mul_comm]

theorem qedSpinTensorAmbient_mem_core (T : QedBosonCore →ₗ[ℂ] QedBosonCore)
    (M : Matrix (Fin 4) (Fin 4) ℂ) (u : QedSpinCore) :
    qedSpinTensorAmbient T M u ∈ QedSpinCore := by
  intro r
  rw [qedSpinTensorAmbient]
  simp only [LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp]
  exact QedBosonCore.sum_mem fun s _ =>
    QedBosonCore.smul_mem (M r s) (T (qedSpinComponent u s)).2

/-- The core endomorphism induced by a scalar core endomorphism and a `4 × 4` matrix. -/
def qedSpinTensor (T : QedBosonCore →ₗ[ℂ] QedBosonCore)
    (M : Matrix (Fin 4) (Fin 4) ℂ) : QedSpinCore →ₗ[ℂ] QedSpinCore :=
  (qedSpinTensorAmbient T M).codRestrict QedSpinCore
    (qedSpinTensorAmbient_mem_core T M)

@[simp] theorem qedSpinTensor_coe (T : QedBosonCore →ₗ[ℂ] QedBosonCore)
    (M : Matrix (Fin 4) (Fin 4) ℂ) (u : QedSpinCore) :
    ((qedSpinTensor T M u : QedSpinCore) : QedSpinSpace) =
      qedSpinTensorAmbient T M u := rfl

@[simp] theorem qedSpinTensor_ofLp (T : QedBosonCore →ₗ[ℂ] QedBosonCore)
    (M : Matrix (Fin 4) (Fin 4) ℂ) (u : QedSpinCore) (r : Fin 4) :
    (((qedSpinTensor T M u : QedSpinCore) : QedSpinSpace)).ofLp r
      = ∑ s : Fin 4, M r s •
          ((T (qedSpinComponent u s) : QedBosonCore) : QedBosonSpace) := rfl

/-- A matrix tensor a symmetric scalar operator is symmetric when the matrix is
Hermitian. -/
theorem qedSpinTensor_symmetric {T : QedBosonCore →ₗ[ℂ] QedBosonCore}
    (hT : SymmetricOn QedBosonCore (QedBosonCore.subtype.comp T))
    {M : Matrix (Fin 4) (Fin 4) ℂ} (hM : M.conjTranspose = M) :
    SymmetricOn QedSpinCore (QedSpinCore.subtype.comp (qedSpinTensor T M)) := by
  intro u v
  have hentry : ∀ r s : Fin 4, (starRingEnd ℂ) (M r s) = M s r := by
    intro r s
    have h : M.conjTranspose s r = M s r := by rw [hM]
    simpa [Matrix.conjTranspose_apply] using h
  have hstep : ∀ r s : Fin 4,
      (inner ℂ ((T (qedSpinComponent u s) : QedBosonCore) : QedBosonSpace)
        ((v : QedSpinSpace).ofLp r) : ℂ)
        = inner ℂ ((u : QedSpinSpace).ofLp s)
          ((T (qedSpinComponent v r) : QedBosonCore) : QedBosonSpace) :=
    fun r s => hT (qedSpinComponent u s) (qedSpinComponent v r)
  simp only [LinearMap.comp_apply, Submodule.subtype_apply, PiLp.inner_apply,
    qedSpinTensor_ofLp, sum_inner, inner_sum, inner_smul_left, inner_smul_right]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun r _ => ?_
  rw [hstep r s, hentry r s]

@[simp] theorem qedSpinTensor_one_ofLp (T : QedBosonCore →ₗ[ℂ] QedBosonCore)
    (u : QedSpinCore) (r : Fin 4) :
    (((qedSpinTensor T (1 : Matrix (Fin 4) (Fin 4) ℂ) u : QedSpinCore) :
        QedSpinSpace)).ofLp r
      = ((T (qedSpinComponent u r) : QedBosonCore) : QedBosonSpace) := by
  rw [qedSpinTensor_ofLp]
  refine (Finset.sum_eq_single r ?_ ?_).trans ?_
  · intro s _ hs
    have hrs : r ≠ s := Ne.symm hs
    simp [hrs]
  · intro hr
    exact absurd (Finset.mem_univ r) hr
  · simp

/-- The diagonal spinor lift of the scalar Maxwell operator has quadratic form
equal to the sum over the four spinor components. -/
theorem qedSpinMaxwell_quadForm (u : QedSpinCore) :
    quadForm (QedSpinCore.subtype.comp
        (qedSpinTensor qedInnerEndo (1 : Matrix (Fin 4) (Fin 4) ℂ))) u
      = ∑ r : Fin 4, quadForm (QedBosonCore.subtype.comp qedInnerEndo)
          (qedSpinComponent u r) := by
  simp only [quadForm, LinearMap.comp_apply, Submodule.subtype_apply, PiLp.inner_apply,
    qedSpinTensor_one_ofLp, Complex.re_sum]
  refine Finset.sum_congr rfl fun r _ => rfl

/-! ## The scalar Maxwell operator on the six-coordinate core -/

theorem qedInnerEndo_symmetric :
    SymmetricOn QedBosonCore (QedBosonCore.subtype.comp qedInnerEndo) := by
  intro x y
  simp only [LinearMap.comp_apply, Submodule.subtype_apply,
    qedInnerEndo_coe_eq_innerHam]
  exact qedMomCont_inner_symmetric x y

theorem qedInnerEndo_nonneg (x : QedBosonCore) :
    0 ≤ quadForm (QedBosonCore.subtype.comp qedInnerEndo) x := by
  have hcomp : (QedBosonCore.subtype.comp qedInnerEndo) x =
      qedMomContModel.innerHam x :=
    qedInnerEndo_coe_eq_innerHam x
  have hq : quadForm (QedBosonCore.subtype.comp qedInnerEndo) x =
      quadForm qedMomContModel.innerHam x := by
    unfold quadForm
    rw [hcomp]
  rw [hq]
  exact qedMomCont_inner_nonneg x

/-! ## Dirac matrices, Clifford relations, and the minimal-coupling symbol -/

/-- The three Hermitian Dirac velocity matrices `α^j = (iγ^0)(iγ^j)`. -/
def qedDiracAlpha (j : Fin 3) : Matrix (Fin 4) (Fin 4) ℂ := Kin j

/-- The Hermitian Dirac mass matrix `β = i(iγ^0)`. -/
def qedDiracBeta : Matrix (Fin 4) (Fin 4) ℂ := Complex.I • MassA

theorem qedDiracAlpha_sq (j : Fin 3) :
    qedDiracAlpha j * qedDiracAlpha j = 1 :=
  Kin_sq j

theorem qedDiracAlpha_anticomm (i j : Fin 3) (hij : i ≠ j) :
    qedDiracAlpha i * qedDiracAlpha j + qedDiracAlpha j * qedDiracAlpha i = 0 :=
  Kin_anticomm i j hij

theorem qedDiracAlpha_hermitian (j : Fin 3) :
    (qedDiracAlpha j).conjTranspose = qedDiracAlpha j :=
  Kin_conjTranspose j

theorem qedDiracBeta_hermitian :
    qedDiracBeta.conjTranspose = qedDiracBeta := by
  unfold qedDiracBeta
  rw [Matrix.conjTranspose_smul, MassA_conjTranspose]
  have hI : star Complex.I = -Complex.I := by simp
  rw [hI]
  simp only [neg_smul, smul_neg, neg_neg]

theorem qedDiracBeta_sq : qedDiracBeta * qedDiracBeta = 1 := by
  unfold qedDiracBeta
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, MassA_sq, Complex.I_mul_I]
  simp

theorem qedDiracAlpha_anticomm_beta (j : Fin 3) :
    qedDiracAlpha j * qedDiracBeta + qedDiracBeta * qedDiracAlpha j = 0 := by
  unfold qedDiracAlpha qedDiracBeta
  rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_add, Kin_MassA_anticomm j, smul_zero]

/-- The Hermitian mass matrix `m β` for a real mass parameter `m`. -/
def qedDiracMassMatrix (m : ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  ((m : ℝ) : ℂ) • qedDiracBeta

theorem qedDiracMassMatrix_hermitian (m : ℝ) :
    (qedDiracMassMatrix m).conjTranspose = qedDiracMassMatrix m := by
  unfold qedDiracMassMatrix
  rw [Matrix.conjTranspose_smul, qedDiracBeta_hermitian, Complex.star_def,
    Complex.conj_ofReal]

/-- The real velocity polynomial `k_j − e A_j` in the six continuous coordinates. -/
def qedDiracVelocityPoly (j : Fin 3) (e : ℝ) : MvPolynomial (Fin 6) ℂ :=
  X (qedKCoord j) - ((e : ℝ) : ℂ) • X (qedACoord j)

theorem qedDiracVelocityPoly_real (j : Fin 3) (e : ℝ) :
    RealCoeff (qedDiracVelocityPoly j e) := by
  unfold qedDiracVelocityPoly RealCoeff
  rw [starP_sub, starP_real_smul, starP_X, starP_X]

/-- Multiplication by `k_j − e A_j` on the scalar Gauss-polynomial core. -/
def qedDiracVelocityCore (j : Fin 3) (e : ℝ) :
    QedBosonCore →ₗ[ℂ] QedBosonCore :=
  (coreRepPoly 6).op (mulOp (qedDiracVelocityPoly j e))

theorem qedDiracVelocityCore_symmetric (j : Fin 3) (e : ℝ) :
    SymmetricOn QedBosonCore (QedBosonCore.subtype.comp (qedDiracVelocityCore j e)) :=
  (coreRepPoly 6).symmetricOn_op
    (mulOp_polySym (qedDiracVelocityPoly_real j e))

/-- The first-order minimal-coupling Dirac symbol `D` on the spinor core. -/
def qedDiracFirstOrderCore (e m : ℝ) : QedSpinCore →ₗ[ℂ] QedSpinCore :=
  (∑ j : Fin 3, qedSpinTensor (qedDiracVelocityCore j e) (qedDiracAlpha j))
    + qedSpinTensor LinearMap.id (qedDiracMassMatrix m)

theorem qedSubtype_comp_sum {ι : Type*} [Fintype ι]
    (T : ι → QedSpinCore →ₗ[ℂ] QedSpinCore) :
    QedSpinCore.subtype.comp (∑ i : ι, T i) =
      ∑ i : ι, QedSpinCore.subtype.comp (T i) := by
  ext u
  simp [LinearMap.sum_apply, Finset.sum_apply]

theorem qedDiracFirstOrderCore_symmetric (e m : ℝ) :
    SymmetricOn QedSpinCore
      (QedSpinCore.subtype.comp (qedDiracFirstOrderCore e m)) := by
  have hsplit : QedSpinCore.subtype.comp (qedDiracFirstOrderCore e m) =
      QedSpinCore.subtype.comp
          (∑ j : Fin 3, qedSpinTensor (qedDiracVelocityCore j e) (qedDiracAlpha j))
        + QedSpinCore.subtype.comp
          (qedSpinTensor LinearMap.id (qedDiracMassMatrix m)) := by
    unfold qedDiracFirstOrderCore
    rw [LinearMap.comp_add]
  rw [hsplit]
  refine qedSymmetricOn_add ?_ ?_
  · rw [qedSubtype_comp_sum]
    exact qedSymmetricOn_univ_sum _ fun j =>
      qedSpinTensor_symmetric (qedDiracVelocityCore_symmetric j e)
        (qedDiracAlpha_hermitian j)
  · exact qedSpinTensor_symmetric (fun _ _ => rfl)
      (qedDiracMassMatrix_hermitian m)

/-- The complete positive charged-matter inner Hamiltonian
`h = ½|π_A|² + ½|k × A|² + D²` on the spinor Gauss-polynomial core. -/
def qedDiracMatterHamiltonian (e m : ℝ) : QedSpinCore →ₗ[ℂ] QedSpinSpace :=
  QedSpinCore.subtype.comp
      (qedSpinTensor qedInnerEndo (1 : Matrix (Fin 4) (Fin 4) ℂ))
    + QedSpinCore.subtype.comp
      ((qedDiracFirstOrderCore e m).comp (qedDiracFirstOrderCore e m))

theorem qedDiracMatterHamiltonian_symmetric (e m : ℝ) :
    SymmetricOn QedSpinCore (qedDiracMatterHamiltonian e m) := by
  unfold qedDiracMatterHamiltonian
  refine qedSymmetricOn_add ?_ ?_
  · exact qedSpinTensor_symmetric qedInnerEndo_symmetric
      (by simp : (1 : Matrix (Fin 4) (Fin 4) ℂ).conjTranspose = 1)
  · exact qedSymmetricOn_comp_self (qedDiracFirstOrderCore e m)
      (qedDiracFirstOrderCore_symmetric e m)

theorem qedSpinMaxwell_nonneg (u : QedSpinCore) :
    0 ≤ quadForm (QedSpinCore.subtype.comp
      (qedSpinTensor qedInnerEndo (1 : Matrix (Fin 4) (Fin 4) ℂ))) u := by
  rw [qedSpinMaxwell_quadForm]
  exact Finset.sum_nonneg fun r _ =>
    qedInnerEndo_nonneg (qedSpinComponent u r)

theorem qedDiracMatterHamiltonian_positive (e m : ℝ) (u : QedSpinCore) :
    0 ≤ quadForm (qedDiracMatterHamiltonian e m) u := by
  unfold qedDiracMatterHamiltonian
  rw [qedQuadForm_add]
  refine add_nonneg (qedSpinMaxwell_nonneg u) ?_
  rw [qedQuadForm_comp_self (qedDiracFirstOrderCore e m)
    (qedDiracFirstOrderCore_symmetric e m) u]
  positivity

/-! ## A concrete inhabited charged-matter interface -/

/-- The concrete minimal-coupling charged-matter interface at coupling `e` and
mass `m`. -/
def qedDiracChargedMatterInterface (e m : ℝ) : ChargedMatterQedInterface where
  E := QedSpinIPSpace
  core := QedSpinCore
  h := qedDiracMatterHamiltonian e m
  symmetric := qedDiracMatterHamiltonian_symmetric e m
  positive := qedDiracMatterHamiltonian_positive e m

/-- The unit-coupling, unit-mass charged-matter interface inhabitant. -/
def qedDiracChargedMatterInterfaceUnit : ChargedMatterQedInterface :=
  qedDiracChargedMatterInterface 1 1

theorem qed_dirac_interface_exists : Nonempty ChargedMatterQedInterface :=
  ⟨qedDiracChargedMatterInterfaceUnit⟩

end

end BookProof.QedDiracMatter
