import Mathlib
import BookProof.ChapterSecondQuantizationFriedrichs
import BookProof.Phi4.ChapterScalarMehler
import BookProof.Phi4.ChapterScalarWindows
import BookProof.Sm.ChapterSmHamiltonian
import BookProof.Qym.ChapterYangMillsMomContGap

/-!
# The direct-Fourier continuous-momentum bosonic Standard Model (`SM-DF1`)

On `book.tex`'s decoupled inner Hilbert space `L²(ℝ³_k × ℝ⁴⁰_Q)` (`d = 43`: three continuous
spatial momentum coordinates `k_i` and forty real bosonic field amplitudes
`Q = (G_j^a, W_j^m, B_j, φ_a)`), every spatial derivative `∂_{x_j}` maps under the unitary
3D Fourier transform to multiplication by `i k_j`, which **commutes identically** with every
field coordinate `Q_m` and every algebraic interaction `W_r(Q)`.

For all `49` bosonic squares — `24` gluon magnetic, `9` weak magnetic, `3` hypercharge
magnetic, `12` realified Higgs covariant derivatives `(D_i φ)_a`, and `1` Higgs wall —
the anti-Hermitian derivative term `U_r = i u_r` (`u_r` real) and the Hermitian algebraic
term `W_r = w_r` (`w_r` real) satisfy `[W_r, U_r] = 0`, so the cross term cancels identically:

`(i u_r + w_r)^* (i u_r + w_r) = u_r² + w_r²`.

This eliminates both the `120` static derivative-jet coordinates of the legacy `163`-coordinate
E1 arena and all bosonic momentum convolutions.  The resulting inner Hamiltonian is a
`Model 43 40 94` (`smMomContModel P`), for which this module proves:

* **Exact `[W_r, U_r] = 0` splitting** for gluon (`smG_mag_sq_split`), weak (`smW_mag_sq_split`),
  and Higgs covariant derivatives (`smHiggs_covD_sq_split`).
* **Unconditional ESA, Friedrichs conservation, window & Mehler–SIRK convergence:**
  `smMomCont_inner_esa`, `smMomCont_outer_esa`,
  `smMomCont_outerStoneFlow_eq_gammaBosonic` (`Γ(e^{-it h_F}) = e^{-it (dΓ(h))_F}`),
  `smMomCont_window_solve_convergence`, and `smMomCont_mehler_sirk`.
* **Unconditional Tier-2 bosonic inner & outer mass gap** via bilinear slicing:
  `smMomCont_gluon_inner_gap`, `smMomCont_weak_inner_gap`,
  `smMomCont_bosonic_closure_floor`, `smMomCont_bosonic_outer_gap`.
* **Classical unbroken-`U(1)_em` photon dispersion and IR gaplessness contrast:**
  `smMomCont_photon_dispersion` and `smMomCont_photon_ir_no_gap`.

## Honest boundary

This module covers the **bosonic** sector `h_B^cont` on `L²(ℝ³_k × ℝ⁴⁰_Q)`.  The coupled
fermionic/Dirac/gauge/Yukawa inner operator lives in `BookProof/Sm/ChapterSmMomContFullEsa.lean`.
No claim is made about the Clay/Osterwalder–Schrader 4D continuum Standard Model or about
quantitative rest-frame mass-gap values.
-/

namespace BookProof.SmMomCont

open MeasureTheory MvPolynomial Complex Filter Topology
open BookProof.Phi4
open BookProof.SmHamiltonian
open BookProof.YangMillsHermite BookProof.YangMillsFriedrichs BookProof.YangMillsNonAbelianEsa
open BookProof.YangMillsMomContGap
open BookProof.HermiteProductCore BookProof.FarisLavine
open BookProof.EsaClosure BookProof.StoneBridge BookProof.ChapterStoneResolvent
open BookProof.FriedrichsExtension BookProof.SecondQuantizationFriedrichs
open BookProof.TensorCore BookProof.FockStatistics BookProof.SecondQuantizationCore
open scoped InnerProductSpace

noncomputable section

/-! ## 1. Coordinates of `L²(ℝ³_k × ℝ⁴⁰_Q)` (`d = 43`) -/

/-- The continuous spatial momentum coordinate `k_i` (`0..2`). -/
def smKCoord (i : Fin 3) : Fin 43 := ⟨i.val, by omega⟩

/-- The `40` real bosonic field coordinates `Q_m` (`3..42`). -/
def smQCoord (m : Fin 40) : Fin 43 := ⟨3 + m.val, by omega⟩

/-- The `24` gluon field coordinates `G_j^a` (`3..26`). -/
def smGCoord (a : Fin 8) (j : Fin 3) : Fin 43 := ⟨3 + 3 * a.val + j.val, by omega⟩

/-- The `9` weak field coordinates `W_j^m` (`27..35`). -/
def smWCoord (m : Fin 3) (j : Fin 3) : Fin 43 := ⟨27 + 3 * m.val + j.val, by omega⟩

/-- The `3` hypercharge field coordinates `B_j` (`36..38`). -/
def smBCoord (j : Fin 3) : Fin 43 := ⟨36 + j.val, by omega⟩

/-- The `4` real Higgs doublet coordinates `φ_a` (`39..42`). -/
def smPhiCoord (a : Fin 4) : Fin 43 := ⟨39 + a.val, by omega⟩

theorem smKCoord_injective : Function.Injective smKCoord := by
  intro i j h; apply Fin.ext; simpa [smKCoord] using congrArg Fin.val h

theorem smQCoord_injective : Function.Injective smQCoord := by
  intro m n h; apply Fin.ext; have := congrArg Fin.val h; dsimp [smQCoord] at this; omega

theorem smKCoord_ne_smQCoord (i : Fin 3) (m : Fin 40) : smKCoord i ≠ smQCoord m := by
  intro h; have := congrArg Fin.val h; dsimp [smKCoord, smQCoord] at this; omega

theorem smGCoord_eq_iff (a b : Fin 8) (j l : Fin 3) :
    smGCoord a j = smGCoord b l ↔ a = b ∧ j = l := by
  constructor
  · intro h; have hv := congrArg Fin.val h; dsimp [smGCoord] at hv
    exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
  · rintro ⟨rfl, rfl⟩; rfl

theorem smGCoord_injective : Function.Injective (fun p : Fin 8 × Fin 3 => smGCoord p.1 p.2) := by
  intro p q h; obtain ⟨h1, h2⟩ := (smGCoord_eq_iff p.1 q.1 p.2 q.2).mp h; exact Prod.ext h1 h2

theorem smWCoord_eq_iff (m n : Fin 3) (j l : Fin 3) :
    smWCoord m j = smWCoord n l ↔ m = n ∧ j = l := by
  constructor
  · intro h; have hv := congrArg Fin.val h; dsimp [smWCoord] at hv
    exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
  · rintro ⟨rfl, rfl⟩; rfl

theorem smWCoord_injective : Function.Injective (fun p : Fin 3 × Fin 3 => smWCoord p.1 p.2) := by
  intro p q h; obtain ⟨h1, h2⟩ := (smWCoord_eq_iff p.1 q.1 p.2 q.2).mp h; exact Prod.ext h1 h2

theorem smBCoord_injective : Function.Injective smBCoord := by
  intro j l h; apply Fin.ext; have := congrArg Fin.val h; dsimp [smBCoord] at this; omega

theorem smPhiCoord_injective : Function.Injective smPhiCoord := by
  intro a b h; apply Fin.ext; have := congrArg Fin.val h; dsimp [smPhiCoord] at this; omega

theorem smGCoord_eq_smQCoord (a : Fin 8) (j : Fin 3) :
    smGCoord a j = smQCoord ⟨3 * a.val + j.val, by omega⟩ := by
  apply Fin.ext; dsimp [smGCoord, smQCoord]; omega

theorem smWCoord_eq_smQCoord (m : Fin 3) (j : Fin 3) :
    smWCoord m j = smQCoord ⟨24 + 3 * m.val + j.val, by omega⟩ := by
  apply Fin.ext; dsimp [smWCoord, smQCoord]; omega

theorem smBCoord_eq_smQCoord (j : Fin 3) :
    smBCoord j = smQCoord ⟨33 + j.val, by omega⟩ := by
  apply Fin.ext; dsimp [smBCoord, smQCoord]; omega

theorem smPhiCoord_eq_smQCoord (a : Fin 4) :
    smPhiCoord a = smQCoord ⟨36 + a.val, by omega⟩ := by
  apply Fin.ext; dsimp [smPhiCoord, smQCoord]; omega

/-! ## 2. Exact `[W_r, U_r] = 0` splitting for anti-Hermitian + Hermitian multipliers -/

/-- Multiplying a real-coefficient polynomial by `i` produces an anti-Hermitian symbol. -/
theorem starP_I_smul_of_realCoeff {d : ℕ} {u : MvPolynomial (Fin d) ℂ} (hu : RealCoeff u) :
    starP (Complex.I • u) = -(Complex.I • u) := by
  rw [starP_smul, Complex.conj_I, show starP u = u from hu, neg_smul]

/-- Any algebraic multiplier `w` commutes identically with `i u`. -/
theorem comm_mulOp_I_smul {d : ℕ} (w u : MvPolynomial (Fin d) ℂ) :
    (mulOp w).comp (mulOp (Complex.I • u)) = (mulOp (Complex.I • u)).comp (mulOp w) := by
  refine LinearMap.ext fun p => ?_
  simp only [LinearMap.comp_apply, mulOp_apply, smul_eq_C_mul]
  ring

/-- **Exact `[W_r, U_r] = 0` square splitting:** for any two real-coefficient polynomials
`u, w`, `(i u + w)* (i u + w) = u² + w²` as multiplication operators on polynomials (and
hence on `polyGaussCore` via `(coreRepPoly d).op`). -/
theorem antiHermitian_add_hermitian_sq_eq {d : ℕ} {u w : MvPolynomial (Fin d) ℂ}
    (hu : RealCoeff u) (hw : RealCoeff w) :
    (mulOp (starP (Complex.I • u + w))).comp (mulOp (Complex.I • u + w)) =
      (mulOp u).comp (mulOp u) + (mulOp w).comp (mulOp w) := by
  refine LinearMap.ext fun p => ?_
  rw [starP_add, starP_I_smul_of_realCoeff hu, show starP w = w from hw]
  simp only [LinearMap.comp_apply, LinearMap.add_apply, mulOp_apply, smul_eq_C_mul]
  have hI2 : (C Complex.I : MvPolynomial (Fin d) ℂ) * C Complex.I = -1 := by
    rw [← map_mul, Complex.I_mul_I, map_neg, map_one]
  calc (-(C Complex.I * u) + w) * ((C Complex.I * u + w) * p)
      = (-(C Complex.I * C Complex.I) * (u * u) + w * w) * p := by ring
    _ = (u * u + w * w) * p := by rw [hI2]; ring
    _ = u * (u * p) + w * (w * p) := by ring

/-- Operator-level form of `antiHermitian_add_hermitian_sq_eq` on `polyGaussCore (d := 43)`. -/
theorem core_antiHermitian_add_hermitian_sq_eq {u w : MvPolynomial (Fin 43) ℂ}
    (hu : RealCoeff u) (hw : RealCoeff w) :
    ((coreRepPoly 43).op (mulOp (starP (Complex.I • u + w)))).comp
        ((coreRepPoly 43).op (mulOp (Complex.I • u + w))) =
      ((coreRepPoly 43).op (mulOp u)).comp ((coreRepPoly 43).op (mulOp u)) +
        ((coreRepPoly 43).op (mulOp w)).comp ((coreRepPoly 43).op (mulOp w)) := by
  refine LinearMap.ext fun x => ?_
  have hpoly := antiHermitian_add_hermitian_sq_eq hu hw
  have hx := congrArg (fun T : Module.End ℂ (MvPolynomial (Fin 43) ℂ) =>
    (coreRepPoly 43).op T x) hpoly
  simpa only [LinearMap.comp_apply, LinearMap.add_apply, CoreRep.op_apply, map_add,
    LinearEquiv.symm_apply_apply] using hx

/-! ## 3. The 49 bosonic `(u_r, w_r)` pairs and their 94 real squared forms -/

/-- Gluon curl symbol `(k × G^a)_i`. -/
def smGCross (a : Fin 8) (i : Fin 3) : MvPolynomial (Fin 43) ℂ :=
  ∑ j : Fin 3, ∑ l : Fin 3, ((levi i j l : ℝ) : ℂ) • (X (smKCoord j) * X (smGCoord a l))

/-- Gluon non-abelian commutator `(g_s / 2) ε_{ijl} f^{abc} G_j^b G_l^c`. -/
def smGComm (P : SmParams) (a : Fin 8) (i : Fin 3) : MvPolynomial (Fin 43) ℂ :=
  ((P.gs / 2 : ℝ) : ℂ) • ∑ j : Fin 3, ∑ l : Fin 3, ((levi i j l : ℝ) : ℂ) •
    ∑ b : Fin 8, ∑ c : Fin 8, ((P.fabc a b c : ℝ) : ℂ) •
      (X (smGCoord b j) * X (smGCoord c l))

/-- Weak curl symbol `(k × W^m)_i`. -/
def smWCross (m : Fin 3) (i : Fin 3) : MvPolynomial (Fin 43) ℂ :=
  ∑ j : Fin 3, ∑ l : Fin 3, ((levi i j l : ℝ) : ℂ) • (X (smKCoord j) * X (smWCoord m l))

/-- Weak non-abelian commutator `(g / 2) ε_{ijl} ε^{mbc} W_j^b W_l^c`. -/
def smWComm (P : SmParams) (m : Fin 3) (i : Fin 3) : MvPolynomial (Fin 43) ℂ :=
  ((P.gw / 2 : ℝ) : ℂ) • ∑ j : Fin 3, ∑ l : Fin 3, ((levi i j l : ℝ) : ℂ) •
    ∑ b : Fin 3, ∑ c : Fin 3, ((P.eabc m b c : ℝ) : ℂ) •
      (X (smWCoord b j) * X (smWCoord c l))

/-- Hypercharge curl symbol `(k × B)_i`. -/
def smBCross (i : Fin 3) : MvPolynomial (Fin 43) ℂ :=
  ∑ j : Fin 3, ∑ l : Fin 3, ((levi i j l : ℝ) : ℂ) • (X (smKCoord j) * X (smBCoord l))

/-- Realified Higgs spatial derivative symbol `k_i φ_a`. -/
def smHiggsGrad (a : Fin 4) (i : Fin 3) : MvPolynomial (Fin 43) ℂ :=
  X (smKCoord i) * X (smPhiCoord a)

/-- Realified Higgs electroweak connection term `g W_i^j (τ_j/2 φ)_a + g' B_i (σ_3/2 φ)_a`. -/
def smHiggsConn (P : SmParams) (a : Fin 4) (i : Fin 3) : MvPolynomial (Fin 43) ℂ :=
  ((P.gw : ℝ) : ℂ) • ∑ j : Fin 3, ∑ b : Fin 4, ((P.tgen j a b : ℝ) : ℂ) •
      (X (smWCoord j i) * X (smPhiCoord b))
    + ((P.gy : ℝ) : ℂ) • ∑ b : Fin 4, ((P.ygen a b : ℝ) : ℂ) •
      (X (smBCoord i) * X (smPhiCoord b))

/-- The Higgs wall `√(λ / 2) (‖φ‖² - v²)`. -/
def smMomWall (P : SmParams) : MvPolynomial (Fin 43) ℂ :=
  ((Real.sqrt (P.lam / 2) : ℝ) : ℂ) •
    ((∑ a : Fin 4, X (smPhiCoord a) * X (smPhiCoord a)) - C ((P.vev ^ 2 : ℝ) : ℂ))

theorem realCoeff_smGCross (a : Fin 8) (i : Fin 3) : RealCoeff (smGCross a i) :=
  RealCoeff.sum fun _ _ => RealCoeff.sum fun _ _ =>
    RealCoeff.smul ((realCoeff_X _).mul (realCoeff_X _))

theorem realCoeff_smGComm (P : SmParams) (a : Fin 8) (i : Fin 3) :
    RealCoeff (smGComm P a i) :=
  RealCoeff.smul (RealCoeff.sum fun _ _ => RealCoeff.sum fun _ _ =>
    RealCoeff.smul (RealCoeff.sum fun _ _ => RealCoeff.sum fun _ _ =>
      RealCoeff.smul ((realCoeff_X _).mul (realCoeff_X _))))

theorem realCoeff_smWCross (m : Fin 3) (i : Fin 3) : RealCoeff (smWCross m i) :=
  RealCoeff.sum fun _ _ => RealCoeff.sum fun _ _ =>
    RealCoeff.smul ((realCoeff_X _).mul (realCoeff_X _))

theorem realCoeff_smWComm (P : SmParams) (m : Fin 3) (i : Fin 3) :
    RealCoeff (smWComm P m i) :=
  RealCoeff.smul (RealCoeff.sum fun _ _ => RealCoeff.sum fun _ _ =>
    RealCoeff.smul (RealCoeff.sum fun _ _ => RealCoeff.sum fun _ _ =>
      RealCoeff.smul ((realCoeff_X _).mul (realCoeff_X _))))

theorem realCoeff_smBCross (i : Fin 3) : RealCoeff (smBCross i) :=
  RealCoeff.sum fun _ _ => RealCoeff.sum fun _ _ =>
    RealCoeff.smul ((realCoeff_X _).mul (realCoeff_X _))

theorem realCoeff_smHiggsGrad (a : Fin 4) (i : Fin 3) : RealCoeff (smHiggsGrad a i) :=
  (realCoeff_X _).mul (realCoeff_X _)

theorem realCoeff_smHiggsConn (P : SmParams) (a : Fin 4) (i : Fin 3) :
    RealCoeff (smHiggsConn P a i) :=
  RealCoeff.add
    (RealCoeff.smul (RealCoeff.sum fun _ _ => RealCoeff.sum fun _ _ =>
      RealCoeff.smul ((realCoeff_X _).mul (realCoeff_X _))))
    (RealCoeff.smul (RealCoeff.sum fun _ _ =>
      RealCoeff.smul ((realCoeff_X _).mul (realCoeff_X _))))

theorem realCoeff_smMomWall (P : SmParams) : RealCoeff (smMomWall P) :=
  RealCoeff.smul (RealCoeff.sub'
    (RealCoeff.sum fun _ _ => (realCoeff_X _).mul (realCoeff_X _))
    (realCoeff_C_real _))

/-- Exact `[W, U] = 0` splitting for the gluon magnetic field strength `B^G = i(k × G) + W^G`. -/
theorem smG_mag_sq_split (P : SmParams) (a : Fin 8) (i : Fin 3) :
    (mulOp (starP (Complex.I • smGCross a i + smGComm P a i))).comp
        (mulOp (Complex.I • smGCross a i + smGComm P a i)) =
      (mulOp (smGCross a i)).comp (mulOp (smGCross a i)) +
        (mulOp (smGComm P a i)).comp (mulOp (smGComm P a i)) :=
  antiHermitian_add_hermitian_sq_eq (realCoeff_smGCross a i) (realCoeff_smGComm P a i)

/-- Exact `[W, U] = 0` splitting for the weak magnetic field strength `B^W = i(k × W) + W^W`. -/
theorem smW_mag_sq_split (P : SmParams) (m : Fin 3) (i : Fin 3) :
    (mulOp (starP (Complex.I • smWCross m i + smWComm P m i))).comp
        (mulOp (Complex.I • smWCross m i + smWComm P m i)) =
      (mulOp (smWCross m i)).comp (mulOp (smWCross m i)) +
        (mulOp (smWComm P m i)).comp (mulOp (smWComm P m i)) :=
  antiHermitian_add_hermitian_sq_eq (realCoeff_smWCross m i) (realCoeff_smWComm P m i)

/-- Exact `[W, U] = 0` splitting for each realified Higgs covariant derivative
`(D_i φ)_a = i k_i φ_a + (M_i(W, B) φ)_a`. -/
theorem smHiggs_covD_sq_split (P : SmParams) (a : Fin 4) (i : Fin 3) :
    (mulOp (starP (Complex.I • smHiggsGrad a i + smHiggsConn P a i))).comp
        (mulOp (Complex.I • smHiggsGrad a i + smHiggsConn P a i)) =
      (mulOp (smHiggsGrad a i)).comp (mulOp (smHiggsGrad a i)) +
        (mulOp (smHiggsConn P a i)).comp (mulOp (smHiggsConn P a i)) :=
  antiHermitian_add_hermitian_sq_eq (realCoeff_smHiggsGrad a i) (realCoeff_smHiggsConn P a i)

/-! ## 4. The `94` real squared forms and `smMomContModel P : Model 43 40 94` -/

def gCrossIdx (a : Fin 8) (i : Fin 3) : Fin 94 := ⟨3 * a.val + i.val, by omega⟩
def gCommIdx (a : Fin 8) (i : Fin 3) : Fin 94 := ⟨24 + 3 * a.val + i.val, by omega⟩
def wCrossIdx (m : Fin 3) (i : Fin 3) : Fin 94 := ⟨48 + 3 * m.val + i.val, by omega⟩
def wCommIdx (m : Fin 3) (i : Fin 3) : Fin 94 := ⟨57 + 3 * m.val + i.val, by omega⟩
def bCrossIdx (i : Fin 3) : Fin 94 := ⟨66 + i.val, by omega⟩
def higgsGradIdx (a : Fin 4) (i : Fin 3) : Fin 94 := ⟨69 + 3 * a.val + i.val, by omega⟩
def higgsConnIdx (a : Fin 4) (i : Fin 3) : Fin 94 := ⟨81 + 3 * a.val + i.val, by omega⟩
def wallFormIdx : Fin 94 := ⟨93, by omega⟩

/-- The `94` real squared forms of the direct-Fourier bosonic SM Hamiltonian:
`24 + 24` gluon, `9 + 9` weak, `3` hypercharge, `12 + 12` Higgs covariant derivative,
and `1` Higgs wall. -/
def smMomForm (P : SmParams) (r : Fin 94) : MvPolynomial (Fin 43) ℂ :=
  if h1 : r.val < 24 then
    smGCross ⟨r.val / 3, by omega⟩ ⟨r.val % 3, by omega⟩
  else if h2 : r.val < 48 then
    smGComm P ⟨(r.val - 24) / 3, by omega⟩ ⟨(r.val - 24) % 3, by omega⟩
  else if h3 : r.val < 57 then
    smWCross ⟨(r.val - 48) / 3, by omega⟩ ⟨(r.val - 48) % 3, by omega⟩
  else if h4 : r.val < 66 then
    smWComm P ⟨(r.val - 57) / 3, by omega⟩ ⟨(r.val - 57) % 3, by omega⟩
  else if h5 : r.val < 69 then
    smBCross ⟨r.val - 66, by omega⟩
  else if h6 : r.val < 81 then
    smHiggsGrad ⟨(r.val - 69) / 3, by omega⟩ ⟨(r.val - 69) % 3, by omega⟩
  else if h7 : r.val < 93 then
    smHiggsConn P ⟨(r.val - 81) / 3, by omega⟩ ⟨(r.val - 81) % 3, by omega⟩
  else
    smMomWall P

@[simp] theorem smMomForm_gCrossIdx (P : SmParams) (a : Fin 8) (i : Fin 3) :
    smMomForm P (gCrossIdx a i) = smGCross a i := by
  unfold smMomForm gCrossIdx
  have h1 : 3 * a.val + i.val < 24 := by omega
  simp only [h1, dite_true]
  congr 1 <;> (apply Fin.ext; dsimp; omega)

@[simp] theorem smMomForm_gCommIdx (P : SmParams) (a : Fin 8) (i : Fin 3) :
    smMomForm P (gCommIdx a i) = smGComm P a i := by
  unfold smMomForm gCommIdx
  have h1 : ¬ (24 + 3 * a.val + i.val < 24) := by omega
  have h2 : 24 + 3 * a.val + i.val < 48 := by omega
  simp only [h1, h2, dite_false, dite_true]
  congr 1 <;> (apply Fin.ext; dsimp; omega)

@[simp] theorem smMomForm_wCrossIdx (P : SmParams) (m : Fin 3) (i : Fin 3) :
    smMomForm P (wCrossIdx m i) = smWCross m i := by
  unfold smMomForm wCrossIdx
  have h1 : ¬ (48 + 3 * m.val + i.val < 24) := by omega
  have h2 : ¬ (48 + 3 * m.val + i.val < 48) := by omega
  have h3 : 48 + 3 * m.val + i.val < 57 := by omega
  simp only [h1, h2, h3, dite_false, dite_true]
  congr 1 <;> (apply Fin.ext; dsimp; omega)

@[simp] theorem smMomForm_wCommIdx (P : SmParams) (m : Fin 3) (i : Fin 3) :
    smMomForm P (wCommIdx m i) = smWComm P m i := by
  unfold smMomForm wCommIdx
  have h1 : ¬ (57 + 3 * m.val + i.val < 24) := by omega
  have h2 : ¬ (57 + 3 * m.val + i.val < 48) := by omega
  have h3 : ¬ (57 + 3 * m.val + i.val < 57) := by omega
  have h4 : 57 + 3 * m.val + i.val < 66 := by omega
  simp only [h1, h2, h3, h4, dite_false, dite_true]
  congr 1 <;> (apply Fin.ext; dsimp; omega)

@[simp] theorem smMomForm_bCrossIdx (P : SmParams) (i : Fin 3) :
    smMomForm P (bCrossIdx i) = smBCross i := by
  unfold smMomForm bCrossIdx
  have h1 : ¬ (66 + i.val < 24) := by omega
  have h2 : ¬ (66 + i.val < 48) := by omega
  have h3 : ¬ (66 + i.val < 57) := by omega
  have h4 : ¬ (66 + i.val < 66) := by omega
  have h5 : 66 + i.val < 69 := by omega
  simp only [h1, h2, h3, h4, h5, dite_false, dite_true]
  congr 1; apply Fin.ext; dsimp; omega

@[simp] theorem smMomForm_higgsGradIdx (P : SmParams) (a : Fin 4) (i : Fin 3) :
    smMomForm P (higgsGradIdx a i) = smHiggsGrad a i := by
  unfold smMomForm higgsGradIdx
  have h1 : ¬ (69 + 3 * a.val + i.val < 24) := by omega
  have h2 : ¬ (69 + 3 * a.val + i.val < 48) := by omega
  have h3 : ¬ (69 + 3 * a.val + i.val < 57) := by omega
  have h4 : ¬ (69 + 3 * a.val + i.val < 66) := by omega
  have h5 : ¬ (69 + 3 * a.val + i.val < 69) := by omega
  have h6 : 69 + 3 * a.val + i.val < 81 := by omega
  simp only [h1, h2, h3, h4, h5, h6, dite_false, dite_true]
  congr 1 <;> (apply Fin.ext; dsimp; omega)

@[simp] theorem smMomForm_higgsConnIdx (P : SmParams) (a : Fin 4) (i : Fin 3) :
    smMomForm P (higgsConnIdx a i) = smHiggsConn P a i := by
  unfold smMomForm higgsConnIdx
  have h1 : ¬ (81 + 3 * a.val + i.val < 24) := by omega
  have h2 : ¬ (81 + 3 * a.val + i.val < 48) := by omega
  have h3 : ¬ (81 + 3 * a.val + i.val < 57) := by omega
  have h4 : ¬ (81 + 3 * a.val + i.val < 66) := by omega
  have h5 : ¬ (81 + 3 * a.val + i.val < 69) := by omega
  have h6 : ¬ (81 + 3 * a.val + i.val < 81) := by omega
  have h7 : 81 + 3 * a.val + i.val < 93 := by omega
  simp only [h1, h2, h3, h4, h5, h6, h7, dite_false, dite_true]
  congr 1 <;> (apply Fin.ext; dsimp; omega)

@[simp] theorem smMomForm_wallFormIdx (P : SmParams) :
    smMomForm P wallFormIdx = smMomWall P := by
  unfold smMomForm wallFormIdx
  simp

theorem realCoeff_smMomForm (P : SmParams) (r : Fin 94) : RealCoeff (smMomForm P r) := by
  unfold smMomForm
  split_ifs
  · exact realCoeff_smGCross _ _
  · exact realCoeff_smGComm _ _ _
  · exact realCoeff_smWCross _ _
  · exact realCoeff_smWComm _ _ _
  · exact realCoeff_smBCross _
  · exact realCoeff_smHiggsGrad _ _
  · exact realCoeff_smHiggsConn _ _ _
  · exact realCoeff_smMomWall _

/-- **The direct-Fourier continuous-momentum bosonic Standard-Model Hamiltonian**
on `L²(ℝ³_k × ℝ⁴⁰_Q)`: `43` continuous coordinates, `40` field momenta, `94` real squared
forms, zero static derivative jets, and zero bosonic momentum convolutions. -/
def smMomContModel (P : SmParams) : Model 43 40 94 where
  momentum := smQCoord
  distinct := smQCoord_injective
  form := smMomForm P
  real_form := realCoeff_smMomForm P

/-! ## 5. Unconditional ESA, Friedrichs conservation, window & Mehler–SIRK convergence -/

theorem smMomCont_inner_esa (P : SmParams) :
    EssentiallySelfAdjointOn (polyGaussCore (d := 43)) (smMomContModel P).innerHam :=
  Model.inner_esa _

theorem smMomCont_inner_symmetric (P : SmParams) :
    SymmetricOn (polyGaussCore (d := 43)) (smMomContModel P).innerHam :=
  Model.symmetric _

theorem smMomCont_inner_nonneg (P : SmParams) (x : polyGaussCore (d := 43)) :
    0 ≤ quadForm (smMomContModel P).innerHam x :=
  Model.nonneg _ x

theorem smMomCont_positive_extension (P : SmParams) :
    ∃ (D : Submodule ℂ (L2d 43)) (A : D →ₗ[ℂ] L2d 43),
      IsPositiveSelfAdjointExtension (smMomContModel P).innerHam A :=
  Model.positive_extension _

theorem smMomCont_inner_flow (P : SmParams) :
    ∃ (T : UnboundedSelfAdjoint (L2d 43)) (U : ℝ → (L2d 43 →L[ℂ] L2d 43)),
      IsSelfAdjointExtension (smMomContModel P).innerHam T.op ∧ IsStoneFlow T U :=
  Model.inner_flow _

theorem smMomCont_outer_esa (P : SmParams) :
    EssentiallySelfAdjointOn _ (smMomContModel P).outerHam :=
  Model.outer_esa _

/-- Positive symmetric inner operator of `smMomContModel P`. -/
def smMomContPosSymOp (P : SmParams) : PosSymOp (L2dSpace 43).carrier where
  dom := polyGaussCore (d := 43)
  op := (smMomContModel P).innerHam
  sym := smMomCont_inner_symmetric P
  pos := smMomCont_inner_nonneg P

theorem smMomContPosSymOp_dense (P : SmParams) :
    Dense ((smMomContPosSymOp P).dom : Set (L2dSpace 43).carrier) := by
  simpa [smMomContPosSymOp] using polyGaussCore_dense (d := 43)

/-- Bundled Friedrichs extension of the inner direct-Fourier bosonic SM Hamiltonian. -/
def smMomContInnerFriedrichsUSA (P : SmParams) : UnboundedSelfAdjoint (L2d 43) :=
  friedrichsUSA (smMomContPosSymOp P) (smMomContPosSymOp_dense P)

/-- Bundled Friedrichs extension of the outer bosonic SM Hamiltonian `dΓ(h_B^cont)`. -/
def smMomContOuterFriedrichsUSA (P : SmParams) :
    UnboundedSelfAdjoint (hbosonicFock (L2dSpace 43)) :=
  hbosonicFriedrichsUSA (smMomContPosSymOp P) (smMomContPosSymOp_dense P)

/-- Inner Friedrichs Stone flow `e^{-it h_B,F}`. -/
def smMomContInnerStoneFlow (P : SmParams) (t : ℝ) : L2d 43 →L[ℂ] L2d 43 :=
  (smMomContInnerFriedrichsUSA P).stoneU t

/-- Outer Friedrichs Stone flow `e^{-it (dΓ(h_B))_F}`. -/
def smMomContOuterStoneFlow (P : SmParams) (t : ℝ) :
    hbosonicFock (L2dSpace 43) →L[ℂ] hbosonicFock (L2dSpace 43) :=
  (smMomContOuterFriedrichsUSA P).stoneU t

/-- **Unconditional Friedrichs conservation on the bosonic SM nested Fock space:**
`Γ(e^{-it h_B,F}) = e^{-it (dΓ(h_B))_F}`. -/
theorem smMomCont_outerStoneFlow_eq_gammaBosonic (P : SmParams) (t : ℝ) :
    smMomContOuterStoneFlow P t =
      gammaBosonicCompleteCLM (L2dSpace 43) (smMomContInnerStoneFlow P t)
        ((smMomContInnerFriedrichsUSA P).norm_stoneU_apply t) := by
  unfold smMomContOuterStoneFlow smMomContInnerStoneFlow
    smMomContOuterFriedrichsUSA smMomContInnerFriedrichsUSA
  exact (gammaBosonic_stoneU_eq_friedrichs_stoneU (smMomContPosSymOp P)
    (smMomContPosSymOp_dense P) t).symm

/-- Finite-window Hamiltonian for `smMomContModel P`. -/
def smMomContWindowHam (P : SmParams)
    (T : UnboundedSelfAdjoint (L2d 43))
    (hext : IsSelfAdjointExtension (smMomContModel P).innerHam T.op) (n : ℕ) :=
  Model.windowHam (M := smMomContModel P) (hd := by omega) (T := T) hext n

/-- Finite-window shifted resolvents and Stone flows converge to the direct-Fourier
bosonic SM inner extension. -/
theorem smMomCont_window_solve_convergence (P : SmParams)
    (T : UnboundedSelfAdjoint (L2d 43))
    (hext : IsSelfAdjointExtension (smMomContModel P).innerHam T.op) :
    (∀ (l : ℝ), l ≠ 0 → ∀ x : L2d 43,
      Tendsto (fun n => (smMomContWindowHam P T hext n).resCLM l x)
        atTop (𝓝 (T.resCLM l x))) ∧
    ∀ (x : L2d 43) (t : ℝ), 0 ≤ t →
      TendstoUniformlyOn (fun n s => (smMomContWindowHam P T hext n).stoneU s x)
        (fun s => T.stoneU s x) atTop (Set.Icc (-t) t) := by
  simpa only [smMomContWindowHam] using
    Model.window_solve_convergence (M := smMomContModel P) (hd := by omega) (T := T) hext

/-- Mehler–SIRK rational Krylov resolvent convergence for `smMomContModel P`. -/
theorem smMomCont_mehler_sirk (P : SmParams) (e : ℕ ≃ (Fin 43 →₀ ℕ))
    (z : ℕ → ℂ) (hz : ∀ j, (z j).im ≠ 0) :
    ∃ (D : Submodule ℂ (L2d 43)) (A : D →ₗ[ℂ] L2d 43) (R : ℕ → L2d 43 →L[ℂ] L2d 43),
      IsSelfAdjointExtension (smMomContModel P).innerHam A ∧
      (∀ j, HashimotoShiftInvert.IsShiftInvertC A (z j) (R j)) ∧
      (∀ j, ‖R j‖ ≤ |(z j).im|⁻¹) ∧
      (∀ m v n, HashimotoShiftInvert.sirkDen (R m) (fun i => z m - z i) n
        (HashimotoShiftInvert.rkVec R v n) = (R m ^ n) v) ∧
      (∀ j u, Tendsto (fun n => HermiteGalerkin.galerkinCompression (R j)
        (HermiteProductCore.coreBasis e) n u) atTop (𝓝 (R j u))) :=
  Model.mehler_sirk (smMomContModel P) e z hz

/-! ## 6. Unconditional Tier-2 bosonic inner & outer mass gap (`SM-DF5` bosonic half) -/

private lemma double_sum_bilinear_split {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u v : ι → Fin d) (w : ι → ι → ℝ) (b₀ c₀ : ι) :
    (∑ b : ι, ∑ c : ι, ((w b c : ℝ) : ℂ) • (X (u b) * X (v c))) =
      C ((w b₀ c₀ : ℝ) : ℂ) * X (u b₀) * X (v c₀) +
        (∑ c ∈ Finset.univ.erase c₀, ((w b₀ c : ℝ) : ℂ) • X (v c)) * X (u b₀) +
        (∑ b ∈ Finset.univ.erase b₀, ((w b c₀ : ℝ) : ℂ) • X (u b)) * X (v c₀) +
        ∑ b ∈ Finset.univ.erase b₀, ∑ c ∈ Finset.univ.erase c₀,
          ((w b c : ℝ) : ℂ) • (X (u b) * X (v c)) := by
  rw [← Finset.add_sum_erase (s := Finset.univ)
    (f := fun b => ∑ c : ι, ((w b c : ℝ) : ℂ) • (X (u b) * X (v c))) (Finset.mem_univ b₀)]
  rw [← Finset.add_sum_erase (s := Finset.univ)
    (f := fun c => ((w b₀ c : ℝ) : ℂ) • (X (u b₀) * X (v c))) (Finset.mem_univ c₀)]
  have hrow : (∑ b ∈ Finset.univ.erase b₀,
      ∑ c : ι, ((w b c : ℝ) : ℂ) • (X (u b) * X (v c) : MvPolynomial (Fin d) ℂ)) =
      (∑ b ∈ Finset.univ.erase b₀,
        ((w b c₀ : ℝ) : ℂ) • (X (u b) * X (v c₀) : MvPolynomial (Fin d) ℂ)) +
        ∑ b ∈ Finset.univ.erase b₀, ∑ c ∈ Finset.univ.erase c₀,
          ((w b c : ℝ) : ℂ) • (X (u b) * X (v c) : MvPolynomial (Fin d) ℂ) := by
    rw [← Finset.sum_add_distrib
      (f := fun b => ((w b c₀ : ℝ) : ℂ) • (X (u b) * X (v c₀) : MvPolynomial (Fin d) ℂ))
      (g := fun b => ∑ c ∈ Finset.univ.erase c₀,
        ((w b c : ℝ) : ℂ) • (X (u b) * X (v c) : MvPolynomial (Fin d) ℂ))]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← Finset.add_sum_erase (s := Finset.univ)
      (f := fun c => ((w b c : ℝ) : ℂ) • (X (u b) * X (v c) : MvPolynomial (Fin d) ℂ))
      (Finset.mem_univ c₀)]
  rw [hrow]
  simp only [Finset.sum_mul, smul_eq_C_mul]
  have h1 : (∑ c ∈ Finset.univ.erase c₀, C ((w b₀ c : ℝ) : ℂ) * X (v c) * X (u b₀)) =
      ∑ c ∈ Finset.univ.erase c₀, C ((w b₀ c : ℝ) : ℂ) * (X (u b₀) * X (v c)) :=
    Finset.sum_congr rfl fun c _ => by ring
  have h2 : (∑ b ∈ Finset.univ.erase b₀, C ((w b c₀ : ℝ) : ℂ) * X (u b) * X (v c₀)) =
      ∑ b ∈ Finset.univ.erase b₀, C ((w b c₀ : ℝ) : ℂ) * (X (u b) * X (v c₀)) :=
    Finset.sum_congr rfl fun b _ => by ring
  rw [h1, h2]
  ring

private lemma pderiv_sum_eq_zero {d : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → MvPolynomial (Fin d) ℂ) (k : Fin d)
    (hf : ∀ i ∈ s, pderiv k (f i) = 0) : pderiv k (∑ i ∈ s, f i) = 0 := by
  rw [map_sum]; exact Finset.sum_eq_zero hf

private lemma pderiv_smul_X_eq_zero {d : ℕ} (c : ℂ) {i k : Fin d} (hik : i ≠ k) :
    pderiv k (c • (X i : MvPolynomial (Fin d) ℂ)) = 0 := by
  simp [smul_eq_C_mul, Derivation.leibniz, pderiv_X_of_ne hik]

private lemma pderiv_smul_X_mul_X_eq_zero {d : ℕ} (c : ℂ) {i j k : Fin d}
    (hik : i ≠ k) (hjk : j ≠ k) :
    pderiv k (c • (X i * X j : MvPolynomial (Fin d) ℂ)) = 0 := by
  simp [smul_eq_C_mul, Derivation.leibniz, pderiv_X_of_ne hik, pderiv_X_of_ne hjk]

private lemma levi2_sum {d : ℕ} (F : Fin 3 → Fin 3 → MvPolynomial (Fin d) ℂ) :
    (∑ j : Fin 3, ∑ l : Fin 3, ((levi 2 j l : ℝ) : ℂ) • F j l) = F 0 1 - F 1 0 := by
  have h00 : ((levi 2 0 0 : ℝ) : ℂ) = 0 := by norm_num [levi]
  have h01 : ((levi 2 0 1 : ℝ) : ℂ) = 1 := by norm_num [levi]
  have h02 : ((levi 2 0 2 : ℝ) : ℂ) = 0 := by norm_num [levi]
  have h10 : ((levi 2 1 0 : ℝ) : ℂ) = -1 := by norm_num [levi]
  have h11 : ((levi 2 1 1 : ℝ) : ℂ) = 0 := by norm_num [levi]
  have h12 : ((levi 2 1 2 : ℝ) : ℂ) = 0 := by norm_num [levi]
  have h20 : ((levi 2 2 0 : ℝ) : ℂ) = 0 := by norm_num [levi]
  have h21 : ((levi 2 2 1 : ℝ) : ℂ) = 0 := by norm_num [levi]
  have h22 : ((levi 2 2 2 : ℝ) : ℂ) = 0 := by norm_num [levi]
  simp only [Fin.sum_univ_three, h00, h01, h02, h10, h11, h12, h20, h21, h22,
    zero_smul, one_smul, neg_smul, zero_add, add_zero, sub_eq_add_neg]

private lemma nonAbelianComm_bilinear_decomp {Nc : ℕ} [DecidableEq (Fin Nc)]
    (g : ℝ) (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ)
    (coord : Fin Nc → Fin 3 → Fin 43)
    (hcoord_eq : ∀ b c j l, coord b j = coord c l ↔ b = c ∧ j = l)
    (a b c : Fin Nc) :
    ∃ (β γ δ : MvPolynomial (Fin 43) ℂ),
      (((g / 2 : ℝ) : ℂ) • ∑ j : Fin 3, ∑ l : Fin 3, ((levi 2 j l : ℝ) : ℂ) •
        ∑ b' : Fin Nc, ∑ c' : Fin Nc, ((fabc a b' c' : ℝ) : ℂ) •
          (X (coord b' j) * X (coord c' l))) =
        C (((g / 2) * (fabc a b c - fabc a c b) : ℝ) : ℂ) *
          X (coord b 0) * X (coord c 1) +
          β * X (coord b 0) + γ * X (coord c 1) + δ ∧
      RealCoeff β ∧ RealCoeff γ ∧ RealCoeff δ ∧
      pderiv (coord b 0) β = 0 ∧ pderiv (coord c 1) β = 0 ∧
      pderiv (coord b 0) γ = 0 ∧ pderiv (coord c 1) γ = 0 ∧
      pderiv (coord b 0) δ = 0 ∧ pderiv (coord c 1) δ = 0 := by
  have h01 : ∀ x y, coord x 0 ≠ coord y 1 := fun x y h =>
    by have := ((hcoord_eq x y 0 1).mp h).2; simp at this
  let w : Fin Nc → Fin Nc → ℝ := fun b' c' => (g / 2) * (fabc a b' c' - fabc a c' b')
  let β : MvPolynomial (Fin 43) ℂ :=
    ∑ c' ∈ Finset.univ.erase c, ((w b c' : ℝ) : ℂ) • X (coord c' 1)
  let γ : MvPolynomial (Fin 43) ℂ :=
    ∑ b' ∈ Finset.univ.erase b, ((w b' c : ℝ) : ℂ) • X (coord b' 0)
  let δ : MvPolynomial (Fin 43) ℂ :=
    ∑ b' ∈ Finset.univ.erase b, ∑ c' ∈ Finset.univ.erase c,
      ((w b' c' : ℝ) : ℂ) • (X (coord b' 0) * X (coord c' 1))
  have hcomm :
      (((g / 2 : ℝ) : ℂ) • ∑ j : Fin 3, ∑ l : Fin 3, ((levi 2 j l : ℝ) : ℂ) •
        ∑ b' : Fin Nc, ∑ c' : Fin Nc, ((fabc a b' c' : ℝ) : ℂ) •
          (X (coord b' j) * X (coord c' l) : MvPolynomial (Fin 43) ℂ)) =
      ∑ b' : Fin Nc, ∑ c' : Fin Nc, ((w b' c' : ℝ) : ℂ) •
        (X (coord b' 0) * X (coord c' 1) : MvPolynomial (Fin 43) ℂ) := by
    rw [levi2_sum (fun j l => ∑ b₁ : Fin Nc, ∑ c₁ : Fin Nc,
      ((fabc a b₁ c₁ : ℝ) : ℂ) • (X (coord b₁ j) * X (coord c₁ l) : MvPolynomial (Fin 43) ℂ))]
    have hswap :
        (∑ x : Fin Nc, ∑ y : Fin Nc,
          ((fabc a x y : ℝ) : ℂ) •
            (X (coord x 1) * X (coord y 0) : MvPolynomial (Fin 43) ℂ)) =
        ∑ b' : Fin Nc, ∑ c' : Fin Nc,
          ((fabc a c' b' : ℝ) : ℂ) •
            (X (coord b' 0) * X (coord c' 1) : MvPolynomial (Fin 43) ℂ) := by
      rw [Finset.sum_comm (f := fun x y =>
        ((fabc a x y : ℝ) : ℂ) • (X (coord x 1) * X (coord y 0) : MvPolynomial (Fin 43) ℂ))]
      refine Finset.sum_congr rfl fun b' _ => Finset.sum_congr rfl fun c' _ => ?_
      rw [mul_comm (X (coord c' 1)) (X (coord b' 0))]
    rw [hswap, ← Finset.sum_sub_distrib, Finset.smul_sum]
    refine Finset.sum_congr rfl fun b' _ => ?_
    rw [← Finset.sum_sub_distrib, Finset.smul_sum]
    refine Finset.sum_congr rfl fun c' _ => ?_
    simp only [w, smul_eq_C_mul, Complex.ofReal_mul, Complex.ofReal_sub, map_mul, map_sub]
    ring
  refine ⟨β, γ, δ, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hcomm]
    exact double_sum_bilinear_split (fun b' => coord b' 0) (fun c' => coord c' 1) w b c
  · exact RealCoeff.sum fun _ _ => RealCoeff.smul (realCoeff_X _)
  · exact RealCoeff.sum fun _ _ => RealCoeff.smul (realCoeff_X _)
  · exact RealCoeff.sum fun _ _ => RealCoeff.sum fun _ _ =>
      RealCoeff.smul ((realCoeff_X _).mul (realCoeff_X _))
  · exact pderiv_sum_eq_zero _ _ _ fun c' _ =>
      pderiv_smul_X_eq_zero _ (h01 b c').symm
  · exact pderiv_sum_eq_zero _ _ _ fun c' hc' =>
      pderiv_smul_X_eq_zero _ fun h =>
        (Finset.mem_erase.mp hc').1 (((hcoord_eq c' c 1 1).mp h).1)
  · exact pderiv_sum_eq_zero _ _ _ fun b' hb' =>
      pderiv_smul_X_eq_zero _ fun h =>
        (Finset.mem_erase.mp hb').1 (((hcoord_eq b' b 0 0).mp h).1)
  · exact pderiv_sum_eq_zero _ _ _ fun b' _ =>
      pderiv_smul_X_eq_zero _ (h01 b' c)
  · exact pderiv_sum_eq_zero _ _ _ fun b' hb' =>
      pderiv_sum_eq_zero _ _ _ fun c' _ =>
        pderiv_smul_X_mul_X_eq_zero _
          (fun h => (Finset.mem_erase.mp hb').1 (((hcoord_eq b' b 0 0).mp h).1))
          (h01 b c').symm
  · exact pderiv_sum_eq_zero _ _ _ fun b' _ =>
      pderiv_sum_eq_zero _ _ _ fun c' hc' =>
        pderiv_smul_X_mul_X_eq_zero _
          (h01 b' c)
          (fun h => (Finset.mem_erase.mp hc').1 (((hcoord_eq c' c 1 1).mp h).1))

private noncomputable def smFactor (P : SmParams) :
    Fin 40 ⊕ Fin 94 → polyGaussCore (d := 43) →ₗ[ℂ] L2d 43 :=
  Sum.elim
    (fun m => polyGaussCore.subtype.comp ((coreRepPoly 43).op (momOp (smQCoord m))))
    (fun r => polyGaussCore.subtype.comp ((coreRepPoly 43).op (mulOp (smMomForm P r))))

set_option maxHeartbeats 800000 in
private theorem smInner_pair (P : SmParams) (x y : polyGaussCore (d := 43)) :
    inner ℂ (x : L2d 43) ((smMomContModel P).innerHam y) = (1 / 2 : ℂ) *
      ∑ i, inner ℂ (smFactor P i x) (smFactor P i y) := by
  rw [Model.innerHam, YangMillsNonAbelianEsa.weylPoly, weylOp_apply, inner_smul_right,
    inner_add_right, inner_sum, inner_sum]
  conv_rhs => arg 2; rw [Fintype.sum_sum_type]
  have hpi (m : Fin 40) := (coreRepPoly 43).symmetricOn_op
    (momOp_polySym (smQCoord m)) x ((coreRepPoly 43).op (momOp (smQCoord m)) y)
  have hf (r : Fin 94) := (coreRepPoly 43).symmetricOn_op
    (mulOp_polySym (realCoeff_smMomForm P r)) x ((coreRepPoly 43).op (mulOp (smMomForm P r)) y)
  simp only [LinearMap.comp_apply, Submodule.subtype_apply] at hpi hf
  simp only [smFactor, smMomContModel, Sum.elim_inl, Sum.elim_inr,
    LinearMap.comp_apply, Submodule.subtype_apply, hpi, hf,
    Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]

private lemma sum_three_le_univ_eq {α : Type*} [Fintype α]
    (f : α → ℝ) (hf : ∀ i, 0 ≤ f i) {a b c : α} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    {A₀ A₁ A₂ : ℝ} (h0 : f a = A₀) (h1 : f b = A₁) (h2 : f c = A₂) :
    A₀ + A₁ + A₂ ≤ ∑ i, f i := by
  classical
  subst h0 h1 h2
  have hle := Finset.sum_le_sum_of_subset_of_nonneg (s := ({a, b, c} : Finset α))
    (Finset.subset_univ _) (fun i _ _ => hf i) (f := f)
  rw [Finset.sum_insert (by simp [hab, hac]), Finset.sum_insert (by simp [hbc]),
    Finset.sum_singleton] at hle
  linarith [hle]

set_option maxHeartbeats 1500000 in
-- L2d 43 norm unification for smFactor and smMomForm
private lemma smMomCont_gluon_factor_norm (P : SmParams) (hgs : P.gs ≠ 0)
    {a b c : Fin 8} (hfabc : P.fabc a b c ≠ P.fabc a c b) (ψ : polyGaussCore (d := 43)) :
    2 * ymMomContGap P.gs P.fabc a b c * ‖(ψ : L2d 43)‖ ^ 2 ≤
      ∑ i, ‖smFactor P i ψ‖ ^ 2 := by
  obtain ⟨β, γ, δ, hdec, hβr, hγr, hδr, hβj, hβl, hγj, hγl, hδj, hδl⟩ :=
    nonAbelianComm_bilinear_decomp P.gs P.fabc smGCoord smGCoord_eq_iff a b c
  have h01 : smGCoord b 0 ≠ smGCoord c 1 := fun h =>
    by have := ((smGCoord_eq_iff b c 0 1).mp h).2; simp at this
  have hα : (P.gs / 2) * (P.fabc a b c - P.fabc a c b) ≠ 0 :=
    mul_ne_zero (div_ne_zero hgs (by norm_num)) (sub_ne_zero.mpr hfabc)
  have hbi := bilinear_slice_lower_bound (smGCoord b 0) (smGCoord c 1) h01
    hα hdec hβr hγr hδr hβj hβl hγj hγl hδj hδl ψ
  let m0 : Fin 40 := ⟨3 * b.val + 0, by omega⟩
  let m1 : Fin 40 := ⟨3 * c.val + 1, by omega⟩
  let i0 : Fin 40 ⊕ Fin 94 := Sum.inl m0
  let i1 : Fin 40 ⊕ Fin 94 := Sum.inl m1
  let i2 : Fin 40 ⊕ Fin 94 := Sum.inr (gCommIdx a 2)
  have hm01 : i0 ≠ i1 := by
    intro h; have := congrArg Fin.val (Sum.inl.inj h); dsimp [m0, m1] at this; omega
  have h02 : i0 ≠ i2 := by simp [i0, i2]
  have h12 : i1 ≠ i2 := by simp [i1, i2]
  have hf0 : smFactor P i0 ψ = coreP (smGCoord b 0) ψ := by
    change ((coreRepPoly 43).op (momOp (smQCoord m0)) ψ : L2d 43) = _
    have hc : smQCoord m0 = smGCoord b 0 := (smGCoord_eq_smQCoord b 0).symm
    rw [hc]; rfl
  have hf1 : smFactor P i1 ψ = coreP (smGCoord c 1) ψ := by
    change ((coreRepPoly 43).op (momOp (smQCoord m1)) ψ : L2d 43) = _
    have hc : smQCoord m1 = smGCoord c 1 := (smGCoord_eq_smQCoord c 1).symm
    rw [hc]; rfl
  have hf2 : smFactor P i2 ψ =
      ((coreRepPoly 43).op (mulOp (smGComm P a 2)) ψ : L2d 43) := by
    change ((coreRepPoly 43).op (mulOp (smMomForm P (gCommIdx a 2))) ψ : L2d 43) = _
    rw [smMomForm_gCommIdx]
  have hsub := sum_three_le_univ_eq (fun i => ‖smFactor P i ψ‖ ^ 2)
    (fun _ => sq_nonneg _) hm01 h02 h12
    (congrArg (fun v : L2d 43 => ‖v‖ ^ 2) hf0)
    (congrArg (fun v : L2d 43 => ‖v‖ ^ 2) hf1)
    (congrArg (fun v : L2d 43 => ‖v‖ ^ 2) hf2)
  dsimp only at hsub
  change _ ≤ (1 / 2 : ℝ) * (‖coreP (smGCoord b 0) ψ‖ ^ 2 + ‖coreP (smGCoord c 1) ψ‖ ^ 2 +
    ‖((coreRepPoly 43).op (mulOp (smGComm P a 2)) ψ : L2d 43)‖ ^ 2) at hbi
  change 2 * (((P.gs / 2) * (P.fabc a b c - P.fabc a c b)) ^ 2 / 32 : ℝ) ^ (1 / 3 : ℝ) *
    ‖(ψ : L2d 43)‖ ^ 2 ≤ _
  linarith [hbi, hsub]

set_option maxHeartbeats 1500000 in
-- L2d 43 norm unification for smFactor and smMomForm
private lemma smMomCont_weak_factor_norm (P : SmParams) (hgw : P.gw ≠ 0)
    {m b c : Fin 3} (heabc : P.eabc m b c ≠ P.eabc m c b) (ψ : polyGaussCore (d := 43)) :
    2 * ymMomContGap P.gw P.eabc m b c * ‖(ψ : L2d 43)‖ ^ 2 ≤
      ∑ i, ‖smFactor P i ψ‖ ^ 2 := by
  obtain ⟨β, γ, δ, hdec, hβr, hγr, hδr, hβj, hβl, hγj, hγl, hδj, hδl⟩ :=
    nonAbelianComm_bilinear_decomp P.gw P.eabc smWCoord smWCoord_eq_iff m b c
  have h01 : smWCoord b 0 ≠ smWCoord c 1 := fun h =>
    by have := ((smWCoord_eq_iff b c 0 1).mp h).2; simp at this
  have hα : (P.gw / 2) * (P.eabc m b c - P.eabc m c b) ≠ 0 :=
    mul_ne_zero (div_ne_zero hgw (by norm_num)) (sub_ne_zero.mpr heabc)
  have hbi := bilinear_slice_lower_bound (smWCoord b 0) (smWCoord c 1) h01
    hα hdec hβr hγr hδr hβj hβl hγj hγl hδj hδl ψ
  let m0 : Fin 40 := ⟨24 + 3 * b.val + 0, by omega⟩
  let m1 : Fin 40 := ⟨24 + 3 * c.val + 1, by omega⟩
  let i0 : Fin 40 ⊕ Fin 94 := Sum.inl m0
  let i1 : Fin 40 ⊕ Fin 94 := Sum.inl m1
  let i2 : Fin 40 ⊕ Fin 94 := Sum.inr (wCommIdx m 2)
  have hm01 : i0 ≠ i1 := by
    intro h; have := congrArg Fin.val (Sum.inl.inj h); dsimp [m0, m1] at this; omega
  have h02 : i0 ≠ i2 := by simp [i0, i2]
  have h12 : i1 ≠ i2 := by simp [i1, i2]
  have hf0 : smFactor P i0 ψ = coreP (smWCoord b 0) ψ := by
    change ((coreRepPoly 43).op (momOp (smQCoord m0)) ψ : L2d 43) = _
    have hc : smQCoord m0 = smWCoord b 0 := (smWCoord_eq_smQCoord b 0).symm
    rw [hc]; rfl
  have hf1 : smFactor P i1 ψ = coreP (smWCoord c 1) ψ := by
    change ((coreRepPoly 43).op (momOp (smQCoord m1)) ψ : L2d 43) = _
    have hc : smQCoord m1 = smWCoord c 1 := (smWCoord_eq_smQCoord c 1).symm
    rw [hc]; rfl
  have hf2 : smFactor P i2 ψ =
      ((coreRepPoly 43).op (mulOp (smWComm P m 2)) ψ : L2d 43) := by
    change ((coreRepPoly 43).op (mulOp (smMomForm P (wCommIdx m 2))) ψ : L2d 43) = _
    rw [smMomForm_wCommIdx]
  have hsub := sum_three_le_univ_eq (fun i => ‖smFactor P i ψ‖ ^ 2)
    (fun _ => sq_nonneg _) hm01 h02 h12
    (congrArg (fun v : L2d 43 => ‖v‖ ^ 2) hf0)
    (congrArg (fun v : L2d 43 => ‖v‖ ^ 2) hf1)
    (congrArg (fun v : L2d 43 => ‖v‖ ^ 2) hf2)
  dsimp only at hsub
  change _ ≤ (1 / 2 : ℝ) * (‖coreP (smWCoord b 0) ψ‖ ^ 2 + ‖coreP (smWCoord c 1) ψ‖ ^ 2 +
    ‖((coreRepPoly 43).op (mulOp (smWComm P m 2)) ψ : L2d 43)‖ ^ 2) at hbi
  change 2 * (((P.gw / 2) * (P.eabc m b c - P.eabc m c b)) ^ 2 / 32 : ℝ) ^ (1 / 3 : ℝ) *
    ‖(ψ : L2d 43)‖ ^ 2 ≤ _
  linarith [hbi, hsub]

private theorem inner_gap_of_factor_norm (P : SmParams) (μ : ℝ)
    (hfac : ∀ ψ : polyGaussCore (d := 43),
      2 * μ * ‖(ψ : L2d 43)‖ ^ 2 ≤ ∑ i, ‖smFactor P i ψ‖ ^ 2)
    (ψ : polyGaussCore (d := 43)) :
    μ * ‖(ψ : L2d 43)‖ ^ 2 ≤ quadForm (smMomContModel P).innerHam ψ := by
  change μ * ‖(ψ : L2d 43)‖ ^ 2 ≤
    (inner ℂ (ψ : L2d 43) ((smMomContModel P).innerHam ψ)).re
  rw [smInner_pair P ψ ψ, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
    Complex.re_ofReal_mul, Complex.re_sum]
  have hnorm : ∑ i, (inner ℂ (smFactor P i ψ) (smFactor P i ψ)).re =
      ∑ i, ‖smFactor P i ψ‖ ^ 2 :=
    Finset.sum_congr rfl fun i _ => inner_self_eq_norm_sq (𝕜 := ℂ) _
  rw [hnorm]
  linarith only [hfac ψ]

/-- **Unconditional Tier-2 bosonic inner gap from the gluon `SU(3)_C` non-abelian wall.** -/
theorem smMomCont_gluon_inner_gap (P : SmParams) (hgs : P.gs ≠ 0)
    {a b c : Fin 8} (hfabc : P.fabc a b c ≠ P.fabc a c b) (ψ : polyGaussCore (d := 43)) :
    ymMomContGap P.gs P.fabc a b c * ‖(ψ : L2d 43)‖ ^ 2 ≤
      quadForm (smMomContModel P).innerHam ψ :=
  inner_gap_of_factor_norm P _ (smMomCont_gluon_factor_norm P hgs hfabc) ψ

/-- **Unconditional Tier-2 bosonic inner gap from the weak `SU(2)_L` non-abelian wall.** -/
theorem smMomCont_weak_inner_gap (P : SmParams) (hgw : P.gw ≠ 0)
    {m b c : Fin 3} (heabc : P.eabc m b c ≠ P.eabc m c b) (ψ : polyGaussCore (d := 43)) :
    ymMomContGap P.gw P.eabc m b c * ‖(ψ : L2d 43)‖ ^ 2 ≤
      quadForm (smMomContModel P).innerHam ψ :=
  inner_gap_of_factor_norm P _ (smMomCont_weak_factor_norm P hgw heabc) ψ

private theorem floor_on_closure {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    {D : Submodule ℂ F} (T : D →ₗ[ℂ] F) (hd : Dense (D : Set F)) (hs : SymmetricOn D T)
    (m : ℝ) (hm : ∀ ψ : D, m * ‖(ψ : F)‖ ^ 2 ≤ (inner ℂ (ψ : F) (T ψ)).re)
    (x : clDom T) : m * ‖(x : F)‖ ^ 2 ≤ (inner ℂ (x : F) (clExt T hd hs x)).re := by
  let S : Set (F × F) := {p | m * ‖p.1‖ ^ 2 ≤ (inner ℂ p.1 p.2).re}
  have hclosed : IsClosed S := isClosed_le
    (continuous_const.mul (continuous_fst.norm.pow 2))
    (Complex.continuous_re.comp (continuous_fst.inner continuous_snd))
  have hsub : (opGraph T : Set _) ⊆ S := by rintro _ ⟨ψ, rfl⟩; exact hm ψ
  exact (closure_minimal hsub hclosed) (clFun_spec T x)

/-- **The Tier-2 bosonic floor passes to the closed Friedrichs operator domain.** -/
theorem smMomCont_bosonic_closure_floor (P : SmParams) (hgs : P.gs ≠ 0)
    {a b c : Fin 8} (hfabc : P.fabc a b c ≠ P.fabc a c b)
    (x : clDom (smMomContModel P).innerHam) :
    ymMomContGap P.gs P.fabc a b c * ‖(x : L2d 43)‖ ^ 2 ≤
      quadForm (clExt (smMomContModel P).innerHam polyGaussCore_dense
        (smMomContModel P).symmetric) x :=
  floor_on_closure (smMomContModel P).innerHam polyGaussCore_dense
    (smMomContModel P).symmetric (ymMomContGap P.gs P.fabc a b c)
    (smMomCont_gluon_inner_gap P hgs hfabc) x

/-- **Unconditional Tier-2 bosonic outer Fock gap above the empty outer vacuum `Ω_out`.** -/
theorem smMomCont_bosonic_outer_gap (P : SmParams) (hgs : P.gs ≠ 0)
    {a b c : Fin 8} (hfabc : P.fabc a b c ≠ P.fabc a c b)
    (x : hbosonicFockDom (L2dSpace 43) polyGaussCore)
    (hx0 : (x : hbosonicFock (L2dSpace 43)) 0 = 0) :
    ymMomContGap P.gs P.fabc a b c * ‖(x : hbosonicFock (L2dSpace 43))‖ ^ 2 ≤
      quadForm (smMomContModel P).outerHam x :=
  Model.outer_gap_of_sector_gap (smMomContModel P)
    (ymMomContGap_pos hgs hfabc).le
    (Model.sector_gap (smMomContModel P) (smMomCont_gluon_factor_norm P hgs hfabc)) x hx0

/-! ## 7. Classical unbroken-`U(1)_em` photon dispersion & IR gaplessness contrast -/

/-- The classical potential `½ Σ_{r=0}^{93} Φ_r²` of `smMomContModel P`. -/
def smMomPotential (P : SmParams) : MvPolynomial (Fin 43) ℂ :=
  ((1 / 2 : ℝ) : ℂ) • ∑ r : Fin 94, (smMomForm P r) ^ 2

/-- Real evaluation of a polynomial in `ℂ`. -/
def smEvalR (p : MvPolynomial (Fin 43) ℂ) (x : Fin 43 → ℝ) : ℂ :=
  MvPolynomial.eval (fun i => ((x i : ℝ) : ℂ)) p

/-- A transverse unbroken-electroweak plane-wave configuration:
`k = k₀ e₀`, `G = 0`, `W_2^2 = c_W`, `B_2 = c_B`, `φ = φ₀`. -/
def smPhotonPoint (k₀ cW cB : ℝ) (φ₀ : Fin 4 → ℝ) : Fin 43 → ℝ := fun idx =>
  if idx.val = 0 then k₀
  else if idx.val = 35 then cW
  else if idx.val = 38 then cB
  else if h : 39 ≤ idx.val then φ₀ ⟨idx.val - 39, by omega⟩
  else 0

@[simp] theorem smPhotonPoint_k (k₀ cW cB : ℝ) (φ₀ : Fin 4 → ℝ) (i : Fin 3) :
    smPhotonPoint k₀ cW cB φ₀ (smKCoord i) = if i = 0 then k₀ else 0 := by
  fin_cases i <;> simp [smPhotonPoint, smKCoord]

@[simp] theorem smPhotonPoint_g (k₀ cW cB : ℝ) (φ₀ : Fin 4 → ℝ) (a : Fin 8) (j : Fin 3) :
    smPhotonPoint k₀ cW cB φ₀ (smGCoord a j) = 0 := by
  have h0 : 3 + 3 * a.val + j.val ≠ 0 := by omega
  have h35 : 3 + 3 * a.val + j.val ≠ 35 := by omega
  have h38 : 3 + 3 * a.val + j.val ≠ 38 := by omega
  have h39 : ¬ (39 ≤ 3 + 3 * a.val + j.val) := by omega
  simp [smPhotonPoint, smGCoord, h35, h38, h39]

@[simp] theorem smPhotonPoint_w (k₀ cW cB : ℝ) (φ₀ : Fin 4 → ℝ) (m j : Fin 3) :
    smPhotonPoint k₀ cW cB φ₀ (smWCoord m j) = if m = 2 ∧ j = 2 then cW else 0 := by
  fin_cases m <;> fin_cases j <;> simp [smPhotonPoint, smWCoord]

@[simp] theorem smPhotonPoint_b (k₀ cW cB : ℝ) (φ₀ : Fin 4 → ℝ) (j : Fin 3) :
    smPhotonPoint k₀ cW cB φ₀ (smBCoord j) = if j = 2 then cB else 0 := by
  fin_cases j <;> simp [smPhotonPoint, smBCoord]

@[simp] theorem smPhotonPoint_phi (k₀ cW cB : ℝ) (φ₀ : Fin 4 → ℝ) (a : Fin 4) :
    smPhotonPoint k₀ cW cB φ₀ (smPhiCoord a) = φ₀ a := by
  have h0 : 39 + a.val ≠ 0 := by omega
  have h35 : 39 + a.val ≠ 35 := by omega
  have h38 : 39 + a.val ≠ 38 := by omega
  have h39 : 39 ≤ 39 + a.val := by omega
  simp only [smPhotonPoint, smPhiCoord, h0, h35, h38, h39, if_false, dite_true]
  congr 1; apply Fin.ext; dsimp; omega

private lemma smEvalR_form_photon (P : SmParams) (k₀ cW cB : ℝ) (φ₀ : Fin 4 → ℝ)
    (hvac : ∑ a : Fin 4, φ₀ a ^ 2 = P.vev ^ 2)
    (hunbroken : ∀ a : Fin 4,
      P.gw * cW * ∑ b : Fin 4, P.tgen 2 a b * φ₀ b +
      P.gy * cB * ∑ b : Fin 4, P.ygen a b * φ₀ b = 0)
    (r : Fin 94) :
    smEvalR (smMomForm P r) (smPhotonPoint k₀ cW cB φ₀) =
      if r.val = 55 then -((k₀ * cW : ℝ) : ℂ)
      else if r.val = 67 then -((k₀ * cB : ℝ) : ℂ)
      else if h : 69 ≤ r.val ∧ r.val < 81 ∧ (r.val - 69) % 3 = 0 then
        ((k₀ * φ₀ ⟨(r.val - 69) / 3, by omega⟩ : ℝ) : ℂ)
      else 0 := by
  unfold smMomForm
  by_cases h1 : r.val < 24
  · rw [dif_pos h1]
    have hnot55 : r.val ≠ 55 := by omega
    have hnot67 : r.val ≠ 67 := by omega
    have hnot69 : ¬ (69 ≤ r.val ∧ r.val < 81 ∧ (r.val - 69) % 3 = 0) := by omega
    simp only [hnot55, hnot67, hnot69, if_false, dite_false]
    simp [smGCross, smEvalR, map_sum, map_mul, smul_eq_C_mul]
  · rw [dif_neg h1]
    by_cases h2 : r.val < 48
    · rw [dif_pos h2]
      have hnot55 : r.val ≠ 55 := by omega
      have hnot67 : r.val ≠ 67 := by omega
      have hnot69 : ¬ (69 ≤ r.val ∧ r.val < 81 ∧ (r.val - 69) % 3 = 0) := by omega
      simp only [hnot55, hnot67, hnot69, if_false, dite_false]
      simp [smGComm, smEvalR, map_sum, map_mul, smul_eq_C_mul]
    · rw [dif_neg h2]
      by_cases h3 : r.val < 57
      · rw [dif_pos h3]
        have hnot67 : r.val ≠ 67 := by omega
        have hnot69 : ¬ (69 ≤ r.val ∧ r.val < 81 ∧ (r.val - 69) % 3 = 0) := by omega
        simp only [hnot67, hnot69, if_false, dite_false]
        set m : Fin 3 := ⟨(r.val - 48) / 3, by omega⟩
        set i : Fin 3 := ⟨(r.val - 48) % 3, by omega⟩
        have hr_eq : r.val = 55 ↔ m = 2 ∧ i = 1 := by
          constructor
          · intro hr; exact ⟨Fin.ext (by dsimp [m]; omega), Fin.ext (by dsimp [i]; omega)⟩
          · rintro ⟨hm, hi⟩
            have hm' := congrArg Fin.val hm; have hi' := congrArg Fin.val hi
            dsimp [m, i] at hm' hi'; omega
        rw [show (if r.val = 55 then -((k₀ * cW : ℝ) : ℂ) else 0) =
          (if m = 2 ∧ i = 1 then -((k₀ * cW : ℝ) : ℂ) else 0) by simp [hr_eq]]
        unfold smWCross smEvalR
        simp only [map_sum, map_mul, MvPolynomial.eval_X, smul_eq_C_mul, MvPolynomial.eval_C,
          smPhotonPoint_k, smPhotonPoint_w]
        have h1' :
            (∑ j : Fin 3, ∑ l : Fin 3, ((levi i j l : ℝ) : ℂ) *
              (((if j = 0 then k₀ else 0 : ℝ) : ℂ) *
               ((if m = 2 ∧ l = 2 then cW else 0 : ℝ) : ℂ))) =
            if m = 2 ∧ i = 1 then -((k₀ * cW : ℝ) : ℂ) else 0 := by
          generalize hm' : m = m'
          generalize hi' : i = i'
          fin_cases m' <;> fin_cases i' <;> simp [Fin.sum_univ_three, levi] <;> ring
        exact h1'
      · rw [dif_neg h3]
        by_cases h4 : r.val < 66
        · rw [dif_pos h4]
          have hnot55 : r.val ≠ 55 := by omega
          have hnot67 : r.val ≠ 67 := by omega
          have hnot69 : ¬ (69 ≤ r.val ∧ r.val < 81 ∧ (r.val - 69) % 3 = 0) := by omega
          simp only [hnot55, hnot67, hnot69, if_false, dite_false]
          unfold smWComm smEvalR
          simp only [map_sum, map_mul, MvPolynomial.eval_X, smul_eq_C_mul, MvPolynomial.eval_C,
            smPhotonPoint_w]
          simp [Fin.sum_univ_three, levi]
        · rw [dif_neg h4]
          by_cases h5 : r.val < 69
          · rw [dif_pos h5]
            have hnot55 : r.val ≠ 55 := by omega
            have hnot69 : ¬ (69 ≤ r.val ∧ r.val < 81 ∧ (r.val - 69) % 3 = 0) := by omega
            simp only [hnot55, hnot69, if_false, dite_false]
            set i : Fin 3 := ⟨r.val - 66, by omega⟩
            have hr_eq : r.val = 67 ↔ i = 1 := by
              constructor
              · intro hr; exact Fin.ext (by dsimp [i]; omega)
              · intro hi; have hi' := congrArg Fin.val hi; dsimp [i] at hi'; omega
            rw [show (if r.val = 67 then -((k₀ * cB : ℝ) : ℂ) else 0) =
              (if i = 1 then -((k₀ * cB : ℝ) : ℂ) else 0) by simp [hr_eq]]
            unfold smBCross smEvalR
            simp only [map_sum, map_mul, MvPolynomial.eval_X, smul_eq_C_mul, MvPolynomial.eval_C,
              smPhotonPoint_k, smPhotonPoint_b]
            have h1' :
                (∑ j : Fin 3, ∑ l : Fin 3, ((levi i j l : ℝ) : ℂ) *
                  (((if j = 0 then k₀ else 0 : ℝ) : ℂ) *
                   ((if l = 2 then cB else 0 : ℝ) : ℂ))) =
                if i = 1 then -((k₀ * cB : ℝ) : ℂ) else 0 := by
              generalize hi' : i = i'
              fin_cases i' <;> simp [Fin.sum_univ_three, levi] <;> ring
            exact h1'
          · rw [dif_neg h5]
            by_cases h6 : r.val < 81
            · rw [dif_pos h6]
              have hnot55 : r.val ≠ 55 := by omega
              have hnot67 : r.val ≠ 67 := by omega
              simp only [hnot55, hnot67, if_false]
              unfold smHiggsGrad smEvalR
              simp only [map_mul, MvPolynomial.eval_X, smPhotonPoint_k, smPhotonPoint_phi]
              have hi_eq : (⟨(r.val - 69) % 3, by omega⟩ : Fin 3) = 0 ↔ (r.val - 69) % 3 = 0 := by
                simp [Fin.ext_iff]
              by_cases hmod : (r.val - 69) % 3 = 0
              · have hcond : 69 ≤ r.val ∧ r.val < 81 ∧ (r.val - 69) % 3 = 0 := ⟨by omega, h6, hmod⟩
                rw [dif_pos hcond, if_pos (hi_eq.mpr hmod)]
                push_cast; rfl
              · have hcond : ¬ (69 ≤ r.val ∧ r.val < 81 ∧ (r.val - 69) % 3 = 0) := fun h => hmod h.2.2
                rw [dif_neg hcond, if_neg (mt hi_eq.mp hmod)]
                simp
            · rw [dif_neg h6]
              by_cases h7 : r.val < 93
              · rw [dif_pos h7]
                have hnot55 : r.val ≠ 55 := by omega
                have hnot67 : r.val ≠ 67 := by omega
                have hnot69 : ¬ (69 ≤ r.val ∧ r.val < 81 ∧ (r.val - 69) % 3 = 0) := by omega
                simp only [hnot55, hnot67, hnot69, if_false, dite_false]
                unfold smHiggsConn smEvalR
                set a : Fin 4 := ⟨(r.val - 81) / 3, by omega⟩
                set i : Fin 3 := ⟨(r.val - 81) % 3, by omega⟩
                simp only [map_add, map_sum, map_mul, MvPolynomial.eval_X, smul_eq_C_mul, MvPolynomial.eval_C,
                  smPhotonPoint_w, smPhotonPoint_b, smPhotonPoint_phi]
                by_cases hi2 : i = 2
                · rw [hi2]
                  simp only [Fin.sum_univ_three, Fin.isValue, and_self, false_and, ↓reduceIte,
                    Fin.reduceEq, Complex.ofReal_zero, zero_mul, mul_zero,
                    zero_add, add_zero, Finset.sum_const_zero]
                  have hcast :
                      ((P.gw : ℝ) : ℂ) * ∑ b : Fin 4, ((P.tgen 2 a b : ℝ) : ℂ) * (((cW : ℝ) : ℂ) * ((φ₀ b : ℝ) : ℂ)) +
                      ((P.gy : ℝ) : ℂ) * ∑ b : Fin 4, ((P.ygen a b : ℝ) : ℂ) * (((cB : ℝ) : ℂ) * ((φ₀ b : ℝ) : ℂ)) =
                      ((P.gw * cW * ∑ b : Fin 4, P.tgen 2 a b * φ₀ b +
                        P.gy * cB * ∑ b : Fin 4, P.ygen a b * φ₀ b : ℝ) : ℂ) := by
                    push_cast
                    simp only [Finset.mul_sum]
                    congr 1 <;> refine Finset.sum_congr rfl fun b _ => by ring
                  rw [hcast, hunbroken a, Complex.ofReal_zero]
                · simp [hi2]
              · rw [dif_neg h7]
                have hnot55 : r.val ≠ 55 := by omega
                have hnot67 : r.val ≠ 67 := by omega
                have hnot69 : ¬ (69 ≤ r.val ∧ r.val < 81 ∧ (r.val - 69) % 3 = 0) := by omega
                simp only [hnot55, hnot67, hnot69, if_false, dite_false]
                unfold smMomWall smEvalR
                simp only [smul_eq_C_mul, map_mul, map_sub, map_sum, MvPolynomial.eval_C, MvPolynomial.eval_X,
                  smPhotonPoint_phi]
                have hsq : ∑ a : Fin 4, ((φ₀ a : ℝ) : ℂ) * ((φ₀ a : ℝ) : ℂ) = ((P.vev ^ 2 : ℝ) : ℂ) := by
                  have : (∑ a : Fin 4, ((φ₀ a : ℝ) : ℂ) * ((φ₀ a : ℝ) : ℂ)) =
                      ((∑ a : Fin 4, φ₀ a ^ 2 : ℝ) : ℂ) := by push_cast; simp [sq]
                  rw [this, hvac]
                rw [hsq, sub_self, mul_zero]

/-- **Classical unbroken-`U(1)_em` transverse dispersion law:** along any neutral
electroweak direction `(c_W, c_B)` annihilating the Higgs vacuum `φ₀` (`‖φ₀‖² = v²`),
the classical potential vanishes quadratically in `k₀`: `V = ½ k₀² (c_W² + c_B² + v²)`. -/
theorem smMomCont_photon_dispersion (P : SmParams) (k₀ cW cB : ℝ) (φ₀ : Fin 4 → ℝ)
    (hvac : ∑ a : Fin 4, φ₀ a ^ 2 = P.vev ^ 2)
    (hunbroken : ∀ a : Fin 4,
      P.gw * cW * ∑ b : Fin 4, P.tgen 2 a b * φ₀ b +
      P.gy * cB * ∑ b : Fin 4, P.ygen a b * φ₀ b = 0) :
    smEvalR (smMomPotential P) (smPhotonPoint k₀ cW cB φ₀) =
      (((1 / 2 : ℝ) * k₀ ^ 2 * (cW ^ 2 + cB ^ 2 + P.vev ^ 2) : ℝ) : ℂ) := by
  unfold smMomPotential
  have hsum : smEvalR (((1 / 2 : ℝ) : ℂ) • ∑ r : Fin 94, (smMomForm P r) ^ 2)
        (smPhotonPoint k₀ cW cB φ₀) =
      ((1 / 2 : ℝ) : ℂ) * ∑ r : Fin 94,
        (smEvalR (smMomForm P r) (smPhotonPoint k₀ cW cB φ₀)) ^ 2 := by
    simp [smEvalR, smul_eq_C_mul, map_sum, map_pow]
  rw [hsum]
  have hterm : ∀ r : Fin 94,
      (smEvalR (smMomForm P r) (smPhotonPoint k₀ cW cB φ₀)) ^ 2 =
        if r.val = 55 then ((k₀ ^ 2 * cW ^ 2 : ℝ) : ℂ)
        else if r.val = 67 then ((k₀ ^ 2 * cB ^ 2 : ℝ) : ℂ)
        else if h : 69 ≤ r.val ∧ r.val < 81 ∧ (r.val - 69) % 3 = 0 then
          ((k₀ ^ 2 * φ₀ ⟨(r.val - 69) / 3, by omega⟩ ^ 2 : ℝ) : ℂ)
        else 0 := by
    intro r
    rw [smEvalR_form_photon P k₀ cW cB φ₀ hvac hunbroken r]
    split_ifs <;> push_cast <;> ring
  rw [Finset.sum_congr rfl fun r _ => hterm r]
  have hval : ∑ r : Fin 94,
      (if r.val = 55 then ((k₀ ^ 2 * cW ^ 2 : ℝ) : ℂ)
       else if r.val = 67 then ((k₀ ^ 2 * cB ^ 2 : ℝ) : ℂ)
       else if h : 69 ≤ r.val ∧ r.val < 81 ∧ (r.val - 69) % 3 = 0 then
         ((k₀ ^ 2 * φ₀ ⟨(r.val - 69) / 3, by omega⟩ ^ 2 : ℝ) : ℂ)
       else 0) =
      ((k₀ ^ 2 * (cW ^ 2 + cB ^ 2 + ∑ a : Fin 4, φ₀ a ^ 2) : ℝ) : ℂ) := by
    let S : Finset (Fin 94) :=
      {⟨55, by omega⟩, ⟨67, by omega⟩, ⟨69, by omega⟩, ⟨72, by omega⟩,
       ⟨75, by omega⟩, ⟨78, by omega⟩}
    have hzero : ∀ r : Fin 94, r ∉ S →
        (if r.val = 55 then ((k₀ ^ 2 * cW ^ 2 : ℝ) : ℂ)
         else if r.val = 67 then ((k₀ ^ 2 * cB ^ 2 : ℝ) : ℂ)
         else if h : 69 ≤ r.val ∧ r.val < 81 ∧ (r.val - 69) % 3 = 0 then
           ((k₀ ^ 2 * φ₀ ⟨(r.val - 69) / 3, by omega⟩ ^ 2 : ℝ) : ℂ)
         else 0) = 0 := by
      intro r hr
      simp only [S, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, not_or] at hr
      have h55 : r.val ≠ 55 := hr.1
      have h67 : r.val ≠ 67 := hr.2.1
      have hnot : ¬ (69 ≤ r.val ∧ r.val < 81 ∧ (r.val - 69) % 3 = 0) := by omega
      simp [h55, h67, hnot]
    rw [← Finset.sum_subset (Finset.subset_univ S) (fun r _ hr => hzero r hr)]
    dsimp only [S]
    rw [Finset.sum_insert (by simp [Fin.ext_iff]),
        Finset.sum_insert (by simp [Fin.ext_iff]),
        Finset.sum_insert (by simp [Fin.ext_iff]),
        Finset.sum_insert (by simp [Fin.ext_iff]),
        Finset.sum_insert (by simp [Fin.ext_iff]),
        Finset.sum_singleton]
    simp only [Fin.sum_univ_four]
    push_cast
    norm_num
    ring
  rw [hval, hvac]
  push_cast
  ring

/-- **Continuous IR gaplessness of the unbroken-`U(1)_em` photon branch:** for every `ε > 0`,
there exists a positive momentum scale `k₀ > 0` where the classical unbroken-electroweak
potential falls strictly below `ε`. -/
theorem smMomCont_photon_ir_no_gap (P : SmParams) (cW cB : ℝ) (φ₀ : Fin 4 → ℝ)
    (hvac : ∑ a : Fin 4, φ₀ a ^ 2 = P.vev ^ 2)
    (hunbroken : ∀ a : Fin 4,
      P.gw * cW * ∑ b : Fin 4, P.tgen 2 a b * φ₀ b +
      P.gy * cB * ∑ b : Fin 4, P.ygen a b * φ₀ b = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ k₀ : ℝ, 0 < k₀ ∧
      (smEvalR (smMomPotential P) (smPhotonPoint k₀ cW cB φ₀)).re < ε := by
  let A : ℝ := (1 / 2 : ℝ) * (cW ^ 2 + cB ^ 2 + P.vev ^ 2) + 1
  have hA : 0 < A := by positivity
  refine ⟨Real.sqrt (ε / A), Real.sqrt_pos.mpr (div_pos hε hA), ?_⟩
  rw [smMomCont_photon_dispersion P _ cW cB φ₀ hvac hunbroken, Complex.ofReal_re]
  have hsq : Real.sqrt (ε / A) ^ 2 = ε / A := Real.sq_sqrt (div_nonneg hε.le hA.le)
  have hlt : (1 / 2 : ℝ) * (cW ^ 2 + cB ^ 2 + P.vev ^ 2) < A := by dsimp [A]; linarith
  calc (1 / 2 : ℝ) * Real.sqrt (ε / A) ^ 2 * (cW ^ 2 + cB ^ 2 + P.vev ^ 2)
      = (ε / A) * ((1 / 2 : ℝ) * (cW ^ 2 + cB ^ 2 + P.vev ^ 2)) := by rw [hsq]; ring
    _ < (ε / A) * A := mul_lt_mul_of_pos_left hlt (div_pos hε hA)
    _ = ε := div_mul_cancel₀ ε hA.ne'

end

end BookProof.SmMomCont
