import BookProof.Phi4.ChapterScalarSirkIntegration
import BookProof.ChapterShiftedHermiteCore

/-!
# First-order `k`-regularity of the continuous-momentum scalar model

This module records the elementary algebraic identities behind the `G-X2-1`
propagation route of `PHI4_IMPROVEMENT_PLAN.md` §7.4.

The scalar Hamiltonian contains no `∂_k`, and the commutator with a momentum
derivative is multiplication by `−kᵢ φ²`.  Iterating therefore stays triangular
in the number of `k`-derivatives.  The identities below are proved on the
polynomial core as identities in `MvPolynomial (Fin 4) ℂ`.
-/

namespace BookProof.Phi4

open MvPolynomial
open BookProof.YangMillsHermite

noncomputable section

/-- The polynomial form of the momentum derivative: `derOp j p` is `∂_{x_j}` of
`pgFun p`. -/
lemma derOp_apply_eq (j : Fin 4) (q : MvPolynomial (Fin 4) ℂ) :
    derOp j q = pderiv j q - ((1 / 2 : ℝ) : ℂ) • (X j * q) := rfl

/-- Commuting `∂_{k_i}` across a squared multiplication form.  The only remainder
is `(∂_{k_i}(g²)) q`. -/
lemma derOp_sq_mul_sub (j : Fin 4) (g q : MvPolynomial (Fin 4) ℂ) :
    derOp j (g * (g * q)) - g * (g * derOp j q) = (pderiv j (g * g)) * q := by
  simp only [derOp_apply_eq, pderiv_mul, smul_eq_C_mul]
  ring

/-- `∂_{k_i}` commutes with `pderiv 0` in the momentum coordinates `Fin 3`.
The momentum operator of the scalar model acts only in coordinate `0`. -/
lemma pderiv_succ_comm_pderiv_zero (i : Fin 3) (q : MvPolynomial (Fin 4) ℂ) :
    pderiv (i.succ : Fin 4) (pderiv (0 : Fin 4) q) =
      pderiv (0 : Fin 4) (pderiv (i.succ : Fin 4) q) := by
  induction q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p j hp =>
      by_cases hj0 : j = (0 : Fin 4)
      · subst hj0
        simp only [Derivation.leibniz, smul_eq_mul, pderiv_X_self, map_add, map_mul, hp]
        have hne : (i.succ : Fin 4) ≠ 0 := Fin.succ_ne_zero i
        simp [MvPolynomial.pderiv_X_of_ne hne]
        ring
      · by_cases hjs : j = (i.succ : Fin 4)
        · subst hjs
          simp only [Derivation.leibniz, smul_eq_mul, pderiv_X_self, map_add, map_mul, hp]
          have hne : (i.succ : Fin 4) ≠ 0 := Fin.succ_ne_zero i
          simp [MvPolynomial.pderiv_X_of_ne hne.symm]
          ring
        · simp only [Derivation.leibniz, smul_eq_mul, pderiv_X_of_ne hj0,
            pderiv_X_of_ne hjs, map_add, hp]
          simp

/-- The momentum operator `momOp 0` commutes with `∂_{k_i}` on the core. -/
lemma derOp_succ_comm_momOp_zero (i : Fin 3) (q : MvPolynomial (Fin 4) ℂ) :
    derOp (i.succ : Fin 4) (momOp (0 : Fin 4) q) =
      momOp (0 : Fin 4) (derOp (i.succ : Fin 4) q) := by
  rw [derOp_apply, derOp_apply, momOp_apply, momOp_apply]
  simp only [smul_eq_C_mul, map_sub, map_mul, pderiv_C_mul,
    pderiv_succ_comm_pderiv_zero]
  simp [MvPolynomial.pderiv_X_of_ne (Fin.succ_ne_zero i)]
  ring

/-- `∂_{k_i}` commutes with the kinetic term `momOp 0 (momOp 0 ·)`. -/
lemma derOp_succ_comm_momOp_zero_sq (i : Fin 3) (q : MvPolynomial (Fin 4) ℂ) :
    derOp (i.succ : Fin 4) (momOp (0 : Fin 4) (momOp (0 : Fin 4) q)) =
      momOp (0 : Fin 4) (momOp (0 : Fin 4) (derOp (i.succ : Fin 4) q)) := by
  rw [derOp_succ_comm_momOp_zero, derOp_succ_comm_momOp_zero]

/-- Vanishing of `∂_{k_i}` on all scalar potential forms except the `i`-th. -/
lemma pderiv_succ_form_eq_zero (p : Parameters) (i : Fin 3) (j : Fin 4)
    (hji : j ≠ (i.succ : Fin 4)) :
    pderiv (i.succ : Fin 4) ((momContModel p).form j) = 0 := by
  fin_cases j
  · change pderiv (i.succ : Fin 4)
      (wall 0 (Real.sqrt (p.coupling / 2)) (p.vev ^ 2)) = 0
    simp [wall]
  · by_cases h : (0 : Fin 3) = i
    · subst h
      exact absurd rfl hji
    · change pderiv (i.succ : Fin 4) ((X (1 : Fin 4)) * X 0) = 0
      have hne1 : (1 : Fin 4) ≠ (i.succ : Fin 4) := by
        intro h1
        exact h (Fin.succ_injective _ (by simpa using h1.symm)).symm
      simp [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X_of_ne, hne1, hji]
  · by_cases h : (1 : Fin 3) = i
    · subst h
      exact absurd rfl hji
    · change pderiv (i.succ : Fin 4) ((X (2 : Fin 4)) * X 0) = 0
      have hne2 : (2 : Fin 4) ≠ (i.succ : Fin 4) := by
        intro h1
        exact h (Fin.succ_injective _ (by simpa using h1.symm)).symm
      simp [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X_of_ne, hne2, hji]
  · by_cases h : (2 : Fin 3) = i
    · subst h
      exact absurd rfl hji
    · change pderiv (i.succ : Fin 4) ((X (3 : Fin 4)) * X 0) = 0
      have hne3 : (3 : Fin 4) ≠ (i.succ : Fin 4) := by
        intro h1
        exact h (Fin.succ_injective _ (by simpa using h1.symm)).symm
      simp [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X_of_ne, hne3, hji]

/-- The `i`-th scalar form and its squared partial derivative. -/
lemma pderiv_succ_form_self (p : Parameters) (i : Fin 3) :
    pderiv (i.succ : Fin 4) ((momContModel p).form i.succ) = X 0 := by
  change pderiv (i.succ : Fin 4) (X (i.succ : Fin 4) * X 0) = X 0
  rw [Derivation.leibniz]
  simp [MvPolynomial.pderiv_X_self, MvPolynomial.pderiv_X_of_ne
    (Fin.succ_ne_zero i : (i.succ : Fin 4) ≠ 0)]

lemma pderiv_succ_sq_form_self (p : Parameters) (i : Fin 3) :
    pderiv (i.succ : Fin 4) ((momContModel p).form i.succ *
        (momContModel p).form i.succ) =
      2 * (X (i.succ : Fin 4) * X 0 ^ 2) := by
  change pderiv (i.succ : Fin 4)
    ((X (i.succ : Fin 4) * X 0) * (X (i.succ : Fin 4) * X 0)) =
      2 * (X (i.succ : Fin 4) * X 0 ^ 2)
  simp only [pderiv_mul, MvPolynomial.pderiv_X_self,
    MvPolynomial.pderiv_X_of_ne (Fin.succ_ne_zero i).symm, mul_one, one_mul,
    zero_mul, add_zero]
  ring

/-- **The order-one `k`-commutator.**  On the polynomial core,
`[H, ∂_{k_i}] = −k_i φ²`.  Iterating stays triangular because the right-hand side
contains no `∂_k`. -/
lemma phi4PolyHam_derOp_succ_comm (p : Parameters) (i : Fin 3)
    (q : MvPolynomial (Fin 4) ℂ) :
    phi4PolyHam p (derOp (i.succ : Fin 4) q) -
        derOp (i.succ : Fin 4) (phi4PolyHam p q) =
      - (mulOp ((X (i.succ : Fin 4) : MvPolynomial (Fin 4) ℂ) * X 0 ^ 2) q) := by
  rw [phi4PolyHam_apply, phi4PolyHam_apply]
  simp only [map_smul, map_add, map_sub, LinearMap.sub_apply, LinearMap.smul_apply]
  rw [← smul_sub]
  have hK :
      (∑ l : Fin 1, momOp ((momContModel p).momentum l)
        (momOp ((momContModel p).momentum l) (derOp (i.succ : Fin 4) q))) =
      derOp (i.succ : Fin 4) (∑ l : Fin 1, momOp ((momContModel p).momentum l)
        (momOp ((momContModel p).momentum l) q)) := by
    simp only [Fin.sum_univ_one, momContModel]
    rw [derOp_succ_comm_momOp_zero_sq]
  have hV :
      (∑ j : Fin 4, (momContModel p).form j *
          ((momContModel p).form j * derOp (i.succ : Fin 4) q)) -
        derOp (i.succ : Fin 4) (∑ j : Fin 4, (momContModel p).form j *
          ((momContModel p).form j * q)) =
        - 2 * (X (i.succ : Fin 4) * X 0 ^ 2 * q) := by
    rw [map_sum, ← Finset.sum_sub_distrib]
    have hterm : ∀ j : Fin 4,
        (momContModel p).form j *
            ((momContModel p).form j * derOp (i.succ : Fin 4) q) -
          derOp (i.succ : Fin 4) ((momContModel p).form j *
            ((momContModel p).form j * q)) =
        if j = (i.succ : Fin 4) then
          - (pderiv (i.succ : Fin 4) ((momContModel p).form i.succ *
            (momContModel p).form i.succ)) * q
        else 0 := by
      intro j
      by_cases hj : j = (i.succ : Fin 4)
      · subst hj
        rw [if_pos rfl]
        have h1 := derOp_sq_mul_sub (i.succ : Fin 4) ((momContModel p).form i.succ) q
        have h2 : (momContModel p).form i.succ *
              ((momContModel p).form i.succ * derOp (i.succ : Fin 4) q) -
              derOp (i.succ : Fin 4) ((momContModel p).form i.succ *
                ((momContModel p).form i.succ * q)) =
            - (derOp (i.succ : Fin 4) ((momContModel p).form i.succ *
                ((momContModel p).form i.succ * q)) -
              (momContModel p).form i.succ *
                ((momContModel p).form i.succ * derOp (i.succ : Fin 4) q)) := by
          abel
        rw [h2, h1]
        ring
      · rw [if_neg hj]
        have hform : pderiv (i.succ : Fin 4) ((momContModel p).form j) = 0 :=
          pderiv_succ_form_eq_zero p i j hj
        have hderiv_eq : derOp (i.succ : Fin 4) ((momContModel p).form j *
            ((momContModel p).form j * q)) =
            (momContModel p).form j *
              ((momContModel p).form j * derOp (i.succ : Fin 4) q) := by
          rw [derOp_apply, derOp_apply]
          simp only [smul_eq_C_mul, map_mul, pderiv_mul, hform, zero_mul, zero_add]
          ring
        rw [← hderiv_eq]
        ring
    rw [Finset.sum_congr rfl fun j _ => hterm j]
    rw [Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte]
    rw [pderiv_succ_sq_form_self p i]
    ring
  rw [hK]
  have hcancel :
      derOp (i.succ : Fin 4) (∑ l : Fin 1, momOp ((momContModel p).momentum l)
          (momOp ((momContModel p).momentum l) q)) +
        (∑ j : Fin 4, (momContModel p).form j *
          ((momContModel p).form j * derOp (i.succ : Fin 4) q)) -
      (derOp (i.succ : Fin 4) (∑ l : Fin 1, momOp ((momContModel p).momentum l)
          (momOp ((momContModel p).momentum l) q)) +
        derOp (i.succ : Fin 4) (∑ j : Fin 4, (momContModel p).form j *
          ((momContModel p).form j * q))) =
      (∑ j : Fin 4, (momContModel p).form j *
          ((momContModel p).form j * derOp (i.succ : Fin 4) q)) -
        derOp (i.succ : Fin 4) (∑ j : Fin 4, (momContModel p).form j *
          ((momContModel p).form j * q)) := by
    abel
  rw [hcancel, hV]
  simp only [smul_eq_C_mul, mulOp_apply]
  have hhalf : (C ((1 / 2 : ℝ) : ℂ) : MvPolynomial (Fin 4) ℂ) * 2 = 1 := by
    rw [← map_ofNat C 2, ← map_mul]
    norm_num
  calc
    C ((1 / 2 : ℝ) : ℂ) * (-2 * (X (i.succ : Fin 4) * X 0 ^ 2 * q))
        = (C ((1 / 2 : ℝ) : ℂ) * 2) *
            (-(X (i.succ : Fin 4) * X 0 ^ 2 * q)) := by ring
    _ = -(X (i.succ : Fin 4) * X 0 ^ 2 * q) := by rw [hhalf]; ring

/-! ## Momentum translation conjugation on the polynomial core -/

/-- The coordinate substitution `X₀ ↦ X₀`, `Xᵢ₊₁ ↦ Xᵢ₊₁ + aᵢ` implementing a
momentum translation `k ↦ k + a`. -/
def shiftKMap (a : Fin 3 → ℝ) (j : Fin 4) : MvPolynomial (Fin 4) ℂ :=
  Fin.cases (X 0) (fun i : Fin 3 => X i.succ + C ((a i : ℝ) : ℂ)) j

/-- The momentum-translation algebra homomorphism on the polynomial core. -/
def shiftK (a : Fin 3 → ℝ) :
    MvPolynomial (Fin 4) ℂ →ₐ[ℂ] MvPolynomial (Fin 4) ℂ :=
  MvPolynomial.aeval (shiftKMap a)

@[simp] lemma shiftK_C (a : Fin 3 → ℝ) (c : ℂ) : shiftK a (C c) = C c := by
  simp [shiftK]

lemma shiftK_X (a : Fin 3 → ℝ) (j : Fin 4) : shiftK a (X j) = shiftKMap a j := by
  simp [shiftK]

@[simp] lemma shiftK_X_zero (a : Fin 3 → ℝ) : shiftK a (X 0) = X 0 := by
  simp [shiftK_X, shiftKMap]

@[simp] lemma shiftK_X_succ (a : Fin 3 → ℝ) (i : Fin 3) :
    shiftK a (X (i.succ : Fin 4)) = X (i.succ : Fin 4) + C ((a i : ℝ) : ℂ) := by
  simp [shiftK_X, shiftKMap]

lemma shiftK_comp (a b : Fin 3 → ℝ) (q : MvPolynomial (Fin 4) ℂ) :
    shiftK a (shiftK b q) = shiftK (a + b) q := by
  induction q using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p j hp =>
      simp only [map_mul, hp]
      congr 1
      cases j using Fin.cases with
      | zero => simp [shiftK_X_zero]
      | succ i =>
          rw [shiftK_X_succ, shiftK_X_succ]
          rw [map_add, shiftK_X_succ, shiftK_C]
          simp only [Pi.add_apply]
          push_cast
          rw [map_add C]
          ring

lemma shiftK_zero (q : MvPolynomial (Fin 4) ℂ) :
    shiftK (0 : Fin 3 → ℝ) q = q := by
  induction q using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p j hp =>
      rw [map_mul, hp]
      cases j using Fin.cases with
      | zero => simp [shiftK_X_zero]
      | succ i => simp [shiftK_X_succ]

lemma shiftK_neg_left (a : Fin 3 → ℝ) (q : MvPolynomial (Fin 4) ℂ) :
    shiftK (-a) (shiftK a q) = q := by
  rw [shiftK_comp, neg_add_cancel, shiftK_zero]

lemma shiftK_neg_right (a : Fin 3 → ℝ) (q : MvPolynomial (Fin 4) ℂ) :
    shiftK a (shiftK (-a) q) = q := by
  rw [shiftK_comp, add_neg_cancel, shiftK_zero]

lemma shiftK_pderiv_zero (a : Fin 3 → ℝ) (q : MvPolynomial (Fin 4) ℂ) :
    shiftK a (pderiv (0 : Fin 4) q) = pderiv (0 : Fin 4) (shiftK a q) := by
  induction q using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p j hp =>
      by_cases hj : j = (0 : Fin 4)
      · subst hj
        rw [Derivation.leibniz]
        simp only [smul_eq_mul, MvPolynomial.pderiv_X_self, mul_one, map_add, map_mul,
          shiftK_X_zero, hp]
        rw [Derivation.leibniz]
        simp [smul_eq_mul]
      · conv_lhs => rw [Derivation.leibniz]
        simp only [smul_eq_mul, MvPolynomial.pderiv_X, Pi.single_eq_of_ne hj, mul_zero,
          add_zero, map_zero, map_add, map_mul, hp]
        rw [Derivation.leibniz]
        have hX : pderiv (0 : Fin 4) (shiftK a (X j)) = 0 := by
          cases j using Fin.cases with
          | zero => exact absurd rfl hj
          | succ i => simp [shiftK_X_succ]
        simp only [smul_eq_mul, hX, mul_zero, zero_add]

lemma shiftK_derOp_zero (a : Fin 3 → ℝ) (q : MvPolynomial (Fin 4) ℂ) :
    shiftK a (derOp (0 : Fin 4) q) = derOp (0 : Fin 4) (shiftK a q) := by
  rw [derOp_apply, derOp_apply]
  simp only [map_sub, map_smul, map_mul, shiftK_pderiv_zero, shiftK_X_zero]

lemma shiftK_momOp_zero (a : Fin 3 → ℝ) (q : MvPolynomial (Fin 4) ℂ) :
    shiftK a (momOp (0 : Fin 4) q) = momOp (0 : Fin 4) (shiftK a q) := by
  rw [momOp_apply, momOp_apply]
  simp only [map_sub, map_smul, map_mul, shiftK_pderiv_zero, shiftK_X_zero]

lemma shiftK_form_zero (p : Parameters) (a : Fin 3 → ℝ) :
    shiftK a ((momContModel p).form 0) = (momContModel p).form 0 := by
  change shiftK a (wall 0 (Real.sqrt (p.coupling / 2)) (p.vev ^ 2)) =
    wall 0 (Real.sqrt (p.coupling / 2)) (p.vev ^ 2)
  simp [wall]

lemma shiftK_form_succ (p : Parameters) (a : Fin 3 → ℝ) (i : Fin 3) :
    shiftK a ((momContModel p).form i.succ) =
      (momContModel p).form i.succ + C ((a i : ℝ) : ℂ) * X 0 := by
  change shiftK a (X (i.succ : Fin 4) * X 0) =
    X (i.succ : Fin 4) * X 0 + C ((a i : ℝ) : ℂ) * X 0
  simp [shiftK_X_succ, shiftK_X_zero]
  ring

/-- The scalar shift `(a·k + ½|a|²) φ²` produced by a momentum translation. -/
noncomputable def shiftExtra (a : Fin 3 → ℝ) : MvPolynomial (Fin 4) ℂ :=
  (∑ i : Fin 3, C ((a i : ℝ) : ℂ) * X (i.succ : Fin 4)) * X 0 ^ 2 +
    C ((1 / 2 : ℝ) : ℂ) *
      (∑ i : Fin 3, C ((a i : ℝ) : ℂ) ^ 2) * X 0 ^ 2

lemma shiftK_form_sq_succ (p : Parameters) (a : Fin 3 → ℝ) (i : Fin 3)
    (q : MvPolynomial (Fin 4) ℂ) :
    shiftK a ((momContModel p).form i.succ) *
        (shiftK a ((momContModel p).form i.succ) * shiftK a q) =
      (momContModel p).form i.succ *
          ((momContModel p).form i.succ * shiftK a q) +
        (2 * C ((a i : ℝ) : ℂ) * X (i.succ : Fin 4) * X 0 ^ 2 +
          C ((a i : ℝ) : ℂ) ^ 2 * X 0 ^ 2) * shiftK a q := by
  have hfi : (momContModel p).form i.succ = X (i.succ : Fin 4) * X 0 := rfl
  rw [shiftK_form_succ]
  simp only [hfi]
  ring

/-- **Momentum-translation conjugation identity on the polynomial core.**
Substituting `k ↦ k + a` shifts the Hamiltonian by the scalar quadratic
`(a·k + ½|a|²) φ²`. -/
lemma shiftK_phi4PolyHam (p : Parameters) (a : Fin 3 → ℝ)
    (q : MvPolynomial (Fin 4) ℂ) :
    shiftK a (phi4PolyHam p q) =
      phi4PolyHam p (shiftK a q) + shiftExtra a * shiftK a q := by
  rw [phi4PolyHam_apply, phi4PolyHam_apply]
  simp only [Fin.sum_univ_one]
  have hmom0 : (momContModel p).momentum 0 = (0 : Fin 4) := rfl
  rw [hmom0]
  simp only [map_smul, map_add, map_sum, map_mul]
  rw [shiftK_momOp_zero, shiftK_momOp_zero]
  have hsum :
      (∑ j : Fin 4, shiftK a ((momContModel p).form j) *
          (shiftK a ((momContModel p).form j) * shiftK a q)) =
        (∑ j : Fin 4, (momContModel p).form j *
          ((momContModel p).form j * shiftK a q)) +
        (2 * (∑ i : Fin 3, C ((a i : ℝ) : ℂ) * X (i.succ : Fin 4)) +
          ∑ i : Fin 3, C ((a i : ℝ) : ℂ) ^ 2) * X 0 ^ 2 * shiftK a q := by
    have hlhs :
        (∑ j : Fin 4, shiftK a ((momContModel p).form j) *
          (shiftK a ((momContModel p).form j) * shiftK a q)) =
          shiftK a ((momContModel p).form 0) *
            (shiftK a ((momContModel p).form 0) * shiftK a q) +
            ∑ i : Fin 3, shiftK a ((momContModel p).form i.succ) *
              (shiftK a ((momContModel p).form i.succ) * shiftK a q) := by
      rw [Fin.sum_univ_succ]
    have hrhs :
        (∑ j : Fin 4, (momContModel p).form j *
          ((momContModel p).form j * shiftK a q)) =
          (momContModel p).form 0 *
            ((momContModel p).form 0 * shiftK a q) +
            ∑ i : Fin 3, (momContModel p).form i.succ *
              ((momContModel p).form i.succ * shiftK a q) := by
      rw [Fin.sum_univ_succ]
    rw [hlhs, hrhs]
    have hzero : shiftK a ((momContModel p).form 0) *
        (shiftK a ((momContModel p).form 0) * shiftK a q) =
        (momContModel p).form 0 *
          ((momContModel p).form 0 * shiftK a q) := by
      simp [shiftK_form_zero]
    rw [hzero]
    rw [Finset.sum_congr rfl fun i _ => shiftK_form_sq_succ p a i q]
    rw [Finset.sum_add_distrib]
    have hcoef :
        (∑ i : Fin 3, (2 * C ((a i : ℝ) : ℂ) * X (i.succ : Fin 4) * X 0 ^ 2 +
          C ((a i : ℝ) : ℂ) ^ 2 * X 0 ^ 2)) =
        (2 * (∑ i : Fin 3, C ((a i : ℝ) : ℂ) * X (i.succ : Fin 4)) +
          ∑ i : Fin 3, C ((a i : ℝ) : ℂ) ^ 2) * X 0 ^ 2 := by
      rw [Finset.sum_add_distrib, add_mul]
      congr 1
      · rw [← Finset.sum_mul]
        congr 1
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
      · rw [← Finset.sum_mul]
    rw [← Finset.sum_mul, hcoef]
    ring
  rw [hsum]
  simp only [shiftExtra]
  have hhalf : (C ((1 / 2 : ℝ) : ℂ) : MvPolynomial (Fin 4) ℂ) * 2 = 1 := by
    rw [← map_ofNat C 2, ← map_mul]
    norm_num
  -- the scalar `1/2` combines with the doubled difference
  have htwo : C ((1 / 2 : ℝ) : ℂ) *
      ((2 * (∑ i : Fin 3, C ((a i : ℝ) : ℂ) * X (i.succ : Fin 4)) +
        ∑ i : Fin 3, C ((a i : ℝ) : ℂ) ^ 2) *
          X 0 ^ 2 * shiftK a q) =
      ((∑ i : Fin 3, C ((a i : ℝ) : ℂ) * X (i.succ : Fin 4)) * X 0 ^ 2 +
        C ((1 / 2 : ℝ) : ℂ) *
          (∑ i : Fin 3, C ((a i : ℝ) : ℂ) ^ 2) * X 0 ^ 2) * shiftK a q := by
    calc
      C ((1 / 2 : ℝ) : ℂ) *
          ((2 * (∑ i : Fin 3, C ((a i : ℝ) : ℂ) * X (i.succ : Fin 4)) +
            ∑ i : Fin 3, C ((a i : ℝ) : ℂ) ^ 2) *
              X 0 ^ 2 * shiftK a q) =
          (C ((1 / 2 : ℝ) : ℂ) * 2) *
            (∑ i : Fin 3, C ((a i : ℝ) : ℂ) * X (i.succ : Fin 4)) *
              X 0 ^ 2 * shiftK a q +
            C ((1 / 2 : ℝ) : ℂ) *
              (∑ i : Fin 3, C ((a i : ℝ) : ℂ) ^ 2) *
                X 0 ^ 2 * shiftK a q := by ring
      _ = ((∑ i : Fin 3, C ((a i : ℝ) : ℂ) * X (i.succ : Fin 4)) * X 0 ^ 2 +
            C ((1 / 2 : ℝ) : ℂ) *
              (∑ i : Fin 3, C ((a i : ℝ) : ℂ) ^ 2) * X 0 ^ 2) * shiftK a q := by
        rw [hhalf]
        ring
  simp only [smul_eq_C_mul]
  have hdiff : C ((1 / 2 : ℝ) : ℂ) *
      ((2 * (∑ i : Fin 3, C ((a i : ℝ) : ℂ) * X (i.succ : Fin 4)) +
        ∑ i : Fin 3, C ((a i : ℝ) : ℂ) ^ 2) *
          X 0 ^ 2 * shiftK a q) = shiftExtra a * shiftK a q := by
    simpa only [shiftExtra] using htwo
  calc
    C ((1 / 2 : ℝ) : ℂ) *
        (momOp (0 : Fin 4) (momOp (0 : Fin 4) (shiftK a q)) +
          ((∑ j : Fin 4, (momContModel p).form j *
            ((momContModel p).form j * shiftK a q)) +
            (2 * (∑ i : Fin 3, C ((a i : ℝ) : ℂ) * X (i.succ : Fin 4)) +
              ∑ i : Fin 3, C ((a i : ℝ) : ℂ) ^ 2) * X 0 ^ 2 * shiftK a q)) =
        C ((1 / 2 : ℝ) : ℂ) *
            (momOp (0 : Fin 4) (momOp (0 : Fin 4) (shiftK a q)) +
              ∑ j : Fin 4, (momContModel p).form j *
                ((momContModel p).form j * shiftK a q)) +
          C ((1 / 2 : ℝ) : ℂ) *
            ((2 * (∑ i : Fin 3, C ((a i : ℝ) : ℂ) * X (i.succ : Fin 4)) +
              ∑ i : Fin 3, C ((a i : ℝ) : ℂ) ^ 2) * X 0 ^ 2 * shiftK a q) := by ring
    _ = C ((1 / 2 : ℝ) : ℂ) *
            (momOp (0 : Fin 4) (momOp (0 : Fin 4) (shiftK a q)) +
              ∑ j : Fin 4, (momContModel p).form j *
                ((momContModel p).form j * shiftK a q)) +
          shiftExtra a * shiftK a q := by rw [hdiff]
    _ = C ((1 / 2 : ℝ) : ℂ) *
            (momOp (0 : Fin 4) (momOp (0 : Fin 4) (shiftK a q)) +
              ∑ j : Fin 4, (momContModel p).form j *
                ((momContModel p).form j * shiftK a q)) +
          shiftExtra a * shiftK a q := rfl

lemma shiftK_shiftExtra_neg (a : Fin 3 → ℝ) :
    shiftK (-a) (shiftExtra a) =
      shiftExtra a - (∑ i : Fin 3, C ((a i : ℝ) : ℂ) ^ 2) * X 0 ^ 2 := by
  have h1 : shiftK (-a) (∑ i : Fin 3, C ((a i : ℝ) : ℂ) * X (i.succ : Fin 4)) =
      ∑ i : Fin 3, (C ((a i : ℝ) : ℂ) * X (i.succ : Fin 4) -
        C ((a i : ℝ) : ℂ) ^ 2) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, shiftK_C, shiftK_X_succ, Pi.neg_apply]
    have hneg : (C ((-a i : ℝ) : ℂ) : MvPolynomial (Fin 4) ℂ) =
        -(C ((a i : ℝ) : ℂ) : MvPolynomial (Fin 4) ℂ) := by
      rw [← map_neg C]
      congr 1
      simp
    rw [hneg]
    ring
  have h2 : shiftK (-a) (∑ i : Fin 3, C ((a i : ℝ) : ℂ) ^ 2) =
      ∑ i : Fin 3, C ((a i : ℝ) : ℂ) ^ 2 := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_pow, shiftK_C]
  have hX : shiftK (-a) (X 0 ^ 2) = X 0 ^ 2 := by
    rw [map_pow, shiftK_X_zero]
  have hC : shiftK (-a) (C ((1 / 2 : ℝ) : ℂ)) = C ((1 / 2 : ℝ) : ℂ) :=
    shiftK_C (-a) ((1 / 2 : ℝ) : ℂ)
  unfold shiftExtra
  rw [map_add]
  have hfirst : shiftK (-a) ((∑ i : Fin 3, C ((a i : ℝ) : ℂ) *
        X (i.succ : Fin 4)) * X 0 ^ 2) =
      (∑ i : Fin 3, C ((a i : ℝ) : ℂ) * X (i.succ : Fin 4)) * X 0 ^ 2 -
        (∑ i : Fin 3, C ((a i : ℝ) : ℂ) ^ 2) * X 0 ^ 2 := by
    rw [map_mul, hX, h1, Finset.sum_sub_distrib, sub_mul]
  have hsecond : shiftK (-a) (C ((1 / 2 : ℝ) : ℂ) *
      (∑ i : Fin 3, C ((a i : ℝ) : ℂ) ^ 2) * X 0 ^ 2) =
      C ((1 / 2 : ℝ) : ℂ) * (∑ i : Fin 3, C ((a i : ℝ) : ℂ) ^ 2) * X 0 ^ 2 := by
    rw [map_mul, map_mul, hX, h2, hC]
  rw [hfirst, hsecond]
  ring

lemma shiftK_conj_phi4PolyHam (p : Parameters) (a : Fin 3 → ℝ)
    (q : MvPolynomial (Fin 4) ℂ) :
    shiftK (-a) (phi4PolyHam p (shiftK a q)) =
      phi4PolyHam p q - shiftK (-a) (shiftExtra a) * q := by
  have h := congrArg (shiftK (-a)) (shiftK_phi4PolyHam p a q)
  simp only [map_add, map_mul, shiftK_neg_left] at h
  rw [h]
  abel

end

end BookProof.Phi4
