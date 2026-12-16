import BookProof.Phi4.ChapterScalarParityL2
import BookProof.Toolbox.ChapterHermiteLadderShift

/-!
# Sharp odd-parity floor for the continuous-momentum scalar model

This chapter strengthens the harmonic lower bound on the field-odd sector.  In the
product Hermite basis the number operator is diagonal and field parity is the sign
`(-1)^{α₀}`.  Field-odd vectors therefore omit the vacuum in the scalar coordinate,
so the oscillator contributes at least `3α/2`.  At unit parameters this raises the
inner gap from `7/64` to `39/64`.
-/

namespace BookProof.Phi4

open MvPolynomial HermiteProductCore HermiteProductBasis HermiteCore
open BookProof.YangMillsNonAbelianEsa BookProof.YangMillsHermite
open BookProof.HermiteLadder BookProof.QuadraticRotation
open BookProof.QgHermiteFriedrichs BookProof.QgHermiteOscillator
open ChapterSirkTrotterKato FarisLavine YangMillsFriedrichs
open scoped InnerProductSpace Matrix

noncomputable section

/-! ## Field reflection on product Hermite polynomials -/

private theorem hermiteFactor_zero_one (i : Fin 4) :
    hermiteFactor i 1 = X i := by
  have h := hermiteFactor_X_mul i 0
  simpa [hermiteFactor_zero] using h.symm

private theorem hermiteFactor_step (i : Fin 4) (n : ℕ) :
    hermiteFactor i (n + 2) =
      X i * hermiteFactor i (n + 1) - ((n + 1 : ℕ) : ℂ) • hermiteFactor i n := by
  have h := hermiteFactor_X_mul i (n + 1)
  have h1 : n + 1 + 1 = n + 2 := by omega
  have h2 : n + 1 - 1 = n := by omega
  rw [h1, h2] at h
  calc hermiteFactor i (n + 2)
      = (hermiteFactor i (n + 2) + ((n + 1 : ℕ) : ℂ) • hermiteFactor i n) -
          ((n + 1 : ℕ) : ℂ) • hermiteFactor i n := by abel
    _ = X i * hermiteFactor i (n + 1) -
          ((n + 1 : ℕ) : ℂ) • hermiteFactor i n := by rw [← h]

private theorem rotPoly_field_hermiteFactor_ne_zero (i : Fin 4) (hi : i ≠ 0) (n : ℕ) :
    rotPoly fieldReflMatrix (hermiteFactor i n) = hermiteFactor i n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [hermiteFactor_zero]
  | one =>
      rw [hermiteFactor_zero_one]
      exact fieldRefl_X_ne_zero i hi
  | more n ih0 ih1 =>
      rw [hermiteFactor_step, map_sub, map_mul, fieldRefl_X_ne_zero i hi, map_smul, ih1, ih0]

private theorem rotPoly_field_hermiteFactor_zero (n : ℕ) :
    rotPoly fieldReflMatrix (hermiteFactor (0 : Fin 4) n) =
      (-1 : ℂ) ^ n • hermiteFactor (0 : Fin 4) n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [hermiteFactor_zero]
  | one =>
      rw [hermiteFactor_zero_one, fieldRefl_X_zero]
      simp
  | more n ih0 ih1 =>
      rw [hermiteFactor_step, map_sub, map_mul, fieldRefl_X_zero, map_smul, ih1, ih0]
      set c : ℂ := (-1 : ℂ) ^ n with hc
      have hpow : (-1 : ℂ) ^ (n + 1) = -c := by
        rw [pow_succ, hc]
        ring
      have hsign : (-1 : ℂ) ^ (n + 2) = c := by
        rw [pow_add, hc]
        norm_num
      rw [hpow, hsign, smul_sub]
      congr 1
      · rw [mul_smul_comm]
        rw [show (-X 0 : MvPolynomial (Fin 4) ℂ) * hermiteFactor 0 (n + 1) =
            -(X 0 * hermiteFactor 0 (n + 1)) by ring]
        simp only [smul_neg, neg_smul, neg_neg]
      · rw [smul_smul, smul_smul, mul_comm]

private theorem rotPoly_field_hermiteMv (a : Fin 4 →₀ ℕ) :
    rotPoly fieldReflMatrix (hermiteMv a) =
      (((-1 : ℝ) ^ a 0 : ℝ) : ℂ) • hermiteMv a := by
  have hcast : (((-1 : ℝ) ^ a 0 : ℝ) : ℂ) = (-1 : ℂ) ^ a 0 := by
    push_cast
    simp
  rw [hcast]
  conv_lhs => rw [hermiteMv, map_prod]
  rw [show (∏ i : Fin 4, rotPoly fieldReflMatrix (hermiteFactor i (a i))) =
      rotPoly fieldReflMatrix (hermiteFactor (0 : Fin 4) (a 0)) *
        ∏ i ∈ Finset.univ.erase (0 : Fin 4), hermiteFactor i (a i) from by
    rw [← Finset.mul_prod_erase Finset.univ
      (fun i => rotPoly fieldReflMatrix (hermiteFactor i (a i)))
      (Finset.mem_univ (0 : Fin 4))]
    congr 1
    exact Finset.prod_congr rfl fun i hi =>
      rotPoly_field_hermiteFactor_ne_zero i (Finset.ne_of_mem_erase hi) (a i)]
  rw [rotPoly_field_hermiteFactor_zero, smul_mul_assoc]
  rw [← hermiteMv_erase (0 : Fin 4) a]

private theorem fieldParityL2_hermiteMvLp (a : Fin 4 →₀ ℕ) :
    fieldParityL2 (hermiteMvLp (d := 4) a) =
      (((-1 : ℝ) ^ a 0 : ℝ) : ℂ) • hermiteMvLp (d := 4) a := by
  change parityL2 fieldReflMatrix_orth
    ((((hermiteMvNorm a : ℝ) : ℂ)⁻¹) • pgLp (hermiteMv a)) =
      (((-1 : ℝ) ^ a 0 : ℝ) : ℂ) •
        ((((hermiteMvNorm a : ℝ) : ℂ)⁻¹) • pgLp (hermiteMv a))
  rw [map_smul, parityL2_pgLp fieldReflMatrix_orth (hermiteMv a),
    rotPoly_field_hermiteMv, pgLp_smul']
  rw [smul_smul, smul_smul, mul_comm]

private theorem inner_hermiteMvLp_sum (S : Finset (Fin 4 →₀ ℕ))
    (f : (Fin 4 →₀ ℕ) → ℂ) (b : Fin 4 →₀ ℕ) :
    inner ℂ (hermiteMvLp (d := 4) b)
        (∑ a ∈ S, f a • hermiteMvLp (d := 4) a) =
      if b ∈ S then f b else 0 := by
  rw [inner_sum]
  by_cases hb : b ∈ S
  · rw [if_pos hb]
    rw [Finset.sum_eq_single b]
    · rw [inner_smul_right, inner_hermiteMvLp]
      simp
    · intro a _ hab
      rw [inner_smul_right, inner_hermiteMvLp, if_neg (fun h => hab h.symm), mul_zero]
    · intro h; exact absurd hb h
  · rw [if_neg hb]
    refine Finset.sum_eq_zero fun a ha => ?_
    have hba : ¬ (b = a) := fun h => hb (by rw [h]; exact ha)
    rw [inner_smul_right, inner_hermiteMvLp, if_neg hba, mul_zero]

private noncomputable def annCore :
    polyGaussCore (d := 4) →ₗ[ℂ] L2d 4 :=
  polyGaussCore.subtype.comp ((coreRepPoly 4).op (annPoly 0))

private theorem annCore_pgLp (p : MvPolynomial (Fin 4) ℂ) :
    annCore ⟨pgLp p, pgLp_mem_core p⟩ = pgLp (annPoly 0 p) := by
  change (((coreRepPoly 4).op (annPoly 0)
    ⟨pgLp p, pgLp_mem_core p⟩ : polyGaussCore (d := 4)) : L2d 4) =
      pgLp (annPoly 0 p)
  rw [CoreRep.coe_op, equiv_symm_pgLp_d]

private theorem annCore_hermiteMvLp (a : Fin 4 →₀ ℕ) :
    annCore ⟨hermiteMvLp (d := 4) a, hermiteMvLp_mem_core a⟩ =
      ((Real.sqrt ((a 0 : ℝ)) : ℝ) : ℂ) •
        hermiteMvLp (d := 4) (a - Finsupp.single (0 : Fin 4) 1) := by
  have hx : (⟨hermiteMvLp (d := 4) a, hermiteMvLp_mem_core a⟩ :
      polyGaussCore (d := 4)) =
      (((hermiteMvNorm a : ℝ) : ℂ)⁻¹) •
        ⟨pgLp (hermiteMv a (d := 4)), pgLp_mem_core _⟩ := by
    apply Subtype.ext
    simp [hermiteMvLp]
  rw [hx, map_smul]
  change (((hermiteMvNorm a : ℝ) : ℂ)⁻¹) •
      annCore ⟨pgLp (hermiteMv a (d := 4)), pgLp_mem_core _⟩ = _
  rw [annCore_pgLp]
  exact annPoly_hermiteMvLp (0 : Fin 4) a

set_option maxHeartbeats 1000000 in
private theorem norm_le_annPoly_of_field_odd (p : MvPolynomial (Fin 4) ℂ)
    (hodd : rotPoly fieldReflMatrix p = -p) :
    ‖pgLp p‖ ^ 2 ≤ ‖pgLp (annPoly 0 p)‖ ^ 2 := by
  let u : L2d 4 := pgLp p
  let e0 : Fin 4 →₀ ℕ := Finsupp.single (0 : Fin 4) 1
  have hmem : u ∈ Submodule.span ℂ (Set.range (hermiteMvLp (d := 4))) := by
    rw [span_hermiteMvLp]
    exact pgLp_mem_core p
  obtain ⟨f, hf⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hmem
  have hfsum : (f.sum fun i a => a • hermiteMvLp (d := 4) i) =
      ∑ a ∈ f.support, f a • hermiteMvLp (d := 4) a := by
    simp [Finsupp.sum]
  have hxodd : fieldParity ⟨u, pgLp_mem_core p⟩ = -⟨u, pgLp_mem_core p⟩ := by
    apply Subtype.ext
    change (coreRot fieldReflMatrix ⟨pgLp p, pgLp_mem_core p⟩ : L2d 4) = -pgLp p
    rw [show coreRot fieldReflMatrix ⟨pgLp p, pgLp_mem_core p⟩ =
        ⟨pgLp (rotPoly fieldReflMatrix p), pgLp_mem_core _⟩ from
          coreRot_pgLp fieldReflMatrix p, hodd]
    simp only [Submodule.coe_neg, Submodule.coe_mk]
    rw [show -p = (-1 : ℂ) • p by simp, pgLp_smul']
    simp
  have hfieldEq : fieldParityL2 u = -u := by
    change fieldParityL2 (⟨u, pgLp_mem_core p⟩ : polyGaussCore (d := 4)) = -u
    rw [fieldParityL2_extends, hxodd]
    simp
  have hcoef_zero : ∀ b ∈ f.support, Even (b 0) → f b = 0 := by
    intro b hb hbe
    have hin := congrArg (fun w : L2d 4 => inner ℂ (hermiteMvLp (d := 4) b) w)
      hfieldEq
    have hleft : inner ℂ (hermiteMvLp (d := 4) b) (fieldParityL2 u) = f b := by
      have hmap : fieldParityL2 (∑ a ∈ f.support, f a • hermiteMvLp (d := 4) a) =
          ∑ a ∈ f.support,
            (f a * (((-1 : ℝ) ^ a 0 : ℝ) : ℂ)) • hermiteMvLp (d := 4) a := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [map_smul, fieldParityL2_hermiteMvLp]
        rw [smul_smul]
      rw [← hf, hfsum, hmap, inner_hermiteMvLp_sum, if_pos hb]
      have hsign_real : (-1 : ℝ) ^ b 0 = 1 := Even.neg_one_pow hbe
      have hsign : (((-1 : ℝ) ^ b 0 : ℝ) : ℂ) = 1 := by
        rw [hsign_real]
        norm_num
      simp [hsign]
    have hright : inner ℂ (hermiteMvLp (d := 4) b) (-u) = -f b := by
      rw [inner_neg_right, ← hf, hfsum, inner_hermiteMvLp_sum, if_pos hb]
    change inner ℂ (hermiteMvLp (d := 4) b) (fieldParityL2 u) =
      inner ℂ (hermiteMvLp (d := 4) b) (-u) at hin
    rw [hleft, hright] at hin
    have hsumzero : f b + f b = 0 := by
      nth_rewrite 1 [hin]
      ring
    have h2 : (2 : ℂ) * f b = 0 := by
      rw [two_mul]
      exact hsumzero
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
  let S : Finset (Fin 4 →₀ ℕ) := f.support.filter (fun a => f a ≠ 0)
  have hSsub : S ⊆ f.support := Finset.filter_subset _ _
  have hfS : ∑ a ∈ S, f a • hermiteMvLp (d := 4) a = u := by
    rw [← hf, hfsum]
    refine Finset.sum_subset hSsub ?_
    intro a ha hnot
    have hfa : f a = 0 := by
      by_contra hne
      exact hnot (Finset.mem_filter.mpr ⟨ha, hne⟩)
    simp [hfa]
  have hpos : ∀ a ∈ S, 0 < a 0 := by
    intro a ha
    have haS := Finset.mem_filter.mp ha
    have hnot : ¬ Even (a 0) := fun he => haS.2 (hcoef_zero a haS.1 he)
    by_contra h
    have h0 : a 0 = 0 := by omega
    exact hnot (by rw [h0]; exact ⟨0, by norm_num⟩)
  have hnormu : ‖u‖ ^ 2 = ∑ a ∈ S, ‖f a‖ ^ 2 := by
    rw [← hfS]
    simpa using norm_sum_shift_sq (hermiteMvLp (d := 4)) orthonormal_hermiteMvLp
      id S (fun a _ b _ h => h) f
  let w : polyGaussCore (d := 4) :=
    ⟨∑ a ∈ S, f a • hermiteMvLp (d := 4) a,
      Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (hermiteMvLp_mem_core a)⟩
  have hwx : w = ⟨u, pgLp_mem_core p⟩ := Subtype.ext hfS
  have hann : pgLp (annPoly 0 p) = annCore w := by
    rw [hwx]
    change pgLp (annPoly 0 p) = annCore ⟨pgLp p, pgLp_mem_core p⟩
    rw [annCore_pgLp]
  have hlin : annCore w =
      ∑ a ∈ S, (f a * ((Real.sqrt ((a 0 : ℝ)) : ℝ) : ℂ)) •
        hermiteMvLp (d := 4) (a - e0) := by
    have hrew : w = ∑ a ∈ S,
        f a • (⟨hermiteMvLp (d := 4) a, hermiteMvLp_mem_core a⟩ :
          polyGaussCore (d := 4)) := by
      apply Subtype.ext
      simp [w]
    rw [hrew, map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_smul, annCore_hermiteMvLp, smul_smul]
  have hσinj : ∀ a ∈ S, ∀ b ∈ S, a - e0 = b - e0 → a = b := by
    intro a ha b hb hab
    have ha0 := hpos a ha
    have hb0 := hpos b hb
    apply Finsupp.ext
    intro j
    have hcoord : (a - e0) j = (b - e0) j := congrFun (congrArg DFunLike.coe hab) j
    by_cases hj : j = 0
    · subst hj
      have h1 : (a - e0) 0 = a 0 - 1 := by
        simp [e0, Finsupp.tsub_apply]
      have h2 : (b - e0) 0 = b 0 - 1 := by
        simp [e0, Finsupp.tsub_apply]
      rw [h1, h2] at hcoord
      omega
    · have h1 : (a - e0) j = a j := by
        simp [e0, Finsupp.tsub_apply, hj]
      have h2 : (b - e0) j = b j := by
        simp [e0, Finsupp.tsub_apply, hj]
      rw [h1, h2] at hcoord
      exact hcoord
  have hnorm_ann : ‖pgLp (annPoly 0 p)‖ ^ 2 =
      ∑ a ∈ S, ‖f a * ((Real.sqrt ((a 0 : ℝ)) : ℝ) : ℂ)‖ ^ 2 := by
    rw [hann, hlin]
    simpa using norm_sum_shift_sq (hermiteMvLp (d := 4)) orthonormal_hermiteMvLp
      (fun a => a - e0) S hσinj
      (fun a => f a * ((Real.sqrt ((a 0 : ℝ)) : ℝ) : ℂ))
  rw [hnormu, hnorm_ann]
  refine Finset.sum_le_sum fun a ha => ?_
  have hpos_a := hpos a ha
  have hsq : ‖((Real.sqrt ((a 0 : ℝ)) : ℝ) : ℂ)‖ ^ 2 = (a 0 : ℝ) := by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt]
    positivity
  rw [norm_mul, mul_pow, hsq]
  have hge : (1 : ℝ) ≤ (a 0 : ℝ) := by exact_mod_cast hpos_a
  nlinarith [sq_nonneg ‖f a‖]

private theorem norm_sq_momOp_eq (p : MvPolynomial (Fin 4) ℂ) :
    ((‖pgLp (momOp 0 p)‖ ^ 2 : ℝ) : ℂ) =
      inner ℂ (pgLp p) (pgLp (momOp 0 (momOp 0 p))) := by
  have hself : ((‖pgLp (momOp 0 p)‖ ^ 2 : ℝ) : ℂ) =
      inner ℂ (pgLp (momOp 0 p)) (pgLp (momOp 0 p)) := by
    rw [Complex.ofReal_pow]
    exact (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (x := pgLp (momOp 0 p))).symm
  rw [hself, BookProof.YangMillsHermite.inner_pgLp_pgLp,
    BookProof.YangMillsHermite.inner_pgLp_pgLp]
  exact momOp_polySym (d := 4) 0 p (momOp 0 p)

private theorem norm_sq_mulOp_X0_eq (p : MvPolynomial (Fin 4) ℂ) :
    ((‖pgLp (mulOp (X 0) p)‖ ^ 2 : ℝ) : ℂ) =
      inner ℂ (pgLp p) (pgLp (mulOp (X 0) (mulOp (X 0) p))) := by
  have hself : ((‖pgLp (mulOp (X 0) p)‖ ^ 2 : ℝ) : ℂ) =
      inner ℂ (pgLp (mulOp (X 0) p)) (pgLp (mulOp (X 0) p)) := by
    rw [Complex.ofReal_pow]
    exact (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (x := pgLp (mulOp (X 0) p))).symm
  rw [hself, BookProof.YangMillsHermite.inner_pgLp_pgLp,
    BookProof.YangMillsHermite.inner_pgLp_pgLp]
  exact mulOp_polySym (d := 4) (realCoeff_X (d := 4) 0) p (mulOp (X 0) p)

set_option maxHeartbeats 1000000 in
-- The adjointness rewrite on the Gaussian core needs a larger elaboration budget.
private theorem norm_sq_annPoly_eq (p : MvPolynomial (Fin 4) ℂ) :
    ((‖pgLp (annPoly 0 p)‖ ^ 2 : ℝ) : ℂ) =
      inner ℂ (pgLp p) (pgLp (crePoly 0 (annPoly 0 p))) := by
  have hself : ((‖pgLp (annPoly 0 p)‖ ^ 2 : ℝ) : ℂ) =
      inner ℂ (pgLp (annPoly 0 p)) (pgLp (annPoly 0 p)) := by
    rw [Complex.ofReal_pow]
    exact (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (x := pgLp (annPoly 0 p))).symm
  rw [hself]
  exact (BookProof.HermiteLadder.inner_pgLp_crePoly (0 : Fin 4) (annPoly 0 p) p).symm

set_option maxHeartbeats 1000000 in
private theorem harmonic_lower_bound_odd_half_poly (p : MvPolynomial (Fin 4) ℂ)
    (hodd : rotPoly fieldReflMatrix p = -p) :
    (3 / 4 : ℝ) * ‖pgLp p‖ ^ 2 ≤
      (1 / 2) * (‖pgLp (momOp 0 p)‖ ^ 2 +
        (1 / 4) * ‖pgLp (mulOp (X 0) p)‖ ^ 2) := by
  have hann := norm_le_annPoly_of_field_odd p hodd
  have hmom_eq : ∀ q : MvPolynomial (Fin 4) ℂ,
      momOp 0 q = (-Complex.I) • coreD 0 q := by
    intro q
    rw [momOp_apply, coreD]
    simp only [smul_eq_C_mul]
    norm_num
  have hmom2 : momOp 0 (momOp 0 p) = -coreD 0 (coreD 0 p) := by
    rw [hmom_eq (momOp 0 p), hmom_eq p, coreD_smul, smul_smul]
    simp
  have hmul : mulOp (X 0) (mulOp (X 0) p) = X 0 ^ 2 * p := by
    simp [mulOp, pow_two, mul_assoc]
  have hmul_smul : ((1 / 4 : ℂ)) • mulOp (X 0) (mulOp (X 0) p) =
      C (1 / 4 : ℂ) * (X 0 ^ 2 * p) := by
    rw [hmul, smul_eq_C_mul]
  have hpoly : momOp 0 (momOp 0 p) + ((1 / 4 : ℂ)) •
        mulOp (X 0) (mulOp (X 0) p) =
      crePoly 0 (annPoly 0 p) + ((1 / 2 : ℂ)) • p := by
    rw [hmom2, hmul_smul, smul_eq_C_mul]
    exact coreD_sq_add_harm (d := 4) 0 p
  have hinner := congrArg
    (fun q : MvPolynomial (Fin 4) ℂ => inner ℂ (pgLp p) (pgLp q)) hpoly
  dsimp only at hinner
  have hpg_add : ∀ q r : MvPolynomial (Fin 4) ℂ,
      pgLp (q + r) = pgLp q + pgLp r := by
    intro q r
    simpa only [HermiteProductCore.pgMap_apply] using
      map_add (HermiteProductCore.pgMap (d := 4)) q r
  rw [hpg_add, hpg_add, pgLp_smul', pgLp_smul'] at hinner
  simp only [inner_add_right, inner_smul_right] at hinner
  have hinner_self : ∀ v : L2d 4,
      inner ℂ v v = ((‖v‖ ^ 2 : ℝ) : ℂ) := by
    intro v
    rw [inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]
    rfl
  rw [← norm_sq_momOp_eq p, ← norm_sq_mulOp_X0_eq p, ← norm_sq_annPoly_eq p,
    hinner_self (pgLp p)] at hinner
  have hreal : ‖pgLp (momOp 0 p)‖ ^ 2 +
        (1 / 4) * ‖pgLp (mulOp (X 0) p)‖ ^ 2 =
      ‖pgLp (annPoly 0 p)‖ ^ 2 + (1 / 2) * ‖pgLp p‖ ^ 2 := by
    apply Complex.ofReal_inj.mp
    simpa [Complex.ofReal_add, Complex.ofReal_mul] using hinner
  nlinarith [hann, hreal]

/-- **Odd harmonic lower bound at the unit Gaussian width.**  On the field-odd
Gaussian core the oscillator form is at least `3/4 ‖ψ‖²` (the first excited level). -/
theorem harmonic_lower_bound_odd_half (ψ : polyGaussCore (d := 4))
    (hodd : fieldParity ψ = -ψ) :
    (3 / 4 : ℝ) * ‖(ψ : L2d 4)‖ ^ 2 ≤
      (1 / 2) * (‖coreP 0 ψ‖ ^ 2 + (1 / 4) * ‖coreX 0 ψ‖ ^ 2) := by
  let p : MvPolynomial (Fin 4) ℂ := (coreRepPoly 4).equiv.symm ψ
  have hψL2 : (ψ : L2d 4) = pgLp p := (coreRepPoly 4).coe_symm ψ
  have hp_eq : rotPoly fieldReflMatrix p = -p := by
    have h := congrArg (coreRepPoly 4).equiv.symm hodd
    have hleft : (coreRepPoly 4).equiv.symm (fieldParity ψ) =
        rotPoly fieldReflMatrix p := by
      change (coreRepPoly 4).equiv.symm
        ((coreRepPoly 4).op (rotPoly fieldReflMatrix).toLinearMap ψ) =
          rotPoly fieldReflMatrix p
      rw [CoreRep.op_apply, LinearEquiv.symm_apply_apply]
      rfl
    have hright : (coreRepPoly 4).equiv.symm (-ψ) = -p := by
      rw [map_neg]
    rw [hleft, hright] at h
    exact h
  have hP : coreP 0 ψ = pgLp (momOp 0 p) := by
    unfold coreP
    change (((coreRepPoly 4).op (momOp 0) ψ : polyGaussCore (d := 4)) : L2d 4) =
      pgLp (momOp 0 p)
    rw [CoreRep.coe_op]
  have hX : coreX 0 ψ = pgLp (mulOp (X 0) p) := by
    unfold coreX
    change (((coreRepPoly 4).op (mulOp (X 0)) ψ : polyGaussCore (d := 4)) : L2d 4) =
      pgLp (mulOp (X 0) p)
    rw [CoreRep.coe_op]
  rw [hψL2, hP, hX]
  exact harmonic_lower_bound_odd_half_poly p hp_eq

private noncomputable def uFactor : Fin 1 ⊕ Fin 4 → polyGaussCore (d := 4) →ₗ[ℂ] L2d 4 :=
  Sum.elim (fun i => polyGaussCore.subtype.comp
      ((coreRepPoly 4).op (momOp (unitMomCont.momentum i))))
    (fun j => polyGaussCore.subtype.comp ((coreRepPoly 4).op (mulOp (unitMomCont.form j))))

set_option maxHeartbeats 1000000 in
private theorem unit_inner_pair (x y : polyGaussCore (d := 4)) :
    inner ℂ (x : L2d 4) (Model.innerHam unitMomCont y) = (1 / 2 : ℂ) *
      ∑ i, inner ℂ (uFactor i x) (uFactor i y) := by
  rw [Model.innerHam, weylPoly, weylOp_apply, inner_smul_right, inner_add_right, inner_sum,
    inner_sum]
  conv_rhs => arg 2; rw [Fintype.sum_sum_type]
  have hpi (i : Fin 1) := (coreRepPoly 4).symmetricOn_op
    (momOp_polySym (unitMomCont.momentum i)) x
    ((coreRepPoly 4).op (momOp (unitMomCont.momentum i)) y)
  have hf (j : Fin 4) := (coreRepPoly 4).symmetricOn_op
    (mulOp_polySym (unitMomCont.real_form j)) x
    ((coreRepPoly 4).op (mulOp (unitMomCont.form j)) y)
  simp only [LinearMap.comp_apply, Submodule.subtype_apply] at hpi hf
  simp only [uFactor, Sum.elim_inl, Sum.elim_inr, LinearMap.comp_apply,
    Submodule.subtype_apply, hpi, hf, Complex.ofReal_div, Complex.ofReal_one,
    Complex.ofReal_ofNat]

private noncomputable def uField0c :
    polyGaussCore (d := 4) →ₗ[ℂ] polyGaussCore (d := 4) :=
  (coreRepPoly 4).op (mulOp (unitMomCont.form 0))

private noncomputable def uField0 : polyGaussCore (d := 4) →ₗ[ℂ] L2d 4 :=
  polyGaussCore.subtype.comp uField0c

private noncomputable def uFieldQc :
    polyGaussCore (d := 4) →ₗ[ℂ] polyGaussCore (d := 4) :=
  (coreRepPoly 4).op (mulOp (X 0 * X 0 - C (5 / 4 : ℂ)))

private noncomputable def uFieldQ : polyGaussCore (d := 4) →ₗ[ℂ] L2d 4 :=
  polyGaussCore.subtype.comp uFieldQc

private noncomputable def coreXc (j : Fin 4) :
    polyGaussCore (d := 4) →ₗ[ℂ] polyGaussCore (d := 4) :=
  (coreRepPoly 4).op (mulOp (X j))

private theorem uField0_symmetric : SymmetricOn (polyGaussCore (d := 4)) uField0 :=
  (coreRepPoly 4).symmetricOn_op (mulOp_polySym (unitMomCont.real_form 0))

set_option maxHeartbeats 1000000 in
private theorem uFieldQ_symmetric : SymmetricOn (polyGaussCore (d := 4)) uFieldQ := by
  refine (coreRepPoly 4).symmetricOn_op (mulOp_polySym ?_)
  change starP (X 0 * X 0 - C (5 / 4 : ℂ)) = X 0 * X 0 - C (5 / 4 : ℂ)
  simp [starP_mul, map_div₀, map_ofNat]

set_option maxHeartbeats 1000000 in
/-- The completed-square identity transported to the Gaussian core. -/
private theorem unit_wall_completion_core (ψ : polyGaussCore (d := 4)) :
    (1 / 2 : ℂ) • uField0c (uField0c ψ) =
      (1 / 8 : ℂ) • coreXc 0 (coreXc 0 ψ) - (9 / 64 : ℂ) • ψ +
        (1 / 4 : ℂ) • uFieldQc (uFieldQc ψ) := by
  let p := (coreRepPoly 4).equiv.symm ψ
  have hψ : (coreRepPoly 4).equiv p = ψ := LinearEquiv.apply_symm_apply _ _
  have hC (c : ℂ) (q : MvPolynomial (Fin 4) ℂ) :
      (coreRepPoly 4).equiv (C c * q) = c • (coreRepPoly 4).equiv q := by
    apply Subtype.ext
    rw [CoreRep.coe_equiv, Submodule.coe_smul, CoreRep.coe_equiv]
    rw [← smul_eq_C_mul]
    rw [← HermiteProductCore.pgMap_apply, map_smul, HermiteProductCore.pgMap_apply]
  have h := congrArg (fun q => (coreRepPoly 4).equiv q) (unit_wall_completion p)
  simp only [map_smul, map_add, map_sub, hC, hψ] at h
  simpa [p, uField0c, uFieldQc, coreXc, CoreRep.op_apply, mulOp, hψ, mul_assoc, pow_two] using h

set_option maxHeartbeats 1000000 in
/-- The field part of the unit energy is the completed square `½ V²`. -/
private theorem unit_field_norm (ψ : polyGaussCore (d := 4)) :
    ‖uField0 ψ‖ ^ 2 =
      (1 / 4) * ‖coreX 0 ψ‖ ^ 2 - (9 / 32) * ‖(ψ : L2d 4)‖ ^ 2 +
        (1 / 2) * ‖uFieldQ ψ‖ ^ 2 := by
  have hcore := unit_wall_completion_core ψ
  have h0 : inner ℂ (ψ : L2d 4) ((uField0c (uField0c ψ) : L2d 4)) = ‖uField0 ψ‖ ^ 2 := by
    have hs := uField0_symmetric ψ (uField0c ψ)
    change inner ℂ (uField0 ψ) ((uField0c ψ : L2d 4)) =
      inner ℂ (ψ : L2d 4) ((uField0c (uField0c ψ) : L2d 4)) at hs
    rw [← hs]
    exact_mod_cast inner_self_eq_norm_sq_to_K (uField0 ψ)
  have hX : inner ℂ (ψ : L2d 4) ((coreXc 0 (coreXc 0 ψ) : L2d 4)) =
      ‖coreX 0 ψ‖ ^ 2 := by
    have hs := coreX_symmetric 0 ψ (coreXc 0 ψ)
    change inner ℂ (coreX 0 ψ) ((coreXc 0 ψ : L2d 4)) =
      inner ℂ (ψ : L2d 4) ((coreXc 0 (coreXc 0 ψ) : L2d 4)) at hs
    rw [← hs]
    exact_mod_cast inner_self_eq_norm_sq_to_K (coreX 0 ψ)
  have hQ : inner ℂ (ψ : L2d 4) ((uFieldQc (uFieldQc ψ) : L2d 4)) = ‖uFieldQ ψ‖ ^ 2 := by
    have hs := uFieldQ_symmetric ψ (uFieldQc ψ)
    change inner ℂ (uFieldQ ψ) ((uFieldQc ψ : L2d 4)) =
      inner ℂ (ψ : L2d 4) ((uFieldQc (uFieldQc ψ) : L2d 4)) at hs
    rw [← hs]
    exact_mod_cast inner_self_eq_norm_sq_to_K (uFieldQ ψ)
  have hψ : inner ℂ (ψ : L2d 4) (ψ : L2d 4) = ‖(ψ : L2d 4)‖ ^ 2 := by
    exact_mod_cast inner_self_eq_norm_sq_to_K (ψ : L2d 4)
  have h2 := congrArg (fun z : polyGaussCore (d := 4) => inner ℂ (ψ : L2d 4) (z : L2d 4)) hcore
  simp only [Submodule.coe_smul, Submodule.coe_add, Submodule.coe_sub] at h2
  simp only [inner_add_right, inner_sub_right, inner_smul_right] at h2
  rw [h0, hX, hQ, hψ] at h2
  norm_num at h2
  have h2' := congrArg Complex.re h2
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
    Complex.add_re, Complex.sub_re, Complex.ofReal_pow, Complex.ofReal_div,
    Complex.ofReal_one, Complex.ofReal_ofNat] at h2'
  norm_num at h2'
  rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_pow,
    ← Complex.ofReal_pow] at h2'
  simp only [Complex.ofReal_re] at h2'
  ring_nf at h2' ⊢
  linarith

set_option maxHeartbeats 4000000 in
-- The unit gap expansion combines several inner-product identities and needs a larger budget.
/-- **Sharp unit odd-parity floor `39/64`.**  On the field-odd Gaussian core the
unit inner Hamiltonian is bounded below by `39/64` times the squared norm. -/
theorem unitMomCont_inner_gap_odd (ψ : polyGaussCore (d := 4))
    (hodd : fieldParity ψ = -ψ) :
    (39 / 64 : ℝ) * ‖(ψ : L2d 4)‖ ^ 2 ≤
      (inner ℂ (ψ : L2d 4) (Model.innerHam unitMomCont ψ)).re := by
  have hpair := congrArg Complex.re (unit_inner_pair ψ ψ)
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
    Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat, Complex.ofReal_sum,
    Complex.re_sum] at hpair
  norm_num at hpair
  simp only [← Complex.ofReal_pow, Complex.ofReal_re] at hpair
  have hnonneg : ∀ i, 0 ≤ (inner ℂ (uFactor i ψ) (uFactor i ψ)).re := fun i => by
    have h := inner_self_nonneg (𝕜 := ℂ) (x := uFactor i ψ)
    exact h
  have hsum : (∑ i, (inner ℂ (uFactor i ψ) (uFactor i ψ)).re) =
      (inner ℂ (uFactor (Sum.inl 0) ψ) (uFactor (Sum.inl 0) ψ)).re +
        (inner ℂ (uFactor (Sum.inr 0) ψ) (uFactor (Sum.inr 0) ψ)).re +
        ∑ i : Fin 3,
          (inner ℂ (uFactor (Sum.inr i.succ) ψ) (uFactor (Sum.inr i.succ) ψ)).re := by
    rw [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_succ]
    abel
  have hdrop : (∑ i, (inner ℂ (uFactor i ψ) (uFactor i ψ)).re) ≥
      (inner ℂ (uFactor (Sum.inl 0) ψ) (uFactor (Sum.inl 0) ψ)).re +
        (inner ℂ (uFactor (Sum.inr 0) ψ) (uFactor (Sum.inr 0) ψ)).re := by
    rw [hsum]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => hnonneg _)
  have hP : uFactor (Sum.inl 0) ψ = coreP 0 ψ := rfl
  have hF : uFactor (Sum.inr 0) ψ = uField0 ψ := rfl
  have hnorm_i : ∀ i,
      (inner ℂ (uFactor i ψ) (uFactor i ψ)).re = ‖uFactor i ψ‖ ^ 2 := fun i =>
    (by simpa only [RCLike.re_to_complex] using
      (inner_self_eq_norm_sq (𝕜 := ℂ) (x := uFactor i ψ)))
  have hPnorm : (inner ℂ (coreP 0 ψ) (coreP 0 ψ)).re = ‖coreP 0 ψ‖ ^ 2 := by
    simpa [hP] using hnorm_i (Sum.inl 0)
  have hFnorm : (inner ℂ (uField0 ψ) (uField0 ψ)).re = ‖uField0 ψ‖ ^ 2 := by
    simpa [hF] using hnorm_i (Sum.inr 0)
  have hdrop_norm : (∑ i, ‖uFactor i ψ‖ ^ 2) ≥
      ‖coreP 0 ψ‖ ^ 2 + ‖uField0 ψ‖ ^ 2 := by
    calc
      (∑ i, ‖uFactor i ψ‖ ^ 2) = ∑ i, (inner ℂ (uFactor i ψ) (uFactor i ψ)).re :=
        Finset.sum_congr rfl fun i _ => (hnorm_i i).symm
      _ ≥ (inner ℂ (uFactor (Sum.inl 0) ψ) (uFactor (Sum.inl 0) ψ)).re +
            (inner ℂ (uFactor (Sum.inr 0) ψ) (uFactor (Sum.inr 0) ψ)).re := hdrop
      _ = ‖coreP 0 ψ‖ ^ 2 + ‖uField0 ψ‖ ^ 2 := by rw [hP, hF, hPnorm, hFnorm]
  have hsum_norm : (∑ i, ‖uFactor i ψ‖ ^ 2) =
      ‖coreP 0 ψ‖ ^ 2 + ∑ x, ‖uFactor (Sum.inr x) ψ‖ ^ 2 := by
    calc
      (∑ i, ‖uFactor i ψ‖ ^ 2) = ∑ i, (inner ℂ (uFactor i ψ) (uFactor i ψ)).re :=
        Finset.sum_congr rfl fun i _ => (hnorm_i i).symm
      _ = (inner ℂ (uFactor (Sum.inl 0) ψ) (uFactor (Sum.inl 0) ψ)).re +
            (inner ℂ (uFactor (Sum.inr 0) ψ) (uFactor (Sum.inr 0) ψ)).re +
            ∑ i : Fin 3, (inner ℂ (uFactor (Sum.inr i.succ) ψ)
              (uFactor (Sum.inr i.succ) ψ)).re := hsum
      _ = ‖coreP 0 ψ‖ ^ 2 + ∑ x, ‖uFactor (Sum.inr x) ψ‖ ^ 2 := by
        conv_rhs => rw [Fin.sum_univ_succ]
        rw [hP, hF, hPnorm, hFnorm]
        rw [show (∑ i : Fin 3, (inner ℂ (uFactor (Sum.inr i.succ) ψ)
              (uFactor (Sum.inr i.succ) ψ)).re) =
            ∑ i : Fin 3, ‖uFactor (Sum.inr i.succ) ψ‖ ^ 2 from
          Finset.sum_congr rfl fun i _ => hnorm_i _]
        abel
  rw [hP] at hpair
  have henergy : (1 / 2) * (‖coreP 0 ψ‖ ^ 2 + ‖uField0 ψ‖ ^ 2) ≤
      (inner ℂ (ψ : L2d 4) (Model.innerHam unitMomCont ψ)).re := by
    rw [hpair]
    nlinarith [hdrop_norm, hsum_norm]
  have hfield := unit_field_norm ψ
  have hharm := harmonic_lower_bound_odd_half ψ hodd
  have hnnQ : 0 ≤ ‖uFieldQ ψ‖ ^ 2 := sq_nonneg _
  nlinarith [henergy, hfield, hharm, hnnQ]

/-- Action of the unit Hamiltonian on the odd first Hermite seed `X₀`. -/
theorem unitMomCont_oddSeed_column :
    unitMomCont.innerHam
        ⟨pgLp (X 0 : MvPolynomial (Fin 4) ℂ), pgLp_mem_core (X 0)⟩ =
      pgLp (C (59 / 8 : ℂ) * X 0 +
        C (27 / 8 : ℂ) * (X 0 ^ 3 - 3 * X 0) +
        C (1 / 4 : ℂ) * (X 0 ^ 5 - 10 * X 0 ^ 3 + 15 * X 0) +
        C (3 / 2 : ℂ) * X 0 * ((X 1 ^ 2 - 1) + (X 2 ^ 2 - 1) + (X 3 ^ 2 - 1)) +
        C (1 / 2 : ℂ) * (X 0 ^ 3 - 3 * X 0) *
          ((X 1 ^ 2 - 1) + (X 2 ^ 2 - 1) + (X 3 ^ 2 - 1))) := by
  rw [Model.innerHam_pgLp, unitMomCont_forms, Fin.sum_univ_one]
  congr 1
  have hmom : unitMomCont.momentum 0 = (0 : Fin 4) := rfl
  rw [hmom, momOp_momOp_d]
  simp [QgHermiteFriedrichs.coreD, smul_eq_C_mul, Derivation.leibniz]
  apply MvPolynomial.funext
  intro x
  simp
  ring

private def oidx (i : Fin 4) (n : ℕ) : Fin 4 →₀ ℕ := Finsupp.single i n

private theorem oddHermiteFactor_one (i : Fin 4) : hermiteFactor i 1 = X i := by
  simp [hermiteFactor, hermiteCx, Polynomial.hermite_succ, Polynomial.hermite_zero]

private theorem oddHermiteFactor_two (i : Fin 4) :
    hermiteFactor i 2 = X i ^ 2 - 1 := by
  simp [hermiteFactor, hermiteCx, Polynomial.hermite_succ, Polynomial.hermite_zero]
  ring

private theorem oddHermiteFactor_three (i : Fin 4) :
    hermiteFactor i 3 = X i ^ 3 - 3 * X i := by
  simp [hermiteFactor, hermiteCx, Polynomial.hermite_succ, Polynomial.hermite_zero]
  ring

private theorem oddHermiteFactor_four (i : Fin 4) :
    hermiteFactor i 4 = X i ^ 4 - 6 * X i ^ 2 + 3 := by
  simp [hermiteFactor, hermiteCx, Polynomial.hermite_succ, Polynomial.hermite_zero]
  ring

private theorem oddHermiteFactor_five (i : Fin 4) :
    hermiteFactor i 5 = X i ^ 5 - 10 * X i ^ 3 + 15 * X i := by
  simp [hermiteFactor, hermiteCx, Polynomial.hermite_succ, Polynomial.hermite_zero]
  ring

private theorem oddHermiteMv_single (i : Fin 4) (n : ℕ) :
    hermiteMv (oidx i n) = hermiteFactor i n := by
  rw [hermiteMv_erase i]
  have hval : (oidx i n) i = n := by simp [oidx]
  rw [hval]
  have h1 : ∏ j ∈ Finset.univ.erase i, hermiteFactor j ((oidx i n) j) = 1 := by
    refine Finset.prod_eq_one fun j hj => ?_
    rw [show (oidx i n) j = 0 by simp [oidx, Finset.ne_of_mem_erase hj],
      hermiteFactor_zero]
  rw [h1, mul_one]

private theorem oddHermiteMv_pair (i j : Fin 4) (hij : i ≠ j) (m n : ℕ) :
    hermiteMv (oidx i m + oidx j n) = hermiteFactor i m * hermiteFactor j n := by
  rw [hermiteMv_erase i]
  have hi : (oidx i m + oidx j n) i = m := by simp [oidx, hij.symm]
  rw [hi]
  rw [Finset.prod_eq_mul_prod_diff_singleton
    (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)]
  have hj : (oidx i m + oidx j n) j = n := by simp [oidx, hij]
  rw [hj]
  have h1 : ∏ k ∈ Finset.univ.erase i \ {j}, hermiteFactor k
      ((oidx i m + oidx j n) k) = 1 := by
    refine Finset.prod_eq_one fun k hk => ?_
    rw [Finset.mem_sdiff, Finset.mem_erase] at hk
    have hki : k ≠ i := hk.1.1
    have hkj : k ≠ j := fun h => hk.2 (by simp [h])
    rw [show (oidx i m + oidx j n) k = 0 by simp [oidx, hki, hkj], hermiteFactor_zero]
  rw [h1, mul_one]

private theorem oddSeed_poly_decomp :
    (C (59 / 8 : ℂ) * X 0 +
      C (27 / 8 : ℂ) * (X 0 ^ 3 - 3 * X 0) +
      C (1 / 4 : ℂ) * (X 0 ^ 5 - 10 * X 0 ^ 3 + 15 * X 0) +
      C (3 / 2 : ℂ) * X 0 * ((X 1 ^ 2 - 1) + (X 2 ^ 2 - 1) + (X 3 ^ 2 - 1)) +
      C (1 / 2 : ℂ) * (X 0 ^ 3 - 3 * X 0) *
        ((X 1 ^ 2 - 1) + (X 2 ^ 2 - 1) + (X 3 ^ 2 - 1)) : MvPolynomial (Fin 4) ℂ) =
    C (59 / 8 : ℂ) * hermiteFactor 0 1 +
      C (27 / 8 : ℂ) * hermiteFactor 0 3 +
      C (1 / 4 : ℂ) * hermiteFactor 0 5 +
      C (3 / 2 : ℂ) * (hermiteFactor 0 1 * hermiteFactor 1 2) +
      C (3 / 2 : ℂ) * (hermiteFactor 0 1 * hermiteFactor 2 2) +
      C (3 / 2 : ℂ) * (hermiteFactor 0 1 * hermiteFactor 3 2) +
      C (1 / 2 : ℂ) * (hermiteFactor 0 3 * hermiteFactor 1 2) +
      C (1 / 2 : ℂ) * (hermiteFactor 0 3 * hermiteFactor 2 2) +
      C (1 / 2 : ℂ) * (hermiteFactor 0 3 * hermiteFactor 3 2) := by
  simp only [oddHermiteFactor_one, oddHermiteFactor_two, oddHermiteFactor_three,
    oddHermiteFactor_five]
  ring

private theorem oddInner_zero (b : Fin 4 →₀ ℕ) (hb : oidx 0 1 ≠ b) :
    inner ℂ (pgLp (hermiteMv (oidx 0 1))) (pgLp (hermiteMv b)) = 0 := by
  rw [inner_pgLp_hermiteMv]
  have hex : ∃ i, (oidx 0 1) i ≠ b i := by
    by_contra hcon
    push_neg at hcon
    exact hb (Finsupp.ext hcon)
  obtain ⟨i, hi⟩ := hex
  rw [Complex.ofReal_eq_zero]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hermiteInner_eq, if_neg hi])

set_option maxHeartbeats 1000000 in
-- The Hermite expansion of the odd seed column needs a larger elaboration budget.
/-- The odd first Hermite seed `X₀` has unit-Hamiltonian expectation `59/8`. -/
theorem unitMomCont_oddSeed_expectation :
    (inner ℂ (pgLp (hermiteMv (oidx 0 1)))
      (unitMomCont.innerHam
        ⟨pgLp (hermiteMv (oidx 0 1)), pgLp_mem_core _⟩)).re =
      (59 / 8 : ℝ) * ‖pgLp (hermiteMv (oidx 0 1))‖ ^ 2 := by
  have hX0 : (X 0 : MvPolynomial (Fin 4) ℂ) = hermiteMv (oidx 0 1) := by
    rw [← oddHermiteFactor_one 0, ← oddHermiteMv_single 0 1]
  rw [← hX0, unitMomCont_oddSeed_column]
  let Q : MvPolynomial (Fin 4) ℂ :=
    C (59 / 8 : ℂ) * hermiteMv (oidx 0 1) +
      C (27 / 8 : ℂ) * hermiteMv (oidx 0 3) +
      C (1 / 4 : ℂ) * hermiteMv (oidx 0 5) +
      C (3 / 2 : ℂ) * hermiteMv (oidx 0 1 + oidx 1 2) +
      C (3 / 2 : ℂ) * hermiteMv (oidx 0 1 + oidx 2 2) +
      C (3 / 2 : ℂ) * hermiteMv (oidx 0 1 + oidx 3 2) +
      C (1 / 2 : ℂ) * hermiteMv (oidx 0 3 + oidx 1 2) +
      C (1 / 2 : ℂ) * hermiteMv (oidx 0 3 + oidx 2 2) +
      C (1 / 2 : ℂ) * hermiteMv (oidx 0 3 + oidx 3 2)
  have hR :
      (C (59 / 8 : ℂ) * X 0 +
        C (27 / 8 : ℂ) * (X 0 ^ 3 - 3 * X 0) +
        C (1 / 4 : ℂ) * (X 0 ^ 5 - 10 * X 0 ^ 3 + 15 * X 0) +
        C (3 / 2 : ℂ) * X 0 * ((X 1 ^ 2 - 1) + (X 2 ^ 2 - 1) + (X 3 ^ 2 - 1)) +
        C (1 / 2 : ℂ) * (X 0 ^ 3 - 3 * X 0) *
          ((X 1 ^ 2 - 1) + (X 2 ^ 2 - 1) + (X 3 ^ 2 - 1)) :
            MvPolynomial (Fin 4) ℂ) = Q := by
    rw [oddSeed_poly_decomp]
    simp only [← oddHermiteMv_pair 0 1 (by decide : (0 : Fin 4) ≠ 1) 1 2,
      ← oddHermiteMv_pair 0 2 (by decide : (0 : Fin 4) ≠ 2) 1 2,
      ← oddHermiteMv_pair 0 3 (by decide : (0 : Fin 4) ≠ 3) 1 2,
      ← oddHermiteMv_pair 0 1 (by decide : (0 : Fin 4) ≠ 1) 3 2,
      ← oddHermiteMv_pair 0 2 (by decide : (0 : Fin 4) ≠ 2) 3 2,
      ← oddHermiteMv_pair 0 3 (by decide : (0 : Fin 4) ≠ 3) 3 2]
    simp only [← oddHermiteMv_single 0 1, ← oddHermiteMv_single 0 3,
      ← oddHermiteMv_single 0 5, Q]
  rw [hR, hX0]
  have hself : inner ℂ (pgLp (hermiteMv (oidx 0 1)))
      (pgLp (hermiteMv (oidx 0 1))) =
      ((‖pgLp (hermiteMv (oidx 0 1))‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_pow]
    exact inner_self_eq_norm_sq_to_K (x := pgLp (hermiteMv (oidx 0 1)))
  have hz03 : oidx 0 1 ≠ oidx 0 3 := by
    intro h
    have h0 := congrArg (fun f : Fin 4 →₀ ℕ => f 0) h
    simp [oidx] at h0
  have hz05 : oidx 0 1 ≠ oidx 0 5 := by
    intro h
    have h0 := congrArg (fun f : Fin 4 →₀ ℕ => f 0) h
    simp [oidx] at h0
  have hz11 : oidx 0 1 ≠ oidx 0 1 + oidx 1 2 := by
    intro h
    have h1 := congrArg (fun f : Fin 4 →₀ ℕ => f 1) h
    simp [oidx] at h1
  have hz12 : oidx 0 1 ≠ oidx 0 1 + oidx 2 2 := by
    intro h
    have h2 := congrArg (fun f : Fin 4 →₀ ℕ => f 2) h
    simp [oidx] at h2
  have hz13 : oidx 0 1 ≠ oidx 0 1 + oidx 3 2 := by
    intro h
    have h3 := congrArg (fun f : Fin 4 →₀ ℕ => f 3) h
    simp [oidx] at h3
  have hz31 : oidx 0 1 ≠ oidx 0 3 + oidx 1 2 := by
    intro h
    have h0 := congrArg (fun f : Fin 4 →₀ ℕ => f 0) h
    simp [oidx] at h0
  have hz32 : oidx 0 1 ≠ oidx 0 3 + oidx 2 2 := by
    intro h
    have h0 := congrArg (fun f : Fin 4 →₀ ℕ => f 0) h
    simp [oidx] at h0
  have hz33 : oidx 0 1 ≠ oidx 0 3 + oidx 3 2 := by
    intro h
    have h0 := congrArg (fun f : Fin 4 →₀ ℕ => f 0) h
    simp [oidx] at h0
  have hin : inner ℂ (pgLp (hermiteMv (oidx 0 1))) (pgLp Q) =
      (((59 / 8 : ℝ) * ‖pgLp (hermiteMv (oidx 0 1))‖ ^ 2 : ℝ) : ℂ) := by
    change inner ℂ (pgLp (hermiteMv (oidx 0 1))) (pgMap Q) = _
    simp only [Q, ← smul_eq_C_mul, map_add, map_smul, inner_add_right, inner_smul_right,
      HermiteProductCore.pgMap_apply]
    rw [hself, oddInner_zero (oidx 0 3) hz03, oddInner_zero (oidx 0 5) hz05,
      oddInner_zero (oidx 0 1 + oidx 1 2) hz11,
      oddInner_zero (oidx 0 1 + oidx 2 2) hz12,
      oddInner_zero (oidx 0 1 + oidx 3 2) hz13,
      oddInner_zero (oidx 0 3 + oidx 1 2) hz31,
      oddInner_zero (oidx 0 3 + oidx 2 2) hz32,
      oddInner_zero (oidx 0 3 + oidx 3 2) hz33]
    push_cast
    ring
  rw [hin]
  exact Complex.ofReal_re _

/-- Real expectation of the unit inner Hamiltonian on a core vector. -/
def unitCoreEnergy (ψ : polyGaussCore (d := 4)) : ℝ :=
  (inner ℂ (ψ : L2d 4) (Model.innerHam unitMomCont ψ)).re

/-- Unit-vector energies in a core trial set. -/
def unitCoreEnergies (S : Set (polyGaussCore (d := 4))) : Set ℝ :=
  unitCoreEnergy '' {ψ | ψ ∈ S ∧ ‖(ψ : L2d 4)‖ = 1}

/-- The field-odd subspace of the Gaussian core. -/
def fieldOddSet : Set (polyGaussCore (d := 4)) :=
  {ψ | fieldParity ψ = -ψ}

private theorem unitCoreEnergy_smul (c : ℂ) (ψ : polyGaussCore (d := 4)) :
    unitCoreEnergy (c • ψ) = Complex.normSq c * unitCoreEnergy ψ := by
  unfold unitCoreEnergy
  have hH : Model.innerHam unitMomCont (c • ψ) =
      c • Model.innerHam unitMomCont ψ := (Model.innerHam unitMomCont).map_smul c ψ
  rw [hH]
  change (inner ℂ (c • (ψ : L2d 4))
    (c • (Model.innerHam unitMomCont ψ : L2d 4))).re = _
  rw [inner_smul_left, inner_smul_right, ← mul_assoc,
    ← Complex.normSq_eq_conj_mul_self]
  simp [Complex.mul_re]

private theorem unitCoreEnergy_oddSeed :
    unitCoreEnergy ⟨hermiteMvLp (oidx 0 1), hermiteMvLp_mem_core _⟩ = 59 / 8 := by
  let a : Fin 4 →₀ ℕ := oidx 0 1
  let raw : polyGaussCore (d := 4) :=
    ⟨pgLp (hermiteMv a), pgLp_mem_core (hermiteMv a)⟩
  let c : ℂ := ((hermiteMvNorm a : ℝ) : ℂ)⁻¹
  have hnorm1 : ‖hermiteMvLp (d := 4) a‖ ^ 2 = 1 := by
    have hinner1 : inner ℂ (hermiteMvLp (d := 4) a) (hermiteMvLp (d := 4) a) = 1 := by
      simpa using inner_hermiteMvLp (d := 4) a a
    have h := inner_self_eq_norm_sq (𝕜 := ℂ) (x := hermiteMvLp (d := 4) a)
    rw [hinner1] at h
    simpa using h.symm
  have hnorm_eq : ‖hermiteMvLp (d := 4) a‖ = 1 := by
    nlinarith [norm_nonneg (hermiteMvLp (d := 4) a)]
  have hLp : (⟨hermiteMvLp a, hermiteMvLp_mem_core a⟩ : polyGaussCore (d := 4)) =
      c • raw := by
    apply Subtype.ext
    change hermiteMvLp a = c • pgLp (hermiteMv a)
    rfl
  have hraw_norm : ‖(raw : L2d 4)‖ = hermiteMvNorm a := by
    change ‖pgLp (hermiteMv a)‖ = hermiteMvNorm a
    rw [pgLp_hermiteMv_eq a, norm_smul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (hermiteMvNorm_pos a), hnorm_eq, mul_one]
  have hnormc : Complex.normSq c * ‖(raw : L2d 4)‖ ^ 2 = 1 := by
    have hcraw : ‖hermiteMvLp (d := 4) a‖ ^ 2 =
        ‖c‖ ^ 2 * ‖(raw : L2d 4)‖ ^ 2 := by
      conv_lhs => rw [show hermiteMvLp a = c • (raw : L2d 4) from by
        change hermiteMvLp a = c • pgLp (hermiteMv a); rfl]
      rw [norm_smul, mul_pow]
    rw [Complex.normSq_eq_norm_sq, ← hcraw, hnorm1]
  have hraw_energy : unitCoreEnergy raw =
      (59 / 8) * ‖(raw : L2d 4)‖ ^ 2 := by
    change (inner ℂ (pgLp (hermiteMv a))
      (unitMomCont.innerHam
        ⟨pgLp (hermiteMv a), pgLp_mem_core _⟩)).re =
        (59 / 8) * ‖pgLp (hermiteMv a)‖ ^ 2
    simpa [a] using unitMomCont_oddSeed_expectation
  rw [hLp, unitCoreEnergy_smul c raw, hraw_energy]
  have hcomm : Complex.normSq c * ((59 / 8) * ‖(raw : L2d 4)‖ ^ 2) =
      (59 / 8) * (Complex.normSq c * ‖(raw : L2d 4)‖ ^ 2) := by ring
  rw [hcomm, hnormc, mul_one]

private theorem fieldOdd_oddSeed :
    fieldParity ⟨hermiteMvLp (oidx 0 1), hermiteMvLp_mem_core _⟩ =
      -⟨hermiteMvLp (oidx 0 1), hermiteMvLp_mem_core _⟩ := by
  apply Subtype.ext
  change (fieldParity ⟨hermiteMvLp (oidx 0 1), hermiteMvLp_mem_core _⟩ : L2d 4) =
    -hermiteMvLp (oidx 0 1)
  rw [← fieldParityL2_extends ⟨hermiteMvLp (oidx 0 1), hermiteMvLp_mem_core _⟩]
  change fieldParityL2 (hermiteMvLp (oidx 0 1)) = -hermiteMvLp (oidx 0 1)
  rw [fieldParityL2_hermiteMvLp (oidx 0 1)]
  simp [oidx]

/-- **Seeded Ritz bracket.**  On a sector `D` with energy floor `floor`, a Ritz trial set
`S ⊆ D` with a unit seed of energy at most `Eseed` has infimum `Eritz` within `Eseed - floor`
of the sector infimum `E`. -/
theorem phi4_seeded_ritz_error {D S : Set (polyGaussCore (d := 4))}
    {floor Eseed E Eritz : ℝ} {seed : polyGaussCore (d := 4)}
    (hS : S ⊆ D)
    (hfloor : ∀ ψ : polyGaussCore (d := 4), ψ ∈ D →
      floor * ‖(ψ : L2d 4)‖ ^ 2 ≤ unitCoreEnergy ψ)
    (hE : IsGLB (unitCoreEnergies D) E)
    (hritz : IsGLB (unitCoreEnergies S) Eritz)
    (hseedS : seed ∈ S) (hnorm : ‖(seed : L2d 4)‖ = 1)
    (hseed : unitCoreEnergy seed ≤ Eseed) :
    floor ≤ E ∧ E ≤ Eritz ∧ |Eritz - E| ≤ Eseed - floor := by
  have hl : floor ≤ E := hE.2 (by
    rintro _ ⟨ψ, ⟨hψ, hnormψ⟩, rfl⟩
    simpa only [hnormψ, one_pow, mul_one] using hfloor ψ hψ)
  have le_ritz : E ≤ Eritz := hritz.2 (by
    rintro _ ⟨ψ, ⟨hψ, hnormψ⟩, rfl⟩
    exact hE.1 ⟨ψ, ⟨hS hψ, hnormψ⟩, rfl⟩)
  have hu : Eritz ≤ unitCoreEnergy seed := hritz.1 ⟨seed, ⟨hseedS, hnorm⟩, rfl⟩
  refine ⟨hl, le_ritz, ?_⟩
  rw [abs_of_nonneg (sub_nonneg.mpr le_ritz)]
  linarith

/-- **Odd unit seeded Ritz bracket.**  The field-odd unit sector has floor `39/64` and the
normalized first odd Hermite seed `X₀` has energy `59/8`. -/
theorem phi4_seeded_ritz_error_odd {S : Set (polyGaussCore (d := 4))} {E Eritz : ℝ}
    (hS : S ⊆ fieldOddSet)
    (hE : IsGLB (unitCoreEnergies fieldOddSet) E)
    (hritz : IsGLB (unitCoreEnergies S) Eritz)
    (hseedS : (⟨hermiteMvLp (oidx 0 1), hermiteMvLp_mem_core _⟩ :
      polyGaussCore (d := 4)) ∈ S) :
    (39 / 64 : ℝ) ≤ E ∧ E ≤ Eritz ∧
      |Eritz - E| ≤ (59 / 8 : ℝ) - 39 / 64 := by
  have hfloor : ∀ ψ : polyGaussCore (d := 4), ψ ∈ fieldOddSet →
      (39 / 64 : ℝ) * ‖(ψ : L2d 4)‖ ^ 2 ≤ unitCoreEnergy ψ := by
    intro ψ hψ
    exact unitMomCont_inner_gap_odd ψ hψ
  have hnorm : ‖((⟨hermiteMvLp (oidx 0 1), hermiteMvLp_mem_core _⟩ :
      polyGaussCore (d := 4)) : L2d 4)‖ = 1 := by
    change ‖hermiteMvLp (d := 4) (oidx 0 1)‖ = 1
    have hinner1 : inner ℂ (hermiteMvLp (d := 4) (oidx 0 1))
        (hermiteMvLp (d := 4) (oidx 0 1)) = 1 := by
      simpa using inner_hermiteMvLp (d := 4) (oidx 0 1) (oidx 0 1)
    have h := inner_self_eq_norm_sq (𝕜 := ℂ) (x := hermiteMvLp (d := 4) (oidx 0 1))
    rw [hinner1] at h
    have hsq : ‖hermiteMvLp (d := 4) (oidx 0 1)‖ ^ 2 = 1 := by
      simpa using h.symm
    nlinarith [norm_nonneg (hermiteMvLp (d := 4) (oidx 0 1))]
  have hseedE : unitCoreEnergy
      ⟨hermiteMvLp (oidx 0 1), hermiteMvLp_mem_core _⟩ ≤ (59 / 8 : ℝ) := by
    rw [unitCoreEnergy_oddSeed]
  exact phi4_seeded_ritz_error hS hfloor hE hritz hseedS hnorm hseedE

private theorem inner_hermiteMv_eq_zero (a b : Fin 4 →₀ ℕ) (h : a ≠ b) :
    inner ℂ (pgLp (hermiteMv a)) (pgLp (hermiteMv b)) = 0 := by
  rw [inner_pgLp_hermiteMv]
  have hex : ∃ i, a i ≠ b i := by
    by_contra hcon
    push_neg at hcon
    exact h (Finsupp.ext hcon)
  obtain ⟨i, hi⟩ := hex
  rw [Complex.ofReal_eq_zero]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hermiteInner_eq, if_neg hi])

set_option maxHeartbeats 1000000 in
-- The Hermite expansion of the vacuum column needs a larger elaboration budget.
/-- The vacuum `1` has unit-Hamiltonian expectation `17/8`. -/
theorem unitMomCont_vacuum_expectation :
    (inner ℂ (pgLp (hermiteMv (0 : Fin 4 →₀ ℕ)))
      (unitMomCont.innerHam
        ⟨pgLp (hermiteMv (0 : Fin 4 →₀ ℕ)), pgLp_mem_core _⟩)).re =
      (17 / 8 : ℝ) * ‖pgLp (hermiteMv (0 : Fin 4 →₀ ℕ))‖ ^ 2 := by
  have h1 : (1 : MvPolynomial (Fin 4) ℂ) = hermiteMv (0 : Fin 4 →₀ ℕ) :=
    (hermiteMv_zero (d := 4)).symm
  rw [← h1, unitMomCont_vacuum_column]
  let Q : MvPolynomial (Fin 4) ℂ :=
    C (17 / 8 : ℂ) * hermiteMv (0 : Fin 4 →₀ ℕ) +
      C (19 / 8 : ℂ) * hermiteMv (oidx 0 2) +
      C (1 / 4 : ℂ) * hermiteMv (oidx 0 4) +
      C (1 / 2 : ℂ) * hermiteMv (oidx 1 2) +
      C (1 / 2 : ℂ) * hermiteMv (oidx 2 2) +
      C (1 / 2 : ℂ) * hermiteMv (oidx 3 2) +
      C (1 / 2 : ℂ) * hermiteMv (oidx 0 2 + oidx 1 2) +
      C (1 / 2 : ℂ) * hermiteMv (oidx 0 2 + oidx 2 2) +
      C (1 / 2 : ℂ) * hermiteMv (oidx 0 2 + oidx 3 2)
  have hR :
      (C (17 / 8 : ℂ) + C (19 / 8 : ℂ) * (X 0 ^ 2 - 1) +
        C (1 / 4 : ℂ) * (X 0 ^ 4 - 6 * X 0 ^ 2 + 3) +
        C (1 / 2 : ℂ) * ((X 1 ^ 2 - 1) + (X 2 ^ 2 - 1) + (X 3 ^ 2 - 1)) +
        C (1 / 2 : ℂ) * (X 0 ^ 2 - 1) *
          ((X 1 ^ 2 - 1) + (X 2 ^ 2 - 1) + (X 3 ^ 2 - 1)) :
            MvPolynomial (Fin 4) ℂ) = Q := by
    have hfac :
        (C (17 / 8 : ℂ) + C (19 / 8 : ℂ) * (X 0 ^ 2 - 1) +
          C (1 / 4 : ℂ) * (X 0 ^ 4 - 6 * X 0 ^ 2 + 3) +
          C (1 / 2 : ℂ) * ((X 1 ^ 2 - 1) + (X 2 ^ 2 - 1) + (X 3 ^ 2 - 1)) +
          C (1 / 2 : ℂ) * (X 0 ^ 2 - 1) *
            ((X 1 ^ 2 - 1) + (X 2 ^ 2 - 1) + (X 3 ^ 2 - 1)) :
              MvPolynomial (Fin 4) ℂ) =
        C (17 / 8 : ℂ) * 1 + C (19 / 8 : ℂ) * hermiteFactor 0 2 +
          C (1 / 4 : ℂ) * hermiteFactor 0 4 +
          C (1 / 2 : ℂ) * hermiteFactor 1 2 +
          C (1 / 2 : ℂ) * hermiteFactor 2 2 +
          C (1 / 2 : ℂ) * hermiteFactor 3 2 +
          C (1 / 2 : ℂ) * (hermiteFactor 0 2 * hermiteFactor 1 2) +
          C (1 / 2 : ℂ) * (hermiteFactor 0 2 * hermiteFactor 2 2) +
          C (1 / 2 : ℂ) * (hermiteFactor 0 2 * hermiteFactor 3 2) := by
      simp only [oddHermiteFactor_two, oddHermiteFactor_four]
      ring
    rw [hfac]
    dsimp only [Q]
    simp only [← hermiteMv_zero]
    simp only [← oddHermiteMv_pair 0 1 (by decide : (0 : Fin 4) ≠ 1) 2 2,
      ← oddHermiteMv_pair 0 2 (by decide : (0 : Fin 4) ≠ 2) 2 2,
      ← oddHermiteMv_pair 0 3 (by decide : (0 : Fin 4) ≠ 3) 2 2]
    simp only [← oddHermiteMv_single 0 2, ← oddHermiteMv_single 0 4,
      ← oddHermiteMv_single 1 2, ← oddHermiteMv_single 2 2,
      ← oddHermiteMv_single 3 2]
  rw [hR, h1]
  have hself : inner ℂ (pgLp (hermiteMv (0 : Fin 4 →₀ ℕ)))
      (pgLp (hermiteMv (0 : Fin 4 →₀ ℕ))) =
      ((‖pgLp (hermiteMv (0 : Fin 4 →₀ ℕ))‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_pow]
    exact inner_self_eq_norm_sq_to_K (x := pgLp (hermiteMv (0 : Fin 4 →₀ ℕ)))
  have hz02 : (0 : Fin 4 →₀ ℕ) ≠ oidx 0 2 := by
    intro h
    have h0 := congrArg (fun f : Fin 4 →₀ ℕ => f 0) h
    simp [oidx] at h0
  have hz04 : (0 : Fin 4 →₀ ℕ) ≠ oidx 0 4 := by
    intro h
    have h0 := congrArg (fun f : Fin 4 →₀ ℕ => f 0) h
    simp [oidx] at h0
  have hz12 : (0 : Fin 4 →₀ ℕ) ≠ oidx 1 2 := by
    intro h
    have h1 := congrArg (fun f : Fin 4 →₀ ℕ => f 1) h
    simp [oidx] at h1
  have hz22 : (0 : Fin 4 →₀ ℕ) ≠ oidx 2 2 := by
    intro h
    have h2 := congrArg (fun f : Fin 4 →₀ ℕ => f 2) h
    simp [oidx] at h2
  have hz32 : (0 : Fin 4 →₀ ℕ) ≠ oidx 3 2 := by
    intro h
    have h3 := congrArg (fun f : Fin 4 →₀ ℕ => f 3) h
    simp [oidx] at h3
  have hzp1 : (0 : Fin 4 →₀ ℕ) ≠ oidx 0 2 + oidx 1 2 := by
    intro h
    have h0 := congrArg (fun f : Fin 4 →₀ ℕ => f 0) h
    simp [oidx] at h0
  have hzp2 : (0 : Fin 4 →₀ ℕ) ≠ oidx 0 2 + oidx 2 2 := by
    intro h
    have h0 := congrArg (fun f : Fin 4 →₀ ℕ => f 0) h
    simp [oidx] at h0
  have hzp3 : (0 : Fin 4 →₀ ℕ) ≠ oidx 0 2 + oidx 3 2 := by
    intro h
    have h0 := congrArg (fun f : Fin 4 →₀ ℕ => f 0) h
    simp [oidx] at h0
  have hin : inner ℂ (pgLp (hermiteMv (0 : Fin 4 →₀ ℕ))) (pgLp Q) =
      (((17 / 8 : ℝ) * ‖pgLp (hermiteMv (0 : Fin 4 →₀ ℕ))‖ ^ 2 : ℝ) : ℂ) := by
    change inner ℂ (pgLp (hermiteMv (0 : Fin 4 →₀ ℕ))) (pgMap Q) = _
    simp only [Q, ← smul_eq_C_mul, map_add, map_smul, inner_add_right, inner_smul_right,
      HermiteProductCore.pgMap_apply]
    rw [hself,
      inner_hermiteMv_eq_zero 0 (oidx 0 2) hz02,
      inner_hermiteMv_eq_zero 0 (oidx 0 4) hz04,
      inner_hermiteMv_eq_zero 0 (oidx 1 2) hz12,
      inner_hermiteMv_eq_zero 0 (oidx 2 2) hz22,
      inner_hermiteMv_eq_zero 0 (oidx 3 2) hz32,
      inner_hermiteMv_eq_zero 0 (oidx 0 2 + oidx 1 2) hzp1,
      inner_hermiteMv_eq_zero 0 (oidx 0 2 + oidx 2 2) hzp2,
      inner_hermiteMv_eq_zero 0 (oidx 0 2 + oidx 3 2) hzp3]
    push_cast
    ring
  rw [hin]
  exact Complex.ofReal_re _

private theorem hermiteMvLp_norm_one (a : Fin 4 →₀ ℕ) :
    ‖hermiteMvLp (d := 4) a‖ = 1 := by
  have hinner1 : inner ℂ (hermiteMvLp (d := 4) a) (hermiteMvLp (d := 4) a) = 1 := by
    simpa using inner_hermiteMvLp (d := 4) a a
  have h := inner_self_eq_norm_sq (𝕜 := ℂ) (x := hermiteMvLp (d := 4) a)
  rw [hinner1] at h
  have hsq : ‖hermiteMvLp (d := 4) a‖ ^ 2 = 1 := by simpa using h.symm
  nlinarith [norm_nonneg (hermiteMvLp (d := 4) a)]

private theorem unitCoreEnergy_vacuum :
    unitCoreEnergy ⟨hermiteMvLp (0 : Fin 4 →₀ ℕ), hermiteMvLp_mem_core _⟩ = 17 / 8 := by
  let a : Fin 4 →₀ ℕ := 0
  let raw : polyGaussCore (d := 4) :=
    ⟨pgLp (hermiteMv a), pgLp_mem_core (hermiteMv a)⟩
  let c : ℂ := ((hermiteMvNorm a : ℝ) : ℂ)⁻¹
  have hnorm1sq : ‖hermiteMvLp (d := 4) a‖ ^ 2 = 1 := by
    rw [hermiteMvLp_norm_one a, one_pow]
  have hLp : (⟨hermiteMvLp a, hermiteMvLp_mem_core a⟩ : polyGaussCore (d := 4)) =
      c • raw := by
    apply Subtype.ext
    change hermiteMvLp a = c • pgLp (hermiteMv a)
    rfl
  have hraw_norm : ‖(raw : L2d 4)‖ = hermiteMvNorm a := by
    change ‖pgLp (hermiteMv a)‖ = hermiteMvNorm a
    rw [pgLp_hermiteMv_eq a, norm_smul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (hermiteMvNorm_pos a),
      hermiteMvLp_norm_one a, mul_one]
  have hnormc : Complex.normSq c * ‖(raw : L2d 4)‖ ^ 2 = 1 := by
    have hcraw : ‖hermiteMvLp (d := 4) a‖ ^ 2 =
        ‖c‖ ^ 2 * ‖(raw : L2d 4)‖ ^ 2 := by
      conv_lhs => rw [show hermiteMvLp a = c • (raw : L2d 4) from by
        change hermiteMvLp a = c • pgLp (hermiteMv a); rfl]
      rw [norm_smul, mul_pow]
    rw [Complex.normSq_eq_norm_sq, ← hcraw, hnorm1sq]
  have hraw_energy : unitCoreEnergy raw =
      (17 / 8) * ‖(raw : L2d 4)‖ ^ 2 := by
    change (inner ℂ (pgLp (hermiteMv a))
      (unitMomCont.innerHam
        ⟨pgLp (hermiteMv a), pgLp_mem_core _⟩)).re =
        (17 / 8) * ‖pgLp (hermiteMv a)‖ ^ 2
    simpa [a] using unitMomCont_vacuum_expectation
  rw [hLp, unitCoreEnergy_smul c raw, hraw_energy]
  have hcomm : Complex.normSq c * ((17 / 8) * ‖(raw : L2d 4)‖ ^ 2) =
      (17 / 8) * (Complex.normSq c * ‖(raw : L2d 4)‖ ^ 2) := by ring
  rw [hcomm, hnormc, mul_one]

/-- **Vacuum seeded Ritz bracket.**  The core has floor `7/64`, and the normalized vacuum
has unit-Hamiltonian expectation `17/8`. -/
theorem phi4_seeded_ritz_error_vacuum {S : Set (polyGaussCore (d := 4))} {E Eritz : ℝ}
    (hE : IsGLB (unitCoreEnergies Set.univ) E)
    (hritz : IsGLB (unitCoreEnergies S) Eritz)
    (hseedS : (⟨hermiteMvLp (0 : Fin 4 →₀ ℕ), hermiteMvLp_mem_core _⟩ :
      polyGaussCore (d := 4)) ∈ S) :
    (7 / 64 : ℝ) ≤ E ∧ E ≤ Eritz ∧
      |Eritz - E| ≤ (17 / 8 : ℝ) - 7 / 64 := by
  have hfloor : ∀ ψ : polyGaussCore (d := 4), ψ ∈ Set.univ →
      (7 / 64 : ℝ) * ‖(ψ : L2d 4)‖ ^ 2 ≤ unitCoreEnergy ψ := by
    intro ψ _
    exact unitMomCont_inner_gap ψ
  have hnorm : ‖((⟨hermiteMvLp (0 : Fin 4 →₀ ℕ), hermiteMvLp_mem_core _⟩ :
      polyGaussCore (d := 4)) : L2d 4)‖ = 1 := by
    change ‖hermiteMvLp (d := 4) (0 : Fin 4 →₀ ℕ)‖ = 1
    exact hermiteMvLp_norm_one _
  have hseedE : unitCoreEnergy
      ⟨hermiteMvLp (0 : Fin 4 →₀ ℕ), hermiteMvLp_mem_core _⟩ ≤ (17 / 8 : ℝ) := by
    rw [unitCoreEnergy_vacuum]
  exact phi4_seeded_ritz_error (Set.subset_univ S) hfloor hE hritz hseedS hnorm hseedE

end

end BookProof.Phi4
