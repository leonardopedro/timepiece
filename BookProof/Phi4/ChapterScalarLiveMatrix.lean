import BookProof.Phi4.ChapterScalarLiveMatrixPrelude

/-! ## W3 image-mismatch certificate for the `c2` and `c8` cells -/

namespace BookProof.Phi4.LiveMatrix

open BookProof.ModeQuadratic
open BookProof.HermiteCore BookProof.HermiteProductCore BookProof.HermiteProductBasis
open BookProof.YangMillsHermite
open BookProof.Phi4
open MvPolynomial
open Matrix

open BookProof.ModeQuadratic
open BookProof.HermiteCore BookProof.HermiteProductCore BookProof.HermiteProductBasis
open BookProof.YangMillsHermite
open BookProof.Phi4
open MvPolynomial
open Matrix

abbrev Occ := Fin 4 → ℕ

def occF (a b c d : ℕ) : Occ := ![a, b, c, d]

noncomputable def toF (a : Occ) : Fin 4 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm a

lemma toF_occF (a b c d : ℕ) : toF (occF a b c d) = occ4 a b c d := rfl

def incN (a : Occ) (i : Fin 4) (n : ℕ) : Occ :=
  Function.update a i (a i + n)

def decN (a : Occ) (i : Fin 4) (n : ℕ) : Occ :=
  Function.update a i (a i - n)

def add2 (a : Occ) (i : Fin 4) : Occ := incN a i 2
def sub2 (a : Occ) (i : Fin 4) : Occ := decN a i 2

def lop2Terms (t : ℚ) (i : Fin 4) (a : Occ) : List (Occ × ℚ) :=
  [ (add2 a i, 1),
    (a, t * ((a i : ℚ) + 1) + t * (a i : ℚ)),
    (sub2 a i, t * t * (a i : ℚ) * ((a i - 1 : ℕ) : ℚ)) ]

lemma toF_incN (a : Occ) (i : Fin 4) (n : ℕ) :
    toF (incN a i n) = toF a + Finsupp.single i n := by
  ext j
  by_cases h : j = i
  · subst h
    simp [toF, incN, Finsupp.equivFunOnFinite]
  · simp [toF, incN, Function.update, h, Finsupp.equivFunOnFinite]

lemma toF_decN (a : Occ) (i : Fin 4) (n : ℕ) :
    toF (decN a i n) = toF a - Finsupp.single i n := by
  ext j
  by_cases h : j = i
  · subst h
    simp [toF, decN, Finsupp.equivFunOnFinite]
  · simp [toF, decN, Function.update, h, Finsupp.equivFunOnFinite]

lemma toF_add2 (a : Occ) (i : Fin 4) :
    toF (add2 a i) = toF a + Finsupp.single i 2 := by
  simpa [add2] using toF_incN a i 2

lemma toF_sub2 (a : Occ) (i : Fin 4) :
    toF (sub2 a i) = toF a - Finsupp.single i 2 := by
  simpa [sub2] using toF_decN a i 2


noncomputable def sumTerms (terms : List (Occ × ℚ)) :
    MvPolynomial (Fin 4) ℂ :=
  List.sum (terms.map (fun x => (x.2 : ℂ) • hermiteMv (toF x.1)))

lemma lop2_hermiteMv (t : ℚ) (i : Fin 4) (a : Occ) :
    lop (t : ℂ) i (lop (t : ℂ) i (hermiteMv (toF a))) =
      sumTerms (lop2Terms t i a) := by
  rw [BookProof.ModeQuadratic.lop_lop_hermiteMv]
  simp only [sumTerms, lop2Terms, toF_add2, toF_sub2, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, add_zero]
  have hix : (toF a) i = a i := by simp [toF, Finsupp.equivFunOnFinite]
  rw [hix]
  push_cast
  simp only [one_smul, add_assoc]

lemma sumTerms_cons (x : Occ × ℚ) (xs : List (Occ × ℚ)) :
    sumTerms (x :: xs) = (x.2 : ℂ) • hermiteMv (toF x.1) + sumTerms xs := by
  simp [sumTerms]

def x2m1Terms (i : Fin 4) (a : Occ) : List (Occ × ℚ) :=
  lop2Terms 1 i a ++ [(a, -1)]

def scaleTerms (c : ℚ) (terms : List (Occ × ℚ)) : List (Occ × ℚ) :=
  terms.map (fun x => (x.1, c * x.2))

def applyTerms (op : Occ → List (Occ × ℚ)) (terms : List (Occ × ℚ)) :
    List (Occ × ℚ) :=
  (terms.map (fun x => scaleTerms x.2 (op x.1))).flatten

lemma applyTerms_cons (op : Occ → List (Occ × ℚ)) (x : Occ × ℚ)
    (xs : List (Occ × ℚ)) :
    applyTerms op (x :: xs) = scaleTerms x.2 (op x.1) ++ applyTerms op xs := by
  simp [applyTerms]

def wallTerms (a : Occ) : List (Occ × ℚ) :=
  applyTerms (x2m1Terms 0) (x2m1Terms 0 a)

def crossTerms (i : Fin 4) (a : Occ) : List (Occ × ℚ) :=
  applyTerms (lop2Terms 1 i) (lop2Terms 1 0 a)

def hamTerms (a : Occ) : List (Occ × ℚ) :=
  scaleTerms (-(1 / 8)) (lop2Terms (-1) 0 a) ++
  scaleTerms (1 / 4) (wallTerms a) ++
  scaleTerms (1 / 2) (crossTerms 1 a ++ crossTerms 2 a ++ crossTerms 3 a)

lemma sumTerms_nil : sumTerms [] = 0 := rfl

lemma sumTerms_append (ts us : List (Occ × ℚ)) :
    sumTerms (ts ++ us) = sumTerms ts + sumTerms us := by
  simp [sumTerms, List.map_append, List.sum_append]

lemma sumTerms_scaleTerms (c : ℚ) (ts : List (Occ × ℚ)) :
    sumTerms (scaleTerms c ts) = (c : ℂ) • sumTerms ts := by
  induction ts with
  | nil => simp [sumTerms, scaleTerms]
  | cons x xs ih =>
      simp only [scaleTerms, List.map_cons] at *
      rw [sumTerms_cons (x := (x.1, c * x.2)), sumTerms_cons, ih, smul_add]
      congr 1
      simp only [smul_smul]
      congr 1
      push_cast
      ring

lemma applyTerms_eval
    (T : MvPolynomial (Fin 4) ℂ →ₗ[ℂ] MvPolynomial (Fin 4) ℂ)
    (op : Occ → List (Occ × ℚ))
    (h : ∀ a, T (hermiteMv (toF a)) = sumTerms (op a))
    (terms : List (Occ × ℚ)) :
    T (sumTerms terms) = sumTerms (applyTerms op terms) := by
  induction terms with
  | nil => simp [sumTerms, applyTerms]
  | cons x xs ih =>
      rw [sumTerms_cons, map_add, map_smul, h x.1, ih, applyTerms_cons,
        sumTerms_append, ← sumTerms_scaleTerms x.2 (op x.1)]

noncomputable def x2Op (i : Fin 4) :
    MvPolynomial (Fin 4) ℂ →ₗ[ℂ] MvPolynomial (Fin 4) ℂ :=
  (lop (1 : ℂ) i).comp (lop (1 : ℂ) i)

noncomputable def x2m1Op (i : Fin 4) :
    MvPolynomial (Fin 4) ℂ →ₗ[ℂ] MvPolynomial (Fin 4) ℂ :=
  x2Op i - LinearMap.id

lemma x2Op_hermiteMv (i : Fin 4) (a : Occ) :
    x2Op i (hermiteMv (toF a)) = sumTerms (lop2Terms 1 i a) := by
  simpa [x2Op] using lop2_hermiteMv 1 i a

lemma x2m1Op_hermiteMv (i : Fin 4) (a : Occ) :
    x2m1Op i (hermiteMv (toF a)) = sumTerms (x2m1Terms i a) := by
  rw [x2m1Op, LinearMap.sub_apply, x2Op_hermiteMv]
  change sumTerms (lop2Terms 1 i a) - hermiteMv (toF a) = _
  rw [x2m1Terms, sumTerms_append]
  have hsingle : sumTerms [(a, -1)] = - hermiteMv (toF a) := by
    simp [sumTerms]
  rw [hsingle, sub_eq_add_neg]

lemma wall_eval (a : Occ) :
    x2m1Op 0 (x2m1Op 0 (hermiteMv (toF a))) = sumTerms (wallTerms a) := by
  rw [x2m1Op_hermiteMv]
  exact applyTerms_eval (x2m1Op 0) (x2m1Terms 0) (x2m1Op_hermiteMv 0) (x2m1Terms 0 a)

lemma cross_eval (i : Fin 4) (a : Occ) :
    x2Op i (x2Op 0 (hermiteMv (toF a))) = sumTerms (crossTerms i a) := by
  rw [x2Op_hermiteMv]
  exact applyTerms_eval (x2Op i) (lop2Terms 1 i) (x2Op_hermiteMv i) (lop2Terms 1 0 a)

lemma mulOp_X_eq_lop (i : Fin 4) :
    BookProof.YangMillsHermite.mulOp (X i) = lop (1 : ℂ) i := by
  refine LinearMap.ext fun p => ?_
  rw [BookProof.Phi4.coordinate_ladders]
  simp [lop]

lemma momOp_eq_lop (i : Fin 4) :
    momOp i = (Complex.I / 2) • lop (-1 : ℂ) i := by
  refine LinearMap.ext fun p => ?_
  rw [BookProof.Phi4.momentum_ladders]
  rw [lop]
  simp only [LinearMap.add_apply, LinearMap.smul_apply]
  rw [neg_smul, one_smul, sub_eq_add_neg]

lemma momOp_sq_hermiteMv (a : Occ) :
    momOp 0 (momOp 0 (hermiteMv (toF a))) =
      (-(1 / 4 : ℚ) : ℂ) •
        lop (-1 : ℂ) 0 (lop (-1 : ℂ) 0 (hermiteMv (toF a))) := by
  rw [momOp_eq_lop]
  change (Complex.I / 2) • lop (-1 : ℂ) 0
      ((Complex.I / 2) • lop (-1 : ℂ) 0 (hermiteMv (toF a))) = _
  rw [map_smul, smul_smul]
  have hcoef : Complex.I / 2 * (Complex.I / 2) = ((-(1 / 4 : ℚ) : ℂ)) := by
    have hI : Complex.I ^ 2 = (-1 : ℂ) := by simp
    calc Complex.I / 2 * (Complex.I / 2) = Complex.I ^ 2 / 4 := by ring
      _ = (-1 : ℂ) / 4 := by rw [hI]
      _ = ((-(1 / 4 : ℚ) : ℂ)) := by norm_num
  rw [hcoef]

lemma x2Op_apply (i : Fin 4) (p : MvPolynomial (Fin 4) ℂ) :
    x2Op i p = X i * (X i * p) := by
  simp only [x2Op, LinearMap.comp_apply]
  simp only [← mulOp_X_eq_lop i, BookProof.YangMillsHermite.mulOp_apply]

lemma x2m1Op_apply (p : MvPolynomial (Fin 4) ℂ) :
    x2m1Op 0 p = (X 0 ^ 2 - 1) * p := by
  simp only [x2m1Op, LinearMap.sub_apply, LinearMap.id_apply, x2Op_apply]
  rw [pow_two]
  ring

lemma cross_poly_eq (i : Fin 4) (p : MvPolynomial (Fin 4) ℂ) :
    (X i * X 0) * ((X i * X 0) * p) = x2Op i (x2Op 0 p) := by
  rw [x2Op_apply, x2Op_apply]
  ring

lemma phi4PolyHam_hermiteMv (a : Occ) :
    phi4PolyHam unitParams (hermiteMv (toF a)) = sumTerms (hamTerms a) := by
  rw [BookProof.Phi4.phi4PolyHam_apply]
  rw [momContModel_unitParams]
  simp only [Fin.sum_univ_one]
  have hmom : (unitMomCont.momentum (0 : Fin 1) : Fin 4) = 0 := rfl
  rw [hmom]
  rw [unitMomCont_forms]
  rw [momOp_sq_hermiteMv]
  -- wall term: convert C(1/2)*(X0^2-1)*((X0^2-1)*p)
  have hwall : (C (1 / 2 : ℂ) * (X 0 ^ 2 - 1) * ((X 0 ^ 2 - 1) * hermiteMv (toF a)))
      = (1 / 2 : ℂ) • (x2m1Op 0 (x2m1Op 0 (hermiteMv (toF a)))) := by
    rw [x2m1Op_apply, x2m1Op_apply]
    simp [MvPolynomial.smul_eq_C_mul, mul_assoc]
  rw [hwall]
  rw [wall_eval]
  have hcross1 : ((X 1 * X 0) * ((X 1 * X 0) * hermiteMv (toF a)))
      = sumTerms (crossTerms 1 a) := by rw [cross_poly_eq, cross_eval]
  have hcross2 : ((X 2 * X 0) * ((X 2 * X 0) * hermiteMv (toF a)))
      = sumTerms (crossTerms 2 a) := by rw [cross_poly_eq, cross_eval]
  have hcross3 : ((X 3 * X 0) * ((X 3 * X 0) * hermiteMv (toF a)))
      = sumTerms (crossTerms 3 a) := by rw [cross_poly_eq, cross_eval]
  rw [hcross1, hcross2, hcross3]
  have hlop2 : lop (-1 : ℂ) 0 (lop (-1 : ℂ) 0 (hermiteMv (toF a))) =
      sumTerms (lop2Terms (-1) 0 a) := by
    simpa using lop2_hermiteMv (-1 : ℚ) 0 a
  rw [hlop2]
  simp only [hamTerms, sumTerms_append, sumTerms_scaleTerms]
  simp only [smul_add, smul_smul]
  norm_num
  module

def factProd (a : Occ) : ℕ := ∏ i : Fin 4, (a i).factorial

lemma factProd_pos (a : Occ) : 0 < factProd a := by
  unfold factProd
  exact Finset.prod_pos fun i _ => Nat.factorial_pos (a i)

lemma toF_apply (a : Occ) (i : Fin 4) : (toF a) i = a i := by
  simp [toF, Finsupp.equivFunOnFinite]

lemma hermiteMvNorm_toF (a : Occ) :
    hermiteMvNorm (toF a) = (2 * Real.pi) * Real.sqrt (factProd a : ℝ) := by
  unfold hermiteMvNorm hermiteNorm factProd
  have hprod : (∏ i : Fin 4, (toF a i).factorial) = ∏ i : Fin 4, (a i).factorial := by
    simp [toF_apply]
  rw [← hprod]
  have hnonneg : ∀ i ∈ (Finset.univ : Finset (Fin 4)),
      0 ≤ ((toF a i).factorial : ℝ) * Real.sqrt (2 * Real.pi) := by
    intro i _
    positivity
  rw [← Real.sqrt_prod Finset.univ hnonneg]
  have hsplit : (∏ i : Fin 4, ((toF a i).factorial : ℝ) * Real.sqrt (2 * Real.pi)) =
      ((∏ i : Fin 4, (toF a i).factorial : ℕ) : ℝ) *
        (Real.sqrt (2 * Real.pi)) ^ 4 := by
    rw [Finset.prod_mul_distrib, Finset.prod_const]
    simp [Finset.card_univ]
  rw [hsplit, hprod]
  have hpi : 0 ≤ 2 * Real.pi := by positivity
  have hsqrt4 : Real.sqrt ((Real.sqrt (2 * Real.pi)) ^ 4) = 2 * Real.pi := by
    have hpow : (Real.sqrt (2 * Real.pi)) ^ 4 = ((2 * Real.pi) ^ 2) := by
      calc (Real.sqrt (2 * Real.pi)) ^ 4
          = ((Real.sqrt (2 * Real.pi)) ^ 2) ^ 2 := by ring
        _ = (2 * Real.pi) ^ 2 := by rw [Real.sq_sqrt hpi]
    rw [hpow, Real.sqrt_sq_eq_abs, abs_of_nonneg (by positivity)]
  rw [Real.sqrt_mul (by positivity), hsqrt4]
  ring

lemma hermiteMvNorm_ratio (a b : Occ) :
    hermiteMvNorm (toF b) / hermiteMvNorm (toF a) =
      Real.sqrt ((factProd b : ℝ) / (factProd a : ℝ)) := by
  rw [hermiteMvNorm_toF, hermiteMvNorm_toF]
  have ha : 0 < (factProd a : ℝ) := by exact_mod_cast factProd_pos a
  have hb : 0 ≤ (factProd b : ℝ) := by positivity
  have hpi : 2 * Real.pi ≠ 0 := by positivity
  have hFa : Real.sqrt (factProd a : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr ha)
  rw [Real.sqrt_div hb]
  field_simp [hpi, hFa]

noncomputable def actCoeff (a b : Occ) (c : ℚ) : ℂ :=
  (c : ℂ) * (((Real.sqrt ((factProd b : ℝ) / (factProd a : ℝ))) : ℂ))

noncomputable def normSumTerms (a : Occ) (terms : List (Occ × ℚ)) : L2d 4 :=
  List.sum (terms.map (fun x => actCoeff a x.1 x.2 • hermiteMvLp (toF x.1)))

lemma actCoeff_eq (a b : Occ) (c : ℚ) :
    actCoeff a b c =
      (c : ℂ) * (((hermiteMvNorm (toF b) : ℝ) : ℂ) /
        ((hermiteMvNorm (toF a) : ℝ) : ℂ)) := by
  have hr : Real.sqrt ((factProd b : ℝ) / (factProd a : ℝ)) =
      hermiteMvNorm (toF b) / hermiteMvNorm (toF a) :=
    (hermiteMvNorm_ratio a b).symm
  simp only [actCoeff, hr]
  push_cast
  ring

lemma normSumTerms_cons (a : Occ) (x : Occ × ℚ) (xs : List (Occ × ℚ)) :
    normSumTerms a (x :: xs) =
      actCoeff a x.1 x.2 • hermiteMvLp (toF x.1) + normSumTerms a xs := by
  simp [normSumTerms]

lemma pgLp_sumTerms (terms : List (Occ × ℚ)) :
    pgLp (sumTerms terms) =
      List.sum (terms.map (fun x => (x.2 : ℂ) • pgLp (hermiteMv (toF x.1)))) := by
  induction terms with
  | nil => simp [sumTerms, BookProof.HermiteLadder.pgLp_zero']
  | cons x xs ih =>
      simp only [sumTerms, List.map_cons, List.sum_cons] at *
      rw [BookProof.HermiteLadder.pgLp_add',
        BookProof.HermiteLadder.pgLp_smul', ih]

lemma scale_pgLp_sumTerms (a : Occ) (terms : List (Occ × ℚ)) :
    (((hermiteMvNorm (toF a) : ℝ) : ℂ)⁻¹) • pgLp (sumTerms terms) =
      normSumTerms a terms := by
  induction terms with
  | nil => simp [sumTerms, normSumTerms, BookProof.HermiteLadder.pgLp_zero']
  | cons x xs ih =>
      rw [sumTerms_cons, normSumTerms_cons, BookProof.HermiteLadder.pgLp_add',
        BookProof.HermiteLadder.pgLp_smul', smul_add, ih]
      rw [smul_smul, pgLp_hermiteMv_eq, smul_smul, actCoeff_eq]
      congr 1
      have hNa : ((hermiteMvNorm (toF a) : ℝ) : ℂ) ≠ 0 :=
        hermiteMvNorm_ne_zero (toF a)
      field_simp [hNa]

lemma hermiteMvLp_mem_domain (a : Occ) :
    hermiteMvLp (toF a) ∈ (innerSelfAdjoint unitParams).domain := by
  have hp_core : pgLp (hermiteMv (toF a)) ∈ polyGaussCore (d := 4) := pgLp_mem_core _
  obtain ⟨hdom, _⟩ := (innerStoneFlow_isSelfAdjointExtension unitParams).1
    ⟨pgLp (hermiteMv (toF a)), hp_core⟩
  change (((hermiteMvNorm (toF a) : ℝ) : ℂ)⁻¹) • pgLp (hermiteMv (toF a)) ∈
    (innerSelfAdjoint unitParams).domain
  exact Submodule.smul_mem _ _ hdom

lemma innerSelfAdjoint_hermiteMvLp (a : Occ) :
    (innerSelfAdjoint unitParams).op
        ⟨hermiteMvLp (toF a), hermiteMvLp_mem_domain a⟩ =
      normSumTerms a (hamTerms a) := by
  set p := hermiteMv (toF a)
  obtain ⟨hdom_p, _⟩ := (innerStoneFlow_isSelfAdjointExtension unitParams).1
    ⟨pgLp p, pgLp_mem_core p⟩
  have hH := phi4PolyHam_agree unitParams p hdom_p
  have hsub_eq : (⟨hermiteMvLp (toF a), hermiteMvLp_mem_domain a⟩ :
      (innerSelfAdjoint unitParams).domain) =
      (((hermiteMvNorm (toF a) : ℝ) : ℂ)⁻¹) • ⟨pgLp p, hdom_p⟩ := by
    apply Subtype.ext
    simp [p, hermiteMvLp]
  rw [hsub_eq, map_smul, hH, phi4PolyHam_hermiteMv]
  exact scale_pgLp_sumTerms a (hamTerms a)

def occKey (a : Occ) : ℕ :=
  Nat.pair (a 0) (Nat.pair (a 1) (Nat.pair (a 2) (a 3)))

def c2SupportFun : Fin 5 → Occ := ![occF 0 0 0 0, occF 2 0 0 0, occF 0 2 0 0, occF 0 0 2 0, occF 0 0 0 2]
def c2FullFun : Fin 25 → Occ := ![occF 0 0 0 0, occF 2 0 0 0, occF 2 2 0 0, occF 2 2 2 0, occF 2 2 0 2, occF 2 4 0 0, occF 2 0 2 0, occF 2 0 2 2, occF 2 0 4 0, occF 2 0 0 2, occF 2 0 0 4, occF 4 0 0 0, occF 4 2 0 0, occF 4 0 2 0, occF 4 0 0 2, occF 6 0 0 0, occF 0 2 0 0, occF 0 2 2 0, occF 0 2 0 2, occF 0 4 0 0, occF 0 0 2 0, occF 0 0 2 2, occF 0 0 4 0, occF 0 0 0 2, occF 0 0 0 4]
def c8SupportFun : Fin 70 → Occ := ![occF 0 0 0 0, occF 2 0 0 0, occF 2 2 0 0, occF 2 2 2 0, occF 2 2 2 2, occF 2 2 4 0, occF 2 2 0 2, occF 2 2 0 4, occF 2 4 0 0, occF 2 4 2 0, occF 2 4 0 2, occF 2 6 0 0, occF 2 0 2 0, occF 2 0 2 2, occF 2 0 2 4, occF 2 0 4 0, occF 2 0 4 2, occF 2 0 6 0, occF 2 0 0 2, occF 2 0 0 4, occF 2 0 0 6, occF 4 0 0 0, occF 4 2 0 0, occF 4 2 2 0, occF 4 2 0 2, occF 4 4 0 0, occF 4 0 2 0, occF 4 0 2 2, occF 4 0 4 0, occF 4 0 0 2, occF 4 0 0 4, occF 6 0 0 0, occF 6 2 0 0, occF 6 0 2 0, occF 6 0 0 2, occF 8 0 0 0, occF 0 2 0 0, occF 0 2 2 0, occF 0 2 2 2, occF 0 2 2 4, occF 0 2 4 0, occF 0 2 4 2, occF 0 2 6 0, occF 0 2 0 2, occF 0 2 0 4, occF 0 2 0 6, occF 0 4 0 0, occF 0 4 2 0, occF 0 4 2 2, occF 0 4 4 0, occF 0 4 0 2, occF 0 4 0 4, occF 0 6 0 0, occF 0 6 2 0, occF 0 6 0 2, occF 0 8 0 0, occF 0 0 2 0, occF 0 0 2 2, occF 0 0 2 4, occF 0 0 2 6, occF 0 0 4 0, occF 0 0 4 2, occF 0 0 4 4, occF 0 0 6 0, occF 0 0 6 2, occF 0 0 8 0, occF 0 0 0 2, occF 0 0 0 4, occF 0 0 0 6, occF 0 0 0 8]
def c8FullFun : Fin 182 → Occ := ![occF 0 0 0 0, occF 2 0 0 0, occF 2 2 0 0, occF 2 2 2 0, occF 2 2 2 2, occF 2 2 2 4, occF 2 2 2 6, occF 2 2 4 0, occF 2 2 4 2, occF 2 2 4 4, occF 2 2 6 0, occF 2 2 6 2, occF 2 2 8 0, occF 2 2 0 2, occF 2 2 0 4, occF 2 2 0 6, occF 2 2 0 8, occF 2 4 0 0, occF 2 4 2 0, occF 2 4 2 2, occF 2 4 2 4, occF 2 4 4 0, occF 2 4 4 2, occF 2 4 6 0, occF 2 4 0 2, occF 2 4 0 4, occF 2 4 0 6, occF 2 6 0 0, occF 2 6 2 0, occF 2 6 2 2, occF 2 6 4 0, occF 2 6 0 2, occF 2 6 0 4, occF 2 8 0 0, occF 2 8 2 0, occF 2 8 0 2, occF 2 10 0 0, occF 2 0 2 0, occF 2 0 2 2, occF 2 0 2 4, occF 2 0 2 6, occF 2 0 2 8, occF 2 0 4 0, occF 2 0 4 2, occF 2 0 4 4, occF 2 0 4 6, occF 2 0 6 0, occF 2 0 6 2, occF 2 0 6 4, occF 2 0 8 0, occF 2 0 8 2, occF 2 0 10 0, occF 2 0 0 2, occF 2 0 0 4, occF 2 0 0 6, occF 2 0 0 8, occF 2 0 0 10, occF 4 0 0 0, occF 4 2 0 0, occF 4 2 2 0, occF 4 2 2 2, occF 4 2 2 4, occF 4 2 4 0, occF 4 2 4 2, occF 4 2 6 0, occF 4 2 0 2, occF 4 2 0 4, occF 4 2 0 6, occF 4 4 0 0, occF 4 4 2 0, occF 4 4 2 2, occF 4 4 4 0, occF 4 4 0 2, occF 4 4 0 4, occF 4 6 0 0, occF 4 6 2 0, occF 4 6 0 2, occF 4 8 0 0, occF 4 0 2 0, occF 4 0 2 2, occF 4 0 2 4, occF 4 0 2 6, occF 4 0 4 0, occF 4 0 4 2, occF 4 0 4 4, occF 4 0 6 0, occF 4 0 6 2, occF 4 0 8 0, occF 4 0 0 2, occF 4 0 0 4, occF 4 0 0 6, occF 4 0 0 8, occF 6 0 0 0, occF 6 2 0 0, occF 6 2 2 0, occF 6 2 2 2, occF 6 2 4 0, occF 6 2 0 2, occF 6 2 0 4, occF 6 4 0 0, occF 6 4 2 0, occF 6 4 0 2, occF 6 6 0 0, occF 6 0 2 0, occF 6 0 2 2, occF 6 0 2 4, occF 6 0 4 0, occF 6 0 4 2, occF 6 0 6 0, occF 6 0 0 2, occF 6 0 0 4, occF 6 0 0 6, occF 8 0 0 0, occF 8 2 0 0, occF 8 2 2 0, occF 8 2 0 2, occF 8 4 0 0, occF 8 0 2 0, occF 8 0 2 2, occF 8 0 4 0, occF 8 0 0 2, occF 8 0 0 4, occF 10 0 0 0, occF 10 2 0 0, occF 10 0 2 0, occF 10 0 0 2, occF 12 0 0 0, occF 0 2 0 0, occF 0 2 2 0, occF 0 2 2 2, occF 0 2 2 4, occF 0 2 2 6, occF 0 2 4 0, occF 0 2 4 2, occF 0 2 4 4, occF 0 2 6 0, occF 0 2 6 2, occF 0 2 8 0, occF 0 2 0 2, occF 0 2 0 4, occF 0 2 0 6, occF 0 2 0 8, occF 0 4 0 0, occF 0 4 2 0, occF 0 4 2 2, occF 0 4 2 4, occF 0 4 4 0, occF 0 4 4 2, occF 0 4 6 0, occF 0 4 0 2, occF 0 4 0 4, occF 0 4 0 6, occF 0 6 0 0, occF 0 6 2 0, occF 0 6 2 2, occF 0 6 4 0, occF 0 6 0 2, occF 0 6 0 4, occF 0 8 0 0, occF 0 8 2 0, occF 0 8 0 2, occF 0 10 0 0, occF 0 0 2 0, occF 0 0 2 2, occF 0 0 2 4, occF 0 0 2 6, occF 0 0 2 8, occF 0 0 4 0, occF 0 0 4 2, occF 0 0 4 4, occF 0 0 4 6, occF 0 0 6 0, occF 0 0 6 2, occF 0 0 6 4, occF 0 0 8 0, occF 0 0 8 2, occF 0 0 10 0, occF 0 0 0 2, occF 0 0 0 4, occF 0 0 0 6, occF 0 0 0 8, occF 0 0 0 10]

def c2FullKeys : List ℕ := [0, 6, 38, 1446, 326, 402, 1298, 4098, 160002, 258, 65538, 20, 40, 1300, 260, 42, 36, 1444, 324, 400, 1296, 4096, 160000, 256, 65536]
def c8FullKeys : List ℕ := [0, 6, 38, 1446, 4358, 106278, 2090918, 161606, 236198, 334086, 3118758, 3755846, 26894598, 326, 66566, 1684806, 16793606, 402, 1602, 4626, 107586, 163218, 238146, 3125826, 578, 67602, 1690002, 1766, 2306, 4902, 164838, 2118, 68646, 5186, 6086, 5778, 12102, 1298, 4098, 104978, 2085138, 18974738, 160002, 234258, 331778, 2560002, 3111698, 3748098, 4477458, 26873858, 29986578, 146410002, 258, 65538, 1679618, 16777218, 100000002, 20, 40, 1448, 4360, 106280, 161608, 236200, 3118760, 328, 66568, 1684808, 404, 1604, 4628, 163220, 580, 67604, 1768, 2308, 2120, 5188, 1300, 4100, 104980, 2085140, 160004, 234260, 331780, 3111700, 3748100, 26873860, 260, 65540, 1679620, 16777220, 42, 48, 1450, 4362, 161610, 330, 66570, 406, 1606, 582, 1770, 1302, 4102, 104982, 160006, 234262, 3111702, 262, 65542, 1679622, 72, 78, 1452, 332, 408, 1304, 4104, 160008, 264, 65544, 110, 116, 1306, 266, 156, 36, 1444, 4356, 106276, 2090916, 161604, 236196, 334084, 3118756, 3755844, 26894596, 324, 66564, 1684804, 16793604, 400, 1600, 4624, 107584, 163216, 238144, 3125824, 576, 67600, 1690000, 1764, 2304, 4900, 164836, 2116, 68644, 5184, 6084, 5776, 12100, 1296, 4096, 104976, 2085136, 18974736, 160000, 234256, 331776, 2560000, 3111696, 3748096, 4477456, 26873856, 29986576, 146410000, 256, 65536, 1679616, 16777216, 100000000]

lemma occKey_inj : Function.Injective occKey := by
  intro a b h
  have h0 : a 0 = b 0 := (Nat.pair_eq_pair.mp h).1
  have hn1 := (Nat.pair_eq_pair.mp h).2
  have h1 : a 1 = b 1 := (Nat.pair_eq_pair.mp hn1).1
  have hn2 := (Nat.pair_eq_pair.mp hn1).2
  have h2 : a 2 = b 2 := (Nat.pair_eq_pair.mp hn2).1
  have h3 : a 3 = b 3 := (Nat.pair_eq_pair.mp hn2).2
  funext i
  fin_cases i <;> assumption

lemma c2FullKeys_eq_map :
    c2FullKeys = (List.finRange 25).map (fun i => occKey (c2FullFun i)) := by
  decide +kernel

lemma c2Terms_mem_key (r : Fin 5) :
    (hamTerms (c2SupportFun r)).all
      (fun x => decide (occKey x.1 ∈ c2FullKeys)) = true := by
  fin_cases r <;> decide +kernel

lemma c2_terms_mem (r : Fin 5) :
    ∀ x ∈ hamTerms (c2SupportFun r), ∃ i : Fin 25, x.1 = c2FullFun i := by
  intro x hx
  have hkey : occKey x.1 ∈ c2FullKeys :=
    of_decide_eq_true ((List.all_eq_true.mp (c2Terms_mem_key r)) x hx)
  rw [c2FullKeys_eq_map, List.mem_map] at hkey
  obtain ⟨i, _, hi⟩ := hkey
  exact ⟨i, occKey_inj hi.symm⟩

def sqrtEntryOK (e : ℚ × ℚ × ℚ) : Bool :=
  decide (0 ≤ e.2.1) && decide (0 ≤ e.2.2) &&
    decide (e.2.1 ^ 2 ≤ e.1) && decide (e.1 ≤ e.2.2 ^ 2)

def sqrtTable : List (ℚ × ℚ × ℚ) := [
  (((1 : ℚ) / 1680), ((13098309 : ℚ) / 536870912), ((104786473 : ℚ) / 4294967296)),
  (((1 : ℚ) / 360), ((56591163 : ℚ) / 1073741824), ((226364653 : ℚ) / 4294967296)),
  (((1 : ℚ) / 144), ((357913941 : ℚ) / 4294967296), ((178956971 : ℚ) / 2147483648)),
  (((1 : ℚ) / 60), ((554477893 : ℚ) / 4294967296), ((277238947 : ℚ) / 2147483648)),
  (((1 : ℚ) / 56), ((286969573 : ℚ) / 2147483648), ((573939147 : ℚ) / 4294967296)),
  (((1 : ℚ) / 30), ((784150157 : ℚ) / 4294967296), ((392075079 : ℚ) / 2147483648)),
  (((1 : ℚ) / 28), ((811672525 : ℚ) / 4294967296), ((405836263 : ℚ) / 2147483648)),
  (((1 : ℚ) / 24), ((27397079 : ℚ) / 134217728), ((876706529 : ℚ) / 4294967296)),
  (((1 : ℚ) / 15), ((1108955787 : ℚ) / 4294967296), ((277238947 : ℚ) / 1073741824)),
  (((1 : ℚ) / 12), ((619925131 : ℚ) / 2147483648), ((1239850263 : ℚ) / 4294967296)),
  (((1 : ℚ) / 6), ((27397079 : ℚ) / 67108864), ((1753413057 : ℚ) / 4294967296)),
  (((1 : ℚ) / 4), ((1 : ℚ) / 2), ((1 : ℚ) / 2)),
  (((2 : ℚ) / 5), ((1358187913 : ℚ) / 2147483648), ((2716375827 : ℚ) / 4294967296)),
  (((1 : ℚ) / 2), ((3037000499 : ℚ) / 4294967296), ((759250125 : ℚ) / 1073741824)),
  (((1 : ℚ) / 1), ((1 : ℚ) / 1), ((1 : ℚ) / 1)),
  (((2 : ℚ) / 1), ((6074000999 : ℚ) / 4294967296), ((759250125 : ℚ) / 536870912)),
  (((5 : ℚ) / 2), ((6790939565 : ℚ) / 4294967296), ((3395469783 : ℚ) / 2147483648)),
  (((4 : ℚ) / 1), ((2 : ℚ) / 1), ((2 : ℚ) / 1)),
  (((6 : ℚ) / 1), ((10520478337 : ℚ) / 4294967296), ((5260239169 : ℚ) / 2147483648)),
  (((12 : ℚ) / 1), ((14878203147 : ℚ) / 4294967296), ((3719550787 : ℚ) / 1073741824)),
  (((15 : ℚ) / 1), ((16634336809 : ℚ) / 4294967296), ((8317168405 : ℚ) / 2147483648)),
  (((24 : ℚ) / 1), ((10520478337 : ℚ) / 2147483648), ((21040956675 : ℚ) / 4294967296)),
  (((28 : ℚ) / 1), ((5681707677 : ℚ) / 1073741824), ((22726830709 : ℚ) / 4294967296)),
  (((30 : ℚ) / 1), ((23524504717 : ℚ) / 4294967296), ((11762252359 : ℚ) / 2147483648)),
  (((56 : ℚ) / 1), ((16070296109 : ℚ) / 2147483648), ((32140592219 : ℚ) / 4294967296)),
  (((60 : ℚ) / 1), ((33268673619 : ℚ) / 4294967296), ((8317168405 : ℚ) / 1073741824)),
  (((90 : ℚ) / 1), ((40745637393 : ℚ) / 4294967296), ((20372818697 : ℚ) / 2147483648)),
  (((112 : ℚ) / 1), ((45453661417 : ℚ) / 4294967296), ((22726830709 : ℚ) / 2147483648)),
  (((144 : ℚ) / 1), ((12 : ℚ) / 1), ((12 : ℚ) / 1)),
  (((180 : ℚ) / 1), ((57623033009 : ℚ) / 4294967296), ((28811516505 : ℚ) / 2147483648)),
  (((360 : ℚ) / 1), ((81491274787 : ℚ) / 4294967296), ((20372818697 : ℚ) / 1073741824)),
  (((672 : ℚ) / 1), ((55669138707 : ℚ) / 2147483648), ((111338277415 : ℚ) / 4294967296)),
  (((900 : ℚ) / 1), ((30 : ℚ) / 1), ((30 : ℚ) / 1)),
  (((1680 : ℚ) / 1), ((88020636847 : ℚ) / 2147483648), ((176041273695 : ℚ) / 4294967296)),
  (((5040 : ℚ) / 1), ((304912430267 : ℚ) / 4294967296), ((76228107567 : ℚ) / 1073741824)),
  (((11880 : ℚ) / 1), ((117032933291 : ℚ) / 1073741824), ((468131733165 : ℚ) / 4294967296))
]

lemma sqrtTableOK : sqrtTable.all sqrtEntryOK = true := by
  decide +kernel

def sqrtLookup (r : ℚ) : Option (ℚ × ℚ) :=
  match sqrtTable.find? (fun e => decide (e.1 = r)) with
  | none => none
  | some e => some (e.2.1, e.2.2)

lemma sqrtEntry_sound {e : ℚ × ℚ × ℚ} (h : sqrtEntryOK e = true) :
    (e.2.1 : ℝ) ≤ Real.sqrt (e.1 : ℝ) ∧ Real.sqrt (e.1 : ℝ) ≤ (e.2.2 : ℝ) := by
  simp only [sqrtEntryOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨h0l, h0u⟩, hle1⟩, hle2⟩ := h
  constructor
  · exact Real.le_sqrt_of_sq_le (by exact_mod_cast hle1)
  · exact Real.sqrt_le_iff.mpr ⟨by exact_mod_cast h0u, by exact_mod_cast hle2⟩

lemma sqrtLookup_sound {r l u : ℚ} (h : sqrtLookup r = some (l, u)) :
    (l : ℝ) ≤ Real.sqrt (r : ℝ) ∧ Real.sqrt (r : ℝ) ≤ (u : ℝ) := by
  unfold sqrtLookup at h
  split at h
  · simp at h
  · rename_i e he
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨hl, hu⟩ := h
    have hpred : decide (e.1 = r) = true :=
      List.find?_some (p := fun e : ℚ × ℚ × ℚ => decide (e.1 = r)) he
    have hmem : e ∈ sqrtTable :=
      List.mem_of_find?_eq_some (p := fun e : ℚ × ℚ × ℚ => decide (e.1 = r)) he
    have hok : sqrtEntryOK e = true := List.all_eq_true.mp sqrtTableOK e hmem
    have hr : e.1 = r := of_decide_eq_true hpred
    have hs := sqrtEntry_sound hok
    rw [hr] at hs
    rw [← hl, ← hu]
    exact hs

def termRad (a b : Occ) : ℚ :=
  (factProd b : ℚ) / (factProd a : ℚ)

def sqrtMid (r : ℚ) : ℚ :=
  match sqrtLookup r with
  | none => 0
  | some (l, u) => (l + u) / 2

def sqrtErr (r : ℚ) : ℚ :=
  match sqrtLookup r with
  | none => 0
  | some (l, u) => (u - l) / 2

def hamTermLookupOK (a : Occ) : Bool :=
  (hamTerms a).all (fun x => (sqrtLookup (termRad a x.1)).isSome)

example : (List.finRange 5).all (fun r => hamTermLookupOK (c2SupportFun r)) = true := by
  decide +kernel

noncomputable def approxCoeff (a b : Occ) (c : ℚ) : ℂ :=
  (((c * sqrtMid (termRad a b)) : ℚ) : ℂ)

noncomputable def normApproxTerms (a : Occ) (terms : List (Occ × ℚ)) : L2d 4 :=
  List.sum (terms.map (fun x => approxCoeff a x.1 x.2 • hermiteMvLp (toF x.1)))

lemma normApproxTerms_cons (a : Occ) (x : Occ × ℚ) (xs : List (Occ × ℚ)) :
    normApproxTerms a (x :: xs) =
      approxCoeff a x.1 x.2 • hermiteMvLp (toF x.1) + normApproxTerms a xs := by
  simp [normApproxTerms]

lemma hermiteMvLp_norm_one (b : Fin 4 →₀ ℕ) : ‖hermiteMvLp b‖ = 1 :=
  (orthonormal_hermiteMvLp (d := 4)).1 b

lemma term_approx_norm_le (a : Occ) (x : Occ × ℚ)
    (hsome : (sqrtLookup (termRad a x.1)).isSome = true) :
    ‖actCoeff a x.1 x.2 • hermiteMvLp (toF x.1) -
        approxCoeff a x.1 x.2 • hermiteMvLp (toF x.1)‖ ≤
      |(x.2 : ℝ)| * ((sqrtErr (termRad a x.1) : ℚ) : ℝ) := by
  let b := x.1
  let c := x.2
  let r := termRad a b
  cases hlookup : sqrtLookup r with
  | none =>
      have hr0 : sqrtLookup (termRad a x.1) = none := by simpa [r, b] using hlookup
      simp [hr0] at hsome
  | some p =>
      obtain ⟨l, u⟩ := p
      have hsound := sqrtLookup_sound hlookup
      have hmid : sqrtMid r = (l + u) / 2 := by simp [sqrtMid, hlookup]
      have herr : sqrtErr r = (u - l) / 2 := by simp [sqrtErr, hlookup]
      have hrad : (r : ℝ) = (factProd b : ℝ) / (factProd a : ℝ) := by
        simp [r, termRad]
      have hsound' : (l : ℝ) ≤ Real.sqrt ((factProd b : ℝ) / (factProd a : ℝ)) ∧
          Real.sqrt ((factProd b : ℝ) / (factProd a : ℝ)) ≤ (u : ℝ) := by
        simpa [hrad] using hsound
      let s : ℝ := Real.sqrt ((factProd b : ℝ) / (factProd a : ℝ))
      let m : ℝ := ((l + u) / 2 : ℚ)
      have hdiff : |s - m| ≤ ((u - l) / 2 : ℚ) := by
        have hm : m = ((l : ℝ) + (u : ℝ)) / 2 := by
          norm_num [m]
        have h1 : s - m ≤ ((u - l) / 2 : ℚ) := by
          have hcast : (((u - l) / 2 : ℚ) : ℝ) = ((u : ℝ) - (l : ℝ)) / 2 := by
            push_cast; ring
          rw [hcast, hm]
          linarith [hsound'.1, hsound'.2]
        have h2 : -(((u - l) / 2 : ℚ) : ℝ) ≤ s - m := by
          have hcast : (((u - l) / 2 : ℚ) : ℝ) = ((u : ℝ) - (l : ℝ)) / 2 := by
            push_cast; ring
          rw [hcast, hm]
          linarith [hsound'.1, hsound'.2]
        exact abs_le.mpr ⟨h2, h1⟩
      have hsub : actCoeff a b c - approxCoeff a b c =
          (((c : ℝ) * (s - m) : ℝ) : ℂ) := by
        have hmid' : sqrtMid (termRad a b) = (l + u) / 2 := by simpa [r] using hmid
        simp only [actCoeff, approxCoeff, c, s, m, hmid']
        push_cast
        ring
      have hdiffvec :
          actCoeff a b c • hermiteMvLp (toF b) -
              approxCoeff a b c • hermiteMvLp (toF b) =
            (actCoeff a b c - approxCoeff a b c) • hermiteMvLp (toF b) := by
        rw [sub_smul]
      calc ‖actCoeff a b c • hermiteMvLp (toF b) -
              approxCoeff a b c • hermiteMvLp (toF b)‖
          = ‖(actCoeff a b c - approxCoeff a b c) • hermiteMvLp (toF b)‖ := by
              rw [hdiffvec]
        _ = ‖actCoeff a b c - approxCoeff a b c‖ * ‖hermiteMvLp (toF b)‖ := by
              rw [norm_smul]
        _ = |(c : ℝ) * (s - m)| := by
              rw [hermiteMvLp_norm_one, mul_one, hsub, Complex.norm_real,
                Real.norm_eq_abs]
        _ = |(c : ℝ)| * |s - m| := abs_mul (c : ℝ) (s - m)
        _ ≤ |(c : ℝ)| * (((u - l) / 2 : ℚ) : ℝ) := by
              gcongr
        _ = |(c : ℝ)| * ((sqrtErr r : ℚ) : ℝ) := by
              rw [herr]
        _ = |((x.2 : ℚ) : ℝ)| * ((sqrtErr (termRad a x.1) : ℚ) : ℝ) := by
              simp [c, b, r]

lemma norm_normSumTerms_sub_normApproxTerms_le (a : Occ) (terms : List (Occ × ℚ))
    (hterm : ∀ x ∈ terms, (sqrtLookup (termRad a x.1)).isSome = true) :
    ‖normSumTerms a terms - normApproxTerms a terms‖ ≤
      List.sum (terms.map (fun x => |(x.2 : ℝ)| * ((sqrtErr (termRad a x.1) : ℚ) : ℝ))) := by
  induction terms with
  | nil => simp [normSumTerms, normApproxTerms]
  | cons x xs ih =>
      have hx : (sqrtLookup (termRad a x.1)).isSome = true := hterm x (by simp)
      have hxs : ∀ y ∈ xs, (sqrtLookup (termRad a y.1)).isSome = true :=
        fun y hy => hterm y (by simp [hy])
      rw [normSumTerms_cons, normApproxTerms_cons]
      have hsplit :
          (actCoeff a x.1 x.2 • hermiteMvLp (toF x.1) + normSumTerms a xs) -
              (approxCoeff a x.1 x.2 • hermiteMvLp (toF x.1) + normApproxTerms a xs) =
            (actCoeff a x.1 x.2 • hermiteMvLp (toF x.1) -
                approxCoeff a x.1 x.2 • hermiteMvLp (toF x.1)) +
              (normSumTerms a xs - normApproxTerms a xs) := by
        abel
      rw [hsplit]
      calc ‖(actCoeff a x.1 x.2 • hermiteMvLp (toF x.1) -
                approxCoeff a x.1 x.2 • hermiteMvLp (toF x.1)) +
              (normSumTerms a xs - normApproxTerms a xs)‖
          ≤ ‖actCoeff a x.1 x.2 • hermiteMvLp (toF x.1) -
                approxCoeff a x.1 x.2 • hermiteMvLp (toF x.1)‖ +
              ‖normSumTerms a xs - normApproxTerms a xs‖ := norm_add_le _ _
        _ ≤ |(x.2 : ℝ)| * ((sqrtErr (termRad a x.1) : ℚ) : ℝ) +
              List.sum (xs.map (fun y => |(y.2 : ℝ)| * ((sqrtErr (termRad a y.1) : ℚ) : ℝ))) :=
              add_le_add (term_approx_norm_le a x hx) (ih hxs)
        _ = List.sum ((x :: xs).map
              (fun y => |(y.2 : ℝ)| * ((sqrtErr (termRad a y.1) : ℚ) : ℝ))) := by
              simp [List.map_cons, List.sum_cons]

lemma sum_ite_eq_mem {α : Type*} [AddCommMonoid α] {N : ℕ}
    (occ : Fin N → Occ) (hocc : Function.Injective occ) (b : Occ)
    (i0 : Fin N) (hb : b = occ i0) (v : α) :
    (∑ i : Fin N, if b = occ i then v else 0) = v := by
  rw [Finset.sum_eq_single i0]
  · simp [hb]
  · intro i _ hne
    have hbi : b ≠ occ i := by
      intro h
      apply hne
      rw [hb] at h
      exact (hocc h).symm
    simp [hbi]
  · intro hi
    exact (hi (Finset.mem_univ i0)).elim

lemma list_sum_eq_sum_rows {α : Type*} [AddCommMonoid α] {N : ℕ}
    (occ : Fin N → Occ) (hocc : Function.Injective occ)
    (terms : List (Occ × ℚ)) (hterm : ∀ x ∈ terms, ∃ i, x.1 = occ i)
    (f : Occ × ℚ → α) :
    List.sum (terms.map f) =
      ∑ i : Fin N,
        List.sum ((terms.filter (fun x => decide (x.1 = occ i))).map f) := by
  induction terms with
  | nil => simp
  | cons x xs ih =>
      have hx0 := hterm x (by simp)
      obtain ⟨i0, hi0⟩ := hx0
      have hxs : ∀ y ∈ xs, ∃ i, y.1 = occ i := fun y hy => hterm y (by simp [hy])
      rw [List.map_cons, List.sum_cons, ih hxs]
      have hsplit : (Finset.univ : Finset (Fin N)).sum
          (fun i => List.sum (((x :: xs).filter
            (fun x => decide (x.1 = occ i))).map f)) =
          (Finset.univ : Finset (Fin N)).sum (fun i =>
            List.sum ((xs.filter (fun x => decide (x.1 = occ i))).map f) +
              if x.1 = occ i then f x else 0) := by
        apply Finset.sum_congr rfl
        intro i _
        by_cases hxi : x.1 = occ i
        · simp [hxi, List.map_cons, List.sum_cons, add_comm]
        · simp [hxi]
      rw [hsplit, Finset.sum_add_distrib, sum_ite_eq_mem occ hocc x.1 i0 hi0 (f x)]
      abel

noncomputable def approxVec {N : ℕ} (a : Occ) (terms : List (Occ × ℚ))
    (occ : Fin N → Occ) : Fin N → ℂ :=
  fun i => List.sum ((terms.filter (fun x => decide (x.1 = occ i))).map
    (fun x => approxCoeff a x.1 x.2))

lemma list_sum_approx_filter (a : Occ) (b0 : Occ) (l : List (Occ × ℚ))
    (hl : ∀ x ∈ l, x.1 = b0) :
    List.sum (l.map (fun x => approxCoeff a x.1 x.2 • hermiteMvLp (toF x.1))) =
      (List.sum (l.map (fun x => approxCoeff a x.1 x.2))) •
        hermiteMvLp (toF b0) := by
  induction l with
  | nil => simp
  | cons x xs ih =>
      have hx : x.1 = b0 := hl x (by simp)
      have hxs : ∀ y ∈ xs, y.1 = b0 := fun y hy => hl y (by simp [hy])
      rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, ih hxs]
      rw [hx, add_smul]

lemma normApproxTerms_eq_span {N : ℕ} (occ : Fin N → Occ)
    (hocc : Function.Injective occ) (a : Occ) (terms : List (Occ × ℚ))
    (hterm : ∀ x ∈ terms, ∃ i, x.1 = occ i) :
    normApproxTerms a terms =
      hermiteSpanCLM (fun i => toF (occ i)) (approxVec a terms occ) := by
  unfold normApproxTerms
  rw [list_sum_eq_sum_rows occ hocc terms hterm
    (fun x => approxCoeff a x.1 x.2 • hermiteMvLp (toF x.1))]
  rw [hermiteSpanCLM_apply]
  apply Finset.sum_congr rfl
  intro i _
  have hfilter : ∀ x ∈ terms.filter (fun x => decide (x.1 = occ i)), x.1 = occ i := by
    intro x hx
    exact of_decide_eq_true (List.mem_filter.mp hx).2
  rw [list_sum_approx_filter a (occ i)
    (terms.filter (fun x => decide (x.1 = occ i))) hfilter]
  rfl

def c2BmidQ (i : Fin 25) (r : Fin 5) : ℚ :=
  List.sum ((hamTerms (c2SupportFun r)).filter
    (fun x => decide (x.1 = c2FullFun i)) |>.map
      (fun x => x.2 * sqrtMid (termRad (c2SupportFun r) x.1)))

def c2BmidQI : Mat 25 5 := fun i r => qi (c2BmidQ i r) 0

def c2Vs : Mat 5 2 := fun r j => c2V (c2SupportRow r) j

def c2Mmid : Mat 25 2 := c2BmidQI * c2Vs

def c2NegI : QI := qi 0 (-1)

def c2Ddiff : Mat 25 2 := fun i j => c2NegI * ((c2Mmid - c2HV) i j)

lemma c2Ddiff_frob_le : frobSq c2Ddiff ≤ 1 / 1000000000000 := by
  decide +kernel

lemma c2SupportOcc_eq : (fun r : Fin 5 => toF (c2SupportFun r)) = c2SupportOcc := by
  funext r
  fin_cases r <;> rfl

lemma c2FullOcc_eq : (fun i : Fin 25 => toF (c2FullFun i)) = c2FullOcc := by
  funext i
  fin_cases i <;> rfl

lemma c2FullFun_injective : Function.Injective c2FullFun := by
  intro i j h
  apply c2FullOcc_injective
  have hF : c2FullOcc = fun i => toF (c2FullFun i) := c2FullOcc_eq.symm
  rw [hF]
  change toF (c2FullFun i) = toF (c2FullFun j)
  exact congrArg toF h

lemma list_sum_approxCoeff_eq (a : Occ) (l : List (Occ × ℚ)) :
    List.sum (l.map (fun x => approxCoeff a x.1 x.2)) =
      (((List.sum (l.map (fun x => x.2 * sqrtMid (termRad a x.1)))) : ℚ) : ℂ) := by
  induction l with
  | nil => simp
  | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [ih]
      simp only [approxCoeff]
      rw [← Rat.cast_add]

lemma c2ApproxVec_eq (r : Fin 5) (i : Fin 25) :
    approxVec (c2SupportFun r) (hamTerms (c2SupportFun r)) c2FullFun i =
      ((c2BmidQ i r : ℚ) : ℂ) := by
  unfold approxVec c2BmidQ
  rw [list_sum_approxCoeff_eq]

lemma c2Bmid_eq_toCMat (r : Fin 5) (i : Fin 25) :
    ((c2BmidQ i r : ℚ) : ℂ) = toCMat c2BmidQI i r := by
  change ((c2BmidQ i r : ℚ) : ℂ) =
    BookProof.Phi4.MomRankTwo.toComplex (c2BmidQI i r)
  simp [c2BmidQI, qi, BookProof.Phi4.MomRankTwo.toComplex]

lemma c2_approx_action_col (r : Fin 5) :
    normApproxTerms (c2SupportFun r) (hamTerms (c2SupportFun r)) =
      c2FullCLM (fun i => toCMat c2BmidQI i r) := by
  rw [normApproxTerms_eq_span c2FullFun c2FullFun_injective (c2SupportFun r)
    (hamTerms (c2SupportFun r)) (c2_terms_mem r)]
  rw [c2FullOcc_eq]
  change c2FullCLM (approxVec (c2SupportFun r) (hamTerms (c2SupportFun r)) c2FullFun) =
    c2FullCLM (fun i => toCMat c2BmidQI i r)
  congr 1
  funext i
  rw [c2ApproxVec_eq, c2Bmid_eq_toCMat]

def termErrQ (a : Occ) (x : Occ × ℚ) : ℚ :=
  |x.2| * sqrtErr (termRad a x.1)

def c2TermErrQ (r : Fin 5) : ℚ :=
  List.sum ((hamTerms (c2SupportFun r)).map (termErrQ (c2SupportFun r)))

lemma list_sum_termErr_eq (a : Occ) (terms : List (Occ × ℚ)) :
    List.sum (terms.map (fun x => |(x.2 : ℝ)| * ((sqrtErr (termRad a x.1) : ℚ) : ℝ))) =
      ((List.sum (terms.map (fun x => |x.2| * sqrtErr (termRad a x.1))) : ℚ) : ℝ) := by
  induction terms with
  | nil => simp
  | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [ih]
      norm_num [Rat.cast_add, Rat.cast_abs]

lemma c2_hamTermLookupOK (r : Fin 5) : hamTermLookupOK (c2SupportFun r) = true := by
  fin_cases r <;> decide +kernel

lemma c2TermErrQ_le (r : Fin 5) : c2TermErrQ r ≤ 1 / 1000000 := by
  fin_cases r <;> decide +kernel

lemma c2_action_base_err_le (r : Fin 5) :
    ‖(innerSelfAdjoint unitParams).op
        ⟨hermiteMvLp (toF (c2SupportFun r)), hermiteMvLp_mem_domain (c2SupportFun r)⟩ -
      normApproxTerms (c2SupportFun r) (hamTerms (c2SupportFun r))‖ ≤
      (1 / 1000000 : ℝ) := by
  rw [innerSelfAdjoint_hermiteMvLp (c2SupportFun r)]
  have hOK := c2_hamTermLookupOK r
  have hterm : ∀ x ∈ hamTerms (c2SupportFun r),
      (sqrtLookup (termRad (c2SupportFun r) x.1)).isSome = true :=
    fun x hx => List.all_eq_true.mp hOK x hx
  have h := norm_normSumTerms_sub_normApproxTerms_le (c2SupportFun r)
    (hamTerms (c2SupportFun r)) hterm
  calc ‖normSumTerms (c2SupportFun r) (hamTerms (c2SupportFun r)) -
        normApproxTerms (c2SupportFun r) (hamTerms (c2SupportFun r))‖
      ≤ List.sum ((hamTerms (c2SupportFun r)).map
          (fun x => |(x.2 : ℝ)| * ((sqrtErr (termRad (c2SupportFun r) x.1) : ℚ) : ℝ))) := h
    _ = (c2TermErrQ r : ℝ) := by
        rw [list_sum_termErr_eq]
        rfl
    _ ≤ (1 / 1000000 : ℝ) := by
        have hq := c2TermErrQ_le r
        have hq' : (c2TermErrQ r : ℝ) ≤ ((1 / 1000000 : ℚ) : ℝ) := by
          exact_mod_cast hq
        calc (c2TermErrQ r : ℝ) ≤ ((1 / 1000000 : ℚ) : ℝ) := hq'
          _ = (1 / 1000000 : ℝ) := by norm_num

lemma c2_action_col_err_le (r : Fin 5) :
    ‖(innerSelfAdjoint unitParams).op
        ⟨hermiteMvLp (toF (c2SupportFun r)), hermiteMvLp_mem_domain (c2SupportFun r)⟩ -
      c2FullCLM (fun i => toCMat c2BmidQI i r)‖ ≤ (1 / 1000000 : ℝ) := by
  rw [← c2_approx_action_col r]
  exact c2_action_base_err_le r

lemma c2Ddiff_toCMat :
    toCMat c2Ddiff = (-Complex.I) • (toCMat c2Mmid - toCMat c2HV) := by
  ext i j
  change BookProof.Phi4.MomRankTwo.toComplex (c2Ddiff i j) =
    -Complex.I * (BookProof.Phi4.MomRankTwo.toComplex (c2Mmid i j) -
      BookProof.Phi4.MomRankTwo.toComplex (c2HV i j))
  unfold c2Ddiff
  rw [map_mul]
  have hneg : BookProof.Phi4.MomRankTwo.toComplex c2NegI = -Complex.I := by
    simp [c2NegI, qi, BookProof.Phi4.MomRankTwo.toComplex]
  rw [hneg]
  simp only [Matrix.sub_apply, map_sub]

lemma c2_H_J_eq_sum (v : Fin 2 → ℂ) :
    (innerSelfAdjoint unitParams).op ⟨c2JCLM v, c2JCLM_mem_domain v⟩ =
      ∑ r : Fin 5, ((toCMat c2V *ᵥ v) (c2SupportRow r)) •
        (innerSelfAdjoint unitParams).op
          ⟨hermiteMvLp (toF (c2SupportFun r)),
            hermiteMvLp_mem_domain (c2SupportFun r)⟩ := by
  let D := (innerSelfAdjoint unitParams).domain
  let e : Fin 5 → D := fun r =>
    ⟨hermiteMvLp (toF (c2SupportFun r)), hermiteMvLp_mem_domain (c2SupportFun r)⟩
  have hD : (⟨c2JCLM v, c2JCLM_mem_domain v⟩ : D) =
      ∑ r : Fin 5, ((toCMat c2V *ᵥ v) (c2SupportRow r)) • e r := by
    apply Subtype.ext
    change c2Jlin v = ((∑ r : Fin 5,
      ((toCMat c2V *ᵥ v) (c2SupportRow r)) • e r : D) : L2d 4)
    rw [c2Jlin_apply]
    simp only [Submodule.coe_sum, Submodule.coe_smul, e]
    apply Finset.sum_congr rfl
    intro r _
    congr 1
    exact congrArg hermiteMvLp (congrFun c2SupportOcc_eq r).symm
  rw [hD, map_sum]
  apply Finset.sum_congr rfl
  intro r _
  rw [map_smul]

lemma c2_mid_eq_sum (v : Fin 2 → ℂ) :
    c2FullCLM (toCMat c2Mmid *ᵥ v) =
      ∑ r : Fin 5, ((toCMat c2V *ᵥ v) (c2SupportRow r)) •
        c2FullCLM (fun i => toCMat c2BmidQI i r) := by
  have hmul : toCMat c2Mmid = toCMat c2BmidQI * toCMat c2Vs := by
    rw [c2Mmid]
    exact BookProof.Phi4.MomRankTwo.toCMat_mul c2BmidQI c2Vs
  have hVs : toCMat c2Vs = fun r j => toCMat c2V (c2SupportRow r) j := by
    rfl
  rw [hmul, ← Matrix.mulVec_mulVec]
  have hvec : (toCMat c2BmidQI *ᵥ (toCMat c2Vs *ᵥ v)) =
      ∑ r : Fin 5, ((toCMat c2V *ᵥ v) (c2SupportRow r)) •
        (fun i => toCMat c2BmidQI i r) := by
    ext i
    simp only [Matrix.mulVec, dotProduct, hVs, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    apply Finset.sum_congr rfl
    intro r _
    rw [mul_comm]
  rw [hvec, map_sum]
  apply Finset.sum_congr rfl
  intro r _
  rw [map_smul]

lemma c2_H_minus_mid_le (v : Fin 2 → ℂ) :
    ‖(innerSelfAdjoint unitParams).op ⟨c2JCLM v, c2JCLM_mem_domain v⟩ -
      c2FullCLM (toCMat c2Mmid *ᵥ v)‖ ≤ (1 / 100000 : ℝ) * ‖v‖ := by
  let A : Fin 5 → L2d 4 := fun r =>
    (innerSelfAdjoint unitParams).op
      ⟨hermiteMvLp (toF (c2SupportFun r)), hermiteMvLp_mem_domain (c2SupportFun r)⟩
  let B : Fin 5 → L2d 4 := fun r => c2FullCLM (fun i => toCMat c2BmidQI i r)
  let w : Fin 5 → ℂ := fun r => (toCMat c2V *ᵥ v) (c2SupportRow r)
  have hdiff : (innerSelfAdjoint unitParams).op
        ⟨c2JCLM v, c2JCLM_mem_domain v⟩ -
      c2FullCLM (toCMat c2Mmid *ᵥ v) = ∑ r : Fin 5, w r • (A r - B r) := by
    rw [c2_H_J_eq_sum v, c2_mid_eq_sum v]
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro r _
    rw [smul_sub]
  rw [hdiff]
  calc ‖∑ r : Fin 5, w r • (A r - B r)‖
      ≤ ∑ r : Fin 5, ‖w r • (A r - B r)‖ := norm_sum_le _ _
    _ = ∑ r : Fin 5, ‖w r‖ * ‖A r - B r‖ := by
        apply Finset.sum_congr rfl
        intro r _
        rw [norm_smul]
    _ ≤ ∑ r : Fin 5, (2 * ‖v‖) * (1 / 1000000 : ℝ) := by
        apply Finset.sum_le_sum
        intro r _
        apply mul_le_mul
        · exact row_mulVec_le_two (toCMat c2V) c2V_entry_norm_le v (c2SupportRow r)
        · simpa [A, B] using c2_action_col_err_le r
        · exact norm_nonneg _
        · exact mul_nonneg (by norm_num) (norm_nonneg v)
    _ = (1 / 100000 : ℝ) * ‖v‖ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

lemma c2Ddiff_norm_le (v : Fin 2 → ℂ) :
    ‖c2FullCLM (toCMat c2Ddiff *ᵥ v)‖ ≤ (1 / 500000 : ℝ) * ‖v‖ := by
  have h := hermiteSpanCLM_mulVec_norm_le c2FullOcc c2FullOcc_injective c2Ddiff v
  have hF : (frobSq c2Ddiff : ℝ) ≤ ((1 / 1000000000000 : ℚ) : ℝ) := by
    exact_mod_cast c2Ddiff_frob_le
  have hF' : (frobSq c2Ddiff : ℝ) ≤ 1 / 1000000000000 := by
    calc (frobSq c2Ddiff : ℝ) ≤ ((1 / 1000000000000 : ℚ) : ℝ) := hF
      _ = (1 / 1000000000000 : ℝ) := by norm_num
  have hsqrt : Real.sqrt ((2 : ℝ) * (frobSq c2Ddiff : ℝ)) ≤ 1 / 500000 := by
    rw [Real.sqrt_le_iff]
    constructor
    · norm_num
    · calc (2 : ℝ) * (frobSq c2Ddiff : ℝ)
          ≤ 2 * (1 / 1000000000000 : ℝ) := by linarith
        _ ≤ (1 / 500000 : ℝ) ^ 2 := by norm_num
  change ‖hermiteSpanCLM c2FullOcc (toCMat c2Ddiff *ᵥ v)‖ ≤ (1 / 500000 : ℝ) * ‖v‖
  calc ‖hermiteSpanCLM c2FullOcc (toCMat c2Ddiff *ᵥ v)‖
      ≤ Real.sqrt ((2 : ℝ) * (frobSq c2Ddiff : ℝ)) * ‖v‖ := h
    _ ≤ (1 / 500000 : ℝ) * ‖v‖ :=
        mul_le_mul_of_nonneg_right hsqrt (norm_nonneg v)

lemma c2_image_mismatch_le (v : Fin 2 → ℂ) :
    ‖(-Complex.I) • (innerSelfAdjoint unitParams).op
        ⟨c2JCLM v, c2JCLM_mem_domain v⟩ -
      c2FullCLM ((-Complex.I) • (toCMat c2HV *ᵥ v))‖ ≤
      (3 / 250000 : ℝ) * ‖v‖ := by
  let A := (innerSelfAdjoint unitParams).op ⟨c2JCLM v, c2JCLM_mem_domain v⟩
  let Mid := c2FullCLM (toCMat c2Mmid *ᵥ v)
  let Target := c2FullCLM ((-Complex.I) • (toCMat c2HV *ᵥ v))
  have hsplit : (-Complex.I) • A - Target =
      (-Complex.I) • (A - Mid) + ((-Complex.I) • Mid - Target) := by
    rw [smul_sub]
    abel
  have hsecond : (-Complex.I) • Mid - Target =
      c2FullCLM (toCMat c2Ddiff *ᵥ v) := by
    show (-Complex.I) • c2FullCLM (toCMat c2Mmid *ᵥ v) -
        c2FullCLM ((-Complex.I) • (toCMat c2HV *ᵥ v)) =
      c2FullCLM (toCMat c2Ddiff *ᵥ v)
    rw [← map_smul, ← map_sub]
    congr 1
    rw [c2Ddiff_toCMat, Matrix.smul_mulVec, Matrix.sub_mulVec, smul_sub]
  calc ‖(-Complex.I) • A - Target‖
      = ‖(-Complex.I) • (A - Mid) + ((-Complex.I) • Mid - Target)‖ := by rw [hsplit]
    _ ≤ ‖(-Complex.I) • (A - Mid)‖ + ‖(-Complex.I) • Mid - Target‖ :=
        norm_add_le _ _
    _ = ‖A - Mid‖ + ‖c2FullCLM (toCMat c2Ddiff *ᵥ v)‖ := by
        rw [hsecond, norm_smul]
        have hI : ‖(-Complex.I : ℂ)‖ = 1 := by simp
        rw [hI, one_mul]
    _ ≤ (1 / 100000 : ℝ) * ‖v‖ + (1 / 500000 : ℝ) * ‖v‖ := by
        apply add_le_add
        · simpa [A, Mid] using c2_H_minus_mid_le v
        · exact c2Ddiff_norm_le v
    _ = (3 / 250000 : ℝ) * ‖v‖ := by
        rw [← add_mul]
        norm_num

lemma c8FullKeys_eq_map :
    c8FullKeys = (List.finRange 182).map (fun i => occKey (c8FullFun i)) := by
  decide +kernel

set_option maxRecDepth 10000 in
lemma c8SupportOcc_eq : (fun r : Fin 70 => toF (c8SupportFun r)) = c8SupportOcc := by
  funext r
  fin_cases r <;> rfl

set_option maxRecDepth 10000 in
lemma c8FullOcc_eq : (fun i : Fin 182 => toF (c8FullFun i)) = c8FullOcc := by
  funext i
  fin_cases i <;> rfl

lemma c8FullFun_injective : Function.Injective c8FullFun := by
  intro i j h
  apply c8FullOcc_injective
  have hF : c8FullOcc = fun i => toF (c8FullFun i) := c8FullOcc_eq.symm
  rw [hF]
  change toF (c8FullFun i) = toF (c8FullFun j)
  exact congrArg toF h

set_option maxHeartbeats 1000000 in
lemma c8Terms_mem_key_row_0 :
    (hamTerms (c8SupportFun (0 : Fin 70))).all
      (fun x => decide (occKey x.1 ∈ c8FullKeys)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8Terms_mem_key_row_1 :
    (hamTerms (c8SupportFun (1 : Fin 70))).all
      (fun x => decide (occKey x.1 ∈ c8FullKeys)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8Terms_mem_key_row_2 :
    (hamTerms (c8SupportFun (2 : Fin 70))).all
      (fun x => decide (occKey x.1 ∈ c8FullKeys)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8Terms_mem_key_row_3 :
    (hamTerms (c8SupportFun (3 : Fin 70))).all
      (fun x => decide (occKey x.1 ∈ c8FullKeys)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8Terms_mem_key_row_4 :
    (hamTerms (c8SupportFun (4 : Fin 70))).all
      (fun x => decide (occKey x.1 ∈ c8FullKeys)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8Terms_mem_key_row_5 :
    (hamTerms (c8SupportFun (5 : Fin 70))).all
      (fun x => decide (occKey x.1 ∈ c8FullKeys)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8Terms_mem_key_row_6 :
    (hamTerms (c8SupportFun (6 : Fin 70))).all
      (fun x => decide (occKey x.1 ∈ c8FullKeys)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8Terms_mem_key_row_7 :
    (hamTerms (c8SupportFun (7 : Fin 70))).all
      (fun x => decide (occKey x.1 ∈ c8FullKeys)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8Terms_mem_key_row_8 :
    (hamTerms (c8SupportFun (8 : Fin 70))).all
      (fun x => decide (occKey x.1 ∈ c8FullKeys)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8Terms_mem_key_row_9 :
    (hamTerms (c8SupportFun (9 : Fin 70))).all
      (fun x => decide (occKey x.1 ∈ c8FullKeys)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8Terms_mem_key_row_10 :
    (hamTerms (c8SupportFun (10 : Fin 70))).all
      (fun x => decide (occKey x.1 ∈ c8FullKeys)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8Terms_mem_key_row_11 :
    (hamTerms (c8SupportFun (11 : Fin 70))).all
      (fun x => decide (occKey x.1 ∈ c8FullKeys)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8Terms_mem_key_row_12 :
    (hamTerms (c8SupportFun (12 : Fin 70))).all
      (fun x => decide (occKey x.1 ∈ c8FullKeys)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8Terms_mem_key_row_13 :
    (hamTerms (c8SupportFun (13 : Fin 70))).all
      (fun x => decide (occKey x.1 ∈ c8FullKeys)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8Terms_mem_key_row_14 :
    (hamTerms (c8SupportFun (14 : Fin 70))).all
      (fun x => decide (occKey x.1 ∈ c8FullKeys)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8Terms_mem_key_row_15 :
    (hamTerms (c8SupportFun (15 : Fin 70))).all
      (fun x => decide (occKey x.1 ∈ c8FullKeys)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8Terms_mem_key_row_16 :
    (hamTerms (c8SupportFun (16 : Fin 70))).all
      (fun x => decide (occKey x.1 ∈ c8FullKeys)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8Terms_mem_key_row_17 :
    (hamTerms (c8SupportFun (17 : Fin 70))).all
      (fun x => decide (occKey x.1 ∈ c8FullKeys)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8Terms_mem_key_row_18 :
    (hamTerms (c8SupportFun (18 : Fin 70))).all
      (fun x => decide (occKey x.1 ∈ c8FullKeys)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8Terms_mem_key_row_19 :
    (hamTerms (c8SupportFun (19 : Fin 70))).all
      (fun x => decide (occKey x.1 ∈ c8FullKeys)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8Terms_mem_key_row_20 :
    (hamTerms (c8SupportFun (20 : Fin 70))).all
      (fun x => decide (occKey x.1 ∈ c8FullKeys)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8Terms_mem_key_row_21 :
    (hamTerms (c8SupportFun (21 : Fin 70))).all
      (fun x => decide (occKey x.1 ∈ c8FullKeys)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8Terms_mem_key_row_22 :
    (hamTerms (c8SupportFun (22 : Fin 70))).all
      (fun x => decide (occKey x.1 ∈ c8FullKeys)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8Terms_mem_key_row_23 :
    (hamTerms (c8SupportFun (23 : Fin 70))).all
      (fun x => decide (occKey x.1 ∈ c8FullKeys)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8Terms_mem_key_row_24 :
    (hamTerms (c8SupportFun (24 : Fin 70))).all
      (fun x => decide (occKey x.1 ∈ c8FullKeys)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8Terms_mem_key_row_25 :
    (hamTerms (c8SupportFun (25 : Fin 70))).all
      (fun x => decide (occKey x.1 ∈ c8FullKeys)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8Terms_mem_key_row_26 :
    (hamTerms (c8SupportFun (26 : Fin 70))).all
      (fun x => decide (occKey x.1 ∈ c8FullKeys)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8Terms_mem_key_row_27 :
    (hamTerms (c8SupportFun (27 : Fin 70))).all
      (fun x => decide (occKey x.1 ∈ c8FullKeys)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8Terms_mem_key_row_28 :
    (hamTerms (c8SupportFun (28 : Fin 70))).all
      (fun x => decide (occKey x.1 ∈ c8FullKeys)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8Terms_mem_key_row_29 :
    (hamTerms (c8SupportFun (29 : Fin 70))).all
      (fun x => decide (occKey x.1 ∈ c8FullKeys)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8Terms_mem_key_row_30 :
    (hamTerms (c8SupportFun (30 : Fin 70))).all
      (fun x => decide (occKey x.1 ∈ c8FullKeys)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8Terms_mem_key_row_31 :
    (hamTerms (c8SupportFun (31 : Fin 70))).all
      (fun x => decide (occKey x.1 ∈ c8FullKeys)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8Terms_mem_key_row_32 :
    (hamTerms (c8SupportFun (32 : Fin 70))).all
      (fun x => decide (occKey x.1 ∈ c8FullKeys)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8Terms_mem_key_row_33 :
    (hamTerms (c8SupportFun (33 : Fin 70))).all
      (fun x => decide (occKey x.1 ∈ c8FullKeys)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8Terms_mem_key_row_34 :
    (hamTerms (c8SupportFun (34 : Fin 70))).all
      (fun x => decide (occKey x.1 ∈ c8FullKeys)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8Terms_mem_key_row_35 :
    (hamTerms (c8SupportFun (35 : Fin 70))).all
      (fun x => decide (occKey x.1 ∈ c8FullKeys)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8Terms_mem_key_row_36 :
    (hamTerms (c8SupportFun (36 : Fin 70))).all
      (fun x => decide (occKey x.1 ∈ c8FullKeys)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8Terms_mem_key_row_37 :
    (hamTerms (c8SupportFun (37 : Fin 70))).all
      (fun x => decide (occKey x.1 ∈ c8FullKeys)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8Terms_mem_key_row_38 :
    (hamTerms (c8SupportFun (38 : Fin 70))).all
      (fun x => decide (occKey x.1 ∈ c8FullKeys)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8Terms_mem_key_row_39 :
    (hamTerms (c8SupportFun (39 : Fin 70))).all
      (fun x => decide (occKey x.1 ∈ c8FullKeys)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8Terms_mem_key_row_40 :
    (hamTerms (c8SupportFun (40 : Fin 70))).all
      (fun x => decide (occKey x.1 ∈ c8FullKeys)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8Terms_mem_key_row_41 :
    (hamTerms (c8SupportFun (41 : Fin 70))).all
      (fun x => decide (occKey x.1 ∈ c8FullKeys)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8Terms_mem_key_row_42 :
    (hamTerms (c8SupportFun (42 : Fin 70))).all
      (fun x => decide (occKey x.1 ∈ c8FullKeys)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8Terms_mem_key_row_43 :
    (hamTerms (c8SupportFun (43 : Fin 70))).all
      (fun x => decide (occKey x.1 ∈ c8FullKeys)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8Terms_mem_key_row_44 :
    (hamTerms (c8SupportFun (44 : Fin 70))).all
      (fun x => decide (occKey x.1 ∈ c8FullKeys)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8Terms_mem_key_row_45 :
    (hamTerms (c8SupportFun (45 : Fin 70))).all
      (fun x => decide (occKey x.1 ∈ c8FullKeys)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8Terms_mem_key_row_46 :
    (hamTerms (c8SupportFun (46 : Fin 70))).all
      (fun x => decide (occKey x.1 ∈ c8FullKeys)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8Terms_mem_key_row_47 :
    (hamTerms (c8SupportFun (47 : Fin 70))).all
      (fun x => decide (occKey x.1 ∈ c8FullKeys)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8Terms_mem_key_row_48 :
    (hamTerms (c8SupportFun (48 : Fin 70))).all
      (fun x => decide (occKey x.1 ∈ c8FullKeys)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8Terms_mem_key_row_49 :
    (hamTerms (c8SupportFun (49 : Fin 70))).all
      (fun x => decide (occKey x.1 ∈ c8FullKeys)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8Terms_mem_key_row_50 :
    (hamTerms (c8SupportFun (50 : Fin 70))).all
      (fun x => decide (occKey x.1 ∈ c8FullKeys)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8Terms_mem_key_row_51 :
    (hamTerms (c8SupportFun (51 : Fin 70))).all
      (fun x => decide (occKey x.1 ∈ c8FullKeys)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8Terms_mem_key_row_52 :
    (hamTerms (c8SupportFun (52 : Fin 70))).all
      (fun x => decide (occKey x.1 ∈ c8FullKeys)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8Terms_mem_key_row_53 :
    (hamTerms (c8SupportFun (53 : Fin 70))).all
      (fun x => decide (occKey x.1 ∈ c8FullKeys)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8Terms_mem_key_row_54 :
    (hamTerms (c8SupportFun (54 : Fin 70))).all
      (fun x => decide (occKey x.1 ∈ c8FullKeys)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8Terms_mem_key_row_55 :
    (hamTerms (c8SupportFun (55 : Fin 70))).all
      (fun x => decide (occKey x.1 ∈ c8FullKeys)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8Terms_mem_key_row_56 :
    (hamTerms (c8SupportFun (56 : Fin 70))).all
      (fun x => decide (occKey x.1 ∈ c8FullKeys)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8Terms_mem_key_row_57 :
    (hamTerms (c8SupportFun (57 : Fin 70))).all
      (fun x => decide (occKey x.1 ∈ c8FullKeys)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8Terms_mem_key_row_58 :
    (hamTerms (c8SupportFun (58 : Fin 70))).all
      (fun x => decide (occKey x.1 ∈ c8FullKeys)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8Terms_mem_key_row_59 :
    (hamTerms (c8SupportFun (59 : Fin 70))).all
      (fun x => decide (occKey x.1 ∈ c8FullKeys)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8Terms_mem_key_row_60 :
    (hamTerms (c8SupportFun (60 : Fin 70))).all
      (fun x => decide (occKey x.1 ∈ c8FullKeys)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8Terms_mem_key_row_61 :
    (hamTerms (c8SupportFun (61 : Fin 70))).all
      (fun x => decide (occKey x.1 ∈ c8FullKeys)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8Terms_mem_key_row_62 :
    (hamTerms (c8SupportFun (62 : Fin 70))).all
      (fun x => decide (occKey x.1 ∈ c8FullKeys)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8Terms_mem_key_row_63 :
    (hamTerms (c8SupportFun (63 : Fin 70))).all
      (fun x => decide (occKey x.1 ∈ c8FullKeys)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8Terms_mem_key_row_64 :
    (hamTerms (c8SupportFun (64 : Fin 70))).all
      (fun x => decide (occKey x.1 ∈ c8FullKeys)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8Terms_mem_key_row_65 :
    (hamTerms (c8SupportFun (65 : Fin 70))).all
      (fun x => decide (occKey x.1 ∈ c8FullKeys)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8Terms_mem_key_row_66 :
    (hamTerms (c8SupportFun (66 : Fin 70))).all
      (fun x => decide (occKey x.1 ∈ c8FullKeys)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8Terms_mem_key_row_67 :
    (hamTerms (c8SupportFun (67 : Fin 70))).all
      (fun x => decide (occKey x.1 ∈ c8FullKeys)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8Terms_mem_key_row_68 :
    (hamTerms (c8SupportFun (68 : Fin 70))).all
      (fun x => decide (occKey x.1 ∈ c8FullKeys)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8Terms_mem_key_row_69 :
    (hamTerms (c8SupportFun (69 : Fin 70))).all
      (fun x => decide (occKey x.1 ∈ c8FullKeys)) = true := by
  decide +kernel
lemma c8Terms_mem_key_all :
    (List.finRange 70).all (fun r =>
      (hamTerms (c8SupportFun r)).all
        (fun x => decide (occKey x.1 ∈ c8FullKeys))) = true := by
  apply List.all_eq_true.mpr
  intro r _
  fin_cases r
  · exact c8Terms_mem_key_row_0
  · exact c8Terms_mem_key_row_1
  · exact c8Terms_mem_key_row_2
  · exact c8Terms_mem_key_row_3
  · exact c8Terms_mem_key_row_4
  · exact c8Terms_mem_key_row_5
  · exact c8Terms_mem_key_row_6
  · exact c8Terms_mem_key_row_7
  · exact c8Terms_mem_key_row_8
  · exact c8Terms_mem_key_row_9
  · exact c8Terms_mem_key_row_10
  · exact c8Terms_mem_key_row_11
  · exact c8Terms_mem_key_row_12
  · exact c8Terms_mem_key_row_13
  · exact c8Terms_mem_key_row_14
  · exact c8Terms_mem_key_row_15
  · exact c8Terms_mem_key_row_16
  · exact c8Terms_mem_key_row_17
  · exact c8Terms_mem_key_row_18
  · exact c8Terms_mem_key_row_19
  · exact c8Terms_mem_key_row_20
  · exact c8Terms_mem_key_row_21
  · exact c8Terms_mem_key_row_22
  · exact c8Terms_mem_key_row_23
  · exact c8Terms_mem_key_row_24
  · exact c8Terms_mem_key_row_25
  · exact c8Terms_mem_key_row_26
  · exact c8Terms_mem_key_row_27
  · exact c8Terms_mem_key_row_28
  · exact c8Terms_mem_key_row_29
  · exact c8Terms_mem_key_row_30
  · exact c8Terms_mem_key_row_31
  · exact c8Terms_mem_key_row_32
  · exact c8Terms_mem_key_row_33
  · exact c8Terms_mem_key_row_34
  · exact c8Terms_mem_key_row_35
  · exact c8Terms_mem_key_row_36
  · exact c8Terms_mem_key_row_37
  · exact c8Terms_mem_key_row_38
  · exact c8Terms_mem_key_row_39
  · exact c8Terms_mem_key_row_40
  · exact c8Terms_mem_key_row_41
  · exact c8Terms_mem_key_row_42
  · exact c8Terms_mem_key_row_43
  · exact c8Terms_mem_key_row_44
  · exact c8Terms_mem_key_row_45
  · exact c8Terms_mem_key_row_46
  · exact c8Terms_mem_key_row_47
  · exact c8Terms_mem_key_row_48
  · exact c8Terms_mem_key_row_49
  · exact c8Terms_mem_key_row_50
  · exact c8Terms_mem_key_row_51
  · exact c8Terms_mem_key_row_52
  · exact c8Terms_mem_key_row_53
  · exact c8Terms_mem_key_row_54
  · exact c8Terms_mem_key_row_55
  · exact c8Terms_mem_key_row_56
  · exact c8Terms_mem_key_row_57
  · exact c8Terms_mem_key_row_58
  · exact c8Terms_mem_key_row_59
  · exact c8Terms_mem_key_row_60
  · exact c8Terms_mem_key_row_61
  · exact c8Terms_mem_key_row_62
  · exact c8Terms_mem_key_row_63
  · exact c8Terms_mem_key_row_64
  · exact c8Terms_mem_key_row_65
  · exact c8Terms_mem_key_row_66
  · exact c8Terms_mem_key_row_67
  · exact c8Terms_mem_key_row_68
  · exact c8Terms_mem_key_row_69

lemma c8Terms_mem_key (r : Fin 70) :
    (hamTerms (c8SupportFun r)).all
      (fun x => decide (occKey x.1 ∈ c8FullKeys)) = true :=
  (List.all_eq_true.mp c8Terms_mem_key_all) r (List.mem_finRange r)

lemma c8_terms_mem (r : Fin 70) :
    ∀ x ∈ hamTerms (c8SupportFun r), ∃ i : Fin 182, x.1 = c8FullFun i := by
  intro x hx
  have hkey : occKey x.1 ∈ c8FullKeys :=
    of_decide_eq_true ((List.all_eq_true.mp (c8Terms_mem_key r)) x hx)
  rw [c8FullKeys_eq_map, List.mem_map] at hkey
  obtain ⟨i, _, hi⟩ := hkey
  exact ⟨i, occKey_inj hi.symm⟩

def c8KeyList (r : Fin 70) : List (ℕ × ℚ) :=
  (hamTerms (c8SupportFun r)).map
    (fun x => (occKey x.1, x.2 * sqrtMid (termRad (c8SupportFun r) x.1)))

def c8KeyIndex (k : ℕ) : Fin 182 :=
  (if k = 67602 then (25 : Fin 182)
      else if k < 67602 then
        (if k = 1602 then (18 : Fin 182)
            else if k < 1602 then
              (if k = 330 then (97 : Fin 182)
                  else if k < 330 then
                    (if k = 116 then (123 : Fin 182)
                        else if k < 116 then
                          (if k = 40 then (58 : Fin 182)
                              else if k < 40 then
                                (if k = 20 then (57 : Fin 182)
                                    else if k < 20 then
                                      (if k = 6 then (1 : Fin 182)
                                          else if k < 6 then
                                            (if k = 0 then (0 : Fin 182) else (0 : Fin 182))
                                          else
                                            (0 : Fin 182)
                                        )
                                    else
                                      (if k = 38 then (2 : Fin 182)
                                          else if k < 38 then
                                            (if k = 36 then (127 : Fin 182) else (0 : Fin 182))
                                          else
                                            (0 : Fin 182)
                                        )
                                  )
                              else
                                (if k = 72 then (112 : Fin 182)
                                    else if k < 72 then
                                      (if k = 48 then (93 : Fin 182)
                                          else if k < 48 then
                                            (if k = 42 then (92 : Fin 182) else (0 : Fin 182))
                                          else
                                            (0 : Fin 182)
                                        )
                                    else
                                      (if k = 110 then (122 : Fin 182)
                                          else if k < 110 then
                                            (if k = 78 then (113 : Fin 182) else (0 : Fin 182))
                                          else
                                            (0 : Fin 182)
                                        )
                                  )
                            )
                        else
                          (if k = 264 then (120 : Fin 182)
                              else if k < 264 then
                                (if k = 258 then (52 : Fin 182)
                                    else if k < 258 then
                                      (if k = 256 then (177 : Fin 182)
                                          else if k < 256 then
                                            (if k = 156 then (126 : Fin 182) else (0 : Fin 182))
                                          else
                                            (0 : Fin 182)
                                        )
                                    else
                                      (if k = 262 then (109 : Fin 182)
                                          else if k < 262 then
                                            (if k = 260 then (88 : Fin 182) else (0 : Fin 182))
                                          else
                                            (0 : Fin 182)
                                        )
                                  )
                              else
                                (if k = 326 then (13 : Fin 182)
                                    else if k < 326 then
                                      (if k = 324 then (138 : Fin 182)
                                          else if k < 324 then
                                            (if k = 266 then (125 : Fin 182) else (0 : Fin 182))
                                          else
                                            (0 : Fin 182)
                                        )
                                    else
                                      (if k = 328 then (65 : Fin 182) else (0 : Fin 182))
                                  )
                            )
                      )
                  else
                    (if k = 1298 then (37 : Fin 182)
                        else if k < 1298 then
                          (if k = 408 then (116 : Fin 182)
                              else if k < 408 then
                                (if k = 402 then (17 : Fin 182)
                                    else if k < 402 then
                                      (if k = 400 then (142 : Fin 182)
                                          else if k < 400 then
                                            (if k = 332 then (115 : Fin 182) else (0 : Fin 182))
                                          else
                                            (0 : Fin 182)
                                        )
                                    else
                                      (if k = 406 then (99 : Fin 182)
                                          else if k < 406 then
                                            (if k = 404 then (68 : Fin 182) else (0 : Fin 182))
                                          else
                                            (0 : Fin 182)
                                        )
                                  )
                              else
                                (if k = 580 then (72 : Fin 182)
                                    else if k < 580 then
                                      (if k = 578 then (24 : Fin 182)
                                          else if k < 578 then
                                            (if k = 576 then (149 : Fin 182) else (0 : Fin 182))
                                          else
                                            (0 : Fin 182)
                                        )
                                    else
                                      (if k = 1296 then (162 : Fin 182)
                                          else if k < 1296 then
                                            (if k = 582 then (101 : Fin 182) else (0 : Fin 182))
                                          else
                                            (0 : Fin 182)
                                        )
                                  )
                            )
                        else
                          (if k = 1446 then (3 : Fin 182)
                              else if k < 1446 then
                                (if k = 1304 then (117 : Fin 182)
                                    else if k < 1304 then
                                      (if k = 1302 then (103 : Fin 182)
                                          else if k < 1302 then
                                            (if k = 1300 then (78 : Fin 182) else (0 : Fin 182))
                                          else
                                            (0 : Fin 182)
                                        )
                                    else
                                      (if k = 1444 then (128 : Fin 182)
                                          else if k < 1444 then
                                            (if k = 1306 then (124 : Fin 182) else (0 : Fin 182))
                                          else
                                            (0 : Fin 182)
                                        )
                                  )
                              else
                                (if k = 1452 then (114 : Fin 182)
                                    else if k < 1452 then
                                      (if k = 1450 then (94 : Fin 182)
                                          else if k < 1450 then
                                            (if k = 1448 then (59 : Fin 182) else (0 : Fin 182))
                                          else
                                            (0 : Fin 182)
                                        )
                                    else
                                      (if k = 1600 then (143 : Fin 182) else (0 : Fin 182))
                                  )
                            )
                      )
                )
            else
              (if k = 4626 then (19 : Fin 182)
                  else if k < 4626 then
                    (if k = 2308 then (75 : Fin 182)
                        else if k < 2308 then
                          (if k = 1770 then (102 : Fin 182)
                              else if k < 1770 then
                                (if k = 1764 then (152 : Fin 182)
                                    else if k < 1764 then
                                      (if k = 1606 then (100 : Fin 182)
                                          else if k < 1606 then
                                            (if k = 1604 then (69 : Fin 182) else (0 : Fin 182))
                                          else
                                            (0 : Fin 182)
                                        )
                                    else
                                      (if k = 1768 then (74 : Fin 182)
                                          else if k < 1768 then
                                            (if k = 1766 then (27 : Fin 182) else (0 : Fin 182))
                                          else
                                            (0 : Fin 182)
                                        )
                                  )
                              else
                                (if k = 2120 then (76 : Fin 182)
                                    else if k < 2120 then
                                      (if k = 2118 then (31 : Fin 182)
                                          else if k < 2118 then
                                            (if k = 2116 then (156 : Fin 182) else (0 : Fin 182))
                                          else
                                            (0 : Fin 182)
                                        )
                                    else
                                      (if k = 2306 then (28 : Fin 182)
                                          else if k < 2306 then
                                            (if k = 2304 then (153 : Fin 182) else (0 : Fin 182))
                                          else
                                            (0 : Fin 182)
                                        )
                                  )
                            )
                        else
                          (if k = 4356 then (129 : Fin 182)
                              else if k < 4356 then
                                (if k = 4100 then (79 : Fin 182)
                                    else if k < 4100 then
                                      (if k = 4098 then (38 : Fin 182)
                                          else if k < 4098 then
                                            (if k = 4096 then (163 : Fin 182) else (0 : Fin 182))
                                          else
                                            (0 : Fin 182)
                                        )
                                    else
                                      (if k = 4104 then (118 : Fin 182)
                                          else if k < 4104 then
                                            (if k = 4102 then (104 : Fin 182) else (0 : Fin 182))
                                          else
                                            (0 : Fin 182)
                                        )
                                  )
                              else
                                (if k = 4362 then (95 : Fin 182)
                                    else if k < 4362 then
                                      (if k = 4360 then (60 : Fin 182)
                                          else if k < 4360 then
                                            (if k = 4358 then (4 : Fin 182) else (0 : Fin 182))
                                          else
                                            (0 : Fin 182)
                                        )
                                    else
                                      (if k = 4624 then (144 : Fin 182) else (0 : Fin 182))
                                  )
                            )
                      )
                  else
                    (if k = 12102 then (36 : Fin 182)
                        else if k < 12102 then
                          (if k = 5188 then (77 : Fin 182)
                              else if k < 5188 then
                                (if k = 4902 then (29 : Fin 182)
                                    else if k < 4902 then
                                      (if k = 4900 then (154 : Fin 182)
                                          else if k < 4900 then
                                            (if k = 4628 then (70 : Fin 182) else (0 : Fin 182))
                                          else
                                            (0 : Fin 182)
                                        )
                                    else
                                      (if k = 5186 then (33 : Fin 182)
                                          else if k < 5186 then
                                            (if k = 5184 then (158 : Fin 182) else (0 : Fin 182))
                                          else
                                            (0 : Fin 182)
                                        )
                                  )
                              else
                                (if k = 6084 then (159 : Fin 182)
                                    else if k < 6084 then
                                      (if k = 5778 then (35 : Fin 182)
                                          else if k < 5778 then
                                            (if k = 5776 then (160 : Fin 182) else (0 : Fin 182))
                                          else
                                            (0 : Fin 182)
                                        )
                                    else
                                      (if k = 12100 then (161 : Fin 182)
                                          else if k < 12100 then
                                            (if k = 6086 then (34 : Fin 182) else (0 : Fin 182))
                                          else
                                            (0 : Fin 182)
                                        )
                                  )
                            )
                        else
                          (if k = 66564 then (139 : Fin 182)
                              else if k < 66564 then
                                (if k = 65540 then (89 : Fin 182)
                                    else if k < 65540 then
                                      (if k = 65538 then (53 : Fin 182)
                                          else if k < 65538 then
                                            (if k = 65536 then (178 : Fin 182) else (0 : Fin 182))
                                          else
                                            (0 : Fin 182)
                                        )
                                    else
                                      (if k = 65544 then (121 : Fin 182)
                                          else if k < 65544 then
                                            (if k = 65542 then (110 : Fin 182) else (0 : Fin 182))
                                          else
                                            (0 : Fin 182)
                                        )
                                  )
                              else
                                (if k = 66570 then (98 : Fin 182)
                                    else if k < 66570 then
                                      (if k = 66568 then (66 : Fin 182)
                                          else if k < 66568 then
                                            (if k = 66566 then (14 : Fin 182) else (0 : Fin 182))
                                          else
                                            (0 : Fin 182)
                                        )
                                    else
                                      (if k = 67600 then (150 : Fin 182) else (0 : Fin 182))
                                  )
                            )
                      )
                )
          )
      else
        (if k = 1684806 then (15 : Fin 182)
            else if k < 1684806 then
              (if k = 163218 then (21 : Fin 182)
                  else if k < 163218 then
                    (if k = 107586 then (20 : Fin 182)
                        else if k < 107586 then
                          (if k = 104980 then (80 : Fin 182)
                              else if k < 104980 then
                                (if k = 68646 then (32 : Fin 182)
                                    else if k < 68646 then
                                      (if k = 68644 then (157 : Fin 182)
                                          else if k < 68644 then
                                            (if k = 67604 then (73 : Fin 182) else (0 : Fin 182))
                                          else
                                            (0 : Fin 182)
                                        )
                                    else
                                      (if k = 104978 then (39 : Fin 182)
                                          else if k < 104978 then
                                            (if k = 104976 then (164 : Fin 182) else (0 : Fin 182))
                                          else
                                            (0 : Fin 182)
                                        )
                                  )
                              else
                                (if k = 106278 then (5 : Fin 182)
                                    else if k < 106278 then
                                      (if k = 106276 then (130 : Fin 182)
                                          else if k < 106276 then
                                            (if k = 104982 then (105 : Fin 182) else (0 : Fin 182))
                                          else
                                            (0 : Fin 182)
                                        )
                                    else
                                      (if k = 107584 then (145 : Fin 182)
                                          else if k < 107584 then
                                            (if k = 106280 then (61 : Fin 182) else (0 : Fin 182))
                                          else
                                            (0 : Fin 182)
                                        )
                                  )
                            )
                        else
                          (if k = 161604 then (132 : Fin 182)
                              else if k < 161604 then
                                (if k = 160004 then (82 : Fin 182)
                                    else if k < 160004 then
                                      (if k = 160002 then (42 : Fin 182)
                                          else if k < 160002 then
                                            (if k = 160000 then (167 : Fin 182) else (0 : Fin 182))
                                          else
                                            (0 : Fin 182)
                                        )
                                    else
                                      (if k = 160008 then (119 : Fin 182)
                                          else if k < 160008 then
                                            (if k = 160006 then (106 : Fin 182) else (0 : Fin 182))
                                          else
                                            (0 : Fin 182)
                                        )
                                  )
                              else
                                (if k = 161610 then (96 : Fin 182)
                                    else if k < 161610 then
                                      (if k = 161608 then (62 : Fin 182)
                                          else if k < 161608 then
                                            (if k = 161606 then (7 : Fin 182) else (0 : Fin 182))
                                          else
                                            (0 : Fin 182)
                                        )
                                    else
                                      (if k = 163216 then (146 : Fin 182) else (0 : Fin 182))
                                  )
                            )
                      )
                  else
                    (if k = 238146 then (22 : Fin 182)
                        else if k < 238146 then
                          (if k = 234260 then (83 : Fin 182)
                              else if k < 234260 then
                                (if k = 164838 then (30 : Fin 182)
                                    else if k < 164838 then
                                      (if k = 164836 then (155 : Fin 182)
                                          else if k < 164836 then
                                            (if k = 163220 then (71 : Fin 182) else (0 : Fin 182))
                                          else
                                            (0 : Fin 182)
                                        )
                                    else
                                      (if k = 234258 then (43 : Fin 182)
                                          else if k < 234258 then
                                            (if k = 234256 then (168 : Fin 182) else (0 : Fin 182))
                                          else
                                            (0 : Fin 182)
                                        )
                                  )
                              else
                                (if k = 236198 then (8 : Fin 182)
                                    else if k < 236198 then
                                      (if k = 236196 then (133 : Fin 182)
                                          else if k < 236196 then
                                            (if k = 234262 then (107 : Fin 182) else (0 : Fin 182))
                                          else
                                            (0 : Fin 182)
                                        )
                                    else
                                      (if k = 238144 then (147 : Fin 182)
                                          else if k < 238144 then
                                            (if k = 236200 then (63 : Fin 182) else (0 : Fin 182))
                                          else
                                            (0 : Fin 182)
                                        )
                                  )
                            )
                        else
                          (if k = 1679616 then (179 : Fin 182)
                              else if k < 1679616 then
                                (if k = 331780 then (84 : Fin 182)
                                    else if k < 331780 then
                                      (if k = 331778 then (44 : Fin 182)
                                          else if k < 331778 then
                                            (if k = 331776 then (169 : Fin 182) else (0 : Fin 182))
                                          else
                                            (0 : Fin 182)
                                        )
                                    else
                                      (if k = 334086 then (9 : Fin 182)
                                          else if k < 334086 then
                                            (if k = 334084 then (134 : Fin 182) else (0 : Fin 182))
                                          else
                                            (0 : Fin 182)
                                        )
                                  )
                              else
                                (if k = 1679622 then (111 : Fin 182)
                                    else if k < 1679622 then
                                      (if k = 1679620 then (90 : Fin 182)
                                          else if k < 1679620 then
                                            (if k = 1679618 then (54 : Fin 182) else (0 : Fin 182))
                                          else
                                            (0 : Fin 182)
                                        )
                                    else
                                      (if k = 1684804 then (140 : Fin 182) else (0 : Fin 182))
                                  )
                            )
                      )
                )
            else
              (if k = 3755844 then (136 : Fin 182)
                  else if k < 3755844 then
                    (if k = 3111698 then (46 : Fin 182)
                        else if k < 3111698 then
                          (if k = 2085140 then (81 : Fin 182)
                              else if k < 2085140 then
                                (if k = 1690002 then (26 : Fin 182)
                                    else if k < 1690002 then
                                      (if k = 1690000 then (151 : Fin 182)
                                          else if k < 1690000 then
                                            (if k = 1684808 then (67 : Fin 182) else (0 : Fin 182))
                                          else
                                            (0 : Fin 182)
                                        )
                                    else
                                      (if k = 2085138 then (40 : Fin 182)
                                          else if k < 2085138 then
                                            (if k = 2085136 then (165 : Fin 182) else (0 : Fin 182))
                                          else
                                            (0 : Fin 182)
                                        )
                                  )
                              else
                                (if k = 2560000 then (170 : Fin 182)
                                    else if k < 2560000 then
                                      (if k = 2090918 then (6 : Fin 182)
                                          else if k < 2090918 then
                                            (if k = 2090916 then (131 : Fin 182) else (0 : Fin 182))
                                          else
                                            (0 : Fin 182)
                                        )
                                    else
                                      (if k = 3111696 then (171 : Fin 182)
                                          else if k < 3111696 then
                                            (if k = 2560002 then (45 : Fin 182) else (0 : Fin 182))
                                          else
                                            (0 : Fin 182)
                                        )
                                  )
                            )
                        else
                          (if k = 3125824 then (148 : Fin 182)
                              else if k < 3125824 then
                                (if k = 3118756 then (135 : Fin 182)
                                    else if k < 3118756 then
                                      (if k = 3111702 then (108 : Fin 182)
                                          else if k < 3111702 then
                                            (if k = 3111700 then (85 : Fin 182) else (0 : Fin 182))
                                          else
                                            (0 : Fin 182)
                                        )
                                    else
                                      (if k = 3118760 then (64 : Fin 182)
                                          else if k < 3118760 then
                                            (if k = 3118758 then (10 : Fin 182) else (0 : Fin 182))
                                          else
                                            (0 : Fin 182)
                                        )
                                  )
                              else
                                (if k = 3748098 then (47 : Fin 182)
                                    else if k < 3748098 then
                                      (if k = 3748096 then (172 : Fin 182)
                                          else if k < 3748096 then
                                            (if k = 3125826 then (23 : Fin 182) else (0 : Fin 182))
                                          else
                                            (0 : Fin 182)
                                        )
                                    else
                                      (if k = 3748100 then (86 : Fin 182) else (0 : Fin 182))
                                  )
                            )
                      )
                  else
                    (if k = 26873856 then (174 : Fin 182)
                        else if k < 26873856 then
                          (if k = 16777220 then (91 : Fin 182)
                              else if k < 16777220 then
                                (if k = 4477458 then (48 : Fin 182)
                                    else if k < 4477458 then
                                      (if k = 4477456 then (173 : Fin 182)
                                          else if k < 4477456 then
                                            (if k = 3755846 then (11 : Fin 182) else (0 : Fin 182))
                                          else
                                            (0 : Fin 182)
                                        )
                                    else
                                      (if k = 16777218 then (55 : Fin 182)
                                          else if k < 16777218 then
                                            (if k = 16777216 then (180 : Fin 182) else (0 : Fin 182))
                                          else
                                            (0 : Fin 182)
                                        )
                                  )
                              else
                                (if k = 18974736 then (166 : Fin 182)
                                    else if k < 18974736 then
                                      (if k = 16793606 then (16 : Fin 182)
                                          else if k < 16793606 then
                                            (if k = 16793604 then (141 : Fin 182) else (0 : Fin 182))
                                          else
                                            (0 : Fin 182)
                                        )
                                    else
                                      (if k = 18974738 then (41 : Fin 182) else (0 : Fin 182))
                                  )
                            )
                        else
                          (if k = 29986578 then (50 : Fin 182)
                              else if k < 29986578 then
                                (if k = 26894596 then (137 : Fin 182)
                                    else if k < 26894596 then
                                      (if k = 26873860 then (87 : Fin 182)
                                          else if k < 26873860 then
                                            (if k = 26873858 then (49 : Fin 182) else (0 : Fin 182))
                                          else
                                            (0 : Fin 182)
                                        )
                                    else
                                      (if k = 29986576 then (175 : Fin 182)
                                          else if k < 29986576 then
                                            (if k = 26894598 then (12 : Fin 182) else (0 : Fin 182))
                                          else
                                            (0 : Fin 182)
                                        )
                                  )
                              else
                                (if k = 146410000 then (176 : Fin 182)
                                    else if k < 146410000 then
                                      (if k = 100000002 then (56 : Fin 182)
                                          else if k < 100000002 then
                                            (if k = 100000000 then (181 : Fin 182) else (0 : Fin 182))
                                          else
                                            (0 : Fin 182)
                                        )
                                    else
                                      (if k = 146410002 then (51 : Fin 182) else (0 : Fin 182))
                                  )
                            )
                      )
                )
          )
    )


def c8KeyListIdx (r : Fin 70) : List (ℕ × ℚ) :=
  (hamTerms (c8SupportFun r)).map
    (fun x => ((c8KeyIndex (occKey x.1)).1,
      x.2 * sqrtMid (termRad (c8SupportFun r) x.1)))

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
def addToSparse (l : List (ℕ × ℚ)) (y : ℕ × ℚ) : List (ℕ × ℚ) :=
  match l with
  | [] => [y]
  | z :: zs =>
      if z.1 = y.1 then (z.1, z.2 + y.2) :: zs
      else z :: addToSparse zs y

def aggregateSparse : List (ℕ × ℚ) → List (ℕ × ℚ)
  | [] => []
  | y :: ys => addToSparse (aggregateSparse ys) y

def sumByKey (l : List (ℕ × ℚ)) (k : ℕ) : ℚ :=
  l.foldr (fun y acc => if y.1 = k then y.2 + acc else acc) 0

@[simp] lemma sumByKey_nil (k : ℕ) : sumByKey [] k = 0 := rfl

@[simp] lemma sumByKey_cons (y : ℕ × ℚ) (l : List (ℕ × ℚ)) (k : ℕ) :
    sumByKey (y :: l) k =
      if y.1 = k then y.2 + sumByKey l k else sumByKey l k := rfl

lemma sumByKey_eq_filter (l : List (ℕ × ℚ)) (k : ℕ) :
    sumByKey l k =
      List.sum ((l.filter (fun y => decide (y.1 = k))).map (fun y => y.2)) := by
  induction l with
  | nil => simp [sumByKey]
  | cons y ys ih =>
      by_cases h : y.1 = k
      · have hd : decide (y.1 = k) = true := decide_eq_true h
        simp only [sumByKey_cons, if_pos h, List.filter_cons, hd,
          if_true, List.map_cons, List.sum_cons]
        rw [ih, add_comm]
      · have hd : decide (y.1 = k) = false := decide_eq_false h
        simp only [sumByKey_cons, if_neg h, List.filter_cons, hd,
          Bool.false_eq_true, if_false]
        exact ih

lemma sumByKey_addToSparse (l : List (ℕ × ℚ)) (y : ℕ × ℚ) (k : ℕ) :
    sumByKey (addToSparse l y) k =
      sumByKey l k + (if y.1 = k then y.2 else 0) := by
  induction l with
  | nil =>
      by_cases hy : y.1 = k <;> simp [addToSparse, sumByKey, hy]
  | cons z zs ih =>
      by_cases h : z.1 = y.1
      · simp only [addToSparse, if_pos h]
        simp [sumByKey_cons]
        split_ifs <;> simp_all [add_assoc, add_comm, add_left_comm]
      · simp only [addToSparse, if_neg h]
        rw [sumByKey_cons]
        simp only [sumByKey_cons]
        rw [ih]
        split_ifs <;> simp_all [add_assoc, add_comm, add_left_comm]

lemma sumByKey_aggregateSparse (l : List (ℕ × ℚ)) (k : ℕ) :
    sumByKey (aggregateSparse l) k = sumByKey l k := by
  induction l with
  | nil => simp [aggregateSparse]
  | cons y ys ih =>
      simp only [aggregateSparse, sumByKey_addToSparse, ih, sumByKey_cons]
      by_cases h : y.1 = k
      · simp [h, add_comm]
      · simp [h]


set_option maxHeartbeats 1000000 in
def c8SparseKeys : Fin 70 → List (ℕ × ℚ) :=
  ![
    [(0, ((17 : ℚ) / 8)), (177, ((12148001999 : ℚ) / 17179869184)),
      (1, ((230812037981 : ℚ) / 68719476736)), (52, (1 : ℚ)),
      (162, ((12148001999 : ℚ) / 17179869184)), (37, (1 : ℚ)),
      (127, ((12148001999 : ℚ) / 17179869184)), (2, (1 : ℚ)),
      (57, ((42081913349 : ℚ) / 34359738368))],
    [(0, ((115406018981 : ℚ) / 34359738368)), (177, (1 : ℚ)), (1, ((125 : ℚ) / 8)),
      (52, ((60740009995 : ℚ) / 17179869184)), (57, ((1041474220325 : ℚ) / 68719476736)),
      (88, ((42081913349 : ℚ) / 17179869184)), (162, (1 : ℚ)),
      (37, ((60740009995 : ℚ) / 17179869184)), (78, ((42081913349 : ℚ) / 17179869184)),
      (127, (1 : ℚ)), (2, ((60740009995 : ℚ) / 17179869184)),
      (58, ((42081913349 : ℚ) / 17179869184)), (92, ((162982549575 : ℚ) / 34359738368))],
    [(127, ((212590034965 : ℚ) / 34359738368)), (138, (1 : ℚ)), (2, ((205 : ℚ) / 8)),
      (13, ((60740009995 : ℚ) / 17179869184)), (58, ((1517576721045 : ℚ) / 68719476736)),
      (65, ((42081913349 : ℚ) / 17179869184)), (128, (1 : ℚ)),
      (3, ((60740009995 : ℚ) / 17179869184)), (59, ((42081913349 : ℚ) / 17179869184)),
      (0, (1 : ℚ)), (142, ((21040956675 : ℚ) / 8589934592)),
      (1, ((30370004995 : ℚ) / 8589934592)), (17, ((148782031475 : ℚ) / 17179869184)),
      (57, ((21040956675 : ℚ) / 8589934592)), (68, (6 : ℚ)),
      (93, ((162982549575 : ℚ) / 34359738368))],
    [(128, ((309774050949 : ℚ) / 34359738368)), (129, (1 : ℚ)), (3, ((285 : ℚ) / 8)),
      (4, ((60740009995 : ℚ) / 17179869184)), (59, ((1993679221765 : ℚ) / 68719476736)),
      (60, ((42081913349 : ℚ) / 17179869184)), (127, (1 : ℚ)),
      (132, ((21040956675 : ℚ) / 8589934592)), (2, ((30370004995 : ℚ) / 8589934592)),
      (7, ((148782031475 : ℚ) / 17179869184)), (58, ((21040956675 : ℚ) / 8589934592)),
      (62, (6 : ℚ)), (162, (1 : ℚ)), (143, ((21040956675 : ℚ) / 8589934592)),
      (37, ((30370004995 : ℚ) / 8589934592)), (18, ((148782031475 : ℚ) / 17179869184)),
      (78, ((21040956675 : ℚ) / 8589934592)), (69, (6 : ℚ)),
      (94, ((162982549575 : ℚ) / 34359738368))],
    [(128, (1 : ℚ)), (129, ((406958066933 : ℚ) / 34359738368)),
      (130, ((21040956675 : ℚ) / 8589934592)), (3, ((30370004995 : ℚ) / 8589934592)),
      (4, ((365 : ℚ) / 8)), (5, ((148782031475 : ℚ) / 17179869184)),
      (59, ((21040956675 : ℚ) / 8589934592)), (60, ((2469781722485 : ℚ) / 68719476736)),
      (61, (6 : ℚ)), (138, (1 : ℚ)), (133, ((21040956675 : ℚ) / 8589934592)),
      (13, ((30370004995 : ℚ) / 8589934592)), (8, ((148782031475 : ℚ) / 17179869184)),
      (65, ((21040956675 : ℚ) / 8589934592)), (63, (6 : ℚ)), (163, (1 : ℚ)),
      (144, ((21040956675 : ℚ) / 8589934592)), (38, ((30370004995 : ℚ) / 8589934592)),
      (19, ((148782031475 : ℚ) / 17179869184)), (79, ((21040956675 : ℚ) / 8589934592)),
      (70, (6 : ℚ)), (95, ((162982549575 : ℚ) / 34359738368))],
    [(132, ((406958066933 : ℚ) / 34359738368)), (133, (1 : ℚ)), (7, ((365 : ℚ) / 8)),
      (8, ((60740009995 : ℚ) / 17179869184)), (62, ((2469781722485 : ℚ) / 68719476736)),
      (63, ((42081913349 : ℚ) / 17179869184)), (128, ((5260239171 : ℚ) / 2147483648)),
      (135, ((33268673619 : ℚ) / 8589934592)), (3, ((37195507875 : ℚ) / 4294967296)),
      (10, ((235245047175 : ℚ) / 17179869184)), (59, (6 : ℚ)),
      (64, ((162982549575 : ℚ) / 17179869184)), (167, (1 : ℚ)),
      (146, ((21040956675 : ℚ) / 8589934592)), (42, ((30370004995 : ℚ) / 8589934592)),
      (21, ((148782031475 : ℚ) / 17179869184)), (82, ((21040956675 : ℚ) / 8589934592)),
      (71, (6 : ℚ)), (96, ((162982549575 : ℚ) / 34359738368))],
    [(127, (1 : ℚ)), (138, ((309774050949 : ℚ) / 34359738368)),
      (139, ((21040956675 : ℚ) / 8589934592)), (2, ((30370004995 : ℚ) / 8589934592)),
      (13, ((285 : ℚ) / 8)), (14, ((148782031475 : ℚ) / 17179869184)),
      (58, ((21040956675 : ℚ) / 8589934592)), (65, ((1993679221765 : ℚ) / 68719476736)),
      (66, (6 : ℚ)), (129, (1 : ℚ)), (4, ((60740009995 : ℚ) / 17179869184)),
      (60, ((42081913349 : ℚ) / 17179869184)), (177, (1 : ℚ)),
      (149, ((21040956675 : ℚ) / 8589934592)), (52, ((30370004995 : ℚ) / 8589934592)),
      (24, ((148782031475 : ℚ) / 17179869184)), (88, ((21040956675 : ℚ) / 8589934592)),
      (72, (6 : ℚ)), (97, ((162982549575 : ℚ) / 34359738368))],
    [(138, ((5260239171 : ℚ) / 2147483648)), (139, ((406958066933 : ℚ) / 34359738368)),
      (140, ((33268673619 : ℚ) / 8589934592)), (13, ((37195507875 : ℚ) / 4294967296)),
      (14, ((365 : ℚ) / 8)), (15, ((235245047175 : ℚ) / 17179869184)), (65, (6 : ℚ)),
      (66, ((2469781722485 : ℚ) / 68719476736)), (67, ((162982549575 : ℚ) / 17179869184)),
      (130, (1 : ℚ)), (5, ((60740009995 : ℚ) / 17179869184)),
      (61, ((42081913349 : ℚ) / 17179869184)), (178, (1 : ℚ)),
      (150, ((21040956675 : ℚ) / 8589934592)), (53, ((30370004995 : ℚ) / 8589934592)),
      (25, ((148782031475 : ℚ) / 17179869184)), (89, ((21040956675 : ℚ) / 8589934592)),
      (73, (6 : ℚ)), (98, ((162982549575 : ℚ) / 34359738368))],
    [(142, ((309774050949 : ℚ) / 34359738368)), (149, (1 : ℚ)), (17, ((285 : ℚ) / 8)),
      (24, ((60740009995 : ℚ) / 17179869184)), (68, ((1993679221765 : ℚ) / 68719476736)),
      (72, ((42081913349 : ℚ) / 17179869184)), (143, (1 : ℚ)),
      (18, ((60740009995 : ℚ) / 17179869184)), (69, ((42081913349 : ℚ) / 17179869184)),
      (127, ((5260239171 : ℚ) / 2147483648)), (152, ((33268673619 : ℚ) / 8589934592)),
      (2, ((37195507875 : ℚ) / 4294967296)), (27, ((235245047175 : ℚ) / 17179869184)),
      (58, (6 : ℚ)), (74, ((162982549575 : ℚ) / 17179869184)),
      (99, ((162982549575 : ℚ) / 34359738368))],
    [(143, ((406958066933 : ℚ) / 34359738368)), (144, (1 : ℚ)), (18, ((365 : ℚ) / 8)),
      (19, ((60740009995 : ℚ) / 17179869184)), (69, ((2469781722485 : ℚ) / 68719476736)),
      (70, ((42081913349 : ℚ) / 17179869184)), (142, (1 : ℚ)),
      (146, ((21040956675 : ℚ) / 8589934592)), (17, ((30370004995 : ℚ) / 8589934592)),
      (21, ((148782031475 : ℚ) / 17179869184)), (68, ((21040956675 : ℚ) / 8589934592)),
      (71, (6 : ℚ)), (128, ((5260239171 : ℚ) / 2147483648)),
      (153, ((33268673619 : ℚ) / 8589934592)), (3, ((37195507875 : ℚ) / 4294967296)),
      (28, ((235245047175 : ℚ) / 17179869184)), (59, (6 : ℚ)),
      (75, ((162982549575 : ℚ) / 17179869184)), (100, ((162982549575 : ℚ) / 34359738368))],
    [(142, (1 : ℚ)), (149, ((406958066933 : ℚ) / 34359738368)),
      (150, ((21040956675 : ℚ) / 8589934592)), (17, ((30370004995 : ℚ) / 8589934592)),
      (24, ((365 : ℚ) / 8)), (25, ((148782031475 : ℚ) / 17179869184)),
      (68, ((21040956675 : ℚ) / 8589934592)), (72, ((2469781722485 : ℚ) / 68719476736)),
      (73, (6 : ℚ)), (144, (1 : ℚ)), (19, ((60740009995 : ℚ) / 17179869184)),
      (70, ((42081913349 : ℚ) / 17179869184)), (138, ((5260239171 : ℚ) / 2147483648)),
      (156, ((33268673619 : ℚ) / 8589934592)), (13, ((37195507875 : ℚ) / 4294967296)),
      (31, ((235245047175 : ℚ) / 17179869184)), (65, (6 : ℚ)),
      (76, ((162982549575 : ℚ) / 17179869184)), (101, ((162982549575 : ℚ) / 34359738368))],
    [(152, ((406958066933 : ℚ) / 34359738368)), (156, (1 : ℚ)), (27, ((365 : ℚ) / 8)),
      (31, ((60740009995 : ℚ) / 17179869184)), (74, ((2469781722485 : ℚ) / 68719476736)),
      (76, ((42081913349 : ℚ) / 17179869184)), (153, (1 : ℚ)),
      (28, ((60740009995 : ℚ) / 17179869184)), (75, ((42081913349 : ℚ) / 17179869184)),
      (142, ((16634336805 : ℚ) / 4294967296)), (158, ((45453661417 : ℚ) / 8589934592)),
      (17, ((117622523625 : ℚ) / 8589934592)), (33, ((321405922185 : ℚ) / 17179869184)),
      (68, ((81491274795 : ℚ) / 8589934592)), (77, ((222676554829 : ℚ) / 17179869184)),
      (102, ((162982549575 : ℚ) / 34359738368))],
    [(162, ((212590034965 : ℚ) / 34359738368)), (163, (1 : ℚ)), (37, ((205 : ℚ) / 8)),
      (38, ((60740009995 : ℚ) / 17179869184)), (78, ((1517576721045 : ℚ) / 68719476736)),
      (79, ((42081913349 : ℚ) / 17179869184)), (0, (1 : ℚ)),
      (167, ((21040956675 : ℚ) / 8589934592)), (1, ((30370004995 : ℚ) / 8589934592)),
      (42, ((148782031475 : ℚ) / 17179869184)), (57, ((21040956675 : ℚ) / 8589934592)),
      (82, (6 : ℚ)), (128, (1 : ℚ)), (3, ((60740009995 : ℚ) / 17179869184)),
      (59, ((42081913349 : ℚ) / 17179869184)), (103, ((162982549575 : ℚ) / 34359738368))],
    [(162, (1 : ℚ)), (163, ((309774050949 : ℚ) / 34359738368)),
      (164, ((21040956675 : ℚ) / 8589934592)), (37, ((30370004995 : ℚ) / 8589934592)),
      (38, ((285 : ℚ) / 8)), (39, ((148782031475 : ℚ) / 17179869184)),
      (78, ((21040956675 : ℚ) / 8589934592)), (79, ((1993679221765 : ℚ) / 68719476736)),
      (80, (6 : ℚ)), (177, (1 : ℚ)), (168, ((21040956675 : ℚ) / 8589934592)),
      (52, ((30370004995 : ℚ) / 8589934592)), (43, ((148782031475 : ℚ) / 17179869184)),
      (88, ((21040956675 : ℚ) / 8589934592)), (83, (6 : ℚ)), (129, (1 : ℚ)),
      (4, ((60740009995 : ℚ) / 17179869184)), (60, ((42081913349 : ℚ) / 17179869184)),
      (104, ((162982549575 : ℚ) / 34359738368))],
    [(163, ((5260239171 : ℚ) / 2147483648)), (164, ((406958066933 : ℚ) / 34359738368)),
      (165, ((33268673619 : ℚ) / 8589934592)), (38, ((37195507875 : ℚ) / 4294967296)),
      (39, ((365 : ℚ) / 8)), (40, ((235245047175 : ℚ) / 17179869184)), (79, (6 : ℚ)),
      (80, ((2469781722485 : ℚ) / 68719476736)), (81, ((162982549575 : ℚ) / 17179869184)),
      (178, (1 : ℚ)), (169, ((21040956675 : ℚ) / 8589934592)),
      (53, ((30370004995 : ℚ) / 8589934592)), (44, ((148782031475 : ℚ) / 17179869184)),
      (89, ((21040956675 : ℚ) / 8589934592)), (84, (6 : ℚ)), (130, (1 : ℚ)),
      (5, ((60740009995 : ℚ) / 17179869184)), (61, ((42081913349 : ℚ) / 17179869184)),
      (105, ((162982549575 : ℚ) / 34359738368))],
    [(167, ((309774050949 : ℚ) / 34359738368)), (168, (1 : ℚ)), (42, ((285 : ℚ) / 8)),
      (43, ((60740009995 : ℚ) / 17179869184)), (82, ((1993679221765 : ℚ) / 68719476736)),
      (83, ((42081913349 : ℚ) / 17179869184)), (162, ((5260239171 : ℚ) / 2147483648)),
      (171, ((33268673619 : ℚ) / 8589934592)), (37, ((37195507875 : ℚ) / 4294967296)),
      (46, ((235245047175 : ℚ) / 17179869184)), (78, (6 : ℚ)),
      (85, ((162982549575 : ℚ) / 17179869184)), (132, (1 : ℚ)),
      (7, ((60740009995 : ℚ) / 17179869184)), (62, ((42081913349 : ℚ) / 17179869184)),
      (106, ((162982549575 : ℚ) / 34359738368))],
    [(167, (1 : ℚ)), (168, ((406958066933 : ℚ) / 34359738368)),
      (169, ((21040956675 : ℚ) / 8589934592)), (42, ((30370004995 : ℚ) / 8589934592)),
      (43, ((365 : ℚ) / 8)), (44, ((148782031475 : ℚ) / 17179869184)),
      (82, ((21040956675 : ℚ) / 8589934592)), (83, ((2469781722485 : ℚ) / 68719476736)),
      (84, (6 : ℚ)), (163, ((5260239171 : ℚ) / 2147483648)),
      (172, ((33268673619 : ℚ) / 8589934592)), (38, ((37195507875 : ℚ) / 4294967296)),
      (47, ((235245047175 : ℚ) / 17179869184)), (79, (6 : ℚ)),
      (86, ((162982549575 : ℚ) / 17179869184)), (133, (1 : ℚ)),
      (8, ((60740009995 : ℚ) / 17179869184)), (63, ((42081913349 : ℚ) / 17179869184)),
      (107, ((162982549575 : ℚ) / 34359738368))],
    [(171, ((406958066933 : ℚ) / 34359738368)), (172, (1 : ℚ)), (46, ((365 : ℚ) / 8)),
      (47, ((60740009995 : ℚ) / 17179869184)), (85, ((2469781722485 : ℚ) / 68719476736)),
      (86, ((42081913349 : ℚ) / 17179869184)), (167, ((16634336805 : ℚ) / 4294967296)),
      (174, ((45453661417 : ℚ) / 8589934592)), (42, ((117622523625 : ℚ) / 8589934592)),
      (49, ((321405922185 : ℚ) / 17179869184)), (82, ((81491274795 : ℚ) / 8589934592)),
      (87, ((222676554829 : ℚ) / 17179869184)), (135, (1 : ℚ)),
      (10, ((60740009995 : ℚ) / 17179869184)), (64, ((42081913349 : ℚ) / 17179869184)),
      (108, ((162982549575 : ℚ) / 34359738368))],
    [(0, (1 : ℚ)), (177, ((212590034965 : ℚ) / 34359738368)),
      (178, ((21040956675 : ℚ) / 8589934592)), (1, ((30370004995 : ℚ) / 8589934592)),
      (52, ((205 : ℚ) / 8)), (53, ((148782031475 : ℚ) / 17179869184)),
      (57, ((21040956675 : ℚ) / 8589934592)), (88, ((1517576721045 : ℚ) / 68719476736)),
      (89, (6 : ℚ)), (163, (1 : ℚ)), (38, ((60740009995 : ℚ) / 17179869184)),
      (79, ((42081913349 : ℚ) / 17179869184)), (138, (1 : ℚ)),
      (13, ((60740009995 : ℚ) / 17179869184)), (65, ((42081913349 : ℚ) / 17179869184)),
      (109, ((162982549575 : ℚ) / 34359738368))],
    [(177, ((5260239171 : ℚ) / 2147483648)), (178, ((309774050949 : ℚ) / 34359738368)),
      (179, ((33268673619 : ℚ) / 8589934592)), (52, ((37195507875 : ℚ) / 4294967296)),
      (53, ((285 : ℚ) / 8)), (54, ((235245047175 : ℚ) / 17179869184)), (88, (6 : ℚ)),
      (89, ((1993679221765 : ℚ) / 68719476736)), (90, ((162982549575 : ℚ) / 17179869184)),
      (164, (1 : ℚ)), (39, ((60740009995 : ℚ) / 17179869184)),
      (80, ((42081913349 : ℚ) / 17179869184)), (139, (1 : ℚ)),
      (14, ((60740009995 : ℚ) / 17179869184)), (66, ((42081913349 : ℚ) / 17179869184)),
      (110, ((162982549575 : ℚ) / 34359738368))],
    [(178, ((16634336805 : ℚ) / 4294967296)), (179, ((406958066933 : ℚ) / 34359738368)),
      (180, ((45453661417 : ℚ) / 8589934592)), (53, ((117622523625 : ℚ) / 8589934592)),
      (54, ((365 : ℚ) / 8)), (55, ((321405922185 : ℚ) / 17179869184)),
      (89, ((81491274795 : ℚ) / 8589934592)), (90, ((2469781722485 : ℚ) / 68719476736)),
      (91, ((222676554829 : ℚ) / 17179869184)), (165, (1 : ℚ)),
      (40, ((60740009995 : ℚ) / 17179869184)), (81, ((42081913349 : ℚ) / 17179869184)),
      (140, (1 : ℚ)), (15, ((60740009995 : ℚ) / 17179869184)),
      (67, ((42081913349 : ℚ) / 17179869184)), (111, ((162982549575 : ℚ) / 34359738368))],
    [(1, ((260368555125 : ℚ) / 17179869184)), (52, ((10520478339 : ℚ) / 4294967296)),
      (57, ((329 : ℚ) / 8)), (88, ((109332017991 : ℚ) / 17179869184)),
      (92, ((2399499481185 : ℚ) / 68719476736)), (109, ((66537347239 : ℚ) / 17179869184)),
      (37, ((10520478339 : ℚ) / 4294967296)), (78, ((109332017991 : ℚ) / 17179869184)),
      (103, ((66537347239 : ℚ) / 17179869184)), (2, ((10520478339 : ℚ) / 4294967296)),
      (58, ((109332017991 : ℚ) / 17179869184)), (93, ((66537347239 : ℚ) / 17179869184)),
      (0, ((5260239171 : ℚ) / 4294967296)), (112, ((352082547389 : ℚ) / 34359738368))],
    [(2, ((379394180325 : ℚ) / 17179869184)), (13, ((10520478339 : ℚ) / 4294967296)),
      (58, ((473 : ℚ) / 8)), (65, ((109332017991 : ℚ) / 17179869184)),
      (93, ((3152283632145 : ℚ) / 68719476736)), (97, ((66537347239 : ℚ) / 17179869184)),
      (3, ((10520478339 : ℚ) / 4294967296)), (59, ((109332017991 : ℚ) / 17179869184)),
      (94, ((66537347239 : ℚ) / 17179869184)), (1, ((5260239171 : ℚ) / 2147483648)),
      (17, (6 : ℚ)), (57, ((54666008991 : ℚ) / 8589934592)),
      (68, ((267807656655 : ℚ) / 17179869184)), (92, ((33268673619 : ℚ) / 8589934592)),
      (99, ((162982549575 : ℚ) / 17179869184)), (127, ((5260239171 : ℚ) / 4294967296)),
      (113, ((352082547389 : ℚ) / 34359738368))],
    [(3, ((498419805525 : ℚ) / 17179869184)), (4, ((10520478339 : ℚ) / 4294967296)),
      (59, ((617 : ℚ) / 8)), (60, ((109332017991 : ℚ) / 17179869184)),
      (94, ((3905067783105 : ℚ) / 68719476736)), (95, ((66537347239 : ℚ) / 17179869184)),
      (2, ((5260239171 : ℚ) / 2147483648)), (7, (6 : ℚ)),
      (58, ((54666008991 : ℚ) / 8589934592)), (62, ((267807656655 : ℚ) / 17179869184)),
      (93, ((33268673619 : ℚ) / 8589934592)), (96, ((162982549575 : ℚ) / 17179869184)),
      (37, ((5260239171 : ℚ) / 2147483648)), (18, (6 : ℚ)),
      (78, ((54666008991 : ℚ) / 8589934592)), (69, ((267807656655 : ℚ) / 17179869184)),
      (103, ((33268673619 : ℚ) / 8589934592)), (100, ((162982549575 : ℚ) / 17179869184)),
      (128, ((5260239171 : ℚ) / 4294967296)), (114, ((352082547389 : ℚ) / 34359738368))],
    [(2, ((5260239171 : ℚ) / 2147483648)), (13, ((498419805525 : ℚ) / 17179869184)),
      (14, (6 : ℚ)), (58, ((54666008991 : ℚ) / 8589934592)), (65, ((617 : ℚ) / 8)),
      (66, ((267807656655 : ℚ) / 17179869184)), (93, ((33268673619 : ℚ) / 8589934592)),
      (97, ((3905067783105 : ℚ) / 68719476736)), (98, ((162982549575 : ℚ) / 17179869184)),
      (4, ((10520478339 : ℚ) / 4294967296)), (60, ((109332017991 : ℚ) / 17179869184)),
      (95, ((66537347239 : ℚ) / 17179869184)), (52, ((5260239171 : ℚ) / 2147483648)),
      (24, (6 : ℚ)), (88, ((54666008991 : ℚ) / 8589934592)),
      (72, ((267807656655 : ℚ) / 17179869184)), (109, ((33268673619 : ℚ) / 8589934592)),
      (101, ((162982549575 : ℚ) / 17179869184)), (138, ((5260239171 : ℚ) / 4294967296)),
      (115, ((352082547389 : ℚ) / 34359738368))],
    [(17, ((498419805525 : ℚ) / 17179869184)), (24, ((10520478339 : ℚ) / 4294967296)),
      (68, ((617 : ℚ) / 8)), (72, ((109332017991 : ℚ) / 17179869184)),
      (99, ((3905067783105 : ℚ) / 68719476736)), (101, ((66537347239 : ℚ) / 17179869184)),
      (18, ((10520478339 : ℚ) / 4294967296)), (69, ((109332017991 : ℚ) / 17179869184)),
      (100, ((66537347239 : ℚ) / 17179869184)), (2, ((6442450947 : ℚ) / 1073741824)),
      (27, ((40745637393 : ℚ) / 4294967296)), (58, ((66951914175 : ℚ) / 4294967296)),
      (74, ((423441084915 : ℚ) / 17179869184)), (93, ((40745637393 : ℚ) / 4294967296)),
      (102, (15 : ℚ)), (142, ((5260239171 : ℚ) / 4294967296)),
      (116, ((352082547389 : ℚ) / 34359738368))],
    [(37, ((379394180325 : ℚ) / 17179869184)), (38, ((10520478339 : ℚ) / 4294967296)),
      (78, ((473 : ℚ) / 8)), (79, ((109332017991 : ℚ) / 17179869184)),
      (103, ((3152283632145 : ℚ) / 68719476736)), (104, ((66537347239 : ℚ) / 17179869184)),
      (1, ((5260239171 : ℚ) / 2147483648)), (42, (6 : ℚ)),
      (57, ((54666008991 : ℚ) / 8589934592)), (82, ((267807656655 : ℚ) / 17179869184)),
      (92, ((33268673619 : ℚ) / 8589934592)), (106, ((162982549575 : ℚ) / 17179869184)),
      (3, ((10520478339 : ℚ) / 4294967296)), (59, ((109332017991 : ℚ) / 17179869184)),
      (94, ((66537347239 : ℚ) / 17179869184)), (162, ((5260239171 : ℚ) / 4294967296)),
      (117, ((352082547389 : ℚ) / 34359738368))],
    [(37, ((5260239171 : ℚ) / 2147483648)), (38, ((498419805525 : ℚ) / 17179869184)),
      (39, (6 : ℚ)), (78, ((54666008991 : ℚ) / 8589934592)), (79, ((617 : ℚ) / 8)),
      (80, ((267807656655 : ℚ) / 17179869184)), (103, ((33268673619 : ℚ) / 8589934592)),
      (104, ((3905067783105 : ℚ) / 68719476736)), (105, ((162982549575 : ℚ) / 17179869184)),
      (52, ((5260239171 : ℚ) / 2147483648)), (43, (6 : ℚ)),
      (88, ((54666008991 : ℚ) / 8589934592)), (83, ((267807656655 : ℚ) / 17179869184)),
      (109, ((33268673619 : ℚ) / 8589934592)), (107, ((162982549575 : ℚ) / 17179869184)),
      (4, ((10520478339 : ℚ) / 4294967296)), (60, ((109332017991 : ℚ) / 17179869184)),
      (95, ((66537347239 : ℚ) / 17179869184)), (163, ((5260239171 : ℚ) / 4294967296)),
      (118, ((352082547389 : ℚ) / 34359738368))],
    [(42, ((498419805525 : ℚ) / 17179869184)), (43, ((10520478339 : ℚ) / 4294967296)),
      (82, ((617 : ℚ) / 8)), (83, ((109332017991 : ℚ) / 17179869184)),
      (106, ((3905067783105 : ℚ) / 68719476736)), (107, ((66537347239 : ℚ) / 17179869184)),
      (37, ((6442450947 : ℚ) / 1073741824)), (46, ((40745637393 : ℚ) / 4294967296)),
      (78, ((66951914175 : ℚ) / 4294967296)), (85, ((423441084915 : ℚ) / 17179869184)),
      (103, ((40745637393 : ℚ) / 4294967296)), (108, (15 : ℚ)),
      (7, ((10520478339 : ℚ) / 4294967296)), (62, ((109332017991 : ℚ) / 17179869184)),
      (96, ((66537347239 : ℚ) / 17179869184)), (167, ((5260239171 : ℚ) / 4294967296)),
      (119, ((352082547389 : ℚ) / 34359738368))],
    [(1, ((5260239171 : ℚ) / 2147483648)), (52, ((379394180325 : ℚ) / 17179869184)),
      (53, (6 : ℚ)), (57, ((54666008991 : ℚ) / 8589934592)), (88, ((473 : ℚ) / 8)),
      (89, ((267807656655 : ℚ) / 17179869184)), (92, ((33268673619 : ℚ) / 8589934592)),
      (109, ((3152283632145 : ℚ) / 68719476736)), (110, ((162982549575 : ℚ) / 17179869184)),
      (38, ((10520478339 : ℚ) / 4294967296)), (79, ((109332017991 : ℚ) / 17179869184)),
      (104, ((66537347239 : ℚ) / 17179869184)), (13, ((10520478339 : ℚ) / 4294967296)),
      (65, ((109332017991 : ℚ) / 17179869184)), (97, ((66537347239 : ℚ) / 17179869184)),
      (177, ((5260239171 : ℚ) / 4294967296)), (120, ((352082547389 : ℚ) / 34359738368))],
    [(52, ((6442450947 : ℚ) / 1073741824)), (53, ((498419805525 : ℚ) / 17179869184)),
      (54, ((40745637393 : ℚ) / 4294967296)), (88, ((66951914175 : ℚ) / 4294967296)),
      (89, ((617 : ℚ) / 8)), (90, ((423441084915 : ℚ) / 17179869184)),
      (109, ((40745637393 : ℚ) / 4294967296)), (110, ((3905067783105 : ℚ) / 68719476736)),
      (111, (15 : ℚ)), (39, ((10520478339 : ℚ) / 4294967296)),
      (80, ((109332017991 : ℚ) / 17179869184)), (105, ((66537347239 : ℚ) / 17179869184)),
      (14, ((10520478339 : ℚ) / 4294967296)), (66, ((109332017991 : ℚ) / 17179869184)),
      (98, ((66537347239 : ℚ) / 17179869184)), (178, ((5260239171 : ℚ) / 4294967296)),
      (121, ((352082547389 : ℚ) / 34359738368))],
    [(57, ((1199749740975 : ℚ) / 34359738368)), (88, ((33268673625 : ℚ) / 8589934592)),
      (92, ((629 : ℚ) / 8)), (109, ((157924025987 : ℚ) / 17179869184)),
      (112, ((4306839357279 : ℚ) / 68719476736)), (120, ((90907322835 : ℚ) / 17179869184)),
      (78, ((33268673625 : ℚ) / 8589934592)), (103, ((157924025987 : ℚ) / 17179869184)),
      (117, ((90907322835 : ℚ) / 17179869184)), (58, ((33268673625 : ℚ) / 8589934592)),
      (93, ((157924025987 : ℚ) / 17179869184)), (113, ((90907322835 : ℚ) / 17179869184)),
      (1, ((20372818725 : ℚ) / 4294967296)), (122, ((609824860535 : ℚ) / 34359738368))],
    [(58, ((1576141816575 : ℚ) / 34359738368)), (65, ((33268673625 : ℚ) / 8589934592)),
      (93, ((837 : ℚ) / 8)), (97, ((157924025987 : ℚ) / 17179869184)),
      (113, ((5335338308271 : ℚ) / 68719476736)), (115, ((90907322835 : ℚ) / 17179869184)),
      (59, ((33268673625 : ℚ) / 8589934592)), (94, ((157924025987 : ℚ) / 17179869184)),
      (114, ((90907322835 : ℚ) / 17179869184)), (57, ((16634336805 : ℚ) / 4294967296)),
      (68, ((81491274795 : ℚ) / 8589934592)), (92, ((78962012987 : ℚ) / 8589934592)),
      (99, ((386833281835 : ℚ) / 17179869184)), (112, ((45453661417 : ℚ) / 8589934592)),
      (116, ((222676554829 : ℚ) / 17179869184)), (2, ((20372818725 : ℚ) / 4294967296)),
      (123, ((609824860535 : ℚ) / 34359738368))],
    [(78, ((1576141816575 : ℚ) / 34359738368)), (79, ((33268673625 : ℚ) / 8589934592)),
      (103, ((837 : ℚ) / 8)), (104, ((157924025987 : ℚ) / 17179869184)),
      (117, ((5335338308271 : ℚ) / 68719476736)), (118, ((90907322835 : ℚ) / 17179869184)),
      (57, ((16634336805 : ℚ) / 4294967296)), (82, ((81491274795 : ℚ) / 8589934592)),
      (92, ((78962012987 : ℚ) / 8589934592)), (106, ((386833281835 : ℚ) / 17179869184)),
      (112, ((45453661417 : ℚ) / 8589934592)), (119, ((222676554829 : ℚ) / 17179869184)),
      (59, ((33268673625 : ℚ) / 8589934592)), (94, ((157924025987 : ℚ) / 17179869184)),
      (114, ((90907322835 : ℚ) / 17179869184)), (37, ((20372818725 : ℚ) / 4294967296)),
      (124, ((609824860535 : ℚ) / 34359738368))],
    [(57, ((16634336805 : ℚ) / 4294967296)), (88, ((1576141816575 : ℚ) / 34359738368)),
      (89, ((81491274795 : ℚ) / 8589934592)), (92, ((78962012987 : ℚ) / 8589934592)),
      (109, ((837 : ℚ) / 8)), (110, ((386833281835 : ℚ) / 17179869184)),
      (112, ((45453661417 : ℚ) / 8589934592)), (120, ((5335338308271 : ℚ) / 68719476736)),
      (121, ((222676554829 : ℚ) / 17179869184)), (79, ((33268673625 : ℚ) / 8589934592)),
      (104, ((157924025987 : ℚ) / 17179869184)), (118, ((90907322835 : ℚ) / 17179869184)),
      (65, ((33268673625 : ℚ) / 8589934592)), (97, ((157924025987 : ℚ) / 17179869184)),
      (115, ((90907322835 : ℚ) / 17179869184)), (52, ((20372818725 : ℚ) / 4294967296)),
      (125, ((609824860535 : ℚ) / 34359738368))],
    [(92, ((538354919417 : ℚ) / 8589934592)), (109, ((11363415357 : ℚ) / 2147483648)),
      (112, ((1025 : ℚ) / 8)), (120, ((206516033983 : ℚ) / 17179869184)),
      (122, ((6763775807321 : ℚ) / 68719476736)), (125, ((115246066019 : ℚ) / 17179869184)),
      (103, ((11363415357 : ℚ) / 2147483648)), (117, ((206516033983 : ℚ) / 17179869184)),
      (124, ((115246066019 : ℚ) / 17179869184)), (93, ((11363415357 : ℚ) / 2147483648)),
      (113, ((206516033983 : ℚ) / 17179869184)), (123, ((115246066019 : ℚ) / 17179869184)),
      (57, ((22005159225 : ℚ) / 2147483648)), (126, ((936263466329 : ℚ) / 34359738368))],
    [(127, ((33 : ℚ) / 8)), (138, ((12148001999 : ℚ) / 17179869184)),
      (2, ((425180069965 : ℚ) / 68719476736)), (13, (1 : ℚ)),
      (128, ((12148001999 : ℚ) / 17179869184)), (3, (1 : ℚ)),
      (0, ((6074000999 : ℚ) / 8589934592)), (142, ((29756406295 : ℚ) / 17179869184)),
      (1, (1 : ℚ)), (17, ((42081913349 : ℚ) / 17179869184)),
      (58, ((42081913349 : ℚ) / 34359738368))],
    [(128, ((49 : ℚ) / 8)), (129, ((12148001999 : ℚ) / 17179869184)),
      (3, ((619548101949 : ℚ) / 68719476736)), (4, (1 : ℚ)),
      (127, ((6074000999 : ℚ) / 8589934592)), (132, ((29756406295 : ℚ) / 17179869184)),
      (2, (1 : ℚ)), (7, ((42081913349 : ℚ) / 17179869184)),
      (162, ((6074000999 : ℚ) / 8589934592)), (143, ((29756406295 : ℚ) / 17179869184)),
      (37, (1 : ℚ)), (18, ((42081913349 : ℚ) / 17179869184)),
      (59, ((42081913349 : ℚ) / 34359738368))],
    [(128, ((6074000999 : ℚ) / 8589934592)), (129, ((65 : ℚ) / 8)),
      (130, ((29756406295 : ℚ) / 17179869184)), (3, (1 : ℚ)),
      (4, ((813916133933 : ℚ) / 68719476736)), (5, ((42081913349 : ℚ) / 17179869184)),
      (138, ((6074000999 : ℚ) / 8589934592)), (133, ((29756406295 : ℚ) / 17179869184)),
      (13, (1 : ℚ)), (8, ((42081913349 : ℚ) / 17179869184)),
      (163, ((6074000999 : ℚ) / 8589934592)), (144, ((29756406295 : ℚ) / 17179869184)),
      (38, (1 : ℚ)), (19, ((42081913349 : ℚ) / 17179869184)),
      (60, ((42081913349 : ℚ) / 34359738368))],
    [(129, ((7439101575 : ℚ) / 4294967296)), (130, ((81 : ℚ) / 8)),
      (131, ((47049009435 : ℚ) / 17179869184)), (4, ((10520478339 : ℚ) / 4294967296)),
      (5, ((1008284165917 : ℚ) / 68719476736)), (6, ((66537347239 : ℚ) / 17179869184)),
      (139, ((6074000999 : ℚ) / 8589934592)), (134, ((29756406295 : ℚ) / 17179869184)),
      (14, (1 : ℚ)), (9, ((42081913349 : ℚ) / 17179869184)),
      (164, ((6074000999 : ℚ) / 8589934592)), (145, ((29756406295 : ℚ) / 17179869184)),
      (39, (1 : ℚ)), (20, ((42081913349 : ℚ) / 17179869184)),
      (61, ((42081913349 : ℚ) / 34359738368))],
    [(132, ((65 : ℚ) / 8)), (133, ((12148001999 : ℚ) / 17179869184)),
      (7, ((813916133933 : ℚ) / 68719476736)), (8, (1 : ℚ)),
      (128, ((7439101575 : ℚ) / 4294967296)), (135, ((47049009435 : ℚ) / 17179869184)),
      (3, ((10520478339 : ℚ) / 4294967296)), (10, ((66537347239 : ℚ) / 17179869184)),
      (167, ((6074000999 : ℚ) / 8589934592)), (146, ((29756406295 : ℚ) / 17179869184)),
      (42, (1 : ℚ)), (21, ((42081913349 : ℚ) / 17179869184)),
      (62, ((42081913349 : ℚ) / 34359738368))],
    [(132, ((6074000999 : ℚ) / 8589934592)), (133, ((81 : ℚ) / 8)),
      (134, ((29756406295 : ℚ) / 17179869184)), (7, (1 : ℚ)),
      (8, ((1008284165917 : ℚ) / 68719476736)), (9, ((42081913349 : ℚ) / 17179869184)),
      (129, ((7439101575 : ℚ) / 4294967296)), (136, ((47049009435 : ℚ) / 17179869184)),
      (4, ((10520478339 : ℚ) / 4294967296)), (11, ((66537347239 : ℚ) / 17179869184)),
      (168, ((6074000999 : ℚ) / 8589934592)), (147, ((29756406295 : ℚ) / 17179869184)),
      (43, (1 : ℚ)), (22, ((42081913349 : ℚ) / 17179869184)),
      (63, ((42081913349 : ℚ) / 34359738368))],
    [(135, ((81 : ℚ) / 8)), (136, ((12148001999 : ℚ) / 17179869184)),
      (10, ((1008284165917 : ℚ) / 68719476736)), (11, (1 : ℚ)),
      (132, ((23524504725 : ℚ) / 8589934592)), (137, ((64281184437 : ℚ) / 17179869184)),
      (7, ((33268673625 : ℚ) / 8589934592)), (12, ((90907322835 : ℚ) / 17179869184)),
      (171, ((6074000999 : ℚ) / 8589934592)), (148, ((29756406295 : ℚ) / 17179869184)),
      (46, (1 : ℚ)), (23, ((42081913349 : ℚ) / 17179869184)),
      (64, ((42081913349 : ℚ) / 34359738368))],
    [(127, ((6074000999 : ℚ) / 8589934592)), (138, ((49 : ℚ) / 8)),
      (139, ((29756406295 : ℚ) / 17179869184)), (2, (1 : ℚ)),
      (13, ((619548101949 : ℚ) / 68719476736)), (14, ((42081913349 : ℚ) / 17179869184)),
      (129, ((12148001999 : ℚ) / 17179869184)), (4, (1 : ℚ)),
      (177, ((6074000999 : ℚ) / 8589934592)), (149, ((29756406295 : ℚ) / 17179869184)),
      (52, (1 : ℚ)), (24, ((42081913349 : ℚ) / 17179869184)),
      (65, ((42081913349 : ℚ) / 34359738368))],
    [(138, ((7439101575 : ℚ) / 4294967296)), (139, ((65 : ℚ) / 8)),
      (140, ((47049009435 : ℚ) / 17179869184)), (13, ((10520478339 : ℚ) / 4294967296)),
      (14, ((813916133933 : ℚ) / 68719476736)), (15, ((66537347239 : ℚ) / 17179869184)),
      (130, ((12148001999 : ℚ) / 17179869184)), (5, (1 : ℚ)),
      (178, ((6074000999 : ℚ) / 8589934592)), (150, ((29756406295 : ℚ) / 17179869184)),
      (53, (1 : ℚ)), (25, ((42081913349 : ℚ) / 17179869184)),
      (66, ((42081913349 : ℚ) / 34359738368))],
    [(139, ((23524504725 : ℚ) / 8589934592)), (140, ((81 : ℚ) / 8)),
      (141, ((64281184437 : ℚ) / 17179869184)), (14, ((33268673625 : ℚ) / 8589934592)),
      (15, ((1008284165917 : ℚ) / 68719476736)), (16, ((90907322835 : ℚ) / 17179869184)),
      (131, ((12148001999 : ℚ) / 17179869184)), (6, (1 : ℚ)),
      (179, ((6074000999 : ℚ) / 8589934592)), (151, ((29756406295 : ℚ) / 17179869184)),
      (54, (1 : ℚ)), (26, ((42081913349 : ℚ) / 17179869184)),
      (67, ((42081913349 : ℚ) / 34359738368))],
    [(142, ((49 : ℚ) / 8)), (149, ((12148001999 : ℚ) / 17179869184)),
      (17, ((619548101949 : ℚ) / 68719476736)), (24, (1 : ℚ)),
      (143, ((12148001999 : ℚ) / 17179869184)), (18, (1 : ℚ)),
      (127, ((7439101575 : ℚ) / 4294967296)), (152, ((47049009435 : ℚ) / 17179869184)),
      (2, ((10520478339 : ℚ) / 4294967296)), (27, ((66537347239 : ℚ) / 17179869184)),
      (68, ((42081913349 : ℚ) / 34359738368))],
    [(143, ((65 : ℚ) / 8)), (144, ((12148001999 : ℚ) / 17179869184)),
      (18, ((813916133933 : ℚ) / 68719476736)), (19, (1 : ℚ)),
      (142, ((6074000999 : ℚ) / 8589934592)), (146, ((29756406295 : ℚ) / 17179869184)),
      (17, (1 : ℚ)), (21, ((42081913349 : ℚ) / 17179869184)),
      (128, ((7439101575 : ℚ) / 4294967296)), (153, ((47049009435 : ℚ) / 17179869184)),
      (3, ((10520478339 : ℚ) / 4294967296)), (28, ((66537347239 : ℚ) / 17179869184)),
      (69, ((42081913349 : ℚ) / 34359738368))],
    [(143, ((6074000999 : ℚ) / 8589934592)), (144, ((81 : ℚ) / 8)),
      (145, ((29756406295 : ℚ) / 17179869184)), (18, (1 : ℚ)),
      (19, ((1008284165917 : ℚ) / 68719476736)), (20, ((42081913349 : ℚ) / 17179869184)),
      (149, ((6074000999 : ℚ) / 8589934592)), (147, ((29756406295 : ℚ) / 17179869184)),
      (24, (1 : ℚ)), (22, ((42081913349 : ℚ) / 17179869184)),
      (129, ((7439101575 : ℚ) / 4294967296)), (154, ((47049009435 : ℚ) / 17179869184)),
      (4, ((10520478339 : ℚ) / 4294967296)), (29, ((66537347239 : ℚ) / 17179869184)),
      (70, ((42081913349 : ℚ) / 34359738368))],
    [(146, ((81 : ℚ) / 8)), (147, ((12148001999 : ℚ) / 17179869184)),
      (21, ((1008284165917 : ℚ) / 68719476736)), (22, (1 : ℚ)),
      (143, ((7439101575 : ℚ) / 4294967296)), (148, ((47049009435 : ℚ) / 17179869184)),
      (18, ((10520478339 : ℚ) / 4294967296)), (23, ((66537347239 : ℚ) / 17179869184)),
      (132, ((7439101575 : ℚ) / 4294967296)), (155, ((47049009435 : ℚ) / 17179869184)),
      (7, ((10520478339 : ℚ) / 4294967296)), (30, ((66537347239 : ℚ) / 17179869184)),
      (71, ((42081913349 : ℚ) / 34359738368))],
    [(142, ((6074000999 : ℚ) / 8589934592)), (149, ((65 : ℚ) / 8)),
      (150, ((29756406295 : ℚ) / 17179869184)), (17, (1 : ℚ)),
      (24, ((813916133933 : ℚ) / 68719476736)), (25, ((42081913349 : ℚ) / 17179869184)),
      (144, ((12148001999 : ℚ) / 17179869184)), (19, (1 : ℚ)),
      (138, ((7439101575 : ℚ) / 4294967296)), (156, ((47049009435 : ℚ) / 17179869184)),
      (13, ((10520478339 : ℚ) / 4294967296)), (31, ((66537347239 : ℚ) / 17179869184)),
      (72, ((42081913349 : ℚ) / 34359738368))],
    [(149, ((7439101575 : ℚ) / 4294967296)), (150, ((81 : ℚ) / 8)),
      (151, ((47049009435 : ℚ) / 17179869184)), (24, ((10520478339 : ℚ) / 4294967296)),
      (25, ((1008284165917 : ℚ) / 68719476736)), (26, ((66537347239 : ℚ) / 17179869184)),
      (145, ((12148001999 : ℚ) / 17179869184)), (20, (1 : ℚ)),
      (139, ((7439101575 : ℚ) / 4294967296)), (157, ((47049009435 : ℚ) / 17179869184)),
      (14, ((10520478339 : ℚ) / 4294967296)), (32, ((66537347239 : ℚ) / 17179869184)),
      (73, ((42081913349 : ℚ) / 34359738368))],
    [(152, ((65 : ℚ) / 8)), (156, ((12148001999 : ℚ) / 17179869184)),
      (27, ((813916133933 : ℚ) / 68719476736)), (31, (1 : ℚ)),
      (153, ((12148001999 : ℚ) / 17179869184)), (28, (1 : ℚ)),
      (142, ((23524504725 : ℚ) / 8589934592)), (158, ((64281184437 : ℚ) / 17179869184)),
      (17, ((33268673625 : ℚ) / 8589934592)), (33, ((90907322835 : ℚ) / 17179869184)),
      (74, ((42081913349 : ℚ) / 34359738368))],
    [(153, ((81 : ℚ) / 8)), (154, ((12148001999 : ℚ) / 17179869184)),
      (28, ((1008284165917 : ℚ) / 68719476736)), (29, (1 : ℚ)),
      (152, ((6074000999 : ℚ) / 8589934592)), (155, ((29756406295 : ℚ) / 17179869184)),
      (27, (1 : ℚ)), (30, ((42081913349 : ℚ) / 17179869184)),
      (143, ((23524504725 : ℚ) / 8589934592)), (159, ((64281184437 : ℚ) / 17179869184)),
      (18, ((33268673625 : ℚ) / 8589934592)), (34, ((90907322835 : ℚ) / 17179869184)),
      (75, ((42081913349 : ℚ) / 34359738368))],
    [(152, ((6074000999 : ℚ) / 8589934592)), (156, ((81 : ℚ) / 8)),
      (157, ((29756406295 : ℚ) / 17179869184)), (27, (1 : ℚ)),
      (31, ((1008284165917 : ℚ) / 68719476736)), (32, ((42081913349 : ℚ) / 17179869184)),
      (154, ((12148001999 : ℚ) / 17179869184)), (29, (1 : ℚ)),
      (149, ((23524504725 : ℚ) / 8589934592)), (160, ((64281184437 : ℚ) / 17179869184)),
      (24, ((33268673625 : ℚ) / 8589934592)), (35, ((90907322835 : ℚ) / 17179869184)),
      (76, ((42081913349 : ℚ) / 34359738368))],
    [(158, ((81 : ℚ) / 8)), (160, ((12148001999 : ℚ) / 17179869184)),
      (33, ((1008284165917 : ℚ) / 68719476736)), (35, (1 : ℚ)),
      (159, ((12148001999 : ℚ) / 17179869184)), (34, (1 : ℚ)),
      (152, ((8035148051 : ℚ) / 2147483648)), (161, ((81491274787 : ℚ) / 17179869184)),
      (27, ((11363415357 : ℚ) / 2147483648)), (36, ((115246066019 : ℚ) / 17179869184)),
      (77, ((42081913349 : ℚ) / 34359738368))],
    [(162, ((33 : ℚ) / 8)), (163, ((12148001999 : ℚ) / 17179869184)),
      (37, ((425180069965 : ℚ) / 68719476736)), (38, (1 : ℚ)),
      (0, ((6074000999 : ℚ) / 8589934592)), (167, ((29756406295 : ℚ) / 17179869184)),
      (1, (1 : ℚ)), (42, ((42081913349 : ℚ) / 17179869184)),
      (128, ((12148001999 : ℚ) / 17179869184)), (3, (1 : ℚ)),
      (78, ((42081913349 : ℚ) / 34359738368))],
    [(162, ((6074000999 : ℚ) / 8589934592)), (163, ((49 : ℚ) / 8)),
      (164, ((29756406295 : ℚ) / 17179869184)), (37, (1 : ℚ)),
      (38, ((619548101949 : ℚ) / 68719476736)), (39, ((42081913349 : ℚ) / 17179869184)),
      (177, ((6074000999 : ℚ) / 8589934592)), (168, ((29756406295 : ℚ) / 17179869184)),
      (52, (1 : ℚ)), (43, ((42081913349 : ℚ) / 17179869184)),
      (129, ((12148001999 : ℚ) / 17179869184)), (4, (1 : ℚ)),
      (79, ((42081913349 : ℚ) / 34359738368))],
    [(163, ((7439101575 : ℚ) / 4294967296)), (164, ((65 : ℚ) / 8)),
      (165, ((47049009435 : ℚ) / 17179869184)), (38, ((10520478339 : ℚ) / 4294967296)),
      (39, ((813916133933 : ℚ) / 68719476736)), (40, ((66537347239 : ℚ) / 17179869184)),
      (178, ((6074000999 : ℚ) / 8589934592)), (169, ((29756406295 : ℚ) / 17179869184)),
      (53, (1 : ℚ)), (44, ((42081913349 : ℚ) / 17179869184)),
      (130, ((12148001999 : ℚ) / 17179869184)), (5, (1 : ℚ)),
      (80, ((42081913349 : ℚ) / 34359738368))],
    [(164, ((23524504725 : ℚ) / 8589934592)), (165, ((81 : ℚ) / 8)),
      (166, ((64281184437 : ℚ) / 17179869184)), (39, ((33268673625 : ℚ) / 8589934592)),
      (40, ((1008284165917 : ℚ) / 68719476736)), (41, ((90907322835 : ℚ) / 17179869184)),
      (179, ((6074000999 : ℚ) / 8589934592)), (170, ((29756406295 : ℚ) / 17179869184)),
      (54, (1 : ℚ)), (45, ((42081913349 : ℚ) / 17179869184)),
      (131, ((12148001999 : ℚ) / 17179869184)), (6, (1 : ℚ)),
      (81, ((42081913349 : ℚ) / 34359738368))],
    [(167, ((49 : ℚ) / 8)), (168, ((12148001999 : ℚ) / 17179869184)),
      (42, ((619548101949 : ℚ) / 68719476736)), (43, (1 : ℚ)),
      (162, ((7439101575 : ℚ) / 4294967296)), (171, ((47049009435 : ℚ) / 17179869184)),
      (37, ((10520478339 : ℚ) / 4294967296)), (46, ((66537347239 : ℚ) / 17179869184)),
      (132, ((12148001999 : ℚ) / 17179869184)), (7, (1 : ℚ)),
      (82, ((42081913349 : ℚ) / 34359738368))],
    [(167, ((6074000999 : ℚ) / 8589934592)), (168, ((65 : ℚ) / 8)),
      (169, ((29756406295 : ℚ) / 17179869184)), (42, (1 : ℚ)),
      (43, ((813916133933 : ℚ) / 68719476736)), (44, ((42081913349 : ℚ) / 17179869184)),
      (163, ((7439101575 : ℚ) / 4294967296)), (172, ((47049009435 : ℚ) / 17179869184)),
      (38, ((10520478339 : ℚ) / 4294967296)), (47, ((66537347239 : ℚ) / 17179869184)),
      (133, ((12148001999 : ℚ) / 17179869184)), (8, (1 : ℚ)),
      (83, ((42081913349 : ℚ) / 34359738368))],
    [(168, ((7439101575 : ℚ) / 4294967296)), (169, ((81 : ℚ) / 8)),
      (170, ((47049009435 : ℚ) / 17179869184)), (43, ((10520478339 : ℚ) / 4294967296)),
      (44, ((1008284165917 : ℚ) / 68719476736)), (45, ((66537347239 : ℚ) / 17179869184)),
      (164, ((7439101575 : ℚ) / 4294967296)), (173, ((47049009435 : ℚ) / 17179869184)),
      (39, ((10520478339 : ℚ) / 4294967296)), (48, ((66537347239 : ℚ) / 17179869184)),
      (134, ((12148001999 : ℚ) / 17179869184)), (9, (1 : ℚ)),
      (84, ((42081913349 : ℚ) / 34359738368))],
    [(171, ((65 : ℚ) / 8)), (172, ((12148001999 : ℚ) / 17179869184)),
      (46, ((813916133933 : ℚ) / 68719476736)), (47, (1 : ℚ)),
      (167, ((23524504725 : ℚ) / 8589934592)), (174, ((64281184437 : ℚ) / 17179869184)),
      (42, ((33268673625 : ℚ) / 8589934592)), (49, ((90907322835 : ℚ) / 17179869184)),
      (135, ((12148001999 : ℚ) / 17179869184)), (10, (1 : ℚ)),
      (85, ((42081913349 : ℚ) / 34359738368))],
    [(171, ((6074000999 : ℚ) / 8589934592)), (172, ((81 : ℚ) / 8)),
      (173, ((29756406295 : ℚ) / 17179869184)), (46, (1 : ℚ)),
      (47, ((1008284165917 : ℚ) / 68719476736)), (48, ((42081913349 : ℚ) / 17179869184)),
      (168, ((23524504725 : ℚ) / 8589934592)), (175, ((64281184437 : ℚ) / 17179869184)),
      (43, ((33268673625 : ℚ) / 8589934592)), (50, ((90907322835 : ℚ) / 17179869184)),
      (136, ((12148001999 : ℚ) / 17179869184)), (11, (1 : ℚ)),
      (86, ((42081913349 : ℚ) / 34359738368))],
    [(174, ((81 : ℚ) / 8)), (175, ((12148001999 : ℚ) / 17179869184)),
      (49, ((1008284165917 : ℚ) / 68719476736)), (50, (1 : ℚ)),
      (171, ((8035148051 : ℚ) / 2147483648)), (176, ((81491274787 : ℚ) / 17179869184)),
      (46, ((11363415357 : ℚ) / 2147483648)), (51, ((115246066019 : ℚ) / 17179869184)),
      (137, ((12148001999 : ℚ) / 17179869184)), (12, (1 : ℚ)),
      (87, ((42081913349 : ℚ) / 34359738368))],
    [(0, ((6074000999 : ℚ) / 8589934592)), (177, ((33 : ℚ) / 8)),
      (178, ((29756406295 : ℚ) / 17179869184)), (1, (1 : ℚ)),
      (52, ((425180069965 : ℚ) / 68719476736)), (53, ((42081913349 : ℚ) / 17179869184)),
      (163, ((12148001999 : ℚ) / 17179869184)), (38, (1 : ℚ)),
      (138, ((12148001999 : ℚ) / 17179869184)), (13, (1 : ℚ)),
      (88, ((42081913349 : ℚ) / 34359738368))],
    [(177, ((7439101575 : ℚ) / 4294967296)), (178, ((49 : ℚ) / 8)),
      (179, ((47049009435 : ℚ) / 17179869184)), (52, ((10520478339 : ℚ) / 4294967296)),
      (53, ((619548101949 : ℚ) / 68719476736)), (54, ((66537347239 : ℚ) / 17179869184)),
      (164, ((12148001999 : ℚ) / 17179869184)), (39, (1 : ℚ)),
      (139, ((12148001999 : ℚ) / 17179869184)), (14, (1 : ℚ)),
      (89, ((42081913349 : ℚ) / 34359738368))],
    [(178, ((23524504725 : ℚ) / 8589934592)), (179, ((65 : ℚ) / 8)),
      (180, ((64281184437 : ℚ) / 17179869184)), (53, ((33268673625 : ℚ) / 8589934592)),
      (54, ((813916133933 : ℚ) / 68719476736)), (55, ((90907322835 : ℚ) / 17179869184)),
      (165, ((12148001999 : ℚ) / 17179869184)), (40, (1 : ℚ)),
      (140, ((12148001999 : ℚ) / 17179869184)), (15, (1 : ℚ)),
      (90, ((42081913349 : ℚ) / 34359738368))],
    [(179, ((8035148051 : ℚ) / 2147483648)), (180, ((81 : ℚ) / 8)),
      (181, ((81491274787 : ℚ) / 17179869184)), (54, ((11363415357 : ℚ) / 2147483648)),
      (55, ((1008284165917 : ℚ) / 68719476736)), (56, ((115246066019 : ℚ) / 17179869184)),
      (166, ((12148001999 : ℚ) / 17179869184)), (41, (1 : ℚ)),
      (141, ((12148001999 : ℚ) / 17179869184)), (16, (1 : ℚ)),
      (91, ((42081913349 : ℚ) / 34359738368))]
  ]

def colsForKey {ι : Type*} (L : List ι) (g : ι → ℚ) : List (ι × ℚ) :=
  L.filterMap (fun s => if g s = 0 then none else some (s, g s))

def rowSumList {ι : Type*} [DecidableEq ι] (l : List (ι × ℚ)) (r : ι) : ℚ :=
  l.foldr (fun p acc => if p.1 = r then p.2 + acc else acc) 0

@[simp] lemma rowSumList_cons {ι : Type*} [DecidableEq ι]
    (y : ι × ℚ) (l : List (ι × ℚ)) (r : ι) :
    rowSumList (y :: l) r =
      if y.1 = r then y.2 + rowSumList l r else rowSumList l r := rfl


lemma rowSumList_zero_of_forall_ne {ι : Type*} [DecidableEq ι]
    (l : List (ι × ℚ)) (r : ι) (h : ∀ p ∈ l, p.1 ≠ r) :
    rowSumList l r = 0 := by
  induction l with
  | nil => rfl
  | cons y ys ih =>
      have hy : y.1 ≠ r := h y (by simp)
      have hys : ∀ p ∈ ys, p.1 ≠ r := fun p hp => h p (by simp [hp])
      rw [rowSumList, List.foldr_cons, if_neg hy]
      exact ih hys

lemma rowSumList_colsForKey_of_mem {ι : Type*} [DecidableEq ι]
    (L : List ι) (g : ι → ℚ) (hnd : L.Nodup) (r : ι) (hr : r ∈ L) :
    rowSumList (colsForKey L g) r = g r := by
  induction L with
  | nil => cases hr
  | cons a as ih =>
      have hnd' := hnd
      rw [List.nodup_cons] at hnd'
      rcases List.mem_cons.mp hr with h | hmem
      · subst r
        have hnotmem : a ∉ as := hnd'.1
        have hfor : ∀ p ∈ colsForKey as g, p.1 ≠ a := by
          intro p hp
          rw [colsForKey] at hp
          rcases List.mem_filterMap.mp hp with ⟨s, hs, hfs⟩
          by_cases hv : g s = 0
          · simp [hv] at hfs
          · simp [hv] at hfs
            have hsp : s = p.1 := by
              have hsome : some (s, g s) = some p := by simpa [hv] using hfs
              exact congrArg Prod.fst (Option.some.inj hsome)
            intro hpa
            apply hnotmem
            have hsa : s = a := by rw [hsp, hpa]
            rwa [hsa] at hs
        have hzero : rowSumList (colsForKey as g) a = 0 :=
          rowSumList_zero_of_forall_ne _ _ hfor
        simp only [colsForKey, List.filterMap_cons] at hzero ⊢
        by_cases hg : g a = 0
        · simp only [if_pos hg]
          rw [hg]
          exact hzero
        · simp only [if_neg hg]
          have h0 : List.foldr
              (fun p acc => if p.1 = a then p.2 + acc else acc) 0
              (List.filterMap
                (fun s => if g s = 0 then none else some (s, g s)) as) = 0 := by
            simpa [rowSumList] using hzero
          rw [rowSumList, List.foldr_cons, if_pos rfl, h0, add_zero]
      · have ha : a ≠ r := by
          intro h
          apply hnd'.1
          rw [h]
          exact hmem
        have ih' := ih hnd'.2 hmem
        simp only [colsForKey, List.filterMap_cons] at ih' ⊢
        by_cases hg : g a = 0
        · simp only [if_pos hg]
          exact ih'
        · simp only [if_neg hg]
          have ha' : ¬ a = r := ha
          have ih0 : List.foldr
              (fun p acc => if p.1 = r then p.2 + acc else acc) 0
              (List.filterMap
                (fun s => if g s = 0 then none else some (s, g s)) as) = g r := by
            simpa [rowSumList] using ih'
          rw [rowSumList, List.foldr_cons, if_neg ha']
          exact ih0

lemma sumByKey_ne_zero_exists (l : List (ℕ × ℚ)) (k : ℕ)
    (h : sumByKey l k ≠ 0) :
    ∃ y ∈ l, y.1 = k ∧ y.2 ≠ 0 := by
  induction l with
  | nil => simp [sumByKey] at h
  | cons y ys ih =>
      rw [sumByKey_cons] at h
      by_cases hy : y.1 = k
      · simp only [if_pos hy] at h
        by_cases hv : y.2 = 0
        · have hys : sumByKey ys k ≠ 0 := by
            intro hz; apply h; rw [hv, hz, add_zero]
          obtain ⟨z, hzmem, hzk, hzv⟩ := ih hys
          exact ⟨z, by simp [hzmem], hzk, hzv⟩
        · exact ⟨y, by simp, hy, hv⟩
      · simp only [if_neg hy] at h
        obtain ⟨z, hzmem, hzk, hzv⟩ := ih h
        exact ⟨z, by simp [hzmem], hzk, hzv⟩

lemma rowSumList_eq_zero_or_single {ι : Type*} [DecidableEq ι]
    (l : List (ι × ℚ)) (r : ι) (hnd : (l.map Prod.fst).Nodup) :
    rowSumList l r = 0 ∨ ∃ p ∈ l, p.1 = r ∧ rowSumList l r = p.2 := by
  induction l with
  | nil => left; rfl
  | cons y ys ih =>
      have hnd' := hnd
      rw [List.map_cons, List.nodup_cons] at hnd'
      rw [rowSumList_cons]
      by_cases hy : y.1 = r
      · rw [if_pos hy]
        have hnone : ∀ p ∈ ys, p.1 ≠ r := by
          intro p hp hpr
          apply hnd'.1
          apply List.mem_map.mpr
          exact ⟨p, hp, hpr.trans hy.symm⟩
        have hz : rowSumList ys r = 0 :=
          rowSumList_zero_of_forall_ne _ _ hnone
        rw [hz, add_zero]
        right
        exact ⟨y, by simp, hy, rfl⟩
      · rw [if_neg hy]
        rcases ih hnd'.2 with hz | ⟨p, hp, hp1, hsum⟩
        · left; exact hz
        · right
          exact ⟨p, by simp [hp], hp1, by simpa [rowSumList_cons, if_neg hy] using hsum⟩

set_option maxHeartbeats 1000000 in
set_option maxHeartbeats 1000000 in
lemma c8KeyList_eq_row_0 :
    decide (aggregateSparse (c8KeyListIdx (0 : Fin 70)) =
      c8SparseKeys (0 : Fin 70)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8KeyList_eq_row_1 :
    decide (aggregateSparse (c8KeyListIdx (1 : Fin 70)) =
      c8SparseKeys (1 : Fin 70)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8KeyList_eq_row_2 :
    decide (aggregateSparse (c8KeyListIdx (2 : Fin 70)) =
      c8SparseKeys (2 : Fin 70)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8KeyList_eq_row_3 :
    decide (aggregateSparse (c8KeyListIdx (3 : Fin 70)) =
      c8SparseKeys (3 : Fin 70)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8KeyList_eq_row_4 :
    decide (aggregateSparse (c8KeyListIdx (4 : Fin 70)) =
      c8SparseKeys (4 : Fin 70)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8KeyList_eq_row_5 :
    decide (aggregateSparse (c8KeyListIdx (5 : Fin 70)) =
      c8SparseKeys (5 : Fin 70)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8KeyList_eq_row_6 :
    decide (aggregateSparse (c8KeyListIdx (6 : Fin 70)) =
      c8SparseKeys (6 : Fin 70)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8KeyList_eq_row_7 :
    decide (aggregateSparse (c8KeyListIdx (7 : Fin 70)) =
      c8SparseKeys (7 : Fin 70)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8KeyList_eq_row_8 :
    decide (aggregateSparse (c8KeyListIdx (8 : Fin 70)) =
      c8SparseKeys (8 : Fin 70)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8KeyList_eq_row_9 :
    decide (aggregateSparse (c8KeyListIdx (9 : Fin 70)) =
      c8SparseKeys (9 : Fin 70)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8KeyList_eq_row_10 :
    decide (aggregateSparse (c8KeyListIdx (10 : Fin 70)) =
      c8SparseKeys (10 : Fin 70)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8KeyList_eq_row_11 :
    decide (aggregateSparse (c8KeyListIdx (11 : Fin 70)) =
      c8SparseKeys (11 : Fin 70)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8KeyList_eq_row_12 :
    decide (aggregateSparse (c8KeyListIdx (12 : Fin 70)) =
      c8SparseKeys (12 : Fin 70)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8KeyList_eq_row_13 :
    decide (aggregateSparse (c8KeyListIdx (13 : Fin 70)) =
      c8SparseKeys (13 : Fin 70)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8KeyList_eq_row_14 :
    decide (aggregateSparse (c8KeyListIdx (14 : Fin 70)) =
      c8SparseKeys (14 : Fin 70)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8KeyList_eq_row_15 :
    decide (aggregateSparse (c8KeyListIdx (15 : Fin 70)) =
      c8SparseKeys (15 : Fin 70)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8KeyList_eq_row_16 :
    decide (aggregateSparse (c8KeyListIdx (16 : Fin 70)) =
      c8SparseKeys (16 : Fin 70)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8KeyList_eq_row_17 :
    decide (aggregateSparse (c8KeyListIdx (17 : Fin 70)) =
      c8SparseKeys (17 : Fin 70)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8KeyList_eq_row_18 :
    decide (aggregateSparse (c8KeyListIdx (18 : Fin 70)) =
      c8SparseKeys (18 : Fin 70)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8KeyList_eq_row_19 :
    decide (aggregateSparse (c8KeyListIdx (19 : Fin 70)) =
      c8SparseKeys (19 : Fin 70)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8KeyList_eq_row_20 :
    decide (aggregateSparse (c8KeyListIdx (20 : Fin 70)) =
      c8SparseKeys (20 : Fin 70)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8KeyList_eq_row_21 :
    decide (aggregateSparse (c8KeyListIdx (21 : Fin 70)) =
      c8SparseKeys (21 : Fin 70)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8KeyList_eq_row_22 :
    decide (aggregateSparse (c8KeyListIdx (22 : Fin 70)) =
      c8SparseKeys (22 : Fin 70)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8KeyList_eq_row_23 :
    decide (aggregateSparse (c8KeyListIdx (23 : Fin 70)) =
      c8SparseKeys (23 : Fin 70)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8KeyList_eq_row_24 :
    decide (aggregateSparse (c8KeyListIdx (24 : Fin 70)) =
      c8SparseKeys (24 : Fin 70)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8KeyList_eq_row_25 :
    decide (aggregateSparse (c8KeyListIdx (25 : Fin 70)) =
      c8SparseKeys (25 : Fin 70)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8KeyList_eq_row_26 :
    decide (aggregateSparse (c8KeyListIdx (26 : Fin 70)) =
      c8SparseKeys (26 : Fin 70)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8KeyList_eq_row_27 :
    decide (aggregateSparse (c8KeyListIdx (27 : Fin 70)) =
      c8SparseKeys (27 : Fin 70)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8KeyList_eq_row_28 :
    decide (aggregateSparse (c8KeyListIdx (28 : Fin 70)) =
      c8SparseKeys (28 : Fin 70)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8KeyList_eq_row_29 :
    decide (aggregateSparse (c8KeyListIdx (29 : Fin 70)) =
      c8SparseKeys (29 : Fin 70)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8KeyList_eq_row_30 :
    decide (aggregateSparse (c8KeyListIdx (30 : Fin 70)) =
      c8SparseKeys (30 : Fin 70)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8KeyList_eq_row_31 :
    decide (aggregateSparse (c8KeyListIdx (31 : Fin 70)) =
      c8SparseKeys (31 : Fin 70)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8KeyList_eq_row_32 :
    decide (aggregateSparse (c8KeyListIdx (32 : Fin 70)) =
      c8SparseKeys (32 : Fin 70)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8KeyList_eq_row_33 :
    decide (aggregateSparse (c8KeyListIdx (33 : Fin 70)) =
      c8SparseKeys (33 : Fin 70)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8KeyList_eq_row_34 :
    decide (aggregateSparse (c8KeyListIdx (34 : Fin 70)) =
      c8SparseKeys (34 : Fin 70)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8KeyList_eq_row_35 :
    decide (aggregateSparse (c8KeyListIdx (35 : Fin 70)) =
      c8SparseKeys (35 : Fin 70)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8KeyList_eq_row_36 :
    decide (aggregateSparse (c8KeyListIdx (36 : Fin 70)) =
      c8SparseKeys (36 : Fin 70)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8KeyList_eq_row_37 :
    decide (aggregateSparse (c8KeyListIdx (37 : Fin 70)) =
      c8SparseKeys (37 : Fin 70)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8KeyList_eq_row_38 :
    decide (aggregateSparse (c8KeyListIdx (38 : Fin 70)) =
      c8SparseKeys (38 : Fin 70)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8KeyList_eq_row_39 :
    decide (aggregateSparse (c8KeyListIdx (39 : Fin 70)) =
      c8SparseKeys (39 : Fin 70)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8KeyList_eq_row_40 :
    decide (aggregateSparse (c8KeyListIdx (40 : Fin 70)) =
      c8SparseKeys (40 : Fin 70)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8KeyList_eq_row_41 :
    decide (aggregateSparse (c8KeyListIdx (41 : Fin 70)) =
      c8SparseKeys (41 : Fin 70)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8KeyList_eq_row_42 :
    decide (aggregateSparse (c8KeyListIdx (42 : Fin 70)) =
      c8SparseKeys (42 : Fin 70)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8KeyList_eq_row_43 :
    decide (aggregateSparse (c8KeyListIdx (43 : Fin 70)) =
      c8SparseKeys (43 : Fin 70)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8KeyList_eq_row_44 :
    decide (aggregateSparse (c8KeyListIdx (44 : Fin 70)) =
      c8SparseKeys (44 : Fin 70)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8KeyList_eq_row_45 :
    decide (aggregateSparse (c8KeyListIdx (45 : Fin 70)) =
      c8SparseKeys (45 : Fin 70)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8KeyList_eq_row_46 :
    decide (aggregateSparse (c8KeyListIdx (46 : Fin 70)) =
      c8SparseKeys (46 : Fin 70)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8KeyList_eq_row_47 :
    decide (aggregateSparse (c8KeyListIdx (47 : Fin 70)) =
      c8SparseKeys (47 : Fin 70)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8KeyList_eq_row_48 :
    decide (aggregateSparse (c8KeyListIdx (48 : Fin 70)) =
      c8SparseKeys (48 : Fin 70)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8KeyList_eq_row_49 :
    decide (aggregateSparse (c8KeyListIdx (49 : Fin 70)) =
      c8SparseKeys (49 : Fin 70)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8KeyList_eq_row_50 :
    decide (aggregateSparse (c8KeyListIdx (50 : Fin 70)) =
      c8SparseKeys (50 : Fin 70)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8KeyList_eq_row_51 :
    decide (aggregateSparse (c8KeyListIdx (51 : Fin 70)) =
      c8SparseKeys (51 : Fin 70)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8KeyList_eq_row_52 :
    decide (aggregateSparse (c8KeyListIdx (52 : Fin 70)) =
      c8SparseKeys (52 : Fin 70)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8KeyList_eq_row_53 :
    decide (aggregateSparse (c8KeyListIdx (53 : Fin 70)) =
      c8SparseKeys (53 : Fin 70)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8KeyList_eq_row_54 :
    decide (aggregateSparse (c8KeyListIdx (54 : Fin 70)) =
      c8SparseKeys (54 : Fin 70)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8KeyList_eq_row_55 :
    decide (aggregateSparse (c8KeyListIdx (55 : Fin 70)) =
      c8SparseKeys (55 : Fin 70)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8KeyList_eq_row_56 :
    decide (aggregateSparse (c8KeyListIdx (56 : Fin 70)) =
      c8SparseKeys (56 : Fin 70)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8KeyList_eq_row_57 :
    decide (aggregateSparse (c8KeyListIdx (57 : Fin 70)) =
      c8SparseKeys (57 : Fin 70)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8KeyList_eq_row_58 :
    decide (aggregateSparse (c8KeyListIdx (58 : Fin 70)) =
      c8SparseKeys (58 : Fin 70)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8KeyList_eq_row_59 :
    decide (aggregateSparse (c8KeyListIdx (59 : Fin 70)) =
      c8SparseKeys (59 : Fin 70)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8KeyList_eq_row_60 :
    decide (aggregateSparse (c8KeyListIdx (60 : Fin 70)) =
      c8SparseKeys (60 : Fin 70)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8KeyList_eq_row_61 :
    decide (aggregateSparse (c8KeyListIdx (61 : Fin 70)) =
      c8SparseKeys (61 : Fin 70)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8KeyList_eq_row_62 :
    decide (aggregateSparse (c8KeyListIdx (62 : Fin 70)) =
      c8SparseKeys (62 : Fin 70)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8KeyList_eq_row_63 :
    decide (aggregateSparse (c8KeyListIdx (63 : Fin 70)) =
      c8SparseKeys (63 : Fin 70)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8KeyList_eq_row_64 :
    decide (aggregateSparse (c8KeyListIdx (64 : Fin 70)) =
      c8SparseKeys (64 : Fin 70)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8KeyList_eq_row_65 :
    decide (aggregateSparse (c8KeyListIdx (65 : Fin 70)) =
      c8SparseKeys (65 : Fin 70)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8KeyList_eq_row_66 :
    decide (aggregateSparse (c8KeyListIdx (66 : Fin 70)) =
      c8SparseKeys (66 : Fin 70)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8KeyList_eq_row_67 :
    decide (aggregateSparse (c8KeyListIdx (67 : Fin 70)) =
      c8SparseKeys (67 : Fin 70)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8KeyList_eq_row_68 :
    decide (aggregateSparse (c8KeyListIdx (68 : Fin 70)) =
      c8SparseKeys (68 : Fin 70)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8KeyList_eq_row_69 :
    decide (aggregateSparse (c8KeyListIdx (69 : Fin 70)) =
      c8SparseKeys (69 : Fin 70)) = true := by
  decide +kernel
lemma c8KeyList_eq_all :
    (List.finRange 70).all
      (fun r => decide (aggregateSparse (c8KeyListIdx r) = c8SparseKeys r)) = true := by
  apply List.all_eq_true.mpr
  intro r _
  fin_cases r
  · exact c8KeyList_eq_row_0
  · exact c8KeyList_eq_row_1
  · exact c8KeyList_eq_row_2
  · exact c8KeyList_eq_row_3
  · exact c8KeyList_eq_row_4
  · exact c8KeyList_eq_row_5
  · exact c8KeyList_eq_row_6
  · exact c8KeyList_eq_row_7
  · exact c8KeyList_eq_row_8
  · exact c8KeyList_eq_row_9
  · exact c8KeyList_eq_row_10
  · exact c8KeyList_eq_row_11
  · exact c8KeyList_eq_row_12
  · exact c8KeyList_eq_row_13
  · exact c8KeyList_eq_row_14
  · exact c8KeyList_eq_row_15
  · exact c8KeyList_eq_row_16
  · exact c8KeyList_eq_row_17
  · exact c8KeyList_eq_row_18
  · exact c8KeyList_eq_row_19
  · exact c8KeyList_eq_row_20
  · exact c8KeyList_eq_row_21
  · exact c8KeyList_eq_row_22
  · exact c8KeyList_eq_row_23
  · exact c8KeyList_eq_row_24
  · exact c8KeyList_eq_row_25
  · exact c8KeyList_eq_row_26
  · exact c8KeyList_eq_row_27
  · exact c8KeyList_eq_row_28
  · exact c8KeyList_eq_row_29
  · exact c8KeyList_eq_row_30
  · exact c8KeyList_eq_row_31
  · exact c8KeyList_eq_row_32
  · exact c8KeyList_eq_row_33
  · exact c8KeyList_eq_row_34
  · exact c8KeyList_eq_row_35
  · exact c8KeyList_eq_row_36
  · exact c8KeyList_eq_row_37
  · exact c8KeyList_eq_row_38
  · exact c8KeyList_eq_row_39
  · exact c8KeyList_eq_row_40
  · exact c8KeyList_eq_row_41
  · exact c8KeyList_eq_row_42
  · exact c8KeyList_eq_row_43
  · exact c8KeyList_eq_row_44
  · exact c8KeyList_eq_row_45
  · exact c8KeyList_eq_row_46
  · exact c8KeyList_eq_row_47
  · exact c8KeyList_eq_row_48
  · exact c8KeyList_eq_row_49
  · exact c8KeyList_eq_row_50
  · exact c8KeyList_eq_row_51
  · exact c8KeyList_eq_row_52
  · exact c8KeyList_eq_row_53
  · exact c8KeyList_eq_row_54
  · exact c8KeyList_eq_row_55
  · exact c8KeyList_eq_row_56
  · exact c8KeyList_eq_row_57
  · exact c8KeyList_eq_row_58
  · exact c8KeyList_eq_row_59
  · exact c8KeyList_eq_row_60
  · exact c8KeyList_eq_row_61
  · exact c8KeyList_eq_row_62
  · exact c8KeyList_eq_row_63
  · exact c8KeyList_eq_row_64
  · exact c8KeyList_eq_row_65
  · exact c8KeyList_eq_row_66
  · exact c8KeyList_eq_row_67
  · exact c8KeyList_eq_row_68
  · exact c8KeyList_eq_row_69

lemma c8KeyList_eq_sparse (r : Fin 70) :
    aggregateSparse (c8KeyListIdx r) = c8SparseKeys r :=
  of_decide_eq_true ((List.all_eq_true.mp c8KeyList_eq_all) r (List.mem_finRange r))

def c8BmidRows : Fin 182 → List (Fin 70 × ℚ) :=
  ![
    [(0, ((17 : ℚ) / 8)), (1, ((115406018981 : ℚ) / 34359738368)), (2, (1 : ℚ)), (12, (1 : ℚ)),
      (18, (1 : ℚ)), (21, ((5260239171 : ℚ) / 4294967296)),
      (36, ((6074000999 : ℚ) / 8589934592)), (56, ((6074000999 : ℚ) / 8589934592)),
      (66, ((6074000999 : ℚ) / 8589934592))],
    [(0, ((230812037981 : ℚ) / 68719476736)), (1, ((125 : ℚ) / 8)),
      (2, ((30370004995 : ℚ) / 8589934592)), (12, ((30370004995 : ℚ) / 8589934592)),
      (18, ((30370004995 : ℚ) / 8589934592)), (21, ((260368555125 : ℚ) / 17179869184)),
      (22, ((5260239171 : ℚ) / 2147483648)), (26, ((5260239171 : ℚ) / 2147483648)),
      (29, ((5260239171 : ℚ) / 2147483648)), (31, ((20372818725 : ℚ) / 4294967296)),
      (36, (1 : ℚ)), (56, (1 : ℚ)), (66, (1 : ℚ))],
    [(0, (1 : ℚ)), (1, ((60740009995 : ℚ) / 17179869184)), (2, ((205 : ℚ) / 8)),
      (3, ((30370004995 : ℚ) / 8589934592)), (6, ((30370004995 : ℚ) / 8589934592)),
      (8, ((37195507875 : ℚ) / 4294967296)), (21, ((10520478339 : ℚ) / 4294967296)),
      (22, ((379394180325 : ℚ) / 17179869184)), (23, ((5260239171 : ℚ) / 2147483648)),
      (24, ((5260239171 : ℚ) / 2147483648)), (25, ((6442450947 : ℚ) / 1073741824)),
      (32, ((20372818725 : ℚ) / 4294967296)), (36, ((425180069965 : ℚ) / 68719476736)),
      (37, (1 : ℚ)), (43, (1 : ℚ)), (46, ((10520478339 : ℚ) / 4294967296))],
    [(2, ((60740009995 : ℚ) / 17179869184)), (3, ((285 : ℚ) / 8)),
      (4, ((30370004995 : ℚ) / 8589934592)), (5, ((37195507875 : ℚ) / 4294967296)),
      (9, ((37195507875 : ℚ) / 4294967296)), (12, ((60740009995 : ℚ) / 17179869184)),
      (22, ((10520478339 : ℚ) / 4294967296)), (23, ((498419805525 : ℚ) / 17179869184)),
      (26, ((10520478339 : ℚ) / 4294967296)), (36, (1 : ℚ)),
      (37, ((619548101949 : ℚ) / 68719476736)), (38, (1 : ℚ)),
      (40, ((10520478339 : ℚ) / 4294967296)), (47, ((10520478339 : ℚ) / 4294967296)),
      (56, (1 : ℚ))],
    [(3, ((60740009995 : ℚ) / 17179869184)), (4, ((365 : ℚ) / 8)),
      (6, ((60740009995 : ℚ) / 17179869184)), (13, ((60740009995 : ℚ) / 17179869184)),
      (23, ((10520478339 : ℚ) / 4294967296)), (24, ((10520478339 : ℚ) / 4294967296)),
      (27, ((10520478339 : ℚ) / 4294967296)), (37, (1 : ℚ)),
      (38, ((813916133933 : ℚ) / 68719476736)), (39, ((10520478339 : ℚ) / 4294967296)),
      (41, ((10520478339 : ℚ) / 4294967296)), (43, (1 : ℚ)),
      (48, ((10520478339 : ℚ) / 4294967296)), (57, (1 : ℚ))],
    [(4, ((148782031475 : ℚ) / 17179869184)), (7, ((60740009995 : ℚ) / 17179869184)),
      (14, ((60740009995 : ℚ) / 17179869184)), (38, ((42081913349 : ℚ) / 17179869184)),
      (39, ((1008284165917 : ℚ) / 68719476736)), (44, (1 : ℚ)), (58, (1 : ℚ))],
    [(39, ((66537347239 : ℚ) / 17179869184)), (45, (1 : ℚ)), (59, (1 : ℚ))],
    [(3, ((148782031475 : ℚ) / 17179869184)), (5, ((365 : ℚ) / 8)),
      (15, ((60740009995 : ℚ) / 17179869184)), (23, (6 : ℚ)),
      (28, ((10520478339 : ℚ) / 4294967296)), (37, ((42081913349 : ℚ) / 17179869184)),
      (40, ((813916133933 : ℚ) / 68719476736)), (41, (1 : ℚ)),
      (42, ((33268673625 : ℚ) / 8589934592)), (49, ((10520478339 : ℚ) / 4294967296)),
      (60, (1 : ℚ))],
    [(4, ((148782031475 : ℚ) / 17179869184)), (5, ((60740009995 : ℚ) / 17179869184)),
      (16, ((60740009995 : ℚ) / 17179869184)), (38, ((42081913349 : ℚ) / 17179869184)),
      (40, (1 : ℚ)), (41, ((1008284165917 : ℚ) / 68719476736)), (61, (1 : ℚ))],
    [(39, ((42081913349 : ℚ) / 17179869184)), (41, ((42081913349 : ℚ) / 17179869184)),
      (62, (1 : ℚ))],
    [(5, ((235245047175 : ℚ) / 17179869184)), (17, ((60740009995 : ℚ) / 17179869184)),
      (40, ((66537347239 : ℚ) / 17179869184)), (42, ((1008284165917 : ℚ) / 68719476736)),
      (63, (1 : ℚ))],
    [(41, ((66537347239 : ℚ) / 17179869184)), (42, (1 : ℚ)), (64, (1 : ℚ))],
    [(42, ((90907322835 : ℚ) / 17179869184)), (65, (1 : ℚ))],
    [(2, ((60740009995 : ℚ) / 17179869184)), (4, ((30370004995 : ℚ) / 8589934592)),
      (6, ((285 : ℚ) / 8)), (7, ((37195507875 : ℚ) / 4294967296)),
      (10, ((37195507875 : ℚ) / 4294967296)), (18, ((60740009995 : ℚ) / 17179869184)),
      (22, ((10520478339 : ℚ) / 4294967296)), (24, ((498419805525 : ℚ) / 17179869184)),
      (29, ((10520478339 : ℚ) / 4294967296)), (36, (1 : ℚ)), (38, (1 : ℚ)),
      (43, ((619548101949 : ℚ) / 68719476736)), (44, ((10520478339 : ℚ) / 4294967296)),
      (50, ((10520478339 : ℚ) / 4294967296)), (66, (1 : ℚ))],
    [(6, ((148782031475 : ℚ) / 17179869184)), (7, ((365 : ℚ) / 8)),
      (19, ((60740009995 : ℚ) / 17179869184)), (24, (6 : ℚ)),
      (30, ((10520478339 : ℚ) / 4294967296)), (39, (1 : ℚ)),
      (43, ((42081913349 : ℚ) / 17179869184)), (44, ((813916133933 : ℚ) / 68719476736)),
      (45, ((33268673625 : ℚ) / 8589934592)), (51, ((10520478339 : ℚ) / 4294967296)),
      (67, (1 : ℚ))],
    [(7, ((235245047175 : ℚ) / 17179869184)), (20, ((60740009995 : ℚ) / 17179869184)),
      (44, ((66537347239 : ℚ) / 17179869184)), (45, ((1008284165917 : ℚ) / 68719476736)),
      (68, (1 : ℚ))],
    [(45, ((90907322835 : ℚ) / 17179869184)), (69, (1 : ℚ))],
    [(2, ((148782031475 : ℚ) / 17179869184)), (8, ((285 : ℚ) / 8)),
      (9, ((30370004995 : ℚ) / 8589934592)), (10, ((30370004995 : ℚ) / 8589934592)),
      (11, ((117622523625 : ℚ) / 8589934592)), (22, (6 : ℚ)),
      (25, ((498419805525 : ℚ) / 17179869184)), (36, ((42081913349 : ℚ) / 17179869184)),
      (46, ((619548101949 : ℚ) / 68719476736)), (47, (1 : ℚ)), (50, (1 : ℚ)),
      (52, ((33268673625 : ℚ) / 8589934592))],
    [(3, ((148782031475 : ℚ) / 17179869184)), (8, ((60740009995 : ℚ) / 17179869184)),
      (9, ((365 : ℚ) / 8)), (23, (6 : ℚ)), (25, ((10520478339 : ℚ) / 4294967296)),
      (37, ((42081913349 : ℚ) / 17179869184)), (46, (1 : ℚ)),
      (47, ((813916133933 : ℚ) / 68719476736)), (48, (1 : ℚ)),
      (49, ((10520478339 : ℚ) / 4294967296)), (53, ((33268673625 : ℚ) / 8589934592))],
    [(4, ((148782031475 : ℚ) / 17179869184)), (9, ((60740009995 : ℚ) / 17179869184)),
      (10, ((60740009995 : ℚ) / 17179869184)), (38, ((42081913349 : ℚ) / 17179869184)),
      (47, (1 : ℚ)), (48, ((1008284165917 : ℚ) / 68719476736)), (50, (1 : ℚ))],
    [(39, ((42081913349 : ℚ) / 17179869184)), (48, ((42081913349 : ℚ) / 17179869184)),
      (51, (1 : ℚ))],
    [(5, ((148782031475 : ℚ) / 17179869184)), (9, ((148782031475 : ℚ) / 17179869184)),
      (40, ((42081913349 : ℚ) / 17179869184)), (47, ((42081913349 : ℚ) / 17179869184)),
      (49, ((1008284165917 : ℚ) / 68719476736))],
    [(41, ((42081913349 : ℚ) / 17179869184)), (48, ((42081913349 : ℚ) / 17179869184)),
      (49, (1 : ℚ))],
    [(42, ((42081913349 : ℚ) / 17179869184)), (49, ((66537347239 : ℚ) / 17179869184))],
    [(6, ((148782031475 : ℚ) / 17179869184)), (8, ((60740009995 : ℚ) / 17179869184)),
      (10, ((365 : ℚ) / 8)), (24, (6 : ℚ)), (25, ((10520478339 : ℚ) / 4294967296)),
      (43, ((42081913349 : ℚ) / 17179869184)), (46, (1 : ℚ)), (48, (1 : ℚ)),
      (50, ((813916133933 : ℚ) / 68719476736)), (51, ((10520478339 : ℚ) / 4294967296)),
      (54, ((33268673625 : ℚ) / 8589934592))],
    [(7, ((148782031475 : ℚ) / 17179869184)), (10, ((148782031475 : ℚ) / 17179869184)),
      (44, ((42081913349 : ℚ) / 17179869184)), (50, ((42081913349 : ℚ) / 17179869184)),
      (51, ((1008284165917 : ℚ) / 68719476736))],
    [(45, ((42081913349 : ℚ) / 17179869184)), (51, ((66537347239 : ℚ) / 17179869184))],
    [(8, ((235245047175 : ℚ) / 17179869184)), (11, ((365 : ℚ) / 8)),
      (25, ((40745637393 : ℚ) / 4294967296)), (46, ((66537347239 : ℚ) / 17179869184)),
      (52, ((813916133933 : ℚ) / 68719476736)), (53, (1 : ℚ)), (54, (1 : ℚ)),
      (55, ((11363415357 : ℚ) / 2147483648))],
    [(9, ((235245047175 : ℚ) / 17179869184)), (11, ((60740009995 : ℚ) / 17179869184)),
      (47, ((66537347239 : ℚ) / 17179869184)), (52, (1 : ℚ)),
      (53, ((1008284165917 : ℚ) / 68719476736))],
    [(48, ((66537347239 : ℚ) / 17179869184)), (53, (1 : ℚ)), (54, (1 : ℚ))],
    [(49, ((66537347239 : ℚ) / 17179869184)), (53, ((42081913349 : ℚ) / 17179869184))],
    [(10, ((235245047175 : ℚ) / 17179869184)), (11, ((60740009995 : ℚ) / 17179869184)),
      (50, ((66537347239 : ℚ) / 17179869184)), (52, (1 : ℚ)),
      (54, ((1008284165917 : ℚ) / 68719476736))],
    [(51, ((66537347239 : ℚ) / 17179869184)), (54, ((42081913349 : ℚ) / 17179869184))],
    [(11, ((321405922185 : ℚ) / 17179869184)), (52, ((90907322835 : ℚ) / 17179869184)),
      (55, ((1008284165917 : ℚ) / 68719476736))],
    [(53, ((90907322835 : ℚ) / 17179869184)), (55, (1 : ℚ))],
    [(54, ((90907322835 : ℚ) / 17179869184)), (55, (1 : ℚ))],
    [(55, ((115246066019 : ℚ) / 17179869184))],
    [(0, (1 : ℚ)), (1, ((60740009995 : ℚ) / 17179869184)),
      (3, ((30370004995 : ℚ) / 8589934592)), (12, ((205 : ℚ) / 8)),
      (13, ((30370004995 : ℚ) / 8589934592)), (15, ((37195507875 : ℚ) / 4294967296)),
      (21, ((10520478339 : ℚ) / 4294967296)), (23, ((5260239171 : ℚ) / 2147483648)),
      (26, ((379394180325 : ℚ) / 17179869184)), (27, ((5260239171 : ℚ) / 2147483648)),
      (28, ((6442450947 : ℚ) / 1073741824)), (33, ((20372818725 : ℚ) / 4294967296)),
      (37, (1 : ℚ)), (56, ((425180069965 : ℚ) / 68719476736)), (57, (1 : ℚ)),
      (60, ((10520478339 : ℚ) / 4294967296))],
    [(4, ((30370004995 : ℚ) / 8589934592)), (12, ((60740009995 : ℚ) / 17179869184)),
      (13, ((285 : ℚ) / 8)), (14, ((37195507875 : ℚ) / 4294967296)),
      (16, ((37195507875 : ℚ) / 4294967296)), (18, ((60740009995 : ℚ) / 17179869184)),
      (26, ((10520478339 : ℚ) / 4294967296)), (27, ((498419805525 : ℚ) / 17179869184)),
      (29, ((10520478339 : ℚ) / 4294967296)), (38, (1 : ℚ)), (56, (1 : ℚ)),
      (57, ((619548101949 : ℚ) / 68719476736)), (58, ((10520478339 : ℚ) / 4294967296)),
      (61, ((10520478339 : ℚ) / 4294967296)), (66, (1 : ℚ))],
    [(13, ((148782031475 : ℚ) / 17179869184)), (14, ((365 : ℚ) / 8)),
      (19, ((60740009995 : ℚ) / 17179869184)), (27, (6 : ℚ)),
      (30, ((10520478339 : ℚ) / 4294967296)), (39, (1 : ℚ)),
      (57, ((42081913349 : ℚ) / 17179869184)), (58, ((813916133933 : ℚ) / 68719476736)),
      (59, ((33268673625 : ℚ) / 8589934592)), (62, ((10520478339 : ℚ) / 4294967296)),
      (67, (1 : ℚ))],
    [(14, ((235245047175 : ℚ) / 17179869184)), (20, ((60740009995 : ℚ) / 17179869184)),
      (58, ((66537347239 : ℚ) / 17179869184)), (59, ((1008284165917 : ℚ) / 68719476736)),
      (68, (1 : ℚ))],
    [(59, ((90907322835 : ℚ) / 17179869184)), (69, (1 : ℚ))],
    [(5, ((30370004995 : ℚ) / 8589934592)), (12, ((148782031475 : ℚ) / 17179869184)),
      (15, ((285 : ℚ) / 8)), (16, ((30370004995 : ℚ) / 8589934592)),
      (17, ((117622523625 : ℚ) / 8589934592)), (26, (6 : ℚ)),
      (28, ((498419805525 : ℚ) / 17179869184)), (40, (1 : ℚ)),
      (56, ((42081913349 : ℚ) / 17179869184)), (60, ((619548101949 : ℚ) / 68719476736)),
      (61, (1 : ℚ)), (63, ((33268673625 : ℚ) / 8589934592))],
    [(13, ((148782031475 : ℚ) / 17179869184)), (15, ((60740009995 : ℚ) / 17179869184)),
      (16, ((365 : ℚ) / 8)), (27, (6 : ℚ)), (28, ((10520478339 : ℚ) / 4294967296)),
      (41, (1 : ℚ)), (57, ((42081913349 : ℚ) / 17179869184)), (60, (1 : ℚ)),
      (61, ((813916133933 : ℚ) / 68719476736)), (62, ((10520478339 : ℚ) / 4294967296)),
      (64, ((33268673625 : ℚ) / 8589934592))],
    [(14, ((148782031475 : ℚ) / 17179869184)), (16, ((148782031475 : ℚ) / 17179869184)),
      (58, ((42081913349 : ℚ) / 17179869184)), (61, ((42081913349 : ℚ) / 17179869184)),
      (62, ((1008284165917 : ℚ) / 68719476736))],
    [(59, ((42081913349 : ℚ) / 17179869184)), (62, ((66537347239 : ℚ) / 17179869184))],
    [(15, ((235245047175 : ℚ) / 17179869184)), (17, ((365 : ℚ) / 8)),
      (28, ((40745637393 : ℚ) / 4294967296)), (42, (1 : ℚ)),
      (60, ((66537347239 : ℚ) / 17179869184)), (63, ((813916133933 : ℚ) / 68719476736)),
      (64, (1 : ℚ)), (65, ((11363415357 : ℚ) / 2147483648))],
    [(16, ((235245047175 : ℚ) / 17179869184)), (17, ((60740009995 : ℚ) / 17179869184)),
      (61, ((66537347239 : ℚ) / 17179869184)), (63, (1 : ℚ)),
      (64, ((1008284165917 : ℚ) / 68719476736))],
    [(62, ((66537347239 : ℚ) / 17179869184)), (64, ((42081913349 : ℚ) / 17179869184))],
    [(17, ((321405922185 : ℚ) / 17179869184)), (63, ((90907322835 : ℚ) / 17179869184)),
      (65, ((1008284165917 : ℚ) / 68719476736))],
    [(64, ((90907322835 : ℚ) / 17179869184)), (65, (1 : ℚ))],
    [(65, ((115246066019 : ℚ) / 17179869184))],
    [(0, (1 : ℚ)), (1, ((60740009995 : ℚ) / 17179869184)),
      (6, ((30370004995 : ℚ) / 8589934592)), (13, ((30370004995 : ℚ) / 8589934592)),
      (18, ((205 : ℚ) / 8)), (19, ((37195507875 : ℚ) / 4294967296)),
      (21, ((10520478339 : ℚ) / 4294967296)), (24, ((5260239171 : ℚ) / 2147483648)),
      (27, ((5260239171 : ℚ) / 2147483648)), (29, ((379394180325 : ℚ) / 17179869184)),
      (30, ((6442450947 : ℚ) / 1073741824)), (34, ((20372818725 : ℚ) / 4294967296)),
      (43, (1 : ℚ)), (57, (1 : ℚ)), (66, ((425180069965 : ℚ) / 68719476736)),
      (67, ((10520478339 : ℚ) / 4294967296))],
    [(7, ((30370004995 : ℚ) / 8589934592)), (14, ((30370004995 : ℚ) / 8589934592)),
      (18, ((148782031475 : ℚ) / 17179869184)), (19, ((285 : ℚ) / 8)),
      (20, ((117622523625 : ℚ) / 8589934592)), (29, (6 : ℚ)),
      (30, ((498419805525 : ℚ) / 17179869184)), (44, (1 : ℚ)), (58, (1 : ℚ)),
      (66, ((42081913349 : ℚ) / 17179869184)), (67, ((619548101949 : ℚ) / 68719476736)),
      (68, ((33268673625 : ℚ) / 8589934592))],
    [(19, ((235245047175 : ℚ) / 17179869184)), (20, ((365 : ℚ) / 8)),
      (30, ((40745637393 : ℚ) / 4294967296)), (45, (1 : ℚ)), (59, (1 : ℚ)),
      (67, ((66537347239 : ℚ) / 17179869184)), (68, ((813916133933 : ℚ) / 68719476736)),
      (69, ((11363415357 : ℚ) / 2147483648))],
    [(20, ((321405922185 : ℚ) / 17179869184)), (68, ((90907322835 : ℚ) / 17179869184)),
      (69, ((1008284165917 : ℚ) / 68719476736))],
    [(69, ((115246066019 : ℚ) / 17179869184))],
    [(0, ((42081913349 : ℚ) / 34359738368)), (1, ((1041474220325 : ℚ) / 68719476736)),
      (2, ((21040956675 : ℚ) / 8589934592)), (12, ((21040956675 : ℚ) / 8589934592)),
      (18, ((21040956675 : ℚ) / 8589934592)), (21, ((329 : ℚ) / 8)),
      (22, ((54666008991 : ℚ) / 8589934592)), (26, ((54666008991 : ℚ) / 8589934592)),
      (29, ((54666008991 : ℚ) / 8589934592)), (31, ((1199749740975 : ℚ) / 34359738368)),
      (32, ((16634336805 : ℚ) / 4294967296)), (33, ((16634336805 : ℚ) / 4294967296)),
      (34, ((16634336805 : ℚ) / 4294967296)), (35, ((22005159225 : ℚ) / 2147483648))],
    [(1, ((42081913349 : ℚ) / 17179869184)), (2, ((1517576721045 : ℚ) / 68719476736)),
      (3, ((21040956675 : ℚ) / 8589934592)), (6, ((21040956675 : ℚ) / 8589934592)),
      (8, (6 : ℚ)), (21, ((109332017991 : ℚ) / 17179869184)), (22, ((473 : ℚ) / 8)),
      (23, ((54666008991 : ℚ) / 8589934592)), (24, ((54666008991 : ℚ) / 8589934592)),
      (25, ((66951914175 : ℚ) / 4294967296)), (31, ((33268673625 : ℚ) / 8589934592)),
      (32, ((1576141816575 : ℚ) / 34359738368)), (36, ((42081913349 : ℚ) / 34359738368))],
    [(2, ((42081913349 : ℚ) / 17179869184)), (3, ((1993679221765 : ℚ) / 68719476736)),
      (4, ((21040956675 : ℚ) / 8589934592)), (5, (6 : ℚ)), (9, (6 : ℚ)),
      (12, ((42081913349 : ℚ) / 17179869184)), (22, ((109332017991 : ℚ) / 17179869184)),
      (23, ((617 : ℚ) / 8)), (26, ((109332017991 : ℚ) / 17179869184)),
      (32, ((33268673625 : ℚ) / 8589934592)), (33, ((33268673625 : ℚ) / 8589934592)),
      (37, ((42081913349 : ℚ) / 34359738368))],
    [(3, ((42081913349 : ℚ) / 17179869184)), (4, ((2469781722485 : ℚ) / 68719476736)),
      (6, ((42081913349 : ℚ) / 17179869184)), (13, ((42081913349 : ℚ) / 17179869184)),
      (23, ((109332017991 : ℚ) / 17179869184)), (24, ((109332017991 : ℚ) / 17179869184)),
      (27, ((109332017991 : ℚ) / 17179869184)), (38, ((42081913349 : ℚ) / 34359738368))],
    [(4, (6 : ℚ)), (7, ((42081913349 : ℚ) / 17179869184)),
      (14, ((42081913349 : ℚ) / 17179869184)), (39, ((42081913349 : ℚ) / 34359738368))],
    [(3, (6 : ℚ)), (5, ((2469781722485 : ℚ) / 68719476736)),
      (15, ((42081913349 : ℚ) / 17179869184)), (23, ((267807656655 : ℚ) / 17179869184)),
      (28, ((109332017991 : ℚ) / 17179869184)), (40, ((42081913349 : ℚ) / 34359738368))],
    [(4, (6 : ℚ)), (5, ((42081913349 : ℚ) / 17179869184)),
      (16, ((42081913349 : ℚ) / 17179869184)), (41, ((42081913349 : ℚ) / 34359738368))],
    [(5, ((162982549575 : ℚ) / 17179869184)), (17, ((42081913349 : ℚ) / 17179869184)),
      (42, ((42081913349 : ℚ) / 34359738368))],
    [(2, ((42081913349 : ℚ) / 17179869184)), (4, ((21040956675 : ℚ) / 8589934592)),
      (6, ((1993679221765 : ℚ) / 68719476736)), (7, (6 : ℚ)), (10, (6 : ℚ)),
      (18, ((42081913349 : ℚ) / 17179869184)), (22, ((109332017991 : ℚ) / 17179869184)),
      (24, ((617 : ℚ) / 8)), (29, ((109332017991 : ℚ) / 17179869184)),
      (32, ((33268673625 : ℚ) / 8589934592)), (34, ((33268673625 : ℚ) / 8589934592)),
      (43, ((42081913349 : ℚ) / 34359738368))],
    [(6, (6 : ℚ)), (7, ((2469781722485 : ℚ) / 68719476736)),
      (19, ((42081913349 : ℚ) / 17179869184)), (24, ((267807656655 : ℚ) / 17179869184)),
      (30, ((109332017991 : ℚ) / 17179869184)), (44, ((42081913349 : ℚ) / 34359738368))],
    [(7, ((162982549575 : ℚ) / 17179869184)), (20, ((42081913349 : ℚ) / 17179869184)),
      (45, ((42081913349 : ℚ) / 34359738368))],
    [(2, (6 : ℚ)), (8, ((1993679221765 : ℚ) / 68719476736)),
      (9, ((21040956675 : ℚ) / 8589934592)), (10, ((21040956675 : ℚ) / 8589934592)),
      (11, ((81491274795 : ℚ) / 8589934592)), (22, ((267807656655 : ℚ) / 17179869184)),
      (25, ((617 : ℚ) / 8)), (32, ((81491274795 : ℚ) / 8589934592)),
      (46, ((42081913349 : ℚ) / 34359738368))],
    [(3, (6 : ℚ)), (8, ((42081913349 : ℚ) / 17179869184)),
      (9, ((2469781722485 : ℚ) / 68719476736)), (23, ((267807656655 : ℚ) / 17179869184)),
      (25, ((109332017991 : ℚ) / 17179869184)), (47, ((42081913349 : ℚ) / 34359738368))],
    [(4, (6 : ℚ)), (9, ((42081913349 : ℚ) / 17179869184)),
      (10, ((42081913349 : ℚ) / 17179869184)), (48, ((42081913349 : ℚ) / 34359738368))],
    [(5, (6 : ℚ)), (9, (6 : ℚ)), (49, ((42081913349 : ℚ) / 34359738368))],
    [(6, (6 : ℚ)), (8, ((42081913349 : ℚ) / 17179869184)),
      (10, ((2469781722485 : ℚ) / 68719476736)), (24, ((267807656655 : ℚ) / 17179869184)),
      (25, ((109332017991 : ℚ) / 17179869184)), (50, ((42081913349 : ℚ) / 34359738368))],
    [(7, (6 : ℚ)), (10, (6 : ℚ)), (51, ((42081913349 : ℚ) / 34359738368))],
    [(8, ((162982549575 : ℚ) / 17179869184)), (11, ((2469781722485 : ℚ) / 68719476736)),
      (25, ((423441084915 : ℚ) / 17179869184)), (52, ((42081913349 : ℚ) / 34359738368))],
    [(9, ((162982549575 : ℚ) / 17179869184)), (11, ((42081913349 : ℚ) / 17179869184)),
      (53, ((42081913349 : ℚ) / 34359738368))],
    [(10, ((162982549575 : ℚ) / 17179869184)), (11, ((42081913349 : ℚ) / 17179869184)),
      (54, ((42081913349 : ℚ) / 34359738368))],
    [(11, ((222676554829 : ℚ) / 17179869184)), (55, ((42081913349 : ℚ) / 34359738368))],
    [(1, ((42081913349 : ℚ) / 17179869184)), (3, ((21040956675 : ℚ) / 8589934592)),
      (12, ((1517576721045 : ℚ) / 68719476736)), (13, ((21040956675 : ℚ) / 8589934592)),
      (15, (6 : ℚ)), (21, ((109332017991 : ℚ) / 17179869184)),
      (23, ((54666008991 : ℚ) / 8589934592)), (26, ((473 : ℚ) / 8)),
      (27, ((54666008991 : ℚ) / 8589934592)), (28, ((66951914175 : ℚ) / 4294967296)),
      (31, ((33268673625 : ℚ) / 8589934592)), (33, ((1576141816575 : ℚ) / 34359738368)),
      (56, ((42081913349 : ℚ) / 34359738368))],
    [(4, ((21040956675 : ℚ) / 8589934592)), (12, ((42081913349 : ℚ) / 17179869184)),
      (13, ((1993679221765 : ℚ) / 68719476736)), (14, (6 : ℚ)), (16, (6 : ℚ)),
      (18, ((42081913349 : ℚ) / 17179869184)), (26, ((109332017991 : ℚ) / 17179869184)),
      (27, ((617 : ℚ) / 8)), (29, ((109332017991 : ℚ) / 17179869184)),
      (33, ((33268673625 : ℚ) / 8589934592)), (34, ((33268673625 : ℚ) / 8589934592)),
      (57, ((42081913349 : ℚ) / 34359738368))],
    [(13, (6 : ℚ)), (14, ((2469781722485 : ℚ) / 68719476736)),
      (19, ((42081913349 : ℚ) / 17179869184)), (27, ((267807656655 : ℚ) / 17179869184)),
      (30, ((109332017991 : ℚ) / 17179869184)), (58, ((42081913349 : ℚ) / 34359738368))],
    [(14, ((162982549575 : ℚ) / 17179869184)), (20, ((42081913349 : ℚ) / 17179869184)),
      (59, ((42081913349 : ℚ) / 34359738368))],
    [(5, ((21040956675 : ℚ) / 8589934592)), (12, (6 : ℚ)),
      (15, ((1993679221765 : ℚ) / 68719476736)), (16, ((21040956675 : ℚ) / 8589934592)),
      (17, ((81491274795 : ℚ) / 8589934592)), (26, ((267807656655 : ℚ) / 17179869184)),
      (28, ((617 : ℚ) / 8)), (33, ((81491274795 : ℚ) / 8589934592)),
      (60, ((42081913349 : ℚ) / 34359738368))],
    [(13, (6 : ℚ)), (15, ((42081913349 : ℚ) / 17179869184)),
      (16, ((2469781722485 : ℚ) / 68719476736)), (27, ((267807656655 : ℚ) / 17179869184)),
      (28, ((109332017991 : ℚ) / 17179869184)), (61, ((42081913349 : ℚ) / 34359738368))],
    [(14, (6 : ℚ)), (16, (6 : ℚ)), (62, ((42081913349 : ℚ) / 34359738368))],
    [(15, ((162982549575 : ℚ) / 17179869184)), (17, ((2469781722485 : ℚ) / 68719476736)),
      (28, ((423441084915 : ℚ) / 17179869184)), (63, ((42081913349 : ℚ) / 34359738368))],
    [(16, ((162982549575 : ℚ) / 17179869184)), (17, ((42081913349 : ℚ) / 17179869184)),
      (64, ((42081913349 : ℚ) / 34359738368))],
    [(17, ((222676554829 : ℚ) / 17179869184)), (65, ((42081913349 : ℚ) / 34359738368))],
    [(1, ((42081913349 : ℚ) / 17179869184)), (6, ((21040956675 : ℚ) / 8589934592)),
      (13, ((21040956675 : ℚ) / 8589934592)), (18, ((1517576721045 : ℚ) / 68719476736)),
      (19, (6 : ℚ)), (21, ((109332017991 : ℚ) / 17179869184)),
      (24, ((54666008991 : ℚ) / 8589934592)), (27, ((54666008991 : ℚ) / 8589934592)),
      (29, ((473 : ℚ) / 8)), (30, ((66951914175 : ℚ) / 4294967296)),
      (31, ((33268673625 : ℚ) / 8589934592)), (34, ((1576141816575 : ℚ) / 34359738368)),
      (66, ((42081913349 : ℚ) / 34359738368))],
    [(7, ((21040956675 : ℚ) / 8589934592)), (14, ((21040956675 : ℚ) / 8589934592)),
      (18, (6 : ℚ)), (19, ((1993679221765 : ℚ) / 68719476736)),
      (20, ((81491274795 : ℚ) / 8589934592)), (29, ((267807656655 : ℚ) / 17179869184)),
      (30, ((617 : ℚ) / 8)), (34, ((81491274795 : ℚ) / 8589934592)),
      (67, ((42081913349 : ℚ) / 34359738368))],
    [(19, ((162982549575 : ℚ) / 17179869184)), (20, ((2469781722485 : ℚ) / 68719476736)),
      (30, ((423441084915 : ℚ) / 17179869184)), (68, ((42081913349 : ℚ) / 34359738368))],
    [(20, ((222676554829 : ℚ) / 17179869184)), (69, ((42081913349 : ℚ) / 34359738368))],
    [(1, ((162982549575 : ℚ) / 34359738368)), (21, ((2399499481185 : ℚ) / 68719476736)),
      (22, ((33268673619 : ℚ) / 8589934592)), (26, ((33268673619 : ℚ) / 8589934592)),
      (29, ((33268673619 : ℚ) / 8589934592)), (31, ((629 : ℚ) / 8)),
      (32, ((78962012987 : ℚ) / 8589934592)), (33, ((78962012987 : ℚ) / 8589934592)),
      (34, ((78962012987 : ℚ) / 8589934592)), (35, ((538354919417 : ℚ) / 8589934592))],
    [(2, ((162982549575 : ℚ) / 34359738368)), (21, ((66537347239 : ℚ) / 17179869184)),
      (22, ((3152283632145 : ℚ) / 68719476736)), (23, ((33268673619 : ℚ) / 8589934592)),
      (24, ((33268673619 : ℚ) / 8589934592)), (25, ((40745637393 : ℚ) / 4294967296)),
      (31, ((157924025987 : ℚ) / 17179869184)), (32, ((837 : ℚ) / 8)),
      (35, ((11363415357 : ℚ) / 2147483648))],
    [(3, ((162982549575 : ℚ) / 34359738368)), (22, ((66537347239 : ℚ) / 17179869184)),
      (23, ((3905067783105 : ℚ) / 68719476736)), (26, ((66537347239 : ℚ) / 17179869184)),
      (32, ((157924025987 : ℚ) / 17179869184)), (33, ((157924025987 : ℚ) / 17179869184))],
    [(4, ((162982549575 : ℚ) / 34359738368)), (23, ((66537347239 : ℚ) / 17179869184)),
      (24, ((66537347239 : ℚ) / 17179869184)), (27, ((66537347239 : ℚ) / 17179869184))],
    [(5, ((162982549575 : ℚ) / 34359738368)), (23, ((162982549575 : ℚ) / 17179869184)),
      (28, ((66537347239 : ℚ) / 17179869184))],
    [(6, ((162982549575 : ℚ) / 34359738368)), (22, ((66537347239 : ℚ) / 17179869184)),
      (24, ((3905067783105 : ℚ) / 68719476736)), (29, ((66537347239 : ℚ) / 17179869184)),
      (32, ((157924025987 : ℚ) / 17179869184)), (34, ((157924025987 : ℚ) / 17179869184))],
    [(7, ((162982549575 : ℚ) / 34359738368)), (24, ((162982549575 : ℚ) / 17179869184)),
      (30, ((66537347239 : ℚ) / 17179869184))],
    [(8, ((162982549575 : ℚ) / 34359738368)), (22, ((162982549575 : ℚ) / 17179869184)),
      (25, ((3905067783105 : ℚ) / 68719476736)), (32, ((386833281835 : ℚ) / 17179869184))],
    [(9, ((162982549575 : ℚ) / 34359738368)), (23, ((162982549575 : ℚ) / 17179869184)),
      (25, ((66537347239 : ℚ) / 17179869184))],
    [(10, ((162982549575 : ℚ) / 34359738368)), (24, ((162982549575 : ℚ) / 17179869184)),
      (25, ((66537347239 : ℚ) / 17179869184))],
    [(11, ((162982549575 : ℚ) / 34359738368)), (25, (15 : ℚ))],
    [(12, ((162982549575 : ℚ) / 34359738368)), (21, ((66537347239 : ℚ) / 17179869184)),
      (23, ((33268673619 : ℚ) / 8589934592)), (26, ((3152283632145 : ℚ) / 68719476736)),
      (27, ((33268673619 : ℚ) / 8589934592)), (28, ((40745637393 : ℚ) / 4294967296)),
      (31, ((157924025987 : ℚ) / 17179869184)), (33, ((837 : ℚ) / 8)),
      (35, ((11363415357 : ℚ) / 2147483648))],
    [(13, ((162982549575 : ℚ) / 34359738368)), (26, ((66537347239 : ℚ) / 17179869184)),
      (27, ((3905067783105 : ℚ) / 68719476736)), (29, ((66537347239 : ℚ) / 17179869184)),
      (33, ((157924025987 : ℚ) / 17179869184)), (34, ((157924025987 : ℚ) / 17179869184))],
    [(14, ((162982549575 : ℚ) / 34359738368)), (27, ((162982549575 : ℚ) / 17179869184)),
      (30, ((66537347239 : ℚ) / 17179869184))],
    [(15, ((162982549575 : ℚ) / 34359738368)), (26, ((162982549575 : ℚ) / 17179869184)),
      (28, ((3905067783105 : ℚ) / 68719476736)), (33, ((386833281835 : ℚ) / 17179869184))],
    [(16, ((162982549575 : ℚ) / 34359738368)), (27, ((162982549575 : ℚ) / 17179869184)),
      (28, ((66537347239 : ℚ) / 17179869184))],
    [(17, ((162982549575 : ℚ) / 34359738368)), (28, (15 : ℚ))],
    [(18, ((162982549575 : ℚ) / 34359738368)), (21, ((66537347239 : ℚ) / 17179869184)),
      (24, ((33268673619 : ℚ) / 8589934592)), (27, ((33268673619 : ℚ) / 8589934592)),
      (29, ((3152283632145 : ℚ) / 68719476736)), (30, ((40745637393 : ℚ) / 4294967296)),
      (31, ((157924025987 : ℚ) / 17179869184)), (34, ((837 : ℚ) / 8)),
      (35, ((11363415357 : ℚ) / 2147483648))],
    [(19, ((162982549575 : ℚ) / 34359738368)), (29, ((162982549575 : ℚ) / 17179869184)),
      (30, ((3905067783105 : ℚ) / 68719476736)), (34, ((386833281835 : ℚ) / 17179869184))],
    [(20, ((162982549575 : ℚ) / 34359738368)), (30, (15 : ℚ))],
    [(21, ((352082547389 : ℚ) / 34359738368)), (31, ((4306839357279 : ℚ) / 68719476736)),
      (32, ((45453661417 : ℚ) / 8589934592)), (33, ((45453661417 : ℚ) / 8589934592)),
      (34, ((45453661417 : ℚ) / 8589934592)), (35, ((1025 : ℚ) / 8))],
    [(22, ((352082547389 : ℚ) / 34359738368)), (31, ((90907322835 : ℚ) / 17179869184)),
      (32, ((5335338308271 : ℚ) / 68719476736)), (35, ((206516033983 : ℚ) / 17179869184))],
    [(23, ((352082547389 : ℚ) / 34359738368)), (32, ((90907322835 : ℚ) / 17179869184)),
      (33, ((90907322835 : ℚ) / 17179869184))],
    [(24, ((352082547389 : ℚ) / 34359738368)), (32, ((90907322835 : ℚ) / 17179869184)),
      (34, ((90907322835 : ℚ) / 17179869184))],
    [(25, ((352082547389 : ℚ) / 34359738368)), (32, ((222676554829 : ℚ) / 17179869184))],
    [(26, ((352082547389 : ℚ) / 34359738368)), (31, ((90907322835 : ℚ) / 17179869184)),
      (33, ((5335338308271 : ℚ) / 68719476736)), (35, ((206516033983 : ℚ) / 17179869184))],
    [(27, ((352082547389 : ℚ) / 34359738368)), (33, ((90907322835 : ℚ) / 17179869184)),
      (34, ((90907322835 : ℚ) / 17179869184))],
    [(28, ((352082547389 : ℚ) / 34359738368)), (33, ((222676554829 : ℚ) / 17179869184))],
    [(29, ((352082547389 : ℚ) / 34359738368)), (31, ((90907322835 : ℚ) / 17179869184)),
      (34, ((5335338308271 : ℚ) / 68719476736)), (35, ((206516033983 : ℚ) / 17179869184))],
    [(30, ((352082547389 : ℚ) / 34359738368)), (34, ((222676554829 : ℚ) / 17179869184))],
    [(31, ((609824860535 : ℚ) / 34359738368)), (35, ((6763775807321 : ℚ) / 68719476736))],
    [(32, ((609824860535 : ℚ) / 34359738368)), (35, ((115246066019 : ℚ) / 17179869184))],
    [(33, ((609824860535 : ℚ) / 34359738368)), (35, ((115246066019 : ℚ) / 17179869184))],
    [(34, ((609824860535 : ℚ) / 34359738368)), (35, ((115246066019 : ℚ) / 17179869184))],
    [(35, ((936263466329 : ℚ) / 34359738368))],
    [(0, ((12148001999 : ℚ) / 17179869184)), (1, (1 : ℚ)),
      (2, ((212590034965 : ℚ) / 34359738368)), (3, (1 : ℚ)), (6, (1 : ℚ)),
      (8, ((5260239171 : ℚ) / 2147483648)), (22, ((5260239171 : ℚ) / 4294967296)),
      (36, ((33 : ℚ) / 8)), (37, ((6074000999 : ℚ) / 8589934592)),
      (43, ((6074000999 : ℚ) / 8589934592)), (46, ((7439101575 : ℚ) / 4294967296))],
    [(2, (1 : ℚ)), (3, ((309774050949 : ℚ) / 34359738368)), (4, (1 : ℚ)),
      (5, ((5260239171 : ℚ) / 2147483648)), (9, ((5260239171 : ℚ) / 2147483648)), (12, (1 : ℚ)),
      (23, ((5260239171 : ℚ) / 4294967296)), (36, ((12148001999 : ℚ) / 17179869184)),
      (37, ((49 : ℚ) / 8)), (38, ((6074000999 : ℚ) / 8589934592)),
      (40, ((7439101575 : ℚ) / 4294967296)), (47, ((7439101575 : ℚ) / 4294967296)),
      (56, ((12148001999 : ℚ) / 17179869184))],
    [(3, (1 : ℚ)), (4, ((406958066933 : ℚ) / 34359738368)), (6, (1 : ℚ)), (13, (1 : ℚ)),
      (37, ((12148001999 : ℚ) / 17179869184)), (38, ((65 : ℚ) / 8)),
      (39, ((7439101575 : ℚ) / 4294967296)), (41, ((7439101575 : ℚ) / 4294967296)),
      (43, ((12148001999 : ℚ) / 17179869184)), (48, ((7439101575 : ℚ) / 4294967296)),
      (57, ((12148001999 : ℚ) / 17179869184))],
    [(4, ((21040956675 : ℚ) / 8589934592)), (7, (1 : ℚ)), (14, (1 : ℚ)),
      (38, ((29756406295 : ℚ) / 17179869184)), (39, ((81 : ℚ) / 8)),
      (44, ((12148001999 : ℚ) / 17179869184)), (58, ((12148001999 : ℚ) / 17179869184))],
    [(39, ((47049009435 : ℚ) / 17179869184)), (45, ((12148001999 : ℚ) / 17179869184)),
      (59, ((12148001999 : ℚ) / 17179869184))],
    [(3, ((21040956675 : ℚ) / 8589934592)), (5, ((406958066933 : ℚ) / 34359738368)),
      (15, (1 : ℚ)), (37, ((29756406295 : ℚ) / 17179869184)), (40, ((65 : ℚ) / 8)),
      (41, ((6074000999 : ℚ) / 8589934592)), (42, ((23524504725 : ℚ) / 8589934592)),
      (49, ((7439101575 : ℚ) / 4294967296)), (60, ((12148001999 : ℚ) / 17179869184))],
    [(4, ((21040956675 : ℚ) / 8589934592)), (5, (1 : ℚ)), (16, (1 : ℚ)),
      (38, ((29756406295 : ℚ) / 17179869184)), (40, ((12148001999 : ℚ) / 17179869184)),
      (41, ((81 : ℚ) / 8)), (61, ((12148001999 : ℚ) / 17179869184))],
    [(39, ((29756406295 : ℚ) / 17179869184)), (41, ((29756406295 : ℚ) / 17179869184)),
      (62, ((12148001999 : ℚ) / 17179869184))],
    [(5, ((33268673619 : ℚ) / 8589934592)), (17, (1 : ℚ)),
      (40, ((47049009435 : ℚ) / 17179869184)), (42, ((81 : ℚ) / 8)),
      (63, ((12148001999 : ℚ) / 17179869184))],
    [(41, ((47049009435 : ℚ) / 17179869184)), (42, ((12148001999 : ℚ) / 17179869184)),
      (64, ((12148001999 : ℚ) / 17179869184))],
    [(42, ((64281184437 : ℚ) / 17179869184)), (65, ((12148001999 : ℚ) / 17179869184))],
    [(2, (1 : ℚ)), (4, (1 : ℚ)), (6, ((309774050949 : ℚ) / 34359738368)),
      (7, ((5260239171 : ℚ) / 2147483648)), (10, ((5260239171 : ℚ) / 2147483648)),
      (18, (1 : ℚ)), (24, ((5260239171 : ℚ) / 4294967296)),
      (36, ((12148001999 : ℚ) / 17179869184)), (38, ((6074000999 : ℚ) / 8589934592)),
      (43, ((49 : ℚ) / 8)), (44, ((7439101575 : ℚ) / 4294967296)),
      (50, ((7439101575 : ℚ) / 4294967296)), (66, ((12148001999 : ℚ) / 17179869184))],
    [(6, ((21040956675 : ℚ) / 8589934592)), (7, ((406958066933 : ℚ) / 34359738368)),
      (19, (1 : ℚ)), (39, ((6074000999 : ℚ) / 8589934592)),
      (43, ((29756406295 : ℚ) / 17179869184)), (44, ((65 : ℚ) / 8)),
      (45, ((23524504725 : ℚ) / 8589934592)), (51, ((7439101575 : ℚ) / 4294967296)),
      (67, ((12148001999 : ℚ) / 17179869184))],
    [(7, ((33268673619 : ℚ) / 8589934592)), (20, (1 : ℚ)),
      (44, ((47049009435 : ℚ) / 17179869184)), (45, ((81 : ℚ) / 8)),
      (68, ((12148001999 : ℚ) / 17179869184))],
    [(45, ((64281184437 : ℚ) / 17179869184)), (69, ((12148001999 : ℚ) / 17179869184))],
    [(2, ((21040956675 : ℚ) / 8589934592)), (8, ((309774050949 : ℚ) / 34359738368)),
      (9, (1 : ℚ)), (10, (1 : ℚ)), (11, ((16634336805 : ℚ) / 4294967296)),
      (25, ((5260239171 : ℚ) / 4294967296)), (36, ((29756406295 : ℚ) / 17179869184)),
      (46, ((49 : ℚ) / 8)), (47, ((6074000999 : ℚ) / 8589934592)),
      (50, ((6074000999 : ℚ) / 8589934592)), (52, ((23524504725 : ℚ) / 8589934592))],
    [(3, ((21040956675 : ℚ) / 8589934592)), (8, (1 : ℚ)),
      (9, ((406958066933 : ℚ) / 34359738368)), (37, ((29756406295 : ℚ) / 17179869184)),
      (46, ((12148001999 : ℚ) / 17179869184)), (47, ((65 : ℚ) / 8)),
      (48, ((6074000999 : ℚ) / 8589934592)), (49, ((7439101575 : ℚ) / 4294967296)),
      (53, ((23524504725 : ℚ) / 8589934592))],
    [(4, ((21040956675 : ℚ) / 8589934592)), (9, (1 : ℚ)), (10, (1 : ℚ)),
      (38, ((29756406295 : ℚ) / 17179869184)), (47, ((12148001999 : ℚ) / 17179869184)),
      (48, ((81 : ℚ) / 8)), (50, ((12148001999 : ℚ) / 17179869184))],
    [(39, ((29756406295 : ℚ) / 17179869184)), (48, ((29756406295 : ℚ) / 17179869184)),
      (51, ((12148001999 : ℚ) / 17179869184))],
    [(5, ((21040956675 : ℚ) / 8589934592)), (9, ((21040956675 : ℚ) / 8589934592)),
      (40, ((29756406295 : ℚ) / 17179869184)), (47, ((29756406295 : ℚ) / 17179869184)),
      (49, ((81 : ℚ) / 8))],
    [(41, ((29756406295 : ℚ) / 17179869184)), (48, ((29756406295 : ℚ) / 17179869184)),
      (49, ((12148001999 : ℚ) / 17179869184))],
    [(42, ((29756406295 : ℚ) / 17179869184)), (49, ((47049009435 : ℚ) / 17179869184))],
    [(6, ((21040956675 : ℚ) / 8589934592)), (8, (1 : ℚ)),
      (10, ((406958066933 : ℚ) / 34359738368)), (43, ((29756406295 : ℚ) / 17179869184)),
      (46, ((12148001999 : ℚ) / 17179869184)), (48, ((6074000999 : ℚ) / 8589934592)),
      (50, ((65 : ℚ) / 8)), (51, ((7439101575 : ℚ) / 4294967296)),
      (54, ((23524504725 : ℚ) / 8589934592))],
    [(7, ((21040956675 : ℚ) / 8589934592)), (10, ((21040956675 : ℚ) / 8589934592)),
      (44, ((29756406295 : ℚ) / 17179869184)), (50, ((29756406295 : ℚ) / 17179869184)),
      (51, ((81 : ℚ) / 8))],
    [(45, ((29756406295 : ℚ) / 17179869184)), (51, ((47049009435 : ℚ) / 17179869184))],
    [(8, ((33268673619 : ℚ) / 8589934592)), (11, ((406958066933 : ℚ) / 34359738368)),
      (46, ((47049009435 : ℚ) / 17179869184)), (52, ((65 : ℚ) / 8)),
      (53, ((6074000999 : ℚ) / 8589934592)), (54, ((6074000999 : ℚ) / 8589934592)),
      (55, ((8035148051 : ℚ) / 2147483648))],
    [(9, ((33268673619 : ℚ) / 8589934592)), (11, (1 : ℚ)),
      (47, ((47049009435 : ℚ) / 17179869184)), (52, ((12148001999 : ℚ) / 17179869184)),
      (53, ((81 : ℚ) / 8))],
    [(48, ((47049009435 : ℚ) / 17179869184)), (53, ((12148001999 : ℚ) / 17179869184)),
      (54, ((12148001999 : ℚ) / 17179869184))],
    [(49, ((47049009435 : ℚ) / 17179869184)), (53, ((29756406295 : ℚ) / 17179869184))],
    [(10, ((33268673619 : ℚ) / 8589934592)), (11, (1 : ℚ)),
      (50, ((47049009435 : ℚ) / 17179869184)), (52, ((12148001999 : ℚ) / 17179869184)),
      (54, ((81 : ℚ) / 8))],
    [(51, ((47049009435 : ℚ) / 17179869184)), (54, ((29756406295 : ℚ) / 17179869184))],
    [(11, ((45453661417 : ℚ) / 8589934592)), (52, ((64281184437 : ℚ) / 17179869184)),
      (55, ((81 : ℚ) / 8))],
    [(53, ((64281184437 : ℚ) / 17179869184)), (55, ((12148001999 : ℚ) / 17179869184))],
    [(54, ((64281184437 : ℚ) / 17179869184)), (55, ((12148001999 : ℚ) / 17179869184))],
    [(55, ((81491274787 : ℚ) / 17179869184))],
    [(0, ((12148001999 : ℚ) / 17179869184)), (1, (1 : ℚ)), (3, (1 : ℚ)),
      (12, ((212590034965 : ℚ) / 34359738368)), (13, (1 : ℚ)),
      (15, ((5260239171 : ℚ) / 2147483648)), (26, ((5260239171 : ℚ) / 4294967296)),
      (37, ((6074000999 : ℚ) / 8589934592)), (56, ((33 : ℚ) / 8)),
      (57, ((6074000999 : ℚ) / 8589934592)), (60, ((7439101575 : ℚ) / 4294967296))],
    [(4, (1 : ℚ)), (12, (1 : ℚ)), (13, ((309774050949 : ℚ) / 34359738368)),
      (14, ((5260239171 : ℚ) / 2147483648)), (16, ((5260239171 : ℚ) / 2147483648)),
      (18, (1 : ℚ)), (27, ((5260239171 : ℚ) / 4294967296)),
      (38, ((6074000999 : ℚ) / 8589934592)), (56, ((12148001999 : ℚ) / 17179869184)),
      (57, ((49 : ℚ) / 8)), (58, ((7439101575 : ℚ) / 4294967296)),
      (61, ((7439101575 : ℚ) / 4294967296)), (66, ((12148001999 : ℚ) / 17179869184))],
    [(13, ((21040956675 : ℚ) / 8589934592)), (14, ((406958066933 : ℚ) / 34359738368)),
      (19, (1 : ℚ)), (39, ((6074000999 : ℚ) / 8589934592)),
      (57, ((29756406295 : ℚ) / 17179869184)), (58, ((65 : ℚ) / 8)),
      (59, ((23524504725 : ℚ) / 8589934592)), (62, ((7439101575 : ℚ) / 4294967296)),
      (67, ((12148001999 : ℚ) / 17179869184))],
    [(14, ((33268673619 : ℚ) / 8589934592)), (20, (1 : ℚ)),
      (58, ((47049009435 : ℚ) / 17179869184)), (59, ((81 : ℚ) / 8)),
      (68, ((12148001999 : ℚ) / 17179869184))],
    [(59, ((64281184437 : ℚ) / 17179869184)), (69, ((12148001999 : ℚ) / 17179869184))],
    [(5, (1 : ℚ)), (12, ((21040956675 : ℚ) / 8589934592)),
      (15, ((309774050949 : ℚ) / 34359738368)), (16, (1 : ℚ)),
      (17, ((16634336805 : ℚ) / 4294967296)), (28, ((5260239171 : ℚ) / 4294967296)),
      (40, ((6074000999 : ℚ) / 8589934592)), (56, ((29756406295 : ℚ) / 17179869184)),
      (60, ((49 : ℚ) / 8)), (61, ((6074000999 : ℚ) / 8589934592)),
      (63, ((23524504725 : ℚ) / 8589934592))],
    [(13, ((21040956675 : ℚ) / 8589934592)), (15, (1 : ℚ)),
      (16, ((406958066933 : ℚ) / 34359738368)), (41, ((6074000999 : ℚ) / 8589934592)),
      (57, ((29756406295 : ℚ) / 17179869184)), (60, ((12148001999 : ℚ) / 17179869184)),
      (61, ((65 : ℚ) / 8)), (62, ((7439101575 : ℚ) / 4294967296)),
      (64, ((23524504725 : ℚ) / 8589934592))],
    [(14, ((21040956675 : ℚ) / 8589934592)), (16, ((21040956675 : ℚ) / 8589934592)),
      (58, ((29756406295 : ℚ) / 17179869184)), (61, ((29756406295 : ℚ) / 17179869184)),
      (62, ((81 : ℚ) / 8))],
    [(59, ((29756406295 : ℚ) / 17179869184)), (62, ((47049009435 : ℚ) / 17179869184))],
    [(15, ((33268673619 : ℚ) / 8589934592)), (17, ((406958066933 : ℚ) / 34359738368)),
      (42, ((6074000999 : ℚ) / 8589934592)), (60, ((47049009435 : ℚ) / 17179869184)),
      (63, ((65 : ℚ) / 8)), (64, ((6074000999 : ℚ) / 8589934592)),
      (65, ((8035148051 : ℚ) / 2147483648))],
    [(16, ((33268673619 : ℚ) / 8589934592)), (17, (1 : ℚ)),
      (61, ((47049009435 : ℚ) / 17179869184)), (63, ((12148001999 : ℚ) / 17179869184)),
      (64, ((81 : ℚ) / 8))],
    [(62, ((47049009435 : ℚ) / 17179869184)), (64, ((29756406295 : ℚ) / 17179869184))],
    [(17, ((45453661417 : ℚ) / 8589934592)), (63, ((64281184437 : ℚ) / 17179869184)),
      (65, ((81 : ℚ) / 8))],
    [(64, ((64281184437 : ℚ) / 17179869184)), (65, ((12148001999 : ℚ) / 17179869184))],
    [(65, ((81491274787 : ℚ) / 17179869184))],
    [(0, ((12148001999 : ℚ) / 17179869184)), (1, (1 : ℚ)), (6, (1 : ℚ)), (13, (1 : ℚ)),
      (18, ((212590034965 : ℚ) / 34359738368)), (19, ((5260239171 : ℚ) / 2147483648)),
      (29, ((5260239171 : ℚ) / 4294967296)), (43, ((6074000999 : ℚ) / 8589934592)),
      (57, ((6074000999 : ℚ) / 8589934592)), (66, ((33 : ℚ) / 8)),
      (67, ((7439101575 : ℚ) / 4294967296))],
    [(7, (1 : ℚ)), (14, (1 : ℚ)), (18, ((21040956675 : ℚ) / 8589934592)),
      (19, ((309774050949 : ℚ) / 34359738368)), (20, ((16634336805 : ℚ) / 4294967296)),
      (30, ((5260239171 : ℚ) / 4294967296)), (44, ((6074000999 : ℚ) / 8589934592)),
      (58, ((6074000999 : ℚ) / 8589934592)), (66, ((29756406295 : ℚ) / 17179869184)),
      (67, ((49 : ℚ) / 8)), (68, ((23524504725 : ℚ) / 8589934592))],
    [(19, ((33268673619 : ℚ) / 8589934592)), (20, ((406958066933 : ℚ) / 34359738368)),
      (45, ((6074000999 : ℚ) / 8589934592)), (59, ((6074000999 : ℚ) / 8589934592)),
      (67, ((47049009435 : ℚ) / 17179869184)), (68, ((65 : ℚ) / 8)),
      (69, ((8035148051 : ℚ) / 2147483648))],
    [(20, ((45453661417 : ℚ) / 8589934592)), (68, ((64281184437 : ℚ) / 17179869184)),
      (69, ((81 : ℚ) / 8))],
    [(69, ((81491274787 : ℚ) / 17179869184))]
  ]

def c8BmidRowsNat (n : ℕ) : List (Fin 70 × ℚ) :=
  if h : n < 182 then c8BmidRows ⟨n, h⟩ else []

lemma c8BmidRows_eq_nat (i : Fin 182) :
    c8BmidRows i = c8BmidRowsNat i.1 := by
  unfold c8BmidRowsNat
  rw [dif_pos i.2]

def c8BmidQ (i : Fin 182) (r : Fin 70) : ℚ :=
  rowSumList (c8BmidRows i) r
lemma c8KeyIndex_ok_all :
    c8FullKeys.all (fun k => decide (occKey (c8FullFun (c8KeyIndex k)) = k)) = true := by
  decide +kernel

lemma c8KeyIndex_ok (k : ℕ) (hk : k ∈ c8FullKeys) :
    occKey (c8FullFun (c8KeyIndex k)) = k :=
  of_decide_eq_true ((List.all_eq_true.mp c8KeyIndex_ok_all) k hk)

set_option maxHeartbeats 1000000 in
lemma c8RowsNodup_all :
    (List.finRange 182).all (fun i =>
      decide ((c8BmidRows i).map Prod.fst).Nodup) = true := by
  decide +kernel

lemma c8RowsNodup (i : Fin 182) :
    ((c8BmidRows i).map Prod.fst).Nodup :=
  of_decide_eq_true ((List.all_eq_true.mp c8RowsNodup_all) i
    (List.mem_finRange i))
set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_0 :
    (c8BmidRows (0 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0) &&
        decide (p.2 = sumByKey (c8SparseKeys p.1) (0 : ℕ))) = true := by
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_1 :
    (c8BmidRows (1 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0) &&
        decide (p.2 = sumByKey (c8SparseKeys p.1) (1 : ℕ))) = true := by
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_2 :
    (c8BmidRows (2 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0) &&
        decide (p.2 = sumByKey (c8SparseKeys p.1) (2 : ℕ))) = true := by
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_3 :
    (c8BmidRows (3 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0) &&
        decide (p.2 = sumByKey (c8SparseKeys p.1) (3 : ℕ))) = true := by
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_4 :
    (c8BmidRows (4 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0) &&
        decide (p.2 = sumByKey (c8SparseKeys p.1) (4 : ℕ))) = true := by
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_5 :
    (c8BmidRows (5 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0) &&
        decide (p.2 = sumByKey (c8SparseKeys p.1) (5 : ℕ))) = true := by
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_6 :
    (c8BmidRows (6 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0) &&
        decide (p.2 = sumByKey (c8SparseKeys p.1) (6 : ℕ))) = true := by
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_7 :
    (c8BmidRows (7 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0) &&
        decide (p.2 = sumByKey (c8SparseKeys p.1) (7 : ℕ))) = true := by
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_8 :
    (c8BmidRows (8 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0) &&
        decide (p.2 = sumByKey (c8SparseKeys p.1) (8 : ℕ))) = true := by
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_9 :
    (c8BmidRows (9 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0) &&
        decide (p.2 = sumByKey (c8SparseKeys p.1) (9 : ℕ))) = true := by
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_10 :
    (c8BmidRows (10 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0) &&
        decide (p.2 = sumByKey (c8SparseKeys p.1) (10 : ℕ))) = true := by
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_11 :
    (c8BmidRows (11 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0) &&
        decide (p.2 = sumByKey (c8SparseKeys p.1) (11 : ℕ))) = true := by
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_12 :
    (c8BmidRows (12 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0) &&
        decide (p.2 = sumByKey (c8SparseKeys p.1) (12 : ℕ))) = true := by
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_13 :
    (c8BmidRows (13 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0) &&
        decide (p.2 = sumByKey (c8SparseKeys p.1) (13 : ℕ))) = true := by
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_14 :
    (c8BmidRows (14 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0) &&
        decide (p.2 = sumByKey (c8SparseKeys p.1) (14 : ℕ))) = true := by
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_15 :
    (c8BmidRows (15 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0) &&
        decide (p.2 = sumByKey (c8SparseKeys p.1) (15 : ℕ))) = true := by
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_16 :
    (c8BmidRows (16 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0) &&
        decide (p.2 = sumByKey (c8SparseKeys p.1) (16 : ℕ))) = true := by
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_17 :
    (c8BmidRows (17 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0) &&
        decide (p.2 = sumByKey (c8SparseKeys p.1) (17 : ℕ))) = true := by
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_18 :
    (c8BmidRows (18 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0) &&
        decide (p.2 = sumByKey (c8SparseKeys p.1) (18 : ℕ))) = true := by
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_19 :
    (c8BmidRows (19 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0) &&
        decide (p.2 = sumByKey (c8SparseKeys p.1) (19 : ℕ))) = true := by
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_20 :
    (c8BmidRows (20 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0) &&
        decide (p.2 = sumByKey (c8SparseKeys p.1) (20 : ℕ))) = true := by
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_21 :
    (c8BmidRows (21 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0) &&
        decide (p.2 = sumByKey (c8SparseKeys p.1) (21 : ℕ))) = true := by
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_22 :
    (c8BmidRows (22 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0) &&
        decide (p.2 = sumByKey (c8SparseKeys p.1) (22 : ℕ))) = true := by
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_23 :
    (c8BmidRows (23 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0) &&
        decide (p.2 = sumByKey (c8SparseKeys p.1) (23 : ℕ))) = true := by
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_24 :
    (c8BmidRows (24 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0) &&
        decide (p.2 = sumByKey (c8SparseKeys p.1) (24 : ℕ))) = true := by
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_25 :
    (c8BmidRows (25 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0) &&
        decide (p.2 = sumByKey (c8SparseKeys p.1) (25 : ℕ))) = true := by
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_26 :
    (c8BmidRows (26 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0) &&
        decide (p.2 = sumByKey (c8SparseKeys p.1) (26 : ℕ))) = true := by
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_27 :
    (c8BmidRows (27 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0) &&
        decide (p.2 = sumByKey (c8SparseKeys p.1) (27 : ℕ))) = true := by
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_28 :
    (c8BmidRows (28 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0) &&
        decide (p.2 = sumByKey (c8SparseKeys p.1) (28 : ℕ))) = true := by
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_29 :
    (c8BmidRows (29 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0) &&
        decide (p.2 = sumByKey (c8SparseKeys p.1) (29 : ℕ))) = true := by
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_30 :
    (c8BmidRows (30 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0) &&
        decide (p.2 = sumByKey (c8SparseKeys p.1) (30 : ℕ))) = true := by
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_31 :
    (c8BmidRows (31 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0) &&
        decide (p.2 = sumByKey (c8SparseKeys p.1) (31 : ℕ))) = true := by
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_32 :
    (c8BmidRows (32 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0) &&
        decide (p.2 = sumByKey (c8SparseKeys p.1) (32 : ℕ))) = true := by
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_33 :
    (c8BmidRows (33 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0) &&
        decide (p.2 = sumByKey (c8SparseKeys p.1) (33 : ℕ))) = true := by
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_34 :
    (c8BmidRows (34 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0) &&
        decide (p.2 = sumByKey (c8SparseKeys p.1) (34 : ℕ))) = true := by
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_35 :
    (c8BmidRows (35 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0) &&
        decide (p.2 = sumByKey (c8SparseKeys p.1) (35 : ℕ))) = true := by
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_36 :
    (c8BmidRows (36 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0) &&
        decide (p.2 = sumByKey (c8SparseKeys p.1) (36 : ℕ))) = true := by
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_37 :
    (c8BmidRows (37 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0) &&
        decide (p.2 = sumByKey (c8SparseKeys p.1) (37 : ℕ))) = true := by
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_38 :
    (c8BmidRows (38 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0) &&
        decide (p.2 = sumByKey (c8SparseKeys p.1) (38 : ℕ))) = true := by
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_39 :
    (c8BmidRows (39 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0) &&
        decide (p.2 = sumByKey (c8SparseKeys p.1) (39 : ℕ))) = true := by
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_40 :
    (c8BmidRows (40 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0) &&
        decide (p.2 = sumByKey (c8SparseKeys p.1) (40 : ℕ))) = true := by
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_41 :
    (c8BmidRows (41 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0) &&
        decide (p.2 = sumByKey (c8SparseKeys p.1) (41 : ℕ))) = true := by
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_42 :
    (c8BmidRows (42 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0) &&
        decide (p.2 = sumByKey (c8SparseKeys p.1) (42 : ℕ))) = true := by
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_43 :
    (c8BmidRows (43 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0) &&
        decide (p.2 = sumByKey (c8SparseKeys p.1) (43 : ℕ))) = true := by
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_44 :
    (c8BmidRows (44 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0) &&
        decide (p.2 = sumByKey (c8SparseKeys p.1) (44 : ℕ))) = true := by
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_45 :
    (c8BmidRows (45 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0) &&
        decide (p.2 = sumByKey (c8SparseKeys p.1) (45 : ℕ))) = true := by
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_46 :
    (c8BmidRows (46 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0) &&
        decide (p.2 = sumByKey (c8SparseKeys p.1) (46 : ℕ))) = true := by
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_47 :
    (c8BmidRows (47 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0) &&
        decide (p.2 = sumByKey (c8SparseKeys p.1) (47 : ℕ))) = true := by
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_48 :
    (c8BmidRows (48 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0) &&
        decide (p.2 = sumByKey (c8SparseKeys p.1) (48 : ℕ))) = true := by
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_49 :
    (c8BmidRows (49 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0) &&
        decide (p.2 = sumByKey (c8SparseKeys p.1) (49 : ℕ))) = true := by
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_50 :
    (c8BmidRows (50 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0) &&
        decide (p.2 = sumByKey (c8SparseKeys p.1) (50 : ℕ))) = true := by
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_51 :
    (c8BmidRows (51 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0) &&
        decide (p.2 = sumByKey (c8SparseKeys p.1) (51 : ℕ))) = true := by
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_52 :
    (c8BmidRows (52 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0) &&
        decide (p.2 = sumByKey (c8SparseKeys p.1) (52 : ℕ))) = true := by
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_53 :
    (c8BmidRows (53 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0) &&
        decide (p.2 = sumByKey (c8SparseKeys p.1) (53 : ℕ))) = true := by
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_54 :
    (c8BmidRows (54 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0) &&
        decide (p.2 = sumByKey (c8SparseKeys p.1) (54 : ℕ))) = true := by
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_55 :
    (c8BmidRows (55 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0) &&
        decide (p.2 = sumByKey (c8SparseKeys p.1) (55 : ℕ))) = true := by
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_56 :
    (c8BmidRows (56 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0) &&
        decide (p.2 = sumByKey (c8SparseKeys p.1) (56 : ℕ))) = true := by
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_57 :
    (c8BmidRows (57 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0) &&
        decide (p.2 = sumByKey (c8SparseKeys p.1) (57 : ℕ))) = true := by
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_58 :
    (c8BmidRows (58 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0) &&
        decide (p.2 = sumByKey (c8SparseKeys p.1) (58 : ℕ))) = true := by
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_59 :
    (c8BmidRows (59 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0) &&
        decide (p.2 = sumByKey (c8SparseKeys p.1) (59 : ℕ))) = true := by
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_60 :
    (c8BmidRows (60 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0) &&
        decide (p.2 = sumByKey (c8SparseKeys p.1) (60 : ℕ))) = true := by
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_61 :
    (c8BmidRows (61 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0) &&
        decide (p.2 = sumByKey (c8SparseKeys p.1) (61 : ℕ))) = true := by
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_62 :
    (c8BmidRows (62 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0) &&
        decide (p.2 = sumByKey (c8SparseKeys p.1) (62 : ℕ))) = true := by
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_63 :
    (c8BmidRows (63 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0) &&
        decide (p.2 = sumByKey (c8SparseKeys p.1) (63 : ℕ))) = true := by
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_64 :
    (c8BmidRows (64 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0) &&
        decide (p.2 = sumByKey (c8SparseKeys p.1) (64 : ℕ))) = true := by
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_65 :
    (c8BmidRows (65 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0) &&
        decide (p.2 = sumByKey (c8SparseKeys p.1) (65 : ℕ))) = true := by
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_66 :
    (c8BmidRows (66 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0) &&
        decide (p.2 = sumByKey (c8SparseKeys p.1) (66 : ℕ))) = true := by
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_67 :
    (c8BmidRows (67 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0) &&
        decide (p.2 = sumByKey (c8SparseKeys p.1) (67 : ℕ))) = true := by
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_68 :
    (c8BmidRows (68 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0) &&
        decide (p.2 = sumByKey (c8SparseKeys p.1) (68 : ℕ))) = true := by
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_69 :
    (c8BmidRows (69 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0) &&
        decide (p.2 = sumByKey (c8SparseKeys p.1) (69 : ℕ))) = true := by
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_70 :
    (c8BmidRows (70 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0) &&
        decide (p.2 = sumByKey (c8SparseKeys p.1) (70 : ℕ))) = true := by
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_71 :
    (c8BmidRows (71 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0) &&
        decide (p.2 = sumByKey (c8SparseKeys p.1) (71 : ℕ))) = true := by
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_72 :
    (c8BmidRows (72 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0) &&
        decide (p.2 = sumByKey (c8SparseKeys p.1) (72 : ℕ))) = true := by
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_73 :
    (c8BmidRows (73 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0) &&
        decide (p.2 = sumByKey (c8SparseKeys p.1) (73 : ℕ))) = true := by
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_74 :
    (c8BmidRows (74 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0) &&
        decide (p.2 = sumByKey (c8SparseKeys p.1) (74 : ℕ))) = true := by
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_75 :
    (c8BmidRows (75 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0) &&
        decide (p.2 = sumByKey (c8SparseKeys p.1) (75 : ℕ))) = true := by
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_76 :
    (c8BmidRows (76 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0) &&
        decide (p.2 = sumByKey (c8SparseKeys p.1) (76 : ℕ))) = true := by
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_77 :
    (c8BmidRows (77 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0) &&
        decide (p.2 = sumByKey (c8SparseKeys p.1) (77 : ℕ))) = true := by
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_78 :
    (c8BmidRows (78 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0) &&
        decide (p.2 = sumByKey (c8SparseKeys p.1) (78 : ℕ))) = true := by
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_79 :
    (c8BmidRows (79 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0) &&
        decide (p.2 = sumByKey (c8SparseKeys p.1) (79 : ℕ))) = true := by
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_80 :
    (c8BmidRows (80 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0) &&
        decide (p.2 = sumByKey (c8SparseKeys p.1) (80 : ℕ))) = true := by
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_81 :
    (c8BmidRows (81 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0) &&
        decide (p.2 = sumByKey (c8SparseKeys p.1) (81 : ℕ))) = true := by
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_82 :
    (c8BmidRows (82 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0) &&
        decide (p.2 = sumByKey (c8SparseKeys p.1) (82 : ℕ))) = true := by
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_83 :
    (c8BmidRows (83 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0) &&
        decide (p.2 = sumByKey (c8SparseKeys p.1) (83 : ℕ))) = true := by
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_84 :
    (c8BmidRows (84 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0) &&
        decide (p.2 = sumByKey (c8SparseKeys p.1) (84 : ℕ))) = true := by
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_85 :
    (c8BmidRows (85 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0) &&
        decide (p.2 = sumByKey (c8SparseKeys p.1) (85 : ℕ))) = true := by
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_86 :
    (c8BmidRows (86 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0) &&
        decide (p.2 = sumByKey (c8SparseKeys p.1) (86 : ℕ))) = true := by
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_87 :
    (c8BmidRows (87 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0) &&
        decide (p.2 = sumByKey (c8SparseKeys p.1) (87 : ℕ))) = true := by
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_88 :
    (c8BmidRows (88 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0) &&
        decide (p.2 = sumByKey (c8SparseKeys p.1) (88 : ℕ))) = true := by
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_89 :
    (c8BmidRows (89 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0) &&
        decide (p.2 = sumByKey (c8SparseKeys p.1) (89 : ℕ))) = true := by
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_90 :
    (c8BmidRows (90 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0) &&
        decide (p.2 = sumByKey (c8SparseKeys p.1) (90 : ℕ))) = true := by
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_91 :
    (c8BmidRows (91 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0) &&
        decide (p.2 = sumByKey (c8SparseKeys p.1) (91 : ℕ))) = true := by
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_92 :
    (c8BmidRows (92 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0) &&
        decide (p.2 = sumByKey (c8SparseKeys p.1) (92 : ℕ))) = true := by
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_93 :
    (c8BmidRows (93 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0) &&
        decide (p.2 = sumByKey (c8SparseKeys p.1) (93 : ℕ))) = true := by
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_94 :
    (c8BmidRows (94 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0) &&
        decide (p.2 = sumByKey (c8SparseKeys p.1) (94 : ℕ))) = true := by
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_95 :
    (c8BmidRows (95 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0) &&
        decide (p.2 = sumByKey (c8SparseKeys p.1) (95 : ℕ))) = true := by
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_96 :
    (c8BmidRows (96 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0) &&
        decide (p.2 = sumByKey (c8SparseKeys p.1) (96 : ℕ))) = true := by
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_97 :
    (c8BmidRows (97 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0) &&
        decide (p.2 = sumByKey (c8SparseKeys p.1) (97 : ℕ))) = true := by
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_98 :
    (c8BmidRows (98 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0) &&
        decide (p.2 = sumByKey (c8SparseKeys p.1) (98 : ℕ))) = true := by
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_99 :
    (c8BmidRows (99 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0) &&
        decide (p.2 = sumByKey (c8SparseKeys p.1) (99 : ℕ))) = true := by
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_100 :
    (c8BmidRows (100 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0) &&
        decide (p.2 = sumByKey (c8SparseKeys p.1) (100 : ℕ))) = true := by
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_101 :
    (c8BmidRows (101 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0) &&
        decide (p.2 = sumByKey (c8SparseKeys p.1) (101 : ℕ))) = true := by
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_102 :
    (c8BmidRows (102 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0) &&
        decide (p.2 = sumByKey (c8SparseKeys p.1) (102 : ℕ))) = true := by
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_103 :
    (c8BmidRows (103 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0) &&
        decide (p.2 = sumByKey (c8SparseKeys p.1) (103 : ℕ))) = true := by
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_104 :
    (c8BmidRows (104 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0) &&
        decide (p.2 = sumByKey (c8SparseKeys p.1) (104 : ℕ))) = true := by
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_105 :
    (c8BmidRows (105 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0) &&
        decide (p.2 = sumByKey (c8SparseKeys p.1) (105 : ℕ))) = true := by
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_106 :
    (c8BmidRows (106 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0) &&
        decide (p.2 = sumByKey (c8SparseKeys p.1) (106 : ℕ))) = true := by
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_107 :
    (c8BmidRows (107 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0) &&
        decide (p.2 = sumByKey (c8SparseKeys p.1) (107 : ℕ))) = true := by
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_108 :
    (c8BmidRows (108 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0) &&
        decide (p.2 = sumByKey (c8SparseKeys p.1) (108 : ℕ))) = true := by
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_109 :
    (c8BmidRows (109 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0) &&
        decide (p.2 = sumByKey (c8SparseKeys p.1) (109 : ℕ))) = true := by
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_110 :
    (c8BmidRows (110 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0) &&
        decide (p.2 = sumByKey (c8SparseKeys p.1) (110 : ℕ))) = true := by
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_111 :
    (c8BmidRows (111 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0) &&
        decide (p.2 = sumByKey (c8SparseKeys p.1) (111 : ℕ))) = true := by
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_112 :
    (c8BmidRows (112 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0) &&
        decide (p.2 = sumByKey (c8SparseKeys p.1) (112 : ℕ))) = true := by
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_113 :
    (c8BmidRows (113 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0) &&
        decide (p.2 = sumByKey (c8SparseKeys p.1) (113 : ℕ))) = true := by
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_114 :
    (c8BmidRows (114 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0) &&
        decide (p.2 = sumByKey (c8SparseKeys p.1) (114 : ℕ))) = true := by
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_115 :
    (c8BmidRows (115 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0) &&
        decide (p.2 = sumByKey (c8SparseKeys p.1) (115 : ℕ))) = true := by
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_116 :
    (c8BmidRows (116 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0) &&
        decide (p.2 = sumByKey (c8SparseKeys p.1) (116 : ℕ))) = true := by
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_117 :
    (c8BmidRows (117 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0) &&
        decide (p.2 = sumByKey (c8SparseKeys p.1) (117 : ℕ))) = true := by
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_118 :
    (c8BmidRows (118 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0) &&
        decide (p.2 = sumByKey (c8SparseKeys p.1) (118 : ℕ))) = true := by
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_119 :
    (c8BmidRows (119 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0) &&
        decide (p.2 = sumByKey (c8SparseKeys p.1) (119 : ℕ))) = true := by
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_120 :
    (c8BmidRows (120 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0) &&
        decide (p.2 = sumByKey (c8SparseKeys p.1) (120 : ℕ))) = true := by
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_121 :
    (c8BmidRows (121 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0) &&
        decide (p.2 = sumByKey (c8SparseKeys p.1) (121 : ℕ))) = true := by
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_122 :
    (c8BmidRows (122 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0) &&
        decide (p.2 = sumByKey (c8SparseKeys p.1) (122 : ℕ))) = true := by
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_123 :
    (c8BmidRows (123 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0) &&
        decide (p.2 = sumByKey (c8SparseKeys p.1) (123 : ℕ))) = true := by
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_124 :
    (c8BmidRows (124 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0) &&
        decide (p.2 = sumByKey (c8SparseKeys p.1) (124 : ℕ))) = true := by
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_125 :
    (c8BmidRows (125 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0) &&
        decide (p.2 = sumByKey (c8SparseKeys p.1) (125 : ℕ))) = true := by
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_126 :
    (c8BmidRows (126 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0) &&
        decide (p.2 = sumByKey (c8SparseKeys p.1) (126 : ℕ))) = true := by
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_127 :
    (c8BmidRows (127 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0) &&
        decide (p.2 = sumByKey (c8SparseKeys p.1) (127 : ℕ))) = true := by
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_128 :
    (c8BmidRows (128 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0) &&
        decide (p.2 = sumByKey (c8SparseKeys p.1) (128 : ℕ))) = true := by
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_129 :
    (c8BmidRows (129 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0) &&
        decide (p.2 = sumByKey (c8SparseKeys p.1) (129 : ℕ))) = true := by
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_130 :
    (c8BmidRows (130 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0) &&
        decide (p.2 = sumByKey (c8SparseKeys p.1) (130 : ℕ))) = true := by
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_131 :
    (c8BmidRows (131 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0) &&
        decide (p.2 = sumByKey (c8SparseKeys p.1) (131 : ℕ))) = true := by
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_132 :
    (c8BmidRows (132 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0) &&
        decide (p.2 = sumByKey (c8SparseKeys p.1) (132 : ℕ))) = true := by
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_133 :
    (c8BmidRows (133 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0) &&
        decide (p.2 = sumByKey (c8SparseKeys p.1) (133 : ℕ))) = true := by
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_134 :
    (c8BmidRows (134 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0) &&
        decide (p.2 = sumByKey (c8SparseKeys p.1) (134 : ℕ))) = true := by
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_135 :
    (c8BmidRows (135 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0) &&
        decide (p.2 = sumByKey (c8SparseKeys p.1) (135 : ℕ))) = true := by
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_136 :
    (c8BmidRows (136 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0) &&
        decide (p.2 = sumByKey (c8SparseKeys p.1) (136 : ℕ))) = true := by
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_137 :
    (c8BmidRows (137 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0) &&
        decide (p.2 = sumByKey (c8SparseKeys p.1) (137 : ℕ))) = true := by
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_138 :
    (c8BmidRows (138 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0) &&
        decide (p.2 = sumByKey (c8SparseKeys p.1) (138 : ℕ))) = true := by
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_139 :
    (c8BmidRows (139 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0) &&
        decide (p.2 = sumByKey (c8SparseKeys p.1) (139 : ℕ))) = true := by
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_140 :
    (c8BmidRows (140 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0) &&
        decide (p.2 = sumByKey (c8SparseKeys p.1) (140 : ℕ))) = true := by
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_141 :
    (c8BmidRows (141 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0) &&
        decide (p.2 = sumByKey (c8SparseKeys p.1) (141 : ℕ))) = true := by
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_142 :
    (c8BmidRows (142 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0) &&
        decide (p.2 = sumByKey (c8SparseKeys p.1) (142 : ℕ))) = true := by
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_143 :
    (c8BmidRows (143 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0) &&
        decide (p.2 = sumByKey (c8SparseKeys p.1) (143 : ℕ))) = true := by
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_144 :
    (c8BmidRows (144 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0) &&
        decide (p.2 = sumByKey (c8SparseKeys p.1) (144 : ℕ))) = true := by
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_145 :
    (c8BmidRows (145 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0) &&
        decide (p.2 = sumByKey (c8SparseKeys p.1) (145 : ℕ))) = true := by
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_146 :
    (c8BmidRows (146 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0) &&
        decide (p.2 = sumByKey (c8SparseKeys p.1) (146 : ℕ))) = true := by
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_147 :
    (c8BmidRows (147 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0) &&
        decide (p.2 = sumByKey (c8SparseKeys p.1) (147 : ℕ))) = true := by
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_148 :
    (c8BmidRows (148 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0) &&
        decide (p.2 = sumByKey (c8SparseKeys p.1) (148 : ℕ))) = true := by
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_149 :
    (c8BmidRows (149 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0) &&
        decide (p.2 = sumByKey (c8SparseKeys p.1) (149 : ℕ))) = true := by
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_150 :
    (c8BmidRows (150 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0) &&
        decide (p.2 = sumByKey (c8SparseKeys p.1) (150 : ℕ))) = true := by
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_151 :
    (c8BmidRows (151 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0) &&
        decide (p.2 = sumByKey (c8SparseKeys p.1) (151 : ℕ))) = true := by
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_152 :
    (c8BmidRows (152 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0) &&
        decide (p.2 = sumByKey (c8SparseKeys p.1) (152 : ℕ))) = true := by
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_153 :
    (c8BmidRows (153 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0) &&
        decide (p.2 = sumByKey (c8SparseKeys p.1) (153 : ℕ))) = true := by
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_154 :
    (c8BmidRows (154 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0) &&
        decide (p.2 = sumByKey (c8SparseKeys p.1) (154 : ℕ))) = true := by
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_155 :
    (c8BmidRows (155 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0) &&
        decide (p.2 = sumByKey (c8SparseKeys p.1) (155 : ℕ))) = true := by
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_156 :
    (c8BmidRows (156 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0) &&
        decide (p.2 = sumByKey (c8SparseKeys p.1) (156 : ℕ))) = true := by
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_157 :
    (c8BmidRows (157 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0) &&
        decide (p.2 = sumByKey (c8SparseKeys p.1) (157 : ℕ))) = true := by
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_158 :
    (c8BmidRows (158 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0) &&
        decide (p.2 = sumByKey (c8SparseKeys p.1) (158 : ℕ))) = true := by
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_159 :
    (c8BmidRows (159 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0) &&
        decide (p.2 = sumByKey (c8SparseKeys p.1) (159 : ℕ))) = true := by
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_160 :
    (c8BmidRows (160 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0) &&
        decide (p.2 = sumByKey (c8SparseKeys p.1) (160 : ℕ))) = true := by
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_161 :
    (c8BmidRows (161 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0) &&
        decide (p.2 = sumByKey (c8SparseKeys p.1) (161 : ℕ))) = true := by
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_162 :
    (c8BmidRows (162 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0) &&
        decide (p.2 = sumByKey (c8SparseKeys p.1) (162 : ℕ))) = true := by
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_163 :
    (c8BmidRows (163 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0) &&
        decide (p.2 = sumByKey (c8SparseKeys p.1) (163 : ℕ))) = true := by
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_164 :
    (c8BmidRows (164 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0) &&
        decide (p.2 = sumByKey (c8SparseKeys p.1) (164 : ℕ))) = true := by
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_165 :
    (c8BmidRows (165 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0) &&
        decide (p.2 = sumByKey (c8SparseKeys p.1) (165 : ℕ))) = true := by
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_166 :
    (c8BmidRows (166 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0) &&
        decide (p.2 = sumByKey (c8SparseKeys p.1) (166 : ℕ))) = true := by
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_167 :
    (c8BmidRows (167 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0) &&
        decide (p.2 = sumByKey (c8SparseKeys p.1) (167 : ℕ))) = true := by
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_168 :
    (c8BmidRows (168 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0) &&
        decide (p.2 = sumByKey (c8SparseKeys p.1) (168 : ℕ))) = true := by
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_169 :
    (c8BmidRows (169 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0) &&
        decide (p.2 = sumByKey (c8SparseKeys p.1) (169 : ℕ))) = true := by
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_170 :
    (c8BmidRows (170 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0) &&
        decide (p.2 = sumByKey (c8SparseKeys p.1) (170 : ℕ))) = true := by
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_171 :
    (c8BmidRows (171 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0) &&
        decide (p.2 = sumByKey (c8SparseKeys p.1) (171 : ℕ))) = true := by
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_172 :
    (c8BmidRows (172 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0) &&
        decide (p.2 = sumByKey (c8SparseKeys p.1) (172 : ℕ))) = true := by
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_173 :
    (c8BmidRows (173 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0) &&
        decide (p.2 = sumByKey (c8SparseKeys p.1) (173 : ℕ))) = true := by
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_174 :
    (c8BmidRows (174 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0) &&
        decide (p.2 = sumByKey (c8SparseKeys p.1) (174 : ℕ))) = true := by
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_175 :
    (c8BmidRows (175 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0) &&
        decide (p.2 = sumByKey (c8SparseKeys p.1) (175 : ℕ))) = true := by
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_176 :
    (c8BmidRows (176 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0) &&
        decide (p.2 = sumByKey (c8SparseKeys p.1) (176 : ℕ))) = true := by
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_177 :
    (c8BmidRows (177 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0) &&
        decide (p.2 = sumByKey (c8SparseKeys p.1) (177 : ℕ))) = true := by
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_178 :
    (c8BmidRows (178 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0) &&
        decide (p.2 = sumByKey (c8SparseKeys p.1) (178 : ℕ))) = true := by
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_179 :
    (c8BmidRows (179 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0) &&
        decide (p.2 = sumByKey (c8SparseKeys p.1) (179 : ℕ))) = true := by
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_180 :
    (c8BmidRows (180 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0) &&
        decide (p.2 = sumByKey (c8SparseKeys p.1) (180 : ℕ))) = true := by
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma c8RowCheckAll_181 :
    (c8BmidRows (181 : Fin 182)).all (fun p =>
      decide (p.2 ≠ 0) &&
        decide (p.2 = sumByKey (c8SparseKeys p.1) (181 : ℕ))) = true := by
  decide +kernel
lemma c8RowCheckAll (i : Fin 182) :
    (c8BmidRows i).all (fun p =>
      decide (p.2 ≠ 0) &&
        decide (p.2 = sumByKey (c8SparseKeys p.1) i.1)) = true := by
  fin_cases i
  · exact c8RowCheckAll_0
  · exact c8RowCheckAll_1
  · exact c8RowCheckAll_2
  · exact c8RowCheckAll_3
  · exact c8RowCheckAll_4
  · exact c8RowCheckAll_5
  · exact c8RowCheckAll_6
  · exact c8RowCheckAll_7
  · exact c8RowCheckAll_8
  · exact c8RowCheckAll_9
  · exact c8RowCheckAll_10
  · exact c8RowCheckAll_11
  · exact c8RowCheckAll_12
  · exact c8RowCheckAll_13
  · exact c8RowCheckAll_14
  · exact c8RowCheckAll_15
  · exact c8RowCheckAll_16
  · exact c8RowCheckAll_17
  · exact c8RowCheckAll_18
  · exact c8RowCheckAll_19
  · exact c8RowCheckAll_20
  · exact c8RowCheckAll_21
  · exact c8RowCheckAll_22
  · exact c8RowCheckAll_23
  · exact c8RowCheckAll_24
  · exact c8RowCheckAll_25
  · exact c8RowCheckAll_26
  · exact c8RowCheckAll_27
  · exact c8RowCheckAll_28
  · exact c8RowCheckAll_29
  · exact c8RowCheckAll_30
  · exact c8RowCheckAll_31
  · exact c8RowCheckAll_32
  · exact c8RowCheckAll_33
  · exact c8RowCheckAll_34
  · exact c8RowCheckAll_35
  · exact c8RowCheckAll_36
  · exact c8RowCheckAll_37
  · exact c8RowCheckAll_38
  · exact c8RowCheckAll_39
  · exact c8RowCheckAll_40
  · exact c8RowCheckAll_41
  · exact c8RowCheckAll_42
  · exact c8RowCheckAll_43
  · exact c8RowCheckAll_44
  · exact c8RowCheckAll_45
  · exact c8RowCheckAll_46
  · exact c8RowCheckAll_47
  · exact c8RowCheckAll_48
  · exact c8RowCheckAll_49
  · exact c8RowCheckAll_50
  · exact c8RowCheckAll_51
  · exact c8RowCheckAll_52
  · exact c8RowCheckAll_53
  · exact c8RowCheckAll_54
  · exact c8RowCheckAll_55
  · exact c8RowCheckAll_56
  · exact c8RowCheckAll_57
  · exact c8RowCheckAll_58
  · exact c8RowCheckAll_59
  · exact c8RowCheckAll_60
  · exact c8RowCheckAll_61
  · exact c8RowCheckAll_62
  · exact c8RowCheckAll_63
  · exact c8RowCheckAll_64
  · exact c8RowCheckAll_65
  · exact c8RowCheckAll_66
  · exact c8RowCheckAll_67
  · exact c8RowCheckAll_68
  · exact c8RowCheckAll_69
  · exact c8RowCheckAll_70
  · exact c8RowCheckAll_71
  · exact c8RowCheckAll_72
  · exact c8RowCheckAll_73
  · exact c8RowCheckAll_74
  · exact c8RowCheckAll_75
  · exact c8RowCheckAll_76
  · exact c8RowCheckAll_77
  · exact c8RowCheckAll_78
  · exact c8RowCheckAll_79
  · exact c8RowCheckAll_80
  · exact c8RowCheckAll_81
  · exact c8RowCheckAll_82
  · exact c8RowCheckAll_83
  · exact c8RowCheckAll_84
  · exact c8RowCheckAll_85
  · exact c8RowCheckAll_86
  · exact c8RowCheckAll_87
  · exact c8RowCheckAll_88
  · exact c8RowCheckAll_89
  · exact c8RowCheckAll_90
  · exact c8RowCheckAll_91
  · exact c8RowCheckAll_92
  · exact c8RowCheckAll_93
  · exact c8RowCheckAll_94
  · exact c8RowCheckAll_95
  · exact c8RowCheckAll_96
  · exact c8RowCheckAll_97
  · exact c8RowCheckAll_98
  · exact c8RowCheckAll_99
  · exact c8RowCheckAll_100
  · exact c8RowCheckAll_101
  · exact c8RowCheckAll_102
  · exact c8RowCheckAll_103
  · exact c8RowCheckAll_104
  · exact c8RowCheckAll_105
  · exact c8RowCheckAll_106
  · exact c8RowCheckAll_107
  · exact c8RowCheckAll_108
  · exact c8RowCheckAll_109
  · exact c8RowCheckAll_110
  · exact c8RowCheckAll_111
  · exact c8RowCheckAll_112
  · exact c8RowCheckAll_113
  · exact c8RowCheckAll_114
  · exact c8RowCheckAll_115
  · exact c8RowCheckAll_116
  · exact c8RowCheckAll_117
  · exact c8RowCheckAll_118
  · exact c8RowCheckAll_119
  · exact c8RowCheckAll_120
  · exact c8RowCheckAll_121
  · exact c8RowCheckAll_122
  · exact c8RowCheckAll_123
  · exact c8RowCheckAll_124
  · exact c8RowCheckAll_125
  · exact c8RowCheckAll_126
  · exact c8RowCheckAll_127
  · exact c8RowCheckAll_128
  · exact c8RowCheckAll_129
  · exact c8RowCheckAll_130
  · exact c8RowCheckAll_131
  · exact c8RowCheckAll_132
  · exact c8RowCheckAll_133
  · exact c8RowCheckAll_134
  · exact c8RowCheckAll_135
  · exact c8RowCheckAll_136
  · exact c8RowCheckAll_137
  · exact c8RowCheckAll_138
  · exact c8RowCheckAll_139
  · exact c8RowCheckAll_140
  · exact c8RowCheckAll_141
  · exact c8RowCheckAll_142
  · exact c8RowCheckAll_143
  · exact c8RowCheckAll_144
  · exact c8RowCheckAll_145
  · exact c8RowCheckAll_146
  · exact c8RowCheckAll_147
  · exact c8RowCheckAll_148
  · exact c8RowCheckAll_149
  · exact c8RowCheckAll_150
  · exact c8RowCheckAll_151
  · exact c8RowCheckAll_152
  · exact c8RowCheckAll_153
  · exact c8RowCheckAll_154
  · exact c8RowCheckAll_155
  · exact c8RowCheckAll_156
  · exact c8RowCheckAll_157
  · exact c8RowCheckAll_158
  · exact c8RowCheckAll_159
  · exact c8RowCheckAll_160
  · exact c8RowCheckAll_161
  · exact c8RowCheckAll_162
  · exact c8RowCheckAll_163
  · exact c8RowCheckAll_164
  · exact c8RowCheckAll_165
  · exact c8RowCheckAll_166
  · exact c8RowCheckAll_167
  · exact c8RowCheckAll_168
  · exact c8RowCheckAll_169
  · exact c8RowCheckAll_170
  · exact c8RowCheckAll_171
  · exact c8RowCheckAll_172
  · exact c8RowCheckAll_173
  · exact c8RowCheckAll_174
  · exact c8RowCheckAll_175
  · exact c8RowCheckAll_176
  · exact c8RowCheckAll_177
  · exact c8RowCheckAll_178
  · exact c8RowCheckAll_179
  · exact c8RowCheckAll_180
  · exact c8RowCheckAll_181

def c8RowEntryOK (i : Fin 182) (p : Fin 70 × ℚ) : Prop :=
  p.2 ≠ 0 ∧ p.2 = sumByKey (c8SparseKeys p.1) i.1

lemma c8RowEntryOK_of_mem (i : Fin 182) (p : Fin 70 × ℚ)
    (hmem : p ∈ c8BmidRows i) : c8RowEntryOK i p := by
  have hall := (List.all_eq_true.mp (c8RowCheckAll i)) p hmem
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hall
  exact hall
set_option maxHeartbeats 1000000 in
lemma c8ColCheckAll_0 :
    (c8SparseKeys (0 : Fin 70)).all (fun item =>
      decide (item.2 = 0 ∨ rowSumList (c8BmidRowsNat item.1)
        (0 : Fin 70) = item.2)) = true := by
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma c8ColCheckAll_1 :
    (c8SparseKeys (1 : Fin 70)).all (fun item =>
      decide (item.2 = 0 ∨ rowSumList (c8BmidRowsNat item.1)
        (1 : Fin 70) = item.2)) = true := by
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma c8ColCheckAll_2 :
    (c8SparseKeys (2 : Fin 70)).all (fun item =>
      decide (item.2 = 0 ∨ rowSumList (c8BmidRowsNat item.1)
        (2 : Fin 70) = item.2)) = true := by
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma c8ColCheckAll_3 :
    (c8SparseKeys (3 : Fin 70)).all (fun item =>
      decide (item.2 = 0 ∨ rowSumList (c8BmidRowsNat item.1)
        (3 : Fin 70) = item.2)) = true := by
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma c8ColCheckAll_4 :
    (c8SparseKeys (4 : Fin 70)).all (fun item =>
      decide (item.2 = 0 ∨ rowSumList (c8BmidRowsNat item.1)
        (4 : Fin 70) = item.2)) = true := by
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma c8ColCheckAll_5 :
    (c8SparseKeys (5 : Fin 70)).all (fun item =>
      decide (item.2 = 0 ∨ rowSumList (c8BmidRowsNat item.1)
        (5 : Fin 70) = item.2)) = true := by
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma c8ColCheckAll_6 :
    (c8SparseKeys (6 : Fin 70)).all (fun item =>
      decide (item.2 = 0 ∨ rowSumList (c8BmidRowsNat item.1)
        (6 : Fin 70) = item.2)) = true := by
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma c8ColCheckAll_7 :
    (c8SparseKeys (7 : Fin 70)).all (fun item =>
      decide (item.2 = 0 ∨ rowSumList (c8BmidRowsNat item.1)
        (7 : Fin 70) = item.2)) = true := by
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma c8ColCheckAll_8 :
    (c8SparseKeys (8 : Fin 70)).all (fun item =>
      decide (item.2 = 0 ∨ rowSumList (c8BmidRowsNat item.1)
        (8 : Fin 70) = item.2)) = true := by
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma c8ColCheckAll_9 :
    (c8SparseKeys (9 : Fin 70)).all (fun item =>
      decide (item.2 = 0 ∨ rowSumList (c8BmidRowsNat item.1)
        (9 : Fin 70) = item.2)) = true := by
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma c8ColCheckAll_10 :
    (c8SparseKeys (10 : Fin 70)).all (fun item =>
      decide (item.2 = 0 ∨ rowSumList (c8BmidRowsNat item.1)
        (10 : Fin 70) = item.2)) = true := by
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma c8ColCheckAll_11 :
    (c8SparseKeys (11 : Fin 70)).all (fun item =>
      decide (item.2 = 0 ∨ rowSumList (c8BmidRowsNat item.1)
        (11 : Fin 70) = item.2)) = true := by
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma c8ColCheckAll_12 :
    (c8SparseKeys (12 : Fin 70)).all (fun item =>
      decide (item.2 = 0 ∨ rowSumList (c8BmidRowsNat item.1)
        (12 : Fin 70) = item.2)) = true := by
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma c8ColCheckAll_13 :
    (c8SparseKeys (13 : Fin 70)).all (fun item =>
      decide (item.2 = 0 ∨ rowSumList (c8BmidRowsNat item.1)
        (13 : Fin 70) = item.2)) = true := by
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma c8ColCheckAll_14 :
    (c8SparseKeys (14 : Fin 70)).all (fun item =>
      decide (item.2 = 0 ∨ rowSumList (c8BmidRowsNat item.1)
        (14 : Fin 70) = item.2)) = true := by
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma c8ColCheckAll_15 :
    (c8SparseKeys (15 : Fin 70)).all (fun item =>
      decide (item.2 = 0 ∨ rowSumList (c8BmidRowsNat item.1)
        (15 : Fin 70) = item.2)) = true := by
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma c8ColCheckAll_16 :
    (c8SparseKeys (16 : Fin 70)).all (fun item =>
      decide (item.2 = 0 ∨ rowSumList (c8BmidRowsNat item.1)
        (16 : Fin 70) = item.2)) = true := by
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma c8ColCheckAll_17 :
    (c8SparseKeys (17 : Fin 70)).all (fun item =>
      decide (item.2 = 0 ∨ rowSumList (c8BmidRowsNat item.1)
        (17 : Fin 70) = item.2)) = true := by
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma c8ColCheckAll_18 :
    (c8SparseKeys (18 : Fin 70)).all (fun item =>
      decide (item.2 = 0 ∨ rowSumList (c8BmidRowsNat item.1)
        (18 : Fin 70) = item.2)) = true := by
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma c8ColCheckAll_19 :
    (c8SparseKeys (19 : Fin 70)).all (fun item =>
      decide (item.2 = 0 ∨ rowSumList (c8BmidRowsNat item.1)
        (19 : Fin 70) = item.2)) = true := by
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma c8ColCheckAll_20 :
    (c8SparseKeys (20 : Fin 70)).all (fun item =>
      decide (item.2 = 0 ∨ rowSumList (c8BmidRowsNat item.1)
        (20 : Fin 70) = item.2)) = true := by
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma c8ColCheckAll_21 :
    (c8SparseKeys (21 : Fin 70)).all (fun item =>
      decide (item.2 = 0 ∨ rowSumList (c8BmidRowsNat item.1)
        (21 : Fin 70) = item.2)) = true := by
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma c8ColCheckAll_22 :
    (c8SparseKeys (22 : Fin 70)).all (fun item =>
      decide (item.2 = 0 ∨ rowSumList (c8BmidRowsNat item.1)
        (22 : Fin 70) = item.2)) = true := by
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma c8ColCheckAll_23 :
    (c8SparseKeys (23 : Fin 70)).all (fun item =>
      decide (item.2 = 0 ∨ rowSumList (c8BmidRowsNat item.1)
        (23 : Fin 70) = item.2)) = true := by
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma c8ColCheckAll_24 :
    (c8SparseKeys (24 : Fin 70)).all (fun item =>
      decide (item.2 = 0 ∨ rowSumList (c8BmidRowsNat item.1)
        (24 : Fin 70) = item.2)) = true := by
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma c8ColCheckAll_25 :
    (c8SparseKeys (25 : Fin 70)).all (fun item =>
      decide (item.2 = 0 ∨ rowSumList (c8BmidRowsNat item.1)
        (25 : Fin 70) = item.2)) = true := by
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma c8ColCheckAll_26 :
    (c8SparseKeys (26 : Fin 70)).all (fun item =>
      decide (item.2 = 0 ∨ rowSumList (c8BmidRowsNat item.1)
        (26 : Fin 70) = item.2)) = true := by
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma c8ColCheckAll_27 :
    (c8SparseKeys (27 : Fin 70)).all (fun item =>
      decide (item.2 = 0 ∨ rowSumList (c8BmidRowsNat item.1)
        (27 : Fin 70) = item.2)) = true := by
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma c8ColCheckAll_28 :
    (c8SparseKeys (28 : Fin 70)).all (fun item =>
      decide (item.2 = 0 ∨ rowSumList (c8BmidRowsNat item.1)
        (28 : Fin 70) = item.2)) = true := by
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma c8ColCheckAll_29 :
    (c8SparseKeys (29 : Fin 70)).all (fun item =>
      decide (item.2 = 0 ∨ rowSumList (c8BmidRowsNat item.1)
        (29 : Fin 70) = item.2)) = true := by
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma c8ColCheckAll_30 :
    (c8SparseKeys (30 : Fin 70)).all (fun item =>
      decide (item.2 = 0 ∨ rowSumList (c8BmidRowsNat item.1)
        (30 : Fin 70) = item.2)) = true := by
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma c8ColCheckAll_31 :
    (c8SparseKeys (31 : Fin 70)).all (fun item =>
      decide (item.2 = 0 ∨ rowSumList (c8BmidRowsNat item.1)
        (31 : Fin 70) = item.2)) = true := by
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma c8ColCheckAll_32 :
    (c8SparseKeys (32 : Fin 70)).all (fun item =>
      decide (item.2 = 0 ∨ rowSumList (c8BmidRowsNat item.1)
        (32 : Fin 70) = item.2)) = true := by
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma c8ColCheckAll_33 :
    (c8SparseKeys (33 : Fin 70)).all (fun item =>
      decide (item.2 = 0 ∨ rowSumList (c8BmidRowsNat item.1)
        (33 : Fin 70) = item.2)) = true := by
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma c8ColCheckAll_34 :
    (c8SparseKeys (34 : Fin 70)).all (fun item =>
      decide (item.2 = 0 ∨ rowSumList (c8BmidRowsNat item.1)
        (34 : Fin 70) = item.2)) = true := by
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma c8ColCheckAll_35 :
    (c8SparseKeys (35 : Fin 70)).all (fun item =>
      decide (item.2 = 0 ∨ rowSumList (c8BmidRowsNat item.1)
        (35 : Fin 70) = item.2)) = true := by
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma c8ColCheckAll_36 :
    (c8SparseKeys (36 : Fin 70)).all (fun item =>
      decide (item.2 = 0 ∨ rowSumList (c8BmidRowsNat item.1)
        (36 : Fin 70) = item.2)) = true := by
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma c8ColCheckAll_37 :
    (c8SparseKeys (37 : Fin 70)).all (fun item =>
      decide (item.2 = 0 ∨ rowSumList (c8BmidRowsNat item.1)
        (37 : Fin 70) = item.2)) = true := by
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma c8ColCheckAll_38 :
    (c8SparseKeys (38 : Fin 70)).all (fun item =>
      decide (item.2 = 0 ∨ rowSumList (c8BmidRowsNat item.1)
        (38 : Fin 70) = item.2)) = true := by
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma c8ColCheckAll_39 :
    (c8SparseKeys (39 : Fin 70)).all (fun item =>
      decide (item.2 = 0 ∨ rowSumList (c8BmidRowsNat item.1)
        (39 : Fin 70) = item.2)) = true := by
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma c8ColCheckAll_40 :
    (c8SparseKeys (40 : Fin 70)).all (fun item =>
      decide (item.2 = 0 ∨ rowSumList (c8BmidRowsNat item.1)
        (40 : Fin 70) = item.2)) = true := by
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma c8ColCheckAll_41 :
    (c8SparseKeys (41 : Fin 70)).all (fun item =>
      decide (item.2 = 0 ∨ rowSumList (c8BmidRowsNat item.1)
        (41 : Fin 70) = item.2)) = true := by
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma c8ColCheckAll_42 :
    (c8SparseKeys (42 : Fin 70)).all (fun item =>
      decide (item.2 = 0 ∨ rowSumList (c8BmidRowsNat item.1)
        (42 : Fin 70) = item.2)) = true := by
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma c8ColCheckAll_43 :
    (c8SparseKeys (43 : Fin 70)).all (fun item =>
      decide (item.2 = 0 ∨ rowSumList (c8BmidRowsNat item.1)
        (43 : Fin 70) = item.2)) = true := by
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma c8ColCheckAll_44 :
    (c8SparseKeys (44 : Fin 70)).all (fun item =>
      decide (item.2 = 0 ∨ rowSumList (c8BmidRowsNat item.1)
        (44 : Fin 70) = item.2)) = true := by
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma c8ColCheckAll_45 :
    (c8SparseKeys (45 : Fin 70)).all (fun item =>
      decide (item.2 = 0 ∨ rowSumList (c8BmidRowsNat item.1)
        (45 : Fin 70) = item.2)) = true := by
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma c8ColCheckAll_46 :
    (c8SparseKeys (46 : Fin 70)).all (fun item =>
      decide (item.2 = 0 ∨ rowSumList (c8BmidRowsNat item.1)
        (46 : Fin 70) = item.2)) = true := by
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma c8ColCheckAll_47 :
    (c8SparseKeys (47 : Fin 70)).all (fun item =>
      decide (item.2 = 0 ∨ rowSumList (c8BmidRowsNat item.1)
        (47 : Fin 70) = item.2)) = true := by
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma c8ColCheckAll_48 :
    (c8SparseKeys (48 : Fin 70)).all (fun item =>
      decide (item.2 = 0 ∨ rowSumList (c8BmidRowsNat item.1)
        (48 : Fin 70) = item.2)) = true := by
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma c8ColCheckAll_49 :
    (c8SparseKeys (49 : Fin 70)).all (fun item =>
      decide (item.2 = 0 ∨ rowSumList (c8BmidRowsNat item.1)
        (49 : Fin 70) = item.2)) = true := by
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma c8ColCheckAll_50 :
    (c8SparseKeys (50 : Fin 70)).all (fun item =>
      decide (item.2 = 0 ∨ rowSumList (c8BmidRowsNat item.1)
        (50 : Fin 70) = item.2)) = true := by
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma c8ColCheckAll_51 :
    (c8SparseKeys (51 : Fin 70)).all (fun item =>
      decide (item.2 = 0 ∨ rowSumList (c8BmidRowsNat item.1)
        (51 : Fin 70) = item.2)) = true := by
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma c8ColCheckAll_52 :
    (c8SparseKeys (52 : Fin 70)).all (fun item =>
      decide (item.2 = 0 ∨ rowSumList (c8BmidRowsNat item.1)
        (52 : Fin 70) = item.2)) = true := by
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma c8ColCheckAll_53 :
    (c8SparseKeys (53 : Fin 70)).all (fun item =>
      decide (item.2 = 0 ∨ rowSumList (c8BmidRowsNat item.1)
        (53 : Fin 70) = item.2)) = true := by
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma c8ColCheckAll_54 :
    (c8SparseKeys (54 : Fin 70)).all (fun item =>
      decide (item.2 = 0 ∨ rowSumList (c8BmidRowsNat item.1)
        (54 : Fin 70) = item.2)) = true := by
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma c8ColCheckAll_55 :
    (c8SparseKeys (55 : Fin 70)).all (fun item =>
      decide (item.2 = 0 ∨ rowSumList (c8BmidRowsNat item.1)
        (55 : Fin 70) = item.2)) = true := by
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma c8ColCheckAll_56 :
    (c8SparseKeys (56 : Fin 70)).all (fun item =>
      decide (item.2 = 0 ∨ rowSumList (c8BmidRowsNat item.1)
        (56 : Fin 70) = item.2)) = true := by
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma c8ColCheckAll_57 :
    (c8SparseKeys (57 : Fin 70)).all (fun item =>
      decide (item.2 = 0 ∨ rowSumList (c8BmidRowsNat item.1)
        (57 : Fin 70) = item.2)) = true := by
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma c8ColCheckAll_58 :
    (c8SparseKeys (58 : Fin 70)).all (fun item =>
      decide (item.2 = 0 ∨ rowSumList (c8BmidRowsNat item.1)
        (58 : Fin 70) = item.2)) = true := by
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma c8ColCheckAll_59 :
    (c8SparseKeys (59 : Fin 70)).all (fun item =>
      decide (item.2 = 0 ∨ rowSumList (c8BmidRowsNat item.1)
        (59 : Fin 70) = item.2)) = true := by
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma c8ColCheckAll_60 :
    (c8SparseKeys (60 : Fin 70)).all (fun item =>
      decide (item.2 = 0 ∨ rowSumList (c8BmidRowsNat item.1)
        (60 : Fin 70) = item.2)) = true := by
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma c8ColCheckAll_61 :
    (c8SparseKeys (61 : Fin 70)).all (fun item =>
      decide (item.2 = 0 ∨ rowSumList (c8BmidRowsNat item.1)
        (61 : Fin 70) = item.2)) = true := by
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma c8ColCheckAll_62 :
    (c8SparseKeys (62 : Fin 70)).all (fun item =>
      decide (item.2 = 0 ∨ rowSumList (c8BmidRowsNat item.1)
        (62 : Fin 70) = item.2)) = true := by
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma c8ColCheckAll_63 :
    (c8SparseKeys (63 : Fin 70)).all (fun item =>
      decide (item.2 = 0 ∨ rowSumList (c8BmidRowsNat item.1)
        (63 : Fin 70) = item.2)) = true := by
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma c8ColCheckAll_64 :
    (c8SparseKeys (64 : Fin 70)).all (fun item =>
      decide (item.2 = 0 ∨ rowSumList (c8BmidRowsNat item.1)
        (64 : Fin 70) = item.2)) = true := by
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma c8ColCheckAll_65 :
    (c8SparseKeys (65 : Fin 70)).all (fun item =>
      decide (item.2 = 0 ∨ rowSumList (c8BmidRowsNat item.1)
        (65 : Fin 70) = item.2)) = true := by
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma c8ColCheckAll_66 :
    (c8SparseKeys (66 : Fin 70)).all (fun item =>
      decide (item.2 = 0 ∨ rowSumList (c8BmidRowsNat item.1)
        (66 : Fin 70) = item.2)) = true := by
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma c8ColCheckAll_67 :
    (c8SparseKeys (67 : Fin 70)).all (fun item =>
      decide (item.2 = 0 ∨ rowSumList (c8BmidRowsNat item.1)
        (67 : Fin 70) = item.2)) = true := by
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma c8ColCheckAll_68 :
    (c8SparseKeys (68 : Fin 70)).all (fun item =>
      decide (item.2 = 0 ∨ rowSumList (c8BmidRowsNat item.1)
        (68 : Fin 70) = item.2)) = true := by
  decide +kernel
set_option maxHeartbeats 1000000 in
lemma c8ColCheckAll_69 :
    (c8SparseKeys (69 : Fin 70)).all (fun item =>
      decide (item.2 = 0 ∨ rowSumList (c8BmidRowsNat item.1)
        (69 : Fin 70) = item.2)) = true := by
  decide +kernel
lemma c8ColCheckAll (r : Fin 70) :
    (c8SparseKeys r).all (fun item =>
      decide (item.2 = 0 ∨ rowSumList (c8BmidRowsNat item.1) r = item.2)) = true := by
  fin_cases r
  · exact c8ColCheckAll_0
  · exact c8ColCheckAll_1
  · exact c8ColCheckAll_2
  · exact c8ColCheckAll_3
  · exact c8ColCheckAll_4
  · exact c8ColCheckAll_5
  · exact c8ColCheckAll_6
  · exact c8ColCheckAll_7
  · exact c8ColCheckAll_8
  · exact c8ColCheckAll_9
  · exact c8ColCheckAll_10
  · exact c8ColCheckAll_11
  · exact c8ColCheckAll_12
  · exact c8ColCheckAll_13
  · exact c8ColCheckAll_14
  · exact c8ColCheckAll_15
  · exact c8ColCheckAll_16
  · exact c8ColCheckAll_17
  · exact c8ColCheckAll_18
  · exact c8ColCheckAll_19
  · exact c8ColCheckAll_20
  · exact c8ColCheckAll_21
  · exact c8ColCheckAll_22
  · exact c8ColCheckAll_23
  · exact c8ColCheckAll_24
  · exact c8ColCheckAll_25
  · exact c8ColCheckAll_26
  · exact c8ColCheckAll_27
  · exact c8ColCheckAll_28
  · exact c8ColCheckAll_29
  · exact c8ColCheckAll_30
  · exact c8ColCheckAll_31
  · exact c8ColCheckAll_32
  · exact c8ColCheckAll_33
  · exact c8ColCheckAll_34
  · exact c8ColCheckAll_35
  · exact c8ColCheckAll_36
  · exact c8ColCheckAll_37
  · exact c8ColCheckAll_38
  · exact c8ColCheckAll_39
  · exact c8ColCheckAll_40
  · exact c8ColCheckAll_41
  · exact c8ColCheckAll_42
  · exact c8ColCheckAll_43
  · exact c8ColCheckAll_44
  · exact c8ColCheckAll_45
  · exact c8ColCheckAll_46
  · exact c8ColCheckAll_47
  · exact c8ColCheckAll_48
  · exact c8ColCheckAll_49
  · exact c8ColCheckAll_50
  · exact c8ColCheckAll_51
  · exact c8ColCheckAll_52
  · exact c8ColCheckAll_53
  · exact c8ColCheckAll_54
  · exact c8ColCheckAll_55
  · exact c8ColCheckAll_56
  · exact c8ColCheckAll_57
  · exact c8ColCheckAll_58
  · exact c8ColCheckAll_59
  · exact c8ColCheckAll_60
  · exact c8ColCheckAll_61
  · exact c8ColCheckAll_62
  · exact c8ColCheckAll_63
  · exact c8ColCheckAll_64
  · exact c8ColCheckAll_65
  · exact c8ColCheckAll_66
  · exact c8ColCheckAll_67
  · exact c8ColCheckAll_68
  · exact c8ColCheckAll_69

lemma c8ColEntryOK (r : Fin 70) (item : ℕ × ℚ)
    (hmem : item ∈ c8SparseKeys r) :
    item.2 = 0 ∨ rowSumList (c8BmidRowsNat item.1) r = item.2 := by
  have hall := (List.all_eq_true.mp (c8ColCheckAll r)) item hmem
  simpa only [decide_eq_true_eq] using hall

lemma c8BmidQ_sparse (i : Fin 182) (r : Fin 70) :
    c8BmidQ i r = sumByKey (c8SparseKeys r) i.1 := by
  unfold c8BmidQ
  have hnd := c8RowsNodup i
  rcases rowSumList_eq_zero_or_single (c8BmidRows i) r hnd with
    hzero | ⟨p, hp, hp1, hsum⟩
  · symm
    rw [hzero]
    by_contra hcol
    obtain ⟨item, hmem, hkey, hval⟩ :=
      sumByKey_ne_zero_exists (c8SparseKeys r) i.1 hcol
    have hcolok := c8ColEntryOK r item hmem
    rcases hcolok with hz | hrow
    · exact hval hz
    · have hrow' : rowSumList (c8BmidRows i) r = item.2 := by
        rw [c8BmidRows_eq_nat, ← hkey]
        exact hrow
      rw [hzero] at hrow'
      exact hval hrow'.symm
  · rw [hsum]
    have hrowok := c8RowEntryOK_of_mem i p hp
    simp only [c8RowEntryOK] at hrowok
    rw [hp1] at hrowok
    exact hrowok.2

def c8BmidQI : Mat 182 70 := fun i r => qi (c8BmidQ i r) 0

def c8Vs : Mat 70 4 := fun r j => c8V (c8SupportRow r) j

lemma qi_add (a b c d : ℚ) :
    qi (a + c) (b + d) = qi a b + qi c d := rfl

lemma sparse_row_foldr_eq_sum {ι R : Type*} [Fintype ι] [DecidableEq ι] [Semiring R]
    (l : List (ι × R)) (V : ι → R) :
    l.foldr (fun p acc => p.2 * V p.1 + acc) 0 =
      ∑ r : ι, (l.foldr (fun p acc => if p.1 = r then p.2 + acc else acc) 0) * V r := by
  induction l with
  | nil =>
      simp
  | cons y ys ih =>
      rw [List.foldr_cons]
      rw [ih]
      simp only [List.foldr_cons]
      have hsplit : ∀ r : ι,
          (if y.1 = r then y.2 + ys.foldr (fun p acc => if p.1 = r then p.2 + acc else acc) 0
            else ys.foldr (fun p acc => if p.1 = r then p.2 + acc else acc) 0) =
          ys.foldr (fun p acc => if p.1 = r then p.2 + acc else acc) 0 +
            (if y.1 = r then y.2 else 0) := by
        intro r; by_cases h : y.1 = r <;> simp [h, add_comm]
      simp only [hsplit]
      simp_rw [add_mul]
      rw [Finset.sum_add_distrib]
      have hs : (∑ r : ι, (if y.1 = r then y.2 else 0) * V r) = y.2 * V y.1 := by
        simp [Finset.sum_ite_eq]
      rw [hs, add_comm]

lemma qi_foldr_rowSum (l : List (Fin 70 × ℚ)) (r : Fin 70) :
    (l.map (fun p => (p.1, qi p.2 0))).foldr
        (fun p acc => if p.1 = r then p.2 + acc else acc) 0 =
      qi (rowSumList l r) 0 := by
  induction l with
  | nil => rfl
  | cons y ys ih =>
      rw [List.map_cons, List.foldr_cons, rowSumList_cons, ih]
      by_cases h : y.1 = r
      · rw [if_pos h, if_pos h]
        simpa using (qi_add y.2 0 (rowSumList ys r) 0).symm
      · rw [if_neg h, if_neg h]

def c8Mmid : Mat 182 4 := fun i j =>
  ((c8BmidRows i).map (fun p => (p.1, qi p.2 0))).foldr
    (fun p acc => p.2 * c8Vs p.1 j + acc) 0

lemma c8Mmid_eq_mul (i : Fin 182) (j : Fin 4) :
    c8Mmid i j = (c8BmidQI * c8Vs) i j := by
  rw [c8Mmid]
  rw [sparse_row_foldr_eq_sum
    ((c8BmidRows i).map (fun p => (p.1, qi p.2 0))) (fun r => c8Vs r j)]
  simp only [qi_foldr_rowSum]
  rfl

def c8NegI : QI := qi 0 (-1)

def c8Ddiff : Mat 182 4 := fun i j => c8NegI * ((c8Mmid - c8HV) i j)

lemma list_sum_approxCoeff_eq8 (a : Occ) (l : List (Occ × ℚ)) :
    List.sum (l.map (fun x => approxCoeff a x.1 x.2)) =
      (((List.sum (l.map (fun x => x.2 * sqrtMid (termRad a x.1)))) : ℚ) : ℂ) :=
  list_sum_approxCoeff_eq a l

lemma approxVec_eq_sparse_key {N : ℕ} (a : Occ) (terms : List (Occ × ℚ))
    (occ : Fin N → Occ) (i : Fin N) :
    approxVec a terms occ i =
      (((List.sum (((terms.map (fun x =>
          (occKey x.1, x.2 * sqrtMid (termRad a x.1)))).filter
        (fun y => decide (y.1 = occKey (occ i)))).map (fun y => y.2))) : ℚ) : ℂ) := by
  unfold approxVec
  induction terms with
  | nil => simp
  | cons x xs ih =>
      by_cases hx : x.1 = occ i
      · have hk : occKey x.1 = occKey (occ i) := by rw [hx]
        have hkx : decide (x.1 = occ i) = true := decide_eq_true hx
        have hkk : decide (occKey x.1 = occKey (occ i)) = true := decide_eq_true hk
        simp only [List.filter_cons, hkx, hkk, if_true, List.map_cons, List.sum_cons]
        rw [ih]
        have hc : approxCoeff a x.1 x.2 =
            ((x.2 * sqrtMid (termRad a x.1) : ℚ) : ℂ) := rfl
        rw [hc, ← Rat.cast_add]
      · have hk : occKey x.1 ≠ occKey (occ i) := fun h => hx (occKey_inj h)
        have hkx : decide (x.1 = occ i) = false := decide_eq_false hx
        have hkk : decide (occKey x.1 = occKey (occ i)) = false := decide_eq_false hk
        simp only [List.filter_cons, hkx, hkk, Bool.false_eq_true, if_false, List.map_cons]
        rw [ih]

lemma sumByKey_map_occ_eq_idx (terms : List (Occ × ℚ)) (f : Occ → ℚ) (i : Fin 182) :
    (∀ x ∈ terms, occKey x.1 ∈ c8FullKeys) →
    sumByKey (terms.map (fun x => (occKey x.1, x.2 * f x.1)))
      (occKey (c8FullFun i)) =
    sumByKey (terms.map (fun x => ((c8KeyIndex (occKey x.1)).1, x.2 * f x.1)))
      i.1 := by
  induction terms with
  | nil => intro _; simp [sumByKey]
  | cons x xs ih =>
      intro hterms
      have hkeymem : occKey x.1 ∈ c8FullKeys := hterms x (by simp)
      have hxs : ∀ y ∈ xs, occKey y.1 ∈ c8FullKeys :=
        fun y hy => hterms y (by simp [hy])
      have hok := c8KeyIndex_ok (occKey x.1) hkeymem
      have hiff : occKey x.1 = occKey (c8FullFun i) ↔
          (c8KeyIndex (occKey x.1)).1 = i.1 := by
        constructor
        · intro h
          have hidx : c8KeyIndex (occKey x.1) = i := by
            apply c8FullFun_injective
            apply occKey_inj
            rw [hok, h]
          exact congrArg Fin.val hidx
        · intro he
          have hfin : c8KeyIndex (occKey x.1) = i := Fin.ext he
          rw [← hok, hfin]
      simp only [List.map_cons, sumByKey_cons, hiff, ih hxs]

lemma c8ApproxVec_eq (r : Fin 70) (i : Fin 182) :
    approxVec (c8SupportFun r) (hamTerms (c8SupportFun r)) c8FullFun i =
      ((c8BmidQ i r : ℚ) : ℂ) := by
  rw [approxVec_eq_sparse_key (c8SupportFun r) (hamTerms (c8SupportFun r)) c8FullFun i]
  change (((List.sum (((c8KeyList r).filter
    (fun y => decide (y.1 = occKey (c8FullFun i)))).map (fun y => y.2))) : ℚ) : ℂ) =
      ((c8BmidQ i r : ℚ) : ℂ)
  rw [← sumByKey_eq_filter (c8KeyList r) (occKey (c8FullFun i))]
  have hbridge := sumByKey_map_occ_eq_idx (hamTerms (c8SupportFun r))
    (fun a => sqrtMid (termRad (c8SupportFun r) a)) i (by
      intro x hx
      obtain ⟨j, hj⟩ := c8_terms_mem r x hx
      rw [hj, c8FullKeys_eq_map, List.mem_map]
      exact ⟨j, List.mem_finRange j, rfl⟩)
  change sumByKey (c8KeyList r) (occKey (c8FullFun i)) =
    sumByKey (c8KeyListIdx r) i.1 at hbridge
  have hq : sumByKey (c8KeyListIdx r) i.1 = c8BmidQ i r := by
    rw [c8BmidQ_sparse i r, ← c8KeyList_eq_sparse r,
      ← sumByKey_aggregateSparse (c8KeyListIdx r) i.1]
  rw [hbridge, hq]

lemma c8Bmid_eq_toCMat (r : Fin 70) (i : Fin 182) :
    ((c8BmidQ i r : ℚ) : ℂ) = toCMat c8BmidQI i r := by
  change ((c8BmidQ i r : ℚ) : ℂ) =
    BookProof.Phi4.MomRankTwo.toComplex (c8BmidQI i r)
  simp [c8BmidQI, qi, BookProof.Phi4.MomRankTwo.toComplex]

set_option maxRecDepth 10000 in
lemma c8_approx_action_col (r : Fin 70) :
    normApproxTerms (c8SupportFun r) (hamTerms (c8SupportFun r)) =
      c8FullCLM (fun i => toCMat c8BmidQI i r) := by
  rw [normApproxTerms_eq_span c8FullFun c8FullFun_injective (c8SupportFun r)
    (hamTerms (c8SupportFun r)) (c8_terms_mem r)]
  rw [c8FullOcc_eq]
  change c8FullCLM (approxVec (c8SupportFun r) (hamTerms (c8SupportFun r)) c8FullFun) =
    c8FullCLM (fun i => toCMat c8BmidQI i r)
  congr 1
  funext i
  rw [c8ApproxVec_eq, c8Bmid_eq_toCMat]

def c8TermErrQ (r : Fin 70) : ℚ :=
  List.sum ((hamTerms (c8SupportFun r)).map (termErrQ (c8SupportFun r)))

set_option maxHeartbeats 1000000 in
lemma c8_hamTermLookupOK_row_0 :
    hamTermLookupOK (c8SupportFun (0 : Fin 70)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8_hamTermLookupOK_row_1 :
    hamTermLookupOK (c8SupportFun (1 : Fin 70)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8_hamTermLookupOK_row_2 :
    hamTermLookupOK (c8SupportFun (2 : Fin 70)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8_hamTermLookupOK_row_3 :
    hamTermLookupOK (c8SupportFun (3 : Fin 70)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8_hamTermLookupOK_row_4 :
    hamTermLookupOK (c8SupportFun (4 : Fin 70)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8_hamTermLookupOK_row_5 :
    hamTermLookupOK (c8SupportFun (5 : Fin 70)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8_hamTermLookupOK_row_6 :
    hamTermLookupOK (c8SupportFun (6 : Fin 70)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8_hamTermLookupOK_row_7 :
    hamTermLookupOK (c8SupportFun (7 : Fin 70)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8_hamTermLookupOK_row_8 :
    hamTermLookupOK (c8SupportFun (8 : Fin 70)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8_hamTermLookupOK_row_9 :
    hamTermLookupOK (c8SupportFun (9 : Fin 70)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8_hamTermLookupOK_row_10 :
    hamTermLookupOK (c8SupportFun (10 : Fin 70)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8_hamTermLookupOK_row_11 :
    hamTermLookupOK (c8SupportFun (11 : Fin 70)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8_hamTermLookupOK_row_12 :
    hamTermLookupOK (c8SupportFun (12 : Fin 70)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8_hamTermLookupOK_row_13 :
    hamTermLookupOK (c8SupportFun (13 : Fin 70)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8_hamTermLookupOK_row_14 :
    hamTermLookupOK (c8SupportFun (14 : Fin 70)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8_hamTermLookupOK_row_15 :
    hamTermLookupOK (c8SupportFun (15 : Fin 70)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8_hamTermLookupOK_row_16 :
    hamTermLookupOK (c8SupportFun (16 : Fin 70)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8_hamTermLookupOK_row_17 :
    hamTermLookupOK (c8SupportFun (17 : Fin 70)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8_hamTermLookupOK_row_18 :
    hamTermLookupOK (c8SupportFun (18 : Fin 70)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8_hamTermLookupOK_row_19 :
    hamTermLookupOK (c8SupportFun (19 : Fin 70)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8_hamTermLookupOK_row_20 :
    hamTermLookupOK (c8SupportFun (20 : Fin 70)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8_hamTermLookupOK_row_21 :
    hamTermLookupOK (c8SupportFun (21 : Fin 70)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8_hamTermLookupOK_row_22 :
    hamTermLookupOK (c8SupportFun (22 : Fin 70)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8_hamTermLookupOK_row_23 :
    hamTermLookupOK (c8SupportFun (23 : Fin 70)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8_hamTermLookupOK_row_24 :
    hamTermLookupOK (c8SupportFun (24 : Fin 70)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8_hamTermLookupOK_row_25 :
    hamTermLookupOK (c8SupportFun (25 : Fin 70)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8_hamTermLookupOK_row_26 :
    hamTermLookupOK (c8SupportFun (26 : Fin 70)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8_hamTermLookupOK_row_27 :
    hamTermLookupOK (c8SupportFun (27 : Fin 70)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8_hamTermLookupOK_row_28 :
    hamTermLookupOK (c8SupportFun (28 : Fin 70)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8_hamTermLookupOK_row_29 :
    hamTermLookupOK (c8SupportFun (29 : Fin 70)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8_hamTermLookupOK_row_30 :
    hamTermLookupOK (c8SupportFun (30 : Fin 70)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8_hamTermLookupOK_row_31 :
    hamTermLookupOK (c8SupportFun (31 : Fin 70)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8_hamTermLookupOK_row_32 :
    hamTermLookupOK (c8SupportFun (32 : Fin 70)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8_hamTermLookupOK_row_33 :
    hamTermLookupOK (c8SupportFun (33 : Fin 70)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8_hamTermLookupOK_row_34 :
    hamTermLookupOK (c8SupportFun (34 : Fin 70)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8_hamTermLookupOK_row_35 :
    hamTermLookupOK (c8SupportFun (35 : Fin 70)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8_hamTermLookupOK_row_36 :
    hamTermLookupOK (c8SupportFun (36 : Fin 70)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8_hamTermLookupOK_row_37 :
    hamTermLookupOK (c8SupportFun (37 : Fin 70)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8_hamTermLookupOK_row_38 :
    hamTermLookupOK (c8SupportFun (38 : Fin 70)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8_hamTermLookupOK_row_39 :
    hamTermLookupOK (c8SupportFun (39 : Fin 70)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8_hamTermLookupOK_row_40 :
    hamTermLookupOK (c8SupportFun (40 : Fin 70)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8_hamTermLookupOK_row_41 :
    hamTermLookupOK (c8SupportFun (41 : Fin 70)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8_hamTermLookupOK_row_42 :
    hamTermLookupOK (c8SupportFun (42 : Fin 70)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8_hamTermLookupOK_row_43 :
    hamTermLookupOK (c8SupportFun (43 : Fin 70)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8_hamTermLookupOK_row_44 :
    hamTermLookupOK (c8SupportFun (44 : Fin 70)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8_hamTermLookupOK_row_45 :
    hamTermLookupOK (c8SupportFun (45 : Fin 70)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8_hamTermLookupOK_row_46 :
    hamTermLookupOK (c8SupportFun (46 : Fin 70)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8_hamTermLookupOK_row_47 :
    hamTermLookupOK (c8SupportFun (47 : Fin 70)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8_hamTermLookupOK_row_48 :
    hamTermLookupOK (c8SupportFun (48 : Fin 70)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8_hamTermLookupOK_row_49 :
    hamTermLookupOK (c8SupportFun (49 : Fin 70)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8_hamTermLookupOK_row_50 :
    hamTermLookupOK (c8SupportFun (50 : Fin 70)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8_hamTermLookupOK_row_51 :
    hamTermLookupOK (c8SupportFun (51 : Fin 70)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8_hamTermLookupOK_row_52 :
    hamTermLookupOK (c8SupportFun (52 : Fin 70)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8_hamTermLookupOK_row_53 :
    hamTermLookupOK (c8SupportFun (53 : Fin 70)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8_hamTermLookupOK_row_54 :
    hamTermLookupOK (c8SupportFun (54 : Fin 70)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8_hamTermLookupOK_row_55 :
    hamTermLookupOK (c8SupportFun (55 : Fin 70)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8_hamTermLookupOK_row_56 :
    hamTermLookupOK (c8SupportFun (56 : Fin 70)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8_hamTermLookupOK_row_57 :
    hamTermLookupOK (c8SupportFun (57 : Fin 70)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8_hamTermLookupOK_row_58 :
    hamTermLookupOK (c8SupportFun (58 : Fin 70)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8_hamTermLookupOK_row_59 :
    hamTermLookupOK (c8SupportFun (59 : Fin 70)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8_hamTermLookupOK_row_60 :
    hamTermLookupOK (c8SupportFun (60 : Fin 70)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8_hamTermLookupOK_row_61 :
    hamTermLookupOK (c8SupportFun (61 : Fin 70)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8_hamTermLookupOK_row_62 :
    hamTermLookupOK (c8SupportFun (62 : Fin 70)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8_hamTermLookupOK_row_63 :
    hamTermLookupOK (c8SupportFun (63 : Fin 70)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8_hamTermLookupOK_row_64 :
    hamTermLookupOK (c8SupportFun (64 : Fin 70)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8_hamTermLookupOK_row_65 :
    hamTermLookupOK (c8SupportFun (65 : Fin 70)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8_hamTermLookupOK_row_66 :
    hamTermLookupOK (c8SupportFun (66 : Fin 70)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8_hamTermLookupOK_row_67 :
    hamTermLookupOK (c8SupportFun (67 : Fin 70)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8_hamTermLookupOK_row_68 :
    hamTermLookupOK (c8SupportFun (68 : Fin 70)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8_hamTermLookupOK_row_69 :
    hamTermLookupOK (c8SupportFun (69 : Fin 70)) = true := by
  decide +kernel
lemma c8_hamTermLookupOK_all :
    (List.finRange 70).all (fun r => hamTermLookupOK (c8SupportFun r)) = true := by
  apply List.all_eq_true.mpr
  intro r _
  fin_cases r
  · exact c8_hamTermLookupOK_row_0
  · exact c8_hamTermLookupOK_row_1
  · exact c8_hamTermLookupOK_row_2
  · exact c8_hamTermLookupOK_row_3
  · exact c8_hamTermLookupOK_row_4
  · exact c8_hamTermLookupOK_row_5
  · exact c8_hamTermLookupOK_row_6
  · exact c8_hamTermLookupOK_row_7
  · exact c8_hamTermLookupOK_row_8
  · exact c8_hamTermLookupOK_row_9
  · exact c8_hamTermLookupOK_row_10
  · exact c8_hamTermLookupOK_row_11
  · exact c8_hamTermLookupOK_row_12
  · exact c8_hamTermLookupOK_row_13
  · exact c8_hamTermLookupOK_row_14
  · exact c8_hamTermLookupOK_row_15
  · exact c8_hamTermLookupOK_row_16
  · exact c8_hamTermLookupOK_row_17
  · exact c8_hamTermLookupOK_row_18
  · exact c8_hamTermLookupOK_row_19
  · exact c8_hamTermLookupOK_row_20
  · exact c8_hamTermLookupOK_row_21
  · exact c8_hamTermLookupOK_row_22
  · exact c8_hamTermLookupOK_row_23
  · exact c8_hamTermLookupOK_row_24
  · exact c8_hamTermLookupOK_row_25
  · exact c8_hamTermLookupOK_row_26
  · exact c8_hamTermLookupOK_row_27
  · exact c8_hamTermLookupOK_row_28
  · exact c8_hamTermLookupOK_row_29
  · exact c8_hamTermLookupOK_row_30
  · exact c8_hamTermLookupOK_row_31
  · exact c8_hamTermLookupOK_row_32
  · exact c8_hamTermLookupOK_row_33
  · exact c8_hamTermLookupOK_row_34
  · exact c8_hamTermLookupOK_row_35
  · exact c8_hamTermLookupOK_row_36
  · exact c8_hamTermLookupOK_row_37
  · exact c8_hamTermLookupOK_row_38
  · exact c8_hamTermLookupOK_row_39
  · exact c8_hamTermLookupOK_row_40
  · exact c8_hamTermLookupOK_row_41
  · exact c8_hamTermLookupOK_row_42
  · exact c8_hamTermLookupOK_row_43
  · exact c8_hamTermLookupOK_row_44
  · exact c8_hamTermLookupOK_row_45
  · exact c8_hamTermLookupOK_row_46
  · exact c8_hamTermLookupOK_row_47
  · exact c8_hamTermLookupOK_row_48
  · exact c8_hamTermLookupOK_row_49
  · exact c8_hamTermLookupOK_row_50
  · exact c8_hamTermLookupOK_row_51
  · exact c8_hamTermLookupOK_row_52
  · exact c8_hamTermLookupOK_row_53
  · exact c8_hamTermLookupOK_row_54
  · exact c8_hamTermLookupOK_row_55
  · exact c8_hamTermLookupOK_row_56
  · exact c8_hamTermLookupOK_row_57
  · exact c8_hamTermLookupOK_row_58
  · exact c8_hamTermLookupOK_row_59
  · exact c8_hamTermLookupOK_row_60
  · exact c8_hamTermLookupOK_row_61
  · exact c8_hamTermLookupOK_row_62
  · exact c8_hamTermLookupOK_row_63
  · exact c8_hamTermLookupOK_row_64
  · exact c8_hamTermLookupOK_row_65
  · exact c8_hamTermLookupOK_row_66
  · exact c8_hamTermLookupOK_row_67
  · exact c8_hamTermLookupOK_row_68
  · exact c8_hamTermLookupOK_row_69

lemma c8_hamTermLookupOK (r : Fin 70) : hamTermLookupOK (c8SupportFun r) = true :=
  (List.all_eq_true.mp c8_hamTermLookupOK_all) r (List.mem_finRange r)

set_option maxHeartbeats 1000000 in
lemma c8TermErrQ_row_0 :
    decide (c8TermErrQ (0 : Fin 70) ≤ 1 / 1000000) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8TermErrQ_row_1 :
    decide (c8TermErrQ (1 : Fin 70) ≤ 1 / 1000000) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8TermErrQ_row_2 :
    decide (c8TermErrQ (2 : Fin 70) ≤ 1 / 1000000) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8TermErrQ_row_3 :
    decide (c8TermErrQ (3 : Fin 70) ≤ 1 / 1000000) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8TermErrQ_row_4 :
    decide (c8TermErrQ (4 : Fin 70) ≤ 1 / 1000000) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8TermErrQ_row_5 :
    decide (c8TermErrQ (5 : Fin 70) ≤ 1 / 1000000) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8TermErrQ_row_6 :
    decide (c8TermErrQ (6 : Fin 70) ≤ 1 / 1000000) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8TermErrQ_row_7 :
    decide (c8TermErrQ (7 : Fin 70) ≤ 1 / 1000000) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8TermErrQ_row_8 :
    decide (c8TermErrQ (8 : Fin 70) ≤ 1 / 1000000) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8TermErrQ_row_9 :
    decide (c8TermErrQ (9 : Fin 70) ≤ 1 / 1000000) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8TermErrQ_row_10 :
    decide (c8TermErrQ (10 : Fin 70) ≤ 1 / 1000000) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8TermErrQ_row_11 :
    decide (c8TermErrQ (11 : Fin 70) ≤ 1 / 1000000) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8TermErrQ_row_12 :
    decide (c8TermErrQ (12 : Fin 70) ≤ 1 / 1000000) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8TermErrQ_row_13 :
    decide (c8TermErrQ (13 : Fin 70) ≤ 1 / 1000000) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8TermErrQ_row_14 :
    decide (c8TermErrQ (14 : Fin 70) ≤ 1 / 1000000) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8TermErrQ_row_15 :
    decide (c8TermErrQ (15 : Fin 70) ≤ 1 / 1000000) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8TermErrQ_row_16 :
    decide (c8TermErrQ (16 : Fin 70) ≤ 1 / 1000000) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8TermErrQ_row_17 :
    decide (c8TermErrQ (17 : Fin 70) ≤ 1 / 1000000) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8TermErrQ_row_18 :
    decide (c8TermErrQ (18 : Fin 70) ≤ 1 / 1000000) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8TermErrQ_row_19 :
    decide (c8TermErrQ (19 : Fin 70) ≤ 1 / 1000000) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8TermErrQ_row_20 :
    decide (c8TermErrQ (20 : Fin 70) ≤ 1 / 1000000) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8TermErrQ_row_21 :
    decide (c8TermErrQ (21 : Fin 70) ≤ 1 / 1000000) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8TermErrQ_row_22 :
    decide (c8TermErrQ (22 : Fin 70) ≤ 1 / 1000000) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8TermErrQ_row_23 :
    decide (c8TermErrQ (23 : Fin 70) ≤ 1 / 1000000) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8TermErrQ_row_24 :
    decide (c8TermErrQ (24 : Fin 70) ≤ 1 / 1000000) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8TermErrQ_row_25 :
    decide (c8TermErrQ (25 : Fin 70) ≤ 1 / 1000000) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8TermErrQ_row_26 :
    decide (c8TermErrQ (26 : Fin 70) ≤ 1 / 1000000) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8TermErrQ_row_27 :
    decide (c8TermErrQ (27 : Fin 70) ≤ 1 / 1000000) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8TermErrQ_row_28 :
    decide (c8TermErrQ (28 : Fin 70) ≤ 1 / 1000000) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8TermErrQ_row_29 :
    decide (c8TermErrQ (29 : Fin 70) ≤ 1 / 1000000) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8TermErrQ_row_30 :
    decide (c8TermErrQ (30 : Fin 70) ≤ 1 / 1000000) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8TermErrQ_row_31 :
    decide (c8TermErrQ (31 : Fin 70) ≤ 1 / 1000000) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8TermErrQ_row_32 :
    decide (c8TermErrQ (32 : Fin 70) ≤ 1 / 1000000) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8TermErrQ_row_33 :
    decide (c8TermErrQ (33 : Fin 70) ≤ 1 / 1000000) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8TermErrQ_row_34 :
    decide (c8TermErrQ (34 : Fin 70) ≤ 1 / 1000000) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8TermErrQ_row_35 :
    decide (c8TermErrQ (35 : Fin 70) ≤ 1 / 1000000) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8TermErrQ_row_36 :
    decide (c8TermErrQ (36 : Fin 70) ≤ 1 / 1000000) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8TermErrQ_row_37 :
    decide (c8TermErrQ (37 : Fin 70) ≤ 1 / 1000000) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8TermErrQ_row_38 :
    decide (c8TermErrQ (38 : Fin 70) ≤ 1 / 1000000) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8TermErrQ_row_39 :
    decide (c8TermErrQ (39 : Fin 70) ≤ 1 / 1000000) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8TermErrQ_row_40 :
    decide (c8TermErrQ (40 : Fin 70) ≤ 1 / 1000000) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8TermErrQ_row_41 :
    decide (c8TermErrQ (41 : Fin 70) ≤ 1 / 1000000) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8TermErrQ_row_42 :
    decide (c8TermErrQ (42 : Fin 70) ≤ 1 / 1000000) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8TermErrQ_row_43 :
    decide (c8TermErrQ (43 : Fin 70) ≤ 1 / 1000000) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8TermErrQ_row_44 :
    decide (c8TermErrQ (44 : Fin 70) ≤ 1 / 1000000) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8TermErrQ_row_45 :
    decide (c8TermErrQ (45 : Fin 70) ≤ 1 / 1000000) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8TermErrQ_row_46 :
    decide (c8TermErrQ (46 : Fin 70) ≤ 1 / 1000000) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8TermErrQ_row_47 :
    decide (c8TermErrQ (47 : Fin 70) ≤ 1 / 1000000) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8TermErrQ_row_48 :
    decide (c8TermErrQ (48 : Fin 70) ≤ 1 / 1000000) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8TermErrQ_row_49 :
    decide (c8TermErrQ (49 : Fin 70) ≤ 1 / 1000000) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8TermErrQ_row_50 :
    decide (c8TermErrQ (50 : Fin 70) ≤ 1 / 1000000) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8TermErrQ_row_51 :
    decide (c8TermErrQ (51 : Fin 70) ≤ 1 / 1000000) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8TermErrQ_row_52 :
    decide (c8TermErrQ (52 : Fin 70) ≤ 1 / 1000000) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8TermErrQ_row_53 :
    decide (c8TermErrQ (53 : Fin 70) ≤ 1 / 1000000) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8TermErrQ_row_54 :
    decide (c8TermErrQ (54 : Fin 70) ≤ 1 / 1000000) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8TermErrQ_row_55 :
    decide (c8TermErrQ (55 : Fin 70) ≤ 1 / 1000000) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8TermErrQ_row_56 :
    decide (c8TermErrQ (56 : Fin 70) ≤ 1 / 1000000) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8TermErrQ_row_57 :
    decide (c8TermErrQ (57 : Fin 70) ≤ 1 / 1000000) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8TermErrQ_row_58 :
    decide (c8TermErrQ (58 : Fin 70) ≤ 1 / 1000000) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8TermErrQ_row_59 :
    decide (c8TermErrQ (59 : Fin 70) ≤ 1 / 1000000) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8TermErrQ_row_60 :
    decide (c8TermErrQ (60 : Fin 70) ≤ 1 / 1000000) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8TermErrQ_row_61 :
    decide (c8TermErrQ (61 : Fin 70) ≤ 1 / 1000000) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8TermErrQ_row_62 :
    decide (c8TermErrQ (62 : Fin 70) ≤ 1 / 1000000) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8TermErrQ_row_63 :
    decide (c8TermErrQ (63 : Fin 70) ≤ 1 / 1000000) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8TermErrQ_row_64 :
    decide (c8TermErrQ (64 : Fin 70) ≤ 1 / 1000000) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8TermErrQ_row_65 :
    decide (c8TermErrQ (65 : Fin 70) ≤ 1 / 1000000) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8TermErrQ_row_66 :
    decide (c8TermErrQ (66 : Fin 70) ≤ 1 / 1000000) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8TermErrQ_row_67 :
    decide (c8TermErrQ (67 : Fin 70) ≤ 1 / 1000000) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8TermErrQ_row_68 :
    decide (c8TermErrQ (68 : Fin 70) ≤ 1 / 1000000) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8TermErrQ_row_69 :
    decide (c8TermErrQ (69 : Fin 70) ≤ 1 / 1000000) = true := by
  decide +kernel
lemma c8TermErrQ_all :
    (List.finRange 70).all (fun r => decide (c8TermErrQ r ≤ 1 / 1000000)) = true := by
  apply List.all_eq_true.mpr
  intro r _
  fin_cases r
  · exact c8TermErrQ_row_0
  · exact c8TermErrQ_row_1
  · exact c8TermErrQ_row_2
  · exact c8TermErrQ_row_3
  · exact c8TermErrQ_row_4
  · exact c8TermErrQ_row_5
  · exact c8TermErrQ_row_6
  · exact c8TermErrQ_row_7
  · exact c8TermErrQ_row_8
  · exact c8TermErrQ_row_9
  · exact c8TermErrQ_row_10
  · exact c8TermErrQ_row_11
  · exact c8TermErrQ_row_12
  · exact c8TermErrQ_row_13
  · exact c8TermErrQ_row_14
  · exact c8TermErrQ_row_15
  · exact c8TermErrQ_row_16
  · exact c8TermErrQ_row_17
  · exact c8TermErrQ_row_18
  · exact c8TermErrQ_row_19
  · exact c8TermErrQ_row_20
  · exact c8TermErrQ_row_21
  · exact c8TermErrQ_row_22
  · exact c8TermErrQ_row_23
  · exact c8TermErrQ_row_24
  · exact c8TermErrQ_row_25
  · exact c8TermErrQ_row_26
  · exact c8TermErrQ_row_27
  · exact c8TermErrQ_row_28
  · exact c8TermErrQ_row_29
  · exact c8TermErrQ_row_30
  · exact c8TermErrQ_row_31
  · exact c8TermErrQ_row_32
  · exact c8TermErrQ_row_33
  · exact c8TermErrQ_row_34
  · exact c8TermErrQ_row_35
  · exact c8TermErrQ_row_36
  · exact c8TermErrQ_row_37
  · exact c8TermErrQ_row_38
  · exact c8TermErrQ_row_39
  · exact c8TermErrQ_row_40
  · exact c8TermErrQ_row_41
  · exact c8TermErrQ_row_42
  · exact c8TermErrQ_row_43
  · exact c8TermErrQ_row_44
  · exact c8TermErrQ_row_45
  · exact c8TermErrQ_row_46
  · exact c8TermErrQ_row_47
  · exact c8TermErrQ_row_48
  · exact c8TermErrQ_row_49
  · exact c8TermErrQ_row_50
  · exact c8TermErrQ_row_51
  · exact c8TermErrQ_row_52
  · exact c8TermErrQ_row_53
  · exact c8TermErrQ_row_54
  · exact c8TermErrQ_row_55
  · exact c8TermErrQ_row_56
  · exact c8TermErrQ_row_57
  · exact c8TermErrQ_row_58
  · exact c8TermErrQ_row_59
  · exact c8TermErrQ_row_60
  · exact c8TermErrQ_row_61
  · exact c8TermErrQ_row_62
  · exact c8TermErrQ_row_63
  · exact c8TermErrQ_row_64
  · exact c8TermErrQ_row_65
  · exact c8TermErrQ_row_66
  · exact c8TermErrQ_row_67
  · exact c8TermErrQ_row_68
  · exact c8TermErrQ_row_69

lemma c8TermErrQ_le (r : Fin 70) : c8TermErrQ r ≤ 1 / 1000000 :=
  of_decide_eq_true ((List.all_eq_true.mp c8TermErrQ_all) r (List.mem_finRange r))

def c8DdiffRowSq (i : Fin 182) : ℚ :=
  ∑ j : Fin 4, normSqQI (c8Ddiff i j)


set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_0 :
    c8DdiffRowSq (0 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_1 :
    c8DdiffRowSq (1 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_2 :
    c8DdiffRowSq (2 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_3 :
    c8DdiffRowSq (3 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_4 :
    c8DdiffRowSq (4 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_5 :
    c8DdiffRowSq (5 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_6 :
    c8DdiffRowSq (6 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_7 :
    c8DdiffRowSq (7 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_8 :
    c8DdiffRowSq (8 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_9 :
    c8DdiffRowSq (9 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_10 :
    c8DdiffRowSq (10 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_11 :
    c8DdiffRowSq (11 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_12 :
    c8DdiffRowSq (12 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_13 :
    c8DdiffRowSq (13 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_14 :
    c8DdiffRowSq (14 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_15 :
    c8DdiffRowSq (15 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_16 :
    c8DdiffRowSq (16 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_17 :
    c8DdiffRowSq (17 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_18 :
    c8DdiffRowSq (18 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_19 :
    c8DdiffRowSq (19 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_20 :
    c8DdiffRowSq (20 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_21 :
    c8DdiffRowSq (21 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_22 :
    c8DdiffRowSq (22 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_23 :
    c8DdiffRowSq (23 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_24 :
    c8DdiffRowSq (24 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_25 :
    c8DdiffRowSq (25 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_26 :
    c8DdiffRowSq (26 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_27 :
    c8DdiffRowSq (27 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_28 :
    c8DdiffRowSq (28 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_29 :
    c8DdiffRowSq (29 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_30 :
    c8DdiffRowSq (30 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_31 :
    c8DdiffRowSq (31 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_32 :
    c8DdiffRowSq (32 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_33 :
    c8DdiffRowSq (33 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_34 :
    c8DdiffRowSq (34 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_35 :
    c8DdiffRowSq (35 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_36 :
    c8DdiffRowSq (36 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_37 :
    c8DdiffRowSq (37 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_38 :
    c8DdiffRowSq (38 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_39 :
    c8DdiffRowSq (39 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_40 :
    c8DdiffRowSq (40 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_41 :
    c8DdiffRowSq (41 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_42 :
    c8DdiffRowSq (42 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_43 :
    c8DdiffRowSq (43 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_44 :
    c8DdiffRowSq (44 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_45 :
    c8DdiffRowSq (45 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_46 :
    c8DdiffRowSq (46 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_47 :
    c8DdiffRowSq (47 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_48 :
    c8DdiffRowSq (48 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_49 :
    c8DdiffRowSq (49 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_50 :
    c8DdiffRowSq (50 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_51 :
    c8DdiffRowSq (51 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_52 :
    c8DdiffRowSq (52 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_53 :
    c8DdiffRowSq (53 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_54 :
    c8DdiffRowSq (54 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_55 :
    c8DdiffRowSq (55 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_56 :
    c8DdiffRowSq (56 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_57 :
    c8DdiffRowSq (57 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_58 :
    c8DdiffRowSq (58 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_59 :
    c8DdiffRowSq (59 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_60 :
    c8DdiffRowSq (60 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_61 :
    c8DdiffRowSq (61 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_62 :
    c8DdiffRowSq (62 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_63 :
    c8DdiffRowSq (63 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_64 :
    c8DdiffRowSq (64 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_65 :
    c8DdiffRowSq (65 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_66 :
    c8DdiffRowSq (66 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_67 :
    c8DdiffRowSq (67 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_68 :
    c8DdiffRowSq (68 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_69 :
    c8DdiffRowSq (69 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_70 :
    c8DdiffRowSq (70 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_71 :
    c8DdiffRowSq (71 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_72 :
    c8DdiffRowSq (72 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_73 :
    c8DdiffRowSq (73 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_74 :
    c8DdiffRowSq (74 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_75 :
    c8DdiffRowSq (75 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_76 :
    c8DdiffRowSq (76 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_77 :
    c8DdiffRowSq (77 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_78 :
    c8DdiffRowSq (78 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_79 :
    c8DdiffRowSq (79 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_80 :
    c8DdiffRowSq (80 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_81 :
    c8DdiffRowSq (81 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_82 :
    c8DdiffRowSq (82 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_83 :
    c8DdiffRowSq (83 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_84 :
    c8DdiffRowSq (84 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_85 :
    c8DdiffRowSq (85 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_86 :
    c8DdiffRowSq (86 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_87 :
    c8DdiffRowSq (87 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_88 :
    c8DdiffRowSq (88 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_89 :
    c8DdiffRowSq (89 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_90 :
    c8DdiffRowSq (90 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_91 :
    c8DdiffRowSq (91 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_92 :
    c8DdiffRowSq (92 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_93 :
    c8DdiffRowSq (93 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_94 :
    c8DdiffRowSq (94 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_95 :
    c8DdiffRowSq (95 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_96 :
    c8DdiffRowSq (96 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_97 :
    c8DdiffRowSq (97 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_98 :
    c8DdiffRowSq (98 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_99 :
    c8DdiffRowSq (99 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_100 :
    c8DdiffRowSq (100 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_101 :
    c8DdiffRowSq (101 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_102 :
    c8DdiffRowSq (102 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_103 :
    c8DdiffRowSq (103 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_104 :
    c8DdiffRowSq (104 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_105 :
    c8DdiffRowSq (105 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_106 :
    c8DdiffRowSq (106 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_107 :
    c8DdiffRowSq (107 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_108 :
    c8DdiffRowSq (108 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_109 :
    c8DdiffRowSq (109 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_110 :
    c8DdiffRowSq (110 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_111 :
    c8DdiffRowSq (111 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_112 :
    c8DdiffRowSq (112 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_113 :
    c8DdiffRowSq (113 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_114 :
    c8DdiffRowSq (114 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_115 :
    c8DdiffRowSq (115 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_116 :
    c8DdiffRowSq (116 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_117 :
    c8DdiffRowSq (117 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_118 :
    c8DdiffRowSq (118 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_119 :
    c8DdiffRowSq (119 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_120 :
    c8DdiffRowSq (120 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_121 :
    c8DdiffRowSq (121 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_122 :
    c8DdiffRowSq (122 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_123 :
    c8DdiffRowSq (123 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_124 :
    c8DdiffRowSq (124 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_125 :
    c8DdiffRowSq (125 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_126 :
    c8DdiffRowSq (126 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_127 :
    c8DdiffRowSq (127 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_128 :
    c8DdiffRowSq (128 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_129 :
    c8DdiffRowSq (129 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_130 :
    c8DdiffRowSq (130 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_131 :
    c8DdiffRowSq (131 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_132 :
    c8DdiffRowSq (132 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_133 :
    c8DdiffRowSq (133 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_134 :
    c8DdiffRowSq (134 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_135 :
    c8DdiffRowSq (135 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_136 :
    c8DdiffRowSq (136 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_137 :
    c8DdiffRowSq (137 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_138 :
    c8DdiffRowSq (138 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_139 :
    c8DdiffRowSq (139 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_140 :
    c8DdiffRowSq (140 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_141 :
    c8DdiffRowSq (141 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_142 :
    c8DdiffRowSq (142 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_143 :
    c8DdiffRowSq (143 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_144 :
    c8DdiffRowSq (144 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_145 :
    c8DdiffRowSq (145 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_146 :
    c8DdiffRowSq (146 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_147 :
    c8DdiffRowSq (147 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_148 :
    c8DdiffRowSq (148 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_149 :
    c8DdiffRowSq (149 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_150 :
    c8DdiffRowSq (150 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_151 :
    c8DdiffRowSq (151 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_152 :
    c8DdiffRowSq (152 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_153 :
    c8DdiffRowSq (153 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_154 :
    c8DdiffRowSq (154 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_155 :
    c8DdiffRowSq (155 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_156 :
    c8DdiffRowSq (156 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_157 :
    c8DdiffRowSq (157 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_158 :
    c8DdiffRowSq (158 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_159 :
    c8DdiffRowSq (159 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_160 :
    c8DdiffRowSq (160 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_161 :
    c8DdiffRowSq (161 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_162 :
    c8DdiffRowSq (162 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_163 :
    c8DdiffRowSq (163 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_164 :
    c8DdiffRowSq (164 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_165 :
    c8DdiffRowSq (165 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_166 :
    c8DdiffRowSq (166 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_167 :
    c8DdiffRowSq (167 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_168 :
    c8DdiffRowSq (168 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_169 :
    c8DdiffRowSq (169 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_170 :
    c8DdiffRowSq (170 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_171 :
    c8DdiffRowSq (171 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_172 :
    c8DdiffRowSq (172 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_173 :
    c8DdiffRowSq (173 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_174 :
    c8DdiffRowSq (174 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_175 :
    c8DdiffRowSq (175 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_176 :
    c8DdiffRowSq (176 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_177 :
    c8DdiffRowSq (177 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_178 :
    c8DdiffRowSq (178 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_179 :
    c8DdiffRowSq (179 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_180 :
    c8DdiffRowSq (180 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma c8DdiffRowSq_le_181 :
    c8DdiffRowSq (181 : Fin 182) ≤ 1 / 18200000000000000 := by
  decide +kernel

lemma c8DdiffRowSq_le (i : Fin 182) :
    c8DdiffRowSq i ≤ 1 / 18200000000000000 := by
  fin_cases i
  · exact c8DdiffRowSq_le_0
  · exact c8DdiffRowSq_le_1
  · exact c8DdiffRowSq_le_2
  · exact c8DdiffRowSq_le_3
  · exact c8DdiffRowSq_le_4
  · exact c8DdiffRowSq_le_5
  · exact c8DdiffRowSq_le_6
  · exact c8DdiffRowSq_le_7
  · exact c8DdiffRowSq_le_8
  · exact c8DdiffRowSq_le_9
  · exact c8DdiffRowSq_le_10
  · exact c8DdiffRowSq_le_11
  · exact c8DdiffRowSq_le_12
  · exact c8DdiffRowSq_le_13
  · exact c8DdiffRowSq_le_14
  · exact c8DdiffRowSq_le_15
  · exact c8DdiffRowSq_le_16
  · exact c8DdiffRowSq_le_17
  · exact c8DdiffRowSq_le_18
  · exact c8DdiffRowSq_le_19
  · exact c8DdiffRowSq_le_20
  · exact c8DdiffRowSq_le_21
  · exact c8DdiffRowSq_le_22
  · exact c8DdiffRowSq_le_23
  · exact c8DdiffRowSq_le_24
  · exact c8DdiffRowSq_le_25
  · exact c8DdiffRowSq_le_26
  · exact c8DdiffRowSq_le_27
  · exact c8DdiffRowSq_le_28
  · exact c8DdiffRowSq_le_29
  · exact c8DdiffRowSq_le_30
  · exact c8DdiffRowSq_le_31
  · exact c8DdiffRowSq_le_32
  · exact c8DdiffRowSq_le_33
  · exact c8DdiffRowSq_le_34
  · exact c8DdiffRowSq_le_35
  · exact c8DdiffRowSq_le_36
  · exact c8DdiffRowSq_le_37
  · exact c8DdiffRowSq_le_38
  · exact c8DdiffRowSq_le_39
  · exact c8DdiffRowSq_le_40
  · exact c8DdiffRowSq_le_41
  · exact c8DdiffRowSq_le_42
  · exact c8DdiffRowSq_le_43
  · exact c8DdiffRowSq_le_44
  · exact c8DdiffRowSq_le_45
  · exact c8DdiffRowSq_le_46
  · exact c8DdiffRowSq_le_47
  · exact c8DdiffRowSq_le_48
  · exact c8DdiffRowSq_le_49
  · exact c8DdiffRowSq_le_50
  · exact c8DdiffRowSq_le_51
  · exact c8DdiffRowSq_le_52
  · exact c8DdiffRowSq_le_53
  · exact c8DdiffRowSq_le_54
  · exact c8DdiffRowSq_le_55
  · exact c8DdiffRowSq_le_56
  · exact c8DdiffRowSq_le_57
  · exact c8DdiffRowSq_le_58
  · exact c8DdiffRowSq_le_59
  · exact c8DdiffRowSq_le_60
  · exact c8DdiffRowSq_le_61
  · exact c8DdiffRowSq_le_62
  · exact c8DdiffRowSq_le_63
  · exact c8DdiffRowSq_le_64
  · exact c8DdiffRowSq_le_65
  · exact c8DdiffRowSq_le_66
  · exact c8DdiffRowSq_le_67
  · exact c8DdiffRowSq_le_68
  · exact c8DdiffRowSq_le_69
  · exact c8DdiffRowSq_le_70
  · exact c8DdiffRowSq_le_71
  · exact c8DdiffRowSq_le_72
  · exact c8DdiffRowSq_le_73
  · exact c8DdiffRowSq_le_74
  · exact c8DdiffRowSq_le_75
  · exact c8DdiffRowSq_le_76
  · exact c8DdiffRowSq_le_77
  · exact c8DdiffRowSq_le_78
  · exact c8DdiffRowSq_le_79
  · exact c8DdiffRowSq_le_80
  · exact c8DdiffRowSq_le_81
  · exact c8DdiffRowSq_le_82
  · exact c8DdiffRowSq_le_83
  · exact c8DdiffRowSq_le_84
  · exact c8DdiffRowSq_le_85
  · exact c8DdiffRowSq_le_86
  · exact c8DdiffRowSq_le_87
  · exact c8DdiffRowSq_le_88
  · exact c8DdiffRowSq_le_89
  · exact c8DdiffRowSq_le_90
  · exact c8DdiffRowSq_le_91
  · exact c8DdiffRowSq_le_92
  · exact c8DdiffRowSq_le_93
  · exact c8DdiffRowSq_le_94
  · exact c8DdiffRowSq_le_95
  · exact c8DdiffRowSq_le_96
  · exact c8DdiffRowSq_le_97
  · exact c8DdiffRowSq_le_98
  · exact c8DdiffRowSq_le_99
  · exact c8DdiffRowSq_le_100
  · exact c8DdiffRowSq_le_101
  · exact c8DdiffRowSq_le_102
  · exact c8DdiffRowSq_le_103
  · exact c8DdiffRowSq_le_104
  · exact c8DdiffRowSq_le_105
  · exact c8DdiffRowSq_le_106
  · exact c8DdiffRowSq_le_107
  · exact c8DdiffRowSq_le_108
  · exact c8DdiffRowSq_le_109
  · exact c8DdiffRowSq_le_110
  · exact c8DdiffRowSq_le_111
  · exact c8DdiffRowSq_le_112
  · exact c8DdiffRowSq_le_113
  · exact c8DdiffRowSq_le_114
  · exact c8DdiffRowSq_le_115
  · exact c8DdiffRowSq_le_116
  · exact c8DdiffRowSq_le_117
  · exact c8DdiffRowSq_le_118
  · exact c8DdiffRowSq_le_119
  · exact c8DdiffRowSq_le_120
  · exact c8DdiffRowSq_le_121
  · exact c8DdiffRowSq_le_122
  · exact c8DdiffRowSq_le_123
  · exact c8DdiffRowSq_le_124
  · exact c8DdiffRowSq_le_125
  · exact c8DdiffRowSq_le_126
  · exact c8DdiffRowSq_le_127
  · exact c8DdiffRowSq_le_128
  · exact c8DdiffRowSq_le_129
  · exact c8DdiffRowSq_le_130
  · exact c8DdiffRowSq_le_131
  · exact c8DdiffRowSq_le_132
  · exact c8DdiffRowSq_le_133
  · exact c8DdiffRowSq_le_134
  · exact c8DdiffRowSq_le_135
  · exact c8DdiffRowSq_le_136
  · exact c8DdiffRowSq_le_137
  · exact c8DdiffRowSq_le_138
  · exact c8DdiffRowSq_le_139
  · exact c8DdiffRowSq_le_140
  · exact c8DdiffRowSq_le_141
  · exact c8DdiffRowSq_le_142
  · exact c8DdiffRowSq_le_143
  · exact c8DdiffRowSq_le_144
  · exact c8DdiffRowSq_le_145
  · exact c8DdiffRowSq_le_146
  · exact c8DdiffRowSq_le_147
  · exact c8DdiffRowSq_le_148
  · exact c8DdiffRowSq_le_149
  · exact c8DdiffRowSq_le_150
  · exact c8DdiffRowSq_le_151
  · exact c8DdiffRowSq_le_152
  · exact c8DdiffRowSq_le_153
  · exact c8DdiffRowSq_le_154
  · exact c8DdiffRowSq_le_155
  · exact c8DdiffRowSq_le_156
  · exact c8DdiffRowSq_le_157
  · exact c8DdiffRowSq_le_158
  · exact c8DdiffRowSq_le_159
  · exact c8DdiffRowSq_le_160
  · exact c8DdiffRowSq_le_161
  · exact c8DdiffRowSq_le_162
  · exact c8DdiffRowSq_le_163
  · exact c8DdiffRowSq_le_164
  · exact c8DdiffRowSq_le_165
  · exact c8DdiffRowSq_le_166
  · exact c8DdiffRowSq_le_167
  · exact c8DdiffRowSq_le_168
  · exact c8DdiffRowSq_le_169
  · exact c8DdiffRowSq_le_170
  · exact c8DdiffRowSq_le_171
  · exact c8DdiffRowSq_le_172
  · exact c8DdiffRowSq_le_173
  · exact c8DdiffRowSq_le_174
  · exact c8DdiffRowSq_le_175
  · exact c8DdiffRowSq_le_176
  · exact c8DdiffRowSq_le_177
  · exact c8DdiffRowSq_le_178
  · exact c8DdiffRowSq_le_179
  · exact c8DdiffRowSq_le_180
  · exact c8DdiffRowSq_le_181

lemma c8Ddiff_frob_le : frobSq c8Ddiff ≤ 1 / 100000000000000 := by
  have hfrob : frobSq c8Ddiff = ∑ i : Fin 182, c8DdiffRowSq i := rfl
  rw [hfrob]
  calc ∑ i : Fin 182, c8DdiffRowSq i
      ≤ ∑ _i : Fin 182, (1 / 18200000000000000 : ℚ) := by
        apply Finset.sum_le_sum
        intro i _
        exact c8DdiffRowSq_le i
    _ = 1 / 100000000000000 := by
        simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
        norm_num


lemma c8_action_base_err_le (r : Fin 70) :
    ‖(innerSelfAdjoint unitParams).op
        ⟨hermiteMvLp (toF (c8SupportFun r)), hermiteMvLp_mem_domain (c8SupportFun r)⟩ -
      normApproxTerms (c8SupportFun r) (hamTerms (c8SupportFun r))‖ ≤
      (1 / 1000000 : ℝ) := by
  rw [innerSelfAdjoint_hermiteMvLp (c8SupportFun r)]
  have hOK := c8_hamTermLookupOK r
  have hterm : ∀ x ∈ hamTerms (c8SupportFun r),
      (sqrtLookup (termRad (c8SupportFun r) x.1)).isSome = true :=
    fun x hx => List.all_eq_true.mp hOK x hx
  have h := norm_normSumTerms_sub_normApproxTerms_le (c8SupportFun r)
    (hamTerms (c8SupportFun r)) hterm
  calc ‖normSumTerms (c8SupportFun r) (hamTerms (c8SupportFun r)) -
        normApproxTerms (c8SupportFun r) (hamTerms (c8SupportFun r))‖
      ≤ List.sum ((hamTerms (c8SupportFun r)).map
          (fun x => |(x.2 : ℝ)| * ((sqrtErr (termRad (c8SupportFun r) x.1) : ℚ) : ℝ))) := h
    _ = (c8TermErrQ r : ℝ) := by
        rw [list_sum_termErr_eq]
        rfl
    _ ≤ (1 / 1000000 : ℝ) := by
        have hq := c8TermErrQ_le r
        have hq' : (c8TermErrQ r : ℝ) ≤ ((1 / 1000000 : ℚ) : ℝ) := by
          exact_mod_cast hq
        calc (c8TermErrQ r : ℝ) ≤ ((1 / 1000000 : ℚ) : ℝ) := hq'
          _ = (1 / 1000000 : ℝ) := by norm_num

lemma c8_action_col_err_le (r : Fin 70) :
    ‖(innerSelfAdjoint unitParams).op
        ⟨hermiteMvLp (toF (c8SupportFun r)), hermiteMvLp_mem_domain (c8SupportFun r)⟩ -
      c8FullCLM (fun i => toCMat c8BmidQI i r)‖ ≤ (1 / 1000000 : ℝ) := by
  rw [← c8_approx_action_col r]
  exact c8_action_base_err_le r

set_option maxRecDepth 10000 in
lemma c8_H_J_eq_sum (v : Fin 4 → ℂ) :
    (innerSelfAdjoint unitParams).op ⟨c8JCLM v, c8JCLM_mem_domain v⟩ =
      ∑ r : Fin 70, ((toCMat c8V *ᵥ v) (c8SupportRow r)) •
        (innerSelfAdjoint unitParams).op
          ⟨hermiteMvLp (toF (c8SupportFun r)),
            hermiteMvLp_mem_domain (c8SupportFun r)⟩ := by
  let D := (innerSelfAdjoint unitParams).domain
  let e : Fin 70 → D := fun r =>
    ⟨hermiteMvLp (toF (c8SupportFun r)), hermiteMvLp_mem_domain (c8SupportFun r)⟩
  have hD : (⟨c8JCLM v, c8JCLM_mem_domain v⟩ : D) =
      ∑ r : Fin 70, ((toCMat c8V *ᵥ v) (c8SupportRow r)) • e r := by
    apply Subtype.ext
    change c8Jlin v = ((∑ r : Fin 70,
      ((toCMat c8V *ᵥ v) (c8SupportRow r)) • e r : D) : L2d 4)
    rw [c8Jlin_apply]
    simp only [Submodule.coe_sum, Submodule.coe_smul, e]
    apply Finset.sum_congr rfl
    intro r _
    congr 1
    exact congrArg hermiteMvLp (congrFun c8SupportOcc_eq r).symm
  rw [hD, map_sum]
  apply Finset.sum_congr rfl
  intro r _
  rw [map_smul]

lemma c8_mid_eq_sum (v : Fin 4 → ℂ) :
    c8FullCLM (toCMat c8Mmid *ᵥ v) =
      ∑ r : Fin 70, ((toCMat c8V *ᵥ v) (c8SupportRow r)) •
        c8FullCLM (fun i => toCMat c8BmidQI i r) := by
  have hmm : c8Mmid = c8BmidQI * c8Vs := by
    funext i j
    exact c8Mmid_eq_mul i j
  have hmul : toCMat c8Mmid = toCMat c8BmidQI * toCMat c8Vs := by
    rw [hmm]
    exact BookProof.Phi4.MomRankTwo.toCMat_mul c8BmidQI c8Vs
  have hVs : toCMat c8Vs = fun r j => toCMat c8V (c8SupportRow r) j := by
    rfl
  rw [hmul, ← Matrix.mulVec_mulVec]
  have hvec : (toCMat c8BmidQI *ᵥ (toCMat c8Vs *ᵥ v)) =
      ∑ r : Fin 70, ((toCMat c8V *ᵥ v) (c8SupportRow r)) •
        (fun i => toCMat c8BmidQI i r) := by
    ext i
    simp only [Matrix.mulVec, dotProduct, hVs, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    apply Finset.sum_congr rfl
    intro r _
    rw [mul_comm]
  rw [hvec, map_sum]
  apply Finset.sum_congr rfl
  intro r _
  rw [map_smul]

lemma c8Ddiff_toCMat :
    toCMat c8Ddiff = (-Complex.I) • (toCMat c8Mmid - toCMat c8HV) := by
  ext i j
  change BookProof.Phi4.MomRankTwo.toComplex (c8Ddiff i j) =
    -Complex.I * (BookProof.Phi4.MomRankTwo.toComplex (c8Mmid i j) -
      BookProof.Phi4.MomRankTwo.toComplex (c8HV i j))
  unfold c8Ddiff
  rw [map_mul]
  have hneg : BookProof.Phi4.MomRankTwo.toComplex c8NegI = -Complex.I := by
    simp [c8NegI, qi, BookProof.Phi4.MomRankTwo.toComplex]
  rw [hneg]
  simp only [Matrix.sub_apply, map_sub]

lemma c8_H_minus_mid_le (v : Fin 4 → ℂ) :
    ‖(innerSelfAdjoint unitParams).op ⟨c8JCLM v, c8JCLM_mem_domain v⟩ -
      c8FullCLM (toCMat c8Mmid *ᵥ v)‖ ≤ (7 / 25000 : ℝ) * ‖v‖ := by
  let A : Fin 70 → L2d 4 := fun r =>
    (innerSelfAdjoint unitParams).op
      ⟨hermiteMvLp (toF (c8SupportFun r)), hermiteMvLp_mem_domain (c8SupportFun r)⟩
  let B : Fin 70 → L2d 4 := fun r => c8FullCLM (fun i => toCMat c8BmidQI i r)
  let w : Fin 70 → ℂ := fun r => (toCMat c8V *ᵥ v) (c8SupportRow r)
  have hdiff : (innerSelfAdjoint unitParams).op
        ⟨c8JCLM v, c8JCLM_mem_domain v⟩ -
      c8FullCLM (toCMat c8Mmid *ᵥ v) = ∑ r : Fin 70, w r • (A r - B r) := by
    rw [c8_H_J_eq_sum v, c8_mid_eq_sum v]
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro r _
    rw [smul_sub]
  rw [hdiff]
  calc ‖∑ r : Fin 70, w r • (A r - B r)‖
      ≤ ∑ r : Fin 70, ‖w r • (A r - B r)‖ := norm_sum_le _ _
    _ = ∑ r : Fin 70, ‖w r‖ * ‖A r - B r‖ := by
        apply Finset.sum_congr rfl
        intro r _
        rw [norm_smul]
    _ ≤ ∑ r : Fin 70, (4 * ‖v‖) * (1 / 1000000 : ℝ) := by
        apply Finset.sum_le_sum
        intro r _
        apply mul_le_mul
        · exact row_mulVec_le_two (toCMat c8V) c8V_entry_norm_le v (c8SupportRow r)
        · simpa [A, B] using c8_action_col_err_le r
        · exact norm_nonneg _
        · exact mul_nonneg (by norm_num) (norm_nonneg v)
    _ = (7 / 25000 : ℝ) * ‖v‖ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

lemma c8Ddiff_norm_le (v : Fin 4 → ℂ) :
    ‖c8FullCLM (toCMat c8Ddiff *ᵥ v)‖ ≤ (1 / 1000000 : ℝ) * ‖v‖ := by
  have h := hermiteSpanCLM_mulVec_norm_le c8FullOcc c8FullOcc_injective c8Ddiff v
  have hF : (frobSq c8Ddiff : ℝ) ≤ ((1 / 100000000000000 : ℚ) : ℝ) := by
    exact_mod_cast c8Ddiff_frob_le
  have hF' : (frobSq c8Ddiff : ℝ) ≤ 1 / 100000000000000 := by
    calc (frobSq c8Ddiff : ℝ) ≤ ((1 / 100000000000000 : ℚ) : ℝ) := hF
      _ = (1 / 100000000000000 : ℝ) := by norm_num
  have hsqrt : Real.sqrt ((4 : ℝ) * (frobSq c8Ddiff : ℝ)) ≤ 1 / 1000000 := by
    rw [Real.sqrt_le_iff]
    constructor
    · norm_num
    · calc (4 : ℝ) * (frobSq c8Ddiff : ℝ)
          ≤ 4 * (1 / 100000000000000 : ℝ) := by linarith
        _ ≤ (1 / 1000000 : ℝ) ^ 2 := by norm_num
  change ‖hermiteSpanCLM c8FullOcc (toCMat c8Ddiff *ᵥ v)‖ ≤ (1 / 1000000 : ℝ) * ‖v‖
  calc ‖hermiteSpanCLM c8FullOcc (toCMat c8Ddiff *ᵥ v)‖
      ≤ Real.sqrt ((4 : ℝ) * (frobSq c8Ddiff : ℝ)) * ‖v‖ := h
    _ ≤ (1 / 1000000 : ℝ) * ‖v‖ :=
        mul_le_mul_of_nonneg_right hsqrt (norm_nonneg v)

set_option maxRecDepth 10000 in
lemma c8_image_mismatch_le (v : Fin 4 → ℂ) :
    ‖(-Complex.I) • (innerSelfAdjoint unitParams).op
        ⟨c8JCLM v, c8JCLM_mem_domain v⟩ -
      c8FullCLM ((-Complex.I) • (toCMat c8HV *ᵥ v))‖ ≤
      (281 / 1000000 : ℝ) * ‖v‖ := by
  let A := (innerSelfAdjoint unitParams).op ⟨c8JCLM v, c8JCLM_mem_domain v⟩
  let Mid := c8FullCLM (toCMat c8Mmid *ᵥ v)
  let Target := c8FullCLM ((-Complex.I) • (toCMat c8HV *ᵥ v))
  have hsplit : (-Complex.I) • A - Target =
      (-Complex.I) • (A - Mid) + ((-Complex.I) • Mid - Target) := by
    rw [smul_sub]
    abel
  have hsecond : (-Complex.I) • Mid - Target =
      c8FullCLM (toCMat c8Ddiff *ᵥ v) := by
    show (-Complex.I) • c8FullCLM (toCMat c8Mmid *ᵥ v) -
        c8FullCLM ((-Complex.I) • (toCMat c8HV *ᵥ v)) =
      c8FullCLM (toCMat c8Ddiff *ᵥ v)
    rw [← map_smul, ← map_sub]
    congr 1
    rw [c8Ddiff_toCMat, Matrix.smul_mulVec, Matrix.sub_mulVec, smul_sub]
  calc ‖(-Complex.I) • A - Target‖
      = ‖(-Complex.I) • (A - Mid) + ((-Complex.I) • Mid - Target)‖ := by rw [hsplit]
    _ ≤ ‖(-Complex.I) • (A - Mid)‖ + ‖(-Complex.I) • Mid - Target‖ :=
        norm_add_le _ _
    _ = ‖A - Mid‖ + ‖c8FullCLM (toCMat c8Ddiff *ᵥ v)‖ := by
        rw [hsecond, norm_smul]
        have hI : ‖(-Complex.I : ℂ)‖ = 1 := by simp
        rw [hI, one_mul]
    _ ≤ (7 / 25000 : ℝ) * ‖v‖ + (1 / 1000000 : ℝ) * ‖v‖ := by
        apply add_le_add
        · simpa [A, Mid] using c8_H_minus_mid_le v
        · exact c8Ddiff_norm_le v
    _ = (281 / 1000000 : ℝ) * ‖v‖ := by
        rw [← add_mul]
        norm_num

end BookProof.Phi4.LiveMatrix
