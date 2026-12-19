import Mathlib
import BookProof.Phi4.ChapterScalarMehler
import BookProof.Qym.ChapterYangMillsHermite

/-!
# The continuous-momentum parity-even Yang–Mills fibre `ymMomContModel`

`book.tex`'s continuous-momentum QYM fibre at fixed momentum `k ∈ ℝ³` lives on
continuous fields `A_{j,a}` (`j : Fin 3`, `a : Fin Nc`), with `Nc = 3` colours for `SU(2)`
(`3 + 3 * 3 = 12` coordinates) and `Nc = 8` colours for `SU(3)` (`3 + 3 * 8 = 27`
coordinates).  Its one-particle Hamiltonian is

`h_QYM^cont(k, A) = ½ |π|² + ½ |k × A|² + (g² / 8) Σ_{i,a} (ε_{ijk} f_{abc} A_{j,b} A_{k,c})²`,

the parity-even partner of the scalar continuous-momentum model `momContModel`: it keeps
the continuous dispersion `½ |k × A|²` and the non-abelian Simon quartic valley wall, and
drops the imaginary cubic cross term in `|i(k × A) − (g/2)(A × A)|²`.

## What is proved here

* `ymMomContModel` — the model `Model (3 + 3 Nc) (3 Nc) (3 Nc + 3 Nc)` with coordinate
  map `kCoord`/`aCoord`, momentum directions on the `3 Nc` field coordinates, and the
  half-sum-of-squares forms `crossForm` (`k × A`) and `commForm` (`(g/2) ε f A A`);
* `su2MomContModel : Model 12 9 18` and `su3MomContModel : Model 27 24 48` — the concrete
  `SU(2)` and `SU(3)` instances (`su2Fabc = ε`);
* continuous-momentum essential self-adjointness (`ymMomCont_inner_esa`), symmetry and
  non-negativity (`ymMomCont_inner_symmetric`, `ymMomCont_inner_nonneg`), the Friedrichs
  positive extension (`ymMomCont_positive_extension`), the Stone flow
  (`ymMomCont_inner_flow`), and the second-quantized symmetric-Fock ESA
  (`ymMomCont_outer_esa`);
* the **Simon-valley dispersion contrast**: at `k = k₀ e₀`, the spatially irrational
  configuration `A_{0,a} = c`, `A_{j,a} = 0` (`j ≠ 0`) has vanishing potential for every
  `k₀, c` (`ymMomCont_valley_potential_zero`), and a transverse spatially constant field
  `A_{2,a} = c` costs exactly `½ Nc k₀² c²` (`ymMomCont_transverse_potential`), so the
  classical energy is gapless along the continuous momentum direction.  For `SU(2)` a
  genuinely non-abelian constant configuration (`A_{0,0} = A_{1,1} = 1`, `k = 0`) costs
  `½ g²` (`ymMomCont_su2_wall`), the quartic Simon wall (`ccForm` nonzero).

## Honest boundary

The model is the **parity-even** fibre: the real cubic cross term of the full continuous
momentum-packet model is absent, and no discrete momentum lattice is used.  The `99`-coordinate
cubic-derivative model `ymHamiltonian` is a different arena and is not mixed with this
one: no declaration below refers to it.  The continuum limit, the Osterwalder–Schrader
axioms, and the mass gap remain open.
-/

namespace BookProof.YangMillsMomCont

open MvPolynomial
open BookProof.Phi4
open BookProof.YangMillsHermite
open BookProof.HermiteProductCore BookProof.FarisLavine BookProof.YangMillsFriedrichs
open BookProof.EsaClosure BookProof.StoneBridge BookProof.ChapterStoneResolvent

noncomputable section

/-! ## Coordinates of `L²(ℝ³_k × ℝ^{3 Nc}_A)` -/

/-- The continuous momentum coordinate `k_i`. -/
def kCoord (Nc : ℕ) (i : Fin 3) : Fin (3 + 3 * Nc) :=
  finSumFinEquiv (Sum.inl i)

/-- The field coordinate `A_{j,a}`. -/
def aCoord (Nc : ℕ) (j : Fin 3) (a : Fin Nc) : Fin (3 + 3 * Nc) :=
  finSumFinEquiv (Sum.inr (finProdFinEquiv (j, a)))

/-- The `(k × A)` component `(k × A)_{i,a} = Σ_{j,l} ε_{i j l} k_j A_{l,a}`. -/
def crossForm (Nc : ℕ) (i : Fin 3) (a : Fin Nc) : MvPolynomial (Fin (3 + 3 * Nc)) ℂ :=
  ∑ j : Fin 3, ∑ l : Fin 3, ((levi i j l : ℝ) : ℂ) •
    (X (kCoord Nc j) * X (aCoord Nc l a))

/-- The non-abelian magnetic component
`(g/2) Σ_{j,l} ε_{i j l} Σ_{b,c} f_{abc} A_{j,b} A_{l,c}`. -/
def commForm (Nc : ℕ) (g : ℝ) (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) (i : Fin 3)
    (a : Fin Nc) : MvPolynomial (Fin (3 + 3 * Nc)) ℂ :=
  (((g / 2 : ℝ) : ℂ) • ∑ j : Fin 3, ∑ l : Fin 3, ((levi i j l : ℝ) : ℂ) •
    (∑ b : Fin Nc, ∑ c : Fin Nc, ((fabc a b c : ℝ) : ℂ) •
      (X (aCoord Nc j b) * X (aCoord Nc l c))))

/-- The `3 Nc + 3 Nc` forms: the `(k × A)` block first, the commutator block second. -/
def formOf (Nc : ℕ) (g : ℝ) (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ)
    (r : Fin (3 * Nc + 3 * Nc)) : MvPolynomial (Fin (3 + 3 * Nc)) ℂ :=
  match finSumFinEquiv.symm r with
  | Sum.inl q => crossForm Nc (finProdFinEquiv.symm q).1 (finProdFinEquiv.symm q).2
  | Sum.inr q => commForm Nc g fabc (finProdFinEquiv.symm q).1 (finProdFinEquiv.symm q).2

/-! ## Real coefficients and the model -/

theorem realCoeff_crossForm (Nc : ℕ) (i : Fin 3) (a : Fin Nc) :
    RealCoeff (crossForm Nc i a) := by
  unfold crossForm
  refine RealCoeff.sum (s := Finset.univ) fun j _ =>
    RealCoeff.sum (s := Finset.univ) fun l _ => ?_
  refine RealCoeff.smul ?_
  exact (realCoeff_X _).mul (realCoeff_X _)

theorem realCoeff_commForm (Nc : ℕ) (g : ℝ) (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ)
    (i : Fin 3) (a : Fin Nc) : RealCoeff (commForm Nc g fabc i a) := by
  unfold commForm
  refine RealCoeff.smul ?_
  refine RealCoeff.sum (s := Finset.univ) fun j _ =>
    RealCoeff.sum (s := Finset.univ) fun l _ => ?_
  refine RealCoeff.smul ?_
  refine RealCoeff.sum (s := Finset.univ) fun b _ =>
    RealCoeff.sum (s := Finset.univ) fun c _ => ?_
  refine RealCoeff.smul ?_
  exact (realCoeff_X _).mul (realCoeff_X _)

theorem realCoeff_formOf (Nc : ℕ) (g : ℝ) (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ)
    (r : Fin (3 * Nc + 3 * Nc)) : RealCoeff (formOf Nc g fabc r) := by
  unfold formOf
  split
  · exact realCoeff_crossForm _ _ _
  · exact realCoeff_commForm _ _ _ _ _

theorem momentumMap_injective (Nc : ℕ) :
    Function.Injective (fun p : Fin (3 * Nc) =>
      aCoord Nc (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2) := by
  intro p q h
  unfold aCoord at h
  have h1 := finSumFinEquiv.injective h
  have h2 := Sum.inr.inj h1
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h2
  exact h2

/-- **The continuous-momentum parity-even Yang–Mills fibre**
on `L²(ℝ³_k × ℝ^{3 Nc}_A)`. -/
def ymMomContModel (Nc : ℕ) (g : ℝ) (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) :
    Model (3 + 3 * Nc) (3 * Nc) (3 * Nc + 3 * Nc) where
  momentum p := aCoord Nc (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2
  distinct := momentumMap_injective Nc
  form := formOf Nc g fabc
  real_form := realCoeff_formOf Nc g fabc

/-- The `SU(2)` structure constants `ε_{abc}` used for `su2Fabc`. -/
def su2Fabc (a b c : Fin 3) : ℝ := levi a b c

/-- The concrete `SU(2)` fibre: `12` coordinates `(k, A_{j,a})`. -/
def su2MomContModel (g : ℝ) : Model 12 9 18 :=
  ymMomContModel 3 g su2Fabc

/-- The concrete `SU(3)` fibre: `27` coordinates `(k, A_{j,a})`. -/
def su3MomContModel (g : ℝ) (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) : Model 27 24 48 :=
  ymMomContModel 8 g fabc

/-! ## Continuous-momentum ESA and Friedrichs/Stone flow -/

/-- The inner Hamiltonian of the continuous-momentum fibre is essentially self-adjoint on
the Gauss-polynomial core of `L²(ℝ³_k × ℝ^{3 Nc}_A)`. -/
theorem ymMomCont_inner_esa (Nc : ℕ) (g : ℝ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) :
    EssentiallySelfAdjointOn (polyGaussCore (d := 3 + 3 * Nc))
      (ymMomContModel Nc g fabc).innerHam :=
  Model.inner_esa _

theorem ymMomCont_inner_symmetric (Nc : ℕ) (g : ℝ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) :
    SymmetricOn (polyGaussCore (d := 3 + 3 * Nc)) (ymMomContModel Nc g fabc).innerHam :=
  Model.symmetric _

theorem ymMomCont_inner_nonneg (Nc : ℕ) (g : ℝ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) (x : polyGaussCore (d := 3 + 3 * Nc)) :
    0 ≤ quadForm (ymMomContModel Nc g fabc).innerHam x :=
  Model.nonneg _ x

theorem ymMomCont_positive_extension (Nc : ℕ) (g : ℝ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) :
    ∃ (D : Submodule ℂ (L2d (3 + 3 * Nc)))
      (A : D →ₗ[ℂ] L2d (3 + 3 * Nc)),
      IsPositiveSelfAdjointExtension (ymMomContModel Nc g fabc).innerHam A :=
  Model.positive_extension _

theorem ymMomCont_inner_flow (Nc : ℕ) (g : ℝ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) :
    ∃ (T : UnboundedSelfAdjoint (L2d (3 + 3 * Nc)))
      (U : ℝ → (L2d (3 + 3 * Nc) →L[ℂ] L2d (3 + 3 * Nc))),
      IsSelfAdjointExtension (ymMomContModel Nc g fabc).innerHam T.op ∧
        IsStoneFlow T U :=
  Model.inner_flow _

theorem ymMomCont_outer_esa (Nc : ℕ) (g : ℝ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) :
    EssentiallySelfAdjointOn _ (ymMomContModel Nc g fabc).outerHam :=
  Model.outer_esa _

/-- The concrete `12`-coordinate `SU(2)` fibre is essentially self-adjoint. -/
theorem su2MomCont_inner_esa (g : ℝ) :
    EssentiallySelfAdjointOn (polyGaussCore (d := 12)) (su2MomContModel g).innerHam :=
  ymMomCont_inner_esa 3 g su2Fabc

/-- The concrete `27`-coordinate `SU(3)` fibre is essentially self-adjoint. -/
theorem su3MomCont_inner_esa (g : ℝ) (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) :
    EssentiallySelfAdjointOn (polyGaussCore (d := 27)) (su3MomContModel g fabc).innerHam :=
  ymMomCont_inner_esa 8 g fabc

/-! ## Classical potential and the Simon-valley dispersion contrast -/

/-- The sum of the squares of the `3 Nc + 3 Nc` forms. -/
def formSum (Nc : ℕ) (g : ℝ) (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) :
    MvPolynomial (Fin (3 + 3 * Nc)) ℂ :=
  ∑ r : Fin (3 * Nc + 3 * Nc), formOf Nc g fabc r ^ 2

/-- The potential part `½ Σ_r form_r²` of the classical symbol. -/
def potentialOf (Nc : ℕ) (g : ℝ) (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) :
    MvPolynomial (Fin (3 + 3 * Nc)) ℂ :=
  ((1 / 2 : ℝ) : ℂ) • formSum Nc g fabc

/-- Evaluation of a polynomial at a real configuration, in `ℂ`. -/
def evalR {d : ℕ} (p : MvPolynomial (Fin d) ℂ) (x : Fin d → ℝ) : ℂ :=
  MvPolynomial.eval (fun i => ((x i : ℝ) : ℂ)) p

/-- A configuration specified by its momentum `k` and field `A`. -/
def pointOf (Nc : ℕ) (k : Fin 3 → ℝ) (A : Fin 3 → Fin Nc → ℝ) :
    Fin (3 + 3 * Nc) → ℝ :=
  fun idx =>
    match finSumFinEquiv.symm idx with
    | Sum.inl i => k i
    | Sum.inr q => A (finProdFinEquiv.symm q).1 (finProdFinEquiv.symm q).2

@[simp] theorem pointOf_kCoord (Nc : ℕ) (k : Fin 3 → ℝ)
    (A : Fin 3 → Fin Nc → ℝ) (i : Fin 3) :
    pointOf Nc k A (kCoord Nc i) = k i := by
  simp [pointOf, kCoord]

@[simp] theorem pointOf_aCoord (Nc : ℕ) (k : Fin 3 → ℝ)
    (A : Fin 3 → Fin Nc → ℝ) (j : Fin 3) (a : Fin Nc) :
    pointOf Nc k A (aCoord Nc j a) = A j a := by
  simp [pointOf, aCoord]

/-- The Levi-Civita symbol vanishes when the last two indices coincide. -/
theorem levi_eq_zero_of_snd_thd_eq (i j : Fin 3) : levi i j j = 0 := by
  fin_cases j <;> simp [levi]

theorem evalR_crossForm_point (Nc : ℕ) (i : Fin 3) (a : Fin Nc)
    (k : Fin 3 → ℝ) (A : Fin 3 → Fin Nc → ℝ) :
    evalR (crossForm Nc i a) (pointOf Nc k A) =
      ∑ j : Fin 3, ∑ l : Fin 3, ((levi i j l : ℝ) : ℂ) *
        (((k j : ℝ) : ℂ) * ((A l a : ℝ) : ℂ)) := by
  simp only [evalR, crossForm, map_sum, map_mul, MvPolynomial.eval_C,
    MvPolynomial.eval_X, pointOf_kCoord, pointOf_aCoord, smul_eq_C_mul]

theorem evalR_commForm_point (Nc : ℕ) (g : ℝ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) (i : Fin 3) (a : Fin Nc)
    (k : Fin 3 → ℝ) (A : Fin 3 → Fin Nc → ℝ) :
    evalR (commForm Nc g fabc i a) (pointOf Nc k A) =
      ((g / 2 : ℝ) : ℂ) *
        ∑ j : Fin 3, ∑ l : Fin 3, ((levi i j l : ℝ) : ℂ) *
          (∑ b : Fin Nc, ∑ c : Fin Nc, ((fabc a b c : ℝ) : ℂ) *
            (((A j b : ℝ) : ℂ) * ((A l c : ℝ) : ℂ))) := by
  simp only [evalR, commForm, map_sum, map_mul, MvPolynomial.eval_C,
    MvPolynomial.eval_X, pointOf_aCoord, smul_eq_C_mul]

theorem evalR_formSum (Nc : ℕ) (g : ℝ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) (x : Fin (3 + 3 * Nc) → ℝ) :
    evalR (formSum Nc g fabc) x =
      ∑ i : Fin 3, ∑ a : Fin Nc,
        (evalR (crossForm Nc i a) x ^ 2 +
          (evalR (commForm Nc g fabc i a) x) ^ 2) := by
  unfold formSum
  simp only [evalR, map_sum, map_pow, Finset.sum_add_distrib]
  rw [← Equiv.sum_comp finSumFinEquiv]
  rw [Fintype.sum_sum_type]
  congr 1
  · rw [← Equiv.sum_comp finProdFinEquiv]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => ?_
    simp only [formOf, Equiv.symm_apply_apply]
  · rw [← Equiv.sum_comp finProdFinEquiv]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => ?_
    simp only [formOf, Equiv.symm_apply_apply]

/-- The half-sum-of-squares potential evaluates to the sum of the `(k × A)` and
commutator form squares. -/
theorem evalR_potential (Nc : ℕ) (g : ℝ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) (x : Fin (3 + 3 * Nc) → ℝ) :
    evalR (potentialOf Nc g fabc) x =
      ((1 / 2 : ℝ) : ℂ) *
        ∑ i : Fin 3, ∑ a : Fin Nc,
          (evalR (crossForm Nc i a) x ^ 2 +
            (evalR (commForm Nc g fabc i a) x) ^ 2) := by
  unfold potentialOf
  rw [smul_eq_C_mul]
  have h : evalR (C (((1 / 2 : ℝ) : ℂ)) * formSum Nc g fabc) x =
      ((1 / 2 : ℝ) : ℂ) * evalR (formSum Nc g fabc) x := by
    simp [evalR, map_mul]
  rw [h, evalR_formSum]

/-- The valley configuration: momentum along `e₀` and a field constant in space and
colour along the `0`-th spatial direction. -/
def valleyPoint (Nc : ℕ) (k₀ c : ℝ) : Fin (3 + 3 * Nc) → ℝ :=
  pointOf Nc (fun i => if i = 0 then k₀ else 0)
    (fun j _ => if j = 0 then c else 0)

/-- The transverse configuration: momentum along `e₀` and a field in the orthogonal
spatial direction `e₂`, constant in colour. -/
def transversePoint (Nc : ℕ) (k₀ c : ℝ) : Fin (3 + 3 * Nc) → ℝ :=
  pointOf Nc (fun i => if i = 0 then k₀ else 0)
    (fun j _ => if j = 2 then c else 0)

/-- A non-abelian constant configuration: `A_{0,a₁} = A_{1,a₂} = 1` at zero momentum. -/
def nonAbelianPoint (Nc : ℕ) (a₁ a₂ : Fin Nc) : Fin (3 + 3 * Nc) → ℝ :=
  pointOf Nc (fun _ => 0)
    (fun j a => if j = 0 ∧ a = a₁ then 1 else if j = 1 ∧ a = a₂ then 1 else 0)

theorem evalR_crossForm_valley (Nc : ℕ) (i : Fin 3) (a : Fin Nc) (k₀ c : ℝ) :
    evalR (crossForm Nc i a) (valleyPoint Nc k₀ c) = 0 := by
  rw [valleyPoint, evalR_crossForm_point]
  simp [Fin.sum_univ_three, levi_eq_zero_of_snd_thd_eq]

theorem evalR_commForm_valley (Nc : ℕ) (g : ℝ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) (i : Fin 3) (a : Fin Nc) (k₀ c : ℝ) :
    evalR (commForm Nc g fabc i a) (valleyPoint Nc k₀ c) = 0 := by
  rw [valleyPoint, evalR_commForm_point]
  simp [Fin.sum_univ_three, levi_eq_zero_of_snd_thd_eq]

/-- **The continuous valley is flat**: the valley configuration has zero classical
potential for every momentum scale `k₀` and every amplitude `c`. -/
theorem ymMomCont_valley_potential_zero (Nc : ℕ) (g : ℝ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) (k₀ c : ℝ) :
    evalR (potentialOf Nc g fabc) (valleyPoint Nc k₀ c) = 0 := by
  rw [evalR_potential]
  simp [evalR_crossForm_valley, evalR_commForm_valley]

theorem evalR_crossForm_transverse (Nc : ℕ) (i : Fin 3) (a : Fin Nc) (k₀ c : ℝ) :
    evalR (crossForm Nc i a) (transversePoint Nc k₀ c) =
      ((levi i 0 2 : ℝ) : ℂ) * (((k₀ * c : ℝ)) : ℂ) := by
  rw [transversePoint, evalR_crossForm_point]
  simp [Fin.sum_univ_three]

theorem evalR_commForm_transverse (Nc : ℕ) (g : ℝ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) (i : Fin 3) (a : Fin Nc) (k₀ c : ℝ) :
    evalR (commForm Nc g fabc i a) (transversePoint Nc k₀ c) = 0 := by
  rw [transversePoint, evalR_commForm_point]
  simp [Fin.sum_univ_three, levi_eq_zero_of_snd_thd_eq]

/-- **Continuous dispersion along the transverse branch**: the spatially constant
`e₂` field with momentum `k₀ e₀` has potential exactly `½ Nc k₀² c²`. -/
theorem ymMomCont_transverse_potential (Nc : ℕ) (g : ℝ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) (k₀ c : ℝ) :
    evalR (potentialOf Nc g fabc) (transversePoint Nc k₀ c) =
      (((Nc : ℝ) * k₀ ^ 2 * c ^ 2 / 2 : ℝ) : ℂ) := by
  rw [evalR_potential]
  simp only [evalR_crossForm_transverse, evalR_commForm_transverse,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [Fin.sum_univ_three]
  norm_num [levi]
  ring

/-- **The non-abelian Simon wall** (`SU(2)`): at zero momentum the constant
configuration `A_{0,0} = A_{1,1} = 1` costs exactly `½ g²`. -/
theorem ymMomCont_su2_wall (g : ℝ) :
    evalR (potentialOf 3 g su2Fabc) (nonAbelianPoint 3 0 1) =
      ((g ^ 2 / 2 : ℝ) : ℂ) := by
  rw [evalR_potential]
  simp only [evalR_crossForm_point, evalR_commForm_point, nonAbelianPoint]
  simp [Fin.sum_univ_three, su2Fabc, levi]
  ring

end

end BookProof.YangMillsMomCont
