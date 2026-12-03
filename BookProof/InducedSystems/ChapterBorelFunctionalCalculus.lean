import Mathlib
import BookProof.InducedSystems.ChapterSpectralPvmGeneral
import BookProof.ChapterLinftyMultiplication

/-!
# The Borel functional calculus of a normal operator, from its spectral PVM

`BookProof.InducedSystems.ChapterSpectralPvmGeneral` assembles the spectral
projection-valued measure `spectralPvmGeneral T hT : Pvm (spectrum ℂ T) H` of an
arbitrary normal bounded operator, out of one multiplication PVM on each cyclic
summand.  This chapter puts the **bounded Borel functional calculus** on top of it.

The calculus is built in the model, where the operator attached to a bounded Borel
function `f : spectrum ℂ T → ℂ` is *multiplication by `f`* on every cyclic summand:

* `pieceOp` — on the summand of a vector `ψ` it is `U ψ ∘ M_f ∘ U ψ⁻¹`, the
  multiplication operator `multOp` of `BookProof.ChapterLinftyMultiplication`
  conjugated by the unitary of the summand;
* `directSumBorelFun`, `directSumBorelCLM` — the coordinatewise operator on the
  `ℓ²`-sum of the summands, with the `L∞` bound `‖f‖_∞ ≤ C` as its operator-norm
  bound (`norm_directSumBorelFun_le`);
* `borelCalculus` — the operator on `H`, obtained by transporting along
  `spectralDecompEquiv`, with `‖borelCalculus f‖ ≤ C` (`norm_borelCalculus_le`).

The construction is carried out for a function that is *measurable* with a uniform
bound `‖f x‖ ≤ C` on the spectrum: that is what makes `f` essentially bounded for
every piece measure (`memLp_spectralMeasure`) and what makes the `L∞` norm of each
piece a number `≤ C` (`eLpNorm_toReal_le`).

The calculus is then shown to be well behaved as an algebra of symbols:

* `borelCalculus_conj_adjoint` — **`*`-homomorphism**: conjugating the symbol gives
  the adjoint of the operator (`pieceOp_star_inner` through
  `multOp_inner_adjoint`, then the direct sum and the transport);
* `borelCalculus_eq_zero_of_ae_zero` — **null supports**: on each cyclic summand
  `multOp_eq_zero_iff` turns `f = 0` almost everywhere into the zero operator, so
  a symbol vanishing a.e. for every piece measure gives the zero operator;
* `borelCalculus_quadratic_cfc` — **the quadratic form is the integral of the
  symbol** on a continuous symbol: `⟪x, g(T)x⟫ = ∫ g dμ_x`
  (`integral_spectralMeasure`).

Section 11 removes the continuity hypothesis on the symbol.  The scalar measure
of the assembled PVM is computed on the cyclic decomposition
(`pvmMeasure_spectralPvmGeneral`), the born measure of the multiplication PVM
(`pvmMeasure_mulPvm`) gives the quadratic form on each cyclic summand for an
arbitrary bounded measurable symbol (`integral_pvmMeasure_cyclicPvm`), and the
pieces are summed with `Measure.sum`.  This yields:

* `integral_pvmMeasure_spectralPvmGeneral` — **the general quadratic form**:
  `⟪x, (∫ f dP) x⟫ = ∫ f d(pvmMeasure P x)` for every bounded measurable
  symbol, not only a continuous one;
* `pvmMeasure_spectralPvmGeneral_eq_spectralMeasure` — the scalar measure of the
  assembled PVM **is** the spectral measure of the vector (two finite measures on
a compact space that agree on bounded continuous functions);
* `integral_pvmMeasure_eq_integral_spectralMeasure` — **the integral form** of
  the spectral theorem on continuous symbols, and
  `integral_pvmMeasure_eq_integral_spectralMeasure_of_measurable` the same for an
  arbitrary bounded measurable symbol;
* `borelCalculus_eq_zero_iff` — **faithfulness**: the calculus vanishes exactly
  when the symbol vanishes almost everywhere for every piece measure;
* `borelCalculus_eq_iff` — **equality in the range**: two bounded measurable
  symbols give the same operator exactly when they agree almost everywhere for
  every piece measure (the global range equality, transported from
  `multOp_eq_iff` through the direct-sum decomposition);
* `borelCalculus_eq_iff_independent` — the same range equality when the two
  symbols carry **independent bounds**, which is how it is usually applied: the
  bound is an estimate, not part of the symbol, and only the `MemLp` facts enter
  `multOp_eq_iff`.

Section 12 shows that on an indicator the multiplication is the **projection**
(`multOp_indicator_eq_mulProj`, `multOp 1_E = mulProj μ E`, and
`memLp_indicator_one` for the symbol), so the identity holds on each cyclic
summand (`pieceOp_indicator_eq_cyclicPvm`), not only on `H`.  Section 13 closes
the other direction: on the **indicator** of a measurable set
the calculus *is* the projection of the PVM,
`borelCalculus (1_E) = (spectralPvmGeneral T hT).p E`
(`borelCalculus_indicator_eq_p`), in quadratic form
(`borelCalculus_indicator_inner`) and with self-adjointness
(`borelCalculus_indicator_adjoint`) as the two steps.  So the resolution of the
identity of `T` is the calculus of its indicator symbols.

Section 14 then *derives* the two laws the PVM axioms state for its projections
from the algebra of the calculus instead of assuming them: on indicator symbols
`borelCalculus_mul` becomes `borelCalculus_indicator_mul`
(`1_E(T) 1_F(T) = 1_{E∩F}(T)`), so `pvm_indicator_mul` is the PVM's
multiplicativity on intersections `P(E) P(F) = P(E ∩ F)`; and the calculus's
indicator operators are strongly countably additive
(`borelCalculus_indicator_hasSum`, the PVM's `Pvm.hasSum` read through §13).

Everything is `sorry`-free and uses only the standard axioms.
-/

open MeasureTheory
open scoped InnerProductSpace

namespace BookProof.ChapterBorelFunctionalCalculus

open BookProof.ChapterAbelianGelfandModel
open BookProof.ChapterCyclicDecomposition
open BookProof.ChapterCyclicDirectSum
open BookProof.ChapterPvmMeasure
open BookProof.ChapterSpectralDirectSum
open BookProof.ChapterSpectralMultiplication
open BookProof.ChapterSpectralPvm
open BookProof.ChapterSpectralPvmGeneral
open BookProof.ChapterLinftyMultiplication

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (T : H →L[ℂ] H) (hT : IsStarNormal T)

/-! ## 1. The bounded Borel functions are `L∞` for every piece measure -/

section Bounded

variable {C : ℝ} {f : spectrum ℂ T → ℂ}

/-- A measurable function with a uniform bound is essentially bounded for the
spectral measure of every vector. -/
theorem memLp_spectralMeasure (C : ℝ) (hf : Measurable f) (hb : ∀ x, ‖f x‖ ≤ C)
    (ψ : H) : MemLp f ⊤ (spectralMeasure T hT ψ) :=
  memLp_top_of_bound hf.aestronglyMeasurable C (Filter.Eventually.of_forall hb)

/-- The `L∞` norm of such a function for a piece measure is at most `C`. -/
theorem eLpNorm_toReal_le (hb : ∀ x, ‖f x‖ ≤ C) (hC : 0 ≤ C)
    (ψ : H) : (eLpNorm f ⊤ (spectralMeasure T hT ψ)).toReal ≤ C := by
  rw [eLpNorm_exponent_top]
  have h := ENNReal.toReal_mono ENNReal.ofReal_lt_top.ne
    (eLpNormEssSup_le_of_ae_bound (μ := spectralMeasure T hT ψ) (f := f) (C := C)
      (Filter.Eventually.of_forall hb))
  rwa [ENNReal.toReal_ofReal hC] at h

end Bounded

/-! ## 2. The piecewise operator: multiplication by `f` on one cyclic summand -/

section Piece

variable {S : Set H} {C : ℝ} {f : spectrum ℂ T → ℂ}

/-- The operator of a cyclic summand: multiplication by `f` on `L²(μ)`, conjugated
by the unitary of the summand. -/
noncomputable def pieceOp (hf : Measurable f) (C : ℝ) (hb : ∀ x, ‖f x‖ ≤ C)
    (ψ : S) : Piece T hT S ψ →L[ℂ] Piece T hT S ψ :=
  (cyclicUnitary T hT (ψ : H)).toLinearIsometry.toContinuousLinearMap.comp
    ((multOp f (memLp_spectralMeasure T hT C hf hb (ψ : H))).comp
      (cyclicUnitary T hT (ψ : H)).symm.toLinearIsometry.toContinuousLinearMap)

/-- The piecewise operator is a contraction up to `C`. -/
theorem norm_pieceOp_apply_le (hf : Measurable f) (C : ℝ) (hC : 0 ≤ C)
    (hb : ∀ x, ‖f x‖ ≤ C) (ψ : S) (v : Piece T hT S ψ) :
    ‖pieceOp T hT hf C hb ψ v‖ ≤ C * ‖v‖ := by
  have h1 : pieceOp T hT hf C hb ψ v
      = (cyclicUnitary T hT (ψ : H))
          ((multOp f (memLp_spectralMeasure T hT C hf hb (ψ : H)))
            ((cyclicUnitary T hT (ψ : H)).symm v)) := rfl
  rw [h1, LinearIsometryEquiv.norm_map]
  calc ‖multOp f (memLp_spectralMeasure T hT C hf hb (ψ : H))
        ((cyclicUnitary T hT (ψ : H)).symm v)‖
      ≤ ‖multOp f (memLp_spectralMeasure T hT C hf hb (ψ : H))‖
          * ‖(cyclicUnitary T hT (ψ : H)).symm v‖ :=
        (multOp f _).le_opNorm _
    _ ≤ (eLpNorm f ⊤ (spectralMeasure T hT (ψ : H))).toReal * ‖v‖ := by
        refine mul_le_mul (norm_multOp_le f _) ?_ (norm_nonneg _)
          ENNReal.toReal_nonneg
        rw [LinearIsometryEquiv.norm_map]
    _ ≤ C * ‖v‖ :=
        mul_le_mul_of_nonneg_right (eLpNorm_toReal_le T hT hb hC (ψ : H))
          (norm_nonneg v)

end Piece

/-! ## 3. The direct sum: the coordinatewise operator on the `ℓ²`-sum -/

section DirectSum

variable {S : Set H} {C : ℝ} {f : spectrum ℂ T → ℂ}

/-- The coordinatewise operator `u ↦ (M_f on each summand)` on the `ℓ²`-sum. -/
noncomputable def directSumBorelFun (hf : Measurable f) (C : ℝ) (hC : 0 ≤ C)
    (hb : ∀ x, ‖f x‖ ≤ C) (u : lp (Piece T hT S) 2) : lp (Piece T hT S) 2 :=
  ⟨fun ψ => pieceOp T hT hf C hb ψ (u ψ), by
    refine memℓp_gen (p := 2) ?_
    have hu : Summable fun ψ : S => ‖u ψ‖ ^ 2 := summable_norm_sq_of_mem_lp T hT u
    refine Summable.of_nonneg_of_le (fun ψ => by positivity) (fun ψ => ?_)
      (hu.mul_left (C ^ 2))
    rw [show (2 : ENNReal).toReal = 2 by norm_num, Real.rpow_ofNat]
    calc ‖pieceOp T hT hf C hb ψ (u ψ)‖ ^ 2
        ≤ (C * ‖u ψ‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (norm_pieceOp_apply_le T hT hf C hC hb ψ (u ψ)) 2
      _ = C ^ 2 * ‖u ψ‖ ^ 2 := mul_pow C _ 2⟩

@[simp] theorem directSumBorelFun_apply (hf : Measurable f) (C : ℝ) (hC : 0 ≤ C)
    (hb : ∀ x, ‖f x‖ ≤ C) (u : lp (Piece T hT S) 2) (ψ : S) :
    (↑(directSumBorelFun T hT hf C hC hb u) : ∀ ψ, Piece T hT S ψ) ψ
      = pieceOp T hT hf C hb ψ (u ψ) := rfl

/-- The coordinatewise operator is a contraction up to `C`. -/
theorem norm_directSumBorelFun_le (hf : Measurable f) (C : ℝ) (hC : 0 ≤ C)
    (hb : ∀ x, ‖f x‖ ≤ C) (u : lp (Piece T hT S) 2) :
    ‖directSumBorelFun T hT hf C hC hb u‖ ≤ C * ‖u‖ := by
  have hu : Summable fun ψ : S => ‖u ψ‖ ^ 2 := summable_norm_sq_of_mem_lp T hT u
  have hexp : (2 : ENNReal).toReal = 2 := by norm_num
  have hb' : Summable fun ψ : S =>
      ‖pieceOp T hT hf C hb ψ (u ψ)‖ ^ (2 : ENNReal).toReal := by
    refine Summable.of_nonneg_of_le (fun ψ => by positivity) (fun ψ => ?_)
      (hu.mul_left (C ^ 2))
    rw [hexp, Real.rpow_ofNat]
    exact (pow_le_pow_left₀ (norm_nonneg _)
      (norm_pieceOp_apply_le T hT hf C hC hb ψ (u ψ)) 2).trans_eq (mul_pow C _ 2)
  have hnorm : ‖directSumBorelFun T hT hf C hC hb u‖ ^ 2
      = ∑' ψ : S, ‖pieceOp T hT hf C hb ψ (u ψ)‖ ^ 2 := by
    have hp : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
    have h := lp.norm_rpow_eq_tsum (p := 2) hp
      (directSumBorelFun T hT hf C hC hb u)
    rw [hexp, Real.rpow_ofNat] at h
    refine h.trans (tsum_congr fun ψ => ?_)
    rw [Real.rpow_ofNat, directSumBorelFun_apply]
  have hunorm : ‖u‖ ^ 2 = ∑' ψ : S, ‖u ψ‖ ^ 2 := by
    have hp : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
    have h := lp.hasSum_norm (p := 2) hp u
    rw [hexp, Real.rpow_ofNat] at h
    refine h.tsum_eq.symm.trans (tsum_congr fun ψ => ?_)
    rw [Real.rpow_ofNat]
  have hle : ∑' ψ : S, ‖pieceOp T hT hf C hb ψ (u ψ)‖ ^ 2
      ≤ ∑' ψ : S, C ^ 2 * ‖u ψ‖ ^ 2 := by
    have hle' : ∑' ψ : S, ‖pieceOp T hT hf C hb ψ (u ψ)‖ ^ (2 : ENNReal).toReal
        ≤ ∑' ψ : S, C ^ 2 * ‖u ψ‖ ^ 2 :=
      Summable.tsum_le_tsum (fun ψ => by
        rw [hexp, Real.rpow_ofNat]
        calc ‖pieceOp T hT hf C hb ψ (u ψ)‖ ^ 2
            ≤ (C * ‖u ψ‖) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _)
                (norm_pieceOp_apply_le T hT hf C hC hb ψ (u ψ)) 2
          _ = C ^ 2 * ‖u ψ‖ ^ 2 := mul_pow C _ 2) hb' (hu.mul_left (C ^ 2))
    simpa only [hexp, Real.rpow_ofNat] using hle'
  have hC2 : ‖directSumBorelFun T hT hf C hC hb u‖ ^ 2 ≤ (C * ‖u‖) ^ 2 := by
    rw [hnorm]
    calc ∑' ψ : S, ‖pieceOp T hT hf C hb ψ (u ψ)‖ ^ 2
        ≤ ∑' ψ : S, C ^ 2 * ‖u ψ‖ ^ 2 := hle
      _ = C ^ 2 * ∑' ψ : S, ‖u ψ‖ ^ 2 := tsum_mul_left
      _ = C ^ 2 * ‖u‖ ^ 2 := by rw [hunorm]
      _ = (C * ‖u‖) ^ 2 := (mul_pow C _ 2).symm
  rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (mul_nonneg hC (norm_nonneg u))]
  exact Real.sqrt_le_sqrt hC2

end DirectSum

/-! ## 4. The operator on the whole space -/

section Calculus

variable {C : ℝ} {f : spectrum ℂ T → ℂ}

/-- The coordinatewise operator as a continuous linear map. -/
noncomputable def directSumBorelCLM (hf : Measurable f) (C : ℝ) (hC : 0 ≤ C)
    (hb : ∀ x, ‖f x‖ ≤ C) :
    lp (Piece T hT (cyclicDecompSet T hT)) 2 →L[ℂ]
      lp (Piece T hT (cyclicDecompSet T hT)) 2 :=
  LinearMap.mkContinuous
    { toFun := directSumBorelFun T hT hf C hC hb
      map_add' := by
        intro u v
        refine lp.ext (funext fun ψ => ?_)
        simp only [lp.coeFn_add, Pi.add_apply, directSumBorelFun_apply]
        exact map_add (pieceOp T hT hf C hb ψ) (u ψ) (v ψ)
      map_smul' := by
        intro c u
        refine lp.ext (funext fun ψ => ?_)
        simp only [lp.coeFn_smul, Pi.smul_apply, directSumBorelFun_apply]
        exact map_smul (pieceOp T hT hf C hb ψ) c (u ψ) }
    C fun u => norm_directSumBorelFun_le T hT hf C hC hb u

theorem directSumBorelCLM_apply (hf : Measurable f) (C : ℝ) (hC : 0 ≤ C)
    (hb : ∀ x, ‖f x‖ ≤ C) (u : lp (Piece T hT (cyclicDecompSet T hT)) 2) :
    directSumBorelCLM T hT hf C hC hb u = directSumBorelFun T hT hf C hC hb u :=
  LinearMap.mkContinuous_apply _ _ _ u

theorem norm_directSumBorelCLM_le (hf : Measurable f) (C : ℝ) (hC : 0 ≤ C)
    (hb : ∀ x, ‖f x‖ ≤ C) : ‖directSumBorelCLM T hT hf C hC hb‖ ≤ C :=
  LinearMap.mkContinuous_norm_le _ hC
    fun u => norm_directSumBorelFun_le T hT hf C hC hb u

/-- **The Borel functional calculus**: multiplication by `f` on each cyclic summand,
transported back to `H`. -/
noncomputable def borelCalculus (hf : Measurable f) (C : ℝ) (hC : 0 ≤ C)
    (hb : ∀ x, ‖f x‖ ≤ C) : H →L[ℂ] H :=
  (spectralDecompEquiv T hT).symm.toLinearIsometry.toContinuousLinearMap.comp
    ((directSumBorelCLM T hT hf C hC hb).comp
      (spectralDecompEquiv T hT).toLinearIsometry.toContinuousLinearMap)

/-- The calculus is bounded by `C` in operator norm. -/
theorem norm_borelCalculus_le (hf : Measurable f) (C : ℝ) (hC : 0 ≤ C)
    (hb : ∀ x, ‖f x‖ ≤ C) : ‖borelCalculus T hT hf C hC hb‖ ≤ C := by
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun v => ?_
  simp only [borelCalculus, ContinuousLinearMap.comp_apply,
    LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry]
  rw [LinearIsometryEquiv.norm_map]
  calc ‖directSumBorelCLM T hT hf C hC hb (spectralDecompEquiv T hT v)‖
      ≤ ‖directSumBorelCLM T hT hf C hC hb‖ * ‖spectralDecompEquiv T hT v‖ :=
        (directSumBorelCLM T hT hf C hC hb).le_opNorm _
    _ ≤ C * ‖v‖ := by
        refine mul_le_mul (norm_directSumBorelCLM_le T hT hf C hC hb) ?_
          (norm_nonneg _) hC
        rw [LinearIsometryEquiv.norm_map]

end Calculus

/-! ## 5. The calculus is unital and multiplicative -/

section Algebra

variable {S : Set H}

/-- Multiplication by `1` fixes every vector of a cyclic summand. -/
theorem pieceOp_one_apply (ψ : S) (v : Piece T hT S ψ) :
    pieceOp T hT (f := fun _ => (1 : ℂ)) measurable_const 1 (fun _ => by simp) ψ v = v := by
  refine Subtype.ext ?_
  change ((cyclicUnitary T hT (ψ : H))
      ((multOp (fun _ => (1 : ℂ)) (memLp_spectralMeasure T hT 1 measurable_const
        (fun _ => by rw [norm_one]) (ψ : H)))
        ((cyclicUnitary T hT (ψ : H)).symm v)) : H) = (v : H)
  rw [multOp_one_apply]
  exact congrArg Subtype.val (LinearIsometryEquiv.apply_symm_apply _ _)

/-- Multiplication by `1` is the identity on a cyclic summand. -/
theorem pieceOp_one (ψ : S) :
    pieceOp T hT (f := fun _ => (1 : ℂ)) measurable_const 1 (fun _ => by simp) ψ = 1 :=
  ContinuousLinearMap.ext (pieceOp_one_apply T hT ψ)

/-- **The coordinatewise operator is multiplicative in the symbol.** -/
theorem pieceOp_mul {C₁ C₂ : ℝ} {f g : spectrum ℂ T → ℂ} (hf : Measurable f)
    (hb₁ : ∀ x, ‖f x‖ ≤ C₁) (hg : Measurable g)
    (hb₂ : ∀ x, ‖g x‖ ≤ C₂) (hb₁₂ : ∀ x, ‖f x * g x‖ ≤ C₁ * C₂) (ψ : S) :
    pieceOp T hT (hf.mul hg) (C₁ * C₂) hb₁₂ ψ
      = (pieceOp T hT hf C₁ hb₁ ψ).comp (pieceOp T hT hg C₂ hb₂ ψ) := by
  refine ContinuousLinearMap.ext fun v => Subtype.ext ?_
  have h1 : ((pieceOp T hT (hf.mul hg) (C₁ * C₂) hb₁₂ ψ v : Piece T hT S ψ) : H)
      = (cyclicUnitary T hT (ψ : H))
          ((multOp (fun x => f x * g x)
            (memLp_spectralMeasure T hT (C₁ * C₂) (hf.mul hg) hb₁₂ (ψ : H)))
            ((cyclicUnitary T hT (ψ : H)).symm v)) := rfl
  have h2 : ((pieceOp T hT hf C₁ hb₁ ψ)
      ((pieceOp T hT hg C₂ hb₂ ψ) v) : H)
      = (cyclicUnitary T hT (ψ : H))
          ((multOp f (memLp_spectralMeasure T hT C₁ hf hb₁ (ψ : H)))
            ((cyclicUnitary T hT (ψ : H)).symm
              ((cyclicUnitary T hT (ψ : H))
                ((multOp g (memLp_spectralMeasure T hT C₂ hg hb₂ (ψ : H)))
                  ((cyclicUnitary T hT (ψ : H)).symm v))))) := rfl
  rw [h1, ContinuousLinearMap.comp_apply, h2, LinearIsometryEquiv.symm_apply_apply]
  refine congrArg (fun y => ((cyclicUnitary T hT (ψ : H) y : Piece T hT S ψ) : H)) ?_
  have hcomp : multOp (fun x => f x * g x)
      (memLp_spectralMeasure T hT (C₁ * C₂) (hf.mul hg) hb₁₂ (ψ : H))
      = (multOp f (memLp_spectralMeasure T hT C₁ hf hb₁ (ψ : H))).comp
          (multOp g (memLp_spectralMeasure T hT C₂ hg hb₂ (ψ : H))) :=
    (multOp_mul f g _ _).symm
  rw [hcomp]
  rfl

/-! ## 6. The calculus on `H`: unitality and multiplicativity -/

section Unital

/-- Multiplication by `1` fixes the `ℓ²`-sum pointwise. -/
theorem directSumBorelFun_one (u : lp (Piece T hT (cyclicDecompSet T hT)) 2) :
    directSumBorelFun T hT (f := fun _ => (1 : ℂ)) measurable_const 1 zero_le_one
      (fun _ => by rw [norm_one]) u = u := by
  refine lp.ext (funext fun ψ => ?_)
  rw [directSumBorelFun_apply]
  exact pieceOp_one_apply T hT ψ (u ψ)

/-- The `ℓ²`-sum operator of the constant symbol `1` is the identity. -/
theorem directSumBorelCLM_one :
    directSumBorelCLM T hT (f := fun _ => (1 : ℂ)) measurable_const 1 zero_le_one
      (fun _ => by rw [norm_one]) = 1 :=
  ContinuousLinearMap.ext (directSumBorelFun_one T hT)

/-- **The calculus is unital**: `1` maps to the identity operator. -/
theorem borelCalculus_one :
    borelCalculus T hT (f := fun _ => (1 : ℂ)) measurable_const 1 zero_le_one
      (fun _ => by rw [norm_one]) = 1 := by
  refine ContinuousLinearMap.ext fun v => ?_
  simp only [borelCalculus, ContinuousLinearMap.comp_apply,
    LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
    directSumBorelCLM_one, ContinuousLinearMap.one_apply,
    LinearIsometryEquiv.symm_apply_apply]

end Unital

section Multiplicative

/-- The `ℓ²`-sum operator is multiplicative in the symbol. -/
theorem directSumBorelFun_mul {C₁ C₂ : ℝ} {f g : spectrum ℂ T → ℂ} (hf : Measurable f)
    (hb₁ : ∀ x, ‖f x‖ ≤ C₁) (hC₁ : 0 ≤ C₁) (hg : Measurable g)
    (hb₂ : ∀ x, ‖g x‖ ≤ C₂) (hC₂ : 0 ≤ C₂)
    (hb₁₂ : ∀ x, ‖f x * g x‖ ≤ C₁ * C₂)
    (u : lp (Piece T hT (cyclicDecompSet T hT)) 2) :
    directSumBorelFun T hT (hf.mul hg) (C₁ * C₂) (mul_nonneg hC₁ hC₂) hb₁₂ u
      = directSumBorelFun T hT hf C₁ hC₁ hb₁
          (directSumBorelFun T hT hg C₂ hC₂ hb₂ u) := by
  refine lp.ext (funext fun ψ => ?_)
  simp only [directSumBorelFun_apply]
  exact congrArg (fun A => A (u ψ))
    (pieceOp_mul T hT hf hb₁ hg hb₂ hb₁₂ ψ)

/-- The `ℓ²`-sum operator is multiplicative in the symbol, as a continuous linear map. -/
theorem directSumBorelCLM_mul {C₁ C₂ : ℝ} {f g : spectrum ℂ T → ℂ} (hf : Measurable f)
    (hb₁ : ∀ x, ‖f x‖ ≤ C₁) (hC₁ : 0 ≤ C₁) (hg : Measurable g)
    (hb₂ : ∀ x, ‖g x‖ ≤ C₂) (hC₂ : 0 ≤ C₂)
    (hb₁₂ : ∀ x, ‖f x * g x‖ ≤ C₁ * C₂) :
    directSumBorelCLM T hT (hf.mul hg) (C₁ * C₂) (mul_nonneg hC₁ hC₂) hb₁₂
      = (directSumBorelCLM T hT hf C₁ hC₁ hb₁).comp
          (directSumBorelCLM T hT hg C₂ hC₂ hb₂) := by
  refine ContinuousLinearMap.ext fun u => ?_
  rw [directSumBorelCLM_apply, ContinuousLinearMap.comp_apply, directSumBorelCLM_apply,
    directSumBorelCLM_apply]
  exact directSumBorelFun_mul T hT hf hb₁ hC₁ hg hb₂ hC₂ hb₁₂ u

/-- **The calculus is multiplicative**: `f * g` maps to the composite. -/
theorem borelCalculus_mul {C₁ C₂ : ℝ} {f g : spectrum ℂ T → ℂ} (hf : Measurable f)
    (hb₁ : ∀ x, ‖f x‖ ≤ C₁) (hC₁ : 0 ≤ C₁) (hg : Measurable g)
    (hb₂ : ∀ x, ‖g x‖ ≤ C₂) (hC₂ : 0 ≤ C₂)
    (hb₁₂ : ∀ x, ‖f x * g x‖ ≤ C₁ * C₂) (v : H) :
    borelCalculus T hT (hf.mul hg) (C₁ * C₂) (mul_nonneg hC₁ hC₂) hb₁₂ v
      = borelCalculus T hT hf C₁ hC₁ hb₁
          (borelCalculus T hT hg C₂ hC₂ hb₂ v) := by
  simp only [borelCalculus, ContinuousLinearMap.comp_apply,
    LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry]
  rw [directSumBorelCLM_mul T hT hf hb₁ hC₁ hg hb₂ hC₂ hb₁₂]
  simp only [ContinuousLinearMap.comp_apply, LinearIsometryEquiv.apply_symm_apply]

end Multiplicative

end Algebra

/-! ## 7. Agreement with the continuous functional calculus

The calculus is pinned to the operator by `borelCalculus g = cfcHom hT g` for a
continuous symbol `g`.  The proof runs through the model: on each cyclic summand the
unitary of `ChapterSpectralDirectSum` intertwines multiplication by `g` with `g(T)`, and
the Hilbert-sum decomposition converts the coordinatewise identity into an identity of
operators on `H`. -/

section Cfc

variable {S : Set H}

/-- **The unitary of a cyclic summand intertwines multiplication by a continuous symbol
with the continuous functional calculus.**  This is `spectralUnitary_intertwines_cfc`
with the target the cyclic subspace `V ξ` instead of the whole space. -/
theorem cyclicUnitary_intertwines_cfc (xi : H) (g : C(spectrum ℂ T, ℂ))
    (u : Lp ℂ 2 (spectralMeasure T hT xi)) :
    ((cyclicUnitary T hT xi (mulRep (spectralMeasure T hT xi) g u) :
        cyclicSubspace T hT xi) : H)
      = cfcHom hT g ((cyclicUnitary T hT xi u : cyclicSubspace T hT xi) : H) := by
  have hdense : DenseRange
      ((ContinuousMap.toLp 2 (spectralMeasure T hT xi) ℂ).toLinearMap :
        C(spectrum ℂ T, ℂ) → Lp ℂ 2 (spectralMeasure T hT xi)) :=
    ContinuousMap.toLp_denseRange ℂ _ (μ := spectralMeasure T hT xi) (by simp)
  have hcont₁ : Continuous fun v : Lp ℂ 2 (spectralMeasure T hT xi) =>
      ((cyclicUnitary T hT xi (mulRep (spectralMeasure T hT xi) g v) :
        cyclicSubspace T hT xi) : H) :=
    continuous_subtype_val.comp ((cyclicUnitary T hT xi).continuous.comp
      (mulRep (spectralMeasure T hT xi) g).continuous)
  have hcont₂ : Continuous fun v : Lp ℂ 2 (spectralMeasure T hT xi) =>
      cfcHom hT g ((cyclicUnitary T hT xi v : cyclicSubspace T hT xi) : H) :=
    (cfcHom hT g).continuous.comp
      (continuous_subtype_val.comp (cyclicUnitary T hT xi).continuous)
  have hfun : (fun v : Lp ℂ 2 (spectralMeasure T hT xi) =>
        ((cyclicUnitary T hT xi (mulRep (spectralMeasure T hT xi) g v) :
          cyclicSubspace T hT xi) : H))
      = (fun v : Lp ℂ 2 (spectralMeasure T hT xi) =>
        cfcHom hT g ((cyclicUnitary T hT xi v : cyclicSubspace T hT xi) : H)) := by
    refine hdense.equalizer hcont₁ hcont₂ (funext fun c => ?_)
    simp only [Function.comp_apply, ContinuousLinearMap.coe_coe]
    rw [mulRep_toLp, cyclicUnitary_toLp, cyclicUnitary_toLp]
    change cfcHom hT (g * c) xi = cfcHom hT g (cfcHom hT c xi)
    rw [map_mul]
    rfl
  exact congrFun hfun u

/-- **The functional calculus preserves every cyclic summand**: the projection onto
`V ξ` commutes with `g(T)`, so `g(T)` maps `V ξ` into itself. -/
theorem cfcHom_mem_cyclicSubspace (xi : H) (g : C(spectrum ℂ T, ℂ)) {x : H}
    (hx : x ∈ cyclicSubspace T hT xi) : cfcHom hT g x ∈ cyclicSubspace T hT xi := by
  have hP : (cyclicSubspace T hT xi).starProjection x = x :=
    (Submodule.starProjection_eq_self_iff).2 hx
  have hcomm := (starProjection_cyclicSubspace_commutes T hT xi g).eq
  have h := congrFun (congrArg (fun f : H →L[ℂ] H => (f : H → H)) hcomm) x
  simp only [ContinuousLinearMap.mul_apply, hP] at h
  exact (Submodule.starProjection_eq_self_iff).1 h

/-- On a cyclic summand, the Borel calculus of a continuous symbol is `g(T)`. -/
theorem pieceOp_coe_cfcHom (g : C(spectrum ℂ T, ℂ)) (ψ : S) (v : Piece T hT S ψ) :
    ((pieceOp T hT (f := fun x => g x) g.continuous.measurable ‖g‖
      (fun x => g.norm_coe_le_norm x) ψ v : Piece T hT S ψ) : H)
      = cfcHom hT g (v : H) := by
  have h1 : ((pieceOp T hT (f := fun x => g x) g.continuous.measurable ‖g‖
      (fun x => g.norm_coe_le_norm x) ψ v : Piece T hT S ψ) : H)
      = (((cyclicUnitary T hT (ψ : H))
          (mulRep (spectralMeasure T hT (ψ : H)) g
            ((cyclicUnitary T hT (ψ : H)).symm v)) : cyclicSubspace T hT (ψ : H)) : H) :=
    rfl
  rw [h1, cyclicUnitary_intertwines_cfc T hT (ψ : H) g,
    LinearIsometryEquiv.apply_symm_apply]

/-- The direct sum of the piecewise identities. -/
theorem directSumBorelFun_coe_cfcHom (g : C(spectrum ℂ T, ℂ))
    (u : lp (Piece T hT S) 2) (ψ : S) :
    ((↑(directSumBorelFun T hT (f := fun x => g x) g.continuous.measurable ‖g‖
        (norm_nonneg g) (fun x => g.norm_coe_le_norm x) u) : ∀ ψ, Piece T hT S ψ) ψ : H)
      = cfcHom hT g (u ψ : H) := by
  rw [directSumBorelFun_apply]
  exact pieceOp_coe_cfcHom T hT g ψ (u ψ)

/-- **The Borel calculus agrees with the continuous functional calculus** on every
continuous symbol: `∫ g dP = g(T)`. -/
theorem borelCalculus_cfc (g : C(spectrum ℂ T, ℂ)) :
    borelCalculus T hT (f := fun x => g x) g.continuous.measurable ‖g‖ (norm_nonneg g)
      (fun x => g.norm_coe_le_norm x) = cfcHom hT g := by
  refine ContinuousLinearMap.ext fun v => ?_
  set u : lp (Piece T hT (cyclicDecompSet T hT)) 2 := spectralDecompEquiv T hT v with hu
  set u' : lp (Piece T hT (cyclicDecompSet T hT)) 2 :=
    ⟨fun ψ => ⟨cfcHom hT g (u ψ : H),
      cfcHom_mem_cyclicSubspace T hT (ψ : H) g (u ψ).2⟩, by
      refine memℓp_gen (p := 2) ?_
      have hw : Summable fun ψ : cyclicDecompSet T hT => ‖u ψ‖ ^ 2 :=
        summable_norm_sq_of_mem_lp T hT u
      refine Summable.of_nonneg_of_le (fun ψ => by positivity) (fun ψ => ?_)
        (hw.mul_left (‖cfcHom hT g‖ ^ 2))
      rw [show (2 : ENNReal).toReal = 2 by norm_num, Real.rpow_ofNat]
      calc ‖cfcHom hT g (u ψ : H)‖ ^ 2
          ≤ (‖cfcHom hT g‖ * ‖u ψ‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) ((cfcHom hT g).le_opNorm _) 2
        _ = ‖cfcHom hT g‖ ^ 2 * ‖u ψ‖ ^ 2 := mul_pow _ _ 2⟩ with hu'
  have hD : directSumBorelFun T hT (f := fun x => g x) g.continuous.measurable ‖g‖
      (norm_nonneg g) (fun x => g.norm_coe_le_norm x) u = u' := by
    refine lp.ext (funext fun ψ => ?_)
    rw [directSumBorelFun_apply]
    exact Subtype.ext (directSumBorelFun_coe_cfcHom T hT g u ψ)
  have hsum₁ : HasSum (fun ψ : cyclicDecompSet T hT =>
      ((u ψ : Piece T hT (cyclicDecompSet T hT) ψ) : H)) v := by
    have h := (isHilbertSum_cyclicSubspace T hT
      (orthogonalCyclicFamily_cyclicDecompSet T hT)
      (iSup_cyclicDecompSet_topologicalClosure T hT)).hasSum_linearIsometryEquiv_symm u
    have h' : HasSum (fun ψ : cyclicDecompSet T hT =>
        ((u ψ : Piece T hT (cyclicDecompSet T hT) ψ) : H))
        ((spectralDecompEquiv T hT).symm u) := h
    rw [hu, LinearIsometryEquiv.symm_apply_apply] at h'
    exact h'
  have hsum₂ : HasSum (fun ψ : cyclicDecompSet T hT => cfcHom hT g (u ψ : H))
      (cfcHom hT g v) :=
    ContinuousLinearMap.hasSum (cfcHom hT g) hsum₁
  have hsum₃ : HasSum (fun ψ : cyclicDecompSet T hT =>
      ((u' ψ : Piece T hT (cyclicDecompSet T hT) ψ) : H)) (cfcHom hT g v) := hsum₂
  have hsum₄ : HasSum (fun ψ : cyclicDecompSet T hT =>
      ((u' ψ : Piece T hT (cyclicDecompSet T hT) ψ) : H))
      ((spectralDecompEquiv T hT).symm u') := by
    have h := (isHilbertSum_cyclicSubspace T hT
      (orthogonalCyclicFamily_cyclicDecompSet T hT)
      (iSup_cyclicDecompSet_topologicalClosure T hT)).hasSum_linearIsometryEquiv_symm u'
    have h' : HasSum (fun ψ : cyclicDecompSet T hT =>
        ((u' ψ : Piece T hT (cyclicDecompSet T hT) ψ) : H))
        ((spectralDecompEquiv T hT).symm u') := h
    exact h'
  have hfin : (spectralDecompEquiv T hT).symm u' = cfcHom hT g v := hsum₄.unique hsum₃
  simp only [borelCalculus, ContinuousLinearMap.comp_apply,
    LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry]
  rw [← hu, directSumBorelCLM_apply, hD, hfin]

/-- **The calculus sends the coordinate function to the operator itself**:
`∫ z dP = T`. -/
theorem borelCalculus_coordFn :
    borelCalculus T hT (f := fun x => (coordFn T) x) (coordFn T).continuous.measurable
      ‖coordFn T‖ (norm_nonneg _) (fun x => (coordFn T).norm_coe_le_norm x) = T := by
  rw [borelCalculus_cfc T hT (coordFn T), cfcHom_coordFn]

end Cfc

/-! ## 8. The calculus is a `*`-homomorphism on symbols

`multOp (conj f)` is the adjoint of `multOp f` (`multOp_inner_adjoint`), and
the unitary of each cyclic summand conjugates that relation, so the calculus
carries `conj` to the adjoint.  Everything is stated through inner products,
which is what a Hilbert space has: the adjoint on `H` is
`ContinuousLinearMap.adjoint`.
-/

section Star

variable {S : Set H} {C : ℝ} {f : spectrum ℂ T → ℂ}

/-- The adjoint relation on one cyclic summand: multiplication by the conjugate
symbol sits on the other side of the inner product. -/
theorem pieceOp_star_inner (hf : Measurable f)
    (hb : ∀ x, ‖f x‖ ≤ C) (hb' : ∀ x, ‖(starRingEnd ℂ) (f x)‖ ≤ C) (ψ : S)
    (u v : Piece T hT S ψ) :
    ⟪pieceOp T hT hf C hb ψ u, v⟫_ℂ
      = ⟪u, pieceOp T hT (Complex.continuous_conj.measurable.comp hf) C hb' ψ v⟫_ℂ := by
  set U : ↥(Lp ℂ 2 (spectralMeasure T hT (ψ : H))) ≃ₗᵢ[ℂ] Piece T hT S ψ :=
    cyclicUnitary T hT (ψ : H) with hU
  have hsub : ∀ a b : Piece T hT S ψ, ⟪a, b⟫_ℂ = ⟪(a : H), (b : H)⟫_ℂ := fun a b => rfl
  have hUin : ∀ (a : Lp ℂ 2 (spectralMeasure T hT (ψ : H))) (b : Piece T hT S ψ),
      ⟪(U a : H), (b : H)⟫_ℂ = ⟪a, (U.symm b : Lp ℂ 2 (spectralMeasure T hT (ψ : H)))⟫_ℂ := by
    intro a b
    simpa only [LinearIsometryEquiv.apply_symm_apply, hsub]
      using U.inner_map_map a (U.symm b)
  have hUin' : ∀ (a : Piece T hT S ψ) (b : Lp ℂ 2 (spectralMeasure T hT (ψ : H))),
      ⟪(a : H), (U b : H)⟫_ℂ = ⟪(U.symm a : Lp ℂ 2 (spectralMeasure T hT (ψ : H))), b⟫_ℂ := by
    intro a b
    simpa only [LinearIsometryEquiv.apply_symm_apply, hsub]
      using U.inner_map_map (U.symm a) b
  have hx : (pieceOp T hT hf C hb ψ u : H)
      = (U ((multOp f (memLp_spectralMeasure T hT C hf hb (ψ : H)))
          (U.symm u : Lp ℂ 2 (spectralMeasure T hT (ψ : H)))) : H) := rfl
  have hy : (pieceOp T hT (Complex.continuous_conj.measurable.comp hf) C hb' ψ v : H)
      = (U ((multOp (fun x => (starRingEnd ℂ) (f x))
          (memLp_spectralMeasure T hT C (Complex.continuous_conj.measurable.comp hf) hb'
            (ψ : H)))
          (U.symm v : Lp ℂ 2 (spectralMeasure T hT (ψ : H)))) : H) := rfl
  rw [show ⟪pieceOp T hT hf C hb ψ u, v⟫_ℂ
      = ⟪(pieceOp T hT hf C hb ψ u : H), (v : H)⟫_ℂ from rfl,
    show ⟪u, pieceOp T hT (Complex.continuous_conj.measurable.comp hf) C hb' ψ v⟫_ℂ
      = ⟪(u : H), (pieceOp T hT (Complex.continuous_conj.measurable.comp hf) C hb' ψ v
          : H)⟫_ℂ from rfl, hx, hy, hUin, hUin']
  exact multOp_inner_adjoint f (memLp_spectralMeasure T hT C hf hb (ψ : H))
    (U.symm u) (U.symm v)

/-- The adjoint relation on the `ℓ²`-sum: the coordinatewise conjugate operator
sits on the other side of the inner product. -/
theorem directSumBorelFun_star_inner (hf : Measurable f) (hC : 0 ≤ C)
    (hb : ∀ x, ‖f x‖ ≤ C) (hb' : ∀ x, ‖(starRingEnd ℂ) (f x)‖ ≤ C)
    (u v : lp (Piece T hT S) 2) :
    ⟪directSumBorelFun T hT hf C hC hb u, v⟫_ℂ
      = ⟪u, directSumBorelFun T hT (Complex.continuous_conj.measurable.comp hf) C hC
          hb' v⟫_ℂ := by
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  refine tsum_congr fun ψ : S => ?_
  simp only [directSumBorelFun_apply]
  exact pieceOp_star_inner T hT hf hb hb' ψ (u ψ) (v ψ)

/-- The adjoint relation on `H`: the conjugate symbol sits on the other side of the
inner product. -/
theorem borelCalculus_star_inner (hf : Measurable f) (hC : 0 ≤ C)
    (hb : ∀ x, ‖f x‖ ≤ C) (hb' : ∀ x, ‖(starRingEnd ℂ) (f x)‖ ≤ C) (x y : H) :
    ⟪borelCalculus T hT hf C hC hb x, y⟫_ℂ
      = ⟪x, borelCalculus T hT (Complex.continuous_conj.measurable.comp hf) C hC
          hb' y⟫_ℂ := by
  have hV : ∀ (a : lp (Piece T hT (cyclicDecompSet T hT)) 2) (y : H),
      ⟪((spectralDecompEquiv T hT).symm a : H), y⟫_ℂ
        = ⟪a, (spectralDecompEquiv T hT) y⟫_ℂ := by
    intro a y
    simpa only [LinearIsometryEquiv.symm_apply_apply]
      using ((spectralDecompEquiv T hT).symm).inner_map_map a
        ((spectralDecompEquiv T hT) y)
  have hV' : ∀ (x : H) (a : lp (Piece T hT (cyclicDecompSet T hT)) 2),
      ⟪x, ((spectralDecompEquiv T hT).symm a : H)⟫_ℂ
        = ⟪(spectralDecompEquiv T hT) x, a⟫_ℂ := by
    intro x a
    simpa only [LinearIsometryEquiv.apply_symm_apply]
      using ((spectralDecompEquiv T hT).inner_map_map x
        ((spectralDecompEquiv T hT).symm a)).symm
  have hx : borelCalculus T hT hf C hC hb x
      = (spectralDecompEquiv T hT).symm (directSumBorelFun T hT hf C hC hb
          ((spectralDecompEquiv T hT) x)) := rfl
  have hy : borelCalculus T hT (Complex.continuous_conj.measurable.comp hf) C hC hb' y
      = (spectralDecompEquiv T hT).symm (directSumBorelFun T hT
          (Complex.continuous_conj.measurable.comp hf) C hC hb'
          ((spectralDecompEquiv T hT) y)) := rfl
  rw [hx, hy, hV, hV']
  exact directSumBorelFun_star_inner T hT hf hC hb hb' _ _

/-- **The calculus is a `*`-homomorphism on symbols**: conjugation of the symbol
is the adjoint of the calculus. -/
theorem borelCalculus_conj_adjoint (hf : Measurable f) (hC : 0 ≤ C)
    (hb : ∀ x, ‖f x‖ ≤ C) (hb' : ∀ x, ‖(starRingEnd ℂ) (f x)‖ ≤ C) :
    borelCalculus T hT (Complex.continuous_conj.measurable.comp hf) C hC hb'
      = (borelCalculus T hT hf C hC hb).adjoint := by
  refine ContinuousLinearMap.ext fun x => ext_inner_left ℂ fun y => ?_
  rw [ContinuousLinearMap.adjoint_inner_right]
  exact (borelCalculus_star_inner T hT hf hC hb hb' y x).symm

end Star

/-! ## 9. The measure algebra: a symbol vanishing almost everywhere acts as zero

On one cyclic summand `multOp_eq_zero_iff` turns `f = 0` almost everywhere into
`multOp f = 0`, and the conjugation by the unitary of the summand carries that to
the piece; the direct sum and the transport carry it to `H`.  So the calculus
depends only on the class of the symbol for the family of piece measures.
-/

section NullSupport

variable {C : ℝ} {f : spectrum ℂ T → ℂ}

/-- On one cyclic summand, a symbol vanishing almost everywhere acts as the zero
operator. -/
theorem pieceOp_eq_zero_of_ae_zero {S : Set H} (hf : Measurable f)
    (hb : ∀ x, ‖f x‖ ≤ C) (ξ : S)
    (hzero : f =ᵐ[spectralMeasure T hT (ξ : H)] 0) :
    pieceOp T hT hf C hb ξ = 0 := by
  have hM : multOp f (memLp_spectralMeasure T hT C hf hb (ξ : H)) = 0 :=
    (multOp_eq_zero_iff f (memLp_spectralMeasure T hT C hf hb (ξ : H))).2 hzero
  refine ContinuousLinearMap.ext fun v => Subtype.ext ?_
  change ((cyclicUnitary T hT (ξ : H))
    ((multOp f (memLp_spectralMeasure T hT C hf hb (ξ : H)))
      ((cyclicUnitary T hT (ξ : H)).symm v)) : H) = ((0 : Piece T hT S ξ) : H)
  rw [hM, ContinuousLinearMap.zero_apply, map_zero]


/-- **Null supports act as zero**: if the symbol vanishes almost everywhere for the
spectral measure of every cyclic summand, the calculus vanishes. -/
theorem borelCalculus_eq_zero_of_ae_zero (hf : Measurable f) (hC : 0 ≤ C)
    (hb : ∀ x, ‖f x‖ ≤ C)
    (hzero : ∀ ξ : cyclicDecompSet T hT,
      f =ᵐ[spectralMeasure T hT (ξ : H)] 0) (x : H) :
    borelCalculus T hT hf C hC hb x = 0 := by
  have hD : directSumBorelFun T hT (S := cyclicDecompSet T hT) hf C hC hb
      ((spectralDecompEquiv T hT) x) = 0 := by
    refine lp.ext (funext fun (ξ : cyclicDecompSet T hT) => ?_)
    have h1 : (↑(directSumBorelFun T hT hf C hC hb
        ((spectralDecompEquiv T hT) x)) :
          ∀ ξ, Piece T hT (cyclicDecompSet T hT) ξ) ξ
        = pieceOp T hT hf C hb ξ ((spectralDecompEquiv T hT) x ξ) :=
      directSumBorelFun_apply T hT hf C hC hb ((spectralDecompEquiv T hT) x) ξ
    rw [h1, pieceOp_eq_zero_of_ae_zero T hT hf hb ξ (hzero ξ),
      ContinuousLinearMap.zero_apply]
    rfl
  change (spectralDecompEquiv T hT).symm (directSumBorelFun T hT hf C hC hb
    ((spectralDecompEquiv T hT) x)) = 0
  rw [hD, map_zero]

end NullSupport

/-! ## 10. The quadratic form of the calculus is the integral of the symbol

On a continuous symbol the calculus is `cfcHom` (`borelCalculus_cfc`), and the
quadratic form of `cfcHom g` at a vector is the integral of `g` against the
spectral measure of that vector (`integral_spectralMeasure`, from
`ChapterSpectralMultiplication`).  This pins the calculus to the scalar measure:

`⟪x, (∫ g dP) x⟫ = ∫ z, g z ∂μ_x`.

For a general bounded measurable symbol the same identity would follow by writing
`f` as a uniform limit of simple symbols and passing to the limit in both sides;
the calculus is bounded in the uniform norm (`norm_borelCalculus_le`) and the
integral against the finite measure `μ_x` is continuous in the symbol, but that
approximation step is **not** formalized here.
-/

section QuadraticForm

/-- **The quadratic form of the calculus is the integral of the symbol**, for a
continuous symbol: `⟪x, g(T) x⟫ = ∫ g dμ_x`. -/
theorem borelCalculus_quadratic_cfc (g : C(spectrum ℂ T, ℂ)) (x : H) :
    ⟪x, borelCalculus T hT (f := fun z => g z) g.continuous.measurable ‖g‖
      (norm_nonneg g) (fun z => g.norm_coe_le_norm z) x⟫_ℂ
      = ∫ z, g z ∂(spectralMeasure T hT x) := by
  rw [borelCalculus_cfc T hT g]
  exact integral_spectralMeasure T hT x g

/-- The quadratic form of the operator itself: `⟪x, T x⟫ = ∫ z dμ_x`. -/
theorem quadratic_coordFn (x : H) :
    ⟪x, T x⟫_ℂ = ∫ z, (coordFn T) z ∂(spectralMeasure T hT x) := by
  have h := borelCalculus_quadratic_cfc T hT (coordFn T) x
  rw [borelCalculus_coordFn] at h
  exact h

end QuadraticForm

/-! ## 11. The scalar measure of the spectral PVM is the spectral measure

The scalar measure `pvmMeasure spectralPvmGeneral x` is computed on the cyclic
decomposition: on each summand `ξ` it is the born measure of the component of `x`,
and the pieces are assembled with `Measure.sum`.  This gives the quadratic form of
the Borel calculus for **every** bounded measurable symbol, and hence (by the
uniqueness of a finite measure from its integrals against bounded continuous
functions on the compact spectrum) the equality of the scalar measures and the
integral form of the spectral theorem. -/

section IntegralForm

variable {S : Set H} {C : ℝ} {f : spectrum ℂ T → ℂ}

theorem integral_pvmMeasure_cyclicPvm (hf : Measurable f)
    (hb : ∀ x, ‖f x‖ ≤ C) (ψ : S) (u : Piece T hT S ψ) :
    ∫ z, f z ∂(pvmMeasure (cyclicPvm T hT (ψ : H)) u)
      = ⟪u, pieceOp T hT hf C hb ψ u⟫_ℂ := by
  set v : Lp ℂ 2 (spectralMeasure T hT (ψ : H)) :=
    (cyclicUnitary T hT (ψ : H)).symm u with hv
  have hu : u = (cyclicUnitary T hT (ψ : H)) v := by
    rw [hv]
    exact (LinearIsometryEquiv.apply_symm_apply _ _).symm
  have hmeas : pvmMeasure (cyclicPvm T hT (ψ : H)) u
      = (spectralMeasure T hT (ψ : H)).withDensity
          (fun x => ENNReal.ofReal (‖(v : spectrum ℂ T → ℂ) x‖ ^ 2)) := by
    rw [cyclicPvm, pvmMeasure_pvmTransport]
    change pvmMeasure (mulPvm (spectralMeasure T hT (ψ : H)))
        ((cyclicUnitary T hT (ψ : H)).symm u) = _
    rw [← hv, pvmMeasure_mulPvm]
  have hdmeas : Measurable fun x =>
      ENNReal.ofReal (‖(v : spectrum ℂ T → ℂ) x‖ ^ 2) :=
    Measurable.ennreal_ofReal ((Lp.stronglyMeasurable v).measurable.norm.pow_const 2)
  rw [hmeas,
    integral_withDensity_eq_integral_toReal_smul hdmeas
      (Filter.Eventually.of_forall fun x => ENNReal.ofReal_lt_top)]
  have hvinner : ⟪u, pieceOp T hT hf C hb ψ u⟫_ℂ
      = ∫ x, f x * (‖(v : spectrum ℂ T → ℂ) x‖ ^ 2 : ℝ) ∂(spectralMeasure T hT (ψ : H)) := by
    have hpiece : pieceOp T hT hf C hb ψ u
        = (cyclicUnitary T hT (ψ : H))
            (multOp f (memLp_spectralMeasure T hT C hf hb (ψ : H)) v) := by
      rw [hu]
      change (cyclicUnitary T hT (ψ : H))
          ((multOp f (memLp_spectralMeasure T hT C hf hb (ψ : H)))
            ((cyclicUnitary T hT (ψ : H)).symm
              ((cyclicUnitary T hT (ψ : H)) v)))
        = (cyclicUnitary T hT (ψ : H))
            ((multOp f (memLp_spectralMeasure T hT C hf hb (ψ : H))) v)
      rw [LinearIsometryEquiv.symm_apply_apply]
    have h1 : ⟪u, pieceOp T hT hf C hb ψ u⟫_ℂ
        = ⟪(u : H), (pieceOp T hT hf C hb ψ u : H)⟫_ℂ := rfl
    rw [h1, hpiece, hu]
    rw [show ((cyclicUnitary T hT (ψ : H)) v : H)
          = cyclicEmbedding T hT (ψ : H) v from rfl,
      show ((cyclicUnitary T hT (ψ : H))
          (multOp f (memLp_spectralMeasure T hT C hf hb (ψ : H)) v) : H)
          = cyclicEmbedding T hT (ψ : H)
              (multOp f (memLp_spectralMeasure T hT C hf hb (ψ : H)) v) from rfl]
    rw [LinearIsometry.inner_map_map, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [multOp_coeFn f
      (memLp_spectralMeasure T hT C hf hb (ψ : H)) v] with x hx
    rw [hx, RCLike.inner_apply]
    have hsq : (v : spectrum ℂ T → ℂ) x
        * (starRingEnd ℂ) ((v : spectrum ℂ T → ℂ) x)
        = ((‖(v : spectrum ℂ T → ℂ) x‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [mul_assoc, hsq]
  rw [hvinner]
  refine integral_congr_ae ?_
  filter_upwards with x
  rw [ENNReal.toReal_ofReal (by positivity), Complex.real_smul]
  ring


theorem integral_pvmMeasure_spectralPvmGeneral (hf : Measurable f) (hC : 0 ≤ C)
    (hb : ∀ x, ‖f x‖ ≤ C) (x : H) :
    ∫ z, f z ∂(pvmMeasure (spectralPvmGeneral T hT) x)
      = ⟪x, borelCalculus T hT hf C hC hb x⟫_ℂ := by
  set u : lp (Piece T hT (cyclicDecompSet T hT)) 2 :=
    (spectralDecompEquiv T hT) x with hu
  have hmeas : pvmMeasure (spectralPvmGeneral T hT) x
      = Measure.sum fun ξ : cyclicDecompSet T hT =>
          pvmMeasure (cyclicPvm T hT (ξ : H)) (u ξ) := by
    rw [spectralPvmGeneral, pvmMeasure_pvmTransport]
    change pvmMeasure (directSumPvm T hT) ((spectralDecompEquiv T hT) x) = _
    rw [hu]
    refine Measure.ext fun F hF => ?_
    rw [Measure.sum_apply _ hF]
    exact pvmMeasure_directSumPvm T hT u hF
  haveI : IsFiniteMeasure (Measure.sum fun ξ : cyclicDecompSet T hT =>
      pvmMeasure (cyclicPvm T hT (ξ : H)) (u ξ)) := ⟨by
    rw [Measure.sum_apply _ MeasurableSet.univ]
    have h := (summable_norm_sq_of_mem_lp T hT u).tsum_ofReal_lt_top
    simpa only [pvmMeasure_univ] using h⟩
  have hint : Integrable f (Measure.sum fun ξ : cyclicDecompSet T hT =>
      pvmMeasure (cyclicPvm T hT (ξ : H)) (u ξ)) :=
    Integrable.of_bound hf.aestronglyMeasurable C (Filter.Eventually.of_forall hb)
  rw [hmeas, integral_sum_measure hint]
  rw [show (∑' ξ : cyclicDecompSet T hT,
        ∫ z, f z ∂(pvmMeasure (cyclicPvm T hT (ξ : H)) (u ξ)))
      = ∑' ξ : cyclicDecompSet T hT,
        ⟪u ξ, pieceOp T hT hf C hb ξ (u ξ)⟫_ℂ from
    tsum_congr fun ξ => integral_pvmMeasure_cyclicPvm T hT hf hb ξ (u ξ)]
  rw [show x = (spectralDecompEquiv T hT).symm u from
    (LinearIsometryEquiv.symm_apply_apply _ x).symm]
  rw [show borelCalculus T hT hf C hC hb
        ((spectralDecompEquiv T hT).symm u)
      = (spectralDecompEquiv T hT).symm
          (directSumBorelFun T hT hf C hC hb u) from by
    simp only [borelCalculus, ContinuousLinearMap.comp_apply,
      LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry]
    rw [LinearIsometryEquiv.apply_symm_apply, directSumBorelCLM_apply]]
  rw [LinearIsometryEquiv.inner_map_map, lp.inner_eq_tsum]
  exact tsum_congr fun ξ => by
    rw [directSumBorelFun_apply]


theorem integral_pvmMeasure_eq_integral_spectralMeasure (x : H)
    (g : C(spectrum ℂ T, ℂ)) :
    ∫ z, g z ∂(pvmMeasure (spectralPvmGeneral T hT) x)
      = ∫ z, g z ∂(spectralMeasure T hT x) := by
  rw [integral_pvmMeasure_spectralPvmGeneral T hT g.continuous.measurable
    (norm_nonneg g) (fun z => g.norm_coe_le_norm z) x,
    borelCalculus_cfc T hT g]
  exact integral_spectralMeasure T hT x g

theorem pvmMeasure_spectralPvmGeneral_eq_spectralMeasure (x : H) :
    pvmMeasure (spectralPvmGeneral T hT) x = spectralMeasure T hT x := by
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun g => ?_
  have h := integral_pvmMeasure_eq_integral_spectralMeasure T hT x
    { toFun := fun z => (g z : ℂ)
      continuous_toFun := Complex.continuous_ofReal.comp g.continuous }
  have h' : ((∫ z, g z ∂(pvmMeasure (spectralPvmGeneral T hT) x) : ℝ) : ℂ)
      = ((∫ z, g z ∂(spectralMeasure T hT x) : ℝ) : ℂ) := by
    have h2 := h
    change ∫ z, (g z : ℂ) ∂(pvmMeasure (spectralPvmGeneral T hT) x)
        = ∫ z, (g z : ℂ) ∂(spectralMeasure T hT x) at h2
    exact (integral_ofReal (f := g) (𝕜 := ℂ) (μ :=
        pvmMeasure (spectralPvmGeneral T hT) x)).symm.trans
      (h2.trans (integral_ofReal (f := g) (𝕜 := ℂ) (μ := spectralMeasure T hT x)))
  exact Complex.ofReal_injective h'

theorem integral_pvmMeasure_eq_integral_spectralMeasure_of_measurable
    (_hf : Measurable f) (C : ℝ) (_hC : 0 ≤ C) (_hb : ∀ x, ‖f x‖ ≤ C)
    (x : H) :
    ∫ z, f z ∂(pvmMeasure (spectralPvmGeneral T hT) x)
      = ∫ z, f z ∂(spectralMeasure T hT x) := by
  rw [pvmMeasure_spectralPvmGeneral_eq_spectralMeasure T hT x]

/-- The scalar measures agree on every set: the measure of the assembled PVM is
the spectral measure of the vector. -/
theorem pvmMeasure_spectralPvmGeneral_apply (x : H) (E : Set (spectrum ℂ T)) :
    pvmMeasure (spectralPvmGeneral T hT) x E = spectralMeasure T hT x E := by
  rw [pvmMeasure_spectralPvmGeneral_eq_spectralMeasure T hT x]

/-- **The functional-calculus form of the integral identity**, for a continuous
symbol: the integral against the scalar measure of the assembled PVM is the
quadratic form of `cfcHom`. -/
theorem integral_cfcHom_pvmMeasure (g : C(spectrum ℂ T, ℂ)) (x : H) :
    ∫ z, g z ∂(pvmMeasure (spectralPvmGeneral T hT) x)
      = ⟪x, cfcHom hT g x⟫_ℂ := by
  rw [integral_pvmMeasure_spectralPvmGeneral T hT g.continuous.measurable
    (norm_nonneg g) (fun z => g.norm_coe_le_norm z) x, borelCalculus_cfc T hT g]

/-- **The spectral multiplier norm formula**: the calculus preserves the `L²`
norm of every cyclic vector,

`‖f(T) x‖² = ∫ ‖f z‖² dμ_x`,

for every bounded measurable symbol `f`.  This is the spectral-multiplier form
of the general quadratic form: `f` acts by multiplication on the `L²` space of
the spectral measure, and its `L²` norm against `μ_x` is the squared norm of
`f(T) x`. -/
theorem norm_borelCalculus_apply_sq (hf : Measurable f) (hC : 0 ≤ C)
    (hb : ∀ x, ‖f x‖ ≤ C) (x : H) :
    ‖borelCalculus T hT hf C hC hb x‖ ^ 2
      = ∫ z, ‖f z‖ ^ 2 ∂(spectralMeasure T hT x) := by
  classical
  set A := borelCalculus T hT hf C hC hb
  have hconj : borelCalculus T hT (Complex.continuous_conj.measurable.comp hf) C hC
      (fun z => by simpa using hb z) = A.adjoint :=
    borelCalculus_conj_adjoint T hT hf hC hb (fun z => by simpa using hb z)
  have hφmeas : Measurable fun z => (starRingEnd ℂ) (f z) * f z :=
    (Complex.continuous_conj.measurable.comp hf).mul hf
  have hφbound : ∀ z, ‖(starRingEnd ℂ) (f z) * f z‖ ≤ C * C := by
    intro z
    calc ‖(starRingEnd ℂ) (f z) * f z‖
        ≤ ‖(starRingEnd ℂ) (f z)‖ * ‖f z‖ := norm_mul_le _ _
      _ = ‖f z‖ * ‖f z‖ := by rw [Complex.norm_conj]
      _ ≤ C * C := by gcongr <;> exact hb z
  have hmul : borelCalculus T hT hφmeas (C * C) (mul_nonneg hC hC) hφbound
      = A.adjoint.comp A := by
    refine ContinuousLinearMap.ext fun v => ?_
    change borelCalculus T hT hφmeas (C * C) (mul_nonneg hC hC) hφbound v = _
    rw [borelCalculus_mul T hT (Complex.continuous_conj.measurable.comp hf)
      (fun z => by simpa using hb z) hC hf hb hC hφbound v]
    rw [ContinuousLinearMap.comp_apply]
    exact congrArg (fun B => B (borelCalculus T hT hf C hC hb v)) hconj
  have hquad := integral_pvmMeasure_spectralPvmGeneral T hT
    (f := fun z => (starRingEnd ℂ) (f z) * f z) hφmeas
    (mul_nonneg hC hC) hφbound x
  rw [hmul, ContinuousLinearMap.comp_apply] at hquad
  rw [integral_pvmMeasure_eq_integral_spectralMeasure_of_measurable T hT hφmeas
    (C * C) (mul_nonneg hC hC) hφbound x] at hquad
  have hofreal : (∫ z, ((starRingEnd ℂ) (f z) * f z) ∂(spectralMeasure T hT x))
      = ∫ z, (((‖f z‖ ^ 2 : ℝ)) : ℂ) ∂(spectralMeasure T hT x) := by
    refine integral_congr_ae ?_
    filter_upwards with z
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [hofreal] at hquad
  have hInt := integral_ofReal (𝕜 := ℂ) (f := fun z => ‖f z‖ ^ 2)
    (μ := spectralMeasure T hT x)
  have hcomplex : (((∫ z, ‖f z‖ ^ 2 ∂(spectralMeasure T hT x) : ℝ)) : ℂ)
      = ⟪x, A.adjoint (A x)⟫_ℂ :=
    hInt.symm.trans hquad
  have hinner : ⟪x, A.adjoint (A x)⟫_ℂ = (((‖A x‖ ^ 2 : ℝ)) : ℂ) := by
    rw [ContinuousLinearMap.adjoint_inner_right A x (A x), inner_self_eq_norm_sq_to_K]
    norm_cast
  rw [hinner] at hcomplex
  exact Complex.ofReal_injective hcomplex.symm

theorem pieceOp_eq_zero_iff (hf : Measurable f) (hb : ∀ x, ‖f x‖ ≤ C)
    (ψ : S) :
    pieceOp T hT hf C hb ψ = 0 ↔
      multOp f (memLp_spectralMeasure T hT C hf hb (ψ : H)) = 0 := by
  constructor
  · intro h
    refine ContinuousLinearMap.ext fun v => ?_
    have h0 : pieceOp T hT hf C hb ψ ((cyclicUnitary T hT (ψ : H)) v) = 0 := by
      rw [h]
      rfl
    have h1 : pieceOp T hT hf C hb ψ ((cyclicUnitary T hT (ψ : H)) v)
        = (cyclicUnitary T hT (ψ : H))
            (multOp f (memLp_spectralMeasure T hT C hf hb (ψ : H)) v) := by
      simp only [pieceOp, ContinuousLinearMap.comp_apply,
        LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
        LinearIsometryEquiv.symm_apply_apply]
    rw [h1] at h0
    refine (cyclicUnitary T hT (ψ : H)).injective ?_
    simpa using h0
  · intro h
    refine ContinuousLinearMap.ext fun v => ?_
    have h1 : pieceOp T hT hf C hb ψ v
        = (cyclicUnitary T hT (ψ : H))
            (multOp f (memLp_spectralMeasure T hT C hf hb (ψ : H))
              ((cyclicUnitary T hT (ψ : H)).symm v)) := rfl
    rw [h1, h, ContinuousLinearMap.zero_apply, map_zero]
    rfl

/-- **Equality of two piecewise operators**: on a cyclic summand, multiplication
by two symbols gives the same operator exactly when the symbols agree almost
everywhere for the spectral measure of the cyclic vector.  This is `multOp_eq_iff`
conjugated by the unitary of the summand. -/
theorem pieceOp_eq_iff (hf : Measurable f) (hb : ∀ x, ‖f x‖ ≤ C)
    {g : spectrum ℂ T → ℂ} (hg : Measurable g) (hb' : ∀ x, ‖g x‖ ≤ C) (ψ : S) :
    pieceOp T hT hf C hb ψ = pieceOp T hT hg C hb' ψ ↔
      f =ᵐ[spectralMeasure T hT (ψ : H)] g := by
  constructor
  · intro h
    have hM : multOp f (memLp_spectralMeasure T hT C hf hb (ψ : H))
        = multOp g (memLp_spectralMeasure T hT C hg hb' (ψ : H)) := by
      refine ContinuousLinearMap.ext fun u => ?_
      have h0 : pieceOp T hT hf C hb ψ ((cyclicUnitary T hT (ψ : H)) u)
          = pieceOp T hT hg C hb' ψ ((cyclicUnitary T hT (ψ : H)) u) := by
        rw [h]
      have h1 : pieceOp T hT hf C hb ψ ((cyclicUnitary T hT (ψ : H)) u)
          = (cyclicUnitary T hT (ψ : H))
              (multOp f (memLp_spectralMeasure T hT C hf hb (ψ : H)) u) := by
        simp only [pieceOp, ContinuousLinearMap.comp_apply,
          LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
          LinearIsometryEquiv.symm_apply_apply]
      have h2 : pieceOp T hT hg C hb' ψ ((cyclicUnitary T hT (ψ : H)) u)
          = (cyclicUnitary T hT (ψ : H))
              (multOp g (memLp_spectralMeasure T hT C hg hb' (ψ : H)) u) := by
        simp only [pieceOp, ContinuousLinearMap.comp_apply,
          LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
          LinearIsometryEquiv.symm_apply_apply]
      rw [h1, h2] at h0
      exact (cyclicUnitary T hT (ψ : H)).injective (by simpa using h0)
    exact (multOp_eq_iff (memLp_spectralMeasure T hT C hf hb (ψ : H))
      (memLp_spectralMeasure T hT C hg hb' (ψ : H))).mp hM
  · intro h
    have hM : multOp f (memLp_spectralMeasure T hT C hf hb (ψ : H))
        = multOp g (memLp_spectralMeasure T hT C hg hb' (ψ : H)) :=
      (multOp_eq_iff (memLp_spectralMeasure T hT C hf hb (ψ : H))
        (memLp_spectralMeasure T hT C hg hb' (ψ : H))).mpr h
    simp only [pieceOp]
    rw [hM]

theorem borelCalculus_eq_zero_iff (hf : Measurable f) (hC : 0 ≤ C)
    (hb : ∀ x, ‖f x‖ ≤ C) :
    borelCalculus T hT hf C hC hb = 0 ↔
      ∀ ξ : cyclicDecompSet T hT,
        f =ᵐ[spectralMeasure T hT (ξ : H)] 0 := by
  constructor
  · intro hzero ξ
    classical
    have hD : directSumBorelCLM T hT hf C hC hb = 0 := by
      refine ContinuousLinearMap.ext fun u => ?_
      have h0 : borelCalculus T hT hf C hC hb
          ((spectralDecompEquiv T hT).symm u) = 0 := by
        have h := congrArg (fun A : H →L[ℂ] H => (A : H → H)) hzero
        exact congrFun h _
      have hbcl : borelCalculus T hT hf C hC hb
          ((spectralDecompEquiv T hT).symm u)
          = (spectralDecompEquiv T hT).symm
              (directSumBorelCLM T hT hf C hC hb u) := by
        simp only [borelCalculus, ContinuousLinearMap.comp_apply,
          LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry]
        rw [LinearIsometryEquiv.apply_symm_apply, directSumBorelCLM_apply]
      rw [hbcl] at h0
      exact (spectralDecompEquiv T hT).symm.injective (by simpa using h0)
    have hpiece : pieceOp T hT hf C hb ξ = 0 := by
      refine ContinuousLinearMap.ext fun v => ?_
      have hu : directSumBorelCLM T hT hf C hC hb (lp.single 2 ξ v) = 0 := by
        rw [hD]
        rfl
      have hcoord : (directSumBorelFun T hT hf C hC hb (lp.single 2 ξ v)) ξ
          = (0 : Piece T hT (cyclicDecompSet T hT) ξ) := by
        have h := congrArg
          (fun w : lp (Piece T hT (cyclicDecompSet T hT)) 2 => w ξ) hu
        rwa [directSumBorelCLM_apply] at h
      rw [directSumBorelFun_apply, lp.single_apply_self] at hcoord
      exact hcoord
    have hM : multOp f (memLp_spectralMeasure T hT C hf hb (ξ : H)) = 0 :=
      (pieceOp_eq_zero_iff T hT hf hb ξ).mp hpiece
    haveI hprob : IsProbabilityMeasure (spectralMeasure T hT (ξ : H)) :=
      isProbabilityMeasure_spectralMeasure T hT (ξ : H)
        ((orthogonalCyclicFamily_cyclicDecompSet T hT).1 (ξ : H) ξ.2)
    haveI : IsFiniteMeasure (spectralMeasure T hT (ξ : H)) := ⟨by
      rw [measure_univ]
      exact ENNReal.one_lt_top⟩
    exact (multOp_eq_zero_iff f
      (memLp_spectralMeasure T hT C hf hb (ξ : H))).mp hM
  · intro hzero
    exact ContinuousLinearMap.ext
      (borelCalculus_eq_zero_of_ae_zero T hT hf hC hb hzero)

/-- **Equality in the range of the Borel calculus**: two bounded measurable
symbols give the same operator exactly when they agree almost everywhere for the
spectral measure of every vector of the cyclic decomposition.  The equality of
the full operators is transported to the direct sum, then to one coordinate at a
time, where `pieceOp_eq_iff` (itself `multOp_eq_iff` conjugated by the unitary)
converts operator equality into almost-everywhere equality of the symbols. -/
theorem borelCalculus_eq_iff (hf : Measurable f) (hC : 0 ≤ C) (hb : ∀ x, ‖f x‖ ≤ C)
    {g : spectrum ℂ T → ℂ} (hg : Measurable g) (hb' : ∀ x, ‖g x‖ ≤ C) :
    borelCalculus T hT hf C hC hb = borelCalculus T hT hg C hC hb' ↔
      ∀ ξ : cyclicDecompSet T hT, f =ᵐ[spectralMeasure T hT (ξ : H)] g := by
  classical
  constructor
  · intro h ξ
    have hD : directSumBorelCLM T hT hf C hC hb
        = directSumBorelCLM T hT hg C hC hb' := by
      refine ContinuousLinearMap.ext fun u => ?_
      have h0 : borelCalculus T hT hf C hC hb ((spectralDecompEquiv T hT).symm u)
          = borelCalculus T hT hg C hC hb' ((spectralDecompEquiv T hT).symm u) := by
        rw [h]
      have h1 : borelCalculus T hT hf C hC hb ((spectralDecompEquiv T hT).symm u)
          = (spectralDecompEquiv T hT).symm (directSumBorelCLM T hT hf C hC hb u) := by
        simp only [borelCalculus, ContinuousLinearMap.comp_apply,
          LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry]
        rw [LinearIsometryEquiv.apply_symm_apply, directSumBorelCLM_apply]
      have h2 : borelCalculus T hT hg C hC hb' ((spectralDecompEquiv T hT).symm u)
          = (spectralDecompEquiv T hT).symm (directSumBorelCLM T hT hg C hC hb' u) := by
        simp only [borelCalculus, ContinuousLinearMap.comp_apply,
          LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry]
        rw [LinearIsometryEquiv.apply_symm_apply, directSumBorelCLM_apply]
      rw [h1, h2] at h0
      exact (spectralDecompEquiv T hT).symm.injective (by simpa using h0)
    have hpiece : pieceOp T hT hf C hb ξ = pieceOp T hT hg C hb' ξ := by
      refine ContinuousLinearMap.ext fun v => ?_
      have hu : directSumBorelCLM T hT hf C hC hb (lp.single 2 ξ v)
          = directSumBorelCLM T hT hg C hC hb' (lp.single 2 ξ v) := by
        rw [hD]
      have hcoord : (directSumBorelFun T hT hf C hC hb (lp.single 2 ξ v)) ξ
          = (directSumBorelFun T hT hg C hC hb' (lp.single 2 ξ v)) ξ := by
        have h := congrArg
          (fun w : lp (Piece T hT (cyclicDecompSet T hT)) 2 => w ξ) hu
        rwa [directSumBorelCLM_apply, directSumBorelCLM_apply] at h
      rw [directSumBorelFun_apply, lp.single_apply_self,
        directSumBorelFun_apply, lp.single_apply_self] at hcoord
      exact hcoord
    exact (pieceOp_eq_iff T hT hf hb hg hb' ξ).mp hpiece
  · intro h
    have hD : directSumBorelCLM T hT hf C hC hb
        = directSumBorelCLM T hT hg C hC hb' := by
      refine ContinuousLinearMap.ext fun u => ?_
      refine Subtype.ext ?_
      funext ξ
      rw [directSumBorelCLM_apply, directSumBorelCLM_apply,
        directSumBorelFun_apply, directSumBorelFun_apply,
        (pieceOp_eq_iff T hT hf hb hg hb' ξ).mpr (h ξ)]
    refine ContinuousLinearMap.ext fun v => ?_
    have h1 : borelCalculus T hT hf C hC hb v
        = (spectralDecompEquiv T hT).symm (directSumBorelCLM T hT hf C hC hb
            ((spectralDecompEquiv T hT) v)) := by
      simp only [borelCalculus, ContinuousLinearMap.comp_apply,
        LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
        directSumBorelCLM_apply]
    have h2 : borelCalculus T hT hg C hC hb' v
        = (spectralDecompEquiv T hT).symm (directSumBorelCLM T hT hg C hC hb'
            ((spectralDecompEquiv T hT) v)) := by
      simp only [borelCalculus, ContinuousLinearMap.comp_apply,
        LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
        directSumBorelCLM_apply]
    rw [h1, h2, hD]

/-- **Equality of the pieces, with independent bounds**: the two symbols need
not share a bound.  The bound never enters the multiplication operator —
`multOp_eq_iff` takes only the `MemLp` facts — so the argument of
`pieceOp_eq_iff` goes through unchanged with one bound per symbol. -/
theorem pieceOp_eq_iff_independent (hf : Measurable f) (Cf : ℝ)
    (hb : ∀ x, ‖f x‖ ≤ Cf) {g : spectrum ℂ T → ℂ} (hg : Measurable g)
    (Cg : ℝ) (hb' : ∀ x, ‖g x‖ ≤ Cg) (ψ : S) :
    pieceOp T hT hf Cf hb ψ = pieceOp T hT hg Cg hb' ψ ↔
      f =ᵐ[spectralMeasure T hT (ψ : H)] g := by
  constructor
  · intro h
    have hM : multOp f (memLp_spectralMeasure T hT Cf hf hb (ψ : H))
        = multOp g (memLp_spectralMeasure T hT Cg hg hb' (ψ : H)) := by
      refine ContinuousLinearMap.ext fun u => ?_
      have h0 : pieceOp T hT hf Cf hb ψ ((cyclicUnitary T hT (ψ : H)) u)
          = pieceOp T hT hg Cg hb' ψ ((cyclicUnitary T hT (ψ : H)) u) := by
        rw [h]
      have h1 : pieceOp T hT hf Cf hb ψ ((cyclicUnitary T hT (ψ : H)) u)
          = (cyclicUnitary T hT (ψ : H))
              (multOp f (memLp_spectralMeasure T hT Cf hf hb (ψ : H)) u) := by
        simp only [pieceOp, ContinuousLinearMap.comp_apply,
          LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
          LinearIsometryEquiv.symm_apply_apply]
      have h2 : pieceOp T hT hg Cg hb' ψ ((cyclicUnitary T hT (ψ : H)) u)
          = (cyclicUnitary T hT (ψ : H))
              (multOp g (memLp_spectralMeasure T hT Cg hg hb' (ψ : H)) u) := by
        simp only [pieceOp, ContinuousLinearMap.comp_apply,
          LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
          LinearIsometryEquiv.symm_apply_apply]
      rw [h1, h2] at h0
      exact (cyclicUnitary T hT (ψ : H)).injective (by simpa using h0)
    exact (multOp_eq_iff (memLp_spectralMeasure T hT Cf hf hb (ψ : H))
      (memLp_spectralMeasure T hT Cg hg hb' (ψ : H))).mp hM
  · intro h
    have hM : multOp f (memLp_spectralMeasure T hT Cf hf hb (ψ : H))
        = multOp g (memLp_spectralMeasure T hT Cg hg hb' (ψ : H)) :=
      (multOp_eq_iff (memLp_spectralMeasure T hT Cf hf hb (ψ : H))
        (memLp_spectralMeasure T hT Cg hg hb' (ψ : H))).mpr h
    simp only [pieceOp]
    rw [hM]

/-- **Equality in the range of the Borel calculus, with independent bounds**:
the two symbols need not share a bound, and the equality is still the global
almost-everywhere agreement.  `pieceOp_eq_iff_independent` carries the same
statement at one summand; the transport along `spectralDecompEquiv` is that of
`borelCalculus_eq_iff` and never touches the bounds. -/
theorem borelCalculus_eq_iff_independent (hf : Measurable f) (Cf : ℝ) (hCf : 0 ≤ Cf)
    (hb : ∀ x, ‖f x‖ ≤ Cf) {g : spectrum ℂ T → ℂ} (hg : Measurable g)
    (Cg : ℝ) (hCg : 0 ≤ Cg) (hb' : ∀ x, ‖g x‖ ≤ Cg) :
    borelCalculus T hT hf Cf hCf hb = borelCalculus T hT hg Cg hCg hb' ↔
      ∀ ξ : cyclicDecompSet T hT, f =ᵐ[spectralMeasure T hT (ξ : H)] g := by
  classical
  constructor
  · intro h ξ
    have hD : directSumBorelCLM T hT hf Cf hCf hb
        = directSumBorelCLM T hT hg Cg hCg hb' := by
      refine ContinuousLinearMap.ext fun u => ?_
      have h0 : borelCalculus T hT hf Cf hCf hb ((spectralDecompEquiv T hT).symm u)
          = borelCalculus T hT hg Cg hCg hb' ((spectralDecompEquiv T hT).symm u) := by
        rw [h]
      have h1 : borelCalculus T hT hf Cf hCf hb ((spectralDecompEquiv T hT).symm u)
          = (spectralDecompEquiv T hT).symm
              (directSumBorelCLM T hT hf Cf hCf hb u) := by
        simp only [borelCalculus, ContinuousLinearMap.comp_apply,
          LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry]
        rw [LinearIsometryEquiv.apply_symm_apply, directSumBorelCLM_apply]
      have h2 : borelCalculus T hT hg Cg hCg hb' ((spectralDecompEquiv T hT).symm u)
          = (spectralDecompEquiv T hT).symm
              (directSumBorelCLM T hT hg Cg hCg hb' u) := by
        simp only [borelCalculus, ContinuousLinearMap.comp_apply,
          LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry]
        rw [LinearIsometryEquiv.apply_symm_apply, directSumBorelCLM_apply]
      rw [h1, h2] at h0
      exact (spectralDecompEquiv T hT).symm.injective (by simpa using h0)
    have hpiece : pieceOp T hT hf Cf hb ξ = pieceOp T hT hg Cg hb' ξ := by
      refine ContinuousLinearMap.ext fun v => ?_
      have hu : directSumBorelCLM T hT hf Cf hCf hb (lp.single 2 ξ v)
          = directSumBorelCLM T hT hg Cg hCg hb' (lp.single 2 ξ v) := by
        rw [hD]
      have hcoord : (directSumBorelFun T hT hf Cf hCf hb (lp.single 2 ξ v)) ξ
          = (directSumBorelFun T hT hg Cg hCg hb' (lp.single 2 ξ v)) ξ := by
        have h := congrArg
          (fun w : lp (Piece T hT (cyclicDecompSet T hT)) 2 => w ξ) hu
        rwa [directSumBorelCLM_apply, directSumBorelCLM_apply] at h
      rw [directSumBorelFun_apply, lp.single_apply_self,
        directSumBorelFun_apply, lp.single_apply_self] at hcoord
      exact hcoord
    exact (pieceOp_eq_iff_independent T hT hf Cf hb hg Cg hb' ξ).mp hpiece
  · intro h
    have hD : directSumBorelCLM T hT hf Cf hCf hb
        = directSumBorelCLM T hT hg Cg hCg hb' := by
      refine ContinuousLinearMap.ext fun u => ?_
      refine Subtype.ext ?_
      funext ξ
      rw [directSumBorelCLM_apply, directSumBorelCLM_apply,
        directSumBorelFun_apply, directSumBorelFun_apply,
        (pieceOp_eq_iff_independent T hT hf Cf hb hg Cg hb' ξ).mpr (h ξ)]
    refine ContinuousLinearMap.ext fun v => ?_
    have h1 : borelCalculus T hT hf Cf hCf hb v
        = (spectralDecompEquiv T hT).symm (directSumBorelCLM T hT hf Cf hCf hb
            ((spectralDecompEquiv T hT) v)) := by
      simp only [borelCalculus, ContinuousLinearMap.comp_apply,
        LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
        directSumBorelCLM_apply]
    have h2 : borelCalculus T hT hg Cg hCg hb' v
        = (spectralDecompEquiv T hT).symm (directSumBorelCLM T hT hg Cg hCg hb'
            ((spectralDecompEquiv T hT) v)) := by
      simp only [borelCalculus, ContinuousLinearMap.comp_apply,
        LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
        directSumBorelCLM_apply]
    rw [h1, h2, hD]

end IntegralForm


/-! ## 12. Multiplication by an indicator is the multiplication projection

The piece operators of §2 multiply by `f` on `L²(μ_ψ)` and then transport.  For
an indicator the multiplication is the *projection* of the multiplication PVM, so
the calculus is the projection of the cyclic PVM on each summand, not only at the
operator level of §13:

* `memLp_indicator_one` — the indicator of a measurable set is essentially
  bounded, so it is a legitimate symbol;
* `multOp_indicator_eq_mulProj` — `multOp 1_E = mulProj μ E` on `L²(μ)`, by
  `Lp.ext` on the defining a.e. formulas (`multOp_coeFn`, `proj_coeFn`) and
  `mulProj`'s `dif_pos`.
-/

section MultiplicationIndicator

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {E : Set α}

omit [InnerProductSpace ℂ H] in
/-- The indicator of a measurable set is essentially bounded. -/
theorem memLp_indicator_one (hE : MeasurableSet E) :
    MemLp (E.indicator fun _ => (1 : ℂ)) ⊤ μ :=
  memLp_top_of_bound (measurable_const.indicator hE).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun x => by
      by_cases hx : x ∈ E
      · rw [Set.indicator_of_mem hx]
        simp
      · rw [Set.indicator_of_notMem hx]
        simp)

omit [InnerProductSpace ℂ H] in
/-- **Multiplication by an indicator is the multiplication projection**:
`multOp 1_E = mulProj μ E` on `L²(μ)`. -/
theorem multOp_indicator_eq_mulProj (hE : MeasurableSet E)
    (hφ : MemLp (E.indicator fun _ => (1 : ℂ)) ⊤ μ) :
    multOp (E.indicator fun _ => (1 : ℂ)) hφ
      = BookProof.ChapterSpectralPvm.mulProj μ E := by
  rw [BookProof.ChapterSpectralPvm.mulProj, dif_pos hE]
  refine ContinuousLinearMap.ext fun f => ?_
  rw [BookProof.ChapterPvmCyclicUnitary.projL_apply]
  refine Lp.ext ?_
  filter_upwards [multOp_coeFn (E.indicator fun _ => (1 : ℂ)) hφ f,
    BookProof.ChapterMackeyQuasiInvariant.proj_coeFn μ hE f] with x h1 h2
  rw [h1, h2]
  by_cases hx : x ∈ E <;> simp [hx]

end MultiplicationIndicator

/-! ## 13. Indicator symbols: the calculus contains the projections

Section 11 makes the calculus faithful — it kills exactly the symbols that vanish
almost everywhere.  The opposite extreme is the **indicator** of a measurable
set, and there the calculus returns the projection of the PVM of `T`:

* `borelCalculus_indicator_inner` — the quadratic form of the calculus at the
  indicator of `E` is the quadratic form of `(spectralPvmGeneral T hT).p E`.
  The proof is the general quadratic form of §11 (`integral_pvmMeasure_…`),
  the integral of an indicator (`integral_indicator_const`) and the diagonal
  identity `pvmMeasure_inner_self`; no approximation step is needed.
* `borelCalculus_indicator_adjoint` — that operator is self-adjoint, because
  the conjugate of an indicator is the indicator itself and the calculus is a
  `*`-homomorphism on symbols (§8) together with the range equality of §2026-12-03g.
* `borelCalculus_indicator_eq_p` — hence the operators agree, not only their
  diagonal forms: two self-adjoint bounded operators with the same diagonal
  quadratic form are equal (`eq_of_inner_self_eq`, by polarization).

So the resolution of the identity of `T` is the calculus of its indicator
symbols.  Nothing here constructs a PVM out of the calculus: the statement is
that the two coincide on the indicators.
-/

section Indicator

variable (E : Set (spectrum ℂ T))

omit [CompleteSpace H] in
/-- The indicator of a measurable set is bounded by `1`. -/
theorem norm_indicator_one_le (z : spectrum ℂ T) :
    ‖E.indicator (fun _ => (1 : ℂ)) z‖ ≤ 1 := by
  by_cases hz : z ∈ E
  · rw [Set.indicator_of_mem hz]
    simp
  · rw [Set.indicator_of_notMem hz]
    simp

omit [CompleteSpace H] in
/-- The conjugate of an indicator is bounded by `1` as well. -/
theorem norm_conj_indicator_one_le (z : spectrum ℂ T) :
    ‖(starRingEnd ℂ) (E.indicator (fun _ => (1 : ℂ)) z)‖ ≤ 1 := by
  by_cases hz : z ∈ E
  · rw [Set.indicator_of_mem hz]
    simp
  · rw [Set.indicator_of_notMem hz]
    simp

/-- **The calculus at an indicator is the projection**, in quadratic form:
`⟪x, f(T) x⟫ = ⟪x, E(T) x⟫` when `f` is the indicator of `E`. -/
theorem borelCalculus_indicator_inner (hE : MeasurableSet E) (x : H) :
    ⟪x, borelCalculus T hT (measurable_const.indicator hE) 1 zero_le_one
      (norm_indicator_one_le T E) x⟫_ℂ
      = ⟪x, (spectralPvmGeneral T hT).p E x⟫_ℂ := by
  have hform := integral_pvmMeasure_spectralPvmGeneral T hT
    (f := E.indicator fun _ => (1 : ℂ)) (measurable_const.indicator hE)
    zero_le_one (norm_indicator_one_le T E) x
  rw [← hform, integral_indicator_const (1 : ℂ) hE,
    pvmMeasure_inner_self (spectralPvmGeneral T hT) x hE, Measure.real_def]
  simp

/-- **On one cyclic summand**: the calculus at an indicator is the projection of
the cyclic PVM, `1_E(T) = P_E` on the summand, not only on `H`. -/
theorem pieceOp_indicator_eq_cyclicPvm (hE : MeasurableSet E)
    (ψ : cyclicDecompSet T hT) (v : Piece T hT (cyclicDecompSet T hT) ψ) :
    pieceOp T hT (measurable_const.indicator hE) 1
      (norm_indicator_one_le T E) ψ v
      = (cyclicPvm T hT (ψ : H)).p E v := by
  have h1 : pieceOp T hT (measurable_const.indicator hE) 1
      (norm_indicator_one_le T E) ψ v
      = cyclicUnitary T hT (ψ : H)
          (multOp (E.indicator fun _ => (1 : ℂ))
            (memLp_spectralMeasure T hT 1 (measurable_const.indicator hE)
              (norm_indicator_one_le T E) (ψ : H))
            ((cyclicUnitary T hT (ψ : H)).symm v)) := rfl
  rw [h1, cyclicPvm_apply,
    multOp_indicator_eq_mulProj (μ := spectralMeasure T hT (ψ : H)) hE
      (memLp_spectralMeasure T hT 1 (measurable_const.indicator hE)
        (norm_indicator_one_le T E) (ψ : H))]
  simp only [mulPvm]

/-- A bounded operator that is symmetric on the inner product is self-adjoint. -/
theorem adjoint_eq_self_of_inner_symm {A : H →L[ℂ] H}
    (h : ∀ u v, ⟪A u, v⟫_ℂ = ⟪u, A v⟫_ℂ) : A.adjoint = A := by
  refine ContinuousLinearMap.ext fun y => ext_inner_left ℂ fun v => ?_
  rw [ContinuousLinearMap.adjoint_inner_right]
  exact h v y

/-- Two self-adjoint bounded operators with the same diagonal quadratic form
are equal (polarization). -/
theorem eq_of_inner_self_eq {S U : H →L[ℂ] H} (hS : S.adjoint = S)
    (hU : U.adjoint = U) (h : ∀ x, ⟪x, S x⟫_ℂ = ⟪x, U x⟫_ℂ) : S = U := by
  have hdiag : ∀ z, ⟪S z, z⟫_ℂ = ⟪U z, z⟫_ℂ := by
    intro z
    have h1 : ⟪S z, z⟫_ℂ = ⟪z, S z⟫_ℂ := by
      rw [← ContinuousLinearMap.adjoint_inner_right S z z, hS]
    have h2 : ⟪U z, z⟫_ℂ = ⟪z, U z⟫_ℂ := by
      rw [← ContinuousLinearMap.adjoint_inner_right U z z, hU]
    rw [h1, h2, h z]
  refine ContinuousLinearMap.ext fun x => ext_inner_right ℂ fun y => ?_
  have hS_pol : ⟪S x, y⟫_ℂ =
      (⟪S (x + y), x + y⟫_ℂ - ⟪S (x - y), x - y⟫_ℂ
        - Complex.I * ⟪S (x + Complex.I • y), x + Complex.I • y⟫_ℂ
        + Complex.I * ⟪S (x - Complex.I • y), x - Complex.I • y⟫_ℂ) / 4 :=
    inner_map_polarization' S.toLinearMap x y
  have hU_pol : ⟪U x, y⟫_ℂ =
      (⟪U (x + y), x + y⟫_ℂ - ⟪U (x - y), x - y⟫_ℂ
        - Complex.I * ⟪U (x + Complex.I • y), x + Complex.I • y⟫_ℂ
        + Complex.I * ⟪U (x - Complex.I • y), x - Complex.I • y⟫_ℂ) / 4 :=
    inner_map_polarization' U.toLinearMap x y
  rw [hS_pol, hU_pol]
  simp only [hdiag]

/-- The calculus at an indicator is self-adjoint: the conjugate of an indicator
is the indicator, so the adjoint of the operator is the operator. -/
theorem borelCalculus_indicator_adjoint (hE : MeasurableSet E) :
    (borelCalculus T hT (measurable_const.indicator hE) 1 zero_le_one
      (norm_indicator_one_le T E)).adjoint
      = borelCalculus T hT (measurable_const.indicator hE) 1 zero_le_one
        (norm_indicator_one_le T E) := by
  rw [← borelCalculus_conj_adjoint T hT (f := E.indicator fun _ => (1 : ℂ))
    (measurable_const.indicator hE) zero_le_one (norm_indicator_one_le T E)
    (norm_conj_indicator_one_le T E)]
  refine (borelCalculus_eq_iff_independent T hT
    (Complex.continuous_conj.measurable.comp (measurable_const.indicator hE))
    1 zero_le_one (norm_conj_indicator_one_le T E)
    (measurable_const.indicator hE) 1 zero_le_one
    (norm_indicator_one_le T E)).mpr fun ξ => ?_
  refine Filter.Eventually.of_forall fun z => ?_
  by_cases hz : z ∈ E
  · simp [Set.indicator_of_mem hz]
  · simp [hz]

/-- **The calculus reproduces the PVM**: on the indicator of a measurable set
the bounded Borel calculus of `T` is the projection of `E`. -/
theorem borelCalculus_indicator_eq_p (hE : MeasurableSet E) :
    borelCalculus T hT (measurable_const.indicator hE) 1 zero_le_one
      (norm_indicator_one_le T E) = (spectralPvmGeneral T hT).p E :=
  eq_of_inner_self_eq (borelCalculus_indicator_adjoint T hT E hE)
    (adjoint_eq_self_of_inner_symm fun u v => (spectralPvmGeneral T hT).symm hE u v)
    (borelCalculus_indicator_inner T hT E hE)

end Indicator


/-! ## 14. The indicator operators satisfy the PVM's two laws

Section 13 identifies the calculus at an indicator with the projection.  The
calculus is already an algebra of symbols (§5–§6): unital, multiplicative and
`*`-preserving.  Read on indicators, that algebra *derives* the two laws the PVM
axioms state for its projections, rather than assuming them:

* `borelCalculus_indicator_mul` — `1_E(T) · 1_F(T) = 1_{E∩F}(T)`, from
  `borelCalculus_mul` and the a.e. identity `1_E · 1_F = 1_{E∩F}` (through the
  range equality with independent bounds);
* `pvm_indicator_mul` — the PVM's **multiplicativity on intersections**
  `P(E) P(F) = P(E ∩ F)` (`Pvm.inter`), rewritten through §13's identity;
* `borelCalculus_indicator_hasSum` — the calculus's indicator operators are
  **strongly countably additive**: for pairwise disjoint measurable `g i`,
  `HasSum (fun i ↦ 1_{g i}(T) x) (1_{⋃ g i}(T) x)`.  This is the PVM's own
  countable additivity (`Pvm.hasSum`) read through §13, so the calculus matches
  the PVM on indicators in both laws and not only setwise.
-/

section IndicatorLaws

variable (E F : Set (spectrum ℂ T))

/-- The two indicator symbols multiply: `1_E · 1_F = 1_{E∩F}` almost everywhere,
so their operators compose. -/
theorem borelCalculus_indicator_mul (hE : MeasurableSet E) (hF : MeasurableSet F) :
    (borelCalculus T hT (measurable_const.indicator hE) 1 zero_le_one
        (norm_indicator_one_le T E))
      * (borelCalculus T hT (measurable_const.indicator hF) 1 zero_le_one
        (norm_indicator_one_le T F))
      = borelCalculus T hT (measurable_const.indicator (hE.inter hF)) 1 zero_le_one
        (norm_indicator_one_le T (E ∩ F)) := by
  have hb₁₂ : ∀ z, ‖E.indicator (fun _ => (1 : ℂ)) z * F.indicator (fun _ => (1 : ℂ)) z‖
      ≤ 1 * 1 := by
    intro z
    rw [norm_mul]
    exact mul_le_mul (norm_indicator_one_le T E z) (norm_indicator_one_le T F z)
      (norm_nonneg _) zero_le_one
  have hae : ∀ ξ : cyclicDecompSet T hT,
      (fun z => E.indicator (fun _ => (1 : ℂ)) z * F.indicator (fun _ => (1 : ℂ)) z)
        =ᵐ[spectralMeasure T hT (ξ : H)]
          fun z => (E ∩ F).indicator (fun _ => (1 : ℂ)) z := by
    intro ξ
    refine Filter.Eventually.of_forall fun z => ?_
    by_cases hz : z ∈ E <;> by_cases hz' : z ∈ F <;> simp [hz, hz']
  refine ContinuousLinearMap.ext fun x => ?_
  rw [ContinuousLinearMap.mul_apply]
  rw [← borelCalculus_mul T hT (measurable_const.indicator hE)
    (norm_indicator_one_le T E) zero_le_one (measurable_const.indicator hF)
    (norm_indicator_one_le T F) zero_le_one hb₁₂ x]
  exact congrArg (fun A : H →L[ℂ] H => A x) ((borelCalculus_eq_iff_independent T hT
    ((measurable_const.indicator hE).mul (measurable_const.indicator hF))
    (1 * 1) (mul_nonneg zero_le_one zero_le_one) hb₁₂
    (measurable_const.indicator (hE.inter hF)) 1 zero_le_one
    (norm_indicator_one_le T (E ∩ F))).mpr hae)

/-- **The PVM's multiplicativity on intersections, from the calculus**:
`P(E) P(F) = P(E ∩ F)`. -/
theorem pvm_indicator_mul (hE : MeasurableSet E) (hF : MeasurableSet F) :
    (spectralPvmGeneral T hT).p E * (spectralPvmGeneral T hT).p F
      = (spectralPvmGeneral T hT).p (E ∩ F) := by
  rw [← borelCalculus_indicator_eq_p T hT E hE,
    ← borelCalculus_indicator_eq_p T hT F hF,
    ← borelCalculus_indicator_eq_p T hT (E ∩ F) (hE.inter hF)]
  exact borelCalculus_indicator_mul T hT E F hE hF

/-- **Strong countable additivity of the indicator operators**: for pairwise
disjoint measurable sets the calculus's indicators add up to the indicator of the
union, which is the PVM's `Pvm.hasSum` read through §13. -/
theorem borelCalculus_indicator_hasSum {g : ℕ → Set (spectrum ℂ T)}
    (hg : ∀ i, MeasurableSet (g i)) (hdisj : Pairwise (Function.onFun Disjoint g))
    (x : H) :
    HasSum (fun i => borelCalculus T hT (measurable_const.indicator (hg i)) 1 zero_le_one
        (norm_indicator_one_le T (g i)) x)
      (borelCalculus T hT (measurable_const.indicator (MeasurableSet.iUnion hg)) 1
        zero_le_one (norm_indicator_one_le T (⋃ i, g i)) x) := by
  have hfun : (fun i => (spectralPvmGeneral T hT).p (g i) x)
      = fun i => borelCalculus T hT (measurable_const.indicator (hg i)) 1 zero_le_one
          (norm_indicator_one_le T (g i)) x := by
    funext i
    exact congrArg (fun A : H →L[ℂ] H => A x)
      (borelCalculus_indicator_eq_p T hT (g i) (hg i)).symm
  rw [borelCalculus_indicator_eq_p T hT (⋃ i, g i) (MeasurableSet.iUnion hg), ← hfun]
  exact (spectralPvmGeneral T hT).hasSum g hg hdisj x

end IndicatorLaws

end BookProof.ChapterBorelFunctionalCalculus
