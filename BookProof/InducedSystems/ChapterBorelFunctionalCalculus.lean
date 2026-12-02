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

end BookProof.ChapterBorelFunctionalCalculus
