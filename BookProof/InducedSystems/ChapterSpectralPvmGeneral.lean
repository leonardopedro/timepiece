import Mathlib
import BookProof.ChapterCyclicDecomposition
import BookProof.ChapterCyclicDirectSum
import BookProof.ChapterSpectralDirectSum
import BookProof.ChapterSpectralPvm

/-!
# The spectral PVM of a general normal operator, piece by piece

There is exactly **one** cyclic-decomposition module in this corpus,
`BookProof.ChapterCyclicDecomposition`, and exactly one assembly module on top of it,
`BookProof.ChapterSpectralDirectSum`.  This chapter does not restate either of them: the
pieces it needs are `cyclicSubspace` (the closed span of `{f(T)ξ}`), its completeness, the
unitary `cyclicUnitary : L²(μ_ξ) ≃ₗᵢ[ℂ] cyclicSubspace ξ` of a single summand, and the
fact that the cyclic subspaces of an orthogonal cyclic family are a Hilbert sum with the
ambient space.

On top of that the projection-valued measure is built in two steps:

* **A PVM on every cyclic summand.**  The multiplication PVM `mulPvm (spectralMeasure T hT ψ)`
  of `BookProof.ChapterSpectralPvm` is transported along `cyclicUnitary T hT ψ`.  This is
  `cyclicPvm T hT ψ`, a `Pvm (spectrum ℂ T) (cyclicSubspace T hT ψ)`.
* **The direct sum.**  The pieces are assembled on the `ℓ²`-sum
  `lp (fun ψ : S ↦ cyclicSubspace T hT ψ) 2`, which is unitarily `H` by
  `cyclicHilbertEquiv`, and the result is transported back to `H`.

Everything in this file is `sorry`-free and uses only the standard axioms.
-/

open MeasureTheory
open scoped InnerProductSpace

namespace BookProof.ChapterSpectralPvmGeneral

open BookProof.ChapterCyclicDecomposition
open BookProof.ChapterCyclicDirectSum
open BookProof.ChapterPvmMeasure
open BookProof.ChapterSpectralDirectSum
open BookProof.ChapterSpectralMultiplication
open BookProof.ChapterSpectralPvm

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (T : H →L[ℂ] H) (hT : IsStarNormal T)

/-! ## 1. The PVM of a cyclic summand

The unitary and its basic properties live in `BookProof.ChapterSpectralDirectSum`
(`cyclicUnitary`, `cyclicUnitary_toLp`), which is itself built on the single
`ChapterCyclicDecomposition` module.  Nothing is restated here. -/

/-- **The projection-valued measure of a cyclic summand.**  The multiplication
measure on `L²(μ)` transported by the unitary of the piece; on the cyclic subspace
`V ψ` it is the spectral PVM of the restricted operator. -/
noncomputable def cyclicPvm (ψ : H) :
    Pvm (spectrum ℂ T) (cyclicSubspace T hT ψ) :=
  pvmTransport (mulPvm (spectralMeasure T hT ψ)) (cyclicUnitary T hT ψ)

@[simp] theorem cyclicPvm_apply (ψ : H) (E : Set (spectrum ℂ T))
    (u : cyclicSubspace T hT ψ) :
    (cyclicPvm T hT ψ).p E u
      = cyclicUnitary T hT ψ
          ((mulPvm (spectralMeasure T hT ψ)).p E ((cyclicUnitary T hT ψ).symm u)) :=
  rfl

/-- The piece is (by construction) the transport of the multiplication PVM, so its
projections are compressions `U M_{1_E} U⁻¹` of multiplication operators. -/
theorem cyclicPvm_apply_eq (ψ : H) (E : Set (spectrum ℂ T))
    (u : Lp ℂ 2 (spectralMeasure T hT ψ)) :
    (cyclicPvm T hT ψ).p E (cyclicUnitary T hT ψ u)
      = cyclicUnitary T hT ψ ((mulPvm (spectralMeasure T hT ψ)).p E u) := by
  rw [cyclicPvm_apply, LinearIsometryEquiv.symm_apply_apply]

/-! ## 2. The direct sum: a PVM on the `ℓ²`-sum of the cyclic summands -/

section DirectSum

variable {S : Set H}

/-- The cyclic summands of an orthogonal cyclic family, as a type family. -/
abbrev Piece (S : Set H) : S → Type _ := fun x => cyclicSubspace T hT (x : H)

theorem summable_norm_sq_of_mem_lp (u : lp (Piece (T := T) (hT := hT) S) 2) :
    Summable fun x : S => ‖u x‖ ^ 2 := by
  have h : Memℓp (↑u : ∀ x : S, Piece (T := T) (hT := hT) S x) 2 := lp.memℓp u
  have h2 := h.summable (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)
  simpa [show (2 : ENNReal).toReal = 2 by norm_num] using h2

/-- The coordinatewise operator `u ↦ (pˣ E uˣ)` on the `ℓ²`-sum, for a measurable `E`. -/
noncomputable def directSumFunCore (E : Set (spectrum ℂ T)) (hE : MeasurableSet E)
    (u : lp (Piece (T := T) (hT := hT) S) 2) :
    lp (Piece (T := T) (hT := hT) S) 2 :=
  ⟨fun x : S => (cyclicPvm T hT (x : H)).p E (u x), by
    refine memℓp_gen (p := 2) ?_
    have hsum : Summable fun x : S =>
        ‖(cyclicPvm T hT (x : H)).p E (u x)‖ ^ 2 :=
      Summable.of_nonneg_of_le (fun x => by positivity) (fun x =>
        pow_le_pow_left₀ (norm_nonneg _) (Pvm.norm_apply_le _ hE (u x)) 2)
        (summable_norm_sq_of_mem_lp T hT u)
    simpa [show (2 : ENNReal).toReal = 2 by norm_num] using hsum⟩

/-- The coordinatewise operator `u ↦ (pˣ E uˣ)`, zero on the non-measurable sets
(where the `Pvm` structure never asks anything). -/
noncomputable def directSumFun (E : Set (spectrum ℂ T))
    (u : lp (Piece (T := T) (hT := hT) S) 2) :
    lp (Piece (T := T) (hT := hT) S) 2 := by
  classical
  exact if hE : MeasurableSet E then directSumFunCore T hT E hE u else 0

theorem directSumFun_of_measurable {E : Set (spectrum ℂ T)} (hE : MeasurableSet E)
    (u : lp (Piece (T := T) (hT := hT) S) 2) :
    (↑(directSumFun T hT E u) : ∀ x : S, Piece (T := T) (hT := hT) S x)
      = fun x : S => (cyclicPvm T hT (x : H)).p E (u x) := by
  rw [directSumFun, dif_pos hE]
  rfl

/-- **The squared norm of the direct sum.**  The pieces are mutually orthogonal
inside every summand, so the square of the norm of `p E u` is the sum over the
pieces of the squares of their norms. -/
theorem norm_directSumFun_sq {E : Set (spectrum ℂ T)} (hE : MeasurableSet E)
    (u : lp (Piece (T := T) (hT := hT) S) 2) :
    ‖directSumFun T hT E u‖ ^ 2
      = ∑' x : S, ‖(cyclicPvm T hT (x : H)).p E (u x)‖ ^ 2 := by
  have hp : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
  have h : ‖directSumFun T hT E u‖ ^ (2 : ℝ)
      = ∑' i : S, ‖(directSumFun T hT E u) i‖ ^ (2 : ℝ) := by
    simpa only [show (2 : ENNReal).toReal = 2 by norm_num] using
      (lp.norm_rpow_eq_tsum (p := 2) hp (directSumFun T hT E u))
  rw [← Real.rpow_ofNat (‖directSumFun T hT E u‖) 2, h]
  refine tsum_congr fun x => ?_
  rw [congrFun (directSumFun_of_measurable T hT hE u) x, Real.rpow_ofNat]

/-- **The direct sum is a contraction**: `‖p E u‖ ≤ ‖u‖`. -/
theorem norm_directSumFun_le {E : Set (spectrum ℂ T)} (hE : MeasurableSet E)
    (u : lp (Piece (T := T) (hT := hT) S) 2) :
    ‖directSumFun T hT E u‖ ≤ ‖u‖ := by
  have hu : Summable fun x : S => ‖u x‖ ^ 2 := summable_norm_sq_of_mem_lp T hT u
  have hwu : Summable fun x : S =>
      ‖(cyclicPvm T hT (x : H)).p E (u x)‖ ^ 2 :=
    Summable.of_nonneg_of_le (fun x => by positivity) (fun x =>
      pow_le_pow_left₀ (norm_nonneg _) (Pvm.norm_apply_le _ hE (u x)) 2) hu
  have hle : ∑' x : S, ‖(cyclicPvm T hT (x : H)).p E (u x)‖ ^ 2
      ≤ ∑' x : S, ‖u x‖ ^ 2 :=
    Summable.tsum_le_tsum (fun x =>
      pow_le_pow_left₀ (norm_nonneg _) (Pvm.norm_apply_le _ hE (u x)) 2) hwu hu
  have hu2 : ‖u‖ ^ 2 = ∑' x : S, ‖u x‖ ^ 2 := by
    have hp : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
    have h := lp.hasSum_norm (p := 2) hp u
    rw [show (2 : ENNReal).toReal = 2 by norm_num, Real.rpow_ofNat] at h
    refine h.tsum_eq.symm.trans (tsum_congr fun x => ?_)
    rw [Real.rpow_ofNat]
  rw [← Real.sqrt_sq (norm_nonneg (directSumFun T hT E u)),
    ← Real.sqrt_sq (norm_nonneg u)]
  exact Real.sqrt_le_sqrt (by rw [norm_directSumFun_sq T hT hE u, hu2]; exact hle)

/-- The direct sum, as a continuous linear operator. -/
noncomputable def directSumCLM (E : Set (spectrum ℂ T)) :
    lp (Piece (T := T) (hT := hT) S) 2 →L[ℂ]
      lp (Piece (T := T) (hT := hT) S) 2 := by
  classical
  exact if hE : MeasurableSet E then
    LinearMap.mkContinuous
      { toFun := directSumFun T hT E
        map_add' := by
          intro u v
          have hfun : ∀ w : lp (Piece (T := T) (hT := hT) S) 2,
              (↑(directSumFun T hT E w) : ∀ x : S, Piece (T := T) (hT := hT) S x)
                = fun x : S => (cyclicPvm T hT (x : H)).p E (w x) :=
            fun w => directSumFun_of_measurable T hT hE w
          refine lp.ext (funext fun x => ?_)
          simp only [lp.coeFn_add, Pi.add_apply, hfun]
          exact map_add ((cyclicPvm T hT (x : H)).p E) (u x) (v x)
        map_smul' := by
          intro c u
          have hfun : ∀ w : lp (Piece (T := T) (hT := hT) S) 2,
              (↑(directSumFun T hT E w) : ∀ x : S, Piece (T := T) (hT := hT) S x)
                = fun x : S => (cyclicPvm T hT (x : H)).p E (w x) :=
            fun w => directSumFun_of_measurable T hT hE w
          refine lp.ext (funext fun x => ?_)
          simp only [lp.coeFn_smul, Pi.smul_apply, hfun]
          exact map_smul ((cyclicPvm T hT (x : H)).p E) c (u x) }
      1 fun u => by
        rw [one_mul]
        exact norm_directSumFun_le T hT hE u
  else 0

theorem directSumCLM_apply_of_measurable {E : Set (spectrum ℂ T)} (hE : MeasurableSet E)
    (u : lp (Piece (T := T) (hT := hT) S) 2) :
    directSumCLM T hT E u = directSumFun T hT E u := by
  rw [directSumCLM, dif_pos hE]
  rfl

/-- The pieces attached to disjoint measurable sets are orthogonal. -/
theorem inner_directSumFun_eq_zero {A B : Set (spectrum ℂ T)} (hA : MeasurableSet A)
    (hB : MeasurableSet B) (hd : Disjoint A B)
    (u v : lp (Piece (T := T) (hT := hT) S) 2) :
    ⟪directSumFun T hT A u, directSumFun T hT B v⟫_ℂ = 0 := by
  rw [lp.inner_eq_tsum, directSumFun_of_measurable T hT hA,
    directSumFun_of_measurable T hT hB]
  exact (tsum_congr fun x : S =>
    Pvm.inner_eq_zero (cyclicPvm T hT (x : H)) hA hB hd (u x) (v x)).trans tsum_zero

/-- The coordinate projection on the `ℓ²`-sum, as a contraction. -/
noncomputable def coordCLM (x : S) :
    lp (Piece (T := T) (hT := hT) S) 2 →L[ℂ] Piece (T := T) (hT := hT) S x :=
  LinearMap.mkContinuous
    { toFun := fun u => u x
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl } 1 fun u => by
    rw [one_mul]
    exact lp.norm_apply_le_norm (by norm_num) u x

@[simp] theorem coordCLM_apply (x : S) (u : lp (Piece (T := T) (hT := hT) S) 2) :
    coordCLM T hT x u = u x := by
  rw [coordCLM, LinearMap.mkContinuous_apply]
  rfl

/-- **The direct sum is strongly countably additive**, unconditionally: the
`ENNReal` double sum of the squared piece norms is exchanged and read back. -/
theorem hasSum_directSumFun (f : ℕ → Set (spectrum ℂ T))
    (hf : ∀ i, MeasurableSet (f i)) (hdisj : Pairwise (Function.onFun Disjoint f))
    (u : lp (Piece (T := T) (hT := hT) S) 2) :
    HasSum (fun n => directSumFun T hT (f n) u)
      (directSumFun T hT (⋃ i, f i) u) := by
  classical
  set g : ℕ → lp (Piece (T := T) (hT := hT) S) 2 :=
    fun n => directSumFun T hT (f n) u with hg
  set b : lp (Piece (T := T) (hT := hT) S) 2 :=
    directSumFun T hT (⋃ i, f i) u with hb
  have hu : Summable fun x : S => ‖u x‖ ^ 2 := summable_norm_sq_of_mem_lp T hT u
  have hfsq : ∀ n : ℕ, Summable fun x : S =>
      ‖(cyclicPvm T hT (x : H)).p (f n) (u x)‖ ^ 2 := fun n =>
    Summable.of_nonneg_of_le (fun x => by positivity) (fun x =>
      pow_le_pow_left₀ (norm_nonneg _) (Pvm.norm_apply_le _ (hf n) (u x)) 2) hu
  have hbsq : Summable fun x : S =>
      ‖(cyclicPvm T hT (x : H)).p (⋃ i, f i) (u x)‖ ^ 2 :=
    Summable.of_nonneg_of_le (fun x => by positivity) (fun x =>
      pow_le_pow_left₀ (norm_nonneg _)
        (Pvm.norm_apply_le _ (MeasurableSet.iUnion hf) (u x)) 2) hu
  have hfib : ∀ x : S,
      HasSum (fun n : ℕ => ‖(cyclicPvm T hT (x : H)).p (f n) (u x)‖ ^ 2)
        (‖(cyclicPvm T hT (x : H)).p (⋃ i, f i) (u x)‖ ^ 2) := fun x =>
    BookProof.ChapterOrthogonalSums.hasSum_norm_sq_of_hasSum
      ((cyclicPvm T hT (x : H)).hasSum f hf hdisj (u x))
      (fun i j hij => Pvm.inner_eq_zero (cyclicPvm T hT (x : H)) (hf i) (hf j)
        (hdisj hij) (u x) (u x))
  have htotalE : ∑' n : ℕ, ENNReal.ofReal (‖g n‖ ^ 2) = ENNReal.ofReal (‖b‖ ^ 2) := by
    have hleft : ∑' n : ℕ, ENNReal.ofReal (‖g n‖ ^ 2)
        = ∑' n : ℕ, ∑' x : S,
            ENNReal.ofReal (‖(cyclicPvm T hT (x : H)).p (f n) (u x)‖ ^ 2) := by
      refine tsum_congr fun n => ?_
      rw [norm_directSumFun_sq T hT (hf n) u]
      exact ENNReal.ofReal_tsum_of_nonneg (fun x => by positivity) (hfsq n)
    rw [hleft, ENNReal.tsum_comm, norm_directSumFun_sq T hT (MeasurableSet.iUnion hf) u]
    rw [ENNReal.ofReal_tsum_of_nonneg (fun x => by positivity) hbsq]
    exact tsum_congr fun x => by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) (hfib x).summable]
      exact congrArg ENNReal.ofReal (hfib x).tsum_eq
  have htop : ∑' n : ℕ, ENNReal.ofReal (‖g n‖ ^ 2) ≠ ⊤ := by
    rw [htotalE]
    exact ENNReal.ofReal_lt_top.ne
  have htoReal : ∀ n : ℕ, (ENNReal.ofReal (‖g n‖ ^ 2)).toReal = ‖g n‖ ^ 2 :=
    fun n => ENNReal.toReal_ofReal (by positivity)
  have hsummable : Summable fun n : ℕ => ‖g n‖ ^ 2 := by
    have h := ENNReal.summable_toReal htop
    simpa only [htoReal] using h
  have htsum : ∑' n : ℕ, ‖g n‖ ^ 2 = ‖b‖ ^ 2 := by
    have h := ENNReal.tsum_toReal_eq (f := fun n => ENNReal.ofReal (‖g n‖ ^ 2))
      (fun n => ENNReal.ofReal_lt_top.ne)
    rw [htotalE, ENNReal.toReal_ofReal (by positivity)] at h
    rw [h]
    exact tsum_congr fun n => (htoReal n).symm
  have hsq : HasSum (fun n : ℕ => ‖g n‖ ^ 2) (‖b‖ ^ 2) := by
    have h := hsummable.hasSum
    rwa [htsum] at h
  have horth : ∀ m n : ℕ, m ≠ n → ⟪g m, g n⟫_ℂ = 0 := fun m n hmn =>
    inner_directSumFun_eq_zero T hT (hf m) (hf n) (hdisj hmn) u u
  have hsumg : Summable g :=
    BookProof.ChapterSpectralPvm.summable_of_pairwise_orthogonal_norm_sq
      g horth hsummable
  have hlim : (∑' n : ℕ, g n) = b := by
    refine lp.ext (funext fun x => ?_)
    have h1 : HasSum (fun n => g n x) ((∑' n : ℕ, g n) x) := by
      have h := (coordCLM T hT x).hasSum hsumg.hasSum
      simpa only [coordCLM_apply] using h
    have h2 : HasSum (fun n => g n x) (b x) := by
      have h := (cyclicPvm T hT (x : H)).hasSum f hf hdisj (u x)
      have hg' : (fun n => g n x)
          = fun n => (cyclicPvm T hT (x : H)).p (f n) (u x) := by
        funext n
        rw [hg]
        exact congrFun (directSumFun_of_measurable T hT (hf n) u) x
      have hb' : b x = (cyclicPvm T hT (x : H)).p (⋃ i, f i) (u x) := by
        rw [hb]
        exact congrFun (directSumFun_of_measurable T hT (MeasurableSet.iUnion hf) u) x
      rw [hg', hb']
      exact h
    exact h1.unique h2
  simpa only [hlim] using hsumg.hasSum

/-- **The projection-valued measure on the `ℓ²`-sum** of the cyclic summands. -/
noncomputable def directSumPvm :
    Pvm (spectrum ℂ T) (lp (Piece (T := T) (hT := hT) S) 2) where
  p := directSumCLM T hT
  symm := by
    intro E hE u v
    rw [directSumCLM_apply_of_measurable T hT hE,
      directSumCLM_apply_of_measurable T hT hE,
      lp.inner_eq_tsum, lp.inner_eq_tsum,
      directSumFun_of_measurable T hT hE, directSumFun_of_measurable T hT hE]
    exact tsum_congr fun x =>
      Pvm.symm (cyclicPvm T hT (x : H)) hE (u x) (v x)
  inter := by
    intro E F hE hF u
    rw [directSumCLM_apply_of_measurable T hT hE,
      directSumCLM_apply_of_measurable T hT hF,
      directSumCLM_apply_of_measurable T hT (hE.inter hF)]
    refine lp.ext (funext fun x => ?_)
    rw [directSumFun_of_measurable T hT hE, directSumFun_of_measurable T hT hF,
      directSumFun_of_measurable T hT (hE.inter hF)]
    exact Pvm.inter (cyclicPvm T hT (x : H)) hE hF (u x)
  univ := by
    intro u
    rw [directSumCLM_apply_of_measurable T hT MeasurableSet.univ]
    refine lp.ext (funext fun x => ?_)
    rw [directSumFun_of_measurable T hT MeasurableSet.univ]
    exact Pvm.univ (cyclicPvm T hT (x : H)) (u x)
  hasSum := fun f hf hdisj u => by
    have h := hasSum_directSumFun T hT f hf hdisj u
    have hg : (fun n => directSumCLM T hT (f n) u)
        = fun n => directSumFun T hT (f n) u :=
      funext fun n => directSumCLM_apply_of_measurable T hT (hf n) u
    have hb : directSumCLM T hT (⋃ i, f i) u
        = directSumFun T hT (⋃ i, f i) u :=
      directSumCLM_apply_of_measurable T hT (MeasurableSet.iUnion hf) u
    rw [hg, hb]
    exact h

/-- **The scalar measure of the direct sum is the sum of the piece measures.**  The
pieces are mutually orthogonal inside every summand (`inner_directSumFun_eq_zero`), so
`‖p E u‖²` is the sum of the squared piece norms (`norm_directSumFun_sq`) and
`ENNReal.ofReal` commutes with that summable family.  Stated on measurable sets; the
measures agree everywhere by `Measure.ext`. -/
theorem pvmMeasure_directSumPvm (u : lp (Piece (T := T) (hT := hT) S) 2)
    {E : Set (spectrum ℂ T)} (hE : MeasurableSet E) :
    pvmMeasure (directSumPvm T hT) u E
      = ∑' x : S, pvmMeasure (cyclicPvm T hT (x : H)) (u x) E := by
  have hsum : Summable fun x : S =>
      ‖(cyclicPvm T hT (x : H)).p E (u x)‖ ^ 2 := by
    have h := summable_norm_sq_of_mem_lp T hT u
    exact Summable.of_nonneg_of_le (fun x => by positivity) (fun x =>
      pow_le_pow_left₀ (norm_nonneg _) (Pvm.norm_apply_le _ hE (u x)) 2) h
  rw [pvmMeasure_apply (directSumPvm T hT) u hE]
  change ENNReal.ofReal (‖directSumCLM T hT E u‖ ^ 2)
      = ∑' x : S, pvmMeasure (cyclicPvm T hT (x : H)) (u x) E
  rw [directSumCLM_apply_of_measurable T hT hE, norm_directSumFun_sq T hT hE u,
    ENNReal.ofReal_tsum_of_nonneg (fun x => by positivity) hsum]
  exact tsum_congr fun x => (pvmMeasure_apply (cyclicPvm T hT (x : H)) (u x) hE).symm

end DirectSum

/-! ## 3. The general PVM and its scalar measure

The cyclic decomposition `exists_cyclic_decomposition` writes `H` as the Hilbert sum
of cyclic summands.  The chosen family is named here so that the statements below can
refer to the summands of the assembled PVM without repeating the choice. -/

/-- The cyclic family chosen by `exists_cyclic_decomposition`: the summands `H` is
decomposed into. -/
noncomputable def cyclicDecompSet : Set H :=
  Classical.choose (exists_cyclic_decomposition T hT)

/-- The chosen family is orthogonal, cyclic and made of unit vectors. -/
theorem orthogonalCyclicFamily_cyclicDecompSet :
    OrthogonalCyclicFamily T hT (cyclicDecompSet T hT) :=
  (Classical.choose_spec (exists_cyclic_decomposition T hT)).1

/-- The cyclic subspaces of the chosen family are total. -/
theorem iSup_cyclicDecompSet_topologicalClosure :
    (⨆ x ∈ cyclicDecompSet T hT, cyclicSubspace T hT x).topologicalClosure = ⊤ :=
  (Classical.choose_spec (exists_cyclic_decomposition T hT)).2

/-- The unitary `H ≃ ℓ²(cyclic summands)` of the chosen decomposition. -/
noncomputable def spectralDecompEquiv :
    H ≃ₗᵢ[ℂ] lp (fun x : cyclicDecompSet T hT => cyclicSubspace T hT (x : H)) 2 :=
  cyclicHilbertEquiv T hT (orthogonalCyclicFamily_cyclicDecompSet T hT)
    (iSup_cyclicDecompSet_topologicalClosure T hT)

/-- **The spectral projection-valued measure of an arbitrary normal bounded operator.**
The cyclic decomposition `exists_cyclic_decomposition` writes `H` as the Hilbert sum of
cyclic summands, `directSumPvm` assembles the piece PVMs on that `ℓ²`-sum, and
`cyclicHilbertEquiv` carries the result back to `H`.  No cyclic vector and no
separability are assumed. -/
noncomputable def spectralPvmGeneral : Pvm (spectrum ℂ T) H :=
  pvmTransport (directSumPvm T hT (S := cyclicDecompSet T hT))
    (spectralDecompEquiv T hT).symm

/-- **The scalar measure is the sum of the piece measures.**  Transport does not
change the scalar measure (`pvmMeasure_pvmTransport`) and the direct sum's scalar
measure is the sum of the piece measures (`pvmMeasure_directSumPvm`), so for
`ψ : H` the measure `E ↦ ‖p E ψ‖²` of `spectralPvmGeneral` is the sum over the
cyclic summands of the piece measures of the components of `ψ` in the decomposition.
Stated on measurable sets; the measures agree everywhere by `Measure.ext`. -/
theorem pvmMeasure_spectralPvmGeneral (ψ : H) {E : Set (spectrum ℂ T)}
    (hE : MeasurableSet E) :
    pvmMeasure (spectralPvmGeneral T hT) ψ E
      = ∑' x : cyclicDecompSet T hT,
          pvmMeasure (cyclicPvm T hT (x : H)) ((spectralDecompEquiv T hT ψ) x) E := by
  rw [spectralPvmGeneral, pvmMeasure_pvmTransport]
  exact pvmMeasure_directSumPvm T hT (S := cyclicDecompSet T hT)
    (spectralDecompEquiv T hT ψ) hE

end BookProof.ChapterSpectralPvmGeneral
