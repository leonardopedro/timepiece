import BookProof.Phi4.ChapterScalarSirkIntegration

/-!
# The momentum constraint (`P_tot = 0`) as a gauge symmetry of `φ⁴`

In the continuous-momentum nested Fock-space formalism (`book.tex`, Chapter 2 &
`BookProof.Phi4.momContModel`), the total field configuration `φ` lives at each spatial
momentum mode `k ∈ ℝ³` decoupled from `∂/∂k`: `momContModel` acts on `L²(ℝ⁴)` with coordinate
`0` = `φ` and coordinates `1, 2, 3` (`i.succ` for `i : Fin 3`) = `k = (k₁, k₂, k₃)`.

Translating the coordinate origin by `a ∈ ℝ³` in the center-of-mass referential multiplies each
momentum-mode amplitude by the unitary phase `exp(i a · k)`:
* `momContTranslationU a : L2d 4 ≃ₗᵢ[ℂ] L2d 4` implements spatial translations on the
  one-particle momentum–field space `L²(ℝ⁴)` (with `U(0) = 1`, `U(a + b) = U(a) U(b)`,
  `U(a).symm = U(-a)`);
* `momContTranslationU a` preserves the closed domain and intertwines the closed inner Hamiltonian
  (`momContTranslationU_mem_clDom`, `momContTranslationU_clExt`), commutes with the inner
  Stone flow (`momContTranslationU_comm_innerStoneFlow`) and inner Borel spectral PVM
  (`momContTranslationU_comm_innerPvm`), and lifts to `outerTranslationU a := Γ(U(a))`, which
  commutes with `outerStoneFlow` and `outerPvm`;
* **Dirac's momentum-constraint obstruction on `L²`**: there is **no** nonzero translation-invariant
  vector (`no_translation_invariant_nonzero_vector`), **no** translation-invariant pure projector
  `∣ψ⟩⟨ψ∣` (`pure_projector_not_translation_invariant`), and a nonzero constant-in-`k`
  ("point-localized in `x`") wave function is not square integrable (`const_k_not_square_integrable`);
* **Center-of-mass translation mixtures (`DensityMix`)**: averaging the translated copies
  `U(aⱼ) ψ` (and `Γ(U(aⱼ)) Ψ` on the outer Fock space) produces finite-weight diagonal density
  operators whose expectation on every translation-invariant observable (and on `e^{-it H}`) agrees
  with that of `ψ` (`translationMix_exp_eq_of_comm`, `translationMix_return_amplitude_eq`,
  `outerTranslationMix_exp_eq_of_comm`, `outerTranslationMix_return_amplitude_eq`), while Heisenberg
  evolution preserves translation invariance (`heisenberg_preserves_translation_invariant`).
* **Multi-time rest-frame moment equality**: for any finite ordered list of translation-invariant
  bounded observables and their Heisenberg evolutions, both the inner and outer translation
  mixtures give exactly the representative expectation (`translationMix_innerHeisenbergProduct_eq`,
  `outerTranslationMix_outerHeisenbergProduct_eq`).

## Honest boundary

A literal continuous position-diagonal density operator `ρ = ∫ |x⟩⟨x| p(x) dx` is **not**
trace-class on `L²(ℝ³)`: `const_k_not_square_integrable` isolates why naive position kets leave
`L²(ℝ⁴)`, and finite-weight translation mixtures `DensityMix` capture the exact trace-1 discrete
ensemble proxy on `L²(ℝ⁴)` and `hbosonicFock (L2dSpace 4)`.
-/

namespace BookProof.Phi4

open MeasureTheory Complex MvPolynomial Filter Topology
open BookProof.HermiteProductCore BookProof.HermiteProductBasis
open BookProof.YangMillsNonAbelianEsa BookProof.YangMillsHermite
open BookProof.EsaClosure BookProof.StoneBridge BookProof.ChapterStoneResolvent
open BookProof.ChapterPvmMeasure BookProof.ChapterSpectralPvmGeneral
open BookProof.ChapterCayleyTransform BookProof.ChapterCayleySpectralModel
open BookProof.ChapterSpectralMultiplication BookProof.ChapterBorelFunctionalCalculus
open BookProof.SecondQuantizationFriedrichs
open FockStatistics SecondQuantizationCore ReducedEsa TensorPerm
open scoped InnerProductSpace ComplexOrder ENNReal

noncomputable section

/-! ## Part 1 — Spatial-translation unitary `U(a) = exp(i a · k)` on `L²(ℝ⁴)` -/

/-- The spatial-translation phase `exp(i a · k)` on `(φ, k₁, k₂, k₃) ∈ ℝ⁴` (`x 0 = φ`,
`x i.succ = kᵢ`). -/
def translationPhase (a : Fin 3 → ℝ) (x : Vd 4) : ℂ :=
  Complex.exp (Complex.I * ((∑ i : Fin 3, a i * x i.succ : ℝ) : ℂ))

theorem continuous_translationPhase (a : Fin 3 → ℝ) : Continuous (translationPhase a) := by
  unfold translationPhase
  fun_prop

theorem norm_translationPhase (a : Fin 3 → ℝ) (x : Vd 4) : ‖translationPhase a x‖ = 1 := by
  unfold translationPhase
  rw [mul_comm Complex.I]
  exact Complex.norm_exp_ofReal_mul_I _

theorem translationPhase_zero (x : Vd 4) : translationPhase 0 x = 1 := by
  simp [translationPhase]

theorem translationPhase_add (a b : Fin 3 → ℝ) (x : Vd 4) :
    translationPhase (a + b) x = translationPhase a x * translationPhase b x := by
  unfold translationPhase
  rw [← Complex.exp_add]
  congr 1
  simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, Complex.ofReal_add]
  ring

theorem translationPhase_neg (a : Fin 3 → ℝ) (x : Vd 4) :
    translationPhase (-a) x = (translationPhase a x)⁻¹ := by
  unfold translationPhase
  rw [← Complex.exp_neg]
  congr 1
  simp only [Pi.neg_apply, neg_mul, Finset.sum_neg_distrib, Complex.ofReal_neg]
  ring

private theorem memLp_translationPhase_mul (a : Fin 3 → ℝ) (u : L2d 4) :
    MemLp (fun x : Vd 4 => translationPhase a x * (u : Vd 4 → ℂ) x) 2
      (volume : Measure (Vd 4)) := by
  refine (Lp.memLp u).mono
    ((continuous_translationPhase a).aestronglyMeasurable.mul (Lp.aestronglyMeasurable u)) ?_
  filter_upwards with x
  rw [norm_mul, norm_translationPhase a x, one_mul]

private def translationMulFun (a : Fin 3 → ℝ) (u : L2d 4) : L2d 4 :=
  (memLp_translationPhase_mul a u).toLp _

private theorem translationMulFun_coeFn (a : Fin 3 → ℝ) (u : L2d 4) :
    (translationMulFun a u : Vd 4 → ℂ) =ᵐ[volume]
      fun x : Vd 4 => translationPhase a x * (u : Vd 4 → ℂ) x :=
  (memLp_translationPhase_mul a u).coeFn_toLp

private theorem translationMulFun_add (a : Fin 3 → ℝ) (u v : L2d 4) :
    translationMulFun a (u + v) = translationMulFun a u + translationMulFun a v := by
  apply MeasureTheory.Lp.ext
  filter_upwards [translationMulFun_coeFn a (u + v), translationMulFun_coeFn a u,
    translationMulFun_coeFn a v, Lp.coeFn_add u v,
    Lp.coeFn_add (translationMulFun a u) (translationMulFun a v)] with x huv hu hv hadd1 hadd2
  rw [huv, hadd2, Pi.add_apply, hu, hv, hadd1, Pi.add_apply, mul_add]

private theorem translationMulFun_smul (a : Fin 3 → ℝ) (c : ℂ) (u : L2d 4) :
    translationMulFun a (c • u) = c • translationMulFun a u := by
  apply MeasureTheory.Lp.ext
  filter_upwards [translationMulFun_coeFn a (c • u), translationMulFun_coeFn a u,
    Lp.coeFn_smul c u, Lp.coeFn_smul c (translationMulFun a u)] with x hcu hu hsm1 hsm2
  rw [hcu, hsm2, Pi.smul_apply, hu, hsm1, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  ring

private theorem translationMulFun_norm (a : Fin 3 → ℝ) (u : L2d 4) :
    ‖translationMulFun a u‖ = ‖u‖ := by
  have h1 : ‖translationMulFun a u‖ ^ 2 = RCLike.re ⟪translationMulFun a u, translationMulFun a u⟫_ℂ :=
    @norm_sq_eq_re_inner ℂ _ _ _ _ (translationMulFun a u)
  have h2 : ‖u‖ ^ 2 = RCLike.re ⟪u, u⟫_ℂ := @norm_sq_eq_re_inner ℂ _ _ _ _ u
  have hin : ⟪translationMulFun a u, translationMulFun a u⟫_ℂ = ⟪u, u⟫_ℂ := by
    rw [L2.inner_def, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [translationMulFun_coeFn a u] with x hx
    rw [hx, RCLike.inner_apply', RCLike.inner_apply']
    have hnorm : starRingEnd ℂ (translationPhase a x) * translationPhase a x = 1 := by
      rw [mul_comm (starRingEnd ℂ _), Complex.mul_conj', norm_translationPhase a x,
        Complex.ofReal_one, one_pow]
    calc starRingEnd ℂ (translationPhase a x * (u : Vd 4 → ℂ) x) *
          (translationPhase a x * (u : Vd 4 → ℂ) x)
        = (starRingEnd ℂ (translationPhase a x) * translationPhase a x) *
            (starRingEnd ℂ ((u : Vd 4 → ℂ) x) * (u : Vd 4 → ℂ) x) := by
          simp only [map_mul]; ring
      _ = starRingEnd ℂ ((u : Vd 4 → ℂ) x) * (u : Vd 4 → ℂ) x := by
          rw [hnorm, one_mul]
  have hsq : ‖translationMulFun a u‖ ^ 2 = ‖u‖ ^ 2 := by rw [h1, hin, ← h2]
  nlinarith [norm_nonneg (translationMulFun a u), norm_nonneg u]

private theorem translationMulFun_zero (u : L2d 4) : translationMulFun 0 u = u := by
  apply MeasureTheory.Lp.ext
  filter_upwards [translationMulFun_coeFn 0 u] with x hx
  rw [hx, translationPhase_zero, one_mul]

private theorem translationMulFun_comp (a b : Fin 3 → ℝ) (u : L2d 4) :
    translationMulFun (a + b) u = translationMulFun a (translationMulFun b u) := by
  apply MeasureTheory.Lp.ext
  filter_upwards [translationMulFun_coeFn (a + b) u,
    translationMulFun_coeFn a (translationMulFun b u),
    translationMulFun_coeFn b u] with x hab ha hb
  rw [hab, ha, hb, translationPhase_add, mul_assoc]

/-- **Unitary spatial-translation operator `U(a) = exp(i a · k)` on `L²(ℝ⁴)`.** -/
def momContTranslationU (a : Fin 3 → ℝ) : L2d 4 ≃ₗᵢ[ℂ] L2d 4 where
  toFun := translationMulFun a
  map_add' := translationMulFun_add a
  map_smul' := translationMulFun_smul a
  invFun := translationMulFun (-a)
  left_inv u := by
    rw [← translationMulFun_comp, neg_add_cancel, translationMulFun_zero]
  right_inv u := by
    rw [← translationMulFun_comp, add_neg_cancel, translationMulFun_zero]
  norm_map' := translationMulFun_norm a

/-- Bounded continuous linear map underlying `momContTranslationU a`. -/
abbrev momContTranslationCLM (a : Fin 3 → ℝ) : L2d 4 →L[ℂ] L2d 4 :=
  (momContTranslationU a).toLinearIsometry.toContinuousLinearMap

theorem momContTranslationU_coeFn (a : Fin 3 → ℝ) (u : L2d 4) :
    ((momContTranslationU a u : L2d 4) : Vd 4 → ℂ) =ᵐ[volume]
      fun x : Vd 4 => translationPhase a x * (u : Vd 4 → ℂ) x :=
  translationMulFun_coeFn a u

theorem momContTranslationU_zero (u : L2d 4) : momContTranslationU 0 u = u :=
  translationMulFun_zero u

theorem momContTranslationU_add (a b : Fin 3 → ℝ) (u : L2d 4) :
    momContTranslationU (a + b) u = momContTranslationU a (momContTranslationU b u) :=
  translationMulFun_comp a b u

theorem momContTranslationU_symm (a : Fin 3 → ℝ) :
    (momContTranslationU a).symm = momContTranslationU (-a) := by
  ext u; rfl

/-! ## Part 2 — Intertwining with the closed inner Hamiltonian of `momContModel` -/

/-- Linear combination of the spatial momentum coordinates `∑ i : Fin 3, aᵢ kᵢ`. -/
private def momLinPoly (a : Fin 3 → ℝ) : MvPolynomial (Fin 4) ℂ :=
  ∑ i : Fin 3, ((a i : ℝ) : ℂ) • X i.succ

/-- Truncated Taylor polynomial `∑_{n < N} (i a · k)^n / n!` in `k₁, k₂, k₃` only. -/
private def taylorPhasePoly (a : Fin 3 → ℝ) (N : ℕ) : MvPolynomial (Fin 4) ℂ :=
  ∑ n ∈ Finset.range N, ((1 / (n.factorial : ℝ) : ℝ) : ℂ) • (Complex.I • momLinPoly a) ^ n

private theorem pderiv_zero_momLinPoly (a : Fin 3 → ℝ) : pderiv (0 : Fin 4) (momLinPoly a) = 0 := by
  unfold momLinPoly
  rw [map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [smul_eq_C_mul, pderiv_C_mul, pderiv_X_of_ne (Fin.succ_ne_zero i), mul_zero]

private theorem pderiv_zero_momLinPoly_pow (a : Fin 3 → ℝ) :
    ∀ n : ℕ, pderiv (0 : Fin 4) ((Complex.I • momLinPoly a) ^ n) = 0
  | 0 => by
      rw [pow_zero, show (1 : MvPolynomial (Fin 4) ℂ) = C 1 from (map_one C).symm, pderiv_C]
  | k + 1 => by
      rw [pow_succ, pderiv_mul, pderiv_zero_momLinPoly_pow a k, zero_mul, zero_add]
      have hlin : pderiv (0 : Fin 4) (Complex.I • momLinPoly a) = 0 := by
        rw [smul_eq_C_mul, pderiv_C_mul, pderiv_zero_momLinPoly, mul_zero]
      rw [hlin, mul_zero]

private theorem pderiv_zero_taylorPhasePoly (a : Fin 3 → ℝ) (N : ℕ) :
    pderiv (0 : Fin 4) (taylorPhasePoly a N) = 0 := by
  unfold taylorPhasePoly
  rw [map_sum]
  refine Finset.sum_eq_zero fun n _ => ?_
  rw [smul_eq_C_mul, pderiv_C_mul, pderiv_zero_momLinPoly_pow a n, mul_zero]

private theorem momOp_zero_mul_left (r q : MvPolynomial (Fin 4) ℂ)
    (hr : pderiv (0 : Fin 4) r = 0) :
    YangMillsHermite.momOp (0 : Fin 4) (r * q) = r * YangMillsHermite.momOp (0 : Fin 4) q := by
  have hApply : ∀ s : MvPolynomial (Fin 4) ℂ,
      YangMillsHermite.momOp (0 : Fin 4) s =
        (-Complex.I) • (pderiv (0 : Fin 4) s - ((1 / 2 : ℝ) : ℂ) • (X (0 : Fin 4) * s)) :=
    fun _ => rfl
  simp only [hApply, pderiv_mul, hr, zero_mul, zero_add, smul_eq_C_mul]
  ring

private def momContEnergyPoly (p : Parameters) (q : MvPolynomial (Fin 4) ℂ) :
    MvPolynomial (Fin 4) ℂ :=
  ((1 / 2 : ℝ) : ℂ) •
    ((∑ i : Fin 1, YangMillsHermite.momOp ((momContModel p).momentum i)
        (YangMillsHermite.momOp ((momContModel p).momentum i) q)) +
      ∑ j : Fin 4, (momContModel p).form j * ((momContModel p).form j * q))

private theorem momCont_innerHam_pgLp (p : Parameters) (q : MvPolynomial (Fin 4) ℂ) :
    (momContModel p).innerHam ⟨pgLp q, pgLp_mem_core q⟩ = pgLp (momContEnergyPoly p q) :=
  Model.innerHam_pgLp (M := momContModel p) q

private theorem momCont_innerHam_mul_taylorPhasePoly (p : Parameters) (a : Fin 3 → ℝ)
    (N : ℕ) (q : MvPolynomial (Fin 4) ℂ) :
    (momContModel p).innerHam ⟨pgLp (taylorPhasePoly a N * q), pgLp_mem_core _⟩ =
      pgLp (taylorPhasePoly a N * momContEnergyPoly p q) := by
  rw [momCont_innerHam_pgLp]
  congr 1
  have hr := pderiv_zero_taylorPhasePoly a N
  have hmom : (momContModel p).momentum 0 = (0 : Fin 4) := rfl
  have hM : ∀ r : MvPolynomial (Fin 4) ℂ,
      (∑ i : Fin 1, YangMillsHermite.momOp ((momContModel p).momentum i)
        (YangMillsHermite.momOp ((momContModel p).momentum i) r)) =
      YangMillsHermite.momOp (0 : Fin 4) (YangMillsHermite.momOp (0 : Fin 4) r) :=
    fun r => by simp [hmom]
  unfold momContEnergyPoly
  rw [hM, hM, momOp_zero_mul_left (taylorPhasePoly a N) _ hr,
    momOp_zero_mul_left (taylorPhasePoly a N) _ hr]
  have hform : ∀ j : Fin 4,
      (momContModel p).form j * ((momContModel p).form j * (taylorPhasePoly a N * q)) =
        taylorPhasePoly a N * ((momContModel p).form j * ((momContModel p).form j * q)) := by
    intro j; ring
  simp_rw [hform, ← Finset.mul_sum, ← mul_add, mul_smul_comm]

private theorem eval_taylorPhasePoly (a : Fin 3 → ℝ) (N : ℕ) (x : Vd 4) :
    MvPolynomial.eval (fun j : Fin 4 => ((x j : ℝ) : ℂ)) (taylorPhasePoly a N) =
      ∑ n ∈ Finset.range N,
        (Complex.I * ((∑ i : Fin 3, a i * x i.succ : ℝ) : ℂ)) ^ n / (n.factorial : ℂ) := by
  unfold taylorPhasePoly momLinPoly
  simp only [map_sum, smul_eq_C_mul, map_mul, eval_C, map_pow, eval_X]
  refine Finset.sum_congr rfl fun n _ => ?_
  have hs : (∑ i : Fin 3, ((a i : ℝ) : ℂ) * ((x i.succ : ℝ) : ℂ)) =
      ((∑ i : Fin 3, a i * x i.succ : ℝ) : ℂ) := by
    push_cast; rfl
  rw [hs]
  simp only [one_div, Complex.ofReal_inv, Complex.ofReal_natCast]
  ring

private theorem norm_eval_taylorPhasePoly_le (a : Fin 3 → ℝ) (N : ℕ) (x : Vd 4) :
    ‖MvPolynomial.eval (fun j : Fin 4 => ((x j : ℝ) : ℂ)) (taylorPhasePoly a N)‖ ≤
      Real.exp ((∑ i : Fin 3, |a i|) * ‖x‖) := by
  rw [eval_taylorPhasePoly]
  let z : ℂ := Complex.I * ((∑ i : Fin 3, a i * x i.succ : ℝ) : ℂ)
  have hz : ‖z‖ ≤ (∑ i : Fin 3, |a i|) * ‖x‖ := by
    calc ‖Complex.I * ((∑ i : Fin 3, a i * x i.succ : ℝ) : ℂ)‖
        = |∑ i : Fin 3, a i * x i.succ| := by
          rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ ∑ i : Fin 3, |a i * x i.succ| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin 3, |a i| * ‖x‖ := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (coord_abs_le_norm x i.succ) (abs_nonneg _)
      _ = (∑ i : Fin 3, |a i|) * ‖x‖ := by rw [← Finset.sum_mul]
  calc ‖∑ n ∈ Finset.range N, z ^ n / (n.factorial : ℂ)‖
      ≤ ∑ n ∈ Finset.range N, ‖z ^ n / (n.factorial : ℂ)‖ := norm_sum_le _ _
    _ = ∑ n ∈ Finset.range N, ‖z‖ ^ n / (n.factorial : ℝ) := by
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [norm_div, norm_pow, Complex.norm_natCast]
    _ ≤ ∑ n ∈ Finset.range N, ((∑ i : Fin 3, |a i|) * ‖x‖) ^ n / (n.factorial : ℝ) := by
        refine Finset.sum_le_sum fun n _ => ?_
        exact div_le_div_of_nonneg_right
          (pow_le_pow_left₀ (norm_nonneg _) hz n) (by positivity)
    _ ≤ Real.exp ((∑ i : Fin 3, |a i|) * ‖x‖) := by
        exact Real.sum_le_exp_of_nonneg
          (mul_nonneg (Finset.sum_nonneg fun i _ => abs_nonneg _) (norm_nonneg _)) N

private theorem tendsto_eval_taylorPhasePoly (a : Fin 3 → ℝ) (x : Vd 4) :
    Tendsto (fun N => MvPolynomial.eval (fun j : Fin 4 => ((x j : ℝ) : ℂ)) (taylorPhasePoly a N))
      atTop (nhds (translationPhase a x)) := by
  simp_rw [eval_taylorPhasePoly]
  unfold translationPhase
  have hsum := Complex.exp_eq_exp_ℂ ▸ (NormedSpace.expSeries_div_hasSum_exp
    (Complex.I * ((∑ i : Fin 3, a i * x i.succ : ℝ) : ℂ))).tendsto_sum_nat
  simpa [div_eq_mul_inv, mul_comm] using hsum

private theorem pow_mul_exp_bound_16 (k : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    t ^ k * Real.exp (-t ^ 2 / 16) ≤
      (Real.sqrt 2) ^ k * (1 + 8 ^ k * (Nat.factorial k)) := by
  have hb := pow_mul_exp_bound k (show 0 ≤ t / Real.sqrt 2 by positivity)
  have hsq : -(t / Real.sqrt 2) ^ 2 / 8 = -t ^ 2 / 16 := by
    rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; ring
  rw [hsq, div_pow] at hb
  have hs_pos : 0 < (Real.sqrt 2) ^ k := pow_pos (Real.sqrt_pos.mpr (by norm_num)) k
  have hmul := mul_le_mul_of_nonneg_left hb hs_pos.le
  have hcancel : (Real.sqrt 2) ^ k * (t ^ k / (Real.sqrt 2) ^ k * Real.exp (-t ^ 2 / 16)) =
      t ^ k * Real.exp (-t ^ 2 / 16) := by
    field_simp [hs_pos.ne']
  rwa [hcancel] at hmul

private theorem integrable_exp_mul_pgFun_sq (C : ℝ) (q : MvPolynomial (Fin 4) ℂ) :
    Integrable (fun x : Vd 4 => ((Real.exp (C * ‖x‖) + 1) * ‖pgFun q x‖) ^ 2)
      (volume : Measure (Vd 4)) := by
  have hdom_mem : MemLp (fun x : Vd 4 => (Real.exp (C * ‖x‖) + 1) * ‖pgFun q x‖) 2
      (volume : Measure (Vd 4)) := by
    have hpoly : ∀ v : Fin 4 →₀ ℕ,
        MemLp (fun x : Vd 4 => (Real.exp (C * ‖x‖) + 1) *
          ‖pgFun (monomial v (MvPolynomial.coeff v q)) x‖) 2 volume := by
      intro v
      set k : ℕ := ∑ b ∈ v.support, v b
      let Mv : ℝ := 2 * Real.exp (8 * C ^ 2) * ‖coeff v q‖ *
        ((Real.sqrt 2) ^ k * (1 + 8 ^ k * (Nat.factorial k)))
      have he1 : Integrable (fun x : Vd 4 => (Mv * Real.exp (-‖x‖ ^ 2 / 16)) ^ 2) volume := by
        have hsq_eq : (fun x : Vd 4 => (Mv * Real.exp (-‖x‖ ^ 2 / 16)) ^ 2) =
            fun x : Vd 4 => Mv ^ 2 * Real.exp (-(1 / 8 : ℝ) * ‖x‖ ^ 2) := by
          funext x
          rw [mul_pow, sq (Real.exp _), ← Real.exp_add]
          congr 2
          ring_nf
        rw [hsq_eq]
        exact (integrable_gauss (d := 4) (c := 1 / 8) (by norm_num)).const_mul (Mv ^ 2)
      have hm1 : MemLp (fun x : Vd 4 => Mv * Real.exp (-‖x‖ ^ 2 / 16)) 2 volume := by
        rw [memLp_two_iff_integrable_sq (by fun_prop)]
        simpa [Real.norm_eq_abs, sq_abs] using he1
      refine hm1.mono
        (((Continuous.add (Real.continuous_exp.comp (continuous_const.mul continuous_norm))
          continuous_const).mul (continuous_pgFun _).norm).aestronglyMeasurable)
        (Filter.Eventually.of_forall fun x => ?_)
      have hgauss : (0 : ℝ) < gaussD x := gaussD_pos x
      have hprod : ∏ b ∈ v.support, ‖((x b : ℝ) : ℂ) ^ v b‖ ≤ ‖x‖ ^ k := by
        rw [← Finset.prod_pow_eq_pow_sum]
        refine Finset.prod_le_prod (fun _ _ => by positivity) (fun i _ => ?_)
        rw [norm_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) (by simpa using coord_abs_le_norm x i) _
      have hval : ‖pgFun (monomial v (coeff v q)) x‖ ≤
          ‖coeff v q‖ * (‖x‖ ^ k * gaussD x) := by
        rw [pgFun, MvPolynomial.eval_monomial, norm_mul, norm_mul, Finsupp.prod, norm_prod,
          Complex.norm_real, Real.norm_eq_abs, abs_of_pos hgauss, mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hprod hgauss.le) (norm_nonneg _)
      have hexp : (Real.exp (C * ‖x‖) + 1) * gaussD x ≤
          2 * Real.exp (8 * C ^ 2) * Real.exp (-‖x‖ ^ 2 / 8) := by
        have hcs : C * ‖x‖ ≤ ‖x‖ ^ 2 / 8 + 8 * C ^ 2 := by
          have hsq0 : 0 ≤ (‖x‖ / (2 * Real.sqrt 2) - 2 * Real.sqrt 2 * C) ^ 2 := sq_nonneg _
          nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        have hle1 : Real.exp (C * ‖x‖) ≤ Real.exp (‖x‖ ^ 2 / 8 + 8 * C ^ 2) :=
          Real.exp_le_exp.mpr hcs
        have hle2 : (1 : ℝ) ≤ Real.exp (‖x‖ ^ 2 / 8 + 8 * C ^ 2) :=
          Real.one_le_exp (add_nonneg (by positivity) (by positivity))
        have hsum : Real.exp (C * ‖x‖) + 1 ≤
            2 * (Real.exp (‖x‖ ^ 2 / 8) * Real.exp (8 * C ^ 2)) := by
          rw [← Real.exp_add]; linarith
        unfold gaussD
        calc (Real.exp (C * ‖x‖) + 1) * Real.exp (-‖x‖ ^ 2 / 4)
            ≤ (2 * (Real.exp (‖x‖ ^ 2 / 8) * Real.exp (8 * C ^ 2))) * Real.exp (-‖x‖ ^ 2 / 4) :=
              mul_le_mul_of_nonneg_right hsum (Real.exp_pos _).le
          _ = 2 * Real.exp (8 * C ^ 2) * (Real.exp (‖x‖ ^ 2 / 8) * Real.exp (-‖x‖ ^ 2 / 4)) := by ring
          _ = 2 * Real.exp (8 * C ^ 2) * Real.exp (-‖x‖ ^ 2 / 8) := by
              rw [← Real.exp_add]; congr 2; ring
      have hsplit : Real.exp (-‖x‖ ^ 2 / 8) =
          Real.exp (-‖x‖ ^ 2 / 16) * Real.exp (-‖x‖ ^ 2 / 16) := by
        rw [← Real.exp_add]; ring_nf
      have hpow_bd := pow_mul_exp_bound_16 k (norm_nonneg x)
      have hnn : 0 ≤ (Real.exp (C * ‖x‖) + 1) * ‖pgFun (monomial v (coeff v q)) x‖ := by positivity
      have hMnn : 0 ≤ Mv := by positivity
      rw [Real.norm_of_nonneg hnn,
        Real.norm_of_nonneg (mul_nonneg hMnn (Real.exp_pos _).le)]
      calc (Real.exp (C * ‖x‖) + 1) * ‖pgFun (monomial v (coeff v q)) x‖
          ≤ (Real.exp (C * ‖x‖) + 1) * (‖coeff v q‖ * (‖x‖ ^ k * gaussD x)) :=
            mul_le_mul_of_nonneg_left hval (by positivity)
        _ = ‖coeff v q‖ * (‖x‖ ^ k * ((Real.exp (C * ‖x‖) + 1) * gaussD x)) := by ring
        _ ≤ ‖coeff v q‖ * (‖x‖ ^ k * (2 * Real.exp (8 * C ^ 2) * Real.exp (-‖x‖ ^ 2 / 8))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp (by positivity)) (norm_nonneg _)
        _ = 2 * Real.exp (8 * C ^ 2) * ‖coeff v q‖ *
              (‖x‖ ^ k * Real.exp (-‖x‖ ^ 2 / 16)) * Real.exp (-‖x‖ ^ 2 / 16) := by
            rw [hsplit]; ring
        _ ≤ 2 * Real.exp (8 * C ^ 2) * ‖coeff v q‖ *
              ((Real.sqrt 2) ^ k * (1 + 8 ^ k * (Nat.factorial k))) * Real.exp (-‖x‖ ^ 2 / 16) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hpow_bd (by positivity)) (Real.exp_pos _).le
        _ = Mv * Real.exp (-‖x‖ ^ 2 / 16) := rfl
    have hsum : q = ∑ v ∈ q.support, monomial v (coeff v q) :=
      (MvPolynomial.support_sum_monomial_coeff q).symm
    have hmem_sum : MemLp (fun x : Vd 4 => ∑ v ∈ q.support,
        (Real.exp (C * ‖x‖) + 1) * ‖pgFun (monomial v (coeff v q)) x‖) 2 volume :=
      memLp_finset_sum _ fun v _ => hpoly v
    refine hmem_sum.mono
      (((Continuous.add (Real.continuous_exp.comp (continuous_const.mul continuous_norm))
        continuous_const).mul (continuous_pgFun q).norm).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun x => ?_)
    have hq_eq : pgFun q x = ∑ v ∈ q.support, pgFun (monomial v (coeff v q)) x := by
      unfold pgFun
      nth_rewrite 1 [hsum]
      simp only [map_sum, Finset.sum_mul]
    rw [Real.norm_of_nonneg (by positivity),
      Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => by positivity),
      hq_eq, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
  exact (memLp_two_iff_integrable_sq hdom_mem.aestronglyMeasurable).mp hdom_mem

private theorem tendsto_pgLp_taylorPhase_mul (a : Fin 3 → ℝ) (q : MvPolynomial (Fin 4) ℂ) :
    Tendsto (fun N => pgLp (taylorPhasePoly a N * q)) atTop
      (nhds (momContTranslationU a (pgLp q))) := by
  let C : ℝ := ∑ i : Fin 3, |a i|
  have hint : Integrable (fun x : Vd 4 => ((Real.exp (C * ‖x‖) + 1) * ‖pgFun q x‖) ^ 2)
      (volume : Measure (Vd 4)) :=
    integrable_exp_mul_pgFun_sq C q
  let F : ℕ → Vd 4 → ℝ := fun N x =>
    ‖pgFun (taylorPhasePoly a N * q) x - translationPhase a x * pgFun q x‖ ^ 2
  have hF_meas : ∀ N, AEStronglyMeasurable (F N) volume := fun N =>
    (((continuous_pgFun _).sub ((continuous_translationPhase a).mul
      (continuous_pgFun q))).norm.pow 2).aestronglyMeasurable
  have hF_bound : ∀ N, ∀ᵐ x ∂volume, ‖F N x‖ ≤
      ((Real.exp (C * ‖x‖) + 1) * ‖pgFun q x‖) ^ 2 := by
    intro N
    filter_upwards with x
    have hpg : pgFun (taylorPhasePoly a N * q) x =
        MvPolynomial.eval (fun j : Fin 4 => ((x j : ℝ) : ℂ)) (taylorPhasePoly a N) * pgFun q x := by
      simp [pgFun, map_mul, mul_assoc]
    have hdiff : ‖pgFun (taylorPhasePoly a N * q) x - translationPhase a x * pgFun q x‖ ≤
        (Real.exp (C * ‖x‖) + 1) * ‖pgFun q x‖ := by
      rw [hpg, ← sub_mul, norm_mul]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      calc ‖MvPolynomial.eval (fun j : Fin 4 => ((x j : ℝ) : ℂ)) (taylorPhasePoly a N) -
              translationPhase a x‖
          ≤ ‖MvPolynomial.eval (fun j : Fin 4 => ((x j : ℝ) : ℂ)) (taylorPhasePoly a N)‖ +
              ‖translationPhase a x‖ := norm_sub_le _ _
        _ ≤ Real.exp (C * ‖x‖) + 1 := by
            rw [norm_translationPhase a x]
            linarith [norm_eval_taylorPhasePoly_le a N x]
    dsimp only [F]
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) hdiff 2
  have hF_lim : ∀ᵐ x ∂volume, Tendsto (fun N => F N x) atTop (nhds 0) := by
    filter_upwards with x
    have heq : (fun N => F N x) = fun N =>
        ‖(MvPolynomial.eval (fun j : Fin 4 => ((x j : ℝ) : ℂ)) (taylorPhasePoly a N) -
          translationPhase a x) * pgFun q x‖ ^ 2 := by
      funext N
      dsimp only [F]
      have hpg : pgFun (taylorPhasePoly a N * q) x =
          MvPolynomial.eval (fun j : Fin 4 => ((x j : ℝ) : ℂ)) (taylorPhasePoly a N) * pgFun q x := by
        simp [pgFun, map_mul, mul_assoc]
      rw [hpg, ← sub_mul]
    rw [heq]
    have hsub : Tendsto (fun N => MvPolynomial.eval (fun j : Fin 4 => ((x j : ℝ) : ℂ))
        (taylorPhasePoly a N) - translationPhase a x) atTop (nhds 0) := by
      simpa using (tendsto_eval_taylorPhasePoly a x).sub
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => translationPhase a x) atTop _)
    have hnorm := ((hsub.mul_const (pgFun q x)).norm).pow 2
    simpa using hnorm
  have hInt := MeasureTheory.tendsto_integral_of_dominated_convergence _ hF_meas hint hF_bound hF_lim
  simp only [integral_zero] at hInt
  have hsq_norm : ∀ N, ‖pgLp (taylorPhasePoly a N * q) - momContTranslationU a (pgLp q)‖ ^ 2 =
      ∫ x : Vd 4, F N x := by
    intro N
    let dLp : L2d 4 := pgLp (taylorPhasePoly a N * q) - momContTranslationU a (pgLp q)
    have hcoe : (dLp : Vd 4 → ℂ) =ᵐ[volume]
        fun x => pgFun (taylorPhasePoly a N * q) x - translationPhase a x * pgFun q x := by
      filter_upwards [Lp.coeFn_sub (pgLp (taylorPhasePoly a N * q)) (momContTranslationU a (pgLp q)),
        pgLp_coeFn (taylorPhasePoly a N * q), momContTranslationU_coeFn a (pgLp q),
        pgLp_coeFn q] with x hsub hp hm hq
      rw [hsub, Pi.sub_apply, hp, hm, hq]
    have hre : ‖dLp‖ ^ 2 = RCLike.re ⟪dLp, dLp⟫_ℂ := @norm_sq_eq_re_inner ℂ _ _ _ _ dLp
    have hin : ⟪dLp, dLp⟫_ℂ = ∫ x : Vd 4, ((F N x : ℝ) : ℂ) := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hcoe] with x hx
      rw [hx, RCLike.inner_apply', Complex.conj_mul']
      simp [F]
    rw [hre, hin, integral_complex_ofReal]
    simp
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hnorm_tend : Tendsto
      (fun N => Real.sqrt (‖pgLp (taylorPhasePoly a N * q) - momContTranslationU a (pgLp q)‖ ^ 2))
      atTop (nhds (Real.sqrt 0)) := by
    refine Continuous.tendsto Real.continuous_sqrt 0 |>.comp ?_
    simpa only [hsq_norm] using hInt
  simpa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hnorm_tend

/-- **Core vectors translated by `momContTranslationU a` lie in the closed domain of `innerHam`**
and `clExt` intertwines them with `momContTranslationU a` on the core. -/
private theorem momContTranslationU_core_mem_clGraph (p : Parameters) (a : Fin 3 → ℝ)
    (v : polyGaussCore (d := 4)) :
    ((momContTranslationU a (v : L2d 4),
        momContTranslationU a ((momContModel p).innerHam v)) :
      L2d 4 × L2d 4) ∈ clGraph (momContModel p).innerHam := by
  set q := (coreRepPoly 4).equiv.symm v with hq
  have hv : (coreRepPoly 4).equiv q = v := LinearEquiv.apply_symm_apply _ _
  have hv_coe : (v : L2d 4) = pgLp q := by
    rw [← hv]; exact congrArg Subtype.val (equiv_pgLp_d q)
  have hH_coe : (momContModel p).innerHam v = pgLp (momContEnergyPoly p q) := by
    have hv' : v = ⟨pgLp q, pgLp_mem_core q⟩ := Subtype.ext hv_coe
    rw [hv']
    exact momCont_innerHam_pgLp p q
  have hx := tendsto_pgLp_taylorPhase_mul a q
  have hy := tendsto_pgLp_taylorPhase_mul a (momContEnergyPoly p q)
  rw [hv_coe, hH_coe]
  refine (clGraph_isClosed (momContModel p).innerHam).mem_of_tendsto (hx.prodMk_nhds hy)
    (Filter.Eventually.of_forall fun N => mem_clGraph_of_mem_opGraph ?_)
  have hmem := mem_opGraph (momContModel p).innerHam
    ⟨pgLp (taylorPhasePoly a N * q), pgLp_mem_core _⟩
  rwa [momCont_innerHam_mul_taylorPhasePoly p a N q] at hmem

private theorem momContTranslationU_clGraph (p : Parameters) (a : Fin 3 → ℝ)
    {x y : L2d 4} (hxy : (x, y) ∈ clGraph (momContModel p).innerHam) :
    ((momContTranslationU a x, momContTranslationU a y) : L2d 4 × L2d 4) ∈
      clGraph (momContModel p).innerHam := by
  let M : L2d 4 × L2d 4 → L2d 4 × L2d 4 :=
    Prod.map (momContTranslationU a) (momContTranslationU a)
  have hcont : Continuous M :=
    (momContTranslationU a).continuous.prodMap (momContTranslationU a).continuous
  let S : Set (L2d 4 × L2d 4) := M ⁻¹' ((clGraph (momContModel p).innerHam : Submodule ℂ _) : Set _)
  have hS : IsClosed S := (clGraph_isClosed (momContModel p).innerHam).preimage hcont
  have hsub : ∀ v : polyGaussCore (d := 4), ((v : L2d 4), (momContModel p).innerHam v) ∈ S :=
    fun v => momContTranslationU_core_mem_clGraph p a v
  exact clGraph_subset_of_isClosed hS hsub hxy

/-- **Spatial translation preserves the closed domain** of `(momContModel p).innerHam`. -/
theorem momContTranslationU_mem_clDom (p : Parameters) (a : Fin 3 → ℝ) {x : L2d 4}
    (hx : x ∈ clDom (momContModel p).innerHam) :
    momContTranslationU a x ∈ clDom (momContModel p).innerHam := by
  obtain ⟨y, hy⟩ := mem_clDom_iff.1 hx
  exact mem_clDom_iff.2 ⟨momContTranslationU a y, momContTranslationU_clGraph p a hy⟩

/-- **Spatial translation conjugates the closed inner Hamiltonian** `(momContModel p).innerHam`. -/
theorem momContTranslationU_clExt (p : Parameters) (a : Fin 3 → ℝ)
    (x : clDom (momContModel p).innerHam) :
    clExt (momContModel p).innerHam (polyGaussCore_dense (d := 4))
        (momContModel p).symmetric
        ⟨momContTranslationU a (x : L2d 4), momContTranslationU_mem_clDom p a x.2⟩ =
      momContTranslationU a
        (clExt (momContModel p).innerHam (polyGaussCore_dense (d := 4))
          (momContModel p).symmetric x) := by
  have hmem : ((x : L2d 4), clFun (momContModel p).innerHam x) ∈ clGraph (momContModel p).innerHam :=
    clFun_spec (momContModel p).innerHam x
  have hmemU := momContTranslationU_clGraph p a hmem
  exact clFun_unique (polyGaussCore_dense (d := 4)) (momContModel p).symmetric hmemU

/-! ## Part 3 — Inner and outer Stone flows and spectral PVMs commute with `U(a)` -/

set_option maxHeartbeats 1000000 in
-- Unifying `innerStoneFlow` and `momContTranslationU` closure domains uses extra heartbeats.
/-- **Spatial translation `U(a) = exp(i a · k)` commutes unconditionally with `innerStoneFlow p t`.** -/
theorem momContTranslationU_comm_innerStoneFlow (p : Parameters) (a : Fin 3 → ℝ) (t : ℝ) :
    (momContTranslationCLM a).comp (innerStoneFlow p t) =
      (innerStoneFlow p t).comp (momContTranslationCLM a) := by
  let Ua := momContTranslationCLM a
  let UaInv := momContTranslationCLM (-a)
  have hL : Ua.comp UaInv = 1 := ContinuousLinearMap.ext fun x => by
    change momContTranslationU a (momContTranslationU (-a) x) = x
    rw [← momContTranslationU_add, add_neg_cancel, momContTranslationU_zero]
  have hR : UaInv.comp Ua = 1 := ContinuousLinearMap.ext fun x => by
    change momContTranslationU (-a) (momContTranslationU a x) = x
    rw [← momContTranslationU_add, neg_add_cancel, momContTranslationU_zero]
  have hflow := innerStoneFlow_isStoneFlow p
  have hext₁ := innerStoneFlow_isSelfAdjointExtension p
  obtain ⟨hdom, hval⟩ := isSelfAdjointExtension_unique_of_esa (momContModel p).inner_esa
    hext₁ (⟨fun v => ⟨coe_mem_clDom _ v, clExt_extends _ _ _ v⟩,
      clExt_symmetricOn _ _ _,
      clExt_selfAdjointCriterion _ _ _ (momContModel p).inner_esa⟩)
  let V : ℝ → L2d 4 →L[ℂ] L2d 4 := fun s => Ua.comp ((innerStoneFlow p s).comp UaInv)
  have hV_eq : ∀ s, V s = (innerSelfAdjoint p).stoneU s := by
    refine eq_stoneU_of_dense_core (T := innerSelfAdjoint p) (D := clDom (momContModel p).innerHam)
      (polyGaussCore_dense (d := 4) |>.mono fun v hv => coe_mem_clDom _ ⟨v, hv⟩) ?_ ?_
    · change Ua * (innerStoneFlow p 0 * UaInv) = 1
      rw [hflow.1, one_mul]
      exact hL
    · intro x s
      have hdom_iff : ∀ z : L2d 4,
          z ∈ (innerSelfAdjoint p).domain ↔ z ∈ clDom (momContModel p).innerHam :=
        fun z => by rw [hdom]
      have hxInv_cl : UaInv (x : L2d 4) ∈ clDom (momContModel p).innerHam :=
        momContTranslationU_mem_clDom p (-a) x.2
      have hxInv_dom : UaInv (x : L2d 4) ∈ (innerSelfAdjoint p).domain :=
        (hdom_iff _).mpr hxInv_cl
      obtain ⟨h_ut, hder⟩ := hflow.2.2.2 (UaInv (x : L2d 4)) hxInv_dom s
      have hut_cl : innerStoneFlow p s (UaInv (x : L2d 4)) ∈ clDom (momContModel p).innerHam :=
        (hdom_iff _).mp h_ut
      have hV_cl : Ua (innerStoneFlow p s (UaInv (x : L2d 4))) ∈ clDom (momContModel p).innerHam :=
        momContTranslationU_mem_clDom p a hut_cl
      have hV_dom : V s (x : L2d 4) ∈ (innerSelfAdjoint p).domain := by
        change Ua (innerStoneFlow p s (UaInv (x : L2d 4))) ∈ (innerSelfAdjoint p).domain
        exact (hdom_iff _).mpr hV_cl
      refine ⟨hV_dom, ?_⟩
      have hderiv_V : HasDerivAt (fun r => Ua (innerStoneFlow p r (UaInv (x : L2d 4))))
          (Ua ((-Complex.I) • (innerSelfAdjoint p).op
            ⟨innerStoneFlow p s (UaInv (x : L2d 4)), h_ut⟩)) s :=
        (Ua.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s hder
      have hval_ut : (innerSelfAdjoint p).op ⟨innerStoneFlow p s (UaInv (x : L2d 4)), h_ut⟩ =
          clExt (momContModel p).innerHam (polyGaussCore_dense (d := 4))
            (momContModel p).symmetric ⟨innerStoneFlow p s (UaInv (x : L2d 4)), hut_cl⟩ :=
        hval _ h_ut hut_cl
      have hval_V : (innerSelfAdjoint p).op ⟨V s (x : L2d 4), hV_dom⟩ =
          clExt (momContModel p).innerHam (polyGaussCore_dense (d := 4))
            (momContModel p).symmetric ⟨Ua (innerStoneFlow p s (UaInv (x : L2d 4))), hV_cl⟩ :=
        hval _ hV_dom hV_cl
      have hcomm : clExt (momContModel p).innerHam (polyGaussCore_dense (d := 4))
          (momContModel p).symmetric ⟨Ua (innerStoneFlow p s (UaInv (x : L2d 4))), hV_cl⟩ =
          Ua (clExt (momContModel p).innerHam (polyGaussCore_dense (d := 4))
            (momContModel p).symmetric ⟨innerStoneFlow p s (UaInv (x : L2d 4)), hut_cl⟩) :=
        momContTranslationU_clExt p a ⟨innerStoneFlow p s (UaInv (x : L2d 4)), hut_cl⟩
      have hop_V : Ua ((-Complex.I) • (innerSelfAdjoint p).op
            ⟨innerStoneFlow p s (UaInv (x : L2d 4)), h_ut⟩) =
          (-Complex.I) • (innerSelfAdjoint p).op ⟨V s (x : L2d 4), hV_dom⟩ := by
        rw [map_smul, hval_ut, hval_V]
        exact congrArg ((-Complex.I) • ·) hcomm.symm
      change HasDerivAt (fun r => Ua (innerStoneFlow p r (UaInv (x : L2d 4)))) _ s
      rwa [← hop_V]
  have hs : innerStoneFlow p t = (innerSelfAdjoint p).stoneU t :=
    eq_stoneU_of_dense_core (T := innerSelfAdjoint p) (innerSelfAdjoint p).denseDomain
      hflow.1 (fun x s => hflow.2.2.2 (x : L2d 4) x.2 s) t
  have heq : V t = innerStoneFlow p t := (hV_eq t).trans hs.symm
  change Ua * innerStoneFlow p t = innerStoneFlow p t * Ua
  calc Ua * innerStoneFlow p t
      = (Ua * innerStoneFlow p t) * 1 := (mul_one _).symm
    _ = (Ua * innerStoneFlow p t) * (UaInv * Ua) := by rw [show UaInv * Ua = 1 from hR]
    _ = V t * Ua := by simp only [V, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_assoc]
    _ = innerStoneFlow p t * Ua := by rw [heq]

/-- **Spatial translation `U(a)` commutes unconditionally with `innerPvm p`.** -/
theorem momContTranslationU_comm_innerPvm (p : Parameters) (a : Fin 3 → ℝ)
    {E : Set ℝ} (hE : MeasurableSet E) :
    (momContTranslationCLM a).comp ((innerPvm p).p E) =
      ((innerPvm p).p E).comp (momContTranslationCLM a) := by
  have hstone : ∀ t : ℝ,
      (momContTranslationCLM a).comp ((innerSelfAdjoint p).stoneU t) =
        ((innerSelfAdjoint p).stoneU t).comp (momContTranslationCLM a) := by
    intro t
    have hflow := innerStoneFlow_isStoneFlow p
    have hs : innerStoneFlow p t = (innerSelfAdjoint p).stoneU t :=
      eq_stoneU_of_dense_core (T := innerSelfAdjoint p) (innerSelfAdjoint p).denseDomain
        hflow.1 (fun x s => hflow.2.2.2 (x : L2d 4) x.2 s) t
    simpa [hs] using momContTranslationU_comm_innerStoneFlow p a t
  have hcay := unitary_comm_cayley_of_comm_stoneU (innerSelfAdjoint p) (momContTranslationU a) hstone
  change (momContTranslationU a).toLinearIsometry.toContinuousLinearMap.comp
      ((spectralPvmGeneral (innerCayleyCLM p) (innerCayley_isStarNormal p)).p
        (innerEnergy p ⁻¹' E)) =
    ((spectralPvmGeneral (innerCayleyCLM p) (innerCayley_isStarNormal p)).p
      (innerEnergy p ⁻¹' E)).comp
      (momContTranslationU a).toLinearIsometry.toContinuousLinearMap
  exact pvm_comm_of_comm_unitary (innerCayleyCLM p) (innerCayley_isStarNormal p)
    (momContTranslationU a) hcay ((measurable_innerEnergy p) hE)

private theorem gammaBosonicCompleteCLM_congr'
    {U₁ U₂ : L2d 4 →L[ℂ] L2d 4}
    {h₁ : ∀ x, ‖U₁ x‖ = ‖x‖} {h₂ : ∀ x, ‖U₂ x‖ = ‖x‖} (h : U₁ = U₂) :
    gammaBosonicCompleteCLM (L2dSpace 4) U₁ h₁ = gammaBosonicCompleteCLM (L2dSpace 4) U₂ h₂ := by
  subst h
  rfl

private theorem gammaPowIsometry_comp' (Hs : TensorCore.IPSpace)
    (U V : Hs.carrier →L[ℂ] Hs.carrier)
    (hU : ∀ x, ‖U x‖ = ‖x‖) (hV : ∀ x, ‖V x‖ = ‖x‖)
    (hUV : ∀ x, ‖(U.comp V) x‖ = ‖x‖) :
    ∀ (n : ℕ) (y : (Hs.pow n).carrier),
      gammaPowIsometry Hs (U.comp V) hUV n y =
        gammaPowIsometry Hs U hU n (gammaPowIsometry Hs V hV n y)
  | 0, _ => rfl
  | n + 1, y => by
      have ih : ∀ z : (Hs.pow n).carrier,
          gammaPowIsometry Hs (U.comp V) hUV n z =
            gammaPowIsometry Hs U hU n (gammaPowIsometry Hs V hV n z) :=
        fun z => gammaPowIsometry_comp' Hs U V hU hV hUV n z
      refine TensorProduct.induction_on y (by simp) (fun a b => ?_) (fun x y hx hy => ?_)
      · rw [gammaPowIsometry_tmul, gammaPowIsometry_tmul, gammaPowIsometry_tmul, ih b]
        rfl
      · simp [map_add, hx, hy]

private theorem gammaSectorCLM_comp' (Hs : TensorCore.IPSpace)
    (U V : Hs.carrier →L[ℂ] Hs.carrier)
    (hU : ∀ x, ‖U x‖ = ‖x‖) (hV : ∀ x, ‖V x‖ = ‖x‖)
    (hUV : ∀ x, ‖(U.comp V) x‖ = ‖x‖) (n : ℕ) :
    gammaSectorCLM Hs (U.comp V) hUV n =
      (gammaSectorCLM Hs U hU n).comp (gammaSectorCLM Hs V hV n) := by
  refine ContinuousLinearMap.ext fun x => ?_
  refine UniformSpace.Completion.induction_on x
    (isClosed_eq (gammaSectorCLM Hs _ _ n).continuous
      ((gammaSectorCLM Hs U hU n).continuous.comp (gammaSectorCLM Hs V hV n).continuous))
    fun y => ?_
  change gammaSectorCLM Hs (U.comp V) hUV n (sectorEmb Hs n y) =
    gammaSectorCLM Hs U hU n (gammaSectorCLM Hs V hV n (sectorEmb Hs n y))
  rw [gammaSectorCLM_coe, gammaSectorCLM_coe, gammaSectorCLM_coe,
    gammaPowIsometry_comp' Hs U V hU hV hUV n y]

private theorem gammaBosonicCompleteCLM_comp' (Hs : TensorCore.IPSpace)
    (U V : Hs.carrier →L[ℂ] Hs.carrier)
    (hU : ∀ x, ‖U x‖ = ‖x‖) (hV : ∀ x, ‖V x‖ = ‖x‖)
    (hUV : ∀ x, ‖(U.comp V) x‖ = ‖x‖) :
    gammaBosonicCompleteCLM Hs (U.comp V) hUV =
      (gammaBosonicCompleteCLM Hs U hU).comp (gammaBosonicCompleteCLM Hs V hV) := by
  refine ContinuousLinearMap.ext fun x => lp.ext (funext fun n => ?_)
  apply Subtype.ext
  change gammaSectorCLM Hs (U.comp V) hUV n (x n : fockSector Hs n) =
    gammaSectorCLM Hs U hU n (gammaSectorCLM Hs V hV n (x n : fockSector Hs n))
  rw [gammaSectorCLM_comp' Hs U V hU hV hUV n]
  rfl

private theorem norm_gammaBosonicCompleteCLM' (U : L2d 4 →L[ℂ] L2d 4)
    (hU : ∀ x, ‖U x‖ = ‖x‖) (x : hbosonicFock (L2dSpace 4)) :
    ‖gammaBosonicCompleteCLM (L2dSpace 4) U hU x‖ = ‖x‖ := by
  refine le_antisymm ?_ ?_
  · exact (gammaBosonicCompleteCLM (L2dSpace 4) U hU).le_opNorm x |>.trans
      (mul_le_of_le_one_left (norm_nonneg x)
        (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y => by
          rw [one_mul]
          refine lp.norm_le_of_tsum_le (by norm_num) (norm_nonneg y) ?_
          have hy := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) y
          rw [hy]
          exact le_of_eq (tsum_congr fun n => by
            change ‖gammaBosonicSectorCLM (L2dSpace 4) U hU n (y n)‖ ^ (2 : ℝ≥0∞).toReal =
              ‖y n‖ ^ (2 : ℝ≥0∞).toReal
            rw [norm_gammaBosonicSectorCLM])))
  · refine lp.norm_le_of_tsum_le (by norm_num) (norm_nonneg _) ?_
    have hLHS := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
      (gammaBosonicCompleteCLM (L2dSpace 4) U hU x)
    rw [hLHS]
    exact le_of_eq (tsum_congr fun n => by
      change ‖x n‖ ^ (2 : ℝ≥0∞).toReal =
        ‖gammaBosonicSectorCLM (L2dSpace 4) U hU n (x n)‖ ^ (2 : ℝ≥0∞).toReal
      rw [norm_gammaBosonicSectorCLM])

/-- **Outer spatial-translation unitary `Γ(U(a))` on `hbosonicFock (L2dSpace 4)`.** -/
def outerTranslationU (a : Fin 3 → ℝ) :
    hbosonicFock (L2dSpace 4) ≃ₗᵢ[ℂ] hbosonicFock (L2dSpace 4) :=
  let Ua := momContTranslationCLM a
  let UaInv := momContTranslationCLM (-a)
  let Ga := gammaBosonicCompleteCLM (L2dSpace 4) Ua (momContTranslationU a).norm_map
  let GaInv := gammaBosonicCompleteCLM (L2dSpace 4) UaInv (momContTranslationU (-a)).norm_map
  have hL : ∀ x, GaInv (Ga x) = x := by
    intro x
    have h1 : ∀ y : L2d 4, ‖(UaInv.comp Ua) y‖ = ‖y‖ := fun y => by
      simp [UaInv, Ua, momContTranslationCLM, (momContTranslationU (-a)).norm_map]
    have hcomp := (gammaBosonicCompleteCLM_comp' (L2dSpace 4) UaInv Ua
      (momContTranslationU (-a)).norm_map (momContTranslationU a).norm_map h1).symm
    have hid : UaInv.comp Ua = 1 := ContinuousLinearMap.ext fun y => by
      change momContTranslationU (-a) (momContTranslationU a y) = y
      rw [← momContTranslationU_add, neg_add_cancel, momContTranslationU_zero]
    have hdone : GaInv.comp Ga = 1 := by
      dsimp only [GaInv, Ga]
      rw [hcomp]
      exact (gammaBosonicCompleteCLM_congr' hid).trans (gammaBosonicCompleteCLM_one (L2dSpace 4))
    exact congrArg (fun L : hbosonicFock (L2dSpace 4) →L[ℂ] hbosonicFock (L2dSpace 4) => L x) hdone
  have hR : ∀ x, Ga (GaInv x) = x := by
    intro x
    have h1 : ∀ y : L2d 4, ‖(Ua.comp UaInv) y‖ = ‖y‖ := fun y => by
      simp [Ua, UaInv, momContTranslationCLM, (momContTranslationU a).norm_map]
    have hcomp := (gammaBosonicCompleteCLM_comp' (L2dSpace 4) Ua UaInv
      (momContTranslationU a).norm_map (momContTranslationU (-a)).norm_map h1).symm
    have hid : Ua.comp UaInv = 1 := ContinuousLinearMap.ext fun y => by
      change momContTranslationU a (momContTranslationU (-a) y) = y
      rw [← momContTranslationU_add, add_neg_cancel, momContTranslationU_zero]
    have hdone : Ga.comp GaInv = 1 := by
      dsimp only [Ga, GaInv]
      rw [hcomp]
      exact (gammaBosonicCompleteCLM_congr' hid).trans (gammaBosonicCompleteCLM_one (L2dSpace 4))
    exact congrArg (fun L : hbosonicFock (L2dSpace 4) →L[ℂ] hbosonicFock (L2dSpace 4) => L x) hdone
  { toLinearEquiv :=
      { toFun := Ga
        invFun := GaInv
        left_inv := hL
        right_inv := hR
        map_add' := Ga.map_add
        map_smul' := Ga.map_smul }
    norm_map' := norm_gammaBosonicCompleteCLM' Ua (momContTranslationU a).norm_map }

/-- Bounded continuous linear map underlying `outerTranslationU a`. -/
abbrev outerTranslationCLM (a : Fin 3 → ℝ) :
    hbosonicFock (L2dSpace 4) →L[ℂ] hbosonicFock (L2dSpace 4) :=
  (outerTranslationU a).toLinearIsometry.toContinuousLinearMap

theorem outerTranslationCLM_eq_gamma (a : Fin 3 → ℝ) :
    outerTranslationCLM a =
      gammaBosonicCompleteCLM (L2dSpace 4) (momContTranslationCLM a)
        (momContTranslationU a).norm_map := by
  ext x; rfl

theorem outerTranslationU_purePow (a : Fin 3 → ℝ) (n : ℕ) (ψ : L2d 4) :
    outerTranslationU a (purePowBosonicState n ψ) =
      purePowBosonicState n (momContTranslationU a ψ) := by
  change outerTranslationCLM a (purePowBosonicState n ψ) = _
  rw [outerTranslationCLM_eq_gamma]
  unfold purePowBosonicState
  rw [gammaBosonicCompleteCLM_single]
  congr 1
  apply Subtype.ext
  change gammaSectorCLM (L2dSpace 4) (momContTranslationCLM a) (momContTranslationU a).norm_map n
      (sectorEmb (L2dSpace 4) n (purePow (L2dSpace 4) n (fun _ => ψ))) =
    sectorEmb (L2dSpace 4) n (purePow (L2dSpace 4) n (fun _ => momContTranslationU a ψ))
  rw [gammaSectorCLM_coe]
  congr 1
  induction n with
  | zero => rfl
  | succ m ih =>
      rw [purePow_succ, purePow_succ, gammaPowIsometry_tmul]
      exact congrArg (momContTranslationCLM a ψ ⊗ₜ[ℂ] ·) ih

set_option maxHeartbeats 1000000 in
-- Composition of second-quantized maps on `hbosonicFock` uses extra heartbeats.
/-- **Outer spatial translation `Γ(U(a))` commutes unconditionally with `outerStoneFlow p t`.** -/
theorem outerTranslationU_comm_outerStoneFlow (p : Parameters) (a : Fin 3 → ℝ) (t : ℝ) :
    (outerTranslationCLM a).comp (outerStoneFlow p t) =
      (outerStoneFlow p t).comp (outerTranslationCLM a) := by
  rw [momCont_outerStoneFlow_eq_gammaBosonic p t, outerTranslationCLM_eq_gamma]
  have hPU : ∀ x,
      ‖((momContTranslationCLM a).comp (innerStoneFlow p t)) x‖ = ‖x‖ :=
    fun x => by simp [(momContTranslationU a).norm_map, (innerStoneFlow_isStoneFlow p).2.2.1 t x]
  have hUP : ∀ x,
      ‖((innerStoneFlow p t).comp (momContTranslationCLM a)) x‖ = ‖x‖ :=
    fun x => by simp [(momContTranslationU a).norm_map, (innerStoneFlow_isStoneFlow p).2.2.1 t _]
  rw [← gammaBosonicCompleteCLM_comp' (L2dSpace 4)
      (momContTranslationCLM a) (innerStoneFlow p t)
      (momContTranslationU a).norm_map (fun x => (innerStoneFlow_isStoneFlow p).2.2.1 t x) hPU,
    ← gammaBosonicCompleteCLM_comp' (L2dSpace 4)
      (innerStoneFlow p t) (momContTranslationCLM a)
      (fun x => (innerStoneFlow_isStoneFlow p).2.2.1 t x) (momContTranslationU a).norm_map hUP]
  exact gammaBosonicCompleteCLM_congr' (momContTranslationU_comm_innerStoneFlow p a t)

/-- **Outer spatial translation `Γ(U(a))` commutes unconditionally with `outerPvm p`.** -/
theorem outerTranslationU_comm_outerPvm (p : Parameters) (a : Fin 3 → ℝ)
    {E : Set ℝ} (hE : MeasurableSet E) :
    (outerTranslationCLM a).comp ((outerPvm p).p E) =
      ((outerPvm p).p E).comp (outerTranslationCLM a) := by
  have hstone : ∀ t : ℝ,
      (outerTranslationCLM a).comp ((outerSelfAdjoint p).stoneU t) =
        ((outerSelfAdjoint p).stoneU t).comp (outerTranslationCLM a) := by
    intro t
    have hflow := outerStoneFlow_isStoneFlow p
    have hs : outerStoneFlow p t = (outerSelfAdjoint p).stoneU t :=
      eq_stoneU_of_dense_core (T := outerSelfAdjoint p) (outerSelfAdjoint p).denseDomain
        hflow.1 (fun x s => hflow.2.2.2 (x : hbosonicFock (L2dSpace 4)) x.2 s) t
    simpa [hs] using outerTranslationU_comm_outerStoneFlow p a t
  have hcay := unitary_comm_cayley_of_comm_stoneU (outerSelfAdjoint p) (outerTranslationU a) hstone
  change (outerTranslationU a).toLinearIsometry.toContinuousLinearMap.comp
      ((spectralPvmGeneral (outerCayleyCLM p) (outerCayley_isStarNormal p)).p
        (outerEnergy p ⁻¹' E)) =
    ((spectralPvmGeneral (outerCayleyCLM p) (outerCayley_isStarNormal p)).p
      (outerEnergy p ⁻¹' E)).comp
      (outerTranslationU a).toLinearIsometry.toContinuousLinearMap
  exact pvm_comm_of_comm_unitary (outerCayleyCLM p) (outerCayley_isStarNormal p)
    (outerTranslationU a) hcay ((measurable_outerEnergy p) hE)

/-! ## Part 4 — Dirac's momentum-constraint obstructions on `L²(ℝ⁴)` -/

private theorem volume_coord_slice_zero (j : Fin 4) (r : ℝ) :
    (volume : Measure (Vd 4)) {x : Vd 4 | x j = r} = 0 := by
  let B : Set (Fin 4 → ℝ) := Set.univ.pi fun i : Fin 4 => if i = j then ({r} : Set ℝ) else Set.univ
  have hpre : MeasurableEquiv.toLp 2 (Fin 4 → ℝ) ⁻¹' {x : Vd 4 | x j = r} = B := by
    ext f
    simp only [Set.mem_preimage, Set.mem_setOf_eq, B, Set.mem_pi, Set.mem_univ, forall_true_left]
    constructor
    · intro h i
      by_cases hi : i = j
      · subst hi; change f i = r at h; simp [h]
      · simp [hi]
    · intro h
      have hj := h j
      simp only [↓reduceIte, Set.mem_singleton_iff] at hj
      exact hj
  have hmeas : MeasurableSet {x : Vd 4 | x j = r} :=
    measurableSet_eq_fun (PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) j).measurable
      measurable_const
  have hvB : (volume : Measure (Fin 4 → ℝ)) B = 0 := by
    erw [Measure.pi_pi]
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp)
  have hmp := (PiLp.volume_preserving_toLp (Fin 4)).measure_preimage hmeas.nullMeasurableSet
  change (volume : Measure (Fin 4 → ℝ))
      (MeasurableEquiv.toLp 2 (Fin 4 → ℝ) ⁻¹' {x : Vd 4 | x j = r}) =
    (volume : Measure (Vd 4)) {x : Vd 4 | x j = r} at hmp
  rw [← hmp, hpre, hvB]

/-- For any `c : ℂ`, the level set `{x : Vd 4 | exp(i x₁) = c}` has Lebesgue measure zero. -/
theorem measure_phase_eq_const_zero (c : ℂ) :
    (volume : Measure (Vd 4)) {x : Vd 4 | Complex.exp (Complex.I * ((x 1 : ℝ) : ℂ)) = c} = 0 := by
  by_cases hne : ({x : Vd 4 | Complex.exp (Complex.I * ((x 1 : ℝ) : ℂ)) = c}).Nonempty
  · obtain ⟨x₀, hx₀⟩ := hne
    have hsub : {x : Vd 4 | Complex.exp (Complex.I * ((x 1 : ℝ) : ℂ)) = c} ⊆
        ⋃ m : ℤ, {x : Vd 4 | x 1 = x₀ 1 + 2 * Real.pi * (m : ℝ)} := by
      intro x hx
      have hratio : Complex.exp (Complex.I * (((x 1 - x₀ 1 : ℝ) : ℂ))) = 1 := by
        have h1 : Complex.exp (Complex.I * ((x 1 : ℝ) : ℂ)) = c := hx
        have h0 : Complex.exp (Complex.I * ((x₀ 1 : ℝ) : ℂ)) = c := hx₀
        rw [show Complex.I * (((x 1 - x₀ 1 : ℝ) : ℂ)) =
            Complex.I * ((x 1 : ℝ) : ℂ) - Complex.I * ((x₀ 1 : ℝ) : ℂ) by
          push_cast; ring, Complex.exp_sub, h1, h0, div_self]
        rw [← h0]
        exact Complex.exp_ne_zero _
      have hexp : Complex.exp (((x 1 - x₀ 1 : ℝ) : ℂ) * Complex.I) = 1 := by
        simpa [mul_comm Complex.I] using hratio
      rw [Complex.exp_eq_one_iff] at hexp
      obtain ⟨m, hm⟩ := hexp
      have hmul := congrArg (· / Complex.I) hm
      have hC : ((x 1 - x₀ 1 : ℝ) : ℂ) = ((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) := by
        calc ((x 1 - x₀ 1 : ℝ) : ℂ)
            = (((x 1 - x₀ 1 : ℝ) : ℂ) * Complex.I) / Complex.I := by
              rw [mul_div_cancel_right₀ _ Complex.I_ne_zero]
          _ = ((m : ℂ) * (2 * ↑Real.pi * Complex.I)) / Complex.I := hmul
          _ = ((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) := by
              push_cast
              rw [show (m : ℂ) * (2 * ↑Real.pi * Complex.I) =
                  (2 * ↑Real.pi * (m : ℂ)) * Complex.I by ring,
                mul_div_cancel_right₀ _ Complex.I_ne_zero]
      have hR : x 1 - x₀ 1 = 2 * Real.pi * (m : ℝ) := Complex.ofReal_injective hC
      refine Set.mem_iUnion.mpr ⟨m, ?_⟩
      change x 1 = x₀ 1 + 2 * Real.pi * (m : ℝ)
      linarith
    exact measure_mono_null hsub
      (measure_iUnion_null fun m => volume_coord_slice_zero 1 (x₀ 1 + 2 * Real.pi * (m : ℝ)))
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, measure_empty]

private theorem eq_zero_of_mul_phase_sub_const_ae (c : ℂ) (ψ : L2d 4)
    (hae : ∀ᵐ x ∂(volume : Measure (Vd 4)),
      (Complex.exp (Complex.I * ((x 1 : ℝ) : ℂ)) - c) * (ψ : Vd 4 → ℂ) x = 0) :
    ψ = 0 := by
  have hnull : (volume : Measure (Vd 4))
      {x : Vd 4 | Complex.exp (Complex.I * ((x 1 : ℝ) : ℂ)) = c} = 0 :=
    measure_phase_eq_const_zero c
  have hnot : ∀ᵐ x ∂(volume : Measure (Vd 4)),
      Complex.exp (Complex.I * ((x 1 : ℝ) : ℂ)) ≠ c := by
    rw [ae_iff]
    simpa [not_not] using hnull
  have hψ : ∀ᵐ x ∂(volume : Measure (Vd 4)), (ψ : Vd 4 → ℂ) x = 0 := by
    filter_upwards [hae, hnot] with x hx hne
    rcases mul_eq_zero.mp hx with h0 | hψ0
    · exact absurd (sub_eq_zero.mp h0) hne
    · exact hψ0
  have hψ' : (ψ : Vd 4 → ℂ) =ᵐ[volume] 0 := hψ
  exact MeasureTheory.Lp.ext (hψ'.trans (Lp.coeFn_zero ℂ 2 volume).symm)

/-- **Dirac momentum-constraint obstruction (vector form)**: no nonzero vector in `L²(ℝ⁴)` is
invariant under all spatial translations `U(a)`. -/
theorem no_translation_invariant_nonzero_vector (ψ : L2d 4)
    (hinv : ∀ a : Fin 3 → ℝ, momContTranslationU a ψ = ψ) : ψ = 0 := by
  let e₀ : Fin 3 → ℝ := ![1, 0, 0]
  have hae : ∀ᵐ x ∂(volume : Measure (Vd 4)),
      (Complex.exp (Complex.I * ((x 1 : ℝ) : ℂ)) - 1) * (ψ : Vd 4 → ℂ) x = 0 := by
    have hcoe : ((momContTranslationU e₀ ψ : L2d 4) : Vd 4 → ℂ) =ᵐ[volume] (ψ : Vd 4 → ℂ) :=
      Filter.EventuallyEq.of_eq (congrArg (fun f : L2d 4 => (f : Vd 4 → ℂ)) (hinv e₀))
    filter_upwards [momContTranslationU_coeFn e₀ ψ, hcoe] with x hx1 hx2
    have hphase : translationPhase e₀ x = Complex.exp (Complex.I * ((x 1 : ℝ) : ℂ)) := by
      simp [translationPhase, e₀, Fin.sum_univ_three]
    rw [hx1, hphase] at hx2
    linear_combination hx2
  exact eq_zero_of_mul_phase_sub_const_ae 1 ψ hae

/-- Rank-one operator `|ψ⟩⟨ψ|` (`v ↦ ⟪ψ, v⟫ • ψ`) on a complex inner-product space. -/
def rankOneProj {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (ψ : H) : H →L[ℂ] H :=
  (innerSL ℂ ψ).smulRight ψ

@[simp] theorem rankOneProj_apply {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (ψ v : H) : rankOneProj ψ v = ⟪ψ, v⟫_ℂ • ψ := rfl

/-- **Dirac momentum-constraint obstruction (pure-state density-operator form)**: for `ψ ≠ 0`,
no pure projector `|ψ⟩⟨ψ|` commutes with all spatial translations `U(a)`. -/
theorem pure_projector_not_translation_invariant {ψ : L2d 4} (hψ : ψ ≠ 0) :
    ¬ (∀ a : Fin 3 → ℝ,
      (momContTranslationCLM a).comp (rankOneProj ψ) =
        (rankOneProj ψ).comp (momContTranslationCLM a)) := by
  intro hcomm
  let e₀ : Fin 3 → ℝ := ![1, 0, 0]
  have heq := congrArg (fun L : L2d 4 →L[ℂ] L2d 4 => L ψ) (hcomm e₀)
  simp only [ContinuousLinearMap.comp_apply, rankOneProj_apply] at heq
  rw [map_smul] at heq
  have hnorm_sq : ((‖ψ‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by
    have hn : ‖ψ‖ ≠ 0 := norm_ne_zero_iff.mpr hψ
    exact_mod_cast pow_ne_zero 2 hn
  have hinner_self : ⟪ψ, ψ⟫_ℂ = ((‖ψ‖ ^ 2 : ℝ) : ℂ) := by
    have h := @inner_self_eq_norm_sq_to_K ℂ _ _ _ _ ψ
    rwa [Complex.ofReal_pow]
  rw [hinner_self] at heq
  let c : ℂ := ⟪ψ, momContTranslationU e₀ ψ⟫_ℂ / ((‖ψ‖ ^ 2 : ℝ) : ℂ)
  have hU_eigen : momContTranslationU e₀ ψ = c • ψ := by
    have hmul := congrArg (((‖ψ‖ ^ 2 : ℝ) : ℂ)⁻¹ • ·) heq
    dsimp only at hmul
    rw [smul_smul, inv_mul_cancel₀ hnorm_sq, one_smul, smul_smul] at hmul
    change momContTranslationU e₀ ψ =
      (((‖ψ‖ ^ 2 : ℝ) : ℂ)⁻¹ * ⟪ψ, momContTranslationU e₀ ψ⟫_ℂ) • ψ at hmul
    simpa [c, div_eq_inv_mul] using hmul
  have hae : ∀ᵐ x ∂(volume : Measure (Vd 4)),
      (Complex.exp (Complex.I * ((x 1 : ℝ) : ℂ)) - c) * (ψ : Vd 4 → ℂ) x = 0 := by
    filter_upwards [momContTranslationU_coeFn e₀ ψ,
      Filter.EventuallyEq.of_eq (congrArg (fun f : L2d 4 => (f : Vd 4 → ℂ)) hU_eigen),
      Lp.coeFn_smul c ψ] with x hx1 hx2 hxsm
    have hphase : translationPhase e₀ x = Complex.exp (Complex.I * ((x 1 : ℝ) : ℂ)) := by
      simp [translationPhase, e₀, Fin.sum_univ_three]
    rw [hx1, hphase] at hx2
    rw [hxsm, Pi.smul_apply, smul_eq_mul] at hx2
    linear_combination hx2
  exact hψ (eq_zero_of_mul_phase_sub_const_ae c ψ hae)

private theorem cube_shift_eq (n₁ n₂ n₃ : ℤ) :
    ((fun x : Vd 4 => x + MeasurableEquiv.toLp 2 (Fin 4 → ℝ) ![0, (n₁ : ℝ), (n₂ : ℝ), (n₃ : ℝ)]) ⁻¹'
        {x : Vd 4 | (x 1 ∈ Set.Ico (n₁ : ℝ) (n₁ + 1) ∧ x 2 ∈ Set.Ico (n₂ : ℝ) (n₂ + 1)) ∧
          x 3 ∈ Set.Ico (n₃ : ℝ) (n₃ + 1)}) =
      {x : Vd 4 | (x 1 ∈ Set.Ico (0 : ℝ) 1 ∧ x 2 ∈ Set.Ico (0 : ℝ) 1) ∧
        x 3 ∈ Set.Ico (0 : ℝ) 1} := by
  ext x
  let v : Vd 4 := MeasurableEquiv.toLp 2 (Fin 4 → ℝ) ![0, (n₁ : ℝ), (n₂ : ℝ), (n₃ : ℝ)]
  have hv1 : (x + v) 1 = x 1 + (n₁ : ℝ) := by
    change x 1 + (![0, (n₁ : ℝ), (n₂ : ℝ), (n₃ : ℝ)] 1) = _; simp
  have hv2 : (x + v) 2 = x 2 + (n₂ : ℝ) := by
    change x 2 + (![0, (n₁ : ℝ), (n₂ : ℝ), (n₃ : ℝ)] 2) = _; simp
  have hv3 : (x + v) 3 = x 3 + (n₃ : ℝ) := by
    change x 3 + (![0, (n₁ : ℝ), (n₂ : ℝ), (n₃ : ℝ)] 3) = _; simp
  simp only [Set.mem_preimage, Set.mem_setOf_eq]
  change ((x + v) 1 ∈ _ ∧ (x + v) 2 ∈ _) ∧ (x + v) 3 ∈ _ ↔ _
  rw [hv1, hv2, hv3]
  refine and_congr (and_congr ?_ ?_) ?_ <;>
    exact ⟨fun ⟨h1, h2⟩ => ⟨by linarith, by linarith⟩,
      fun ⟨h1, h2⟩ => ⟨by linarith, by linarith⟩⟩

/-- **Plane-wave / constant-in-`k` ("point-localized in `x`") states leave `L²(ℝ⁴)`**:
a function `f : Vd 4 → ℂ` independent of spatial momentum `k = (x 1, x 2, x 3)` (`∀ x y, x 0 = y 0 →
f x = f y`) that is square integrable (`MemLp f 2 volume`) must vanish almost everywhere
(`f =ᵐ[volume] 0`). -/
theorem const_k_not_square_integrable (f : Vd 4 → ℂ)
    (hdep : ∀ x y : Vd 4, x 0 = y 0 → f x = f y)
    (hmem : MemLp f 2 (volume : Measure (Vd 4))) :
    f =ᵐ[volume] 0 := by
  let Q : ℤ → ℤ → ℤ → Set (Vd 4) := fun n₁ n₂ n₃ =>
    {x : Vd 4 | (x 1 ∈ Set.Ico (n₁ : ℝ) (n₁ + 1) ∧ x 2 ∈ Set.Ico (n₂ : ℝ) (n₂ + 1)) ∧
      x 3 ∈ Set.Ico (n₃ : ℝ) (n₃ + 1)}
  have hQ_meas : ∀ n₁ n₂ n₃ : ℤ, MeasurableSet (Q n₁ n₂ n₃) := fun n₁ n₂ n₃ =>
    ((measurableSet_Ico.preimage (PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) 1).measurable).inter
      (measurableSet_Ico.preimage (PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) 2).measurable)).inter
      (measurableSet_Ico.preimage (PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) 3).measurable)
  have hint : Integrable (fun x : Vd 4 => ‖f x‖ ^ 2) (volume : Measure (Vd 4)) :=
    (memLp_two_iff_integrable_sq hmem.norm.aestronglyMeasurable).mp hmem.norm
  have hshift_int : ∀ n₁ n₂ n₃ : ℤ,
      ∫ x in Q n₁ n₂ n₃, ‖f x‖ ^ 2 = ∫ x in Q 0 0 0, ‖f x‖ ^ 2 := by
    intro n₁ n₂ n₃
    let v : Vd 4 := MeasurableEquiv.toLp 2 (Fin 4 → ℝ) ![0, (n₁ : ℝ), (n₂ : ℝ), (n₃ : ℝ)]
    have hv_zero : v 0 = 0 := by change (![0, (n₁ : ℝ), (n₂ : ℝ), (n₃ : ℝ)] 0) = 0; simp
    have hmp : MeasurePreserving (fun x : Vd 4 => x + v) volume volume :=
      measurePreserving_add_right volume v
    have hpre : (fun x : Vd 4 => x + v) ⁻¹' Q n₁ n₂ n₃ = Q 0 0 0 := by
      simpa only [Q, v, Int.cast_zero, zero_add] using cube_shift_eq n₁ n₂ n₃
    rw [← hmp.setIntegral_preimage_emb (MeasurableEquiv.addRight v).measurableEmbedding
      (fun x => ‖f x‖ ^ 2) (Q n₁ n₂ n₃), hpre]
    refine setIntegral_congr_fun (hQ_meas 0 0 0) fun x _ => ?_
    have hx0 : (x + v) 0 = x 0 := by
      change x 0 + v 0 = x 0
      rw [hv_zero, add_zero]
    rw [hdep (x + v) x hx0]
  have hN : ∀ N : ℕ, (N : ℝ) * (∫ x in Q 0 0 0, ‖f x‖ ^ 2) ≤ ∫ x : Vd 4, ‖f x‖ ^ 2 := by
    intro N
    have hdisj : Pairwise (Function.onFun Disjoint fun n : Fin N => Q (n : ℤ) 0 0) := by
      intro i j hij
      rw [Function.onFun, Set.disjoint_left]
      intro x hxi hxj
      have h1 : (i : ℝ) ≤ x 1 ∧ x 1 < (i : ℝ) + 1 := by simpa using hxi.1.1
      have h2 : (j : ℝ) ≤ x 1 ∧ x 1 < (j : ℝ) + 1 := by simpa using hxj.1.1
      have hne : (i : ℤ) ≠ (j : ℤ) := fun h => hij (Fin.ext (by exact_mod_cast h))
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · have : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hlt
        linarith
      · have : (j : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hlt
        linarith
    have hsum : ∫ x in (⋃ n : Fin N, Q (n : ℤ) 0 0), ‖f x‖ ^ 2 =
        ∑ n : Fin N, ∫ x in Q (n : ℤ) 0 0, ‖f x‖ ^ 2 :=
      (integral_iUnion (ι := Fin N) (fun n : Fin N => hQ_meas (n : ℤ) 0 0) hdisj
        hint.integrableOn).trans (tsum_fintype _)
    calc (N : ℝ) * (∫ x in Q 0 0 0, ‖f x‖ ^ 2)
        = ∑ _ : Fin N, ∫ x in Q 0 0 0, ‖f x‖ ^ 2 := by simp
      _ = ∑ n : Fin N, ∫ x in Q (n : ℤ) 0 0, ‖f x‖ ^ 2 := by
          refine Finset.sum_congr rfl fun n _ => (hshift_int (n : ℤ) 0 0).symm
      _ = ∫ x in (⋃ n : Fin N, Q (n : ℤ) 0 0), ‖f x‖ ^ 2 := hsum.symm
      _ ≤ ∫ x : Vd 4, ‖f x‖ ^ 2 :=
          setIntegral_le_integral hint (Filter.Eventually.of_forall fun x => sq_nonneg _)
  have hzero0 : ∫ x in Q 0 0 0, ‖f x‖ ^ 2 = 0 := by
    have hnn : 0 ≤ ∫ x in Q 0 0 0, ‖f x‖ ^ 2 :=
      setIntegral_nonneg (hQ_meas 0 0 0) fun x _ => sq_nonneg _
    by_contra hpos
    have hpos' : 0 < ∫ x in Q 0 0 0, ‖f x‖ ^ 2 := lt_of_le_of_ne hnn (Ne.symm hpos)
    obtain ⟨N, hgt⟩ := exists_nat_gt ((∫ x : Vd 4, ‖f x‖ ^ 2) / (∫ x in Q 0 0 0, ‖f x‖ ^ 2))
    have hmul : ∫ x : Vd 4, ‖f x‖ ^ 2 < (N : ℝ) * (∫ x in Q 0 0 0, ‖f x‖ ^ 2) :=
      (div_lt_iff₀ hpos').mp hgt
    linarith [hN N]
  have hzeroQ : ∀ n₁ n₂ n₃ : ℤ, ∀ᵐ x ∂(volume.restrict (Q n₁ n₂ n₃)), f x = 0 := by
    intro n₁ n₂ n₃
    have hint0 : ∫ x in Q n₁ n₂ n₃, ‖f x‖ ^ 2 = 0 := (hshift_int n₁ n₂ n₃).trans hzero0
    have hae := (integral_eq_zero_iff_of_nonneg_ae
      (Filter.Eventually.of_forall fun x => sq_nonneg (‖f x‖)) hint.integrableOn).mp hint0
    filter_upwards [hae] with x hx
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hx)
  have huniv : (⋃ n : ℤ × ℤ × ℤ, Q n.1 n.2.1 n.2.2) = Set.univ := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true, Q, Set.mem_setOf_eq]
    refine ⟨(⌊x 1⌋, ⌊x 2⌋, ⌊x 3⌋), ?_⟩
    exact ⟨⟨⟨Int.floor_le _, Int.lt_floor_add_one _⟩,
      ⟨Int.floor_le _, Int.lt_floor_add_one _⟩⟩,
      ⟨Int.floor_le _, Int.lt_floor_add_one _⟩⟩
  rw [Filter.EventuallyEq, ae_iff]
  have hnull : (volume : Measure (Vd 4)) {x : Vd 4 | ¬ f x = (0 : Vd 4 → ℂ) x} =
      (volume : Measure (Vd 4))
        (⋃ n : ℤ × ℤ × ℤ, Q n.1 n.2.1 n.2.2 ∩ {x : Vd 4 | ¬ f x = (0 : Vd 4 → ℂ) x}) := by
    congr 1
    rw [← Set.iUnion_inter, huniv, Set.univ_inter]
  rw [hnull]
  refine measure_iUnion_null fun n => ?_
  have hae' := hzeroQ n.1 n.2.1 n.2.2
  rw [ae_restrict_iff' (hQ_meas n.1 n.2.1 n.2.2)] at hae'
  rw [ae_iff] at hae'
  convert hae' using 2
  ext x
  simp [Set.mem_inter_iff]

/-! ## Part 5 — Center-of-mass translation mixtures (`DensityMix`) -/

/-- A finite-weight diagonal density operator `ρ = ∑ j, wⱼ |ψⱼ⟩⟨ψⱼ|` with `0 ≤ wⱼ` and `∑ j, wⱼ = 1`
on a Hilbert space `H`. -/
structure DensityMix (H : Type*) where
  size : ℕ
  weight : Fin size → ℝ
  state : Fin size → H
  weight_nonneg : ∀ j, 0 ≤ weight j
  weight_sum : ∑ j : Fin size, weight j = 1

/-- Expectation value `Tr(ρ A) = ∑ j, wⱼ ⟪ψⱼ, A ψⱼ⟫` of a bounded operator `A` in `ρ`. -/
def DensityMix.exp {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (ρ : DensityMix H) (A : H →L[ℂ] H) : ℂ :=
  ∑ j : Fin ρ.size, (ρ.weight j : ℂ) * ⟪ρ.state j, A (ρ.state j)⟫_ℂ

/-- Translation-averaged (position-diagonal proxy) density operator on `L²(ℝ⁴)`:
`ρ = ∑ j, wⱼ |U(aⱼ) ψ⟩⟨U(aⱼ) ψ|`. -/
def translationMix (n : ℕ) (w : Fin n → ℝ) (hw0 : ∀ j, 0 ≤ w j) (hw1 : ∑ j, w j = 1)
    (a : Fin n → (Fin 3 → ℝ)) (ψ : L2d 4) : DensityMix (L2d 4) where
  size := n
  weight := w
  state := fun j => momContTranslationU (a j) ψ
  weight_nonneg := hw0
  weight_sum := hw1

/-- Outer Fock translation-averaged density operator on `hbosonicFock (L2dSpace 4)`:
`ρ_out = ∑ j, wⱼ |Γ(U(aⱼ)) Ψ⟩⟨Γ(U(aⱼ)) Ψ|`. -/
def outerTranslationMix (n : ℕ) (w : Fin n → ℝ) (hw0 : ∀ j, 0 ≤ w j) (hw1 : ∑ j, w j = 1)
    (a : Fin n → (Fin 3 → ℝ)) (Ψ : hbosonicFock (L2dSpace 4)) :
    DensityMix (hbosonicFock (L2dSpace 4)) where
  size := n
  weight := w
  state := fun j => outerTranslationU (a j) Ψ
  weight_nonneg := hw0
  weight_sum := hw1

/-- **Any translation-invariant bounded observable `A` has the exact same expectation in the
translation mixture `translationMix` as in the representative vector `ψ`.** -/
theorem translationMix_exp_eq_of_comm (n : ℕ) (w : Fin n → ℝ)
    (hw0 : ∀ j, 0 ≤ w j) (hw1 : ∑ j, w j = 1) (a : Fin n → (Fin 3 → ℝ))
    (ψ : L2d 4) (A : L2d 4 →L[ℂ] L2d 4)
    (hcomm : ∀ v : Fin 3 → ℝ,
      (momContTranslationCLM v).comp A = A.comp (momContTranslationCLM v)) :
    (translationMix n w hw0 hw1 a ψ).exp A = ⟪ψ, A ψ⟫_ℂ := by
  unfold DensityMix.exp translationMix
  dsimp only
  have hterm : ∀ j : Fin n,
      ⟪momContTranslationU (a j) ψ, A (momContTranslationU (a j) ψ)⟫_ℂ = ⟪ψ, A ψ⟫_ℂ := by
    intro j
    have hc := congrArg (fun L : L2d 4 →L[ℂ] L2d 4 => L ψ) (hcomm (a j)).symm
    change A (momContTranslationU (a j) ψ) = momContTranslationU (a j) (A ψ) at hc
    rw [hc]
    exact (momContTranslationU (a j)).inner_map_map ψ (A ψ)
  simp_rw [hterm, ← Finset.sum_mul]
  have hwC : (∑ j : Fin n, (w j : ℂ)) = 1 := by exact_mod_cast hw1
  rw [hwC, one_mul]

/-- **Outer Fock translation-mixture expectation equality**: any bounded outer observable `A`
commuting with all `Γ(U(a))` has identical expectation on `outerTranslationMix` and `Ψ`. -/
theorem outerTranslationMix_exp_eq_of_comm (n : ℕ) (w : Fin n → ℝ)
    (hw0 : ∀ j, 0 ≤ w j) (hw1 : ∑ j, w j = 1) (a : Fin n → (Fin 3 → ℝ))
    (Ψ : hbosonicFock (L2dSpace 4))
    (A : hbosonicFock (L2dSpace 4) →L[ℂ] hbosonicFock (L2dSpace 4))
    (hcomm : ∀ v : Fin 3 → ℝ,
      (outerTranslationCLM v).comp A = A.comp (outerTranslationCLM v)) :
    (outerTranslationMix n w hw0 hw1 a Ψ).exp A = ⟪Ψ, A Ψ⟫_ℂ := by
  unfold DensityMix.exp outerTranslationMix
  dsimp only
  have hterm : ∀ j : Fin n,
      ⟪outerTranslationU (a j) Ψ, A (outerTranslationU (a j) Ψ)⟫_ℂ = ⟪Ψ, A Ψ⟫_ℂ := by
    intro j
    have hc := congrArg (fun L : hbosonicFock (L2dSpace 4) →L[ℂ] hbosonicFock (L2dSpace 4) => L Ψ)
      (hcomm (a j)).symm
    change A (outerTranslationU (a j) Ψ) = outerTranslationU (a j) (A Ψ) at hc
    rw [hc]
    exact (outerTranslationU (a j)).inner_map_map Ψ (A Ψ)
  simp_rw [hterm, ← Finset.sum_mul]
  have hwC : (∑ j : Fin n, (w j : ℂ)) = 1 := by exact_mod_cast hw1
  rw [hwC, one_mul]

/-- **Heisenberg evolution under `e^{-it H_in}` preserves translation invariance of observables.** -/
theorem heisenberg_preserves_translation_invariant (p : Parameters) (t : ℝ)
    (A : L2d 4 →L[ℂ] L2d 4)
    (hcomm : ∀ v : Fin 3 → ℝ,
      (momContTranslationCLM v).comp A = A.comp (momContTranslationCLM v)) :
    ∀ v : Fin 3 → ℝ,
      (momContTranslationCLM v).comp
          ((innerStoneFlow p (-t)).comp (A.comp (innerStoneFlow p t))) =
        ((innerStoneFlow p (-t)).comp (A.comp (innerStoneFlow p t))).comp
          (momContTranslationCLM v) := by
  intro v
  have h1 := momContTranslationU_comm_innerStoneFlow p v (-t)
  have h2 := momContTranslationU_comm_innerStoneFlow p v t
  have hA := hcomm v
  ext x
  simp only [ContinuousLinearMap.comp_apply]
  have h1x := congrArg (fun L : L2d 4 →L[ℂ] L2d 4 => L (A (innerStoneFlow p t x))) h1
  have hAx := congrArg (fun L : L2d 4 →L[ℂ] L2d 4 => L (innerStoneFlow p t x)) hA
  have h2x := congrArg (fun L : L2d 4 →L[ℂ] L2d 4 => L x) h2
  simp only [ContinuousLinearMap.comp_apply] at h1x hAx h2x
  rw [h1x, hAx, h2x]

/-- **Heisenberg evolution under `e^{-it H_out}` preserves outer translation invariance of
observables.** -/
theorem outer_heisenberg_preserves_translation_invariant (p : Parameters) (t : ℝ)
    (A : hbosonicFock (L2dSpace 4) →L[ℂ] hbosonicFock (L2dSpace 4))
    (hcomm : ∀ v : Fin 3 → ℝ,
      (outerTranslationCLM v).comp A = A.comp (outerTranslationCLM v)) :
    ∀ v : Fin 3 → ℝ,
      (outerTranslationCLM v).comp
          ((outerStoneFlow p (-t)).comp (A.comp (outerStoneFlow p t))) =
        ((outerStoneFlow p (-t)).comp (A.comp (outerStoneFlow p t))).comp
          (outerTranslationCLM v) := by
  intro v
  have h1 := outerTranslationU_comm_outerStoneFlow p v (-t)
  have h2 := outerTranslationU_comm_outerStoneFlow p v t
  have hA := hcomm v
  ext x
  simp only [ContinuousLinearMap.comp_apply]
  have h1x := congrArg (fun L : hbosonicFock (L2dSpace 4) →L[ℂ] hbosonicFock (L2dSpace 4) =>
    L (A (outerStoneFlow p t x))) h1
  have hAx := congrArg (fun L : hbosonicFock (L2dSpace 4) →L[ℂ] hbosonicFock (L2dSpace 4) =>
    L (outerStoneFlow p t x)) hA
  have h2x := congrArg
    (fun L : hbosonicFock (L2dSpace 4) →L[ℂ] hbosonicFock (L2dSpace 4) => L x) h2
  simp only [ContinuousLinearMap.comp_apply] at h1x hAx h2x
  rw [h1x, hAx, h2x]

/-- **Inner return amplitude equality in a center-of-mass translation mixture**:
`Tr(ρ_{mix} e^{-it H_in}) = ⟪ψ, e^{-it H_in} ψ⟫`. -/
theorem translationMix_return_amplitude_eq (p : Parameters) (t : ℝ)
    (n : ℕ) (w : Fin n → ℝ) (hw0 : ∀ j, 0 ≤ w j) (hw1 : ∑ j, w j = 1)
    (a : Fin n → (Fin 3 → ℝ)) (ψ : L2d 4) :
    (translationMix n w hw0 hw1 a ψ).exp (innerStoneFlow p t) = ⟪ψ, innerStoneFlow p t ψ⟫_ℂ :=
  translationMix_exp_eq_of_comm n w hw0 hw1 a ψ (innerStoneFlow p t)
    (fun v => momContTranslationU_comm_innerStoneFlow p v t)

/-- **Outer return amplitude equality in a center-of-mass translation mixture**:
`Tr(ρ_{mix,out} e^{-it H_out}) = ⟪Ψ, e^{-it H_out} Ψ⟫`. -/
theorem outerTranslationMix_return_amplitude_eq (p : Parameters) (t : ℝ)
    (n : ℕ) (w : Fin n → ℝ) (hw0 : ∀ j, 0 ≤ w j) (hw1 : ∑ j, w j = 1)
    (a : Fin n → (Fin 3 → ℝ)) (Ψ : hbosonicFock (L2dSpace 4)) :
    (outerTranslationMix n w hw0 hw1 a Ψ).exp (outerStoneFlow p t) =
      ⟪Ψ, outerStoneFlow p t Ψ⟫_ℂ :=
  outerTranslationMix_exp_eq_of_comm n w hw0 hw1 a Ψ (outerStoneFlow p t)
    (fun v => outerTranslationU_comm_outerStoneFlow p v t)

/-- Heisenberg evolution of a bounded inner observable. -/
def innerHeisenberg (p : Parameters) (t : ℝ) (A : L2d 4 →L[ℂ] L2d 4) :
    L2d 4 →L[ℂ] L2d 4 :=
  (innerStoneFlow p (-t)).comp (A.comp (innerStoneFlow p t))

/-- Heisenberg evolution of a bounded outer observable. -/
def outerHeisenberg (p : Parameters) (t : ℝ)
    (A : hbosonicFock (L2dSpace 4) →L[ℂ] hbosonicFock (L2dSpace 4)) :
    hbosonicFock (L2dSpace 4) →L[ℂ] hbosonicFock (L2dSpace 4) :=
  (outerStoneFlow p (-t)).comp (A.comp (outerStoneFlow p t))

/-- Ordered product of Heisenberg-evolved inner observables. -/
def innerHeisenbergProduct (p : Parameters) :
    (L2d 4 →L[ℂ] L2d 4) →
      List (ℝ × (L2d 4 →L[ℂ] L2d 4)) → (L2d 4 →L[ℂ] L2d 4)
  | A, [] => A
  | A, (t, B) :: rest => innerHeisenbergProduct p (A.comp (innerHeisenberg p t B)) rest

/-- Ordered product of Heisenberg-evolved outer observables. -/
def outerHeisenbergProduct (p : Parameters) :
    (hbosonicFock (L2dSpace 4) →L[ℂ] hbosonicFock (L2dSpace 4)) →
      List (ℝ × (hbosonicFock (L2dSpace 4) →L[ℂ] hbosonicFock (L2dSpace 4))) →
        (hbosonicFock (L2dSpace 4) →L[ℂ] hbosonicFock (L2dSpace 4))
  | A, [] => A
  | A, (t, B) :: rest =>
      outerHeisenbergProduct p (A.comp (outerHeisenberg p t B)) rest

private theorem comp_comm_of_comm {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (T A B : H →L[ℂ] H)
    (hA : T.comp A = A.comp T) (hB : T.comp B = B.comp T) :
    T.comp (A.comp B) = (A.comp B).comp T := by
  rw [← ContinuousLinearMap.comp_assoc, hA, ContinuousLinearMap.comp_assoc, hB,
    ← ContinuousLinearMap.comp_assoc]

theorem innerHeisenberg_comm (p : Parameters) (t : ℝ)
    (A : L2d 4 →L[ℂ] L2d 4)
    (hA : ∀ v : Fin 3 → ℝ,
      (momContTranslationCLM v).comp A = A.comp (momContTranslationCLM v)) :
    ∀ v : Fin 3 → ℝ,
      (momContTranslationCLM v).comp (innerHeisenberg p t A) =
        (innerHeisenberg p t A).comp (momContTranslationCLM v) := by
  intro v
  exact heisenberg_preserves_translation_invariant p t A hA v

theorem outerHeisenberg_comm (p : Parameters) (t : ℝ)
    (A : hbosonicFock (L2dSpace 4) →L[ℂ] hbosonicFock (L2dSpace 4))
    (hA : ∀ v : Fin 3 → ℝ,
      (outerTranslationCLM v).comp A = A.comp (outerTranslationCLM v)) :
    ∀ v : Fin 3 → ℝ,
      (outerTranslationCLM v).comp (outerHeisenberg p t A) =
        (outerHeisenberg p t A).comp (outerTranslationCLM v) := by
  intro v
  exact outer_heisenberg_preserves_translation_invariant p t A hA v

/-- **Inner multi-time rest-frame moment equality**: every finite ordered product of
Heisenberg-evolved translation-invariant observables has the same expectation in the finite
weight translation mixture as in the representative vector `ψ`. -/
theorem translationMix_innerHeisenbergProduct_eq (p : Parameters)
    (n : ℕ) (w : Fin n → ℝ) (hw0 : ∀ j, 0 ≤ w j) (hw1 : ∑ j, w j = 1)
    (a : Fin n → (Fin 3 → ℝ)) (ψ : L2d 4)
    (A : L2d 4 →L[ℂ] L2d 4)
    (hA : ∀ v : Fin 3 → ℝ,
      (momContTranslationCLM v).comp A = A.comp (momContTranslationCLM v))
    (word : List (ℝ × (L2d 4 →L[ℂ] L2d 4)))
    (hword : ∀ tB ∈ word, ∀ v : Fin 3 → ℝ,
      (momContTranslationCLM v).comp tB.2 = tB.2.comp (momContTranslationCLM v)) :
    (translationMix n w hw0 hw1 a ψ).exp (innerHeisenbergProduct p A word) =
      ⟪ψ, innerHeisenbergProduct p A word ψ⟫_ℂ := by
  refine translationMix_exp_eq_of_comm n w hw0 hw1 a ψ
    (innerHeisenbergProduct p A word) ?_
  intro v
  induction word generalizing A with
  | nil => exact hA v
  | cons tB rest ih =>
      have hB : ∀ v : Fin 3 → ℝ,
          (momContTranslationCLM v).comp tB.2 = tB.2.comp (momContTranslationCLM v) :=
        fun v => hword tB (by simp) v
      have hA' : ∀ v : Fin 3 → ℝ,
          (momContTranslationCLM v).comp (A.comp (innerHeisenberg p tB.1 tB.2)) =
            (A.comp (innerHeisenberg p tB.1 tB.2)).comp (momContTranslationCLM v) := by
        intro v
        exact comp_comm_of_comm (momContTranslationCLM v) A (innerHeisenberg p tB.1 tB.2)
          (hA v) (innerHeisenberg_comm p tB.1 tB.2 hB v)
      exact ih _ hA' (fun tC htC => hword tC (by simp [htC]))

/-- **Outer multi-time rest-frame moment equality**: every finite ordered product of
Heisenberg-evolved translation-invariant outer observables has the same expectation in the
finite weight translation mixture as in the representative vector `Ψ`. -/
theorem outerTranslationMix_outerHeisenbergProduct_eq (p : Parameters)
    (n : ℕ) (w : Fin n → ℝ) (hw0 : ∀ j, 0 ≤ w j) (hw1 : ∑ j, w j = 1)
    (a : Fin n → (Fin 3 → ℝ)) (Ψ : hbosonicFock (L2dSpace 4))
    (A : hbosonicFock (L2dSpace 4) →L[ℂ] hbosonicFock (L2dSpace 4))
    (hA : ∀ v : Fin 3 → ℝ,
      (outerTranslationCLM v).comp A = A.comp (outerTranslationCLM v))
    (word : List (ℝ × (hbosonicFock (L2dSpace 4) →L[ℂ] hbosonicFock (L2dSpace 4))))
    (hword : ∀ tB ∈ word, ∀ v : Fin 3 → ℝ,
      (outerTranslationCLM v).comp tB.2 = tB.2.comp (outerTranslationCLM v)) :
    (outerTranslationMix n w hw0 hw1 a Ψ).exp (outerHeisenbergProduct p A word) =
      ⟪Ψ, outerHeisenbergProduct p A word Ψ⟫_ℂ := by
  refine outerTranslationMix_exp_eq_of_comm n w hw0 hw1 a Ψ
    (outerHeisenbergProduct p A word) ?_
  intro v
  induction word generalizing A with
  | nil => exact hA v
  | cons tB rest ih =>
      have hB : ∀ v : Fin 3 → ℝ,
          (outerTranslationCLM v).comp tB.2 = tB.2.comp (outerTranslationCLM v) :=
        fun v => hword tB (by simp) v
      have hA' : ∀ v : Fin 3 → ℝ,
          (outerTranslationCLM v).comp (A.comp (outerHeisenberg p tB.1 tB.2)) =
            (A.comp (outerHeisenberg p tB.1 tB.2)).comp (outerTranslationCLM v) := by
        intro v
        exact comp_comm_of_comm (outerTranslationCLM v) A (outerHeisenberg p tB.1 tB.2)
          (hA v) (outerHeisenberg_comm p tB.1 tB.2 hB v)
      exact ih _ hA' (fun tC htC => hword tC (by simp [htC]))

end
end BookProof.Phi4
