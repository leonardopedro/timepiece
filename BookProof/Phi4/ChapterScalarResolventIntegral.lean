import BookProof.Phi4.ChapterScalarSpectralMeasure

/-!
# The resolvent integral and the point at infinity

`ChapterScalarSpectralMeasure` builds the scalar Borel spectral measure of `clExt outerHam` from
the Stone flow and proves the spectral-integral identity for continuous test functions that factor
through the real energy coordinate.  That identity cannot be applied directly to the resolvent
symbol `λ ↦ (λ + i)⁻¹`: the inverse Cayley coordinate assigns the value `0` to the point `z = 1`
of the Cayley circle (Lean's total division), so on the spectrum

* `resSymbol z = (1 - z)/(2i)` tends to `0` at `z = 1`, while
* `(energy z + i)⁻¹` equals `-i` at `z = 1`.

The two symbols therefore differ at exactly one point, and the identity holds as soon as the
Cayley spectral measure charges no mass there.  That is the content of this chapter: the point at
infinity is not an eigenvalue of the Cayley transform (`1 - V = -2i(A + i)⁻¹` is injective), and a
normal operator's spectral measure has no atom at a non-eigenvalue.

## The no-atom argument

For a point `λ` in the spectrum and the bumps `bump n z = max 0 (1 - n‖z - λ‖)`, the vector
`u n = bump n (T) ξ` satisfies

* `‖u n‖²` is antitone and bounded below by `μ {λ}` (the bump equals `1` at `λ`),
* `‖u n - u m‖² ≤ ‖u n‖² - ‖u m‖²` for `n ≤ m` (the bumps are nested), so `u n` is Cauchy,
* `‖(T - λ) u n‖ ≤ C/n` (the symbol `z - λ` is bounded by `1/n` on the support of the bump).

If `μ {λ} > 0` the limit `u` is nonzero and `(T - λ)u = 0`, so `λ` is an eigenvalue.  Hence a
non-eigenvalue carries no atom (`spectralMeasure_singleton_eq_zero_of_injective`).

## The resolvent identity

Applying that with `λ = 1` for the Cayley transform removes the single disagreement, and the
spectral-integral identity for the resolvent symbol becomes
`∫ t, (t + i)⁻¹ dμ_ξ = ⟪ξ, (A + i)⁻¹ ξ⟫` (`outerSpectralMeasure_integral_resolvent`).
-/

namespace BookProof.Phi4

open BookProof.ChapterCayleyTransform BookProof.ChapterCayleySpectralModel
open BookProof.ChapterSpectralMultiplication BookProof.ChapterStoneResolvent
open BookProof.DirectSumEdge BookProof.FarisLavine
open BookProof.HermiteProductCore BookProof.HermiteProductBasis
open BookProof.YangMillsNonAbelianEsa BookProof.EsaClosure
open FockStatistics SecondQuantizationCore ReducedEsa
open MeasureTheory Complex Filter

open scoped InnerProductSpace Topology

noncomputable section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-! ## A normal operator's spectral measure has no atom at a non-eigenvalue -/

/-- The real bump `w ↦ max 0 (1 - n‖w - λ‖)` at a spectral point `λ`. -/
noncomputable def spectrumBumpR (T : H →L[ℂ] H) (lam : ℂ) (n : ℕ) :
    C(spectrum ℂ T, ℝ) :=
  ⟨fun z => max 0 (1 - (n : ℝ) * ‖(z : ℂ) - lam‖), by fun_prop⟩

/-- The complex form of the bump. -/
noncomputable def spectrumBump (T : H →L[ℂ] H) (lam : ℂ) (n : ℕ) :
    C(spectrum ℂ T, ℂ) :=
  ⟨fun z => ((spectrumBumpR T lam n z : ℝ) : ℂ),
    Complex.continuous_ofReal.comp (spectrumBumpR T lam n).continuous⟩

omit [CompleteSpace H] in
@[simp] theorem spectrumBumpR_apply (T : H →L[ℂ] H) (lam : ℂ) (n : ℕ)
    (z : spectrum ℂ T) :
    spectrumBumpR T lam n z = max 0 (1 - (n : ℝ) * ‖(z : ℂ) - lam‖) := rfl

omit [CompleteSpace H] in
@[simp] theorem spectrumBump_apply (T : H →L[ℂ] H) (lam : ℂ) (n : ℕ)
    (z : spectrum ℂ T) :
    spectrumBump T lam n z
      = ((max 0 (1 - (n : ℝ) * ‖(z : ℂ) - lam‖) : ℝ) : ℂ) := rfl

omit [CompleteSpace H] in
theorem norm_spectrumBump (T : H →L[ℂ] H) (lam : ℂ) (n : ℕ) (z : spectrum ℂ T) :
    ‖spectrumBump T lam n z‖ = spectrumBumpR T lam n z := by
  rw [spectrumBump_apply, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (le_max_left (0 : ℝ) _)]
  rfl

omit [CompleteSpace H] in
theorem spectrumBumpR_le_one (T : H →L[ℂ] H) (lam : ℂ) (n : ℕ) (z : spectrum ℂ T) :
    spectrumBumpR T lam n z ≤ 1 := by
  have hd : (0 : ℝ) ≤ ‖(z : ℂ) - lam‖ := norm_nonneg _
  have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hle : 1 - (n : ℝ) * ‖(z : ℂ) - lam‖ ≤ 1 := by
    nlinarith [mul_nonneg hn hd]
  exact max_le zero_le_one hle

omit [CompleteSpace H] in
theorem spectrumBump_at (T : H →L[ℂ] H) (lam : ℂ) (n : ℕ) (hlam : lam ∈ spectrum ℂ T) :
    spectrumBump T lam n (Subtype.mk lam hlam) = 1 := by
  rw [spectrumBump_apply]
  simp

omit [CompleteSpace H] in
theorem spectrumBump_antitone (T : H →L[ℂ] H) (lam : ℂ) {n m : ℕ} (hnm : n ≤ m)
    (z : spectrum ℂ T) :
    ‖spectrumBump T lam m z‖ ≤ ‖spectrumBump T lam n z‖ := by
  rw [norm_spectrumBump, norm_spectrumBump]
  have hd : (0 : ℝ) ≤ ‖(z : ℂ) - lam‖ := norm_nonneg _
  have hcast : (n : ℝ) ≤ (m : ℝ) := by exact_mod_cast hnm
  have hle : 1 - (m : ℝ) * ‖(z : ℂ) - lam‖ ≤ 1 - (n : ℝ) * ‖(z : ℂ) - lam‖ := by
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ (m : ℝ) - n) hd]
  exact max_le_max_left _ hle

omit [CompleteSpace H] in
theorem spectrumBump_support (T : H →L[ℂ] H) (lam : ℂ) {n : ℕ} (hn : n ≠ 0)
    {z : spectrum ℂ T} (hz : spectrumBump T lam n z ≠ 0) :
    ‖(z : ℂ) - lam‖ ≤ (n : ℝ)⁻¹ := by
  have hval : 0 < spectrumBumpR T lam n z := by
    rw [← norm_spectrumBump]
    exact norm_pos_iff.mpr hz
  have hpos : 0 < 1 - (n : ℝ) * ‖(z : ℂ) - lam‖ := by
    by_contra hle
    push_neg at hle
    have hzero : spectrumBumpR T lam n z = 0 := max_eq_left hle
    rw [hzero] at hval
    exact lt_irrefl 0 hval
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  rw [inv_eq_one_div, le_div_iff₀ hnpos]
  nlinarith [mul_comm (n : ℝ) ‖(z : ℂ) - lam‖]

set_option maxHeartbeats 4000000 in
-- The bump sequence and its integral comparisons need more than the default budget.
/-- **No atom at a non-eigenvalue.**  If the spectral point `λ` is not an eigenvalue of the
bounded normal operator `T` — that is, `x ↦ T x - λ • x` is injective — then the spectral measure
of `T` at `ξ` charges no mass at `λ`. -/
theorem spectralMeasure_singleton_eq_zero_of_injective
    (T : H →L[ℂ] H) (hT : IsStarNormal T) (xi : H) {lam : ℂ} (hlam : lam ∈ spectrum ℂ T)
    (hInj : Function.Injective fun x : H => T x - lam • x) :
    spectralMeasure T hT xi {z : {x // x ∈ spectrum ℂ T} | (z : ℂ) = lam} = 0 := by
  classical
  set z0 : { x // x ∈ spectrum ℂ T } := Subtype.mk lam hlam with hz0def
  have hz0 : (z0 : ℂ) = lam := rfl
  have hset : {z : {x // x ∈ spectrum ℂ T} | (z : ℂ) = lam} = {z0} := by
    ext z
    simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
    exact ⟨fun h => Subtype.ext (h.trans hz0.symm), fun h => h ▸ hz0⟩
  rw [hset]
  set u : ℕ → H := fun n => cfcHom hT (spectrumBump T lam n) xi with hndef
  set c : ℕ → ℝ := fun n => ‖u n‖ ^ 2 with hcdef
  -- The square of the `L²` norm of a continuous symbol is its integral of `‖·‖²`.
  have hsq : ∀ f : C(spectrum ℂ T, ℂ),
      ‖cfcHom hT f xi‖ ^ 2 = ∫ z, ‖f z‖ ^ 2 ∂(spectralMeasure T hT xi) := by
    intro f
    have h1 : inner ℂ xi (cfcHom hT (star f * f) xi)
        = ((‖cfcHom hT f xi‖ : ℝ) ^ 2 : ℂ) :=
      vectorState_star_mul_self T hT xi f
    have h2 : inner ℂ xi (cfcHom hT (star f * f) xi)
        = ∫ z, (star f * f) z ∂(spectralMeasure T hT xi) :=
      integral_spectralMeasure T hT xi (star f * f)
    have hpt : ∀ z : spectrum ℂ T, (star f * f) z = ((‖f z‖ ^ 2 : ℝ) : ℂ) := by
      intro z
      rw [ContinuousMap.mul_apply, ContinuousMap.star_apply, RCLike.star_def]
      simpa using RCLike.conj_mul (f z)
    have h3 : ((‖cfcHom hT f xi‖ : ℝ) ^ 2 : ℂ)
        = ∫ z, ((‖f z‖ ^ 2 : ℝ) : ℂ) ∂(spectralMeasure T hT xi) := by
      rw [← h1, h2]
      exact integral_congr_ae (.of_forall hpt)
    have h4 : ((∫ z, ‖f z‖ ^ 2 ∂(spectralMeasure T hT xi) : ℝ) : ℂ)
        = ∫ z, ((‖f z‖ ^ 2 : ℝ) : ℂ) ∂(spectralMeasure T hT xi) :=
      integral_ofReal.symm
    rw [← h4] at h3
    exact_mod_cast h3
  -- Every continuous symbol has an integrable `‖·‖²`.
  have hint : ∀ f : C(spectrum ℂ T, ℂ),
      Integrable (fun z => ‖f z‖ ^ 2) (spectralMeasure T hT xi) := by
    intro f
    refine Integrable.of_bound ?_ (‖f‖ ^ 2) (.of_forall fun z => ?_)
    · exact ((continuous_norm.comp f.continuous).pow 2).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (ContinuousMap.norm_coe_le_norm f z) 2
  -- The bumps are nested, so the squared norms form an antitone sequence.
  have hc_anti : ∀ n m : ℕ, n ≤ m → c m ≤ c n := by
    intro n m hnm
    rw [hcdef]
    simp only
    rw [hsq (spectrumBump T lam m), hsq (spectrumBump T lam n)]
    refine integral_mono (hint (spectrumBump T lam m)) (hint (spectrumBump T lam n)) ?_
    intro z
    exact pow_le_pow_left₀ (norm_nonneg _) (spectrumBump_antitone T lam hnm z) 2
  -- Each bump is `1` at `λ`, so its squared norm is at least the mass at `λ`.
  have hc_lower : ∀ n, (spectralMeasure T hT xi {z0}).toReal ≤ c n := by
    intro n
    rw [hcdef]
    simp only
    rw [hsq (spectrumBump T lam n)]
    have hpt : ∀ z : spectrum ℂ T,
        Set.indicator {z0} (fun _ => (1 : ℝ)) z ≤ ‖spectrumBump T lam n z‖ ^ 2 := by
      intro z
      by_cases hz : z = z0
      · subst hz
        rw [Set.indicator_of_mem (Set.mem_singleton _), spectrumBump_at T lam n hlam]
        norm_num
      · rw [Set.indicator_of_notMem (by simpa using hz)]
        exact sq_nonneg _
    have hbound : Integrable (Set.indicator {z0} (fun _ => (1 : ℝ)))
        (spectralMeasure T hT xi) := by
      refine Integrable.of_bound ?_ 1 (.of_forall fun z => ?_)
      · exact (measurable_const.indicator (measurableSet_singleton z0)).aestronglyMeasurable
      · rw [Real.norm_eq_abs]
        by_cases hz : z = z0
        · rw [Set.indicator_of_mem (by simpa using hz)]; norm_num
        · rw [Set.indicator_of_notMem (by simpa using hz)]; norm_num
    calc (spectralMeasure T hT xi {z0}).toReal
        = ∫ z, Set.indicator {z0} (fun _ => (1 : ℝ)) z ∂(spectralMeasure T hT xi) := by
          rw [integral_indicator (measurableSet_singleton z0), setIntegral_const,
            smul_eq_mul, mul_one, Measure.real_def]
      _ ≤ ∫ z, ‖spectrumBump T lam n z‖ ^ 2 ∂(spectralMeasure T hT xi) := by
          refine integral_mono hbound (hint (spectrumBump T lam n)) ?_
          intro z
          exact hpt z
  -- Nested bumps make the vectors Cauchy: `‖u n - u m‖² ≤ c n - c m`.
  have hc_diff : ∀ n m : ℕ, n ≤ m → ‖u n - u m‖ ^ 2 ≤ c n - c m := by
    intro n m hnm
    have hsub : u n - u m = cfcHom hT (spectrumBump T lam n - spectrumBump T lam m) xi := by
      rw [hndef]
      simp only
      rw [map_sub]
      rfl
    rw [hsub, hsq (spectrumBump T lam n - spectrumBump T lam m), hcdef]
    simp only
    rw [hsq (spectrumBump T lam n), hsq (spectrumBump T lam m)]
    have hpt : ∀ z : spectrum ℂ T,
        ‖(spectrumBump T lam n - spectrumBump T lam m) z‖ ^ 2
          ≤ ‖spectrumBump T lam n z‖ ^ 2 - ‖spectrumBump T lam m z‖ ^ 2 := by
      intro z
      have hle : ‖spectrumBump T lam m z‖ ≤ ‖spectrumBump T lam n z‖ :=
        spectrumBump_antitone T lam hnm z
      have hdiff : (spectrumBump T lam n - spectrumBump T lam m) z
          = (((‖spectrumBump T lam n z‖ - ‖spectrumBump T lam m z‖ : ℝ)) : ℂ) := by
        rw [norm_spectrumBump, norm_spectrumBump, ContinuousMap.sub_apply,
          spectrumBump_apply, spectrumBump_apply, ← Complex.ofReal_sub,
          spectrumBumpR_apply, spectrumBumpR_apply]
      rw [hdiff, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
      nlinarith [norm_nonneg (spectrumBump T lam m z)]
    have hsqd := hsq (spectrumBump T lam n - spectrumBump T lam m)
    have hsqn := hsq (spectrumBump T lam n)
    have hsqm := hsq (spectrumBump T lam m)
    have hIntA : Integrable (fun z =>
        ‖(spectrumBump T lam n - spectrumBump T lam m) z‖ ^ 2) (spectralMeasure T hT xi) :=
      hint (spectrumBump T lam n - spectrumBump T lam m)
    have hIntB : Integrable (fun z => ‖spectrumBump T lam n z‖ ^ 2
        - ‖spectrumBump T lam m z‖ ^ 2) (spectralMeasure T hT xi) :=
      (hint (spectrumBump T lam n)).sub (hint (spectrumBump T lam m))
    have h1 : ‖u n - u m‖ ^ 2
        = ∫ z, ‖(spectrumBump T lam n - spectrumBump T lam m) z‖ ^ 2
            ∂(spectralMeasure T hT xi) := by
      rw [hsub, hsqd]
    have h2 : ∫ z, ‖(spectrumBump T lam n - spectrumBump T lam m) z‖ ^ 2
          ∂(spectralMeasure T hT xi)
        ≤ (∫ z, ‖spectrumBump T lam n z‖ ^ 2 ∂(spectralMeasure T hT xi))
          - ∫ z, ‖spectrumBump T lam m z‖ ^ 2 ∂(spectralMeasure T hT xi) :=
      calc ∫ z, ‖(spectrumBump T lam n - spectrumBump T lam m) z‖ ^ 2
            ∂(spectralMeasure T hT xi)
          ≤ ∫ z, (‖spectrumBump T lam n z‖ ^ 2 - ‖spectrumBump T lam m z‖ ^ 2)
              ∂(spectralMeasure T hT xi) := integral_mono hIntA hIntB (fun z => hpt z)
        _ = (∫ z, ‖spectrumBump T lam n z‖ ^ 2 ∂(spectralMeasure T hT xi))
              - ∫ z, ‖spectrumBump T lam m z‖ ^ 2 ∂(spectralMeasure T hT xi) :=
            integral_sub (hint (spectrumBump T lam n)) (hint (spectrumBump T lam m))
    have h3 : c n - c m = (∫ z, ‖spectrumBump T lam n z‖ ^ 2 ∂(spectralMeasure T hT xi))
          - ∫ z, ‖spectrumBump T lam m z‖ ^ 2 ∂(spectralMeasure T hT xi) := by
      rw [hcdef]
      simp only
      rw [hsqn, hsqm]
    linarith
  by_contra hne
  have hpos : 0 < (spectralMeasure T hT xi {z0}).toReal :=
    ENNReal.toReal_pos hne (measure_ne_top _ _)
  have hbdd : BddBelow (Set.range c) := ⟨0, by rintro _ ⟨n, rfl⟩; exact sq_nonneg _⟩
  have hci : Tendsto c atTop (𝓝 (⨅ n, c n)) := tendsto_atTop_ciInf hc_anti hbdd
  have hL : (spectralMeasure T hT xi {z0}).toReal ≤ ⨅ n, c n := le_ciInf hc_lower
  -- The sequence is Cauchy.
  have hcauchy : CauchySeq u := by
    rw [Metric.cauchySeq_iff]
    intro eps heps
    have hzero : Tendsto (fun n => c n - ⨅ k, c k) atTop (𝓝 0) := by
      simpa using hci.sub_const (⨅ k, c k)
    have hev : ∀ᶠ n in atTop, c n - ⨅ k, c k < eps ^ 2 :=
      (tendsto_order.1 hzero).2 _ (by positivity)
    obtain ⟨N, hN⟩ := eventually_atTop.1 hev
    refine ⟨N, fun m hm n hn => ?_⟩
    have hmn_ge : (⨅ k, c k) ≤ c m := ciInf_le hbdd m
    have hnn_ge : (⨅ k, c k) ≤ c n := ciInf_le hbdd n
    have hkey : ‖u m - u n‖ ^ 2 < eps ^ 2 := by
      rcases le_total m n with hle | hle
      · have h1 := hc_diff m n hle
        have h2 : c m - c n ≤ c m - ⨅ k, c k := sub_le_sub_left hnn_ge (c m)
        nlinarith [hN m hm]
      · have h1 := hc_diff n m hle
        have h2 : c n - c m ≤ c n - ⨅ k, c k := sub_le_sub_left hmn_ge (c n)
        rw [norm_sub_rev]
        nlinarith [hN n hn]
    have hnn : (0 : ℝ) ≤ ‖u m - u n‖ := norm_nonneg _
    have : ‖u m - u n‖ < eps := by
      nlinarith [heps, hkey, hnn]
    simpa [dist_eq_norm] using this
  obtain ⟨ulim, hconv⟩ := cauchySeq_tendsto_of_complete hcauchy
  -- The limit is nonzero because the squared norms stay above the mass at `λ`.
  have hsq_tendsto : Tendsto (fun n => ‖u n‖ ^ 2) atTop (𝓝 (‖ulim‖ ^ 2)) := by
    have h1 : Tendsto (fun n => ‖u n‖) atTop (𝓝 ‖ulim‖) :=
      (continuous_norm.tendsto ulim).comp hconv
    exact h1.pow 2
  have hlim_eq : ‖ulim‖ ^ 2 = ⨅ n, c n := tendsto_nhds_unique hsq_tendsto hci
  have hnorm_pos : 0 < ‖ulim‖ := by
    have hsq_pos : 0 < ‖ulim‖ ^ 2 := by rw [hlim_eq]; linarith
    nlinarith [norm_nonneg ulim]
  have hulim_ne : ulim ≠ 0 := by
    intro hzero
    rw [hzero, norm_zero] at hnorm_pos
    exact lt_irrefl _ hnorm_pos
  -- Symbol bookkeeping for the shifted operator.
  have hconst : ∀ cc : ℂ,
      cfcHom hT (ContinuousMap.const (spectrum ℂ T) cc) = cc • (1 : H →L[ℂ] H) := by
    intro cc
    rw [show ContinuousMap.const (spectrum ℂ T) cc
        = cc • (1 : C(spectrum ℂ T, ℂ)) by ext z; simp, map_smul, map_one]
  have hcoord : cfcHom hT (coordFn T - ContinuousMap.const (spectrum ℂ T) lam)
      = T - lam • 1 := by
    rw [map_sub, hconst, cfcHom_coordFn]
  -- The shifted operator is the functional calculus of the symbol `w - λ`.
  have hkill : ∀ n : ℕ, (T - lam • 1) (u n)
      = cfcHom hT ((coordFn T - ContinuousMap.const (spectrum ℂ T) lam)
          * spectrumBump T lam n) xi := by
    intro n
    have hu_eq : u n = cfcHom hT (spectrumBump T lam n) xi := by rw [hndef]
    rw [hu_eq, ← hcoord]
    change ((cfcHom hT (coordFn T - ContinuousMap.const (spectrum ℂ T) lam)
        * cfcHom hT (spectrumBump T lam n)) xi)
      = cfcHom hT ((coordFn T - ContinuousMap.const (spectrum ℂ T) lam)
          * spectrumBump T lam n) xi
    rw [← map_mul]
  -- The functional calculus is bounded from `L²`.
  obtain ⟨C, hC0, hC⟩ : ∃ C : ℝ, 0 ≤ C ∧ ∀ g : C(spectrum ℂ T, ℂ),
      ‖ContinuousMap.toLp 2 (spectralMeasure T hT xi) ℂ g‖ ≤ C * ‖g‖ :=
    ⟨‖(ContinuousMap.toLp 2 (spectralMeasure T hT xi) ℂ :
        C(spectrum ℂ T, ℂ) →L[ℂ] Lp ℂ 2 (spectralMeasure T hT xi))‖, norm_nonneg _,
      fun g => ContinuousLinearMap.le_opNorm _ g⟩
  have hbound : ∀ n : ℕ, 1 ≤ n → ‖(T - lam • 1) (u n)‖ ≤ C / n := by
    intro n hn
    rw [hkill n, norm_cfcHom_apply]
    have hn0 : n ≠ 0 := by omega
    have hsup : ‖(coordFn T - ContinuousMap.const (spectrum ℂ T) lam)
        * spectrumBump T lam n‖ ≤ (n : ℝ)⁻¹ := by
      have hnorm := ContinuousMap.norm_le
        (f := (coordFn T - ContinuousMap.const (spectrum ℂ T) lam) * spectrumBump T lam n)
        (C := (n : ℝ)⁻¹) (by positivity)
      rw [hnorm]
      intro z
      rw [ContinuousMap.mul_apply]
      have hsub_apply : (coordFn T - ContinuousMap.const (spectrum ℂ T) lam) z
          = (z : ℂ) - lam := by
        simp [coordFn]
      rw [hsub_apply]
      by_cases hz : spectrumBump T lam n z = 0
      · rw [hz, mul_zero, norm_zero]
        positivity
      · rw [norm_mul]
        have h1 : ‖(z : ℂ) - lam‖ ≤ (n : ℝ)⁻¹ := spectrumBump_support T lam hn0 hz
        have h2 : ‖spectrumBump T lam n z‖ ≤ 1 := by
          rw [norm_spectrumBump]
          exact spectrumBumpR_le_one T lam n z
        calc ‖(z : ℂ) - lam‖ * ‖spectrumBump T lam n z‖
            ≤ (n : ℝ)⁻¹ * 1 := mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
          _ = (n : ℝ)⁻¹ := mul_one _
    calc ‖ContinuousMap.toLp 2 (spectralMeasure T hT xi) ℂ
          ((coordFn T - ContinuousMap.const (spectrum ℂ T) lam) * spectrumBump T lam n)‖
        ≤ C * ‖(coordFn T - ContinuousMap.const (spectrum ℂ T) lam)
            * spectrumBump T lam n‖ := hC _
      _ ≤ C * (n : ℝ)⁻¹ := mul_le_mul_of_nonneg_left hsup hC0
      _ = C / n := by rw [div_eq_mul_inv]
  have hsmall : Tendsto (fun n : ℕ => ‖(T - lam • 1) (u n)‖) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro eps heps
    have hdiv : Tendsto (fun n : ℕ => C / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_div_atTop_nhds_zero_nat C
    rw [Metric.tendsto_atTop] at hdiv
    obtain ⟨N, hN⟩ := hdiv eps heps
    refine ⟨max N 1, fun n hn => ?_⟩
    have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
    have hNn : N ≤ n := le_trans (le_max_left _ _) hn
    have h1 := hbound n hn1
    have h2 := hN n hNn
    have hpos' : (0 : ℝ) ≤ C / (n : ℝ) := by positivity
    have h2' : C / (n : ℝ) < eps := by
      have h := h2
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hpos'] at h
      exact h
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
    exact lt_of_le_of_lt h1 h2'
  have hcont : Tendsto (fun n => (T - lam • 1) (u n)) atTop (𝓝 ((T - lam • 1) ulim)) :=
    ((T - lam • 1).continuous.tendsto ulim).comp hconv
  have hzero' : Tendsto (fun n => (T - lam • 1) (u n)) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr hsmall
  have hzero : (T - lam • 1) ulim = 0 := tendsto_nhds_unique hcont hzero'
  have hTzero : T ulim - lam • ulim = 0 := by
    simpa only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.one_apply] using hzero
  have hfinal : ulim = 0 := by
    refine hInj ?_
    change T ulim - lam • ulim = T 0 - lam • 0
    rw [hTzero]
    simp
  exact hulim_ne hfinal

end

/-! ## The Cayley transform has no mass at the point at infinity -/

variable (p : Parameters)

/-- `1 - V = -2i(A + i)⁻¹` is injective, so the point `1` of the Cayley circle is not an
eigenvalue of the Cayley transform. -/
theorem outerCayley_sub_one_injective :
    Function.Injective fun x : hbosonicFock (L2dSpace 4) =>
      outerCayleyCLM p x - (1 : ℂ) • x := by
  have hker : ∀ x : hbosonicFock (L2dSpace 4),
      outerCayleyCLM p x - (1 : ℂ) • x = 0 → x = 0 := by
    intro x hx
    have hx' : x - outerCayleyCLM p x = 0 := by
      have h := sub_eq_zero.mp hx
      simp only [one_smul] at h
      exact sub_eq_zero.mpr h.symm
    have hres : (((outerSelfAdjoint p).res (-1)) x : hbosonicFock (L2dSpace 4)) = 0 := by
      rw [res_neg_one_eq_cayley]
      have hzero : x - cayley (outerSelfAdjoint p) x = 0 := by
        simpa only [outerCayleyCLM, cayleyCLM_apply] using hx'
      rw [hzero, smul_zero]
    have hshift : (outerSelfAdjoint p).shift (-1) ((outerSelfAdjoint p).res (-1) x) = x :=
      (outerSelfAdjoint p).shift_res (by norm_num : (-1 : ℝ) ≠ 0) x
    have hres' : (outerSelfAdjoint p).res (-1) x = 0 := Subtype.ext hres
    rw [hres'] at hshift
    simpa using hshift.symm
  intro x y hxy
  have hdiff : outerCayleyCLM p (x - y) - (1 : ℂ) • (x - y) = 0 := by
    have hsplit : outerCayleyCLM p (x - y) - (1 : ℂ) • (x - y)
        = (outerCayleyCLM p x - (1 : ℂ) • x) - (outerCayleyCLM p y - (1 : ℂ) • y) := by
      rw [map_sub, smul_sub]
      abel
    rw [hsplit]
    have hxy' : outerCayleyCLM p x - (1 : ℂ) • x
        = outerCayleyCLM p y - (1 : ℂ) • y := hxy
    rw [hxy', sub_self]
  exact sub_eq_zero.mp (hker (x - y) hdiff)

/-- **The point at infinity carries no spectral mass.**  The Cayley spectral measure of the outer
Hamiltonian's generator charges nothing at `z = 1`. -/
theorem outerCayley_spectralMeasure_singleton_one_eq_zero
    (ξ : hbosonicFock (L2dSpace 4)) (h1 : (1 : ℂ) ∈ spectrum ℂ (outerCayleyCLM p)) :
    spectralMeasure (outerCayleyCLM p) (outerCayley_isStarNormal p) ξ
      {z : {x // x ∈ spectrum ℂ (outerCayleyCLM p)} | (z : ℂ) = 1} = 0 :=
  spectralMeasure_singleton_eq_zero_of_injective (outerCayleyCLM p)
    (outerCayley_isStarNormal p) ξ h1 (outerCayley_sub_one_injective p)

/-! ## The resolvent identity -/

set_option maxHeartbeats 1000000 in
-- The almost-everywhere comparison needs more than the default budget.
/-- **The resolvent is an integral against the spectral measure.**  Having removed the single
point at infinity, the symbol `λ ↦ (λ + i)⁻¹` and the resolvent symbol agree almost everywhere, so
the spectral integral of the resolvent symbol is the resolvent pairing. -/
theorem outerSpectralMeasure_integral_resolvent (ξ : hbosonicFock (L2dSpace 4)) :
    ∫ t, ((t : ℂ) + Complex.I)⁻¹ ∂(outerSpectralMeasure p ξ)
      = inner ℂ ξ (cfcHom (outerCayley_isStarNormal p)
          (resSymbol (outerSelfAdjoint p)) ξ) := by
  have hcont : Continuous fun t : ℝ => ((t : ℂ) + Complex.I)⁻¹ := by
    refine Continuous.inv₀ (by fun_prop) ?_
    intro t h
    have him := congrArg Complex.im h
    simp at him
  rw [outerSpectralMeasure_integral p ξ hcont]
  have hstep : inner ℂ ξ (cfcHom (outerCayley_isStarNormal p)
        (resSymbol (outerSelfAdjoint p)) ξ)
      = ∫ z, resSymbol (outerSelfAdjoint p) z
          ∂(spectralMeasure (outerCayleyCLM p) (outerCayley_isStarNormal p) ξ) :=
    integral_spectralMeasure (T := outerCayleyCLM p) (hT := outerCayley_isStarNormal p)
      (xi := ξ) (resSymbol (outerSelfAdjoint p))
  rw [hstep]
  refine integral_congr_ae ?_
  have hne : ∀ᵐ z : {x // x ∈ spectrum ℂ (outerCayleyCLM p)}
      ∂(spectralMeasure (outerCayleyCLM p) (outerCayley_isStarNormal p) ξ), (z : ℂ) ≠ 1 := by
    rw [MeasureTheory.ae_iff]
    have hset : {a : {x // x ∈ spectrum ℂ (outerCayleyCLM p)} | ¬ (a : ℂ) ≠ 1}
        = {z : {x // x ∈ spectrum ℂ (outerCayleyCLM p)} | (z : ℂ) = 1} := by
      ext z
      simp
    rw [hset]
    by_cases h1 : (1 : ℂ) ∈ spectrum ℂ (outerCayleyCLM p)
    · exact outerCayley_spectralMeasure_singleton_one_eq_zero p ξ h1
    · have hEq : {z : {x // x ∈ spectrum ℂ (outerCayleyCLM p)} | (z : ℂ) = 1} = ∅ := by
        ext z
        simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
        intro hz
        exact h1 (hz ▸ z.2)
      rw [hEq, measure_empty]
  filter_upwards [hne] with z hz
  exact (outerSpectralMeasure_resolvent_symbol p hz).symm

/-- **The resolvent identity.**  `∫ (λ + i)⁻¹ dμ_ξ = ⟪ξ, (A + i)⁻¹ ξ⟫` for the closed outer
Hamiltonian. -/
theorem outerSpectralMeasure_integral_resolvent_res (ξ : hbosonicFock (L2dSpace 4)) :
    ∫ t, ((t : ℂ) + Complex.I)⁻¹ ∂(outerSpectralMeasure p ξ)
      = inner ℂ ξ (((((outerSelfAdjoint p).res (-1)) ξ : (outerSelfAdjoint p).domain) :
          hbosonicFock (L2dSpace 4))) := by
  rw [outerSpectralMeasure_integral_resolvent p ξ]
  exact congrArg (fun y => inner ℂ ξ y)
    (cfcHom_resSymbol (T := outerSelfAdjoint p) (y := ξ))

end BookProof.Phi4
