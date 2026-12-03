import Mathlib
import BookProof.ChapterSpectralMultiplication
import BookProof.InducedSystems.ChapterPvmCyclicUnitary

/-!
# The projection-valued measure of a normal operator

`BookProof.ChapterSpectralMultiplication` proves the multiplication form of the spectral
theorem: a normal bounded operator `T` with a cyclic vector `ξ` is unitarily
multiplication by the coordinate on `L²(σ(T), μ)`, `μ = spectralMeasure T hT ξ`.
`BookProof.InducedSystems.ChapterPvmMeasure` defines `Pvm`, a projection-valued measure as a
family of self-adjoint operators that is multiplicative on intersections, normalized and
countably additive unconditionally.

This chapter joins the two: it builds the projection-valued measure **from the scalar
measures** and proves the properties the `Pvm` structure asks for.

* `mulPvm μ` — the multiplication projection-valued measure on `L²(μ)`, `E ↦ 1_E ·`;
  the whole content is **strong countable additivity** (`mulPvm_hasSum`), proved from
  pairwise orthogonality of the pieces and the square-summability of their norms, not from
  absolute summability (which can fail for orthogonal pieces).
* `pvmMeasure_inner_self` — for any projection-valued measure,
  `⟪u, p E u⟫ = (pvmMeasure P u E).toReal`: the diagonal of the measure is the scalar
  measure of `u`.
* `Pvm.inner_eq_polarization` — the **polarization identity of the scalar measures**:
  `⟪p E x, y⟫ = ¼ ∑_{k<4} (iᵏ)⁻¹ (pvmMeasure P (x + iᵏ • y) E).toReal`.
  This is the sense in which the family of scalar measures determines the
  operator-valued one.
* `pvmTransport` — a linear isometry equivalence carries a projection-valued measure to
  one on the target space.
* `spectralPvm` — the projection-valued measure of a normal operator with a cyclic vector,
  and `spectralPvm_measure` identifying its scalar measure with `spectralMeasure`.

Everything is `sorry`-free and uses only the standard axioms.  The construction needs a
cyclic vector, exactly like the multiplication model it is transported from; the general
case is the standard direct-sum decomposition into cyclic pieces
(`BookProof.InducedSystems.ChapterPvmCyclicDecomposition`).
-/

open MeasureTheory
open scoped InnerProductSpace

namespace BookProof.ChapterSpectralPvm

open BookProof.ChapterPvmMeasure
open BookProof.ChapterMackeyQuasiInvariant
open BookProof.ChapterPvmCyclicUnitary

variable {X : Type*} [MeasurableSpace X]

/-! ## 1. Summability of orthogonal families from square-summability -/

/-- The square of the norm of a finite sum of pairwise orthogonal vectors is the sum of
the squares of the norms. -/
theorem norm_sum_sq_of_pairwise_orthogonal {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (v : ℕ → E) (s : Finset ℕ)
    (horth : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ⟪v i, v j⟫_ℂ = 0) :
    ‖∑ i ∈ s, v i‖ ^ 2 = ∑ i ∈ s, ‖v i‖ ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have horth' : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ⟪v i, v j⟫_ℂ = 0 := by
      intro i hi j hj hij
      exact horth i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij
    have hva : ∀ j ∈ s, ⟪v a, v j⟫_ℂ = 0 := by
      intro j hj
      exact horth a (Finset.mem_insert_self a s) j (Finset.mem_insert_of_mem hj)
        (fun h => ha (h ▸ hj))
    have hinner : ⟪v a, ∑ j ∈ s, v j⟫_ℂ = 0 := by
      rw [inner_sum]
      exact Finset.sum_eq_zero fun j hj => hva j hj
    rw [Finset.sum_insert ha, Finset.sum_insert ha, norm_add_sq (𝕜 := ℂ), hinner]
    simp only [map_zero, ih horth']
    ring

/-- A pairwise orthogonal family whose squared norms are summable is summable: the finite
sums form a Cauchy net because the norm squared of a finite sum is the sum of squares.
No absolute summability is needed (and none holds in general). -/
theorem summable_of_pairwise_orthogonal_norm_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] (v : ℕ → E)
    (horth : ∀ i j, i ≠ j → ⟪v i, v j⟫_ℂ = 0)
    (hsq : Summable fun i => ‖v i‖ ^ 2) : Summable v := by
  classical
  rw [summable_iff_vanishing_norm]
  intro ε hε
  have hε2 : (0 : ℝ) < ε ^ 2 := by positivity
  obtain ⟨s₀, hs₀⟩ := summable_iff_vanishing_norm.mp hsq (ε ^ 2) hε2
  refine ⟨s₀, fun t ht => ?_⟩
  have hnorm := norm_sum_sq_of_pairwise_orthogonal v t
    (fun i _ j _ hij => horth i j hij)
  have hlt : ∑ i ∈ t, ‖v i‖ ^ 2 < ε ^ 2 := by
    have h := hs₀ t ht
    rwa [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun i _ => sq_nonneg _)] at h
  have hsq_lt : ‖∑ i ∈ t, v i‖ ^ 2 < ε ^ 2 := by
    rw [hnorm]; exact hlt
  nlinarith [norm_nonneg (∑ i ∈ t, v i)]

/-! ## 2. The multiplication projection-valued measure -/

/-- Multiplication by the indicator of a measurable set, as a continuous linear map,
extended by zero to all sets. -/
noncomputable def mulProj (μ : Measure X) (E : Set X) : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ := by
  classical
  exact if h : MeasurableSet E then projL μ h else 0

theorem mulProj_apply_of_measurable (μ : Measure X) {E : Set X} (hE : MeasurableSet E)
    (f : Lp ℂ 2 μ) : mulProj μ E f = proj μ hE f := by
  classical
  simp only [mulProj, dif_pos hE, projL_apply]

/-- The squared `L²`-norm of a multiplication projection is the integral of the squared
norm over the set. -/
theorem norm_proj_sq (μ : Measure X) {E : Set X} (hE : MeasurableSet E)
    (u : Lp ℂ 2 μ) :
    ‖proj μ hE u‖ ^ 2 = ∫ x in E, ‖(u : X → ℂ) x‖ ^ 2 ∂μ := by
  calc ‖proj μ hE u‖ ^ 2
      = ∫ x, ‖(proj μ hE u : X → ℂ) x‖ ^ 2 ∂μ := lp2_norm_sq_eq_integral μ _
    _ = ∫ x, ‖E.indicator (u : X → ℂ) x‖ ^ 2 ∂μ := by
        refine integral_congr_ae ?_
        filter_upwards [proj_coeFn μ hE u] with x hx
        rw [hx]
    _ = ∫ x in E, ‖(u : X → ℂ) x‖ ^ 2 ∂μ := by
        rw [← integral_indicator hE]
        exact integral_congr_ae (Filter.Eventually.of_forall fun x => by
          by_cases hx : x ∈ E <;> simp [hx])

/-- **Strong countable additivity** of the multiplication projections: the projections of
mutually disjoint measurable sets add up, in the unconditional sense, to the projection of
their union. -/
theorem mulProj_hasSum (μ : Measure X) {f : ℕ → Set X} (hf : ∀ i, MeasurableSet (f i))
    (hdisj : Pairwise (Function.onFun Disjoint f)) (u : Lp ℂ 2 μ) :
    HasSum (fun i => mulProj μ (f i) u) (mulProj μ (⋃ i, f i) u) := by
  classical
  have hS : MeasurableSet (⋃ i, f i) := MeasurableSet.iUnion hf
  -- the pieces are pairwise orthogonal
  have horth : ∀ i j, i ≠ j → ⟪proj μ (hf i) u, proj μ (hf j) u⟫_ℂ = 0 := by
    intro i j hij
    rw [L2.inner_def]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [proj_coeFn μ (hf i) u, proj_coeFn μ (hf j) u] with x h1 h2
    rw [h1, h2]
    by_cases hx : x ∈ f i
    · have hx' : x ∉ f j := Set.disjoint_left.mp (hdisj hij) hx
      simp [Set.indicator_of_mem hx, Set.indicator_of_notMem hx']
    · simp [Set.indicator_of_notMem hx]
  -- their squared norms are summable
  have hsq : Summable fun i => ‖proj μ (hf i) u‖ ^ 2 := by
    have hint : HasSum (fun i => ∫ x in f i, ‖(u : X → ℂ) x‖ ^ 2 ∂μ)
        (∫ x in ⋃ i, f i, ‖(u : X → ℂ) x‖ ^ 2 ∂μ) :=
      hasSum_integral_iUnion hf hdisj (integrable_norm_sq μ u).integrableOn
    refine hint.summable.congr fun i => ?_
    exact (norm_proj_sq μ (hf i) u).symm
  have hg : Summable fun i => proj μ (hf i) u :=
    summable_of_pairwise_orthogonal_norm_sq _ horth hsq
  -- identify the sum through the scalar measures
  have hinner : ∀ y : Lp ℂ 2 μ,
      ⟪y, ∑' i, proj μ (hf i) u⟫_ℂ = ⟪y, proj μ hS u⟫_ℂ := by
    intro y
    have h1 : HasSum (fun i => ⟪y, proj μ (hf i) u⟫_ℂ)
        ⟪y, ∑' i, proj μ (hf i) u⟫_ℂ :=
      ContinuousLinearMap.hasSum (innerSL ℂ y) hg.hasSum
    have hmem : ∀ i, ⟪y, proj μ (hf i) u⟫_ℂ
        = ∫ x in f i, ⟪(y : X → ℂ) x, (u : X → ℂ) x⟫_ℂ ∂μ := by
      intro i
      rw [L2.inner_def]
      rw [← integral_indicator (hf i)]
      refine integral_congr_ae ?_
      filter_upwards [proj_coeFn μ (hf i) u] with x hx
      rw [hx]
      by_cases hx' : x ∈ f i <;> simp [hx']
    have hlim : ⟪y, proj μ hS u⟫_ℂ
        = ∫ x in ⋃ i, f i, ⟪(y : X → ℂ) x, (u : X → ℂ) x⟫_ℂ ∂μ := by
      rw [L2.inner_def]
      rw [← integral_indicator hS]
      refine integral_congr_ae ?_
      filter_upwards [proj_coeFn μ hS u] with x hx
      rw [hx]
      by_cases hx' : x ∈ ⋃ i, f i <;> simp [hx']
    have h2 : HasSum (fun i => ⟪y, proj μ (hf i) u⟫_ℂ)
        ⟪y, proj μ hS u⟫_ℂ := by
      have hbase : HasSum (fun i => ∫ x in f i, ⟪(y : X → ℂ) x, (u : X → ℂ) x⟫_ℂ ∂μ)
          (∫ x in ⋃ i, f i, ⟪(y : X → ℂ) x, (u : X → ℂ) x⟫_ℂ ∂μ) :=
        hasSum_integral_iUnion hf hdisj (L2.integrable_inner y u).integrableOn
      have hfun : (fun i => ∫ x in f i, ⟪(y : X → ℂ) x, (u : X → ℂ) x⟫_ℂ ∂μ)
          = fun i => ⟪y, proj μ (hf i) u⟫_ℂ := funext fun i => (hmem i).symm
      rw [← hlim, hfun] at hbase
      exact hbase
    exact h1.unique h2
  have htsum : (∑' i, proj μ (hf i) u) = proj μ hS u := by
    refine ext_inner_right ℂ fun y => ?_
    rw [← inner_conj_symm, hinner y, inner_conj_symm]
  have hmain : HasSum (fun i => proj μ (hf i) u) (proj μ hS u) := by
    have := hg.hasSum
    rwa [htsum] at this
  simpa only [mulProj_apply_of_measurable μ (hf _), mulProj_apply_of_measurable μ hS]
    using hmain

/-- **The multiplication projection-valued measure** on `L²(μ)`. -/
noncomputable def mulPvm (μ : Measure X) : Pvm X (Lp ℂ 2 μ) where
  p := mulProj μ
  symm := by
    intro E hE u v
    rw [mulProj_apply_of_measurable μ hE, mulProj_apply_of_measurable μ hE]
    exact proj_symm μ hE u v
  inter := by
    intro E F hE hF u
    rw [mulProj_apply_of_measurable μ hE, mulProj_apply_of_measurable μ hF,
      mulProj_apply_of_measurable μ (hE.inter hF)]
    exact proj_inter μ hE hF u
  univ := by
    intro u
    rw [mulProj_apply_of_measurable μ MeasurableSet.univ]
    exact proj_univ μ u
  hasSum := fun f hf hdisj u => mulProj_hasSum μ hf hdisj u

/-- **The scalar measure of the multiplication PVM is the born measure of the
vector**: `E ↦ ∫_E ‖u‖² dμ`. -/
theorem pvmMeasure_mulPvm (μ : Measure X) (u : Lp ℂ 2 μ) :
    pvmMeasure (mulPvm μ) u
      = μ.withDensity (fun x => ENNReal.ofReal (‖(u : X → ℂ) x‖ ^ 2)) := by
  refine Measure.ext fun E hE => ?_
  rw [pvmMeasure_apply (mulPvm μ) u hE, withDensity_apply _ hE]
  change ENNReal.ofReal (‖(mulProj μ E) u‖ ^ 2)
      = ∫⁻ a in E, ENNReal.ofReal (‖(u : X → ℂ) a‖ ^ 2) ∂μ
  rw [mulProj_apply_of_measurable μ hE u, norm_proj_sq]
  have hint : Integrable (fun x => ‖(u : X → ℂ) x‖ ^ 2) (μ.restrict E) :=
    (integrable_norm_sq μ u).restrict
  exact ofReal_integral_eq_lintegral_ofReal hint
    (Filter.Eventually.of_forall fun x => by positivity)


/-! ## 3. The diagonal of the measure is the scalar measure -/

/-- For a projection-valued measure, the diagonal inner product is the scalar measure of
the vector: the measure `E ↦ ‖p E u‖²` and the quadratic form of the projection agree. -/
theorem pvmMeasure_inner_self {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (P : Pvm X H) (u : H) {E : Set X} (hE : MeasurableSet E) :
    ⟪u, P.p E u⟫_ℂ = ((pvmMeasure P u E).toReal : ℂ) := by
  have hsymm : ⟪P.p E u, u⟫_ℂ = ⟪u, P.p E u⟫_ℂ := P.symm hE u u
  have hidem : P.p E (P.p E u) = P.p E u := P.idem hE u
  -- the diagonal is `‖p E u‖²`
  have hkey : ⟪u, P.p E u⟫_ℂ = ((‖P.p E u‖ ^ 2 : ℝ) : ℂ) := by
    have h1 : ⟪P.p E u, P.p E u⟫_ℂ = ⟪u, P.p E u⟫_ℂ := by
      rw [P.symm hE u (P.p E u), hidem]
    have hnorm : ⟪P.p E u, P.p E u⟫_ℂ = ((‖P.p E u‖ ^ 2 : ℝ) : ℂ) := by
      rw [inner_self_eq_norm_sq_to_K]
      norm_cast
    rw [← h1, hnorm]
  rw [hkey, pvmMeasure_apply P u hE, ENNReal.toReal_ofReal (by positivity)]

/-! ## 4. Polarization of the scalar measures -/

/-- **Polarization identity.**  The off-diagonal entries of a projection-valued measure
are determined by the scalar measures of the four diagonal vectors
`x ± y`, `x ± I • y`:  Mathlib's polarization identity, read through
`pvmMeasure_inner_self`. -/
theorem Pvm.inner_eq_polarization {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (P : Pvm X H) {E : Set X} (hE : MeasurableSet E)
    (x y : H) :
    ⟪P.p E x, y⟫_ℂ
      = (((pvmMeasure P (x + y) E).toReal : ℂ)
          - ((pvmMeasure P (x - y) E).toReal : ℂ)
          - Complex.I * ((pvmMeasure P (x + Complex.I • y) E).toReal : ℂ)
          + Complex.I * ((pvmMeasure P (x - Complex.I • y) E).toReal : ℂ)) / 4 := by
  have hself : ∀ a : H,
      ⟪((P.p E).toLinearMap) a, a⟫_ℂ = ((pvmMeasure P a E).toReal : ℂ) := by
    intro a
    change ⟪(P.p E) a, a⟫_ℂ = ((pvmMeasure P a E).toReal : ℂ)
    rw [P.symm hE a a]
    exact pvmMeasure_inner_self P a hE
  have h := inner_map_polarization' ((P.p E).toLinearMap) x y
  simpa only [hself] using h

/-! ## 5. Transport along an isometry equivalence -/

/-- An isometry equivalence carries a projection-valued measure to the target space. -/
noncomputable def pvmTransport {H K : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (P : Pvm X H) (U : H ≃ₗᵢ[ℂ] K) : Pvm X K where
  p := fun E =>
    (U.toLinearIsometry.toContinuousLinearMap.comp (P.p E)).comp
      U.symm.toLinearIsometry.toContinuousLinearMap
  symm := by
    intro E hE u v
    simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
      LinearIsometryEquiv.coe_toLinearIsometry]
    calc ⟪U ((P.p E) (U.symm u)), v⟫_ℂ
        = ⟪U ((P.p E) (U.symm u)), U (U.symm v)⟫_ℂ := by
          rw [U.apply_symm_apply]
      _ = ⟪(P.p E) (U.symm u), U.symm v⟫_ℂ := by
          rw [LinearIsometryEquiv.inner_map_map]
      _ = ⟪U.symm u, (P.p E) (U.symm v)⟫_ℂ := P.symm hE _ _
      _ = ⟪U (U.symm u), U ((P.p E) (U.symm v))⟫_ℂ := by
          rw [← LinearIsometryEquiv.inner_map_map U (U.symm u) ((P.p E) (U.symm v))]
      _ = ⟪u, U ((P.p E) (U.symm v))⟫_ℂ := by
          rw [U.apply_symm_apply]
  inter := by
    intro E F hE hF u
    simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
      LinearIsometryEquiv.coe_toLinearIsometry, U.symm_apply_apply]
    rw [P.inter hE hF]
  univ := by
    intro u
    simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
      LinearIsometryEquiv.coe_toLinearIsometry, P.univ, U.apply_symm_apply]
  hasSum := by
    intro f hf hdisj u
    have h := ContinuousLinearMap.hasSum
      (U.toLinearIsometry.toContinuousLinearMap) (P.hasSum f hf hdisj (U.symm u))
    simpa only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
      LinearIsometryEquiv.coe_toLinearIsometry, U.symm_apply_apply] using h

@[simp] theorem pvmTransport_apply {H K : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (P : Pvm X H) (U : H ≃ₗᵢ[ℂ] K) (E : Set X) (v : K) :
    (pvmTransport P U).p E v = U (P.p E (U.symm v)) := by
  simp only [pvmTransport, ContinuousLinearMap.comp_apply,
    LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry]

/-- **Transport does not change the scalar measure**, up to the vector it is taken at:
`U` is an isometry, so `‖U (p E (U.symm v))‖ = ‖p E (U.symm v)‖` and the two
`pvmMeasure`s have the same value on every measurable set. -/
theorem pvmMeasure_pvmTransport {H K : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (P : Pvm X H) (U : H ≃ₗᵢ[ℂ] K) (v : K) :
    pvmMeasure (pvmTransport P U) v = pvmMeasure P (U.symm v) := by
  refine Measure.ext fun E hE => ?_
  rw [pvmMeasure_apply (pvmTransport P U) v hE, pvmMeasure_apply P (U.symm v) hE,
    pvmTransport_apply, U.norm_map]

@[simp] theorem pvmMeasure_pvmTransport_apply {H K : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (P : Pvm X H) (U : H ≃ₗᵢ[ℂ] K) (v : K) (E : Set X) :
    pvmMeasure (pvmTransport P U) v E = pvmMeasure P (U.symm v) E := by
  rw [pvmMeasure_pvmTransport]

/-! ## 6. The spectral projection-valued measure of a normal operator -/

section Spectral

open BookProof.ChapterSpectralMultiplication

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (T : H →L[ℂ] H) (hT : IsStarNormal T) (xi : H)

/-- **The projection-valued measure of a normal operator with a cyclic vector**: transport
of the multiplication measure on `L²(μ)` along the spectral unitary. -/
noncomputable def spectralPvm (hcyc : DenseRange (cfcVec T hT xi)) :
    Pvm (spectrum ℂ T) H :=
  pvmTransport (mulPvm (spectralMeasure T hT xi)) (spectralUnitary T hT xi hcyc)

end Spectral

end BookProof.ChapterSpectralPvm
