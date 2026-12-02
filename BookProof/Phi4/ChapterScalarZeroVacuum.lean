import BookProof.Phi4.ChapterScalarMomentumGap

/-!
# The closed zero-vacuum subspace of the continuous-momentum outer Fock space

`Model.vacuum_ground` places the outer vacuum in `clDom outerHam` at energy zero, so no positive
lower bound can hold on the whole closed domain.  This chapter names the object a gap can hold on:
the closed subspace of outer Fock vectors whose degree-zero component vanishes, together with the
gap `contGap p` there.

* `fockEval` is evaluation at one tensor degree, as a bounded linear map (bounded by its norm);
* `zeroVacuumSubspace d` is its kernel at degree `0`, and `isClosed_zeroVacuumSubspace` shows it
  is closed in the Fock Hilbert space;
* `momCont_outer_gap_zeroVacuum` is the gap on the core domain (a specialization of
  `momCont_outer_gap`);
* **`momCont_zeroVacuum_closure_gap`** is the gap on the closed domain.

The closure step is a graph-closure argument.  The set of pairs `(u, v)` with
`m * (‖u‖² − ‖u 0‖²) ≤ Re ⟪u, v⟫` is closed, contains the operator graph by
`momCont_outer_gap_sub`, and hence contains every point of the closed graph
(`clGraph_subset_of_isClosed`).  On the zero-vacuum subspace `‖u 0‖ = 0`, so the bound is the gap.

Invariance, uniqueness and the norm form of the gap follow from the same structure:

* the degree-zero block of the nested Hamiltonian is the zero operator
  (`Model.outer_zero_sector`), so the closed graph lies over the subspace:
  **`zeroVacuumSubspace_clExt_mem`** is invariance of `zeroVacuumSubspace` under `clExt outerHam`;
* `sectorZero_smul_vacuum` closes the degree-zero occupation sector: every vector of the outer
tensor degree `0` is a multiple of the vacuum component (the completion of `ℂ` is spanned by the
image of `1`, which is dense and spans a closed line);
* `vacuumClm` / `clExt_vacuumClm` put the vacuum in the closed domain, where the closed operator
annihilates it;
* **`momCont_vacuum_unique_ground`**: every zero-energy state of the closed outer Hamiltonian is a
scalar multiple of `vacuumClm` — the zero-vacuum part of such a state is killed by the gap on the
invariant subspace;
* **`momCont_zeroVacuum_norm_gap`**: symmetry turns the form bound into the bounded-below statement
`contGap p * ‖x‖ ≤ ‖clExt outerHam x‖` on the subspace.

Finally the subspace is complemented by the vacuum line, which is what makes the gap a statement
about the whole operator rather than one subspace:

* `vacuumLine` is the span of `Model.vacuum 4`, and `fockEval_zero_vacuum_ne_zero` shows the
  vacuum's degree-zero component is nonzero (otherwise the closed gap would force
  `contGap p ≤ 0` at unit norm);
* **`vacuumLine_isCompl_zeroVacuumSubspace`**: `F = vacuumLine ⊔ zeroVacuumSubspace` and the two
  factors meet only at zero — an internal direct sum, decomposed explicitly in
  `sup_vacuumLine_zeroVacuumSubspace`;
* `vacuumLine_clExt_mem` — that line is invariant too (the operator annihilates it);
* **`momCont_clExt_eq_zero_iff`**: the kernel of the closed outer Hamiltonian is exactly the
  vacuum line, the multiplicity-one statement;
* **`momCont_gap_modulo_vacuumLine`**: every vector of the closed domain splits as a zero-vacuum
  part plus a vacuum multiple, and the gap bounds that part by `‖clExt outerHam x‖`.

## Boundary

The gap is a form/numerical-range statement on `zeroVacuumSubspace ∩ clDom outerHam`, and the norm
form is its graph-gap reading.  With the kernel identified (`momCont_clExt_eq_zero_iff`), the
bounded-below statement is a gap modulo that one-dimensional kernel.  Two things this boundary
used to leave open have since been closed elsewhere, and the boundary is restated rather than
left pointing at them.  The decomposition **is** orthogonal: `ChapterScalarSpectral` proves
`orthogonal_vacuumLine_eq_zeroVacuumSubspace` (`(vacuumLine)ᗮ = zeroVacuumSubspace 4`) and
upgrades the internal direct sum to an orthogonal one (`orthogonal_isCompl_vacuumLine`).  And the
spectral side is built: `ChapterScalarSpectralMeasure` constructs a *scalar* Borel spectral
measure of the energy coordinate (`outerSpectralMeasure`, with
`∫ f dμ_ξ = ⟪ξ, (f ∘ energy)(V) ξ⟫` for continuous symbols of the Stone flow), and
`ChapterSpectralPvm` polarizes those scalar measures into a projection-valued measure in the
cyclic case.  What is still not claimed is narrower: no eigenvalue statement for
`clExt outerHam` beyond the kernel (`momCont_clExt_eq_zero_iff`), no countability of a spectrum,
and no Borel functional calculus of the *unbounded* operator.  The parity transport of
`ChapterScalarParityL2` fixes the vacuum's parity but is not needed for uniqueness: once the
subspace is invariant, the gap — not parity — selects the ground line.
-/

namespace BookProof.Phi4

open BookProof.DirectSumEdge BookProof.EsaClosure BookProof.FarisLavine
open FockStatistics SecondQuantizationCore ReducedEsa
open BookProof.HermiteProductCore BookProof.HermiteProductBasis
open BookProof.YangMillsNonAbelianEsa

noncomputable section

/-- Evaluation of an outer Fock vector at tensor degree `i`, as a bounded linear map. -/
def fockEval (d i : ℕ) : hbosonicFock (L2dSpace d) →L[ℂ]
    sector (cbosonicProj (L2dSpace d) i) :=
  LinearMap.mkContinuous
    { toFun := fun x => ((x : ∀ n, sector (cbosonicProj (L2dSpace d) n)) i)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1 fun x => by
      simpa using lp.norm_apply_le_norm (p := (2 : ENNReal)) (by norm_num) x i

/-- The **closed zero-vacuum subspace** of the outer Fock space: the vectors whose outer
degree-zero component vanishes. -/
def zeroVacuumSubspace (d : ℕ) : Submodule ℂ (hbosonicFock (L2dSpace d)) :=
  (fockEval d 0).ker

theorem mem_zeroVacuumSubspace {d : ℕ} {x : hbosonicFock (L2dSpace d)} :
    x ∈ zeroVacuumSubspace d ↔
      ((x : ∀ n, sector (cbosonicProj (L2dSpace d) n)) 0) = 0 :=
  LinearMap.mem_ker

theorem isClosed_zeroVacuumSubspace (d : ℕ) :
    IsClosed (zeroVacuumSubspace d : Set (hbosonicFock (L2dSpace d))) := by
  exact ContinuousLinearMap.isClosed_ker (fockEval d 0)

/-- The zero-vacuum subspace is proper if the degree-zero evaluation is nonzero somewhere. -/
theorem zeroVacuumSubspace_ne_top_of_exists (d : ℕ)
    (h : ∃ x, fockEval d 0 x ≠ 0) :
    zeroVacuumSubspace d ≠ ⊤ := by
  rintro ht
  rcases h with ⟨x, hx⟩
  apply hx
  have hxmem : x ∈ zeroVacuumSubspace d := by
    rw [ht]
    trivial
  exact mem_zeroVacuumSubspace.mp hxmem

/-- **The gap on the zero-vacuum core.**  The form-level outer gate, restricted to the core
domain of the zero-vacuum subspace. -/
theorem momCont_outer_gap_zeroVacuum (p : Parameters)
    (x : hbosonicFockDom (L2dSpace 4) polyGaussCore)
    (hx : (x : hbosonicFock (L2dSpace 4)) ∈ zeroVacuumSubspace 4) :
    contGap p * ‖(x : hbosonicFock (L2dSpace 4))‖ ^ 2 ≤
      quadForm (momContModel p).outerHam x :=
  momCont_outer_gap p x (mem_zeroVacuumSubspace.mp hx)

/-- **The gap on the closed zero-vacuum subspace.**  On the intersection of the closed domain of
the nested Hamiltonian with the closed zero-vacuum subspace, `contGap p` is a lower bound for the
quadratic form of the closed extension. -/
theorem momCont_zeroVacuum_closure_gap (p : Parameters)
    (x : clDom (momContModel p).outerHam)
    (hx : (x : hbosonicFock (L2dSpace 4)) ∈ zeroVacuumSubspace 4) :
    contGap p * ‖(x : hbosonicFock (L2dSpace 4))‖ ^ 2 ≤
      quadForm (clExt (momContModel p).outerHam (Model.outerCore_dense 4)
        (momContModel p).outer_symmetric) x := by
  let S : Set (hbosonicFock (L2dSpace 4) × hbosonicFock (L2dSpace 4)) :=
    {q | contGap p * ‖q.1‖ ^ 2 - contGap p * ‖(fockEval 4 0) q.1‖ ^ 2 ≤
      (inner ℂ q.1 q.2).re}
  have hcont : Continuous fun q : hbosonicFock (L2dSpace 4) × hbosonicFock (L2dSpace 4) =>
      contGap p * ‖q.1‖ ^ 2 - contGap p * ‖(fockEval 4 0) q.1‖ ^ 2 :=
    (continuous_const.mul (continuous_fst.norm.pow 2)).sub
      (continuous_const.mul (((fockEval 4 0).continuous.comp continuous_fst).norm.pow 2))
  have hclosed : IsClosed S :=
    isClosed_le hcont
      (Complex.continuous_re.comp (continuous_fst.inner continuous_snd))
  have hsub : ∀ v : hbosonicFockDom (L2dSpace 4) polyGaussCore,
      ((v : hbosonicFock (L2dSpace 4)), (momContModel p).outerHam v) ∈ S := by
    intro v
    have hv := momCont_outer_gap_sub p v
    simpa [S, quadForm, mul_sub] using hv
  have hmem : (((x : hbosonicFock (L2dSpace 4))),
      clFun (momContModel p).outerHam x) ∈ S :=
    clGraph_subset_of_isClosed hclosed hsub (clFun_spec (momContModel p).outerHam x)
  simp only [S, Set.mem_setOf_eq] at hmem
  have hx0 : (fockEval 4 0) (x : hbosonicFock (L2dSpace 4)) = 0 :=
    mem_zeroVacuumSubspace.mp hx
  simp only [hx0, norm_zero, pow_two, mul_zero, sub_zero] at hmem
  simpa [quadForm, clExt, pow_two] using hmem

/-! ## Invariance, vacuum uniqueness, and the norm form of the gap -/

/-- The degree-zero block of the nested Hamiltonian is the zero operator, so every point of its
closed graph has vanishing degree-zero second component. -/
private theorem fockEval_zero_clFun (p : Parameters)
    (x : clDom (momContModel p).outerHam) :
    (fockEval 4 0) (clFun (momContModel p).outerHam x) = 0 := by
  have hclosed : IsClosed {q : hbosonicFock (L2dSpace 4) × hbosonicFock (L2dSpace 4) |
      (fockEval 4 0) q.2 = 0} :=
    isClosed_singleton.preimage ((fockEval 4 0).continuous.comp continuous_snd)
  have hsub : ∀ v : hbosonicFockDom (L2dSpace 4) polyGaussCore,
      ((v : hbosonicFock (L2dSpace 4)), (momContModel p).outerHam v) ∈
        {q | (fockEval 4 0) q.2 = 0} :=
    fun v => by simpa [fockEval] using Model.outer_zero_sector (momContModel p) v
  exact clGraph_subset_of_isClosed hclosed hsub (clFun_spec (momContModel p).outerHam x)

/-- **The zero-vacuum subspace is invariant under the closed outer Hamiltonian.**  The degree-zero
component of the closed graph vanishes identically, so the image of any vector of the closed
domain lies in the subspace. -/
theorem zeroVacuumSubspace_clExt_mem (p : Parameters)
    (x : clDom (momContModel p).outerHam)
    (_hx : (x : hbosonicFock (L2dSpace 4)) ∈ zeroVacuumSubspace 4) :
    (clExt (momContModel p).outerHam (Model.outerCore_dense 4)
        (momContModel p).outer_symmetric x : hbosonicFock (L2dSpace 4)) ∈
      zeroVacuumSubspace 4 := by
  rw [mem_zeroVacuumSubspace]
  simpa [clExt] using fockEval_zero_clFun p x

/-- The outer vacuum as an element of the closed domain. -/
def vacuumClm (p : Parameters) : clDom (momContModel p).outerHam :=
  ⟨(Model.vacuum 4 : hbosonicFock (L2dSpace 4)),
    BookProof.EsaClosure.coe_mem_clDom (momContModel p).outerHam (Model.vacuum 4)⟩

/-- The closed outer Hamiltonian annihilates the vacuum. -/
theorem clExt_vacuumClm (p : Parameters) :
    clExt (momContModel p).outerHam (Model.outerCore_dense 4)
        (momContModel p).outer_symmetric (vacuumClm p) = 0 :=
  (clExt_extends (momContModel p).outerHam (Model.outerCore_dense 4)
    (momContModel p).outer_symmetric (Model.vacuum 4)).trans
    (momContModel p).vacuum_energy_zero

/-- The degree-zero ocupation sector is one-dimensional: every vector of the outer tensor degree
`0` is a multiple of the vacuum component.  The completion of `ℂ` is spanned by the image of `1`,
because that image is dense (`sectorEmb` is the completion map) and its span is closed
(a one-dimensional subspace). -/
theorem sectorZero_smul_vacuum (d : ℕ)
    (y : sector (cbosonicProj (L2dSpace d) 0)) :
    ∃ c : ℂ, y = c • ((Model.vacuum d : hbosonicFock (L2dSpace d)) 0) := by
  have hmain : ∃ c : ℂ, (y : fockSector (L2dSpace d) 0) =
      c • sectorEmb (L2dSpace d) 0 ((1 : ℂ) : ((L2dSpace d).pow 0).carrier) := by
    let one : ((L2dSpace d).pow 0).carrier := (1 : ℂ)
    set v : fockSector (L2dSpace d) 0 := sectorEmb (L2dSpace d) 0 one with hv
    have hdense : DenseRange (sectorEmb (L2dSpace d) 0) := by
      rw [sectorEmb, UniformSpace.Completion.coe_toComplₗᵢ]
      exact UniformSpace.Completion.denseRange_coe
    have htop : (⊤ : Submodule ℂ ((L2dSpace d).pow 0).carrier) = Submodule.span ℂ {one} := by
      simp [one]
    have h1 : (Submodule.span ℂ {one}).map ((sectorEmb (L2dSpace d) 0 : _ →ₗ[ℂ] _)) =
        Submodule.span ℂ {v} := by
      rw [Submodule.map_span]
      simp [hv]
    have h2 : Set.range (sectorEmb (L2dSpace d) 0) =
        ((⊤ : Submodule ℂ ((L2dSpace d).pow 0).carrier).map
          ((sectorEmb (L2dSpace d) 0 : _ →ₗ[ℂ] _)) :
            Submodule ℂ (fockSector (L2dSpace d) 0)) := by
      rw [Submodule.map_top]
      rfl
    have hrange : Set.range (sectorEmb (L2dSpace d) 0) =
        (Submodule.span ℂ {v} : Set (fockSector (L2dSpace d) 0)) := by
      rw [h2, htop, h1]
    have hclosed : IsClosed
        ((Submodule.span ℂ {v} : Submodule ℂ (fockSector (L2dSpace d) 0)) :
          Set (fockSector (L2dSpace d) 0)) :=
      Submodule.closed_of_finiteDimensional _
    have huniv : (Submodule.span ℂ {v} : Set (fockSector (L2dSpace d) 0)) = Set.univ := by
      have h := hdense.closure_range
      rwa [hrange, hclosed.closure_eq] at h
    have hy : (y : fockSector (L2dSpace d) 0) ∈ Submodule.span ℂ {v} := by
      have := Set.mem_univ (y : fockSector (L2dSpace d) 0)
      rwa [← huniv] at this
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hy
    exact ⟨c, by simpa [hv] using hc.symm⟩
  obtain ⟨c, hc⟩ := hmain
  refine ⟨c, ?_⟩
  apply Subtype.ext
  exact hc

/-- **Vacuum uniqueness.**  Every zero-energy state of the closed outer Hamiltonian is a scalar
multiple of the outer vacuum.  The zero-vacuum part of a zero-energy state is killed by the gap on
the invariant subspace `zeroVacuumSubspace`, and the degree-zero sector is the vacuum line
(`sectorZero_smul_vacuum`). -/
theorem momCont_vacuum_unique_ground (p : Parameters)
    (x : clDom (momContModel p).outerHam)
    (hx : clExt (momContModel p).outerHam (Model.outerCore_dense 4)
        (momContModel p).outer_symmetric x = 0) :
    ∃ c : ℂ, x = c • vacuumClm p := by
  obtain ⟨c, hc⟩ := sectorZero_smul_vacuum 4 ((x : hbosonicFock (L2dSpace 4)) 0)
  refine ⟨c, ?_⟩
  let y : clDom (momContModel p).outerHam := x - c • vacuumClm p
  have hyZ : (y : hbosonicFock (L2dSpace 4)) ∈ zeroVacuumSubspace 4 := by
    rw [mem_zeroVacuumSubspace]
    change ((x : hbosonicFock (L2dSpace 4)) -
      c • (vacuumClm p : hbosonicFock (L2dSpace 4))) 0 = 0
    rw [show (vacuumClm p : hbosonicFock (L2dSpace 4)) =
      (Model.vacuum 4 : hbosonicFock (L2dSpace 4)) from rfl]
    simp only [lp.coeFn_sub, Pi.sub_apply, lp.coeFn_smul, Pi.smul_apply]
    rw [hc]
    exact sub_self _
  have hclExt : clExt (momContModel p).outerHam (Model.outerCore_dense 4)
      (momContModel p).outer_symmetric y = 0 := by
    change clExt (momContModel p).outerHam (Model.outerCore_dense 4)
      (momContModel p).outer_symmetric (x - c • vacuumClm p) = 0
    rw [map_sub, map_smul, hx, clExt_vacuumClm, smul_zero, sub_zero]
  have hgap := momCont_zeroVacuum_closure_gap p y hyZ
  have hquad : quadForm (clExt (momContModel p).outerHam (Model.outerCore_dense 4)
      (momContModel p).outer_symmetric) y = 0 := by
    rw [quadForm, hclExt, inner_zero_right, Complex.zero_re]
  rw [hquad] at hgap
  have hnorm : ‖(y : hbosonicFock (L2dSpace 4))‖ = 0 := by
    by_contra hne
    have hpos' : 0 < ‖(y : hbosonicFock (L2dSpace 4))‖ :=
      lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)
    have hstrict : 0 < contGap p * ‖(y : hbosonicFock (L2dSpace 4))‖ ^ 2 :=
      mul_pos (contGap_pos p) (pow_pos hpos' 2)
    linarith
  have hy0 : y = 0 := by
    apply Subtype.ext
    exact norm_eq_zero.mp hnorm
  have hsub : x - c • vacuumClm p = 0 := hy0
  exact sub_eq_zero.mp hsub

/-- **The norm form of the gap.**  Symmetry of the closed operator turns the form bound on the
invariant subspace into the bounded-below statement `contGap p * ‖x‖ ≤ ‖A x‖`. -/
theorem momCont_zeroVacuum_norm_gap (p : Parameters)
    (x : clDom (momContModel p).outerHam)
    (hx : (x : hbosonicFock (L2dSpace 4)) ∈ zeroVacuumSubspace 4) :
    contGap p * ‖(x : hbosonicFock (L2dSpace 4))‖ ≤
      ‖clExt (momContModel p).outerHam (Model.outerCore_dense 4)
        (momContModel p).outer_symmetric x‖ := by
  have hbound : contGap p * ‖(x : hbosonicFock (L2dSpace 4))‖ ^ 2 ≤
      ‖(x : hbosonicFock (L2dSpace 4))‖ *
        ‖clExt (momContModel p).outerHam (Model.outerCore_dense 4)
          (momContModel p).outer_symmetric x‖ := by
    refine le_trans (momCont_zeroVacuum_closure_gap p x hx) ?_
    calc (inner ℂ (x : hbosonicFock (L2dSpace 4))
          (clExt (momContModel p).outerHam (Model.outerCore_dense 4)
            (momContModel p).outer_symmetric x)).re
        ≤ ‖inner ℂ (x : hbosonicFock (L2dSpace 4))
            (clExt (momContModel p).outerHam (Model.outerCore_dense 4)
              (momContModel p).outer_symmetric x)‖ := Complex.re_le_norm _
      _ ≤ ‖(x : hbosonicFock (L2dSpace 4))‖ *
            ‖clExt (momContModel p).outerHam (Model.outerCore_dense 4)
              (momContModel p).outer_symmetric x‖ := norm_inner_le_norm _ _
  rcases eq_or_lt_of_le (norm_nonneg (x : hbosonicFock (L2dSpace 4))) with hzero | hpos
  · rw [← hzero]
    simp
  · have h2 : contGap p * ‖(x : hbosonicFock (L2dSpace 4))‖ ^ 2 =
        ‖(x : hbosonicFock (L2dSpace 4))‖ *
          (contGap p * ‖(x : hbosonicFock (L2dSpace 4))‖) := by ring
    rw [h2] at hbound
    exact le_of_mul_le_mul_left hbound hpos

/-! ## The vacuum line complementary to the zero-vacuum subspace -/

/-- The **vacuum line**: the span of the outer vacuum in the Fock space. -/
def vacuumLine : Submodule ℂ (hbosonicFock (L2dSpace 4)) :=
  Submodule.span ℂ {(Model.vacuum 4 : hbosonicFock (L2dSpace 4))}

/-- The vacuum's degree-zero component is nonzero: otherwise the vacuum would lie in the
zero-vacuum subspace, and the closed gap at its unit norm would give `contGap p ≤ 0`. -/
theorem fockEval_zero_vacuum_ne_zero (p : Parameters) :
    (fockEval 4 0) ((Model.vacuum 4 : hbosonicFock (L2dSpace 4))) ≠ 0 := by
  intro h0
  have hmem : (vacuumClm p : hbosonicFock (L2dSpace 4)) ∈ zeroVacuumSubspace 4 := by
    rw [mem_zeroVacuumSubspace]
    simpa [vacuumClm] using h0
  have hgap := momCont_zeroVacuum_closure_gap p (vacuumClm p) hmem
  have hquad : quadForm (clExt (momContModel p).outerHam (Model.outerCore_dense 4)
      (momContModel p).outer_symmetric) (vacuumClm p) = 0 := by
    rw [quadForm, clExt_vacuumClm, inner_zero_right, Complex.zero_re]
  have hnorm : ‖(vacuumClm p : hbosonicFock (L2dSpace 4))‖ = 1 := Model.vacuum_norm 4
  rw [hquad, hnorm, one_pow, mul_one] at hgap
  exact absurd hgap (not_le.mpr (contGap_pos p))

/-- The vacuum line and the zero-vacuum subspace span the whole Fock space: the degree-zero
component of any vector is a multiple of the vacuum's, and subtracting it lands in the subspace. -/
theorem sup_vacuumLine_zeroVacuumSubspace :
    vacuumLine ⊔ zeroVacuumSubspace 4 = ⊤ := by
  refine eq_top_iff.mpr fun x _ => ?_
  obtain ⟨c, hc⟩ := sectorZero_smul_vacuum 4 (x 0)
  refine Submodule.mem_sup.mpr ⟨c • (Model.vacuum 4 : hbosonicFock (L2dSpace 4)),
    ?_, x - c • (Model.vacuum 4 : hbosonicFock (L2dSpace 4)), ?_, add_sub_cancel _ _⟩
  · exact Submodule.smul_mem _ c (Submodule.subset_span (Set.mem_singleton _))
  · rw [mem_zeroVacuumSubspace]
    simp only [lp.coeFn_sub, Pi.sub_apply, lp.coeFn_smul, Pi.smul_apply]
    rw [hc, sub_self]

/-- The vacuum line and the zero-vacuum subspace meet only at zero: a vector of both is a multiple
of the vacuum with vanishing degree-zero component, and the vacuum's is nonzero. -/
theorem disjoint_vacuumLine_zeroVacuumSubspace (p : Parameters) :
    Disjoint vacuumLine (zeroVacuumSubspace 4) := by
  rw [Submodule.disjoint_def]
  intro x hx hxZ
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hx
  have hx0 : x 0 = 0 := mem_zeroVacuumSubspace.mp hxZ
  rw [← hc] at hx0
  have hsmul : c • ((Model.vacuum 4 : hbosonicFock (L2dSpace 4)) 0) = 0 := by
    simpa only [lp.coeFn_smul, Pi.smul_apply] using hx0
  rcases smul_eq_zero.mp hsmul with hc0 | hv0
  · rw [← hc, hc0, zero_smul]
  · exact absurd (by simpa [fockEval] using hv0) (fockEval_zero_vacuum_ne_zero p)

/-- **The Fock space splits as the vacuum line plus the zero-vacuum subspace.**  This is the direct
sum the closed graph argument needs: the vacuum accounts for degree zero, the subspace for the rest,
and the two meet only at zero. -/
theorem vacuumLine_isCompl_zeroVacuumSubspace (p : Parameters) :
    IsCompl vacuumLine (zeroVacuumSubspace 4) :=
  ⟨disjoint_vacuumLine_zeroVacuumSubspace p,
    codisjoint_iff.mpr sup_vacuumLine_zeroVacuumSubspace⟩

/-- **The vacuum line is invariant under the closed outer Hamiltonian** (it is annihilated). -/
theorem vacuumLine_clExt_mem (p : Parameters) (x : clDom (momContModel p).outerHam)
    (hx : (x : hbosonicFock (L2dSpace 4)) ∈ vacuumLine) :
    (clExt (momContModel p).outerHam (Model.outerCore_dense 4)
        (momContModel p).outer_symmetric x : hbosonicFock (L2dSpace 4)) ∈ vacuumLine := by
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hx
  have hx_eq : x = c • vacuumClm p := by
    apply Subtype.ext
    simpa [vacuumLine, vacuumClm] using hc.symm
  rw [hx_eq, map_smul, clExt_vacuumClm, smul_zero]
  exact Submodule.zero_mem _

/-- **The kernel of the closed outer Hamiltonian is exactly the vacuum line.**  Uniqueness gives one
inclusion, and the vacuum is annihilated in the other. -/
theorem momCont_clExt_eq_zero_iff (p : Parameters)
    (x : clDom (momContModel p).outerHam) :
    clExt (momContModel p).outerHam (Model.outerCore_dense 4)
        (momContModel p).outer_symmetric x = 0 ↔
      (x : hbosonicFock (L2dSpace 4)) ∈ vacuumLine := by
  constructor
  · intro hx
    obtain ⟨c, hc⟩ := momCont_vacuum_unique_ground p x hx
    rw [hc]
    simpa [vacuumLine, vacuumClm] using
      Submodule.smul_mem (Submodule.span ℂ
        {(Model.vacuum 4 : hbosonicFock (L2dSpace 4))}) c
        (Submodule.subset_span (Set.mem_singleton _))
  · intro hx
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hx
    have hx_eq : x = c • vacuumClm p := by
      apply Subtype.ext
      simpa [vacuumLine, vacuumClm] using hc.symm
    rw [hx_eq, map_smul, clExt_vacuumClm, smul_zero]

/-- **The gap modulo the vacuum line.**  Every vector of the closed domain splits as a zero-vacuum
part plus a vacuum multiple, and the gap `contGap p` bounds the zero-vacuum part by the norm of the
whole image.  Together with `momCont_clExt_eq_zero_iff` this is the statement that the closed outer
Hamiltonian has a simple kernel at zero and a gap on its complement factor. -/
theorem momCont_gap_modulo_vacuumLine (p : Parameters)
    (x : clDom (momContModel p).outerHam) :
    ∃ (c : ℂ) (z : clDom (momContModel p).outerHam),
      (z : hbosonicFock (L2dSpace 4)) ∈ zeroVacuumSubspace 4 ∧
        x = z + c • vacuumClm p ∧
          contGap p * ‖(z : hbosonicFock (L2dSpace 4))‖ ≤
            ‖clExt (momContModel p).outerHam (Model.outerCore_dense 4)
              (momContModel p).outer_symmetric x‖ := by
  obtain ⟨c, hc⟩ := sectorZero_smul_vacuum 4 ((x : hbosonicFock (L2dSpace 4)) 0)
  let z : clDom (momContModel p).outerHam := x - c • vacuumClm p
  have hzZ : (z : hbosonicFock (L2dSpace 4)) ∈ zeroVacuumSubspace 4 := by
    rw [mem_zeroVacuumSubspace]
    show ((x : hbosonicFock (L2dSpace 4)) -
      c • (vacuumClm p : hbosonicFock (L2dSpace 4))) 0 = 0
    rw [show (vacuumClm p : hbosonicFock (L2dSpace 4)) =
      (Model.vacuum 4 : hbosonicFock (L2dSpace 4)) from rfl]
    simp only [lp.coeFn_sub, Pi.sub_apply, lp.coeFn_smul, Pi.smul_apply]
    rw [hc, sub_self]
  have hclExt : clExt (momContModel p).outerHam (Model.outerCore_dense 4)
      (momContModel p).outer_symmetric z =
        clExt (momContModel p).outerHam (Model.outerCore_dense 4)
          (momContModel p).outer_symmetric x := by
    show clExt (momContModel p).outerHam (Model.outerCore_dense 4)
      (momContModel p).outer_symmetric (x - c • vacuumClm p) = _
    rw [map_sub, map_smul, clExt_vacuumClm, smul_zero, sub_zero]
  refine ⟨c, z, hzZ, ?_, ?_⟩
  · show x = x - c • vacuumClm p + c • vacuumClm p
    abel
  · rw [← hclExt]
    exact momCont_zeroVacuum_norm_gap p z hzZ

end

end BookProof.Phi4
