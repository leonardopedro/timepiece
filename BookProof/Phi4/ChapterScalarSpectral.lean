import BookProof.Phi4.ChapterScalarZeroVacuum

/-!
# The spectral side of the closed outer Hamiltonian

`ChapterScalarZeroVacuum` splits the symmetric outer Fock space into the vacuum line and the
zero-vacuum subspace and proves that the split is *internal*: a direct sum in the linear sense,
with the two factors meeting only at zero.  It explicitly leaves open whether the split is
orthogonal, and constructs no spectral object.  This chapter supplies both.

## The orthogonal complement of the vacuum line

The vacuum lives in tensor degree zero, so pairing any vector with it only reads off its
degree-zero component:

* `vacuum_single` writes the vacuum as the `lp` single vector supported at degree `0`, and
  `inner_vacuum_eq` reads the pairing `⟪vac, x⟫ = ⟪vac 0, x 0⟫` off that form;
* `norm_vacuum_component` records `‖vac 0‖ = 1`;
* **`orthogonal_vacuumLine_eq_zeroVacuumSubspace`**: the orthogonal complement of the vacuum line
  is *exactly* the zero-vacuum subspace.  One inclusion is immediate (a vector with vanishing
  degree-zero component pairs to zero with the vacuum); the other uses that the degree-zero
  occupation sector is one-dimensional (`sectorZero_smul_vacuum`), so a vector orthogonal to the
  vacuum has a degree-zero component orthogonal to itself — hence zero;
* `orthogonal_isCompl_vacuumLine` upgrades the internal direct sum to an orthogonal one.

## The vacuum eigenprojection

`vacuumProj` is the rank-one operator `x ↦ ⟪vac, x⟫ • vac` (the `inner`-linear rank-one
projection of `InnerProductSpace.rankOne`).  It is proved to be the orthogonal projection onto
the vacuum line:

* `vacuumProj_idem`, `vacuumProj_comp_self`, `norm_vacuumProj` — it is idempotent and
  contractive;
* `inner_vacuumProj_left` — it is symmetric, so it is an orthogonal (not merely bounded)
  projection;
* `range_vacuumProj` and `mem_ker_vacuumProj` — its range is the vacuum line and its kernel is
  the zero-vacuum subspace, i.e. `vacuumProj` and `1 - vacuumProj` are the spectral projections
  of the two regions `{0}` and `(0, ∞)`;
* `vacuumProj_add_compl` is the resulting two-term resolution of the identity.

## The operator on the spectral pieces

* **`clExt_vacuumProjClm`** — the operator kills the vacuum component, and
  **`vacuumProj_clExt_eq_zero`** — it lands in the orthogonal complement of the vacuum line:
  `P A = 0 = A P` on the closed domain.  So the eigenprojection at energy zero commutes with the
  operator on its domain.
* **`orthogonal_clExt_mem`** — the orthogonal complement of the vacuum line is invariant under
  the closed operator (symmetry of `clExt` and `A vac = 0`);
* **`momCont_orthogonal_norm_gap`** — `contGap p` bounds the operator below on that invariant
  subspace: `contGap p * ‖x‖ ≤ ‖A x‖`;
* **`momCont_orthogonal_spectral_split`** / **`momCont_orthogonal_spectral_decomposition`** —
  every vector of the closed domain splits orthogonally into a vacuum component (killed by the
  operator) and a zero-vacuum component on which the gap holds, and the gap bounds that component
  by the norm of the *whole* image.

## Boundary

This is the spectral content of the two-region partition `{0} ∪ (0, ∞)`: the eigenspace at zero
(eigenvalue `0`, multiplicity one — `momCont_clExt_eq_zero_iff`) with its orthogonal projection,
its orthogonal invariant complement, and the gap there.  No resolution of the identity of the
*unbounded* operator is constructed: that would be the spectral theorem for unbounded
self-adjoint operators, and the corpus still does not claim it.  The bounded spectral side is no
longer missing, though, and this boundary is restated rather than left pointing at it: the Stone
flow of `Model.outer_flow` gives a *scalar* Borel spectral measure of the energy coordinate in
`ChapterScalarSpectralMeasure` (`outerSpectralMeasure`), and `ChapterSpectralPvm` polarizes those
scalar measures into a projection-valued measure in the cyclic case.
-/

namespace BookProof.Phi4

open BookProof.DirectSumEdge BookProof.EsaClosure BookProof.FarisLavine
open FockStatistics SecondQuantizationCore ReducedEsa
open BookProof.HermiteProductCore BookProof.HermiteProductBasis
open BookProof.YangMillsNonAbelianEsa

noncomputable section

/-! ## The vacuum as an `lp` single vector -/

/-- The outer vacuum is the `lp` single vector supported at tensor degree zero. -/
theorem vacuum_single :
    (Model.vacuum 4 : hbosonicFock (L2dSpace 4)) =
      lp.single (E := fun n => ↥(sector (cbosonicProj (L2dSpace 4) n))) 2 0
        ((Model.vacuum 4 : hbosonicFock (L2dSpace 4)) 0) := rfl

/-- Pairing with the vacuum reads off the degree-zero component. -/
theorem inner_vacuum_eq (x : hbosonicFock (L2dSpace 4)) :
    (inner ℂ (Model.vacuum 4 : hbosonicFock (L2dSpace 4)) x : ℂ) =
      inner ℂ ((Model.vacuum 4 : hbosonicFock (L2dSpace 4)) 0) (x 0) := by
  conv_lhs => rw [vacuum_single]
  rw [lp.inner_single_left]

/-- The degree-zero component of the vacuum has unit norm. -/
theorem norm_vacuum_component :
    ‖((Model.vacuum 4 : hbosonicFock (L2dSpace 4)) 0)‖ = 1 := by
  have h : ‖(Model.vacuum 4 : hbosonicFock (L2dSpace 4))‖ =
      ‖((Model.vacuum 4 : hbosonicFock (L2dSpace 4)) 0)‖ := by
    conv_lhs => rw [vacuum_single]
    rw [lp.norm_single (by norm_num)]
  rw [← h]
  exact Model.vacuum_norm 4

/-- The vacuum is a unit vector. -/
theorem inner_vacuum_vacuum :
    (inner ℂ (Model.vacuum 4 : hbosonicFock (L2dSpace 4))
      (Model.vacuum 4 : hbosonicFock (L2dSpace 4)) : ℂ) = 1 := by
  rw [inner_self_eq_norm_sq_to_K, Model.vacuum_norm]
  norm_num

/-! ## The orthogonal complement of the vacuum line -/

/-- The zero-vacuum subspace is orthogonal to the vacuum line: a vector whose degree-zero
component vanishes pairs to zero with the vacuum. -/
theorem vacuumLine_orthogonal_zeroVacuum :
    zeroVacuumSubspace 4 ≤ (vacuumLine)ᗮ := by
  intro x hx
  rw [Submodule.mem_orthogonal]
  intro u hu
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hu
  have hx0 : (x : hbosonicFock (L2dSpace 4)) 0 = 0 := mem_zeroVacuumSubspace.mp hx
  have hxv : (inner ℂ x (Model.vacuum 4 : hbosonicFock (L2dSpace 4)) : ℂ) = 0 := by
    rw [← inner_conj_symm x (Model.vacuum 4 : hbosonicFock (L2dSpace 4)),
      inner_vacuum_eq, hx0, inner_zero_right, map_zero]
  rw [inner_smul_left, inner_eq_zero_symm.mpr hxv, mul_zero]

/-- A vector orthogonal to the vacuum line has vanishing degree-zero component: its degree-zero
component is a multiple of the vacuum's, and it is orthogonal to it, hence zero. -/
theorem orthogonal_le_zeroVacuumSubspace :
    (vacuumLine)ᗮ ≤ zeroVacuumSubspace 4 := by
  intro x hx
  rw [mem_zeroVacuumSubspace]
  have hmem : (Model.vacuum 4 : hbosonicFock (L2dSpace 4)) ∈ vacuumLine :=
    Submodule.subset_span (Set.mem_singleton _)
  have hzero : (inner ℂ (Model.vacuum 4 : hbosonicFock (L2dSpace 4)) x : ℂ) = 0 :=
    (Submodule.mem_orthogonal vacuumLine x).mp hx _ hmem
  obtain ⟨c, hc⟩ := sectorZero_smul_vacuum 4 (x 0)
  rw [inner_vacuum_eq x, hc, inner_smul_right] at hzero
  have hvv : (inner ℂ ((Model.vacuum 4 : hbosonicFock (L2dSpace 4)) 0)
      ((Model.vacuum 4 : hbosonicFock (L2dSpace 4)) 0) : ℂ) ≠ 0 := by
    intro h0
    have hv0 : ((Model.vacuum 4 : hbosonicFock (L2dSpace 4)) 0) = 0 :=
      inner_self_eq_zero.mp h0
    have h := norm_vacuum_component
    rw [hv0, norm_zero] at h
    exact zero_ne_one h
  rcases mul_eq_zero.mp hzero with hc0 | hc0
  · rw [hc, hc0, zero_smul]
  · exact absurd hc0 hvv

/-- **The orthogonal complement of the vacuum line is the zero-vacuum subspace.**  This is the
orthogonal form of the vacuum split: the internal direct sum of `ChapterScalarZeroVacuum` is a
Hilbert direct sum. -/
theorem orthogonal_vacuumLine_eq_zeroVacuumSubspace :
    (vacuumLine)ᗮ = zeroVacuumSubspace 4 :=
  le_antisymm orthogonal_le_zeroVacuumSubspace vacuumLine_orthogonal_zeroVacuum

/-- The vacuum line and its orthogonal complement are complementary: the decomposition of the
Fock space is orthogonal, not merely internal. -/
theorem orthogonal_isCompl_vacuumLine (p : Parameters) :
    IsCompl vacuumLine ((vacuumLine)ᗮ) := by
  rw [orthogonal_vacuumLine_eq_zeroVacuumSubspace]
  exact vacuumLine_isCompl_zeroVacuumSubspace p

/-! ## The vacuum eigenprojection -/

/-- The orthogonal projection onto the vacuum line, as the rank-one operator
`x ↦ ⟪vac, x⟫ • vac`. -/
noncomputable def vacuumProj :
    hbosonicFock (L2dSpace 4) →L[ℂ] hbosonicFock (L2dSpace 4) :=
  InnerProductSpace.rankOne ℂ (Model.vacuum 4 : hbosonicFock (L2dSpace 4))
    (Model.vacuum 4 : hbosonicFock (L2dSpace 4))

theorem vacuumProj_apply (x : hbosonicFock (L2dSpace 4)) :
    vacuumProj x = (inner ℂ (Model.vacuum 4 : hbosonicFock (L2dSpace 4)) x) •
      (Model.vacuum 4 : hbosonicFock (L2dSpace 4)) := by
  simp [vacuumProj]

theorem vacuumProj_idem (x : hbosonicFock (L2dSpace 4)) :
    vacuumProj (vacuumProj x) = vacuumProj x := by
  rw [vacuumProj_apply, vacuumProj_apply, inner_smul_right, inner_vacuum_vacuum, mul_one]

theorem vacuumProj_comp_self : vacuumProj.comp vacuumProj = vacuumProj := by
  apply ContinuousLinearMap.ext
  intro x
  exact vacuumProj_idem x

theorem vacuumProj_mem (x : hbosonicFock (L2dSpace 4)) : vacuumProj x ∈ vacuumLine := by
  rw [vacuumProj_apply]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))

theorem vacuumProj_eq_self_of_mem {x : hbosonicFock (L2dSpace 4)} (hx : x ∈ vacuumLine) :
    vacuumProj x = x := by
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
  rw [vacuumProj_apply, inner_smul_right, inner_vacuum_vacuum, mul_one]

/-- The vacuum projection is symmetric: it is an orthogonal projection. -/
theorem inner_vacuumProj_left (x y : hbosonicFock (L2dSpace 4)) :
    (inner ℂ (vacuumProj x) y : ℂ) = inner ℂ x (vacuumProj y) := by
  rw [vacuumProj_apply, vacuumProj_apply, inner_smul_left, inner_smul_right,
    inner_conj_symm x (Model.vacuum 4 : hbosonicFock (L2dSpace 4))]
  ring

/-- The vacuum projection is contractive. -/
theorem norm_vacuumProj (x : hbosonicFock (L2dSpace 4)) :
    ‖vacuumProj x‖ ≤ ‖x‖ := by
  have hP : ‖vacuumProj‖ = 1 := by
    rw [vacuumProj, InnerProductSpace.norm_rankOne, Model.vacuum_norm]
    norm_num
  calc ‖vacuumProj x‖ ≤ ‖vacuumProj‖ * ‖x‖ := ContinuousLinearMap.le_opNorm _ _
    _ = ‖x‖ := by rw [hP, one_mul]

theorem range_vacuumProj :
    Set.range vacuumProj = (vacuumLine : Set (hbosonicFock (L2dSpace 4))) := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact vacuumProj_mem y
  · intro hx
    exact ⟨x, vacuumProj_eq_self_of_mem hx⟩

/-- The kernel of the vacuum projection is the orthogonal complement of the vacuum line. -/
theorem mem_ker_vacuumProj (x : hbosonicFock (L2dSpace 4)) :
    vacuumProj x = 0 ↔ x ∈ (vacuumLine)ᗮ := by
  constructor
  · intro hx
    rw [Submodule.mem_orthogonal]
    intro u hu
    rw [← vacuumProj_eq_self_of_mem hu, inner_vacuumProj_left u x, hx, inner_zero_right]
  · intro hx
    rw [vacuumProj_apply,
      (Submodule.mem_orthogonal vacuumLine x).mp hx _
        (Submodule.subset_span (Set.mem_singleton _)),
      zero_smul]

/-- **The two-term resolution of the identity** carried by the vacuum projection. -/
theorem vacuumProj_add_compl (x : hbosonicFock (L2dSpace 4)) :
    vacuumProj x + (x - vacuumProj x) = x := by
  abel

/-! ## The operator on the two spectral pieces -/

/-- The vacuum line lies in the closed domain of the outer Hamiltonian. -/
theorem mem_clDom_of_mem_vacuumLine (p : Parameters) {x : hbosonicFock (L2dSpace 4)}
    (hx : x ∈ vacuumLine) : x ∈ clDom (momContModel p).outerHam := by
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hx
  rw [← hc]
  exact Submodule.smul_mem _ c (by simpa [vacuumClm] using (vacuumClm p).2)

/-- The vacuum component of a vector of the closed domain, as a vector of the closed domain. -/
def vacuumProjClm (p : Parameters) (x : clDom (momContModel p).outerHam) :
    clDom (momContModel p).outerHam :=
  ⟨vacuumProj x, mem_clDom_of_mem_vacuumLine p (vacuumProj_mem x)⟩

/-- **The operator kills the vacuum component**: `A P = 0`. -/
theorem clExt_vacuumProjClm (p : Parameters) (x : clDom (momContModel p).outerHam) :
    clExt (momContModel p).outerHam (Model.outerCore_dense 4)
        (momContModel p).outer_symmetric (vacuumProjClm p x) = 0 :=
  (momCont_clExt_eq_zero_iff p (vacuumProjClm p x)).mpr
    (vacuumProj_mem (x : hbosonicFock (L2dSpace 4)))

/-- **The operator lands in the orthogonal complement of the vacuum line**: `P A = 0`. -/
theorem vacuumProj_clExt_eq_zero (p : Parameters) (x : clDom (momContModel p).outerHam) :
    vacuumProj (clExt (momContModel p).outerHam (Model.outerCore_dense 4)
      (momContModel p).outer_symmetric x) = 0 := by
  have hzero : (inner ℂ (Model.vacuum 4 : hbosonicFock (L2dSpace 4))
      (clExt (momContModel p).outerHam (Model.outerCore_dense 4)
        (momContModel p).outer_symmetric x) : ℂ) = 0 := by
    have hsym := clExt_symmetricOn (momContModel p).outerHam (Model.outerCore_dense 4)
      (momContModel p).outer_symmetric (vacuumClm p) x
    rw [clExt_vacuumClm, inner_zero_left] at hsym
    simpa [vacuumClm] using hsym.symm
  rw [vacuumProj_apply, hzero, zero_smul]

/-- **The orthogonal complement of the vacuum line is invariant** under the closed outer
Hamiltonian: symmetry of `clExt` and `A vac = 0` give `⟪u, A x⟫ = ⟪A u, x⟫ = 0` for every `u` in
the vacuum line. -/
theorem orthogonal_clExt_mem (p : Parameters) (x : clDom (momContModel p).outerHam) :
    (clExt (momContModel p).outerHam (Model.outerCore_dense 4)
        (momContModel p).outer_symmetric x : hbosonicFock (L2dSpace 4)) ∈
      (vacuumLine)ᗮ := by
  rw [Submodule.mem_orthogonal]
  intro u hu
  let u' : clDom (momContModel p).outerHam :=
    ⟨u, mem_clDom_of_mem_vacuumLine p hu⟩
  have hAu : clExt (momContModel p).outerHam (Model.outerCore_dense 4)
      (momContModel p).outer_symmetric u' = 0 :=
    (momCont_clExt_eq_zero_iff p u').mpr hu
  have hsym := clExt_symmetricOn (momContModel p).outerHam (Model.outerCore_dense 4)
    (momContModel p).outer_symmetric u' x
  rw [hAu, inner_zero_left] at hsym
  exact hsym.symm

/-- **The spectral gap on the orthogonal complement of the vacuum line.** -/
theorem momCont_orthogonal_norm_gap (p : Parameters)
    (x : clDom (momContModel p).outerHam)
    (hx : (x : hbosonicFock (L2dSpace 4)) ∈ (vacuumLine)ᗮ) :
    contGap p * ‖(x : hbosonicFock (L2dSpace 4))‖ ≤
      ‖clExt (momContModel p).outerHam (Model.outerCore_dense 4)
        (momContModel p).outer_symmetric x‖ := by
  refine momCont_zeroVacuum_norm_gap p x ?_
  rw [← orthogonal_vacuumLine_eq_zeroVacuumSubspace]
  exact hx

/-- The vacuum projection is the projection onto the kernel: a state of zero energy is fixed by
the vacuum projection. -/
theorem vacuumProj_eq_self_of_clExt_eq_zero (p : Parameters)
    (x : clDom (momContModel p).outerHam)
    (hx : clExt (momContModel p).outerHam (Model.outerCore_dense 4)
        (momContModel p).outer_symmetric x = 0) :
    vacuumProj (x : hbosonicFock (L2dSpace 4)) = x :=
  vacuumProj_eq_self_of_mem ((momCont_clExt_eq_zero_iff p x).mp hx)

/-- **The orthogonal spectral split.**  Every vector of the closed domain splits into its vacuum
component (in the vacuum line, killed by the operator) and a zero-vacuum component in the
orthogonal complement, on which `contGap p` bounds the *whole* image. -/
theorem momCont_orthogonal_spectral_split (p : Parameters)
    (x : clDom (momContModel p).outerHam) :
    ∃ z : clDom (momContModel p).outerHam,
      (z : hbosonicFock (L2dSpace 4)) ∈ (vacuumLine)ᗮ ∧
        x = z + vacuumProjClm p x ∧
          contGap p * ‖(z : hbosonicFock (L2dSpace 4))‖ ≤
            ‖clExt (momContModel p).outerHam (Model.outerCore_dense 4)
              (momContModel p).outer_symmetric x‖ := by
  let z : clDom (momContModel p).outerHam := x - vacuumProjClm p x
  have hz : (z : hbosonicFock (L2dSpace 4)) ∈ (vacuumLine)ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro u hu
    change (inner ℂ u ((x : hbosonicFock (L2dSpace 4)) - vacuumProj x) : ℂ) = 0
    rw [inner_sub_right, ← inner_vacuumProj_left u (x : hbosonicFock (L2dSpace 4)),
      vacuumProj_eq_self_of_mem hu, sub_self]
  refine ⟨z, hz, ?_, ?_⟩
  · have hzdef : z = x - vacuumProjClm p x := rfl
    rw [hzdef]
    abel
  · have hAx : clExt (momContModel p).outerHam (Model.outerCore_dense 4)
        (momContModel p).outer_symmetric z =
          clExt (momContModel p).outerHam (Model.outerCore_dense 4)
            (momContModel p).outer_symmetric x := by
      change clExt (momContModel p).outerHam (Model.outerCore_dense 4)
        (momContModel p).outer_symmetric (x - vacuumProjClm p x) = _
      rw [map_sub, clExt_vacuumProjClm, sub_zero]
    rw [← hAx]
    exact momCont_orthogonal_norm_gap p z hz

/-- **The orthogonal spectral decomposition of the closed outer Hamiltonian.**  The Fock space is
the orthogonal direct sum of the vacuum line and its orthogonal complement; on every vector of the
closed domain the operator vanishes on the vacuum component, the complement component is
orthogonal to it, and the gap `contGap p` bounds that component by the norm of the image. -/
theorem momCont_orthogonal_spectral_decomposition (p : Parameters)
    (x : clDom (momContModel p).outerHam) :
    ∃ (w z : clDom (momContModel p).outerHam),
      (w : hbosonicFock (L2dSpace 4)) ∈ vacuumLine ∧
        (z : hbosonicFock (L2dSpace 4)) ∈ (vacuumLine)ᗮ ∧
          x = w + z ∧
            (inner ℂ (w : hbosonicFock (L2dSpace 4))
              (z : hbosonicFock (L2dSpace 4)) : ℂ) = 0 ∧
              clExt (momContModel p).outerHam (Model.outerCore_dense 4)
                (momContModel p).outer_symmetric w = 0 ∧
                contGap p * ‖(z : hbosonicFock (L2dSpace 4))‖ ≤
                  ‖clExt (momContModel p).outerHam (Model.outerCore_dense 4)
                    (momContModel p).outer_symmetric x‖ := by
  obtain ⟨z, hz, hsplit, hgap⟩ := momCont_orthogonal_spectral_split p x
  refine ⟨vacuumProjClm p x, z, vacuumProj_mem (x : hbosonicFock (L2dSpace 4)), hz, ?_, ?_,
    clExt_vacuumProjClm p x, hgap⟩
  · exact hsplit.trans (add_comm z (vacuumProjClm p x))
  · exact Submodule.inner_right_of_mem_orthogonal
      (vacuumProj_mem (x : hbosonicFock (L2dSpace 4))) hz

end

end BookProof.Phi4
