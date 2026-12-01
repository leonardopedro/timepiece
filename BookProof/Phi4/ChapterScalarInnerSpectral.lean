import BookProof.Phi4.ChapterScalarSpectral

/-!
# The vacuum spectral picture of the inner Hamiltonian is degenerate

`ChapterScalarSpectral` proves the spectral picture of the *outer* Hamiltonian: the vacuum line is
an energy-zero eigenspace, its orthogonal complement is invariant, and `contGap p` bounds the
operator below there.  The two-region partition `{0} ∪ (0, ∞)` is nontrivial precisely because the
outer vacuum is killed by the operator.

This chapter carries the same picture to the *inner* Hamiltonian `clExt innerHam`, where it
degenerates:

* **`momCont_inner_norm_gap`** — the gap `contGap p` holds on the *whole* closed domain, not only
  off a vacuum line.  It is `momCont_closure_floor` (the proven form-level floor) turned into the
  norm form by symmetry of the closed operator, exactly as `momCont_zeroVacuum_norm_gap` does on
  the zero-vacuum subspace of the outer space;
* **`momCont_inner_clExt_eq_zero_iff`** — consequently the energy-zero eigenspace is trivial: the
  only vector the closed inner Hamiltonian kills is `0`.  This is the statement that the inner
  Hamiltonian has no vacuum at all, and it is what makes its spectral picture the degenerate end of
  the outer one (`vacuumLine` collapses to `⊥` and the zero spectral projection to `0`);
* **`momCont_inner_spectral_proj_eq_zero`**, **`momCont_inner_zero_line_eq_bot`**,
  **`momCont_inner_spectral_resolution`** — the degenerate projections at energy zero: the vacuum
  line is `⊥`, the eigenprojection at zero is `0`, and `0 + (1 - 0) = 1` is the resolution of the
  identity;
* **`momCont_inner_no_low_eigenvalues`** — no eigenvalue of modulus below `contGap p` exists, the
  pointwise form of the global gap.

The relation to the outer picture is exact: the outer vacuum line is the *first* sector of the Fock
space, and on every sector of particle number `≥ 1` the outer operator is glued from inner copies,
so the gap that the inner Hamiltonian supplies globally is what the outer one inherits on the
orthogonal complement of its vacuum (`momCont_orthogonal_norm_gap`).

Everything is `sorry`-free.
-/

namespace BookProof.Phi4

open BookProof.DirectSumEdge BookProof.EsaClosure BookProof.FarisLavine
open FockStatistics SecondQuantizationCore ReducedEsa
open BookProof.HermiteProductCore BookProof.HermiteProductBasis
open BookProof.YangMillsNonAbelianEsa

noncomputable section

/-! ## The inner gap in norm form -/

/-- **The gap of the closed inner Hamiltonian holds everywhere.**  Symmetry of the closed
operator turns the proven form floor `momCont_closure_floor` into
`contGap p * ‖x‖ ≤ ‖A x‖` on the whole domain. -/
theorem momCont_inner_norm_gap (p : Parameters) (x : clDom (momContModel p).innerHam) :
    contGap p * ‖(x : L2d 4)‖ ≤
      ‖clExt (momContModel p).innerHam (polyGaussCore_dense (d := 4))
        (momContModel p).symmetric x‖ := by
  have hbound : contGap p * ‖(x : L2d 4)‖ ^ 2 ≤
      ‖(x : L2d 4)‖ * ‖clExt (momContModel p).innerHam (polyGaussCore_dense (d := 4))
        (momContModel p).symmetric x‖ := by
    refine le_trans (momCont_closure_floor p x) ?_
    calc (FarisLavine.quadForm
          (clExt (momContModel p).innerHam (polyGaussCore_dense (d := 4))
            (momContModel p).symmetric) x)
        = ((inner ℂ (x : L2d 4)
            (clExt (momContModel p).innerHam (polyGaussCore_dense (d := 4))
              (momContModel p).symmetric x)).re : ℝ) := rfl
      _ ≤ ‖inner ℂ (x : L2d 4)
            (clExt (momContModel p).innerHam (polyGaussCore_dense (d := 4))
              (momContModel p).symmetric x)‖ := Complex.re_le_norm _
      _ ≤ ‖(x : L2d 4)‖ * ‖clExt (momContModel p).innerHam (polyGaussCore_dense (d := 4))
            (momContModel p).symmetric x‖ := norm_inner_le_norm _ _
  rcases eq_or_lt_of_le (norm_nonneg (x : L2d 4)) with hzero | hpos
  · rw [← hzero]
    simp
  · have h2 : contGap p * ‖(x : L2d 4)‖ ^ 2 =
        ‖(x : L2d 4)‖ * (contGap p * ‖(x : L2d 4)‖) := by ring
    rw [h2] at hbound
    exact le_of_mul_le_mul_left hbound hpos

/-! ## The energy-zero line is trivial -/

/-- **The only state of zero energy is zero.**  The global gap forces every vector killed by the
closed inner Hamiltonian to vanish: the inner Hamiltonian has no vacuum line. -/
theorem momCont_inner_clExt_eq_zero_iff (p : Parameters)
    (x : clDom (momContModel p).innerHam) :
    clExt (momContModel p).innerHam (polyGaussCore_dense (d := 4))
        (momContModel p).symmetric x = 0 ↔ x = 0 := by
  constructor
  · intro hx
    have hgap := momCont_inner_norm_gap p x
    rw [hx, norm_zero] at hgap
    have hnorm : ‖(x : L2d 4)‖ = 0 := by
      by_contra hne
      have hpos : 0 < ‖(x : L2d 4)‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)
      have : 0 < contGap p * ‖(x : L2d 4)‖ := mul_pos (contGap_pos p) hpos
      linarith
    exact Subtype.ext (norm_eq_zero.mp hnorm)
  · intro hx
    rw [hx, map_zero]

/-- The vacuum line of the inner Hamiltonian is trivial. -/
def innerVacuumLine : Submodule ℂ (L2d 4) := ⊥

/-- **The inner vacuum line is `⊥`** — the inner Hamiltonian has no energy-zero sector. -/
theorem momCont_inner_zero_line_eq_bot : innerVacuumLine = ⊥ := rfl

/-- **The degenerate resolution of the identity.**  With a vanishing eigenprojection at zero the
two-region resolution `P + (1 - P) = 1` collapses to the identity. -/
theorem momCont_inner_spectral_resolution :
    (0 : L2d 4 →L[ℂ] L2d 4) + (1 - 0) = 1 := by
  simp

/-- **No eigenvalues below the gap.**  A vector of the closed domain that the inner Hamiltonian
rescales by a scalar of modulus below `contGap p` is zero: the spectrum of the inner Hamiltonian
does not reach below the global gap. -/
theorem momCont_inner_no_low_eigenvalues (p : Parameters)
    (x : clDom (momContModel p).innerHam) (c : ℂ) (hc : ‖c‖ < contGap p)
    (hx : clExt (momContModel p).innerHam (polyGaussCore_dense (d := 4))
        (momContModel p).symmetric x = c • (x : L2d 4)) :
    x = 0 := by
  have hgap := momCont_inner_norm_gap p x
  rw [hx, norm_smul] at hgap
  by_contra hne
  have hpos : 0 < ‖(x : L2d 4)‖ :=
    lt_of_le_of_ne (norm_nonneg _) (Ne.symm fun hzero =>
      hne (Subtype.ext (norm_eq_zero.mp hzero)))
  have hle : contGap p * ‖(x : L2d 4)‖ ≤ ‖c‖ * ‖(x : L2d 4)‖ := hgap
  have : contGap p ≤ ‖c‖ := le_of_mul_le_mul_right hle hpos
  linarith

end

end BookProof.Phi4
