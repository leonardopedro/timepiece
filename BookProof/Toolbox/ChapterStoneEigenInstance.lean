import BookProof.Toolbox.ChapterStoneEigenCore
import BookProof.Toolbox.ChapterStoneTwoParamFlow
import BookProof.ChapterHyperbolicQuadraticEsa

/-!
# A concrete instance: two oscillator Hamiltonians generate commuting groups

`BookProof/Toolbox/ChapterStoneEigenCore.lean` proves that a pair of self-adjoint operators with a
total family of shared eigenvectors generates commuting Stone groups, with no hypothesis left as an
input — but that module is a schema: it says nothing about a named operator.  This module
supplies the instance the schema was written for.

The operators are the anisotropic harmonic oscillators of
`BookProof/ChapterHyperbolicQuadraticEsa.lean`: for a real weight vector `c : Fin d → ℝ`,

`H_c = ∑ᵢ cᵢ (−∂ᵢ² + xᵢ²/4)`

is symmetric and essentially self-adjoint on the polynomial–Gauss core `polyGaussCore` (dense in
`L2d d`), so it has a unique self-adjoint extension `A_c` (`quadOp_essentiallySelfAdjoint`,
`exists_stone_flow_of_esa`).  On the product Hermite family `hermiteMvLp a` the core acts diagonally
with the real eigenvalue `quadSymbol c a` (`quadOp_hermiteMvLp`), and any self-adjoint extension
keeps the eigenvector with the same eigenvalue (`isSelfAdjointExtension_eigenvector`).  The Hermite
family is a Hilbert basis (`hermiteMvBasis`), so its span is dense.

Two different weight vectors `c`, `c'` therefore give **two different** unbounded operators whose
common core carries a total family of shared eigenvectors.  `EigenPairData.stoneU_mul_comm` then
yields, unconditionally,

`e^{-itA_c} e^{-isA_{c'}} = e^{-isA_{c'}} e^{-itA_c}`.

No invariance hypothesis, no commutation-on-the-core hypothesis, and no spectral theorem enter: the
eigenbasis supplies all three.  What is *not* claimed is uniqueness of the extensions — essential
self-adjointness gives it, but nothing below needs it.
-/

open scoped InnerProductSpace

namespace BookProof.ChapterStoneResolvent

namespace UnboundedSelfAdjoint

open BookProof.EsaClosure BookProof.StoneBridge
open BookProof.HyperbolicQuadratic
open BookProof.HermiteProductCore
open BookProof.HermiteProductBasis

variable {d : ℕ}

/-- **Every anisotropic oscillator has a self-adjoint realization with a total eigenbasis.**  The
extension exists by essential self-adjointness of `H_c` on the poly-Gauss core; the eigenvectors are
the product Hermite family, whose span is dense. -/
theorem exists_eigenPairData_quadOp (c : Fin d → ℝ) :
    ∃ T : UnboundedSelfAdjoint (L2d d),
      IsSelfAdjointExtension (quadOp c) T.op ∧
        Nonempty (EigenPairData T T) := by
  obtain ⟨T, -, hext, -⟩ :=
    exists_stone_flow_of_esa (quadOp c) polyGaussCore_dense
      (quadOp_symmetric c) (quadOp_essentiallySelfAdjoint c)
  have heig : ∀ x ∈ Set.range (hermiteMvBasis (d := d)),
      ∃ lam : ℝ, T.IsEigenvector x lam := by
    rintro x ⟨a, rfl⟩
    rw [hermiteMvBasis_apply]
    obtain ⟨hmem, heq⟩ := BookProof.StoneEigenflow.isSelfAdjointExtension_eigenvector hext
      ⟨hermiteMvLp a, hermiteMvLp_mem_core a⟩
      (quadOp_hermiteMvLp c a (hermiteMvLp_mem_core a))
    exact ⟨quadSymbol c a, hmem, heq⟩
  refine ⟨T, hext, ⟨⟨Set.range (hermiteMvBasis (d := d)), heig, heig, ?_⟩⟩⟩
  rw [Submodule.dense_iff_topologicalClosure_eq_top]
  exact (hermiteMvBasis (d := d)).dense_span

/-- **Two oscillator realizations with a shared Hermite eigenbasis.**  The pair-level form of the
instance: the same family spans both operators' eigenvectors, which is what both the commutation and
the Schrödinger statements below consume. -/
theorem exists_eigenPairData_quadOp_pair (c c' : Fin d → ℝ) :
    ∃ A B : UnboundedSelfAdjoint (L2d d),
      IsSelfAdjointExtension (quadOp c) A.op ∧
        IsSelfAdjointExtension (quadOp c') B.op ∧ Nonempty (EigenPairData A B) := by
  obtain ⟨A, -, hAext, -⟩ :=
    exists_stone_flow_of_esa (quadOp c) polyGaussCore_dense
      (quadOp_symmetric c) (quadOp_essentiallySelfAdjoint c)
  obtain ⟨B, -, hBext, -⟩ :=
    exists_stone_flow_of_esa (quadOp c') polyGaussCore_dense
      (quadOp_symmetric c') (quadOp_essentiallySelfAdjoint c')
  have heigA : ∀ x ∈ Set.range (hermiteMvBasis (d := d)),
      ∃ lam : ℝ, A.IsEigenvector x lam := by
    rintro x ⟨a, rfl⟩
    rw [hermiteMvBasis_apply]
    obtain ⟨hmem, heq⟩ := BookProof.StoneEigenflow.isSelfAdjointExtension_eigenvector hAext
      ⟨hermiteMvLp a, hermiteMvLp_mem_core a⟩
      (quadOp_hermiteMvLp c a (hermiteMvLp_mem_core a))
    exact ⟨quadSymbol c a, hmem, heq⟩
  have heigB : ∀ x ∈ Set.range (hermiteMvBasis (d := d)),
      ∃ mu : ℝ, B.IsEigenvector x mu := by
    rintro x ⟨a, rfl⟩
    rw [hermiteMvBasis_apply]
    obtain ⟨hmem, heq⟩ := BookProof.StoneEigenflow.isSelfAdjointExtension_eigenvector hBext
      ⟨hermiteMvLp a, hermiteMvLp_mem_core a⟩
      (quadOp_hermiteMvLp c' a (hermiteMvLp_mem_core a))
    exact ⟨quadSymbol c' a, hmem, heq⟩
  have hdense : Dense ((Submodule.span ℂ (Set.range (hermiteMvBasis (d := d))) :
      Submodule ℂ (L2d d)) : Set (L2d d)) := by
    rw [Submodule.dense_iff_topologicalClosure_eq_top]
    exact (hermiteMvBasis (d := d)).dense_span
  exact ⟨A, B, hAext, hBext,
    ⟨⟨Set.range (hermiteMvBasis (d := d)), heigA, heigB, hdense⟩⟩⟩

/-- **Two distinct oscillator Hamiltonians generate commuting Stone groups.**  This is the concrete
instance of `EigenPairData.stoneU_mul_comm`: the common Hermite eigenbasis supplies the core, its
invariance under both resolvents and both groups, and the commutation of the two operators on it. -/
theorem exists_stone_group_comm_quadOp (c c' : Fin d → ℝ) :
    ∃ A B : UnboundedSelfAdjoint (L2d d),
      IsSelfAdjointExtension (quadOp c) A.op ∧
        IsSelfAdjointExtension (quadOp c') B.op ∧
          ∀ t s : ℝ, A.stoneU t * B.stoneU s = B.stoneU s * A.stoneU t := by
  obtain ⟨A, B, hAext, hBext, ⟨D⟩⟩ := exists_eigenPairData_quadOp_pair c c'
  exact ⟨A, B, hAext, hBext, EigenPairData.stoneU_mul_comm D⟩

/-- **The joint flow of the two oscillator realizations.**  Packaging `twoParamFlow` with the
instance above: the product of the two groups is a two-parameter group of unitaries, jointly
strongly continuous, with identity at the origin. -/
theorem exists_twoParamFlow_quadOp (c c' : Fin d → ℝ) :
    ∃ A B : UnboundedSelfAdjoint (L2d d),
      IsSelfAdjointExtension (quadOp c) A.op ∧
        IsSelfAdjointExtension (quadOp c') B.op ∧
          twoParamFlow A B 0 0 = 1 ∧
            (∀ t t' s s' : ℝ, twoParamFlow A B (t + t') (s + s')
              = twoParamFlow A B t s * twoParamFlow A B t' s') ∧
              (∀ x : L2d d, Continuous fun p : ℝ × ℝ => twoParamFlow A B p.1 p.2 x) := by
  obtain ⟨A, B, hAext, hBext, hcomm⟩ := exists_stone_group_comm_quadOp c c'
  exact ⟨A, B, hAext, hBext, twoParamFlow_zero A B,
    fun t t' s s' => twoParamFlow_add hcomm t t' s s', fun x => continuous_twoParamFlow A B x⟩

/-- **The joint flow solves both Schrödinger equations on the core.**  The instance-level form of
`hasDerivAt_twoParamFlow_t`/`_s`: for `x` in the Hermite core, `twoParamFlow A B` differentiates to
`-i A U` in the first parameter and `-i A e^{-itA} B U` in the second, the two domain memberships
coming from the record's invariance fields. -/
theorem exists_twoParamFlow_quadOp_schrodinger (c c' : Fin d → ℝ) :
    ∃ (A B : UnboundedSelfAdjoint (L2d d)) (D : EigenPairData A B),
      IsSelfAdjointExtension (quadOp c) A.op ∧
        IsSelfAdjointExtension (quadOp c') B.op ∧
          (∀ (t s : ℝ) (x : L2d d) (hx : x ∈ D.toGeneratorPairCore.core),
            HasDerivAt (fun t' : ℝ => twoParamFlow A B t' s x)
              ((-Complex.I) • A.op ⟨A.stoneU t (B.stoneU s x),
                A.stoneU_mem_domain t ⟨B.stoneU s x,
                  D.toGeneratorPairCore.le_left
                    (D.toGeneratorPairCore.group_right_mem s x hx)⟩⟩) t) ∧
          (∀ (t s : ℝ) (x : L2d d) (hx : x ∈ D.toGeneratorPairCore.core),
            HasDerivAt (fun s' : ℝ => twoParamFlow A B t s' x)
              ((-Complex.I) • A.stoneU t (B.op ⟨B.stoneU s x,
                B.stoneU_mem_domain s ⟨x,
                  D.toGeneratorPairCore.le_right hx⟩⟩)) s) := by
  obtain ⟨A, B, hAext, hBext, ⟨D⟩⟩ := exists_eigenPairData_quadOp_pair c c'
  refine ⟨A, B, D, hAext, hBext, ?_, ?_⟩
  · intro t s x hx
    exact hasDerivAt_twoParamFlow_t A B t s
      (D.toGeneratorPairCore.le_left (D.toGeneratorPairCore.group_right_mem s x hx))
  · intro t s x hx
    exact hasDerivAt_twoParamFlow_s A B t s (D.toGeneratorPairCore.le_right hx)

end UnboundedSelfAdjoint

end BookProof.ChapterStoneResolvent
