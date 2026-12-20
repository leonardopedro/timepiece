import BookProof.Qed.ChapterQedBrstScope

/-!
# The abelian QED BRST cohomology quotient

This chapter records a next step on the QED BRST boundary of
[`PLAN_LEAN_SPECIALIST_QED_FLOW.md`](../../PLAN_LEAN_SPECIALIST_QED_FLOW.md).
`ChapterQedBrstScope` proves that the book's abelian BRST charge is nilpotent.
Nilpotency makes the exact subspace `im Ω` lie inside the closed subspace
`ker Ω`, so the physical cohomology `ker Ω / im Ω` is a well-defined quotient of
the abelian book state space.

## What is proved

* `IsQedBrst`, `qedBrstClosed`, `qedBrstExact`, `qedBrstExact_le_closed`,
  `qedBrstCohomology`, `qedBrstClass`, `qedBrstClass_eq_iff`,
  `qedBrstClass_exact` — generic cohomology of a nilpotent linear charge on a
  complex vector space.
* `qedBookOmega`, `qedBookOmega_isBrst`, `qedPhysicalCohomology` — the abelian
  book BRST charge and its physical quotient `ker Ω / im Ω`.
* `qedBookOmega_eq_zero` — in the `D = 0` instance `abelianGaugeAlgebra` the
  abelian book charge is zero, so every state is closed and the quotient is the
  whole state space.
* `abelianGaugeAlgebraDeriv` — the abelian `N = 1` gauge algebra with a nonzero
  spacetime derivative in direction `0`; `qedBookOmegaDeriv_ne_zero` shows this
  charge is nonzero, and `qedBookOmegaDeriv_isBrst` shows it is nilpotent.

## Honest boundary

The quotient is constructed as a linear quotient of the closed space by the
exact subspace.  No inner product or positivity (Kugo–Ojima) is proved on the
quotient, and the interacting charged-matter BRST quotient is not built here.
No photon mass gap is claimed.
-/

namespace BookProof.QedBrstQuotient

open BookProof.BookBrstYangMills BookProof.QedBrstScope

noncomputable section

/-! ## 1. Generic cohomology of a nilpotent charge -/

section Generic

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- **Nilpotency** of a linear BRST charge: `Q ∘ₗ Q = 0`. -/
def IsQedBrst (Q : V →ₗ[ℂ] V) : Prop := Q ∘ₗ Q = 0

/-- The **closed space** `ker Q` of a charge. -/
def qedBrstClosed (Q : V →ₗ[ℂ] V) : Submodule ℂ V := LinearMap.ker Q

/-- The **exact space** `im Q` of a charge. -/
def qedBrstExact (Q : V →ₗ[ℂ] V) : Submodule ℂ V := LinearMap.range Q

/-- **Nilpotency puts the exact space inside the closed space**: every exact vector
is closed. -/
theorem qedBrstExact_le_closed {Q : V →ₗ[ℂ] V} (hQ : IsQedBrst Q) :
    qedBrstExact Q ≤ qedBrstClosed Q := by
  rintro _ ⟨z, rfl⟩
  rw [qedBrstClosed, LinearMap.mem_ker]
  have h := congrFun (congrArg DFunLike.coe hQ) z
  simpa [LinearMap.comp_apply, qedBrstExact] using h

/-- The **physical BRST cohomology** `ker Q / im Q` of a nilpotent charge. -/
abbrev qedBrstCohomology (Q : V →ₗ[ℂ] V) (_hQ : IsQedBrst Q) : Type _ :=
  (LinearMap.ker Q) ⧸ (LinearMap.range Q).comap (LinearMap.ker Q).subtype

/-- The cohomology class of a closed vector. -/
def qedBrstClass (Q : V →ₗ[ℂ] V) (hQ : IsQedBrst Q) (x : V)
    (hx : x ∈ LinearMap.ker Q) : qedBrstCohomology Q hQ :=
  Submodule.Quotient.mk ⟨x, hx⟩

/-- **Equality of cohomology classes**: two closed states represent the same class
exactly when they differ by an exact state. -/
theorem qedBrstClass_eq_iff {Q : V →ₗ[ℂ] V} (hQ : IsQedBrst Q) {x y : V}
    (hx : x ∈ LinearMap.ker Q) (hy : y ∈ LinearMap.ker Q) :
    qedBrstClass Q hQ x hx = qedBrstClass Q hQ y hy ↔
      x - y ∈ LinearMap.range Q := by
  rw [qedBrstClass, qedBrstClass, Submodule.Quotient.eq]
  constructor
  · intro h
    simpa [Submodule.mem_comap] using h
  · intro h
    simpa [Submodule.mem_comap] using h

/-- **Exact states are trivial in cohomology**: the class of `Q z` is zero. -/
theorem qedBrstClass_exact {Q : V →ₗ[ℂ] V} (hQ : IsQedBrst Q) (z : V) :
    qedBrstClass Q hQ (Q z)
        (LinearMap.mem_ker.mpr (by
          have h := congrFun (congrArg DFunLike.coe hQ) z
          simpa [LinearMap.comp_apply] using h)) = 0 := by
  rw [qedBrstClass, Submodule.Quotient.mk_eq_zero]
  exact ⟨z, rfl⟩

end Generic

/-! ## 2. The abelian book BRST charge and its quotient -/

/-- The abelian (`f = 0`, `D = 0`) book BRST charge on `BookState 1`. -/
def qedBookOmega : BookState 1 →ₗ[ℂ] BookState 1 :=
  bookOmega abelianGaugeAlgebra

/-- **The abelian book BRST charge is nilpotent.** -/
theorem qedBookOmega_isBrst : IsQedBrst qedBookOmega := by
  show qedBookOmega ∘ₗ qedBookOmega = 0
  have h : qedBookOmega * qedBookOmega = 0 := qed_bookOmega_nilpotent
  simpa [Module.End.mul_eq_comp] using h

/-- The abelian QED physical BRST cohomology `ker Ω / im Ω`. -/
abbrev qedPhysicalCohomology : Type _ :=
  qedBrstCohomology qedBookOmega qedBookOmega_isBrst

/-- In the `D = 0` abelian instance the book BRST charge vanishes. -/
theorem qedBookOmega_eq_zero : qedBookOmega = 0 := by
  simp [qedBookOmega, BookBrstYangMills.bookOmega, BookBrstYangMills.dChi,
    abelianGaugeAlgebra]
  abel

/-! ## 3. A nonzero-derivative abelian charge -/

/-- The abelian `N = 1` gauge algebra with a nonzero spacetime derivative in
direction `0`.  With `f = 0` the derivation property of `D` is automatic, so this
is a second abelian instance in which the book charge is genuinely nonzero. -/
def abelianGaugeAlgebraDeriv : GaugeAlgebra 1 where
  f := fun _ _ _ => 0
  antisymm := fun _ _ _ => by simp
  cyclic := fun _ _ _ => by simp
  jacobi := fun _ _ _ _ => by simp
  D := fun μ _ _ => if μ = 0 then 1 else 0
  leibniz := fun _ _ _ _ => by simp

/-- The book BRST charge for the nonzero-derivative abelian algebra. -/
def qedBookOmegaDeriv : BookState 1 →ₗ[ℂ] BookState 1 :=
  bookOmega abelianGaugeAlgebraDeriv

/-- **The nonzero-derivative abelian book charge is nilpotent.** -/
theorem qedBookOmegaDeriv_isBrst : IsQedBrst qedBookOmegaDeriv := by
  show qedBookOmegaDeriv ∘ₗ qedBookOmegaDeriv = 0
  have h : qedBookOmegaDeriv * qedBookOmegaDeriv = 0 :=
    bookOmega_nilpotent abelianGaugeAlgebraDeriv
  simpa [Module.End.mul_eq_comp] using h

/-- The one-ghost creation operator does not kill the ghost vacuum. -/
theorem ghostCreN_one_ne_zero :
    (ghostCreN (N := 1) 0) (1 : GhostSpace 1) ≠ 0 := by
  intro h
  have hc := (ghostN_car (N := 1)).betachi 0 0
  have hev := congrArg (fun T : Module.End ℂ (GhostSpace 1) =>
    T (1 : GhostSpace 1)) hc
  have hβ : ghostAnnN (N := 1) 0 (1 : GhostSpace 1) = 0 := by
    simp [ghostAnnN, CliffordAlgebra.contractLeft_one]
  simp only [Module.End.mul_eq_comp, LinearMap.add_apply, LinearMap.comp_apply,
    h, map_zero, hβ] at hev
  rw [if_pos trivial] at hev
  have h01 : (0 : GhostSpace 1) = 1 := by simpa using hev
  exact one_ne_zero h01.symm

/-- **The nonzero-derivative abelian book charge is not zero**: it maps
`X_(0,0) ⊗ 1` to `-i · 1 ⊗ ε`. -/
theorem qedBookOmegaDeriv_ne_zero : qedBookOmegaDeriv ≠ 0 := by
  intro h
  have hx := congrArg (fun T : Module.End ℂ (BookState 1) =>
    T ((MvPolynomial.X (0, 0) : FieldPoly 1) ⊗ₜ[ℂ] (1 : GhostSpace 1))) h
  simp [qedBookOmegaDeriv, BookBrstYangMills.bookOmega,
    BookBrstYangMills.dChi, abelianGaugeAlgebraDeriv, BookBrstYangMills.chiOp,
    BookBrstYangMills.ghostOpN, BookBrstYangMills.bosOpN, BookBrstYangMills.mom,
    BookBrstYangMills.momPoly, MvPolynomial.pderiv_X] at hx
  exact ghostCreN_one_ne_zero hx

/-- The physical BRST cohomology quotient of the nonzero-derivative charge. -/
abbrev qedPhysicalCohomologyDeriv : Type _ :=
  qedBrstCohomology qedBookOmegaDeriv qedBookOmegaDeriv_isBrst

end

end BookProof.QedBrstQuotient
