import BookProof.Toolbox.ChapterStoneResolventCommute
import BookProof.Toolbox.ChapterStoneEigenflow

/-!
# Eigenvector cores: the resolvent-invariance hypothesis is free

`BookProof.ChapterStoneResolventCommute` reduces the commutation of two Stone groups to
`ResolventsCommute A B`, and reduces that to three inputs on a common core: `commutesOnCore`,
and invariance of the core under both resolvents (`hresL`, `hresR`).  The invariance is *not*
implied by commutation on a dense core — a resolvent of a general self-adjoint operator does
not return a dense core to itself — so it has been carried as an explicit hypothesis.  For a
pair of bounded operators it is free (`BoundedPair`), and this chapter supplies the unbounded
case that is also free: **a core spanned by shared eigenvectors**.

Two facts make the invariance automatic on such a core, and neither uses the spectral theorem:

* `resCLM_apply_eigenvector` — on an eigenvector `T ψ = λψ` the resolvent is the scalar
  `(λ − il)⁻¹`, because `ψ` is the resolvent applied to `(λ − il)ψ`, and the resolvent is
  injective;
* `stoneU_apply_eigenvector` — a Stone flow multiplies the eigenvector by the phase
  `e^{−iλt}`, which is `BookProof.StoneEigenflow.stoneFlow_apply_eigenvector` applied to
  `T.stoneU` (`isStoneFlow_stoneU`).

Both are linear in the vector, so they extend from the eigenvectors to their span
(`span_mem_of_generators`, `op_mem_span`).  Since an eigenvector of `T` lies in `T.domain`, the
span is contained in both domains, and `EigenPairData` records only the total family of shared
eigenvectors and its density.  `EigenPairData.toGeneratorPairCore` is the record, and
`EigenPairData.resolventsCommute` is `resolventsCommute_of_commutesOnCore` with `hresL`/`hresR`
discharged.

Commutation on the core is free for the same reason: both composites send a generator to the
product of its two eigenvalues, and scalars commute, so the identity extends to the span by
linearity (`commute_on_span`, `EigenPairData.commutesOnCore`).  With that, the whole chain is
unconditional on a shared-eigenbasis core: `EigenPairData.resolventsCommute` and
`EigenPairData.stoneU_mul_comm` take no hypothesis beyond the record's data.

What remains is the instance: a Hilbert space carrying a total family of shared eigenvectors
for a named pair.  No concrete `UnboundedSelfAdjoint` record exists in the corpus to supply it —
every construction here is an `∃`-statement from essential-self-adjointness data — so this
chapter is a schema awaiting an operator with a total eigenbasis, not a theorem about a named
Hamiltonian.  Nothing else is left as an input.
-/

open scoped InnerProductSpace

namespace BookProof.ChapterStoneResolvent

namespace UnboundedSelfAdjoint

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-! ## Eigenvectors -/

/-- **`x` is an eigenvector of `T` with real eigenvalue `lam`.**  The domain membership is part
of the statement so that the eigenvalue equation is stated for a proof the consumer need not
name. -/
def IsEigenvector (T : UnboundedSelfAdjoint H) (x : H) (lam : ℝ) : Prop :=
  ∃ hx : x ∈ T.domain, T.op ⟨x, hx⟩ = (lam : ℂ) • x

omit [CompleteSpace H] in
/-- The operator sends an eigenvector to a multiple of itself, for *any* proof of domain
membership.  `T.op` acts on the subtype, so its value does not depend on which proof of
membership was used. -/
theorem op_congr (T : UnboundedSelfAdjoint H) {x : H} (h1 h2 : x ∈ T.domain) :
    T.op ⟨x, h1⟩ = T.op ⟨x, h2⟩ :=
  congrArg T.op (Subtype.ext rfl)

omit [CompleteSpace H] in
theorem IsEigenvector.mem {T : UnboundedSelfAdjoint H} {x : H} {lam : ℝ}
    (h : T.IsEigenvector x lam) : x ∈ T.domain := h.1

omit [CompleteSpace H] in
theorem IsEigenvector.op_eq {T : UnboundedSelfAdjoint H} {x : H} {lam : ℝ}
    (h : T.IsEigenvector x lam) (hd : x ∈ T.domain) :
    T.op ⟨x, hd⟩ = (lam : ℂ) • x := by
  obtain ⟨hx, heq⟩ := h
  rw [T.op_congr hd hx, heq]

/-- **The resolvent of an eigenvector is a scalar multiple of it.**  `ψ` is the resolvent
applied to `(λ − il)ψ`, and `res l` is injective where it is defined (`res_shift` inverts it),
so the two agree. -/
theorem resCLM_apply_eigenvector (T : UnboundedSelfAdjoint H) {l : ℝ} (hl : l ≠ 0) {x : H}
    (hx : x ∈ T.domain) {lam : ℝ} (hev : T.op ⟨x, hx⟩ = (lam : ℂ) • x) :
    T.resCLM l x = (((lam : ℂ) - (l : ℂ) * Complex.I)⁻¹) • x := by
  set c : ℂ := (lam : ℂ) - (l : ℂ) * Complex.I with hc
  have hcne : c ≠ 0 := by
    intro h
    have him : c.im = 0 := by rw [h]; simp
    have hne : c.im = -l := by simp [hc]
    rw [hne] at him
    exact hl (by linarith)
  have hy : c⁻¹ • x ∈ T.domain := T.domain.smul_mem _ hx
  have hshift : T.shift l (⟨c⁻¹ • x, hy⟩ : T.domain) = x := by
    have hsub : (⟨c⁻¹ • x, hy⟩ : T.domain) = c⁻¹ • ⟨x, hx⟩ := Subtype.ext rfl
    rw [hsub, map_smul, shift_apply, hev]
    have hc' : c = (lam : ℂ) - (l : ℂ) * Complex.I := hc
    rw [← sub_smul, ← hc', smul_smul, inv_mul_cancel₀ hcne, one_smul]
  have hres : T.res l x = ⟨c⁻¹ • x, hy⟩ := by
    have := T.res_shift hl ⟨c⁻¹ • x, hy⟩
    rwa [hshift] at this
  rw [resCLM_apply, hres]

/-- **A Stone flow multiplies an eigenvector by the corresponding phase.**  This is
`stoneFlow_apply_eigenvector` applied to the flow `T.stoneU`. -/
theorem stoneU_apply_eigenvector (T : UnboundedSelfAdjoint H) {x : H} (hx : x ∈ T.domain)
    {lam : ℝ} (hev : T.op ⟨x, hx⟩ = (lam : ℂ) • x) (t : ℝ) :
    T.stoneU t x = Complex.exp (-(Complex.I * lam * t)) • x :=
  BookProof.StoneEigenflow.stoneFlow_apply_eigenvector (BookProof.StoneBridge.isStoneFlow_stoneU T)
    hx hev t

/-! ## Extending a generator-wise statement to the span -/

omit [CompleteSpace H] in
/-- The span of a set of eigenvectors is contained in the domain. -/
theorem span_le_domain (T : UnboundedSelfAdjoint H) {gen : Set H}
    (hgen : ∀ x ∈ gen, ∃ lam : ℝ, T.IsEigenvector x lam) :
    Submodule.span ℂ gen ≤ T.domain :=
  Submodule.span_le.mpr fun x hx => (hgen x hx).choose_spec.mem

omit [CompleteSpace H] in
/-- **An operator maps the span of its eigenvectors into that span.**  The induction carries
the domain membership as an argument, so the addition case can use linearity at the two
summands, whose memberships come from `span ≤ domain`. -/
theorem op_mem_span (T : UnboundedSelfAdjoint H) {gen : Set H}
    (hgen : ∀ x ∈ gen, ∃ lam : ℝ, T.IsEigenvector x lam) {x : H}
    (hx : x ∈ Submodule.span ℂ gen) (hd : x ∈ T.domain) :
    T.op ⟨x, hd⟩ ∈ Submodule.span ℂ gen := by
  have hdom : Submodule.span ℂ gen ≤ T.domain := T.span_le_domain hgen
  refine Submodule.span_induction
    (p := fun y _ => ∀ hd : y ∈ T.domain, T.op ⟨y, hd⟩ ∈ Submodule.span ℂ gen)
    ?_ ?_ ?_ ?_ hx hd
  · intro y hy hd
    obtain ⟨lam, hev⟩ := hgen y hy
    rw [hev.op_eq hd]
    exact Submodule.smul_mem _ _ (Submodule.subset_span hy)
  · intro hd
    have h0 : (⟨(0 : H), hd⟩ : T.domain) = 0 := Subtype.ext rfl
    rw [h0, map_zero]
    exact Submodule.zero_mem _
  · intro y z hy hz ihy ihz hd
    have hdy : y ∈ T.domain := hdom hy
    have hdz : z ∈ T.domain := hdom hz
    have hsum : (⟨y + z, hd⟩ : T.domain) = ⟨y, hdy⟩ + ⟨z, hdz⟩ := Subtype.ext rfl
    rw [hsum, map_add]
    exact Submodule.add_mem _ (ihy hdy) (ihz hdz)
  · intro a y hy ihy hd
    have hdy : y ∈ T.domain := hdom hy
    have hsmul : (⟨a • y, hd⟩ : T.domain) = a • ⟨y, hdy⟩ := Subtype.ext rfl
    rw [hsmul, map_smul]
    exact Submodule.smul_mem _ a (ihy hdy)

omit [CompleteSpace H] in
/-- A continuous linear map that returns the generating vectors to their span returns the
whole span to it. -/
theorem span_mem_of_generators (L : H →L[ℂ] H) {gen : Set H}
    (hgen : ∀ x ∈ gen, L x ∈ Submodule.span ℂ gen) {x : H}
    (hx : x ∈ Submodule.span ℂ gen) : L x ∈ Submodule.span ℂ gen := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
  · intro y hy
    exact hgen y hy
  · simp
  · intro y z hy hz ihy ihz
    rw [map_add]
    exact Submodule.add_mem _ ihy ihz
  · intro a y hy ihy
    rw [map_smul]
    exact Submodule.smul_mem _ a ihy

/-- **The resolvent of an eigenvector stays in the span of the eigenvectors.** -/
theorem resCLM_mem_span (T : UnboundedSelfAdjoint H) {gen : Set H}
    (hgen : ∀ x ∈ gen, ∃ lam : ℝ, T.IsEigenvector x lam) (l : ℝ) :
    ∀ x ∈ gen, T.resCLM l x ∈ Submodule.span ℂ gen := by
  intro x hx
  by_cases hl : l = 0
  · subst hl
    rw [resCLM_zero]
    exact Submodule.zero_mem _
  · obtain ⟨lam, hev⟩ := hgen x hx
    rw [T.resCLM_apply_eigenvector hl hev.mem (hev.op_eq hev.mem)]
    exact Submodule.smul_mem _ _ (Submodule.subset_span hx)

/-- **The Stone group of an eigenvector stays in the span of the eigenvectors.** -/
theorem stoneU_mem_span (T : UnboundedSelfAdjoint H) {gen : Set H}
    (hgen : ∀ x ∈ gen, ∃ lam : ℝ, T.IsEigenvector x lam) (t : ℝ) :
    ∀ x ∈ gen, T.stoneU t x ∈ Submodule.span ℂ gen := by
  intro x hx
  obtain ⟨lam, hev⟩ := hgen x hx
  rw [T.stoneU_apply_eigenvector hev.mem (hev.op_eq hev.mem) t]
  exact Submodule.smul_mem _ _ (Submodule.subset_span hx)

omit [CompleteSpace H] in
/-- **Two operators diagonal on the same generators commute on their span.**  Both composites
send a generator to the product of its two eigenvalues, and scalars commute; the identity
extends to the span by linearity.  All four membership proofs are arguments rather than
fixed, so the statement applies at whichever proofs the consumer holds (`op_congr`). -/
theorem commute_on_span {A B : UnboundedSelfAdjoint H} {gen : Set H}
    (hA : ∀ x ∈ gen, ∃ lam : ℝ, A.IsEigenvector x lam)
    (hB : ∀ x ∈ gen, ∃ mu : ℝ, B.IsEigenvector x mu) :
    ∀ (x : H) (_ : x ∈ Submodule.span ℂ gen)
      (hxL : x ∈ A.domain) (hxR : x ∈ B.domain)
      (hBL : B.op ⟨x, hxR⟩ ∈ A.domain) (hAL : A.op ⟨x, hxL⟩ ∈ B.domain),
      A.op ⟨B.op ⟨x, hxR⟩, hBL⟩ = B.op ⟨A.op ⟨x, hxL⟩, hAL⟩ := by
  intro x hx hxL hxR hBL hAL
  have hleA : Submodule.span ℂ gen ≤ A.domain := A.span_le_domain hA
  have hleB : Submodule.span ℂ gen ≤ B.domain := B.span_le_domain hB
  -- The two composites as linear maps on the span.
  let fA : Submodule.span ℂ gen →ₗ[ℂ] A.domain := Submodule.inclusion hleA
  let fB : Submodule.span ℂ gen →ₗ[ℂ] B.domain := Submodule.inclusion hleB
  let gB : Submodule.span ℂ gen →ₗ[ℂ] Submodule.span ℂ gen :=
    (B.op.comp fB).codRestrict _ fun y => B.op_mem_span hB y.2 (hleB y.2)
  let gA : Submodule.span ℂ gen →ₗ[ℂ] Submodule.span ℂ gen :=
    (A.op.comp fA).codRestrict _ fun y => A.op_mem_span hA y.2 (hleA y.2)
  let L1 : Submodule.span ℂ gen →ₗ[ℂ] H := (A.op.comp fA).comp gB
  let L2 : Submodule.span ℂ gen →ₗ[ℂ] H := (B.op.comp fB).comp gA
  have hgen_agree : ∀ (y : H) (hy : y ∈ gen),
      L1 ⟨y, Submodule.subset_span hy⟩ = L2 ⟨y, Submodule.subset_span hy⟩ := by
    intro y hy
    obtain ⟨mu, hmu⟩ := hB y hy
    obtain ⟨lam, hlam⟩ := hA y hy
    have hyS : y ∈ Submodule.span ℂ gen := Submodule.subset_span hy
    have hyA : y ∈ A.domain := hleA hyS
    have hyB : y ∈ B.domain := hleB hyS
    have h1 : L1 ⟨y, hyS⟩ = ((mu : ℂ) * (lam : ℂ)) • y := by
      have hin : (⟨B.op ⟨y, hyB⟩, hleA (B.op_mem_span hB hyS hyB)⟩ : A.domain)
          = (mu : ℂ) • (⟨y, hyA⟩ : A.domain) := Subtype.ext (hmu.op_eq hyB)
      change A.op ⟨B.op ⟨y, hyB⟩, hleA (B.op_mem_span hB hyS hyB)⟩ =
        ((mu : ℂ) * (lam : ℂ)) • y
      rw [hin, map_smul, hlam.op_eq hyA, smul_smul]
    have h2 : L2 ⟨y, hyS⟩ = ((lam : ℂ) * (mu : ℂ)) • y := by
      have hin : (⟨A.op ⟨y, hyA⟩, hleB (A.op_mem_span hA hyS hyA)⟩ : B.domain)
          = (lam : ℂ) • (⟨y, hyB⟩ : B.domain) := Subtype.ext (hlam.op_eq hyA)
      change B.op ⟨A.op ⟨y, hyA⟩, hleB (A.op_mem_span hA hyS hyA)⟩ =
        ((lam : ℂ) * (mu : ℂ)) • y
      rw [hin, map_smul, hmu.op_eq hyB, smul_smul]
    rw [h1, h2, mul_comm]
  have hagree : ∀ y : Submodule.span ℂ gen, L1 y = L2 y := by
    intro y
    refine Submodule.span_induction
      (p := fun x hx => L1 ⟨x, hx⟩ = L2 ⟨x, hx⟩) ?_ ?_ ?_ ?_ y.2
    · intro y hy
      exact hgen_agree y hy
    · change L1 (0 : Submodule.span ℂ gen) = L2 0
      rw [map_zero, map_zero]
    · intro y z hy hz ihy ihz
      change L1 ⟨y + z, Submodule.add_mem _ hy hz⟩ = L2 ⟨y + z, Submodule.add_mem _ hy hz⟩
      have hsum : (⟨y + z, Submodule.add_mem _ hy hz⟩ : Submodule.span ℂ gen)
          = ⟨y, hy⟩ + ⟨z, hz⟩ := Subtype.ext rfl
      rw [hsum, map_add, map_add, ihy, ihz]
    · intro a y hy ihy
      change L1 ⟨a • y, Submodule.smul_mem _ a hy⟩ = L2 ⟨a • y, Submodule.smul_mem _ a hy⟩
      have hsmul : (⟨a • y, Submodule.smul_mem _ a hy⟩ : Submodule.span ℂ gen)
          = a • ⟨y, hy⟩ := Subtype.ext rfl
      rw [hsmul, map_smul, map_smul, ihy]
  have hcanon : A.op ⟨B.op ⟨x, hleB hx⟩, hleA (B.op_mem_span hB hx (hleB hx))⟩
      = B.op ⟨A.op ⟨x, hleA hx⟩, hleB (A.op_mem_span hA hx (hleA hx))⟩ :=
    hagree ⟨x, hx⟩
  have hsub1 : (⟨B.op ⟨x, hxR⟩, hBL⟩ : A.domain)
      = ⟨B.op ⟨x, hleB hx⟩, hleA (B.op_mem_span hB hx (hleB hx))⟩ :=
    Subtype.ext (B.op_congr hxR (hleB hx))
  have hsub2 : (⟨A.op ⟨x, hxL⟩, hAL⟩ : B.domain)
      = ⟨A.op ⟨x, hleA hx⟩, hleB (A.op_mem_span hA hx (hleA hx))⟩ :=
    Subtype.ext (A.op_congr hxL (hleA hx))
  rw [hsub1, hsub2]
  exact hcanon

/-! ## The record and the invariance hypothesis -/

/-- **A total family of shared eigenvectors of a pair of self-adjoint operators.**  The only
data are the family and its density; every structural statement about the resulting core is
derived from the eigenvalue equations. -/
structure EigenPairData (A B : UnboundedSelfAdjoint H) where
  /-- The shared eigenvectors. -/
  vectors : Set H
  /-- Every vector of the family is an eigenvector of the first operator with real
  eigenvalue. -/
  eig_left : ∀ x ∈ vectors, ∃ lam : ℝ, A.IsEigenvector x lam
  /-- Every vector of the family is an eigenvector of the second operator with real
  eigenvalue. -/
  eig_right : ∀ x ∈ vectors, ∃ mu : ℝ, B.IsEigenvector x mu
  /-- The span of the family is dense. -/
  dense : Dense ((Submodule.span ℂ vectors : Submodule ℂ H) : Set H)

namespace EigenPairData

variable {A B : UnboundedSelfAdjoint H}

/-- **The common core of a shared eigenbasis.**  Density is the datum; the two-domain
inclusions, generation and group invariance are all derived. -/
noncomputable def toGeneratorPairCore (D : EigenPairData A B) : GeneratorPairCore A B where
  core := Submodule.span ℂ D.vectors
  le_left := A.span_le_domain D.eig_left
  le_right := B.span_le_domain D.eig_right
  dense := D.dense
  op_left_mem := fun x => A.op_mem_span D.eig_left x.2 (A.span_le_domain D.eig_left x.2)
  op_right_mem := fun y => B.op_mem_span D.eig_right y.2 (B.span_le_domain D.eig_right y.2)
  group_left_mem := fun t _ hx =>
    span_mem_of_generators (A.stoneU t) (A.stoneU_mem_span D.eig_left t) hx
  group_right_mem := fun t _ hy =>
    span_mem_of_generators (B.stoneU t) (B.stoneU_mem_span D.eig_right t) hy

/-- **The resolvent-invariance hypothesis is free on an eigenbasis core** — for the first
generator. -/
theorem resCLM_mem_core (D : EigenPairData A B) (l : ℝ) (z : D.toGeneratorPairCore.core) :
    A.resCLM l (z : H) ∈ D.toGeneratorPairCore.core :=
  span_mem_of_generators (A.resCLM l) (A.resCLM_mem_span D.eig_left l) z.2

/-- ... and for the second. -/
theorem resCLM_mem_core_right (D : EigenPairData A B) (m : ℝ) (z : D.toGeneratorPairCore.core) :
    B.resCLM m (z : H) ∈ D.toGeneratorPairCore.core :=
  span_mem_of_generators (B.resCLM m) (B.resCLM_mem_span D.eig_right m) z.2

/-- **The pair commutes on an eigenbasis core.**  Both composites act on a generator as the
product of its two eigenvalues, and the identity extends to the span by linearity, so this is
derived rather than assumed. -/
theorem commutesOnCore (D : EigenPairData A B) : D.toGeneratorPairCore.commutesOnCore := by
  intro z
  exact A.commute_on_span D.eig_left D.eig_right z.1 z.2
    (D.toGeneratorPairCore.le_left z.2) (D.toGeneratorPairCore.le_right z.2)
    (D.toGeneratorPairCore.op_right_mem_domain z)
    (D.toGeneratorPairCore.op_left_mem_domain z)

/-- **Resolvent commutation from a shared eigenbasis.**  Both invariance side conditions of
`resolventsCommute_of_commutesOnCore` are discharged (`resCLM_mem_core`), and so is the
commutation on the core (`commutesOnCore`), so nothing is left as an input. -/
theorem resolventsCommute (D : EigenPairData A B) : ResolventsCommute A B :=
  GeneratorPairCore.resolventsCommute_of_commutesOnCore D.toGeneratorPairCore
    (commutesOnCore D) (fun l z => resCLM_mem_core D l z)
    (fun m z => resCLM_mem_core_right D m z)

/-- **Group commutation from a shared eigenbasis**, through the Yosida chain. -/
theorem stoneU_mul_comm (D : EigenPairData A B) (t s : ℝ) :
    A.stoneU t * B.stoneU s = B.stoneU s * A.stoneU t :=
  stoneU_mul_comm_of_resolvents (resolventsCommute D) t s

end EigenPairData

end UnboundedSelfAdjoint

end BookProof.ChapterStoneResolvent
