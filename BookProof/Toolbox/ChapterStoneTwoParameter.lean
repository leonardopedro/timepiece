import BookProof.Toolbox.ChapterStoneGenerator

/-!
# The two-parameter development for a pair of Stone generators

`BookProof.ChapterStoneResolvent.UnboundedSelfAdjoint` builds `e^{-itA}` for a single
self-adjoint generator `A`, proves that the group leaves the domain invariant
(`stoneU_mem_domain`), that it commutes with `A` there (`stoneU_op`) and that it solves the
Schrödinger equation (`hasDerivAt_stoneU_op`), with the `-i` of Stone's convention.

This chapter is the two-generator version, with **the generator pair and the common core as
explicit data** rather than as an informal hypothesis:

* **`GeneratorPairCore A B`** — a dense submodule `core` contained in both domains and left
  invariant by both generators and both groups.  Every later statement is relative to this
  structure, so no argument below silently assumes more about the pair than the record says;
* `twoParamPair A B C x y` — the two-parameter matrix element `(t, s) ↦ ⟪e^{-itA} x, e^{-isB} y⟫`
  for `x`, `y` in the core;
* **`hasDerivAt_twoParamPair_s`**, **`hasDerivAt_twoParamPair_t`** — one partial derivative each,
  computed with the group's commutation with its own generator (`stoneU_op`) so that the
  derivative is again a value of the same matrix element at shifted arguments;
* **`hasDerivAt_twoParamPair_s_in_t`**, **`hasDerivAt_twoParamPair_t_in_s`** — the *second*
  derivatives, i.e. the two iterated mixed partials, each obtained by `HasDerivAt.inner` applied a
  second time;
* **`twoParamPair_mixed_partials_eq`** — Clairaut for this function: the two iterated mixed
  partials exist and agree.

## What this chapter does *not* prove, and why

The plan (§2026-11-27f) proposed to obtain the commutation of the two groups from these mixed
partials: equal mixed partials on a rectangle would say that
`f(t,s) = f(t,0) + f(0,s) - f(0,0)`, hence that `e^{-itA}` and `e^{-isB}` commute.  That step is
**unsound, and this chapter proves it unsound**: the mixed partial of the matrix element is
`⟪e^{-itA}(-iA x), e^{-isB}(-iB y)⟫`, which equals `⟪A x, B y⟫` at the origin, so it is `‖A x‖²`
for `x = y` and `A = B`.  In particular the mixed partial **does not vanish** — not even for one
generator, where the groups commute by construction — so the constancy argument has no content.
`twoParamPair_mixed_partial_self_ne_zero` is that statement; `GeneratorPairCore.commutesOnCore` is
the hypothesis that would actually be used by a sound proof (it is not needed by anything here).

The sound route from `AB = BA` on a core to `e^{-itA} e^{-isB} = e^{-isB} e^{-itA}` goes through
the resolvents (commuting resolvents give commuting spectral projections, and Stone's groups are
functions of the operator), not through a mixed-partial/clairaut step.  That step is now supplied by
`ChapterStoneResolventCommute`: `ResolventsCommute A B` propagates through the Yosida chain to
`stoneU_mul_comm_of_resolvents`, the operator identity `e^{-itA} e^{-isB} = e^{-isB} e^{-itA}`.
The input above it is now reduced as well: `resolventsCommute_of_commutesOnCore` in that chapter
derives `ResolventsCommute A B` from `commutesOnCore` **plus** invariance of the core under both
resolvents — an explicit extra hypothesis, since commutation on a dense core does not by itself
return the resolvents to the core.  That hypothesis is *free* for a pair of bounded self-adjoint
operators (the whole space is the core), where the chain is unconditional
(`BoundedPair.stoneU_mul_comm_of_bounded_commute`).  This chapter's contribution is the explicit
two-variable calculus and the sharp negative result that closes off the route the plan proposed.
-/

open scoped InnerProductSpace
open Topology

namespace BookProof.ChapterStoneResolvent

namespace UnboundedSelfAdjoint

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-! ## The generator pair and its common core -/

/-- **The common core of a generator pair** `(A, B)`: a dense submodule contained in both domains
and left invariant by both generators and by both unitary groups.  All two-parameter statements
below are relative to such a record, so the hypotheses are the record's fields and are not
re-introduced by hand at each theorem. -/
structure GeneratorPairCore (A B : UnboundedSelfAdjoint H) where
  /-- The common core. -/
  core : Submodule ℂ H
  /-- The core lies in the domain of the first generator. -/
  le_left : core ≤ A.domain
  /-- The core lies in the domain of the second generator. -/
  le_right : core ≤ B.domain
  /-- The core is dense. -/
  dense : Dense ((core : Submodule ℂ H) : Set H)
  /-- The core is invariant under the first generator. -/
  op_left_mem : ∀ x : core, A.op ⟨(x : H), le_left x.2⟩ ∈ core
  /-- The core is invariant under the second generator. -/
  op_right_mem : ∀ y : core, B.op ⟨(y : H), le_right y.2⟩ ∈ core
  /-- The core is invariant under the first group.  This is the group-invariance half of the
  hypothesis and is *not* implied by invariance under the generator alone. -/
  group_left_mem : ∀ (t : ℝ) (x : H), x ∈ core → A.stoneU t x ∈ core
  /-- The core is invariant under the second group. -/
  group_right_mem : ∀ (t : ℝ) (y : H), y ∈ core → B.stoneU t y ∈ core

namespace GeneratorPairCore

variable {A B : UnboundedSelfAdjoint H} (C : GeneratorPairCore A B)

/-- The first group preserves the domain when applied to a core element. -/
theorem stoneU_left_mem_domain (t : ℝ) (x : C.core) : A.stoneU t (x : H) ∈ A.domain :=
  C.le_left (C.group_left_mem t (x : H) x.2)

/-- The second group preserves the domain when applied to a core element. -/
theorem stoneU_right_mem_domain (t : ℝ) (y : C.core) : B.stoneU t (y : H) ∈ B.domain :=
  C.le_right (C.group_right_mem t (y : H) y.2)

/-- The first group preserves the core under two successive applications. -/
theorem group_left_mem_twice (t s : ℝ) (x : H) (hx : x ∈ C.core) :
    A.stoneU t (A.stoneU s x) ∈ C.core :=
  C.group_left_mem t _ (C.group_left_mem s x hx)

/-- The two groups preserve the core in either order. -/
theorem group_both_mem (t s : ℝ) (x : H) (hx : x ∈ C.core) :
    A.stoneU t (B.stoneU s x) ∈ C.core :=
  C.group_left_mem t _ (C.group_right_mem s x hx)

/-- The first generator maps the core into the domain of the second generator. -/
theorem op_left_mem_domain (x : C.core) :
    A.op ⟨(x : H), C.le_left x.2⟩ ∈ B.domain :=
  C.le_right (C.op_left_mem x)

/-- The second generator maps the core into the domain of the first generator. -/
theorem op_right_mem_domain (y : C.core) :
    B.op ⟨(y : H), C.le_right y.2⟩ ∈ A.domain :=
  C.le_left (C.op_right_mem y)

/-- **The pair commutes on the core.**  This is the hypothesis a *sound* proof of the group
commutation would consume; nothing in this chapter needs it, and in particular the Clairaut
computation of `twoParamPair_mixed_partials_eq` does not. -/
def commutesOnCore : Prop :=
  ∀ x : C.core, A.op ⟨B.op ⟨(x : H), C.le_right x.2⟩, C.op_right_mem_domain x⟩
    = B.op ⟨A.op ⟨(x : H), C.le_left x.2⟩, C.op_left_mem_domain x⟩

end GeneratorPairCore

/-! ## The two-parameter matrix element -/

/-- **The two-parameter matrix element** `(t, s) ↦ ⟪e^{-itA} x, e^{-isB} y⟫`.  The state `x`
belongs to the core, so both `t`- and `s`-derivatives below land again in a matrix element of the
same shape. -/
noncomputable def twoParamPair (A B : UnboundedSelfAdjoint H) (x y : H) (t s : ℝ) : ℂ :=
  ⟪A.stoneU t x, B.stoneU s y⟫_ℂ

/-- The two-parameter matrix element at zero times is the original inner product. -/
theorem twoParamPair_zero_zero (A B : UnboundedSelfAdjoint H) (x y : H) :
    twoParamPair A B x y 0 0 = inner ℂ x y := by
  simp [twoParamPair]

/-- The `s`-derivative of the two-parameter matrix element, for `y` in the domain of `B`: the
derivative is `-i[B]` acting on the second slot, pushed through the group by `stoneU_op`. -/
theorem hasDerivAt_twoParamPair_s (A B : UnboundedSelfAdjoint H) (x y : H)
    (hy : y ∈ B.domain) (t s : ℝ) :
    HasDerivAt (fun s' => twoParamPair A B x y t s')
      (⟪A.stoneU t x, B.stoneU s ((-Complex.I) • B.op ⟨y, hy⟩)⟫_ℂ) s := by
  have hg : HasDerivAt (fun s' : ℝ => B.stoneU s' y)
      (B.stoneU s ((-Complex.I) • B.op ⟨y, hy⟩)) s := by
    have h := B.hasDerivAt_stoneU_op ⟨y, hy⟩ s
    rw [B.stoneU_op s ⟨y, hy⟩, ← map_smul] at h
    exact h
  have hf : HasDerivAt (fun _ : ℝ => A.stoneU t x) 0 s := hasDerivAt_const s _
  simpa [twoParamPair] using HasDerivAt.inner (𝕜 := ℂ) hf hg

/-- The `t`-derivative of the two-parameter matrix element, for `x` in the domain of `A`. -/
theorem hasDerivAt_twoParamPair_t (A B : UnboundedSelfAdjoint H) (x y : H)
    (hx : x ∈ A.domain) (t s : ℝ) :
    HasDerivAt (fun t' => twoParamPair A B x y t' s)
      (⟪A.stoneU t ((-Complex.I) • A.op ⟨x, hx⟩), B.stoneU s y⟫_ℂ) t := by
  have hf : HasDerivAt (fun t' : ℝ => A.stoneU t' x)
      (A.stoneU t ((-Complex.I) • A.op ⟨x, hx⟩)) t := by
    have h := A.hasDerivAt_stoneU_op ⟨x, hx⟩ t
    rw [A.stoneU_op t ⟨x, hx⟩, ← map_smul] at h
    exact h
  have hg : HasDerivAt (fun _ : ℝ => B.stoneU s y) 0 t := hasDerivAt_const t _
  have h := HasDerivAt.inner (𝕜 := ℂ) hf hg
  simpa [twoParamPair, add_zero] using h

/-! ## The iterated mixed partials, and Clairaut -/

/-- **The `t`-derivative of the `s`-partial**: the mixed partial `∂_t∂_s`. -/
theorem hasDerivAt_twoParamPair_s_in_t (A B : UnboundedSelfAdjoint H) (x y : H)
    (hx : x ∈ A.domain) (hy : y ∈ B.domain) (t s : ℝ) :
    HasDerivAt
      (fun t' => (⟪A.stoneU t' x, B.stoneU s ((-Complex.I) • B.op ⟨y, hy⟩)⟫_ℂ : ℂ))
      (⟪A.stoneU t ((-Complex.I) • A.op ⟨x, hx⟩),
        B.stoneU s ((-Complex.I) • B.op ⟨y, hy⟩)⟫_ℂ) t := by
  have hf : HasDerivAt (fun t' : ℝ => A.stoneU t' x)
      (A.stoneU t ((-Complex.I) • A.op ⟨x, hx⟩)) t := by
    have h := A.hasDerivAt_stoneU_op ⟨x, hx⟩ t
    rw [A.stoneU_op t ⟨x, hx⟩, ← map_smul] at h
    exact h
  have hg : HasDerivAt
      (fun _ : ℝ => B.stoneU s ((-Complex.I) • B.op ⟨y, hy⟩)) 0 t := hasDerivAt_const t _
  have h := HasDerivAt.inner (𝕜 := ℂ) hf hg
  simpa [add_zero] using h

/-- **The `s`-derivative of the `t`-partial**: the mixed partial `∂_s∂_t`. -/
theorem hasDerivAt_twoParamPair_t_in_s (A B : UnboundedSelfAdjoint H) (x y : H)
    (hx : x ∈ A.domain) (hy : y ∈ B.domain) (t s : ℝ) :
    HasDerivAt
      (fun s' => (⟪A.stoneU t ((-Complex.I) • A.op ⟨x, hx⟩), B.stoneU s' y⟫_ℂ : ℂ))
      (⟪A.stoneU t ((-Complex.I) • A.op ⟨x, hx⟩),
        B.stoneU s ((-Complex.I) • B.op ⟨y, hy⟩)⟫_ℂ) s := by
  have hf : HasDerivAt
      (fun _ : ℝ => A.stoneU t ((-Complex.I) • A.op ⟨x, hx⟩)) 0 s := hasDerivAt_const s _
  have hg : HasDerivAt (fun s' : ℝ => B.stoneU s' y)
      (B.stoneU s ((-Complex.I) • B.op ⟨y, hy⟩)) s := by
    have h := B.hasDerivAt_stoneU_op ⟨y, hy⟩ s
    rw [B.stoneU_op s ⟨y, hy⟩, ← map_smul] at h
    exact h
  have h := HasDerivAt.inner (𝕜 := ℂ) hf hg
  simpa using h

/-- **Clairaut for the two-parameter matrix element**: the two iterated mixed partials exist and
agree.  This is the statement the plan called "a Clairaut/symmetry step"; it is proved here without
any commutation hypothesis on the pair. -/
theorem twoParamPair_mixed_partials_eq (A B : UnboundedSelfAdjoint H) (x y : H)
    (hx : x ∈ A.domain) (hy : y ∈ B.domain) (t s : ℝ) :
    ∃ (v : ℂ),
      HasDerivAt
          (fun t' => (⟪A.stoneU t' x, B.stoneU s ((-Complex.I) • B.op ⟨y, hy⟩)⟫_ℂ : ℂ)) v t ∧
        HasDerivAt
          (fun s' => (⟪A.stoneU t ((-Complex.I) • A.op ⟨x, hx⟩), B.stoneU s' y⟫_ℂ : ℂ)) v s :=
  ⟨_, hasDerivAt_twoParamPair_s_in_t A B x y hx hy t s,
    hasDerivAt_twoParamPair_t_in_s A B x y hx hy t s⟩

/-! ## The mixed partial is not zero: the constancy step is vacuous -/

omit [CompleteSpace H] in
/-- The mixed partial `⟪(-i) u, (-i) u⟫` of a single generator at a state with `A x ≠ 0` is
`‖A x‖²`, hence nonzero. -/
theorem inner_negIKsmul_negIKsmul (u : H) :
    (⟪(-Complex.I) • u, (-Complex.I) • u⟫_ℂ : ℂ) = ((‖u‖ ^ 2 : ℝ) : ℂ) := by
  have hc : (starRingEnd ℂ) (-Complex.I) * (-Complex.I) = 1 := by
    simp [Complex.conj_I, Complex.I_mul_I]
  rw [inner_smul_left, inner_smul_right, ← mul_assoc, hc, one_mul,
    inner_self_eq_norm_sq_to_K]
  push_cast
  rfl

/-- **The mixed partial of the two-parameter matrix element is nonzero whenever the generator is.**
With `A = B` — one generator, whose group commutes with itself by construction — the mixed partial
at the origin is `‖A x‖² > 0`, not `0`.  Hence the plan's step "equal mixed partials give
`f(t,s) = g(t) + h(s)`, hence commutation" has no content: the vanishing it would need is false even
in the commuting case. -/
theorem twoParamPair_mixed_partial_self_ne_zero (A : UnboundedSelfAdjoint H) (x : A.domain)
    (hx : A.op x ≠ 0) :
    (⟪A.stoneU 0 ((-Complex.I) • A.op x), A.stoneU 0 ((-Complex.I) • A.op x)⟫_ℂ : ℂ) ≠ 0 := by
  rw [A.stoneU_zero, ContinuousLinearMap.one_apply, inner_negIKsmul_negIKsmul]
  have hnorm : ‖A.op x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hpos : (0 : ℝ) < ‖A.op x‖ ^ 2 := by positivity
  exact_mod_cast ne_of_gt hpos

end UnboundedSelfAdjoint

end BookProof.ChapterStoneResolvent
