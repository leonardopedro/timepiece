import BookProof.Toolbox.ChapterStoneResolventCommute
import BookProof.Toolbox.ChapterStoneBridge

/-!
# The joint two-parameter flow of a commuting pair

`BookProof/Toolbox/ChapterStoneResolventCommute.lean` proves that commuting resolvents give the
operator identity `e^{-itA} e^{-isB} = e^{-isB} e^{-itA}`.  An operator identity is not yet a flow:
for the pair to define a two-parameter evolution the products have to compose.  This module builds
that object.

* `twoParamFlow A B t s = e^{-itA} e^{-isB}` (a bounded operator on the Hilbert space);
* `twoParamFlow_zero` — the identity at `(0, 0)`;
* **`twoParamFlow_add`** — the group law `U(t+t', s+s') = U(t,s) U(t',s')`, which is exactly
  where the commutation hypothesis is consumed (`A`'s later factor passes `B`'s earlier one);
* `twoParamFlow_mem_unitary`, `norm_twoParamFlow_apply` — the flow is unitary, hence isometric;
* `continuous_twoParamFlow_t`, `continuous_twoParamFlow_s` — strong continuity in each variable (the
  joint continuity of a two-parameter group follows from these and is not stated);
* **`hasDerivAt_twoParamFlow_t`**, **`hasDerivAt_twoParamFlow_s`** — the two Schrödinger equations
  `∂ₜ U = −iA U`, `∂ₛ U = −iB U` on the appropriate domains, with the `-i` of Stone's convention.

Usage: feed `hcomm` from `stoneU_mul_comm_of_resolvents` (or from `EigenPairData.stoneU_mul_comm`,
which needs no hypothesis on an eigenbasis core).  No spectral theorem is used anywhere here.
-/

open Filter Topology
open scoped InnerProductSpace

namespace BookProof.ChapterStoneResolvent

namespace UnboundedSelfAdjoint

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **The two-parameter flow** `(t, s) ↦ e^{-itA} e^{-isB}`. -/
noncomputable def twoParamFlow (A B : UnboundedSelfAdjoint H) (t s : ℝ) : H →L[ℂ] H :=
  A.stoneU t * B.stoneU s

@[simp] theorem twoParamFlow_apply (A B : UnboundedSelfAdjoint H) (t s : ℝ) (x : H) :
    twoParamFlow A B t s x = A.stoneU t (B.stoneU s x) := rfl

/-- The flow starts at the identity. -/
@[simp] theorem twoParamFlow_zero (A B : UnboundedSelfAdjoint H) :
    twoParamFlow A B 0 0 = 1 := by
  simp [twoParamFlow]

/-- **The two-parameter group law.**  This is where commutation is used: the `A`-factor at the later
time has to pass the `B`-factor at the earlier one. -/
theorem twoParamFlow_add {A B : UnboundedSelfAdjoint H}
    (hcomm : ∀ t s : ℝ, A.stoneU t * B.stoneU s = B.stoneU s * A.stoneU t)
    (t t' s s' : ℝ) :
    twoParamFlow A B (t + t') (s + s') = twoParamFlow A B t s * twoParamFlow A B t' s' := by
  simp only [twoParamFlow, stoneU_add, mul_assoc]
  rw [← mul_assoc (A.stoneU t') (B.stoneU s) (B.stoneU s'), hcomm t' s, mul_assoc]

/-- Each value of the flow is a unitary operator. -/
theorem twoParamFlow_mem_unitary (A B : UnboundedSelfAdjoint H) (t s : ℝ) :
    twoParamFlow A B t s ∈ unitary (H →L[ℂ] H) :=
  Submonoid.mul_mem _ (A.stoneU_mem_unitary t) (B.stoneU_mem_unitary s)

/-- The flow is isometric. -/
theorem norm_twoParamFlow_apply (A B : UnboundedSelfAdjoint H) (t s : ℝ) (x : H) :
    ‖twoParamFlow A B t s x‖ = ‖x‖ := by
  rw [twoParamFlow_apply, A.norm_stoneU_apply, B.norm_stoneU_apply]

/-- Strong continuity in the first variable. -/
theorem continuous_twoParamFlow_t (A B : UnboundedSelfAdjoint H) (s : ℝ) (x : H) :
    Continuous fun t : ℝ => twoParamFlow A B t s x := by
  simpa [twoParamFlow] using
    (BookProof.StoneBridge.isStoneFlow_stoneU A).continuous (B.stoneU s x)

/-- Strong continuity in the second variable. -/
theorem continuous_twoParamFlow_s (A B : UnboundedSelfAdjoint H) (t : ℝ) (x : H) :
    Continuous fun s : ℝ => twoParamFlow A B t s x :=
  (A.stoneU t).continuous.comp ((BookProof.StoneBridge.isStoneFlow_stoneU B).continuous x)

/-- **Joint strong continuity.**  Continuity in each variable plus isometry gives continuity in the
pair: the `s`-dependence of the first factor is isometric, so the two one-variable limits add. -/
theorem continuous_twoParamFlow (A B : UnboundedSelfAdjoint H) (x : H) :
    Continuous fun p : ℝ × ℝ => twoParamFlow A B p.1 p.2 x := by
  rw [continuous_iff_continuousAt]
  intro p
  have hbase : Tendsto (fun q : ℝ × ℝ => twoParamFlow A B q.1 p.2 x) (𝓝 p)
      (𝓝 (twoParamFlow A B p.1 p.2 x)) :=
    ((continuous_twoParamFlow_t A B p.2 x).comp continuous_fst).tendsto p
  have hBcont : Continuous fun s : ℝ => B.stoneU s x :=
    (BookProof.StoneBridge.isStoneFlow_stoneU B).continuous x
  have hs : Tendsto (fun q : ℝ × ℝ => B.stoneU q.2 x) (𝓝 p) (𝓝 (B.stoneU p.2 x)) :=
    (hBcont.comp continuous_snd).tendsto p
  have hdiff : Tendsto
      (fun q : ℝ × ℝ => twoParamFlow A B q.1 q.2 x - twoParamFlow A B q.1 p.2 x)
      (𝓝 p) (𝓝 0) := by
    have h1 : Tendsto (fun q : ℝ × ℝ => B.stoneU q.2 x - B.stoneU p.2 x) (𝓝 p) (𝓝 0) := by
      have hc : Tendsto (fun _ : ℝ × ℝ => B.stoneU p.2 x) (𝓝 p) (𝓝 (B.stoneU p.2 x)) :=
        tendsto_const_nhds
      simpa using hs.sub hc
    have hnorm : (fun q : ℝ × ℝ =>
          ‖twoParamFlow A B q.1 q.2 x - twoParamFlow A B q.1 p.2 x‖)
        = fun q => ‖B.stoneU q.2 x - B.stoneU p.2 x‖ := by
      funext q
      rw [twoParamFlow_apply, twoParamFlow_apply, ← map_sub, A.norm_stoneU_apply]
    rw [tendsto_zero_iff_norm_tendsto_zero, hnorm]
    simpa using h1.norm
  have heq : (fun q : ℝ × ℝ => twoParamFlow A B q.1 q.2 x)
      = fun q => twoParamFlow A B q.1 p.2 x
          + (twoParamFlow A B q.1 q.2 x - twoParamFlow A B q.1 p.2 x) := by
    funext q
    abel
  rw [heq]
  simpa using hbase.add hdiff

/-- **The first Schrödinger equation**: differentiating the flow in `t` applies `-iA`.  The vector
`e^{-isB} x` must lie in the domain of `A`. -/
theorem hasDerivAt_twoParamFlow_t (A B : UnboundedSelfAdjoint H) (t s : ℝ) {x : H}
    (hx : B.stoneU s x ∈ A.domain) :
    HasDerivAt (fun t' : ℝ => twoParamFlow A B t' s x)
      ((-Complex.I) • A.op ⟨A.stoneU t (B.stoneU s x),
        A.stoneU_mem_domain t ⟨B.stoneU s x, hx⟩⟩) t := by
  obtain ⟨-, -, -, hflow⟩ := BookProof.StoneBridge.isStoneFlow_stoneU A
  obtain ⟨h, hd⟩ := hflow (B.stoneU s x) hx t
  have hsub : (⟨A.stoneU t (B.stoneU s x), h⟩ : A.domain)
      = ⟨A.stoneU t (B.stoneU s x), A.stoneU_mem_domain t ⟨B.stoneU s x, hx⟩⟩ :=
    Subtype.ext rfl
  rw [hsub] at hd
  simpa [twoParamFlow] using hd

/-- **The second Schrödinger equation**: differentiating the flow in `s` applies `-iB` and then
`e^{-itA}`. -/
theorem hasDerivAt_twoParamFlow_s (A B : UnboundedSelfAdjoint H) (t s : ℝ) {x : H}
    (hx : x ∈ B.domain) :
    HasDerivAt (fun s' : ℝ => twoParamFlow A B t s' x)
      ((-Complex.I) • A.stoneU t (B.op ⟨B.stoneU s x,
        B.stoneU_mem_domain s ⟨x, hx⟩⟩)) s := by
  obtain ⟨-, -, -, hflow⟩ := BookProof.StoneBridge.isStoneFlow_stoneU B
  obtain ⟨h, hd⟩ := hflow x hx s
  have hsub : (⟨B.stoneU s x, h⟩ : B.domain)
      = ⟨B.stoneU s x, B.stoneU_mem_domain s ⟨x, hx⟩⟩ := Subtype.ext rfl
  rw [hsub] at hd
  have hfd : HasFDerivAt (fun y => A.stoneU t y) ((A.stoneU t).restrictScalars ℝ)
      (B.stoneU s x) := ((A.stoneU t).restrictScalars ℝ).hasFDerivAt
  have hcomp := HasFDerivAt.comp_hasDerivAt s hfd hd
  have hval : ((A.stoneU t).restrictScalars ℝ)
        ((-Complex.I) • B.op ⟨B.stoneU s x, B.stoneU_mem_domain s ⟨x, hx⟩⟩)
      = (-Complex.I) • A.stoneU t (B.op ⟨B.stoneU s x, B.stoneU_mem_domain s ⟨x, hx⟩⟩) := by
    change A.stoneU t ((-Complex.I) • B.op ⟨B.stoneU s x, B.stoneU_mem_domain s ⟨x, hx⟩⟩)
      = (-Complex.I) • A.stoneU t (B.op ⟨B.stoneU s x, B.stoneU_mem_domain s ⟨x, hx⟩⟩)
    rw [map_smul]
  rw [hval] at hcomp
  simpa [twoParamFlow, Function.comp_def] using hcomp

end UnboundedSelfAdjoint

end BookProof.ChapterStoneResolvent
