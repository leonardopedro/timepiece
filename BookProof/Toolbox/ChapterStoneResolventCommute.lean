import BookProof.Sirk.ChapterSirkTrotterKatoGalerkin
import BookProof.Toolbox.ChapterStoneTwoParameter

/-!
# Commuting resolvents give commuting Stone groups

`ChapterStoneTwoParameter` closes the Clairaut route to the commutation of two Stone groups and
names the sound route: it goes through the **resolvents**, not through mixed partials.  This
chapter supplies that missing step.

The single-operator machinery of `ChapterStoneResolvent` already has every ingredient, because the
Yosida approximation is written in resolvents:

* `yosida n = n² (A + in)⁻¹ + i n³ (A − in)⁻¹ (A + in)⁻¹`,
* `yosidaGen n = −i · yosida n`,
* `approxU n t = exp (t · yosidaGen n)`,
* `stoneU t = lim_k approxU (k+1) t` strongly.

So commutation of all resolvents of `A` with all resolvents of `B` propagates along that chain:

* **`ResolventsCommute A B`** — the hypothesis `∀ l m, Commute (A.resCLM l) (B.resCLM m)`;
* `commute_res_product` — products of resolvents commute;
* **`yosida_commute_of_resolvents`** — the Yosida approximations commute;
* **`yosidaGen_commute_of_resolvents`** — their skew-adjoint generators commute;
* **`approxU_commute_of_resolvents`** — hence `exp (t · A_n)` and `exp (s · B_m)` commute;
* **`stoneU_commute_of_resolvents`** — the strong limits commute:
  `e^{-itA} e^{-isB} = e^{-isB} e^{-itA}` on every vector, and
  `stoneU_mul_comm_of_resolvents` is the operator identity.

## From commutation on a core to resolvent commutation

The last section derives the hypothesis rather than assuming it.  The input is a
`GeneratorPairCore` whose core is, in addition, **invariant under both resolvents**:

* `resolventsCommute_of_commutesOnCore` — if `AB = BA` on the core (`commutesOnCore`) and the core
  is mapped into itself by every resolvent of `A` and of `B`, then
  `ResolventsCommute A B` holds.

The proof is the elementary core computation, with no spectral theorem: for a core vector `x`,
set `u = (A − il)⁻¹(B − im)⁻¹x` and `v = (B − im)⁻¹(A − il)⁻¹x`, both again in the core by the
invariance hypothesis.  Applying `(A − il)(B − im)` to `u` and to `v` gives `x` in both cases
(the two orderings agree by `commutesOnCore`), and the composite is injective on the core because
`A − il` and `B − im` are injective.  Hence `u = v` on the core, and the core is dense, so the two
bounded resolvents agree everywhere (`ContinuousLinearMap.ext_on`).  The pieces are exposed as
`coreComp` (the composite), `coreComp_comm`, `coreComp_injective`, `resCLM_comm_on_core`.

## A concrete instance: commuting bounded self-adjoint operators

For a pair of **bounded** self-adjoint operators `A`, `B` the invariance hypothesis is discharged
outright: take the core to be the whole space.  There the core is trivially contained in both
domains and invariant under both resolvents, and `commutesOnCore` is exactly `Commute A B`:

* `BoundedPair.fullCore` — the full-space `GeneratorPairCore` of `(ofBounded A, ofBounded B)`;
* `commutesOnCore_of_commute` — `Commute A B` gives `commutesOnCore` on that core;
* **`resolventsCommute_of_bounded_commute`** — hence `ResolventsCommute` for such a pair, with no
  extra hypothesis;
* **`stoneU_mul_comm_of_bounded_commute`** — the end-to-end statement: commuting bounded
  self-adjoint operators generate commuting Stone groups.

So the implication of the previous section is not vacuous, and on this class the whole chain
`commutesOnCore → ResolventsCommute → commuting groups` is unconditional.

## What this does *not* supply

The invariance of the core under the two resolvents is an **extra hypothesis** in the general
case, not a corollary of `commutesOnCore`: commutation of two operators on a common dense core does
not by itself put the resolvents back into that core (nor does it make the core a core for either
operator).  The bounded/full-core instance above is the case where the hypothesis is free;
supplying it for an **unbounded** pair is still open — for a `GeneratorPairCore` it is the next
structural input, and the earlier commutant/spectral framing remains one way to obtain it.
Nothing below assumes more than the named hypotheses.
-/

open scoped InnerProductSpace
open Filter Topology

namespace BookProof.ChapterStoneResolvent

namespace UnboundedSelfAdjoint

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **The resolvents of `A` commute with the resolvents of `B`.** -/
def ResolventsCommute (A B : UnboundedSelfAdjoint H) : Prop :=
  ∀ l m : ℝ, Commute (A.resCLM l) (B.resCLM m)

/-- The hypothesis is symmetric in the two operators. -/
theorem ResolventsCommute.symm {A B : UnboundedSelfAdjoint H}
    (h : ResolventsCommute A B) : ResolventsCommute B A :=
  fun l m => (h m l).symm

/-- Products of resolvents commute under `ResolventsCommute`. -/
theorem commute_res_product {A B : UnboundedSelfAdjoint H} (h : ResolventsCommute A B)
    (a b c d : ℝ) :
    Commute (A.resCLM a * A.resCLM b) (B.resCLM c * B.resCLM d) :=
  ((h a c).mul_right (h a d)).mul_left ((h b c).mul_right (h b d))

/-- A resolvent of `A` commutes with a product of resolvents of `B`. -/
theorem commute_res_right_product {A B : UnboundedSelfAdjoint H} (h : ResolventsCommute A B)
    (a c d : ℝ) :
    Commute (A.resCLM a) (B.resCLM c * B.resCLM d) := by
  exact (h a c).mul_right (h a d)

/-- A product of resolvents of `A` commutes with a resolvent of `B`. -/
theorem commute_res_left_product {A B : UnboundedSelfAdjoint H} (h : ResolventsCommute A B)
    (a b c : ℝ) :
    Commute (A.resCLM a * A.resCLM b) (B.resCLM c) := by
  exact (h a c).mul_left (h b c)

/-! ## Along the Yosida chain -/

/-- **The Yosida approximations commute.**  `yosida n` is a sum of the resolvent `(A + in)⁻¹` and
the product `(A − in)⁻¹ (A + in)⁻¹`, both of which commute with the corresponding pieces of `B`. -/
theorem yosida_commute_of_resolvents {A B : UnboundedSelfAdjoint H}
    (h : ResolventsCommute A B) (n m : ℝ) : Commute (A.yosida n) (B.yosida m) := by
  unfold yosida
  refine Commute.add_left (Commute.smul_left ?_ _) (Commute.smul_left ?_ _) <;>
    refine Commute.add_right (Commute.smul_right ?_ _) (Commute.smul_right ?_ _) <;>
    first
      | exact h _ _
      | exact (h _ _).mul_right (h _ _)
      | exact (h _ _).mul_left (h _ _)
      | exact Commute.mul_left ((h _ _).mul_right (h _ _)) ((h _ _).mul_right (h _ _))

/-- **The skew-adjoint generators of the approximating groups commute.** -/
theorem yosidaGen_commute_of_resolvents {A B : UnboundedSelfAdjoint H}
    (h : ResolventsCommute A B) (n m : ℝ) : Commute (A.yosidaGen n) (B.yosidaGen m) := by
  unfold yosidaGen
  exact ((yosida_commute_of_resolvents h n m).smul_left _).smul_right _

/-- **The bounded approximating groups commute.** -/
theorem approxU_commute_of_resolvents {A B : UnboundedSelfAdjoint H}
    (h : ResolventsCommute A B) (n m : ℝ) (t s : ℝ) :
    Commute (A.approxU n t) (B.approxU m s) :=
  (((yosidaGen_commute_of_resolvents h n m).smul_left t).smul_right s).exp

/-! ## Passing to the strong limit -/

/-- Strong convergence survives applying the approximating groups to a convergent sequence: the
groups are isometries, so the image sequence converges to the group applied to the limit. -/
theorem tendsto_approxU_apply_of_tendsto (A : UnboundedSelfAdjoint H) (t : ℝ) {v : ℕ → H}
    {w : H} (hv : Tendsto v atTop (𝓝 w)) :
    Tendsto (fun k : ℕ => A.approxU ((k : ℝ) + 1) t (v k)) atTop (𝓝 (A.stoneU t w)) := by
  have hconst : Tendsto (fun k : ℕ => A.approxU ((k : ℝ) + 1) t w) atTop (𝓝 (A.stoneU t w)) :=
    A.tendsto_stoneU t w
  have hsub : Tendsto
      (fun k : ℕ => A.approxU ((k : ℝ) + 1) t (v k) - A.approxU ((k : ℝ) + 1) t w)
      atTop (𝓝 0) := by
    have hv' : Tendsto (fun k : ℕ => ‖v k - w‖) atTop (𝓝 0) := by
      have h0 : Tendsto (fun k : ℕ => v k - w) atTop (𝓝 0) := by
        have hc : Tendsto (fun _ : ℕ => w) atTop (𝓝 w) := tendsto_const_nhds
        simpa using hv.sub hc
      simpa using h0.norm
    have hnorm : Tendsto (fun k : ℕ => ‖A.approxU ((k : ℝ) + 1) t (v k - w)‖) atTop (𝓝 0) := by
      simpa only [A.norm_approxU_apply] using hv'
    have h2 : Tendsto (fun k : ℕ => A.approxU ((k : ℝ) + 1) t (v k - w)) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr hnorm
    have heq : ∀ k : ℕ, A.approxU ((k : ℝ) + 1) t (v k) - A.approxU ((k : ℝ) + 1) t w
        = A.approxU ((k : ℝ) + 1) t (v k - w) := fun k => by rw [map_sub]
    rwa [← funext heq] at h2
  have htotal : Tendsto
      (fun k : ℕ => A.approxU ((k : ℝ) + 1) t w
        + (A.approxU ((k : ℝ) + 1) t (v k) - A.approxU ((k : ℝ) + 1) t w))
      atTop (𝓝 (A.stoneU t w + 0)) :=
    hconst.add hsub
  simpa using htotal

/-- **Commuting resolvents give commuting Stone groups**, pointwise. -/
theorem stoneU_commute_of_resolvents {A B : UnboundedSelfAdjoint H}
    (h : ResolventsCommute A B) (t s : ℝ) (y : H) :
    A.stoneU t (B.stoneU s y) = B.stoneU s (A.stoneU t y) := by
  have hseq : ∀ k : ℕ,
      A.approxU ((k : ℝ) + 1) t (B.approxU ((k : ℝ) + 1) s y)
        = B.approxU ((k : ℝ) + 1) s (A.approxU ((k : ℝ) + 1) t y) := by
    intro k
    exact congrArg (fun (U : H →L[ℂ] H) => U y)
      (approxU_commute_of_resolvents h ((k : ℝ) + 1) ((k : ℝ) + 1) t s).eq
  have h1 := A.tendsto_approxU_apply_of_tendsto t (B.tendsto_stoneU s y)
  have h2 := B.tendsto_approxU_apply_of_tendsto s (A.tendsto_stoneU t y)
  rw [funext hseq] at h1
  exact tendsto_nhds_unique h1 h2

/-- **Commuting resolvents give commuting Stone groups**, as an operator identity. -/
theorem stoneU_mul_comm_of_resolvents {A B : UnboundedSelfAdjoint H}
    (h : ResolventsCommute A B) (t s : ℝ) :
    A.stoneU t * B.stoneU s = B.stoneU s * A.stoneU t := by
  ext y
  exact stoneU_commute_of_resolvents h t s y

/-! ## Characterizing the resolvent-invariance hypothesis -/

/-- **Resolvent invariance *is* shift-surjectivity on the core.**  For a submodule `S` of the domain,
`∀ l ≠ 0, res l '' S ⊆ S` holds exactly when every element of `S` is the image under the shifted
operator `A - il` of another element of `S`.  The point is that this is a statement about `A` and `S`
alone (no resolvent operators): a caller checks surjectivity of `shift` on the core, and invariance
comes for free.  Both directions are one application of `res_shift`/`shift_res`. -/
theorem resCLM_mem_iff_shift_mem (A : UnboundedSelfAdjoint H) {S : Submodule ℂ H}
    (hS : S ≤ A.domain) :
    (∀ (l : ℝ), l ≠ 0 → ∀ x : H, x ∈ S → A.resCLM l x ∈ S)
      ↔ ∀ (l : ℝ), l ≠ 0 → ∀ y : H, y ∈ S →
          ∃ x : S, A.shift l ⟨x, hS x.2⟩ = y := by
  constructor
  · intro h l hl y hy
    exact ⟨⟨A.resCLM l y, h l hl y hy⟩, by simpa using A.shift_res hl y⟩
  · intro h l hl x hx
    obtain ⟨ζ, hζ⟩ := h l hl x hx
    have hres : A.res l x = (⟨ζ, hS ζ.2⟩ : A.domain) := by
      have := A.res_shift hl (⟨ζ, hS ζ.2⟩ : A.domain)
      rwa [hζ] at this
    rw [resCLM_apply, hres]
    exact ζ.2

/-! ## Deriving the resolvent commutation from the common core -/

namespace GeneratorPairCore

variable {A B : UnboundedSelfAdjoint H} (C : GeneratorPairCore A B)

/-- A core element regarded as an element of the domain of the first generator. -/
def toLeft (z : C.core) : A.domain := ⟨(z : H), C.le_left z.2⟩

/-- A core element regarded as an element of the domain of the second generator. -/
def toRight (z : C.core) : B.domain := ⟨(z : H), C.le_right z.2⟩

@[simp] theorem coe_toLeft (z : C.core) : (C.toLeft z : H) = (z : H) := rfl

@[simp] theorem coe_toRight (z : C.core) : (C.toRight z : H) = (z : H) := rfl

/-- The composite `(A − il)(B − im)` applied to a core element, as a vector. -/
noncomputable def coreComp (l m : ℝ) (z : C.core) : H :=
  A.op ⟨(B.op (C.toRight z) : H) - ((m : ℂ) * Complex.I) • (z : H),
      C.le_left (C.core.sub_mem (C.op_right_mem z)
        (C.core.smul_mem ((m : ℂ) * Complex.I) z.2))⟩
    - ((l : ℂ) * Complex.I) •
      ((B.op (C.toRight z) : H) - ((m : ℂ) * Complex.I) • (z : H))

/-- **The two orderings of the composite agree on the core**, by `commutesOnCore`. -/
theorem coreComp_comm (hcomm : C.commutesOnCore) (l m : ℝ) (z : C.core) :
    C.coreComp l m z = B.shift m ⟨(A.shift l (C.toLeft z) : H), C.le_right
      (C.core.sub_mem (C.op_left_mem z) (C.core.smul_mem ((l : ℂ) * Complex.I) z.2))⟩ := by
  have hcommz : A.op ⟨(B.op (C.toRight z) : H), C.le_left (C.op_right_mem z)⟩
      = B.op ⟨(A.op (C.toLeft z) : H), C.le_right (C.op_left_mem z)⟩ := hcomm z
  have hdecompA : (⟨(B.op (C.toRight z) : H) - ((m : ℂ) * Complex.I) • (z : H),
      C.le_left (C.core.sub_mem (C.op_right_mem z)
        (C.core.smul_mem ((m : ℂ) * Complex.I) z.2))⟩ : A.domain)
      = ⟨(B.op (C.toRight z) : H), C.le_left (C.op_right_mem z)⟩
        - ((m : ℂ) * Complex.I) • C.toLeft z := by
    apply Subtype.ext
    simp
  have hdecompB : (⟨(A.op (C.toLeft z) : H) - ((l : ℂ) * Complex.I) • (z : H),
      C.le_right (C.core.sub_mem (C.op_left_mem z)
        (C.core.smul_mem ((l : ℂ) * Complex.I) z.2))⟩ : B.domain)
      = ⟨(A.op (C.toLeft z) : H), C.le_right (C.op_left_mem z)⟩
        - ((l : ℂ) * Complex.I) • C.toRight z := by
    apply Subtype.ext
    simp
  simp only [coreComp, shift_apply, coe_toLeft, coe_toRight, hdecompA, hdecompB,
    map_sub, map_smul]
  rw [hcommz]

/-- **The composite is injective on the core** for nonzero parameters: `A − il` and `B − im` are
injective, so their product is too. -/
theorem coreComp_injective {l m : ℝ} (hl : l ≠ 0) (hm : m ≠ 0) :
    Function.Injective (C.coreComp l m) := by
  intro z z' hzz'
  have hcomp : A.shift l ⟨(B.shift m (C.toRight z) : H), C.le_left (C.core.sub_mem
        (C.op_right_mem z) (C.core.smul_mem ((m : ℂ) * Complex.I) z.2))⟩
      = A.shift l ⟨(B.shift m (C.toRight z') : H), C.le_left (C.core.sub_mem
        (C.op_right_mem z') (C.core.smul_mem ((m : ℂ) * Complex.I) z'.2))⟩ := hzz'
  have hdom := A.shift_injective hl hcomp
  have hH : (B.shift m (C.toRight z) : H) = (B.shift m (C.toRight z') : H) :=
    congrArg Subtype.val hdom
  have hright : C.toRight z = C.toRight z' := B.shift_injective hm hH
  exact Subtype.ext (by rw [← C.coe_toRight z, ← C.coe_toRight z', hright])

/-- **Resolvents commute on the core**: `(A − il)⁻¹(B − im)⁻¹x = (B − im)⁻¹(A − il)⁻¹x` for a core
vector `x`, using that both partial resolvents stay in the core. -/
theorem resCLM_comm_on_core (hcomm : C.commutesOnCore)
    (hresL : ∀ (l : ℝ) (z : C.core), A.resCLM l (z : H) ∈ C.core)
    (hresR : ∀ (m : ℝ) (z : C.core), B.resCLM m (z : H) ∈ C.core)
    {l m : ℝ} (hl : l ≠ 0) (hm : m ≠ 0) (x : C.core) :
    A.resCLM l (B.resCLM m (x : H)) = B.resCLM m (A.resCLM l (x : H)) := by
  have hy : B.resCLM m (x : H) ∈ C.core := hresR m x
  have hz : A.resCLM l (x : H) ∈ C.core := hresL l x
  set u : C.core := ⟨A.resCLM l (B.resCLM m (x : H)), hresL l ⟨_, hy⟩⟩ with hu
  set v : C.core := ⟨B.resCLM m (A.resCLM l (x : H)), hresR m ⟨_, hz⟩⟩ with hv
  have hu' : C.toLeft u = A.res l (B.resCLM m (x : H)) := Subtype.ext rfl
  have hv' : C.toRight v = B.res m (A.resCLM l (x : H)) := Subtype.ext rfl
  have hshiftU : (A.shift l (C.toLeft u) : H) = B.resCLM m (x : H) := by
    rw [hu', A.shift_res hl]
  have hshiftV : (B.shift m (C.toRight v) : H) = A.resCLM l (x : H) := by
    rw [hv', B.shift_res hm]
  have h1 : C.coreComp l m u = (x : H) := by
    rw [C.coreComp_comm hcomm l m u]
    have harg : (⟨(A.shift l (C.toLeft u) : H), C.le_right (C.core.sub_mem
        (C.op_left_mem u) (C.core.smul_mem ((l : ℂ) * Complex.I) u.2))⟩ : B.domain)
        = B.res m (x : H) := Subtype.ext hshiftU
    rw [harg, B.shift_res hm]
  have h2 : C.coreComp l m v = (x : H) := by
    change A.op ⟨(B.shift m (C.toRight v) : H), C.le_left (C.core.sub_mem
        (C.op_right_mem v) (C.core.smul_mem ((m : ℂ) * Complex.I) v.2))⟩
      - ((l : ℂ) * Complex.I) • (B.shift m (C.toRight v) : H) = (x : H)
    have harg : (⟨(B.shift m (C.toRight v) : H), C.le_left (C.core.sub_mem
        (C.op_right_mem v) (C.core.smul_mem ((m : ℂ) * Complex.I) v.2))⟩ : A.domain)
        = A.res l (x : H) := Subtype.ext hshiftV
    rw [harg, hshiftV, A.op_res hl]
    simp
  have huv : u = v := C.coreComp_injective hl hm (by rw [h1, h2])
  exact congrArg Subtype.val huv

/-- **Commuting on a resolvent-invariant common core gives commuting resolvents.**  This is the
hypothesis `ResolventsCommute` that `stoneU_mul_comm_of_resolvents` consumes; the invariance of
the core under both resolvents is an explicit extra hypothesis (see the chapter docstring). -/
theorem resolventsCommute_of_commutesOnCore (hcomm : C.commutesOnCore)
    (hresL : ∀ (l : ℝ) (z : C.core), A.resCLM l (z : H) ∈ C.core)
    (hresR : ∀ (m : ℝ) (z : C.core), B.resCLM m (z : H) ∈ C.core) :
    ResolventsCommute A B := by
  intro l m
  by_cases hl : l = 0
  · subst hl
    rw [resCLM_zero]
    simp
  by_cases hm : m = 0
  · subst hm
    rw [resCLM_zero]
    simp
  have hext : A.resCLM l * B.resCLM m = B.resCLM m * A.resCLM l := by
    refine ContinuousLinearMap.ext_on (s := (C.core : Set H)) ?_ ?_
    · simpa using C.dense
    · intro x hx
      exact C.resCLM_comm_on_core hcomm hresL hresR hl hm ⟨x, hx⟩
  exact hext

/-- **The reduction theorem in shift form.**  Same conclusion, with the two invariance hypotheses
supplied as surjectivity of the shifted operators on the core (`resCLM_mem_iff_shift_mem`).  This is
the form a concrete model checks: it mentions `A - il` and `B - im` only, never a resolvent. -/
theorem resolventsCommute_of_commutesOnCore_shift (C : GeneratorPairCore A B)
    (hcomm : C.commutesOnCore)
    (hshiftL : ∀ (l : ℝ), l ≠ 0 → ∀ y : C.core,
      ∃ x : C.core, A.shift l ⟨x.1, C.le_left x.2⟩ = y)
    (hshiftR : ∀ (m : ℝ), m ≠ 0 → ∀ y : C.core,
      ∃ x : C.core, B.shift m ⟨x.1, C.le_right x.2⟩ = y) :
    ResolventsCommute A B :=
  resolventsCommute_of_commutesOnCore C hcomm
    (fun l z => by
      rcases eq_or_ne l 0 with rfl | hl
      · simp
      · exact (resCLM_mem_iff_shift_mem A C.le_left).2
          (fun l' hl' y hy => hshiftL l' hl' ⟨y, hy⟩) l hl z z.2)
    (fun m z => by
      rcases eq_or_ne m 0 with rfl | hm
      · simp
      · exact (resCLM_mem_iff_shift_mem B C.le_right).2
          (fun m' hm' y hy => hshiftR m' hm' ⟨y, hy⟩) m hm z z.2)

/-- **A closed resolvent-invariant core is group-invariant.**  The `group_left_mem` field of the
record is not independent data when the core is closed: resolvent invariance already forces it
(`UnboundedSelfAdjoint.stoneU_mem_of_closed`).  For a dense proper core the closedness hypothesis
fails, which is why the general reduction keeps the field. -/
theorem group_left_mem_of_closed (C : GeneratorPairCore A B) (hS : IsClosed (C.core : Set H))
    (hresL : ∀ (l : ℝ), l ≠ 0 → ∀ z : C.core, A.resCLM l (z : H) ∈ C.core) :
    ∀ (t : ℝ) (x : H), x ∈ C.core → A.stoneU t x ∈ C.core :=
  fun t _ hx =>
    A.stoneU_mem_of_closed hS (fun l hl y hy => hresL l hl ⟨y, hy⟩) t hx

/-- The same on the right: a closed core invariant under the second operator's resolvents is
invariant under its group. -/
theorem group_right_mem_of_closed (C : GeneratorPairCore A B) (hS : IsClosed (C.core : Set H))
    (hresR : ∀ (m : ℝ), m ≠ 0 → ∀ z : C.core, B.resCLM m (z : H) ∈ C.core) :
    ∀ (t : ℝ) (y : H), y ∈ C.core → B.stoneU t y ∈ C.core :=
  fun t _ hy =>
    B.stoneU_mem_of_closed hS (fun m hm z hz => hresR m hm ⟨z, hz⟩) t hy

end GeneratorPairCore

/-! ## A concrete instance: commuting bounded self-adjoint operators -/

namespace BoundedPair

open BookProof.ChapterSirkTrotterKato (ofBounded ofBounded_op)

variable {A B : H →L[ℂ] H}

/-- **The full space is a common core for a pair of bounded operators.**  It is dense, contained
in both domains (which are everything) and invariant under every operator on it, so the four
invariance fields are trivial. -/
def fullCore (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B) :
    GeneratorPairCore (ofBounded A hA) (ofBounded B hB) where
  core := ⊤
  le_left := by simp [ofBounded]
  le_right := by simp [ofBounded]
  dense := by simp
  op_left_mem := by intro _; exact Submodule.mem_top
  op_right_mem := by intro _; exact Submodule.mem_top
  group_left_mem := by intro _ _ _; exact Submodule.mem_top
  group_right_mem := by intro _ _ _; exact Submodule.mem_top

/-- **On the full core, `commutesOnCore` is just `Commute`.** -/
theorem commutesOnCore_of_commute (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
    (h : Commute A B) : (fullCore hA hB).commutesOnCore := by
  intro x
  change A (B (x : H)) = B (A (x : H))
  simpa using congrArg (fun (f : H →L[ℂ] H) => f (x : H)) h.eq

/-- **The resolvents of two commuting bounded self-adjoint operators commute** — with no extra
invariance hypothesis, because the core is the whole space. -/
theorem resolventsCommute_of_bounded_commute (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
    (h : Commute A B) : ResolventsCommute (ofBounded A hA) (ofBounded B hB) :=
  (fullCore hA hB).resolventsCommute_of_commutesOnCore (commutesOnCore_of_commute hA hB h)
    (fun _ _ => Submodule.mem_top) (fun _ _ => Submodule.mem_top)

/-- **Commuting bounded self-adjoint operators generate commuting Stone groups.**  The whole chain
`commutesOnCore → ResolventsCommute → stoneU_mul_comm` is unconditional here, so the implication
of the previous section is not vacuous. -/
theorem stoneU_mul_comm_of_bounded_commute (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
    (h : Commute A B) (t s : ℝ) :
    (ofBounded A hA).stoneU t * (ofBounded B hB).stoneU s
      = (ofBounded B hB).stoneU s * (ofBounded A hA).stoneU t :=
  stoneU_mul_comm_of_resolvents (resolventsCommute_of_bounded_commute hA hB h) t s

end BoundedPair

end UnboundedSelfAdjoint

end BookProof.ChapterStoneResolvent
