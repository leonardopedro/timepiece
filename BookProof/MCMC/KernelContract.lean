import Mathlib

/-!
# Chapter KernelContract — an actual reversible kernel and its `L²` action

Combined during merge resolution: keeps the `kernelIntegral`-based development (HEAD) that the
rest of `BookProof.MCMC` depends on, together with the `kernelOp`-based development (origin)
with its Fubini bridge and unbounded `L²` contraction.  Both APIs are provided; the names do
not collide.
-/

noncomputable section

namespace BookProof.MCMC

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal

variable {α : Type*} [MeasurableSpace α]

/-! ## 1. The integral action -/

/-- The action of a Markov kernel on observables: `(P f)(x) = ∫ y, f y ∂(κ x)`. -/
def kernelIntegral (κ : Kernel α α) (f : α → ℂ) (x : α) : ℂ :=
  ∫ y, f y ∂(κ x)

/-- The integral action is additive, on kernels whose state measures integrate both terms. -/
theorem kernelIntegral_add (κ : Kernel α α) (f g : α → ℂ) (x : α)
    (hf : Integrable f (κ x)) (hg : Integrable g (κ x)) :
    kernelIntegral κ (f + g) x = kernelIntegral κ f x + kernelIntegral κ g x := by
  unfold kernelIntegral
  exact integral_add hf hg

/-- The integral action is `ℂ`-homogeneous. -/
theorem kernelIntegral_smul (κ : Kernel α α) (c : ℂ) (f : α → ℂ) (x : α) :
    kernelIntegral κ (c • f) x = c • kernelIntegral κ f x := by
  unfold kernelIntegral
  exact integral_smul c f

/-- **`P 1 = 1`** for a Markov kernel: each state measure `κ x` is a probability measure. -/
theorem kernelIntegral_one (κ : Kernel α α) [IsMarkovKernel κ] (x : α) :
    kernelIntegral κ (fun _ => (1 : ℂ)) x = 1 := by
  unfold kernelIntegral
  rw [integral_const]
  simp [Measure.real]

/-! ## 2. The pointwise Jensen estimate -/

/-- **Jensen for `t²` on `[0, ∞)` against a probability measure**:
`(∫ y, ‖f y‖ ∂μ)² ≤ ∫ y, ‖f y‖² ∂μ`.

This is `ConvexOn.map_integral_le` for the convex function `t ↦ t²` restricted to
`Set.Ici 0`, on which every value `‖f y‖` lies. -/
theorem sq_integral_norm_le {μ : Measure α} [IsProbabilityMeasure μ] (f : α → ℂ)
    (hf : Integrable f μ) (hfsq : Integrable (fun y => ‖f y‖ ^ 2) μ) :
    (∫ y, ‖f y‖ ∂μ) ^ 2 ≤ ∫ y, ‖f y‖ ^ 2 ∂μ := by
  have hconv : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun t : ℝ => t ^ 2) := convexOn_pow 2
  have hcont : ContinuousOn (fun t : ℝ => t ^ 2) (Set.Ici (0 : ℝ)) :=
    (continuous_pow 2).continuousOn
  have hmem : ∀ᵐ y ∂μ, ‖f y‖ ∈ Set.Ici (0 : ℝ) := ae_of_all _ fun y => norm_nonneg _
  have hfi : Integrable (fun y => ‖f y‖) μ := hf.norm
  have hgi : Integrable ((fun t : ℝ => t ^ 2) ∘ (fun y => ‖f y‖)) μ := hfsq
  have h := ConvexOn.map_integral_le hconv hcont isClosed_Ici hmem hfi hgi
  simpa [Function.comp] using h

/-- **The pointwise Jensen estimate for a Markov kernel**:
`‖P f x‖² ≤ P (‖f‖²) x`, i.e. `‖∫ y, f y ∂(κ x)‖² ≤ ∫ y, ‖f y‖² ∂(κ x)`.

The first factor is `norm_integral_le_integral_norm`; the second is `sq_integral_norm_le`. -/
theorem kernel_jensen (κ : Kernel α α) [IsMarkovKernel κ] (f : α → ℂ) (x : α)
    (hf : Integrable f (κ x)) (hfsq : Integrable (fun y => ‖f y‖ ^ 2) (κ x)) :
    ‖kernelIntegral κ f x‖ ^ 2 ≤ ∫ y, ‖f y‖ ^ 2 ∂(κ x) := by
  have h1 : ‖∫ y, f y ∂(κ x)‖ ≤ ∫ y, ‖f y‖ ∂(κ x) :=
    norm_integral_le_integral_norm f
  have h2 : (∫ y, ‖f y‖ ∂(κ x)) ^ 2 ≤ ∫ y, ‖f y‖ ^ 2 ∂(κ x) :=
    sq_integral_norm_le f hf hfsq
  have h3 : ‖kernelIntegral κ f x‖ ^ 2 ≤ (∫ y, ‖f y‖ ∂(κ x)) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) h1 2
  exact le_trans h3 h2

/-! ## 3. The `L²(π)` contraction under invariance -/

/-- **`L²(π)` contraction of the integral action.**  If `π` is invariant for the Markov
kernel `κ` and `f` is square-integrable against every state measure, then

`∫⁻ x, ‖P f x‖² ∂π ≤ ∫⁻ y, ‖f y‖² ∂π`.

Proof: integrate `kernel_jensen` against `π`, rewrite the inner real integral as a
`lintegral` (`ofReal_integral_eq_lintegral_ofReal`), and evaluate
`∫⁻ x, ∫⁻ y, g y ∂(κ x) ∂π` by `Measure.lintegral_bind` together with
`κ.Invariant π`. -/
theorem lintegral_kernelIntegral_sq_le (κ : Kernel α α) [IsMarkovKernel κ]
    (π : Measure α) [IsProbabilityMeasure π] (hπ : κ.Invariant π) (f : α → ℂ)
    (hf : ∀ x, Integrable f (κ x)) (hfsq : ∀ x, Integrable (fun y => ‖f y‖ ^ 2) (κ x))
    (hfm : AEMeasurable (fun y => ENNReal.ofReal (‖f y‖ ^ 2)) π) :
    ∫⁻ x, ENNReal.ofReal (‖kernelIntegral κ f x‖ ^ 2) ∂π
      ≤ ∫⁻ y, ENNReal.ofReal (‖f y‖ ^ 2) ∂π := by
  have hstep : ∀ x, ENNReal.ofReal (‖kernelIntegral κ f x‖ ^ 2)
      ≤ ∫⁻ y, ENNReal.ofReal (‖f y‖ ^ 2) ∂(κ x) := by
    intro x
    refine (ENNReal.ofReal_le_ofReal (kernel_jensen κ f x (hf x) (hfsq x))).trans_eq ?_
    exact ofReal_integral_eq_lintegral_ofReal (hfsq x) (ae_of_all _ fun y => sq_nonneg _)
  calc ∫⁻ x, ENNReal.ofReal (‖kernelIntegral κ f x‖ ^ 2) ∂π
      ≤ ∫⁻ x, ∫⁻ y, ENNReal.ofReal (‖f y‖ ^ 2) ∂(κ x) ∂π :=
        lintegral_mono hstep
    _ = ∫⁻ y, ENNReal.ofReal (‖f y‖ ^ 2) ∂(κ ∘ₘ π) :=
        (Measure.lintegral_bind (Kernel.aemeasurable κ)
          (by rw [show κ ∘ₘ π = π from hπ]; exact hfm)).symm
    _ = ∫⁻ y, ENNReal.ofReal (‖f y‖ ^ 2) ∂π := by rw [show κ ∘ₘ π = π from hπ]

/-- **Preservation of the mean**, in extended-valued form: for invariant `π` and measurable
`f`, `∫⁻ x, ∫⁻ y, f y ∂(κ x) ∂π = ∫⁻ y, f y ∂π`.

This is `Measure.lintegral_bind` read through `κ.Invariant π`. -/
theorem lintegral_kernel_eq (κ : Kernel α α) [IsMarkovKernel κ] (π : Measure α)
    (hπ : κ.Invariant π) {f : α → ℝ≥0∞} (hf : AEMeasurable f π) :
    ∫⁻ x, ∫⁻ y, f y ∂(κ x) ∂π = ∫⁻ y, f y ∂π := by
  have h := (Measure.lintegral_bind (Kernel.aemeasurable κ)
    (by rw [show κ ∘ₘ π = π from hπ]; exact hf)).symm
  rwa [show κ ∘ₘ π = π from hπ] at h

/-! ## 4. A concrete reversible kernel: the prior-refresh proposal -/

/-- **The constant proposal is reversible.**  The kernel `Kernel.const α π`, which ignores the
current state and proposes an independent draw from `π`, satisfies detailed balance for `π`:
both flows through measurable `A, B` equal `π A * π B`.

This is the exact prior-refresh primitive that `pcnl.md` Q1 builds its whole-state-space
Doeblin certificate on (before the Metropolis filter is applied). -/
theorem isReversible_const (π : Measure α) [IsProbabilityMeasure π] :
    Kernel.IsReversible (Kernel.const α π) π := by
  intro A B hA hB
  simp only [Kernel.const_apply]
  rw [lintegral_const, lintegral_const]
  simp [mul_comm]

/-- **Invariance of the constant proposal**, through Mathlib's reversibility receiver. -/
theorem invariant_const (π : Measure α) [IsProbabilityMeasure π] :
    Kernel.Invariant (Kernel.const α π) π :=
  (isReversible_const π).invariant

/-! ## 1. The integral action and `P 1 = 1` -/

/-- **The integral action** of a kernel on observables:
`P f x = ∫ y, f y ∂(κ x)`.  This is the observable orientation used throughout
`pcnl.md`; the density chain evolves by the adjoint. -/
def kernelOp (κ : Kernel α α) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : α → E) (x : α) : E :=
  ∫ y, f y ∂(κ x)

@[simp]
theorem kernelOp_apply (κ : Kernel α α) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : α → E) (x : α) :
    kernelOp κ f x = ∫ y, f y ∂(κ x) := rfl

/-- **`P 1 = 1`** for a Markov kernel: the integral action preserves the unit
observable, hence the total mass of every fiber. -/
theorem kernelOp_one {κ : Kernel α α} [IsMarkovKernel κ] :
    kernelOp (E := ℂ) κ (fun _ => 1) = fun _ => 1 := by
  funext x
  simp [kernelOp]

/-! ## 2. The pointwise Jensen estimate -/

/-- **`z ↦ ‖z‖²` is convex on `ℂ`.**  This is the convexity that the pointwise
Jensen estimate for the norm of an integral needs; it is not the composition of
two scalar convex functions, because `‖·‖` is real-valued on a complex space. -/
theorem convexOn_norm_sq : ConvexOn ℝ (Set.univ : Set ℂ) (fun z => ‖z‖ ^ 2) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb hab
  have hxy : inner ℝ x y ≤ ‖x‖ * ‖y‖ := real_inner_le_norm x y
  have h1 : ‖a • x + b • y‖ ^ 2
      = a ^ 2 * ‖x‖ ^ 2 + 2 * (a * b) * inner ℝ x y + b ^ 2 * ‖y‖ ^ 2 := by
    rw [norm_add_sq_real, real_inner_smul_left, real_inner_smul_right]
    simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg ha, abs_of_nonneg hb]
    ring
  change ‖a • x + b • y‖ ^ 2 ≤ a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2
  rw [h1]
  have h3 : 2 * (a * b) * inner ℝ x y ≤ a * b * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
    nlinarith [hxy, mul_nonneg ha hb, sq_nonneg (‖x‖ - ‖y‖),
      mul_nonneg (mul_nonneg ha hb) (sq_nonneg (‖x‖ - ‖y‖))]
  nlinarith [h3, hab, mul_nonneg ha hb]

/-- **Jensen for the norm squared of a Bochner integral** on a probability space:
`‖∫ f‖² ≤ ∫ ‖f‖²`.  This is the pointwise estimate behind the `L²` contraction of
a Markov kernel; it is stronger than `‖∫ f‖ ≤ ∫ ‖f‖` and is what the quadratic
observable needs. -/
theorem norm_integral_sq_le_integral_norm_sq {μ : Measure α} [IsProbabilityMeasure μ]
    (f : α → ℂ) (hf : Integrable f μ) (hf2 : Integrable (fun y => ‖f y‖ ^ 2) μ) :
    ‖∫ y, f y ∂μ‖ ^ 2 ≤ ∫ y, ‖f y‖ ^ 2 ∂μ := by
  have hcont : ContinuousOn (fun z : ℂ => ‖z‖ ^ 2) Set.univ :=
    (continuous_norm.pow 2).continuousOn
  have h := convexOn_norm_sq.map_integral_le hcont isClosed_univ
    (ae_of_all _ fun _ => Set.mem_univ _) hf hf2
  simpa [Function.comp] using h

/-- **The pointwise Jensen estimate for a Markov kernel**:
`‖P f x‖² ≤ P (‖f‖²) x`.  The fiber `κ x` is a probability measure, so no
normalization hypothesis is needed beyond `IsMarkovKernel`. -/
theorem kernelOp_jensen {κ : Kernel α α} [IsMarkovKernel κ] {f : α → ℂ} {x : α}
    (hf : Integrable f (κ x)) (hf2 : Integrable (fun y => ‖f y‖ ^ 2) (κ x)) :
    ‖kernelOp κ f x‖ ^ 2 ≤ kernelOp κ (fun y => ‖f y‖ ^ 2) x :=
  norm_integral_sq_le_integral_norm_sq f hf hf2

/-! ## 3. The prior-refresh benchmark `Kernel.const α π` -/

/-- The integral action of the **prior-refresh benchmark** is independent of the
current state: it integrates against `π` and redraws. -/
theorem const_kernelOp (π : Measure α) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : α → E) (x : α) :
    kernelOp (Kernel.const α π) f x = ∫ y, f y ∂π := by
  simp [kernelOp]

/-- **The prior-refresh kernel is `π`-invariant.**  This is the stationary-law
clause of P0: redrawing from a probability `π` leaves `π` unchanged. -/
theorem const_invariant (π : Measure α) [IsProbabilityMeasure π] :
    Kernel.Invariant (Kernel.const α π) π := by
  rw [Kernel.Invariant]
  change (fun _ : α => π) ∘ₘ π = π
  rw [Measure.bind_const, measure_univ, one_smul]

/-- **The prior-refresh kernel is reversible** (detailed balance) with respect to
`π`: mass flowing from `A` to `B` equals mass flowing from `B` to `A`.  For the
constant kernel both flows are `π A * π B`. -/
theorem const_reversible (π : Measure α) [IsProbabilityMeasure π] :
    Kernel.IsReversible (Kernel.const α π) π := by
  intro A B hA hB
  simp [Kernel.const_apply, lintegral_const, mul_comm]

/-- The **`L²(π)` contraction** of the prior-refresh benchmark:
`∫ ‖P f‖² dπ ≤ ∫ ‖f‖² dπ`.  The left side is constant in `x`, so this is exactly
the Jensen estimate of §2 integrated against the probability `π`. -/
theorem const_l2_contraction (π : Measure α) [IsProbabilityMeasure π] {f : α → ℂ}
    (hf : Integrable f π) (hf2 : Integrable (fun y => ‖f y‖ ^ 2) π) :
    ∫ x, ‖kernelOp (Kernel.const α π) f x‖ ^ 2 ∂π ≤ ∫ x, ‖f x‖ ^ 2 ∂π := by
  have hJ := norm_integral_sq_le_integral_norm_sq f hf hf2
  calc
    ∫ x, ‖kernelOp (Kernel.const α π) f x‖ ^ 2 ∂π
        = ‖∫ y, f y ∂π‖ ^ 2 := by
          simp [const_kernelOp, integral_const, measure_univ]
    _ ≤ ∫ y, ‖f y‖ ^ 2 ∂π := hJ

/-- The prior-refresh kernel **preserves the mean**: `∫ P f dπ = ∫ f dπ`.  This is
the observable-side form of `π`-invariance. -/
theorem const_mean_preserved (π : Measure α) [IsProbabilityMeasure π] {f : α → ℂ}
    (hf : Integrable f π) :
    ∫ x, kernelOp (Kernel.const α π) f x ∂π = ∫ x, f x ∂π := by
  simp [const_kernelOp, integral_const, measure_univ]

/-- **The adjoint/density action of the benchmark is the operator itself.**  With
`P` the integral action, the `L²(π)` pairing `∫ f · P g dπ` is symmetric: the
operator is self-adjoint for the bilinear (unconjugated) pairing, which is the form
reversibility gives on a commutative observable algebra.  Equivalently the density
action fixes the constant density `1`, which is `kernelOp_one`.  This is the P0
clause that the observable and density orientations must not be conflated: for a
reversible kernel they agree. -/
theorem const_selfAdjoint_pairing (π : Measure α) [IsProbabilityMeasure π]
    {f g : α → ℂ} (hf : Integrable f π) (hg : Integrable g π) :
    ∫ x, f x * kernelOp (Kernel.const α π) g x ∂π
      = ∫ x, g x * kernelOp (Kernel.const α π) f x ∂π := by
  simp only [const_kernelOp]
  rw [integral_mul_const, integral_mul_const, mul_comm]


/-! ## 4. The Fubini bridge and the general `L²` contraction -/

/-- **The bridge this Mathlib checkout lacks.**  `integral_bind` is absent from this version of
Mathlib (only `lintegral_bind` is provided), so the real-valued Fubini identity for a kernel
against a measure has to be assembled.  It follows from `Kernel.integral_comp` with the constant
kernel `Kernel.const Unit μ` as the outer kernel: the inner integral is over `κ`, the outer one
over `μ`, and the outer collapses because `Unit` is a singleton.

This is the identity the `Boundary` note used to say was missing; it is what lets the pointwise
Jensen estimate be integrated against an *invariant* law rather than only against the constant
benchmark kernel. -/
theorem integral_bind_of_kernel {μ : Measure α} {κ : Kernel α α} [IsSFiniteKernel κ]
    {f : α → ℝ} (hf : Integrable f (κ ∘ₘ μ)) :
    ∫ y, f y ∂(κ ∘ₘ μ) = ∫ a, ∫ y, f y ∂(κ a) ∂μ := by
  rw [Measure.comp_eq_comp_const_apply]
  rw [Kernel.integral_comp (κ := Kernel.const Unit μ) (η := κ) (a := ()) hf]
  simp

/-- A bounded observable has its integral bounded by the bound, on a probability space.  Used
twice below: once for `P f` and once for `P (‖f‖²)`, which are the two integrability obligations
of `integral_mono_ae`. -/
theorem norm_integral_le_of_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ν : Measure α} [IsProbabilityMeasure ν] {f : α → E} {C : ℝ}
    (hf : Integrable f ν) (hC : ∀ x, ‖f x‖ ≤ C) : ‖∫ x, f x ∂ν‖ ≤ C := by
  have h1 : ‖∫ x, f x ∂ν‖ ≤ ∫ x, ‖f x‖ ∂ν := norm_integral_le_integral_norm f
  have h2 : ∫ x, ‖f x‖ ∂ν ≤ C := by
    have hmono : ∫ x, ‖f x‖ ∂ν ≤ ∫ _ : α, C ∂ν :=
      integral_mono hf.norm (integrable_const C) fun x => hC x
    simpa [integral_const, Measure.real, measure_univ] using hmono
  linarith

/-- **The general `L²(π)` contraction.**  For a Markov kernel with invariant law `π` and a
bounded measurable observable, `∫ ‖P f‖² dπ ≤ ∫ ‖f‖² dπ`.  This is the clause the earlier
version of this file proved only for `Kernel.const α π`: the proof is Jensen pointwise
(`kernelOp_jensen`), monotonicity of the integral, and then `integral_bind_of_kernel` with
`π.bind κ = π`.  No reversibility, self-adjointness or spectral theorem is used — stationarity
alone suffices, which is exactly the distinction `pcnl.md` P0 insists on.

Boundedness is a real hypothesis, not bookkeeping: it supplies the integrability of `P f`,
`P (‖f‖²)` and the two parameterized integrals.  Unbounded observables need those obligations
proved separately. -/
theorem kernelOp_l2_contraction {κ : Kernel α α} [IsMarkovKernel κ] {π : Measure α}
    [IsProbabilityMeasure π] (hκ : Kernel.Invariant κ π) {f : α → ℂ}
    (hf : Measurable f) {C : ℝ} (hC : ∀ x, ‖f x‖ ≤ C) :
    ∫ a, ‖kernelOp κ f a‖ ^ 2 ∂π ≤ ∫ a, ‖f a‖ ^ 2 ∂π := by
  have hfint : ∀ a, Integrable f (κ a) := fun a =>
    Integrable.of_bound hf.aestronglyMeasurable C (Filter.Eventually.of_forall hC)
  have hnorm2meas : StronglyMeasurable fun y => ‖f y‖ ^ 2 :=
    (continuous_norm.pow 2).comp_stronglyMeasurable hf.stronglyMeasurable
  have hnorm2le : ∀ y, ‖f y‖ ^ 2 ≤ C ^ 2 := fun y =>
    pow_le_pow_left₀ (norm_nonneg _) (hC y) 2
  have hf2int : ∀ a, Integrable (fun y => ‖f y‖ ^ 2) (κ a) := fun a =>
    Integrable.of_bound hnorm2meas.aestronglyMeasurable (C ^ 2)
      (Filter.Eventually.of_forall fun y => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hnorm2le y)
  have hpt : ∀ a, ‖kernelOp κ f a‖ ^ 2 ≤ kernelOp κ (fun y => ‖f y‖ ^ 2) a :=
    fun a => kernelOp_jensen (hfint a) (hf2int a)
  have hfm : StronglyMeasurable fun a => kernelOp κ f a :=
    hf.stronglyMeasurable.integral_kernel
  have hint1 : Integrable (fun a => ‖kernelOp κ f a‖ ^ 2) π :=
    Integrable.of_bound (hfm.norm.pow 2).aestronglyMeasurable (C ^ 2)
      (Filter.Eventually.of_forall fun a => by
        have h1 : ‖kernelOp κ f a‖ ≤ C := norm_integral_le_of_bound (hfint a) hC
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) h1 2)
  have hint2 : Integrable (fun a => kernelOp κ (fun y => ‖f y‖ ^ 2) a) π :=
    Integrable.of_bound (hnorm2meas.integral_kernel).aestronglyMeasurable (C ^ 2)
      (Filter.Eventually.of_forall fun a => by
        have hmono : kernelOp κ (fun y => ‖f y‖ ^ 2) a ≤ ∫ _ : α, C ^ 2 ∂(κ a) :=
          integral_mono (hf2int a) (integrable_const _) fun y => hnorm2le y
        have hbound : kernelOp κ (fun y => ‖f y‖ ^ 2) a ≤ C ^ 2 := by
          simpa [kernelOp, integral_const, Measure.real, measure_univ] using hmono
        have hnn : (0 : ℝ) ≤ kernelOp κ (fun y => ‖f y‖ ^ 2) a :=
          integral_nonneg fun y => sq_nonneg _
        rw [Real.norm_eq_abs, abs_of_nonneg hnn]
        exact hbound)
  have hmono : ∫ a, ‖kernelOp κ f a‖ ^ 2 ∂π
      ≤ ∫ a, kernelOp κ (fun y => ‖f y‖ ^ 2) a ∂π :=
    integral_mono_ae hint1 hint2 (Filter.Eventually.of_forall hpt)
  have hf2bind : Integrable (fun y => ‖f y‖ ^ 2) (κ ∘ₘ π) :=
    Integrable.of_bound hnorm2meas.aestronglyMeasurable (C ^ 2)
      (Filter.Eventually.of_forall fun y => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hnorm2le y)
  have hbridge : ∫ a, kernelOp κ (fun y => ‖f y‖ ^ 2) a ∂π
      = ∫ y, ‖f y‖ ^ 2 ∂(κ ∘ₘ π) :=
    (integral_bind_of_kernel (μ := π) (κ := κ) hf2bind).symm
  rw [hbridge, hκ.def] at hmono
  exact hmono

/-! ## 5. Unbounded observables: the integrability obligations -/

/-- **The `L²` mass of `P f` is finite** under the same hypotheses that make the contraction
meaningful for an unbounded `f`: `f` measurable, square-integrable against `π`, and square
integrable in each fiber `κ a`.  This is the obligation the bounded version got for free from
`‖f‖ ≤ C`; without it, `∫ ‖P f‖² dπ` would be `0` by the convention on non-integrable
functions, and the contraction would be vacuous.

The proof never uses boundedness: it transfers the `lintegral` of `‖f‖²` from the invariant law
to the integrated law by `lintegral_bind`, which is exactly the Fubini step of
`integral_bind_of_kernel` at the `ℝ≥0∞` level, and finiteness comes from `f`'s integrability. -/
theorem integrable_kernelOp_norm_sq {κ : Kernel α α} [IsMarkovKernel κ]
    {π : Measure α} [IsProbabilityMeasure π] (hκ : Kernel.Invariant κ π) {f : α → ℂ}
    (hf : Measurable f)
    (hf2int : ∀ a, Integrable (fun y => ‖f y‖ ^ 2) (κ a))
    (hf2 : Integrable (fun a => ‖f a‖ ^ 2) π) :
    Integrable (fun a => kernelOp κ (fun y => ‖f y‖ ^ 2) a) π := by
  have hnsm : Measurable fun y => ‖f y‖ ^ 2 :=
    ((continuous_norm.pow 2).measurable).comp hf
  have hgm : AEStronglyMeasurable (fun a => kernelOp κ (fun y => ‖f y‖ ^ 2) a) π :=
    (hnsm.stronglyMeasurable.integral_kernel).aestronglyMeasurable
  refine ⟨hgm, ?_⟩
  rw [hasFiniteIntegral_def]
  have h1 : ∫⁻ a, ‖kernelOp κ (fun y => ‖f y‖ ^ 2) a‖ₑ ∂π
      = ∫⁻ a, ENNReal.ofReal (kernelOp κ (fun y => ‖f y‖ ^ 2) a) ∂π :=
    lintegral_congr fun a =>
      Real.enorm_of_nonneg (integral_nonneg fun y => sq_nonneg _)
  have hcongr : ∫⁻ a, ENNReal.ofReal (kernelOp κ (fun y => ‖f y‖ ^ 2) a) ∂π
      = ∫⁻ a, ∫⁻ y, ENNReal.ofReal (‖f y‖ ^ 2) ∂(κ a) ∂π := by
    refine lintegral_congr fun a => ?_
    change ENNReal.ofReal (∫ y, ‖f y‖ ^ 2 ∂(κ a))
      = ∫⁻ y, ENNReal.ofReal (‖f y‖ ^ 2) ∂(κ a)
    exact ofReal_integral_eq_lintegral_ofReal (hf2int a)
      (Eventually.of_forall fun y => sq_nonneg _)
  have hbind : ∫⁻ a, ∫⁻ y, ENNReal.ofReal (‖f y‖ ^ 2) ∂(κ a) ∂π
      = ∫⁻ y, ENNReal.ofReal (‖f y‖ ^ 2) ∂π := by
    rw [← Measure.lintegral_bind (Kernel.aemeasurable κ)
      (hnsm.ennreal_ofReal.aemeasurable), hκ.def]
  have hfin : ∫⁻ y, ENNReal.ofReal (‖f y‖ ^ 2) ∂π ≠ ⊤ := by
    rw [← ofReal_integral_eq_lintegral_ofReal hf2
      (Eventually.of_forall fun y => sq_nonneg _)]
    exact ENNReal.ofReal_ne_top
  rw [h1, hcongr, hbind]
  exact lt_top_iff_ne_top.mpr hfin

/-- **The general `L²(π)` contraction, without boundedness.**  Same conclusion as
`kernelOp_l2_contraction`, for an unbounded measurable observable that is square-integrable
against `π` and in each fiber `κ a`.  The proof is the pointwise Jensen estimate integrated
against `π`, with the `ℝ≥0∞` Fubini step transferring the tail mass to `π`.  It is the integral
form of `integrable_kernelOp_norm_sq`, and it is not vacuous: the right-hand side is finite by
`hf2`. -/
theorem kernelOp_l2_contraction_of_integrable {κ : Kernel α α} [IsMarkovKernel κ]
    {π : Measure α} [IsProbabilityMeasure π] (hκ : Kernel.Invariant κ π) {f : α → ℂ}
    (hf : Measurable f)
    (hfint : ∀ a, Integrable f (κ a))
    (hf2int : ∀ a, Integrable (fun y => ‖f y‖ ^ 2) (κ a))
    (hf2 : Integrable (fun a => ‖f a‖ ^ 2) π) :
    ∫ a, ‖kernelOp κ f a‖ ^ 2 ∂π ≤ ∫ a, ‖f a‖ ^ 2 ∂π := by
  have hpt : ∀ a, ‖kernelOp κ f a‖ ^ 2 ≤ kernelOp κ (fun y => ‖f y‖ ^ 2) a :=
    fun a => kernelOp_jensen (hfint a) (hf2int a)
  have hnsm : Measurable fun y => ‖f y‖ ^ 2 :=
    ((continuous_norm.pow 2).measurable).comp hf
  have hfm : StronglyMeasurable fun a => kernelOp κ f a :=
    hf.stronglyMeasurable.integral_kernel
  have hlsm : AEStronglyMeasurable (fun a => ‖kernelOp κ f a‖ ^ 2) π :=
    (hfm.norm.pow 2).aestronglyMeasurable
  have hlin : ∫⁻ a, ENNReal.ofReal (‖kernelOp κ f a‖ ^ 2) ∂π
      ≤ ∫⁻ a, ENNReal.ofReal (kernelOp κ (fun y => ‖f y‖ ^ 2) a) ∂π :=
    lintegral_mono fun a => ENNReal.ofReal_le_ofReal (hpt a)
  have hcongr : ∫⁻ a, ENNReal.ofReal (kernelOp κ (fun y => ‖f y‖ ^ 2) a) ∂π
      = ∫⁻ a, ∫⁻ y, ENNReal.ofReal (‖f y‖ ^ 2) ∂(κ a) ∂π := by
    refine lintegral_congr fun a => ?_
    change ENNReal.ofReal (∫ y, ‖f y‖ ^ 2 ∂(κ a))
      = ∫⁻ y, ENNReal.ofReal (‖f y‖ ^ 2) ∂(κ a)
    exact ofReal_integral_eq_lintegral_ofReal (hf2int a)
      (Eventually.of_forall fun y => sq_nonneg _)
  have hbind : ∫⁻ a, ∫⁻ y, ENNReal.ofReal (‖f y‖ ^ 2) ∂(κ a) ∂π
      = ∫⁻ y, ENNReal.ofReal (‖f y‖ ^ 2) ∂π := by
    rw [← Measure.lintegral_bind (Kernel.aemeasurable κ)
      (hnsm.ennreal_ofReal.aemeasurable), hκ.def]
  have hfin : ∫⁻ y, ENNReal.ofReal (‖f y‖ ^ 2) ∂π ≠ ⊤ := by
    rw [← ofReal_integral_eq_lintegral_ofReal hf2
      (Eventually.of_forall fun y => sq_nonneg _)]
    exact ENNReal.ofReal_ne_top
  calc ∫ a, ‖kernelOp κ f a‖ ^ 2 ∂π
      = (∫⁻ a, ENNReal.ofReal (‖kernelOp κ f a‖ ^ 2) ∂π).toReal :=
        integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun a => sq_nonneg _) hlsm
    _ ≤ (∫⁻ y, ENNReal.ofReal (‖f y‖ ^ 2) ∂π).toReal :=
        ENNReal.toReal_mono hfin (by rw [hcongr, hbind] at hlin; exact hlin)
    _ = ∫ a, ‖f a‖ ^ 2 ∂π :=
        (integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun a => sq_nonneg _)
          hnsm.aestronglyMeasurable).symm


/-! ## 6. Doeblin minorisation gives a strict `L²` contraction -/

/-- **The Doeblin minorisation contracts centred observables strictly in `L²(π)`.**

If a Markov kernel `κ` leaves `π` invariant and dominates the minorant `c • π` in
every fiber (`0 < c < 1`), then for a bounded measurable `f` with `∫ f dπ = 0`,
`‖P f‖₂ ≤ (1 − c) ‖f‖₂` in squared form.  This is the centred `L²` clause of
`pcnl.md` S1, which the independence-sampler module states but leaves to the
residual-kernel construction.

The proof builds the residual measure `ν x = κ x − c • π` (a subprobability of
mass `1 − c` by the minorisation), writes `P f x = ∫ f dν x` because the mean of
`f` vanishes, normalises `ν x` to a probability, applies Jensen there, and then
computes `∫ f dν x dπ = (1 − c) ∫ f dπ` by stationarity.  No reversibility or
spectral input is used.  The boundedness hypothesis is the same bookkeeping as in
`kernelOp_l2_contraction`: it supplies all the fiber-wise integrability.

The particular independence-sampler kernel of `PriorRefreshDoeblin` is packaged as
a `Measure`-valued function rather than a `Kernel`; this theorem is the general
statement, and instantiation there only needs that packaging. -/
theorem doeblin_l2_contraction {κ : Kernel α α} [IsMarkovKernel κ]
    {π : Measure α} [IsProbabilityMeasure π] (hκ : Kernel.Invariant κ π)
    {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1)
    (hminor : ∀ x, ENNReal.ofReal c • π ≤ κ x)
    {f : α → ℂ} (hf : Measurable f) {C : ℝ} (hC : ∀ x, ‖f x‖ ≤ C)
    (hcenter : ∫ y, f y ∂π = 0) :
    ∫ x, ‖kernelOp κ f x‖ ^ 2 ∂π ≤ (1 - c) ^ 2 * ∫ x, ‖f x‖ ^ 2 ∂π := by
  have hcpos : (0 : ℝ) < 1 - c := by linarith
  have hc0le : (0 : ℝ) ≤ c := hc0.le
  haveI hfinsmul : IsFiniteMeasure (ENNReal.ofReal c • π) := by
    constructor
    simp [Measure.smul_apply, smul_eq_mul]
  -- residual fiber measure and its mass
  set ν : α → Measure α := fun x => κ x - ENNReal.ofReal c • π with hν
  have hνfin : ∀ x, IsFiniteMeasure (ν x) := by
    intro x
    have hmass : (ν x) Set.univ ≠ ⊤ := by
      rw [hν, Measure.sub_apply MeasurableSet.univ (hminor x)]
      simp [Measure.smul_apply, smul_eq_mul]
    exact ⟨lt_top_iff_ne_top.mpr hmass⟩
  have hνmass : ∀ x, (ν x) Set.univ = ENNReal.ofReal (1 - c) := by
    intro x
    haveI := hνfin x
    rw [hν, Measure.sub_apply MeasurableSet.univ (hminor x)]
    simp only [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 hc0le]
  -- normalised residual
  set νp : α → Measure α := fun x => ENNReal.ofReal ((1 - c)⁻¹) • ν x with hνp
  have hνpmass : ∀ x, (νp x) Set.univ = 1 := by
    intro x
    rw [hνp, Measure.smul_apply, hνmass x, smul_eq_mul,
      ← ENNReal.ofReal_mul (by positivity), mul_comm ((1 - c)⁻¹) (1 - c),
      mul_inv_cancel₀ (ne_of_gt hcpos), ENNReal.ofReal_one]
  haveI hνpprob : ∀ x, IsProbabilityMeasure (νp x) := fun x => ⟨hνpmass x⟩
  -- the squared-norm weight is measurable
  have hgnorm : StronglyMeasurable fun y => ‖f y‖ ^ 2 := by
    simpa [pow_two] using (hf.norm.mul hf.norm).stronglyMeasurable
  -- integrability in the fibers
  have hfintκ : ∀ x, Integrable f (κ x) := fun x =>
    Integrable.of_bound hf.aestronglyMeasurable C (Eventually.of_forall hC)
  have hfintν : ∀ x, Integrable f (ν x) := by
    intro x
    haveI := hνfin x
    exact Integrable.of_bound hf.aestronglyMeasurable C (Eventually.of_forall hC)
  have hfintp : ∀ x, Integrable f (νp x) := fun x =>
    Integrable.of_bound hf.aestronglyMeasurable C (Eventually.of_forall hC)
  have hC2 : ∀ y, ‖‖f y‖ ^ 2‖ ≤ C ^ 2 := fun y => by
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hC y) 2
  have hgintκ : ∀ x, Integrable (fun y => ‖f y‖ ^ 2) (κ x) := fun x =>
    Integrable.of_bound hgnorm.aestronglyMeasurable (C ^ 2) (Eventually.of_forall hC2)
  have hgintν : ∀ x, Integrable (fun y => ‖f y‖ ^ 2) (ν x) := by
    intro x
    haveI := hνfin x
    exact Integrable.of_bound hgnorm.aestronglyMeasurable (C ^ 2) (Eventually.of_forall hC2)
  have hgintp : ∀ x, Integrable (fun y => ‖f y‖ ^ 2) (νp x) := fun x =>
    Integrable.of_bound hgnorm.aestronglyMeasurable (C ^ 2) (Eventually.of_forall hC2)
  -- decomposition with the centred mean removed
  have hdec : ∀ x, kernelOp κ f x = ∫ y, f y ∂(ν x) := by
    intro x
    haveI := hνfin x
    have hadd : ν x + ENNReal.ofReal c • π = κ x := by
      rw [hν]; exact Measure.sub_add_cancel_of_le (hminor x)
    calc kernelOp κ f x = ∫ y, f y ∂(κ x) := rfl
      _ = ∫ y, f y ∂(ν x + ENNReal.ofReal c • π) := by rw [hadd]
      _ = ∫ y, f y ∂(ν x) + ∫ y, f y ∂(ENNReal.ofReal c • π) :=
            integral_add_measure (hfintν x) (Integrable.of_bound hf.aestronglyMeasurable C
              (Eventually.of_forall hC))
      _ = ∫ y, f y ∂(ν x) + c * ∫ y, f y ∂π := by
            rw [integral_smul_measure, ENNReal.toReal_ofReal hc0le, Complex.real_smul]
      _ = ∫ y, f y ∂(ν x) := by rw [hcenter, mul_zero, add_zero]
  -- scaling from the residual to its normalised probability
  have hscale : ∀ x, ∫ y, f y ∂(ν x) = (1 - c) * ∫ y, f y ∂(νp x) := by
    intro x
    rw [hνp, integral_smul_measure, ENNReal.toReal_ofReal (by positivity), Complex.real_smul]
    have hne : ((1 : ℂ) - (c : ℂ)) ≠ 0 := by
      have h : ((1 : ℝ) - c) ≠ 0 := ne_of_gt hcpos
      exact_mod_cast h
    push_cast
    rw [← mul_assoc, mul_inv_cancel₀ hne, one_mul]
  -- pointwise Jensen against the normalised residual
  have hjensen : ∀ x, ‖∫ y, f y ∂(νp x)‖ ^ 2 ≤ ∫ y, ‖f y‖ ^ 2 ∂(νp x) := fun x =>
    norm_integral_sq_le_integral_norm_sq f (hfintp x) (hgintp x)
  have hpoint : ∀ x, ‖kernelOp κ f x‖ ^ 2 ≤ (1 - c) * ∫ y, ‖f y‖ ^ 2 ∂(ν x) := by
    intro x
    have h1 : kernelOp κ f x = (1 - c) * ∫ y, f y ∂(νp x) := by rw [hdec x, hscale x]
    have hnorm : ‖((1 : ℂ) - (c : ℂ))‖ = 1 - c := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hcpos]
    have hstep : ‖kernelOp κ f x‖ ^ 2 = (1 - c) ^ 2 * ‖∫ y, f y ∂(νp x)‖ ^ 2 := by
      rw [h1, norm_mul, hnorm]
      ring
    rw [hstep]
    have h2 : ∫ y, ‖f y‖ ^ 2 ∂(νp x) = (1 - c)⁻¹ * ∫ y, ‖f y‖ ^ 2 ∂(ν x) := by
      rw [hνp, integral_smul_measure, ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
    calc (1 - c) ^ 2 * ‖∫ y, f y ∂(νp x)‖ ^ 2
        ≤ (1 - c) ^ 2 * ∫ y, ‖f y‖ ^ 2 ∂(νp x) :=
          mul_le_mul_of_nonneg_left (hjensen x) (sq_nonneg _)
      _ = (1 - c) * ∫ y, ‖f y‖ ^ 2 ∂(ν x) := by
          rw [h2]
          field_simp
  -- the residual mass identity, fiber by fiber
  have hfiber : ∀ x, ∫ y, ‖f y‖ ^ 2 ∂(ν x) + c * ∫ y, ‖f y‖ ^ 2 ∂π
      = ∫ y, ‖f y‖ ^ 2 ∂(κ x) := by
    intro x
    haveI := hνfin x
    have hadd : ν x + ENNReal.ofReal c • π = κ x := by
      rw [hν]; exact Measure.sub_add_cancel_of_le (hminor x)
    calc ∫ y, ‖f y‖ ^ 2 ∂(ν x) + c * ∫ y, ‖f y‖ ^ 2 ∂π
        = ∫ y, ‖f y‖ ^ 2 ∂(ν x) + ∫ y, ‖f y‖ ^ 2 ∂(ENNReal.ofReal c • π) := by
          rw [integral_smul_measure, ENNReal.toReal_ofReal hc0le, smul_eq_mul]
      _ = ∫ y, ‖f y‖ ^ 2 ∂(ν x + ENNReal.ofReal c • π) :=
          (integral_add_measure (hgintν x) (Integrable.of_bound hgnorm.aestronglyMeasurable
            (C ^ 2) (Eventually.of_forall hC2))).symm
      _ = ∫ y, ‖f y‖ ^ 2 ∂(κ x) := by rw [hadd]
  have hgintπ : Integrable (fun y => ‖f y‖ ^ 2) π :=
    Integrable.of_bound hgnorm.aestronglyMeasurable (C ^ 2) (Eventually.of_forall hC2)
  have hpt : ∀ x, ∫ y, ‖f y‖ ^ 2 ∂(ν x)
      = ∫ y, ‖f y‖ ^ 2 ∂(κ x) - c * ∫ y, ‖f y‖ ^ 2 ∂π := by
    intro x; linarith [hfiber x]
  have hFubini : ∫ x, ∫ y, ‖f y‖ ^ 2 ∂(ν x) ∂π
      = (1 - c) * ∫ y, ‖f y‖ ^ 2 ∂π := by
    have hgκ : StronglyMeasurable fun x => ∫ y, ‖f y‖ ^ 2 ∂(κ x) :=
      hgnorm.integral_kernel
    have hmax : ∀ x, ∫ y, ‖f y‖ ^ 2 ∂(κ x) ≤ C ^ 2 := by
      intro x
      have hmono : ∫ y, ‖f y‖ ^ 2 ∂(κ x) ≤ ∫ _ : α, C ^ 2 ∂(κ x) :=
        integral_mono (hgintκ x) (integrable_const _) fun y => by
          have := hC2 y
          rwa [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)] at this
      simpa using hmono
    have hint1 : Integrable (fun x => ∫ y, ‖f y‖ ^ 2 ∂(κ x)) π :=
      Integrable.of_bound hgκ.aestronglyMeasurable (C ^ 2)
        (Eventually.of_forall fun x => by
          have hnn : (0 : ℝ) ≤ ∫ y, ‖f y‖ ^ 2 ∂(κ x) := integral_nonneg fun y => sq_nonneg _
          rw [Real.norm_eq_abs, abs_of_nonneg hnn]
          exact hmax x)
    have hint2 : Integrable (fun x => c * ∫ y, ‖f y‖ ^ 2 ∂π) π := integrable_const _
    have hbind : Integrable (fun y => ‖f y‖ ^ 2) (κ ∘ₘ π) :=
      Integrable.of_bound hgnorm.aestronglyMeasurable (C ^ 2) (Eventually.of_forall hC2)
    calc ∫ x, ∫ y, ‖f y‖ ^ 2 ∂(ν x) ∂π
        = ∫ x, (∫ y, ‖f y‖ ^ 2 ∂(κ x) - c * ∫ y, ‖f y‖ ^ 2 ∂π) ∂π :=
          integral_congr_ae (Eventually.of_forall hpt)
      _ = ∫ x, ∫ y, ‖f y‖ ^ 2 ∂(κ x) ∂π - ∫ x, c * ∫ y, ‖f y‖ ^ 2 ∂π ∂π :=
          integral_sub hint1 hint2
      _ = ∫ y, ‖f y‖ ^ 2 ∂π - c * ∫ y, ‖f y‖ ^ 2 ∂π := by
          rw [← integral_bind_of_kernel hbind, hκ.def, integral_const_mul, integral_const,
            Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
      _ = (1 - c) * ∫ y, ‖f y‖ ^ 2 ∂π := by ring
  -- final assembly
  have hleft : Integrable (fun x => ‖kernelOp κ f x‖ ^ 2) π :=
    Integrable.of_bound (by
        have hfm : StronglyMeasurable fun x => kernelOp κ f x :=
          hf.stronglyMeasurable.integral_kernel
        simpa [pow_two] using (hfm.norm.mul hfm.norm).aestronglyMeasurable)
      (C ^ 2) (Eventually.of_forall fun x => by
        have h1 : ‖kernelOp κ f x‖ ≤ C := norm_integral_le_of_bound (hfintκ x) hC
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) h1 2)
  have hνmeas : AEStronglyMeasurable (fun x => ∫ y, ‖f y‖ ^ 2 ∂(ν x)) π := by
    have hgκ : StronglyMeasurable fun x => ∫ y, ‖f y‖ ^ 2 ∂(κ x) := hgnorm.integral_kernel
    have hsub : AEStronglyMeasurable
        ((fun x => ∫ y, ‖f y‖ ^ 2 ∂(κ x)) - fun _ => c * ∫ y, ‖f y‖ ^ 2 ∂π) π :=
      hgκ.aestronglyMeasurable.sub aestronglyMeasurable_const
    refine hsub.congr (Eventually.of_forall fun x => ?_)
    simp only [Pi.sub_apply]
    linarith [hpt x]
  have hright : Integrable (fun x => (1 - c) * ∫ y, ‖f y‖ ^ 2 ∂(ν x)) π := by
    have hb : ∀ x, ∫ y, ‖f y‖ ^ 2 ∂(ν x) ≤ (1 - c) * C ^ 2 := by
      intro x
      haveI := hνfin x
      have hmono : ∫ y, ‖f y‖ ^ 2 ∂(ν x) ≤ ∫ _ : α, C ^ 2 ∂(ν x) :=
        integral_mono (hgintν x) (integrable_const _) fun y => by
          have := hC2 y
          rwa [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)] at this
      calc ∫ y, ‖f y‖ ^ 2 ∂(ν x) ≤ ∫ _ : α, C ^ 2 ∂(ν x) := hmono
        _ = (1 - c) * C ^ 2 := by
            rw [integral_const, smul_eq_mul, Measure.real, hνmass x,
              ENNReal.toReal_ofReal (by linarith)]
    have hI := Integrable.of_bound (hνmeas.const_mul (1 - c)) ((1 - c) * ((1 - c) * C ^ 2))
      (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs,
          abs_of_nonneg (mul_nonneg (by linarith) (integral_nonneg fun y => sq_nonneg _))]
        exact mul_le_mul_of_nonneg_left (hb x) (by linarith))
    simpa [mul_assoc] using hI
  calc ∫ x, ‖kernelOp κ f x‖ ^ 2 ∂π
      ≤ ∫ x, (1 - c) * ∫ y, ‖f y‖ ^ 2 ∂(ν x) ∂π :=
        integral_mono_ae hleft hright (Eventually.of_forall hpoint)
    _ = (1 - c) * ∫ x, ∫ y, ‖f y‖ ^ 2 ∂(ν x) ∂π := integral_const_mul (1 - c) _
    _ = (1 - c) * ((1 - c) * ∫ y, ‖f y‖ ^ 2 ∂π) := by rw [hFubini]
    _ = (1 - c) ^ 2 * ∫ y, ‖f y‖ ^ 2 ∂π := by ring

/-! ## 7. A.e. minorisation: the contraction after a null-set repair -/

/-- **The Doeblin `L²` contraction from an a.e. minorisation.**

The fibrewise hypothesis `c • π ≤ κ x` of `doeblin_l2_contraction` need only hold `π`-almost
everywhere.  The bad set `{x | ¬ c • π ≤ κ x}` is contained in a measurable `π`-null set `T`
(`exists_measurable_superset_of_null`); replacing the kernel by `π` on `T` gives a Markov
kernel `κ'` that is `π`-a.e. equal to `κ`, minorises `c • π` at *every* point (on `T` it *is*
`π`), and remains `π`-invariant because `T` is null.  The pointwise theorem therefore applies
to `κ'`, and since `T` is null the observables' `L²` norms agree a.e., so the bound transfers
back to `κ`.

This is the form an independence sampler supplies: its minorant holds only off `{L = 0}`, a
set the target `Z^{-1} L μ0` does not charge. -/
theorem doeblin_l2_contraction_ae {κ : Kernel α α} [IsMarkovKernel κ]
    {π : Measure α} [IsProbabilityMeasure π] (hκ : Kernel.Invariant κ π)
    {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1)
    (hminor : ∀ᵐ x ∂π, ENNReal.ofReal c • π ≤ κ x)
    {f : α → ℂ} (hf : Measurable f) {C : ℝ} (hC : ∀ x, ‖f x‖ ≤ C)
    (hcenter : ∫ y, f y ∂π = 0) :
    ∫ x, ‖kernelOp κ f x‖ ^ 2 ∂π ≤ (1 - c) ^ 2 * ∫ x, ‖f x‖ ^ 2 ∂π := by
  classical
  -- a measurable null set containing the bad set
  obtain ⟨T, hTsub, hTmeas, hTnull⟩ :=
    exists_measurable_superset_of_null (ae_iff.mp hminor)
  have hTae : ∀ᵐ x ∂π, x ∉ T := by
    have h : Tᶜ ∈ ae π := by
      rw [compl_mem_ae_iff]
      exact hTnull
    exact h
  have hminorT : ∀ x ∉ T, ENNReal.ofReal c • π ≤ κ x := fun x hx =>
    of_not_not fun h => hx (hTsub h)
  -- the repaired kernel: `π` on the null set, `κ` elsewhere
  set κ' : Kernel α α :=
    { toFun := fun x => if x ∈ T then π else κ x
      measurable' := Measurable.ite hTmeas measurable_const (Kernel.measurable κ) }
  have hκ'apply : ∀ x, κ' x = if x ∈ T then π else κ x := fun _ => rfl
  have hκ'ae : ⇑κ' =ᵐ[π] ⇑κ := by
    filter_upwards [hTae] with x hx
    rw [hκ'apply, if_neg hx]
  haveI : IsMarkovKernel κ' := ⟨fun x => by
    rw [hκ'apply]
    by_cases h : x ∈ T
    · rw [if_pos h]; infer_instance
    · rw [if_neg h]; infer_instance⟩
  have hκ'inv : Kernel.Invariant κ' π := by
    rw [Kernel.Invariant]
    refine Measure.ext fun s hs => ?_
    have hfun : (fun x => κ' x s) =ᵐ[π] fun x => κ x s :=
      hκ'ae.mono fun x hx => by simp only [hx]
    calc (κ' ∘ₘ π) s = ∫⁻ x, κ' x s ∂π := Measure.bind_apply hs (Kernel.aemeasurable κ')
      _ = ∫⁻ x, κ x s ∂π := lintegral_congr_ae hfun
      _ = (κ ∘ₘ π) s := (Measure.bind_apply hs (Kernel.aemeasurable κ)).symm
      _ = π s := by rw [hκ]
  have hminor' : ∀ x, ENNReal.ofReal c • π ≤ κ' x := by
    intro x
    rw [hκ'apply]
    by_cases h : x ∈ T
    · rw [if_pos h]
      refine Measure.le_iff.mpr fun s _ => ?_
      rw [Measure.smul_apply, smul_eq_mul]
      calc ENNReal.ofReal c * π s ≤ 1 * π s :=
            mul_le_mul' (ENNReal.ofReal_le_one.mpr hc1.le) le_rfl
        _ = π s := one_mul _
    · rw [if_neg h]
      exact hminorT x h
  refine le_trans (le_of_eq ?_) (doeblin_l2_contraction (κ := κ') hκ'inv hc0 hc1
    hminor' hf hC hcenter)
  refine integral_congr_ae ?_
  filter_upwards [hTae] with x hx
  simp only [kernelOp]
  rw [hκ'apply, if_neg hx]

end BookProof.MCMC
