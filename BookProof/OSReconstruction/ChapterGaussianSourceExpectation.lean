import Mathlib
import Mathlib.Probability.Distributions.Gaussian.Real
import BookProof.ChapterExternalSourceLimitOrder

/-!
# Chapter GaussianSourceExpectation — H6 Route B at the measure level

`ChapterExternalSourceLimitOrder` proves the non-commuting limit order of the finite-volume
benchmark magnetization `m_V(J) = v·(VJ)/(1+VJ)`.  This chapter lifts that benchmark from a
number to an expectation: `sourceGaussian V J v σ` is the Gaussian whose mean is `m_V(J)`, so
its expectation is exactly the benchmark value and inherits both limit orders.

This is a measure-valued benchmark, not the physical Higgs/φ⁴ expectation in infinite volume.
No conditional prior refinement, nested-Fock lift or phase-disintegration match is claimed.
-/

noncomputable section

namespace BookProof.GaussianSourceExpectation

open MeasureTheory ProbabilityTheory Filter Topology
open BookProof.ExternalSourceLimitOrder

/-- The Gaussian whose mean is the finite-volume benchmark magnetization at source `J`. -/
def sourceGaussian (V : ℕ) (J v : ℝ) (σ : NNReal) : Measure ℝ :=
  gaussianReal (finiteMagnet V J v) σ

/-- Its expectation is exactly the benchmark magnetization. -/
theorem sourceGaussian_expectation (V : ℕ) (J v : ℝ) (σ : NNReal) :
    (∫ x : ℝ, x ∂sourceGaussian V J v σ) = finiteMagnet V J v := by
  simp [sourceGaussian]

/-- At fixed positive source, the Gaussian expectation tends to `v` as the volume grows. -/
theorem sourceGaussian_tendsto_volume {J v : ℝ} (hJ : 0 < J) (σ : NNReal) :
    Tendsto (fun V : ℕ => ∫ x : ℝ, x ∂sourceGaussian V J v σ) atTop (𝓝 v) := by
  simpa [sourceGaussian] using (tendsto_finiteMagnet_atTop (v := v) hJ)

/-- At fixed volume, the Gaussian expectation tends to zero as the source is removed. -/
theorem sourceGaussian_tendsto_source (V : ℕ) (v : ℝ) (σ : NNReal) :
    Tendsto (fun J : ℝ => ∫ x : ℝ, x ∂sourceGaussian V J v σ) (𝓝[>] 0) (𝓝 0) := by
  simpa [sourceGaussian] using (tendsto_finiteMagnet_nhdsWithin_zero V v)

/-- The two limit orders disagree at the level of Gaussian expectations. -/
theorem sourceGaussian_limit_order_noncommute {v : ℝ} (hv : v ≠ 0) (σ : NNReal) :
    (∀ J : ℝ, 0 < J →
      Tendsto (fun V : ℕ => ∫ x : ℝ, x ∂sourceGaussian V J v σ) atTop (𝓝 v)) ∧
      (∀ V : ℕ,
        Tendsto (fun J : ℝ => ∫ x : ℝ, x ∂sourceGaussian V J v σ) (𝓝[>] 0) (𝓝 0)) ∧
        (0 : ℝ) ≠ v := by
  exact ⟨fun J hJ => sourceGaussian_tendsto_volume hJ σ,
    fun V => sourceGaussian_tendsto_source V v σ, hv.symm⟩

/-- The benchmark bounds lift to the Gaussian expectation, since its mean is exactly the
    benchmark magnetization. -/
theorem sourceGaussian_expectation_nonneg {V : ℕ} {J v : ℝ} (hJ : 0 ≤ J) (hv : 0 ≤ v)
    (σ : NNReal) :
    0 ≤ ∫ x : ℝ, x ∂sourceGaussian V J v σ := by
  rw [sourceGaussian_expectation]
  exact finiteMagnet_nonneg hJ hv

/-- The Gaussian expectation never exceeds the shift `v`. -/
theorem sourceGaussian_expectation_le_v {V : ℕ} {J v : ℝ} (hJ : 0 ≤ J) (hv : 0 ≤ v)
    (σ : NNReal) :
    (∫ x : ℝ, x ∂sourceGaussian V J v σ) ≤ v := by
  rw [sourceGaussian_expectation]
  exact finiteMagnet_le_v hJ hv

/-- The Gaussian expectation is monotone in the volume parameter. -/
theorem sourceGaussian_expectation_mono_V {J v : ℝ} (hJ : 0 ≤ J) (hv : 0 ≤ v)
    (σ : NNReal) :
    Monotone (fun V : ℕ => ∫ x : ℝ, x ∂sourceGaussian V J v σ) := by
  intro V₁ V₂ hV
  change (∫ x : ℝ, x ∂sourceGaussian V₁ J v σ) ≤ (∫ x : ℝ, x ∂sourceGaussian V₂ J v σ)
  rw [sourceGaussian_expectation, sourceGaussian_expectation]
  exact finiteMagnet_mono_V hJ hv hV

/-- The Gaussian expectation is monotone in the source on the nonnegative half-line. -/
theorem sourceGaussian_expectation_mono_J (V : ℕ) {v : ℝ} (hv : 0 ≤ v) (σ : NNReal) :
    MonotoneOn (fun J : ℝ => ∫ x : ℝ, x ∂sourceGaussian V J v σ) (Set.Ici 0) := by
  intro J₁ hJ₁ J₂ hJ₂ hle
  change (∫ x : ℝ, x ∂sourceGaussian V J₁ v σ) ≤ (∫ x : ℝ, x ∂sourceGaussian V J₂ v σ)
  rw [sourceGaussian_expectation, sourceGaussian_expectation]
  exact finiteMagnet_mono_J V hv hJ₁ hJ₂ hle

/-- The Gaussian expectation is strictly below `v` at positive source. -/
theorem sourceGaussian_expectation_lt_v {V : ℕ} {J v : ℝ} (hJ : 0 < J) (hv : 0 < v)
    (σ : NNReal) :
    (∫ x : ℝ, x ∂sourceGaussian V J v σ) < v := by
  rw [sourceGaussian_expectation]
  exact finiteMagnet_lt_v hJ hv

/-- The Gaussian expectation is monotone in the shift parameter. -/
theorem sourceGaussian_expectation_mono_v {V : ℕ} {J : ℝ} (hJ : 0 ≤ J)
    {v₁ v₂ : ℝ} (hv : v₁ ≤ v₂) (σ : NNReal) :
    (∫ x : ℝ, x ∂sourceGaussian V J v₁ σ) ≤
      (∫ x : ℝ, x ∂sourceGaussian V J v₂ σ) := by
  rw [sourceGaussian_expectation, sourceGaussian_expectation]
  exact finiteMagnet_mono_v hJ hv

end BookProof.GaussianSourceExpectation
