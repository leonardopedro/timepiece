import Mathlib
import BookProof.MCMC.SatisficingTarget
import BookProof.MCMC.KernelContract

/-!
# Chapter PriorRefreshDoeblin — the prior-refresh independence sampler's Doeblin minorisation

This is packet **S1** (first module) of `pcnl.md`'s active S0–S6 work order, executing Q1 of
the programme.  The sharp-Gibbs wall measured in R13 (`e^{−O(10^4)}` minorisation constants in
57k dimensions) is a statement about a *likelihood-dominated* target.  This chapter proves the
one global certificate that needs no spectral analysis at all: an **independence MH** move that
proposes from the prior has a Doeblin coefficient `Z/M` for every target whose density is
bounded away from `∞` by `M`.

## Setting

`μ0` is a probability prior, `L : Ω → ℝ` a nonnegative measurable likelihood with `0 ≤ L ≤ M`,
and the target is `π = Z⁻¹ L μ0` with `Z = ∫ L dμ0`.  The independence step proposes `y ∼ μ0`
and accepts with `min 1 (L y / L x)`; its accepted part is `indKernel μ0 L x`, and adding the
rejection atom at `x` gives `indStep`.

## Contents

* **§1, the kernel** — `indAccept`, `indKernel`, `indStep`, and `indKernel_univ_le_one`;
* **§2, the minorisation** — **`indKernel_ge_density`** (`(1/M) • (L μ0) ≤ K(x,·)`), and its
  normalised form **`indKernel_minorant`**: `(Z/M) • π ≤ K(x,·)` for every `x` with
  `0 < L x ≤ M`.  The plan's hypothesis set `{L > 0}` is exactly `hxpos`; no other condition on
  the start point enters.  **`indStep_minorant`** carries the same constant through the
  rejection atom, and **`mixture_minorant`** gives `c_ω = ω Z/M` for
  `K_ω = (1−ω) K_local + ω K_ind`;
* **§3, the Doeblin consequence** — `priorTarget_univ`, `indStep_univ`, and the set-level
  contraction **`indStep_tv_bound`**: for every measurable `A`,
  `|K(x,A) − π(A)| ≤ 1 − Z/M`;
* **§2b–§2c, the kernel and its stationarity** — the sampler as a Markov `Kernel`
  (`indStepKernel`, fibers `indStep`), and **`indStepKernel_invariant`**: `π.bind K = π`.  The
  proof is a detailed-balance telescoping — `ofReal_mul_indAccept`
  (`L x · min 1 (L y / L x) = min (L x) (L y)`, valid also at `L x = 0`) makes the accepted
  flow into `A` the symmetric `∫_{y∈A} L y · K_ind(y, Ω)`, which cancels the rejection flow
  `∫_{x∈A} (L x − L x · K_ind(x, Ω))` in `lintegral_indStep`.  Stationarity needs no bound on
  `L` and no positivity of `Z`, because `Z` is never cancelled;
* **§5, the centred `L²(π)` contraction** — **`indStepKernel_l2_contraction`**: for a centred
  bounded observable, `‖P f‖₂ ≤ (1 − Z/M)‖f‖₂` on `L²(π)`, via the a.e. minorisation and
  `BookProof.MCMC.doeblin_l2_contraction_ae`;
* **§6, the mixture** — `mixtureStepKernel`: the local/independence mixture `K_ω` as a `Kernel`
  (two `withDensity` kernels and `Kernel.add`, so the measurability field is automatic), its
  fibers (`mixtureStepKernel_apply`, the measure-level `mixtureKernel`), Markovness for `ω ≤ 1`,
  stationarity from the two factors, the a.e. minorant `ω Z/M`, and the resulting contraction
  **`mixtureStepKernel_l2_contraction`** at `1 − ω Z/M`;
* **§7, a numeric instantiation** — `Ω = Bool` with the uniform prior and likelihood `1, 2`
  (`priorZ_stickyPrior` gives `Z = 3/2`), local kernel `Kernel.id`, mixture weight `ω = 1/2`:
  `stickyMixture_apply` reads `K_ω` as the sticky independence sampler and
  `stickyMixture_contraction` gives the concrete rate `(5/8)²` per step (`ω Z/M = 3/8`);
* **§4, the S0 bridge** — `minorant_coefficient_pos`, recording that with S0's lower bound
  `Z ≥ P₀(A) e^{−b}` the coefficient `Z/M` is the same number that S0 certifies positive;
  `coefficient_le_one` (`Z/M ≤ 1`) and **`coefficient_le_of_ceiling_le`**: if the likelihood
  ceiling is at most `C`, the coefficient is at least `Z/C`.  With an `O(1)` plateau
  `C = O(1)` this is `Z/O(1)`, rather than the sharp-Gibbs `e^{−O(10^4)}` collapse.

## Scope

`B` (boundary): this is the *independence-sampler* certificate.  It says nothing about the
local pCN proposal's own gap; it is the reference/fallback kernel, as the plan states.  The
accepted-part kernel is a subprobability; `indStep` is the probability kernel.  The target
needs `0 < Z < ∞` (proved from the hypotheses here), and the minorisation is stated for starts
with `L x > 0` exactly as Q1 requires.

`U` (elsewhere): the **centred `L²(π)` form** of the contraction is
`BookProof.MCMC.doeblin_l2_contraction` in [KernelContract.lean](KernelContract.lean).  For a
Markov `Kernel` with invariant `π` and fiberwise minorant `c • π`, a centred bounded observable
satisfies `∫ ‖P f‖² dπ ≤ (1 − c)² ∫ ‖f‖² dπ`, which is `‖P f‖₂ ≤ (1 − c)‖f‖₂`; the proof is the
residual-measure decomposition `κ x = c • π + ν x` with `ν x` normalised to a probability.  Its
a.e. form `doeblin_l2_contraction_ae` needs the minorant only `π`-a.e.; the repair replaces the
kernel by `π` on a measurable null superset of the bad set, which is Markov, pointwise
minorising, and still invariant, and the null set does not change the `L²` norms.  That is the
theorem `indStepKernel_l2_contraction` instantiates with `c = Z/M`.  The only extra hypothesis is
`Z/M < 1` (`Z < M`), the non-degeneracy that the likelihood is not `π`-a.e. at its ceiling; when
it fails the target is the prior and the step is the constant kernel at `μ0`, so centred
observables are killed and the bound is trivial.  The set-level total-variation contraction
`indStep_tv_bound` remains available without that hypothesis for starts with `0 < L x`.
-/

namespace BookProof.MCMC.PriorRefreshDoeblin

open MeasureTheory

variable {Ω : Type*} [MeasurableSpace Ω]

/-! ## §1. The independence MH kernel -/

/-- The independence-MH acceptance probability `min 1 (L y / L x)`. -/
noncomputable def indAccept (L : Ω → ℝ) (x y : Ω) : ℝ := min 1 (L y / L x)

/-- The **accepted** part of the independence step: the prior `μ0` weighted by the acceptance
probability.  This is a subprobability whose missing mass is the rejection atom. -/
noncomputable def indKernel (μ0 : Measure Ω) (L : Ω → ℝ) (x : Ω) : Measure Ω :=
  μ0.withDensity fun y => ENNReal.ofReal (indAccept L x y)

/-- The independence step with its rejection atom: accepted moves plus `(1 − K(x,·)(Ω)) δ_x`. -/
noncomputable def indStep (μ0 : Measure Ω) (L : Ω → ℝ) (x : Ω) : Measure Ω :=
  indKernel μ0 L x
    + (1 - indKernel μ0 L x Set.univ) • Measure.dirac x

/-- The unnormalised target mass `Z = ∫ L dμ0`. -/
noncomputable def priorZ (μ0 : Measure Ω) (L : Ω → ℝ) : ENNReal :=
  ∫⁻ y, ENNReal.ofReal (L y) ∂μ0

/-- The normalised prior-refresh target `π = Z⁻¹ L μ0`. -/
noncomputable def priorTarget (μ0 : Measure Ω) (L : Ω → ℝ) : Measure Ω :=
  (priorZ μ0 L)⁻¹ • μ0.withDensity (fun y => ENNReal.ofReal (L y))

/-- The accepted part has mass at most one (the acceptance is at most one). -/
theorem indKernel_univ_le_one (μ0 : Measure Ω) [IsProbabilityMeasure μ0] (L : Ω → ℝ)
    (x : Ω) : indKernel μ0 L x Set.univ ≤ 1 := by
  unfold indKernel
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  calc ∫⁻ y, ENNReal.ofReal (indAccept L x y) ∂μ0
      ≤ ∫⁻ _y, (1 : ENNReal) ∂μ0 := by
        refine lintegral_mono fun y => ?_
        unfold indAccept
        exact ENNReal.ofReal_le_one.mpr (min_le_left _ _)
    _ = 1 := by rw [lintegral_one, measure_univ]

/-! ## §2. The minorisation -/

/-- **The density-level minorisation.**  If `0 < L x ≤ M` and `0 ≤ L ≤ M`, the accepted part
of the independence step dominates `(1/M) · (L μ0)`. -/
theorem indKernel_ge_density {μ0 : Measure Ω} {L : Ω → ℝ} {M : ℝ} (hM : 0 < M)
    (hLmeas : Measurable L) (hLnn : ∀ y, 0 ≤ L y) (hLbdd : ∀ y, L y ≤ M) {x : Ω}
    (hxpos : 0 < L x) (hxM : L x ≤ M) :
    ENNReal.ofReal M⁻¹ • μ0.withDensity (fun y => ENNReal.ofReal (L y))
      ≤ indKernel μ0 L x := by
  have hpt : ∀ y, ENNReal.ofReal (M⁻¹ * L y) ≤ ENNReal.ofReal (indAccept L x y) := by
    intro y
    refine ENNReal.ofReal_le_ofReal ?_
    have hy : 0 ≤ L y := hLnn y
    have h1 : M⁻¹ * L y ≤ 1 := by
      have : L y / M ≤ 1 := (div_le_one hM).mpr (hLbdd y)
      simpa [div_eq_inv_mul] using this
    have h2 : M⁻¹ * L y ≤ L y / L x := by
      have hMx : M⁻¹ ≤ (L x)⁻¹ := (inv_le_inv₀ hM hxpos).mpr hxM
      calc M⁻¹ * L y ≤ (L x)⁻¹ * L y := by gcongr
        _ = L y / L x := by rw [div_eq_inv_mul]
    exact le_min h1 h2
  have hwith : μ0.withDensity (fun y => ENNReal.ofReal (M⁻¹ * L y))
      ≤ indKernel μ0 L x := by
    unfold indKernel
    exact withDensity_mono (Filter.Eventually.of_forall hpt)
  have hfun : (fun y => ENNReal.ofReal (M⁻¹ * L y))
      = (fun y => ENNReal.ofReal M⁻¹ * ENNReal.ofReal (L y)) := by
    funext y
    rw [ENNReal.ofReal_mul (inv_nonneg.mpr hM.le)]
  have hsmul : μ0.withDensity (fun y => ENNReal.ofReal M⁻¹ * ENNReal.ofReal (L y))
      = ENNReal.ofReal M⁻¹ • μ0.withDensity (fun y => ENNReal.ofReal (L y)) := by
    simpa [Pi.smul_apply, smul_eq_mul] using
      (withDensity_smul (μ := μ0) (ENNReal.ofReal M⁻¹)
        (f := fun y => ENNReal.ofReal (L y)) (ENNReal.measurable_ofReal.comp hLmeas))
  rwa [hfun, hsmul] at hwith

/-- **The normalised minorisation `K_ind(x,·) ≥ (Z/M) π(·)`.**  The coefficient is `Z/M`, and
the only condition on the start is `0 < L x ≤ M` (the plan's `{L > 0}`). -/
theorem indKernel_minorant {μ0 : Measure Ω} {L : Ω → ℝ} {M : ℝ} (hM : 0 < M)
    (hLmeas : Measurable L) (hLnn : ∀ y, 0 ≤ L y) (hLbdd : ∀ y, L y ≤ M)
    (hZ0 : priorZ μ0 L ≠ 0) (hZtop : priorZ μ0 L ≠ ⊤) {x : Ω} (hxpos : 0 < L x)
    (hxM : L x ≤ M) :
    (priorZ μ0 L * ENNReal.ofReal M⁻¹) • priorTarget μ0 L ≤ indKernel μ0 L x := by
  have hbase := indKernel_ge_density (μ0 := μ0) hM hLmeas hLnn hLbdd hxpos hxM
  have hun : μ0.withDensity (fun y => ENNReal.ofReal (L y))
      = priorZ μ0 L • priorTarget μ0 L := by
    unfold priorTarget
    rw [smul_smul, ENNReal.mul_inv_cancel hZ0 hZtop, one_smul]
  rw [hun, smul_smul] at hbase
  simpa [mul_comm] using hbase

/-- **The same constant through the rejection atom**: the probability step dominates
`(Z/M) π`. -/
theorem indStep_minorant {μ0 : Measure Ω} {L : Ω → ℝ} {M : ℝ} (hM : 0 < M)
    (hLmeas : Measurable L) (hLnn : ∀ y, 0 ≤ L y) (hLbdd : ∀ y, L y ≤ M)
    (hZ0 : priorZ μ0 L ≠ 0) (hZtop : priorZ μ0 L ≠ ⊤) {x : Ω} (hxpos : 0 < L x)
    (hxM : L x ≤ M) :
    (priorZ μ0 L * ENNReal.ofReal M⁻¹) • priorTarget μ0 L ≤ indStep μ0 L x := by
  refine le_trans
    (indKernel_minorant (μ0 := μ0) hM hLmeas hLnn hLbdd hZ0 hZtop hxpos hxM) ?_
  unfold indStep
  exact Measure.le_add_right le_rfl

/-- **The target charges only `{L > 0}`.**  `π = Z⁻¹ L μ0` puts no mass where the likelihood
vanishes, so every a.e. statement about the step may assume `L x > 0`. -/
theorem priorTarget_ae_pos {μ0 : Measure Ω} [IsProbabilityMeasure μ0] {L : Ω → ℝ}
    (hLmeas : Measurable L) (hLnn : ∀ y, 0 ≤ L y) :
    ∀ᵐ x ∂(priorTarget μ0 L), 0 < L x := by
  rw [ae_iff]
  have hsmeas : MeasurableSet {x : Ω | ¬ 0 < L x} := (hLmeas measurableSet_Ioi).compl
  have hzero : ∫⁻ y in {x : Ω | ¬ 0 < L x}, ENNReal.ofReal (L y) ∂μ0 = 0 := by
    calc ∫⁻ y in {x : Ω | ¬ 0 < L x}, ENNReal.ofReal (L y) ∂μ0
        = ∫⁻ y in {x : Ω | ¬ 0 < L x}, (0 : ENNReal) ∂μ0 :=
          setLIntegral_congr_fun hsmeas fun y hy => by
            have h0 : L y = 0 := le_antisymm (le_of_not_gt hy) (hLnn y)
            simp [h0]
      _ = 0 := by simp
  rw [priorTarget, Measure.smul_apply, smul_eq_mul, withDensity_apply _ hsmeas, hzero, mul_zero]

/-- **The minorisation holds a.e.**  `indStep` dominates `(Z/M) π` at every start with
`0 < L x`, and the target only sees such starts (`priorTarget_ae_pos`), so the Doeblin
hypothesis is available in the a.e. form an independence sampler can actually supply. -/
theorem indStep_minorant_ae {μ0 : Measure Ω} [IsProbabilityMeasure μ0]
    [MeasurableSingletonClass Ω] {L : Ω → ℝ} {M : ℝ} (hM : 0 < M) (hLmeas : Measurable L)
    (hLnn : ∀ y, 0 ≤ L y) (hLbdd : ∀ y, L y ≤ M) (hZ0 : priorZ μ0 L ≠ 0)
    (hZtop : priorZ μ0 L ≠ ⊤) :
    ∀ᵐ x ∂(priorTarget μ0 L),
      (priorZ μ0 L * ENNReal.ofReal M⁻¹) • priorTarget μ0 L ≤ indStep μ0 L x := by
  filter_upwards [priorTarget_ae_pos hLmeas hLnn] with x hx
  exact indStep_minorant hM hLmeas hLnn hLbdd hZ0 hZtop hx (hLbdd x)

/-! ### The mixture with a local kernel -/

/-- `K_ω = (1−ω) K_local + ω K_ind`, the proposed mixture of Q1. -/
noncomputable def mixtureKernel (ω : ENNReal) (Klocal Kind : Measure Ω) : Measure Ω :=
  (1 - ω) • Klocal + ω • Kind

/-- **Mixture coefficient `c_ω = ω Z/M`**: the local kernel contributes no minorisation, so the
mixture inherits `ω` times the independence coefficient. -/
theorem mixture_minorant {μ0 : Measure Ω} {L : Ω → ℝ} {M : ℝ} {ω : ENNReal} (hM : 0 < M)
    (hLmeas : Measurable L) (hLnn : ∀ y, 0 ≤ L y) (hLbdd : ∀ y, L y ≤ M)
    (hZ0 : priorZ μ0 L ≠ 0) (hZtop : priorZ μ0 L ≠ ⊤) {x : Ω} (hxpos : 0 < L x)
    (hxM : L x ≤ M) (Klocal : Measure Ω) :
    (ω * (priorZ μ0 L * ENNReal.ofReal M⁻¹)) • priorTarget μ0 L
      ≤ mixtureKernel ω Klocal (indKernel μ0 L x) := by
  have hind := indKernel_minorant (μ0 := μ0) hM hLmeas hLnn hLbdd hZ0 hZtop hxpos hxM
  have h1 : (ω * (priorZ μ0 L * ENNReal.ofReal M⁻¹)) • priorTarget μ0 L
      ≤ ω • indKernel μ0 L x := by
    rw [← smul_smul]
    refine Measure.le_iff'.mpr fun s => ?_
    rw [Measure.smul_apply, Measure.smul_apply, smul_eq_mul, smul_eq_mul]
    exact mul_le_mul_right ((Measure.le_iff'.mp hind) s) ω
  refine le_trans h1 ?_
  unfold mixtureKernel
  exact Measure.le_add_left le_rfl

/-! ## §3. The probability normalisation and the set-level contraction -/

/-- The normalised target is a probability measure when `0 < Z < ∞`. -/
theorem priorTarget_univ {μ0 : Measure Ω} {L : Ω → ℝ} (hZ0 : priorZ μ0 L ≠ 0)
    (hZtop : priorZ μ0 L ≠ ⊤) : priorTarget μ0 L Set.univ = 1 := by
  unfold priorTarget
  rw [Measure.smul_apply, withDensity_apply _ MeasurableSet.univ]
  simp only [Measure.restrict_univ]
  change (priorZ μ0 L)⁻¹ * priorZ μ0 L = 1
  rw [ENNReal.inv_mul_cancel hZ0 hZtop]

/-- The full independence step has mass one. -/
theorem indStep_univ (μ0 : Measure Ω) [IsProbabilityMeasure μ0] [MeasurableSingletonClass Ω]
    (L : Ω → ℝ) (x : Ω) : indStep μ0 L x Set.univ = 1 := by
  unfold indStep
  rw [Measure.add_apply, Measure.smul_apply, smul_eq_mul]
  have hle := indKernel_univ_le_one μ0 L x
  rw [Measure.dirac_apply, Set.indicator_of_mem (Set.mem_univ x), Pi.one_apply, mul_one]
  exact add_tsub_cancel_of_le hle

/-- **The Doeblin contraction, set by set.**  A step that is a probability, preserves `π`, and
dominates `c • π` at every start is within `1 − c` of `π` in total variation:
`|K(x,A) − π(A)| ≤ 1 − c` for every measurable `A`. -/
theorem doeblin_tv_bound {π Kx : Measure Ω} {c : ENNReal}
    (hπ : π Set.univ = 1) (hK : Kx Set.univ = 1) (hc : c ≤ 1)
    (hminor : c • π ≤ Kx) {A : Set Ω} (hA : MeasurableSet A) :
    |(Kx A).toReal - (π A).toReal| ≤ 1 - c.toReal := by
  have hAc : MeasurableSet Aᶜ := hA.compl
  have hminorAc : c * π Aᶜ ≤ Kx Aᶜ := by
    have := (Measure.le_iff.mp hminor) Aᶜ hAc
    rwa [Measure.smul_apply] at this
  have hminorA : c * π A ≤ Kx A := by
    have := (Measure.le_iff.mp hminor) A hA
    rwa [Measure.smul_apply] at this
  have hπA : π A + π Aᶜ = 1 := by
    rw [measure_add_measure_compl hA, hπ]
  have hKA : Kx A + Kx Aᶜ = 1 := by
    rw [measure_add_measure_compl hA, hK]
  have hπA_le : π A ≤ 1 := by
    rw [← hπ]; exact measure_mono (Set.subset_univ A)
  have hKA_le : Kx A ≤ 1 := by
    rw [← hK]; exact measure_mono (Set.subset_univ A)
  have hπAc_le : π Aᶜ ≤ 1 := by
    rw [← hπ]; exact measure_mono (Set.subset_univ Aᶜ)
  have hKAc_le : Kx Aᶜ ≤ 1 := by
    rw [← hK]; exact measure_mono (Set.subset_univ Aᶜ)
  have hπ_ne : π A ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hπA_le
  have hK_ne : Kx A ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hKA_le
  have hπAc_ne : π Aᶜ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hπAc_le
  have hKAc_ne : Kx Aᶜ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hKAc_le
  set p : ℝ := (π A).toReal with hp
  set a : ℝ := (Kx A).toReal with ha
  set k : ℝ := c.toReal with hk
  have hk0 : 0 ≤ k := ENNReal.toReal_nonneg
  have hk1 : k ≤ 1 := by
    simpa [hk] using ENNReal.toReal_mono ENNReal.one_ne_top hc
  have hp0 : 0 ≤ p := ENNReal.toReal_nonneg
  have hp1 : p ≤ 1 := by
    simpa [hp] using ENNReal.toReal_mono ENNReal.one_ne_top hπA_le
  have ha0 : 0 ≤ a := ENNReal.toReal_nonneg
  have ha1 : a ≤ 1 := by
    simpa [ha] using ENNReal.toReal_mono ENNReal.one_ne_top hKA_le
  have hlower : k * p ≤ a := by
    have := ENNReal.toReal_mono hK_ne hminorA
    rw [ENNReal.toReal_mul, ← hp, ← ha] at this
    exact this
  have hcAc : k * (1 - p) ≤ 1 - a := by
    have hcomp : (Kx Aᶜ).toReal = 1 - a := by
      have hsum : (Kx A).toReal + (Kx Aᶜ).toReal = 1 := by
        rw [← ENNReal.toReal_add hK_ne hKAc_ne, hKA, ENNReal.toReal_one]
      rw [← ha] at hsum
      linarith
    have hpAc : (π Aᶜ).toReal = 1 - p := by
      have hsum : (π A).toReal + (π Aᶜ).toReal = 1 := by
        rw [← ENNReal.toReal_add hπ_ne hπAc_ne, hπA, ENNReal.toReal_one]
      rw [← hp] at hsum
      linarith
    have hmono := ENNReal.toReal_mono hKAc_ne hminorAc
    rw [ENNReal.toReal_mul, hpAc, hcomp, ← hk] at hmono
    exact hmono
  have hupper : a - p ≤ 1 - k := by nlinarith
  have hlower' : -(1 - k) ≤ a - p := by nlinarith
  rw [abs_le]
  exact ⟨hlower', hupper⟩

/-- The unnormalised mass is at most `M` for a bounded likelihood. -/
theorem priorZ_le_of_bdd {μ0 : Measure Ω} [IsProbabilityMeasure μ0] {L : Ω → ℝ} {M : ℝ}
    (hLbdd : ∀ y, L y ≤ M) :
    priorZ μ0 L ≤ ENNReal.ofReal M := by
  unfold priorZ
  calc ∫⁻ y, ENNReal.ofReal (L y) ∂μ0 ≤ ∫⁻ _y, ENNReal.ofReal M ∂μ0 :=
        lintegral_mono fun y => ENNReal.ofReal_le_ofReal (hLbdd y)
    _ = ENNReal.ofReal M := by rw [lintegral_const, measure_univ, mul_one]

/-- **`Z/M ≤ 1`**, so the Doeblin coefficient is a legitimate probability defect. -/
theorem coefficient_le_one {Z : ENNReal} {M : ℝ} (hM : 0 < M) (hZ : Z ≤ ENNReal.ofReal M) :
    Z * ENNReal.ofReal M⁻¹ ≤ 1 := by
  calc Z * ENNReal.ofReal M⁻¹ ≤ ENNReal.ofReal M * ENNReal.ofReal M⁻¹ := by
        exact mul_le_mul_left hZ _
    _ = 1 := by
        rw [mul_comm (ENNReal.ofReal M) (ENNReal.ofReal M⁻¹),
          ← ENNReal.ofReal_mul (inv_nonneg.mpr hM.le),
          mul_comm M⁻¹ M, mul_inv_cancel₀ hM.ne', ENNReal.ofReal_one]

/-- **The step's TV contraction `1 − Z/M`.**  This is §3's `doeblin_tv_bound` instantiated at
`indStep`, its target and the coefficient `Z/M`. -/
theorem indStep_tv_bound {μ0 : Measure Ω} [IsProbabilityMeasure μ0]
    [MeasurableSingletonClass Ω] {L : Ω → ℝ} {M : ℝ} (hM : 0 < M) (hLmeas : Measurable L)
    (hLnn : ∀ y, 0 ≤ L y) (hLbdd : ∀ y, L y ≤ M) (hZ0 : priorZ μ0 L ≠ 0)
    (hZtop : priorZ μ0 L ≠ ⊤) {x : Ω} (hxpos : 0 < L x) (hxM : L x ≤ M)
    {A : Set Ω} (hA : MeasurableSet A) :
    |(indStep μ0 L x A).toReal - (priorTarget μ0 L A).toReal|
      ≤ 1 - (priorZ μ0 L * ENNReal.ofReal M⁻¹).toReal := by
  have hZM : priorZ μ0 L * ENNReal.ofReal M⁻¹ ≤ 1 :=
    coefficient_le_one hM (priorZ_le_of_bdd hLbdd)
  exact doeblin_tv_bound (priorTarget_univ hZ0 hZtop) (indStep_univ μ0 L x) hZM
    (indStep_minorant (μ0 := μ0) hM hLmeas hLnn hLbdd hZ0 hZtop hxpos hxM) hA

/-! ## §2b. The independence step as a `Kernel` -/

open ProbabilityTheory

/-- Joint measurability of the acceptance density `(x, y) ↦ min 1 (L y / L x)`. -/
theorem indAccept_uncurry_measurable {L : Ω → ℝ} (hL : Measurable L) :
    Measurable (Function.uncurry fun x y => indAccept L x y) := by
  have hdiv : Measurable fun p : Ω × Ω => L p.2 / L p.1 :=
    (hL.comp measurable_snd).div (hL.comp measurable_fst)
  simpa [Function.uncurry, indAccept] using measurable_const.min hdiv

/-- The accepted mass `x ↦ K_ind(x, Ω)` is measurable in the start. -/
theorem indKernel_univ_measurable {μ0 : Measure Ω} [IsProbabilityMeasure μ0] {L : Ω → ℝ}
    (hL : Measurable L) :
    Measurable fun x => indKernel μ0 L x Set.univ := by
  have hdens : Measurable (Function.uncurry fun x y => ENNReal.ofReal (indAccept L x y)) :=
    ENNReal.measurable_ofReal.comp (indAccept_uncurry_measurable hL)
  have hmeas := Kernel.measurable_coe
    (Kernel.withDensity (Kernel.const Ω μ0) fun x y => ENNReal.ofReal (indAccept L x y))
    MeasurableSet.univ
  simpa [indKernel, Kernel.withDensity_apply _ hdens, Kernel.const_apply,
    withDensity_apply _ MeasurableSet.univ] using hmeas

/-- **The independence step as a Markov kernel.**  The accepted part is the constant kernel at
`μ0` weighted by the acceptance density, and the rejection atom is the identity kernel weighted
by the missing mass `1 − K_ind(x, Ω)`. -/
noncomputable def indStepKernel (μ0 : Measure Ω) [IsProbabilityMeasure μ0]
    [MeasurableSingletonClass Ω] (L : Ω → ℝ) : Kernel Ω Ω :=
  Kernel.withDensity (Kernel.const Ω μ0) (fun x y => ENNReal.ofReal (indAccept L x y))
    + Kernel.withDensity (Kernel.deterministic id measurable_id)
        fun x _ => 1 - indKernel μ0 L x Set.univ

/-- Its fibers are the step's measures, so every statement about `indStep` transfers. -/
theorem indStepKernel_apply {μ0 : Measure Ω} [IsProbabilityMeasure μ0]
    [MeasurableSingletonClass Ω] {L : Ω → ℝ} (hL : Measurable L) (x : Ω) :
    indStepKernel μ0 L x = indStep μ0 L x := by
  have hdens : Measurable (Function.uncurry fun x y => ENNReal.ofReal (indAccept L x y)) :=
    ENNReal.measurable_ofReal.comp (indAccept_uncurry_measurable hL)
  have hrej : Measurable (Function.uncurry fun x (_ : Ω) =>
      1 - indKernel μ0 L x Set.univ) := by
    simpa [Function.uncurry] using
      measurable_const.sub ((indKernel_univ_measurable (μ0 := μ0) hL).comp measurable_fst)
  rw [indStepKernel, Kernel.add_apply, Kernel.withDensity_apply _ hdens,
    Kernel.withDensity_apply _ hrej, Kernel.const_apply, Kernel.deterministic_apply,
    dirac_withDensity]
  rfl

/-- The packaged step is Markov: each fiber is the probability `indStep x`. -/
instance indStepKernel_isMarkov {μ0 : Measure Ω} [IsProbabilityMeasure μ0]
    [MeasurableSingletonClass Ω] {L : Ω → ℝ} (hL : Measurable L) :
    IsMarkovKernel (indStepKernel μ0 L) :=
  ⟨fun x => ⟨by rw [indStepKernel_apply hL x]; exact indStep_univ μ0 L x⟩⟩

/-- The packaged step is `σ`-finite as a kernel.  This needs no measurability of `L`: each
factor is a `withDensity` of a `σ`-finite kernel by a finite density, and
`Kernel.withDensity` falls back to the zero kernel when the density is not jointly
measurable.  Registering it lets the mixture kernel use `Kernel.withDensity` on `indStepKernel`
as a value, without threading an instance hypothesis through every statement. -/
instance indStepKernel_isSFinite (μ0 : Measure Ω) [IsProbabilityMeasure μ0]
    [MeasurableSingletonClass Ω] (L : Ω → ℝ) : IsSFiniteKernel (indStepKernel μ0 L) := by
  haveI h1 : IsSFiniteKernel (Kernel.withDensity (Kernel.const Ω μ0)
      fun x y => ENNReal.ofReal (indAccept L x y)) :=
    Kernel.IsSFiniteKernel.withDensity _ fun _ _ => ENNReal.ofReal_ne_top
  haveI h2 : IsSFiniteKernel (Kernel.withDensity (Kernel.deterministic id measurable_id)
      fun x _ => 1 - indKernel μ0 L x Set.univ) :=
    Kernel.IsSFiniteKernel.withDensity _ fun _ _ => ENNReal.sub_ne_top ENNReal.one_ne_top
  unfold indStepKernel
  infer_instance

/-! ## §2c. Stationarity of the independence step -/

open scoped ENNReal

omit [MeasurableSpace Ω] in
/-- **Detailed balance in `ℝ≥0∞`**: the likelihood weight of an accepted move,
`L x · min 1 (L y / L x)`, is the symmetric `min (L x) (L y)`.  The identity survives
`L x = 0` because Lean's real division by zero yields `0`, so both sides vanish. -/
theorem ofReal_mul_indAccept {L : Ω → ℝ} (hLnn : ∀ y, 0 ≤ L y) (x y : Ω) :
    ENNReal.ofReal (L x) * ENNReal.ofReal (indAccept L x y)
      = ENNReal.ofReal (min (L x) (L y)) := by
  have hx : 0 ≤ L x := hLnn x
  have hy : 0 ≤ L y := hLnn y
  rw [← ENNReal.ofReal_mul hx]
  congr 1
  unfold indAccept
  rcases eq_or_lt_of_le hx with h0 | hpos
  · rw [← h0, zero_mul, min_eq_left hy]
  · calc L x * min 1 (L y / L x) = min (L x * 1) (L x * (L y / L x)) :=
          mul_min_of_nonneg _ _ hx
      _ = min (L x) (L y) := by rw [mul_one, mul_div_cancel₀ (L y) (ne_of_gt hpos)]

/-- The accepted mass at a general set, as a `withDensity` integral. -/
theorem indKernel_apply_eq_lintegral {μ0 : Measure Ω} {L : Ω → ℝ} (x : Ω) {t : Set Ω}
    (ht : MeasurableSet t) :
    indKernel μ0 L x t = ∫⁻ y in t, ENNReal.ofReal (indAccept L x y) ∂μ0 := by
  unfold indKernel
  exact withDensity_apply _ ht

/-- The accepted mass is measurable in the start point for every measurable target set. -/
theorem indKernel_apply_measurable {μ0 : Measure Ω} [IsProbabilityMeasure μ0] {L : Ω → ℝ}
    (hL : Measurable L) {s : Set Ω} (hs : MeasurableSet s) :
    Measurable fun x => indKernel μ0 L x s := by
  have hdens : Measurable (Function.uncurry fun x y => ENNReal.ofReal (indAccept L x y)) :=
    ENNReal.measurable_ofReal.comp (indAccept_uncurry_measurable hL)
  have hmeas := Kernel.measurable_coe
    (Kernel.withDensity (Kernel.const Ω μ0) fun x y => ENNReal.ofReal (indAccept L x y)) hs
  simpa [indKernel, Kernel.withDensity_apply _ hdens, Kernel.const_apply] using hmeas

/-- **The step's mass identity.**  Weighting the step's mass by the likelihood and integrating
against the prior gives `∫_s L dμ0`: the accepted flow into `s` is the symmetric
`∫_{y∈s} L y · K_ind(y, Ω)`, and the rejection flow out of `s` is the difference from
`∫_s L`.  Their sum telescopes to `∫_s L`. -/
theorem lintegral_indStep {μ0 : Measure Ω} [IsProbabilityMeasure μ0]
    [MeasurableSingletonClass Ω] {L : Ω → ℝ} (hL : Measurable L) (hLnn : ∀ y, 0 ≤ L y)
    {s : Set Ω} (hs : MeasurableSet s) :
    ∫⁻ x, ENNReal.ofReal (L x) * indStep μ0 L x s ∂μ0
      = ∫⁻ x in s, ENNReal.ofReal (L x) ∂μ0 := by
  have hLmeas : Measurable fun x => ENNReal.ofReal (L x) :=
    ENNReal.measurable_ofReal.comp hL
  have hKmeas : Measurable fun x => indKernel μ0 L x s :=
    indKernel_apply_measurable (μ0 := μ0) hL hs
  have hacc_meas : ∀ x, Measurable fun y => ENNReal.ofReal (indAccept L x y) := by
    intro x
    refine ENNReal.measurable_ofReal.comp ?_
    exact measurable_const.min (hL.div measurable_const)
  -- the accepted part
  have hAcc : ∫⁻ x, ENNReal.ofReal (L x) * indKernel μ0 L x s ∂μ0
      = ∫⁻ y in s, ENNReal.ofReal (L y) * indKernel μ0 L y Set.univ ∂μ0 := by
    have h2 : ∀ x, ENNReal.ofReal (L x)
        * (∫⁻ y in s, ENNReal.ofReal (indAccept L x y) ∂μ0)
        = ∫⁻ y in s, ENNReal.ofReal (L x) * ENNReal.ofReal (indAccept L x y) ∂μ0 :=
      fun x => (lintegral_const_mul (ENNReal.ofReal (L x)) (hacc_meas x)).symm
    calc ∫⁻ x, ENNReal.ofReal (L x) * indKernel μ0 L x s ∂μ0
        = ∫⁻ x, ENNReal.ofReal (L x)
            * (∫⁻ y in s, ENNReal.ofReal (indAccept L x y) ∂μ0) ∂μ0 :=
          lintegral_congr fun x => by rw [indKernel_apply_eq_lintegral x hs]
      _ = ∫⁻ x, ∫⁻ y in s, ENNReal.ofReal (L x)
            * ENNReal.ofReal (indAccept L x y) ∂μ0 ∂μ0 :=
          lintegral_congr h2
      _ = ∫⁻ x, ∫⁻ y in s, ENNReal.ofReal (min (L x) (L y)) ∂μ0 ∂μ0 :=
          lintegral_congr fun x =>
            lintegral_congr fun y => ofReal_mul_indAccept hLnn x y
      _ = ∫⁻ y in s, ∫⁻ x, ENNReal.ofReal (min (L x) (L y)) ∂μ0 ∂μ0 := by
          refine lintegral_lintegral_swap ?_
          have hg : Measurable fun p : Ω × Ω => ENNReal.ofReal (min (L p.1) (L p.2)) :=
            ENNReal.measurable_ofReal.comp
              ((hL.comp measurable_fst).min (hL.comp measurable_snd))
          simpa [Function.uncurry] using hg.aemeasurable
      _ = ∫⁻ y in s, ENNReal.ofReal (L y) * indKernel μ0 L y Set.univ ∂μ0 := by
          refine lintegral_congr fun y => ?_
          have hsym : ∀ x, ENNReal.ofReal (min (L x) (L y))
              = ENNReal.ofReal (L y) * ENNReal.ofReal (indAccept L y x) := by
            intro x
            rw [ofReal_mul_indAccept hLnn y x, min_comm]
          calc ∫⁻ x, ENNReal.ofReal (min (L x) (L y)) ∂μ0
              = ∫⁻ x, ENNReal.ofReal (L y) * ENNReal.ofReal (indAccept L y x) ∂μ0 :=
                lintegral_congr hsym
            _ = ENNReal.ofReal (L y) * ∫⁻ x, ENNReal.ofReal (indAccept L y x) ∂μ0 :=
                lintegral_const_mul _ (hacc_meas y)
            _ = ENNReal.ofReal (L y) * indKernel μ0 L y Set.univ := by
                rw [indKernel_apply_eq_lintegral y MeasurableSet.univ, Measure.restrict_univ]
  -- the rejection part
  have hRej : ∫⁻ x, ENNReal.ofReal (L x)
      * ((1 - indKernel μ0 L x Set.univ) * (Measure.dirac x) s) ∂μ0
      = ∫⁻ x in s,
          (ENNReal.ofReal (L x) - ENNReal.ofReal (L x) * indKernel μ0 L x Set.univ) ∂μ0 := by
    have hpt : ∀ x, ENNReal.ofReal (L x)
        * ((1 - indKernel μ0 L x Set.univ) * (Measure.dirac x) s)
        = s.indicator (fun x => ENNReal.ofReal (L x)
            * (1 - indKernel μ0 L x Set.univ)) x := by
      intro x
      classical
      have hd : (Measure.dirac x) s = if x ∈ s then 1 else 0 := by
        rw [Measure.dirac_apply]
        by_cases h : x ∈ s
        · rw [Set.indicator_of_mem h, Pi.one_apply, if_pos h]
        · rw [Set.indicator_apply, if_neg h, if_neg h]
      rw [hd]
      by_cases h : x ∈ s
      · rw [if_pos h, mul_one, Set.indicator_of_mem h]
      · rw [if_neg h]
        simp [h]
    have hsub : ∀ x, ENNReal.ofReal (L x) * (1 - indKernel μ0 L x Set.univ)
        = ENNReal.ofReal (L x) - ENNReal.ofReal (L x) * indKernel μ0 L x Set.univ := by
      intro x
      rw [ENNReal.mul_sub (fun _ _ => ENNReal.ofReal_ne_top), mul_one]
    calc ∫⁻ x, ENNReal.ofReal (L x)
          * ((1 - indKernel μ0 L x Set.univ) * (Measure.dirac x) s) ∂μ0
        = ∫⁻ x, s.indicator (fun x => ENNReal.ofReal (L x)
            * (1 - indKernel μ0 L x Set.univ)) x ∂μ0 := lintegral_congr hpt
      _ = ∫⁻ x in s, ENNReal.ofReal (L x)
            * (1 - indKernel μ0 L x Set.univ) ∂μ0 := lintegral_indicator hs _
      _ = ∫⁻ x in s,
            (ENNReal.ofReal (L x) - ENNReal.ofReal (L x) * indKernel μ0 L x Set.univ) ∂μ0 :=
          lintegral_congr hsub
  -- assemble
  have hsplit : ∫⁻ x, ENNReal.ofReal (L x) * indStep μ0 L x s ∂μ0
      = ∫⁻ x, ENNReal.ofReal (L x) * indKernel μ0 L x s ∂μ0
        + ∫⁻ x, ENNReal.ofReal (L x)
            * ((1 - indKernel μ0 L x Set.univ) * (Measure.dirac x) s) ∂μ0 := by
    have hstep : ∀ x, ENNReal.ofReal (L x) * indStep μ0 L x s
        = ENNReal.ofReal (L x) * indKernel μ0 L x s
          + ENNReal.ofReal (L x)
            * ((1 - indKernel μ0 L x Set.univ) * (Measure.dirac x) s) := by
      intro x
      unfold indStep
      rw [Measure.add_apply, Measure.smul_apply, smul_eq_mul, mul_add]
    rw [show (fun x => ENNReal.ofReal (L x) * indStep μ0 L x s) = (fun x =>
        ENNReal.ofReal (L x) * indKernel μ0 L x s
        + ENNReal.ofReal (L x)
          * ((1 - indKernel μ0 L x Set.univ) * (Measure.dirac x) s)) from funext hstep]
    exact lintegral_add_left (hLmeas.mul hKmeas) _
  rw [hsplit, hAcc, hRej, ← lintegral_add_left
    (hLmeas.mul (indKernel_univ_measurable (μ0 := μ0) hL))]
  refine lintegral_congr fun x => ?_
  have hle : ENNReal.ofReal (L x) * indKernel μ0 L x Set.univ ≤ ENNReal.ofReal (L x) :=
    mul_le_of_le_one_right (zero_le _) (indKernel_univ_le_one μ0 L x)
  rw [add_comm]
  exact tsub_add_cancel_of_le hle

/-- **Stationarity of the independence sampler.**  The target `π = Z⁻¹ L μ0` is invariant for
the packaged independence step: `π.bind K = π`.  The proof is the detailed-balance telescoping
of `lintegral_indStep` written through `Measure.bind_apply`; no bound on `L` and no positivity of
`Z` is needed, because `Z` never has to be cancelled. -/
theorem indStepKernel_invariant {μ0 : Measure Ω} [IsProbabilityMeasure μ0]
    [MeasurableSingletonClass Ω] {L : Ω → ℝ} (hL : Measurable L) (hLnn : ∀ y, 0 ≤ L y) :
    Kernel.Invariant (indStepKernel μ0 L) (priorTarget μ0 L) := by
  unfold Kernel.Invariant
  refine Measure.ext fun s hs => ?_
  have hstepmeas : Measurable fun x => indStep μ0 L x s := by
    simpa [indStepKernel_apply hL] using Kernel.measurable_coe (indStepKernel μ0 L) hs
  calc (priorTarget μ0 L).bind (indStepKernel μ0 L) s
      = ∫⁻ x, indStepKernel μ0 L x s ∂(priorTarget μ0 L) :=
        Measure.bind_apply hs (Kernel.aemeasurable _)
    _ = ∫⁻ x, indStep μ0 L x s ∂(priorTarget μ0 L) :=
        lintegral_congr fun x => by rw [indStepKernel_apply hL x]
    _ = ∫⁻ x, indStep μ0 L x s
          ∂((priorZ μ0 L)⁻¹ • μ0.withDensity fun y => ENNReal.ofReal (L y)) := rfl
    _ = (priorZ μ0 L)⁻¹
          • ∫⁻ x, indStep μ0 L x s ∂(μ0.withDensity fun y => ENNReal.ofReal (L y)) :=
        lintegral_smul_measure _ _
    _ = (priorZ μ0 L)⁻¹ * ∫⁻ x, ENNReal.ofReal (L x) * indStep μ0 L x s ∂μ0 := by
        rw [smul_eq_mul]
        congr 1
        simpa [Pi.mul_apply] using lintegral_withDensity_eq_lintegral_mul μ0
          (ENNReal.measurable_ofReal.comp hL) hstepmeas
    _ = (priorZ μ0 L)⁻¹ * ∫⁻ x in s, ENNReal.ofReal (L x) ∂μ0 := by
        rw [lintegral_indStep hL hLnn hs]
    _ = priorTarget μ0 L s := by
        rw [priorTarget, Measure.smul_apply, smul_eq_mul, withDensity_apply _ hs]

/-- The Doeblin coefficient is positive whenever `Z > 0`. -/
theorem minorant_coefficient_pos {Z : ENNReal} {M : ℝ} (hM : 0 < M) (hZ0 : Z ≠ 0) :
    0 < Z * ENNReal.ofReal M⁻¹ :=
  ENNReal.mul_pos hZ0 (ne_of_gt (ENNReal.ofReal_pos.mpr (inv_pos.mpr hM)))

/-- **The `O(1)` plateau keeps the coefficient `O(1)`.**  If the likelihood ceiling is at most
`C`, the coefficient is at least `Z/C`; with S0's plateau `C = O(1)` this is `Z/O(1)`, in
contrast with the sharp-Gibbs regime where the analogue collapses like `e^{−O(10^4)}`. -/
theorem coefficient_le_of_ceiling_le {Z : ENNReal} {M C : ℝ} (hM : 0 < M) (hMC : M ≤ C) :
    Z * ENNReal.ofReal C⁻¹ ≤ Z * ENNReal.ofReal M⁻¹ := by
  refine mul_le_mul_right ?_ Z
  exact ENNReal.ofReal_le_ofReal (inv_anti₀ hM hMC)

/-! ## §5. The centred `L²(π)` contraction -/

/-- **The centred `L²(π)` contraction of the independence sampler.**  With the Doeblin
coefficient `c = Z/M`, a centred bounded observable contracts: `‖P f‖₂ ≤ (1 − c)‖f‖₂` on
`L²(π)`, which is S1's advertised rate `1 − Z/M`.

The strictness hypothesis `c < 1` is the non-degeneracy `Z < M`, i.e. the likelihood is not
`π`-a.e. equal to its ceiling.  When it fails the target is the prior and the step is the
constant kernel at `μ0`, so the operator kills centred observables and the bound holds
trivially for any coefficient; the strict form below is the one the general theorem accepts.
The minorisation enters only a.e. (`indStep_minorant_ae`), which is why the contraction is
split through `doeblin_l2_contraction_ae`. -/
theorem indStepKernel_l2_contraction {μ0 : Measure Ω} [IsProbabilityMeasure μ0]
    [MeasurableSingletonClass Ω] {L : Ω → ℝ} {M : ℝ} (hM : 0 < M) (hL : Measurable L)
    (hLnn : ∀ y, 0 ≤ L y) (hLbdd : ∀ y, L y ≤ M) (hZ0 : priorZ μ0 L ≠ 0)
    (hZtop : priorZ μ0 L ≠ ⊤)
    (hlt : (priorZ μ0 L * ENNReal.ofReal M⁻¹).toReal < 1)
    {f : Ω → ℂ} (hf : Measurable f) {C : ℝ} (hC : ∀ x, ‖f x‖ ≤ C)
    (hcenter : ∫ y, f y ∂(priorTarget μ0 L) = 0) :
    ∫ x, ‖kernelOp (indStepKernel μ0 L) f x‖ ^ 2 ∂(priorTarget μ0 L)
      ≤ (1 - (priorZ μ0 L * ENNReal.ofReal M⁻¹).toReal) ^ 2
        * ∫ x, ‖f x‖ ^ 2 ∂(priorTarget μ0 L) := by
  have hZMtop : priorZ μ0 L * ENNReal.ofReal M⁻¹ ≠ ⊤ :=
    ENNReal.mul_ne_top
      (ne_of_lt (lt_of_le_of_lt (priorZ_le_of_bdd hLbdd) ENNReal.ofReal_lt_top))
      ENNReal.ofReal_ne_top
  have hc0 : 0 < (priorZ μ0 L * ENNReal.ofReal M⁻¹).toReal :=
    ENNReal.toReal_pos (ne_of_gt (minorant_coefficient_pos hM hZ0)) hZMtop
  haveI : IsProbabilityMeasure (priorTarget μ0 L) := ⟨priorTarget_univ hZ0 hZtop⟩
  haveI := indStepKernel_isMarkov (μ0 := μ0) (L := L) hL
  have hminor : ∀ᵐ x ∂(priorTarget μ0 L),
      ENNReal.ofReal (priorZ μ0 L * ENNReal.ofReal M⁻¹).toReal • priorTarget μ0 L
        ≤ indStepKernel μ0 L x := by
    filter_upwards [indStep_minorant_ae (μ0 := μ0) hM hL hLnn hLbdd hZ0 hZtop] with x hx
    rwa [ENNReal.ofReal_toReal hZMtop, indStepKernel_apply hL x]
  exact doeblin_l2_contraction_ae (κ := indStepKernel μ0 L)
    (indStepKernel_invariant hL hLnn) hc0 hlt hminor hf hC hcenter

/-! ## §6. The local/independence mixture as a `Kernel` -/

/-- Scaling a measure by a constant is `withDensity` by that constant, so the kernel mixture
`K_ω = (1 − ω) K_local + ω K_ind` is the sum of two `withDensity` kernels; building it this way
keeps the `Kernel` measurability field automatic. -/
noncomputable def mixtureStepKernel (ω : ENNReal) (Kloc : Kernel Ω Ω) [IsSFiniteKernel Kloc]
    (μ0 : Measure Ω) [IsProbabilityMeasure μ0] [MeasurableSingletonClass Ω] (L : Ω → ℝ) :
    Kernel Ω Ω :=
  Kernel.withDensity Kloc (fun _ _ => 1 - ω)
    + Kernel.withDensity (indStepKernel μ0 L) (fun _ _ => ω)

/-- A constant density is jointly measurable. -/
private theorem uncurry_const_measurable (c : ENNReal) :
    Measurable (Function.uncurry fun (_ _ : Ω) => c) :=
  measurable_const

/-- The mixture's fibers are the measure-level `mixtureKernel` of the two steps. -/
theorem mixtureStepKernel_apply {μ0 : Measure Ω} [IsProbabilityMeasure μ0]
    [MeasurableSingletonClass Ω] {L : Ω → ℝ} (hL : Measurable L) {ω : ENNReal}
    {Kloc : Kernel Ω Ω} [IsSFiniteKernel Kloc] (x : Ω) :
    mixtureStepKernel ω Kloc μ0 L x = mixtureKernel ω (Kloc x) (indStep μ0 L x) := by
  rw [mixtureStepKernel, Kernel.add_apply,
    Kernel.withDensity_apply _ (uncurry_const_measurable (1 - ω)),
    Kernel.withDensity_apply _ (uncurry_const_measurable ω),
    withDensity_const, withDensity_const, indStepKernel_apply hL x]
  rfl

/-- Fiber masses of the mixture. -/
theorem mixtureStepKernel_apply_apply {μ0 : Measure Ω} [IsProbabilityMeasure μ0]
    [MeasurableSingletonClass Ω] {L : Ω → ℝ} (hL : Measurable L) {ω : ENNReal}
    {Kloc : Kernel Ω Ω} [IsSFiniteKernel Kloc] (x : Ω) {s : Set Ω} :
    mixtureStepKernel ω Kloc μ0 L x s
      = (1 - ω) * (Kloc x) s + ω * (indStep μ0 L x) s := by
  rw [mixtureStepKernel_apply hL x, mixtureKernel, Measure.add_apply, Measure.smul_apply,
    Measure.smul_apply, smul_eq_mul, smul_eq_mul]

/-- **A mixture of Markov kernels is Markov** for weights `1 − ω` and `ω` with `ω ≤ 1`. -/
theorem mixtureStepKernel_isMarkov {μ0 : Measure Ω} [IsProbabilityMeasure μ0]
    [MeasurableSingletonClass Ω] {L : Ω → ℝ} (hL : Measurable L) {ω : ENNReal}
    {Kloc : Kernel Ω Ω} [IsMarkovKernel Kloc] (hω : ω ≤ 1) :
    IsMarkovKernel (mixtureStepKernel ω Kloc μ0 L) := by
  refine ⟨fun x => ⟨?_⟩⟩
  rw [mixtureStepKernel_apply_apply hL x]
  have h1 : (Kloc x) Set.univ = 1 := measure_univ
  have h2 : (indStep μ0 L x) Set.univ = 1 := indStep_univ μ0 L x
  rw [h1, h2, mul_one, mul_one]
  exact tsub_add_cancel_of_le hω

/-- **The mixture is invariant** whenever both factors are: `π` is a probability, so the two
masses `(1 − ω) π` and `ω π` add up to `π`. -/
theorem mixtureStepKernel_invariant {μ0 : Measure Ω} [IsProbabilityMeasure μ0]
    [MeasurableSingletonClass Ω] {L : Ω → ℝ} (hL : Measurable L) {ω : ENNReal} (hω : ω ≤ 1)
    {Kloc : Kernel Ω Ω} [IsMarkovKernel Kloc] {π : Measure Ω} [IsProbabilityMeasure π]
    (hKloc : Kernel.Invariant Kloc π) (hκ : Kernel.Invariant (indStepKernel μ0 L) π) :
    Kernel.Invariant (mixtureStepKernel ω Kloc μ0 L) π := by
  rw [Kernel.Invariant] at hKloc hκ ⊢
  refine Measure.ext fun s hs => ?_
  have hKlmeas : Measurable fun x => (Kloc x) s := Kernel.measurable_coe Kloc hs
  have hκmeas : Measurable fun x => (indStep μ0 L x) s := by
    simpa [indStepKernel_apply hL] using Kernel.measurable_coe (indStepKernel μ0 L) hs
  have hKlintegral : ∫⁻ x, (Kloc x) s ∂π = π s := by
    rw [← Measure.bind_apply hs (Kernel.aemeasurable Kloc), hKloc]
  have hκlintegral : ∫⁻ x, (indStep μ0 L x) s ∂π = π s := by
    calc ∫⁻ x, (indStep μ0 L x) s ∂π
        = ∫⁻ x, (indStepKernel μ0 L x) s ∂π :=
          lintegral_congr fun x => by rw [indStepKernel_apply hL x]
      _ = ((indStepKernel μ0 L) ∘ₘ π) s :=
          (Measure.bind_apply hs (Kernel.aemeasurable _)).symm
      _ = π s := by rw [hκ]
  rw [Measure.bind_apply hs (Kernel.aemeasurable _)]
  calc ∫⁻ x, mixtureStepKernel ω Kloc μ0 L x s ∂π
      = ∫⁻ x, ((1 - ω) * (Kloc x) s + ω * (indStep μ0 L x) s) ∂π :=
        lintegral_congr fun x => mixtureStepKernel_apply_apply hL x
    _ = ∫⁻ x, (1 - ω) * (Kloc x) s ∂π + ∫⁻ x, ω * (indStep μ0 L x) s ∂π :=
        lintegral_add_left (measurable_const.mul hKlmeas) _
    _ = (1 - ω) * ∫⁻ x, (Kloc x) s ∂π + ω * ∫⁻ x, (indStep μ0 L x) s ∂π := by
        rw [lintegral_const_mul _ hKlmeas, lintegral_const_mul _ hκmeas]
    _ = (1 - ω) * π s + ω * π s := by rw [hKlintegral, hκlintegral]
    _ = ((1 - ω) + ω) * π s := (add_mul _ _ _).symm
    _ = π s := by rw [tsub_add_cancel_of_le hω, one_mul]

/-- **The mixture inherits `ω Z/M` as an a.e. minorant.**  The local branch contributes nothing,
so the coefficient is `ω` times the independence one: `indStep_minorant_ae` supplies `Z/M` on the
target's support, and the step dominates its accepted part because it carries the rejection atom. -/
theorem mixtureStepKernel_minorant_ae {μ0 : Measure Ω} [IsProbabilityMeasure μ0]
    [MeasurableSingletonClass Ω] {L : Ω → ℝ} {M : ℝ} (hM : 0 < M) (hL : Measurable L)
    (hLnn : ∀ y, 0 ≤ L y) (hLbdd : ∀ y, L y ≤ M) (hZ0 : priorZ μ0 L ≠ 0)
    (hZtop : priorZ μ0 L ≠ ⊤) (ω : ENNReal) (Kloc : Kernel Ω Ω) [IsSFiniteKernel Kloc] :
    ∀ᵐ x ∂(priorTarget μ0 L),
      (ω * (priorZ μ0 L * ENNReal.ofReal M⁻¹)) • priorTarget μ0 L
        ≤ mixtureStepKernel ω Kloc μ0 L x := by
  filter_upwards [priorTarget_ae_pos hL hLnn] with x hx
  have hbase : (ω * (priorZ μ0 L * ENNReal.ofReal M⁻¹)) • priorTarget μ0 L
      ≤ (1 - ω) • (Kloc x) + ω • indKernel μ0 L x :=
    mixture_minorant (μ0 := μ0) hM hL hLnn hLbdd hZ0 hZtop hx (hLbdd x) (Kloc x)
  rw [mixtureStepKernel_apply hL x]
  unfold mixtureKernel
  refine le_trans hbase (add_le_add le_rfl ?_)
  have hKG : indKernel μ0 L x ≤ indStep μ0 L x := by
    unfold indStep
    exact Measure.le_add_right le_rfl
  refine Measure.le_iff.mpr fun s hs => ?_
  rw [Measure.smul_apply, Measure.smul_apply, smul_eq_mul, smul_eq_mul]
  exact mul_le_mul' le_rfl ((Measure.le_iff.mp hKG) s hs)

/-- **The mixture's centred `L²(π)` contraction at `ω Z/M`.**  This is
`doeblin_l2_contraction_ae` at the packaged mixture: invariant by
`mixtureStepKernel_invariant`, Markov by `mixtureStepKernel_isMarkov` (`ω ≤ 1`), and
minorising `ω Z/M` a.e. by `mixtureStepKernel_minorant_ae`. -/
theorem mixtureStepKernel_l2_contraction {μ0 : Measure Ω} [IsProbabilityMeasure μ0]
    [MeasurableSingletonClass Ω] {L : Ω → ℝ} {M : ℝ} (hM : 0 < M) (hL : Measurable L)
    (hLnn : ∀ y, 0 ≤ L y) (hLbdd : ∀ y, L y ≤ M) (hZ0 : priorZ μ0 L ≠ 0)
    (hZtop : priorZ μ0 L ≠ ⊤) {Kloc : Kernel Ω Ω} [IsMarkovKernel Kloc]
    (hKloc : Kernel.Invariant Kloc (priorTarget μ0 L)) {ω : ENNReal} (hω0 : ω ≠ 0)
    (hω1 : ω ≤ 1) (hlt : (ω * (priorZ μ0 L * ENNReal.ofReal M⁻¹)).toReal < 1)
    {f : Ω → ℂ} (hf : Measurable f) {C : ℝ} (hC : ∀ x, ‖f x‖ ≤ C)
    (hcenter : ∫ y, f y ∂(priorTarget μ0 L) = 0) :
    ∫ x, ‖kernelOp (mixtureStepKernel ω Kloc μ0 L) f x‖ ^ 2 ∂(priorTarget μ0 L)
      ≤ (1 - (ω * (priorZ μ0 L * ENNReal.ofReal M⁻¹)).toReal) ^ 2
        * ∫ x, ‖f x‖ ^ 2 ∂(priorTarget μ0 L) := by
  have hZMtop : priorZ μ0 L * ENNReal.ofReal M⁻¹ ≠ ⊤ :=
    ENNReal.mul_ne_top
      (ne_of_lt (lt_of_le_of_lt (priorZ_le_of_bdd hLbdd) ENNReal.ofReal_lt_top))
      ENNReal.ofReal_ne_top
  have hωtop : ω ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hω1
  have hctop : ω * (priorZ μ0 L * ENNReal.ofReal M⁻¹) ≠ ⊤ :=
    ENNReal.mul_ne_top hωtop hZMtop
  have hc0 : 0 < (ω * (priorZ μ0 L * ENNReal.ofReal M⁻¹)).toReal :=
    ENNReal.toReal_pos
      (ne_of_gt (ENNReal.mul_pos hω0 (ne_of_gt (minorant_coefficient_pos hM hZ0)))) hctop
  haveI : IsProbabilityMeasure (priorTarget μ0 L) := ⟨priorTarget_univ hZ0 hZtop⟩
  haveI : IsMarkovKernel (mixtureStepKernel ω Kloc μ0 L) :=
    mixtureStepKernel_isMarkov (μ0 := μ0) (L := L) (Kloc := Kloc) (ω := ω) hL hω1
  have hinv : Kernel.Invariant (mixtureStepKernel ω Kloc μ0 L) (priorTarget μ0 L) :=
    mixtureStepKernel_invariant (μ0 := μ0) (L := L) (Kloc := Kloc) (ω := ω) hL hω1 hKloc
      (indStepKernel_invariant (μ0 := μ0) (L := L) hL hLnn)
  have hminor : ∀ᵐ x ∂(priorTarget μ0 L),
      ENNReal.ofReal (ω * (priorZ μ0 L * ENNReal.ofReal M⁻¹)).toReal • priorTarget μ0 L
        ≤ mixtureStepKernel ω Kloc μ0 L x := by
    filter_upwards [mixtureStepKernel_minorant_ae (μ0 := μ0) hM hL hLnn hLbdd hZ0 hZtop
      ω Kloc] with x hx
    rwa [ENNReal.ofReal_toReal hctop]
  exact doeblin_l2_contraction_ae (κ := mixtureStepKernel ω Kloc μ0 L) hinv hc0 hlt hminor hf hC
    hcenter

/-! ## §7. A concrete instantiation: a sticky independence sampler on two points

Everything above is stated for an abstract prior `μ0`, likelihood `L` and local kernel.  Here is
one instantiation with closed-form numbers: `Ω = Bool` with the uniform prior and likelihood
`1, 2` (so `Z = 3/2`), bound `M = 2`, and the local kernel `Kernel.id`.  The mixture
`K_ω = (1 − ω) · id + ω · K_ind` is then the **sticky independence sampler**: with weight `ω` it
makes an independence move, otherwise it stays put.  At `ω = 1/2` the Doeblin coefficient is
`ω Z/M = 3/8`, so the centred `L²(π)` rate is `1 − 3/8 = 5/8`.

The point of the section is that the general theorem runs end to end: `priorZ` is computed from
the two-point measure, `Kernel.id` supplies the invariant local kernel (its invariance is
`Measure.bind_dirac`), and the strictness hypothesis `ω Z/M < 1` becomes the number `3/8 < 1`. -/

/-- The concrete two-point prior: the uniform probability on `Bool`. -/
noncomputable def stickyPrior : Measure Bool :=
  ENNReal.ofReal (1 / 2) • Measure.dirac false + ENNReal.ofReal (1 / 2) • Measure.dirac true

instance : IsProbabilityMeasure stickyPrior := by
  refine ⟨?_⟩
  unfold stickyPrior
  rw [Measure.add_apply, Measure.smul_apply, Measure.smul_apply, measure_univ, measure_univ]
  simp only [smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

/-- The concrete likelihood: `1` at `false` and `2` at `true`. -/
def stickyL : Bool → ℝ := fun b => if b then 2 else 1

theorem measurable_stickyL : Measurable stickyL := measurable_of_finite _

/-- **`Z = 3/2`.**  The unnormalised target mass is the prior average of the likelihood. -/
theorem priorZ_stickyPrior : priorZ stickyPrior stickyL = ENNReal.ofReal (3 / 2) := by
  unfold priorZ stickyPrior
  rw [lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure, lintegral_dirac,
    lintegral_dirac]
  simp only [stickyL, smul_eq_mul]
  rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2),
    ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2),
    ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

/-- **The Doeblin coefficient is `3/8`:** `ω Z/M = (1/2) · (3/2) / 2`. -/
theorem stickyMixture_coefficient :
    ((ENNReal.ofReal (1 / 2)) * (priorZ stickyPrior stickyL * ENNReal.ofReal (2⁻¹))).toReal
      = 3 / 8 := by
  rw [priorZ_stickyPrior, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_ofReal (by norm_num),
    ENNReal.toReal_ofReal (by norm_num)]
  norm_num

/-- **The mixture is sticky:** with local kernel `Kernel.id` its fiber at `x` is
`(1 − ω) δ_x + ω K_ind(x)` — the chain stays at `x` with weight `1 − ω`. -/
theorem stickyMixture_apply (ω : ENNReal) (x : Bool) :
    mixtureStepKernel ω (Kernel.id : Kernel Bool Bool) stickyPrior stickyL x
      = (1 - ω) • Measure.dirac x + ω • indStep stickyPrior stickyL x := by
  rw [mixtureStepKernel_apply measurable_stickyL x, Kernel.id_apply]
  rfl

/-- **The numeric rate.**  For the two-point target above, the sticky independence sampler at
`ω = 1/2` contracts every bounded centred `L²(π)` observable by `5/8` per step:
`∫‖Pf‖² dπ ≤ (5/8)² ∫‖f‖² dπ`. -/
theorem stickyMixture_contraction (f : Bool → ℂ) (hf : Measurable f) {C : ℝ}
    (hC : ∀ x, ‖f x‖ ≤ C) (hcenter : ∫ y, f y ∂(priorTarget stickyPrior stickyL) = 0) :
    ∫ x, ‖kernelOp (mixtureStepKernel (ENNReal.ofReal (1 / 2)) Kernel.id stickyPrior stickyL)
        f x‖ ^ 2 ∂(priorTarget stickyPrior stickyL)
      ≤ (5 / 8) ^ 2 * ∫ x, ‖f x‖ ^ 2 ∂(priorTarget stickyPrior stickyL) := by
  have hLnn : ∀ y, 0 ≤ stickyL y := by
    intro y; unfold stickyL; split <;> norm_num
  have hLbdd : ∀ y, stickyL y ≤ 2 := by
    intro y; unfold stickyL; split <;> norm_num
  have hZ0 : priorZ stickyPrior stickyL ≠ 0 := by rw [priorZ_stickyPrior]; norm_num
  have hZtop : priorZ stickyPrior stickyL ≠ ⊤ := by
    rw [priorZ_stickyPrior]; exact ENNReal.ofReal_ne_top
  have hinv : Kernel.Invariant (Kernel.id : Kernel Bool Bool)
      (priorTarget stickyPrior stickyL) := by
    rw [Kernel.Invariant]
    exact Measure.bind_dirac
  have hlt : ((ENNReal.ofReal (1 / 2)) *
      (priorZ stickyPrior stickyL * ENNReal.ofReal (2⁻¹))).toReal < 1 := by
    rw [stickyMixture_coefficient]; norm_num
  have hmain := mixtureStepKernel_l2_contraction (μ0 := stickyPrior) (L := stickyL) (M := 2)
    (Kloc := Kernel.id) (ω := ENNReal.ofReal (1 / 2)) (by norm_num) measurable_stickyL hLnn hLbdd
    hZ0 hZtop hinv (by simp) (by rw [ENNReal.ofReal_le_one]; norm_num) hlt hf hC hcenter
  convert hmain using 2
  rw [stickyMixture_coefficient]
  norm_num

end BookProof.MCMC.PriorRefreshDoeblin
