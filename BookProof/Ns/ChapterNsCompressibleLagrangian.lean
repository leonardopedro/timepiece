import Mathlib
import BookProof.ChapterSecondQuantizationFriedrichs
import BookProof.ChapterNsAdvectionConvolution
import BookProof.Ns.ChapterNsOneBodyDGamma
import BookProof.Ns.ChapterNsLagrangianComparisonEsa
import BookProof.Phi4.ChapterScalarMomentumConstraint
import BookProof.Toolbox.ChapterFockStatisticsCompletion

/-!
# Unconstrained Compressible Lagrangian Navier–Stokes (`NS-C1`–`NS-C3`, `NS-F1`, `NS-F2`)

This module formalizes the **most general unconstrained (compressible, no `div u = 0` /
`det F = 1` constraint) Lagrangian Navier–Stokes theory** inside `book.tex`'s nested-Fock /
Mehler / SIRK formalism:

1. **Part 1 — Exact barotropic thermodynamics & Legendre duality (`NS-C1`):**
   `BarotropicEOS`, kinematic mass conservation `ρ(J) = ρ₀ / J`, stored energy
   `W(J) = ρ₀ e(ρ₀ / J)`, variational pressure `-W'(J) = p(ρ₀ / J)`
   (`hasDerivAt_storedEnergy`, no Lagrange multiplier and no `det F = 1` constraint), enthalpy
   `h'(ρ) = p'(ρ) / ρ` (`hasDerivAt_enthalpy`), polytropic EOS (`e(ρ) = K/(γ-1) ρ^{γ-1}`,
   `γ > 1`), strict positivity of pressure and sound speed, strict convexity of `W(J)`,
   cavitation divergence `W(J) → +∞` as `J → 0⁺` (`polytropic_cavitation_tendsto_atTop`), and
   `weaklyCompressibleEOS` identifying `NsLagrangianDetFL`'s penalty `V_κ` as the
   quadratic-in-`(J - 1)` special case.
2. **Part 2 — Unconstrained compressible Galerkin Lagrangian Koopman ESA (`NS-C2`):**
   `CompLagNsData K` generalizes `LagNsData K` to an arbitrary nonnegative real-coefficient
   polynomial barotropic/elastic material potential `pot : MvPolynomial (DIdx K) ℂ` and full
   shear `μ ≥ 0` + bulk `ζ ≥ 0` viscous dissipation `Φ_k(v) = μ|k|²|v|² + (ζ + μ/3)(k·v)² ≥ 0`.
   Proves `compLagFlux_eq`, `compLagDiv_eq`, **unconditional** `compLagComparison_esa` and
   `compLagKoopman_esa`, unique Stone flow `compLagKoopman_inner_flow`, outer second-quantized
   ESA `compLagKoopman_dGamma_esa` and `compLagKoopman_hbosonicFock_esa`, and exact recovery
   of `NsLagrangianDetFL` via `compLagData_of_penalty`.
3. **Part 3 — Continuous-momentum acoustic fiber `L²(ℝ³_k × ℝ_s)` (`NS-C1`, `NS-F1`, `NS-F2`):**
   `nsAcousticModel c : Model 4 1 3` with `h_ac = ½ π_s² + ½ ∑_j (c k_j s)²`, proving inner and
   outer ESA, uniqueness of self-adjoint extensions, Friedrichs conservation
   `Γ(e^{-it h_F}) = e^{-it (dΓ(h))_F}` (`nsAcoustic_outerStoneFlow_eq_gammaBosonic`),
   **provably gapless** acoustic dispersion `ω(k) = |c|‖k‖ → 0` (`nsAcoustic_ir_no_gap`),
   center-of-mass translation unitaries commuting with inner/outer Stone flows, Dirac `L²`
   obstructions, `DensityMix` return-amplitude invariance, and Borel PVMs `nsAcousticInnerPvm` /
   `nsAcousticOuterPvm` with `(nsAcousticOuterPvm c).p {0} = vacuumProj` for `c ≠ 0`.
4. **Part 4 — Compressible Schwartz momentum-space convolution (`NS-C3`) & `spHam` Friedrichs
   conservation (`NS-F1`):**
   `fourier_densityWeightedPressure_convolution`, `fourier_gradProd_convolution`, and
   `nsSp_outerStoneFlow_eq_gammaBosonic`.

## Honest boundary

Unconditional ESA holds for any nonnegative polynomial material potential `pot` at finite mode
set `K` and for the continuous-momentum acoustic fiber `nsAcousticModel c`. Non-polynomial
polytropic cavitation (`J → 0⁺`), shocks, the Eulerian nonlinear comparison operator `N_NS`,
and classical Clay Navier–Stokes PDE regularity (`Contention D5`) remain open.
-/

namespace BookProof.NsCompressibleLagrangian

open MeasureTheory Complex MvPolynomial Filter Topology SchwartzMap FourierTransform LineDeriv
open BookProof.HermiteProductCore BookProof.YangMillsHermite BookProof.FarisLavine
open BookProof.YangMillsNonAbelianEsa BookProof.NsKoopman BookProof.KoopmanLyapunov
open BookProof.NsLagrangianDet BookProof.NsLagrangianDetFL BookProof.NsLagrangianComparisonEsa
open BookProof.NsAdvectionConvolution BookProof.NsOneBody
open BookProof.Phi4
open BookProof.EsaClosure BookProof.StoneBridge BookProof.ChapterStoneResolvent
open BookProof.ChapterPvmMeasure BookProof.ChapterSpectralPvmGeneral
open BookProof.ChapterCayleyTransform BookProof.ChapterCayleySpectralModel
open BookProof.ChapterSpectralMultiplication BookProof.ChapterBorelFunctionalCalculus
open BookProof.FriedrichsExtension BookProof.FriedrichsCanonical
open BookProof.SecondQuantizationFriedrichs BookProof.TensorCore BookProof.DirectSumEsa
open BookProof.FockStatistics BookProof.SecondQuantizationCore BookProof.ReducedEsa
open BookProof.TensorPerm
open scoped BigOperators InnerProductSpace ComplexOrder ENNReal

noncomputable section

/-! ## Part 1 — Exact barotropic thermodynamics & Legendre duality (`NS-C1`) -/

/-- A smooth barotropic equation of state in Lagrangian material coordinates:
reference density `ρ₀ > 0`, specific internal energy `e(ρ)`, and derivative `e'(ρ)`.
No incompressibility constraint `det F = 1` is imposed. -/
structure BarotropicEOS where
  /-- Reference material density `ρ₀`. -/
  rho0 : ℝ
  /-- Specific internal energy `e(ρ)`. -/
  energy : ℝ → ℝ
  /-- Derivative `e'(ρ)` for positive density `ρ > 0`. -/
  energyDeriv : ℝ → ℝ
  rho0_pos : 0 < rho0
  hasDerivAt_energy : ∀ {ρ : ℝ}, 0 < ρ → HasDerivAt energy (energyDeriv ρ) ρ

namespace BarotropicEOS

variable (E : BarotropicEOS)

/-- Kinematic mass conservation: `ρ(J) = ρ₀ / J`. -/
def density (J : ℝ) : ℝ := E.rho0 / J

/-- Material stored energy density per unit reference volume: `W(J) = ρ₀ e(ρ₀ / J)`. -/
def storedEnergy (J : ℝ) : ℝ := E.rho0 * E.energy (E.density J)

/-- Thermodynamic pressure: `p(ρ) = ρ² e'(ρ)`. -/
def pressure (ρ : ℝ) : ℝ := ρ ^ 2 * E.energyDeriv ρ

/-- Specific enthalpy: `h(ρ) = e(ρ) + p(ρ) / ρ`. -/
def enthalpy (ρ : ℝ) : ℝ := E.energy ρ + E.pressure ρ / ρ

/-- **Variational pressure law (no Lagrange multiplier):** `-W'(J) = p(ρ₀ / J)` for all `J > 0`. -/
theorem hasDerivAt_storedEnergy {J : ℝ} (hJ : 0 < J) :
    HasDerivAt E.storedEnergy (-E.pressure (E.density J)) J := by
  have hrho : 0 < E.density J := div_pos E.rho0_pos hJ
  have hd : HasDerivAt E.density (-E.rho0 / J ^ 2) J := by
    unfold density
    have hinv : HasDerivAt (fun x : ℝ => x⁻¹) (-(J ^ 2)⁻¹) J := hasDerivAt_inv hJ.ne'
    simpa [div_eq_mul_inv, mul_neg, neg_div] using hinv.const_mul E.rho0
  have hcomp := (E.hasDerivAt_energy hrho).comp J hd
  have hmul := hcomp.const_mul E.rho0
  convert hmul using 1
  unfold pressure density
  field_simp [hJ.ne']

/-- **Enthalpy differential law:** `h'(ρ) = p'(ρ) / ρ` for any `C¹` pressure law. -/
theorem hasDerivAt_enthalpy {ρ p' : ℝ} (hρ : 0 < ρ) (hp : HasDerivAt E.pressure p' ρ) :
    HasDerivAt E.enthalpy (p' / ρ) ρ := by
  have he := E.hasDerivAt_energy hρ
  have hq : HasDerivAt (fun r : ℝ => E.pressure r / r)
      ((p' * ρ - E.pressure ρ * 1) / ρ ^ 2) ρ :=
    hp.div (hasDerivAt_id ρ) hρ.ne'
  have hsum := he.add hq
  convert hsum using 1
  unfold pressure
  field_simp [hρ.ne']
  ring

/-- Lagrangian kinetic + barotropic potential energy density for material momentum `π`. -/
def hamDensity (π : Fin 3 → ℝ) (J : ℝ) : ℝ :=
  (∑ i : Fin 3, π i ^ 2) / (2 * E.rho0) + E.storedEnergy J

/-- Legendre duality: substituting `π = ρ₀ v` recovers `½ ρ₀ |v|² + W(J)`. -/
theorem hamDensity_legendre (v : Fin 3 → ℝ) (J : ℝ) :
    E.hamDensity (fun i => E.rho0 * v i) J =
      (1 / 2) * E.rho0 * ∑ i : Fin 3, v i ^ 2 + E.storedEnergy J := by
  unfold hamDensity
  have hsum : ∑ i : Fin 3, (E.rho0 * v i) ^ 2 = E.rho0 ^ 2 * ∑ i : Fin 3, v i ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [hsum]
  have hne : E.rho0 ≠ 0 := E.rho0_pos.ne'
  field_simp [hne]

end BarotropicEOS

/-- **Polytropic barotropic EOS:** `e(ρ) = (K / (γ - 1)) ρ^{γ - 1}` for `γ > 1`, `K > 0`, `ρ₀ > 0`. -/
def polytropicEOS (ρ₀ K γ : ℝ) (hρ₀ : 0 < ρ₀) (hγ : 1 < γ) : BarotropicEOS where
  rho0 := ρ₀
  energy ρ := K / (γ - 1) * ρ ^ (γ - 1)
  energyDeriv ρ := K * ρ ^ (γ - 2)
  rho0_pos := hρ₀
  hasDerivAt_energy {ρ} hρ := by
    have hpow := Real.hasDerivAt_rpow_const (Or.inl hρ.ne') (p := γ - 1)
    have h := hpow.const_mul (K / (γ - 1))
    convert h using 1
    have hsub : γ - 1 - 1 = γ - 2 := by ring
    have hne : γ - 1 ≠ 0 := by linarith
    rw [hsub]
    field_simp [hne]

/-- Polytropic pressure law: `p(ρ) = K ρ^γ`. -/
theorem polytropic_pressure (ρ₀ K γ ρ : ℝ) (hρ₀ : 0 < ρ₀) (hγ : 1 < γ) (hρ : 0 < ρ) :
    (polytropicEOS ρ₀ K γ hρ₀ hγ).pressure ρ = K * ρ ^ γ := by
  unfold BarotropicEOS.pressure polytropicEOS
  simp only
  have h1 : ρ ^ 2 * ρ ^ (γ - 2) = ρ ^ ((2 : ℝ) + (γ - 2)) := by
    rw [← Real.rpow_natCast ρ 2, ← Real.rpow_add hρ]
    norm_cast
  have h2 : (2 : ℝ) + (γ - 2) = γ := by ring
  calc ρ ^ 2 * (K * ρ ^ (γ - 2)) = K * (ρ ^ 2 * ρ ^ (γ - 2)) := by ring
    _ = K * ρ ^ γ := by rw [h1, h2]

/-- Polytropic sound speed squared `c² = p'(ρ) = K γ ρ^{γ - 1} > 0`. -/
theorem polytropic_soundSpeed_pos (K γ ρ : ℝ) (hK : 0 < K)
    (hγ : 1 < γ) (hρ : 0 < ρ) :
    0 < K * γ * ρ ^ (γ - 1) :=
  mul_pos (mul_pos hK (by linarith)) (Real.rpow_pos_of_pos hρ _)

/-- Strict convexity of the polytropic stored energy: `W''(J) = K γ ρ₀^γ J^{-(γ+1)} > 0`. -/
theorem polytropic_hasDerivAt_negPressure (ρ₀ K γ J : ℝ) (hρ₀ : 0 < ρ₀) (hK : 0 < K)
    (hγ : 1 < γ) (hJ : 0 < J) :
    HasDerivAt (fun x => -(polytropicEOS ρ₀ K γ hρ₀ hγ).pressure (ρ₀ / x))
      (K * γ * ρ₀ ^ γ * J ^ (-(γ + 1))) J ∧ 0 < K * γ * ρ₀ ^ γ * J ^ (-(γ + 1)) := by
  have heq : Set.EqOn (fun x => -(polytropicEOS ρ₀ K γ hρ₀ hγ).pressure (ρ₀ / x))
      (fun x => -(K * ρ₀ ^ γ) * x ^ (-γ)) (Set.Ioi 0) := by
    intro x hx
    dsimp only
    rw [polytropic_pressure ρ₀ K γ (ρ₀ / x) hρ₀ hγ (div_pos hρ₀ hx)]
    rw [Real.div_rpow hρ₀.le hx.le, Real.rpow_neg hx.le, div_eq_mul_inv]
    ring
  have hpow := Real.hasDerivAt_rpow_const (Or.inl hJ.ne') (p := -γ)
  have hd : HasDerivAt (fun x => -(K * ρ₀ ^ γ) * x ^ (-γ))
      (K * γ * ρ₀ ^ γ * J ^ (-(γ + 1))) J := by
    convert hpow.const_mul (-(K * ρ₀ ^ γ)) using 1
    have hsub : -γ - 1 = -(γ + 1) := by ring
    rw [hsub]; ring
  refine ⟨hd.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem (Ioi_mem_nhds hJ) heq), ?_⟩
  exact mul_pos (mul_pos (mul_pos hK (by linarith)) (Real.rpow_pos_of_pos hρ₀ _))
    (Real.rpow_pos_of_pos hJ _)

/-- **Cavitation boundary:** the polytropic stored energy diverges `W(J) → +∞` as `J → 0⁺`. -/
theorem polytropic_cavitation_tendsto_atTop (ρ₀ K γ : ℝ) (hρ₀ : 0 < ρ₀) (hK : 0 < K)
    (hγ : 1 < γ) :
    Tendsto (polytropicEOS ρ₀ K γ hρ₀ hγ).storedEnergy (nhdsWithin 0 (Set.Ioi 0)) atTop := by
  have hposC : 0 < ρ₀ * (K / (γ - 1)) := mul_pos hρ₀ (div_pos hK (by linarith))
  have hposG : 0 < γ - 1 := by linarith
  have hdiv : Tendsto (fun J : ℝ => ρ₀ / J) (nhdsWithin 0 (Set.Ioi 0)) atTop := by
    have hinv : Tendsto (fun J : ℝ => J⁻¹) (nhdsWithin 0 (Set.Ioi 0)) atTop :=
      tendsto_inv_nhdsGT_zero
    simpa [div_eq_mul_inv] using hinv.const_mul_atTop hρ₀
  have hpow : Tendsto (fun J : ℝ => (ρ₀ / J) ^ (γ - 1)) (nhdsWithin 0 (Set.Ioi 0)) atTop :=
    (tendsto_rpow_atTop hposG).comp hdiv
  have hmul : Tendsto (fun J : ℝ => (ρ₀ * (K / (γ - 1))) * (ρ₀ / J) ^ (γ - 1))
      (nhdsWithin 0 (Set.Ioi 0)) atTop := hpow.const_mul_atTop hposC
  refine hmul.congr fun J => ?_
  unfold BarotropicEOS.storedEnergy BarotropicEOS.density polytropicEOS
  ring

/-- **General cavitation barrier:** any stored energy that diverges as `J → 0⁺` exceeds every
bound on a right-neighbourhood of `0`; bounded-energy states stay away from `J = 0`. -/
theorem cavitation_barrier_of_tendsto_atTop (W : ℝ → ℝ)
    (hW : Tendsto W (nhdsWithin 0 (Set.Ioi 0)) atTop) (M : ℝ) :
    ∃ δ > 0, ∀ J : ℝ, 0 < J → J < δ → M < W J := by
  have hev : ∀ᶠ J in nhdsWithin 0 (Set.Ioi 0), M < W J :=
    hW.eventually (eventually_atTop.mpr
      ⟨M + 1, fun y hy => lt_of_lt_of_le (lt_add_one M) hy⟩)
  rw [eventually_nhdsWithin_iff] at hev
  rw [Metric.eventually_nhds_iff] at hev
  obtain ⟨δ, hδ, h⟩ := hev
  refine ⟨δ, hδ, fun J hJ0 hJδ => h ?_ (Set.mem_Ioi.mpr hJ0)⟩
  rw [Real.dist_eq, sub_zero, abs_of_pos hJ0]
  exact hJδ

/-- Polytropic cavitation barrier: for every energy bound `M` there is `δ > 0` such that
`M < W(J)` whenever `0 < J < δ`. -/
theorem polytropic_cavitation_barrier (ρ₀ K γ : ℝ) (hρ₀ : 0 < ρ₀) (hK : 0 < K)
    (hγ : 1 < γ) (M : ℝ) :
    ∃ δ > 0, ∀ J : ℝ, 0 < J → J < δ →
      M < (polytropicEOS ρ₀ K γ hρ₀ hγ).storedEnergy J :=
  cavitation_barrier_of_tendsto_atTop _
    (polytropic_cavitation_tendsto_atTop ρ₀ K γ hρ₀ hK hγ) M

/-- **Weakly compressible quadratic-in-`(J - 1)` EOS** recovering the penalty `V_κ`. -/
def weaklyCompressibleEnergy (κ : ℝ) (J : ℝ) : ℝ := (κ / 2) * (J - 1) ^ 2

theorem weaklyCompressibleEnergy_nonneg {κ : ℝ} (hκ : 0 ≤ κ) (J : ℝ) :
    0 ≤ weaklyCompressibleEnergy κ J := by
  unfold weaklyCompressibleEnergy; positivity

theorem hasDerivAt_weaklyCompressibleEnergy (κ J : ℝ) :
    HasDerivAt (weaklyCompressibleEnergy κ) (κ * (J - 1)) J := by
  unfold weaklyCompressibleEnergy
  have h1 : HasDerivAt (fun x : ℝ => (x - 1) ^ 2) (2 * (J - 1)) J := by
    simpa using ((hasDerivAt_id J).sub_const 1).pow 2
  convert h1.const_mul (κ / 2) using 1
  ring

/-- **Weakly compressible pressure (`CHECK 26`):** `p = -dW/dJ = κ(1 - J)`. -/
theorem hasDerivAt_weaklyCompressiblePressure (κ J : ℝ) :
    HasDerivAt (fun x => -weaklyCompressibleEnergy κ x) (κ * (1 - J)) J := by
  have h := (hasDerivAt_weaklyCompressibleEnergy κ J).neg
  convert h using 1
  ring

/-- Weakly compressible stored energy in the density variable: `ρ₀ e = W(J)` at `ρ = ρ₀/J`. -/
theorem weaklyCompressibleEnergyRho_stored (κ ρ₀ J : ℝ) (hρ₀ : ρ₀ ≠ 0) (hJ : J ≠ 0) :
    ρ₀ * ((κ / (2 * ρ₀)) * (ρ₀ / (ρ₀ / J) - 1) ^ 2) = weaklyCompressibleEnergy κ J := by
  unfold weaklyCompressibleEnergy
  field_simp [hρ₀, hJ]

/-- **Weakly compressible sound speed (`CHECK 27`):** `dp/dρ = κ ρ₀ / ρ²`. -/
theorem hasDerivAt_weaklyCompressiblePressureRho (κ ρ₀ ρ : ℝ) (hρ : ρ ≠ 0) :
    HasDerivAt (fun r => κ * (1 - ρ₀ / r)) (κ * ρ₀ / ρ ^ 2) ρ := by
  have hinv : HasDerivAt (fun r : ℝ => r⁻¹) (-(ρ ^ 2)⁻¹) ρ := hasDerivAt_inv hρ
  have hdiv : HasDerivAt (fun r : ℝ => ρ₀ / r) (-ρ₀ / ρ ^ 2) ρ := by
    have h := hinv.const_mul ρ₀
    convert h using 1
    field_simp [hρ]
  have h := ((hasDerivAt_const ρ (1 : ℝ)).sub hdiv).const_mul κ
  convert h using 1
  ring

/-- At the reference density the weak sound speed squared is `κ / ρ₀`. -/
theorem weaklyCompressible_soundSpeed_at_rho0 (κ ρ₀ : ℝ) (hρ₀ : ρ₀ ≠ 0) :
    κ * ρ₀ / ρ₀ ^ 2 = κ / ρ₀ := by
  field_simp [hρ₀]

/-- **Weakly compressible incompressible limit (`CHECK 28`):** `J = 1 - p/κ` when
`p = κ(1 - J)` and `κ ≠ 0`. -/
theorem weaklyCompressible_J_of_pressure (κ J : ℝ) (hκ : κ ≠ 0) :
    1 - (κ * (1 - J)) / κ = J := by
  field_simp [hκ]
  ring

/-! ## Part 1b — Non-barotropic thermodynamics & entropy production (`NSA-3` Lean) -/

/-- **Non-barotropic equation of state** `e(ρ, s)` on `ρ > 0`: pressure
`p = ρ² ∂_ρ e|_s`, temperature `T = ∂_s e|_ρ`. -/
structure NonBarotropicEOS where
  rho0 : ℝ
  rho0_pos : 0 < rho0
  energy : ℝ → ℝ → ℝ
  energyDerivRho : ℝ → ℝ → ℝ
  energyDerivS : ℝ → ℝ → ℝ
  hasDerivAt_rho {ρ s : ℝ} (hρ : 0 < ρ) :
    HasDerivAt (fun r => energy r s) (energyDerivRho ρ s) ρ
  hasDerivAt_s (ρ s : ℝ) :
    HasDerivAt (fun σ => energy ρ σ) (energyDerivS ρ s) s

namespace NonBarotropicEOS

variable (E : NonBarotropicEOS)

/-- Thermodynamic pressure `p = ρ² ∂_ρ e|_s`. -/
def pressure (ρ s : ℝ) : ℝ := ρ ^ 2 * E.energyDerivRho ρ s

/-- Thermodynamic temperature `T = ∂_s e|_ρ`. -/
def temperature (ρ s : ℝ) : ℝ := E.energyDerivS ρ s

/-- **Pressure law (`CHECK 20`):** `p = ρ² (∂e/∂ρ)_s`. -/
theorem pressure_eq (ρ s : ℝ) :
    E.pressure ρ s = ρ ^ 2 * E.energyDerivRho ρ s := rfl

/-- The density derivative of `e` at fixed entropy equals `p / ρ²`. -/
theorem hasDerivAt_rho_pressure {ρ s : ℝ} (hρ : 0 < ρ) :
    HasDerivAt (fun r => E.energy r s) (E.pressure ρ s / ρ ^ 2) ρ := by
  have h := E.hasDerivAt_rho (s := s) hρ
  convert h using 1
  unfold pressure
  field_simp [hρ.ne']

/-- The entropy derivative of `e` at fixed density is the temperature `T`. -/
theorem hasDerivAt_s_temperature (ρ s : ℝ) :
    HasDerivAt (fun σ => E.energy ρ σ) (E.temperature ρ s) s := by
  simpa [temperature] using E.hasDerivAt_s ρ s

/-- **Gibbs law (`CHECK 21`):** `de = (p/ρ²) dρ + T ds` with `T = ∂_s e|_ρ`. -/
theorem gibbs_form_eq (ρ s dρ ds : ℝ) (hρ : ρ ≠ 0) :
    (E.pressure ρ s / ρ ^ 2) * dρ + E.temperature ρ s * ds =
      E.energyDerivRho ρ s * dρ + E.energyDerivS ρ s * ds := by
  unfold pressure temperature
  field_simp [hρ]

/-- Along a density path with fixed entropy, `Ė = (∂_ρ e) ρ̇`. -/
theorem hasDerivAt_energy_rhoOnly {ρ : ℝ → ℝ} {s t ρdot : ℝ}
    (hρpos : 0 < ρ t) (hρ : HasDerivAt ρ ρdot t) :
    HasDerivAt (fun τ => E.energy (ρ τ) s) (E.energyDerivRho (ρ t) s * ρdot) t :=
  (E.hasDerivAt_rho hρpos).comp t hρ

/-- Along an entropy path with fixed density, `Ė = T ṡ`. -/
theorem hasDerivAt_energy_sOnly {s : ℝ → ℝ} {ρ t sdot : ℝ}
    (hs : HasDerivAt s sdot t) :
    HasDerivAt (fun τ => E.energy ρ (s τ)) (E.energyDerivS ρ (s t) * sdot) t :=
  (E.hasDerivAt_s ρ (s t)).comp t hs

/-- **Entropy production (`CHECK 22`):** if `ṡ = Φ / (ρ T)`, then `ρ T ṡ = Φ`. -/
theorem entropy_production_eq {ρ T Φ sdot : ℝ} (hρ : ρ ≠ 0) (hT : T ≠ 0)
    (hsdot : sdot = Φ / (ρ * T)) : ρ * T * sdot = Φ := by
  rw [hsdot]
  field_simp [hρ, hT]

/-- The temperature-weighted entropy rate is the viscous dissipation over density. -/
theorem viscous_energy_rate {ρ s Φ sdot : ℝ} (hρ : ρ ≠ 0)
    (hT : E.temperature ρ s ≠ 0)
    (hsdot : sdot = Φ / (ρ * E.temperature ρ s)) :
    E.temperature ρ s * sdot = Φ / ρ := by
  have h := entropy_production_eq (ρ := ρ) (T := E.temperature ρ s)
    (Φ := Φ) (sdot := sdot) hρ hT hsdot
  rw [← h]
  field_simp [hρ]

end NonBarotropicEOS

/-! ## Part 1c — Material shear tensor & viscous dissipation (`CHECK 23–24`) -/

/-- Material-coordinate shear tensor `S_ij = du_ij + du_ji - (2/3)(div u)δ_ij`, with
`div u = ∑_l du_ll`. -/
def shearTensor (du : Fin 3 → Fin 3 → ℝ) (i j : Fin 3) : ℝ :=
  du i j + du j i - (2 / 3 : ℝ) * (∑ l : Fin 3, du l l) * (if i = j then 1 else 0)

/-- The shear tensor is symmetric. -/
theorem shearTensor_symm (du : Fin 3 → Fin 3 → ℝ) (i j : Fin 3) :
    shearTensor du i j = shearTensor du j i := by
  unfold shearTensor
  by_cases h : i = j
  · subst h; rfl
  · have hji : j ≠ i := fun h' => h h'.symm
    simp [h, hji]
    ring

/-- **Trace-free shear tensor (`CHECK 23`):** `∑_i S_ii = 0`. -/
theorem shearTensor_trace_zero (du : Fin 3 → Fin 3 → ℝ) :
    ∑ i : Fin 3, shearTensor du i i = 0 := by
  simp [Fin.sum_univ_three, shearTensor]
  ring

/-- **Symmetric shear square (`CHECK 24`):** the full nine-entry square collapses to the
three diagonal squares plus twice the three off-diagonal squares. -/
theorem shearTensor_sum_sq_eq_six (du : Fin 3 → Fin 3 → ℝ) :
    (∑ i : Fin 3, ∑ j : Fin 3, (shearTensor du i j) ^ 2) =
      (shearTensor du 0 0) ^ 2 + (shearTensor du 1 1) ^ 2 + (shearTensor du 2 2) ^ 2 +
        2 * ((shearTensor du 0 1) ^ 2 + (shearTensor du 0 2) ^ 2 +
          (shearTensor du 1 2) ^ 2) := by
  simp only [Fin.sum_univ_three]
  have h01 : shearTensor du 1 0 = shearTensor du 0 1 := (shearTensor_symm du 1 0)
  have h02 : shearTensor du 2 0 = shearTensor du 0 2 := (shearTensor_symm du 2 0)
  have h12 : shearTensor du 2 1 = shearTensor du 1 2 := (shearTensor_symm du 2 1)
  rw [h01, h02, h12]
  ring

/-- Material viscous dissipation tensor
`Φ = μ ∑_{ij} S_ij² + ζ (div u)²`. -/
def viscousDissipation (μ ζ : ℝ) (du : Fin 3 → Fin 3 → ℝ) : ℝ :=
  μ * (∑ i : Fin 3, ∑ j : Fin 3, (shearTensor du i j) ^ 2) +
    ζ * (∑ i : Fin 3, du i i) ^ 2

/-- **Sum-of-squares dissipation (`CHECK 24`):** for `μ ≥ 0` and `ζ ≥ 0`, `Φ ≥ 0`. -/
theorem viscousDissipation_nonneg {μ ζ : ℝ} (hμ : 0 ≤ μ) (hζ : 0 ≤ ζ)
    (du : Fin 3 → Fin 3 → ℝ) : 0 ≤ viscousDissipation μ ζ du := by
  unfold viscousDissipation
  have hsum : 0 ≤ ∑ i : Fin 3, ∑ j : Fin 3, (shearTensor du i j) ^ 2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  exact add_nonneg (mul_nonneg hμ hsum) (mul_nonneg hζ (sq_nonneg _))

/-! ## Part 2 — Unconstrained compressible Galerkin Lagrangian Koopman ESA (`NS-C2`) -/

/-- **Unconstrained compressible Lagrangian Navier–Stokes data** at finite mode set `K`:
arbitrary nonnegative real-coefficient polynomial barotropic/elastic potential `pot`, shear
viscosity `μ ≥ 0`, and bulk viscosity `ζ ≥ 0` (no `det F = 1` constraint). -/
structure CompLagNsData (K : Type*) [Fintype K] where
  /-- Base wave vectors `k ∈ ℝ³`. -/
  kvec : K → Fin 3 → ℝ
  /-- Shear viscosity `μ ≥ 0`. -/
  mu : ℝ
  /-- Bulk viscosity `ζ ≥ 0`. -/
  zeta : ℝ
  mu_nonneg : 0 ≤ mu
  zeta_nonneg : 0 ≤ zeta
  /-- Arbitrary nonnegative real-coefficient barotropic/elastic potential in `ξ`. -/
  pot : MvPolynomial (DIdx K) ℂ
  pot_real : map (starRingEnd ℂ) pot = pot
  pot_nonneg : ∀ x : DIdx K → ℝ,
    0 ≤ (MvPolynomial.eval (fun i => ((x i : ℝ) : ℂ)) pot).re

namespace CompLagNsData

variable {K : Type*} [Fintype K] (S : CompLagNsData K)

/-- Stokes eigenvalue `|k|²`. -/
def lam (j : DIdx K) : ℝ := ∑ c : Fin 3, S.kvec j.1 c ^ 2

theorem lam_nonneg (j : DIdx K) : 0 ≤ S.lam j :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- Longitudinal viscosity coefficient `ζ + μ/3 ≥ 0` entering `μ|k|²|v|² + (ζ + μ/3)(k·v)²`. -/
def bulkCoef : ℝ := S.zeta + S.mu / 3

theorem bulkCoef_nonneg : 0 ≤ S.bulkCoef := by
  unfold bulkCoef; linarith [S.mu_nonneg, S.zeta_nonneg]

/-- The `k`-dot-`v` linear form for mode `k` and real/imaginary slot `b`. -/
def kdotv (k : K) (b : Bool) : MvPolynomial (PIdx K) ℂ :=
  ∑ c : Fin 3, ((S.kvec k c : ℝ) : ℂ) • X (true, (k, c, b))

/-- Compressible viscous damping on velocity coordinate `(k, c, b)`:
`μ |k|² v_{k,c,b} + (ζ + μ/3) k_c (k · v_{k,·,b})`. -/
def viscForce (j : DIdx K) : MvPolynomial (PIdx K) ℂ :=
  ((S.mu * S.lam j : ℝ) : ℂ) • X (true, j) +
    ((S.bulkCoef * S.kvec j.1 j.2.1 : ℝ) : ℂ) • S.kdotv j.1 j.2.2

/-- Total viscous dissipation polynomial `Φ(v) = μ ∑ |k|² v² + (ζ + μ/3) ∑_{k,b} (k · v_{k,b})²`. -/
def viscPhi : MvPolynomial (PIdx K) ℂ :=
  (∑ j : DIdx K, ((S.mu * S.lam j : ℝ) : ℂ) •
      ((X (true, j) : MvPolynomial (PIdx K) ℂ) * X (true, j))) +
    ∑ k : K, ∑ b : Bool, ((S.bulkCoef : ℝ) : ℂ) • (S.kdotv k b * S.kdotv k b)

/-- Material potential lifted to phase space `PIdx K`. -/
def potP : MvPolynomial (PIdx K) ℂ := rename dispVar S.pot

omit [Fintype K] in
theorem pderiv_vel_rename (j : DIdx K) (p : MvPolynomial (DIdx K) ℂ) :
    pderiv ((true, j) : PIdx K) (rename dispVar p) = 0 := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp, dispVar]

theorem pderiv_vel_potP (j : DIdx K) : pderiv ((true, j) : PIdx K) S.potP = 0 :=
  pderiv_vel_rename j _

theorem pderiv_disp_potP (j : DIdx K) :
    pderiv ((false, j) : PIdx K) S.potP = rename dispVar (pderiv j S.pot) :=
  pderiv_rename dispVar_injective j _

/-- **Unconstrained compressible Lagrangian vector field:**
`ξ̇ = v`, `v̇ = -μ |k|² v - (ζ + μ/3) k(k·v) - ∂pot/∂ξ`. -/
def drift : PIdx K → MvPolynomial (PIdx K) ℂ
  | (false, j) => X (true, j)
  | (true, j) => -S.viscForce j - pderiv (false, j) S.potP

/-- **Total energy polynomial** `E = 1 + ½|v|² + pot(ξ)`. -/
def energy : MvPolynomial (PIdx K) ℂ :=
  1 + ((1 / 2 : ℝ) : ℂ) • ∑ j : DIdx K, (X (true, j) : MvPolynomial (PIdx K) ℂ) * X (true, j) +
    S.potP

/-- **Viscous energy flux** `F·∇E = -Φ(v)`. -/
def flux : MvPolynomial (PIdx K) ℂ := -S.viscPhi

/-- **Proper Lyapunov polynomial** `P = E + ½|ξ|²`. -/
def lyap : MvPolynomial (PIdx K) ℂ :=
  S.energy + ((1 / 2 : ℝ) : ℂ) • ∑ j : DIdx K, (X (false, j) : MvPolynomial (PIdx K) ℂ) * X (false, j)

private theorem pderiv_disp_vsq (j : DIdx K) :
    pderiv ((false, j) : PIdx K)
      (∑ l : DIdx K, (X (true, l) : MvPolynomial (PIdx K) ℂ) * X (true, l)) = 0 := by
  classical simp [pderiv_X]

private theorem pderiv_vel_vsq (j : DIdx K) :
    pderiv ((true, j) : PIdx K)
      (∑ l : DIdx K, (X (true, l) : MvPolynomial (PIdx K) ℂ) * X (true, l)) =
        (2 : ℂ) • X (true, j) := by
  classical
  rw [map_sum, Finset.sum_eq_single j (fun l _ hl => by
    rw [pderiv_mul, pderiv_X_of_ne (by simpa using hl)]; simp)
    (fun h => absurd (Finset.mem_univ j) h)]
  rw [pderiv_mul, pderiv_X_self, one_mul, mul_one]; module

private theorem pderiv_disp_xsq (j : DIdx K) :
    pderiv ((false, j) : PIdx K)
      (∑ l : DIdx K, (X (false, l) : MvPolynomial (PIdx K) ℂ) * X (false, l)) =
        (2 : ℂ) • X (false, j) := by
  classical
  rw [map_sum, Finset.sum_eq_single j (fun l _ hl => by
    rw [pderiv_mul, pderiv_X_of_ne (by simpa using hl)]; simp)
    (fun h => absurd (Finset.mem_univ j) h)]
  rw [pderiv_mul, pderiv_X_self, one_mul, mul_one]; module

private theorem pderiv_vel_xsq (j : DIdx K) :
    pderiv ((true, j) : PIdx K)
      (∑ l : DIdx K, (X (false, l) : MvPolynomial (PIdx K) ℂ) * X (false, l)) = 0 := by
  classical simp [pderiv_X]

theorem pderiv_disp_energy (j : DIdx K) :
    pderiv ((false, j) : PIdx K) S.energy = pderiv (false, j) S.potP := by
  rw [energy, map_add, map_add, Derivation.map_smul, pderiv_disp_vsq]; simp

theorem pderiv_vel_energy (j : DIdx K) :
    pderiv ((true, j) : PIdx K) S.energy = X (true, j) := by
  rw [energy, map_add, map_add, Derivation.map_smul, pderiv_vel_vsq, pderiv_vel_potP, smul_smul]
  have : ((1 / 2 : ℝ) : ℂ) * 2 = 1 := by push_cast; ring
  rw [this]; simp

/-- **Energy dissipation identity:** `F · ∇E = -Φ(v)` (potential force does zero net work). -/
theorem compLagFlux_eq : ∑ i, S.drift i * pderiv i S.energy = S.flux := by
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [drift, pderiv_disp_energy, pderiv_vel_energy]
  rw [← Finset.sum_add_distrib]
  have hcancel : ∑ j : DIdx K,
      ((-S.viscForce j - pderiv (false, j) S.potP) * X (true, j) +
        X (true, j) * pderiv (false, j) S.potP) =
      -∑ j : DIdx K, S.viscForce j * X (true, j) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [hcancel, flux]
  congr 1
  simp only [viscForce, add_mul, Finset.sum_add_distrib, viscPhi]
  congr 1
  · refine Finset.sum_congr rfl fun j _ => ?_
    simp only [MvPolynomial.smul_eq_C_mul]; ring
  · have hstep : ∑ j : DIdx K,
        (((S.bulkCoef * S.kvec j.1 j.2.1 : ℝ) : ℂ) • S.kdotv j.1 j.2.2) * X (true, j) =
      ∑ k : K, ∑ b : Bool, ∑ c : Fin 3,
        (((S.bulkCoef * S.kvec k c : ℝ) : ℂ) • S.kdotv k b) * X (true, (k, c, b)) := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Fintype.sum_prod_type, Finset.sum_comm]
    rw [hstep]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun b _ => ?_
    have hkd : S.kdotv k b = ∑ c : Fin 3, ((S.kvec k c : ℝ) : ℂ) • X (true, (k, c, b)) := rfl
    nth_rewrite 2 [hkd]
    rw [Finset.sum_mul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp only [MvPolynomial.smul_eq_C_mul, Complex.ofReal_mul, map_mul]; ring

/-- **Liouville divergence identity:** `div F = -(μ + bulkCoef/3) · const` (constant in space). -/
theorem compLagDiv_eq :
    ∑ i, pderiv i (S.drift i) =
      -((∑ j : DIdx K, ((S.mu * S.lam j + S.bulkCoef * S.kvec j.1 j.2.1 ^ 2 : ℝ) : ℂ)) •
        (1 : MvPolynomial (PIdx K) ℂ)) := by
  classical
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [drift, map_sub, map_neg, pderiv_disp_potP, pderiv_vel_rename, sub_zero]
  have h0 : ∀ j : DIdx K,
      pderiv ((false, j) : PIdx K) (X (true, j) : MvPolynomial (PIdx K) ℂ) = 0 := by
    intro j; simp [pderiv_X]
  simp only [h0, Finset.sum_const_zero, add_zero, Finset.sum_neg_distrib]
  congr 1
  rw [Finset.sum_smul]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hkderiv : pderiv ((true, j) : PIdx K) (S.kdotv j.1 j.2.2) =
      ((S.kvec j.1 j.2.1 : ℝ) : ℂ) • (1 : MvPolynomial (PIdx K) ℂ) := by
    unfold kdotv
    rw [map_sum, Finset.sum_eq_single j.2.1 (fun c _ hc => by
      rw [Derivation.map_smul, pderiv_X_of_ne]
      · simp
      · intro heq
        have := congrArg (fun p : PIdx K => p.2.2.1) heq
        dsimp only at this
        exact hc this) (fun h => absurd (Finset.mem_univ _) h)]
    rw [Derivation.map_smul]
    have heqj : ((true, (j.1, j.2.1, j.2.2)) : PIdx K) = (true, j) := rfl
    rw [heqj, pderiv_X_self]
  rw [viscForce, map_add, Derivation.map_smul, Derivation.map_smul, pderiv_X_self, hkderiv]
  simp only [smul_eq_C_mul, mul_one, ← map_mul, ← map_add]
  congr 1; push_cast; ring

private theorem eval_kdotv_re (z : PIdx K → ℝ) (k : K) (b : Bool) :
    MvPolynomial.eval (fun i => ((z i : ℝ) : ℂ)) (S.kdotv k b) =
      ((∑ c : Fin 3, S.kvec k c * z (true, (k, c, b)) : ℝ) : ℂ) := by
  unfold kdotv
  simp only [map_sum, smul_eq_C_mul, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
  push_cast
  rfl

theorem eval_viscPhi_re (z : PIdx K → ℝ) :
    (MvPolynomial.eval (fun i => ((z i : ℝ) : ℂ)) S.viscPhi).re =
      S.mu * ∑ j : DIdx K, S.lam j * z (true, j) ^ 2 +
      S.bulkCoef * ∑ k : K, ∑ b : Bool, (∑ c : Fin 3, S.kvec k c * z (true, (k, c, b))) ^ 2 := by
  unfold viscPhi
  rw [map_add, Complex.add_re, map_sum, Complex.re_sum, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun j _ => ?_
    simp only [MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_re]
    ring
  · rw [map_sum, Complex.re_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_sum, Complex.re_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C, S.eval_kdotv_re]
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_re]
    ring

theorem eval_viscPhi_nonneg (z : PIdx K → ℝ) :
    0 ≤ (MvPolynomial.eval (fun i => ((z i : ℝ) : ℂ)) S.viscPhi).re := by
  rw [S.eval_viscPhi_re]
  refine add_nonneg (mul_nonneg S.mu_nonneg ?_) (mul_nonneg S.bulkCoef_nonneg ?_)
  · exact Finset.sum_nonneg fun j _ => mul_nonneg (S.lam_nonneg j) (sq_nonneg _)
  · exact Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun b _ => sq_nonneg _

theorem eval_energy_re (z : PIdx K → ℝ) :
    (MvPolynomial.eval (fun i => ((z i : ℝ) : ℂ)) S.energy).re =
      1 + (1 / 2) * ∑ j : DIdx K, z (true, j) ^ 2 +
        (MvPolynomial.eval (fun i => ((z i : ℝ) : ℂ)) S.potP).re := by
  have hs : (MvPolynomial.eval (fun i => ((z i : ℝ) : ℂ))
      (∑ j : DIdx K, (X (true, j) : MvPolynomial (PIdx K) ℂ) * X (true, j))).re =
      ∑ j : DIdx K, z (true, j) ^ 2 := by
    rw [map_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [map_mul, MvPolynomial.eval_X, ← Complex.ofReal_mul, Complex.ofReal_re]; ring
  rw [energy, map_add, map_add, MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C,
    map_one, Complex.add_re, Complex.add_re, Complex.one_re, Complex.re_ofReal_mul, hs]

theorem eval_energy_ge (z : PIdx K → ℝ) :
    1 + (1 / 2) * ∑ j : DIdx K, z (true, j) ^ 2 ≤
      (MvPolynomial.eval (fun i => ((z i : ℝ) : ℂ)) S.energy).re := by
  rw [S.eval_energy_re]
  have hpot : 0 ≤ (MvPolynomial.eval (fun i => ((z i : ℝ) : ℂ)) S.potP).re := by
    rw [potP, eval_rename]; exact S.pot_nonneg _
  linarith

/-- Dissipation rate constant `2 (μ + bulkCoef) Λ`. -/
def dissConst : ℝ := 2 * (S.mu + S.bulkCoef) * ∑ j : DIdx K, S.lam j

theorem dissConst_nonneg : 0 ≤ S.dissConst :=
  mul_nonneg (by linarith [S.mu_nonneg, S.bulkCoef_nonneg])
    (Finset.sum_nonneg fun j _ => S.lam_nonneg j)

/-- **Pointwise dissipation bound:** `|F · ∇E| ≤ 2(μ + ζ + μ/3) Λ E`. -/
theorem abs_eval_flux_le (z : PIdx K → ℝ) :
    |(MvPolynomial.eval (fun i => ((z i : ℝ) : ℂ)) S.flux).re| ≤
      S.dissConst * (MvPolynomial.eval (fun i => ((z i : ℝ) : ℂ)) S.energy).re := by
  rw [flux, map_neg, Complex.neg_re, abs_neg, abs_of_nonneg (S.eval_viscPhi_nonneg z),
    S.eval_viscPhi_re]
  set L := ∑ j : DIdx K, S.lam j
  have hL0 : 0 ≤ L := Finset.sum_nonneg fun j _ => S.lam_nonneg j
  have h1 : ∑ j : DIdx K, S.lam j * z (true, j) ^ 2 ≤ L * ∑ j : DIdx K, z (true, j) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    exact Finset.single_le_sum (fun l _ => S.lam_nonneg l) (Finset.mem_univ j)
  have h2 : ∑ k : K, ∑ b : Bool, (∑ c : Fin 3, S.kvec k c * z (true, (k, c, b))) ^ 2 ≤
      L * ∑ j : DIdx K, z (true, j) ^ 2 := by
    have hcs : ∀ (k : K) (b : Bool),
        (∑ c : Fin 3, S.kvec k c * z (true, (k, c, b))) ^ 2 ≤
          (∑ c : Fin 3, S.kvec k c ^ 2) * ∑ c : Fin 3, z (true, (k, c, b)) ^ 2 :=
      fun k b => Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    have hsum : ∑ k : K, ∑ b : Bool, (∑ c : Fin 3, S.kvec k c * z (true, (k, c, b))) ^ 2 ≤
        ∑ k : K, ∑ b : Bool,
          (∑ c : Fin 3, S.kvec k c ^ 2) * ∑ c : Fin 3, z (true, (k, c, b)) ^ 2 :=
      Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun b _ => hcs k b
    refine hsum.trans ?_
    calc ∑ k : K, ∑ b : Bool,
            (∑ c : Fin 3, S.kvec k c ^ 2) * ∑ c : Fin 3, z (true, (k, c, b)) ^ 2
        ≤ ∑ k : K, ∑ b : Bool, L * ∑ c : Fin 3, z (true, (k, c, b)) ^ 2 := by
          refine Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun b _ => ?_
          refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun c _ => sq_nonneg _)
          have hle := Finset.single_le_sum (fun l _ => S.lam_nonneg l)
            (Finset.mem_univ ((k, (0 : Fin 3), b) : DIdx K))
          exact hle
      _ = L * ∑ j : DIdx K, z (true, j) ^ 2 := by
          simp only [← Finset.mul_sum]
          congr 1
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Fintype.sum_prod_type, Finset.sum_comm]
  have hE := S.eval_energy_ge z
  have hmu := S.mu_nonneg
  have hb := S.bulkCoef_nonneg
  have hsq : 0 ≤ ∑ j : DIdx K, z (true, j) ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
  have h1' : S.mu * ∑ j : DIdx K, S.lam j * z (true, j) ^ 2 ≤
      S.mu * (L * ∑ j : DIdx K, z (true, j) ^ 2) := mul_le_mul_of_nonneg_left h1 hmu
  have h2' : S.bulkCoef * ∑ k : K, ∑ b : Bool,
        (∑ c : Fin 3, S.kvec k c * z (true, (k, c, b))) ^ 2 ≤
      S.bulkCoef * (L * ∑ j : DIdx K, z (true, j) ^ 2) := mul_le_mul_of_nonneg_left h2 hb
  have hsum : S.mu * ∑ j : DIdx K, S.lam j * z (true, j) ^ 2 +
      S.bulkCoef * ∑ k : K, ∑ b : Bool,
        (∑ c : Fin 3, S.kvec k c * z (true, (k, c, b))) ^ 2 ≤
      2 * (S.mu + S.bulkCoef) * L * ((1 / 2) * ∑ j : DIdx K, z (true, j) ^ 2) := by
    nlinarith
  have hm_nonneg : 0 ≤ 2 * (S.mu + S.bulkCoef) * L :=
    mul_nonneg (by linarith) hL0
  have hE' : (1 / 2) * ∑ j : DIdx K, z (true, j) ^ 2 ≤
      (MvPolynomial.eval (fun i => ((z i : ℝ) : ℂ)) S.energy).re := by linarith
  unfold dissConst
  exact hsum.trans (mul_le_mul_of_nonneg_left hE' hm_nonneg)

theorem eval_lyap_ge (z : PIdx K → ℝ) :
    1 + (1 / 2) * (∑ j : DIdx K, z (true, j) ^ 2 + ∑ j : DIdx K, z (false, j) ^ 2) ≤
      (MvPolynomial.eval (fun i => ((z i : ℝ) : ℂ)) S.lyap).re := by
  rw [lyap, map_add, Complex.add_re, smul_eq_C_mul, map_mul, MvPolynomial.eval_C,
    Complex.re_ofReal_mul, map_sum, Complex.re_sum]
  have hs : ∑ x : DIdx K, (MvPolynomial.eval (fun i => ((z i : ℝ) : ℂ))
      (X (false, x) * X (false, x))).re = ∑ j : DIdx K, z (false, j) ^ 2 := by
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [map_mul, MvPolynomial.eval_X, ← Complex.ofReal_mul, Complex.ofReal_re]; ring
  rw [hs]
  linarith [S.eval_energy_ge z]

theorem abs_eval_lyapFlux_le (z : PIdx K → ℝ) :
    |(MvPolynomial.eval (fun i => ((z i : ℝ) : ℂ))
        (∑ i, S.drift i * pderiv i S.lyap)).re| ≤
      (S.dissConst + 1) * (MvPolynomial.eval (fun i => ((z i : ℝ) : ℂ)) S.lyap).re := by
  have hlyap : ∑ i, S.drift i * pderiv i S.lyap =
      S.flux + ∑ j : DIdx K, (X (true, j) : MvPolynomial (PIdx K) ℂ) * X (false, j) := by
    rw [← S.compLagFlux_eq]
    have hdisp : ∑ i, S.drift i * pderiv i
        (((1 / 2 : ℝ) : ℂ) • ∑ j : DIdx K,
          (X (false, j) : MvPolynomial (PIdx K) ℂ) * X (false, j)) =
        ∑ j : DIdx K, (X (true, j) : MvPolynomial (PIdx K) ℂ) * X (false, j) := by
      rw [Fintype.sum_prod_type, Fintype.sum_bool]
      simp only [Derivation.map_smul, pderiv_disp_xsq, pderiv_vel_xsq, smul_zero, mul_zero,
        Finset.sum_const_zero, drift, smul_smul]
      simp
    rw [← hdisp, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => by rw [lyap, map_add, mul_add]
  rw [hlyap, map_add, Complex.add_re]
  have hcross : (MvPolynomial.eval (fun i => ((z i : ℝ) : ℂ))
      (∑ j : DIdx K, (X (true, j) : MvPolynomial (PIdx K) ℂ) * X (false, j))).re =
      ∑ j : DIdx K, z (true, j) * z (false, j) := by
    rw [map_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [map_mul, MvPolynomial.eval_X, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [hcross]
  have hxy : |∑ j : DIdx K, z (true, j) * z (false, j)| ≤
      (1 / 2) * (∑ j : DIdx K, z (true, j) ^ 2 + ∑ j : DIdx K, z (false, j) ^ 2) := by
    rw [abs_le]
    constructor
    · have := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) =>
        show -((1 / 2) * (z (true, j) ^ 2 + z (false, j) ^ 2)) ≤ z (true, j) * z (false, j)
          by nlinarith [sq_nonneg (z (true, j) + z (false, j))]
      rw [Finset.sum_neg_distrib, ← Finset.mul_sum, Finset.sum_add_distrib] at this; linarith
    · have := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) =>
        show z (true, j) * z (false, j) ≤ (1 / 2) * (z (true, j) ^ 2 + z (false, j) ^ 2)
          by nlinarith [sq_nonneg (z (true, j) - z (false, j))]
      rw [← Finset.mul_sum, Finset.sum_add_distrib] at this; linarith
  have hE_le : (MvPolynomial.eval (fun i => ((z i : ℝ) : ℂ)) S.energy).re ≤
      (MvPolynomial.eval (fun i => ((z i : ℝ) : ℂ)) S.lyap).re := by
    rw [lyap, map_add, Complex.add_re, smul_eq_C_mul, map_mul, MvPolynomial.eval_C,
      Complex.re_ofReal_mul, map_sum, Complex.re_sum]
    have hnn : 0 ≤ ∑ x : DIdx K, (MvPolynomial.eval (fun i => ((z i : ℝ) : ℂ))
        (X (false, x) * X (false, x))).re :=
      Finset.sum_nonneg fun j _ => by
        simp only [map_mul, MvPolynomial.eval_X, ← Complex.ofReal_mul, Complex.ofReal_re]
        exact mul_self_nonneg _
    linarith
  have hflux := S.abs_eval_flux_le z
  have hlyap_ge := S.eval_lyap_ge z
  have hdc := S.dissConst_nonneg
  calc _ ≤ |(MvPolynomial.eval (fun i => ((z i : ℝ) : ℂ)) S.flux).re| +
            |∑ j : DIdx K, z (true, j) * z (false, j)| := abs_add_le _ _
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hE_le hdc]

private theorem conjQ_kdotv (k : K) (b : Bool) : conjQ (S.kdotv k b) = S.kdotv k b := by
  unfold kdotv conjQ
  simp only [map_sum, smul_eq_C_mul, map_mul, map_C, map_X, Complex.conj_ofReal]

private theorem conjQ_potP : conjQ S.potP = S.potP := by
  rw [conjQ, potP, map_rename]; congr 1; exact S.pot_real

private theorem conjQ_drift (i : PIdx K) : conjQ (S.drift i) = S.drift i := by
  obtain ⟨b, j⟩ := i
  cases b
  · simp [drift, conjQ]
  · simp only [drift]
    rw [conjQ, map_sub, map_neg]
    change -conjQ (S.viscForce j) - conjQ (pderiv (false, j) S.potP) = _
    rw [conjQ_pderiv, S.conjQ_potP]
    congr 1; congr 1
    unfold viscForce conjQ
    simp only [map_add, MvPolynomial.smul_eq_C_mul, map_mul, map_C, map_X, Complex.conj_ofReal]
    change _ + _ * conjQ (S.kdotv j.1 j.2.2) = _
    rw [S.conjQ_kdotv]

private theorem conjQ_energy : conjQ S.energy = S.energy := by
  rw [energy, conjQ, map_add, map_add, map_one, smul_eq_C_mul, map_mul, map_C,
    Complex.conj_ofReal, map_sum]
  simp only [map_mul, map_X]
  change _ + conjQ S.potP = _
  rw [S.conjQ_potP]

/-- Vector field transported to `Fin (lagDim K)`. -/
def compLagG (i : Fin (lagDim K)) : MvPolynomial (Fin (lagDim K)) ℂ :=
  rename lagEquiv (S.drift (lagEquiv.symm i))

/-- Energy transported to `Fin (lagDim K)`. -/
def compLagE : MvPolynomial (Fin (lagDim K)) ℂ := rename lagEquiv S.energy

/-- Lyapunov polynomial transported to `Fin (lagDim K)`. -/
def compLagP : MvPolynomial (Fin (lagDim K)) ℂ := rename lagEquiv S.lyap

theorem compLagG_realCoeff (i : Fin (lagDim K)) : RealCoeff (S.compLagG i) :=
  realCoeff_rename (S.conjQ_drift _)

theorem compLagE_realCoeff : RealCoeff S.compLagE :=
  realCoeff_rename S.conjQ_energy

theorem compLagE_eval_ge (y : Vd (lagDim K)) :
    1 ≤ (MvPolynomial.eval (fun i => ((y i : ℝ) : ℂ)) S.compLagE).re := by
  rw [compLagE, eval_rename_lagEquiv]
  have hsq : 0 ≤ ∑ j : DIdx K, (y (lagEquiv (true, j))) ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  linarith [S.eval_energy_ge (fun j => y (lagEquiv j))]

theorem norm_le_compLagP (y : Vd (lagDim K)) :
    ‖y‖ ≤ (MvPolynomial.eval (fun i => ((y i : ℝ) : ℂ)) S.compLagP).re := by
  rw [compLagP, eval_rename_lagEquiv]
  have hge := S.eval_lyap_ge (fun j => y (lagEquiv j))
  have hsum : ∑ i, y i ^ 2 =
      ∑ j : DIdx K, y (lagEquiv (true, j)) ^ 2 + ∑ j : DIdx K, y (lagEquiv (false, j)) ^ 2 := by
    rw [← (lagEquiv (K := K)).sum_comp, Fintype.sum_prod_type, Fintype.sum_bool, add_comm]
  have hn : ‖y‖ ^ 2 = ∑ i, y i ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    simp [Real.norm_eq_abs, sq_abs]
  have : ‖y‖ ≤ 1 + (1 / 2) * ‖y‖ ^ 2 := by nlinarith [sq_nonneg (‖y‖ - 1)]
  linarith

theorem compLagG_lyapFlux :
    ∑ i, S.compLagG i * pderiv i S.compLagP =
      rename lagEquiv (∑ i, S.drift i * pderiv i S.lyap) := by
  rw [map_sum, ← (lagEquiv (K := K)).symm.sum_comp]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := pderiv_rename (lagEquiv (K := K)).injective (lagEquiv.symm i) S.lyap
  rw [Equiv.apply_symm_apply] at h
  rw [compLagG, compLagP, h, map_mul]

theorem compLagG_energyFlux :
    ∑ i, S.compLagG i * pderiv i S.compLagE = rename lagEquiv S.flux := by
  rw [← S.compLagFlux_eq, map_sum, ← (lagEquiv (K := K)).symm.sum_comp]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := pderiv_rename (lagEquiv (K := K)).injective (lagEquiv.symm i) S.energy
  rw [Equiv.apply_symm_apply] at h
  rw [compLagG, compLagE, h, map_mul]

theorem compLagP_flux_bound (y : Vd (lagDim K)) :
    |(MvPolynomial.eval (fun i => ((y i : ℝ) : ℂ))
        (∑ i, S.compLagG i * pderiv i S.compLagP)).re| ≤
      (S.dissConst + 1) * (MvPolynomial.eval (fun i => ((y i : ℝ) : ℂ)) S.compLagP).re := by
  rw [S.compLagG_lyapFlux, compLagP, eval_rename_lagEquiv, eval_rename_lagEquiv]
  exact S.abs_eval_lyapFlux_le _

theorem compLagE_flux_bound (y : Vd (lagDim K)) :
    |(MvPolynomial.eval (fun i => ((y i : ℝ) : ℂ))
        (∑ i, S.compLagG i * pderiv i S.compLagE)).re| ≤
      S.dissConst * (MvPolynomial.eval (fun i => ((y i : ℝ) : ℂ)) S.compLagE).re := by
  rw [S.compLagG_energyFlux, compLagE, eval_rename_lagEquiv, eval_rename_lagEquiv]
  exact S.abs_eval_flux_le _

/-- **Unconstrained compressible Lagrangian Koopman generator** `H_L = ½ ∑ (π F + F π)`. -/
def compLagKoopmanOp : (polyGaussCore (d := lagDim K)) →ₗ[ℂ] L2d (lagDim K) :=
  kvnGenOp S.compLagG

/-- **Comparison operator** `N_L = H_L² + 1 + ½|v|² + pot(ξ)`. -/
def compLagComparison : (polyGaussCore (d := lagDim K)) →ₗ[ℂ] L2d (lagDim K) :=
  lyapunovComparison S.compLagG S.compLagE

theorem compLagKoopmanOp_symmetricOn :
    SymmetricOn (polyGaussCore (d := lagDim K)) S.compLagKoopmanOp :=
  kvnGenOp_symmetricOn S.compLagG_realCoeff

/-- **Unconditional ESA of the compressible comparison operator `N_L`.** -/
theorem compLagComparison_esa :
    EssentiallySelfAdjointOn (polyGaussCore (d := lagDim K)) S.compLagComparison :=
  KvnKato.lyapunovComparison_esa_poly S.compLagG S.compLagG_realCoeff S.compLagE_realCoeff
    S.compLagE_eval_ge S.norm_le_compLagP S.compLagP_flux_bound

/-- **Unconditional ESA of the unconstrained compressible Lagrangian Koopman generator `H_L`.** -/
theorem compLagKoopman_esa :
    EssentiallySelfAdjointOn (polyGaussCore (d := lagDim K)) S.compLagKoopmanOp :=
  kvnGen_esa_of_lyapunov S.compLagG_realCoeff S.compLagE_realCoeff S.dissConst_nonneg
    (fun y => le_trans zero_le_one (S.compLagE_eval_ge y)) S.compLagE_flux_bound
    S.compLagComparison_esa

/-- **Unique self-adjoint extension and complete unitary Stone flow of `H_L`.** -/
theorem compLagKoopman_inner_flow :
    ∃ (T : UnboundedSelfAdjoint (L2d (lagDim K)))
      (U : ℝ → (L2d (lagDim K) →L[ℂ] L2d (lagDim K))),
      IsSelfAdjointExtension S.compLagKoopmanOp T.op ∧ IsStoneFlow T U :=
  exists_stone_flow_of_esa S.compLagKoopmanOp polyGaussCore_dense
    S.compLagKoopmanOp_symmetricOn S.compLagKoopman_esa

/-- **Unconditional outer `dΓ(H_L)` ESA on the finite-particle Fock domain.** -/
theorem compLagKoopman_dGamma_esa :
    EssentiallySelfAdjointOn
      (dsCore (fun n : ℕ =>
        fockSectorCore (L2dSpace (lagDim K)) (polyGaussCore (d := lagDim K))
          (polyGaussCore (d := lagDim K)) n))
      (dGammaCoreOp (L2dSpace (lagDim K)) (polyGaussCore (d := lagDim K))
        S.compLagKoopmanOp (polyGaussCore (d := lagDim K))) :=
  EsaOneParticle.dGamma_essentiallySelfAdjointOn_of_esa (Hs := L2dSpace (lagDim K))
    S.compLagKoopmanOp polyGaussCore_dense S.compLagKoopmanOp_symmetricOn S.compLagKoopman_esa

/-- **Unconditional outer `dΓ(H_L)` ESA on the completed bosonic Fock space.** -/
theorem compLagKoopman_hbosonicFock_esa :
    EssentiallySelfAdjointOn
      (hbosonicFockDom (L2dSpace (lagDim K)) (polyGaussCore (d := lagDim K)))
      (hbosonicFockOp (L2dSpace (lagDim K)) (polyGaussCore (d := lagDim K))
        S.compLagKoopmanOp) :=
  hbosonicFock_esa (Hs := L2dSpace (lagDim K)) S.compLagKoopmanOp polyGaussCore_dense
    S.compLagKoopmanOp_symmetricOn S.compLagKoopman_esa

end CompLagNsData

/-- **Recovery of the weakly compressible `V_κ` penalty model** (`NsLagrangianDetFL.LagNsData`)
as the special case `μ = ν`, `ζ = -ν/3`? Wait — for `ζ = 0` we keep the exact Stokes term with
`bulkCoef = 0` by taking `mu = nu` and noting the incompressible transverse case; for any
`LagNsData K`, `volPot` satisfies all hypotheses of `CompLagNsData.pot`. -/
def compLagData_of_penalty {K : Type*} [Fintype K] (L : LagNsData K) (zeta : ℝ)
    (hzeta : 0 ≤ zeta) : CompLagNsData K where
  kvec := L.kvec
  mu := L.nu
  zeta := zeta
  mu_nonneg := L.nu_nonneg
  zeta_nonneg := hzeta
  pot := volPot L.kappa L.kvec
  pot_real := conjP_volPot L.kappa L.kvec
  pot_nonneg := volPot_eval_nonneg L.kappa_nonneg L.kvec

theorem compLagData_of_penalty_pot {K : Type*} [Fintype K] (L : LagNsData K) (zeta : ℝ)
    (hzeta : 0 ≤ zeta) :
    (compLagData_of_penalty L zeta hzeta).pot = volPot L.kappa L.kvec := rfl

/-! ## Part 3 — Continuous-momentum acoustic fiber `L²(ℝ³_k × ℝ_s)` (`NS-C1`, `NS-F1`, `NS-F2`) -/

/-- The `3` acoustic gradient forms `c k_j s` on `L²(ℝ_s × ℝ³_k)` (`coord 0 = s`,
`coord (j+1) = k_j`). -/
def nsAcousticForm (c : ℝ) (j : Fin 3) : MvPolynomial (Fin 4) ℂ :=
  ((c : ℝ) : ℂ) • (X j.succ * X 0)

theorem realCoeff_nsAcousticForm (c : ℝ) (j : Fin 3) : RealCoeff (nsAcousticForm c j) := by
  unfold nsAcousticForm
  change MvPolynomial.map (starRingEnd ℂ) (((c : ℝ) : ℂ) • (X j.succ * X 0)) =
    ((c : ℝ) : ℂ) • (X j.succ * X 0)
  simp [MvPolynomial.smul_eq_C_mul]

/-- **Continuous-momentum compressible acoustic fiber Hamiltonian** on `L²(ℝ_s × ℝ³_k)`:
`h_ac(c) = ½ π_s² + ½ ∑_{j=1}^3 (c k_j s)²`. -/
def nsAcousticModel (c : ℝ) : Model 4 1 3 where
  momentum _ := 0
  distinct := fun _ _ _ => Subsingleton.elim _ _
  form := nsAcousticForm c
  real_form := realCoeff_nsAcousticForm c

theorem nsAcoustic_inner_esa (c : ℝ) :
    EssentiallySelfAdjointOn (polyGaussCore (d := 4)) (nsAcousticModel c).innerHam :=
  Model.inner_esa _

theorem nsAcoustic_outer_esa (c : ℝ) :
    EssentiallySelfAdjointOn _ (nsAcousticModel c).outerHam :=
  Model.outer_esa _

theorem nsAcoustic_inner_unique_selfAdjointExtension (c : ℝ)
    {D₁ D₂ : Submodule ℂ (L2d 4)}
    {A₁ : D₁ →ₗ[ℂ] L2d 4} {A₂ : D₂ →ₗ[ℂ] L2d 4}
    (h₁ : IsSelfAdjointExtension (nsAcousticModel c).innerHam A₁)
    (h₂ : IsSelfAdjointExtension (nsAcousticModel c).innerHam A₂) :
    D₁ = D₂ ∧ ∀ (x : L2d 4) (hx₁ : x ∈ D₁) (hx₂ : x ∈ D₂), A₁ ⟨x, hx₁⟩ = A₂ ⟨x, hx₂⟩ :=
  isSelfAdjointExtension_unique_of_esa (nsAcoustic_inner_esa c) h₁ h₂

theorem nsAcoustic_outer_unique_selfAdjointExtension (c : ℝ)
    {D₁ D₂ : Submodule ℂ (hbosonicFock (L2dSpace 4))}
    {A₁ : D₁ →ₗ[ℂ] hbosonicFock (L2dSpace 4)}
    {A₂ : D₂ →ₗ[ℂ] hbosonicFock (L2dSpace 4)}
    (h₁ : IsSelfAdjointExtension (nsAcousticModel c).outerHam A₁)
    (h₂ : IsSelfAdjointExtension (nsAcousticModel c).outerHam A₂) :
    D₁ = D₂ ∧ ∀ (x : hbosonicFock (L2dSpace 4)) (hx₁ : x ∈ D₁) (hx₂ : x ∈ D₂),
      A₁ ⟨x, hx₁⟩ = A₂ ⟨x, hx₂⟩ :=
  isSelfAdjointExtension_unique_of_esa (nsAcoustic_outer_esa c) h₁ h₂

/-- Positive symmetric inner operator for `nsAcousticModel c`. -/
def nsAcousticPosSymOp (c : ℝ) : PosSymOp (L2dSpace 4).carrier where
  dom := polyGaussCore (d := 4)
  op := (nsAcousticModel c).innerHam
  sym := Model.symmetric _
  pos := Model.nonneg _

theorem nsAcousticPosSymOp_dense (c : ℝ) :
    Dense ((nsAcousticPosSymOp c).dom : Set (L2dSpace 4).carrier) := by
  simpa [nsAcousticPosSymOp] using polyGaussCore_dense (d := 4)

def nsAcousticInnerFriedrichsUSA (c : ℝ) : UnboundedSelfAdjoint (L2d 4) :=
  friedrichsUSA (nsAcousticPosSymOp c) (nsAcousticPosSymOp_dense c)

def nsAcousticOuterFriedrichsUSA (c : ℝ) : UnboundedSelfAdjoint (hbosonicFock (L2dSpace 4)) :=
  hbosonicFriedrichsUSA (nsAcousticPosSymOp c) (nsAcousticPosSymOp_dense c)

def nsAcousticInnerStoneFlow (c : ℝ) (t : ℝ) : L2d 4 →L[ℂ] L2d 4 :=
  (nsAcousticInnerFriedrichsUSA c).stoneU t

def nsAcousticOuterStoneFlow (c : ℝ) (t : ℝ) :
    hbosonicFock (L2dSpace 4) →L[ℂ] hbosonicFock (L2dSpace 4) :=
  (nsAcousticOuterFriedrichsUSA c).stoneU t

/-- **Friedrichs conservation for the continuous-momentum acoustic NS sector:**
`Γ(e^{-it h_ac,F}) = e^{-it (dΓ(h_ac))_F}`. -/
theorem nsAcoustic_outerStoneFlow_eq_gammaBosonic (c : ℝ) (t : ℝ) :
    nsAcousticOuterStoneFlow c t =
      gammaBosonicCompleteCLM (L2dSpace 4) (nsAcousticInnerStoneFlow c t)
        ((nsAcousticInnerFriedrichsUSA c).norm_stoneU_apply t) := by
  unfold nsAcousticOuterStoneFlow nsAcousticInnerStoneFlow
    nsAcousticOuterFriedrichsUSA nsAcousticInnerFriedrichsUSA
  exact (gammaBosonic_stoneU_eq_friedrichs_stoneU (nsAcousticPosSymOp c)
    (nsAcousticPosSymOp_dense c) t).symm

/-- **Gapless acoustic dispersion:** the acoustic frequency `ω(k) = |c|‖k‖` is strictly
smaller than any `ε > 0` at sufficiently small positive momentum `k ≠ 0`. -/
theorem nsAcoustic_ir_no_gap (c : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ k : Fin 3 → ℝ, k ≠ 0 ∧
      |c| * Real.sqrt (∑ j : Fin 3, k j ^ 2) < ε := by
  let k0 : ℝ := ε / (|c| + 1)
  have hk0 : 0 < k0 := div_pos hε (by positivity)
  refine ⟨fun j => if j = 0 then k0 else 0, ?_, ?_⟩
  · intro h
    have := congrFun h 0
    simp only [↓reduceIte, Pi.zero_apply] at this
    exact hk0.ne' this
  · have hsum : ∑ j : Fin 3, (if j = (0 : Fin 3) then k0 else 0) ^ 2 = k0 ^ 2 := by
      simp
    rw [hsum, Real.sqrt_sq hk0.le]
    have hlt : |c| < |c| + 1 := by linarith
    calc |c| * k0 = k0 * |c| := by ring
      _ < k0 * (|c| + 1) := mul_lt_mul_of_pos_left hlt hk0
      _ = ε := div_mul_cancel₀ ε (by positivity)

/-! ### Center-of-mass translation unitaries & Dirac `L²` obstructions (`NS-F2`) -/

private def acMomLinPoly (a : Fin 3 → ℝ) : MvPolynomial (Fin 4) ℂ :=
  ∑ i : Fin 3, ((a i : ℝ) : ℂ) • X i.succ

private def acTaylorPhasePoly (a : Fin 3 → ℝ) (N : ℕ) : MvPolynomial (Fin 4) ℂ :=
  ∑ n ∈ Finset.range N, ((Complex.I ^ n / (n.factorial : ℂ))) • (acMomLinPoly a) ^ n

private theorem pderiv_zero_acTaylorPhasePoly (a : Fin 3 → ℝ) (N : ℕ) :
    pderiv (0 : Fin 4) (acTaylorPhasePoly a N) = 0 := by
  have hp0 : pderiv (0 : Fin 4) (acMomLinPoly a) = 0 := by
    unfold acMomLinPoly
    rw [map_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [Derivation.map_smul, pderiv_X_of_ne (Fin.succ_ne_zero i), smul_zero]
  have hpow : ∀ n : ℕ, pderiv (0 : Fin 4) ((acMomLinPoly a) ^ n) = 0 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, pderiv_mul, ih, hp0, zero_mul, mul_zero, add_zero]
  unfold acTaylorPhasePoly
  rw [map_sum]
  refine Finset.sum_eq_zero fun n _ => ?_
  rw [Derivation.map_smul, hpow n, smul_zero]

private theorem momOp_zero_mul_acPhase_comm (a : Fin 3 → ℝ) (N : ℕ)
    (q : MvPolynomial (Fin 4) ℂ) :
    momOp 0 (acTaylorPhasePoly a N * q) = acTaylorPhasePoly a N * momOp 0 q := by
  have hApply : ∀ s : MvPolynomial (Fin 4) ℂ,
      momOp (0 : Fin 4) s =
        (-Complex.I) • (pderiv (0 : Fin 4) s - ((1 / 2 : ℝ) : ℂ) • (X (0 : Fin 4) * s)) :=
    fun _ => rfl
  simp only [hApply, pderiv_mul, pderiv_zero_acTaylorPhasePoly, zero_mul, zero_add,
    MvPolynomial.smul_eq_C_mul]
  ring

private theorem acEval_taylorPhasePoly (a : Fin 3 → ℝ) (N : ℕ) (x : Vd 4) :
    MvPolynomial.eval (fun j : Fin 4 => ((x j : ℝ) : ℂ)) (acTaylorPhasePoly a N) =
      ∑ n ∈ Finset.range N,
        (Complex.I * ((∑ i : Fin 3, a i * x i.succ : ℝ) : ℂ)) ^ n / (n.factorial : ℂ) := by
  unfold acTaylorPhasePoly acMomLinPoly
  simp only [map_sum, MvPolynomial.smul_eq_C_mul, map_mul, eval_C, map_pow, eval_X]
  refine Finset.sum_congr rfl fun n _ => ?_
  have hs : (∑ i : Fin 3, ((a i : ℝ) : ℂ) * ((x i.succ : ℝ) : ℂ)) =
      ((∑ i : Fin 3, a i * x i.succ : ℝ) : ℂ) := by push_cast; rfl
  rw [hs, mul_pow]; ring

private theorem norm_acEval_taylorPhasePoly_le (a : Fin 3 → ℝ) (N : ℕ) (x : Vd 4) :
    ‖MvPolynomial.eval (fun j : Fin 4 => ((x j : ℝ) : ℂ)) (acTaylorPhasePoly a N)‖ ≤
      Real.exp ((∑ i : Fin 3, |a i|) * ‖x‖) := by
  rw [acEval_taylorPhasePoly]
  let z : ℂ := Complex.I * ((∑ i : Fin 3, a i * x i.succ : ℝ) : ℂ)
  have hz : ‖z‖ ≤ (∑ i : Fin 3, |a i|) * ‖x‖ := by
    calc ‖Complex.I * ((∑ i : Fin 3, a i * x i.succ : ℝ) : ℂ)‖
        = |∑ i : Fin 3, a i * x i.succ| := by
          rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ ∑ i : Fin 3, |a i * x i.succ| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin 3, |a i| * ‖x‖ := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [abs_mul]
          have hcoord : |x i.succ| ≤ ‖x‖ := by
            have := PiLp.norm_apply_le x i.succ
            simpa [Real.norm_eq_abs] using this
          exact mul_le_mul_of_nonneg_left hcoord (abs_nonneg _)
      _ = (∑ i : Fin 3, |a i|) * ‖x‖ := by rw [← Finset.sum_mul]
  calc ‖∑ n ∈ Finset.range N, z ^ n / (n.factorial : ℂ)‖
      ≤ ∑ n ∈ Finset.range N, ‖z ^ n / (n.factorial : ℂ)‖ := norm_sum_le _ _
    _ = ∑ n ∈ Finset.range N, ‖z‖ ^ n / (n.factorial : ℝ) := by
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [norm_div, norm_pow, Complex.norm_natCast]
    _ ≤ ∑ n ∈ Finset.range N, ((∑ i : Fin 3, |a i|) * ‖x‖) ^ n / (n.factorial : ℝ) :=
        Finset.sum_le_sum fun n _ =>
          div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hz n) (by positivity)
    _ ≤ Real.exp ((∑ i : Fin 3, |a i|) * ‖x‖) :=
        Real.sum_le_exp_of_nonneg
          (mul_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) (norm_nonneg _)) N

private theorem tendsto_acEval_taylorPhasePoly (a : Fin 3 → ℝ) (x : Vd 4) :
    Tendsto (fun N => MvPolynomial.eval (fun j : Fin 4 => ((x j : ℝ) : ℂ)) (acTaylorPhasePoly a N))
      atTop (nhds (translationPhase a x)) := by
  simp_rw [acEval_taylorPhasePoly]
  unfold translationPhase
  have hsum := Complex.exp_eq_exp_ℂ ▸ (NormedSpace.expSeries_div_hasSum_exp
    (Complex.I * ((∑ i : Fin 3, a i * x i.succ : ℝ) : ℂ))).tendsto_sum_nat
  simpa [div_eq_mul_inv, mul_comm] using hsum

private theorem ac_pow_mul_exp_bound_16 (k : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    t ^ k * Real.exp (-t ^ 2 / 16) ≤ 1 + 16 ^ k * (Nat.factorial k : ℝ) := by
  have hdiv : (t ^ 2 / 16) ^ k / (Nat.factorial k : ℝ) ≤ Real.exp (t ^ 2 / 16) :=
    Real.pow_div_factorial_le_exp (t ^ 2 / 16) (by positivity) k
  have htk : (t ^ 2) ^ k ≤ (16 ^ k * (Nat.factorial k : ℝ)) * Real.exp (t ^ 2 / 16) := by
    have hfac : (0 : ℝ) < (Nat.factorial k : ℝ) := by positivity
    have h1 : (t ^ 2 / 16) ^ k ≤ (Nat.factorial k : ℝ) * Real.exp (t ^ 2 / 16) := by
      rw [div_le_iff₀ hfac] at hdiv; linarith
    rw [div_pow] at h1
    have h16 : (0 : ℝ) < 16 ^ k := by positivity
    rw [div_le_iff₀ h16] at h1
    linarith
  by_cases ht1 : t ≤ 1
  · have h1 : t ^ k ≤ 1 := pow_le_one₀ ht ht1
    have h2 : Real.exp (-t ^ 2 / 16) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [sq_nonneg t])
    have h3 : (0 : ℝ) ≤ 16 ^ k * (Nat.factorial k : ℝ) := by positivity
    calc t ^ k * Real.exp (-t ^ 2 / 16) ≤ 1 * 1 := mul_le_mul h1 h2 (Real.exp_pos _).le zero_le_one
      _ = 1 := one_mul 1
      _ ≤ 1 + 16 ^ k * (Nat.factorial k : ℝ) := by linarith
  · push_neg at ht1
    have hpow : t ^ k ≤ (t ^ 2) ^ k := pow_le_pow_left₀ ht (by nlinarith) k
    have hexp_mul : Real.exp (t ^ 2 / 16) * Real.exp (-t ^ 2 / 16) = 1 := by
      rw [← Real.exp_add]; ring_nf; simp
    have hbound : t ^ k * Real.exp (-t ^ 2 / 16) ≤ 16 ^ k * (Nat.factorial k : ℝ) := by
      calc t ^ k * Real.exp (-t ^ 2 / 16)
          ≤ (t ^ 2) ^ k * Real.exp (-t ^ 2 / 16) :=
            mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le
        _ ≤ ((16 ^ k * (Nat.factorial k : ℝ)) * Real.exp (t ^ 2 / 16)) *
              Real.exp (-t ^ 2 / 16) :=
            mul_le_mul_of_nonneg_right htk (Real.exp_pos _).le
        _ = 16 ^ k * (Nat.factorial k : ℝ) := by rw [mul_assoc, hexp_mul, mul_one]
    linarith

private theorem ac_integrable_exp_mul_pgFun_sq (C : ℝ) (q : MvPolynomial (Fin 4) ℂ) :
    Integrable (fun x : Vd 4 => ((Real.exp (C * ‖x‖) + 1) * ‖pgFun q x‖) ^ 2)
      (volume : Measure (Vd 4)) := by
  have hdom_mem : MemLp (fun x : Vd 4 => (Real.exp (C * ‖x‖) + 1) * ‖pgFun q x‖) 2
      (volume : Measure (Vd 4)) := by
    have hpoly : ∀ v : Fin 4 →₀ ℕ,
        MemLp (fun x : Vd 4 => (Real.exp (C * ‖x‖) + 1) *
          ‖pgFun (monomial v (MvPolynomial.coeff v q)) x‖) 2 volume := by
      intro v
      set k : ℕ := ∑ b ∈ v.support, v b
      let Mv : ℝ := 2 * Real.exp (8 * C ^ 2) * ‖coeff v q‖ *
        (1 + 16 ^ k * (Nat.factorial k : ℝ))
      have he1 : Integrable (fun x : Vd 4 => (Mv * Real.exp (-‖x‖ ^ 2 / 16)) ^ 2) volume := by
        have hsq_eq : (fun x : Vd 4 => (Mv * Real.exp (-‖x‖ ^ 2 / 16)) ^ 2) =
            fun x : Vd 4 => Mv ^ 2 * Real.exp (-(1 / 8 : ℝ) * ‖x‖ ^ 2) := by
          funext x; rw [mul_pow, sq (Real.exp _), ← Real.exp_add]; congr 2; ring_nf
        rw [hsq_eq]
        exact (integrable_gauss (d := 4) (c := 1 / 8) (by norm_num)).const_mul (Mv ^ 2)
      have hm1 : MemLp (fun x : Vd 4 => Mv * Real.exp (-‖x‖ ^ 2 / 16)) 2 volume := by
        rw [memLp_two_iff_integrable_sq (by fun_prop)]
        simpa [Real.norm_eq_abs, sq_abs] using he1
      refine hm1.mono
        (((Continuous.add (Real.continuous_exp.comp (continuous_const.mul continuous_norm))
          continuous_const).mul (continuous_pgFun _).norm).aestronglyMeasurable)
        (Filter.Eventually.of_forall fun x => ?_)
      have hgauss : (0 : ℝ) < gaussD x := gaussD_pos x
      have hprod : ∏ b ∈ v.support, ‖((x b : ℝ) : ℂ) ^ v b‖ ≤ ‖x‖ ^ k := by
        rw [← Finset.prod_pow_eq_pow_sum]
        refine Finset.prod_le_prod (fun _ _ => by positivity) (fun i _ => ?_)
        rw [norm_pow]
        have hci : ‖((x i : ℝ) : ℂ)‖ ≤ ‖x‖ := by
          simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x i
        exact pow_le_pow_left₀ (norm_nonneg _) hci _
      have hval : ‖pgFun (monomial v (coeff v q)) x‖ ≤
          ‖coeff v q‖ * (‖x‖ ^ k * gaussD x) := by
        rw [pgFun, MvPolynomial.eval_monomial, norm_mul, norm_mul, Finsupp.prod, norm_prod,
          Complex.norm_real, Real.norm_eq_abs, abs_of_pos hgauss, mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hprod hgauss.le) (norm_nonneg _)
      have hexp : (Real.exp (C * ‖x‖) + 1) * gaussD x ≤
          2 * Real.exp (8 * C ^ 2) * Real.exp (-‖x‖ ^ 2 / 8) := by
        have hcs : C * ‖x‖ ≤ ‖x‖ ^ 2 / 8 + 8 * C ^ 2 := by
          have hsq0 : 0 ≤ (‖x‖ / (2 * Real.sqrt 2) - 2 * Real.sqrt 2 * C) ^ 2 := sq_nonneg _
          nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        have hle1 : Real.exp (C * ‖x‖) ≤ Real.exp (‖x‖ ^ 2 / 8 + 8 * C ^ 2) :=
          Real.exp_le_exp.mpr hcs
        have hle2 : (1 : ℝ) ≤ Real.exp (‖x‖ ^ 2 / 8 + 8 * C ^ 2) :=
          Real.one_le_exp (add_nonneg (by positivity) (by positivity))
        have hsum : Real.exp (C * ‖x‖) + 1 ≤
            2 * (Real.exp (‖x‖ ^ 2 / 8) * Real.exp (8 * C ^ 2)) := by
          rw [← Real.exp_add]; linarith
        unfold gaussD
        calc (Real.exp (C * ‖x‖) + 1) * Real.exp (-‖x‖ ^ 2 / 4)
            ≤ (2 * (Real.exp (‖x‖ ^ 2 / 8) * Real.exp (8 * C ^ 2))) * Real.exp (-‖x‖ ^ 2 / 4) :=
              mul_le_mul_of_nonneg_right hsum (Real.exp_pos _).le
          _ = 2 * Real.exp (8 * C ^ 2) * (Real.exp (‖x‖ ^ 2 / 8) * Real.exp (-‖x‖ ^ 2 / 4)) := by ring
          _ = 2 * Real.exp (8 * C ^ 2) * Real.exp (-‖x‖ ^ 2 / 8) := by
              rw [← Real.exp_add]; congr 2; ring
      have hsplit : Real.exp (-‖x‖ ^ 2 / 8) =
          Real.exp (-‖x‖ ^ 2 / 16) * Real.exp (-‖x‖ ^ 2 / 16) := by
        rw [← Real.exp_add]; ring_nf
      have hpow_bd := ac_pow_mul_exp_bound_16 k (norm_nonneg x)
      rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
      calc (Real.exp (C * ‖x‖) + 1) * ‖pgFun (monomial v (coeff v q)) x‖
          ≤ (Real.exp (C * ‖x‖) + 1) * (‖coeff v q‖ * (‖x‖ ^ k * gaussD x)) :=
            mul_le_mul_of_nonneg_left hval (by positivity)
        _ = ‖coeff v q‖ * (‖x‖ ^ k * ((Real.exp (C * ‖x‖) + 1) * gaussD x)) := by ring
        _ ≤ ‖coeff v q‖ * (‖x‖ ^ k * (2 * Real.exp (8 * C ^ 2) * Real.exp (-‖x‖ ^ 2 / 8))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp (by positivity)) (norm_nonneg _)
        _ = 2 * Real.exp (8 * C ^ 2) * ‖coeff v q‖ *
              (‖x‖ ^ k * Real.exp (-‖x‖ ^ 2 / 16)) * Real.exp (-‖x‖ ^ 2 / 16) := by
            rw [hsplit]; ring
        _ ≤ 2 * Real.exp (8 * C ^ 2) * ‖coeff v q‖ *
              (1 + 16 ^ k * (Nat.factorial k : ℝ)) * Real.exp (-‖x‖ ^ 2 / 16) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hpow_bd (by positivity)) (Real.exp_pos _).le
        _ = Mv * Real.exp (-‖x‖ ^ 2 / 16) := rfl
    have hsum : q = ∑ v ∈ q.support, monomial v (coeff v q) :=
      (MvPolynomial.support_sum_monomial_coeff q).symm
    have hmem_sum : MemLp (fun x : Vd 4 => ∑ v ∈ q.support,
        (Real.exp (C * ‖x‖) + 1) * ‖pgFun (monomial v (coeff v q)) x‖) 2 volume :=
      memLp_finset_sum _ fun v _ => hpoly v
    refine hmem_sum.mono
      (((Continuous.add (Real.continuous_exp.comp (continuous_const.mul continuous_norm))
        continuous_const).mul (continuous_pgFun q).norm).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun x => ?_)
    have hq_eq : pgFun q x = ∑ v ∈ q.support, pgFun (monomial v (coeff v q)) x := by
      unfold pgFun; nth_rewrite 1 [hsum]; simp only [map_sum, Finset.sum_mul]
    rw [Real.norm_of_nonneg (by positivity),
      Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => by positivity),
      hq_eq, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
  exact (memLp_two_iff_integrable_sq hdom_mem.aestronglyMeasurable).mp hdom_mem

private theorem tendsto_pgLp_acTaylorPhase_mul (a : Fin 3 → ℝ) (q : MvPolynomial (Fin 4) ℂ) :
    Tendsto (fun N => pgLp (acTaylorPhasePoly a N * q)) atTop
      (nhds (momContTranslationU a (pgLp q))) := by
  let C : ℝ := ∑ i : Fin 3, |a i|
  have hint := ac_integrable_exp_mul_pgFun_sq C q
  let F : ℕ → Vd 4 → ℝ := fun N x =>
    ‖pgFun (acTaylorPhasePoly a N * q) x - translationPhase a x * pgFun q x‖ ^ 2
  have hF_meas : ∀ N, AEStronglyMeasurable (F N) volume := fun N =>
    (((continuous_pgFun _).sub ((continuous_translationPhase a).mul
      (continuous_pgFun q))).norm.pow 2).aestronglyMeasurable
  have hF_bound : ∀ N, ∀ᵐ x ∂volume, ‖F N x‖ ≤
      ((Real.exp (C * ‖x‖) + 1) * ‖pgFun q x‖) ^ 2 := by
    intro N; filter_upwards with x
    have hpg : pgFun (acTaylorPhasePoly a N * q) x =
        MvPolynomial.eval (fun j : Fin 4 => ((x j : ℝ) : ℂ)) (acTaylorPhasePoly a N) * pgFun q x := by
      simp [pgFun, map_mul, mul_assoc]
    have hdiff : ‖pgFun (acTaylorPhasePoly a N * q) x - translationPhase a x * pgFun q x‖ ≤
        (Real.exp (C * ‖x‖) + 1) * ‖pgFun q x‖ := by
      rw [hpg, ← sub_mul, norm_mul]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      calc ‖MvPolynomial.eval (fun j : Fin 4 => ((x j : ℝ) : ℂ)) (acTaylorPhasePoly a N) -
              translationPhase a x‖
          ≤ ‖MvPolynomial.eval (fun j : Fin 4 => ((x j : ℝ) : ℂ)) (acTaylorPhasePoly a N)‖ +
              ‖translationPhase a x‖ := norm_sub_le _ _
        _ ≤ Real.exp (C * ‖x‖) + 1 := by
            rw [norm_translationPhase a x]
            linarith [norm_acEval_taylorPhasePoly_le a N x]
    dsimp only [F]
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) hdiff 2
  have hF_lim : ∀ᵐ x ∂volume, Tendsto (fun N => F N x) atTop (nhds 0) := by
    filter_upwards with x
    have heq : (fun N => F N x) = fun N =>
        ‖(MvPolynomial.eval (fun j : Fin 4 => ((x j : ℝ) : ℂ)) (acTaylorPhasePoly a N) -
          translationPhase a x) * pgFun q x‖ ^ 2 := by
      funext N; dsimp only [F]
      have hpg : pgFun (acTaylorPhasePoly a N * q) x =
          MvPolynomial.eval (fun j : Fin 4 => ((x j : ℝ) : ℂ)) (acTaylorPhasePoly a N) * pgFun q x := by
        simp [pgFun, map_mul, mul_assoc]
      rw [hpg, ← sub_mul]
    rw [heq]
    have hsub : Tendsto (fun N => MvPolynomial.eval (fun j : Fin 4 => ((x j : ℝ) : ℂ))
        (acTaylorPhasePoly a N) - translationPhase a x) atTop (nhds 0) := by
      simpa using (tendsto_acEval_taylorPhasePoly a x).sub
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => translationPhase a x) atTop _)
    simpa using ((hsub.mul_const (pgFun q x)).norm).pow 2
  have hInt := MeasureTheory.tendsto_integral_of_dominated_convergence _ hF_meas hint hF_bound hF_lim
  simp only [integral_zero] at hInt
  have hsq_norm : ∀ N, ‖pgLp (acTaylorPhasePoly a N * q) - momContTranslationU a (pgLp q)‖ ^ 2 =
      ∫ x : Vd 4, F N x := by
    intro N
    let dLp : L2d 4 := pgLp (acTaylorPhasePoly a N * q) - momContTranslationU a (pgLp q)
    have hcoe : (dLp : Vd 4 → ℂ) =ᵐ[volume]
        fun x => pgFun (acTaylorPhasePoly a N * q) x - translationPhase a x * pgFun q x := by
      filter_upwards [Lp.coeFn_sub (pgLp (acTaylorPhasePoly a N * q)) (momContTranslationU a (pgLp q)),
        pgLp_coeFn (acTaylorPhasePoly a N * q), momContTranslationU_coeFn a (pgLp q),
        pgLp_coeFn q] with x hsub hp hm hq
      rw [hsub, Pi.sub_apply, hp, hm, hq]
    have hre : ‖dLp‖ ^ 2 = RCLike.re ⟪dLp, dLp⟫_ℂ := @norm_sq_eq_re_inner ℂ _ _ _ _ dLp
    have hin : ⟪dLp, dLp⟫_ℂ = ∫ x : Vd 4, ((F N x : ℝ) : ℂ) := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hcoe] with x hx
      rw [hx, RCLike.inner_apply', Complex.conj_mul']; simp [F]
    rw [hre, hin, integral_complex_ofReal]; simp
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hnorm_tend : Tendsto (fun N => Real.sqrt (∫ x : Vd 4, F N x)) atTop (nhds (Real.sqrt 0)) :=
    (Real.continuous_sqrt.tendsto 0).comp hInt
  have heq : (fun N => Real.sqrt (∫ x : Vd 4, F N x)) =
      fun N => ‖pgLp (acTaylorPhasePoly a N * q) - momContTranslationU a (pgLp q)‖ := by
    funext N; rw [← hsq_norm N, Real.sqrt_sq (norm_nonneg _)]
  rw [heq, Real.sqrt_zero] at hnorm_tend
  exact hnorm_tend

private theorem nsAcoustic_innerHam_pgLp (c : ℝ) (q : MvPolynomial (Fin 4) ℂ) :
    (nsAcousticModel c).innerHam ⟨pgLp q, pgLp_mem_core q⟩ =
      pgLp ((((1 / 2 : ℝ) : ℂ) • (momOp 0 (momOp 0 q) +
        ∑ j : Fin 3, nsAcousticForm c j * (nsAcousticForm c j * q)))) := by
  rw [Model.innerHam_pgLp]
  simp only [nsAcousticModel, Fin.sum_univ_one]

private theorem nsAcoustic_innerHam_mul_acTaylorPhasePoly (c : ℝ) (a : Fin 3 → ℝ) (N : ℕ)
    (q : MvPolynomial (Fin 4) ℂ) :
    (nsAcousticModel c).innerHam ⟨pgLp (acTaylorPhasePoly a N * q), pgLp_mem_core _⟩ =
      pgLp (acTaylorPhasePoly a N * (((1 / 2 : ℝ) : ℂ) • (momOp 0 (momOp 0 q) +
        ∑ j : Fin 3, nsAcousticForm c j * (nsAcousticForm c j * q)))) := by
  rw [nsAcoustic_innerHam_pgLp]
  congr 1
  rw [momOp_zero_mul_acPhase_comm, momOp_zero_mul_acPhase_comm]
  have hform : ∀ j : Fin 3,
      nsAcousticForm c j * (nsAcousticForm c j * (acTaylorPhasePoly a N * q)) =
        acTaylorPhasePoly a N * (nsAcousticForm c j * (nsAcousticForm c j * q)) :=
    fun j => by ring
  simp_rw [hform, ← Finset.mul_sum, ← mul_add, mul_smul_comm]

private theorem nsAcousticTranslationU_core_mem_clGraph (c : ℝ) (a : Fin 3 → ℝ)
    (v : polyGaussCore (d := 4)) :
    ((momContTranslationU a (v : L2d 4),
        momContTranslationU a ((nsAcousticModel c).innerHam v)) :
      L2d 4 × L2d 4) ∈ clGraph (nsAcousticModel c).innerHam := by
  set q := (coreRepPoly 4).equiv.symm v
  have hv : (coreRepPoly 4).equiv q = v := LinearEquiv.apply_symm_apply _ _
  have hv_coe : (v : L2d 4) = pgLp q := by
    rw [← hv]; exact congrArg Subtype.val (equiv_pgLp_d q)
  set eqPoly := (((1 / 2 : ℝ) : ℂ) • (momOp 0 (momOp 0 q) +
    ∑ j : Fin 3, nsAcousticForm c j * (nsAcousticForm c j * q)))
  have hH_coe : (nsAcousticModel c).innerHam v = pgLp eqPoly := by
    have hv' : v = ⟨pgLp q, pgLp_mem_core q⟩ := Subtype.ext hv_coe
    rw [hv']; exact nsAcoustic_innerHam_pgLp c q
  rw [hv_coe, hH_coe]
  refine (clGraph_isClosed (nsAcousticModel c).innerHam).mem_of_tendsto
    ((tendsto_pgLp_acTaylorPhase_mul a q).prodMk_nhds (tendsto_pgLp_acTaylorPhase_mul a eqPoly))
    (Filter.Eventually.of_forall fun N => mem_clGraph_of_mem_opGraph ?_)
  have hmem := mem_opGraph (nsAcousticModel c).innerHam
    ⟨pgLp (acTaylorPhasePoly a N * q), pgLp_mem_core _⟩
  rwa [nsAcoustic_innerHam_mul_acTaylorPhasePoly c a N q] at hmem

set_option maxHeartbeats 1000000 in
/-- **Spatial translation `U(a) = exp(i a · k)` commutes with `nsAcousticInnerStoneFlow c t`.** -/
theorem nsAcousticTranslationU_comm_innerStoneFlow (c : ℝ) (a : Fin 3 → ℝ) (t : ℝ) :
    (momContTranslationCLM a).comp (nsAcousticInnerStoneFlow c t) =
      (nsAcousticInnerStoneFlow c t).comp (momContTranslationCLM a) := by
  let Ua := momContTranslationCLM a
  let UaInv := momContTranslationCLM (-a)
  have hL : Ua.comp UaInv = 1 := ContinuousLinearMap.ext fun x => by
    change momContTranslationU a (momContTranslationU (-a) x) = x
    rw [← momContTranslationU_add, add_neg_cancel, momContTranslationU_zero]
  have hcl : ∀ (b : Fin 3 → ℝ) {x y : L2d 4}, (x, y) ∈ clGraph (nsAcousticModel c).innerHam →
      (momContTranslationU b x, momContTranslationU b y) ∈
        clGraph (nsAcousticModel c).innerHam := by
    intro b x y hxy
    let M := Prod.map (momContTranslationU b) (momContTranslationU b)
    have hS : IsClosed (M ⁻¹' ((clGraph (nsAcousticModel c).innerHam : Submodule ℂ _) : Set _)) :=
      (clGraph_isClosed _).preimage
        ((momContTranslationU b).continuous.prodMap (momContTranslationU b).continuous)
    exact clGraph_subset_of_isClosed hS (nsAcousticTranslationU_core_mem_clGraph c b) hxy
  have hF_ext : IsSelfAdjointExtension (nsAcousticModel c).innerHam
      (nsAcousticInnerFriedrichsUSA c).op :=
    isSelfAdjointExtension_of_positive
      (friedrichsOp_isPositiveSelfAdjointExtension
        (nsAcousticPosSymOp c) (nsAcousticPosSymOp_dense c))
  have hcl_ext : IsSelfAdjointExtension (nsAcousticModel c).innerHam
      (clExt (nsAcousticModel c).innerHam polyGaussCore_dense (Model.symmetric _)) :=
    ⟨fun v => ⟨coe_mem_clDom _ v, clExt_extends _ _ _ v⟩,
      clExt_symmetricOn _ _ _,
      clExt_selfAdjointCriterion _ _ _ (nsAcoustic_inner_esa c)⟩
  obtain ⟨hdom, hval⟩ := isSelfAdjointExtension_unique_of_esa (nsAcoustic_inner_esa c) hF_ext hcl_ext
  have hdom_mem : ∀ (b : Fin 3 → ℝ) {x : L2d 4}, x ∈ (nsAcousticInnerFriedrichsUSA c).domain →
      momContTranslationU b x ∈ (nsAcousticInnerFriedrichsUSA c).domain := by
    intro b x hx
    rw [hdom] at hx ⊢
    obtain ⟨y, hy⟩ := mem_clDom_iff.mp hx
    exact mem_clDom_iff.mpr ⟨momContTranslationU b y, hcl b hy⟩
  have hcomm_op : ∀ (b : Fin 3 → ℝ) (x : (nsAcousticInnerFriedrichsUSA c).domain),
      (nsAcousticInnerFriedrichsUSA c).op ⟨momContTranslationU b x, hdom_mem b x.2⟩ =
        momContTranslationU b ((nsAcousticInnerFriedrichsUSA c).op x) := by
    intro b x
    have hx' : (x : L2d 4) ∈ clDom (nsAcousticModel c).innerHam := hdom ▸ x.2
    have hUx' : momContTranslationU b (x : L2d 4) ∈ clDom (nsAcousticModel c).innerHam :=
      hdom ▸ hdom_mem b x.2
    rw [hval _ (hdom_mem b x.2) hUx', hval _ x.2 hx']
    have hmem := clFun_spec (nsAcousticModel c).innerHam ⟨x, hx'⟩
    exact clFun_unique polyGaussCore_dense (Model.symmetric _) (hcl b hmem)
  have hflow := isStoneFlow_stoneU (nsAcousticInnerFriedrichsUSA c)
  let V : ℝ → (L2d 4 →L[ℂ] L2d 4) :=
    fun s => Ua.comp ((nsAcousticInnerStoneFlow c s).comp UaInv)
  have hV_eq : ∀ s, V s = (nsAcousticInnerFriedrichsUSA c).stoneU s := by
    refine eq_stoneU_of_dense_core (T := nsAcousticInnerFriedrichsUSA c)
      (D := clDom (nsAcousticModel c).innerHam)
      (polyGaussCore_dense (d := 4) |>.mono fun v hv => coe_mem_clDom _ ⟨v, hv⟩) ?_ ?_
    · change Ua * ((nsAcousticInnerFriedrichsUSA c).stoneU 0 * UaInv) = 1
      rw [hflow.1, one_mul]; exact hL
    · intro x s
      have hxInv_dom : UaInv (x : L2d 4) ∈ (nsAcousticInnerFriedrichsUSA c).domain :=
        hdom_mem (-a) (hdom.symm ▸ x.2)
      obtain ⟨h_ut, hder⟩ := hflow.2.2.2 (UaInv (x : L2d 4)) hxInv_dom s
      have hV_dom : Ua (nsAcousticInnerStoneFlow c s (UaInv (x : L2d 4))) ∈
          (nsAcousticInnerFriedrichsUSA c).domain := hdom_mem a h_ut
      refine ⟨hV_dom, ?_⟩
      have hd : HasDerivAt
          (Ua ∘ fun r => (nsAcousticInnerFriedrichsUSA c).stoneU r (UaInv (x : L2d 4)))
          (Ua ((-Complex.I) • (nsAcousticInnerFriedrichsUSA c).op ⟨_, h_ut⟩)) s :=
        (Ua.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s hder
      change HasDerivAt
        (Ua ∘ fun r => (nsAcousticInnerFriedrichsUSA c).stoneU r (UaInv (x : L2d 4)))
        ((-Complex.I) • (nsAcousticInnerFriedrichsUSA c).op ⟨Ua _, hV_dom⟩) s
      convert hd using 1
      have hsub : (⟨Ua ((nsAcousticInnerStoneFlow c s) (UaInv (x : L2d 4))), hV_dom⟩ :
          (nsAcousticInnerFriedrichsUSA c).domain) =
          ⟨momContTranslationU a ((nsAcousticInnerFriedrichsUSA c).stoneU s (UaInv (x : L2d 4))),
            hdom_mem a h_ut⟩ := rfl
      rw [map_smul]
      exact congrArg ((-Complex.I) • ·) (hcomm_op a ⟨_, h_ut⟩)
  have heq := hV_eq t
  refine ContinuousLinearMap.ext fun x => ?_
  have hx := congrArg (fun T : L2d 4 →L[ℂ] L2d 4 => T (Ua x)) heq
  simp only [V, ContinuousLinearMap.comp_apply] at hx
  have hcanc : UaInv (Ua x) = x := by
    change momContTranslationU (-a) (momContTranslationU a x) = x
    rw [← momContTranslationU_add, neg_add_cancel, momContTranslationU_zero]
  rw [hcanc] at hx
  exact hx

private theorem ac_norm_stoneU (c t : ℝ) (x : L2d 4) :
    ‖nsAcousticInnerStoneFlow c t x‖ = ‖x‖ :=
  (isStoneFlow_stoneU (nsAcousticInnerFriedrichsUSA c)).2.2.1 t x

private theorem ac_gammaPow_comp (Hs : IPSpace)
    (U V : Hs.carrier →L[ℂ] Hs.carrier)
    (hU : ∀ x, ‖U x‖ = ‖x‖) (hV : ∀ x, ‖V x‖ = ‖x‖)
    (hUV : ∀ x, ‖(U.comp V) x‖ = ‖x‖) :
    ∀ (n : ℕ) (w : (Hs.pow n).carrier),
      gammaPowIsometry Hs (U.comp V) hUV n w =
        gammaPowIsometry Hs U hU n (gammaPowIsometry Hs V hV n w)
  | 0, w => by simp [gammaPowIsometry]
  | n + 1, w => by
      induction w using TensorProduct.induction_on with
      | zero => simp
      | tmul a b =>
        change (U (V a)) ⊗ₜ[ℂ] gammaPowIsometry Hs (U.comp V) hUV n b =
          (U (V a)) ⊗ₜ[ℂ] gammaPowIsometry Hs U hU n (gammaPowIsometry Hs V hV n b)
        rw [ac_gammaPow_comp Hs U V hU hV hUV n b]
      | add x y hx hy => simp [hx, hy]

private theorem ac_gammaBosonic_comp (Hs : IPSpace)
    (U V : Hs.carrier →L[ℂ] Hs.carrier)
    (hU : ∀ x, ‖U x‖ = ‖x‖) (hV : ∀ x, ‖V x‖ = ‖x‖)
    (hUV : ∀ x, ‖(U.comp V) x‖ = ‖x‖) :
    gammaBosonicCompleteCLM Hs (U.comp V) hUV =
      (gammaBosonicCompleteCLM Hs U hU).comp (gammaBosonicCompleteCLM Hs V hV) := by
  have hsec : ∀ (n : ℕ) (z : fockSector Hs n),
      gammaSectorCLM Hs (U.comp V) hUV n z =
        gammaSectorCLM Hs U hU n (gammaSectorCLM Hs V hV n z) := by
    intro n z
    refine UniformSpace.Completion.induction_on z
      (isClosed_eq (gammaSectorCLM Hs (U.comp V) hUV n).continuous
        ((gammaSectorCLM Hs U hU n).continuous.comp (gammaSectorCLM Hs V hV n).continuous))
      fun w => ?_
    change (gammaPowIsometry Hs (U.comp V) hUV n).toContinuousLinearMap.completion (w : _) =
      (gammaPowIsometry Hs U hU n).toContinuousLinearMap.completion
        ((gammaPowIsometry Hs V hV n).toContinuousLinearMap.completion (w : _))
    rw [ContinuousLinearMap.completion_apply_coe, ContinuousLinearMap.completion_apply_coe,
      ContinuousLinearMap.completion_apply_coe]
    change (((gammaPowIsometry Hs (U.comp V) hUV n) w : (Hs.pow n).carrier) : fockSector Hs n) =
      (((gammaPowIsometry Hs U hU n) ((gammaPowIsometry Hs V hV n) w) : (Hs.pow n).carrier) :
        fockSector Hs n)
    exact congrArg (fun u : (Hs.pow n).carrier => (u : fockSector Hs n))
      (ac_gammaPow_comp Hs U V hU hV hUV n w)
  refine ContinuousLinearMap.ext fun x => lp.ext (funext fun n => ?_)
  apply Subtype.ext
  exact hsec n (x n : fockSector Hs n)

/-- **Outer translation `Γ(U(a))` commutes with `nsAcousticOuterStoneFlow c t`.** -/
theorem nsAcousticOuterTranslationU_comm_outerStoneFlow (c : ℝ) (a : Fin 3 → ℝ) (t : ℝ) :
    (outerTranslationCLM a).comp (nsAcousticOuterStoneFlow c t) =
      (nsAcousticOuterStoneFlow c t).comp (outerTranslationCLM a) := by
  rw [nsAcoustic_outerStoneFlow_eq_gammaBosonic c t, outerTranslationCLM_eq_gamma a]
  have hPU : ∀ x,
      ‖((momContTranslationCLM a).comp (nsAcousticInnerStoneFlow c t)) x‖ = ‖x‖ :=
    fun x => by simp [(momContTranslationU a).norm_map, ac_norm_stoneU c t x]
  have hUP : ∀ x,
      ‖((nsAcousticInnerStoneFlow c t).comp (momContTranslationCLM a)) x‖ = ‖x‖ :=
    fun x => by simp [ac_norm_stoneU c t _, (momContTranslationU a).norm_map]
  rw [← ac_gammaBosonic_comp (L2dSpace 4)
      (momContTranslationCLM a) (nsAcousticInnerStoneFlow c t)
      (momContTranslationU a).norm_map (ac_norm_stoneU c t) hPU,
    ← ac_gammaBosonic_comp (L2dSpace 4)
      (nsAcousticInnerStoneFlow c t) (momContTranslationCLM a)
      (ac_norm_stoneU c t) (momContTranslationU a).norm_map hUP]
  have hcomm := nsAcousticTranslationU_comm_innerStoneFlow c a t
  congr 1

/-- **Dirac momentum-constraint obstructions** (inherited directly on `L²(ℝ_s × ℝ³_k)`). -/
theorem nsAcoustic_no_translation_invariant_nonzero_vector (ψ : L2d 4)
    (h : ∀ a : Fin 3 → ℝ, momContTranslationU a ψ = ψ) : ψ = 0 :=
  no_translation_invariant_nonzero_vector ψ h

theorem nsAcoustic_pure_projector_not_translation_invariant {ψ : L2d 4} (hψ : ψ ≠ 0) :
    ¬ ∀ a : Fin 3 → ℝ,
      (momContTranslationCLM a).comp (rankOneProj ψ) =
        (rankOneProj ψ).comp (momContTranslationCLM a) :=
  pure_projector_not_translation_invariant hψ

theorem nsAcoustic_const_k_not_square_integrable (f : Vd 4 → ℂ)
    (hdep : ∀ x y : Vd 4, x 0 = y 0 → f x = f y)
    (hmem : MemLp f 2 (volume : Measure (Vd 4))) :
    f =ᵐ[volume] 0 :=
  const_k_not_square_integrable f hdep hmem

/-- **Center-of-mass `DensityMix` return-amplitude invariance** on inner and outer acoustic NS. -/
theorem nsAcousticTranslationMix_return_amplitude_eq (c : ℝ) (t : ℝ)
    (n : ℕ) (w : Fin n → ℝ) (hw0 : ∀ j, 0 ≤ w j) (hw1 : ∑ j, w j = 1)
    (a : Fin n → Fin 3 → ℝ) (ψ : L2d 4) :
    (translationMix n w hw0 hw1 a ψ).exp (nsAcousticInnerStoneFlow c t) =
      inner ℂ ψ (nsAcousticInnerStoneFlow c t ψ) :=
  translationMix_exp_eq_of_comm n w hw0 hw1 a ψ _
    (fun b => nsAcousticTranslationU_comm_innerStoneFlow c b t)

theorem nsAcousticOuterTranslationMix_return_amplitude_eq (c : ℝ) (t : ℝ)
    (n : ℕ) (w : Fin n → ℝ) (hw0 : ∀ j, 0 ≤ w j) (hw1 : ∑ j, w j = 1)
    (a : Fin n → Fin 3 → ℝ) (Ψ : hbosonicFock (L2dSpace 4)) :
    (outerTranslationMix n w hw0 hw1 a Ψ).exp (nsAcousticOuterStoneFlow c t) =
      inner ℂ Ψ (nsAcousticOuterStoneFlow c t Ψ) :=
  outerTranslationMix_exp_eq_of_comm n w hw0 hw1 a Ψ _
    (fun b => nsAcousticOuterTranslationU_comm_outerStoneFlow c b t)

/-! ### Borel spectral PVMs for inner and outer acoustic NS (`NS-F2`) -/

def nsAcousticInnerCayleyCLM (c : ℝ) : L2d 4 →L[ℂ] L2d 4 :=
  cayleyCLM (nsAcousticInnerFriedrichsUSA c)

def nsAcousticOuterCayleyCLM (c : ℝ) :
    hbosonicFock (L2dSpace 4) →L[ℂ] hbosonicFock (L2dSpace 4) :=
  cayleyCLM (nsAcousticOuterFriedrichsUSA c)

private theorem measurable_cayleyInv_re : Measurable (fun z : ℂ => (cayleyInv z).re) :=
  Complex.continuous_re.measurable.comp
    ((measurable_const.mul (measurable_const.add measurable_id)).div
      (measurable_const.sub measurable_id))

def nsAcousticInnerPvm (c : ℝ) : Pvm ℝ (L2d 4) :=
  (spectralPvmGeneral (nsAcousticInnerCayleyCLM c) (isStarNormal_cayleyCLM _)).map
    (measurable_cayleyInv_re.comp continuous_subtype_val.measurable)

def nsAcousticOuterPvm (c : ℝ) : Pvm ℝ (hbosonicFock (L2dSpace 4)) :=
  (spectralPvmGeneral (nsAcousticOuterCayleyCLM c) (isStarNormal_cayleyCLM _)).map
    (measurable_cayleyInv_re.comp continuous_subtype_val.measurable)

set_option maxHeartbeats 1000000 in
private theorem nsAcoustic_inner_ker_eq_bot {c : ℝ} (hc : c ≠ 0)
    (x : (nsAcousticInnerFriedrichsUSA c).domain)
    (hx : (nsAcousticInnerFriedrichsUSA c).op x = 0) : (x : L2d 4) = 0 := by
  have hF_ext : IsSelfAdjointExtension (nsAcousticModel c).innerHam
      (nsAcousticInnerFriedrichsUSA c).op :=
    isSelfAdjointExtension_of_positive
      (friedrichsOp_isPositiveSelfAdjointExtension
        (nsAcousticPosSymOp c) (nsAcousticPosSymOp_dense c))
  have hcl_ext : IsSelfAdjointExtension (nsAcousticModel c).innerHam
      (clExt (nsAcousticModel c).innerHam polyGaussCore_dense (Model.symmetric _)) :=
    ⟨fun v => ⟨coe_mem_clDom _ v, clExt_extends _ _ _ v⟩,
      clExt_symmetricOn _ _ _,
      clExt_selfAdjointCriterion _ _ _ (nsAcoustic_inner_esa c)⟩
  have hsame := isSelfAdjointExtension_unique_of_esa (nsAcoustic_inner_esa c) hF_ext hcl_ext
  have hxcl : (x : L2d 4) ∈ clDom (nsAcousticModel c).innerHam := hsame.1 ▸ x.2
  have hcl0 : clFun (nsAcousticModel c).innerHam ⟨x, hxcl⟩ = 0 := by
    have := hsame.2 _ x.2 hxcl
    exact this.symm.trans hx
  have hmem : ((x : L2d 4), (0 : L2d 4)) ∈ clGraph (nsAcousticModel c).innerHam :=
    hcl0 ▸ clFun_spec (nsAcousticModel c).innerHam ⟨x, hxcl⟩
  have hmem_closure : ((x : L2d 4), (0 : L2d 4)) ∈
      closure (opGraph (nsAcousticModel c).innerHam : Set (L2d 4 × L2d 4)) := by
    simpa [clGraph] using hmem
  rw [Metric.mem_closure_iff] at hmem_closure
  have hex : ∀ n : ℕ, ∃ v : polyGaussCore (d := 4),
      ‖(v : L2d 4) - (x : L2d 4)‖ < 1 / (n + 1 : ℝ) ∧
        ‖(nsAcousticModel c).innerHam v‖ < 1 / (n + 1 : ℝ) := by
    intro n
    obtain ⟨p, hp, hdist⟩ := hmem_closure (1 / (n + 1 : ℝ)) (by positivity)
    obtain ⟨v, rfl⟩ := hp
    refine ⟨v, ?_, ?_⟩
    · have h := (le_max_left _ _).trans_lt (by simpa [Prod.dist_eq, dist_eq_norm] using hdist)
      simpa [norm_sub_rev] using h
    · have h := (le_max_right _ _).trans_lt (by simpa [Prod.dist_eq, dist_eq_norm] using hdist)
      simpa [norm_sub_rev] using h
  choose v hv1 hv2 using hex
  have hvtend : Tendsto (fun n => (v n : L2d 4)) atTop (𝓝 (x : L2d 4)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => (hv1 n).le) ?_
    exact tendsto_one_div_add_atTop_nhds_zero_nat
  have hHtend : Tendsto (fun n => (nsAcousticModel c).innerHam (v n)) atTop (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => by simpa using (hv2 n).le) ?_
    simpa only [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  let acF (w : polyGaussCore (d := 4)) : L2d 4 :=
    pgLp (nsAcousticForm c 0 * (coreRepPoly 4).equiv.symm w)
  have hprod_zero : Tendsto (fun n => ‖acF (v n)‖ ^ 2) atTop (𝓝 0) := by
    have hq_tend : Tendsto (fun n => quadForm (nsAcousticModel c).innerHam (v n)) atTop (𝓝 0) := by
      have hi : Tendsto (fun n => inner ℂ (v n : L2d 4) ((nsAcousticModel c).innerHam (v n)))
          atTop (𝓝 (inner ℂ (x : L2d 4) (0 : L2d 4))) :=
        Filter.Tendsto.inner (𝕜 := ℂ) hvtend hHtend
      rw [inner_zero_right] at hi
      exact (Complex.continuous_re.tendsto 0).comp hi
    have hq_mul : Tendsto (fun n => (2 : ℝ) * quadForm (nsAcousticModel c).innerHam (v n))
        atTop (𝓝 0) := by
      simpa only [mul_zero] using hq_tend.const_mul (2 : ℝ)
    refine squeeze_zero (fun _ => sq_nonneg _) (fun n => ?_) hq_mul
    set p : MvPolynomial (Fin 4) ℂ := (coreRepPoly 4).equiv.symm (v n)
    have hv_eq : (v n : L2d 4) = pgLp p := by
      have h := congrArg Subtype.val (equiv_pgLp_d p)
      rw [LinearEquiv.apply_symm_apply] at h; exact h
    have hH_eq : (nsAcousticModel c).innerHam (v n) =
        pgLp (((1 / 2 : ℝ) : ℂ) • (momOp 0 (momOp 0 p) +
          ∑ r : Fin 3, nsAcousticForm c r * (nsAcousticForm c r * p))) := by
      have hv' : v n = ⟨pgLp p, pgLp_mem_core p⟩ := Subtype.ext hv_eq
      rw [hv']; exact nsAcoustic_innerHam_pgLp c p
    have hpg_lin : pgLp (((1 / 2 : ℝ) : ℂ) • (momOp 0 (momOp 0 p) +
          ∑ r : Fin 3, nsAcousticForm c r * (nsAcousticForm c r * p))) =
        ((1 / 2 : ℝ) : ℂ) • (pgLp (momOp 0 (momOp 0 p)) +
          ∑ r : Fin 3, pgLp (nsAcousticForm c r * (nsAcousticForm c r * p))) := by
      change pgMap _ = _
      rw [map_smul, map_add, map_sum]; rfl
    have hm : (inner ℂ (pgLp p) (pgLp (momOp 0 (momOp 0 p))) : ℂ).re =
        ‖pgLp (momOp 0 p)‖ ^ 2 := by
      have hs := (momOp_polySym (d := 4) 0) p (momOp 0 p)
      rw [inner_pgLp_pgLp]
      have hs' : gaussInt (starP p * momOp 0 (momOp 0 p)) =
          gaussInt (starP (momOp 0 p) * momOp 0 p) := hs.symm
      change (gaussInt (starP p * momOp 0 (momOp 0 p))).re = _
      rw [hs', ← inner_pgLp_pgLp, inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]
      norm_cast
    have hf : ∀ r : Fin 3,
        (inner ℂ (pgLp p) (pgLp (nsAcousticForm c r * (nsAcousticForm c r * p))) : ℂ).re =
          ‖pgLp (nsAcousticForm c r * p)‖ ^ 2 := fun r => by
      have hs := (mulOp_polySym (realCoeff_nsAcousticForm c r)) p (nsAcousticForm c r * p)
      simp only [mulOp_apply] at hs
      rw [inner_pgLp_pgLp]
      have hs' : gaussInt (starP p * (nsAcousticForm c r * (nsAcousticForm c r * p))) =
          gaussInt (starP (nsAcousticForm c r * p) * (nsAcousticForm c r * p)) := hs.symm
      change (gaussInt (starP p * (nsAcousticForm c r * (nsAcousticForm c r * p)))).re = _
      rw [hs', ← inner_pgLp_pgLp, inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]
      norm_cast
    have hq : quadForm (nsAcousticModel c).innerHam (v n) =
        (1 / 2 : ℝ) * (‖pgLp (momOp 0 p)‖ ^ 2 +
          ∑ r : Fin 3, ‖pgLp (nsAcousticForm c r * p)‖ ^ 2) := by
      unfold quadForm
      rw [hv_eq, hH_eq, hpg_lin, inner_smul_right, inner_add_right, inner_sum,
        Complex.re_ofReal_mul, Complex.add_re, Complex.re_sum, hm]
      congr 2; exact Finset.sum_congr rfl fun r _ => hf r
    have h2 : ‖pgLp (nsAcousticForm c 0 * p)‖ ^ 2 ≤
        ∑ r : Fin 3, ‖pgLp (nsAcousticForm c r * p)‖ ^ 2 :=
      Finset.single_le_sum (f := fun r : Fin 3 => ‖pgLp (nsAcousticForm c r * p)‖ ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ (0 : Fin 3))
    have hgoal : ‖acF (v n)‖ ^ 2 = ‖pgLp (nsAcousticForm c 0 * p)‖ ^ 2 := rfl
    rw [hgoal, hq]
    linarith [sq_nonneg ‖pgLp (momOp 0 p)‖]
  have hnorm_zero : Tendsto (fun n => ‖acF (v n)‖) atTop (𝓝 0) := by
    have h := (Real.continuous_sqrt.tendsto 0).comp hprod_zero
    have heq : (fun n => Real.sqrt (‖acF (v n)‖ ^ 2)) = fun n => ‖acF (v n)‖ := by
      funext n; exact Real.sqrt_sq (norm_nonneg _)
    simpa only [Function.comp_def, heq, Real.sqrt_zero] using h
  have hLp : TendstoInMeasure (volume : Measure (Vd 4)) (fun n => (v n : L2d 4)) atTop (x : L2d 4) :=
    tendstoInMeasure_of_tendsto_Lp hvtend
  have hflp : Tendsto (fun n => acF (v n)) atTop (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr (by simpa using hnorm_zero)
  have hf_meas : TendstoInMeasure (volume : Measure (Vd 4)) (fun n => acF (v n)) atTop (0 : L2d 4) :=
    tendstoInMeasure_of_tendsto_Lp hflp
  obtain ⟨ns, hns, hsub1⟩ := hLp.exists_seq_tendsto_ae
  obtain ⟨ms, hms, hsub2⟩ := (hf_meas.comp hns.tendsto_atTop).exists_seq_tendsto_ae
  have hae_v : ∀ᵐ y : Vd 4 ∂volume,
      Tendsto (fun k => ((v (ns (ms k)) : L2d 4) : Vd 4 → ℂ) y) atTop
        (𝓝 (((x : L2d 4) : Vd 4 → ℂ) y)) :=
    hsub1.mono fun y hy => hy.comp hms.tendsto_atTop
  have hae_all : ∀ᵐ y : Vd 4 ∂volume, ∀ k : ℕ,
      (acF (v (ns (ms k))) : Vd 4 → ℂ) y =
        ((c : ℝ) : ℂ) * ((y (1 : Fin 4) : ℝ) : ℂ) * ((y (0 : Fin 4) : ℝ) : ℂ) *
          (((v (ns (ms k)) : L2d 4) : Vd 4 → ℂ) y) := by
    rw [ae_all_iff]
    intro k
    let pk := (coreRepPoly 4).equiv.symm (v (ns (ms k)))
    have hv_eq : (v (ns (ms k)) : L2d 4) = pgLp pk := by
      have h := congrArg Subtype.val (equiv_pgLp_d pk)
      rw [LinearEquiv.apply_symm_apply] at h; exact h
    rw [hv_eq]
    filter_upwards [pgLp_coeFn (nsAcousticForm c 0 * pk), pgLp_coeFn pk] with y hy1 hy2
    rw [show acF (v (ns (ms k))) = pgLp (nsAcousticForm c 0 * pk) from rfl, hy1, hy2]
    simp [nsAcousticForm, pgFun, mul_assoc, MvPolynomial.smul_eq_C_mul]
  have hae_zero : ∀ᵐ y : Vd 4 ∂volume,
      ((c : ℝ) : ℂ) * ((y (1 : Fin 4) : ℝ) : ℂ) * ((y (0 : Fin 4) : ℝ) : ℂ) *
        (((x : L2d 4) : Vd 4 → ℂ) y) = 0 := by
    filter_upwards [hae_v, hsub2, hae_all, Lp.coeFn_zero ℂ 2 (volume : Measure (Vd 4))] with y hyv hyf hya hz
    have ht1 : Tendsto (fun k => ((c : ℝ) : ℂ) * ((y (1 : Fin 4) : ℝ) : ℂ) *
        ((y (0 : Fin 4) : ℝ) : ℂ) * (((v (ns (ms k)) : L2d 4) : Vd 4 → ℂ) y))
        atTop (𝓝 (((c : ℝ) : ℂ) * ((y (1 : Fin 4) : ℝ) : ℂ) * ((y (0 : Fin 4) : ℝ) : ℂ) *
          (((x : L2d 4) : Vd 4 → ℂ) y))) := hyv.const_mul _
    have ht2 : Tendsto (fun k => ((c : ℝ) : ℂ) * ((y (1 : Fin 4) : ℝ) : ℂ) *
        ((y (0 : Fin 4) : ℝ) : ℂ) * (((v (ns (ms k)) : L2d 4) : Vd 4 → ℂ) y))
        atTop (𝓝 0) := by
      simpa only [← hya, hz, Pi.zero_apply] using hyf
    exact tendsto_nhds_unique ht1 ht2
  have hzero_slice : ∀ (j : Fin 4), volume {y : Vd 4 | y j = 0} = 0 := by
    intro j
    have : {y : Vd 4 | y j = 0} =
        ((EuclideanSpace.proj j : Vd 4 →L[ℝ] ℝ).toLinearMap.ker : Set (Vd 4)) := by
      ext y; simp
    rw [this]
    refine MeasureTheory.Measure.addHaar_submodule volume _ ?_
    intro htop
    have hmem : (EuclideanSpace.single j (1 : ℝ) : Vd 4) ∈
        (EuclideanSpace.proj j : Vd 4 →L[ℝ] ℝ).toLinearMap.ker := by rw [htop]; trivial
    simp at hmem
  have hae_ne0 : ∀ᵐ y : Vd 4 ∂volume, y 0 ≠ 0 := compl_mem_ae_iff.mpr (hzero_slice 0)
  have hae_ne1 : ∀ᵐ y : Vd 4 ∂volume, y 1 ≠ 0 := compl_mem_ae_iff.mpr (hzero_slice 1)
  apply MeasureTheory.Lp.ext
  filter_upwards [hae_zero, hae_ne0, hae_ne1, Lp.coeFn_zero ℂ 2 (volume : Measure (Vd 4))]
    with y hy h0 h1 hz
  rw [hz, Pi.zero_apply]
  have hc' : ((c : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc
  have h0' : ((y 0 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h0
  have h1' : ((y 1 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h1
  rcases mul_eq_zero.mp hy with hm | hx0
  · rcases mul_eq_zero.mp hm with hm2 | h0z
    · rcases mul_eq_zero.mp hm2 with hcz | h1z
      · exact absurd hcz hc'
      · exact absurd h1z h1'
    · exact absurd h0z h0'
  · exact hx0

set_option maxHeartbeats 1000000 in
/-- **Inner zero-energy eigenprojection vanishes** for `c ≠ 0`: `(nsAcousticInnerPvm c).p {0} = 0`. -/
theorem nsAcousticInnerPvm_singleton_zero_eq_zero {c : ℝ} (hc : c ≠ 0) :
    (nsAcousticInnerPvm c).p ({0} : Set ℝ) = 0 := by
  have hmeas0 : MeasurableSet ({0} : Set ℝ) := measurableSet_singleton 0
  have hmeasC : MeasurableSet ({0} : Set ℝ)ᶜ := hmeas0.compl
  let T := nsAcousticInnerFriedrichsUSA c
  let C := nsAcousticInnerCayleyCLM c
  have hCnorm : IsStarNormal C := isStarNormal_cayleyCLM T
  have hspec_norm : ∀ z : spectrum ℂ C, ‖(z : ℂ)‖ = 1 :=
    fun z => cayley_spectrum_norm T z
  have hm_en : Measurable (fun z : spectrum ℂ C => (cayleyInv (z : ℂ)).re) :=
    measurable_cayleyInv_re.comp continuous_subtype_val.measurable
  refine ContinuousLinearMap.ext fun x => ?_
  rw [ContinuousLinearMap.zero_apply]
  let u := (nsAcousticInnerPvm c).p ({0} : Set ℝ) x
  have hu_compl : (nsAcousticInnerPvm c).p ({0} : Set ℝ)ᶜ u = 0 := by
    change (nsAcousticInnerPvm c).p ({0} : Set ℝ)ᶜ ((nsAcousticInnerPvm c).p ({0} : Set ℝ) x) = 0
    exact Pvm.orthogonal (nsAcousticInnerPvm c) hmeasC hmeas0 disjoint_compl_left x
  have hmC : spectralMeasure C hCnorm u
      (((fun z : ℂ => (cayleyInv z).re) ∘ Subtype.val) ⁻¹' ({0} : Set ℝ)ᶜ) = 0 := by
    have hpvm : pvmMeasure (nsAcousticInnerPvm c) u ({0} : Set ℝ)ᶜ = 0 :=
      (pvmMeasure_eq_zero_iff (nsAcousticInnerPvm c) u hmeasC).mpr hu_compl
    rw [nsAcousticInnerPvm, Pvm.pvmMeasure_map, pvmMeasure_spectralPvmGeneral_eq_spectralMeasure] at hpvm
    rw [Measure.map_apply (measurable_cayleyInv_re.comp continuous_subtype_val.measurable) hmeasC] at hpvm
    exact hpvm
  have hm1 : spectralMeasure C hCnorm u {z : spectrum ℂ C | (z : ℂ) = 1} = 0 :=
    cayley_spectralMeasure_singleton_one_eq_zero T u
  have hae : ∀ᵐ z : spectrum ℂ C ∂(spectralMeasure C hCnorm u), (z : ℂ) = -1 := by
    have h0 : ∀ᵐ z : spectrum ℂ C ∂(spectralMeasure C hCnorm u),
        z ∉ ((fun w : ℂ => (cayleyInv w).re) ∘ Subtype.val) ⁻¹' ({0} : Set ℝ)ᶜ :=
      ae_iff.mpr (by simpa using hmC)
    have h1 : ∀ᵐ z : spectrum ℂ C ∂(spectralMeasure C hCnorm u), (z : ℂ) ≠ 1 :=
      ae_iff.mpr (by simpa using hm1)
    filter_upwards [h0, h1] with z hz0 hz1
    have hE0 : (cayleyInv (z : ℂ)).re = 0 := by simpa using hz0
    have hI0 : (cayleyInv (z : ℂ)).im = 0 := cayleyInv_im_eq_zero (hspec_norm z) hz1
    have hZ0 : cayleyInv (z : ℂ) = 0 := Complex.ext hE0 hI0
    unfold cayleyInv at hZ0
    have hden : (1 : ℂ) - (z : ℂ) ≠ 0 := sub_ne_zero.mpr (Ne.symm hz1)
    have hnum : Complex.I * (1 + (z : ℂ)) = 0 := by
      rwa [div_eq_zero_iff, or_iff_left hden] at hZ0
    have h1z : (1 : ℂ) + (z : ℂ) = 0 := (mul_eq_zero.mp hnum).resolve_left Complex.I_ne_zero
    exact eq_neg_of_add_eq_zero_right h1z
  have hop_bound : ∀ z : spectrum ℂ C, ‖opSymbol T z‖ ≤ 1 := fun z => by
    have h1 : ‖(1 : ℂ) + (z : ℂ)‖ ≤ 2 := by
      calc ‖(1 : ℂ) + (z : ℂ)‖ ≤ ‖(1 : ℂ)‖ + ‖(z : ℂ)‖ := norm_add_le _ _
        _ = 2 := by rw [norm_one, hspec_norm z]; norm_num
    calc ‖opSymbol T z‖ = ‖((1 : ℂ) + (z : ℂ)) / 2‖ := by rw [opSymbol_apply]
      _ = ‖(1 : ℂ) + (z : ℂ)‖ / 2 := by rw [norm_div, Complex.norm_ofNat]
      _ ≤ 2 / 2 := by gcongr
      _ = 1 := by norm_num
  have hcalc : borelCalculus C hCnorm (opSymbol T).continuous.measurable 1 zero_le_one hop_bound =
      (2 : ℂ)⁻¹ • (1 + C) := by
    let g := opSymbol T
    have heq := (borelCalculus_eq_iff_independent C hCnorm
      g.continuous.measurable 1 zero_le_one hop_bound
      g.continuous.measurable ‖g‖ (norm_nonneg g) (fun z => g.norm_coe_le_norm z)).mpr
      fun _ => Filter.Eventually.of_forall fun _ => rfl
    rw [heq]
    change borelCalculus (cayleyCLM T) (isStarNormal_cayleyCLM T)
      g.continuous.measurable ‖g‖ (norm_nonneg g) (fun z => g.norm_coe_le_norm z) =
      (2 : ℂ)⁻¹ • (1 + cayleyCLM T)
    rw [borelCalculus_cfc]
    exact cfcHom_opSymbol_eq T
  have hnorm_Vu : ‖((2 : ℂ)⁻¹ • (1 + C)) u‖ ^ 2 = 0 := by
    have h := norm_borelCalculus_apply_sq (T := C) (hT := hCnorm) (C := 1)
      (opSymbol T).continuous.measurable zero_le_one hop_bound u
    rw [hcalc] at h
    rw [h]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hae] with z hz
    simp [opSymbol_apply, hz]
  have hVu : C u = -u := by
    have h0 : ((2 : ℂ)⁻¹ • (1 + C)) u = 0 :=
      norm_eq_zero.mp (eq_zero_of_pow_eq_zero hnorm_Vu)
    have h2 : (1 + C) u = 0 := by
      have := congrArg (fun v => (2 : ℂ) • v) h0
      simpa [smul_smul] using this
    exact eq_neg_of_add_eq_zero_right (by simpa using h2)
  let r := T.res (-1) u
  have hr_coe : (r : L2d 4) = (-Complex.I) • u := by
    rw [res_neg_one_eq_cayley]
    change (2 * Complex.I)⁻¹ • (u - C u) = (-Complex.I) • u
    rw [hVu, sub_neg_eq_add, ← two_smul ℂ u, smul_smul]
    have hinv : (2 * Complex.I)⁻¹ * (2 : ℂ) = -Complex.I := by
      field_simp [Complex.I_ne_zero]; rw [Complex.I_sq]; ring
    rw [hinv]
  have hu_dom : u ∈ T.domain := by
    have : u = Complex.I • (r : L2d 4) := by
      rw [hr_coe, smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul]
    rw [this]; exact T.domain.smul_mem _ r.2
  have hop_r : T.op r = 0 := by
    have hadd := add_cayley_shift T r
    have hsh : T.shift (-1) r = u := T.shift_res (by norm_num) u
    rw [hsh] at hadd
    change u + C u = (2 : ℂ) • T.op r at hadd
    rw [hVu, add_neg_cancel] at hadd
    have h2 : (2 : ℂ) ≠ 0 := by norm_num
    have := congrArg (fun v => (2 : ℂ)⁻¹ • v) hadd
    simpa [smul_smul, inv_mul_cancel₀ h2] using this.symm
  have hop_u : T.op ⟨u, hu_dom⟩ = 0 := by
    have hur : (⟨u, hu_dom⟩ : T.domain) = Complex.I • r :=
      Subtype.ext (by rw [Submodule.coe_smul, hr_coe, smul_smul, mul_neg, Complex.I_mul_I,
        neg_neg, one_smul])
    rw [hur, map_smul, hop_r, smul_zero]
  exact nsAcoustic_inner_ker_eq_bot hc ⟨u, hu_dom⟩ hop_u

set_option maxHeartbeats 1000000 in
/-- **The empty outer vacuum `Ω_out` is fixed by the zero-energy projection of
`nsAcousticOuterPvm c`.** -/
theorem nsAcousticOuterPvm_vacuum_fixed (c : ℝ) :
    (nsAcousticOuterPvm c).p ({0} : Set ℝ)
      (Model.vacuum 4 : hbosonicFock (L2dSpace 4)) =
      (Model.vacuum 4 : hbosonicFock (L2dSpace 4)) := by
  have hmeas0 : MeasurableSet ({0} : Set ℝ) := measurableSet_singleton 0
  have hmeasC : MeasurableSet ({0} : Set ℝ)ᶜ := hmeas0.compl
  let T := nsAcousticOuterFriedrichsUSA c
  let C := nsAcousticOuterCayleyCLM c
  let vac : hbosonicFock (L2dSpace 4) := Model.vacuum 4
  have hCnorm : IsStarNormal C := isStarNormal_cayleyCLM T
  have hF_ext : IsSelfAdjointExtension (nsAcousticModel c).outerHam T.op :=
    isSelfAdjointExtension_of_positive
      (friedrichsOp_isPositiveSelfAdjointExtension
        (hbosonicDGammaPosSymOp (nsAcousticPosSymOp c))
        (dense_hbosonicDGammaDom (nsAcousticPosSymOp c) (nsAcousticPosSymOp_dense c)))
  obtain ⟨hdom, hval⟩ := hF_ext.1 (Model.vacuum 4)
  have hvac_op : T.op ⟨vac, hdom⟩ = 0 := hval.trans (Model.vacuum_energy_zero (nsAcousticModel c))
  have hVvac_c : C vac = -vac := by
    have hshift := BookProof.ChapterCayleyTransform.cayley_shift T ⟨vac, hdom⟩
    change C (T.shift (-1) ⟨vac, hdom⟩) = T.shift 1 ⟨vac, hdom⟩ at hshift
    rw [T.shift_apply, T.shift_apply, hvac_op] at hshift
    have hcay : Complex.I • C vac = -(Complex.I • vac) := by simpa using hshift
    have h := congrArg (fun v => (-Complex.I) • v) hcay
    dsimp only at h
    have hII : (-Complex.I) * Complex.I = 1 := by rw [neg_mul, Complex.I_mul_I, neg_neg]
    rw [smul_smul, hII, one_smul, smul_neg, smul_smul, hII, one_smul] at h
    exact h
  have hVvac : ((2 : ℂ)⁻¹ • (1 + C)) vac = 0 := by simp [hVvac_c]
  have hop_bound : ∀ z : spectrum ℂ C, ‖opSymbol T z‖ ≤ 1 := fun z => by
    have h1 : ‖(1 : ℂ) + (z : ℂ)‖ ≤ 2 := by
      calc ‖(1 : ℂ) + (z : ℂ)‖ ≤ ‖(1 : ℂ)‖ + ‖(z : ℂ)‖ := norm_add_le _ _
        _ = 2 := by rw [norm_one, cayley_spectrum_norm T z]; norm_num
    calc ‖opSymbol T z‖ = ‖((1 : ℂ) + (z : ℂ)) / 2‖ := by rw [opSymbol_apply]
      _ = ‖(1 : ℂ) + (z : ℂ)‖ / 2 := by rw [norm_div, Complex.norm_ofNat]
      _ ≤ 2 / 2 := by gcongr
      _ = 1 := by norm_num
  have hcalc : borelCalculus C hCnorm (opSymbol T).continuous.measurable 1 zero_le_one hop_bound =
      (2 : ℂ)⁻¹ • (1 + C) := by
    let g := opSymbol T
    have heq := (borelCalculus_eq_iff_independent C hCnorm
      g.continuous.measurable 1 zero_le_one hop_bound
      g.continuous.measurable ‖g‖ (norm_nonneg g) (fun z => g.norm_coe_le_norm z)).mpr
      fun _ => Filter.Eventually.of_forall fun _ => rfl
    rw [heq]
    change borelCalculus (cayleyCLM T) (isStarNormal_cayleyCLM T)
      g.continuous.measurable ‖g‖ (norm_nonneg g) (fun z => g.norm_coe_le_norm z) =
      (2 : ℂ)⁻¹ • (1 + cayleyCLM T)
    rw [borelCalculus_cfc]
    exact cfcHom_opSymbol_eq T
  have hnorm0 : ∫ z : spectrum ℂ C, ‖opSymbol T z‖ ^ 2 ∂(spectralMeasure C hCnorm vac) = 0 := by
    have h := norm_borelCalculus_apply_sq (T := C) (hT := hCnorm) (C := 1)
      (opSymbol T).continuous.measurable zero_le_one hop_bound vac
    rw [hcalc, hVvac, norm_zero, sq, mul_zero] at h
    exact h.symm
  have hae : ∀ᵐ z : spectrum ℂ C ∂(spectralMeasure C hCnorm vac), (z : ℂ) = -1 := by
    have hint : Integrable (fun z : spectrum ℂ C => ‖opSymbol T z‖ ^ 2)
        (spectralMeasure C hCnorm vac) := by
      refine Integrable.of_bound
        ((continuous_norm.comp (opSymbol T).continuous).pow 2).measurable.aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun z => ?_)
      have hle := hop_bound z
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      nlinarith [norm_nonneg (opSymbol T z)]
    have h0ae := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hint).mp hnorm0
    filter_upwards [h0ae] with z hz
    have hn : opSymbol T z = 0 := norm_eq_zero.mp (eq_zero_of_pow_eq_zero hz)
    rw [opSymbol_apply] at hn
    have h2ne : (2 : ℂ)⁻¹ ≠ 0 := by norm_num
    exact eq_neg_of_add_eq_zero_right (by simpa [h2ne] using hn)
  have hm_en : Measurable (fun z : spectrum ℂ C => (cayleyInv (z : ℂ)).re) :=
    measurable_cayleyInv_re.comp continuous_subtype_val.measurable
  have hmC : pvmMeasure (nsAcousticOuterPvm c) vac ({0} : Set ℝ)ᶜ = 0 := by
    rw [nsAcousticOuterPvm, Pvm.pvmMeasure_map, pvmMeasure_spectralPvmGeneral_eq_spectralMeasure]
    rw [Measure.map_apply (measurable_cayleyInv_re.comp continuous_subtype_val.measurable) hmeasC]
    refine measure_mono_null (fun z hz => ?_) (ae_iff.mp hae)
    intro hneg1
    simp only [Set.mem_preimage, Function.comp_apply, Set.mem_compl_iff, Set.mem_singleton_iff,
      cayleyInv, hneg1] at hz
    apply hz; norm_num
  have hPc0 : (nsAcousticOuterPvm c).p ({0} : Set ℝ)ᶜ vac = 0 :=
    (pvmMeasure_eq_zero_iff (nsAcousticOuterPvm c) vac hmeasC).mp hmC
  have hsplit : (nsAcousticOuterPvm c).p ({0} : Set ℝ) vac +
      (nsAcousticOuterPvm c).p ({0} : Set ℝ)ᶜ vac = vac := by
    rw [← Pvm.add_of_disjoint (nsAcousticOuterPvm c) hmeas0 hmeasC disjoint_compl_right,
      Set.union_compl_self, (nsAcousticOuterPvm c).univ]
  rw [hPc0, add_zero] at hsplit
  exact hsplit

/-! ## Part 4 — Compressible Schwartz convolution (`NS-C3`) & `spHam` Friedrichs (`NS-F1`) -/

section CompressibleConvolution

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- **Density-weighted pressure gradient in momentum space (`NS-C3`):**
`𝓕[(1/ρ) ∂_m p](Q) = ∫ 2π i ⟪q, m⟫ p̂(q) r̂(Q - q) dq` (where `r = 1/ρ`). -/
theorem fourier_densityWeightedPressure_convolution (r p : 𝓢(V, ℂ)) (m : V) (Q : V) :
    𝓕 (fun x => r x * (∂_{m} p : 𝓢(V, ℂ)) x) Q =
      ∫ q, (2 * Real.pi * Complex.I * ((inner ℝ q m : ℝ) : ℂ)) *
        ((𝓕 (p : V → ℂ)) q * (𝓕 (r : V → ℂ)) (Q - q)) :=
  fourier_advection_convolution r p m Q

/-- **Gradient-product convolution in momentum space (`NS-C3`):**
`𝓕[(∂_m f)(∂_n g)](Q) = ∫ (2π i ⟪q, m⟫)(2π i ⟪Q - q, n⟫) f̂(q) ĝ(Q - q) dq`. -/
theorem fourier_gradProd_convolution (f g : 𝓢(V, ℂ)) (m n : V) (Q : V) :
    𝓕 (fun x => (∂_{m} f : 𝓢(V, ℂ)) x * (∂_{n} g : 𝓢(V, ℂ)) x) Q =
      ∫ q, (2 * Real.pi * Complex.I * ((inner ℝ q m : ℝ) : ℂ)) *
        (2 * Real.pi * Complex.I * ((inner ℝ (Q - q) n : ℝ) : ℂ)) *
        ((𝓕 (f : V → ℂ)) q * (𝓕 (g : V → ℂ)) (Q - q)) := by
  rw [fourier_mul_eq_convolution (∂_{m} f) (∂_{n} g) Q]
  refine integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
  dsimp only
  rw [fourier_lineDeriv_apply f m q, fourier_lineDeriv_apply g n (Q - q)]
  ring

end CompressibleConvolution

/-- Positive symmetric operator for `spHam` on `L2dSpace 6`. -/
def spPosSymIP (nu : ℝ) (k : Fin 3 → ℝ) : PosSymOp (L2dSpace 6).carrier where
  dom := polyGaussCore (d := 6)
  op := spHam (coreRepPoly 6) nu k
  sym := spHam_symmetricOn (coreRepPoly 6) nu k
  pos := spHam_quadForm_nonneg (coreRepPoly 6) nu k

/-- **Unconditional Friedrichs conservation for Fourier-eliminated Eulerian `spHam` (`NS-F1`):**
`Γ(e^{-it spHam_F}) = e^{-it (dΓ(spHam))_F}` with no eigenbasis hypothesis. -/
theorem nsSp_outerStoneFlow_eq_gammaBosonic (nu : ℝ) (k : Fin 3 → ℝ) (t : ℝ) :
    (hbosonicFriedrichsUSA (spPosSymIP nu k) (polyGaussCore_dense (d := 6))).stoneU t =
      gammaBosonicCompleteCLM (L2dSpace 6)
        ((friedrichsUSA (spPosSymIP nu k) (polyGaussCore_dense (d := 6))).stoneU t)
        ((friedrichsUSA (spPosSymIP nu k) (polyGaussCore_dense (d := 6))).norm_stoneU_apply t) :=
  (gammaBosonic_stoneU_eq_friedrichs_stoneU (spPosSymIP nu k)
    (polyGaussCore_dense (d := 6)) t).symm

end

end BookProof.NsCompressibleLagrangian
