import BookProof.Qym.ChapterYangMillsMomContLiveCert

/-!
# Lives transition interval terms for `YangMillsMomCont`

Transcribes the exact dyadic interval endpoints of
`../unfer/target/qym_dynamic_transition_cert_yang_mills.json` (continuous
`YangMillsMomCont`, `Nc = 3`, `g = 1`, `SU(2)` structure constants, `t = 0.05`,
initial rank `3`, final rank `5`, `601` basis rows) and proves the scalar
transition-amplitude bound for any self-adjoint extension of
`ymMomContModel 3 1 su2Fabc`.

The export stores interval endpoints from directed `f64` arithmetic, so the
terms are transcribed as their exact rational values.  The finite matrix data
and the infinite-dimensional model path remain separate; this module only
supplies the scalar interval/data layer.
-/

namespace BookProof.YangMillsMomContTransitionCert

open BookProof.Phi4 BookProof.Phi4.Model
open BookProof.YangMillsMomCont BookProof.YangMillsMomContDynamic
open BookProof.SirkCrtPrecision BookProof.SirkFinitePrecision
open BookProof.ChapterStoneResolvent BookProof.StoneBridge BookProof.EsaClosure
open BookProof.YangMillsNonAbelianEsa BookProof.HermiteProductCore BookProof.FarisLavine
open BookProof.YangMillsMomContLiveCert
open scoped InnerProductSpace
open intervalIntegral Complex

noncomputable section

/-! ## Exported transition interval terms -/

/-- `initial_leakage_term` lower endpoint. -/
def ymMomContTransInitLeakLo : ℚ := (0 : ℚ)

/-- `initial_leakage_term` upper endpoint. -/
def ymMomContTransInitLeakHi : ℚ := (1518601731397885 : ℚ) / (2 : ℚ) ^ 100

/-- `coherent_integral` lower endpoint. -/
def ymMomContTransCoherentLo : ℚ := (2278021065549699 : ℚ) / (2 : ℚ) ^ 103

/-- `coherent_integral` upper endpoint. -/
def ymMomContTransCoherentHi : ℚ := (2278021065549699 : ℚ) / (2 : ℚ) ^ 103

/-- `final_residual_term` lower endpoint. -/
def ymMomContTransFinalResLo : ℚ := (1537089362652735 : ℚ) / (2 : ℚ) ^ 79

/-- `final_residual_term` upper endpoint. -/
def ymMomContTransFinalResHi : ℚ := (409956400922061 : ℚ) / (2 : ℚ) ^ 50

/-- `near_seed_mismatch` upper endpoint. -/
def ymMomContTransNearMismatchHi : ℚ := (0 : ℚ)

/-- `near_seed_term` upper endpoint. -/
def ymMomContTransNearHi : ℚ := (0 : ℚ)

/-- `amplitude_bound` lower endpoint. -/
def ymMomContTransAmpLo : ℚ := (1537089498433371 : ℚ) / (2 : ℚ) ^ 79

/-- `amplitude_bound` upper endpoint. -/
def ymMomContTransAmpHi : ℚ := (1639825603688251 : ℚ) / (2 : ℚ) ^ 52

/-- `initial_path_leakage` endpoint. -/
def ymMomContTransInitPathLeak : ℚ := (379650432849471 : ℚ) / (2 : ℚ) ^ 98

/-- `final_path_leakage` endpoint. -/
def ymMomContTransFinalPathLeak : ℚ := (5018719645899581 : ℚ) / (2 : ℚ) ^ 80

/-- `initial_residual_integral` endpoint. -/
def ymMomContTransInitResIntegral : ℚ := (5517291715255555 : ℚ) / (2 : ℚ) ^ 53

/-- `final_residual_integral_only` endpoint. -/
def ymMomContTransFinalResIntegral : ℚ := (2694203637828107 : ℚ) / (2 : ℚ) ^ 51

/-- `final_seed_norm` lower endpoint. -/
def ymMomContTransFinalSeedNormLo : ℚ := (0 : ℚ)

/-- `final_seed_norm` upper endpoint. -/
def ymMomContTransFinalSeedNormHi : ℚ := (2251799813685249 : ℚ) / (2 : ℚ) ^ 51

def ymMomContTransDegree : ℕ := 24

def ymMomContTransK : ℕ := 103

def ymMomContTransTime : ℚ := (3602879701896397 : ℚ) / (2 : ℚ) ^ 56

def ymMomContTransInitialGeneratorNorm : ℚ :=
  (7932998046495585 : ℚ) / (2 : ℚ) ^ 47

def ymMomContTransFinalGeneratorNorm : ℚ :=
  (5131060402377831 : ℚ) / (2 : ℚ) ^ 46

theorem ymMomContTrans_interval_arithmetic :
    (ymMomContTransInitLeakLo : ℝ) ≤ (ymMomContTransInitLeakHi : ℝ) ∧
    (ymMomContTransCoherentLo : ℝ) ≤ (ymMomContTransCoherentHi : ℝ) ∧
    (ymMomContTransFinalResLo : ℝ) ≤ (ymMomContTransFinalResHi : ℝ) ∧
    (ymMomContTransNearMismatchHi : ℝ) = 0 ∧
    (ymMomContTransNearHi : ℝ) = 0 ∧
    (ymMomContTransAmpLo : ℝ) ≤ (ymMomContTransAmpHi : ℝ) ∧
    (ymMomContTransAmpHi : ℝ) < 1 ∧
    (ymMomContTransFinalSeedNormLo : ℝ) ≤
      (ymMomContTransFinalSeedNormHi : ℝ) ∧
    (ymMomContTransInitLeakHi : ℝ) + (ymMomContTransCoherentHi : ℝ) +
      (ymMomContTransFinalResHi : ℝ) + (ymMomContTransNearHi : ℝ) ≤
        (ymMomContTransAmpHi : ℝ) := by
  norm_num [ymMomContTransInitLeakLo, ymMomContTransInitLeakHi,
    ymMomContTransCoherentLo, ymMomContTransCoherentHi,
    ymMomContTransFinalResLo, ymMomContTransFinalResHi,
    ymMomContTransNearMismatchHi, ymMomContTransNearHi,
    ymMomContTransAmpLo, ymMomContTransAmpHi,
    ymMomContTransFinalSeedNormLo, ymMomContTransFinalSeedNormHi]

/-- **Live scalar transition-amplitude bound** for the continuous
`YangMillsMomCont` cell (`Nc = 3`, `g = 1`, `SU(2)` structure constants,
`t = 0.05`).  The exported interval upper bounds enclose the three Duhamel
charges, and their sum lies below the exported `amplitude_bound` high
endpoint. -/
theorem ymMomCont_live_transition_amplitude_bound
    (T : UnboundedSelfAdjoint (L2d 12))
    (hext : IsSelfAdjointExtension (ymMomContModel 3 1 su2Fabc).innerHam T.op)
    {ψi ψf : L2d 12} (hψf : conjL2 12 ψf = ψf)
    {t : ℝ} (ht : 0 ≤ t) {wi wi' ri : ℝ → L2d 12}
    (hwi_dom : ∀ s ∈ Set.uIcc 0 t, wi s ∈ T.domain)
    (hwi_deriv : ∀ s ∈ Set.uIcc 0 t, HasDerivAt wi (wi' s) s)
    (hri_eq : ∀ s (hs : s ∈ Set.uIcc 0 t),
      ri s = wi' s + Complex.I • T.op ⟨wi s, hwi_dom s hs⟩)
    (hri_cont : ContinuousOn ri (Set.uIcc 0 t))
    {wf wf' rf : ℝ → L2d 12}
    (hwf_dom : ∀ s ∈ Set.uIcc 0 t, wf s ∈ T.domain)
    (hwf_deriv : ∀ s ∈ Set.uIcc 0 t, HasDerivAt wf (wf' s) s)
    (hrf_eq : ∀ s (hs : s ∈ Set.uIcc 0 t),
      rf s = wf' s + Complex.I • T.op ⟨wf s, hwf_dom s hs⟩)
    (hrf_cont : ContinuousOn rf (Set.uIcc 0 t))
    (hinit : ‖ψi - wi 0‖ * ‖ψf‖ ≤ (ymMomContTransInitLeakHi : ℝ))
    (hcoh : ‖∫ s in (0 : ℝ)..t,
        ⟪conjL2 12 (wf (t - s)), ri s⟫_ℂ‖ ≤
      (ymMomContTransCoherentHi : ℝ))
    (hfinal : ∫ s in (0 : ℝ)..t,
        (‖ψf - wf 0‖ + ∫ u in (0 : ℝ)..(t - s), ‖rf u‖) * ‖ri s‖ ≤
      (ymMomContTransFinalResHi : ℝ)) :
    ‖⟪ψf, T.stoneU t ψi⟫_ℂ - ⟪ψf, wi t⟫_ℂ‖ ≤
      (ymMomContTransAmpHi : ℝ) := by
  have harith := ymMomContTrans_interval_arithmetic
  have hduh := model_duhamel_transition_amplitude_bound
    (M := ymMomContModel 3 1 su2Fabc) (T := T) (hext := hext)
    (ψi := ψi) (ψf := ψf) hψf ht
    hwi_dom hwi_deriv hri_eq hri_cont
    hwf_dom hwf_deriv hrf_eq hrf_cont
  have hsum : (ymMomContTransInitLeakHi : ℝ) +
      (ymMomContTransCoherentHi : ℝ) + (ymMomContTransFinalResHi : ℝ) ≤
      (ymMomContTransAmpHi : ℝ) := by
    linarith [harith.2.2.2.2.2.2.2.2]
  have hstep : ‖ψi - wi 0‖ * ‖ψf‖ +
      ‖∫ s in (0 : ℝ)..t, ⟪conjL2 12 (wf (t - s)), ri s⟫_ℂ‖ +
      ∫ s in (0 : ℝ)..t,
        (‖ψf - wf 0‖ + ∫ u in (0 : ℝ)..(t - s), ‖rf u‖) * ‖ri s‖ ≤
      (ymMomContTransInitLeakHi : ℝ) +
        (ymMomContTransCoherentHi : ℝ) + (ymMomContTransFinalResHi : ℝ) := by
    linarith [hinit, hcoh, hfinal]
  exact hduh.trans (hstep.trans hsum)

end

end BookProof.YangMillsMomContTransitionCert
