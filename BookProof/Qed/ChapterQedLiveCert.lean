import BookProof.Qed.ChapterQedAbelianConsolidation
import BookProof.Sirk.ChapterSirkCertificateReader
import BookProof.Qym.ChapterYangMillsCertificateSeam

/-!
# The live exact free-photon QED energy-interval certificate

This chapter records task `D3` of `PLAN_LEAN_SPECIALIST_QED_FLOW.md`: a
deterministic Rust exporter for a concrete free-QED quadratic observable, using
exact dyadic arithmetic and the existing `SirkCertificateReader` exact-decimal
format.  No floating-point value is trusted or consumed.

The exported record is the free-photon energy interval for the first three
momenta `p_k = (k + 1) / 2`: the massless dispersion `ω_k = |p_k|` takes the
exact dyadic values `1/2, 1, 3/2`, with interval `[1/2, 3/2]`.  The Lean reader
parses the emitted line exactly, proves the record predicates
`low = ω₀ < ω₁ < ω₂ = high`, and connects the values to the QED theorem
`diagOnePart_quadForm_basis`: on the product Hermite mode `k`, the one-particle
free-photon diagonal quadratic form equals `ω_k`.

The record is a finite free-photon energy interval.  It is **not** a physical
photon mass-gap claim: `ChapterQedFockGapChain` proves the infrared no-gap
obstruction.  The nanoda export of the instantiated theorem is not attempted
here because its Mathlib closure contains the Hilbert-space and Hermite-basis
machinery; the pure arithmetic core is kernel-checked, and the exact remaining
gap is the external export of that Mathlib closure.

Everything is `sorry`-free and `axiom`-free.
-/

namespace BookProof.QedLiveCert

open BookProof.SirkCertificateReader
open BookProof.QedFockGapChain BookProof.FarisLavine
open BookProof.FockDiagonalGapChain BookProof.HermiteCore
open BookProof.HermiteGalerkin
open MeasureTheory

noncomputable section

/-! ## 1. The live wire line and its exact parse -/

/-- The compact JSON line emitted deterministically by
`fock_sirk::qed_certificate::emit_qed_photon_energy_json`.  All arithmetic
fields are exact decimal expansions of dyadics. -/
def qedPhotonNdjson : String :=
  "{\"kind\":\"qed_photon_energy_interval\",\"schema\":\"qed-photon-energy/v1\"," ++
  "\"modes\":3,\"omega0\":0.5,\"omega1\":1.0,\"omega2\":1.5," ++
  "\"low\":0.5,\"high\":1.5}\n"

/-- The exact decimal record parsed from [`qedPhotonNdjson`]. -/
structure PhotonEnergyRecord where
  /-- Number of modes in the interval record. -/
  modes : ℕ
  /-- First mode energy `ω₀`. -/
  omega0 : Decimal
  /-- Second mode energy `ω₁`. -/
  omega1 : Decimal
  /-- Third mode energy `ω₂`. -/
  omega2 : Decimal
  /-- Lower endpoint of the energy interval. -/
  low : Decimal
  /-- Upper endpoint of the energy interval. -/
  high : Decimal
deriving DecidableEq, Repr

/-- Parse a nonnegative integer field. -/
def parseNatFieldRaw (line : List Char) (key : String) : Option ℕ :=
  (fieldChars line key.toList).bind parseNatDigits

/-- Parse a signed decimal field. -/
def parseDecFieldRaw (line : List Char) (key : String) : Option Decimal :=
  (fieldChars line key.toList).bind parseDec

/-- The exact reader for the free-photon energy interval. -/
def parsePhotonEnergy (s : String) : Option PhotonEnergyRecord := do
  let line := s.toList
  let modes ← parseNatFieldRaw line "modes"
  let omega0 ← parseDecFieldRaw line "omega0"
  let omega1 ← parseDecFieldRaw line "omega1"
  let omega2 ← parseDecFieldRaw line "omega2"
  let low ← parseDecFieldRaw line "low"
  let high ← parseDecFieldRaw line "high"
  some ⟨modes, omega0, omega1, omega2, low, high⟩

/-- The exact record carried by the live line. -/
def qedPhotonRecord : PhotonEnergyRecord :=
  ⟨3, ⟨5, 1⟩, ⟨10, 1⟩, ⟨15, 1⟩, ⟨5, 1⟩, ⟨15, 1⟩⟩

set_option maxRecDepth 200000 in
-- reason: reducing the fixed wire line through the exact decimal reader is deep
/-- The reader parses the live line to the expected exact record. -/
theorem qedPhoton_parse : parsePhotonEnergy qedPhotonNdjson = some qedPhotonRecord := by rfl

set_option maxRecDepth 200000 in
-- reason: reducing the fixed wire line through the field reader is deep
/-- The recorded interval has 3 modes. -/
theorem qedPhoton_modes : parseNatFieldRaw qedPhotonNdjson.toList "modes" = some 3 := by rfl

/-- Exact first mode energy `ω₀ = 1/2`. -/
theorem qedPhoton_omega0 : qedPhotonRecord.omega0.toQ = (1 : ℚ) / 2 := by
  norm_num [qedPhotonRecord, Decimal.toQ]

/-- Exact second mode energy `ω₁ = 1`. -/
theorem qedPhoton_omega1 : qedPhotonRecord.omega1.toQ = 1 := by
  norm_num [qedPhotonRecord, Decimal.toQ]

/-- Exact third mode energy `ω₂ = 3/2`. -/
theorem qedPhoton_omega2 : qedPhotonRecord.omega2.toQ = (3 : ℚ) / 2 := by
  norm_num [qedPhotonRecord, Decimal.toQ]

/-- The interval endpoints are exact and strictly ordered:
`0 < low = ω₀ < ω₁ < ω₂ = high`. -/
theorem qedPhoton_interval :
    0 < qedPhotonRecord.low.toQ ∧
      qedPhotonRecord.low.toQ = qedPhotonRecord.omega0.toQ ∧
      qedPhotonRecord.omega0.toQ < qedPhotonRecord.omega1.toQ ∧
      qedPhotonRecord.omega1.toQ < qedPhotonRecord.omega2.toQ ∧
      qedPhotonRecord.omega2.toQ = qedPhotonRecord.high.toQ := by
  norm_num [qedPhotonRecord, Decimal.toQ]

/-! ## 2. Connection to the QED diagonal free-photon theorem -/

/-- The concrete momentum assignment with `p_k = (k + 1) / 2`. -/
def qedPhotonMomentum (k : ℕ) : ℝ := ((k + 1 : ℕ) : ℝ) / 2

/-- **The checked record agrees with the QED theorem.**  For the product
Hermite mode `k`, the one-particle free-photon diagonal quadratic form is
exactly `photonDispersion qedPhotonMomentum k = |p_k| = (k + 1) / 2`; at
`k = 0, 1, 2` these are the three recorded exact energies. -/
theorem qed_live_photon_mode_energy (k : ℕ) :
    quadForm ((finiteModeDomain hermiteBasis).subtype.comp
        (diagOnePart hermiteBasis (photonDispersion qedPhotonMomentum)))
        (modeBasis hermiteBasis k)
      = photonDispersion qedPhotonMomentum k :=
  diagOnePart_quadForm_basis hermiteBasis (photonDispersion qedPhotonMomentum) k

/-- The three recorded energies are the exact `k = 0, 1, 2` values of the QED
free-photon one-particle quadratic form for `qedPhotonMomentum`. -/
theorem qed_live_photon_three_modes :
    photonDispersion qedPhotonMomentum 0 = (qedPhotonRecord.omega0.toQ : ℝ) ∧
      photonDispersion qedPhotonMomentum 1 = (qedPhotonRecord.omega1.toQ : ℝ) ∧
      photonDispersion qedPhotonMomentum 2 = (qedPhotonRecord.omega2.toQ : ℝ) := by
  norm_num [photonDispersion, qedPhotonMomentum, qedPhotonRecord, Decimal.toQ]

/-- The recorded interval is not a physical mass-gap claim: for an
infrared-accumulating momentum assignment the photon one-particle form gap
fails for every `m > 0`. -/
theorem qed_live_record_not_a_gap_claim {p : ℕ → ℝ}
    (hIR : ∀ ε : ℝ, 0 < ε → ∃ k, |p k| < ε) {m : ℝ} (hm : 0 < m) :
    ∃ x : finiteModeDomain hermiteBasis, (x : Lp ℂ 2 (volume : Measure ℝ)) ≠ 0 ∧
      quadForm ((finiteModeDomain hermiteBasis).subtype.comp
          (diagOnePart hermiteBasis (photonDispersion p))) x
        < m * ‖(x : Lp ℂ 2 (volume : Measure ℝ))‖ ^ 2 :=
  photon_no_one_particle_gap hIR hm

end

end BookProof.QedLiveCert
