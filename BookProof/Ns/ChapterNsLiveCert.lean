import BookProof.Sirk.ChapterSirkCertificateReader
import BookProof.Sirk.ChapterUnifiedSirkPerturbation

/-!
# Live Shift-Invert dyadic certificate for Lagrangian Navier–Stokes (`NS-S1`)

This module consumes the live exact dyadic line emitted by
`fock_sirk::ns_certificate::ns_dynamic_certificate` for the canonical
one-parcel Lagrangian Navier–Stokes penalty cell

* viscosity `ν = 0.5`, force `f = (0.25, -0.125, 0.125)`, penalty `κ = 4`,
* inner occupation cutoff `n_max = 2`, time `t = 0.015625`,
* real `JointKrylovMethod::ShiftInvert` basis (rank `5`, 90 basis rows).

Every scalar field in the compact line is an exact decimal expansion of a
dyadic rational.  The kernel parses the line with the exact `Decimal` reader
of `BookProof.SirkCertificateReader`, proves the arithmetic seam
(`0 < margin < 1`, `0 ≤ orthogonality_defect`, `0 ≤ duhamel_bound`, and
`0 < prob_lo ≤ prob_hi ≤ 2`), and feeds the live Duhamel ceiling into the
shared four-layer Shift-Invert telescope `unified_sirk_four_layer_telescope`.

## Honest boundary

The arithmetic core and the telescope corollary are kernel-checked.  The
analytic enclosures identifying the finite one-parcel/penalty cell with the
infinite continuum operator — and the classical Navier–Stokes PDE regularity
question — remain named hypotheses or open boundaries, exactly as in
`ChapterUnifiedSirkPerturbation`.  No `Float` is used and no physical mass-gap
or continuum regularity claim is made.
-/

namespace BookProof.NsLiveCert

open BookProof.SirkCertificateReader
open BookProof.UnifiedSirkPerturbation
open BookProof.NsCompressibleLagrangian
open BookProof.HermiteProductCore

noncomputable section

/-! ## 1. The live wire line and its exact parse -/

/-- The compact JSON line emitted deterministically by
`fock_sirk::ns_certificate::ns_dynamic_certificate` for the
`ν = 0.5, κ = 4, n_max = 2, t = 0.015625` Lagrangian one-parcel penalty cell. -/
def nsLiveNdjson : String :=
  "{\"kind\":\"ns_shift_invert_dyadic_cell\",\"schema\":\"ns-shift-invert-dyadic-cell/v1\"," ++
  "\"nu\":0.5,\"kappa\":4,\"n_max\":2,\"time\":0.015625," ++
  "\"rows\":90,\"rank\":5," ++
  "\"neumann_shift_margin\":0.00000095367431640625," ++
  "\"orthogonality_defect\":0.00000095367431640625," ++
  "\"duhamel_bound\":0.11287689208984375000," ++
  "\"prob_lo\":0.70897388458251953125," ++
  "\"prob_hi\":1.14011096954345703125}\n"

/-- The exact decimal route record read from the live line. -/
structure NsLiveRecord where
  /-- Viscosity `ν`. -/
  nu : Decimal
  /-- Weak-compressibility penalty `κ`. -/
  kappa : Decimal
  /-- Inner occupation cutoff. -/
  n_max : ℕ
  /-- Evolution time `t`. -/
  time : Decimal
  /-- Number of matrix rows in the exported `(V, HV)` blocks. -/
  rows : ℕ
  /-- Krylov rank of the Shift-Invert basis. -/
  rank : ℕ
  /-- Neumann shift margin. -/
  margin : Decimal
  /-- Upper-rounded orthogonality defect. -/
  orth : Decimal
  /-- Live Duhamel amplitude ceiling. -/
  duh : Decimal
  /-- Lower return-probability endpoint. -/
  probLo : Decimal
  /-- Upper return-probability endpoint. -/
  probHi : Decimal
deriving DecidableEq, Repr

/-- Parse a nonnegative integer field. -/
def parseNatFieldRaw (line : List Char) (key : String) : Option ℕ :=
  (fieldChars line key.toList).bind parseNatDigits

/-- Parse a signed decimal field. -/
def parseDecFieldRaw (line : List Char) (key : String) : Option Decimal :=
  (fieldChars line key.toList).bind parseDec

/-- The exact reader for the NS Shift-Invert live record. -/
def parseNsLive (s : String) : Option NsLiveRecord := do
  let line := s.toList
  let nu ← parseDecFieldRaw line "nu"
  let kappa ← parseDecFieldRaw line "kappa"
  let n_max ← parseNatFieldRaw line "n_max"
  let time ← parseDecFieldRaw line "time"
  let rows ← parseNatFieldRaw line "rows"
  let rank ← parseNatFieldRaw line "rank"
  let margin ← parseDecFieldRaw line "neumann_shift_margin"
  let orth ← parseDecFieldRaw line "orthogonality_defect"
  let duh ← parseDecFieldRaw line "duhamel_bound"
  let probLo ← parseDecFieldRaw line "prob_lo"
  let probHi ← parseDecFieldRaw line "prob_hi"
  some ⟨nu, kappa, n_max, time, rows, rank, margin, orth, duh, probLo, probHi⟩

/-- The exact record carried by the live line. -/
def nsLiveRecord : NsLiveRecord :=
  ⟨⟨5, 1⟩, ⟨4, 0⟩, 2, ⟨15625, 6⟩, 90, 5,
    ⟨95367431640625, 20⟩, ⟨95367431640625, 20⟩,
    ⟨11287689208984375000, 20⟩,
    ⟨70897388458251953125, 20⟩,
    ⟨114011096954345703125, 20⟩⟩

set_option maxRecDepth 200000 in
-- reason: reducing the fixed wire line through the exact decimal reader is deep
/-- The reader parses the live line to the expected exact record. -/
theorem nsLive_parse : parseNsLive nsLiveNdjson = some nsLiveRecord := by rfl

set_option maxRecDepth 200000 in
-- reason: reducing the fixed wire line through the field reader is deep
/-- The recorded Krylov rank is `5`. -/
theorem nsLive_rank : parseNatFieldRaw nsLiveNdjson.toList "rank" = some 5 := by rfl

set_option maxRecDepth 200000 in
-- reason: reducing the fixed wire line through the field reader is deep
/-- The recorded `(V, HV)` block has `90` rows. -/
theorem nsLive_rows : parseNatFieldRaw nsLiveNdjson.toList "rows" = some 90 := by rfl

/-! ## 2. Exact arithmetic seam -/

/-- The live record passes the exact arithmetic seam: `ν = 1/2`, `κ = 4`,
`t = 1/64`, `0 < margin < 1`, `orth ≥ 0`, `duh ≥ 0`, and
`0 < prob_lo ≤ prob_hi ≤ 2`. -/
theorem nsLive_arithmetic :
    nsLiveRecord.nu.toQ = (1 : ℚ) / 2 ∧
      nsLiveRecord.kappa.toQ = 4 ∧
      nsLiveRecord.time.toQ = (1 : ℚ) / 64 ∧
      0 < nsLiveRecord.margin.toQ ∧ nsLiveRecord.margin.toQ < 1 ∧
      0 ≤ nsLiveRecord.orth.toQ ∧
      0 ≤ nsLiveRecord.duh.toQ ∧
      0 < nsLiveRecord.probLo.toQ ∧
      nsLiveRecord.probLo.toQ ≤ nsLiveRecord.probHi.toQ ∧
      nsLiveRecord.probHi.toQ ≤ 2 := by
  norm_num [nsLiveRecord, Decimal.toQ]

/-- The live Duhamel ceiling is nonnegative as a real number. -/
theorem nsLive_duh_nonneg : (0 : ℝ) ≤ (nsLiveRecord.duh.toQ : ℝ) := by
  rcases nsLive_arithmetic with ⟨_, _, _, _, _, _, hduh, _, _, _⟩
  exact_mod_cast hduh

/-- The live Neumann margin lies strictly between `0` and `1`. -/
theorem nsLive_margin_bounds :
    (0 : ℝ) < (nsLiveRecord.margin.toQ : ℝ) ∧
      (nsLiveRecord.margin.toQ : ℝ) < 1 := by
  rcases nsLive_arithmetic with ⟨_, _, _, hm, hm1, _, _, _, _, _⟩
  exact ⟨by exact_mod_cast hm, by exact_mod_cast hm1⟩

/-! ## 3. The four-layer Shift-Invert telescope with the live ceiling -/

/-- **Live NS four-layer Shift-Invert telescope.**  For any exact vector `exact`
and the four approximation layers `trunc`, `resolvent`, `krylov`, `pade`, the
last layer error bounded by the live stored Duhamel ceiling gives the total
error bound `ε₁ + ε₂ + ε₃ + duhamel_bound`. -/
theorem ns_live_four_layer_telescope {E : Type*} [NormedAddCommGroup E]
    (exact trunc resolvent krylov pade : E) {ε₁ ε₂ ε₃ : ℝ}
    (h1 : ‖exact - trunc‖ ≤ ε₁)
    (h2 : ‖trunc - resolvent‖ ≤ ε₂)
    (h3 : ‖resolvent - krylov‖ ≤ ε₃)
    (h4 : ‖krylov - pade‖ ≤ (nsLiveRecord.duh.toQ : ℝ)) :
    ‖exact - pade‖ ≤ ε₁ + ε₂ + ε₃ + (nsLiveRecord.duh.toQ : ℝ) :=
  unified_sirk_four_layer_telescope exact trunc resolvent krylov pade h1 h2 h3 h4

/-- The same live ceiling in the compressible Lagrangian NS acoustic fiber
instantiation of the shared telescope.  As in the generic telescope, the four
layer enclosures remain named hypotheses; the live datum supplies the fourth
ceiling. -/
theorem ns_live_acoustic_telescope (c t : ℝ) (ψ trunc resolvent krylov pade : L2d 4)
    {ε₁ ε₂ ε₃ : ℝ}
    (h1 : ‖(nsAcousticInnerFriedrichsUSA c).stoneU t ψ - trunc‖ ≤ ε₁)
    (h2 : ‖trunc - resolvent‖ ≤ ε₂)
    (h3 : ‖resolvent - krylov‖ ≤ ε₃)
    (h4 : ‖krylov - pade‖ ≤ (nsLiveRecord.duh.toQ : ℝ)) :
    ‖(nsAcousticInnerFriedrichsUSA c).stoneU t ψ - pade‖ ≤
      ε₁ + ε₂ + ε₃ + (nsLiveRecord.duh.toQ : ℝ) :=
  ns_unified_sirk_telescope c t ψ trunc resolvent krylov pade h1 h2 h3 h4

end

end BookProof.NsLiveCert
