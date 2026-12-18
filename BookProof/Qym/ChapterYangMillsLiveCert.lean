import BookProof.Qym.ChapterYangMillsCertificateSeam

/-!
# The live exact Yang–Mills matrix-bound certificate seam

`BookProof/Qym/ChapterYangMillsCertificateSeam.lean` consumes four exact decimal bounds from a
record whose only transcribed datum was the historical `1.932` value; the other three numbers
illustrated the wire format.  This chapter replaces that example by a **live** cell exported
from `unfer`'s `fock_sirk::qym_certificate`:

* the cell is the exact non-abelian (`g = 0.5`) Weyl-gauge operator
  `H = ½p₀² + ½p₁² + ½B²`, with `B = (A₀ − A₁) + (g/2)A₀A₁`, on the two-mode
  inner occupation basis `n₀ + n₁ ≤ 2` (6 states), split at `m = 3`;
* `rows = 6`, `cols = 6`, `m = 3` are emitted in the same line;
* `mu`, `eps`, `dmin`, `rmax` are computed from that actual matrix (`mu` is the Gershgorin
  lower bound of the truncated top block, `eps` the maximal block row/column sum, `dmin`
  the minimum tail diagonal, `rmax` the maximal tail off-diagonal row sum), converted
  bit-exactly to dyadics and rounded outward to a `2⁻²⁰` grid before exact decimal printing;
* the exported JSON line is transcribed verbatim into `liveCellNdjson`; the kernel checks the
  parse, the dimensions and `0 ≤ eps < mu ≤ dmin − rmax` with rational arithmetic, and feeds
  the checked record to `ym_fock_gap_of_matrix_certificate`.

Every analytic enclosure (that the recorded numbers bound the infinite `ymHamiltonian`
matrix elements and that the truncation has the recorded level gap) stays a **named
hypothesis** of the theorems below, exactly as in the seam.  The historical `1.932`
lattice-era value is not used: `exampleNdjson` in the seam is marked non-live there.  No
`f64` value is trusted and no physical mass gap or continuum statement is claimed.

The nanoda export of the instantiated theorem is not attempted here: the theorem depends on
the Mathlib-dependent `ymHamiltonian` and `L2d 99`.  The pure arithmetic core below is
kernel-checked (`rfl`/`norm_num`); the exact remaining gap is the external export of the
Mathlib closure, recorded in `PLAN_LEAN_SPECIALIST_QYM_FLOW.md` (`Y1`).
-/

namespace BookProof.YangMillsLiveCert

open BookProof.SirkCertificateReader
open BookProof.SchurGershgorin
open BookProof.YangMillsCertificateSeam
open BookProof.YangMillsHermite BookProof.HermiteProductCore
open BookProof.FarisLavine BookProof.HermiteGalerkin
open BookProof.FockSecondQuantization BookProof.FockOneParticleGap
open BookProof.YangMillsFriedrichs BookProof.YangMillsFockGapChain

noncomputable section

/-! ## 1. The live wire line and its exact parse -/

/-- The compact JSON line emitted deterministically by the `qcd_mass_gap_certified`-style
cell `fock_sirk::qym_certificate::emit_qym_matrix_bound_json` for
`g = 0.5`, `n_max = 2`, `split = 3`.  All four bounds are exact decimal expansions of the
outward-rounded dyadics; `m = 3` and the matrix dimensions `rows = cols = 6` are carried in
the same line. -/
def liveCellNdjson : String :=
  "{\"kind\":\"qym_matrix_bound_cell\",\"schema\":\"qym-matrix-bound-cell/v1\"," ++
  "\"g_bits\":4602678819172646912,\"n_max\":2,\"rows\":6,\"cols\":6,\"m\":3," ++
  "\"mu\":0.90837478637695312500,\"eps\":0.89016628265380859375," ++
  "\"dmin\":2.02343654632568359375,\"rmax\":0.97227287292480468750}\n"

/-- The exact decimal record parsed from [`liveCellNdjson`]. -/
def liveCellRecord : MatrixBoundRecord :=
  ⟨3, ⟨90837478637695312500, 20⟩, ⟨89016628265380859375, 20⟩,
    ⟨202343654632568359375, 20⟩, ⟨97227287292480468750, 20⟩⟩

set_option maxRecDepth 200000 in
-- reason: reducing the fixed wire line through the exact decimal reader is deep
/-- The reader parses the live line to the expected exact record. -/
theorem liveCell_parse : parseMatrixBounds liveCellNdjson = some liveCellRecord := by rfl

/-- A natural-number field of a wire line, read exactly as digits. -/
def parseNatField (line key : String) : Option ℕ :=
  (fieldChars line.toList key.toList).bind parseNatDigits

set_option maxRecDepth 200000 in
-- reason: reducing the fixed wire line through the field reader is deep
/-- The recorded matrix has 6 rows. -/
theorem liveCell_rows : parseNatField liveCellNdjson "rows" = some 6 := by rfl

set_option maxRecDepth 200000 in
-- reason: reducing the fixed wire line through the field reader is deep
/-- The recorded matrix has 6 columns. -/
theorem liveCell_cols : parseNatField liveCellNdjson "cols" = some 6 := by rfl

set_option maxRecDepth 200000 in
-- reason: reducing the fixed wire line through the field reader is deep
/-- The recorded truncation order is `m = 3`. -/
theorem liveCell_m : parseNatField liveCellNdjson "m" = some 3 := by rfl

/-- The live record passes the arithmetic seam
`0 ≤ 0.890166… < 0.908374… ≤ 2.023436… − 0.972272…`. -/
theorem liveCell_checkBounds : liveCellRecord.checkBounds = true := by
  rw [MatrixBoundRecord.checkBounds]
  norm_num [MatrixBoundRecord.epsQ, MatrixBoundRecord.muQ, MatrixBoundRecord.dminQ,
    MatrixBoundRecord.rmaxQ, liveCellRecord, Decimal.toQ]

/-- The live gap constant `μ − ε` is `0.018208503… > 0`. -/
theorem liveCell_lower_pos : 0 < liveCellRecord.lowerQ := by
  norm_num [MatrixBoundRecord.lowerQ, MatrixBoundRecord.muQ, MatrixBoundRecord.epsQ,
    liveCellRecord, Decimal.toQ]

/-- The live lower bound as an exact rational: `(muQ - epsQ)` on the common `10^20`
denominator. -/
theorem liveCell_lower : liveCellRecord.lowerQ =
    (1820850372314453125 : ℚ) / (10 : ℚ) ^ 20 := by
  norm_num [MatrixBoundRecord.lowerQ, MatrixBoundRecord.muQ, MatrixBoundRecord.epsQ,
    liveCellRecord, Decimal.toQ]

/-! ## 2. The live seam theorems -/

variable (e : ℕ ≃ (Fin 99 →₀ ℕ)) (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ)

/-- **The live quantitative seam.**  From the emitted line alone — parsed exactly, with no
floating-point value trusted — and the analytic enclosures the seam still names as
hypotheses, the nested-Fock Hamiltonian annihilates the vacuum and has energy at least
`liveCellRecord.lowerQ` on every vacuum-orthogonal state. -/
theorem live_ym_fock_gap
    (htrunc : ∀ x : finiteModeDomain (coreBasis e),
      (x : L2d 99) ∈ galerkinSpan (coreBasis e) liveCellRecord.m →
      ((liveCellRecord.muQ : ℚ) : ℝ) * ‖(x : L2d 99)‖ ^ 2
        ≤ quadForm (ymHamiltonian (coreRepBasis e) fabc) x)
    (hdiag : ∀ i, liveCellRecord.m ≤ i →
      ((liveCellRecord.dminQ : ℚ) : ℝ)
        ≤ (entry (coreBasis e) (ymHamiltonian (coreRepBasis e) fabc) i i).re)
    (hrow : ∀ i, liveCellRecord.m ≤ i → ∀ S : Finset ℕ,
      (∀ j ∈ S, liveCellRecord.m ≤ j) → i ∉ S →
      ∑ j ∈ S, ‖entry (coreBasis e) (ymHamiltonian (coreRepBasis e) fabc) i j‖
        ≤ ((liveCellRecord.rmaxQ : ℚ) : ℝ))
    (hblockrow : ∀ i, i < liveCellRecord.m → ∀ S : Finset ℕ,
      (∀ j ∈ S, liveCellRecord.m ≤ j) →
      ∑ j ∈ S, ‖entry (coreBasis e) (ymHamiltonian (coreRepBasis e) fabc) i j‖
        ≤ ((liveCellRecord.epsQ : ℚ) : ℝ))
    (hblockcol : ∀ j, liveCellRecord.m ≤ j → ∀ S : Finset ℕ,
      (∀ i ∈ S, i < liveCellRecord.m) →
      ∑ i ∈ S, ‖entry (coreBasis e) (ymHamiltonian (coreRepBasis e) fabc) i j‖
        ≤ ((liveCellRecord.epsQ : ℚ) : ℝ)) :
    dGamma (ymFockCol e fabc) vac = 0 ∧
      ∀ u : FockAlg, u 0 = 0 →
        ((liveCellRecord.lowerQ : ℚ) : ℝ) * ‖toLp u‖ ^ 2
          ≤ (inner ℂ (toLp u) (toLp (dGamma (ymFockCol e fabc) u)) : ℂ).re :=
  ym_fock_gap_of_matrix_certificate e fabc liveCellRecord liveCell_checkBounds
    htrunc hdiag hrow hblockrow hblockcol

/-- **The live seam in mass-gap form.**  Under the same named enclosures the nested-Fock
Hamiltonian has a positive self-adjoint (Friedrichs) extension, annihilates the vacuum, and
is strictly positive on every non-zero vacuum-orthogonal state.  The live lower bound
`liveCellRecord.lowerQ > 0` is checked from the exact decimals, not from `1.932`. -/
theorem live_ym_fock_mass_gap
    (htrunc : ∀ x : finiteModeDomain (coreBasis e),
      (x : L2d 99) ∈ galerkinSpan (coreBasis e) liveCellRecord.m →
      ((liveCellRecord.muQ : ℚ) : ℝ) * ‖(x : L2d 99)‖ ^ 2
        ≤ quadForm (ymHamiltonian (coreRepBasis e) fabc) x)
    (hdiag : ∀ i, liveCellRecord.m ≤ i →
      ((liveCellRecord.dminQ : ℚ) : ℝ)
        ≤ (entry (coreBasis e) (ymHamiltonian (coreRepBasis e) fabc) i i).re)
    (hrow : ∀ i, liveCellRecord.m ≤ i → ∀ S : Finset ℕ,
      (∀ j ∈ S, liveCellRecord.m ≤ j) → i ∉ S →
      ∑ j ∈ S, ‖entry (coreBasis e) (ymHamiltonian (coreRepBasis e) fabc) i j‖
        ≤ ((liveCellRecord.rmaxQ : ℚ) : ℝ))
    (hblockrow : ∀ i, i < liveCellRecord.m → ∀ S : Finset ℕ,
      (∀ j ∈ S, liveCellRecord.m ≤ j) →
      ∑ j ∈ S, ‖entry (coreBasis e) (ymHamiltonian (coreRepBasis e) fabc) i j‖
        ≤ ((liveCellRecord.epsQ : ℚ) : ℝ))
    (hblockcol : ∀ j, liveCellRecord.m ≤ j → ∀ S : Finset ℕ,
      (∀ i ∈ S, i < liveCellRecord.m) →
      ∑ i ∈ S, ‖entry (coreBasis e) (ymHamiltonian (coreRepBasis e) fabc) i j‖
        ≤ ((liveCellRecord.epsQ : ℚ) : ℝ)) :
    (∃ (Dom : Submodule ℂ Fock) (A : Dom →ₗ[ℂ] Fock),
        IsPositiveSelfAdjointExtension (dGammaOp (ymFockCol e fabc)) A) ∧
      dGamma (ymFockCol e fabc) vac = 0 ∧
      ∀ u : FockAlg, u 0 = 0 → u ≠ 0 →
        0 < (inner ℂ (toLp u) (toLp (dGamma (ymFockCol e fabc) u)) : ℂ).re :=
  ym_fock_mass_gap_of_matrix_certificate e fabc liveCellRecord liveCell_checkBounds
    htrunc hdiag hrow hblockrow hblockcol

end

end BookProof.YangMillsLiveCert
