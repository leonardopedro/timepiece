import BookProof.Phi4.ChapterScalarInInFrgObservables
import BookProof.Phi4.ChapterScalarLiveCert

/-!
# Live Rust → Lean in-in expectation-shift certificate (`IF5`)

The deterministic Rust exporter in
`fock_sirk/tests/phi4_inin_frg.rs`
(`live_inin_expectation_shift_is_deterministic_and_transcribable`) writes
`../target/phi4_inin_frg_live.json`.  It solves the real-time CS-regulated
continuous-momentum scalar Hamiltonian by Shift-Invert SIRK at `κ = 1` and
`κ = 0` on the displaced cyclic initial state `He_0 + (2/5) He_1` in the field
coordinate, and records the one-point expectations and their shift
`Δφ_c(t) = ⟨ψ_1(t)|φ|ψ_1(t)⟩ − ⟨ψ_0(t)|φ|ψ_0(t)⟩` at `t = 0.05`.

The dyadic scalar fields below are transcribed verbatim from the JSON.  The
arithmetic decomposition `Δφ_c = φ_{κ=1} − φ_{κ=0}`, the CRT dynamic-range
conditions for `crtSystem_47` at scale `2 ^ 64`, and exact zero-error CRT
recovery are kernel-checked.  The final theorem transfers two one-point SIRK
state-error bounds to the shift between two regulated flows, using the bounded
observable estimate of `ChapterScalarInInFrgObservables`.  The field operator
itself is unbounded; the live dyadic values are a finite-window numerical
transcription and the transfer theorem is stated for bounded inner observables.

Everything is `sorry`-free and `axiom`-free.
-/

namespace BookProof.Phi4

open MvPolynomial Matrix
open BookProof.YangMillsHermite
open BookProof.HermiteProductCore BookProof.EsaClosure BookProof.FarisLavine
open BookProof.YangMillsNonAbelianEsa BookProof.ChapterSpectralMultiplication
open BookProof.ChapterStoneResolvent BookProof.StoneBridge
open BookProof.SecondQuantizationFriedrichs BookProof.FriedrichsExtension
  YangMillsFriedrichs FriedrichsCanonical
open TensorCore TensorPerm SecondQuantizationCore FockStatistics ReducedEsa
open BookProof.SirkCrtPrecision BookProof.SirkFinitePrecision
open scoped InnerProductSpace

noncomputable section

/-! ## Transcribed dyadic constants -/

/-- Real part of the `κ = 1` one-point expectation at `t = 0.05`. -/
def phi4InInKappa1Re : ℚ := (92027021860611 : ℚ) / (2 : ℚ) ^ 47
/-- Imaginary part of the `κ = 1` one-point expectation at `t = 0.05`. -/
def phi4InInKappa1Im : ℚ := (95 : ℚ) / (2 : ℚ) ^ 64
/-- Real part of the `κ = 0` one-point expectation at `t = 0.05`. -/
def phi4InInKappa0Re : ℚ := (5955261758775743 : ℚ) / (2 : ℚ) ^ 53
/-- Imaginary part of the `κ = 0` one-point expectation at `t = 0.05`. -/
def phi4InInKappa0Im : ℚ := (-1 : ℚ) / (2 : ℚ) ^ 61
/-- Real part of the regulator shift `Δφ_c(0.05)`. -/
def phi4InInShiftRe : ℚ := (-65532359696639 : ℚ) / (2 : ℚ) ^ 53
/-- Imaginary part of the regulator shift `Δφ_c(0.05)`. -/
def phi4InInShiftIm : ℚ := (103 : ℚ) / (2 : ℚ) ^ 64

/-- The transcribed shift is the difference of the two transcribed expectations. -/
theorem phi4InInShift_decomposition :
    phi4InInShiftRe = phi4InInKappa1Re - phi4InInKappa0Re ∧
      phi4InInShiftIm = phi4InInKappa1Im - phi4InInKappa0Im := by
  constructor <;>
    norm_num [phi4InInShiftRe, phi4InInKappa1Re, phi4InInKappa0Re,
      phi4InInShiftIm, phi4InInKappa1Im, phi4InInKappa0Im]

/-- The real shift is nonzero. -/
theorem phi4InInShiftRe_ne_zero : phi4InInShiftRe ≠ 0 := by
  norm_num [phi4InInShiftRe]

/-- CRT dynamic-range conditions for the transcribed shift at scale `2 ^ 64`. -/
theorem phi4InInShift_crt_range :
    2 * ((2 ^ 64 : ℕ) : ℝ) * |(phi4InInShiftRe : ℝ)| + 1 <
        (crtSystem_47.modulus : ℝ) ∧
      2 * ((2 ^ 64 : ℕ) : ℝ) * |(phi4InInShiftIm : ℝ)| + 1 <
        (crtSystem_47.modulus : ℝ) := by
  rw [crtSystem_47_modulus]
  constructor <;> norm_num [phi4InInShiftRe, phi4InInShiftIm]

/-- The transcribed dyadic denominators divide `2 ^ 64`. -/
theorem phi4InInShift_den_dvd :
    phi4InInShiftRe.den ∣ 2 ^ 64 ∧ phi4InInShiftIm.den ∣ 2 ^ 64 := by
  constructor <;> norm_num [phi4InInShiftRe, phi4InInShiftIm]

/-- **Exact zero-error CRT recovery of the transcribed shift** at scale `2 ^ 64`
in `crtSystem_47` (the first fourteen odd primes). -/
theorem phi4InInShift_crt_exact :
    crtQuantComplex crtSystem_47 (2 ^ 64)
        (((phi4InInShiftRe : ℝ) : ℂ) + ((phi4InInShiftIm : ℝ) : ℂ) * Complex.I) =
      ((phi4InInShiftRe : ℝ) : ℂ) + ((phi4InInShiftIm : ℝ) : ℂ) * Complex.I := by
  have hrange := phi4InInShift_crt_range
  have hdvd := phi4InInShift_den_dvd
  let z : ℂ := ((phi4InInShiftRe : ℝ) : ℂ) + ((phi4InInShiftIm : ℝ) : ℂ) * Complex.I
  have hz_re : z.re = (phi4InInShiftRe : ℝ) := by
    simp [z, Complex.add_re, Complex.mul_re, Complex.I_re, Complex.ofReal_im]
  have hz_im : z.im = (phi4InInShiftIm : ℝ) := by
    simp [z, Complex.add_im, Complex.mul_im, Complex.I_im, Complex.ofReal_re]
  have hqre : crtDecodeRat crtSystem_47 (2 ^ 64)
      (crtEncodeReal crtSystem_47 (2 ^ 64) (phi4InInShiftRe : ℝ)) =
      phi4InInShiftRe :=
    dyadic_crt_exact_recovery crtSystem_47 64 phi4InInShiftRe hdvd.1 hrange.1
  have hqim : crtDecodeRat crtSystem_47 (2 ^ 64)
      (crtEncodeReal crtSystem_47 (2 ^ 64) (phi4InInShiftIm : ℝ)) =
      phi4InInShiftIm :=
    dyadic_crt_exact_recovery crtSystem_47 64 phi4InInShiftIm hdvd.2 hrange.2
  apply Complex.ext
  · change (crtQuantComplex crtSystem_47 (2 ^ 64) z).re = z.re
    simp [crtQuantComplex, hz_re, Complex.add_re, Complex.mul_re,
      Complex.I_re, Complex.I_im]
    exact hqre
  · change (crtQuantComplex crtSystem_47 (2 ^ 64) z).im = z.im
    simp [crtQuantComplex, hz_im, Complex.add_im, Complex.mul_im,
      Complex.I_re, Complex.I_im]
    exact hqim

/-! ## One-point shift error transfer -/

/-- **Shift error from two one-point SIRK bounds.**  For the CS-regulated
model at `κ = 1` and `κ = 0`, if the approximate states `ψS1, ψS0` are within
`ε1, ε0` of the exact regulated inner flows and both have norm at most `‖ψ‖ ≤ r`,
then the shift errors add:
`2 ‖A‖ r (ε1 + ε0)` for a bounded inner observable `A`. -/
theorem momContRegCS_onePoint_shift_sirk_error_le (p : Parameters) (t : ℝ)
    (A : L2d 4 →L[ℂ] L2d 4) (ψ ψS1 ψS0 : L2d 4) {r ε1 ε0 : ℝ}
    (hr : ‖ψ‖ ≤ r)
    (h1 : ‖momContRegCSInnerFlow p 1 t ψ - ψS1‖ ≤ ε1)
    (h0 : ‖momContRegCSInnerFlow p 0 t ψ - ψS0‖ ≤ ε0)
    (hS1 : ‖ψS1‖ ≤ ‖ψ‖) (hS0 : ‖ψS0‖ ≤ ‖ψ‖) :
    ‖(momContRegCSOnePoint p 1 t A ψ - momContRegCSOnePoint p 0 t A ψ) -
        (momContRegCSOnePointApprox A ψS1 - momContRegCSOnePointApprox A ψS0)‖ ≤
      2 * ‖A‖ * r * (ε1 + ε0) := by
  have hE1 := momContRegCS_onePoint_sirk_error_le p 1 t A ψ ψS1 h1 hS1
  have hE0 := momContRegCS_onePoint_sirk_error_le p 0 t A ψ ψS0 h0 hS0
  have hε10 : 0 ≤ ε1 := le_trans (norm_nonneg _) h1
  have hε00 : 0 ≤ ε0 := le_trans (norm_nonneg _) h0
  have hr0 : 0 ≤ r := le_trans (norm_nonneg ψ) hr
  have hE1' : ‖momContRegCSOnePoint p 1 t A ψ -
      momContRegCSOnePointApprox A ψS1‖ ≤ 2 * ‖A‖ * r * ε1 := by
    have hcoef : 2 * ‖A‖ * ‖ψ‖ ≤ 2 * ‖A‖ * r := by
      exact mul_le_mul_of_nonneg_left hr (by positivity)
    exact hE1.trans (mul_le_mul_of_nonneg_right hcoef hε10)
  have hE0' : ‖momContRegCSOnePoint p 0 t A ψ -
      momContRegCSOnePointApprox A ψS0‖ ≤ 2 * ‖A‖ * r * ε0 := by
    have hcoef : 2 * ‖A‖ * ‖ψ‖ ≤ 2 * ‖A‖ * r := by
      exact mul_le_mul_of_nonneg_left hr (by positivity)
    exact hE0.trans (mul_le_mul_of_nonneg_right hcoef hε00)
  have hsplit :
      (momContRegCSOnePoint p 1 t A ψ - momContRegCSOnePoint p 0 t A ψ) -
        (momContRegCSOnePointApprox A ψS1 - momContRegCSOnePointApprox A ψS0) =
      (momContRegCSOnePoint p 1 t A ψ - momContRegCSOnePointApprox A ψS1) -
        (momContRegCSOnePoint p 0 t A ψ - momContRegCSOnePointApprox A ψS0) := by ring
  rw [hsplit]
  calc ‖(momContRegCSOnePoint p 1 t A ψ - momContRegCSOnePointApprox A ψS1) -
        (momContRegCSOnePoint p 0 t A ψ - momContRegCSOnePointApprox A ψS0)‖
      ≤ ‖momContRegCSOnePoint p 1 t A ψ - momContRegCSOnePointApprox A ψS1‖ +
          ‖momContRegCSOnePoint p 0 t A ψ - momContRegCSOnePointApprox A ψS0‖ :=
        norm_sub_le _ _
    _ ≤ 2 * ‖A‖ * r * ε1 + 2 * ‖A‖ * r * ε0 := add_le_add hE1' hE0'
    _ = 2 * ‖A‖ * r * (ε1 + ε0) := by ring

/-! ## Unbounded-observable (form-domain field) shift transfer -/

/-- **Field-insertion shift error on the Friedrichs form domain.**  For two
positive CS regulators `κ₁, κ₂ ≠ 0`, the field-insertion expectation difference
is continuous in the ambient `L²` error and the form-norm errors.  This is the
unbounded-observable analogue of `momContRegCS_onePoint_shift_sirk_error_le`.
The bound uses the form-domain estimate
`momContRegCS_field_expectation_error_le_formDomain`; it applies only at
positive regulators because its coefficient contains `√2 / |κ|`. -/
theorem momContRegCS_field_shift_formDomain_error_le
    (p : Parameters) (κ₁ κ₂ : ℝ) (hκ₁ : κ₁ ≠ 0) (hκ₂ : κ₂ ≠ 0)
    (x₁ y₁ : formDomain (momContRegCSPosSymOp p κ₁))
    (x₂ y₂ : formDomain (momContRegCSPosSymOp p κ₂))
    {ε₁ δ₁ R₁ ε₂ δ₂ R₂ : ℝ}
    (hε₁ : ‖x₁.1 - y₁.1‖ ≤ ε₁) (hε₁0 : 0 ≤ ε₁)
    (hδ₁ : ‖(csFormExtEquiv p κ₁).symm x₁ -
      (csFormExtEquiv p κ₁).symm y₁‖ ≤ δ₁)
    (hR₁ : ‖(csFormExtEquiv p κ₁).symm x₁‖ ≤ R₁)
    (hε₂ : ‖x₂.1 - y₂.1‖ ≤ ε₂) (hε₂0 : 0 ≤ ε₂)
    (hδ₂ : ‖(csFormExtEquiv p κ₂).symm x₂ -
      (csFormExtEquiv p κ₂).symm y₂‖ ≤ δ₂)
    (hR₂ : ‖(csFormExtEquiv p κ₂).symm x₂‖ ≤ R₂) :
    ‖((inner ℂ x₁.1 (csFieldFormDomain p κ₁ hκ₁ x₁) : ℂ) -
        (inner ℂ x₂.1 (csFieldFormDomain p κ₂ hκ₂ x₂) : ℂ)) -
      ((inner ℂ y₁.1 (csFieldFormDomain p κ₁ hκ₁ y₁) : ℂ) -
        (inner ℂ y₂.1 (csFieldFormDomain p κ₂ hκ₂ y₂) : ℂ))‖ ≤
      (Real.sqrt 2 / |κ₁|) * (ε₁ * R₁ + ‖y₁.1‖ * δ₁) +
        (Real.sqrt 2 / |κ₂|) * (ε₂ * R₂ + ‖y₂.1‖ * δ₂) := by
  have h1 := momContRegCS_field_expectation_error_le_formDomain
    p κ₁ hκ₁ x₁ y₁ hε₁ hε₁0 hδ₁ hR₁
  have h2 := momContRegCS_field_expectation_error_le_formDomain
    p κ₂ hκ₂ x₂ y₂ hε₂ hε₂0 hδ₂ hR₂
  have hsplit :
      ((inner ℂ x₁.1 (csFieldFormDomain p κ₁ hκ₁ x₁) : ℂ) -
          (inner ℂ x₂.1 (csFieldFormDomain p κ₂ hκ₂ x₂) : ℂ)) -
        ((inner ℂ y₁.1 (csFieldFormDomain p κ₁ hκ₁ y₁) : ℂ) -
          (inner ℂ y₂.1 (csFieldFormDomain p κ₂ hκ₂ y₂) : ℂ)) =
      ((inner ℂ x₁.1 (csFieldFormDomain p κ₁ hκ₁ x₁) : ℂ) -
          (inner ℂ y₁.1 (csFieldFormDomain p κ₁ hκ₁ y₁) : ℂ)) -
        ((inner ℂ x₂.1 (csFieldFormDomain p κ₂ hκ₂ x₂) : ℂ) -
          (inner ℂ y₂.1 (csFieldFormDomain p κ₂ hκ₂ y₂) : ℂ)) := by ring
  rw [hsplit]
  exact (norm_sub_le _ _).trans (add_le_add h1 h2)

/-- **Field-insertion shift error with a `κ = 0` side.**  Compares a positive
CS regulator `κ₁ ≠ 0` with the unregulated `κ = 0` model.  The `κ₁` term uses
the CS coefficient `√2 / |κ₁|`; the `κ = 0` term uses the finite quartic field
form coefficient `momContFieldCoeff p` from
`momContRegCS_zero_field_expectation_error_le_formDomain`.  This closes the
unbounded-observable link at `κ = 0` on the Friedrichs form domain. -/
theorem momContRegCS_field_shift_formDomain_zero_error_le
    (p : Parameters) (κ₁ : ℝ) (hκ₁ : κ₁ ≠ 0)
    (x₁ y₁ : formDomain (momContRegCSPosSymOp p κ₁))
    (x₀ y₀ : formDomain (momContRegCSPosSymOp p 0))
    {ε₁ δ₁ R₁ ε₀ δ₀ R₀ : ℝ}
    (hε₁ : ‖x₁.1 - y₁.1‖ ≤ ε₁) (hε₁0 : 0 ≤ ε₁)
    (hδ₁ : ‖(csFormExtEquiv p κ₁).symm x₁ -
      (csFormExtEquiv p κ₁).symm y₁‖ ≤ δ₁)
    (hR₁ : ‖(csFormExtEquiv p κ₁).symm x₁‖ ≤ R₁)
    (hε₀ : ‖x₀.1 - y₀.1‖ ≤ ε₀) (hε₀0 : 0 ≤ ε₀)
    (hδ₀ : ‖(csFormExtEquiv p 0).symm x₀ -
      (csFormExtEquiv p 0).symm y₀‖ ≤ δ₀)
    (hR₀ : ‖(csFormExtEquiv p 0).symm x₀‖ ≤ R₀) :
    ‖((inner ℂ x₁.1 (csFieldFormDomain p κ₁ hκ₁ x₁) : ℂ) -
        (inner ℂ x₀.1 (zeroFieldFormDomain p x₀) : ℂ)) -
      ((inner ℂ y₁.1 (csFieldFormDomain p κ₁ hκ₁ y₁) : ℂ) -
        (inner ℂ y₀.1 (zeroFieldFormDomain p y₀) : ℂ))‖ ≤
      (Real.sqrt 2 / |κ₁|) * (ε₁ * R₁ + ‖y₁.1‖ * δ₁) +
        momContFieldCoeff p * (ε₀ * R₀ + ‖y₀.1‖ * δ₀) := by
  have h1 := momContRegCS_field_expectation_error_le_formDomain
    p κ₁ hκ₁ x₁ y₁ hε₁ hε₁0 hδ₁ hR₁
  have h0 := momContRegCS_zero_field_expectation_error_le_formDomain
    p x₀ y₀ hε₀ hε₀0 hδ₀ hR₀
  have hsplit :
      ((inner ℂ x₁.1 (csFieldFormDomain p κ₁ hκ₁ x₁) : ℂ) -
          (inner ℂ x₀.1 (zeroFieldFormDomain p x₀) : ℂ)) -
        ((inner ℂ y₁.1 (csFieldFormDomain p κ₁ hκ₁ y₁) : ℂ) -
          (inner ℂ y₀.1 (zeroFieldFormDomain p y₀) : ℂ)) =
      ((inner ℂ x₁.1 (csFieldFormDomain p κ₁ hκ₁ x₁) : ℂ) -
          (inner ℂ y₁.1 (csFieldFormDomain p κ₁ hκ₁ y₁) : ℂ)) -
        ((inner ℂ x₀.1 (zeroFieldFormDomain p x₀) : ℂ) -
          (inner ℂ y₀.1 (zeroFieldFormDomain p y₀) : ℂ)) := by ring
  rw [hsplit]
  exact (norm_sub_le _ _).trans (add_le_add h1 h0)

end

end BookProof.Phi4
