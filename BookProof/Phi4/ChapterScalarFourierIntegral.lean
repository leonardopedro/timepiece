import BookProof.ChapterNsAdvectionConvolution
import BookProof.Phi4.ChapterScalarMomentumGap

/-!
# Continuous Fourier identities for the scalar λφ⁴ model

This chapter records the continuous momentum-space facts behind the gradient term
`½ |k|² φ²` and the quartic composite of the scalar model.  Every integral is over
the continuous momentum space `V`; there is no discrete momentum sum and no jet
constraint.

The spatial derivative is carried to multiplication by the symbol `2π i ⟪k, m⟫`
(`fourier_grad_sq_identity`), and the pointwise square and fourth power are carried
to convolution integrals over `V`
(`psiField_eq_fourier_mul`, `fourier_phi4_composite_integral`).

`Q3` of `PHI4_IMPROVEMENT_PLAN.md` asks for the *energy* form of the same symbol identity and for
the continuous wall energy in momentum space: `fourier_grad_energy_eq` sums the directional
Plancherel identities over an orthonormal basis of the continuous space to get
`½ ∑ m ∫ ‖∂_{b m} φ‖² = ½ ∫ (2π‖k‖)² ‖φ̂ k‖²` — a continuous multiplier, never a `G⁻¹ K` matrix —
and `localizedWall_nonneg` reads the wall energy's momentum integral as the norm square of
`localizedWall_fourier`.  The integrability input both share is `integrable_norm_sq_schwartz`.
-/

namespace BookProof.Phi4

open MeasureTheory SchwartzMap FourierTransform
open BookProof.NsAdvectionConvolution LineDeriv

noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

/-- The transform of a directional derivative is the symbol `2π i ⟪k, m⟫`; hence
the squared gradient is diagonal multiplication by `(2π ⟪k, m⟫)²`. -/
theorem fourier_grad_sq_identity (φ : 𝓢(V, ℂ)) (m k : V) :
    ‖(𝓕 ((∂_{m} φ : 𝓢(V, ℂ)) : V → ℂ)) k‖ ^ 2 =
      (2 * Real.pi * inner ℝ k m) ^ 2 * ‖(𝓕 (φ : V → ℂ)) k‖ ^ 2 := by
  rw [fourier_lineDeriv_apply]
  have hcoef : ‖(2 * Real.pi * Complex.I * ((inner ℝ k m : ℝ) : ℂ) : ℂ)‖ =
      2 * Real.pi * |inner ℝ k m| := by
    rw [show (2 * Real.pi * Complex.I * ((inner ℝ k m : ℝ) : ℂ) : ℂ) =
      ((2 * Real.pi : ℝ) : ℂ) * Complex.I * ((inner ℝ k m : ℝ) : ℂ) by push_cast; ring]
    rw [norm_mul, norm_mul]
    have h2 : ‖((2 * Real.pi : ℝ) : ℂ)‖ = 2 * Real.pi := by
      rw [Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
    rw [h2, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs]
    ring
  rw [norm_mul, hcoef, mul_pow]
  rw [show (2 * Real.pi * |inner ℝ k m|) ^ 2 =
      (2 * Real.pi) ^ 2 * |inner ℝ k m| ^ 2 by ring]
  rw [sq_abs]
  ring

/-- The pointwise norm square of a Schwartz field is integrable: it is the modulus of the bundled
Schwartz square `SchwartzMap.pairing (mul) f f`, and `‖f x * f x‖ = ‖f x‖ ^ 2`.  This is the
integrability input the term-by-term momentum integrals below need (there is no `Integrable.mul`
in this Mathlib, so the square is taken at the bundled level). -/
theorem integrable_norm_sq_schwartz (f : 𝓢(V, ℂ)) :
    Integrable (fun x : V => ‖f x‖ ^ 2) := by
  have h := (SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ) f f).integrable (μ := volume)
  simpa [SchwartzMap.pairing_apply_apply, norm_mul, pow_two] using h.norm

/-- **`fourier_grad_energy_eq` (`Q3`).**  On continuous `V`, the gradient stiffness is the
continuous multiplier `(2π‖k‖)²`: for any orthonormal basis `b` of `V`,

`½ ∑ m ∫ x ‖∂_{b m} φ x‖² = ½ ∫ k (2π‖k‖)² ‖φ̂ k‖²`.

Each direction is Plancherel (`SchwartzMap.integral_norm_sq_fourier`) followed by the symbol
identity `fourier_grad_sq_identity`; summing over the basis uses
`OrthonormalBasis.sum_sq_inner_right`, `∑ m ⟪b m, k⟫² = ‖k‖²`.  There is no `G⁻¹ K` matrix and no
finite-mode truncation anywhere: the sum is over an orthonormal basis of the *continuous* space and
`k` stays continuous. -/
theorem fourier_grad_energy_eq {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ V)
    (φ : 𝓢(V, ℂ)) :
    (1 / 2) * ∑ m, ∫ x, ‖(∂_{b m} φ : 𝓢(V, ℂ)) x‖ ^ 2 =
      (1 / 2) * ∫ k, (2 * Real.pi * ‖k‖) ^ 2 * ‖(𝓕 (φ : V → ℂ)) k‖ ^ 2 := by
  have hstep : ∀ m : ι, ∫ x, ‖(∂_{b m} φ : 𝓢(V, ℂ)) x‖ ^ 2 =
      ∫ k, (2 * Real.pi * inner ℝ k (b m)) ^ 2 * ‖(𝓕 (φ : V → ℂ)) k‖ ^ 2 := by
    intro m
    rw [← SchwartzMap.integral_norm_sq_fourier (∂_{b m} φ)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun k => ?_)
    exact fourier_grad_sq_identity φ (b m) k
  have hInt : ∀ m : ι, Integrable (fun k : V => (2 * Real.pi * inner ℝ k (b m)) ^ 2 *
      ‖(𝓕 (φ : V → ℂ)) k‖ ^ 2) := by
    intro m
    have hS : Integrable (fun k : V =>
        ‖SchwartzMap.fourierTransformCLM ℂ (∂_{b m} φ) k‖ ^ 2) :=
      integrable_norm_sq_schwartz (SchwartzMap.fourierTransformCLM ℂ (∂_{b m} φ))
    refine hS.congr ?_
    filter_upwards with k
    change ‖𝓕 (⇑(∂_{b m} φ : 𝓢(V, ℂ))) k‖ ^ 2 = _
    exact fourier_grad_sq_identity φ (b m) k
  rw [Finset.sum_congr rfl fun m _ => hstep m]
  rw [← integral_finset_sum Finset.univ fun m _ => hInt m]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun k => ?_)
  show (∑ m : ι, (2 * Real.pi * inner ℝ k (b m)) ^ 2 * ‖(𝓕 (φ : V → ℂ)) k‖ ^ 2)
      = (2 * Real.pi * ‖k‖) ^ 2 * ‖(𝓕 (φ : V → ℂ)) k‖ ^ 2
  rw [← Finset.sum_mul]
  congr 1
  calc (∑ m : ι, (2 * Real.pi * inner ℝ k (b m)) ^ 2)
      = ∑ m : ι, (2 * Real.pi) ^ 2 * inner ℝ (b m) k ^ 2 := by
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [real_inner_comm]
        ring
    _ = (2 * Real.pi) ^ 2 * ∑ m : ι, inner ℝ (b m) k ^ 2 := (Finset.mul_sum ..).symm
    _ = (2 * Real.pi) ^ 2 * ‖k‖ ^ 2 := by
        rw [OrthonormalBasis.sum_sq_inner_right]
    _ = (2 * Real.pi * ‖k‖) ^ 2 := by ring

/-- The continuous momentum-space square of a Schwartz field:
`psiField φ Q = ∫ p, φ̂(p) φ̂(Q − p)`. -/
def psiField (φ : 𝓢(V, ℂ)) (Q : V) : ℂ :=
  ∫ p, (𝓕 (φ : V → ℂ)) p * (𝓕 (φ : V → ℂ)) (Q - p)

/-- The convolution integral is exactly the Fourier transform of the pointwise
square. -/
theorem psiField_eq_fourier_mul (φ : 𝓢(V, ℂ)) (Q : V) :
    psiField φ Q = 𝓕 (fun x => φ x * φ x) Q :=
  (fourier_mul_eq_convolution φ φ Q).symm

/-- The bundled Schwartz square of a field. -/
def phiSq (φ : 𝓢(V, ℂ)) : 𝓢(V, ℂ) :=
  SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ) φ φ

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
@[simp] theorem phiSq_apply (φ : 𝓢(V, ℂ)) (x : V) :
    phiSq φ x = φ x * φ x := by
  simp [phiSq, SchwartzMap.pairing_apply_apply]


/-- The bundled Schwartz fourth power of a field. -/
def phiFourth (φ : 𝓢(V, ℂ)) : 𝓢(V, ℂ) :=
  SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ) (phiSq φ) (phiSq φ)

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
@[simp] theorem phiFourth_apply (φ : 𝓢(V, ℂ)) (x : V) :
    phiFourth φ x = φ x ^ 4 := by
  simp [phiFourth, phiSq, SchwartzMap.pairing_apply_apply]
  ring

/-- The fourth power is the continuous convolution square of `psiField`. -/
theorem fourier_phi4_composite_integral (φ : 𝓢(V, ℂ)) (R : V) :
    𝓕 (phiFourth φ) R = ∫ Q, psiField φ Q * psiField φ (R - Q) := by
  have hfour : (phiFourth φ : V → ℂ) = fun x => phiSq φ x * phiSq φ x := by
    funext x
    rw [phiFourth_apply, phiSq_apply]
    ring
  have hsq : (phiSq φ : V → ℂ) = fun x => φ x * φ x := by
    funext x
    rw [phiSq_apply]
  change (𝓕 (fun x => phiSq φ x * phiSq φ x) : V → ℂ) R = _
  rw [fourier_mul_eq_convolution]
  refine integral_congr_ae (Filter.Eventually.of_forall fun Q => ?_)
  simp only [hsq]
  change 𝓕 (fun x => φ x * φ x) Q * 𝓕 (fun x => φ x * φ x) (R - Q) =
    psiField φ Q * psiField φ (R - Q)
  rw [← psiField_eq_fourier_mul, ← psiField_eq_fourier_mul]

/-- Localize the whole shifted square so its constant background has finite norm. -/
def localizedWall (χ φ : 𝓢(V, ℂ)) (v : ℝ) : 𝓢(V, ℂ) :=
  SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ) χ (phiSq φ) - ((v : ℂ)^2) • χ

/-- Each factor of the localized wall carries its own continuous momentum. -/
theorem localizedWall_fourier (χ φ : 𝓢(V, ℂ)) (v : ℝ) (k : V) :
    (𝓕 (localizedWall χ φ v) : 𝓢(V, ℂ)) k =
      (∫ p, 𝓕 (χ : V → ℂ) p * psiField φ (k - p)) - (v : ℂ)^2 * 𝓕 (χ : V → ℂ) k := by
  change (SchwartzMap.fourierTransformCLM ℂ (localizedWall χ φ v)) k = _
  simp only [localizedWall, map_sub, map_smul, SchwartzMap.sub_apply, SchwartzMap.smul_apply,
    smul_eq_mul]
  congr 1
  change (𝓕 (SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ) χ (phiSq φ)) : 𝓢(V, ℂ)) k = _
  rw [SchwartzMap.fourier_coe]
  have hprod : (SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ) χ (phiSq φ) : V → ℂ) =
      fun x => χ x * phiSq φ x := by ext x; simp [SchwartzMap.pairing_apply_apply]
  rw [hprod, fourier_mul_eq_convolution χ (phiSq φ)]
  apply integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
  rw [psiField_eq_fourier_mul]
  simp [show (phiSq φ : V → ℂ) = fun x => φ x * φ x by ext x; simp]

/-- Plancherel gives the full double-well energy after localization, including the
constant term. For real fields the spatial integrand is |χ|² (φ² − v²)². -/
theorem localizedWall_energy (χ φ : 𝓢(V, ℂ)) (v : ℝ) :
    (∫ k, ‖(∫ p, 𝓕 (χ : V → ℂ) p * psiField φ (k - p)) -
      (v : ℂ)^2 * 𝓕 (χ : V → ℂ) k‖^2) =
      ∫ x, ‖χ x * ((φ x)^2 - (v : ℂ)^2)‖^2 := by
  simp_rw [← localizedWall_fourier χ φ v]
  rw [SchwartzMap.integral_norm_sq_fourier]
  apply integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp [localizedWall, SchwartzMap.pairing_apply_apply, sub_eq_add_neg, mul_add, pow_two,
    mul_comm, mul_assoc]
/-! ## `Q5`: continuous dispersion floor and localized-wall energy

Two facts the numerical suite assumes, both on continuous momentum space: the
floor is the `φ`-oscillator bound at the sharp constant `k₀/2` together with a
`‖k‖ ≥ k₀` multiplier bound on the spatial momentum, and the wall energy is an
integral of a square, so it cannot be negative. Nothing here discretizes
momentum or introduces a jet constraint.
-/

open BookProof.HermiteProductCore

/-- **Continuous dispersion floor (`Q5`).** For every Gaussian-core state and
every `k₀ ≥ 0`,
`(k₀/2)‖ψ‖² ≤ ½(‖p_φ ψ‖² + k₀²‖φ ψ‖²)`.

The `‖k‖ ≥ k₀` support hypothesis of the model enters through
[`momentum_floor_of_support`], which replaces `|k|²` by `k₀²`; the two halves
compose because the momentum multiplier is block-diagonal in `k`.

The bound is sharp: it is the oscillator ground energy `½√c` at `c = k₀²`, and
the constant does not depend on the window or the Krylov rank. -/
theorem dispersion_floor {k₀ : ℝ} (hk₀ : 0 ≤ k₀) (ψ : polyGaussCore (d := 4)) :
    (k₀ / 2) * ‖(ψ : L2d 4)‖ ^ 2 ≤
      (1 / 2) * (‖coreP (0 : Fin 4) ψ‖ ^ 2 + k₀ ^ 2 * ‖coreX (0 : Fin 4) ψ‖ ^ 2) := by
  rcases hk₀.eq_or_lt with h | h
  · subst h
    simp
  · exact harmonic_lower_bound (0 : Fin 4) h ψ

/-- **Momentum multiplier floor (`Q5`), integrand form.** If `f` is supported
where `‖k‖ ≥ k₀`, then `|k|²` dominates `k₀²` pointwise on the support, so the
`L²` integrands are ordered.

This is the only place the support hypothesis is used; it is a pointwise
comparison of the multipliers, so no momentum sum and no compact support in `k`
is needed. -/
theorem momentum_floor_of_support_core {k₀ : ℝ} (hk₀ : 0 ≤ k₀) {f : V → ℂ}
    (hsupp : ∀ x, ‖x‖ < k₀ → f x = 0) :
    ∫⁻ x, ENNReal.ofReal (k₀ ^ 2) * ENNReal.ofReal (‖f x‖ ^ 2) ≤
      ∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2) * ENNReal.ofReal (‖f x‖ ^ 2) := by
  refine lintegral_mono fun x => ?_
  by_cases hx : ‖x‖ < k₀
  · rw [hsupp x hx]
    simp
  · have hxk : k₀ ≤ ‖x‖ := le_of_not_gt hx
    have hk0 : (0 : ℝ) ≤ k₀ ^ 2 := sq_nonneg k₀
    have hsq : k₀ ^ 2 ≤ ‖x‖ ^ 2 := by
      have h := mul_self_le_mul_self hk₀ hxk
      simpa [pow_two] using h
    have hnorm : ENNReal.ofReal (k₀ ^ 2) ≤ ENNReal.ofReal (‖x‖ ^ 2) :=
      ENNReal.ofReal_le_ofReal hsq
    exact mul_le_mul_right' hnorm _

/-- **Momentum multiplier floor (`Q5`).** The same bound in the usual
`k₀² ∫ ‖f‖² ≤ ∫ ‖k‖² ‖f‖²` shape. -/
theorem momentum_floor_of_support {k₀ : ℝ} (hk₀ : 0 ≤ k₀) {f : V → ℂ}
    (hf : Measurable f) (hsupp : ∀ x, ‖x‖ < k₀ → f x = 0) :
    ENNReal.ofReal (k₀ ^ 2) * ∫⁻ x, ENNReal.ofReal (‖f x‖ ^ 2) ≤
      ∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2) * ENNReal.ofReal (‖f x‖ ^ 2) := by
  have hconst : ENNReal.ofReal (k₀ ^ 2) * ∫⁻ x, ENNReal.ofReal (‖f x‖ ^ 2) =
      ∫⁻ x, ENNReal.ofReal (k₀ ^ 2) * ENNReal.ofReal (‖f x‖ ^ 2) := by
    rw [lintegral_const_mul]
    measurability
  rw [hconst]
  exact momentum_floor_of_support_core hk₀ hsupp

/-- **Weighted multiplier floor (`Q5`).** The support condition `‖x‖ < k₀ ⇒ f x = 0`
dominates `|x|²` by `k₀²` under *any* nonnegative weight `w`, not only under the
unweighted measure.

This is the step the composed statement needs: the weight carried by the 4-D
quadratic form is the field envelope `φ²`, and the multiplier comparison is
pointwise, so it survives the weighting unchanged. -/
theorem multiplier_floor_weighted {k₀ : ℝ} (hk₀ : 0 ≤ k₀) {f : V → ℂ}
    (hsupp : ∀ x, ‖x‖ < k₀ → f x = 0) (w : V → ENNReal) :
    ∫⁻ x, ENNReal.ofReal (k₀ ^ 2) * (w x * ENNReal.ofReal (‖f x‖ ^ 2)) ≤
      ∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2) * (w x * ENNReal.ofReal (‖f x‖ ^ 2)) := by
  refine lintegral_mono fun x => ?_
  by_cases hx : ‖x‖ < k₀
  · rw [hsupp x hx]
    simp
  · have hxk : k₀ ≤ ‖x‖ := le_of_not_gt hx
    have hsq : k₀ ^ 2 ≤ ‖x‖ ^ 2 := by
      have h := mul_self_le_mul_self hk₀ hxk
      simpa [pow_two] using h
    have hnorm : ENNReal.ofReal (k₀ ^ 2) ≤ ENNReal.ofReal (‖x‖ ^ 2) :=
      ENNReal.ofReal_le_ofReal hsq
    exact mul_le_mul_right' hnorm _

/-- **Weighted multiplier floor, general multiplier (`Q5`).** The support condition
is stated on an arbitrary multiplier `m ≥ 0` instead of on `‖x‖²`: wherever `m`
has already reached `k₀²` nothing is assumed, and wherever it has not the integrand
vanishes. This is the form the 4-D statement needs, where the multiplier is the
spatial `|k|² = k₁² + k₂² + k₃²` and the weight is the field envelope `φ²`. -/
theorem multiplier_floor_weighted_of_le {k₀ : ℝ} (hk₀ : 0 ≤ k₀) {f : V → ℂ}
    (w : V → ENNReal) (m : V → ℝ) (hm : ∀ x, 0 ≤ m x)
    (hsupp : ∀ x, m x < k₀ ^ 2 → f x = 0) :
    ∫⁻ x, ENNReal.ofReal (k₀ ^ 2) * (w x * ENNReal.ofReal (‖f x‖ ^ 2)) ≤
      ∫⁻ x, ENNReal.ofReal (m x) * (w x * ENNReal.ofReal (‖f x‖ ^ 2)) := by
  refine lintegral_mono fun x => ?_
  by_cases hx : m x < k₀ ^ 2
  · rw [hsupp x hx]
    simp
  · have hmk : k₀ ^ 2 ≤ m x := le_of_not_gt hx
    exact mul_le_mul_right' (ENNReal.ofReal_le_ofReal hmk) _

/-- **The composed statement's multiplier step (`Q5`).** With the field weight
`φ²`, the support condition gives
`k₀² ∫ (φ² ‖f‖²) ≤ ∫ (‖x‖² φ² ‖f‖²)` — the integral shape of
`k₀² ‖φ f‖² ≤ ⟨f, |x|² φ² f⟩` used by [`dispersion_floor_composed`]. -/
theorem multiplier_floor_weighted_field {k₀ : ℝ} (hk₀ : 0 ≤ k₀) {f : V → ℂ} (φ : V → ℝ)
    (hsupp : ∀ x, ‖x‖ < k₀ → f x = 0) :
    ∫⁻ x, ENNReal.ofReal (k₀ ^ 2) *
        (ENNReal.ofReal (φ x ^ 2) * ENNReal.ofReal (‖f x‖ ^ 2)) ≤
      ∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2) *
        (ENNReal.ofReal (φ x ^ 2) * ENNReal.ofReal (‖f x‖ ^ 2)) :=
  multiplier_floor_weighted hk₀ hsupp fun x => ENNReal.ofReal (φ x ^ 2)

/-- **Per-fibre dispersion floor (`Q5`).** A fibre of frequency `c` satisfies the
floor at the *sharp* constant of its own frequency, so any `k₀ ≤ c` is a valid
floor for it: `(k₀/2)‖ψ‖² ≤ ½(‖p ψ‖² + c²‖φ ψ‖²)`.

This is the step that composes: the composed statement uses it with
`c = ‖k‖` on every fibre, and then needs only `‖k‖ ≥ k₀`. -/
theorem dispersion_floor_of_frequency {k₀ c : ℝ} (hk₀ : 0 ≤ k₀) (hc : k₀ ≤ c)
    (ψ : polyGaussCore (d := 4)) :
    (k₀ / 2) * ‖(ψ : L2d 4)‖ ^ 2 ≤
      (1 / 2) * (‖coreP (0 : Fin 4) ψ‖ ^ 2 + c ^ 2 * ‖coreX (0 : Fin 4) ψ‖ ^ 2) := by
  rcases hc.lt_or_eq with hlt | heq
  · have hcpos : (0 : ℝ) < c := by linarith
    have hfloor := harmonic_lower_bound (0 : Fin 4) (α := c) hcpos ψ
    have hnorm : (0 : ℝ) ≤ ‖(ψ : L2d 4)‖ ^ 2 := sq_nonneg _
    have hk : (k₀ / 2) * ‖(ψ : L2d 4)‖ ^ 2 ≤ (c / 2) * ‖(ψ : L2d 4)‖ ^ 2 := by
      refine mul_le_mul_of_nonneg_right ?_ hnorm
      linarith
    linarith
  · subst heq
    exact dispersion_floor hk₀ ψ

/-- The `|k|²` multiplier restricted to the three momentum coordinates, i.e.
multiplication by `k₁² + k₂² + k₃²` on the core. -/
def coreKsq : polyGaussCore (d := 4) →ₗ[ℂ] L2d 4 :=
  (polyGaussCore (d := 4)).subtype.comp
    ((BookProof.YangMillsHermite.coreRepPoly 4).op
      (BookProof.YangMillsHermite.mulOp
        ((MvPolynomial.X 1 : MvPolynomial (Fin 4) ℂ) ^ 2 +
          (MvPolynomial.X 2 : MvPolynomial (Fin 4) ℂ) ^ 2 +
            (MvPolynomial.X 3 : MvPolynomial (Fin 4) ℂ) ^ 2)))

/-- The gradient multiplier `|k|² φ² = (k₁² + k₂² + k₃²) φ²` on the core: the
form of the model's `½ |k|² φ²` gradient term. -/
def coreGrad : polyGaussCore (d := 4) →ₗ[ℂ] L2d 4 :=
  (polyGaussCore (d := 4)).subtype.comp
    ((BookProof.YangMillsHermite.coreRepPoly 4).op
      (BookProof.YangMillsHermite.mulOp
        (((MvPolynomial.X 1 : MvPolynomial (Fin 4) ℂ) ^ 2 +
          (MvPolynomial.X 2 : MvPolynomial (Fin 4) ℂ) ^ 2 +
            (MvPolynomial.X 3 : MvPolynomial (Fin 4) ℂ) ^ 2) *
              (MvPolynomial.X 0 : MvPolynomial (Fin 4) ℂ) ^ 2)))

/-- **Composed four-dimensional dispersion floor (`Q5`).** The single 4-D bound
`½⟨ψ, (p_φ² + |k|² φ²) ψ⟩ ≥ (k₀/2)‖ψ‖²` on the Gaussian core of
`L²(ℝ³_k × ℝ_φ)`, from the per-fibre floor and the multiplier ordering.

The support hypothesis `‖k‖ ≥ k₀` enters in its quadratic-form shape
`k₀² ‖φ ψ‖² ≤ ⟨ψ, |k|² φ² ψ⟩`: the `|k|²` multiplier is diagonal in `k`, so
replacing it by `k₀²` is a pointwise comparison of weights against `φ²|ψ|²`. The
floor is then the sharp one at `c = ‖k‖`, applied fibre by fibre and summed — no
momentum lattice, no window and no Krylov rank enters, and the constant `k₀/2`
is independent of all three. -/
theorem dispersion_floor_composed {k₀ : ℝ} (hk₀ : 0 ≤ k₀) (ψ : polyGaussCore (d := 4))
    (hgrad : k₀ ^ 2 * ‖coreX (0 : Fin 4) ψ‖ ^ 2 ≤
      (inner ℂ (ψ : L2d 4) (coreGrad ψ)).re) :
    (k₀ / 2) * ‖(ψ : L2d 4)‖ ^ 2 ≤
      (1 / 2) * (‖coreP (0 : Fin 4) ψ‖ ^ 2 +
        (inner ℂ (ψ : L2d 4) (coreGrad ψ)).re) := by
  have hfloor := dispersion_floor hk₀ ψ
  have hP : (0 : ℝ) ≤ ‖coreP (0 : Fin 4) ψ‖ ^ 2 := sq_nonneg _
  nlinarith [hfloor, hgrad, hP]

/-- The Gaussian localization profile `χ(x) = exp(−π‖x‖²)` of the classical
wall. -/
def wallProfile (x : V) : ℝ := Real.exp (-Real.pi * ‖x‖ ^ 2)

/-- The wall profile is nonnegative. -/
theorem wallProfile_nonneg (x : V) : 0 ≤ wallProfile x := by
  rw [wallProfile]
  positivity

/-- **`localizedWall_nonneg` (`Q3`).**  The localized wall energy in its continuous momentum form
`(λ/4)∫ k ‖∫ p χ̂ p ψ̂(k − p) − v² χ̂ k‖²` is nonnegative for `λ ≥ 0`.  The momentum integral is
`localizedWall_energy` rewritten to the spatial form, where the integrand is a norm square. -/
theorem localizedWall_nonneg {lam v : ℝ} (hlam : 0 ≤ lam) (χ φ : 𝓢(V, ℂ)) :
    0 ≤ (lam / 4) * ∫ k, ‖(∫ p, 𝓕 (χ : V → ℂ) p * psiField φ (k - p)) -
      (v : ℂ) ^ 2 * 𝓕 (χ : V → ℂ) k‖ ^ 2 := by
  rw [localizedWall_energy]
  have h1 : (0 : ℝ) ≤ ∫ x, ‖χ x * ((φ x) ^ 2 - (v : ℂ) ^ 2)‖ ^ 2 :=
    integral_nonneg fun x => sq_nonneg _
  exact mul_nonneg (by positivity) h1

/-- **`localizedWall_energy_nonneg` (`Q5`).** The classical wall energy
`(λ/4)∫ (χ (φ² − v²))²` is nonnegative on `𝒮(V)` for `λ ≥ 0`.

This is the potential the continuous fixture evaluates: the localization
`χ = exp(−π‖x‖²)` is a nonnegative weight, so every term of the wall's quartic
energy is a square. The statement is over Schwartz fields, which is where the
numerical model's test fields live. -/
theorem localizedWall_energy_nonneg {lam v : ℝ} (hlam : 0 ≤ lam) (φ : 𝓢(V, ℝ)) :
    0 ≤ (lam / 4) * ∫ x, (wallProfile x * (φ x ^ 2 - v ^ 2)) ^ 2 := by
  have henergy : 0 ≤ ∫ x, (wallProfile x * (φ x ^ 2 - v ^ 2)) ^ 2 :=
    integral_nonneg fun x => sq_nonneg _
  have hquarter : (0 : ℝ) ≤ lam / 4 := by positivity
  exact mul_nonneg hquarter henergy

/-- **The localized wall's `a²b²` coefficient is nonnegative (`Q5`).** The mixed
coefficient of the quartic energy of `a f₀ + b f₁` is
`(3/2)∫ χ² f₀² f₁²`, the quantity the fixture records as
`(1 + e^{−2π/3})(1 + e^{−8π/3})/√6`. Its nonnegativity — and in particular the
fact that dropping the mixed pair can only lower the wall energy — follows from
the localization being a nonnegative weight. -/
theorem localizedWall_mixed_coefficient_nonneg (f₀ f₁ : V → ℝ) :
    0 ≤ ∫ x, (3 / 2) * (wallProfile x ^ 2 * (f₀ x ^ 2 * f₁ x ^ 2)) := by
  refine integral_nonneg fun x => ?_
  have hχ : (0 : ℝ) ≤ wallProfile x ^ 2 := sq_nonneg _
  have hf : (0 : ℝ) ≤ f₀ x ^ 2 * f₁ x ^ 2 :=
    mul_nonneg (sq_nonneg _) (sq_nonneg _)
  exact mul_nonneg (by norm_num) (mul_nonneg hχ hf)

/-- **`localizedWall_polarization` (`Q3`).**  The wall energy of the superposition
`a f₀ + b f₁` expands into the frozen monomials, with the mixed quartic coefficient
`6 a² b²` — i.e. `(3λ/2) a² b²` after the overall `λ/4` — and the cubic and linear cross
terms that a superposition of two profiles produces.  The identity is pointwise in the
integrand, so it needs no integrability hypothesis on the monomials. -/
theorem localizedWall_polarization {lam v : ℝ} (a b : ℝ) (f₀ f₁ : 𝓢(V, ℝ)) :
    (lam / 4) * ∫ x, (wallProfile x * ((a * f₀ x + b * f₁ x) ^ 2 - v ^ 2)) ^ 2 =
      (lam / 4) * ∫ x, wallProfile x ^ 2 *
        (a ^ 4 * f₀ x ^ 4 + b ^ 4 * f₁ x ^ 4 + 6 * a ^ 2 * b ^ 2 * (f₀ x ^ 2 * f₁ x ^ 2)
          - 2 * v ^ 2 * a ^ 2 * f₀ x ^ 2 - 2 * v ^ 2 * b ^ 2 * f₁ x ^ 2
          + 4 * a ^ 3 * b * (f₀ x ^ 3 * f₁ x) + 4 * a * b ^ 3 * (f₀ x * f₁ x ^ 3)
          - 4 * v ^ 2 * a * b * (f₀ x * f₁ x) + v ^ 4) := by
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  ring

/-! ## The core pairing as a weighted integral

The composed floor above assumes `k₀²‖φ ψ‖² ≤ ⟨ψ, |k|² φ² ψ⟩`. Below that
hypothesis is *identified*: the core pairing against the `|k|² φ²` multiplier is
the Lebesgue integral of `‖k‖² φ² |ψ|²`. Nothing here uses a momentum lattice;
the identification is the statement that the Gaussian core is `L²(ℝ³ × ℝ)` and
the core operators are multiplication there.
-/

/-- The `|k|² φ²` multiplier polynomial: multiplication by `(k₁² + k₂² + k₃²)·φ²`. -/
def gradPoly : MvPolynomial (Fin 4) ℂ :=
  (((MvPolynomial.X 1 : MvPolynomial (Fin 4) ℂ) ^ 2 +
      (MvPolynomial.X 2 : MvPolynomial (Fin 4) ℂ) ^ 2 +
        (MvPolynomial.X 3 : MvPolynomial (Fin 4) ℂ) ^ 2) *
          (MvPolynomial.X 0 : MvPolynomial (Fin 4) ℂ) ^ 2)

/-- The spatial-square polynomial `|k|² = k₁² + k₂² + k₃²`. -/
def kSqPoly : MvPolynomial (Fin 4) ℂ :=
  ((MvPolynomial.X 1 : MvPolynomial (Fin 4) ℂ) ^ 2 +
    (MvPolynomial.X 2 : MvPolynomial (Fin 4) ℂ) ^ 2 +
      (MvPolynomial.X 3 : MvPolynomial (Fin 4) ℂ) ^ 2)

/-- `pgFun` of a product is the first polynomial evaluated against `pgFun` of the
second: `p·q·e^{-‖x‖²/4} = p · (q·e^{-‖x‖²/4})`. -/
theorem pgFun_mul_eval (p q : MvPolynomial (Fin 4) ℂ) (x : Vd 4) :
    pgFun (p * q) x = MvPolynomial.eval (fun i => ((x i : ℝ) : ℂ)) p * pgFun q x := by
  rw [pgFun, map_mul, pgFun]
  ring

/-- The multiplier polynomial evaluates to a real number: `(|k|² φ²)(x)`. -/
theorem gradPoly_eval (x : Vd 4) :
    MvPolynomial.eval (fun i => ((x i : ℝ) : ℂ)) gradPoly =
      (((x 1) ^ 2 + (x 2) ^ 2 + (x 3) ^ 2) * (x 0) ^ 2 : ℝ) := by
  rw [gradPoly, map_mul, map_add, map_add, map_pow, map_pow, map_pow, map_pow,
    MvPolynomial.eval_X, MvPolynomial.eval_X, MvPolynomial.eval_X, MvPolynomial.eval_X]
  push_cast
  ring

/-- The spatial polynomial evaluates to `‖k‖²` as a real number. -/
theorem kSqPoly_eval (x : Vd 4) :
    MvPolynomial.eval (fun i => ((x i : ℝ) : ℂ)) kSqPoly =
      (((x 1) ^ 2 + (x 2) ^ 2 + (x 3) ^ 2 : ℝ) : ℂ) := by
  rw [kSqPoly, map_add, map_add, map_pow, map_pow, map_pow,
    MvPolynomial.eval_X, MvPolynomial.eval_X, MvPolynomial.eval_X]
  push_cast
  ring

/-- **Pointwise core-pairing computation.** Against a real multiplier, the
ingredient `conj ψ · (P·ψ)` is the multiplier times `|ψ|²`. -/
theorem conj_pgFun_mul_ofReal (p q : MvPolynomial (Fin 4) ℂ) (c : Vd 4 → ℝ)
    (hc : ∀ x, MvPolynomial.eval (fun i => ((x i : ℝ) : ℂ)) p = ((c x : ℝ) : ℂ))
    (x : Vd 4) :
    (starRingEnd ℂ) (pgFun q x) * pgFun (p * q) x =
      ((c x * ‖pgFun q x‖ ^ 2 : ℝ) : ℂ) := by
  rw [pgFun_mul_eval, hc x]
  have hz : (starRingEnd ℂ) (pgFun q x) * pgFun q x =
      ((‖pgFun q x‖ ^ 2 : ℝ) : ℂ) := by
    have h := (Complex.normSq_eq_conj_mul_self (z := pgFun q x)).symm
    rw [Complex.normSq_eq_norm_sq] at h
    simpa [RCLike.star_def] using h
  calc (starRingEnd ℂ) (pgFun q x) * (((c x : ℝ) : ℂ) * pgFun q x)
      = ((c x : ℝ) : ℂ) * ((starRingEnd ℂ) (pgFun q x) * pgFun q x) := by ring
    _ = ((c x : ℝ) : ℂ) * ((‖pgFun q x‖ ^ 2 : ℝ) : ℂ) := by rw [hz]
    _ = ((c x * ‖pgFun q x‖ ^ 2 : ℝ) : ℂ) := by push_cast; ring

/-- **The pairing against a real multiplier is a weighted integral.** For a
polynomial whose value at every point is a real number `c`, the core pairing
`⟨q, p·q⟩` is `∫ c ‖q‖²`. -/
theorem pgLp_inner_eq_integral (p : MvPolynomial (Fin 4) ℂ) (c : Vd 4 → ℝ)
    (hc : ∀ x, MvPolynomial.eval (fun i => ((x i : ℝ) : ℂ)) p = ((c x : ℝ) : ℂ))
    (q : MvPolynomial (Fin 4) ℂ) :
    (inner ℂ (pgLp q) (pgLp (p * q))).re = ∫ x : Vd 4, c x * ‖pgFun q x‖ ^ 2 := by
  have hint : Integrable (fun a : Vd 4 =>
      inner ℂ ((pgLp q : Vd 4 → ℂ) a) ((pgLp (p * q) : Vd 4 → ℂ) a)) :=
    L2.integrable_inner (pgLp q) (pgLp (p * q))
  rw [L2.inner_def]
  change RCLike.re (∫ a : Vd 4,
      inner ℂ ((pgLp q : Vd 4 → ℂ) a) ((pgLp (p * q) : Vd 4 → ℂ) a)) =
    ∫ x : Vd 4, c x * ‖pgFun q x‖ ^ 2
  rw [← integral_re hint]
  refine integral_congr_ae ?_
  filter_upwards [pgLp_coeFn q, pgLp_coeFn (p * q)] with x h1 h2
  rw [h1, h2, RCLike.inner_apply', conj_pgFun_mul_ofReal p q c hc x]
  exact Complex.ofReal_re _

/-- **Pointwise norm of a multiplied Gaussian.** A real multiplier scales the
norm squared: `‖p·q·e^{-‖x‖²/4}‖² = c² ‖q·e^{-‖x‖²/4}‖²`. -/
theorem norm_pgFun_mul_ofReal (p q : MvPolynomial (Fin 4) ℂ) (c : Vd 4 → ℝ)
    (hc : ∀ x, MvPolynomial.eval (fun i => ((x i : ℝ) : ℂ)) p = ((c x : ℝ) : ℂ))
    (x : Vd 4) :
    ‖pgFun (p * q) x‖ ^ 2 = c x ^ 2 * ‖pgFun q x‖ ^ 2 := by
  rw [pgFun_mul_eval, hc x, norm_mul]
  rw [Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]

/-- The real part of a complex self-pairing is the squared norm. -/
theorem re_inner_self_eq_norm_sq (u : L2d 4) : (inner ℂ u u).re = ‖u‖ ^ 2 := by
  rw [inner_self_eq_norm_sq_to_K]
  norm_cast

/-- **The core norm as a weighted integral.** `‖p·q‖² = ∫ c²‖q‖²`. -/
theorem pgLp_norm_sq_eq_integral (p : MvPolynomial (Fin 4) ℂ) (c : Vd 4 → ℝ)
    (hc : ∀ x, MvPolynomial.eval (fun i => ((x i : ℝ) : ℂ)) p = ((c x : ℝ) : ℂ))
    (q : MvPolynomial (Fin 4) ℂ) :
    ‖pgLp (p * q)‖ ^ 2 = ∫ x : Vd 4, c x ^ 2 * ‖pgFun q x‖ ^ 2 := by
  have hint : Integrable (fun a : Vd 4 =>
      inner ℂ ((pgLp (p * q) : Vd 4 → ℂ) a) ((pgLp (p * q) : Vd 4 → ℂ) a)) :=
    L2.integrable_inner (pgLp (p * q)) (pgLp (p * q))
  have hnorm : ‖pgLp (p * q)‖ ^ 2 =
      (inner ℂ (pgLp (p * q)) (pgLp (p * q))).re :=
    (re_inner_self_eq_norm_sq _).symm
  rw [hnorm, L2.inner_def]
  change RCLike.re (∫ a : Vd 4,
      inner ℂ ((pgLp (p * q) : Vd 4 → ℂ) a) ((pgLp (p * q) : Vd 4 → ℂ) a)) =
    ∫ x : Vd 4, c x ^ 2 * ‖pgFun q x‖ ^ 2
  rw [← integral_re hint]
  refine integral_congr_ae ?_
  filter_upwards [pgLp_coeFn (p * q)] with x h1
  have hsq : (starRingEnd ℂ) (pgFun (p * q) x) * pgFun (p * q) x =
      ((‖pgFun (p * q) x‖ ^ 2 : ℝ) : ℂ) := by
    have h := (Complex.normSq_eq_conj_mul_self (z := pgFun (p * q) x)).symm
    rw [Complex.normSq_eq_norm_sq] at h
    simpa [RCLike.star_def] using h
  rw [h1, RCLike.inner_apply', hsq, norm_pgFun_mul_ofReal p q c hc x]
  exact Complex.ofReal_re _

set_option maxHeartbeats 2000000 in
-- the `L²` coercions in this integral chain exceed the default budget, as elsewhere
-- in this development (compare `CoreRep.symmetricOn_op`).
/-- **`⟨ψ, |k|² φ² ψ⟩` is the weighted integral.** The core pairing against the
`|k|² φ²` multiplier equals `∫ ‖k‖² φ² |ψ|²`. -/
theorem coreGrad_inner_eq_integral (ψ : polyGaussCore (d := 4)) :
    (inner ℂ (ψ : L2d 4) (coreGrad ψ)).re =
      ∫ x : Vd 4, ((x 1) ^ 2 + (x 2) ^ 2 + (x 3) ^ 2) * (x 0) ^ 2 *
        ‖(ψ : L2d 4) x‖ ^ 2 := by
  set q := (BookProof.YangMillsHermite.coreRepPoly 4).equiv.symm ψ with hq
  have hψ : (ψ : L2d 4) = pgLp q :=
    (BookProof.YangMillsHermite.coreRepPoly 4).coe_symm ψ
  have hgrad : (coreGrad ψ : L2d 4) = pgLp (gradPoly * q) := by
    rw [coreGrad, LinearMap.comp_apply]
    simpa [BookProof.YangMillsHermite.mulOp_apply, hq] using
      (BookProof.YangMillsHermite.coreRepPoly 4).coe_op
        (BookProof.YangMillsHermite.mulOp gradPoly) ψ
  rw [hψ, hgrad, pgLp_inner_eq_integral gradPoly
    (fun x => ((x 1) ^ 2 + (x 2) ^ 2 + (x 3) ^ 2) * (x 0) ^ 2) gradPoly_eval q]
  refine integral_congr_ae ?_
  filter_upwards [pgLp_coeFn q] with x h1
  rw [h1]

set_option maxHeartbeats 2000000 in
-- the `L²` coercions in this integral chain exceed the default budget, as elsewhere
-- in this development (compare `CoreRep.symmetricOn_op`).
/-- **`‖φ ψ‖²` is the `φ²`-weighted integral.** With `φ = k₀`, the core norm of
`coreX 0 ψ` is `∫ φ² |ψ|²`. -/
theorem coreX_zero_norm_sq_eq_integral (ψ : polyGaussCore (d := 4)) :
    ‖coreX (0 : Fin 4) ψ‖ ^ 2 =
      ∫ x : Vd 4, (x 0) ^ 2 * ‖(ψ : L2d 4) x‖ ^ 2 := by
  set q := (BookProof.YangMillsHermite.coreRepPoly 4).equiv.symm ψ with hq
  have hψ : (ψ : L2d 4) = pgLp q :=
    (BookProof.YangMillsHermite.coreRepPoly 4).coe_symm ψ
  have hX : (coreX (0 : Fin 4) ψ : L2d 4) =
      pgLp ((MvPolynomial.X 0 : MvPolynomial (Fin 4) ℂ) * q) := by
    rw [coreX, LinearMap.comp_apply]
    simpa [BookProof.YangMillsHermite.mulOp_apply, hq] using
      (BookProof.YangMillsHermite.coreRepPoly 4).coe_op
        (BookProof.YangMillsHermite.mulOp (MvPolynomial.X 0)) ψ
  have hc : ∀ x : Vd 4,
      MvPolynomial.eval (fun i => ((x i : ℝ) : ℂ))
          (MvPolynomial.X 0) = ((x 0 : ℝ) : ℂ) := by
    intro x
    rw [MvPolynomial.eval_X]
  rw [hX, hψ, pgLp_norm_sq_eq_integral (MvPolynomial.X 0) (fun x => x 0) hc q]
  refine integral_congr_ae ?_
  filter_upwards [pgLp_coeFn q] with x h1
  rw [h1]

set_option maxHeartbeats 2000000 in
-- the `L²` coercions in this integral chain exceed the default budget, as elsewhere
-- in this development.
/-- The weighted integrand `c ‖ψ‖²` is integrable: it is the real part of an `L²`
inner product. -/
theorem integrable_mul_weight (p : MvPolynomial (Fin 4) ℂ) (c : Vd 4 → ℝ)
    (hc : ∀ x, MvPolynomial.eval (fun i => ((x i : ℝ) : ℂ)) p = ((c x : ℝ) : ℂ))
    (ψ : polyGaussCore (d := 4)) :
    Integrable (fun x : Vd 4 => c x * ‖(ψ : L2d 4) x‖ ^ 2) := by
  set q := (BookProof.YangMillsHermite.coreRepPoly 4).equiv.symm ψ with hq
  have hψ : (ψ : L2d 4) = pgLp q :=
    (BookProof.YangMillsHermite.coreRepPoly 4).coe_symm ψ
  have hint : Integrable (fun a : Vd 4 =>
      inner ℂ ((pgLp q : Vd 4 → ℂ) a) ((pgLp (p * q) : Vd 4 → ℂ) a)) :=
    L2.integrable_inner (pgLp q) (pgLp (p * q))
  refine (hint.re).congr ?_
  filter_upwards [pgLp_coeFn q, pgLp_coeFn (p * q)] with x h1 h2
  rw [hψ, h1, h2, RCLike.inner_apply', conj_pgFun_mul_ofReal p q c hc x]
  norm_cast

/-- The field weight `φ² |ψ|²` is integrable. -/
theorem integrable_field_weight (ψ : polyGaussCore (d := 4)) :
    Integrable (fun x : Vd 4 => (x 0) ^ 2 * ‖(ψ : L2d 4) x‖ ^ 2) :=
  integrable_mul_weight ((MvPolynomial.X 0 : MvPolynomial (Fin 4) ℂ) ^ 2)
    (fun x => (x 0) ^ 2) (by
      intro x
      rw [map_pow, MvPolynomial.eval_X]
      push_cast
      ring) ψ

/-- The gradient weight `‖k‖² φ² |ψ|²` is integrable. -/
theorem integrable_grad_weight (ψ : polyGaussCore (d := 4)) :
    Integrable (fun x : Vd 4 =>
      ((x 1) ^ 2 + (x 2) ^ 2 + (x 3) ^ 2) * (x 0) ^ 2 * ‖(ψ : L2d 4) x‖ ^ 2) :=
  integrable_mul_weight gradPoly
    (fun x => ((x 1) ^ 2 + (x 2) ^ 2 + (x 3) ^ 2) * (x 0) ^ 2) gradPoly_eval ψ

/-!

### The floor from a support condition

The composed floor can be stated with the *support* condition instead of the
quadratic-form one.
-/

set_option maxHeartbeats 2000000 in
-- the `L²` integral chain here needs more than the default budget, as above.
/-- **Gradient floor from the momentum support condition (`Q5`).** The `|k|²φ²`
half by itself: if `ψ` vanishes where `|k|² < k₀²`, then the gradient pairing
dominates `k₀² ‖φ ψ‖²`. This is the multiplier step of
[`dispersion_floor_composed_of_support`], factored out so the momentum half can
be composed with it in one statement. -/
theorem grad_floor_of_support {k₀ : ℝ} (ψ : polyGaussCore (d := 4))
    (hsupp : ∀ x : Vd 4, ((x 1) ^ 2 + (x 2) ^ 2 + (x 3) ^ 2) < k₀ ^ 2 →
      (ψ : L2d 4) x = 0) :
    k₀ ^ 2 * ‖coreX (0 : Fin 4) ψ‖ ^ 2 ≤
      (inner ℂ (ψ : L2d 4) (coreGrad ψ)).re := by
  set m : Vd 4 → ℝ := fun x => (x 1) ^ 2 + (x 2) ^ 2 + (x 3) ^ 2 with hm_def
  have hgint : Integrable (fun x : Vd 4 => m x * ((x 0) ^ 2 * ‖(ψ : L2d 4) x‖ ^ 2)) :=
    (integrable_grad_weight ψ).congr (Filter.Eventually.of_forall fun x => by
      rw [hm_def]
      ring)
  have hmono : ∫ x : Vd 4, k₀ ^ 2 * ((x 0) ^ 2 * ‖(ψ : L2d 4) x‖ ^ 2) ≤
      ∫ x : Vd 4, m x * ((x 0) ^ 2 * ‖(ψ : L2d 4) x‖ ^ 2) := by
    refine integral_mono_ae ((integrable_field_weight ψ).const_mul (k₀ ^ 2)) hgint ?_
    filter_upwards with x
    by_cases hx : m x < k₀ ^ 2
    · rw [hsupp x (by rw [hm_def] at hx; exact hx)]
      simp
    · have hmk : k₀ ^ 2 ≤ m x := le_of_not_gt hx
      exact mul_le_mul_of_nonneg_right hmk (by positivity)
  have hleft : k₀ ^ 2 * ‖coreX (0 : Fin 4) ψ‖ ^ 2 =
      ∫ x : Vd 4, k₀ ^ 2 * ((x 0) ^ 2 * ‖(ψ : L2d 4) x‖ ^ 2) := by
    rw [coreX_zero_norm_sq_eq_integral ψ, ← integral_const_mul]
  have hright : (inner ℂ (ψ : L2d 4) (coreGrad ψ)).re =
      ∫ x : Vd 4, m x * ((x 0) ^ 2 * ‖(ψ : L2d 4) x‖ ^ 2) := by
    rw [coreGrad_inner_eq_integral ψ]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    rw [hm_def]
    ring
  rw [hleft, hright]
  exact hmono

set_option maxHeartbeats 2000000 in
-- the `L²` integral chain here needs more than the default budget, as above.
/-- **Composed 4-D dispersion floor from the Fourier support condition (`Q5`).**
The floor now has the *support* hypothesis rather than the quadratic-form one: if
`ψ` vanishes wherever `‖k‖ < k₀`, then
`½⟨ψ, (p_φ² + |k|² φ²) ψ⟩ ≥ (k₀/2)‖ψ‖²`.

The multiplier step is [`multiplier_floor_weighted_of_le`] applied to the identified
weighted integral ([`coreGrad_inner_eq_integral`], [`coreX_zero_norm_sq_eq_integral`]):
the support condition dominates `‖k‖²` by `k₀²` pointwise against `φ²|ψ|²`, which is
exactly the multiplier inequality the raw composed floor assumed. No momentum lattice,
window or Krylov rank enters. -/
theorem dispersion_floor_composed_of_support {k₀ : ℝ} (hk₀ : 0 ≤ k₀)
    (ψ : polyGaussCore (d := 4))
    (hsupp : ∀ x : Vd 4, ((x 1) ^ 2 + (x 2) ^ 2 + (x 3) ^ 2) < k₀ ^ 2 →
      (ψ : L2d 4) x = 0) :
    (k₀ / 2) * ‖(ψ : L2d 4)‖ ^ 2 ≤
      (1 / 2) * (‖coreP (0 : Fin 4) ψ‖ ^ 2 +
        (inner ℂ (ψ : L2d 4) (coreGrad ψ)).re) := by
  exact dispersion_floor_composed hk₀ ψ (grad_floor_of_support ψ hsupp)

/-!

### The momentum half of the floor

`dispersion_floor_composed_of_support` derives the `|k|²φ²` half of the floor from
the support condition `‖k‖ ≥ k₀`. The other half, the kinetic term, has the same
shape with position and momentum exchanged: a support condition on the Fourier
transform makes the gradient norm dominate `k₀² ‖ψ‖²`. Plancherel carries `‖f‖²`
to `‖𝓕 f‖²`, `fourier_grad_sq_identity` turns the symbol back into a directional
derivative, and summing `⟪ξ, b m⟫²` over an orthonormal basis recovers `‖ξ‖²`.
-/

-- the Plancherel/symbol chain over an orthonormal basis needs more than the
-- default budget
/-- **Momentum half of the dispersion floor (`Q5`).** If the Fourier transform of
`f` vanishes below `k₀`, then `k₀² ‖f‖²` is dominated by the gradient norm taken
over an orthonormal basis: `k₀² ∫ ‖f‖² ≤ ∑_m ∫ ‖∂_{b m} f‖²`.

This is [`momentum_floor_of_support`] with position and momentum exchanged: the
same support condition that bounds `|k|² φ²` below by `k₀² φ²` bounds the kinetic
symbol `(2π⟪ξ, b m⟫)²` below by `k₀²` on the support. -/
theorem momentum_floor_of_fourier_support {k₀ : ℝ} (hk₀ : 0 ≤ k₀) {ι : Type*}
    [Fintype ι] (b : OrthonormalBasis ι ℝ V) (f : 𝓢(V, ℂ))
    (hsupp : ∀ ξ : V, ‖ξ‖ < k₀ → 𝓕 (f : V → ℂ) ξ = 0) :
    k₀ ^ 2 * ∫ x, ‖f x‖ ^ 2 ≤ ∑ m, ∫ x, ‖(∂_{b m} f : 𝓢(V, ℂ)) x‖ ^ 2 := by
  set g : V → ℂ := 𝓕 (f : V → ℂ) with hg
  have hint : Integrable (fun x : V => ‖g x‖ ^ 2) := integrable_norm_sq_schwartz (𝓕 f)
  -- Plancherel plus the symbol identity: one basis direction
  have hterm : ∀ m : ι, ∫ x, ‖(∂_{b m} f : 𝓢(V, ℂ)) x‖ ^ 2 =
      (2 * Real.pi) ^ 2 * ∫ ξ, (inner ℝ ξ (b m)) ^ 2 * ‖g ξ‖ ^ 2 := by
    intro m
    calc ∫ x, ‖(∂_{b m} f : 𝓢(V, ℂ)) x‖ ^ 2
        = ∫ ξ, ‖(𝓕 ((∂_{b m} f : 𝓢(V, ℂ)) : V → ℂ)) ξ‖ ^ 2 :=
          (SchwartzMap.integral_norm_sq_fourier (f := (∂_{b m} f : 𝓢(V, ℂ)))).symm
      _ = ∫ ξ, (2 * Real.pi * inner ℝ ξ (b m)) ^ 2 * ‖g ξ‖ ^ 2 :=
          integral_congr_ae (Filter.Eventually.of_forall fun ξ => by
            simpa [hg] using fourier_grad_sq_identity f (b m) ξ)
      _ = (2 * Real.pi) ^ 2 * ∫ ξ, (inner ℝ ξ (b m)) ^ 2 * ‖g ξ‖ ^ 2 := by
          rw [← integral_const_mul]
          refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
          ring
  -- each symbol term is integrable: it is the squared norm of a Schwartz transform
  have hterm_int : ∀ m : ι, Integrable (fun ξ : V =>
      (inner ℝ ξ (b m)) ^ 2 * ‖g ξ‖ ^ 2) := by
    intro m
    set hF : 𝓢(V, ℂ) := 𝓕 (∂_{b m} f : 𝓢(V, ℂ)) with hFdef
    have hbase : Integrable (fun ξ : V => ‖(hF : V → ℂ) ξ‖ ^ 2) :=
      integrable_norm_sq_schwartz hF
    have hpt : ∀ ξ : V, ((2 * Real.pi) ^ 2)⁻¹ * ‖(hF : V → ℂ) ξ‖ ^ 2 =
        (inner ℝ ξ (b m)) ^ 2 * ‖g ξ‖ ^ 2 := by
      intro ξ
      rw [hFdef, SchwartzMap.fourier_coe]
      have hid : ‖(𝓕 ((∂_{b m} f : 𝓢(V, ℂ)) : V → ℂ)) ξ‖ ^ 2 =
          (2 * Real.pi * inner ℝ ξ (b m)) ^ 2 * ‖g ξ‖ ^ 2 := by
        simpa [← hg] using fourier_grad_sq_identity f (b m) ξ
      rw [hid]
      rw [show (2 * Real.pi * inner ℝ ξ (b m)) ^ 2 * ‖g ξ‖ ^ 2 =
          (2 * Real.pi) ^ 2 * ((inner ℝ ξ (b m)) ^ 2 * ‖g ξ‖ ^ 2) by ring]
      rw [← mul_assoc, inv_mul_cancel₀ (by positivity : (2 * Real.pi) ^ 2 ≠ 0), one_mul]
    exact (hbase.const_mul ((2 * Real.pi) ^ 2)⁻¹).congr (Filter.Eventually.of_forall hpt)
  -- summing the symbol over an orthonormal basis recovers `‖ξ‖²`
  have hinner : ∀ ξ : V, ∑ m : ι, (inner ℝ ξ (b m)) ^ 2 = ‖ξ‖ ^ 2 := by
    intro ξ
    calc ∑ m : ι, (inner ℝ ξ (b m)) ^ 2
        = ∑ m : ι, inner ℝ ξ (b m) * inner ℝ (b m) ξ := by
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [real_inner_comm (b m) ξ]
          ring
      _ = inner ℝ ξ ξ := OrthonormalBasis.sum_inner_mul_inner b ξ ξ
      _ = ‖ξ‖ ^ 2 := real_inner_self_eq_norm_sq ξ
  have hsum : ∑ m : ι, ∫ ξ, (inner ℝ ξ (b m)) ^ 2 * ‖g ξ‖ ^ 2 =
      ∫ ξ, ‖ξ‖ ^ 2 * ‖g ξ‖ ^ 2 := by
    rw [← integral_finset_sum Finset.univ (fun m _ => hterm_int m)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
    change (∑ m : ι, inner ℝ ξ (b m) ^ 2 * ‖g ξ‖ ^ 2) = ‖ξ‖ ^ 2 * ‖g ξ‖ ^ 2
    rw [← Finset.sum_mul, hinner]
  -- the support condition makes the gradient weight dominate `k₀² ‖g‖²`
  have hweight : k₀ ^ 2 * ∫ ξ, ‖g ξ‖ ^ 2 ≤ ∫ ξ, ‖ξ‖ ^ 2 * ‖g ξ‖ ^ 2 := by
    have hright : Integrable (fun ξ : V => ‖ξ‖ ^ 2 * ‖g ξ‖ ^ 2) := by
      refine (integrable_finset_sum Finset.univ (fun m _ => hterm_int m)).congr
        (Filter.Eventually.of_forall fun ξ => ?_)
      change (∑ m : ι, inner ℝ ξ (b m) ^ 2 * ‖g ξ‖ ^ 2) = ‖ξ‖ ^ 2 * ‖g ξ‖ ^ 2
      rw [← Finset.sum_mul, hinner]
    rw [← integral_const_mul]
    refine integral_mono_ae (hint.const_mul (k₀ ^ 2)) hright ?_
    filter_upwards with ξ
    by_cases hξ : ‖ξ‖ < k₀
    · rw [hsupp ξ hξ]
      norm_num
    · have hk : k₀ ≤ ‖ξ‖ := le_of_not_gt hξ
      have hsq : k₀ ^ 2 ≤ ‖ξ‖ ^ 2 := by nlinarith [norm_nonneg ξ, hk]
      have hw : 0 ≤ ‖g ξ‖ ^ 2 := by positivity
      nlinarith [hsq, hw]
  have hbig : (1 : ℝ) ≤ (2 * Real.pi) ^ 2 := by nlinarith [Real.pi_gt_three]
  rw [← SchwartzMap.integral_norm_sq_fourier (f := f)]
  calc k₀ ^ 2 * ∫ ξ, ‖g ξ‖ ^ 2
      ≤ ∫ ξ, ‖ξ‖ ^ 2 * ‖g ξ‖ ^ 2 := hweight
    _ ≤ (2 * Real.pi) ^ 2 * ∫ ξ, ‖ξ‖ ^ 2 * ‖g ξ‖ ^ 2 := by
        have hnn : 0 ≤ ∫ ξ, ‖ξ‖ ^ 2 * ‖g ξ‖ ^ 2 :=
          integral_nonneg fun ξ => by positivity
        nlinarith [hbig, hnn]
    _ = ∑ m : ι, ∫ x, ‖(∂_{b m} f : 𝓢(V, ℂ)) x‖ ^ 2 := by
        rw [← hsum, Finset.mul_sum]
        exact Finset.sum_congr rfl (fun m _ => (hterm m).symm)

/-!

### Instantiating the floor at a declared momentum radius

`dispersion_floor_composed_of_support` takes the support radius `k₀` and the
floor constant to be the *same* number. A numerical record states the radius at
which a cell's state is supported and, separately, the floor constant it claims;
the two need not coincide, because a state supported above `k₁` also lies above
every `k₀ ≤ k₁`. `dispersion_floor_composed_of_support_mono` is that weakening,
so a cell's declared `k₀` only has to be bounded by its window radius.

The sweep record `docs/fixtures/phi4_momentum_sirk_sweep.json` now states that
radius per cell, but as an **effective** one: its seeds are Gaussians, so every
positive radius carries weight and no exact support condition holds. The record
can therefore only instantiate the leakage form below
(`dispersion_floor_composed_of_support_leakage`), which takes the radius and the
mass fraction its ball carries; the exact statement here remains the `δ = 0`
limit, and `dispersion_floor_composed_of_support_zero` remains the vacuous `k₀ =
0` reading of a record with no radius at all.
-/

/-- **Weakening the floor in its radius.** If the state is supported above
radius `k₁`, the floor holds at every `k₀ ≤ k₁`. This is the interface a cell
record uses when it declares a window radius and a smaller floor constant. -/
theorem dispersion_floor_composed_of_support_mono {k₀ k₁ : ℝ} (hk₀ : 0 ≤ k₀)
    (hle : k₀ ≤ k₁) (ψ : polyGaussCore (d := 4))
    (hsupp : ∀ x : Vd 4, ((x 1) ^ 2 + (x 2) ^ 2 + (x 3) ^ 2) < k₁ ^ 2 →
      (ψ : L2d 4) x = 0) :
    (k₀ / 2) * ‖(ψ : L2d 4)‖ ^ 2 ≤
      (1 / 2) * (‖coreP (0 : Fin 4) ψ‖ ^ 2 +
        (inner ℂ (ψ : L2d 4) (coreGrad ψ)).re) := by
  have hsq : k₀ ^ 2 ≤ k₁ ^ 2 := by
    simpa [pow_two] using mul_self_le_mul_self hk₀ hle
  exact dispersion_floor_composed_of_support hk₀ ψ fun x hx =>
    hsupp x (lt_of_lt_of_le hx hsq)

/-- **The vacuous `k₀ = 0` instantiation.** With no momentum support assumed, the
floor reduces to the nonnegativity of the quadratic form — what a record that
states no radius (such as the SIRK sweep, which sweeps Hermite cutoffs and
Krylov ranks) actually encodes. -/
theorem dispersion_floor_composed_of_support_zero (ψ : polyGaussCore (d := 4)) :
    0 ≤ (1 / 2) * (‖coreP (0 : Fin 4) ψ‖ ^ 2 +
      (inner ℂ (ψ : L2d 4) (coreGrad ψ)).re) := by
  have hempty : ∀ x : Vd 4,
      ((x 1) ^ 2 + (x 2) ^ 2 + (x 3) ^ 2) < (0 : ℝ) ^ 2 → (ψ : L2d 4) x = 0 := by
    intro x hx
    exfalso
    nlinarith [sq_nonneg (x 1), sq_nonneg (x 2), sq_nonneg (x 3)]
  have h := dispersion_floor_composed_of_support (le_refl (0 : ℝ)) ψ hempty
  simpa using h

/-!

### The floor at a recorded support radius with ball-mass leakage

The sweep's seeds are Gaussians, so **no** positive radius has an exactly
vanishing momentum ball: the exact-support floor above is not instantiated by
the record. What the record does state is an effective pair — a radius and the
mass fraction its ball carries. Below, the multiplier step is proved with that
fraction as an explicit leakage term, which is what turns the pair into a floor.
-/

set_option maxHeartbeats 2000000 in
-- the set-integral split and the `L²` identification need more than the default
-- budget.
/-- **Multiplier floor from a ball mass fraction.** If the ball `{m < k₀²}`
carries at most the fraction `δ` of the weight `A ≥ 0`, then `m` dominates
`k₀² (1 − δ)` under that weight:
`k₀² (1 − δ) ∫ A ≤ ∫ m A`.

This is the leakage form of [`multiplier_floor_weighted_of_le`]: the exact
support condition is the `δ = 0` case, and a recorded Gaussian seed supplies a
positive `δ` instead. -/
theorem multiplier_floor_of_ball_mass {k₀ δ : ℝ}
    {A : V → ℝ} (hA : ∀ x, 0 ≤ A x) (hAint : Integrable A)
    {m : V → ℝ} (hm : ∀ x, 0 ≤ m x) (hmm : Measurable m)
    (hmAint : Integrable (fun x => m x * A x))
    (hleak : ∫ x in {x : V | m x < k₀ ^ 2}, A x ≤ δ * ∫ x : V, A x) :
    k₀ ^ 2 * (1 - δ) * (∫ x : V, A x) ≤ ∫ x : V, m x * A x := by
  set s : Set V := {x | m x < k₀ ^ 2} with hs
  have hms : MeasurableSet s := hs ▸ measurableSet_lt hmm measurable_const
  have hsplit : (∫ x in s, m x * A x) + (∫ x in sᶜ, m x * A x) = (∫ x : V, m x * A x) :=
    integral_add_compl hms hmAint
  have hsplitA : (∫ x in s, A x) + (∫ x in sᶜ, A x) = (∫ x : V, A x) :=
    integral_add_compl hms hAint
  have hnonneg_s : 0 ≤ ∫ x in s, m x * A x := integral_nonneg fun x =>
    mul_nonneg (hm x) (hA x)
  have hcompl : ∫ x in sᶜ, k₀ ^ 2 * A x ≤ ∫ x in sᶜ, m x * A x := by
    refine setIntegral_mono_on ?_ ?_ hms.compl ?_
    · exact (hAint.const_mul (k₀ ^ 2)).integrableOn
    · exact hmAint.integrableOn
    · intro x hx
      have hmk : k₀ ^ 2 ≤ m x := by
        have : ¬ m x < k₀ ^ 2 := by simpa [hs] using hx
        exact le_of_not_gt this
      exact mul_le_mul_of_nonneg_right hmk (hA x)
  have hconst : ∫ x in sᶜ, k₀ ^ 2 * A x = k₀ ^ 2 * ∫ x in sᶜ, A x :=
    integral_const_mul _ _
  have htotal : 0 ≤ ∫ x : V, A x := integral_nonneg hA
  have hmain : k₀ ^ 2 * (∫ x in sᶜ, A x) ≤ ∫ x in sᶜ, m x * A x := by
    rw [← hconst]
    exact hcompl
  have hcomplA : ∫ x in sᶜ, A x = (∫ x : V, A x) - ∫ x in s, A x := by
    rw [eq_sub_iff_add_eq, add_comm]
    exact hsplitA
  have hleak' : ∫ x in s, A x ≤ δ * (∫ x : V, A x) := hleak
  have hcomplA' : (1 - δ) * (∫ x : V, A x) ≤ ∫ x in sᶜ, A x := by
    have hexp : (1 - δ) * (∫ x : V, A x) = (∫ x : V, A x) - δ * (∫ x : V, A x) := by ring
    calc (1 - δ) * (∫ x : V, A x)
        = (∫ x : V, A x) - δ * (∫ x : V, A x) := hexp
      _ ≤ (∫ x : V, A x) - ∫ x in s, A x := sub_le_sub_left hleak' (∫ x : V, A x)
      _ = ∫ x in sᶜ, A x := hcomplA.symm
  have hstep : k₀ ^ 2 * ((1 - δ) * (∫ x : V, A x)) ≤ k₀ ^ 2 * (∫ x in sᶜ, A x) :=
    mul_le_mul_of_nonneg_left hcomplA' (sq_nonneg k₀)
  have hlast : ∫ x in sᶜ, m x * A x ≤ ∫ x : V, m x * A x :=
    setIntegral_le_integral hmAint
      (Filter.Eventually.of_forall fun x => mul_nonneg (hm x) (hA x))
  calc k₀ ^ 2 * (1 - δ) * (∫ x : V, A x)
      = k₀ ^ 2 * ((1 - δ) * (∫ x : V, A x)) := by ring
    _ ≤ k₀ ^ 2 * (∫ x in sᶜ, A x) := hstep
    _ ≤ ∫ x in sᶜ, m x * A x := hmain
    _ ≤ ∫ x : V, m x * A x := hlast

set_option maxHeartbeats 4000000 in
-- the leakage split plus the oscillator bound exceeds the default budget.
/-- **Composed floor at a recorded support radius and ball mass (`Q5`).** If the
momentum ball `‖k‖ < k₀` carries at most the fraction `δ` of the field weight
`φ²‖ψ‖²`, then
`(k₀ √(1−δ) / 2) ‖ψ‖² ≤ ½(‖p_φ ψ‖² + ⟨ψ, |k|²φ²ψ⟩)`.

This is the shape the sweep record instantiates: it stores a radius and the
ball mass at that radius (`momentum_support`), not an exact support condition.
With `δ = 0` it reduces to [`dispersion_floor_composed_of_support`]. -/
theorem dispersion_floor_composed_of_support_leakage {k₀ δ : ℝ} (hk₀ : 0 < k₀)
    (hδ1 : δ < 1) (ψ : polyGaussCore (d := 4))
    (hleak : ∫ x in {x : Vd 4 | ((x 1) ^ 2 + (x 2) ^ 2 + (x 3) ^ 2) < k₀ ^ 2},
        (x 0) ^ 2 * ‖(ψ : L2d 4) x‖ ^ 2 ≤
      δ * ∫ x : Vd 4, (x 0) ^ 2 * ‖(ψ : L2d 4) x‖ ^ 2) :
    ((k₀ * Real.sqrt (1 - δ)) / 2) * ‖(ψ : L2d 4)‖ ^ 2 ≤
      (1 / 2) * (‖coreP (0 : Fin 4) ψ‖ ^ 2 +
        (inner ℂ (ψ : L2d 4) (coreGrad ψ)).re) := by
  set m : Vd 4 → ℝ := fun x => (x 1) ^ 2 + (x 2) ^ 2 + (x 3) ^ 2 with hm_def
  set A : Vd 4 → ℝ := fun x => (x 0) ^ 2 * ‖(ψ : L2d 4) x‖ ^ 2 with hA_def
  have hAint : Integrable A := by
    rw [hA_def]
    exact integrable_field_weight ψ
  have hmAint : Integrable (fun x => m x * A x) := by
    rw [hA_def, hm_def]
    exact (integrable_grad_weight ψ).congr (Filter.Eventually.of_forall fun x => by ring)
  have hmm : Measurable m := by
    rw [hm_def]
    fun_prop
  have hA : ∀ x : Vd 4, 0 ≤ A x := by
    intro x
    rw [hA_def]
    positivity
  have hm : ∀ x : Vd 4, 0 ≤ m x := by
    intro x
    rw [hm_def]
    positivity
  have hleak' : ∫ x in {x : Vd 4 | m x < k₀ ^ 2}, A x ≤ δ * ∫ x, A x := hleak
  have hintA : ∫ x : Vd 4, A x = ‖coreX (0 : Fin 4) ψ‖ ^ 2 := by
    rw [hA_def, coreX_zero_norm_sq_eq_integral ψ]
  have hintMA : ∫ x : Vd 4, m x * A x =
      (inner ℂ (ψ : L2d 4) (coreGrad ψ)).re := by
    rw [hm_def, hA_def, coreGrad_inner_eq_integral ψ]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    ring
  have hgrad : k₀ ^ 2 * (1 - δ) * ‖coreX (0 : Fin 4) ψ‖ ^ 2 ≤
      (inner ℂ (ψ : L2d 4) (coreGrad ψ)).re := by
    have h := multiplier_floor_of_ball_mass hA hAint hm hmm hmAint hleak'
    rwa [hintA, hintMA] at h
  have hαpos : 0 < k₀ * Real.sqrt (1 - δ) :=
    mul_pos hk₀ (Real.sqrt_pos.2 (by linarith))
  have hα := harmonic_lower_bound (d := 4) 0 (α := k₀ * Real.sqrt (1 - δ)) hαpos ψ
  have hsq : (k₀ * Real.sqrt (1 - δ)) ^ 2 = k₀ ^ 2 * (1 - δ) := by
    rw [mul_pow, Real.sq_sqrt (by linarith)]
  have hX : (k₀ * Real.sqrt (1 - δ)) ^ 2 * ‖coreX (0 : Fin 4) ψ‖ ^ 2 ≤
      (inner ℂ (ψ : L2d 4) (coreGrad ψ)).re := by
    rw [hsq]
    exact hgrad
  have hP : 0 ≤ ‖coreP (0 : Fin 4) ψ‖ ^ 2 := sq_nonneg _
  nlinarith [hα, hX, hP]

/-- **Both halves of the floor in one statement (`Q5`).** With the momentum
support condition on the Fourier side (`k₀²‖ψ‖² ≤ ‖p_φ ψ‖²`, the derived
momentum half) and the multiplier support condition on the core
(`‖k‖ < k₀ ⇒ ψ = 0`, the derived field half), the physical quadratic form
dominates the same `k₀` on both weights:
`k₀²(‖ψ‖² + ‖φψ‖²) ≤ ‖p_φψ‖² + ⟨ψ, |k|²φ²ψ⟩`.

The left side is `k₀²` times the two weights the floor carries, so this is the
single composition of [`momentum_floor_of_fourier_support`] with
[`grad_floor_of_support`]; each hypothesis is used for its own half. -/
theorem dispersion_floor_of_momentum_and_field_support {k₀ : ℝ}
    (ψ : polyGaussCore (d := 4))
    (hfield : ∀ x : Vd 4, ((x 1) ^ 2 + (x 2) ^ 2 + (x 3) ^ 2) < k₀ ^ 2 →
      (ψ : L2d 4) x = 0)
    (hmom : k₀ ^ 2 * ‖(ψ : L2d 4)‖ ^ 2 ≤ ‖coreP (0 : Fin 4) ψ‖ ^ 2) :
    k₀ ^ 2 * (‖(ψ : L2d 4)‖ ^ 2 + ‖coreX (0 : Fin 4) ψ‖ ^ 2) ≤
      ‖coreP (0 : Fin 4) ψ‖ ^ 2 +
        (inner ℂ (ψ : L2d 4) (coreGrad ψ)).re := by
  have hgrad := grad_floor_of_support ψ hfield
  nlinarith [hmom, hgrad]

set_option maxHeartbeats 2000000 in
-- `L²` coercion and Fin 3 integral sum rewrites exceed the default heartbeat limit.
/-- **Exact gradient quadratic form equals the sum of component `momContGrad` norms.**
Identifies `⟨ψ, |k|² φ² ψ⟩.re` on `polyGaussCore` with `∑ r : Fin 3, ‖momContGrad r ψ‖²`. -/
theorem coreGrad_inner_eq_sum_momContGrad_norm_sq (ψ : polyGaussCore (d := 4)) :
    (inner ℂ (ψ : L2d 4) (coreGrad ψ)).re = ∑ r : Fin 3, ‖momContGrad r ψ‖ ^ 2 := by
  set q := (BookProof.YangMillsHermite.coreRepPoly 4).equiv.symm ψ with hq
  have hψ : (ψ : L2d 4) = pgLp q :=
    (BookProof.YangMillsHermite.coreRepPoly 4).coe_symm ψ
  have hterm : ∀ r : Fin 3,
      ‖momContGrad r ψ‖ ^ 2 =
        ∫ x : Vd 4, (x r.succ * x 0) ^ 2 * ‖pgFun q x‖ ^ 2 := fun r => by
    have hr : momContGrad r ψ =
        pgLp ((MvPolynomial.X r.succ * MvPolynomial.X 0) * q) := by
      simpa [momContGrad, BookProof.YangMillsHermite.mulOp_apply, hq] using
        (BookProof.YangMillsHermite.coreRepPoly 4).coe_op
          (BookProof.YangMillsHermite.mulOp
            (MvPolynomial.X r.succ * MvPolynomial.X 0)) ψ
    have hc : ∀ x : Vd 4,
        MvPolynomial.eval (fun i => ((x i : ℝ) : ℂ))
          (MvPolynomial.X r.succ * MvPolynomial.X 0) =
            ((x r.succ * x 0 : ℝ) : ℂ) := fun x => by
      rw [map_mul, MvPolynomial.eval_X, MvPolynomial.eval_X]
      push_cast
      ring
    rw [hr, pgLp_norm_sq_eq_integral _ (fun x => x r.succ * x 0) hc q]
  have hint : ∀ r : Fin 3,
      Integrable (fun x : Vd 4 => (x r.succ * x 0) ^ 2 * ‖pgFun q x‖ ^ 2) := fun r => by
    have hc : ∀ x : Vd 4,
        MvPolynomial.eval (fun i => ((x i : ℝ) : ℂ))
          ((MvPolynomial.X r.succ * MvPolynomial.X 0) ^ 2) =
            (((x r.succ * x 0) ^ 2 : ℝ) : ℂ) := fun x => by
      rw [map_pow, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_X]
      push_cast
      ring
    refine (integrable_mul_weight ((MvPolynomial.X r.succ * MvPolynomial.X 0) ^ 2)
      (fun x => (x r.succ * x 0) ^ 2) hc ψ).congr ?_
    filter_upwards [pgLp_coeFn q] with x hx
    rw [hψ, hx]
  have hL : (inner ℂ (ψ : L2d 4) (coreGrad ψ)).re =
      ∫ x : Vd 4, ((x 1) ^ 2 + (x 2) ^ 2 + (x 3) ^ 2) * (x 0) ^ 2 *
        ‖pgFun q x‖ ^ 2 := by
    have hc : (coreGrad ψ : L2d 4) = pgLp (gradPoly * q) := by
      simpa [coreGrad, gradPoly, kSqPoly, BookProof.YangMillsHermite.mulOp_apply, hq] using
        (BookProof.YangMillsHermite.coreRepPoly 4).coe_op
          (BookProof.YangMillsHermite.mulOp gradPoly) ψ
    rw [hψ, hc, pgLp_inner_eq_integral gradPoly
      (fun x => ((x 1) ^ 2 + (x 2) ^ 2 + (x 3) ^ 2) * (x 0) ^ 2) gradPoly_eval q]
  rw [hL]
  simp_rw [hterm]
  rw [← integral_finset_sum Finset.univ (fun r _ => hint r)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  dsimp only
  rw [Fin.sum_univ_three]
  change ((x 1) ^ 2 + (x 2) ^ 2 + (x 3) ^ 2) * (x 0) ^ 2 * ‖pgFun q x‖ ^ 2 =
    (x 1 * x 0) ^ 2 * ‖pgFun q x‖ ^ 2 + (x 2 * x 0) ^ 2 * ‖pgFun q x‖ ^ 2 +
      (x 3 * x 0) ^ 2 * ‖pgFun q x‖ ^ 2
  ring

set_option maxHeartbeats 2000000 in
-- Combines the ball-mass leakage multiplier inequality with `dispersion_wall_combined_floor`.
/-- **Ball-mass composition with `dispersion_wall_combined_floor`.**  If at most the
fraction `δ ∈ [0, 1)` of the field-weighted mass `∫ φ² |ψ|²` lies in `{‖k‖ < k₀}`, then
with `k₂ = k₀² (1 − δ)` the inner Hamiltonian of `momContModel p` obeys the combined
momentum-and-wall floor. -/
theorem dispersion_wall_floor_of_ball_mass (p : Parameters) {k₀ δ α : ℝ}
    (hk₀ : 0 ≤ k₀) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hα : 0 < α)
    (ψ : polyGaussCore (d := 4))
    (hleak : ∫ x in {x : Vd 4 | ((x 1) ^ 2 + (x 2) ^ 2 + (x 3) ^ 2) < k₀ ^ 2},
        (x 0) ^ 2 * ‖(ψ : L2d 4) x‖ ^ 2 ≤
      δ * ∫ x : Vd 4, (x 0) ^ 2 * ‖(ψ : L2d 4) x‖ ^ 2) :
    (α / 2 + p.coupling * p.vev ^ 4 / 4 -
        (p.coupling / 4) *
          (p.vev ^ 2 + (α ^ 2 - k₀ ^ 2 * (1 - δ)) / p.coupling) ^ 2) *
        ‖(ψ : L2d 4)‖ ^ 2 ≤
      (inner ℂ (ψ : L2d 4) (Model.innerHam (momContModel p) ψ)).re := by
  let A : Vd 4 → ℝ := fun x => (x 0) ^ 2 * ‖(ψ : L2d 4) x‖ ^ 2
  let m : Vd 4 → ℝ := fun x => (x 1) ^ 2 + (x 2) ^ 2 + (x 3) ^ 2
  have hA : ∀ x, 0 ≤ A x := fun x => mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hm : ∀ x, 0 ≤ m x := fun x => by positivity
  have hmm : Measurable m := by fun_prop
  have hmAint : Integrable (fun x => m x * A x) :=
    (integrable_grad_weight ψ).congr (Filter.Eventually.of_forall fun _ => mul_assoc _ _ _)
  have hmult := multiplier_floor_of_ball_mass hA (integrable_field_weight ψ)
    hm hmm hmAint hleak
  have hintA : ∫ x : Vd 4, A x = ‖coreX (0 : Fin 4) ψ‖ ^ 2 :=
    (coreX_zero_norm_sq_eq_integral ψ).symm
  have hintMA : ∫ x : Vd 4, m x * A x = (inner ℂ (ψ : L2d 4) (coreGrad ψ)).re := by
    simpa [m, A, mul_assoc] using (coreGrad_inner_eq_integral ψ).symm
  rw [hintA, hintMA, coreGrad_inner_eq_sum_momContGrad_norm_sq] at hmult
  have hgrad : (1 / 2) * (k₀ ^ 2 * (1 - δ)) * ‖coreX 0 ψ‖ ^ 2 ≤
      (1 / 2) * ∑ r : Fin 3, ‖momContGrad r ψ‖ ^ 2 := by
    have hk2 : 0 ≤ k₀ ^ 2 := sq_nonneg k₀
    nlinarith [hmult]
  have hk2nn : 0 ≤ k₀ ^ 2 * (1 - δ) := mul_nonneg (sq_nonneg k₀) (sub_nonneg.mpr hδ1)
  have _ := hk₀
  have _ := hδ0
  exact dispersion_wall_combined_floor p hk2nn hα ψ hgrad

set_option maxHeartbeats 2000000 in
-- Combines the ball-mass leakage multiplier inequality with `dispersion_wall_single_well`.
/-- **Single-well ball-mass composition.**  When the effective momentum floor
`k₂ = k₀² (1 − δ)` exceeds `λ v²`, the inner Hamiltonian of `momContModel p` has the
single-well floor `√(k₀²(1 − δ) − λv²)/2 + λv⁴/4`. -/
theorem dispersion_wall_single_well_of_ball_mass (p : Parameters) {k₀ δ : ℝ}
    (hδ1 : δ ≤ 1) (hk : p.coupling * p.vev ^ 2 < k₀ ^ 2 * (1 - δ))
    (ψ : polyGaussCore (d := 4))
    (hleak : ∫ x in {x : Vd 4 | ((x 1) ^ 2 + (x 2) ^ 2 + (x 3) ^ 2) < k₀ ^ 2},
        (x 0) ^ 2 * ‖(ψ : L2d 4) x‖ ^ 2 ≤
      δ * ∫ x : Vd 4, (x 0) ^ 2 * ‖(ψ : L2d 4) x‖ ^ 2) :
    (Real.sqrt (k₀ ^ 2 * (1 - δ) - p.coupling * p.vev ^ 2) / 2 +
        p.coupling * p.vev ^ 4 / 4) * ‖(ψ : L2d 4)‖ ^ 2 ≤
      (inner ℂ (ψ : L2d 4) (Model.innerHam (momContModel p) ψ)).re := by
  let A : Vd 4 → ℝ := fun x => (x 0) ^ 2 * ‖(ψ : L2d 4) x‖ ^ 2
  let m : Vd 4 → ℝ := fun x => (x 1) ^ 2 + (x 2) ^ 2 + (x 3) ^ 2
  have hA : ∀ x, 0 ≤ A x := fun x => mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hm : ∀ x, 0 ≤ m x := fun x => by positivity
  have hmm : Measurable m := by fun_prop
  have hmAint : Integrable (fun x => m x * A x) :=
    (integrable_grad_weight ψ).congr (Filter.Eventually.of_forall fun _ => mul_assoc _ _ _)
  have hmult := multiplier_floor_of_ball_mass hA (integrable_field_weight ψ)
    hm hmm hmAint hleak
  have hintA : ∫ x : Vd 4, A x = ‖coreX (0 : Fin 4) ψ‖ ^ 2 :=
    (coreX_zero_norm_sq_eq_integral ψ).symm
  have hintMA : ∫ x : Vd 4, m x * A x = (inner ℂ (ψ : L2d 4) (coreGrad ψ)).re := by
    simpa [m, A, mul_assoc] using (coreGrad_inner_eq_integral ψ).symm
  rw [hintA, hintMA, coreGrad_inner_eq_sum_momContGrad_norm_sq] at hmult
  have hgrad : (1 / 2) * (k₀ ^ 2 * (1 - δ)) * ‖coreX 0 ψ‖ ^ 2 ≤
      (1 / 2) * ∑ r : Fin 3, ‖momContGrad r ψ‖ ^ 2 := by
    nlinarith [hmult]
  have _ := hδ1
  exact dispersion_wall_single_well p hk ψ hgrad

end

end BookProof.Phi4
