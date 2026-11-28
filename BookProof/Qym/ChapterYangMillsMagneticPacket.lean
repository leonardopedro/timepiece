import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Tactic
import BookProof.ChapterNsAdvectionConvolution

/-! # Mixed SU(2) magnetic packet in the continuous Weyl-gauge form

Use the positive magnetic square and the Fourier convention exp(-2π i k·x).
The three amplitudes multiply the profiles f₁, f₂, x₁ f₃ described in softmodes.md.
The integrals below are the separated longitudinal Fourier integrals after the curl
Wronskian cancels. The two transverse Gaussian integrals supply the factor 1/3.
The Mehler amplitude measure is the product of three standard normals.
These packet identities precede the residual Gauss reduction.
-/

namespace BookProof.YangMillsMagneticPacket

open MeasureTheory Complex
open scoped Real

/-- Signed, cubic part of the positive half square in the chosen colour block. -/
theorem magnetic_square (dv dw u v w X Y Z g : ℝ) :
    ((Y * dv - g * X * Z * u * w)^2 + (Z * dw + g * X * Y * u * v)^2) / 2 =
      ((Y * dv)^2 + (Z * dw)^2) / 2 + g * X * Y * Z * u * (v * dw - w * dv) +
        ((g * X * Z * u * w)^2 + (g * X * Y * u * v)^2) / 2 := by ring

/-- Along x₁, the third profile is x₁ times a Gaussian with the same logarithmic
derivative as the second. The differentiated test legs have opposite colour signs. -/
theorem curl_wronskian (x d u v w : ℝ) :
    u * (v * (w + x * d * w) - (x * w) * (d * v)) = u * v * w := by ring

noncomputable def longitudinal (n : ℝ) : ℂ :=
  ∫ x : ℝ, Complex.exp (I * (2 * Real.pi * n : ℝ) * x) *
    Complex.exp (-(3 * Real.pi : ℝ) * (x : ℂ)^2)

/-- The actual Fourier integral of the product envelope, including the 2π derivative units. -/
theorem longitudinal_eq (n : ℝ) :
    longitudinal n = ((1 / 3 : ℝ).sqrt : ℂ) * Real.exp (-Real.pi * n^2 / 3) := by
  have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hb : 0 < ((3 * Real.pi : ℝ) : ℂ).re := by simp; positivity
  unfold longitudinal
  push_cast
  rw [fourierIntegral_gaussian (b := (3 : ℂ) * Real.pi) (by simpa using hb)]
  have hbase : (Real.pi : ℂ) / (3 * Real.pi) = ((1 / 3 : ℝ) : ℂ) := by
    push_cast
    field_simp
  have hroot := Complex.ofReal_cpow (by norm_num : (0 : ℝ) ≤ 1 / 3) (1 / 2)
  rw [← Real.sqrt_eq_rpow] at hroot
  push_cast at hroot
  rw [hbase]
  push_cast
  rw [← hroot]
  congr 2
  field_simp
  ring

noncomputable def weight (n : ℝ) : ℝ :=
  Real.sqrt (1 / 3) / 3 * Real.exp (-Real.pi * n^2 / 3)

/-- Eight signed triples from the three cosines; opposite triples have the same weight. -/
noncomputable def entry : ℝ := (weight 0 + weight 2 + weight 4 + weight 6) / 4

theorem polarized_overlap (n : ℝ) : longitudinal n / 3 = (weight n : ℂ) := by
  rw [longitudinal_eq]
  unfold weight
  push_cast
  ring

theorem weight_neg (n : ℝ) : weight (-n) = weight n := by simp [weight]

/-- The two transverse integrals and the four conjugate-paired longitudinal integrals. -/
theorem integrated_entry :
    (longitudinal 0 / 3 + longitudinal 2 / 3 +
     longitudinal 4 / 3 + longitudinal 6 / 3) / 4 = (entry : ℂ) := by
  simp only [polarized_overlap]
  unfold entry
  push_cast
  ring

/-- Completing the square in the convolution integrates out its relative momentum.
The transferred packet is centred at a+b (cycles per unit length). -/
theorem pair_kernel_square (q k a b : ℝ) :
    (q-a)^2 + (k-q-b)^2 = 2*(q-(k+a-b)/2)^2 + (k-a-b)^2/2 := by ring

/-- Completing the remaining Gaussian overlap produces the weight at c-a-b. -/
theorem overlap_kernel_square (k a b c : ℝ) :
    (k-c)^2 + (k-a-b)^2/2 =
      3*(k-(2*c+a+b)/3)^2/2 + (c-a-b)^2/3 := by ring

/-- Test the polarized convolution separately: reversal changes its value at transfer 3. -/
theorem transfer_sign_control : weight (3-1-2) > weight (3+1-2) := by
  norm_num [weight]
  linarith [Real.pi_pos]

/-- Sum the eight real-packet polarizations after fixing the signs on the
Gaussian centres. q is the convolved first leg; k-q is the second. -/
noncomputable def mixedOverlap (a b c : ℝ) : ℝ :=
  (weight (c-a-b) + weight (c-a+b) + weight (c+a-b) + weight (c+a+b) +
   weight (-c-a-b) + weight (-c-a+b) + weight (-c+a-b) + weight (-c+a+b)) / 8

theorem fourier_channels :
    mixedOverlap 1 2 3 = entry ∧ mixedOverlap 1 3 2 = entry := by
  constructor <;> norm_num [mixedOverlap, entry, weight] <;> ring

/-- The two ordered colour contributions in momentum space. -/
theorem colour_pair_sum : (2 / 3 : ℝ) * entry + entry / 3 = entry := by ring

theorem entry_pos : 0 < entry := by
  unfold entry weight
  positivity

theorem nonabelian_entry_ne_zero {g : ℝ} (hg : g ≠ 0) : g * entry ≠ 0 :=
  mul_ne_zero hg entry_pos.ne'

/-- Give each spatial profile an adjoint colour vector (the rows of A). The cubic
colour contraction is their scalar triple product in the signed SU(2) basis. -/
noncomputable def colourCubic (g : ℝ) (A : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  g * entry * A.det

/-- In particular this holds for every constant SO(3) adjoint action on the rows. -/
theorem colourCubic_rotate (g : ℝ) (A R : Matrix (Fin 3) (Fin 3) ℝ) (hR : R.det = 1) :
    colourCubic g (A * R) = colourCubic g A := by
  simp [colourCubic, Matrix.det_mul, hR]

/-- On a diagonal colour assignment the nine-coordinate formula recovers the
original three-coordinate packet, including its sign. -/
theorem colourCubic_diagonal (g : ℝ) (v : Fin 3 → ℝ) :
    colourCubic g (Matrix.diagonal v) = g * entry * ∏ i, v i := by
  simp [colourCubic]

/-- Axis restriction of the Schwartz gauge parameter x₃ exp(-π|x|²)T¹.
At zero connection the infinitesimal residual action is dω in these units. -/
theorem residual_gauge_axis :
    HasDerivAt (fun t : ℝ => t * Real.exp (-Real.pi * t^2)) 1 0 := by
  have h : DifferentiableAt ℝ (fun t : ℝ => Real.exp (-Real.pi * t^2)) 0 := by fun_prop
  simpa using (hasDerivAt_id (0 : ℝ)).mul h.hasDerivAt

/-- Every packet in the colour-extended ansatz has A₃=0. Even at zero connection
the third component of the gauge tangent just constructed takes the value one. -/
theorem residual_gauge_leaves_packet {v : ℝ → ℝ} (hthird : ∀ t, v t = 0) :
    v 0 ≠ deriv (fun t : ℝ => t * Real.exp (-Real.pi * t^2)) 0 := by
  rw [hthird, residual_gauge_axis.deriv]
  norm_num

open scoped Matrix

/-- Pointwise first variation of F_ij in a smooth gauge direction. U and V denote
A_i and A_j, V_i and U_j their indicated derivatives, W the parameter and W_i,
W_j its derivatives. Mixed second derivatives of W cancel for a smooth field.
These are evaluations of derivatives on a test field, not independent jet coordinates. -/
theorem curvature_variation (g : ℝ) (U V V_i U_j W W_i W_j : Fin 3 → ℝ) :
    g • ((V_i ⨯₃ W) + (V ⨯₃ W_i) - (U_j ⨯₃ W) - (U ⨯₃ W_j)) +
      g • (((W_i + g • (U ⨯₃ W)) ⨯₃ V) + (U ⨯₃ (W_j + g • (V ⨯₃ W)))) =
      g • ((V_i - U_j + g • (U ⨯₃ V)) ⨯₃ W) := by
  ext i
  fin_cases i <;> simp [cross_apply, Matrix.vecHead, Matrix.vecTail] <;> ring

/-- Contracting the curvature variation with the curvature gives zero for each
magnetic half square, without dropping either the cubic or quartic interaction. -/
theorem magnetic_gauge_variation_zero (g : ℝ) (F W : Fin 3 → ℝ) :
    F ⬝ᵥ (g • (F ⨯₃ W)) = 0 := by simp [dotProduct_smul, dot_self_cross]

/-- On a colour orbit with n perpendicular to the gauge axis e, the two
directions n and n×e are orthonormal. A constant projected rotation leaves an
uncancelled curvature component of size b. -/
theorem projected_orbit_curvature (n e : Fin 3 → ℝ) (hn : n ⬝ᵥ n = 1)
    (he : e ⬝ᵥ e = 1) (hperp : n ⬝ᵥ e = 0) (d b : ℝ) :
    (d • n + b • (n ⨯₃ e)) ⬝ᵥ (d • n + b • (n ⨯₃ e)) = d^2 + b^2 := by
  have hrev : e ⬝ᵥ n = 0 := by rw [dotProduct_comm, hperp]
  have horth : (n ⨯₃ e) ⬝ᵥ n = 0 := by rw [dotProduct_comm, dot_self_cross]
  simp [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, hn, he, hperp,
    hrev, horth, cross_dot_cross, smul_eq_mul, sq]

/-- Exact rotation of a colour vector about the first axis, in the right-cross convention. -/
noncomputable def orbitColour (θ : ℝ) : Fin 3 → ℝ := ![0, Real.cos θ, -Real.sin θ]

theorem orbitColour_derivative (θ : ℝ) :
    HasDerivAt orbitColour (orbitColour θ ⨯₃ ![1, 0, 0]) θ := by
  apply hasDerivAt_pi.mpr
  intro j
  fin_cases j
  · simpa [orbitColour, cross_apply, Matrix.cons_val] using hasDerivAt_const θ (0 : ℝ)
  · simpa [orbitColour, cross_apply, Matrix.cons_val] using Real.hasDerivAt_cos θ
  · simpa [orbitColour, cross_apply, Matrix.cons_val] using (Real.hasDerivAt_sin θ).neg

/-- With the actual spatially varying colour rotation, differentiating n
gives the opposite of the longitudinal commutator in each curvature component. -/
theorem local_orbit_curvature (n e : Fin 3 → ℝ) (uᵢ uⱼ wᵢ wⱼ d g τ : ℝ) :
    d • n + (g*τ*(uⱼ*wᵢ-uᵢ*wⱼ)) • (n ⨯₃ e) +
      g • ((uᵢ • n + (τ*wᵢ) • e) ⨯₃ (uⱼ • n + (τ*wⱼ) • e)) = d • n := by
  ext k
  fin_cases k <;> simp [cross_apply, Matrix.vecHead, Matrix.vecTail] <;> ring

/-- Orthogonalizing the gauge-orbit velocity against the two retained transverse
colour rows leaves the longitudinal norm J and the variance of the spatial multiplier.
M is the common profile norm squared, b and a its normalized second and first moments. -/
theorem orbit_metric_square (M J a b g σ dx r : ℝ) :
    M*dx^2 + 2*M*a*g*σ*dx*r + (J + M*b*g^2*r^2)*σ^2 =
      M*(dx + a*g*σ*r)^2 + (J + M*(b-a^2)*g^2*r^2)*σ^2 := by ring

/-- Minimizing over the velocity along one gauge orbit. This is the reduced
metric eigenvalue parallel to the retained colour rotation, times dx². -/
theorem horizontal_metric_minimum (M J a b g r dx σ : ℝ) (hM : 0 < M)
    (hJ : 0 < J) (hb : 0 < b) :
    let D := J + M*b*g^2*r^2
    M*dx^2 + 2*M*a*g*r*dx*σ + D*σ^2 =
      M*dx^2 - (M*a*g*r*dx)^2/D + D*(σ + M*a*g*r*dx/D)^2 := by
  dsimp
  have hd : 0 < J + M*b*g^2*r^2 := by positivity
  field_simp [hd.ne']
  ring

/-- The horizontal metric stays uniformly positive when the multiplier has positive
variance b−a². Orthogonal directions keep their original metric coefficient M. -/
theorem horizontal_metric_bounds (M J a b g r dx : ℝ) (hM : 0 < M)
    (hJ : 0 < J) (hb : 0 < b) :
    let D := J + M*b*g^2*r^2
    M*(1-a^2/b)*dx^2 ≤ M*dx^2 - (M*a*g*r*dx)^2/D ∧
      M*dx^2 - (M*a*g*r*dx)^2/D ≤ M*dx^2 := by
  dsimp
  have hd : 0 < J + M*b*g^2*r^2 := by positivity
  constructor
  · have h : M*dx^2 - (M*a*g*r*dx)^2/(J+M*b*g^2*r^2) - M*(1-a^2/b)*dx^2 =
        M*a^2*J*dx^2/(b*(J+M*b*g^2*r^2)) := by
      field_simp [hb.ne', hd.ne']
      ring
    apply sub_nonneg.mp
    rw [h]
    positivity
  · exact sub_le_self _ (by positivity)

section OneGaugeSlice

variable {α : Type*} [MeasurableSpace α]

/-- The exact colour rotation by gτw about a fixed axis and the shift τ∂w.
The integration label can include the spatial component as well as position. -/
noncomputable def alignedOrbit (w longitudinal : α → ℝ) (g τ : ℝ)
    (A : α → Fin 3 → ℝ) (x : α) : Fin 3 → ℝ :=
  let θ := g * τ * w x
  ![A x 0 + τ * longitudinal x,
    Real.cos θ * A x 1 + Real.sin θ * A x 2,
    -Real.sin θ * A x 1 + Real.cos θ * A x 2]

omit [MeasurableSpace α] in
theorem alignedOrbit_add (w l : α → ℝ) (g s t : ℝ) (A : α → Fin 3 → ℝ) :
    alignedOrbit w l g t (alignedOrbit w l g s A) = alignedOrbit w l g (s+t) A := by
  funext x j
  have h : g*(s+t)*w x = g*s*w x + g*t*w x := by ring
  fin_cases j <;> simp [alignedOrbit, Matrix.cons_val, h, Real.cos_add, Real.sin_add] <;> ring

/-- Read off the gauge direction in the aligned colour. -/
noncomputable def orbitCoordinate (μ : Measure α) (l : α → ℝ) (A : α → Fin 3 → ℝ) : ℝ :=
  (∫ x, l x * A x 0 ∂μ) / ∫ x, l x ^ 2 ∂μ

theorem orbitCoordinate_shift (μ : Measure α) (w l : α → ℝ) (g τ : ℝ) (A : α → Fin 3 → ℝ)
    (hA : Integrable (fun x => l x * A x 0) μ) (hl : Integrable (fun x => l x^2) μ)
    (hJ : (∫ x, l x^2 ∂μ) ≠ 0) :
    orbitCoordinate μ l (alignedOrbit w l g τ A) = orbitCoordinate μ l A + τ := by
  unfold orbitCoordinate
  change (∫ x, l x * (A x 0 + τ * l x) ∂μ) / _ = _
  simp_rw [show ∀ x, l x * (A x 0 + τ * l x) = l x * A x 0 + τ*l x^2 by intro x; ring]
  rw [integral_add hA (hl.const_mul τ), integral_const_mul]
  field_simp

/-- The gauge condition χ=0 picks exactly one representative on this one-parameter
orbit. Its derivative along gauge time is one by the translation formula. -/
theorem unique_aligned_slice (μ : Measure α) (w l : α → ℝ) (g : ℝ) (A : α → Fin 3 → ℝ)
    (hA : Integrable (fun x => l x * A x 0) μ) (hl : Integrable (fun x => l x^2) μ)
    (hJ : (∫ x, l x^2 ∂μ) ≠ 0) :
    ∃! τ : ℝ, orbitCoordinate μ l (alignedOrbit w l g τ A) = 0 := by
  simp_rw [orbitCoordinate_shift μ w l g _ A hA hl hJ]
  exact ⟨-orbitCoordinate μ l A, by ring, fun t ht => by linarith⟩

end OneGaugeSlice

section SchwartzGauge

open SchwartzMap FourierTransform LineDeriv
open BookProof.NsAdvectionConvolution

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {ι : Type*} [Fintype ι]

/-- One component of dω + g[A,ω]. Both colour sums, the signed constants and
the continuous spatial derivative act within the Schwartz class. -/
noncomputable def gaussTangent (A ω : ι → 𝓢(V, ℂ)) (a : ι) (m : V)
    (g : ℝ) (f : ι → ι → ι → ℝ) : 𝓢(V, ℂ) :=
  ∂_{m} (ω a) + ∑ b, ∑ c, ((g * f a b c : ℝ) : ℂ) •
    SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ) (A b) (ω c)

/-- Exact Fourier kernel on classical test fields. A is one spatial component
of the connection. There is no independent derivative coordinate. -/
theorem gaussTangent_fourier (A ω : ι → 𝓢(V, ℂ)) (a : ι) (m k : V)
    (g : ℝ) (f : ι → ι → ι → ℝ) :
    (𝓕 (gaussTangent A ω a m g f) : 𝓢(V, ℂ)) k =
      (2 * Real.pi * Complex.I * ((inner ℝ k m : ℝ) : ℂ)) * 𝓕 (ω a : V → ℂ) k +
      ∑ b, ∑ c, ((g * f a b c : ℝ) : ℂ) *
        ∫ q, 𝓕 (A b : V → ℂ) q * 𝓕 (ω c : V → ℂ) (k - q) := by
  change ((SchwartzMap.fourierTransformCLM ℂ) (gaussTangent A ω a m g f)) k = _
  simp only [gaussTangent, map_add, map_sum, map_smul, SchwartzMap.add_apply,
    SchwartzMap.sum_apply, SchwartzMap.smul_apply, smul_eq_mul]
  congr 1
  · exact fourier_lineDeriv_apply (ω a) m k
  · apply Finset.sum_congr rfl
    intro b _
    apply Finset.sum_congr rfl
    intro c _
    congr 1
    change (𝓕 (SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ) (A b) (ω c)) : 𝓢(V, ℂ)) k = _
    rw [SchwartzMap.fourier_coe]
    exact fourier_mul_eq_convolution (A b) (ω c) k

end SchwartzGauge

section GaussianCompression

/-- A single real spatial profile in three continuous coordinates. -/
noncomputable def gaugeProfile (x : Fin 3 → ℝ) : ℝ :=
  ∏ j, Real.exp (-Real.pi * x j ^ 2)

/-- Unnormalized moments for the packet and the multiplier, both with this profile. -/
noncomputable def profileMoment (n : ℕ) : ℝ := ∫ x, gaugeProfile x ^ n

private theorem gaugeProfile_pow (n : ℕ) (x : Fin 3 → ℝ) :
    gaugeProfile x ^ n = ∏ j, Real.exp (-((n : ℝ) * Real.pi) * x j ^ 2) := by
  rw [gaugeProfile, ← Finset.prod_pow]
  apply Finset.prod_congr rfl
  intro j _
  rw [← Real.exp_nat_mul]
  congr 1
  ring

private theorem gaugeProfile_integrable (n : ℕ) (hn : 0 < n) :
    Integrable (fun x => gaugeProfile x ^ n) := by
  simp only [gaugeProfile_pow]
  exact Integrable.fintype_prod (f := fun (_ : Fin 3) (z : ℝ) =>
    Real.exp (-((n : ℝ) * Real.pi) * z ^ 2)) (fun _ => integrable_exp_neg_mul_sq (by positivity))

theorem profileMoment_eq (n : ℕ) (hn : 0 < n) :
    profileMoment n = Real.sqrt (1 / (n : ℝ)) ^ 3 := by
  simp only [profileMoment, gaugeProfile_pow]
  rw [integral_fintype_prod_volume_eq_pow (ι := Fin 3)
    (fun z : ℝ => Real.exp (-((n : ℝ) * Real.pi) * z ^ 2)), integral_gaussian]
  have hn' : (n : ℝ) ≠ 0 := by positivity
  rw [show Real.pi / ((n : ℝ) * Real.pi) = 1 / (n : ℝ) by
    field_simp [Real.pi_ne_zero]]
  simp

/-- The normalized compression coefficients for multiplication by w and w². -/
noncomputable def compressedMoment (n : ℕ) : ℝ := profileMoment (2 + n) / profileMoment 2

theorem compressedMoment_sq (n : ℕ) :
    compressedMoment n ^ 2 = (2 / (2 + (n : ℝ))) ^ 3 := by
  unfold compressedMoment
  rw [profileMoment_eq _ (by omega), profileMoment_eq _ (by decide)]
  push_cast
  rw [div_pow, ← pow_mul, ← pow_mul, Nat.mul_comm 3 2, pow_mul, pow_mul,
    Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  ring_nf

/-- Best scalar approximation to w² by c w. The first term is the squared
residual per unit input norm, the second is the excess for choosing c. -/
theorem gaussian_projection_error (c : ℝ) :
    (∫ x, (gaugeProfile x ^ 2 - c * gaugeProfile x) ^ 2) / profileMoment 2 =
      compressedMoment 2 - compressedMoment 1 ^ 2 + (c - compressedMoment 1) ^ 2 := by
  have h2 := gaugeProfile_integrable 2 (by decide)
  have h3 := gaugeProfile_integrable 3 (by decide)
  have h4 := gaugeProfile_integrable 4 (by decide)
  have hp : profileMoment 2 ≠ 0 := by rw [profileMoment_eq 2 (by decide)]; positivity
  simp_rw [show ∀ w : ℝ, (w ^ 2 - c * w) ^ 2 = w ^ 4 - 2*c * w ^ 3 + c^2 * w^2
    by intro w; ring]
  have hs : Integrable (fun x => gaugeProfile x ^ 4 - (2*c) * gaugeProfile x ^ 3) :=
    h4.sub (h3.const_mul (2*c))
  rw [integral_add hs (h2.const_mul (c^2)), integral_sub h4 (h3.const_mul (2*c)),
    integral_const_mul, integral_const_mul]
  change (profileMoment 4 - 2*c * profileMoment 3 + c^2 * profileMoment 2) /
    profileMoment 2 = _
  unfold compressedMoment
  norm_num
  field_simp [hp]
  ring

/-- Compressing w twice loses a positive squared norm outside the one-profile span.
The same two moments multiply the colour commutator for local parameters wT¹, wT². -/
theorem gaussian_compression_defect :
    compressedMoment 2 - compressedMoment 1 ^ 2 = Real.sqrt (1 / 8) - 8 / 27 ∧
    0 < compressedMoment 2 - compressedMoment 1 ^ 2 := by
  have ha := compressedMoment_sq 1
  have hb := compressedMoment_sq 2
  norm_num at ha hb
  have hp : 0 ≤ compressedMoment 2 := by
    unfold compressedMoment
    rw [profileMoment_eq _ (by decide), profileMoment_eq _ (by decide)]
    positivity
  have hroot := Real.sqrt_sq hp
  rw [hb] at hroot
  rw [← hroot, ha]
  constructor
  · rfl
  · nlinarith [Real.sq_sqrt (show 0 ≤ (1 / 8 : ℝ) by norm_num),
      Real.sqrt_nonneg (1 / 8), sq_nonneg (Real.sqrt (1 / 8) - 8 / 27)]

/-- On the input colour e₂ the ordered commutator of the right rotations about
e₁ and e₂ detects the difference between projecting w² and projecting w twice.
Each application carries one power of the gauge coupling. -/
theorem two_colour_projection_defect (g : ℝ) :
    let x : Fin 3 → ℝ := ![0, 1, 0]
    let e : Fin 3 → ℝ := ![1, 0, 0]
    let rotation := fun (c : ℝ) (axis z : Fin 3 → ℝ) => (g * c) • (z ⨯₃ axis)
    let exactBracket := (g^2 * compressedMoment 2) •
      (((x ⨯₃ x) ⨯₃ e) - ((x ⨯₃ e) ⨯₃ x))
    let a := compressedMoment 1
    (exactBracket - (rotation a e (rotation a x x) - rotation a x (rotation a e x))) 0 =
      -(g^2 * (Real.sqrt (1 / 8) - 8 / 27)) := by
  rw [← gaussian_compression_defect.1]
  simp [cross_apply]
  ring

end GaussianCompression

section AffineTwoSmearing

/-- The two retained transverse colour axes and the axis of their bracket. -/
def ax1 : Fin 3 → ℝ := ![1, 0, 0]
def ax2 : Fin 3 → ℝ := ![0, 1, 0]
def ax3 : Fin 3 → ℝ := ![0, 0, 1]

/-- Infinitesimal affine Gauss action of one smearing: the gradient of its profile
    translates along the colour axis and the profile itself rotates about it. -/
def affineSmearing (g c d : ℝ) (axis z : Fin 3 → ℝ) : Fin 3 → ℝ :=
  d • axis + (g * c) • (z ⨯₃ axis)

/-- The affine commutator read from amplitudes rather than pointwise fields.
    The first term is the rotation part and the last is the gradient of the
    colour-bracket amplitude. -/
def affineCommutatorOf (g u v h₁ h₂ : ℝ) (z : Fin 3 → ℝ) : Fin 3 → ℝ :=
  (g ^ 2 * u) • (z ⨯₃ ax3) + (-h₁) • ax1 + h₂ • ax2 + (g * v) • ax3

/-- Full affine commutator of the two smearings. The e3 component is exactly the
    product rule for the bracket amplitude: c2*d1 + c1*d2 = d(c1*c2). -/
theorem affine_commutator_eq_of_amplitudes (g c₁ c₂ d₁ d₂ : ℝ) (z : Fin 3 → ℝ) :
    affineSmearing g c₂ d₂ ax2 (affineSmearing g c₁ d₁ ax1 z) -
        affineSmearing g c₁ d₁ ax1 (affineSmearing g c₂ d₂ ax2 z) =
      affineCommutatorOf g (c₁ * c₂) (c₂ * d₁ + c₁ * d₂) d₁ d₂ z := by
  ext i
  fin_cases i <;> simp [affineSmearing, affineCommutatorOf, cross_apply,
    Matrix.vecHead, Matrix.vecTail, ax1, ax2, ax3] <;> ring

/-- The moments needed to compare the two orders of operations: the moment of the
    product profile, the moment of the gradient of its bracket, the compressed
    first moments of the two profiles and their compressed gradient moments.
    These are parameters, so the two profiles may have different moments.  The
    only instantiated positivity below is the equal-profile scalar Gaussian;
    evaluating the transverse-profile moments is a separate computation. -/
structure AffineMoments where
  b₁₂ : ℝ
  v : ℝ
  a₁ : ℝ
  a₂ : ℝ
  h₁ : ℝ
  h₂ : ℝ

/-- Projection after the full affine action uses the product and gradient moments;
    projection before it uses the products of the compressed first moments. -/
def affineDefect (g : ℝ) (z : Fin 3 → ℝ) (M : AffineMoments) : Fin 3 → ℝ :=
  affineCommutatorOf g M.b₁₂ M.v M.h₁ M.h₂ z -
    affineCommutatorOf g (M.a₁ * M.a₂) (M.a₂ * M.h₁ + M.a₁ * M.h₂) M.h₁ M.h₂ z

/-- With input colour T2 the defect has only an axis-1 and a bracket-axis part.
    The first is the compression variance b-a1*a2; the second is the gradient
    variance of the bracket. -/
theorem affine_defect_eq (g : ℝ) (M : AffineMoments) :
    affineDefect g ax2 M =
      (g ^ 2 * (M.b₁₂ - M.a₁ * M.a₂)) • ax1 +
        (g * (M.v - (M.a₂ * M.h₁ + M.a₁ * M.h₂))) • ax3 := by
  ext i
  fin_cases i <;> simp [affineDefect, affineCommutatorOf, cross_apply,
    Matrix.vecHead, Matrix.vecTail, ax1, ax2, ax3] <;> ring

/-- Squared residual in the two-component comparison space. -/
def defectNormSq (r : Fin 3 → ℝ) : ℝ := ∑ i, r i ^ 2

theorem affine_defect_norm_sq (g : ℝ) (M : AffineMoments) :
    defectNormSq (affineDefect g ax2 M) =
      (g ^ 2 * (M.b₁₂ - M.a₁ * M.a₂)) ^ 2 +
        (g * (M.v - (M.a₂ * M.h₁ + M.a₁ * M.h₂))) ^ 2 := by
  rw [defectNormSq, affine_defect_eq]
  simp [ax1, ax3, Fin.sum_univ_three]

/-- The rotation variance alone bounds the whole residual from below. -/
theorem affine_defect_lower (g : ℝ) (M : AffineMoments) :
    (g ^ 2 * (M.b₁₂ - M.a₁ * M.a₂)) ^ 2 ≤ defectNormSq (affineDefect g ax2 M) := by
  rw [affine_defect_norm_sq]
  nlinarith [sq_nonneg (g * (M.v - (M.a₂ * M.h₁ + M.a₁ * M.h₂)))]

/-- The Gaussian moments at unit scale: even profile, so every gradient mean
    and the gradient of the bracket both vanish. -/
noncomputable def gaussianMoments : AffineMoments := {
  b₁₂ := compressedMoment 2, v := 0, a₁ := compressedMoment 1,
  a₂ := compressedMoment 1, h₁ := 0, h₂ := 0 }

/-- At unit scale the axial defect is the positive compression variance of the
    scalar profile, multiplied by g^2. -/
theorem gaussian_affine_defect_pos (g : ℝ) (hg : g ≠ 0) :
    0 < (affineDefect g ax2 gaussianMoments) 0 := by
  rw [affine_defect_eq]
  simp [gaussianMoments, ax1, ax3]
  nlinarith [sq_pos_of_ne_zero hg, gaussian_compression_defect.2]

/-- If the comparison space is not allowed the product profile and its gradient,
    both orders give the same compressed moments and the residual vanishes. -/
def compressedAffineMoments (M : AffineMoments) : AffineMoments :=
  { b₁₂ := M.a₁ * M.a₂, v := M.a₂ * M.h₁ + M.a₁ * M.h₂,
    a₁ := M.a₁, a₂ := M.a₂, h₁ := M.h₁, h₂ := M.h₂ }

theorem affine_defect_without_product_profile (g : ℝ) (M : AffineMoments) :
    affineDefect g ax2 (compressedAffineMoments M) = 0 := by
  rw [affine_defect_eq]
  simp [compressedAffineMoments]

/-- The defect depends on the moments only, so any refinement family indexed by
    rank that keeps a fixed moment gap keeps the same residual lower bound. -/
theorem affine_defect_uniform_in_rank (M : ℕ → AffineMoments) (δ₀ g : ℝ)
    (hgap : ∀ m, δ₀ ≤ (M m).b₁₂ - (M m).a₁ * (M m).a₂) (hδ : 0 ≤ δ₀) (m : ℕ) :
    (g ^ 2 * δ₀) ^ 2 ≤ defectNormSq (affineDefect g ax2 (M m)) := by
  rw [affine_defect_norm_sq]
  have hm := hgap m
  have hg2 : 0 ≤ g ^ 2 := sq_nonneg g
  have hmul : g ^ 2 * δ₀ ≤ g ^ 2 * ((M m).b₁₂ - (M m).a₁ * (M m).a₂) :=
    mul_le_mul_of_nonneg_left hm hg2
  have hnonneg : 0 ≤ g ^ 2 * δ₀ := mul_nonneg hg2 hδ
  nlinarith [sq_nonneg (g * ((M m).v - ((M m).a₂ * (M m).h₁ + (M m).a₁ * (M m).h₂)))]

/-- Fixed physical scale: refine both profiles at every rank but keep at least
    the unit-width Gaussian variance. The residual bound does not decay with rank. -/
theorem affine_residual_at_fixed_scale (M : ℕ → AffineMoments) (g : ℝ)
    (hgap : ∀ m, compressedMoment 2 - compressedMoment 1 ^ 2 ≤
      (M m).b₁₂ - (M m).a₁ * (M m).a₂) (m : ℕ) :
    (g ^ 2 * (compressedMoment 2 - compressedMoment 1 ^ 2)) ^ 2 ≤
      defectNormSq (affineDefect g ax2 (M m)) := by
  apply affine_defect_uniform_in_rank M (compressedMoment 2 - compressedMoment 1 ^ 2) g hgap
  exact gaussian_compression_defect.2.le

end AffineTwoSmearing

section LongitudinalMoments

/-- The one-dimensional second Gaussian moment. -/
lemma int_sq_gaussian (b : ℝ) (hb : 0 < b) :
    (∫ x : ℝ, x ^ 2 * Real.exp (-b * x ^ 2)) = Real.sqrt (Real.pi / b) / (2 * b) := by
  have hxsq : Integrable (fun x : ℝ => x ^ 2 * Real.exp (-b * x ^ 2)) := by
    simpa [Real.rpow_natCast] using
      (integrable_rpow_mul_exp_neg_mul_sq hb (by norm_num : (-1 : ℝ) < 2))
  have hv : ∀ x : ℝ, HasDerivAt (fun y : ℝ => Real.exp (-b * y ^ 2))
      (-2 * b * x * Real.exp (-b * x ^ 2)) x := by
    intro x
    have h1 : HasDerivAt (fun y : ℝ => -b * y ^ 2) (-2 * b * x) x := by
      convert (hasDerivAt_const x (-b)).mul (hasDerivAt_pow 2 x) using 1; ring_nf
    convert (Real.hasDerivAt_exp (-b * x ^ 2)).comp x h1 using 1; ring_nf
  have hu : ∀ x : ℝ, HasDerivAt (fun y : ℝ => y) 1 x := fun x => hasDerivAt_id x
  have huv' : Integrable (fun x : ℝ => x * (-2 * b * x * Real.exp (-b * x ^ 2))) := by
    refine (hxsq.const_mul (-2 * b)).congr (Filter.Eventually.of_forall ?_)
    intro x; ring
  have hu'v : Integrable (fun x : ℝ => (1 : ℝ) * Real.exp (-b * x ^ 2)) := by
    simpa using (integrable_exp_neg_mul_sq hb)
  have huv : Integrable (fun x : ℝ => x * Real.exp (-b * x ^ 2)) :=
    integrable_mul_exp_neg_mul_sq hb
  have h := integral_mul_deriv_eq_deriv_mul_of_integrable hu hv huv' hu'v huv
  have hlhs : (∫ x : ℝ, x * (-2 * b * x * Real.exp (-b * x ^ 2))) =
      (-2 * b) * ∫ x : ℝ, x ^ 2 * Real.exp (-b * x ^ 2) := by
    rw [← integral_const_mul]; congr 1; funext x; ring
  have hrhs : (∫ x : ℝ, (1 : ℝ) * Real.exp (-b * x ^ 2)) = Real.sqrt (Real.pi / b) := by
    simpa using (integral_gaussian b)
  rw [hlhs, hrhs] at h
  have hb2 : 2 * b ≠ 0 := by positivity
  apply (eq_div_iff hb2).2
  nlinarith

/-- A single coordinate carries the quadratic weight; the others factor. -/
lemma int_coord_sq_prod (c : ℝ) (hc : 0 < c) (i : Fin 3) :
    (∫ x : Fin 3 → ℝ, (x i)^2 * ∏ j : Fin 3, Real.exp (-c * (x j)^2)) =
      (Real.sqrt (Real.pi / c) / (2*c)) * (Real.sqrt (Real.pi / c))^2 := by
  classical
  let f : Fin 3 → ℝ → ℝ := fun j t => if j = i then t^2 * Real.exp (-c*t^2) else Real.exp (-c*t^2)
  calc
    (∫ x : Fin 3 → ℝ, (x i)^2 * ∏ j : Fin 3, Real.exp (-c * (x j)^2)) =
        ∫ x : Fin 3 → ℝ, ∏ j : Fin 3, f j (x j) := by
      congr 1
      funext x
      conv_rhs => rw [Finset.prod_eq_mul_prod_diff_singleton (Finset.mem_univ i)]
      simp only [f, if_true]
      have hQ : (∏ j ∈ (Finset.univ \ {i} : Finset (Fin 3)),
          (if j = i then (x j)^2 * Real.exp (-c*(x j)^2) else Real.exp (-c*(x j)^2))) =
          ∏ j ∈ (Finset.univ \ {i} : Finset (Fin 3)), Real.exp (-c*(x j)^2) := by
        apply Finset.prod_congr rfl
        intro j hj
        have hji : j ≠ i := by simpa using hj
        simp [hji]
      rw [hQ]
      rw [Finset.prod_eq_mul_prod_diff_singleton (Finset.mem_univ i)]
      ring_nf
    _ = ∏ j : Fin 3, (∫ t : ℝ, f j t) :=
      MeasureTheory.integral_fintype_prod_volume_eq_prod f
    _ = (Real.sqrt (Real.pi / c) / (2*c)) * (Real.sqrt (Real.pi / c))^2 := by
      conv_lhs => rw [Finset.prod_eq_mul_prod_diff_singleton (Finset.mem_univ i)]
      simp only [f, if_true]
      rw [int_sq_gaussian c hc]
      have hrest : (∏ j ∈ (Finset.univ \ {i} : Finset (Fin 3)),
          (∫ t : ℝ, if j = i then t^2 * Real.exp (-c*t^2) else Real.exp (-c*t^2))) =
          ∏ j ∈ (Finset.univ \ {i} : Finset (Fin 3)), (∫ t : ℝ, Real.exp (-c*t^2)) := by
        apply Finset.prod_congr rfl
        intro j hj
        have hji : j ≠ i := by simpa using hj
        simp [hji]
      rw [hrest]
      have hI0 : (∫ t : ℝ, Real.exp (-c * t ^ 2)) = Real.sqrt (Real.pi / c) := by
        simpa using (integral_gaussian c)
      have hcard : (Finset.univ \ {i} : Finset (Fin 3)).card = 2 := by rw [Finset.card_sdiff]; simp
      rw [hI0]
      rw [Finset.prod_const]
      rw [hcard]

/-- The weighted coordinate integrand is integrable on the product space. -/
lemma integrable_coord_prod (c : ℝ) (hc : 0 < c) (i : Fin 3) :
    Integrable (fun x : Fin 3 → ℝ => (x i)^2 * ∏ j : Fin 3, Real.exp (-c * (x j)^2)) := by
  classical
  let f : Fin 3 → ℝ → ℝ := fun j t => if j = i then t^2 * Real.exp (-c*t^2) else Real.exp (-c*t^2)
  have hf : ∀ j : Fin 3, Integrable (f j) := by
    intro j
    by_cases hji : j = i
    · subst j
      simpa [f] using (integrable_rpow_mul_exp_neg_mul_sq hc (by norm_num : (-1 : ℝ) < 2))
    · simpa [f, hji] using (integrable_exp_neg_mul_sq hc)
  have h := MeasureTheory.Integrable.fintype_prod (μ := fun _ : Fin 3 => (volume : Measure ℝ)) hf
  refine h.congr (Filter.Eventually.of_forall ?_)
  intro x
  change (∏ j : Fin 3, f j (x j)) = (x i)^2 * ∏ j : Fin 3, Real.exp (-c*(x j)^2)
  conv_lhs => rw [Finset.prod_eq_mul_prod_diff_singleton (Finset.mem_univ i)]
  simp only [f, if_true]
  have hQ : (∏ j ∈ (Finset.univ \ {i} : Finset (Fin 3)),
      (if j = i then (x j)^2 * Real.exp (-c*(x j)^2) else Real.exp (-c*(x j)^2))) =
      ∏ j ∈ (Finset.univ \ {i} : Finset (Fin 3)), Real.exp (-c*(x j)^2) := by
    apply Finset.prod_congr rfl
    intro j hj
    have hji : j ≠ i := by simpa using hj
    simp [hji]
  rw [hQ]
  rw [Finset.prod_eq_mul_prod_diff_singleton (Finset.mem_univ i)]
  ring_nf

/-- Sum over the three coordinates of the weighted Gaussian moment. -/
lemma int_grad_weight (c : ℝ) (hc : 0 < c) :
    (∫ x : Fin 3 → ℝ, ∑ i : Fin 3, (2 * Real.pi * x i)^2 * ∏ j : Fin 3,
      Real.exp (-c * (x j)^2)) =
      12 * Real.pi^2 * (Real.sqrt (Real.pi / c) / (2*c)) *
        (Real.sqrt (Real.pi / c))^2 := by
  have hint : ∀ i : Fin 3, Integrable (fun x : Fin 3 → ℝ =>
      (2 * Real.pi * x i)^2 * ∏ j : Fin 3, Real.exp (-c * (x j)^2)) := by
    intro i
    refine ((integrable_coord_prod c hc i).const_mul ((2 * Real.pi)^2)).congr
      (Filter.Eventually.of_forall ?_)
    intro x
    ring
  rw [MeasureTheory.integral_finset_sum Finset.univ (fun i _ => hint i)]
  have hterm : ∀ i : Fin 3,
      (∫ x : Fin 3 → ℝ, (2 * Real.pi * x i)^2 * ∏ j : Fin 3, Real.exp (-c * (x j)^2)) =
        (2 * Real.pi)^2 * (Real.sqrt (Real.pi / c) / (2*c)) *
          (Real.sqrt (Real.pi / c))^2 := by
    intro i
    have hcongr : (fun x : Fin 3 → ℝ => (2 * Real.pi * x i)^2 * ∏ j : Fin 3,
        Real.exp (-c * (x j)^2)) =
        (fun x : Fin 3 → ℝ => (2 * Real.pi)^2 *
          ((x i)^2 * ∏ j : Fin 3, Real.exp (-c * (x j)^2))) := by
      funext x
      ring
    rw [hcongr, integral_const_mul, int_coord_sq_prod c hc i]
    ring
  simp_rw [hterm]
  simp
  ring

/-- The unweighted gradient mass of the scalar profile. -/
lemma J_val :
    (∫ x : Fin 3 → ℝ, ∑ i : Fin 3, (2 * Real.pi * x i)^2 * ∏ j : Fin 3,
      Real.exp (-(2 * Real.pi) * (x j)^2)) = 3 * Real.pi * Real.sqrt (1/2) / 2 := by
  rw [int_grad_weight (2 * Real.pi) (by positivity)]
  have hpi : Real.pi / (2 * Real.pi) = (1 / 2 : ℝ) := by
    field_simp [Real.pi_ne_zero]
  rw [hpi]
  rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  field_simp [Real.pi_ne_zero]
  ring

/-- The first moment of w against the gradient mass. -/
lemma N1_val :
    (∫ x : Fin 3 → ℝ, ∑ i : Fin 3, (2 * Real.pi * x i)^2 * ∏ j : Fin 3,
      Real.exp (-(3 * Real.pi) * (x j)^2)) = 2 * Real.pi * Real.sqrt (1/3) / 3 := by
  rw [int_grad_weight (3 * Real.pi) (by positivity)]
  have hpi : Real.pi / (3 * Real.pi) = (1 / 3 : ℝ) := by
    field_simp [Real.pi_ne_zero]
  rw [hpi]
  rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 3)]
  field_simp [Real.pi_ne_zero]
  ring

/-- The second moment of w against the gradient mass. -/
lemma N2_val :
    (∫ x : Fin 3 → ℝ, ∑ i : Fin 3, (2 * Real.pi * x i)^2 * ∏ j : Fin 3,
      Real.exp (-(4 * Real.pi) * (x j)^2)) = 3 * Real.pi / 16 := by
  rw [int_grad_weight (4 * Real.pi) (by positivity)]
  have hpi : Real.pi / (4 * Real.pi) = (1 / 4 : ℝ) := by
    field_simp [Real.pi_ne_zero]
  rw [hpi]
  rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 4)]
  field_simp [Real.pi_ne_zero]
  ring

/-- Powers of the scalar profile exponentiate the coordinate sum. -/
lemma gaugeProfile_pow_n (n : ℕ) (x : Fin 3 → ℝ) :
    gaugeProfile x ^ n = ∏ j, Real.exp (-((n : ℝ) * Real.pi) * (x j)^2) := by
  rw [gaugeProfile, ← Finset.prod_pow]
  apply Finset.prod_congr rfl
  intro j _
  rw [← Real.exp_nat_mul]
  congr 1
  ring

/-- Squared length of the longitudinal profile grad(w) at a point. -/
noncomputable def gradProfileSq (x : Fin 3 → ℝ) : ℝ :=
  ∑ i, (2 * Real.pi * x i * gaugeProfile x)^2

/-- Moment of order n of w against the measure grad(w)^2 dx. -/
noncomputable def gradProfileMass (n : ℕ) : ℝ :=
  ∫ x, gaugeProfile x ^ n * gradProfileSq x

/-- The n-th gradient moment written as a product Gaussian integral. -/
lemma gradProfileMass_eq (n : ℕ) :
    gradProfileMass n = ∫ x : Fin 3 → ℝ, ∑ i : Fin 3, (2 * Real.pi * x i)^2 *
      ∏ j : Fin 3, Real.exp (-((n : ℝ) + 2) * Real.pi * (x j)^2) := by
  unfold gradProfileMass gradProfileSq
  congr 1
  funext x
  have hpown : gaugeProfile x ^ n = ∏ j : Fin 3,
      Real.exp (-((n : ℝ) * Real.pi) * (x j)^2) := gaugeProfile_pow_n n x
  have hpow2 : gaugeProfile x ^ 2 = ∏ j : Fin 3,
      Real.exp (-(2 * Real.pi) * (x j)^2) := gaugeProfile_pow_n 2 x
  rw [hpown]
  simp_rw [mul_pow]
  rw [hpow2]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hprod : (∏ j : Fin 3, Real.exp (-((n : ℝ) * Real.pi) * (x j)^2)) *
      (∏ j : Fin 3, Real.exp (-(2 * Real.pi) * (x j)^2)) =
      ∏ j : Fin 3, Real.exp (-((n : ℝ) + 2) * Real.pi * (x j)^2) := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro j _
    rw [← Real.exp_add]
    congr 1
    ring
  rw [← hprod]
  ring

/-- Evaluated mass with no profile weight. -/
lemma gradProfileMass_zero : gradProfileMass 0 = 3 * Real.pi * Real.sqrt (1/2) / 2 := by
  rw [gradProfileMass_eq]
  convert J_val using 1; ring_nf

/-- Evaluated mass with one profile weight. -/
lemma gradProfileMass_one : gradProfileMass 1 = 2 * Real.pi * Real.sqrt (1/3) / 3 := by
  rw [gradProfileMass_eq]
  convert N1_val using 1; ring_nf

/-- Evaluated mass with two profile weights. -/
lemma gradProfileMass_two : gradProfileMass 2 = 3 * Real.pi / 16 := by
  rw [gradProfileMass_eq]
  convert N2_val using 1; ring_nf

/-- Normalized first moment of w in the grad(w)^2 measure. -/
noncomputable def longitudinalA : ℝ := gradProfileMass 1 / gradProfileMass 0

/-- Normalized second moment of w in the grad(w)^2 measure. -/
noncomputable def longitudinalB : ℝ := gradProfileMass 2 / gradProfileMass 0

/-- The normalized first moment equals (2/3)^(5/2). -/
lemma longitudinalA_eq : longitudinalA = (4 / 9 : ℝ) * Real.sqrt (2 / 3) := by
  unfold longitudinalA
  rw [gradProfileMass_one, gradProfileMass_zero]
  have hhalf : Real.sqrt (1 / 2) ≠ 0 := by positivity
  have hthird : Real.sqrt (1 / 3) ≠ 0 := by positivity
  field_simp [Real.pi_ne_zero, hhalf, hthird]
  have hmul : Real.sqrt (1 / 2) * Real.sqrt (2 / 3) = Real.sqrt (1 / 3) := by
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    norm_num
  have h2 : (Real.sqrt (2 / 3))^2 = (2 / 3 : ℝ) := Real.sq_sqrt (by norm_num)
  nlinarith [hmul, Real.sqrt_nonneg (1 / 2), Real.sqrt_nonneg (1 / 3),
    Real.sqrt_nonneg (2 / 3), Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 2),
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 3)]

/-- The normalized second moment equals 2^(-5/2). -/
lemma longitudinalB_eq : longitudinalB = Real.sqrt 2 / 8 := by
  unfold longitudinalB
  rw [gradProfileMass_two, gradProfileMass_zero]
  have hhalf : Real.sqrt (1 / 2) ≠ 0 := by positivity
  field_simp [Real.pi_ne_zero, hhalf]
  have hs : (Real.sqrt 2)^2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
  have hmul : Real.sqrt (1 / 2) * Real.sqrt 2 = 1 := by
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    norm_num
  nlinarith [hmul, Real.sqrt_nonneg 2, Real.sqrt_nonneg (1 / 2)]

/-- The omitted squared norm b-a^2 is strictly positive. -/
lemma longitudinal_variance_pos : 0 < longitudinalB - longitudinalA ^ 2 := by
  rw [longitudinalA_eq, longitudinalB_eq]
  have hs : (Real.sqrt 2)^2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
  have hs23 : (Real.sqrt (2 / 3))^2 = (2 / 3 : ℝ) := Real.sq_sqrt (by norm_num)
  have hlt : (256 / 243 : ℝ) < Real.sqrt 2 := by
    nlinarith [Real.sqrt_nonneg 2, sq_nonneg (Real.sqrt 2 - 256 / 243)]
  nlinarith

/-- The affine moments of the longitudinal slice: the two smearings use the
    scalar profile w, and the comparison measure is grad(w)^2 dx. -/
noncomputable def longitudinalAffineMoments : AffineMoments :=
  { b₁₂ := longitudinalB, v := 0, a₁ := longitudinalA, a₂ := longitudinalA,
    h₁ := 0, h₂ := 0 }

theorem longitudinal_affine_defect_pos (g : ℝ) (hg : g ≠ 0) :
    0 < (affineDefect g ax2 longitudinalAffineMoments) 0 := by
  rw [affine_defect_eq]
  simp [longitudinalAffineMoments, ax1, ax3]
  nlinarith [sq_pos_of_ne_zero hg, longitudinal_variance_pos]

end LongitudinalMoments

section TransverseProfiles

/-- The one-dimensional fourth Gaussian moment. -/
lemma int_fourth_gaussian (b : ℝ) (hb : 0 < b) :
    (∫ x : ℝ, x ^ 4 * Real.exp (-b * x ^ 2)) =
      3 * Real.sqrt (Real.pi / b) / (4 * b^2) := by
  have hx4 : Integrable (fun x : ℝ => x ^ 4 * Real.exp (-b * x ^ 2)) := by
    simpa [Real.rpow_natCast] using
      (integrable_rpow_mul_exp_neg_mul_sq hb (by norm_num : (-1 : ℝ) < 4))
  have hx3 : Integrable (fun x : ℝ => x ^ 3 * Real.exp (-b * x ^ 2)) := by
    simpa [Real.rpow_natCast] using
      (integrable_rpow_mul_exp_neg_mul_sq hb (by norm_num : (-1 : ℝ) < 3))
  have hx2 : Integrable (fun x : ℝ => x ^ 2 * Real.exp (-b * x ^ 2)) := by
    simpa [Real.rpow_natCast] using
      (integrable_rpow_mul_exp_neg_mul_sq hb (by norm_num : (-1 : ℝ) < 2))
  have hu : ∀ x : ℝ, HasDerivAt (fun y : ℝ => y ^ 3) (3 * x^2) x := by
    intro x
    simpa using (hasDerivAt_pow 3 x)
  have hv : ∀ x : ℝ, HasDerivAt (fun y : ℝ => Real.exp (-b * y ^ 2))
      (-2 * b * x * Real.exp (-b * x ^ 2)) x := by
    intro x
    have h1 : HasDerivAt (fun y : ℝ => -b * y ^ 2) (-2 * b * x) x := by
      convert (hasDerivAt_const x (-b)).mul (hasDerivAt_pow 2 x) using 1; ring
    convert (Real.hasDerivAt_exp (-b * x ^ 2)).comp x h1 using 1; ring
  have huv' : Integrable (fun x : ℝ => x ^ 3 * (-2 * b * x * Real.exp (-b * x ^ 2))) := by
    refine (hx4.const_mul (-2 * b)).congr (Filter.Eventually.of_forall ?_)
    intro x; ring
  have hu'v : Integrable (fun x : ℝ => (3 * x^2) * Real.exp (-b * x ^ 2)) := by
    refine (hx2.const_mul 3).congr (Filter.Eventually.of_forall ?_)
    intro x; ring
  have huv : Integrable (fun x : ℝ => x ^ 3 * Real.exp (-b * x ^ 2)) := hx3
  have h := integral_mul_deriv_eq_deriv_mul_of_integrable hu hv huv' hu'v huv
  have hlhs : (∫ x : ℝ, x ^ 3 * (-2 * b * x * Real.exp (-b * x ^ 2))) =
      (-2 * b) * ∫ x : ℝ, x ^ 4 * Real.exp (-b * x ^ 2) := by
    rw [← integral_const_mul]; congr 1; funext x; ring
  have hrhs : (∫ x : ℝ, (3 * x^2) * Real.exp (-b * x ^ 2)) =
      3 * (Real.sqrt (Real.pi / b) / (2 * b)) := by
    have hcongr : (fun x : ℝ => (3 * x^2) * Real.exp (-b * x ^ 2)) =
        (fun x : ℝ => 3 * (x^2 * Real.exp (-b * x ^ 2))) := by
      funext x
      ring
    rw [hcongr, integral_const_mul, int_sq_gaussian b hb]
  rw [hlhs, hrhs] at h
  have hb2 : 2 * b ≠ 0 := by positivity
  have hb4 : 4 * b^2 ≠ 0 := by positivity
  field_simp [hb2] at h
  have hIeq : (∫ x : ℝ, x^4 * Real.exp (-(b * x^2))) =
      ∫ x : ℝ, x^4 * Real.exp (-b * x^2) := by
    congr 1
    funext x
    congr 1
    ring
  rw [hIeq] at h
  apply (eq_div_iff hb4).2
  nlinarith


/-- Fubini for a product of one-coordinate Gaussian weights. -/
lemma int_prod_pow (c : ℝ) (p : Fin 3 → ℕ) :
    (∫ x : Fin 3 → ℝ, (∏ i, (x i)^(p i)) * ∏ i, Real.exp (-c * (x i)^2)) =
      ∏ i : Fin 3, (∫ t : ℝ, t^(p i) * Real.exp (-c * t^2)) := by
  calc
    (∫ x : Fin 3 → ℝ, (∏ i, (x i)^(p i)) * ∏ i, Real.exp (-c * (x i)^2)) =
        ∫ x : Fin 3 → ℝ, ∏ i : Fin 3, ((x i)^(p i) * Real.exp (-c * (x i)^2)) := by
      congr 1
      funext x
      rw [Finset.prod_mul_distrib]
    _ = ∏ i : Fin 3, (∫ t : ℝ, t^(p i) * Real.exp (-c * t^2)) :=
      MeasureTheory.integral_fintype_prod_volume_eq_prod (fun i t => t^(p i) * Real.exp (-c * t^2))

/-- The first transverse profile (-x2, x1, 0) times w. -/
noncomputable def transU (x : Fin 3 → ℝ) : Fin 3 → ℝ := gaugeProfile x • ![-x 1, x 0, 0]
/-- The second transverse profile (0, -x3, x2) times w. -/
noncomputable def transV (x : Fin 3 → ℝ) : Fin 3 → ℝ := gaugeProfile x • ![0, -x 2, x 1]

/-- Squared norm of the first transverse profile. -/
lemma transU_normSq (x : Fin 3 → ℝ) :
    (∑ i, (transU x i)^2) = ((x 0)^2 + (x 1)^2) * (gaugeProfile x)^2 := by
  simp [transU, Fin.sum_univ_three]
  ring

/-- Squared norm of the second transverse profile. -/
lemma transV_normSq (x : Fin 3 → ℝ) :
    (∑ i, (transV x i)^2) = ((x 1)^2 + (x 2)^2) * (gaugeProfile x)^2 := by
  simp [transV, Fin.sum_univ_three]
  ring

lemma transU_transV_cross (x : Fin 3 → ℝ) :
    (transU x ⨯₃ transV x) = gaugeProfile x ^ 2 •
      ![(x 0)*(x 1), (x 1)^2, (x 1)*(x 2)] := by
  ext i
  fin_cases i <;> simp [transU, transV, cross_apply] <;> ring

/-- Equal norm M of the transverse profiles. -/
lemma transU_normSq_eq :
    (∫ x : Fin 3 → ℝ, ∑ i, (transU x i)^2) = Real.sqrt (1/2) / (4 * Real.pi) := by
  simp_rw [transU_normSq]
  have hcongr : (fun x : Fin 3 → ℝ => ((x 0)^2 + (x 1)^2) * gaugeProfile x ^ 2) =
      (fun x : Fin 3 → ℝ => ((x 0)^2 + (x 1)^2) *
        ∏ j : Fin 3, Real.exp (-(2 * Real.pi) * (x j)^2)) := by
    funext x
    rw [gaugeProfile_pow_n 2 x]
    norm_num
  rw [hcongr]
  have hsplit : (fun x : Fin 3 → ℝ => ((x 0)^2 + (x 1)^2) *
        ∏ j : Fin 3, Real.exp (-(2 * Real.pi) * (x j)^2)) =
      (fun x : Fin 3 → ℝ => (x 0)^2 * ∏ j : Fin 3, Real.exp (-(2 * Real.pi) * (x j)^2) +
        (x 1)^2 * ∏ j : Fin 3, Real.exp (-(2 * Real.pi) * (x j)^2)) := by
    funext x
    ring
  rw [hsplit]
  rw [integral_add (integrable_coord_prod (2 * Real.pi) (by positivity) 0)
    (integrable_coord_prod (2 * Real.pi) (by positivity) 1)]
  rw [int_coord_sq_prod (2 * Real.pi) (by positivity) 0]
  rw [int_coord_sq_prod (2 * Real.pi) (by positivity) 1]
  have hpi : Real.pi / (2 * Real.pi) = (1 / 2 : ℝ) := by
    field_simp [Real.pi_ne_zero]
  rw [hpi]
  rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  field_simp [Real.pi_ne_zero]
  ring

/-- The second transverse profile has the same norm. -/
lemma transV_normSq_eq :
    (∫ x : Fin 3 → ℝ, ∑ i, (transV x i)^2) = Real.sqrt (1/2) / (4 * Real.pi) := by
  simp_rw [transV_normSq]
  have hcongr : (fun x : Fin 3 → ℝ => ((x 1)^2 + (x 2)^2) * gaugeProfile x ^ 2) =
      (fun x : Fin 3 → ℝ => ((x 1)^2 + (x 2)^2) *
        ∏ j : Fin 3, Real.exp (-(2 * Real.pi) * (x j)^2)) := by
    funext x
    rw [gaugeProfile_pow_n 2 x]
    norm_num
  rw [hcongr]
  have hsplit : (fun x : Fin 3 → ℝ => ((x 1)^2 + (x 2)^2) *
        ∏ j : Fin 3, Real.exp (-(2 * Real.pi) * (x j)^2)) =
      (fun x : Fin 3 → ℝ => (x 1)^2 * ∏ j : Fin 3, Real.exp (-(2 * Real.pi) * (x j)^2) +
        (x 2)^2 * ∏ j : Fin 3, Real.exp (-(2 * Real.pi) * (x j)^2)) := by
    funext x
    ring
  rw [hsplit]
  rw [integral_add (integrable_coord_prod (2 * Real.pi) (by positivity) 1)
    (integrable_coord_prod (2 * Real.pi) (by positivity) 2)]
  rw [int_coord_sq_prod (2 * Real.pi) (by positivity) 1]
  rw [int_coord_sq_prod (2 * Real.pi) (by positivity) 2]
  have hpi : Real.pi / (2 * Real.pi) = (1 / 2 : ℝ) := by
    field_simp [Real.pi_ne_zero]
  rw [hpi]
  rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  field_simp [Real.pi_ne_zero]
  ring



/-- Integrability of the fourth-power coordinate weight. -/
lemma integrable_coord_fourth_prod (c : ℝ) (hc : 0 < c) (i : Fin 3) :
    Integrable (fun x : Fin 3 → ℝ => (x i)^4 * ∏ j : Fin 3, Real.exp (-c * (x j)^2)) := by
  classical
  let f : Fin 3 → ℝ → ℝ := fun j t => if j = i then t^4 * Real.exp (-c*t^2) else Real.exp (-c*t^2)
  have hf : ∀ j : Fin 3, Integrable (f j) := by
    intro j
    by_cases hji : j = i
    · subst j
      simpa [f, Real.rpow_natCast] using
        (integrable_rpow_mul_exp_neg_mul_sq hc (by norm_num : (-1 : ℝ) < 4))
    · simpa [f, hji] using (integrable_exp_neg_mul_sq hc)
  have h := MeasureTheory.Integrable.fintype_prod (μ := fun _ : Fin 3 => (volume : Measure ℝ)) hf
  refine h.congr (Filter.Eventually.of_forall ?_)
  intro x
  change (∏ j : Fin 3, f j (x j)) = (x i)^4 * ∏ j : Fin 3, Real.exp (-c*(x j)^2)
  conv_lhs => rw [Finset.prod_eq_mul_prod_diff_singleton (Finset.mem_univ i)]
  simp only [f, if_true]
  have hQ : (∏ j ∈ (Finset.univ \ {i} : Finset (Fin 3)),
      (if j = i then (x j)^4 * Real.exp (-c*(x j)^2) else Real.exp (-c*(x j)^2))) =
      ∏ j ∈ (Finset.univ \ {i} : Finset (Fin 3)), Real.exp (-c*(x j)^2) := by
    apply Finset.prod_congr rfl
    intro j hj
    have hji : j ≠ i := by simpa using hj
    simp [hji]
  rw [hQ]
  rw [Finset.prod_eq_mul_prod_diff_singleton (Finset.mem_univ i)]
  ring_nf

/-- Integrability of two distinct coordinate weights. -/
lemma integrable_two_coord_prod (c : ℝ) (hc : 0 < c) (i j : Fin 3) (hij : i ≠ j) :
    Integrable (fun x : Fin 3 → ℝ => (x i)^2 * (x j)^2 *
      ∏ k : Fin 3, Real.exp (-c * (x k)^2)) := by
  classical
  let f : Fin 3 → ℝ → ℝ := fun k t =>
    if k = i then t^2 * Real.exp (-c*t^2)
    else if k = j then t^2 * Real.exp (-c*t^2) else Real.exp (-c*t^2)
  have hf : ∀ k : Fin 3, Integrable (f k) := by
    intro k
    by_cases hki : k = i
    · subst k
      simpa [f, Real.rpow_natCast, neg_mul] using
        (integrable_rpow_mul_exp_neg_mul_sq hc (by norm_num : (-1 : ℝ) < 2))
    · by_cases hkj : k = j
      · subst k
        simpa [f, hki, Real.rpow_natCast, neg_mul] using
          (integrable_rpow_mul_exp_neg_mul_sq hc (by norm_num : (-1 : ℝ) < 2))
      · simpa [f, hki, hkj, neg_mul] using (integrable_exp_neg_mul_sq hc)
  have h := MeasureTheory.Integrable.fintype_prod (μ := fun _ : Fin 3 => (volume : Measure ℝ)) hf
  refine h.congr (Filter.Eventually.of_forall ?_)
  intro x
  change (∏ k : Fin 3, f k (x k)) = (x i)^2 * (x j)^2 *
    ∏ k : Fin 3, Real.exp (-c*(x k)^2)
  rw [Finset.prod_eq_mul_prod_diff_singleton (Finset.mem_univ i)]
  rw [Finset.prod_eq_mul_prod_diff_singleton (show j ∈ (Finset.univ \ {i} : Finset (Fin 3)) by
      simp [Ne.symm hij])]
  simp only [f, if_true]
  have hQ : (∏ k ∈ ((Finset.univ \ {i}) \ {j} : Finset (Fin 3)),
      (if k = i then (x k)^2 * Real.exp (-c*(x k)^2)
       else if k = j then (x k)^2 * Real.exp (-c*(x k)^2) else Real.exp (-c*(x k)^2))) =
      ∏ k ∈ ((Finset.univ \ {i}) \ {j} : Finset (Fin 3)), Real.exp (-c*(x k)^2) := by
    apply Finset.prod_congr rfl
    intro k hk
    simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_singleton, true_and] at hk
    have hki : k ≠ i := hk.1
    have hkj : k ≠ j := hk.2
    simp [hki, hkj]
  rw [hQ]
  rw [Finset.prod_eq_mul_prod_diff_singleton (Finset.mem_univ i)]
  rw [Finset.prod_eq_mul_prod_diff_singleton (show j ∈ (Finset.univ \ {i} : Finset (Fin 3)) by
      simp [Ne.symm hij])]
  simp [Ne.symm hij]
  ring_nf

/-- The cross energy |u x v|^2 as a scalar function. -/
lemma transCrossNormSq (x : Fin 3 → ℝ) :
    (∑ i, ((transU x ⨯₃ transV x) i)^2) =
      (x 1)^2 * ((x 0)^2 + (x 1)^2 + (x 2)^2) * gaugeProfile x ^ 4 := by
  rw [transU_transV_cross]
  simp [Fin.sum_univ_three]
  ring


set_option linter.flexible false in
/-- The document's cross energy W = 5/(512 pi^2). -/
lemma transCrossIntegral :
    (∫ x : Fin 3 → ℝ, ∑ i, ((transU x ⨯₃ transV x) i)^2) = 5 / (512 * Real.pi^2) := by
  simp_rw [transCrossNormSq]
  have hcongr : (fun x : Fin 3 → ℝ =>
      (x 1)^2 * ((x 0)^2 + (x 1)^2 + (x 2)^2) * gaugeProfile x ^ 4) =
      (fun x : Fin 3 → ℝ => ((x 0)^2 * (x 1)^2 + (x 1)^4 + (x 1)^2 * (x 2)^2) *
        ∏ j : Fin 3, Real.exp (-(4 * Real.pi) * (x j)^2)) := by
    funext x
    rw [gaugeProfile_pow_n 4 x]
    ring
  rw [hcongr]
  have hsplit1 : (fun x : Fin 3 → ℝ => ((x 0)^2 * (x 1)^2 + (x 1)^4 + (x 1)^2 * (x 2)^2) *
        ∏ j : Fin 3, Real.exp (-(4 * Real.pi) * (x j)^2)) =
      (fun x : Fin 3 → ℝ => (x 0)^2 * (x 1)^2 * ∏ j : Fin 3, Real.exp (-(4 * Real.pi) * (x j)^2) +
        (x 1)^4 * ∏ j : Fin 3, Real.exp (-(4 * Real.pi) * (x j)^2) +
        (x 1)^2 * (x 2)^2 * ∏ j : Fin 3, Real.exp (-(4 * Real.pi) * (x j)^2)) := by
    funext x
    ring
  rw [hsplit1]
  have h01 : Integrable (fun x : Fin 3 → ℝ => (x 0)^2 * (x 1)^2 *
      ∏ j : Fin 3, Real.exp (-(4 * Real.pi) * (x j)^2)) :=
    integrable_two_coord_prod (4 * Real.pi) (by positivity) 0 1 (by decide)
  have h11 : Integrable (fun x : Fin 3 → ℝ => (x 1)^4 *
      ∏ j : Fin 3, Real.exp (-(4 * Real.pi) * (x j)^2)) :=
    integrable_coord_fourth_prod (4 * Real.pi) (by positivity) 1
  have h12 : Integrable (fun x : Fin 3 → ℝ => (x 1)^2 * (x 2)^2 *
      ∏ j : Fin 3, Real.exp (-(4 * Real.pi) * (x j)^2)) :=
    integrable_two_coord_prod (4 * Real.pi) (by positivity) 1 2 (by decide)
  have hassoc : (fun x : Fin 3 → ℝ =>
      (x 0)^2 * (x 1)^2 * ∏ j : Fin 3, Real.exp (-(4 * Real.pi) * (x j)^2) +
      (x 1)^4 * ∏ j : Fin 3, Real.exp (-(4 * Real.pi) * (x j)^2) +
      (x 1)^2 * (x 2)^2 * ∏ j : Fin 3, Real.exp (-(4 * Real.pi) * (x j)^2)) =
      (fun x : Fin 3 → ℝ =>
      (x 0)^2 * (x 1)^2 * ∏ j : Fin 3, Real.exp (-(4 * Real.pi) * (x j)^2) +
      ((x 1)^4 * ∏ j : Fin 3, Real.exp (-(4 * Real.pi) * (x j)^2) +
       (x 1)^2 * (x 2)^2 * ∏ j : Fin 3, Real.exp (-(4 * Real.pi) * (x j)^2))) := by
    funext x
    ring
  rw [hassoc]
  rw [show (∫ x : Fin 3 → ℝ,
      (x 0)^2 * (x 1)^2 * ∏ j : Fin 3, Real.exp (-(4 * Real.pi) * (x j)^2) +
      ((x 1)^4 * ∏ j : Fin 3, Real.exp (-(4 * Real.pi) * (x j)^2) +
       (x 1)^2 * (x 2)^2 * ∏ j : Fin 3, Real.exp (-(4 * Real.pi) * (x j)^2))) =
      (∫ x : Fin 3 → ℝ, (x 0)^2 * (x 1)^2 * ∏ j : Fin 3,
        Real.exp (-(4 * Real.pi) * (x j)^2)) +
      (∫ x : Fin 3 → ℝ, (x 1)^4 * ∏ j : Fin 3, Real.exp (-(4 * Real.pi) * (x j)^2) +
        (x 1)^2 * (x 2)^2 * ∏ j : Fin 3, Real.exp (-(4 * Real.pi) * (x j)^2)) by
    exact integral_add h01 (h11.add h12)]
  rw [show (∫ x : Fin 3 → ℝ,
      (x 1)^4 * ∏ j : Fin 3, Real.exp (-(4 * Real.pi) * (x j)^2) +
      (x 1)^2 * (x 2)^2 * ∏ j : Fin 3, Real.exp (-(4 * Real.pi) * (x j)^2)) =
      (∫ x : Fin 3 → ℝ, (x 1)^4 * ∏ j : Fin 3, Real.exp (-(4 * Real.pi) * (x j)^2)) +
      (∫ x : Fin 3 → ℝ, (x 1)^2 * (x 2)^2 * ∏ j : Fin 3, Real.exp (-(4 * Real.pi) * (x j)^2)) by
    exact integral_add h11 h12]
  rw [show (∫ x : Fin 3 → ℝ, (x 0)^2 * (x 1)^2 * ∏ j : Fin 3,
        Real.exp (-(4 * Real.pi) * (x j)^2)) =
        (∏ i : Fin 3, (∫ t : ℝ, t^(![2,2,0] i) * Real.exp (- (4 * Real.pi) * t^2))) by
          rw [← int_prod_pow (4 * Real.pi) ![2,2,0]]
          congr 1
          funext x
          congr 1
          · rw [Fin.prod_univ_three]
            simp]
  rw [show (∫ x : Fin 3 → ℝ, (x 1)^4 * ∏ j : Fin 3,
      Real.exp (-(4 * Real.pi) * (x j)^2)) =
      (∏ i : Fin 3, (∫ t : ℝ, t^(![0,4,0] i) * Real.exp (- (4 * Real.pi) * t^2))) by
        rw [← int_prod_pow (4 * Real.pi) ![0,4,0]]
        congr 1
        funext x
        congr 1
        · rw [Fin.prod_univ_three]
          simp]
  rw [show (∫ x : Fin 3 → ℝ, (x 1)^2 * (x 2)^2 * ∏ j : Fin 3,
      Real.exp (-(4 * Real.pi) * (x j)^2)) =
      (∏ i : Fin 3, (∫ t : ℝ, t^(![0,2,2] i) * Real.exp (- (4 * Real.pi) * t^2))) by
        rw [← int_prod_pow (4 * Real.pi) ![0,2,2]]
        congr 1
        funext x
        congr 1
        · rw [Fin.prod_univ_three]
          simp]
  repeat rw [Fin.prod_univ_three]
  simp
  simp_rw [show ∀ t : ℝ, -(4 * Real.pi * t^2) = -(4 * Real.pi) * t^2 by intro t; ring]
  simp_rw [integral_gaussian (4 * Real.pi),
    int_sq_gaussian (4 * Real.pi) (by positivity),
    int_fourth_gaussian (4 * Real.pi) (by positivity)]
  have hpi : Real.pi / (4 * Real.pi) = (1 / 4 : ℝ) := by
    field_simp [Real.pi_ne_zero]
  rw [hpi]
  have hs : Real.sqrt (1 / 4) = (1 / 2 : ℝ) := by norm_num
  rw [hs]
  field_simp [Real.pi_ne_zero]
  ring

/-- The cross energy is strictly positive. -/
lemma transCrossIntegral_pos : 0 < 5 / (512 * Real.pi^2) := by positivity

/-- The affine moments of the transverse pair: the bracket-gradient moment is
    the derived gradient energy integral of u against grad(w). -/
noncomputable def transverseAffineMoments : AffineMoments :=
  { b₁₂ := longitudinalB, v := 5 / 64, a₁ := longitudinalA,
    a₂ := longitudinalA, h₁ := 0, h₂ := 0 }

/-- The transverse pair has a nonzero affine defect at every nonzero coupling,
    because its bracket moment is strictly positive. -/
theorem transverse_affine_defect_nonzero (g : ℝ) (hg : g ≠ 0) :
    0 < defectNormSq (affineDefect g ax2 transverseAffineMoments) := by
  rw [affine_defect_norm_sq]
  have hb : transverseAffineMoments.b₁₂ = longitudinalB := rfl
  have ha1 : transverseAffineMoments.a₁ = longitudinalA := rfl
  have ha2 : transverseAffineMoments.a₂ = longitudinalA := rfl
  have hv : transverseAffineMoments.v = 5 / 64 := rfl
  have hh1 : transverseAffineMoments.h₁ = 0 := rfl
  have hh2 : transverseAffineMoments.h₂ = 0 := rfl
  rw [hb, ha1, ha2, hv, hh1, hh2]
  have hc : 0 < (5 / 64 : ℝ) := by norm_num
  have hgc : g * (5 / 64 : ℝ) ≠ 0 := mul_ne_zero hg (ne_of_gt hc)
  nlinarith [sq_pos_of_ne_zero hgc]

end TransverseProfiles

section TransverseGradient

/-- The gradient of the scalar profile: grad(w) = -2 pi x w. -/
noncomputable def gradW (x : Fin 3 → ℝ) : Fin 3 → ℝ := fun i => -2 * Real.pi * x i * gaugeProfile x

/-- The cross product of the first transverse profile with grad(w). -/
lemma transU_cross_gradW (x : Fin 3 → ℝ) :
    (transU x ⨯₃ gradW x) = gaugeProfile x ^ 2 •
      ![(-2 * Real.pi) * x 0 * x 2, (-2 * Real.pi) * x 1 * x 2,
        (2 * Real.pi) * ((x 1)^2 + (x 0)^2)] := by
  ext i
  fin_cases i <;> simp [transU, gradW, cross_apply] <;> ring

lemma transU_gradW_normSq (x : Fin 3 → ℝ) :
    (∑ i, ((transU x ⨯₃ gradW x) i)^2) =
      (4 * Real.pi^2) * ((x 0)^4 + (x 1)^4 + 2 * (x 0)^2 * (x 1)^2 +
        (x 0)^2 * (x 2)^2 + (x 1)^2 * (x 2)^2) * gaugeProfile x ^ 4 := by
  rw [transU_cross_gradW]
  simp [Fin.sum_univ_three]
  ring

set_option linter.flexible false in
lemma transU_gradW_normSq_pos_at :
    0 < (∑ i, ((transU ![1, 0, 0] ⨯₃ gradW ![1, 0, 0]) i)^2) := by
  rw [transU_cross_gradW]
  simp [Fin.sum_univ_three, gaugeProfile]
  positivity


end TransverseGradient

section GradIntegral

set_option linter.flexible false in
/-- The permuted three-term cross integral, obtained by the same Fubini computation. -/
lemma permutedIntegral :
    (∫ x : Fin 3 → ℝ, (x 0)^2 * ((x 0)^2 + (x 1)^2 + (x 2)^2) * gaugeProfile x ^ 4) =
      5 / (512 * Real.pi^2) := by
  have hcongr : (fun x : Fin 3 → ℝ =>
      (x 0)^2 * ((x 0)^2 + (x 1)^2 + (x 2)^2) * gaugeProfile x ^ 4) =
      (fun x : Fin 3 → ℝ => ((x 0)^4 + (x 0)^2 * (x 1)^2 + (x 0)^2 * (x 2)^2) *
        ∏ j : Fin 3, Real.exp (-(4 * Real.pi) * (x j)^2)) := by
    funext x
    rw [gaugeProfile_pow_n 4 x]
    ring
  rw [hcongr]
  have hsplit : (fun x : Fin 3 → ℝ => ((x 0)^4 + (x 0)^2 * (x 1)^2 + (x 0)^2 * (x 2)^2) *
      ∏ j : Fin 3, Real.exp (-(4 * Real.pi) * (x j)^2)) =
      (fun x : Fin 3 → ℝ => (x 0)^4 * ∏ j : Fin 3, Real.exp (-(4 * Real.pi) * (x j)^2) +
        ((x 0)^2 * (x 1)^2 * ∏ j : Fin 3, Real.exp (-(4 * Real.pi) * (x j)^2) +
         (x 0)^2 * (x 2)^2 * ∏ j : Fin 3, Real.exp (-(4 * Real.pi) * (x j)^2))) := by
    funext x
    ring
  rw [hsplit]
  have h0 : Integrable (fun x : Fin 3 → ℝ => (x 0)^4 *
      ∏ j : Fin 3, Real.exp (-(4 * Real.pi) * (x j)^2)) :=
    integrable_coord_fourth_prod (4 * Real.pi) (by positivity) 0
  have h1 : Integrable (fun x : Fin 3 → ℝ => (x 0)^2 * (x 1)^2 *
      ∏ j : Fin 3, Real.exp (-(4 * Real.pi) * (x j)^2)) :=
    integrable_two_coord_prod (4 * Real.pi) (by positivity) 0 1 (by decide)
  have h2 : Integrable (fun x : Fin 3 → ℝ => (x 0)^2 * (x 2)^2 *
      ∏ j : Fin 3, Real.exp (-(4 * Real.pi) * (x j)^2)) :=
    integrable_two_coord_prod (4 * Real.pi) (by positivity) 0 2 (by decide)
  rw [show (∫ x : Fin 3 → ℝ, (x 0)^4 * ∏ j : Fin 3, Real.exp (-(4 * Real.pi) * (x j)^2) +
      ((x 0)^2 * (x 1)^2 * ∏ j : Fin 3, Real.exp (-(4 * Real.pi) * (x j)^2) +
       (x 0)^2 * (x 2)^2 * ∏ j : Fin 3, Real.exp (-(4 * Real.pi) * (x j)^2))) =
      (∫ x : Fin 3 → ℝ, (x 0)^4 * ∏ j : Fin 3, Real.exp (-(4 * Real.pi) * (x j)^2)) +
      (∫ x : Fin 3 → ℝ, (x 0)^2 * (x 1)^2 * ∏ j : Fin 3,
        Real.exp (-(4 * Real.pi) * (x j)^2) +
        (x 0)^2 * (x 2)^2 * ∏ j : Fin 3, Real.exp (-(4 * Real.pi) * (x j)^2)) by
    exact integral_add h0 (h1.add h2)]
  rw [show (∫ x : Fin 3 → ℝ, (x 0)^2 * (x 1)^2 * ∏ j : Fin 3, Real.exp (-(4 * Real.pi) * (x j)^2) +
      (x 0)^2 * (x 2)^2 * ∏ j : Fin 3, Real.exp (-(4 * Real.pi) * (x j)^2)) =
      (∫ x : Fin 3 → ℝ, (x 0)^2 * (x 1)^2 * ∏ j : Fin 3, Real.exp (-(4 * Real.pi) * (x j)^2)) +
      (∫ x : Fin 3 → ℝ, (x 0)^2 * (x 2)^2 * ∏ j : Fin 3, Real.exp (-(4 * Real.pi) * (x j)^2)) by
    exact integral_add h1 h2]
  rw [show (∫ x : Fin 3 → ℝ, (x 0)^4 * ∏ j : Fin 3,
      Real.exp (-(4 * Real.pi) * (x j)^2)) =
      (∏ i : Fin 3, (∫ t : ℝ, t^(![4,0,0] i) * Real.exp (-(4 * Real.pi) * t^2))) by
    rw [← int_prod_pow (4 * Real.pi) ![4,0,0]]
    congr 1
    funext x
    congr 1
    · rw [Fin.prod_univ_three]
      simp]
  rw [show (∫ x : Fin 3 → ℝ, (x 0)^2 * (x 1)^2 * ∏ j : Fin 3,
      Real.exp (-(4 * Real.pi) * (x j)^2)) =
      (∏ i : Fin 3, (∫ t : ℝ, t^(![2,2,0] i) * Real.exp (-(4 * Real.pi) * t^2))) by
    rw [← int_prod_pow (4 * Real.pi) ![2,2,0]]
    congr 1
    funext x
    congr 1
    · rw [Fin.prod_univ_three]
      simp]
  rw [show (∫ x : Fin 3 → ℝ, (x 0)^2 * (x 2)^2 * ∏ j : Fin 3,
      Real.exp (-(4 * Real.pi) * (x j)^2)) =
      (∏ i : Fin 3, (∫ t : ℝ, t^(![2,0,2] i) * Real.exp (-(4 * Real.pi) * t^2))) by
    rw [← int_prod_pow (4 * Real.pi) ![2,0,2]]
    congr 1
    funext x
    congr 1
    · rw [Fin.prod_univ_three]
      simp]
  repeat rw [Fin.prod_univ_three]
  simp
  simp_rw [show ∀ t : ℝ, -(4 * Real.pi * t^2) = -(4 * Real.pi) * t^2 by intro t; ring]
  simp_rw [integral_gaussian (4 * Real.pi),
    int_sq_gaussian (4 * Real.pi) (by positivity),
    int_fourth_gaussian (4 * Real.pi) (by positivity)]
  have hpi : Real.pi / (4 * Real.pi) = (1 / 4 : ℝ) := by field_simp [Real.pi_ne_zero]
  rw [hpi]
  have hs : Real.sqrt (1 / 4) = (1 / 2 : ℝ) := by norm_num
  rw [hs]
  field_simp [Real.pi_ne_zero]
  ring


set_option linter.flexible false in
/-- The document's gradient-of-bracket energy: integral of |u x grad(w)|^2. -/
lemma transU_gradW_integral :
    (∫ x : Fin 3 → ℝ, ∑ i, ((transU x ⨯₃ gradW x) i)^2) = 5 / 64 := by
  simp_rw [transU_gradW_normSq]
  have hcongr : (fun x : Fin 3 → ℝ => 4 * Real.pi^2 *
        ((x 0)^4 + (x 1)^4 + 2 * (x 0)^2 * (x 1)^2 + (x 0)^2 * (x 2)^2 +
          (x 1)^2 * (x 2)^2) * gaugeProfile x ^ 4) =
      (fun x : Fin 3 → ℝ => 4 * Real.pi^2 *
        (((x 1)^2 * ((x 0)^2 + (x 1)^2 + (x 2)^2)) * gaugeProfile x ^ 4 +
         ((x 0)^2 * ((x 0)^2 + (x 1)^2 + (x 2)^2)) * gaugeProfile x ^ 4)) := by
    funext x
    ring
  rw [hcongr]
  have hA0 : Integrable (fun x : Fin 3 → ℝ => (x 1)^2 * (x 0)^2 *
      ∏ j : Fin 3, Real.exp (-(4 * Real.pi) * (x j)^2)) :=
    (by simpa [mul_comm] using
      (integrable_two_coord_prod (4 * Real.pi) (by positivity) 0 1 (by decide)))
  have hA1 : Integrable (fun x : Fin 3 → ℝ => (x 1)^4 *
      ∏ j : Fin 3, Real.exp (-(4 * Real.pi) * (x j)^2)) :=
    integrable_coord_fourth_prod (4 * Real.pi) (by positivity) 1
  have hA2 : Integrable (fun x : Fin 3 → ℝ => (x 1)^2 * (x 2)^2 *
      ∏ j : Fin 3, Real.exp (-(4 * Real.pi) * (x j)^2)) :=
    integrable_two_coord_prod (4 * Real.pi) (by positivity) 1 2 (by decide)
  have hB0 : Integrable (fun x : Fin 3 → ℝ => (x 0)^4 *
      ∏ j : Fin 3, Real.exp (-(4 * Real.pi) * (x j)^2)) :=
    integrable_coord_fourth_prod (4 * Real.pi) (by positivity) 0
  have hB1 : Integrable (fun x : Fin 3 → ℝ => (x 0)^2 * (x 1)^2 *
      ∏ j : Fin 3, Real.exp (-(4 * Real.pi) * (x j)^2)) :=
    integrable_two_coord_prod (4 * Real.pi) (by positivity) 0 1 (by decide)
  have hB2 : Integrable (fun x : Fin 3 → ℝ => (x 0)^2 * (x 2)^2 *
      ∏ j : Fin 3, Real.exp (-(4 * Real.pi) * (x j)^2)) :=
    integrable_two_coord_prod (4 * Real.pi) (by positivity) 0 2 (by decide)
  have hA : Integrable (fun x : Fin 3 → ℝ =>
      ((x 1)^2 * ((x 0)^2 + (x 1)^2 + (x 2)^2)) * gaugeProfile x ^ 4) := by
    refine (((hA0.add hA1).add hA2)).congr (Filter.Eventually.of_forall ?_)
    intro x
    change (x 1)^2 * (x 0)^2 * ∏ j : Fin 3, Real.exp (-(4 * Real.pi) * (x j)^2) +
      (x 1)^4 * ∏ j : Fin 3, Real.exp (-(4 * Real.pi) * (x j)^2) +
      (x 1)^2 * (x 2)^2 * ∏ j : Fin 3, Real.exp (-(4 * Real.pi) * (x j)^2) =
      (x 1)^2 * ((x 0)^2 + (x 1)^2 + (x 2)^2) * gaugeProfile x ^ 4
    rw [gaugeProfile_pow_n 4 x]
    ring
  have hB : Integrable (fun x : Fin 3 → ℝ =>
      ((x 0)^2 * ((x 0)^2 + (x 1)^2 + (x 2)^2)) * gaugeProfile x ^ 4) := by
    refine (((hB0.add hB1).add hB2)).congr (Filter.Eventually.of_forall ?_)
    intro x
    change (x 0)^4 * ∏ j : Fin 3, Real.exp (-(4 * Real.pi) * (x j)^2) +
      (x 0)^2 * (x 1)^2 * ∏ j : Fin 3, Real.exp (-(4 * Real.pi) * (x j)^2) +
      (x 0)^2 * (x 2)^2 * ∏ j : Fin 3, Real.exp (-(4 * Real.pi) * (x j)^2) =
      (x 0)^2 * ((x 0)^2 + (x 1)^2 + (x 2)^2) * gaugeProfile x ^ 4
    rw [gaugeProfile_pow_n 4 x]
    ring
  have hA' : Integrable (fun x : Fin 3 → ℝ => 4 * Real.pi^2 *
      (((x 1)^2 * ((x 0)^2 + (x 1)^2 + (x 2)^2)) * gaugeProfile x ^ 4)) :=
    hA.const_mul (4 * Real.pi^2)
  have hB' : Integrable (fun x : Fin 3 → ℝ => 4 * Real.pi^2 *
      (((x 0)^2 * ((x 0)^2 + (x 1)^2 + (x 2)^2)) * gaugeProfile x ^ 4)) :=
    hB.const_mul (4 * Real.pi^2)
  rw [show (fun x : Fin 3 → ℝ => 4 * Real.pi^2 *
      (((x 1)^2 * ((x 0)^2 + (x 1)^2 + (x 2)^2)) * gaugeProfile x ^ 4 +
       ((x 0)^2 * ((x 0)^2 + (x 1)^2 + (x 2)^2)) * gaugeProfile x ^ 4)) =
      (fun x : Fin 3 → ℝ => (4 * Real.pi^2 *
        (((x 1)^2 * ((x 0)^2 + (x 1)^2 + (x 2)^2)) * gaugeProfile x ^ 4)) +
       (4 * Real.pi^2 * (((x 0)^2 * ((x 0)^2 + (x 1)^2 + (x 2)^2)) * gaugeProfile x ^ 4))) by
    funext x
    ring]
  rw [integral_add hA' hB']
  rw [integral_const_mul, integral_const_mul]
  rw [show (∫ x : Fin 3 → ℝ, ((x 1)^2 * ((x 0)^2 + (x 1)^2 + (x 2)^2)) * gaugeProfile x ^ 4) =
      5 / (512 * Real.pi^2) by
    simpa [transCrossNormSq, mul_comm, mul_left_comm, mul_assoc] using transCrossIntegral]
  rw [permutedIntegral]
  field_simp [Real.pi_ne_zero]
  ring

end GradIntegral

section ScaleInvariance

/-- The dilated scalar profile w_c(x) = exp(-pi c |x|^2). -/
noncomputable def gaugeProfileC (c : ℝ) (x : Fin 3 → ℝ) : ℝ :=
  ∏ j, Real.exp (-(Real.pi * c) * (x j)^2)

/-- At c=1 the dilated profile is the original one. -/
lemma gaugeProfileC_one : gaugeProfileC 1 = gaugeProfile := by
  funext x
  simp [gaugeProfileC, gaugeProfile]

/-- Powers of the dilated profile exponentiate the coordinate sum. -/
lemma gaugeProfileC_pow (c : ℝ) (n : ℕ) (x : Fin 3 → ℝ) :
    gaugeProfileC c x ^ n = ∏ j, Real.exp (-((n : ℝ) * Real.pi * c) * (x j)^2) := by
  rw [gaugeProfileC, ← Finset.prod_pow]
  apply Finset.prod_congr rfl
  intro j _
  rw [← Real.exp_nat_mul]
  congr 1
  ring

/-- Gradient mass density of the dilated profile. -/
noncomputable def gradProfileSqC (c : ℝ) (x : Fin 3 → ℝ) : ℝ :=
  ∑ i, (2 * Real.pi * c * x i * gaugeProfileC c x)^2

/-- The n-th moment of the dilated profile against its gradient mass. -/
noncomputable def gradProfileMassC (c : ℝ) (n : ℕ) : ℝ :=
  ∫ x, gaugeProfileC c x ^ n * gradProfileSqC c x

/-- The dilated moment written with the undilated gradient weight. -/
lemma gradProfileMassC_eq (c : ℝ) (n : ℕ) :
    gradProfileMassC c n = c^2 * ∫ x : Fin 3 → ℝ, ∑ i : Fin 3,
      (2 * Real.pi * x i)^2 * ∏ j : Fin 3,
        Real.exp (-(((n : ℝ) + 2) * Real.pi * c) * (x j)^2) := by
  unfold gradProfileMassC gradProfileSqC
  rw [← integral_const_mul]
  congr 1
  funext x
  rw [gaugeProfileC_pow c n x]
  simp_rw [mul_pow]
  rw [gaugeProfileC_pow c 2 x]
  rw [Finset.mul_sum]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hprod : (∏ j : Fin 3, Real.exp (-((n : ℝ) * Real.pi * c) * (x j)^2)) *
      (∏ j : Fin 3, Real.exp (-(2 * Real.pi * c) * (x j)^2)) =
      ∏ j : Fin 3, Real.exp (-(((n : ℝ) + 2) * Real.pi * c) * (x j)^2) := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro j _
    rw [← Real.exp_add]
    congr 1
    ring
  rw [← hprod]
  ring

/-- Unweighted dilated gradient mass. -/
lemma gradProfileMassC_zero (c : ℝ) (hc : 0 < c) :
    gradProfileMassC c 0 = c^2 * 12 * Real.pi^2 *
      (Real.sqrt (Real.pi / (2 * Real.pi * c)) / (2 * (2 * Real.pi * c))) *
      (Real.sqrt (Real.pi / (2 * Real.pi * c)))^2 := by
  rw [gradProfileMassC_eq c 0]
  norm_num
  simp_rw [show ∀ t : ℝ, -(2 * Real.pi * c * t^2) = -(2 * Real.pi * c) * t^2 by intro t; ring]
  rw [int_grad_weight (2 * Real.pi * c) (by positivity)]
  ring

/-- First weighted dilated gradient mass. -/
lemma gradProfileMassC_one (c : ℝ) (hc : 0 < c) :
    gradProfileMassC c 1 = c^2 * 12 * Real.pi^2 *
      (Real.sqrt (Real.pi / (3 * Real.pi * c)) / (2 * (3 * Real.pi * c))) *
      (Real.sqrt (Real.pi / (3 * Real.pi * c)))^2 := by
  rw [gradProfileMassC_eq c 1]
  norm_num
  simp_rw [show ∀ t : ℝ, -(3 * Real.pi * c * t^2) = -(3 * Real.pi * c) * t^2 by intro t; ring]
  rw [int_grad_weight (3 * Real.pi * c) (by positivity)]
  ring

/-- Second weighted dilated gradient mass. -/
lemma gradProfileMassC_two (c : ℝ) (hc : 0 < c) :
    gradProfileMassC c 2 = c^2 * 12 * Real.pi^2 *
      (Real.sqrt (Real.pi / (4 * Real.pi * c)) / (2 * (4 * Real.pi * c))) *
      (Real.sqrt (Real.pi / (4 * Real.pi * c)))^2 := by
  rw [gradProfileMassC_eq c 2]
  norm_num
  simp_rw [show ∀ t : ℝ, -(4 * Real.pi * c * t^2) = -(4 * Real.pi * c) * t^2 by intro t; ring]
  rw [int_grad_weight (4 * Real.pi * c) (by positivity)]
  ring


end ScaleInvariance

section ScaleRatios

lemma gradProfileMassC_ratio_one (c : ℝ) (hc : 0 < c) :
    gradProfileMassC c 1 / gradProfileMassC c 0 = (4 / 9 : ℝ) * Real.sqrt (2 / 3) := by
  rw [gradProfileMassC_one c hc, gradProfileMassC_zero c hc]
  have h2eq : Real.pi / (2 * Real.pi * c) = 1 / (2 * c) := by field_simp [Real.pi_ne_zero]
  have h3eq : Real.pi / (3 * Real.pi * c) = 1 / (3 * c) := by field_simp [Real.pi_ne_zero]
  rw [h2eq, h3eq]
  have hs2 : (Real.sqrt (1 / (2 * c)))^2 = 1 / (2 * c) := Real.sq_sqrt (by positivity)
  have hs3 : (Real.sqrt (1 / (3 * c)))^2 = 1 / (3 * c) := Real.sq_sqrt (by positivity)
  have hr2 : (Real.sqrt (2 / 3))^2 = (2 / 3 : ℝ) := Real.sq_sqrt (by norm_num)
  have hratio_sq : (Real.sqrt (1 / (3 * c)) / Real.sqrt (1 / (2 * c)))^2 = (2 / 3 : ℝ) := by
    rw [div_pow, hs3, hs2]
    field_simp [hc.ne']
  have hratio : Real.sqrt (1 / (3 * c)) / Real.sqrt (1 / (2 * c)) = Real.sqrt (2 / 3) := by
    have hnn : 0 ≤ Real.sqrt (1 / (3 * c)) / Real.sqrt (1 / (2 * c)) := by positivity
    nlinarith [Real.sqrt_nonneg (2 / 3)]
  have h2pos : Real.sqrt (1 / (2 * c)) ≠ 0 := by positivity
  have h3pos : Real.sqrt (1 / (3 * c)) ≠ 0 := by positivity
  have hmain : (c^2 * 12 * Real.pi^2 * (Real.sqrt (1 / (3 * c)) / (2 * (3 * Real.pi * c))) *
        (Real.sqrt (1 / (3 * c)))^2) /
      (c^2 * 12 * Real.pi^2 * (Real.sqrt (1 / (2 * c)) / (2 * (2 * Real.pi * c))) *
        (Real.sqrt (1 / (2 * c)))^2) =
      (2 / 3 : ℝ) * (Real.sqrt (1 / (3 * c)) / Real.sqrt (1 / (2 * c)))^3 := by
    field_simp [Real.pi_ne_zero, hc.ne', h2pos, h3pos]
  rw [hmain, hratio]
  rw [show (Real.sqrt (2 / 3)) ^ 3 = (2 / 3 : ℝ) * Real.sqrt (2 / 3) by
    calc
      (Real.sqrt (2 / 3)) ^ 3 = Real.sqrt (2 / 3) * (Real.sqrt (2 / 3)) ^ 2 := by ring
      _ = Real.sqrt (2 / 3) * (2 / 3) := by rw [hr2]
      _ = (2 / 3 : ℝ) * Real.sqrt (2 / 3) := by ring]
  ring

lemma gradProfileMassC_ratio_two (c : ℝ) (hc : 0 < c) :
    gradProfileMassC c 2 / gradProfileMassC c 0 = Real.sqrt 2 / 8 := by
  rw [gradProfileMassC_two c hc, gradProfileMassC_zero c hc]
  have h2eq : Real.pi / (2 * Real.pi * c) = 1 / (2 * c) := by field_simp [Real.pi_ne_zero]
  have h4eq : Real.pi / (4 * Real.pi * c) = 1 / (4 * c) := by field_simp [Real.pi_ne_zero]
  rw [h2eq, h4eq]
  have hs2 : (Real.sqrt (1 / (2 * c)))^2 = 1 / (2 * c) := Real.sq_sqrt (by positivity)
  have hs4 : (Real.sqrt (1 / (4 * c)))^2 = 1 / (4 * c) := Real.sq_sqrt (by positivity)
  have hr2 : (Real.sqrt (1 / 2))^2 = (1 / 2 : ℝ) := Real.sq_sqrt (by norm_num)
  have hratio_sq : (Real.sqrt (1 / (4 * c)) / Real.sqrt (1 / (2 * c)))^2 = (1 / 2 : ℝ) := by
    rw [div_pow, hs4, hs2]
    field_simp [hc.ne']
    norm_num
  have hratio : Real.sqrt (1 / (4 * c)) / Real.sqrt (1 / (2 * c)) = Real.sqrt (1 / 2) := by
    have hnn : 0 ≤ Real.sqrt (1 / (4 * c)) / Real.sqrt (1 / (2 * c)) := by positivity
    nlinarith [Real.sqrt_nonneg (1 / 2)]
  have h2pos : Real.sqrt (1 / (2 * c)) ≠ 0 := by positivity
  have h4pos : Real.sqrt (1 / (4 * c)) ≠ 0 := by positivity
  have hmain : (c^2 * 12 * Real.pi^2 * (Real.sqrt (1 / (4 * c)) / (2 * (4 * Real.pi * c))) *
        (Real.sqrt (1 / (4 * c)))^2) /
      (c^2 * 12 * Real.pi^2 * (Real.sqrt (1 / (2 * c)) / (2 * (2 * Real.pi * c))) *
        (Real.sqrt (1 / (2 * c)))^2) =
      (1 / 2 : ℝ) * (Real.sqrt (1 / (4 * c)) / Real.sqrt (1 / (2 * c)))^3 := by
    field_simp [Real.pi_ne_zero, hc.ne', h2pos, h4pos]
    norm_num
  rw [hmain, hratio]
  have hs2root : (Real.sqrt 2)^2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
  have hsqrt2 : Real.sqrt 2 = 2 * Real.sqrt (1 / 2) := by
    have hsq : (Real.sqrt 2)^2 = (2 * Real.sqrt (1 / 2))^2 := by
      nlinarith [hs2root, hr2]
    have hn2 : 0 ≤ 2 * Real.sqrt (1 / 2) := by nlinarith [Real.sqrt_nonneg (1 / 2)]
    exact (sq_eq_sq₀ (Real.sqrt_nonneg 2) hn2).mp hsq
  rw [show (Real.sqrt (1 / 2)) ^ 3 = (1 / 2 : ℝ) * Real.sqrt (1 / 2) by
    calc
      (Real.sqrt (1 / 2)) ^ 3 = Real.sqrt (1 / 2) * (Real.sqrt (1 / 2)) ^ 2 := by ring
      _ = Real.sqrt (1 / 2) * (1 / 2) := by rw [hr2]
      _ = (1 / 2 : ℝ) * Real.sqrt (1 / 2) := by ring]
  rw [hsqrt2]
  ring

end ScaleRatios

section GapConstant
/-- The moment gap that drives the affine defect is the same at every scale. -/
theorem scale_moment_gap_constant (c : ℝ) (hc : 0 < c) :
    (gradProfileMassC c 2 / gradProfileMassC c 0) -
        (gradProfileMassC c 1 / gradProfileMassC c 0)^2 =
      longitudinalB - longitudinalA ^ 2 := by
  rw [gradProfileMassC_ratio_two c hc, gradProfileMassC_ratio_one c hc,
    longitudinalB_eq, longitudinalA_eq]
end GapConstant

section DefectAtScale

/-- The affine moments at an arbitrary dilation, using the two normalized
    gradient moments and no bracket gradient. -/
noncomputable def affineMomentsAtScale (c : ℝ) : AffineMoments :=
  { b₁₂ := gradProfileMassC c 2 / gradProfileMassC c 0,
    v := 0,
    a₁ := gradProfileMassC c 1 / gradProfileMassC c 0,
    a₂ := gradProfileMassC c 1 / gradProfileMassC c 0,
    h₁ := 0,
    h₂ := 0 }

set_option linter.flexible false in
/-- The affine defect is strictly positive at every dilation and coupling. -/
theorem affine_defect_pos_at_scale (c : ℝ) (hc : 0 < c) (g : ℝ) (hg : g ≠ 0) :
    0 < defectNormSq (affineDefect g ax2 (affineMomentsAtScale c)) := by
  rw [affine_defect_norm_sq]
  have hgap := scale_moment_gap_constant c hc
  have hb : (affineMomentsAtScale c).b₁₂ =
      gradProfileMassC c 2 / gradProfileMassC c 0 := rfl
  have ha : (affineMomentsAtScale c).a₁ =
      gradProfileMassC c 1 / gradProfileMassC c 0 := rfl
  have ha2 : (affineMomentsAtScale c).a₂ =
      gradProfileMassC c 1 / gradProfileMassC c 0 := rfl
  have hv : (affineMomentsAtScale c).v = 0 := rfl
  have hh1 : (affineMomentsAtScale c).h₁ = 0 := rfl
  have hh2 : (affineMomentsAtScale c).h₂ = 0 := rfl
  rw [hb, ha, ha2, hv, hh1, hh2]
  rw [show (gradProfileMassC c 1 / gradProfileMassC c 0) *
      (gradProfileMassC c 1 / gradProfileMassC c 0) =
      (gradProfileMassC c 1 / gradProfileMassC c 0)^2 by ring]
  rw [hgap]
  simp
  have hd : 0 < longitudinalB - longitudinalA ^ 2 := longitudinal_variance_pos
  have hprod : g ^ 2 * (longitudinalB - longitudinalA ^ 2) ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 hg) (ne_of_gt hd)
  exact sq_pos_of_ne_zero hprod

/-- A refinement family that keeps the unit-scale longitudinal gap has a
    rank-independent positive residual at every scale. -/
theorem affine_residual_uniform_at_scale (M : ℕ → AffineMoments)
    (hgap : ∀ m, longitudinalB - longitudinalA ^ 2 ≤
      (M m).b₁₂ - (M m).a₁ * (M m).a₂) (g : ℝ) (m : ℕ) :
    (g ^ 2 * (longitudinalB - longitudinalA ^ 2)) ^ 2 ≤
      defectNormSq (affineDefect g ax2 (M m)) := by
  apply affine_defect_uniform_in_rank M (longitudinalB - longitudinalA ^ 2) g hgap
  exact longitudinal_variance_pos.le

end DefectAtScale

end BookProof.YangMillsMagneticPacket
