import BookProof.Phi4.ChapterScalarFourierIntegral
import BookProof.Toolbox.ChapterFockNumberPreservingGap

/-!
# The two-amplitude packet form for the scalar λφ⁴ wall

`PHI4_FORMALIZATION_PLAN.md`, “Next proofs for the Lean4 specialist”, item 2, asks for the
finite *packet amplitude* model on a common Mehler core: the spatial Gram matrix, the dual
kinetic metric, the gradient matrix and the wall Gram matrix, together with the matrix element
that changes both occupations by two.

Two real Schwartz packets `χ₀, χ₁` on the continuous momentum space `V` span the two-amplitude
model.  Every object below is an integral over `V`; nothing is discretized, and the packets are
carried as complex Schwartz functions so the Fourier chapter's API applies (the intended packets
are real-valued).

* `packetPair`, `packetGram` — the spatial Gram matrix `Gᵢⱼ = ∫ χᵢ χⱼ`;
* `packetKinetic`, `packetKineticMat` — the kinetic Gram matrix `Kᵢⱼ = ½ Σ_m ∫ ∂_m χᵢ ∂_m χⱼ`
  in an orthonormal frame, and the dual metric `G⁻¹ K` with the identity `G · (G⁻¹K) = K`;
* `packetGradient` — the directional gradient matrices `Dᵢⱼ(m) = ∫ χᵢ ∂_m χⱼ`;
* `packetWall` — the localized double-well Gram matrix
  `Wᵢⱼ = (λ/4) ∫ χᵢ χⱼ (Φ² − v²)²`;
* `packetMixed` — the both-occupations-by-two element `(λ/4) ∫ χ₀² χ₁²`, proved to be the
  ordered product of the two squared packets, with its Gram-normalized form invariant under
  independent rescalings of the packets.

## The ordered quantum operator

The second half of the module turns the `2 × 2` packet data into an operator on the bosonic
Fock space of the corpus (`FockAlg` / `Fock`), reusing the toolbox chain of
`ChapterFockNumberPreservingGap` rather than rebuilding it:

* `packetModeCol` — the one-particle matrix of the packet block on the first two modes
  (column `0` is `a e₀ + b e₁`, column `1` is `conj b e₀ + c e₁`);
* **`packetQuantumOp`** — the *ordered* operator, the normal-ordered `Σ_{j,k} h_{jk} a†_j a_k`
  obtained as the second quantization `dΓ` of that matrix, so the ordering is the one the
  corpus already uses (creation on the left);
* **`isHermCol_packetModeCol`**, `packetQuantumOp_symmetricOn` — the operator is Hermitian and
  symmetric on the finite-occupation domain;
* **`isPosCol_of_block`**, **`isPosCol_packetModeCol`**, **`packetQuantumOp_quadForm_nonneg`** —
  the `2 × 2` positive-semidefiniteness criterion (`a, c ≥ 0`, `‖b‖² ≤ a c`) lifts to
  `IsPosCol`, hence to nonnegative quadratic form on the whole domain;
* **`packetQuantumOp_vac`** — the vacuum is annihilated, so the vacuum energy is `0`;
* **`packetQuantumOp_domain_dense`**, **`packetQuantumOp_isPositiveSelfAdjointExtension`** — the
  domain is the finite-occupation core, dense in the Fock space, and the operator has a
  positive self-adjoint (Friedrichs) extension.
* **`packetExchangeOp`** = `a†₁a†₁a₀a₀`, the number-changing both-occupations-by-two term, with
  `packetExchangeOpAdjoint` = `a†₀a†₀a₁a₁`.  `inner_packetExchangeOp_left` proves neither is
  symmetric on its own — each is the adjoint of the other — while `inner_packetExchange_symm`
  proves the symmetrized sum `a†₁a†₁a₀a₀ + a†₀a†₀a₁a₁` is symmetric.
* `packetBlockNumbers`, **`PacketBlockPSD`**, **`packetQuantumOpOfPackets`** — the block entries
  filled with the packet integrals (`packetKineticMat` diagonals plus `packetWall` diagonals,
  off-diagonal the kinetic mixing), and the scalar certificate (`0 ≤ a`, `0 ≤ c`,
  `‖b‖² ≤ a c`) from which the operator's positivity and Friedrichs extension follow.
* **`KineticGramPSD`**, **`WallDiagonalNonneg`**, **`packetBlockPSD_of_inputs`** — the
  certificate itself, reduced to the Cauchy–Schwarz property of the kinetic matrix and the
  nonnegativity of the wall diagonals; **`packetQuantumOpOfPackets_quadForm_nonneg_of_inputs`**
  and **`packetQuantumOpOfPackets_isPositiveSelfAdjointExtension_of_inputs`** consume those.
* **`IsRealValued`**, `re_integral_eq_of_pointwise`, `re_integral_nonneg_of_pointwise`,
  `IsRealValued.lineDeriv`, `memLp_re_schwartz`, `inner_toLp`,
  **`packetWallDiagonalNonneg`**, `packetKinetic_diagonal_re_nonneg`,
  **`kineticGramPSD_of_real`**, **`packetBlockPSD_of_kineticGramPSD`**,
  `packetQuantumOpOfPackets_isPositiveSelfAdjointExtension_of_kinetic` — reality formalized and
  passing through `∂_`, and both halves of the certificate proved for real packets: the wall
  diagonals directly, and the kinetic off-diagonal by Cauchy–Schwarz in `ι → L²`.

## Boundary

The first half is the finite *classical* packet form, and the second half is the ordered
operator of a **two-mode truncation**.  The block entries are now instantiated with the packet
integrals (`packetKineticMat` and `packetWall`), and the scalar certificate `PacketBlockPSD` is
discharged by `packetBlockPSD_of_kineticGramPSD` for real packets.
Reality is formalized (`IsRealValued`, the integral lemmas `re_integral_eq_of_pointwise` and
`re_integral_nonneg_of_pointwise`, and the pointwise identities for the squares), and it passes
through the Schwartz derivative `∂_` (`IsRealValued.lineDeriv`).  It proves the **wall half
outright**: `packetWallDiagonalNonneg` (`WallDiagonalNonneg` for `λ ≥ 0` and a real profile).  The
kinetic matrix is then a genuine Gram matrix, `kineticGramPSD_of_real`: all three entries are
half the `L²` inner product of the gradients in `ι → L²`, so the Cauchy–Schwarz clause
`‖K₀₁‖² ≤ K₀₀ K₁₁` follows from `real_inner_mul_inner_self_le` summed over the frame.  Hence
`packetBlockPSD_of_kineticGramPSD` has only `λ ≥ 0` and reality as hypotheses.
The number-changing `a†₁a†₁a₀a₀` exchange term is built
and symmetrized, but it is *not* added to `packetQuantumOp` — that operator stays number
preserving, as `dΓ` is.  Also not built: any convergence of the two-mode model to the continuum
theory, and the identification of the packet modes with the Schwartz profiles beyond the matrix
entries.  Those are items 3 and 4 of the plan.
-/

namespace BookProof.Phi4

open MeasureTheory SchwartzMap
open BookProof.NsAdvectionConvolution LineDeriv
open BookProof.FockSecondQuantization BookProof.FockNumberPreservingGap
open BookProof.FarisLavine BookProof.NavierStokesFlow BookProof.FockOneParticleGap
open BookProof.YangMillsFriedrichs

noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

/-! ## The spatial Gram matrix -/

/-- The unconjugated `L²` pairing of two (real) packets. -/
def packetPair (f χ : 𝓢(V, ℂ)) : ℂ := ∫ x, f x * χ x

/-- The pairing of two Schwartz packets is integrable. -/
theorem integrable_packet_mul (f χ : 𝓢(V, ℂ)) : Integrable (fun x => f x * χ x) := by
  have h : (fun x => f x * χ x)
      = fun x => (SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ) f χ) x := by
    ext x
    simp [SchwartzMap.pairing_apply_apply]
  rw [h]
  exact (SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ) f χ).integrable

/-- The packet pairing is symmetric. -/
theorem packetPair_comm (f χ : 𝓢(V, ℂ)) : packetPair f χ = packetPair χ f := by
  rw [packetPair, packetPair]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x => mul_comm _ _)

/-- The packet pairing scales by the product of the scalar factors. -/
theorem packetPair_smul_smul (c d : ℂ) (f χ : 𝓢(V, ℂ)) :
    packetPair (c • f) (d • χ) = c * d * packetPair f χ := by
  have h : (fun x => (c • f) x * (d • χ) x) = fun x => c * d * (f x * χ x) := by
    ext x
    simp only [SchwartzMap.smul_apply, smul_eq_mul]
    ring
  rw [packetPair, h, integral_const_mul]
  rfl

/-- The two packets as a family indexed by `Fin 2`. -/
def packetFamily (χ₀ χ₁ : 𝓢(V, ℂ)) : Fin 2 → 𝓢(V, ℂ) := ![χ₀, χ₁]

/-- **The spatial Gram matrix** `Gᵢⱼ = ⟪χᵢ, χⱼ⟫` of the two packets. -/
def packetGram (χ₀ χ₁ : 𝓢(V, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j => packetPair (packetFamily χ₀ χ₁ i) (packetFamily χ₀ χ₁ j)

@[simp] theorem packetGram_apply (χ₀ χ₁ : 𝓢(V, ℂ)) (i j : Fin 2) :
    packetGram χ₀ χ₁ i j = packetPair (packetFamily χ₀ χ₁ i) (packetFamily χ₀ χ₁ j) := rfl

/-- The Gram matrix is symmetric, because the packet pairing is. -/
theorem packetGram_isSymm (χ₀ χ₁ : 𝓢(V, ℂ)) : (packetGram χ₀ χ₁).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply]
  fin_cases i <;> fin_cases j <;>
    simp [packetGram, packetFamily, packetPair_comm]

/-! ## The kinetic metric and its dual -/

/-- **The kinetic Gram matrix** in an orthonormal frame:
`K(f, χ) = ½ Σ_m ∫ (∂_m f) (∂_m χ)`. -/
def packetKinetic {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ V)
    (f χ : 𝓢(V, ℂ)) : ℂ :=
  (1 / 2 : ℂ) * ∑ m : ι,
    ∫ x, (∂_{b m} f : 𝓢(V, ℂ)) x * (∂_{b m} χ : 𝓢(V, ℂ)) x

/-- The kinetic metric is symmetric. -/
theorem packetKinetic_comm {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ V)
    (f χ : 𝓢(V, ℂ)) : packetKinetic b f χ = packetKinetic b χ f := by
  simp only [packetKinetic]
  congr 1
  refine Finset.sum_congr rfl fun m _ => ?_
  exact integral_congr_ae (Filter.Eventually.of_forall fun x => mul_comm _ _)

/-- The kinetic Gram matrix of the two packets. -/
def packetKineticMat {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ V)
    (χ₀ χ₁ : 𝓢(V, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j => packetKinetic b (packetFamily χ₀ χ₁ i) (packetFamily χ₀ χ₁ j)

/-- The kinetic matrix is symmetric. -/
theorem packetKineticMat_isSymm {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ V)
    (χ₀ χ₁ : 𝓢(V, ℂ)) : (packetKineticMat b χ₀ χ₁).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, packetKineticMat, Matrix.of_apply]
  exact packetKinetic_comm b _ _

/-- **The dual kinetic metric** `G⁻¹ K`: the kinetic form in the amplitude coordinates dual
to the packet coefficients. -/
def packetDualKinetic {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ V)
    (χ₀ χ₁ : 𝓢(V, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ :=
  (packetGram χ₀ χ₁)⁻¹ * packetKineticMat b χ₀ χ₁

/-- **The dual metric is the inverse of the Gram matrix applied to the kinetic matrix**:
whenever the packets are linearly independent (`det G` a unit), `G · (G⁻¹K) = K`.  This is
the statement that the packet masses and the kinetic form are transported together rather
than projected separately. -/
theorem packetGram_mul_packetDualKinetic {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ V) (χ₀ χ₁ : 𝓢(V, ℂ))
    (h : IsUnit (packetGram χ₀ χ₁).det) :
    packetGram χ₀ χ₁ * packetDualKinetic b χ₀ χ₁ = packetKineticMat b χ₀ χ₁ := by
  rw [packetDualKinetic, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ h, Matrix.one_mul]

/-! ## The gradient matrix -/

/-- **The gradient matrix in the direction `m`**: `Dᵢⱼ(m) = ∫ χᵢ ∂_m χⱼ`. -/
def packetGradient (m : V) (χ₀ χ₁ : 𝓢(V, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j =>
    ∫ x, packetFamily χ₀ χ₁ i x * (∂_{m} (packetFamily χ₀ χ₁ j) : 𝓢(V, ℂ)) x

/-! ## The wall Gram matrix -/

/-- **The localized double-well Gram matrix** of the two packets against a profile `Φ`:
`Wᵢⱼ = (λ/4) ∫ χᵢ χⱼ (Φ² − v²)²`.  This is the quadratic form of the localized wall
`localizedWall`, with the full quartic weight kept in one piece. -/
def packetWall (lam v : ℝ) (Φ χ₀ χ₁ : 𝓢(V, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j => ((lam : ℂ) / 4) *
    ∫ x, packetFamily χ₀ χ₁ i x * packetFamily χ₀ χ₁ j x *
      ((Φ x) ^ 2 - ((v : ℂ)) ^ 2) ^ 2

/-- The wall matrix is symmetric. -/
theorem packetWall_isSymm (lam v : ℝ) (Φ χ₀ χ₁ : 𝓢(V, ℂ)) :
    (packetWall lam v Φ χ₀ χ₁).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, packetWall, Matrix.of_apply]
  congr 1
  exact integral_congr_ae (Filter.Eventually.of_forall fun x => by ring)

/-! ## The mixed matrix element changing both occupations by two -/

/-- **The both-occupations-by-two matrix element** `(λ/4) ∫ χ₀² χ₁²`.  This is the
coefficient that multiplies `a²b²` in the wall energy of a two-amplitude packet
`a χ₀ + b χ₁`; it changes each packet's occupation by two. -/
def packetMixed (lam : ℝ) (χ₀ χ₁ : 𝓢(V, ℂ)) : ℂ :=
  ((lam : ℂ) / 4) * ∫ x, (χ₀ x) ^ 2 * (χ₁ x) ^ 2

/-- The mixed element is symmetric in the two packets. -/
theorem packetMixed_comm (lam : ℝ) (χ₀ χ₁ : 𝓢(V, ℂ)) :
    packetMixed lam χ₀ χ₁ = packetMixed lam χ₁ χ₀ := by
  rw [packetMixed, packetMixed]
  congr 1
  exact integral_congr_ae (Filter.Eventually.of_forall fun x => mul_comm _ _)

/-- **The mixed element is the full ordered product before projection**: the product of the
two squared packets is the square of their product, so the coefficient keeps both factors
`χ₀²` and `χ₁²` rather than a projected or normal-ordered contraction. -/
theorem packetMixed_eq_ordered_product (lam : ℝ) (χ₀ χ₁ : 𝓢(V, ℂ)) :
    packetMixed lam χ₀ χ₁ = ((lam : ℂ) / 4) * ∫ x, (χ₀ x * χ₁ x) ^ 2 := by
  rw [packetMixed]
  congr 1
  exact integral_congr_ae (Filter.Eventually.of_forall fun x => by ring)

/-- The mixed element scales by the square of the product of the packet scalings. -/
theorem packetMixed_smul (lam : ℝ) (c d : ℂ) (χ₀ χ₁ : 𝓢(V, ℂ)) :
    packetMixed lam (c • χ₀) (d • χ₁) = (c * d) ^ 2 * packetMixed lam χ₀ χ₁ := by
  have h : (fun x => ((c • χ₀) x) ^ 2 * ((d • χ₁) x) ^ 2)
      = fun x => (c * d) ^ 2 * ((χ₀ x) ^ 2 * (χ₁ x) ^ 2) := by
    ext x
    simp only [SchwartzMap.smul_apply, smul_eq_mul]
    ring
  rw [packetMixed, packetMixed, h, integral_const_mul]
  ring

/-- **The Gram-normalized mixed element**: the matrix element divided by both packet masses. -/
def packetNormalizedMixed (lam : ℝ) (χ₀ χ₁ : 𝓢(V, ℂ)) : ℂ :=
  packetMixed lam χ₀ χ₁ / (packetPair χ₀ χ₀ * packetPair χ₁ χ₁)

/-- **The normalized mixed element is invariant under independent rescalings of the packets.**
This is the Gram normalization the plan asks to retain: the coefficient belongs to the
normalized packets, not to the raw profile functions. -/
theorem packetNormalizedMixed_smul (lam : ℝ) (c d : ℂ) (χ₀ χ₁ : 𝓢(V, ℂ))
    (hc : c ≠ 0) (hd : d ≠ 0)
    (h₀ : packetPair χ₀ χ₀ ≠ 0) (h₁ : packetPair χ₁ χ₁ ≠ 0) :
    packetNormalizedMixed lam (c • χ₀) (d • χ₁) = packetNormalizedMixed lam χ₀ χ₁ := by
  rw [packetNormalizedMixed, packetNormalizedMixed, packetMixed_smul,
    packetPair_smul_smul, packetPair_smul_smul]
  have hc' : c * c ≠ 0 := mul_ne_zero hc hc
  have hd' : d * d ≠ 0 := mul_ne_zero hd hd
  field_simp


/-- The one-particle matrix of a `2 × 2` Hermitian packet matrix on the first two modes. -/
def packetModeCol (a c : ℝ) (b : ℂ) : ℕ → (ℕ →₀ ℂ) :=
  fun k => if k = 0 then Finsupp.single 0 (a : ℂ) + Finsupp.single 1 b
    else if k = 1 then Finsupp.single 0 ((starRingEnd ℂ) b) + Finsupp.single 1 (c : ℂ)
    else 0

theorem packetModeCol_zero (a c : ℝ) (b : ℂ) (j : ℕ) :
    packetModeCol a c b 0 j = if j = 0 then (a : ℂ) else if j = 1 then b else 0 := by
  unfold packetModeCol
  rw [if_pos rfl]
  simp only [Finsupp.add_apply, Finsupp.single_apply]
  by_cases h : j = 0
  · subst h; simp
  · have h0 : ¬ (0 = j) := fun hh => h hh.symm
    by_cases h1 : j = 1
    · subst h1; simp [h0]
    · have h1' : ¬ (1 = j) := fun hh => h1 hh.symm
      simp [h0, h1', h, h1]

theorem packetModeCol_one (a c : ℝ) (b : ℂ) (j : ℕ) :
    packetModeCol a c b 1 j
      = if j = 0 then (starRingEnd ℂ) b else if j = 1 then (c : ℂ) else 0 := by
  unfold packetModeCol
  rw [if_neg (by norm_num : (1 : ℕ) ≠ 0), if_pos rfl]
  simp only [Finsupp.add_apply, Finsupp.single_apply]
  by_cases h : j = 0
  · subst h
    have h1' : ¬ (1 = (0 : ℕ)) := by norm_num
    simp [h1']
  · have h0 : ¬ (0 = j) := fun hh => h hh.symm
    by_cases h1 : j = 1
    · subst h1; simp [h0]
    · have h1' : ¬ (1 = j) := fun hh => h1 hh.symm
      simp [h0, h1', h, h1]

theorem packetModeCol_other (a c : ℝ) (b : ℂ) {k : ℕ} (hk : k ≠ 0) (hk1 : k ≠ 1) :
    packetModeCol a c b k = 0 := by
  unfold packetModeCol
  rw [if_neg hk, if_neg hk1]

theorem isHermCol_packetModeCol (a c : ℝ) (b : ℂ) : IsHermCol (packetModeCol a c b) := by
  intro j k
  by_cases hj : j = 0
  · subst hj
    by_cases hk : k = 0
    · subst hk
      rw [packetModeCol_zero]
      simp
    · by_cases hk1 : k = 1
      · subst hk1
        rw [packetModeCol_zero, packetModeCol_one]
        simp
      · rw [packetModeCol_zero]
        simp [packetModeCol_other a c b hk hk1, hk, hk1]
  · by_cases hj1 : j = 1
    · subst hj1
      by_cases hk : k = 0
      · subst hk
        rw [packetModeCol_zero, packetModeCol_one]
        simp
      · by_cases hk1 : k = 1
        · subst hk1
          rw [packetModeCol_one]
          simp
        · rw [packetModeCol_one]
          simp [packetModeCol_other a c b hk hk1, hk, hk1]
    · by_cases hk : k = 0
      · subst hk
        rw [packetModeCol_other a c b hj hj1]
        simp [packetModeCol_zero, hj, hj1]
      · by_cases hk1 : k = 1
        · subst hk1
          rw [packetModeCol_other a c b hj hj1]
          simp [packetModeCol_one, hj, hj1]
        · rw [packetModeCol_other a c b hk hk1, packetModeCol_other a c b hj hj1]
          simp

/-! ## The two-mode form -/

theorem two_mul_norm_mul_le {a c : ℝ} {b : ℂ} (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hdet : ‖b‖ ^ 2 ≤ a * c) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    2 * ‖b‖ * x * y ≤ a * x ^ 2 + c * y ^ 2 := by
  set u : ℝ := Real.sqrt a with hu
  set v : ℝ := Real.sqrt c with hv
  have hu2 : u ^ 2 = a := by rw [hu]; exact Real.sq_sqrt ha
  have hv2 : v ^ 2 = c := by rw [hv]; exact Real.sq_sqrt hc
  have huv : u * v = Real.sqrt (a * c) := by
    rw [hu, hv]; exact (Real.sqrt_mul ha c).symm
  have hb : ‖b‖ ≤ u * v := by
    rw [huv]
    exact Real.le_sqrt_of_sq_le hdet
  have h1 : 0 ≤ (u * x - v * y) ^ 2 := sq_nonneg _
  have h2 : 0 ≤ 2 * x * y * (u * v - ‖b‖) := by
    have : 0 ≤ u * v - ‖b‖ := by linarith
    positivity
  nlinarith [h1, h2, hu2, hv2, hx, hy]

theorem two_mode_form_re_nonneg {a c : ℝ} {b : ℂ} (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hdet : ‖b‖ ^ 2 ≤ a * c) (z₀ z₁ : ℂ) :
    0 ≤ ((starRingEnd ℂ) z₀ * ((a : ℂ) * z₀ + (starRingEnd ℂ) b * z₁)
      + (starRingEnd ℂ) z₁ * (b * z₀ + (c : ℂ) * z₁)).re := by
  set X : ℂ := (starRingEnd ℂ) z₀ * (starRingEnd ℂ) b * z₁ with hX
  have hconjX : (starRingEnd ℂ) X = (starRingEnd ℂ) z₁ * b * z₀ := by
    simp only [hX, map_mul, starRingEnd_apply, star_star]
    ring
  have hid : ((starRingEnd ℂ) z₀ * ((a : ℂ) * z₀ + (starRingEnd ℂ) b * z₁)
        + (starRingEnd ℂ) z₁ * (b * z₀ + (c : ℂ) * z₁))
      = ((a : ℂ) * (z₀ * (starRingEnd ℂ) z₀) + (c : ℂ) * (z₁ * (starRingEnd ℂ) z₁))
        + (X + (starRingEnd ℂ) X) := by
    rw [hX, hconjX]; ring
  have hnorm0 : (z₀ * (starRingEnd ℂ) z₀).re = ‖z₀‖ ^ 2 := by
    rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  have hnorm1 : (z₁ * (starRingEnd ℂ) z₁).re = ‖z₁‖ ^ 2 := by
    rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  have hT : ((starRingEnd ℂ) z₀ * ((a : ℂ) * z₀ + (starRingEnd ℂ) b * z₁)
      + (starRingEnd ℂ) z₁ * (b * z₀ + (c : ℂ) * z₁)).re
      = a * ‖z₀‖ ^ 2 + c * ‖z₁‖ ^ 2 + 2 * X.re := by
    rw [hid]
    have hA : ((a : ℂ) * (z₀ * (starRingEnd ℂ) z₀)).re = a * ‖z₀‖ ^ 2 := by
      rw [Complex.re_ofReal_mul, hnorm0]
    have hB : ((c : ℂ) * (z₁ * (starRingEnd ℂ) z₁)).re = c * ‖z₁‖ ^ 2 := by
      rw [Complex.re_ofReal_mul, hnorm1]
    have hXr : (X + (starRingEnd ℂ) X).re = 2 * X.re := by
      simp [Complex.add_re, Complex.conj_re]
      ring
    simp only [Complex.add_re]
    rw [hA, hB, Complex.conj_re]
    ring
  rw [hT]
  have hXle : -(‖b‖ * ‖z₀‖ * ‖z₁‖) ≤ X.re := by
    have habs : -‖X‖ ≤ X.re := (abs_le.1 (Complex.abs_re_le_norm X)).1
    have hnormX : ‖X‖ = ‖b‖ * ‖z₀‖ * ‖z₁‖ := by
      simp only [hX, norm_mul, Complex.norm_conj]
      ring
    rwa [hnormX] at habs
  have hxy : 2 * ‖b‖ * ‖z₀‖ * ‖z₁‖ ≤ a * ‖z₀‖ ^ 2 + c * ‖z₁‖ ^ 2 :=
    two_mul_norm_mul_le ha hc hdet (norm_nonneg _) (norm_nonneg _)
  linarith [hXle, hxy]


/-- **The two-mode reduction of `IsPosCol`.**  A one-particle matrix whose columns vanish
outside the first two modes is positive semidefinite as soon as its `2 × 2` block is. -/
theorem isPosCol_of_block {col : ℕ → (ℕ →₀ ℂ)}
    (hzero : ∀ k, k ≠ 0 → k ≠ 1 → col k = 0)
    (hrow : ∀ k j, j ≠ 0 → j ≠ 1 → (col k) j = 0)
    (hblock : ∀ z₀ z₁ : ℂ,
      0 ≤ ((starRingEnd ℂ) z₀ * ((col 0) 0 * z₀ + (col 1) 0 * z₁)
        + (starRingEnd ℂ) z₁ * ((col 0) 1 * z₀ + (col 1) 1 * z₁)).re) :
    IsPosCol col := by
  intro S w
  set z : ℕ → ℂ := fun j => if j ∈ S then w j else 0 with hz
  have hzS : ∀ j ∈ S, z j = w j := by intro j hj; simp [hz, hj]
  have hz0 : ∀ j ∉ S, z j = 0 := by intro j hj; simp [hz, hj]
  -- the inner sum only sees the first two modes
  have hshrink : ∀ (j : ℕ) (c : ℂ),
      (∑ k ∈ S, c * col k j * w k) = ∑ k ∈ ({0, 1} : Finset ℕ), c * col k j * z k := by
    intro j c
    have hzr : ∀ k, c * col k j * z k
        = if k ∈ S then c * col k j * w k else 0 := by
      intro k
      by_cases hk : k ∈ S
      · rw [if_pos hk, hzS k hk]
      · rw [if_neg hk, hz0 k hk, mul_zero]
    rw [Finset.sum_congr rfl fun k _ => hzr k, Finset.sum_ite_mem, Finset.inter_comm]
    refine (Finset.sum_subset Finset.inter_subset_left fun k hkS hknot => ?_).symm
    have hk0 : k ≠ 0 := fun h => hknot (Finset.mem_inter.2 ⟨hkS, by simp [h]⟩)
    have hk1 : k ≠ 1 := fun h => hknot (Finset.mem_inter.2 ⟨hkS, by simp [h]⟩)
    rw [hzero k hk0 hk1]
    simp
  -- shrink the outer sum as well
  have hshrinkOut : (∑ j ∈ S, ∑ k ∈ S, (starRingEnd ℂ) (w j) * col k j * w k)
      = ∑ j ∈ ({0, 1} : Finset ℕ),
          (if j ∈ S then ∑ k ∈ S, (starRingEnd ℂ) (w j) * col k j * w k else 0) := by
    rw [Finset.sum_ite_mem, Finset.inter_comm]
    refine (Finset.sum_subset Finset.inter_subset_left fun j hjS hjnot => ?_).symm
    have hj0 : j ≠ 0 := fun h => hjnot (Finset.mem_inter.2 ⟨hjS, by simp [h]⟩)
    have hj1 : j ≠ 1 := fun h => hjnot (Finset.mem_inter.2 ⟨hjS, by simp [h]⟩)
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [hrow k j hj0 hj1]
    ring
  rw [hshrinkOut]
  -- evaluate on the two modes
  have hstep : ∀ j ∈ ({0, 1} : Finset ℕ),
      (if j ∈ S then ∑ k ∈ S, (starRingEnd ℂ) (w j) * col k j * w k else 0)
        = ∑ k ∈ ({0, 1} : Finset ℕ), (starRingEnd ℂ) (z j) * col k j * z k := by
    intro j _
    by_cases hj : j ∈ S
    · rw [if_pos hj, hzS j hj]
      exact hshrink j ((starRingEnd ℂ) (w j))
    · rw [if_neg hj, hz0 j hj]
      simp
  rw [Finset.sum_congr rfl hstep]
  have hpair : (0 : ℕ) ≠ 1 := by norm_num
  have hinner : ∀ j : ℕ, (∑ k ∈ ({0, 1} : Finset ℕ), (starRingEnd ℂ) (z j) * col k j * z k)
      = (starRingEnd ℂ) (z j) * ((col 0) j * z 0 + (col 1) j * z 1) := by
    intro j
    rw [show (({0, 1} : Finset ℕ)) = insert 0 {1} from rfl,
      Finset.sum_insert (by simp), Finset.sum_singleton]
    ring
  rw [Finset.sum_congr rfl fun j _ => hinner j]
  rw [show (({0, 1} : Finset ℕ)) = insert 0 {1} from rfl,
    Finset.sum_insert (by simp), Finset.sum_singleton]
  exact hblock (z 0) (z 1)

/-- Every row of the packet one-particle matrix vanishes outside the first two modes. -/
theorem packetModeCol_apply_other (a c : ℝ) (b : ℂ) (k : ℕ) {j : ℕ} (hj : j ≠ 0)
    (hj1 : j ≠ 1) : packetModeCol a c b k j = 0 := by
  by_cases hk : k = 0
  · subst hk; rw [packetModeCol_zero]; simp [hj, hj1]
  · by_cases hk1 : k = 1
    · subst hk1; rw [packetModeCol_one]; simp [hj, hj1]
    · rw [packetModeCol_other a c b hk hk1]; simp

/-- **The two-mode block of the packet one-particle matrix** is positive semidefinite. -/
theorem isPosCol_packetModeCol {a c : ℝ} {b : ℂ} (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hdet : ‖b‖ ^ 2 ≤ a * c) : IsPosCol (packetModeCol a c b) := by
  refine isPosCol_of_block (fun k hk hk1 => packetModeCol_other a c b hk hk1)
    (fun k j hj hj1 => packetModeCol_apply_other a c b k hj hj1) fun z₀ z₁ => ?_
  have h00 : packetModeCol a c b 0 0 = (a : ℂ) := by
    rw [packetModeCol_zero]; simp
  have h10 : packetModeCol a c b 1 0 = (starRingEnd ℂ) b := by
    rw [packetModeCol_one]; simp
  have h01 : packetModeCol a c b 0 1 = b := by
    rw [packetModeCol_zero]; simp
  have h11 : packetModeCol a c b 1 1 = (c : ℂ) := by
    rw [packetModeCol_one]; simp
  rw [h00, h10, h01, h11]
  exact two_mode_form_re_nonneg ha hc hdet z₀ z₁

/-! ## The ordered quantum operator -/

/-- **The ordered two-packet operator**: the normal-ordered `Σ_{j,k} h_{jk} a†_j a_k` on the
two packet modes, i.e. the second quantization `dΓ` of the packet one-particle matrix.  The
`j k = 0 0` entry is the first packet's one-particle energy, `1 1` the second's, and the
off-diagonal pairs are the mixing, stored once in `b` and its conjugate. -/
def packetQuantumOp (a c : ℝ) (b : ℂ) : FockAlg →ₗ[ℂ] FockAlg :=
  dGamma (packetModeCol a c b)

/-- The ordered packet operator annihilates the vacuum: the outer annihilator on the right
kills the empty state, so the vacuum energy is exactly zero. -/
theorem packetQuantumOp_vac (a c : ℝ) (b : ℂ) : packetQuantumOp a c b vac = 0 :=
  dGamma_vac _

/-- The packet operator is symmetric on the finite-occupation domain. -/
theorem packetQuantumOp_symmetricOn (a c : ℝ) (b : ℂ) :
    SymmetricOn (lpFiniteModes Conf) (dGammaOp (packetModeCol a c b)) :=
  dGammaOp_symmetricOn (isHermCol_packetModeCol a c b)

/-- **Positivity**: when the `2 × 2` packet block is positive semidefinite (`a, c ≥ 0` and
`‖b‖² ≤ a c`), the ordered operator's quadratic form is nonnegative on the whole
finite-occupation domain. -/
theorem packetQuantumOp_quadForm_nonneg {a c : ℝ} {b : ℂ} (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hdet : ‖b‖ ^ 2 ≤ a * c) (x : lpFiniteModes Conf) :
    0 ≤ quadForm (dGammaOp (packetModeCol a c b)) x :=
  dGammaOp_quadForm_nonneg (isPosCol_packetModeCol ha hc hdet) x

/-- The finite-occupation domain of the packet operator is dense in the Fock space. -/
theorem packetQuantumOp_domain_dense :
    Dense ((lpFiniteModes Conf : Submodule ℂ Fock) : Set Fock) :=
  finiteOccupation_dense

/-- **The ordered packet operator has a positive self-adjoint (Friedrichs) extension.**  The
domain is the closure of the finite-occupation core on which the operator is defined, and the
extension is positive because the packet block is. -/
theorem packetQuantumOp_isPositiveSelfAdjointExtension {a c : ℝ} {b : ℂ}
    (ha : 0 ≤ a) (hc : 0 ≤ c) (hdet : ‖b‖ ^ 2 ≤ a * c) :
    ∃ (Dom : Submodule ℂ Fock) (A : Dom →ₗ[ℂ] Fock),
      IsPositiveSelfAdjointExtension (dGammaOp (packetModeCol a c b)) A :=
  dGamma_friedrichs_extension (isHermCol_packetModeCol a c b)
    (isPosCol_packetModeCol ha hc hdet)


/-! ## The number-changing `a²b²` exchange term

The both-occupations-by-two element of the classical form has an ordered quantum counterpart:
`a†₁ a†₁ a₀ a₀`, which annihilates two quanta in the first packet mode and creates two in the
second.  It is a composition of creation and annihilation operators of the two modes, so it
changes the occupation numbers by `(−2, +2)`.  Its adjoint is the mirrored operator
`a†₀ a†₀ a₁ a₁`, and **neither operator is symmetric on its own**: each is the adjoint of the
other.  What *is* symmetric is the sum `T = a†₁a†₁a₀a₀ + a†₀a†₀a₁a₁`, which is the Hermitian
`(λ/4)(a†²b² + b†²a²)` term. -/

/-- The exchange term `a†₁ a†₁ a₀ a₀`: two quanta move from the first packet mode to the
second. -/
def packetExchangeOp : FockAlg →ₗ[ℂ] FockAlg :=
  (creA 1).comp ((creA 1).comp ((annA 0).comp (annA 0)))

/-- The mirrored exchange term `a†₀ a†₀ a₁ a₁`. -/
def packetExchangeOpAdjoint : FockAlg →ₗ[ℂ] FockAlg :=
  (creA 0).comp ((creA 0).comp ((annA 1).comp (annA 1)))

/-- Annihilation is the adjoint of creation, read on the left. -/
theorem inner_annA_left (j : ℕ) (u v : FockAlg) :
    (inner ℂ (toLp (annA j u)) (toLp v) : ℂ) = inner ℂ (toLp u) (toLp (creA j v)) := by
  rw [← inner_conj_symm, ← inner_creA_left j v u, inner_conj_symm]

/-- **The exchange term's adjoint is the mirrored exchange term**: pushing the two creation
operators to the right turns them into the two annihilation operators of the other mode. -/
theorem inner_packetExchangeOp_left (u v : FockAlg) :
    (inner ℂ (toLp (packetExchangeOp u)) (toLp v) : ℂ)
      = inner ℂ (toLp u) (toLp (packetExchangeOpAdjoint v)) := by
  simp only [packetExchangeOp, packetExchangeOpAdjoint, LinearMap.comp_apply]
  rw [inner_creA_left, inner_creA_left, inner_annA_left, inner_annA_left]

/-- The same identity in the other direction. -/
theorem inner_packetExchangeOpAdjoint_left (u v : FockAlg) :
    (inner ℂ (toLp (packetExchangeOpAdjoint u)) (toLp v) : ℂ)
      = inner ℂ (toLp u) (toLp (packetExchangeOp v)) := by
  simp only [packetExchangeOp, packetExchangeOpAdjoint, LinearMap.comp_apply]
  rw [inner_creA_left, inner_creA_left, inner_annA_left, inner_annA_left]

/-- **The symmetrized exchange term is symmetric.**  `a†₁a†₁a₀a₀ + a†₀a†₀a₁a₁` is the
Hermitian both-occupations-by-two operator; the two pieces are each other's adjoints. -/
theorem inner_packetExchange_symm (u v : FockAlg) :
    (inner ℂ (toLp (packetExchangeOp u + packetExchangeOpAdjoint u)) (toLp v) : ℂ)
      = inner ℂ (toLp u) (toLp (packetExchangeOp v + packetExchangeOpAdjoint v)) := by
  have hadd : ∀ a b : FockAlg, toLp (a + b) = toLp a + toLp b := fun a b => map_add toLpL a b
  rw [hadd, hadd, inner_add_left, inner_add_right]
  rw [inner_packetExchangeOp_left, inner_packetExchangeOpAdjoint_left]
  ring

/-! ## Instantiating the block with the packet kinetic and wall numbers

The parameters `a`, `c`, `b` of `packetQuantumOp` are now filled with the packet integrals: the
diagonal entries are the kinetic energy plus the wall energy of each packet, the off-diagonal
entry is the kinetic mixing.  Positivity of the resulting operator is exactly the scalar
certificate `PacketBlockPSD` — nonnegative diagonals and `‖b‖² ≤ a c` — which is the `2 × 2`
positive-semidefiniteness condition on those packet numbers. -/

/-- The scalar content of the `2 × 2` packet block: `(a, c, b)` with `a`/`c` the diagonal
kinetic-plus-wall numbers and `b` the kinetic mixing. -/
def packetBlockNumbers {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ V) (lam v : ℝ)
    (Φ χ₀ χ₁ : 𝓢(V, ℂ)) : ℝ × ℝ × ℂ :=
  ((packetKineticMat b χ₀ χ₁ 0 0).re + (packetWall lam v Φ χ₀ χ₁ 0 0).re,
    (packetKineticMat b χ₀ χ₁ 1 1).re + (packetWall lam v Φ χ₀ χ₁ 1 1).re,
    packetKineticMat b χ₀ χ₁ 0 1)

/-- **The positive-semidefiniteness certificate for the packet block**: nonnegative diagonals
and a Cauchy–Schwarz-type bound on the off-diagonal entry. -/
def PacketBlockPSD (a c : ℝ) (b : ℂ) : Prop :=
  0 ≤ a ∧ 0 ≤ c ∧ ‖b‖ ^ 2 ≤ a * c

/-- The certificate is exactly the hypothesis of `isPosCol_packetModeCol`. -/
theorem isPosCol_packetModeCol_of_psd {a c : ℝ} {b : ℂ} (h : PacketBlockPSD a c b) :
    IsPosCol (packetModeCol a c b) :=
  isPosCol_packetModeCol h.1 h.2.1 h.2.2

/-- **The ordered packet operator with the packet integrals plugged in.** -/
def packetQuantumOpOfPackets {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ V) (lam v : ℝ)
    (Φ χ₀ χ₁ : 𝓢(V, ℂ)) : FockAlg →ₗ[ℂ] FockAlg :=
  packetQuantumOp (packetBlockNumbers b lam v Φ χ₀ χ₁).1
    (packetBlockNumbers b lam v Φ χ₀ χ₁).2.1 (packetBlockNumbers b lam v Φ χ₀ χ₁).2.2

/-! ## Reality of the profiles: the wall diagonals

The two inputs of the block certificate are statements about **real-valued** packets.  This
section formalizes what reality gives at the level of the integrals, and proves the wall half of
the certificate outright: the wall weight `(λ/4)(Φ² − v²)²` is pointwise a nonnegative *real*
number once `Φ` is real valued, so the diagonal integrals are integrals of nonnegative reals.
-/

/-- **The wall diagonals are nonnegative** (the pointwise-positivity input). -/
def WallDiagonalNonneg (lam v : ℝ) (Φ χ₀ χ₁ : 𝓢(V, ℂ)) : Prop :=
  0 ≤ (packetWall lam v Φ χ₀ χ₁ 0 0).re ∧ 0 ≤ (packetWall lam v Φ χ₀ χ₁ 1 1).re

/-- **A packet is real valued** when it takes real values pointwise (equivalently, its imaginary
part vanishes). -/
def IsRealValued (f : 𝓢(V, ℂ)) : Prop := ∀ x, (f x).im = 0

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- A real-valued packet, read as a complex number. -/
theorem IsRealValued.eq_ofReal {f : 𝓢(V, ℂ)} (hf : IsRealValued f) (x : V) :
    f x = (((f x).re : ℝ) : ℂ) :=
  Complex.ext rfl (by rw [Complex.ofReal_im, hf x])

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- **Reality passes through the Schwartz directional derivative.**  A real-valued packet has a
real-valued line derivative in every direction: the derivative of `ofReal ∘ f.re` is
`(fderiv f.re).smulRight 1`, which is a complex multiple of `1`. -/
theorem IsRealValued.lineDeriv {f : 𝓢(V, ℂ)} (hf : IsRealValued f) (m : V) :
    IsRealValued (∂_{m} f) := by
  intro x
  rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]
  have hg : DifferentiableAt ℝ (fun y : V => (f y).re) x :=
    Complex.reCLM.differentiableAt.comp x f.differentiableAt
  have hsmul : HasFDerivAt (fun y : V => (f y).re • (1 : ℂ))
      ((fderiv ℝ (fun y : V => (f y).re) x).smulRight (1 : ℂ)) x :=
    hg.hasFDerivAt.smul_const (1 : ℂ)
  have hfune : (f : V → ℂ) = fun y : V => (f y).re • (1 : ℂ) := by
    funext y
    rw [hf.eq_ofReal y]
    simp
  have hderiv : fderiv ℝ f x = (fderiv ℝ (fun y : V => (f y).re) x).smulRight (1 : ℂ) := by
    conv_lhs => rw [hfune]
    rw [hsmul.fderiv]
  rw [hderiv]
  simp

/-- **The real part of an integral of a pointwise-real integrand is the integral of its real
value.**  No integrability hypothesis is needed: `integral_ofReal` holds for Bochner integrals
by the convention that a non-integrable function has integral `0`. -/
theorem re_integral_eq_of_pointwise {F : V → ℂ} {f : V → ℝ}
    (h : ∀ x, F x = ((f x : ℝ) : ℂ)) : (∫ x, F x).re = ∫ x, f x := by
  have hF : (∫ x, F x) = (((∫ x, f x : ℝ)) : ℂ) := by
    rw [show F = fun x => ((f x : ℝ) : ℂ) from funext h]
    exact integral_ofReal
  rw [hF, Complex.ofReal_re]

/-- **A pointwise-real integrand with a nonnegative real value has nonnegative real integral.** -/
theorem re_integral_nonneg_of_pointwise {F : V → ℂ} {f : V → ℝ}
    (h : ∀ x, F x = ((f x : ℝ) : ℂ)) (hnn : ∀ x, 0 ≤ f x) : 0 ≤ (∫ x, F x).re := by
  rw [re_integral_eq_of_pointwise h]
  exact integral_nonneg hnn

/-- **The real part of a Schwartz map is in `L²`**, because it is dominated pointwise by the
complex norm. -/
theorem memLp_re_schwartz (f : 𝓢(V, ℂ)) :
    MemLp (fun x => (f x).re) 2 (volume : Measure V) := by
  simpa [Function.comp_def] using
    (f.memLp 2).of_le (Complex.continuous_re.comp f.continuous).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => Complex.abs_re_le_norm (f x))

/-- **The unconjugated pairing of two real-valued Schwartz maps is the real integral of their
product.** -/
theorem integral_mul_eq_ofReal_integral_re {f g : 𝓢(V, ℂ)}
    (hf : IsRealValued f) (hg : IsRealValued g) :
    (∫ x, f x * g x) = ((∫ x, (f x).re * (g x).re : ℝ) : ℂ) := by
  have h : (fun x => f x * g x) = fun x => (((f x).re * (g x).re : ℝ) : ℂ) := by
    funext x
    rw [hf.eq_ofReal x, hg.eq_ofReal x]
    simp
  rw [h]
  exact integral_ofReal

/-- **The `L²` inner product is the integral of the pointwise product**, for real-valued
functions read through `MemLp.toLp`. -/
theorem inner_toLp {f g : V → ℝ}
    (hf : MemLp f 2 (volume : Measure V)) (hg : MemLp g 2 (volume : Measure V)) :
    inner ℝ (hf.toLp f) (hg.toLp g) = ∫ x, f x * g x := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hx hy
  simp [hx, hy, mul_comm]

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- **The wall weight is real** once the profile is: `(Φ² − v²)²` is the square of a real
number. -/
theorem wallWeight_eq_ofReal {Φ : 𝓢(V, ℂ)} (hΦ : IsRealValued Φ) (v : ℝ) (x : V) :
    (Φ x) ^ 2 - ((v : ℂ)) ^ 2 = (((((Φ x).re) ^ 2 - v ^ 2 : ℝ)) : ℂ) := by
  rw [hΦ.eq_ofReal x]
  norm_num

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- **A real-valued packet's square is the square of its real value.** -/
theorem realValued_mul_self {χ : 𝓢(V, ℂ)} (hχ : IsRealValued χ) (x : V) :
    χ x * χ x = ((((χ x).re) ^ 2 : ℝ) : ℂ) := by
  rw [hχ.eq_ofReal x]
  push_cast
  ring
  simp

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- The `0`-th packet of the family, as a function. -/
theorem packetFamily_zero_apply (χ₀ χ₁ : 𝓢(V, ℂ)) (x : V) :
    packetFamily χ₀ χ₁ 0 x = χ₀ x := rfl

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- The `1`-st packet of the family, as a function. -/
theorem packetFamily_one_apply (χ₀ χ₁ : 𝓢(V, ℂ)) (x : V) :
    packetFamily χ₀ χ₁ 1 x = χ₁ x := rfl

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- The wall integrand of the `0`-th packet is a nonnegative real once `Φ` and `χ₀` are. -/
theorem wallIntegrand_eq_ofReal {Φ χ : 𝓢(V, ℂ)} (hΦ : IsRealValued Φ) (hχ : IsRealValued χ)
    (v : ℝ) (x : V) :
    χ x * χ x * ((Φ x) ^ 2 - ((v : ℂ)) ^ 2) ^ 2
      = ((((χ x).re) ^ 2 * ((((Φ x).re) ^ 2 - v ^ 2) ^ 2) : ℝ) : ℂ) := by
  rw [realValued_mul_self hχ x, wallWeight_eq_ofReal hΦ v x]
  push_cast
  ring

/-- **The wall diagonal is nonnegative for a real profile and `λ ≥ 0`.** -/
theorem packetWall_diagonal_re_nonneg (lam v : ℝ) (Φ χ₀ χ₁ : 𝓢(V, ℂ)) (hlam : 0 ≤ lam)
    (hΦ : IsRealValued Φ) (hχ : IsRealValued χ₀) :
    0 ≤ (packetWall lam v Φ χ₀ χ₁ 0 0).re := by
  have hF : ∀ x : V, packetFamily χ₀ χ₁ 0 x * packetFamily χ₀ χ₁ 0 x *
      ((Φ x) ^ 2 - ((v : ℂ)) ^ 2) ^ 2
      = ((((χ₀ x).re) ^ 2 * ((((Φ x).re) ^ 2 - v ^ 2) ^ 2) : ℝ) : ℂ) := by
    intro x
    rw [packetFamily_zero_apply]
    exact wallIntegrand_eq_ofReal hΦ hχ v x
  have hnn : ∀ x : V, 0 ≤ ((χ₀ x).re) ^ 2 * ((((Φ x).re) ^ 2 - v ^ 2) ^ 2) :=
    fun x => mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hmain := re_integral_nonneg_of_pointwise hF hnn
  have hval : (packetWall lam v Φ χ₀ χ₁ 0 0).re
      = (lam / 4) * (∫ x, packetFamily χ₀ χ₁ 0 x * packetFamily χ₀ χ₁ 0 x *
          ((Φ x) ^ 2 - ((v : ℂ)) ^ 2) ^ 2).re := by
    simp [packetWall, Matrix.of_apply, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
  rw [hval]
  exact mul_nonneg (by positivity) hmain

/-- **`WallDiagonalNonneg` is a theorem for real packets and a real profile with `λ ≥ 0`.** -/
theorem packetWallDiagonalNonneg (lam v : ℝ) (Φ χ₀ χ₁ : 𝓢(V, ℂ)) (hlam : 0 ≤ lam)
    (hΦ : IsRealValued Φ) (hχ₀ : IsRealValued χ₀) (hχ₁ : IsRealValued χ₁) :
    WallDiagonalNonneg lam v Φ χ₀ χ₁ := by
  refine ⟨packetWall_diagonal_re_nonneg lam v Φ χ₀ χ₁ hlam hΦ hχ₀, ?_⟩
  have hF : ∀ x : V, packetFamily χ₀ χ₁ 1 x * packetFamily χ₀ χ₁ 1 x *
      ((Φ x) ^ 2 - ((v : ℂ)) ^ 2) ^ 2
      = ((((χ₁ x).re) ^ 2 * ((((Φ x).re) ^ 2 - v ^ 2) ^ 2) : ℝ) : ℂ) := by
    intro x
    rw [packetFamily_one_apply]
    exact wallIntegrand_eq_ofReal hΦ hχ₁ v x
  have hnn : ∀ x : V, 0 ≤ ((χ₁ x).re) ^ 2 * ((((Φ x).re) ^ 2 - v ^ 2) ^ 2) :=
    fun x => mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hmain := re_integral_nonneg_of_pointwise hF hnn
  have hval : (packetWall lam v Φ χ₀ χ₁ 1 1).re
      = (lam / 4) * (∫ x, packetFamily χ₀ χ₁ 1 x * packetFamily χ₀ χ₁ 1 x *
          ((Φ x) ^ 2 - ((v : ℂ)) ^ 2) ^ 2).re := by
    simp [packetWall, Matrix.of_apply, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
  rw [hval]
  exact mul_nonneg (by positivity) hmain

/-- **The kinetic diagonal is nonnegative for a real-valued packet.**  Each directional
derivative of a real-valued packet is again real valued (`IsRealValued.lineDeriv`), so the
integrand `(∂_m χ)²` is pointwise a nonnegative real. -/
theorem packetKinetic_diagonal_re_nonneg {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ V)
    (χ : 𝓢(V, ℂ)) (hχ : IsRealValued χ) :
    0 ≤ (packetKinetic b χ χ).re := by
  have h : ∀ m : ι, IsRealValued (∂_{b m} χ) := fun m => IsRealValued.lineDeriv hχ (b m)
  have hterm : ∀ m : ι,
      0 ≤ (∫ x, (∂_{b m} χ : 𝓢(V, ℂ)) x * (∂_{b m} χ : 𝓢(V, ℂ)) x).re := by
    intro m
    exact re_integral_nonneg_of_pointwise (F := fun x =>
        (∂_{b m} χ : 𝓢(V, ℂ)) x * (∂_{b m} χ : 𝓢(V, ℂ)) x)
      (f := fun x => (((∂_{b m} χ : 𝓢(V, ℂ)) x).re) ^ 2)
      (fun x => realValued_mul_self (h m) x) (fun x => by positivity)
  have hsum : 0 ≤ (∑ m : ι,
      ∫ x, (∂_{b m} χ : 𝓢(V, ℂ)) x * (∂_{b m} χ : 𝓢(V, ℂ)) x).re := by
    rw [Complex.re_sum]
    exact Finset.sum_nonneg fun m _ => hterm m
  have hEq : (packetKinetic b χ χ).re
      = (1 / 2) * (∑ m : ι,
          ∫ x, (∂_{b m} χ : 𝓢(V, ℂ)) x * (∂_{b m} χ : 𝓢(V, ℂ)) x).re := by
    simp only [packetKinetic]
    rw [show ((1 / 2 : ℂ)) = (((1 / 2 : ℝ)) : ℂ) from by norm_num]
    rw [Complex.re_ofReal_mul]
  rw [hEq]
  exact mul_nonneg (by norm_num) hsum

/-! ## Reducing the certificate to two named analytic inputs

`PacketBlockPSD` is not free: its off-diagonal clause is a Cauchy–Schwarz inequality for the
kinetic form.  The block certificate is reduced here to the two statements that carry the
analysis, both of which are proved for real packets in this module:

* `KineticGramPSD` — the kinetic matrix is a *Gram matrix*: nonnegative diagonals and
  `‖K₀₁‖² ≤ K₀₀ K₁₁`.  For real-valued packets this is Cauchy–Schwarz applied to
  `∂ₘχᵢ` in `L²` summed over the orthonormal frame `b`; for complex packets it fails, since
  `∫ ∂χ₀ ∂χ₁` is not a Hermitian pairing.
* `WallDiagonalNonneg` — the wall diagonals are nonnegative.  The weight
  `(λ/4)(Φ² − v²)²` is pointwise nonnegative for `λ ≥ 0`, so the diagonals
  `∫ χᵢ² (λ/4)(Φ²−v²)²` are nonnegative integrals of nonnegative functions — again for
  real-valued packets.

`packetBlockPSD_of_inputs` is the reduction; `kineticGramPSD_of_real` and
`packetWallDiagonalNonneg` discharge its two inputs for real packets.
-/

/-- **The kinetic matrix is a Gram matrix** (the Cauchy–Schwarz input): nonnegative diagonals
and `‖K₀₁‖² ≤ K₀₀ K₁₁`. -/
def KineticGramPSD {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ V) (χ₀ χ₁ : 𝓢(V, ℂ)) :
    Prop :=
  0 ≤ (packetKineticMat b χ₀ χ₁ 0 0).re ∧ 0 ≤ (packetKineticMat b χ₀ χ₁ 1 1).re ∧
    ‖packetKineticMat b χ₀ χ₁ 0 1‖ ^ 2
      ≤ (packetKineticMat b χ₀ χ₁ 0 0).re * (packetKineticMat b χ₀ χ₁ 1 1).re

/-- **The kinetic Gram matrix is positive semidefinite for real-valued packets.**  All three
entries are half the `L²` inner product of the gradients, taken in the Hilbert space
`ι → L²`, so the Cauchy–Schwarz inequality for the real inner product applies directly:
`(Σₘ ∫ ∂ₘχ₀ ∂ₘχ₁)² ≤ (Σₘ ∫ (∂ₘχ₀)²)(Σₘ ∫ (∂ₘχ₁)²)`. -/
theorem kineticGramPSD_of_real {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ V)
    (χ₀ χ₁ : 𝓢(V, ℂ)) (hχ₀ : IsRealValued χ₀) (hχ₁ : IsRealValued χ₁) :
    KineticGramPSD b χ₀ χ₁ := by
  let z0 : ι → V → ℝ := fun m x => ((∂_{b m} χ₀ : 𝓢(V, ℂ)) x).re
  let z1 : ι → V → ℝ := fun m x => ((∂_{b m} χ₁ : 𝓢(V, ℂ)) x).re
  have hz0 : ∀ m, MemLp (z0 m) 2 (volume : Measure V) := fun m => memLp_re_schwartz _
  have hz1 : ∀ m, MemLp (z1 m) 2 (volume : Measure V) := fun m => memLp_re_schwartz _
  let u0 : PiLp 2 (fun _ : ι => Lp ℝ 2 (volume : Measure V)) :=
    (WithLp.equiv 2 ((_ : ι) → Lp ℝ 2 (volume : Measure V))).symm
      (fun m => (hz0 m).toLp (z0 m))
  let u1 : PiLp 2 (fun _ : ι => Lp ℝ 2 (volume : Measure V)) :=
    (WithLp.equiv 2 ((_ : ι) → Lp ℝ 2 (volume : Measure V))).symm
      (fun m => (hz1 m).toLp (z1 m))
  have hu0 : ∀ m, u0.ofLp m = (hz0 m).toLp (z0 m) := fun m => rfl
  have hu1 : ∀ m, u1.ofLp m = (hz1 m).toLp (z1 m) := fun m => rfl
  have hinner00 : inner ℝ u0 u0 = ∑ m, ∫ x, z0 m x * z0 m x := by
    rw [PiLp.inner_apply]
    exact Finset.sum_congr rfl fun m _ => by rw [hu0]; exact inner_toLp (hz0 m) (hz0 m)
  have hinner11 : inner ℝ u1 u1 = ∑ m, ∫ x, z1 m x * z1 m x := by
    rw [PiLp.inner_apply]
    exact Finset.sum_congr rfl fun m _ => by rw [hu1]; exact inner_toLp (hz1 m) (hz1 m)
  have hinner01 : inner ℝ u0 u1 = ∑ m, ∫ x, z0 m x * z1 m x := by
    rw [PiLp.inner_apply]
    exact Finset.sum_congr rfl fun m _ => by rw [hu0, hu1]; exact inner_toLp (hz0 m) (hz1 m)
  have hK00 : (packetKineticMat b χ₀ χ₁ 0 0).re = (1 / 2) * inner ℝ u0 u0 := by
    rw [hinner00]
    simp only [packetKineticMat, Matrix.of_apply, packetKinetic]
    rw [show ((1 / 2 : ℂ)) = (((1 / 2 : ℝ)) : ℂ) from by norm_num]
    rw [Complex.re_ofReal_mul, Complex.re_sum]
    congr 1
    exact Finset.sum_congr rfl fun m _ =>
      re_integral_eq_of_pointwise (f := fun x => z0 m x * z0 m x)
        (fun x => by simpa [sq] using realValued_mul_self (IsRealValued.lineDeriv hχ₀ (b m)) x)
  have hK11 : (packetKineticMat b χ₀ χ₁ 1 1).re = (1 / 2) * inner ℝ u1 u1 := by
    rw [hinner11]
    simp only [packetKineticMat, Matrix.of_apply, packetKinetic]
    rw [show ((1 / 2 : ℂ)) = (((1 / 2 : ℝ)) : ℂ) from by norm_num]
    rw [Complex.re_ofReal_mul, Complex.re_sum]
    congr 1
    exact Finset.sum_congr rfl fun m _ =>
      re_integral_eq_of_pointwise (f := fun x => z1 m x * z1 m x)
        (fun x => by simpa [sq] using realValued_mul_self (IsRealValued.lineDeriv hχ₁ (b m)) x)
  have hK01 : packetKineticMat b χ₀ χ₁ 0 1
      = ((1 / 2 : ℝ) : ℂ) * ((inner ℝ u0 u1 : ℝ) : ℂ) := by
    rw [hinner01]
    simp only [packetKineticMat, Matrix.of_apply, packetKinetic]
    rw [show ((1 / 2 : ℂ)) = (((1 / 2 : ℝ)) : ℂ) from by norm_num]
    congr 1
    rw [Complex.ofReal_sum Finset.univ]
    exact Finset.sum_congr rfl fun m _ =>
      integral_mul_eq_ofReal_integral_re (IsRealValued.lineDeriv hχ₀ (b m))
        (IsRealValued.lineDeriv hχ₁ (b m))
  have hCS := real_inner_mul_inner_self_le u0 u1
  refine ⟨?_, ?_, ?_⟩
  · rw [hK00, real_inner_self_eq_norm_sq]
    positivity
  · rw [hK11, real_inner_self_eq_norm_sq]
    positivity
  · have hnorm : ‖packetKineticMat b χ₀ χ₁ 0 1‖ ^ 2
        = (1 / 4) * (inner ℝ u0 u1) ^ 2 := by
      rw [hK01, norm_mul]
      rw [show ‖(((1 / 2 : ℝ)) : ℂ)‖ = 1 / 2 from by norm_num [Complex.norm_def]]
      rw [show ‖(((inner ℝ u0 u1 : ℝ)) : ℂ)‖ = |inner ℝ u0 u1| from by
        rw [Complex.norm_def, Complex.normSq_ofReal]
        rw [show inner ℝ u0 u1 * inner ℝ u0 u1 = (inner ℝ u0 u1) ^ 2 from (sq _).symm,
          Real.sqrt_sq_eq_abs]]
      rw [mul_pow, sq_abs]
      norm_num
    rw [hnorm, hK00, hK11]
    nlinarith [hCS]

/-- **The block certificate from the two analytic inputs.**  The wall diagonals only add
nonnegative amounts, and `0 ≤ K₁₁` lets the kinetic Cauchy–Schwarz bound survive that
addition. -/
theorem packetBlockPSD_of_inputs {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ V)
    (lam v : ℝ) (Φ χ₀ χ₁ : 𝓢(V, ℂ)) (hK : KineticGramPSD b χ₀ χ₁)
    (hW : WallDiagonalNonneg lam v Φ χ₀ χ₁) :
    PacketBlockPSD (packetBlockNumbers b lam v Φ χ₀ χ₁).1
      (packetBlockNumbers b lam v Φ χ₀ χ₁).2.1 (packetBlockNumbers b lam v Φ χ₀ χ₁).2.2 := by
  obtain ⟨hK0, hK1, hKS⟩ := hK
  obtain ⟨hW0, hW1⟩ := hW
  refine ⟨by simpa [packetBlockNumbers] using add_nonneg hK0 hW0,
    by simpa [packetBlockNumbers] using add_nonneg hK1 hW1, ?_⟩
  have hstep : (packetKineticMat b χ₀ χ₁ 0 0).re * (packetKineticMat b χ₀ χ₁ 1 1).re
      ≤ ((packetKineticMat b χ₀ χ₁ 0 0).re + (packetWall lam v Φ χ₀ χ₁ 0 0).re)
        * ((packetKineticMat b χ₀ χ₁ 1 1).re + (packetWall lam v Φ χ₀ χ₁ 1 1).re) := by
    nlinarith [mul_nonneg hK0 hW1, mul_nonneg hW0 hW1, mul_nonneg hK0 hK1]
  simpa [packetBlockNumbers] using hKS.trans hstep

/-- **The packet-block operator is positive semidefinite from the scalar certificate.** -/
theorem packetQuantumOpOfPackets_quadForm_nonneg {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ V) (lam v : ℝ) (Φ χ₀ χ₁ : 𝓢(V, ℂ))
    (h : PacketBlockPSD (packetBlockNumbers b lam v Φ χ₀ χ₁).1
      (packetBlockNumbers b lam v Φ χ₀ χ₁).2.1 (packetBlockNumbers b lam v Φ χ₀ χ₁).2.2)
    (x : lpFiniteModes Conf) :
    0 ≤ quadForm (dGammaOp (packetModeCol (packetBlockNumbers b lam v Φ χ₀ χ₁).1
      (packetBlockNumbers b lam v Φ χ₀ χ₁).2.1
      (packetBlockNumbers b lam v Φ χ₀ χ₁).2.2)) x :=
  dGammaOp_quadForm_nonneg (isPosCol_packetModeCol_of_psd h) x

/-- **The block certificate for real packets and a real profile with `λ ≥ 0`.**  Both analytic
inputs are theorems: `WallDiagonalNonneg` is `packetWallDiagonalNonneg`, and `KineticGramPSD`
is `kineticGramPSD_of_real`. -/
theorem packetBlockPSD_of_kineticGramPSD {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ V)
    (lam v : ℝ) (Φ χ₀ χ₁ : 𝓢(V, ℂ)) (hlam : 0 ≤ lam) (hΦ : IsRealValued Φ)
    (hχ₀ : IsRealValued χ₀) (hχ₁ : IsRealValued χ₁) :
    PacketBlockPSD (packetBlockNumbers b lam v Φ χ₀ χ₁).1
      (packetBlockNumbers b lam v Φ χ₀ χ₁).2.1 (packetBlockNumbers b lam v Φ χ₀ χ₁).2.2 :=
  packetBlockPSD_of_inputs b lam v Φ χ₀ χ₁ (kineticGramPSD_of_real b χ₀ χ₁ hχ₀ hχ₁)
    (packetWallDiagonalNonneg lam v Φ χ₀ χ₁ hlam hΦ hχ₀ hχ₁)

/-- **The packet-block operator is positive semidefinite from the two analytic inputs.** -/
theorem packetQuantumOpOfPackets_quadForm_nonneg_of_inputs {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ V) (lam v : ℝ) (Φ χ₀ χ₁ : 𝓢(V, ℂ))
    (hK : KineticGramPSD b χ₀ χ₁) (hW : WallDiagonalNonneg lam v Φ χ₀ χ₁)
    (x : lpFiniteModes Conf) :
    0 ≤ quadForm (dGammaOp (packetModeCol (packetBlockNumbers b lam v Φ χ₀ χ₁).1
      (packetBlockNumbers b lam v Φ χ₀ χ₁).2.1
      (packetBlockNumbers b lam v Φ χ₀ χ₁).2.2)) x :=
  packetQuantumOpOfPackets_quadForm_nonneg b lam v Φ χ₀ χ₁
    (packetBlockPSD_of_inputs b lam v Φ χ₀ χ₁ hK hW) x

/-- **The packet-block operator has a positive self-adjoint extension** once the scalar
certificate holds. -/
theorem packetQuantumOpOfPackets_isPositiveSelfAdjointExtension {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ V) (lam v : ℝ) (Φ χ₀ χ₁ : 𝓢(V, ℂ))
    (h : PacketBlockPSD (packetBlockNumbers b lam v Φ χ₀ χ₁).1
      (packetBlockNumbers b lam v Φ χ₀ χ₁).2.1 (packetBlockNumbers b lam v Φ χ₀ χ₁).2.2) :
    ∃ (Dom : Submodule ℂ Fock) (A : Dom →ₗ[ℂ] Fock),
      IsPositiveSelfAdjointExtension (dGammaOp (packetModeCol (packetBlockNumbers b lam v Φ χ₀ χ₁).1
        (packetBlockNumbers b lam v Φ χ₀ χ₁).2.1
        (packetBlockNumbers b lam v Φ χ₀ χ₁).2.2)) A :=
  dGamma_friedrichs_extension (isHermCol_packetModeCol _ _ _)
    (isPosCol_packetModeCol_of_psd h)


/-- **The packet-block operator has a positive self-adjoint extension** from the two analytic
inputs. -/
theorem packetQuantumOpOfPackets_isPositiveSelfAdjointExtension_of_inputs {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ V) (lam v : ℝ) (Φ χ₀ χ₁ : 𝓢(V, ℂ))
    (hK : KineticGramPSD b χ₀ χ₁) (hW : WallDiagonalNonneg lam v Φ χ₀ χ₁) :
    ∃ (Dom : Submodule ℂ Fock) (A : Dom →ₗ[ℂ] Fock),
      IsPositiveSelfAdjointExtension (dGammaOp (packetModeCol (packetBlockNumbers b lam v Φ χ₀ χ₁).1
        (packetBlockNumbers b lam v Φ χ₀ χ₁).2.1
        (packetBlockNumbers b lam v Φ χ₀ χ₁).2.2)) A :=
  packetQuantumOpOfPackets_isPositiveSelfAdjointExtension b lam v Φ χ₀ χ₁
    (packetBlockPSD_of_inputs b lam v Φ χ₀ χ₁ hK hW)

/-- **The packet-block operator has a positive self-adjoint extension** for real packets and a
real profile with `λ ≥ 0`, with no analytic input left as a hypothesis. -/
theorem packetQuantumOpOfPackets_isPositiveSelfAdjointExtension_of_kinetic {ι : Type*}
    [Fintype ι] (b : OrthonormalBasis ι ℝ V) (lam v : ℝ) (Φ χ₀ χ₁ : 𝓢(V, ℂ))
    (hlam : 0 ≤ lam) (hΦ : IsRealValued Φ) (hχ₀ : IsRealValued χ₀) (hχ₁ : IsRealValued χ₁) :
    ∃ (Dom : Submodule ℂ Fock) (A : Dom →ₗ[ℂ] Fock),
      IsPositiveSelfAdjointExtension (dGammaOp (packetModeCol (packetBlockNumbers b lam v Φ χ₀ χ₁).1
        (packetBlockNumbers b lam v Φ χ₀ χ₁).2.1
        (packetBlockNumbers b lam v Φ χ₀ χ₁).2.2)) A :=
  packetQuantumOpOfPackets_isPositiveSelfAdjointExtension b lam v Φ χ₀ χ₁
    (packetBlockPSD_of_kineticGramPSD b lam v Φ χ₀ χ₁ hlam hΦ hχ₀ hχ₁)

end

end BookProof.Phi4
