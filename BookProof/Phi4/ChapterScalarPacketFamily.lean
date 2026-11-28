import BookProof.Phi4.ChapterScalarPacketForm

/-!
# The finite packet family: the `2 × 2` block certificate at arbitrary packet number

`BookProof/Phi4/ChapterScalarPacketForm.lean` builds the *two-amplitude* packet model: the Gram,
kinetic, gradient and wall matrices of two Schwartz packets `χ₀, χ₁`, the scalar certificate
`PacketBlockPSD a c b` (`0 ≤ a`, `0 ≤ c`, `‖b‖² ≤ a c`) for the `2 × 2` block, and the ordered
operator `dGamma (packetModeCol a c b)` with its positivity and Friedrichs extension.

This module replaces the pair `(χ₀, χ₁)` by an arbitrary finite family `χ : Fin n → 𝓢(V, ℂ)`:

* `packetGramFam`, `packetKineticFam`, `packetWallFam` — the Gram, kinetic and wall matrices of
  the family, entrywise the same integrals as the `Fin 2` versions;
* `packetBlockFam` — the **real block matrix**: kinetic real parts off the diagonal and
  kinetic-plus-wall real parts on it;
* **`packetFamilyPSD`** — the certificate, now the matrix statement
  `Matrix.PosSemidef (packetBlockFam …)` rather than three scalar inequalities;
* `packetModeColFam` — the one-particle matrix of the block, read as the columns `k ↦ B · e_k` of
  a `ℕ →₀ ℂ`-valued column family (modes `k ≥ n` are zero);
* **`isHermCol_packetModeColFam`**, **`isPosCol_packetModeColFam`** — the general criterion: a
  real symmetric positive-semidefinite block gives a Hermitian, positive one-particle matrix in
  the sense of `IsHermCol` / `IsPosCol`;
* **`kineticFam_posSemidef_of_real`** — the kinetic matrix of a real family is a Gram matrix in
  `ι → L²`, hence positive semidefinite (the `n`-ary Cauchy–Schwarz input);
* **`wallFam_diagonal_nonneg`** — the wall diagonals are nonnegative for a real profile and
  `λ ≥ 0`;
* **`packetFamilyPSD_of_real`** — the certificate, with only `λ ≥ 0` and reality as hypotheses;
* **`packetFamily_quadForm_nonneg`**, **`packetFamily_friedrichs_extension`** — the ordered
  operator of the family is positive on the finite-occupation domain and has a positive
  self-adjoint (Friedrichs) extension, with no analytic input left open.

## Relation to the `Fin 2` chapter

`packetBlockFam_two_*` record that at `n = 2` the block matrix has exactly the packet numbers
`packetBlockNumbers` on its diagonal and the kinetic mixing off it, so `packetFamilyPSD` at
`n = 2` is the matrix form of `PacketBlockPSD`.

As in the two-packet chapter, no convergence of the finite model to the continuum theory is
claimed, and the number-changing `a²b²` exchange term is not included.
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
variable {n : ℕ}

/-! ## The Gram, kinetic and wall matrices of a finite family -/

/-- The spatial Gram matrix of a finite family of packets, `Gᵢⱼ = ∫ χᵢ χⱼ`. -/
def packetGramFam (χ : Fin n → 𝓢(V, ℂ)) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j => packetPair (χ i) (χ j)

/-- The kinetic matrix of a finite family in an orthonormal frame,
`Kᵢⱼ = ½ Σ_m ∫ ∂ₘχᵢ ∂ₘχⱼ`. -/
def packetKineticFam {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ V)
    (χ : Fin n → 𝓢(V, ℂ)) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j => packetKinetic b (χ i) (χ j)

/-- The localized double-well wall matrix of a finite family,
`Wᵢⱼ = (λ/4) ∫ χᵢ χⱼ (Φ² − v²)²`. -/
def packetWallFam (lam v : ℝ) (Φ : 𝓢(V, ℂ)) (χ : Fin n → 𝓢(V, ℂ)) :
    Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j => ((lam : ℂ) / 4) *
    ∫ x, χ i x * χ j x * ((Φ x) ^ 2 - ((v : ℂ)) ^ 2) ^ 2

/-- **The real block matrix of the family**: the kinetic real parts off the diagonal and the
kinetic-plus-wall real parts on it.  This is the `n × n` generalization of the scalar triple
`(a, c, b)` of the two-packet chapter. -/
def packetBlockFam {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ V) (lam v : ℝ)
    (Φ : 𝓢(V, ℂ)) (χ : Fin n → 𝓢(V, ℂ)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j =>
    (packetKineticFam b χ i j).re
      + if i = j then (packetWallFam lam v Φ χ i i).re else 0

/-- **The finite packet-family certificate**: the real block matrix is positive semidefinite. -/
def packetFamilyPSD {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ V) (lam v : ℝ)
    (Φ : 𝓢(V, ℂ)) (χ : Fin n → 𝓢(V, ℂ)) : Prop :=
  (packetBlockFam b lam v Φ χ).PosSemidef

/-- The block matrix is the kinetic matrix plus the wall diagonal. -/
theorem packetBlockFam_eq_kinetic_add_diagonal {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ V) (lam v : ℝ) (Φ : 𝓢(V, ℂ)) (χ : Fin n → 𝓢(V, ℂ)) :
    packetBlockFam b lam v Φ χ
      = (Matrix.of fun i j => (packetKineticFam b χ i j).re)
        + Matrix.diagonal (fun i => (packetWallFam lam v Φ χ i i).re) := by
  ext i j
  by_cases h : i = j
  · subst h
    simp [packetBlockFam, Matrix.diagonal]
  · simp [packetBlockFam, Matrix.diagonal, h]

/-! ## The columns of the block matrix

The one-particle matrix of the `dGamma` layer is indexed by `ℕ`.  The family has `n` modes, and
mode `k ≥ n` is zero.  `Finsupp.onFinset` with support `range n` gives exactly that, with a
definitional `apply` rule. -/

/-- The `k`-th column of the block matrix, as a finitely supported complex vector on `ℕ`.
Modes `k ≥ n` give the zero column. -/
def packetModeColFam (B : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) : ℕ →₀ ℂ :=
  Finsupp.onFinset (Finset.range n)
    (fun j => if hk : k < n then
      if hj : j < n then ((B ⟨j, hj⟩ ⟨k, hk⟩ : ℝ) : ℂ) else 0 else 0)
    (by
      intro j hj
      beta_reduce at hj
      by_contra hjn
      simp only [Finset.mem_range, not_lt] at hjn
      by_cases hk : k < n
      · rw [dif_pos hk, dif_neg (by omega : ¬ j < n)] at hj
        exact hj rfl
      · rw [dif_neg hk] at hj
        exact hj rfl)

@[simp] theorem packetModeColFam_apply (B : Matrix (Fin n) (Fin n) ℝ) (k j : ℕ) :
    packetModeColFam B k j = if hk : k < n then
      (if hj : j < n then ((B ⟨j, hj⟩ ⟨k, hk⟩ : ℝ) : ℂ) else 0) else 0 :=
  Finsupp.onFinset_apply

/-- Modes past the family give the zero column. -/
theorem packetModeColFam_eq_zero (B : Matrix (Fin n) (Fin n) ℝ) {k : ℕ} (hk : n ≤ k) :
    packetModeColFam B k = 0 := by
  refine Finsupp.ext fun j => ?_
  rw [packetModeColFam_apply, dif_neg (by omega : ¬ k < n)]
  rfl

/-- The entry of the `k`-th column in mode `i < n` is the matrix entry. -/
@[simp] theorem packetModeColFam_apply_coe (B : Matrix (Fin n) (Fin n) ℝ) (i k : Fin n) :
    packetModeColFam B (k : ℕ) (i : ℕ) = ((B i k : ℝ) : ℂ) := by
  rw [packetModeColFam_apply, dif_pos k.2, dif_pos i.2]

/-- A symmetric real matrix has a Hermitian column family. -/
theorem isHermCol_packetModeColFam {B : Matrix (Fin n) (Fin n) ℝ} (hsymm : B.IsSymm) :
    IsHermCol (packetModeColFam B) := by
  intro j k
  by_cases hk : k < n
  · by_cases hj : j < n
    · rw [packetModeColFam_apply_coe B ⟨j, hj⟩ ⟨k, hk⟩,
        packetModeColFam_apply_coe B ⟨k, hk⟩ ⟨j, hj⟩, Complex.conj_ofReal,
        hsymm.apply ⟨j, hj⟩ ⟨k, hk⟩]
    · simp [packetModeColFam_apply, dif_pos hk, dif_neg hj]
  · simp [packetModeColFam_apply, dif_neg hk]

/-- A real positive-semidefinite matrix is symmetric. -/
theorem isSymm_of_posSemidef {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.PosSemidef) :
    B.IsSymm := by
  ext i j
  have h := congrFun (congrFun hB.isHermitian j) i
  simpa [Matrix.conjTranspose_apply] using h.symm

/-! ## The PSD bridge

A real symmetric positive-semidefinite matrix has a nonnegative complex sesquilinear form.  This
is the algebraic content the one-particle layer consumes: it is what turns the matrix certificate
into `IsPosCol`. -/

/-- The real part of the complex sesquilinear form of a real matrix is the sum of the real
quadratic forms of its real and imaginary parts. -/
theorem sesqui_re_eq (z : Fin n → ℂ) {B : Matrix (Fin n) (Fin n) ℝ} :
    (∑ i, ∑ j, (starRingEnd ℂ) (z i) * ((B i j : ℝ) : ℂ) * z j).re
      = (∑ i, ∑ j, B i j * (z i).re * (z j).re)
        + ∑ i, ∑ j, B i j * (z i).im * (z j).im := by
  have hterm : ∀ i j : Fin n,
      ((starRingEnd ℂ) (z i) * ((B i j : ℝ) : ℂ) * z j).re
        = B i j * (z i).re * (z j).re + B i j * (z i).im * (z j).im := by
    intro i j
    have h1 : (starRingEnd ℂ) (z i) * ((B i j : ℝ) : ℂ) * z j
        = ((B i j : ℝ) : ℂ) * ((starRingEnd ℂ) (z i) * z j) := by ring
    rw [h1, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re,
      Complex.conj_re, Complex.conj_im]
    ring
  calc (∑ i, ∑ j, (starRingEnd ℂ) (z i) * ((B i j : ℝ) : ℂ) * z j).re
      = ∑ i, (∑ j, (starRingEnd ℂ) (z i) * ((B i j : ℝ) : ℂ) * z j).re :=
        Complex.re_sum Finset.univ _
    _ = ∑ i, ∑ j, ((starRingEnd ℂ) (z i) * ((B i j : ℝ) : ℂ) * z j).re :=
        Finset.sum_congr rfl fun i _ => Complex.re_sum Finset.univ _
    _ = ∑ i, ∑ j, (B i j * (z i).re * (z j).re + B i j * (z i).im * (z j).im) :=
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hterm i j
    _ = (∑ i, ∑ j, B i j * (z i).re * (z j).re)
          + ∑ i, ∑ j, B i j * (z i).im * (z j).im := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_add_distrib

/-- The quadratic form of a real symmetric matrix, in coordinates. -/
theorem posSemidef_sum_re_nonneg {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.PosSemidef)
    (w : Fin n → ℝ) : 0 ≤ ∑ i, ∑ j, B i j * w i * w j := by
  have h := hB.dotProduct_mulVec_nonneg w
  have heq : (star w ⬝ᵥ B.mulVec w) = ∑ i, ∑ j, B i j * w i * w j := by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_trivial]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rwa [heq] at h

/-- **A real PSD matrix has a nonnegative complex quadratic form.**  Splitting the complex vector
into real and imaginary parts, the sesquilinear form is the sum of the two real quadratic forms,
each nonnegative. -/
theorem posSemidef_sesqui_re_nonneg {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.PosSemidef)
    (z : Fin n → ℂ) :
    0 ≤ (∑ i, ∑ j, (starRingEnd ℂ) (z i) * ((B i j : ℝ) : ℂ) * z j).re := by
  rw [sesqui_re_eq z]
  exact add_nonneg (posSemidef_sum_re_nonneg hB fun i => (z i).re)
    (posSemidef_sum_re_nonneg hB fun i => (z i).im)

/-! ## Finset bookkeeping: a `Fin n` sum is the matching `Finset ℕ` sum -/

/-- A sum over `Fin n` with the indicator of a set `S` equals the sum over `S`, provided the
summand vanishes past `n`. -/
theorem sum_fin_ite_eq_sum_finset {M : Type*} [AddCommMonoid M] (S : Finset ℕ) (g : ℕ → M)
    (hvan : ∀ j : ℕ, n ≤ j → g j = 0) :
    (∑ i : Fin n, (if (i : ℕ) ∈ S then g ↑i else 0)) = ∑ j ∈ S, g j := by
  let T : Finset (Fin n) := Finset.univ.filter fun i => (i : ℕ) ∈ S
  have hT : T.image Fin.val = S.filter fun j => j < n := by
    ext j
    constructor
    · intro hj
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hj
      exact Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hi).2, i.2⟩
    · intro hj
      obtain ⟨hjS, hjn⟩ := Finset.mem_filter.1 hj
      exact Finset.mem_image.2
        ⟨⟨j, hjn⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hjS⟩, rfl⟩
  have hL : (∑ i : Fin n, (if (i : ℕ) ∈ S then g ↑i else 0)) = ∑ i ∈ T, g ↑i :=
    (Finset.sum_filter (s := Finset.univ) (p := fun i : Fin n => (i : ℕ) ∈ S)
      (f := fun i => g ↑i)).symm
  rw [hL]
  have hbij : (∑ i ∈ T, g ↑i) = ∑ j ∈ (S.filter fun j => j < n), g j := by
    refine Finset.sum_bij (fun i _ => (i : ℕ)) ?_ ?_ ?_ ?_
    · intro i hi
      have hiS : (i : ℕ) ∈ S := by simpa [T] using hi
      exact Finset.mem_filter.2 ⟨hiS, i.2⟩
    · intro i _ i' _ h
      exact Fin.ext h
    · intro j hj
      obtain ⟨hjS, hjn⟩ := Finset.mem_filter.1 hj
      exact ⟨⟨j, hjn⟩, by simp [T, hjS], rfl⟩
    · intro i _
      rfl
  rw [hbij]
  exact Finset.sum_subset (Finset.filter_subset _ _) (fun j hjS hjnot => hvan j (by
    simp only [Finset.mem_filter, not_and] at hjnot
    exact Nat.le_of_not_lt (hjnot hjS)))

/-- **The general positivity criterion for the one-particle matrix.**  A real symmetric
positive-semidefinite block gives a positive one-particle matrix on the whole finite-occupation
domain: the `2 × 2` clause `‖b‖² ≤ a c` is replaced by matrix positive semidefiniteness. -/
theorem isPosCol_packetModeColFam {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.PosSemidef) :
    IsPosCol (packetModeColFam B) := by
  intro S c
  classical
  set z : Fin n → ℂ := fun i => if (i : ℕ) ∈ S then c ↑i else 0 with hz
  have hz_apply : ∀ i : Fin n, z i = if (i : ℕ) ∈ S then c ↑i else 0 := fun i => by rw [hz]
  have hcol : ∀ (i k : Fin n), packetModeColFam B (k : ℕ) (i : ℕ) = ((B i k : ℝ) : ℂ) :=
    fun i k => packetModeColFam_apply_coe B i k
  have hsolve : ∀ j : ℕ, n ≤ j →
      (∑ k ∈ S, (starRingEnd ℂ) (c j) * (packetModeColFam B k) j * c k) = 0 := by
    intro j hj
    have hjn : ¬ j < n := by omega
    refine Finset.sum_eq_zero fun k _ => ?_
    simp [packetModeColFam_apply, hjn]
  have hinner : ∀ i : Fin n,
      (∑ k ∈ S, (starRingEnd ℂ) (c ↑i) * (packetModeColFam B k) (i : ℕ) * c k)
        = ∑ k : Fin n,
            if (k : ℕ) ∈ S then (starRingEnd ℂ) (c ↑i) * ((B i k : ℝ) : ℂ) * c ↑k else 0 := by
    intro i
    rw [← sum_fin_ite_eq_sum_finset (n := n) S
      (fun k => (starRingEnd ℂ) (c ↑i) * (packetModeColFam B k) (i : ℕ) * c k)
      (fun k hk => by simp [packetModeColFam_eq_zero B hk])]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hk : (k : ℕ) ∈ S
    · rw [if_pos hk, if_pos hk, hcol i k]
    · rw [if_neg hk, if_neg hk]
  have hconv : (∑ j ∈ S, ∑ k ∈ S,
        (starRingEnd ℂ) (c j) * (packetModeColFam B k) j * c k)
      = ∑ i, ∑ j', (starRingEnd ℂ) (z i) * ((B i j' : ℝ) : ℂ) * z j' := by
    rw [← sum_fin_ite_eq_sum_finset (n := n) S
      (fun j => ∑ k ∈ S, (starRingEnd ℂ) (c j) * (packetModeColFam B k) j * c k) hsolve]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hinner i]
    by_cases hi : (i : ℕ) ∈ S
    · rw [if_pos hi]
      refine Finset.sum_congr rfl fun j' _ => ?_
      rw [hz_apply i, hz_apply j', if_pos hi]
      by_cases hj' : (j' : ℕ) ∈ S
      · rw [if_pos hj', if_pos hj']
      · rw [if_neg hj', if_neg hj']
        ring
    · rw [if_neg hi]
      refine (Finset.sum_eq_zero fun j' _ => ?_).symm
      simp [hz_apply i, hi]
  rw [hconv]
  exact posSemidef_sesqui_re_nonneg hB z

/-! ## The kinetic matrix of a real family is a Gram matrix -/

/-- **The kinetic matrix of a real-valued family is positive semidefinite.**  All entries are half
the `L²` inner product of the gradients, taken in the Hilbert space `ι → L²`, so the quadratic
form of the matrix is a sum of squared norms. -/
theorem kineticFam_posSemidef_of_real {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ V)
    (χ : Fin n → 𝓢(V, ℂ)) (hχ : ∀ i, IsRealValued (χ i)) :
    (Matrix.of fun i j => (packetKineticFam b χ i j).re).PosSemidef := by
  classical
  let z : Fin n → ι → V → ℝ := fun i m x => ((∂_{b m} (χ i) : 𝓢(V, ℂ)) x).re
  have hz : ∀ i m, MemLp (z i m) 2 (volume : Measure V) := fun i m => memLp_re_schwartz _
  let u : Fin n → PiLp 2 (fun _ : ι => Lp ℝ 2 (volume : Measure V)) := fun i =>
    (WithLp.equiv 2 ((_ : ι) → Lp ℝ 2 (volume : Measure V))).symm fun m =>
      (hz i m).toLp (z i m)
  have hu : ∀ i m, (u i).ofLp m = (hz i m).toLp (z i m) := fun i m => rfl
  have hinner : ∀ i j : Fin n, inner ℝ (u i) (u j) = ∑ m, ∫ x, z i m x * z j m x := by
    intro i j
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [hu]
    exact inner_toLp (hz i m) (hz j m)
  have hK : ∀ i j : Fin n, (packetKineticFam b χ i j).re
      = (1 / 2) * inner ℝ (u i) (u j) := by
    intro i j
    rw [hinner i j]
    simp only [packetKineticFam, Matrix.of_apply, packetKinetic]
    rw [show ((1 / 2 : ℂ)) = (((1 / 2 : ℝ)) : ℂ) from by norm_num, Complex.re_ofReal_mul,
      Complex.re_sum]
    congr 1
    exact Finset.sum_congr rfl fun m _ => re_integral_eq_of_pointwise fun x => by
      rw [(IsRealValued.lineDeriv (hχ i) (b m)).eq_ofReal x,
        (IsRealValued.lineDeriv (hχ j) (b m)).eq_ofReal x]
      push_cast
      ring
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
  · ext i j
    rw [Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.of_apply, star_trivial]
    exact congrArg Complex.re (packetKinetic_comm b (χ j) (χ i))
  · intro x
    have hval : dotProduct (star x)
        (Matrix.mulVec (Matrix.of fun i j => (packetKineticFam b χ i j).re) x)
        = ∑ i, ∑ j, (1 / 2) * (x i * x j * inner ℝ (u i) (u j)) := by
      simp only [dotProduct, Pi.star_apply, star_trivial]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hmv : Matrix.mulVec (Matrix.of fun i j => (packetKineticFam b χ i j).re) x i
          = ∑ j, (packetKineticFam b χ i j).re * x j := rfl
      rw [hmv, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hK i j]
      ring
    rw [hval]
    have hnorm : (∑ i, ∑ j, (1 / 2) * (x i * x j * inner ℝ (u i) (u j)))
        = (1 / 2) * inner ℝ (∑ i, x i • u i) (∑ i, x i • u i) := by
      rw [sum_inner, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [real_inner_smul_left, inner_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [real_inner_smul_right]
      ring
    rw [hnorm]
    have hnn := real_inner_self_nonneg (x := ∑ i, x i • u i)
    linarith

/-! ## The wall diagonals are nonnegative -/

/-- **The wall diagonal of a real-valued packet is nonnegative** for a real profile and `λ ≥ 0`. -/
theorem wallFam_diagonal_nonneg (lam v : ℝ) (Φ : 𝓢(V, ℂ)) (χ : Fin n → 𝓢(V, ℂ))
    (hlam : 0 ≤ lam) (hΦ : IsRealValued Φ) (hχ : ∀ i, IsRealValued (χ i)) :
    ∀ i, 0 ≤ (packetWallFam lam v Φ χ i i).re := by
  intro i
  have hF : ∀ x : V, χ i x * χ i x * ((Φ x) ^ 2 - ((v : ℂ)) ^ 2) ^ 2
      = ((((χ i x).re) ^ 2 * ((((Φ x).re) ^ 2 - v ^ 2) ^ 2) : ℝ) : ℂ) :=
    fun x => wallIntegrand_eq_ofReal hΦ (hχ i) v x
  have hnn : ∀ x : V, 0 ≤ ((χ i x).re) ^ 2 * ((((Φ x).re) ^ 2 - v ^ 2) ^ 2) :=
    fun x => mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hmain := re_integral_nonneg_of_pointwise hF hnn
  have hval : (packetWallFam lam v Φ χ i i).re
      = (lam / 4) * (∫ x, χ i x * χ i x * ((Φ x) ^ 2 - ((v : ℂ)) ^ 2) ^ 2).re := by
    simp [packetWallFam, Matrix.of_apply, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im]
  rw [hval]
  exact mul_nonneg (by positivity) hmain

/-! ## The certificate for real packets -/

/-- **The finite packet-family certificate for real packets and a real profile with `λ ≥ 0`.**
The kinetic matrix is positive semidefinite (`kineticFam_posSemidef_of_real`) and the wall
contributes a nonnegative diagonal, so the sum is positive semidefinite. -/
theorem packetFamilyPSD_of_real {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ V)
    (lam v : ℝ) (Φ : 𝓢(V, ℂ)) (χ : Fin n → 𝓢(V, ℂ)) (hlam : 0 ≤ lam)
    (hΦ : IsRealValued Φ) (hχ : ∀ i, IsRealValued (χ i)) :
    packetFamilyPSD b lam v Φ χ := by
  unfold packetFamilyPSD
  rw [packetBlockFam_eq_kinetic_add_diagonal]
  exact (kineticFam_posSemidef_of_real b χ hχ).add
    (Matrix.PosSemidef.diagonal fun i => wallFam_diagonal_nonneg lam v Φ χ hlam hΦ hχ i)

/-! ## The ordered operator of the family -/

/-- The ordered operator of the family: the second quantization `dΓ` of the block matrix's
one-particle matrix. -/
def packetFamilyOp {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ V) (lam v : ℝ)
    (Φ : 𝓢(V, ℂ)) (χ : Fin n → 𝓢(V, ℂ)) : FockAlg →ₗ[ℂ] FockAlg :=
  dGamma (packetModeColFam (packetBlockFam b lam v Φ χ))

/-- The one-particle matrix of the family is Hermitian whenever the block is symmetric. -/
theorem isHermCol_packetFamily {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ V)
    (lam v : ℝ) (Φ : 𝓢(V, ℂ)) (χ : Fin n → 𝓢(V, ℂ)) (h : packetFamilyPSD b lam v Φ χ) :
    IsHermCol (packetModeColFam (packetBlockFam b lam v Φ χ)) :=
  isHermCol_packetModeColFam (isSymm_of_posSemidef h)

/-- The one-particle matrix of the family is positive whenever the block is. -/
theorem isPosCol_packetFamily {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ V)
    (lam v : ℝ) (Φ : 𝓢(V, ℂ)) (χ : Fin n → 𝓢(V, ℂ)) (h : packetFamilyPSD b lam v Φ χ) :
    IsPosCol (packetModeColFam (packetBlockFam b lam v Φ χ)) :=
  isPosCol_packetModeColFam h

/-- The operator is symmetric on the finite-occupation domain. -/
theorem packetFamilyOp_symmetricOn {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ V)
    (lam v : ℝ) (Φ : 𝓢(V, ℂ)) (χ : Fin n → 𝓢(V, ℂ)) (h : packetFamilyPSD b lam v Φ χ) :
    SymmetricOn (lpFiniteModes Conf)
      (dGammaOp (packetModeColFam (packetBlockFam b lam v Φ χ))) :=
  dGammaOp_symmetricOn (isHermCol_packetFamily b lam v Φ χ h)

/-- **The quadratic form of the family's operator is nonnegative.** -/
theorem packetFamily_quadForm_nonneg {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ V)
    (lam v : ℝ) (Φ : 𝓢(V, ℂ)) (χ : Fin n → 𝓢(V, ℂ)) (h : packetFamilyPSD b lam v Φ χ)
    (x : lpFiniteModes Conf) :
    0 ≤ quadForm (dGammaOp (packetModeColFam (packetBlockFam b lam v Φ χ))) x :=
  dGammaOp_quadForm_nonneg (isPosCol_packetFamily b lam v Φ χ h) x

/-- **The family's operator has a positive self-adjoint (Friedrichs) extension.** -/
theorem packetFamily_friedrichs_extension {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ V) (lam v : ℝ) (Φ : 𝓢(V, ℂ)) (χ : Fin n → 𝓢(V, ℂ))
    (h : packetFamilyPSD b lam v Φ χ) :
    ∃ (Dom : Submodule ℂ Fock) (A : Dom →ₗ[ℂ] Fock),
      IsPositiveSelfAdjointExtension
        (dGammaOp (packetModeColFam (packetBlockFam b lam v Φ χ))) A :=
  dGamma_friedrichs_extension (isHermCol_packetFamily b lam v Φ χ h)
    (isPosCol_packetFamily b lam v Φ χ h)

/-- **The family's operator has a positive self-adjoint extension for real packets**, with no
analytic input left as a hypothesis. -/
theorem packetFamily_friedrichs_extension_of_real {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ V) (lam v : ℝ) (Φ : 𝓢(V, ℂ)) (χ : Fin n → 𝓢(V, ℂ))
    (hlam : 0 ≤ lam) (hΦ : IsRealValued Φ) (hχ : ∀ i, IsRealValued (χ i)) :
    ∃ (Dom : Submodule ℂ Fock) (A : Dom →ₗ[ℂ] Fock),
      IsPositiveSelfAdjointExtension
        (dGammaOp (packetModeColFam (packetBlockFam b lam v Φ χ))) A :=
  packetFamily_friedrichs_extension b lam v Φ χ
    (packetFamilyPSD_of_real b lam v Φ χ hlam hΦ hχ)

/-! ## Agreement with the two-packet chapter -/

/-- The Gram matrix of the two packets is the family Gram matrix of `![χ₀, χ₁]`. -/
theorem packetGramFam_two (χ₀ χ₁ : 𝓢(V, ℂ)) :
    packetGramFam (fun i : Fin 2 => packetFamily χ₀ χ₁ i) = packetGram χ₀ χ₁ := rfl

/-- The kinetic matrix of the two packets is the family kinetic matrix of `![χ₀, χ₁]`. -/
theorem packetKineticFam_two {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ V)
    (χ₀ χ₁ : 𝓢(V, ℂ)) :
    packetKineticFam b (fun i : Fin 2 => packetFamily χ₀ χ₁ i) = packetKineticMat b χ₀ χ₁ := rfl

/-- The wall matrix of the two packets is the family wall matrix of `![χ₀, χ₁]`. -/
theorem packetWallFam_two (lam v : ℝ) (Φ χ₀ χ₁ : 𝓢(V, ℂ)) :
    packetWallFam lam v Φ (fun i : Fin 2 => packetFamily χ₀ χ₁ i)
      = packetWall lam v Φ χ₀ χ₁ := rfl

/-- The `0 0` entry of the block at `n = 2` is the first packet number. -/
theorem packetBlockFam_two_zero_zero {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ V)
    (lam v : ℝ) (Φ χ₀ χ₁ : 𝓢(V, ℂ)) :
    packetBlockFam b lam v Φ (fun i : Fin 2 => packetFamily χ₀ χ₁ i) 0 0
      = (packetBlockNumbers b lam v Φ χ₀ χ₁).1 := rfl

/-- The `1 1` entry of the block at `n = 2` is the second packet number. -/
theorem packetBlockFam_two_one_one {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ V)
    (lam v : ℝ) (Φ χ₀ χ₁ : 𝓢(V, ℂ)) :
    packetBlockFam b lam v Φ (fun i : Fin 2 => packetFamily χ₀ χ₁ i) 1 1
      = (packetBlockNumbers b lam v Φ χ₀ χ₁).2.1 := rfl

/-- The `0 1` entry of the block at `n = 2` is the kinetic mixing. -/
theorem packetBlockFam_two_zero_one {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ V)
    (lam v : ℝ) (Φ χ₀ χ₁ : 𝓢(V, ℂ)) :
    packetBlockFam b lam v Φ (fun i : Fin 2 => packetFamily χ₀ χ₁ i) 0 1
      = (packetKineticMat b χ₀ χ₁ 0 1).re := by
  simp [packetBlockFam, packetKineticFam, packetKineticMat, packetFamily]

end

end BookProof.Phi4
