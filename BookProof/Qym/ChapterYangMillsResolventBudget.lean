import BookProof.Textbook.ChapterH6
import BookProof.Sirk.ChapterSirkCrtPrecision
import BookProof.Toolbox.ChapterUnboundedSpectrum
import Mathlib.Tactic.NoncommRing

/-! # Uniform resolvent and mass error bookkeeping for softmodes.md U2–U4

The operator norm prices the entire space. The hypotheses below distinguish a
head reconstruction, the two coupling blocks and an optional tail completion.
A spectral identification of the physical edges remains necessary to apply the
reciprocal estimates to Yang–Mills. -/

namespace BookProof.YangMillsResolventBudget

open BookProof.ChapterH6

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- With P the retained projection and Q its complement the residual consists of
four blocks. X and Y denote lifted head and tail approximations, respectively.
The algebra even works without orthogonality or commutation. -/
theorem full_resolvent_error (R P Q X Y : E →L[ℂ] E) (hsum : P + Q = 1) :
    ‖R - (X + Y)‖ ≤ ‖P * R * P - X‖ + ‖P * R * Q‖ +
      ‖Q * R * P‖ + ‖Q * R * Q - Y‖ := by
  have h : R - (X + Y) =
      (P * R * P - X) + P * R * Q + Q * R * P + (Q * R * Q - Y) := by
    calc
      _ = (P + Q) * R * (P + Q) - (X + Y) := by simp [hsum]
      _ = _ := by noncomm_ring
  rw [h]
  exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
    (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)

/-- A fixed minimum order controls every admitted rank. T includes the entire tail,
S solves, O the Gram and transfer defect, F assembly/rounding. Any off-block
contribution must appear in one of these operator-norm budgets. -/
theorem uniform_resolvent_envelope {q : ℕ → ℕ} {q₀ : ℕ} {C D a T S O F : ℝ}
    {err : ℕ → ℝ} {admitted : Set ℕ} (hC : 0 ≤ C) (hD : 0 ≤ D) (ha : 0 ≤ a)
    (hq : ∀ m ∈ admitted, q₀ ≤ q m)
    (hb : ∀ m ∈ admitted, err m ≤ sirkBound C D a 1 (q m) + T + S + O + F) :
    ∀ m ∈ admitted, err m ≤ sirkBound C D a 1 q₀ + T + S + O + F := by
  intro m hm
  have h := sirk_error_bound_antitone C D a 1 hC hD zero_le_one ha (hq m hm)
  linarith [hb m hm]

/-- Absolute edge test for the complete positive resolvent, valid also for a threshold. -/
theorem resolvent_norm_lt {R approx : E →L[ℂ] E} {ε cap : ℝ}
    (herr : ‖R - approx‖ ≤ ε) (hmargin : ‖approx‖ + ε < cap) : ‖R‖ < cap := by
  calc
    ‖R‖ = ‖(R - approx) + approx‖ := by rw [sub_add_cancel]
    _ ≤ _ := norm_add_le _ _
    _ < cap := by linarith

/-- Stability of the upper Rayleigh edge on a common test family. This works for
a spectral threshold without a maximizing vector. Using it on a ground complement
requires identification of that *whole* physical subspace. -/
theorem upper_edge_error {ι : Type*} {f g : ι → ℝ} {μ est ε : ℝ}
    (hf : IsLUB (Set.range f) μ) (hg : IsLUB (Set.range g) est)
    (herr : ∀ i, |f i - g i| ≤ ε) : |μ - est| ≤ ε := by
  have h₁ : μ ≤ est + ε := by
    apply hf.2
    rintro _ ⟨i, rfl⟩
    have h := hg.1 (Set.mem_range_self i)
    linarith [(abs_le.mp (herr i)).2]
  have h₂ : est ≤ μ + ε := by
    apply hg.2
    rintro _ ⟨i, rfl⟩
    have h := hf.1 (Set.mem_range_self i)
    linarith [(abs_le.mp (herr i)).1]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- A full operator-norm enclosure controls every normalized Rayleigh test at once. -/
theorem rayleigh_error {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    {R A : F →L[ℂ] F} {ε : ℝ}
    (herr : ‖R - A‖ ≤ ε) {x : F} (hx : ‖x‖ = 1) :
    |(inner ℂ x (R x)).re - (inner ℂ x (A x)).re| ≤ ε := by
  rw [← Complex.sub_re, ← inner_sub_right, ← ContinuousLinearMap.sub_apply]
  calc
    _ ≤ _ := Complex.abs_re_le_norm _
    _ ≤ _ := norm_inner_le_norm _ _
    _ ≤ ‖x‖ * (‖R - A‖ * ‖x‖) :=
      mul_le_mul_of_nonneg_left ((R-A).le_opNorm _) (norm_nonneg _)
    _ ≤ ε := by simpa [hx] using herr

/-- If the calculated edge stays above a uniform denominator margin u, inversion
loses at most this many energy units. κ cancels in the difference. -/
theorem inverse_energy_error {s κ μ est ε u : ℝ} (hs : 0 ≤ s) (he : 0 ≤ ε)
    (hmargin : ε < u) (hu : u ≤ est) (herr : |μ - est| ≤ ε) :
    |s * (1 / μ - κ) - s * (1 / est - κ)| ≤ s * ε / (u * (u - ε)) := by
  have hμ : u - ε ≤ μ := by have := (abs_le.mp herr).1; linarith
  have hu0 : 0 < u := lt_of_le_of_lt he hmargin
  have hp : 0 < μ := lt_of_lt_of_le (sub_pos.mpr hmargin) hμ
  have ht : 0 < est := lt_of_lt_of_le hu0 hu
  have hd : u * (u - ε) ≤ est * μ := mul_le_mul hu hμ (sub_nonneg.mpr hmargin.le) ht.le
  have hid : s * (1 / μ - κ) - s * (1 / est - κ) = s * (est - μ) / (est * μ) := by
    field_simp
    ring
  rw [hid, abs_div, abs_mul, abs_of_nonneg hs, abs_of_pos (mul_pos ht hp), abs_sub_comm est μ]
  exact div_le_div₀ (mul_nonneg hs he) (mul_le_mul_of_nonneg_left herr hs)
    (mul_pos hu0 (sub_pos.mpr hmargin)) hd

/-- Price both edges above a populated ground. With an exact ground its charge is zero. -/
theorem two_edge_error {E₀ E₁ a₀ a₁ e₀ e₁ : ℝ}
    (h₀ : |E₀ - a₀| ≤ e₀) (h₁ : |E₁ - a₁| ≤ e₁) :
    |(E₁ - E₀) - (a₁ - a₀)| ≤ e₁ + e₀ := by
  rw [show (E₁ - E₀) - (a₁ - a₀) = (E₁ - a₁) - (E₀ - a₀) by ring]
  exact (abs_sub _ _).trans (add_le_add h₁ h₀)

/-- A single bound in energy units for every admitted rank, given independently
identified and ordered resolvent edges. The shift cancels when taking the gap. -/
theorem uniform_mass_error {admitted : Set ℕ} {est₀ est₁ : ℕ → ℝ}
    {μ₀ μ₁ s κ u ε : ℝ} (hs : 0 ≤ s) (he : 0 ≤ ε) (hu : ε < u)
    (h₀ : ∀ m ∈ admitted, u ≤ est₀ m ∧ |μ₀ - est₀ m| ≤ ε)
    (h₁ : ∀ m ∈ admitted, u ≤ est₁ m ∧ |μ₁ - est₁ m| ≤ ε) :
    ∀ m ∈ admitted,
      |(s * (1 / μ₁ - κ) - s * (1 / μ₀ - κ)) -
        (s * (1 / est₁ m - κ) - s * (1 / est₀ m - κ))| ≤
        2 * (s * ε / (u * (u - ε))) := by
  intro m hm
  rw [two_mul]
  exact two_edge_error
    (inverse_energy_error hs he hu (h₀ m hm).1 (h₀ m hm).2)
    (inverse_energy_error hs he hu (h₁ m hm).1 (h₁ m hm).2)

/-- A reported mass exceeds its common energy error only after spectral coverage
has supplied the estimate on the *identified* mass M. -/
theorem positive_margin {M estimate error : ℝ}
    (herr : |M - estimate| ≤ error) (htest : error < estimate) : 0 < M := by
  have := (abs_le.mp herr).1
  linarith

section RayleighEdges

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-- Upper edge tested on every unit vector in K. It can be a threshold. -/
def UpperEdgeOn (R : F →L[ℂ] F) (K : Submodule ℂ F) (μ : ℝ) : Prop :=
  IsLUB (Set.range fun x : {v : F // v ∈ K ∧ ‖v‖ = 1} => (inner ℂ (x : F) (R x)).re) μ

theorem upperEdgeOn_stability {R A : F →L[ℂ] F} {K : Submodule ℂ F} {μ est ε : ℝ}
    (hR : UpperEdgeOn R K μ) (hA : UpperEdgeOn A K est) (herr : ‖R - A‖ ≤ ε) :
    |μ - est| ≤ ε :=
  upper_edge_error hR hA (fun x => rayleigh_error herr x.property.2)

/-- Pass from a full-space rank-uniform resolvent bound to a rank-uniform mass error
using the full normalized Rayleigh sets of the same operator and its reconstructions.
For an excitation mass, the caller identifies R with the physical shifted inverse and
ground with its entire ground subspace. An approximate ground requires projection control. -/
theorem uniform_mass_error_of_rayleigh_edges {R : F →L[ℂ] F} {A : ℕ → F →L[ℂ] F}
    {ground : Submodule ℂ F} {admitted : Set ℕ} {est₀ est₁ : ℕ → ℝ} {μ₀ μ₁ s κ ε u : ℝ}
    (hs : 0 ≤ s) (he : 0 ≤ ε) (hu : ε < u)
    (h₀ : UpperEdgeOn R ⊤ μ₀) (h₁ : UpperEdgeOn R groundᗮ μ₁)
    (herr : ∀ m ∈ admitted, ‖R - A m‖ ≤ ε)
    (head : ∀ m ∈ admitted, UpperEdgeOn (A m) ⊤ (est₀ m) ∧ u ≤ est₀ m)
    (rest : ∀ m ∈ admitted, UpperEdgeOn (A m) groundᗮ (est₁ m) ∧ u ≤ est₁ m) :
    ∀ m ∈ admitted,
      |(s * (1 / μ₁ - κ) - s * (1 / μ₀ - κ)) -
        (s * (1 / est₁ m - κ) - s * (1 / est₀ m - κ))| ≤
        2 * (s * ε / (u * (u - ε))) :=
  uniform_mass_error hs he hu
    (fun m hm => ⟨(head m hm).2, upperEdgeOn_stability h₀ (head m hm).1 (herr m hm)⟩)
    (fun m hm => ⟨(rest m hm).2, upperEdgeOn_stability h₁ (rest m hm).1 (herr m hm)⟩)

end RayleighEdges

section EnergyProjection

open scoped InnerProductSpace

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- With R = T* T, the ideal energy-space Galerkin error is the square of the
entire omitted map. For a positive shifted Hamiltonian T is its inverse square root.
The projection acts on the image of the trial space in the energy norm. -/
theorem energy_projection_error (T : F →L[ℂ] F) (U : Submodule ℂ F)
    [U.HasOrthogonalProjection] :
    ‖star T * T - star T * U.starProjection * T‖ = ‖Uᗮ.starProjection * T‖ ^ 2 := by
  have heq : star T * T - star T * U.starProjection * T =
      star (Uᗮ.starProjection * T) * (Uᗮ.starProjection * T) := by
    rw [star_mul, (isSelfAdjoint_starProjection Uᗮ).star_eq, U.starProjection_orthogonal']
    noncomm_ring
    rw [← mul_assoc U.starProjection U.starProjection T,
      U.isIdempotentElem_starProjection.eq]
    module
  rw [heq, CStarRing.norm_star_mul_self, sq]

/-- For nested trial spaces the maximum ideal resolvent error actually decreases
weakly with rank, even when the omitted operator fails to converge to zero in norm. -/
theorem energy_projection_error_antitone (T : F →L[ℂ] F) {U V : Submodule ℂ F}
    [U.HasOrthogonalProjection] [V.HasOrthogonalProjection] (h : U ≤ V) :
    ‖star T * T - star T * V.starProjection * T‖ ≤
      ‖star T * T - star T * U.starProjection * T‖ := by
  have hV := energy_projection_error T V
  have hU := energy_projection_error T U
  rw [hV, hU]
  have hcomp : Vᗮ.starProjection * Uᗮ.starProjection = Vᗮ.starProjection :=
    Submodule.starProjection_comp_starProjection_of_le (Submodule.orthogonal_le h)
  have hn : ‖Vᗮ.starProjection * T‖ ≤ ‖Uᗮ.starProjection * T‖ := calc
    _ = ‖Vᗮ.starProjection * (Uᗮ.starProjection * T)‖ := by rw [← mul_assoc, hcomp]
    _ ≤ ‖Vᗮ.starProjection‖ * ‖Uᗮ.starProjection * T‖ := norm_mul_le _ _
    _ ≤ 1 * ‖Uᗮ.starProjection * T‖ := by
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      exact Submodule.starProjection_norm_le (K := Vᗮ)
    _ = _ := one_mul _
  exact pow_le_pow_left₀ (norm_nonneg _) hn 2

/-- An implementation may deviate from the variational solve at each rank. A uniform
bound on that deviation adds once to the initial whole-space error. -/
theorem inexact_energy_projection_envelope (T A : F →L[ℂ] F) {U V : Submodule ℂ F}
    [U.HasOrthogonalProjection] [V.HasOrthogonalProjection] (h : U ≤ V) {δ : ℝ}
    (hδ : ‖star T * V.starProjection * T - A‖ ≤ δ) :
    ‖star T * T - A‖ ≤ ‖Uᗮ.starProjection * T‖ ^ 2 + δ := by
  calc
    ‖star T * T - A‖
        = ‖(star T * T - star T * V.starProjection * T) +
            (star T * V.starProjection * T - A)‖ := by noncomm_ring
    _ ≤ ‖star T * T - star T * V.starProjection * T‖ +
        ‖star T * V.starProjection * T - A‖ := norm_add_le _ _
    _ ≤ ‖star T * T - star T * U.starProjection * T‖ + δ :=
      add_le_add (energy_projection_error_antitone T h) hδ
    _ = _ := by rw [energy_projection_error T U]

/-- A two-sided envelope for ordinary orthogonal compression of a *fixed* bounded
resolvent, including a non-self-adjoint complex shift. The initial subspace controls
both omitted maps. The head error is measured against the operator actually returned. -/
theorem nested_compression_envelope (R A : F →L[ℂ] F) {U V : Submodule ℂ F}
    [U.HasOrthogonalProjection] [V.HasOrthogonalProjection] (h : U ≤ V) {δ : ℝ}
    (hδ : ‖V.starProjection * R * V.starProjection - A‖ ≤ δ) :
    ‖R - A‖ ≤ ‖Uᗮ.starProjection * R‖ + ‖R * Uᗮ.starProjection‖ + δ := by
  have hleft : Vᗮ.starProjection * Uᗮ.starProjection = Vᗮ.starProjection :=
    Submodule.starProjection_comp_starProjection_of_le (Submodule.orthogonal_le h)
  have hright : Uᗮ.starProjection * Vᗮ.starProjection = Vᗮ.starProjection := by
    simpa only [star_mul, (isSelfAdjoint_starProjection Uᗮ).star_eq,
      (isSelfAdjoint_starProjection Vᗮ).star_eq] using congrArg star hleft
  have hL : ‖Vᗮ.starProjection * R‖ ≤ ‖Uᗮ.starProjection * R‖ := calc
    _ = ‖Vᗮ.starProjection * (Uᗮ.starProjection * R)‖ := by rw [← mul_assoc, hleft]
    _ ≤ ‖Vᗮ.starProjection‖ * ‖Uᗮ.starProjection * R‖ := norm_mul_le _ _
    _ ≤ _ := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right
        (Submodule.starProjection_norm_le (K := Vᗮ)) (norm_nonneg (Uᗮ.starProjection * R))
  have hR : ‖V.starProjection * R * Vᗮ.starProjection‖ ≤ ‖R * Uᗮ.starProjection‖ := calc
    _ = ‖V.starProjection * (R * Uᗮ.starProjection) * Vᗮ.starProjection‖ := by
      simp only [mul_assoc, hright]
    _ ≤ ‖V.starProjection * (R * Uᗮ.starProjection)‖ * ‖Vᗮ.starProjection‖ := norm_mul_le _ _
    _ ≤ ‖V.starProjection * (R * Uᗮ.starProjection)‖ := by
      simpa using mul_le_mul_of_nonneg_left (Submodule.starProjection_norm_le (K := Vᗮ))
        (norm_nonneg (V.starProjection * (R * Uᗮ.starProjection)))
    _ ≤ ‖V.starProjection‖ * ‖R * Uᗮ.starProjection‖ := norm_mul_le _ _
    _ ≤ _ := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right
        (Submodule.starProjection_norm_le (K := V)) (norm_nonneg (R * Uᗮ.starProjection))
  have split : R - A = Vᗮ.starProjection * R + V.starProjection * R * Vᗮ.starProjection +
      (V.starProjection * R * V.starProjection - A) := by
    rw [V.starProjection_orthogonal']
    noncomm_ring
  rw [split]
  exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add hL hR)) hδ)

end EnergyProjection

section CrtPrecisionBudget

open BookProof.SirkCrtPrecision
open BookProof.ChapterSirkEndToEnd

/-- Uniform resolvent envelope with an explicit CRT finite-precision rounding allocation
`m / S_crt m`, collapsing back to a rank-independent constant `F₀` whenever the CRT scale
grows fast enough (`m ≤ F₀ * S_crt m`). -/
theorem uniform_resolvent_envelope_crt {q S_crt : ℕ → ℕ} {q₀ : ℕ}
    {C D a T S O F₀ : ℝ} {err : ℕ → ℝ} {admitted : Set ℕ}
    (hC : 0 ≤ C) (hD : 0 ≤ D) (ha : 0 ≤ a)
    (hq : ∀ m ∈ admitted, q₀ ≤ q m)
    (hS : ∀ m ∈ admitted, 0 < S_crt m)
    (hscale : ∀ m ∈ admitted, (m : ℝ) ≤ F₀ * (S_crt m : ℝ))
    (hb : ∀ m ∈ admitted, err m ≤ sirkBound C D a 1 (q m) + T + S + O + (m : ℝ) / (S_crt m : ℝ)) :
    ∀ m ∈ admitted, err m ≤ sirkBound C D a 1 q₀ + T + S + O + F₀ := by
  intro m hm
  have h1 := sirk_error_bound_antitone C D a 1 hC hD zero_le_one ha (hq m hm)
  have hSr : (0 : ℝ) < (S_crt m : ℝ) := Nat.cast_pos.mpr (hS m hm)
  have h2 : (m : ℝ) / (S_crt m : ℝ) ≤ F₀ := (div_le_iff₀ hSr).mpr (hscale m hm)
  linarith [hb m hm]

/-- Explicit CRT U4 absolute edge test from the finite-precision Hashimoto–Nodera bound
`sirk_max_error_crt_explicit`. -/
theorem crt_u4_resolvent_gap_explicit {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] {k m : ℕ} (sys : CrtSystem k)
    {S : ℕ} (hS : 0 < S) (V : EuclideanSpace ℂ (Fin m) →L[ℂ] E) (R : E →L[ℂ] E)
    (B : Matrix (Fin m) (Fin m) ℂ) (C Dmin h cap : ℝ) (hC : 0 ≤ C) (hD : 0 ≤ Dmin)
    (hViso : ∀ x, ‖V x‖ = ‖x‖) (hVadj : ∀ u : E, ‖V.adjoint u‖ ≤ ‖u‖)
    (hpoint : ∀ v : E,
      ‖R v - sirkApprox V (matToCLM B) v‖ ≤ sirkBound C Dmin h ‖v‖ m)
    (hre : ∀ i j, 2 * (S : ℝ) * |(B i j).re| + 1 < (sys.modulus : ℝ))
    (him : ∀ i j, 2 * (S : ℝ) * |(B i j).im| + 1 < (sys.modulus : ℝ))
    (hmargin : ‖sirkApprox V (matToCLM (crtQuantMatrix sys S B))‖ +
      (sirkBound C Dmin h 1 m + (m : ℝ) / (S : ℝ)) < cap) :
    ‖R‖ < cap := by
  have herr := sirk_max_error_crt_explicit sys hS V R B C Dmin h hC hD hViso hVadj hpoint hre him
  exact resolvent_norm_lt herr hmargin

/-- U4 resolvent-gap transfer from an ultrafinitist `U-SIRK` error certificate `‖R_u - A_u‖ ≤ e_u`
across explicit CRT operator and reduced-approximant discrepancies `δ_op`, `δ_approx`. -/
theorem crt_u4_transfer_from_uSirk {N : ℕ}
    {R_real A_real R_u A_u : EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N)}
    {e_u δ_op δ_approx cap : ℝ}
    (hu : ‖R_u - A_u‖ ≤ e_u)
    (hδ_op : ‖R_real - R_u‖ ≤ δ_op)
    (hδ_approx : ‖A_real - A_u‖ ≤ δ_approx)
    (hmargin : ‖A_real‖ + (e_u + δ_op + δ_approx) < cap) :
    ‖R_real‖ < cap := by
  have herr : ‖R_real - A_real‖ ≤ e_u + δ_op + δ_approx := by
    have hsplit : R_real - A_real = (R_real - R_u) + (R_u - A_u) + (A_u - A_real) := by
      abel
    rw [hsplit]
    have h1 := norm_add_le ((R_real - R_u) + (R_u - A_u)) (A_u - A_real)
    have h2 := norm_add_le (R_real - R_u) (R_u - A_u)
    have hrev : ‖A_u - A_real‖ ≤ δ_approx := by rwa [norm_sub_rev]
    linarith
  exact resolvent_norm_lt herr hmargin

/-- Rank-uniform U3 mass-error transfer under CRT finite precision: when each admitted rank `m`
uses a CRT scale `S_crt m` obeying `m ≤ F₀ * S_crt m`, the total error budget `ε_exact + F₀`
is independent of `m` and converts to a uniform mass gap error via `uniform_mass_error`. -/
theorem crt_uniform_mass_error_of_rayleigh_edges {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] {R : F →L[ℂ] F} {A_crt : ℕ → F →L[ℂ] F}
    {ground : Submodule ℂ F} {admitted : Set ℕ} {S_crt : ℕ → ℕ}
    {est₀ est₁ : ℕ → ℝ} {μ₀ μ₁ s κ ε_exact F₀ u : ℝ}
    (hs : 0 ≤ s) (he : 0 ≤ ε_exact + F₀) (hu : ε_exact + F₀ < u)
    (h₀ : UpperEdgeOn R ⊤ μ₀) (h₁ : UpperEdgeOn R groundᗮ μ₁)
    (hS : ∀ m ∈ admitted, 0 < S_crt m)
    (hscale : ∀ m ∈ admitted, (m : ℝ) ≤ F₀ * (S_crt m : ℝ))
    (herr : ∀ m ∈ admitted, ‖R - A_crt m‖ ≤ ε_exact + (m : ℝ) / (S_crt m : ℝ))
    (head : ∀ m ∈ admitted, UpperEdgeOn (A_crt m) ⊤ (est₀ m) ∧ u ≤ est₀ m)
    (rest : ∀ m ∈ admitted, UpperEdgeOn (A_crt m) groundᗮ (est₁ m) ∧ u ≤ est₁ m) :
    ∀ m ∈ admitted,
      |(s * (1 / μ₁ - κ) - s * (1 / μ₀ - κ)) -
        (s * (1 / est₁ m - κ) - s * (1 / est₀ m - κ))| ≤
        2 * (s * (ε_exact + F₀) / (u * (u - (ε_exact + F₀)))) := by
  refine uniform_mass_error_of_rayleigh_edges hs he hu h₀ h₁ ?_ head rest
  intro m hm
  have hSr : (0 : ℝ) < (S_crt m : ℝ) := Nat.cast_pos.mpr (hS m hm)
  have hdiv : (m : ℝ) / (S_crt m : ℝ) ≤ F₀ := (div_le_iff₀ hSr).mpr (hscale m hm)
  linarith [herr m hm]

end CrtPrecisionBudget

section SchurCorrection

open BookProof.ChapterSirkEndToEnd

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- The explicit Schur-complement tail correction to the compressed resolvent.
With `V` an isometric embedding, `P = V V*`, `Q = 1 - P`, `R = A⁻¹` and `B` the
inverse of the compressed block `V* A V`, the identity
`V* R V = B + B (V* A Q) (Q R Q) (Q A V) B` separates the finite-window value `B`
from the discarded-block tail `Q R Q` and the two off-block couplings. -/
noncomputable def schurTailTerm (V : F →L[ℂ] E) (A R : E →L[ℂ] E)
    (B : F →L[ℂ] F) : F →L[ℂ] F :=
  (B.comp ((V.adjoint.comp (A.comp (sirkComplement V))).comp
    (((sirkComplement V).comp (R.comp (sirkComplement V))).comp
      ((sirkComplement V).comp (A.comp V))))).comp B

/-- **The `YA8(c)` Schur-complement correction identity.**  For a two-sided inverse
`R` of `A` and a two-sided inverse `B` of `V* A V`, the compressed resolvent differs
from the finite compressed inverse `B` by exactly the transported discarded-block
tail term. -/
theorem compressed_resolvent_schur_correction (V : F →L[ℂ] E) (A R : E →L[ℂ] E)
    (B : F →L[ℂ] F)
    (hVV : V.adjoint.comp V = ContinuousLinearMap.id ℂ F)
    (hAR : A * R = 1) (hRA : R * A = 1)
    (hBC : B * (V.adjoint.comp (A.comp V)) = 1)
    (hCB : (V.adjoint.comp (A.comp V)) * B = 1) :
    V.adjoint.comp (R.comp V) = B + schurTailTerm V A R B := by
  set P : E →L[ℂ] E := sirkReconstruction V with hP
  set Q : E →L[ℂ] E := sirkComplement V with hQ
  have hPP : P * P = P := sirkReconstruction_idem V hVV
  have hQQ : Q * Q = Q := sirkComplement_idem V hVV
  have hVadjVa : ∀ y : F, V.adjoint (V y) = y := fun y => by
    simpa using congrArg (fun f : F →L[ℂ] F => f y) hVV
  have hsum : P + Q = 1 := by
    simp only [hP, hQ]
    ext y
    simp [sirkReconstruction, sirkComplement]
  have hPQ : P * Q = 0 := by
    simp only [hP, hQ]
    ext y
    simp [sirkReconstruction, sirkComplement, hVadjVa]
  have hQP : Q * P = 0 := by
    simp only [hP, hQ]
    ext y
    simp [sirkReconstruction, sirkComplement, hVadjVa]
  have hPV : P.comp V = V := sirkReconstruction_comp_self V hVV
  have hVadjP : V.adjoint.comp P = V.adjoint :=
    sirk_adjoint_comp_reconstruction V hVV
  have hBCa : ∀ z : F, B (V.adjoint (A (V z))) = z := fun z => by
    simpa [ContinuousLinearMap.comp_apply] using
      congrArg (fun f : F →L[ℂ] F => f z) hBC
  have hCBa : ∀ z : F, V.adjoint (A (V (B z))) = z := fun z => by
    simpa [ContinuousLinearMap.comp_apply] using
      congrArg (fun f : F →L[ℂ] F => f z) hCB
  set D : E →L[ℂ] E := V.comp (B.comp V.adjoint) with hD
  have hDAPP : D * (P * A * P) = P := by
    ext y
    simp only [hD, hP, sirkReconstruction, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.mul_apply]
    simp [hVadjVa, hBCa]
  have hAPPD : (P * A * P) * D = P := by
    ext y
    simp only [hD, hP, sirkReconstruction, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.mul_apply]
    simp [hVadjVa, hCBa]
  have hDP : D * P = D := by
    ext y
    simp only [hD, hP, sirkReconstruction, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.mul_apply]
    simp [hVadjVa]
  have hPD : P * D = D := by
    ext y
    simp only [hD, hP, sirkReconstruction, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.mul_apply]
    simp [hVadjVa]
  have hVDV : V.adjoint.comp (D.comp V) = B := by
    ext z
    simp only [hD, ContinuousLinearMap.comp_apply]
    simp [hVadjVa]
  have heq1 : (P * A * P) * (P * R * P) + (P * A * Q) * (Q * R * P) = P := by
    have h0 : P * A * R * P = P := by
      calc
        P * A * R * P = P * (A * R) * P := by noncomm_ring
        _ = P * P := by rw [hAR]; simp
        _ = P := hPP
    have t1 : (P * A * P) * (P * R * P) = P * A * P * R * P := by
      calc
        (P * A * P) * (P * R * P) = P * A * (P * P) * R * P := by noncomm_ring
        _ = P * A * P * R * P := by rw [hPP]
    have t2 : (P * A * Q) * (Q * R * P) = P * A * Q * R * P := by
      calc
        (P * A * Q) * (Q * R * P) = P * A * (Q * Q) * R * P := by noncomm_ring
        _ = P * A * Q * R * P := by rw [hQQ]
    calc
      (P * A * P) * (P * R * P) + (P * A * Q) * (Q * R * P)
          = P * A * P * R * P + P * A * Q * R * P := by rw [t1, t2]
      _ = P * A * ((P + Q) * R * P) := by noncomm_ring
      _ = P * A * R * P := by rw [hsum]; noncomm_ring
      _ = P := h0
  have heq2 : (Q * R * P) * (P * A * P) + (Q * R * Q) * (Q * A * P) = 0 := by
    have h0 : Q * R * A * P = 0 := by
      calc
        Q * R * A * P = Q * (R * A) * P := by noncomm_ring
        _ = Q * 1 * P := by rw [hRA]
        _ = Q * P := by noncomm_ring
        _ = 0 := hQP
    have t1 : (Q * R * P) * (P * A * P) = Q * R * P * A * P := by
      calc
        (Q * R * P) * (P * A * P) = Q * R * (P * P) * A * P := by noncomm_ring
        _ = Q * R * P * A * P := by rw [hPP]
    have t2 : (Q * R * Q) * (Q * A * P) = Q * R * Q * A * P := by
      calc
        (Q * R * Q) * (Q * A * P) = Q * R * (Q * Q) * A * P := by noncomm_ring
        _ = Q * R * Q * A * P := by rw [hQQ]
    calc
      (Q * R * P) * (P * A * P) + (Q * R * Q) * (Q * A * P)
          = Q * R * P * A * P + Q * R * Q * A * P := by rw [t1, t2]
      _ = Q * R * ((P + Q) * A * P) := by noncomm_ring
      _ = Q * R * A * P := by rw [hsum]; noncomm_ring
      _ = 0 := h0
  have hRQP : Q * R * P = - (Q * R * Q) * (Q * A * P) * D := by
    have h1 : (Q * R * P) * (P * A * P) = - ((Q * R * Q) * (Q * A * P)) := by
      rw [eq_neg_iff_add_eq_zero]
      exact heq2
    calc
      Q * R * P = (Q * R * P) * P := by noncomm_ring [hPP]
      _ = (Q * R * P) * ((P * A * P) * D) := by rw [hAPPD]
      _ = ((Q * R * P) * (P * A * P)) * D := by noncomm_ring
      _ = (- ((Q * R * Q) * (Q * A * P))) * D := by rw [h1]
      _ = - (Q * R * Q) * (Q * A * P) * D := by noncomm_ring
  have hRPP : P * R * P = D + D * (P * A * Q) * (Q * R * Q) * (Q * A * P) * D := by
    have hsub : (P * A * P) * (P * R * P)
        = P - (P * A * Q) * (Q * R * P) := by
      exact (eq_sub_iff_add_eq).mpr heq1
    have hmul : D * ((P * A * P) * (P * R * P))
        = D * (P - (P * A * Q) * (Q * R * P)) := by rw [hsub]
    rw [hRQP] at hmul
    have hleft : D * ((P * A * P) * (P * R * P)) = P * R * P := by
      calc
        D * ((P * A * P) * (P * R * P)) = (D * (P * A * P)) * (P * R * P) := by
          noncomm_ring
        _ = P * (P * R * P) := by rw [hDAPP]
        _ = P * R * P := by
          calc
            P * (P * R * P) = (P * P) * (R * P) := by noncomm_ring
            _ = P * (R * P) := by rw [hPP]
            _ = P * R * P := by noncomm_ring
    have hright : D * (P - (P * A * Q) * (- (Q * R * Q) * (Q * A * P) * D))
        = D + D * (P * A * Q) * (Q * R * Q) * (Q * A * P) * D := by
      have hneg : D * ((P * A * Q) * (- (Q * R * Q) * (Q * A * P) * D))
          = - (D * (P * A * Q) * (Q * R * Q) * (Q * A * P) * D) := by
        noncomm_ring
      have hms : D * (P - (P * A * Q) * (- (Q * R * Q) * (Q * A * P) * D))
          = D * P - D * ((P * A * Q) * (- (Q * R * Q) * (Q * A * P) * D)) := by
        change D.comp (P - (P * A * Q) * (- (Q * R * Q) * (Q * A * P) * D))
          = D.comp P - D.comp ((P * A * Q) * (- (Q * R * Q) * (Q * A * P) * D))
        rw [ContinuousLinearMap.comp_sub]
      calc
        D * (P - (P * A * Q) * (- (Q * R * Q) * (Q * A * P) * D))
            = D * P - D * ((P * A * Q) * (- (Q * R * Q) * (Q * A * P) * D)) := hms
        _ = D - (- (D * (P * A * Q) * (Q * R * Q) * (Q * A * P) * D)) := by
              rw [hDP, hneg]
        _ = D + D * (P * A * Q) * (Q * R * Q) * (Q * A * P) * D := by
              rw [sub_neg_eq_add]
    rw [hleft, hright] at hmul
    exact hmul
  have hVQop : V.adjoint.comp Q = 0 := by
    ext y
    simp only [hQ, sirkComplement, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply]
    have hVP : V.adjoint ((sirkReconstruction V) y) = V.adjoint y := by
      have := congrArg (fun f : E →L[ℂ] F => f y) hVadjP
      simpa [hP, ContinuousLinearMap.comp_apply] using this
    rw [map_sub, hVP, sub_self]
    simp
  have hcore : V.adjoint.comp (R.comp V) = V.adjoint.comp ((P * R * P).comp V) := by
    ext z
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.mul_apply]
    have hsplit : ∀ y : E, P y + Q y = y := fun y => by
      simpa [ContinuousLinearMap.add_apply] using
        congrArg (fun f : E →L[ℂ] E => f y) hsum
    have hPVz : P (V z) = V z := by
      simpa [ContinuousLinearMap.comp_apply] using
        congrArg (fun f : F →L[ℂ] E => f z) hPV
    have hRdecomp : R (V z) = P (R (P (V z))) + Q (R (P (V z))) := by
      have hRarg : R (P (V z)) = R (V z) := by rw [hPVz]
      calc
        R (V z) = R (P (V z)) := hRarg.symm
        _ = P (R (P (V z))) + Q (R (P (V z))) := (hsplit (R (P (V z)))).symm
    have hVQ : V.adjoint (Q (R (P (V z)))) = 0 := by
      simpa [ContinuousLinearMap.comp_apply] using
        congrArg (fun f : E →L[ℂ] F => f (R (P (V z)))) hVQop
    have hVP : V.adjoint (P (R (P (V z)))) = V.adjoint (R (P (V z))) := by
      simpa [ContinuousLinearMap.comp_apply] using
        congrArg (fun f : E →L[ℂ] F => f (R (P (V z)))) hVadjP
    rw [hRdecomp, map_add, hVQ, add_zero, hVP]
  calc
    V.adjoint.comp (R.comp V) = V.adjoint.comp ((P * R * P).comp V) := hcore
    _ = V.adjoint.comp ((D + D * (P * A * Q) * (Q * R * Q) * (Q * A * P) * D).comp V) := by
      rw [hRPP]
    _ = B + schurTailTerm V A R B := by
      ext z
      simp only [hD, hP, hQ, sirkComplement, sirkReconstruction, schurTailTerm,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.add_apply,
        ContinuousLinearMap.mul_apply]
      simp [hVadjVa]

/-- The tail correction is bounded by the product of the two off-block norms and
the discarded-block resolvent norm, with the finite-compression inverse `B` at
both ends. -/
theorem schurTailTerm_norm_le (V : F →L[ℂ] E) (A R : E →L[ℂ] E)
    (B : F →L[ℂ] F) :
    ‖schurTailTerm V A R B‖ ≤
      ‖B‖ * (‖V.adjoint.comp (A.comp (sirkComplement V))‖ *
        (‖(sirkComplement V).comp (R.comp (sirkComplement V))‖ *
          ‖(sirkComplement V).comp (A.comp V)‖)) * ‖B‖ := by
  set Q : E →L[ℂ] E := sirkComplement V with hQ
  set X : E →L[ℂ] F := V.adjoint.comp (A.comp Q)
  set Y : E →L[ℂ] E := Q.comp (R.comp Q)
  set Z : F →L[ℂ] E := Q.comp (A.comp V)
  calc
    ‖schurTailTerm V A R B‖
        = ‖(B.comp (X.comp (Y.comp Z))).comp B‖ := by
          simp only [schurTailTerm, hQ, X, Y, Z]
    _ ≤ ‖B.comp (X.comp (Y.comp Z))‖ * ‖B‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ (‖B‖ * ‖X.comp (Y.comp Z)‖) * ‖B‖ :=
        mul_le_mul_of_nonneg_right (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg B)
    _ ≤ (‖B‖ * (‖X‖ * ‖Y.comp Z‖)) * ‖B‖ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg B))
          (norm_nonneg B)
    _ ≤ (‖B‖ * (‖X‖ * (‖Y‖ * ‖Z‖))) * ‖B‖ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg X))
            (norm_nonneg B)) (norm_nonneg B)
    _ = ‖B‖ * (‖V.adjoint.comp (A.comp (sirkComplement V))‖ *
        (‖(sirkComplement V).comp (R.comp (sirkComplement V))‖ *
          ‖(sirkComplement V).comp (A.comp V)‖)) * ‖B‖ := by
        rfl

/-- The explicit compressed-resolvent error estimate in terms of the discarded-block
tail norm and the retained-to-discarded coupling. -/
theorem compressed_resolvent_error_le_tail (V : F →L[ℂ] E) (A R : E →L[ℂ] E)
    (B : F →L[ℂ] F)
    (hVV : V.adjoint.comp V = ContinuousLinearMap.id ℂ F)
    (hAR : A * R = 1) (hRA : R * A = 1)
    (hBC : B * (V.adjoint.comp (A.comp V)) = 1)
    (hCB : (V.adjoint.comp (A.comp V)) * B = 1) :
    ‖V.adjoint.comp (R.comp V) - B‖ ≤
      ‖B‖ * (‖V.adjoint.comp (A.comp (sirkComplement V))‖ *
        (‖(sirkComplement V).comp (R.comp (sirkComplement V))‖ *
          ‖(sirkComplement V).comp (A.comp V)‖)) * ‖B‖ := by
  have hid := compressed_resolvent_schur_correction V A R B hVV hAR hRA hBC hCB
  have hsub : V.adjoint.comp (R.comp V) - B = schurTailTerm V A R B := by
    rw [hid, add_sub_cancel_left]
  rw [hsub]
  exact schurTailTerm_norm_le V A R B

/-- Combining the four-block decomposition with the Schur identity bounds the whole-space
compressed-resolvent error by the Schur tail correction plus the two off-block leakage
terms and the discarded-block norm. -/
theorem full_resolvent_error_le_schur_tail (V : F →L[ℂ] E) (A R : E →L[ℂ] E)
    (B : F →L[ℂ] F)
    (hViso : ∀ x : F, ‖V x‖ = ‖x‖)
    (hVadj : ∀ v : E, ‖V.adjoint v‖ ≤ ‖v‖)
    (hVV : V.adjoint.comp V = ContinuousLinearMap.id ℂ F)
    (hAR : A * R = 1) (hRA : R * A = 1)
    (hBC : B * (V.adjoint.comp (A.comp V)) = 1)
    (hCB : (V.adjoint.comp (A.comp V)) * B = 1) :
    ‖R - V.comp (B.comp V.adjoint)‖ ≤
      ‖B‖ * (‖V.adjoint.comp (A.comp (sirkComplement V))‖ *
        (‖(sirkComplement V).comp (R.comp (sirkComplement V))‖ *
          ‖(sirkComplement V).comp (A.comp V)‖)) * ‖B‖ +
        ‖(sirkReconstruction V).comp (R.comp (sirkComplement V))‖ +
        ‖(sirkComplement V).comp (R.comp (sirkReconstruction V))‖ +
        ‖(sirkComplement V).comp (R.comp (sirkComplement V))‖ := by
  set P : E →L[ℂ] E := sirkReconstruction V with hP
  set Q : E →L[ℂ] E := sirkComplement V with hQ
  have hsum : P + Q = 1 := by
    ext y
    simp [hP, hQ, sirkReconstruction, sirkComplement]
  have hVn : ‖V‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound V zero_le_one fun x => by
    rw [hViso x, one_mul]
  have hVadjn : ‖V.adjoint‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
      rw [one_mul]; exact hVadj v
  have hcorr := compressed_resolvent_error_le_tail V A R B hVV hAR hRA hBC hCB
  have hPRP_eq : P.comp (R.comp P) - V.comp (B.comp V.adjoint) =
      V.comp ((V.adjoint.comp (R.comp V) - B).comp V.adjoint) := by
    ext x
    simp only [hP, sirkReconstruction, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.sub_apply, map_sub]
  have hPRP : ‖P.comp (R.comp P) - V.comp (B.comp V.adjoint)‖ ≤
      ‖B‖ * (‖V.adjoint.comp (A.comp Q)‖ *
        (‖Q.comp (R.comp Q)‖ * ‖Q.comp (A.comp V)‖)) * ‖B‖ := by
    have h1 : ‖P.comp (R.comp P) - V.comp (B.comp V.adjoint)‖ ≤
        ‖V.adjoint.comp (R.comp V) - B‖ := by
      rw [hPRP_eq]
      calc
        ‖V.comp ((V.adjoint.comp (R.comp V) - B).comp V.adjoint)‖
            ≤ ‖V‖ * ‖(V.adjoint.comp (R.comp V) - B).comp V.adjoint‖ :=
              ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ 1 * (‖V.adjoint.comp (R.comp V) - B‖ * ‖V.adjoint‖) := by
              gcongr
              exact ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ 1 * (‖V.adjoint.comp (R.comp V) - B‖ * 1) := by
              gcongr
        _ = ‖V.adjoint.comp (R.comp V) - B‖ := by ring
    exact le_trans h1 (by simpa [hP, hQ] using hcorr)
  have hfull := full_resolvent_error R P Q (V.comp (B.comp V.adjoint)) 0 hsum
  have hfull' : ‖R - V.comp (B.comp V.adjoint)‖ ≤
      ‖P.comp (R.comp P) - V.comp (B.comp V.adjoint)‖ +
        ‖P.comp (R.comp Q)‖ + ‖Q.comp (R.comp P)‖ + ‖Q.comp (R.comp Q)‖ := by
    simpa using hfull
  refine le_trans hfull' ?_
  have hPRQ : ‖P.comp (R.comp Q)‖ =
      ‖(sirkReconstruction V).comp (R.comp (sirkComplement V))‖ := by rw [hP, hQ]
  have hQRP : ‖Q.comp (R.comp P)‖ =
      ‖(sirkComplement V).comp (R.comp (sirkReconstruction V))‖ := by rw [hQ, hP]
  have hQRQ : ‖Q.comp (R.comp Q)‖ =
      ‖(sirkComplement V).comp (R.comp (sirkComplement V))‖ := by rw [hQ]
  rw [hPRQ, hQRP, hQRQ]
  linarith

/-- If the Schur complement `S` of the compressed shift has coercivity gap `μ` on the
discarded space, the whole-space block bound can be written with `μ⁻¹` in place of
`‖Q R Q‖`.  The open analytic input is exactly the coercivity of `S` for the concrete
Yang–Mills fibre. -/
theorem full_resolvent_error_le_schur_gap (V : F →L[ℂ] E) (A R : E →L[ℂ] E)
    (B : F →L[ℂ] F) (S : E →L[ℂ] E) (μ : ℝ)
    (hViso : ∀ x : F, ‖V x‖ = ‖x‖)
    (hVadj : ∀ v : E, ‖V.adjoint v‖ ≤ ‖v‖)
    (hVV : V.adjoint.comp V = ContinuousLinearMap.id ℂ F)
    (hAR : A * R = 1) (hRA : R * A = 1)
    (hBC : B * (V.adjoint.comp (A.comp V)) = 1)
    (hCB : (V.adjoint.comp (A.comp V)) * B = 1)
    (hQidem : (sirkComplement V).comp (sirkComplement V) = sirkComplement V)
    (hQadj : (sirkComplement V).adjoint = sirkComplement V)
    (hS : S.comp ((sirkComplement V).comp (R.comp (sirkComplement V))) =
      sirkComplement V)
    (hcoer : ∀ v : E, μ * ‖sirkComplement V v‖ ^ 2 ≤
      (inner ℂ (sirkComplement V v) (S (sirkComplement V v))).re)
    (hμ : 0 < μ) :
    ‖R - V.comp (B.comp V.adjoint)‖ ≤
      ‖B‖ * (‖V.adjoint.comp (A.comp (sirkComplement V))‖ *
        (μ⁻¹ * ‖(sirkComplement V).comp (A.comp V)‖)) * ‖B‖ +
        ‖(sirkReconstruction V).comp (R.comp (sirkComplement V))‖ +
        ‖(sirkComplement V).comp (R.comp (sirkReconstruction V))‖ + μ⁻¹ := by
  set Q : E →L[ℂ] E := sirkComplement V with hQ
  have htail : ‖Q.comp (R.comp Q)‖ ≤ μ⁻¹ :=
    resolvent_tail_le_of_schur Q R S μ hQidem hQadj hS hcoer hμ
  have hbase := full_resolvent_error_le_schur_tail V A R B hViso hVadj hVV
    hAR hRA hBC hCB
  have hbound : ‖B‖ * (‖V.adjoint.comp (A.comp (sirkComplement V))‖ *
      (‖(sirkComplement V).comp (R.comp (sirkComplement V))‖ *
        ‖(sirkComplement V).comp (A.comp V)‖)) * ‖B‖ ≤
      ‖B‖ * (‖V.adjoint.comp (A.comp (sirkComplement V))‖ *
        (μ⁻¹ * ‖(sirkComplement V).comp (A.comp V)‖)) * ‖B‖ := by
    gcongr
  have htail' : ‖(sirkComplement V).comp (R.comp (sirkComplement V))‖ ≤ μ⁻¹ :=
    by simpa [hQ] using htail
  refine le_trans hbase ?_
  linarith

/-- The SIRK-form Schur-transfer allocation.  It is the compressed-inverse
correction of `sirk_error_le_budget`, with the discarded-block norm replaced by
the coercivity gap `μ⁻¹` from the Schur-complement input. -/
noncomputable def sirkSchurTransferBudget (V : F →L[ℂ] E) (A : E →L[ℂ] E)
    (B : F →L[ℂ] F) (μ : ℝ) : ℝ :=
  ‖B‖ * (‖V.adjoint.comp (A.comp (sirkComplement V))‖ *
    (μ⁻¹ * ‖(sirkComplement V).comp (A.comp V)‖)) * ‖B‖

/-- **SIRK-form Schur-gap adapter.**  For self-adjoint `R`, the two off-block
leakage norms agree by `sirk_offblock_norm_eq`, so the whole-space bound
`full_resolvent_error_le_schur_gap` is a `sirkApprox` error estimate with a
single leakage factor `2` plus the Schur-transfer and gap-tail terms. -/
theorem sirk_error_le_schur_gap (V : F →L[ℂ] E) (A R : E →L[ℂ] E)
    (B : F →L[ℂ] F) (S : E →L[ℂ] E) (μ : ℝ)
    (hViso : ∀ x : F, ‖V x‖ = ‖x‖)
    (hVadj : ∀ v : E, ‖V.adjoint v‖ ≤ ‖v‖)
    (hVV : V.adjoint.comp V = ContinuousLinearMap.id ℂ F)
    (hR : IsSelfAdjoint R)
    (hAR : A * R = 1) (hRA : R * A = 1)
    (hBC : B * (V.adjoint.comp (A.comp V)) = 1)
    (hCB : (V.adjoint.comp (A.comp V)) * B = 1)
    (hQidem : (sirkComplement V).comp (sirkComplement V) = sirkComplement V)
    (hQadj : (sirkComplement V).adjoint = sirkComplement V)
    (hS : S.comp ((sirkComplement V).comp (R.comp (sirkComplement V))) =
      sirkComplement V)
    (hcoer : ∀ v : E, μ * ‖sirkComplement V v‖ ^ 2 ≤
      (inner ℂ (sirkComplement V v) (S (sirkComplement V v))).re)
    (hμ : 0 < μ) :
    ‖R - sirkApprox V B‖ ≤
      sirkSchurTransferBudget V A B μ +
        2 * ‖(sirkComplement V).comp (R.comp (sirkReconstruction V))‖ + μ⁻¹ := by
  have hbase := full_resolvent_error_le_schur_gap V A R B S μ hViso hVadj hVV
    hAR hRA hBC hCB hQidem hQadj hS hcoer hμ
  have hoff := sirk_offblock_norm_eq V hR
  rw [sirkSchurTransferBudget]
  change ‖R - V.comp (B.comp V.adjoint)‖ ≤ _
  linarith

/-- **Schur coupling form for the `YA8(b)` leakage.**  If `A` is inverted by the
self-adjoint `R` and `Q = 1 - V V*`, the off-block leakage is bounded by the tail,
the boundary-band coupling `‖Q A P‖`, and the finite inverse `B` via
`sirk_leakage_le_of_tail_coupling`.  Substituting the Schur gap `μ` for the tail
gives the whole-space error with no residual leakage hypothesis. -/
theorem full_resolvent_error_le_schur_coupling (V : F →L[ℂ] E) (A R : E →L[ℂ] E)
    (B : F →L[ℂ] F) (S : E →L[ℂ] E) (μ : ℝ)
    (hViso : ∀ x : F, ‖V x‖ = ‖x‖)
    (hVadj : ∀ v : E, ‖V.adjoint v‖ ≤ ‖v‖)
    (hVV : V.adjoint.comp V = ContinuousLinearMap.id ℂ F)
    (hR : IsSelfAdjoint R)
    (hAR : A * R = 1) (hRA : R * A = 1)
    (hBC : B * (V.adjoint.comp (A.comp V)) = 1)
    (hCB : (V.adjoint.comp (A.comp V)) * B = 1)
    (hQidem : (sirkComplement V).comp (sirkComplement V) = sirkComplement V)
    (hQadj : (sirkComplement V).adjoint = sirkComplement V)
    (hS : S.comp ((sirkComplement V).comp (R.comp (sirkComplement V))) =
      sirkComplement V)
    (hcoer : ∀ v : E, μ * ‖sirkComplement V v‖ ^ 2 ≤
      (inner ℂ (sirkComplement V v) (S (sirkComplement V v))).re)
    (hμ : 0 < μ) :
    ‖R - V.comp (B.comp V.adjoint)‖ ≤
      sirkSchurTransferBudget V A B μ +
        2 * (μ⁻¹ * (‖(sirkComplement V).comp (A.comp V)‖ * ‖B‖)) + μ⁻¹ := by
  set Q : E →L[ℂ] E := sirkComplement V with hQ
  set P : E →L[ℂ] E := sirkReconstruction V with hP
  have hbase := full_resolvent_error_le_schur_gap V A R B S μ hViso hVadj hVV
    hAR hRA hBC hCB hQidem hQadj hS hcoer hμ
  have htail : ‖Q.comp (R.comp Q)‖ ≤ μ⁻¹ :=
    resolvent_tail_le_of_schur Q R S μ hQidem hQadj hS hcoer hμ
  have hleak := sirk_leakage_le_of_tail_coupling V A R B hVV hViso hVadj
    (by simpa using hRA) (by simpa using hCB)
  have hoff : ‖P.comp (R.comp Q)‖ = ‖Q.comp (R.comp P)‖ :=
    sirk_offblock_norm_eq V hR
  have hQAP : ‖Q.comp (A.comp P)‖ ≤ ‖Q.comp (A.comp V)‖ := by
    have heq : Q.comp (A.comp P) = (Q.comp (A.comp V)).comp V.adjoint := by
      ext x
      simp [hP, hQ, sirkReconstruction, ContinuousLinearMap.comp_apply]
    rw [heq]
    calc ‖(Q.comp (A.comp V)).comp V.adjoint‖
        ≤ ‖Q.comp (A.comp V)‖ * ‖V.adjoint‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖Q.comp (A.comp V)‖ * 1 := by
          gcongr
          exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
            rw [one_mul]; exact hVadj v
      _ = ‖Q.comp (A.comp V)‖ := by ring
  have hleak' : ‖Q.comp (R.comp P)‖ ≤
      μ⁻¹ * (‖Q.comp (A.comp V)‖ * ‖B‖) := by
    have hleakP : ‖Q.comp (R.comp P)‖ ≤
        ‖Q.comp (R.comp Q)‖ * (‖Q.comp (A.comp P)‖ * ‖B‖) := by
      simpa [hP, hQ] using hleak
    refine le_trans hleakP ?_
    have ha : ‖Q.comp (A.comp P)‖ * ‖B‖ ≤
        ‖Q.comp (A.comp V)‖ * ‖B‖ :=
      mul_le_mul_of_nonneg_right hQAP (norm_nonneg B)
    have hb : ‖Q.comp (R.comp Q)‖ * (‖Q.comp (A.comp P)‖ * ‖B‖) ≤
        μ⁻¹ * (‖Q.comp (A.comp P)‖ * ‖B‖) :=
      mul_le_mul_of_nonneg_right htail (mul_nonneg (norm_nonneg _) (norm_nonneg B))
    exact le_trans hb (mul_le_mul_of_nonneg_left ha (inv_nonneg.mpr hμ.le))
  rw [sirkSchurTransferBudget]
  have hbase' : ‖R - V.comp (B.comp V.adjoint)‖ ≤
      sirkSchurTransferBudget V A B μ +
        ‖P.comp (R.comp Q)‖ + ‖Q.comp (R.comp P)‖ + μ⁻¹ :=
    by simpa [hP, hQ] using hbase
  linarith

/-- **Compressed-resolvent corollary of the Schur coupling bound.**  Sandwiching
the whole-space `sirkApprox` error between the isometric inclusion `V` and its
contractive adjoint `V*` gives the same budget for the finite-window resolvent
`V* R V - B`. -/
theorem compressed_resolvent_error_le_schur_coupling (V : F →L[ℂ] E)
    (A R : E →L[ℂ] E) (B : F →L[ℂ] F) (S : E →L[ℂ] E) (μ : ℝ)
    (hViso : ∀ x : F, ‖V x‖ = ‖x‖)
    (hVadj : ∀ v : E, ‖V.adjoint v‖ ≤ ‖v‖)
    (hVV : V.adjoint.comp V = ContinuousLinearMap.id ℂ F)
    (hR : IsSelfAdjoint R)
    (hAR : A * R = 1) (hRA : R * A = 1)
    (hBC : B * (V.adjoint.comp (A.comp V)) = 1)
    (hCB : (V.adjoint.comp (A.comp V)) * B = 1)
    (hQidem : (sirkComplement V).comp (sirkComplement V) = sirkComplement V)
    (hQadj : (sirkComplement V).adjoint = sirkComplement V)
    (hS : S.comp ((sirkComplement V).comp (R.comp (sirkComplement V))) =
      sirkComplement V)
    (hcoer : ∀ v : E, μ * ‖sirkComplement V v‖ ^ 2 ≤
      (inner ℂ (sirkComplement V v) (S (sirkComplement V v))).re)
    (hμ : 0 < μ) :
    ‖V.adjoint.comp (R.comp V) - B‖ ≤
      sirkSchurTransferBudget V A B μ +
        2 * (μ⁻¹ * (‖(sirkComplement V).comp (A.comp V)‖ * ‖B‖)) + μ⁻¹ := by
  set D : E →L[ℂ] E := R - V.comp (B.comp V.adjoint) with hD
  have hwhole := full_resolvent_error_le_schur_coupling V A R B S μ hViso hVadj
    hVV hR hAR hRA hBC hCB hQidem hQadj hS hcoer hμ
  have hVadjV : ∀ y : F, V.adjoint (V y) = y := fun y => by
    have h := congrArg (fun f : F →L[ℂ] F => f y) hVV
    simpa [ContinuousLinearMap.comp_apply] using h
  have hfactor : V.adjoint.comp (R.comp V) - B =
      V.adjoint.comp (D.comp V) := by
    ext x
    simp only [hD, ContinuousLinearMap.comp_apply, ContinuousLinearMap.sub_apply,
      map_sub]
    rw [hVadjV x, hVadjV (B x)]
  have hVn : ‖V‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound V zero_le_one fun x => by
    rw [hViso x, one_mul]
  have hVadjn : ‖V.adjoint‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
      rw [one_mul]; exact hVadj v
  have hcomp : ‖V.adjoint.comp (D.comp V)‖ ≤ ‖D‖ := by
    calc ‖V.adjoint.comp (D.comp V)‖
        ≤ ‖V.adjoint‖ * ‖D.comp V‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖V.adjoint‖ * (‖D‖ * ‖V‖) :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _)
            (norm_nonneg _)
      _ ≤ 1 * (‖D‖ * 1) := by gcongr
      _ = ‖D‖ := by ring
  rw [hfactor]
  exact le_trans hcomp hwhole

/-- If the operator leaves the retained range invariant (`Q A V = 0`), the
Schur-correction term vanishes and the compressed resolvent equals the finite
compressed inverse `B`. -/
theorem compressed_resolvent_eq_of_invariant (V : F →L[ℂ] E) (A R : E →L[ℂ] E)
    (B : F →L[ℂ] F)
    (hVV : V.adjoint.comp V = ContinuousLinearMap.id ℂ F)
    (hAR : A * R = 1) (hRA : R * A = 1)
    (hBC : B * (V.adjoint.comp (A.comp V)) = 1)
    (hCB : (V.adjoint.comp (A.comp V)) * B = 1)
    (hQAV : (sirkComplement V).comp (A.comp V) = 0) :
    V.adjoint.comp (R.comp V) = B := by
  rw [compressed_resolvent_schur_correction V A R B hVV hAR hRA hBC hCB]
  simp [schurTailTerm, hQAV]

end SchurCorrection

section SchurMutation

open BookProof.SirkCrtPrecision

/-- The `2 × 2` matrix `A` of the `YA8(c)` Schur-correction mutation control. -/
def schurMutationA : Matrix (Fin 2) (Fin 2) ℚ := !![1, 1; 1, 2]

/-- The exact inverse `R = A⁻¹` of `schurMutationA`. -/
def schurMutationR : Matrix (Fin 2) (Fin 2) ℚ := !![2, -1; -1, 1]

/-- The isometric inclusion of the retained `1`-dimensional window. -/
def schurMutationV : Matrix (Fin 2) (Fin 1) ℚ := !![1; 0]

/-- The finite compressed inverse `B = (V* A V)⁻¹`. -/
def schurMutationB : Matrix (Fin 1) (Fin 1) ℚ := !![1]

abbrev MutationEuclid (n : ℕ) := EuclideanSpace ℂ (Fin n)

private theorem ratMatToCLM_one {n : ℕ} :
    ratMatToCLM (1 : Matrix (Fin n) (Fin n) ℚ) =
      ContinuousLinearMap.id ℂ (MutationEuclid n) := by
  ext x i
  simp [ratMatToCLM, matToCLM]

private theorem ratMatToCLM_comp {n m k : ℕ}
    (A : Matrix (Fin n) (Fin m) ℚ) (B : Matrix (Fin m) (Fin k) ℚ) :
    (ratMatToCLM A).comp (ratMatToCLM B) = ratMatToCLM (A * B) := by
  ext x i
  simp [ratMatToCLM, matToCLM, Matrix.mulVec_mulVec]

private theorem schurMutationV_iso :
    (ratMatToCLM (Matrix.transpose schurMutationV)).comp
        (ratMatToCLM schurMutationV) =
      ContinuousLinearMap.id ℂ (MutationEuclid 1) := by
  rw [ratMatToCLM_comp]
  have hmat : Matrix.transpose schurMutationV * schurMutationV =
      (1 : Matrix (Fin 1) (Fin 1) ℚ) := by
    ext i j
    fin_cases i
    all_goals fin_cases j
    all_goals norm_num [schurMutationV, Matrix.mul_apply, Matrix.transpose_apply,
      Fin.sum_univ_two]
  rw [hmat, ratMatToCLM_one]

private theorem schurMutationAR :
    (ratMatToCLM schurMutationA).comp (ratMatToCLM schurMutationR) =
      ContinuousLinearMap.id ℂ (MutationEuclid 2) := by
  rw [ratMatToCLM_comp]
  have hmat : schurMutationA * schurMutationR =
      (1 : Matrix (Fin 2) (Fin 2) ℚ) := by
    ext i j
    fin_cases i
    all_goals fin_cases j
    all_goals norm_num [schurMutationA, schurMutationR, Matrix.mul_apply,
      Fin.sum_univ_two]
  rw [hmat, ratMatToCLM_one]

private theorem schurMutationRA :
    (ratMatToCLM schurMutationR).comp (ratMatToCLM schurMutationA) =
      ContinuousLinearMap.id ℂ (MutationEuclid 2) := by
  rw [ratMatToCLM_comp]
  have hmat : schurMutationR * schurMutationA =
      (1 : Matrix (Fin 2) (Fin 2) ℚ) := by
    ext i j
    fin_cases i
    all_goals fin_cases j
    all_goals norm_num [schurMutationA, schurMutationR, Matrix.mul_apply,
      Fin.sum_univ_two]
  rw [hmat, ratMatToCLM_one]

private theorem schurMutationB_left :
    (ratMatToCLM schurMutationB).comp
        ((ratMatToCLM (Matrix.transpose schurMutationV)).comp
          ((ratMatToCLM schurMutationA).comp (ratMatToCLM schurMutationV))) =
      ContinuousLinearMap.id ℂ (MutationEuclid 1) := by
  rw [ratMatToCLM_comp, ratMatToCLM_comp, ratMatToCLM_comp]
  have hmat : schurMutationB *
      (Matrix.transpose schurMutationV * (schurMutationA * schurMutationV)) =
      (1 : Matrix (Fin 1) (Fin 1) ℚ) := by
    ext i j
    fin_cases i
    all_goals fin_cases j
    all_goals norm_num [schurMutationA, schurMutationB, schurMutationV, Matrix.mul_apply,
      Matrix.transpose_apply, Fin.sum_univ_two]
  rw [hmat, ratMatToCLM_one]

private theorem schurMutationB_right :
    ((ratMatToCLM (Matrix.transpose schurMutationV)).comp
          ((ratMatToCLM schurMutationA).comp (ratMatToCLM schurMutationV))).comp
        (ratMatToCLM schurMutationB) =
      ContinuousLinearMap.id ℂ (MutationEuclid 1) := by
  rw [ratMatToCLM_comp, ratMatToCLM_comp, ratMatToCLM_comp]
  have hmat : (Matrix.transpose schurMutationV *
      (schurMutationA * schurMutationV)) * schurMutationB =
      (1 : Matrix (Fin 1) (Fin 1) ℚ) := by
    ext i j
    fin_cases i
    all_goals fin_cases j
    all_goals norm_num [schurMutationA, schurMutationB, schurMutationV, Matrix.mul_apply,
      Matrix.transpose_apply, Fin.sum_univ_two]
  rw [hmat, ratMatToCLM_one]

private theorem schurMutationVRV :
    (ratMatToCLM schurMutationV).adjoint.comp
        ((ratMatToCLM schurMutationR).comp (ratMatToCLM schurMutationV)) =
      ratMatToCLM !![2] := by
  rw [ratMatToCLM_adjoint, ratMatToCLM_comp, ratMatToCLM_comp]
  have hmat : Matrix.transpose schurMutationV *
      (schurMutationR * schurMutationV) = !![2] := by
    ext i j
    fin_cases i
    all_goals fin_cases j
    all_goals norm_num [schurMutationV, schurMutationR, Matrix.mul_apply,
      Matrix.transpose_apply, Fin.sum_univ_two]
  rw [hmat]

/-- **Mutation control for `YA8(c)`: dropping the Schur tail correction fails.**  On the
`2`-dimensional example with off-block coupling `V* A Q ≠ 0`, the compressed resolvent is
`2`, while the finite compressed inverse `B` is `1`; hence `V* R V ≠ B`. -/
theorem schurMutation_compressed_resolvent_ne :
    (ratMatToCLM schurMutationV).adjoint.comp
        ((ratMatToCLM schurMutationR).comp (ratMatToCLM schurMutationV)) ≠
      ratMatToCLM schurMutationB := by
  rw [schurMutationVRV]
  intro h
  have h00 := congrArg
    (fun f : MutationEuclid 1 →L[ℂ] MutationEuclid 1 =>
      (f (EuclideanSpace.single 0 (1 : ℂ))).ofLp 0) h
  simp [ratMatToCLM, matToCLM, schurMutationB, Matrix.mulVec, dotProduct] at h00

/-- The `YA8(c)` Schur tail term is nonzero on the mutation example, so the finite-window
inverse alone does not reproduce the compressed resolvent when `V* A Q ≠ 0`. -/
theorem schurMutation_tailTerm_ne_zero :
    schurTailTerm (ratMatToCLM schurMutationV) (ratMatToCLM schurMutationA)
      (ratMatToCLM schurMutationR) (ratMatToCLM schurMutationB) ≠ 0 := by
  intro hzero
  have hcorr := compressed_resolvent_schur_correction
    (ratMatToCLM schurMutationV) (ratMatToCLM schurMutationA)
    (ratMatToCLM schurMutationR) (ratMatToCLM schurMutationB)
    (by simpa [ratMatToCLM_adjoint] using schurMutationV_iso)
    (by simpa [ContinuousLinearMap.mul_def] using schurMutationAR)
    (by simpa [ContinuousLinearMap.mul_def] using schurMutationRA)
    (by
      rw [ratMatToCLM_adjoint]
      simpa [ContinuousLinearMap.mul_def] using schurMutationB_left)
    (by
      rw [ratMatToCLM_adjoint]
      simpa [ContinuousLinearMap.mul_def] using schurMutationB_right)
  rw [hzero, add_zero] at hcorr
  exact schurMutation_compressed_resolvent_ne hcorr

end SchurMutation

section FullMutation

open BookProof.SirkCrtPrecision
open BookProof.ChapterSirkEndToEnd

private theorem schurMutationV_adjoint_clm :
    (ratMatToCLM schurMutationV).adjoint =
      ratMatToCLM (Matrix.transpose schurMutationV) := by
  rw [ratMatToCLM_adjoint]

private theorem sirkReconstruction_schurMutationV :
    sirkReconstruction (ratMatToCLM schurMutationV) =
      ratMatToCLM (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℚ) := by
  unfold sirkReconstruction
  rw [schurMutationV_adjoint_clm, ratMatToCLM_comp]
  have hmat : schurMutationV * Matrix.transpose schurMutationV =
      !![1, 0; 0, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [schurMutationV, Matrix.mul_apply, Matrix.transpose_apply,
        Fin.sum_univ_two]
  rw [hmat]

private theorem sirkComplement_schurMutationV :
    sirkComplement (ratMatToCLM schurMutationV) =
      ratMatToCLM (!![0, 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℚ) := by
  ext x i
  rw [sirkComplement, sirkReconstruction_schurMutationV]
  simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply]
  fin_cases i <;>
    simp [ratMatToCLM, matToCLM, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private theorem schurMutationB_clm_id :
    ratMatToCLM schurMutationB = ContinuousLinearMap.id ℂ (MutationEuclid 1) := by
  have hB : schurMutationB = (1 : Matrix (Fin 1) (Fin 1) ℚ) := by
    ext i j
    fin_cases i; fin_cases j
    norm_num [schurMutationB]
  rw [hB, ratMatToCLM_one]

private theorem norm_schurMutationB : ‖ratMatToCLM schurMutationB‖ = 1 := by
  rw [schurMutationB_clm_id, ContinuousLinearMap.norm_id]

private theorem norm_single_one1 :
    ‖EuclideanSpace.single (0 : Fin 1) (1 : ℂ)‖ = 1 := by
  have hsq : ‖EuclideanSpace.single (0 : Fin 1) (1 : ℂ)‖ ^ 2 = (1 : ℝ) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq

private theorem norm_single_one2 (i : Fin 2) :
    ‖EuclideanSpace.single i (1 : ℂ)‖ = 1 := by
  have hsq : ‖EuclideanSpace.single i (1 : ℂ)‖ ^ 2 = (1 : ℝ) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_two]
    fin_cases i <;> simp
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq

private theorem norm_entry01 (a : ℚ) :
    ‖ratMatToCLM (!![0, a; 0, 0] : Matrix (Fin 2) (Fin 2) ℚ)‖ = |(a : ℝ)| := by
  have hout : ∀ x : MutationEuclid 2,
      ‖ratMatToCLM (!![0, a; 0, 0] : Matrix (Fin 2) (Fin 2) ℚ) x‖ ^ 2 =
        (a : ℝ) ^ 2 * ‖x.ofLp 1‖ ^ 2 := by
    intro x
    rw [EuclideanSpace.norm_sq_eq]
    simp [ratMatToCLM, matToCLM, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rw [mul_pow, sq_abs]
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg _) fun x => ?_
    have hx : ‖x.ofLp 1‖ ≤ ‖x‖ := by
      have hsq : ‖x.ofLp 1‖ ^ 2 ≤ ‖x‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp [Fin.sum_univ_two]
      exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
    have hsq : ‖ratMatToCLM (!![0, a; 0, 0] : Matrix (Fin 2) (Fin 2) ℚ) x‖ ^ 2 ≤
        ((|(a : ℝ)|) * ‖x‖) ^ 2 := by
      rw [hout x]
      have ha : (a : ℝ) ^ 2 = |(a : ℝ)| ^ 2 := by rw [sq_abs]
      rw [ha, mul_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hx 2) (sq_nonneg _)
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq
  · have hlow := ContinuousLinearMap.le_opNorm
      (ratMatToCLM (!![0, a; 0, 0] : Matrix (Fin 2) (Fin 2) ℚ))
      (EuclideanSpace.single (1 : Fin 2) (1 : ℂ))
    have hy := norm_single_one2 (1 : Fin 2)
    have hout1 : ‖ratMatToCLM (!![0, a; 0, 0] : Matrix (Fin 2) (Fin 2) ℚ)
        (EuclideanSpace.single (1 : Fin 2) (1 : ℂ))‖ = |(a : ℝ)| := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)]
      rw [hout]
      simp
    rw [hy, hout1] at hlow
    simpa using hlow

private theorem norm_entry10 (a : ℚ) :
    ‖ratMatToCLM (!![0, 0; a, 0] : Matrix (Fin 2) (Fin 2) ℚ)‖ = |(a : ℝ)| := by
  have hout : ∀ x : MutationEuclid 2,
      ‖ratMatToCLM (!![0, 0; a, 0] : Matrix (Fin 2) (Fin 2) ℚ) x‖ ^ 2 =
        (a : ℝ) ^ 2 * ‖x.ofLp 0‖ ^ 2 := by
    intro x
    rw [EuclideanSpace.norm_sq_eq]
    simp [ratMatToCLM, matToCLM, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rw [mul_pow, sq_abs]
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg _) fun x => ?_
    have hx : ‖x.ofLp 0‖ ≤ ‖x‖ := by
      have hsq : ‖x.ofLp 0‖ ^ 2 ≤ ‖x‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp [Fin.sum_univ_two]
      exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
    have hsq : ‖ratMatToCLM (!![0, 0; a, 0] : Matrix (Fin 2) (Fin 2) ℚ) x‖ ^ 2 ≤
        ((|(a : ℝ)|) * ‖x‖) ^ 2 := by
      rw [hout x]
      have ha : (a : ℝ) ^ 2 = |(a : ℝ)| ^ 2 := by rw [sq_abs]
      rw [ha, mul_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hx 2) (sq_nonneg _)
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq
  · have hlow := ContinuousLinearMap.le_opNorm
      (ratMatToCLM (!![0, 0; a, 0] : Matrix (Fin 2) (Fin 2) ℚ))
      (EuclideanSpace.single (0 : Fin 2) (1 : ℂ))
    have hy := norm_single_one2 (0 : Fin 2)
    have hout1 : ‖ratMatToCLM (!![0, 0; a, 0] : Matrix (Fin 2) (Fin 2) ℚ)
        (EuclideanSpace.single (0 : Fin 2) (1 : ℂ))‖ = |(a : ℝ)| := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)]
      rw [hout]
      simp
    rw [hy, hout1] at hlow
    simpa using hlow

private theorem norm_entry11 (a : ℚ) :
    ‖ratMatToCLM (!![0, 0; 0, a] : Matrix (Fin 2) (Fin 2) ℚ)‖ = |(a : ℝ)| := by
  have hout : ∀ x : MutationEuclid 2,
      ‖ratMatToCLM (!![0, 0; 0, a] : Matrix (Fin 2) (Fin 2) ℚ) x‖ ^ 2 =
        (a : ℝ) ^ 2 * ‖x.ofLp 1‖ ^ 2 := by
    intro x
    rw [EuclideanSpace.norm_sq_eq]
    simp [ratMatToCLM, matToCLM, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rw [mul_pow, sq_abs]
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg _) fun x => ?_
    have hx : ‖x.ofLp 1‖ ≤ ‖x‖ := by
      have hsq : ‖x.ofLp 1‖ ^ 2 ≤ ‖x‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp [Fin.sum_univ_two]
      exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
    have hsq : ‖ratMatToCLM (!![0, 0; 0, a] : Matrix (Fin 2) (Fin 2) ℚ) x‖ ^ 2 ≤
        ((|(a : ℝ)|) * ‖x‖) ^ 2 := by
      rw [hout x]
      have ha : (a : ℝ) ^ 2 = |(a : ℝ)| ^ 2 := by rw [sq_abs]
      rw [ha, mul_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hx 2) (sq_nonneg _)
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq
  · have hlow := ContinuousLinearMap.le_opNorm
      (ratMatToCLM (!![0, 0; 0, a] : Matrix (Fin 2) (Fin 2) ℚ))
      (EuclideanSpace.single (1 : Fin 2) (1 : ℂ))
    have hy := norm_single_one2 (1 : Fin 2)
    have hout1 : ‖ratMatToCLM (!![0, 0; 0, a] : Matrix (Fin 2) (Fin 2) ℚ)
        (EuclideanSpace.single (1 : Fin 2) (1 : ℂ))‖ = |(a : ℝ)| := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)]
      rw [hout]
      simp
    rw [hy, hout1] at hlow
    simpa using hlow

private theorem norm_row01 (a : ℚ) :
    ‖ratMatToCLM (!![0, a] : Matrix (Fin 1) (Fin 2) ℚ)‖ = |(a : ℝ)| := by
  have hout : ∀ x : MutationEuclid 2,
      ‖ratMatToCLM (!![0, a] : Matrix (Fin 1) (Fin 2) ℚ) x‖ ^ 2 =
        (a : ℝ) ^ 2 * ‖x.ofLp 1‖ ^ 2 := by
    intro x
    rw [EuclideanSpace.norm_sq_eq]
    simp [ratMatToCLM, matToCLM, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rw [mul_pow, sq_abs]
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg _) fun x => ?_
    have hx : ‖x.ofLp 1‖ ≤ ‖x‖ := by
      have hsq : ‖x.ofLp 1‖ ^ 2 ≤ ‖x‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp [Fin.sum_univ_two]
      exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
    have hsq : ‖ratMatToCLM (!![0, a] : Matrix (Fin 1) (Fin 2) ℚ) x‖ ^ 2 ≤
        ((|(a : ℝ)|) * ‖x‖) ^ 2 := by
      rw [hout x]
      have ha : (a : ℝ) ^ 2 = |(a : ℝ)| ^ 2 := by rw [sq_abs]
      rw [ha, mul_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hx 2) (sq_nonneg _)
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq
  · have hlow := ContinuousLinearMap.le_opNorm
      (ratMatToCLM (!![0, a] : Matrix (Fin 1) (Fin 2) ℚ))
      (EuclideanSpace.single (1 : Fin 2) (1 : ℂ))
    have hy := norm_single_one2 (1 : Fin 2)
    have hout1 : ‖ratMatToCLM (!![0, a] : Matrix (Fin 1) (Fin 2) ℚ)
        (EuclideanSpace.single (1 : Fin 2) (1 : ℂ))‖ = |(a : ℝ)| := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)]
      rw [hout]
      simp
    rw [hy, hout1] at hlow
    simpa using hlow

private theorem norm_col10 (a : ℚ) :
    ‖ratMatToCLM (!![0; a] : Matrix (Fin 2) (Fin 1) ℚ)‖ = |(a : ℝ)| := by
  have hout : ∀ x : MutationEuclid 1,
      ‖ratMatToCLM (!![0; a] : Matrix (Fin 2) (Fin 1) ℚ) x‖ ^ 2 =
        (a : ℝ) ^ 2 * ‖x.ofLp 0‖ ^ 2 := by
    intro x
    rw [EuclideanSpace.norm_sq_eq]
    simp [ratMatToCLM, matToCLM, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rw [mul_pow, sq_abs]
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg _) fun x => ?_
    have hx : ‖x.ofLp 0‖ ≤ ‖x‖ := by
      have hsq : ‖x.ofLp 0‖ ^ 2 ≤ ‖x‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp
      exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
    have hsq : ‖ratMatToCLM (!![0; a] : Matrix (Fin 2) (Fin 1) ℚ) x‖ ^ 2 ≤
        ((|(a : ℝ)|) * ‖x‖) ^ 2 := by
      rw [hout x]
      have ha : (a : ℝ) ^ 2 = |(a : ℝ)| ^ 2 := by rw [sq_abs]
      rw [ha, mul_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hx 2) (sq_nonneg _)
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq
  · have hlow := ContinuousLinearMap.le_opNorm
      (ratMatToCLM (!![0; a] : Matrix (Fin 2) (Fin 1) ℚ))
      (EuclideanSpace.single (0 : Fin 1) (1 : ℂ))
    have hy := norm_single_one1
    have hout1 : ‖ratMatToCLM (!![0; a] : Matrix (Fin 2) (Fin 1) ℚ)
        (EuclideanSpace.single (0 : Fin 1) (1 : ℂ))‖ = |(a : ℝ)| := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)]
      rw [hout]
      simp
    rw [hy, hout1] at hlow
    simpa using hlow

private theorem block_PRQ_norm (R : Matrix (Fin 2) (Fin 2) ℚ) :
    ‖(sirkReconstruction (ratMatToCLM schurMutationV)).comp
        ((ratMatToCLM R).comp (sirkComplement (ratMatToCLM schurMutationV)))‖ =
      |(R 0 1 : ℝ)| := by
  rw [sirkReconstruction_schurMutationV, sirkComplement_schurMutationV]
  rw [ratMatToCLM_comp, ratMatToCLM_comp]
  have hmat : (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℚ) *
      (R * (!![0, 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℚ)) =
      !![0, R 0 1; 0, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two]
  rw [hmat, norm_entry01]

private theorem block_QRP_norm (R : Matrix (Fin 2) (Fin 2) ℚ) :
    ‖(sirkComplement (ratMatToCLM schurMutationV)).comp
        ((ratMatToCLM R).comp (sirkReconstruction (ratMatToCLM schurMutationV)))‖ =
      |(R 1 0 : ℝ)| := by
  rw [sirkReconstruction_schurMutationV, sirkComplement_schurMutationV]
  rw [ratMatToCLM_comp, ratMatToCLM_comp]
  have hmat : (!![0, 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℚ) *
      (R * (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℚ)) =
      !![0, 0; R 1 0, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two]
  rw [hmat, norm_entry10]

private theorem block_QRQ_norm (R : Matrix (Fin 2) (Fin 2) ℚ) :
    ‖(sirkComplement (ratMatToCLM schurMutationV)).comp
        ((ratMatToCLM R).comp (sirkComplement (ratMatToCLM schurMutationV)))‖ =
      |(R 1 1 : ℝ)| := by
  rw [sirkComplement_schurMutationV]
  rw [ratMatToCLM_comp, ratMatToCLM_comp]
  have hmat : (!![0, 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℚ) *
      (R * (!![0, 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℚ)) =
      !![0, 0; 0, R 1 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two]
  rw [hmat, norm_entry11]

private theorem coupling_left_norm (A : Matrix (Fin 2) (Fin 2) ℚ) :
    ‖(ratMatToCLM schurMutationV).adjoint.comp
        ((ratMatToCLM A).comp (sirkComplement (ratMatToCLM schurMutationV)))‖ =
      |(A 0 1 : ℝ)| := by
  rw [schurMutationV_adjoint_clm, sirkComplement_schurMutationV]
  rw [ratMatToCLM_comp, ratMatToCLM_comp]
  have hmat : Matrix.transpose schurMutationV *
      (A * (!![0, 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℚ)) =
      !![0, A 0 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [schurMutationV, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two]
  rw [hmat, norm_row01]

private theorem coupling_right_norm (A : Matrix (Fin 2) (Fin 2) ℚ) :
    ‖(sirkComplement (ratMatToCLM schurMutationV)).comp
        ((ratMatToCLM A).comp (ratMatToCLM schurMutationV))‖ =
      |(A 1 0 : ℝ)| := by
  rw [sirkComplement_schurMutationV]
  rw [ratMatToCLM_comp, ratMatToCLM_comp]
  have hmat : (!![0, 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℚ) *
      (A * schurMutationV) = !![0; A 1 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [schurMutationV, Matrix.mul_apply, Fin.sum_univ_two]
  rw [hmat, norm_col10]

noncomputable def mutationVec (x y : ℚ) : MutationEuclid 2 :=
  EuclideanSpace.single 0 (x : ℂ) + EuclideanSpace.single 1 (y : ℂ)

private theorem ratMatToCLM_mutationVec (A : Matrix (Fin 2) (Fin 2) ℚ) (x y : ℚ) :
    ratMatToCLM A (mutationVec x y) =
      mutationVec (A 0 0 * x + A 0 1 * y) (A 1 0 * x + A 1 1 * y) := by
  ext i
  fin_cases i <;>
    simp [ratMatToCLM, matToCLM, mutationVec, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private theorem norm_mutationVec_sq (x y : ℚ) :
    ‖mutationVec x y‖ ^ 2 = (x : ℝ) ^ 2 + (y : ℝ) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [mutationVec, Fin.sum_univ_two]

noncomputable def fullMutationApprox : MutationEuclid 2 →L[ℂ] MutationEuclid 2 :=
  (ratMatToCLM schurMutationV).comp
    ((ratMatToCLM schurMutationB).comp (ratMatToCLM schurMutationV).adjoint)

private theorem fullMutationApprox_eq_reconstruction :
    fullMutationApprox = ratMatToCLM (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℚ) := by
  rw [fullMutationApprox, schurMutationB_clm_id]
  simp only [ContinuousLinearMap.id_comp]
  exact sirkReconstruction_schurMutationV

private theorem fullMutation_error_apply (R : Matrix (Fin 2) (Fin 2) ℚ) (x y : ℚ) :
    (ratMatToCLM R - fullMutationApprox) (mutationVec x y) =
      mutationVec ((R 0 0 - 1) * x + R 0 1 * y) (R 1 0 * x + R 1 1 * y) := by
  rw [ContinuousLinearMap.sub_apply, fullMutationApprox_eq_reconstruction,
    ratMatToCLM_mutationVec, ratMatToCLM_mutationVec]
  ext i
  fin_cases i <;> simp [mutationVec] <;> ring

private theorem fullMutation_error_norm_sq (R : Matrix (Fin 2) (Fin 2) ℚ) (x y : ℚ) :
    ‖(ratMatToCLM R - fullMutationApprox) (mutationVec x y)‖ ^ 2 =
      (((R 0 0 - 1) * x + R 0 1 * y : ℚ) : ℝ) ^ 2 +
        (((R 1 0 * x + R 1 1 * y : ℚ) : ℝ)) ^ 2 := by
  rw [fullMutation_error_apply, norm_mutationVec_sq]

private theorem lt_opNorm_of_vec_sq_gt
    (M : MutationEuclid 2 →L[ℂ] MutationEuclid 2) (v : MutationEuclid 2)
    {c : ℝ} (hc : 0 ≤ c) (hgt : c ^ 2 * ‖v‖ ^ 2 < ‖M v‖ ^ 2) :
    c < ‖M‖ := by
  have hypos : 0 < ‖v‖ ^ 2 := by
    by_contra hnonpos
    have hzero : ‖v‖ = 0 := by
      have hle : ‖v‖ ^ 2 ≤ 0 := le_of_not_gt hnonpos
      nlinarith [norm_nonneg v]
    have hv0 : v = 0 := norm_eq_zero.mp hzero
    rw [hv0, map_zero, norm_zero] at hgt
    nlinarith [sq_nonneg c]
  have hle := M.le_opNorm v
  have hsq : ‖M v‖ ^ 2 ≤ ‖M‖ ^ 2 * ‖v‖ ^ 2 := by
    have hpow := pow_le_pow_left₀ (norm_nonneg (M v)) hle 2
    simpa [mul_pow] using hpow
  have hlt : c ^ 2 * ‖v‖ ^ 2 < ‖M‖ ^ 2 * ‖v‖ ^ 2 := lt_of_lt_of_le hgt hsq
  exact (sq_lt_sq₀ hc (norm_nonneg M)).mp (lt_of_mul_lt_mul_right hlt hypos.le)

/-- The `YA8(c)` Schur-correction term is needed: when it is dropped, the
full-space bound fails on the `2 × 2` rational mutation. -/
def fullMutCorrectionA : Matrix (Fin 2) (Fin 2) ℚ := !![1, 10; 10, 101]

def fullMutCorrectionR : Matrix (Fin 2) (Fin 2) ℚ := !![101, -10; -10, 1]

theorem fullMutation_correctionTerm_needed :
    ¬ (‖ratMatToCLM fullMutCorrectionR - fullMutationApprox‖ ≤
        ‖(sirkReconstruction (ratMatToCLM schurMutationV)).comp
            ((ratMatToCLM fullMutCorrectionR).comp
              (sirkComplement (ratMatToCLM schurMutationV)))‖ +
          ‖(sirkComplement (ratMatToCLM schurMutationV)).comp
            ((ratMatToCLM fullMutCorrectionR).comp
              (sirkReconstruction (ratMatToCLM schurMutationV)))‖ +
          ‖(sirkComplement (ratMatToCLM schurMutationV)).comp
            ((ratMatToCLM fullMutCorrectionR).comp
              (sirkComplement (ratMatToCLM schurMutationV)))‖) := by
  intro hbound
  have hrhs :
      ‖(sirkReconstruction (ratMatToCLM schurMutationV)).comp
          ((ratMatToCLM fullMutCorrectionR).comp
            (sirkComplement (ratMatToCLM schurMutationV)))‖ +
        ‖(sirkComplement (ratMatToCLM schurMutationV)).comp
          ((ratMatToCLM fullMutCorrectionR).comp
            (sirkReconstruction (ratMatToCLM schurMutationV)))‖ +
        ‖(sirkComplement (ratMatToCLM schurMutationV)).comp
          ((ratMatToCLM fullMutCorrectionR).comp
            (sirkComplement (ratMatToCLM schurMutationV)))‖ ≤ 21 := by
    rw [block_PRQ_norm fullMutCorrectionR, block_QRP_norm fullMutCorrectionR,
      block_QRQ_norm fullMutCorrectionR]
    norm_num [fullMutCorrectionR]
  have hlow : (21 : ℝ) < ‖ratMatToCLM fullMutCorrectionR - fullMutationApprox‖ := by
    refine lt_opNorm_of_vec_sq_gt _ (mutationVec 10 (-1)) (by norm_num) ?_
    rw [fullMutation_error_norm_sq, norm_mutationVec_sq]
    norm_num [fullMutCorrectionR]
  linarith

/-- The `P R Q` leakage term is needed on a second `2 × 2` mutation. -/
def fullMutPRQA : Matrix (Fin 2) (Fin 2) ℚ := !![1, 10; 1, 11]

def fullMutPRQR : Matrix (Fin 2) (Fin 2) ℚ := !![11, -10; -1, 1]

theorem fullMutation_PRQ_leakage_term_needed :
    ¬ (‖ratMatToCLM fullMutPRQR - fullMutationApprox‖ ≤
        ‖ratMatToCLM schurMutationB‖ *
            (‖(ratMatToCLM schurMutationV).adjoint.comp
                ((ratMatToCLM fullMutPRQA).comp
                  (sirkComplement (ratMatToCLM schurMutationV)))‖ *
              (‖(sirkComplement (ratMatToCLM schurMutationV)).comp
                  ((ratMatToCLM fullMutPRQR).comp
                    (sirkComplement (ratMatToCLM schurMutationV)))‖ *
                ‖(sirkComplement (ratMatToCLM schurMutationV)).comp
                  ((ratMatToCLM fullMutPRQA).comp
                    (ratMatToCLM schurMutationV))‖)) *
          ‖ratMatToCLM schurMutationB‖ +
          ‖(sirkComplement (ratMatToCLM schurMutationV)).comp
            ((ratMatToCLM fullMutPRQR).comp
              (sirkReconstruction (ratMatToCLM schurMutationV)))‖ +
          ‖(sirkComplement (ratMatToCLM schurMutationV)).comp
            ((ratMatToCLM fullMutPRQR).comp
              (sirkComplement (ratMatToCLM schurMutationV)))‖) := by
  intro hbound
  have hrhs :
      ‖ratMatToCLM schurMutationB‖ *
          (‖(ratMatToCLM schurMutationV).adjoint.comp
              ((ratMatToCLM fullMutPRQA).comp
                (sirkComplement (ratMatToCLM schurMutationV)))‖ *
            (‖(sirkComplement (ratMatToCLM schurMutationV)).comp
                ((ratMatToCLM fullMutPRQR).comp
                  (sirkComplement (ratMatToCLM schurMutationV)))‖ *
              ‖(sirkComplement (ratMatToCLM schurMutationV)).comp
                ((ratMatToCLM fullMutPRQA).comp
                  (ratMatToCLM schurMutationV))‖)) *
        ‖ratMatToCLM schurMutationB‖ +
        ‖(sirkComplement (ratMatToCLM schurMutationV)).comp
          ((ratMatToCLM fullMutPRQR).comp
            (sirkReconstruction (ratMatToCLM schurMutationV)))‖ +
        ‖(sirkComplement (ratMatToCLM schurMutationV)).comp
          ((ratMatToCLM fullMutPRQR).comp
            (sirkComplement (ratMatToCLM schurMutationV)))‖ ≤ 12 := by
    rw [norm_schurMutationB, coupling_left_norm fullMutPRQA,
      block_QRQ_norm fullMutPRQR, coupling_right_norm fullMutPRQA,
      block_QRP_norm fullMutPRQR]
    norm_num [fullMutPRQA, fullMutPRQR]
  have hlow : (12 : ℝ) < ‖ratMatToCLM fullMutPRQR - fullMutationApprox‖ := by
    refine lt_opNorm_of_vec_sq_gt _ (mutationVec 1 (-1)) (by norm_num) ?_
    rw [fullMutation_error_norm_sq, norm_mutationVec_sq]
    norm_num [fullMutPRQR]
  linarith

/-- The `Q R P` leakage term is needed on the transposed `2 × 2` mutation. -/
def fullMutQRPA : Matrix (Fin 2) (Fin 2) ℚ := !![1, 1; 10, 11]

def fullMutQRPR : Matrix (Fin 2) (Fin 2) ℚ := !![11, -1; -10, 1]

theorem fullMutation_QRP_leakage_term_needed :
    ¬ (‖ratMatToCLM fullMutQRPR - fullMutationApprox‖ ≤
        ‖ratMatToCLM schurMutationB‖ *
            (‖(ratMatToCLM schurMutationV).adjoint.comp
                ((ratMatToCLM fullMutQRPA).comp
                  (sirkComplement (ratMatToCLM schurMutationV)))‖ *
              (‖(sirkComplement (ratMatToCLM schurMutationV)).comp
                  ((ratMatToCLM fullMutQRPR).comp
                    (sirkComplement (ratMatToCLM schurMutationV)))‖ *
                ‖(sirkComplement (ratMatToCLM schurMutationV)).comp
                  ((ratMatToCLM fullMutQRPA).comp
                    (ratMatToCLM schurMutationV))‖)) *
          ‖ratMatToCLM schurMutationB‖ +
          ‖(sirkReconstruction (ratMatToCLM schurMutationV)).comp
            ((ratMatToCLM fullMutQRPR).comp
              (sirkComplement (ratMatToCLM schurMutationV)))‖ +
          ‖(sirkComplement (ratMatToCLM schurMutationV)).comp
            ((ratMatToCLM fullMutQRPR).comp
              (sirkComplement (ratMatToCLM schurMutationV)))‖) := by
  intro hbound
  have hrhs :
      ‖ratMatToCLM schurMutationB‖ *
          (‖(ratMatToCLM schurMutationV).adjoint.comp
              ((ratMatToCLM fullMutQRPA).comp
                (sirkComplement (ratMatToCLM schurMutationV)))‖ *
            (‖(sirkComplement (ratMatToCLM schurMutationV)).comp
                ((ratMatToCLM fullMutQRPR).comp
                  (sirkComplement (ratMatToCLM schurMutationV)))‖ *
              ‖(sirkComplement (ratMatToCLM schurMutationV)).comp
                ((ratMatToCLM fullMutQRPA).comp
                  (ratMatToCLM schurMutationV))‖)) *
        ‖ratMatToCLM schurMutationB‖ +
        ‖(sirkReconstruction (ratMatToCLM schurMutationV)).comp
          ((ratMatToCLM fullMutQRPR).comp
            (sirkComplement (ratMatToCLM schurMutationV)))‖ +
        ‖(sirkComplement (ratMatToCLM schurMutationV)).comp
          ((ratMatToCLM fullMutQRPR).comp
            (sirkComplement (ratMatToCLM schurMutationV)))‖ ≤ 12 := by
    rw [norm_schurMutationB, coupling_left_norm fullMutQRPA,
      block_QRQ_norm fullMutQRPR, coupling_right_norm fullMutQRPA,
      block_PRQ_norm fullMutQRPR]
    norm_num [fullMutQRPA, fullMutQRPR]
  have hlow : (12 : ℝ) < ‖ratMatToCLM fullMutQRPR - fullMutationApprox‖ := by
    refine lt_opNorm_of_vec_sq_gt _ (mutationVec 10 (-1)) (by norm_num) ?_
    rw [fullMutation_error_norm_sq, norm_mutationVec_sq]
    norm_num [fullMutQRPR]
  linarith

/-- The discarded-block tail norm `‖Q R Q‖` is needed on a `2 × 2` mutation.
The matrices are the rational example `b = c = 1/4`, `Δ = 1`. -/
def fullMutTailA : Matrix (Fin 2) (Fin 2) ℚ := !![1, (1 / 4 : ℚ); (1 / 4 : ℚ), 17 / 16]

def fullMutTailR : Matrix (Fin 2) (Fin 2) ℚ := !![17 / 16, -1 / 4; -1 / 4, 1]

theorem fullMutation_tail_term_needed :
    ¬ (‖ratMatToCLM fullMutTailR - fullMutationApprox‖ ≤
        ‖ratMatToCLM schurMutationB‖ *
            (‖(ratMatToCLM schurMutationV).adjoint.comp
                ((ratMatToCLM fullMutTailA).comp
                  (sirkComplement (ratMatToCLM schurMutationV)))‖ *
              (‖(sirkComplement (ratMatToCLM schurMutationV)).comp
                  ((ratMatToCLM fullMutTailR).comp
                    (sirkComplement (ratMatToCLM schurMutationV)))‖ *
                ‖(sirkComplement (ratMatToCLM schurMutationV)).comp
                  ((ratMatToCLM fullMutTailA).comp
                    (ratMatToCLM schurMutationV))‖)) *
          ‖ratMatToCLM schurMutationB‖ +
          ‖(sirkReconstruction (ratMatToCLM schurMutationV)).comp
            ((ratMatToCLM fullMutTailR).comp
              (sirkComplement (ratMatToCLM schurMutationV)))‖ +
          ‖(sirkComplement (ratMatToCLM schurMutationV)).comp
            ((ratMatToCLM fullMutTailR).comp
              (sirkReconstruction (ratMatToCLM schurMutationV)))‖) := by
  intro hbound
  have hrhs :
      ‖ratMatToCLM schurMutationB‖ *
          (‖(ratMatToCLM schurMutationV).adjoint.comp
              ((ratMatToCLM fullMutTailA).comp
                (sirkComplement (ratMatToCLM schurMutationV)))‖ *
            (‖(sirkComplement (ratMatToCLM schurMutationV)).comp
                ((ratMatToCLM fullMutTailR).comp
                  (sirkComplement (ratMatToCLM schurMutationV)))‖ *
              ‖(sirkComplement (ratMatToCLM schurMutationV)).comp
                ((ratMatToCLM fullMutTailA).comp
                  (ratMatToCLM schurMutationV))‖)) *
        ‖ratMatToCLM schurMutationB‖ +
        ‖(sirkReconstruction (ratMatToCLM schurMutationV)).comp
          ((ratMatToCLM fullMutTailR).comp
            (sirkComplement (ratMatToCLM schurMutationV)))‖ +
        ‖(sirkComplement (ratMatToCLM schurMutationV)).comp
          ((ratMatToCLM fullMutTailR).comp
            (sirkReconstruction (ratMatToCLM schurMutationV)))‖ ≤ 9 / 16 := by
    rw [norm_schurMutationB, coupling_left_norm fullMutTailA,
      block_QRQ_norm fullMutTailR, coupling_right_norm fullMutTailA,
      block_PRQ_norm fullMutTailR, block_QRP_norm fullMutTailR]
    norm_num [fullMutTailA, fullMutTailR]
  have hlow : ((9 / 16 : ℚ) : ℝ) <
      ‖ratMatToCLM fullMutTailR - fullMutationApprox‖ := by
    refine lt_opNorm_of_vec_sq_gt _ (mutationVec 1 (-4)) (by norm_num) ?_
    rw [fullMutation_error_norm_sq, norm_mutationVec_sq]
    norm_num [fullMutTailR]
  push_cast at hlow
  linarith

end FullMutation

section FibreShift

open BookProof.UnboundedSpectrum

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Subtract a scalar from an operator on its domain: the operator behind
`h_phys(k) = h(k) - λ₀(k) I`. -/
def fibreShiftSub {D : Submodule ℂ H} (T : D →ₗ[ℂ] H) (e0 : ℂ) : D →ₗ[ℂ] H :=
  T - e0 • D.subtype

@[simp] theorem fibreShiftSub_apply {D : Submodule ℂ H} (T : D →ₗ[ℂ] H)
    (e0 : ℂ) (x : D) : fibreShiftSub T e0 x = T x - e0 • (x : H) := rfl

/-- The resolvent predicate of the shifted operator at `z` is the resolvent predicate of
the original operator at `z + e0`. -/
theorem resolventAt_fibreShiftSub_iff {D : Submodule ℂ H} {T : D →ₗ[ℂ] H}
    {z e0 : ℂ} {R : H →L[ℂ] H} :
    ResolventAt (fibreShiftSub T e0) z R ↔ ResolventAt T (z + e0) R := by
  constructor
  · intro h
    constructor
    · intro x
      have hx := h.apply_op x
      have heq : fibreShiftSub T e0 x - z • (x : H) = T x - (z + e0) • (x : H) := by
        simp only [fibreShiftSub_apply]
        module
      rwa [heq] at hx
    · intro y
      obtain ⟨hmem, hval⟩ := h.op_apply y
      refine ⟨hmem, ?_⟩
      have heq : fibreShiftSub T e0 ⟨R y, hmem⟩ - z • R y =
          T ⟨R y, hmem⟩ - (z + e0) • R y := by
        simp only [fibreShiftSub_apply]
        module
      rwa [heq] at hval
  · intro h
    constructor
    · intro x
      have hx := h.apply_op x
      have heq : T x - (z + e0) • (x : H) = fibreShiftSub T e0 x - z • (x : H) := by
        simp only [fibreShiftSub_apply]
        module
      rwa [heq] at hx
    · intro y
      obtain ⟨hmem, hval⟩ := h.op_apply y
      refine ⟨hmem, ?_⟩
      have heq : T ⟨R y, hmem⟩ - (z + e0) • R y =
          fibreShiftSub T e0 ⟨R y, hmem⟩ - z • R y := by
        simp only [fibreShiftSub_apply]
        module
      rwa [heq] at hval

/-- The spectrum of the scalar-shifted operator is the translated spectrum. -/
theorem spectrumOf_fibreShiftSub {D : Submodule ℂ H} (T : D →ₗ[ℂ] H) (e0 : ℂ) :
    spectrumOf (fibreShiftSub T e0) = (fun z => z - e0) '' spectrumOf T := by
  ext z
  constructor
  · intro hz
    refine ⟨z + e0, ?_, by ring⟩
    rw [mem_spectrumOf_iff] at hz
    rw [mem_spectrumOf_iff]
    intro h
    obtain ⟨R, hR⟩ := h
    exact hz ⟨R, (resolventAt_fibreShiftSub_iff (z := z) (e0 := e0)).mpr hR⟩
  · rintro ⟨w, hw, rfl⟩
    rw [mem_spectrumOf_iff] at hw
    rw [mem_spectrumOf_iff]
    intro h
    obtain ⟨R, hR⟩ := h
    have hT : ResolventAt T w R := by
      simpa [sub_add_cancel] using
        (resolventAt_fibreShiftSub_iff (z := w - e0) (e0 := e0)).mp hR
    exact hw ⟨R, hT⟩

/-- The `k = 0` compact-resolvent property is preserved by fibre scalar subtraction at
the translated spectral parameter. -/
def HasCompactResolventAt {D : Submodule ℂ H} (T : D →ₗ[ℂ] H) (z : ℂ) : Prop :=
  ∃ R : H →L[ℂ] H, ResolventAt T z R ∧ IsCompactOperator R

theorem hasCompactResolventAt_fibreShiftSub_iff {D : Submodule ℂ H} (T : D →ₗ[ℂ] H)
    (z e0 : ℂ) :
    HasCompactResolventAt (fibreShiftSub T e0) z ↔
      HasCompactResolventAt T (z + e0) := by
  unfold HasCompactResolventAt
  exact exists_congr fun R => and_congr resolventAt_fibreShiftSub_iff Iff.rfl

/-- The compact-resolvent property survives a bounded perturbation under the Neumann
smallness condition: if `R` inverts `T - z` and is compact, and `‖B‖ * ‖R‖ < 1`, then
`T + B` has the compact resolvent `R (1 + B R)⁻¹` at `z`. -/
theorem hasCompactResolventAt_perturb {D : Submodule ℂ H} [CompleteSpace H]
    {T : D →ₗ[ℂ] H} {z : ℂ} {R : H →L[ℂ] H}
    (hR : ResolventAt T z R) (hRc : IsCompactOperator R)
    {B : H →L[ℂ] H} (hB : ‖B‖ * ‖R‖ < 1) :
    HasCompactResolventAt (perturb T B) z := by
  refine ⟨R.comp (neumannInv B R hB),
    resolventAt_add_of_norm_mul_lt_one hR hB, ?_⟩
  exact hRc.comp_clm (neumannInv B R hB)

/-- Compactness of a resolvent at one point forces compactness at every other
resolvent point: the resolvent identity writes `Rz = Rw + (z - w) Rz Rw`, and
`Rw` compact makes the product compact. -/
theorem isCompactOperator_resolvent_of_hasCompactResolventAt
    {D : Submodule ℂ H} {T : D →ₗ[ℂ] H} {w z : ℂ} {Rw Rz : H →L[ℂ] H}
    (hRw : ResolventAt T w Rw) (hRwC : IsCompactOperator Rw)
    (hRz : ResolventAt T z Rz) : IsCompactOperator Rz := by
  have hfun : (Rz : H → H) = (Rw : H → H) + (z - w) • (Rz.comp Rw : H → H) := by
    funext y
    have h := resolvent_identity (T := T) (w := w) (z := z) hRw hRz y
    simpa [ContinuousLinearMap.comp_apply, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply] using h
  rw [hfun]
  refine IsCompactOperator.add hRwC ?_
  exact (hRwC.clm_comp Rz).smul (z - w)

/-- The compact-resolvent predicate at `z` follows from compactness at any other
resolvent point `w`. -/
theorem hasCompactResolventAt_of_resolventAt
    {D : Submodule ℂ H} {T : D →ₗ[ℂ] H} {w z : ℂ} {Rw Rz : H →L[ℂ] H}
    (hRw : ResolventAt T w Rw) (hRwC : IsCompactOperator Rw)
    (hRz : ResolventAt T z Rz) : HasCompactResolventAt T z :=
  ⟨Rz, hRz, isCompactOperator_resolvent_of_hasCompactResolventAt hRw hRwC hRz⟩

/-- Once one resolvent point is compact, compactness at any other resolvent point is
just the existence of a resolvent at that point. -/
theorem hasCompactResolventAt_iff_exists_resolventAt
    {D : Submodule ℂ H} {T : D →ₗ[ℂ] H} {w : ℂ}
    (h : HasCompactResolventAt T w) (z : ℂ) :
    HasCompactResolventAt T z ↔ ∃ R : H →L[ℂ] H, ResolventAt T z R := by
  constructor
  · rintro ⟨R, hR, -⟩
    exact ⟨R, hR⟩
  · rintro ⟨R, hR⟩
    obtain ⟨Rw, hRw, hRwC⟩ := h
    exact hasCompactResolventAt_of_resolventAt hRw hRwC hR

/-- Compactness of two resolvents of the same operator is equivalent at any two
resolvent points. -/
theorem isCompactOperator_resolvent_iff_of_resolventAt
    {D : Submodule ℂ H} {T : D →ₗ[ℂ] H} {w z : ℂ} {Rw Rz : H →L[ℂ] H}
    (hRw : ResolventAt T w Rw) (hRz : ResolventAt T z Rz) :
    IsCompactOperator Rz ↔ IsCompactOperator Rw :=
  ⟨fun hz => isCompactOperator_resolvent_of_hasCompactResolventAt hRz hz hRw,
    fun hw => isCompactOperator_resolvent_of_hasCompactResolventAt hRw hw hRz⟩

/-- The shifted eigenvalue formula: subtracting `e0` moves each eigenvalue by `-e0`. -/
theorem eigenvalue_fibreShiftSub {D : Submodule ℂ H} {T : D →ₗ[ℂ] H}
    {x : D} {lam e0 : ℂ} (hx : T x = lam • (x : H)) :
    fibreShiftSub T e0 x = (lam - e0) • (x : H) := by
  simp [fibreShiftSub_apply, hx, sub_smul]

/-- The shifted eigenvalue equivalence with the translated eigenvalue `z + e0`. -/
theorem eigenvalue_fibreShiftSub_iff {D : Submodule ℂ H} {T : D →ₗ[ℂ] H}
    {x : D} {z e0 : ℂ} :
    fibreShiftSub T e0 x = z • (x : H) ↔ T x = (z + e0) • (x : H) := by
  constructor
  · intro h
    have h' := congrArg (fun v : H => v + e0 • (x : H)) h
    simpa [fibreShiftSub_apply, add_smul, add_assoc, sub_add_cancel] using h'
  · intro h
    rw [fibreShiftSub_apply, h, add_smul, add_sub_cancel_right]

/-- The physical fibre subtraction `h_phys(k) = h(k) - λ₀(k) I`, with real `λ₀(k)`. -/
def physFibreShift {D : Submodule ℂ H} (T : D →ₗ[ℂ] H) (e0 : ℝ) : D →ₗ[ℂ] H :=
  fibreShiftSub T (e0 : ℂ)

@[simp] theorem physFibreShift_apply {D : Submodule ℂ H} (T : D →ₗ[ℂ] H)
    (e0 : ℝ) (x : D) : physFibreShift T e0 x = T x - (e0 : ℂ) • (x : H) := rfl

theorem resolventAt_physFibreShift_iff {D : Submodule ℂ H} {T : D →ₗ[ℂ] H}
    {z : ℂ} {e0 : ℝ} {R : H →L[ℂ] H} :
    ResolventAt (physFibreShift T e0) z R ↔ ResolventAt T (z + (e0 : ℂ)) R :=
  resolventAt_fibreShiftSub_iff

theorem spectrumOf_physFibreShift {D : Submodule ℂ H} (T : D →ₗ[ℂ] H) (e0 : ℝ) :
    spectrumOf (physFibreShift T e0) =
      (fun z => z - (e0 : ℂ)) '' spectrumOf T :=
  spectrumOf_fibreShiftSub T (e0 : ℂ)

/-- Membership form of the physical fibre-shift spectrum formula. -/
theorem spectrumOf_physFibreShift_mem_iff {D : Submodule ℂ H} (T : D →ₗ[ℂ] H)
    (z : ℂ) (e0 : ℝ) :
    z ∈ spectrumOf (physFibreShift T e0) ↔ z + (e0 : ℂ) ∈ spectrumOf T := by
  rw [spectrumOf_physFibreShift]
  constructor
  · rintro ⟨w, hw, rfl⟩
    convert hw using 1
    ring
  · intro h
    exact ⟨z + (e0 : ℂ), h, by ring⟩

theorem hasCompactResolventAt_physFibreShift_iff {D : Submodule ℂ H}
    (T : D →ₗ[ℂ] H) (z : ℂ) (e0 : ℝ) :
    HasCompactResolventAt (physFibreShift T e0) z ↔
      HasCompactResolventAt T (z + (e0 : ℂ)) := by
  unfold HasCompactResolventAt
  exact exists_congr fun R => and_congr resolventAt_fibreShiftSub_iff Iff.rfl

/-- The compact-resolvent input for a complex fibre shift `h - e0 I` survives a bounded
perturbation at the translated resolvent point. -/
theorem hasCompactResolventAt_fibreShiftSub_perturb {D : Submodule ℂ H} [CompleteSpace H]
    (T : D →ₗ[ℂ] H) (e0 : ℂ) {z : ℂ} {R : H →L[ℂ] H}
    (hR : ResolventAt T (z + e0) R) (hRc : IsCompactOperator R)
    {B : H →L[ℂ] H} (hB : ‖B‖ * ‖R‖ < 1) :
    HasCompactResolventAt (perturb (fibreShiftSub T e0) B) z := by
  refine ⟨_, resolventAt_add_of_norm_mul_lt_one
    ((resolventAt_fibreShiftSub_iff).mpr hR) hB, ?_⟩
  exact hRc.comp_clm (neumannInv B R hB)

/-- The compact-resolvent input for the physical fibre shift `h_phys = h - λ₀ I` survives a
bounded perturbation at the translated resolvent point. -/
theorem hasCompactResolventAt_physFibreShift_perturb {D : Submodule ℂ H} [CompleteSpace H]
    (T : D →ₗ[ℂ] H) (e0 : ℝ) {z : ℂ} {R : H →L[ℂ] H}
    (hR : ResolventAt T (z + (e0 : ℂ)) R) (hRc : IsCompactOperator R)
    {B : H →L[ℂ] H} (hB : ‖B‖ * ‖R‖ < 1) :
    HasCompactResolventAt (perturb (physFibreShift T e0) B) z := by
  refine ⟨_, resolventAt_add_of_norm_mul_lt_one
    ((resolventAt_physFibreShift_iff).mpr hR) hB, ?_⟩
  exact hRc.comp_clm (neumannInv B R hB)

/-- Once one resolvent point of `T` has compact resolvent, compactness for the
physical fibre shift at `z` reduces to resolvent existence for `T` at `z + e0`. -/
theorem hasCompactResolventAt_physFibreShift_iff_exists
    {D : Submodule ℂ H} (T : D →ₗ[ℂ] H) (e0 : ℝ) {w : ℂ}
    (h : HasCompactResolventAt T (w + (e0 : ℂ))) (z : ℂ) :
    HasCompactResolventAt (physFibreShift T e0) z ↔
      ∃ R : H →L[ℂ] H, ResolventAt T (z + (e0 : ℂ)) R := by
  rw [hasCompactResolventAt_physFibreShift_iff]
  exact hasCompactResolventAt_iff_exists_resolventAt h (z + (e0 : ℂ))

/-- Shifting by the ground energy puts `e0` at zero in the spectrum. -/
theorem zero_mem_spectrumOf_physFibreShift_iff {D : Submodule ℂ H}
    (T : D →ₗ[ℂ] H) (e0 : ℝ) :
    (0 : ℂ) ∈ spectrumOf (physFibreShift T e0) ↔ (e0 : ℂ) ∈ spectrumOf T := by
  simpa using spectrumOf_physFibreShift_mem_iff T 0 e0

theorem eigenvalue_physFibreShift {D : Submodule ℂ H} {T : D →ₗ[ℂ] H}
    {x : D} {lam e0 : ℝ} (hx : T x = (lam : ℂ) • (x : H)) :
    physFibreShift T e0 x = ((lam - e0 : ℝ) : ℂ) • (x : H) := by
  have h := eigenvalue_fibreShiftSub (T := T) (e0 := (e0 : ℂ)) hx
  simpa [physFibreShift, Complex.ofReal_sub] using h

/-- The shifted eigenvalue equivalence for the physical fibre subtraction. -/
theorem eigenvalue_physFibreShift_iff {D : Submodule ℂ H} {T : D →ₗ[ℂ] H}
    {x : D} {z : ℂ} {e0 : ℝ} :
    physFibreShift T e0 x = z • (x : H) ↔ T x = (z + (e0 : ℂ)) • (x : H) := by
  simpa [physFibreShift] using
    (eigenvalue_fibreShiftSub_iff (T := T) (e0 := (e0 : ℂ)) (z := z) (x := x))

/-- The subtracted ground energy becomes the zero eigenvalue of `h_phys`. -/
theorem eigenvalue_physFibreShift_zero_iff {D : Submodule ℂ H} {T : D →ₗ[ℂ] H}
    {x : D} {e0 : ℝ} :
    physFibreShift T e0 x = 0 ↔ T x = (e0 : ℂ) • (x : H) := by
  simpa using (eigenvalue_physFibreShift_iff (T := T) (e0 := e0) (z := 0) (x := x))

/-- The excitation gap is invariant under the fibrewise ground-energy subtraction. -/
theorem excitationGap_physFibreShift (E0 E1 e0 : ℝ) :
    (E1 - e0) - (E0 - e0) = E1 - E0 := by
  ring

/-- A zero shift is the identity operator. -/
theorem physFibreShift_zero {D : Submodule ℂ H} (T : D →ₗ[ℂ] H) :
    physFibreShift T 0 = T := by
  ext x
  simp [physFibreShift]

/-- Two successive physical fibre shifts compose to one shift by their sum. -/
theorem physFibreShift_physFibreShift {D : Submodule ℂ H} (T : D →ₗ[ℂ] H) (e0 e1 : ℝ) :
    physFibreShift (physFibreShift T e0) e1 = physFibreShift T (e0 + e1) := by
  ext x
  simp only [physFibreShift_apply, Complex.ofReal_add, add_smul]
  module

/-- The resolvent predicate of `h_phys = T - e0` at zero is the resolvent predicate of `T`
at `e0`. -/
theorem resolventAt_physFibreShift_zero_iff {D : Submodule ℂ H} {T : D →ₗ[ℂ] H}
    {e0 : ℝ} {R : H →L[ℂ] H} :
    ResolventAt (physFibreShift T e0) 0 R ↔ ResolventAt T (e0 : ℂ) R := by
  simpa using (resolventAt_physFibreShift_iff (T := T) (e0 := e0) (z := 0) (R := R))

/-- An eigenvector at `z` makes `z` a spectral point: a bounded inverse of `T - z` would
send the zero vector to the eigenvector. -/
theorem mem_spectrumOf_of_eigenvector {D : Submodule ℂ H} {T : D →ₗ[ℂ] H}
    {x : D} {z : ℂ} (hx : (x : H) ≠ 0) (hTx : T x = z • (x : H)) :
    z ∈ spectrumOf T := by
  rw [mem_spectrumOf_iff]
  rintro ⟨R, hR⟩
  have hzero : R (T x - z • (x : H)) = 0 := by rw [hTx, sub_self, map_zero]
  have hxR := hR.apply_op x
  rw [hzero] at hxR
  have hv : (x : H) = 0 := by simpa using hxR.symm
  exact hx hv

/-- A nonzero zero-eigenvector of the physical fibre shift puts both `0` in the shifted
spectrum and the subtracted ground energy `e0` in the original spectrum. -/
theorem eigenvalue_physFibreShift_zero_mem_spectrumOf {D : Submodule ℂ H}
    {T : D →ₗ[ℂ] H} {x : D} {e0 : ℝ} (hx : (x : H) ≠ 0)
    (h0 : physFibreShift T e0 x = 0) :
    (0 : ℂ) ∈ spectrumOf (physFibreShift T e0) ∧ (e0 : ℂ) ∈ spectrumOf T := by
  have hTx : T x = (e0 : ℂ) • (x : H) :=
    (eigenvalue_physFibreShift_zero_iff).mp h0
  have h0' : physFibreShift T e0 x = (0 : ℂ) • (x : H) := by simpa using h0
  exact ⟨mem_spectrumOf_of_eigenvector hx h0', mem_spectrumOf_of_eigenvector hx hTx⟩

/-- A compact resolvent point is not in the spectrum. -/
theorem hasCompactResolventAt_not_mem_spectrumOf {D : Submodule ℂ H}
    {T : D →ₗ[ℂ] H} {z : ℂ} (h : HasCompactResolventAt T z) : z ∉ spectrumOf T := by
  obtain ⟨R, hR, -⟩ := h
  exact not_mem_spectrumOf_of_mem_resolventSet ⟨R, hR⟩

/-- The bounded inverse of `T - z` is unique. -/
theorem resolventAt_unique {D : Submodule ℂ H} {T : D →ₗ[ℂ] H} {z : ℂ}
    {R₁ R₂ : H →L[ℂ] H} (h₁ : ResolventAt T z R₁) (h₂ : ResolventAt T z R₂) :
    R₁ = R₂ := by
  ext y
  obtain ⟨h, hv⟩ := h₂.op_apply y
  have hx := h₁.apply_op ⟨R₂ y, h⟩
  rw [hv] at hx
  simpa using hx

/-- The `k = 0` compact resolvent of `h_phys = h - e0` at zero is the compact resolvent
of `h` at the subtracted ground energy `e0`. -/
theorem hasCompactResolventAt_physFibreShift_zero_iff {D : Submodule ℂ H}
    (T : D →ₗ[ℂ] H) (e0 : ℝ) :
    HasCompactResolventAt (physFibreShift T e0) 0 ↔
      HasCompactResolventAt T (e0 : ℂ) := by
  simpa using hasCompactResolventAt_physFibreShift_iff T 0 e0

end FibreShift

end BookProof.YangMillsResolventBudget
