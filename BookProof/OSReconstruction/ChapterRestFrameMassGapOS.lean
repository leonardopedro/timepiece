import BookProof.OSReconstruction.EuclideanMomentHierarchy
import BookProof.Qym.ChapterYangMillsK0MassGap

/-!
# Rest-frame mass-gap OS consequences (`M2` / `WR7`)

This module connects a concrete unbounded inner Hamiltonian spectral gap to the
bounded-generator OS4 clustering interface.  From the `SU(2)` Yang–Mills `k = 0`
Friedrichs resolvent and its unconditionally proved excited-state iterate bound
(`su2_ymK0Inner_excited_resolvent_iterate_bound`, `g ≠ 0`) it constructs the bounded
resolvent generator `resolventGen R ‖R‖ = ‖R‖ - R` and proves the positive semigroup gap
`HasSemigroupGap` and the resulting exponential temporal clustering of every ordered
Euclidean word (`euclidMoment_tendsto_split_gap`).

The module is a step toward `M2` / `WR7` (written in `BookProof.OSReconstruction`).  It
uses the concrete `SU(2)` resolvent iterate bound; the general `SU(N)` and SM sectorwise
instantiations, the unbounded Euclidean semigroup `e^{-t(h - λ₀)}` itself, the rest-frame
`S_n^ω` hierarchy, and the full `EF1`–`EF5` gate package remain open.
-/

noncomputable section

open scoped InnerProductSpace
open Topology

namespace BookProof.OSReconstruction

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

def resolventGen (R : E →L[ℂ] E) (r : ℝ) : E →L[ℂ] E :=
  (r : ℂ) • (1 : E →L[ℂ] E) - R

theorem norm_exp_smul_apply_le_of_pow_bound {R : E →L[ℂ] E} {c : ℝ}
    {v : E} (hpow : ∀ n : ℕ, ‖(R ^ n) v‖ ≤ c ^ n * ‖v‖) {t : ℝ} (ht : 0 ≤ t) :
    ‖NormedSpace.exp ((t : ℂ) • R) v‖ ≤ Real.exp (c * t) * ‖v‖ := by
  have hsum : Summable (fun n : ℕ => ((n.factorial : ℂ)⁻¹) • ((t : ℂ) • R) ^ n) :=
    NormedSpace.expSeries_summable' ((t : ℂ) • R)
  rw [NormedSpace.exp_eq_tsum ℂ (𝔸 := E →L[ℂ] E)]
  let evalv : (E →L[ℂ] E) →L[ℂ] E :=
    ContinuousLinearMap.apply (𝕜 := ℂ) (E := E) (Fₗ := E) v
  have heval : (∑' n : ℕ, ((n.factorial : ℂ)⁻¹) • ((t : ℂ) • R) ^ n) v =
      ∑' n : ℕ, (((n.factorial : ℂ)⁻¹) • ((t : ℂ) • R) ^ n) v := by
    have hmap := evalv.map_tsum hsum
    simpa [evalv, ContinuousLinearMap.apply_apply] using hmap
  have hfun : Summable (fun n : ℕ => (((n.factorial : ℂ)⁻¹) • ((t : ℂ) • R) ^ n) v) :=
    hsum.map evalv evalv.continuous
  rw [heval]
  have hterm : ∀ n : ℕ,
      ‖(((n.factorial : ℂ)⁻¹) • ((t : ℂ) • R) ^ n) v‖
        ≤ ((t * c) ^ n / (n.factorial : ℝ)) * ‖v‖ := by
    intro n
    have hpow_t : ((t : ℂ) • R) ^ n = ((t : ℂ) ^ n) • (R ^ n) := by
      rw [smul_pow]
    have hvec : (((n.factorial : ℂ)⁻¹) • ((t : ℂ) • R) ^ n) v
        = (((n.factorial : ℂ)⁻¹) * ((t : ℂ) ^ n)) • ((R ^ n) v) := by
      rw [hpow_t, ContinuousLinearMap.smul_apply, ContinuousLinearMap.smul_apply, smul_smul]
    rw [hvec, norm_smul, norm_mul]
    have hfac : ‖(n.factorial : ℂ)⁻¹‖ = ((n.factorial : ℝ))⁻¹ := by
      rw [norm_inv, Complex.norm_natCast]
    have htn : ‖(t : ℂ) ^ n‖ = t ^ n := by
      rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht]
    have h1 : 0 ≤ ((n.factorial : ℝ))⁻¹ * t ^ n := by positivity
    calc ‖(n.factorial : ℂ)⁻¹‖ * ‖(t : ℂ) ^ n‖ * ‖(R ^ n) v‖
        = (((n.factorial : ℝ))⁻¹ * t ^ n) * ‖(R ^ n) v‖ := by
          rw [hfac, htn]
      _ ≤ (((n.factorial : ℝ))⁻¹ * t ^ n) * (c ^ n * ‖v‖) :=
          mul_le_mul_of_nonneg_left (hpow n) h1
      _ = ((t * c) ^ n / (n.factorial : ℝ)) * ‖v‖ := by
          rw [inv_mul_eq_div, mul_pow]
          field_simp
  have hb : Summable (fun n : ℕ => ((t * c) ^ n / (n.factorial : ℝ)) * ‖v‖) := by
    have h := Real.summable_pow_div_factorial (t * c)
    simpa [mul_comm, mul_left_comm] using h.mul_right ‖v‖
  have hnorm_sum : Summable (fun n : ℕ =>
      ‖(((n.factorial : ℂ)⁻¹) • ((t : ℂ) • R) ^ n) v‖) :=
    Summable.of_nonneg_of_le (fun n => norm_nonneg _) hterm hb
  have hnorm1 : ‖∑' n : ℕ, (((n.factorial : ℂ)⁻¹) • ((t : ℂ) • R) ^ n) v‖
      ≤ ∑' n : ℕ, ‖(((n.factorial : ℂ)⁻¹) • ((t : ℂ) • R) ^ n) v‖ :=
    norm_tsum_le_tsum_norm (f := fun n : ℕ =>
      (((n.factorial : ℂ)⁻¹) • ((t : ℂ) • R) ^ n) v) hnorm_sum
  have hnorm2 : ∑' n : ℕ, ‖(((n.factorial : ℂ)⁻¹) • ((t : ℂ) • R) ^ n) v‖
      ≤ ∑' n : ℕ, ((t * c) ^ n / (n.factorial : ℝ)) * ‖v‖ :=
    Summable.tsum_le_tsum hterm hnorm_sum hb
  calc ‖∑' n : ℕ, (((n.factorial : ℂ)⁻¹) • ((t : ℂ) • R) ^ n) v‖
      ≤ ∑' n : ℕ, ‖(((n.factorial : ℂ)⁻¹) • ((t : ℂ) • R) ^ n) v‖ := hnorm1
    _ ≤ ∑' n : ℕ, ((t * c) ^ n / (n.factorial : ℝ)) * ‖v‖ := hnorm2
    _ = (∑' n : ℕ, (t * c) ^ n / (n.factorial : ℝ)) * ‖v‖ :=
        tsum_mul_right
    _ = Real.exp (t * c) * ‖v‖ := by
        have hexp : (∑' n : ℕ, (t * c) ^ n / (n.factorial : ℝ)) = Real.exp (t * c) := by
          rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
        rw [hexp]
    _ = Real.exp (c * t) * ‖v‖ := by
        rw [show t * c = c * t by ring]

theorem euclidEvol_resolventGen_eq (R : E →L[ℂ] E) (r t : ℝ) :
    euclidEvol (resolventGen R r) t =
      NormedSpace.exp (((-(t * r) : ℝ) : ℂ) • (1 : E →L[ℂ] E)) *
        NormedSpace.exp ((t : ℂ) • R) := by
  unfold euclidEvol resolventGen
  have hlin : (-(t : ℂ)) • ((r : ℂ) • (1 : E →L[ℂ] E) - R) =
      (((-(t * r) : ℝ) : ℂ) • (1 : E →L[ℂ] E)) + ((t : ℂ) • R) := by
    rw [smul_sub, smul_smul]
    have hneg : (-(t : ℂ)) • R = -((t : ℂ) • R) := by
      rw [neg_smul]
    rw [hneg]
    have hcoef : (-(t : ℂ)) * (r : ℂ) = ((-(t * r) : ℝ) : ℂ) := by
      push_cast; ring
    rw [hcoef]
    abel
  rw [hlin]
  have hcomm : Commute (((-(t * r) : ℝ) : ℂ) • (1 : E →L[ℂ] E))
      ((t : ℂ) • R) := by
    apply Commute.smul_left
    apply Commute.smul_right
    exact Commute.one_left R
  haveI : NormedAlgebra ℚ (E →L[ℂ] E) := NormedAlgebra.restrictScalars ℚ ℂ _
  exact NormedSpace.exp_add_of_commute hcomm

theorem euclidEvol_resolventGen_apply (R : E →L[ℂ] E) (r t : ℝ) (v : E) :
    euclidEvol (resolventGen R r) t v =
      NormedSpace.exp (((-(t * r) : ℝ) : ℂ)) •
        (NormedSpace.exp ((t : ℂ) • R) v) := by
  rw [euclidEvol_resolventGen_eq, ContinuousLinearMap.mul_apply]
  have hscalar : NormedSpace.exp (((-(t * r) : ℝ) : ℂ) • (1 : E →L[ℂ] E))
      (NormedSpace.exp ((t : ℂ) • R) v) =
      NormedSpace.exp (((-(t * r) : ℝ) : ℂ)) •
        (NormedSpace.exp ((t : ℂ) • R) v) := by
    apply exp_apply_eq_smul_of_apply_eq_smul
    simp
  rw [hscalar]

theorem hasSemigroupGap_resolventGen (R : E →L[ℂ] E) (Ω : E) (r c : ℝ)
    (hΩ : R Ω = (r : ℂ) • Ω)
    (hpow : ∀ (n : ℕ) (v : E), ⟪Ω, v⟫_ℂ = 0 →
      ‖(R ^ n) v‖ ≤ c ^ n * ‖v‖) :
    HasSemigroupGap (resolventGen R r) Ω (r - c) := by
  intro t ht v hv
  have hKΩ : resolventGen R r Ω = 0 := by
    unfold resolventGen
    simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.one_apply]
    rw [hΩ, sub_self]
  have hfix : euclidEvol (resolventGen R r) t Ω = Ω :=
    euclidEvol_apply_eq_self_of_map_zero (resolventGen R r) hKΩ t
  have ht0 : 0 ≤ t := ht
  have hbound := norm_exp_smul_apply_le_of_pow_bound (R := R) (c := c) (v := v)
    (fun n => hpow n v hv) ht0
  rw [euclidEvol_resolventGen_apply, norm_smul]
  have hscalar : ‖NormedSpace.exp (((-(t * r) : ℝ) : ℂ))‖ = Real.exp (-(t * r)) := by
    rw [← Complex.exp_eq_exp_ℂ, Complex.norm_exp]
    simp
  calc ‖NormedSpace.exp (((-(t * r) : ℝ) : ℂ))‖ *
        ‖NormedSpace.exp ((t : ℂ) • R) v‖
      ≤ Real.exp (-(t * r)) * (Real.exp (c * t) * ‖v‖) := by
        rw [hscalar]
        exact mul_le_mul_of_nonneg_left hbound (Real.exp_pos _).le
    _ = Real.exp (-(r - c) * t) * ‖v‖ := by
        rw [← mul_assoc, ← Real.exp_add]
        congr 1
        ring

open BookProof.YangMillsK0MassGap BookProof.YangMillsK0ExcitationGap in
/-- **Concrete SU(2) QYM resolvent generator gap**, one part of `M2`/`WR7` (written in
    `BookProof.OSReconstruction`). -/
theorem su2_resolventGen_gap {g : ℝ} (hg : g ≠ 0) :
    let R : L2d (3 * 3) →L[ℂ] L2d (3 * 3) :=
      friedrichsResolvent (ymK0PosSymOp 3 g su2K0Fabc)
    let μ : ℝ := ‖R‖⁻¹ - 1
    ∃ Ω : L2d (3 * 3), ∃ δ > 0,
      ‖Ω‖ = 1 ∧
      R Ω = (‖R‖ : ℂ) • Ω ∧
      HasSemigroupGap (resolventGen R ‖R‖) Ω
        (‖R‖ - 1 / (μ + δ + 1)) := by
  intro R μ
  obtain ⟨ψ, δ, hδ, hnorm, heig, hpow⟩ :=
    BookProof.YangMillsK0MassGap.su2_ymK0Inner_excited_resolvent_iterate_bound
      (g := g) hg
  refine ⟨ψ, δ, hδ, hnorm, ?_, ?_⟩
  · have hnorm_ne : ‖R‖ ≠ 0 :=
      BookProof.YangMillsK0ExcitationGap.su2_ymK0_friedrichsResolvent_norm_ne_zero (g := g)
    have hμ1 : μ + 1 ≠ 0 := by
      have : μ + 1 = ‖R‖⁻¹ := by dsimp [μ]; ring
      rw [this]
      exact inv_ne_zero hnorm_ne
    have h := BookProof.YangMillsK0ExcitationGap.su2_ymK0Inner_eigen_to_resolvent_eigen
      (g := g) (mu := μ) hμ1 ψ (by simpa [R, μ] using heig)
    have hcoef : (1 / (μ + 1) : ℝ) = ‖R‖ := by
      dsimp [μ]
      rw [show (‖R‖⁻¹ - 1) + 1 = ‖R‖⁻¹ by ring]
      rw [one_div, inv_inv]
    rw [hcoef] at h
    exact h
  · have hpow' : ∀ (n : ℕ) (u : L2d (3 * 3)), ⟪ψ, u⟫_ℂ = 0 →
        ‖(R ^ n) u‖ ≤ (1 / (μ + δ + 1)) ^ n * ‖u‖ := by
      intro n u hu
      have h := hpow n u hu
      simpa [R, μ] using h
    exact hasSemigroupGap_resolventGen R ψ ‖R‖ (1 / (μ + δ + 1)) _ hpow'

/-- **Generic OS4 clustering from a resolvent gap**: the bounded generator
`resolventGen R r = r - R` supplies the hypotheses of
`euclidMoment_tendsto_split_gap`. -/
theorem euclidMoment_resolventGen_tendsto_split_gap (R : E →L[ℂ] E) (Ω : E) (r c : ℝ)
    (A : E →L[ℂ] E) (l₁ l₂ : List (ℝ × (E →L[ℂ] E))) (B : E →L[ℂ] E)
    (hΩ : R Ω = (r : ℂ) • Ω) (hΩnorm : ‖Ω‖ = 1)
    (hpow : ∀ (n : ℕ) (v : E), ⟪Ω, v⟫_ℂ = 0 →
      ‖(R ^ n) v‖ ≤ c ^ n * ‖v‖) (hδ : 0 < r - c) :
    Filter.Tendsto
      (fun h : ℝ => euclidMoment (resolventGen R r) Ω A (l₁ ++ (h, B) :: l₂))
      Filter.atTop
      (𝓝 (euclidMoment (resolventGen R r) Ω A l₁ *
        euclidMoment (resolventGen R r) Ω B l₂)) := by
  have hstat : resolventGen R r Ω = 0 := by
    unfold resolventGen
    simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.one_apply]
    rw [hΩ, sub_self]
  have hgap := hasSemigroupGap_resolventGen R Ω r c hΩ hpow
  exact euclidMoment_tendsto_split_gap (resolventGen R r) Ω A l₁ l₂ B (r - c) hδ
    hΩnorm hstat hgap

/-- **Generic OS4 clustering error bound from a resolvent gap**. -/
theorem euclidMoment_resolventGen_split_gap_bound (R : E →L[ℂ] E) (Ω : E) (r c h : ℝ)
    (A : E →L[ℂ] E) (l₁ l₂ : List (ℝ × (E →L[ℂ] E))) (B : E →L[ℂ] E)
    (hΩ : R Ω = (r : ℂ) • Ω) (hΩnorm : ‖Ω‖ = 1)
    (hpow : ∀ (n : ℕ) (v : E), ⟪Ω, v⟫_ℂ = 0 →
      ‖(R ^ n) v‖ ≤ c ^ n * ‖v‖) (hh : 0 ≤ h) :
    ‖euclidMoment (resolventGen R r) Ω A (l₁ ++ (h, B) :: l₂) -
        euclidMoment (resolventGen R r) Ω A l₁ *
          euclidMoment (resolventGen R r) Ω B l₂‖
      ≤ ‖ContinuousLinearMap.adjoint (euclidWord (resolventGen R r) A l₁) Ω‖ *
          (Real.exp (-(r - c) * h) *
            ‖euclidWord (resolventGen R r) B l₂ Ω -
              ⟪Ω, euclidWord (resolventGen R r) B l₂ Ω⟫_ℂ • Ω‖) := by
  have hstat : resolventGen R r Ω = 0 := by
    unfold resolventGen
    simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.one_apply]
    rw [hΩ, sub_self]
  have hgap := hasSemigroupGap_resolventGen R Ω r c hΩ hpow
  exact euclidMoment_split_gap_bound (resolventGen R r) Ω A l₁ l₂ B h (r - c)
    hΩnorm hstat hh hgap

/-- **Concrete SU(2) QYM resolvent generator gap**, one part of `M2`/`WR7` (written in
    `BookProof.OSReconstruction`). -/
theorem su2_resolventGen_gap {g : ℝ} (hg : g ≠ 0) :
    let R : L2d (3 * 3) →L[ℂ] L2d (3 * 3) :=
      friedrichsResolvent (ymK0PosSymOp 3 g su2K0Fabc)
    let μ : ℝ := ‖R‖⁻¹ - 1
    ∃ Ω : L2d (3 * 3), ∃ δ > 0,
      ‖Ω‖ = 1 ∧
      R Ω = (‖R‖ : ℂ) • Ω ∧
      0 < ‖R‖ - 1 / (μ + δ + 1) ∧
      HasSemigroupGap (resolventGen R ‖R‖) Ω
        (‖R‖ - 1 / (μ + δ + 1)) := by
  intro R μ
  obtain ⟨ψ, δ, hδ, hnorm, heig, hpow⟩ :=
    BookProof.YangMillsK0MassGap.su2_ymK0Inner_excited_resolvent_iterate_bound
      (g := g) hg
  have hRval : ‖R‖ = (1 / (μ + 1) : ℝ) := by
    dsimp [μ]
    rw [show (‖R‖⁻¹ - 1) + 1 = ‖R‖⁻¹ by ring]
    rw [one_div, inv_inv]
  have hμpos : 0 < μ := by
    simpa [R, μ] using
      BookProof.YangMillsK0ExcitationGap.su2_ymK0_friedrichs_form_gap_top_pos (g := g) hg
  have hrate : 0 < ‖R‖ - 1 / (μ + δ + 1) := by
    rw [hRval]
    have hlt : 1 / (μ + δ + 1) < 1 / (μ + 1) := by
      rw [one_div_lt_one_div (by positivity) (by positivity)]
      linarith
    linarith
  refine ⟨ψ, δ, hδ, hnorm, ?_, hrate, ?_⟩
  · have hnorm_ne : ‖R‖ ≠ 0 :=
      BookProof.YangMillsK0ExcitationGap.su2_ymK0_friedrichsResolvent_norm_ne_zero (g := g)
    have hμ1 : μ + 1 ≠ 0 := by
      have : μ + 1 = ‖R‖⁻¹ := by dsimp [μ]; ring
      rw [this]
      exact inv_ne_zero hnorm_ne
    have h := BookProof.YangMillsK0ExcitationGap.su2_ymK0Inner_eigen_to_resolvent_eigen
      (g := g) (mu := μ) hμ1 ψ (by simpa [R, μ] using heig)
    have hcoef : (1 / (μ + 1) : ℝ) = ‖R‖ := hRval.symm
    rw [hcoef] at h
    exact h
  · have hpow' : ∀ (n : ℕ) (u : L2d (3 * 3)), ⟪ψ, u⟫_ℂ = 0 →
        ‖(R ^ n) u‖ ≤ (1 / (μ + δ + 1)) ^ n * ‖u‖ := by
      intro n u hu
      have h := hpow n u hu
      simpa [R, μ] using h
    exact hasSemigroupGap_resolventGen R ψ ‖R‖ (1 / (μ + δ + 1)) _ hpow'

/-- **Concrete SU(2) QYM OS4 ordered-word clustering** under the resolvent generator. -/
theorem su2_resolventGen_tendsto_split_gap {g : ℝ} (hg : g ≠ 0) :
    let R : L2d (3 * 3) →L[ℂ] L2d (3 * 3) :=
      friedrichsResolvent (ymK0PosSymOp 3 g su2K0Fabc)
    let μ : ℝ := ‖R‖⁻¹ - 1
    ∃ Ω : L2d (3 * 3), ∃ δ > 0,
      ‖Ω‖ = 1 ∧
      R Ω = (‖R‖ : ℂ) • Ω ∧
      0 < ‖R‖ - 1 / (μ + δ + 1) ∧
      HasSemigroupGap (resolventGen R ‖R‖) Ω
        (‖R‖ - 1 / (μ + δ + 1)) ∧
      ∀ (A : L2d (3 * 3) →L[ℂ] L2d (3 * 3))
        (l₁ l₂ : List (ℝ × (L2d (3 * 3) →L[ℂ] L2d (3 * 3))))
        (B : L2d (3 * 3) →L[ℂ] L2d (3 * 3)),
        Filter.Tendsto
          (fun h : ℝ => euclidMoment (resolventGen R ‖R‖) Ω A (l₁ ++ (h, B) :: l₂))
          Filter.atTop
          (𝓝 (euclidMoment (resolventGen R ‖R‖) Ω A l₁ *
            euclidMoment (resolventGen R ‖R‖) Ω B l₂)) := by
  intro R μ
  obtain ⟨ψ, δ, hδ, hnorm, heig, hpow⟩ :=
    BookProof.YangMillsK0MassGap.su2_ymK0Inner_excited_resolvent_iterate_bound
      (g := g) hg
  have hRval : ‖R‖ = (1 / (μ + 1) : ℝ) := by
    dsimp [μ]
    rw [show (‖R‖⁻¹ - 1) + 1 = ‖R‖⁻¹ by ring]
    rw [one_div, inv_inv]
  have hμpos : 0 < μ := by
    simpa [R, μ] using
      BookProof.YangMillsK0ExcitationGap.su2_ymK0_friedrichs_form_gap_top_pos (g := g) hg
  have hrate : 0 < ‖R‖ - 1 / (μ + δ + 1) := by
    rw [hRval]
    have hlt : 1 / (μ + δ + 1) < 1 / (μ + 1) := by
      rw [one_div_lt_one_div (by positivity) (by positivity)]
      linarith
    linarith
  have hΩ : R ψ = (‖R‖ : ℂ) • ψ := by
    have hnorm_ne : ‖R‖ ≠ 0 :=
      BookProof.YangMillsK0ExcitationGap.su2_ymK0_friedrichsResolvent_norm_ne_zero (g := g)
    have hμ1 : μ + 1 ≠ 0 := by
      have : μ + 1 = ‖R‖⁻¹ := by dsimp [μ]; ring
      rw [this]
      exact inv_ne_zero hnorm_ne
    have h := BookProof.YangMillsK0ExcitationGap.su2_ymK0Inner_eigen_to_resolvent_eigen
      (g := g) (mu := μ) hμ1 ψ (by simpa [R, μ] using heig)
    have hcoef : (1 / (μ + 1) : ℝ) = ‖R‖ := hRval.symm
    rw [hcoef] at h
    exact h
  have hpow' : ∀ (n : ℕ) (u : L2d (3 * 3)), ⟪ψ, u⟫_ℂ = 0 →
      ‖(R ^ n) u‖ ≤ (1 / (μ + δ + 1)) ^ n * ‖u‖ := by
    intro n u hu
    have h := hpow n u hu
    simpa [R, μ] using h
  have hgap := hasSemigroupGap_resolventGen R ψ ‖R‖ (1 / (μ + δ + 1)) hΩ hpow'
  refine ⟨ψ, δ, hδ, hnorm, hΩ, hrate, hgap, ?_⟩
  intro A l₁ l₂ B
  exact euclidMoment_resolventGen_tendsto_split_gap R ψ ‖R‖ (1 / (μ + δ + 1))
    A l₁ l₂ B hΩ hnorm hpow' hrate

end BookProof.OSReconstruction
