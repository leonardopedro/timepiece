import Mathlib
import BookProof.Sm.ChapterSmWeylGaugeSinglet
import BookProof.Sm.ChapterSmBrstGhost
import BookProof.ChapterBrstHarmonicDecomposition

/-!
# Post-Weyl-Gauge All-States Positive-Definite BRST Constraints and `A_μ`-Diagonal Density Matrix

This module formalizes `book.tex`'s complete post-Weyl-gauge Standard Model constraint framework
for **all states** — not just gauge singlets — following `book.tex` lines 1594–1618, 2260,
2329–2387, 2445–2450, 6690–6765, 6893–7118, and 7344–7440:

1. **Part 1 — Infinitesimal 12-generator remnant Gauss algebra** on the direct-Fourier SM core
   `coupledCore (polyGaussCore (d := 43)) (Finset (Fin 96))`:
   - `smBosGenMat` (real antisymmetric block matrix satisfying
     `smWeylBosMat g t = NormedSpace.exp ((-t) • smBosGenMat g)` and closing with
     `smStruct su3Fabc`);
   - `smBosGenPoly` / `smBosGenOp` (skew-symmetric differential generators annihilating
     `smMomPotential P` and commuting with `(smMomContModel P).innerHam`);
   - `smWeylGen1P_closes` / `smWeylFermiGen` (closing on all 96 chiral matter modes with
     `smStruct su3Fabc`);
   - `smCoupledGen` / Hermitian `smCoupledGauss` (closing with `smStruct su3Fabc` and commuting
     with the complete coupled `smMomContFullHam P (smWeylCouplings P Y)`).

2. **Part 2 — Positive-definite ghost-extended Hilbert space & post-Weyl-gauge SM BRST charge:**
   ghosts obey standard positive-definite CAR (`{χ_a, β_b} = δ_{ab}`, zero Krein metric,
   `book.tex` 6942–6958) on `SmBrstSpace := CoupledSpace (CoupledSpace (L2d 43) (Finset (Fin 96)))
   (Finset (Fin 12))`, assembling into `smWeylBrstCharge` with `Ω_SM² = 0`,
   `[Ω_SM, H_W ⊗ 1] = 0`, and ghost degree `+1`.

3. **Part 3 — All-states BRST constraints & operator cohomology at ghost number 0:**
   - positive-definite isometric ghost-vacuum embedding `embedGhostVac` (ghosts drop out);
   - `smWeylBrstClosed_ghostVac_iff_gen_zero`: `Ω_SM (u ⊗ Ω_gh) = 0 ↔ ∀ a, K_a u = 0`;
   - `brst_closed_ghost0_iff_gauge_invariant`: `[Ω_SM, O ⊗ 1] = 0 ↔ ∀ a, [K_a, O] = 0`;
   - `brst_exact_ghost0_eq_constraint_ideal`: `{Ω_SM, ∑ B_a ⊗ β_a} (u ⊗ Ω_gh) =
     (∑ B_a K_a u) ⊗ Ω_gh` (the left constraint ideal on ALL states).

4. **Part 4 — Gauge-invariant quadratic Casimirs & non-singlet charged SM states:**
   `smCasimirSU3`, `smCasimirSU2`, `smCasimirU1`, `smCasimirTotal` commute with all 12 generators,
   are BRST-closed at ghost number 0, and commute with `H_W`; `smCasimirTotal u = 0 ↔ ∀ a, K_a u = 0`.
   Explicit non-singlet charged states `smWeylChargedLepton` (`C_SU3 = 0, C_SU2 = 3/4, C_U1 = 1/4`)
   and `smWeylChargedQuark` (`C_SU3 = 4/3, C_SU2 = 0, C_U1 = 4/9`) lie outside `smWeylInnerSinglet`
   and have non-gauge-invariant rank-1 projectors, contrasting with `smWeylInnerVac` and
   `smWeylInnerNuR` (`C_tot = 0`).

5. **Part 5 — `A_μ`-diagonal density matrix & gauge-orbit `DensityMix` for all states:**
   directly analogous to the `x`-diagonal density matrix (`smTranslationMix`) for the momentum
   constraint (`book.tex` 1594–1618, 2329–2387, 6755–6765):
   - `SmFieldDiagDensity` (non-negative normalized density in the Weyl-gauge field basis `A_i`),
     rotation covariance `smFieldDiagDensity_rot`, invariance of gauge-invariant field observables,
     and exact vanishing of `G_j^a`, `W_j^m`, and `φ_a` expectations under any gauge-invariant
     `A`-diagonal density (`smFieldDiagDensity_invariant_kills_G_W_Phi`);
   - `smWeylGaugeMix` / `smWeylOuterGaugeMix` (`DensityMix` on inner and graded outer spaces),
     orbit invariance and in-in Heisenberg flow preservation of physical observables for ALL states,
     and positive-definite finite-sector BRST quotient norm via
     `BrstHarmonicDecomposition.infDist_eq_norm_harmonicPart`.

## Honest boundary

This closes the post-Weyl-gauge global `SU(3)_C × SU(2)_L × U(1)_Y` BRST constraint formalism on
all states with positive-definite Hilbert spaces and zero Krein metric.  The residual local
non-Abelian Gauss law at `k ≠ 0` remains distinct (`smMomCont_gluon_local_shift_not_comm`,
`smMomCont_weak_local_shift_not_comm`).
-/

namespace BookProof.SmWeylBrstAllStates

open MeasureTheory MvPolynomial Complex Filter Topology Matrix
open BookProof.SmWeylGaugeSinglet
open BookProof.SmBrstGhost
open BookProof.SmCar
open BookProof.SmMomCont
open BookProof.SmMomContFullEsa
open BookProof.SmGradedFockEsa
open BookProof.SmExistenceUniqueness
open BookProof.SmFullMatter
open BookProof.SmGaugeRep
open BookProof.SmHamiltonian
open BookProof.Phi4
open BookProof.HermiteProductCore
open BookProof.QuadraticRotation
open BookProof.YangMillsSUNSymmetry
open BookProof.YangMillsSU3
open BookProof.ChapterGellMann
open BookProof.ChapterParity (gellMann)
open BookProof.BookBrstYangMills (GaugeAlgebra)
open BookProof.SmMatter
open BookProof.SmFullYukawa
open BookProof.YangMillsHermite (momOp coreRepPoly)
open BookProof.BRSTNilpotent
open BookProof.BrstReducedTransfer
open BookProof.BrstHarmonicDecomposition
open BookProof.EsaClosure
open BookProof.StoneBridge
open BookProof.ChapterStoneResolvent
open BookProof.DirectSumEsa
open BookProof.TensorCore
open scoped InnerProductSpace BigOperators Norms.Operator

noncomputable section

set_option maxRecDepth 2000
set_option maxHeartbeats 800000

/-! ## Part 1 — Infinitesimal 12-generator remnant Gauss algebra on `D_core` -/

private theorem pgLp_add {d : ℕ} (p q : MvPolynomial (Fin d) ℂ) :
    pgLp (p + q) = pgLp p + pgLp q := map_add pgMap p q

private theorem pgLp_sub {d : ℕ} (p q : MvPolynomial (Fin d) ℂ) :
    pgLp (p - q) = pgLp p - pgLp q := map_sub pgMap p q

private theorem pgLp_smul {d : ℕ} (c : ℂ) (p : MvPolynomial (Fin d) ℂ) :
    pgLp (c • p) = c • pgLp p := map_smul pgMap c p

private theorem pgLp_sum {d : ℕ} {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial (Fin d) ℂ) :
    pgLp (∑ i ∈ s, f i) = ∑ i ∈ s, pgLp (f i) := map_sum pgMap f s

/-- The `43 × 43` real antisymmetric block matrix generating `smWeylBosMat g t = exp((-t) • M)`. -/
def smBosGenMat (g : Fin 12) : Matrix (Fin 43) (Fin 43) ℝ :=
  fun r c =>
    if hrk : r.val < 3 then 0
    else if hrg : r.val < 27 then
      if hcg : 3 ≤ c.val ∧ c.val < 27 then
        if (r.val - 3) % 3 = (c.val - 3) % 3 then
          if hg : g.val < 8 then
            adMat su3GaugeAlgebra ⟨g.val, hg⟩ ⟨(r.val - 3) / 3, by omega⟩
              ⟨(c.val - 3) / 3, by omega⟩
          else 0
        else 0
      else 0
    else if hrw : r.val < 36 then
      if hcw : 27 ≤ c.val ∧ c.val < 36 then
        if (r.val - 27) % 3 = (c.val - 27) % 3 then
          if hg : 8 ≤ g.val ∧ g.val < 11 then
            adMat su2GaugeAlgebra ⟨g.val - 8, by omega⟩ ⟨(r.val - 27) / 3, by omega⟩
              ⟨(c.val - 27) / 3, by omega⟩
          else 0
        else 0
      else 0
    else if hrb : r.val < 39 then 0
    else
      if hcφ : 39 ≤ c.val then
        if hg : 8 ≤ g.val ∧ g.val < 11 then
          smQuatTgen ⟨g.val - 8, by omega⟩ ⟨r.val - 39, by omega⟩ ⟨c.val - 39, by omega⟩
        else if g.val = 11 then
          -smQuatYgen ⟨r.val - 39, by omega⟩ ⟨c.val - 39, by omega⟩
        else 0
      else 0

theorem smBosGenMat_antisymm (g : Fin 12) : (smBosGenMat g)ᵀ = -smBosGenMat g := by
  ext r c
  change smBosGenMat g c r = -smBosGenMat g r c
  unfold smBosGenMat
  by_cases hcc : c.val < 3 <;> by_cases hcr : r.val < 3
  · simp [hcc, hcr]
  · rw [dif_pos hcc, dif_neg hcr]
    by_cases hrg : r.val < 27
    · simp [hrg, show ¬ (3 ≤ c.val ∧ c.val < 27) by omega]
    · by_cases hrw : r.val < 36
      · simp [hrg, hrw, show ¬ (27 ≤ c.val ∧ c.val < 36) by omega]
      · by_cases hrb : r.val < 39
        · simp [hrg, hrw, hrb]
        · simp [hrg, hrw, hrb, show ¬ 39 ≤ c.val by omega]
  · rw [dif_neg hcc, dif_pos hcr]
    by_cases hcg : c.val < 27
    · simp [hcg, show ¬ (3 ≤ r.val ∧ r.val < 27) by omega]
    · by_cases hcw : c.val < 36
      · simp [hcg, hcw, show ¬ (27 ≤ r.val ∧ r.val < 36) by omega]
      · by_cases hcb : c.val < 39
        · simp [hcg, hcw, hcb]
        · simp [hcg, hcw, hcb, show ¬ 39 ≤ r.val by omega]
  · rw [dif_neg hcc, dif_neg hcr]
    by_cases hcg : c.val < 27 <;> by_cases hrg : r.val < 27
    · rw [dif_pos hcg, dif_pos hrg,
        dif_pos (show 3 ≤ r.val ∧ r.val < 27 from ⟨by omega, hrg⟩),
        dif_pos (show 3 ≤ c.val ∧ c.val < 27 from ⟨by omega, hcg⟩)]
      by_cases hmod : (c.val - 3) % 3 = (r.val - 3) % 3
      · rw [if_pos hmod, if_pos hmod.symm]
        split_ifs with hg
        · exact adMat_antisymm su3GaugeAlgebra ⟨g.val, hg⟩ _ _
        · simp
      · rw [if_neg hmod, if_neg (Ne.symm hmod)]; simp
    · rw [dif_pos hcg, dif_neg hrg]
      simp only [show ¬ (3 ≤ r.val ∧ r.val < 27) by omega]
      by_cases hrw : r.val < 36
      · simp [hrw, show ¬ (27 ≤ c.val ∧ c.val < 36) by omega]
      · by_cases hrb : r.val < 39
        · simp [hrw, hrb]
        · simp [hrw, hrb, show ¬ 39 ≤ c.val by omega]
    · rw [dif_neg hcg, dif_pos hrg]
      simp only [show ¬ (3 ≤ c.val ∧ c.val < 27) by omega]
      by_cases hcw : c.val < 36
      · simp [hcw, show ¬ (27 ≤ r.val ∧ r.val < 36) by omega]
      · by_cases hcb : c.val < 39
        · simp [hcw, hcb]
        · simp [hcw, hcb, show ¬ 39 ≤ r.val by omega]
    · rw [dif_neg hcg, dif_neg hrg]
      by_cases hcw : c.val < 36 <;> by_cases hrw : r.val < 36
      · rw [dif_pos hcw, dif_pos hrw,
          dif_pos (show 27 ≤ r.val ∧ r.val < 36 from ⟨by omega, hrw⟩),
          dif_pos (show 27 ≤ c.val ∧ c.val < 36 from ⟨by omega, hcw⟩)]
        by_cases hmod : (c.val - 27) % 3 = (r.val - 27) % 3
        · rw [if_pos hmod, if_pos hmod.symm]
          split_ifs with hg
          · exact adMat_antisymm su2GaugeAlgebra ⟨g.val - 8, by omega⟩ _ _
          · simp
        · rw [if_neg hmod, if_neg (Ne.symm hmod)]; simp
      · rw [dif_pos hcw, dif_neg hrw]
        simp only [show ¬ (27 ≤ r.val ∧ r.val < 36) by omega]
        by_cases hrb : r.val < 39
        · simp [hrb]
        · simp [hrb, show ¬ 39 ≤ c.val by omega]
      · rw [dif_neg hcw, dif_pos hrw]
        simp only [show ¬ (27 ≤ c.val ∧ c.val < 36) by omega]
        by_cases hcb : c.val < 39
        · simp [hcb]
        · simp [hcb, show ¬ 39 ≤ r.val by omega]
      · rw [dif_neg hcw, dif_neg hrw]
        by_cases hcb : c.val < 39 <;> by_cases hrb : r.val < 39
        · rw [dif_pos hcb, dif_pos hrb]; norm_num
        · rw [dif_pos hcb, dif_neg hrb]; simp [show ¬ 39 ≤ c.val by omega]
        · rw [dif_neg hcb, dif_pos hrb]; simp [show ¬ 39 ≤ r.val by omega]
        · rw [dif_neg hcb, dif_neg hrb,
            dif_pos (show 39 ≤ r.val by omega), dif_pos (show 39 ≤ c.val by omega)]
          by_cases hg : 8 ≤ g.val ∧ g.val < 11
          · rw [dif_pos hg, dif_pos hg]; exact smQuatTgen_antisymm ⟨g.val - 8, by omega⟩ _ _
          · rw [dif_neg hg, dif_neg hg]
            by_cases hy : g.val = 11
            · rw [if_pos hy, if_pos hy, smQuatYgen_antisymm]
            · rw [if_neg hy, if_neg hy, neg_zero]

private theorem adMat_bracket {Nc : ℕ} (G : GaugeAlgebra Nc) (a b : Fin Nc) :
    adMat G a * adMat G b - adMat G b * adMat G a = -∑ c : Fin Nc, G.f a b c • adMat G c := by
  ext p q
  simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.neg_apply, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul, adMat]
  have hj := G.jacobi a b p q
  have h1 : ∀ e : Fin Nc, G.f a b e * G.f e p q = G.f a b e * G.f p q e := fun e => by
    rw [G.cyclic e p q]
  have h2 : ∀ e : Fin Nc, G.f b p e * G.f e a q = -G.f p e b * G.f e q a := fun e => by
    have hc1 : G.f b p e = G.f p e b := by
      -- derived from antisymm in 1st-2nd & 2nd-3rd? Use G.antisymm and G.cyclic
      exact G.cyclic b p e
    have hc2 : G.f e a q = -G.f e q a := by
      rw [G.cyclic e a q, G.antisymm a q e, ← G.cyclic e q a]
    rw [hc1, hc2]; ring
  have h3 : ∀ e : Fin Nc, G.f p a e * G.f e b q = G.f p e a * G.f e q b := fun e => by
    have hc1 : G.f p a e = -G.f p e a := by
      rw [G.cyclic p a e, G.antisymm a e p, ← G.cyclic p e a]
    have hc2 : G.f e b q = -G.f e q b := by
      rw [G.cyclic e b q, G.antisymm b q e, ← G.cyclic e q b]
    rw [hc1, hc2]; ring
  have hsum : ∑ e : Fin Nc,
      (G.f a b e * G.f p q e - G.f p e b * G.f e q a + G.f p e a * G.f e q b) = 0 := by
    rw [← hj]
    exact Finset.sum_congr rfl fun e _ => by
      rw [h1 e, h2 e, h3 e]; ring
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib] at hsum
  linarith

private theorem smBosGenMat_apply_k (g : Fin 12) {r : Fin 43} (hr : r.val < 3) (c : Fin 43) :
    smBosGenMat g r c = 0 := by
  unfold smBosGenMat; exact dif_pos hr

private theorem smBosGenMat_apply_G (g : Fin 12) {r : Fin 43} (hr1 : ¬ r.val < 3) (hr2 : r.val < 27)
    (c : Fin 43) :
    smBosGenMat g r c =
      if hcg : 3 ≤ c.val ∧ c.val < 27 then
        if (r.val - 3) % 3 = (c.val - 3) % 3 then
          if hg : g.val < 8 then
            adMat su3GaugeAlgebra ⟨g.val, hg⟩ ⟨(r.val - 3) / 3, by omega⟩
              ⟨(c.val - 3) / 3, by omega⟩
          else 0
        else 0
      else 0 := by
  unfold smBosGenMat; rw [dif_neg hr1, dif_pos hr2]

private theorem smBosGenMat_apply_W (g : Fin 12) {r : Fin 43} (hr1 : ¬ r.val < 3)
    (hr2 : ¬ r.val < 27) (hr3 : r.val < 36) (c : Fin 43) :
    smBosGenMat g r c =
      if hcw : 27 ≤ c.val ∧ c.val < 36 then
        if (r.val - 27) % 3 = (c.val - 27) % 3 then
          if hg : 8 ≤ g.val ∧ g.val < 11 then
            adMat su2GaugeAlgebra ⟨g.val - 8, by omega⟩ ⟨(r.val - 27) / 3, by omega⟩
              ⟨(c.val - 27) / 3, by omega⟩
          else 0
        else 0
      else 0 := by
  unfold smBosGenMat; rw [dif_neg hr1, dif_neg hr2, dif_pos hr3]

private theorem smBosGenMat_apply_B (g : Fin 12) {r : Fin 43} (hr1 : ¬ r.val < 3)
    (hr2 : ¬ r.val < 27) (hr3 : ¬ r.val < 36) (hr4 : r.val < 39) (c : Fin 43) :
    smBosGenMat g r c = 0 := by
  unfold smBosGenMat; rw [dif_neg hr1, dif_neg hr2, dif_neg hr3, dif_pos hr4]

private theorem smBosGenMat_apply_Phi (g : Fin 12) {r : Fin 43} (hr1 : ¬ r.val < 3)
    (hr2 : ¬ r.val < 27) (hr3 : ¬ r.val < 36) (hr4 : ¬ r.val < 39) (c : Fin 43) :
    smBosGenMat g r c =
      if hcφ : 39 ≤ c.val then
        if hg : 8 ≤ g.val ∧ g.val < 11 then
          smQuatTgen ⟨g.val - 8, by omega⟩ ⟨r.val - 39, by omega⟩ ⟨c.val - 39, by omega⟩
        else if g.val = 11 then
          -smQuatYgen ⟨r.val - 39, by omega⟩ ⟨c.val - 39, by omega⟩
        else 0
      else 0 := by
  unfold smBosGenMat; rw [dif_neg hr1, dif_neg hr2, dif_neg hr3, dif_neg hr4]

private theorem adMat_congr {Nc : ℕ} (G : GaugeAlgebra Nc) {g₁ g₂ b₁ b₂ c₁ c₂ : Fin Nc}
    (hg : g₁ = g₂) (hb : b₁ = b₂) (hc : c₁ = c₂) :
    adMat G g₁ b₁ c₁ = adMat G g₂ b₂ c₂ := by
  subst hg; subst hb; subst hc; rfl

private theorem smBosGenMat_block_mul (g₁ g₂ : Fin 12) (r c : Fin 43) :
    (smBosGenMat g₁ * smBosGenMat g₂) r c =
      if hrk : r.val < 3 then 0
      else if hrg : r.val < 27 then
        if hcg : 3 ≤ c.val ∧ c.val < 27 then
          if (r.val - 3) % 3 = (c.val - 3) % 3 then
            if h1 : g₁.val < 8 then
              if h2 : g₂.val < 8 then
                (adMat su3GaugeAlgebra ⟨g₁.val, h1⟩ * adMat su3GaugeAlgebra ⟨g₂.val, h2⟩)
                  ⟨(r.val - 3) / 3, by omega⟩ ⟨(c.val - 3) / 3, by omega⟩
              else 0
            else 0
          else 0
        else 0
      else if hrw : r.val < 36 then
        if hcw : 27 ≤ c.val ∧ c.val < 36 then
          if (r.val - 27) % 3 = (c.val - 27) % 3 then
            if h1 : 8 ≤ g₁.val ∧ g₁.val < 11 then
              if h2 : 8 ≤ g₂.val ∧ g₂.val < 11 then
                (adMat su2GaugeAlgebra ⟨g₁.val - 8, by omega⟩ *
                    adMat su2GaugeAlgebra ⟨g₂.val - 8, by omega⟩)
                  ⟨(r.val - 27) / 3, by omega⟩ ⟨(c.val - 27) / 3, by omega⟩
              else 0
            else 0
          else 0
        else 0
      else if hrb : r.val < 39 then 0
      else
        if hcφ : 39 ≤ c.val then
          let A₁ : Matrix (Fin 4) (Fin 4) ℝ :=
            if h : 8 ≤ g₁.val ∧ g₁.val < 11 then Matrix.of (smQuatTgen ⟨g₁.val - 8, by omega⟩)
            else if g₁.val = 11 then -Matrix.of smQuatYgen else 0
          let A₂ : Matrix (Fin 4) (Fin 4) ℝ :=
            if h : 8 ≤ g₂.val ∧ g₂.val < 11 then Matrix.of (smQuatTgen ⟨g₂.val - 8, by omega⟩)
            else if g₂.val = 11 then -Matrix.of smQuatYgen else 0
          (A₁ * A₂) ⟨r.val - 39, by omega⟩ ⟨c.val - 39, by omega⟩
        else 0 := by
  rw [Matrix.mul_apply]
  by_cases hrk : r.val < 3
  · rw [dif_pos hrk]
    exact Finset.sum_eq_zero fun k _ => by rw [smBosGenMat_apply_k g₁ hrk, zero_mul]
  · rw [dif_neg hrk]
    by_cases hrg : r.val < 27
    · rw [dif_pos hrg]
      by_cases hcg : 3 ≤ c.val ∧ c.val < 27
      · rw [dif_pos hcg]
        by_cases hmod : (r.val - 3) % 3 = (c.val - 3) % 3
        · rw [if_pos hmod]
          by_cases h1 : g₁.val < 8
          · rw [dif_pos h1]
            by_cases h2 : g₂.val < 8
            · rw [dif_pos h2]
              let emb : Fin 8 → Fin 43 := fun b => ⟨3 + 3 * b.val + (r.val - 3) % 3, by omega⟩
              have hinj : Function.Injective emb := fun a b h =>
                Fin.ext (by have := congrArg Fin.val h; dsimp [emb] at this; omega)
              rw [Matrix.mul_apply, ← Finset.sum_subset (s₁ := Finset.univ.image emb) (Finset.subset_univ _)]
              · rw [Finset.sum_image (fun a _ b _ h => hinj h)]
                refine Finset.sum_congr rfl fun b _ => ?_
                have hk1 : ¬ (emb b).val < 3 := by dsimp [emb]; omega
                have hk2 : (emb b).val < 27 := by dsimp [emb]; omega
                rw [smBosGenMat_apply_G g₁ hrk hrg (emb b),
                  smBosGenMat_apply_G g₂ hk1 hk2 c,
                  dif_pos (show 3 ≤ (emb b).val ∧ (emb b).val < 27 from ⟨by omega, hk2⟩),
                  if_pos (show (r.val - 3) % 3 = ((emb b).val - 3) % 3 by dsimp [emb]; omega),
                  dif_pos h1, dif_pos hcg,
                  if_pos (show ((emb b).val - 3) % 3 = (c.val - 3) % 3 by dsimp [emb]; omega),
                  dif_pos h2]
                congr 1
                · exact adMat_congr su3GaugeAlgebra rfl rfl (Fin.ext (by dsimp [emb]; omega))
                · exact adMat_congr su3GaugeAlgebra rfl (Fin.ext (by dsimp [emb]; omega)) rfl
              · intro k _ hk
                rw [smBosGenMat_apply_G g₁ hrk hrg k]
                by_cases hk1 : 3 ≤ k.val ∧ k.val < 27
                · rw [dif_pos hk1]
                  by_cases hmk : (r.val - 3) % 3 = (k.val - 3) % 3
                  · exfalso; apply hk; refine Finset.mem_image.mpr ⟨⟨(k.val - 3) / 3, by omega⟩,
                      Finset.mem_univ _, Fin.ext (by dsimp [emb]; omega)⟩
                  · rw [if_neg hmk, zero_mul]
                · rw [dif_neg hk1, zero_mul]
            · rw [dif_neg h2]
              refine Finset.sum_eq_zero fun k _ => ?_
              rw [smBosGenMat_apply_G g₁ hrk hrg k]
              by_cases hk1 : 3 ≤ k.val ∧ k.val < 27
              · rw [dif_pos hk1, smBosGenMat_apply_G g₂ (by omega) hk1.2 c, dif_pos hcg]
                by_cases hmk : (k.val - 3) % 3 = (c.val - 3) % 3
                · rw [if_pos hmk, dif_neg h2, mul_zero]
                · rw [if_neg hmk, mul_zero]
              · rw [dif_neg hk1, zero_mul]
          · rw [dif_neg h1]
            refine Finset.sum_eq_zero fun k _ => ?_
            rw [smBosGenMat_apply_G g₁ hrk hrg k]
            by_cases hk1 : 3 ≤ k.val ∧ k.val < 27
            · rw [dif_pos hk1]
              by_cases hmk : (r.val - 3) % 3 = (k.val - 3) % 3
              · rw [if_pos hmk, dif_neg h1, zero_mul]
              · rw [if_neg hmk, zero_mul]
            · rw [dif_neg hk1, zero_mul]
        · rw [if_neg hmod]
          refine Finset.sum_eq_zero fun k _ => ?_
          rw [smBosGenMat_apply_G g₁ hrk hrg k]
          by_cases hk1 : 3 ≤ k.val ∧ k.val < 27
          · rw [dif_pos hk1]
            by_cases hmk : (r.val - 3) % 3 = (k.val - 3) % 3
            · rw [smBosGenMat_apply_G g₂ (by omega) hk1.2 c, dif_pos hcg,
                if_neg (fun h => hmod (hmk.trans h)), mul_zero]
            · rw [if_neg hmk, zero_mul]
          · rw [dif_neg hk1, zero_mul]
      · rw [dif_neg hcg]
        refine Finset.sum_eq_zero fun k _ => ?_
        rw [smBosGenMat_apply_G g₁ hrk hrg k]
        by_cases hk1 : 3 ≤ k.val ∧ k.val < 27
        · rw [dif_pos hk1, smBosGenMat_apply_G g₂ (by omega) hk1.2 c, dif_neg hcg, mul_zero]
        · rw [dif_neg hk1, zero_mul]
    · rw [dif_neg hrg]
      by_cases hrw : r.val < 36
      · rw [dif_pos hrw]
        by_cases hcw : 27 ≤ c.val ∧ c.val < 36
        · rw [dif_pos hcw]
          by_cases hmodw : (r.val - 27) % 3 = (c.val - 27) % 3
          · rw [if_pos hmodw]
            by_cases h1w : 8 ≤ g₁.val ∧ g₁.val < 11
            · rw [dif_pos h1w]
              by_cases h2w : 8 ≤ g₂.val ∧ g₂.val < 11
              · rw [dif_pos h2w]
                let emb : Fin 3 → Fin 43 := fun b => ⟨27 + 3 * b.val + (r.val - 27) % 3, by omega⟩
                have hinj : Function.Injective emb := fun a b h =>
                  Fin.ext (by have := congrArg Fin.val h; dsimp [emb] at this; omega)
                rw [Matrix.mul_apply, ← Finset.sum_subset (s₁ := Finset.univ.image emb) (Finset.subset_univ _)]
                · rw [Finset.sum_image (fun a _ b _ h => hinj h)]
                  refine Finset.sum_congr rfl fun b _ => ?_
                  have hk1 : ¬ (emb b).val < 3 := by dsimp [emb]; omega
                  have hk2 : ¬ (emb b).val < 27 := by dsimp [emb]; omega
                  have hk3 : (emb b).val < 36 := by dsimp [emb]; omega
                  rw [smBosGenMat_apply_W g₁ hrk hrg hrw (emb b),
                    smBosGenMat_apply_W g₂ hk1 hk2 hk3 c,
                    dif_pos (show 27 ≤ (emb b).val ∧ (emb b).val < 36 from ⟨by omega, hk3⟩),
                    if_pos (show (r.val - 27) % 3 = ((emb b).val - 27) % 3 by dsimp [emb]; omega),
                    dif_pos h1w, dif_pos hcw,
                    if_pos (show ((emb b).val - 27) % 3 = (c.val - 27) % 3 by dsimp [emb]; omega),
                    dif_pos h2w]
                  congr 1
                  · exact adMat_congr su2GaugeAlgebra rfl rfl (Fin.ext (by dsimp [emb]; omega))
                  · exact adMat_congr su2GaugeAlgebra rfl (Fin.ext (by dsimp [emb]; omega)) rfl
                · intro k _ hk
                  rw [smBosGenMat_apply_W g₁ hrk hrg hrw k]
                  by_cases hk1 : 27 ≤ k.val ∧ k.val < 36
                  · rw [dif_pos hk1]
                    by_cases hmk : (r.val - 27) % 3 = (k.val - 27) % 3
                    · exfalso; apply hk; refine Finset.mem_image.mpr ⟨⟨(k.val - 27) / 3, by omega⟩,
                        Finset.mem_univ _, Fin.ext (by dsimp [emb]; omega)⟩
                    · rw [if_neg hmk, zero_mul]
                  · rw [dif_neg hk1, zero_mul]
              · rw [dif_neg h2w]
                refine Finset.sum_eq_zero fun k _ => ?_
                rw [smBosGenMat_apply_W g₁ hrk hrg hrw k]
                by_cases hk1 : 27 ≤ k.val ∧ k.val < 36
                · rw [dif_pos hk1, smBosGenMat_apply_W g₂ (by omega) (by omega) hk1.2 c, dif_pos hcw]
                  by_cases hmk : (k.val - 27) % 3 = (c.val - 27) % 3
                  · rw [if_pos hmk, dif_neg h2w, mul_zero]
                  · rw [if_neg hmk, mul_zero]
                · rw [dif_neg hk1, zero_mul]
            · rw [dif_neg h1w]
              refine Finset.sum_eq_zero fun k _ => ?_
              rw [smBosGenMat_apply_W g₁ hrk hrg hrw k]
              by_cases hk1 : 27 ≤ k.val ∧ k.val < 36
              · rw [dif_pos hk1]
                by_cases hmk : (r.val - 27) % 3 = (k.val - 27) % 3
                · rw [if_pos hmk, dif_neg h1w, zero_mul]
                · rw [if_neg hmk, zero_mul]
              · rw [dif_neg hk1, zero_mul]
          · rw [if_neg hmodw]
            refine Finset.sum_eq_zero fun k _ => ?_
            rw [smBosGenMat_apply_W g₁ hrk hrg hrw k]
            by_cases hk1 : 27 ≤ k.val ∧ k.val < 36
            · rw [dif_pos hk1]
              by_cases hmk : (r.val - 27) % 3 = (k.val - 27) % 3
              · rw [smBosGenMat_apply_W g₂ (by omega) (by omega) hk1.2 c, dif_pos hcw,
                  if_neg (fun h => hmodw (hmk.trans h)), mul_zero]
              · rw [if_neg hmk, zero_mul]
            · rw [dif_neg hk1, zero_mul]
        · rw [dif_neg hcw]
          refine Finset.sum_eq_zero fun k _ => ?_
          rw [smBosGenMat_apply_W g₁ hrk hrg hrw k]
          by_cases hk1 : 27 ≤ k.val ∧ k.val < 36
          · rw [dif_pos hk1, smBosGenMat_apply_W g₂ (by omega) (by omega) hk1.2 c,
              dif_neg hcw, mul_zero]
          · rw [dif_neg hk1, zero_mul]
      · rw [dif_neg hrw]
        by_cases hrb : r.val < 39
        · rw [dif_pos hrb]
          exact Finset.sum_eq_zero fun k _ => by
            rw [smBosGenMat_apply_B g₁ hrk hrg hrw hrb k, zero_mul]
        · rw [dif_neg hrb]
          by_cases hcφ : 39 ≤ c.val
          · rw [dif_pos hcφ]
            let emb : Fin 4 → Fin 43 := fun b => ⟨39 + b.val, by omega⟩
            have hinj : Function.Injective emb := fun a b h =>
              Fin.ext (by have := congrArg Fin.val h; dsimp [emb] at this; omega)
            rw [Matrix.mul_apply, ← Finset.sum_subset (s₁ := Finset.univ.image emb) (Finset.subset_univ _)]
            · rw [Finset.sum_image (fun a _ b _ h => hinj h)]
              refine Finset.sum_congr rfl fun b _ => ?_
              have hk1 : ¬ (emb b).val < 3 := by dsimp [emb]; omega
              have hk2 : ¬ (emb b).val < 27 := by dsimp [emb]; omega
              have hk3 : ¬ (emb b).val < 36 := by dsimp [emb]; omega
              have hk4 : ¬ (emb b).val < 39 := by dsimp [emb]; omega
              have hkm : (emb b).val - 39 = b.val := by dsimp [emb]; omega
              rw [smBosGenMat_apply_Phi g₁ hrk hrg hrw hrb (emb b),
                smBosGenMat_apply_Phi g₂ hk1 hk2 hk3 hk4 c,
                dif_pos (show 39 ≤ (emb b).val by omega), dif_pos hcφ]
              congr 1
              · by_cases h1 : 8 ≤ g₁.val ∧ g₁.val < 11
                · rw [dif_pos h1, dif_pos h1]; simp [Matrix.of_apply, hkm]
                · rw [dif_neg h1, dif_neg h1]
                  by_cases hy : g₁.val = 11
                  · rw [if_pos hy, if_pos hy]; simp [Matrix.of_apply, hkm]
                  · rw [if_neg hy, if_neg hy]; simp
              · by_cases h2 : 8 ≤ g₂.val ∧ g₂.val < 11
                · rw [dif_pos h2, dif_pos h2]; simp [Matrix.of_apply, hkm]
                · rw [dif_neg h2, dif_neg h2]
                  by_cases hy : g₂.val = 11
                  · rw [if_pos hy, if_pos hy]; simp [Matrix.of_apply, hkm]
                  · rw [if_neg hy, if_neg hy]; simp
            · intro k _ hk
              rw [smBosGenMat_apply_Phi g₁ hrk hrg hrw hrb k]
              by_cases hkφ : 39 ≤ k.val
              · exfalso; apply hk; refine Finset.mem_image.mpr ⟨⟨k.val - 39, by omega⟩,
                  Finset.mem_univ _, Fin.ext (by dsimp [emb]; omega)⟩
              · rw [dif_neg hkφ, zero_mul]
          · rw [dif_neg hcφ]
            refine Finset.sum_eq_zero fun k _ => ?_
            rw [smBosGenMat_apply_Phi g₁ hrk hrg hrw hrb k]
            by_cases hkφ : 39 ≤ k.val
            · rw [dif_pos hkφ, smBosGenMat_apply_Phi g₂ (by omega) (by omega) (by omega) (by omega) c,
                dif_neg hcφ, mul_zero]
            · rw [dif_neg hkφ, zero_mul]

/-- **The 12 bosonic generators close with `smStruct su3Fabc`.** -/
theorem smBosGenMat_bracket (a b : Fin 12) :
    smBosGenMat a * smBosGenMat b - smBosGenMat b * smBosGenMat a =
      -∑ c : Fin 12, smStruct su3Fabc a b c • smBosGenMat c := by
  have hstruct_zero : ∀ (r c : Fin 43),
      (∀ d : Fin 12, smStruct su3Fabc a b d = 0 ∨ smBosGenMat d r c = 0) →
      (0 : ℝ) - 0 = -∑ d : Fin 12, smStruct su3Fabc a b d * smBosGenMat d r c := fun r c h => by
    rw [sub_self]; symm; refine neg_eq_zero.mpr (Finset.sum_eq_zero fun d _ => ?_)
    rcases h d with hz | hz <;> simp [hz]
  have hsm_G : ∀ d : Fin 12, ¬ d.val < 8 → smStruct su3Fabc a b d = 0 ∨ (∀ r c, ¬ r.val < 3 → r.val < 27 → smBosGenMat d r c = 0) :=
    fun d hd => Or.inr fun r c hr1 hr2 => by
      rw [smBosGenMat_apply_G d hr1 hr2 c]; split_ifs <;> simp [hd]
  have hidx_su3 : ∀ (x : Fin 12) (hx : x.val < 8),
      smIdxEquiv x = Sum.inl ⟨x.val, hx⟩ := by
    intro x hx
    exact Equiv.apply_eq_iff_eq_symm_apply.mpr <| Fin.ext <| by
      simp [smIdxEquiv, finSumFinEquiv_apply_left]
  have hidx_su2 : ∀ (x : Fin 12) (hx : 8 ≤ x.val ∧ x.val < 11),
      smIdxEquiv x = Sum.inr (Sum.inl ⟨x.val - 8, by omega⟩) := by
    intro x hx
    exact Equiv.apply_eq_iff_eq_symm_apply.mpr <| Fin.ext <| by
      simp [smIdxEquiv, finSumFinEquiv_apply_right, finSumFinEquiv_apply_left]; omega
  have hidx_u1 : ∀ (x : Fin 12) (hx : x.val = 11),
      smIdxEquiv x = Sum.inr (Sum.inr ⟨0, by omega⟩) := by
    intro x hx
    exact Equiv.apply_eq_iff_eq_symm_apply.mpr <| Fin.ext <| by
      simp [smIdxEquiv, finSumFinEquiv_apply_right]; omega
  have hsm_su3 : ∀ (x y z : Fin 12) (hx : x.val < 8) (hy : y.val < 8) (hz : z.val < 8),
      smStruct su3Fabc x y z = su3Fabc ⟨x.val, hx⟩ ⟨y.val, hy⟩ ⟨z.val, hz⟩ := by
    intro x y z hx hy hz
    simp [smStruct, hidx_su3 x hx, hidx_su3 y hy, hidx_su3 z hz, BookProof.SmBrstGhost.sumStruct]
  have hsm_su3_zero : ∀ (x y z : Fin 12), (¬ (x.val < 8 ∧ y.val < 8 ∧ z.val < 8)) →
      (x.val < 8 ∨ y.val < 8 ∨ z.val < 8) → smStruct su3Fabc x y z = 0 := by
    intro x y z hnot hor
    have hcase : ∀ w : Fin 12, (w.val < 8 ∧ ∃ v, smIdxEquiv w = Sum.inl v) ∨
        (¬ w.val < 8 ∧ ∃ v, smIdxEquiv w = Sum.inr v) := fun w => by
      by_cases hw : w.val < 8
      · exact Or.inl ⟨hw, _, hidx_su3 w hw⟩
      · by_cases hw2 : w.val < 11
        · exact Or.inr ⟨hw, _, hidx_su2 w ⟨by omega, hw2⟩⟩
        · exact Or.inr ⟨hw, _, hidx_u1 w (by omega)⟩
    rcases hcase x with ⟨hx, vx, hvx⟩ | ⟨hx, vx, hvx⟩ <;>
    rcases hcase y with ⟨hy, vy, hvy⟩ | ⟨hy, vy, hvy⟩ <;>
    rcases hcase z with ⟨hz, vz, hvz⟩ | ⟨hz, vz, hvz⟩ <;>
    try (exfalso; exact hnot ⟨hx, hy, hz⟩)
    all_goals try (exfalso; omega)
    all_goals simp [smStruct, hvx, hvy, hvz, BookProof.SmBrstGhost.sumStruct]
  have hsm_su2 : ∀ (x y z : Fin 12) (hx : 8 ≤ x.val ∧ x.val < 11)
      (hy : 8 ≤ y.val ∧ y.val < 11) (hz : 8 ≤ z.val ∧ z.val < 11),
      smStruct su3Fabc x y z =
        su2Struct ⟨x.val - 8, by omega⟩ ⟨y.val - 8, by omega⟩ ⟨z.val - 8, by omega⟩ := by
    intro x y z hx hy hz
    simp [smStruct, hidx_su2 x hx, hidx_su2 y hy, hidx_su2 z hz, BookProof.SmBrstGhost.sumStruct]
  have hsm_su2_zero : ∀ (x y z : Fin 12),
      ¬ ((8 ≤ x.val ∧ x.val < 11) ∧ (8 ≤ y.val ∧ y.val < 11) ∧ (8 ≤ z.val ∧ z.val < 11)) →
      ((8 ≤ x.val ∧ x.val < 11) ∨ (8 ≤ y.val ∧ y.val < 11) ∨ (8 ≤ z.val ∧ z.val < 11)) →
      smStruct su3Fabc x y z = 0 := by
    intro x y z hnot hor
    have hcase : ∀ w : Fin 12,
        (w.val < 8 ∧ ∃ v, smIdxEquiv w = Sum.inl v) ∨
        ((8 ≤ w.val ∧ w.val < 11) ∧ ∃ v, smIdxEquiv w = Sum.inr (Sum.inl v)) ∨
        (w.val = 11 ∧ ∃ v, smIdxEquiv w = Sum.inr (Sum.inr v)) := fun w => by
      by_cases hw : w.val < 8
      · exact Or.inl ⟨hw, _, hidx_su3 w hw⟩
      · by_cases hw2 : w.val < 11
        · exact Or.inr (Or.inl ⟨⟨by omega, hw2⟩, _, hidx_su2 w ⟨by omega, hw2⟩⟩)
        · exact Or.inr (Or.inr ⟨by omega, _, hidx_u1 w (by omega)⟩)
    rcases hcase x with ⟨hx, vx, hvx⟩ | ⟨hx, vx, hvx⟩ | ⟨hx, vx, hvx⟩ <;>
    rcases hcase y with ⟨hy, vy, hvy⟩ | ⟨hy, vy, hvy⟩ | ⟨hy, vy, hvy⟩ <;>
    rcases hcase z with ⟨hz, vz, hvz⟩ | ⟨hz, vz, hvz⟩ | ⟨hz, vz, hvz⟩ <;>
    try (exfalso; exact hnot ⟨hx, hy, hz⟩)
    all_goals try (exfalso; omega)
    all_goals simp [smStruct, hvx, hvy, hvz, BookProof.SmBrstGhost.sumStruct]
  ext r c
  simp only [Matrix.sub_apply, Matrix.neg_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [smBosGenMat_block_mul a b r c, smBosGenMat_block_mul b a r c]
  by_cases hrk : r.val < 3
  · rw [dif_pos hrk, dif_pos hrk]; exact hstruct_zero r c fun d => Or.inr (smBosGenMat_apply_k d hrk c)
  · rw [dif_neg hrk, dif_neg hrk]
    by_cases hrg : r.val < 27
    · rw [dif_pos hrg, dif_pos hrg]
      by_cases hcg : 3 ≤ c.val ∧ c.val < 27
      · rw [dif_pos hcg, dif_pos hcg]
        by_cases hmod : (r.val - 3) % 3 = (c.val - 3) % 3
        · rw [if_pos hmod, if_pos hmod]
          by_cases ha : a.val < 8 <;> by_cases hb : b.val < 8
          · rw [dif_pos ha, dif_pos hb, dif_pos hb, dif_pos ha]
            have h := congrFun (congrFun (adMat_bracket su3GaugeAlgebra ⟨a.val, ha⟩ ⟨b.val, hb⟩)
              ⟨(r.val - 3) / 3, by omega⟩) ⟨(c.val - 3) / 3, by omega⟩
            simp only [Matrix.sub_apply, Matrix.neg_apply, Matrix.sum_apply, Matrix.smul_apply,
              smul_eq_mul] at h
            rw [h]; congr 1
            let emb : Fin 8 → Fin 12 := fun d => ⟨d.val, by omega⟩
            rw [← Finset.sum_subset (s₁ := Finset.univ.image emb) (Finset.subset_univ _)]
            · rw [Finset.sum_image (g := emb) (f := fun d => smStruct su3Fabc a b d * smBosGenMat d r c)
                  (fun x _ y _ hxy => Fin.ext (by have := congrArg Fin.val hxy; dsimp [emb] at this; exact this))]
              refine Finset.sum_congr rfl fun d _ => ?_
              have hs : smStruct su3Fabc a b (emb d) = su3Fabc ⟨a.val, ha⟩ ⟨b.val, hb⟩ d :=
                hsm_su3 a b (emb d) ha hb d.isLt
              rw [smBosGenMat_apply_G (emb d) hrk hrg c, dif_pos hcg, if_pos hmod,
                dif_pos (show (emb d).val < 8 from d.isLt), hs]
              rfl
            · intro d _ hd
              have hge : ¬ d.val < 8 := fun hlt =>
                hd (Finset.mem_image.mpr ⟨⟨d.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
              rw [smBosGenMat_apply_G d hrk hrg c, dif_pos hcg, if_pos hmod, dif_neg hge, mul_zero]
          · rw [dif_pos ha, dif_neg hb, dif_neg hb]
            exact hstruct_zero r c fun d => Or.inl (hsm_su3_zero a b d (by rintro ⟨_, h, _⟩; exact hb h) (Or.inl ha))
          · rw [dif_neg ha, dif_pos hb, dif_neg ha]
            exact hstruct_zero r c fun d => Or.inl (hsm_su3_zero a b d (by rintro ⟨h, _, _⟩; exact ha h) (Or.inr (Or.inl hb)))
          · rw [dif_neg ha, dif_neg hb]
            exact hstruct_zero r c fun d => by
              by_cases hd : d.val < 8
              · exact Or.inl (hsm_su3_zero a b d (by rintro ⟨h, _, _⟩; exact ha h) (Or.inr (Or.inr hd)))
              · exact Or.inr (by rw [smBosGenMat_apply_G d hrk hrg c, dif_pos hcg, if_pos hmod, dif_neg hd])
        · rw [if_neg hmod, if_neg hmod]
          exact hstruct_zero r c fun d => Or.inr (by rw [smBosGenMat_apply_G d hrk hrg c, dif_pos hcg, if_neg hmod])
      · rw [dif_neg hcg, dif_neg hcg]
        exact hstruct_zero r c fun d => Or.inr (by rw [smBosGenMat_apply_G d hrk hrg c, dif_neg hcg])
    · rw [dif_neg hrg, dif_neg hrg]
      by_cases hrw : r.val < 36
      · rw [dif_pos hrw, dif_pos hrw]
        by_cases hcw : 27 ≤ c.val ∧ c.val < 36
        · rw [dif_pos hcw, dif_pos hcw]
          by_cases hmodw : (r.val - 27) % 3 = (c.val - 27) % 3
          · rw [if_pos hmodw, if_pos hmodw]
            by_cases haw : 8 ≤ a.val ∧ a.val < 11 <;> by_cases hbw : 8 ≤ b.val ∧ b.val < 11
            · rw [dif_pos haw, dif_pos hbw, dif_pos hbw, dif_pos haw]
              have h := congrFun (congrFun (adMat_bracket su2GaugeAlgebra ⟨a.val - 8, by omega⟩
                ⟨b.val - 8, by omega⟩) ⟨(r.val - 27) / 3, by omega⟩) ⟨(c.val - 27) / 3, by omega⟩
              simp only [Matrix.sub_apply, Matrix.neg_apply, Matrix.sum_apply, Matrix.smul_apply,
                smul_eq_mul] at h
              rw [h]; congr 1
              let emb : Fin 3 → Fin 12 := fun d => ⟨8 + d.val, by omega⟩
              rw [← Finset.sum_subset (s₁ := Finset.univ.image emb) (Finset.subset_univ _)]
              · rw [Finset.sum_image (g := emb) (f := fun d => smStruct su3Fabc a b d * smBosGenMat d r c)
                  (fun x _ y _ hxy => Fin.ext (by have := congrArg Fin.val hxy; dsimp [emb] at this; omega))]
                refine Finset.sum_congr rfl fun d _ => ?_
                have hd : 8 ≤ (emb d).val ∧ (emb d).val < 11 := by dsimp [emb]; omega
                have hs : smStruct su3Fabc a b (emb d) =
                    su2Struct ⟨a.val - 8, by omega⟩ ⟨b.val - 8, by omega⟩ d := by
                  rw [hsm_su2 a b (emb d) haw hbw hd]; congr 1; exact Fin.ext (by dsimp [emb]; omega)
                rw [smBosGenMat_apply_W (emb d) hrk hrg hrw c, dif_pos hcw, if_pos hmodw,
                  dif_pos hd, hs]
                congr 1; exact adMat_congr su2GaugeAlgebra (Fin.ext (by dsimp [emb]; omega)) rfl rfl
              · intro d _ hd
                have hnot : ¬ (8 ≤ d.val ∧ d.val < 11) := fun hok =>
                  hd (Finset.mem_image.mpr ⟨⟨d.val - 8, by omega⟩, Finset.mem_univ _,
                    Fin.ext (by dsimp [emb]; omega)⟩)
                rw [smBosGenMat_apply_W d hrk hrg hrw c, dif_pos hcw, if_pos hmodw, dif_neg hnot, mul_zero]
            · rw [dif_pos haw, dif_neg hbw, dif_neg hbw]
              exact hstruct_zero r c fun d => Or.inl (hsm_su2_zero a b d (by rintro ⟨_, h, _⟩; exact hbw h) (Or.inl haw))
            · rw [dif_neg haw, dif_pos hbw, dif_neg haw]
              exact hstruct_zero r c fun d => Or.inl (hsm_su2_zero a b d (by rintro ⟨h, _, _⟩; exact haw h) (Or.inr (Or.inl hbw)))
            · rw [dif_neg haw, dif_neg hbw]
              exact hstruct_zero r c fun d => by
                by_cases hd : 8 ≤ d.val ∧ d.val < 11
                · exact Or.inl (hsm_su2_zero a b d (by rintro ⟨h, _, _⟩; exact haw h) (Or.inr (Or.inr hd)))
                · exact Or.inr (by rw [smBosGenMat_apply_W d hrk hrg hrw c, dif_pos hcw, if_pos hmodw, dif_neg hd])
          · rw [if_neg hmodw, if_neg hmodw]
            exact hstruct_zero r c fun d => Or.inr (by rw [smBosGenMat_apply_W d hrk hrg hrw c, dif_pos hcw, if_neg hmodw])
        · rw [dif_neg hcw, dif_neg hcw]
          exact hstruct_zero r c fun d => Or.inr (by rw [smBosGenMat_apply_W d hrk hrg hrw c, dif_neg hcw])
      · rw [dif_neg hrw, dif_neg hrw]
        by_cases hrb : r.val < 39
        · rw [dif_pos hrb, dif_pos hrb]
          exact hstruct_zero r c fun d => Or.inr (smBosGenMat_apply_B d hrk hrg hrw hrb c)
        · rw [dif_neg hrb, dif_neg hrb]
          by_cases hcφ : 39 ≤ c.val
          · rw [dif_pos hcφ, dif_pos hcφ]
            have hzero_phi : ∀ (g : Fin 12), ¬ (8 ≤ g.val ∧ g.val < 11) → g.val ≠ 11 →
                (if h : 8 ≤ g.val ∧ g.val < 11 then Matrix.of (smQuatTgen ⟨g.val - 8, by omega⟩)
                 else if g.val = 11 then -Matrix.of smQuatYgen else 0) = (0 : Matrix (Fin 4) (Fin 4) ℝ) :=
              fun g h1 h2 => by rw [dif_neg h1, if_neg h2]
            have hsu2_phi : ∀ (g : Fin 12) (hg : 8 ≤ g.val ∧ g.val < 11),
                (if h : 8 ≤ g.val ∧ g.val < 11 then Matrix.of (smQuatTgen ⟨g.val - 8, by omega⟩)
                 else if g.val = 11 then -Matrix.of smQuatYgen else 0) =
                Matrix.of (smQuatTgen ⟨g.val - 8, by omega⟩) :=
              fun g hg => dif_pos hg
            have hu1_phi : ∀ (g : Fin 12), g.val = 11 →
                (if h : 8 ≤ g.val ∧ g.val < 11 then Matrix.of (smQuatTgen ⟨g.val - 8, by omega⟩)
                 else if g.val = 11 then -Matrix.of smQuatYgen else 0) = -Matrix.of smQuatYgen :=
              fun g hg => by rw [dif_neg (by omega), if_pos hg]
            by_cases haw : 8 ≤ a.val ∧ a.val < 11 <;> by_cases hbw : 8 ≤ b.val ∧ b.val < 11
            · rw [hsu2_phi a haw, hsu2_phi b hbw]
              have hc := congrFun (congrFun (smQuatTgen_bracket ⟨a.val - 8, by omega⟩ ⟨b.val - 8, by omega⟩)
                ⟨r.val - 39, by omega⟩) ⟨c.val - 39, by omega⟩
              simp only [Matrix.sub_apply, Matrix.neg_apply, Matrix.sum_apply, Matrix.smul_apply,
                smul_eq_mul] at hc ⊢
              rw [hc]; congr 1
              let emb : Fin 3 → Fin 12 := fun d => ⟨8 + d.val, by omega⟩
              rw [← Finset.sum_subset (s₁ := Finset.univ.image emb) (Finset.subset_univ _)]
              · rw [Finset.sum_image (g := emb) (f := fun d => smStruct su3Fabc a b d * smBosGenMat d r c)
                  (fun x _ y _ hxy => Fin.ext (by have := congrArg Fin.val hxy; dsimp [emb] at this; omega))]
                refine Finset.sum_congr rfl fun d _ => ?_
                have hd : 8 ≤ (emb d).val ∧ (emb d).val < 11 := by dsimp [emb]; omega
                have hs : smStruct su3Fabc a b (emb d) =
                    su2Struct ⟨a.val - 8, by omega⟩ ⟨b.val - 8, by omega⟩ d := by
                  rw [hsm_su2 a b (emb d) haw hbw hd]; congr 1; exact Fin.ext (by dsimp [emb]; omega)
                rw [smBosGenMat_apply_Phi (emb d) hrk hrg hrw hrb c, dif_pos hcφ, dif_pos hd, hs]
                congr 1; exact congrArg (fun k : Fin 3 => smQuatTgen k ⟨r.val - 39, by omega⟩ ⟨c.val - 39, by omega⟩)
                  (Fin.ext (by dsimp [emb]; omega))
              · intro d _ hd
                have hnot : ¬ (8 ≤ d.val ∧ d.val < 11) := fun hok =>
                  hd (Finset.mem_image.mpr ⟨⟨d.val - 8, by omega⟩, Finset.mem_univ _,
                    Fin.ext (by dsimp [emb]; omega)⟩)
                rw [hsm_su2_zero a b d (by rintro ⟨_, _, h⟩; exact hnot h) (Or.inl haw), zero_mul]
            · by_cases hby : b.val = 11
              · rw [hsu2_phi a haw, hu1_phi b hby]
                have hc := congrFun (congrFun (smQuatTgen_comm_smQuatYgen ⟨a.val - 8, by omega⟩)
                  ⟨r.val - 39, by omega⟩) ⟨c.val - 39, by omega⟩
                simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.neg_apply]
                have hz : -∑ d : Fin 12, smStruct su3Fabc a b d * smBosGenMat d r c = 0 :=
                  neg_eq_zero.mpr (Finset.sum_eq_zero fun d _ => by
                    rw [hsm_su2_zero a b d (by rintro ⟨_, h, _⟩; exact hbw h) (Or.inl haw), zero_mul])
                rw [hz]; simp only [Matrix.mul_apply, Matrix.of_apply] at hc ⊢; linarith
              · rw [hsu2_phi a haw, hzero_phi b hbw hby]; dsimp only
                rw [Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_apply, sub_self]
                symm; exact neg_eq_zero.mpr (Finset.sum_eq_zero fun d _ => by
                  rw [hsm_su2_zero a b d (by rintro ⟨_, h, _⟩; exact hbw h) (Or.inl haw), zero_mul])
            · by_cases hay : a.val = 11
              · rw [hu1_phi a hay, hsu2_phi b hbw]
                have hc := congrFun (congrFun (smQuatTgen_comm_smQuatYgen ⟨b.val - 8, by omega⟩)
                  ⟨r.val - 39, by omega⟩) ⟨c.val - 39, by omega⟩
                simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.neg_apply]
                have hz : -∑ d : Fin 12, smStruct su3Fabc a b d * smBosGenMat d r c = 0 :=
                  neg_eq_zero.mpr (Finset.sum_eq_zero fun d _ => by
                    rw [hsm_su2_zero a b d (by rintro ⟨h, _, _⟩; exact haw h) (Or.inr (Or.inl hbw)), zero_mul])
                rw [hz]; simp only [Matrix.mul_apply, Matrix.of_apply] at hc ⊢; linarith
              · rw [hzero_phi a haw hay, hsu2_phi b hbw]; dsimp only
                rw [Matrix.zero_mul, Matrix.mul_zero, Matrix.zero_apply, sub_self]
                symm; exact neg_eq_zero.mpr (Finset.sum_eq_zero fun d _ => by
                  rw [hsm_su2_zero a b d (by rintro ⟨h, _, _⟩; exact haw h) (Or.inr (Or.inl hbw)), zero_mul])
            · have hstruct0 : ∀ d : Fin 12, smStruct su3Fabc a b d = 0 ∨ smBosGenMat d r c = 0 := fun d => by
                by_cases hd : 8 ≤ d.val ∧ d.val < 11
                · exact Or.inl (hsm_su2_zero a b d (by rintro ⟨h, _, _⟩; exact haw h) (Or.inr (Or.inr hd)))
                · by_cases hdy : d.val = 11
                  · by_cases hay : a.val = 11
                    · exact Or.inl (by
                        by_cases hby : b.val = 11
                        · simp [smStruct, hidx_u1 a hay, hidx_u1 b hby, hidx_u1 d hdy,
                            BookProof.SmBrstGhost.sumStruct, u1Struct]
                        · have hbl : b.val < 8 := by omega
                          exact hsm_su3_zero a b d (by omega) (Or.inr (Or.inl hbl)))
                    · have hal : a.val < 8 := by omega
                      exact Or.inl (hsm_su3_zero a b d (by omega) (Or.inl hal))
                  · exact Or.inr (by rw [smBosGenMat_apply_Phi d hrk hrg hrw hrb c, dif_pos hcφ,
                      dif_neg hd, if_neg hdy])
              by_cases hay : a.val = 11 <;> by_cases hby : b.val = 11
              · rw [hu1_phi a hay, hu1_phi b hby]; dsimp only; rw [sub_self]
                symm; refine neg_eq_zero.mpr (Finset.sum_eq_zero fun d _ => ?_)
                rcases hstruct0 d with h | h <;> simp [h]
              · rw [hu1_phi a hay, hzero_phi b hbw hby]; dsimp only
                rw [Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_apply, sub_self]
                symm; refine neg_eq_zero.mpr (Finset.sum_eq_zero fun d _ => ?_)
                rcases hstruct0 d with h | h <;> simp [h]
              · rw [hzero_phi a haw hay, hu1_phi b hby]; dsimp only
                rw [Matrix.zero_mul, Matrix.mul_zero, Matrix.zero_apply, sub_self]
                symm; refine neg_eq_zero.mpr (Finset.sum_eq_zero fun d _ => ?_)
                rcases hstruct0 d with h | h <;> simp [h]
              · rw [hzero_phi a haw hay, hzero_phi b hbw hby]; dsimp only
                rw [Matrix.zero_mul, Matrix.zero_apply, sub_self]
                symm; refine neg_eq_zero.mpr (Finset.sum_eq_zero fun d _ => ?_)
                rcases hstruct0 d with h | h <;> simp [h]
          · rw [dif_neg hcφ, dif_neg hcφ]
            exact hstruct_zero r c fun d => Or.inr (by rw [smBosGenMat_apply_Phi d hrk hrg hrw hrb c, dif_neg hcφ])

private theorem smWeylBosMat_apply_k (g : Fin 12) (t : ℝ) {r : Fin 43} (hr : r.val < 3)
    (c : Fin 43) : smWeylBosMat g t r c = if r = c then 1 else 0 := by
  unfold smWeylBosMat; exact dif_pos hr

private theorem smWeylBosMat_apply_G (g : Fin 12) (t : ℝ) {r : Fin 43} (hr1 : ¬ r.val < 3)
    (hr2 : r.val < 27) (c : Fin 43) :
    smWeylBosMat g t r c =
      if hcg : 3 ≤ c.val ∧ c.val < 27 then
        if (r.val - 3) % 3 = (c.val - 3) % 3 then
          if hg : g.val < 8 then
            adFlow su3GaugeAlgebra ⟨g.val, hg⟩ t ⟨(r.val - 3) / 3, by omega⟩
              ⟨(c.val - 3) / 3, by omega⟩
          else if r = c then 1 else 0
        else 0
      else 0 := by
  unfold smWeylBosMat; rw [dif_neg hr1, dif_pos hr2]

private theorem smWeylBosMat_apply_W (g : Fin 12) (t : ℝ) {r : Fin 43} (hr1 : ¬ r.val < 3)
    (hr2 : ¬ r.val < 27) (hr3 : r.val < 36) (c : Fin 43) :
    smWeylBosMat g t r c =
      if hcw : 27 ≤ c.val ∧ c.val < 36 then
        if (r.val - 27) % 3 = (c.val - 27) % 3 then
          if hg : 8 ≤ g.val ∧ g.val < 11 then
            adFlow su2GaugeAlgebra ⟨g.val - 8, by omega⟩ t ⟨(r.val - 27) / 3, by omega⟩
              ⟨(c.val - 27) / 3, by omega⟩
          else if r = c then 1 else 0
        else 0
      else 0 := by
  unfold smWeylBosMat; rw [dif_neg hr1, dif_neg hr2, dif_pos hr3]

private theorem smWeylBosMat_apply_B (g : Fin 12) (t : ℝ) {r : Fin 43} (hr1 : ¬ r.val < 3)
    (hr2 : ¬ r.val < 27) (hr3 : ¬ r.val < 36) (hr4 : r.val < 39) (c : Fin 43) :
    smWeylBosMat g t r c = if r = c then 1 else 0 := by
  unfold smWeylBosMat; rw [dif_neg hr1, dif_neg hr2, dif_neg hr3, dif_pos hr4]

private theorem smWeylBosMat_apply_Phi (g : Fin 12) (t : ℝ) {r : Fin 43} (hr1 : ¬ r.val < 3)
    (hr2 : ¬ r.val < 27) (hr3 : ¬ r.val < 36) (hr4 : ¬ r.val < 39) (c : Fin 43) :
    smWeylBosMat g t r c =
      if hcφ : 39 ≤ c.val then
        if hg : 8 ≤ g.val ∧ g.val < 11 then
          smPhiWeakFlow ⟨g.val - 8, by omega⟩ t ⟨r.val - 39, by omega⟩ ⟨c.val - 39, by omega⟩
        else if g.val = 11 then
          smPhiHyperFlow t ⟨r.val - 39, by omega⟩ ⟨c.val - 39, by omega⟩
        else if r = c then 1 else 0
      else 0 := by
  unfold smWeylBosMat; rw [dif_neg hr1, dif_neg hr2, dif_neg hr3, dif_neg hr4]

private theorem adFlow_congr {Nc : ℕ} (G : GaugeAlgebra Nc) {g₁ g₂ b₁ b₂ c₁ c₂ : Fin Nc}
    (t : ℝ) (hg : g₁ = g₂) (hb : b₁ = b₂) (hc : c₁ = c₂) :
    adFlow G g₁ t b₁ c₁ = adFlow G g₂ t b₂ c₂ := by
  subst hg; subst hb; subst hc; rfl

private theorem smWeylBosMat_hasDerivAt (g : Fin 12) (t : ℝ) :
    HasDerivAt (fun s => smWeylBosMat g s) ((-smBosGenMat g) * smWeylBosMat g t) t := by
  refine hasDerivAt_pi.mpr fun r => hasDerivAt_pi.mpr fun c => ?_
  have hmul : ((-smBosGenMat g) * smWeylBosMat g t) r c =
      -(smBosGenMat g * smWeylBosMat g t) r c := by
    rw [Matrix.neg_mul, Matrix.neg_apply]
  rw [hmul]
  by_cases hrk : r.val < 3
  · have hconst : (fun s => smWeylBosMat g s r c) = fun _ => if r = c then (1 : ℝ) else 0 :=
      funext fun s => smWeylBosMat_apply_k g s hrk c
    have hz : (smBosGenMat g * smWeylBosMat g t) r c = 0 := by
      rw [Matrix.mul_apply]; exact Finset.sum_eq_zero fun k _ => by
        rw [smBosGenMat_apply_k g hrk k, zero_mul]
    rw [hconst, hz, neg_zero]; exact hasDerivAt_const t _
  · by_cases hrg : r.val < 27
    · by_cases hcg : 3 ≤ c.val ∧ c.val < 27
      · by_cases hmod : (r.val - 3) % 3 = (c.val - 3) % 3
        · by_cases hg : g.val < 8
          · have hfun : (fun s => smWeylBosMat g s r c) =
                fun s => adFlow su3GaugeAlgebra ⟨g.val, hg⟩ s
                  ⟨(r.val - 3) / 3, by omega⟩ ⟨(c.val - 3) / 3, by omega⟩ :=
              funext fun s => by
                rw [smWeylBosMat_apply_G g s hrk hrg c, dif_pos hcg, if_pos hmod, dif_pos hg]
            have hd := adFlow_hasDerivAt_right su3GaugeAlgebra ⟨g.val, hg⟩ t
            have he := (hasDerivAt_pi.mp (hasDerivAt_pi.mp hd ⟨(r.val - 3) / 3, by omega⟩))
              ⟨(c.val - 3) / 3, by omega⟩
            have hcomm : adFlow su3GaugeAlgebra ⟨g.val, hg⟩ t *
                adMat su3GaugeAlgebra ⟨g.val, hg⟩ =
                adMat su3GaugeAlgebra ⟨g.val, hg⟩ *
                adFlow su3GaugeAlgebra ⟨g.val, hg⟩ t :=
              ((Commute.refl _).smul_left _).exp_left
            have hprod : (smBosGenMat g * smWeylBosMat g t) r c =
                (adMat su3GaugeAlgebra ⟨g.val, hg⟩ * adFlow su3GaugeAlgebra ⟨g.val, hg⟩ t)
                  ⟨(r.val - 3) / 3, by omega⟩ ⟨(c.val - 3) / 3, by omega⟩ := by
              rw [Matrix.mul_apply, Matrix.mul_apply]
              let emb : Fin 8 → Fin 43 := fun b => ⟨3 + 3 * b.val + (r.val - 3) % 3, by omega⟩
              rw [← Finset.sum_subset (s₁ := Finset.univ.image emb) (Finset.subset_univ _)]
              · rw [Finset.sum_image (g := emb)
                    (f := fun k => smBosGenMat g r k * smWeylBosMat g t k c)
                    (fun x _ y _ h => Fin.ext (by have := congrArg Fin.val h; dsimp [emb] at this; omega))]
                refine Finset.sum_congr rfl fun b _ => ?_
                have hk1 : ¬ (emb b).val < 3 := by dsimp [emb]; omega
                have hk2 : (emb b).val < 27 := by dsimp [emb]; omega
                rw [smBosGenMat_apply_G g hrk hrg (emb b),
                  smWeylBosMat_apply_G g t hk1 hk2 c,
                  dif_pos (show 3 ≤ (emb b).val ∧ (emb b).val < 27 from ⟨by omega, hk2⟩),
                  if_pos (show (r.val - 3) % 3 = ((emb b).val - 3) % 3 by dsimp [emb]; omega),
                  dif_pos hg, dif_pos hcg,
                  if_pos (show ((emb b).val - 3) % 3 = (c.val - 3) % 3 by dsimp [emb]; omega),
                  dif_pos hg]
                congr 1
                · exact adMat_congr su3GaugeAlgebra rfl rfl (Fin.ext (by dsimp [emb]; omega))
                · exact adFlow_congr su3GaugeAlgebra t rfl (Fin.ext (by dsimp [emb]; omega)) rfl
              · intro k _ hk
                rw [smBosGenMat_apply_G g hrk hrg k]
                by_cases hk1 : 3 ≤ k.val ∧ k.val < 27
                · rw [dif_pos hk1]
                  by_cases hmk : (r.val - 3) % 3 = (k.val - 3) % 3
                  · exfalso; exact hk (Finset.mem_image.mpr ⟨⟨(k.val - 3) / 3, by omega⟩,
                      Finset.mem_univ _, Fin.ext (by dsimp [emb]; omega)⟩)
                  · rw [if_neg hmk, zero_mul]
                · rw [dif_neg hk1, zero_mul]
            rw [hfun, hprod, ← hcomm]
            exact he
          · have hconst : (fun s => smWeylBosMat g s r c) = fun _ => if r = c then (1 : ℝ) else 0 :=
              funext fun s => by
                rw [smWeylBosMat_apply_G g s hrk hrg c, dif_pos hcg, if_pos hmod, dif_neg hg]
            have hz : (smBosGenMat g * smWeylBosMat g t) r c = 0 := by
              rw [Matrix.mul_apply]; exact Finset.sum_eq_zero fun k _ => by
                rw [smBosGenMat_apply_G g hrk hrg k]; by_cases hk1 : 3 ≤ k.val ∧ k.val < 27
                · rw [dif_pos hk1]; by_cases hmk : (r.val - 3) % 3 = (k.val - 3) % 3
                  · rw [if_pos hmk, dif_neg hg, zero_mul]
                  · rw [if_neg hmk, zero_mul]
                · rw [dif_neg hk1, zero_mul]
            rw [hconst, hz, neg_zero]; exact hasDerivAt_const t _
        · have hconst : (fun s => smWeylBosMat g s r c) = fun _ => 0 :=
            funext fun s => by rw [smWeylBosMat_apply_G g s hrk hrg c, dif_pos hcg, if_neg hmod]
          have hz : (smBosGenMat g * smWeylBosMat g t) r c = 0 := by
            rw [Matrix.mul_apply]; exact Finset.sum_eq_zero fun k _ => by
              rw [smBosGenMat_apply_G g hrk hrg k]; by_cases hk1 : 3 ≤ k.val ∧ k.val < 27
              · rw [dif_pos hk1]; by_cases hmk : (r.val - 3) % 3 = (k.val - 3) % 3
                · rw [smWeylBosMat_apply_G g t (by omega) hk1.2 c, dif_pos hcg,
                    if_neg (fun h => hmod (hmk.trans h)), mul_zero]
                · rw [if_neg hmk, zero_mul]
              · rw [dif_neg hk1, zero_mul]
          rw [hconst, hz, neg_zero]; exact hasDerivAt_const t _
      · have hconst : (fun s => smWeylBosMat g s r c) = fun _ => 0 :=
          funext fun s => by rw [smWeylBosMat_apply_G g s hrk hrg c, dif_neg hcg]
        have hz : (smBosGenMat g * smWeylBosMat g t) r c = 0 := by
          rw [Matrix.mul_apply]; exact Finset.sum_eq_zero fun k _ => by
            rw [smBosGenMat_apply_G g hrk hrg k]; by_cases hk1 : 3 ≤ k.val ∧ k.val < 27
            · rw [dif_pos hk1, smWeylBosMat_apply_G g t (by omega) hk1.2 c, dif_neg hcg, mul_zero]
            · rw [dif_neg hk1, zero_mul]
        rw [hconst, hz, neg_zero]; exact hasDerivAt_const t _
    · by_cases hrw : r.val < 36
      · by_cases hcw : 27 ≤ c.val ∧ c.val < 36
        · by_cases hmod : (r.val - 27) % 3 = (c.val - 27) % 3
          · by_cases hg : 8 ≤ g.val ∧ g.val < 11
            · have hfun : (fun s => smWeylBosMat g s r c) =
                  fun s => adFlow su2GaugeAlgebra ⟨g.val - 8, by omega⟩ s
                    ⟨(r.val - 27) / 3, by omega⟩ ⟨(c.val - 27) / 3, by omega⟩ :=
                funext fun s => by
                  rw [smWeylBosMat_apply_W g s hrk hrg hrw c, dif_pos hcw, if_pos hmod, dif_pos hg]
              have hd := adFlow_hasDerivAt_right su2GaugeAlgebra ⟨g.val - 8, by omega⟩ t
              have he := (hasDerivAt_pi.mp (hasDerivAt_pi.mp hd ⟨(r.val - 27) / 3, by omega⟩))
                ⟨(c.val - 27) / 3, by omega⟩
              have hcomm : adFlow su2GaugeAlgebra ⟨g.val - 8, by omega⟩ t *
                  adMat su2GaugeAlgebra ⟨g.val - 8, by omega⟩ =
                  adMat su2GaugeAlgebra ⟨g.val - 8, by omega⟩ *
                  adFlow su2GaugeAlgebra ⟨g.val - 8, by omega⟩ t :=
                ((Commute.refl _).smul_left _).exp_left
              have hprod : (smBosGenMat g * smWeylBosMat g t) r c =
                  (adMat su2GaugeAlgebra ⟨g.val - 8, by omega⟩ *
                    adFlow su2GaugeAlgebra ⟨g.val - 8, by omega⟩ t)
                    ⟨(r.val - 27) / 3, by omega⟩ ⟨(c.val - 27) / 3, by omega⟩ := by
                rw [Matrix.mul_apply, Matrix.mul_apply]
                let emb : Fin 3 → Fin 43 := fun b => ⟨27 + 3 * b.val + (r.val - 27) % 3, by omega⟩
                rw [← Finset.sum_subset (s₁ := Finset.univ.image emb) (Finset.subset_univ _)]
                · rw [Finset.sum_image (g := emb)
                      (f := fun k => smBosGenMat g r k * smWeylBosMat g t k c)
                      (fun x _ y _ h => Fin.ext (by have := congrArg Fin.val h; dsimp [emb] at this; omega))]
                  refine Finset.sum_congr rfl fun b _ => ?_
                  have hk1 : ¬ (emb b).val < 3 := by dsimp [emb]; omega
                  have hk2 : ¬ (emb b).val < 27 := by dsimp [emb]; omega
                  have hk3 : (emb b).val < 36 := by dsimp [emb]; omega
                  rw [smBosGenMat_apply_W g hrk hrg hrw (emb b),
                    smWeylBosMat_apply_W g t hk1 hk2 hk3 c,
                    dif_pos (show 27 ≤ (emb b).val ∧ (emb b).val < 36 from ⟨by omega, hk3⟩),
                    if_pos (show (r.val - 27) % 3 = ((emb b).val - 27) % 3 by dsimp [emb]; omega),
                    dif_pos hg, dif_pos hcw,
                    if_pos (show ((emb b).val - 27) % 3 = (c.val - 27) % 3 by dsimp [emb]; omega),
                    dif_pos hg]
                  congr 1
                  · exact adMat_congr su2GaugeAlgebra rfl rfl (Fin.ext (by dsimp [emb]; omega))
                  · exact adFlow_congr su2GaugeAlgebra t rfl (Fin.ext (by dsimp [emb]; omega)) rfl
                · intro k _ hk
                  rw [smBosGenMat_apply_W g hrk hrg hrw k]
                  by_cases hk1 : 27 ≤ k.val ∧ k.val < 36
                  · rw [dif_pos hk1]
                    by_cases hmk : (r.val - 27) % 3 = (k.val - 27) % 3
                    · exfalso; exact hk (Finset.mem_image.mpr ⟨⟨(k.val - 27) / 3, by omega⟩,
                        Finset.mem_univ _, Fin.ext (by dsimp [emb]; omega)⟩)
                    · rw [if_neg hmk, zero_mul]
                  · rw [dif_neg hk1, zero_mul]
              rw [hfun, hprod, ← hcomm]
              exact he
            · have hconst : (fun s => smWeylBosMat g s r c) = fun _ => if r = c then (1 : ℝ) else 0 :=
                funext fun s => by
                  rw [smWeylBosMat_apply_W g s hrk hrg hrw c, dif_pos hcw, if_pos hmod, dif_neg hg]
              have hz : (smBosGenMat g * smWeylBosMat g t) r c = 0 := by
                rw [Matrix.mul_apply]; exact Finset.sum_eq_zero fun k _ => by
                  rw [smBosGenMat_apply_W g hrk hrg hrw k]; by_cases hk1 : 27 ≤ k.val ∧ k.val < 36
                  · rw [dif_pos hk1]; by_cases hmk : (r.val - 27) % 3 = (k.val - 27) % 3
                    · rw [if_pos hmk, dif_neg hg, zero_mul]
                    · rw [if_neg hmk, zero_mul]
                  · rw [dif_neg hk1, zero_mul]
              rw [hconst, hz, neg_zero]; exact hasDerivAt_const t _
          · have hconst : (fun s => smWeylBosMat g s r c) = fun _ => 0 :=
              funext fun s => by rw [smWeylBosMat_apply_W g s hrk hrg hrw c, dif_pos hcw, if_neg hmod]
            have hz : (smBosGenMat g * smWeylBosMat g t) r c = 0 := by
              rw [Matrix.mul_apply]; exact Finset.sum_eq_zero fun k _ => by
                rw [smBosGenMat_apply_W g hrk hrg hrw k]; by_cases hk1 : 27 ≤ k.val ∧ k.val < 36
                · rw [dif_pos hk1]; by_cases hmk : (r.val - 27) % 3 = (k.val - 27) % 3
                  · rw [smWeylBosMat_apply_W g t (by omega) (by omega) hk1.2 c, dif_pos hcw,
                      if_neg (fun h => hmod (hmk.trans h)), mul_zero]
                  · rw [if_neg hmk, zero_mul]
                · rw [dif_neg hk1, zero_mul]
            rw [hconst, hz, neg_zero]; exact hasDerivAt_const t _
        · have hconst : (fun s => smWeylBosMat g s r c) = fun _ => 0 :=
            funext fun s => by rw [smWeylBosMat_apply_W g s hrk hrg hrw c, dif_neg hcw]
          have hz : (smBosGenMat g * smWeylBosMat g t) r c = 0 := by
            rw [Matrix.mul_apply]; exact Finset.sum_eq_zero fun k _ => by
              rw [smBosGenMat_apply_W g hrk hrg hrw k]; by_cases hk1 : 27 ≤ k.val ∧ k.val < 36
              · rw [dif_pos hk1, smWeylBosMat_apply_W g t (by omega) (by omega) hk1.2 c,
                  dif_neg hcw, mul_zero]
              · rw [dif_neg hk1, zero_mul]
          rw [hconst, hz, neg_zero]; exact hasDerivAt_const t _
      · by_cases hrb : r.val < 39
        · have hconst : (fun s => smWeylBosMat g s r c) = fun _ => if r = c then (1 : ℝ) else 0 :=
            funext fun s => smWeylBosMat_apply_B g s hrk hrg hrw hrb c
          have hz : (smBosGenMat g * smWeylBosMat g t) r c = 0 := by
            rw [Matrix.mul_apply]; exact Finset.sum_eq_zero fun k _ => by
              rw [smBosGenMat_apply_B g hrk hrg hrw hrb k, zero_mul]
          rw [hconst, hz, neg_zero]; exact hasDerivAt_const t _
        · by_cases hcφ : 39 ≤ c.val
          · let A : Matrix (Fin 4) (Fin 4) ℝ :=
              if h : 8 ≤ g.val ∧ g.val < 11 then Matrix.of (smQuatTgen ⟨g.val - 8, by omega⟩)
              else if g.val = 11 then -Matrix.of smQuatYgen else 0
            have hfun : (fun s => smWeylBosMat g s r c) =
                fun s => NormedSpace.exp (s • (-A)) ⟨r.val - 39, by omega⟩ ⟨c.val - 39, by omega⟩ :=
              funext fun s => by
                rw [smWeylBosMat_apply_Phi g s hrk hrg hrw hrb c, dif_pos hcφ]
                by_cases hg : 8 ≤ g.val ∧ g.val < 11
                · rw [dif_pos hg]; simp [A, dif_pos hg, smPhiWeakFlow, smul_neg, neg_smul]
                · rw [dif_neg hg]
                  by_cases hy : g.val = 11
                  · rw [if_pos hy]; simp [A, dif_neg hg, if_pos hy, smPhiHyperFlow, neg_smul]
                  · rw [if_neg hy]
                    simp [A, dif_neg hg, if_neg hy, Matrix.one_apply, Fin.ext_iff,
                      show r.val - 39 = c.val - 39 ↔ r.val = c.val by omega]
            have hd := hasDerivAt_exp_smul_const' (-A) t
            have he := (hasDerivAt_pi.mp (hasDerivAt_pi.mp hd ⟨r.val - 39, by omega⟩))
              ⟨c.val - 39, by omega⟩
            have hprod : (smBosGenMat g * smWeylBosMat g t) r c =
                (A * NormedSpace.exp (t • (-A))) ⟨r.val - 39, by omega⟩ ⟨c.val - 39, by omega⟩ := by
              rw [Matrix.mul_apply, Matrix.mul_apply]
              let emb : Fin 4 → Fin 43 := fun b => ⟨39 + b.val, by omega⟩
              rw [← Finset.sum_subset (s₁ := Finset.univ.image emb) (Finset.subset_univ _)]
              · rw [Finset.sum_image (g := emb)
                    (f := fun k => smBosGenMat g r k * smWeylBosMat g t k c)
                    (fun x _ y _ h => Fin.ext (by have := congrArg Fin.val h; dsimp [emb] at this; omega))]
                refine Finset.sum_congr rfl fun b _ => ?_
                have hk1 : ¬ (emb b).val < 3 := by dsimp [emb]; omega
                have hk2 : ¬ (emb b).val < 27 := by dsimp [emb]; omega
                have hk3 : ¬ (emb b).val < 36 := by dsimp [emb]; omega
                have hk4 : ¬ (emb b).val < 39 := by dsimp [emb]; omega
                have hkm : (emb b).val - 39 = b.val := by dsimp [emb]; omega
                rw [smBosGenMat_apply_Phi g hrk hrg hrw hrb (emb b),
                  smWeylBosMat_apply_Phi g t hk1 hk2 hk3 hk4 c,
                  dif_pos (show 39 ≤ (emb b).val by omega), dif_pos hcφ]
                by_cases hg : 8 ≤ g.val ∧ g.val < 11
                · congr 1
                  · rw [dif_pos hg]; simp [A, dif_pos hg, hkm, Matrix.of_apply]
                  · rw [dif_pos hg]; simp [A, dif_pos hg, hkm, smPhiWeakFlow, smul_neg, neg_smul]
                · by_cases hy : g.val = 11
                  · congr 1
                    · rw [dif_neg hg, if_pos hy]; simp [A, dif_neg hg, if_pos hy, hkm, Matrix.of_apply]
                    · rw [dif_neg hg, if_pos hy]; simp [A, dif_neg hg, if_pos hy, hkm, smPhiHyperFlow, neg_smul]
                  · rw [dif_neg hg, if_neg hy, zero_mul]
                    simp [A, dif_neg hg, if_neg hy]
              · intro k _ hk
                rw [smBosGenMat_apply_Phi g hrk hrg hrw hrb k]
                by_cases hkφ : 39 ≤ k.val
                · exfalso; exact hk (Finset.mem_image.mpr ⟨⟨k.val - 39, by omega⟩,
                    Finset.mem_univ _, Fin.ext (by dsimp [emb]; omega)⟩)
                · rw [dif_neg hkφ, zero_mul]
            rw [hfun, hprod]
            rw [Matrix.neg_mul] at he
            exact he
          · have hconst : (fun s => smWeylBosMat g s r c) = fun _ => 0 :=
              funext fun s => by rw [smWeylBosMat_apply_Phi g s hrk hrg hrw hrb c, dif_neg hcφ]
            have hz : (smBosGenMat g * smWeylBosMat g t) r c = 0 := by
              rw [Matrix.mul_apply]; exact Finset.sum_eq_zero fun k _ => by
                rw [smBosGenMat_apply_Phi g hrk hrg hrw hrb k]; by_cases hkφ : 39 ≤ k.val
                · rw [dif_pos hkφ, smWeylBosMat_apply_Phi g t (by omega) (by omega) (by omega) (by omega) c,
                    dif_neg hcφ, mul_zero]
                · rw [dif_neg hkφ, zero_mul]
            rw [hconst, hz, neg_zero]; exact hasDerivAt_const t _

/-- **Exact exponential identity:** `smWeylBosMat g t = exp((-t) • smBosGenMat g)`. -/
theorem smWeylBosMat_eq_exp (g : Fin 12) (t : ℝ) :
    smWeylBosMat g t = NormedSpace.exp ((-t) • smBosGenMat g) := by
  let F : ℝ → Matrix (Fin 43) (Fin 43) ℝ :=
    fun s => NormedSpace.exp (s • smBosGenMat g) * smWeylBosMat g s
  have hder : ∀ s : ℝ, HasDerivAt F 0 s := fun s => by
    have h1 := hasDerivAt_exp_smul_const' (smBosGenMat g) s
    have h2 := smWeylBosMat_hasDerivAt g s
    have hp := h1.mul h2
    have hcomm : smBosGenMat g * NormedSpace.exp (s • smBosGenMat g) =
        NormedSpace.exp (s • smBosGenMat g) * smBosGenMat g :=
      ((Commute.refl (smBosGenMat g)).smul_right s).exp_right
    have hzero : smBosGenMat g * NormedSpace.exp (s • smBosGenMat g) * smWeylBosMat g s +
        NormedSpace.exp (s • smBosGenMat g) * ((-smBosGenMat g) * smWeylBosMat g s) = 0 := by
      rw [hcomm]; simp [Matrix.mul_assoc]
    change HasDerivAt ((fun u => NormedSpace.exp (u • smBosGenMat g)) * fun s => smWeylBosMat g s) 0 s
    rw [← hzero]
    simpa [Matrix.mul_assoc] using hp
  have hconst : F t = F 0 :=
    is_const_of_deriv_eq_zero (fun s => (hder s).differentiableAt)
      (fun s => (hder s).deriv) t 0
  have hF0 : F 0 = 1 := by simp [F, smWeylBosMat_zero]
  rw [hF0] at hconst
  calc smWeylBosMat g t
      = (NormedSpace.exp ((-t) • smBosGenMat g) * NormedSpace.exp (t • smBosGenMat g)) *
          smWeylBosMat g t := by
            have hc : Commute ((-t) • smBosGenMat g) (t • smBosGenMat g) :=
              ((Commute.refl _).smul_left _).smul_right _
            rw [← NormedSpace.exp_add_of_commute hc, ← add_smul, neg_add_cancel, zero_smul,
              NormedSpace.exp_zero, one_mul]
    _ = NormedSpace.exp ((-t) • smBosGenMat g) * F t := by rw [Matrix.mul_assoc]
    _ = NormedSpace.exp ((-t) • smBosGenMat g) := by rw [hconst, mul_one]

/-- Polynomial differential generator `D_g(p) = ∑_{r,s} M_{rs} X_s ∂_r p`. -/
def smBosGenPoly (g : Fin 12) : MvPolynomial (Fin 43) ℂ →ₗ[ℂ] MvPolynomial (Fin 43) ℂ :=
  ∑ r : Fin 43, ∑ s : Fin 43,
    (LinearMap.mulLeft ℂ (C ((smBosGenMat g r s : ℝ) : ℂ) * X s)).comp
      (pderiv r).toLinearMap

theorem smBosGenPoly_X (g : Fin 12) (i : Fin 43) :
    smBosGenPoly g (X i) = ∑ s : Fin 43, C ((smBosGenMat g i s : ℝ) : ℂ) * X s := by
  unfold smBosGenPoly
  simp only [LinearMap.sum_apply, LinearMap.comp_apply, Derivation.coeFn_coe, pderiv_X,
    LinearMap.mulLeft_apply, Pi.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

theorem smBosGenPoly_C (g : Fin 12) (z : ℂ) : smBosGenPoly g (C z) = 0 := by
  unfold smBosGenPoly; simp [LinearMap.sum_apply]

private theorem double_sum_leibniz {d : ℕ} (M : Fin d → Fin d → ℝ)
    (p q : MvPolynomial (Fin d) ℂ) :
    (∑ r : Fin d, ∑ s : Fin d, (C ((M r s : ℝ) : ℂ) * X s) * pderiv r (p * q)) =
    (∑ r : Fin d, ∑ s : Fin d, (C ((M r s : ℝ) : ℂ) * X s) * pderiv r p) * q +
    p * (∑ r : Fin d, ∑ s : Fin d, (C ((M r s : ℝ) : ℂ) * X s) * pderiv r q) := by
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [pderiv_mul, MvPolynomial.smul_eq_C_mul]; ring

theorem smBosGenPoly_mul (g : Fin 12) (p q : MvPolynomial (Fin 43) ℂ) :
    smBosGenPoly g (p * q) = smBosGenPoly g p * q + p * smBosGenPoly g q := by
  unfold smBosGenPoly
  simp only [LinearMap.sum_apply, LinearMap.comp_apply, Derivation.coeFn_coe,
    LinearMap.mulLeft_apply]
  exact double_sum_leibniz (smBosGenMat g) p q

/-- **The 12 bosonic differential generators close with `smStruct su3Fabc`.** -/
theorem smBosGenPoly_lie (a b : Fin 12) (p : MvPolynomial (Fin 43) ℂ) :
    smBosGenPoly a (smBosGenPoly b p) - smBosGenPoly b (smBosGenPoly a p) =
      ∑ c : Fin 12, (smStruct su3Fabc a b c : ℂ) • smBosGenPoly c p := by
  induction p using MvPolynomial.induction_on with
  | C z => simp [smBosGenPoly_C]
  | add p q hp hq =>
    simp only [map_add, smul_add, Finset.sum_add_distrib]
    linear_combination hp + hq
  | mul_X p i hp =>
    have hX : smBosGenPoly a (smBosGenPoly b (X i)) - smBosGenPoly b (smBosGenPoly a (X i)) =
        ∑ c : Fin 12, (smStruct su3Fabc a b c : ℂ) • smBosGenPoly c (X i) := by
      simp only [smBosGenPoly_X, map_sum, smBosGenPoly_mul, smBosGenPoly_C, zero_mul, zero_add]
      have hL : (∑ s : Fin 43, C ((smBosGenMat b i s : ℝ) : ℂ) *
            ∑ t : Fin 43, C ((smBosGenMat a s t : ℝ) : ℂ) * X t) -
          (∑ s : Fin 43, C ((smBosGenMat a i s : ℝ) : ℂ) *
            ∑ t : Fin 43, C ((smBosGenMat b s t : ℝ) : ℂ) * X t) =
          ∑ t : Fin 43, C ((-(smBosGenMat a * smBosGenMat b -
            smBosGenMat b * smBosGenMat a) i t : ℝ) : ℂ) * X t := by
        simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply, neg_sub]
        simp only [Complex.ofReal_sub, Complex.ofReal_sum, Complex.ofReal_mul, map_sub, map_sum,
          map_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun s _ => by ring
      rw [hL, smBosGenMat_bracket a b]
      simp only [Matrix.neg_apply, neg_neg, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
        Complex.ofReal_sum, Complex.ofReal_mul, map_sum, map_mul, Finset.sum_mul, Finset.smul_sum,
        MvPolynomial.smul_eq_C_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun t _ => by ring
    simp only [smBosGenPoly_mul, map_add, smul_add, Finset.sum_add_distrib]
    have hcomb :
        (smBosGenPoly a (smBosGenPoly b p) - smBosGenPoly b (smBosGenPoly a p)) * X i +
          p * (smBosGenPoly a (smBosGenPoly b (X i)) - smBosGenPoly b (smBosGenPoly a (X i))) =
        (∑ c : Fin 12, (smStruct su3Fabc a b c : ℂ) • (smBosGenPoly c p * X i)) +
          ∑ c : Fin 12, (smStruct su3Fabc a b c : ℂ) • (p * smBosGenPoly c (X i)) := by
      rw [hp, hX, Finset.sum_mul, Finset.mul_sum]
      congr 1 <;> refine Finset.sum_congr rfl fun c _ => by
        simp [MvPolynomial.smul_eq_C_mul, mul_assoc, mul_left_comm]
    linear_combination hcomb

/-- One-particle bosonic generator on `polyGaussCore (d := 43)`. -/
def smBosGenOp (g : Fin 12) : polyGaussCore (d := 43) →ₗ[ℂ] polyGaussCore (d := 43) :=
  (coreRepPoly 43).op (smBosGenPoly g)

private theorem coreRepPoly_op_pgLp {d : ℕ}
    (L : MvPolynomial (Fin d) ℂ →ₗ[ℂ] MvPolynomial (Fin d) ℂ)
    (p : MvPolynomial (Fin d) ℂ) :
    ((coreRepPoly d).op L ⟨pgLp p, ⟨p, rfl⟩⟩ : L2d d) = pgLp (L p) := by
  have hinv : (coreRepPoly d).equiv p = ⟨pgLp p, ⟨p, rfl⟩⟩ := rfl
  change ((coreRepPoly d).equiv (L ((coreRepPoly d).equiv.symm ⟨pgLp p, ⟨p, rfl⟩⟩)) : L2d d) = _
  rw [← hinv, LinearEquiv.symm_apply_apply]; rfl

theorem smBosGenOp_pgLp (g : Fin 12) (p : MvPolynomial (Fin 43) ℂ) :
    (smBosGenOp g ⟨pgLp p, ⟨p, rfl⟩⟩ : L2d 43) = pgLp (smBosGenPoly g p) := by
  unfold smBosGenOp
  exact coreRepPoly_op_pgLp (smBosGenPoly g) p

/-- **`smBosGenOp g` is skew-symmetric** on `polyGaussCore (d := 43)` by Gaussian IBP and
antisymmetry `Mᵀ = -M`. -/
theorem smBosGenOp_skewSymm (g : Fin 12) (u v : polyGaussCore (d := 43)) :
    ⟪(u : L2d 43), (smBosGenOp g v : L2d 43)⟫_ℂ = -⟪(smBosGenOp g u : L2d 43), (v : L2d 43)⟫_ℂ := by
  obtain ⟨p, hp⟩ := u.2; obtain ⟨q, hq⟩ := v.2
  have hu : u = ⟨pgLp p, ⟨p, rfl⟩⟩ := Subtype.ext hp.symm
  have hv : v = ⟨pgLp q, ⟨q, rfl⟩⟩ := Subtype.ext hq.symm
  rw [hu, hv, smBosGenOp_pgLp, smBosGenOp_pgLp]
  have hinner : (inner ℂ (pgLp p) (pgLp (smBosGenPoly g q)) : ℂ) =
      gaussInt (BookProof.YangMillsHermite.starP p * smBosGenPoly g q) :=
    inner_pgLp_pgLp p _
  have hinner2 : (inner ℂ (pgLp (smBosGenPoly g p)) (pgLp q) : ℂ) =
      gaussInt (BookProof.YangMillsHermite.starP (smBosGenPoly g p) * q) :=
    inner_pgLp_pgLp _ q
  rw [hinner, hinner2]
  have hstar_C_real : ∀ (x : ℝ),
      BookProof.YangMillsHermite.starP (C (x : ℂ) : MvPolynomial (Fin 43) ℂ) = C (x : ℂ) := by
    intro x; simp [BookProof.YangMillsHermite.starP, MvPolynomial.map_C]
  have hsum_zero : ∑ r : Fin 43, ∑ s : Fin 43,
      gaussInt (C ((smBosGenMat g r s : ℝ) : ℂ) * (X r * X s *
        (BookProof.YangMillsHermite.starP p * q))) = 0 := by
    have hneg : ∑ r : Fin 43, ∑ s : Fin 43,
        gaussInt (C ((smBosGenMat g r s : ℝ) : ℂ) * (X r * X s *
          (BookProof.YangMillsHermite.starP p * q))) =
      -∑ r : Fin 43, ∑ s : Fin 43,
        gaussInt (C ((smBosGenMat g r s : ℝ) : ℂ) * (X r * X s *
          (BookProof.YangMillsHermite.starP p * q))) := by
      conv_lhs => rw [Finset.sum_comm]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun s _ => ?_
      have hanti : smBosGenMat g s r = -smBosGenMat g r s := by
        have := congrFun (congrFun (smBosGenMat_antisymm g) r) s; simpa using this
      conv_lhs => rw [hanti]
      rw [Complex.ofReal_neg, map_neg, neg_mul,
        show -(C ((smBosGenMat g r s : ℝ) : ℂ) * (X s * X r *
            (BookProof.YangMillsHermite.starP p * q))) =
          (-1 : ℂ) • (C ((smBosGenMat g r s : ℝ) : ℂ) * (X s * X r *
            (BookProof.YangMillsHermite.starP p * q))) by
          simp [MvPolynomial.smul_eq_C_mul],
        gaussInt_smul, neg_one_mul,
        show X s * X r = X r * X s by ring]
    have h2 : (2 : ℂ) • (∑ r : Fin 43, ∑ s : Fin 43,
        gaussInt (C ((smBosGenMat g r s : ℝ) : ℂ) * (X r * X s *
          (BookProof.YangMillsHermite.starP p * q)))) = 0 := by
      rw [two_smul]; exact add_eq_zero_iff_eq_neg.mpr hneg
    exact (smul_eq_zero.mp h2).resolve_left (by norm_num)
  have hLHS : gaussInt (BookProof.YangMillsHermite.starP p * smBosGenPoly g q) +
      gaussInt (BookProof.YangMillsHermite.starP (smBosGenPoly g p) * q) = 0 := by
    unfold smBosGenPoly
    simp only [LinearMap.sum_apply, LinearMap.comp_apply, Derivation.coeFn_coe,
      LinearMap.mulLeft_apply, Finset.mul_sum,
      show ∀ (f : Fin 43 → MvPolynomial (Fin 43) ℂ),
        BookProof.YangMillsHermite.starP (∑ x, f x) = ∑ x, BookProof.YangMillsHermite.starP (f x)
        from fun f => map_sum _ _ _,
      Finset.sum_mul, gaussInt_sum]
    rw [← Finset.sum_add_distrib]
    calc ∑ r : Fin 43, (∑ s : Fin 43,
            gaussInt (BookProof.YangMillsHermite.starP p *
              (C ((smBosGenMat g r s : ℝ) : ℂ) * X s * pderiv r q)) +
          ∑ s : Fin 43,
            gaussInt (BookProof.YangMillsHermite.starP
              (C ((smBosGenMat g r s : ℝ) : ℂ) * X s * pderiv r p) * q))
        = ∑ r : Fin 43, ∑ s : Fin 43,
            gaussInt (C ((smBosGenMat g r s : ℝ) : ℂ) * (X r * X s *
              (BookProof.YangMillsHermite.starP p * q))) := by
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun s _ => ?_
          by_cases hrs : r = s
          · subst hrs
            have h0 : smBosGenMat g r r = 0 := by
              have h := congrFun (congrFun (smBosGenMat_antisymm g) r) r
              simp only [Matrix.transpose_apply, Matrix.neg_apply] at h; linarith
            have hg0 : gaussInt (0 : MvPolynomial (Fin 43) ℂ) = 0 := by
              have := gaussInt_smul (0 : ℂ) (0 : MvPolynomial (Fin 43) ℂ)
              simpa using this
            have hstar0 : BookProof.YangMillsHermite.starP (0 : MvPolynomial (Fin 43) ℂ) = 0 :=
              map_zero _
            simp only [h0, Complex.ofReal_zero, map_zero, zero_mul, mul_zero, hstar0, hg0,
              add_zero, zero_add]
          · have hibp := gaussInt_pderiv r (BookProof.YangMillsHermite.starP p * X s * q)
            have hprod : pderiv r (BookProof.YangMillsHermite.starP p * X s * q) =
                BookProof.YangMillsHermite.starP (pderiv r p) * X s * q +
                BookProof.YangMillsHermite.starP p * X s * pderiv r q := by
              rw [pderiv_mul, pderiv_mul, pderiv_X_of_ne (Ne.symm hrs), mul_zero, add_zero,
                ← BookProof.YangMillsHermite.starP_pderiv]
            rw [hprod, gaussInt_add] at hibp
            have heq1 : BookProof.YangMillsHermite.starP p *
                (C ((smBosGenMat g r s : ℝ) : ℂ) * X s * pderiv r q) =
                ((smBosGenMat g r s : ℝ) : ℂ) •
                  (BookProof.YangMillsHermite.starP p * X s * pderiv r q) := by
              simp [MvPolynomial.smul_eq_C_mul]; ring
            have heq2 : BookProof.YangMillsHermite.starP
                (C ((smBosGenMat g r s : ℝ) : ℂ) * X s * pderiv r p) * q =
                ((smBosGenMat g r s : ℝ) : ℂ) •
                  (BookProof.YangMillsHermite.starP (pderiv r p) * X s * q) := by
              rw [BookProof.YangMillsHermite.starP_mul, BookProof.YangMillsHermite.starP_mul,
                hstar_C_real, BookProof.YangMillsHermite.starP_X]
              simp [MvPolynomial.smul_eq_C_mul]; ring
            have heq3 : C ((smBosGenMat g r s : ℝ) : ℂ) * (X r * X s *
                (BookProof.YangMillsHermite.starP p * q)) =
                ((smBosGenMat g r s : ℝ) : ℂ) •
                  (X r * (BookProof.YangMillsHermite.starP p * X s * q)) := by
              rw [MvPolynomial.smul_eq_C_mul]; ring
            rw [heq1, heq2, heq3, gaussInt_smul, gaussInt_smul, gaussInt_smul, ← mul_add,
              add_comm, hibp]
      _ = 0 := hsum_zero
  exact eq_neg_of_add_eq_zero_left hLHS

private theorem hasDerivAt_eval_rotPoly_zero (g : Fin 12) (p : MvPolynomial (Fin 43) ℂ)
    (x : Fin 43 → ℝ) :
    HasDerivAt (fun t : ℝ =>
      MvPolynomial.eval (fun i => ((x i : ℝ) : ℂ)) (rotPoly (smWeylBosMat g t) p))
      (MvPolynomial.eval (fun i => ((x i : ℝ) : ℂ)) (smBosGenPoly g p)) 0 := by
  induction p using MvPolynomial.induction_on with
  | C z =>
    simpa [rotPoly_C, smBosGenPoly_C] using hasDerivAt_const (0 : ℝ) z
  | add p q hp hq =>
    simpa [map_add] using hp.add hq
  | mul_X p i hp =>
    have hXi : HasDerivAt (fun t : ℝ =>
        MvPolynomial.eval (fun j => ((x j : ℝ) : ℂ)) (rotPoly (smWeylBosMat g t) (X i)))
        (MvPolynomial.eval (fun j => ((x j : ℝ) : ℂ)) (smBosGenPoly g (X i))) 0 := by
      have hfun : (fun t : ℝ =>
          MvPolynomial.eval (fun j => ((x j : ℝ) : ℂ)) (rotPoly (smWeylBosMat g t) (X i))) =
          fun t : ℝ => ∑ j : Fin 43, ((smWeylBosMat g t j i : ℝ) : ℂ) * ((x j : ℝ) : ℂ) :=
        funext fun t => by simp [rotPoly_X]
      rw [hfun]
      have hd := HasDerivAt.fun_sum (u := Finset.univ) fun j _ =>
        ((((hasDerivAt_pi.mp (hasDerivAt_pi.mp (smWeylBosMat_hasDerivAt g 0) j)) i).ofReal_comp).mul_const
          ((x j : ℝ) : ℂ))
      have hval : ∑ j : Fin 43,
          ((((-smBosGenMat g) * smWeylBosMat g 0) j i : ℝ) : ℂ) * ((x j : ℝ) : ℂ) =
          MvPolynomial.eval (fun j => ((x j : ℝ) : ℂ)) (smBosGenPoly g (X i)) := by
        simp only [smBosGenPoly_X, map_sum, map_mul, eval_C, eval_X, smWeylBosMat_zero, mul_one,
          Matrix.neg_apply]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hanti : smBosGenMat g i j = -smBosGenMat g j i := by
          have := congrFun (congrFun (smBosGenMat_antisymm g) j) i; simpa using this
        rw [hanti]
      simpa only [smWeylBosMat_zero, mul_one, Matrix.neg_apply, Complex.ofReal_neg, neg_mul,
        Finset.sum_neg_distrib] using (hval ▸ hd)
    have hmul := hp.mul hXi
    have h0 : MvPolynomial.eval (fun j => ((x j : ℝ) : ℂ)) (rotPoly (smWeylBosMat g 0) p) =
        MvPolynomial.eval (fun j => ((x j : ℝ) : ℂ)) p := by simp [smWeylBosMat_zero, rotPoly_one]
    have h0X : MvPolynomial.eval (fun j => ((x j : ℝ) : ℂ)) (rotPoly (smWeylBosMat g 0) (X i)) =
        ((x i : ℝ) : ℂ) := by simp [smWeylBosMat_zero, rotPoly_one]
    simpa only [map_mul, smBosGenPoly_mul, map_add, eval_X, h0, h0X] using hmul

/-- **Exact potential invariance:** every remnant Gauss generator annihilates `smMomPotential P`
under `IsPhysicalGaugeParams P`. -/
theorem smBosGenPoly_smMomPotential (P : SmParams) (hP : IsPhysicalGaugeParams P) (g : Fin 12) :
    smBosGenPoly g (smMomPotential P) = 0 := by
  refine mvpoly_eq_zero_of_eval_real fun x => ?_
  have hd := hasDerivAt_eval_rotPoly_zero g (smMomPotential P) x
  have hconst : (fun t : ℝ =>
      MvPolynomial.eval (fun i => ((x i : ℝ) : ℂ))
        (rotPoly (smWeylBosMat g t) (smMomPotential P))) =
      fun _ => MvPolynomial.eval (fun i => ((x i : ℝ) : ℂ)) (smMomPotential P) :=
    funext fun t => by rw [rotPoly_smMomPotential P hP g t]
  rw [hconst] at hd
  exact hd.unique (hasDerivAt_const 0 _)

private theorem smBosGenPoly_comm_momOp_sq (g : Fin 12) (p : MvPolynomial (Fin 43) ℂ) :
    smBosGenPoly g (∑ m : Fin 40, momOp (smQCoord m) (momOp (smQCoord m) p)) =
      ∑ m : Fin 40, momOp (smQCoord m) (momOp (smQCoord m) (smBosGenPoly g p)) := by
  have hcomm_pderiv : ∀ (i : Fin 43) (q : MvPolynomial (Fin 43) ℂ),
      pderiv i (smBosGenPoly g q) - smBosGenPoly g (pderiv i q) =
        ∑ r : Fin 43, C ((smBosGenMat g r i : ℝ) : ℂ) * pderiv r q := by
    intro i q
    unfold smBosGenPoly
    simp only [LinearMap.sum_apply, LinearMap.comp_apply, Derivation.coeFn_coe,
      LinearMap.mulLeft_apply, map_sum, pderiv_mul, pderiv_C, zero_mul, zero_add]
    have hpc : ∀ r : Fin 43, pderiv i (pderiv r q) = pderiv r (pderiv i q) := fun r => by
      induction q using MvPolynomial.induction_on with
      | C z => simp
      | add a b ha hb => simp [map_add, ha, hb]
      | mul_X a k ha =>
        simp only [pderiv_mul, pderiv_X, map_add, ha, Pi.single_apply]
        by_cases h1 : k = r <;> by_cases h2 : k = i
        · subst h1; simp [h2]
        · subst h1; simp [h2]
        · subst h2; simp [h1]
        · simp [h1, h2]
    simp_rw [pderiv_X, Pi.single_apply, hpc, Finset.sum_add_distrib]
    rw [add_sub_cancel_right]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp only [mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true]
  have hmom : ∀ m : Fin 40, ∀ q : MvPolynomial (Fin 43) ℂ,
      smBosGenPoly g (momOp (smQCoord m) q) =
        momOp (smQCoord m) (smBosGenPoly g q) -
          ∑ l : Fin 40, C ((smBosGenMat g (smQCoord l) (smQCoord m) : ℝ) : ℂ) *
            momOp (smQCoord l) q := by
    intro m q
    have hmo : ∀ (i : Fin 43) (w : MvPolynomial (Fin 43) ℂ),
        momOp i w = (-Complex.I) • (pderiv i w - ((1 / 2 : ℝ) : ℂ) • (X i * w)) := fun _ _ => rfl
    have hcp := hcomm_pderiv (smQCoord m) q
    have hsumQ_d : ∑ r : Fin 43, C ((smBosGenMat g r (smQCoord m) : ℝ) : ℂ) * pderiv r q =
        ∑ l : Fin 40, C ((smBosGenMat g (smQCoord l) (smQCoord m) : ℝ) : ℂ) *
          pderiv (smQCoord l) q := by
      let emb : Fin 40 → Fin 43 := smQCoord
      rw [← Finset.sum_subset (s₁ := Finset.univ.image emb) (Finset.subset_univ _)]
      · rw [Finset.sum_image (fun x _ y _ h => Fin.ext (by
          have := congrArg Fin.val h; dsimp [emb, smQCoord] at this; omega))]
      · intro r _ hr
        have hlt : r.val < 3 := by
          by_contra hge; push_neg at hge
          exact hr (Finset.mem_image.mpr ⟨⟨r.val - 3, by omega⟩, Finset.mem_univ _,
            Fin.ext (by dsimp [emb, smQCoord]; omega)⟩)
        have hz : smBosGenMat g r (smQCoord m) = 0 := by simp [smBosGenMat, hlt]
        simp [hz]
    have hsumQ_x : ∑ s : Fin 43, C ((smBosGenMat g (smQCoord m) s : ℝ) : ℂ) * X s =
        -∑ l : Fin 40, C ((smBosGenMat g (smQCoord l) (smQCoord m) : ℝ) : ℂ) * X (smQCoord l) := by
      rw [← Finset.sum_neg_distrib]
      let emb : Fin 40 → Fin 43 := smQCoord
      rw [← Finset.sum_subset (s₁ := Finset.univ.image emb) (Finset.subset_univ _)]
      · rw [Finset.sum_image (fun x _ y _ h => Fin.ext (by
          have := congrArg Fin.val h; dsimp [emb, smQCoord] at this; omega))]
        refine Finset.sum_congr rfl fun l _ => ?_
        have hanti : smBosGenMat g (smQCoord m) (smQCoord l) =
            -smBosGenMat g (smQCoord l) (smQCoord m) := by
          have := congrFun (congrFun (smBosGenMat_antisymm g) (smQCoord l)) (smQCoord m)
          simpa using this
        simp [hanti, emb]
      · intro s _ hs
        have hlt : s.val < 3 := by
          by_contra hge; push_neg at hge
          exact hs (Finset.mem_image.mpr ⟨⟨s.val - 3, by omega⟩, Finset.mem_univ _,
            Fin.ext (by dsimp [emb, smQCoord]; omega)⟩)
        have hz : smBosGenMat g (smQCoord m) s = 0 := by
          have hanti : smBosGenMat g (smQCoord m) s = -smBosGenMat g s (smQCoord m) := by
            have := congrFun (congrFun (smBosGenMat_antisymm g) s) (smQCoord m); simpa using this
          rw [hanti]; simp [smBosGenMat, hlt]
        simp [hz]
    rw [hmo, hmo, map_smul, map_sub, map_smul, smBosGenPoly_mul, smBosGenPoly_X]
    simp_rw [hmo]
    rw [hsumQ_x]
    have hp' : smBosGenPoly g (pderiv (smQCoord m) q) =
        pderiv (smQCoord m) (smBosGenPoly g q) -
          ∑ l : Fin 40, C ((smBosGenMat g (smQCoord l) (smQCoord m) : ℝ) : ℂ) *
            pderiv (smQCoord l) q := by linear_combination -hcp - hsumQ_d
    rw [hp']
    simp only [MvPolynomial.smul_eq_C_mul, mul_sub, mul_add, neg_mul, Finset.mul_sum,
      Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    have hsub : ∀ (a b c d : MvPolynomial (Fin 43) ℂ), (a - b) - (c + d) = (a - d) - (b + c) :=
      fun _ _ _ _ => by ring
    rw [hsub]; congr 1
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun l _ => by ring
  rw [map_sum]
  have h1 : ∀ m : Fin 40,
      smBosGenPoly g (momOp (smQCoord m) (momOp (smQCoord m) p)) =
        momOp (smQCoord m) (momOp (smQCoord m) (smBosGenPoly g p)) -
        ∑ l : Fin 40, C ((smBosGenMat g (smQCoord l) (smQCoord m) : ℝ) : ℂ) *
          (momOp (smQCoord m) (momOp (smQCoord l) p) +
           momOp (smQCoord l) (momOp (smQCoord m) p)) := fun m => by
    rw [hmom m, hmom m, map_sub, map_sum]
    have hmul : ∀ l : Fin 40,
        momOp (smQCoord m) (C ((smBosGenMat g (smQCoord l) (smQCoord m) : ℝ) : ℂ) *
          momOp (smQCoord l) p) =
        C ((smBosGenMat g (smQCoord l) (smQCoord m) : ℝ) : ℂ) *
          momOp (smQCoord m) (momOp (smQCoord l) p) := fun l => by
      simp only [BookProof.YangMillsHermite.momOp_apply, pderiv_mul, pderiv_C, zero_mul, zero_add,
        MvPolynomial.smul_eq_C_mul]
      ring
    simp_rw [hmul, mul_add, Finset.sum_add_distrib]
    exact sub_sub _ _ _
  simp_rw [h1, Finset.sum_sub_distrib]
  suffices hzero : ∑ m : Fin 40, ∑ l : Fin 40,
      C ((smBosGenMat g (smQCoord l) (smQCoord m) : ℝ) : ℂ) *
        (momOp (smQCoord m) (momOp (smQCoord l) p) +
         momOp (smQCoord l) (momOp (smQCoord m) p)) = 0 by
    rw [hzero, sub_zero]
  have hneg : ∑ m : Fin 40, ∑ l : Fin 40,
      C ((smBosGenMat g (smQCoord l) (smQCoord m) : ℝ) : ℂ) *
        (momOp (smQCoord m) (momOp (smQCoord l) p) +
         momOp (smQCoord l) (momOp (smQCoord m) p)) =
      -∑ m : Fin 40, ∑ l : Fin 40,
      C ((smBosGenMat g (smQCoord l) (smQCoord m) : ℝ) : ℂ) *
        (momOp (smQCoord m) (momOp (smQCoord l) p) +
         momOp (smQCoord l) (momOp (smQCoord m) p)) := by
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    have hanti : smBosGenMat g (smQCoord m) (smQCoord l) =
        -smBosGenMat g (smQCoord l) (smQCoord m) := by
      have := congrFun (congrFun (smBosGenMat_antisymm g) (smQCoord l)) (smQCoord m)
      simpa using this
    conv_lhs => rw [hanti]
    rw [Complex.ofReal_neg, map_neg, neg_mul]
    rw [show momOp (smQCoord l) (momOp (smQCoord m) p) + momOp (smQCoord m) (momOp (smQCoord l) p) =
      momOp (smQCoord m) (momOp (smQCoord l) p) + momOp (smQCoord l) (momOp (smQCoord m) p) from
      add_comm _ _]
  have h2 : (2 : ℂ) • (∑ m : Fin 40, ∑ l : Fin 40,
      C ((smBosGenMat g (smQCoord l) (smQCoord m) : ℝ) : ℂ) *
        (momOp (smQCoord m) (momOp (smQCoord l) p) +
         momOp (smQCoord l) (momOp (smQCoord m) p))) = 0 := by
    rw [two_smul]; exact add_eq_zero_iff_eq_neg.mpr hneg
  exact (smul_eq_zero.mp h2).resolve_left (by norm_num)

private theorem smMomContModel_innerHam_pgLp (P : SmParams) (q : MvPolynomial (Fin 43) ℂ) :
    (smMomContModel P).innerHam ⟨pgLp q, ⟨q, rfl⟩⟩ =
      pgLp (((1 / 2 : ℝ) : ℂ) •
        ((∑ m : Fin 40, momOp (smQCoord m) (momOp (smQCoord m) q)) +
          ((2 : ℂ) • smMomPotential P) * q)) := by
  rw [BookProof.SmMomContFullEsa.model_innerHam_apply]
  have hpot : ∑ j : Fin 94,
      ((fieldOp (smMomContModel P) j (fieldOp (smMomContModel P) j ⟨pgLp q, ⟨q, rfl⟩⟩) :
        polyGaussCore (d := 43)) : L2d 43) = pgLp (((2 : ℂ) • smMomPotential P) * q) := by
    have heq : (∑ j : Fin 94, (smMomContModel P).form j * (smMomContModel P).form j) =
        (2 : ℂ) • smMomPotential P := by
      simp only [smMomContModel, smMomPotential, smul_smul, sq]; norm_num
    rw [← heq, Finset.sum_mul, pgLp_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hf1 : fieldOp (smMomContModel P) j ⟨pgLp q, ⟨q, rfl⟩⟩ =
        ⟨pgLp ((smMomContModel P).form j * q), ⟨_, rfl⟩⟩ :=
      Subtype.ext (coreRepPoly_op_pgLp (YangMillsHermite.mulOp ((smMomContModel P).form j)) q)
    rw [hf1]
    have hf2 : ((fieldOp (smMomContModel P) j
        ⟨pgLp ((smMomContModel P).form j * q), ⟨_, rfl⟩⟩ : polyGaussCore (d := 43)) : L2d 43) =
        pgLp ((smMomContModel P).form j * ((smMomContModel P).form j * q)) :=
      coreRepPoly_op_pgLp (YangMillsHermite.mulOp ((smMomContModel P).form j)) _
    rw [hf2, mul_assoc]
  have hpi : ∀ m : Fin 40,
      piL (smMomContModel P) m (piOp (smMomContModel P) m ⟨pgLp q, ⟨q, rfl⟩⟩) =
        pgLp (momOp (smQCoord m) (momOp (smQCoord m) q)) := fun m => by
    have h1 : piOp (smMomContModel P) m ⟨pgLp q, ⟨q, rfl⟩⟩ =
        ⟨pgLp (momOp (smQCoord m) q), ⟨_, rfl⟩⟩ :=
      Subtype.ext (coreRepPoly_op_pgLp (momOp (smQCoord m)) q)
    rw [h1]
    exact coreRepPoly_op_pgLp (momOp (smQCoord m)) _
  simp_rw [hpi, hpot]
  change _ = pgLp _
  rw [← pgLp_sum, ← pgLp_add, ← pgLp_smul]

/-- **Exact infinitesimal bosonic gauge invariance:** `[smBosGenOp g, h_B^cont] = 0` on
`polyGaussCore (d := 43)`. -/
theorem smBosGenOp_comm_innerHam (P : SmParams) (hP : IsPhysicalGaugeParams P)
    (g : Fin 12) (u : polyGaussCore (d := 43)) :
    (smBosGenOp g ⟨(smMomContModel P).innerHam u, by
        obtain ⟨p, hp⟩ := u.2
        have hu : u = ⟨pgLp p, ⟨p, rfl⟩⟩ := Subtype.ext hp.symm
        rw [hu, smMomContModel_innerHam_pgLp]
        exact ⟨_, rfl⟩⟩ : L2d 43) =
      (smMomContModel P).innerHam (smBosGenOp g u) := by
  obtain ⟨p, hp⟩ := u.2
  have hu : u = ⟨pgLp p, ⟨p, rfl⟩⟩ := Subtype.ext hp.symm
  subst hu
  have hgen : smBosGenOp g ⟨pgLp p, ⟨p, rfl⟩⟩ = ⟨pgLp (smBosGenPoly g p), ⟨_, rfl⟩⟩ :=
    Subtype.ext (smBosGenOp_pgLp g p)
  have hH_eq : (⟨(smMomContModel P).innerHam ⟨pgLp p, ⟨p, rfl⟩⟩, by
      rw [smMomContModel_innerHam_pgLp]; exact ⟨_, rfl⟩⟩ : polyGaussCore (d := 43)) =
      ⟨pgLp (((1 / 2 : ℝ) : ℂ) •
        ((∑ m : Fin 40, momOp (smQCoord m) (momOp (smQCoord m) p)) +
          ((2 : ℂ) • smMomPotential P) * p)), ⟨_, rfl⟩⟩ :=
    Subtype.ext (smMomContModel_innerHam_pgLp P p)
  rw [hH_eq, hgen, smBosGenOp_pgLp, smMomContModel_innerHam_pgLp P (smBosGenPoly g p)]
  refine congrArg pgLp ?_
  rw [map_smul, map_add, smBosGenPoly_comm_momOp_sq g p, smBosGenPoly_mul,
    smul_mul_assoc, map_smul, smBosGenPoly_smMomPotential P hP g, smul_zero, zero_mul, zero_add]

private theorem smIdx_su3 (x : Fin 12) (hx : x.val < 8) :
    smIdxEquiv x = Sum.inl ⟨x.val, hx⟩ :=
  Equiv.apply_eq_iff_eq_symm_apply.mpr <| Fin.ext <| by
    simp [smIdxEquiv, finSumFinEquiv_apply_left]

private theorem smIdx_su2 (x : Fin 12) (hx : 8 ≤ x.val ∧ x.val < 11) :
    smIdxEquiv x = Sum.inr (Sum.inl ⟨x.val - 8, by omega⟩) :=
  Equiv.apply_eq_iff_eq_symm_apply.mpr <| Fin.ext <| by
    simp [smIdxEquiv, finSumFinEquiv_apply_right, finSumFinEquiv_apply_left]; omega

private theorem smIdx_u1 (x : Fin 12) (hx : x.val = 11) :
    smIdxEquiv x = Sum.inr (Sum.inr ⟨0, by omega⟩) :=
  Equiv.apply_eq_iff_eq_symm_apply.mpr <| Fin.ext <| by
    simp [smIdxEquiv, finSumFinEquiv_apply_right]; omega

private theorem smStruct_su3_eq (x y z : Fin 12) (hx : x.val < 8) (hy : y.val < 8)
    (hz : z.val < 8) :
    smStruct su3Fabc x y z = su3Fabc ⟨x.val, hx⟩ ⟨y.val, hy⟩ ⟨z.val, hz⟩ := by
  simp [smStruct, smIdx_su3 x hx, smIdx_su3 y hy, smIdx_su3 z hz, BookProof.SmBrstGhost.sumStruct]

private theorem smStruct_su2_eq (x y z : Fin 12) (hx : 8 ≤ x.val ∧ x.val < 11)
    (hy : 8 ≤ y.val ∧ y.val < 11) (hz : 8 ≤ z.val ∧ z.val < 11) :
    smStruct su3Fabc x y z =
      su2Struct ⟨x.val - 8, by omega⟩ ⟨y.val - 8, by omega⟩ ⟨z.val - 8, by omega⟩ := by
  simp [smStruct, smIdx_su2 x hx, smIdx_su2 y hy, smIdx_su2 z hz, BookProof.SmBrstGhost.sumStruct]

private theorem smStruct_zero_su3 (x y z : Fin 12)
    (hnot : ¬ (x.val < 8 ∧ y.val < 8 ∧ z.val < 8)) (hor : x.val < 8 ∨ y.val < 8 ∨ z.val < 8) :
    smStruct su3Fabc x y z = 0 := by
  have hcase : ∀ w : Fin 12, (w.val < 8 ∧ ∃ v, smIdxEquiv w = Sum.inl v) ∨
      (¬ w.val < 8 ∧ ∃ v, smIdxEquiv w = Sum.inr v) := fun w => by
    by_cases hw : w.val < 8
    · exact Or.inl ⟨hw, _, smIdx_su3 w hw⟩
    · by_cases hw2 : w.val < 11
      · exact Or.inr ⟨hw, _, smIdx_su2 w ⟨by omega, hw2⟩⟩
      · exact Or.inr ⟨hw, _, smIdx_u1 w (by omega)⟩
  rcases hcase x with ⟨hx, vx, hvx⟩ | ⟨hx, vx, hvx⟩ <;>
  rcases hcase y with ⟨hy, vy, hvy⟩ | ⟨hy, vy, hvy⟩ <;>
  rcases hcase z with ⟨hz, vz, hvz⟩ | ⟨hz, vz, hvz⟩ <;>
  try (exfalso; exact hnot ⟨hx, hy, hz⟩)
  all_goals try (exfalso; omega)
  all_goals simp [smStruct, hvx, hvy, hvz, BookProof.SmBrstGhost.sumStruct]

private theorem smStruct_zero_su2 (x y z : Fin 12)
    (hnot : ¬ ((8 ≤ x.val ∧ x.val < 11) ∧ (8 ≤ y.val ∧ y.val < 11) ∧ (8 ≤ z.val ∧ z.val < 11)))
    (hor : (8 ≤ x.val ∧ x.val < 11) ∨ (8 ≤ y.val ∧ y.val < 11) ∨ (8 ≤ z.val ∧ z.val < 11)) :
    smStruct su3Fabc x y z = 0 := by
  have hcase : ∀ w : Fin 12,
      (w.val < 8 ∧ ∃ v, smIdxEquiv w = Sum.inl v) ∨
      ((8 ≤ w.val ∧ w.val < 11) ∧ ∃ v, smIdxEquiv w = Sum.inr (Sum.inl v)) ∨
      (w.val = 11 ∧ ∃ v, smIdxEquiv w = Sum.inr (Sum.inr v)) := fun w => by
    by_cases hw : w.val < 8
    · exact Or.inl ⟨hw, _, smIdx_su3 w hw⟩
    · by_cases hw2 : w.val < 11
      · exact Or.inr (Or.inl ⟨⟨by omega, hw2⟩, _, smIdx_su2 w ⟨by omega, hw2⟩⟩)
      · exact Or.inr (Or.inr ⟨by omega, _, smIdx_u1 w (by omega)⟩)
  rcases hcase x with ⟨hx, vx, hvx⟩ | ⟨hx, vx, hvx⟩ | ⟨hx, vx, hvx⟩ <;>
  rcases hcase y with ⟨hy, vy, hvy⟩ | ⟨hy, vy, hvy⟩ | ⟨hy, vy, hvy⟩ <;>
  rcases hcase z with ⟨hz, vz, hvz⟩ | ⟨hz, vz, hvz⟩ | ⟨hz, vz, hvz⟩ <;>
  try (exfalso; exact hnot ⟨hx, hy, hz⟩)
  all_goals try (exfalso; omega)
  all_goals simp [smStruct, hvx, hvy, hvz, BookProof.SmBrstGhost.sumStruct]

private theorem weylHypercharge_eq_of_smWeylGen1P_ne_zero (g : Fin 12) (x y : SmMatterIndex)
    (hne : smWeylGen1P g x y ≠ 0) : weylHypercharge x.2.1 = weylHypercharge y.2.1 := by
  unfold smWeylGen1P at hne
  by_cases h1 : g.val < 8
  · rw [dif_pos h1] at hne
    by_cases hxy : x.1 = y.1 ∧ x.2.2 = y.2.2
    · rw [if_pos hxy] at hne
      cases hx : x.2.1 <;> cases hy : y.2.1 <;> simp only [hx, hy] at hne ⊢
      all_goals first | rfl | exact absurd rfl hne
    · rw [if_neg hxy] at hne; exact absurd rfl hne
  · rw [dif_neg h1] at hne
    by_cases h2 : g.val < 11
    · rw [dif_pos h2] at hne
      by_cases hxy : x.1 = y.1 ∧ x.2.2 = y.2.2
      · rw [if_pos hxy] at hne
        cases hx : x.2.1 <;> cases hy : y.2.1 <;> simp only [hx, hy] at hne ⊢
        all_goals first | rfl | exact absurd rfl hne
      · rw [if_neg hxy] at hne; exact absurd rfl hne
    · rw [dif_neg h2] at hne
      by_cases hxy : x.1 = y.1 ∧ x.2.2 = y.2.2
      · rw [if_pos hxy] at hne
        by_cases heq : x.2.1 = y.2.1
        · rw [heq]
        · rw [if_neg heq] at hne; exact absurd rfl hne
      · rw [if_neg hxy] at hne; exact absurd rfl hne

private theorem smWeylGen1P_eq_of_u1 (u : Fin 12) (hu : u.val = 11) (a b : SmMatterIndex) :
    smWeylGen1P u a b = if a = b then (weylHypercharge a.2.1 : ℂ) else 0 := by
  unfold smWeylGen1P
  rw [dif_neg (by omega), dif_neg (by omega)]
  by_cases hab : a = b
  · subst hab; rw [if_pos ⟨rfl, rfl⟩, if_pos rfl, if_pos rfl]
  · rw [if_neg hab]
    by_cases h0 : a.1 = b.1 ∧ a.2.2 = b.2.2
    · rw [if_pos h0]
      have hne : a.2.1 ≠ b.2.1 := fun hs => hab (Prod.ext h0.1 (Prod.ext hs h0.2))
      rw [if_neg hne]
    · rw [if_neg h0]

/-- **The 12 fermionic one-particle generators close with `smStruct su3Fabc`.** -/
theorem smWeylGen1P_closes :
    ∀ a b : Fin 12,
      smWeylGen1P a * smWeylGen1P b - smWeylGen1P b * smWeylGen1P a =
        Complex.I • ∑ c : Fin 12, (smStruct su3Fabc a b c : ℂ) • smWeylGen1P c := by
  have hsu3_sum : ∀ (g₁ g₂ : Fin 12) (h1 : g₁.val < 8) (h2 : g₂.val < 8) (x y : SmMatterIndex),
      x.1 = y.1 ∧ x.2.2 = y.2.2 →
      (smWeylGen1P g₁ * smWeylGen1P g₂) x y =
        match x.2.1, y.2.1 with
        | .Q c₁ s₁, .Q c₂ s₂ =>
            if s₁ = s₂ then (su3gen ⟨g₁.val, h1⟩ * su3gen ⟨g₂.val, h2⟩) c₁ c₂ else 0
        | .uR c₁, .uR c₂ => (su3gen ⟨g₁.val, h1⟩ * su3gen ⟨g₂.val, h2⟩) c₁ c₂
        | .dR c₁, .dR c₂ => (su3gen ⟨g₁.val, h1⟩ * su3gen ⟨g₂.val, h2⟩) c₁ c₂
        | _, _ => 0 := by
    intro g₁ g₂ h1 h2 x y hxy
    rw [Matrix.mul_apply]
    cases hx : x.2.1 <;> cases hy : y.2.1 <;> dsimp only
    all_goals try (
      refine Finset.sum_eq_zero fun k _ => ?_
      simp only [smWeylGen1P, dif_pos h1, dif_pos h2]
      by_cases hk1 : x.1 = k.1 ∧ x.2.2 = k.2.2
      · have hk2 : k.1 = y.1 ∧ k.2.2 = y.2.2 := ⟨hk1.1.symm.trans hxy.1, hk1.2.symm.trans hxy.2⟩
        rw [if_pos hk1, if_pos hk2, hx, hy]
        cases k.2.1 <;> simp
      · rw [if_neg hk1, zero_mul])
    · rename_i c₁ s₁ c₂ s₂
      by_cases hs : s₁ = s₂
      · subst hs; rw [if_pos rfl, Matrix.mul_apply]
        let emb : Fin 3 → SmMatterIndex := fun c => (x.1, .Q c s₁, x.2.2)
        rw [← Finset.sum_subset (s₁ := Finset.univ.image emb) (Finset.subset_univ _)]
        · rw [Finset.sum_image (g := emb) (f := fun k => smWeylGen1P g₁ x k * smWeylGen1P g₂ k y)
              (fun u _ v _ huv => by
                have := congrArg (fun z : SmMatterIndex => z.2.1) huv; cases this; rfl)]
          refine Finset.sum_congr rfl fun c _ => by
            simp [smWeylGen1P, h1, h2, hx, hy, hxy, emb]
        · intro k _ hk
          simp only [smWeylGen1P, dif_pos h1, dif_pos h2]
          by_cases hk0 : x.1 = k.1 ∧ x.2.2 = k.2.2
          · rw [if_pos hk0, hx]
            cases hks : k.2.1 <;> simp [hk0, hks]
            rename_i c s'
            by_cases hss : s₁ = s'
            · subst hss; exact absurd (Finset.mem_image.mpr ⟨c, Finset.mem_univ _,
                Prod.ext hk0.1 (Prod.ext hks.symm hk0.2)⟩) hk
            · simp [hss]
          · rw [if_neg hk0, zero_mul]
      · rw [if_neg hs]
        refine Finset.sum_eq_zero fun k _ => ?_
        simp only [smWeylGen1P, dif_pos h1, dif_pos h2]
        by_cases hk0 : x.1 = k.1 ∧ x.2.2 = k.2.2
        · have hk2 : k.1 = y.1 ∧ k.2.2 = y.2.2 := ⟨hk0.1.symm.trans hxy.1, hk0.2.symm.trans hxy.2⟩
          rw [if_pos hk0, if_pos hk2, hx, hy]
          cases k.2.1 <;> simp
          rename_i c s'
          by_cases hss : s₁ = s'
          · subst hss; simp [hs]
          · simp [hss]
        · rw [if_neg hk0, zero_mul]
    · rename_i c₁ c₂
      rw [Matrix.mul_apply]
      let emb : Fin 3 → SmMatterIndex := fun c => (x.1, .uR c, x.2.2)
      rw [← Finset.sum_subset (s₁ := Finset.univ.image emb) (Finset.subset_univ _)]
      · rw [Finset.sum_image (g := emb) (f := fun k => smWeylGen1P g₁ x k * smWeylGen1P g₂ k y)
            (fun u _ v _ huv => by
              have := congrArg (fun z : SmMatterIndex => z.2.1) huv; cases this; rfl)]
        refine Finset.sum_congr rfl fun c _ => by
          simp [smWeylGen1P, h1, h2, hx, hy, hxy, emb]
      · intro k _ hk
        simp only [smWeylGen1P, dif_pos h1, dif_pos h2]
        by_cases hk0 : x.1 = k.1 ∧ x.2.2 = k.2.2
        · rw [if_pos hk0, hx]
          cases hks : k.2.1 <;> simp [hk0, hks]
          rename_i c; exact absurd (Finset.mem_image.mpr ⟨c, Finset.mem_univ _,
            Prod.ext hk0.1 (Prod.ext hks.symm hk0.2)⟩) hk
        · rw [if_neg hk0, zero_mul]
    · rename_i c₁ c₂
      rw [Matrix.mul_apply]
      let emb : Fin 3 → SmMatterIndex := fun c => (x.1, .dR c, x.2.2)
      rw [← Finset.sum_subset (s₁ := Finset.univ.image emb) (Finset.subset_univ _)]
      · rw [Finset.sum_image (g := emb) (f := fun k => smWeylGen1P g₁ x k * smWeylGen1P g₂ k y)
            (fun u _ v _ huv => by
              have := congrArg (fun z : SmMatterIndex => z.2.1) huv; cases this; rfl)]
        refine Finset.sum_congr rfl fun c _ => by
          simp [smWeylGen1P, h1, h2, hx, hy, hxy, emb]
      · intro k _ hk
        simp only [smWeylGen1P, dif_pos h1, dif_pos h2]
        by_cases hk0 : x.1 = k.1 ∧ x.2.2 = k.2.2
        · rw [if_pos hk0, hx]
          cases hks : k.2.1 <;> simp [hk0, hks]
          rename_i c; exact absurd (Finset.mem_image.mpr ⟨c, Finset.mem_univ _,
            Prod.ext hk0.1 (Prod.ext hks.symm hk0.2)⟩) hk
        · rw [if_neg hk0, zero_mul]
  have hsu2_sum : ∀ (g₁ g₂ : Fin 12) (h1 : ¬ g₁.val < 8 ∧ g₁.val < 11)
      (h2 : ¬ g₂.val < 8 ∧ g₂.val < 11) (x y : SmMatterIndex),
      x.1 = y.1 ∧ x.2.2 = y.2.2 →
      (smWeylGen1P g₁ * smWeylGen1P g₂) x y =
        match x.2.1, y.2.1 with
        | .Q c₁ s₁, .Q c₂ s₂ =>
            if c₁ = c₂ then (su2gen ⟨g₁.val - 8, by omega⟩ * su2gen ⟨g₂.val - 8, by omega⟩) s₁ s₂ else 0
        | .L s₁, .L s₂ => (su2gen ⟨g₁.val - 8, by omega⟩ * su2gen ⟨g₂.val - 8, by omega⟩) s₁ s₂
        | _, _ => 0 := by
    intro g₁ g₂ h1 h2 x y hxy
    rw [Matrix.mul_apply]
    cases hx : x.2.1 <;> cases hy : y.2.1 <;> dsimp only
    all_goals try (
      refine Finset.sum_eq_zero fun k _ => ?_
      simp only [smWeylGen1P, dif_neg h1.1, dif_pos h1.2, dif_neg h2.1, dif_pos h2.2]
      by_cases hk1 : x.1 = k.1 ∧ x.2.2 = k.2.2
      · have hk2 : k.1 = y.1 ∧ k.2.2 = y.2.2 := ⟨hk1.1.symm.trans hxy.1, hk1.2.symm.trans hxy.2⟩
        rw [if_pos hk1, if_pos hk2, hx, hy]
        cases k.2.1 <;> simp
      · rw [if_neg hk1, zero_mul])
    · rename_i c₁ s₁ c₂ s₂
      by_cases hc : c₁ = c₂
      · subst hc; rw [if_pos rfl, Matrix.mul_apply]
        let emb : Fin 2 → SmMatterIndex := fun s => (x.1, .Q c₁ s, x.2.2)
        rw [← Finset.sum_subset (s₁ := Finset.univ.image emb) (Finset.subset_univ _)]
        · rw [Finset.sum_image (g := emb) (f := fun k => smWeylGen1P g₁ x k * smWeylGen1P g₂ k y)
              (fun u _ v _ huv => by
                have := congrArg (fun z : SmMatterIndex => z.2.1) huv; cases this; rfl)]
          refine Finset.sum_congr rfl fun s _ => by
            simp [smWeylGen1P, h1.1, h1.2, h2.1, h2.2, hx, hy, hxy, emb]
        · intro k _ hk
          simp only [smWeylGen1P, dif_neg h1.1, dif_pos h1.2, dif_neg h2.1, dif_pos h2.2]
          by_cases hk0 : x.1 = k.1 ∧ x.2.2 = k.2.2
          · rw [if_pos hk0, hx]
            cases hks : k.2.1 <;> simp [hk0, hks]
            rename_i c s'
            by_cases hcc : c₁ = c
            · subst hcc; exact absurd (Finset.mem_image.mpr ⟨s', Finset.mem_univ _,
                Prod.ext hk0.1 (Prod.ext hks.symm hk0.2)⟩) hk
            · simp [hcc]
          · rw [if_neg hk0, zero_mul]
      · rw [if_neg hc]
        refine Finset.sum_eq_zero fun k _ => ?_
        simp only [smWeylGen1P, dif_neg h1.1, dif_pos h1.2, dif_neg h2.1, dif_pos h2.2]
        by_cases hk0 : x.1 = k.1 ∧ x.2.2 = k.2.2
        · have hk2 : k.1 = y.1 ∧ k.2.2 = y.2.2 := ⟨hk0.1.symm.trans hxy.1, hk0.2.symm.trans hxy.2⟩
          rw [if_pos hk0, if_pos hk2, hx, hy]
          cases k.2.1 <;> simp
          rename_i c s'
          by_cases hcc : c₁ = c
          · subst hcc; simp [hc]
          · simp [hcc]
        · rw [if_neg hk0, zero_mul]
    · rename_i s₁ s₂
      rw [Matrix.mul_apply]
      let emb : Fin 2 → SmMatterIndex := fun s => (x.1, .L s, x.2.2)
      rw [← Finset.sum_subset (s₁ := Finset.univ.image emb) (Finset.subset_univ _)]
      · rw [Finset.sum_image (g := emb) (f := fun k => smWeylGen1P g₁ x k * smWeylGen1P g₂ k y)
            (fun u _ v _ huv => by
              have := congrArg (fun z : SmMatterIndex => z.2.1) huv; cases this; rfl)]
        refine Finset.sum_congr rfl fun s _ => by
          simp [smWeylGen1P, h1.1, h1.2, h2.1, h2.2, hx, hy, hxy, emb]
      · intro k _ hk
        simp only [smWeylGen1P, dif_neg h1.1, dif_pos h1.2, dif_neg h2.1, dif_pos h2.2]
        by_cases hk0 : x.1 = k.1 ∧ x.2.2 = k.2.2
        · rw [if_pos hk0, hx]
          cases hks : k.2.1 <;> simp [hk0, hks]
          rename_i s; exact absurd (Finset.mem_image.mpr ⟨s, Finset.mem_univ _,
            Prod.ext hk0.1 (Prod.ext hks.symm hk0.2)⟩) hk
        · rw [if_neg hk0, zero_mul]
  have hzero_off : ∀ (g₁ g₂ : Fin 12) (x y : SmMatterIndex),
      ¬ (x.1 = y.1 ∧ x.2.2 = y.2.2) → (smWeylGen1P g₁ * smWeylGen1P g₂) x y = 0 := by
    intro g₁ g₂ x y hxy
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases h1 : x.1 = k.1 ∧ x.2.2 = k.2.2
    · have h2 : ¬ (k.1 = y.1 ∧ k.2.2 = y.2.2) := fun h => hxy ⟨h1.1.trans h.1, h1.2.trans h.2⟩
      simp [smWeylGen1P, h2]
    · simp [smWeylGen1P, h1]
  have hcomm_32 : ∀ (g3 g2 : Fin 12) (h3 : g3.val < 8) (h2 : ¬ g2.val < 8 ∧ g2.val < 11),
      smWeylGen1P g3 * smWeylGen1P g2 = smWeylGen1P g2 * smWeylGen1P g3 := by
    intro g3 g2 h3 h2; ext x y
    by_cases hxy : x.1 = y.1 ∧ x.2.2 = y.2.2
    · rw [Matrix.mul_apply, Matrix.mul_apply]
      cases hx : x.2.1 <;> cases hy : y.2.1
      all_goals try (
        refine Eq.trans (Finset.sum_eq_zero fun k _ => ?_) (Finset.sum_eq_zero fun k _ => ?_).symm
        · simp only [smWeylGen1P, dif_pos h3, dif_neg h2.1, dif_pos h2.2]
          by_cases hk1 : x.1 = k.1 ∧ x.2.2 = k.2.2
          · have hk2 : k.1 = y.1 ∧ k.2.2 = y.2.2 := ⟨hk1.1.symm.trans hxy.1, hk1.2.symm.trans hxy.2⟩
            rw [if_pos hk1, if_pos hk2, hx, hy]; cases k.2.1 <;> simp
          · rw [if_neg hk1, zero_mul]
        · simp only [smWeylGen1P, dif_pos h3, dif_neg h2.1, dif_pos h2.2]
          by_cases hk1 : x.1 = k.1 ∧ x.2.2 = k.2.2
          · have hk2 : k.1 = y.1 ∧ k.2.2 = y.2.2 := ⟨hk1.1.symm.trans hxy.1, hk1.2.symm.trans hxy.2⟩
            rw [if_pos hk1, if_pos hk2, hx, hy]; cases k.2.1 <;> simp
          · rw [if_neg hk1, zero_mul]
        done)
      · rename_i c₁ s₁ c₂ s₂
        have hL : ∑ k : SmMatterIndex, smWeylGen1P g3 x k * smWeylGen1P g2 k y =
            su3gen ⟨g3.val, h3⟩ c₁ c₂ * su2gen ⟨g2.val - 8, by omega⟩ s₁ s₂ := by
          rw [Finset.sum_eq_single (x.1, .Q c₂ s₁, x.2.2)]
          · simp [smWeylGen1P, h3, h2.1, h2.2, hx, hy, hxy]
          · intro k _ hk; simp only [smWeylGen1P, dif_pos h3, dif_neg h2.1, dif_pos h2.2]
            by_cases hk0 : x.1 = k.1 ∧ x.2.2 = k.2.2
            · have hk2 : k.1 = y.1 ∧ k.2.2 = y.2.2 := ⟨hk0.1.symm.trans hxy.1, hk0.2.symm.trans hxy.2⟩
              rw [if_pos hk0, if_pos hk2, hx, hy]
              cases hks : k.2.1 <;> simp
              rename_i c s
              by_cases h1 : s₁ = s
              · by_cases h2' : c = c₂
                · exact absurd (show k = (x.1, .Q c₂ s₁, x.2.2) from
                    Prod.ext hk0.1.symm (Prod.ext (by rw [hks, h2', ← h1]) hk0.2.symm)) hk
                · simp [h2']
              · simp [h1]
            · rw [if_neg hk0, zero_mul]
          · intro h'; exact absurd (Finset.mem_univ _) h'
        have hR : ∑ k : SmMatterIndex, smWeylGen1P g2 x k * smWeylGen1P g3 k y =
            su2gen ⟨g2.val - 8, by omega⟩ s₁ s₂ * su3gen ⟨g3.val, h3⟩ c₁ c₂ := by
          rw [Finset.sum_eq_single (x.1, .Q c₁ s₂, x.2.2)]
          · simp [smWeylGen1P, h3, h2.1, h2.2, hx, hy, hxy]
          · intro k _ hk; simp only [smWeylGen1P, dif_pos h3, dif_neg h2.1, dif_pos h2.2]
            by_cases hk0 : x.1 = k.1 ∧ x.2.2 = k.2.2
            · have hk2 : k.1 = y.1 ∧ k.2.2 = y.2.2 := ⟨hk0.1.symm.trans hxy.1, hk0.2.symm.trans hxy.2⟩
              rw [if_pos hk0, if_pos hk2, hx, hy]
              cases hks : k.2.1 <;> simp
              rename_i c s
              by_cases h1 : c₁ = c
              · by_cases h2' : s = s₂
                · exact absurd (show k = (x.1, .Q c₁ s₂, x.2.2) from
                    Prod.ext hk0.1.symm (Prod.ext (by rw [hks, ← h1, h2']) hk0.2.symm)) hk
                · simp [h2']
              · simp [h1]
            · rw [if_neg hk0, zero_mul]
          · intro h'; exact absurd (Finset.mem_univ _) h'
        rw [hL, hR, mul_comm]
    · rw [hzero_off g3 g2 x y hxy, hzero_off g2 g3 x y hxy]
  have hcomm_u1 : ∀ (g u : Fin 12) (hu : u.val = 11),
      smWeylGen1P g * smWeylGen1P u = smWeylGen1P u * smWeylGen1P g := by
    intro g u hu; ext x y
    rw [Matrix.mul_apply, Matrix.mul_apply]
    simp_rw [smWeylGen1P_eq_of_u1 u hu, mul_ite, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq',
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    by_cases hne : smWeylGen1P g x y = 0
    · simp [hne]
    · rw [weylHypercharge_eq_of_smWeylGen1P_ne_zero g x y hne, mul_comm]
  intro a b; ext x y
  by_cases hxy : x.1 = y.1 ∧ x.2.2 = y.2.2
  · simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
    by_cases ha : a.val < 8 <;> by_cases hb : b.val < 8
    · rw [hsu3_sum a b ha hb x y hxy, hsu3_sum b a hb ha x y hxy]
      let emb8 : Fin 8 → Fin 12 := fun d => ⟨d.val, by omega⟩
      rw [← Finset.sum_subset (s₁ := Finset.univ.image emb8) (Finset.subset_univ _)]
      · rw [Finset.sum_image (g := emb8) (f := fun d => (smStruct su3Fabc a b d : ℂ) * smWeylGen1P d x y)
            (fun u _ v _ huv => Fin.ext (by
              have := congrArg (fun z : Fin 12 => z.val) huv; dsimp [emb8] at this; exact this)), Finset.mul_sum]
        cases hx : x.2.1 <;> cases hy : y.2.1
        all_goals try (simp [smWeylGen1P, hx, hy, hxy, emb8]; done)
        · rename_i c₁ s₁ c₂ s₂
          by_cases hs : s₁ = s₂
          · subst hs
            have h := congrFun (congrFun (su3gen_closes ⟨a.val, ha⟩ ⟨b.val, hb⟩) c₁) c₂
            simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul] at h
            simp only [ite_true]
            rw [h, Finset.mul_sum]
            refine Finset.sum_congr rfl fun d _ => by
              rw [smStruct_su3_eq a b (emb8 d) ha hb d.isLt]
              simp [smWeylGen1P, hxy, hx, hy, emb8, d.isLt]
          · simp [smWeylGen1P, hx, hy, hxy, emb8, hs]
        · rename_i c₁ c₂
          have h := congrFun (congrFun (su3gen_closes ⟨a.val, ha⟩ ⟨b.val, hb⟩) c₁) c₂
          simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul] at h
          rw [h, Finset.mul_sum]
          refine Finset.sum_congr rfl fun d _ => by
            rw [smStruct_su3_eq a b (emb8 d) ha hb d.isLt]
            simp [smWeylGen1P, hxy, hx, hy, emb8, d.isLt]
        · rename_i c₁ c₂
          have h := congrFun (congrFun (su3gen_closes ⟨a.val, ha⟩ ⟨b.val, hb⟩) c₁) c₂
          simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul] at h
          rw [h, Finset.mul_sum]
          refine Finset.sum_congr rfl fun d _ => by
            rw [smStruct_su3_eq a b (emb8 d) ha hb d.isLt]
            simp [smWeylGen1P, hxy, hx, hy, emb8, d.isLt]
      · intro d _ hd
        have hge : ¬ d.val < 8 := fun hlt =>
          hd (Finset.mem_image.mpr ⟨⟨d.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        rw [smStruct_zero_su3 a b d (by rintro ⟨_, _, h⟩; exact hge h) (Or.inl ha)]; simp
    · by_cases hb2 : b.val < 11
      · rw [hcomm_32 a b ha ⟨hb, hb2⟩, sub_self]
        symm; exact mul_eq_zero_of_right _ (Finset.sum_eq_zero fun d _ => by
          rw [smStruct_zero_su3 a b d (by rintro ⟨_, h, _⟩; exact hb h) (Or.inl ha)]; simp)
      · have hbu : b.val = 11 := by omega
        rw [hcomm_u1 a b hbu, sub_self]
        symm; exact mul_eq_zero_of_right _ (Finset.sum_eq_zero fun d _ => by
          rw [smStruct_zero_su3 a b d (by rintro ⟨_, h, _⟩; exact hb h) (Or.inl ha)]; simp)
    · by_cases ha2 : a.val < 11
      · rw [hcomm_32 b a hb ⟨ha, ha2⟩, sub_self]
        symm; exact mul_eq_zero_of_right _ (Finset.sum_eq_zero fun d _ => by
          rw [smStruct_zero_su3 a b d (by rintro ⟨h, _, _⟩; exact ha h) (Or.inr (Or.inl hb))]; simp)
      · have hau : a.val = 11 := by omega
        rw [hcomm_u1 b a hau, sub_self]
        symm; exact mul_eq_zero_of_right _ (Finset.sum_eq_zero fun d _ => by
          rw [smStruct_zero_su3 a b d (by rintro ⟨h, _, _⟩; exact ha h) (Or.inr (Or.inl hb))]; simp)
    · by_cases ha2 : a.val < 11 <;> by_cases hb2 : b.val < 11
      · rw [hsu2_sum a b ⟨ha, ha2⟩ ⟨hb, hb2⟩ x y hxy, hsu2_sum b a ⟨hb, hb2⟩ ⟨ha, ha2⟩ x y hxy]
        let emb3 : Fin 3 → Fin 12 := fun d => ⟨8 + d.val, by omega⟩
        rw [← Finset.sum_subset (s₁ := Finset.univ.image emb3) (Finset.subset_univ _)]
        · rw [Finset.sum_image (g := emb3) (f := fun d => (smStruct su3Fabc a b d : ℂ) * smWeylGen1P d x y)
            (fun u _ v _ huv => Fin.ext (by have := congrArg Fin.val huv; dsimp [emb3] at this; omega)), Finset.mul_sum]
          cases hx : x.2.1 <;> cases hy : y.2.1
          · rename_i c₁ s₁ c₂ s₂
            by_cases hc : c₁ = c₂
            · subst hc
              have h := congrFun (congrFun (su2gen_closes ⟨a.val - 8, by omega⟩
                ⟨b.val - 8, by omega⟩) s₁) s₂
              simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul] at h
              simp only [ite_true]
              rw [h, Finset.mul_sum]
              refine Finset.sum_congr rfl fun d _ => by
                rw [smStruct_su2_eq a b (emb3 d) ⟨by omega, ha2⟩ ⟨by omega, hb2⟩
                  ⟨by dsimp [emb3]; omega, by dsimp [emb3]; omega⟩]
                have hd : (⟨(emb3 d).val - 8, by dsimp [emb3]; omega⟩ : Fin 3) = d :=
                  Fin.ext (by dsimp [emb3]; omega)
                rw [hd]
                simp [smWeylGen1P, hxy, hx, hy, emb3, show ¬ 8 + d.val < 8 by omega,
                  show 8 + d.val < 11 by omega, show 8 + d.val - 8 = d.val by omega]
            · simp [smWeylGen1P, hx, hy, hxy, emb3, hc]
          all_goals try (
            have hz1 : ∀ d : Fin 3, smWeylGen1P (emb3 d) x y = 0 := fun d => by
              unfold smWeylGen1P
              rw [dif_neg (show ¬ (emb3 d).val < 8 by dsimp [emb3]; omega),
                dif_pos (show (emb3 d).val < 11 by dsimp [emb3]; omega), if_pos hxy, hx, hy]
            dsimp only
            rw [sub_self]; symm
            exact mul_eq_zero_of_right _ (Finset.sum_eq_zero fun d _ => by rw [hz1 d, mul_zero]); done)
          · rename_i s₁ s₂
            have h := congrFun (congrFun (su2gen_closes ⟨a.val - 8, by omega⟩
              ⟨b.val - 8, by omega⟩) s₁) s₂
            simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul] at h
            rw [h, Finset.mul_sum]
            refine Finset.sum_congr rfl fun d _ => by
              rw [smStruct_su2_eq a b (emb3 d) ⟨by omega, ha2⟩ ⟨by omega, hb2⟩
                ⟨by dsimp [emb3]; omega, by dsimp [emb3]; omega⟩]
              have hd : (⟨(emb3 d).val - 8, by dsimp [emb3]; omega⟩ : Fin 3) = d :=
                Fin.ext (by dsimp [emb3]; omega)
              rw [hd]
              simp [smWeylGen1P, hxy, hx, hy, emb3, show ¬ 8 + d.val < 8 by omega,
                show 8 + d.val < 11 by omega, show 8 + d.val - 8 = d.val by omega]
        · intro d _ hd
          have hnot : ¬ (8 ≤ d.val ∧ d.val < 11) := fun hok =>
            hd (Finset.mem_image.mpr ⟨⟨d.val - 8, by omega⟩, Finset.mem_univ _,
              Fin.ext (by dsimp [emb3]; omega)⟩)
          rw [smStruct_zero_su2 a b d (by rintro ⟨_, _, h⟩; exact hnot h)
            (Or.inl ⟨by omega, ha2⟩)]; simp
      · have hbu : b.val = 11 := by omega
        rw [hcomm_u1 a b hbu, sub_self]
        symm; exact mul_eq_zero_of_right _ (Finset.sum_eq_zero fun d _ => by
          rw [smStruct_zero_su2 a b d (by rintro ⟨_, h, _⟩; omega) (Or.inl ⟨by omega, ha2⟩)]; simp)
      · have hau : a.val = 11 := by omega
        rw [hcomm_u1 b a hau, sub_self]
        symm; exact mul_eq_zero_of_right _ (Finset.sum_eq_zero fun d _ => by
          rw [smStruct_zero_su2 a b d (by rintro ⟨h, _, _⟩; omega) (Or.inr (Or.inl ⟨by omega, hb2⟩))]; simp)
      · have hEq : a = b := Fin.ext (by omega)
        subst hEq
        simp only [sub_self]
        symm; exact mul_eq_zero_of_right _ (Finset.sum_eq_zero fun d _ => by
          have h0 : smStruct su3Fabc a a d = 0 := by
            have h := smStruct_antisymm su3GaugeAlgebra.antisymm a a d
            exact eq_zero_of_neg_eq h.symm
          rw [h0]; simp)
  · simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
    rw [hzero_off a b x y hxy, hzero_off b a x y hxy, sub_self]
    symm; exact mul_eq_zero_of_right _ (Finset.sum_eq_zero fun d _ => by simp [smWeylGen1P, hxy])

/-- Fermionic second-quantized remnant Gauss generator `(-i) dΓ(T_g)` on `FermiFock 96`. -/
def smWeylFermiGen (g : Fin 12) : Module.End ℂ (FermiFock 96) :=
  (-Complex.I) • matterBilin (smWeylGen1P g)

private theorem end_negI_smul_lie {E : Type} [AddCommGroup E] [Module ℂ E]
    (f : Fin 12 → Fin 12 → Fin 12 → ℝ) (T : Fin 12 → Module.End ℂ E) (a b : Fin 12)
    (h : T a * T b - T b * T a = Complex.I • ∑ c : Fin 12, (f a b c : ℂ) • T c) :
    ((-Complex.I) • T a) * ((-Complex.I) • T b) -
      ((-Complex.I) • T b) * ((-Complex.I) • T a) =
      ∑ c : Fin 12, f a b c • ((-Complex.I) • T c) := by
  rw [smul_mul_smul_comm, smul_mul_smul_comm, ← smul_sub, h, smul_smul,
    show (-Complex.I) * (-Complex.I) * Complex.I = -Complex.I by
      rw [neg_mul_neg, Complex.I_mul_I]; ring,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← Complex.coe_smul, smul_smul, smul_smul]; congr 1; ring

private theorem fermiBilin_sum_aux {n : ℕ} {ι : Type*} (s : Finset ι)
    (M : ι → Matrix (Fin n) (Fin n) ℂ) :
    fermiBilin (∑ c ∈ s, M c) = ∑ c ∈ s, fermiBilin (M c) := by
  classical
  induction s using Finset.induction with
  | empty =>
    refine LinearMap.ext fun v => ?_
    simp [fermiBilin]
  | insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx, ← ih]
    exact fermiBilin_add' _ _

theorem smWeylFermiGen_lie (a b : Fin 12) :
    smWeylFermiGen a * smWeylFermiGen b - smWeylFermiGen b * smWeylFermiGen a =
      ∑ c : Fin 12, smStruct su3Fabc a b c • smWeylFermiGen c := by
  have hrhs : (∑ c : Fin 12, smStruct su3Fabc a b c • smWeylFermiGen c) =
      ∑ c : Fin 12, (smStruct su3Fabc a b c : ℂ) • smWeylFermiGen c :=
    Finset.sum_congr rfl fun c _ => LinearMap.ext fun φ => (Complex.coe_smul _ _).symm
  rw [hrhs]
  have hlie : matterBilin (smWeylGen1P a) * matterBilin (smWeylGen1P b) -
      matterBilin (smWeylGen1P b) * matterBilin (smWeylGen1P a) =
      matterBilin (smWeylGen1P a * smWeylGen1P b - smWeylGen1P b * smWeylGen1P a) := by
    unfold matterBilin
    rw [fermiBilin_lie]; congr 1; ext i j
    simp [Matrix.sub_apply, Matrix.mul_apply, Equiv.sum_comp smMatterMode.symm]
  have hlin : matterBilin (Complex.I • ∑ c : Fin 12, (smStruct su3Fabc a b c : ℂ) • smWeylGen1P c) =
      Complex.I • ∑ c : Fin 12, (smStruct su3Fabc a b c : ℂ) • matterBilin (smWeylGen1P c) := by
    unfold matterBilin
    rw [show (Complex.I • ∑ c : Fin 12, (smStruct su3Fabc a b c : ℂ) • smWeylGen1P c).submatrix
          smMatterMode.symm smMatterMode.symm =
        Complex.I • ∑ c : Fin 12, (smStruct su3Fabc a b c : ℂ) •
          (smWeylGen1P c).submatrix smMatterMode.symm smMatterMode.symm by
      ext i j; simp [Matrix.sum_apply, Matrix.smul_apply]]
    rw [fermiBilin_smul, fermiBilin_sum_aux]
    congr 1; exact Finset.sum_congr rfl fun c _ => fermiBilin_smul _ _
  have hmul : smWeylFermiGen a * smWeylFermiGen b - smWeylFermiGen b * smWeylFermiGen a =
      ((-Complex.I) * (-Complex.I)) •
        (matterBilin (smWeylGen1P a) * matterBilin (smWeylGen1P b) -
          matterBilin (smWeylGen1P b) * matterBilin (smWeylGen1P a)) :=
    LinearMap.ext fun φ => by
      simp [smWeylFermiGen, LinearMap.sub_apply, Module.End.mul_apply, smul_sub, smul_smul]
  rw [hmul, hlie, smWeylGen1P_closes a b, hlin, smul_smul,
    show (-Complex.I) * (-Complex.I) * Complex.I = -Complex.I by
      rw [neg_mul_neg, Complex.I_mul_I]; ring,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun c _ => LinearMap.ext fun φ => ?_
  rw [LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.smul_apply, smWeylFermiGen,
    LinearMap.smul_apply, smul_smul, smul_smul]; congr 1; ring

private theorem fermiFock_expand {n : ℕ} (χ : FermiFock n) :
    χ = ∑ T : Finset (Fin n), χ.ofLp T • occ T := by
  apply PiLp.ext; intro T
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  have h : ∀ S : Finset (Fin n), (χ.ofLp S • occ S).ofLp T = if S = T then χ.ofLp S else 0 :=
    fun S => by
      change χ.ofLp S * (EuclideanSpace.single S (1 : ℂ)).ofLp T = _
      rw [EuclideanSpace.single_apply]
      by_cases hST : S = T
      · subst hST; simp
      · simp [hST, Ne.symm hST]
  simp_rw [h, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem smWeylFermiGen_skewSymm (g : Fin 12) (φ ψ : FermiFock 96) :
    ⟪φ, smWeylFermiGen g ψ⟫_ℂ = -⟪smWeylFermiGen g φ, ψ⟫_ℂ := by
  have hsym := toFermiMatrix_hermitian (smWeylGen1P_hermitian g)
  have hself : ⟪φ, matterBilin (smWeylGen1P g) ψ⟫_ℂ = ⟪matterBilin (smWeylGen1P g) φ, ψ⟫_ℂ := by
    have hbasis : ∀ S T : Finset (Fin 96),
        ⟪occ S, matterBilin (smWeylGen1P g) (occ T)⟫_ℂ =
          ⟪matterBilin (smWeylGen1P g) (occ S), occ T⟫_ℂ := fun S T => by
      have h1 : ⟪occ S, matterBilin (smWeylGen1P g) (occ T)⟫_ℂ =
          toFermiMatrix (smWeylGen1P g) S T := rfl
      have h2 : ⟪matterBilin (smWeylGen1P g) (occ S), occ T⟫_ℂ =
          (starRingEnd ℂ) (toFermiMatrix (smWeylGen1P g) T S) := by
        rw [← inner_conj_symm]; rfl
      rw [h1, h2]
      exact (congrFun (congrFun hsym S) T).symm
    conv_lhs => rw [fermiFock_expand φ, fermiFock_expand ψ]
    conv_rhs => rw [fermiFock_expand φ, fermiFock_expand ψ]
    rw [map_sum, sum_inner]
    conv_lhs =>
      arg 2; ext S
      rw [inner_sum]
    conv_rhs =>
      rw [map_sum, sum_inner]
      arg 2; ext S
      rw [map_smul, inner_sum]
    refine Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun T _ => ?_
    rw [map_smul, inner_smul_right, inner_smul_left, inner_smul_left, inner_smul_right,
      hbasis S T]; ring
  change ⟪φ, (-Complex.I) • matterBilin (smWeylGen1P g) ψ⟫_ℂ =
    -⟪(-Complex.I) • matterBilin (smWeylGen1P g) φ, ψ⟫_ℂ
  rw [inner_smul_right, inner_smul_left, hself, map_neg, Complex.conj_I]
  ring

/-- The dense one-outer-particle core `polyGaussCore 43 ⊗ FermiFock 96`. -/
abbrev smInnerCore : Submodule ℂ (CoupledSpace (L2d 43) (Finset (Fin 96))) :=
  coupledCore (polyGaussCore (d := 43)) (Finset (Fin 96))

/-- Polymorphic coupled generator `KB_g ⊗ 1 + 1 ⊗ KF_g` on `coupledCore D ι` (avoids unfolding
`L2d 43` and `FermiFock 96`). -/
def coupledGenPoly {H ι : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [Fintype ι] [DecidableEq ι] (D : Submodule ℂ H)
    (KB : Fin 12 → Module.End ℂ D) (KF : Fin 12 → Module.End ℂ (EuclideanSpace ℂ ι))
    (g : Fin 12) : Module.End ℂ (coupledCore D ι) where
  toFun u :=
    ⟨WithLp.toLp 2 fun A =>
      (KB g ⟨u.1.ofLp A, u.2 A⟩).1 +
        ∑ B : ι, (KF g (EuclideanSpace.single B 1)).ofLp A • u.1.ofLp B,
    fun A => Submodule.add_mem D (KB g ⟨u.1.ofLp A, u.2 A⟩).2
      (Submodule.sum_mem D fun B _ => Submodule.smul_mem D _ (u.2 B))⟩
  map_add' u v := Subtype.ext <| PiLp.ext fun A => by
    change (KB g (⟨u.1.ofLp A, u.2 A⟩ + ⟨v.1.ofLp A, v.2 A⟩)).1 +
        ∑ B : ι, (KF g (EuclideanSpace.single B 1)).ofLp A • (u.1.ofLp B + v.1.ofLp B) =
      ((KB g ⟨u.1.ofLp A, u.2 A⟩).1 +
        ∑ B : ι, (KF g (EuclideanSpace.single B 1)).ofLp A • u.1.ofLp B) +
      ((KB g ⟨v.1.ofLp A, v.2 A⟩).1 +
        ∑ B : ι, (KF g (EuclideanSpace.single B 1)).ofLp A • v.1.ofLp B)
    rw [map_add, Submodule.coe_add]
    simp only [smul_add, Finset.sum_add_distrib]
    abel
  map_smul' c u := Subtype.ext <| PiLp.ext fun A => by
    change (KB g (c • ⟨u.1.ofLp A, u.2 A⟩)).1 +
        ∑ B : ι, (KF g (EuclideanSpace.single B 1)).ofLp A • (c • u.1.ofLp B) =
      c • ((KB g ⟨u.1.ofLp A, u.2 A⟩).1 +
        ∑ B : ι, (KF g (EuclideanSpace.single B 1)).ofLp A • u.1.ofLp B)
    rw [map_smul, Submodule.coe_smul]
    simp only [smul_add, Finset.smul_sum, smul_comm c]

private theorem coupledGenPoly_apply {H ι : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [Fintype ι] [DecidableEq ι] (D : Submodule ℂ H)
    (KB : Fin 12 → Module.End ℂ D) (KF : Fin 12 → Module.End ℂ (EuclideanSpace ℂ ι))
    (g : Fin 12) (u : coupledCore D ι) (A : ι) :
    (coupledGenPoly D KB KF g u).1.ofLp A =
      (KB g ⟨u.1.ofLp A, u.2 A⟩).1 +
        ∑ B : ι, (KF g (EuclideanSpace.single B 1)).ofLp A • u.1.ofLp B := by
  simp [coupledGenPoly]

private theorem coupledGenPoly_lie {H ι : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [Fintype ι] [DecidableEq ι] (D : Submodule ℂ H)
    (f : Fin 12 → Fin 12 → Fin 12 → ℝ)
    (KB : Fin 12 → Module.End ℂ D) (KF : Fin 12 → Module.End ℂ (EuclideanSpace ℂ ι))
    (hB : ∀ a b, KB a * KB b - KB b * KB a = ∑ c : Fin 12, (f a b c : ℂ) • KB c)
    (hF : ∀ a b, KF a * KF b - KF b * KF a = ∑ c : Fin 12, (f a b c : ℂ) • KF c)
    (a b : Fin 12) :
    coupledGenPoly D KB KF a * coupledGenPoly D KB KF b -
      coupledGenPoly D KB KF b * coupledGenPoly D KB KF a =
      ∑ c : Fin 12, (f a b c : ℂ) • coupledGenPoly D KB KF c := by
  have hmat : ∀ (g₁ g₂ : Fin 12) (A B : ι),
      (KF g₁ (KF g₂ (EuclideanSpace.single B 1))).ofLp A =
        ∑ C : ι, (KF g₁ (EuclideanSpace.single C 1)).ofLp A *
          (KF g₂ (EuclideanSpace.single B 1)).ofLp C := fun g₁ g₂ A B => by
    have hexp : KF g₂ (EuclideanSpace.single B 1) =
        ∑ C : ι, (KF g₂ (EuclideanSpace.single B 1)).ofLp C • EuclideanSpace.single C 1 := by
      apply PiLp.ext; intro T
      rw [WithLp.ofLp_sum, Finset.sum_apply]
      have h : ∀ C : ι, ((KF g₂ (EuclideanSpace.single B 1)).ofLp C •
          (EuclideanSpace.single C (1 : ℂ))).ofLp T =
          if C = T then (KF g₂ (EuclideanSpace.single B 1)).ofLp C else 0 := fun C => by
        change _ * (EuclideanSpace.single C (1 : ℂ)).ofLp T = _
        rw [EuclideanSpace.single_apply]
        by_cases hCT : C = T
        · subst hCT; simp
        · simp [hCT, Ne.symm hCT]
      simp_rw [h, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    conv_lhs => rw [hexp]
    simp only [map_sum, map_smul, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul,
      mul_comm]
  have hF_ent : ∀ A B : ι,
      ∑ C : ι, ((KF a (EuclideanSpace.single C 1)).ofLp A * (KF b (EuclideanSpace.single B 1)).ofLp C -
                (KF b (EuclideanSpace.single C 1)).ofLp A * (KF a (EuclideanSpace.single B 1)).ofLp C) =
      ∑ c : Fin 12, (f a b c : ℂ) * (KF c (EuclideanSpace.single B 1)).ofLp A := fun A B => by
    have h := congrArg (fun L : Module.End ℂ (EuclideanSpace ℂ ι) =>
      (L (EuclideanSpace.single B 1)).ofLp A) (hF a b)
    dsimp only at h
    rw [LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply,
      WithLp.ofLp_sub, Pi.sub_apply, hmat a b A B, hmat b a A B, ← Finset.sum_sub_distrib] at h
    simpa [LinearMap.sum_apply, WithLp.ofLp_sum, Finset.sum_apply] using h
  have hB_ent : ∀ w : D,
      (KB a (KB b w)).1 - (KB b (KB a w)).1 = ∑ c : Fin 12, (f a b c : ℂ) • (KB c w).1 := fun w => by
    have h := congrArg (fun L : Module.End ℂ D => (L w).1) (hB a b)
    dsimp only at h
    simpa [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.sum_apply] using h
  ext1 u; refine Subtype.ext <| PiLp.ext fun A => ?_
  have hcomp : ∀ (g₁ g₂ : Fin 12),
      ((coupledGenPoly D KB KF g₁ * coupledGenPoly D KB KF g₂) u).1.ofLp A =
      (KB g₁ (KB g₂ ⟨u.1.ofLp A, u.2 A⟩)).1 +
        (∑ C : ι, (KF g₂ (EuclideanSpace.single C 1)).ofLp A • (KB g₁ ⟨u.1.ofLp C, u.2 C⟩).1) +
        (∑ C : ι, (KF g₁ (EuclideanSpace.single C 1)).ofLp A • (KB g₂ ⟨u.1.ofLp C, u.2 C⟩).1) +
        ∑ C : ι, (KF g₁ (EuclideanSpace.single C 1)).ofLp A •
          ∑ B : ι, (KF g₂ (EuclideanSpace.single B 1)).ofLp C • u.1.ofLp B := fun g₁ g₂ => by
    rw [Module.End.mul_apply, coupledGenPoly_apply]
    have hlin : (⟨(coupledGenPoly D KB KF g₂ u).1.ofLp A, (coupledGenPoly D KB KF g₂ u).2 A⟩ : D) =
        KB g₂ ⟨u.1.ofLp A, u.2 A⟩ +
          ∑ C : ι, (KF g₂ (EuclideanSpace.single C 1)).ofLp A • ⟨u.1.ofLp C, u.2 C⟩ :=
      Subtype.ext (by
        refine (coupledGenPoly_apply D KB KF g₂ u A).trans ?_
        rw [Submodule.coe_add, Submodule.coe_sum]; rfl)
    have hKB : (KB g₁ ⟨(coupledGenPoly D KB KF g₂ u).1.ofLp A, (coupledGenPoly D KB KF g₂ u).2 A⟩).1 =
        (KB g₁ (KB g₂ ⟨u.1.ofLp A, u.2 A⟩)).1 +
          ∑ C : ι, (KF g₂ (EuclideanSpace.single C 1)).ofLp A • (KB g₁ ⟨u.1.ofLp C, u.2 C⟩).1 := by
      rw [hlin, map_add, map_sum, Submodule.coe_add, Submodule.coe_sum]
      congr 1; exact Finset.sum_congr rfl fun C _ => by rw [map_smul, Submodule.coe_smul]
    rw [hKB]
    simp_rw [coupledGenPoly_apply, smul_add, Finset.sum_add_distrib]
    abel
  rw [LinearMap.sub_apply, Submodule.coe_sub, WithLp.ofLp_sub, Pi.sub_apply,
    hcomp a b, hcomp b a]
  have hrhs : ((∑ c : Fin 12, (f a b c : ℂ) • coupledGenPoly D KB KF c) u).1.ofLp A =
      (∑ c : Fin 12, (f a b c : ℂ) • (KB c ⟨u.1.ofLp A, u.2 A⟩).1) +
        ∑ c : Fin 12, (f a b c : ℂ) • ∑ B : ι, (KF c (EuclideanSpace.single B 1)).ofLp A • u.1.ofLp B := by
    rw [LinearMap.sum_apply, Submodule.coe_sum, WithLp.ofLp_sum, Finset.sum_apply]
    simp_rw [LinearMap.smul_apply, Submodule.coe_smul, WithLp.ofLp_smul, Pi.smul_apply,
      coupledGenPoly_apply, smul_add, Finset.sum_add_distrib]
  rw [hrhs]
  have hFsum :
      (∑ C : ι, (KF a (EuclideanSpace.single C 1)).ofLp A •
          ∑ B : ι, (KF b (EuclideanSpace.single B 1)).ofLp C • u.1.ofLp B) -
      (∑ C : ι, (KF b (EuclideanSpace.single C 1)).ofLp A •
          ∑ B : ι, (KF a (EuclideanSpace.single B 1)).ofLp C • u.1.ofLp B) =
      ∑ c : Fin 12, (f a b c : ℂ) •
        ∑ B : ι, (KF c (EuclideanSpace.single B 1)).ofLp A • u.1.ofLp B := by
    simp only [Finset.smul_sum, smul_smul]
    conv_lhs => arg 1; rw [Finset.sum_comm]
    conv_lhs => arg 2; rw [Finset.sum_comm]
    rw [← Finset.sum_sub_distrib]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun B _ => ?_
    rw [← Finset.sum_sub_distrib]
    simp_rw [← sub_smul, ← Finset.sum_smul]
    rw [hF_ent A B, Finset.sum_smul]
  rw [← hB_ent ⟨u.1.ofLp A, u.2 A⟩, ← hFsum]; abel

private theorem coupledGenPoly_skewSymm {H ι : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [Fintype ι] [DecidableEq ι] (D : Submodule ℂ H)
    (KB : Fin 12 → Module.End ℂ D) (KF : Fin 12 → Module.End ℂ (EuclideanSpace ℂ ι))
    (hB : ∀ g (u v : D), ⟪(u : H), (KB g v : H)⟫_ℂ = -⟪(KB g u : H), (v : H)⟫_ℂ)
    (hF : ∀ g (φ ψ : EuclideanSpace ℂ ι), ⟪φ, KF g ψ⟫_ℂ = -⟪KF g φ, ψ⟫_ℂ)
    (g : Fin 12) (u v : coupledCore D ι) :
    ⟪u.1, (coupledGenPoly D KB KF g v).1⟫_ℂ = -⟪(coupledGenPoly D KB KF g u).1, v.1⟫_ℂ := by
  simp only [PiLp.inner_apply, coupledGenPoly_apply, inner_add_right, inner_add_left,
    Finset.sum_add_distrib]
  have hBsum : ∑ A : ι, ⟪u.1.ofLp A, (KB g ⟨v.1.ofLp A, v.2 A⟩).1⟫_ℂ =
      -∑ A : ι, ⟪(KB g ⟨u.1.ofLp A, u.2 A⟩).1, v.1.ofLp A⟫_ℂ := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun A _ => hB g ⟨u.1.ofLp A, u.2 A⟩ ⟨v.1.ofLp A, v.2 A⟩
  have hFsum : ∑ A : ι, ⟪u.1.ofLp A, ∑ B : ι, (KF g (EuclideanSpace.single B 1)).ofLp A • v.1.ofLp B⟫_ℂ =
      -∑ A : ι, ⟪∑ B : ι, (KF g (EuclideanSpace.single B 1)).ofLp A • u.1.ofLp B, v.1.ofLp A⟫_ℂ := by
    simp only [inner_sum, sum_inner, inner_smul_right, inner_smul_left]
    conv_rhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun B _ => ?_
    have hsk := hF g (EuclideanSpace.single A 1) (EuclideanSpace.single B 1)
    have h1 : ⟪EuclideanSpace.single A (1 : ℂ), KF g (EuclideanSpace.single B 1)⟫_ℂ =
        (KF g (EuclideanSpace.single B 1)).ofLp A := by
      rw [PiLp.inner_apply]; simp [EuclideanSpace.single_apply]
    have h2 : ⟪KF g (EuclideanSpace.single A 1), EuclideanSpace.single B (1 : ℂ)⟫_ℂ =
        (starRingEnd ℂ) ((KF g (EuclideanSpace.single A 1)).ofLp B) := by
      rw [PiLp.inner_apply]; simp [EuclideanSpace.single_apply]
    rw [h1, h2] at hsk
    rw [hsk]; ring
  rw [hBsum, hFsum]; ring

/-- Coupled remnant Gauss generator `K_g = K_g^B ⊗ 1 + 1 ⊗ K_g^F` on `smInnerCore`. -/
def smCoupledGen (g : Fin 12) : Module.End ℂ smInnerCore :=
  coupledGenPoly (polyGaussCore (d := 43)) smBosGenOp smWeylFermiGen g

/-- Hermitian remnant Gauss generator `G_g = i K_g` on `smInnerCore`. -/
def smCoupledGauss (g : Fin 12) : Module.End ℂ smInnerCore :=
  Complex.I • smCoupledGen g

theorem smCoupledGen_lie (a b : Fin 12) :
    smCoupledGen a * smCoupledGen b - smCoupledGen b * smCoupledGen a =
      ∑ c : Fin 12, smStruct su3Fabc a b c • smCoupledGen c := by
  have hrhs : (∑ c : Fin 12, smStruct su3Fabc a b c • smCoupledGen c) =
      ∑ c : Fin 12, (smStruct su3Fabc a b c : ℂ) • smCoupledGen c :=
    Finset.sum_congr rfl fun c _ => LinearMap.ext fun u =>
      Subtype.ext <| PiLp.ext fun A => (Complex.coe_smul _ _).symm
  rw [hrhs]
  have hF_lie : ∀ g₁ g₂ : Fin 12,
      smWeylFermiGen g₁ * smWeylFermiGen g₂ - smWeylFermiGen g₂ * smWeylFermiGen g₁ =
        ∑ c : Fin 12, (smStruct su3Fabc g₁ g₂ c : ℂ) • smWeylFermiGen c := fun g₁ g₂ => by
    rw [smWeylFermiGen_lie g₁ g₂]
    exact Finset.sum_congr rfl fun c _ => LinearMap.ext fun φ => (Complex.coe_smul _ _).symm
  have hB_lie : ∀ g₁ g₂ : Fin 12,
      smBosGenOp g₁ * smBosGenOp g₂ - smBosGenOp g₂ * smBosGenOp g₁ =
        ∑ c : Fin 12, (smStruct su3Fabc g₁ g₂ c : ℂ) • smBosGenOp c := fun g₁ g₂ => by
    ext1 w; refine Subtype.ext ?_
    obtain ⟨p, hp⟩ := w.2
    have hw : w = ⟨pgLp p, ⟨p, rfl⟩⟩ := Subtype.ext hp.symm
    rw [hw]
    have h1 : (smBosGenOp g₁ (smBosGenOp g₂ ⟨pgLp p, ⟨p, rfl⟩⟩) : L2d 43) =
        pgLp (smBosGenPoly g₁ (smBosGenPoly g₂ p)) := by
      have : smBosGenOp g₂ ⟨pgLp p, ⟨p, rfl⟩⟩ = ⟨pgLp (smBosGenPoly g₂ p), ⟨_, rfl⟩⟩ :=
        Subtype.ext (smBosGenOp_pgLp g₂ p)
      rw [this, smBosGenOp_pgLp]
    have h2 : (smBosGenOp g₂ (smBosGenOp g₁ ⟨pgLp p, ⟨p, rfl⟩⟩) : L2d 43) =
        pgLp (smBosGenPoly g₂ (smBosGenPoly g₁ p)) := by
      have : smBosGenOp g₁ ⟨pgLp p, ⟨p, rfl⟩⟩ = ⟨pgLp (smBosGenPoly g₁ p), ⟨_, rfl⟩⟩ :=
        Subtype.ext (smBosGenOp_pgLp g₁ p)
      rw [this, smBosGenOp_pgLp]
    rw [LinearMap.sub_apply, Submodule.coe_sub, Module.End.mul_apply, Module.End.mul_apply,
      h1, h2, ← pgLp_sub, smBosGenPoly_lie g₁ g₂ p, pgLp_sum, LinearMap.sum_apply, Submodule.coe_sum]
    refine Finset.sum_congr rfl fun c _ => by
      rw [LinearMap.smul_apply, Submodule.coe_smul, pgLp_smul, smBosGenOp_pgLp]
  unfold smCoupledGen
  exact coupledGenPoly_lie (H := L2d 43) (ι := Finset (Fin 96)) (polyGaussCore (d := 43))
    (smStruct su3Fabc) smBosGenOp smWeylFermiGen hB_lie hF_lie a b

theorem smCoupledGen_skewSymm (g : Fin 12) (u v : smInnerCore) :
    ⟪(u.1 : CoupledSpace (L2d 43) (Finset (Fin 96))), (smCoupledGen g v).1⟫_ℂ =
      -⟪(smCoupledGen g u).1, (v.1 : CoupledSpace (L2d 43) (Finset (Fin 96)))⟫_ℂ :=
  coupledGenPoly_skewSymm (polyGaussCore (d := 43)) smBosGenOp smWeylFermiGen
    smBosGenOp_skewSymm smWeylFermiGen_skewSymm g u v

theorem smCoupledGauss_isSymmetric (g : Fin 12) (u v : smInnerCore) :
    ⟪(u.1 : CoupledSpace (L2d 43) (Finset (Fin 96))), (smCoupledGauss g v).1⟫_ℂ =
      ⟪(smCoupledGauss g u).1, (v.1 : CoupledSpace (L2d 43) (Finset (Fin 96)))⟫_ℂ := by
  change ⟪u.1, Complex.I • (smCoupledGen g v).1⟫_ℂ = ⟪Complex.I • (smCoupledGen g u).1, v.1⟫_ℂ
  rw [inner_smul_right, inner_smul_left, smCoupledGen_skewSymm g u v]
  simp [Complex.conj_I]

/-- **Every remnant Gauss generator commutes with the complete coupled SM Hamiltonian `H_W`**
on `smInnerCore`. -/
theorem smCoupledGen_comm_fullHam (P : SmParams) (hP : IsPhysicalGaugeParams P)
    (Y : SmYukawaData) (g : Fin 12) (u : smInnerCore)
    (hHu : smMomContFullHam P (smWeylCouplings P Y) u ∈ smInnerCore) :
    (smCoupledGen g ⟨smMomContFullHam P (smWeylCouplings P Y) u, hHu⟩).1 =
      smMomContFullHam P (smWeylCouplings P Y) (smCoupledGen g u) := by
  -- Helper: matrix commutator with `smWeylFermiGen`
  have hmat_comm : ∀ (M : Matrix SmMatterIndex SmMatterIndex ℂ)
      (R : Matrix SmMatterIndex SmMatterIndex ℂ),
      (-Complex.I) • (smWeylGen1P g * M - M * smWeylGen1P g) = R →
      ∀ A B : Finset (Fin 96),
        ∑ C, ((smWeylFermiGen g (occ C)) A * toFermiMatrix M C B -
              toFermiMatrix M A C * (smWeylFermiGen g (occ B)) C) =
          toFermiMatrix R A B := by
    intro M R hMR A B
    have hlie : smWeylFermiGen g * matterBilin M - matterBilin M * smWeylFermiGen g =
        matterBilin R := by
      rw [smWeylFermiGen, smul_mul_assoc, mul_smul_comm, ← smul_sub,
        show matterBilin (smWeylGen1P g) * matterBilin M -
          matterBilin M * matterBilin (smWeylGen1P g) =
          matterBilin (smWeylGen1P g * M - M * smWeylGen1P g) by
          change fermiBilin _ * fermiBilin _ - fermiBilin _ * fermiBilin _ = fermiBilin _
          rw [fermiBilin_lie]; congr 1; ext i j
          simp [Matrix.sub_apply, Matrix.mul_apply, Equiv.sum_comp smMatterMode.symm],
        ← fermiBilin_smul, hMR]
    have h := congrArg (fun L : Module.End ℂ (FermiFock 96) => (L (occ B)) A) hlie
    have hexp : ∀ (W : Module.End ℂ (FermiFock 96)) (S : Finset (Fin 96)),
        W (occ S) = ∑ C, (W (occ S)) C • occ C := fun W S => by
      ext T; simp [occ, EuclideanSpace.single_apply, Finset.sum_ite_eq']
    have hM : ∀ S T, (matterBilin M (occ T)) S = toFermiMatrix M S T := fun S T => by
      simp [toFermiMatrix, fermiOpMatrix, inner_eq_sum, occ]
    have hR : (matterBilin R (occ B)) A = toFermiMatrix R A B := by
      simp [toFermiMatrix, fermiOpMatrix, inner_eq_sum, occ]
    rw [hR] at h
    rw [← h]
    change _ = (smWeylFermiGen g (matterBilin M (occ B)) -
      matterBilin M (smWeylFermiGen g (occ B))) A
    conv_rhs => rw [hexp (matterBilin M) B, hexp (smWeylFermiGen g) B]
    simp [map_sum, map_smul, hM, Finset.sum_sub_distrib, mul_comm]
  -- Helper: bosonic coordinate commutator `[D_g, X_i] = ∑ s, M_{is} X_s`
  have hbos_X : ∀ (i : Fin 43) (w : polyGaussCore (d := 43)),
      (smBosGenOp g ⟨xL i w, by
        obtain ⟨p, hp⟩ := w.2; exact ⟨X i * p, by rw [show w = ⟨pgLp p, ⟨p, rfl⟩⟩ from Subtype.ext hp.symm]; rfl⟩⟩ : L2d 43) -
      xL i (smBosGenOp g w) =
      ∑ s : Fin 43, ((smBosGenMat g i s : ℝ) : ℂ) • xL s w := by
    intro i w; obtain ⟨p, hp⟩ := w.2
    have hw : w = ⟨pgLp p, ⟨p, rfl⟩⟩ := Subtype.ext hp.symm
    rw [hw]
    have h1 : (⟨xL i ⟨pgLp p, ⟨p, rfl⟩⟩, _⟩ : polyGaussCore (d := 43)) =
        ⟨pgLp (X i * p), ⟨_, rfl⟩⟩ := rfl
    have h2 : smBosGenOp g ⟨pgLp p, ⟨p, rfl⟩⟩ = ⟨pgLp (smBosGenPoly g p), ⟨_, rfl⟩⟩ :=
      Subtype.ext (smBosGenOp_pgLp g p)
    rw [h1, h2, smBosGenOp_pgLp, show xL i ⟨pgLp (smBosGenPoly g p), ⟨_, rfl⟩⟩ =
      pgLp (X i * smBosGenPoly g p) from rfl, ← pgLp_sub, smBosGenPoly_mul,
      smBosGenPoly_X, add_sub_cancel_right, Finset.sum_mul, pgLp_sum]
    exact Finset.sum_congr rfl fun s _ => by
      simp [show xL s ⟨pgLp p, ⟨p, rfl⟩⟩ = pgLp (X s * p) from rfl,
        MvPolynomial.smul_eq_C_mul, pgLp_smul, mul_assoc]
  -- Assemble componentwise
  ext A
  simp only [smCoupledGen, LinearMap.coe_mk, AddHom.coe_mk, smMomContFullHam, coupledFullHam,
    smWeylCouplings, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.comp_apply,
    Submodule.subtype_apply, PiLp.add_apply, PiLp.sum_apply, compOp, tensorMatOp, matAct,
    Matrix.zero_apply, zero_smul, Finset.sum_const_zero, add_zero]
  have hB : (smBosGenOp g ⟨(smMomContModel P).innerHam ⟨u.val A, u.2 A⟩, _⟩ : L2d 43) =
      (smMomContModel P).innerHam (smBosGenOp g ⟨u.val A, u.2 A⟩) :=
    smBosGenOp_comm_innerHam P hP g ⟨u.val A, u.2 A⟩
  have hD : ∀ j : Fin 3,
      (smBosGenOp g ⟨∑ B, toFermiMatrix (smDirac1P j) A B • xL (smKCoord j) ⟨u.val B, u.2 B⟩, _⟩ : L2d 43) +
      ∑ C, (smWeylFermiGen g (occ C)) A •
        ∑ B, toFermiMatrix (smDirac1P j) C B • xL (smKCoord j) ⟨u.val B, u.2 B⟩ =
      ∑ B, toFermiMatrix (smDirac1P j) A B • xL (smKCoord j) (smBosGenOp g ⟨u.val B, u.2 B⟩) +
      ∑ C, toFermiMatrix (smDirac1P j) A C •
        ∑ B, (smWeylFermiGen g (occ B)) C • xL (smKCoord j) ⟨u.val B, u.2 B⟩ := fun j => by
    have hD0 : (-Complex.I) • (smWeylGen1P g * smDirac1P j - smDirac1P j * smWeylGen1P g) = 0 := by
      rw [smWeylGen1P_comm_dirac g j, sub_self, smul_zero]
    have hK_zero : ∀ w : polyGaussCore (d := 43),
        (smBosGenOp g ⟨xL (smKCoord j) w, _⟩ : L2d 43) = xL (smKCoord j) (smBosGenOp g w) := fun w => by
      have h := hbos_X (smKCoord j) w
      have hz : ∑ s : Fin 43, ((smBosGenMat g (smKCoord j) s : ℝ) : ℂ) • xL s w = 0 :=
        Finset.sum_eq_zero fun s _ => by
          have hk : (smKCoord j).val < 3 := by dsimp [smKCoord]; omega
          simp [smBosGenMat, hk]
      rw [hz] at h; exact sub_eq_zero.mp h
    have hL1 : (smBosGenOp g ⟨∑ B, toFermiMatrix (smDirac1P j) A B • xL (smKCoord j) ⟨u.val B, u.2 B⟩, _⟩ : L2d 43) =
        ∑ B, toFermiMatrix (smDirac1P j) A B • xL (smKCoord j) (smBosGenOp g ⟨u.val B, u.2 B⟩) := by
      have hlin : (⟨∑ B, toFermiMatrix (smDirac1P j) A B • xL (smKCoord j) ⟨u.val B, u.2 B⟩, _⟩ : polyGaussCore (d := 43)) =
          ∑ B, toFermiMatrix (smDirac1P j) A B • ⟨xL (smKCoord j) ⟨u.val B, u.2 B⟩, _⟩ := by
        ext; simp
      rw [hlin, map_sum, Submodule.coe_sum]
      exact Finset.sum_congr rfl fun B _ => by rw [map_smul, Submodule.coe_smul, hK_zero]
    rw [hL1]; congr 1
    simp only [Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm, Finset.sum_comm (f := fun C B =>
      (toFermiMatrix (smDirac1P j) A C * (smWeylFermiGen g (occ B)) C) • xL (smKCoord j) ⟨u.val B, u.2 B⟩)]
    refine Finset.sum_congr rfl fun B _ => ?_
    rw [← Finset.sum_smul, ← Finset.sum_smul]; congr 1
    have hc := hmat_comm (smDirac1P j) 0 hD0 A B
    have hz : toFermiMatrix (0 : Matrix SmMatterIndex SmMatterIndex ℂ) A B = 0 := by
      simp [toFermiMatrix, fermiOpMatrix, matterBilin, fermiBilin]
    rw [hz, Finset.sum_sub_distrib] at hc; exact sub_eq_zero.mp hc
  have hQ_sum :
      ∑ m : Fin 40, (smBosGenOp g ⟨∑ B, toFermiMatrix (smQuatField1P P Y m) A B •
        xL (smQCoord m) ⟨u.val B, u.2 B⟩, _⟩ : L2d 43) +
      ∑ m : Fin 40, ∑ C, (smWeylFermiGen g (occ C)) A •
        ∑ B, toFermiMatrix (smQuatField1P P Y m) C B • xL (smQCoord m) ⟨u.val B, u.2 B⟩ =
      ∑ m : Fin 40, ∑ B, toFermiMatrix (smQuatField1P P Y m) A B •
        xL (smQCoord m) (smBosGenOp g ⟨u.val B, u.2 B⟩) +
      ∑ m : Fin 40, ∑ C, toFermiMatrix (smQuatField1P P Y m) A C •
        ∑ B, (smWeylFermiGen g (occ B)) C • xL (smQCoord m) ⟨u.val B, u.2 B⟩ := by
    have hbos_sum : ∑ m : Fin 40,
        (smBosGenOp g ⟨∑ B, toFermiMatrix (smQuatField1P P Y m) A B •
          xL (smQCoord m) ⟨u.val B, u.2 B⟩, _⟩ : L2d 43) -
        ∑ m : Fin 40, ∑ B, toFermiMatrix (smQuatField1P P Y m) A B •
          xL (smQCoord m) (smBosGenOp g ⟨u.val B, u.2 B⟩) =
        ∑ m : Fin 40, ∑ l : Fin 40, ∑ B,
          (((smBosGenMat g (smQCoord m) (smQCoord l) : ℝ) : ℂ) *
            toFermiMatrix (smQuatField1P P Y m) A B) •
            xL (smQCoord l) ⟨u.val B, u.2 B⟩ := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun m _ => ?_
      have hlin : (⟨∑ B, toFermiMatrix (smQuatField1P P Y m) A B •
          xL (smQCoord m) ⟨u.val B, u.2 B⟩, _⟩ : polyGaussCore (d := 43)) =
          ∑ B, toFermiMatrix (smQuatField1P P Y m) A B • ⟨xL (smQCoord m) ⟨u.val B, u.2 B⟩, _⟩ := by
        ext; simp
      rw [hlin, map_sum, Submodule.coe_sum, ← Finset.sum_sub_distrib]
      have hterm : ∀ B : Finset (Fin 96),
          (smBosGenOp g (toFermiMatrix (smQuatField1P P Y m) A B •
            ⟨xL (smQCoord m) ⟨u.val B, u.2 B⟩, _⟩) : L2d 43) -
          toFermiMatrix (smQuatField1P P Y m) A B •
            xL (smQCoord m) (smBosGenOp g ⟨u.val B, u.2 B⟩) =
          ∑ l : Fin 40, (((smBosGenMat g (smQCoord m) (smQCoord l) : ℝ) : ℂ) *
            toFermiMatrix (smQuatField1P P Y m) A B) • xL (smQCoord l) ⟨u.val B, u.2 B⟩ := fun B => by
        rw [map_smul, Submodule.coe_smul, ← smul_sub, hbos_X (smQCoord m), Finset.smul_sum]
        let emb : Fin 40 → Fin 43 := smQCoord
        rw [← Finset.sum_subset (s₁ := Finset.univ.image emb) (Finset.subset_univ _)]
        · rw [Finset.sum_image (fun x _ y _ h => Fin.ext (by
            have := congrArg Fin.val h; dsimp [emb, smQCoord] at this; omega))]
          exact Finset.sum_congr rfl fun l _ => by simp [smul_smul, mul_comm]
        · intro s _ hs
          have hlt : s.val < 3 := by
            by_contra hge; push_neg at hge
            exact hs (Finset.mem_image.mpr ⟨⟨s.val - 3, by omega⟩, Finset.mem_univ _,
              Fin.ext (by dsimp [emb, smQCoord]; omega)⟩)
          have hz : smBosGenMat g (smQCoord m) s = 0 := by
            have ha := congrFun (congrFun (smBosGenMat_antisymm g) s) (smQCoord m)
            simp [smBosGenMat, hlt] at ha; linarith
          simp [hz]
      simp_rw [hterm]; exact Finset.sum_comm
    have hferm_diff :
        ∑ m : Fin 40, ∑ C, (smWeylFermiGen g (occ C)) A •
          ∑ B, toFermiMatrix (smQuatField1P P Y m) C B • xL (smQCoord m) ⟨u.val B, u.2 B⟩ -
        ∑ m : Fin 40, ∑ C, toFermiMatrix (smQuatField1P P Y m) A C •
          ∑ B, (smWeylFermiGen g (occ B)) C • xL (smQCoord m) ⟨u.val B, u.2 B⟩ =
        -∑ m : Fin 40, ∑ l : Fin 40, ∑ B,
          (((smBosGenMat g (smQCoord m) (smQCoord l) : ℝ) : ℂ) *
            toFermiMatrix (smQuatField1P P Y m) A B) •
            xL (smQCoord l) ⟨u.val B, u.2 B⟩ := by
      have hfd_eq : ∀ l m : Fin 40,
          smWeylFieldDeriv g l m = -smBosGenMat g (smQCoord l) (smQCoord m) := fun l m => by
        unfold smWeylFieldDeriv smBosGenMat smQCoord
        by_cases h1 : g.val < 8
        · simp only [h1, dite_true, show ¬ 3 + l.val < 3 by omega, show ¬ 3 + m.val < 3 by omega,
            dite_false]
          by_cases hl : l.val < 24 <;> by_cases hm : m.val < 24
          · simp only [hl, hm, show 3 + l.val < 27 by omega,
              show 3 ≤ 3 + m.val ∧ 3 + m.val < 27 by omega,
              show 3 + l.val - 3 = l.val by omega,
              show 3 + m.val - 3 = m.val by omega, dite_true, ite_true]
            by_cases hmod : l.val % 3 = m.val % 3
            · simp [hmod, hmod.symm]
            · simp [hmod, Ne.symm hmod]
          · simp [hl, hm, show 3 + l.val < 27 by omega, show ¬ (3 + m.val < 27) by omega]
          · simp [hl, hm, show ¬ (3 + l.val < 27) by omega]; split_ifs <;> simp <;> omega
          · simp [hl, hm, show ¬ (3 + l.val < 27) by omega]; split_ifs <;> simp <;> omega
        · by_cases h2 : g.val < 11
          · have hg8 : 8 ≤ g.val ∧ g.val < 11 := ⟨by omega, h2⟩
            simp only [h1, h2, dite_false, dite_true, hg8,
              show ¬ 3 + l.val < 3 by omega, show ¬ 3 + m.val < 3 by omega]
            by_cases hlw : 24 ≤ l.val ∧ l.val < 33 <;> by_cases hmw : 24 ≤ m.val ∧ m.val < 33
            · simp only [hlw, hmw, show ¬ 3 + l.val < 27 by omega, show 3 + l.val < 36 by omega,
                show 27 ≤ 3 + m.val ∧ 3 + m.val < 36 by omega,
                show 3 + l.val - 27 = l.val - 24 by omega,
                show 3 + m.val - 27 = m.val - 24 by omega, dite_false, dite_true, ite_true]
              by_cases hmod : (l.val - 24) % 3 = (m.val - 24) % 3
              · simp [hmod, hmod.symm]
              · simp [hmod, Ne.symm hmod]
            · by_cases hlφ : 36 ≤ l.val <;> by_cases hmφ : 36 ≤ m.val <;>
                simp [hlw, hmw, hlφ, hmφ] <;> split_ifs <;> simp <;> omega
            · by_cases hlφ : 36 ≤ l.val <;> by_cases hmφ : 36 ≤ m.val <;>
                simp [hlw, hmw, hlφ, hmφ] <;> split_ifs <;> simp <;> omega
            · by_cases hlφ : 36 ≤ l.val <;> by_cases hmφ : 36 ≤ m.val
              · simp [hlw, hmw, hlφ, hmφ, show ¬ 3 + l.val < 27 by omega,
                  show ¬ 3 + l.val < 36 by omega, show ¬ 3 + l.val < 39 by omega,
                  show 39 ≤ 3 + m.val by omega, show 3 + l.val - 39 = l.val - 36 by omega,
                  show 3 + m.val - 39 = m.val - 36 by omega]
              · simp [hlw, hmw, hlφ, hmφ]; split_ifs <;> simp <;> omega
              · simp [hlw, hmw, hlφ, hmφ]; split_ifs <;> simp <;> omega
              · simp [hlw, hmw, hlφ, hmφ]; split_ifs <;> simp <;> omega
          · have h11 : g.val = 11 := by omega
            simp only [h1, h2, h11, dite_false, dite_true, show ¬ 3 + l.val < 3 by omega,
              show ¬ 3 + m.val < 3 by omega]
            by_cases hlφ : 36 ≤ l.val <;> by_cases hmφ : 36 ≤ m.val
            · simp [hlφ, hmφ, show ¬ 3 + l.val < 27 by omega, show ¬ 3 + l.val < 36 by omega,
                show ¬ 3 + l.val < 39 by omega, show 39 ≤ 3 + m.val by omega,
                show 3 + l.val - 39 = l.val - 36 by omega,
                show 3 + m.val - 39 = m.val - 36 by omega]
            · simp [hlφ, hmφ]; split_ifs <;> simp <;> omega
            · simp [hlφ, hmφ]; split_ifs <;> simp <;> omega
            · simp [hlφ, hmφ]; split_ifs <;> simp <;> omega
      rw [← Finset.sum_sub_distrib]
      have hterm : ∀ m : Fin 40,
          (∑ C, (smWeylFermiGen g (occ C)) A •
              ∑ B, toFermiMatrix (smQuatField1P P Y m) C B • xL (smQCoord m) ⟨u.val B, u.2 B⟩ -
           ∑ C, toFermiMatrix (smQuatField1P P Y m) A C •
              ∑ B, (smWeylFermiGen g (occ B)) C • xL (smQCoord m) ⟨u.val B, u.2 B⟩) =
          ∑ l : Fin 40, ∑ B,
            (((smWeylFieldDeriv g l m : ℝ) : ℂ) * toFermiMatrix (smQuatField1P P Y l) A B) •
              xL (smQCoord m) ⟨u.val B, u.2 B⟩ := fun m => by
        simp only [Finset.smul_sum, smul_smul]
        rw [Finset.sum_comm, Finset.sum_comm (f := fun C B =>
          (toFermiMatrix (smQuatField1P P Y m) A C * (smWeylFermiGen g (occ B)) C) •
            xL (smQCoord m) ⟨u.val B, u.2 B⟩), ← Finset.sum_sub_distrib]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun B _ => ?_
        rw [← Finset.sum_smul, ← Finset.sum_smul, ← sub_smul]
        rw [hmat_comm (smQuatField1P P Y m) _ (smWeylGen1P_comm_field P Y g m) A B]
        have hlin : toFermiMatrix (∑ l : Fin 40, (smWeylFieldDeriv g l m : ℂ) • smQuatField1P P Y l) A B =
            ∑ l : Fin 40, (smWeylFieldDeriv g l m : ℂ) * toFermiMatrix (smQuatField1P P Y l) A B := by
          have hsum_mb : ∀ (s : Finset (Fin 40)) (M : Fin 40 → Matrix SmMatterIndex SmMatterIndex ℂ),
              matterBilin (∑ l ∈ s, M l) = ∑ l ∈ s, matterBilin (M l) := fun s M => by
            induction s using Finset.induction with
            | empty => ext; simp [matterBilin, fermiBilin]
            | insert x s hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, ← ih]; exact fermiBilin_add' _ _
          simp only [toFermiMatrix, fermiOpMatrix, inner_eq_sum, occ, hsum_mb,
            LinearMap.sum_apply, WithLp.ofLp_sum, Finset.sum_apply,
            show ∀ l, matterBilin ((smWeylFieldDeriv g l m : ℂ) • smQuatField1P P Y l) =
              (smWeylFieldDeriv g l m : ℂ) • matterBilin (smQuatField1P P Y l) from
              fun l => fermiBilin_smul _ _]
          simp [Finset.sum_mul, Finset.mul_sum]
        rw [hlin, Finset.sum_smul]
      simp_rw [hterm]
      rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun B _ => ?_
      rw [hfd_eq l m, Complex.ofReal_neg, neg_mul, neg_smul]
    exact eq_of_sub_eq_zero (by linear_combination hbos_sum + hferm_diff)
  -- Combine B + D + Q
  rw [show (smBosGenOp g ⟨(smMomContModel P).innerHam ⟨u.val A, u.2 A⟩ +
        (∑ j : Fin 3, ∑ B, toFermiMatrix (smDirac1P j) A B • xL (smKCoord j) ⟨u.val B, u.2 B⟩) +
        (∑ m : Fin 40, ∑ B, toFermiMatrix (smQuatField1P P Y m) A B • xL (smQCoord m) ⟨u.val B, u.2 B⟩), _⟩ : L2d 43) =
      (smBosGenOp g ⟨(smMomContModel P).innerHam ⟨u.val A, u.2 A⟩, _⟩ : L2d 43) +
      (∑ j : Fin 3, (smBosGenOp g ⟨∑ B, toFermiMatrix (smDirac1P j) A B • xL (smKCoord j) ⟨u.val B, u.2 B⟩, _⟩ : L2d 43)) +
      (∑ m : Fin 40, (smBosGenOp g ⟨∑ B, toFermiMatrix (smQuatField1P P Y m) A B • xL (smQCoord m) ⟨u.val B, u.2 B⟩, _⟩ : L2d 43)) by
        have hlin : (⟨(smMomContModel P).innerHam ⟨u.val A, u.2 A⟩ +
            (∑ j : Fin 3, ∑ B, toFermiMatrix (smDirac1P j) A B • xL (smKCoord j) ⟨u.val B, u.2 B⟩) +
            (∑ m : Fin 40, ∑ B, toFermiMatrix (smQuatField1P P Y m) A B • xL (smQCoord m) ⟨u.val B, u.2 B⟩), _⟩ :
              polyGaussCore (d := 43)) =
          ⟨(smMomContModel P).innerHam ⟨u.val A, u.2 A⟩, _⟩ +
          (∑ j : Fin 3, ⟨∑ B, toFermiMatrix (smDirac1P j) A B • xL (smKCoord j) ⟨u.val B, u.2 B⟩, _⟩) +
          (∑ m : Fin 40, ⟨∑ B, toFermiMatrix (smQuatField1P P Y m) A B • xL (smQCoord m) ⟨u.val B, u.2 B⟩, _⟩) := by
            ext; simp
        rw [hlin, map_add, map_add, map_sum, map_sum]; simp]
  simp_rw [smul_add, Finset.sum_add_distrib, map_add, map_sum, map_smul]
  have hD_sum := Finset.sum_congr rfl fun j _ => hD j
  simp only [Finset.sum_add_distrib] at hD_sum
  have hB' : (smMomContModel P).innerHam (⟨(smBosGenOp g ⟨u.val A, u.2 A⟩ : L2d 43) +
      ∑ B, (smWeylFermiGen g (occ B)) A • u.val B, _⟩) =
      (smMomContModel P).innerHam (smBosGenOp g ⟨u.val A, u.2 A⟩) +
      ∑ B, (smWeylFermiGen g (occ B)) A • (smMomContModel P).innerHam ⟨u.val B, u.2 B⟩ := by
    have hlin : (⟨(smBosGenOp g ⟨u.val A, u.2 A⟩ : L2d 43) +
        ∑ B, (smWeylFermiGen g (occ B)) A • u.val B, _⟩ : polyGaussCore (d := 43)) =
      smBosGenOp g ⟨u.val A, u.2 A⟩ + ∑ B, (smWeylFermiGen g (occ B)) A • ⟨u.val B, u.2 B⟩ := by
      ext; simp
    rw [hlin, map_add, map_sum]; congr 1; exact Finset.sum_congr rfl fun B _ => map_smul _ _ _
  have hK_rhs : ∀ j : Fin 3,
      ∑ B, toFermiMatrix (smDirac1P j) A B •
        xL (smKCoord j) ⟨(smBosGenOp g ⟨u.val B, u.2 B⟩ : L2d 43) +
          ∑ C, (smWeylFermiGen g (occ C)) B • u.val C, _⟩ =
      ∑ B, toFermiMatrix (smDirac1P j) A B • xL (smKCoord j) (smBosGenOp g ⟨u.val B, u.2 B⟩) +
      ∑ B, toFermiMatrix (smDirac1P j) A B •
        ∑ C, (smWeylFermiGen g (occ C)) B • xL (smKCoord j) ⟨u.val C, u.2 C⟩ := fun j => by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun B _ => by
      have hlin : (⟨(smBosGenOp g ⟨u.val B, u.2 B⟩ : L2d 43) +
          ∑ C, (smWeylFermiGen g (occ C)) B • u.val C, _⟩ : polyGaussCore (d := 43)) =
        smBosGenOp g ⟨u.val B, u.2 B⟩ + ∑ C, (smWeylFermiGen g (occ C)) B • ⟨u.val C, u.2 C⟩ := by
        ext; simp
      rw [hlin, map_add, map_sum, smul_add]; congr 2
      exact Finset.sum_congr rfl fun C _ => map_smul _ _ _
  have hQ_rhs : ∀ m : Fin 40,
      ∑ B, toFermiMatrix (smQuatField1P P Y m) A B •
        xL (smQCoord m) ⟨(smBosGenOp g ⟨u.val B, u.2 B⟩ : L2d 43) +
          ∑ C, (smWeylFermiGen g (occ C)) B • u.val C, _⟩ =
      ∑ B, toFermiMatrix (smQuatField1P P Y m) A B • xL (smQCoord m) (smBosGenOp g ⟨u.val B, u.2 B⟩) +
      ∑ B, toFermiMatrix (smQuatField1P P Y m) A B •
        ∑ C, (smWeylFermiGen g (occ C)) B • xL (smQCoord m) ⟨u.val C, u.2 C⟩ := fun m => by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun B _ => by
      have hlin : (⟨(smBosGenOp g ⟨u.val B, u.2 B⟩ : L2d 43) +
          ∑ C, (smWeylFermiGen g (occ C)) B • u.val C, _⟩ : polyGaussCore (d := 43)) =
        smBosGenOp g ⟨u.val B, u.2 B⟩ + ∑ C, (smWeylFermiGen g (occ C)) B • ⟨u.val C, u.2 C⟩ := by
        ext; simp
      rw [hlin, map_add, map_sum, smul_add]; congr 2
      exact Finset.sum_congr rfl fun C _ => map_smul _ _ _
  simp_rw [hB', hK_rhs, hQ_rhs, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun C j => (smWeylFermiGen g (occ C)) A • _),
    Finset.sum_comm (f := fun C m => (smWeylFermiGen g (occ C)) A • _)]
  rw [hB]
  linear_combination hD_sum + hQ_sum

/-! ## Part 2 — Positive-Definite Ghost-Extended Space & Post-Weyl-Gauge SM BRST Charge -/

/-- **Positive-definite ghost-extended SM Hilbert space** `H_SM ⊗ F_CAR(12)` (`book.tex` 6942–6958):
ghosts obey standard positive-definite CAR with **zero Krein metric**. -/
abbrev SmBrstSpace : Type :=
  CoupledSpace (CoupledSpace (L2d 43) (Finset (Fin 96))) (Finset (Fin 12))

/-- Dense core `D_core ⊗ F_CAR(12)` of the post-Weyl-gauge SM BRST charge. -/
abbrev smBrstCore : Submodule ℂ SmBrstSpace :=
  coupledCore smInnerCore (Finset (Fin 12))

/-- Polymorphic lift of a core operator to `coupledCore D (Finset (Fin 12))` (avoids unfolding
`FermiFock 96` / `L2d 43`). -/
def liftGhost0Poly {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (D : Submodule ℂ H) (O : Module.End ℂ D) :
    Module.End ℂ (coupledCore D (Finset (Fin 12))) where
  toFun v := ⟨WithLp.toLp 2 fun G => (O ⟨v.1.ofLp G, v.2 G⟩).1,
    fun G => (O ⟨v.1.ofLp G, v.2 G⟩).2⟩
  map_add' u v := Subtype.ext <| PiLp.ext fun G => by
    change (O (⟨u.1.ofLp G, u.2 G⟩ + ⟨v.1.ofLp G, v.2 G⟩)).1 =
      (O ⟨u.1.ofLp G, u.2 G⟩).1 + (O ⟨v.1.ofLp G, v.2 G⟩).1
    rw [O.map_add]; rfl
  map_smul' c u := Subtype.ext <| PiLp.ext fun G => by
    change (O (c • ⟨u.1.ofLp G, u.2 G⟩)).1 = c • (O ⟨u.1.ofLp G, u.2 G⟩).1
    rw [O.map_smul]; rfl

/-- Polymorphic lift of a finite-ghost-Fock operator to `coupledCore D (Finset (Fin 12))`. -/
def liftGhostOpPoly {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (D : Submodule ℂ H) (F : Module.End ℂ (FermiFock 12)) :
    Module.End ℂ (coupledCore D (Finset (Fin 12))) where
  toFun v := ⟨WithLp.toLp 2 fun G => ∑ H : Finset (Fin 12), (F (occ H)).ofLp G • v.1.ofLp H,
    fun G => by
      change (∑ H : Finset (Fin 12), (F (occ H)).ofLp G • v.1.ofLp H) ∈ D
      exact Submodule.sum_mem D fun H _ => Submodule.smul_mem D _ (v.2 H)⟩
  map_add' u v := Subtype.ext <| PiLp.ext fun G => by
    change ∑ H, (F (occ H)).ofLp G • (u.1.ofLp H + v.1.ofLp H) =
      (∑ H, (F (occ H)).ofLp G • u.1.ofLp H) + ∑ H, (F (occ H)).ofLp G • v.1.ofLp H
    simp [smul_add, Finset.sum_add_distrib]
  map_smul' c u := Subtype.ext <| PiLp.ext fun G => by
    change ∑ H, (F (occ H)).ofLp G • (c • u.1.ofLp H) =
      c • ∑ H, (F (occ H)).ofLp G • u.1.ofLp H
    simp [Finset.smul_sum, smul_comm c]

private theorem liftGhost0Poly_apply {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (D : Submodule ℂ H) (O : Module.End ℂ D) (v : coupledCore D (Finset (Fin 12)))
    (G : Finset (Fin 12)) :
    (liftGhost0Poly D O v).1.ofLp G = (O ⟨v.1.ofLp G, v.2 G⟩).1 := by
  simp [liftGhost0Poly]

private theorem liftGhostOpPoly_apply {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (D : Submodule ℂ H) (F : Module.End ℂ (FermiFock 12)) (v : coupledCore D (Finset (Fin 12)))
    (G : Finset (Fin 12)) :
    (liftGhostOpPoly D F v).1.ofLp G = ∑ H : Finset (Fin 12), (F (occ H)).ofLp G • v.1.ofLp H := by
  simp [liftGhostOpPoly]

/-- Lift an operator on `smInnerCore` to `smBrstCore` (acting trivially on ghosts). -/
def liftGhost0 (O : Module.End ℂ smInnerCore) : Module.End ℂ smBrstCore :=
  liftGhost0Poly smInnerCore O

/-- Lift a finite-ghost-Fock operator `F : Module.End ℂ (FermiFock 12)` to `smBrstCore`. -/
def liftGhostOp (F : Module.End ℂ (FermiFock 12)) : Module.End ℂ smBrstCore :=
  liftGhostOpPoly smInnerCore F

private theorem liftGhost0Poly_comm_liftGhostOpPoly {H : Type} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (D : Submodule ℂ H) (O : Module.End ℂ D)
    (F : Module.End ℂ (FermiFock 12)) :
    liftGhost0Poly D O * liftGhostOpPoly D F = liftGhostOpPoly D F * liftGhost0Poly D O := by
  ext1 v; refine Subtype.ext <| PiLp.ext fun G => ?_
  rw [Module.End.mul_apply, Module.End.mul_apply, liftGhost0Poly_apply]
  conv_rhs => rw [liftGhostOpPoly_apply]
  have hlin : (⟨(liftGhostOpPoly D F v).1.ofLp G, (liftGhostOpPoly D F v).2 G⟩ : D) =
      ∑ H, (F (occ H)).ofLp G • ⟨v.1.ofLp H, v.2 H⟩ := by
    apply Subtype.ext
    refine (liftGhostOpPoly_apply D F v G).trans ?_
    exact (Submodule.coe_sum _ _).symm.trans (Finset.sum_congr rfl fun H _ => rfl)
  refine (congrArg (fun z : D => (O z).1) hlin).trans ?_
  rw [map_sum, Submodule.coe_sum]
  exact Finset.sum_congr rfl fun H _ => by
    rw [map_smul, Submodule.coe_smul, liftGhost0Poly_apply]

private theorem liftGhostOpPoly_mul {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (D : Submodule ℂ H) (F₁ F₂ : Module.End ℂ (FermiFock 12)) :
    liftGhostOpPoly D (F₁ * F₂) = liftGhostOpPoly D F₁ * liftGhostOpPoly D F₂ := by
  ext1 v; refine Subtype.ext <| PiLp.ext fun G => ?_
  have hexp : ∀ S : Finset (Fin 12), F₂ (occ S) = ∑ K, (F₂ (occ S)).ofLp K • occ K := fun S => by
    apply PiLp.ext; intro K
    rw [WithLp.ofLp_sum, Finset.sum_apply]
    simp [occ, EuclideanSpace.single_apply, Pi.single_apply, Finset.sum_ite_eq']
  rw [Module.End.mul_apply, liftGhostOpPoly_apply, liftGhostOpPoly_apply]
  simp_rw [liftGhostOpPoly_apply, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun H _ => ?_
  rw [Module.End.mul_apply]
  conv_lhs => rw [hexp H]
  simp only [map_sum, map_smul, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply,
    smul_eq_mul, Finset.sum_smul]
  exact Finset.sum_congr rfl fun i _ => by rw [mul_comm]

private theorem liftGhostOpPoly_add {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (D : Submodule ℂ H) (F₁ F₂ : Module.End ℂ (FermiFock 12)) :
    liftGhostOpPoly D (F₁ + F₂) = liftGhostOpPoly D F₁ + liftGhostOpPoly D F₂ := by
  ext1 v; refine Subtype.ext <| PiLp.ext fun G => ?_
  rw [LinearMap.add_apply, Submodule.coe_add, WithLp.ofLp_add, Pi.add_apply,
    liftGhostOpPoly_apply, liftGhostOpPoly_apply, liftGhostOpPoly_apply]
  change ∑ H, ((F₁ (occ H)).ofLp G + (F₂ (occ H)).ofLp G) • v.1.ofLp H = _
  simp [add_smul, Finset.sum_add_distrib]

private theorem liftGhostOpPoly_one {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (D : Submodule ℂ H) :
    liftGhostOpPoly D (1 : Module.End ℂ (FermiFock 12)) = 1 := by
  ext1 v; refine Subtype.ext <| PiLp.ext fun G => ?_
  rw [liftGhostOpPoly_apply, Module.End.one_apply]
  simp [occ, EuclideanSpace.single_apply, Pi.single_apply, Finset.sum_ite_eq']

private theorem liftGhostOpPoly_zero {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (D : Submodule ℂ H) :
    liftGhostOpPoly D (0 : Module.End ℂ (FermiFock 12)) = 0 := by
  ext1 v; refine Subtype.ext <| PiLp.ext fun G => ?_
  rw [liftGhostOpPoly_apply, LinearMap.zero_apply]
  simp

theorem liftGhost0_comm_liftGhostOp (O : Module.End ℂ smInnerCore)
    (F : Module.End ℂ (FermiFock 12)) :
    liftGhost0 O * liftGhostOp F = liftGhostOp F * liftGhost0 O :=
  liftGhost0Poly_comm_liftGhostOpPoly smInnerCore O F

theorem liftGhostOp_mul (F₁ F₂ : Module.End ℂ (FermiFock 12)) :
    liftGhostOp (F₁ * F₂) = liftGhostOp F₁ * liftGhostOp F₂ :=
  liftGhostOpPoly_mul smInnerCore F₁ F₂

theorem liftGhostOp_add (F₁ F₂ : Module.End ℂ (FermiFock 12)) :
    liftGhostOp (F₁ + F₂) = liftGhostOp F₁ + liftGhostOp F₂ :=
  liftGhostOpPoly_add smInnerCore F₁ F₂

theorem liftGhostOp_one : liftGhostOp (1 : Module.End ℂ (FermiFock 12)) = 1 :=
  liftGhostOpPoly_one smInnerCore

theorem liftGhostOp_zero : liftGhostOp (0 : Module.End ℂ (FermiFock 12)) = 0 :=
  liftGhostOpPoly_zero smInnerCore

/-- The 12 remnant Gauss generators on `smBrstCore`. -/
def smBrstGen (a : Fin 12) : Module.End ℂ smBrstCore := liftGhost0 (smCoupledGen a)

/-- The 12 positive-definite CAR ghost creation operators `χ_a = c_a†` on `smBrstCore`. -/
def smBrstChi (a : Fin 12) : Module.End ℂ smBrstCore := liftGhostOp (creat a)

/-- The 12 positive-definite CAR ghost annihilation operators `β_a = c_a` on `smBrstCore`. -/
def smBrstBeta (a : Fin 12) : Module.End ℂ smBrstCore := liftGhostOp (annih a)

/-- Ghost-number operator `N_gh` on `smBrstCore`. -/
def smBrstGhostNum : Module.End ℂ smBrstCore where
  toFun v := ⟨WithLp.toLp 2 fun G => (G.card : ℂ) • v.val G,
    fun G => Submodule.smul_mem _ _ (v.2 G)⟩
  map_add' u v := Subtype.ext <| PiLp.ext fun G => by
    change (G.card : ℂ) • (u.1.ofLp G + v.1.ofLp G) =
      (G.card : ℂ) • u.1.ofLp G + (G.card : ℂ) • v.1.ofLp G
    simp [smul_add]
  map_smul' c u := Subtype.ext <| PiLp.ext fun G => by
    change (G.card : ℂ) • (c • u.1.ofLp G) = c • ((G.card : ℂ) • u.1.ofLp G)
    simp [smul_comm c]

/-- Weyl-gauge SM Hamiltonian `H_W ⊗ 1` on `smBrstCore` (valid when `H_W` preserves `smInnerCore`). -/
def smBrstFullHam (P : SmParams) (Y : SmYukawaData)
    (hpres : ∀ u : smInnerCore, smMomContFullHam P (smWeylCouplings P Y) u ∈ smInnerCore) :
    Module.End ℂ smBrstCore :=
  liftGhost0
    { toFun := fun u => ⟨smMomContFullHam P (smWeylCouplings P Y) u, hpres u⟩
      map_add' := fun u v => Subtype.ext (map_add _ u v)
      map_smul' := fun c u => Subtype.ext (map_smul _ c u) }

/-- **Positive-definite CAR for the 12 Weyl-gauge ghosts (`book.tex` 6942–6958).** -/
theorem smBrstGhostCAR : GhostCAR smBrstChi smBrstBeta :=
  { chichi := fun a b => by
      simp only [smBrstChi, ← liftGhostOp_mul, ← liftGhostOp_add]
      change liftGhostOp (creat a ∘ₗ creat b + creat b ∘ₗ creat a) = 0
      rw [car_creat_creat a b, liftGhostOp_zero]
    betabeta := fun a b => by
      simp only [smBrstBeta, ← liftGhostOp_mul, ← liftGhostOp_add]
      change liftGhostOp (annih a ∘ₗ annih b + annih b ∘ₗ annih a) = 0
      rw [car_annih_annih a b, liftGhostOp_zero]
    betachi := fun a b => by
      simp only [smBrstChi, smBrstBeta, ← liftGhostOp_mul, ← liftGhostOp_add]
      change liftGhostOp (annih a ∘ₗ creat b + creat b ∘ₗ annih a) = _
      by_cases hab : a = b
      · subst hab; rw [car_annih_creat_self, liftGhostOp_one]; simp
      · rw [car_annih_creat_of_ne hab, liftGhostOp_zero]; simp [hab] }

theorem smBrstGen_comm_chi (a b : Fin 12) :
    smBrstGen a * smBrstChi b = smBrstChi b * smBrstGen a :=
  liftGhost0_comm_liftGhostOp _ _

theorem smBrstGen_comm_beta (a b : Fin 12) :
    smBrstGen a * smBrstBeta b = smBrstBeta b * smBrstGen a :=
  liftGhost0_comm_liftGhostOp _ _

theorem smBrstGen_lie (a b : Fin 12) :
    smBrstGen a * smBrstGen b - smBrstGen b * smBrstGen a =
      ∑ c : Fin 12, smStruct su3Fabc a b c • smBrstGen c := by
  ext v G
  have h := congrArg (fun L : Module.End ℂ smInnerCore => (L ⟨v.val G, v.2 G⟩).1)
    (smCoupledGen_lie a b)
  simpa [smBrstGen, liftGhost0, LinearMap.sum_apply] using h

/-- **The post-Weyl-gauge Standard Model BRST charge**
`Ω_SM = ∑_a χ_a K_a − ½ ∑_{a,b,c} f_{abc} χ_a χ_b β_c` on the positive-definite Hilbert space
`H_SM ⊗ F_CAR(12)` (`book.tex` 7085, 7344–7370). -/
def smWeylBrstCharge : Module.End ℂ smBrstCore :=
  brstCharge (smStruct su3Fabc) smBrstChi smBrstBeta smBrstGen

/-- **Nilpotency `Ω_SM² = 0`** on the positive-definite ghost-extended SM space. -/
theorem smWeylBrstCharge_nilpotent : smWeylBrstCharge * smWeylBrstCharge = 0 :=
  brstCharge_nilpotent (smStruct su3Fabc) smBrstChi smBrstBeta smBrstGen
    smBrstGhostCAR smBrstGen_comm_chi smBrstGen_comm_beta smBrstGen_lie
    (smStruct_antisymm su3GaugeAlgebra.antisymm)
    (smStruct_jacobi su3GaugeAlgebra.jacobi)

/-- **BRST invariance of the Weyl-gauge SM Hamiltonian:** `[Ω_SM, H_W ⊗ 1] = 0`. -/
theorem smWeylBrstCharge_comm_fullHam (P : SmParams) (hP : IsPhysicalGaugeParams P)
    (Y : SmYukawaData)
    (hpres : ∀ u : smInnerCore, smMomContFullHam P (smWeylCouplings P Y) u ∈ smInnerCore) :
    smWeylBrstCharge * smBrstFullHam P Y hpres = smBrstFullHam P Y hpres * smWeylBrstCharge := by
  have hG : ∀ a : Fin 12,
      smBrstGen a * smBrstFullHam P Y hpres = smBrstFullHam P Y hpres * smBrstGen a := by
    intro a; ext v G
    exact smCoupledGen_comm_fullHam P hP Y a ⟨v.val G, v.2 G⟩ (hpres ⟨v.val G, v.2 G⟩)
  have hχ : ∀ a : Fin 12,
      smBrstChi a * smBrstFullHam P Y hpres = smBrstFullHam P Y hpres * smBrstChi a :=
    fun a => (liftGhost0_comm_liftGhostOp _ _).symm
  have hβ : ∀ a : Fin 12,
      smBrstBeta a * smBrstFullHam P Y hpres = smBrstFullHam P Y hpres * smBrstBeta a :=
    fun a => (liftGhost0_comm_liftGhostOp _ _).symm
  unfold smWeylBrstCharge brstCharge BookProof.BRSTNilpotent.Q
  rw [sub_mul, mul_sub, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm]
  congr 1
  · refine Finset.sum_congr rfl fun a _ => by
      rw [mul_assoc, hG a, ← mul_assoc, hχ a, mul_assoc]
  · congr 1
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => by
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => by
        rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ => by
          rw [smul_mul_assoc, mul_smul_comm]; congr 1
          rw [mul_assoc, hβ c, ← mul_assoc, mul_assoc (smBrstChi a), hχ b,
            ← mul_assoc, hχ a, mul_assoc, mul_assoc]

/-- **`Ω_SM` has exact ghost number `+1`:** `[N_gh, Ω_SM] = Ω_SM`. -/
theorem smWeylBrstCharge_ghostDeg :
    smBrstGhostNum * smWeylBrstCharge - smWeylBrstCharge * smBrstGhostNum = smWeylBrstCharge := by
  have hN_chi : ∀ a : Fin 12,
      smBrstGhostNum * smBrstChi a - smBrstChi a * smBrstGhostNum = smBrstChi a := by
    intro a; ext v G
    have hcard : ∀ H : Finset (Fin 12),
        (G.card : ℂ) * (creat a (occ H)) G - (creat a (occ H)) G * (H.card : ℂ) =
          (creat a (occ H)) G := fun H => by
      simp only [creat_apply, occ, EuclideanSpace.single_apply]
      split_ifs with h1 h2
      · have : G.card = H.card + 1 := by
          rw [show G = insert a H by
            rw [← h2]; exact (Finset.insert_erase h1).symm,
            Finset.card_insert_of_notMem (by rw [← h2]; exact Finset.notMem_erase a G)]
        rw [this]; push_cast; ring
      · simp
      · simp
    change (G.card : ℂ) • ∑ H, (creat a (occ H)) G • v.val H -
        ∑ H, (creat a (occ H)) G • (H.card : ℂ) • v.val H =
      ∑ H, (creat a (occ H)) G • v.val H
    simp only [Finset.smul_sum, smul_smul, ← Finset.sum_sub_distrib, ← sub_smul]
    exact Finset.sum_congr rfl fun H _ => by rw [show (G.card : ℂ) * (creat a (occ H)) G -
      (creat a (occ H)) G * (H.card : ℂ) = (creat a (occ H)) G from hcard H]
  have hN_beta : ∀ a : Fin 12,
      smBrstGhostNum * smBrstBeta a - smBrstBeta a * smBrstGhostNum = -smBrstBeta a := by
    intro a; ext v G
    have hcard : ∀ H : Finset (Fin 12),
        (G.card : ℂ) * (annih a (occ H)) G - (annih a (occ H)) G * (H.card : ℂ) =
          -(annih a (occ H)) G := fun H => by
      simp only [annih_apply, occ, EuclideanSpace.single_apply]
      split_ifs with h1 h2
      · have : H.card = G.card + 1 := by
          rw [h2, Finset.card_insert_of_notMem h1]
        rw [this]; push_cast; ring
      · simp
      · simp
    change (G.card : ℂ) • ∑ H, (annih a (occ H)) G • v.val H -
        ∑ H, (annih a (occ H)) G • (H.card : ℂ) • v.val H =
      -∑ H, (annih a (occ H)) G • v.val H
    simp only [Finset.smul_sum, smul_smul, ← Finset.sum_sub_distrib, ← sub_smul,
      ← Finset.sum_neg_distrib, ← neg_smul]
    exact Finset.sum_congr rfl fun H _ => by rw [hcard H]
  have hN_G : ∀ a : Fin 12, smBrstGhostNum * smBrstGen a = smBrstGen a * smBrstGhostNum := by
    intro a; ext v G; simp [smBrstGhostNum, smBrstGen, liftGhost0, map_smul]
  unfold smWeylBrstCharge brstCharge BookProof.BRSTNilpotent.Q
  rw [mul_sub, sub_mul, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc]
  have hlin : (∑ a : Fin 12, smBrstGhostNum * (smBrstChi a * smBrstGen a)) -
      (∑ a : Fin 12, (smBrstChi a * smBrstGen a) * smBrstGhostNum) =
      ∑ a : Fin 12, smBrstChi a * smBrstGen a := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => by
      rw [← mul_assoc, mul_assoc (smBrstChi a), ← hN_G a, ← mul_assoc, ← sub_mul, hN_chi a]
  have hcub : ∀ a b c : Fin 12,
      smBrstGhostNum * (smBrstChi a * smBrstChi b * smBrstBeta c) -
        (smBrstChi a * smBrstChi b * smBrstBeta c) * smBrstGhostNum =
      smBrstChi a * smBrstChi b * smBrstBeta c := fun a b c => by
    have h1 := hN_chi a; have h2 := hN_chi b; have h3 := hN_beta c
    have hc1 : smBrstGhostNum * smBrstChi a = smBrstChi a * smBrstGhostNum + smBrstChi a := by
      exact eq_add_of_sub_eq' h1
    have hc2 : smBrstGhostNum * smBrstChi b = smBrstChi b * smBrstGhostNum + smBrstChi b := by
      exact eq_add_of_sub_eq' h2
    have hc3 : smBrstGhostNum * smBrstBeta c = smBrstBeta c * smBrstGhostNum - smBrstBeta c := by
      exact eq_sub_of_add_eq (by rw [← h3]; abel)
    calc smBrstGhostNum * (smBrstChi a * smBrstChi b * smBrstBeta c) -
            (smBrstChi a * smBrstChi b * smBrstBeta c) * smBrstGhostNum
        = (smBrstGhostNum * smBrstChi a) * (smBrstChi b * smBrstBeta c) -
            smBrstChi a * smBrstChi b * smBrstBeta c * smBrstGhostNum := by noncomm_ring
      _ = smBrstChi a * (smBrstGhostNum * smBrstChi b) * smBrstBeta c +
            smBrstChi a * smBrstChi b * smBrstBeta c -
            smBrstChi a * smBrstChi b * smBrstBeta c * smBrstGhostNum := by rw [hc1]; noncomm_ring
      _ = smBrstChi a * smBrstChi b * (smBrstGhostNum * smBrstBeta c) +
            2 * (smBrstChi a * smBrstChi b * smBrstBeta c) -
            smBrstChi a * smBrstChi b * smBrstBeta c * smBrstGhostNum := by rw [hc2]; noncomm_ring
      _ = smBrstChi a * smBrstChi b * smBrstBeta c := by rw [hc3]; noncomm_ring
  have hQ : smBrstGhostNum * (∑ a, ∑ b, ∑ c, smStruct su3Fabc a b c •
        (smBrstChi a * smBrstChi b * smBrstBeta c)) -
      (∑ a, ∑ b, ∑ c, smStruct su3Fabc a b c •
        (smBrstChi a * smBrstChi b * smBrstBeta c)) * smBrstGhostNum =
      ∑ a, ∑ b, ∑ c, smStruct su3Fabc a b c •
        (smBrstChi a * smBrstChi b * smBrstBeta c) := by
    simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib,
      mul_smul_comm, smul_mul_assoc, ← smul_sub, hcub]
  linear_combination hlin - (1 / 2 : ℝ) • hQ

/-! ## Part 3 — All-States BRST Constraints & Operator Cohomology at Ghost Number 0 -/

/-- **Positive-definite isometric ghost-vacuum embedding** `ψ ↦ ψ ⊗ Ω_gh` into `SmBrstSpace`. -/
def embedGhostVac :
    CoupledSpace (L2d 43) (Finset (Fin 96)) →ₗᵢ[ℂ] SmBrstSpace where
  toFun ψ := WithLp.toLp 2 fun G => if G = ∅ then ψ else 0
  map_add' φ ψ := PiLp.ext fun G => by
    change (if G = ∅ then φ + ψ else 0) = (if G = ∅ then φ else 0) + (if G = ∅ then ψ else 0)
    split_ifs <;> simp
  map_smul' c ψ := PiLp.ext fun G => by
    change (if G = ∅ then c • ψ else 0) = c • (if G = ∅ then ψ else 0)
    split_ifs <;> simp
  norm_map' ψ := by
    have hsq : ‖(WithLp.toLp 2 fun G : Finset (Fin 12) => if G = ∅ then ψ else 0 :
        SmBrstSpace)‖ ^ 2 = ‖ψ‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      simp [apply_ite (fun x => ‖x‖ ^ 2)]
    change ‖(WithLp.toLp 2 fun G : Finset (Fin 12) => if G = ∅ then ψ else 0 :
      SmBrstSpace)‖ = ‖ψ‖
    nlinarith [norm_nonneg ψ, norm_nonneg (WithLp.toLp 2 fun G : Finset (Fin 12) =>
      if G = ∅ then ψ else 0 : SmBrstSpace)]

/-- Core restriction of `embedGhostVac`. -/
def embedGhostVacCore : smInnerCore →ₗ[ℂ] smBrstCore where
  toFun u := ⟨embedGhostVac u.1, fun G => by
    change (if G = ∅ then u.1 else 0) ∈ smInnerCore
    split_ifs
    · exact u.2
    · exact Submodule.zero_mem _⟩
  map_add' u v := Subtype.ext <| PiLp.ext fun G => by
    change (if G = ∅ then u.1 + v.1 else 0) = (if G = ∅ then u.1 else 0) + (if G = ∅ then v.1 else 0)
    split_ifs <;> simp
  map_smul' c u := Subtype.ext <| PiLp.ext fun G => by
    change (if G = ∅ then c • u.1 else 0) = c • (if G = ∅ then u.1 else 0)
    split_ifs <;> simp

/-- **Ghosts drop out of every inner product** (`book.tex` 6954–6958). -/
theorem embedGhostVac_inner (φ ψ : CoupledSpace (L2d 43) (Finset (Fin 96))) :
    ⟪embedGhostVac φ, embedGhostVac ψ⟫_ℂ = ⟪φ, ψ⟫_ℂ :=
  embedGhostVac.inner_map_map φ ψ

private theorem smBrstBeta_embedGhostVac (a : Fin 12) (u : smInnerCore) :
    smBrstBeta a (embedGhostVacCore u) = 0 := by
  ext G
  change ∑ H : Finset (Fin 12), (annih a (occ H)) G • (if H = ∅ then u.1 else 0) = 0
  rw [Finset.sum_eq_single ∅]
  · simp [annih_apply, occ]
  · intro H _ hH; simp [hH]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Action of `Ω_SM` on any ghost-vacuum state `u ⊗ Ω_gh`. -/
theorem smWeylBrstCharge_embedGhostVac (u : smInnerCore) :
    smWeylBrstCharge (embedGhostVacCore u) =
      ∑ a : Fin 12, smBrstChi a (embedGhostVacCore (smCoupledGen a u)) := by
  unfold smWeylBrstCharge brstCharge BookProof.BRSTNilpotent.Q
  simp only [LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.smul_apply,
    LinearMap.mul_apply, smBrstBeta_embedGhostVac, map_zero, smul_zero,
    Finset.sum_const_zero, sub_zero]
  refine Finset.sum_congr rfl fun a _ => ?_
  congr 1; ext G
  change (if G = ∅ then (smCoupledGen a u).1 else 0) =
    (smCoupledGen a ⟨if G = ∅ then u.1 else 0, _⟩).1
  split_ifs <;> simp

/-- **Ghost-0 state BRST closure iff all 12 remnant Gauss generators vanish:**
`Ω_SM (u ⊗ Ω_gh) = 0 ↔ ∀ a, K_a u = 0`. -/
theorem smWeylBrstClosed_ghostVac_iff_gen_zero (u : smInnerCore) :
    smWeylBrstCharge (embedGhostVacCore u) = 0 ↔ ∀ a : Fin 12, smCoupledGen a u = 0 := by
  rw [smWeylBrstCharge_embedGhostVac]
  constructor
  · intro h a
    have hG := congrArg (fun v : smBrstCore => v.val {a}) h
    have heval : ∀ b : Fin 12,
        (smBrstChi b (embedGhostVacCore (smCoupledGen b u))).val {a} =
          if b = a then (smCoupledGen b u).1 else 0 := fun b => by
      change ∑ H : Finset (Fin 12), (creat b (occ H)) {a} •
          (if H = ∅ then (smCoupledGen b u).1 else 0) = _
      rw [Finset.sum_eq_single ∅]
      · simp only [ite_true, creat_apply, occ, EuclideanSpace.single_apply, Finset.mem_singleton,
          show (a = b) = (b = a) from eq_comm]
        by_cases hba : b = a
        · subst hba; simp
        · simp [hba, Ne.symm hba]
      · intro H _ hH; simp [hH]
      · intro h'; exact absurd (Finset.mem_univ _) h'
    simp only [Submodule.coe_sum, WithLp.ofLp_sum, Finset.sum_apply, Submodule.coe_zero,
      PiLp.zero_apply, heval, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hG
    exact Subtype.ext hG
  · intro h; simp [h]

/-- **Operator-level BRST closure at ghost number 0 equals exact gauge invariance on ALL states:**
`[Ω_SM, O ⊗ 1] = 0 ↔ ∀ a, [K_a, O] = 0`. -/
theorem brst_closed_ghost0_iff_gauge_invariant (O : Module.End ℂ smInnerCore) :
    smWeylBrstCharge * liftGhost0 O = liftGhost0 O * smWeylBrstCharge ↔
      ∀ a : Fin 12, smCoupledGen a * O = O * smCoupledGen a := by
  constructor
  · intro h a
    ext u
    have h1 := congrArg (fun L : Module.End ℂ smBrstCore =>
      (L (embedGhostVacCore u)).val {a}) h
    have hev : ∀ (w : smInnerCore),
        (smWeylBrstCharge (embedGhostVacCore w)).val {a} = (smCoupledGen a w).1 := fun w => by
      rw [smWeylBrstCharge_embedGhostVac]
      simp only [Submodule.coe_sum, WithLp.ofLp_sum, Finset.sum_apply]
      rw [Finset.sum_eq_single a]
      · change ∑ H : Finset (Fin 12), (creat a (occ H)) {a} •
            (if H = ∅ then (smCoupledGen a w).1 else 0) = _
        rw [Finset.sum_eq_single ∅]
        · simp [creat_apply, occ, EuclideanSpace.single_apply]
        · intro H _ hH; simp [hH]
        · intro h'; exact absurd (Finset.mem_univ _) h'
      · intro b _ hba
        change ∑ H : Finset (Fin 12), (creat b (occ H)) {a} •
            (if H = ∅ then (smCoupledGen b w).1 else 0) = 0
        rw [Finset.sum_eq_single ∅]
        · simp [creat_apply, occ, EuclideanSpace.single_apply, Ne.symm hba]
        · intro H _ hH; simp [hH]
        · intro h'; exact absurd (Finset.mem_univ _) h'
      · intro h'; exact absurd (Finset.mem_univ _) h'
    have hL : ((smWeylBrstCharge * liftGhost0 O) (embedGhostVacCore u)).val {a} =
        (smCoupledGen a (O u)).1 := by
      have : liftGhost0 O (embedGhostVacCore u) = embedGhostVacCore (O u) := by
        ext G; change (O ⟨if G = ∅ then u.1 else 0, _⟩).1 = if G = ∅ then (O u).1 else 0
        split_ifs <;> simp
      change (smWeylBrstCharge (liftGhost0 O (embedGhostVacCore u))).val {a} = _
      rw [this, hev (O u)]
    have hR : ((liftGhost0 O * smWeylBrstCharge) (embedGhostVacCore u)).val {a} =
        (O (smCoupledGen a u)).1 := by
      change (O ⟨(smWeylBrstCharge (embedGhostVacCore u)).val {a}, _⟩).1 = _
      exact congrArg (fun z : smInnerCore => (O z).1) (Subtype.ext (hev u))
    exact hL.symm.trans (h1.trans hR)
  · intro h
    have hG : ∀ a : Fin 12, smBrstGen a * liftGhost0 O = liftGhost0 O * smBrstGen a := by
      intro a; ext v G
      exact congrArg (fun L : Module.End ℂ smInnerCore => (L ⟨v.val G, v.2 G⟩).1) (h a)
    have hχ : ∀ a : Fin 12, smBrstChi a * liftGhost0 O = liftGhost0 O * smBrstChi a :=
      fun a => (liftGhost0_comm_liftGhostOp _ _).symm
    have hβ : ∀ a : Fin 12, smBrstBeta a * liftGhost0 O = liftGhost0 O * smBrstBeta a :=
      fun a => (liftGhost0_comm_liftGhostOp _ _).symm
    unfold smWeylBrstCharge brstCharge BookProof.BRSTNilpotent.Q
    rw [sub_mul, mul_sub, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm]
    congr 1
    · refine Finset.sum_congr rfl fun a _ => by
        rw [mul_assoc, hG a, ← mul_assoc, hχ a, mul_assoc]
    · congr 1
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => by
        rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => by
          rw [Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun c _ => by
            rw [smul_mul_assoc, mul_smul_comm]; congr 1
            rw [mul_assoc, hβ c, ← mul_assoc, mul_assoc (smBrstChi a), hχ b,
              ← mul_assoc, hχ a, mul_assoc, mul_assoc]

/-- **BRST-exact shifts at ghost number 0 equal the exact left constraint ideal on ALL states:**
`{Ω_SM, ∑_a B_a ⊗ β_a} (u ⊗ Ω_gh) = (∑_a B_a K_a u) ⊗ Ω_gh`. -/
theorem brst_exact_ghost0_eq_constraint_ideal (B : Fin 12 → Module.End ℂ smInnerCore)
    (u : smInnerCore) :
    let Bop : Module.End ℂ smBrstCore := ∑ a : Fin 12, liftGhost0 (B a) * smBrstBeta a
    (smWeylBrstCharge * Bop + Bop * smWeylBrstCharge) (embedGhostVacCore u) =
      embedGhostVacCore (∑ a : Fin 12, B a (smCoupledGen a u)) := by
  intro Bop
  have h1 : Bop (embedGhostVacCore u) = 0 := by
    simp [Bop, LinearMap.sum_apply, LinearMap.mul_apply, smBrstBeta_embedGhostVac]
  rw [LinearMap.add_apply, LinearMap.mul_apply, LinearMap.mul_apply, h1, map_zero, zero_add,
    smWeylBrstCharge_embedGhostVac]
  simp only [Bop, LinearMap.sum_apply, map_sum, LinearMap.mul_apply]
  have hpair : ∀ a b : Fin 12,
      smBrstBeta a (smBrstChi b (embedGhostVacCore (smCoupledGen b u))) =
        if a = b then embedGhostVacCore (smCoupledGen b u) else 0 := fun a b => by
    have hcar := congrArg (fun L : Module.End ℂ smBrstCore =>
      L (embedGhostVacCore (smCoupledGen b u))) (smBrstGhostCAR.betachi a b)
    simp only [LinearMap.add_apply, LinearMap.mul_apply, smBrstBeta_embedGhostVac, map_zero,
      add_zero] at hcar
    simpa [LinearMap.one_apply] using hcar
  simp_rw [hpair]
  have hsum : ∑ a : Fin 12, ∑ b : Fin 12,
      liftGhost0 (B a) (if a = b then embedGhostVacCore (smCoupledGen b u) else 0) =
      ∑ a : Fin 12, embedGhostVacCore (B a (smCoupledGen a u)) := by
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_eq_single a]
    · simp only [ite_true]; ext G
      change (B a ⟨if G = ∅ then (smCoupledGen a u).1 else 0, _⟩).1 =
        if G = ∅ then (B a (smCoupledGen a u)).1 else 0
      split_ifs <;> simp
    · intro b _ hba; simp [Ne.symm hba]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hsum, map_sum]

/-- Every ghost-0 BRST-exact shift vanishes on every BRST-closed ghost-vacuum state. -/
theorem brst_exact_ghost0_vanishes_on_closed (B : Fin 12 → Module.End ℂ smInnerCore)
    {u : smInnerCore} (hclosed : smWeylBrstCharge (embedGhostVacCore u) = 0) :
    let Bop : Module.End ℂ smBrstCore := ∑ a : Fin 12, liftGhost0 (B a) * smBrstBeta a
    (smWeylBrstCharge * Bop + Bop * smWeylBrstCharge) (embedGhostVacCore u) = 0 := by
  rw [brst_exact_ghost0_eq_constraint_ideal]
  have hg := (smWeylBrstClosed_ghostVac_iff_gen_zero u).mp hclosed
  simp [hg]

/-! ## Part 4 — Gauge-Invariant Quadratic Casimirs & Non-Singlet Charged SM States -/

/-- `SU(3)_C` quadratic Casimir `∑_{a=0}^7 G_a²` on `smInnerCore`. -/
def smCasimirSU3 : Module.End ℂ smInnerCore :=
  ∑ a : Fin 8, smCoupledGauss ⟨a.val, by omega⟩ * smCoupledGauss ⟨a.val, by omega⟩

/-- `SU(2)_L` quadratic Casimir `∑_{m=0}^2 G_{8+m}²` on `smInnerCore`. -/
def smCasimirSU2 : Module.End ℂ smInnerCore :=
  ∑ m : Fin 3, smCoupledGauss ⟨8 + m.val, by omega⟩ * smCoupledGauss ⟨8 + m.val, by omega⟩

/-- `U(1)_Y` quadratic Casimir `G_{11}²` on `smInnerCore`. -/
def smCasimirU1 : Module.End ℂ smInnerCore :=
  smCoupledGauss ⟨11, by omega⟩ * smCoupledGauss ⟨11, by omega⟩

/-- Total quadratic Casimir `C_tot = C_SU3 + C_SU2 + C_U1 = ∑_{a=0}^{11} G_a²`. -/
def smCasimirTotal : Module.End ℂ smInnerCore :=
  smCasimirSU3 + smCasimirSU2 + smCasimirU1

private theorem smCasimirTotal_eq_sum :
    smCasimirTotal = ∑ a : Fin 12, smCoupledGauss a * smCoupledGauss a := by
  unfold smCasimirTotal smCasimirSU3 smCasimirSU2 smCasimirU1
  simp [Fin.sum_univ_twelve, Fin.sum_univ_eight, Fin.sum_univ_three]; abel

theorem smCasimirTotal_nonneg (u : smInnerCore) :
    0 ≤ (⟪u.1, (smCasimirTotal u).1⟫_ℂ).re := by
  rw [smCasimirTotal_eq_sum, LinearMap.sum_apply, Submodule.coe_sum, inner_sum, Complex.re_sum]
  refine Finset.sum_nonneg fun a _ => ?_
  rw [LinearMap.mul_apply, smCoupledGauss_isSymmetric a u (smCoupledGauss a u),
    inner_self_eq_norm_sq_to_K]
  exact_mod_cast sq_nonneg ‖(smCoupledGauss a u).1‖

/-- **`C_tot u = 0 ↔ ∀ a, K_a u = 0`** (`book.tex` 2383–2387). -/
theorem smCasimirTotal_eq_zero_iff (u : smInnerCore) :
    smCasimirTotal u = 0 ↔ ∀ a : Fin 12, smCoupledGen a u = 0 := by
  constructor
  · intro h a
    have h0 : (⟪u.1, (smCasimirTotal u).1⟫_ℂ).re = 0 := by simp [h]
    rw [smCasimirTotal_eq_sum, LinearMap.sum_apply, Submodule.coe_sum, inner_sum,
      Complex.re_sum] at h0
    have hterm : ∀ b : Fin 12, (⟪u.1, ((smCoupledGauss b * smCoupledGauss b) u).1⟫_ℂ).re =
        ‖(smCoupledGauss b u).1‖ ^ 2 := fun b => by
      rw [LinearMap.mul_apply, smCoupledGauss_isSymmetric b u (smCoupledGauss b u),
        inner_self_eq_norm_sq_to_K]
      simp
    simp_rw [hterm] at h0
    have ha := (Finset.sum_eq_zero_iff_of_nonneg fun b _ => sq_nonneg ‖(smCoupledGauss b u).1‖).mp
      h0 a (Finset.mem_univ a)
    have hga : (smCoupledGauss a u).1 = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp ha)
    have hsm : Complex.I • (smCoupledGen a u).1 = 0 := hga
    exact Subtype.ext ((smul_eq_zero.mp hsm).resolve_left Complex.I_ne_zero)
  · intro h
    rw [smCasimirTotal_eq_sum, LinearMap.sum_apply]
    refine Finset.sum_eq_zero fun a _ => by simp [smCoupledGauss, h a]

theorem smWeylBrstClosed_ghostVac_iff_casimir_zero (u : smInnerCore) :
    smWeylBrstCharge (embedGhostVacCore u) = 0 ↔ smCasimirTotal u = 0 :=
  (smWeylBrstClosed_ghostVac_iff_gen_zero u).trans (smCasimirTotal_eq_zero_iff u).symm

private theorem smBlockCasimir_comm_gen (S : Finset (Fin 12))
    (hclosed : ∀ (g : Fin 12) (a : Fin 12), a ∈ S → ∀ c : Fin 12,
      smStruct su3Fabc g a c ≠ 0 → c ∈ S)
    (g : Fin 12) :
    smCoupledGen g * (∑ a ∈ S, smCoupledGauss a * smCoupledGauss a) =
      (∑ a ∈ S, smCoupledGauss a * smCoupledGauss a) * smCoupledGen g := by
  have hcomm : smCoupledGen g * (∑ a ∈ S, smCoupledGen a * smCoupledGen a) -
      (∑ a ∈ S, smCoupledGen a * smCoupledGen a) * smCoupledGen g = 0 := by
    rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    have hstep : ∀ a ∈ S,
        smCoupledGen g * (smCoupledGen a * smCoupledGen a) -
          (smCoupledGen a * smCoupledGen a) * smCoupledGen g =
        ∑ c ∈ S, smStruct su3Fabc g a c •
          (smCoupledGen c * smCoupledGen a + smCoupledGen a * smCoupledGen c) := fun a ha => by
      have hl : smCoupledGen g * smCoupledGen a - smCoupledGen a * smCoupledGen g =
          ∑ c ∈ S, smStruct su3Fabc g a c • smCoupledGen c := by
        rw [smCoupledGen_lie g a]
        exact (Finset.sum_subset (Finset.subset_univ S) fun c _ hc => by
          by_contra hne
          exact hc (hclosed g a ha c (fun hz => hne (by simp [hz])))).symm
      calc smCoupledGen g * (smCoupledGen a * smCoupledGen a) -
              (smCoupledGen a * smCoupledGen a) * smCoupledGen g
          = (smCoupledGen g * smCoupledGen a - smCoupledGen a * smCoupledGen g) * smCoupledGen a +
              smCoupledGen a * (smCoupledGen g * smCoupledGen a - smCoupledGen a * smCoupledGen g) := by
            noncomm_ring
        _ = ∑ c ∈ S, smStruct su3Fabc g a c •
              (smCoupledGen c * smCoupledGen a + smCoupledGen a * smCoupledGen c) := by
            rw [hl, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun c _ => by
              rw [smul_mul_assoc, mul_smul_comm, smul_add]
    rw [Finset.sum_congr rfl hstep]
    have hneg : ∑ a ∈ S, ∑ c ∈ S, smStruct su3Fabc g a c •
        (smCoupledGen c * smCoupledGen a + smCoupledGen a * smCoupledGen c) =
      -∑ a ∈ S, ∑ c ∈ S, smStruct su3Fabc g a c •
        (smCoupledGen c * smCoupledGen a + smCoupledGen a * smCoupledGen c) := by
      rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun c _ => ?_
      have hanti : smStruct su3Fabc g c a = -smStruct su3Fabc g a c := by
        have h1 := smStruct_antisymm su3GaugeAlgebra.antisymm g c a
        have hcyc : ∀ x y z, smStruct su3Fabc x y z = smStruct su3Fabc y z x := fun x y z =>
          smStruct_jacobi su3GaugeAlgebra.jacobi |> fun _ => by
            -- total antisymmetry via su3GaugeAlgebra.cyclic and su2Struct
            unfold smStruct BookProof.SmBrstGhost.sumStruct
            rcases finSumFinEquiv.symm x with (x3 | x2) | x1 <;>
            rcases finSumFinEquiv.symm y with (y3 | y2) | y1 <;>
            rcases finSumFinEquiv.symm z with (z3 | z2) | z1 <;>
            simp <;> try exact su3GaugeAlgebra.cyclic _ _ _
            fin_cases x2 <;> fin_cases y2 <;> fin_cases z2 <;>
              norm_num [su2Struct, BookProof.SmBrstGhost.epsZ]
        rw [hcyc g c a, smStruct_antisymm su3GaugeAlgebra.antisymm c a g,
          ← hcyc g a c]
      rw [hanti, neg_smul, add_comm]
    exact eq_zero_of_eq_neg hneg
  have hsq : ∀ a : Fin 12, smCoupledGauss a * smCoupledGauss a =
      (-1 : ℂ) • (smCoupledGen a * smCoupledGen a) := fun a => by
    simp only [smCoupledGauss, smul_mul_smul_comm, Complex.I_mul_I]
  simp_rw [hsq, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, ← Finset.smul_sum]
  exact congrArg ((-1 : ℂ) • ·) (sub_eq_zero.mp hcomm)

theorem smCasimirSU3_comm_gen (g : Fin 12) :
    smCoupledGen g * smCasimirSU3 = smCasimirSU3 * smCoupledGen g := by
  let S : Finset (Fin 12) := Finset.univ.filter fun a => a.val < 8
  have heq : smCasimirSU3 = ∑ a ∈ S, smCoupledGauss a * smCoupledGauss a := by
    unfold smCasimirSU3
    let emb : Fin 8 → Fin 12 := fun a => ⟨a.val, by omega⟩
    rw [show S = Finset.univ.image emb by
      ext x; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, emb]
      exact ⟨fun hx => ⟨⟨x.val, hx⟩, Fin.ext rfl⟩, fun ⟨a, ha⟩ => ha ▸ a.isLt⟩,
      Finset.sum_image (fun x _ y _ h => Fin.ext (congrArg Fin.val h))]
  rw [heq]
  exact smBlockCasimir_comm_gen S (fun g' a ha c hne => by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
    by_contra hge; push_neg at hge
    apply hne; simp [smStruct, BookProof.SmBrstGhost.sumStruct, ha, hge]) g

theorem smCasimirSU2_comm_gen (g : Fin 12) :
    smCoupledGen g * smCasimirSU2 = smCasimirSU2 * smCoupledGen g := by
  let S : Finset (Fin 12) := Finset.univ.filter fun a => 8 ≤ a.val ∧ a.val < 11
  have heq : smCasimirSU2 = ∑ a ∈ S, smCoupledGauss a * smCoupledGauss a := by
    unfold smCasimirSU2
    let emb : Fin 3 → Fin 12 := fun m => ⟨8 + m.val, by omega⟩
    rw [show S = Finset.univ.image emb by
      ext x; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, emb]
      exact ⟨fun ⟨h1, h2⟩ => ⟨⟨x.val - 8, by omega⟩, Fin.ext (by omega)⟩,
        fun ⟨m, hm⟩ => by subst hm; omega⟩,
      Finset.sum_image (fun x _ y _ h => Fin.ext (by
        have := congrArg Fin.val h; dsimp [emb] at this; omega))]
  rw [heq]
  exact smBlockCasimir_comm_gen S (fun g' a ha c hne => by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
    by_contra hnot
    apply hne; simp [smStruct, BookProof.SmBrstGhost.sumStruct, ha, hnot]) g

theorem smCasimirU1_comm_gen (g : Fin 12) :
    smCoupledGen g * smCasimirU1 = smCasimirU1 * smCoupledGen g := by
  let S : Finset (Fin 12) := {⟨11, by omega⟩}
  have heq : smCasimirU1 = ∑ a ∈ S, smCoupledGauss a * smCoupledGauss a := by simp [smCasimirU1, S]
  rw [heq]
  exact smBlockCasimir_comm_gen S (fun g' a ha c hne => by
    have ha11 : a = ⟨11, by omega⟩ := Finset.mem_singleton.mp ha
    subst ha11; exfalso; apply hne; simp [smStruct, BookProof.SmBrstGhost.sumStruct]) g

/-- Each gauge-invariant Casimir is BRST-closed at ghost number 0. -/
theorem smCasimirSU3_brst_closed :
    smWeylBrstCharge * liftGhost0 smCasimirSU3 = liftGhost0 smCasimirSU3 * smWeylBrstCharge :=
  (brst_closed_ghost0_iff_gauge_invariant smCasimirSU3).mpr smCasimirSU3_comm_gen

theorem smCasimirSU2_brst_closed :
    smWeylBrstCharge * liftGhost0 smCasimirSU2 = liftGhost0 smCasimirSU2 * smWeylBrstCharge :=
  (brst_closed_ghost0_iff_gauge_invariant smCasimirSU2).mpr smCasimirSU2_comm_gen

theorem smCasimirU1_brst_closed :
    smWeylBrstCharge * liftGhost0 smCasimirU1 = liftGhost0 smCasimirU1 * smWeylBrstCharge :=
  (brst_closed_ghost0_iff_gauge_invariant smCasimirU1).mpr smCasimirU1_comm_gen

/-- Each gauge-invariant Casimir commutes with the complete coupled SM Hamiltonian `H_W`. -/
theorem smCasimirSU3_comm_fullHam (P : SmParams) (hP : IsPhysicalGaugeParams P)
    (Y : SmYukawaData) (u : smInnerCore)
    (hpres : ∀ w : smInnerCore, smMomContFullHam P (smWeylCouplings P Y) w ∈ smInnerCore) :
    (smCasimirSU3 ⟨smMomContFullHam P (smWeylCouplings P Y) u, hpres u⟩).1 =
      smMomContFullHam P (smWeylCouplings P Y) (smCasimirSU3 u) := by
  have h1 : ∀ a : Fin 12,
      (smCoupledGauss a ⟨smMomContFullHam P (smWeylCouplings P Y) u, hpres u⟩).1 =
        smMomContFullHam P (smWeylCouplings P Y) (smCoupledGauss a u) := fun a => by
    change Complex.I • (smCoupledGen a ⟨_, hpres u⟩).1 =
      smMomContFullHam P (smWeylCouplings P Y) (Complex.I • smCoupledGen a u)
    rw [map_smul, smCoupledGen_comm_fullHam P hP Y a u (hpres u)]
  unfold smCasimirSU3
  rw [LinearMap.sum_apply, LinearMap.sum_apply, Submodule.coe_sum, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [LinearMap.mul_apply, LinearMap.mul_apply]
  have hsq : ∀ w : smInnerCore,
      (smCoupledGauss ⟨a.val, by omega⟩ ⟨smMomContFullHam P (smWeylCouplings P Y) w, hpres w⟩).1 =
        smMomContFullHam P (smWeylCouplings P Y) (smCoupledGauss ⟨a.val, by omega⟩ w) := fun w => by
    change Complex.I • (smCoupledGen _ ⟨_, hpres w⟩).1 =
      smMomContFullHam P (smWeylCouplings P Y) (Complex.I • smCoupledGen _ w)
    rw [map_smul, smCoupledGen_comm_fullHam P hP Y _ w (hpres w)]
  rw [show smCoupledGauss ⟨a.val, by omega⟩ ⟨smMomContFullHam P (smWeylCouplings P Y) u, hpres u⟩ =
      ⟨smMomContFullHam P (smWeylCouplings P Y) (smCoupledGauss ⟨a.val, by omega⟩ u), hpres _⟩
      from Subtype.ext (hsq u), hsq]

theorem smCasimirSU2_comm_fullHam (P : SmParams) (hP : IsPhysicalGaugeParams P)
    (Y : SmYukawaData) (u : smInnerCore)
    (hpres : ∀ w : smInnerCore, smMomContFullHam P (smWeylCouplings P Y) w ∈ smInnerCore) :
    (smCasimirSU2 ⟨smMomContFullHam P (smWeylCouplings P Y) u, hpres u⟩).1 =
      smMomContFullHam P (smWeylCouplings P Y) (smCasimirSU2 u) := by
  have hsq : ∀ (g : Fin 12) (w : smInnerCore),
      (smCoupledGauss g ⟨smMomContFullHam P (smWeylCouplings P Y) w, hpres w⟩).1 =
        smMomContFullHam P (smWeylCouplings P Y) (smCoupledGauss g w) := fun g w => by
    change Complex.I • (smCoupledGen g ⟨_, hpres w⟩).1 =
      smMomContFullHam P (smWeylCouplings P Y) (Complex.I • smCoupledGen g w)
    rw [map_smul, smCoupledGen_comm_fullHam P hP Y g w (hpres w)]
  unfold smCasimirSU2
  rw [LinearMap.sum_apply, LinearMap.sum_apply, Submodule.coe_sum, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [LinearMap.mul_apply, LinearMap.mul_apply,
    show smCoupledGauss ⟨8 + m.val, by omega⟩ ⟨smMomContFullHam P (smWeylCouplings P Y) u, hpres u⟩ =
      ⟨smMomContFullHam P (smWeylCouplings P Y) (smCoupledGauss ⟨8 + m.val, by omega⟩ u), hpres _⟩
      from Subtype.ext (hsq _ u), hsq]

theorem smCasimirU1_comm_fullHam (P : SmParams) (hP : IsPhysicalGaugeParams P)
    (Y : SmYukawaData) (u : smInnerCore)
    (hpres : ∀ w : smInnerCore, smMomContFullHam P (smWeylCouplings P Y) w ∈ smInnerCore) :
    (smCasimirU1 ⟨smMomContFullHam P (smWeylCouplings P Y) u, hpres u⟩).1 =
      smMomContFullHam P (smWeylCouplings P Y) (smCasimirU1 u) := by
  have hsq : ∀ w : smInnerCore,
      (smCoupledGauss ⟨11, by omega⟩ ⟨smMomContFullHam P (smWeylCouplings P Y) w, hpres w⟩).1 =
        smMomContFullHam P (smWeylCouplings P Y) (smCoupledGauss ⟨11, by omega⟩ w) := fun w => by
    change Complex.I • (smCoupledGen _ ⟨_, hpres w⟩).1 =
      smMomContFullHam P (smWeylCouplings P Y) (Complex.I • smCoupledGen _ w)
    rw [map_smul, smCoupledGen_comm_fullHam P hP Y _ w (hpres w)]
  unfold smCasimirU1
  rw [LinearMap.mul_apply, LinearMap.mul_apply,
    show smCoupledGauss ⟨11, by omega⟩ ⟨smMomContFullHam P (smWeylCouplings P Y) u, hpres u⟩ =
      ⟨smMomContFullHam P (smWeylCouplings P Y) (smCoupledGauss ⟨11, by omega⟩ u), hpres _⟩
      from Subtype.ext (hsq u), hsq]

/-- Helper: action of `smCoupledGauss g` on a 1-fermion state `pgLp 1 ⊗ occ {m}` inside
`smInnerCore`. -/
private def smOneFermiState (m : SmMatterIndex) : smInnerCore :=
  ⟨WithLp.toLp 2 fun A => if A = {smMatterMode m} then pgLp 1 else 0,
   fun A => by
     change (if A = {smMatterMode m} then pgLp 1 else 0) ∈ polyGaussCore (d := 43)
     split_ifs
     · exact ⟨1, rfl⟩
     · exact Submodule.zero_mem _⟩

private theorem smBosGenOp_pgLp_one (g : Fin 12) :
    (smBosGenOp g ⟨pgLp 1, ⟨1, rfl⟩⟩ : L2d 43) = 0 := by
  rw [smBosGenOp_pgLp, show (1 : MvPolynomial (Fin 43) ℂ) = C 1 from rfl,
    smBosGenPoly_C, pgLp_zero]

private theorem smWeylFermiGen_occ_single (g : Fin 12) (m : SmMatterIndex) :
    smWeylFermiGen g (occ {smMatterMode m}) =
      (-Complex.I) • ∑ n : SmMatterIndex, smWeylGen1P g n m • occ {smMatterMode n} := by
  rw [smWeylFermiGen, LinearMap.smul_apply]; congr 1
  rw [matterBilin_apply]
  have hterm : ∀ i j : Fin 96,
      smWeylGen1P g (smMatterMode.symm i) (smMatterMode.symm j) •
        matterCreat (smMatterMode.symm i) (matterAnnih (smMatterMode.symm j) (occ {smMatterMode m})) =
      if j = smMatterMode m then
        smWeylGen1P g (smMatterMode.symm i) m • occ {smMatterMode (smMatterMode.symm i)}
      else 0 := fun i j => by
    by_cases hj : j = smMatterMode m
    · subst hj
      simp only [ite_true, Equiv.symm_apply_apply]
      have ha : matterAnnih m (occ {smMatterMode m}) = occ ∅ := by
        ext S; simp [matterAnnih, annih_apply, occ, EuclideanSpace.single_apply, Finset.ext_iff]
      have hc : matterCreat (smMatterMode.symm i) (occ ∅) = occ {i} := by
        ext S; simp [matterCreat, creat_apply, occ, EuclideanSpace.single_apply, Finset.ext_iff]
      rw [ha, hc]
    · simp only [hj, ite_false]
      have ha : matterAnnih (smMatterMode.symm j) (occ {smMatterMode m}) = 0 := by
        ext S; simp only [matterAnnih, Equiv.apply_symm_apply, annih_apply, occ,
          EuclideanSpace.single_apply, PiLp.zero_apply]
        split_ifs with h1 h2
        · rfl
        · exfalso; exact hj (Finset.mem_singleton.mp (h2 ▸ Finset.mem_insert_self j S))
        · exact mul_zero _
      rw [ha, map_zero, smul_zero]
  simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  exact Equiv.sum_comp smMatterMode.symm
    (fun n => smWeylGen1P g n m • occ {smMatterMode n})

private theorem smCoupledGauss_oneFermiState (g : Fin 12) (m : SmMatterIndex) :
    (smCoupledGauss g (smOneFermiState m)).1 =
      WithLp.toLp 2 fun A =>
        ∑ n : SmMatterIndex,
          if A = {smMatterMode n} then smWeylGen1P g n m • pgLp 1 else 0 := by
  ext A
  change Complex.I • ((smBosGenOp g ⟨if A = {smMatterMode m} then pgLp 1 else 0, _⟩ : L2d 43) +
      ∑ B, (smWeylFermiGen g (occ B)) A • (if B = {smMatterMode m} then pgLp 1 else 0)) = _
  have hb0 : (smBosGenOp g ⟨if A = {smMatterMode m} then pgLp 1 else 0, _⟩ : L2d 43) = 0 := by
    split_ifs
    · exact smBosGenOp_pgLp_one g
    · exact map_zero (smBosGenOp g)
  rw [hb0, zero_add, Finset.sum_eq_single {smMatterMode m}]
  · simp only [ite_true, smWeylFermiGen_occ_single, PiLp.smul_apply, WithLp.ofLp_sum,
      Finset.sum_apply, smul_eq_mul, smul_smul, Finset.sum_smul]
    have hII : Complex.I * -Complex.I = 1 := by rw [mul_neg, Complex.I_mul_I, neg_neg]
    rw [show Complex.I • ((∑ n, smWeylGen1P g n m • occ {smMatterMode n}) A) • pgLp 1 =
        (∑ n, (smWeylGen1P g n m * (occ {smMatterMode n}) A)) • pgLp 1 by
      rw [← mul_smul, Finset.mul_sum]; congr 1
      simp only [Finset.sum_apply, PiLp.smul_apply, smul_eq_mul, hII, one_mul]]
    rw [Finset.sum_smul]
    refine Finset.sum_congr rfl fun n _ => ?_
    simp [occ, EuclideanSpace.single_apply]
  · intro B _ hB; simp [hB]
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem smCasimirTerm_oneFermiState (S : Finset (Fin 12)) (m : SmMatterIndex) :
    ((∑ g ∈ S, smCoupledGauss g * smCoupledGauss g) (smOneFermiState m)).1 =
      WithLp.toLp 2 fun A =>
        ∑ n : SmMatterIndex,
          if A = {smMatterMode n} then
            (∑ g ∈ S, (smWeylGen1P g * smWeylGen1P g) n m) • pgLp 1
          else 0 := by
  have h1 : ∀ g : Fin 12, smCoupledGauss g (smOneFermiState m) =
      ∑ k : SmMatterIndex, smWeylGen1P g k m • smOneFermiState k := fun g => by
    ext A; rw [smCoupledGauss_oneFermiState]
    simp [smOneFermiState, apply_ite (fun z => _ • z)]
  ext A
  rw [LinearMap.sum_apply, Submodule.coe_sum, WithLp.ofLp_sum, Finset.sum_apply]
  simp_rw [LinearMap.mul_apply, h1, map_sum, map_smul, Submodule.coe_sum, Submodule.coe_smul,
    WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smCoupledGauss_oneFermiState,
    Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp only [WithLp.ofLp_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun n _ => ?_
  by_cases hA : A = {smMatterMode n}
  · simp only [hA, ite_true, Finset.sum_smul, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [Finset.sum_smul]
    exact Finset.sum_congr rfl fun k _ => by rw [mul_comm]
  · simp [hA]

/-- Explicit non-singlet charged left-handed lepton state `pgLp 1 ⊗ occ {L_{0,0}}`. -/
def smWeylChargedLepton : smInnerCore := smOneFermiState (0, .L 0, 0)

/-- Explicit non-singlet charged right-handed up-quark state `pgLp 1 ⊗ occ {uR_{0,0}}`. -/
def smWeylChargedQuark : smInnerCore := smOneFermiState (0, .uR 0, 0)

theorem smWeylChargedLepton_casimirSU3 : smCasimirSU3 smWeylChargedLepton = 0 := by
  apply Subtype.ext
  have heq : smCasimirSU3 = ∑ g ∈ Finset.univ.filter (fun g : Fin 12 => g.val < 8),
      smCoupledGauss g * smCoupledGauss g := by
    unfold smCasimirSU3
    let emb : Fin 8 → Fin 12 := fun a => ⟨a.val, by omega⟩
    rw [show Finset.univ.filter (fun g : Fin 12 => g.val < 8) = Finset.univ.image emb by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, emb]
      exact ⟨fun hx => ⟨⟨x.val, hx⟩, Fin.ext rfl⟩, fun ⟨a, ha⟩ => ha ▸ a.isLt⟩,
      Finset.sum_image (fun x _ y _ h => Fin.ext (congrArg Fin.val h))]
  rw [heq, smWeylChargedLepton, smCasimirTerm_oneFermiState]
  ext A
  change ∑ n : SmMatterIndex, if A = {smMatterMode n} then
      (∑ g ∈ Finset.univ.filter (fun g : Fin 12 => g.val < 8),
        (smWeylGen1P g * smWeylGen1P g) n (0, .L 0, 0)) • pgLp 1 else 0 = 0
  refine Finset.sum_eq_zero fun n _ => ?_
  split_ifs
  · rw [Finset.sum_eq_zero fun g hg => ?_, zero_smul]
    have hlt : g.val < 8 := (Finset.mem_filter.mp hg).2
    rw [Matrix.mul_apply]
    exact Finset.sum_eq_zero fun k _ => by simp [smWeylGen1P, hlt]
  · rfl

theorem smWeylChargedLepton_casimirSU2 :
    smCasimirSU2 smWeylChargedLepton = (3 / 4 : ℂ) • smWeylChargedLepton := by
  apply Subtype.ext
  let S : Finset (Fin 12) := Finset.univ.filter fun g => 8 ≤ g.val ∧ g.val < 11
  let emb : Fin 3 → Fin 12 := fun m => ⟨8 + m.val, by omega⟩
  have hS : S = Finset.univ.image emb := by
    ext x; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, emb]
    exact ⟨fun ⟨h1, h2⟩ => ⟨⟨x.val - 8, by omega⟩, Fin.ext (by dsimp only; omega)⟩,
      fun ⟨m, hm⟩ => by subst hm; omega⟩
  have heq : smCasimirSU2 = ∑ g ∈ S, smCoupledGauss g * smCoupledGauss g := by
    unfold smCasimirSU2
    rw [hS, Finset.sum_image (fun x _ y _ h => Fin.ext (by
      have := congrArg Fin.val h; dsimp [emb] at this; omega))]
  rw [heq, smWeylChargedLepton, smCasimirTerm_oneFermiState]
  have hsum_mat : ∀ s : Fin 2, ∑ m : Fin 3, (su2gen m * su2gen m) s 0 =
      if s = 0 then (3 / 4 : ℂ) else 0 := fun s => by
    fin_cases s <;>
      (simp [Fin.sum_univ_three, Fin.sum_univ_two, Matrix.mul_apply, su2gen, pauli]; norm_num)
  have hmat : ∀ n : SmMatterIndex,
      ∑ g ∈ S, (smWeylGen1P g * smWeylGen1P g) n (0, .L 0, 0) =
        if n = (0, .L 0, 0) then (3 / 4 : ℂ) else 0 := fun n => by
    rw [hS, Finset.sum_image (fun x _ y _ h => Fin.ext (by
      have := congrArg Fin.val h; dsimp [emb] at this; omega))]
    by_cases h0 : n.1 = 0 ∧ n.2.2 = 0
    · cases hns : n.2.1
      all_goals try (exact Finset.sum_eq_zero fun m _ => by
        rw [Matrix.mul_apply]; exact Finset.sum_eq_zero fun k _ => by
          simp [smWeylGen1P, emb, show ¬ 8 + m.val < 8 by omega,
            show 8 + m.val < 11 by omega, h0, hns])
      rename_i s
      have hterm : ∀ m : Fin 3,
          (smWeylGen1P (emb m) * smWeylGen1P (emb m)) n (0, .L 0, 0) =
            (su2gen m * su2gen m) s 0 := fun m => by
        rw [Matrix.mul_apply, Matrix.mul_apply]
        let e2 : Fin 2 → SmMatterIndex := fun s' => (0, .L s', 0)
        rw [← Finset.sum_subset (s₁ := Finset.univ.image e2) (Finset.subset_univ _)]
        · rw [Finset.sum_image (fun u _ v _ h => by
            have := congrArg (fun z : SmMatterIndex => z.2.1) h; cases this; rfl)]
          exact Finset.sum_congr rfl fun s' _ => by
            simp [smWeylGen1P, emb, e2, show ¬ 8 + m.val < 8 by omega,
              show 8 + m.val < 11 by omega, show 8 + m.val - 8 = m.val by omega, h0, hns]
        · intro k _ hk; simp only [smWeylGen1P, emb, show ¬ 8 + m.val < 8 by omega,
            show 8 + m.val < 11 by omega, dite_false, dite_true]
          by_cases hk0 : k.1 = 0 ∧ k.2.2 = 0
          · cases hks : k.2.1 <;> simp [hk0.1, hk0.2, hks]
            rename_i s'; exact absurd (Finset.mem_image.mpr ⟨s', Finset.mem_univ _,
              Prod.ext hk0.1 (Prod.ext hks.symm hk0.2)⟩) hk
          · simp [hk0]
      simp_rw [hterm, hsum_mat s]
      by_cases hs : s = 0
      · subst hs; rw [if_pos rfl, if_pos (Prod.ext h0.1 (Prod.ext hns h0.2))]
      · rw [if_neg hs, if_neg fun hn => hs (by
          have := congrArg (fun z : SmMatterIndex => z.2.1) hn; rw [hns] at this; cases this; rfl)]
    · rw [if_neg fun hn => h0 (by rw [hn]; exact ⟨rfl, rfl⟩)]
      exact Finset.sum_eq_zero fun m _ => by
        rw [Matrix.mul_apply]; exact Finset.sum_eq_zero fun k _ => by
          simp [smWeylGen1P, emb, show ¬ 8 + m.val < 8 by omega,
            show 8 + m.val < 11 by omega, h0]
  ext A
  change ∑ n : SmMatterIndex, if A = {smMatterMode n} then
      (∑ g ∈ S, (smWeylGen1P g * smWeylGen1P g) n (0, .L 0, 0)) • pgLp 1 else 0 =
    (3 / 4 : ℂ) • (if A = {smMatterMode (0, .L 0, 0)} then pgLp 1 else 0)
  simp_rw [hmat]
  rw [Finset.sum_eq_single (0, .L 0, 0)]
  · split_ifs <;> simp
  · intro n _ hn; simp [hn]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem smWeylChargedLepton_casimirU1 :
    smCasimirU1 smWeylChargedLepton = (1 / 4 : ℂ) • smWeylChargedLepton := by
  apply Subtype.ext
  have heq : smCasimirU1 = ∑ g ∈ ({⟨11, by omega⟩} : Finset (Fin 12)),
      smCoupledGauss g * smCoupledGauss g := by simp [smCasimirU1]
  rw [heq, smWeylChargedLepton, smCasimirTerm_oneFermiState]
  ext A
  change ∑ n : SmMatterIndex, if A = {smMatterMode n} then _ • pgLp 1 else 0 =
    (1 / 4 : ℂ) • (if A = {smMatterMode (0, .L 0, 0)} then pgLp 1 else 0)
  rw [Finset.sum_eq_single (0, .L 0, 0)]
  · have hcas : (smWeylGen1P ⟨11, by omega⟩ * smWeylGen1P ⟨11, by omega⟩) (0, .L 0, 0) (0, .L 0, 0) =
        (1 / 4 : ℂ) := by
      rw [Matrix.mul_apply, Finset.sum_eq_single (0, .L 0, 0)]
      · simp [smWeylGen1P, weylHypercharge]; norm_num
      · intro k _ hk
        by_cases h0 : k.1 = 0 ∧ k.2.2 = 0
        · have hsp : k.2.1 ≠ .L 0 := fun hs => hk (Prod.ext h0.1 (Prod.ext hs h0.2))
          simp [smWeylGen1P, h0, hsp]
        · simp [smWeylGen1P, h0]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp [hcas]; split_ifs <;> simp
  · intro n _ hn
    split_ifs
    · simp only [Finset.sum_singleton]
      rw [Matrix.mul_apply, Finset.sum_eq_zero fun k _ => ?_, zero_smul]
      by_cases hnk : n = k
      · subst hnk
        have hne : ¬ (n.1 = 0 ∧ n.2.2 = 0 ∧ n.2.1 = .L 0) :=
          fun ⟨h1, h2, h3⟩ => hn (Prod.ext h1 (Prod.ext h3 h2))
        simp [smWeylGen1P]; split_ifs <;> simp_all
      · have : ¬ (n.1 = k.1 ∧ n.2.2 = k.2.2 ∧ n.2.1 = k.2.1) :=
          fun ⟨h1, h2, h3⟩ => hnk (Prod.ext h1 (Prod.ext h3 h2))
        simp [smWeylGen1P]; split_ifs <;> simp_all
    · rfl
  · intro h; exact absurd (Finset.mem_univ _) h

theorem smWeylChargedLepton_not_mem_singlet :
    (smWeylChargedLepton : CoupledSpace (L2d 43) (Finset (Fin 96))) ∉ smWeylInnerSinglet := by
  intro hmem
  have h1 := sub_eq_zero.mp (LinearMap.mem_ker.mp
    ((Submodule.mem_iInf _).mp ((Submodule.mem_iInf _).mp hmem ⟨11, by omega⟩) (2 * Real.pi)))
  have hA := congrArg (fun v : CoupledSpace (L2d 43) (Finset (Fin 96)) =>
    v {smMatterMode (0, .L 0, 0)}) h1
  have hF : smWeylFermiCLM ⟨11, by omega⟩ (2 * Real.pi) (occ {smMatterMode (0, .L 0, 0)}) =
      Complex.exp ((-Complex.I * ((2 * Real.pi : ℝ) : ℂ)) * (-1 / 2 : ℂ)) •
        occ {smMatterMode (0, .L 0, 0)} := by
    let φ : ℝ → FermiFock 96 := fun s =>
      Complex.exp ((Complex.I * (s : ℂ)) * (-1 / 2 : ℂ)) •
        smWeylFermiCLM ⟨11, by omega⟩ s (occ {smMatterMode (0, .L 0, 0)})
    have hgen : smWeylFermiGenCLM ⟨11, by omega⟩ (occ {smMatterMode (0, .L 0, 0)}) =
        (-1 / 2 : ℂ) • occ {smMatterMode (0, .L 0, 0)} := by
      have h := smWeylFermiGen_occ_single ⟨11, by omega⟩ (0, .L 0, 0)
      have hsm : (-Complex.I) • smWeylFermiGenCLM ⟨11, by omega⟩ (occ {smMatterMode (0, .L 0, 0)}) =
          (-Complex.I) • ((-1 / 2 : ℂ) • occ {smMatterMode (0, .L 0, 0)}) := by
        simpa [smWeylFermiGen, smWeylFermiGenCLM] using h.trans (by
          congr 1; rw [Finset.sum_eq_single (0, .L 0, 0)]
          · simp [smWeylGen1P, weylHypercharge]; norm_num
          · intro n _ hn
            have : ¬ (n.1 = 0 ∧ n.2.2 = 0 ∧ n.2.1 = .L 0) :=
              fun ⟨h1, h2, h3⟩ => hn (Prod.ext h1 (Prod.ext h3 h2))
            simp [smWeylGen1P]; split_ifs <;> simp_all
          · intro h'; exact absurd (Finset.mem_univ _) h')
      have := congrArg (Complex.I • ·) hsm
      simpa [smul_smul, Complex.I_mul_I] using this
    have hder : ∀ s : ℝ, HasDerivAt φ 0 s := fun s => by
      have hc : HasDerivAt (fun u : ℝ => Complex.exp ((Complex.I * (u : ℂ)) * (-1 / 2 : ℂ)))
          ((Complex.I * (-1 / 2 : ℂ)) * Complex.exp ((Complex.I * (s : ℂ)) * (-1 / 2 : ℂ))) s := by
        have hl : HasDerivAt (fun u : ℝ => (Complex.I * (u : ℂ)) * (-1 / 2 : ℂ))
            (Complex.I * (-1 / 2 : ℂ)) s := by
          simpa [mul_comm, mul_left_comm, mul_assoc] using
            ((Complex.ofRealCLM.hasDerivAt (x := s)).const_mul (Complex.I * (-1 / 2 : ℂ)))
        simpa [mul_comm] using hl.cexp
      have hf : HasDerivAt (fun u : ℝ => smWeylFermiCLM ⟨11, by omega⟩ u
            (occ {smMatterMode (0, .L 0, 0)}))
          (((-Complex.I) * (-1 / 2 : ℂ)) • smWeylFermiCLM ⟨11, by omega⟩ s
            (occ {smMatterMode (0, .L 0, 0)})) s := by
        have h1' : HasDerivAt (fun u : ℝ => smWeylFermiCLM ⟨11, by omega⟩ u)
            (smWeylFermiCLM ⟨11, by omega⟩ s * ((-Complex.I) • smWeylFermiGenCLM ⟨11, by omega⟩)) s := by
          have := NormedSpace.hasDerivAt_exp_smul_const (𝕂 := ℝ)
            ((-Complex.I) • smWeylFermiGenCLM ⟨11, by omega⟩) s
          simpa only [smWeylFermiCLM, show ∀ u : ℝ, (u : ℝ) • ((-Complex.I) • smWeylFermiGenCLM ⟨11, by omega⟩) =
            (-Complex.I * (u : ℂ)) • smWeylFermiGenCLM ⟨11, by omega⟩ from
            fun u => by ext x; simp [Complex.real_smul, mul_comm]] using this
        have h2' := (ContinuousLinearMap.apply ℂ (FermiFock 96)
          (occ {smMatterMode (0, .L 0, 0)})).hasFDerivAt.comp_hasDerivAt s h1'
        simpa [ContinuousLinearMap.mul_apply, hgen, map_smul] using h2'
      simpa [φ, smul_smul, ← add_smul, mul_comm, mul_left_comm, mul_assoc] using hc.smul hf
    have hconst := is_const_of_deriv_eq_zero (fun s => (hder s).differentiableAt)
      (fun s => (hder s).deriv) (2 * Real.pi) 0
    have h0 : φ 0 = occ {smMatterMode (0, .L 0, 0)} := by simp [φ, smWeylFermiCLM_zero]
    rw [h0] at hconst
    calc smWeylFermiCLM ⟨11, by omega⟩ (2 * Real.pi) (occ {smMatterMode (0, .L 0, 0)})
        = Complex.exp ((-Complex.I * ((2 * Real.pi : ℝ) : ℂ)) * (-1 / 2 : ℂ)) • φ (2 * Real.pi) := by
          simp only [φ, smul_smul, ← Complex.exp_add]
          have : (-Complex.I * ((2 * Real.pi : ℝ) : ℂ)) * (-1 / 2 : ℂ) +
              (Complex.I * ((2 * Real.pi : ℝ) : ℂ)) * (-1 / 2 : ℂ) = 0 := by ring
          rw [this, Complex.exp_zero, one_smul]
      _ = _ := by rw [hconst]
  have hL : (smWeylGaugeU ⟨11, by omega⟩ (2 * Real.pi) smWeylChargedLepton.1)
      {smMatterMode (0, .L 0, 0)} = (-1 : ℂ) • pgLp 1 := by
    change ∑ B, (smWeylFermiCLM ⟨11, by omega⟩ (2 * Real.pi) (occ B)) {smMatterMode (0, .L 0, 0)} •
      smWeylBosU ⟨11, by omega⟩ (2 * Real.pi) (if B = {smMatterMode (0, .L 0, 0)} then pgLp 1 else 0) = _
    rw [Finset.sum_eq_single {smMatterMode (0, .L 0, 0)}]
    · rw [if_pos rfl, smWeylBosU_pgLp, rotPoly_one, hF]
      have hexp : Complex.exp ((-Complex.I * ((2 * Real.pi : ℝ) : ℂ)) * (-1 / 2 : ℂ)) = -1 := by
        have : (-Complex.I * ((2 * Real.pi : ℝ) : ℂ)) * (-1 / 2 : ℂ) = (Real.pi : ℂ) * Complex.I := by ring
        rw [this, Complex.exp_pi_mul_I]
      simp [hexp, occ, EuclideanSpace.single_apply]
    · intro B _ hB; simp [hB]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hL] at hA
  have hR : smWeylChargedLepton.1 {smMatterMode (0, .L 0, 0)} = pgLp 1 := by simp [smWeylChargedLepton, smOneFermiState]
  rw [hR] at hA
  have h2 : (2 : ℂ) • pgLp (1 : MvPolynomial (Fin 43) ℂ) = 0 := by
    calc (2 : ℂ) • pgLp (1 : MvPolynomial (Fin 43) ℂ) = pgLp 1 - (-1 : ℂ) • pgLp 1 := by
          rw [neg_one_smul, sub_neg_eq_add, two_smul]
      _ = 0 := by rw [hA, sub_self]
  have h0 : pgLp (1 : MvPolynomial (Fin 43) ℂ) = 0 :=
    (smul_eq_zero.mp h2).resolve_left (by norm_num)
  have hpos : (0 : ℝ) < ‖pgLp (1 : MvPolynomial (Fin 43) ℂ)‖ ^ 2 := by
    rw [show ‖pgLp (1 : MvPolynomial (Fin 43) ℂ)‖ ^ 2 = (gaussInt 1).re by
      have := inner_pgLp (1 : MvPolynomial (Fin 43) ℂ) 1
      simpa [inner_self_eq_norm_sq_to_K, starP_one] using congrArg Complex.re this]
    exact gaussInt_one_pos
  rw [h0] at hpos; simp at hpos

theorem smWeylChargedQuark_casimirSU3 :
    smCasimirSU3 smWeylChargedQuark = (4 / 3 : ℂ) • smWeylChargedQuark := by
  apply Subtype.ext
  let S : Finset (Fin 12) := Finset.univ.filter fun g => g.val < 8
  let emb : Fin 8 → Fin 12 := fun a => ⟨a.val, by omega⟩
  have hS : S = Finset.univ.image emb := by
    ext x; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, emb]
    exact ⟨fun hx => ⟨⟨x.val, hx⟩, Fin.ext rfl⟩, fun ⟨a, ha⟩ => ha ▸ a.isLt⟩
  have heq : smCasimirSU3 = ∑ g ∈ S, smCoupledGauss g * smCoupledGauss g := by
    unfold smCasimirSU3; rw [hS, Finset.sum_image (fun x _ y _ h => Fin.ext (congrArg Fin.val h))]
  rw [heq, smWeylChargedQuark, smCasimirTerm_oneFermiState]
  have hsum_mat : ∀ c : Fin 3, ∑ a : Fin 8, (su3gen a * su3gen a) c 0 =
      if c = 0 then (4 / 3 : ℂ) else 0 := fun c => by
    fin_cases c <;>
      (simp [Fin.sum_univ_eight, Fin.sum_univ_three, Matrix.mul_apply, su3gen, gellMann]; norm_num)
  have hmat : ∀ n : SmMatterIndex,
      ∑ g ∈ S, (smWeylGen1P g * smWeylGen1P g) n (0, .uR 0, 0) =
        if n = (0, .uR 0, 0) then (4 / 3 : ℂ) else 0 := fun n => by
    rw [hS, Finset.sum_image (fun x _ y _ h => Fin.ext (congrArg Fin.val h))]
    by_cases h0 : n.1 = 0 ∧ n.2.2 = 0
    · cases hns : n.2.1
      all_goals try (exact Finset.sum_eq_zero fun a _ => by
        rw [Matrix.mul_apply]; exact Finset.sum_eq_zero fun k _ => by
          simp [smWeylGen1P, emb, a.isLt, h0, hns])
      rename_i c
      have hterm : ∀ a : Fin 8,
          (smWeylGen1P (emb a) * smWeylGen1P (emb a)) n (0, .uR 0, 0) =
            (su3gen a * su3gen a) c 0 := fun a => by
        rw [Matrix.mul_apply, Matrix.mul_apply]
        let e3 : Fin 3 → SmMatterIndex := fun d => (0, .uR d, 0)
        rw [← Finset.sum_subset (s₁ := Finset.univ.image e3) (Finset.subset_univ _)]
        · rw [Finset.sum_image (fun u _ v _ h => by
            have := congrArg (fun z : SmMatterIndex => z.2.1) h; cases this; rfl)]
          exact Finset.sum_congr rfl fun d _ => by
            simp [smWeylGen1P, emb, e3, a.isLt, h0, hns]
        · intro k _ hk; simp only [smWeylGen1P, emb, a.isLt, dite_true]
          by_cases hk0 : k.1 = 0 ∧ k.2.2 = 0
          · cases hks : k.2.1 <;> simp [hk0.1, hk0.2, hks]
            rename_i d; exact absurd (Finset.mem_image.mpr ⟨d, Finset.mem_univ _,
              Prod.ext hk0.1 (Prod.ext hks.symm hk0.2)⟩) hk
          · simp [hk0]
      simp_rw [hterm, hsum_mat c]
      by_cases hc : c = 0
      · subst hc; rw [if_pos rfl, if_pos (Prod.ext h0.1 (Prod.ext hns h0.2))]
      · rw [if_neg hc, if_neg fun hn => hc (by
          have := congrArg (fun z : SmMatterIndex => z.2.1) hn; rw [hns] at this; cases this; rfl)]
    · rw [if_neg fun hn => h0 (by rw [hn]; exact ⟨rfl, rfl⟩)]
      exact Finset.sum_eq_zero fun a _ => by
        rw [Matrix.mul_apply]; exact Finset.sum_eq_zero fun k _ => by simp [smWeylGen1P, emb, a.isLt, h0]
  ext A
  change ∑ n : SmMatterIndex, if A = {smMatterMode n} then
      (∑ g ∈ S, (smWeylGen1P g * smWeylGen1P g) n (0, .uR 0, 0)) • pgLp 1 else 0 =
    (4 / 3 : ℂ) • (if A = {smMatterMode (0, .uR 0, 0)} then pgLp 1 else 0)
  simp_rw [hmat]
  rw [Finset.sum_eq_single (0, .uR 0, 0)]
  · split_ifs <;> simp
  · intro n _ hn; simp [hn]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem smWeylChargedQuark_casimirSU2 : smCasimirSU2 smWeylChargedQuark = 0 := by
  apply Subtype.ext
  let S : Finset (Fin 12) := Finset.univ.filter fun g => 8 ≤ g.val ∧ g.val < 11
  let emb : Fin 3 → Fin 12 := fun m => ⟨8 + m.val, by omega⟩
  have heq : smCasimirSU2 = ∑ g ∈ S, smCoupledGauss g * smCoupledGauss g := by
    unfold smCasimirSU2
    rw [show S = Finset.univ.image emb by
      ext x; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, emb]
      exact ⟨fun ⟨h1, h2⟩ => ⟨⟨x.val - 8, by omega⟩, Fin.ext (by omega)⟩,
        fun ⟨m, hm⟩ => by subst hm; omega⟩,
      Finset.sum_image (fun x _ y _ h => Fin.ext (by
        have := congrArg Fin.val h; dsimp [emb] at this; omega))]
  rw [heq, smWeylChargedQuark, smCasimirTerm_oneFermiState]
  ext A
  change ∑ n : SmMatterIndex, if A = {smMatterMode n} then _ • pgLp 1 else 0 = 0
  refine Finset.sum_eq_zero fun n _ => ?_
  split_ifs
  · rw [Finset.sum_eq_zero fun g hg => ?_, zero_smul]
    have h1 : ¬ g.val < 8 := by have := (Finset.mem_filter.mp hg).2; omega
    have h2 : g.val < 11 := (Finset.mem_filter.mp hg).2.2
    rw [Matrix.mul_apply]; exact Finset.sum_eq_zero fun k _ => by simp [smWeylGen1P, h1, h2]
  · rfl

theorem smWeylChargedQuark_casimirU1 :
    smCasimirU1 smWeylChargedQuark = (4 / 9 : ℂ) • smWeylChargedQuark := by
  apply Subtype.ext
  have heq : smCasimirU1 = ∑ g ∈ ({⟨11, by omega⟩} : Finset (Fin 12)),
      smCoupledGauss g * smCoupledGauss g := by simp [smCasimirU1]
  rw [heq, smWeylChargedQuark, smCasimirTerm_oneFermiState]
  ext A
  change ∑ n : SmMatterIndex, if A = {smMatterMode n} then _ • pgLp 1 else 0 =
    (4 / 9 : ℂ) • (if A = {smMatterMode (0, .uR 0, 0)} then pgLp 1 else 0)
  rw [Finset.sum_eq_single (0, .uR 0, 0)]
  · have hcas : (smWeylGen1P ⟨11, by omega⟩ * smWeylGen1P ⟨11, by omega⟩)
        (0, .uR 0, 0) (0, .uR 0, 0) = (4 / 9 : ℂ) := by
      rw [Matrix.mul_apply, Finset.sum_eq_single (0, .uR 0, 0)]
      · simp [smWeylGen1P, weylHypercharge]; norm_num
      · intro k _ hk
        by_cases h0 : k.1 = 0 ∧ k.2.2 = 0
        · have hsp : k.2.1 ≠ .uR 0 := fun hs => hk (Prod.ext h0.1 (Prod.ext hs h0.2))
          simp [smWeylGen1P, h0, hsp]
        · simp [smWeylGen1P, h0]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp [hcas]; split_ifs <;> simp
  · intro n _ hn
    split_ifs
    · simp only [Finset.sum_singleton]
      rw [Matrix.mul_apply, Finset.sum_eq_zero fun k _ => ?_, zero_smul]
      by_cases hnk : n = k
      · subst hnk
        have : ¬ (n.1 = 0 ∧ n.2.2 = 0 ∧ n.2.1 = .uR 0) :=
          fun ⟨h1, h2, h3⟩ => hn (Prod.ext h1 (Prod.ext h3 h2))
        simp [smWeylGen1P]; split_ifs <;> simp_all
      · have : ¬ (n.1 = k.1 ∧ n.2.2 = k.2.2 ∧ n.2.1 = k.2.1) :=
          fun ⟨h1, h2, h3⟩ => hnk (Prod.ext h1 (Prod.ext h3 h2))
        simp [smWeylGen1P]; split_ifs <;> simp_all
    · rfl
  · intro h; exact absurd (Finset.mem_univ _) h

theorem smWeylChargedQuark_not_mem_singlet :
    (smWeylChargedQuark : CoupledSpace (L2d 43) (Finset (Fin 96))) ∉ smWeylInnerSinglet := by
  intro hmem
  have h1 := sub_eq_zero.mp (LinearMap.mem_ker.mp
    ((Submodule.mem_iInf _).mp ((Submodule.mem_iInf _).mp hmem ⟨11, by omega⟩) (3 * Real.pi / 2)))
  have hA := congrArg (fun v : CoupledSpace (L2d 43) (Finset (Fin 96)) =>
    v {smMatterMode (0, .uR 0, 0)}) h1
  have hF : smWeylFermiCLM ⟨11, by omega⟩ (3 * Real.pi / 2) (occ {smMatterMode (0, .uR 0, 0)}) =
      Complex.exp ((-Complex.I * ((3 * Real.pi / 2 : ℝ) : ℂ)) * (2 / 3 : ℂ)) •
        occ {smMatterMode (0, .uR 0, 0)} := by
    let φ : ℝ → FermiFock 96 := fun s =>
      Complex.exp ((Complex.I * (s : ℂ)) * (2 / 3 : ℂ)) •
        smWeylFermiCLM ⟨11, by omega⟩ s (occ {smMatterMode (0, .uR 0, 0)})
    have hgen : smWeylFermiGenCLM ⟨11, by omega⟩ (occ {smMatterMode (0, .uR 0, 0)}) =
        (2 / 3 : ℂ) • occ {smMatterMode (0, .uR 0, 0)} := by
      have h := smWeylFermiGen_occ_single ⟨11, by omega⟩ (0, .uR 0, 0)
      have hsm : (-Complex.I) • smWeylFermiGenCLM ⟨11, by omega⟩ (occ {smMatterMode (0, .uR 0, 0)}) =
          (-Complex.I) • ((2 / 3 : ℂ) • occ {smMatterMode (0, .uR 0, 0)}) := by
        simpa [smWeylFermiGen, smWeylFermiGenCLM] using h.trans (by
          congr 1; rw [Finset.sum_eq_single (0, .uR 0, 0)]
          · simp [smWeylGen1P, weylHypercharge]; norm_num
          · intro n _ hn
            have : ¬ (n.1 = 0 ∧ n.2.2 = 0 ∧ n.2.1 = .uR 0) :=
              fun ⟨h1, h2, h3⟩ => hn (Prod.ext h1 (Prod.ext h3 h2))
            simp [smWeylGen1P]; split_ifs <;> simp_all
          · intro h'; exact absurd (Finset.mem_univ _) h')
      have := congrArg (Complex.I • ·) hsm
      simpa [smul_smul, Complex.I_mul_I] using this
    have hder : ∀ s : ℝ, HasDerivAt φ 0 s := fun s => by
      have hc : HasDerivAt (fun u : ℝ => Complex.exp ((Complex.I * (u : ℂ)) * (2 / 3 : ℂ)))
          ((Complex.I * (2 / 3 : ℂ)) * Complex.exp ((Complex.I * (s : ℂ)) * (2 / 3 : ℂ))) s := by
        have hl : HasDerivAt (fun u : ℝ => (Complex.I * (u : ℂ)) * (2 / 3 : ℂ))
            (Complex.I * (2 / 3 : ℂ)) s := by
          simpa [mul_comm, mul_left_comm, mul_assoc] using
            ((Complex.ofRealCLM.hasDerivAt (x := s)).const_mul (Complex.I * (2 / 3 : ℂ)))
        simpa [mul_comm] using hl.cexp
      have hf : HasDerivAt (fun u : ℝ => smWeylFermiCLM ⟨11, by omega⟩ u
            (occ {smMatterMode (0, .uR 0, 0)}))
          (((-Complex.I) * (2 / 3 : ℂ)) • smWeylFermiCLM ⟨11, by omega⟩ s
            (occ {smMatterMode (0, .uR 0, 0)})) s := by
        have h1' : HasDerivAt (fun u : ℝ => smWeylFermiCLM ⟨11, by omega⟩ u)
            (smWeylFermiCLM ⟨11, by omega⟩ s * ((-Complex.I) • smWeylFermiGenCLM ⟨11, by omega⟩)) s := by
          have := NormedSpace.hasDerivAt_exp_smul_const (𝕂 := ℝ)
            ((-Complex.I) • smWeylFermiGenCLM ⟨11, by omega⟩) s
          simpa only [smWeylFermiCLM, show ∀ u : ℝ, (u : ℝ) • ((-Complex.I) • smWeylFermiGenCLM ⟨11, by omega⟩) =
            (-Complex.I * (u : ℂ)) • smWeylFermiGenCLM ⟨11, by omega⟩ from
            fun u => by ext x; simp [Complex.real_smul, mul_comm]] using this
        have h2' := (ContinuousLinearMap.apply ℂ (FermiFock 96)
          (occ {smMatterMode (0, .uR 0, 0)})).hasFDerivAt.comp_hasDerivAt s h1'
        simpa [ContinuousLinearMap.mul_apply, hgen, map_smul] using h2'
      simpa [φ, smul_smul, ← add_smul, mul_comm, mul_left_comm, mul_assoc] using hc.smul hf
    have hconst := is_const_of_deriv_eq_zero (fun s => (hder s).differentiableAt)
      (fun s => (hder s).deriv) (3 * Real.pi / 2) 0
    have h0 : φ 0 = occ {smMatterMode (0, .uR 0, 0)} := by simp [φ, smWeylFermiCLM_zero]
    rw [h0] at hconst
    calc smWeylFermiCLM ⟨11, by omega⟩ (3 * Real.pi / 2) (occ {smMatterMode (0, .uR 0, 0)})
        = Complex.exp ((-Complex.I * ((3 * Real.pi / 2 : ℝ) : ℂ)) * (2 / 3 : ℂ)) •
            φ (3 * Real.pi / 2) := by
          simp only [φ, smul_smul, ← Complex.exp_add]
          have : (-Complex.I * ((3 * Real.pi / 2 : ℝ) : ℂ)) * (2 / 3 : ℂ) +
              (Complex.I * ((3 * Real.pi / 2 : ℝ) : ℂ)) * (2 / 3 : ℂ) = 0 := by ring
          rw [this, Complex.exp_zero, one_smul]
      _ = _ := by rw [hconst]
  have hL : (smWeylGaugeU ⟨11, by omega⟩ (3 * Real.pi / 2) smWeylChargedQuark.1)
      {smMatterMode (0, .uR 0, 0)} = (-1 : ℂ) • pgLp 1 := by
    change ∑ B, (smWeylFermiCLM ⟨11, by omega⟩ (3 * Real.pi / 2) (occ B)) {smMatterMode (0, .uR 0, 0)} •
      smWeylBosU ⟨11, by omega⟩ (3 * Real.pi / 2) (if B = {smMatterMode (0, .uR 0, 0)} then pgLp 1 else 0) = _
    rw [Finset.sum_eq_single {smMatterMode (0, .uR 0, 0)}]
    · rw [if_pos rfl, smWeylBosU_pgLp, rotPoly_one, hF]
      have hexp : Complex.exp ((-Complex.I * ((3 * Real.pi / 2 : ℝ) : ℂ)) * (2 / 3 : ℂ)) = -1 := by
        have : (-Complex.I * ((3 * Real.pi / 2 : ℝ) : ℂ)) * (2 / 3 : ℂ) =
            -((Real.pi : ℂ) * Complex.I) := by ring
        rw [this, Complex.exp_neg, Complex.exp_pi_mul_I]; norm_num
      simp [hexp, occ, EuclideanSpace.single_apply]
    · intro B _ hB; simp [hB]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hL] at hA
  have hR : smWeylChargedQuark.1 {smMatterMode (0, .uR 0, 0)} = pgLp 1 := by
    simp [smWeylChargedQuark, smOneFermiState]
  rw [hR] at hA
  have h2 : (2 : ℂ) • pgLp (1 : MvPolynomial (Fin 43) ℂ) = 0 := by
    calc (2 : ℂ) • pgLp (1 : MvPolynomial (Fin 43) ℂ) = pgLp 1 - (-1 : ℂ) • pgLp 1 := by
          rw [neg_one_smul, sub_neg_eq_add, two_smul]
      _ = 0 := by rw [hA, sub_self]
  have h0 : pgLp (1 : MvPolynomial (Fin 43) ℂ) = 0 :=
    (smul_eq_zero.mp h2).resolve_left (by norm_num)
  have hpos : (0 : ℝ) < ‖pgLp (1 : MvPolynomial (Fin 43) ℂ)‖ ^ 2 := by
    rw [show ‖pgLp (1 : MvPolynomial (Fin 43) ℂ)‖ ^ 2 = (gaussInt 1).re by
      have := inner_pgLp (1 : MvPolynomial (Fin 43) ℂ) 1
      simpa [inner_self_eq_norm_sq_to_K, starP_one] using congrArg Complex.re this]
    exact gaussInt_one_pos
  rw [h0] at hpos; simp at hpos

/-- Contrast: both `smWeylInnerVac` and `smWeylInnerNuR` have zero total Casimir. -/
theorem smWeylInnerVac_casimirTotal_zero :
    smCasimirTotal ⟨smWeylInnerVac, fun A => by
      change (if A = ∅ then pgLp 1 else 0) ∈ polyGaussCore (d := 43)
      split_ifs
      · exact ⟨1, rfl⟩
      · exact Submodule.zero_mem _⟩ = 0 := by
  refine (smCasimirTotal_eq_zero_iff _).mpr fun g => ?_
  apply Subtype.ext; apply PiLp.ext; intro A
  change (smBosGenOp g ⟨if A = ∅ then pgLp 1 else 0, _⟩ : L2d 43) +
      ∑ B, (smWeylFermiGen g (occ B)) A • (if B = ∅ then pgLp 1 else 0) = 0
  have hb0 : (smBosGenOp g ⟨if A = ∅ then pgLp 1 else 0, _⟩ : L2d 43) = 0 := by
    split_ifs
    · exact smBosGenOp_pgLp_one g
    · exact map_zero (smBosGenOp g)
  rw [hb0, zero_add, Finset.sum_eq_single ∅]
  · simp only [ite_true, smWeylFermiGen, LinearMap.smul_apply, matterBilin_apply]
    have hz : ∑ i : Fin 96, ∑ j : Fin 96,
        smWeylGen1P g (smMatterMode.symm i) (smMatterMode.symm j) •
          matterCreat (smMatterMode.symm i) (matterAnnih (smMatterMode.symm j) (occ ∅)) = 0 :=
      Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => by simp [matterAnnih, annih, occ]
    simp [hz]
  · intro B _ hB; simp [hB]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem smWeylInnerNuR_casimirTotal_zero :
    smCasimirTotal ⟨smWeylInnerNuR, fun A => by
      change (if A = {smNuRMode} then pgLp 1 else 0) ∈ polyGaussCore (d := 43)
      split_ifs
      · exact ⟨1, rfl⟩
      · exact Submodule.zero_mem _⟩ = 0 := by
  refine (smCasimirTotal_eq_zero_iff _).mpr fun g => ?_
  apply Subtype.ext; apply PiLp.ext; intro A
  change (smBosGenOp g ⟨if A = {smNuRMode} then pgLp 1 else 0, _⟩ : L2d 43) +
      ∑ B, (smWeylFermiGen g (occ B)) A • (if B = {smNuRMode} then pgLp 1 else 0) = 0
  have hb0 : (smBosGenOp g ⟨if A = {smNuRMode} then pgLp 1 else 0, _⟩ : L2d 43) = 0 := by
    split_ifs
    · exact smBosGenOp_pgLp_one g
    · exact map_zero (smBosGenOp g)
  rw [hb0, zero_add, Finset.sum_eq_single {smNuRMode}]
  · simp only [ite_true, show smNuRMode = smMatterMode (0, .nuR, 0) from rfl,
      smWeylFermiGen_occ_single]
    have hz : ∑ n : SmMatterIndex, smWeylGen1P g n (0, .nuR, 0) • occ {smMatterMode n} = 0 :=
      Finset.sum_eq_zero fun n _ => by
        have hcol : smWeylGen1P g n (0, .nuR, 0) = 0 := by
          unfold smWeylGen1P; split_ifs <;> simp [weylHypercharge]
          all_goals cases n.2.1 <;> simp
        simp [hcol]
    simp [hz]
  · intro B _ hB; simp [hB]
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem exp_two_state_rot {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] (A : E →L[ℂ] E) (u0 u1 : E)
    (hg0 : (-Complex.I) • A u0 = (-Complex.I / 2 : ℂ) • u1)
    (hg1 : (-Complex.I) • A u1 = (-Complex.I / 2 : ℂ) • u0) (t : ℝ) :
    NormedSpace.exp ((-Complex.I * (t : ℂ)) • A) u0 =
      (Real.cos (t / 2) : ℂ) • u0 - (Complex.I * (Real.sin (t / 2) : ℂ)) • u1 := by
  let ψ : ℝ → E := fun s =>
    (Real.cos (s / 2) : ℂ) • u0 - (Complex.I * (Real.sin (s / 2) : ℂ)) • u1
  let B : E →L[ℂ] E := Complex.I • A
  have hB0 : B u0 = (Complex.I / 2 : ℂ) • u1 := by
    have := congrArg ((-1 : ℂ) • ·) hg0
    simpa [B, smul_smul, neg_div] using this
  have hB1 : B u1 = (Complex.I / 2 : ℂ) • u0 := by
    have := congrArg ((-1 : ℂ) • ·) hg1
    simpa [B, smul_smul, neg_div] using this
  have hdiff : ∀ s : ℝ, HasDerivAt (fun r : ℝ => NormedSpace.exp (r • B) (ψ r)) 0 s := fun s => by
    have hc : HasDerivAt (fun r : ℝ => (Real.cos (r / 2) : ℂ))
        (-(Real.sin (s / 2) : ℂ) / 2) s := by
      simpa [neg_div] using
        ((Real.hasDerivAt_cos (s / 2)).comp s ((hasDerivAt_id s).div_const 2)).ofReal_comp
    have hs : HasDerivAt (fun r : ℝ => (Real.sin (r / 2) : ℂ))
        ((Real.cos (s / 2) : ℂ) / 2) s := by
      simpa using
        ((Real.hasDerivAt_sin (s / 2)).comp s ((hasDerivAt_id s).div_const 2)).ofReal_comp
    have hψ : HasDerivAt ψ ((-(Real.sin (s / 2) : ℂ) / 2) • u0 -
        (Complex.I * ((Real.cos (s / 2) : ℂ) / 2)) • u1) s :=
      (hc.smul_const u0).sub ((hs.const_mul Complex.I).smul_const u1)
    have hBψ : B (ψ s) = ((Real.sin (s / 2) : ℂ) / 2) • u0 +
        (Complex.I * ((Real.cos (s / 2) : ℂ) / 2)) • u1 := by
      simp only [ψ, map_sub, map_smul, hB0, hB1, smul_smul]
      have hII : Complex.I * (Complex.I / 2) = (-1 / 2 : ℂ) := by
        rw [show Complex.I * (Complex.I / 2) = (Complex.I * Complex.I) / 2 by ring,
          Complex.I_mul_I]
      have hcoef : Complex.I * (Real.sin (s / 2) : ℂ) * (Complex.I / 2) =
          -(Real.sin (s / 2) : ℂ) / 2 := by
        linear_combination (Real.sin (s / 2) : ℂ) * hII
      rw [hcoef]
      simp only [mul_div_assoc, neg_div, neg_smul, sub_neg_eq_add]
      rw [show (Real.cos (s / 2) : ℂ) * (Complex.I / 2) =
        Complex.I * ((Real.cos (s / 2) : ℂ) / 2) by ring]
      abel
    have he := hasDerivAt_exp_smul_const' B s
    have hcomm : B * NormedSpace.exp (s • B) = NormedSpace.exp (s • B) * B :=
      ((Commute.refl B).smul_right s).exp_right
    have heR : HasDerivAt (fun r : ℝ => (NormedSpace.exp (r • B)).restrictScalars ℝ)
        ((B * NormedSpace.exp (s • B)).restrictScalars ℝ) s :=
      (ContinuousLinearMap.restrictScalarsL ℂ E E ℝ ℝ).hasFDerivAt.comp_hasDerivAt s he
    have hcomp := heR.clm_apply hψ
    have hzero : (B * NormedSpace.exp (s • B)) (ψ s) +
        NormedSpace.exp (s • B) ((-(Real.sin (s / 2) : ℂ) / 2) • u0 -
          (Complex.I * ((Real.cos (s / 2) : ℂ) / 2)) • u1) = 0 := by
      rw [hcomm, ContinuousLinearMap.mul_apply, ← map_add, hBψ]
      have : ((Real.sin (s / 2) : ℂ) / 2) • u0 + (Complex.I * ((Real.cos (s / 2) : ℂ) / 2)) • u1 +
          ((-(Real.sin (s / 2) : ℂ) / 2) • u0 - (Complex.I * ((Real.cos (s / 2) : ℂ) / 2)) • u1) = 0 := by
        simp only [neg_div, neg_smul]; abel
      rw [this, map_zero]
    have hcomp' : HasDerivAt (fun r : ℝ => (NormedSpace.exp (r • B)) (ψ r))
        ((B * NormedSpace.exp (s • B)) (ψ s) +
          NormedSpace.exp (s • B) ((-(Real.sin (s / 2) : ℂ) / 2) • u0 -
            (Complex.I * ((Real.cos (s / 2) : ℂ) / 2)) • u1)) s := hcomp
    rwa [hzero] at hcomp'
  have hconst := is_const_of_deriv_eq_zero (fun s => (hdiff s).differentiableAt)
    (fun s => (hdiff s).deriv) t 0
  have h0 : NormedSpace.exp ((0 : ℝ) • B) (ψ 0) = u0 := by simp [ψ]
  rw [h0] at hconst
  have hinv : NormedSpace.exp ((-Complex.I * (t : ℂ)) • A) * NormedSpace.exp (t • B) = 1 := by
    have heq : (-Complex.I * (t : ℂ)) • A = (-t) • B := by
      ext x
      change (-Complex.I * (t : ℂ)) • A x = (-t : ℝ) • (Complex.I • A x)
      rw [← Complex.coe_smul, smul_smul]; congr 1; push_cast; ring
    have hcomm : Commute ((-t) • B) (t • B) := ((Commute.refl B).smul_left _).smul_right _
    rw [heq]
    have hadd : NormedSpace.exp ((-t) • B) * NormedSpace.exp (t • B) =
        NormedSpace.exp ((-t) • B + t • B) := (NormedSpace.exp_add_of_commute hcomm).symm
    rw [hadd, ← add_smul, neg_add_cancel, zero_smul, NormedSpace.exp_zero]
  have := congrArg (NormedSpace.exp ((-Complex.I * (t : ℂ)) • A)) hconst
  change _ = _
  rw [show NormedSpace.exp ((-Complex.I * (t : ℂ)) • A) (NormedSpace.exp (t • B) (ψ t)) =
      (NormedSpace.exp ((-Complex.I * (t : ℂ)) • A) * NormedSpace.exp (t • B)) (ψ t) from rfl,
    hinv, ContinuousLinearMap.one_apply] at this
  exact this.symm

/-- The pure rank-1 projector of a non-singlet charged lepton is NOT gauge invariant. -/
theorem smWeylChargedLepton_pure_projector_not_gauge_invariant :
    ¬ ∀ (g : Fin 12) (t : ℝ),
      (smWeylGaugeU g t).toLinearIsometry.toContinuousLinearMap.comp
          (rankOneProj (smWeylChargedLepton.1)) =
        (rankOneProj (smWeylChargedLepton.1)).comp
          (smWeylGaugeU g t).toLinearIsometry.toContinuousLinearMap := by
  intro hall
  have h1 := congrArg (fun L => L smWeylChargedLepton.1) (hall ⟨8, by omega⟩ Real.pi)
  have hne : smWeylChargedLepton.1 ≠ 0 := by
    intro hz
    have h0 := congrArg (fun v : CoupledSpace (L2d 43) (Finset (Fin 96)) =>
      v {smMatterMode (0, .L 0, 0)}) hz
    have hpos : (0 : ℝ) < ‖pgLp (1 : MvPolynomial (Fin 43) ℂ)‖ ^ 2 := by
      rw [show ‖pgLp (1 : MvPolynomial (Fin 43) ℂ)‖ ^ 2 = (gaussInt 1).re by
        have := inner_pgLp (1 : MvPolynomial (Fin 43) ℂ) 1
        simpa [inner_self_eq_norm_sq_to_K, starP_one] using congrArg Complex.re this]
      exact gaussInt_one_pos
    simp only [smWeylChargedLepton, smOneFermiState, WithLp.ofLp_toLp, ite_true,
      PiLp.zero_apply] at h0
    rw [h0] at hpos; simp at hpos
  -- Using `g = 8` (`SU(2)_L` generator `τ_1/2`): `e^{-iπ τ_1/2} |L_0⟩ = -i |L_1⟩` is orthogonal to `|L_0⟩`!
  have hrot_inner : ⟪smWeylChargedLepton.1,
      smWeylGaugeU ⟨8, by omega⟩ Real.pi smWeylChargedLepton.1⟫_ℂ = 0 := by
    have hF : (smWeylFermiCLM ⟨8, by omega⟩ Real.pi (occ {smMatterMode (0, .L 0, 0)}))
        {smMatterMode (0, .L 0, 0)} = 0 := by
      let u0 := occ ({smMatterMode (0, .L 0, 0)} : Finset (Fin 96))
      let u1 := occ ({smMatterMode (0, .L 1, 0)} : Finset (Fin 96))
      have hg0 : (-Complex.I) • smWeylFermiGenCLM ⟨8, by omega⟩ u0 = (-Complex.I / 2 : ℂ) • u1 := by
        simpa [smWeylFermiGen, smWeylFermiGenCLM] using
          (smWeylFermiGen_occ_single ⟨8, by omega⟩ (0, .L 0, 0)).trans (by
            congr 1; rw [Finset.sum_eq_single (0, .L 1, 0)]
            · simp [smWeylGen1P, su2gen, pauli]; norm_num
            · intro n _ hn
              by_cases h0 : n.1 = 0 ∧ n.2.2 = 0
              · cases hns : n.2.1 <;> try (simp [smWeylGen1P, h0, hns]; done)
                rename_i s; fin_cases s
                · simp [smWeylGen1P, h0, hns, su2gen, pauli]
                · exact absurd (Prod.ext h0.1 (Prod.ext (by rw [hns]) h0.2)) hn
              · simp [smWeylGen1P, h0]
            · intro h'; exact absurd (Finset.mem_univ _) h')
      have hg1 : (-Complex.I) • smWeylFermiGenCLM ⟨8, by omega⟩ u1 = (-Complex.I / 2 : ℂ) • u0 := by
        simpa [smWeylFermiGen, smWeylFermiGenCLM] using
          (smWeylFermiGen_occ_single ⟨8, by omega⟩ (0, .L 1, 0)).trans (by
            congr 1; rw [Finset.sum_eq_single (0, .L 0, 0)]
            · simp [smWeylGen1P, su2gen, pauli]; norm_num
            · intro n _ hn
              by_cases h0 : n.1 = 0 ∧ n.2.2 = 0
              · cases hns : n.2.1 <;> try (simp [smWeylGen1P, h0, hns]; done)
                rename_i s; fin_cases s
                · exact absurd (Prod.ext h0.1 (Prod.ext (by rw [hns]) h0.2)) hn
                · simp [smWeylGen1P, h0, hns, su2gen, pauli]
              · simp [smWeylGen1P, h0]
            · intro h'; exact absurd (Finset.mem_univ _) h')
      have hval := exp_two_state_rot (smWeylFermiGenCLM ⟨8, by omega⟩) u0 u1 hg0 hg1 Real.pi
      change (NormedSpace.exp ((-Complex.I * (Real.pi : ℂ)) • smWeylFermiGenCLM ⟨8, by omega⟩) u0).ofLp _ = 0
      rw [hval]
      simp [u0, u1, occ, EuclideanSpace.single_apply, Finset.ext_iff, Real.cos_pi_div_two]
    rw [PiLp.inner_apply, Finset.sum_eq_single {smMatterMode (0, .L 0, 0)}]
    · change ⟪pgLp 1, ∑ B, (smWeylFermiCLM ⟨8, by omega⟩ Real.pi (occ B)) {smMatterMode (0, .L 0, 0)} •
        smWeylBosU ⟨8, by omega⟩ Real.pi (if B = {smMatterMode (0, .L 0, 0)} then pgLp 1 else 0)⟫_ℂ = 0
      rw [Finset.sum_eq_single {smMatterMode (0, .L 0, 0)}]
      · simp [hF]
      · intro B _ hB; simp [hB]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro A _ hA; simp [smWeylChargedLepton, smOneFermiState, hA]
    · intro h; exact absurd (Finset.mem_univ _) h
  change smWeylGaugeU ⟨8, by omega⟩ Real.pi (rankOneProj smWeylChargedLepton.1 smWeylChargedLepton.1) =
    rankOneProj smWeylChargedLepton.1 (smWeylGaugeU ⟨8, by omega⟩ Real.pi smWeylChargedLepton.1) at h1
  simp only [rankOneProj_apply, hrot_inner, zero_smul] at h1
  have hnorm : ⟪smWeylChargedLepton.1, smWeylChargedLepton.1⟫_ℂ ≠ 0 := by
    rw [inner_self_eq_norm_sq_to_K]; exact_mod_cast (pow_pos (norm_pos_iff.mpr hne) 2).ne'
  have hz : smWeylGaugeU ⟨8, by omega⟩ Real.pi smWeylChargedLepton.1 = 0 :=
    (smul_eq_zero.mp (by rw [← map_smul]; exact h1)).resolve_left hnorm
  have hnorm0 : ‖smWeylChargedLepton.1‖ = 0 := by
    rw [← (smWeylGaugeU ⟨8, by omega⟩ Real.pi).norm_map, hz, norm_zero]
  exact hne (norm_eq_zero.mp hnorm0)

/-! ## Part 5 — `A_μ`-Diagonal Density Matrix & Gauge-Orbit `DensityMix` for All States -/

/-- **Weyl-gauge `A_i`-diagonal density matrix** (`book.tex` 1594–1618, 2329–2387, 6755–6765):
the exact gauge-field analogue of the `x`-diagonal density matrix for the momentum constraint.
Represents a positive normalized probability distribution `ρ_A(k, Q)` diagonal in the
unconstrained commutative field algebra `L^∞(ℝ³_k × ℝ⁴⁰_Q)`. -/
structure SmFieldDiagDensity where
  density : Vd 43 → ℝ
  nonneg : ∀ x : Vd 43, 0 ≤ density x
  integrable : Integrable density volume
  integral_eq_one : ∫ x : Vd 43, density x = 1

/-- Expectation functional `E_{ρ_A}(f) = ∫ ρ_A(x) f(x) dx` of an `A_i`-diagonal density. -/
def SmFieldDiagDensity.exp (ρ : SmFieldDiagDensity) (f : Vd 43 → ℂ) : ℂ :=
  ∫ x : Vd 43, ((ρ.density x : ℝ) : ℂ) * f x

/-- Collapse of any normalized `L²(ℝ⁴³)` wavefunction onto its `A_i`-diagonal density
`ρ_A(x) = ‖ψ(x)‖²`. -/
def smFieldDiagDensityOfState (ψ : L2d 43) (hψ : ‖ψ‖ = 1) : SmFieldDiagDensity where
  density x := ‖(ψ : Vd 43 → ℂ) x‖ ^ 2
  nonneg _ := sq_nonneg _
  integrable := (Lp.memLp ψ).integrable_norm_rpow (by norm_num) (by norm_num) |>.congr
    (Filter.Eventually.of_forall fun x => by simp)
  integral_eq_one := by
    have hsq : ‖ψ‖ ^ 2 = ∫ x : Vd 43, ‖(ψ : Vd 43 → ℂ) x‖ ^ 2 := by
      have hre : ‖ψ‖ ^ 2 = (⟪ψ, ψ⟫_ℂ).re := by
        rw [inner_self_eq_norm_sq_to_K]; norm_cast
      rw [hre, L2.inner_def]
      have h := Complex.reCLM.integral_comp_comm (L2.integrable_inner ψ ψ)
      have h' : (∫ x : Vd 43, ⟪(ψ : Vd 43 → ℂ) x, (ψ : Vd 43 → ℂ) x⟫_ℂ).re =
          ∫ x : Vd 43, (⟪(ψ : Vd 43 → ℂ) x, (ψ : Vd 43 → ℂ) x⟫_ℂ).re := h.symm
      rw [h']
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      dsimp only
      rw [inner_self_eq_norm_sq_to_K]; norm_cast
    rw [← hsq, hψ]; norm_num

/-- Orthogonal `SU(3)_C × SU(2)_L × U(1)_Y` transformation of an `A_i`-diagonal density. -/
def smFieldDiagDensity_rot (ρ : SmFieldDiagDensity) (g : Fin 12) (t : ℝ) : SmFieldDiagDensity where
  density x := ρ.density (rotIso (smWeylBosMat_transpose_mul g t) x)
  nonneg _ := ρ.nonneg _
  integrable := (rotIso (smWeylBosMat_transpose_mul g t)).measurePreserving.integrable_comp_emb
    (rotIso (smWeylBosMat_transpose_mul g t)).toHomeomorph.measurableEmbedding |>.mpr ρ.integrable
  integral_eq_one := by
    have := (rotIso (smWeylBosMat_transpose_mul g t)).measurePreserving.integral_comp
      (rotIso (smWeylBosMat_transpose_mul g t)).toHomeomorph.measurableEmbedding ρ.density
    rw [this, ρ.integral_eq_one]

/-- **Gauge-invariant field observables have identical expectation along every gauge orbit**
under `SmFieldDiagDensity`. -/
theorem smFieldDiagDensity_gauge_invariant_exp_eq (ρ : SmFieldDiagDensity)
    (g : Fin 12) (t : ℝ) (f : Vd 43 → ℂ)
    (hinv : ∀ x : Vd 43, f (rotIso (smWeylBosMat_transpose_mul g t) x) = f x) :
    (smFieldDiagDensity_rot ρ g t).exp f = ρ.exp f := by
  unfold SmFieldDiagDensity.exp smFieldDiagDensity_rot
  dsimp only
  have hpt : (fun x : Vd 43 => ((ρ.density (rotIso (smWeylBosMat_transpose_mul g t) x) : ℝ) : ℂ) * f x) =
      fun x : Vd 43 => (fun y : Vd 43 => ((ρ.density y : ℝ) : ℂ) * f y)
        (rotIso (smWeylBosMat_transpose_mul g t) x) :=
    funext fun x => by dsimp only; rw [hinv x]
  rw [hpt]
  exact (rotIso (smWeylBosMat_transpose_mul g t)).measurePreserving.integral_comp
    (rotIso (smWeylBosMat_transpose_mul g t)).toHomeomorph.measurableEmbedding
    (fun y : Vd 43 => ((ρ.density y : ℝ) : ℂ) * f y)

/-- Helper: Lie-algebra center of `smBosGenMat` kills all `G`, `W`, and `φ` components. -/
private theorem smBosGenMat_center_kills_G_W_Phi (μ : Fin 43 → ℝ)
    (h : ∀ g : Fin 12, ∀ r : Fin 43, ∑ c : Fin 43, smBosGenMat g r c * μ c = 0) :
    (∀ a : Fin 8, ∀ j : Fin 3, μ (smGCoord a j) = 0) ∧
    (∀ m : Fin 3, ∀ j : Fin 3, μ (smWCoord m j) = 0) ∧
    (∀ a : Fin 4, μ (smPhiCoord a) = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · -- G block: `Δ = ∑ c, μ_c su3gen c` is traceless and commutes with every `su3gen r`, hence `Δ = 0`.
    intro a j
    have hg_eq : ∀ (g r : Fin 8),
        ∑ c : Fin 8, su3Fabc g r c * μ (smGCoord c j) = 0 := fun g r => by
      have h0 := h ⟨g.val, by omega⟩ (smGCoord r j)
      let emb : Fin 8 → Fin 43 := fun c => smGCoord c j
      rw [← Finset.sum_subset (s₁ := Finset.univ.image emb) (Finset.subset_univ _)] at h0
      · rw [Finset.sum_image (fun x _ y _ hxy => Fin.ext (by
          have := congrArg Fin.val hxy; dsimp [emb, smGCoord] at this; omega))] at h0
        have heq : ∑ c : Fin 8, smBosGenMat ⟨g.val, by omega⟩ (smGCoord r j) (emb c) * μ (emb c) =
            ∑ c : Fin 8, su3Fabc g r c * μ (smGCoord c j) := by
          refine Finset.sum_congr rfl fun c _ => ?_
          congr 1
          have hb : smBosGenMat ⟨g.val, by omega⟩ (smGCoord r j) (smGCoord c j) =
              adMat su3GaugeAlgebra g r c := by
            simp [smBosGenMat, smGCoord, g.isLt,
              show ¬ 3 + 3 * r.val + j.val < 3 by omega,
              show 3 + 3 * r.val + j.val < 27 by omega,
              show 3 ≤ 3 + 3 * c.val + j.val ∧ 3 + 3 * c.val + j.val < 27 by omega,
              show (3 + 3 * r.val + j.val - 3) % 3 = (3 + 3 * c.val + j.val - 3) % 3 by omega,
              show (3 + 3 * r.val + j.val - 3) / 3 = r.val by omega,
              show (3 + 3 * c.val + j.val - 3) / 3 = c.val by omega]
          rw [hb]
          change su3Fabc r c g = su3Fabc g r c
          exact (su3GaugeAlgebra.cyclic r c g).trans (su3GaugeAlgebra.cyclic c g r)
        rwa [heq] at h0
      · intro c _ hc; unfold smBosGenMat smGCoord
        by_cases h1 : 3 ≤ c.val ∧ c.val < 27
        · by_cases hmod : (3 + 3 * r.val + j.val - 3) % 3 = (c.val - 3) % 3
          · exfalso; exact hc (Finset.mem_image.mpr ⟨⟨(c.val - 3) / 3, by omega⟩,
              Finset.mem_univ _, Fin.ext (by dsimp [emb, smGCoord]; omega)⟩)
          · simp [show ¬ 3 + 3 * r.val + j.val < 3 by omega,
              show 3 + 3 * r.val + j.val < 27 by omega, h1, hmod]
        · simp [show ¬ 3 + 3 * r.val + j.val < 3 by omega,
            show 3 + 3 * r.val + j.val < 27 by omega, h1]
    let Δ : Matrix (Fin 3) (Fin 3) ℂ := ∑ c : Fin 8, (μ (smGCoord c j) : ℂ) • su3gen c
    have hcomm : ∀ g : Fin 8, su3gen g * Δ - Δ * su3gen g = 0 := fun g => by
      have h1 : su3gen g * Δ - Δ * su3gen g =
          ∑ c : Fin 8, (μ (smGCoord c j) : ℂ) • (su3gen g * su3gen c - su3gen c * su3gen g) := by
        simp only [Δ, Matrix.mul_sum, Matrix.sum_mul, ← Finset.sum_sub_distrib,
          Matrix.mul_smul, Matrix.smul_mul, ← smul_sub]
      rw [h1]
      have h2 : ∑ c : Fin 8, (μ (smGCoord c j) : ℂ) • (su3gen g * su3gen c - su3gen c * su3gen g) =
          ∑ c : Fin 8, ∑ r : Fin 8,
            ((μ (smGCoord c j) : ℂ) * (Complex.I * (su3Fabc g c r : ℂ))) • su3gen r := by
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [su3gen_closes g c, smul_smul, Finset.smul_sum]
        exact Finset.sum_congr rfl fun r _ => by rw [smul_smul, mul_assoc]
      rw [h2, Finset.sum_comm]
      refine Finset.sum_eq_zero fun r _ => ?_
      have hs : ∑ c : Fin 8, ((μ (smGCoord c j) : ℂ) * (Complex.I * (su3Fabc g c r : ℂ))) • su3gen r =
          (Complex.I * ((∑ c : Fin 8, su3Fabc g r c * μ (smGCoord c j) : ℝ) : ℂ)) • su3gen r := by
        rw [← Finset.sum_smul]; congr 1
        push_cast; rw [Finset.mul_sum]
        have : ∑ c : Fin 8, (μ (smGCoord c j) : ℂ) * Complex.I * (su3Fabc g c r : ℂ) =
            -(Complex.I * ∑ c : Fin 8, (su3Fabc g r c : ℂ) * (μ (smGCoord c j) : ℂ)) := by
          rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun c _ => ?_
          have hanti : su3Fabc g c r = -su3Fabc g r c := by
            change su3GaugeAlgebra.f g c r = -su3GaugeAlgebra.f g r c
            have h1' : su3GaugeAlgebra.f g c r = su3GaugeAlgebra.f r g c :=
              (su3GaugeAlgebra.cyclic g c r).trans (su3GaugeAlgebra.cyclic c r g)
            rw [h1', su3GaugeAlgebra.antisymm r g c]
          rw [hanti]; push_cast; ring
        rw [this, show (∑ c : Fin 8, (su3Fabc g r c : ℂ) * (μ (smGCoord c j) : ℂ)) = 0 by
          exact_mod_cast hg_eq g r]
        simp
      have heq : (∑ c : Fin 8, ((μ (smGCoord c j) : ℂ) * (Complex.I * (su3Fabc g c r : ℂ))) • su3gen r) = 0 := by
        calc _ = ∑ c : Fin 8, ((μ (smGCoord c j) : ℂ) * Complex.I * (su3Fabc g c r : ℂ)) • su3gen r :=
                Finset.sum_congr rfl fun c _ => by congr 1; ring
          _ = _ := hs
          _ = 0 := by rw [hg_eq g r]; simp
      simpa only [smul_smul] using heq
    have hc2 := hcomm 2
    have hc0 := hcomm 0
    have hc3 := hcomm 3
    have h01 : Δ 0 1 = 0 := by
      have := congrFun (congrFun hc2 0) 1
      simp [Matrix.sub_apply, Matrix.mul_apply, Matrix.smul_apply, Matrix.vecMul, dotProduct,
        smul_eq_mul, su3gen, gellMann, Fin.sum_univ_three] at this
      linear_combination this
    have h10 : Δ 1 0 = 0 := by
      have := congrFun (congrFun hc2 1) 0
      simp [Matrix.sub_apply, Matrix.mul_apply, Matrix.smul_apply, Matrix.vecMul, dotProduct,
        smul_eq_mul, su3gen, gellMann, Fin.sum_univ_three] at this
      linear_combination -this
    have h02 : Δ 0 2 = 0 := by
      have := congrFun (congrFun hc2 0) 2
      simp [Matrix.sub_apply, Matrix.mul_apply, Matrix.smul_apply, Matrix.vecMul, dotProduct,
        smul_eq_mul, su3gen, gellMann, Fin.sum_univ_three] at this
      exact this
    have h20 : Δ 2 0 = 0 := by
      have := congrFun (congrFun hc2 2) 0
      simp [Matrix.sub_apply, Matrix.mul_apply, Matrix.smul_apply, Matrix.vecMul, dotProduct,
        smul_eq_mul, su3gen, gellMann, Fin.sum_univ_three] at this
      exact this
    have h12 : Δ 1 2 = 0 := by
      have := congrFun (congrFun hc2 1) 2
      simp [Matrix.sub_apply, Matrix.mul_apply, Matrix.smul_apply, Matrix.vecMul, dotProduct,
        smul_eq_mul, su3gen, gellMann, Fin.sum_univ_three] at this
      exact this
    have h21 : Δ 2 1 = 0 := by
      have := congrFun (congrFun hc2 2) 1
      simp [Matrix.sub_apply, Matrix.mul_apply, Matrix.smul_apply, Matrix.vecMul, dotProduct,
        smul_eq_mul, su3gen, gellMann, Fin.sum_univ_three] at this
      exact this
    have h00_11 : Δ 0 0 = Δ 1 1 := by
      have := congrFun (congrFun hc0 0) 1
      simp [Matrix.sub_apply, Matrix.mul_apply, Matrix.smul_apply, Matrix.vecMul, dotProduct,
        smul_eq_mul, su3gen, gellMann, Fin.sum_univ_three] at this
      linear_combination -2 * this
    have h00_22 : Δ 0 0 = Δ 2 2 := by
      have := congrFun (congrFun hc3 0) 2
      simp [Matrix.sub_apply, Matrix.mul_apply, Matrix.smul_apply, Matrix.vecMul, dotProduct,
        smul_eq_mul, su3gen, gellMann, Fin.sum_univ_three] at this
      linear_combination -2 * this
    have htr : Δ 0 0 + Δ 1 1 + Δ 2 2 = 0 := by
      have : Δ.trace = 0 := by
        simp only [Δ, Matrix.trace_sum, Matrix.trace_smul]
        refine Finset.sum_eq_zero fun c _ => ?_
        have htc : (su3gen c).trace = 0 := by
          rw [su3gen, Matrix.trace_smul, gellMann_trace_zero, smul_zero]
        simp [htc]
      simpa [Matrix.trace, Matrix.diag, Fin.sum_univ_three] using this
    have h00 : Δ 0 0 = 0 := by linear_combination (htr + h00_11 + h00_22) / 3
    have hΔ : Δ = 0 := by
      ext p q; fin_cases p <;> fin_cases q <;> simp [h00, ← h00_11, ← h00_22, h01, h10, h02, h20, h12, h21]
    have hta : (Δ * su3gen a).trace = 0 := by rw [hΔ, zero_mul, Matrix.trace_zero]
    have hta' : (Δ * su3gen a).trace = (1 / 2 : ℂ) * (μ (smGCoord a j) : ℂ) := by
      simp only [Δ, Matrix.sum_mul, Matrix.smul_mul, Matrix.trace_sum, Matrix.trace_smul,
        smul_eq_mul]
      rw [Finset.sum_eq_single a]
      · have := su3gen_traceOrthonormal a a; simp at this; rw [this]; ring
      · intro c _ hc; have := su3gen_traceOrthonormal c a; simp [hc] at this; rw [this, mul_zero]
      · intro h'; exact absurd (Finset.mem_univ a) h'
    rw [hta'] at hta
    exact Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp hta).resolve_left (by norm_num))
  · -- W block: su(2) adjoint has trivial center
    intro m j
    have hw_eq : ∀ (g r : Fin 3),
        ∑ c : Fin 3, su2Struct r c g * μ (smWCoord c j) = 0 := fun g r => by
      have h0 := h ⟨8 + g.val, by omega⟩ (smWCoord r j)
      let emb : Fin 3 → Fin 43 := fun c => smWCoord c j
      rw [← Finset.sum_subset (s₁ := Finset.univ.image emb) (Finset.subset_univ _)] at h0
      · rw [Finset.sum_image (fun x _ y _ hxy => Fin.ext (by
          have := congrArg Fin.val hxy; dsimp [emb, smWCoord] at this; omega))] at h0
        have heq : ∑ c : Fin 3, smBosGenMat ⟨8 + g.val, by omega⟩ (smWCoord r j) (emb c) * μ (emb c) =
            ∑ c : Fin 3, su2Struct r c g * μ (smWCoord c j) := by
          refine Finset.sum_congr rfl fun c _ => ?_
          congr 1
          simp [smBosGenMat, emb, smWCoord, su2GaugeAlgebra, adMat,
            show 8 ≤ 8 + g.val ∧ 8 + g.val < 11 by omega,
            show 8 + g.val - 8 = g.val by omega,
            show ¬ 27 + 3 * r.val + j.val < 3 by omega,
            show ¬ 27 + 3 * r.val + j.val < 27 by omega,
            show 27 + 3 * r.val + j.val < 36 by omega,
            show 27 ≤ 27 + 3 * c.val + j.val ∧ 27 + 3 * c.val + j.val < 36 by omega,
            show (27 + 3 * r.val + j.val - 27) % 3 = (27 + 3 * c.val + j.val - 27) % 3 by omega,
            show (27 + 3 * r.val + j.val - 27) / 3 = r.val by omega,
            show (27 + 3 * c.val + j.val - 27) / 3 = c.val by omega]
        rwa [heq] at h0
      · intro c _ hc; unfold smBosGenMat smWCoord
        by_cases h1 : 27 ≤ c.val ∧ c.val < 36
        · by_cases hmod : (27 + 3 * r.val + j.val - 27) % 3 = (c.val - 27) % 3
          · exfalso; exact hc (Finset.mem_image.mpr ⟨⟨(c.val - 27) / 3, by omega⟩,
              Finset.mem_univ _, Fin.ext (by dsimp [emb, smWCoord]; omega)⟩)
          · simp [show ¬ 27 + 3 * r.val + j.val < 3 by omega,
              show ¬ 27 + 3 * r.val + j.val < 27 by omega,
              show 27 + 3 * r.val + j.val < 36 by omega, h1, hmod]
        · simp [show ¬ 27 + 3 * r.val + j.val < 3 by omega,
            show ¬ 27 + 3 * r.val + j.val < 27 by omega,
            show 27 + 3 * r.val + j.val < 36 by omega, h1]
    have w0 := hw_eq 1 2; have w1 := hw_eq 2 0; have w2 := hw_eq 0 1
    simp [Fin.sum_univ_three, su2Struct, BookProof.SmBrstGhost.epsZ] at w0 w1 w2
    fin_cases m
    · exact w0
    · exact w1
    · exact w2
  · -- φ block: hypercharge generator Y is invertible (Y² = -1/4 I)
    intro a
    have hφ_eq : ∀ r : Fin 4, ∑ c : Fin 4, (-smQuatYgen r c) * μ (smPhiCoord c) = 0 := fun r => by
      have h0 := h ⟨11, by omega⟩ (smPhiCoord r)
      let emb : Fin 4 → Fin 43 := smPhiCoord
      rw [← Finset.sum_subset (s₁ := Finset.univ.image emb) (Finset.subset_univ _)] at h0
      · rw [Finset.sum_image (fun x _ y _ hxy => Fin.ext (by
          have := congrArg Fin.val hxy; dsimp [emb, smPhiCoord] at this; omega))] at h0
        simpa [smBosGenMat, emb, smPhiCoord,
          show ¬ 39 + r.val < 3 by omega, show ¬ 39 + r.val < 27 by omega,
          show ¬ 39 + r.val < 36 by omega, show ¬ 39 + r.val < 39 by omega,
          show ∀ c : Fin 4, 39 ≤ 39 + c.val by intro c; omega,
          show 39 + r.val - 39 = r.val by omega,
          show ∀ c : Fin 4, 39 + c.val - 39 = c.val by intro c; omega] using h0
      · intro c _ hc; unfold smBosGenMat smPhiCoord
        by_cases h1 : 39 ≤ c.val
        · exfalso; exact hc (Finset.mem_image.mpr ⟨⟨c.val - 39, by omega⟩,
            Finset.mem_univ _, Fin.ext (by dsimp [emb, smPhiCoord]; omega)⟩)
        · simp [show ¬ 39 + r.val < 3 by omega, show ¬ 39 + r.val < 27 by omega,
            show ¬ 39 + r.val < 36 by omega, show ¬ 39 + r.val < 39 by omega, h1]
    have p0 := hφ_eq 0; have p1 := hφ_eq 1; have p2 := hφ_eq 2; have p3 := hφ_eq 3
    simp [Fin.sum_univ_four, smQuatYgen] at p0 p1 p2 p3
    fin_cases a
    · exact p3
    · exact p2
    · exact p1
    · exact p0

/-- **Exact vanishing of gauge-variant field expectations under any gauge-invariant `A_i`-diagonal
density** (`book.tex` 6755–6765): direct field-space analogue of the translation-invariant
ensemble theorem. -/
theorem smFieldDiagDensity_invariant_kills_G_W_Phi (ρ : SmFieldDiagDensity)
    (hinv : ∀ (g : Fin 12) (t : ℝ) (x : Vd 43),
      ρ.density (rotIso (smWeylBosMat_transpose_mul g t) x) = ρ.density x)
    (hint : ∀ r : Fin 43, Integrable (fun x : Vd 43 => ρ.density x * x r) volume) :
    (∀ a : Fin 8, ∀ j : Fin 3, ρ.exp (fun x => (x (smGCoord a j) : ℂ)) = 0) ∧
    (∀ m : Fin 3, ∀ j : Fin 3, ρ.exp (fun x => (x (smWCoord m j) : ℂ)) = 0) ∧
    (∀ a : Fin 4, ρ.exp (fun x => (x (smPhiCoord a) : ℂ)) = 0) := by
  let μ : Fin 43 → ℝ := fun r => ∫ x : Vd 43, ρ.density x * x r
  have hμ_inv : ∀ (g : Fin 12) (t : ℝ) (r : Fin 43),
      ∑ c : Fin 43, smWeylBosMat g t c r * μ c = μ r := by
    intro g t r
    have h1 := (rotIso (smWeylBosMat_transpose_mul g t)).measurePreserving.integral_comp
      (rotIso (smWeylBosMat_transpose_mul g t)).toHomeomorph.measurableEmbedding
      (fun y : Vd 43 => ρ.density y * y r)
    rw [show (fun x : Vd 43 => ρ.density (rotIso (smWeylBosMat_transpose_mul g t) x) *
        (rotIso (smWeylBosMat_transpose_mul g t) x) r) =
      fun x : Vd 43 => ∑ c : Fin 43, smWeylBosMat g t c r * (ρ.density x * x c) from
      funext fun x => by
        rw [hinv g t x, rotIso_apply, rotLin_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun c _ => by ring] at h1
    rw [integral_finset_sum _ fun c _ => (hint c).const_mul _] at h1
    simp_rw [integral_const_mul] at h1
    exact h1
  have hμ_gen : ∀ (g : Fin 12) (r : Fin 43),
      ∑ c : Fin 43, smBosGenMat g r c * μ c = 0 := by
    intro g r
    have hd := HasDerivAt.fun_sum (u := Finset.univ) fun c _ =>
      (((hasDerivAt_pi.mp (hasDerivAt_pi.mp (smWeylBosMat_hasDerivAt g 0) c)) r).mul_const (μ c))
    have hconst : (fun t : ℝ => ∑ c : Fin 43, smWeylBosMat g t c r * μ c) = fun _ => μ r :=
      funext fun t => hμ_inv g t r
    rw [hconst] at hd
    have hz := hd.unique (hasDerivAt_const 0 (μ r))
    have heq : ∑ c : Fin 43, ((-smBosGenMat g) * smWeylBosMat g 0) c r * μ c =
        ∑ c : Fin 43, smBosGenMat g r c * μ c :=
      Finset.sum_congr rfl fun c _ => by
        rw [smWeylBosMat_zero, mul_one, Matrix.neg_apply]
        have ha : smBosGenMat g r c = -smBosGenMat g c r := by
          have := congrFun (congrFun (smBosGenMat_antisymm g) c) r; simpa using this
        rw [ha]
    rw [heq] at hz; exact hz
  obtain ⟨hG, hW, hPhi⟩ := smBosGenMat_center_kills_G_W_Phi μ hμ_gen
  have hexp_eq : ∀ r : Fin 43, ρ.exp (fun x => (x r : ℂ)) = ((μ r : ℝ) : ℂ) := fun r => by
    unfold SmFieldDiagDensity.exp μ
    rw [← integral_complex_ofReal]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x => by push_cast; rfl)
  exact ⟨fun a j => by rw [hexp_eq, hG a j, Complex.ofReal_zero],
    fun m j => by rw [hexp_eq, hW m j, Complex.ofReal_zero],
    fun a => by rw [hexp_eq, hPhi a, Complex.ofReal_zero]⟩

/-- Physical (gauge-invariant) bounded observable on the inner SM Hilbert space. -/
def IsSmInnerPhysObs
    (O : CoupledSpace (L2d 43) (Finset (Fin 96)) →L[ℂ] CoupledSpace (L2d 43) (Finset (Fin 96))) :
    Prop :=
  ∀ (g : Fin 12) (t : ℝ),
    O.comp (smWeylGaugeU g t).toLinearIsometry.toContinuousLinearMap =
      (smWeylGaugeU g t).toLinearIsometry.toContinuousLinearMap.comp O

/-- Physical (gauge-invariant) bounded observable on the graded outer SM Fock space. -/
def IsSmOuterPhysObs
    (O : GradedOuterFock SmEvenSpace SmOddSpace →L[ℂ] GradedOuterFock SmEvenSpace SmOddSpace) :
    Prop :=
  ∀ (g : Fin 12) (t : ℝ),
    O.comp (smWeylGradedOuterU g t).toLinearIsometry.toContinuousLinearMap =
      (smWeylGradedOuterU g t).toLinearIsometry.toContinuousLinearMap.comp O

/-- Ghost-0 bounded lift of an inner SM observable to `SmBrstSpace`. -/
def liftGhost0CLM
    (O : CoupledSpace (L2d 43) (Finset (Fin 96)) →L[ℂ] CoupledSpace (L2d 43) (Finset (Fin 96))) :
    SmBrstSpace →L[ℂ] SmBrstSpace :=
  LinearMap.mkContinuous
    { toFun := fun v => WithLp.toLp 2 fun G => O (v G)
      map_add' := fun u v => by ext G; simp [map_add]
      map_smul' := fun c u => by ext G; simp [map_smul] }
    ‖O‖ (fun v => by
      have hsq : ‖(WithLp.toLp 2 fun G : Finset (Fin 12) => O (v G) : SmBrstSpace)‖ ^ 2 ≤
          (‖O‖ * ‖v‖) ^ 2 := by
        rw [mul_pow, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
        refine Finset.sum_le_sum fun G _ => ?_
        have h := O.le_opNorm (v G)
        nlinarith [norm_nonneg (O (v G)), norm_nonneg O, norm_nonneg (v G)]
      change ‖(WithLp.toLp 2 fun G : Finset (Fin 12) => O (v G) : SmBrstSpace)‖ ≤ ‖O‖ * ‖v‖
      nlinarith [norm_nonneg (WithLp.toLp 2 fun G : Finset (Fin 12) => O (v G) : SmBrstSpace),
        mul_nonneg (norm_nonneg O) (norm_nonneg v)])

/-- **Ghosts drop out of every bounded expectation value on ALL states.** -/
theorem smWeylInner_expectation_ghostVac_eq
    (O : CoupledSpace (L2d 43) (Finset (Fin 96)) →L[ℂ] CoupledSpace (L2d 43) (Finset (Fin 96)))
    (ψ : CoupledSpace (L2d 43) (Finset (Fin 96))) :
    ⟪embedGhostVac ψ, liftGhost0CLM O (embedGhostVac ψ)⟫_ℂ = ⟪ψ, O ψ⟫_ℂ := by
  have heq : liftGhost0CLM O (embedGhostVac ψ) = embedGhostVac (O ψ) := by
    apply PiLp.ext; intro G
    change O (if G = ∅ then ψ else 0) = if G = ∅ then O ψ else 0
    split_ifs <;> simp
  rw [heq, embedGhostVac_inner]

/-- **Gauge-orbit expectation invariance for ALL inner states** (singlet, gauge-variant, or
charged non-singlet). -/
theorem smWeylInner_expectation_orbit_invariant
    (O : CoupledSpace (L2d 43) (Finset (Fin 96)) →L[ℂ] CoupledSpace (L2d 43) (Finset (Fin 96)))
    (hO : IsSmInnerPhysObs O) (g : Fin 12) (t : ℝ)
    (ψ : CoupledSpace (L2d 43) (Finset (Fin 96))) :
    ⟪smWeylGaugeU g t ψ, O (smWeylGaugeU g t ψ)⟫_ℂ = ⟪ψ, O ψ⟫_ℂ := by
  have hc := congrArg (fun L => L ψ) (hO g t)
  change O (smWeylGaugeU g t ψ) = smWeylGaugeU g t (O ψ) at hc
  rw [hc, (smWeylGaugeU g t).inner_map_map]

/-- **Gauge-orbit `DensityMix` on the inner SM space** — exact gauge analogue of
`smTranslationMix`. -/
def smWeylGaugeMix (n : ℕ) (w : Fin n → ℝ) (hw0 : ∀ j, 0 ≤ w j) (hw1 : ∑ j, w j = 1)
    (g : Fin n → Fin 12) (t : Fin n → ℝ)
    (ψ : CoupledSpace (L2d 43) (Finset (Fin 96))) :
    DensityMix (CoupledSpace (L2d 43) (Finset (Fin 96))) where
  size := n
  weight := w
  state j := smWeylGaugeU (g j) (t j) ψ
  weight_nonneg := hw0
  weight_sum := hw1

theorem smWeylGaugeMix_exp_eq (n : ℕ) (w : Fin n → ℝ) (hw0 : ∀ j, 0 ≤ w j) (hw1 : ∑ j, w j = 1)
    (g : Fin n → Fin 12) (t : Fin n → ℝ)
    (ψ : CoupledSpace (L2d 43) (Finset (Fin 96)))
    (O : CoupledSpace (L2d 43) (Finset (Fin 96)) →L[ℂ] CoupledSpace (L2d 43) (Finset (Fin 96)))
    (hO : IsSmInnerPhysObs O) :
    (smWeylGaugeMix n w hw0 hw1 g t ψ).exp O = ⟪ψ, O ψ⟫_ℂ := by
  unfold DensityMix.exp smWeylGaugeMix
  dsimp only
  simp_rw [smWeylInner_expectation_orbit_invariant O hO _ _ ψ, ← Finset.sum_mul]
  have hs : (∑ j : Fin n, ((w j : ℝ) : ℂ)) = 1 := by exact_mod_cast hw1
  rw [hs, one_mul]

theorem smWeylGaugeMix_return_amplitude_eq (P : SmParams) (hP : IsPhysicalGaugeParams P)
    (Y : SmYukawaData)
    (T : UnboundedSelfAdjoint (CoupledSpace (L2d 43) (Finset (Fin 96))))
    (hT : IsSelfAdjointExtension (smMomContFullHam P (smWeylCouplings P Y)) T.op)
    (s : ℝ) (n : ℕ) (w : Fin n → ℝ) (hw0 : ∀ j, 0 ≤ w j) (hw1 : ∑ j, w j = 1)
    (g : Fin n → Fin 12) (t : Fin n → ℝ)
    (ψ : CoupledSpace (L2d 43) (Finset (Fin 96))) :
    (smWeylGaugeMix n w hw0 hw1 g t ψ).exp (T.stoneU s) = ⟪ψ, T.stoneU s ψ⟫_ℂ :=
  smWeylGaugeMix_exp_eq n w hw0 hw1 g t ψ (T.stoneU s) fun g' t' =>
    (smWeylGaugeU_comm_innerStoneFlow P hP Y T hT g' t' s).symm

/-- **In-in Weyl-gauge Heisenberg evolution preserves `IsSmInnerPhysObs`.** -/
theorem smWeylInner_heisenberg_preserves_physObs (P : SmParams) (hP : IsPhysicalGaugeParams P)
    (Y : SmYukawaData)
    (T : UnboundedSelfAdjoint (CoupledSpace (L2d 43) (Finset (Fin 96))))
    (hT : IsSelfAdjointExtension (smMomContFullHam P (smWeylCouplings P Y)) T.op)
    (s : ℝ)
    {O : CoupledSpace (L2d 43) (Finset (Fin 96)) →L[ℂ] CoupledSpace (L2d 43) (Finset (Fin 96))}
    (hO : IsSmInnerPhysObs O) :
    IsSmInnerPhysObs ((T.stoneU (-s)).comp (O.comp (T.stoneU s))) := by
  intro g t
  let U := (smWeylGaugeU g t).toLinearIsometry.toContinuousLinearMap
  have h1 := smWeylGaugeU_comm_innerStoneFlow P hP Y T hT g t s
  have h2 := smWeylGaugeU_comm_innerStoneFlow P hP Y T hT g t (-s)
  apply ContinuousLinearMap.ext; intro ψ
  change T.stoneU (-s) (O (T.stoneU s (U ψ))) = U (T.stoneU (-s) (O (T.stoneU s ψ)))
  have h1' : U (T.stoneU s ψ) = T.stoneU s (U ψ) := congrArg (fun L => L ψ) h1
  have h2' : U (T.stoneU (-s) (O (T.stoneU s ψ))) = T.stoneU (-s) (U (O (T.stoneU s ψ))) :=
    congrArg (fun L => L (O (T.stoneU s ψ))) h2
  have hO' : O (U (T.stoneU s ψ)) = U (O (T.stoneU s ψ)) :=
    congrArg (fun L => L (T.stoneU s ψ)) (hO g t)
  rw [← h1', hO', ← h2']

/-- **Gauge-orbit expectation invariance for ALL graded outer Fock states.** -/
theorem smWeylOuter_expectation_orbit_invariant
    (O : GradedOuterFock SmEvenSpace SmOddSpace →L[ℂ] GradedOuterFock SmEvenSpace SmOddSpace)
    (hO : IsSmOuterPhysObs O) (g : Fin 12) (t : ℝ)
    (ψ : GradedOuterFock SmEvenSpace SmOddSpace) :
    ⟪smWeylGradedOuterU g t ψ, O (smWeylGradedOuterU g t ψ)⟫_ℂ = ⟪ψ, O ψ⟫_ℂ := by
  have hc := congrArg (fun L => L ψ) (hO g t)
  change O (smWeylGradedOuterU g t ψ) = smWeylGradedOuterU g t (O ψ) at hc
  rw [hc, (smWeylGradedOuterU g t).inner_map_map]

/-- **Gauge-orbit `DensityMix` on the graded outer Fock space** `Γ_s(H_even) ⊗̂ Γ_a(H_odd)`. -/
def smWeylOuterGaugeMix (n : ℕ) (w : Fin n → ℝ) (hw0 : ∀ j, 0 ≤ w j) (hw1 : ∑ j, w j = 1)
    (g : Fin n → Fin 12) (t : Fin n → ℝ)
    (ψ : GradedOuterFock SmEvenSpace SmOddSpace) :
    DensityMix (GradedOuterFock SmEvenSpace SmOddSpace) where
  size := n
  weight := w
  state j := smWeylGradedOuterU (g j) (t j) ψ
  weight_nonneg := hw0
  weight_sum := hw1

theorem smWeylOuterGaugeMix_exp_eq (n : ℕ) (w : Fin n → ℝ) (hw0 : ∀ j, 0 ≤ w j) (hw1 : ∑ j, w j = 1)
    (g : Fin n → Fin 12) (t : Fin n → ℝ)
    (ψ : GradedOuterFock SmEvenSpace SmOddSpace)
    (O : GradedOuterFock SmEvenSpace SmOddSpace →L[ℂ] GradedOuterFock SmEvenSpace SmOddSpace)
    (hO : IsSmOuterPhysObs O) :
    (smWeylOuterGaugeMix n w hw0 hw1 g t ψ).exp O = ⟪ψ, O ψ⟫_ℂ := by
  unfold DensityMix.exp smWeylOuterGaugeMix
  dsimp only
  simp_rw [smWeylOuter_expectation_orbit_invariant O hO _ _ ψ, ← Finset.sum_mul]
  have hs : (∑ j : Fin n, ((w j : ℝ) : ℂ)) = 1 := by exact_mod_cast hw1
  rw [hs, one_mul]

theorem smWeylOuterGaugeMix_return_amplitude_eq (P : SmParams) (hP : IsPhysicalGaugeParams P)
    (Y : SmYukawaData)
    (T : UnboundedSelfAdjoint (GradedOuterFock SmEvenSpace SmOddSpace))
    (hT : IsSelfAdjointExtension
      (dGammaGraded SmEvenSpace SmOddSpace
        (coupledCore (polyGaussCore (d := 43)) EvenOcc)
        (coupledCore (polyGaussCore (d := 43)) OddOcc)
        (smMomContFullHam P (restrictEven (smWeylCouplings P Y)))
        (smMomContFullHam P (restrictOdd (smWeylCouplings P Y)))) T.op)
    (s : ℝ) (n : ℕ) (w : Fin n → ℝ) (hw0 : ∀ j, 0 ≤ w j) (hw1 : ∑ j, w j = 1)
    (g : Fin n → Fin 12) (t : Fin n → ℝ)
    (ψ : GradedOuterFock SmEvenSpace SmOddSpace) :
    (smWeylOuterGaugeMix n w hw0 hw1 g t ψ).exp (T.stoneU s) = ⟪ψ, T.stoneU s ψ⟫_ℂ :=
  smWeylOuterGaugeMix_exp_eq n w hw0 hw1 g t ψ (T.stoneU s) fun g' t' =>
    (smWeylGradedOuterU_comm_outerStoneFlow P hP Y T hT g' t' s).symm

/-- **In-in Weyl-gauge Heisenberg evolution preserves `IsSmOuterPhysObs`.** -/
theorem smWeylOuter_heisenberg_preserves_physObs (P : SmParams) (hP : IsPhysicalGaugeParams P)
    (Y : SmYukawaData)
    (T : UnboundedSelfAdjoint (GradedOuterFock SmEvenSpace SmOddSpace))
    (hT : IsSelfAdjointExtension
      (dGammaGraded SmEvenSpace SmOddSpace
        (coupledCore (polyGaussCore (d := 43)) EvenOcc)
        (coupledCore (polyGaussCore (d := 43)) OddOcc)
        (smMomContFullHam P (restrictEven (smWeylCouplings P Y)))
        (smMomContFullHam P (restrictOdd (smWeylCouplings P Y)))) T.op)
    (s : ℝ)
    {O : GradedOuterFock SmEvenSpace SmOddSpace →L[ℂ] GradedOuterFock SmEvenSpace SmOddSpace}
    (hO : IsSmOuterPhysObs O) :
    IsSmOuterPhysObs ((T.stoneU (-s)).comp (O.comp (T.stoneU s))) := by
  intro g t
  let U := (smWeylGradedOuterU g t).toLinearIsometry.toContinuousLinearMap
  have h1 := smWeylGradedOuterU_comm_outerStoneFlow P hP Y T hT g t s
  have h2 := smWeylGradedOuterU_comm_outerStoneFlow P hP Y T hT g t (-s)
  apply ContinuousLinearMap.ext; intro ψ
  change T.stoneU (-s) (O (T.stoneU s (U ψ))) = U (T.stoneU (-s) (O (T.stoneU s ψ)))
  have h1' : U (T.stoneU s ψ) = T.stoneU s (U ψ) := congrArg (fun L => L ψ) h1
  have h2' : U (T.stoneU (-s) (O (T.stoneU s ψ))) = T.stoneU (-s) (U (O (T.stoneU s ψ))) :=
    congrArg (fun L => L (O (T.stoneU s ψ))) h2
  have hO' : O (U (T.stoneU s ψ)) = U (O (T.stoneU s ψ)) :=
    congrArg (fun L => L (T.stoneU s ψ)) (hO g t)
  rw [← h1', hO', ← h2']

/-- **Positive-definite BRST quotient norm on `SmBrstSpace`** (`book.tex` 6942–6958): for any
bounded nilpotent truncation `Ω : SmBrstSpace →L[ℂ] SmBrstSpace`, the quotient norm of every
BRST-closed state equals the Hilbert norm of its harmonic representative — zero Krein metric. -/
theorem smWeylBrst_finiteSector_positive_norm (Ω : SmBrstSpace →L[ℂ] SmBrstSpace)
    (_hnil : Ω.comp Ω = 0) {x : SmBrstSpace} (_hx : x ∈ physicalStates Ω) :
    Metric.infDist x (exactStates Ω : Set SmBrstSpace) = ‖harmonicPart Ω x‖ :=
  infDist_eq_norm_harmonicPart Ω x

end

end BookProof.SmWeylBrstAllStates
