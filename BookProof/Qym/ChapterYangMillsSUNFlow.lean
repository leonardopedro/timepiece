import BookProof.Qym.ChapterYangMillsSUNSymmetry
import BookProof.Qym.ChapterYangMillsGaussCasimir
import BookProof.Qym.ChapterYangMillsGaussRotationFlow
import BookProof.Qym.ChapterYangMillsGaussGenerator
import BookProof.Qym.ChapterYangMillsFriedrichsFlow
import BookProof.Qym.ChapterYangMillsSpectralPvm
import BookProof.Qym.ChapterYangMillsDynamicOps

/-!
# Unconditional `SU(3)` Stone/PVM commutation for `ymHamiltonian` and the local-vs-global boundary

Companion to `BookProof/Qym/ChapterYangMillsSUNSymmetry.lean`:

* **Section 4 (`99`-coordinate `ymHamiltonian`)**: identifies the finite-dimensional residual colour
  rotation `gaussFlow G d t` on `ℝ⁹⁹` with the block-diagonal adjoint flow `ymBlockColorMat G d t`
  (`1` on spacetime `0,1,2` and `adFlow G d t` on the gauge block `idxA` and jet blocks `idxD`),
  proves covariance of `ymPoly G.f` (`rotPoly_ymPoly`), and deduces unconditional commutation of
  `ymColourRotationU`, the Gauss Stone group `(gaussChargeSelfAdjoint G d).stoneU t`, and
  `ymOuterColourRotationU` with both the inner and outer Friedrichs Stone flows and energy PVMs
  `ymInnerPvm G.f`, `ymOuterPvm G.f` (`HamControlsChargeOnCore` is refuted on this core by
  `not_hamControlsChargeOnCore`).
* **Section 5 (local-vs-global boundary on decoupled `(k, A)`)**: proves that on `YmMomContPoly Nc`
  the `k`-dependent abelian local Gauss shift `ymMomContAbelianGaussPoly Nc a` commutes with
  `ymMomContHamPoly G 0` at `g = 0`, whereas for `g ≠ 0` and any non-abelian gauge algebra (`N ≥ 2`
  via `suNFabc_nonabelian`) that non-covariant abelian local shift fails to commute with
  `ymMomContHamPoly G g`.
-/

namespace BookProof.YangMillsSUNFlow

open Matrix MvPolynomial MeasureTheory Filter Complex
open scoped Norms.Operator InnerProductSpace ENNReal Topology

open BookProof.BrstYmCommute
open BookProof.BookBrstYangMills
open BookProof.Qym.GaussCasimir
open BookProof.Qym.GaussRotationFlow
open BookProof.Qym.GaussGenerator
open BookProof.YangMillsHermite
open BookProof.YangMillsDynamicOps
open BookProof.YangMillsAbelianEsa
open BookProof.YangMillsBandBounds
open BookProof.YangMillsQuarticEntry
open BookProof.HermiteProductCore
open BookProof.QuadraticRotation
open BookProof.YangMillsFriedrichsFlow
open BookProof.YangMillsSpectralPvm
open BookProof.YangMillsNonAbelianEsa
open BookProof.YangMillsMomCont
open BookProof.YangMillsSUNSymmetry
open BookProof.FriedrichsExtension
open BookProof.SecondQuantizationFriedrichs
open BookProof.FockStatistics
open BookProof.ChapterStoneResolvent
open BookProof.ChapterPvmMeasure

noncomputable section

/-! ## Section 4: Unconditional `SU(3)` Stone and PVM commutation on `L²(ℝ⁹⁹)` -/

private theorem idxA_eq_iff' (j₁ j₂ : Fin 3) (b₁ b₂ : Fin 8) :
    idxA j₁ b₁ = idxA j₂ b₂ ↔ j₁ = j₂ ∧ b₁ = b₂ :=
  ⟨fun h => Prod.ext_iff.mp (idxA_injective (a₁ := (j₁, b₁)) (a₂ := (j₂, b₂)) h),
   fun ⟨hj, hb⟩ => by rw [hj, hb]⟩

private theorem idxD_eq_iff' (j₁ j₂ k₁ k₂ : Fin 3) (b₁ b₂ : Fin 8) :
    idxD j₁ k₁ b₁ = idxD j₂ k₂ b₂ ↔ j₁ = j₂ ∧ k₁ = k₂ ∧ b₁ = b₂ :=
  ⟨fun h =>
    have h1 := Prod.ext_iff.mp (idxD_injective (a₁ := (j₁, (k₁, b₁))) (a₂ := (j₂, (k₂, b₂))) h)
    have h2 := Prod.ext_iff.mp h1.2
    ⟨h1.1, h2.1, h2.2⟩,
   fun ⟨hj, hk, hb⟩ => by rw [hj, hk, hb]⟩

/-- Block-diagonal colour rotation matrix on `ℝ⁹⁹`: identity on spacetime coordinates `0, 1, 2`,
and `adFlow G d t` on the gauge block `idxA j _` and each jet block `idxD j k _`. -/
def ymBlockColorMat (G : GaugeAlgebra 8) (d : Fin 8) (t : ℝ) :
    Matrix (Fin 99) (Fin 99) ℝ :=
  fun m n =>
    (if m.val < 3 then (if m = n then 1 else 0) else 0) +
      (∑ p : Fin 3 × Fin 8,
        if idxA p.1 p.2 = m then (∑ g : Fin 8, if idxA p.1 g = n then adFlow G d t p.2 g else 0)
        else 0) +
      (∑ p : Fin 3 × Fin 3 × Fin 8,
        if idxD p.1 p.2.1 p.2.2 = m then
          (∑ g : Fin 8, if idxD p.1 p.2.1 g = n then adFlow G d t p.2.2 g else 0)
        else 0)

theorem ymBlockColorMat_x_left (G : GaugeAlgebra 8) (d : Fin 8) (t : ℝ) {m : Fin 99}
    (hm : m.val < 3) (n : Fin 99) :
    ymBlockColorMat G d t m n = if m = n then 1 else 0 := by
  have hA : (∑ p : Fin 3 × Fin 8,
      if idxA p.1 p.2 = m then (∑ g : Fin 8, if idxA p.1 g = n then adFlow G d t p.2 g else 0)
      else 0) = 0 :=
    Finset.sum_eq_zero fun p _ => if_neg fun he => by
      have h1 := (idxA_bounds p.1 p.2).1
      have h2 := congrArg Fin.val he
      omega
  have hD : (∑ p : Fin 3 × Fin 3 × Fin 8,
      if idxD p.1 p.2.1 p.2.2 = m then
        (∑ g : Fin 8, if idxD p.1 p.2.1 g = n then adFlow G d t p.2.2 g else 0)
      else 0) = 0 :=
    Finset.sum_eq_zero fun p _ => if_neg fun he => by
      have h1 := idxD_bounds p.1 p.2.1 p.2.2
      have h2 := congrArg Fin.val he
      omega
  simp [ymBlockColorMat, hm, hA, hD]

theorem ymBlockColorMat_idxA_left (G : GaugeAlgebra 8) (d : Fin 8) (t : ℝ)
    (j : Fin 3) (b : Fin 8) (n : Fin 99) :
    ymBlockColorMat G d t (idxA j b) n =
      ∑ g : Fin 8, if idxA j g = n then adFlow G d t b g else 0 := by
  have hlt : ¬ (idxA j b).val < 3 := by
    have := (idxA_bounds j b).1
    omega
  have hA : (∑ p : Fin 3 × Fin 8,
      if idxA p.1 p.2 = idxA j b then
        (∑ g : Fin 8, if idxA p.1 g = n then adFlow G d t p.2 g else 0)
      else 0) =
      ∑ g : Fin 8, if idxA j g = n then adFlow G d t b g else 0 := by
    rw [Finset.sum_eq_single (j, b)]
    · simp
    · intro p _ hp
      rw [if_neg (fun he => hp (idxA_injective he))]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  have hD : (∑ p : Fin 3 × Fin 3 × Fin 8,
      if idxD p.1 p.2.1 p.2.2 = idxA j b then
        (∑ g : Fin 8, if idxD p.1 p.2.1 g = n then adFlow G d t p.2.2 g else 0)
      else 0) = 0 :=
    Finset.sum_eq_zero fun p _ =>
      if_neg (fun he => (idxA_ne_idxD j b p.1 p.2.1 p.2.2) he.symm)
  simp [ymBlockColorMat, hlt, hA, hD]

theorem ymBlockColorMat_idxA (G : GaugeAlgebra 8) (d : Fin 8) (t : ℝ)
    (j j' : Fin 3) (b b' : Fin 8) :
    ymBlockColorMat G d t (idxA j b) (idxA j' b') =
      if j = j' then adFlow G d t b b' else 0 := by
  rw [ymBlockColorMat_idxA_left]
  by_cases hj : j = j'
  · subst hj
    rw [if_pos rfl, Finset.sum_eq_single b']
    · simp
    · intro g _ hg
      rw [if_neg fun he => hg ((idxA_eq_iff' j j g b').mp he).2]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · rw [if_neg hj]
    exact Finset.sum_eq_zero fun g _ =>
      if_neg fun he => hj ((idxA_eq_iff' j j' g b').mp he).1

theorem ymBlockColorMat_idxD_left (G : GaugeAlgebra 8) (d : Fin 8) (t : ℝ)
    (j k : Fin 3) (b : Fin 8) (n : Fin 99) :
    ymBlockColorMat G d t (idxD j k b) n =
      ∑ g : Fin 8, if idxD j k g = n then adFlow G d t b g else 0 := by
  have hlt : ¬ (idxD j k b).val < 3 := by
    have := idxD_bounds j k b
    omega
  have hA : (∑ p : Fin 3 × Fin 8,
      if idxA p.1 p.2 = idxD j k b then
        (∑ g : Fin 8, if idxA p.1 g = n then adFlow G d t p.2 g else 0)
      else 0) = 0 :=
    Finset.sum_eq_zero fun p _ => if_neg (idxA_ne_idxD p.1 p.2 j k b)
  have hD : (∑ p : Fin 3 × Fin 3 × Fin 8,
      if idxD p.1 p.2.1 p.2.2 = idxD j k b then
        (∑ g : Fin 8, if idxD p.1 p.2.1 g = n then adFlow G d t p.2.2 g else 0)
      else 0) =
      ∑ g : Fin 8, if idxD j k g = n then adFlow G d t b g else 0 := by
    rw [Finset.sum_eq_single (j, (k, b))]
    · simp
    · intro p _ hp
      rw [if_neg (fun he => hp (idxD_injective he))]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  simp [ymBlockColorMat, hlt, hA, hD]

theorem ymBlockColorMat_idxD (G : GaugeAlgebra 8) (d : Fin 8) (t : ℝ)
    (j k j' k' : Fin 3) (b b' : Fin 8) :
    ymBlockColorMat G d t (idxD j k b) (idxD j' k' b') =
      if j = j' ∧ k = k' then adFlow G d t b b' else 0 := by
  rw [ymBlockColorMat_idxD_left]
  by_cases hjk : j = j' ∧ k = k'
  · rcases hjk with ⟨rfl, rfl⟩
    rw [if_pos ⟨rfl, rfl⟩, Finset.sum_eq_single b']
    · simp
    · intro g _ hg
      rw [if_neg fun he => hg ((idxD_eq_iff' j j k k g b').mp he).2.2]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · rw [if_neg hjk]
    exact Finset.sum_eq_zero fun g _ =>
      if_neg fun he =>
        let ⟨hj, hk, _⟩ := (idxD_eq_iff' j j' k k' g b').mp he
        hjk ⟨hj, hk⟩

theorem ymBlockColorMat_zero (G : GaugeAlgebra 8) (d : Fin 8) :
    ymBlockColorMat G d 0 = 1 := by
  ext m n
  by_cases hm : m.val < 3
  · rw [ymBlockColorMat_x_left G d 0 hm n, Matrix.one_apply]
  · by_cases hmA : m.val < 27
    · obtain ⟨j, b, rfl⟩ := idxA_surjective_val m (by omega) hmA
      rw [ymBlockColorMat_idxA_left, adFlow_zero, Matrix.one_apply]
      by_cases hnA : ∃ g : Fin 8, idxA j g = n
      · obtain ⟨g, rfl⟩ := hnA
        rw [Finset.sum_eq_single g]
        · rw [if_pos rfl, Matrix.one_apply]
          by_cases hbg : b = g
          · subst hbg; simp
          · rw [if_neg hbg, if_neg (fun he => hbg ((idxA_eq_iff' j j b g).mp he).2)]
        · intro x _ hx
          rw [if_neg (fun he => hx ((idxA_eq_iff' j j x g).mp he).2)]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      · rw [Finset.sum_eq_zero fun g _ => if_neg (fun he => hnA ⟨g, he⟩), if_neg]
        intro he
        exact hnA ⟨b, he⟩
    · obtain ⟨j, k, b, rfl⟩ := idxD_surjective_val m (by omega)
      rw [ymBlockColorMat_idxD_left, adFlow_zero, Matrix.one_apply]
      by_cases hnD : ∃ g : Fin 8, idxD j k g = n
      · obtain ⟨g, rfl⟩ := hnD
        rw [Finset.sum_eq_single g]
        · rw [if_pos rfl, Matrix.one_apply]
          by_cases hbg : b = g
          · subst hbg; simp
          · rw [if_neg hbg, if_neg fun he =>
              hbg ((idxD_eq_iff' j j k k b g).mp he).2.2]
        · intro x _ hx
          rw [if_neg fun he => hx ((idxD_eq_iff' j j k k x g).mp he).2.2]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      · rw [Finset.sum_eq_zero fun g _ => if_neg (fun he => hnD ⟨g, he⟩), if_neg]
        intro he
        exact hnD ⟨b, he⟩

private theorem gaussMat_x_left (G : GaugeAlgebra 8) (d : Fin 8) {m : Fin 99}
    (hm : m.val < 3) (n : Fin 99) : gaussMat G d m n = 0 := by
  have hA : (∑ p : Fin 3 × Fin 8,
      if idxA p.1 p.2 = m then (∑ g : Fin 8, if idxA p.1 g = n then G.f p.2 g d else 0) else 0) =
      0 :=
    Finset.sum_eq_zero fun p _ => if_neg fun he => by
      have := (idxA_bounds p.1 p.2).1
      have := congrArg Fin.val he
      omega
  have hD : (∑ p : Fin 3 × Fin 3 × Fin 8,
      if idxD p.1 p.2.1 p.2.2 = m then
        (∑ g : Fin 8, if idxD p.1 p.2.1 g = n then G.f p.2.2 g d else 0)
      else 0) = 0 :=
    Finset.sum_eq_zero fun p _ => if_neg fun he => by
      have := idxD_bounds p.1 p.2.1 p.2.2
      have := congrArg Fin.val he
      omega
  simp [gaussMat, hA, hD]

private theorem gaussMat_idxA_left (G : GaugeAlgebra 8) (d : Fin 8) (j : Fin 3) (b : Fin 8)
    (n : Fin 99) :
    gaussMat G d (idxA j b) n = ∑ g : Fin 8, if idxA j g = n then adMat G d b g else 0 := by
  have hA : (∑ p : Fin 3 × Fin 8,
      if idxA p.1 p.2 = idxA j b then
        (∑ g : Fin 8, if idxA p.1 g = n then G.f p.2 g d else 0)
      else 0) =
      ∑ g : Fin 8, if idxA j g = n then adMat G d b g else 0 := by
    rw [Finset.sum_eq_single (j, b)]
    · simp only [↓reduceIte]; rfl
    · intro p _ hp; rw [if_neg (fun he => hp (idxA_injective he))]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  have hD : (∑ p : Fin 3 × Fin 3 × Fin 8,
      if idxD p.1 p.2.1 p.2.2 = idxA j b then
        (∑ g : Fin 8, if idxD p.1 p.2.1 g = n then G.f p.2.2 g d else 0)
      else 0) = 0 :=
    Finset.sum_eq_zero fun p _ =>
      if_neg (fun he => (idxA_ne_idxD j b p.1 p.2.1 p.2.2) he.symm)
  simp [gaussMat, hA, hD]

private theorem gaussMat_idxD_left (G : GaugeAlgebra 8) (d : Fin 8) (j k : Fin 3) (b : Fin 8)
    (n : Fin 99) :
    gaussMat G d (idxD j k b) n = ∑ g : Fin 8, if idxD j k g = n then adMat G d b g else 0 := by
  have hA : (∑ p : Fin 3 × Fin 8,
      if idxA p.1 p.2 = idxD j k b then
        (∑ g : Fin 8, if idxA p.1 g = n then G.f p.2 g d else 0)
      else 0) = 0 :=
    Finset.sum_eq_zero fun p _ => if_neg (idxA_ne_idxD p.1 p.2 j k b)
  have hD : (∑ p : Fin 3 × Fin 3 × Fin 8,
      if idxD p.1 p.2.1 p.2.2 = idxD j k b then
        (∑ g : Fin 8, if idxD p.1 p.2.1 g = n then G.f p.2.2 g d else 0)
      else 0) =
      ∑ g : Fin 8, if idxD j k g = n then adMat G d b g else 0 := by
    rw [Finset.sum_eq_single (j, (k, b))]
    · simp only [↓reduceIte]; rfl
    · intro p _ hp; rw [if_neg (fun he => hp (idxD_injective he))]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  simp [gaussMat, hA, hD]

private theorem adFlow_hasDerivAt_left {Nc : ℕ} (G : GaugeAlgebra Nc) (d : Fin Nc) (t : ℝ) :
    HasDerivAt (fun s : ℝ => adFlow G d s) (-(adMat G d * adFlow G d t)) t := by
  convert hasDerivAt_exp_smul_const' (-(adMat G d)) t using 1
  · ext s; simp [adFlow, neg_smul, smul_neg]
  · simp [adFlow, neg_mul, smul_neg]

private theorem hasDerivAt_ymBlockColorMat_entry (G : GaugeAlgebra 8) (d : Fin 8) (t : ℝ)
    (m n : Fin 99) :
    HasDerivAt (fun s : ℝ => ymBlockColorMat G d s m n)
      (-((gaussMat G d * ymBlockColorMat G d t) m n)) t := by
  by_cases hm : m.val < 3
  · have hfn : (fun s : ℝ => ymBlockColorMat G d s m n) = fun _ => if m = n then 1 else 0 :=
      funext fun s => ymBlockColorMat_x_left G d s hm n
    have hmul : (gaussMat G d * ymBlockColorMat G d t) m n = 0 := by
      rw [Matrix.mul_apply]
      exact Finset.sum_eq_zero fun r _ => by rw [gaussMat_x_left G d hm r, zero_mul]
    rw [hfn, hmul, neg_zero]
    exact hasDerivAt_const t _
  · by_cases hmA : m.val < 27
    · obtain ⟨j, b, rfl⟩ := idxA_surjective_val m (by omega) hmA
      have hfn : (fun s : ℝ => ymBlockColorMat G d s (idxA j b) n) =
          fun s => ∑ g : Fin 8, if idxA j g = n then adFlow G d s b g else 0 :=
        funext fun s => ymBlockColorMat_idxA_left G d s j b n
      have hsum : HasDerivAt
          (fun s => ∑ g : Fin 8, if idxA j g = n then adFlow G d s b g else 0)
          (∑ g : Fin 8, if idxA j g = n then -(adMat G d * adFlow G d t) b g else 0) t := by
        have hsum' := HasDerivAt.sum (u := (Finset.univ : Finset (Fin 8)))
          (A := fun g s => if idxA j g = n then adFlow G d s b g else 0)
          (A' := fun g => if idxA j g = n then -(adMat G d * adFlow G d t) b g else 0)
          (fun g _ => by
            by_cases hg : idxA j g = n
            · simp only [hg, ↓reduceIte]
              exact hasDerivAt_pi.1 (hasDerivAt_pi.1 (adFlow_hasDerivAt_left G d t) b) g
            · simp only [hg, ↓reduceIte]
              exact hasDerivAt_const t _)
        simpa [Finset.sum_apply] using hsum'
      have heq : (∑ g : Fin 8, if idxA j g = n then -(adMat G d * adFlow G d t) b g else 0) =
          -((gaussMat G d * ymBlockColorMat G d t) (idxA j b) n) := by
        rw [Matrix.mul_apply]
        simp_rw [gaussMat_idxA_left]
        have hstep : ∀ g : Fin 8,
            (∑ r : Fin 99, (if idxA j g = r then adMat G d b g else 0) *
              ymBlockColorMat G d t r n) =
            adMat G d b g * ymBlockColorMat G d t (idxA j g) n := by
          intro g
          rw [Finset.sum_eq_single (idxA j g)]
          · simp
          · intro r _ hr; simp [hr.symm]
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
        have hswap : (∑ r : Fin 99, (∑ g : Fin 8, if idxA j g = r then adMat G d b g else 0) *
              ymBlockColorMat G d t r n) =
            ∑ g : Fin 8, adMat G d b g * ymBlockColorMat G d t (idxA j g) n := by
          simp_rw [Finset.sum_mul]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun g _ => hstep g
        rw [hswap]
        by_cases hnA : ∃ c : Fin 8, idxA j c = n
        · obtain ⟨c, rfl⟩ := hnA
          rw [Finset.sum_eq_single c]
          · simp only [↓reduceIte]
            rw [Matrix.mul_apply]
            congr 1
            refine Finset.sum_congr rfl fun g _ => ?_
            rw [ymBlockColorMat_idxA, if_pos rfl]
          · intro g _ hg
            rw [if_neg fun he => hg ((idxA_eq_iff' j j g c).mp he).2]
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
        · rw [Finset.sum_eq_zero fun g _ => if_neg (fun he => hnA ⟨g, he⟩)]
          have hz : ∀ g : Fin 8, ymBlockColorMat G d t (idxA j g) n = 0 := fun g => by
            rw [ymBlockColorMat_idxA_left]
            exact Finset.sum_eq_zero fun c _ => if_neg fun he => hnA ⟨c, he⟩
          simp [hz]
      rw [hfn, ← heq]
      exact hsum
    · obtain ⟨j, k, b, rfl⟩ := idxD_surjective_val m (by omega)
      have hfn : (fun s : ℝ => ymBlockColorMat G d s (idxD j k b) n) =
          fun s => ∑ g : Fin 8, if idxD j k g = n then adFlow G d s b g else 0 :=
        funext fun s => ymBlockColorMat_idxD_left G d s j k b n
      have hsum : HasDerivAt
          (fun s => ∑ g : Fin 8, if idxD j k g = n then adFlow G d s b g else 0)
          (∑ g : Fin 8, if idxD j k g = n then -(adMat G d * adFlow G d t) b g else 0) t := by
        have hsum' := HasDerivAt.sum (u := (Finset.univ : Finset (Fin 8)))
          (A := fun g s => if idxD j k g = n then adFlow G d s b g else 0)
          (A' := fun g => if idxD j k g = n then -(adMat G d * adFlow G d t) b g else 0)
          (fun g _ => by
            by_cases hg : idxD j k g = n
            · simp only [hg, ↓reduceIte]
              exact hasDerivAt_pi.1 (hasDerivAt_pi.1 (adFlow_hasDerivAt_left G d t) b) g
            · simp only [hg, ↓reduceIte]
              exact hasDerivAt_const t _)
        simpa [Finset.sum_apply] using hsum'
      have heq : (∑ g : Fin 8, if idxD j k g = n then -(adMat G d * adFlow G d t) b g else 0) =
          -((gaussMat G d * ymBlockColorMat G d t) (idxD j k b) n) := by
        rw [Matrix.mul_apply]
        simp_rw [gaussMat_idxD_left]
        have hstep : ∀ g : Fin 8,
            (∑ r : Fin 99, (if idxD j k g = r then adMat G d b g else 0) *
              ymBlockColorMat G d t r n) =
            adMat G d b g * ymBlockColorMat G d t (idxD j k g) n := by
          intro g
          rw [Finset.sum_eq_single (idxD j k g)]
          · simp
          · intro r _ hr; simp [hr.symm]
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
        have hswap : (∑ r : Fin 99, (∑ g : Fin 8, if idxD j k g = r then adMat G d b g else 0) *
              ymBlockColorMat G d t r n) =
            ∑ g : Fin 8, adMat G d b g * ymBlockColorMat G d t (idxD j k g) n := by
          simp_rw [Finset.sum_mul]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun g _ => hstep g
        rw [hswap]
        by_cases hnD : ∃ c : Fin 8, idxD j k c = n
        · obtain ⟨c, rfl⟩ := hnD
          rw [Finset.sum_eq_single c]
          · simp only [↓reduceIte]
            rw [Matrix.mul_apply]
            congr 1
            refine Finset.sum_congr rfl fun g _ => ?_
            rw [ymBlockColorMat_idxD, if_pos ⟨rfl, rfl⟩]
          · intro g _ hg
            rw [if_neg fun he => hg ((idxD_eq_iff' j j k k g c).mp he).2.2]
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
        · rw [Finset.sum_eq_zero fun g _ => if_neg (fun he => hnD ⟨g, he⟩)]
          have hz : ∀ g : Fin 8, ymBlockColorMat G d t (idxD j k g) n = 0 := fun g => by
            rw [ymBlockColorMat_idxD_left]
            exact Finset.sum_eq_zero fun c _ => if_neg fun he => hnD ⟨c, he⟩
          simp [hz]
      rw [hfn, ← heq]
      exact hsum

private theorem gaussFlow_hasDerivAt_right (G : GaugeAlgebra 8) (d : Fin 8) (t : ℝ) :
    HasDerivAt (fun s : ℝ => gaussFlow G d s) (-(gaussFlow G d t * gaussMat G d)) t := by
  have h1 : HasDerivAt (fun s : ℝ => NormedSpace.exp (s • (-(gaussMat G d))))
      ((-(gaussMat G d)) * NormedSpace.exp (t • (-(gaussMat G d)))) t :=
    hasDerivAt_exp_smul_const' (-(gaussMat G d)) t
  have hcomm : Commute (gaussMat G d) (NormedSpace.exp (t • (-(gaussMat G d)))) := by
    have hc : Commute (-(gaussMat G d)) (NormedSpace.exp (t • (-(gaussMat G d)))) :=
      Commute.exp_right ((Commute.refl (-(gaussMat G d))).smul_right t)
    simpa using hc.neg_left
  have heq : (-(gaussMat G d)) * NormedSpace.exp (t • (-(gaussMat G d))) =
      -(gaussFlow G d t * gaussMat G d) := by
    rw [neg_mul, hcomm.eq]
    simp [gaussFlow, smul_neg, neg_smul]
  rw [heq] at h1
  simpa [gaussFlow, smul_neg, neg_smul] using h1

/-- **Exact block-diagonal identification of the residual Gauss rotation flow on `ℝ⁹⁹`**:
`gaussFlow G d t = ymBlockColorMat G d t` for every `G : GaugeAlgebra 8`, `d : Fin 8`, and `t : ℝ`. -/
theorem gaussFlow_eq_blockAdFlow (G : GaugeAlgebra 8) (d : Fin 8) (t : ℝ) :
    gaussFlow G d t = ymBlockColorMat G d t := by
  ext m n
  let F : ℝ → ℝ := fun u => (gaussFlow G d (t - u) * ymBlockColorMat G d u) m n
  have hderiv : ∀ u : ℝ, HasDerivAt F 0 u := by
    intro u
    have hG : HasDerivAt (fun s => gaussFlow G d (t - s))
        (gaussFlow G d (t - u) * gaussMat G d) u := by
      have hts : HasDerivAt (fun s : ℝ => t - s) (-1 : ℝ) u := by
        simpa using (hasDerivAt_const u t).sub (hasDerivAt_id u)
      have hc := HasDerivAt.scomp u (gaussFlow_hasDerivAt_right G d (t - u)) hts
      simpa [Function.comp_def, neg_smul, neg_neg] using hc
    have hterm : ∀ r : Fin 99,
        HasDerivAt (fun s => gaussFlow G d (t - s) m r * ymBlockColorMat G d s r n)
          ((gaussFlow G d (t - u) * gaussMat G d) m r * ymBlockColorMat G d u r n +
            gaussFlow G d (t - u) m r * (-((gaussMat G d * ymBlockColorMat G d u) r n))) u := by
      intro r
      exact (hasDerivAt_pi.1 (hasDerivAt_pi.1 hG m) r).mul
        (hasDerivAt_ymBlockColorMat_entry G d u r n)
    have hF : F = fun s => ∑ r : Fin 99, gaussFlow G d (t - s) m r * ymBlockColorMat G d s r n := by
      funext s
      dsimp only [F]
      rw [Matrix.mul_apply]
    have hzero : (∑ r : Fin 99,
        ((gaussFlow G d (t - u) * gaussMat G d) m r * ymBlockColorMat G d u r n +
          gaussFlow G d (t - u) m r * (-((gaussMat G d * ymBlockColorMat G d u) r n)))) = 0 := by
      rw [Finset.sum_add_distrib]
      have h1 : (∑ r : Fin 99, (gaussFlow G d (t - u) * gaussMat G d) m r *
            ymBlockColorMat G d u r n) =
          ((gaussFlow G d (t - u) * gaussMat G d) * ymBlockColorMat G d u) m n := by
        rw [Matrix.mul_apply]
      have h2 : (∑ r : Fin 99, gaussFlow G d (t - u) m r *
            (-((gaussMat G d * ymBlockColorMat G d u) r n))) =
          -(gaussFlow G d (t - u) * (gaussMat G d * ymBlockColorMat G d u)) m n := by
        simp_rw [mul_neg, Finset.sum_neg_distrib]
        rw [Matrix.mul_apply]
      rw [h1, h2, Matrix.mul_assoc]
      simp
    have hsum' := HasDerivAt.sum (u := (Finset.univ : Finset (Fin 99)))
      (A := fun r s => gaussFlow G d (t - s) m r * ymBlockColorMat G d s r n)
      (A' := fun r => (gaussFlow G d (t - u) * gaussMat G d) m r * ymBlockColorMat G d u r n +
        gaussFlow G d (t - u) m r * (-((gaussMat G d * ymBlockColorMat G d u) r n)))
      (fun r _ => hterm r)
    have hFsum : F = ∑ r : Fin 99, fun s => gaussFlow G d (t - s) m r * ymBlockColorMat G d s r n := by
      rw [hF]
      ext s
      simp [Finset.sum_apply]
    rw [hFsum, ← hzero]
    exact hsum'
  have hconst := is_const_of_deriv_eq_zero (fun u => (hderiv u).differentiableAt)
    (fun u => (hderiv u).deriv) 0 t
  have h0 : F 0 = gaussFlow G d t m n := by
    simp [F, ymBlockColorMat_zero]
  have ht : F t = ymBlockColorMat G d t m n := by
    simp [F, gaussFlow_zero]
  rw [← h0, ← ht, hconst]

private theorem sum_fin99_split {M : Type*} [AddCommMonoid M] (f : Fin 99 → M) :
    (∑ m : Fin 99, f m) =
      (∑ i : Fin 3, f ⟨i.val, by omega⟩) +
        (∑ p : Fin 3 × Fin 8, f (idxA p.1 p.2)) +
          (∑ p : Fin 3 × Fin 3 × Fin 8, f (idxD p.1 p.2.1 p.2.2)) := by
  classical
  let sx : Finset (Fin 99) := Finset.univ.image (fun i : Fin 3 => (⟨i.val, by omega⟩ : Fin 99))
  let sA : Finset (Fin 99) := Finset.univ.image (fun p : Fin 3 × Fin 8 => idxA p.1 p.2)
  let sD : Finset (Fin 99) :=
    Finset.univ.image (fun p : Fin 3 × Fin 3 × Fin 8 => idxD p.1 p.2.1 p.2.2)
  have huniv : (Finset.univ : Finset (Fin 99)) = sx ∪ sA ∪ sD := by
    ext m
    simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_image, true_iff, sx, sA, sD]
    by_cases hm3 : m.val < 3
    · left; left; exact ⟨⟨m.val, hm3⟩, trivial, Fin.ext rfl⟩
    · by_cases hm27 : m.val < 27
      · left; right
        obtain ⟨j0, b0, hj0⟩ := idxA_surjective_val m (by omega) hm27
        exact ⟨(j0, b0), trivial, hj0⟩
      · right
        obtain ⟨j0, k0, b0, hj0⟩ := idxD_surjective_val m (by omega)
        exact ⟨(j0, (k0, b0)), trivial, hj0⟩
  have hxA : Disjoint sx sA := Finset.disjoint_left.mpr fun m hx hA => by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨p, _, hp⟩ := Finset.mem_image.mp hA
    have hi3 := i.isLt
    have hpA := (idxA_bounds p.1 p.2).1
    have hval := congrArg Fin.val hp
    dsimp only at hval
    omega
  have hxAD : Disjoint (sx ∪ sA) sD := Finset.disjoint_left.mpr fun m hx hD => by
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hD
    have hDlb := idxD_bounds p.1 p.2.1 p.2.2
    rcases Finset.mem_union.mp hx with h1 | h2
    · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h1
      have hi3 := i.isLt
      have hval := congrArg Fin.val hi
      dsimp only at hval
      omega
    · obtain ⟨q, _, hq⟩ := Finset.mem_image.mp h2
      exact absurd hq (idxA_ne_idxD q.1 q.2 p.1 p.2.1 p.2.2)
  rw [huniv, Finset.sum_union hxAD, Finset.sum_union hxA]
  have hsx : ∑ x ∈ sx, f x = ∑ i : Fin 3, f ⟨i.val, by omega⟩ :=
    Finset.sum_image (fun i1 _ i2 _ he => by
      have hv := congrArg Fin.val he
      dsimp only at hv
      exact Fin.ext hv)
  have hsA : ∑ x ∈ sA, f x = ∑ p : Fin 3 × Fin 8, f (idxA p.1 p.2) :=
    Finset.sum_image (fun p1 _ p2 _ he => idxA_injective he)
  have hsD : ∑ x ∈ sD, f x = ∑ p : Fin 3 × Fin 3 × Fin 8, f (idxD p.1 p.2.1 p.2.2) :=
    Finset.sum_image (fun p1 _ p2 _ he => idxD_injective he)
  rw [hsx, hsA, hsD]

private theorem rotPoly_gaussFlow_X_idxA (G : GaugeAlgebra 8) (d : Fin 8) (t : ℝ)
    (j : Fin 3) (a : Fin 8) :
    rotPoly (gaussFlow G d t) (X (idxA j a) : YmPoly) =
      ∑ b : Fin 8, ((adFlow G d t b a : ℝ) : ℂ) • (X (idxA j b) : YmPoly) := by
  rw [rotPoly_X, gaussFlow_eq_blockAdFlow, sum_fin99_split]
  have hx0 : (∑ i : Fin 3,
      C ((ymBlockColorMat G d t ⟨i.val, by omega⟩ (idxA j a) : ℝ) : ℂ) *
        X (⟨i.val, by omega⟩ : Fin 99)) = 0 :=
    Finset.sum_eq_zero fun i _ => by
      rw [ymBlockColorMat_x_left G d t i.isLt, if_neg]
      · simp
      · intro he
        have hi3 := i.isLt
        have hja := (idxA_bounds j a).1
        have hval := congrArg Fin.val he
        dsimp only at hval
        omega
  have hD0 : (∑ p : Fin 3 × Fin 3 × Fin 8,
      C ((ymBlockColorMat G d t (idxD p.1 p.2.1 p.2.2) (idxA j a) : ℝ) : ℂ) *
        X (idxD p.1 p.2.1 p.2.2)) = 0 :=
    Finset.sum_eq_zero fun p _ => by
      rw [ymBlockColorMat_idxD_left]
      have hz : (∑ g : Fin 8, if idxD p.1 p.2.1 g = idxA j a then adFlow G d t p.2.2 g else 0) =
          0 :=
        Finset.sum_eq_zero fun g _ => if_neg (idxA_ne_idxD j a p.1 p.2.1 g).symm
      rw [hz]; simp
  rw [hx0, hD0, zero_add, add_zero, Fintype.sum_prod_type, Finset.sum_eq_single j]
  · refine Finset.sum_congr rfl fun b _ => ?_
    rw [ymBlockColorMat_idxA, if_pos rfl, smul_eq_C_mul]
  · intro l _ hl
    exact Finset.sum_eq_zero fun b _ => by
      rw [ymBlockColorMat_idxA, if_neg hl, Complex.ofReal_zero, map_zero, zero_mul]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

private theorem rotPoly_gaussFlow_X_idxD (G : GaugeAlgebra 8) (d : Fin 8) (t : ℝ)
    (j k : Fin 3) (a : Fin 8) :
    rotPoly (gaussFlow G d t) (X (idxD j k a) : YmPoly) =
      ∑ b : Fin 8, ((adFlow G d t b a : ℝ) : ℂ) • (X (idxD j k b) : YmPoly) := by
  rw [rotPoly_X, gaussFlow_eq_blockAdFlow, sum_fin99_split]
  have hx0 : (∑ i : Fin 3,
      C ((ymBlockColorMat G d t ⟨i.val, by omega⟩ (idxD j k a) : ℝ) : ℂ) *
        X (⟨i.val, by omega⟩ : Fin 99)) = 0 :=
    Finset.sum_eq_zero fun i _ => by
      rw [ymBlockColorMat_x_left G d t i.isLt, if_neg]
      · simp
      · intro he
        have hi3 := i.isLt
        have hDlb := idxD_bounds j k a
        have hval := congrArg Fin.val he
        dsimp only at hval
        omega
  have hA0 : (∑ p : Fin 3 × Fin 8,
      C ((ymBlockColorMat G d t (idxA p.1 p.2) (idxD j k a) : ℝ) : ℂ) *
        X (idxA p.1 p.2)) = 0 :=
    Finset.sum_eq_zero fun p _ => by
      rw [ymBlockColorMat_idxA_left]
      have hz : (∑ g : Fin 8, if idxA p.1 g = idxD j k a then adFlow G d t p.2 g else 0) = 0 :=
        Finset.sum_eq_zero fun g _ => if_neg (idxA_ne_idxD p.1 g j k a)
      rw [hz]; simp
  rw [hx0, hA0, zero_add, zero_add, Fintype.sum_prod_type, Finset.sum_eq_single j]
  · rw [Fintype.sum_prod_type, Finset.sum_eq_single k]
    · refine Finset.sum_congr rfl fun b _ => ?_
      rw [ymBlockColorMat_idxD, if_pos ⟨rfl, rfl⟩, smul_eq_C_mul]
    · intro l _ hl
      exact Finset.sum_eq_zero fun b _ => by
        rw [ymBlockColorMat_idxD, if_neg (fun ⟨_, h⟩ => hl h),
          Complex.ofReal_zero, map_zero, zero_mul]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · intro l _ hl
    exact Finset.sum_eq_zero fun q _ => by
      rw [ymBlockColorMat_idxD, if_neg (fun ⟨h, _⟩ => hl h),
        Complex.ofReal_zero, map_zero, zero_mul]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

private theorem rotPoly_gaussFlow_magPoly (G : GaugeAlgebra 8) (d : Fin 8) (t : ℝ)
    (i : Fin 3) (a : Fin 8) :
    rotPoly (gaussFlow G d t) (magPoly G.f i a) =
      ∑ a' : Fin 8, ((adFlow G d t a' a : ℝ) : ℂ) • magPoly G.f i a' := by
  have hinner : ∀ j l : Fin 3,
      rotPoly (gaussFlow G d t) (∑ b : Fin 8, ∑ c : Fin 8, ((G.f a b c : ℝ) : ℂ) •
          ((X (idxA j b) : YmPoly) * X (idxA l c))) =
        ∑ a' : Fin 8, ((adFlow G d t a' a : ℝ) : ℂ) •
          (∑ b' : Fin 8, ∑ c' : Fin 8, ((G.f a' b' c' : ℝ) : ℂ) •
            ((X (idxA j b') : YmPoly) * X (idxA l c'))) := by
    intro j l
    simp only [map_sum, map_smul, map_mul, rotPoly_gaussFlow_X_idxA]
    have hprod : ∀ b c : Fin 8, ((G.f a b c : ℝ) : ℂ) •
        ((∑ b' : Fin 8, ((adFlow G d t b' b : ℝ) : ℂ) • (X (idxA j b') : YmPoly)) *
          (∑ c' : Fin 8, ((adFlow G d t c' c : ℝ) : ℂ) • (X (idxA l c') : YmPoly))) =
        ∑ b' : Fin 8, ∑ c' : Fin 8, ((G.f a b c * adFlow G d t b' b * adFlow G d t c' c : ℝ) : ℂ) •
          ((X (idxA j b') : YmPoly) * X (idxA l c')) := by
      intro b c
      rw [Finset.sum_mul, Finset.smul_sum]
      refine Finset.sum_congr rfl fun b' _ => ?_
      rw [Finset.mul_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun c' _ => ?_
      rw [smul_mul_assoc, mul_smul_comm, smul_smul, smul_smul]
      exact congrArg (fun z : ℂ => z • ((X (idxA j b') : YmPoly) * X (idxA l c')))
        (by push_cast; ring)
    simp_rw [hprod]
    have hswap1 : ∀ b : Fin 8, (∑ c : Fin 8, ∑ b' : Fin 8, ∑ c' : Fin 8,
          ((G.f a b c * adFlow G d t b' b * adFlow G d t c' c : ℝ) : ℂ) •
            ((X (idxA j b') : YmPoly) * X (idxA l c'))) =
        ∑ b' : Fin 8, ∑ c' : Fin 8, ∑ c : Fin 8,
          ((G.f a b c * adFlow G d t b' b * adFlow G d t c' c : ℝ) : ℂ) •
            ((X (idxA j b') : YmPoly) * X (idxA l c')) := by
      intro b
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b' _ => Finset.sum_comm
    simp_rw [hswap1]
    rw [Finset.sum_comm]
    have hL : (∑ b' : Fin 8, ∑ b : Fin 8, ∑ c' : Fin 8, ∑ c : Fin 8,
          ((G.f a b c * adFlow G d t b' b * adFlow G d t c' c : ℝ) : ℂ) •
            ((X (idxA j b') : YmPoly) * X (idxA l c'))) =
        ∑ b' : Fin 8, ∑ c' : Fin 8,
          ((∑ b : Fin 8, ∑ c : Fin 8, G.f a b c * adFlow G d t b' b * adFlow G d t c' c : ℝ) : ℂ) •
            ((X (idxA j b') : YmPoly) * X (idxA l c')) := by
      refine Finset.sum_congr rfl fun b' _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c' _ => ?_
      simp_rw [← Finset.sum_smul]
      exact congrArg (fun z : ℂ => z • ((X (idxA j b') : YmPoly) * X (idxA l c')))
        (by push_cast; rfl)
    have hR : (∑ a' : Fin 8, ((adFlow G d t a' a : ℝ) : ℂ) •
          ∑ b' : Fin 8, ∑ c' : Fin 8, ((G.f a' b' c' : ℝ) : ℂ) •
            ((X (idxA j b') : YmPoly) * X (idxA l c'))) =
        ∑ b' : Fin 8, ∑ c' : Fin 8,
          ((∑ a' : Fin 8, adFlow G d t a' a * G.f a' b' c' : ℝ) : ℂ) •
            ((X (idxA j b') : YmPoly) * X (idxA l c')) := by
      have hs : ∀ a' : Fin 8, ((adFlow G d t a' a : ℝ) : ℂ) •
            (∑ b' : Fin 8, ∑ c' : Fin 8, ((G.f a' b' c' : ℝ) : ℂ) •
              ((X (idxA j b') : YmPoly) * X (idxA l c'))) =
          ∑ b' : Fin 8, ∑ c' : Fin 8, ((adFlow G d t a' a * G.f a' b' c' : ℝ) : ℂ) •
            ((X (idxA j b') : YmPoly) * X (idxA l c')) := by
        intro a'
        simp_rw [Finset.smul_sum, smul_smul]
        refine Finset.sum_congr rfl fun b' _ => Finset.sum_congr rfl fun c' _ => ?_
        push_cast; rfl
      simp_rw [hs]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b' _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c' _ => ?_
      rw [← Finset.sum_smul]
      exact congrArg (fun z : ℂ => z • ((X (idxA j b') : YmPoly) * X (idxA l c')))
        (by push_cast; rfl)
    rw [hL, hR]
    refine Finset.sum_congr rfl fun b' _ => Finset.sum_congr rfl fun c' _ => ?_
    rw [adFlow_comm_f G d t a b' c']
  simp only [magPoly, map_sum, map_smul, map_add, rotPoly_gaussFlow_X_idxD, hinner]
  have hterm : ∀ j l : Fin 3, ((levi i j l : ℝ) : ℂ) •
      ((∑ b : Fin 8, ((adFlow G d t b a : ℝ) : ℂ) • (X (idxD j l b) : YmPoly)) +
        ∑ a' : Fin 8, ((adFlow G d t a' a : ℝ) : ℂ) •
          ∑ b' : Fin 8, ∑ c' : Fin 8, ((G.f a' b' c' : ℝ) : ℂ) •
            ((X (idxA j b') : YmPoly) * X (idxA l c'))) =
      ∑ a' : Fin 8, ((adFlow G d t a' a : ℝ) : ℂ) • (((levi i j l : ℝ) : ℂ) •
        ((X (idxD j l a') : YmPoly) +
          ∑ b' : Fin 8, ∑ c' : Fin 8, ((G.f a' b' c' : ℝ) : ℂ) •
            ((X (idxA j b') : YmPoly) * X (idxA l c')))) := by
    intro j l
    rw [← Finset.sum_add_distrib, Finset.smul_sum]
    refine Finset.sum_congr rfl fun a' _ => ?_
    simp only [smul_add, smul_comm ((levi i j l : ℝ) : ℂ)]
  have hsum : (∑ j : Fin 3, ∑ l : Fin 3, ((levi i j l : ℝ) : ℂ) •
      ((∑ b : Fin 8, ((adFlow G d t b a : ℝ) : ℂ) • (X (idxD j l b) : YmPoly)) +
        ∑ a' : Fin 8, ((adFlow G d t a' a : ℝ) : ℂ) •
          ∑ b' : Fin 8, ∑ c' : Fin 8, ((G.f a' b' c' : ℝ) : ℂ) •
            ((X (idxA j b') : YmPoly) * X (idxA l c')))) =
      ∑ a' : Fin 8, ((adFlow G d t a' a : ℝ) : ℂ) •
        ∑ j : Fin 3, ∑ l : Fin 3, ((levi i j l : ℝ) : ℂ) •
          ((X (idxD j l a') : YmPoly) +
            ∑ b' : Fin 8, ∑ c' : Fin 8, ((G.f a' b' c' : ℝ) : ℂ) •
              ((X (idxA j b') : YmPoly) * X (idxA l c'))) := by
    have hs1 : (∑ j : Fin 3, ∑ l : Fin 3, ((levi i j l : ℝ) : ℂ) •
        ((∑ b : Fin 8, ((adFlow G d t b a : ℝ) : ℂ) • (X (idxD j l b) : YmPoly)) +
          ∑ a' : Fin 8, ((adFlow G d t a' a : ℝ) : ℂ) •
            ∑ b' : Fin 8, ∑ c' : Fin 8, ((G.f a' b' c' : ℝ) : ℂ) •
              ((X (idxA j b') : YmPoly) * X (idxA l c')))) =
        ∑ j : Fin 3, ∑ a' : Fin 8, ∑ l : Fin 3, ((adFlow G d t a' a : ℝ) : ℂ) •
          (((levi i j l : ℝ) : ℂ) • ((X (idxD j l a') : YmPoly) +
            ∑ b' : Fin 8, ∑ c' : Fin 8, ((G.f a' b' c' : ℝ) : ℂ) •
              ((X (idxA j b') : YmPoly) * X (idxA l c')))) :=
      Finset.sum_congr rfl fun j _ =>
        (Finset.sum_congr rfl fun l _ => hterm j l).trans Finset.sum_comm
    rw [hs1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun a' _ => ?_
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ => Finset.smul_sum.symm
  exact hsum

private theorem momOp_rotPoly_idxA (G : GaugeAlgebra 8) (d : Fin 8) (t : ℝ)
    (j : Fin 3) (a : Fin 8) (p : YmPoly) :
    YangMillsHermite.momOp (idxA j a) (rotPoly (gaussFlow G d t) p) =
      ∑ b : Fin 8, ((adFlow G d t a b : ℝ) : ℂ) •
        rotPoly (gaussFlow G d t) (YangMillsHermite.momOp (idxA j b) p) := by
  have hOO : gaussFlow G d t * (gaussFlow G d t)ᵀ = 1 := by
    have hinv := gaussFlow_transpose_mul G d t
    calc gaussFlow G d t * (gaussFlow G d t)ᵀ
        = gaussFlow G d t * (gaussFlow G d t)ᵀ * (gaussFlow G d t * gaussFlow G d (-t)) := by
            rw [gaussFlow_add, add_neg_cancel, gaussFlow_zero, mul_one]
      _ = gaussFlow G d t * ((gaussFlow G d t)ᵀ * gaussFlow G d t) * gaussFlow G d (-t) := by
            simp only [Matrix.mul_assoc]
      _ = gaussFlow G d t * gaussFlow G d (-t) := by rw [hinv, mul_one]
      _ = 1 := by rw [gaussFlow_add, add_neg_cancel, gaussFlow_zero]
  rw [momOp_rotPoly _ hOO, gaussFlow_eq_blockAdFlow, sum_fin99_split]
  have hx0 : (∑ i : Fin 3,
      C ((ymBlockColorMat G d t (idxA j a) ⟨i.val, by omega⟩ : ℝ) : ℂ) *
        rotPoly (ymBlockColorMat G d t) (YangMillsHermite.momOp ⟨i.val, by omega⟩ p)) = 0 :=
    Finset.sum_eq_zero fun i _ => by
      rw [ymBlockColorMat_idxA_left]
      have hz : (∑ g : Fin 8, if idxA j g = (⟨i.val, by omega⟩ : Fin 99) then
            adFlow G d t a g else 0) = 0 :=
        Finset.sum_eq_zero fun g _ => if_neg fun he => by
          have hi3 := i.isLt
          have hjb := (idxA_bounds j g).1
          have hval := congrArg Fin.val he
          dsimp only at hval
          omega
      rw [hz]; simp
  have hD0 : (∑ q : Fin 3 × Fin 3 × Fin 8,
      C ((ymBlockColorMat G d t (idxA j a) (idxD q.1 q.2.1 q.2.2) : ℝ) : ℂ) *
        rotPoly (ymBlockColorMat G d t) (YangMillsHermite.momOp (idxD q.1 q.2.1 q.2.2) p)) = 0 :=
    Finset.sum_eq_zero fun q _ => by
      rw [ymBlockColorMat_idxA_left]
      have hz : (∑ g : Fin 8, if idxA j g = idxD q.1 q.2.1 q.2.2 then
            adFlow G d t a g else 0) = 0 :=
        Finset.sum_eq_zero fun g _ => if_neg (idxA_ne_idxD j g q.1 q.2.1 q.2.2)
      rw [hz]; simp
  rw [hx0, hD0, zero_add, add_zero, Fintype.sum_prod_type, Finset.sum_eq_single j]
  · refine Finset.sum_congr rfl fun b _ => ?_
    rw [ymBlockColorMat_idxA, if_pos rfl, smul_eq_C_mul, ← gaussFlow_eq_blockAdFlow G d t]
  · intro l _ hl
    exact Finset.sum_eq_zero fun b _ => by
      rw [ymBlockColorMat_idxA, if_neg hl.symm, Complex.ofReal_zero, map_zero, zero_mul]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

private theorem fin24_sum_eq_prod {M : Type*} [AddCommMonoid M] (f : Fin 3 → Fin 8 → M) :
    (∑ m : Fin 24, f (decodeSpace m) (decodeColor m)) = ∑ j : Fin 3, ∑ a : Fin 8, f j a := by
  let e : Fin 24 ≃ Fin 3 × Fin 8 :=
    { toFun := fun m => (decodeSpace m, decodeColor m)
      invFun := fun p => ⟨8 * p.1.val + p.2.val, by omega⟩
      left_inv := fun m => Fin.ext (by simp [decodeSpace, decodeColor]; omega)
      right_inv := fun ⟨j, a⟩ => by ext <;> simp [decodeSpace, decodeColor] <;> omega }
  have heq : (∑ m : Fin 24, f (decodeSpace m) (decodeColor m)) = ∑ p : Fin 3 × Fin 8, f p.1 p.2 :=
    Fintype.sum_equiv e (fun m => f (decodeSpace m) (decodeColor m)) (fun p => f p.1 p.2)
      (fun _ => rfl)
  rw [heq, Fintype.sum_prod_type]

/-- **Gauge covariance of the `99`-coordinate Hamiltonian polynomial `ymPoly G.f`**:
`rotPoly (gaussFlow G d t) (ymPoly G.f p) = ymPoly G.f (rotPoly (gaussFlow G d t) p)`. -/
theorem rotPoly_ymPoly (G : GaugeAlgebra 8) (d : Fin 8) (t : ℝ) (p : YmPoly) :
    rotPoly (gaussFlow G d t) (ymPoly G.f p) = ymPoly G.f (rotPoly (gaussFlow G d t) p) := by
  have had_inv : (adFlow G d t)ᵀ = adFlow G d (-t) := by
    calc (adFlow G d t)ᵀ = (adFlow G d t)ᵀ * (adFlow G d t * adFlow G d (-t)) := by
          rw [adFlow_add, add_neg_cancel, adFlow_zero, mul_one]
      _ = ((adFlow G d t)ᵀ * adFlow G d t) * adFlow G d (-t) := (Matrix.mul_assoc _ _ _).symm
      _ = adFlow G d (-t) := by rw [adFlow_transpose_mul, one_mul]
  have hT_orth : ∀ b1 b2 : Fin 8,
      (∑ a : Fin 8, adFlow G d t a b1 * adFlow G d t a b2) = if b1 = b2 then 1 else 0 :=
    fun b1 b2 => by
      simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using
        congrFun (congrFun (adFlow_transpose_mul G d t) b1) b2
  have hM_orth : ∀ a1 a2 : Fin 8,
      (∑ a : Fin 8, adFlow G d t a1 a * adFlow G d t a2 a) = if a1 = a2 then 1 else 0 :=
    fun a1 a2 => by
      simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using
        congrFun (congrFun (adFlow_mul_transpose G d t) a1) a2
  have hmom_j : ∀ j : Fin 3,
      (∑ a : Fin 8, YangMillsHermite.momOp (idxA j a)
          (YangMillsHermite.momOp (idxA j a) (rotPoly (gaussFlow G d t) p))) =
        rotPoly (gaussFlow G d t)
          (∑ a : Fin 8, YangMillsHermite.momOp (idxA j a) (YangMillsHermite.momOp (idxA j a) p)) := by
    intro j
    have hstep : ∀ a : Fin 8,
        YangMillsHermite.momOp (idxA j a)
          (YangMillsHermite.momOp (idxA j a) (rotPoly (gaussFlow G d t) p)) =
        ∑ b1 : Fin 8, ∑ b2 : Fin 8, ((adFlow G d t a b1 * adFlow G d t a b2 : ℝ) : ℂ) •
          rotPoly (gaussFlow G d t)
            (YangMillsHermite.momOp (idxA j b1) (YangMillsHermite.momOp (idxA j b2) p)) := by
      intro a
      rw [momOp_rotPoly_idxA G d t j a p, map_sum]
      have hinner : (∑ b2 : Fin 8, YangMillsHermite.momOp (idxA j a)
            (((adFlow G d t a b2 : ℝ) : ℂ) •
              rotPoly (gaussFlow G d t) (YangMillsHermite.momOp (idxA j b2) p))) =
          ∑ b2 : Fin 8, ∑ b1 : Fin 8, ((adFlow G d t a b1 * adFlow G d t a b2 : ℝ) : ℂ) •
            rotPoly (gaussFlow G d t)
              (YangMillsHermite.momOp (idxA j b1) (YangMillsHermite.momOp (idxA j b2) p)) := by
        refine Finset.sum_congr rfl fun b2 _ => ?_
        rw [LinearMap.map_smul, momOp_rotPoly_idxA G d t j a, Finset.smul_sum]
        refine Finset.sum_congr rfl fun b1 _ => ?_
        have hsc : ((adFlow G d t a b2 : ℝ) : ℂ) * ((adFlow G d t a b1 : ℝ) : ℂ) =
            ((adFlow G d t a b1 * adFlow G d t a b2 : ℝ) : ℂ) := by
          push_cast; ring
        rw [smul_smul, hsc]
      rw [hinner, Finset.sum_comm]
    have hs1 : (∑ a : Fin 8, YangMillsHermite.momOp (idxA j a)
          (YangMillsHermite.momOp (idxA j a) (rotPoly (gaussFlow G d t) p))) =
        ∑ b1 : Fin 8, ∑ a : Fin 8, ∑ b2 : Fin 8,
          ((adFlow G d t a b1 * adFlow G d t a b2 : ℝ) : ℂ) •
            rotPoly (gaussFlow G d t)
              (YangMillsHermite.momOp (idxA j b1) (YangMillsHermite.momOp (idxA j b2) p)) := by
      rw [Finset.sum_congr rfl fun a _ => hstep a, Finset.sum_comm]
    have hs2 : ∀ b1 : Fin 8, (∑ a : Fin 8, ∑ b2 : Fin 8,
          ((adFlow G d t a b1 * adFlow G d t a b2 : ℝ) : ℂ) •
            rotPoly (gaussFlow G d t)
              (YangMillsHermite.momOp (idxA j b1) (YangMillsHermite.momOp (idxA j b2) p))) =
        rotPoly (gaussFlow G d t)
          (YangMillsHermite.momOp (idxA j b1) (YangMillsHermite.momOp (idxA j b1) p)) := by
      intro b1
      rw [Finset.sum_comm, Finset.sum_eq_single b1]
      · simp_rw [← Finset.sum_smul]
        have hc : ((∑ x : Fin 8, ((adFlow G d t x b1 * adFlow G d t x b1 : ℝ) : ℂ))) = 1 := by
          rw [← Complex.ofReal_sum, hT_orth b1 b1, if_pos rfl, Complex.ofReal_one]
        rw [hc, one_smul]
      · intro b2 _ hb2
        simp_rw [← Finset.sum_smul]
        have hc : ((∑ x : Fin 8, ((adFlow G d t x b1 * adFlow G d t x b2 : ℝ) : ℂ))) = 0 := by
          rw [← Complex.ofReal_sum, hT_orth b1 b2, if_neg hb2.symm, Complex.ofReal_zero]
        rw [hc, zero_smul]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    rw [hs1, Finset.sum_congr rfl fun b1 _ => hs2 b1, ← map_sum]
  have hmag_i : ∀ i : Fin 3,
      (∑ a : Fin 8, magPoly G.f i a * (magPoly G.f i a * rotPoly (gaussFlow G d t) p)) =
        rotPoly (gaussFlow G d t) (∑ a : Fin 8, magPoly G.f i a * (magPoly G.f i a * p)) := by
    intro i
    have hR : rotPoly (gaussFlow G d t) (∑ a : Fin 8, magPoly G.f i a * (magPoly G.f i a * p)) =
        ∑ a : Fin 8,
          (∑ a' : Fin 8, ((adFlow G d t a' a : ℝ) : ℂ) • magPoly G.f i a') *
            ((∑ a'' : Fin 8, ((adFlow G d t a'' a : ℝ) : ℂ) • magPoly G.f i a'') *
              rotPoly (gaussFlow G d t) p) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [map_mul, map_mul, rotPoly_gaussFlow_magPoly]
    have h1 : ∀ a : Fin 8, (∑ a' : Fin 8, ((adFlow G d t a' a : ℝ) : ℂ) • magPoly G.f i a') *
        ((∑ a'' : Fin 8, ((adFlow G d t a'' a : ℝ) : ℂ) • magPoly G.f i a'') *
          rotPoly (gaussFlow G d t) p) =
        ∑ a' : Fin 8, ∑ a'' : Fin 8, ((adFlow G d t a' a * adFlow G d t a'' a : ℝ) : ℂ) •
          (magPoly G.f i a' * (magPoly G.f i a'' * rotPoly (gaussFlow G d t) p)) := by
      intro a
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a' _ => ?_
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a'' _ => ?_
      rw [smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul]
      exact congrArg (fun z : ℂ =>
        z • (magPoly G.f i a' * (magPoly G.f i a'' * rotPoly (gaussFlow G d t) p)))
        (by push_cast; rfl)
    have hs1 : (∑ a : Fin 8, (∑ a' : Fin 8, ((adFlow G d t a' a : ℝ) : ℂ) • magPoly G.f i a') *
          ((∑ a'' : Fin 8, ((adFlow G d t a'' a : ℝ) : ℂ) • magPoly G.f i a'') *
            rotPoly (gaussFlow G d t) p)) =
        ∑ a' : Fin 8, ∑ a : Fin 8, ∑ a'' : Fin 8,
          ((adFlow G d t a' a * adFlow G d t a'' a : ℝ) : ℂ) •
            (magPoly G.f i a' * (magPoly G.f i a'' * rotPoly (gaussFlow G d t) p)) := by
      rw [Finset.sum_congr rfl fun a _ => h1 a, Finset.sum_comm]
    have hs2 : ∀ a' : Fin 8, (∑ a : Fin 8, ∑ a'' : Fin 8,
          ((adFlow G d t a' a * adFlow G d t a'' a : ℝ) : ℂ) •
            (magPoly G.f i a' * (magPoly G.f i a'' * rotPoly (gaussFlow G d t) p))) =
        magPoly G.f i a' * (magPoly G.f i a' * rotPoly (gaussFlow G d t) p) := by
      intro a'
      rw [Finset.sum_comm, Finset.sum_eq_single a']
      · simp_rw [← Finset.sum_smul]
        have hc : ((∑ x : Fin 8, ((adFlow G d t a' x * adFlow G d t a' x : ℝ) : ℂ))) = 1 := by
          rw [← Complex.ofReal_sum, hM_orth a' a', if_pos rfl, Complex.ofReal_one]
        rw [hc, one_smul]
      · intro a'' _ ha''
        simp_rw [← Finset.sum_smul]
        have hc : ((∑ x : Fin 8, ((adFlow G d t a' x * adFlow G d t a'' x : ℝ) : ℂ))) = 0 := by
          rw [← Complex.ofReal_sum, hM_orth a' a'', if_neg ha''.symm, Complex.ofReal_zero]
        rw [hc, zero_smul]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    rw [hR, hs1, Finset.sum_congr rfl fun a' _ => hs2 a']
  have hmom : (∑ m : Fin 24, YangMillsHermite.momOp (ymMomIdx m)
        (YangMillsHermite.momOp (ymMomIdx m) (rotPoly (gaussFlow G d t) p))) =
      rotPoly (gaussFlow G d t)
        (∑ m : Fin 24, YangMillsHermite.momOp (ymMomIdx m) (YangMillsHermite.momOp (ymMomIdx m) p)) := by
    have hL : (∑ m : Fin 24, YangMillsHermite.momOp (ymMomIdx m)
          (YangMillsHermite.momOp (ymMomIdx m) (rotPoly (gaussFlow G d t) p))) =
        ∑ j : Fin 3, ∑ a : Fin 8, YangMillsHermite.momOp (idxA j a)
          (YangMillsHermite.momOp (idxA j a) (rotPoly (gaussFlow G d t) p)) := by
      simp_rw [ymMomIdx]
      exact fin24_sum_eq_prod fun j a =>
        YangMillsHermite.momOp (idxA j a)
          (YangMillsHermite.momOp (idxA j a) (rotPoly (gaussFlow G d t) p))
    have hR : (∑ m : Fin 24, YangMillsHermite.momOp (ymMomIdx m) (YangMillsHermite.momOp (ymMomIdx m) p)) =
        ∑ j : Fin 3, ∑ a : Fin 8, YangMillsHermite.momOp (idxA j a) (YangMillsHermite.momOp (idxA j a) p) := by
      simp_rw [ymMomIdx]
      exact fin24_sum_eq_prod fun j a =>
        YangMillsHermite.momOp (idxA j a) (YangMillsHermite.momOp (idxA j a) p)
    rw [hL, hR, Finset.sum_congr rfl fun j _ => hmom_j j, ← map_sum]
  have hmag : (∑ m : Fin 24, BookProof.YangMillsHermite.mulOp (magPoly G.f (decodeSpace m) (decodeColor m))
        (BookProof.YangMillsHermite.mulOp (magPoly G.f (decodeSpace m) (decodeColor m))
          (rotPoly (gaussFlow G d t) p))) =
      rotPoly (gaussFlow G d t)
        (∑ m : Fin 24, BookProof.YangMillsHermite.mulOp (magPoly G.f (decodeSpace m) (decodeColor m))
          (BookProof.YangMillsHermite.mulOp (magPoly G.f (decodeSpace m) (decodeColor m)) p)) := by
    have hL : (∑ m : Fin 24, BookProof.YangMillsHermite.mulOp (magPoly G.f (decodeSpace m) (decodeColor m))
          (BookProof.YangMillsHermite.mulOp (magPoly G.f (decodeSpace m) (decodeColor m))
            (rotPoly (gaussFlow G d t) p))) =
        ∑ i : Fin 3, ∑ a : Fin 8, magPoly G.f i a * (magPoly G.f i a * rotPoly (gaussFlow G d t) p) :=
      fin24_sum_eq_prod fun i a => magPoly G.f i a * (magPoly G.f i a * rotPoly (gaussFlow G d t) p)
    have hR : (∑ m : Fin 24, BookProof.YangMillsHermite.mulOp (magPoly G.f (decodeSpace m) (decodeColor m))
          (BookProof.YangMillsHermite.mulOp (magPoly G.f (decodeSpace m) (decodeColor m)) p)) =
        ∑ i : Fin 3, ∑ a : Fin 8, magPoly G.f i a * (magPoly G.f i a * p) :=
      fin24_sum_eq_prod fun i a => magPoly G.f i a * (magPoly G.f i a * p)
    rw [hL, hR, Finset.sum_congr rfl fun i _ => hmag_i i, ← map_sum]
  rw [ymPoly_apply, ymPoly_apply, map_smul, map_add, hmom, hmag]

theorem gaussFlowOp_comm_ymHamiltonian (G : GaugeAlgebra 8) (d : Fin 8) (t : ℝ)
    (v : polyGaussCore (d := 99)) :
    gaussFlowOp G d t (ymHamiltonian (coreRepPoly 99) G.f v) =
      ymHamiltonian (coreRepPoly 99) G.f
        ⟨gaussFlowOp G d t (v : L2d 99), gaussFlowOp_mem_core G d t v.2⟩ := by
  obtain ⟨p, hp⟩ := v.2
  have hv1 : (v : L2d 99) = pgLp p := hp.symm
  have hv : v = ⟨pgLp p, pgLp_mem_core p⟩ := Subtype.ext hv1
  have hpg : gaussFlowOp G d t (v : L2d 99) = pgLp (rotPoly (gaussFlow G d t) p) :=
    (congrArg (gaussFlowOp G d t) hv1).trans (gaussFlowOp_pgLp G d t p)
  have hL : gaussFlowOp G d t (ymHamiltonian (coreRepPoly 99) G.f v) =
      gaussFlowOp G d t (ymHamiltonian (coreRepPoly 99) G.f ⟨pgLp p, pgLp_mem_core p⟩) :=
    congrArg (fun u : polyGaussCore (d := 99) =>
      gaussFlowOp G d t (ymHamiltonian (coreRepPoly 99) G.f u)) hv
  have hR : ymHamiltonian (coreRepPoly 99) G.f
        ⟨gaussFlowOp G d t (v : L2d 99), gaussFlowOp_mem_core G d t v.2⟩ =
      ymHamiltonian (coreRepPoly 99) G.f
        ⟨pgLp (rotPoly (gaussFlow G d t) p), pgLp_mem_core _⟩ :=
    congrArg (ymHamiltonian (coreRepPoly 99) G.f) (Subtype.ext hpg)
  rw [hL, hR, ymHamiltonian_pgLp, ymHamiltonian_pgLp, gaussFlowOp_pgLp, rotPoly_ymPoly]

/-- The lifted bosonic Fock colour rotation `Γ(ymColourRotationU G d t)` on `hbosonicFock (L²(ℝ⁹⁹))`. -/
def ymOuterColourRotationU (G : GaugeAlgebra 8) (d : Fin 8) (t : ℝ) :
    hbosonicFock (L2dSpace 99) ≃ₗᵢ[ℂ] hbosonicFock (L2dSpace 99) :=
  gammaBosonicEquiv (L2dSpace 99) (ymColourRotationU G d t)

theorem ymColourRotationU_mem_core (G : GaugeAlgebra 8) (d : Fin 8) (t : ℝ)
    (v : polyGaussCore (d := 99)) :
    ymColourRotationU G d t (v : L2d 99) ∈ polyGaussCore (d := 99) :=
  gaussFlowOp_mem_core G d t v.2

theorem ymColourRotationU_symm_mem_core (G : GaugeAlgebra 8) (d : Fin 8) (t : ℝ)
    (v : polyGaussCore (d := 99)) :
    (ymColourRotationU G d t).symm (v : L2d 99) ∈ polyGaussCore (d := 99) :=
  gaussFlowOp_mem_core G d (-t) v.2

/-- **Unconditional `SU(3)` colour-rotation Stone commutation for `ymHamiltonian`**:
both `ymColourRotationU` on `L²(ℝ⁹⁹)` and `ymOuterColourRotationU = Γ(ymColourRotationU)` on
`hbosonicFock (L²(ℝ⁹⁹))` commute unconditionally with the Friedrichs Stone flows
(`HamControlsChargeOnCore` is refuted on the jet core by `not_hamControlsChargeOnCore`). -/
theorem ymColourRotationU_comm_stoneFlows (G : GaugeAlgebra 8) (d : Fin 8) (t : ℝ) :
    (∀ s : ℝ,
      (ymColourRotationU G d t).toLinearIsometry.toContinuousLinearMap.comp
          (ymInnerStoneFlow G.f s) =
        (ymInnerStoneFlow G.f s).comp
          (ymColourRotationU G d t).toLinearIsometry.toContinuousLinearMap) ∧
    (∀ s : ℝ,
      (ymOuterColourRotationU G d t).toLinearIsometry.toContinuousLinearMap.comp
          (ymOuterStoneFlow G.f s) =
        (ymOuterStoneFlow G.f s).comp
          (ymOuterColourRotationU G d t).toLinearIsometry.toContinuousLinearMap) :=
  unitary_comm_friedrichsStoneFlow_of_core (ymPosSymOp G.f) (ymPosSymOp_dense G.f)
    (ym_h_esa G.f) (ymColourRotationU G d t)
    (ymColourRotationU_mem_core G d t) (ymColourRotationU_symm_mem_core G d t)
    (fun v => gaussFlowOp_comm_ymHamiltonian G d t v)

theorem ymColourRotationU_comm_ymInnerStoneFlow (G : GaugeAlgebra 8) (d : Fin 8) (t s : ℝ) :
    (ymColourRotationU G d t).toLinearIsometry.toContinuousLinearMap.comp
        (ymInnerStoneFlow G.f s) =
      (ymInnerStoneFlow G.f s).comp
        (ymColourRotationU G d t).toLinearIsometry.toContinuousLinearMap :=
  (ymColourRotationU_comm_stoneFlows G d t).1 s

theorem ymOuterColourRotationU_comm_ymOuterStoneFlow (G : GaugeAlgebra 8) (d : Fin 8) (t s : ℝ) :
    (ymOuterColourRotationU G d t).toLinearIsometry.toContinuousLinearMap.comp
        (ymOuterStoneFlow G.f s) =
      (ymOuterStoneFlow G.f s).comp
        (ymOuterColourRotationU G d t).toLinearIsometry.toContinuousLinearMap :=
  (ymColourRotationU_comm_stoneFlows G d t).2 s

theorem ymColourRotationU_comm_ymInnerPvm (G : GaugeAlgebra 8) (d : Fin 8) (t : ℝ)
    {E : Set ℝ} (hE : MeasurableSet E) :
    (ymColourRotationU G d t).toLinearIsometry.toContinuousLinearMap.comp
        ((ymInnerPvm G.f).p E) =
      ((ymInnerPvm G.f).p E).comp
        (ymColourRotationU G d t).toLinearIsometry.toContinuousLinearMap :=
  ymInnerPvm_comm_of_comm_stoneFlow G.f (ymColourRotationU G d t)
    (ymColourRotationU_comm_ymInnerStoneFlow G d t) hE

theorem ymOuterColourRotationU_comm_ymOuterPvm (G : GaugeAlgebra 8) (d : Fin 8) (t : ℝ)
    {E : Set ℝ} (hE : MeasurableSet E) :
    (ymOuterColourRotationU G d t).toLinearIsometry.toContinuousLinearMap.comp
        ((ymOuterPvm G.f).p E) =
      ((ymOuterPvm G.f).p E).comp
        (ymOuterColourRotationU G d t).toLinearIsometry.toContinuousLinearMap :=
  ymOuterPvm_comm_of_comm_stoneFlow G.f (ymOuterColourRotationU G d t)
    (ymOuterColourRotationU_comm_ymOuterStoneFlow G d t) hE

/-- **Unconditional Stone-group commutation for the closed Gauss charge**:
`(gaussChargeSelfAdjoint G d).stoneU t` commutes with `ymInnerStoneFlow G.f s` for all `t, s : ℝ`. -/
theorem ymGaussStone_comm_ymInnerStone (G : GaugeAlgebra 8) (d : Fin 8) (t s : ℝ) :
    ((gaussChargeSelfAdjoint G d).stoneU t).comp (ymInnerStoneFlow G.f s) =
      (ymInnerStoneFlow G.f s).comp ((gaussChargeSelfAdjoint G d).stoneU t) := by
  rw [← gaussFlowOp_eq_stoneU G d t]
  exact ymColourRotationU_comm_ymInnerStoneFlow G d t s

/-! ## Section 5: Local-vs-global boundary on decoupled `(k, A)` -/

/-- Abelian local-Gauss shift `∑ i, k_i * (-i ∂/∂A_i^a)` in the Hermite-Gaussian representation
`YmMomContPoly Nc`. -/
def ymMomContAbelianGaussPoly (Nc : ℕ) (a : Fin Nc) : Module.End ℂ (YmMomContPoly Nc) :=
  ∑ i : Fin 3,
    (YangMillsHermite.mulOp (X (kCoord Nc i)) : Module.End ℂ (YmMomContPoly Nc)) *
      YangMillsHermite.momOp (aCoord Nc i a)

private theorem kCoord_ne_aCoord' (Nc : ℕ) (i j : Fin 3) (a : Fin Nc) :
    kCoord Nc i ≠ aCoord Nc j a := by
  intro he
  exact Sum.inl_ne_inr (finSumFinEquiv.injective he)

private theorem aCoord_inj' {Nc : ℕ} {j1 j2 : Fin 3} {a1 a2 : Fin Nc}
    (h : aCoord Nc j1 a1 = aCoord Nc j2 a2) : j1 = j2 ∧ a1 = a2 :=
  Prod.ext_iff.mp (finProdFinEquiv.injective (Sum.inr.inj (finSumFinEquiv.injective h)))

private theorem momOp_comm_momOp_mc {d : ℕ} (m n : Fin d) :
    YangMillsHermite.momOp m * YangMillsHermite.momOp n =
      YangMillsHermite.momOp n * YangMillsHermite.momOp m := by
  refine LinearMap.ext fun p => ?_
  change YangMillsHermite.momOp m (YangMillsHermite.momOp n p) =
    YangMillsHermite.momOp n (YangMillsHermite.momOp m p)
  have hApply : ∀ (r : Fin d) (q : MvPolynomial (Fin d) ℂ),
      YangMillsHermite.momOp r q =
        (-Complex.I) • (pderiv r q - ((1 / 2 : ℝ) : ℂ) • (X r * q)) := fun _ _ => rfl
  by_cases h : m = n
  · subst h; rfl
  · simp only [hApply, smul_eq_C_mul, pderiv_mul, pderiv_C, zero_mul, zero_add, map_sub,
      pderiv_X_of_ne h, pderiv_X_of_ne (Ne.symm h)]
    rw [pderiv_pderiv m n p]
    ring

private theorem mulOp_k_comm_momOp_a (Nc : ℕ) (i j : Fin 3) (a : Fin Nc) :
    (YangMillsHermite.mulOp (X (kCoord Nc i)) : Module.End ℂ (YmMomContPoly Nc)) *
        YangMillsHermite.momOp (aCoord Nc j a) =
      YangMillsHermite.momOp (aCoord Nc j a) *
        YangMillsHermite.mulOp (X (kCoord Nc i)) := by
  refine LinearMap.ext fun p => ?_
  change X (kCoord Nc i) * YangMillsHermite.momOp (aCoord Nc j a) p =
    YangMillsHermite.momOp (aCoord Nc j a) (X (kCoord Nc i) * p)
  have hApply : ∀ (r : Fin (3 + 3 * Nc)) (q : MvPolynomial (Fin (3 + 3 * Nc)) ℂ),
      YangMillsHermite.momOp r q =
        (-Complex.I) • (pderiv r q - ((1 / 2 : ℝ) : ℂ) • (X r * q)) := fun _ _ => rfl
  simp only [hApply, smul_eq_C_mul]
  rw [pderiv_mul, pderiv_X_of_ne (kCoord_ne_aCoord' Nc i j a), zero_mul, zero_add]
  ring

private theorem abelianGauss_comm_mom_a (Nc : ℕ) (a b : Fin Nc) (j : Fin 3) :
    ymMomContAbelianGaussPoly Nc a * YangMillsHermite.momOp (aCoord Nc j b) =
      YangMillsHermite.momOp (aCoord Nc j b) * ymMomContAbelianGaussPoly Nc a := by
  simp only [ymMomContAbelianGaussPoly, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  calc (YangMillsHermite.mulOp (X (kCoord Nc i)) : Module.End ℂ (YmMomContPoly Nc)) *
          (YangMillsHermite.momOp (aCoord Nc i a) : Module.End ℂ (YmMomContPoly Nc)) *
        (YangMillsHermite.momOp (aCoord Nc j b) : Module.End ℂ (YmMomContPoly Nc))
      = (YangMillsHermite.mulOp (X (kCoord Nc i)) : Module.End ℂ (YmMomContPoly Nc)) *
          ((YangMillsHermite.momOp (aCoord Nc i a) : Module.End ℂ (YmMomContPoly Nc)) *
            YangMillsHermite.momOp (aCoord Nc j b)) :=
          mul_assoc _ _ _
    _ = (YangMillsHermite.mulOp (X (kCoord Nc i)) : Module.End ℂ (YmMomContPoly Nc)) *
          ((YangMillsHermite.momOp (aCoord Nc j b) : Module.End ℂ (YmMomContPoly Nc)) *
            YangMillsHermite.momOp (aCoord Nc i a)) := by
          rw [momOp_comm_momOp_mc]
    _ = ((YangMillsHermite.mulOp (X (kCoord Nc i)) : Module.End ℂ (YmMomContPoly Nc)) *
          YangMillsHermite.momOp (aCoord Nc j b)) *
          YangMillsHermite.momOp (aCoord Nc i a) := (mul_assoc _ _ _).symm
    _ = (YangMillsHermite.momOp (aCoord Nc j b) *
          (YangMillsHermite.mulOp (X (kCoord Nc i)) : Module.End ℂ (YmMomContPoly Nc))) *
          YangMillsHermite.momOp (aCoord Nc i a) := by
          rw [mulOp_k_comm_momOp_a]
    _ = YangMillsHermite.momOp (aCoord Nc j b) *
          ((YangMillsHermite.mulOp (X (kCoord Nc i)) : Module.End ℂ (YmMomContPoly Nc)) *
            YangMillsHermite.momOp (aCoord Nc i a)) :=
          mul_assoc _ _ _

private theorem abelianGauss_comm_crossForm (Nc : ℕ) (a b : Fin Nc) (l : Fin 3) :
    ymMomContAbelianGaussPoly Nc a *
        (YangMillsHermite.mulOp (crossForm Nc l b) : Module.End ℂ (YmMomContPoly Nc)) =
      YangMillsHermite.mulOp (crossForm Nc l b) * ymMomContAbelianGaussPoly Nc a := by
  refine LinearMap.ext fun p => ?_
  simp only [ymMomContAbelianGaussPoly, Module.End.mul_apply, LinearMap.sum_apply,
    YangMillsHermite.mulOp_apply]
  have hterm : ∀ i : Fin 3,
      X (kCoord Nc i) * YangMillsHermite.momOp (aCoord Nc i a) (crossForm Nc l b * p) =
        crossForm Nc l b * (X (kCoord Nc i) * YangMillsHermite.momOp (aCoord Nc i a) p) +
          (-Complex.I) • (X (kCoord Nc i) * (pderiv (aCoord Nc i a) (crossForm Nc l b) * p)) := by
    intro i
    have hApply : ∀ (r : Fin (3 + 3 * Nc)) (q : MvPolynomial (Fin (3 + 3 * Nc)) ℂ),
        YangMillsHermite.momOp r q =
          (-Complex.I) • (pderiv r q - ((1 / 2 : ℝ) : ℂ) • (X r * q)) := fun _ _ => rfl
    simp only [hApply, pderiv_mul, smul_eq_C_mul]
    ring
  rw [Finset.sum_congr rfl fun i _ => hterm i, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hcurl : (∑ i : Fin 3, (-Complex.I) • (X (kCoord Nc i) *
      (pderiv (aCoord Nc i a) (crossForm Nc l b) * p))) = 0 := by
    rw [← Finset.smul_sum]
    have hp : ∀ i : Fin 3, pderiv (aCoord Nc i a) (crossForm Nc l b) =
        if a = b then ∑ j : Fin 3, ((levi l j i : ℝ) : ℂ) • X (kCoord Nc j) else 0 := by
      intro i
      unfold crossForm
      rw [map_sum]
      have h1 : ∀ j : Fin 3, pderiv (aCoord Nc i a)
            (∑ r : Fin 3, ((levi l j r : ℝ) : ℂ) •
              ((X (kCoord Nc j) : YmMomContPoly Nc) * X (aCoord Nc r b))) =
          if a = b then ((levi l j i : ℝ) : ℂ) • X (kCoord Nc j) else 0 := by
        intro j
        rw [map_sum, Finset.sum_eq_single i]
        · rw [smul_eq_C_mul, pderiv_C_mul, pderiv_mul,
            pderiv_X_of_ne (kCoord_ne_aCoord' Nc j i a), zero_mul, zero_add, pderiv_X]
          by_cases hab : a = b
          · subst hab; rw [Pi.single_eq_same, mul_one, if_pos rfl, smul_eq_C_mul]
          · rw [Pi.single_eq_of_ne (fun h => hab (aCoord_inj' h).2.symm), mul_zero,
              mul_zero, if_neg hab]
        · intro r _ hr
          rw [smul_eq_C_mul, pderiv_C_mul, pderiv_mul,
            pderiv_X_of_ne (kCoord_ne_aCoord' Nc j i a), zero_mul, zero_add,
            pderiv_X_of_ne (fun h => hr (aCoord_inj' h).1), mul_zero, mul_zero]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      rw [Finset.sum_congr rfl fun j _ => h1 j]
      by_cases hab : a = b
      · simp [hab]
      · simp [hab]
    by_cases hab : a = b
    · have hinner : (∑ i : Fin 3, X (kCoord Nc i) * (pderiv (aCoord Nc i a) (crossForm Nc l b) * p)) =
          (∑ i : Fin 3, ∑ j : Fin 3, ((levi l j i : ℝ) : ℂ) •
            ((X (kCoord Nc i) : YmMomContPoly Nc) * X (kCoord Nc j))) * p := by
        have hstep : ∀ i : Fin 3, X (kCoord Nc i) * (pderiv (aCoord Nc i a) (crossForm Nc l b) * p) =
            (∑ j : Fin 3, ((levi l j i : ℝ) : ℂ) •
              ((X (kCoord Nc i) : YmMomContPoly Nc) * X (kCoord Nc j))) * p := by
          intro i
          rw [hp i, if_pos hab, Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => ?_
          simp only [smul_mul_assoc, mul_smul_comm, mul_assoc]
        rw [Finset.sum_congr rfl fun i _ => hstep i, ← Finset.sum_mul]
      have hsym : (∑ i : Fin 3, ∑ j : Fin 3, ((levi l j i : ℝ) : ℂ) •
          ((X (kCoord Nc i) : YmMomContPoly Nc) * X (kCoord Nc j))) = 0 := by
        simp only [Fin.sum_univ_three, smul_eq_C_mul]
        fin_cases l <;> simp [levi] <;> ring
      rw [hinner, hsym, zero_mul, smul_zero]
    · have hz : (∑ i : Fin 3, X (kCoord Nc i) * (pderiv (aCoord Nc i a) (crossForm Nc l b) * p)) = 0 :=
        Finset.sum_eq_zero fun i _ => by rw [hp i, if_neg hab]; simp
      rw [hz, smul_zero]
  rw [hcurl, add_zero]

/-- **Abelian local Gauss law commutes with `ymMomContHamPoly G 0` (`g = 0`)**. -/
theorem ymMomCont_abelian_local_gauss_comm {Nc : ℕ} (G : GaugeAlgebra Nc) (a : Fin Nc) :
    ymMomContAbelianGaussPoly Nc a * ymMomContHamPoly G 0 =
      ymMomContHamPoly G 0 * ymMomContAbelianGaussPoly Nc a := by
  have hcomm0 : ∀ q : Fin 3 × Fin Nc,
      YangMillsMomCont.commForm Nc 0 G.f q.1 q.2 = (0 : YmMomContPoly Nc) := by
    intro q; unfold YangMillsMomCont.commForm; simp
  have hham0 : ymMomContHamPoly G 0 =
      ((1 / 2 : ℝ) : ℂ) •
        ((∑ q : Fin 3 × Fin Nc, YangMillsHermite.momOp (aCoord Nc q.1 q.2) *
            YangMillsHermite.momOp (aCoord Nc q.1 q.2)) +
          ∑ q : Fin 3 × Fin Nc,
            (YangMillsHermite.mulOp (crossForm Nc q.1 q.2) : Module.End ℂ (YmMomContPoly Nc)) *
              YangMillsHermite.mulOp (crossForm Nc q.1 q.2)) := by
    have hZ : (YangMillsHermite.mulOp (0 : YmMomContPoly Nc) : Module.End ℂ (YmMomContPoly Nc)) = 0 := by
      ext f; simp [YangMillsHermite.mulOp_apply]
    simp [ymMomContHamPoly, hcomm0, hZ]
  have h1 : ymMomContAbelianGaussPoly Nc a *
        (∑ q : Fin 3 × Fin Nc, YangMillsHermite.momOp (aCoord Nc q.1 q.2) *
          YangMillsHermite.momOp (aCoord Nc q.1 q.2)) =
      (∑ q : Fin 3 × Fin Nc, YangMillsHermite.momOp (aCoord Nc q.1 q.2) *
          YangMillsHermite.momOp (aCoord Nc q.1 q.2)) *
        ymMomContAbelianGaussPoly Nc a := by
    simp only [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun q _ => ?_
    calc ymMomContAbelianGaussPoly Nc a *
          (YangMillsHermite.momOp (aCoord Nc q.1 q.2) * YangMillsHermite.momOp (aCoord Nc q.1 q.2))
        = (ymMomContAbelianGaussPoly Nc a * YangMillsHermite.momOp (aCoord Nc q.1 q.2)) *
            YangMillsHermite.momOp (aCoord Nc q.1 q.2) := (mul_assoc _ _ _).symm
      _ = (YangMillsHermite.momOp (aCoord Nc q.1 q.2) * ymMomContAbelianGaussPoly Nc a) *
            YangMillsHermite.momOp (aCoord Nc q.1 q.2) := by rw [abelianGauss_comm_mom_a]
      _ = YangMillsHermite.momOp (aCoord Nc q.1 q.2) *
            (ymMomContAbelianGaussPoly Nc a * YangMillsHermite.momOp (aCoord Nc q.1 q.2)) :=
            mul_assoc _ _ _
      _ = YangMillsHermite.momOp (aCoord Nc q.1 q.2) *
            (YangMillsHermite.momOp (aCoord Nc q.1 q.2) * ymMomContAbelianGaussPoly Nc a) := by
            rw [abelianGauss_comm_mom_a]
      _ = _ := (mul_assoc _ _ _).symm
  have h2 : ymMomContAbelianGaussPoly Nc a *
        (∑ q : Fin 3 × Fin Nc,
          (YangMillsHermite.mulOp (crossForm Nc q.1 q.2) : Module.End ℂ (YmMomContPoly Nc)) *
            YangMillsHermite.mulOp (crossForm Nc q.1 q.2)) =
      (∑ q : Fin 3 × Fin Nc,
          (YangMillsHermite.mulOp (crossForm Nc q.1 q.2) : Module.End ℂ (YmMomContPoly Nc)) *
            YangMillsHermite.mulOp (crossForm Nc q.1 q.2)) *
        ymMomContAbelianGaussPoly Nc a := by
    simp only [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun q _ => ?_
    calc ymMomContAbelianGaussPoly Nc a *
          ((YangMillsHermite.mulOp (crossForm Nc q.1 q.2) : Module.End ℂ (YmMomContPoly Nc)) *
            YangMillsHermite.mulOp (crossForm Nc q.1 q.2))
        = (ymMomContAbelianGaussPoly Nc a * YangMillsHermite.mulOp (crossForm Nc q.1 q.2)) *
            YangMillsHermite.mulOp (crossForm Nc q.1 q.2) := (mul_assoc _ _ _).symm
      _ = (YangMillsHermite.mulOp (crossForm Nc q.1 q.2) * ymMomContAbelianGaussPoly Nc a) *
            YangMillsHermite.mulOp (crossForm Nc q.1 q.2) := by rw [abelianGauss_comm_crossForm]
      _ = YangMillsHermite.mulOp (crossForm Nc q.1 q.2) *
            (ymMomContAbelianGaussPoly Nc a * YangMillsHermite.mulOp (crossForm Nc q.1 q.2)) :=
            mul_assoc _ _ _
      _ = YangMillsHermite.mulOp (crossForm Nc q.1 q.2) *
            (YangMillsHermite.mulOp (crossForm Nc q.1 q.2) * ymMomContAbelianGaussPoly Nc a) := by
            rw [abelianGauss_comm_crossForm]
      _ = _ := (mul_assoc _ _ _).symm
  rw [hham0, mul_smul_comm, smul_mul_assoc, mul_add, add_mul, h1, h2]

private theorem eval_zero_X {d : ℕ} (m : Fin d) :
    MvPolynomial.eval (0 : Fin d → ℂ) (X m : MvPolynomial (Fin d) ℂ) = 0 := by
  simp

private theorem commForm_deg2_props {Nc : ℕ} (g : ℝ) (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ)
    (l : Fin 3) (a' : Fin Nc) (u : Fin (3 + 3 * Nc)) :
    MvPolynomial.eval (0 : Fin (3 + 3 * Nc) → ℂ) (YangMillsMomCont.commForm Nc g fabc l a') = 0 ∧
    MvPolynomial.eval (0 : Fin (3 + 3 * Nc) → ℂ)
      (pderiv u (YangMillsMomCont.commForm Nc g fabc l a')) = 0 ∧
    pderiv u (pderiv u (YangMillsMomCont.commForm Nc g fabc l a')) = 0 := by
  unfold YangMillsMomCont.commForm
  have h1 : MvPolynomial.eval (0 : Fin (3 + 3 * Nc) → ℂ)
      (((g / 2 : ℝ) : ℂ) • ∑ j : Fin 3, ∑ l' : Fin 3, ((levi l j l' : ℝ) : ℂ) •
        ∑ b : Fin Nc, ∑ c : Fin Nc, ((fabc a' b c : ℝ) : ℂ) •
          ((X (aCoord Nc j b) : YmMomContPoly Nc) * X (aCoord Nc l' c))) = 0 := by
    simp [eval_X]
  have h2 : MvPolynomial.eval (0 : Fin (3 + 3 * Nc) → ℂ)
      (pderiv u (((g / 2 : ℝ) : ℂ) • ∑ j : Fin 3, ∑ l' : Fin 3, ((levi l j l' : ℝ) : ℂ) •
        ∑ b : Fin Nc, ∑ c : Fin Nc, ((fabc a' b c : ℝ) : ℂ) •
          ((X (aCoord Nc j b) : YmMomContPoly Nc) * X (aCoord Nc l' c)))) = 0 := by
    simp only [smul_eq_C_mul, pderiv_C, map_add, map_sum, pderiv_mul,
      map_mul, map_zero, eval_C, eval_X, Pi.zero_apply, mul_zero, zero_mul, add_zero]
    simp
  have h3 : pderiv u (pderiv u (((g / 2 : ℝ) : ℂ) • ∑ j : Fin 3, ∑ l' : Fin 3, ((levi l j l' : ℝ) : ℂ) •
        ∑ b : Fin Nc, ∑ c : Fin Nc, ((fabc a' b c : ℝ) : ℂ) •
          ((X (aCoord Nc j b) : YmMomContPoly Nc) * X (aCoord Nc l' c)))) = 0 := by
    rw [smul_eq_C_mul, pderiv_C_mul, pderiv_C_mul, map_sum, map_sum]
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun j _ => ?_)
    rw [map_sum, map_sum]
    refine Finset.sum_eq_zero fun l' _ => ?_
    by_cases hjl : j = l'
    · subst hjl
      have hlev : levi l j j = 0 := by fin_cases l <;> fin_cases j <;> simp [levi]
      simp [hlev]
    · rw [smul_eq_C_mul, pderiv_C_mul, pderiv_C_mul, map_sum, map_sum]
      refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun b _ => ?_)
      rw [map_sum, map_sum]
      refine Finset.sum_eq_zero fun c _ => ?_
      rw [smul_eq_C_mul, pderiv_C_mul, pderiv_C_mul]
      refine mul_eq_zero_of_right _ ?_
      rw [pderiv_mul]
      have hne : aCoord Nc j b ≠ aCoord Nc l' c := fun h => hjl (aCoord_inj' h).1
      by_cases hu1 : u = aCoord Nc j b
      · subst hu1
        rw [pderiv_X_self, one_mul, pderiv_X_of_ne hne.symm, mul_zero, add_zero,
          pderiv_X_of_ne hne.symm]
      · by_cases hu2 : u = aCoord Nc l' c
        · subst hu2
          rw [pderiv_X_of_ne hne, zero_mul, zero_add, pderiv_X_self, mul_one,
            pderiv_X_of_ne hne]
        · rw [pderiv_X_of_ne (Ne.symm hu1), pderiv_X_of_ne (Ne.symm hu2)]
          simp
  exact ⟨h1, h2, h3⟩

private theorem pderiv_u_v_v_u_sq {d : ℕ} (F : MvPolynomial (Fin d) ℂ) (u v : Fin d)
    (h0 : MvPolynomial.eval (0 : Fin d → ℂ) F = 0)
    (h1u : MvPolynomial.eval (0 : Fin d → ℂ) (pderiv u F) = 0)
    (h1v : MvPolynomial.eval (0 : Fin d → ℂ) (pderiv v F) = 0)
    (h2u : pderiv u (pderiv u F) = 0) :
    MvPolynomial.eval (0 : Fin d → ℂ) (pderiv u (pderiv v (pderiv v (pderiv u (F * F))))) =
      4 * (MvPolynomial.eval (0 : Fin d → ℂ) (pderiv u (pderiv v F))) ^ 2 := by
  have hC2 : ∀ w : Fin d, pderiv w (2 : MvPolynomial (Fin d) ℂ) = 0 := fun w => by
    have h2' : (2 : MvPolynomial (Fin d) ℂ) = C (2 : ℂ) := by rw [map_ofNat]
    rw [h2', pderiv_C]
  have hC4 : ∀ w : Fin d, pderiv w (4 : MvPolynomial (Fin d) ℂ) = 0 := fun w => by
    have h4' : (4 : MvPolynomial (Fin d) ℂ) = C (4 : ℂ) := by rw [map_ofNat]
    rw [h4', pderiv_C]
  have hd1 : pderiv u (F * F) = 2 * F * pderiv u F := by
    rw [pderiv_mul]; ring
  have hd2 : pderiv v (pderiv u (F * F)) = 2 * pderiv v F * pderiv u F + 2 * F * pderiv v (pderiv u F) := by
    rw [hd1, pderiv_mul, pderiv_mul, hC2 v]
    ring
  have hd3 : pderiv v (pderiv v (pderiv u (F * F))) =
      2 * pderiv v (pderiv v F) * pderiv u F + 4 * pderiv v F * pderiv v (pderiv u F) +
        2 * F * pderiv v (pderiv v (pderiv u F)) := by
    rw [hd2, map_add, pderiv_mul, pderiv_mul, pderiv_mul, pderiv_mul, hC2 v]
    ring
  have hd4 : pderiv u (pderiv v (pderiv v (pderiv u (F * F)))) =
      2 * pderiv u (pderiv v (pderiv v F)) * pderiv u F + 2 * pderiv v (pderiv v F) * pderiv u (pderiv u F) +
      4 * pderiv u (pderiv v F) * pderiv v (pderiv u F) + 4 * pderiv v F * pderiv u (pderiv v (pderiv u F)) +
      2 * pderiv u F * pderiv v (pderiv v (pderiv u F)) + 2 * F * pderiv u (pderiv v (pderiv v (pderiv u F))) := by
    rw [hd3, map_add, map_add, pderiv_mul, pderiv_mul, pderiv_mul, pderiv_mul, pderiv_mul, pderiv_mul,
      hC2 u, hC4 u]
    ring
  rw [hd4, h2u]
  simp only [map_add, map_mul, map_ofNat, h0, h1u, h1v, mul_zero, zero_mul, add_zero, zero_add]
  rw [pderiv_pderiv v u F]
  ring

private theorem pderiv_pderiv_X_mul_X {d : ℕ} (u v x y : Fin d) :
    pderiv u (pderiv v ((X x : MvPolynomial (Fin d) ℂ) * X y)) =
      (if u = x ∧ v = y then 1 else 0) + (if u = y ∧ v = x then 1 else 0) := by
  rw [pderiv_mul, map_add]
  have hp1 : pderiv u (pderiv v (X x : MvPolynomial (Fin d) ℂ) * X y) =
      if u = y ∧ v = x then 1 else 0 := by
    by_cases hv : v = x
    · subst hv; rw [pderiv_X_self, one_mul]
      by_cases hu : u = y
      · subst hu; simp [pderiv_X_self]
      · simp [pderiv_X_of_ne hu, hu]
    · simp [pderiv_X_of_ne hv, hv]
  have hp2 : pderiv u ((X x : MvPolynomial (Fin d) ℂ) * pderiv v (X y : MvPolynomial (Fin d) ℂ)) =
      if u = x ∧ v = y then 1 else 0 := by
    by_cases hv : v = y
    · subst hv; rw [pderiv_X_self, mul_one]
      by_cases hu : u = x
      · subst hu; simp [pderiv_X_self]
      · simp [pderiv_X_of_ne hu, hu]
    · simp [pderiv_X_of_ne hv, hv]
  rw [hp1, hp2, add_comm]

private theorem commForm_is_real {Nc : ℕ} (g : ℝ) (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ)
    (l : Fin 3) (a' : Fin Nc) (u v : Fin (3 + 3 * Nc)) :
    ∃ r : ℝ, MvPolynomial.eval (0 : Fin (3 + 3 * Nc) → ℂ)
      (pderiv u (pderiv v (YangMillsMomCont.commForm Nc g fabc l a'))) = (r : ℂ) := by
  unfold YangMillsMomCont.commForm
  rw [smul_eq_C_mul, pderiv_C_mul, pderiv_C_mul, map_sum, map_sum]
  have hf : ∀ j : Fin 3, ∃ rj : ℝ, MvPolynomial.eval (0 : Fin (3 + 3 * Nc) → ℂ)
      (pderiv u (pderiv v (∑ l' : Fin 3, ((levi l j l' : ℝ) : ℂ) •
        ∑ b : Fin Nc, ∑ c : Fin Nc, ((fabc a' b c : ℝ) : ℂ) •
          ((X (aCoord Nc j b) : YmMomContPoly Nc) * X (aCoord Nc l' c))))) = (rj : ℂ) := by
    intro j
    have hg : ∀ l' : Fin 3, ∃ rl : ℝ, MvPolynomial.eval (0 : Fin (3 + 3 * Nc) → ℂ)
        (pderiv u (pderiv v (((levi l j l' : ℝ) : ℂ) •
          ∑ b : Fin Nc, ∑ c : Fin Nc, ((fabc a' b c : ℝ) : ℂ) •
            ((X (aCoord Nc j b) : YmMomContPoly Nc) * X (aCoord Nc l' c))))) = (rl : ℂ) := by
      intro l'
      have hterm : ∀ b c : Fin Nc, ∃ rtc : ℝ, MvPolynomial.eval (0 : Fin (3 + 3 * Nc) → ℂ)
          (pderiv u (pderiv v (((fabc a' b c : ℝ) : ℂ) •
            ((X (aCoord Nc j b) : YmMomContPoly Nc) * X (aCoord Nc l' c))))) = (rtc : ℂ) := by
        intro b c
        rw [smul_eq_C_mul, pderiv_C_mul, pderiv_C_mul, map_mul, eval_C, pderiv_pderiv_X_mul_X]
        refine ⟨fabc a' b c *
          ((if u = aCoord Nc j b ∧ v = aCoord Nc l' c then 1 else 0) +
            (if u = aCoord Nc l' c ∧ v = aCoord Nc j b then 1 else 0)), ?_⟩
        split_ifs <;> simp <;> ring
      choose rbc hrbc using hterm
      refine ⟨levi l j l' * ∑ b : Fin Nc, ∑ c : Fin Nc, rbc b c, ?_⟩
      rw [smul_eq_C_mul, pderiv_C_mul, pderiv_C_mul, map_mul, eval_C, map_sum, map_sum, map_sum]
      simp_rw [map_sum, hrbc, Complex.ofReal_mul, Complex.ofReal_sum]
    choose rl hrl using hg
    refine ⟨∑ l' : Fin 3, rl l', ?_⟩
    rw [map_sum, map_sum, map_sum]
    simp_rw [hrl, Complex.ofReal_sum]
  choose rj hrj using hf
  refine ⟨(g / 2) * ∑ j : Fin 3, rj j, ?_⟩
  rw [map_mul, eval_C, map_sum, Complex.ofReal_mul, Complex.ofReal_sum]
  congr 1
  exact Finset.sum_congr rfl fun j _ => hrj j

private theorem eval_zero_pderiv_0b_1c_comm2 {Nc : ℕ} (g : ℝ) (G : GaugeAlgebra Nc)
    (a b c : Fin Nc) :
    MvPolynomial.eval (0 : Fin (3 + 3 * Nc) → ℂ)
        (pderiv (aCoord Nc 0 b) (pderiv (aCoord Nc 1 c) (YangMillsMomCont.commForm Nc g G.f 2 a))) =
      (((g / 2) * (G.f a b c - G.f a c b) : ℝ) : ℂ) := by
  have hc01 : aCoord Nc 0 b ≠ aCoord Nc 1 c := fun h => by
    have := (aCoord_inj' h).1; exact absurd this (by decide)
  unfold YangMillsMomCont.commForm
  rw [smul_eq_C_mul, pderiv_C_mul, pderiv_C_mul, map_mul, eval_C, map_sum, map_sum, map_sum]
  have hj_eq : ∀ j : Fin 3,
      MvPolynomial.eval (0 : Fin (3 + 3 * Nc) → ℂ) (pderiv (aCoord Nc 0 b) (pderiv (aCoord Nc 1 c)
        (∑ l' : Fin 3, ((levi 2 j l' : ℝ) : ℂ) • ∑ b' : Fin Nc, ∑ c' : Fin Nc,
          ((G.f a b' c' : ℝ) : ℂ) • ((X (aCoord Nc j b') : YmMomContPoly Nc) * X (aCoord Nc l' c'))))) =
      if j = 0 then ((G.f a b c : ℝ) : ℂ) else if j = 1 then -((G.f a c b : ℝ) : ℂ) else 0 := by
    intro j
    have hinner : ∀ l' b' c',
        pderiv (aCoord Nc 0 b) (pderiv (aCoord Nc 1 c)
          ((X (aCoord Nc j b') : YmMomContPoly Nc) * X (aCoord Nc l' c'))) =
        if (j = 0 ∧ b' = b ∧ l' = 1 ∧ c' = c) ∨ (j = 1 ∧ b' = c ∧ l' = 0 ∧ c' = b) then 1 else 0 := by
      intro l' b' c'
      by_cases h1 : j = 0 ∧ b' = b ∧ l' = 1 ∧ c' = c
      · rcases h1 with ⟨rfl, rfl, rfl, rfl⟩
        rw [if_pos (Or.inl ⟨rfl, rfl, rfl, rfl⟩), pderiv_pderiv_X_mul_X,
          if_pos ⟨rfl, rfl⟩, if_neg (fun h => hc01 h.1), add_zero]
      · by_cases h2 : j = 1 ∧ b' = c ∧ l' = 0 ∧ c' = b
        · rcases h2 with ⟨rfl, rfl, rfl, rfl⟩
          rw [if_pos (Or.inr ⟨rfl, rfl, rfl, rfl⟩), pderiv_pderiv_X_mul_X,
            if_neg (fun h => hc01 h.1), if_pos ⟨rfl, rfl⟩, zero_add]
        · rw [if_neg (fun h => h.elim h1 h2), pderiv_pderiv_X_mul_X,
            if_neg (fun h => h1 ⟨(aCoord_inj' h.1).1.symm, (aCoord_inj' h.1).2.symm,
              (aCoord_inj' h.2).1.symm, (aCoord_inj' h.2).2.symm⟩),
            if_neg (fun h => h2 ⟨(aCoord_inj' h.2).1.symm, (aCoord_inj' h.2).2.symm,
              (aCoord_inj' h.1).1.symm, (aCoord_inj' h.1).2.symm⟩),
            add_zero]
    have hinner_eval : ∀ l' b' c',
        MvPolynomial.eval (0 : Fin (3 + 3 * Nc) → ℂ)
          (pderiv (aCoord Nc 0 b) (pderiv (aCoord Nc 1 c) (((G.f a b' c' : ℝ) : ℂ) •
            ((X (aCoord Nc j b') : YmMomContPoly Nc) * X (aCoord Nc l' c'))))) =
        if (j = 0 ∧ b' = b ∧ l' = 1 ∧ c' = c) ∨ (j = 1 ∧ b' = c ∧ l' = 0 ∧ c' = b) then
          ((G.f a b' c' : ℝ) : ℂ) else 0 := by
      intro l' b' c'
      rw [smul_eq_C_mul, pderiv_C_mul, pderiv_C_mul, map_mul, eval_C, hinner]
      split_ifs <;> simp
    rw [map_sum, map_sum, map_sum]
    have hj_term : ∀ l' : Fin 3,
        MvPolynomial.eval (0 : Fin (3 + 3 * Nc) → ℂ)
          (pderiv (aCoord Nc 0 b) (pderiv (aCoord Nc 1 c) (((levi 2 j l' : ℝ) : ℂ) •
            ∑ b' : Fin Nc, ∑ c' : Fin Nc, ((G.f a b' c' : ℝ) : ℂ) •
              ((X (aCoord Nc j b') : YmMomContPoly Nc) * X (aCoord Nc l' c'))))) =
        ((levi 2 j l' : ℝ) : ℂ) * ∑ b' : Fin Nc, ∑ c' : Fin Nc,
          if (j = 0 ∧ b' = b ∧ l' = 1 ∧ c' = c) ∨ (j = 1 ∧ b' = c ∧ l' = 0 ∧ c' = b) then
            ((G.f a b' c' : ℝ) : ℂ) else 0 := by
      intro l'
      rw [smul_eq_C_mul, pderiv_C_mul, pderiv_C_mul, map_mul, eval_C, map_sum, map_sum, map_sum]
      congr 1
      refine Finset.sum_congr rfl fun b' _ => ?_
      rw [map_sum, map_sum, map_sum]
      exact Finset.sum_congr rfl fun c' _ => hinner_eval l' b' c'
    rw [Finset.sum_congr rfl fun l' _ => hj_term l']
    rw [Fin.sum_univ_three]
    have hsum_pair : ∀ x0 y0 : Fin Nc,
        (∑ x : Fin Nc, ∑ y : Fin Nc,
          if x = x0 ∧ y = y0 then ((G.f a x y : ℝ) : ℂ) else 0) = ((G.f a x0 y0 : ℝ) : ℂ) := by
      intro x0 y0
      rw [Finset.sum_eq_single x0]
      · rw [Finset.sum_eq_single y0]
        · simp
        · intro y _ hy; simp [hy]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · intro x _ hx; exact Finset.sum_eq_zero fun y _ => by simp [hx]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    fin_cases j <;> simp [levi, hsum_pair]
  rw [Finset.sum_congr rfl fun j _ => hj_eq j, Fin.sum_univ_three]
  simp only [↓reduceIte, Fin.reduceEq, add_zero]
  push_cast; ring

set_option maxHeartbeats 1000000 in
/-- **Local-vs-global `SU(N)` boundary on decoupled `(k, A)`**:
for `g ≠ 0` and any non-abelian gauge algebra (`∃ a b c, G.f a b c ≠ G.f a c b`), the non-covariant
abelian local Gauss shift `ymMomContAbelianGaussPoly Nc b` does **not** commute with
`ymMomContHamPoly G g`. -/
theorem ymMomCont_local_shift_not_comm_of_nonabelian {Nc : ℕ} (G : GaugeAlgebra Nc)
    {g : ℝ} (hg : g ≠ 0) {a b c : Fin Nc} (hfabc : G.f a b c ≠ G.f a c b) :
    ymMomContAbelianGaussPoly Nc b * ymMomContHamPoly G g ≠
      ymMomContHamPoly G g * ymMomContAbelianGaussPoly Nc b := by
  intro heq
  let u := aCoord Nc 0 b
  let v := aCoord Nc 1 c
  have hQ_eq : ymMomContHamPoly G g - ymMomContHamPoly G 0 =
      ((1 / 2 : ℝ) : ℂ) •
        ∑ q : Fin 3 × Fin Nc,
          (YangMillsHermite.mulOp (YangMillsMomCont.commForm Nc g G.f q.1 q.2) :
              Module.End ℂ (YmMomContPoly Nc)) *
            YangMillsHermite.mulOp (YangMillsMomCont.commForm Nc g G.f q.1 q.2) := by
    have hcomm0 : ∀ q : Fin 3 × Fin Nc,
        YangMillsMomCont.commForm Nc 0 G.f q.1 q.2 = (0 : YmMomContPoly Nc) := by
      intro q; unfold YangMillsMomCont.commForm; simp
    have hZ : (YangMillsHermite.mulOp (0 : YmMomContPoly Nc) : Module.End ℂ (YmMomContPoly Nc)) = 0 := by
      ext f; simp [YangMillsHermite.mulOp_apply]
    simp only [ymMomContHamPoly, hcomm0, hZ, mul_zero, Finset.sum_const_zero, add_zero, smul_add]
    abel
  have hcomm_diff :
      ymMomContAbelianGaussPoly Nc b * (ymMomContHamPoly G g - ymMomContHamPoly G 0) =
        (ymMomContHamPoly G g - ymMomContHamPoly G 0) * ymMomContAbelianGaussPoly Nc b := by
    rw [mul_sub, sub_mul, heq, ymMomCont_abelian_local_gauss_comm]
  have hcomm_Q : ymMomContAbelianGaussPoly Nc b *
        YangMillsHermite.mulOp (∑ q : Fin 3 × Fin Nc,
          YangMillsMomCont.commForm Nc g G.f q.1 q.2 * YangMillsMomCont.commForm Nc g G.f q.1 q.2) =
      YangMillsHermite.mulOp (∑ q : Fin 3 × Fin Nc,
          YangMillsMomCont.commForm Nc g G.f q.1 q.2 * YangMillsMomCont.commForm Nc g G.f q.1 q.2) *
        ymMomContAbelianGaussPoly Nc b := by
    have hsum_mul : (∑ q : Fin 3 × Fin Nc,
          (YangMillsHermite.mulOp (YangMillsMomCont.commForm Nc g G.f q.1 q.2) :
              Module.End ℂ (YmMomContPoly Nc)) *
            YangMillsHermite.mulOp (YangMillsMomCont.commForm Nc g G.f q.1 q.2)) =
        YangMillsHermite.mulOp (∑ q : Fin 3 × Fin Nc,
          YangMillsMomCont.commForm Nc g G.f q.1 q.2 * YangMillsMomCont.commForm Nc g G.f q.1 q.2) := by
      ext f
      simp [LinearMap.sum_apply, Module.End.mul_apply, YangMillsHermite.mulOp_apply,
        Finset.sum_mul, mul_assoc]
    rw [← hsum_mul]
    have h12 := hcomm_diff
    rw [hQ_eq, mul_smul_comm, smul_mul_assoc] at h12
    have hc : ((1 / 2 : ℝ) : ℂ) ≠ 0 := by norm_num
    exact smul_right_injective _ hc h12
  let Q : YmMomContPoly Nc := ∑ q : Fin 3 × Fin Nc,
    YangMillsMomCont.commForm Nc g G.f q.1 q.2 * YangMillsMomCont.commForm Nc g G.f q.1 q.2
  have hQ_eval := congrArg (fun M : Module.End ℂ (YmMomContPoly Nc) => M 1) hcomm_Q
  have hdiff_one : (ymMomContAbelianGaussPoly Nc b * YangMillsHermite.mulOp Q -
      YangMillsHermite.mulOp Q * ymMomContAbelianGaussPoly Nc b) 1 =
      (-Complex.I) • ∑ i : Fin 3, X (kCoord Nc i) * pderiv (aCoord Nc i b) Q := by
    simp only [LinearMap.sub_apply, Module.End.mul_apply, YangMillsHermite.mulOp_apply, mul_one,
      ymMomContAbelianGaussPoly, LinearMap.sum_apply]
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hApply : ∀ (r : Fin (3 + 3 * Nc)) (q : MvPolynomial (Fin (3 + 3 * Nc)) ℂ),
        YangMillsHermite.momOp r q =
          (-Complex.I) • (pderiv r q - ((1 / 2 : ℝ) : ℂ) • (X r * q)) := fun _ _ => rfl
    have hp1 : pderiv (aCoord Nc i b) (1 : YmMomContPoly Nc) = 0 := by
      rw [show (1 : YmMomContPoly Nc) = C 1 from (map_one C).symm, pderiv_C]
    simp only [hApply, hp1, zero_sub, smul_neg, mul_neg, smul_eq_C_mul]
    ring
  have hzero_poly : ∑ i : Fin 3, X (kCoord Nc i) * pderiv (aCoord Nc i b) Q = 0 := by
    have h1 : (ymMomContAbelianGaussPoly Nc b * YangMillsHermite.mulOp Q -
        YangMillsHermite.mulOp Q * ymMomContAbelianGaussPoly Nc b) 1 = 0 :=
      sub_eq_zero.mpr hQ_eval
    rw [hdiff_one] at h1
    exact smul_right_injective (YmMomContPoly Nc) (neg_ne_zero.mpr Complex.I_ne_zero)
      (by simpa using h1)
  have hkill_k0 : ∀ i : Fin 3, pderiv (kCoord Nc 0) (pderiv (aCoord Nc i b) Q) = 0 := by
    intro i
    simp only [Q, map_sum, pderiv_mul]
    refine Finset.sum_eq_zero fun q _ => ?_
    have hkc : ∀ r : Fin (3 + 3 * Nc), ∀ j' : Fin 3, ∀ a' : Fin Nc,
        pderiv r (YangMillsMomCont.commForm Nc g G.f j' a') = 0 ∨ True := fun _ _ _ => Or.inr trivial
    have hk_comm : ∀ j' : Fin 3, ∀ a' : Fin Nc,
        pderiv (kCoord Nc 0) (YangMillsMomCont.commForm Nc g G.f j' a') = 0 := by
      intro j' a'
      unfold YangMillsMomCont.commForm
      rw [smul_eq_C_mul, pderiv_C_mul, map_sum]
      refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun j'' _ => ?_)
      rw [map_sum]
      refine Finset.sum_eq_zero fun l'' _ => ?_
      rw [smul_eq_C_mul, pderiv_C_mul, map_sum]
      refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun b' _ => ?_)
      rw [map_sum]
      refine Finset.sum_eq_zero fun c' _ => ?_
      rw [smul_eq_C_mul, pderiv_C_mul]
      refine mul_eq_zero_of_right _ ?_
      rw [pderiv_mul, pderiv_X_of_ne (kCoord_ne_aCoord' Nc 0 j'' b').symm,
        pderiv_X_of_ne (kCoord_ne_aCoord' Nc 0 l'' c').symm, zero_mul, mul_zero, add_zero]
    simp only [map_add, pderiv_mul, pderiv_pderiv (kCoord Nc 0), hk_comm, map_zero,
      zero_mul, mul_zero, add_zero]
  have htest := congrArg (fun Z : YmMomContPoly Nc =>
    MvPolynomial.eval (0 : Fin (3 + 3 * Nc) → ℂ)
      (pderiv v (pderiv v (pderiv u (pderiv (kCoord Nc 0) Z))))) hzero_poly
  have hLHS : MvPolynomial.eval (0 : Fin (3 + 3 * Nc) → ℂ)
      (pderiv v (pderiv v (pderiv u (pderiv (kCoord Nc 0)
        (∑ i : Fin 3, X (kCoord Nc i) * pderiv (aCoord Nc i b) Q))))) =
      MvPolynomial.eval (0 : Fin (3 + 3 * Nc) → ℂ) (pderiv u (pderiv v (pderiv v (pderiv u Q)))) := by
    have hk0 : pderiv (kCoord Nc 0) (∑ i : Fin 3, X (kCoord Nc i) * pderiv (aCoord Nc i b) Q) =
        pderiv u Q := by
      rw [map_sum, Finset.sum_eq_single (0 : Fin 3)]
      · rw [pderiv_mul, pderiv_X_self, one_mul, hkill_k0 0, mul_zero, add_zero]
      · intro i _ hi
        rw [pderiv_mul, pderiv_X_of_ne (fun he => hi (by
          have := finSumFinEquiv.injective he; exact Sum.inl.inj this)),
          zero_mul, zero_add, hkill_k0 i, mul_zero]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    rw [hk0, pderiv_pderiv v u, pderiv_pderiv v u]
  dsimp only at htest
  rw [map_zero, map_zero, map_zero, map_zero, map_zero] at htest
  rw [hLHS] at htest
  have hQ_sum : MvPolynomial.eval (0 : Fin (3 + 3 * Nc) → ℂ)
      (pderiv u (pderiv v (pderiv v (pderiv u Q)))) =
      ∑ q : Fin 3 × Fin Nc, 4 * (MvPolynomial.eval (0 : Fin (3 + 3 * Nc) → ℂ)
        (pderiv u (pderiv v (YangMillsMomCont.commForm Nc g G.f q.1 q.2)))) ^ 2 := by
    simp only [Q, map_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    have hprops := commForm_deg2_props g G.f q.1 q.2 u
    have hpropsv := commForm_deg2_props g G.f q.1 q.2 v
    exact pderiv_u_v_v_u_sq _ u v hprops.1 hprops.2.1 hpropsv.2.1 hprops.2.2
  rw [hQ_sum] at htest
  have hre : ∀ q : Fin 3 × Fin Nc, ∃ r : ℝ,
      MvPolynomial.eval (0 : Fin (3 + 3 * Nc) → ℂ)
        (pderiv u (pderiv v (YangMillsMomCont.commForm Nc g G.f q.1 q.2))) = (r : ℂ) :=
    fun q => commForm_is_real g G.f q.1 q.2 u v
  choose rf hrf using hre
  have hreal_sq : (∑ q : Fin 3 × Fin Nc, 4 * (rf q) ^ 2 : ℝ) = 0 := by
    have hC : ((∑ q : Fin 3 × Fin Nc, 4 * (rf q) ^ 2 : ℝ) : ℂ) = 0 := by
      rw [← htest]
      push_cast
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [hrf q]
    exact Complex.ofReal_injective hC
  have hnonneg : ∀ q : Fin 3 × Fin Nc, q ∈ Finset.univ → 0 ≤ 4 * (rf q) ^ 2 :=
    fun q _ => mul_nonneg (by norm_num) (sq_nonneg _)
  have hzero_q := Finset.sum_eq_zero_iff_of_nonneg hnonneg |>.mp hreal_sq (2, a) (Finset.mem_univ _)
  have hrf0 : rf (2, a) = 0 := by nlinarith [sq_nonneg (rf (2, a))]
  have h2a := hrf (2, a)
  rw [hrf0, Complex.ofReal_zero] at h2a
  have h2a' : ((g / 2 * (G.f a b c - G.f a c b) : ℝ) : ℂ) = 0 :=
    (eval_zero_pderiv_0b_1c_comm2 g G a b c).symm.trans h2a
  have hprod0 := Complex.ofReal_injective h2a'
  have hdiff0 : G.f a b c - G.f a c b = 0 := by
    rcases mul_eq_zero.mp hprod0 with hhalf | hd
    · exact absurd (by linarith : g = 0) hg
    · exact hd
  exact hfabc (sub_eq_zero.mp hdiff0)

set_option maxHeartbeats 800000 in
/-- **Instantiation of the local-vs-global boundary to `suNGaugeAlgebra N hN` (`N ≥ 2`)**. -/
theorem suNMomCont_local_shift_not_comm (N : ℕ) (hN : 2 ≤ N) {g : ℝ} (hg : g ≠ 0) :
    let G := suNGaugeAlgebra N hN
    ∃ b : Fin (N ^ 2 - 1),
      ymMomContAbelianGaussPoly (N ^ 2 - 1) b * ymMomContHamPoly G g ≠
        ymMomContHamPoly G g * ymMomContAbelianGaussPoly (N ^ 2 - 1) b := by
  obtain ⟨a, b, c, hfabc⟩ := suNFabc_nonabelian N hN
  exact ⟨b, @ymMomCont_local_shift_not_comm_of_nonabelian (N ^ 2 - 1) (suNGaugeAlgebra N hN)
    g hg a b c hfabc⟩

end
end BookProof.YangMillsSUNFlow

