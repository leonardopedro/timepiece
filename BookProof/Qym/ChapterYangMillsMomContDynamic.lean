import BookProof.Qym.ChapterYangMillsMomContPerturbation
import BookProof.Phi4.ChapterScalarWindows
import BookProof.Sirk.ChapterSirkEndToEnd

/-!
# Continuous-momentum Yang–Mills dynamic operations (`Y16c` start)

This module begins the port of `ChapterYangMillsDynamicOps` from the
`99`-coordinate jet core to the continuous-momentum model `ymMomContModel` on
`L²(ℝ³_k × ℝ^{3 Nc}_A)`.  The first ported operation is inner time reversal:
complex conjugation fixes the real-coefficient model, so the Stone flow of any
self-adjoint extension satisfies `e^{-itT} = conj ∘ e^{+itT} ∘ conj`.

Only this proved unitarity/time-reversal piece is claimed here.  The rest of
the `Y16c` port (windows, Hermite cutoff rates, SIRK restart accumulation) remains
open.
-/

namespace BookProof.YangMillsMomContDynamic

open BookProof.Phi4 BookProof.Phi4.Model
open BookProof.HermiteProductCore BookProof.HermiteGalerkin BookProof.HermiteProductBasis
open BookProof.DegreeEnumeration
open BookProof.EsaClosure BookProof.ChapterStoneResolvent BookProof.StoneBridge
open BookProof.YangMillsHermite BookProof.YangMillsNonAbelianEsa
open BookProof.YangMillsMomCont BookProof.YangMillsMomContPerturbation
open BookProof.ChapterSirkEndToEnd BookProof.BrstUnboundedLeakage
open MvPolynomial
open scoped InnerProductSpace
open intervalIntegral Complex Filter Topology

noncomputable section

/-- Finite total-Mehler-degree occupation window for the continuous-momentum model. -/
def ymMomContWindow (Nc : ℕ) (n : ℕ) :
    Submodule ℂ (L2d (3 + 3 * Nc)) :=
  Model.window (d := 3 + 3 * Nc) (by omega) n

/-- The bounded finite-window Hamiltonian on `ymMomContWindow`. -/
def ymMomContWindowHam (Nc : ℕ) (g : ℝ) (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ)
    (T : UnboundedSelfAdjoint (L2d (3 + 3 * Nc)))
    (hext : IsSelfAdjointExtension (ymMomContModel Nc g fabc).innerHam T.op)
    (n : ℕ) :=
  Model.windowHam (M := ymMomContModel Nc g fabc) (hd := by omega) (T := T) hext n

/-- Finite-window shifted resolvents and Stone flows converge to the continuous-momentum
inner extension: at every nonzero imaginary shift and uniformly on compact time intervals. -/
theorem ymMomCont_window_solve_convergence (Nc : ℕ) (g : ℝ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ)
    (T : UnboundedSelfAdjoint (L2d (3 + 3 * Nc)))
    (hext : IsSelfAdjointExtension (ymMomContModel Nc g fabc).innerHam T.op) :
    (∀ (l : ℝ), l ≠ 0 → ∀ x : L2d (3 + 3 * Nc),
      Tendsto (fun n => (ymMomContWindowHam Nc g fabc T hext n).resCLM l x)
        atTop (𝓝 (T.resCLM l x))) ∧
    ∀ (x : L2d (3 + 3 * Nc)) (t : ℝ), 0 ≤ t →
      TendstoUniformlyOn (fun n s => (ymMomContWindowHam Nc g fabc T hext n).stoneU s x)
        (fun s => T.stoneU s x) atTop (Set.Icc (-t) t) := by
  simpa only [ymMomContWindowHam] using
    BookProof.Phi4.Model.window_solve_convergence (M := ymMomContModel Nc g fabc)
      (hd := by omega) (T := T) hext

lemma totalDegree_X_mul_X_le_two {d : ℕ} (i j : Fin d) :
    (X i * X j : MvPolynomial (Fin d) ℂ).totalDegree ≤ 2 := by
  calc (X i * X j : MvPolynomial (Fin d) ℂ).totalDegree
      ≤ (X i).totalDegree + (X j).totalDegree := totalDegree_mul _ _
    _ = 2 := by rw [totalDegree_X, totalDegree_X]

lemma totalDegree_crossForm_le_two (Nc : ℕ) (i : Fin 3) (a : Fin Nc) :
    (crossForm Nc i a).totalDegree ≤ 2 := by
  unfold crossForm
  refine (totalDegree_finset_sum _ _).trans ?_
  refine Finset.sup_le fun j _ => ?_
  refine (totalDegree_finset_sum _ _).trans ?_
  refine Finset.sup_le fun l _ => ?_
  exact (totalDegree_smul_le _ _).trans (totalDegree_X_mul_X_le_two _ _)

lemma totalDegree_commForm_le_two (Nc : ℕ) (g : ℝ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) (i : Fin 3) (a : Fin Nc) :
    (commForm Nc g fabc i a).totalDegree ≤ 2 := by
  unfold commForm
  refine (totalDegree_smul_le _ _).trans ?_
  refine (totalDegree_finset_sum _ _).trans ?_
  refine Finset.sup_le fun j _ => ?_
  refine (totalDegree_finset_sum _ _).trans ?_
  refine Finset.sup_le fun l _ => ?_
  refine (totalDegree_smul_le _ _).trans ?_
  refine (totalDegree_finset_sum _ _).trans ?_
  refine Finset.sup_le fun b _ => ?_
  refine (totalDegree_finset_sum _ _).trans ?_
  refine Finset.sup_le fun c _ => ?_
  exact (totalDegree_smul_le _ _).trans (totalDegree_X_mul_X_le_two _ _)

lemma totalDegree_form_ymMomContModel_le_two (Nc : ℕ) (g : ℝ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) (j : Fin (3 * Nc + 3 * Nc)) :
    ((ymMomContModel Nc g fabc).form j).totalDegree ≤ 2 := by
  change (formOf Nc g fabc j).totalDegree ≤ 2
  unfold formOf
  cases h : finSumFinEquiv.symm j with
  | inl q =>
      exact totalDegree_crossForm_le_two Nc _ _
  | inr q =>
      exact totalDegree_commForm_le_two Nc g fabc _ _

set_option maxHeartbeats 800000 in
-- sums over the finite momentum and quartic form indices
lemma totalDegree_innerHam_ymMomCont_poly_le (Nc : ℕ) (g : ℝ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) (q : MvPolynomial (Fin (3 + 3 * Nc)) ℂ) :
    ∃ r : MvPolynomial (Fin (3 + 3 * Nc)) ℂ,
      (ymMomContModel Nc g fabc).innerHam ⟨pgLp q, pgLp_mem_core q⟩ = pgLp r ∧
        r.totalDegree ≤ q.totalDegree + 4 := by
  let M := ymMomContModel Nc g fabc
  refine ⟨((1 / 2 : ℝ) : ℂ) •
      ((∑ i : Fin (3 * Nc), momOp (M.momentum i) (momOp (M.momentum i) q)) +
        ∑ j : Fin (3 * Nc + 3 * Nc), M.form j * (M.form j * q)), ?_, ?_⟩
  · exact M.innerHam_pgLp q
  · refine (totalDegree_smul_le _ _).trans ?_
    refine (totalDegree_add _ _).trans (max_le ?_ ?_)
    · refine (totalDegree_finset_sum _ _).trans ?_
      refine Finset.sup_le fun i _ => ?_
      dsimp only
      calc (momOp (M.momentum i) (momOp (M.momentum i) q)).totalDegree
          ≤ q.totalDegree + 2 := totalDegree_momOp_sq_le _ q
        _ ≤ q.totalDegree + 4 := by omega
    · refine (totalDegree_finset_sum _ _).trans ?_
      refine Finset.sup_le fun j _ => ?_
      calc (M.form j * (M.form j * q)).totalDegree
          ≤ (M.form j).totalDegree + (M.form j * q).totalDegree := totalDegree_mul _ _
        _ ≤ 2 + ((M.form j).totalDegree + q.totalDegree) := by
            exact Nat.add_le_add (totalDegree_form_ymMomContModel_le_two Nc g fabc j)
              (totalDegree_mul _ _)
        _ ≤ 2 + (2 + q.totalDegree) := by
            exact Nat.add_le_add_left (Nat.add_le_add_right
              (totalDegree_form_ymMomContModel_le_two Nc g fabc j) _) 2
        _ ≤ q.totalDegree + 4 := by omega

lemma ymMomCont_polyWindow_le_core (Nc C : ℕ) :
    polyWindow (3 + 3 * Nc) C ≤ polyGaussCore (d := 3 + 3 * Nc) := by
  rw [polyWindow]
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨⟨s, _⟩, rfl⟩
  exact pgLp_mem_core _

lemma ymMomCont_polyWindow_le_domain (Nc : ℕ) (g : ℝ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ)
    (T : UnboundedSelfAdjoint (L2d (3 + 3 * Nc)))
    (hext : IsSelfAdjointExtension (ymMomContModel Nc g fabc).innerHam T.op)
    (C : ℕ) : polyWindow (3 + 3 * Nc) C ≤ T.domain := by
  intro x hx
  obtain ⟨h, _⟩ := hext.1 ⟨x, ymMomCont_polyWindow_le_core Nc C hx⟩
  exact h

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
-- span induction through the polynomial window and the extension identity
theorem ymMomCont_window_boundary_band_bound (Nc : ℕ) (g : ℝ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ)
    (T : UnboundedSelfAdjoint (L2d (3 + 3 * Nc)))
    (hext : IsSelfAdjointExtension (ymMomContModel Nc g fabc).innerHam T.op)
    (C : ℕ) (hC : 4 ≤ C) :
    ∀ x (hx : x ∈ polyWindow (3 + 3 * Nc) (C - 4)),
      T.op ⟨x, ymMomCont_polyWindow_le_domain Nc g fabc T hext (C - 4) hx⟩ ∈
        polyWindow (3 + 3 * Nc) C := by
  intro x hx
  let opAt : ∀ (z : L2d (3 + 3 * Nc)),
      z ∈ polyWindow (3 + 3 * Nc) (C - 4) → L2d (3 + 3 * Nc) :=
    fun z hz => T.op ⟨z, ymMomCont_polyWindow_le_domain Nc g fabc T hext (C - 4) hz⟩
  have hzero : ∀ Hy : (0 : L2d (3 + 3 * Nc)) ∈ polyWindow (3 + 3 * Nc) (C - 4),
      opAt 0 Hy ∈ polyWindow (3 + 3 * Nc) C := by
    intro Hy
    have h0 : opAt 0 Hy = 0 := by
      simp only [opAt]
      have hz : (⟨0, ymMomCont_polyWindow_le_domain Nc g fabc T hext (C - 4) Hy⟩ :
          T.domain) = 0 := Subtype.ext rfl
      rw [hz]
      exact T.op.map_zero
    rw [h0]
    exact (polyWindow (3 + 3 * Nc) C).zero_mem
  have hspan : ∀ z (hz : z ∈ polyWindow (3 + 3 * Nc) (C - 4)),
      opAt z hz ∈ polyWindow (3 + 3 * Nc) C := by
    intro z hz
    change z ∈ Submodule.span ℂ (Set.range
      (fun s : {s : Fin (3 + 3 * Nc) →₀ ℕ // totalDeg s ≤ C - 4} =>
        pgLp (MvPolynomial.monomial s.1 1))) at hz
    refine Submodule.span_induction
      (s := Set.range (fun s : {s : Fin (3 + 3 * Nc) →₀ ℕ // totalDeg s ≤ C - 4} =>
        pgLp (MvPolynomial.monomial s.1 1)))
      (p := fun y hy => opAt y hy ∈ polyWindow (3 + 3 * Nc) C) ?_ ?_ ?_ ?_ hz
    · rintro y ⟨⟨s, hs⟩, rfl⟩
      set q : MvPolynomial (Fin (3 + 3 * Nc)) ℂ := MvPolynomial.monomial s 1 with hq
      have hqdeg : q.totalDegree ≤ C - 4 := by
        rw [hq, totalDegree_monomial _ one_ne_zero]
        have hsum_eq : s.sum (fun _ e => e) = ∑ i, s i := by
          rw [Finsupp.sum_fintype]
          simp
        rw [hsum_eq, ← totalDeg_eq_sum]
        exact hs
      have hqcore : pgLp q ∈ polyGaussCore (d := 3 + 3 * Nc) := pgLp_mem_core q
      obtain ⟨r, hr_eq, hr_deg⟩ :=
        totalDegree_innerHam_ymMomCont_poly_le Nc g fabc q
      have hop : opAt (pgLp q) (Submodule.subset_span ⟨⟨s, hs⟩, rfl⟩) = pgLp r := by
        simp only [opAt]
        obtain ⟨h, hval⟩ :=
          hext.1 ⟨pgLp q, hqcore⟩
        have hsub : (⟨pgLp q, ymMomCont_polyWindow_le_domain Nc g fabc T hext
              (C - 4) (Submodule.subset_span ⟨⟨s, hs⟩, rfl⟩)⟩ : T.domain) =
            ⟨pgLp q, h⟩ := by
          apply Subtype.ext
          rfl
        rw [hsub, hval]
        exact hr_eq
      rw [hop]
      exact pgLp_mem_polyWindow (hr_deg.trans (by omega))
    · exact hzero (polyWindow (3 + 3 * Nc) (C - 4)).zero_mem
    · intro a b ha hb hpa hpb
      have hsum : opAt (a + b) (Submodule.add_mem _ ha hb) =
          opAt a ha + opAt b hb := by
        simp only [opAt]
        have hsub : (⟨a + b,
              ymMomCont_polyWindow_le_domain Nc g fabc T hext (C - 4)
                (Submodule.add_mem _ ha hb)⟩ : T.domain) =
            (⟨a, ymMomCont_polyWindow_le_domain Nc g fabc T hext (C - 4) ha⟩ :
              T.domain) +
            (⟨b, ymMomCont_polyWindow_le_domain Nc g fabc T hext (C - 4) hb⟩ :
              T.domain) := by
          apply Subtype.ext
          rfl
        rw [hsub]
        exact T.op.map_add _ _
      rw [hsum]
      exact Submodule.add_mem _ hpa hpb
    · intro c a ha hpa
      have hsmul : opAt (c • a) (Submodule.smul_mem _ c ha) = c • opAt a ha := by
        simp only [opAt]
        have hsub : (⟨c • a,
              ymMomCont_polyWindow_le_domain Nc g fabc T hext (C - 4)
                (Submodule.smul_mem _ c ha)⟩ : T.domain) =
            c • (⟨a, ymMomCont_polyWindow_le_domain Nc g fabc T hext (C - 4) ha⟩ :
              T.domain) := by
          apply Subtype.ext
          rfl
        rw [hsub]
        exact T.op.map_smul _ _
      rw [hsmul]
      exact Submodule.smul_mem _ c hpa
  exact hspan x hx

/-- The isometric embedding of the degree-`C` polynomial window into
`L²(ℝ³_k × ℝ^{3 Nc}_A)`. -/
noncomputable def ymMomContWindowV (Nc C : ℕ) :
    polyWindow (3 + 3 * Nc) C →L[ℂ] L2d (3 + 3 * Nc) :=
  (polyWindow (3 + 3 * Nc) C).subtypeL

@[simp] theorem ymMomContWindowV_apply (Nc C : ℕ)
    (x : polyWindow (3 + 3 * Nc) C) :
    ymMomContWindowV Nc C x = (x : L2d (3 + 3 * Nc)) := rfl

theorem ymMomContWindowV_norm (Nc C : ℕ) (x : polyWindow (3 + 3 * Nc) C) :
    ‖ymMomContWindowV Nc C x‖ = ‖x‖ := rfl

set_option maxHeartbeats 1000000 in
-- unfolding the L² subtype embedding and its adjoint needs extra elaboration beats
theorem ymMomContWindowV_adjoint_comp_self (Nc C : ℕ) :
    (ymMomContWindowV Nc C).adjoint.comp (ymMomContWindowV Nc C) =
      ContinuousLinearMap.id ℂ (polyWindow (3 + 3 * Nc) C) := by
  apply ContinuousLinearMap.ext
  intro x
  change ((ymMomContWindowV Nc C).adjoint.comp (ymMomContWindowV Nc C)) x =
    (ContinuousLinearMap.id ℂ (polyWindow (3 + 3 * Nc) C)) x
  change (ymMomContWindowV Nc C).adjoint (ymMomContWindowV Nc C x) = x
  change ((polyWindow (3 + 3 * Nc) C).subtypeL.adjoint)
    ((polyWindow (3 + 3 * Nc) C).subtypeL x) = x
  rw [Submodule.adjoint_subtypeL]
  exact Submodule.orthogonalProjection_mem_subspace_eq_self x

/-- The SIRK reconstruction of the continuous-momentum window embedding is the
window projection. -/
theorem ymMomContWindowV_sirkReconstruction (Nc C : ℕ) :
    sirkReconstruction (ymMomContWindowV Nc C) = projOp (polyWindow (3 + 3 * Nc) C) := by
  ext x
  simp [sirkReconstruction, projOp, ymMomContWindowV, Submodule.adjoint_subtypeL]

/-- The SIRK complement of the window embedding is `1 - projOp`. -/
theorem ymMomContWindowV_sirkComplement (Nc C : ℕ) :
    sirkComplement (ymMomContWindowV Nc C) =
      1 - projOp (polyWindow (3 + 3 * Nc) C) := by
  simp [sirkComplement, ymMomContWindowV_sirkReconstruction]

/-- The continuous-momentum discarded boundary block is the SIRK off-block form. -/
theorem ymMomCont_window_truncDefect_eq_sirk_block (Nc : ℕ) (g : ℝ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ)
    (T : UnboundedSelfAdjoint (L2d (3 + 3 * Nc)))
    (hext : IsSelfAdjointExtension (ymMomContModel Nc g fabc).innerHam T.op)
    (C : ℕ) :
    truncDefect T (polyWindow (3 + 3 * Nc) C)
        (ymMomCont_polyWindow_le_domain Nc g fabc T hext C) =
      (sirkComplement (ymMomContWindowV Nc C)).comp
        (opProj T (polyWindow (3 + 3 * Nc) C)
          (ymMomCont_polyWindow_le_domain Nc g fabc T hext C)) := by
  rw [truncDefect, ymMomContWindowV_sirkComplement]

set_option maxHeartbeats 2000000 in
-- unfolding the finite-window truncation defect needs extra elaboration beats
theorem ymMomCont_window_polyWindow_truncDefect_eq_zero (Nc : ℕ) (g : ℝ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ)
    (T : UnboundedSelfAdjoint (L2d (3 + 3 * Nc)))
    (hext : IsSelfAdjointExtension (ymMomContModel Nc g fabc).innerHam T.op)
    (C : ℕ) (hC : 4 ≤ C) :
    ∀ x, x ∈ polyWindow (3 + 3 * Nc) (C - 4) →
      truncDefect T (polyWindow (3 + 3 * Nc) C)
        (ymMomCont_polyWindow_le_domain Nc g fabc T hext C) x = 0 := by
  intro x hx
  set V := polyWindow (3 + 3 * Nc) C with hVdef
  have hV : V ≤ T.domain := ymMomCont_polyWindow_le_domain Nc g fabc T hext C
  have hxV : x ∈ V := polyWindow_mono (by omega : C - 4 ≤ C) hx
  have hlow := ymMomCont_window_boundary_band_bound Nc g fabc T hext C hC x hx
  have hop : opProj T V hV x = T.op ⟨x, hV hxV⟩ :=
    opProj_apply_of_mem T V hV hxV
  have hsub : (⟨x, hV hxV⟩ : T.domain) =
      ⟨x, ymMomCont_polyWindow_le_domain Nc g fabc T hext (C - 4) hx⟩ := Subtype.ext rfl
  have hmemT : T.op ⟨x, hV hxV⟩ ∈ V := by
    rw [hsub]
    exact hlow
  have hproj : projOp V (T.op ⟨x, hV hxV⟩) = T.op ⟨x, hV hxV⟩ :=
    projOp_eq_self_of_mem V hmemT
  change truncDefect T V hV x = 0
  rw [truncDefect]
  simp only [ContinuousLinearMap.comp_apply]
  rw [hop]
  change T.op ⟨x, hV hxV⟩ - projOp V (T.op ⟨x, hV hxV⟩) = 0
  rw [hproj, sub_self]

theorem ymMomCont_window_truncGen_apply_of_low (Nc : ℕ) (g : ℝ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ)
    (T : UnboundedSelfAdjoint (L2d (3 + 3 * Nc)))
    (hext : IsSelfAdjointExtension (ymMomContModel Nc g fabc).innerHam T.op)
    (C : ℕ) (hC : 4 ≤ C) {x : L2d (3 + 3 * Nc)}
    (hx : x ∈ polyWindow (3 + 3 * Nc) (C - 4)) :
    truncGen T (polyWindow (3 + 3 * Nc) C)
        (ymMomCont_polyWindow_le_domain Nc g fabc T hext C) x =
      T.op ⟨x, ymMomCont_polyWindow_le_domain Nc g fabc T hext C
          (polyWindow_mono (by omega : C - 4 ≤ C) hx)⟩ := by
  set V := polyWindow (3 + 3 * Nc) C with hVdef
  have hV : V ≤ T.domain := ymMomCont_polyWindow_le_domain Nc g fabc T hext C
  have hxV : x ∈ V := polyWindow_mono (by omega : C - 4 ≤ C) hx
  have hdef := ymMomCont_window_polyWindow_truncDefect_eq_zero Nc g fabc T hext C hC x hx
  have hproj : projOp V (opProj T V hV x) = opProj T V hV x := by
    have hzero : (1 - projOp V) (opProj T V hV x) = 0 := hdef
    rw [ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply] at hzero
    exact (sub_eq_zero.mp hzero).symm
  calc truncGen T V hV x = projOp V (opProj T V hV x) := rfl
    _ = opProj T V hV x := hproj
    _ = T.op ⟨x, hV hxV⟩ := opProj_apply_of_mem T V hV hxV

theorem ymMomCont_window_sirk_coupling_apply_eq_zero (Nc : ℕ) (g : ℝ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ)
    (T : UnboundedSelfAdjoint (L2d (3 + 3 * Nc)))
    (hext : IsSelfAdjointExtension (ymMomContModel Nc g fabc).innerHam T.op)
    (C : ℕ) (hC : 4 ≤ C) {x : L2d (3 + 3 * Nc)}
    (hx : x ∈ polyWindow (3 + 3 * Nc) (C - 4)) :
    (sirkComplement (ymMomContWindowV Nc C))
      (opProj T (polyWindow (3 + 3 * Nc) C)
        (ymMomCont_polyWindow_le_domain Nc g fabc T hext C) x) = 0 := by
  have h : (sirkComplement (ymMomContWindowV Nc C))
      (opProj T (polyWindow (3 + 3 * Nc) C)
        (ymMomCont_polyWindow_le_domain Nc g fabc T hext C) x) =
      truncDefect T (polyWindow (3 + 3 * Nc) C)
        (ymMomCont_polyWindow_le_domain Nc g fabc T hext C) x := by
    change ((sirkComplement (ymMomContWindowV Nc C)).comp
      (opProj T (polyWindow (3 + 3 * Nc) C)
        (ymMomCont_polyWindow_le_domain Nc g fabc T hext C))) x =
      truncDefect T (polyWindow (3 + 3 * Nc) C)
        (ymMomCont_polyWindow_le_domain Nc g fabc T hext C) x
    exact (congrArg (fun S => S x)
      (ymMomCont_window_truncDefect_eq_sirk_block Nc g fabc T hext C)).symm
  exact h.trans (ymMomCont_window_polyWindow_truncDefect_eq_zero Nc g fabc T hext C hC x hx)

theorem ymMomCont_window_opProj_eq_truncGen_add_defect (Nc : ℕ) (g : ℝ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ)
    (T : UnboundedSelfAdjoint (L2d (3 + 3 * Nc)))
    (hext : IsSelfAdjointExtension (ymMomContModel Nc g fabc).innerHam T.op)
    (C : ℕ) :
    opProj T (polyWindow (3 + 3 * Nc) C)
        (ymMomCont_polyWindow_le_domain Nc g fabc T hext C) =
      truncGen T (polyWindow (3 + 3 * Nc) C)
          (ymMomCont_polyWindow_le_domain Nc g fabc T hext C) +
        truncDefect T (polyWindow (3 + 3 * Nc) C)
          (ymMomCont_polyWindow_le_domain Nc g fabc T hext C) := by
  apply ContinuousLinearMap.ext
  intro x
  simp only [BookProof.BrstUnboundedLeakage.truncGen,
    BookProof.BrstUnboundedLeakage.truncDefect, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.one_apply]
  abel

/-- **Time reversal of any rectangular scalar model's inner Stone flow**. -/
theorem model_inner_time_reversal {d k r : ℕ} (M : Model d k r)
    (T : UnboundedSelfAdjoint (L2d d))
    (hext : IsSelfAdjointExtension M.innerHam T.op) (τ : ℝ) :
    T.stoneU τ = conjTimeFlowCLM T τ := by
  symm
  refine eq_stoneU_of_dense_core (polyGaussCore_dense (d := d)) ?_ ?_ τ
  · ext x
    simp [conjTimeFlowCLM_apply]
  · intro x t
    exact conjTimeFlow_hasDerivAt_core (M := M) T hext x t

/-- Real-symmetric seed time reversal for any rectangular scalar model. -/
theorem model_inner_time_reversal_seed {d k r : ℕ} (M : Model d k r)
    (T : UnboundedSelfAdjoint (L2d d))
    (hext : IsSelfAdjointExtension M.innerHam T.op)
    {ψ : L2d d} (hψ : conjL2 d ψ = ψ) (τ : ℝ) :
    T.stoneU (-τ) ψ = conjL2 d (T.stoneU τ ψ) := by
  rw [model_inner_time_reversal M T hext (-τ)]
  simp only [conjTimeFlowCLM_apply, neg_neg]
  rw [hψ]

/-- Signed Duhamel return-amplitude bound for any rectangular scalar model.
This is the generic, unbounded-extension form; no `99`-coordinate specialization
is needed. -/
theorem model_duhamel_signed_amplitude_bound {d k r : ℕ} (M : Model d k r)
    (T : UnboundedSelfAdjoint (L2d d))
    (hext : IsSelfAdjointExtension M.innerHam T.op)
    {ψ : L2d d} (hψ : conjL2 d ψ = ψ)
    {t : ℝ} (ht : 0 ≤ t) {w w' r : ℝ → L2d d}
    (hw_dom : ∀ s ∈ Set.uIcc 0 t, w s ∈ T.domain)
    (hw_deriv : ∀ s ∈ Set.uIcc 0 t, HasDerivAt w (w' s) s)
    (hr_eq : ∀ s (hs : s ∈ Set.uIcc 0 t),
      r s = w' s + Complex.I • T.op ⟨w s, hw_dom s hs⟩)
    (hr_cont : ContinuousOn r (Set.uIcc 0 t)) :
    ‖⟪ψ, T.stoneU t ψ⟫_ℂ - ⟪ψ, w t⟫_ℂ‖ ≤
      ‖ψ - w 0‖ * ‖ψ‖ +
        ‖∫ s in (0 : ℝ)..t, ⟪conjL2 d (w (t - s)), r s⟫_ℂ‖ +
        ∫ s in (0 : ℝ)..t,
          (‖ψ - w 0‖ + ∫ u in (0 : ℝ)..(t - s), ‖r u‖) * ‖r s‖ := by
  have hw_cont : ContinuousOn w (Set.uIcc 0 t) := fun s hs =>
    (hw_deriv s hs).continuousAt.continuousWithinAt
  have hid := duhamel_inner_eq_all T ht hw_dom hw_deriv hr_eq hr_cont ψ
  have hsplit_lhs : ⟪ψ, T.stoneU t ψ⟫_ℂ - ⟪ψ, w t⟫_ℂ =
      ⟪ψ, T.stoneU t (ψ - w 0)⟫_ℂ - (⟪ψ, w t - T.stoneU t (w 0)⟫_ℂ) := by
    rw [map_sub, inner_sub_right, inner_sub_right]
    ring
  rw [hsplit_lhs, hid]
  have hsub_icc : ∀ {s : ℝ}, s ∈ Set.uIcc 0 t →
      Set.uIcc 0 (t - s) ⊆ Set.uIcc 0 t := by
    intro s hs u hu
    rw [Set.uIcc_of_le ht] at hs ⊢
    rw [Set.uIcc_of_le (by linarith [hs.1, hs.2])] at hu
    exact ⟨hu.1, by linarith [hu.2, hs.1]⟩
  let f1 : ℝ → ℂ := fun s => ⟪conjL2 d (w (t - s)), r s⟫_ℂ
  let f2 : ℝ → ℂ := fun s =>
    ⟪conjL2 d (T.stoneU (t - s) ψ - w (t - s)), r s⟫_ℂ
  have hmap_ts : Set.MapsTo (fun s : ℝ => t - s)
      (Set.uIcc 0 t) (Set.uIcc 0 t) := by
    intro s hs
    rw [Set.uIcc_of_le ht] at hs ⊢
    exact ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hw_rev_cont : ContinuousOn (fun s => w (t - s)) (Set.uIcc 0 t) :=
    hw_cont.comp (continuous_const.sub continuous_id).continuousOn hmap_ts
  have hc1 : ContinuousOn f1 (Set.uIcc 0 t) :=
    ((conjL2CLM d).continuous.comp_continuousOn hw_rev_cont).inner hr_cont
  have hU_rev_cont : ContinuousOn (fun s => T.stoneU (t - s) ψ)
      (Set.uIcc 0 t) :=
    (((isStoneFlow_stoneU T).continuous ψ).comp
      (continuous_const.sub continuous_id)).continuousOn
  have hc2 : ContinuousOn f2 (Set.uIcc 0 t) :=
    ((conjL2CLM d).continuous.comp_continuousOn
      (hU_rev_cont.sub hw_rev_cont)).inner hr_cont
  have hfun_eq : (fun s => ⟪T.stoneU (s - t) ψ, r s⟫_ℂ) =
      fun s => f1 s + f2 s := by
    funext s
    have hrev : s - t = -(t - s) := by ring
    rw [hrev, model_inner_time_reversal_seed M T hext hψ (t - s)]
    have hdecomp : T.stoneU (t - s) ψ =
        w (t - s) + (T.stoneU (t - s) ψ - w (t - s)) := by abel
    conv_lhs => rw [hdecomp, conjL2_add, inner_add_left]
  have hint_split : (∫ s in (0 : ℝ)..t, ⟪T.stoneU (s - t) ψ, r s⟫_ℂ) =
      (∫ s in (0 : ℝ)..t, f1 s) + ∫ s in (0 : ℝ)..t, f2 s := by
    rw [hfun_eq, intervalIntegral.integral_add
      hc1.intervalIntegrable hc2.intervalIntegrable]
  have hf2_le : ‖∫ s in (0 : ℝ)..t, f2 s‖ ≤
      ∫ s in (0 : ℝ)..t,
        (‖ψ - w 0‖ + ∫ u in (0 : ℝ)..(t - s), ‖r u‖) * ‖r s‖ := by
    let g : ℝ → ℝ := fun s =>
      (‖ψ - w 0‖ + ∫ u in (0 : ℝ)..(t - s), ‖r u‖) * ‖r s‖
    have hI_cont : ContinuousOn
        (fun x => ∫ u in (0 : ℝ)..x, ‖r u‖) (Set.uIcc 0 t) := by
      have hcont_r : ContinuousOn (fun u => ‖r u‖) (Set.uIcc 0 t) :=
        ContinuousOn.norm hr_cont
      exact intervalIntegral.continuousOn_primitive_interval (a := 0) (b := t)
        hcont_r.integrableOn_uIcc
    have hg_cont : ContinuousOn g (Set.uIcc 0 t) := by
      have hcI : ContinuousOn
          (fun s => ∫ u in (0 : ℝ)..(t - s), ‖r u‖) (Set.uIcc 0 t) :=
        hI_cont.comp (continuous_const.sub continuous_id).continuousOn hmap_ts
      exact (continuousOn_const.add hcI).mul (ContinuousOn.norm hr_cont)
    refine intervalIntegral.norm_integral_le_of_norm_le (μ := MeasureTheory.volume) ht
      (Filter.Eventually.of_forall fun s hs => ?_) hg_cont.intervalIntegrable
    have hts_nonneg : 0 ≤ t - s := by linarith [hs.2]
    have hs_u : s ∈ Set.uIcc 0 t :=
      Set.uIcc_of_le ht ▸ Set.Ioc_subset_Icc_self hs
    have hsub := hsub_icc hs_u
    have herr := duhamel_state_error_bound T hts_nonneg
      (fun u hu => hw_dom u (hsub hu)) (fun u hu => hw_deriv u (hsub hu))
      (fun u hu => hr_eq u (hsub hu)) (hr_cont.mono hsub) ψ
    calc ‖f2 s‖
        ≤ ‖conjL2 d (T.stoneU (t - s) ψ - w (t - s))‖ * ‖r s‖ :=
          norm_inner_le_norm _ _
      _ = ‖T.stoneU (t - s) ψ - w (t - s)‖ * ‖r s‖ := by rw [norm_conjL2]
      _ ≤ (‖ψ - w 0‖ + ∫ u in (0 : ℝ)..(t - s), ‖r u‖) * ‖r s‖ :=
          mul_le_mul_of_nonneg_right herr (norm_nonneg _)
  have hleak : ‖⟪ψ, T.stoneU t (ψ - w 0)⟫_ℂ‖ ≤ ‖ψ - w 0‖ * ‖ψ‖ := by
    calc ‖⟪ψ, T.stoneU t (ψ - w 0)⟫_ℂ‖
        ≤ ‖ψ‖ * ‖T.stoneU t (ψ - w 0)‖ := norm_inner_le_norm _ _
      _ = ‖ψ - w 0‖ * ‖ψ‖ := by rw [T.norm_stoneU_apply, mul_comm]
  calc ‖⟪ψ, T.stoneU t (ψ - w 0)⟫_ℂ -
        ∫ s in (0 : ℝ)..t, ⟪T.stoneU (s - t) ψ, r s⟫_ℂ‖
      ≤ ‖⟪ψ, T.stoneU t (ψ - w 0)⟫_ℂ‖ +
          ‖∫ s in (0 : ℝ)..t, ⟪T.stoneU (s - t) ψ, r s⟫_ℂ‖ :=
        norm_sub_le _ _
    _ ≤ ‖ψ - w 0‖ * ‖ψ‖ +
          (‖∫ s in (0 : ℝ)..t, f1 s‖ + ‖∫ s in (0 : ℝ)..t, f2 s‖) := by
        rw [hint_split]
        exact add_le_add hleak (norm_add_le _ _)
    _ ≤ ‖ψ - w 0‖ * ‖ψ‖ + ‖∫ s in (0 : ℝ)..t, f1 s‖ +
          ∫ s in (0 : ℝ)..t,
            (‖ψ - w 0‖ + ∫ u in (0 : ℝ)..(t - s), ‖r u‖) * ‖r s‖ := by
        linarith [hf2_le]

/-- **Unbounded Duhamel/Dyson remainder bound at coupling order `k`**: if a
curve `w` in `T.domain` has defect `r(s) = w'(s) + i T w(s)` bounded by
`|g|^k * C`, then the exact Stone flow stays within `‖ψ - w 0‖ + |g|^k C t`.
The estimate is conditional only on the residual bound; it removes any bounded
CLM restriction on the perturbation. -/
theorem model_unbounded_dyson_remainder_bound {d k r : ℕ} (M : Model d k r)
    (T : UnboundedSelfAdjoint (L2d d))
    (_hext : IsSelfAdjointExtension M.innerHam T.op) (g : ℝ) {order : ℕ}
    {C t : ℝ} (ht : 0 ≤ t)
    {ψ : L2d d} {w w' r : ℝ → L2d d}
    (hw_dom : ∀ s ∈ Set.uIcc 0 t, w s ∈ T.domain)
    (hw_deriv : ∀ s ∈ Set.uIcc 0 t, HasDerivAt w (w' s) s)
    (hr_eq : ∀ s (hs : s ∈ Set.uIcc 0 t),
      r s = w' s + Complex.I • T.op ⟨w s, hw_dom s hs⟩)
    (hr_cont : ContinuousOn r (Set.uIcc 0 t))
    (href : ∀ s, s ∈ Set.uIcc 0 t → ‖r s‖ ≤ |g| ^ order * C) :
    ‖T.stoneU t ψ - w t‖ ≤ ‖ψ - w 0‖ + |g| ^ order * C * t := by
  have hbase := duhamel_state_error_bound T ht hw_dom hw_deriv hr_eq hr_cont ψ
  have hcont_norm : ContinuousOn (fun s => ‖r s‖) (Set.uIcc 0 t) :=
    ContinuousOn.norm hr_cont
  have hpt : ∀ s ∈ Set.Icc (0 : ℝ) t, ‖r s‖ ≤ |g| ^ order * C := by
    intro s hs
    exact href s (by rwa [Set.uIcc_of_le ht])
  have hmono := intervalIntegral.integral_mono_on ht
    (hcont_norm.intervalIntegrable (μ := MeasureTheory.volume))
    (intervalIntegral.intervalIntegrable_const (μ := MeasureTheory.volume)) hpt
  have hconst : (∫ s in (0 : ℝ)..t, (|g| ^ order * C)) = |g| ^ order * C * t := by
    rw [intervalIntegral.integral_const, smul_eq_mul]
    ring
  rw [hconst] at hmono
  linarith

/-- **Time reversal of the continuous-momentum inner Stone flow**: for any
self-adjoint extension `T` of `ymMomContModel.innerHam`, the flow equals the
time-reversed conjugated flow. -/
theorem ymMomCont_inner_time_reversal (Nc : ℕ) (g : ℝ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ)
    (T : UnboundedSelfAdjoint (L2d (3 + 3 * Nc)))
    (hext : IsSelfAdjointExtension (ymMomContModel Nc g fabc).innerHam T.op)
    (τ : ℝ) :
    T.stoneU τ = conjTimeFlowCLM T τ := by
  symm
  refine eq_stoneU_of_dense_core (polyGaussCore_dense (d := 3 + 3 * Nc)) ?_ ?_ τ
  · ext x
    simp [conjTimeFlowCLM_apply]
  · intro x t
    exact conjTimeFlow_hasDerivAt_core (M := ymMomContModel Nc g fabc) T hext x t

/-- For a real-symmetric seed, `e^{+iτH} ψ = conj (e^{-iτH} ψ)` for the
continuous-momentum inner flow. -/
theorem ymMomCont_inner_time_reversal_seed (Nc : ℕ) (g : ℝ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ)
    (T : UnboundedSelfAdjoint (L2d (3 + 3 * Nc)))
    (hext : IsSelfAdjointExtension (ymMomContModel Nc g fabc).innerHam T.op)
    {ψ : L2d (3 + 3 * Nc)} (hψ : conjL2 (3 + 3 * Nc) ψ = ψ) (τ : ℝ) :
    T.stoneU (-τ) ψ = conjL2 (3 + 3 * Nc) (T.stoneU τ ψ) := by
  rw [ymMomCont_inner_time_reversal Nc g fabc T hext (-τ)]
  simp only [conjTimeFlowCLM_apply, neg_neg]
  rw [hψ]

/-- Existential packaging: the continuous-momentum inner flow has an extension
whose Stone flow is time-reversal invariant. -/
theorem ymMomCont_exists_inner_time_reversal (Nc : ℕ) (g : ℝ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) (τ : ℝ) :
    ∃ T : UnboundedSelfAdjoint (L2d (3 + 3 * Nc)),
      IsSelfAdjointExtension (ymMomContModel Nc g fabc).innerHam T.op ∧
        T.stoneU τ = conjTimeFlowCLM T τ := by
  obtain ⟨T, _U, hT, _hU⟩ := ymMomCont_inner_flow Nc g fabc
  exact ⟨T, hT, ymMomCont_inner_time_reversal Nc g fabc T hT τ⟩

/-- Continuous-momentum form of the conditional `O(g^k)` unbounded Dyson
remainder bound (take `order = 2` or `order = 4` for the QYM coupling). -/
theorem ymMomCont_unbounded_dyson_remainder_bound (Nc : ℕ) (g : ℝ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ)
    (T : UnboundedSelfAdjoint (L2d (3 + 3 * Nc)))
    (hext : IsSelfAdjointExtension (ymMomContModel Nc g fabc).innerHam T.op)
    {order : ℕ} {C t : ℝ} (ht : 0 ≤ t)
    {ψ : L2d (3 + 3 * Nc)} {w w' r : ℝ → L2d (3 + 3 * Nc)}
    (hw_dom : ∀ s ∈ Set.uIcc 0 t, w s ∈ T.domain)
    (hw_deriv : ∀ s ∈ Set.uIcc 0 t, HasDerivAt w (w' s) s)
    (hr_eq : ∀ s (hs : s ∈ Set.uIcc 0 t),
      r s = w' s + Complex.I • T.op ⟨w s, hw_dom s hs⟩)
    (hr_cont : ContinuousOn r (Set.uIcc 0 t))
    (href : ∀ s, s ∈ Set.uIcc 0 t → ‖r s‖ ≤ |g| ^ order * C) :
    ‖T.stoneU t ψ - w t‖ ≤ ‖ψ - w 0‖ + |g| ^ order * C * t :=
  model_unbounded_dyson_remainder_bound (M := ymMomContModel Nc g fabc) T hext g
    ht hw_dom hw_deriv hr_eq hr_cont href

end

end BookProof.YangMillsMomContDynamic
