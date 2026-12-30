import BookProof.Phi4.ChapterScalarMehler
import BookProof.Phi4.ChapterScalarMomentum
import Mathlib.Analysis.ODE.Gronwall
import BookProof.Phi4.ChapterScalarSpectralPvm
import BookProof.ChapterBrstUnboundedLeakage
import BookProof.ChapterFiniteSectionSingleTime
import BookProof.Toolbox.ChapterDegreeEnumeration
import BookProof.Toolbox.ChapterHermiteBridgePhases
import BookProof.Toolbox.ChapterHermiteLadderOrder
import BookProof.ChapterQuadraticFockEsa

/-!
# Shifted solves of finite scalar Mehler Hamiltonians

A degree-ordered Hermite window eventually contains each polynomial seed. On that
seed the compressed Hamiltonian then acts as the projection of the full column.
The common-core criterion turns this observation into convergence of the solves.
-/
namespace BookProof.Phi4.Model

open Filter Topology HermiteProductCore HermiteGalerkin DegreeEnumeration QuadFockEsa
open EsaClosure BrstUnboundedLeakage ChapterStoneResolvent ChapterSirkTrotterKato
open FiniteSectionSingleTime QgTruncationResolvent SirkSingleTime

noncomputable section

variable {d k r : ℕ} (M : Model d k r) (hd : 0 < d)

/-- Finite occupation window ordered by total Mehler degree. -/
def window (n : ℕ) := galerkinSpan (hermBasisN (degreeEnum hd)) n

instance (n : ℕ) : FiniteDimensional ℂ (window hd n) :=
  galerkinSpan_finiteDimensional _ _

variable {T : UnboundedSelfAdjoint (L2d d)} (ext : IsSelfAdjointExtension M.innerHam T.op)

include ext in
theorem window_le_domain (n : ℕ) : window hd n ≤ T.domain := by
  intro x hx
  have hm := galerkinSpan_le_finiteModeDomain _ _ hx
  rw [finiteModeDomain_hermBasisN] at hm
  exact (ext.1 ⟨x, hm⟩).choose

/-- The bounded self-adjoint P h P, extended by zero off its window. -/
def windowHam (n : ℕ) :=
  ofBounded (truncGen T (window hd n) (M.window_le_domain hd ext n))
    (truncGen_isSelfAdjoint ..)

/-- Shifted finite Hamiltonians converge at every nonzero imaginary shift.
Their unitary groups converge on each vector uniformly on compact time intervals. -/
theorem window_solve_convergence :
    (∀ (l : ℝ), l ≠ 0 → ∀ x : L2d d, Tendsto (fun n => (M.windowHam hd ext n).resCLM l x)
      atTop (𝓝 (T.resCLM l x))) ∧
    ∀ (x : L2d d) (t : ℝ), 0 ≤ t →
      TendstoUniformlyOn (fun n s => (M.windowHam hd ext n).stoneU s x)
        (fun s => T.stoneU s x) atTop (Set.Icc (-t) t) := by
  let b := hermBasisN (degreeEnum hd)
  let A := fun n => truncGen T (window hd n) (M.window_le_domain hd ext n)
  have hS n := isSelfAdjointExtension_ofBounded (A n) (truncGen_isSelfAdjoint ..) polyGaussCore
  have hconv (x : polyGaussCore (d := d)) :
      Tendsto (fun n => A n (x : L2d d)) atTop (𝓝 (M.innerHam x)) := by
    have hx : (x : L2d d) ∈ finiteModeDomain b := by
      simpa only [b, finiteModeDomain_hermBasisN] using x.property
    obtain ⟨N, hN⟩ := exists_mem_galerkinSpan b hx
    apply (galerkinProj_tendsto b (M.innerHam x)).congr'
    filter_upwards [eventually_ge_atTop N] with n hn
    have hm : (x : L2d d) ∈ window hd n := galerkinSpan_mono b hn hN
    change _ = projOp (window hd n) (opProj T _ _ (x : L2d d))
    rw [opProj_apply_of_mem _ _ _ hm, (ext.1 x).choose_spec]
    rfl
  have hstrong : StrongResolventConvergence T (M.windowHam hd ext) :=
    strongResolventConvergence_of_core M.inner_esa ext hS hconv
  exact ⟨fun l hl => strongResAt_of_ne_zero one_ne_zero hl hstrong,
    fun v t ht => trotterKato_tendstoUniformlyOn _ _ hstrong v ht⟩

end
end BookProof.Phi4.Model

/-! ## V2 polynomial-degree window and boundary-band degree shift -/

namespace BookProof.Phi4

open MvPolynomial BookProof.HermiteProductCore BookProof.YangMillsHermite
open BookProof.DegreeEnumeration BookProof.HermiteGalerkin

noncomputable section

lemma totalDegree_pderiv_le {d : ℕ} (i : Fin d) (p : MvPolynomial (Fin d) ℂ) :
    (pderiv i p).totalDegree ≤ p.totalDegree := by
  classical
  conv_lhs => rw [MvPolynomial.as_sum p]
  rw [map_sum]
  refine (totalDegree_finsetSum_le fun s hs => ?_)
  rw [pderiv_monomial]
  by_cases h : s i = 0
  · simp [h]
  · have hcoeff : MvPolynomial.coeff s p ≠ 0 := MvPolynomial.mem_support_iff.mp hs
    have hc : MvPolynomial.coeff s p * (s i : ℂ) ≠ 0 :=
      mul_ne_zero hcoeff (by exact_mod_cast h)
    rw [totalDegree_monomial _ hc]
    have hsub : (s - Finsupp.single i 1 : Fin d →₀ ℕ) ≤ s := by
      intro j
      rw [Finsupp.tsub_apply, Finsupp.single_apply]
      split_ifs <;> omega
    have hle : (s - Finsupp.single i 1).sum (fun _ e => e) ≤ s.sum (fun _ e => e) :=
      Finsupp.sum_le_sum_index hsub (fun _ _ => monotone_id) (fun _ _ => rfl)
    exact hle.trans (MvPolynomial.le_totalDegree hs)

lemma totalDegree_derOp_le {d : ℕ} (j : Fin d) (p : MvPolynomial (Fin d) ℂ) :
    (derOp j p).totalDegree ≤ p.totalDegree + 1 := by
  rw [derOp_apply]
  refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
  · exact (totalDegree_pderiv_le j p).trans (Nat.le_succ _)
  · refine (totalDegree_smul_le _ _).trans ?_
    calc (X j * p).totalDegree ≤ (X j).totalDegree + p.totalDegree := totalDegree_mul _ _
      _ ≤ p.totalDegree + 1 := by
          rw [totalDegree_X]
          omega

lemma totalDegree_momOp_le {d : ℕ} (j : Fin d) (p : MvPolynomial (Fin d) ℂ) :
    (momOp j p).totalDegree ≤ p.totalDegree + 1 := by
  rw [momOp_apply]
  refine (totalDegree_smul_le _ _).trans ?_
  exact totalDegree_derOp_le j p

lemma totalDegree_momOp_sq_le {d : ℕ} (j : Fin d) (p : MvPolynomial (Fin d) ℂ) :
    (momOp j (momOp j p)).totalDegree ≤ p.totalDegree + 2 := by
  calc (momOp j (momOp j p)).totalDegree
      ≤ (momOp j p).totalDegree + 1 := totalDegree_momOp_le j _
    _ ≤ (p.totalDegree + 1) + 1 := Nat.add_le_add_right (totalDegree_momOp_le j p) 1
    _ = p.totalDegree + 2 := by omega

set_option maxHeartbeats 800000 in
-- reason: finite case split on the four scalar momentum-form coordinates.
lemma totalDegree_form_momContModel_le_two (p : Parameters) (j : Fin 4) :
    ((momContModel p).form j).totalDegree ≤ 2 := by
  fin_cases j
  · change (wall 0 (Real.sqrt (p.coupling / 2)) (p.vev ^ 2)).totalDegree ≤ 2
    rw [wall]
    refine (totalDegree_smul_le _ _).trans ?_
    refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
    · calc (X 0 * X 0 : MvPolynomial (Fin 4) ℂ).totalDegree
          ≤ (X 0).totalDegree + (X 0).totalDegree := totalDegree_mul _ _
        _ = 2 := by norm_num
    · have hC : (MvPolynomial.C (((p.vev ^ 2 : ℝ) : ℂ)) :
          MvPolynomial (Fin 4) ℂ).totalDegree = 0 := totalDegree_C _
      rw [hC]
      norm_num
  · change (X 1 * X 0 : MvPolynomial (Fin 4) ℂ).totalDegree ≤ 2
    calc (X 1 * X 0 : MvPolynomial (Fin 4) ℂ).totalDegree
        ≤ (X 1).totalDegree + (X 0).totalDegree := totalDegree_mul _ _
      _ = 2 := by rw [totalDegree_X, totalDegree_X]
  · change (X 2 * X 0 : MvPolynomial (Fin 4) ℂ).totalDegree ≤ 2
    calc (X 2 * X 0 : MvPolynomial (Fin 4) ℂ).totalDegree
        ≤ (X 2).totalDegree + (X 0).totalDegree := totalDegree_mul _ _
      _ = 2 := by rw [totalDegree_X, totalDegree_X]
  · change (X 3 * X 0 : MvPolynomial (Fin 4) ℂ).totalDegree ≤ 2
    calc (X 3 * X 0 : MvPolynomial (Fin 4) ℂ).totalDegree
        ≤ (X 3).totalDegree + (X 0).totalDegree := totalDegree_mul _ _
      _ = 2 := by rw [totalDegree_X, totalDegree_X]

set_option maxHeartbeats 800000 in
-- reason: sums over the finite scalar momentum and quartic form indices.
lemma totalDegree_innerHam_poly_le (p : Parameters) (q : MvPolynomial (Fin 4) ℂ) :
    ∃ r : MvPolynomial (Fin 4) ℂ,
      (momContModel p).innerHam ⟨pgLp q, pgLp_mem_core q⟩ = pgLp r ∧
        r.totalDegree ≤ q.totalDegree + 4 := by
  refine ⟨((1 / 2 : ℝ) : ℂ) • ((∑ i : Fin 1, momOp ((momContModel p).momentum i)
      (momOp ((momContModel p).momentum i) q)) +
        ∑ j : Fin 4, (momContModel p).form j * ((momContModel p).form j * q)), ?_, ?_⟩
  · exact (momContModel p).innerHam_pgLp q
  · refine (totalDegree_smul_le _ _).trans ?_
    refine (totalDegree_add _ _).trans (max_le ?_ ?_)
    · refine (totalDegree_finset_sum _ _).trans ?_
      refine Finset.sup_le fun i _ => ?_
      dsimp only
      calc (momOp ((momContModel p).momentum i)
            (momOp ((momContModel p).momentum i) q)).totalDegree
          ≤ q.totalDegree + 2 := totalDegree_momOp_sq_le _ q
        _ ≤ q.totalDegree + 4 := by omega
    · refine (totalDegree_finset_sum _ _).trans ?_
      refine Finset.sup_le fun j _ => ?_
      calc ((momContModel p).form j * ((momContModel p).form j * q)).totalDegree
          ≤ ((momContModel p).form j).totalDegree +
              ((momContModel p).form j * q).totalDegree := totalDegree_mul _ _
        _ ≤ 2 + (((momContModel p).form j).totalDegree + q.totalDegree) := by
            exact Nat.add_le_add (totalDegree_form_momContModel_le_two p j)
              (totalDegree_mul _ _)
        _ ≤ 2 + (2 + q.totalDegree) := by
            exact Nat.add_le_add_left (Nat.add_le_add_right
              (totalDegree_form_momContModel_le_two p j) _) 2
        _ ≤ q.totalDegree + 4 := by omega

/-- The polynomial-degree window of total polynomial degree `≤ C`. -/
noncomputable def polyWindow (d C : ℕ) : Submodule ℂ (L2d d) :=
  Submodule.span ℂ (Set.range (fun s : {s : Fin d →₀ ℕ // totalDeg s ≤ C} =>
    pgLp (MvPolynomial.monomial s.1 1)))

instance polyWindow_finiteDimensional (d C : ℕ) :
    FiniteDimensional ℂ (polyWindow d C) := by
  have hfin : Set.Finite (Set.range (fun s : {s : Fin d →₀ ℕ // totalDeg s ≤ C} =>
      pgLp (MvPolynomial.monomial s.1 1))) := by
    let f : {s : Fin d →₀ ℕ // totalDeg s ≤ C} → (Fin d → Fin (C + 1)) := fun s i =>
      ⟨s.1 i, Nat.lt_succ_of_le (le_trans (le_totalDeg s.1 i) s.2)⟩
    have hinj : Function.Injective f := by
      intro a b h
      apply Subtype.ext
      ext i
      have hi := congrFun h i
      exact Fin.ext_iff.mp hi
    haveI : Fintype {s : Fin d →₀ ℕ // totalDeg s ≤ C} :=
      Fintype.ofInjective f hinj
    exact Set.toFinite _
  exact FiniteDimensional.span_of_finite ℂ hfin

lemma pgLp_mem_polyWindow {d C : ℕ} {q : MvPolynomial (Fin d) ℂ}
    (hq : q.totalDegree ≤ C) : pgLp q ∈ polyWindow d C := by
  classical
  have hsum : q = ∑ s ∈ q.support, MvPolynomial.monomial s (MvPolynomial.coeff s q) :=
    MvPolynomial.as_sum q
  change pgMap q ∈ polyWindow d C
  rw [hsum, map_sum]
  refine Submodule.sum_mem _ fun s hs => ?_
  have hsdeg : totalDeg s ≤ C := by
    have hsum_eq : s.sum (fun _ e => e) = ∑ i, s i := by
      rw [Finsupp.sum_fintype]
      simp
    rw [totalDeg_eq_sum, ← hsum_eq]
    exact (MvPolynomial.le_totalDegree hs).trans hq
  have hmem : pgMap (MvPolynomial.monomial s 1) ∈ polyWindow d C :=
    Submodule.subset_span ⟨⟨s, hsdeg⟩, rfl⟩
  change pgMap (MvPolynomial.monomial s (MvPolynomial.coeff s q)) ∈ polyWindow d C
  have hmono : MvPolynomial.monomial s (MvPolynomial.coeff s q) =
      MvPolynomial.coeff s q • MvPolynomial.monomial s 1 := by
    rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  rw [hmono, map_smul]
  exact Submodule.smul_mem _ _ hmem

lemma polyWindow_le_core (C : ℕ) : polyWindow 4 C ≤ polyGaussCore (d := 4) := by
  rw [polyWindow]
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨⟨s, _⟩, rfl⟩
  exact pgLp_mem_core _

lemma polyWindow_mono {d : ℕ} {C₁ C₂ : ℕ} (hC : C₁ ≤ C₂) :
    polyWindow d C₁ ≤ polyWindow d C₂ := by
  intro x hx
  rw [polyWindow] at hx ⊢
  exact Submodule.span_mono
    (by
      rintro _ ⟨⟨s, hs⟩, rfl⟩
      exact ⟨⟨s, hs.trans hC⟩, rfl⟩) hx

lemma polyWindow_le_domain (p : Parameters) (C : ℕ) :
    polyWindow 4 C ≤ (innerSelfAdjoint p).domain := by
  intro x hx
  obtain ⟨h, _⟩ := (innerStoneFlow_isSelfAdjointExtension p).1
    ⟨x, polyWindow_le_core C hx⟩
  exact h

set_option maxHeartbeats 800000 in
-- reason: span induction through the polynomial-degree window and the extension identity.
theorem phi4_window_boundary_band_bound (p : Parameters) (C : ℕ) (hC : 4 ≤ C) :
    ∀ x (hx : x ∈ polyWindow 4 (C - 4)),
      (innerSelfAdjoint p).op
        ⟨x, polyWindow_le_domain p (C - 4) hx⟩ ∈ polyWindow 4 C := by
  intro x hx
  let opAt : ∀ (z : L2d 4), z ∈ polyWindow 4 (C - 4) → L2d 4 :=
    fun z hz => (innerSelfAdjoint p).op ⟨z, polyWindow_le_domain p (C - 4) hz⟩
  have hzero : ∀ Hy : (0 : L2d 4) ∈ polyWindow 4 (C - 4), opAt 0 Hy ∈ polyWindow 4 C := by
    intro Hy
    have h0 : opAt 0 Hy = 0 := by
      simp only [opAt]
      have hz : (⟨0, polyWindow_le_domain p (C - 4) Hy⟩ :
          (innerSelfAdjoint p).domain) = 0 := by
        apply Subtype.ext
        rfl
      rw [hz]
      exact (innerSelfAdjoint p).op.map_zero
    rw [h0]
    exact (polyWindow 4 C).zero_mem
  have hspan : ∀ z (hz : z ∈ polyWindow 4 (C - 4)), opAt z hz ∈ polyWindow 4 C := by
    intro z hz
    change z ∈ Submodule.span ℂ (Set.range
      (fun s : {s : Fin 4 →₀ ℕ // totalDeg s ≤ C - 4} =>
        pgLp (MvPolynomial.monomial s.1 1))) at hz
    refine Submodule.span_induction
      (s := Set.range (fun s : {s : Fin 4 →₀ ℕ // totalDeg s ≤ C - 4} =>
        pgLp (MvPolynomial.monomial s.1 1)))
      (p := fun y hy => opAt y hy ∈ polyWindow 4 C) ?_ ?_ ?_ ?_ hz
    · rintro y ⟨⟨s, hs⟩, rfl⟩
      set q : MvPolynomial (Fin 4) ℂ := MvPolynomial.monomial s 1 with hq
      have hqdeg : q.totalDegree ≤ C - 4 := by
        rw [hq, totalDegree_monomial _ one_ne_zero]
        have hsum_eq : s.sum (fun _ e => e) = ∑ i, s i := by
          rw [Finsupp.sum_fintype]
          simp
        rw [hsum_eq, ← totalDeg_eq_sum]
        exact hs
      have hqcore : pgLp q ∈ polyGaussCore (d := 4) := pgLp_mem_core q
      obtain ⟨r, hr_eq, hr_deg⟩ := totalDegree_innerHam_poly_le p q
      have hop : opAt (pgLp q) (Submodule.subset_span ⟨⟨s, hs⟩, rfl⟩) = pgLp r := by
        simp only [opAt]
        obtain ⟨h, hval⟩ :=
          (innerStoneFlow_isSelfAdjointExtension p).1 ⟨pgLp q, hqcore⟩
        have hval' : (innerSelfAdjoint p).op ⟨pgLp q, h⟩ =
            (momContModel p).innerHam ⟨pgLp q, hqcore⟩ := hval
        have hsub : (⟨pgLp q, polyWindow_le_domain p (C - 4)
              (Submodule.subset_span ⟨⟨s, hs⟩, rfl⟩)⟩ :
            (innerSelfAdjoint p).domain) = ⟨pgLp q, h⟩ := by
          apply Subtype.ext
          rfl
        rw [hsub, hval', hr_eq]
      rw [hop]
      exact pgLp_mem_polyWindow (hr_deg.trans (by omega))
    · exact hzero (polyWindow 4 (C - 4)).zero_mem
    · intro a b ha hb hpa hpb
      have hsum : opAt (a + b) (Submodule.add_mem _ ha hb) =
          opAt a ha + opAt b hb := by
        simp only [opAt]
        have hsub : (⟨a + b, polyWindow_le_domain p (C - 4) (Submodule.add_mem _ ha hb)⟩ :
            (innerSelfAdjoint p).domain) =
            (⟨a, polyWindow_le_domain p (C - 4) ha⟩ : (innerSelfAdjoint p).domain) +
            (⟨b, polyWindow_le_domain p (C - 4) hb⟩ : (innerSelfAdjoint p).domain) := by
          apply Subtype.ext
          rfl
        rw [hsub]
        exact (innerSelfAdjoint p).op.map_add _ _
      rw [hsum]
      exact Submodule.add_mem _ hpa hpb
    · intro c a ha hpa
      have hsmul : opAt (c • a) (Submodule.smul_mem _ c ha) = c • opAt a ha := by
        simp only [opAt]
        have hsub : (⟨c • a, polyWindow_le_domain p (C - 4) (Submodule.smul_mem _ c ha)⟩ :
            (innerSelfAdjoint p).domain) =
            c • (⟨a, polyWindow_le_domain p (C - 4) ha⟩ :
              (innerSelfAdjoint p).domain) := by
          apply Subtype.ext
          rfl
        rw [hsub]
        exact (innerSelfAdjoint p).op.map_smul _ _
      rw [hsmul]
      exact Submodule.smul_mem _ c hpa
  exact hspan x hx

/-- The discarded block `(1 - P_C) H P_C` vanishes on the sub-window of degree `≤ C - 4`.
Consequently the finite-window defect at cutoff `C` is supported only on the four boundary
shells `C - 3, ..., C`. -/
theorem phi4_window_polyWindow_truncDefect_eq_zero
    (p : Parameters) (C : ℕ) (hC : 4 ≤ C) :
    ∀ x, x ∈ polyWindow 4 (C - 4) →
      BookProof.BrstUnboundedLeakage.truncDefect (innerSelfAdjoint p)
        (polyWindow 4 C) (polyWindow_le_domain p C) x = 0 := by
  intro x hx
  set T := innerSelfAdjoint p with hT
  set V := polyWindow 4 C with hVdef
  have hV : V ≤ T.domain := polyWindow_le_domain p C
  have hxV : x ∈ V := polyWindow_mono (by omega : C - 4 ≤ C) hx
  have hlow := phi4_window_boundary_band_bound p C hC x hx
  have hop : BookProof.BrstUnboundedLeakage.opProj T V hV x =
      T.op ⟨x, hV hxV⟩ :=
    BookProof.BrstUnboundedLeakage.opProj_apply_of_mem T V hV hxV
  have hsub : (⟨x, hV hxV⟩ : T.domain) =
      ⟨x, polyWindow_le_domain p (C - 4) hx⟩ := by
    apply Subtype.ext
    rfl
  have hmemT : T.op ⟨x, hV hxV⟩ ∈ V := by
    rw [hsub]
    exact hlow
  have hproj : BookProof.BrstUnboundedLeakage.projOp V (T.op ⟨x, hV hxV⟩) =
      T.op ⟨x, hV hxV⟩ :=
    BookProof.BrstUnboundedLeakage.projOp_eq_self_of_mem V hmemT
  change BookProof.BrstUnboundedLeakage.truncDefect T V hV x = 0
  rw [BookProof.BrstUnboundedLeakage.truncDefect]
  simp only [ContinuousLinearMap.comp_apply]
  rw [hop]
  change T.op ⟨x, hV hxV⟩ -
    BookProof.BrstUnboundedLeakage.projOp V (T.op ⟨x, hV hxV⟩) = 0
  rw [hproj, sub_self]

/-! ## V2 Markov/Chebyshev passage from Hermite number moments -/

section NumberMomentChebyshev

open BookProof.DegreeEnumeration BookProof.QuadFockEsa BookProof.FockGramSchmidtProjection
open BookProof.HermiteBridgePhases BookProof.HermiteLadder BookProof.HermiteProductBasis
open BookProof.BrstUnboundedLeakage
open Filter Topology
open scoped ENNReal InnerProductSpace

lemma totalDeg_eq_degree {d : ℕ} (a : Fin d →₀ ℕ) : totalDeg a = a.degree := by
  rw [totalDeg_eq_sum, Finsupp.degree_eq_sum]

lemma polyWindow_eq_monomialSpanLp (d C : ℕ) :
    polyWindow d C = monomialSpanLp d (C + 1) := by
  unfold polyWindow monomialSpanLp
  congr 1
  ext x
  constructor
  · rintro ⟨⟨s, hs⟩, rfl⟩
    refine ⟨s, ?_, rfl⟩
    rw [← totalDeg_eq_sum]
    omega
  · rintro ⟨b, hb, rfl⟩
    refine ⟨⟨b, ?_⟩, rfl⟩
    rw [totalDeg_eq_sum]
    omega

set_option maxHeartbeats 800000 in
-- reason: strong induction through the triangular core-family decomposition.
lemma gsSpan_coreFamily_eq_galerkinSpan {d : ℕ}
    (e : ℕ ≃ (Fin d →₀ ℕ)) (hdeg : DegreeCompatible e) (N : ℕ) :
    gsSpan (coreFamily e) N = galerkinSpan (hermBasisN e) N := by
  apply le_antisymm
  · have hf : ∀ k, coreFamily e k ∈ galerkinSpan (hermBasisN e) (k + 1) := by
      intro k
      induction k using Nat.strong_induction_on with
      | _ k ih =>
        have hdecomp := coreFamily_sub_hermiteMvLp_mem e hdeg k
        rw [gsSpan_eq_span_Iio] at hdecomp
        have hw : coreFamily e k -
            ((hermiteMvNorm (e k) : ℝ) : ℂ) • hermiteMvLp (e k)
            ∈ galerkinSpan (hermBasisN e) (k + 1) :=
          Submodule.span_induction
            (p := fun x _ => x ∈ galerkinSpan (hermBasisN e) (k + 1))
            (fun x hx => by
              rcases hx with ⟨j, hj, rfl⟩
              have hj' : j < k := Set.mem_Iio.mp hj
              exact galerkinSpan_mono (hermBasisN e)
                (Nat.succ_le_succ (le_of_lt hj')) (ih j hj'))
            (Submodule.zero_mem _)
            (fun _ _ _ _ hx hy => Submodule.add_mem _ hx hy)
            (fun c _ _ hx => Submodule.smul_mem _ c hx) hdecomp
        have hpsi : ((hermiteMvNorm (e k) : ℝ) : ℂ) • hermiteMvLp (e k)
            ∈ galerkinSpan (hermBasisN e) (k + 1) := by
          refine Submodule.smul_mem _ _ ?_
          simpa [hermBasisN_apply] using
            basis_mem_galerkinSpan (hermBasisN e) (Nat.lt_succ_self k)
        have heq : coreFamily e k =
            (coreFamily e k - ((hermiteMvNorm (e k) : ℝ) : ℂ) • hermiteMvLp (e k)) +
              ((hermiteMvNorm (e k) : ℝ) : ℂ) • hermiteMvLp (e k) := by
          abel
        rw [heq]
        exact Submodule.add_mem _ hw hpsi
    rw [gsSpan_eq_span_Iio, Submodule.span_le]
    rintro _ ⟨k, hk, rfl⟩
    have hkN : k < N := Set.mem_Iio.mp hk
    exact galerkinSpan_mono (hermBasisN e) (Nat.succ_le_of_lt hkN) (hf k)
  · rw [galerkinSpan, Submodule.span_le]
    rintro _ ⟨k, hk, rfl⟩
    rw [hermBasisN_apply]
    have hdecomp := coreFamily_sub_hermiteMvLp_mem e hdeg k
    set c : ℂ := ((hermiteMvNorm (e k) : ℝ) : ℂ)
    set w : L2d d := coreFamily e k - c • hermiteMvLp (e k)
    have hmono : gsSpan (coreFamily e) k ≤ gsSpan (coreFamily e) N := by
      rw [gsSpan_eq_span_Iio, gsSpan_eq_span_Iio]
      exact Submodule.span_mono (Set.image_mono (Set.Iio_subset_Iio (le_of_lt hk)))
    have hw : w ∈ gsSpan (coreFamily e) N := hmono hdecomp
    have hf_in : coreFamily e k ∈ gsSpan (coreFamily e) N := by
      rw [gsSpan_eq_span_Iio]
      exact Submodule.subset_span ⟨k, Set.mem_Iio.mpr hk, rfl⟩
    have hc : c ≠ 0 := by
      simpa [c] using hermiteMvNorm_ne_zero (e k)
    have hψ : hermiteMvLp (e k) = c⁻¹ • (coreFamily e k - w) := by
      simp only [w, smul_smul, inv_mul_cancel₀ hc, one_smul, sub_sub_cancel]
    rw [hψ]
    exact Submodule.smul_mem _ _ (Submodule.sub_mem _ hf_in hw)

lemma polyWindow_eq_galerkinSpan {d : ℕ} (hd : 0 < d) (C : ℕ) :
    polyWindow d C =
      galerkinSpan (hermBasisN (degreeEnum hd)) (offset d (C + 1)) := by
  rw [polyWindow_eq_monomialSpanLp,
    ← gsSpan_coreFamily_eq_galerkinSpan (degreeEnum hd) (degreeEnum_degreeCompatible hd)]
  set e := degreeEnum hd
  set N := offset d (C + 1)
  apply le_antisymm
  · rw [monomialSpanLp, Submodule.span_le]
    rintro x ⟨b, hb, rfl⟩
    have hk : rank b < N := by
      have h1 := rank_lt b
      have hdeg : totalDeg b = ∑ i, b i := totalDeg_eq_sum b
      have hsucc : totalDeg b + 1 ≤ C + 1 := by omega
      exact lt_of_lt_of_le h1 (offset_mono (d := d) hsucc)
    have hxeq : pgLp (MvPolynomial.monomial b (1 : ℂ)) = coreFamily e (rank b) := by
      rw [coreFamily, degreeEnum_apply_rank hd b]
    rw [hxeq, gsSpan_eq_span_Iio]
    exact Submodule.subset_span ⟨rank b, Set.mem_Iio.mpr hk, rfl⟩
  · rw [gsSpan_eq_span_Iio, Submodule.span_le]
    rintro _ ⟨k, hk, rfl⟩
    have hkN : k < N := Set.mem_Iio.mp hk
    have hdeg : ∑ i, e k i < C + 1 := by
      by_contra hle
      push_neg at hle
      have hrank : rank (e k) = k := degreeEnum_rank hd k
      have hbase : offset d (∑ i, e k i) ≤ rank (e k) := by
        rw [rank]
        have htd : totalDeg (e k) = ∑ i, e k i := totalDeg_eq_sum (e k)
        rw [htd]
        exact Nat.le_add_right _ _
      have hoff : N ≤ offset d (∑ i, e k i) :=
        offset_mono (d := d) hle
      omega
    exact Submodule.subset_span ⟨e k, hdeg, rfl⟩

lemma hermiteMvLp_mem_polyWindow_of_totalDeg_le {d : ℕ} (hd : 0 < d) {C : ℕ}
    {a : Fin d →₀ ℕ} (ha : totalDeg a ≤ C) :
    hermiteMvLp (d := d) a ∈ polyWindow d C := by
  rw [polyWindow_eq_galerkinSpan hd]
  set e := degreeEnum hd
  have hk : e.symm a < offset d (C + 1) := by
    have hrank : rank (e (e.symm a)) = e.symm a := degreeEnum_rank hd (e.symm a)
    have hval : e (e.symm a) = a := e.apply_symm_apply a
    have h1 : rank a < offset d (totalDeg a + 1) := rank_lt a
    have h2 : offset d (totalDeg a + 1) ≤ offset d (C + 1) :=
      offset_mono (d := d) (by omega)
    rw [hval] at hrank
    omega
  have hmem : hermBasisN e (e.symm a) ∈
      galerkinSpan (hermBasisN e) (offset d (C + 1)) :=
    basis_mem_galerkinSpan _ hk
  simpa [hermBasisN_apply] using hmem

lemma hermiteMvLp_mem_orthogonal_polyWindow_of_totalDeg_gt {d : ℕ} (hd : 0 < d) {C : ℕ}
    {a : Fin d →₀ ℕ} (ha : C < totalDeg a) :
    hermiteMvLp (d := d) a ∈ (polyWindow d C)ᗮ := by
  rw [polyWindow_eq_galerkinSpan hd]
  set e := degreeEnum hd
  set N := offset d (C + 1)
  have hk : N ≤ e.symm a := by
    by_contra hlt
    push_neg at hlt
    have hrank : rank (e (e.symm a)) = e.symm a := degreeEnum_rank hd (e.symm a)
    have hval : e (e.symm a) = a := e.apply_symm_apply a
    have hoff : offset d (C + 1) ≤ offset d (totalDeg a) :=
      offset_mono (d := d) (by omega)
    have hbase : offset d (totalDeg a) ≤ rank a := by
      rw [rank]
      exact Nat.le_add_right _ _
    rw [hval] at hrank
    omega
  have hb : hermiteMvLp (d := d) a = hermBasisN e (e.symm a) := by
    simp [hermBasisN_apply]
  rw [hb, Submodule.mem_orthogonal']
  intro w hw
  rw [galerkinSpan] at hw
  refine Submodule.span_induction
    (p := fun w _ => ⟪hermBasisN e (e.symm a), w⟫_ℂ = 0) ?_ ?_ ?_ ?_ hw
  · rintro _ ⟨i, hi, rfl⟩
    have hne : i ≠ e.symm a := by
      intro h
      have hi' : i < N := Set.mem_Iio.mp hi
      rw [h] at hi'
      omega
    rw [orthonormal_iff_ite.mp (hermBasisN e).orthonormal (e.symm a) i,
      if_neg (Ne.symm hne)]
  · simp
  · intro x y _ _ hx hy
    rw [inner_add_right, hx, hy, add_zero]
  · intro c x _ hx
    rw [inner_smul_right, hx, mul_zero]

lemma coef_sub_projOp_polyWindow {d : ℕ} (hd : 0 < d) (C : ℕ) (a : Fin d →₀ ℕ)
    (v : L2d d) :
    coef a (v - projOp (polyWindow d C) v) =
      if totalDeg a ≤ C then 0 else coef a v := by
  set V := polyWindow d C
  have hproj_mem : projOp V v ∈ V := projOp_apply_mem V v
  have hu_orth : v - projOp V v ∈ Vᗮ :=
    Submodule.sub_starProjection_mem_orthogonal v
  rw [Submodule.mem_orthogonal'] at hu_orth
  by_cases ha : totalDeg a ≤ C
  · rw [if_pos ha]
    have hψV : hermiteMvLp (d := d) a ∈ V :=
      hermiteMvLp_mem_polyWindow_of_totalDeg_le hd ha
    have hzero : ⟪hermiteMvLp (d := d) a, v - projOp V v⟫_ℂ = 0 := by
      have h := hu_orth _ hψV
      have h' := congrArg (starRingEnd ℂ) h
      simpa [inner_conj_symm] using h'
    exact hzero
  · have hgt : C < totalDeg a := by omega
    have hψorth : hermiteMvLp (d := d) a ∈ Vᗮ :=
      hermiteMvLp_mem_orthogonal_polyWindow_of_totalDeg_gt hd hgt
    have hψorth' := hψorth
    rw [Submodule.mem_orthogonal'] at hψorth'
    have hzeroP : ⟪hermiteMvLp (d := d) a, projOp V v⟫_ℂ = 0 :=
      hψorth' _ hproj_mem
    rw [if_neg ha]
    unfold coef
    rw [inner_sub_right, hzeroP, sub_zero]

lemma hn_sub_projOp_polyWindow_le {d : ℕ} (hd : 0 < d) (m C : ℕ) (v : L2d d) :
    hn m (v - projOp (polyWindow d C) v) ≤ hn m v := by
  unfold hn
  refine ENNReal.tsum_le_tsum fun a => ?_
  rw [coef_sub_projOp_polyWindow hd C a v]
  split_ifs with ha
  · simp
  · exact le_rfl

lemma coef_projOp_polyWindow {d : ℕ} (hd : 0 < d) (C : ℕ) (a : Fin d →₀ ℕ)
    (v : L2d d) :
    coef a (projOp (polyWindow d C) v) =
      if totalDeg a ≤ C then coef a v else 0 := by
  have hcoef : coef a (v - projOp (polyWindow d C) v) +
      coef a (projOp (polyWindow d C) v) = coef a v := by
    have hv : (v - projOp (polyWindow d C) v) + projOp (polyWindow d C) v = v := by
      abel
    rw [← coef_add, hv]
  rw [coef_sub_projOp_polyWindow hd C a v] at hcoef
  by_cases ha : totalDeg a ≤ C
  · rw [if_pos ha] at hcoef
    simpa [ha] using hcoef
  · rw [if_neg ha] at hcoef
    have hzero : coef a (projOp (polyWindow d C) v) = 0 := by
      have h := congrArg (fun z : ℂ => z - coef a v) hcoef
      simpa using h
    simp [ha, hzero]

/-- Orthogonal projection onto a polynomial window does not increase any Hermite
number moment. -/
lemma hn_projOp_polyWindow_le {d : ℕ} (hd : 0 < d) (m C : ℕ) (v : L2d d) :
    hn m (projOp (polyWindow d C) v) ≤ hn m v := by
  unfold hn
  refine ENNReal.tsum_le_tsum fun a => ?_
  rw [coef_projOp_polyWindow hd C a v]
  split_ifs with ha
  · exact le_rfl
  · simp

lemma polyWindow_term_le {d : ℕ} (hd : 0 < d) (C k : ℕ) (v : L2d d)
    (a : Fin d →₀ ℕ) :
    (((C + 1 : ℕ) : ℝ≥0∞) ^ k) *
        ‖coef a (v - projOp (polyWindow d C) v)‖ₑ ^ 2 ≤
      wt k a * ‖coef a (v - projOp (polyWindow d C) v)‖ₑ ^ 2 := by
  set u := v - projOp (polyWindow d C) v
  by_cases ha : totalDeg a ≤ C
  · have hzero : coef a u = 0 := by
      have hc := coef_sub_projOp_polyWindow hd C a v
      simpa [u] using hc.trans (if_pos ha)
    rw [hzero]
    simp
  · have hC1 : C + 1 ≤ a.degree + 1 := by
      have hdeg : a.degree = totalDeg a := (totalDeg_eq_degree a).symm
      have : C < totalDeg a := by omega
      omega
    have hpow : (((C + 1 : ℕ) : ℝ≥0∞) ^ k) ≤
        (((a.degree + 1 : ℕ) : ℝ≥0∞) ^ k) := by
      rw [← Nat.cast_pow, ← Nat.cast_pow, Nat.cast_le]
      exact Nat.pow_le_pow_left hC1 k
    rw [wt]
    exact mul_le_mul_left hpow _

set_option maxHeartbeats 800000 in
-- reason: ENNReal tsum coefficient split across the degree cutoff.
/-- A vector in the degree-`C` polynomial window has a uniform weighted
Hermite moment bound in terms of its `L²` norm: `‖v‖²_m ≤ (C + 1)^m ‖v‖²`. -/
lemma hn_polyWindow_le {d : ℕ} (hd : 0 < d) (m C : ℕ) {v : L2d d}
    (hv : v ∈ polyWindow d C) :
    hn m v ≤ (((C + 1 : ℕ) : ℝ≥0∞) ^ m) * hn 0 v := by
  unfold hn
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun a => ?_
  by_cases hdeg : a.degree ≤ C
  · have hwt : wt m a ≤ (((C + 1 : ℕ) : ℝ≥0∞) ^ m) := by
      rw [wt]
      refine ENNReal.pow_le_pow_left ?_
      exact_mod_cast Nat.succ_le_succ hdeg
    simpa [wt_zero] using mul_le_mul_left hwt (‖coef a v‖ₑ ^ 2)
  · have hgt : C < totalDeg a := by
      have htot : totalDeg a = a.degree := totalDeg_eq_degree a
      omega
    have horth := hermiteMvLp_mem_orthogonal_polyWindow_of_totalDeg_gt hd hgt
    rw [Submodule.mem_orthogonal'] at horth
    have hzero : coef a v = 0 := by
      unfold coef
      exact horth v hv
    simp [hzero]

lemma norm_sq_sub_projOp_polyWindow_le {d : ℕ} (hd : 0 < d) (C k : ℕ) {v : L2d d}
    {B : ℝ} (hB : 0 ≤ B) (hbound : hn k v ≤ ENNReal.ofReal B) :
    ‖v - projOp (polyWindow d C) v‖ ^ 2 ≤ B / (C + 1 : ℝ) ^ k := by
  set W := polyWindow d C
  set u := v - projOp W v
  have hsum : ((((C + 1 : ℕ) : ℝ≥0∞) ^ k)) * hn 0 u ≤ hn k u := by
    unfold hn
    rw [← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum ?_
    intro a
    simpa [wt_zero, u, W] using polyWindow_term_le hd C k v a
  have hlev : hn k u ≤ ENNReal.ofReal B :=
    le_trans (by simpa [u, W] using hn_sub_projOp_polyWindow_le hd k C v) hbound
  have hchain :
      ((((C + 1 : ℕ) : ℝ≥0∞) ^ k)) * ENNReal.ofReal (‖u‖ ^ 2) ≤
        ENNReal.ofReal B := by
    rw [← hn_zero_eq u]
    exact le_trans hsum hlev
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hchain
  have hreal' : (((C + 1 : ℕ) : ℝ) ^ k) * ‖u‖ ^ 2 ≤ B := by
    simpa [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_natCast,
      ENNReal.toReal_ofReal (sq_nonneg (‖u‖)), ENNReal.toReal_ofReal hB] using hreal
  have hcast : (((C + 1 : ℕ) : ℝ) ^ k) = (C + 1 : ℝ) ^ k := by norm_num
  have hden : 0 < (C + 1 : ℝ) ^ k := pow_pos (by positivity) k
  have hfinal : ‖u‖ ^ 2 * (C + 1 : ℝ) ^ k ≤ B := by
    rw [← hcast]
    simpa [mul_comm] using hreal'
  have hdiv : ‖u‖ ^ 2 ≤ B / (C + 1 : ℝ) ^ k := (le_div_iff₀ hden).mpr hfinal
  exact hdiv

private lemma finite_setOf_totalDeg_le (d C : ℕ) :
    Set.Finite {a : Fin d →₀ ℕ | totalDeg a ≤ C} := by
  let f : {s : Fin d →₀ ℕ // totalDeg s ≤ C} → (Fin d → Fin (C + 1)) := fun s i =>
    ⟨s.1 i, Nat.lt_succ_of_le (le_trans (le_totalDeg s.1 i) s.2)⟩
  have hinj : Function.Injective f := by
    intro a b h
    apply Subtype.ext
    ext i
    have hi := congrFun h i
    exact Fin.ext_iff.mp hi
  haveI : Fintype {s : Fin d →₀ ℕ // totalDeg s ≤ C} :=
    Fintype.ofInjective f hinj
  have hrange : Set.Finite
      (Set.range (fun s : {s : Fin d →₀ ℕ // totalDeg s ≤ C} => s.1)) :=
    Set.toFinite _
  have heq : {a : Fin d →₀ ℕ | totalDeg a ≤ C} =
      Set.range (fun s : {s : Fin d →₀ ℕ // totalDeg s ≤ C} => s.1) := by
    ext a
    constructor
    · intro ha
      exact ⟨⟨a, ha⟩, rfl⟩
    · rintro ⟨s, rfl⟩
      exact s.2
  rwa [heq]

private lemma coef_eq_zero_of_mem_polyWindow_of_totalDeg_gt {d : ℕ} (hd : 0 < d)
    {C : ℕ} {v : L2d d} (hv : v ∈ polyWindow d C) {a : Fin d →₀ ℕ} (ha : C < totalDeg a) :
    coef a v = 0 := by
  have hvproj : projOp (polyWindow d C) v = v := projOp_eq_self_of_mem _ hv
  rw [← hvproj, coef]
  have horth := hermiteMvLp_mem_orthogonal_polyWindow_of_totalDeg_gt hd ha
  rw [Submodule.mem_orthogonal'] at horth
  exact horth _ (projOp_apply_mem _ v)

private noncomputable def weightedCoefLp {d : ℕ} (hd : 0 < d) (m C : ℕ) (v : L2d d)
    (hv : v ∈ polyWindow d C) : lp (fun _ : Fin d →₀ ℕ => ℂ) 2 := by
  refine ⟨fun a => ((Real.sqrt (wt m a).toReal : ℝ) : ℂ) * coef a v, ?_⟩
  apply memℓp_gen
  have h2 : ((2 : ℝ≥0∞).toReal) = ((2 : ℕ) : ℝ) := by norm_num
  simp only [h2, Real.rpow_natCast]
  refine summable_of_finite_support ?_
  refine (finite_setOf_totalDeg_le d C).subset ?_
  intro a ha
  by_contra hdeg
  have hdeg' : C < totalDeg a := not_le.mp hdeg
  have hzero : coef a v = 0 :=
    coef_eq_zero_of_mem_polyWindow_of_totalDeg_gt hd hv hdeg'
  simp [hzero] at ha

private lemma norm_weightedCoefLp_apply {d : ℕ} (m : ℕ) (a : Fin d →₀ ℕ) (v : L2d d) :
    ‖((Real.sqrt (wt m a).toReal : ℝ) : ℂ) * coef a v‖ ^ 2 =
      (wt m a).toReal * ‖coef a v‖ ^ 2 := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt ENNReal.toReal_nonneg]

private lemma ofReal_norm_sq_weightedCoefLp {d : ℕ} (hd : 0 < d) (m C : ℕ) (v : L2d d)
    (hv : v ∈ polyWindow d C) :
    ENNReal.ofReal (‖weightedCoefLp hd m C v hv‖ ^ 2) = hn m v := by
  have hsum := lp.hasSum_norm (p := 2) (by norm_num) (weightedCoefLp hd m C v hv)
  have h2 : ((2 : ℝ≥0∞).toReal) = ((2 : ℕ) : ℝ) := by norm_num
  simp only [h2, Real.rpow_natCast] at hsum
  unfold hn
  rw [← hsum.tsum_eq,
    ENNReal.ofReal_tsum_of_nonneg (fun a => sq_nonneg _) hsum.summable]
  refine tsum_congr fun a => ?_
  have hterm : ‖weightedCoefLp hd m C v hv a‖ ^ 2 =
      (wt m a).toReal * ‖coef a v‖ ^ 2 := by
    simp only [weightedCoefLp]
    exact norm_weightedCoefLp_apply m a v
  have hcoef : ENNReal.ofReal (‖coef a v‖ ^ 2) = ‖coef a v‖ₑ ^ 2 := by
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm_eq_enorm]
  have hwt : wt m a ≠ ⊤ := by
    unfold wt
    exact ENNReal.pow_ne_top (ENNReal.natCast_ne_top _)
  rw [hterm, ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hwt, hcoef]

/-- The truncated weighted Hermite-coefficient map, extended to all of `L²(ℝᵈ)`
by keeping only coefficients of total degree `≤ C`. -/
private noncomputable def weightedCoefCLM {d : ℕ} (_hd : 0 < d) (m C : ℕ) :
    L2d d →L[ℂ] lp (fun _ : Fin d →₀ ℕ => ℂ) 2 := by
  classical
  haveI : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  exact ∑ a ∈ (finite_setOf_totalDeg_le d C).toFinset,
    (((Real.sqrt (wt m a).toReal : ℝ) : ℂ) •
      ((lp.singleContinuousLinearMap ℂ (fun _ : Fin d →₀ ℕ => ℂ)
        (2 : ℝ≥0∞) a).comp (innerSL ℂ (hermiteMvLp a))))

private lemma weightedCoefCLM_apply_apply {d : ℕ} (hd : 0 < d) (m C : ℕ)
    (v : L2d d) (b : Fin d →₀ ℕ) :
    weightedCoefCLM hd m C v b =
      if totalDeg b ≤ C then
        ((Real.sqrt (wt m b).toReal : ℝ) : ℂ) * coef b v
      else 0 := by
  classical
  haveI : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  set S := (finite_setOf_totalDeg_le d C).toFinset
  have hunfold : weightedCoefCLM hd m C =
      ∑ a ∈ S, ((Real.sqrt (wt m a).toReal : ℝ) : ℂ) •
        ((lp.singleContinuousLinearMap ℂ (fun _ : Fin d →₀ ℕ => ℂ)
          (2 : ℝ≥0∞) a).comp (innerSL ℂ (hermiteMvLp a))) := by
    rfl
  rw [hunfold]
  simp only [ContinuousLinearMap.coe_sum', Finset.sum_apply,
    AddSubmonoidClass.coe_finset_sum]
  have hterm : ∀ a ∈ S,
      ((((Real.sqrt (wt m a).toReal : ℝ) : ℂ) •
        ((lp.singleContinuousLinearMap ℂ (fun _ : Fin d →₀ ℕ => ℂ)
          (2 : ℝ≥0∞) a).comp (innerSL ℂ (hermiteMvLp a)))) v b) =
      if b = a then
        ((Real.sqrt (wt m a).toReal : ℝ) : ℂ) * coef a v
      else 0 := by
    intro a ha
    rw [ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
      lp.singleContinuousLinearMap_apply]
    by_cases hba : b = a
    · subst hba
      simp [innerSL_apply_apply, coef]
    · simp [lp.single_apply, hba]
  rw [Finset.sum_congr rfl hterm]
  by_cases hb : b ∈ S
  · have hbdeg : totalDeg b ≤ C := by simpa [S] using hb
    rw [if_pos hbdeg]
    rw [Finset.sum_eq_single b]
    · simp
    · intro a ha hab
      rw [if_neg]
      exact fun h => hab h.symm
    · intro hbnot
      exact (hbnot hb).elim
  · have hbdeg : ¬ totalDeg b ≤ C := by simpa [S] using hb
    rw [if_neg hbdeg]
    refine Finset.sum_eq_zero fun a ha => ?_
    rw [if_neg]
    intro hba
    apply hb
    rw [hba]
    exact ha

private lemma weightedCoefCLM_eq_weightedCoefLp {d : ℕ} (hd : 0 < d) (m C : ℕ)
    {v : L2d d} (hv : v ∈ polyWindow d C) :
    weightedCoefCLM hd m C v = weightedCoefLp hd m C v hv := by
  apply lp.ext
  funext b
  rw [weightedCoefCLM_apply_apply]
  by_cases hb : totalDeg b ≤ C
  · rw [if_pos hb]
    rfl
  · rw [if_neg hb]
    have hgt : C < totalDeg b := not_le.mp hb
    have hz := coef_eq_zero_of_mem_polyWindow_of_totalDeg_gt hd hv hgt
    simp [weightedCoefLp, hz]

private lemma ofReal_norm_sq_weightedCoefCLM {d : ℕ} (hd : 0 < d) (m C : ℕ)
    {v : L2d d} (hv : v ∈ polyWindow d C) :
    ENNReal.ofReal (‖weightedCoefCLM hd m C v‖ ^ 2) = hn m v := by
  rw [weightedCoefCLM_eq_weightedCoefLp hd m C hv]
  exact ofReal_norm_sq_weightedCoefLp hd m C v hv

private lemma sqrt_hn_eq_norm_weightedCoefCLM {d : ℕ} (hd : 0 < d) (m C : ℕ)
    {v : L2d d} (hv : v ∈ polyWindow d C) :
    Real.sqrt (hn m v).toReal = ‖weightedCoefCLM hd m C v‖ := by
  have h := ofReal_norm_sq_weightedCoefCLM hd m C hv
  have htoReal := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_ofReal (sq_nonneg _)] at htoReal
  rw [← htoReal, Real.sqrt_sq (norm_nonneg _)]

/-- On a fixed polynomial window, the square-root Hermite moment is continuous. -/
theorem tendsto_sqrt_hn_of_polyWindow {d : ℕ} (hd : 0 < d) (m C : ℕ)
    {f : ℕ → L2d d} {v : L2d d} (hf : ∀ N, f N ∈ polyWindow d C)
    (hv : v ∈ polyWindow d C)
    (hconv : Filter.Tendsto f Filter.atTop (𝓝 v)) :
    Filter.Tendsto (fun N => Real.sqrt (hn m (f N)).toReal) Filter.atTop
      (𝓝 (Real.sqrt (hn m v).toReal)) := by
  have hc : Filter.Tendsto (fun N => weightedCoefCLM hd m C (f N)) Filter.atTop
      (𝓝 (weightedCoefCLM hd m C v)) :=
    ((weightedCoefCLM hd m C).continuous.tendsto v).comp hconv
  have hnorm := hc.norm
  have hleft : (fun N => Real.sqrt (hn m (f N)).toReal) =
      fun N => ‖weightedCoefCLM hd m C (f N)‖ := by
    funext N
    exact sqrt_hn_eq_norm_weightedCoefCLM hd m C (hf N)
  have hright : Real.sqrt (hn m v).toReal = ‖weightedCoefCLM hd m C v‖ :=
    sqrt_hn_eq_norm_weightedCoefCLM hd m C hv
  rw [hleft, hright]
  exact hnorm

/-- **Weighted Hermite-moment triangle inequality on a polynomial window.**  On
`polyWindow d C` the square root of the finite number moment `hn m` obeys the
Minkowski triangle inequality. -/
theorem sqrt_hn_add_le {d : ℕ} (hd : 0 < d) (m C : ℕ) {v w : L2d d}
    (hv : v ∈ polyWindow d C) (hw : w ∈ polyWindow d C) :
    Real.sqrt (hn m (v + w)).toReal ≤
      Real.sqrt (hn m v).toReal + Real.sqrt (hn m w).toReal := by
  have hsum_mem : v + w ∈ polyWindow d C := Submodule.add_mem _ hv hw
  have hadd : weightedCoefLp hd m C (v + w) hsum_mem =
      weightedCoefLp hd m C v hv + weightedCoefLp hd m C w hw := by
    apply lp.ext
    funext a
    simp [weightedCoefLp, coef_add, mul_add]
  have hnorm_eq : ∀ (u : L2d d) (hu : u ∈ polyWindow d C),
      Real.sqrt (hn m u).toReal = ‖weightedCoefLp hd m C u hu‖ := by
    intro u hu
    have h := ofReal_norm_sq_weightedCoefLp hd m C u hu
    have htoReal := congrArg ENNReal.toReal h
    rw [ENNReal.toReal_ofReal (sq_nonneg _)] at htoReal
    rw [← htoReal, Real.sqrt_sq (norm_nonneg _)]
  rw [hnorm_eq (v + w) hsum_mem, hnorm_eq v hv, hnorm_eq w hw, hadd]
  exact norm_add_le _ _

/-- A vector in a polynomial window has finite Hermite moment at every order. -/
lemma hn_ne_top_of_mem_polyWindow {d : ℕ} (hd : 0 < d) (m C : ℕ) {v : L2d d}
    (hv : v ∈ polyWindow d C) : hn m v ≠ ⊤ := by
  refine ne_top_of_le_ne_top ?_ (hn_polyWindow_le hd m C hv)
  rw [hn_zero_eq]
  exact ENNReal.mul_ne_top (ENNReal.pow_ne_top (ENNReal.natCast_ne_top _))
    ENNReal.ofReal_ne_top

/-- The square of the square-root Hermite moment is the Hermite moment itself on a
polynomial window. -/
lemma ofReal_sq_sqrt_hn {d : ℕ} (hd : 0 < d) (m C : ℕ) {v : L2d d}
    (hv : v ∈ polyWindow d C) :
    ENNReal.ofReal (Real.sqrt (hn m v).toReal ^ 2) = hn m v := by
  have hne := hn_ne_top_of_mem_polyWindow hd m C hv
  rw [Real.sq_sqrt ENNReal.toReal_nonneg]
  exact ENNReal.ofReal_toReal hne

lemma sqrt_hn_smul {d : ℕ} (m : ℕ) (c : ℂ) (v : L2d d) :
    Real.sqrt (hn m (c • v)).toReal = ‖c‖ * Real.sqrt (hn m v).toReal := by
  rw [hn_smul, ENNReal.toReal_mul, ENNReal.toReal_pow, toReal_enorm,
    Real.sqrt_mul (sq_nonneg ‖c‖), Real.sqrt_sq (norm_nonneg c)]

/-- Finite weighted triangle inequality for the square-root Hermite moment on a
polynomial window. -/
lemma sqrt_hn_sum_smul_le {d : ℕ} (hd : 0 < d) (m C : ℕ) {ι : Type*}
    (s : Finset ι) (c : ι → ℂ) (f : ι → L2d d)
    (hf : ∀ i ∈ s, f i ∈ polyWindow d C) :
    Real.sqrt (hn m (∑ i ∈ s, c i • f i)).toReal ≤
      ∑ i ∈ s, ‖c i‖ * Real.sqrt (hn m (f i)).toReal := by
  classical
  revert hf
  revert f
  revert c
  induction s using Finset.induction with
  | empty =>
      intro c f hf
      simp [hn_zero_vec]
  | insert i s hi ih =>
      intro c f hf
      have hfi : f i ∈ polyWindow d C := hf i (Finset.mem_insert_self i s)
      have hfs : ∀ j ∈ s, f j ∈ polyWindow d C :=
        fun j hj => hf j (Finset.mem_insert_of_mem hj)
      have hsum_mem : ∑ j ∈ s, c j • f j ∈ polyWindow d C :=
        Submodule.sum_mem _ fun j hj => Submodule.smul_mem _ _ (hfs j hj)
      have hins : Real.sqrt (hn m (c i • f i + ∑ j ∈ s, c j • f j)).toReal ≤
          Real.sqrt (hn m (c i • f i)).toReal +
            Real.sqrt (hn m (∑ j ∈ s, c j • f j)).toReal :=
        sqrt_hn_add_le hd m C (Submodule.smul_mem _ (c i) hfi) hsum_mem
      have hsm : Real.sqrt (hn m (c i • f i)).toReal =
          ‖c i‖ * Real.sqrt (hn m (f i)).toReal := sqrt_hn_smul m (c i) (f i)
      have hrec := ih c f hfs
      calc Real.sqrt (hn m (∑ j ∈ insert i s, c j • f j)).toReal
          = Real.sqrt (hn m (c i • f i + ∑ j ∈ s, c j • f j)).toReal := by
              rw [Finset.sum_insert hi]
        _ ≤ Real.sqrt (hn m (c i • f i)).toReal +
              Real.sqrt (hn m (∑ j ∈ s, c j • f j)).toReal := hins
        _ ≤ Real.sqrt (hn m (c i • f i)).toReal +
              ∑ j ∈ s, ‖c j‖ * Real.sqrt (hn m (f j)).toReal := by
              gcongr
        _ = ‖c i‖ * Real.sqrt (hn m (f i)).toReal +
              ∑ j ∈ s, ‖c j‖ * Real.sqrt (hn m (f j)).toReal := by rw [hsm]
        _ = ∑ j ∈ insert i s, ‖c j‖ * Real.sqrt (hn m (f j)).toReal := by
              rw [Finset.sum_insert hi]

set_option maxHeartbeats 800000 in
-- reason: composing the coefficient map with a flow derivative and applying Gronwall.
/-- **Grönwall bound for a weighted Hermite moment along a bounded-generator trajectory.**
If a curve `w` stays in `polyWindow d C`, solves `w' s = -i T w s`, and the generator `T`
satisfies the same-index moment estimate `√(hn m (T w s)) ≤ K √(hn m (w s))`, then
`√(hn m (w s)) ≤ √(hn m (w 0)) exp (K s)` on `[0, t]`. -/
theorem sqrt_hn_trajectory_le_exp {d : ℕ} (hd : 0 < d) (m C : ℕ)
    {T : L2d d →L[ℂ] L2d d} {w w' : ℝ → L2d d} {t K : ℝ}
    (hV : ∀ s, w s ∈ polyWindow d C)
    (hT : ∀ s, T (w s) ∈ polyWindow d C)
    (hderiv : ∀ s, HasDerivAt w (w' s) s)
    (hflow : ∀ s, w' s = (-Complex.I) • T (w s))
    (hgen : ∀ s ∈ Set.Icc (0 : ℝ) t,
      Real.sqrt (hn m (T (w s))).toReal ≤
        K * Real.sqrt (hn m (w s)).toReal) :
    ∀ s ∈ Set.Icc (0 : ℝ) t,
      Real.sqrt (hn m (w s)).toReal ≤
        Real.sqrt (hn m (w 0)).toReal * Real.exp (K * s) := by
  let L : L2d d →L[ℂ] lp (fun _ : Fin d →₀ ℕ => ℂ) 2 := weightedCoefCLM hd m C
  let F : ℝ → lp (fun _ : Fin d →₀ ℕ => ℂ) 2 := fun s => L (w s)
  let F' : ℝ → lp (fun _ : Fin d →₀ ℕ => ℂ) 2 := fun s => L (w' s)
  have hF_deriv : ∀ s, HasDerivAt F (F' s) s := by
    intro s
    have h := (L.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s (hderiv s)
    simpa [F, F', Function.comp_def] using h
  have hF_cont : ContinuousOn F (Set.Icc (0 : ℝ) t) :=
    (continuous_iff_continuousAt.mpr fun s => (hF_deriv s).continuousAt).continuousOn
  have hha : ‖F 0‖ ≤ Real.sqrt (hn m (w 0)).toReal := by
    rw [show F 0 = weightedCoefCLM hd m C (w 0) from rfl,
      ← sqrt_hn_eq_norm_weightedCoefCLM hd m C (hV 0)]
  have hbound : ∀ s ∈ Set.Ico (0 : ℝ) t,
      ‖F' s‖ ≤ K * ‖F s‖ + 0 := by
    intro s hs
    rw [add_zero]
    have hsIcc : s ∈ Set.Icc (0 : ℝ) t := ⟨hs.1, le_of_lt hs.2⟩
    have hF'norm : ‖F' s‖ = Real.sqrt (hn m (T (w s))).toReal := by
      have hF's : F' s = (-Complex.I) • L (T (w s)) := by
        simp [F', hflow s, map_smul]
      have hI : ‖(-Complex.I : ℂ)‖ = 1 := by simp
      rw [hF's, norm_smul, hI, one_mul,
        sqrt_hn_eq_norm_weightedCoefCLM hd m C (hT s)]
    have hFnorm : ‖F s‖ = Real.sqrt (hn m (w s)).toReal :=
      (sqrt_hn_eq_norm_weightedCoefCLM hd m C (hV s)).symm
    calc ‖F' s‖ = Real.sqrt (hn m (T (w s))).toReal := hF'norm
      _ ≤ K * Real.sqrt (hn m (w s)).toReal := hgen s hsIcc
      _ = K * ‖F s‖ := by rw [hFnorm]
  have hwithin : ∀ s ∈ Set.Ico (0 : ℝ) t,
      HasDerivWithinAt F (F' s) (Set.Ici s) s :=
    fun s _ => (hF_deriv s).hasDerivWithinAt
  have hg := norm_le_gronwallBound_of_norm_deriv_right_le
    (f := F) (f' := F') (δ := Real.sqrt (hn m (w 0)).toReal)
    (K := K) (ε := 0) (a := 0) (b := t) hF_cont hwithin hha hbound
  intro s hs
  have hs' := hg s hs
  rw [gronwallBound_ε0, sub_zero] at hs'
  have hFs_eq : Real.sqrt (hn m (w s)).toReal = ‖F s‖ := by
    simpa [F] using sqrt_hn_eq_norm_weightedCoefCLM hd m C (hV s)
  rw [hFs_eq]
  exact hs'

/-- **Lower semicontinuity of the weighted Hermite moment under `L²` convergence.**
If `f N → v` in `L²` and `hn m (f N) ≤ A` for every `N`, then `hn m v ≤ A`. -/
lemma hn_le_of_tendsto {d : ℕ} {f : ℕ → L2d d} {v : L2d d} {m : ℕ} {A : ℝ≥0∞}
    (hf : Filter.Tendsto f Filter.atTop (𝓝 v)) (h : ∀ N, hn m (f N) ≤ A) :
    hn m v ≤ A := by
  rw [hn, ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun s => ?_
  have hterm : ∀ a ∈ s, Filter.Tendsto
      (fun N => wt m a * ‖coef a (f N)‖ₑ ^ 2) Filter.atTop
      (𝓝 (wt m a * ‖coef a v‖ₑ ^ 2)) := by
    intro a _
    have hcoef : Filter.Tendsto (fun N => coef a (f N)) Filter.atTop
        (𝓝 (coef a v)) := by
      change Filter.Tendsto
        (fun N => inner ℂ (hermiteMvLp a) (f N)) Filter.atTop
        (𝓝 (inner ℂ (hermiteMvLp a) v))
      exact Filter.Tendsto.inner tendsto_const_nhds hf
    have hwt_ne : wt m a ≠ ∞ := ENNReal.pow_ne_top (ENNReal.natCast_ne_top _)
    exact ENNReal.Tendsto.const_mul (ENNReal.Tendsto.pow (n := 2) hcoef.enorm)
      (Or.inr hwt_ne)
  have hsum : Filter.Tendsto
      (fun N => ∑ a ∈ s, wt m a * ‖coef a (f N)‖ₑ ^ 2) Filter.atTop
      (𝓝 (∑ a ∈ s, wt m a * ‖coef a v‖ₑ ^ 2)) :=
    tendsto_finset_sum _ (fun a ha => hterm a ha)
  refine le_of_tendsto hsum ?_
  filter_upwards with N
  exact (ENNReal.sum_le_tsum s).trans (h N)

end NumberMomentChebyshev

end

end BookProof.Phi4
