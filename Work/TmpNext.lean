import BookProof.Qym.ChapterYangMillsK0ExcitationGap

open scoped ComplexConjugate
open BookProof.HermiteProductCore
open BookProof.Phi4
open BookProof.FarisLavine
open BookProof.FriedrichsExtension.FormDom
open BookProof.FriedrichsCanonical
open BookProof.SecondQuantizationFriedrichs

namespace BookProof.YangMillsK0ExcitationGap

/-- **A real top eigenvector of a positivity-improving operator has a nonnegative
unit eigenvector.** -/
theorem exists_l2Nonnegative_eigenvector_of_positivityImproving_realEigenvector
    {d : ℕ} {R : L2d d →L[ℂ] L2d d} {lam : ℝ}
    (hRpos : ∀ g : L2d d, L2Nonnegative g → g ≠ 0 → L2StrictlyPositive (R g))
    {ψ : L2d d} (hψreal : L2Real ψ) (hψne : ψ ≠ 0)
    (hψeig : R ψ = (lam : ℂ) • ψ)
    (hmax : ∀ x : L2d d, (inner ℂ x (R x)).re ≤ lam * ‖x‖ ^ 2) :
    ∃ φ : L2d d, ‖φ‖ = 1 ∧ L2Nonnegative φ ∧ R φ = (lam : ℂ) • φ := by
  have hnormψ : 0 < ‖ψ‖ := norm_pos_iff.mpr hψne
  let η : L2d d := ((‖ψ‖⁻¹ : ℝ) : ℂ) • ψ
  have hηreal : L2Real η := l2Real_smul_of_im_eq_zero (by simp) hψreal
  have hηnorm : ‖η‖ = 1 := by
    show ‖((‖ψ‖⁻¹ : ℝ) : ℂ) • ψ‖ = 1
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hnormψ)]
    exact inv_mul_cancel₀ (ne_of_gt hnormψ)
  have hηeig : R η = (lam : ℂ) • η := by
    show R (((‖ψ‖⁻¹ : ℝ) : ℂ) • ψ) = (lam : ℂ) • (((‖ψ‖⁻¹ : ℝ) : ℂ) • ψ)
    rw [map_smul, hψeig, smul_smul, smul_smul]
    rw [mul_comm ((‖ψ‖⁻¹ : ℝ) : ℂ) (lam : ℂ)]
  let p : L2d d := l2PosReal η
  let n : L2d d := l2NegReal η
  have hηdecomp : η = p - n := l2Real_eq_posReal_sub_negReal hηreal
  have hp_nonneg : L2Nonnegative p := l2PosReal_nonnegative η
  have hn_nonneg : L2Nonnegative n := l2NegReal_nonnegative η
  by_cases hp0 : p = 0
  · have hn_eq : n = -η := by
      have h : η = -n := by rw [hηdecomp, hp0]; simp
      have h' : -η = n := by rw [h]; simp
      exact h'.symm
    refine ⟨n, ?_, hn_nonneg, ?_⟩
    · rw [hn_eq, norm_neg, hηnorm]
    · rw [hn_eq, map_neg, hηeig, smul_neg]
  · by_cases hn0 : n = 0
    · refine ⟨η, hηnorm, ?_, hηeig⟩
      have hηp : η = p := by rw [hηdecomp, hn0, sub_zero]
      rw [hηp]
      exact hp_nonneg
    · exfalso
      have horth : inner ℂ p n = 0 := inner_l2PosReal_l2NegReal_eq_zero η
      have horth_re : (inner ℂ p n).re = 0 := by rw [horth]; simp
      let v : L2d d := p + n
      have hnorm_eq : ‖v‖ ^ 2 = ‖η‖ ^ 2 := by
        rw [show η = p - n from hηdecomp]
        rw [show v = p + n from rfl, norm_add_sq (𝕜 := ℂ) p n,
          norm_sub_sq (𝕜 := ℂ) p n]
        rw [show RCLike.re (K := ℂ) (inner ℂ p n) = 0 from by simpa using horth_re]
        ring
      have hpRpos : L2StrictlyPositive (R p) := hRpos p hp_nonneg hp0
      have hnRpos : L2StrictlyPositive (R n) := hRpos n hn_nonneg hn0
      have hcross1 : 0 < (inner ℂ (R p) n).re :=
        inner_re_pos_of_strict_positive_nonnegative hpRpos hn_nonneg hn0
      have hcross2 : 0 < (inner ℂ (R n) p).re :=
        inner_re_pos_of_strict_positive_nonnegative hnRpos hp_nonneg hp0
      have hB : 0 < (inner ℂ p (R n)).re := by
        have hre : (inner ℂ p (R n)).re = (inner ℂ (R n) p).re := by
          have h := congrArg Complex.re (inner_conj_symm p (R n))
          simp only [Complex.conj_re] at h
          exact h.symm
        rw [hre]
        exact hcross2
      have hC : 0 < (inner ℂ n (R p)).re := by
        have hre : (inner ℂ n (R p)).re = (inner ℂ (R p) n).re := by
          have h := congrArg Complex.re (inner_conj_symm n (R p))
          simp only [Complex.conj_re] at h
          exact h.symm
        rw [hre]
        exact hcross1
      have hdiff : (inner ℂ v (R v)).re - (inner ℂ η (R η)).re
          = 2 * ((inner ℂ p (R n)).re + (inner ℂ n (R p)).re) := by
        have hRv : R v = R p + R n := map_add R p n
        have hRη : R η = R p - R n := by
          rw [hηdecomp]
          exact map_sub R p n
        rw [hRv, hRη, hηdecomp]
        dsimp only [v]
        simp only [inner_sub_left, inner_sub_right, inner_add_left, inner_add_right,
          Complex.sub_re, Complex.add_re]
        ring
      have hdiff_pos : 0 < (inner ℂ v (R v)).re - (inner ℂ η (R η)).re := by
        rw [hdiff]
        have hsum : 0 < (inner ℂ p (R n)).re + (inner ℂ n (R p)).re :=
          add_pos hB hC
        linarith
      have hself : (inner ℂ η η).re = ‖η‖ ^ 2 :=
        BookProof.FriedrichsExtension.re_inner_self η
      have hinner_η : (inner ℂ η (R η)).re = lam * ‖η‖ ^ 2 := by
        rw [hηeig, inner_smul_right, Complex.re_ofReal_mul, hself]
      have hle := hmax v
      rw [hnorm_eq, ← hinner_η] at hle
      linarith

set_option maxHeartbeats 2000000 in
-- the concrete bridge unfolds the Friedrichs domain, resolvent, and operator
/-- **Step 3c bridge with a real unit eigenvector.**  Under a form gap `mu > 0`,
positivity improving of the concrete `k = 0` inner Friedrichs resolvent, and the
existence of a real-valued unit `mu`-eigenvector, the ground eigenspace at `mu`
is one-dimensional.  Nonnegativity of the eigenvector is not assumed. -/
theorem hasK0InnerSimpleGroundState_of_friedrichsResolvent_positivityImproving_realEigenvector
    (Nc : ℕ) (g : ℝ) (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) {mu : ℝ} (hmu : 0 < mu)
    (hgap : HasK0InnerFriedrichsFormGap Nc g fabc mu)
    (hRpos : ∀ f : L2d (3 * Nc), L2Nonnegative f → f ≠ 0 →
      L2StrictlyPositive ((friedrichsResolvent (ymK0PosSymOp Nc g fabc)) f))
    (hex : ∃ ψ : (ymK0InnerFriedrichsUSA Nc g fabc).domain,
      ‖(ψ : L2d (3 * Nc))‖ = 1 ∧
      (ymK0InnerFriedrichsUSA Nc g fabc).op ψ =
        (mu : ℂ) • (ψ : L2d (3 * Nc)) ∧
      L2Real (ψ : L2d (3 * Nc))) :
    HasK0InnerSimpleGroundState Nc g fabc mu := by
  let P := ymK0PosSymOp Nc g fabc
  let R := friedrichsResolvent P
  let A := ymK0InnerFriedrichsUSA Nc g fabc
  have hdense : Dense (P.dom : Set (L2d (3 * Nc))) := ymK0PosSymOp_dense Nc g fabc
  have hcore : ∀ x : P.dom, mu * ‖(x : L2d (3 * Nc))‖ ^ 2 ≤ quadForm P.op x := by
    intro x
    obtain ⟨hdom, hop⟩ :=
      (friedrichsOp_isPositiveSelfAdjointExtension P hdense).1 x
    have hx : (x : L2d (3 * Nc)) ∈ A.domain := by
      simpa only [A, ymK0InnerFriedrichsUSA, friedrichsUSA_domain] using hdom
    have hb := hgap ⟨(x : L2d (3 * Nc)), hx⟩
    have hquad : quadForm A.op ⟨(x : L2d (3 * Nc)), hx⟩ = quadForm P.op x := by
      simp only [quadForm]
      have hop' : A.op ⟨(x : L2d (3 * Nc)), hx⟩ = P.op x := by
        simpa only [A, ymK0InnerFriedrichsUSA, friedrichsUSA_op] using hop
      rw [hop']
    rwa [hquad] at hb
  have hmax : ∀ u : L2d (3 * Nc),
      (inner ℂ u (R u)).re ≤ (1 / (mu + 1)) * ‖u‖ ^ 2 :=
    friedrichsResolvent_numericalRange_bound P hmu.le hcore
  obtain ⟨ψ, hψnorm, hψeig, hψreal⟩ := hex
  have hψne : (ψ : L2d (3 * Nc)) ≠ 0 := by
    intro hzero
    rw [hzero] at hψnorm
    simp at hψnorm
  have hψeigR : R (ψ : L2d (3 * Nc)) =
      ((1 / (mu + 1) : ℝ) : ℂ) • (ψ : L2d (3 * Nc)) := by
    have hyeig : friedrichsOp P hdense ψ = (mu : ℂ) • (ψ : L2d (3 * Nc)) := by
      simpa only [A, ymK0InnerFriedrichsUSA, friedrichsUSA_op] using hψeig
    have h := friedrichsOp_eigen_to_resolvent_eigen P hdense
      (by linarith : mu + 1 ≠ 0) hyeig
    simpa only [R] using h
  obtain ⟨φ, hφnorm, hφnonneg, hφeigR⟩ :=
    exists_l2Nonnegative_eigenvector_of_positivityImproving_realEigenvector hRpos
      hψreal hψne hψeigR hmax
  let u : L2d (3 * Nc) := ((mu + 1 : ℝ) : ℂ) • φ
  have hRu : R u = φ := by
    show R (((mu + 1 : ℝ) : ℂ) • φ) = φ
    rw [map_smul, hφeigR, smul_smul]
    have hc : ((mu + 1 : ℝ) : ℂ) * ((1 / (mu + 1) : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul]
      have hreal : (mu + 1 : ℝ) * (1 / (mu + 1)) = 1 := by
        field_simp
      rw [hreal, Complex.ofReal_one]
    rw [hc, one_smul]
  let y : friedrichsDomain P :=
    ⟨R u, resolvent_mem_friedrichsDomain P u⟩
  have hycoe : (y : L2d (3 * Nc)) = φ := hRu
  have hyop : friedrichsOp P hdense y = (mu : ℂ) • (y : L2d (3 * Nc)) := by
    have hyeq : (⟨friedrichsResolvent P u,
        resolvent_mem_friedrichsDomain P u⟩ : friedrichsDomain P) = y := rfl
    have h := friedrichsOp_resolvent P hdense u
    rw [hyeq] at h
    rw [h, hycoe]
    show ((mu + 1 : ℝ) : ℂ) • φ - R u = (mu : ℂ) • φ
    rw [hRu]
    rw [← sub_smul]
    congr 1
    push_cast
    ring
  have hφmem : φ ∈ friedrichsDomain P := by
    rw [← hycoe]
    exact y.2
  let yφ : friedrichsDomain P := ⟨φ, hφmem⟩
  have hyφ_eq : yφ = y := Subtype.ext hycoe.symm
  have hyφop : friedrichsOp P hdense yφ = (mu : ℂ) • φ := by
    rw [hyφ_eq]
    rw [hyop, hycoe]
  let ψA : A.domain :=
    ⟨φ, by simpa only [A, ymK0InnerFriedrichsUSA, friedrichsUSA_domain] using hφmem⟩
  have hψAeig : A.op ψA = (mu : ℂ) • (ψA : L2d (3 * Nc)) := by
    have h : A.op ψA = friedrichsOp P hdense yφ := by
      simp only [A, ymK0InnerFriedrichsUSA, friedrichsUSA_op, ψA, yφ, P]
    rw [h, hyφop]
  exact hasK0InnerSimpleGroundState_of_friedrichsResolvent_positivityImproving_concrete
    Nc g fabc hmu hgap hRpos ⟨ψA, hφnorm, hψAeig, hφnonneg⟩

end BookProof.YangMillsK0ExcitationGap
