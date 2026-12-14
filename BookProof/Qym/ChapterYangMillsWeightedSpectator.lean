import BookProof.Qym.ChapterYangMillsStreamTrace

/-! # Two-mode confinement after a change of density

The flat estimate is uniform in the background connection. Retaining a fraction of a
nonnegative kinetic form allows an arbitrarily large finite density loss per unit mass.
-/

namespace BookProof.YangMillsGaussDilation

open MeasureTheory Filter
open scoped SchwartzMap ContDiff Matrix Topology

noncomputable section

abbrev Plane := ℝ × ℝ

private theorem slice_support {f : Plane → ℝ} (hf : HasCompactSupport f) (s : ℝ) :
    HasCompactSupport (fun t => f (s, t)) := by
  apply hf.comp_isClosedEmbedding
  refine ⟨isEmbedding_prodMkRight s, ?_⟩
  have he : Set.range (Prod.mk s : ℝ → Plane) = Prod.fst ⁻¹' {s} := by
    ext ⟨x, y⟩
    simp [eq_comm]
  rw [he]
  exact isClosed_singleton.preimage continuous_fst

private theorem slice_support' {f : Plane → ℝ} (hf : HasCompactSupport f) (t : ℝ) :
    HasCompactSupport (fun s => f (s, t)) := by
  apply hf.comp_isClosedEmbedding
  refine ⟨isEmbedding_prodMkLeft t, ?_⟩
  have he : Set.range (fun s : ℝ => (s, t)) = Prod.snd ⁻¹' {t} := by
    ext ⟨x, y⟩
    simp [eq_comm]
  rw [he]
  exact isClosed_singleton.preimage continuous_snd

/-- The zero gauge parameter bounds the quotient metric on every velocity. -/
theorem horizontalSq_le_fieldMass (g : ℝ) (A V : Field) : horizontalSq g A V ≤ fieldMass V := by
  have hn (param : Gauge) : 0 ≤ tangentCost g A V param := Finset.sum_nonneg fun i _ =>
    Finset.sum_nonneg fun a _ => integral_nonneg fun _ => sq_nonneg _
  apply ciInf_le_of_le ⟨0, Set.forall_mem_range.mpr hn⟩ (0 : Gauge)
  have he (i a : Fin 3) : gauss g A 0 i a = 0 := by
    ext x
    fin_cases a <;> simp [gauss, bracket_apply, cross_apply, Matrix.cons_val]
  simp [tangentCost, he, fieldMass]

/-- A compact gauge parameter with a nonzero gauge velocity at every background.
Its own colour component is independent of the commutator with the connection. -/
theorem exists_positive_gauge_velocity (g : ℝ) (A : Field) :
    ∃ η : Gauge, 0 < fieldMass (gauss g A η) := by
  let η : Gauge := ![testStream, 0, 0]
  have hx : gauss g A η 1 0 0 = 1 := gauge_velocity_origin_derivative g A
  exact ⟨η, fieldMass_pos_of_component _ 1 0 0 (by rw [hx]; exact one_ne_zero)⟩

private theorem fieldMass_le_twice (X V : Field) :
    fieldMass X ≤ 2 * fieldMass V + 2 * fieldMass (V-X) := by
  have point (x v : Profile) : mass x ≤ 2*mass v + 2*mass (v-x) := by
    have h := integral_mono (x.memLp 2).integrable_sq (((v.memLp 2).integrable_sq.const_mul 2).add
      (((v-x).memLp 2).integrable_sq.const_mul 2)) (fun p => by
        change (x p)^2 ≤ 2*(v p)^2 + 2*((v-x) p)^2
        simp only [SchwartzMap.sub_apply]
        nlinarith only [sq_nonneg (2*v p-x p)])
    simp only [Pi.add_apply, integral_add ((v.memLp 2).integrable_sq.const_mul 2)
      (((v-x).memLp 2).integrable_sq.const_mul 2), integral_const_mul] at h
    exact h
  simp only [fieldMass, Pi.sub_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun a _ => point (X i a) (V i a)

/-- Approximating one genuine gauge direction in ambient mass rules out every
uniform positive horizontal-to-ambient metric comparison on those velocities. -/
theorem gauge_approximation_obstructs_metric_floor (g : ℝ) (A : Field) (η : Gauge)
    (trial : Set Field) (hη : 0 < fieldMass (gauss g A η))
    (happrox : ∀ ε : ℝ, 0 < ε → ∃ V ∈ trial, fieldMass (V - gauss g A η) < ε)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ V ∈ trial, 0 < fieldMass V ∧ horizontalSq g A V < δ * fieldMass V := by
  let X := gauss g A η
  let m := fieldMass X
  have hm : 0 < m := hη
  obtain ⟨V, hV, he⟩ := happrox (min (m/4) (δ*(m/4))) (lt_min (by positivity) (by positivity))
  obtain ⟨he₁, he₂⟩ := lt_min_iff.mp he
  have hmass := fieldMass_le_twice X V
  change m ≤ 2*fieldMass V + 2*fieldMass (V-X) at hmass
  change fieldMass (V-X) < m/4 at he₁
  have hpos : m/4 < fieldMass V := by linarith
  have hor : horizontalSq g A V ≤ fieldMass (V-X) := by
    have nonneg (param : Gauge) : 0 ≤ tangentCost g A V param := Finset.sum_nonneg fun i _ =>
      Finset.sum_nonneg fun a _ => integral_nonneg fun _ => sq_nonneg _
    exact ciInf_le ⟨0, Set.forall_mem_range.mpr nonneg⟩ η
  exact ⟨V, hV, lt_trans (by positivity) hpos,
    hor.trans_lt (he₂.trans (mul_lt_mul_of_pos_left hpos hδ))⟩

private theorem cotangent_test {n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ) (hG : G.PosDef)
    (p v : Amplitudes n) : 2 * (p ⬝ᵥ v) - v ⬝ᵥ G *ᵥ v ≤ p ⬝ᵥ G⁻¹ *ᵥ p := by
  let w := G⁻¹ *ᵥ p
  have hw : G *ᵥ w = p := by
    rw [show G *ᵥ w = (G * G⁻¹) *ᵥ p from Matrix.mulVec_mulVec _ _ _,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det G).mp hG.isUnit), Matrix.one_mulVec]
  have hsym : G.transpose = G := by simpa [Matrix.IsHermitian] using hG.isHermitian
  have hcross : w ⬝ᵥ G *ᵥ v = p ⬝ᵥ v := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hsym, hw]
  have h := hG.posSemidef.dotProduct_mulVec_nonneg (w - v)
  simp only [star_trivial, Matrix.mulVec_sub, hw, sub_dotProduct, dotProduct_sub, hcross] at h
  change _ ≤ p ⬝ᵥ w
  rw [dotProduct_comm w p, dotProduct_comm v p] at h
  linarith

/-- Two component derivatives are controlled in the full inverse chart metric.
Other columns may overlap either mode. The hypothesis is ambient orthogonality in
the form of the squared length of their two-mode span. -/
theorem horizontal_cotangent_two {n : ℕ} (g : ℝ) (U : Fin n → Field) (q : Amplitudes n)
    (G : Matrix (Fin n) (Fin n) ℝ) (hrep : RepresentsMetric g U q G) (hG : G.PosDef)
    (i j : Fin n) (M N : ℝ) (hM : 0 < M) (hN : 0 < N)
    (horth : ∀ s t : ℝ, fieldMass (s • U i + t • U j) = M*s^2 + N*t^2)
    (p : Amplitudes n) : (p i)^2/M + (p j)^2/N ≤ p ⬝ᵥ G⁻¹ *ᵥ p := by
  let s := p i / M
  let t := p j / N
  let v : Amplitudes n := Pi.single i s + Pi.single j t
  have hpacket : packet U v = s • U i + t • U j := by
    simp [packet, v, Pi.single_apply, add_smul, ite_smul, Finset.sum_add_distrib]
  have hv := horizontalSq_le_fieldMass g (packet U q) (packet U v)
  rw [← hrep v, hpacket, horth] at hv
  have ht := cotangent_test G hG p v
  have hdot : p ⬝ᵥ v = p i * s + p j * t := by simp [v, dotProduct_add, dotProduct_single]
  rw [hdot] at ht
  calc
    _ = 2 * (p i * s + p j * t) - (M*s^2 + N*t^2) := by
      dsimp [s, t]
      field_simp [hM.ne', hN.ne']
      ring
    _ ≤ _ := by linarith only [hv, ht]

/-- Distinct colours give the required diagonal ambient Gram matrix. -/
theorem colourPart_span_mass (a b : Fin 3) (hab : a ≠ b) (S T : Field) (s t : ℝ) :
    fieldMass (s • colourPart a S + t • colourPart b T) =
      fieldMass (colourPart a S)*s^2 + fieldMass (colourPart b T)*t^2 := by
  have scale (c : ℝ) (u : Profile) : mass (c • u) = c^2 * mass u := by
    simp [mass, mul_pow, integral_const_mul]
  have component (i j : Fin 3) : mass (s • colourPart a S i j + t • colourPart b T i j) =
      mass (colourPart a S i j)*s^2 + mass (colourPart b T i j)*t^2 := by
    by_cases h : j = a
    · subst j
      simp [colourPart, hab, scale, show mass 0 = 0 by simp [mass], mul_comm]
    · by_cases h' : j = b <;>
        simp [colourPart, h, h', Ne.symm hab, scale, show mass 0 = 0 by simp [mass], mul_comm]
  simp only [fieldMass, Pi.add_apply, Pi.smul_apply, component, Finset.sum_add_distrib,
    ← Finset.sum_mul]

/-- The full local Gauss metric on the widened plane is the same diagonal matrix times
the spatial width, at every amplitude. -/
theorem nestedStreamPlane_widen_metric (L : ℝ) (hL : 0 < L) (g s t u v : ℝ) :
    let c := (Units.mk0 L hL.ne')⁻¹
    horizontalSq g (dilate c (nestedStreamPlane s t)) (dilate c (nestedStreamPlane u v)) =
      L * (fieldMass (colourPart 0 (streamField outerStream)) * u ^ 2 +
        fieldMass (colourPart 1 (streamField testStream)) * v ^ 2) := by
  dsimp only
  rw [horizontalSq_widen L hL, nestedStreamPlane_horizontal]
  exact congrArg (L * ·) (colourPart_span_mass 0 1 (by decide) _ _ u v)

/-- Coordinate derivative in a fixed direction of the two-mode plane. -/
def planeDeriv (d : Plane) (u : Plane → ℝ) (p : Plane) : ℝ := fderiv ℝ u p d

private theorem deriv_slice {u : Plane → ℝ} (h : Differentiable ℝ u) (s t : ℝ) :
    deriv (fun v => u (s, v)) t = planeDeriv (0, 1) u (s, t) := by
  exact ((h (s, t)).hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_const t s).prodMk (hasDerivAt_id t))).deriv

private theorem deriv_slice' {u : Plane → ℝ} (h : Differentiable ℝ u) (s t : ℝ) :
    deriv (fun v => u (v, t)) s = planeDeriv (1, 0) u (s, t) := by
  exact ((h (s, t)).hasFDerivAt.comp_hasDerivAt s
    ((hasDerivAt_id s).prodMk (hasDerivAt_const s t))).deriv

private theorem integrable_sq {u : Plane → ℝ} (hc : Continuous u) (hs : HasCompactSupport u) :
    Integrable fun p => (u p)^2 :=
  (hc.pow 2).integrable_of_hasCompactSupport (by simpa only [sq] using hs.mul_left (f := u))

private theorem compact_energy {u : Plane → ℝ} (hs : HasCompactSupport u)
    (hc : Continuous u) {V : Plane → ℝ} (hV : Continuous V) :
    Integrable fun p => V p * (u p)^2 := by
  apply (hV.mul (hc.pow 2)).integrable_of_hasCompactSupport
  simpa only [sq] using (hs.mul_left (f := u)).mul_left (f := V)

private theorem deriv_energy {u : Plane → ℝ} (hc : ContDiff ℝ ∞ u) (hs : HasCompactSupport u)
    (d : Plane) : Integrable fun p => (planeDeriv d u p)^2 := by
  apply integrable_sq _ (hs.fderiv_apply ℝ d)
  exact (hc.continuous_fderiv (by simp)).clm_apply continuous_const

private theorem continuous_spectator_magnetic (g : ℝ) (A S T : Field) (hS : CommutingMode S)
    (hT : CommutingMode T) : Continuous (fun p : Plane => magnetic g (A + p.1 • S + p.2 • T)) := by
  change Continuous (fun p : Plane => magneticNormSq (curvature g (A + p.1 • S + p.2 • T)))
  simp_rw [curvature_two_modes g A S T hS hT]
  exact continuous_magneticNormSq.comp (by fun_prop)

private theorem integrate_slices {f h : Plane → ℝ} (hf : Integrable f) (hh : Integrable h)
    (hle : ∀ s : ℝ, (∫ t, f (s, t)) ≤ ∫ t, h (s, t)) : (∫ p, f p) ≤ ∫ p, h p := by
  rw [Measure.volume_eq_prod] at hf hh ⊢
  rw [integral_prod f hf, integral_prod h hh]
  exact integral_mono hf.integral_prod_left hh.integral_prod_left hle

private theorem integrate_slices' {f h : Plane → ℝ} (hf : Integrable f) (hh : Integrable h)
    (hle : ∀ t : ℝ, (∫ s, f (s, t)) ≤ ∫ s, h (s, t)) : (∫ p, f p) ≤ ∫ p, h p := by
  rw [Measure.volume_eq_prod] at hf hh ⊢
  rw [integral_prod_symm f hf, integral_prod_symm h hh]
  exact integral_mono hf.integral_prod_right hh.integral_prod_right hle

/-- Any smooth compactly supported real amplitude, including a correlated two-mode trial.
The free scale r lets the two kinetic coefficients be chosen independently. -/
theorem flat_spectator_plane (g : ℝ) (A S T : Field) (hS : CommutingMode S)
    (hT : CommutingMode T) (u : Plane → ℝ) (hu : ContDiff ℝ ∞ u) (hs : HasCompactSupport u)
    {r b m : ℝ} (hr : 0 < r) (hm : 0 ≤ m)
    (hscale : 2 * m / r ≤ b * Real.sqrt (magneticNormSq (mixedCurvature g S T))) :
    m * (∫ p, (u p)^2) ≤ (m*r^2) * (∫ p, (planeDeriv (1, 0) u p)^2) +
      b^2 * (∫ p, (planeDeriv (0, 1) u p)^2) +
      ∫ p : Plane, magnetic g (A + p.1 • S + p.2 • T) * (u p)^2 := by
  have hucont := hu.continuous
  let V (p : Plane) := magnetic g (A + p.1 • S + p.2 • T)
  let k := Real.sqrt (magneticNormSq (mixedCurvature g S T))
  obtain ⟨c, hc⟩ := spectator_fiber_confinement g A S T hS hT b
  let W (p : Plane) := |p.1-c| * (u p)^2
  have hW : Integrable W := compact_energy hs hu.continuous (by fun_prop)
  have hV : Continuous V := continuous_spectator_magnetic g A S T hS hT
  have hpot := compact_energy hs hu.continuous hV
  have hx := deriv_energy hu hs (1, 0)
  have hy := deriv_energy hu hs (0, 1)
  have hu' := hu.differentiable (by simp)
  have lin := integrate_slices' (integrable_sq hu.continuous hs)
    ((hx.const_mul (r^2)).add (hW.const_mul (2/r))) (by
      intro t
      have hsm : ContDiff ℝ ∞ (fun s : ℝ => u (s, t)) := hu.comp (by fun_prop)
      have hsup := slice_support' hs t
      have hD : Integrable (fun s => (planeDeriv (1, 0) u (s, t))^2) := by
        simp_rw [← deriv_slice' hu']
        exact ((hsm.continuous_deriv (by simp)).pow 2).integrable_of_hasCompactSupport
          (by simpa only [sq] using hsup.deriv.mul_left (f := deriv (fun s => u (s, t))))
      have hW' : Integrable (fun s => W (s, t)) := by
        have hcw : Continuous (fun s => W (s, t)) := by dsimp [W]; fun_prop
        apply hcw.integrable_of_hasCompactSupport
        simpa only [W, sq] using
          (hsup.mul_left (f := fun s => u (s, t))).mul_left (f := fun s => |s-c|)
      simp only [Pi.add_apply, integral_add (hD.const_mul _) (hW'.const_mul _), integral_const_mul]
      simpa only [deriv_slice' hu', W] using flat_linear_well _ (hsm.of_le (by simp)) hsup c r hr)
  have osc := integrate_slices (hW.const_mul (b*k)) ((hy.const_mul (b^2)).add hpot) (by
    intro s
    have hsm : ContDiff ℝ ∞ (fun t : ℝ => u (s, t)) := hu.comp (by fun_prop)
    have hsup := slice_support hs s
    let wave := hsup.toSchwartzMap hsm
    have h := hc s wave hsup
    have hD : Integrable (fun t => (planeDeriv (0, 1) u (s, t))^2) := by
      simp_rw [← deriv_slice hu']
      exact ((hsm.continuous_deriv (by simp)).pow 2).integrable_of_hasCompactSupport
        (by simpa only [sq] using hsup.deriv.mul_left (f := deriv (fun t => u (s, t))))
    have hV' : Integrable (fun t => V (s, t) * (u (s, t))^2) := by
      have hcv := (hV.comp (Continuous.prodMk_right s)).mul (hsm.continuous.pow 2)
      apply hcv.integrable_of_hasCompactSupport
      simpa only [sq] using
        (hsup.mul_left (f := fun t => u (s, t))).mul_left (f := fun t => V (s, t))
    change b * (k * |s-c|) * (∫ t, (u (s,t))^2) ≤ b^2 * (∫ t, (deriv (fun z => u (s,z)) t)^2) +
      ∫ t, V (s,t) * (u (s,t))^2 at h
    simp only [Pi.add_apply, integral_add (hD.const_mul _) hV', W, integral_const_mul]
    simpa only [deriv_slice hu', mul_assoc] using h)
  simp only [Pi.add_apply, integral_add (hx.const_mul _) (hW.const_mul _),
    integral_const_mul] at lin
  simp only [Pi.add_apply, integral_add (hy.const_mul _) hpot, integral_const_mul] at osc
  have hcost := mul_le_mul_of_nonneg_right hscale
    (show 0 ≤ ∫ p, W p from integral_nonneg fun _ => mul_nonneg (abs_nonneg _) (sq_nonneg _))
  change (2*m/r) * _ ≤ (b*k) * _ at hcost
  change _ ≤ _ + _ + ∫ p, V p * (u p)^2
  simp only [div_eq_mul_inv] at lin hcost
  linarith only [mul_le_mul_of_nonneg_left lin hm, hcost, osc]

/-- The optimized cube-root constant of the flat two-coordinate form. With kinetic
coefficients `α`, `β` and mixed-curvature norm `K`, the largest coefficient admissible in
`flat_spectator_plane` is `(αβK/4)^{1/3}`: the choices `r = √(α/m)`, `b = √β` turn the
scale hypothesis `2m/r ≤ b√K` into `4m³ ≤ αβK`, which holds with equality at that `m`.
This is the constant stated in `softmodes.md`, now a named theorem. -/
theorem flat_spectator_plane_cbrt (g : ℝ) (A S T : Field) (hS : CommutingMode S)
    (hT : CommutingMode T) (u : Plane → ℝ) (hu : ContDiff ℝ ∞ u) (hs : HasCompactSupport u)
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hK : 0 < magneticNormSq (mixedCurvature g S T)) :
    (α * β * magneticNormSq (mixedCurvature g S T) / 4) ^ (1 / 3 : ℝ) *
        (∫ p, (u p) ^ 2) ≤
      α * (∫ p, (planeDeriv (1, 0) u p) ^ 2) +
      β * (∫ p, (planeDeriv (0, 1) u p) ^ 2) +
      ∫ p : Plane, magnetic g (A + p.1 • S + p.2 • T) * (u p) ^ 2 := by
  let K := magneticNormSq (mixedCurvature g S T)
  let m := (α * β * K / 4) ^ (1 / 3 : ℝ)
  let r := Real.sqrt (α / m)
  let b := Real.sqrt β
  let k := Real.sqrt K
  have hK' : 0 < K := hK
  have hbase : 0 ≤ α * β * K / 4 := by positivity
  have hm : 0 < m := Real.rpow_pos_of_pos (by positivity) _
  have hm3 : m ^ 3 = α * β * K / 4 := by
    have h := Real.rpow_inv_natCast_pow (x := α * β * K / 4) hbase
      (by norm_num : (3 : ℕ) ≠ 0)
    simpa [m, show (1 / 3 : ℝ) = ((3 : ℕ) : ℝ)⁻¹ by norm_num] using h
  have hr : 0 < r := Real.sqrt_pos.2 (div_pos hα hm)
  have hr2 : r ^ 2 = α / m := Real.sq_sqrt (div_nonneg hα.le hm.le)
  have hb : 0 < b := Real.sqrt_pos.2 hβ
  have hb2 : b ^ 2 = β := Real.sq_sqrt hβ.le
  have hk : 0 < k := Real.sqrt_pos.2 hK'
  have hk2 : k ^ 2 = K := Real.sq_sqrt hK'.le
  have hsq : (r * (b * k)) ^ 2 = (2 * m) ^ 2 := by
    rw [mul_pow, mul_pow, hr2, hb2, hk2]
    field_simp
    nlinarith only [hm3]
  have hrb : r * (b * k) = 2 * m := by
    have hnonneg : 0 ≤ r * (b * k) := by positivity
    rcases (sq_eq_sq_iff_eq_or_eq_neg.mp hsq) with h | h
    · exact h
    · have : 0 ≤ -(2 * m) := h ▸ hnonneg
      linarith
  have hscale : 2 * m / r ≤ b * k := by
    rw [← hrb, mul_div_cancel_left₀ _ hr.ne']
  have hf := flat_spectator_plane g A S T hS hT u hu hs hr hm.le hscale
  have hmr : m * r ^ 2 = α := by
    rw [hr2]
    field_simp
  rw [hmr] at hf
  simpa [m, K, hb2] using hf

/-- Real derivative in a fixed direction of a complex-valued plane amplitude. -/
def complexPlaneDeriv (d : Plane) (u : Plane → ℂ) (p : Plane) : ℂ := fderiv ℝ u p d

/-- The complex derivative splits into the derivatives of the real and imaginary parts. -/
theorem complexPlaneDeriv_eq (u : Plane → ℂ) (hu : Differentiable ℝ u) (d : Plane) (p : Plane) :
    complexPlaneDeriv d u p =
      (planeDeriv d (fun q => (u q).re) p : ℂ) +
      (planeDeriv d (fun q => (u q).im) p : ℂ) * Complex.I := by
  have hre : fderiv ℝ (fun q => (u q).re) p = Complex.reCLM.comp (fderiv ℝ u p) := by
    have h := (Complex.reCLM.hasFDerivAt.comp p (hu p).hasFDerivAt).fderiv
    simpa using h
  have him : fderiv ℝ (fun q => (u q).im) p = Complex.imCLM.comp (fderiv ℝ u p) := by
    have h := (Complex.imCLM.hasFDerivAt.comp p (hu p).hasFDerivAt).fderiv
    simpa using h
  apply Complex.ext
  · simp [complexPlaneDeriv, planeDeriv, hre]
  · simp [complexPlaneDeriv, planeDeriv, him]

/-- The squared complex derivative is the sum of the squared real and imaginary
derivatives. -/
theorem normSq_complexPlaneDeriv (u : Plane → ℂ) (hu : Differentiable ℝ u)
    (d : Plane) (p : Plane) :
    Complex.normSq (complexPlaneDeriv d u p) =
      (planeDeriv d (fun q => (u q).re) p)^2 +
      (planeDeriv d (fun q => (u q).im) p)^2 := by
  rw [complexPlaneDeriv_eq u hu d p]
  simp [Complex.normSq_apply, sq]

/-- The parametric flat spectator estimate for complex amplitudes.  Splitting into real
and imaginary parts and applying `flat_spectator_plane` to each gives the same `r`, `b`,
`m` parameters, because mass, kinetic energy and magnetic energy each add. -/
private theorem flat_spectator_plane_complex_param (g : ℝ) (A S T : Field)
    (hS : CommutingMode S) (hT : CommutingMode T) (u : Plane → ℂ) (hu : ContDiff ℝ ∞ u)
    (hs : HasCompactSupport u) {r b m : ℝ} (hr : 0 < r) (hm : 0 ≤ m)
    (hscale : 2 * m / r ≤ b * Real.sqrt (magneticNormSq (mixedCurvature g S T))) :
    m * (∫ p, Complex.normSq (u p)) ≤
      (m * r ^ 2) * (∫ p, Complex.normSq (complexPlaneDeriv (1, 0) u p)) +
      b ^ 2 * (∫ p, Complex.normSq (complexPlaneDeriv (0, 1) u p)) +
      ∫ p : Plane, magnetic g (A + p.1 • S + p.2 • T) * Complex.normSq (u p) := by
  let v : Plane → ℝ := fun p => (u p).re
  let w : Plane → ℝ := fun p => (u p).im
  have hv : ContDiff ℝ ∞ v := by
    have h := Complex.reCLM.contDiff.comp hu
    simpa [v, Function.comp_def] using h
  have hw : ContDiff ℝ ∞ w := by
    have h := Complex.imCLM.contDiff.comp hu
    simpa [w, Function.comp_def] using h
  have hsv : HasCompactSupport v := by
    have h := hs.comp_left (g := Complex.reCLM) (by simp)
    simpa [v, Function.comp_def] using h
  have hsw : HasCompactSupport w := by
    have h := hs.comp_left (g := Complex.imCLM) (by simp)
    simpa [w, Function.comp_def] using h
  have hV : Continuous (fun p : Plane => magnetic g (A + p.1 • S + p.2 • T)) :=
    continuous_spectator_magnetic g A S T hS hT
  have hu' := hu.differentiable (by simp)
  have hmass : (∫ p, Complex.normSq (u p)) =
      (∫ p, (v p)^2) + ∫ p, (w p)^2 := by
    rw [← integral_add (integrable_sq hv.continuous hsv) (integrable_sq hw.continuous hsw)]
    apply integral_congr_ae
    filter_upwards with p
    simp [v, w, Complex.normSq_apply, sq]
  have hkin (d : Plane) : (∫ p, Complex.normSq (complexPlaneDeriv d u p)) =
      (∫ p, (planeDeriv d v p)^2) + ∫ p, (planeDeriv d w p)^2 := by
    rw [← integral_add (deriv_energy hv hsv d) (deriv_energy hw hsw d)]
    apply integral_congr_ae
    filter_upwards with p
    simp [v, w, normSq_complexPlaneDeriv u hu' d p]
  have hmag : (∫ p : Plane, magnetic g (A + p.1 • S + p.2 • T) * Complex.normSq (u p)) =
      (∫ p, magnetic g (A + p.1 • S + p.2 • T) * (v p)^2) +
      ∫ p, magnetic g (A + p.1 • S + p.2 • T) * (w p)^2 := by
    rw [← integral_add (compact_energy hsv hv.continuous hV)
      (compact_energy hsw hw.continuous hV)]
    apply integral_congr_ae
    filter_upwards with p
    simp [v, w, Complex.normSq_apply, sq, mul_add]
  have hv' := flat_spectator_plane g A S T hS hT v hv hsv hr hm hscale
  have hw' := flat_spectator_plane g A S T hS hT w hw hsw hr hm hscale
  rw [hmass, hkin, hkin, hmag]
  ring_nf at hv' hw' ⊢
  linarith only [hv', hw']

/-- The flat spectator estimate for complex amplitudes.  Applying the real estimate to
the real and imaginary parts gives the same constant, because mass, kinetic energy and
magnetic energy each add over the two parts. -/
theorem flat_spectator_plane_complex (g : ℝ) (A S T : Field) (hS : CommutingMode S)
    (hT : CommutingMode T) (u : Plane → ℂ) (hu : ContDiff ℝ ∞ u) (hs : HasCompactSupport u)
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hK : 0 < magneticNormSq (mixedCurvature g S T)) :
    (α * β * magneticNormSq (mixedCurvature g S T) / 4) ^ (1 / 3 : ℝ) *
        (∫ p, Complex.normSq (u p)) ≤
      α * (∫ p, Complex.normSq (complexPlaneDeriv (1, 0) u p)) +
      β * (∫ p, Complex.normSq (complexPlaneDeriv (0, 1) u p)) +
      ∫ p : Plane, magnetic g (A + p.1 • S + p.2 • T) * Complex.normSq (u p) := by
  let K := magneticNormSq (mixedCurvature g S T)
  let m := (α * β * K / 4) ^ (1 / 3 : ℝ)
  let r := Real.sqrt (α / m)
  let b := Real.sqrt β
  let k := Real.sqrt K
  have hK' : 0 < K := hK
  have hbase : 0 ≤ α * β * K / 4 := by positivity
  have hm : 0 < m := Real.rpow_pos_of_pos (by positivity) _
  have hm3 : m ^ 3 = α * β * K / 4 := by
    have h := Real.rpow_inv_natCast_pow (x := α * β * K / 4) hbase
      (by norm_num : (3 : ℕ) ≠ 0)
    simpa [m, show (1 / 3 : ℝ) = ((3 : ℕ) : ℝ)⁻¹ by norm_num] using h
  have hr : 0 < r := Real.sqrt_pos.2 (div_pos hα hm)
  have hr2 : r ^ 2 = α / m := Real.sq_sqrt (div_nonneg hα.le hm.le)
  have hb : 0 < b := Real.sqrt_pos.2 hβ
  have hb2 : b ^ 2 = β := Real.sq_sqrt hβ.le
  have hk : 0 < k := Real.sqrt_pos.2 hK'
  have hk2 : k ^ 2 = K := Real.sq_sqrt hK'.le
  have hsq : (r * (b * k)) ^ 2 = (2 * m) ^ 2 := by
    rw [mul_pow, mul_pow, hr2, hb2, hk2]
    field_simp
    nlinarith only [hm3]
  have hrb : r * (b * k) = 2 * m := by
    have hnonneg : 0 ≤ r * (b * k) := by positivity
    rcases (sq_eq_sq_iff_eq_or_eq_neg.mp hsq) with h | h
    · exact h
    · have : 0 ≤ -(2 * m) := h ▸ hnonneg
      linarith
  have hscale : 2 * m / r ≤ b * k := by
    rw [← hrb, mul_div_cancel_left₀ _ hr.ne']
  have hf := flat_spectator_plane_complex_param g A S T hS hT u hu hs hr hm.le hscale
  have hmr : m * r ^ 2 = α := by
    rw [hr2]
    field_simp
  rw [hmr] at hf
  simpa [m, K, hb2] using hf

/-- The noncommuting horizontal plane with its induced metric and volume at fixed width.
The volume factor is constant and cancels from the form inequality. -/
theorem nestedStreamPlane_floor {g : ℝ} (hg : g ≠ 0) :
    let S := colourPart 0 (streamField outerStream)
    let T := colourPart 1 (streamField testStream)
    let α := (2 * fieldMass S)⁻¹
    let β := (2 * fieldMass T)⁻¹
    let m := (α * β * magneticNormSq (mixedCurvature g S T) / 4) ^ (1 / 3 : ℝ)
    0 < m ∧ ∀ (u : Plane → ℂ), ContDiff ℝ ∞ u → HasCompactSupport u →
      m * (∫ p, Complex.normSq (u p)) ≤
        α * (∫ p, Complex.normSq (complexPlaneDeriv (1, 0) u p)) +
        β * (∫ p, Complex.normSq (complexPlaneDeriv (0, 1) u p)) +
        ∫ p : Plane, magnetic g (nestedStreamPlane p.1 p.2) * Complex.normSq (u p) := by
  intro S T α β m
  obtain ⟨hS, hT⟩ := nestedStreamPlane_masses_pos
  have hα : 0 < α := inv_pos.mpr (mul_pos (by norm_num) hS)
  have hβ : 0 < β := inv_pos.mpr (mul_pos (by norm_num) hT)
  have hK : 0 < magneticNormSq (mixedCurvature g S T) := nestedStreamPlane_mixed_positive hg
  refine ⟨Real.rpow_pos_of_pos (div_pos (mul_pos (mul_pos hα hβ) hK) (by norm_num)) _, ?_⟩
  intro u hu hs
  simpa only [zero_add] using flat_spectator_plane_complex g 0 S T
    (colourPart_commuting 0 _) (colourPart_commuting 1 _) u hu hs hα hβ hK

/-- The L² norm squared of a function is its integral of squares. -/
private theorem norm_toLp_sq {f : Plane → ℝ} (hf : MemLp f 2 volume) :
    ‖hf.toLp f‖^2 = ∫ p, (f p)^2 := by
  rw [MeasureTheory.Lp.norm_toLp f hf,
    hf.eLpNorm_eq_integral_rpow_norm (by norm_num) (by simp)]
  simp only [ENNReal.toReal_ofNat]
  rw [ENNReal.toReal_ofReal (by positivity)]
  have hpow : (∫ p, ‖f p‖ ^ (2 : ℝ)) = ∫ p, (f p)^2 := by
    apply integral_congr_ae
    filter_upwards with p
    simp [sq_abs]
  rw [hpow, show ((2 : ℝ)⁻¹) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow, Real.sq_sqrt]
  exact integral_nonneg fun p => sq_nonneg _

/-- The flat spectator estimate extends to the closure of the test form.  The closure is
read sequentially: smooth compactly supported amplitudes converge in `L²` to `ulim`, their
two directional derivatives converge in `L²` to `vs` and `vt`, and the magnetic integrals
converge to the magnetic integral of `ulim`.  The estimate passes to this limit with the
same cube-root constant. -/
theorem flat_spectator_plane_closure (g : ℝ) (A S T : Field) (hS : CommutingMode S)
    (hT : CommutingMode T) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hK : 0 < magneticNormSq (mixedCurvature g S T))
    (u : ℕ → Plane → ℝ) (hu : ∀ n, ContDiff ℝ ∞ (u n))
    (hs : ∀ n, HasCompactSupport (u n)) (ulim vs vt : Plane → ℝ)
    (hlim : MemLp ulim 2 volume) (hvs : MemLp vs 2 volume) (hvt : MemLp vt 2 volume)
    (hmass : Tendsto (fun n => eLpNorm (fun p => u n p - ulim p) 2 volume) atTop (𝓝 0))
    (hds : Tendsto (fun n => eLpNorm (fun p => planeDeriv (1, 0) (u n) p - vs p) 2 volume)
      atTop (𝓝 0))
    (hdt : Tendsto (fun n => eLpNorm (fun p => planeDeriv (0, 1) (u n) p - vt p) 2 volume)
      atTop (𝓝 0))
    (hmag : Tendsto (fun n => ∫ p, magnetic g (A + p.1 • S + p.2 • T) * (u n p) ^ 2) atTop
      (𝓝 (∫ p, magnetic g (A + p.1 • S + p.2 • T) * (ulim p) ^ 2))) :
    (α * β * magneticNormSq (mixedCurvature g S T) / 4) ^ (1 / 3 : ℝ) *
        (∫ p, (ulim p)^2) ≤
      α * (∫ p, (vs p)^2) + β * (∫ p, (vt p)^2) +
      ∫ p : Plane, magnetic g (A + p.1 • S + p.2 • T) * (ulim p)^2 := by
  have hmem (n : ℕ) : MemLp (u n) 2 volume := by
    rw [memLp_two_iff_integrable_sq (hu n).continuous.aestronglyMeasurable]
    exact integrable_sq (hu n).continuous (hs n)
  have hmemd (n : ℕ) (d : Plane) : MemLp (fun p => planeDeriv d (u n) p) 2 volume :=
    (memLp_two_iff_integrable_sq (f := fun p => planeDeriv d (u n) p)
      (((hu n).continuous_fderiv (by simp)).clm_apply continuous_const).aestronglyMeasurable).2
      (deriv_energy (hu n) (hs n) d)
  have hUn : Tendsto (fun n => (hmem n).toLp (u n)) atTop (𝓝 (hlim.toLp ulim)) := by
    rw [tendsto_iff_edist_tendsto_0]
    simpa [MeasureTheory.Lp.edist_toLp_toLp] using hmass
  have hVs : Tendsto (fun n => (hmemd n (1, 0)).toLp (fun p => planeDeriv (1, 0) (u n) p))
      atTop (𝓝 (hvs.toLp vs)) := by
    rw [tendsto_iff_edist_tendsto_0]
    simpa [MeasureTheory.Lp.edist_toLp_toLp] using hds
  have hVt : Tendsto (fun n => (hmemd n (0, 1)).toLp (fun p => planeDeriv (0, 1) (u n) p))
      atTop (𝓝 (hvt.toLp vt)) := by
    rw [tendsto_iff_edist_tendsto_0]
    simpa [MeasureTheory.Lp.edist_toLp_toLp] using hdt
  have hmass' : Tendsto (fun n => ∫ p, (u n p)^2) atTop (𝓝 (∫ p, (ulim p)^2)) := by
    simpa only [norm_toLp_sq] using hUn.norm.pow 2
  have hS' : Tendsto (fun n => ∫ p, (planeDeriv (1, 0) (u n) p)^2) atTop
      (𝓝 (∫ p, (vs p)^2)) := by
    simpa only [norm_toLp_sq] using hVs.norm.pow 2
  have hT' : Tendsto (fun n => ∫ p, (planeDeriv (0, 1) (u n) p)^2) atTop
      (𝓝 (∫ p, (vt p)^2)) := by
    simpa only [norm_toLp_sq] using hVt.norm.pow 2
  have hRHS : Tendsto (fun n => α * (∫ p, (planeDeriv (1, 0) (u n) p)^2) +
      β * (∫ p, (planeDeriv (0, 1) (u n) p)^2) +
      ∫ p, magnetic g (A + p.1 • S + p.2 • T) * (u n p)^2) atTop
      (𝓝 (α * (∫ p, (vs p)^2) + β * (∫ p, (vt p)^2) +
        ∫ p, magnetic g (A + p.1 • S + p.2 • T) * (ulim p)^2)) :=
    ((hS'.const_mul α).add (hT'.const_mul β)).add hmag
  have hLHS : Tendsto (fun n =>
      (α * β * magneticNormSq (mixedCurvature g S T) / 4) ^ (1 / 3 : ℝ) *
        (∫ p, (u n p)^2)) atTop
      (𝓝 ((α * β * magneticNormSq (mixedCurvature g S T) / 4) ^ (1 / 3 : ℝ) *
        (∫ p, (ulim p)^2))) :=
    hmass'.const_mul _
  exact le_of_tendsto_of_tendsto hLHS hRHS
    (Eventually.of_forall fun n => flat_spectator_plane_cbrt g A S T hS hT (u n) (hu n) (hs n)
      hα hβ hK)

/-- The L² norm squared of a complex function is the integral of its squared modulus. -/
private theorem norm_toLp_sq_complex {f : Plane → ℂ} (hf : MemLp f 2 volume) :
    ‖hf.toLp f‖^2 = ∫ p, Complex.normSq (f p) := by
  rw [MeasureTheory.Lp.norm_toLp f hf,
    hf.eLpNorm_eq_integral_rpow_norm (by norm_num) (by simp)]
  simp only [ENNReal.toReal_ofNat]
  rw [ENNReal.toReal_ofReal (by positivity)]
  have hpow : (∫ p, ‖f p‖ ^ (2 : ℝ)) = ∫ p, Complex.normSq (f p) := by
    apply integral_congr_ae
    filter_upwards with p
    rw [Real.rpow_two, Complex.sq_norm]
  rw [hpow, show ((2 : ℝ)⁻¹) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow, Real.sq_sqrt]
  exact integral_nonneg fun p => Complex.normSq_nonneg _

/-- The flat spectator estimate extends to the closure of the complex test form.  The
closure is sequential, as for real amplitudes: smooth compactly supported complex
amplitudes converge in `L²` to `ulim`, their complex directional derivatives converge to
`vs` and `vt`, and the magnetic integrals converge.  Mass and kinetic energies are read
with `Complex.normSq`, and the cube-root constant is unchanged. -/
theorem flat_spectator_plane_closure_complex (g : ℝ) (A S T : Field)
    (hS : CommutingMode S) (hT : CommutingMode T) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hK : 0 < magneticNormSq (mixedCurvature g S T))
    (u : ℕ → Plane → ℂ) (hu : ∀ n, ContDiff ℝ ∞ (u n))
    (hs : ∀ n, HasCompactSupport (u n)) (ulim vs vt : Plane → ℂ)
    (hlim : MemLp ulim 2 volume) (hvs : MemLp vs 2 volume) (hvt : MemLp vt 2 volume)
    (hmass : Tendsto (fun n => eLpNorm (fun p => u n p - ulim p) 2 volume) atTop (𝓝 0))
    (hds : Tendsto
      (fun n => eLpNorm (fun p => complexPlaneDeriv (1, 0) (u n) p - vs p) 2 volume)
      atTop (𝓝 0))
    (hdt : Tendsto
      (fun n => eLpNorm (fun p => complexPlaneDeriv (0, 1) (u n) p - vt p) 2 volume)
      atTop (𝓝 0))
    (hmag : Tendsto (fun n => ∫ p, magnetic g (A + p.1 • S + p.2 • T) *
      Complex.normSq (u n p)) atTop
      (𝓝 (∫ p, magnetic g (A + p.1 • S + p.2 • T) * Complex.normSq (ulim p)))) :
    (α * β * magneticNormSq (mixedCurvature g S T) / 4) ^ (1 / 3 : ℝ) *
        (∫ p, Complex.normSq (ulim p)) ≤
      α * (∫ p, Complex.normSq (vs p)) + β * (∫ p, Complex.normSq (vt p)) +
      ∫ p : Plane, magnetic g (A + p.1 • S + p.2 • T) * Complex.normSq (ulim p) := by
  have hmem (n : ℕ) : MemLp (u n) 2 volume := by
    rw [memLp_two_iff_integrable_sq_norm (hu n).continuous.aestronglyMeasurable]
    exact ((hu n).continuous.norm.pow 2).integrable_of_hasCompactSupport
      (by simpa using (hs n).comp_left (g := fun z : ℂ => ‖z‖ ^ 2) (by simp))
  have hmemd (n : ℕ) (d : Plane) :
      MemLp (fun p => complexPlaneDeriv d (u n) p) 2 volume := by
    have hc : Continuous fun p => complexPlaneDeriv d (u n) p :=
      ((hu n).continuous_fderiv (by simp)).clm_apply continuous_const
    have hcs : HasCompactSupport fun p => complexPlaneDeriv d (u n) p :=
      (hs n).fderiv_apply ℝ d
    refine (memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).2 ?_
    exact (hc.norm.pow 2).integrable_of_hasCompactSupport
      (by simpa using hcs.comp_left (g := fun z : ℂ => ‖z‖ ^ 2) (by simp))
  have hUn : Tendsto (fun n => (hmem n).toLp (u n)) atTop (𝓝 (hlim.toLp ulim)) := by
    rw [tendsto_iff_edist_tendsto_0]
    simpa [MeasureTheory.Lp.edist_toLp_toLp] using hmass
  have hVs : Tendsto
      (fun n => (hmemd n (1, 0)).toLp (fun p => complexPlaneDeriv (1, 0) (u n) p))
      atTop (𝓝 (hvs.toLp vs)) := by
    rw [tendsto_iff_edist_tendsto_0]
    simpa [MeasureTheory.Lp.edist_toLp_toLp] using hds
  have hVt : Tendsto
      (fun n => (hmemd n (0, 1)).toLp (fun p => complexPlaneDeriv (0, 1) (u n) p))
      atTop (𝓝 (hvt.toLp vt)) := by
    rw [tendsto_iff_edist_tendsto_0]
    simpa [MeasureTheory.Lp.edist_toLp_toLp] using hdt
  have hmass' : Tendsto (fun n => ∫ p, Complex.normSq (u n p)) atTop
      (𝓝 (∫ p, Complex.normSq (ulim p))) := by
    simpa only [norm_toLp_sq_complex] using hUn.norm.pow 2
  have hS' : Tendsto (fun n => ∫ p, Complex.normSq (complexPlaneDeriv (1, 0) (u n) p))
      atTop (𝓝 (∫ p, Complex.normSq (vs p))) := by
    simpa only [norm_toLp_sq_complex] using hVs.norm.pow 2
  have hT' : Tendsto (fun n => ∫ p, Complex.normSq (complexPlaneDeriv (0, 1) (u n) p))
      atTop (𝓝 (∫ p, Complex.normSq (vt p))) := by
    simpa only [norm_toLp_sq_complex] using hVt.norm.pow 2
  have hRHS : Tendsto (fun n => α * (∫ p, Complex.normSq (complexPlaneDeriv (1, 0) (u n) p)) +
      β * (∫ p, Complex.normSq (complexPlaneDeriv (0, 1) (u n) p)) +
      ∫ p, magnetic g (A + p.1 • S + p.2 • T) * Complex.normSq (u n p)) atTop
      (𝓝 (α * (∫ p, Complex.normSq (vs p)) + β * (∫ p, Complex.normSq (vt p)) +
        ∫ p, magnetic g (A + p.1 • S + p.2 • T) * Complex.normSq (ulim p))) :=
    ((hS'.const_mul α).add (hT'.const_mul β)).add hmag
  have hLHS : Tendsto (fun n =>
      (α * β * magneticNormSq (mixedCurvature g S T) / 4) ^ (1 / 3 : ℝ) *
        (∫ p, Complex.normSq (u n p))) atTop
      (𝓝 ((α * β * magneticNormSq (mixedCurvature g S T) / 4) ^ (1 / 3 : ℝ) *
        (∫ p, Complex.normSq (ulim p)))) :=
    hmass'.const_mul _
  exact le_of_tendsto_of_tendsto hLHS hRHS
    (Eventually.of_forall fun n => flat_spectator_plane_complex g A S T hS hT (u n) (hu n)
      (hs n) hα hβ hK)

/-- After multiplication by the square root of the density, the kinetic energy in
direction d has derivative ∂u - q u, where q is the log derivative of that root. -/
def driftEnergy (d : Plane) (q u : Plane → ℝ) : ℝ :=
  ∫ p, (planeDeriv d u p - q p * u p)^2

def driftPotential (d : Plane) (q : Plane → ℝ) (p : Plane) : ℝ :=
  (q p)^2 + planeDeriv d q p

theorem driftEnergy_eq (d : Plane) (q u : Plane → ℝ) (hq : ContDiff ℝ 1 q)
    (hu : ContDiff ℝ ∞ u) (hs : HasCompactSupport u) :
    driftEnergy d q u = (∫ p, (planeDeriv d u p)^2) + ∫ p, driftPotential d q p * (u p)^2 := by
  let D := planeDeriv d u
  let Q := planeDeriv d q
  have hD : Continuous D := (hu.continuous_fderiv (by simp)).clm_apply continuous_const
  have hQ : Continuous Q := (hq.continuous_fderiv (by simp)).clm_apply continuous_const
  have hV : Continuous (driftPotential d q) := (hq.continuous.pow 2).add hQ
  have hd := deriv_energy hu hs d
  have hv := compact_energy hs hu.continuous hV
  have hu' := hu.differentiable (by simp)
  have he (p : Plane) : fderiv ℝ (fun x => (u x)^2) p d = 2*u p*D p := by
    simp only [sq, fderiv_fun_mul (hu' p) (hu' p), ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply, smul_eq_mul, D, planeDeriv]
    ring
  have hcross : Integrable fun p => q p * (2*u p*D p) := by
    have hc := hq.continuous.mul (((continuous_const (y := (2 : ℝ))).mul hu.continuous).mul hD)
    apply hc.integrable_of_hasCompactSupport
    exact (hs.mul_left (f := fun _ => 2)).mul_right.mul_left
  have hqterm := compact_energy hs hu.continuous hQ
  have hi := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (v := d) hqterm
    (by simpa only [he] using hcross) (compact_energy hs hu.continuous hq.continuous)
    (hq.differentiable (by simp)) (hu'.pow 2)
  simp_rw [he] at hi
  change (∫ p, q p * (2*u p*D p)) = -∫ p, Q p * (u p)^2 at hi
  have identity (p : Plane) : (D p - q p * u p)^2 =
      (D p)^2 + driftPotential d q p * (u p)^2 - (q p * (2*u p*D p) + Q p * (u p)^2) := by
    dsimp [driftPotential, Q]
    ring
  unfold driftEnergy
  change (∫ p, (D p - q p * u p)^2) = _
  simp_rw [identity]
  rw [integral_sub (f := fun p => (D p)^2 + driftPotential d q p * (u p)^2)
    (g := fun p => q p * (2*u p*D p) + Q p * (u p)^2)
    (hd.add hv) (hcross.add hqterm), integral_add hd hv, integral_add hcross hqterm, hi]
  ring

/-- For density exp(2ℓ), the transported amplitude and the physical amplitude have
exactly the same weighted kinetic integrand, independently in each coordinate. -/
theorem density_transport_deriv (d : Plane) (l ψ : Plane → ℝ) (hl : Differentiable ℝ l)
    (hψ : Differentiable ℝ ψ) (p : Plane) :
    planeDeriv d (fun x => Real.exp (l x) * ψ x) p -
      planeDeriv d l p * (Real.exp (l p) * ψ p) = Real.exp (l p) * planeDeriv d ψ p := by
  unfold planeDeriv
  rw [fderiv_fun_mul ((hl p).exp) (hψ p), ((hl p).hasFDerivAt.exp).fderiv]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
  ring

/-- The transported kinetic energy of a complex amplitude: the squared norm of the
derivative minus the log-density correction. -/
def driftEnergy_complex (d : Plane) (q : Plane → ℝ) (u : Plane → ℂ) : ℝ :=
  ∫ p, Complex.normSq (complexPlaneDeriv d u p - (q p : ℂ) * u p)

/-- For density exp(2ℓ), the transported complex amplitude and the physical complex
amplitude have the same weighted kinetic integrand. -/
theorem density_transport_deriv_complex (d : Plane) (l : Plane → ℝ) (ψ : Plane → ℂ)
    (hl : Differentiable ℝ l) (hψ : Differentiable ℝ ψ) (p : Plane) :
    complexPlaneDeriv d (fun x => (Real.exp (l x) : ℂ) * ψ x) p -
      (planeDeriv d l p : ℂ) * ((Real.exp (l p) : ℂ) * ψ p) =
      (Real.exp (l p) : ℂ) * complexPlaneDeriv d ψ p := by
  let u : Plane → ℂ := fun x => (Real.exp (l x) : ℂ) * ψ x
  have hE : Differentiable ℝ fun x => (Real.exp (l x) : ℂ) :=
    Complex.ofRealCLM.differentiable.comp (hl.exp)
  have hu : Differentiable ℝ u := hE.mul hψ
  have hvr : Differentiable ℝ fun x => (ψ x).re := Complex.reCLM.differentiable.comp hψ
  have hvi : Differentiable ℝ fun x => (ψ x).im := Complex.imCLM.differentiable.comp hψ
  have hru : (fun x => (u x).re) = fun x => Real.exp (l x) * (ψ x).re := by
    funext x
    change (↑(Real.exp (l x)) * ψ x).re = Real.exp (l x) * (ψ x).re
    rw [Complex.re_ofReal_mul]
  have hiu : (fun x => (u x).im) = fun x => Real.exp (l x) * (ψ x).im := by
    funext x
    change (↑(Real.exp (l x)) * ψ x).im = Real.exp (l x) * (ψ x).im
    rw [Complex.mul_im]
    simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
  rw [complexPlaneDeriv_eq u hu d p, complexPlaneDeriv_eq ψ hψ d p, hru, hiu]
  have h1 := density_transport_deriv d l (fun x => (ψ x).re) hl hvr p
  have h2 := density_transport_deriv d l (fun x => (ψ x).im) hl hvi p
  apply Complex.ext
  · simpa only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, zero_mul, mul_zero, add_zero,
      zero_add, sub_zero] using h1
  · simpa only [Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, zero_mul, mul_zero, add_zero,
      zero_add, sub_zero, one_mul, mul_one] using h2

/-- The transported complex energy is the sum of the transported energies of the real
and imaginary parts. -/
theorem driftEnergy_complex_split (d : Plane) (q : Plane → ℝ) (u : Plane → ℂ)
    (hu : ContDiff ℝ ∞ u) (hs : HasCompactSupport u) (hq : ContDiff ℝ 1 q) :
    driftEnergy_complex d q u =
      driftEnergy d q (fun p => (u p).re) + driftEnergy d q (fun p => (u p).im) := by
  let v : Plane → ℝ := fun p => (u p).re
  let w : Plane → ℝ := fun p => (u p).im
  have hv : ContDiff ℝ ∞ v := by
    have h := Complex.reCLM.contDiff.comp hu
    simpa [v, Function.comp_def] using h
  have hw : ContDiff ℝ ∞ w := by
    have h := Complex.imCLM.contDiff.comp hu
    simpa [w, Function.comp_def] using h
  have hsv : HasCompactSupport v := by
    have h := hs.comp_left (g := Complex.reCLM) (by simp)
    simpa [v, Function.comp_def] using h
  have hsw : HasCompactSupport w := by
    have h := hs.comp_left (g := Complex.imCLM) (by simp)
    simpa [w, Function.comp_def] using h
  have hvi : Integrable fun p => (planeDeriv d v p - q p * v p)^2 := by
    refine integrable_sq ?_ ?_
    · exact ((hv.continuous_fderiv (by simp)).clm_apply continuous_const).sub
        (hq.continuous.mul hv.continuous)
    · exact (hsv.fderiv_apply ℝ d).sub (hsv.mul_left (f := q))
  have hwi : Integrable fun p => (planeDeriv d w p - q p * w p)^2 := by
    refine integrable_sq ?_ ?_
    · exact ((hw.continuous_fderiv (by simp)).clm_apply continuous_const).sub
        (hq.continuous.mul hw.continuous)
    · exact (hsw.fderiv_apply ℝ d).sub (hsw.mul_left (f := q))
  have hpoint : (fun p => Complex.normSq (complexPlaneDeriv d u p - (q p : ℂ) * u p)) =
      fun p => (planeDeriv d v p - q p * v p)^2 +
        (planeDeriv d w p - q p * w p)^2 := by
    funext p
    rw [complexPlaneDeriv_eq u (hu.differentiable (by simp)) d p]
    simp only [v, w, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.add_re,
      Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, zero_mul, mul_zero, add_zero, sub_zero, mul_one]
    ring
  unfold driftEnergy_complex driftEnergy
  rw [hpoint, integral_add hvi hwi]

/-- A pointwise lower bound on the combined drift potential controls the loss in
the full kinetic energy, including cancellation between the two directions. -/
theorem density_kinetic_comparison (u q₁ q₂ : Plane → ℝ) (hu : ContDiff ℝ ∞ u)
    (hs : HasCompactSupport u) (h₁ : ContDiff ℝ 1 q₁) (h₂ : ContDiff ℝ 1 q₂)
    (α β D : ℝ) (hloss : ∀ p, -D ≤ α * driftPotential (1, 0) q₁ p +
      β * driftPotential (0, 1) q₂ p) :
    α * (∫ p, (planeDeriv (1, 0) u p)^2) + β * (∫ p, (planeDeriv (0, 1) u p)^2) ≤
      α * driftEnergy (1, 0) q₁ u + β * driftEnergy (0, 1) q₂ u + D * ∫ p, (u p)^2 := by
  have intV (d : Plane) (q : Plane → ℝ) (hq : ContDiff ℝ 1 q) :
      Integrable (fun p => driftPotential d q p * (u p)^2) :=
    compact_energy hs hu.continuous ((hq.continuous.pow 2).add
      ((hq.continuous_fderiv (by simp)).clm_apply continuous_const))
  have h := integral_mono ((integrable_sq hu.continuous hs).const_mul (-D))
    (((intV _ _ h₁).const_mul α).add ((intV _ _ h₂).const_mul β)) (fun p => by
      simpa only [add_mul, mul_assoc, Pi.add_apply] using
        mul_le_mul_of_nonneg_right (hloss p) (sq_nonneg (u p)))
  simp only [Pi.add_apply, integral_add ((intV _ _ h₁).const_mul α) ((intV _ _ h₂).const_mul β),
    integral_const_mul] at h
  rw [driftEnergy_eq _ _ _ h₁ hu hs, driftEnergy_eq _ _ _ h₂ hu hs]
  linarith

/-- The complex version of `density_kinetic_comparison`: the loss bound is the same
pointwise bound on the (real) combined drift potential, and the kinetic and mass terms
are the complex ones. -/
theorem density_kinetic_comparison_complex (u : Plane → ℂ) (q₁ q₂ : Plane → ℝ)
    (hu : ContDiff ℝ ∞ u) (hs : HasCompactSupport u) (h₁ : ContDiff ℝ 1 q₁)
    (h₂ : ContDiff ℝ 1 q₂) (α β D : ℝ)
    (hloss : ∀ p, -D ≤ α * driftPotential (1, 0) q₁ p +
      β * driftPotential (0, 1) q₂ p) :
    α * (∫ p, Complex.normSq (complexPlaneDeriv (1, 0) u p)) +
      β * (∫ p, Complex.normSq (complexPlaneDeriv (0, 1) u p)) ≤
      α * driftEnergy_complex (1, 0) q₁ u + β * driftEnergy_complex (0, 1) q₂ u +
        D * ∫ p, Complex.normSq (u p) := by
  let v : Plane → ℝ := fun p => (u p).re
  let w : Plane → ℝ := fun p => (u p).im
  have hv : ContDiff ℝ ∞ v := by
    have h := Complex.reCLM.contDiff.comp hu
    simpa [v, Function.comp_def] using h
  have hw : ContDiff ℝ ∞ w := by
    have h := Complex.imCLM.contDiff.comp hu
    simpa [w, Function.comp_def] using h
  have hsv : HasCompactSupport v := by
    have h := hs.comp_left (g := Complex.reCLM) (by simp)
    simpa [v, Function.comp_def] using h
  have hsw : HasCompactSupport w := by
    have h := hs.comp_left (g := Complex.imCLM) (by simp)
    simpa [w, Function.comp_def] using h
  have hcompv := density_kinetic_comparison v q₁ q₂ hv hsv h₁ h₂ α β D hloss
  have hcompw := density_kinetic_comparison w q₁ q₂ hw hsw h₁ h₂ α β D hloss
  have hkin (d : Plane) : (∫ p, Complex.normSq (complexPlaneDeriv d u p)) =
      (∫ p, (planeDeriv d v p)^2) + ∫ p, (planeDeriv d w p)^2 := by
    rw [← integral_add (deriv_energy hv hsv d) (deriv_energy hw hsw d)]
    apply integral_congr_ae
    filter_upwards with p
    simp [v, w, normSq_complexPlaneDeriv u (hu.differentiable (by simp)) d p]
  have hmass : (∫ p, Complex.normSq (u p)) = (∫ p, (v p)^2) + ∫ p, (w p)^2 := by
    rw [← integral_add (integrable_sq hv.continuous hsv) (integrable_sq hw.continuous hsw)]
    apply integral_congr_ae
    filter_upwards with p
    simp [v, w, Complex.normSq_apply, sq]
  have hde₁ := driftEnergy_complex_split (1, 0) q₁ u hu hs h₁
  have hde₂ := driftEnergy_complex_split (0, 1) q₂ u hu hs h₂
  rw [hkin, hkin, hmass, hde₁, hde₂]
  ring_nf at hcompv hcompw ⊢
  linarith only [hcompv, hcompw]

/-- A nonnegative kinetic form can pay any finite loss D per unit mass in its comparison
with flat derivatives. The conclusion is uniform in the background at fixed r,b,m,D. -/
theorem weighted_spectator_floor (g : ℝ) (A S T : Field) (hS : CommutingMode S)
    (hT : CommutingMode T) (u : Plane → ℝ) (hu : ContDiff ℝ ∞ u) (hs : HasCompactSupport u)
    {r b m D kin : ℝ} (hr : 0 < r) (hm : 0 < m) (hD : 0 ≤ D) (hkin : 0 ≤ kin)
    (hscale : 2 * m / r ≤ b * Real.sqrt (magneticNormSq (mixedCurvature g S T)))
    (hcomp : (m * r ^ 2) * (∫ p, (planeDeriv (1, 0) u p) ^ 2) +
      b ^ 2 * (∫ p, (planeDeriv (0, 1) u p) ^ 2) ≤ kin + D * ∫ p, (u p) ^ 2) :
    (m / (m + 2*D))^2 * m / 2 * (∫ p, (u p)^2) ≤
      kin + ∫ p : Plane, magnetic g (A + p.1 • S + p.2 • T) * (u p)^2 := by
  let z := m / (m + 2*D)
  have hden : 0 < m + 2*D := by positivity
  have hz : 0 < z := div_pos hm hden
  have hz1 : z ≤ 1 := (div_le_one hden).2 (by linarith)
  have hzD : z * D ≤ m/2 := by
    have hzden : z * (m + 2*D) = m := div_mul_cancel₀ _ hden.ne'
    nlinarith only [hzden, mul_nonneg hz.le hm.le]
  let w := Real.sqrt z
  have hw : 0 < w := Real.sqrt_pos.2 hz
  have hw2 : w^2 = z := Real.sq_sqrt hz.le
  let K := magneticNormSq (mixedCurvature g S T)
  have hscaled : 2*(z^2*m)/(w*r) ≤ (z*w*b)*Real.sqrt K := by
    apply (div_le_iff₀ (mul_pos hw hr)).2
    have h := mul_le_mul_of_nonneg_left ((div_le_iff₀ hr).1 hscale) (sq_nonneg z)
    calc
      _ ≤ z^2 * (b * Real.sqrt K * r) := by linarith only [h]
      _ = _ := by linear_combination -(z*b*Real.sqrt K*r) * hw2
  have hf := flat_spectator_plane g A S T hS hT u hu hs (mul_pos hw hr)
    (mul_nonneg (sq_nonneg z) hm.le) hscaled
  have hcoef₁ : z^2*m * (w*r)^2 = z^3 * (m*r^2) := by rw [mul_pow, hw2]; ring
  have hcoef₂ : (z*w*b)^2 = z^3 * b^2 := by simp only [mul_pow, hw2]; ring
  rw [hcoef₁, hcoef₂] at hf
  have hmass : 0 ≤ ∫ p, (u p)^2 := integral_nonneg fun _ => sq_nonneg _
  have loss := mul_le_mul_of_nonneg_right hzD (mul_nonneg (sq_nonneg z) hmass)
  have comp := mul_le_mul_of_nonneg_left hcomp (pow_nonneg hz.le 3)
  have hsmall := mul_le_mul_of_nonneg_right (pow_le_one₀ hz.le hz1 (n := 3)) hkin
  change z^2 * m / 2 * _ ≤ _
  linarith only [hf, comp, loss, hsmall]

/-- The weighted density floor at the optimized cube-root coefficient.  The prose's
`m = (αβK/4)^{1/3}` is also the constant in the absolute floor: spending a fraction
`z³` of the nonnegative kinetic energy leaves `(m/(m+2D))² m/2` per unit mass, with
`z = m/(m+2D)`.  This is the same `z`-argument as `weighted_spectator_floor`, applied at
the cube-root `m` rather than at `min α (b√K/2)`. -/
theorem weighted_spectator_floor_cbrt (g : ℝ) (A S T : Field) (hS : CommutingMode S)
    (hT : CommutingMode T) (u : Plane → ℝ) (hu : ContDiff ℝ ∞ u) (hs : HasCompactSupport u)
    {α β D kin : ℝ} (hα : 0 < α) (hβ : 0 < β) (hD : 0 ≤ D) (hkin : 0 ≤ kin)
    (hK : 0 < magneticNormSq (mixedCurvature g S T))
    (hcomp : α * (∫ p, (planeDeriv (1, 0) u p) ^ 2) +
      β * (∫ p, (planeDeriv (0, 1) u p) ^ 2) ≤ kin + D * ∫ p, (u p) ^ 2) :
    let m := (α * β * magneticNormSq (mixedCurvature g S T) / 4) ^ (1 / 3 : ℝ)
    (m / (m + 2 * D)) ^ 2 * m / 2 * (∫ p, (u p) ^ 2) ≤
      kin + ∫ p : Plane, magnetic g (A + p.1 • S + p.2 • T) * (u p) ^ 2 := by
  let K := magneticNormSq (mixedCurvature g S T)
  let m := (α * β * K / 4) ^ (1 / 3 : ℝ)
  let r := Real.sqrt (α / m)
  let b := Real.sqrt β
  let k := Real.sqrt K
  have hK' : 0 < K := hK
  have hbase : 0 ≤ α * β * K / 4 := by positivity
  have hm : 0 < m := Real.rpow_pos_of_pos (by positivity) _
  have hm3 : m ^ 3 = α * β * K / 4 := by
    have h := Real.rpow_inv_natCast_pow (x := α * β * K / 4) hbase
      (by norm_num : (3 : ℕ) ≠ 0)
    simpa [m, show (1 / 3 : ℝ) = ((3 : ℕ) : ℝ)⁻¹ by norm_num] using h
  have hr : 0 < r := Real.sqrt_pos.2 (div_pos hα hm)
  have hr2 : r ^ 2 = α / m := Real.sq_sqrt (div_nonneg hα.le hm.le)
  have hb : 0 < b := Real.sqrt_pos.2 hβ
  have hb2 : b ^ 2 = β := Real.sq_sqrt hβ.le
  have hk : 0 < k := Real.sqrt_pos.2 hK'
  have hk2 : k ^ 2 = K := Real.sq_sqrt hK'.le
  have hsq : (r * (b * k)) ^ 2 = (2 * m) ^ 2 := by
    rw [mul_pow, mul_pow, hr2, hb2, hk2]
    field_simp
    nlinarith only [hm3]
  have hrb : r * (b * k) = 2 * m := by
    have hnonneg : 0 ≤ r * (b * k) := by positivity
    rcases (sq_eq_sq_iff_eq_or_eq_neg.mp hsq) with h | h
    · exact h
    · have : 0 ≤ -(2 * m) := h ▸ hnonneg
      linarith
  have hscale : 2 * m / r ≤ b * k := by
    rw [← hrb, mul_div_cancel_left₀ _ hr.ne']
  have hmr : m * r ^ 2 = α := by
    rw [hr2]
    field_simp
  rw [← hmr, ← hb2] at hcomp
  have hf := weighted_spectator_floor g A S T hS hT u hu hs hr hm hD hkin hscale hcomp
  simpa [m, K] using hf

/-- The weighted density floor for complex amplitudes, at the optimized cube-root
coefficient.  The same `z³` spending argument is applied to the complex parametric
estimate, so mass, kinetic energy and magnetic energy all remain the complex ones. -/
theorem weighted_spectator_floor_complex (g : ℝ) (A S T : Field) (hS : CommutingMode S)
    (hT : CommutingMode T) (u : Plane → ℂ) (hu : ContDiff ℝ ∞ u) (hs : HasCompactSupport u)
    {α β D kin : ℝ} (hα : 0 < α) (hβ : 0 < β) (hD : 0 ≤ D) (hkin : 0 ≤ kin)
    (hK : 0 < magneticNormSq (mixedCurvature g S T))
    (hcomp : α * (∫ p, Complex.normSq (complexPlaneDeriv (1, 0) u p)) +
      β * (∫ p, Complex.normSq (complexPlaneDeriv (0, 1) u p)) ≤
        kin + D * ∫ p, Complex.normSq (u p)) :
    let m := (α * β * magneticNormSq (mixedCurvature g S T) / 4) ^ (1 / 3 : ℝ)
    (m / (m + 2 * D)) ^ 2 * m / 2 * (∫ p, Complex.normSq (u p)) ≤
      kin + ∫ p : Plane, magnetic g (A + p.1 • S + p.2 • T) * Complex.normSq (u p) := by
  let K := magneticNormSq (mixedCurvature g S T)
  let m := (α * β * K / 4) ^ (1 / 3 : ℝ)
  let r := Real.sqrt (α / m)
  let b := Real.sqrt β
  let k := Real.sqrt K
  have hK' : 0 < K := hK
  have hbase : 0 ≤ α * β * K / 4 := by positivity
  have hm : 0 < m := Real.rpow_pos_of_pos (by positivity) _
  have hm3 : m ^ 3 = α * β * K / 4 := by
    have h := Real.rpow_inv_natCast_pow (x := α * β * K / 4) hbase
      (by norm_num : (3 : ℕ) ≠ 0)
    simpa [m, show (1 / 3 : ℝ) = ((3 : ℕ) : ℝ)⁻¹ by norm_num] using h
  have hr : 0 < r := Real.sqrt_pos.2 (div_pos hα hm)
  have hr2 : r ^ 2 = α / m := Real.sq_sqrt (div_nonneg hα.le hm.le)
  have hb : 0 < b := Real.sqrt_pos.2 hβ
  have hb2 : b ^ 2 = β := Real.sq_sqrt hβ.le
  have hk : 0 < k := Real.sqrt_pos.2 hK'
  have hk2 : k ^ 2 = K := Real.sq_sqrt hK'.le
  have hsq : (r * (b * k)) ^ 2 = (2 * m) ^ 2 := by
    rw [mul_pow, mul_pow, hr2, hb2, hk2]
    field_simp
    nlinarith only [hm3]
  have hrb : r * (b * k) = 2 * m := by
    have hnonneg : 0 ≤ r * (b * k) := by positivity
    rcases (sq_eq_sq_iff_eq_or_eq_neg.mp hsq) with h | h
    · exact h
    · have : 0 ≤ -(2 * m) := h ▸ hnonneg
      linarith
  have hscale : 2 * m / r ≤ b * k := by
    rw [← hrb, mul_div_cancel_left₀ _ hr.ne']
  have hmr : m * r ^ 2 = α := by
    rw [hr2]
    field_simp
  rw [← hmr, ← hb2] at hcomp
  let z := m / (m + 2*D)
  have hden : 0 < m + 2*D := by positivity
  have hz : 0 < z := div_pos hm hden
  have hz1 : z ≤ 1 := (div_le_one hden).2 (by linarith)
  have hzD : z * D ≤ m/2 := by
    have hzden : z * (m + 2*D) = m := div_mul_cancel₀ _ hden.ne'
    nlinarith only [hzden, mul_nonneg hz.le hm.le]
  let w := Real.sqrt z
  have hw : 0 < w := Real.sqrt_pos.2 hz
  have hw2 : w^2 = z := Real.sq_sqrt hz.le
  have hscaled : 2*(z^2*m)/(w*r) ≤ (z*w*b)*Real.sqrt K := by
    apply (div_le_iff₀ (mul_pos hw hr)).2
    have h := mul_le_mul_of_nonneg_left ((div_le_iff₀ hr).1 hscale) (sq_nonneg z)
    calc
      _ ≤ z^2 * (b * Real.sqrt K * r) := by linarith only [h]
      _ = _ := by linear_combination -(z*b*Real.sqrt K*r) * hw2
  have hf := flat_spectator_plane_complex_param g A S T hS hT u hu hs (mul_pos hw hr)
    (mul_nonneg (sq_nonneg z) hm.le) hscaled
  have hcoef₁ : z^2*m * (w*r)^2 = z^3 * (m*r^2) := by rw [mul_pow, hw2]; ring
  have hcoef₂ : (z*w*b)^2 = z^3 * b^2 := by simp only [mul_pow, hw2]; ring
  rw [hcoef₁, hcoef₂] at hf
  have hmass : 0 ≤ ∫ p, Complex.normSq (u p) :=
    integral_nonneg fun _ => Complex.normSq_nonneg _
  have loss := mul_le_mul_of_nonneg_right hzD (mul_nonneg (sq_nonneg z) hmass)
  have comp := mul_le_mul_of_nonneg_left hcomp (pow_nonneg hz.le 3)
  have hsmall := mul_le_mul_of_nonneg_right (pow_le_one₀ hz.le hz1 (n := 3)) hkin
  change z^2 * m / 2 * _ ≤ _
  linarith only [hf, comp, loss, hsmall]

/-- Absolute floor on the measured plane for every background and compactly supported
smooth amplitude, at the optimized cube-root constant. ℓ is the logarithm of the
density's square root. It may depend on both coordinates and may vary with the
background under the same loss bound. -/
theorem exists_measured_spectator_floor (g : ℝ) (S T : Field) (hS : CommutingMode S)
    (hT : CommutingMode T) (hK : 0 < magneticNormSq (mixedCurvature g S T))
    {α β D : ℝ} (hα : 0 < α) (hβ : 0 < β) (hD : 0 ≤ D) :
    ∃ e : ℝ, 0 < e ∧ ∀ (A : Field) (l ψ : Plane → ℝ), ContDiff ℝ ∞ l → ContDiff ℝ ∞ ψ →
      HasCompactSupport ψ → (∀ p, -D ≤ α * driftPotential (1, 0) (planeDeriv (1, 0) l) p +
        β * driftPotential (0, 1) (planeDeriv (0, 1) l) p) →
      e * (∫ p, (Real.exp (l p) * ψ p)^2) ≤
        α * (∫ p, (Real.exp (l p) * planeDeriv (1, 0) ψ p)^2) +
        β * (∫ p, (Real.exp (l p) * planeDeriv (0, 1) ψ p)^2) +
        ∫ p : Plane, magnetic g (A + p.1 • S + p.2 • T) * (Real.exp (l p) * ψ p)^2 := by
  let K := magneticNormSq (mixedCurvature g S T)
  let m := (α * β * K / 4) ^ (1 / 3 : ℝ)
  have hm : 0 < m := Real.rpow_pos_of_pos (by positivity) _
  refine ⟨(m / (m + 2*D))^2*m/2, by positivity, ?_⟩
  intro A l ψ hl hψ hs hloss
  let u (p : Plane) := Real.exp (l p) * ψ p
  have hu : ContDiff ℝ ∞ u := hl.exp.mul hψ
  have hus : HasCompactSupport u := hs.mul_left
  have hq (d : Plane) : ContDiff ℝ 1 (planeDeriv d l) :=
    ((contDiff_infty.mp hl 2).fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  have hgrad (d : Plane) : driftEnergy d (planeDeriv d l) u =
      ∫ p, (Real.exp (l p) * planeDeriv d ψ p)^2 := by
    unfold driftEnergy u
    simp_rw [density_transport_deriv d l ψ (hl.differentiable (by simp))
      (hψ.differentiable (by simp))]
  let kin := α * driftEnergy (1, 0) (planeDeriv (1, 0) l) u +
    β * driftEnergy (0, 1) (planeDeriv (0, 1) l) u
  have hn (d : Plane) : 0 ≤ driftEnergy d (planeDeriv d l) u :=
    integral_nonneg fun _ => sq_nonneg _
  have hkin : 0 ≤ kin := add_nonneg (mul_nonneg hα.le (hn _)) (mul_nonneg hβ.le (hn _))
  have hcomp := density_kinetic_comparison u _ _ hu hus (hq _) (hq _) α β D hloss
  have h := weighted_spectator_floor_cbrt g A S T hS hT u hu hus hα hβ hD hkin hK hcomp
  simpa only [kin, hgrad, u, K, m] using h

/-- Absolute floor on the measured plane for complex amplitudes, at the optimized
cube-root constant. ℓ is the logarithm of the density's square root; it may depend on
both coordinates and may vary with the background under the same loss bound. -/
theorem exists_measured_spectator_floor_complex (g : ℝ) (S T : Field)
    (hS : CommutingMode S) (hT : CommutingMode T)
    (hK : 0 < magneticNormSq (mixedCurvature g S T)) {α β D : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hD : 0 ≤ D) :
    ∃ e : ℝ, 0 < e ∧ ∀ (A : Field) (l : Plane → ℝ) (ψ : Plane → ℂ), ContDiff ℝ ∞ l →
      ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      (∀ p, -D ≤ α * driftPotential (1, 0) (planeDeriv (1, 0) l) p +
        β * driftPotential (0, 1) (planeDeriv (0, 1) l) p) →
      e * (∫ p, Complex.normSq ((Real.exp (l p) : ℂ) * ψ p)) ≤
        α * (∫ p, Complex.normSq ((Real.exp (l p) : ℂ) * complexPlaneDeriv (1, 0) ψ p)) +
        β * (∫ p, Complex.normSq ((Real.exp (l p) : ℂ) * complexPlaneDeriv (0, 1) ψ p)) +
        ∫ p : Plane, magnetic g (A + p.1 • S + p.2 • T) *
          Complex.normSq ((Real.exp (l p) : ℂ) * ψ p) := by
  let K := magneticNormSq (mixedCurvature g S T)
  let m := (α * β * K / 4) ^ (1 / 3 : ℝ)
  have hm : 0 < m := Real.rpow_pos_of_pos (by positivity) _
  refine ⟨(m / (m + 2*D))^2*m/2, by positivity, ?_⟩
  intro A l ψ hl hψ hs hloss
  let u : Plane → ℂ := fun p => (Real.exp (l p) : ℂ) * ψ p
  have hu : ContDiff ℝ ∞ u :=
    (Complex.ofRealCLM.contDiff.comp hl.exp).mul hψ
  have hus : HasCompactSupport u := hs.mul_left
  have hq (d : Plane) : ContDiff ℝ 1 (planeDeriv d l) :=
    ((contDiff_infty.mp hl 2).fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  have hgrad (d : Plane) : driftEnergy_complex d (planeDeriv d l) u =
      ∫ p, Complex.normSq ((Real.exp (l p) : ℂ) * complexPlaneDeriv d ψ p) := by
    unfold driftEnergy_complex u
    simp_rw [density_transport_deriv_complex d l ψ (hl.differentiable (by simp))
      (hψ.differentiable (by simp))]
  let kin := α * driftEnergy_complex (1, 0) (planeDeriv (1, 0) l) u +
    β * driftEnergy_complex (0, 1) (planeDeriv (0, 1) l) u
  have hn (d : Plane) : 0 ≤ driftEnergy_complex d (planeDeriv d l) u :=
    integral_nonneg fun _ => Complex.normSq_nonneg _
  have hkin : 0 ≤ kin := add_nonneg (mul_nonneg hα.le (hn _)) (mul_nonneg hβ.le (hn _))
  have hcomp := density_kinetic_comparison_complex u _ _ hu hus (hq _) (hq _) α β D hloss
  have h := weighted_spectator_floor_complex g A S T hS hT u hu hus hα hβ hD hkin hK hcomp
  simpa only [kin, hgrad, u, K, m] using h

/-- Log square root of the standard two-coordinate Mehler density, up to its constant. -/
def gaussianLogRoot (p : Plane) : ℝ := -(p.1^2 + p.2^2)/4

theorem gaussian_drift_loss {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (p : Plane) :
    -((α + β)/2) ≤ α * driftPotential (1, 0) (planeDeriv (1, 0) gaussianLogRoot) p +
      β * driftPotential (0, 1) (planeDeriv (0, 1) gaussianLogRoot) p := by
  have hg : Differentiable ℝ gaussianLogRoot := by unfold gaussianLogRoot; fun_prop
  have h₁ : planeDeriv (1, 0) gaussianLogRoot = fun x => -x.1/2 := by
    funext ⟨x,y⟩
    rw [← deriv_slice' hg]
    have h := ((((hasDerivAt_id x).pow 2).add_const (y^2)).neg.div_const 4).deriv
    change deriv (fun v => -(v^2+y^2)/4) x = _
    simp only [Pi.neg_apply, Pi.pow_apply, id_eq] at h
    rw [h]
    ring
  have h₂ : planeDeriv (0, 1) gaussianLogRoot = fun x => -x.2/2 := by
    funext ⟨x,y⟩
    rw [← deriv_slice hg]
    have h := ((((hasDerivAt_id y).pow 2).const_add (x^2)).neg.div_const 4).deriv
    change deriv (fun v => -(x^2+v^2)/4) y = _
    simp only [Pi.neg_apply, Pi.pow_apply, id_eq] at h
    rw [h]
    ring
  rcases p with ⟨s,t⟩
  rw [h₁, h₂]
  unfold driftPotential
  rw [← deriv_slice' (by fun_prop), ← deriv_slice (by fun_prop)]
  have hd (x : ℝ) : deriv (fun v : ℝ => -v/2) x = -1/2 :=
    ((hasDerivAt_id x).neg.div_const 2).deriv
  simp only [hd]
  nlinarith only [mul_nonneg hα (sq_nonneg (s/2)), mul_nonneg hβ (sq_nonneg (t/2))]

/-- One quarter of the log of a positive quadratic orbit factor on a two-mode slice. -/
def orbitLogFactor (J C : ℝ) (p : Plane) := Real.log (J + C*(p.1^2+p.2^2))/4

theorem orbitLogFactor_smooth {J C : ℝ} (hJ : 0 < J) (hC : 0 ≤ C) :
    ContDiff ℝ ∞ (orbitLogFactor J C) := by
  have hp (p : Plane) : 0 < J + C*(p.1^2+p.2^2) := by positivity
  exact ((show ContDiff ℝ ∞ (fun p : Plane => J + C*(p.1^2+p.2^2)) by fun_prop).log
    (fun p => (hp p).ne')).div_const 4

private theorem orbit_factor_derivatives {J C : ℝ} (hJ : 0 < J) (hC : 0 ≤ C) (y x : ℝ) :
    let P := fun t : ℝ => J + C*(t^2+y^2)
    HasDerivAt (fun t => Real.log (P t)/4) (C*x/(2*P x)) x ∧
    HasDerivAt (fun t => C*t/(2*P t)) (C*(P x-2*C*x^2)/(2*(P x)^2)) x := by
  dsimp only
  let P (t : ℝ) := J+C*(t^2+y^2)
  have hp : 0 < P x := by dsimp [P]; positivity
  have hd : HasDerivAt P (2*C*x) x := by
    convert ((((hasDerivAt_id x).pow 2).add_const (y^2)).const_mul C).const_add J using 1
    simp [id_eq]
    ring
  constructor
  · change HasDerivAt (fun t => Real.log (P t)/4) (C*x/(2*P x)) x
    convert (hd.log hp.ne').div_const 4 using 1
    field_simp
    norm_num
  · convert (((hasDerivAt_id x).const_mul C).div (hd.const_mul 2)
      (mul_ne_zero (by norm_num) hp.ne')) using 1
    dsimp [P]
    field_simp [show J+C*(x^2+y^2) ≠ 0 from hp.ne']

private theorem orbit_factor_hessian_bound {J C : ℝ} (hJ : 0 < J) (hC : 0 ≤ C) (x y : ℝ) :
    let P := J+C*(x^2+y^2)
    |C*(P-2*C*x^2)/(2*P^2)| ≤ C/(2*J) := by
  let P := J+C*(x^2+y^2)
  have hJP : J ≤ P :=
    le_add_of_nonneg_right (mul_nonneg hC (add_nonneg (sq_nonneg _) (sq_nonneg _)))
  have hp := hJ.trans_le hJP
  have hcx : C*x^2 ≤ P := by dsimp [P]; nlinarith only [hJ, mul_nonneg hC (sq_nonneg y)]
  change |C*(P-2*C*x^2)/(2*P^2)| ≤ _
  rw [abs_div, abs_mul, abs_of_nonneg hC, abs_of_pos (by positivity : 0 < 2*P^2)]
  have he : |P-2*C*x^2| ≤ P := abs_le.mpr ⟨by linarith, by nlinarith [mul_nonneg hC (sq_nonneg x)]⟩
  apply le_trans ((div_le_div_iff_of_pos_right (by positivity)).2 (mul_le_mul_of_nonneg_left he hC))
  rw [show C*P/(2*P^2) = C/(2*P) by field_simp]
  exact div_le_div_of_nonneg_left hC (by positivity) (by linarith)

/-- Both coordinate second derivatives are bounded uniformly in the other amplitudes. -/
theorem orbit_log_hessian {J C : ℝ} (hJ : 0 < J) (hC : 0 ≤ C) (p : Plane) :
    ∀ d ∈ ({(1,0), (0,1)} : Finset Plane),
      |planeDeriv d (planeDeriv d (orbitLogFactor J C)) p| ≤ C/(2*J) := by
  let P (x : Plane) := J+C*(x.1^2+x.2^2)
  have hdiff := (orbitLogFactor_smooth hJ hC).differentiable (by simp)
  have hx : planeDeriv (1,0) (orbitLogFactor J C) = fun v => C*v.1/(2*P v) := by
    funext ⟨s,t⟩
    rw [← deriv_slice' hdiff]
    exact (orbit_factor_derivatives hJ hC t s).1.deriv
  have hy : planeDeriv (0,1) (orbitLogFactor J C) = fun v => C*v.2/(2*P v) := by
    funext ⟨s,t⟩
    rw [← deriv_slice hdiff]
    simpa only [orbitLogFactor, P, add_comm (s^2) _] using
      (orbit_factor_derivatives hJ hC s t).1.deriv
  have hdir (d : Plane) : Differentiable ℝ (planeDeriv d (orbitLogFactor J C)) :=
    (((contDiff_infty.mp (orbitLogFactor_smooth hJ hC) 2).fderiv_right (m := 1)
      (by norm_num)).clm_apply (g := fun _ => d) contDiff_const).differentiable (by simp)
  have hx' := hx ▸ hdir (1,0)
  have hy' := hy ▸ hdir (0,1)
  rcases p with ⟨s,t⟩
  intro d hd
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl
  · rw [hx, ← deriv_slice' hx']
    exact ((orbit_factor_derivatives hJ hC t s).2.deriv.symm ▸ orbit_factor_hessian_bound hJ hC s t)
  · rw [hy, ← deriv_slice hy']
    change |deriv (fun v : ℝ => C*v/(2*(J+C*(s^2+v^2)))) t| ≤ _
    simp_rw [add_comm (s^2) _]
    rw [(orbit_factor_derivatives hJ hC s t).2.deriv]
    exact orbit_factor_hessian_bound hJ hC t s

/-- The horizontal volume is a ratio of two square roots of quadratic factors. Setting
the denominator coefficient to zero also covers the volume per unit orbit parameter. -/
theorem orbit_density_loss {J₁ J₂ C₁ C₂ α β : ℝ} (hJ₁ : 0 < J₁) (hJ₂ : 0 < J₂)
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hα : 0 ≤ α) (hβ : 0 ≤ β) (p : Plane) :
    let l := fun x => orbitLogFactor J₁ C₁ x - orbitLogFactor J₂ C₂ x
    (-((α+β)*(C₁/(2*J₁)+C₂/(2*J₂))) ≤
      α * driftPotential (1,0) (planeDeriv (1,0) l) p +
      β * driftPotential (0,1) (planeDeriv (0,1) l) p) := by
  intro l
  let f := orbitLogFactor J₁ C₁
  let h := orbitLogFactor J₂ C₂
  have hf := orbitLogFactor_smooth hJ₁ hC₁
  have hh := orbitLogFactor_smooth hJ₂ hC₂
  have sub (d : Plane) (v w : Plane → ℝ) (hv : Differentiable ℝ v) (hw : Differentiable ℝ w) :
      planeDeriv d (fun x => v x - w x) = fun x => planeDeriv d v x - planeDeriv d w x := by
    funext x
    simp [planeDeriv, fderiv_fun_sub (hv x) (hw x)]
  have hd (d : Plane) (v : Plane → ℝ) (hv : ContDiff ℝ ∞ v) : Differentiable ℝ (planeDeriv d v) :=
    (((contDiff_infty.mp hv 2).fderiv_right (m := 1) (by norm_num)).clm_apply
      (g := fun _ => d) contDiff_const).differentiable (by simp)
  have bound (d : Plane) (mem : d ∈ ({(1,0), (0,1)} : Finset Plane)) :
      -(C₁/(2*J₁)+C₂/(2*J₂)) ≤ driftPotential d (planeDeriv d l) p := by
    have h₁ := (abs_le.mp (orbit_log_hessian hJ₁ hC₁ p d mem)).1
    have h₂ := (abs_le.mp (orbit_log_hessian hJ₂ hC₂ p d mem)).2
    unfold driftPotential l
    rw [sub d f h (hf.differentiable (by simp)) (hh.differentiable (by simp)),
      sub d _ _ (hd d f hf) (hd d h hh)]
    dsimp only [f,h]
    linarith only [h₁, h₂, sq_nonneg (planeDeriv d (orbitLogFactor J₁ C₁) p -
      planeDeriv d (orbitLogFactor J₂ C₂) p)]
  linarith only [mul_le_mul_of_nonneg_left (bound (1,0) (by simp)) hα,
    mul_le_mul_of_nonneg_left (bound (0,1) (by simp)) hβ]

/-- The horizontal Gram on the three amplitudes after minimizing over the compact
colour rotation. All three rows enter the conditional volume. -/
def streamRotationGram (S M J g t R : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  let D := J + M*g^2*(R^2+t^2)
  !![S, 0, 0;
     0, M - (M*g*R)^2/D, (M*g)^2*R*t/D;
     0, (M*g)^2*R*t/D, M - (M*g*t)^2/D]

theorem streamRotationGram_min (S M J g t R : ℝ) (hM : 0 ≤ M) (hJ : 0 < J)
    (p : Fin 3 → ℝ) :
    (⨅ q : ℝ, S*p 0^2 + M*((p 1-q*g*R)^2 + (p 2+q*g*t)^2) + J*q^2) =
      p ⬝ᵥ (streamRotationGram S M J g t R).mulVec p := by
  let D := J + M*g^2*(R^2+t^2)
  have hD : 0 < D := by dsimp [D]; positivity
  let q₀ := M*g*(R*p 1-t*p 2)/D
  have he (q : ℝ) : S*p 0^2 + M*((p 1-q*g*R)^2 + (p 2+q*g*t)^2) + J*q^2 =
      p ⬝ᵥ (streamRotationGram S M J g t R).mulVec p + D*(q-q₀)^2 := by
    simp [streamRotationGram, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.cons_val,
      q₀, ← show J + M*g^2*(R^2+t^2) = D from rfl]
    field_simp [hD.ne']
    ring
  have hl (q : ℝ) := (he q).ge.trans' (le_add_of_nonneg_right (mul_nonneg hD.le (sq_nonneg _)))
  apply le_antisymm _ (le_ciInf hl)
  exact ciInf_le_of_le ⟨_, Set.forall_mem_range.mpr hl⟩ q₀ (by rw [he]; simp)

theorem streamRotationGram_det (S M J g t R : ℝ) (hM : 0 ≤ M) (hJ : 0 < J) :
    (streamRotationGram S M J g t R).det = S*M^2*J / (J+M*g^2*(R^2+t^2)) := by
  have hD : 0 < J+M*g^2*(R^2+t^2) := by positivity
  simp [streamRotationGram, Matrix.det_fin_three, Matrix.cons_val]
  field_simp [hD.ne']
  ring

/-- The inverse quadratic form contains the two flat spectator derivatives even when
the third cotangent coordinate is arbitrary. -/
theorem streamRotationGram_cotangent (S M J g t R : ℝ) (hS : 0 < S) (hM : 0 < M) (hJ : 0 < J)
    (p : Fin 3 → ℝ) :
    p ⬝ᵥ ((streamRotationGram S M J g t R)⁻¹.mulVec p) =
      (p 0)^2/S + ((p 1)^2+(p 2)^2)/M + g^2*(R*p 1-t*p 2)^2/J := by
  let B : Matrix (Fin 3) (Fin 3) ℝ :=
    !![1/S, 0, 0; 0, 1/M+(g*R)^2/J, -(g^2*R*t)/J; 0, -(g^2*R*t)/J, 1/M+(g*t)^2/J]
  have hD : 0 < J+M*g^2*(R^2+t^2) := by positivity
  have hi : streamRotationGram S M J g t R * B = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [B, streamRotationGram, Matrix.mul_apply, Fin.sum_univ_three, Matrix.cons_val,
        hS.ne'] <;> field_simp [hM.ne', hJ.ne', hD.ne'] <;> ring
  rw [Matrix.inv_eq_right_inv hi]
  simp [B, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.cons_val]
  ring

/-- The measured Gram matrix is obtained from the exact spatial tangent cost
on the three compact stream coordinates and one gauge parameter. -/
theorem streamChart_rotation_metric (g s t R : ℝ) (p : Fin 3 → ℝ) :
    (⨅ q : ℝ, tangentCost g (streamChart s t R) (streamChart (p 0) (p 1) (p 2))
      (q • streamRotation)) =
      p ⬝ᵥ (streamRotationGram (fieldMass (colourPart 0 (streamField outerStream)))
        (fieldMass (colourPart 1 (streamField testStream))) (fieldMass streamTranslation)
        g t R).mulVec p := by
  simp_rw [streamChart_rotation_cost]
  exact streamRotationGram_min _ _ _ _ _ _ nestedStreamPlane_masses_pos.2.le
    streamTranslation_mass_pos p

/-- Three retained amplitudes with unrestricted local Gauss minimization. The
argument h is the squared horizontal length of the angular velocity. -/
def streamAngularGram (S M t R h : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  let d := R^2 + t^2
  let k := (M*d-h)/d^2
  !![S, 0, 0; 0, M-k*R^2, k*R*t; 0, k*R*t, M-k*t^2]

theorem streamChart_full_metric (g s t R : ℝ) (p : Fin 3 → ℝ) :
    let A := streamChart s t R
    let h := horizontalSq g A (streamChart 0 R (-t))
    horizontalSq g A (streamChart (p 0) (p 1) (p 2)) =
      p ⬝ᵥ (streamAngularGram (fieldMass (colourPart 0 (streamField outerStream)))
        (fieldMass (colourPart 1 (streamField testStream))) t R h).mulVec p := by
  intro A h
  rw [streamChart_full_horizontal, streamChart_mass, streamChart_mass]
  change _ + _ * (h - _) = _
  simp [streamAngularGram, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.cons_val,
    div_eq_mul_inv]
  rw [← inv_pow]
  ring

/-- At the axis the metric is ambient. Off the axis only the angular length enters
the volume determinant, linearly. -/
theorem streamAngularGram_det (S M t R h : ℝ) :
    (streamAngularGram S M t R h).det =
      if R^2+t^2 = 0 then S*M^2 else S*M*h/(R^2+t^2) := by
  by_cases hd : R^2+t^2 = 0
  · have hR : R = 0 := by nlinarith [sq_nonneg t, sq_nonneg R]
    have ht : t = 0 := by nlinarith [sq_nonneg R, sq_nonneg t]
    simp [hR, ht, streamAngularGram, Matrix.det_fin_three, Matrix.cons_val, sq, mul_assoc]
  · simp [hd, streamAngularGram, Matrix.det_fin_three, Matrix.cons_val]
    field_simp [hd]
    ring

/-- Splitting off the first-colour contribution to the angular cost gives this
scalar lower bound once the residual controls the weighted first-colour mean. -/
theorem streamAngular_lower_at (A : Field) (g t R M J : ℝ) (hJ : 0 < J) (hM : 0 ≤ M)
    (hc : ∀ θ : Gauge, ∃ m : ℝ,
      M*(R^2+t^2)*(1-g*m)^2 + J*m^2 ≤
        tangentCost g A (streamChart 0 R (-t)) θ) :
    M*(R^2+t^2)*J/(J+M*g^2*(R^2+t^2)) ≤
      horizontalSq g A (streamChart 0 R (-t)) := by
  apply le_ciInf
  intro θ
  obtain ⟨m, hm⟩ := hc θ
  refine le_trans ?_ hm
  have hd : 0 < J+M*g^2*(R^2+t^2) := by positivity
  apply (div_le_iff₀ hd).mpr
  nlinarith only [sq_nonneg ((J+M*g^2*(R^2+t^2))*m - M*g*(R^2+t^2))]

/-- Splitting off the first-colour contribution to the angular cost gives this
scalar lower bound once the residual controls the weighted first-colour mean. -/
theorem streamAngular_lower_of_cost (g s t R M J : ℝ) (hJ : 0 < J) (hM : 0 ≤ M)
    (hc : ∀ θ : Gauge, ∃ m : ℝ,
      M*(R^2+t^2)*(1-g*m)^2 + J*m^2 ≤
        tangentCost g (streamChart s t R) (streamChart 0 R (-t)) θ) :
    M*(R^2+t^2)*J/(J+M*g^2*(R^2+t^2)) ≤
      horizontalSq g (streamChart s t R) (streamChart 0 R (-t)) :=
  streamAngular_lower_at _ g t R M J hJ hM hc

/-- Transfer the angular bounds to another connection using the angular residual and
the cost of the same one-parameter test rotations. -/
theorem streamAngular_bounds_at (A : Field) (g s t R K : ℝ) (hK : 0 < K)
    (hc : ∀ η : Gauge, fieldMass (colourPart 1 (streamField testStream))*(R^2+t^2)*
      (1-g*streamMean (η 0))^2 + K*streamMean (η 0)^2 ≤ tangentCost g A (streamChart 0 R (-t)) η)
    (hr : ∀ q : ℝ, tangentCost g A (streamChart 0 R (-t)) (q • streamRotation) =
      tangentCost g (streamChart s t R) (streamChart 0 R (-t)) (q • streamRotation)) :
    let M := fieldMass (colourPart 1 (streamField testStream))
    let J := fieldMass streamTranslation
    let d := R^2+t^2
    let h := horizontalSq g A (streamChart 0 R (-t))
    M*d*K/(K+M*g^2*d) ≤ h ∧ h ≤ M*d*J/(J+M*g^2*d) := by
  intro M J d h
  have hM : 0 < M := nestedStreamPlane_masses_pos.2
  have hJ : 0 < J := streamTranslation_mass_pos
  constructor
  · exact streamAngular_lower_at A g t R M K hK hM.le (fun η => ⟨_, hc η⟩)
  · let D := J+M*g^2*d
    have hD : 0 < D := by dsimp [D, d]; positivity
    let q := M*g*d/D
    have hn (η : Gauge) : 0 ≤ tangentCost g A (streamChart 0 R (-t)) η :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _
    apply ciInf_le_of_le ⟨0, Set.forall_mem_range.mpr hn⟩ (q • streamRotation)
    rw [hr, streamChart_rotation_cost]
    change _ * 0^2 + M*((R-q*g*R)^2+(-t+q*g*t)^2)+J*q^2 ≤ M*d*J/D
    apply le_of_eq
    dsimp only [q]
    field_simp [hD.ne']
    dsimp only [D, d]
    ring

/-- The first-colour trace estimate gives both angular bounds for the same Gauss infimum.
The upper bound tests the optimal multiple of the compact rotation. -/
theorem streamAngular_bounds_of_trace (g s t R K : ℝ) (hK : 0 < K)
    (ht : ∀ η : Gauge, K * streamMean (η 0)^2 ≤ streamFirstEnergy g s t R η) :
    let M := fieldMass (colourPart 1 (streamField testStream))
    let J := fieldMass streamTranslation
    let d := R^2+t^2
    let h := horizontalSq g (streamChart s t R) (streamChart 0 R (-t))
    M*d*K/(K+M*g^2*d) ≤ h ∧ h ≤ M*d*J/(J+M*g^2*d) :=
  streamAngular_bounds_at _ g s t R K hK
    (fun η => (add_le_add_right (ht η) _).trans (streamAngular_cost_split g s t R η))
    (fun _ => rfl)

/-- The density comparison depends on the background only through its angular length. -/
theorem streamAngular_density_bounds (g t R K h : ℝ) (hK : 0 < K)
    (hKJ : K ≤ fieldMass streamTranslation)
    (hb : let M := fieldMass (colourPart 1 (streamField testStream))
          let J := fieldMass streamTranslation
          let d := R ^ 2 + t ^ 2
          M * d * K / (K + M * g ^ 2 * d) ≤ h ∧ h ≤ M * d * J / (J + M * g ^ 2 * d)) :
    let S := fieldMass (colourPart 0 (streamField outerStream))
    let M := fieldMass (colourPart 1 (streamField testStream))
    let J := fieldMass streamTranslation
    let full := Real.sqrt (streamAngularGram S M t R h).det
    let refVol := Real.sqrt (streamRotationGram S M J g t R).det
    Real.sqrt (K/J) * refVol ≤ full ∧ full ≤ refVol := by
  intro S M J full refVol
  have hS : 0 < S := nestedStreamPlane_masses_pos.1
  have hM : 0 < M := nestedStreamPlane_masses_pos.2
  have hJ : 0 < J := streamTranslation_mass_pos
  obtain ⟨lo, hi⟩ := hb
  dsimp only [full, refVol]
  rw [← Real.sqrt_mul (div_nonneg hK.le hJ.le), streamAngularGram_det,
    streamRotationGram_det _ _ _ _ _ _ hM.le hJ]
  constructor <;> apply Real.sqrt_le_sqrt
  all_goals split_ifs with hd
  · simp only [hd, mul_zero, add_zero, mul_div_cancel_right₀ _ hJ.ne']
    exact mul_le_of_le_one_left (by positivity) ((div_le_one hJ).mpr hKJ)
  · have hd' : 0 < R^2+t^2 := lt_of_le_of_ne (by positivity) (Ne.symm hd)
    have hden : 0 < K+M*g^2*(R^2+t^2) := by positivity
    have hden' : 0 < J+M*g^2*(R^2+t^2) := by positivity
    have hstep := div_le_div_of_nonneg_left (show 0 ≤ M*(R^2+t^2)*K by positivity)
      hden (add_le_add_left hKJ _)
    change M*(R^2+t^2)*K/(K+M*g^2*(R^2+t^2)) ≤ h at lo
    have hm := mul_le_mul_of_nonneg_left (hstep.trans lo) (show 0 ≤ S*M by positivity)
    apply (le_div_iff₀ hd').mpr
    change S*M*(M*(R^2+t^2)*K/(J+M*g^2*(R^2+t^2))) ≤ S*M*h at hm
    convert hm using 1
    field_simp [hJ.ne', hden'.ne']
  · simp [hd, hJ.ne']
  · have hd' : 0 < R^2+t^2 := lt_of_le_of_ne (by positivity) (Ne.symm hd)
    change h ≤ M*(R^2+t^2)*J/(J+M*g^2*(R^2+t^2)) at hi
    apply (div_le_iff₀ hd').mpr
    convert mul_le_mul_of_nonneg_left hi (show 0 ≤ S*M by positivity) using 1
    ring

/-- Two-sided comparison of the induced volume elements, including the colour axis. -/
theorem streamChart_density_of_trace (g s t R K : ℝ) (hK : 0 < K)
    (hKJ : K ≤ fieldMass streamTranslation)
    (ht : ∀ η : Gauge, K * streamMean (η 0)^2 ≤ streamFirstEnergy g s t R η) :
    let S := fieldMass (colourPart 0 (streamField outerStream))
    let M := fieldMass (colourPart 1 (streamField testStream))
    let J := fieldMass streamTranslation
    let h := horizontalSq g (streamChart s t R) (streamChart 0 R (-t))
    let full := Real.sqrt (streamAngularGram S M t R h).det
    let refVol := Real.sqrt (streamRotationGram S M J g t R).det
    Real.sqrt (K/J) * refVol ≤ full ∧ full ≤ refVol :=
  streamAngular_density_bounds g t R K _ hK hKJ (streamAngular_bounds_of_trace g s t R K hK ht)

/-- Unrestricted Gauss volume at fixed spatial width, uniform in all three amplitudes. -/
theorem streamChart_full_density_bounds (g s t R : ℝ) :
    let S := fieldMass (colourPart 0 (streamField outerStream))
    let M := fieldMass (colourPart 1 (streamField testStream))
    let J := fieldMass streamTranslation
    let h := horizontalSq g (streamChart s t R) (streamChart 0 R (-t))
    let full := Real.sqrt (streamAngularGram S M t R h).det
    let refVol := Real.sqrt (streamRotationGram S M J g t R).det
    Real.sqrt (streamTraceCapacity/J) * refVol ≤ full ∧ full ≤ refVol :=
  streamChart_density_of_trace g s t R _ streamTraceCapacity_pos (min_le_left _ _)
    (streamFirstEnergy_controls_mean g s t R)

/-- The angular Gram dominates the ambient cotangent form when its angular length is
positive away from the axis and bounded by its ambient value. -/
theorem streamAngularGram_cotangent_lower (S M t R h : ℝ) (hS : 0 < S) (hM : 0 < M)
    (hh0 : 0 ≤ h) (hhi : h ≤ M*(R^2+t^2)) (hpos : 0 < R^2+t^2 → 0 < h) (p : Fin 3 → ℝ) :
    (p 0)^2/S + ((p 1)^2+(p 2)^2)/M ≤ p ⬝ᵥ ((streamAngularGram S M t R h)⁻¹.mulVec p) := by
  let d := R^2+t^2
  let b := (M*d-h)/(M*h*d)
  let B : Matrix (Fin 3) (Fin 3) ℝ :=
    !![1/S, 0, 0; 0, 1/M+b*R^2, -b*R*t; 0, -b*R*t, 1/M+b*t^2]
  have hdn : 0 ≤ d := by dsimp [d]; positivity
  have hinv : streamAngularGram S M t R h * B = 1 := by
    by_cases hz : d = 0
    · have hR : R = 0 := by dsimp [d] at hz; nlinarith [sq_nonneg t, sq_nonneg R]
      have ht : t = 0 := by dsimp [d] at hz; nlinarith [sq_nonneg R, sq_nonneg t]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [streamAngularGram, B, hR, ht, Matrix.mul_apply,
        Fin.sum_univ_three, Matrix.cons_val, hS.ne', hM.ne']
    · have hh := (hpos (lt_of_le_of_ne hdn (Ne.symm hz))).ne'
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [streamAngularGram, B, Matrix.mul_apply, Fin.sum_univ_three, Matrix.cons_val,
          hS.ne', b, d] <;> field_simp [hM.ne', hh, show R^2+t^2 ≠ 0 from hz] <;> ring
  have hb : 0 ≤ b := div_nonneg (sub_nonneg.mpr hhi) (by positivity)
  rw [Matrix.inv_eq_right_inv hinv]
  calc
    _ ≤ (p 0)^2/S + ((p 1)^2+(p 2)^2)/M + b*(R*p 1-t*p 2)^2 :=
      le_add_of_nonneg_right (mul_nonneg hb (sq_nonneg _))
    _ = _ := by
      simp [B, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.cons_val]
      ring

/-- For the full horizontal metric, every covector retains its ambient kinetic energy.
The angular correction is nonnegative even when the third cotangent coordinate varies. -/
theorem streamChart_full_cotangent (g s t R : ℝ) (p : Fin 3 → ℝ) :
    let S := fieldMass (colourPart 0 (streamField outerStream))
    let M := fieldMass (colourPart 1 (streamField testStream))
    let h := horizontalSq g (streamChart s t R) (streamChart 0 R (-t))
    (p 0)^2/S + ((p 1)^2+(p 2)^2)/M ≤
      p ⬝ᵥ ((streamAngularGram S M t R h)⁻¹.mulVec p) := by
  intro S M h
  let d := R^2+t^2
  have hS : 0 < S := nestedStreamPlane_masses_pos.1
  have hM : 0 < M := nestedStreamPlane_masses_pos.2
  have hcap := streamAngular_bounds_of_trace g s t R _ streamTraceCapacity_pos
    (streamFirstEnergy_controls_mean g s t R)
  have hlo : M*d*streamTraceCapacity/(streamTraceCapacity+M*g^2*d) ≤ h := hcap.1
  have hhi : h ≤ M*d := by
    have hu := horizontalSq_le_fieldMass g (streamChart s t R) (streamChart 0 R (-t))
    simpa [streamChart_mass, h, M, d] using hu
  have hdn : 0 ≤ d := by dsimp [d]; positivity
  have hpos (hd : 0 < d) : 0 < h := lt_of_lt_of_le
    (div_pos (mul_pos (mul_pos hM hd) streamTraceCapacity_pos)
      (add_pos_of_pos_of_nonneg streamTraceCapacity_pos (by positivity))) hlo
  have hh0 : 0 ≤ h := (div_nonneg (mul_nonneg (mul_nonneg hM.le hdn) streamTraceCapacity_pos.le)
    (add_nonneg streamTraceCapacity_pos.le (by positivity))).trans hlo
  exact streamAngularGram_cotangent_lower S M t R h hS hM hh0 hhi hpos p

/-- For any such refinement the entire horizontal Gram is the one-generator Gram with
the Dirichlet capacity in place of its original translation mass. The other two colour
spaces may contain arbitrary Schwartz profiles. -/
theorem streamChart_refined_metric (E F H : Submodule ℝ Profile) (hχ : streamCutoff ∈ E)
    (hplat : ∀ f ∈ E, StreamPlateau f (f 0)) (hout : ∀ f ∈ E, ∀ x : Space, 4 < ‖x‖ → f x = 0)
    (g s t R : ℝ) (p : Fin 3 → ℝ) :
    (⨅ z : E × F × H, tangentCost g (streamChart s t R) (streamChart (p 0) (p 1) (p 2))
      ![z.1.val,z.2.1.val,z.2.2.val]) =
      p ⬝ᵥ (streamRotationGram (fieldMass (colourPart 0 (streamField outerStream)))
        (fieldMass (colourPart 1 (streamField testStream))) (streamCapacity E) g t R).mulVec p := by
  let S := fieldMass (colourPart 0 (streamField outerStream))
  let M := fieldMass (colourPart 1 (streamField testStream))
  let A := streamChart s t R
  let V := streamChart (p 0) (p 1) (p 2)
  let cost (z : E × F × H) := tangentCost g A V ![z.1.val,z.2.1.val,z.2.2.val]
  let base (q : ℝ) := S*(p 0)^2 + M*((p 1-q*g*R)^2+(p 2+q*g*t)^2)
  have hc := (streamCapacity_bounds E hχ hout).1
  have hn : ∀ z, 0 ≤ cost z := fun z => Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _
  have split (z : E × F × H) (q : ℝ) (hf : StreamPlateau z.1.val q) :
      cost z = base q + streamDirichlet z.1.val + fieldMass (gauss g A ![0,z.2.1.val,z.2.2.val]) :=
    streamChart_plateau_cost _ _ _ _ _ _ _ _ _ _ _ hf
  let U := {f : E // StreamPlateau f.val 1}
  letI : Nonempty U := ⟨⟨⟨streamCutoff,hχ⟩,streamCutoff_plateau⟩⟩
  rw [← streamRotationGram_min _ _ _ _ _ _ nestedStreamPlane_masses_pos.2.le
    (streamCapacityFloor_pos.trans_le hc)]
  change (⨅ z, cost z) = ⨅ q, base q + streamCapacity E*q^2
  apply le_antisymm
  · apply le_ciInf
    intro q
    have hh (f : U) : (⨅ z, cost z) ≤ base q + q^2 * streamDirichlet f.val.val := by
      let z : E × F × H := (q • f.val,0,0)
      have hf : StreamPlateau z.1.val q := fun x hx => by
        change q * f.val.val x = q
        rw [f.property x hx, mul_one]
      apply ciInf_le_of_le ⟨0, Set.forall_mem_range.mpr hn⟩ z
      rw [split z q hf]
      change base q + streamDirichlet (q • f.val.val) + fieldMass (gauss g A ![0,0,0]) ≤ _
      have hz : gauss g A ![0,0,0] = 0 := by
        funext i a
        ext x
        fin_cases a <;> simp [gauss, bracket_apply, cross_apply, Matrix.cons_val]
      simp [hz, fieldMass, mass, streamDirichlet_smul]
    have hb : BddBelow (Set.range (fun f : U => q^2 * streamDirichlet f.val.val)) :=
      ⟨0, Set.forall_mem_range.mpr (fun f => mul_nonneg (sq_nonneg _) (streamDirichlet_nonneg _))⟩
    rw [mul_comm (streamCapacity E), streamCapacity, Real.mul_iInf_of_nonneg (sq_nonneg _),
      add_ciInf hb]
    exact le_ciInf hh
  · apply le_ciInf
    intro z
    let q := z.1.val 0
    have hp := hplat z.1.val z.1.property
    rw [split z q hp]
    have hb (x : ℝ) : 0 ≤ base x + streamCapacity E*x^2 := by
      have hS : 0 ≤ S := nestedStreamPlane_masses_pos.1.le
      have hM : 0 ≤ M := nestedStreamPlane_masses_pos.2.le
      have hC := streamCapacityFloor_pos.le.trans hc
      dsimp [base]
      positivity
    apply ciInf_le_of_le ⟨0, Set.forall_mem_range.mpr hb⟩ q
    exact (add_le_add_right (streamCapacity_mul_sq_le E z.1 q hp) _).trans
      (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        integral_nonneg fun _ => sq_nonneg _))

/-- The horizontal conditional log square root, up to a constant on the fibre. -/
def streamLogRoot (J C R : ℝ) (p : Plane) : ℝ := -Real.log (J + C*(p.2^2 + R^2))/4

private theorem streamLogRoot_smooth {J C : ℝ} (hJ : 0 < J) (hC : 0 ≤ C) (R : ℝ) :
    ContDiff ℝ ∞ (streamLogRoot J C R) := by
  have hp (p : Plane) : 0 < J + C*(p.2^2+R^2) := by positivity
  unfold streamLogRoot
  exact ((show ContDiff ℝ ∞ (fun p : Plane => J + C*(p.2^2+R^2)) by fun_prop).log
    (fun p => (hp p).ne')).neg.div_const 4

/-- Only the inner amplitude contributes a negative drift term. The bound is uniform
in the frozen third-colour amplitude even as the horizontal determinant tends to zero. -/
theorem streamLogRoot_drift {α β J C : ℝ} (hJ : 0 < J) (hC : 0 ≤ C) (hβ : 0 ≤ β)
    (R : ℝ) (p : Plane) :
    -(β*(C/(2*J))) ≤ α * driftPotential (1,0) (planeDeriv (1,0) (streamLogRoot J C R)) p +
      β * driftPotential (0,1) (planeDeriv (0,1) (streamLogRoot J C R)) p := by
  let l := streamLogRoot J C R
  have hl := streamLogRoot_smooth hJ hC R
  have hd := hl.differentiable (by simp)
  have hs : planeDeriv (1,0) l = 0 := by
    funext ⟨s,t⟩
    rw [← deriv_slice' hd]
    simp [streamLogRoot]
  have ht : planeDeriv (0,1) l = fun p => -(C*p.2/(2*(J+C*(p.2^2+R^2)))) := by
    funext ⟨s,t⟩
    rw [← deriv_slice hd]
    simpa [streamLogRoot, neg_div] using (orbit_factor_derivatives hJ hC R t).1.neg.deriv
  have hd' : Differentiable ℝ (planeDeriv (0,1) l) :=
    (((contDiff_infty.mp hl 2).fderiv_right (m := 1) (by norm_num)).clm_apply
      (g := fun _ => ((0,1) : Plane)) contDiff_const).differentiable (by simp)
  change _ ≤ α * driftPotential (1,0) (planeDeriv (1,0) l) p +
    β * driftPotential (0,1) (planeDeriv (0,1) l) p
  rcases p with ⟨s,t⟩
  rw [hs, ht]
  unfold driftPotential
  rw [← deriv_slice (ht ▸ hd')]
  simp only [Pi.zero_apply, zero_pow (by decide : 2 ≠ 0), planeDeriv, fderiv_zero,
    ContinuousLinearMap.zero_apply, add_zero, mul_zero, zero_add]
  have hsecond := (orbit_factor_derivatives hJ hC R t).2.neg.deriv
  change deriv (fun x : ℝ => -(C*x/(2*(J+C*(x^2+R^2))))) t = _ at hsecond
  rw [hsecond]
  have hh := (abs_le.mp (orbit_factor_hessian_bound hJ hC t R)).2
  rw [← mul_neg]
  apply mul_le_mul_of_nonneg_left _ hβ
  linarith only [hh, sq_nonneg (-(C*t/(2*(J+C*(t^2+R^2)))))]

theorem streamChart_eq_plane (s t R : ℝ) :
    streamChart s t R = R • frozenStreamColour + s • colourPart 0 (streamField outerStream) +
      t • colourPart 1 (streamField testStream) := by
  funext i a
  simp only [Pi.add_apply, Pi.smul_apply]
  fin_cases a <;> simp [streamChart, frozenStreamColour, colourPart, Matrix.cons_val]

/-- A common positive floor for all refinements with a common capacity lower bound. -/
theorem streamChart_background_reference_floor {g J₀ : ℝ} (hg : g ≠ 0) (h₀ : 0 < J₀) :
    let S := colourPart 0 (streamField outerStream)
    let T := colourPart 1 (streamField testStream)
    let α := (2 * fieldMass S)⁻¹
    let β := (2 * fieldMass T)⁻¹
    ∃ e : ℝ, 0 < e ∧ ∀ (J : ℝ), J₀ ≤ J → ∀ (P : Field) (R : ℝ) (ψ : Plane → ℂ),
      let l := streamLogRoot J (fieldMass T * g^2)
      ContDiff ℝ ∞ ψ →
      HasCompactSupport ψ →
      e * (∫ p, Complex.normSq ((Real.exp (l R p) : ℂ) * ψ p)) ≤
        α * (∫ p, Complex.normSq ((Real.exp (l R p) : ℂ) * complexPlaneDeriv (1,0) ψ p)) +
        β * (∫ p, Complex.normSq ((Real.exp (l R p) : ℂ) * complexPlaneDeriv (0,1) ψ p)) +
        ∫ p : Plane, magnetic g (P + p.1 • S + p.2 • T) *
          Complex.normSq ((Real.exp (l R p) : ℂ) * ψ p) := by
  intro S T α β
  obtain ⟨hS, hT⟩ := nestedStreamPlane_masses_pos
  have hα : 0 < α := inv_pos.mpr (mul_pos (by norm_num) hS)
  have hβ : 0 < β := inv_pos.mpr (mul_pos (by norm_num) hT)
  let C := fieldMass T * g^2
  have hC : 0 ≤ C := mul_nonneg hT.le (sq_nonneg _)
  let D := β*(C/(2*J₀))
  have hD : 0 ≤ D := by dsimp [D]; positivity
  obtain ⟨e, he, hf⟩ := exists_measured_spectator_floor_complex g S T
    (colourPart_commuting 0 _) (colourPart_commuting 1 _) (nestedStreamPlane_mixed_positive hg)
    hα hβ hD
  refine ⟨e, he, fun J hJ₀ P R ψ => ?_⟩
  intro l hψ hs
  have hJ := h₀.trans_le hJ₀
  have hbudget : β*(C/(2*J)) ≤ D := mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_left hC (by positivity) (by linarith)) hβ.le
  exact hf P (l R) ψ (streamLogRoot_smooth hJ hC R) hψ hs
    (fun p => (neg_le_neg hbudget).trans (streamLogRoot_drift hJ hC hβ.le R p))

/-- A common positive floor for all refinements with a common capacity lower bound. -/
theorem streamChart_uniform_capacity_floor {g J₀ : ℝ} (hg : g ≠ 0) (h₀ : 0 < J₀) :
    let S := colourPart 0 (streamField outerStream)
    let T := colourPart 1 (streamField testStream)
    let α := (2 * fieldMass S)⁻¹
    let β := (2 * fieldMass T)⁻¹
    ∃ e : ℝ, 0 < e ∧ ∀ (J : ℝ), J₀ ≤ J → ∀ (R : ℝ) (ψ : Plane → ℂ),
      let l := streamLogRoot J (fieldMass T * g^2)
      ContDiff ℝ ∞ ψ →
      HasCompactSupport ψ →
      e * (∫ p, Complex.normSq ((Real.exp (l R p) : ℂ) * ψ p)) ≤
        α * (∫ p, Complex.normSq ((Real.exp (l R p) : ℂ) * complexPlaneDeriv (1,0) ψ p)) +
        β * (∫ p, Complex.normSq ((Real.exp (l R p) : ℂ) * complexPlaneDeriv (0,1) ψ p)) +
        ∫ p : Plane, magnetic g (streamChart p.1 p.2 R) *
          Complex.normSq ((Real.exp (l R p) : ℂ) * ψ p) := by
  intro S T α β
  obtain ⟨e, he, hf⟩ := streamChart_background_reference_floor hg h₀
  refine ⟨e, he, fun J hJ R ψ => ?_⟩
  simp_rw [streamChart_eq_plane]
  exact hf J hJ (R • frozenStreamColour) R ψ

/-- The full three-coordinate horizontal volume, conditioned on the third colour,
supports a common positive floor on the two interacting amplitudes. -/
theorem streamChart_conditional_floor {g : ℝ} (hg : g ≠ 0) :
    let S := colourPart 0 (streamField outerStream)
    let T := colourPart 1 (streamField testStream)
    let α := (2 * fieldMass S)⁻¹
    let β := (2 * fieldMass T)⁻¹
    let l := streamLogRoot (fieldMass streamTranslation) (fieldMass T * g^2)
    ∃ e : ℝ, 0 < e ∧ ∀ (R : ℝ) (ψ : Plane → ℂ), ContDiff ℝ ∞ ψ →
      HasCompactSupport ψ →
      e * (∫ p, Complex.normSq ((Real.exp (l R p) : ℂ) * ψ p)) ≤
        α * (∫ p, Complex.normSq ((Real.exp (l R p) : ℂ) * complexPlaneDeriv (1,0) ψ p)) +
        β * (∫ p, Complex.normSq ((Real.exp (l R p) : ℂ) * complexPlaneDeriv (0,1) ψ p)) +
        ∫ p : Plane, magnetic g (streamChart p.1 p.2 R) *
          Complex.normSq ((Real.exp (l R p) : ℂ) * ψ p) := by
  obtain ⟨e, he, hf⟩ := streamChart_uniform_capacity_floor hg streamTranslation_mass_pos
  exact ⟨e, he, hf _ le_rfl⟩

/-- A single energy floor for all background fields and all frozen radii of the
one-parameter orbit chart. A constant normalization of its density cancels on each slice. -/
theorem orbit_spectator_floor_uniform (g : ℝ) (S T : Field) (hS : CommutingMode S)
    (hT : CommutingMode T) (hK : 0 < magneticNormSq (mixedCurvature g S T))
    {α β J C₁ C₂ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hJ : 0 < J)
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) :
    ∃ e : ℝ, 0 < e ∧ ∀ (A : Field) (R : ℝ) (ψ : Plane → ℝ), ContDiff ℝ ∞ ψ →
      HasCompactSupport ψ →
      let l := fun x => orbitLogFactor (J + C₁*R^2) C₁ x - orbitLogFactor (J + C₂*R^2) C₂ x
      e * (∫ p, (Real.exp (l p) * ψ p)^2) ≤
        α * (∫ p, (Real.exp (l p) * planeDeriv (1, 0) ψ p)^2) +
        β * (∫ p, (Real.exp (l p) * planeDeriv (0, 1) ψ p)^2) +
        ∫ p : Plane, magnetic g (A + p.1 • S + p.2 • T) * (Real.exp (l p) * ψ p)^2 := by
  let D := (α+β)*(C₁/(2*J)+C₂/(2*J))
  have hD : 0 ≤ D := by dsimp [D]; positivity
  obtain ⟨e, he, hf⟩ := exists_measured_spectator_floor g S T hS hT hK hα hβ hD
  refine ⟨e, he, fun A R ψ hψ hs => ?_⟩
  have haux {C : ℝ} (hC : 0 ≤ C) : J ≤ J + C*R^2 :=
    le_add_of_nonneg_right (mul_nonneg hC (sq_nonneg _))
  have hterm {C : ℝ} (hC : 0 ≤ C) : C/(2*(J+C*R^2)) ≤ C/(2*J) :=
    div_le_div_of_nonneg_left hC (by positivity) (by linarith only [haux hC])
  apply hf A _ ψ ((orbitLogFactor_smooth (hJ.trans_le (haux hC₁)) hC₁).sub
    (orbitLogFactor_smooth (hJ.trans_le (haux hC₂)) hC₂)) hψ hs
  intro p
  apply le_trans _ (orbit_density_loss (hJ.trans_le (haux hC₁)) (hJ.trans_le (haux hC₂))
    hC₁ hC₂ hα.le hβ.le p)
  exact neg_le_neg (mul_le_mul_of_nonneg_left (add_le_add (hterm hC₁) (hterm hC₂))
    (add_nonneg hα.le hβ.le))

/-- Volume of a horizontal Gram matrix in ambient orthonormal coordinates. The bound
depends only on a lower eigenvalue and the sum of the eigenvalue deficits. -/
theorem horizontal_volume_bounds {n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ) (hG : G.IsHermitian)
    {δ L : ℝ} (hδ : 0 < δ) (hlo : ∀ i, δ ≤ hG.eigenvalues i)
    (hhi : ∀ i, hG.eigenvalues i ≤ 1) (htrace : ∑ i, (1 - hG.eigenvalues i) ≤ L) :
    Real.exp (-L / (2 * δ)) ≤ Real.sqrt G.det ∧ Real.sqrt G.det ≤ 1 := by
  let v := hG.eigenvalues
  have hp (i) : 0 < v i := hδ.trans_le (hlo i)
  have he : G.det = ∏ i, v i := hG.det_eq_prod_eigenvalues
  have hdet : 0 < G.det := he ▸ Finset.prod_pos fun i _ => hp i
  have hl (i) : -((1 - v i) / δ) ≤ Real.log (v i) := by
    have h := div_le_div_of_nonneg_left (sub_nonneg.mpr (hhi i)) hδ (hlo i)
    calc
      _ ≤ -((1 - v i) / v i) := neg_le_neg h
      _ = 1 - (v i)⁻¹ := by field_simp [(hp i).ne']; ring
      _ ≤ _ := Real.one_sub_inv_le_log_of_pos (hp i)
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun i _ => hl i
  rw [Finset.sum_neg_distrib, ← Finset.sum_div] at hsum
  constructor
  · rw [← Real.log_le_log_iff (Real.exp_pos _) (Real.sqrt_pos.2 hdet), Real.log_exp,
      Real.log_sqrt hdet.le, he, Real.log_prod (fun i _ => (hp i).ne')]
    have h := div_le_div_of_nonneg_right htrace hδ.le
    change (∑ i, (1 - v i)) / δ ≤ _ at h
    linarith only [hsum, h, show -L/(2*δ) = -(L/δ)/2 by ring]
  · have hprod : ∏ i, v i ≤ 1 := Finset.prod_le_one (fun i _ => (hp i).le) (fun i _ => hhi i)
    rw [he]
    simpa using Real.sqrt_le_sqrt hprod

/-- A bounded density change preserves a floor on a nonnegative form. The densities
may be divided by any common constant on the conditioned plane. -/
theorem comparable_density_floor {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (ρ w E : Ω → ℝ) {a b m : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hm : 0 ≤ m)
    (hw : ∀ x, 0 ≤ w x) (hE : ∀ x, 0 ≤ E x) (hρ : ∀ x, a ≤ ρ x ∧ ρ x ≤ b)
    (iw : Integrable w μ) (iE : Integrable E μ) (iρw : Integrable (fun x => ρ x * w x) μ)
    (iρE : Integrable (fun x => ρ x * E x) μ) (hflat : m * (∫ x, w x ∂μ) ≤ ∫ x, E x ∂μ) :
    (a/b*m) * (∫ x, ρ x * w x ∂μ) ≤ ∫ x, ρ x * E x ∂μ := by
  have hn := integral_mono iρw (iw.const_mul b) fun x =>
    mul_le_mul_of_nonneg_right (hρ x).2 (hw x)
  have he := integral_mono (iE.const_mul a) iρE fun x =>
    mul_le_mul_of_nonneg_right (hρ x).1 (hE x)
  rw [integral_const_mul] at hn he
  calc
    _ ≤ (a/b*m) * (b * ∫ x, w x ∂μ) := mul_le_mul_of_nonneg_left hn (by positivity)
    _ = a * (m * ∫ x, w x ∂μ) := by field_simp
    _ ≤ _ := (mul_le_mul_of_nonneg_left hflat ha).trans he

/-- Horizontal volume of the three retained coordinates, with the third coordinate frozen. -/
def streamFullVolume (g R : ℝ) (p : Plane) : ℝ :=
  let S := fieldMass (colourPart 0 (streamField outerStream))
  let M := fieldMass (colourPart 1 (streamField testStream))
  let h := horizontalSq g (streamChart p.1 p.2 R) (streamChart 0 R (-p.2))
  Real.sqrt (streamAngularGram S M p.2 R h).det

/-- The extra cost of unrestricted Gauss minimization for a nonnegative reference
allocation. The reference allocation uses the one-generator volume. -/
theorem streamFullVolume_relative_budget (g R : ℝ) (p : Plane) {B : ℝ} (hB : 0 ≤ B) :
    let S := fieldMass (colourPart 0 (streamField outerStream))
    let M := fieldMass (colourPart 1 (streamField testStream))
    let J := fieldMass streamTranslation
    let a := Real.sqrt (streamTraceCapacity/J)
    Real.sqrt (streamRotationGram S M J g p.2 R).det * B ≤ streamFullVolume g R p * (B/a) := by
  intro S M J a
  have ha : 0 < a := Real.sqrt_pos.2 (div_pos streamTraceCapacity_pos streamTranslation_mass_pos)
  have hlo := (streamChart_full_density_bounds g p.1 p.2 R).1
  change a * Real.sqrt (streamRotationGram S M J g p.2 R).det ≤ streamFullVolume g R p at hlo
  calc
    _ = (a * Real.sqrt (streamRotationGram S M J g p.2 R).det) * (B/a) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hlo (div_nonneg hB ha.le)

theorem continuous_streamChart (R : ℝ) : Continuous (fun p : Plane => streamChart p.1 p.2 R) := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro a
  fin_cases a
  · exact continuous_fst.smul continuous_const
  · exact continuous_snd.smul continuous_const
  · exact continuous_const

theorem streamAngularVolume_measurable (g R S M : ℝ) (A : Plane → Field) (hc : Continuous A) :
    Measurable (fun p : Plane => Real.sqrt (streamAngularGram S M p.2 R
      (horizontalSq g (A p) (streamChart 0 R (-p.2)))).det) := by
  let W (p : Plane) := streamChart 0 R (-p.2)
  have hw (i a : Fin 3) : Continuous (fun p => W p i a) := by
    fin_cases a
    · exact continuous_const
    · exact continuous_const
    · exact continuous_snd.neg.smul continuous_const
  have hu : UpperSemicontinuous (fun p => horizontalSq g (A p) (W p)) := by
    apply upperSemicontinuous_ciInf
    · exact fun p => ⟨0, Set.forall_mem_range.mpr (fun η => Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _)⟩
    · intro η
      apply Continuous.upperSemicontinuous
      exact continuous_finset_sum _ fun i _ => continuous_finset_sum _ fun a _ =>
        continuous_mass.comp ((hw i a).sub ((continuous_gauss_connection g η i a).comp hc))
  simp only [streamAngularGram_det]
  have hm := hu.measurable
  apply Real.continuous_sqrt.measurable.comp
  apply Measurable.ite (measurableSet_eq_fun (by fun_prop) measurable_const) measurable_const
  exact (measurable_const.mul hm).div (by fun_prop)

private theorem streamFullVolume_measurable (g R : ℝ) : Measurable (streamFullVolume g R) :=
  streamAngularVolume_measurable g R _ _ _ (continuous_streamChart R)

private theorem stream_reference_volume (S M J g R : ℝ) (hS : 0 < S) (hM : 0 < M) (hJ : 0 < J)
    (p : Plane) :
    Real.sqrt (streamRotationGram S M J g p.2 R).det =
      Real.sqrt (S*M^2*J) * Real.exp (streamLogRoot J (M*g^2) R p)^2 := by
  let D := J + M*g^2*(R^2+p.2^2)
  have hD : 0 < D := by dsimp [D]; positivity
  have he : Real.exp (streamLogRoot J (M*g^2) R p)^4 = D⁻¹ := by
    rw [← Real.exp_nat_mul]
    change Real.exp (4 * (-Real.log (J+M*g^2*(p.2^2+R^2))/4)) = _
    rw [add_comm (p.2^2), show 4 * (-Real.log D/4) = -Real.log D by ring,
      Real.exp_neg, Real.exp_log hD]
  rw [streamRotationGram_det _ _ _ _ _ _ hM.le hJ, Real.sqrt_div (by positivity)]
  have he' : Real.exp (streamLogRoot J (M*g^2) R p)^2 = (Real.sqrt D)⁻¹ := by
    apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
    rw [← pow_mul, inv_pow, Real.sq_sqrt hD.le]
    exact he
  rw [he', div_eq_mul_inv]

/-- A common two-mode floor for every frozen magnetic background and every measurable
volume between the reference multiples, including a positive fibre normalization. -/
theorem stream_comparable_background_floor {g : ℝ} (hg : g ≠ 0) :
    let X := colourPart 0 (streamField outerStream)
    let Y := colourPart 1 (streamField testStream)
    let S := fieldMass X
    let M := fieldMass Y
    let J := fieldMass streamTranslation
    ∃ e : ℝ, 0 < e ∧ ∀ (P : Field) (R n : ℝ) (ρ : Plane → ℝ), 0 < n → Measurable ρ →
      (∀ p, let v := Real.sqrt (streamRotationGram S M J g p.2 R).det * n
            Real.sqrt (streamTraceCapacity/J) * v ≤ ρ p ∧ ρ p ≤ v) →
      ∀ ψ : Plane → ℂ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      e * (∫ p, ρ p * Complex.normSq (ψ p)) ≤
        ∫ p, ρ p * ((2*S)⁻¹ * Complex.normSq (complexPlaneDeriv (1,0) ψ p) +
          (2*M)⁻¹ * Complex.normSq (complexPlaneDeriv (0,1) ψ p) +
          magnetic g (P + p.1 • X + p.2 • Y) * Complex.normSq (ψ p)) := by
  intro X Y S M J
  let a := Real.sqrt (streamTraceCapacity/J)
  have hS : 0 < S := nestedStreamPlane_masses_pos.1
  have hM : 0 < M := nestedStreamPlane_masses_pos.2
  have hJ : 0 < J := streamTranslation_mass_pos
  have ha : 0 < a := Real.sqrt_pos.2 (div_pos streamTraceCapacity_pos hJ)
  obtain ⟨m, hm, hf⟩ := streamChart_background_reference_floor hg streamTranslation_mass_pos
  refine ⟨a*m, mul_pos ha hm, fun P R n ρ hn hmeas hb₀ ψ hψ hs => ?_⟩
  let c := Real.sqrt (S*M^2*J)*n
  have hc : 0 < c := by dsimp [c]; positivity
  let r (p : Plane) := Real.exp (streamLogRoot J (M*g^2) R p)^2
  have hr : Continuous r :=
    (Real.continuous_exp.comp (streamLogRoot_smooth hJ (by positivity) R).continuous).pow 2
  let V (p : Plane) := magnetic g (P + p.1 • X + p.2 • Y)
  have hV : Continuous V := continuous_spectator_magnetic g P X Y
    (colourPart_commuting 0 _) (colourPart_commuting 1 _)
  let w (p : Plane) := Complex.normSq (ψ p)
  let d (v : Plane) (p : Plane) := Complex.normSq (complexPlaneDeriv v ψ p)
  have hdc (v : Plane) : Continuous (d v) := Complex.continuous_normSq.comp
    ((hψ.continuous_fderiv (by simp)).clm_apply continuous_const)
  have hds (v : Plane) : HasCompactSupport (d v) :=
    (hs.fderiv_apply ℝ v).comp_left (g := Complex.normSq) Complex.normSq_zero
  have hwc : Continuous w := Complex.continuous_normSq.comp hψ.continuous
  have hws : HasCompactSupport w := hs.comp_left (g := Complex.normSq) Complex.normSq_zero
  let α := (2*S)⁻¹
  let β := (2*M)⁻¹
  let U (p : Plane) := α*d (1,0) p + β*d (0,1) p + V p*w p
  have hUc : Continuous U := ((continuous_const.mul (hdc _)).add
    (continuous_const.mul (hdc _))).add (hV.mul hwc)
  have hUs : HasCompactSupport U :=
    (((hds _).mul_left).add ((hds _).mul_left)).add hws.mul_left
  have hUn (p : Plane) : 0 ≤ U p := by
    have hv : 0 ≤ V p := div_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _) (by norm_num)
    exact add_nonneg (add_nonneg (mul_nonneg (by dsimp [α]; positivity) (Complex.normSq_nonneg _))
      (mul_nonneg (by dsimp [β]; positivity) (Complex.normSq_nonneg _)))
        (mul_nonneg hv (Complex.normSq_nonneg _))
  have hi {v : Plane → ℝ} (hv : Continuous v) (hs : HasCompactSupport v) :
      Integrable (fun p => r p * v p) := (hr.mul hv).integrable_of_hasCompactSupport hs.mul_left
  have hf' : m*(∫ p, r p*w p) ≤ ∫ p, r p*U p := by
    have h := hf J le_rfl P R ψ hψ hs
    simp only [Complex.normSq_mul, Complex.normSq_ofReal, ← sq] at h
    change m*(∫ p, r p*w p) ≤ α*(∫ p, r p*d (1,0) p) + β*(∫ p, r p*d (0,1) p) +
      ∫ p, V p*(r p*w p) at h
    refine h.trans_eq ?_
    have h1 := (hi (hdc (1,0)) (hds _)).const_mul α
    have h2 := (hi (hdc (0,1)) (hds _)).const_mul β
    have h12 : Integrable (fun p => α*(r p*d (1,0) p) + β*(r p*d (0,1) p)) := h1.add h2
    have h3 : Integrable (fun p => r p*(V p*w p)) := hi (hV.mul hwc) (hws.mul_left (f := V))
    simp_rw [show ∀ p, V p*(r p*w p) = r p*(V p*w p) from fun p => by ring]
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add h1 h2,
      ← integral_add h12 h3]
    apply integral_congr_ae (ae_of_all _ fun p => ?_)
    dsimp [U]
    ring
  have hb (p : Plane) : a*(c*r p) ≤ ρ p ∧ ρ p ≤ c*r p := by
    have h := hb₀ p
    dsimp only at h
    rw [stream_reference_volume S M J g R hS hM hJ p] at h
    have he : c*r p = (Real.sqrt (S*M^2*J)*r p)*n := by dsimp only [c]; ring
    rwa [he]
  have hρ (p : Plane) : 0 ≤ ρ p :=
    (mul_nonneg ha.le (mul_nonneg hc.le (sq_nonneg _))).trans (hb p).1
  have compare (v : Plane → ℝ) (hv : Continuous v) (hs : HasCompactSupport v)
      (hn : ∀ p, 0 ≤ v p) :
      (a*c)*(∫ p, r p*v p) ≤ ∫ p, ρ p*v p ∧ (∫ p, ρ p*v p) ≤ c*(∫ p, r p*v p) := by
    have iv := hi hv hs
    have iρ : Integrable (fun p => ρ p*v p) := by
      apply (iv.const_mul c).mono' (hmeas.mul hv.measurable
        |>.aestronglyMeasurable)
      filter_upwards with p
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hρ p) (hn p)), ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hb p).2 (hn p)
    constructor
    · rw [← integral_const_mul]
      apply integral_mono (iv.const_mul _) iρ
      intro p
      calc
        _ = (a*(c*r p))*v p := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (hb p).1 (hn p)
    · rw [← integral_const_mul]
      apply integral_mono iρ (iv.const_mul _)
      intro p
      change ρ p*v p ≤ c*(r p*v p)
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hb p).2 (hn p)
  have hw := (compare w hwc hws (fun p => Complex.normSq_nonneg _)).2
  have hu := (compare U hUc hUs hUn).1
  calc
    _ ≤ (a*m)*(c*(∫ p, r p*w p)) := mul_le_mul_of_nonneg_left hw (mul_pos ha hm).le
    _ = (a*c)*(m*(∫ p, r p*w p)) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hf' (mul_pos ha hc).le).trans hu

/-- Fixed-width conditional energy floor with the actual unrestricted horizontal volume.
The flat derivative terms are the ambient cotangent lower bound. -/
theorem streamChart_full_conditional_floor {g : ℝ} (hg : g ≠ 0) :
    let S := fieldMass (colourPart 0 (streamField outerStream))
    let M := fieldMass (colourPart 1 (streamField testStream))
    ∃ e : ℝ, 0 < e ∧ ∀ (R : ℝ) (ψ : Plane → ℂ), ContDiff ℝ ∞ ψ →
      HasCompactSupport ψ →
      e * (∫ p, streamFullVolume g R p * Complex.normSq (ψ p)) ≤
        ∫ p, streamFullVolume g R p *
          ((2*S)⁻¹ * Complex.normSq (complexPlaneDeriv (1,0) ψ p) +
           (2*M)⁻¹ * Complex.normSq (complexPlaneDeriv (0,1) ψ p) +
           magnetic g (streamChart p.1 p.2 R) * Complex.normSq (ψ p)) := by
  intro S M
  obtain ⟨e, he, hf⟩ := stream_comparable_background_floor hg
  refine ⟨e, he, fun R ψ hψ hs => ?_⟩
  have hb (p : Plane) := streamChart_full_density_bounds g p.1 p.2 R
  have h := hf (R • frozenStreamColour) R 1 (streamFullVolume g R) zero_lt_one
    (streamFullVolume_measurable g R) (fun p => by simpa only [mul_one] using hb p) ψ hψ hs
  simpa only [← streamChart_eq_plane] using h

end

end BookProof.YangMillsGaussDilation
