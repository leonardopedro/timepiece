import BookProof.ChapterSolovayCoordinates

/-! # Spatial widening and the infinitesimal Gauss quotient

Real SU(2) Schwartz connections on three-dimensional space. The squared length on the
tangent quotient is the infimum of the ambient squared length over all local gauge
tangents. Spatial widening transports the entire minimizing family bijectively.
A noncommuting transverse ray gives a finite, nonzero-norm trial on its induced curve.
Regular finite charts have the same energy scaling. The countable coordinate Mehler law
detects a separate obstruction to rescaling all the spectator coefficients at once.
-/

namespace BookProof.YangMillsGaussDilation

open MeasureTheory LineDeriv
open scoped SchwartzMap Pointwise Matrix

noncomputable section

abbrev Space := Fin 3 → ℝ
abbrev Profile := 𝓢(Space, ℝ)
abbrev Gauge := Fin 3 → Profile
abbrev Field := Fin 3 → Gauge

def axis (i : Fin 3) : Space := Pi.single i 1

private def prod (u v : Profile) : Profile :=
  SchwartzMap.pairing (ContinuousLinearMap.mul ℝ ℝ) u v

private theorem prod_apply (u v : Profile) (x : Space) : prod u v x = u x * v x := rfl

/-- The signed colour bracket in the real SU(2) block. -/
def bracket (u v : Gauge) : Gauge :=
  ![prod (u 1) (v 2) - prod (u 2) (v 1), prod (u 2) (v 0) - prod (u 0) (v 2),
    prod (u 0) (v 1) - prod (u 1) (v 0)]

theorem bracket_apply (u v : Gauge) (a : Fin 3) (x : Space) :
    bracket u v a x = ((fun b => u b x) ⨯₃ (fun b => v b x)) a := by
  fin_cases a <;> rfl

def gauss (g : ℝ) (A : Field) (ω : Gauge) (i a : Fin 3) : Profile :=
  ∂_{axis i} (ω a) + g • bracket (A i) ω a

theorem continuous_gauss_connection (g : ℝ) (η : Gauge) (i a : Fin 3) :
    Continuous (fun A : Field => gauss g A η i a) := by
  have hp (j k : Fin 3) : Continuous (fun A : Field => prod (A i j) (η k)) :=
    (SchwartzMap.pairing_continuous_left (ContinuousLinearMap.mul ℝ ℝ) (η k)).comp
      ((continuous_apply j).comp (continuous_apply i))
  fin_cases a <;> simp only [gauss, bracket] <;>
    exact continuous_const.add (continuous_const.smul ((hp _ _).sub (hp _ _)))

def curvature (g : ℝ) (A : Field) (i j a : Fin 3) : Profile :=
  ∂_{axis i} (A j a) - ∂_{axis j} (A i a) + g • bracket (A i) (A j) a

def mass (u : Profile) : ℝ := ∫ x, (u x)^2

private theorem integrable_pair (u v : Profile) : Integrable fun x => u x * v x :=
  (prod u v).integrable

def magnetic (g : ℝ) (A : Field) : ℝ :=
  (∑ i, ∑ j, ∑ a, mass (curvature g A i j a)) / 4

def tangentCost (g : ℝ) (A V : Field) (ω : Gauge) : ℝ :=
  ∑ i, ∑ a, mass (V i a - gauss g A ω i a)

def horizontalSq (g : ℝ) (A V : Field) : ℝ := ⨅ ω : Gauge, tangentCost g A V ω

/-- Pull back a Schwartz profile by multiplication of its argument by a nonzero scalar. -/
def pull (c : ℝˣ) : Profile →L[ℝ] Profile :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℝ (c • ContinuousLinearEquiv.refl ℝ Space)

private theorem pull_apply (c : ℝˣ) (u : Profile) (x : Space) :
    pull c u x = u ((c : ℝ) • x) := rfl

private theorem deriv_pull (c : ℝˣ) (u : Profile) (i : Fin 3) :
    ∂_{axis i} (pull c u) = (c : ℝ) • pull c (∂_{axis i} u) := by
  unfold pull
  rw [SchwartzMap.lineDerivOp_compCLMOfContinuousLinearEquiv, ContinuousLinearEquiv.smul_apply]
  simp [lineDerivOp_left_smul]

private theorem pull_surjective (c : ℝˣ) :
    Function.Surjective (fun ω : Gauge => fun a => pull c (ω a)) := by
  intro ω
  refine ⟨fun a => pull c⁻¹ (ω a), ?_⟩
  funext a
  ext x
  simp [pull_apply, smul_smul]

/-- At width L, c = 1/L. The connection and its velocity have the same scaling. -/
def dilate (c : ℝˣ) (A : Field) (i a : Fin 3) : Profile :=
  (c : ℝ) • pull c (A i a)

private theorem bracket_scale (c : ℝˣ) (s t : ℝ) (u v : Gauge) (a : Fin 3) :
    bracket (fun b => s • pull c (u b)) (fun b => t • pull c (v b)) a =
      (s*t) • pull c (bracket u v a) := by
  ext x
  fin_cases a <;> simp [bracket, Matrix.cons_val, prod_apply, pull_apply] <;> ring

theorem gauss_dilate (c : ℝˣ) (g : ℝ) (A : Field) (ω : Gauge) (i a : Fin 3) :
    gauss g (dilate c A) (fun b => pull c (ω b)) i a = (c : ℝ) • pull c (gauss g A ω i a) := by
  have hb := bracket_scale c c 1 (A i) ω a
  simp only [one_smul, mul_one] at hb
  change bracket (dilate c A i) _ a = _ at hb
  simp only [gauss, deriv_pull, hb, map_add, map_smul, smul_add, smul_comm g (c : ℝ)]

theorem curvature_dilate (c : ℝˣ) (g : ℝ) (A : Field) (i j a : Fin 3) :
    curvature g (dilate c A) i j a = (c : ℝ)^2 • pull c (curvature g A i j a) := by
  have hb := bracket_scale c c c (A i) (A j) a
  change bracket (dilate c A i) (dilate c A j) a = _ at hb
  simp only [curvature, hb, dilate, lineDerivOp_smul, deriv_pull, map_add, map_sub,
    map_smul, smul_add, smul_sub, smul_smul, sq, mul_comm g ((c : ℝ) * c)]

private theorem mass_scaled {L : ℝ} (hL : 0 < L) (s : ℝ) (u : Profile) :
    mass (s • pull (Units.mk0 L hL.ne')⁻¹ u) = s^2 * L^3 * mass u := by
  unfold mass
  simp only [SchwartzMap.smul_apply, smul_eq_mul, pull_apply, Units.val_inv_eq_inv_val,
    Units.val_mk0, mul_pow, integral_const_mul]
  rw [Measure.integral_comp_inv_smul_of_nonneg volume (fun x => (u x)^2) hL.le]
  simp [mul_assoc]

theorem magnetic_widen (L : ℝ) (hL : 0 < L) (g : ℝ) (A : Field) :
    magnetic g (dilate (Units.mk0 L hL.ne')⁻¹ A) = magnetic g A / L := by
  unfold magnetic
  simp only [curvature_dilate, mass_scaled hL, Units.val_inv_eq_inv_val, Units.val_mk0]
  have h : (L⁻¹^2)^2 * L^3 = L⁻¹ := by field_simp
  simp only [h, ← Finset.mul_sum]
  ring

private theorem cost_widen (L : ℝ) (hL : 0 < L) (g : ℝ) (A V : Field) (ω : Gauge) :
    let c := (Units.mk0 L hL.ne')⁻¹
    tangentCost g (dilate c A) (dilate c V) (fun a => pull c (ω a)) = L * tangentCost g A V ω := by
  dsimp only
  unfold tangentCost
  simp only [gauss_dilate, dilate, ← smul_sub, ← map_sub, mass_scaled hL,
    Units.val_inv_eq_inv_val, Units.val_mk0]
  have h : L⁻¹^2 * L^3 = L := by field_simp
  simp only [h, Finset.mul_sum]

/-- Quotient by every real Schwartz gauge tangent, allowing arbitrary spatial dependence. -/
theorem horizontalSq_widen (L : ℝ) (hL : 0 < L) (g : ℝ) (A V : Field) :
    let c := (Units.mk0 L hL.ne')⁻¹
    horizontalSq g (dilate c A) (dilate c V) = L * horizontalSq g A V := by
  intro c
  unfold horizontalSq
  rw [← (pull_surjective c).iInf_comp]
  calc
    _ = ⨅ ω, L * tangentCost g A V ω := iInf_congr fun ω => cost_widen L hL g A V ω
    _ = _ := (Real.smul_iInf_of_nonneg hL.le (tangentCost g A V)).symm

/-- Coulomb condition on the real Schwartz connection, separately in each colour. -/
def DivergenceFree (A : Field) : Prop :=
  ∀ a : Fin 3, ∑ i, ∂_{axis i} (A i a) = 0

def fieldMass (A : Field) : ℝ := ∑ i, ∑ a, mass (A i a)

private def pairingInt (u v : Profile) : ℝ := ∫ x, u x * v x

private theorem mass_sub (u v : Profile) :
    mass (u - v) = mass u + mass v - 2 * pairingInt u v := by
  have point (x : Space) : ((u - v) x)^2 = u x * u x + v x * v x - 2 * (u x * v x) := by
    simp only [SchwartzMap.sub_apply]
    ring
  simp only [mass, point, pairingInt, sq]
  rw [integral_sub (f := fun x => u x * u x + v x * v x)
    ((integrable_pair u u).add (integrable_pair v v)) ((integrable_pair u v).const_mul 2),
    integral_add (integrable_pair u u) (integrable_pair v v), integral_const_mul]

private theorem pairing_gauss (g : ℝ) (A V : Field) (ω : Gauge) (i a : Fin 3) :
    pairingInt (V i a) (gauss g A ω i a) =
      pairingInt (V i a) (∂_{axis i} (ω a)) + g * pairingInt (V i a) (bracket (A i) ω a) := by
  simp only [gauss, pairingInt, SchwartzMap.add_apply, SchwartzMap.smul_apply, smul_eq_mul,
    mul_add, mul_left_comm (V i a _) g, integral_add (integrable_pair _ _)
      ((integrable_pair _ _).const_mul g), integral_const_mul]

private theorem gradient_pair_sum (A : Field) (hA : DivergenceFree A) (ω : Gauge) :
    ∑ i, ∑ a, pairingInt (A i a) (∂_{axis i} (ω a)) = 0 := by
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro a _
  simp only [pairingInt, SchwartzMap.integral_mul_lineDerivOp_right_eq_neg_left,
    Finset.sum_neg_distrib]
  rw [← integral_finset_sum _ (fun i _ => integrable_pair (∂_{axis i} (A i a)) (ω a))]
  suffices h : (fun x : Space => ∑ i, (∂_{axis i} (A i a)) x * ω a x) = 0 by simp [h]
  funext x
  rw [← Finset.sum_mul, ← SchwartzMap.sum_apply, hA a]
  simp

private theorem colour_pair_sum (q : ℝ) (u ω : Gauge) :
    ∑ a, pairingInt (u a) (bracket (q • u) ω a) = 0 := by
  unfold pairingInt
  rw [← integral_finset_sum _ (fun a _ => integrable_pair _ _)]
  suffices h : (fun x : Space => ∑ a, u a x * bracket (q • u) ω a x) = 0 by simp [h]
  funext x
  simp [Fin.sum_univ_three, bracket, Matrix.cons_val, prod_apply]
  ring

/-- On the ray qA of a transverse field, its radial velocity A is orthogonal to
every local Gauss tangent. The commutator cancels even at nonzero coupling. -/
theorem ray_cost_pythagoras (g q : ℝ) (A : Field) (hA : DivergenceFree A) (ω : Gauge) :
    tangentCost g (q • A) A ω = fieldMass A + fieldMass (gauss g (q • A) ω) := by
  have h : ∑ i, ∑ a, pairingInt (A i a) (gauss g (q • A) ω i a) = 0 := by
    simp only [pairing_gauss, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp [gradient_pair_sum A hA, colour_pair_sum, Pi.smul_apply]
  simp only [tangentCost, mass_sub, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, h, mul_zero, sub_zero, fieldMass]

private theorem fieldMass_nonneg (A : Field) : 0 ≤ fieldMass A := by
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun a _ =>
    integral_nonneg fun _ => sq_nonneg _

private theorem horizontalSq_of_cost (g : ℝ) (A V : Field)
    (h : ∀ ω : Gauge, fieldMass V ≤ tangentCost g A V ω) :
    horizontalSq g A V = fieldMass V := by
  apply le_antisymm _ (le_ciInf h)
  apply ciInf_le_of_le ⟨fieldMass V, Set.forall_mem_range.mpr h⟩ (0 : Gauge)
  have hz (i a : Fin 3) : gauss g A (0 : Gauge) i a = 0 := by
    fin_cases a <;> simp [gauss, bracket, prod, Matrix.cons_val]
  simp [tangentCost, hz, fieldMass]

theorem horizontalSq_ray (g q : ℝ) (A : Field) (hA : DivergenceFree A) :
    horizontalSq g (q • A) A = fieldMass A := by
  apply horizontalSq_of_cost
  intro ω
  rw [ray_cost_pythagoras g q A hA]
  exact le_add_of_nonneg_right (fieldMass_nonneg _)

/-- Spatial mass pairing, summed over spatial and colour components. -/
def fieldPair (V W : Field) : ℝ := ∑ i, ∑ a, pairingInt (V i a) (W i a)

theorem fieldPair_eq_integral (V W : Field) :
    fieldPair V W = ∫ x, ∑ i, ∑ a, V i a x * W i a x := by
  unfold fieldPair pairingInt
  simp_rw [← integral_finset_sum _ (fun _ _ => integrable_pair _ _)]
  rw [← integral_finset_sum _ (fun i _ => integrable_finset_sum _ (fun a _ =>
    integrable_pair (V i a) (W i a)))]

theorem fieldPair_zero_of_pointwise (V W : Field)
    (hp : ∀ x : Space, ∑ i, ∑ a, V i a x * W i a x = 0) : fieldPair V W = 0 := by
  simp [fieldPair_eq_integral, hp]

theorem fieldPair_self (V : Field) : fieldPair V V = fieldMass V := by
  simp only [fieldPair, fieldMass, pairingInt, mass, sq]

theorem fieldMass_sub (V W : Field) :
    fieldMass (V-W) = fieldMass V + fieldMass W - 2*fieldPair V W := by
  simp only [fieldMass, Pi.sub_apply, mass_sub, fieldPair, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, Finset.mul_sum]

theorem fieldPair_sub_left (V W Y : Field) :
    fieldPair (V-W) Y = fieldPair V Y - fieldPair W Y := by
  simp only [fieldPair, pairingInt, Pi.sub_apply, SchwartzMap.sub_apply, sub_mul,
    integral_sub (integrable_pair _ _) (integrable_pair _ _), Finset.sum_sub_distrib]

theorem fieldPair_gauss_of_divFree (g : ℝ) (A V : Field) (ω : Gauge) (hV : DivergenceFree V) :
    fieldPair V (gauss g A ω) = g * fieldPair V (fun i => bracket (A i) ω) := by
  simp only [fieldPair, pairing_gauss, Finset.sum_add_distrib, ← Finset.mul_sum,
    gradient_pair_sum V hV, zero_add]

theorem fieldPair_gauss_zero (g : ℝ) (A V : Field) (ω : Gauge) (hV : DivergenceFree V)
    (hr : ∀ x : Space, ∑ i, ∑ a, V i a x * bracket (A i) ω a x = 0) :
    fieldPair V (gauss g A ω) = 0 := by
  rw [fieldPair_gauss_of_divFree _ _ _ _ hV, fieldPair_zero_of_pointwise _ _ hr, mul_zero]

theorem gauss_add (g : ℝ) (A : Field) (η ω : Gauge) :
    gauss g A (η+ω) = gauss g A η + gauss g A ω := by
  funext i a
  ext x
  fin_cases a <;>
    simp [gauss, lineDerivOp_add, bracket_apply, cross_apply, Matrix.cons_val] <;> ring

/-- Enlarging the gauge span adds exactly the extra squared length when the new
velocity is orthogonal to the residual from the first gauge parameter. -/
theorem tangentCost_add_of_fieldPair_zero (g : ℝ) (A V : Field) (η ω : Gauge)
    (h : fieldPair (V - gauss g A η) (gauss g A ω) = 0) :
    tangentCost g A V (η+ω) = tangentCost g A V η + fieldMass (gauss g A ω) := by
  simp only [tangentCost, gauss_add, Pi.add_apply, ← sub_sub, mass_sub (V _ _ - _),
    Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  change _ - 2 * fieldPair (V - gauss g A η) (gauss g A ω) = _
  rw [h, mul_zero, sub_zero]
  rfl

theorem fieldPair_smul_left (r : ℝ) (V W : Field) : fieldPair (r • V) W = r * fieldPair V W := by
  simp only [fieldPair, pairingInt, Pi.smul_apply, SchwartzMap.smul_apply, smul_eq_mul,
    mul_assoc, integral_const_mul, Finset.mul_sum]

private theorem fieldPair_smul_right (r : ℝ) (V W : Field) :
    fieldPair V (r • W) = r * fieldPair V W := by
  simp only [fieldPair, pairingInt, Pi.smul_apply, SchwartzMap.smul_apply, smul_eq_mul,
    mul_left_comm (V _ _ _) r, integral_const_mul, Finset.mul_sum]

private theorem gauss_smul (g r : ℝ) (A : Field) (ω : Gauge) :
    gauss g A (r • ω) = r • gauss g A ω := by
  funext i a
  ext x
  fin_cases a <;>
    simp [gauss, lineDerivOp_smul, bracket_apply, cross_apply, Matrix.cons_val] <;> ring

theorem fieldMass_smul (r : ℝ) (V : Field) : fieldMass (r • V) = r^2 * fieldMass V := by
  simp [fieldMass, mass, mul_pow, integral_const_mul, Finset.mul_sum]

theorem tangentCost_eq_pair (g : ℝ) (A V : Field) (ω : Gauge) :
    tangentCost g A V ω = fieldMass V + fieldMass (gauss g A ω) - 2*fieldPair V (gauss g A ω) := by
  simp only [tangentCost, mass_sub, fieldMass, fieldPair, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, Finset.mul_sum]

/-- If two velocities pair proportionally with every local gauge tangent, their
squared lengths lost to the full Gauss projection are in the squared ratio. -/
theorem horizontalSq_of_pair_ratio (g : ℝ) (A V W : Field) (r : ℝ)
    (hp : ∀ ω, fieldPair V (gauss g A ω) = r * fieldPair W (gauss g A ω)) :
    horizontalSq g A V = fieldMass V + r^2 * (horizontalSq g A W - fieldMass W) := by
  by_cases hr : r = 0
  · subst r
    simp only [zero_pow (by decide : 2 ≠ 0), zero_mul, add_zero]
    apply horizontalSq_of_cost
    intro ω
    rw [tangentCost_eq_pair, hp]
    simpa using fieldMass_nonneg (gauss g A ω)
  have he (ω : Gauge) : tangentCost g A V (r • ω) =
      tangentCost g A W ω * r^2 + (fieldMass V - fieldMass W*r^2) := by
    rw [tangentCost_eq_pair, tangentCost_eq_pair, gauss_smul, fieldMass_smul, fieldPair_smul_right,
      hp]
    ring
  have hs : Function.Surjective (fun ω : Gauge => r • ω) :=
    fun ω => ⟨r⁻¹ • ω, by simp only [smul_smul, mul_inv_cancel₀ hr, one_smul]⟩
  have hb : BddBelow (Set.range (fun ω => tangentCost g A W ω * r^2)) :=
    ⟨0, Set.forall_mem_range.mpr fun ω => mul_nonneg (Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _) (sq_nonneg r)⟩
  unfold horizontalSq
  rw [← hs.iInf_comp (tangentCost g A V)]
  simp_rw [he]
  rw [← ciInf_add hb, ← Real.iInf_mul_of_nonneg (sq_nonneg r)]
  ring

/-- A divergence-free packet velocity retains its full length if its pointwise
colour pairing with all local rotations vanishes after summing the spatial components. -/
theorem horizontalSq_of_rotation_orthogonal (g : ℝ) (A V : Field) (hV : DivergenceFree V)
    (hrot : ∀ (ω : Gauge) (x : Space), ∑ i, ∑ a, V i a x * bracket (A i) ω a x = 0) :
    horizontalSq g A V = fieldMass V := by
  apply horizontalSq_of_cost
  intro ω
  have hz := fieldPair_gauss_zero g A V ω hV (hrot ω)
  unfold fieldPair at hz
  simp only [tangentCost, mass_sub, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, hz, mul_zero, sub_zero, fieldMass, le_add_iff_nonneg_right]
  exact fieldMass_nonneg _

private theorem mixed_deriv (u : Profile) (i j : Fin 3) :
    ∂_{axis i} (∂_{axis j} u) = ∂_{axis j} (∂_{axis i} u) := by
  ext x
  have hd : Differentiable ℝ (fderiv ℝ (u : Space → ℝ)) :=
    ((u.smooth 2).fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have he (i j : Fin 3) : (∂_{axis i} (∂_{axis j} u)) x =
      (fderiv ℝ (fderiv ℝ (u : Space → ℝ)) x (axis i)) (axis j) := by
    simp only [SchwartzMap.lineDerivOp_apply_eq_fderiv]
    change fderiv ℝ (fun y => fderiv ℝ (u : Space → ℝ) y (axis j)) x (axis i) = _
    rw [fderiv_clm_apply (hd x) (differentiableAt_const _)]
    simp
  rw [he, he]
  exact ((u.smooth (n := 2)).contDiffAt.isSymmSndFDerivAt (by norm_num)) _ _

/-- Two transverse colours from a stream function. -/
def streamField (u : Profile) : Field :=
  ![![∂_{axis 1} u, 0, 0], ![-∂_{axis 0} u, -∂_{axis 2} u, 0], ![0, ∂_{axis 1} u, 0]]

theorem streamField_divergenceFree (u : Profile) : DivergenceFree (streamField u) := by
  intro a
  fin_cases a <;> simp [Fin.sum_univ_three, streamField, Matrix.cons_val, mixed_deriv u 0 1,
    mixed_deriv u 1 2]

theorem streamField_commutator (u : Profile) (x : Space) :
    bracket (streamField u 0) (streamField u 2) 2 x = ((∂_{axis 1} u) x)^2 := by
  simp [bracket, streamField, Matrix.cons_val, prod_apply, sq]

/-- A compactly supported stream which equals the second coordinate near zero. -/
def testStream : Profile :=
  let b : ContDiffBump (0 : Space) := ⟨1, 2, one_pos, by norm_num⟩
  let f : Space → ℝ := fun x => b x * x 1
  have hc : HasCompactSupport f := b.hasCompactSupport.mul_right
  hc.toSchwartzMap (b.contDiff.mul (contDiff_apply ℝ ℝ 1))

theorem testStream_derivative : (∂_{axis 1} testStream) 0 = 1 := by
  let b : ContDiffBump (0 : Space) := ⟨1, 2, one_pos, by norm_num⟩
  let p : Space →L[ℝ] ℝ := ContinuousLinearMap.proj 1
  have he : (testStream : Space → ℝ) =ᶠ[nhds 0] p := by
    filter_upwards [b.eventuallyEq_one] with x hx
    change b x * x 1 = x 1
    rw [show b x = 1 from hx, one_mul]
  rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, he.fderiv_eq, p.fderiv]
  simp [p, axis]

/-- For the test parameter `(testStream, 0, 0)`, the only surviving term of the gauge
velocity is the axis-1 derivative of `testStream`: the bracket terms vanish because the
other two colour profiles are zero. -/
theorem gauge_velocity_testStream (g : ℝ) (A : Field) :
    gauss g A ![testStream, 0, 0] 1 0 = ∂_{axis 1} testStream := by
  ext x
  simp [gauss, bracket, prod_apply, Matrix.cons_val]

/-- The first-colour, first-direction component of the gauge velocity at the spatial
origin equals one: the origin derivative of the test gauge velocity. -/
theorem gauge_velocity_origin_derivative (g : ℝ) (A : Field) :
    gauss g A ![testStream, 0, 0] 1 0 0 = 1 := by
  rw [gauge_velocity_testStream, testStream_derivative]

theorem testField_positive_mass : 0 < fieldMass (streamField testStream) := by
  have h : 0 < mass (∂_{axis 1} testStream) := by
    apply integral_pos_of_integrable_nonneg_nonzero (x := (0 : Space))
      ((∂_{axis 1} testStream).continuous.pow 2)
    · simpa only [sq] using integrable_pair (∂_{axis 1} testStream) (∂_{axis 1} testStream)
    · exact fun _ => sq_nonneg _
    · simp [testStream_derivative]
  have hn (u : Profile) : 0 ≤ mass u := integral_nonneg fun _ => sq_nonneg _
  simp only [fieldMass, Fin.sum_univ_three, streamField, Matrix.cons_val]
  linarith [hn (0 : Profile), hn (-∂_{axis 0} testStream), hn (-∂_{axis 2} testStream)]

private theorem mass_two_terms (s t : ℝ) (u v : Profile) :
    mass (s • u + t • v) =
      s^2 * mass u + t^2 * mass v + (2*s*t) * pairingInt u v := by
  have point (x : Space) : ((s • u + t • v) x)^2 =
      (s^2 * (u x * u x) + t^2 * (v x * v x)) + (2*s*t) * (u x * v x) := by
    simp only [SchwartzMap.add_apply, SchwartzMap.smul_apply, smul_eq_mul]
    ring
  simp only [mass, point, pairingInt, sq]
  rw [integral_add (f := fun x => s*s*(u x*u x) + t*t*(v x*v x))
      (((integrable_pair u u).const_mul _).add ((integrable_pair v v).const_mul _))
      ((integrable_pair u v).const_mul _),
    integral_add ((integrable_pair u u).const_mul _) ((integrable_pair v v).const_mul _)]
  simp only [integral_const_mul]

theorem mass_add_smul (t : ℝ) (u v : Profile) :
    mass (u + t • v) = mass u + t^2 * mass v + t * (2 * ∫ x, u x * v x) := by
  simpa [pairingInt, mul_comm 2 t, mul_assoc] using mass_two_terms 1 t u v

private theorem bracket_smul (q : ℝ) (u v : Gauge) (a : Fin 3) :
    bracket (q • u) (q • v) a = q^2 • bracket u v a := by
  ext x
  fin_cases a <;> simp [bracket, prod_apply, Matrix.cons_val] <;> ring

private theorem magnetic_ray_continuous (g : ℝ) (A : Field) :
    Continuous (fun q : ℝ => magnetic g (q • A)) := by
  have h (q : ℝ) (i j a : Fin 3) : curvature g (q • A) i j a =
      q • (∂_{axis i} (A j a) - ∂_{axis j} (A i a)) + (g*q^2) • bracket (A i) (A j) a := by
    change ∂_{axis i} (q • A j a) - ∂_{axis j} (q • A i a) +
      g • bracket (q • A i) (q • A j) a = _
    rw [lineDerivOp_smul, lineDerivOp_smul, bracket_smul, smul_smul, smul_sub]
  simp only [magnetic, h, mass_two_terms]
  fun_prop

/-- Rayleigh quotient on the induced one-dimensional curve qA. The arclength density
is constant along each transverse ray, so it cancels in the normalized quotient. -/
def rayEnergy (g : ℝ) (A : Field) (ψ : ℝ → ℝ) : ℝ :=
  ((∫ q, (deriv ψ q)^2) / (2 * fieldMass A) +
    ∫ q, magnetic g (q • A) * (ψ q)^2) / ∫ q, (ψ q)^2

private theorem dilate_smul (c : ℝˣ) (q : ℝ) (A : Field) :
    q • dilate c A = dilate c (q • A) := by
  funext i a
  change q • ((c : ℝ) • (pull c) (A i a)) = (c : ℝ) • (pull c) (q • A i a)
  rw [map_smul, smul_comm]

private theorem fieldMass_widen (L : ℝ) (hL : 0 < L) (A : Field) :
    fieldMass (dilate (Units.mk0 L hL.ne')⁻¹ A) = L * fieldMass A := by
  simp only [fieldMass, dilate, mass_scaled hL, Units.val_inv_eq_inv_val, Units.val_mk0]
  have h : L⁻¹^2 * L^3 = L := by field_simp
  simp only [h, Finset.mul_sum]

theorem rayEnergy_widen (L : ℝ) (hL : 0 < L) (g : ℝ) (A : Field) (ψ : ℝ → ℝ) :
    rayEnergy g (dilate (Units.mk0 L hL.ne')⁻¹ A) ψ = rayEnergy g A ψ / L := by
  simp only [rayEnergy, fieldMass_widen L hL, dilate_smul, magnetic_widen L hL]
  simp_rw [show ∀ q, magnetic g (q • A) / L * (ψ q)^2 =
      (magnetic g (q • A) * (ψ q)^2) / L by intro q; ring]
  rw [integral_div]
  ring

/-- A fixed wave packet supported on positive amplitudes, away from the zero connection. -/
def testWave : ContDiffBump (2 : ℝ) := ⟨1/4, 1/2, by norm_num, by norm_num⟩

theorem testWave_norm_pos : 0 < ∫ q : ℝ, (testWave q)^2 := by
  have hc := testWave.continuous.pow 2
  have hs : HasCompactSupport (fun q : ℝ => (testWave q)^2) := by
    simpa only [sq] using (testWave.hasCompactSupport.mul_right (f' := (testWave : ℝ → ℝ)))
  exact integral_pos_of_integrable_nonneg_nonzero (x := 2) hc
    (hc.integrable_of_hasCompactSupport hs) (fun _ => sq_nonneg _)
    (by simp [testWave.eventuallyEq_one.eq_of_nhds])

theorem testWave_energy_integrable (g : ℝ) (A : Field) :
    Integrable (fun q : ℝ => (deriv testWave q)^2) ∧
      Integrable (fun q : ℝ => magnetic g (q • A) * (testWave q)^2) := by
  have hd : Continuous (deriv (testWave : ℝ → ℝ)) :=
    (testWave.contDiff (n := 1)).continuous_deriv_one
  constructor
  · apply (hd.pow 2).integrable_of_hasCompactSupport
    simpa only [sq] using testWave.hasCompactSupport.deriv.mul_right (f' := deriv testWave)
  · have hc := (magnetic_ray_continuous g A).mul (testWave.continuous.pow 2)
    apply hc.integrable_of_hasCompactSupport
    have hs : HasCompactSupport (fun q : ℝ => (testWave q)^2) := by
      simpa only [sq] using testWave.hasCompactSupport.mul_right (f' := (testWave : ℝ → ℝ))
    exact hs.mul_left

/-- At every width the ray stays transverse to every local Gauss generator and has
a nonzero colour commutator. Its induced quantum energy can be made arbitrarily small. -/
theorem exists_soft_transverse_ray (g : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (L : ℝ) (hL : 0 < L), 1 ≤ L ∧
      let A := streamField testStream
      let B := dilate (Units.mk0 L hL.ne')⁻¹ A
      bracket (B 0) (B 2) 2 0 = L⁻¹^2 ∧
      (∀ q : ℝ, horizontalSq g (q • B) B = L * fieldMass A) ∧
      0 < L * fieldMass A ∧ rayEnergy g B testWave < ε := by
  let A := streamField testStream
  let E := rayEnergy g A testWave
  let L := 1 + |E|/ε
  have h1 : 1 ≤ L := le_add_of_nonneg_right (div_nonneg (abs_nonneg _) hε.le)
  have hL : 0 < L := lt_of_lt_of_le zero_lt_one h1
  let c := (Units.mk0 L hL.ne')⁻¹
  refine ⟨L, hL, h1, ?_, ?_, mul_pos hL testField_positive_mass, ?_⟩
  · change bracket (fun a => (c : ℝ) • pull c (A 0 a)) (fun a => (c : ℝ) • pull c (A 2 a)) 2 0 = _
    rw [bracket_scale]
    simp [A, c, pull_apply, streamField_commutator, testStream_derivative, sq]
  · intro q
    rw [dilate_smul, horizontalSq_widen L hL, horizontalSq_ray _ _ _ (streamField_divergenceFree _)]
  · rw [rayEnergy_widen L hL, div_lt_iff₀ hL]
    change E < ε * (1 + |E|/ε)
    rw [mul_add, mul_one, mul_div_cancel₀ _ hε.ne']
    linarith [le_abs_self E]

section PacketChart

variable {n : ℕ}

abbrev Amplitudes (n : ℕ) := Fin n → ℝ

/-- The spatial connection with amplitudes q in a finite family of Schwartz fields. -/
def packet (U : Fin n → Field) (q : Amplitudes n) : Field := ∑ j, q j • U j

theorem packet_widen (c : ℝˣ) (U : Fin n → Field) (q : Amplitudes n) :
    packet (fun j => dilate c (U j)) q = dilate c (packet U q) := by
  funext i a
  simp [packet, dilate, Finset.sum_apply, Pi.smul_apply, Finset.smul_sum, smul_comm (c : ℝ)]

/-- A matrix represents the horizontal metric if it reproduces the full Gauss
infimum on every velocity in the parameter chart. -/
def RepresentsMetric (g : ℝ) (U : Fin n → Field) (q : Amplitudes n)
    (G : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ v, v ⬝ᵥ G *ᵥ v = horizontalSq g (packet U q) (packet U v)

theorem representsMetric_widen (L : ℝ) (hL : 0 < L) (g : ℝ) (U : Fin n → Field)
    (q : Amplitudes n) (G : Matrix (Fin n) (Fin n) ℝ) (hG : RepresentsMetric g U q G) :
    RepresentsMetric g (fun j => dilate (Units.mk0 L hL.ne')⁻¹ (U j)) q (L • G) := by
  intro v
  rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, hG v, packet_widen, packet_widen,
    horizontalSq_widen L hL]

private def amplitudeDeriv (ψ : Amplitudes n → ℝ) (q : Amplitudes n) : Amplitudes n :=
  fun i => fderiv ℝ ψ q (Pi.single i 1)

/-- Riemannian Dirichlet and magnetic Rayleigh quotient on a regular amplitude chart.
Both integrals use the induced horizontal volume at the same connection. -/
def chartEnergy (g : ℝ) (U : Fin n → Field) (Ω : Set (Amplitudes n))
    (G : Amplitudes n → Matrix (Fin n) (Fin n) ℝ) (ψ : Amplitudes n → ℝ) : ℝ :=
  (∫ q in Ω, Real.sqrt (G q).det * ((amplitudeDeriv ψ q ⬝ᵥ (G q)⁻¹ *ᵥ amplitudeDeriv ψ q) / 2 +
    magnetic g (packet U q) * (ψ q)^2)) / ∫ q in Ω, Real.sqrt (G q).det * (ψ q)^2

/-- On every regular finite packet chart the normalized induced energy scales as
1/L. The determinant factor is common to the kinetic, potential and norm integrals. -/
theorem chartEnergy_widen (L : ℝ) (hL : 0 < L) (g : ℝ) (U : Fin n → Field)
    (Ω : Set (Amplitudes n)) (G : Amplitudes n → Matrix (Fin n) (Fin n) ℝ)
    (hΩ : MeasurableSet Ω) (hreg : ∀ q ∈ Ω, IsUnit (G q).det) (ψ : Amplitudes n → ℝ) :
    chartEnergy g (fun j => dilate (Units.mk0 L hL.ne')⁻¹ (U j)) Ω (fun q => L • G q) ψ =
      chartEnergy g U Ω G ψ / L := by
  let k := Real.sqrt (L^n)
  have hk : 0 < k := Real.sqrt_pos.2 (pow_pos hL _)
  have hdet (q : Amplitudes n) : Real.sqrt (L • G q).det = k * Real.sqrt (G q).det := by
    rw [Matrix.det_smul, Fintype.card_fin, Real.sqrt_mul (pow_nonneg hL.le _)]
  letI : Invertible L := invertibleOfNonzero hL.ne'
  have hinv (q : Amplitudes n) (hq : q ∈ Ω) :
      (L • G q)⁻¹ = L⁻¹ • (G q)⁻¹ := by rw [Matrix.inv_smul _ _ (hreg q hq), invOf_eq_inv]
  unfold chartEnergy
  simp only [hdet, packet_widen, magnetic_widen L hL]
  have hnum :
      (∫ q in Ω, k * Real.sqrt (G q).det *
        ((amplitudeDeriv ψ q ⬝ᵥ (L • G q)⁻¹ *ᵥ amplitudeDeriv ψ q) / 2 +
        magnetic g (packet U q) / L * (ψ q)^2)) =
      (k/L) * ∫ q in Ω, Real.sqrt (G q).det *
        ((amplitudeDeriv ψ q ⬝ᵥ (G q)⁻¹ *ᵥ amplitudeDeriv ψ q) / 2 +
        magnetic g (packet U q) * (ψ q)^2) := by
    rw [← integral_const_mul]
    apply setIntegral_congr_fun
    · exact hΩ
    · intro q hq
      dsimp only
      rw [hinv q hq, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
      ring
  rw [hnum]
  simp_rw [mul_assoc k, integral_const_mul]
  field_simp [hk.ne']

end PacketChart

section MehlerTail

open BookProof.ChapterSolovayCoordinates PhysHSGaussian Filter
open scoped Topology

/-- A changed finite head with the original spectators has a probability lift on
the unsplit Mehler space. The head-tail joint law is recovered exactly. -/
theorem exists_mehler_head_lift (k : ℕ) (ν : Measure (Fin k → ℝ)) [IsProbabilityMeasure ν]
    (hν : ν ≪ gaussianHead k) :
    ∃ μ : Measure CoordinateTail, IsProbabilityMeasure μ ∧ μ ≪ coordinateTailMeasure ∧
      μ.map (tailSplitEquiv k) = ν.prod coordinateTailMeasure := by
  let e := tailSplitEquiv k
  let μ := (ν.prod coordinateTailMeasure).map e.symm
  refine ⟨μ, Measure.isProbabilityMeasure_map e.symm.measurable.aemeasurable, ?_,
    e.map_map_symm⟩
  have h := (hν.prod (Measure.AbsolutelyContinuous.rfl (μ := coordinateTailMeasure))).map
    e.symm.measurable
  rwa [← tailSplitEquiv_map, e.map_symm_map] at h

/-- The probability lift is realized by a unit square-integrable amplitude on
the actual reference space. This supplies the norm and joint law needed before
testing membership in a physical Hamiltonian form domain. -/
theorem exists_mehler_head_wave (k : ℕ) (ν : Measure (Fin k → ℝ)) [IsProbabilityMeasure ν]
    (hν : ν ≪ gaussianHead k) :
    ∃ ψ : CoordinateTail → ℝ, MemLp ψ 2 coordinateTailMeasure ∧
      (∫ x, (ψ x)^2 ∂coordinateTailMeasure) = 1 ∧
      (coordinateTailMeasure.withDensity (fun x => ENNReal.ofReal ((ψ x)^2))).map
        (tailSplitEquiv k) = ν.prod coordinateTailMeasure := by
  obtain ⟨μ, hprob, hμ, hsplit⟩ := exists_mehler_head_lift k ν hν
  letI := hprob
  let ψ := fun x => Real.sqrt ((μ.rnDeriv coordinateTailMeasure x).toReal)
  have hm : Measurable ψ :=
    Real.continuous_sqrt.measurable.comp (Measure.measurable_rnDeriv _ _).ennreal_toReal
  have hs (x) : (ψ x)^2 = (μ.rnDeriv coordinateTailMeasure x).toReal :=
    Real.sq_sqrt ENNReal.toReal_nonneg
  refine ⟨ψ, (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).2 ?_, ?_, ?_⟩
  · simp_rw [hs]
    exact Measure.integrable_toReal_rnDeriv
  · simp_rw [hs]
    rw [Measure.integral_toReal_rnDeriv hμ, probReal_univ]
  · have hd : (fun x => ENNReal.ofReal ((ψ x)^2)) =ᵐ[coordinateTailMeasure]
        μ.rnDeriv coordinateTailMeasure := by
      filter_upwards [Measure.rnDeriv_lt_top μ coordinateTailMeasure] with x hx
      rw [hs, ENNReal.ofReal_toReal hx.ne]
    rwa [withDensity_congr_ae hd, Measure.withDensity_rnDeriv_eq μ _ hμ]

/-- Uniformly rescaling the countably many normalized coefficients of the Mehler tail
changes their almost-sure empirical second moment. -/
theorem mehlerTail_dilation_singular (s : ℝ) (hs : s ^ 2 ≠ 1) :
    coordinateTailMeasure.map (fun x : CoordinateTail => s • x) ⟂ₘ coordinateTailMeasure := by
  let T : Set CoordinateTail := {x | Tendsto (fun n => normSq n x / n) atTop (𝓝 1)}
  have hm : MeasurableSet T := by
    apply measurableSet_tendsto (𝓝 (1 : ℝ))
    intro n
    unfold normSq
    fun_prop
  refine ⟨T, hm, ?_, ae_iff.mp gaussian_concentration_sphere⟩
  rw [Measure.map_apply (by fun_prop) hm]
  apply measure_mono_null (t := Tᶜ) _ (ae_iff.mp gaussian_concentration_sphere)
  intro x hx hxT
  have ha (n : ℕ) : normSq n (s • x) / n = s^2 * (normSq n x / n) := by
    simp [normSq, Pi.smul_apply, mul_pow, ← Finset.mul_sum, mul_div_assoc]
  have hscaled : Tendsto (fun n => normSq n (s • x) / n) atTop (𝓝 (s^2)) := by
    simp_rw [ha]
    simpa using (show Tendsto (fun n => normSq n x / n) atTop (𝓝 1) from hxT).const_mul (s^2)
  exact hs (tendsto_nhds_unique hscaled hx)

/-- The same obstruction applies to every absolutely continuous reweighting of the
reference law. An identification of the physical measure with such a law is extra input. -/
theorem mehlerTail_widen_singular (L : ℝ) (hL : 1 < L) (μ : Measure CoordinateTail)
    (hμ : μ ≪ coordinateTailMeasure) :
    μ.map (fun x : CoordinateTail => Real.sqrt L • x) ⟂ₘ μ := by
  have h := mehlerTail_dilation_singular (Real.sqrt L)
    (by rw [Real.sq_sqrt (by linarith : 0 ≤ L)]; exact hL.ne')
  exact h.mono_ac (hμ.map (by fun_prop)) hμ

end MehlerTail

end
end BookProof.YangMillsGaussDilation
