import Mathlib
import BookProof.Attention.ChapterCoherentOverlap
import BookProof.Attention.ChapterCoherentGeometry

/-!
# Chapter OverlapCollapse — H5's infinite-volume overlap bound

The coherent overlap kernel is `exp(−‖q−k‖²/2)`.  For a spatially constant field shift `v`
across `N` modes the squared distance is `N·v²`, so the overlap of the unshifted reference with
the shifted one is `exp(−N·v²/2)`, which tends to zero as `N → ∞` whenever `v ≠ 0`.  This is the
Kakutani-orthogonality bound H5 asks for, at the Gaussian/coherent-state level; the lift to the
physical Higgs/φ⁴ ground states and the symmetric-average/tachyonic failure modes are separate
work.
-/

set_option maxHeartbeats 400000

noncomputable section

namespace BookProof.OverlapCollapse

open Filter Topology
open BookProof.ChapterCoherentOverlap
open BookProof.ChapterCoherentGeometry

/-- The overlap between the zero configuration and the constant shift `v` on `N` modes. -/
theorem coherentOverlap_zero_const (N : ℕ) (v : ℝ) :
    coherentOverlap (0 : EuclideanSpace ℝ (Fin N))
      (WithLp.toLp 2 (fun _ : Fin N => v) : EuclideanSpace ℝ (Fin N)) =
      Real.exp (-(N : ℝ) * v ^ 2 / 2) := by
  rw [coherentOverlap_eq_gaussian]
  congr 1
  have hnorm :
      ‖(0 : EuclideanSpace ℝ (Fin N)) -
        (WithLp.toLp 2 (fun _ : Fin N => v) : EuclideanSpace ℝ (Fin N))‖ ^ 2 =
        (N : ℝ) * v ^ 2 := by
    simp [EuclideanSpace.norm_eq, mul_pow, Real.sq_sqrt, Real.norm_eq_abs, sq_abs,
      Real.sqrt_sq_eq_abs]
  rw [hnorm]
  ring

/-- The overlap collapses to zero in the infinite-volume limit for any nonzero shift. -/
theorem coherentOverlap_const_tendsto_zero {v : ℝ} (hv : v ≠ 0) :
    Tendsto (fun N : ℕ => coherentOverlap (0 : EuclideanSpace ℝ (Fin N))
      (WithLp.toLp 2 (fun _ : Fin N => v) : EuclideanSpace ℝ (Fin N))) atTop (𝓝 0) := by
  simp_rw [coherentOverlap_zero_const]
  have hvpos : 0 < v ^ 2 := sq_pos_of_ne_zero hv
  have hlin : Tendsto (fun N : ℕ => -(↑N * v ^ 2 / 2)) atTop atBot := by
    have hmul : Tendsto (fun N : ℕ => (N : ℝ) * (v ^ 2 / 2)) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity)
    have hmul' : Tendsto (fun N : ℕ => (N : ℝ) * v ^ 2 / 2) atTop atTop := by
      convert hmul using 1
      funext N
      ring
    simpa only [Function.comp_apply, neg_mul, one_div] using
      (tendsto_neg_atTop_atBot.comp hmul')
  have hlin'' : Tendsto (fun N : ℕ => -↑N * v ^ 2 / 2) atTop atBot := by
    convert hlin using 1
    funext N
    ring
  simpa only [Function.comp_apply] using (Real.tendsto_exp_atBot.comp hlin'')

/-- At every finite volume the overlap with a constant shift is strictly positive.  This is the
    nonzero-overlap condition that `cft_path.md` requires of the boundary state before a
    large-Euclidean-time projection can select the shifted vacuum: collapse is an infinite-volume
    phenomenon only. -/
theorem coherentOverlap_zero_const_pos (N : ℕ) (v : ℝ) :
    0 < coherentOverlap (0 : EuclideanSpace ℝ (Fin N))
      (WithLp.toLp 2 (fun _ : Fin N => v) : EuclideanSpace ℝ (Fin N)) := by
  rw [coherentOverlap_zero_const]
  exact Real.exp_pos _

/-- Without a shift there is no collapse: the overlap stays identically one at every finite
    volume.  A nonzero VEV is essential to the argument, not just a large number of modes. -/
theorem coherentOverlap_zero_const_eq_one (N : ℕ) :
    coherentOverlap (0 : EuclideanSpace ℝ (Fin N))
      (WithLp.toLp 2 (fun _ : Fin N => (0 : ℝ)) : EuclideanSpace ℝ (Fin N)) = 1 := by
  rw [coherentOverlap_zero_const]
  norm_num

/-- For a nonzero shift the finite-volume overlap strictly decreases with the number of modes.
    The collapse is monotone, so a positive lower bound at one volume bounds all smaller ones. -/
theorem coherentOverlap_const_strictAnti {v : ℝ} (hv : v ≠ 0) :
    StrictAnti (fun N : ℕ => coherentOverlap (0 : EuclideanSpace ℝ (Fin N))
      (WithLp.toLp 2 (fun _ : Fin N => v) : EuclideanSpace ℝ (Fin N))) := by
  intro m n hmn
  simp_rw [coherentOverlap_zero_const]
  apply Real.exp_lt_exp.mpr
  have hv2 : 0 < v ^ 2 := sq_pos_of_ne_zero hv
  have hmn' : (m : ℝ) < n := by exact_mod_cast hmn
  nlinarith

/-- Quantitative form of the collapse: for every positive tolerance the overlap is eventually
    below it.  Combined with `coherentOverlap_zero_const_pos`, this separates finite-volume
    nonzero overlap from infinite-volume orthogonality. -/
theorem coherentOverlap_const_eventually_lt {v : ℝ} (hv : v ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, coherentOverlap (0 : EuclideanSpace ℝ (Fin N))
      (WithLp.toLp 2 (fun _ : Fin N => v) : EuclideanSpace ℝ (Fin N)) < ε := by
  have ht := coherentOverlap_const_tendsto_zero hv
  exact (tendsto_order.1 ht).2 ε hε

/-- Explicit finite-volume threshold: once the number of modes exceeds
    `2·log(1/ε)/v²`, the overlap with the constant shift is below `ε`.  This is the quantitative
    counterpart of strict positivity at each finite `N`, and is the form a finite-volume lower
    bound on a mass witness would consume. -/
theorem coherentOverlap_const_lt_of_large {v ε : ℝ} (hv : v ≠ 0) (hε : 0 < ε) {N : ℕ}
    (hN : 2 * Real.log (1 / ε) / v ^ 2 < (N : ℝ)) :
    coherentOverlap (0 : EuclideanSpace ℝ (Fin N))
      (WithLp.toLp 2 (fun _ : Fin N => v) : EuclideanSpace ℝ (Fin N)) < ε := by
  rw [coherentOverlap_zero_const]
  rw [← Real.lt_log_iff_exp_lt hε]
  have hv2 : 0 < v ^ 2 := sq_pos_of_ne_zero hv
  have hlog : Real.log ε = -Real.log (1 / ε) := by
    rw [one_div, Real.log_inv]
    ring
  rw [hlog]
  have hmul : 2 * Real.log (1 / ε) < (N : ℝ) * v ^ 2 := by
    have := (div_lt_iff₀ hv2).1 hN
    nlinarith
  nlinarith

/-- Norm form of the overlap threshold: for any shift `w` whose squared norm exceeds
    `2·log(1/ε)`, the overlap with the reference state is below `ε`.  This is the general version
    of the constant-shift threshold, using only the Gaussian form of `coherentOverlap`. -/
theorem coherentOverlap_lt_of_norm_large {n : ℕ} {w : EuclideanSpace ℝ (Fin n)} {ε : ℝ}
    (hε : 0 < ε) (hw : 2 * Real.log (1 / ε) < ‖w‖ ^ 2) :
    coherentOverlap (0 : EuclideanSpace ℝ (Fin n)) w < ε := by
  rw [coherentOverlap_eq_gaussian]
  rw [← Real.lt_log_iff_exp_lt hε]
  simp only [zero_sub, norm_neg]
  have hlog : Real.log ε = -Real.log (1 / ε) := by
    rw [one_div, Real.log_inv]
    ring
  rw [hlog]
  nlinarith

/-- General collapse criterion: any sequence of shifts whose squared norm diverges has coherent
    overlap with the reference tending to zero.  This removes the restriction to a spatially
    constant shift; only the growth of `‖w_N‖²` is used. -/
theorem coherentOverlap_tendsto_zero_of_norm_sq_tendsto_atTop
    (w : (N : ℕ) → EuclideanSpace ℝ (Fin N))
    (hw : Tendsto (fun N : ℕ => ‖w N‖ ^ 2) atTop atTop) :
    Tendsto (fun N : ℕ => coherentOverlap (0 : EuclideanSpace ℝ (Fin N)) (w N))
      atTop (𝓝 0) := by
  simp_rw [coherentOverlap_eq_gaussian]
  have hscale : Tendsto (fun N : ℕ => (‖w N‖ ^ 2) / 2) atTop atTop :=
    hw.atTop_div_const (by norm_num : (0 : ℝ) < 2)
  have hneg : Tendsto (fun N : ℕ => -(‖w N‖ ^ 2) / 2) atTop atBot := by
    simpa only [neg_div] using (tendsto_neg_atTop_atBot.comp hscale)
  have hexp := Real.tendsto_exp_atBot.comp hneg
  simpa only [norm_zero, zero_sub, norm_neg] using hexp

/-- The overlap of two spatially constant shifts `q, k` over `N` modes is
    `exp(−N(q−k)²/2)`; only their separation matters. -/
theorem coherentOverlap_const_const (N : ℕ) (q k : ℝ) :
    coherentOverlap
      (WithLp.toLp 2 (fun _ : Fin N => q) : EuclideanSpace ℝ (Fin N))
      (WithLp.toLp 2 (fun _ : Fin N => k) : EuclideanSpace ℝ (Fin N)) =
      Real.exp (-(N : ℝ) * (q - k) ^ 2 / 2) := by
  rw [coherentOverlap_eq_gaussian]
  congr 1
  have hnorm :
      ‖(WithLp.toLp 2 (fun _ : Fin N => q) : EuclideanSpace ℝ (Fin N)) -
          (WithLp.toLp 2 (fun _ : Fin N => k) : EuclideanSpace ℝ (Fin N))‖ ^ 2 =
        (N : ℝ) * (q - k) ^ 2 := by
    simp [EuclideanSpace.norm_eq, mul_pow, Real.sq_sqrt, Real.norm_eq_abs, sq_abs,
      Real.sqrt_sq_eq_abs]
  rw [hnorm]
  ring

/-- Distinct constant shifts become orthogonal as the mode count grows. -/
theorem coherentOverlap_const_const_tendsto_zero {q k : ℝ} (hqk : q ≠ k) :
    Tendsto (fun N : ℕ =>
      coherentOverlap
        (WithLp.toLp 2 (fun _ : Fin N => q) : EuclideanSpace ℝ (Fin N))
        (WithLp.toLp 2 (fun _ : Fin N => k) : EuclideanSpace ℝ (Fin N)))
      atTop (𝓝 0) := by
  simp_rw [coherentOverlap_const_const]
  have hd : (q - k) ^ 2 > 0 := sq_pos_of_ne_zero (sub_ne_zero.mpr hqk)
  have hscale : Tendsto (fun N : ℕ => (N : ℝ) * ((q - k) ^ 2 / 2)) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity)
  have hneg0 := tendsto_neg_atTop_atBot.comp hscale
  change Tendsto (fun N : ℕ => -((N : ℝ) * ((q - k) ^ 2 / 2))) atTop atBot at hneg0
  have heq : (fun N : ℕ => -((N : ℝ) * ((q - k) ^ 2 / 2))) =
      fun N : ℕ => -(N : ℝ) * (q - k) ^ 2 / 2 := by
    funext N
    ring
  rw [heq] at hneg0
  exact Real.tendsto_exp_atBot.comp hneg0

/-- For two distinct constant shifts the overlap strictly decreases with the number of modes,
    the two-shift analogue of `coherentOverlap_const_strictAnti`. -/
theorem coherentOverlap_const_const_strictAnti {q k : ℝ} (hqk : q ≠ k) :
    StrictAnti (fun N : ℕ =>
      coherentOverlap
        (WithLp.toLp 2 (fun _ : Fin N => q) : EuclideanSpace ℝ (Fin N))
        (WithLp.toLp 2 (fun _ : Fin N => k) : EuclideanSpace ℝ (Fin N))) := by
  intro m n hmn
  simp_rw [coherentOverlap_const_const]
  apply Real.exp_lt_exp.mpr
  have hd : 0 < (q - k) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hqk)
  have hmn' : (m : ℝ) < n := by exact_mod_cast hmn
  nlinarith

/-- The overlap of two constant shifts is strictly positive at every finite mode count. -/
theorem coherentOverlap_const_const_pos (N : ℕ) (q k : ℝ) :
    0 < coherentOverlap
      (WithLp.toLp 2 (fun _ : Fin N => q) : EuclideanSpace ℝ (Fin N))
      (WithLp.toLp 2 (fun _ : Fin N => k) : EuclideanSpace ℝ (Fin N)) := by
  rw [coherentOverlap_const_const]
  exact Real.exp_pos _

/-- At positive mode count the two-shift overlap equals one exactly when the shifts agree. -/
theorem coherentOverlap_const_const_eq_one_iff {N : ℕ} (hN : 0 < N) (q k : ℝ) :
    coherentOverlap
      (WithLp.toLp 2 (fun _ : Fin N => q) : EuclideanSpace ℝ (Fin N))
      (WithLp.toLp 2 (fun _ : Fin N => k) : EuclideanSpace ℝ (Fin N)) = 1 ↔ q = k := by
  rw [coherentOverlap_const_const, Real.exp_eq_one_iff]
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  constructor
  · intro h
    have hsq : (q - k) ^ 2 = 0 := by nlinarith
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  · intro h
    subst h
    ring

end BookProof.OverlapCollapse
