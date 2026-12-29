import Mathlib
import BookProof.OSReconstruction.ChapterPathMeasureContinuum
import BookProof.ReflectionPositivity.ChapterMehlerKernelSemigroup

/-!
# ChapterPathMeasureDyadic — midpoint conditional kernels for the continuum bridge

This module starts the dyadic refinement of the free continuum bridge.  Given two positive
time gaps `s` and `t` and endpoint values `u` and `v`, the conditional law of the intermediate
bridge value has density

    K(s, u, z) * K(t, z, v) / K(s + t, u, v).

The density is positive, continuous, integrable, and integrates to one by the heat-kernel
semigroup law `mehlerHeatKernel_comp`.  The three-slice split identity
`contBridgeDensity_midpoint_split` rewrites a three-time bridge density as the endpoint bridge
density times this conditional midpoint density.  Later dyadic grid measures can use the
resulting midpoint kernels.
-/

set_option maxHeartbeats 800000

noncomputable section

namespace BookProof.PathMeasureDyadic

open MeasureTheory Filter Topology ProbabilityTheory
open BookProof.MehlerTransitionDensity
open BookProof.MehlerKernelSemigroup
open BookProof.PathMeasureMarginal

/-- The conditional density of the middle point `z` of a bridge between `u` at time `0` and
    `v` at time `s + t`, with `s, t > 0`. -/
def mehlerBridgeMidpointDensity (s t u v z : ℝ) : ℝ :=
  mehlerHeatKernel s u z * mehlerHeatKernel t z v / mehlerHeatKernel (s + t) u v

/-- The midpoint bridge density is positive for positive time gaps. -/
lemma mehlerBridgeMidpointDensity_pos {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (u v z : ℝ) : 0 < mehlerBridgeMidpointDensity s t u v z := by
  unfold mehlerBridgeMidpointDensity
  exact div_pos
    (mul_pos (mehlerHeatKernel_pos hs u z) (mehlerHeatKernel_pos ht z v))
    (mehlerHeatKernel_pos (add_pos hs ht) u v)

/-- The midpoint bridge density is continuous in the middle value `z`. -/
lemma continuous_mehlerBridgeMidpointDensity {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (u v : ℝ) : Continuous (fun z : ℝ => mehlerBridgeMidpointDensity s t u v z) := by
  unfold mehlerBridgeMidpointDensity
  have h1 : Continuous (fun z : ℝ => mehlerHeatKernel s u z) := by
    have hmap : Continuous (fun z : ℝ => (u, z)) := by
      exact (continuous_const : Continuous (fun _ : ℝ => u)).prodMk continuous_id
    have hc := (continuous_mehlerHeatKernel_pair hs).comp hmap
    simpa [Function.comp_def] using hc
  have h2 : Continuous (fun z : ℝ => mehlerHeatKernel t z v) := by
    have hmap : Continuous (fun z : ℝ => (z, v)) := by
      exact continuous_id.prodMk (continuous_const : Continuous (fun _ : ℝ => v))
    have hc := (continuous_mehlerHeatKernel_pair ht).comp hmap
    simpa [Function.comp_def] using hc
  exact (h1.mul h2).div_const _

/-- Measurability of the `ENNReal`-valued midpoint bridge density. -/
lemma measurable_mehlerBridgeMidpointDensity {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (u v : ℝ) :
    Measurable (fun z : ℝ =>
      ENNReal.ofReal (mehlerBridgeMidpointDensity s t u v z)) :=
  (continuous_mehlerBridgeMidpointDensity hs ht u v).measurable.ennreal_ofReal

/-- The midpoint bridge density is integrable for positive time gaps. -/
lemma integrable_mehlerBridgeMidpointDensity {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (u v : ℝ) :
    Integrable (fun z : ℝ => mehlerBridgeMidpointDensity s t u v z) volume := by
  have hIntProduct : Integrable
      (fun z : ℝ => mehlerHeatKernel s u z * mehlerHeatKernel t z v) volume := by
    unfold mehlerHeatKernel
    exact integrable_mehlerKernel_mul (exp_neg_sq_lt_one hs) (exp_neg_sq_lt_one ht)
  have hIntScaled := hIntProduct.mul_const (mehlerHeatKernel (s + t) u v)⁻¹
  simpa [mehlerBridgeMidpointDensity, div_eq_mul_inv] using hIntScaled

/-- The midpoint bridge density integrates to one by the heat-kernel semigroup law. -/
lemma integral_mehlerBridgeMidpointDensity {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (u v : ℝ) :
    (∫ z : ℝ, mehlerBridgeMidpointDensity s t u v z) = 1 := by
  have hden : mehlerHeatKernel (s + t) u v ≠ 0 :=
    ne_of_gt (mehlerHeatKernel_pos (add_pos hs ht) u v)
  have hIntProduct : Integrable
      (fun z : ℝ => mehlerHeatKernel s u z * mehlerHeatKernel t z v) volume := by
    unfold mehlerHeatKernel
    exact integrable_mehlerKernel_mul (exp_neg_sq_lt_one hs) (exp_neg_sq_lt_one ht)
  have heq : (fun z : ℝ => mehlerBridgeMidpointDensity s t u v z) =
      fun z : ℝ => (mehlerHeatKernel s u z * mehlerHeatKernel t z v) *
        (mehlerHeatKernel (s + t) u v)⁻¹ := by
    funext z
    unfold mehlerBridgeMidpointDensity
    rw [div_eq_mul_inv]
  rw [heq, MeasureTheory.integral_mul_const, mehlerHeatKernel_comp hs ht u v]
  exact mul_inv_cancel₀ hden

/-- The normalized midpoint bridge law on `ℝ`. -/
noncomputable def mehlerBridgeMidpointMeasure (s t : ℝ) (hs : 0 < s) (ht : 0 < t)
    (u v : ℝ) : Measure ℝ :=
  volume.withDensity (fun z : ℝ =>
    ENNReal.ofReal (mehlerBridgeMidpointDensity s t u v z))

/-- The midpoint bridge law is a probability measure. -/
lemma mehlerBridgeMidpointMeasure_isProbability {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (u v : ℝ) :
    IsProbabilityMeasure (mehlerBridgeMidpointMeasure s t hs ht u v) := by
  constructor
  rw [mehlerBridgeMidpointMeasure, withDensity_apply _ MeasurableSet.univ,
    setLIntegral_univ]
  have hInt := integrable_mehlerBridgeMidpointDensity hs ht u v
  have hnn : 0 ≤ᵐ[volume]
      (fun z : ℝ => mehlerBridgeMidpointDensity s t u v z) :=
    Filter.Eventually.of_forall
      (fun z => le_of_lt (mehlerBridgeMidpointDensity_pos hs ht u v z))
  rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hInt hnn,
    integral_mehlerBridgeMidpointDensity hs ht u v]
  norm_num

/-- Time vector of the two endpoints `a` and `c`. -/
def pairTimes (a c : ℝ) : Fin 2 → ℝ :=
  Fin.snoc (fun _ : Fin 1 => a) c

/-- Time vector of the three points `a < b < c`. -/
def tripleTimes (a b c : ℝ) : Fin 3 → ℝ :=
  Fin.snoc (pairTimes a b) c

/-- Value vector of the two endpoints `y0` and `y2`. -/
def pairValues (y0 y2 : ℝ) : Fin 2 → ℝ :=
  Fin.snoc (fun _ : Fin 1 => y0) y2

/-- Value vector of the three points `y0`, `y1`, `y2`. -/
def tripleValues (y0 y1 y2 : ℝ) : Fin 3 → ℝ :=
  Fin.snoc (pairValues y0 y1) y2

lemma pairValues_zero (a c : ℝ) : pairValues a c 0 = a := by
  have h : (0 : Fin 2) = (0 : Fin 1).castSucc := rfl
  rw [pairValues, h, Fin.snoc_castSucc]

lemma pairValues_one (a c : ℝ) : pairValues a c 1 = c := by
  have h : (1 : Fin 2) = Fin.last 1 := rfl
  rw [pairValues, h, Fin.snoc_last]

lemma tripleValues_zero (a b c : ℝ) : tripleValues a b c 0 = a := by
  have h : (0 : Fin 3) = (0 : Fin 2).castSucc := rfl
  rw [tripleValues, h, Fin.snoc_castSucc, pairValues_zero]

lemma tripleValues_one (a b c : ℝ) : tripleValues a b c 1 = b := by
  have h : (1 : Fin 3) = (1 : Fin 2).castSucc := rfl
  rw [tripleValues, h, Fin.snoc_castSucc, pairValues_one]

lemma tripleValues_two (a b c : ℝ) : tripleValues a b c 2 = c := by
  have h : (2 : Fin 3) = Fin.last 2 := rfl
  rw [tripleValues, h, Fin.snoc_last]

lemma pairTimes_zero (a c : ℝ) : pairTimes a c 0 = a := by
  have h : (0 : Fin 2) = (0 : Fin 1).castSucc := rfl
  rw [pairTimes, h, Fin.snoc_castSucc]

lemma pairTimes_one (a c : ℝ) : pairTimes a c 1 = c := by
  have h : (1 : Fin 2) = Fin.last 1 := rfl
  rw [pairTimes, h, Fin.snoc_last]

lemma tripleTimes_zero (a b c : ℝ) : tripleTimes a b c 0 = a := by
  have h : (0 : Fin 3) = (0 : Fin 2).castSucc := rfl
  rw [tripleTimes, h, Fin.snoc_castSucc, pairTimes_zero]

lemma tripleTimes_one (a b c : ℝ) : tripleTimes a b c 1 = b := by
  have h : (1 : Fin 3) = (1 : Fin 2).castSucc := rfl
  rw [tripleTimes, h, Fin.snoc_castSucc, pairTimes_one]

lemma tripleTimes_two (a b c : ℝ) : tripleTimes a b c 2 = c := by
  have h : (2 : Fin 3) = Fin.last 2 := rfl
  rw [tripleTimes, h, Fin.snoc_last]

/-- **Three-slice midpoint split.**  A three-time continuum bridge density equals the
    two-endpoint bridge density times the conditional midpoint bridge density. -/
lemma contBridgeDensity_midpoint_split (x : ℝ) {a b c : ℝ}
    (ha : 0 < a) (hab : a < b) (hbc : b < c) (y0 y1 y2 : ℝ) :
    contBridgeDensity x (tripleTimes a b c) (tripleValues y0 y1 y2) =
      contBridgeDensity x (pairTimes a c) (pairValues y0 y2) *
        mehlerBridgeMidpointDensity (b - a) (c - b) y0 y2 y1 := by
  have hden : mehlerHeatKernel (c - a) y0 y2 ≠ 0 :=
    ne_of_gt (mehlerHeatKernel_pos (sub_pos.mpr (lt_trans hab hbc)) y0 y2)
  have hsingle : contBridgeDensity x (fun _ : Fin 1 => a) (fun _ : Fin 1 => y0) =
      mehlerHeatKernel a x y0 := by
    unfold contBridgeDensity
    simp
  have hpair : contBridgeDensity x (pairTimes a b) (pairValues y0 y1) =
      mehlerHeatKernel a x y0 * mehlerHeatKernel (b - a) y0 y1 := by
    have h := contBridgeDensity_split_last (x := x) (r := 0) (pairTimes a b)
      (fun _ : Fin 1 => y0) y1
    simp [pairTimes, pairValues, hsingle] at h
    exact h
  have hpair_end : contBridgeDensity x (pairTimes a c) (pairValues y0 y2) =
      mehlerHeatKernel a x y0 * mehlerHeatKernel (c - a) y0 y2 := by
    have h := contBridgeDensity_split_last (x := x) (r := 0) (pairTimes a c)
      (fun _ : Fin 1 => y0) y2
    simp [pairTimes, pairValues, hsingle] at h
    exact h
  have htriple : contBridgeDensity x (tripleTimes a b c) (tripleValues y0 y1 y2) =
      contBridgeDensity x (pairTimes a b) (pairValues y0 y1) *
        mehlerHeatKernel (c - b) y1 y2 := by
    have h := contBridgeDensity_split_last (x := x) (r := 1) (tripleTimes a b c)
      (pairValues y0 y1) y2
    simp [tripleTimes, tripleValues, pairTimes, pairValues, Fin.snoc_last,
      Fin.snoc_castSucc] at h
    exact h
  rw [htriple, hpair, hpair_end]
  unfold mehlerBridgeMidpointDensity
  have hca : c - a = (b - a) + (c - b) := by ring
  rw [hca]
  field_simp [hden]

/-- Joint continuity of the midpoint bridge density in both endpoint values and the middle
    value. -/
lemma continuous_mehlerBridgeMidpointDensity_uncurry {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    Continuous (fun q : (Fin 2 → ℝ) × ℝ =>
      mehlerBridgeMidpointDensity s t (q.1 0) (q.1 1) q.2) := by
  unfold mehlerBridgeMidpointDensity
  have h0 : Continuous (fun q : (Fin 2 → ℝ) × ℝ => q.1 0) :=
    (continuous_apply (0 : Fin 2)).comp continuous_fst
  have h1 : Continuous (fun q : (Fin 2 → ℝ) × ℝ => q.1 1) :=
    (continuous_apply (1 : Fin 2)).comp continuous_fst
  have hz : Continuous (fun q : (Fin 2 → ℝ) × ℝ => q.2) := continuous_snd
  have hnum1 : Continuous (fun q : (Fin 2 → ℝ) × ℝ => mehlerHeatKernel s (q.1 0) q.2) :=
    (continuous_mehlerHeatKernel_pair hs).comp (h0.prodMk hz)
  have hnum2 : Continuous (fun q : (Fin 2 → ℝ) × ℝ => mehlerHeatKernel t q.2 (q.1 1)) :=
    (continuous_mehlerHeatKernel_pair ht).comp (hz.prodMk h1)
  have hden : Continuous (fun q : (Fin 2 → ℝ) × ℝ => mehlerHeatKernel (s + t) (q.1 0) (q.1 1)) :=
    (continuous_mehlerHeatKernel_pair (add_pos hs ht)).comp (h0.prodMk h1)
  refine (hnum1.mul hnum2).div hden ?_
  intro q
  exact ne_of_gt (mehlerHeatKernel_pos (add_pos hs ht) (q.1 0) (q.1 1))

/-- The midpoint bridge kernel on endpoint pairs.  Its input is the pair `(u, v)` and its
    output law is the conditional midpoint measure with gaps `s` and `t`. -/
noncomputable def mehlerBridgeMidpointKernel (s t : ℝ) (hs : 0 < s) (ht : 0 < t) :
    Kernel (Fin 2 → ℝ) ℝ :=
  Kernel.withDensity (Kernel.const (Fin 2 → ℝ) (volume : Measure ℝ))
    (fun p z => ENNReal.ofReal
      (mehlerBridgeMidpointDensity s t (p 0) (p 1) z))

/-- The midpoint bridge kernel is a Markov kernel. -/
instance mehlerBridgeMidpointKernel_isMarkov (s t : ℝ) (hs : 0 < s) (ht : 0 < t) :
    IsMarkovKernel (mehlerBridgeMidpointKernel s t hs ht) := by
  constructor
  intro p
  refine ⟨?_⟩
  have hmeas : Measurable (Function.uncurry
      (fun (p : Fin 2 → ℝ) (z : ℝ) =>
        ENNReal.ofReal (mehlerBridgeMidpointDensity s t (p 0) (p 1) z))) :=
    (continuous_mehlerBridgeMidpointDensity_uncurry hs ht).measurable.ennreal_ofReal
  rw [mehlerBridgeMidpointKernel, Kernel.withDensity_apply _ hmeas,
    withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  simp only [Kernel.const_apply]
  have hInt := integrable_mehlerBridgeMidpointDensity (s := s) (t := t) hs ht (p 0) (p 1)
  have hnn : 0 ≤ᵐ[volume]
      (fun z : ℝ => mehlerBridgeMidpointDensity s t (p 0) (p 1) z) :=
    Filter.Eventually.of_forall
      (fun z => le_of_lt (mehlerBridgeMidpointDensity_pos hs ht (p 0) (p 1) z))
  rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hInt hnn,
    integral_mehlerBridgeMidpointDensity hs ht (p 0) (p 1)]
  norm_num

/-- The coordinate equivalence `Fin 3 ≃ Option (Fin 2)` that sends `1` to `none`, `0` to
    `some 0`, and `2` to `some 1`. -/
def fin3OptionEquiv : Fin 3 ≃ Option (Fin 2) :=
  finSuccEquiv' (1 : Fin 3)

/-- Rearranging the three coordinates as `(coordinate 0, coordinate 2)` and the middle
    coordinate `1`. -/
def triplePairEquiv : (Fin 3 → ℝ) ≃ᵐ (Fin 2 → ℝ) × ℝ :=
  (MeasurableEquiv.piCongrLeft (fun _ : Option (Fin 2) => (ℝ : Type)) fin3OptionEquiv).trans
    (MeasurableEquiv.piOptionEquivProd (fun _ : Option (Fin 2) => (ℝ : Type)))

/-- The rearranging equivalence sends `(y0, y1, y2)` to `((y0, y2), y1)`. -/
lemma triplePairEquiv_apply (z : Fin 3 → ℝ) :
    triplePairEquiv z = (pairValues (z 0) (z 2), z 1) := by
  have h : triplePairEquiv z =
      (fun i : Fin 2 => (MeasurableEquiv.piCongrLeft
          (fun _ : Option (Fin 2) => (ℝ : Type)) fin3OptionEquiv z) (some i),
        (MeasurableEquiv.piCongrLeft
          (fun _ : Option (Fin 2) => (ℝ : Type)) fin3OptionEquiv z) none) := rfl
  rw [h]
  apply Prod.ext
  · funext j
    fin_cases j
    · change (MeasurableEquiv.piCongrLeft (fun _ : Option (Fin 2) => (ℝ : Type))
          fin3OptionEquiv z) (some (0 : Fin 2)) =
        pairValues (z 0) (z 2) (0 : Fin 2)
      rw [show (some (0 : Fin 2)) = fin3OptionEquiv 0 from rfl,
        MeasurableEquiv.piCongrLeft_apply_apply, pairValues_zero]
    · change (MeasurableEquiv.piCongrLeft (fun _ : Option (Fin 2) => (ℝ : Type))
          fin3OptionEquiv z) (some (1 : Fin 2)) =
        pairValues (z 0) (z 2) (1 : Fin 2)
      rw [show (some (1 : Fin 2)) = fin3OptionEquiv 2 from rfl,
        MeasurableEquiv.piCongrLeft_apply_apply, pairValues_one]
  · change (MeasurableEquiv.piCongrLeft (fun _ : Option (Fin 2) => (ℝ : Type))
        fin3OptionEquiv z) none = z 1
    rw [show (none : Option (Fin 2)) = fin3OptionEquiv 1 from rfl,
      MeasurableEquiv.piCongrLeft_apply_apply]

/-- The inverse rearranging equivalence sends `((y0, y2), y1)` to `(y0, y1, y2)`. -/
lemma triplePairEquiv_symm_apply (q : (Fin 2 → ℝ) × ℝ) :
    triplePairEquiv.symm q = tripleValues (q.1 0) q.2 (q.1 1) := by
  apply triplePairEquiv.injective
  rw [MeasurableEquiv.apply_symm_apply, triplePairEquiv_apply]
  apply Prod.ext
  · funext j
    fin_cases j
    · change q.1 0 = pairValues (tripleValues (q.1 0) q.2 (q.1 1) 0)
          (tripleValues (q.1 0) q.2 (q.1 1) 2) 0
      rw [tripleValues_zero, tripleValues_two, pairValues_zero]
    · change q.1 1 = pairValues (tripleValues (q.1 0) q.2 (q.1 1) 0)
          (tripleValues (q.1 0) q.2 (q.1 1) 2) 1
      rw [tripleValues_zero, tripleValues_two, pairValues_one]
  · change q.2 = tripleValues (q.1 0) q.2 (q.1 1) 1
    rw [tripleValues_one]

/-- The rearranging equivalence carries three independent Lebesgue coordinates to the
    product of two independent Lebesgue coordinates and one Lebesgue coordinate. -/
lemma map_triplePairEquiv_pi_volume :
    Measure.map triplePairEquiv
        (Measure.pi (fun _ : Fin 3 => (volume : Measure ℝ))) =
      (Measure.pi (fun _ : Fin 2 => (volume : Measure ℝ))).prod (volume : Measure ℝ) := by
  let e1 : (Fin 3 → ℝ) ≃ᵐ (Option (Fin 2) → ℝ) :=
    MeasurableEquiv.piCongrLeft (fun _ : Option (Fin 2) => (ℝ : Type)) fin3OptionEquiv
  let e2 : (Option (Fin 2) → ℝ) ≃ᵐ (Fin 2 → ℝ) × ℝ :=
    MeasurableEquiv.piOptionEquivProd (fun _ : Option (Fin 2) => (ℝ : Type))
  have h1 : Measure.map e1 (Measure.pi (fun _ : Fin 3 => (volume : Measure ℝ))) =
      Measure.pi (fun _ : Option (Fin 2) => (volume : Measure ℝ)) := by
    simpa [e1, fin3OptionEquiv] using
      (Measure.pi_map_piCongrLeft (e := fin3OptionEquiv)
        (μ := fun _ : Option (Fin 2) => (volume : Measure ℝ)))
  have h2 : Measure.map e2 (Measure.pi (fun _ : Option (Fin 2) => (volume : Measure ℝ))) =
      (Measure.pi (fun _ : Fin 2 => (volume : Measure ℝ))).prod (volume : Measure ℝ) := by
    have hsymm : Measure.map e2.symm
        ((Measure.pi (fun _ : Fin 2 => (volume : Measure ℝ))).prod (volume : Measure ℝ)) =
        Measure.pi (fun _ : Option (Fin 2) => (volume : Measure ℝ)) := by
      simpa [e2] using
        (Measure.pi_map_piOptionEquivProd (ι := Fin 2)
          (β := fun _ : Option (Fin 2) => (ℝ : Type))
          (μ := fun _ : Option (Fin 2) => (volume : Measure ℝ)))
    calc
      Measure.map e2 (Measure.pi (fun _ : Option (Fin 2) => (volume : Measure ℝ)))
          = Measure.map e2 (Measure.map e2.symm
              ((Measure.pi (fun _ : Fin 2 => (volume : Measure ℝ))).prod
                (volume : Measure ℝ))) := by rw [hsymm]
      _ = Measure.map (e2 ∘ e2.symm)
            ((Measure.pi (fun _ : Fin 2 => (volume : Measure ℝ))).prod
              (volume : Measure ℝ)) := by
            rw [Measure.map_map e2.measurable e2.symm.measurable]
      _ = (Measure.pi (fun _ : Fin 2 => (volume : Measure ℝ))).prod
            (volume : Measure ℝ) := by simp [Measure.map_id]
  have h12 : Measure.map triplePairEquiv
      (Measure.pi (fun _ : Fin 3 => (volume : Measure ℝ))) =
      Measure.map e2 (Measure.map e1
        (Measure.pi (fun _ : Fin 3 => (volume : Measure ℝ)))) := by
    change Measure.map (⇑e2 ∘ ⇑e1)
      (Measure.pi (fun _ : Fin 3 => (volume : Measure ℝ))) = _
    rw [Measure.map_map e2.measurable e1.measurable]
  rw [h12, h1, h2]

/-- **Midpoint refinement identity.**  On three ordered times `a < b < c`, pushing the
    three-time continuum bridge through the pair-midpoint rearrangement gives the two-time
    bridge law at `a, c` times an independent conditional midpoint law at `b`. -/
theorem contBridgeLaw_refine_midpoint (x : ℝ) {a b c : ℝ}
    (ha : 0 < a) (hab : a < b) (hbc : b < c) :
    Measure.map triplePairEquiv (contBridgeLaw x (tripleTimes a b c)) =
      ((contBridgeLaw x (pairTimes a c)).prod (volume : Measure ℝ)).withDensity
        (fun q : (Fin 2 → ℝ) × ℝ =>
          ENNReal.ofReal (mehlerBridgeMidpointDensity (b - a) (c - b)
            (q.1 0) (q.1 1) q.2)) := by
  have hmono3 : StrictMono (tripleTimes a b c) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      simp [tripleTimes_zero, tripleTimes_one, tripleTimes_two] at hij ⊢ <;> linarith
  have hmono2 : StrictMono (pairTimes a c) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      simp [pairTimes_zero, pairTimes_one] at hij ⊢ <;> linarith
  have hdmeas : Measurable (contBridgeDensity x (tripleTimes a b c)) :=
    measurable_contBridgeDensity x ha hmono3
  have hbase := map_triplePairEquiv_pi_volume
  have hmap := map_withDensity_measurableEquiv triplePairEquiv
    (Measure.pi (fun _ : Fin 3 => (volume : Measure ℝ)))
    (f := fun y => ENNReal.ofReal (contBridgeDensity x (tripleTimes a b c) y))
    hdmeas.ennreal_ofReal
  rw [show contBridgeLaw x (tripleTimes a b c) =
      (Measure.pi (fun _ : Fin 3 => (volume : Measure ℝ))).withDensity
        (fun y => ENNReal.ofReal (contBridgeDensity x (tripleTimes a b c) y)) from rfl]
  rw [hmap, hbase]
  have hdens : (fun q : (Fin 2 → ℝ) × ℝ =>
      ENNReal.ofReal (contBridgeDensity x (tripleTimes a b c)
        (triplePairEquiv.symm q))) =
      (fun q : (Fin 2 → ℝ) × ℝ =>
        ENNReal.ofReal (contBridgeDensity x (pairTimes a c) q.1) *
          ENNReal.ofReal (mehlerBridgeMidpointDensity (b - a) (c - b)
            (q.1 0) (q.1 1) q.2)) := by
    funext q
    rw [triplePairEquiv_symm_apply]
    have hpair : pairValues (q.1 0) (q.1 1) = q.1 := by
      funext j
      fin_cases j
      · change pairValues (q.1 0) (q.1 1) 0 = q.1 0
        rw [pairValues_zero]
      · change pairValues (q.1 0) (q.1 1) 1 = q.1 1
        rw [pairValues_one]
    have hsplit := contBridgeDensity_midpoint_split x ha hab hbc
      (q.1 0) q.2 (q.1 1)
    rw [hsplit, hpair]
    have hnonneg : 0 ≤ contBridgeDensity x (pairTimes a c) q.1 :=
      contBridgeDensity_nonneg x ha hmono2 q.1
    rw [ENNReal.ofReal_mul hnonneg]
  rw [hdens]
  let f : (Fin 2 → ℝ) → ENNReal := fun y =>
    ENNReal.ofReal (contBridgeDensity x (pairTimes a c) y)
  have hf_meas : Measurable f :=
    (measurable_contBridgeDensity x ha hmono2).ennreal_ofReal
  have hpairLaw : contBridgeLaw x (pairTimes a c) =
      (Measure.pi (fun _ : Fin 2 => (volume : Measure ℝ))).withDensity f := rfl
  rw [hpairLaw, prod_withDensity_left (μ := Measure.pi (fun _ : Fin 2 => (volume : Measure ℝ)))
    (ν := (volume : Measure ℝ)) (f := f) hf_meas]
  have hmid_meas : Measurable (fun q : (Fin 2 → ℝ) × ℝ =>
      ENNReal.ofReal (mehlerBridgeMidpointDensity (b - a) (c - b)
        (q.1 0) (q.1 1) q.2)) :=
    (continuous_mehlerBridgeMidpointDensity_uncurry (sub_pos.mpr hab)
      (sub_pos.mpr hbc)).measurable.ennreal_ofReal
  let μbase : Measure ((Fin 2 → ℝ) × ℝ) :=
    (Measure.pi (fun _ : Fin 2 => (volume : Measure ℝ))).prod (volume : Measure ℝ)
  rw [← withDensity_mul μbase
    (f := fun z : (Fin 2 → ℝ) × ℝ => f z.1)
    (g := fun q : (Fin 2 → ℝ) × ℝ =>
      ENNReal.ofReal (mehlerBridgeMidpointDensity (b - a) (c - b)
        (q.1 0) (q.1 1) q.2))
    (hf_meas.comp measurable_fst) hmid_meas]
  congr 1

/-- **Midpoint refinement in kernel form.**  The three-time continuum bridge law is the
    two-endpoint bridge law composed with the conditional midpoint kernel, pushed back to
    the ordered triple coordinates. -/
theorem contBridgeLaw_refine_midpoint_kernel (x : ℝ) {a b c : ℝ}
    (ha : 0 < a) (hab : a < b) (hbc : b < c) :
    Measure.map (fun q : (Fin 2 → ℝ) × ℝ =>
        tripleValues (q.1 0) q.2 (q.1 1))
      ((contBridgeLaw x (pairTimes a c)) ⊗ₘ
        mehlerBridgeMidpointKernel (b - a) (c - b)
          (sub_pos.mpr hab) (sub_pos.mpr hbc)) =
      contBridgeLaw x (tripleTimes a b c) := by
  have hf_meas : Measurable (Function.uncurry
      (fun (p : Fin 2 → ℝ) (z : ℝ) =>
        ENNReal.ofReal (mehlerBridgeMidpointDensity (b - a) (c - b)
          (p 0) (p 1) z))) :=
    (continuous_mehlerBridgeMidpointDensity_uncurry (sub_pos.mpr hab)
      (sub_pos.mpr hbc)).measurable.ennreal_ofReal
  have hmono2 : StrictMono (pairTimes a c) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      simp [pairTimes_zero, pairTimes_one] at hij ⊢ <;> linarith
  haveI : IsProbabilityMeasure (contBridgeLaw x (pairTimes a c)) :=
    BookProof.PathMeasureContinuum.contBridgeLaw_isProbability x
      (by simpa [pairTimes_zero] using ha) hmono2
  let g : (Fin 2 → ℝ) × ℝ → ENNReal := fun q =>
    ENNReal.ofReal (mehlerBridgeMidpointDensity (b - a) (c - b)
      (q.1 0) (q.1 1) q.2)
  have hκ : (contBridgeLaw x (pairTimes a c)) ⊗ₘ
        mehlerBridgeMidpointKernel (b - a) (c - b)
          (sub_pos.mpr hab) (sub_pos.mpr hbc) =
      ((contBridgeLaw x (pairTimes a c)).prod (volume : Measure ℝ)).withDensity g := by
    haveI hsf : IsSFiniteKernel
        (Kernel.withDensity (Kernel.const (Fin 2 → ℝ) (volume : Measure ℝ))
          (fun p z => ENNReal.ofReal
            (mehlerBridgeMidpointDensity (b - a) (c - b) (p 0) (p 1) z))) :=
      Kernel.IsSFiniteKernel.withDensity _ (fun p z => ENNReal.ofReal_ne_top)
    rw [mehlerBridgeMidpointKernel, Measure.compProd_withDensity hf_meas,
      Measure.compProd_const]
  have h := contBridgeLaw_refine_midpoint x ha hab hbc
  rw [hκ, ← h]
  have hfun : (fun q : (Fin 2 → ℝ) × ℝ =>
      tripleValues (q.1 0) q.2 (q.1 1)) = ⇑triplePairEquiv.symm := by
    funext q
    exact (triplePairEquiv_symm_apply q).symm
  rw [hfun, Measure.map_map triplePairEquiv.symm.measurable triplePairEquiv.measurable]
  simp

/-! ## Dyadic grid measures

The `N`-th dyadic grid between positive times `a < c` has `2 ^ N + 1` points
`a + (c - a) k / 2 ^ N`.  Its finite bridge law is `dyadicBridgeMeasure`.  Level `N + 1`
restricts to level `N` by keeping the even-indexed vertices. -/

/-- The `k`-th time of the `N`-level dyadic grid between `a` and `c`. -/
def dyadicTimes (a c : ℝ) (N : ℕ) : Fin (2 ^ N + 1) → ℝ :=
  fun k => a + (c - a) * (k.val : ℝ) / ((2 ^ N : ℕ) : ℝ)

lemma dyadicTimes_zero (a c : ℝ) (N : ℕ) :
    dyadicTimes a c N 0 = a := by
  simp [dyadicTimes]

lemma dyadicTimes_last (a c : ℝ) (N : ℕ) :
    dyadicTimes a c N (Fin.last (2 ^ N)) = c := by
  unfold dyadicTimes
  have hval : (Fin.last (2 ^ N)).val = 2 ^ N := rfl
  rw [hval]
  have hpow : ((2 ^ N : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp [hpow]
  ring

lemma dyadicTimes_strictMono {a c : ℝ} (hac : a < c) (N : ℕ) :
    StrictMono (dyadicTimes a c N) := by
  intro i j hij
  have hval : (i.val : ℝ) < (j.val : ℝ) := by exact_mod_cast hij
  have hpow : (0 : ℝ) < ((2 ^ N : ℕ) : ℝ) := by positivity
  have hgap : 0 < c - a := sub_pos.mpr hac
  unfold dyadicTimes
  have hmul : (c - a) * (i.val : ℝ) < (c - a) * (j.val : ℝ) :=
    mul_lt_mul_of_pos_left hval hgap
  have hdiv : (c - a) * (i.val : ℝ) / ((2 ^ N : ℕ) : ℝ) <
      (c - a) * (j.val : ℝ) / ((2 ^ N : ℕ) : ℝ) :=
    div_lt_div_of_pos_right hmul hpow
  linarith

/-- The even-index embedding of the level-`N` grid into the level-`N + 1` grid. -/
def dyadicEvenEmbedding (N : ℕ) :
    Fin (2 ^ N + 1) → Fin (2 ^ (N + 1) + 1) :=
  fun k => ⟨2 * k.val, by
    have hk : k.val ≤ 2 ^ N := Nat.le_of_lt_succ k.isLt
    rw [pow_succ, mul_comm]
    omega⟩

lemma dyadicEvenEmbedding_strictMono (N : ℕ) :
    StrictMono (dyadicEvenEmbedding N) := by
  intro i j hij
  change 2 * i.val < 2 * j.val
  omega

lemma dyadicTimes_even (a c : ℝ) (N : ℕ) (k : Fin (2 ^ N + 1)) :
    dyadicTimes a c (N + 1) (dyadicEvenEmbedding N k) =
      dyadicTimes a c N k := by
  unfold dyadicTimes dyadicEvenEmbedding
  simp only
  have hcast : ((2 * k.val : ℕ) : ℝ) = 2 * (k.val : ℝ) := by norm_num
  have hpow : ((2 ^ (N + 1) : ℕ) : ℝ) = 2 * ((2 ^ N : ℕ) : ℝ) := by
    rw [pow_succ]
    push_cast
    ring
  have hpow0 : ((2 ^ N : ℕ) : ℝ) ≠ 0 := by positivity
  rw [hcast, hpow]
  field_simp [hpow0]

/-- The odd-index midpoint of interval `k` in the level-`N + 1` grid. -/
def dyadicMidIndex (N : ℕ) (k : Fin (2 ^ N)) : Fin (2 ^ (N + 1) + 1) :=
  ⟨2 * k.val + 1, by
    have hk : k.val < 2 ^ N := k.isLt
    rw [pow_succ, mul_comm]
    omega⟩

/-- The odd vertex of a level-`N + 1` interval is the midpoint of its two level-`N`
    endpoints. -/
lemma dyadicTimes_midpoint (a c : ℝ) (N : ℕ) (k : Fin (2 ^ N)) :
    dyadicTimes a c (N + 1) (dyadicMidIndex N k) =
      (dyadicTimes a c N ⟨k.val, by have := k.isLt; omega⟩ +
        dyadicTimes a c N ⟨k.val + 1, by have := k.isLt; omega⟩) / 2 := by
  unfold dyadicTimes dyadicMidIndex
  simp only
  have hcast : ((2 * k.val + 1 : ℕ) : ℝ) = 2 * (k.val : ℝ) + 1 := by
    push_cast
    ring
  have hcast1 : ((k.val + 1 : ℕ) : ℝ) = (k.val : ℝ) + 1 := by
    push_cast
    ring
  have hpow : ((2 ^ (N + 1) : ℕ) : ℝ) = 2 * ((2 ^ N : ℕ) : ℝ) := by
    rw [pow_succ]
    push_cast
    ring
  have hpow0 : ((2 ^ N : ℕ) : ℝ) ≠ 0 := by positivity
  rw [hcast, hcast1, hpow]
  field_simp [hpow0]
  ring

/-- The finite-level dyadic bridge law on the level-`N` grid between `a` and `c`. -/
def dyadicBridgeMeasure (x a c : ℝ) (N : ℕ) :
    Measure (Fin (2 ^ N + 1) → ℝ) :=
  contBridgeLaw x (dyadicTimes a c N)

lemma dyadicBridgeMeasure_isProbability (x a c : ℝ) (ha : 0 < a) (hac : a < c)
    (N : ℕ) : IsProbabilityMeasure (dyadicBridgeMeasure x a c N) := by
  refine BookProof.PathMeasureContinuum.contBridgeLaw_isProbability x ?_ ?_
  · simpa [dyadicTimes_zero] using ha
  · exact dyadicTimes_strictMono hac N

/-- **Dyadic refinement consistency.**  Restricting the level-`N + 1` bridge law to the
    even-indexed vertices recovers the level-`N` bridge law. -/
theorem dyadicBridgeMeasure_refine (x a c : ℝ) (ha : 0 < a) (hac : a < c) (N : ℕ) :
    (dyadicBridgeMeasure x a c (N + 1)).map
      (fun y : Fin (2 ^ (N + 1) + 1) → ℝ =>
        fun k : Fin (2 ^ N + 1) => y (dyadicEvenEmbedding N k)) =
      dyadicBridgeMeasure x a c N := by
  have ht0 : 0 < dyadicTimes a c (N + 1) 0 := by
    simpa [dyadicTimes_zero] using ha
  have hmono : StrictMono (dyadicTimes a c (N + 1)) :=
    dyadicTimes_strictMono hac (N + 1)
  have h := contBridgeLaw_marginal_embed (x := x) (n := 2 ^ (N + 1)) (m := 2 ^ N)
    (dyadicTimes a c (N + 1)) ht0 hmono (dyadicEvenEmbedding N)
    (dyadicEvenEmbedding_strictMono N)
  simpa [dyadicBridgeMeasure, dyadicTimes_even] using h

/-! ## Dyadic subinterval consistency

The level-`N + d` grid contains the level-`N` grid at indices `2 ^ d * k`, and it contains
the dyadic grid of every subinterval whose endpoints are level-`N` vertices.  These two
identities give consistency of the dyadic bridge laws across levels and across nested
dyadic subintervals. -/

/-- The level-`N` grid embedded in the level-`N + d` grid at indices `2 ^ d * k`. -/
def dyadicGridEmbedding (N d : ℕ) (k : Fin (2 ^ N + 1)) : Fin (2 ^ (N + d) + 1) :=
  ⟨2 ^ d * k.val, by
    have hk : k.val ≤ 2 ^ N := Nat.le_of_lt_succ k.isLt
    have hle : 2 ^ d * k.val ≤ 2 ^ d * 2 ^ N := Nat.mul_le_mul_left _ hk
    have hpow : 2 ^ d * 2 ^ N = 2 ^ (N + d) := by rw [← pow_add, Nat.add_comm]
    omega⟩

lemma dyadicGridEmbedding_strictMono (N d : ℕ) :
    StrictMono (dyadicGridEmbedding N d) := by
  intro i j hij
  have hijv : i.val < j.val := hij
  change 2 ^ d * i.val < 2 ^ d * j.val
  exact Nat.mul_lt_mul_of_pos_left hijv (by positivity)

lemma dyadicTimes_shift (a c : ℝ) (N d : ℕ) (k : Fin (2 ^ N + 1)) :
    dyadicTimes a c (N + d) (dyadicGridEmbedding N d k) =
      dyadicTimes a c N k := by
  unfold dyadicTimes dyadicGridEmbedding
  simp only
  have hcast : ((2 ^ d * k.val : ℕ) : ℝ) =
      ((2 ^ d : ℕ) : ℝ) * (k.val : ℝ) := by
    push_cast
    ring
  have hpow : ((2 ^ (N + d) : ℕ) : ℝ) =
      ((2 ^ d : ℕ) : ℝ) * ((2 ^ N : ℕ) : ℝ) := by
    rw [pow_add]
    push_cast
    ring
  rw [hcast, hpow]
  have hd0 : ((2 ^ d : ℕ) : ℝ) ≠ 0 := by positivity
  have hN0 : ((2 ^ N : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp [hd0, hN0]

/-- Embed the level-`d` grid into the level-`M` grid when `d ≤ M`, keeping the same
    time values. -/
def dyadicGridEmbeddingLe (d M : ℕ) (hd : d ≤ M) (k : Fin (2 ^ d + 1)) :
    Fin (2 ^ M + 1) :=
  ⟨2 ^ (M - d) * k.val, by
    have hk : k.val ≤ 2 ^ d := Nat.le_of_lt_succ k.isLt
    have hle : 2 ^ (M - d) * k.val ≤ 2 ^ (M - d) * 2 ^ d :=
      Nat.mul_le_mul_left _ hk
    have hpow : 2 ^ (M - d) * 2 ^ d = 2 ^ M := by
      rw [← pow_add, Nat.sub_add_cancel hd]
    omega⟩

lemma dyadicGridEmbeddingLe_strictMono (d M : ℕ) (hd : d ≤ M) :
    StrictMono (dyadicGridEmbeddingLe d M hd) := by
  intro i j hij
  have hijv : i.val < j.val := hij
  change 2 ^ (M - d) * i.val < 2 ^ (M - d) * j.val
  exact Nat.mul_lt_mul_of_pos_left hijv (by positivity)

lemma dyadicTimes_shift_le (a c : ℝ) (d M : ℕ) (hd : d ≤ M)
    (k : Fin (2 ^ d + 1)) :
    dyadicTimes a c M (dyadicGridEmbeddingLe d M hd k) =
      dyadicTimes a c d k := by
  unfold dyadicTimes dyadicGridEmbeddingLe
  simp only
  have hcast : ((2 ^ (M - d) * k.val : ℕ) : ℝ) =
      ((2 ^ (M - d) : ℕ) : ℝ) * (k.val : ℝ) := by
    push_cast
    ring
  have hpow : ((2 ^ M : ℕ) : ℝ) =
      ((2 ^ (M - d) : ℕ) : ℝ) * ((2 ^ d : ℕ) : ℝ) := by
    rw [← Nat.cast_mul, ← pow_add, Nat.sub_add_cancel hd]
  rw [hcast, hpow]
  have hd0 : ((2 ^ d : ℕ) : ℝ) ≠ 0 := by positivity
  have hMd0 : ((2 ^ (M - d) : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp [hd0, hMd0]

/-- **Level refinement consistency.**  Restricting the level-`N + d` bridge law to the
    indices `2 ^ d * k` recovers the level-`N` bridge law. -/
theorem dyadicBridgeMeasure_refine_le (x a c : ℝ) (ha : 0 < a) (hac : a < c)
    (N d : ℕ) :
    (dyadicBridgeMeasure x a c (N + d)).map
      (fun y : Fin (2 ^ (N + d) + 1) → ℝ =>
        fun k : Fin (2 ^ N + 1) => y (dyadicGridEmbedding N d k)) =
      dyadicBridgeMeasure x a c N := by
  have ht0 : 0 < dyadicTimes a c (N + d) 0 := by
    simpa [dyadicTimes_zero] using ha
  have hmono : StrictMono (dyadicTimes a c (N + d)) :=
    dyadicTimes_strictMono hac (N + d)
  have h := contBridgeLaw_marginal_embed (x := x) (n := 2 ^ (N + d)) (m := 2 ^ N)
    (dyadicTimes a c (N + d)) ht0 hmono (dyadicGridEmbedding N d)
    (dyadicGridEmbedding_strictMono N d)
  rw [dyadicBridgeMeasure, dyadicBridgeMeasure, h]
  congr 1
  funext k
  exact dyadicTimes_shift a c N d k

/-- The `k`-th point of the level-`d` dyadic grid of the level-`N` subinterval `[i, j]`,
    embedded in the level-`N + d` grid between `a` and `c`. -/
def dyadicSubEmbedding (N d : ℕ) (i j : Fin (2 ^ N + 1))
    (k : Fin (2 ^ d + 1)) : Fin (2 ^ (N + d) + 1) :=
  ⟨2 ^ d * i.val + (j.val - i.val) * k.val, by
    by_cases hle : i.val ≤ j.val
    · have hk : k.val ≤ 2 ^ d := Nat.le_of_lt_succ k.isLt
      have hj : j.val ≤ 2 ^ N := Nat.le_of_lt_succ j.isLt
      have h1 : (j.val - i.val) * k.val ≤ (j.val - i.val) * 2 ^ d :=
        Nat.mul_le_mul_left _ hk
      have h2 : 2 ^ d * i.val + (j.val - i.val) * 2 ^ d = 2 ^ d * j.val := by
        rw [mul_comm (j.val - i.val) (2 ^ d), ← Nat.mul_add,
          Nat.add_sub_cancel' hle]
      have hpow : 2 ^ d * 2 ^ N = 2 ^ (N + d) := by rw [← pow_add, Nat.add_comm]
      apply Nat.lt_succ_of_le
      calc 2 ^ d * i.val + (j.val - i.val) * k.val
          ≤ 2 ^ d * i.val + (j.val - i.val) * 2 ^ d :=
            Nat.add_le_add_left h1 _
        _ = 2 ^ d * j.val := h2
        _ ≤ 2 ^ d * 2 ^ N := Nat.mul_le_mul_left _ hj
        _ = 2 ^ (N + d) := hpow
    · have hsub : j.val - i.val = 0 := Nat.sub_eq_zero_of_le (by omega)
      have hi : i.val ≤ 2 ^ N := Nat.le_of_lt_succ i.isLt
      have hpow : 2 ^ d * 2 ^ N = 2 ^ (N + d) := by rw [← pow_add, Nat.add_comm]
      apply Nat.lt_succ_of_le
      calc 2 ^ d * i.val + (j.val - i.val) * k.val
          = 2 ^ d * i.val := by rw [hsub, zero_mul, add_zero]
        _ ≤ 2 ^ d * 2 ^ N := Nat.mul_le_mul_left _ hi
        _ = 2 ^ (N + d) := hpow⟩

lemma dyadicSubEmbedding_strictMono (N d : ℕ) (i j : Fin (2 ^ N + 1)) (hij : i < j) :
    StrictMono (dyadicSubEmbedding N d i j) := by
  intro k l hkl
  have hklv : k.val < l.val := hkl
  have hijv : i.val < j.val := hij
  have hsub : 0 < j.val - i.val := by omega
  have hmul : (j.val - i.val) * k.val < (j.val - i.val) * l.val :=
    Nat.mul_lt_mul_of_pos_left hklv hsub
  change 2 ^ d * i.val + (j.val - i.val) * k.val <
    2 ^ d * i.val + (j.val - i.val) * l.val
  omega

lemma dyadicTimes_sub (a c : ℝ) (N d : ℕ) (i j : Fin (2 ^ N + 1)) (hij : i ≤ j)
    (k : Fin (2 ^ d + 1)) :
    dyadicTimes a c (N + d) (dyadicSubEmbedding N d i j k) =
      dyadicTimes (dyadicTimes a c N i) (dyadicTimes a c N j) d k := by
  have hijv : i.val ≤ j.val := hij
  unfold dyadicTimes dyadicSubEmbedding
  simp only
  have hsubcast : ((j.val - i.val : ℕ) : ℝ) =
      (j.val : ℝ) - (i.val : ℝ) := by
    rw [Nat.cast_sub hijv]
  have hcast : ((2 ^ d * i.val + (j.val - i.val) * k.val : ℕ) : ℝ) =
      ((2 ^ d : ℕ) : ℝ) * (i.val : ℝ) +
        ((j.val : ℝ) - (i.val : ℝ)) * (k.val : ℝ) := by
    push_cast [hsubcast]
    ring
  have hpow : ((2 ^ (N + d) : ℕ) : ℝ) =
      ((2 ^ d : ℕ) : ℝ) * ((2 ^ N : ℕ) : ℝ) := by
    rw [pow_add]
    push_cast
    ring
  rw [hcast, hpow]
  have hd0 : ((2 ^ d : ℕ) : ℝ) ≠ 0 := by positivity
  have hN0 : ((2 ^ N : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp [hd0, hN0]
  ring

/-- **Dyadic subinterval consistency.**  Restricting the level-`N + d` bridge law on `[a, c]`
    to the level-`d` grid of the dyadic subinterval between level-`N` vertices `i < j`
    recovers the dyadic bridge law on that subinterval. -/
theorem dyadicBridgeMeasure_subinterval (x a c : ℝ) (ha : 0 < a) (hac : a < c)
    (N d : ℕ) (i j : Fin (2 ^ N + 1)) (hij : i < j) :
    (dyadicBridgeMeasure x a c (N + d)).map
      (fun y : Fin (2 ^ (N + d) + 1) → ℝ =>
        fun k : Fin (2 ^ d + 1) => y (dyadicSubEmbedding N d i j k)) =
      dyadicBridgeMeasure x (dyadicTimes a c N i) (dyadicTimes a c N j) d := by
  have ht0 : 0 < dyadicTimes a c (N + d) 0 := by
    simpa [dyadicTimes_zero] using ha
  have hmono : StrictMono (dyadicTimes a c (N + d)) :=
    dyadicTimes_strictMono hac (N + d)
  have hfmono := dyadicSubEmbedding_strictMono N d i j hij
  have h := contBridgeLaw_marginal_embed (x := x) (n := 2 ^ (N + d)) (m := 2 ^ d)
    (dyadicTimes a c (N + d)) ht0 hmono (dyadicSubEmbedding N d i j) hfmono
  rw [dyadicBridgeMeasure, dyadicBridgeMeasure, h]
  congr 1
  funext k
  exact dyadicTimes_sub a c N d i j hij.le k

/-! ## Dyadic cylinder laws on finite ordered tuples

The dyadic grids at all levels describe the same family of finite-dimensional bridge laws.
A finite ordered tuple of dyadic vertices can be represented at several levels; this section
proves that its bridge law does not depend on the chosen level.  It also records that the set
of dyadic times in `[a, c]` is countable. -/

/-- The set of times in the dyadic grids between `a` and `c` at all levels. -/
def dyadicTimeSet (a c : ℝ) : Set ℝ :=
  {s | ∃ (N : ℕ) (k : Fin (2 ^ N + 1)), s = dyadicTimes a c N k}

lemma dyadicTimeSet_mem {a c : ℝ} (N : ℕ) (k : Fin (2 ^ N + 1)) :
    dyadicTimes a c N k ∈ dyadicTimeSet a c := by
  exact ⟨N, k, rfl⟩

lemma dyadicTimeSet_countable (a c : ℝ) : (dyadicTimeSet a c).Countable := by
  have h : dyadicTimeSet a c = ⋃ N : ℕ, Set.range (dyadicTimes a c N) := by
    ext s
    simp only [dyadicTimeSet, Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_range]
    constructor
    · rintro ⟨N, k, hk⟩
      exact ⟨N, k, hk.symm⟩
    · rintro ⟨N, k, hk⟩
      exact ⟨N, k, hk.symm⟩
  rw [h]
  exact Set.countable_iUnion (fun N => Set.countable_range _)

lemma dyadicTimes_injective (a c : ℝ) (hac : a < c) (N : ℕ) :
    Function.Injective (dyadicTimes a c N) :=
  (dyadicTimes_strictMono hac N).injective

/-- Equality of two dyadic times at a common level forces equality of their indices. -/
lemma dyadicIndex_eq_of_times_eq (a c : ℝ) (hac : a < c) (N : ℕ)
    (k l : Fin (2 ^ N + 1))
    (h : dyadicTimes a c N k = dyadicTimes a c N l) : k = l :=
  dyadicTimes_injective a c hac N h

/-- Two dyadic times from different levels, embedded at a common upper level, have the
    same index. -/
lemma dyadicIndex_eq_at_commonLevel (a c : ℝ) (hac : a < c) {d1 d2 : ℕ}
    (k1 : Fin (2 ^ d1 + 1)) (k2 : Fin (2 ^ d2 + 1))
    (h : dyadicTimes a c d1 k1 = dyadicTimes a c d2 k2) :
    dyadicGridEmbeddingLe d1 (max d1 d2) (le_max_left d1 d2) k1 =
      dyadicGridEmbeddingLe d2 (max d1 d2) (le_max_right d1 d2) k2 := by
  apply dyadicIndex_eq_of_times_eq a c hac (max d1 d2)
  rw [dyadicTimes_shift_le a c d1 (max d1 d2) (le_max_left d1 d2) k1,
    dyadicTimes_shift_le a c d2 (max d1 d2) (le_max_right d1 d2) k2, h]

/-- The bridge law on a finite ordered tuple of level-`d` dyadic vertices. -/
def dyadicCylinderLaw (x a c : ℝ) (d m : ℕ)
    (f : Fin (m + 1) → Fin (2 ^ d + 1)) : Measure (Fin (m + 1) → ℝ) :=
  contBridgeLaw x (fun i => dyadicTimes a c d (f i))

/-- Refining every vertex of a dyadic finite tuple to a higher common level leaves its bridge
    law unchanged. -/
theorem dyadicCylinderLaw_eq_of_embed (x a c : ℝ)
    (d e m : ℕ) (f : Fin (m + 1) → Fin (2 ^ d + 1)) :
    dyadicCylinderLaw x a c (d + e) m
      (fun i => dyadicGridEmbedding d e (f i)) =
      dyadicCylinderLaw x a c d m f := by
  rw [dyadicCylinderLaw, dyadicCylinderLaw]
  congr 1
  funext i
  exact dyadicTimes_shift a c d e (f i)

/-- **Level independence of dyadic finite-tuple laws.**  Two representations of the same
    ordered dyadic times at possibly different levels have the same bridge law. -/
theorem dyadicCylinderLaw_eq (x a c : ℝ) (hac : a < c) {d1 d2 m : ℕ}
    (f1 : Fin (m + 1) → Fin (2 ^ d1 + 1))
    (f2 : Fin (m + 1) → Fin (2 ^ d2 + 1))
    (htimes : ∀ i, dyadicTimes a c d1 (f1 i) = dyadicTimes a c d2 (f2 i)) :
    dyadicCylinderLaw x a c d1 m f1 = dyadicCylinderLaw x a c d2 m f2 := by
  let M : ℕ := max d1 d2
  let g1 : Fin (m + 1) → Fin (2 ^ M + 1) :=
    fun i => dyadicGridEmbeddingLe d1 M (le_max_left d1 d2) (f1 i)
  let g2 : Fin (m + 1) → Fin (2 ^ M + 1) :=
    fun i => dyadicGridEmbeddingLe d2 M (le_max_right d1 d2) (f2 i)
  have hg : g1 = g2 := by
    funext i
    exact dyadicIndex_eq_at_commonLevel a c hac (f1 i) (f2 i) (htimes i)
  have hM1 : dyadicCylinderLaw x a c M m g1 =
      dyadicCylinderLaw x a c d1 m f1 := by
    rw [dyadicCylinderLaw, dyadicCylinderLaw]
    congr 1
    funext i
    exact dyadicTimes_shift_le a c d1 M (le_max_left d1 d2) (f1 i)
  have hM2 : dyadicCylinderLaw x a c M m g2 =
      dyadicCylinderLaw x a c d2 m f2 := by
    rw [dyadicCylinderLaw, dyadicCylinderLaw]
    congr 1
    funext i
    exact dyadicTimes_shift_le a c d2 M (le_max_right d1 d2) (f2 i)
  calc dyadicCylinderLaw x a c d1 m f1
      = dyadicCylinderLaw x a c M m g1 := hM1.symm
    _ = dyadicCylinderLaw x a c M m g2 := by rw [hg]
    _ = dyadicCylinderLaw x a c d2 m f2 := hM2

/-! ## Bridge laws on finite sets of dyadic times

For a finite set of dyadic times, sorting its elements gives one ordered tuple.  This section
defines the bridge law on that sorted tuple, proves it is a probability measure, and shows
that any strictly increasing dyadic tuple with the same range gives the same law. -/

lemma dyadicTimes_mem_Icc {a c : ℝ} (hac : a < c) (N : ℕ) (k : Fin (2 ^ N + 1)) :
    dyadicTimes a c N k ∈ Set.Icc a c := by
  have hgap : 0 < c - a := sub_pos.mpr hac
  have hpow : (0 : ℝ) < ((2 ^ N : ℕ) : ℝ) := by positivity
  have hk0 : (0 : ℝ) ≤ (k.val : ℝ) := by positivity
  have hk1 : (k.val : ℝ) ≤ ((2 ^ N : ℕ) : ℝ) := by
    exact_mod_cast Nat.le_of_lt_succ k.isLt
  have hratio0 : 0 ≤ (c - a) * (k.val : ℝ) / ((2 ^ N : ℕ) : ℝ) :=
    div_nonneg (mul_nonneg (le_of_lt hgap) hk0) (le_of_lt hpow)
  have hratio1 : (c - a) * (k.val : ℝ) / ((2 ^ N : ℕ) : ℝ) ≤ c - a := by
    rw [div_le_iff₀ hpow]
    exact mul_le_mul_of_nonneg_left hk1 (le_of_lt hgap)
  constructor
  · unfold dyadicTimes
    linarith
  · unfold dyadicTimes
    linarith

lemma dyadicTimeSet_subset_Icc {a c : ℝ} (hac : a < c) :
    dyadicTimeSet a c ⊆ Set.Icc a c := by
  intro s hs
  obtain ⟨N, k, rfl⟩ := hs
  exact dyadicTimes_mem_Icc hac N k

/-- The bridge law on the sorted times of a finite set of cardinality `m + 1`. -/
def dyadicFinsetLaw (x a c : ℝ) (S : Finset ℝ) (m : ℕ)
    (hcard : S.card = m + 1) : Measure (Fin (m + 1) → ℝ) :=
  contBridgeLaw x (fun i : Fin (m + 1) => S.orderEmbOfFin hcard i)

lemma dyadicFinsetLaw_isProbability (x a c : ℝ) (ha : 0 < a) (hac : a < c)
    (S : Finset ℝ) (m : ℕ) (hcard : S.card = m + 1)
    (hS : ∀ s ∈ S, s ∈ dyadicTimeSet a c) :
    IsProbabilityMeasure (dyadicFinsetLaw x a c S m hcard) := by
  have hfirstMem : S.orderEmbOfFin hcard 0 ∈ S :=
    Finset.orderEmbOfFin_mem S hcard 0
  have hIcc := dyadicTimeSet_subset_Icc hac (hS _ hfirstMem)
  have ht0 : 0 < S.orderEmbOfFin hcard 0 := lt_of_lt_of_le ha hIcc.1
  have hmono : StrictMono (fun i : Fin (m + 1) => S.orderEmbOfFin hcard i) :=
    (S.orderEmbOfFin hcard).strictMono
  exact BookProof.PathMeasureContinuum.contBridgeLaw_isProbability x ht0 hmono

/-- A finite dyadic tuple and the set of its time values have the same bridge law. -/
theorem dyadicFinsetLaw_eq_dyadicCylinderLaw (x a c : ℝ) (hac : a < c)
    (d m : ℕ) (f : Fin (m + 1) → Fin (2 ^ d + 1)) (hf : StrictMono f)
    (S : Finset ℝ) (hcard : S.card = m + 1)
    (hS : S = Finset.image (fun i : Fin (m + 1) => dyadicTimes a c d (f i)) Finset.univ) :
    dyadicFinsetLaw x a c S m hcard = dyadicCylinderLaw x a c d m f := by
  unfold dyadicFinsetLaw dyadicCylinderLaw
  congr 1
  funext i
  have hmono : StrictMono (fun j : Fin (m + 1) => dyadicTimes a c d (f j)) :=
    (dyadicTimes_strictMono hac d).comp hf
  have hunique := Finset.orderEmbOfFin_unique hcard (fun j => by
    rw [hS]
    exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩) hmono
  exact (congrFun hunique i).symm

/-! ## Finite-set marginal consistency

If `S` is a sub-multiset of `T` as finite sets of times, the sorted embedding from `S` to `T`
identifies the bridge law on `S` with the marginal of the bridge law on `T`. -/

/-- The order-preserving embedding of `Fin (m + 1)` into `Fin (n + 1)` induced by an
    inclusion of finite sets `S ⊆ T` with the given cardinalities. -/
noncomputable def dyadicSubsetEmbedding (S T : Finset ℝ) (hST : S ⊆ T)
    (m n : ℕ) (hS : S.card = m + 1) (hT : T.card = n + 1) :
    Fin (m + 1) → Fin (n + 1) :=
  fun i => (T.orderIsoOfFin hT).symm
    ⟨S.orderEmbOfFin hS i, hST (Finset.orderEmbOfFin_mem S hS i)⟩

lemma dyadicSubsetEmbedding_strictMono (S T : Finset ℝ) (hST : S ⊆ T)
    (m n : ℕ) (hS : S.card = m + 1) (hT : T.card = n + 1) :
    StrictMono (dyadicSubsetEmbedding S T hST m n hS hT) := by
  intro i j hij
  have hval : S.orderEmbOfFin hS i < S.orderEmbOfFin hS j :=
    (S.orderEmbOfFin hS).strictMono hij
  have hsub : (⟨S.orderEmbOfFin hS i, hST (Finset.orderEmbOfFin_mem S hS i)⟩ : T) <
      ⟨S.orderEmbOfFin hS j, hST (Finset.orderEmbOfFin_mem S hS j)⟩ := hval
  exact (T.orderIsoOfFin hT).symm.strictMono hsub

lemma orderEmbOfFin_dyadicSubsetEmbedding (S T : Finset ℝ) (hST : S ⊆ T)
    (m n : ℕ) (hS : S.card = m + 1) (hT : T.card = n + 1)
    (i : Fin (m + 1)) :
    T.orderEmbOfFin hT (dyadicSubsetEmbedding S T hST m n hS hT i) =
      S.orderEmbOfFin hS i := by
  have hap : (T.orderIsoOfFin hT) (dyadicSubsetEmbedding S T hST m n hS hT i) =
      ⟨S.orderEmbOfFin hS i, hST (Finset.orderEmbOfFin_mem S hS i)⟩ := by
    dsimp [dyadicSubsetEmbedding]
    exact OrderIso.apply_symm_apply _ _
  exact congrArg Subtype.val hap

/-- **Finite-set marginal consistency.**  Restricting the bridge law on a finite dyadic set
    `T` to the sorted `S`-coordinates recovers the bridge law on `S`. -/
theorem dyadicFinsetLaw_marginal (x a c : ℝ) (ha : 0 < a) (hac : a < c)
    (S T : Finset ℝ) (hST : S ⊆ T) (m n : ℕ)
    (hS : S.card = m + 1) (hT : T.card = n + 1)
    (hTdy : ∀ t ∈ T, t ∈ dyadicTimeSet a c) :
    (dyadicFinsetLaw x a c T n hT).map
      (fun y : Fin (n + 1) → ℝ =>
        fun i : Fin (m + 1) => y (dyadicSubsetEmbedding S T hST m n hS hT i)) =
      dyadicFinsetLaw x a c S m hS := by
  have hfirstMem : T.orderEmbOfFin hT 0 ∈ T :=
    Finset.orderEmbOfFin_mem T hT 0
  have hfirstIcc := dyadicTimeSet_subset_Icc hac (hTdy _ hfirstMem)
  have ht0 : 0 < T.orderEmbOfFin hT 0 := lt_of_lt_of_le ha hfirstIcc.1
  have hmono : StrictMono (fun i : Fin (n + 1) => T.orderEmbOfFin hT i) :=
    (T.orderEmbOfFin hT).strictMono
  have hfmono : StrictMono (dyadicSubsetEmbedding S T hST m n hS hT) :=
    dyadicSubsetEmbedding_strictMono S T hST m n hS hT
  have h := contBridgeLaw_marginal_embed (x := x) (n := n) (m := m)
    (fun i => T.orderEmbOfFin hT i) ht0 hmono
    (dyadicSubsetEmbedding S T hST m n hS hT) hfmono
  rw [dyadicFinsetLaw, dyadicFinsetLaw, h]
  congr 1
  funext i
  exact orderEmbOfFin_dyadicSubsetEmbedding S T hST m n hS hT i

/-! ## Measures on finite subsets of the dyadic time set

This section packages the sorted finite-set bridge laws as measures on finite subsets of the
index type of dyadic times.  The empty set gets the unique probability measure on the empty
product; a nonempty finite set gets the sorted bridge law, reindexed to its elements. -/

/-- The index type of dyadic times in `[a, c]`. -/
abbrev DyadicTimeIndex (a c : ℝ) : Type :=
  {s : ℝ // s ∈ dyadicTimeSet a c}

/-- The bridge measure on a finite subset of dyadic times. -/
noncomputable def dyadicProjMeasure (x a c : ℝ)
    (J : Finset (DyadicTimeIndex a c)) : Measure (J → ℝ) :=
  if h : J.Nonempty then
    let n := J.card - 1
    have hcard : J.card = n + 1 := by
      dsimp [n]
      exact (Nat.sub_add_cancel (Nat.succ_le_of_lt (Finset.card_pos.mpr h))).symm
    let e := J.orderIsoOfFin hcard
    let t : Fin (n + 1) → ℝ := fun i => (J.orderEmbOfFin hcard i).val
    (contBridgeLaw x t).map (fun y : Fin (n + 1) → ℝ => fun j : J => y (e.symm j))
  else by
    have hJempty : J = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
    haveI : IsEmpty J := by
      refine ⟨fun j => ?_⟩
      have hj : j.val ∈ (∅ : Finset (DyadicTimeIndex a c)) := by
        simpa [hJempty] using j.2
      simpa using hj
    exact Measure.dirac (fun j : J => isEmptyElim j)

lemma dyadicProjMeasure_isProbability (x a c : ℝ) (ha : 0 < a) (hac : a < c)
    (J : Finset (DyadicTimeIndex a c)) :
    IsProbabilityMeasure (dyadicProjMeasure x a c J) := by
  by_cases h : J.Nonempty
  · rw [dyadicProjMeasure, dif_pos h]
    let n := J.card - 1
    have hcard : J.card = n + 1 := by
      dsimp [n]
      exact (Nat.sub_add_cancel (Nat.succ_le_of_lt (Finset.card_pos.mpr h))).symm
    let e := J.orderIsoOfFin hcard
    let t : Fin (n + 1) → ℝ := fun i => (J.orderEmbOfFin hcard i).val
    have hIcc := dyadicTimeSet_subset_Icc hac (J.orderEmbOfFin hcard 0).2
    have ht0 : 0 < t 0 := lt_of_lt_of_le ha hIcc.1
    have hmono : StrictMono t := (J.orderEmbOfFin hcard).strictMono
    haveI : IsProbabilityMeasure (contBridgeLaw x t) :=
      BookProof.PathMeasureContinuum.contBridgeLaw_isProbability x ht0 hmono
    have hmeas : Measurable
        (fun y : Fin (n + 1) → ℝ => fun j : J => y (e.symm j)) :=
      measurable_pi_lambda _ (fun j => measurable_pi_apply (e.symm j))
    exact Measure.isProbabilityMeasure_map hmeas.aemeasurable
  · rw [dyadicProjMeasure, dif_neg h]
    infer_instance

/-! ## Projective consistency of the finite-subset dyadic measures

The finite-subset measures `dyadicProjMeasure` form a projective family: restricting the
measure on a finite dyadic set `I` to a subset `J ⊆ I` recovers the measure on `J`,
including the empty set. -/

lemma orderEmbOfFin_orderIsoOfFin_symm {α : Type*} [LinearOrder α]
    (S : Finset α) {k : ℕ} (hS : S.card = k) (x : S) :
    S.orderEmbOfFin hS ((S.orderIsoOfFin hS).symm x) = x.val := by
  change ((S.orderIsoOfFin hS) ((S.orderIsoOfFin hS).symm x)).val = x.val
  rw [(S.orderIsoOfFin hS).apply_symm_apply x]

lemma measure_eq_dirac_of_subsingleton {α : Type*} [MeasurableSpace α]
    [Subsingleton α] [Nonempty α] (μ : Measure α) [IsProbabilityMeasure μ] (a : α) :
    μ = Measure.dirac a := by
  ext s hs
  rw [Measure.dirac_apply' _ hs]
  by_cases h : a ∈ s
  · have hsu : s = Set.univ := by
      ext x
      constructor
      · intro _
        trivial
      · intro _
        rwa [Subsingleton.elim x a]
    rw [hsu]
    simp [measure_univ]
  · have hse : s = ∅ := by
      ext x
      constructor
      · intro hx
        exfalso
        have hxa : x = a := Subsingleton.elim x a
        exact h (hxa ▸ hx)
      · intro hx
        exact absurd hx (Set.notMem_empty x)
    rw [hse]
    simp

/-- **Projective family of finite-subset dyadic measures.**  For finite sets `J ⊆ I` of
    dyadic times, the restriction of `dyadicProjMeasure x a c I` to the `J`-coordinates is
    `dyadicProjMeasure x a c J`. -/
theorem dyadicProjMeasure_projective (x a c : ℝ) (ha : 0 < a) (hac : a < c) :
    MeasureTheory.IsProjectiveMeasureFamily (α := fun _ => ℝ) (dyadicProjMeasure x a c) := by
  intro I J hJI
  by_cases hI : I.Nonempty
  · by_cases hJ : J.Nonempty
    · let m := J.card - 1
      let n := I.card - 1
      have hJcard : J.card = m + 1 := by
        dsimp [m]
        exact (Nat.sub_add_cancel (Nat.succ_le_of_lt (Finset.card_pos.mpr hJ))).symm
      have hIcard : I.card = n + 1 := by
        dsimp [n]
        exact (Nat.sub_add_cancel (Nat.succ_le_of_lt (Finset.card_pos.mpr hI))).symm
      let eJ := J.orderIsoOfFin hJcard
      let eI := I.orderIsoOfFin hIcard
      let tJ : Fin (m + 1) → ℝ := fun i => (J.orderEmbOfFin hJcard i).val
      let tI : Fin (n + 1) → ℝ := fun i => (I.orderEmbOfFin hIcard i).val
      let f : Fin (m + 1) → Fin (n + 1) :=
        fun k => eI.symm ⟨J.orderEmbOfFin hJcard k,
          hJI (Finset.orderEmbOfFin_mem J hJcard k)⟩
      have htI0 : 0 < tI 0 := by
        have hIcc := dyadicTimeSet_subset_Icc hac
          ((I.orderEmbOfFin hIcard 0).2)
        exact lt_of_lt_of_le ha hIcc.1
      have htImono : StrictMono tI := by
        intro i j hij
        exact (I.orderEmbOfFin hIcard).strictMono hij
      have hfmono : StrictMono f := by
        intro i j hij
        have hstep : (⟨J.orderEmbOfFin hJcard i,
            hJI (Finset.orderEmbOfFin_mem J hJcard i)⟩ : I) <
            ⟨J.orderEmbOfFin hJcard j,
              hJI (Finset.orderEmbOfFin_mem J hJcard j)⟩ := by
          show (J.orderEmbOfFin hJcard i).val < (J.orderEmbOfFin hJcard j).val
          exact (J.orderEmbOfFin hJcard).strictMono hij
        exact eI.symm.strictMono hstep
      have htf : ∀ k, tI (f k) = tJ k := by
        intro k
        dsimp [tI, tJ, f, eI]
        have h := congrArg (fun v : DyadicTimeIndex a c => v.val)
          (orderEmbOfFin_orderIsoOfFin_symm I hIcard
            ⟨J.orderEmbOfFin hJcard k,
              hJI (Finset.orderEmbOfFin_mem J hJcard k)⟩)
        simpa [eI] using h
      have hmarg : (contBridgeLaw x tI).map
          (fun y : Fin (n + 1) → ℝ => fun k : Fin (m + 1) => y (f k)) =
          contBridgeLaw x tJ := by
        have h := contBridgeLaw_marginal_embed (x := x) (n := n) (m := m)
          tI htI0 htImono f hfmono
        rw [h]
        congr 1
        funext k
        exact htf k
      have hmeasI : Measurable
          (fun y : Fin (n + 1) → ℝ => fun j : I => y (eI.symm j)) := by
        exact measurable_pi_lambda
          (fun y : Fin (n + 1) → ℝ => fun j : I => y (eI.symm j))
          (fun j => measurable_pi_apply (eI.symm j))
      have hmeasJ : Measurable
          (fun y : Fin (m + 1) → ℝ => fun j : J => y (eJ.symm j)) := by
        exact measurable_pi_lambda
          (fun y : Fin (m + 1) → ℝ => fun j : J => y (eJ.symm j))
          (fun j => measurable_pi_apply (eJ.symm j))
      have hmeasR : Measurable ((Finset.restrict₂ (π := fun _ => ℝ) hJI) : (I → ℝ) → (J → ℝ)) := by
        exact measurable_pi_lambda
          ((Finset.restrict₂ (π := fun _ => ℝ) hJI) : (I → ℝ) → (J → ℝ))
          (fun j => measurable_pi_apply _)
      have hmeasF : Measurable
          (fun y : Fin (n + 1) → ℝ => fun k : Fin (m + 1) => y (f k)) := by
        exact measurable_pi_lambda
          (fun y : Fin (n + 1) → ℝ => fun k : Fin (m + 1) => y (f k))
          (fun k => measurable_pi_apply (f k))
      have hcomp :
          ((Finset.restrict₂ (π := fun _ => ℝ) hJI) ∘
              (fun y : Fin (n + 1) → ℝ => fun j : I => y (eI.symm j))) =
            ((fun z : Fin (m + 1) → ℝ => fun j : J => z (eJ.symm j)) ∘
              (fun y : Fin (n + 1) → ℝ => fun k : Fin (m + 1) => y (f k))) := by
        funext y j
        apply congrArg y
        simp only [Function.comp_apply, f]
        have hsub : (⟨J.orderEmbOfFin hJcard (eJ.symm j),
            hJI (Finset.orderEmbOfFin_mem J hJcard (eJ.symm j))⟩ : I) =
            ⟨j.val, hJI j.2⟩ := by
          apply Subtype.ext
          exact orderEmbOfFin_orderIsoOfFin_symm J hJcard j
        rw [hsub]
      rw [dyadicProjMeasure, dif_pos hJ, dyadicProjMeasure, dif_pos hI]
      change (contBridgeLaw x tJ).map
          (fun y : Fin (m + 1) → ℝ => fun j : J => y (eJ.symm j)) =
        ((contBridgeLaw x tI).map
          (fun y : Fin (n + 1) → ℝ => fun j : I => y (eI.symm j))).map
            ((Finset.restrict₂ (π := fun _ => ℝ) hJI))
      rw [Measure.map_map hmeasR hmeasI]
      rw [hcomp]
      rw [← Measure.map_map hmeasJ hmeasF]
      rw [hmarg]
    · -- `J` is empty, so its product is a singleton; every probability measure agrees.
      have hJempty : J = ∅ := Finset.not_nonempty_iff_eq_empty.mp hJ
      haveI : IsEmpty J := by
        refine ⟨fun j => ?_⟩
        have hj : j.val ∈ (∅ : Finset (DyadicTimeIndex a c)) := by
          simpa [hJempty] using j.2
        simpa using hj
      haveI : Subsingleton (J → ℝ) := by infer_instance
      haveI : Nonempty (J → ℝ) := ⟨fun j => isEmptyElim j⟩
      rw [dyadicProjMeasure, dif_neg hJ]
      let μI : Measure (J → ℝ) :=
        (dyadicProjMeasure x a c I).map ((Finset.restrict₂ (π := fun _ => ℝ) hJI) : (I → ℝ) → (J → ℝ))
      haveI hμIprob : IsProbabilityMeasure μI := by
        have hprob := dyadicProjMeasure_isProbability x a c ha hac I
        have hmeas : Measurable ((Finset.restrict₂ (π := fun _ => ℝ) hJI) : (I → ℝ) → (J → ℝ)) := by
          exact measurable_pi_lambda
            ((Finset.restrict₂ (π := fun _ => ℝ) hJI) : (I → ℝ) → (J → ℝ))
            (fun j => measurable_pi_apply _)
        exact Measure.isProbabilityMeasure_map hmeas.aemeasurable
      exact (measure_eq_dirac_of_subsingleton μI (fun j : J => isEmptyElim j)).symm
  · -- `I` is empty then `J` is empty too; both sides are the unique probability measure.
    have hIempty : I = ∅ := Finset.not_nonempty_iff_eq_empty.mp hI
    have hJempty : J = ∅ := by
      ext t
      constructor
      · intro ht
        have hmemI : t ∈ I := hJI ht
        simpa [hIempty] using hmemI
      · intro ht
        simp at ht
    haveI : IsEmpty I := by
      refine ⟨fun j => ?_⟩
      have hj : j.val ∈ (∅ : Finset (DyadicTimeIndex a c)) := by
        simpa [hIempty] using j.2
      simpa using hj
    haveI : IsEmpty J := by
      refine ⟨fun j => ?_⟩
      have hj : j.val ∈ (∅ : Finset (DyadicTimeIndex a c)) := by
        simpa [hJempty] using j.2
      simpa using hj
    have hJ : ¬ J.Nonempty := by
      rw [hJempty]
      simp
    rw [dyadicProjMeasure, dif_neg hJ, dyadicProjMeasure, dif_neg hI]
    haveI : Subsingleton (J → ℝ) := by infer_instance
    haveI : Nonempty (J → ℝ) := ⟨fun j => isEmptyElim j⟩
    let μI : Measure (J → ℝ) :=
      (Measure.dirac (fun j : I => isEmptyElim j)).map
        ((Finset.restrict₂ (π := fun _ => ℝ) hJI) : (I → ℝ) → (J → ℝ))
    haveI hprob : IsProbabilityMeasure μI := by
      have hmeas : Measurable ((Finset.restrict₂ (π := fun _ => ℝ) hJI) : (I → ℝ) → (J → ℝ)) := by
        exact measurable_pi_lambda
          ((Finset.restrict₂ (π := fun _ => ℝ) hJI) : (I → ℝ) → (J → ℝ))
          (fun j => measurable_pi_apply _)
      exact Measure.isProbabilityMeasure_map hmeas.aemeasurable
    exact (measure_eq_dirac_of_subsingleton μI (fun j : J => isEmptyElim j)).symm


/-! ## Finite-subset dyadic measures as marginals of finite-level grid measures

Every finite-subset dyadic measure is the marginal of a finite-level dyadic grid measure at
some sufficiently high level.  The first theorem takes an explicit order-preserving index
map from the finite set into a grid; the second supplies one for every finite set of dyadic
times. -/

/-- The finite-subset dyadic measure on `J` is the marginal of the level-`N` dyadic grid
    measure along an order-preserving selection `g` that matches the dyadic times of `J`. -/
theorem dyadicProjMeasure_eq_grid_marginal_of (x a c : ℝ) (ha : 0 < a) (hac : a < c)
    (J : Finset (DyadicTimeIndex a c)) (hJ : J.Nonempty) (N : ℕ)
    (g : J → Fin (2 ^ N + 1)) (hg : StrictMono g)
    (hgt : ∀ j : J, dyadicTimes a c N (g j) = (j.val).val) :
    (dyadicBridgeMeasure x a c N).map
      (fun y : Fin (2 ^ N + 1) → ℝ => fun j : J => y (g j)) =
      dyadicProjMeasure x a c J := by
  let m := J.card - 1
  have hJcard : J.card = m + 1 := by
    dsimp [m]
    exact (Nat.sub_add_cancel (Nat.succ_le_of_lt (Finset.card_pos.mpr hJ))).symm
  let eJ := J.orderIsoOfFin hJcard
  let tJ : Fin (m + 1) → ℝ := fun i => (J.orderEmbOfFin hJcard i).val
  let f : Fin (m + 1) → Fin (2 ^ N + 1) := fun k => g (eJ k)
  have htJ0 : 0 < tJ 0 := by
    have hIcc := dyadicTimeSet_subset_Icc hac
      ((J.orderEmbOfFin hJcard 0).2)
    exact lt_of_lt_of_le ha hIcc.1
  have htJmono : StrictMono tJ := by
    intro i j hij
    exact (J.orderEmbOfFin hJcard).strictMono hij
  have hfmono : StrictMono f := by
    intro i j hij
    exact hg (eJ.strictMono hij)
  have hft : ∀ k, dyadicTimes a c N (f k) = tJ k := by
    intro k
    dsimp [f, tJ]
    have h := hgt (eJ k)
    simpa [eJ, Finset.coe_orderIsoOfFin_apply] using h
  have hmarg : (dyadicBridgeMeasure x a c N).map
      (fun y : Fin (2 ^ N + 1) → ℝ => fun k : Fin (m + 1) => y (f k)) =
      contBridgeLaw x tJ := by
    dsimp [dyadicBridgeMeasure]
    have h := contBridgeLaw_marginal_embed (x := x) (n := 2 ^ N) (m := m)
      (dyadicTimes a c N) (by simpa [dyadicTimes_zero] using ha)
      (dyadicTimes_strictMono hac N) f hfmono
    rw [h]
    congr 1
    funext k
    exact hft k
  have hmeasJ : Measurable
      (fun y : Fin (m + 1) → ℝ => fun j : J => y (eJ.symm j)) := by
    exact measurable_pi_lambda
      (fun y : Fin (m + 1) → ℝ => fun j : J => y (eJ.symm j))
      (fun j => measurable_pi_apply (eJ.symm j))
  have hmeasF : Measurable
      (fun y : Fin (2 ^ N + 1) → ℝ => fun k : Fin (m + 1) => y (f k)) := by
    exact measurable_pi_lambda
      (fun y : Fin (2 ^ N + 1) → ℝ => fun k : Fin (m + 1) => y (f k))
      (fun k => measurable_pi_apply (f k))
  have hfun : (fun y : Fin (2 ^ N + 1) → ℝ => fun j : J => y (g j)) =
      (fun z : Fin (m + 1) → ℝ => fun j : J => z (eJ.symm j)) ∘
        (fun y : Fin (2 ^ N + 1) → ℝ => fun k : Fin (m + 1) => y (f k)) := by
    funext y j
    simp only [Function.comp_apply, f]
    rw [show eJ (eJ.symm j) = j from eJ.apply_symm_apply j]
  rw [dyadicProjMeasure, dif_pos hJ]
  change (dyadicBridgeMeasure x a c N).map
      (fun y : Fin (2 ^ N + 1) → ℝ => fun j : J => y (g j)) =
    (contBridgeLaw x tJ).map (fun y : Fin (m + 1) → ℝ => fun j : J => y (eJ.symm j))
  rw [hfun, ← Measure.map_map hmeasJ hmeasF]
  rw [hmarg]

/-- **Every finite-subset dyadic measure is a finite-level grid marginal.**  For every
    finite set `J` of dyadic times there is a level `N` and an order-preserving selection
    `g : J → Fin (2 ^ N + 1)` matching the times, and pushing `dyadicBridgeMeasure x a c N`
    along `g` gives `dyadicProjMeasure x a c J`. -/
theorem dyadicProjMeasure_exists_grid_marginal (x a c : ℝ) (ha : 0 < a) (hac : a < c)
    (J : Finset (DyadicTimeIndex a c)) :
    ∃ (N : ℕ) (g : J → Fin (2 ^ N + 1)),
      StrictMono g ∧ (∀ j : J, dyadicTimes a c N (g j) = (j.val).val) ∧
      (dyadicBridgeMeasure x a c N).map
        (fun y : Fin (2 ^ N + 1) → ℝ => fun j : J => y (g j)) =
        dyadicProjMeasure x a c J := by
  classical
  by_cases hJ : J.Nonempty
  · let d : DyadicTimeIndex a c → ℕ := fun t => Classical.choose t.2
    let k : (t : DyadicTimeIndex a c) → Fin (2 ^ d t + 1) :=
      fun t => Classical.choose (Classical.choose_spec t.2)
    have hk : ∀ t : DyadicTimeIndex a c,
        dyadicTimes a c (d t) (k t) = t.val := by
      intro t
      exact (Classical.choose_spec (Classical.choose_spec t.2)).symm
    let N := J.sup d
    have hd : ∀ j : J, d j.val ≤ N := fun j => Finset.le_sup (f := d) j.2
    let g : J → Fin (2 ^ N + 1) :=
      fun j => dyadicGridEmbeddingLe (d j.val) N (hd j) (k j.val)
    have hgt : ∀ j : J, dyadicTimes a c N (g j) = (j.val).val := by
      intro j
      dsimp [g]
      rw [dyadicTimes_shift_le]
      exact hk j.val
    have hg : StrictMono g := by
      intro j l hjl
      by_contra hnot
      have hle : g l ≤ g j := le_of_not_gt hnot
      have htle : dyadicTimes a c N (g l) ≤ dyadicTimes a c N (g j) :=
        (dyadicTimes_strictMono hac N).monotone hle
      rw [hgt l, hgt j] at htle
      exact (not_le.mpr hjl) htle
    refine ⟨N, g, hg, hgt, ?_⟩
    exact dyadicProjMeasure_eq_grid_marginal_of x a c ha hac J hJ N g hg hgt
  · have hJempty : J = ∅ := Finset.not_nonempty_iff_eq_empty.mp hJ
    haveI : IsEmpty J := by
      refine ⟨fun j => ?_⟩
      have hj : j.val ∈ (∅ : Finset (DyadicTimeIndex a c)) := by
        simpa [hJempty] using j.2
      simpa using hj
    haveI : Subsingleton J := by infer_instance
    haveI : Subsingleton (J → ℝ) := by infer_instance
    haveI : Nonempty (J → ℝ) := ⟨fun j => isEmptyElim j⟩
    refine ⟨0, fun j => isEmptyElim j, ?_, ?_, ?_⟩
    · intro j
      exact isEmptyElim j
    · intro j
      exact isEmptyElim j
    · rw [dyadicProjMeasure, dif_neg hJ]
      have hprob0 : IsProbabilityMeasure (dyadicBridgeMeasure x a c 0) :=
        dyadicBridgeMeasure_isProbability x a c ha hac 0
      have hmeas : Measurable
          (fun y : Fin (2 ^ 0 + 1) → ℝ => fun j : J => y (isEmptyElim j)) := by
        exact measurable_pi_lambda
          (fun y : Fin (2 ^ 0 + 1) → ℝ => fun j : J => y (isEmptyElim j))
          (fun j => isEmptyElim j)
      let μ : Measure (J → ℝ) :=
        (dyadicBridgeMeasure x a c 0).map
          (fun y : Fin (2 ^ 0 + 1) → ℝ => fun j : J => y (isEmptyElim j))
      haveI hμprob : IsProbabilityMeasure μ :=
        Measure.isProbabilityMeasure_map hmeas.aemeasurable
      have hμdirac : μ = Measure.dirac (fun j : J => isEmptyElim j) :=
        measure_eq_dirac_of_subsingleton μ (fun j : J => isEmptyElim j)
      simpa [μ] using hμdirac


/-! ## Cylinder content of the dyadic projective family

The additive content on measurable cylinders generated by the finite-subset dyadic family.
Its value on a cylinder is the finite-subset measure, the empty set has value `0`, the full
space has value `1`, and it is finitely additive, monotone and countably subadditive on
finite unions.  A cylinder over a finite set of times has the same value as the corresponding
event of a finite-level dyadic grid measure at a sufficiently high level. -/

/-- The additive content on measurable cylinders generated by the dyadic projective family. -/
noncomputable def dyadicProjContent (x a c : ℝ) (ha : 0 < a) (hac : a < c) :
    MeasureTheory.AddContent (G := ENNReal)
      (MeasureTheory.measurableCylinders (fun _ : DyadicTimeIndex a c => ℝ)) :=
  MeasureTheory.projectiveFamilyContent
    (dyadicProjMeasure_projective x a c ha hac)

/-- The value of `dyadicProjContent` on a cylinder is the finite-subset dyadic measure. -/
lemma dyadicProjContent_cylinder (x a c : ℝ) (ha : 0 < a) (hac : a < c)
    (I : Finset (DyadicTimeIndex a c)) {S : Set (I → ℝ)} (hS : MeasurableSet S) :
    dyadicProjContent x a c ha hac
        (MeasureTheory.cylinder (α := fun _ : DyadicTimeIndex a c => ℝ) I S) =
      dyadicProjMeasure x a c I S :=
  MeasureTheory.projectiveFamilyContent_cylinder
    (dyadicProjMeasure_projective x a c ha hac) hS

/-- The cylinder content of the empty set is zero. -/
lemma dyadicProjContent_empty (x a c : ℝ) (ha : 0 < a) (hac : a < c) :
    dyadicProjContent x a c ha hac ∅ = 0 := by
  rw [← MeasureTheory.cylinder_empty (∅ : Finset (DyadicTimeIndex a c)),
    dyadicProjContent_cylinder x a c ha hac ∅ MeasurableSet.empty]
  simp

/-- The cylinder content of the full space is one. -/
lemma dyadicProjContent_univ (x a c : ℝ) (ha : 0 < a) (hac : a < c) :
    dyadicProjContent x a c ha hac Set.univ = 1 := by
  rw [← MeasureTheory.cylinder_univ (∅ : Finset (DyadicTimeIndex a c)),
    dyadicProjContent_cylinder x a c ha hac ∅ MeasurableSet.univ]
  haveI := dyadicProjMeasure_isProbability x a c ha hac (∅ : Finset (DyadicTimeIndex a c))
  simp

/-- Two representations of the same cylinder give the same value. -/
lemma dyadicProjContent_congr (x a c : ℝ) (ha : 0 < a) (hac : a < c)
    (I J : Finset (DyadicTimeIndex a c))
    {S : Set (I → ℝ)} {T : Set (J → ℝ)} (hS : MeasurableSet S) (hT : MeasurableSet T)
    (h : MeasureTheory.cylinder (α := fun _ : DyadicTimeIndex a c => ℝ) I S =
      MeasureTheory.cylinder (α := fun _ : DyadicTimeIndex a c => ℝ) J T) :
    dyadicProjContent x a c ha hac
        (MeasureTheory.cylinder (α := fun _ : DyadicTimeIndex a c => ℝ) I S) =
      dyadicProjMeasure x a c J T := by
  rw [dyadicProjContent_cylinder x a c ha hac I hS]
  exact MeasureTheory.IsProjectiveMeasureFamily.congr_cylinder
    (dyadicProjMeasure_projective x a c ha hac) hS hT h

/-- Finite additivity of the dyadic cylinder content on disjoint cylinders. -/
lemma dyadicProjContent_union (x a c : ℝ) (ha : 0 < a) (hac : a < c)
    {s t : Set (DyadicTimeIndex a c → ℝ)}
    (hs : s ∈ MeasureTheory.measurableCylinders (fun _ : DyadicTimeIndex a c => ℝ))
    (ht : t ∈ MeasureTheory.measurableCylinders (fun _ : DyadicTimeIndex a c => ℝ))
    (hdis : Disjoint s t) :
    dyadicProjContent x a c ha hac (s ∪ t) =
      dyadicProjContent x a c ha hac s + dyadicProjContent x a c ha hac t :=
  MeasureTheory.addContent_union MeasureTheory.isSetRing_measurableCylinders hs ht hdis

/-- Monotonicity of the dyadic cylinder content. -/
lemma dyadicProjContent_mono (x a c : ℝ) (ha : 0 < a) (hac : a < c)
    {s t : Set (DyadicTimeIndex a c → ℝ)}
    (hs : s ∈ MeasureTheory.measurableCylinders (fun _ : DyadicTimeIndex a c => ℝ))
    (ht : t ∈ MeasureTheory.measurableCylinders (fun _ : DyadicTimeIndex a c => ℝ))
    (hst : s ⊆ t) :
    dyadicProjContent x a c ha hac s ≤ dyadicProjContent x a c ha hac t :=
  MeasureTheory.projectiveFamilyContent_mono
    (dyadicProjMeasure_projective x a c ha hac) hs ht hst

/-- Countable subadditivity of the dyadic cylinder content on finite unions. -/
lemma dyadicProjContent_iUnion_le (x a c : ℝ) (ha : 0 < a) (hac : a < c)
    {s : ℕ → Set (DyadicTimeIndex a c → ℝ)}
    (hs : ∀ n, s n ∈ MeasureTheory.measurableCylinders (fun _ : DyadicTimeIndex a c => ℝ))
    (n : ℕ) :
    dyadicProjContent x a c ha hac (⋃ i ≤ n, s i) ≤
      ∑ i ∈ Finset.range (n + 1), dyadicProjContent x a c ha hac (s i) :=
  MeasureTheory.projectiveFamilyContent_iUnion_le
    (dyadicProjMeasure_projective x a c ha hac) hs n

/-- A cylinder over a finite dyadic set has the value of the corresponding event of a
    finite-level dyadic grid measure. -/
lemma dyadicProjContent_cylinder_grid (x a c : ℝ) (ha : 0 < a) (hac : a < c)
    (I : Finset (DyadicTimeIndex a c)) (hI : I.Nonempty) (N : ℕ)
    (g : I → Fin (2 ^ N + 1)) (hg : StrictMono g)
    (hgt : ∀ j : I, dyadicTimes a c N (g j) = (j.val).val)
    {S : Set (I → ℝ)} (hS : MeasurableSet S) :
    dyadicProjContent x a c ha hac
        (MeasureTheory.cylinder (α := fun _ : DyadicTimeIndex a c => ℝ) I S) =
      dyadicBridgeMeasure x a c N
        ((fun y : Fin (2 ^ N + 1) → ℝ => fun j : I => y (g j)) ⁻¹' S) := by
  rw [dyadicProjContent_cylinder x a c ha hac I hS]
  rw [← dyadicProjMeasure_eq_grid_marginal_of x a c ha hac I hI N g hg hgt]
  have hmeas : Measurable
      (fun y : Fin (2 ^ N + 1) → ℝ => fun j : I => y (g j)) :=
    measurable_pi_lambda _ (fun j => measurable_pi_apply (g j))
  rw [Measure.map_apply hmeas hS]

/-- **Grid evaluation of every dyadic cylinder.**  For every cylinder over a finite set `I`
    there are a level `N` and an order-preserving selection `g : I → Fin (2 ^ N + 1)` such
    that the cylinder content equals the corresponding event of `dyadicBridgeMeasure` at
    level `N`. -/
theorem dyadicProjContent_cylinder_exists_grid (x a c : ℝ) (ha : 0 < a) (hac : a < c)
    (I : Finset (DyadicTimeIndex a c)) {S : Set (I → ℝ)} (hS : MeasurableSet S) :
    ∃ (N : ℕ) (g : I → Fin (2 ^ N + 1)),
      StrictMono g ∧ (∀ j : I, dyadicTimes a c N (g j) = (j.val).val) ∧
      dyadicProjContent x a c ha hac
          (MeasureTheory.cylinder (α := fun _ : DyadicTimeIndex a c => ℝ) I S) =
        dyadicBridgeMeasure x a c N
          ((fun y : Fin (2 ^ N + 1) → ℝ => fun j : I => y (g j)) ⁻¹' S) := by
  by_cases hI : I.Nonempty
  · obtain ⟨N, g, hg, hgt, _⟩ := dyadicProjMeasure_exists_grid_marginal x a c ha hac I
    exact ⟨N, g, hg, hgt,
      dyadicProjContent_cylinder_grid x a c ha hac I hI N g hg hgt hS⟩
  · have hIempty : I = ∅ := Finset.not_nonempty_iff_eq_empty.mp hI
    haveI : IsEmpty I := by
      refine ⟨fun j => ?_⟩
      have hj : j.val ∈ (∅ : Finset (DyadicTimeIndex a c)) := by
        simpa [hIempty] using j.2
      simpa using hj
    haveI : Subsingleton (I → ℝ) := by infer_instance
    refine ⟨0, fun j => isEmptyElim j, ?_, ?_, ?_⟩
    · intro j
      exact isEmptyElim j
    · intro j
      exact isEmptyElim j
    · have htriv : S = ∅ ∨ S = Set.univ := by
        by_cases hS0 : S = ∅
        · exact Or.inl hS0
        · right
          obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr hS0
          ext y
          constructor
          · intro _
            trivial
          · intro _
            have hyx : y = x := Subsingleton.elim y x
            rwa [hyx]
      rcases htriv with rfl | rfl
      · simp [dyadicProjContent_empty x a c ha hac]
      · rw [MeasureTheory.cylinder_univ (α := fun _ : DyadicTimeIndex a c => ℝ) I,
          Set.preimage_univ, dyadicProjContent_univ x a c ha hac]
        haveI := dyadicBridgeMeasure_isProbability x a c ha hac 0
        rw [measure_univ]

/-! ## Countable additivity on cylinders over a fixed finite set

On cylinders over one fixed finite set of dyadic times, the content is the finite-subset
measure, so it has countable additivity for pairwise disjoint events, continuity from
below for increasing events, continuity from above for decreasing events, and countable
subadditivity for arbitrary countable families. -/

lemma dyadicCylinder_iUnion (a c : ℝ) (I : Finset (DyadicTimeIndex a c))
    (S : ℕ → Set (I → ℝ)) :
    (⋃ n, MeasureTheory.cylinder (α := fun _ : DyadicTimeIndex a c => ℝ) I (S n)) =
      MeasureTheory.cylinder (α := fun _ : DyadicTimeIndex a c => ℝ) I (⋃ n, S n) := by
  ext f
  simp [MeasureTheory.mem_cylinder]

/-- Countable additivity of the dyadic cylinder content for pairwise disjoint events on a
    fixed finite set of times. -/
lemma dyadicProjContent_cylinder_iUnion_disjoint (x a c : ℝ) (ha : 0 < a) (hac : a < c)
    (I : Finset (DyadicTimeIndex a c)) {S : ℕ → Set (I → ℝ)}
    (hS : ∀ n, MeasurableSet (S n))
    (hd : Pairwise (fun m n => Disjoint (S m) (S n))) :
    dyadicProjContent x a c ha hac
        (MeasureTheory.cylinder (α := fun _ : DyadicTimeIndex a c => ℝ) I (⋃ n, S n)) =
      ∑' n, dyadicProjContent x a c ha hac
        (MeasureTheory.cylinder (α := fun _ : DyadicTimeIndex a c => ℝ) I (S n)) := by
  rw [dyadicProjContent_cylinder x a c ha hac I (MeasurableSet.iUnion hS),
    MeasureTheory.measure_iUnion hd hS]
  exact tsum_congr fun n =>
    (dyadicProjContent_cylinder x a c ha hac I (hS n)).symm

/-- Continuity from below of the dyadic cylinder content for increasing events on a fixed
    finite set of times. -/
lemma dyadicProjContent_cylinder_iUnion_of_monotone (x a c : ℝ) (ha : 0 < a) (hac : a < c)
    (I : Finset (DyadicTimeIndex a c)) {S : ℕ → Set (I → ℝ)}
    (hS : ∀ n, MeasurableSet (S n)) (hmono : Monotone S) :
    dyadicProjContent x a c ha hac
        (MeasureTheory.cylinder (α := fun _ : DyadicTimeIndex a c => ℝ) I (⋃ n, S n)) =
      ⨆ n, dyadicProjContent x a c ha hac
        (MeasureTheory.cylinder (α := fun _ : DyadicTimeIndex a c => ℝ) I (S n)) := by
  rw [dyadicProjContent_cylinder x a c ha hac I (MeasurableSet.iUnion hS)]
  calc dyadicProjMeasure x a c I (⋃ n, S n)
      = ⨆ n, dyadicProjMeasure x a c I (S n) := hmono.measure_iUnion
    _ = ⨆ n, dyadicProjContent x a c ha hac
          (MeasureTheory.cylinder (α := fun _ : DyadicTimeIndex a c => ℝ) I (S n)) := by
        simp_rw [dyadicProjContent_cylinder x a c ha hac I (hS _)]

/-- Continuity from above of the dyadic cylinder content for decreasing events on a fixed
    finite set of times. -/
lemma dyadicProjContent_cylinder_iInter_of_antitone (x a c : ℝ) (ha : 0 < a) (hac : a < c)
    (I : Finset (DyadicTimeIndex a c)) {S : ℕ → Set (I → ℝ)}
    (hS : ∀ n, MeasurableSet (S n)) (hanti : Antitone S) :
    dyadicProjContent x a c ha hac
        (MeasureTheory.cylinder (α := fun _ : DyadicTimeIndex a c => ℝ) I (⋂ n, S n)) =
      ⨅ n, dyadicProjContent x a c ha hac
        (MeasureTheory.cylinder (α := fun _ : DyadicTimeIndex a c => ℝ) I (S n)) := by
  rw [dyadicProjContent_cylinder x a c ha hac I (MeasurableSet.iInter hS)]
  have hfin : ∃ n, dyadicProjMeasure x a c I (S n) ≠ ⊤ := by
    haveI := dyadicProjMeasure_isProbability x a c ha hac I
    exact ⟨0, (measure_lt_top (dyadicProjMeasure x a c I) (S 0)).ne⟩
  calc dyadicProjMeasure x a c I (⋂ n, S n)
      = ⨅ n, dyadicProjMeasure x a c I (S n) :=
        hanti.measure_iInter (fun n => (hS n).nullMeasurableSet) hfin
    _ = ⨅ n, dyadicProjContent x a c ha hac
          (MeasureTheory.cylinder (α := fun _ : DyadicTimeIndex a c => ℝ) I (S n)) := by
        simp_rw [dyadicProjContent_cylinder x a c ha hac I (hS _)]

/-- Countable subadditivity of the dyadic cylinder content for events on a fixed finite set
    of times. -/
lemma dyadicProjContent_cylinder_iUnion_le (x a c : ℝ) (ha : 0 < a) (hac : a < c)
    (I : Finset (DyadicTimeIndex a c)) {S : ℕ → Set (I → ℝ)}
    (hS : ∀ n, MeasurableSet (S n)) :
    dyadicProjContent x a c ha hac
        (MeasureTheory.cylinder (α := fun _ : DyadicTimeIndex a c => ℝ) I (⋃ n, S n)) ≤
      ∑' n, dyadicProjContent x a c ha hac
        (MeasureTheory.cylinder (α := fun _ : DyadicTimeIndex a c => ℝ) I (S n)) := by
  rw [dyadicProjContent_cylinder x a c ha hac I (MeasurableSet.iUnion hS)]
  calc dyadicProjMeasure x a c I (⋃ n, S n)
      ≤ ∑' n, dyadicProjMeasure x a c I (S n) := measure_iUnion_le _
    _ = ∑' n, dyadicProjContent x a c ha hac
          (MeasureTheory.cylinder (α := fun _ : DyadicTimeIndex a c => ℝ) I (S n)) :=
        tsum_congr fun n =>
          (dyadicProjContent_cylinder x a c ha hac I (hS n)).symm

/-! ## Basic content properties and common finite support

The dyadic cylinder content is finite, bounded by one, additive on complements, and additive
on set differences.  A cylinder over a finite set of times can be rewritten as a cylinder
over any larger finite set by pulling back its event, and countable additivity extends to
disjoint families of cylinders that are all supported in one common finite set of times
(not necessarily the same set for each member). -/

lemma dyadicProjContent_ne_top (x a c : ℝ) (ha : 0 < a) (hac : a < c)
    {s : Set (DyadicTimeIndex a c → ℝ)}
    (hs : s ∈ MeasureTheory.measurableCylinders (fun _ : DyadicTimeIndex a c => ℝ)) :
    dyadicProjContent x a c ha hac s ≠ ⊤ := by
  obtain ⟨I, S, hS, rfl⟩ := (MeasureTheory.mem_measurableCylinders s).1 hs
  rw [dyadicProjContent_cylinder x a c ha hac I hS]
  haveI : IsProbabilityMeasure (dyadicProjMeasure x a c I) :=
    dyadicProjMeasure_isProbability x a c ha hac I
  exact (measure_lt_top (dyadicProjMeasure x a c I) S).ne

lemma dyadicProjContent_le_one (x a c : ℝ) (ha : 0 < a) (hac : a < c)
    {s : Set (DyadicTimeIndex a c → ℝ)}
    (hs : s ∈ MeasureTheory.measurableCylinders (fun _ : DyadicTimeIndex a c => ℝ)) :
    dyadicProjContent x a c ha hac s ≤ 1 := by
  have huniv : Set.univ ∈ MeasureTheory.measurableCylinders
      (fun _ : DyadicTimeIndex a c => ℝ) :=
    MeasureTheory.univ_mem_measurableCylinders (fun _ : DyadicTimeIndex a c => ℝ)
  calc dyadicProjContent x a c ha hac s
      ≤ dyadicProjContent x a c ha hac Set.univ :=
        dyadicProjContent_mono x a c ha hac hs huniv (Set.subset_univ s)
    _ = 1 := dyadicProjContent_univ x a c ha hac

lemma dyadicProjContent_compl (x a c : ℝ) (ha : 0 < a) (hac : a < c)
    {s : Set (DyadicTimeIndex a c → ℝ)}
    (hs : s ∈ MeasureTheory.measurableCylinders (fun _ : DyadicTimeIndex a c => ℝ)) :
    dyadicProjContent x a c ha hac s +
        dyadicProjContent x a c ha hac sᶜ = 1 := by
  have hsc : sᶜ ∈ MeasureTheory.measurableCylinders
      (fun _ : DyadicTimeIndex a c => ℝ) :=
    MeasureTheory.compl_mem_measurableCylinders hs
  have hdis : Disjoint s sᶜ :=
    Set.disjoint_left.mpr fun z hz hzc => hzc hz
  rw [← dyadicProjContent_union x a c ha hac hs hsc hdis, Set.union_compl_self,
    dyadicProjContent_univ x a c ha hac]

lemma dyadicProjContent_diff_add (x a c : ℝ) (ha : 0 < a) (hac : a < c)
    {s t : Set (DyadicTimeIndex a c → ℝ)}
    (hs : s ∈ MeasureTheory.measurableCylinders (fun _ : DyadicTimeIndex a c => ℝ))
    (ht : t ∈ MeasureTheory.measurableCylinders (fun _ : DyadicTimeIndex a c => ℝ))
    (hts : t ⊆ s) :
    dyadicProjContent x a c ha hac (s \ t) +
        dyadicProjContent x a c ha hac t = dyadicProjContent x a c ha hac s := by
  have hst : s \ t ∈ MeasureTheory.measurableCylinders
      (fun _ : DyadicTimeIndex a c => ℝ) :=
    MeasureTheory.diff_mem_measurableCylinders hs ht
  have hdis : Disjoint (s \ t) t :=
    Set.disjoint_left.mpr fun z hz hzt => hz.2 hzt
  rw [← dyadicProjContent_union x a c ha hac hst ht hdis,
    Set.diff_union_of_subset hts]

lemma cylinder_subset_support (a c : ℝ)
    {I J : Finset (DyadicTimeIndex a c)} (hJI : J ⊆ I) (S : Set (J → ℝ)) :
    MeasureTheory.cylinder (α := fun _ : DyadicTimeIndex a c => ℝ) J S =
      MeasureTheory.cylinder (α := fun _ : DyadicTimeIndex a c => ℝ) I
        ((Finset.restrict₂ (π := fun _ : DyadicTimeIndex a c => ℝ) hJI) ⁻¹' S) := by
  ext f
  simp [MeasureTheory.mem_cylinder, Finset.restrict_def, Finset.restrict₂_def,
    Function.comp_def]

lemma dyadicProjContent_cylinder_subset_support (x a c : ℝ) (ha : 0 < a) (hac : a < c)
    {I J : Finset (DyadicTimeIndex a c)} (hJI : J ⊆ I) {S : Set (J → ℝ)}
    (hS : MeasurableSet S) :
    dyadicProjContent x a c ha hac
        (MeasureTheory.cylinder (α := fun _ : DyadicTimeIndex a c => ℝ) J S) =
      dyadicProjContent x a c ha hac
        (MeasureTheory.cylinder (α := fun _ : DyadicTimeIndex a c => ℝ) I
          ((Finset.restrict₂ (π := fun _ : DyadicTimeIndex a c => ℝ) hJI) ⁻¹' S)) := by
  rw [cylinder_subset_support a c hJI S]

lemma disjoint_sets_of_disjoint_cylinder_I (a c : ℝ)
    {I : Finset (DyadicTimeIndex a c)} {T U : Set (I → ℝ)}
    (h : Disjoint
      (MeasureTheory.cylinder (α := fun _ : DyadicTimeIndex a c => ℝ) I T)
      (MeasureTheory.cylinder (α := fun _ : DyadicTimeIndex a c => ℝ) I U)) :
    Disjoint T U := by
  rw [Set.disjoint_left] at h ⊢
  intro z hzT hzU
  let f : DyadicTimeIndex a c → ℝ := fun i => if hi : i ∈ I then z ⟨i, hi⟩ else 0
  have hrestrict : I.restrict f = z := by
    funext j
    simp [f, j.2]
  have hfT : f ∈ MeasureTheory.cylinder
      (α := fun _ : DyadicTimeIndex a c => ℝ) I T := by
    rw [MeasureTheory.mem_cylinder, hrestrict]; exact hzT
  have hfU : f ∈ MeasureTheory.cylinder
      (α := fun _ : DyadicTimeIndex a c => ℝ) I U := by
    rw [MeasureTheory.mem_cylinder, hrestrict]; exact hzU
  exact h hfT hfU

lemma dyadicProjContent_iUnion_eq_tsum_of_subset_support (x a c : ℝ)
    (ha : 0 < a) (hac : a < c) (I : Finset (DyadicTimeIndex a c))
    {J : ℕ → Finset (DyadicTimeIndex a c)} (hJ : ∀ n, J n ⊆ I)
    {S : ∀ n, Set (J n → ℝ)} (hS : ∀ n, MeasurableSet (S n))
    (hd : Pairwise fun m n =>
      Disjoint
        (MeasureTheory.cylinder (α := fun _ : DyadicTimeIndex a c => ℝ) (J m) (S m))
        (MeasureTheory.cylinder (α := fun _ : DyadicTimeIndex a c => ℝ) (J n) (S n))) :
    dyadicProjContent x a c ha hac
        (⋃ n, MeasureTheory.cylinder (α := fun _ : DyadicTimeIndex a c => ℝ) (J n) (S n)) =
      ∑' n, dyadicProjContent x a c ha hac
        (MeasureTheory.cylinder (α := fun _ : DyadicTimeIndex a c => ℝ) (J n) (S n)) := by
  let T : ∀ n, Set (I → ℝ) :=
    fun n => (Finset.restrict₂ (π := fun _ : DyadicTimeIndex a c => ℝ) (hJ n)) ⁻¹' S n
  have hTmeas : ∀ n, MeasurableSet (T n) :=
    fun n => Finset.measurable_restrict₂ (hJ n) (hS n)
  have hTeq : ∀ n,
      MeasureTheory.cylinder (α := fun _ : DyadicTimeIndex a c => ℝ) (J n) (S n) =
        MeasureTheory.cylinder (α := fun _ : DyadicTimeIndex a c => ℝ) I (T n) :=
    fun n => cylinder_subset_support a c (hJ n) (S n)
  have hTdisj : Pairwise fun m n => Disjoint (T m) (T n) := by
    intro m n hmn
    apply disjoint_sets_of_disjoint_cylinder_I a c
    simpa [hTeq m, hTeq n] using hd hmn
  have hUnion : (⋃ n,
      MeasureTheory.cylinder (α := fun _ : DyadicTimeIndex a c => ℝ) (J n) (S n)) =
      MeasureTheory.cylinder (α := fun _ : DyadicTimeIndex a c => ℝ) I (⋃ n, T n) := by
    rw [← dyadicCylinder_iUnion a c I T]
    exact Set.iUnion_congr fun n => hTeq n
  rw [hUnion, dyadicProjContent_cylinder x a c ha hac I (MeasurableSet.iUnion hTmeas),
    MeasureTheory.measure_iUnion hTdisj hTmeas]
  refine tsum_congr fun n => ?_
  rw [← dyadicProjContent_cylinder x a c ha hac I (hTmeas n), ← hTeq n]

/-! ## Common-support continuity and projective-limit uniqueness

Continuity from below and from above extend to families of cylinders supported in one common
finite set of times.  We also package the condition that a measure on the full dyadic path
space has the prescribed finite-subset marginals, and prove that its value on every
measurable cylinder is the cylinder content and that such a measure is unique.
-/

lemma dyadicCylinder_iInter (a c : ℝ) (I : Finset (DyadicTimeIndex a c))
    (S : ℕ → Set (I → ℝ)) :
    (⋂ n, MeasureTheory.cylinder (α := fun _ : DyadicTimeIndex a c => ℝ) I (S n)) =
      MeasureTheory.cylinder (α := fun _ : DyadicTimeIndex a c => ℝ) I (⋂ n, S n) := by
  ext f
  simp [MeasureTheory.mem_cylinder]

lemma subset_of_cylinder_subset_I (a c : ℝ) (I : Finset (DyadicTimeIndex a c))
    {T U : Set (I → ℝ)}
    (h : MeasureTheory.cylinder (α := fun _ : DyadicTimeIndex a c => ℝ) I T ⊆
      MeasureTheory.cylinder (α := fun _ : DyadicTimeIndex a c => ℝ) I U) :
    T ⊆ U := by
  intro z hz
  let f : DyadicTimeIndex a c → ℝ := fun i => if hi : i ∈ I then z ⟨i, hi⟩ else 0
  have hrestrict : I.restrict f = z := by
    funext j
    simp [f, j.2]
  have hfT : f ∈ MeasureTheory.cylinder
      (α := fun _ : DyadicTimeIndex a c => ℝ) I T := by
    rw [MeasureTheory.mem_cylinder, hrestrict]; exact hz
  have hfU := h hfT
  rw [MeasureTheory.mem_cylinder, hrestrict] at hfU
  exact hfU

lemma dyadicProjContent_iUnion_of_monotone_of_subset_support (x a c : ℝ)
    (ha : 0 < a) (hac : a < c) (I : Finset (DyadicTimeIndex a c))
    {J : ℕ → Finset (DyadicTimeIndex a c)} (hJ : ∀ n, J n ⊆ I)
    {S : ∀ n, Set (J n → ℝ)} (hS : ∀ n, MeasurableSet (S n))
    (hmono : Monotone fun n =>
      MeasureTheory.cylinder (α := fun _ : DyadicTimeIndex a c => ℝ) (J n) (S n)) :
    dyadicProjContent x a c ha hac
        (⋃ n, MeasureTheory.cylinder (α := fun _ : DyadicTimeIndex a c => ℝ) (J n) (S n)) =
      ⨆ n, dyadicProjContent x a c ha hac
        (MeasureTheory.cylinder (α := fun _ : DyadicTimeIndex a c => ℝ) (J n) (S n)) := by
  let T : ∀ n, Set (I → ℝ) :=
    fun n => (Finset.restrict₂ (π := fun _ : DyadicTimeIndex a c => ℝ) (hJ n)) ⁻¹' S n
  have hTmeas : ∀ n, MeasurableSet (T n) :=
    fun n => Finset.measurable_restrict₂ (hJ n) (hS n)
  have hTeq : ∀ n,
      MeasureTheory.cylinder (α := fun _ : DyadicTimeIndex a c => ℝ) (J n) (S n) =
        MeasureTheory.cylinder (α := fun _ : DyadicTimeIndex a c => ℝ) I (T n) :=
    fun n => cylinder_subset_support a c (hJ n) (S n)
  have hTmono : Monotone T := by
    intro m n hmn
    apply subset_of_cylinder_subset_I a c I
    simpa [hTeq m, hTeq n] using hmono hmn
  have hUnion : (⋃ n,
      MeasureTheory.cylinder (α := fun _ : DyadicTimeIndex a c => ℝ) (J n) (S n)) =
      MeasureTheory.cylinder (α := fun _ : DyadicTimeIndex a c => ℝ) I (⋃ n, T n) := by
    rw [← dyadicCylinder_iUnion a c I T]
    exact Set.iUnion_congr fun n => hTeq n
  rw [hUnion,
    dyadicProjContent_cylinder_iUnion_of_monotone x a c ha hac I hTmeas hTmono]
  refine iSup_congr fun n => ?_
  rw [← hTeq n]

lemma dyadicProjContent_iInter_of_antitone_of_subset_support (x a c : ℝ)
    (ha : 0 < a) (hac : a < c) (I : Finset (DyadicTimeIndex a c))
    {J : ℕ → Finset (DyadicTimeIndex a c)} (hJ : ∀ n, J n ⊆ I)
    {S : ∀ n, Set (J n → ℝ)} (hS : ∀ n, MeasurableSet (S n))
    (hanti : Antitone fun n =>
      MeasureTheory.cylinder (α := fun _ : DyadicTimeIndex a c => ℝ) (J n) (S n)) :
    dyadicProjContent x a c ha hac
        (⋂ n, MeasureTheory.cylinder (α := fun _ : DyadicTimeIndex a c => ℝ) (J n) (S n)) =
      ⨅ n, dyadicProjContent x a c ha hac
        (MeasureTheory.cylinder (α := fun _ : DyadicTimeIndex a c => ℝ) (J n) (S n)) := by
  let T : ∀ n, Set (I → ℝ) :=
    fun n => (Finset.restrict₂ (π := fun _ : DyadicTimeIndex a c => ℝ) (hJ n)) ⁻¹' S n
  have hTmeas : ∀ n, MeasurableSet (T n) :=
    fun n => Finset.measurable_restrict₂ (hJ n) (hS n)
  have hTeq : ∀ n,
      MeasureTheory.cylinder (α := fun _ : DyadicTimeIndex a c => ℝ) (J n) (S n) =
        MeasureTheory.cylinder (α := fun _ : DyadicTimeIndex a c => ℝ) I (T n) :=
    fun n => cylinder_subset_support a c (hJ n) (S n)
  have hTanti : Antitone T := by
    intro m n hmn
    apply subset_of_cylinder_subset_I a c I
    simpa [hTeq m, hTeq n] using hanti hmn
  have hInter : (⋂ n,
      MeasureTheory.cylinder (α := fun _ : DyadicTimeIndex a c => ℝ) (J n) (S n)) =
      MeasureTheory.cylinder (α := fun _ : DyadicTimeIndex a c => ℝ) I (⋂ n, T n) := by
    rw [← dyadicCylinder_iInter a c I T]
    exact Set.iInter_congr fun n => hTeq n
  rw [hInter,
    dyadicProjContent_cylinder_iInter_of_antitone x a c ha hac I hTmeas hTanti]
  refine iInf_congr fun n => ?_
  rw [← hTeq n]

/-- A measure on the full dyadic path space that has the finite-subset dyadic family as its
    marginals. -/
def IsDyadicPathMeasure (x a c : ℝ) (μ : Measure (DyadicTimeIndex a c → ℝ)) : Prop :=
  MeasureTheory.IsProjectiveLimit μ (dyadicProjMeasure x a c)

lemma IsDyadicPathMeasure.measure_cylinder (x a c : ℝ) (ha : 0 < a) (hac : a < c)
    {μ : Measure (DyadicTimeIndex a c → ℝ)} (hμ : IsDyadicPathMeasure x a c μ)
    (I : Finset (DyadicTimeIndex a c)) {S : Set (I → ℝ)} (hS : MeasurableSet S) :
    μ (MeasureTheory.cylinder (α := fun _ : DyadicTimeIndex a c => ℝ) I S) =
      dyadicProjContent x a c ha hac
        (MeasureTheory.cylinder (α := fun _ : DyadicTimeIndex a c => ℝ) I S) := by
  rw [MeasureTheory.IsProjectiveLimit.measure_cylinder hμ I hS,
    dyadicProjContent_cylinder x a c ha hac I hS]

lemma IsDyadicPathMeasure.measure_eq_content (x a c : ℝ) (ha : 0 < a) (hac : a < c)
    {μ : Measure (DyadicTimeIndex a c → ℝ)} (hμ : IsDyadicPathMeasure x a c μ)
    {s : Set (DyadicTimeIndex a c → ℝ)}
    (hs : s ∈ MeasureTheory.measurableCylinders
      (fun _ : DyadicTimeIndex a c => ℝ)) :
    μ s = dyadicProjContent x a c ha hac s := by
  obtain ⟨I, S, hS, rfl⟩ := (MeasureTheory.mem_measurableCylinders s).1 hs
  exact IsDyadicPathMeasure.measure_cylinder x a c ha hac hμ I hS

lemma IsDyadicPathMeasure.isProbabilityMeasure (x a c : ℝ) (ha : 0 < a) (hac : a < c)
    {μ : Measure (DyadicTimeIndex a c → ℝ)} (hμ : IsDyadicPathMeasure x a c μ) :
    IsProbabilityMeasure μ := by
  haveI : ∀ J : Finset (DyadicTimeIndex a c),
      IsProbabilityMeasure (dyadicProjMeasure x a c J) :=
    fun J => dyadicProjMeasure_isProbability x a c ha hac J
  exact MeasureTheory.IsProjectiveLimit.isProbabilityMeasure hμ

/-- Two measures on the full dyadic path space with the same finite-subset dyadic marginals
    are equal. -/
theorem dyadicPathMeasure_unique (x a c : ℝ) (ha : 0 < a) (hac : a < c)
    {μ ν : Measure (DyadicTimeIndex a c → ℝ)}
    (hμ : IsDyadicPathMeasure x a c μ) (hν : IsDyadicPathMeasure x a c ν) : μ = ν := by
  haveI : ∀ J : Finset (DyadicTimeIndex a c),
      IsProbabilityMeasure (dyadicProjMeasure x a c J) :=
    fun J => dyadicProjMeasure_isProbability x a c ha hac J
  exact MeasureTheory.IsProjectiveLimit.unique hμ hν

/-! ## Compact cylinders and extension of the dyadic content

We prove the compact-cylinder intersection property and use inner regularity of the
finite-subset dyadic measures to show continuity of the cylinder content at the empty set.
This gives σ-subadditivity of `dyadicProjContent` and, by Carathéodory extension, a measure
on the full dyadic path space with the prescribed finite-subset marginals.
-/

/-- **Compact-cylinder intersection.**  A decreasing sequence of nonempty compact cylinders
    has nonempty finite intersections if and only if its full intersection is nonempty. -/
lemma nonempty_iInter_of_compact_cylinder {ι : Type*}
    (I : ℕ → Finset ι) (K : ∀ n, Set (I n → ℝ))
    (hK : ∀ n, IsCompact (K n))
    (hanti : Antitone fun n =>
      MeasureTheory.cylinder (α := fun _ : ι => ℝ) (I n) (K n))
    (hfin : ∀ N, (⋂ k ≤ N,
      MeasureTheory.cylinder (α := fun _ : ι => ℝ) (I k) (K k)).Nonempty) :
    (⋂ n, MeasureTheory.cylinder (α := fun _ : ι => ℝ) (I n) (K n)).Nonempty := by
  classical
  have hKne : ∀ n, (K n).Nonempty := by
    intro n
    obtain ⟨x, hx⟩ := hfin n
    have hx' : x ∈ MeasureTheory.cylinder (α := fun _ : ι => ℝ) (I n) (K n) :=
      (Set.mem_iInter₂.mp hx) n le_rfl
    exact ⟨(I n).restrict x, by simpa [MeasureTheory.mem_cylinder] using hx'⟩
  let U : Set ι := ⋃ n, (I n : Set ι)
  have hU : ∀ n (j : I n), (j : ι) ∈ U := fun n j => Set.mem_iUnion.mpr ⟨n, j.2⟩
  have hmemU : ∀ t : U, ∃ n, (t : ι) ∈ I n := fun t => Set.mem_iUnion.mp t.2
  let first : U → ℕ := fun t => Nat.find (hmemU t)
  have hfirst_mem : ∀ t : U, (t : ι) ∈ I (first t) := fun t => Nat.find_spec (hmemU t)
  have hfirst_le : ∀ (t : U) (n : ℕ), (t : ι) ∈ I n → first t ≤ n :=
    fun t n hn => Nat.find_min' (hmemU t) hn
  let C : U → Set ℝ := fun t =>
    (fun z : I (first t) → ℝ => z ⟨t.1, hfirst_mem t⟩) '' (K (first t))
  have hC_compact : ∀ t : U, IsCompact (C t) := fun t =>
    (hK (first t)).image (continuous_apply _)
  have hC_nonempty : ∀ t : U, (C t).Nonempty := by
    intro t
    obtain ⟨z, hz⟩ := hKne (first t)
    exact ⟨z ⟨t.1, hfirst_mem t⟩, z, hz, rfl⟩
  have hC_mem : ∀ (t : U) (n : ℕ) (ht : (t : ι) ∈ I n) (z : I n → ℝ),
      z ∈ K n → z ⟨t.1, ht⟩ ∈ C t := by
    intro t n ht z hz
    let g : ι → ℝ := fun i => if hi : i ∈ I n then z ⟨i, hi⟩ else 0
    have hg : g ∈ MeasureTheory.cylinder (α := fun _ : ι => ℝ) (I n) (K n) := by
      rw [MeasureTheory.mem_cylinder]
      have hrestrict : (I n).restrict g = z := by
        funext j
        simp [Finset.restrict_def, g, j.2]
      rw [hrestrict]
      exact hz
    have hg' : g ∈ MeasureTheory.cylinder (α := fun _ : ι => ℝ) (I (first t)) (K (first t)) :=
      hanti (hfirst_le t n ht) hg
    have hres : (I (first t)).restrict g ∈ K (first t) := by
      rw [MeasureTheory.mem_cylinder] at hg'
      exact hg'
    refine ⟨(I (first t)).restrict g, hres, ?_⟩
    simp [g, ht]
  let T := Π t : U, (C t : Set ℝ)
  haveI : ∀ t : U, CompactSpace (C t) := fun t => isCompact_iff_compactSpace.mp (hC_compact t)
  haveI : CompactSpace T := inferInstance
  let res : ∀ n, T → (I n → ℝ) := fun n g j => (g ⟨j.1, hU n j⟩).1
  have hres_cont : ∀ n, Continuous (res n) := by
    intro n
    refine continuous_pi fun j => ?_
    let i : U := ⟨j.1, hU n j⟩
    have h1 : Continuous (fun g : T => g i) :=
      continuous_apply (A := fun t : U => (C t : Set ℝ)) i
    exact continuous_subtype_val.comp h1
  let D : ℕ → Set T := fun n => res n ⁻¹' K n
  have hD_closed : ∀ n, IsClosed (D n) := fun n =>
    (hK n).isClosed.preimage (hres_cont n)
  have hD_nonempty : ∀ n, (D n).Nonempty := by
    intro n
    obtain ⟨z, hz⟩ := hKne n
    let g : T := fun t =>
      if ht : (t : ι) ∈ I n then
        ⟨z ⟨t.1, ht⟩, hC_mem t n ht z hz⟩
      else
        ⟨Classical.choose (hC_nonempty t), Classical.choose_spec (hC_nonempty t)⟩
    refine ⟨g, ?_⟩
    rw [Set.mem_preimage]
    have hres : res n g = z := by
      funext j
      simp [res, g, j.2]
    rw [hres]
    exact hz
  let E : ℕ → Set T := fun N => ⋂ k ≤ N, D k
  have hE_closed : ∀ N, IsClosed (E N) := by
    intro N
    unfold E
    exact isClosed_iInter fun k => isClosed_iInter fun _ => hD_closed k
  have hE_sub : ∀ N, E (N + 1) ⊆ E N := by
    intro N g hg
    exact Set.mem_iInter₂.mpr fun k hk =>
      Set.mem_iInter₂.mp hg k (Nat.le_succ_of_le hk)
  have hE_nonempty : ∀ N, (E N).Nonempty := by
    intro N
    obtain ⟨x, hx⟩ := hfin N
    have hxK : ∀ k ≤ N, (I k).restrict x ∈ K k := by
      intro k hk
      have hx' : x ∈ MeasureTheory.cylinder (α := fun _ : ι => ℝ) (I k) (K k) :=
        (Set.mem_iInter₂.mp hx) k hk
      rw [MeasureTheory.mem_cylinder] at hx'
      exact hx'
    let g : T := fun t =>
      if ht : ∃ k, k ≤ N ∧ (t : ι) ∈ I k then
        let k := Classical.choose ht
        let hk := Classical.choose_spec ht
        have hmem : x t.1 ∈ C t := by
          have hz := hxK k hk.1
          have h := hC_mem t k hk.2 ((I k).restrict x) hz
          simpa [Finset.restrict_def] using h
        ⟨x t.1, hmem⟩
      else
        ⟨Classical.choose (hC_nonempty t), Classical.choose_spec (hC_nonempty t)⟩
    refine ⟨g, ?_⟩
    refine Set.mem_iInter₂.mpr fun k hk => ?_
    rw [Set.mem_preimage]
    have hg : res k g = (I k).restrict x := by
      funext j
      have hcond : ∃ k', k' ≤ N ∧ (j : ι) ∈ I k' := ⟨k, hk, j.2⟩
      simp only [res, g, dif_pos hcond]
      have hchoose : ((Classical.choose hcond : ℕ)) ≤ N ∧
          (j : ι) ∈ I (Classical.choose hcond) := Classical.choose_spec hcond
      have hCmem : x j.1 ∈ C ⟨j.1, hU k j⟩ := by
        have hz := hxK (Classical.choose hcond) hchoose.1
        have h := hC_mem ⟨j.1, hU k j⟩ (Classical.choose hcond) hchoose.2
          ((I (Classical.choose hcond)).restrict x) hz
        simpa [Finset.restrict_def] using h
      simp [Finset.restrict_def]
    rw [hg]
    exact hxK k hk
  have hE0_compact : IsCompact (E 0) :=
    isCompact_univ.of_isClosed_subset (hE_closed 0) (Set.subset_univ _)
  obtain ⟨g, hg⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    E hE_sub hE_nonempty hE0_compact hE_closed
  have hgD : ∀ n, g ∈ D n := by
    intro n
    have h := Set.mem_iInter.mp hg n
    exact Set.mem_iInter₂.mp h n le_rfl
  let f : ι → ℝ := fun i => if h : i ∈ U then (g ⟨i, h⟩).val else 0
  refine ⟨f, Set.mem_iInter.mpr fun n => ?_⟩
  rw [MeasureTheory.mem_cylinder]
  have hrestrict : (I n).restrict f = res n g := by
    funext j
    simp [f, res, hU n j]
  rw [hrestrict]
  exact Set.mem_preimage.mp (hgD n)

/-- A finite intersection of compact cylinders is a compact cylinder over the union of
    their supports. -/
lemma exists_compact_cylinder_iInter_finset {ι : Type*}
    (s : Finset ℕ) (I : ℕ → Finset ι) (K : ∀ k, Set (I k → ℝ))
    (hK : ∀ k, IsCompact (K k)) :
    ∃ (J : Finset ι) (L : Set (J → ℝ)), IsCompact L ∧
      (⋂ k ∈ s, MeasureTheory.cylinder (α := fun _ : ι => ℝ) (I k) (K k)) =
        MeasureTheory.cylinder (α := fun _ : ι => ℝ) J L := by
  classical
  let J : Finset ι := s.biUnion I
  have hI : ∀ k ∈ s, I k ⊆ J := fun k hk => Finset.subset_biUnion_of_mem I hk
  let L : Set (J → ℝ) := ⋂ k, ⋂ (hk : k ∈ s),
    (Finset.restrict₂ (π := fun _ : ι => ℝ) (hI k hk)) ⁻¹' K k
  have hcov : ∀ t : J, ∃ k ∈ s, (t : ι) ∈ I k := by
    intro t
    obtain ⟨k, hk, htk⟩ := Finset.mem_biUnion.mp t.2
    exact ⟨k, hk, htk⟩
  have hLclosed : IsClosed L := by
    refine isClosed_iInter fun k => isClosed_iInter fun hk => ?_
    exact (hK k).isClosed.preimage (Finset.continuous_restrict₂ (hI k hk))
  have hLcompact : IsCompact L := by
    refine Metric.isCompact_iff_isClosed_bounded.mpr ⟨hLclosed, ?_⟩
    have hcoord : ∀ t : J, ∃ R : ℝ, 0 ≤ R ∧
        ∀ z ∈ L, |z t| ≤ R := by
      intro t
      obtain ⟨k, hk, htk⟩ := hcov t
      let proj : (I k → ℝ) → ℝ := fun z => z ⟨t.1, htk⟩
      have hproj_cont : Continuous proj := continuous_apply _
      have hb := ((hK k).image hproj_cont).isBounded
      obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ℝ)).mp hb
      refine ⟨max R 0, le_max_right _ _, fun z hz => ?_⟩
      have hzK : Finset.restrict₂ (π := fun _ : ι => ℝ) (hI k hk) z ∈ K k :=
        Set.mem_iInter₂.mp hz k hk
      have hmem : z t ∈ proj '' K k := by
        refine ⟨Finset.restrict₂ (π := fun _ : ι => ℝ) (hI k hk) z, hzK, ?_⟩
        simp [proj, Finset.restrict₂]
      have hbound := hR hmem
      rw [Metric.mem_closedBall] at hbound
      have hbound' : |z t| ≤ R := by
        simpa [Real.dist_eq] using hbound
      exact hbound'.trans (le_max_left R 0)
    choose R hR0 hRbound using hcoord
    let Rt : ℝ := ∑ t : J, R t
    have hRt0 : 0 ≤ Rt := Finset.sum_nonneg fun t _ => hR0 t
    rw [Metric.isBounded_iff_subset_closedBall (0 : J → ℝ)]
    refine ⟨Rt, ?_⟩
    intro z hz
    rw [Metric.mem_closedBall, dist_pi_le_iff hRt0]
    intro t
    have h1 : |z t| ≤ Rt :=
      (hRbound t z hz).trans
        (Finset.single_le_sum (fun s _ => hR0 s) (Finset.mem_univ t))
    simpa [Real.dist_eq] using h1
  refine ⟨J, L, hLcompact, ?_⟩
  ext f
  simp only [Set.mem_iInter, MeasureTheory.mem_cylinder]
  change (∀ k ∈ s, (I k).restrict f ∈ K k) ↔ (J.restrict f ∈ L)
  simp only [L, Set.mem_iInter, Set.mem_preimage]
  constructor
  · intro h k hk
    have := h k hk
    have hcomp : Finset.restrict₂ (π := fun _ : ι => ℝ) (hI k hk) (J.restrict f) =
        (I k).restrict f := rfl
    simpa [hcomp] using this
  · intro h k hk
    have := h k hk
    have hcomp : Finset.restrict₂ (π := fun _ : ι => ℝ) (hI k hk) (J.restrict f) =
        (I k).restrict f := rfl
    simpa [hcomp] using this

/-- **Continuity at the empty set.**  A decreasing sequence of measurable cylinders with
    empty intersection has content tending to zero. -/
lemma dyadicProjContent_tendsto_zero (x a c : ℝ) (ha : 0 < a) (hac : a < c)
    {s : ℕ → Set (DyadicTimeIndex a c → ℝ)}
    (hs : ∀ n, s n ∈ MeasureTheory.measurableCylinders
      (fun _ : DyadicTimeIndex a c => ℝ))
    (hanti : Antitone s) (hinter : (⋂ n, s n) = ∅) :
    Filter.Tendsto (fun n => dyadicProjContent x a c ha hac (s n)) Filter.atTop (𝓝 0) := by
  classical
  let m : Set (DyadicTimeIndex a c → ℝ) → ENNReal :=
    fun A => dyadicProjContent x a c ha hac A
  have hmmono : Antitone fun n => m (s n) := by
    intro i j hij
    exact dyadicProjContent_mono x a c ha hac (hs j) (hs i) (hanti hij)
  have hrepr : ∀ n, ∃ (I : Finset (DyadicTimeIndex a c)) (S : Set (I → ℝ)),
      MeasurableSet S ∧
        s n = MeasureTheory.cylinder (α := fun _ : DyadicTimeIndex a c => ℝ) I S :=
    fun n => (MeasureTheory.mem_measurableCylinders (s n)).1 (hs n)
  choose I S hS hEq using hrepr
  rw [tendsto_order]
  constructor
  · intro b hb
    exact (not_lt_of_ge (zero_le b) hb).elim
  · intro ε hε
    by_cases hz : ∃ N, m (s N) = 0
    · obtain ⟨N, hN⟩ := hz
      refine Filter.eventually_atTop.mpr ⟨N, fun n hn => ?_⟩
      have hle : m (s n) ≤ m (s N) := hmmono hn
      have h0 : m (s n) = 0 :=
        le_antisymm (by simpa [hN] using hle) (zero_le _)
      change m (s n) < ε
      rw [h0]
      exact hε
    · have hpos : ∀ n, m (s n) ≠ 0 := by
        intro n hn
        exact hz ⟨n, hn⟩
      obtain ⟨δ, hδpos, hδsum⟩ := ENNReal.exists_pos_sum_of_countable' hε.ne' ℕ
      have hKexists : ∀ n, ∃ K : Set (I n → ℝ), K ⊆ S n ∧ IsCompact K ∧
          dyadicProjMeasure x a c (I n) (S n \ K) < δ n := by
        intro n
        haveI : IsProbabilityMeasure (dyadicProjMeasure x a c (I n)) :=
          dyadicProjMeasure_isProbability x a c ha hac (I n)
        have hfin : dyadicProjMeasure x a c (I n) (S n) ≠ ⊤ :=
          measure_ne_top _ _
        exact (hS n).exists_isCompact_diff_lt hfin (ne_of_gt (hδpos n))
      choose K hKS hKcomp hKdiff using hKexists
      let B : ℕ → Set (DyadicTimeIndex a c → ℝ) := fun n =>
        MeasureTheory.cylinder (α := fun _ : DyadicTimeIndex a c => ℝ) (I n) (K n)
      have hKmeas : ∀ n, MeasurableSet (K n) :=
        fun n => (hKcomp n).isClosed.measurableSet
      have hBmem : ∀ n, B n ∈ MeasureTheory.measurableCylinders
          (fun _ : DyadicTimeIndex a c => ℝ) :=
        fun n => MeasureTheory.cylinder_mem_measurableCylinders
          (α := fun _ : DyadicTimeIndex a c => ℝ) (I n) (K n) (hKmeas n)
      have hdiff : ∀ n, m (s n \ B n) < δ n := by
        intro n
        have hdiffmeas : MeasurableSet (S n \ K n) := (hS n).diff (hKmeas n)
        have hset : s n \ B n = MeasureTheory.cylinder
            (α := fun _ : DyadicTimeIndex a c => ℝ) (I n) (S n \ K n) := by
          ext f
          simp [B, hEq n, MeasureTheory.mem_cylinder, Set.mem_diff]
        have heq : m (s n \ B n) =
            dyadicProjMeasure x a c (I n) (S n \ K n) := by
          change dyadicProjContent x a c ha hac (s n \ B n) = _
          rw [hset, dyadicProjContent_cylinder x a c ha hac (I n) hdiffmeas]
        rw [heq]
        exact hKdiff n
      have hCcompact : ∀ N, ∃ (J : Finset (DyadicTimeIndex a c)) (L : Set (J → ℝ)),
          IsCompact L ∧ (⋂ k ∈ Finset.range (N + 1), B k) =
            MeasureTheory.cylinder (α := fun _ : DyadicTimeIndex a c => ℝ) J L :=
        fun N => exists_compact_cylinder_iInter_finset (Finset.range (N + 1)) I K hKcomp
      choose J L hLcomp hCeq using hCcompact
      have hCanti : Antitone fun N => MeasureTheory.cylinder
          (α := fun _ : DyadicTimeIndex a c => ℝ) (J N) (L N) := by
        intro m' n hmn
        dsimp only
        rw [← hCeq n, ← hCeq m']
        intro f hf
        simp only [Set.mem_iInter] at hf ⊢
        intro k hk
        exact hf k (Finset.mem_range.mpr
          (lt_of_lt_of_le (Finset.mem_range.mp hk) (Nat.succ_le_succ hmn)))
      have hexEmpty : ∃ N, (⋂ k ∈ Finset.range (N + 1), B k) = ∅ := by
        by_contra h
        push_neg at h
        have hCne : ∀ N, (⋂ k ∈ Finset.range (N + 1), B k).Nonempty :=
          fun N => h N
        have hfin : ∀ N, (⋂ k ≤ N, MeasureTheory.cylinder
            (α := fun _ : DyadicTimeIndex a c => ℝ) (J k) (L k)).Nonempty := by
          intro N
          obtain ⟨f, hf⟩ := hCne N
          refine ⟨f, ?_⟩
          refine Set.mem_iInter₂.mpr fun k hk => ?_
          rw [← hCeq k]
          refine Set.mem_iInter₂.mpr fun j hj => ?_
          exact (Set.mem_iInter₂.mp hf) j (Finset.mem_range.mpr
            (lt_of_lt_of_le (Finset.mem_range.mp hj) (Nat.succ_le_succ hk)))
        obtain ⟨f, hf⟩ := nonempty_iInter_of_compact_cylinder J L hLcomp hCanti hfin
        have hfB : ∀ k, f ∈ B k := by
          intro k
          have hfk : f ∈ MeasureTheory.cylinder (α := fun _ : DyadicTimeIndex a c => ℝ)
              (J k) (L k) := Set.mem_iInter.mp hf k
          rw [← hCeq k] at hfk
          exact (Set.mem_iInter₂.mp hfk) k (Finset.mem_range.mpr (Nat.lt_succ_self k))
        have hBsub : ∀ k, B k ⊆ s k := by
          intro k g hg
          rw [hEq k]
          rw [MeasureTheory.mem_cylinder] at hg ⊢
          exact hKS k hg
        have hfs : f ∈ ⋂ k, s k := Set.mem_iInter.mpr fun k => hBsub k (hfB k)
        rw [hinter] at hfs
        exact hfs
      obtain ⟨N, hNempty⟩ := hexEmpty
      have hNlt : m (s N) < ε := by
        have hcover : s N ⊆ ⋃ k ∈ Finset.range (N + 1), (s k \ B k) := by
          intro f hf
          by_cases hall : ∀ k ∈ Finset.range (N + 1), f ∈ B k
          · have hmem : f ∈ ⋂ k ∈ Finset.range (N + 1), B k :=
              Set.mem_iInter₂.mpr hall
            rw [hNempty] at hmem
            exact hmem.elim
          · push_neg at hall
            obtain ⟨k, hk, hfk⟩ := hall
            refine Set.mem_iUnion₂.mpr ⟨k, hk, ?_⟩
            refine ⟨?_, hfk⟩
            exact hanti (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) hf
        have hdiffmem : ∀ k ∈ Finset.range (N + 1),
            s k \ B k ∈ MeasureTheory.measurableCylinders
              (fun _ : DyadicTimeIndex a c => ℝ) :=
          fun k _ => MeasureTheory.diff_mem_measurableCylinders (hs k) (hBmem k)
        have hUnionMem : (⋃ k ∈ Finset.range (N + 1), s k \ B k) ∈
            MeasureTheory.measurableCylinders (fun _ : DyadicTimeIndex a c => ℝ) :=
          MeasureTheory.isSetRing_measurableCylinders.biUnion_mem _ hdiffmem
        have hle : m (s N) ≤ m (⋃ k ∈ Finset.range (N + 1), s k \ B k) :=
          dyadicProjContent_mono x a c ha hac (hs N) hUnionMem hcover
        have hsum : m (⋃ k ∈ Finset.range (N + 1), s k \ B k) ≤
            ∑ k ∈ Finset.range (N + 1), m (s k \ B k) :=
          MeasureTheory.addContent_biUnion_le
            (m := dyadicProjContent x a c ha hac)
            MeasureTheory.isSetRing_measurableCylinders hdiffmem
        have hsum_lt : (∑ k ∈ Finset.range (N + 1), m (s k \ B k)) <
            ∑ k ∈ Finset.range (N + 1), δ k :=
          ENNReal.sum_lt_sum_of_nonempty
            ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩ (fun k _ => hdiff k)
        calc m (s N)
            ≤ m (⋃ k ∈ Finset.range (N + 1), s k \ B k) := hle
          _ ≤ ∑ k ∈ Finset.range (N + 1), m (s k \ B k) := hsum
          _ < ∑ k ∈ Finset.range (N + 1), δ k := hsum_lt
          _ ≤ ∑' k, δ k := ENNReal.sum_le_tsum _
          _ < ε := hδsum
      exact Filter.eventually_atTop.mpr ⟨N, fun n hn => lt_of_le_of_lt (hmmono hn) hNlt⟩

/-- **σ-subadditivity of the dyadic cylinder content.** -/
theorem dyadicProjContent_isSigmaSubadditive (x a c : ℝ) (ha : 0 < a) (hac : a < c) :
    (dyadicProjContent x a c ha hac).IsSigmaSubadditive := by
  refine MeasureTheory.isSigmaSubadditive_of_addContent_iUnion_eq_tsum
    MeasureTheory.isSetRing_measurableCylinders (fun f hf hf_Union hf' => ?_)
  refine MeasureTheory.addContent_iUnion_eq_sum_of_tendsto_zero
    MeasureTheory.isSetRing_measurableCylinders (dyadicProjContent x a c ha hac)
    (fun s hs => dyadicProjContent_ne_top x a c ha hac hs) ?_ hf hf_Union hf'
  exact fun s hs hanti hinter =>
    dyadicProjContent_tendsto_zero x a c ha hac hs hanti hinter

/-- The Carathéodory measure on the dyadic path space associated to the cylinder content. -/
noncomputable def dyadicPathMeasure (x a c : ℝ) (ha : 0 < a) (hac : a < c) :
    Measure (DyadicTimeIndex a c → ℝ) :=
  (dyadicProjContent x a c ha hac).measure
    MeasureTheory.isSetSemiring_measurableCylinders
    MeasureTheory.generateFrom_measurableCylinders.ge
    (dyadicProjContent_isSigmaSubadditive x a c ha hac)

/-- The Carathéodory measure has the finite-subset dyadic family as its marginals. -/
theorem dyadicPathMeasure_isDyadicPathMeasure (x a c : ℝ) (ha : 0 < a) (hac : a < c) :
    IsDyadicPathMeasure x a c (dyadicPathMeasure x a c ha hac) := by
  intro I
  ext S hS
  rw [Measure.map_apply (Finset.measurable_restrict I) hS]
  change dyadicPathMeasure x a c ha hac
      (MeasureTheory.cylinder (α := fun _ : DyadicTimeIndex a c => ℝ) I S) = _
  rw [dyadicPathMeasure, MeasureTheory.AddContent.measure_eq
    (dyadicProjContent x a c ha hac)
    MeasureTheory.isSetSemiring_measurableCylinders
    MeasureTheory.generateFrom_measurableCylinders.symm
    (dyadicProjContent_isSigmaSubadditive x a c ha hac)
    (MeasureTheory.cylinder_mem_measurableCylinders I S hS)]
  exact dyadicProjContent_cylinder x a c ha hac I hS

/-- **Existence of a dyadic path measure.** -/
theorem dyadicPathMeasure_exists (x a c : ℝ) (ha : 0 < a) (hac : a < c) :
    ∃ μ : Measure (DyadicTimeIndex a c → ℝ), IsDyadicPathMeasure x a c μ :=
  ⟨dyadicPathMeasure x a c ha hac, dyadicPathMeasure_isDyadicPathMeasure x a c ha hac⟩

/-! ## Free continuum bridge measure on all positive times

The cylinder-content argument above only uses that the finite-subset measures form a projective
family of probability measures on finite products `J → ℝ`.  We record that argument for an
arbitrary index type, then apply it to the sorted bridge laws on finite sets of positive times.
-/

/-- **Continuity at the empty set for a projective family of finite products.**  A decreasing
    sequence of measurable cylinders with empty intersection has projective-family content
    tending to zero. -/
theorem projectiveFamilyContent_tendsto_zero {ι : Type*}
    {P : ∀ J : Finset ι, Measure (J → ℝ)}
    (hP : MeasureTheory.IsProjectiveMeasureFamily (α := fun _ : ι => ℝ) P)
    (hprob : ∀ J, IsProbabilityMeasure (P J))
    {s : ℕ → Set (ι → ℝ)}
    (hs : ∀ n, s n ∈ MeasureTheory.measurableCylinders (fun _ : ι => ℝ))
    (hanti : Antitone s) (hinter : (⋂ n, s n) = ∅) :
    Filter.Tendsto (fun n => MeasureTheory.projectiveFamilyContent hP (s n))
      Filter.atTop (𝓝 0) := by
  classical
  let m : Set (ι → ℝ) → ENNReal :=
    fun A => MeasureTheory.projectiveFamilyContent hP A
  have hmmono : Antitone fun n => m (s n) := by
    intro i j hij
    exact MeasureTheory.projectiveFamilyContent_mono hP (hs j) (hs i) (hanti hij)
  have hrepr : ∀ n, ∃ (I : Finset ι) (S : Set (I → ℝ)),
      MeasurableSet S ∧
        s n = MeasureTheory.cylinder (α := fun _ : ι => ℝ) I S :=
    fun n => (MeasureTheory.mem_measurableCylinders (s n)).1 (hs n)
  choose I S hS hEq using hrepr
  rw [tendsto_order]
  constructor
  · intro b hb
    exact (not_lt_of_ge (zero_le b) hb).elim
  · intro ε hε
    by_cases hz : ∃ N, m (s N) = 0
    · obtain ⟨N, hN⟩ := hz
      refine Filter.eventually_atTop.mpr ⟨N, fun n hn => ?_⟩
      have hle : m (s n) ≤ m (s N) := hmmono hn
      have h0 : m (s n) = 0 :=
        le_antisymm (by simpa [hN] using hle) (zero_le _)
      change m (s n) < ε
      rw [h0]
      exact hε
    · have hpos : ∀ n, m (s n) ≠ 0 := by
        intro n hn
        exact hz ⟨n, hn⟩
      obtain ⟨δ, hδpos, hδsum⟩ := ENNReal.exists_pos_sum_of_countable' hε.ne' ℕ
      have hKexists : ∀ n, ∃ K : Set (I n → ℝ), K ⊆ S n ∧ IsCompact K ∧
          P (I n) (S n \ K) < δ n := by
        intro n
        haveI : IsProbabilityMeasure (P (I n)) := hprob (I n)
        have hfin : P (I n) (S n) ≠ ⊤ :=
          measure_ne_top _ _
        exact (hS n).exists_isCompact_diff_lt hfin (ne_of_gt (hδpos n))
      choose K hKS hKcomp hKdiff using hKexists
      let B : ℕ → Set (ι → ℝ) := fun n =>
        MeasureTheory.cylinder (α := fun _ : ι => ℝ) (I n) (K n)
      have hKmeas : ∀ n, MeasurableSet (K n) :=
        fun n => (hKcomp n).isClosed.measurableSet
      have hBmem : ∀ n, B n ∈ MeasureTheory.measurableCylinders
          (fun _ : ι => ℝ) :=
        fun n => MeasureTheory.cylinder_mem_measurableCylinders
          (α := fun _ : ι => ℝ) (I n) (K n) (hKmeas n)
      have hdiff : ∀ n, m (s n \ B n) < δ n := by
        intro n
        have hdiffmeas : MeasurableSet (S n \ K n) := (hS n).diff (hKmeas n)
        have hset : s n \ B n = MeasureTheory.cylinder
            (α := fun _ : ι => ℝ) (I n) (S n \ K n) := by
          ext f
          simp [B, hEq n, MeasureTheory.mem_cylinder, Set.mem_diff]
        have heq : m (s n \ B n) =
            P (I n) (S n \ K n) := by
          change MeasureTheory.projectiveFamilyContent hP (s n \ B n) = _
          rw [hset, MeasureTheory.projectiveFamilyContent_cylinder hP hdiffmeas]
        rw [heq]
        exact hKdiff n
      have hCcompact : ∀ N, ∃ (J : Finset ι) (L : Set (J → ℝ)),
          IsCompact L ∧ (⋂ k ∈ Finset.range (N + 1), B k) =
            MeasureTheory.cylinder (α := fun _ : ι => ℝ) J L :=
        fun N => exists_compact_cylinder_iInter_finset (Finset.range (N + 1)) I K hKcomp
      choose J L hLcomp hCeq using hCcompact
      have hCanti : Antitone fun N => MeasureTheory.cylinder
          (α := fun _ : ι => ℝ) (J N) (L N) := by
        intro m' n hmn
        dsimp only
        rw [← hCeq n, ← hCeq m']
        intro f hf
        simp only [Set.mem_iInter] at hf ⊢
        intro k hk
        exact hf k (Finset.mem_range.mpr
          (lt_of_lt_of_le (Finset.mem_range.mp hk) (Nat.succ_le_succ hmn)))
      have hexEmpty : ∃ N, (⋂ k ∈ Finset.range (N + 1), B k) = ∅ := by
        by_contra h
        push_neg at h
        have hCne : ∀ N, (⋂ k ∈ Finset.range (N + 1), B k).Nonempty :=
          fun N => h N
        have hfin : ∀ N, (⋂ k ≤ N, MeasureTheory.cylinder
            (α := fun _ : ι => ℝ) (J k) (L k)).Nonempty := by
          intro N
          obtain ⟨f, hf⟩ := hCne N
          refine ⟨f, ?_⟩
          refine Set.mem_iInter₂.mpr fun k hk => ?_
          rw [← hCeq k]
          refine Set.mem_iInter₂.mpr fun j hj => ?_
          exact (Set.mem_iInter₂.mp hf) j (Finset.mem_range.mpr
            (lt_of_lt_of_le (Finset.mem_range.mp hj) (Nat.succ_le_succ hk)))
        obtain ⟨f, hf⟩ := nonempty_iInter_of_compact_cylinder J L hLcomp hCanti hfin
        have hfB : ∀ k, f ∈ B k := by
          intro k
          have hfk : f ∈ MeasureTheory.cylinder (α := fun _ : ι => ℝ)
              (J k) (L k) := Set.mem_iInter.mp hf k
          rw [← hCeq k] at hfk
          exact (Set.mem_iInter₂.mp hfk) k (Finset.mem_range.mpr (Nat.lt_succ_self k))
        have hBsub : ∀ k, B k ⊆ s k := by
          intro k g hg
          rw [hEq k]
          rw [MeasureTheory.mem_cylinder] at hg ⊢
          exact hKS k hg
        have hfs : f ∈ ⋂ k, s k := Set.mem_iInter.mpr fun k => hBsub k (hfB k)
        rw [hinter] at hfs
        exact hfs
      obtain ⟨N, hNempty⟩ := hexEmpty
      have hNlt : m (s N) < ε := by
        have hcover : s N ⊆ ⋃ k ∈ Finset.range (N + 1), (s k \ B k) := by
          intro f hf
          by_cases hall : ∀ k ∈ Finset.range (N + 1), f ∈ B k
          · have hmem : f ∈ ⋂ k ∈ Finset.range (N + 1), B k :=
              Set.mem_iInter₂.mpr hall
            rw [hNempty] at hmem
            exact hmem.elim
          · push_neg at hall
            obtain ⟨k, hk, hfk⟩ := hall
            refine Set.mem_iUnion₂.mpr ⟨k, hk, ?_⟩
            refine ⟨?_, hfk⟩
            exact hanti (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) hf
        have hdiffmem : ∀ k ∈ Finset.range (N + 1),
            s k \ B k ∈ MeasureTheory.measurableCylinders
              (fun _ : ι => ℝ) :=
          fun k _ => MeasureTheory.diff_mem_measurableCylinders (hs k) (hBmem k)
        have hUnionMem : (⋃ k ∈ Finset.range (N + 1), s k \ B k) ∈
            MeasureTheory.measurableCylinders (fun _ : ι => ℝ) :=
          MeasureTheory.isSetRing_measurableCylinders.biUnion_mem _ hdiffmem
        have hle : m (s N) ≤ m (⋃ k ∈ Finset.range (N + 1), s k \ B k) :=
          MeasureTheory.projectiveFamilyContent_mono hP (hs N) hUnionMem hcover
        have hsum : m (⋃ k ∈ Finset.range (N + 1), s k \ B k) ≤
            ∑ k ∈ Finset.range (N + 1), m (s k \ B k) :=
          MeasureTheory.addContent_biUnion_le
            (m := MeasureTheory.projectiveFamilyContent hP)
            MeasureTheory.isSetRing_measurableCylinders hdiffmem
        have hsum_lt : (∑ k ∈ Finset.range (N + 1), m (s k \ B k)) <
            ∑ k ∈ Finset.range (N + 1), δ k :=
          ENNReal.sum_lt_sum_of_nonempty
            ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩ (fun k _ => hdiff k)
        calc m (s N)
            ≤ m (⋃ k ∈ Finset.range (N + 1), s k \ B k) := hle
          _ ≤ ∑ k ∈ Finset.range (N + 1), m (s k \ B k) := hsum
          _ < ∑ k ∈ Finset.range (N + 1), δ k := hsum_lt
          _ ≤ ∑' k, δ k := ENNReal.sum_le_tsum _
          _ < ε := hδsum
      exact Filter.eventually_atTop.mpr ⟨N, fun n hn => lt_of_le_of_lt (hmmono hn) hNlt⟩

/-- **σ-subadditivity for a projective family of finite products.** -/
theorem projectiveFamilyContent_isSigmaSubadditive {ι : Type*}
    {P : ∀ J : Finset ι, Measure (J → ℝ)}
    (hP : MeasureTheory.IsProjectiveMeasureFamily (α := fun _ : ι => ℝ) P)
    (hprob : ∀ J, IsProbabilityMeasure (P J)) :
    (MeasureTheory.projectiveFamilyContent hP).IsSigmaSubadditive := by
  refine MeasureTheory.isSigmaSubadditive_of_addContent_iUnion_eq_tsum
    MeasureTheory.isSetRing_measurableCylinders (fun f hf hf_Union hf' => ?_)
  refine MeasureTheory.addContent_iUnion_eq_sum_of_tendsto_zero
    MeasureTheory.isSetRing_measurableCylinders
    (MeasureTheory.projectiveFamilyContent hP)
    (fun s hs => ?_) ?_ hf hf_Union hf'
  · obtain ⟨I, S, hS, rfl⟩ := (MeasureTheory.mem_measurableCylinders s).1 hs
    rw [MeasureTheory.projectiveFamilyContent_cylinder hP hS]
    haveI : IsProbabilityMeasure (P I) := hprob I
    exact (measure_lt_top (P I) S).ne
  · exact fun s hs hanti hinter =>
      projectiveFamilyContent_tendsto_zero hP hprob hs hanti hinter

/-- The Carathéodory measure associated to a projective family of finite-product probability
    measures. -/
noncomputable def projectiveFamilyMeasure {ι : Type*}
    {P : ∀ J : Finset ι, Measure (J → ℝ)}
    (hP : MeasureTheory.IsProjectiveMeasureFamily (α := fun _ : ι => ℝ) P)
    (hprob : ∀ J, IsProbabilityMeasure (P J)) :
    Measure (ι → ℝ) :=
  (MeasureTheory.projectiveFamilyContent hP).measure
    MeasureTheory.isSetSemiring_measurableCylinders
    MeasureTheory.generateFrom_measurableCylinders.ge
    (projectiveFamilyContent_isSigmaSubadditive hP hprob)

/-- The Carathéodory measure has the given projective family as its finite-set marginals. -/
theorem projectiveFamilyMeasure_isProjectiveLimit {ι : Type*}
    {P : ∀ J : Finset ι, Measure (J → ℝ)}
    (hP : MeasureTheory.IsProjectiveMeasureFamily (α := fun _ : ι => ℝ) P)
    (hprob : ∀ J, IsProbabilityMeasure (P J)) :
    MeasureTheory.IsProjectiveLimit (projectiveFamilyMeasure hP hprob) P := by
  intro I
  ext S hS
  rw [Measure.map_apply (Finset.measurable_restrict I) hS]
  change projectiveFamilyMeasure hP hprob
      (MeasureTheory.cylinder (α := fun _ : ι => ℝ) I S) = _
  rw [projectiveFamilyMeasure, MeasureTheory.AddContent.measure_eq
    (MeasureTheory.projectiveFamilyContent hP)
    MeasureTheory.isSetSemiring_measurableCylinders
    MeasureTheory.generateFrom_measurableCylinders.symm
    (projectiveFamilyContent_isSigmaSubadditive hP hprob)
    (MeasureTheory.cylinder_mem_measurableCylinders I S hS)]
  exact MeasureTheory.projectiveFamilyContent_cylinder hP hS

/-! ### Positive times

We now take the index type to be all positive times.  The finite-subset measure on a nonempty
finite set of positive times is the sorted continuum bridge law `contBridgeLaw`, reindexed to
the finite set; the empty set gets the unique probability measure on the empty product. -/

/-- The type of positive continuum times. -/
abbrev PositiveTime : Type := {s : ℝ // 0 < s}

/-- The continuum bridge measure on a finite subset of positive times. -/
noncomputable def positiveProjMeasure (x : ℝ) (J : Finset PositiveTime) :
    Measure (J → ℝ) :=
  if h : J.Nonempty then
    let n := J.card - 1
    have hcard : J.card = n + 1 := by
      dsimp [n]
      exact (Nat.sub_add_cancel (Nat.succ_le_of_lt (Finset.card_pos.mpr h))).symm
    let e := J.orderIsoOfFin hcard
    let t : Fin (n + 1) → ℝ := fun i => (J.orderEmbOfFin hcard i).val
    (contBridgeLaw x t).map (fun y : Fin (n + 1) → ℝ => fun j : J => y (e.symm j))
  else by
    have hJempty : J = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
    haveI : IsEmpty J := by
      refine ⟨fun j => ?_⟩
      have hj : j.val ∈ (∅ : Finset PositiveTime) := by
        simpa [hJempty] using j.2
      simpa using hj
    exact Measure.dirac (fun j : J => isEmptyElim j)

lemma positiveProjMeasure_isProbability (x : ℝ)
    (J : Finset PositiveTime) :
    IsProbabilityMeasure (positiveProjMeasure x J) := by
  by_cases h : J.Nonempty
  · rw [positiveProjMeasure, dif_pos h]
    let n := J.card - 1
    have hcard : J.card = n + 1 := by
      dsimp [n]
      exact (Nat.sub_add_cancel (Nat.succ_le_of_lt (Finset.card_pos.mpr h))).symm
    let e := J.orderIsoOfFin hcard
    let t : Fin (n + 1) → ℝ := fun i => (J.orderEmbOfFin hcard i).val
    have ht0 : 0 < t 0 := (J.orderEmbOfFin hcard 0).2
    have hmono : StrictMono t := (J.orderEmbOfFin hcard).strictMono
    haveI : IsProbabilityMeasure (contBridgeLaw x t) :=
      BookProof.PathMeasureContinuum.contBridgeLaw_isProbability x ht0 hmono
    have hmeas : Measurable
        (fun y : Fin (n + 1) → ℝ => fun j : J => y (e.symm j)) :=
      measurable_pi_lambda _ (fun j => measurable_pi_apply (e.symm j))
    exact Measure.isProbabilityMeasure_map hmeas.aemeasurable
  · rw [positiveProjMeasure, dif_neg h]
    infer_instance

/-- **Projective family of finite-subset positive-time bridge measures.**  For finite sets
    `J ⊆ I` of positive times, the restriction of `positiveProjMeasure x I` to the
    `J`-coordinates is `positiveProjMeasure x J`. -/
theorem positiveProjMeasure_projective (x : ℝ) :
    MeasureTheory.IsProjectiveMeasureFamily (α := fun _ => ℝ) (positiveProjMeasure x) := by
  intro I J hJI
  by_cases hI : I.Nonempty
  · by_cases hJ : J.Nonempty
    · let m := J.card - 1
      let n := I.card - 1
      have hJcard : J.card = m + 1 := by
        dsimp [m]
        exact (Nat.sub_add_cancel (Nat.succ_le_of_lt (Finset.card_pos.mpr hJ))).symm
      have hIcard : I.card = n + 1 := by
        dsimp [n]
        exact (Nat.sub_add_cancel (Nat.succ_le_of_lt (Finset.card_pos.mpr hI))).symm
      let eJ := J.orderIsoOfFin hJcard
      let eI := I.orderIsoOfFin hIcard
      let tJ : Fin (m + 1) → ℝ := fun i => (J.orderEmbOfFin hJcard i).val
      let tI : Fin (n + 1) → ℝ := fun i => (I.orderEmbOfFin hIcard i).val
      let f : Fin (m + 1) → Fin (n + 1) :=
        fun k => eI.symm ⟨J.orderEmbOfFin hJcard k,
          hJI (Finset.orderEmbOfFin_mem J hJcard k)⟩
      have htI0 : 0 < tI 0 := (I.orderEmbOfFin hIcard 0).2
      have htImono : StrictMono tI := (I.orderEmbOfFin hIcard).strictMono
      have hfmono : StrictMono f := by
        intro i j hij
        have hstep : (⟨J.orderEmbOfFin hJcard i,
            hJI (Finset.orderEmbOfFin_mem J hJcard i)⟩ : I) <
            ⟨J.orderEmbOfFin hJcard j,
              hJI (Finset.orderEmbOfFin_mem J hJcard j)⟩ := by
          show (J.orderEmbOfFin hJcard i).val < (J.orderEmbOfFin hJcard j).val
          exact (J.orderEmbOfFin hJcard).strictMono hij
        exact eI.symm.strictMono hstep
      have htf : ∀ k, tI (f k) = tJ k := by
        intro k
        dsimp [tI, tJ, f, eI]
        have h := congrArg (fun v : PositiveTime => v.val)
          (orderEmbOfFin_orderIsoOfFin_symm I hIcard
            ⟨J.orderEmbOfFin hJcard k,
              hJI (Finset.orderEmbOfFin_mem J hJcard k)⟩)
        simpa [eI] using h
      have hmarg : (contBridgeLaw x tI).map
          (fun y : Fin (n + 1) → ℝ => fun k : Fin (m + 1) => y (f k)) =
          contBridgeLaw x tJ := by
        have h := contBridgeLaw_marginal_embed (x := x) (n := n) (m := m)
          tI htI0 htImono f hfmono
        rw [h]
        congr 1
        funext k
        exact htf k
      have hmeasI : Measurable
          (fun y : Fin (n + 1) → ℝ => fun j : I => y (eI.symm j)) := by
        exact measurable_pi_lambda
          (fun y : Fin (n + 1) → ℝ => fun j : I => y (eI.symm j))
          (fun j => measurable_pi_apply (eI.symm j))
      have hmeasJ : Measurable
          (fun y : Fin (m + 1) → ℝ => fun j : J => y (eJ.symm j)) := by
        exact measurable_pi_lambda
          (fun y : Fin (m + 1) → ℝ => fun j : J => y (eJ.symm j))
          (fun j => measurable_pi_apply (eJ.symm j))
      have hmeasR : Measurable ((Finset.restrict₂ (π := fun _ => ℝ) hJI) : (I → ℝ) → (J → ℝ)) := by
        exact measurable_pi_lambda
          ((Finset.restrict₂ (π := fun _ => ℝ) hJI) : (I → ℝ) → (J → ℝ))
          (fun j => measurable_pi_apply _)
      have hmeasF : Measurable
          (fun y : Fin (n + 1) → ℝ => fun k : Fin (m + 1) => y (f k)) := by
        exact measurable_pi_lambda
          (fun y : Fin (n + 1) → ℝ => fun k : Fin (m + 1) => y (f k))
          (fun k => measurable_pi_apply (f k))
      have hcomp :
          ((Finset.restrict₂ (π := fun _ => ℝ) hJI) ∘
              (fun y : Fin (n + 1) → ℝ => fun j : I => y (eI.symm j))) =
            ((fun z : Fin (m + 1) → ℝ => fun j : J => z (eJ.symm j)) ∘
              (fun y : Fin (n + 1) → ℝ => fun k : Fin (m + 1) => y (f k))) := by
        funext y j
        apply congrArg y
        simp only [Function.comp_apply, f]
        have hsub : (⟨J.orderEmbOfFin hJcard (eJ.symm j),
            hJI (Finset.orderEmbOfFin_mem J hJcard (eJ.symm j))⟩ : I) =
            ⟨j.val, hJI j.2⟩ := by
          apply Subtype.ext
          exact orderEmbOfFin_orderIsoOfFin_symm J hJcard j
        rw [hsub]
      rw [positiveProjMeasure, dif_pos hJ, positiveProjMeasure, dif_pos hI]
      change (contBridgeLaw x tJ).map
          (fun y : Fin (m + 1) → ℝ => fun j : J => y (eJ.symm j)) =
        ((contBridgeLaw x tI).map
          (fun y : Fin (n + 1) → ℝ => fun j : I => y (eI.symm j))).map
            ((Finset.restrict₂ (π := fun _ => ℝ) hJI))
      rw [Measure.map_map hmeasR hmeasI]
      rw [hcomp]
      rw [← Measure.map_map hmeasJ hmeasF]
      rw [hmarg]
    · -- `J` is empty, so its product is a singleton; every probability measure agrees.
      have hJempty : J = ∅ := Finset.not_nonempty_iff_eq_empty.mp hJ
      haveI : IsEmpty J := by
        refine ⟨fun j => ?_⟩
        have hj : j.val ∈ (∅ : Finset PositiveTime) := by
          simpa [hJempty] using j.2
        simpa using hj
      haveI : Subsingleton (J → ℝ) := by infer_instance
      haveI : Nonempty (J → ℝ) := ⟨fun j => isEmptyElim j⟩
      rw [positiveProjMeasure, dif_neg hJ]
      let μI : Measure (J → ℝ) :=
        (positiveProjMeasure x I).map
          ((Finset.restrict₂ (π := fun _ => ℝ) hJI) : (I → ℝ) → (J → ℝ))
      haveI hμIprob : IsProbabilityMeasure μI := by
        have hprob := positiveProjMeasure_isProbability x I
        have hmeas : Measurable ((Finset.restrict₂ (π := fun _ => ℝ) hJI) : (I → ℝ) → (J → ℝ)) := by
          exact measurable_pi_lambda
            ((Finset.restrict₂ (π := fun _ => ℝ) hJI) : (I → ℝ) → (J → ℝ))
            (fun j => measurable_pi_apply _)
        exact Measure.isProbabilityMeasure_map hmeas.aemeasurable
      exact (measure_eq_dirac_of_subsingleton μI (fun j : J => isEmptyElim j)).symm
  · -- `I` is empty then `J` is empty too; both sides are the unique probability measure.
    have hIempty : I = ∅ := Finset.not_nonempty_iff_eq_empty.mp hI
    have hJempty : J = ∅ := by
      ext t
      constructor
      · intro ht
        have hmemI : t ∈ I := hJI ht
        simpa [hIempty] using hmemI
      · intro ht
        simp at ht
    haveI : IsEmpty I := by
      refine ⟨fun j => ?_⟩
      have hj : j.val ∈ (∅ : Finset PositiveTime) := by
        simpa [hIempty] using j.2
      simpa using hj
    haveI : IsEmpty J := by
      refine ⟨fun j => ?_⟩
      have hj : j.val ∈ (∅ : Finset PositiveTime) := by
        simpa [hJempty] using j.2
      simpa using hj
    have hJ : ¬ J.Nonempty := by
      rw [hJempty]
      simp
    rw [positiveProjMeasure, dif_neg hJ, positiveProjMeasure, dif_neg hI]
    haveI : Subsingleton (J → ℝ) := by infer_instance
    haveI : Nonempty (J → ℝ) := ⟨fun j => isEmptyElim j⟩
    let μI : Measure (J → ℝ) :=
      (Measure.dirac (fun j : I => isEmptyElim j)).map
        ((Finset.restrict₂ (π := fun _ => ℝ) hJI) : (I → ℝ) → (J → ℝ))
    haveI hprob : IsProbabilityMeasure μI := by
      have hmeas : Measurable ((Finset.restrict₂ (π := fun _ => ℝ) hJI) : (I → ℝ) → (J → ℝ)) := by
        exact measurable_pi_lambda
          ((Finset.restrict₂ (π := fun _ => ℝ) hJI) : (I → ℝ) → (J → ℝ))
          (fun j => measurable_pi_apply _)
      exact Measure.isProbabilityMeasure_map hmeas.aemeasurable
    exact (measure_eq_dirac_of_subsingleton μI (fun j : J => isEmptyElim j)).symm

/-- The additive content on measurable cylinders generated by the positive-time bridge
    projective family. -/
noncomputable def positiveProjContent (x : ℝ) :
    MeasureTheory.AddContent (G := ENNReal)
      (MeasureTheory.measurableCylinders (fun _ : PositiveTime => ℝ)) :=
  MeasureTheory.projectiveFamilyContent (positiveProjMeasure_projective x)

/-- **Free continuum bridge measure on all positive times.**  Carathéodory extension of the
    sorted continuum bridge laws on finite sets of positive times. -/
noncomputable def positivePathMeasure (x : ℝ) : Measure (PositiveTime → ℝ) :=
  projectiveFamilyMeasure (positiveProjMeasure_projective x)
    (positiveProjMeasure_isProbability x)

/-- The positive-time path measure has every finite-subset positive-time bridge measure as
    its marginal. -/
theorem positivePathMeasure_isProjectiveLimit (x : ℝ) :
    MeasureTheory.IsProjectiveLimit (positivePathMeasure x) (positiveProjMeasure x) :=
  projectiveFamilyMeasure_isProjectiveLimit (positiveProjMeasure_projective x)
    (positiveProjMeasure_isProbability x)

/-- The positive-time path measure is a probability measure. -/
theorem positivePathMeasure_isProbability (x : ℝ) :
    IsProbabilityMeasure (positivePathMeasure x) := by
  haveI : ∀ J : Finset PositiveTime, IsProbabilityMeasure (positiveProjMeasure x J) :=
    fun J => positiveProjMeasure_isProbability x J
  exact MeasureTheory.IsProjectiveLimit.isProbabilityMeasure
    (positivePathMeasure_isProjectiveLimit x)

/-- The positive-time path measure of a cylinder is the positive-time bridge measure of its
    finite support. -/
theorem positivePathMeasure_cylinder (x : ℝ) (I : Finset PositiveTime)
    {S : Set (I → ℝ)} (hS : MeasurableSet S) :
    positivePathMeasure x (MeasureTheory.cylinder (α := fun _ : PositiveTime => ℝ) I S) =
      positiveProjMeasure x I S :=
  MeasureTheory.IsProjectiveLimit.measure_cylinder
    (positivePathMeasure_isProjectiveLimit x) I hS

/-- Two measures on the positive-time path space with the same finite-subset bridge marginals
    are equal. -/
theorem positivePathMeasure_unique (x : ℝ) {μ ν : Measure (PositiveTime → ℝ)}
    (hμ : MeasureTheory.IsProjectiveLimit μ (positiveProjMeasure x))
    (hν : MeasureTheory.IsProjectiveLimit ν (positiveProjMeasure x)) : μ = ν := by
  haveI : ∀ J : Finset PositiveTime, IsProbabilityMeasure (positiveProjMeasure x J) :=
    fun J => positiveProjMeasure_isProbability x J
  exact MeasureTheory.IsProjectiveLimit.unique hμ hν

/-- **Existence and uniqueness of the free continuum bridge measure on all positive times.** -/
theorem positivePathMeasure_exists (x : ℝ) :
    ∃ μ : Measure (PositiveTime → ℝ),
      MeasureTheory.IsProjectiveLimit μ (positiveProjMeasure x) :=
  ⟨positivePathMeasure x, positivePathMeasure_isProjectiveLimit x⟩

end BookProof.PathMeasureDyadic
