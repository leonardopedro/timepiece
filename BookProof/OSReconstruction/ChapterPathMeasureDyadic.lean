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

end BookProof.PathMeasureDyadic
