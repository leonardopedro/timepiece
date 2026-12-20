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

end BookProof.PathMeasureDyadic
