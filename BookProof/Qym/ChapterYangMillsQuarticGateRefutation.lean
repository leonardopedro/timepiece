/-
# The commutator gate **fails** for `ymHermCol`

`BookProof.FockWeightedSchur.WCommBound (ymW e) (ymHermCol e fabc) B` is the weighted commutator
bound that the essential-self-adjointness route consumes.  It asks for a *uniform* `B` with

  `Σ j ∈ support, ‖col k j‖ * |w j ^ 2 - w k ^ 2| / (w k * w j) ≤ B`  for every column `k`,

where `w = ymW e` is the degree weight `w k = ((deg (e k) : ℝ) + 1) ^ 2`.

This module settles the gate: it is **false** whenever the structure constants are not symmetric
in their last two colour slots, so no `B` can be supplied.

## The obstruction: one quartic-row entry

The exact quartic column entry of `ChapterYangMillsQuarticEntry.ymHermCol_entry_quartic` is turned
into a lower bound at the *probe column*

  `k m := e.symm (m · e_{A(0,b₀)} + m · e_{A(1,c₀)})`,

whose row `j m := e.symm (e (k m) + twoTwoAt 0 1 b₀ c₀)` is four degrees higher.  There

* `ymHermCol_entry_probe` — the entry is exactly `½ (Σ_a (f_ab₀c₀ - f_ac₀b₀)²) (m+1)(m+2)`;
* `probe_entry_norm_ge` — hence `‖entry‖ ≥ ½ c (m+1)²` with `c := (f_ab₀c₀ - f_ac₀b₀)²`;
* `probe_weight_factor_ge` — while the gate's weight factor is `≥ 1/(2m)`, because the degree gap
  is exactly four and `w` is quadratic in the degree.

The product grows like `½ c (m+1)² / (2m) ≥ c m / 4`, hence

* `exists_probe_entry_gt` — for every `B` some single weighted entry exceeds `B`;
* `not_wCommBound_ymHermCol` — **the gate fails**: `¬ WCommBound (ymW e) (ymHermCol e fabc) B`.

## What this does and does not say

* It does **not** contradict `ymHermCol_row_col_gates`: the *row* and *column* gates hold.  Only the
  doubly weighted commutator gate fails, and it fails for the reason the corpus flagged long ago:
  the weights `w = deg²` are too aggressive against a quartic perturbation of the symbol.
* It refutes the gate only when some `f_abc ≠ f_acb`.  For structure constants symmetric in the
  last two slots (in particular the abelian case `fabc = 0`) this argument gives no obstruction and
  the gate remains open here; nothing in this module is `sorry`-free-by-omission — the symmetric
  case is simply not addressed.
* The essential-self-adjointness theorem that takes `WCommBound` as a hypothesis is therefore
  vacuous on asymmetric structure constants; it is not refuted, because its hypothesis is.
-/

import BookProof.Qym.ChapterYangMillsQuarticEntry
import BookProof.Qym.ChapterYangMillsWeightedGates
import BookProof.Toolbox.ChapterFockWeightedGateSharpness

namespace BookProof.YangMillsQuarticGate

open MvPolynomial BookProof.HermiteCore BookProof.HermiteProductCore
open BookProof.HermiteProductBasis BookProof.HermiteMvEntries BookProof.HermiteMvMatrixElement
open BookProof.HermiteBand BookProof.HermiteBandHigher BookProof.YangMillsHermite
open BookProof.YangMillsQuartic BookProof.YangMillsBandBounds BookProof.YangMillsAbelianEsa
open BookProof.QuadFockEsa BookProof.HermiteQuartic
open BookProof.FockWeightedSchur BookProof.YangMillsWeightedGates
open BookProof.FockWeightedGateSharpness
open BookProof.YangMillsQuarticEntry

noncomputable section

/-- The probe column: `m` quanta on slot `0`'s colour `b₀` and on slot `1`'s colour `c₀`. -/
def probeIndex (b₀ c₀ : Fin 8) (m : ℕ) : Fin 99 →₀ ℕ :=
  Finsupp.single (idxA 0 b₀) m + Finsupp.single (idxA 1 c₀) m

theorem probeIndex_degree (b₀ c₀ : Fin 8) (m : ℕ) :
    (probeIndex b₀ c₀ m).degree = m + m := by
  rw [probeIndex, map_add, Finsupp.degree_single, Finsupp.degree_single]

theorem probeIndex_left (b₀ c₀ : Fin 8) (m : ℕ) :
    probeIndex b₀ c₀ m (idxA 0 b₀) = m := by
  rw [probeIndex, Finsupp.add_apply, Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne (idxA_ne_of_ne (by decide) b₀ c₀), add_zero]

theorem probeIndex_right (b₀ c₀ : Fin 8) (m : ℕ) :
    probeIndex b₀ c₀ m (idxA 1 c₀) = m := by
  rw [probeIndex, Finsupp.add_apply, Finsupp.single_eq_of_ne
      (Ne.symm (idxA_ne_of_ne (by decide) b₀ c₀)), Finsupp.single_eq_same, zero_add]

/-- The antisymmetric square summed over the colour `a`. -/
def quarticSum (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) (b₀ c₀ : Fin 8) : ℝ :=
  ∑ a : Fin 8, (fabc a b₀ c₀ - fabc a c₀ b₀) ^ 2

theorem quarticSum_nonneg (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) (b₀ c₀ : Fin 8) :
    0 ≤ quarticSum fabc b₀ c₀ :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem term_le_quarticSum (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) (a₀ : Fin 8) (b₀ c₀ : Fin 8) :
    (fabc a₀ b₀ c₀ - fabc a₀ c₀ b₀) ^ 2 ≤ quarticSum fabc b₀ c₀ :=
  Finset.single_le_sum (f := fun a => (fabc a b₀ c₀ - fabc a c₀ b₀) ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ a₀)

theorem quarticSum_pos (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) {a₀ : Fin 8} {b₀ c₀ : Fin 8}
    (h : fabc a₀ b₀ c₀ ≠ fabc a₀ c₀ b₀) : 0 < quarticSum fabc b₀ c₀ := by
  have hsq : 0 < (fabc a₀ b₀ c₀ - fabc a₀ c₀ b₀) ^ 2 :=
    sq_pos_of_ne_zero (sub_ne_zero.mpr h)
  exact lt_of_lt_of_le hsq (term_le_quarticSum fabc a₀ b₀ c₀)

/-- **Symmetric structure constants make the probe sum vanish.**  If `fabc` is symmetric in its last
two colour slots, every term of `quarticSum` is `(x - x)² = 0`, so the probe entry below is zero and
the refutation's hypothesis `quarticSum ≠ 0` fails: the gate is not refuted for such constants. -/
theorem quarticSum_eq_zero_of_symm (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ)
    (hsymm : ∀ a b c : Fin 8, fabc a b c = fabc a c b) (b₀ c₀ : Fin 8) :
    quarticSum fabc b₀ c₀ = 0 :=
  Finset.sum_eq_zero fun a _ => by rw [hsymm a b₀ c₀, sub_self]; simp

theorem twoTwoAt_degree (j k : Fin 3) (b c : Fin 8) : (twoTwoAt j k b c).degree = 4 := by
  rw [twoTwoAt, map_add, map_add, Finsupp.degree_single]
  norm_num

theorem ymW_probe (e : ℕ ≃ (Fin 99 →₀ ℕ)) (b₀ c₀ : Fin 8) (m : ℕ) :
    ymW e (e.symm (probeIndex b₀ c₀ m)) = (((m : ℝ) + (m : ℝ)) + 1) ^ 2 := by
  rw [ymW, Equiv.apply_symm_apply, probeIndex_degree]
  push_cast
  ring

theorem ymW_probe_row (e : ℕ ≃ (Fin 99 →₀ ℕ)) (b₀ c₀ : Fin 8) (m : ℕ) :
    ymW e (e.symm (probeIndex b₀ c₀ m + twoTwoAt 0 1 b₀ c₀))
      = (((m : ℝ) + (m : ℝ)) + 4 + 1) ^ 2 := by
  rw [ymW, Equiv.apply_symm_apply, map_add, probeIndex_degree, twoTwoAt_degree]
  push_cast
  ring

/-- **The exact quartic entry at the probe column.**  It is a non-negative real number, one half of
`Σ_a (f_ab₀c₀ - f_ac₀b₀)²` times `(m+1)(m+2)`. -/
theorem ymHermCol_entry_probe (e : ℕ ≃ (Fin 99 →₀ ℕ)) (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ)
    (b₀ c₀ : Fin 8) (m : ℕ) :
    ymHermCol e fabc (e.symm (probeIndex b₀ c₀ m))
        (e.symm (probeIndex b₀ c₀ m + twoTwoAt 0 1 b₀ c₀))
      = (((1 / 2 : ℝ) * quarticSum fabc b₀ c₀ * (((m : ℝ) + 1) * ((m : ℝ) + 2)) : ℝ) : ℂ) := by
  have h := ymHermCol_entry_quartic e fabc (p := 0) (q := 1) (by decide) b₀ c₀
    (e.symm (probeIndex b₀ c₀ m))
  rw [Equiv.apply_symm_apply, probeIndex_left, probeIndex_right] at h
  rw [h]
  have hs : Real.sqrt (((m : ℝ) + 1) * ((m : ℝ) + 2))
      * Real.sqrt (((m : ℝ) + 1) * ((m : ℝ) + 2)) = ((m : ℝ) + 1) * ((m : ℝ) + 2) :=
    Real.mul_self_sqrt (by positivity)
  simp only [hs]
  have hterm : ∀ a : Fin 8, (((fabc a b₀ c₀ : ℝ) : ℂ) - ((fabc a c₀ b₀ : ℝ) : ℂ)) ^ 2 *
        ((((m : ℝ) + 1) * ((m : ℝ) + 2) : ℝ) : ℂ)
        = (((fabc a b₀ c₀ - fabc a c₀ b₀) ^ 2 * (((m : ℝ) + 1) * ((m : ℝ) + 2)) : ℝ) : ℂ) := by
    intro a
    push_cast
    ring
  have hsum : (∑ a : Fin 8, (((fabc a b₀ c₀ : ℝ) : ℂ) - ((fabc a c₀ b₀ : ℝ) : ℂ)) ^ 2 *
        ((((m : ℝ) + 1) * ((m : ℝ) + 2) : ℝ) : ℂ))
      = ((∑ a : Fin 8,
          (fabc a b₀ c₀ - fabc a c₀ b₀) ^ 2 * (((m : ℝ) + 1) * ((m : ℝ) + 2)) : ℝ) : ℂ) := by
    simp only [hterm, ← Complex.ofReal_sum]
  rw [hsum, ← Complex.ofReal_mul]
  congr 1
  rw [quarticSum, ← Finset.sum_mul]
  ring

theorem ymHermCol_entry_probe_eq_zero_of_symm (e : ℕ ≃ (Fin 99 →₀ ℕ))
    (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ)
    (hsymm : ∀ a b c : Fin 8, fabc a b c = fabc a c b) (b₀ c₀ : Fin 8) (m : ℕ) :
    ymHermCol e fabc (e.symm (probeIndex b₀ c₀ m))
        (e.symm (probeIndex b₀ c₀ m + twoTwoAt 0 1 b₀ c₀)) = 0 := by
  rw [ymHermCol_entry_probe, quarticSum_eq_zero_of_symm fabc hsymm]
  norm_num

theorem probe_value_pos (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) {a₀ : Fin 8} {b₀ c₀ : Fin 8}
    (h : fabc a₀ b₀ c₀ ≠ fabc a₀ c₀ b₀) (m : ℕ) :
    0 < (1 / 2 : ℝ) * quarticSum fabc b₀ c₀ * (((m : ℝ) + 1) * ((m : ℝ) + 2)) := by
  have hq := quarticSum_pos fabc h
  have h1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have h2 : (0 : ℝ) < (m : ℝ) + 2 := by positivity
  exact mul_pos (mul_pos (by norm_num) hq) (mul_pos h1 h2)

theorem probe_entry_ne_zero (e : ℕ ≃ (Fin 99 →₀ ℕ)) (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ)
    {a₀ : Fin 8} {b₀ c₀ : Fin 8} (h : fabc a₀ b₀ c₀ ≠ fabc a₀ c₀ b₀) (m : ℕ) :
    ymHermCol e fabc (e.symm (probeIndex b₀ c₀ m))
        (e.symm (probeIndex b₀ c₀ m + twoTwoAt 0 1 b₀ c₀)) ≠ 0 := by
  rw [ymHermCol_entry_probe]
  exact Complex.ofReal_ne_zero.mpr (ne_of_gt (probe_value_pos fabc h m))

/-- The probe row really occurs in the column, so the gate's sum has a term there. -/
theorem probe_entry_mem_support (e : ℕ ≃ (Fin 99 →₀ ℕ)) (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ)
    {a₀ : Fin 8} {b₀ c₀ : Fin 8} (h : fabc a₀ b₀ c₀ ≠ fabc a₀ c₀ b₀) (m : ℕ) :
    (e.symm (probeIndex b₀ c₀ m + twoTwoAt 0 1 b₀ c₀))
      ∈ (ymHermCol e fabc (e.symm (probeIndex b₀ c₀ m))).support :=
  Finsupp.mem_support_iff.mpr (probe_entry_ne_zero e fabc h m)

/-- **The lower bound on the entry.**  The exact value gives `‖entry‖ ≥ ½ c (m+1)²`, where `c`
is the single antisymmetric square at the chosen colours. -/
theorem probe_entry_norm_ge (e : ℕ ≃ (Fin 99 →₀ ℕ)) (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ)
    {a₀ : Fin 8} {b₀ c₀ : Fin 8} (h : fabc a₀ b₀ c₀ ≠ fabc a₀ c₀ b₀) (m : ℕ) :
    (1 / 2 : ℝ) * (fabc a₀ b₀ c₀ - fabc a₀ c₀ b₀) ^ 2 * (((m : ℝ) + 1) ^ 2)
      ≤ ‖ymHermCol e fabc (e.symm (probeIndex b₀ c₀ m))
          (e.symm (probeIndex b₀ c₀ m + twoTwoAt 0 1 b₀ c₀))‖ := by
  rw [ymHermCol_entry_probe, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (probe_value_pos fabc h m)]
  have hq := term_le_quarticSum fabc a₀ b₀ c₀
  have h1 : (0 : ℝ) ≤ (m : ℝ) + 1 := by positivity
  have hw : ((m : ℝ) + 1) ^ 2 ≤ ((m : ℝ) + 1) * ((m : ℝ) + 2) := by nlinarith
  have hc : (0 : ℝ) ≤ (fabc a₀ b₀ c₀ - fabc a₀ c₀ b₀) ^ 2 := sq_nonneg _
  nlinarith [hq, hw, h1, hc]

/-- The gate's weight factor at the probe column: with `A = 2m+1` for the column and `B = A + 4` for
the row (the quartic monomial raises the degree by exactly four). -/
theorem probe_weight_factor (e : ℕ ≃ (Fin 99 →₀ ℕ)) (b₀ c₀ : Fin 8) (m : ℕ) :
    |ymW e (e.symm (probeIndex b₀ c₀ m + twoTwoAt 0 1 b₀ c₀)) ^ 2
        - ymW e (e.symm (probeIndex b₀ c₀ m)) ^ 2|
      / (ymW e (e.symm (probeIndex b₀ c₀ m))
          * ymW e (e.symm (probeIndex b₀ c₀ m + twoTwoAt 0 1 b₀ c₀)))
      = ((((m : ℝ) + (m : ℝ)) + 4 + 1) ^ 4 - (((m : ℝ) + (m : ℝ)) + 1) ^ 4)
        / ((((m : ℝ) + (m : ℝ)) + 1) ^ 2 * ((((m : ℝ) + (m : ℝ)) + 4 + 1) ^ 2)) := by
  rw [ymW_probe, ymW_probe_row]
  set A : ℝ := (m : ℝ) + (m : ℝ) + 1 with hA
  set B : ℝ := (m : ℝ) + (m : ℝ) + 4 + 1 with hB
  have hA0 : 0 < A := by rw [hA]; positivity
  have hAB : A < B := by rw [hA, hB]; linarith
  have hpos : 0 < B - A := by linarith
  have hAB2 : A ^ 2 < B ^ 2 := by nlinarith [mul_pos hpos (show 0 < B + A by linarith)]
  have h4 : A ^ 2 * A ^ 2 < B ^ 2 * B ^ 2 :=
    mul_lt_mul'' hAB2 hAB2 (sq_nonneg A) (sq_nonneg A)
  have hpos4 : 0 < (B ^ 2) ^ 2 - (A ^ 2) ^ 2 := by
    have h := h4
    ring_nf at h ⊢
    linarith
  rw [abs_of_pos hpos4]
  congr 1
  ring

/-- **The weight factor decays only like `1/m`.**  The degree gap is four, so the numerator of the
factor is `((2m+5)^4 - (2m+1)^4) ≈ 16 m · (2m+1)^2 · 16`, while the denominator is quadratic in each
weight. -/
theorem probe_weight_factor_ge (m : ℕ) (hm : 1 ≤ m) :
    (1 : ℝ) / (2 * (m : ℝ))
      ≤ ((((m : ℝ) + (m : ℝ)) + 4 + 1) ^ 4 - (((m : ℝ) + (m : ℝ)) + 1) ^ 4)
        / ((((m : ℝ) + (m : ℝ)) + 1) ^ 2 * ((((m : ℝ) + (m : ℝ)) + 4 + 1) ^ 2)) := by
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < (m : ℝ) := by linarith
  have hden : (0 : ℝ) < (((m : ℝ) + (m : ℝ)) + 1) ^ 2
      * ((((m : ℝ) + (m : ℝ)) + 4 + 1) ^ 2) := by positivity
  rw [div_le_div_iff₀ (by positivity) hden]
  nlinarith [sq_nonneg ((m : ℝ) - 1), sq_nonneg ((m : ℝ) ^ 2 - 1), sq_nonneg ((m : ℝ) - 2),
    mul_nonneg hm0.le (sub_nonneg.mpr hm1), mul_nonneg (sq_nonneg ((m : ℝ) - 1)) hm0.le]

/-- **The probe entry beats any bound.**  A single weighted entry of `ymHermCol` exceeds `B`
whenever the structure constants are not symmetric in their last two colour slots. -/
theorem exists_probe_entry_gt (e : ℕ ≃ (Fin 99 →₀ ℕ)) (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ)
    {a₀ : Fin 8} {b₀ c₀ : Fin 8} (h : fabc a₀ b₀ c₀ ≠ fabc a₀ c₀ b₀) (B : ℝ) :
    ∃ k j : ℕ, j ∈ (ymHermCol e fabc k).support ∧
      B < ‖(ymHermCol e fabc k) j‖ * |ymW e j ^ 2 - ymW e k ^ 2| / (ymW e k * ymW e j) := by
  set c : ℝ := (fabc a₀ b₀ c₀ - fabc a₀ c₀ b₀) ^ 2 with hcdef
  have hcpos : 0 < c := by rw [hcdef]; exact sq_pos_of_ne_zero (sub_ne_zero.mpr h)
  obtain ⟨m, hm⟩ := exists_nat_gt (max 1 (4 * B / c))
  have hm1 : 1 ≤ m := by
    have h1 : (1 : ℝ) ≤ (m : ℝ) := le_of_lt (lt_of_le_of_lt (le_max_left _ _) hm)
    exact_mod_cast h1
  have hmB : B < c * (m : ℝ) / 4 := by
    have h4 : 4 * B / c < (m : ℝ) := lt_of_le_of_lt (le_max_right _ _) hm
    rw [div_lt_iff₀ hcpos] at h4
    nlinarith
  refine ⟨e.symm (probeIndex b₀ c₀ m), e.symm (probeIndex b₀ c₀ m + twoTwoAt 0 1 b₀ c₀),
    probe_entry_mem_support e fabc h m, ?_⟩
  have hnorm := probe_entry_norm_ge (e := e) fabc (a₀ := a₀) h m
  have hfac := probe_weight_factor_ge m hm1
  have hsmall : (0 : ℝ) ≤ (1 : ℝ) / (2 * (m : ℝ)) := by positivity
  have hhalf : (0 : ℝ) ≤ (1 / 2 : ℝ) * c * (((m : ℝ) + 1) ^ 2) := by positivity
  have hnorm' : (1 / 2 : ℝ) * c * (((m : ℝ) + 1) ^ 2)
      ≤ ‖ymHermCol e fabc (e.symm (probeIndex b₀ c₀ m))
          (e.symm (probeIndex b₀ c₀ m + twoTwoAt 0 1 b₀ c₀))‖ := by
    rw [hcdef]
    exact hnorm
  have hstep : c * (m : ℝ) / 4
      ≤ ‖ymHermCol e fabc (e.symm (probeIndex b₀ c₀ m))
          (e.symm (probeIndex b₀ c₀ m + twoTwoAt 0 1 b₀ c₀))‖ *
        (((((m : ℝ) + (m : ℝ)) + 4 + 1) ^ 4 - (((m : ℝ) + (m : ℝ)) + 1) ^ 4)
          / ((((m : ℝ) + (m : ℝ)) + 1) ^ 2 * ((((m : ℝ) + (m : ℝ)) + 4 + 1) ^ 2))) := by
    have hprod := mul_le_mul hnorm' hfac hsmall (norm_nonneg _)
    have hcm : c * (m : ℝ) / 4
        ≤ ((1 / 2 : ℝ) * c * (((m : ℝ) + 1) ^ 2)) * (1 / (2 * (m : ℝ))) := by
      have hsq : (m : ℝ) ^ 2 ≤ ((m : ℝ) + 1) ^ 2 := by nlinarith
      field_simp
      nlinarith [hsq, hcpos]
    linarith [hprod]
  rw [mul_div_assoc, probe_weight_factor]
  linarith [hmB, hstep]

/-- **The commutator gate fails for `ymHermCol`.**  If the structure constants are not symmetric in
their last two colour slots, no bound `B` satisfies `WCommBound (ymW e) (ymHermCol e fabc) B`:
the quartic-row entry grows like `(deg)²` while the gate's weight factor decays like `1/deg`. -/
theorem not_wCommBound_ymHermCol (e : ℕ ≃ (Fin 99 →₀ ℕ)) (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ)
    {a₀ : Fin 8} {b₀ c₀ : Fin 8} (h : fabc a₀ b₀ c₀ ≠ fabc a₀ c₀ b₀) (B : ℝ) :
    ¬ WCommBound (ymW e) (ymHermCol e fabc) B := by
  obtain ⟨k, j, hmem, hbig⟩ := exists_probe_entry_gt e fabc h B
  exact not_wCommBound_of_entry (fun k => lt_of_lt_of_le zero_lt_one (ymW_one_le e k)) hmem hbig

end

end BookProof.YangMillsQuarticGate
