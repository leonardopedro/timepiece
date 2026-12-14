import Mathlib
import BookProof.Sirk.ChapterSirkEndToEnd
import BookProof.Ultrafinitism.ChapterUltrafinitistSirk

/-!
# Chapter SirkCrtPrecision — Arbitrarily Large CRT Finite Precision for SIRK

In `../papers/Hashimoto.md` Theorem 4.1 and `BookProof/Sirk/ChapterSirkEndToEnd.lean`, the
SIRK maximum-error bounds are stated over `ℝ` / `ℂ`, whereas
`BookProof/Ultrafinitism/ChapterUltrafinitistSirk.lean` Section 8 proves Crouzeix-free rational
U-SIRK bounds over `ℚ` on the `2M`-dimensional `±1`-commutator space `Fin (2 * M) → ℚ`.

This module bridges both layers through **arbitrarily large (non-ultrafinitist) finite-precision
Chinese Remainder Theorem (CRT) numerics**:

* **Section 1:** Multi-modulus residue number systems `CrtSystem k` (`ZMod.prodEquivPi`), exact
  integer encode/decode (`crtDecodeInt_crtEncode`), ring-homomorphic residue arithmetic, and
  unbounded dynamic-range existence (`exists_prime_crtSystem`, `exists_crtSystem_gt`) —
  arbitrarily large, hence deliberately outside any fixed ultrafinitist ceiling `B`.
* **Section 2:** Fixed-point CRT quantization over `ℝ`, `ℂ`, and matrices with uniform rounding
  error `1 / (2 * S)` (scalar), `1 / S` (complex), and `m / S` (`m × m` operator norm via
  `crt_sqMatrix_opNorm_le`), plus **zero quantization error** (`crtRound_exact_of_dvd`,
  `crtDecodeRat_crtEncodeReal_exact_of_rat`) on rational `ℚ` inputs whose denominators divide `S`
  inside CRT dynamic range.
* **Section 3:** Dependence of the original real/complex Hashimoto–Nodera SIRK maximum-error bound
  on CRT finite precision (`sirk_end_to_end_crt`, `sirk_max_error_crt`,
  `sirk_max_error_crt_explicit`, `sirk_error_le_budget_crt`, `sirk_max_error_crt_tendsto_zero`,
  `exists_crt_precision_sirk_lt`, and the fixed-precision floor `sirk_fixed_precision_floor`).
* **Section 4:** Isometric embedding of rational `2M`-tent U-SIRK (`tent_uSirk_to_real_sirk_exact`)
  and two-sided comparison (`real_sirk_vs_ultrafinitist_crt_bridge`, `real_vs_uSirk_error_diff_le`,
  `real_eq_uSirk_error_of_exact_crt`) proving that the real SIRK error and ultrafinitist U-SIRK
  error agree up to explicit `O(1 / S)` CRT precision mismatch (and coincide identically when the
  data lie in the CRT-representable rational carrier).
* **Section 5:** Concrete `M = 2` (`Fin 4`) `2M` `±1`-commutator CRT witness
  (`crt_tent_m2_entry00_exact`).

Everything is `sorry`-free and uses only Lean's standard axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

namespace BookProof.SirkCrtPrecision

open scoped BigOperators Matrix
open Filter Topology
open BookProof.ChapterH4 BookProof.ChapterH6 BookProof.ChapterH8 BookProof.ChapterSirkEndToEnd
open BookProof.Ultrafinitism ChapterUltrafinitistSirk

/-! ## 1. Residue Number System (`CrtSystem`) and Arbitrarily Large Dynamic Range -/

/-- A pairwise coprime residue number system of `k` moduli, each at least `2`. -/
structure CrtSystem (k : ℕ) where
  moduli : Fin k → ℕ
  coprime : Pairwise (Function.onFun Nat.Coprime moduli)
  moduli_ge_two : ∀ i, 2 ≤ moduli i

namespace CrtSystem

/-- Total CRT dynamic range `P = ∏ i, m_i`. -/
def modulus {k : ℕ} (sys : CrtSystem k) : ℕ :=
  ∏ i : Fin k, sys.moduli i

theorem modulus_pos {k : ℕ} (sys : CrtSystem k) : 0 < sys.modulus := by
  unfold modulus
  exact Finset.prod_pos fun i _ => lt_of_lt_of_le (by omega) (sys.moduli_ge_two i)

instance {k : ℕ} (sys : CrtSystem k) : NeZero sys.modulus :=
  ⟨Nat.ne_of_gt sys.modulus_pos⟩

theorem two_pow_le_modulus {k : ℕ} (sys : CrtSystem k) : 2 ^ k ≤ sys.modulus := by
  unfold modulus
  calc 2 ^ k = ∏ _i : Fin k, (2 : ℕ) := by simp
    _ ≤ ∏ i : Fin k, sys.moduli i :=
        Finset.prod_le_prod' fun i _ => sys.moduli_ge_two i

/-- The Chinese Remainder Theorem ring isomorphism `ZMod (∏ m_i) ≃+* ∀ i, ZMod (m_i)`. -/
noncomputable def crtEquiv {k : ℕ} (sys : CrtSystem k) :
    ZMod sys.modulus ≃+* ((i : Fin k) → ZMod (sys.moduli i)) :=
  ZMod.prodEquivPi sys.moduli sys.coprime

/-- Encode an integer into its tuple of CRT residues. -/
noncomputable def crtEncode {k : ℕ} (sys : CrtSystem k) (z : ℤ) :
    (i : Fin k) → ZMod (sys.moduli i) :=
  sys.crtEquiv (z : ZMod sys.modulus)

/-- Decode a CRT residue tuple back to the centered signed representative in `[-P/2, P/2]`. -/
noncomputable def crtDecodeInt {k : ℕ} (sys : CrtSystem k)
    (r : (i : Fin k) → ZMod (sys.moduli i)) : ℤ :=
  (sys.crtEquiv.symm r).valMinAbs

@[simp]
theorem crtEncode_zero {k : ℕ} (sys : CrtSystem k) : sys.crtEncode 0 = 0 := by
  simp [crtEncode]

@[simp]
theorem crtEncode_add {k : ℕ} (sys : CrtSystem k) (a b : ℤ) :
    sys.crtEncode (a + b) = sys.crtEncode a + sys.crtEncode b := by
  simp [crtEncode]

@[simp]
theorem crtEncode_sub {k : ℕ} (sys : CrtSystem k) (a b : ℤ) :
    sys.crtEncode (a - b) = sys.crtEncode a - sys.crtEncode b := by
  simp [crtEncode]

@[simp]
theorem crtEncode_mul {k : ℕ} (sys : CrtSystem k) (a b : ℤ) :
    sys.crtEncode (a * b) = sys.crtEncode a * sys.crtEncode b := by
  simp [crtEncode]

/-- **Exact CRT reconstruction without overflow:** any signed integer `z` satisfying
`2 * |z| < sys.modulus` is recovered identically from its residue tuple. -/
theorem crtDecodeInt_crtEncode {k : ℕ} (sys : CrtSystem k) (z : ℤ)
    (hz : 2 * |z| < (sys.modulus : ℤ)) :
    sys.crtDecodeInt (sys.crtEncode z) = z := by
  unfold crtDecodeInt crtEncode
  rw [RingEquiv.symm_apply_apply]
  set w : ℤ := (z : ZMod sys.modulus).valMinAbs
  have hcoe : (w : ZMod sys.modulus) = (z : ZMod sys.modulus) := ZMod.coe_valMinAbs _
  have hmod : w ≡ z [ZMOD (sys.modulus : ℤ)] := (ZMod.intCast_eq_intCast_iff w z _).mp hcoe
  have hdvd : (sys.modulus : ℤ) ∣ z - w := Int.modEq_iff_dvd.mp hmod
  have hw_nat : w.natAbs ≤ sys.modulus / 2 := ZMod.natAbs_valMinAbs_le _
  have hw_abs : |w| = (w.natAbs : ℤ) := (Int.natCast_natAbs w).symm
  have hw : 2 * |w| ≤ (sys.modulus : ℤ) := by
    rw [hw_abs]
    omega
  have hdiff : |z - w| < (sys.modulus : ℤ) := by
    have htri : |z - w| ≤ |z| + |w| := by
      simpa [sub_eq_add_neg, abs_neg] using abs_add_le z (-w)
    linarith
  rcases hdvd with ⟨q, hq⟩
  have hmod_pos : (0 : ℤ) < (sys.modulus : ℤ) := Nat.cast_pos.mpr sys.modulus_pos
  have hmul : (sys.modulus : ℤ) * |q| = |z - w| := by
    rw [hq, abs_mul, abs_of_pos hmod_pos]
  have hq0 : q = 0 := by
    by_contra hne
    have h1 : 1 ≤ |q| := Int.one_le_abs hne
    have hge : (sys.modulus : ℤ) ≤ (sys.modulus : ℤ) * |q| := by nlinarith
    linarith
  have hzw : z - w = 0 := by rw [hq, hq0, mul_zero]
  omega

/-- Residue addition decodes to the exact integer sum whenever `a + b` fits in `(-P/2, P/2)`. -/
theorem crtDecodeInt_add_exact {k : ℕ} (sys : CrtSystem k) (a b : ℤ)
    (hab : 2 * |a + b| < (sys.modulus : ℤ)) :
    sys.crtDecodeInt (sys.crtEncode a + sys.crtEncode b) = a + b := by
  rw [← sys.crtEncode_add]
  exact sys.crtDecodeInt_crtEncode (a + b) hab

/-- Residue multiplication decodes to the exact integer product whenever `a * b` fits in
`(-P/2, P/2)`. -/
theorem crtDecodeInt_mul_exact {k : ℕ} (sys : CrtSystem k) (a b : ℤ)
    (hab : 2 * |a * b| < (sys.modulus : ℤ)) :
    sys.crtDecodeInt (sys.crtEncode a * sys.crtEncode b) = a * b := by
  rw [← sys.crtEncode_mul]
  exact sys.crtDecodeInt_crtEncode (a * b) hab

end CrtSystem

/-- Strictly increasing `k`-tuples of primes give a `CrtSystem k` for every `k : ℕ`. -/
theorem exists_prime_crtSystem (k : ℕ) : ∃ _sys : CrtSystem k, True := by
  have hinc : ∃ f : ℕ → ℕ, (∀ i, Nat.Prime (f i)) ∧ StrictMono f := by
    let step : ℕ → ℕ := fun x => Nat.find (Nat.exists_infinite_primes (x + 1))
    have hstep_ge : ∀ x, x + 1 ≤ step x := fun x =>
      (Nat.find_spec (Nat.exists_infinite_primes (x + 1))).1
    have hstep_prime : ∀ x, Nat.Prime (step x) := fun x =>
      (Nat.find_spec (Nat.exists_infinite_primes (x + 1))).2
    let f : ℕ → ℕ := Nat.rec (step 1) (fun _ prev => step prev)
    refine ⟨f, ?_, ?_⟩
    · intro i
      cases i with
      | zero => exact hstep_prime 1
      | succ n => exact hstep_prime (f n)
    · refine strictMono_nat_of_lt_succ fun n => ?_
      change f n < step (f n)
      have hge := hstep_ge (f n)
      omega
  rcases hinc with ⟨f, hprime, hmono⟩
  refine ⟨⟨fun i => f i, ?_, ?_⟩, trivial⟩
  · intro i j hij
    have hne : (i : ℕ) ≠ (j : ℕ) := fun h => hij (Fin.ext h)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · refine (hprime i).coprime_iff_not_dvd.mpr fun hdvd => ?_
      have heq := ((Nat.Prime.dvd_iff_eq (hprime j) (hprime i).ne_one).mp hdvd).symm
      exact (ne_of_lt (hmono hlt)) heq
    · refine ((hprime j).coprime_iff_not_dvd.mpr fun hdvd => ?_).symm
      have heq := ((Nat.Prime.dvd_iff_eq (hprime i) (hprime j).ne_one).mp hdvd).symm
      exact (ne_of_lt (hmono hgt)) heq
  · intro i
    exact (hprime i).two_le

/-- **Arbitrarily large CRT dynamic range:** for every bound `B : ℕ`, there exists a
non-ultrafinitist CRT residue system whose modulus strictly exceeds `B`. -/
theorem exists_crtSystem_gt (B : ℕ) : ∃ k : ℕ, ∃ sys : CrtSystem k, B < sys.modulus := by
  refine ⟨B + 1, ?_⟩
  obtain ⟨sys, _⟩ := exists_prime_crtSystem (B + 1)
  refine ⟨sys, ?_⟩
  have h1 : B < 2 ^ (B + 1) := by
    have := Nat.lt_two_pow_self (n := B + 1)
    omega
  exact lt_of_lt_of_le h1 sys.two_pow_le_modulus

/-! ## 2. CRT Fixed-Point Quantization on `ℝ`, `ℂ`, Matrices, and Exact `ℚ` Specialization -/

/-- Nearest-integer rounding at scale `S`: `⌊S * x + 1 / 2⌋`. -/
noncomputable def crtQuantInt (S : ℕ) (x : ℝ) : ℤ :=
  ⌊(S : ℝ) * x + 1 / 2⌋

/-- Fixed-point rational rounding at scale `S`. -/
noncomputable def crtRound (S : ℕ) (x : ℝ) : ℚ :=
  (crtQuantInt S x : ℚ) / (S : ℚ)

/-- Encode a real number into CRT residues at scale `S`. -/
noncomputable def crtEncodeReal {k : ℕ} (sys : CrtSystem k) (S : ℕ) (x : ℝ) :
    (i : Fin k) → ZMod (sys.moduli i) :=
  sys.crtEncode (crtQuantInt S x)

/-- Decode CRT residues into a rational number at scale `S`. -/
noncomputable def crtDecodeRat {k : ℕ} (sys : CrtSystem k) (S : ℕ)
    (r : (i : Fin k) → ZMod (sys.moduli i)) : ℚ :=
  (sys.crtDecodeInt r : ℚ) / (S : ℚ)

/-- Rounding error bound `|x - crtRound S x| ≤ 1 / (2 * S)`. -/
theorem abs_sub_crtRound_le {S : ℕ} (hS : 0 < S) (x : ℝ) :
    |x - (crtRound S x : ℝ)| ≤ 1 / (2 * (S : ℝ)) := by
  have hSr : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr hS
  have hlo : ((crtQuantInt S x : ℤ) : ℝ) ≤ (S : ℝ) * x + 1 / 2 := Int.floor_le _
  have hhi : (S : ℝ) * x + 1 / 2 < ((crtQuantInt S x : ℤ) : ℝ) + 1 := Int.lt_floor_add_one _
  have hround : (crtRound S x : ℝ) = ((crtQuantInt S x : ℤ) : ℝ) / (S : ℝ) := by
    unfold crtRound
    push_cast
    rfl
  rw [hround]
  have hmul : |(S : ℝ) * x - ((crtQuantInt S x : ℤ) : ℝ)| ≤ 1 / 2 :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  have hdiv : |(S : ℝ) * x - ((crtQuantInt S x : ℤ) : ℝ)| / (S : ℝ) ≤ 1 / (2 * (S : ℝ)) := by
    have h1 := div_le_div_of_nonneg_right hmul hSr.le
    have h2 : (1 / 2 : ℝ) / (S : ℝ) = 1 / (2 * (S : ℝ)) := by ring
    linarith
  have heq : |x - ((crtQuantInt S x : ℤ) : ℝ) / (S : ℝ)| =
      |(S : ℝ) * x - ((crtQuantInt S x : ℤ) : ℝ)| / (S : ℝ) := by
    have hne : (S : ℝ) ≠ 0 := hSr.ne'
    calc |x - ((crtQuantInt S x : ℤ) : ℝ) / (S : ℝ)|
        = |((S : ℝ) * x - ((crtQuantInt S x : ℤ) : ℝ)) / (S : ℝ)| := by
          congr 1
          field_simp [hne]
      _ = |(S : ℝ) * x - ((crtQuantInt S x : ℤ) : ℝ)| / |(S : ℝ)| := abs_div _ _
      _ = |(S : ℝ) * x - ((crtQuantInt S x : ℤ) : ℝ)| / (S : ℝ) := by rw [abs_of_pos hSr]
  rw [heq]
  exact hdiv

/-- If `2 * S * |x| + 1 < P`, the rounded integer `crtQuantInt S x` satisfies `2 * |z| < P`. -/
theorem crtQuantInt_range_of_bound {S P : ℕ} {x : ℝ}
    (h : 2 * (S : ℝ) * |x| + 1 < (P : ℝ)) :
    2 * |crtQuantInt S x| < (P : ℤ) := by
  have hS : (0 : ℝ) ≤ (S : ℝ) := Nat.cast_nonneg S
  have habsx : (S : ℝ) * x ≤ (S : ℝ) * |x| := mul_le_mul_of_nonneg_left (le_abs_self x) hS
  have habsnx : -(S : ℝ) * |x| ≤ (S : ℝ) * x := by
    have := mul_le_mul_of_nonneg_left (neg_abs_le x) hS
    linarith
  have hlo : ((crtQuantInt S x : ℤ) : ℝ) ≤ (S : ℝ) * x + 1 / 2 := Int.floor_le _
  have hhi : (S : ℝ) * x + 1 / 2 < ((crtQuantInt S x : ℤ) : ℝ) + 1 := Int.lt_floor_add_one _
  have hr : 2 * |((crtQuantInt S x : ℤ) : ℝ)| < (P : ℝ) := by
    have hupper : ((crtQuantInt S x : ℤ) : ℝ) ≤ (S : ℝ) * |x| + 1 / 2 := by linarith
    have hlower : -((S : ℝ) * |x| + 1 / 2) ≤ ((crtQuantInt S x : ℤ) : ℝ) := by linarith
    have habs : |((crtQuantInt S x : ℤ) : ℝ)| ≤ (S : ℝ) * |x| + 1 / 2 :=
      abs_le.mpr ⟨hlower, hupper⟩
    linarith
  have hz : ((2 * |crtQuantInt S x| : ℤ) : ℝ) < ((P : ℤ) : ℝ) := by
    push_cast
    exact hr
  exact Int.cast_lt.mp hz

theorem crtDecodeRat_crtEncodeReal {k : ℕ} (sys : CrtSystem k) (S : ℕ) (x : ℝ)
    (h : 2 * (S : ℝ) * |x| + 1 < (sys.modulus : ℝ)) :
    crtDecodeRat sys S (crtEncodeReal sys S x) = crtRound S x := by
  unfold crtDecodeRat crtEncodeReal crtRound
  rw [sys.crtDecodeInt_crtEncode (crtQuantInt S x) (crtQuantInt_range_of_bound h)]

/-- Complete CRT quantization error for a real number inside dynamic range: `≤ 1 / (2 * S)`. -/
theorem abs_sub_crtDecodeRat_le {k : ℕ} (sys : CrtSystem k) {S : ℕ} (hS : 0 < S) (x : ℝ)
    (h : 2 * (S : ℝ) * |x| + 1 < (sys.modulus : ℝ)) :
    |x - (crtDecodeRat sys S (crtEncodeReal sys S x) : ℝ)| ≤ 1 / (2 * (S : ℝ)) := by
  rw [crtDecodeRat_crtEncodeReal sys S x h]
  exact abs_sub_crtRound_le hS x

/-- **Exact CRT representation of rationals:** if `q.den ∣ S`, `crtRound S q = q` with zero
rounding error. -/
theorem crtRound_exact_of_dvd {S : ℕ} (hS : 0 < S) (q : ℚ) (hdvd : q.den ∣ S) :
    crtRound S (q : ℝ) = q := by
  rcases hdvd with ⟨t, ht⟩
  have hS0 : (S : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hS.ne'
  have hmul_den : q * (q.den : ℚ) = (q.num : ℚ) := Rat.mul_den_eq_num q
  have hq : (S : ℚ) * q = ((q.num * (t : ℤ) : ℤ) : ℚ) := by
    rw [ht]
    push_cast
    calc (q.den : ℚ) * (t : ℚ) * q = (q * (q.den : ℚ)) * (t : ℚ) := by ring
      _ = (q.num : ℚ) * (t : ℚ) := by rw [hmul_den]
  have hqR : (S : ℝ) * (q : ℝ) = ((q.num * (t : ℤ) : ℤ) : ℝ) := by
    have := congrArg (fun r : ℚ => (r : ℝ)) hq
    simpa using this
  have hfl : crtQuantInt S (q : ℝ) = q.num * (t : ℤ) := by
    unfold crtQuantInt
    rw [hqR]
    exact Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩
  unfold crtRound
  rw [hfl, ← hq]
  field_simp [hS0]

/-- When `q.den ∣ S` and `2 * S * |q| + 1 < sys.modulus`, encoding and decoding `q` through CRT
is exact (`= q`). -/
theorem crtDecodeRat_crtEncodeReal_exact_of_rat {k : ℕ} (sys : CrtSystem k) {S : ℕ} (hS : 0 < S)
    (q : ℚ) (hdvd : q.den ∣ S) (hrange : 2 * (S : ℝ) * |(q : ℝ)| + 1 < (sys.modulus : ℝ)) :
    crtDecodeRat sys S (crtEncodeReal sys S (q : ℝ)) = q := by
  rw [crtDecodeRat_crtEncodeReal sys S (q : ℝ) hrange]
  exact crtRound_exact_of_dvd hS q hdvd

/-- Fixed-point rounding of a complex number at scale `S`. -/
noncomputable def crtRoundComplex (S : ℕ) (z : ℂ) : ℂ :=
  ((crtRound S z.re : ℝ) : ℂ) + ((crtRound S z.im : ℝ) : ℂ) * Complex.I

/-- CRT quantization of a complex number at scale `S`. -/
noncomputable def crtQuantComplex {k : ℕ} (sys : CrtSystem k) (S : ℕ) (z : ℂ) : ℂ :=
  ((crtDecodeRat sys S (crtEncodeReal sys S z.re) : ℝ) : ℂ) +
    ((crtDecodeRat sys S (crtEncodeReal sys S z.im) : ℝ) : ℂ) * Complex.I

theorem norm_sub_crtRoundComplex_le {S : ℕ} (hS : 0 < S) (z : ℂ) :
    ‖z - crtRoundComplex S z‖ ≤ 1 / (S : ℝ) := by
  have hsplit : z - crtRoundComplex S z =
      ((z.re - (crtRound S z.re : ℝ) : ℝ) : ℂ) +
        ((z.im - (crtRound S z.im : ℝ) : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [crtRoundComplex]
  rw [hsplit]
  have hre := abs_sub_crtRound_le hS z.re
  have him := abs_sub_crtRound_le hS z.im
  calc ‖((z.re - (crtRound S z.re : ℝ) : ℝ) : ℂ) +
          ((z.im - (crtRound S z.im : ℝ) : ℝ) : ℂ) * Complex.I‖
      ≤ ‖((z.re - (crtRound S z.re : ℝ) : ℝ) : ℂ)‖ +
          ‖((z.im - (crtRound S z.im : ℝ) : ℝ) : ℂ) * Complex.I‖ := norm_add_le _ _
    _ = |z.re - (crtRound S z.re : ℝ)| + |z.im - (crtRound S z.im : ℝ)| := by
        rw [Complex.norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs]
    _ ≤ 1 / (2 * (S : ℝ)) + 1 / (2 * (S : ℝ)) := add_le_add hre him
    _ = 1 / (S : ℝ) := by ring

theorem crtQuantComplex_eq_crtRoundComplex {k : ℕ} (sys : CrtSystem k) (S : ℕ) (z : ℂ)
    (hre : 2 * (S : ℝ) * |z.re| + 1 < (sys.modulus : ℝ))
    (him : 2 * (S : ℝ) * |z.im| + 1 < (sys.modulus : ℝ)) :
    crtQuantComplex sys S z = crtRoundComplex S z := by
  unfold crtQuantComplex crtRoundComplex
  rw [crtDecodeRat_crtEncodeReal sys S z.re hre, crtDecodeRat_crtEncodeReal sys S z.im him]

theorem norm_sub_crtQuantComplex_le {k : ℕ} (sys : CrtSystem k) {S : ℕ} (hS : 0 < S) (z : ℂ)
    (hre : 2 * (S : ℝ) * |z.re| + 1 < (sys.modulus : ℝ))
    (him : 2 * (S : ℝ) * |z.im| + 1 < (sys.modulus : ℝ)) :
    ‖z - crtQuantComplex sys S z‖ ≤ 1 / (S : ℝ) := by
  rw [crtQuantComplex_eq_crtRoundComplex sys S z hre him]
  exact norm_sub_crtRoundComplex_le hS z

/-- Interpret a complex `N × m` matrix as a bounded linear map on `EuclideanSpace`. -/
noncomputable def matToCLM {N m : ℕ} (A : Matrix (Fin N) (Fin m) ℂ) :
    EuclideanSpace ℂ (Fin m) →L[ℂ] EuclideanSpace ℂ (Fin N) :=
  (Matrix.toLpLin 2 2 A).toContinuousLinearMap

@[simp]
theorem matToCLM_apply {N m : ℕ} (A : Matrix (Fin N) (Fin m) ℂ)
    (x : EuclideanSpace ℂ (Fin m)) :
    matToCLM A x = WithLp.toLp 2 (A.mulVec x.ofLp) := by
  simp [matToCLM, Matrix.toLpLin_apply]

theorem matToCLM_sub {N m : ℕ} (A B : Matrix (Fin N) (Fin m) ℂ) :
    matToCLM A - matToCLM B = matToCLM (A - B) := by
  ext x i
  simp [Matrix.sub_mulVec]

/-- Entrywise CRT quantization of a complex `N × m` matrix at scale `S`. -/
noncomputable def crtQuantMatrix {k N m : ℕ} (sys : CrtSystem k) (S : ℕ)
    (A : Matrix (Fin N) (Fin m) ℂ) : Matrix (Fin N) (Fin m) ℂ :=
  fun i j => crtQuantComplex sys S (A i j)

/-- **Operator-norm CRT matrix quantization bound:** quantizing an `N × m` complex matrix in
arbitrarily-large CRT fixed point of scale `S` incurs operator-norm error at most
`sqrt(N * m) / S`. -/
theorem crt_matrix_opNorm_le {k N m : ℕ} (sys : CrtSystem k) {S : ℕ} (hS : 0 < S)
    (A : Matrix (Fin N) (Fin m) ℂ)
    (hre : ∀ i j, 2 * (S : ℝ) * |(A i j).re| + 1 < (sys.modulus : ℝ))
    (him : ∀ i j, 2 * (S : ℝ) * |(A i j).im| + 1 < (sys.modulus : ℝ)) :
    ‖matToCLM A - matToCLM (crtQuantMatrix sys S A)‖ ≤
      Real.sqrt ((N : ℝ) * (m : ℝ)) / (S : ℝ) := by
  rw [matToCLM_sub]
  have hSr : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr hS
  have hbound_nn : 0 ≤ Real.sqrt ((N : ℝ) * (m : ℝ)) / (S : ℝ) := by positivity
  refine ContinuousLinearMap.opNorm_le_bound _ hbound_nn fun x => ?_
  have hsq : ‖matToCLM (A - crtQuantMatrix sys S A) x‖ ^ 2 ≤
      (Real.sqrt ((N : ℝ) * (m : ℝ)) / (S : ℝ) * ‖x‖) ^ 2 := by
    rw [matToCLM_apply, EuclideanSpace.norm_sq_eq]
    have hrow : ∀ i : Fin N,
        ‖((A - crtQuantMatrix sys S A).mulVec x.ofLp) i‖ ^ 2 ≤
          (m : ℝ) * (1 / (S : ℝ)) ^ 2 * ‖x‖ ^ 2 := by
      intro i
      have hsum : ((A - crtQuantMatrix sys S A).mulVec x.ofLp) i =
          ∑ j : Fin m, (A i j - crtQuantMatrix sys S A i j) * x.ofLp j := rfl
      rw [hsum]
      have htri : ‖∑ j : Fin m, (A i j - crtQuantMatrix sys S A i j) * x.ofLp j‖ ≤
          ∑ j : Fin m, ‖A i j - crtQuantMatrix sys S A i j‖ * ‖x.ofLp j‖ := by
        simpa [norm_mul] using
          norm_sum_le (Finset.univ : Finset (Fin m))
            (fun j => (A i j - crtQuantMatrix sys S A i j) * x.ofLp j)
      have hsq1 : ‖∑ j : Fin m, (A i j - crtQuantMatrix sys S A i j) * x.ofLp j‖ ^ 2 ≤
          (∑ j : Fin m, ‖A i j - crtQuantMatrix sys S A i j‖ * ‖x.ofLp j‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) htri 2
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin m))
        (fun j => ‖A i j - crtQuantMatrix sys S A i j‖) (fun j => ‖x.ofLp j‖)
      have hcoeff : ∑ j : Fin m, ‖A i j - crtQuantMatrix sys S A i j‖ ^ 2 ≤
          (m : ℝ) * (1 / (S : ℝ)) ^ 2 := by
        calc ∑ j : Fin m, ‖A i j - crtQuantMatrix sys S A i j‖ ^ 2
            ≤ ∑ _j : Fin m, (1 / (S : ℝ)) ^ 2 := by
              refine Finset.sum_le_sum fun j _ => ?_
              have hij := norm_sub_crtQuantComplex_le sys hS (A i j) (hre i j) (him i j)
              exact pow_le_pow_left₀ (norm_nonneg _) hij 2
          _ = (m : ℝ) * (1 / (S : ℝ)) ^ 2 := by simp
      have hxsq : ∑ j : Fin m, ‖x.ofLp j‖ ^ 2 = ‖x‖ ^ 2 := (EuclideanSpace.norm_sq_eq x).symm
      rw [hxsq] at hcs
      have hmul : (∑ j : Fin m, ‖A i j - crtQuantMatrix sys S A i j‖ ^ 2) * ‖x‖ ^ 2 ≤
          (m : ℝ) * (1 / (S : ℝ)) ^ 2 * ‖x‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hcoeff (sq_nonneg _)
      exact le_trans hsq1 (le_trans hcs hmul)
    have hrhs : ((N : ℝ) * (m : ℝ)) * (1 / (S : ℝ)) ^ 2 * ‖x‖ ^ 2 =
        (Real.sqrt ((N : ℝ) * (m : ℝ)) / (S : ℝ) * ‖x‖) ^ 2 := by
      have hnm : 0 ≤ (N : ℝ) * (m : ℝ) := by positivity
      conv_rhs => rw [mul_pow, div_pow, Real.sq_sqrt hnm]
      ring
    calc ∑ i : Fin N, ‖(WithLp.toLp 2 ((A - crtQuantMatrix sys S A).mulVec x.ofLp)).ofLp i‖ ^ 2
        = ∑ i : Fin N, ‖((A - crtQuantMatrix sys S A).mulVec x.ofLp) i‖ ^ 2 := by rfl
      _ ≤ ∑ _i : Fin N, (m : ℝ) * (1 / (S : ℝ)) ^ 2 * ‖x‖ ^ 2 :=
          Finset.sum_le_sum fun i _ => hrow i
      _ = ((N : ℝ) * (m : ℝ)) * (1 / (S : ℝ)) ^ 2 * ‖x‖ ^ 2 := by
          simp [Finset.sum_const, nsmul_eq_mul]
          ring
      _ = (Real.sqrt ((N : ℝ) * (m : ℝ)) / (S : ℝ) * ‖x‖) ^ 2 := hrhs
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq

/-- For an `m × m` reduced matrix, CRT quantization error in operator norm is at most `m / S`. -/
theorem crt_sqMatrix_opNorm_le {k m : ℕ} (sys : CrtSystem k) {S : ℕ} (hS : 0 < S)
    (B : Matrix (Fin m) (Fin m) ℂ)
    (hre : ∀ i j, 2 * (S : ℝ) * |(B i j).re| + 1 < (sys.modulus : ℝ))
    (him : ∀ i j, 2 * (S : ℝ) * |(B i j).im| + 1 < (sys.modulus : ℝ)) :
    ‖matToCLM B - matToCLM (crtQuantMatrix sys S B)‖ ≤ (m : ℝ) / (S : ℝ) := by
  have h := crt_matrix_opNorm_le sys hS B hre him
  have hsq : Real.sqrt ((m : ℝ) * (m : ℝ)) = (m : ℝ) := by
    rw [← sq, Real.sqrt_sq (Nat.cast_nonneg m)]
  rwa [hsq] at h

/-! ## 3. Original Real/Complex Hashimoto SIRK Error Depending on CRT Finite Precision -/

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- Pointwise SIRK bound with finite-precision operator discrepancy `ηB` on the reduced propagator
and seed-quantization discrepancy `ηv`. -/
theorem sirk_error_bound_at_crt
    (V : F →L[ℂ] E) (phiA psiX rX : E →L[ℂ] E) (psiB rB psiB_crt : F →L[ℂ] F)
    (C D ηB ηv : ℝ)
    (hphi : phiA = psiX)
    (hViso : ∀ x : F, ‖V x‖ = ‖x‖)
    (hVadj : ∀ u : E, ‖V.adjoint u‖ ≤ ‖u‖)
    (hcx1 : ‖psiX - rX‖ ≤ C * D)
    (hcx2 : ‖psiB - rB‖ ≤ C * D)
    (hηB : ‖psiB - psiB_crt‖ ≤ ηB)
    (v v_crt : E)
    (hrt : rX v = V (rB (V.adjoint v)))
    (hηv : ‖v - v_crt‖ ≤ ηv) :
    ‖phiA v - sirkApprox V psiB_crt v_crt‖ ≤
      2 * C * D * ‖v‖ + ηB * ‖v‖ + ‖psiB_crt‖ * ηv := by
  have hbase := sirk_error_bound_at V phiA psiX rX psiB rB C D hphi hViso hVadj hcx1 hcx2 v hrt
  have hB : ‖sirkApprox V psiB v - sirkApprox V psiB_crt v‖ ≤ ηB * ‖v‖ := by
    have hsub : sirkApprox V psiB - sirkApprox V psiB_crt = sirkApprox V (psiB - psiB_crt) := by
      ext u
      simp [sirkApprox_apply, map_sub]
    calc ‖sirkApprox V psiB v - sirkApprox V psiB_crt v‖
        = ‖(sirkApprox V psiB - sirkApprox V psiB_crt) v‖ := rfl
      _ ≤ ‖sirkApprox V psiB - sirkApprox V psiB_crt‖ * ‖v‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ ‖psiB - psiB_crt‖ * ‖v‖ :=
          mul_le_mul_of_nonneg_right (norm_sirkApprox_sub_le V psiB psiB_crt hViso hVadj)
            (norm_nonneg _)
      _ ≤ ηB * ‖v‖ := mul_le_mul_of_nonneg_right hηB (norm_nonneg _)
  have hv : ‖sirkApprox V psiB_crt v - sirkApprox V psiB_crt v_crt‖ ≤ ‖psiB_crt‖ * ηv := by
    rw [← map_sub, sirkApprox_apply, hViso]
    calc ‖psiB_crt (V.adjoint (v - v_crt))‖
        ≤ ‖psiB_crt‖ * ‖V.adjoint (v - v_crt)‖ := psiB_crt.le_opNorm _
      _ ≤ ‖psiB_crt‖ * ‖v - v_crt‖ :=
          mul_le_mul_of_nonneg_left (hVadj (v - v_crt)) (norm_nonneg _)
      _ ≤ ‖psiB_crt‖ * ηv := mul_le_mul_of_nonneg_left hηv (norm_nonneg _)
  have hsplit : phiA v - sirkApprox V psiB_crt v_crt =
      (phiA v - sirkApprox V psiB v) + (sirkApprox V psiB v - sirkApprox V psiB_crt v) +
        (sirkApprox V psiB_crt v - sirkApprox V psiB_crt v_crt) := by
    abel
  rw [hsplit]
  have h12 := norm_add_le (phiA v - sirkApprox V psiB v)
    (sirkApprox V psiB v - sirkApprox V psiB_crt v)
  have h123 := norm_add_le ((phiA v - sirkApprox V psiB v) +
    (sirkApprox V psiB v - sirkApprox V psiB_crt v))
    (sirkApprox V psiB_crt v - sirkApprox V psiB_crt v_crt)
  linarith

/-- Pointwise Hashimoto–Nodera Theorem 4.1 bound with finite-precision CRT error parameters
`ηB` and `ηv`. -/
theorem sirk_end_to_end_crt
    (V : F →L[ℂ] E) (X qX qXinv : E →L[ℂ] E) (qBinv : F →L[ℂ] F) (p : Polynomial ℂ)
    (flow psiX : E →L[ℂ] E) (psiB psiB_crt : F →L[ℂ] F)
    (C Dmin h ηB ηv : ℝ) (m : ℕ)
    (hVV : V.adjoint.comp V = ContinuousLinearMap.id ℂ F)
    (hViso : ∀ x : F, ‖V x‖ = ‖x‖)
    (hVadj : ∀ u : E, ‖V.adjoint u‖ ≤ ‖u‖)
    (hinvX : ∀ x : F, ∃ y : F, X (V x) = V y)
    (hinvq : ∀ x : F, ∃ y : F, qX (V x) = V y)
    (hqXl : qXinv.comp qX = ContinuousLinearMap.id ℂ E)
    (hqBr : (compress V qX).comp qBinv = ContinuousLinearMap.id ℂ F)
    (hflow : flow = psiX)
    (hcx1 : ‖psiX - (Polynomial.aeval X p).comp qXinv‖
      ≤ C * (Real.exp (-(h * m)) * Dmin))
    (hcx2 : ‖psiB - (Polynomial.aeval (compress V X) p).comp qBinv‖
      ≤ C * (Real.exp (-(h * m)) * Dmin))
    (hηB : ‖psiB - psiB_crt‖ ≤ ηB)
    (v v_crt : E) (hv : V (V.adjoint v) = v)
    (hηv : ‖v - v_crt‖ ≤ ηv) :
    ‖flow v - sirkApprox V psiB_crt v_crt‖ ≤
      sirkBound C Dmin h ‖v‖ m + ηB * ‖v‖ + ‖psiB_crt‖ * ηv := by
  have hrt : ((Polynomial.aeval X p).comp qXinv) v =
      V (((Polynomial.aeval (compress V X) p).comp qBinv) (V.adjoint v)) := by
    simpa using
      compress_rational_transfer V X qX qXinv qBinv p hVV hinvX hinvq hqXl hqBr v hv
  have hres := sirk_error_bound_at_crt V flow psiX ((Polynomial.aeval X p).comp qXinv)
    psiB ((Polynomial.aeval (compress V X) p).comp qBinv) psiB_crt
    C (Real.exp (-(h * m)) * Dmin) ηB ηv hflow hViso hVadj hcx1 hcx2 hηB v v_crt hrt hηv
  simpa [sirkBound, mul_assoc] using hres

/-- **Original SIRK maximum error with finite-precision operator error `ηB`:**
`‖flow - sirkApprox V psiB_crt‖ ≤ sirkBound C Dmin h 1 m + ηB`. -/
theorem sirk_max_error_crt
    (V : F →L[ℂ] E) (flow : E →L[ℂ] E) (psiB psiB_crt : F →L[ℂ] F)
    (C Dmin h ηB : ℝ) (m : ℕ)
    (hC : 0 ≤ C) (hD : 0 ≤ Dmin)
    (hViso : ∀ x : F, ‖V x‖ = ‖x‖)
    (hVadj : ∀ u : E, ‖V.adjoint u‖ ≤ ‖u‖)
    (hpoint : ∀ v : E, ‖flow v - sirkApprox V psiB v‖ ≤ sirkBound C Dmin h ‖v‖ m)
    (hηB : ‖psiB - psiB_crt‖ ≤ ηB) :
    ‖flow - sirkApprox V psiB_crt‖ ≤ sirkBound C Dmin h 1 m + ηB := by
  have hexact : ‖flow - sirkApprox V psiB‖ ≤ sirkBound C Dmin h 1 m :=
    sirk_error_opNorm_le V psiB flow C Dmin h m hC hD hpoint
  have hdiff : ‖sirkApprox V psiB - sirkApprox V psiB_crt‖ ≤ ηB :=
    le_trans (norm_sirkApprox_sub_le V psiB psiB_crt hViso hVadj) hηB
  have hsplit : flow - sirkApprox V psiB_crt =
      (flow - sirkApprox V psiB) + (sirkApprox V psiB - sirkApprox V psiB_crt) := by
    abel
  rw [hsplit]
  exact le_trans (norm_add_le _ _) (add_le_add hexact hdiff)

/-- **Explicit CRT-precision SIRK maximum error bound:** quantizing the reduced `m × m` matrix `B`
in CRT fixed point at scale `S` adds explicit finite-precision error `m / S` to the analytical
Hashimoto–Nodera error `sirkBound C Dmin h 1 m`. -/
theorem sirk_max_error_crt_explicit {k m : ℕ} (sys : CrtSystem k) {S : ℕ} (hS : 0 < S)
    (V : EuclideanSpace ℂ (Fin m) →L[ℂ] E) (flow : E →L[ℂ] E)
    (B : Matrix (Fin m) (Fin m) ℂ)
    (C Dmin h : ℝ) (hC : 0 ≤ C) (hD : 0 ≤ Dmin)
    (hViso : ∀ x, ‖V x‖ = ‖x‖)
    (hVadj : ∀ u : E, ‖V.adjoint u‖ ≤ ‖u‖)
    (hpoint : ∀ v : E, ‖flow v - sirkApprox V (matToCLM B) v‖ ≤ sirkBound C Dmin h ‖v‖ m)
    (hre : ∀ i j, 2 * (S : ℝ) * |(B i j).re| + 1 < (sys.modulus : ℝ))
    (him : ∀ i j, 2 * (S : ℝ) * |(B i j).im| + 1 < (sys.modulus : ℝ)) :
    ‖flow - sirkApprox V (matToCLM (crtQuantMatrix sys S B))‖ ≤
      sirkBound C Dmin h 1 m + (m : ℝ) / (S : ℝ) := by
  have hηB : ‖matToCLM B - matToCLM (crtQuantMatrix sys S B)‖ ≤ (m : ℝ) / (S : ℝ) :=
    crt_sqMatrix_opNorm_le sys hS B hre him
  exact sirk_max_error_crt V flow (matToCLM B) (matToCLM (crtQuantMatrix sys S B))
    C Dmin h ((m : ℝ) / (S : ℝ)) m hC hD hViso hVadj hpoint hηB

/-- Attaching explicit CRT precision `m / S` to `ChapterSirkEndToEnd.sirk_error_le_budget`. -/
theorem sirk_error_le_budget_crt {k m : ℕ} (sys : CrtSystem k) {S : ℕ} (hS : 0 < S)
    (V : EuclideanSpace ℂ (Fin m) →L[ℂ] E) (H R : E →L[ℂ] E) (z : ℂ)
    (B : EuclideanSpace ℂ (Fin m) →L[ℂ] EuclideanSpace ℂ (Fin m))
    (Bmat : Matrix (Fin m) (Fin m) ℂ) (ε : ℝ)
    (hVV : V.adjoint.comp V = ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin m)))
    (hViso : ∀ x, ‖V x‖ = ‖x‖)
    (hVadj : ∀ v : E, ‖V.adjoint v‖ ≤ ‖v‖)
    (hR : IsSelfAdjoint R)
    (hRright : (H - z • 1).comp R = ContinuousLinearMap.id ℂ E)
    (hBleft : B.comp (V.adjoint.comp ((H - z • 1).comp V)) =
      ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin m)))
    (hBhat : ‖B - matToCLM Bmat‖ ≤ sirkSolveBudget m ε)
    (hre : ∀ i j, 2 * (S : ℝ) * |(Bmat i j).re| + 1 < (sys.modulus : ℝ))
    (him : ∀ i j, 2 * (S : ℝ) * |(Bmat i j).im| + 1 < (sys.modulus : ℝ)) :
    ‖R - sirkApprox V (matToCLM (crtQuantMatrix sys S Bmat))‖ ≤
      sirkTransferBudget V H R z B + sirkTailBudget V R +
        (sirkSolveBudget m ε + (m : ℝ) / (S : ℝ)) := by
  have hcrt : ‖matToCLM Bmat - matToCLM (crtQuantMatrix sys S Bmat)‖ ≤ (m : ℝ) / (S : ℝ) :=
    crt_sqMatrix_opNorm_le sys hS Bmat hre him
  have htot : ‖B - matToCLM (crtQuantMatrix sys S Bmat)‖ ≤
      sirkSolveBudget m ε + (m : ℝ) / (S : ℝ) := by
    have hsplit : B - matToCLM (crtQuantMatrix sys S Bmat) =
        (B - matToCLM Bmat) + (matToCLM Bmat - matToCLM (crtQuantMatrix sys S Bmat)) := by
      abel
    rw [hsplit]
    exact le_trans (norm_add_le _ _) (add_le_add hBhat hcrt)
  exact sirk_error_le_budget V H R z B (matToCLM (crtQuantMatrix sys S Bmat)) m ε
    ((m : ℝ) / (S : ℝ)) hVV hViso hVadj hR hRright hBleft htot

/-- **Joint convergence in reduction order and CRT precision:** as `m → ∞` and the CRT scale
`S m` grows faster than `m` (with matching CRT modulus `P_m`), the combined real SIRK bound
`sirkBound C Dmin h 1 m + m / S m` converges to `0`. -/
theorem sirk_max_error_crt_tendsto_zero (C Dmin h : ℝ) (hh : 0 < h) (S : ℕ → ℕ)
    (hS : Tendsto (fun m : ℕ => (m : ℝ) / (S m : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun m : ℕ => sirkBound C Dmin h 1 m + (m : ℝ) / (S m : ℝ)) atTop (𝓝 0) := by
  have h1 := sirk_error_decay_exponential C Dmin h 1 hh
  simpa [add_zero] using h1.add hS

/-- **Arbitrarily small real SIRK error via non-ultrafinitist CRT precision:** for every entry
envelope `B ≥ 0` and target tolerance `ε > 0`, there exist a Krylov dimension `m`, a CRT system
`sys : CrtSystem k` exceeding the dynamic-range threshold, and a scale `S > 0` achieving total
real-plus-CRT error strictly below `ε`. -/
theorem exists_crt_precision_sirk_lt (C Dmin h B ε : ℝ)
    (hh : 0 < h) (_hB : 0 ≤ B) (hε : 0 < ε) :
    ∃ (m k : ℕ) (sys : CrtSystem k) (S : ℕ),
      0 < S ∧ 2 * (S : ℝ) * B + 1 < (sys.modulus : ℝ) ∧
        sirkBound C Dmin h 1 m + (m : ℝ) / (S : ℝ) < ε := by
  have hhalf : 0 < ε / 2 := by linarith
  have hev := sirk_error_tendsto_zero C Dmin h 1 hh hhalf
  rw [Filter.eventually_atTop] at hev
  obtain ⟨m, hm⟩ := hev
  have hm_lt : sirkBound C Dmin h 1 m < ε / 2 := (abs_lt.mp (hm m le_rfl)).2
  obtain ⟨S, hS_gt⟩ := exists_nat_gt (2 * (m : ℝ) / ε)
  have hS_pos : 0 < S := by
    by_contra h0
    have hSz : S = 0 := by omega
    rw [hSz, Nat.cast_zero] at hS_gt
    have hnn : 0 ≤ 2 * (m : ℝ) / ε := by positivity
    linarith
  have hmS_lt : (m : ℝ) / (S : ℝ) < ε / 2 := by
    have hSr : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr hS_pos
    rw [div_lt_iff₀ hSr]
    have hmul := mul_lt_mul_of_pos_right hS_gt hhalf
    have heq : 2 * (m : ℝ) / ε * (ε / 2) = (m : ℝ) := by
      field_simp [hε.ne']
    linarith
  obtain ⟨natB, hnatB⟩ := exists_nat_gt (2 * (S : ℝ) * B + 1)
  obtain ⟨k, sys, hmod⟩ := exists_crtSystem_gt natB
  have hmod_r : 2 * (S : ℝ) * B + 1 < (sys.modulus : ℝ) := by
    have hcast : (natB : ℝ) < (sys.modulus : ℝ) := Nat.cast_lt.mpr hmod
    linarith
  refine ⟨m, k, sys, S, hS_pos, hmod_r, ?_⟩
  linarith

/-- **Fixed-precision floor:** at any fixed CRT precision `S > 0`, the original SIRK error bound
with CRT dependence never drops below `1 / S` for `m ≥ 1`. -/
theorem sirk_fixed_precision_floor (C Dmin h : ℝ) (hC : 0 ≤ C) (hD : 0 ≤ Dmin)
    {S m : ℕ} (hS : 0 < S) (hm : 1 ≤ m) :
    1 / (S : ℝ) ≤ sirkBound C Dmin h 1 m + (m : ℝ) / (S : ℝ) := by
  have hSr : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr hS
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hdiv : 1 / (S : ℝ) ≤ (m : ℝ) / (S : ℝ) :=
    div_le_div_of_nonneg_right hm1 hSr.le
  have hsirk : 0 ≤ sirkBound C Dmin h 1 m := by
    unfold sirkBound
    have hexp : 0 < Real.exp (-(h * (m : ℝ))) := Real.exp_pos _
    positivity
  linarith

/-! ## 4. Bridge Between Original Real SIRK and Ultrafinitist `2M` `±1`-Commutator U-SIRK -/

/-- Embed a rational vector `Fin N → ℚ` isometrically into `EuclideanSpace ℂ (Fin N)`. -/
noncomputable def ratToEuclidC {N : ℕ} (v : Fin N → ℚ) : EuclideanSpace ℂ (Fin N) :=
  WithLp.toLp 2 (fun i => (v i : ℂ))

/-- Embed a rational matrix into a bounded linear map on `EuclideanSpace`. -/
noncomputable def ratMatToCLM {N m : ℕ} (A : Matrix (Fin N) (Fin m) ℚ) :
    EuclideanSpace ℂ (Fin m) →L[ℂ] EuclideanSpace ℂ (Fin N) :=
  matToCLM (A.map (algebraMap ℚ ℂ))

theorem norm_sq_ratToEuclidC {N : ℕ} (v : Fin N → ℚ) :
    ‖ratToEuclidC v‖ ^ 2 = (vecSqNorm v : ℝ) := by
  rw [ratToEuclidC, EuclideanSpace.norm_sq_eq]
  unfold vecSqNorm
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  change ‖((v i : ℝ) : ℂ)‖ ^ 2 = (v i : ℝ) ^ 2
  rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]

theorem norm_ratToEuclidC_eq_sqrt {N : ℕ} (v : Fin N → ℚ) :
    ‖ratToEuclidC v‖ = Real.sqrt (vecSqNorm v : ℝ) := by
  rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_ratToEuclidC]

theorem ratToEuclidC_sub {N : ℕ} (u v : Fin N → ℚ) :
    ratToEuclidC (u - v) = ratToEuclidC u - ratToEuclidC v := by
  ext i
  simp [ratToEuclidC]

theorem ratMatToCLM_apply {N m : ℕ} (A : Matrix (Fin N) (Fin m) ℚ) (v : Fin m → ℚ) :
    ratMatToCLM A (ratToEuclidC v) = ratToEuclidC (A.mulVec v) := by
  ext i
  simp [ratMatToCLM, ratToEuclidC, Matrix.mulVec, dotProduct]

theorem ratMatToCLM_adjoint {N m : ℕ} (A : Matrix (Fin N) (Fin m) ℚ) :
    (ratMatToCLM A).adjoint = ratMatToCLM Aᵀ := by
  ext x j
  have hinner := ContinuousLinearMap.adjoint_inner_right (ratMatToCLM A)
    (EuclideanSpace.single j (1 : ℂ)) x
  have hleft : inner ℂ (EuclideanSpace.single j (1 : ℂ)) ((ratMatToCLM A).adjoint x) =
      ((ratMatToCLM A).adjoint x).ofLp j := by
    rw [PiLp.inner_apply]
    simp
  have hsingle : (ratMatToCLM A) (EuclideanSpace.single j (1 : ℂ)) =
      WithLp.toLp 2 (fun i => ((A i j : ℚ) : ℂ)) := by
    ext i
    simp [ratMatToCLM]
  have hright : inner ℂ ((ratMatToCLM A) (EuclideanSpace.single j (1 : ℂ))) x =
      (ratMatToCLM Aᵀ x).ofLp j := by
    rw [hsingle, PiLp.inner_apply]
    have hconj : ∀ i : Fin N,
        inner ℂ ((A i j : ℚ) : ℂ) (x.ofLp i) =
          ((Aᵀ j i : ℚ) : ℂ) * x.ofLp i := by
      intro i
      simp only [Matrix.transpose_apply]
      rw [RCLike.inner_apply]
      have hrat : starRingEnd ℂ ((A i j : ℚ) : ℂ) = ((A i j : ℚ) : ℂ) := by
        change starRingEnd ℂ (((A i j : ℚ) : ℝ) : ℂ) = (((A i j : ℚ) : ℝ) : ℂ)
        exact Complex.conj_ofReal _
      rw [hrat, mul_comm]
    calc ∑ i : Fin N, inner ℂ ((A i j : ℚ) : ℂ) (x.ofLp i)
        = ∑ i : Fin N, ((Aᵀ j i : ℚ) : ℂ) * x.ofLp i :=
          Finset.sum_congr rfl fun i _ => hconj i
      _ = (ratMatToCLM Aᵀ x).ofLp j := by
          simp [ratMatToCLM, Matrix.mulVec, dotProduct]
  exact hleft.symm.trans (hinner.trans hright)

theorem ratMatToCLM_isometry {N m : ℕ} (V : Matrix (Fin N) (Fin m) ℚ) (hV : Vᵀ * V = 1) :
    ∀ x : EuclideanSpace ℂ (Fin m), ‖ratMatToCLM V x‖ = ‖x‖ := by
  intro x
  have hinner : inner ℂ (ratMatToCLM V x) (ratMatToCLM V x) = inner ℂ x x := by
    calc inner ℂ (ratMatToCLM V x) (ratMatToCLM V x)
        = inner ℂ ((ratMatToCLM V).adjoint (ratMatToCLM V x)) x :=
          (ContinuousLinearMap.adjoint_inner_left (ratMatToCLM V) _ _).symm
      _ = inner ℂ (ratMatToCLM (Vᵀ * V) x) x := by
          have hcomp : (ratMatToCLM V).adjoint (ratMatToCLM V x) = ratMatToCLM (Vᵀ * V) x := by
            rw [ratMatToCLM_adjoint]
            ext j
            simp [ratMatToCLM, Matrix.mulVec_mulVec]
          rw [hcomp]
      _ = inner ℂ x x := by
          rw [hV]
          have hid : ratMatToCLM (1 : Matrix (Fin m) (Fin m) ℚ) x = x := by
            ext j
            simp [ratMatToCLM]
          rw [hid]
  have hre_inner : ∀ {K : ℕ} (y : EuclideanSpace ℂ (Fin K)), (inner ℂ y y).re = ‖y‖ ^ 2 := by
    intro K y
    rw [PiLp.inner_apply, Complex.re_sum, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [RCLike.inner_apply, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  have hsq : ‖ratMatToCLM V x‖ ^ 2 = ‖x‖ ^ 2 := by
    have hl := congrArg Complex.re hinner
    simpa only [hre_inner] using hl
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

theorem ratMatToCLM_uSirkApprox {N m : ℕ} (V : Matrix (Fin N) (Fin m) ℚ)
    (ΨB : Matrix (Fin m) (Fin m) ℚ) (v : Fin N → ℚ) :
    sirkApprox (ratMatToCLM V) (ratMatToCLM ΨB) (ratToEuclidC v) =
      ratToEuclidC ((uSirkApprox V ΨB).mulVec v) := by
  have hVadj : (ratMatToCLM V).adjoint (ratToEuclidC v) = ratToEuclidC (Vᵀ.mulVec v) := by
    rw [ratMatToCLM_adjoint, ratMatToCLM_apply]
  rw [sirkApprox_apply, hVadj, ratMatToCLM_apply, ratMatToCLM_apply]
  unfold uSirkApprox
  simp only [Matrix.mul_assoc, Matrix.mulVec_mulVec]

/-- Lift the generic rational U-SIRK error bound `uSirk_error_bound` to complex Hilbert space
norms. -/
theorem uSirk_to_real_sirk_exact {N dim : ℕ}
    (V : Matrix (Fin N) (Fin dim) ℚ) (X ΨX : Matrix (Fin N) (Fin N) ℚ)
    (ΨB : Matrix (Fin dim) (Fin dim) ℚ)
    {r τ : ℚ} (k : ℕ) (v : Fin N → ℚ)
    (hV : Vᵀ * V = 1) (hX : OpBound X r) (hτ0 : 0 ≤ τ) (hq : τ * r < 1)
    (hΨX1 : (1 - τ • X) * ΨX = 1) (hΨX2 : ΨX * (1 - τ • X) = 1)
    (hΨB1 : (1 - τ • uCompress V X) * ΨB = 1) (hΨB2 : ΨB * (1 - τ • uCompress V X) = 1)
    (hK : InKrylovRange V X k v) :
    ‖ratMatToCLM ΨX (ratToEuclidC v) -
        sirkApprox (ratMatToCLM V) (ratMatToCLM ΨB) (ratToEuclidC v)‖ ≤
      ((2 * (τ * r) ^ k / (1 - τ * r)) : ℝ) * ‖ratToEuclidC v‖ := by
  have hus := uSirk_error_bound V X ΨX ΨB k v hV hX hτ0 hq hΨX1 hΨX2 hΨB1 hΨB2 hK
  rw [ratMatToCLM_apply, ratMatToCLM_uSirkApprox, ← ratToEuclidC_sub]
  have htr : (0 : ℚ) ≤ 2 * (τ * r) ^ k / (1 - τ * r) := by
    have h1 : 0 ≤ τ * r := mul_nonneg hτ0 hX.1
    have h2 : 0 < 1 - τ * r := sub_pos.mpr hq
    positivity
  have hsq : ‖ratToEuclidC (ΨX.mulVec v - (uSirkApprox V ΨB).mulVec v)‖ ^ 2 ≤
      (((2 * (τ * r) ^ k / (1 - τ * r)) : ℝ) * ‖ratToEuclidC v‖) ^ 2 := by
    have hrhs : (((2 * (τ * r) ^ k / (1 - τ * r)) : ℝ) * ‖ratToEuclidC v‖) ^ 2 =
        ((((2 * (τ * r) ^ k / (1 - τ * r)) ^ 2 * vecSqNorm v : ℚ) : ℝ)) := by
      rw [mul_pow, norm_sq_ratToEuclidC]
      push_cast
      rfl
    rw [norm_sq_ratToEuclidC, hrhs]
    exact_mod_cast hus
  have hnonneg : 0 ≤ ((2 * (τ * r) ^ k / (1 - τ * r)) : ℝ) * ‖ratToEuclidC v‖ :=
    mul_nonneg (by exact_mod_cast htr) (norm_nonneg _)
  exact (sq_le_sq₀ (norm_nonneg _) hnonneg).mp hsq

/-- Lift the `2M`-dimensional `±1`-commutator U-SIRK theorem `tent_uSirk_converges_to_M_tol`
(`1 / M` tolerance in `m = ⌊log₂ M⌋ + 3 ≤ M` Krylov steps) to the complex Hilbert-space
norm. -/
theorem tent_uSirk_to_real_sirk_exact (M dim : ℕ) (hM : 8 ≤ M)
    (V : Matrix (Fin (2 * M)) (Fin dim) ℚ)
    (ΨB : Matrix (Fin dim) (Fin dim) ℚ)
    (v : Fin (2 * M) → ℚ)
    (hV : Vᵀ * V = 1)
    (hΨB1 : (1 - (1 : ℚ) • uCompress V (tentShiftInvert M 2)) * ΨB = 1)
    (hΨB2 : ΨB * (1 - (1 : ℚ) • uCompress V (tentShiftInvert M 2)) = 1)
    (hK : InKrylovRange V (tentShiftInvert M 2) (Nat.log 2 M + 3) v) :
    ‖ratMatToCLM (tentShiftedProp M 2 1) (ratToEuclidC v) -
        sirkApprox (ratMatToCLM V) (ratMatToCLM ΨB) (ratToEuclidC v)‖ ≤
      (1 / (M : ℝ)) * ‖ratToEuclidC v‖ := by
  have htent := (tent_uSirk_converges_to_M_tol M dim hM V ΨB v hV hΨB1 hΨB2 hK).2
  rw [ratMatToCLM_apply, ratMatToCLM_uSirkApprox, ← ratToEuclidC_sub]
  have hsq : ‖ratToEuclidC ((tentShiftedProp M 2 1).mulVec v - (uSirkApprox V ΨB).mulVec v)‖ ^ 2 ≤
      ((1 / (M : ℝ)) * ‖ratToEuclidC v‖) ^ 2 := by
    have hrhs : ((1 / (M : ℝ)) * ‖ratToEuclidC v‖) ^ 2 =
        (((1 / (M : ℚ)) ^ 2 * vecSqNorm v : ℚ) : ℝ) := by
      rw [mul_pow, norm_sq_ratToEuclidC]
      push_cast
      rfl
    rw [norm_sq_ratToEuclidC, hrhs]
    exact_mod_cast htent
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq

/-- Quantize a real vector componentwise through CRT into `Fin N → ℚ`. -/
noncomputable def crtQuantRealVec {k N : ℕ} (sys : CrtSystem k) (S : ℕ)
    (v : Fin N → ℝ) : Fin N → ℚ :=
  fun i => crtDecodeRat sys S (crtEncodeReal sys S (v i))

theorem crtQuantRealVec_error_le {k N : ℕ} (sys : CrtSystem k) {S : ℕ} (hS : 0 < S)
    (v : Fin N → ℝ) (hrange : ∀ i, 2 * (S : ℝ) * |v i| + 1 < (sys.modulus : ℝ)) :
    ‖WithLp.toLp 2 (fun i => (v i : ℂ)) - ratToEuclidC (crtQuantRealVec sys S v)‖ ≤
      Real.sqrt (N : ℝ) / (2 * (S : ℝ)) := by
  have hSr : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr hS
  have hrhs : (N : ℝ) * (1 / (2 * (S : ℝ))) ^ 2 =
      (Real.sqrt (N : ℝ) / (2 * (S : ℝ))) ^ 2 := by
    conv_rhs => rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg N)]
    ring
  have hsq : ‖WithLp.toLp 2 (fun i => (v i : ℂ)) - ratToEuclidC (crtQuantRealVec sys S v)‖ ^ 2 ≤
      (Real.sqrt (N : ℝ) / (2 * (S : ℝ))) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    calc ∑ i : Fin N, ‖(v i : ℂ) - ((crtQuantRealVec sys S v i : ℝ) : ℂ)‖ ^ 2
        = ∑ i : Fin N, |v i - (crtQuantRealVec sys S v i : ℝ)| ^ 2 := by
          refine Finset.sum_congr rfl fun i _ => ?_
          have heq : (v i : ℂ) - ((crtQuantRealVec sys S v i : ℝ) : ℂ) =
              ((v i - (crtQuantRealVec sys S v i : ℝ) : ℝ) : ℂ) := by
            push_cast
            rfl
          rw [heq, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ ∑ _i : Fin N, (1 / (2 * (S : ℝ))) ^ 2 := by
          refine Finset.sum_le_sum fun i _ => ?_
          have hi := abs_sub_crtDecodeRat_le sys hS (v i) (hrange i)
          exact pow_le_pow_left₀ (abs_nonneg _) hi 2
      _ = (N : ℝ) * (1 / (2 * (S : ℝ))) ^ 2 := by simp
      _ = (Real.sqrt (N : ℝ) / (2 * (S : ℝ))) ^ 2 := hrhs
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq

/-- Exact CRT vector recovery for rational vectors whose denominators divide `S` within CRT
dynamic range. -/
theorem crtQuantRealVec_exact_of_rat {k N : ℕ} (sys : CrtSystem k) {S : ℕ} (hS : 0 < S)
    (vq : Fin N → ℚ) (hdvd : ∀ i, (vq i).den ∣ S)
    (hrange : ∀ i, 2 * (S : ℝ) * |(vq i : ℝ)| + 1 < (sys.modulus : ℝ)) :
    crtQuantRealVec sys S (fun i => (vq i : ℝ)) = vq := by
  ext i
  exact crtDecodeRat_crtEncodeReal_exact_of_rat sys hS (vq i) (hdvd i) (hrange i)

/-- **CRT bridge for the `2M`-dimensional `±1`-commutator U-SIRK:** bounds the real/complex
SIRK error against `flow` on any real input `v_real` by the ultrafinitist `2M` `±1`-commutator
U-SIRK bound `(1 / M) * ‖v_q‖` plus the CRT operator and seed mismatch `δ_op` and `δ_seed`. -/
theorem real_sirk_vs_ultrafinitist_crt_bridge {M dim : ℕ} (hM : 8 ≤ M)
    (flow : EuclideanSpace ℂ (Fin (2 * M)) →L[ℂ] EuclideanSpace ℂ (Fin (2 * M)))
    (V : Matrix (Fin (2 * M)) (Fin dim) ℚ)
    (ΨB : Matrix (Fin dim) (Fin dim) ℚ)
    (v_real : EuclideanSpace ℂ (Fin (2 * M))) (v_q : Fin (2 * M) → ℚ)
    (δ_op δ_seed : ℝ)
    (hV : Vᵀ * V = 1)
    (hΨB1 : (1 - (1 : ℚ) • uCompress V (tentShiftInvert M 2)) * ΨB = 1)
    (hΨB2 : ΨB * (1 - (1 : ℚ) • uCompress V (tentShiftInvert M 2)) = 1)
    (hK : InKrylovRange V (tentShiftInvert M 2) (Nat.log 2 M + 3) v_q)
    (hδ_op : ‖flow - ratMatToCLM (tentShiftedProp M 2 1)‖ ≤ δ_op)
    (hδ_seed : ‖v_real - ratToEuclidC v_q‖ ≤ δ_seed) :
    ‖flow v_real - sirkApprox (ratMatToCLM V) (ratMatToCLM ΨB) v_real‖ ≤
      (1 / (M : ℝ)) * ‖ratToEuclidC v_q‖ +
        δ_op * ‖v_real‖ +
          (‖ratMatToCLM (tentShiftedProp M 2 1)‖ +
            ‖sirkApprox (ratMatToCLM V) (ratMatToCLM ΨB)‖) * δ_seed := by
  set ΨX_c := ratMatToCLM (tentShiftedProp M 2 1)
  set A_c := sirkApprox (ratMatToCLM V) (ratMatToCLM ΨB)
  set v_c := ratToEuclidC v_q
  have hus := tent_uSirk_to_real_sirk_exact M dim hM V ΨB v_q hV hΨB1 hΨB2 hK
  have h1 : ‖(flow - ΨX_c) v_real‖ ≤ δ_op * ‖v_real‖ :=
    le_trans (ContinuousLinearMap.le_opNorm _ _) (mul_le_mul_of_nonneg_right hδ_op (norm_nonneg _))
  have h2 : ‖ΨX_c (v_real - v_c)‖ ≤ ‖ΨX_c‖ * δ_seed :=
    le_trans (ΨX_c.le_opNorm _) (mul_le_mul_of_nonneg_left hδ_seed (norm_nonneg _))
  have h3 : ‖A_c (v_c - v_real)‖ ≤ ‖A_c‖ * δ_seed := by
    have hrev : ‖v_c - v_real‖ ≤ δ_seed := by rwa [norm_sub_rev]
    exact le_trans (A_c.le_opNorm _) (mul_le_mul_of_nonneg_left hrev (norm_nonneg _))
  have hsplit : flow v_real - A_c v_real =
      (ΨX_c v_c - A_c v_c) + (flow - ΨX_c) v_real +
        ΨX_c (v_real - v_c) + A_c (v_c - v_real) := by
    simp only [ContinuousLinearMap.sub_apply, map_sub]
    abel
  rw [hsplit]
  have ha := norm_add_le ((ΨX_c v_c - A_c v_c) + (flow - ΨX_c) v_real + ΨX_c (v_real - v_c))
    (A_c (v_c - v_real))
  have hb := norm_add_le ((ΨX_c v_c - A_c v_c) + (flow - ΨX_c) v_real) (ΨX_c (v_real - v_c))
  have hc := norm_add_le (ΨX_c v_c - A_c v_c) ((flow - ΨX_c) v_real)
  linarith

/-- **Two-sided CRT comparison between real SIRK error and ultrafinitist U-SIRK error:**
bounds `|E_real - E_ultra|` explicitly in terms of the CRT operator discrepancy `δ_op`,
reduced-approximant discrepancy `δ_approx`, and seed mismatch `δ_seed`. -/
theorem real_vs_uSirk_error_diff_le {N dim : ℕ}
    (flow : EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N))
    (A_real : EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N))
    (ΨX : Matrix (Fin N) (Fin N) ℚ)
    (V_q : Matrix (Fin N) (Fin dim) ℚ) (ΨB_q : Matrix (Fin dim) (Fin dim) ℚ)
    (v_real : EuclideanSpace ℂ (Fin N)) (v_q : Fin N → ℚ)
    (δ_op δ_approx δ_seed : ℝ)
    (hδ_op : ‖flow - ratMatToCLM ΨX‖ ≤ δ_op)
    (hδ_approx : ‖A_real - sirkApprox (ratMatToCLM V_q) (ratMatToCLM ΨB_q)‖ ≤ δ_approx)
    (hδ_seed : ‖v_real - ratToEuclidC v_q‖ ≤ δ_seed) :
    |‖flow v_real - A_real v_real‖ -
        ‖ratMatToCLM ΨX (ratToEuclidC v_q) -
          sirkApprox (ratMatToCLM V_q) (ratMatToCLM ΨB_q) (ratToEuclidC v_q)‖| ≤
      δ_op * ‖v_real‖ + δ_approx * ‖v_real‖ +
        (‖ratMatToCLM ΨX‖ + ‖sirkApprox (ratMatToCLM V_q) (ratMatToCLM ΨB_q)‖) * δ_seed := by
  set ΨX_c := ratMatToCLM ΨX
  set A_c := sirkApprox (ratMatToCLM V_q) (ratMatToCLM ΨB_q)
  set v_c := ratToEuclidC v_q
  have hrev : |‖flow v_real - A_real v_real‖ - ‖ΨX_c v_c - A_c v_c‖| ≤
      ‖(flow v_real - A_real v_real) - (ΨX_c v_c - A_c v_c)‖ :=
    abs_norm_sub_norm_le _ _
  have hsplit : (flow v_real - A_real v_real) - (ΨX_c v_c - A_c v_c) =
      (flow - ΨX_c) v_real + (A_c - A_real) v_real +
        ΨX_c (v_real - v_c) + A_c (v_c - v_real) := by
    simp only [ContinuousLinearMap.sub_apply, map_sub]
    abel
  have h1 : ‖(flow - ΨX_c) v_real‖ ≤ δ_op * ‖v_real‖ :=
    le_trans (ContinuousLinearMap.le_opNorm _ _) (mul_le_mul_of_nonneg_right hδ_op (norm_nonneg _))
  have h2 : ‖(A_c - A_real) v_real‖ ≤ δ_approx * ‖v_real‖ := by
    have h' : ‖A_c - A_real‖ ≤ δ_approx := by rwa [norm_sub_rev]
    exact le_trans (ContinuousLinearMap.le_opNorm _ _)
      (mul_le_mul_of_nonneg_right h' (norm_nonneg _))
  have h3 : ‖ΨX_c (v_real - v_c)‖ ≤ ‖ΨX_c‖ * δ_seed :=
    le_trans (ΨX_c.le_opNorm _) (mul_le_mul_of_nonneg_left hδ_seed (norm_nonneg _))
  have h4 : ‖A_c (v_c - v_real)‖ ≤ ‖A_c‖ * δ_seed := by
    have h' : ‖v_c - v_real‖ ≤ δ_seed := by rwa [norm_sub_rev]
    exact le_trans (A_c.le_opNorm _) (mul_le_mul_of_nonneg_left h' (norm_nonneg _))
  have ha := norm_add_le ((flow - ΨX_c) v_real + (A_c - A_real) v_real + ΨX_c (v_real - v_c))
    (A_c (v_c - v_real))
  have hb := norm_add_le ((flow - ΨX_c) v_real + (A_c - A_real) v_real) (ΨX_c (v_real - v_c))
  have hc := norm_add_le ((flow - ΨX_c) v_real) ((A_c - A_real) v_real)
  rw [hsplit] at hrev
  linarith

/-- **Zero-error CRT specialization:** when the real operator, reduced approximant, and seed come
from rational `U-SMK` inputs whose CRT decoding at scale `S` is exact (`crtQuantRealVec`), the
original real SIRK error equals the ultrafinitist U-SIRK error identically. -/
theorem real_eq_uSirk_error_of_exact_crt {k N dim : ℕ} (sys : CrtSystem k) {S : ℕ} (hS : 0 < S)
    (ΨX : Matrix (Fin N) (Fin N) ℚ)
    (V_q : Matrix (Fin N) (Fin dim) ℚ) (ΨB_q : Matrix (Fin dim) (Fin dim) ℚ)
    (v_q : Fin N → ℚ)
    (hdvd : ∀ i, (v_q i).den ∣ S)
    (hrange : ∀ i, 2 * (S : ℝ) * |(v_q i : ℝ)| + 1 < (sys.modulus : ℝ)) :
    ‖ratMatToCLM ΨX (ratToEuclidC (crtQuantRealVec sys S (fun i => (v_q i : ℝ)))) -
        sirkApprox (ratMatToCLM V_q) (ratMatToCLM ΨB_q)
          (ratToEuclidC (crtQuantRealVec sys S (fun i => (v_q i : ℝ))))‖ =
      ‖ratMatToCLM ΨX (ratToEuclidC v_q) -
        sirkApprox (ratMatToCLM V_q) (ratMatToCLM ΨB_q) (ratToEuclidC v_q)‖ := by
  rw [crtQuantRealVec_exact_of_rat sys hS v_q hdvd hrange]

/-! ## 5. Concrete Kernel-Checked `M = 2` (`Fin 4`) `2M` U-SIRK CRT Witness -/

/-- Explicit 3-modulus CRT system `[3, 5, 7]` of total dynamic range `105`. -/
def crtSystem_3_5_7 : CrtSystem 3 where
  moduli := ![3, 5, 7]
  coprime := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · decide
    · decide
    · decide
    · exact absurd rfl hij
    · decide
    · decide
    · decide
    · exact absurd rfl hij
  moduli_ge_two := by
    intro i
    fin_cases i <;> decide

theorem crtSystem_3_5_7_modulus : crtSystem_3_5_7.modulus = 105 := by
  decide

/-- Exact CRT round-trip at scale `S = 4` (`P = 105`) for the `(0, 0)` Neumann–SIRK polynomial entry
`7 / 4` of the `M = 2` (`Fin 4`) `2M` `±1`-commutator U-SIRK witness (`tent_uSirk_m2_entry00`). -/
theorem crt_tent_m2_entry00_exact :
    crtDecodeRat crtSystem_3_5_7 4
      (crtEncodeReal crtSystem_3_5_7 4
        (((neumannPoly (tentShiftInvert 2 2) 1 3 0 0 : ℚ) : ℝ))) = 7 / 4 := by
  rw [tent_uSirk_m2_entry00]
  refine crtDecodeRat_crtEncodeReal_exact_of_rat crtSystem_3_5_7 (S := 4) (by omega) (7 / 4) ?_ ?_
  · norm_num
  · rw [crtSystem_3_5_7_modulus]
    norm_num

end BookProof.SirkCrtPrecision
