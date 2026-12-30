import BookProof.Phi4.ChapterScalarPairedDyBridge

/-!
# Fixed-grid dyadic intervals for paired-response charge certificates

A value is represented on the fixed grid `2 ^ boxScale`.  Real and complex
intervals enclose exact dyadic values; all operations round outward.
-/

namespace BookProof.Phi4.PairedAction

open BookProof.Phi4
open BookProof.Phi4.LiveMatrix
open scoped BigOperators

/-- Grid denominator exponent. -/
abbrev boxScale : ℕ := 256

/-- Grid denominator as an integer. -/
def boxDen : Int := (2 : Int) ^ boxScale

lemma boxDen_pos : (0 : Int) < boxDen := by
  unfold boxDen
  positivity

/-- A fixed-grid dyadic number `n / 2^boxScale`. -/
abbrev GridInt := Int

noncomputable def gridReal (x : GridInt) : ℝ := (x : ℝ) / (boxDen : ℝ)

lemma floor_div_le_real (a : Int) {d : Int} (hd : 0 < d) :
    (((a / d : Int) : ℝ)) ≤ (a : ℝ) / (d : ℝ) := by
  have hmul : ((a / d : Int) : ℝ) * (d : ℝ) ≤ (a : ℝ) := by
    have h := Int.ediv_mul_le a (ne_of_gt hd)
    exact_mod_cast h
  rw [le_div_iff₀ (by exact_mod_cast hd)]
  exact hmul

lemma ceil_div_ge_real (a : Int) {d : Int} (hd : 0 < d) :
    (a : ℝ) / (d : ℝ) ≤ (((-((-a) / d) : Int) : ℝ)) := by
  have h := Int.ediv_mul_le (-a) (ne_of_gt hd)
  have hR : (((-a) / d : Int) : ℝ) * (d : ℝ) ≤ -(a : ℝ) := by
    have h' : (((-a) / d : Int) : ℝ) * (d : ℝ) ≤ ((-a : Int) : ℝ) := by
      exact_mod_cast h
    simpa using h'
  have hmul : (a : ℝ) ≤ (-(((-a) / d : Int) : ℝ)) * (d : ℝ) := by linarith
  have hcast : (((-((-a) / d) : Int) : ℝ)) = -(((-a) / d : Int) : ℝ) := by
    push_cast
    ring
  rw [div_le_iff₀ (by exact_mod_cast hd), hcast]
  exact hmul

/-- Downward rounding of a grid numerator product to the fixed grid. -/
def gmDown (a b : GridInt) : GridInt := (a * b) / boxDen

/-- Upward rounding of a grid numerator product to the fixed grid. -/
def gmUp (a b : GridInt) : GridInt := -((-(a * b)) / boxDen)

lemma gmDown_mul_le (a b : GridInt) :
    gridReal (gmDown a b) ≤ gridReal a * gridReal b := by
  unfold gmDown gridReal
  have hb := floor_div_le_real (a * b) boxDen_pos
  have hdR : (0 : ℝ) < (boxDen : ℝ) := by exact_mod_cast boxDen_pos
  have hfl : (((a * b) / boxDen : Int) : ℝ) / (boxDen : ℝ) ≤
      ((a : ℝ) * (b : ℝ)) / ((boxDen : ℝ) ^ 2) := by
    have := div_le_div_of_nonneg_right hb (le_of_lt hdR)
    simpa [div_eq_mul_inv, pow_two, mul_assoc] using this
  calc (((a * b) / boxDen : Int) : ℝ) / (boxDen : ℝ)
      ≤ ((a : ℝ) * (b : ℝ)) / ((boxDen : ℝ) ^ 2) := hfl
    _ = ((a : ℝ) / (boxDen : ℝ)) * ((b : ℝ) / (boxDen : ℝ)) := by
        field_simp

lemma mul_le_gmUp (a b : GridInt) :
    gridReal a * gridReal b ≤ gridReal (gmUp a b) := by
  unfold gmUp gridReal
  have hb := ceil_div_ge_real (a * b) boxDen_pos
  have hdR : (0 : ℝ) < (boxDen : ℝ) := by exact_mod_cast boxDen_pos
  have hfl : ((a : ℝ) * (b : ℝ)) / ((boxDen : ℝ) ^ 2) ≤
      (((-((-(a * b)) / boxDen)) : Int) : ℝ) / (boxDen : ℝ) := by
    have := div_le_div_of_nonneg_right hb (le_of_lt hdR)
    simpa [div_eq_mul_inv, pow_two, mul_assoc] using this
  calc ((a : ℝ) / (boxDen : ℝ)) * ((b : ℝ) / (boxDen : ℝ))
      = ((a : ℝ) * (b : ℝ)) / ((boxDen : ℝ) ^ 2) := by field_simp
    _ ≤ _ := hfl

/-- Closed real interval on the fixed grid. -/
structure RIv where
  lo : GridInt
  hi : GridInt
  deriving DecidableEq

def RIv.Mem (I : RIv) (x : ℝ) : Prop :=
  gridReal I.lo ≤ x ∧ x ≤ gridReal I.hi

def RIv.exact (n : GridInt) : RIv := ⟨n, n⟩
def RIv.zero : RIv := RIv.exact 0
def RIv.ofInt (n : GridInt) : RIv := RIv.exact (n * boxDen)
def RIv.one : RIv := RIv.ofInt 1

def RIv.ofRatDiv (a : Int) {d : Nat} (hd : 0 < d) : RIv :=
  ⟨(a * boxDen) / (d : Int),
   -((-(a * boxDen)) / (d : Int))⟩

@[simp] lemma gridReal_zero : gridReal 0 = 0 := by simp [gridReal]
@[simp] lemma gridReal_one : gridReal boxDen = 1 := by
  unfold gridReal
  have hd : (boxDen : ℝ) ≠ 0 := by exact_mod_cast ne_of_gt boxDen_pos
  field_simp [hd]

lemma RIv.ofRatDiv_mem (a : Int) {d : Nat} (hd : 0 < d) :
    (RIv.ofRatDiv a hd).Mem ((a : ℝ) / (d : ℝ)) := by
  unfold RIv.ofRatDiv RIv.Mem gridReal
  have hdI : (0 : Int) < (d : Int) := by exact_mod_cast hd
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hbd : (0 : ℝ) < (boxDen : ℝ) := by exact_mod_cast boxDen_pos
  have h1 := floor_div_le_real (a * boxDen) hdI
  have h2 := ceil_div_ge_real (a * boxDen) hdI
  constructor
  · have h1' : (((a * boxDen) / (d : Int) : Int) : ℝ) ≤
        ((a : ℝ) * (boxDen : ℝ)) / (d : ℝ) := by simpa using h1
    have : (a : ℝ) * (boxDen : ℝ) / (d : ℝ) / (boxDen : ℝ) =
        (a : ℝ) / (d : ℝ) := by field_simp
    calc (((a * boxDen) / (d : Int) : Int) : ℝ) / (boxDen : ℝ)
        ≤ (((a : ℝ) * (boxDen : ℝ)) / (d : ℝ)) / (boxDen : ℝ) := by
          exact div_le_div_of_nonneg_right h1' (le_of_lt hbd)
      _ = (a : ℝ) / (d : ℝ) := this
  · have h2' : ((a : ℝ) * (boxDen : ℝ)) / (d : ℝ) ≤
        (((-((-(a * boxDen)) / (d : Int))) : Int) : ℝ) := by simpa using h2
    have : (a : ℝ) * (boxDen : ℝ) / (d : ℝ) / (boxDen : ℝ) =
        (a : ℝ) / (d : ℝ) := by field_simp
    calc (a : ℝ) / (d : ℝ)
        = (((a : ℝ) * (boxDen : ℝ)) / (d : ℝ)) / (boxDen : ℝ) := this.symm
      _ ≤ (((-((-(a * boxDen)) / (d : Int))) : Int) : ℝ) / (boxDen : ℝ) := by
          exact div_le_div_of_nonneg_right h2' (le_of_lt hbd)

def RIv.neg (I : RIv) : RIv := ⟨-I.hi, -I.lo⟩
def RIv.sub (I J : RIv) : RIv := ⟨I.lo - J.hi, I.hi - J.lo⟩
def RIv.add (I J : RIv) : RIv := ⟨I.lo + J.lo, I.hi + J.hi⟩

@[simp] lemma gridReal_sub (a b : GridInt) :
    gridReal (a - b) = gridReal a - gridReal b := by
  simp [gridReal, sub_div]

@[simp] lemma gridReal_add (a b : GridInt) :
    gridReal (a + b) = gridReal a + gridReal b := by
  simp [gridReal, add_div]

@[simp] lemma gridReal_neg (a : GridInt) :
    gridReal (-a) = -gridReal a := by
  simp [gridReal, neg_div]

lemma gridReal_mono {a b : GridInt} (h : a ≤ b) : gridReal a ≤ gridReal b := by
  unfold gridReal
  have hd : (0 : ℝ) < (boxDen : ℝ) := by exact_mod_cast boxDen_pos
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (le_of_lt hd)

@[simp] lemma gridReal_min (a b : GridInt) :
    gridReal (min a b) = min (gridReal a) (gridReal b) := by
  by_cases h : a ≤ b
  · rw [min_eq_left h, min_eq_left (gridReal_mono h)]
  · have h' : b ≤ a := le_of_not_ge h
    rw [min_eq_right h', min_eq_right (gridReal_mono h')]

@[simp] lemma gridReal_max (a b : GridInt) :
    gridReal (max a b) = max (gridReal a) (gridReal b) := by
  by_cases h : a ≤ b
  · rw [max_eq_right h, max_eq_right (gridReal_mono h)]
  · have h' : b ≤ a := le_of_not_ge h
    rw [max_eq_left h', max_eq_left (gridReal_mono h')]

def RIv.mul (I J : RIv) : RIv :=
  ⟨min (min (gmDown I.lo J.lo) (gmDown I.lo J.hi))
      (min (gmDown I.hi J.lo) (gmDown I.hi J.hi)),
   max (max (gmUp I.lo J.lo) (gmUp I.lo J.hi))
      (max (gmUp I.hi J.lo) (gmUp I.hi J.hi))⟩

lemma RIv.mem_add {I J : RIv} {x y : ℝ}
    (hx : I.Mem x) (hy : J.Mem y) : (RIv.add I J).Mem (x + y) := by
  constructor
  · simp only [RIv.add, RIv.Mem, gridReal_add] at *
    linarith [hx.1, hy.1]
  · simp only [RIv.add, RIv.Mem, gridReal_add] at *
    linarith [hx.2, hy.2]

lemma RIv.mem_sub {I J : RIv} {x y : ℝ}
    (hx : I.Mem x) (hy : J.Mem y) : (RIv.sub I J).Mem (x - y) := by
  constructor
  · simp only [RIv.sub, RIv.Mem, gridReal_sub] at *
    linarith [hx.1, hy.2]
  · simp only [RIv.sub, RIv.Mem, gridReal_sub] at *
    linarith [hx.2, hy.1]

lemma RIv.mem_neg {I : RIv} {x : ℝ} (hx : I.Mem x) : (RIv.neg I).Mem (-x) := by
  constructor
  · simp only [RIv.neg, RIv.Mem, gridReal_neg] at *
    linarith [hx.2]
  · simp only [RIv.neg, RIv.Mem, gridReal_neg] at *
    linarith [hx.1]

private lemma min_le_min_of_le {a b c d : ℝ} (h1 : a ≤ c) (h2 : b ≤ d) :
    min a b ≤ min c d := by
  rcases le_total c d with h | h
  · rw [min_eq_left h]
    exact le_trans (min_le_left _ _) h1
  · rw [min_eq_right h]
    exact le_trans (min_le_right _ _) h2

private lemma max_le_max_of_le {a b c d : ℝ} (h1 : a ≤ c) (h2 : b ≤ d) :
    max a b ≤ max c d :=
  max_le (le_trans h1 (le_max_left _ _)) (le_trans h2 (le_max_right _ _))

private lemma mul_bracket_left (c ylo y yhi : ℝ) (h1 : ylo ≤ y) (h2 : y ≤ yhi) :
    min (c * ylo) (c * yhi) ≤ c * y ∧ c * y ≤ max (c * ylo) (c * yhi) := by
  rcases le_total 0 c with hc | hc
  · exact ⟨le_trans (min_le_left _ _) (by nlinarith),
      le_trans (by nlinarith) (le_max_right _ _)⟩
  · exact ⟨le_trans (min_le_right _ _) (by nlinarith),
      le_trans (by nlinarith) (le_max_left _ _)⟩

private lemma mul_bracket_right (xlo x xhi c : ℝ) (h1 : xlo ≤ x) (h2 : x ≤ xhi) :
    min (xlo * c) (xhi * c) ≤ x * c ∧ x * c ≤ max (xlo * c) (xhi * c) := by
  rcases le_total 0 c with hc | hc
  · exact ⟨le_trans (min_le_left _ _) (by nlinarith),
      le_trans (by nlinarith) (le_max_right _ _)⟩
  · exact ⟨le_trans (min_le_right _ _) (by nlinarith),
      le_trans (by nlinarith) (le_max_left _ _)⟩

lemma RIv.mem_mul {I J : RIv} {x y : ℝ}
    (hx : I.Mem x) (hy : J.Mem y) : (RIv.mul I J).Mem (x * y) := by
  set a1 := gridReal I.lo
  set a2 := gridReal I.hi
  set b1 := gridReal J.lo
  set b2 := gridReal J.hi
  have hc1 : gridReal (gmDown I.lo J.lo) ≤ a1 * b1 := gmDown_mul_le I.lo J.lo
  have hc2 : gridReal (gmDown I.lo J.hi) ≤ a1 * b2 := gmDown_mul_le I.lo J.hi
  have hc3 : gridReal (gmDown I.hi J.lo) ≤ a2 * b1 := gmDown_mul_le I.hi J.lo
  have hc4 : gridReal (gmDown I.hi J.hi) ≤ a2 * b2 := gmDown_mul_le I.hi J.hi
  have hd1 : a1 * b1 ≤ gridReal (gmUp I.lo J.lo) := mul_le_gmUp I.lo J.lo
  have hd2 : a1 * b2 ≤ gridReal (gmUp I.lo J.hi) := mul_le_gmUp I.lo J.hi
  have hd3 : a2 * b1 ≤ gridReal (gmUp I.hi J.lo) := mul_le_gmUp I.hi J.lo
  have hd4 : a2 * b2 ≤ gridReal (gmUp I.hi J.hi) := mul_le_gmUp I.hi J.hi
  have hlow1 := mul_bracket_left a1 b1 y b2 hy.1 hy.2
  have hlow2 := mul_bracket_left a2 b1 y b2 hy.1 hy.2
  have hlowx := mul_bracket_right a1 x a2 y hx.1 hx.2
  have hupper1 := mul_bracket_left a1 b1 y b2 hy.1 hy.2
  have hupper2 := mul_bracket_left a2 b1 y b2 hy.1 hy.2
  have hupperx := mul_bracket_right a1 x a2 y hx.1 hx.2
  constructor
  · have hdown : gridReal (RIv.mul I J).lo ≤
        min (min (a1 * b1) (a1 * b2)) (min (a2 * b1) (a2 * b2)) := by
      unfold RIv.mul
      simp only [gridReal_min]
      apply min_le_min_of_le <;> apply min_le_min_of_le
      · exact hc1
      · exact hc2
      · exact hc3
      · exact hc4
    have hmin := min_le_min_of_le hlow1.1 hlow2.1
    exact le_trans hdown (le_trans hmin hlowx.1)
  · have hup : max (max (a1 * b1) (a1 * b2)) (max (a2 * b1) (a2 * b2)) ≤
        gridReal (RIv.mul I J).hi := by
      unfold RIv.mul
      simp only [gridReal_max]
      apply max_le_max_of_le <;> apply max_le_max_of_le
      · exact hd1
      · exact hd2
      · exact hd3
      · exact hd4
    have hmid := max_le_max_of_le hupper1.2 hupper2.2
    have h1 : x * y ≤ max (max (a1 * b1) (a1 * b2))
        (max (a2 * b1) (a2 * b2)) :=
      le_trans hupperx.2 hmid
    exact le_trans h1 hup


def RIv.divNat (I : RIv) (d : Nat) (hd : 0 < d) : RIv :=
  ⟨I.lo / (d : Int), -((-(I.hi)) / (d : Int))⟩

lemma RIv.divNat_mem {I : RIv} {x : ℝ} (hx : I.Mem x)
    {d : Nat} (hd : 0 < d) : (RIv.divNat I d hd).Mem (x / (d : ℝ)) := by
  have hdI : (0 : Int) < (d : Int) := by exact_mod_cast hd
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hbd : (0 : ℝ) < (boxDen : ℝ) := by exact_mod_cast boxDen_pos
  constructor
  · have hfloor := floor_div_le_real I.lo hdI
    have h1 : gridReal (I.lo / (d : Int)) ≤ gridReal I.lo / (d : ℝ) := by
      unfold gridReal
      have hfloor' : (((I.lo / (d : Int)) : Int) : ℝ) ≤ (I.lo : ℝ) / (d : ℝ) := by
        simpa using hfloor
      calc (((I.lo / (d : Int)) : Int) : ℝ) / (boxDen : ℝ)
          ≤ ((I.lo : ℝ) / (d : ℝ)) / (boxDen : ℝ) :=
            div_le_div_of_nonneg_right hfloor' (le_of_lt hbd)
        _ = (I.lo : ℝ) / (boxDen : ℝ) / (d : ℝ) := by field_simp
    refine le_trans h1 ?_
    exact div_le_div_of_nonneg_right hx.1 (le_of_lt hdR) |>.trans_eq (by field_simp)
  · have hceil := ceil_div_ge_real I.hi hdI
    have h2 : gridReal I.hi / (d : ℝ) ≤ gridReal (-((-(I.hi)) / (d : Int))) := by
      unfold gridReal
      have hceil' : (I.hi : ℝ) / (d : ℝ) ≤
          (((-((-(I.hi)) / (d : Int))) : Int) : ℝ) := by simpa using hceil
      calc ((I.hi : ℝ) / (boxDen : ℝ)) / (d : ℝ)
          = ((I.hi : ℝ) / (d : ℝ)) / (boxDen : ℝ) := by field_simp
        _ ≤ (((-((-(I.hi)) / (d : Int))) : Int) : ℝ) / (boxDen : ℝ) :=
            div_le_div_of_nonneg_right hceil' (le_of_lt hbd)
    refine le_trans ?_ h2
    exact div_le_div_of_nonneg_right hx.2 (le_of_lt hdR) |>.trans_eq (by field_simp)

structure CIv where
  re : RIv
  im : RIv
  deriving DecidableEq

def CIv.Mem (B : CIv) (z : ℂ) : Prop :=
  B.re.Mem z.re ∧ B.im.Mem z.im

def CIv.zero : CIv := ⟨RIv.zero, RIv.zero⟩
def CIv.one : CIv := ⟨RIv.one, RIv.zero⟩
def CIv.ofReal (I : RIv) : CIv := ⟨I, RIv.zero⟩

def CIv.add (A B : CIv) : CIv :=
  ⟨A.re.add B.re, A.im.add B.im⟩

def CIv.sub (A B : CIv) : CIv :=
  ⟨A.re.sub B.re, A.im.sub B.im⟩

def CIv.neg (A : CIv) : CIv :=
  ⟨A.re.neg, A.im.neg⟩

def CIv.mul (A B : CIv) : CIv :=
  ⟨(A.re.mul B.re).sub (A.im.mul B.im),
   (A.re.mul B.im).add (A.im.mul B.re)⟩

def CIv.divNat (A : CIv) (d : Nat) (hd : 0 < d) : CIv :=
  ⟨A.re.divNat d hd, A.im.divNat d hd⟩

lemma CIv.mem_zero : CIv.zero.Mem 0 := by
  unfold CIv.Mem CIv.zero RIv.zero RIv.exact RIv.Mem
  simp [gridReal_zero]

lemma CIv.mem_one : CIv.one.Mem 1 := by
  unfold CIv.Mem CIv.one
  constructor
  · have h : (RIv.ofInt 1).Mem 1 := by
      unfold RIv.ofInt RIv.exact RIv.Mem
      simp [gridReal_one]
    simpa using h
  · unfold RIv.zero RIv.exact RIv.Mem
    simp [gridReal_zero]

lemma CIv.mem_ofReal {I : RIv} {x : ℝ} (hx : I.Mem x) :
    (CIv.ofReal I).Mem (x : ℂ) := by
  constructor
  · simpa [CIv.ofReal, CIv.Mem] using hx
  · simpa [CIv.ofReal, CIv.Mem, RIv.zero, RIv.exact, RIv.Mem, gridReal_zero]

lemma CIv.mem_add {A B : CIv} {z w : ℂ}
    (hz : A.Mem z) (hw : B.Mem w) : (A.add B).Mem (z + w) := by
  constructor
  · simpa [CIv.add, CIv.Mem, Complex.add_re] using RIv.mem_add hz.1 hw.1
  · simpa [CIv.add, CIv.Mem, Complex.add_im] using RIv.mem_add hz.2 hw.2

lemma CIv.mem_sub {A B : CIv} {z w : ℂ}
    (hz : A.Mem z) (hw : B.Mem w) : (A.sub B).Mem (z - w) := by
  constructor
  · simpa [CIv.sub, CIv.Mem, Complex.sub_re] using RIv.mem_sub hz.1 hw.1
  · simpa [CIv.sub, CIv.Mem, Complex.sub_im] using RIv.mem_sub hz.2 hw.2

lemma CIv.mem_neg {A : CIv} {z : ℂ} (hz : A.Mem z) : A.neg.Mem (-z) := by
  constructor
  · simpa [CIv.neg, CIv.Mem, Complex.neg_re] using RIv.mem_neg hz.1
  · simpa [CIv.neg, CIv.Mem, Complex.neg_im] using RIv.mem_neg hz.2

lemma CIv.mem_mul {A B : CIv} {z w : ℂ}
    (hz : A.Mem z) (hw : B.Mem w) : (A.mul B).Mem (z * w) := by
  constructor
  · have h1 := RIv.mem_sub (RIv.mem_mul hz.1 hw.1) (RIv.mem_mul hz.2 hw.2)
    simpa [CIv.mul, CIv.Mem, Complex.mul_re] using h1
  · have h1 := RIv.mem_add (RIv.mem_mul hz.1 hw.2) (RIv.mem_mul hz.2 hw.1)
    simpa [CIv.mul, CIv.Mem, Complex.mul_im] using h1

lemma CIv.mem_divNat {A : CIv} {z : ℂ} (hz : A.Mem z)
    {d : Nat} (hd : 0 < d) : (A.divNat d hd).Mem (z / (d : ℂ)) := by
  constructor
  · have h := RIv.divNat_mem hz.1 hd
    simpa [CIv.divNat, CIv.Mem, Complex.div_ofNat_re] using h
  · have h := RIv.divNat_mem hz.2 hd
    simpa [CIv.divNat, CIv.Mem, Complex.div_ofNat_im] using h

def isum : (n : Nat) → (Fin n → CIv) → CIv
  | 0, _ => CIv.zero
  | k + 1, f => (isum k (fun i => f i.castSucc)).add (f (Fin.last k))

lemma isum_mem : ∀ {n : Nat} (f : Fin n → CIv) (z : Fin n → ℂ),
    (∀ i, (f i).Mem (z i)) → (isum n f).Mem (∑ i, z i) := by
  intro n
  induction n with
  | zero =>
      intro f z hz
      simpa [isum] using CIv.mem_zero
  | succ k ih =>
      intro f z hz
      have hrec := ih (fun i : Fin k => f i.castSucc)
        (fun i : Fin k => z i.castSucc) (fun i => hz i.castSucc)
      have hsum : (∑ i : Fin (k + 1), z i) =
          (∑ i : Fin k, z i.castSucc) + z (Fin.last k) := by
        rw [Fin.sum_univ_castSucc]
      rw [hsum]
      simpa [isum] using CIv.mem_add hrec (hz (Fin.last k))

def cMatMul {m n p : Nat} (A : Fin m → Fin n → CIv)
    (B : Fin n → Fin p → CIv) : Fin m → Fin p → CIv :=
  fun i j => isum n (fun k => (A i k).mul (B k j))

lemma cMatMul_mem {m n p : Nat} (A : Fin m → Fin n → CIv)
    (B : Fin n → Fin p → CIv) (C : Mat m n) (D : Mat n p)
    (hA : ∀ i j, (A i j).Mem (BookProof.Phi4.MomRankTwo.toCMat C i j))
    (hB : ∀ i j, (B i j).Mem (BookProof.Phi4.MomRankTwo.toCMat D i j)) :
    ∀ i j, (cMatMul A B i j).Mem (BookProof.Phi4.MomRankTwo.toCMat (C * D) i j) := by
  intro i j
  have hsum := isum_mem (n := n) (fun k => (A i k).mul (B k j))
    (fun k => BookProof.Phi4.MomRankTwo.toCMat C i k *
      BookProof.Phi4.MomRankTwo.toCMat D k j)
    (fun k => CIv.mem_mul (hA i k) (hB k j))
  have hmul := BookProof.Phi4.MomRankTwo.toCMat_mul C D
  have hentry : BookProof.Phi4.MomRankTwo.toCMat (C * D) i j =
      ∑ k, BookProof.Phi4.MomRankTwo.toCMat C i k * BookProof.Phi4.MomRankTwo.toCMat D k j := by
    rw [hmul]
    rfl
  rw [hentry]
  exact hsum

def cMatVec {m n : Nat} (A : Fin m → Fin n → CIv)
    (v : Fin n → CIv) : Fin m → CIv :=
  fun i => isum n (fun k => (A i k).mul (v k))

lemma cMatVec_mem {m n : Nat} (A : Fin m → Fin n → CIv)
    (v : Fin n → CIv) (C : Mat m n) (w : Fin n → QI)
    (hA : ∀ i j, (A i j).Mem (BookProof.Phi4.MomRankTwo.toCMat C i j))
    (hv : ∀ j, (v j).Mem (toCVec w j)) :
    ∀ i, (cMatVec A v i).Mem ((BookProof.Phi4.MomRankTwo.toCMat C).mulVec (toCVec w) i) := by
  intro i
  have hsum := isum_mem (n := n) (fun k => (A i k).mul (v k))
    (fun k => BookProof.Phi4.MomRankTwo.toCMat C i k * toCVec w k)
    (fun k => CIv.mem_mul (hA i k) (hv k))
  simpa [Matrix.mulVec, dotProduct, cMatVec] using hsum


def dyToRIv (x : Dy) : RIv :=
  if h : x.e ≤ boxScale then
    let k : Int := x.n * (2 : Int) ^ (boxScale - x.e)
    RIv.exact k
  else
    ⟨x.n / (2 : Int) ^ (x.e - boxScale),
     -((-(x.n)) / (2 : Int) ^ (x.e - boxScale))⟩

lemma dy_toRat_real (x : Dy) :
    ((x.toRat : ℚ) : ℝ) = (x.n : ℝ) / (2 : ℝ) ^ x.e := by
  unfold Dy.toRat
  push_cast
  ring

lemma dyToRIv_mem (x : Dy) : (dyToRIv x).Mem (x.toRat : ℝ) := by
  unfold dyToRIv
  split
  · rename_i h
    unfold RIv.exact RIv.Mem gridReal
    rw [dy_toRat_real]
    have hbd : (boxDen : ℝ) = (2 : ℝ) ^ boxScale := by
      unfold boxDen
      norm_num
    have hcast : (((x.n * (2 : Int) ^ (boxScale - x.e) : Int) : ℝ)) =
        (x.n : ℝ) * (2 : ℝ) ^ (boxScale - x.e) := by
      push_cast
      ring
    rw [hcast, hbd]
    have hpow2 : (2 : ℝ) ^ boxScale =
        (2 : ℝ) ^ (boxScale - x.e) * (2 : ℝ) ^ x.e := by
      rw [← pow_add]
      congr 1
      omega
    rw [hpow2]
    have hne2 : (2 : ℝ) ^ (boxScale - x.e) ≠ 0 := by positivity
    constructor
    · field_simp
    · field_simp
  · rename_i h
    unfold RIv.Mem gridReal
    rw [dy_toRat_real]
    have hpow_gt : boxScale < x.e := by omega
    let d : Int := (2 : Int) ^ (x.e - boxScale)
    have hdI : (0 : Int) < d := by
      unfold d
      positivity
    have hbd : (boxDen : ℝ) = (2 : ℝ) ^ boxScale := by
      unfold boxDen
      norm_num
    have hdR : (d : ℝ) = (2 : ℝ) ^ (x.e - boxScale) := by
      unfold d
      push_cast
      ring
    have htarget : ((x.n : ℝ) / ((d : ℝ) * (2 : ℝ) ^ boxScale)) =
        (x.n : ℝ) / (2 : ℝ) ^ x.e := by
      have hpow : (2 : ℝ) ^ x.e =
          (2 : ℝ) ^ (x.e - boxScale) * (2 : ℝ) ^ boxScale := by
        rw [← pow_add]
        congr 1
        omega
      rw [hpow, hdR]
    have h1 := floor_div_le_real x.n hdI
    have h2 := ceil_div_ge_real x.n hdI
    constructor
    · dsimp only
      change (((x.n / d : Int) : ℝ)) / (boxDen : ℝ) ≤ (x.n : ℝ) / (2 : ℝ) ^ x.e
      rw [← htarget, hbd]
      have h1' : (((x.n / d : Int) : ℝ)) ≤ (x.n : ℝ) / (d : ℝ) := by simpa using h1
      calc (((x.n / d : Int) : ℝ)) / (2 : ℝ) ^ boxScale
          ≤ ((x.n : ℝ) / (d : ℝ)) / (2 : ℝ) ^ boxScale := by
            exact div_le_div_of_nonneg_right h1' (by positivity)
        _ = (x.n : ℝ) / ((d : ℝ) * (2 : ℝ) ^ boxScale) := by field_simp
    · dsimp only
      change (x.n : ℝ) / (2 : ℝ) ^ x.e ≤
        (((-((-(x.n)) / d) : Int) : ℝ)) / (boxDen : ℝ)
      rw [← htarget, hbd]
      have h2' : (x.n : ℝ) / (d : ℝ) ≤
          (((-((-(x.n)) / d) : Int) : ℝ)) := by simpa using h2
      calc (x.n : ℝ) / ((d : ℝ) * (2 : ℝ) ^ boxScale)
          = ((x.n : ℝ) / (d : ℝ)) / (2 : ℝ) ^ boxScale := by field_simp
        _ ≤ (((-((-(x.n)) / d) : Int) : ℝ)) / (2 : ℝ) ^ boxScale := by
            exact div_le_div_of_nonneg_right h2' (by positivity)

def dycToCIv (z : DyC) : CIv :=
  ⟨dyToRIv z.re, dyToRIv z.im⟩

lemma dycToCIv_mem (z : DyC) :
    (dycToCIv z).Mem (BookProof.Phi4.MomRankTwo.toComplex z.toQI) := by
  have hr := dyToRIv_mem z.re
  have hi := dyToRIv_mem z.im
  constructor
  · simpa [dycToCIv, CIv.Mem, BookProof.Phi4.MomRankTwo.toComplex, DyC.toQI, qi]
      using hr
  · simpa [dycToCIv, CIv.Mem, BookProof.Phi4.MomRankTwo.toComplex, DyC.toQI, qi]
      using hi

end BookProof.Phi4.PairedAction
