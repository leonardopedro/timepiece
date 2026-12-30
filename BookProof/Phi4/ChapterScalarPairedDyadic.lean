import BookProof.Phi4.ChapterScalarLiveMatrixPrelude

/-!
# Unnormalized dyadic arithmetic for the paired-response certificate

Integer-scaled dyadic values avoid rational gcd normalization in kernel
evaluation.  A value `⟨n, e⟩` denotes `n / 2^e`.
-/

namespace BookProof.Phi4.PairedAction

open BookProof.Phi4.LiveMatrix

structure Dy where
  n : Int
  e : Nat
  deriving DecidableEq

def Dy.toRat (x : Dy) : ℚ := (x.n : ℚ) / (2 : ℚ) ^ x.e

def Dy.zero : Dy := ⟨0, 0⟩
def Dy.one : Dy := ⟨1, 0⟩
def Dy.neg (x : Dy) : Dy := ⟨-x.n, x.e⟩

def Dy.add (a b : Dy) : Dy :=
  let e := max a.e b.e
  ⟨(a.n * (2 : Int) ^ (e - a.e)) + (b.n * (2 : Int) ^ (e - b.e)), e⟩

def Dy.mul (a b : Dy) : Dy := ⟨a.n * b.n, a.e + b.e⟩
def Dy.sub (a b : Dy) : Dy := a.add b.neg

@[simp] lemma Dy.toRat_zero : Dy.zero.toRat = 0 := by simp [Dy.zero, Dy.toRat]
@[simp] lemma Dy.toRat_one : Dy.one.toRat = 1 := by simp [Dy.one, Dy.toRat]
@[simp] lemma Dy.toRat_neg (x : Dy) : x.neg.toRat = -x.toRat := by
  simp [Dy.neg, Dy.toRat, neg_div]
@[simp] lemma Dy.toRat_mul (a b : Dy) : (a.mul b).toRat = a.toRat * b.toRat := by
  simp [Dy.mul, Dy.toRat, div_eq_mul_inv, pow_add]
  ring

lemma Dy.toRat_term (n : Int) (d e : Nat) (hd : d ≤ e) :
    ((n : ℚ) * (2 : ℚ) ^ (e - d)) / (2 : ℚ) ^ e =
      (n : ℚ) / (2 : ℚ) ^ d := by
  have hpow : (2 : ℚ) ^ e = (2 : ℚ) ^ d * (2 : ℚ) ^ (e - d) := by
    rw [← pow_add]
    congr 1
    omega
  rw [hpow]
  field_simp

lemma Dy.toRat_add (a b : Dy) : (a.add b).toRat = a.toRat + b.toRat := by
  unfold Dy.add Dy.toRat
  simp only [Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
  rw [add_div]
  let e := max a.e b.e
  have ha : a.e ≤ e := le_max_left _ _
  have hb : b.e ≤ e := le_max_right _ _
  rw [show (a.e) = a.e from rfl] at *
  rw [Dy.toRat_term a.n a.e e ha, Dy.toRat_term b.n b.e e hb]

@[simp] lemma Dy.toRat_sub (a b : Dy) : (a.sub b).toRat = a.toRat - b.toRat := by
  simp [Dy.sub, Dy.toRat_add, sub_eq_add_neg]

/-- A complex rational value in unnormalized dyadic form. -/
structure DyC where
  re : Dy
  im : Dy
  deriving DecidableEq

def DyC.toQI (z : DyC) : QI := qi z.re.toRat z.im.toRat
def DyC.zero : DyC := ⟨Dy.zero, Dy.zero⟩
def DyC.one : DyC := ⟨Dy.one, Dy.zero⟩
def DyC.ofDy (x : Dy) : DyC := ⟨x, Dy.zero⟩
def DyC.add (a b : DyC) : DyC := ⟨a.re.add b.re, a.im.add b.im⟩
def DyC.neg (a : DyC) : DyC := ⟨a.re.neg, a.im.neg⟩
def DyC.sub (a b : DyC) : DyC := ⟨a.re.sub b.re, a.im.sub b.im⟩
def DyC.mul (a b : DyC) : DyC :=
  ⟨a.re.mul b.re |>.sub (a.im.mul b.im),
   a.re.mul b.im |>.add (a.im.mul b.re)⟩

@[simp] lemma DyC.toQI_zero : DyC.zero.toQI = 0 := by
  apply QuadraticAlgebra.ext <;> simp [DyC.toQI, DyC.zero, qi]
@[simp] lemma DyC.toQI_one : DyC.one.toQI = 1 := by
  apply QuadraticAlgebra.ext <;> simp [DyC.toQI, DyC.one, qi,
    QuadraticAlgebra.im_one]
@[simp] lemma DyC.toQI_ofDy (x : Dy) : (DyC.ofDy x).toQI = qi x.toRat 0 := by
  simp [DyC.toQI, DyC.ofDy, qi]
@[simp] lemma DyC.toQI_add (a b : DyC) :
    (a.add b).toQI = a.toQI + b.toQI := by
  apply QuadraticAlgebra.ext <;> simp [DyC.toQI, DyC.add, qi, Dy.toRat_add]
@[simp] lemma DyC.toQI_neg (a : DyC) : a.neg.toQI = -a.toQI := by
  apply QuadraticAlgebra.ext <;> simp [DyC.toQI, DyC.neg, qi]
@[simp] lemma DyC.toQI_sub (a b : DyC) :
    (a.sub b).toQI = a.toQI - b.toQI := by
  apply QuadraticAlgebra.ext <;> simp [DyC.toQI, DyC.sub, qi, Dy.toRat_sub]
@[simp] lemma DyC.toQI_mul (a b : DyC) :
    (a.mul b).toQI = a.toQI * b.toQI := by
  apply QuadraticAlgebra.ext
  · simp [DyC.toQI, DyC.mul, qi, Dy.toRat_sub, Dy.toRat_mul]
    ring
  · simp [DyC.toQI, DyC.mul, qi, Dy.toRat_add, Dy.toRat_mul]


/-- Extract the normalized power-of-two denominator of a rational, if it is dyadic. -/
def ratToDy? (q : ℚ) : Option Dy :=
  let e := Nat.log2 q.den
  if q.den = 2 ^ e then some ⟨q.num, e⟩ else none

lemma ratToDy?_toRat {q : ℚ} {d : Dy} (h : ratToDy? q = some d) :
    d.toRat = q := by
  unfold ratToDy? at h
  dsimp only at h
  split at h
  · cases h
    rename_i he
    simp only [Dy.toRat]
    have hcast : (q.den : ℚ) = (2 : ℚ) ^ Nat.log2 q.den := by
      rw [he]
      norm_num
    conv_rhs => rw [← Rat.num_div_den q]
    rw [hcast]
  · cases h

def qiToDy? (z : QI) : Option DyC :=
  match ratToDy? z.re, ratToDy? z.im with
  | some a, some b => some ⟨a, b⟩
  | _, _ => none

lemma qiToDy?_toQI {z : QI} {d : DyC} (h : qiToDy? z = some d) :
    d.toQI = z := by
  unfold qiToDy? at h
  cases hre : ratToDy? z.re with
  | none => simp [hre] at h
  | some a =>
      cases him : ratToDy? z.im with
      | none => simp [hre, him] at h
      | some b =>
          simp [hre, him] at h
          subst h
          apply QuadraticAlgebra.ext
          · simp [DyC.toQI, qi, ratToDy?_toRat hre]
          · simp [DyC.toQI, qi, ratToDy?_toRat him]


end BookProof.Phi4.PairedAction
