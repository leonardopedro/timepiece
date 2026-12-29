import BookProof.Phi4.ChapterScalarPairedSqrt

/-!
# Rational approximation of the paired-response action

The irrational Hermite occupation coefficients are approximated by a rational
`sqrt` table and collected into a `450 × 5` action matrix for each cell.
-/

namespace BookProof.Phi4.PairedAction

open BookProof.Phi4
open BookProof.Phi4.LiveMatrix
open BookProof.Phi4.PairedResponseWindow
open BookProof.Phi4.PairedResponseSupport
open BookProof.ChapterStoneResolvent
open BookProof.HermiteCore BookProof.HermiteProductCore BookProof.HermiteProductBasis
open BookProof.YangMillsHermite
open MvPolynomial Matrix

def pairedSqrtLookup (a b : Occ) : Option (ℚ × ℚ) :=
  match pairedSqrtPairTable.find?
      (fun e => decide (e.1 = (factProd b, factProd a))) with
  | none => none
  | some e => some (e.2.1, e.2.2)

lemma pairedSqrtEntry_sound {num den : ℕ} {l u : ℚ}
    (h : pairedSqrtPairEntryOK ((num, den), l, u) = true) :
    (l : ℝ) ≤ Real.sqrt ((num : ℝ) / (den : ℝ)) ∧
      Real.sqrt ((num : ℝ) / (den : ℝ)) ≤ (u : ℝ) := by
  simp only [pairedSqrtPairEntryOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hden, h0l⟩, h0u⟩, hle1⟩, hle2⟩ := h
  have hdenR : (0 : ℝ) < (den : ℝ) := by exact_mod_cast hden
  have hnumR : (0 : ℝ) ≤ (num : ℝ) := by positivity
  have hle1R : (l : ℝ) ^ 2 ≤ (num : ℝ) / (den : ℝ) := by
    rw [le_div_iff₀ hdenR]
    have hcast : ((l : ℚ) ^ 2 * (den : ℚ) : ℚ) ≤ (num : ℚ) := hle1
    have hcast' : (l : ℝ) ^ 2 * (den : ℝ) ≤ (num : ℝ) := by
      have := (Rat.cast_le (K := ℝ)).mpr hcast
      push_cast at this
      exact this
    nlinarith
  have hle2R : (num : ℝ) / (den : ℝ) ≤ (u : ℝ) ^ 2 := by
    rw [div_le_iff₀ hdenR]
    have hcast : (num : ℚ) ≤ (u : ℚ) ^ 2 * (den : ℚ) := hle2
    have hcast' : (num : ℝ) ≤ (u : ℝ) ^ 2 * (den : ℝ) := by
      have := (Rat.cast_le (K := ℝ)).mpr hcast
      push_cast at this
      exact this
    nlinarith
  constructor
  · exact Real.le_sqrt_of_sq_le (by
      have hnumdiv : 0 ≤ (num : ℝ) / (den : ℝ) := by positivity
      exact hle1R)
  · exact Real.sqrt_le_iff.mpr ⟨by exact_mod_cast h0u, hle2R⟩

lemma pairedSqrtLookup_sound {a b : Occ} {l u : ℚ}
    (h : pairedSqrtLookup a b = some (l, u)) :
    (l : ℝ) ≤ Real.sqrt (termRad a b : ℝ) ∧
      Real.sqrt (termRad a b : ℝ) ≤ (u : ℝ) := by
  unfold pairedSqrtLookup at h
  split at h
  · simp at h
  · rename_i e he
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨hl, hu⟩ := h
    let key : ℕ × ℕ := (factProd b, factProd a)
    have hpred : decide (e.1 = key) = true :=
      List.find?_some
        (p := fun e : (ℕ × ℕ) × ℚ × ℚ => decide (e.1 = key)) he
    have hmem : e ∈ pairedSqrtPairTable :=
      List.mem_of_find?_eq_some
        (p := fun e : (ℕ × ℕ) × ℚ × ℚ => decide (e.1 = key)) he
    have hok : pairedSqrtPairEntryOK e = true :=
      List.all_eq_true.mp pairedSqrtPairTableOK e hmem
    have hkey : e.1 = key := of_decide_eq_true hpred
    have hnum : e.1.1 = factProd b := congrArg Prod.fst hkey
    have hden : e.1.2 = factProd a := congrArg Prod.snd hkey
    have hrad : (termRad a b : ℝ) =
        ((e.1.1 : ℕ) : ℝ) / ((e.1.2 : ℕ) : ℝ) := by
      unfold termRad
      rw [← hnum, ← hden]
      push_cast
      rfl
    have hs := pairedSqrtEntry_sound hok
    rw [hrad]
    simpa [hl, hu] using hs

lemma pairedSqrtPairEntry_width {e : (ℕ × ℕ) × ℚ × ℚ}
    (h : decide (e.2.2 - e.2.1 ≤ (1 : ℚ) / 2 ^ 96) = true) :
    e.2.2 - e.2.1 ≤ (1 : ℚ) / 2 ^ 96 :=
  of_decide_eq_true h

lemma pairedSqrtLookup_width {a b : Occ} {l u : ℚ}
    (h : pairedSqrtLookup a b = some (l, u)) :
    u - l ≤ (1 : ℚ) / 2 ^ 96 := by
  unfold pairedSqrtLookup at h
  split at h
  · simp at h
  · rename_i e he
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨hl, hu⟩ := h
    let key : ℕ × ℕ := (factProd b, factProd a)
    have hmem : e ∈ pairedSqrtPairTable :=
      List.mem_of_find?_eq_some
        (p := fun e : (ℕ × ℕ) × ℚ × ℚ => decide (e.1 = key)) he
    have hokw : decide (e.2.2 - e.2.1 ≤ (1 : ℚ) / 2 ^ 96) = true :=
      List.all_eq_true.mp pairedSqrtPairTableWidthOK e hmem
    have hw := pairedSqrtPairEntry_width hokw
    simpa [hl, hu] using hw

def pairedSqrtMid (a b : Occ) : ℚ :=
  match pairedSqrtLookup a b with
  | none => 0
  | some (l, u) => (l + u) / 2

def pairedSqrtErr (a b : Occ) : ℚ :=
  match pairedSqrtLookup a b with
  | none => 0
  | some (l, u) => (u - l) / 2

lemma pairedSqrtErr_nonneg (a b : Occ) : 0 ≤ pairedSqrtErr a b := by
  unfold pairedSqrtErr
  cases hlookup : pairedSqrtLookup a b with
  | none => simp
  | some p =>
      obtain ⟨l, u⟩ := p
      have hs := pairedSqrtLookup_sound hlookup
      have hlu : l ≤ u := by
        have hluR : (l : ℝ) ≤ (u : ℝ) := by linarith [hs.1, hs.2]
        exact_mod_cast hluR
      simp only []
      linarith

lemma pairedSqrtErr_le (a b : Occ) :
    pairedSqrtErr a b ≤ (1 : ℚ) / 2 ^ 96 := by
  unfold pairedSqrtErr
  cases hlookup : pairedSqrtLookup a b with
  | none => norm_num
  | some p =>
      obtain ⟨l, u⟩ := p
      have hw := pairedSqrtLookup_width hlookup
      have hhalf : (u - l) / 2 ≤ (1 : ℚ) / 2 ^ 96 := by
        linarith
      simpa using hhalf

noncomputable def pairedApproxCoeff (a b : Occ) (c : ℚ) : ℂ :=
  (((c * pairedSqrtMid a b) : ℚ) : ℂ)

noncomputable def pairedNormApproxTerms (a : Occ) (terms : List (Occ × ℚ)) : L2d 4 :=
  List.sum (terms.map (fun x => pairedApproxCoeff a x.1 x.2 • hermiteMvLp (toF x.1)))

lemma pairedNormApproxTerms_cons (a : Occ) (x : Occ × ℚ) (xs : List (Occ × ℚ)) :
    pairedNormApproxTerms a (x :: xs) =
      pairedApproxCoeff a x.1 x.2 • hermiteMvLp (toF x.1) +
        pairedNormApproxTerms a xs := by
  simp [pairedNormApproxTerms]

lemma hermiteMvLp_norm_one_paired (b : Fin 4 →₀ ℕ) : ‖hermiteMvLp b‖ = 1 :=
  (orthonormal_hermiteMvLp (d := 4)).1 b

lemma paired_term_approx_norm_le (a : Occ) (x : Occ × ℚ)
    (hsome : (pairedSqrtLookup a x.1).isSome = true) :
    ‖actCoeff a x.1 x.2 • hermiteMvLp (toF x.1) -
        pairedApproxCoeff a x.1 x.2 • hermiteMvLp (toF x.1)‖ ≤
      |(x.2 : ℝ)| * ((pairedSqrtErr a x.1 : ℚ) : ℝ) := by
  let b := x.1
  let c := x.2
  cases hlookup : pairedSqrtLookup a b with
  | none =>
      have hr0 : pairedSqrtLookup a x.1 = none := by simpa [b] using hlookup
      simp [hr0] at hsome
  | some p =>
      obtain ⟨l, u⟩ := p
      have hsound := pairedSqrtLookup_sound hlookup
      have hmid : pairedSqrtMid a b = (l + u) / 2 := by
        simp [pairedSqrtMid, hlookup]
      have herr : pairedSqrtErr a b = (u - l) / 2 := by
        simp [pairedSqrtErr, hlookup]
      have hrad : (termRad a b : ℝ) = (factProd b : ℝ) / (factProd a : ℝ) := by
        simp [termRad]
      have hsound' : (l : ℝ) ≤ Real.sqrt ((factProd b : ℝ) / (factProd a : ℝ)) ∧
          Real.sqrt ((factProd b : ℝ) / (factProd a : ℝ)) ≤ (u : ℝ) := by
        simpa [hrad] using hsound
      let s : ℝ := Real.sqrt ((factProd b : ℝ) / (factProd a : ℝ))
      let m : ℝ := ((l + u) / 2 : ℚ)
      have hdiff : |s - m| ≤ ((u - l) / 2 : ℚ) := by
        have hm : m = ((l : ℝ) + (u : ℝ)) / 2 := by
          norm_num [m]
        have h1 : s - m ≤ ((u - l) / 2 : ℚ) := by
          have hcast : (((u - l) / 2 : ℚ) : ℝ) = ((u : ℝ) - (l : ℝ)) / 2 := by
            push_cast; ring
          rw [hcast, hm]
          linarith [hsound'.1, hsound'.2]
        have h2 : -(((u - l) / 2 : ℚ) : ℝ) ≤ s - m := by
          have hcast : (((u - l) / 2 : ℚ) : ℝ) = ((u : ℝ) - (l : ℝ)) / 2 := by
            push_cast; ring
          rw [hcast, hm]
          linarith [hsound'.1, hsound'.2]
        exact abs_le.mpr ⟨h2, h1⟩
      have hsub : actCoeff a b c - pairedApproxCoeff a b c =
          (((c : ℝ) * (s - m) : ℝ) : ℂ) := by
        have hmid' : pairedSqrtMid a b = (l + u) / 2 := hmid
        simp only [actCoeff, pairedApproxCoeff, c, s, m, hmid']
        push_cast
        ring
      have hdiffvec :
          actCoeff a b c • hermiteMvLp (toF b) -
              pairedApproxCoeff a b c • hermiteMvLp (toF b) =
            (actCoeff a b c - pairedApproxCoeff a b c) • hermiteMvLp (toF b) := by
        rw [sub_smul]
      calc ‖actCoeff a b c • hermiteMvLp (toF b) -
              pairedApproxCoeff a b c • hermiteMvLp (toF b)‖
          = ‖(actCoeff a b c - pairedApproxCoeff a b c) • hermiteMvLp (toF b)‖ := by
              rw [hdiffvec]
        _ = ‖actCoeff a b c - pairedApproxCoeff a b c‖ * ‖hermiteMvLp (toF b)‖ := by
              rw [norm_smul]
        _ = |(c : ℝ) * (s - m)| := by
              rw [hermiteMvLp_norm_one_paired, mul_one, hsub, Complex.norm_real,
                Real.norm_eq_abs]
        _ = |(c : ℝ)| * |s - m| := abs_mul (c : ℝ) (s - m)
        _ ≤ |(c : ℝ)| * (((u - l) / 2 : ℚ) : ℝ) := by
              gcongr
        _ = |(c : ℝ)| * ((pairedSqrtErr a b : ℚ) : ℝ) := by
              rw [herr]
        _ = |((x.2 : ℚ) : ℝ)| * ((pairedSqrtErr a x.1 : ℚ) : ℝ) := by
              simp [c, b]

lemma paired_norm_normSumTerms_sub_approx_le (a : Occ) (terms : List (Occ × ℚ))
    (hterm : ∀ x ∈ terms, (pairedSqrtLookup a x.1).isSome = true) :
    ‖normSumTerms a terms - pairedNormApproxTerms a terms‖ ≤
      List.sum (terms.map (fun x => |(x.2 : ℝ)| * ((pairedSqrtErr a x.1 : ℚ) : ℝ))) := by
  induction terms with
  | nil => simp [normSumTerms, pairedNormApproxTerms]
  | cons x xs ih =>
      have hx : (pairedSqrtLookup a x.1).isSome = true := hterm x (by simp)
      have hxs : ∀ y ∈ xs, (pairedSqrtLookup a y.1).isSome = true :=
        fun y hy => hterm y (by simp [hy])
      rw [normSumTerms_cons, pairedNormApproxTerms_cons]
      have hsplit :
          (actCoeff a x.1 x.2 • hermiteMvLp (toF x.1) + normSumTerms a xs) -
              (pairedApproxCoeff a x.1 x.2 • hermiteMvLp (toF x.1) +
                pairedNormApproxTerms a xs) =
            (actCoeff a x.1 x.2 • hermiteMvLp (toF x.1) -
                pairedApproxCoeff a x.1 x.2 • hermiteMvLp (toF x.1)) +
              (normSumTerms a xs - pairedNormApproxTerms a xs) := by
        abel
      rw [hsplit]
      calc ‖(actCoeff a x.1 x.2 • hermiteMvLp (toF x.1) -
                pairedApproxCoeff a x.1 x.2 • hermiteMvLp (toF x.1)) +
              (normSumTerms a xs - pairedNormApproxTerms a xs)‖
          ≤ ‖actCoeff a x.1 x.2 • hermiteMvLp (toF x.1) -
                pairedApproxCoeff a x.1 x.2 • hermiteMvLp (toF x.1)‖ +
              ‖normSumTerms a xs - pairedNormApproxTerms a xs‖ := norm_add_le _ _
        _ ≤ |(x.2 : ℝ)| * ((pairedSqrtErr a x.1 : ℚ) : ℝ) +
              List.sum (xs.map
                (fun y => |(y.2 : ℝ)| * ((pairedSqrtErr a y.1 : ℚ) : ℝ))) :=
              add_le_add (paired_term_approx_norm_le a x hx) (ih hxs)
        _ = List.sum ((x :: xs).map
              (fun y => |(y.2 : ℝ)| * ((pairedSqrtErr a y.1 : ℚ) : ℝ))) := by
              simp [List.map_cons, List.sum_cons]

def lop2Occs (i : Fin 4) (a : Occ) : List Occ :=
  [add2 a i, a, sub2 a i]

def x2m1Occs (i : Fin 4) (a : Occ) : List Occ :=
  lop2Occs i a ++ [a]

def applyOccs (op : Occ → List Occ) (terms : List Occ) : List Occ :=
  (terms.map op).flatten

def wallOccs (a : Occ) : List Occ :=
  applyOccs (x2m1Occs 0) (x2m1Occs 0 a)

def crossOccs (i : Fin 4) (a : Occ) : List Occ :=
  applyOccs (lop2Occs i) (lop2Occs 0 a)

def pairedHamOccs (a : Occ) : List Occ :=
  lop2Occs 0 a ++ wallOccs a ++
    (crossOccs 1 a ++ crossOccs 2 a ++ crossOccs 3 a)

lemma lop2Terms_map_fst (t : ℚ) (i : Fin 4) (a : Occ) :
    (lop2Terms t i a).map Prod.fst = lop2Occs i a := by
  simp [lop2Terms, lop2Occs]

lemma scaleTerms_map_fst (c : ℚ) (ts : List (Occ × ℚ)) :
    (scaleTerms c ts).map Prod.fst = ts.map Prod.fst := by
  simp [scaleTerms]

lemma applyTerms_map_fst (op : Occ → List (Occ × ℚ))
    (f : Occ → List Occ) (h : ∀ a, (op a).map Prod.fst = f a) :
    ∀ ts : List (Occ × ℚ),
      (applyTerms op ts).map Prod.fst =
        ((ts.map Prod.fst).map f).flatten := by
  intro ts
  induction ts with
  | nil => simp [applyTerms]
  | cons x xs ih =>
      simp only [applyTerms_cons, List.map_append, List.map_cons,
        List.sum_cons] at *
      rw [scaleTerms_map_fst, h x.1, ih]
      simp [List.map_append, List.flatten_append]

lemma x2m1Terms_map_fst (i : Fin 4) (a : Occ) :
    (x2m1Terms i a).map Prod.fst = x2m1Occs i a := by
  simp [x2m1Terms, x2m1Occs, lop2Terms_map_fst]

lemma wallTerms_map_fst (a : Occ) :
    (wallTerms a).map Prod.fst = wallOccs a := by
  unfold wallTerms wallOccs applyOccs
  rw [applyTerms_map_fst (x2m1Terms 0) (x2m1Occs 0) (x2m1Terms_map_fst 0)
    (x2m1Terms 0 a), x2m1Terms_map_fst]

lemma crossTerms_map_fst (i : Fin 4) (a : Occ) :
    (crossTerms i a).map Prod.fst = crossOccs i a := by
  unfold crossTerms crossOccs applyOccs
  rw [applyTerms_map_fst (lop2Terms 1 i) (lop2Occs i)
      (fun a => lop2Terms_map_fst 1 i a) (lop2Terms 1 0 a),
    lop2Terms_map_fst]

lemma pairedHamTerms_map_fst (lam wq : ℚ) (a : Occ) :
    (pairedHamTerms lam wq a).map Prod.fst = pairedHamOccs a := by
  simp only [pairedHamTerms, List.map_append, scaleTerms_map_fst,
    lop2Terms_map_fst, wallTerms_map_fst, crossTerms_map_fst, pairedHamOccs,
    List.map_append, List.map_cons, List.map_nil]

def pairedHamTermLookupOK (lam wq : ℚ) (a : Occ) : Bool :=
  (pairedHamOccs a).all (fun b => (pairedSqrtLookup a b).isSome)

def pairedTermErrQ (lam wq : ℚ) (a : Occ) : ℚ :=
  List.sum ((pairedHamTerms lam wq a).map
    (fun x => |x.2| * pairedSqrtErr a x.1))

def pairedTermCoeffOK (lam wq : ℚ) (a : Occ) : Bool :=
  decide ((pairedHamTerms lam wq a).length ≤ 50) &&
    (pairedHamTerms lam wq a).all (fun x => decide (|x.2| ≤ 4000))

lemma paired_term_list_bound (a : Occ) (ts : List (Occ × ℚ))
    (hlen : ts.length ≤ 50)
    (hcoef : ts.all (fun x => decide (|x.2| ≤ 4000)) = true) :
    List.sum (ts.map (fun x => |x.2| * pairedSqrtErr a x.1)) ≤
      50 * 4000 * ((1 : ℚ) / 2 ^ 96) := by
  have hull : ∀ x ∈ ts, |x.2| ≤ 4000 := by
    intro x hx
    exact of_decide_eq_true (List.all_eq_true.mp hcoef x hx)
  have hsum : ∀ l : List (Occ × ℚ), l.length ≤ 50 →
      (∀ x ∈ l, |x.2| ≤ 4000) →
      List.sum (l.map (fun x => |x.2| * pairedSqrtErr a x.1)) ≤
        l.length * (4000 * ((1 : ℚ) / 2 ^ 96)) := by
    intro l
    induction l with
    | nil => intro _ _; simp
    | cons x xs ih =>
        intro hlenl hx
        have hx0 : |x.2| ≤ 4000 := hx x (by simp)
        have hxs : ∀ y ∈ xs, |y.2| ≤ 4000 := fun y hy => hx y (by simp [hy])
        have hlenxs : xs.length ≤ 50 := by
          simp at hlenl; omega
        have herr := pairedSqrtErr_le a x.1
        have herr0 : 0 ≤ pairedSqrtErr a x.1 := pairedSqrtErr_nonneg a x.1
        have hterm : |x.2| * pairedSqrtErr a x.1 ≤
            4000 * ((1 : ℚ) / 2 ^ 96) := by
          exact mul_le_mul hx0 herr herr0 (by norm_num)
        have hih := ih hlenxs hxs
        simp only [List.map_cons, List.sum_cons, List.length_cons]
        have hadd := add_le_add hterm hih
        have hcast : ((xs.length + 1 : ℕ) : ℚ) * (4000 * ((1 : ℚ) / 2 ^ 96)) =
            4000 * ((1 : ℚ) / 2 ^ 96) +
              (xs.length : ℚ) * (4000 * ((1 : ℚ) / 2 ^ 96)) := by
          push_cast; ring
        exact hadd.trans (le_of_eq hcast.symm)
  have h1 := hsum ts hlen hull
  have hlenq : (ts.length : ℚ) ≤ 50 := by exact_mod_cast hlen
  have hconst : (0 : ℚ) ≤ 4000 * ((1 : ℚ) / 2 ^ 96) := by norm_num
  have h2 : (ts.length : ℚ) * (4000 * ((1 : ℚ) / 2 ^ 96)) ≤
      50 * (4000 * ((1 : ℚ) / 2 ^ 96)) :=
    mul_le_mul_of_nonneg_right hlenq hconst
  calc List.sum (ts.map (fun x => |x.2| * pairedSqrtErr a x.1))
      ≤ (ts.length : ℚ) * (4000 * ((1 : ℚ) / 2 ^ 96)) := by
        simpa using h1
    _ ≤ 50 * (4000 * ((1 : ℚ) / 2 ^ 96)) := h2
    _ = 50 * 4000 * ((1 : ℚ) / 2 ^ 96) := by ring

lemma pairedTermErrQ_le (lam wq : ℚ) (a : Occ)
    (hcoef : pairedTermCoeffOK lam wq a = true) :
    pairedTermErrQ lam wq a ≤ (1 : ℚ) / 10 ^ 12 := by
  unfold pairedTermCoeffOK at hcoef
  simp only [Bool.and_eq_true] at hcoef
  obtain ⟨hlenb, hcoefb⟩ := hcoef
  have hlen : (pairedHamTerms lam wq a).length ≤ 50 := of_decide_eq_true hlenb
  have h := paired_term_list_bound a (pairedHamTerms lam wq a) hlen hcoefb
  refine h.trans ?_
  norm_num

lemma paired_list_sum_termErr_eq (a : Occ) (terms : List (Occ × ℚ)) :
    List.sum (terms.map
      (fun x => |(x.2 : ℝ)| * ((pairedSqrtErr a x.1 : ℚ) : ℝ))) =
      ((List.sum (terms.map
        (fun x => |x.2| * pairedSqrtErr a x.1)) : ℚ) : ℝ) := by
  induction terms with
  | nil => simp
  | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [ih]
      norm_num [Rat.cast_add, Rat.cast_abs]

lemma paired_lookupOK_of_all (lam wq : ℚ) :
    (List.finRange 210).all
      (fun i => pairedHamTermLookupOK lam wq (pairedSupportFun i)) = true →
    ∀ r : Fin 210, pairedHamTermLookupOK lam wq (pairedSupportFun r) = true :=
  fun h r => List.all_eq_true.mp h r (List.mem_finRange r)

lemma paired_action_col_err_le (lam wq : ℚ) {T : UnboundedSelfAdjoint (L2d 4)}
    (hdom : ∀ a : Occ, hermiteMvLp (toF a) ∈ T.domain)
    (hact : ∀ a : Occ, T.op ⟨hermiteMvLp (toF a), hdom a⟩ =
      normSumTerms a (pairedHamTerms lam wq a)) (r : Fin 210)
    (hOK : pairedHamTermLookupOK lam wq (pairedSupportFun r) = true)
    (herr : pairedTermErrQ lam wq (pairedSupportFun r) ≤ 1 / 10 ^ 12) :
    ‖T.op ⟨hermiteMvLp (toF (pairedSupportFun r)), hdom (pairedSupportFun r)⟩ -
      pairedNormApproxTerms (pairedSupportFun r)
        (pairedHamTerms lam wq (pairedSupportFun r))‖ ≤ (1 / 10 ^ 12 : ℝ) := by
  rw [hact]
  have hterm : ∀ x ∈ pairedHamTerms lam wq (pairedSupportFun r),
      (pairedSqrtLookup (pairedSupportFun r) x.1).isSome = true := by
    intro x hx
    have hmap := pairedHamTerms_map_fst lam wq (pairedSupportFun r)
    have hmem : x.1 ∈ pairedHamOccs (pairedSupportFun r) := by
      have : x.1 ∈ (pairedHamTerms lam wq (pairedSupportFun r)).map Prod.fst :=
        List.mem_map.mpr ⟨x, hx, rfl⟩
      rwa [hmap] at this
    exact List.all_eq_true.mp hOK x.1 hmem
  have h := paired_norm_normSumTerms_sub_approx_le (pairedSupportFun r)
    (pairedHamTerms lam wq (pairedSupportFun r)) hterm
  calc ‖normSumTerms (pairedSupportFun r)
        (pairedHamTerms lam wq (pairedSupportFun r)) -
        pairedNormApproxTerms (pairedSupportFun r)
          (pairedHamTerms lam wq (pairedSupportFun r))‖
      ≤ List.sum ((pairedHamTerms lam wq (pairedSupportFun r)).map
          (fun x => |(x.2 : ℝ)| *
            ((pairedSqrtErr (pairedSupportFun r) x.1 : ℚ) : ℝ))) := h
    _ = (pairedTermErrQ lam wq (pairedSupportFun r) : ℝ) := by
        rw [paired_list_sum_termErr_eq]
        rfl
    _ ≤ ((1 / 10 ^ 12 : ℚ) : ℝ) := by exact_mod_cast herr
    _ = (1 / 10 ^ 12 : ℝ) := by norm_num

noncomputable def pairedFullFun (i : Fin 450) : Occ :=
  fun j => (pairedWindowOcc i) j

lemma toF_pairedFullFun (i : Fin 450) :
    toF (pairedFullFun i) = pairedWindowOcc i := by
  ext j
  simp [pairedFullFun, toF, Finsupp.equivFunOnFinite]

lemma toF_injective : Function.Injective (toF : Occ → (Fin 4 →₀ ℕ)) := by
  intro a b h
  funext i
  have := congrArg (fun f : Fin 4 →₀ ℕ => f i) h
  simpa [toF, Finsupp.equivFunOnFinite] using this

lemma pairedFullFun_injective : Function.Injective pairedFullFun := by
  intro i j h
  apply pairedWindowOcc_injective
  rw [← toF_pairedFullFun i, ← toF_pairedFullFun j, h]

lemma pairedSupportFun_eq (r : Fin 210) :
    pairedSupportFun r = pairedFullFun (pairedSupportRows r) := by
  apply toF_injective
  rw [toF_pairedFullFun, ← pairedSupportOcc_eq r]

lemma pairedSupportFun_eq_iff (r : Fin 210) (i : Fin 450) :
    pairedSupportFun r = pairedFullFun i ↔ pairedSupportRows r = i :=
  ⟨fun h => pairedFullFun_injective (by
      rw [← pairedSupportFun_eq r, h]),
    fun h => by rw [pairedSupportFun_eq r, h]⟩

noncomputable def pairedBmidQ (lam wq : ℚ) (i : Fin 450) (r : Fin 210) : ℚ :=
  List.sum ((pairedHamTerms lam wq (pairedSupportFun r)).filter
    (fun x => decide (x.1 = pairedFullFun i)) |>.map
      (fun x => x.2 * pairedSqrtMid (pairedSupportFun r) x.1))

noncomputable def pairedBmidQI (lam wq : ℚ) : Mat 450 210 :=
  fun i r => qi (pairedBmidQ lam wq i r) 0

def pairedVs (V : Fin 5 → Fin 450 → QI) : Mat 210 5 :=
  fun r j => V j (pairedSupportRows r)

noncomputable def pairedMmid (lam wq : ℚ) (V : Fin 5 → Fin 450 → QI) : Mat 450 5 :=
  pairedBmidQI lam wq * pairedVs V

end BookProof.Phi4.PairedAction
