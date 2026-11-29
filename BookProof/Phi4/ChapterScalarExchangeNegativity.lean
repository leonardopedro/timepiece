import BookProof.Phi4.ChapterScalarPacketFamily

/-!
# The exchange term is not a positive form: an explicit negative state

`ChapterScalarPacketFamily` adds the number-changing exchange term
`T = Σ_{j ≠ k} a†_k a†_k a_j a_j` to the packet family and proves it symmetric, while stating that
positivity is *not* claimed.  This chapter settles the question in the negative, with an explicit
state on which the quadratic form of `T` is a negative number.

The trial state is the two-mode, two-quantum combination

```text
ψ = |2, 0⟩ − |0, 2⟩
```

(`|a, b⟩` is the Fock basis state with `a` quanta in packet mode `0` and `b` in mode `1`).  The
exchange term moves the pair `(2, 0) ↔ (0, 2)` with amplitude `2`, so on the two-dimensional span
of those two states it acts as the matrix `[[0, 2], [2, 0]]`, whose lowest eigenvector is `ψ` with
eigenvalue `−2`:

* `packetExchangeTerm_apply_two_zero`, `packetExchangeTerm_apply_zero_two` — the two amplitudes;
* **`packetExchangeFam_two_trial_eigen`** — `T ψ = −2 ψ`;
* **`inner_exchangeTrial_neg`** — `⟪ψ, T ψ⟫ = −4` while `‖ψ‖² = 2`;
* **`packetExchangeFam_two_not_nonneg`** — hence `T` is **not** a nonnegative form on the
  finite-occupation core, so `packetFamilyOpWithExchange` is not a positive operator and
  `packetFamily_friedrichs_extension` cannot be applied to it.

## Why this is not an accident of the two-mode truncation

`T` commutes with the total occupation number, so it acts on each sector of fixed total `N` as a
hopping operator along the chain `|N, 0⟩, |N−2, 2⟩, |N−4, 4⟩, …`.  Its amplitudes are
`√((N−2j)(N−2j−1)(2j+1)(2j+2))`, of order `N²`, and the chain has `N/2 + 1` sites, so the
alternating superposition has expectation of order `−N² · (N/2) / (N/2) = −N²`: the exchange term
is not merely non-positive but **unbounded below**, and its negativity grows like `N²` while the
one-particle part `dΓ(B)` grows like `N`.  The `N = 2` computation below is the smallest instance of
that scaling; the general-`N` family would need the full alternating chain and is not formalized
here.  Consequence: the `λ/4 (a†²b² + b†²a²)` term with `λ > 0` cannot be added to `dΓ(B)` as an
unbounded operator — the bounded-below quartic is the normal-ordered `:Φ⁴:`, which carries the
number-preserving `a†²a²` pieces that this term omits.
-/

namespace BookProof.Phi4

open BookProof.FockSecondQuantization

noncomputable section

/-- `toLp` is additive in the form used below. -/
theorem toLp_sub_eq (u v : FockAlg) : toLp (u - v) = toLp u - toLp v :=
  map_sub toLpL u v

/-! ## The two-mode configurations and basis states -/

/-- The two-mode configuration with `a` quanta in mode `0` and `b` quanta in mode `1`. -/
def twoModeConf (a b : ℕ) : Conf := Finsupp.single 0 a + Finsupp.single 1 b

/-- The Fock basis state `|a, b⟩`. -/
def twoModeState (a b : ℕ) : FockAlg := Finsupp.single (twoModeConf a b) 1

@[simp] theorem twoModeConf_zero (a b : ℕ) : twoModeConf a b 0 = a := by
  simp [twoModeConf]

@[simp] theorem twoModeConf_one (a b : ℕ) : twoModeConf a b 1 = b := by
  simp [twoModeConf]

theorem twoModeConf_apply_of_ne {a b i : ℕ} (h0 : i ≠ 0) (h1 : i ≠ 1) :
    twoModeConf a b i = 0 := by
  simp [twoModeConf, h0, h1]

/-- The two-mode configurations are separated by their two entries. -/
theorem twoModeConf_inj {a b c d : ℕ} :
    twoModeConf a b = twoModeConf c d ↔ a = c ∧ b = d := by
  constructor
  · intro h
    exact ⟨by simpa using congrArg (fun f : Conf => f 0) h,
      by simpa using congrArg (fun f : Conf => f 1) h⟩
  · rintro ⟨rfl, rfl⟩
    rfl

theorem twoModeState_ne_zero (a b : ℕ) : twoModeState a b ≠ 0 := by
  simp [twoModeState]

/-! ## The ladder operators on two-mode states -/

theorem dn_zero_twoModeConf (a b : ℕ) : dn 0 (twoModeConf a b) = twoModeConf (a - 1) b := by
  refine Finsupp.ext fun i => ?_
  by_cases h0 : i = 0
  · subst h0
    simp
  · rw [dn_of_ne _ h0]
    by_cases h1 : i = 1
    · subst h1
      simp
    · rw [twoModeConf_apply_of_ne h0 h1, twoModeConf_apply_of_ne h0 h1]

theorem dn_one_twoModeConf (a b : ℕ) : dn 1 (twoModeConf a b) = twoModeConf a (b - 1) := by
  refine Finsupp.ext fun i => ?_
  by_cases h1 : i = 1
  · subst h1
    simp
  · rw [dn_of_ne _ h1]
    by_cases h0 : i = 0
    · subst h0
      simp
    · rw [twoModeConf_apply_of_ne h0 h1, twoModeConf_apply_of_ne h0 h1]

theorem up_zero_twoModeConf (a b : ℕ) : up 0 (twoModeConf a b) = twoModeConf (a + 1) b := by
  refine Finsupp.ext fun i => ?_
  by_cases h0 : i = 0
  · subst h0
    simp
  · rw [up_of_ne _ h0]
    by_cases h1 : i = 1
    · subst h1
      simp
    · rw [twoModeConf_apply_of_ne h0 h1, twoModeConf_apply_of_ne h0 h1]

theorem up_one_twoModeConf (a b : ℕ) : up 1 (twoModeConf a b) = twoModeConf a (b + 1) := by
  refine Finsupp.ext fun i => ?_
  by_cases h1 : i = 1
  · subst h1
    simp
  · rw [up_of_ne _ h1]
    by_cases h0 : i = 0
    · subst h0
      simp
    · rw [twoModeConf_apply_of_ne h0 h1, twoModeConf_apply_of_ne h0 h1]

theorem annA_zero_twoModeState (a b : ℕ) :
    annA 0 (twoModeState a b) = ((Real.sqrt (a : ℝ) : ℝ) : ℂ) • twoModeState (a - 1) b := by
  rw [twoModeState, annA_single, dn_zero_twoModeConf]
  simp [twoModeState]

theorem annA_one_twoModeState (a b : ℕ) :
    annA 1 (twoModeState a b) = ((Real.sqrt (b : ℝ) : ℝ) : ℂ) • twoModeState a (b - 1) := by
  rw [twoModeState, annA_single, dn_one_twoModeConf]
  simp [twoModeState]

theorem creA_zero_twoModeState (a b : ℕ) :
    creA 0 (twoModeState a b) = ((Real.sqrt ((a : ℝ) + 1) : ℝ) : ℂ) • twoModeState (a + 1) b := by
  rw [twoModeState, creA_single, up_zero_twoModeConf]
  simp [twoModeState]

theorem creA_one_twoModeState (a b : ℕ) :
    creA 1 (twoModeState a b) = ((Real.sqrt ((b : ℝ) + 1) : ℝ) : ℂ) • twoModeState a (b + 1) := by
  rw [twoModeState, creA_single, up_one_twoModeConf]
  simp [twoModeState]

/-! ## Orthonormality of the two-mode basis -/

theorem support_twoModeState (a b : ℕ) : (twoModeState a b).support = {twoModeConf a b} := by
  rw [twoModeState, Finsupp.support_single_ne_zero _ one_ne_zero]

/-- The two-mode basis states are orthonormal. -/
theorem inner_twoModeState (a b c d : ℕ) :
    (inner ℂ (toLp (twoModeState a b)) (toLp (twoModeState c d)) : ℂ)
      = if a = c ∧ b = d then 1 else 0 := by
  rw [BookProof.FockSecondQuantization.inner_toLp, support_twoModeState, Finset.sum_singleton]
  by_cases h : a = c ∧ b = d
  · obtain ⟨rfl, rfl⟩ := h
    simp [twoModeState]
  · have hne : twoModeConf a b ≠ twoModeConf c d := fun hh => h (twoModeConf_inj.mp hh)
    have hz : (twoModeState c d) (twoModeConf a b) = 0 := by
      rw [twoModeState, Finsupp.single_apply, if_neg (Ne.symm hne)]
    rw [hz, mul_zero, if_neg h]

/-! ## The exchange pair `(2, 0) ↔ (0, 2)` -/

theorem sqrt_two_sq : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
  norm_num

theorem packetExchangeTerm_apply_two_zero :
    packetExchangeTerm 0 1 (twoModeState 2 0) = (2 : ℂ) • twoModeState 0 2 := by
  simp only [packetExchangeTerm, LinearMap.comp_apply, map_smul, annA_zero_twoModeState,
    creA_one_twoModeState]
  simp only [Nat.reduceSub, Nat.reduceAdd, Nat.cast_one, Nat.cast_ofNat, Nat.cast_zero, zero_add,
    show ((1 : ℝ) + 1) = 2 from by norm_num, Real.sqrt_one, Complex.ofReal_one, one_smul]
  rw [smul_smul, sqrt_two_sq]

theorem packetExchangeTerm_apply_zero_two :
    packetExchangeTerm 1 0 (twoModeState 0 2) = (2 : ℂ) • twoModeState 2 0 := by
  simp only [packetExchangeTerm, LinearMap.comp_apply, map_smul, annA_one_twoModeState,
    creA_zero_twoModeState]
  simp only [Nat.reduceSub, Nat.reduceAdd, Nat.cast_one, Nat.cast_ofNat, Nat.cast_zero, zero_add,
    show ((1 : ℝ) + 1) = 2 from by norm_num, Real.sqrt_one, Complex.ofReal_one, one_smul]
  rw [smul_smul, sqrt_two_sq]

/-- The exchange term needs two quanta in mode `0`; on `|0, 2⟩` it vanishes. -/
theorem packetExchangeTerm_apply_zero_two_zero :
    packetExchangeTerm 0 1 (twoModeState 0 2) = 0 := by
  simp only [packetExchangeTerm, LinearMap.comp_apply, map_smul, annA_zero_twoModeState]
  simp

/-- The mirrored exchange term needs two quanta in mode `1`; on `|2, 0⟩` it vanishes. -/
theorem packetExchangeTerm_apply_two_zero_zero :
    packetExchangeTerm 1 0 (twoModeState 2 0) = 0 := by
  simp only [packetExchangeTerm, LinearMap.comp_apply, map_smul, annA_one_twoModeState]
  simp

/-- The trial state `ψ = |2, 0⟩ − |0, 2⟩`. -/
def exchangeTrial : FockAlg := twoModeState 2 0 - twoModeState 0 2

/-- **The trial state is an eigenvector of the exchange term with eigenvalue `−2`.** -/
theorem packetExchangeFam_two_trial_eigen :
    packetExchangeFam 2 exchangeTrial = (-2 : ℂ) • exchangeTrial := by
  have hco : packetExchangeOp = packetExchangeTerm 0 1 := rfl
  have hca : packetExchangeOpAdjoint = packetExchangeTerm 1 0 := rfl
  rw [packetExchangeFam_two, LinearMap.add_apply, hco, hca, exchangeTrial, map_sub, map_sub,
    packetExchangeTerm_apply_two_zero, packetExchangeTerm_apply_zero_two,
    packetExchangeTerm_apply_zero_two_zero, packetExchangeTerm_apply_two_zero_zero]
  module

/-- **The quadratic form of the exchange term at `ψ` is `−4`**: `⟪ψ, T ψ⟫ = −2 ‖ψ‖²` and
`‖ψ‖² = 2`. -/
theorem inner_exchangeTrial_neg :
    (inner ℂ (toLp exchangeTrial) (toLp (packetExchangeFam 2 exchangeTrial)) : ℂ) = -4 := by
  rw [packetExchangeFam_two_trial_eigen, toLp_smul_eq, inner_smul_right]
  have hnorm : (inner ℂ (toLp exchangeTrial) (toLp exchangeTrial) : ℂ) = 2 := by
    rw [exchangeTrial, toLp_sub_eq, inner_sub_left, inner_sub_right, inner_sub_right,
      inner_twoModeState 2 0 2 0, inner_twoModeState 2 0 0 2, inner_twoModeState 0 2 2 0,
      inner_twoModeState 0 2 0 2]
    norm_num
  rw [hnorm]
  norm_num

/-- **The exchange term is not a nonnegative form on the finite-occupation core.**  Hence
`packetFamilyOpWithExchange` is not a positive operator, and the Friedrichs extension theorems of
`ChapterScalarPacketFamily` — which are stated for `dΓ(B)` alone — cannot be applied to it. -/
theorem packetExchangeFam_two_not_nonneg :
    ¬ ∀ u : FockAlg, 0 ≤ (inner ℂ (toLp u) (toLp (packetExchangeFam 2 u)) : ℂ).re := by
  intro h
  have hval := h exchangeTrial
  rw [inner_exchangeTrial_neg] at hval
  norm_num at hval

end

end BookProof.Phi4
