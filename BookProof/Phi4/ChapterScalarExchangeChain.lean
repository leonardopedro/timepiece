import BookProof.Phi4.ChapterScalarExchangeNegativity

/-!
# The exchange term is unbounded below: the fixed-total-number chain

`ChapterScalarExchangeNegativity` settles positivity at the two smallest occupations.  This
chapter proves the general statement behind it.  The exchange term `T = Σ_{j ≠ k} a†_k a†_k a_j a_j`
commutes with the total occupation number, so on each sector of fixed total `N` it acts as a
nearest-neighbour hopping operator along the chain

```text
|N, 0⟩, |N − 2, 2⟩, |N − 4, 4⟩, …, |0, N⟩
```

(the entries are occupations of modes `0` and `1`).  Its hopping amplitude is
`√(a (a − 1) (b + 1) (b + 2))` for the step `|a, b⟩ → |a − 2, b + 2⟩`, which at the middle of the
chain, `a = b = 2m`, is `√((2m)(2m − 1)(2m + 1)(2m + 2)) ≈ 4m²`.

The chain computation here is the local two-site probe

```text
ψ_m = |2m, 2m⟩ − |2m − 2, 2m + 2⟩,
```

both terms having total occupation `4m`.  The exchange term maps the first state to a multiple of
the second (and of the mirrored state `|2m + 2, 2m − 2⟩`), and the quadratic form works out to

```text
⟪ψ_m, T ψ_m⟫ = −2 √((2m)(2m − 1)(2m + 1)(2m + 2)) ≤ −2 m²,
```

so the form is not bounded below on the finite-occupation core: for every real `B` there is a
`ψ_m` with `⟪ψ_m, T ψ_m⟫ ≤ B`.  In particular the `λ/4` exchange coupling with `λ > 0` cannot be
added to the one-particle part `dΓ(B)`, whose growth on the same sector is only linear in `N`.

* `annA_zero_annA_zero_twoModeState`, `creA_one_creA_one_twoModeState` — the two-quantum ladder
  operators on a two-mode state;
* `packetExchangeTerm_zero_one_twoModeState`, `packetExchangeTerm_one_zero_twoModeState` — the
  hopping amplitudes;
* `chainCoef` — the middle-of-the-chain amplitude `√((2m)(2m − 1)(2m + 1)(2m + 2))`;
* **`packetExchangeFam_two_chainHead`** — `T |2m, 2m⟩` is `chainCoef m` times the sum of the two
  chain neighbours;
* **`chainCoef_ge`** — `m² ≤ chainCoef m`;
* **`chainTrial_total`** — both trial states have total occupation `4m`;
* **`inner_chainTrial`** — `⟪ψ_m, T ψ_m⟫ = −2 chainCoef m`;
* **`packetExchangeFam_two_unbounded_below`** — the exchange form is unbounded below.
-/

namespace BookProof.Phi4

open BookProof.FockSecondQuantization

noncomputable section

/-! ## The two-quantum ladder operators on a two-mode state -/

/-- Applying the annihilation operator of mode `0` twice. -/
theorem annA_zero_annA_zero_twoModeState (a b : ℕ) :
    annA 0 (annA 0 (twoModeState a b))
      = ((Real.sqrt (a : ℝ) * Real.sqrt ((a - 1 : ℕ) : ℝ) : ℝ) : ℂ)
        • twoModeState (a - 2) b := by
  rw [annA_zero_twoModeState, map_smul, annA_zero_twoModeState, smul_smul,
    ← Complex.ofReal_mul]
  simp only [Nat.sub_sub]

/-- Applying the creation operator of mode `1` twice. -/
theorem creA_one_creA_one_twoModeState (a b : ℕ) :
    creA 1 (creA 1 (twoModeState a b))
      = ((Real.sqrt ((b : ℝ) + 1) * Real.sqrt ((b : ℝ) + 2) : ℝ) : ℂ)
        • twoModeState a (b + 2) := by
  have hb : (((b + 1 : ℕ) : ℝ) + 1) = (b : ℝ) + 2 := by push_cast; ring
  rw [creA_one_twoModeState, map_smul, creA_one_twoModeState, smul_smul, hb,
    ← Complex.ofReal_mul]

/-- Applying the annihilation operator of mode `1` twice. -/
theorem annA_one_annA_one_twoModeState (a b : ℕ) :
    annA 1 (annA 1 (twoModeState a b))
      = ((Real.sqrt (b : ℝ) * Real.sqrt ((b - 1 : ℕ) : ℝ) : ℝ) : ℂ)
        • twoModeState a (b - 2) := by
  rw [annA_one_twoModeState, map_smul, annA_one_twoModeState, smul_smul,
    ← Complex.ofReal_mul]
  simp only [Nat.sub_sub]

/-- Applying the creation operator of mode `0` twice. -/
theorem creA_zero_creA_zero_twoModeState (a b : ℕ) :
    creA 0 (creA 0 (twoModeState a b))
      = ((Real.sqrt ((a : ℝ) + 1) * Real.sqrt ((a : ℝ) + 2) : ℝ) : ℂ)
        • twoModeState (a + 2) b := by
  have ha : (((a + 1 : ℕ) : ℝ) + 1) = (a : ℝ) + 2 := by push_cast; ring
  rw [creA_zero_twoModeState, map_smul, creA_zero_twoModeState, smul_smul, ha,
    ← Complex.ofReal_mul]

/-! ## The hopping amplitudes of the exchange term -/

/-- The exchange summand `a†_1 a†_1 a_0 a_0` on a two-mode state. -/
theorem packetExchangeTerm_zero_one_twoModeState (a b : ℕ) :
    packetExchangeTerm 0 1 (twoModeState a b)
      = (((Real.sqrt (a : ℝ) * Real.sqrt ((a - 1 : ℕ) : ℝ))
          * (Real.sqrt ((b : ℝ) + 1) * Real.sqrt ((b : ℝ) + 2)) : ℝ) : ℂ) •
        twoModeState (a - 2) (b + 2) := by
  rw [packetExchangeTerm, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    annA_zero_annA_zero_twoModeState, map_smul, map_smul, creA_one_creA_one_twoModeState,
    smul_smul, ← Complex.ofReal_mul]

/-- The exchange summand `a†_0 a†_0 a_1 a_1` on a two-mode state. -/
theorem packetExchangeTerm_one_zero_twoModeState (a b : ℕ) :
    packetExchangeTerm 1 0 (twoModeState a b)
      = (((Real.sqrt (b : ℝ) * Real.sqrt ((b - 1 : ℕ) : ℝ))
          * (Real.sqrt ((a : ℝ) + 1) * Real.sqrt ((a : ℝ) + 2)) : ℝ) : ℂ) •
        twoModeState (a + 2) (b - 2) := by
  rw [packetExchangeTerm, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    annA_one_annA_one_twoModeState, map_smul, map_smul, creA_zero_creA_zero_twoModeState,
    smul_smul, ← Complex.ofReal_mul]

/-! ## The middle-of-the-chain states -/

/-- The amplitude of the hop `|2m, 2m⟩ → |2m − 2, 2m + 2⟩`. -/
def chainCoef (m : ℕ) : ℝ :=
  (Real.sqrt ((2 * m : ℕ) : ℝ) * Real.sqrt (((2 * m - 1 : ℕ)) : ℝ))
    * (Real.sqrt (((2 * m : ℕ) : ℝ) + 1) * Real.sqrt (((2 * m : ℕ) : ℝ) + 2))

/-- The state `|2m, 2m⟩`. -/
def chainHead (m : ℕ) : FockAlg := twoModeState (2 * m) (2 * m)

/-- The forward chain neighbour `|2m − 2, 2m + 2⟩`. -/
def chainNext (m : ℕ) : FockAlg := twoModeState (2 * m - 2) (2 * m + 2)

/-- The backward chain neighbour `|2m + 2, 2m − 2⟩`. -/
def chainMirror (m : ℕ) : FockAlg := twoModeState (2 * m + 2) (2 * m - 2)

/-- The trial state `ψ_m = |2m, 2m⟩ − |2m − 2, 2m + 2⟩`. -/
def chainTrial (m : ℕ) : FockAlg := chainHead m - chainNext m

/-- **Both trial states have total occupation `4m`.**  The chain step `(a, b) ↦ (a − 2, b + 2)`
preserves the total. -/
theorem chainTrial_total (m : ℕ) (hm : 1 ≤ m) :
    (2 * m) + (2 * m) = 4 * m ∧ (2 * m - 2) + (2 * m + 2) = 4 * m := by
  constructor <;> omega

/-- The forward hop of the first chain state. -/
theorem packetExchangeTerm_zero_one_chainHead (m : ℕ) :
    packetExchangeTerm 0 1 (chainHead m) = (chainCoef m : ℂ) • chainNext m := by
  rw [chainHead, chainNext, packetExchangeTerm_zero_one_twoModeState, chainCoef]

/-- The backward hop of the first chain state. -/
theorem packetExchangeTerm_one_zero_chainHead (m : ℕ) :
    packetExchangeTerm 1 0 (chainHead m) = (chainCoef m : ℂ) • chainMirror m := by
  rw [chainHead, chainMirror, packetExchangeTerm_one_zero_twoModeState, chainCoef]

/-- **The exchange term sends `|2m, 2m⟩` to `chainCoef m` times the sum of its two chain
neighbours.** -/
theorem packetExchangeFam_two_chainHead (m : ℕ) :
    packetExchangeFam 2 (chainHead m)
      = (chainCoef m : ℂ) • (chainNext m + chainMirror m) := by
  have hco : packetExchangeOp = packetExchangeTerm 0 1 := rfl
  have hca : packetExchangeOpAdjoint = packetExchangeTerm 1 0 := rfl
  rw [packetExchangeFam_two, hco, hca, LinearMap.add_apply,
    packetExchangeTerm_zero_one_chainHead, packetExchangeTerm_one_zero_chainHead, smul_add]

/-! ## Orthonormality of the chain states -/

/-- Distinct two-mode basis states are orthogonal. -/
theorem inner_twoModeState_of_ne {a b c d : ℕ} (h : ¬(a = c ∧ b = d)) :
    (inner ℂ (toLp (twoModeState a b)) (toLp (twoModeState c d)) : ℂ) = 0 := by
  rw [inner_twoModeState]
  simp [h]

/-- A two-mode basis state has unit norm. -/
theorem inner_twoModeState_self (a b : ℕ) :
    (inner ℂ (toLp (twoModeState a b)) (toLp (twoModeState a b)) : ℂ) = 1 := by
  rw [inner_twoModeState]
  simp

/-- The exchange term is off-diagonal in the two-mode basis: its diagonal vanishes. -/
theorem inner_twoModeState_packetExchangeFam_two_self (a b : ℕ) :
    (inner ℂ (toLp (twoModeState a b)) (toLp (packetExchangeFam 2 (twoModeState a b)))
      : ℂ) = 0 := by
  have hco : packetExchangeOp = packetExchangeTerm 0 1 := rfl
  have hca : packetExchangeOpAdjoint = packetExchangeTerm 1 0 := rfl
  have hsum : toLp (packetExchangeFam 2 (twoModeState a b))
      = toLp (packetExchangeTerm 0 1 (twoModeState a b))
        + toLp (packetExchangeTerm 1 0 (twoModeState a b)) := by
    rw [packetExchangeFam_two, hco, hca, LinearMap.add_apply, toLp_add_eq]
  rw [hsum, inner_add_right, packetExchangeTerm_zero_one_twoModeState,
    packetExchangeTerm_one_zero_twoModeState, toLp_smul_eq, toLp_smul_eq, inner_smul_right,
    inner_smul_right, inner_twoModeState_of_ne (by omega), inner_twoModeState_of_ne (by omega)]
  ring

/-! ## The quadratic form of the trial state -/

/-- The inner product `⟪|2m, 2m⟩, T |2m, 2m⟩⟫` vanishes. -/
theorem inner_chainHead_apply (m : ℕ) :
    (inner ℂ (toLp (chainHead m)) (toLp (packetExchangeFam 2 (chainHead m))) : ℂ) = 0 :=
  inner_twoModeState_packetExchangeFam_two_self _ _

/-- The matrix element `⟪T |2m, 2m⟩, |2m − 2, 2m + 2⟩⟫` is the chain amplitude. -/
theorem inner_chainHead_chainNext (m : ℕ) :
    (inner ℂ (toLp (packetExchangeFam 2 (chainHead m))) (toLp (chainNext m)) : ℂ)
      = (chainCoef m : ℂ) := by
  rw [packetExchangeFam_two_chainHead, toLp_smul_eq, toLp_add_eq]
  simp only [chainNext, chainMirror]
  rw [inner_smul_left, inner_add_left, inner_twoModeState_self,
    inner_twoModeState_of_ne (by omega), add_zero, mul_one, Complex.conj_ofReal]

/-- The inner product `⟪|2m − 2, 2m + 2⟩, T |2m, 2m⟩⟫` is the chain amplitude. -/
theorem inner_chainNext_chainHead_apply (m : ℕ) :
    (inner ℂ (toLp (chainNext m)) (toLp (packetExchangeFam 2 (chainHead m))) : ℂ)
      = (chainCoef m : ℂ) := by
  rw [packetExchangeFam_two_chainHead, toLp_smul_eq, toLp_add_eq]
  simp only [chainNext, chainMirror]
  rw [inner_smul_right, inner_add_right, inner_twoModeState_self,
    inner_twoModeState_of_ne (by omega)]
  ring

/-- **The quadratic form of the trial state is `−2 chainCoef m`.** -/
theorem inner_chainTrial (m : ℕ) :
    (inner ℂ (toLp (chainTrial m)) (toLp (packetExchangeFam 2 (chainTrial m))) : ℂ)
      = ((-2 * chainCoef m : ℝ) : ℂ) := by
  have hfam : packetExchangeFam 2 (chainTrial m)
      = packetExchangeFam 2 (chainHead m) - packetExchangeFam 2 (chainNext m) := by
    rw [chainTrial, map_sub]
  rw [hfam, toLp_sub_eq, chainTrial, toLp_sub_eq, inner_sub_left, inner_sub_right,
    inner_sub_right, inner_chainHead_apply, inner_chainNext_chainHead_apply,
    ← inner_packetExchangeFam_symm 2 (chainHead m) (chainNext m),
    inner_chainHead_chainNext]
  simp only [chainNext]
  rw [inner_twoModeState_packetExchangeFam_two_self (2 * m - 2) (2 * m + 2)]
  push_cast
  ring

/-! ## The amplitude bound and unboundedness -/

/-- **The chain amplitude grows at least like `m²`.** -/
theorem chainCoef_ge (m : ℕ) (hm : 1 ≤ m) : (m : ℝ) ^ 2 ≤ chainCoef m := by
  have hm0 : (0 : ℝ) ≤ (m : ℝ) := by positivity
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hcast : (((2 * m - 1 : ℕ)) : ℝ) = 2 * (m : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ 2 * m)]
    push_cast
    ring
  have h1 : Real.sqrt (m : ℝ) ≤ Real.sqrt (((2 * m : ℕ) : ℝ)) := by
    apply Real.sqrt_le_sqrt
    push_cast
    nlinarith
  have h2 : Real.sqrt (m : ℝ) ≤ Real.sqrt (((2 * m - 1 : ℕ)) : ℝ) := by
    apply Real.sqrt_le_sqrt
    rw [hcast]
    nlinarith
  have h3 : Real.sqrt (m : ℝ) ≤ Real.sqrt (((2 * m : ℕ) : ℝ) + 1) := by
    apply Real.sqrt_le_sqrt
    push_cast
    nlinarith
  have h4 : Real.sqrt (m : ℝ) ≤ Real.sqrt (((2 * m : ℕ) : ℝ) + 2) := by
    apply Real.sqrt_le_sqrt
    push_cast
    nlinarith
  have hlow : (Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ))
      * (Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ))
      ≤ (Real.sqrt (((2 * m : ℕ) : ℝ)) * Real.sqrt (((2 * m - 1 : ℕ)) : ℝ))
        * (Real.sqrt (((2 * m : ℕ) : ℝ) + 1) * Real.sqrt (((2 * m : ℕ) : ℝ) + 2)) := by
    refine mul_le_mul (mul_le_mul h1 h2 ?_ ?_) (mul_le_mul h3 h4 ?_ ?_) ?_ ?_
    all_goals positivity
  have hleft : (Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ))
      * (Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ)) = (m : ℝ) ^ 2 := by
    rw [Real.mul_self_sqrt hm0]
    ring
  rw [← hleft]
  exact hlow

/-- **The exchange term is unbounded below on the finite-occupation core.**  For every real
bound `B` there is a state whose exchange quadratic form is at most `B`. -/
theorem packetExchangeFam_two_unbounded_below :
    ∀ B : ℝ, ∃ u : FockAlg, (inner ℂ (toLp u) (toLp (packetExchangeFam 2 u)) : ℂ).re ≤ B := by
  intro B
  obtain ⟨m, hm⟩ := exists_nat_gt (max 1 (-B))
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by
    have := le_max_left (1 : ℝ) (-B)
    linarith [hm]
  have hmB : -B < (m : ℝ) := by
    have := le_max_right (1 : ℝ) (-B)
    linarith [hm]
  refine ⟨chainTrial m, ?_⟩
  have hmpos : 1 ≤ m := by exact_mod_cast hm1
  rw [inner_chainTrial m, Complex.ofReal_re]
  have hsq : (m : ℝ) ^ 2 ≤ chainCoef m := chainCoef_ge m hmpos
  have hmle : (m : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith
  have hcoef : -B / 2 ≤ (m : ℝ) ^ 2 := by
    by_cases hB : (0 : ℝ) ≤ -B
    · nlinarith [hmB, hmle]
    · nlinarith [sq_nonneg (m : ℝ), not_le.mp hB]
  linarith

end

end BookProof.Phi4
