import BookProof.Qym.ChapterYangMillsGaussHamiltonianDomain

/-!
# The `idxD` counterexample: `MonomialDomination` is false

`CONSOLIDATED_PLAN.md` §2026-11-28c records that the per-monomial bound `MonomialDomination` is
false for every non-abelian `GaugeAlgebra 8`.  This module gives the Lean proof of that
statement (`not_monomialDomination`), closing all five debts the plan entry lists.

## The argument

At the jet direction `i = idxD 0 0 1` and `d = 2`, the mixed monomial block is
`v_i ∂_i` with `v_i = ymGaussVec G 2 i = Σ_g (G.f 1 g 2) • X (idxD 0 0 g)`.  On the family
`x_N = X i ^ N`:

* **`v_i ∂_i x_N` grows like `N`.**  `∂_i (X i ^ N) = N · X i ^ (N-1)`
  (`pderiv_X_self_pow`), and `v_i` is independent of `X i` (`pderiv_idxDOne_ymGaussVec`), so the
  Fubini factorization gives the exact value `monoBlock_pow`:
  `‖v_i ∂_i x_N‖ · ‖1‖ = N · ‖X i ^ (N−1)‖ · ‖v_i‖`.
* **The Hamiltonian stays bounded.**  Every ingredient of `H` is independent of `X i`:
  `π_m` involves only `A`-coordinates, `B_m = magPoly` only `A`- and jet coordinates outside
  `idxD 0 0 1` (`pderiv_idxDOne_magPoly`), and the `idxD 0 0 1` jet coordinate occurs in `B_m`
  only with the vanishing Levi-Civita coefficient `ε_{· 0 0}`.  Hence `π_m² x_N = X i ^ N · s_m`
  (`momOp_sq_X_pow_of_ne`) and `B_m² x_N = X i ^ N · (B_m)²`, both with the second factor
  independent of `X i`; Fubini again gives the `N`-uniform bound `ham_pow`.
* **`‖x_N‖` grows like `√(2N)`.**  `‖X i ^ k‖² = M_{2k} · M_0 ^ 98`
  (`norm_pgLp_X_pow_sq`), and `M_{2N} = (2N−1) M_{2N−2}` (`gaussMoment_two_mul`), so the ratio
  `‖v_i ∂_i x_N‖ / ‖x_N‖` behaves like `N / √(2N−1) → ∞` (`tendsto_sq_div_atTop`).

A domination `‖v_i ∂_i x‖ ≤ C (‖H x‖ + ‖x‖)` would therefore force `N²/(2N−1)` to stay bounded,
which it does not.

## Supporting lemmas

* **Independence of a polynomial from one coordinate.**  `coeff_pderiv` computes the coefficients
  of `pderiv i p`, and `coeff_eq_zero_of_pderiv_eq_zero` draws the consequence the argument uses:
  if `pderiv i s = 0` then every monomial of `s` has exponent `0` at `i`.
* **The Fubini factorization** (`gaussInt_X_pow_mul_of_indep`, `norm_pgLp_mul_of_indep`).  For a
  power `X_i ^ k` of the `i`-th coordinate and a polynomial `s` independent of that coordinate,

  `gaussInt (X_i ^ k * s) * gaussInt 1 = gaussInt (X_i ^ k) * gaussInt s`,

  and in `L²` form `‖pgLp (X_i ^ k * s)‖ * ‖pgLp 1‖ = ‖pgLp (X_i ^ k)‖ * ‖pgLp s‖`.  This is
  Fubini on monomials: `gaussInt_monomial` already factors the integral over the `d` coordinates,
  and independence says the `i`-th one-dimensional factor is `M k` in the first integral and
  `M 0` in the second.
* **The momentum operator on a coordinate power.**  `momOp_eq` writes `π_a` with explicit
  coefficients, `momOp_mul_of_indep` is the product rule for an independent factor, and
  `momOp_X_pow_of_ne`/`momOp_sq_X_pow_of_ne` are the two evaluations on `X i ^ N` for `a ≠ i`.

## Boundary

The orthogonality of distinct monomials is *not* asserted as a hypothesis anywhere: the
`gaussInt` of a product of two monomials with a coordinate of exponent `1` vanishes because the
one-dimensional moment `M_1` does, and the module avoids that step entirely by using the
Fubini factorization, which needs only `pderiv i s = 0`.  (`§2026-11-28c`'s prose calls the
monomials "pairwise orthogonal"; the true statement is coordinatewise factorization.)
Nothing here says the abelian algebra is dominated or not — at `ymGaussVec G d i = 0` the block
vanishes and `MonomialDomination` holds with any positive constant.
-/

namespace BookProof.Qym.IdxDBound

open MeasureTheory MvPolynomial
open BookProof.HermiteProductCore BookProof.YangMillsHermite BookProof.YangMillsFriedrichs
open BookProof.Qym.GaussHamiltonianDomain BookProof.Qym.GaussHamiltonianClosure
open BookProof.BrstYmCommute BookProof.BookBrstYangMills

noncomputable section

variable {d : ℕ}

/-! ## Coefficients of `pderiv` -/

/-- The `i`-th coordinate of a shifted exponent. -/
theorem add_single_apply_self (b : Fin d →₀ ℕ) (i : Fin d) (k : ℕ) :
    (b + Finsupp.single i k) i = b i + k := by
  rw [Finsupp.add_apply, Finsupp.single_eq_same]

/-- The other coordinates of a shifted exponent. -/
theorem add_single_apply_of_ne {b : Fin d →₀ ℕ} {i j : Fin d} (h : j ≠ i) (k : ℕ) :
    (b + Finsupp.single i k) j = b j := by
  rw [Finsupp.add_apply, Finsupp.single_eq_of_ne h, add_zero]

/-- Cancelling a shift, for `ℕ`-valued exponents. -/
theorem add_single_sub_single (s : Fin d →₀ ℕ) (i : Fin d) (k : ℕ) :
    (s + Finsupp.single i k) - Finsupp.single i k = s := by
  ext j
  by_cases hj : j = i
  · subst hj
    simp
  · simp

/-- Re-adding a shift that is actually present. -/
theorem sub_single_add_single {u : Fin d →₀ ℕ} (i : Fin d) (h : 1 ≤ u i) :
    (u - Finsupp.single i (1 : ℕ)) + Finsupp.single i 1 = u := by
  ext j
  by_cases hj : j = i
  · rw [hj, Finsupp.add_apply, Finsupp.single_eq_same]
    have hsub : (u - Finsupp.single i (1 : ℕ)) i = u i - 1 := by simp
    rw [hsub]
    omega
  · simp [Finsupp.single_eq_of_ne hj]

/-- **The coefficient of `pderiv i p`.**  Differentiating in the `i`-th coordinate shifts the
exponent up by one at `i` and multiplies by that exponent. -/
theorem coeff_pderiv (i : Fin d) (p : MvPolynomial (Fin d) ℂ) (s : Fin d →₀ ℕ) :
    MvPolynomial.coeff s (MvPolynomial.pderiv i p)
      = MvPolynomial.coeff (s + Finsupp.single i (1 : ℕ)) p
        * (((s + Finsupp.single i (1 : ℕ)) i : ℕ) : ℂ) := by
  induction p using MvPolynomial.induction_on' with
  | monomial u a =>
      rw [MvPolynomial.pderiv_monomial, MvPolynomial.coeff_monomial,
        MvPolynomial.coeff_monomial]
      by_cases hui : u i = 0
      · have hne : u ≠ s + Finsupp.single i 1 := by
          intro hh
          have hle : u i = s i + 1 := by
            rw [hh, add_single_apply_self]
          omega
        rw [if_neg hne, zero_mul]
        by_cases h : u - Finsupp.single i (1 : ℕ) = s
        · rw [if_pos h, hui]
          simp
        · rw [if_neg h]
      · have hui1 : 1 ≤ u i := by omega
        have hsplit := sub_single_add_single (u := u) i hui1
        by_cases h : u - Finsupp.single i (1 : ℕ) = s
        · have hu : u = s + Finsupp.single i 1 := by
            rw [← h]
            exact hsplit.symm
          rw [if_pos h, if_pos hu, hu]
        · have hu : u ≠ s + Finsupp.single i 1 := by
            intro hh
            exact h (by rw [hh, add_single_sub_single])
          rw [if_neg h, if_neg hu, zero_mul]
  | add p q hp hq =>
      rw [map_add, MvPolynomial.coeff_add, MvPolynomial.coeff_add, hp, hq]
      ring

/-- **A polynomial with `pderiv i s = 0` has no `X i`.**  Every monomial of `s` has exponent `0`
in the coordinate `i` — the form of the Fubini hypothesis the counterexample uses. -/
theorem coeff_eq_zero_of_pderiv_eq_zero {s : MvPolynomial (Fin d) ℂ} {i : Fin d}
    (hs : MvPolynomial.pderiv i s = 0) {a : Fin d →₀ ℕ} (ha : 1 ≤ a i) :
    MvPolynomial.coeff a s = 0 := by
  have h := coeff_pderiv i s (a - Finsupp.single i (1 : ℕ))
  rw [hs, MvPolynomial.coeff_zero] at h
  rw [sub_single_add_single i ha] at h
  have hai : ((a i : ℕ) : ℂ) ≠ 0 := by
    have hpos : a i ≠ 0 := by omega
    exact_mod_cast hpos
  exact (mul_eq_zero.1 h.symm).resolve_right hai

/-! ## The Gaussian integral of a monomial with a coefficient -/

/-- `gaussInt` of a monomial with an arbitrary complex coefficient. -/
theorem gaussInt_monomial_mul (a : Fin d →₀ ℕ) (c : ℂ) :
    gaussInt (MvPolynomial.monomial a c) = c * ∏ i, ((gaussMoment (a i) : ℝ) : ℂ) := by
  have h : MvPolynomial.monomial a c = c • MvPolynomial.monomial a (1 : ℂ) := by
    rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  rw [h, gaussInt_smul, gaussInt_monomial]

/-- A power of a coordinate is fixed by the coefficient conjugation. -/
theorem starP_X_pow (i : Fin d) (k : ℕ) :
    starP ((MvPolynomial.X i : MvPolynomial (Fin d) ℂ) ^ k)
      = (MvPolynomial.X i : MvPolynomial (Fin d) ℂ) ^ k := by
  have h : starP ((MvPolynomial.X i : MvPolynomial (Fin d) ℂ) ^ k)
      = (starP (MvPolynomial.X i : MvPolynomial (Fin d) ℂ)) ^ k :=
    map_pow (MvPolynomial.map (starRingEnd ℂ)) _ k
  rw [h, starP_X]

/-- The squared `L²` norm of a core vector is the Gaussian integral of the conjugated square. -/
theorem normSq_pgLp_eq (r : MvPolynomial (Fin d) ℂ) :
    (‖pgLp r‖ : ℂ) ^ 2 = gaussInt (starP r * r) := by
  rw [← inner_pgLp_pgLp, inner_self_eq_norm_sq_to_K]
  rfl

/-! ## Fubini: `gaussInt (Xᵢᵏ · s)` for `s` independent of `xᵢ` -/

set_option maxHeartbeats 1000000 in
-- the monomial expansion and the `∏`-splits need more than the default budget
/-- **The Fubini factorization for the Gaussian integral.**  If `s` is independent of the `i`-th
coordinate, the Gaussian integral of `X i ^ k * s` factors through the one-dimensional moment
`M k` and the integral of `s`, normalized by `gaussInt 1`. -/
theorem gaussInt_X_pow_mul_of_indep (i : Fin d) (k : ℕ) {s : MvPolynomial (Fin d) ℂ}
    (hs : MvPolynomial.pderiv i s = 0) :
    gaussInt ((MvPolynomial.X i : MvPolynomial (Fin d) ℂ) ^ k * s)
        * gaussInt (1 : MvPolynomial (Fin d) ℂ)
      = gaussInt ((MvPolynomial.X i : MvPolynomial (Fin d) ℂ) ^ k) * gaussInt s := by
  classical
  have hexp : s = ∑ b ∈ s.support, MvPolynomial.monomial b (MvPolynomial.coeff b s) :=
    MvPolynomial.as_sum s
  have hb0 : ∀ b ∈ s.support, b i = 0 := by
    intro b hb
    by_contra hne
    exact (MvPolynomial.mem_support_iff.1 hb) (coeff_eq_zero_of_pderiv_eq_zero hs (by omega))
  -- the common factor: the product over the coordinates other than `i`
  set T : ℂ := ∑ b ∈ s.support, MvPolynomial.coeff b s
    * ∏ j ∈ Finset.univ.erase i, ((gaussMoment (b j) : ℝ) : ℂ) with hT
  have hsval : gaussInt s = ((gaussMoment 0 : ℝ) : ℂ) * T := by
    rw [hexp, gaussInt_sum]
    simp only [gaussInt_monomial_mul]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b hb => ?_
    have hprod : ∏ j, ((gaussMoment (b j) : ℝ) : ℂ)
        = ((gaussMoment (b i) : ℝ) : ℂ)
          * ∏ j ∈ Finset.univ.erase i, ((gaussMoment (b j) : ℝ) : ℂ) :=
      (Finset.mul_prod_erase _ _ (Finset.mem_univ i)).symm
    rw [hprod, hb0 b hb]
    ring
  have hpowk : ∀ k : ℕ, gaussInt ((MvPolynomial.X i : MvPolynomial (Fin d) ℂ) ^ k)
      = ((gaussMoment k : ℝ) : ℂ)
        * ∏ j ∈ Finset.univ.erase i, ((gaussMoment 0 : ℝ) : ℂ) := by
    intro k
    rw [MvPolynomial.X_pow_eq_monomial, gaussInt_monomial,
      ← Finset.mul_prod_erase (Finset.univ : Finset (Fin d))
        (fun j => ((gaussMoment ((Finsupp.single i k : Fin d →₀ ℕ) j) : ℝ) : ℂ))
        (Finset.mem_univ i)]
    rw [Finsupp.single_eq_same]
    congr 1
    exact Finset.prod_congr rfl fun j hj =>
      congrArg (fun n => ((gaussMoment n : ℝ) : ℂ))
        (Finsupp.single_eq_of_ne (Finset.mem_erase.1 hj).1)
  have hone : gaussInt (1 : MvPolynomial (Fin d) ℂ)
      = ((gaussMoment 0 : ℝ) : ℂ)
        * ∏ j ∈ Finset.univ.erase i, ((gaussMoment 0 : ℝ) : ℂ) := by
    simpa using hpowk 0
  have hkey : gaussInt ((MvPolynomial.X i : MvPolynomial (Fin d) ℂ) ^ k * s)
      = ((gaussMoment k : ℝ) : ℂ) * T := by
    have hstep : ∀ b : Fin d →₀ ℕ,
        (MvPolynomial.X i : MvPolynomial (Fin d) ℂ) ^ k
            * MvPolynomial.monomial b (MvPolynomial.coeff b s)
          = MvPolynomial.monomial (b + Finsupp.single i k) (MvPolynomial.coeff b s) := by
      intro b
      rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul, one_mul, add_comm]
    rw [hexp, Finset.mul_sum, gaussInt_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b hb => ?_
    rw [hstep b, gaussInt_monomial_mul]
    have hprod : ∏ j, ((gaussMoment ((b + Finsupp.single i k) j) : ℝ) : ℂ)
        = ((gaussMoment k : ℝ) : ℂ)
          * ∏ j ∈ Finset.univ.erase i, ((gaussMoment (b j) : ℝ) : ℂ) := by
      rw [← Finset.mul_prod_erase (Finset.univ : Finset (Fin d))
        (fun j => ((gaussMoment ((b + Finsupp.single i k) j) : ℝ) : ℂ))
        (Finset.mem_univ i)]
      rw [add_single_apply_self, hb0 b hb, zero_add]
      congr 1
      exact Finset.prod_congr rfl fun j hj =>
        congrArg (fun n => ((gaussMoment n : ℝ) : ℂ))
          (add_single_apply_of_ne (Finset.mem_erase.1 hj).1 k)
    rw [hprod]
    ring
  rw [hkey, hone, hpowk k, hsval]
  ring

/-- **The Fubini factorization in `L²` form**: for `s` independent of the `i`-th coordinate,
`‖pgLp (Xᵢᵏ · s)‖ · ‖pgLp 1‖ = ‖pgLp (Xᵢᵏ)‖ · ‖pgLp s‖`. -/
theorem norm_pgLp_mul_of_indep (i : Fin d) (k : ℕ) {s : MvPolynomial (Fin d) ℂ}
    (hs : MvPolynomial.pderiv i s = 0) :
    ‖pgLp ((MvPolynomial.X i : MvPolynomial (Fin d) ℂ) ^ k * s)‖
      * ‖pgLp (1 : MvPolynomial (Fin d) ℂ)‖
      = ‖pgLp ((MvPolynomial.X i : MvPolynomial (Fin d) ℂ) ^ k)‖ * ‖pgLp s‖ := by
  have hstarp : MvPolynomial.pderiv i (starP s) = 0 := by
    rw [← starP_pderiv i s, hs]
    exact map_zero _
  have hprod : MvPolynomial.pderiv i (starP s * s) = 0 := by
    rw [Derivation.leibniz, hstarp, hs, smul_zero, smul_zero, add_zero]
  have e1 : starP ((MvPolynomial.X i : MvPolynomial (Fin d) ℂ) ^ k * s)
        * ((MvPolynomial.X i : MvPolynomial (Fin d) ℂ) ^ k * s)
      = (MvPolynomial.X i : MvPolynomial (Fin d) ℂ) ^ (2 * k) * (starP s * s) := by
    rw [starP_mul, starP_X_pow]
    have hX : (MvPolynomial.X i : MvPolynomial (Fin d) ℂ) ^ k
          * (MvPolynomial.X i : MvPolynomial (Fin d) ℂ) ^ k
        = (MvPolynomial.X i : MvPolynomial (Fin d) ℂ) ^ (2 * k) := by
      rw [← pow_add, show k + k = 2 * k from by ring]
    calc (MvPolynomial.X i : MvPolynomial (Fin d) ℂ) ^ k * starP s
          * ((MvPolynomial.X i : MvPolynomial (Fin d) ℂ) ^ k * s)
        = ((MvPolynomial.X i) ^ k * (MvPolynomial.X i) ^ k) * (starP s * s) := by ring
      _ = (MvPolynomial.X i : MvPolynomial (Fin d) ℂ) ^ (2 * k) * (starP s * s) := by
          rw [hX]
  have e2 : starP ((MvPolynomial.X i : MvPolynomial (Fin d) ℂ) ^ k)
        * (MvPolynomial.X i : MvPolynomial (Fin d) ℂ) ^ k
      = (MvPolynomial.X i : MvPolynomial (Fin d) ℂ) ^ (2 * k) := by
    rw [starP_X_pow, ← pow_add, show k + k = 2 * k from by ring]
  have e3 : starP (1 : MvPolynomial (Fin d) ℂ) * 1 = 1 := by simp [starP]
  have h1 : (‖pgLp ((MvPolynomial.X i : MvPolynomial (Fin d) ℂ) ^ k * s)‖ : ℂ) ^ 2
        * (‖pgLp (1 : MvPolynomial (Fin d) ℂ)‖ : ℂ) ^ 2
      = (‖pgLp ((MvPolynomial.X i : MvPolynomial (Fin d) ℂ) ^ k)‖ : ℂ) ^ 2
        * (‖pgLp s‖ : ℂ) ^ 2 := by
    rw [normSq_pgLp_eq, normSq_pgLp_eq, normSq_pgLp_eq, normSq_pgLp_eq, e1, e2, e3]
    exact gaussInt_X_pow_mul_of_indep i (2 * k) hprod
  have hreal : ‖pgLp ((MvPolynomial.X i : MvPolynomial (Fin d) ℂ) ^ k * s)‖ ^ 2
        * ‖pgLp (1 : MvPolynomial (Fin d) ℂ)‖ ^ 2
      = ‖pgLp ((MvPolynomial.X i : MvPolynomial (Fin d) ℂ) ^ k)‖ ^ 2 * ‖pgLp s‖ ^ 2 := by
    have h := h1
    push_cast at h
    exact_mod_cast h
  have hsqa : (‖pgLp ((MvPolynomial.X i : MvPolynomial (Fin d) ℂ) ^ k * s)‖
        * ‖pgLp (1 : MvPolynomial (Fin d) ℂ)‖) ^ 2
      = (‖pgLp ((MvPolynomial.X i : MvPolynomial (Fin d) ℂ) ^ k)‖ * ‖pgLp s‖) ^ 2 := by
    rw [mul_pow, mul_pow]
    exact hreal
  have hnn1 : 0 ≤ ‖pgLp ((MvPolynomial.X i : MvPolynomial (Fin d) ℂ) ^ k * s)‖
      * ‖pgLp (1 : MvPolynomial (Fin d) ℂ)‖ := by positivity
  have hnn2 : 0 ≤ ‖pgLp ((MvPolynomial.X i : MvPolynomial (Fin d) ℂ) ^ k)‖ * ‖pgLp s‖ := by
    positivity
  calc ‖pgLp ((MvPolynomial.X i : MvPolynomial (Fin d) ℂ) ^ k * s)‖
        * ‖pgLp (1 : MvPolynomial (Fin d) ℂ)‖
      = Real.sqrt ((‖pgLp ((MvPolynomial.X i : MvPolynomial (Fin d) ℂ) ^ k * s)‖
          * ‖pgLp (1 : MvPolynomial (Fin d) ℂ)‖) ^ 2) := (Real.sqrt_sq hnn1).symm
    _ = Real.sqrt ((‖pgLp ((MvPolynomial.X i : MvPolynomial (Fin d) ℂ) ^ k)‖
          * ‖pgLp s‖) ^ 2) := by rw [hsqa]
    _ = ‖pgLp ((MvPolynomial.X i : MvPolynomial (Fin d) ℂ) ^ k)‖ * ‖pgLp s‖ :=
        Real.sqrt_sq hnn2

/-! ## The divergence of the ratio -/

/-- `√(N/2) → ∞`. -/
theorem tendsto_sqrt_half_atTop :
    Filter.Tendsto (fun N : ℕ => Real.sqrt ((N : ℝ) / 2)) Filter.atTop Filter.atTop := by
  have h2 : Filter.Tendsto (fun N : ℕ => (N : ℝ) / 2) Filter.atTop Filter.atTop :=
    Filter.Tendsto.atTop_div_const (by norm_num) tendsto_natCast_atTop_atTop
  exact Real.tendsto_sqrt_atTop.comp h2

/-- **`N / √(2N − 1) → ∞`.**  For `N ≥ 1` the ratio dominates `√(N/2)`, because
`(N/√(2N−1))² = N²/(2N−1) ≥ N/2`. -/
theorem tendsto_nat_div_sqrt_atTop :
    Filter.Tendsto (fun N : ℕ => (N : ℝ) / Real.sqrt (2 * (N : ℝ) - 1))
      Filter.atTop Filter.atTop := by
  refine Filter.tendsto_atTop_mono' Filter.atTop ?_ tendsto_sqrt_half_atTop
  refine Filter.eventually_atTop.2 ⟨1, fun N hN => ?_⟩
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hpos : 0 < Real.sqrt (2 * (N : ℝ) - 1) :=
    Real.sqrt_pos.2 (by nlinarith)
  rw [le_div_iff₀ hpos]
  have hu2 : Real.sqrt ((N : ℝ) / 2) ^ 2 = (N : ℝ) / 2 :=
    Real.sq_sqrt (by positivity)
  have ht2 : Real.sqrt (2 * (N : ℝ) - 1) ^ 2 = 2 * (N : ℝ) - 1 :=
    Real.sq_sqrt (by nlinarith)
  have hsq : (Real.sqrt ((N : ℝ) / 2) * Real.sqrt (2 * (N : ℝ) - 1)) ^ 2 ≤ (N : ℝ) ^ 2 := by
    rw [mul_pow, hu2, ht2]
    nlinarith
  have hnn : 0 ≤ Real.sqrt ((N : ℝ) / 2) * Real.sqrt (2 * (N : ℝ) - 1) := by positivity
  nlinarith [hsq, hnn, sq_nonneg
      (Real.sqrt ((N : ℝ) / 2) * Real.sqrt (2 * (N : ℝ) - 1) - N),
    sq_nonneg (Real.sqrt ((N : ℝ) / 2) * Real.sqrt (2 * (N : ℝ) - 1) + N)]

/-! ## Debt 2: the two vanishing derivatives at `i = idxD 0 0 1` -/

/-- `pderiv` in the jet direction `idxD 0 0 1` kills every `A`-coordinate: the two blocks are
index-disjoint. -/
theorem pderiv_idxDOne_X_idxA (j : Fin 3) (b : Fin 8) :
    MvPolynomial.pderiv (idxD 0 0 1)
      (MvPolynomial.X (idxA j b) : MvPolynomial (Fin 99) ℂ) = 0 :=
  MvPolynomial.pderiv_X_of_ne (idxA_ne_idxD j b 0 0 1)

/-- `pderiv` in the jet direction `idxD 0 0 1` acts on a jet coordinate by the Kronecker delta. -/
theorem pderiv_idxDOne_X_idxD (j k : Fin 3) (b : Fin 8) :
    MvPolynomial.pderiv (idxD 0 0 1)
      (MvPolynomial.X (idxD j k b) : MvPolynomial (Fin 99) ℂ)
      = if idxD j k b = idxD 0 0 1 then (1 : MvPolynomial (Fin 99) ℂ)
          else (0 : MvPolynomial (Fin 99) ℂ) := by
  rw [MvPolynomial.pderiv_X, Pi.single_apply]

/-- **The `(j,k)`-th summand of `magPoly` is independent of `X (idxD 0 0 1)`.**  The jet coordinate
occurs only at `(j,k,a) = (0,0,1)`, where the Levi-Civita coefficient `ε_{i' 0 0}` vanishes, and
the `A`-block does not involve the jet coordinate at all. -/
theorem pderiv_idxDOne_magTerm (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) (i' j k : Fin 3) (a : Fin 8) :
    MvPolynomial.pderiv (idxD 0 0 1)
      (((levi i' j k : ℝ) : ℂ) •
        ((MvPolynomial.X (idxD j k a) : MvPolynomial (Fin 99) ℂ)
          + ∑ b : Fin 8, ∑ c : Fin 8, ((fabc a b c : ℝ) : ℂ) •
              ((MvPolynomial.X (idxA j b) : MvPolynomial (Fin 99) ℂ) *
                (MvPolynomial.X (idxA k c) : MvPolynomial (Fin 99) ℂ))))
      = (0 : MvPolynomial (Fin 99) ℂ) := by
  have hA : MvPolynomial.pderiv (idxD 0 0 1)
      (∑ b : Fin 8, ∑ c : Fin 8, ((fabc a b c : ℝ) : ℂ) •
        ((MvPolynomial.X (idxA j b) : MvPolynomial (Fin 99) ℂ) *
          (MvPolynomial.X (idxA k c) : MvPolynomial (Fin 99) ℂ)))
      = (0 : MvPolynomial (Fin 99) ℂ) := by
    rw [map_sum]
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [map_sum]
    refine Finset.sum_eq_zero fun c _ => ?_
    rw [Derivation.map_smul, Derivation.leibniz, pderiv_idxDOne_X_idxA,
      pderiv_idxDOne_X_idxA]
    simp
  rw [Derivation.map_smul, map_add, hA, add_zero, pderiv_idxDOne_X_idxD]
  by_cases h : idxD j k a = idxD 0 0 1
  · obtain ⟨rfl, rfl, rfl⟩ : j = 0 ∧ k = 0 ∧ a = 1 := by
      have h' : ((j, (k, a)) : Fin 3 × Fin 3 × Fin 8) = (0, (0, 1)) := idxD_injective h
      exact ⟨congrArg Prod.fst h', congrArg (fun p => p.2.1) h',
        congrArg (fun p => p.2.2) h'⟩
    simp [levi]
  · rw [if_neg h]
    simp

/-- **The magnetic field `B_{i' a}` is independent of `X (idxD 0 0 1)`** (debt 2 of
§2026-11-28c, first half). -/
theorem pderiv_idxDOne_magPoly (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) (i' : Fin 3) (a : Fin 8) :
    MvPolynomial.pderiv (idxD 0 0 1) (magPoly fabc i' a) = 0 := by
  rw [magPoly, map_sum]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [map_sum]
  exact Finset.sum_eq_zero fun k _ => pderiv_idxDOne_magTerm fabc i' j k a

/-- **The Gauss coefficient `v_i = ymGaussVec G 2 i` at `i = idxD 0 0 1` is independent of
`X i`** (debt 2 of §2026-11-28c, second half).  The `g = 1` term of the colour sum carries
`f_{11d} = 0` by antisymmetry of the structure constants. -/
theorem pderiv_idxDOne_ymGaussVec (G : GaugeAlgebra 8) :
    MvPolynomial.pderiv (idxD 0 0 1) (ymGaussVec G 2 (idxD 0 0 1)) = 0 := by
  rw [ymGaussVec_idxD, map_sum]
  refine Finset.sum_eq_zero fun g _ => ?_
  rw [Derivation.map_smul, pderiv_idxDOne_X_idxD]
  by_cases hg : g = 1
  · subst hg
    have hf : G.f 1 1 2 = 0 := by
      have h := G.antisymm 1 1 2
      linarith
    rw [hf]
    simp
  · rw [if_neg]
    · simp
    · intro h
      refine hg (Fin.ext ?_)
      have hv := congrArg Fin.val h
      simp only [idxD] at hv
      omega

/-! ## The `L²` norms of the coordinate powers

`‖X i ^ k‖² = M_{2k} · M_0 ^ (d − 1)`: the Gaussian measure is a product, only the `i`-th
coordinate carries the power `2k`, and every other coordinate contributes `M_0`. -/

theorem gaussInt_X_pow_eq (i : Fin d) (k : ℕ) :
    gaussInt ((MvPolynomial.X i : MvPolynomial (Fin d) ℂ) ^ k)
      = ((gaussMoment k * gaussMoment 0 ^ (d - 1) : ℝ) : ℂ) := by
  rw [MvPolynomial.X_pow_eq_monomial, gaussInt_monomial,
    ← Finset.mul_prod_erase (Finset.univ : Finset (Fin d))
      (fun j => ((gaussMoment ((Finsupp.single i k : Fin d →₀ ℕ) j) : ℝ) : ℂ))
      (Finset.mem_univ i),
    Finsupp.single_eq_same]
  have hcard : (Finset.univ.erase i : Finset (Fin d)).card = d - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
  have hprod : ∏ j ∈ Finset.univ.erase i,
      ((gaussMoment ((Finsupp.single i k : Fin d →₀ ℕ) j) : ℝ) : ℂ)
      = ((gaussMoment 0 ^ (d - 1) : ℝ) : ℂ) := by
    have hzero : ∀ j ∈ Finset.univ.erase i,
        ((gaussMoment ((Finsupp.single i k : Fin d →₀ ℕ) j) : ℝ) : ℂ)
          = ((gaussMoment 0 : ℝ) : ℂ) := by
      intro j hj
      rw [Finsupp.single_eq_of_ne (Finset.mem_erase.1 hj).1]
    rw [Finset.prod_congr rfl hzero, Finset.prod_const, hcard]
    push_cast
    rfl
  rw [hprod]
  push_cast
  ring

/-- The squared `L²` norm of a coordinate power. -/
theorem norm_pgLp_X_pow_sq (i : Fin d) (k : ℕ) :
    ‖pgLp ((MvPolynomial.X i : MvPolynomial (Fin d) ℂ) ^ k)‖ ^ 2
      = gaussMoment (2 * k) * gaussMoment 0 ^ (d - 1) := by
  have hst : starP ((MvPolynomial.X i : MvPolynomial (Fin d) ℂ) ^ k)
      * (MvPolynomial.X i : MvPolynomial (Fin d) ℂ) ^ k
      = (MvPolynomial.X i : MvPolynomial (Fin d) ℂ) ^ (2 * k) := by
    rw [starP_X_pow, ← pow_add, show k + k = 2 * k from by ring]
  have h := normSq_pgLp_eq ((MvPolynomial.X i : MvPolynomial (Fin d) ℂ) ^ k)
  rw [hst, gaussInt_X_pow_eq] at h
  push_cast at h
  exact_mod_cast h

theorem pgLp_smul' (c : ℂ) (p : MvPolynomial (Fin d) ℂ) : pgLp (c • p) = c • pgLp p := by
  rw [← pgMap_apply, ← pgMap_apply]
  exact map_smul pgMap c p

theorem pgLp_ne_zero {p : MvPolynomial (Fin d) ℂ} (hp : p ≠ 0) : pgLp p ≠ 0 := by
  intro h
  refine hp (pgMap_injective ?_)
  rw [pgMap_apply, h]
  exact (map_zero pgMap).symm

theorem norm_pgLp_pos {p : MvPolynomial (Fin d) ℂ} (hp : p ≠ 0) : 0 < ‖pgLp p‖ :=
  norm_pos_iff.2 (pgLp_ne_zero hp)

/-! ## The momentum operator on a coordinate power

`π_a` at a coordinate `a` distinct from `i` sees `X i ^ N` as a constant: `∂_a` kills it, so
`π_a` only multiplies.  This is what makes the Hamiltonian's action on `X i ^ N` computable
without any commutation theorem for the full operator. -/

theorem pderiv_X_pow_of_ne {a i : Fin d} (h : a ≠ i) (N : ℕ) :
    MvPolynomial.pderiv a ((MvPolynomial.X i : MvPolynomial (Fin d) ℂ) ^ N) = 0 := by
  rw [MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X_of_ne (Ne.symm h)]
  simp

/-- The momentum operator written with explicit coefficients. -/
theorem momOp_eq (a : Fin d) (p : MvPolynomial (Fin d) ℂ) :
    momOp a p = MvPolynomial.C (-Complex.I) *
      (MvPolynomial.pderiv a p
        - MvPolynomial.C ((1 / 2 : ℝ) : ℂ) * (MvPolynomial.X a * p)) := by
  rw [momOp_apply, smul_eq_C_mul, smul_eq_C_mul]

/-- The coefficient identity behind the two momentum evaluations. -/
theorem C_neg_I_mul_half (d : ℕ) :
    -(MvPolynomial.C (-Complex.I) * MvPolynomial.C ((1 / 2 : ℝ) : ℂ))
      = (MvPolynomial.C (Complex.I / 2) : MvPolynomial (Fin d) ℂ) := by
  rw [← MvPolynomial.C_mul, ← map_neg]
  congr 1
  push_cast
  ring

/-- `π_a` applied to an `a`-power. -/
theorem momOp_X_self {a : Fin d} :
    momOp a (MvPolynomial.X a : MvPolynomial (Fin d) ℂ)
      = MvPolynomial.C (-Complex.I)
        + MvPolynomial.C (Complex.I / 2) * MvPolynomial.X a ^ 2 := by
  rw [momOp_eq, MvPolynomial.pderiv_X_self]
  linear_combination (MvPolynomial.X a * MvPolynomial.X a) * C_neg_I_mul_half d

/-- `π_a` is a derivation up to the `−i` term: an independent factor passes straight through. -/
theorem momOp_mul_of_indep {a : Fin d} {f g : MvPolynomial (Fin d) ℂ}
    (hf : MvPolynomial.pderiv a f = 0) : momOp a (f * g) = f * momOp a g := by
  rw [momOp_eq, momOp_eq, Derivation.leibniz, hf, smul_zero, smul_eq_mul, add_zero]
  ring

/-- **`π_a` applied to a coordinate power `X i ^ N` with `a ≠ i`.** -/
theorem momOp_X_pow_of_ne {a i : Fin d} (h : a ≠ i) (N : ℕ) :
    momOp a ((MvPolynomial.X i : MvPolynomial (Fin d) ℂ) ^ N)
      = MvPolynomial.C (Complex.I / 2) *
          ((MvPolynomial.X a : MvPolynomial (Fin d) ℂ) * MvPolynomial.X i ^ N) := by
  rw [momOp_eq, pderiv_X_pow_of_ne h]
  linear_combination
    ((MvPolynomial.X a : MvPolynomial (Fin d) ℂ) * MvPolynomial.X i ^ N) * C_neg_I_mul_half d

/-- **`π_a²` applied to a coordinate power `X i ^ N` with `a ≠ i`.**  The result is `X i ^ N`
times a polynomial in `X a` alone — in particular it is independent of `X i`. -/
theorem momOp_sq_X_pow_of_ne {a i : Fin d} (h : a ≠ i) (N : ℕ) :
    momOp a (momOp a ((MvPolynomial.X i : MvPolynomial (Fin d) ℂ) ^ N))
      = ((MvPolynomial.X i : MvPolynomial (Fin d) ℂ) ^ N)
        * (MvPolynomial.C (Complex.I / 2) *
            (MvPolynomial.C (-Complex.I)
              + MvPolynomial.C (Complex.I / 2) * MvPolynomial.X a ^ 2)) := by
  have hp : MvPolynomial.pderiv a ((MvPolynomial.X i : MvPolynomial (Fin d) ℂ) ^ N) = 0 :=
    pderiv_X_pow_of_ne h N
  calc momOp a (momOp a ((MvPolynomial.X i : MvPolynomial (Fin d) ℂ) ^ N))
      = momOp a (MvPolynomial.C (Complex.I / 2) *
          (MvPolynomial.X a * MvPolynomial.X i ^ N)) := by
        rw [momOp_X_pow_of_ne h]
    _ = MvPolynomial.C (Complex.I / 2) *
          momOp a (MvPolynomial.X a * MvPolynomial.X i ^ N) := by
        rw [momOp_mul_of_indep (f := MvPolynomial.C (Complex.I / 2))
          (g := (MvPolynomial.X a : MvPolynomial (Fin d) ℂ) * MvPolynomial.X i ^ N)
          MvPolynomial.pderiv_C]
    _ = MvPolynomial.C (Complex.I / 2) *
          momOp a (MvPolynomial.X i ^ N * MvPolynomial.X a) := by
        rw [mul_comm (MvPolynomial.X a : MvPolynomial (Fin d) ℂ) (MvPolynomial.X i ^ N)]
    _ = MvPolynomial.C (Complex.I / 2) *
          (MvPolynomial.X i ^ N * momOp a (MvPolynomial.X a)) := by
        rw [momOp_mul_of_indep (f := (MvPolynomial.X i : MvPolynomial (Fin d) ℂ) ^ N)
          (g := MvPolynomial.X a) hp]
    _ = ((MvPolynomial.X i : MvPolynomial (Fin d) ℂ) ^ N)
        * (MvPolynomial.C (Complex.I / 2) *
            (MvPolynomial.C (-Complex.I)
              + MvPolynomial.C (Complex.I / 2) * MvPolynomial.X a ^ 2)) := by
        rw [momOp_X_self]
        ring

/-- The derivative of a coordinate power in its own direction. -/
theorem pderiv_X_self_pow (i : Fin d) (N : ℕ) :
    MvPolynomial.pderiv i ((MvPolynomial.X i : MvPolynomial (Fin d) ℂ) ^ N)
      = MvPolynomial.C (N : ℂ) * (MvPolynomial.X i : MvPolynomial (Fin d) ℂ) ^ (N - 1) := by
  rw [MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X_self, mul_one]
  simp

/-! ## The transported operators on a coordinate power -/

theorem monomialBlock_equiv_apply (G : GaugeAlgebra 8) (d : Fin 8) (i : Fin 99)
    (p : MvPolynomial (Fin 99) ℂ) :
    ((monomialBlock G d i ((coreRepPoly 99).equiv p) : PolyCore) : L2d 99)
      = pgLp (ymGaussVec G d i * MvPolynomial.pderiv i p) := by
  rw [monomialBlock, LinearMap.comp_apply, CoreRep.coe_op,
    CoreRep.op_apply, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply,
    mulOp_apply]
  rfl

theorem piOps_equiv (m : Fin 24) (p : MvPolynomial (Fin 99) ℂ) :
    ((piOps (coreRepPoly 99) m ((coreRepPoly 99).equiv p) : PolyCore) : L2d 99)
      = pgLp (momOp (idxA (decodeSpace m) (decodeColor m)) p) := by
  rw [piOps, CoreRep.coe_op, LinearEquiv.symm_apply_apply]

theorem magOps_equiv (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) (m : Fin 24)
    (p : MvPolynomial (Fin 99) ℂ) :
    ((magOps (coreRepPoly 99) fabc m ((coreRepPoly 99).equiv p) : PolyCore) : L2d 99)
      = pgLp (magPoly fabc (decodeSpace m) (decodeColor m) * p) := by
  rw [magOps, CoreRep.coe_op, LinearEquiv.symm_apply_apply]
  rfl

theorem piOps_equiv_elem (m : Fin 24) (p : MvPolynomial (Fin 99) ℂ) :
    piOps (coreRepPoly 99) m ((coreRepPoly 99).equiv p)
      = (coreRepPoly 99).equiv (momOp (idxA (decodeSpace m) (decodeColor m)) p) := by
  apply Subtype.ext
  rw [piOps_equiv, CoreRep.coe_equiv]

theorem magOps_equiv_elem (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) (m : Fin 24)
    (p : MvPolynomial (Fin 99) ℂ) :
    magOps (coreRepPoly 99) fabc m ((coreRepPoly 99).equiv p)
      = (coreRepPoly 99).equiv (magPoly fabc (decodeSpace m) (decodeColor m) * p) := by
  apply Subtype.ext
  rw [magOps_equiv, CoreRep.coe_equiv]

/-! ## The counterexample: the `idxD` block is not dominated

Everything below is at `d = 2` and `i = idxD 0 0 1`.  The family is `x_N = X i ^ N`; the charge
block `v_i ∂_i` grows like `√N` on it, while the Hamiltonian stays bounded because every ingredient
of `H` is independent of `X i`. -/

/-- `idxD 0 0 ·` is injective on the colour index. -/
theorem idxD_zero_zero_eq {g : Fin 8} (h : idxD 0 0 g = idxD 0 0 0) : g = 0 := by
  have hv := congrArg Fin.val h
  simp only [idxD] at hv
  exact Fin.ext (by omega)

/-- The evaluation of the Gauss coefficient at a point that is `1` on `X (idxD 0 0 0)` and `0`
elsewhere. -/
theorem eval_ymGaussVec_idxD (G : GaugeAlgebra 8) (d : Fin 8) :
    MvPolynomial.eval (fun j => if j = idxD 0 0 0 then (1 : ℂ) else 0)
      (ymGaussVec G d (idxD 0 0 1)) = (G.f 1 0 d : ℂ) := by
  rw [ymGaussVec_idxD, map_sum]
  refine (Finset.sum_eq_single (0 : Fin 8) ?_ ?_).trans ?_
  · intro g _ hg
    have hne : idxD 0 0 g ≠ idxD 0 0 0 := fun h => hg (idxD_zero_zero_eq h)
    simp only [smul_eq_C_mul, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
    simp [hne]
  · intro h
    exact absurd (Finset.mem_univ 0) h
  · simp only [smul_eq_C_mul, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
    simp

/-- The Gauss coefficient `ymGaussVec G 2 (idxD 0 0 1)` is nonzero whenever `f₀₁₂ = 1`.
Its coefficient at `X (idxD 0 0 0)` is `f₁₀₂ = −f₀₁₂ = −1`. -/
theorem ymGaussVec_idxDOne_ne_zero (G : GaugeAlgebra 8) (hG : G.f 0 1 2 = 1) :
    ymGaussVec G 2 (idxD 0 0 1) ≠ 0 := by
  intro h
  have hcoe : (G.f 1 0 2 : ℂ) = -1 := by
    have h := G.antisymm 1 0 2
    rw [h, hG]
    norm_num
  have hev := eval_ymGaussVec_idxD G 2
  rw [h, map_zero] at hev
  rw [hcoe] at hev
  norm_num at hev

/-- The polynomial `t_a = (i/2)(−i + (i/2) X_a²)` left by `π_a²` on a power of another
coordinate. -/
def shiftPoly (a : Fin 99) : MvPolynomial (Fin 99) ℂ :=
  MvPolynomial.C (Complex.I / 2) *
    (MvPolynomial.C (-Complex.I) + MvPolynomial.C (Complex.I / 2) * MvPolynomial.X a ^ 2)

theorem pderiv_shiftPoly {j a : Fin 99} (h : a ≠ j) :
    MvPolynomial.pderiv j (shiftPoly a) = 0 := by
  rw [shiftPoly, MvPolynomial.pderiv_C_mul, map_add, MvPolynomial.pderiv_C,
    MvPolynomial.pderiv_C_mul, MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X_of_ne h]
  simp

theorem pderiv_magPoly_sq (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) (i' : Fin 3) (a : Fin 8) :
    MvPolynomial.pderiv (idxD 0 0 1) (magPoly fabc i' a * magPoly fabc i' a) = 0 := by
  rw [Derivation.leibniz, pderiv_idxDOne_magPoly]
  simp

/-! ### The two estimates on the family `x_N = X i ^ N` -/

/-- The Hamiltonian constant of the family: the norm of the Hamiltonian at `x_N`, divided by
`‖x_N‖`, is bounded by this number. -/
noncomputable def hamConst (G : GaugeAlgebra 8) : ℝ :=
  (1 / 2) * ((∑ m : Fin 24, ‖pgLp (shiftPoly (idxA (decodeSpace m) (decodeColor m)))‖)
    + ∑ m : Fin 24, ‖pgLp (magPoly G.f (decodeSpace m) (decodeColor m)
        * magPoly G.f (decodeSpace m) (decodeColor m))‖)

/-- **The charge block grows like `N`** on `x_N`: exactly
`‖v_i ∂_i x_N‖ · ‖1‖ = N · ‖X i ^ (N−1)‖ · ‖v_i‖`. -/
theorem monoBlock_pow (G : GaugeAlgebra 8) (N : ℕ) :
    ‖((monomialBlock G 2 (idxD 0 0 1)
          ((coreRepPoly 99).equiv
            ((MvPolynomial.X (idxD 0 0 1) : MvPolynomial (Fin 99) ℂ) ^ N))
        : PolyCore) : L2d 99)‖ * ‖pgLp (1 : MvPolynomial (Fin 99) ℂ)‖
      = (N : ℝ) * (‖pgLp ((MvPolynomial.X (idxD 0 0 1) : MvPolynomial (Fin 99) ℂ) ^ (N - 1))‖
          * ‖pgLp (ymGaussVec G 2 (idxD 0 0 1))‖) := by
  rw [monomialBlock_equiv_apply, pderiv_X_self_pow]
  have hswap : ymGaussVec G 2 (idxD 0 0 1)
        * (MvPolynomial.C (N : ℂ)
          * (MvPolynomial.X (idxD 0 0 1) : MvPolynomial (Fin 99) ℂ) ^ (N - 1))
      = MvPolynomial.C (N : ℂ)
        * ((MvPolynomial.X (idxD 0 0 1) : MvPolynomial (Fin 99) ℂ) ^ (N - 1)
          * ymGaussVec G 2 (idxD 0 0 1)) := by ring
  rw [hswap, MvPolynomial.C_mul', pgLp_smul', norm_smul, Complex.norm_natCast]
  have hfub := norm_pgLp_mul_of_indep (d := 99) (idxD 0 0 1) (N - 1)
    (pderiv_idxDOne_ymGaussVec G)
  rw [mul_assoc, hfub]

set_option maxHeartbeats 2500000 in
-- the `Fin 24` sums, the coerced norms and the `L²` coercions need a large budget
/-- **The Hamiltonian is bounded on the family.**  Every ingredient of `H` is independent of
`X i`, so `π_m²` and `B_m²` both act as `X i ^ N` times a polynomial independent of `X i`, and the
Fubini factorization gives a bound uniform in `N`. -/
theorem ham_pow (G : GaugeAlgebra 8) (N : ℕ) :
    ‖ymHamiltonian (coreRepPoly 99) G.f
        ((coreRepPoly 99).equiv
          ((MvPolynomial.X (idxD 0 0 1) : MvPolynomial (Fin 99) ℂ) ^ N))‖
      * ‖pgLp (1 : MvPolynomial (Fin 99) ℂ)‖
      ≤ hamConst G * ‖pgLp ((MvPolynomial.X (idxD 0 0 1) : MvPolynomial (Fin 99) ℂ) ^ N)‖ := by
  set i : Fin 99 := idxD 0 0 1 with hi
  set P : MvPolynomial (Fin 99) ℂ := (MvPolynomial.X i : MvPolynomial (Fin 99) ℂ) ^ N with hP
  set Φ := coreRepPoly (d := 99) with hΦ
  have hneg : ∀ m : Fin 24, idxA (decodeSpace m) (decodeColor m) ≠ i := by
    intro m h
    exact idxA_ne_idxD (decodeSpace m) (decodeColor m) 0 0 1 h
  have hπ : ∀ m : Fin 24,
      ((piOps Φ m (piOps Φ m (Φ.equiv P)) : PolyCore) : L2d 99)
        = pgLp (P * shiftPoly (idxA (decodeSpace m) (decodeColor m))) := by
    intro m
    rw [piOps_equiv_elem m P, piOps_equiv_elem m (momOp (idxA (decodeSpace m) (decodeColor m)) P),
      CoreRep.coe_equiv, momOp_sq_X_pow_of_ne (hneg m) N]
    rfl
  have hB : ∀ m : Fin 24,
      ((magOps Φ G.f m (magOps Φ G.f m (Φ.equiv P)) : PolyCore) : L2d 99)
        = pgLp (P * (magPoly G.f (decodeSpace m) (decodeColor m)
            * magPoly G.f (decodeSpace m) (decodeColor m))) := by
    intro m
    rw [magOps_equiv_elem G.f m P,
      magOps_equiv_elem G.f m (magPoly G.f (decodeSpace m) (decodeColor m) * P),
      CoreRep.coe_equiv]
    congr 1
    ring
  have hpos : (0 : ℝ) < ‖pgLp (1 : MvPolynomial (Fin 99) ℂ)‖ := norm_pgLp_pos one_ne_zero
  have hπnorm : ∀ m : Fin 24,
      ‖((piOps Φ m (piOps Φ m (Φ.equiv P)) : PolyCore) : L2d 99)‖
          * ‖pgLp (1 : MvPolynomial (Fin 99) ℂ)‖
        = ‖pgLp P‖ * ‖pgLp (shiftPoly (idxA (decodeSpace m) (decodeColor m)))‖ := by
    intro m
    rw [hπ m, hP, norm_pgLp_mul_of_indep i N (pderiv_shiftPoly (hneg m))]
  have hBnorm : ∀ m : Fin 24,
      ‖((magOps Φ G.f m (magOps Φ G.f m (Φ.equiv P)) : PolyCore) : L2d 99)‖
          * ‖pgLp (1 : MvPolynomial (Fin 99) ℂ)‖
        = ‖pgLp P‖ * ‖pgLp (magPoly G.f (decodeSpace m) (decodeColor m)
            * magPoly G.f (decodeSpace m) (decodeColor m))‖ := by
    intro m
    rw [hB m, hP,
      norm_pgLp_mul_of_indep i N (pderiv_magPoly_sq G.f (decodeSpace m) (decodeColor m))]
  set A : L2d 99 :=
    ∑ m : Fin 24, ((piOps Φ m (piOps Φ m (Φ.equiv P)) : PolyCore) : L2d 99) with hA
  set B : L2d 99 :=
    ∑ m : Fin 24, ((magOps Φ G.f m (magOps Φ G.f m (Φ.equiv P)) : PolyCore) : L2d 99) with hB
  set Sπ : ℝ := ∑ m : Fin 24, ‖pgLp (shiftPoly (idxA (decodeSpace m) (decodeColor m)))‖ with hSπ
  set SB : ℝ := ∑ m : Fin 24, ‖pgLp (magPoly G.f (decodeSpace m) (decodeColor m)
    * magPoly G.f (decodeSpace m) (decodeColor m))‖ with hSB
  have hsumπ : ∑ m : Fin 24,
        ‖((piOps Φ m (piOps Φ m (Φ.equiv P)) : PolyCore) : L2d 99)‖
      = ‖pgLp P‖ * Sπ / ‖pgLp (1 : MvPolynomial (Fin 99) ℂ)‖ := by
    have hterm : ∀ m : Fin 24,
        ‖((piOps Φ m (piOps Φ m (Φ.equiv P)) : PolyCore) : L2d 99)‖
        = ‖pgLp P‖ * ‖pgLp (shiftPoly (idxA (decodeSpace m) (decodeColor m)))‖
          / ‖pgLp (1 : MvPolynomial (Fin 99) ℂ)‖ := by
      intro m
      exact (eq_div_iff (ne_of_gt hpos)).2 (hπnorm m)
    rw [Finset.sum_congr rfl fun m _ => hterm m, ← Finset.sum_div, ← Finset.mul_sum, hSπ]
  have hsumB : ∑ m : Fin 24,
        ‖((magOps Φ G.f m (magOps Φ G.f m (Φ.equiv P)) : PolyCore) : L2d 99)‖
      = ‖pgLp P‖ * SB / ‖pgLp (1 : MvPolynomial (Fin 99) ℂ)‖ := by
    have hterm : ∀ m : Fin 24,
        ‖((magOps Φ G.f m (magOps Φ G.f m (Φ.equiv P)) : PolyCore) : L2d 99)‖
        = ‖pgLp P‖ * ‖pgLp (magPoly G.f (decodeSpace m) (decodeColor m)
            * magPoly G.f (decodeSpace m) (decodeColor m))‖
          / ‖pgLp (1 : MvPolynomial (Fin 99) ℂ)‖ := by
      intro m
      exact (eq_div_iff (ne_of_gt hpos)).2 (hBnorm m)
    rw [Finset.sum_congr rfl fun m _ => hterm m, ← Finset.sum_div, ← Finset.mul_sum, hSB]
  have hmono : (‖A‖ + ‖B‖) * ‖pgLp (1 : MvPolynomial (Fin 99) ℂ)‖
      ≤ ((∑ m : Fin 24, ‖((piOps Φ m (piOps Φ m (Φ.equiv P)) : PolyCore) : L2d 99)‖)
          + ∑ m : Fin 24,
              ‖((magOps Φ G.f m (magOps Φ G.f m (Φ.equiv P)) : PolyCore) : L2d 99)‖)
        * ‖pgLp (1 : MvPolynomial (Fin 99) ℂ)‖ := by
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    exact add_le_add (by rw [hA]; exact norm_sum_le _ _) (by rw [hB]; exact norm_sum_le _ _)
  rw [ymHamiltonian, weylOp_apply, ← hA, ← hB, norm_smul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  calc 1 / 2 * ‖A + B‖ * ‖pgLp (1 : MvPolynomial (Fin 99) ℂ)‖
      = (1 / 2) * (‖A + B‖ * ‖pgLp (1 : MvPolynomial (Fin 99) ℂ)‖) := by ring
    _ ≤ (1 / 2) * ((‖A‖ + ‖B‖) * ‖pgLp (1 : MvPolynomial (Fin 99) ℂ)‖) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (norm_add_le A B) (norm_nonneg _)) (by norm_num)
    _ ≤ (1 / 2) * (((∑ m : Fin 24,
            ‖((piOps Φ m (piOps Φ m (Φ.equiv P)) : PolyCore) : L2d 99)‖)
          + ∑ m : Fin 24,
              ‖((magOps Φ G.f m (magOps Φ G.f m (Φ.equiv P)) : PolyCore) : L2d 99)‖)
        * ‖pgLp (1 : MvPolynomial (Fin 99) ℂ)‖) :=
        mul_le_mul_of_nonneg_left hmono (by norm_num)
    _ = (1 / 2) * (‖pgLp P‖ * (Sπ + SB)) := by
        rw [hsumπ, hsumB]
        field_simp
    _ = hamConst G * ‖pgLp P‖ := by
        rw [hamConst, hSπ, hSB]
        ring


/-! ### The `N²/(2N−1)` divergence and the final contradiction -/

/-- `N²/(2N−1) → ∞`, from `N²/(2N−1) ≥ N/2`. -/
theorem tendsto_sq_div_atTop :
    Filter.Tendsto (fun N : ℕ => (N : ℝ) ^ 2 / (2 * (N : ℝ) - 1)) Filter.atTop Filter.atTop := by
  refine Filter.tendsto_atTop_mono' Filter.atTop ?_
    (Filter.Tendsto.atTop_div_const (by norm_num : (0 : ℝ) < 2) tendsto_natCast_atTop_atTop)
  refine Filter.eventually_atTop.2 ⟨1, fun N hN => ?_⟩
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hpos : 0 < 2 * (N : ℝ) - 1 := by linarith
  rw [le_div_iff₀ hpos]
  nlinarith

/-- The moment recurrence at even indices. -/
theorem gaussMoment_two_mul (N : ℕ) (hN : 1 ≤ N) :
    gaussMoment (2 * N) = ((2 * N - 1 : ℕ) : ℝ) * gaussMoment (2 * N - 2) := by
  have h := gaussMoment_succ (2 * N - 1)
  rw [show 2 * N - 1 + 1 = 2 * N from by omega,
    show 2 * N - 1 - 1 = 2 * N - 2 from by omega] at h
  exact h

set_option maxHeartbeats 2500000 in
-- the `N`-indexed norm algebra and the `L²` coercions need a large budget
/-- **`MonomialDomination` is false for every non-abelian `GaugeAlgebra 8`.**  At the jet
direction `i = idxD 0 0 1` the mixed block `v_i ∂_i` grows like `N` on `x_N = X i ^ N`, while the
Hamiltonian — every ingredient of which is independent of `X i` — stays bounded on that family.
Since `‖x_N‖` grows like `√(2N)`, the ratio `‖v_i ∂_i x_N‖ / ‖H x_N‖` is unbounded, so no constant
`C` can dominate it. -/
theorem not_monomialDomination (G : GaugeAlgebra 8) (hG : G.f 0 1 2 = 1) (C : ℝ) :
    ¬ MonomialDomination G 2 C := by
  rintro ⟨hCpos, hC⟩
  have hvindep : MvPolynomial.pderiv (idxD 0 0 1) (ymGaussVec G 2 (idxD 0 0 1)) = 0 :=
    pderiv_idxDOne_ymGaussVec G
  have hvne : ymGaussVec G 2 (idxD 0 0 1) ≠ 0 := ymGaussVec_idxDOne_ne_zero G hG
  have hvpos : 0 < ‖pgLp (ymGaussVec G 2 (idxD 0 0 1))‖ ^ 2 := by
    have h := norm_pgLp_pos hvne
    positivity
  have h1pos : 0 < ‖pgLp (1 : MvPolynomial (Fin 99) ℂ)‖ := norm_pgLp_pos one_ne_zero
  set K : ℝ := hamConst G / ‖pgLp (1 : MvPolynomial (Fin 99) ℂ)‖ with hK
  set M : ℝ := (C * (K + 1)) ^ 2 * ‖pgLp (1 : MvPolynomial (Fin 99) ℂ)‖ ^ 2 with hM
  have hkey : ∀ N : ℕ, 1 ≤ N →
      (N : ℝ) ^ 2 * ‖pgLp (ymGaussVec G 2 (idxD 0 0 1))‖ ^ 2
        ≤ M * (2 * (N : ℝ) - 1) := by
    intro N hN
    set P : MvPolynomial (Fin 99) ℂ :=
      (MvPolynomial.X (idxD 0 0 1) : MvPolynomial (Fin 99) ℂ) ^ N with hP
    have hxnorm : ‖(((coreRepPoly 99).equiv P : PolyCore) : L2d 99)‖ = ‖pgLp P‖ := by
      rw [CoreRep.coe_equiv]
    have hH : ‖ymHamiltonian (coreRepPoly 99) G.f ((coreRepPoly 99).equiv P)‖
        ≤ K * ‖pgLp P‖ := by
      have h := ham_pow G N
      rw [← hP] at h
      rw [hK, div_mul_eq_mul_div, le_div_iff₀ h1pos]
      exact h
    have hdom := hC (idxD 0 0 1) ((coreRepPoly 99).equiv P)
    rw [hxnorm] at hdom
    have hstep1 : ‖((monomialBlock G 2 (idxD 0 0 1)
          ((coreRepPoly 99).equiv P) : PolyCore) : L2d 99)‖ ≤ C * (K + 1) * ‖pgLp P‖ := by
      nlinarith [hdom, hH, norm_nonneg (pgLp P), hCpos]
    have hlow := monoBlock_pow G N
    rw [← hP] at hlow
    have hstep2 : (N : ℝ) * (‖pgLp ((MvPolynomial.X (idxD 0 0 1) : MvPolynomial (Fin 99) ℂ)
          ^ (N - 1))‖ * ‖pgLp (ymGaussVec G 2 (idxD 0 0 1))‖)
        ≤ C * (K + 1) * ‖pgLp P‖ * ‖pgLp (1 : MvPolynomial (Fin 99) ℂ)‖ := by
      rw [← hlow]
      exact mul_le_mul_of_nonneg_right hstep1 (le_of_lt h1pos)
    have hrec : ‖pgLp P‖ ^ 2
        = (2 * (N : ℝ) - 1)
          * ‖pgLp ((MvPolynomial.X (idxD 0 0 1) : MvPolynomial (Fin 99) ℂ) ^ (N - 1))‖ ^ 2 := by
      have hcast : ((2 * N - 1 : ℕ) : ℝ) = 2 * (N : ℝ) - 1 := by
        have h1 : 1 ≤ 2 * N := by omega
        push_cast [Nat.cast_sub h1]
        ring
      rw [hP, norm_pgLp_X_pow_sq, norm_pgLp_X_pow_sq,
        show 2 * (N - 1) = 2 * N - 2 from by omega,
        gaussMoment_two_mul N hN, hcast]
      ring
    have hsq : ((N : ℝ) * (‖pgLp ((MvPolynomial.X (idxD 0 0 1) : MvPolynomial (Fin 99) ℂ)
            ^ (N - 1))‖ * ‖pgLp (ymGaussVec G 2 (idxD 0 0 1))‖)) ^ 2
        ≤ (C * (K + 1) * ‖pgLp (1 : MvPolynomial (Fin 99) ℂ)‖) ^ 2
          * ((2 * (N : ℝ) - 1)
            * ‖pgLp ((MvPolynomial.X (idxD 0 0 1) : MvPolynomial (Fin 99) ℂ) ^ (N - 1))‖ ^ 2) := by
      have h2 : (C * (K + 1) * ‖pgLp P‖ * ‖pgLp (1 : MvPolynomial (Fin 99) ℂ)‖) ^ 2
          = (C * (K + 1) * ‖pgLp (1 : MvPolynomial (Fin 99) ℂ)‖) ^ 2 * ‖pgLp P‖ ^ 2 := by
        ring
      calc ((N : ℝ) * (‖pgLp ((MvPolynomial.X (idxD 0 0 1) : MvPolynomial (Fin 99) ℂ)
              ^ (N - 1))‖ * ‖pgLp (ymGaussVec G 2 (idxD 0 0 1))‖)) ^ 2
          = (N : ℝ) ^ 2 * ‖pgLp ((MvPolynomial.X (idxD 0 0 1) : MvPolynomial (Fin 99) ℂ)
              ^ (N - 1))‖ ^ 2 * ‖pgLp (ymGaussVec G 2 (idxD 0 0 1))‖ ^ 2 := by ring
        _ ≤ (C * (K + 1) * ‖pgLp (1 : MvPolynomial (Fin 99) ℂ)‖) ^ 2 * ‖pgLp P‖ ^ 2 := by
            rw [← h2]
            have h := pow_le_pow_left₀ (by positivity) hstep2 2
            nlinarith [h]
        _ = (C * (K + 1) * ‖pgLp (1 : MvPolynomial (Fin 99) ℂ)‖) ^ 2
            * ((2 * (N : ℝ) - 1)
              * ‖pgLp ((MvPolynomial.X (idxD 0 0 1) : MvPolynomial (Fin 99) ℂ)
                  ^ (N - 1))‖ ^ 2) := by
            rw [hrec]
    have hapos : 0 < ‖pgLp ((MvPolynomial.X (idxD 0 0 1) : MvPolynomial (Fin 99) ℂ)
        ^ (N - 1))‖ ^ 2 := by
      have h := norm_pgLp_pos (pow_ne_zero (N - 1) (MvPolynomial.X_ne_zero (idxD 0 0 1)))
      positivity
    have hmul : (N : ℝ) ^ 2 * ‖pgLp (ymGaussVec G 2 (idxD 0 0 1))‖ ^ 2
          * ‖pgLp ((MvPolynomial.X (idxD 0 0 1) : MvPolynomial (Fin 99) ℂ) ^ (N - 1))‖ ^ 2
        ≤ M * (2 * (N : ℝ) - 1)
          * ‖pgLp ((MvPolynomial.X (idxD 0 0 1) : MvPolynomial (Fin 99) ℂ) ^ (N - 1))‖ ^ 2 := by
      rw [hM]
      nlinarith [hsq]
    exact le_of_mul_le_mul_right hmul hapos
  obtain ⟨N, hgt, hN1⟩ := ((tendsto_sq_div_atTop.eventually
    (Filter.eventually_gt_atTop (M / ‖pgLp (ymGaussVec G 2 (idxD 0 0 1))‖ ^ 2))).and
      (Filter.eventually_ge_atTop 1)).exists
  have h2N : (0 : ℝ) < 2 * (N : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
    linarith
  have hlt : M * (2 * (N : ℝ) - 1)
      < (N : ℝ) ^ 2 * ‖pgLp (ymGaussVec G 2 (idxD 0 0 1))‖ ^ 2 :=
    (div_lt_div_iff₀ hvpos h2N).1 hgt
  have hle := hkey N hN1
  linarith

end

end BookProof.Qym.IdxDBound
