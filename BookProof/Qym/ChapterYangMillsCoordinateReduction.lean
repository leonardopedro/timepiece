import Mathlib
import BookProof.Qym.ChapterYangMillsSingleSlotRow

/-!
# Which of the 99 coordinates reach the gauge-fixed Yang–Mills magnetic field

The field space is `ℝ⁹⁹ = ℝ³ × ℝ²⁴ × ℝ⁷²`: three spatial coordinates `x_i` (indices `< 3`),
the `24 = 3 × 8` gauge-field coordinates `A_{j,a}` (`idxA`), and the `72 = 3 × 3 × 8`
independent derivative coordinates `∂_j A_{k,a}` (`idxD`).  The one-particle Hamiltonian
`H₁ = ½Σπ² + ½ΣB²` of `BookProof.YangMillsHermite` therefore *looks* like an operator on
`L²(ℝ⁹⁹)`, but its energy form

`⟪ψ, H₁ψ⟫ = ½ Σ_m ‖π_mψ‖² + ½ Σ_m ‖B_mψ‖²`

never sees most of those coordinates.  This chapter records exactly which ones:

* **`magLin_eq_half_diff`** — the curl half of each magnetic component only sees the
  *antisymmetric difference* `X(∂_jA_{k,a}) − X(∂_kA_{j,a})`, because the Levi-Civita tensor
  contracts `(j,k)` antisymmetrically;
* **`magPoly_invisible_directions`** — the invisible coordinates as three derivative clauses;
* **`magPoly_eq_magLin_of_column_zero`**, **`magOps_of_column_zero`** — a *vanishing colour
  column* of `fabc` removes the quadratic half of that colour's magnetic field, leaving a pure
  curl, so that component depends on no field coordinate at all;
* **`piOps_comp_magOps_comm_of_column_zero`**, **`piOps_magOps_not_comm_singleStruct`** — the
  resulting factor is a tensor factor in the nine derivative coordinates of that colour, and
  *only* there: it commutes with every momentum and every other magnetic factor, while a
  momentum of the vanishing colour does not commute with another colour's magnetic factor;
* **`affineGraph_magnetic`** — the magnetic components are affine in the `24` visible
  differences, so on the affine graph `b = −c(A)` the whole magnetic square is the zero
  polynomial in the field coordinates, i.e. it vanishes at every `A`;
* **`narrowPoly`**, **`narrowPoly_magPoly_of_column_zero`**, **`narrowPoly_magPoly_of_ne_column`**
  — the narrowing substitution `X_c ↦ t·X_c` on the nine derivative coordinates of a colour
  scales a vanishing colour's magnetic symbol by exactly `t`, leaves every other colour's
  magnetic component and every field-coordinate derivative unchanged, and is therefore the
  symbol half of the narrowing construction §7d needs (the measure half stays open).

## The count: 48 coordinates matter, 51 do not

`magPoly fabc i a = magLin i a + magQuadSum fabc i a` (`magPoly_eq_lin_add_quad`), and the two
halves are supported as follows.

* `magQuadSum` is a polynomial in the `24` field coordinates `A_{j,b}` only:
  `magQuad fabc j k a = Σ_{bc} f_{abc} A_{j,b} A_{k,c}`.
* `magLin i a = Σ_{jk} ε_{ijk} ∂_jA_{k,a}` sees, per colour `a`, only the three antisymmetric
  differences `∂_jA_{k,a} − ∂_kA_{j,a}` (`j < k`) out of the nine derivative coordinates, i.e.
  `3 × 8 = 24` combinations (`magLin_eq_half_diff`).

So `24 + 24 = 48` coordinates reach the magnetic field.  The remaining `51` do not:

* the `3` spatial coordinates `x_i` (`pderiv` vanishes at every index `< 3`);
* the `3 × 8 = 24` diagonal derivative coordinates `∂_jA_{j,a}`;
* the `3 × 8 = 24` symmetric combinations `∂_jA_{k,a} + ∂_kA_{j,a}`, along which the
  directional derivative vanishes (`pderiv (idxD p q b) + pderiv (idxD q p b) = 0`).

`48 + 51 = 99`.  The momentum half is supported on the `24` field coordinates by definition
(`piOps` is `momOp` at `idxA`), so the whole Hamiltonian is a function of those `48`
coordinates.  That is the content of `magPoly_invisible_directions`; nothing here is a
statement about the *spectrum*, only about which coordinates the symbol depends on.

## A vanishing colour column, and what it does *not* give

If `fabc a₀ b c = 0` for all `b, c`, then `magQuad fabc j k a₀ = 0`, so the colour-`a₀`
magnetic component is the pure curl `magLin` (`magPoly_eq_magLin_of_column_zero`) and is
independent of all `24` field coordinates.  Its momentum operators `π_{j,a₀}` likewise act
only on the three coordinates `A_{j,a₀}`.

**Honest boundary.**  This is a *decoupling* statement for one colour, not a vanishing of the
Ritz bottom, and it must not be read as one.  The other `21` magnetic components keep their
quadratic halves `Σ_{bc} f_{abc}A_{j,b}A_{k,c}`: for those colours the abelian squeezed-state
argument of `BookProof.YangMillsAbelianNoGap` does not apply, because its first step — the
potential is a linear function of the derivative coordinates and hence independent of the field
coordinates — fails.  What the vanishing column gives is a *multiplication* factor: the three
curl components of colour `a₀` are a tensor factor in its nine derivative coordinates
(`pderiv_idxD_magPoly_of_ne_column`), they commute with every momentum and every other magnetic
factor (`piOps_comp_magOps_comm_of_column_zero`, `magOps_comp_magOps_comm_of_column_zero`), and
the momenta `π_{j,a₀}` are **not** part of it — they act on the field coordinates `A_{j,a₀}`,
which another colour's quadratic half does see (`piOps_magOps_not_comm_singleStruct`).  So the
factorisation is one-sided: its square is non-negative, hence the bottom of `H₁` is at least the
bottom with that square deleted, but the *equality* of the two bottoms — the reading "the bottom
is the bottom of the remaining colours" — needs an additivity of `ritzInf` over the factor that
is not proved here, and the momenta mean that "the remaining colours" is the same `24` momenta
and `21` magnetic components, not a smaller problem.
`0 < ritzInf (ymHamiltonian (coreRepPoly 99) fabc) (polyGaussCore (d := 99))` for a nonabelian
`fabc` remains the open input of `BookProof.YangMillsFockGapChain`, and a vanishing column
neither proves nor refutes it.

Everything here is `sorry`-free and introduces no axioms.
-/

noncomputable section

namespace BookProof.YangMillsCoordinateReduction

open MvPolynomial
open BookProof.HermiteProductCore BookProof.YangMillsHermite
open BookProof.YangMillsSingleSlotRow BookProof.YangMillsQuartic

/-- `pderiv` of a finite sum, in the form the rewrites below use. -/
theorem pderiv_sum {ι : Type*} (i : Fin 99) (s : Finset ι)
    (f : ι → MvPolynomial (Fin 99) ℂ) :
    pderiv i (∑ x ∈ s, f x) = ∑ x ∈ s, pderiv i (f x) :=
  map_sum (pderiv i) f s

/-! ## 1. The curl only sees the antisymmetric differences -/

/-- **The curl half of a magnetic component is a half-difference.**  The Levi-Civita contraction
is antisymmetric in `(j,k)`, so `Σ_{jk} ε_{ijk} ∂_jA_{k,a} = ½ Σ_{jk} ε_{ijk}
(∂_jA_{k,a} − ∂_kA_{j,a})`: the diagonal coordinates and the symmetric combinations never
occur, and only the `24` antisymmetric differences survive. -/
theorem magLin_eq_half_diff (i : Fin 3) (a : Fin 8) :
    magLin i a = ∑ j : Fin 3, ∑ k : Fin 3, ((levi i j k / 2 : ℝ) : ℂ) •
      (X (idxD j k a) - X (idxD k j a)) := by
  rw [magLin]
  simp only [Fin.sum_univ_three]
  fin_cases i <;> norm_num [levi] <;> module

/-- The diagonal derivative coordinate carries a zero Levi-Civita coefficient. -/
theorem levi_eq_zero_of_snd_thd_eq (i j : Fin 3) : levi i j j = 0 := by
  simp [levi]

/-! ## 2. The invisible directions -/

/-- **The field coordinates are invisible to the quadratic half.** -/
theorem pderiv_magQuadSum_eq_zero (i : Fin 99) (h : ∀ (p : Fin 3) (b : Fin 8), i ≠ idxA p b)
    (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) (j : Fin 3) (a : Fin 8) :
    pderiv i (magQuadSum fabc j a) = 0 := by
  rw [magQuadSum]
  rw [pderiv_sum]
  refine Finset.sum_eq_zero fun p _ => ?_
  rw [pderiv_sum]
  refine Finset.sum_eq_zero fun q _ => ?_
  rw [smul_eq_C_mul, pderiv_C_mul, magQuad]
  rw [pderiv_sum, Finset.mul_sum]
  refine Finset.sum_eq_zero fun b _ => ?_
  rw [pderiv_sum, Finset.mul_sum]
  refine Finset.sum_eq_zero fun c _ => ?_
  rw [smul_eq_C_mul, pderiv_C_mul, pderiv_mul, pderiv_X_of_ne (h p b).symm,
    pderiv_X_of_ne (h q c).symm]
  ring

/-- **Away from the derivative coordinates the curl half is constant.** -/
theorem pderiv_magLin_eq_zero (i : Fin 99)
    (h : ∀ (p q : Fin 3) (a : Fin 8), i ≠ idxD p q a) (j : Fin 3) (a : Fin 8) :
    pderiv i (magLin j a) = 0 := by
  rw [magLin]
  rw [pderiv_sum]
  refine Finset.sum_eq_zero fun p _ => ?_
  rw [pderiv_sum]
  refine Finset.sum_eq_zero fun q _ => ?_
  rw [smul_eq_C_mul, pderiv_C_mul, pderiv_X_of_ne (h p q a).symm, mul_zero]

/-- **The derivative of the curl half in a derivative coordinate, in closed form.**  Only the
coordinate with the same colour contributes, and its coefficient is the Levi-Civita symbol of
the two spatial slots. -/
theorem pderiv_idxD_magLin (j : Fin 3) (a a' : Fin 8) (p q : Fin 3) :
    pderiv (idxD p q a) (magLin j a')
      = if a = a' then C ((levi j p q : ℝ) : ℂ) else 0 := by
  by_cases ha : a = a'
  · subst ha
    rw [if_pos rfl, magLin]
    rw [pderiv_sum]
    rw [Finset.sum_eq_single p]
    · rw [pderiv_sum, Finset.sum_eq_single q]
      · rw [smul_eq_C_mul, pderiv_C_mul, pderiv_X_self, mul_one]
      · intro q' _ hq'
        rw [smul_eq_C_mul, pderiv_C_mul,
          pderiv_X_of_ne (idxD_ne_of_ne (j := p) (k := q) (j' := p) (k' := q') ?_), mul_zero]
        intro h
        exact hq' (congrArg Prod.snd h)
      · intro h
        exact absurd (Finset.mem_univ q) h
    · intro p' _ hp'
      rw [pderiv_sum]
      refine Finset.sum_eq_zero fun q' _ => ?_
      rw [smul_eq_C_mul, pderiv_C_mul,
        pderiv_X_of_ne (idxD_ne_of_ne (j := p) (k := q) (j' := p') (k' := q') ?_), mul_zero]
      intro h
      exact hp' (congrArg Prod.fst h)
    · intro h
      exact absurd (Finset.mem_univ p) h
  · rw [if_neg ha, magLin]
    rw [pderiv_sum]
    refine Finset.sum_eq_zero fun p' _ => ?_
    rw [pderiv_sum]
    refine Finset.sum_eq_zero fun q' _ => ?_
    rw [smul_eq_C_mul, pderiv_C_mul, pderiv_X_of_ne ?_, mul_zero]
    intro he
    exact ha (idxD_inj he).2.2.symm

/-- **The three spatial coordinates are invisible.** -/
theorem pderiv_spatial_magPoly (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) (j : Fin 3) (a : Fin 8)
    (i : Fin 99) (hi : (i : ℕ) < 3) : pderiv i (magPoly fabc j a) = 0 := by
  have hD : ∀ (p q : Fin 3) (b : Fin 8), i ≠ idxD p q b := by
    intro p q b he
    have hv : (i : ℕ) = 27 + 24 * (p : ℕ) + 8 * (q : ℕ) + (b : ℕ) := by
      rw [he]
      simp only [idxD]
    omega
  have hA : ∀ (p : Fin 3) (b : Fin 8), i ≠ idxA p b := by
    intro p b he
    have hv : (i : ℕ) = 3 + 8 * (p : ℕ) + (b : ℕ) := by
      rw [he]
      simp only [idxA]
    omega
  rw [magPoly_eq_lin_add_quad, map_add, pderiv_magLin_eq_zero i hD j a,
    pderiv_magQuadSum_eq_zero (i := i) hA fabc j a, add_zero]

/-- **The diagonal derivative coordinates are invisible.** -/
theorem pderiv_idxD_diag_magPoly (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) (j : Fin 3) (a : Fin 8)
    (p : Fin 3) (b : Fin 8) : pderiv (idxD p p b) (magPoly fabc j a) = 0 := by
  have hA : ∀ (r : Fin 3) (c : Fin 8), idxD p p b ≠ idxA r c := by
    intro r c he
    have h1 : ((idxA r c : Fin 99) : ℕ) < 27 := by
      simp only [idxA]
      omega
    have h2 : 27 ≤ ((idxD p p b : Fin 99) : ℕ) := by
      simp only [idxD]
      omega
    rw [he] at h2
    omega
  rw [magPoly_eq_lin_add_quad, map_add,
    pderiv_magQuadSum_eq_zero (idxD p p b) hA fabc j a,
    pderiv_idxD_magLin j b a p p, add_zero]
  by_cases h : b = a
  · rw [if_pos h, levi_eq_zero_of_snd_thd_eq]
    simp
  · rw [if_neg h]

/-- **The symmetric combination `∂_jA_{k,a} + ∂_kA_{j,a}` is invisible.**  The two spatial slots
enter only through the Levi-Civita symbol, which is antisymmetric, so the sum of the two
directional derivatives vanishes — in the diagonal case `p = q` because `ε_{ipp} = 0`. -/
theorem pderiv_idxD_swap_add_magPoly (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) (j : Fin 3) (a : Fin 8)
    (p q : Fin 3) (b : Fin 8) :
    pderiv (idxD p q b) (magPoly fabc j a) + pderiv (idxD q p b) (magPoly fabc j a) = 0 := by
  have hA : ∀ (r : Fin 3) (c : Fin 8), idxD p q b ≠ idxA r c := by
    intro r c he
    have h1 : ((idxA r c : Fin 99) : ℕ) < 27 := by
      simp only [idxA]
      omega
    have h2 : 27 ≤ ((idxD p q b : Fin 99) : ℕ) := by
      simp only [idxD]
      omega
    rw [he] at h2
    omega
  have hA' : ∀ (r : Fin 3) (c : Fin 8), idxD q p b ≠ idxA r c := by
    intro r c he
    have h1 : ((idxA r c : Fin 99) : ℕ) < 27 := by
      simp only [idxA]
      omega
    have h2 : 27 ≤ ((idxD q p b : Fin 99) : ℕ) := by
      simp only [idxD]
      omega
    rw [he] at h2
    omega
  rw [magPoly_eq_lin_add_quad, map_add, map_add,
    pderiv_magQuadSum_eq_zero (idxD p q b) hA fabc j a,
    pderiv_magQuadSum_eq_zero (idxD q p b) hA' fabc j a,
    pderiv_idxD_magLin j b a p q, pderiv_idxD_magLin j b a q p]
  by_cases h : b = a
  · rw [if_pos h, if_pos h, levi_swap_neg]
    simp
  · rw [if_neg h, if_neg h]
    simp

/-- **Only 48 of the 99 coordinates reach the magnetic field.**  The `3` spatial coordinates and
the `48` non-antisymmetric derivative directions (`3` diagonal and `3` symmetric combinations per
colour) are all invisible: their directional derivatives of every magnetic component vanish, in
the symmetric case as the sum of the two partials.  With the `24` field coordinates, which enter
the quadratic half and the momentum half, that leaves `24 + 24 = 48` visible coordinates. -/
theorem magPoly_invisible_directions (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) (j : Fin 3) (a : Fin 8) :
    (∀ i : Fin 99, (i : ℕ) < 3 → pderiv i (magPoly fabc j a) = 0) ∧
      (∀ (p : Fin 3) (b : Fin 8), pderiv (idxD p p b) (magPoly fabc j a) = 0) ∧
      (∀ (p q : Fin 3) (b : Fin 8),
        pderiv (idxD p q b) (magPoly fabc j a)
          + pderiv (idxD q p b) (magPoly fabc j a) = 0) :=
  ⟨fun i hi => pderiv_spatial_magPoly fabc j a i hi,
    fun p b => pderiv_idxD_diag_magPoly fabc j a p b,
    fun p q b => pderiv_idxD_swap_add_magPoly fabc j a p q b⟩

/-! ## 3. A vanishing colour column leaves a pure curl

If `fabc a₀ b c = 0` for every `b, c`, every term of the quadratic half of the colour-`a₀`
magnetic field vanishes, so that component is the pure curl `magLin`: it depends on no field
coordinate, only on the `9` derivative coordinates of the same colour, through their `3`
antisymmetric differences.

This is a decoupling statement for one colour.  It is **not** `ritzInf = 0`: the other `21`
magnetic components keep their `Σ_{bc} f_{abc}A_{j,b}A_{k,c}` terms, so the abelian
squeezed-state argument — whose first step is that the potential does not depend on the field
coordinates — does not apply to them.  See the module header. -/

/-- **A vanishing column kills the quadratic half of that colour's magnetic field.** -/
theorem magQuad_eq_zero_of_column_zero (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) (a₀ : Fin 8)
    (h : ∀ b c, fabc a₀ b c = 0) (j k : Fin 3) : magQuad fabc j k a₀ = 0 := by
  rw [magQuad]
  refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun c _ => ?_
  rw [h b c, Complex.ofReal_zero, zero_smul]

/-- **A vanishing column leaves the pure curl.** -/
theorem magPoly_eq_magLin_of_column_zero (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) (a₀ : Fin 8)
    (h : ∀ b c, fabc a₀ b c = 0) (j : Fin 3) :
    magPoly fabc j a₀ = magLin j a₀ := by
  rw [magPoly_eq_lin_add_quad]
  have hzero : magQuadSum fabc j a₀ = 0 := by
    rw [magQuadSum]
    refine Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun q _ => ?_
    rw [magQuad_eq_zero_of_column_zero fabc a₀ h p q, smul_zero]
  rw [hzero, add_zero]

/-- **The vanishing colour's magnetic field has no field-coordinate dependence.**  In particular
it is untouched by every `A_{p,b}`, so the momenta `π_{j,a₀}` act on a coordinate that no
magnetic field of that colour sees. -/
theorem pderiv_idxA_magPoly_of_column_zero (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) (a₀ : Fin 8)
    (h : ∀ b c, fabc a₀ b c = 0) (j : Fin 3) (p : Fin 3) (b : Fin 8) :
    pderiv (idxA p b) (magPoly fabc j a₀) = 0 := by
  rw [magPoly_eq_magLin_of_column_zero fabc a₀ h]
  exact pderiv_magLin_eq_zero (idxA p b) (fun r s c he => idxA_ne_idxD p b r s c he) j a₀

/-- **The vanishing colour's magnetic factor is a pure curl at the operator level.** -/
theorem magOps_of_column_zero (Φ : CoreRep 99 (polyGaussCore (d := 99)))
    (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) (m : Fin 24)
    (h : ∀ b c, fabc (decodeColor m) b c = 0) :
    magOps Φ fabc m = Φ.op (mulOp (magLin (decodeSpace m) (decodeColor m))) := by
  rw [magOps, magPoly_eq_magLin_of_column_zero fabc (decodeColor m) h (decodeSpace m)]

/-! ## 3b. The magnetic factor is a tensor factor in its own nine coordinates

`magOps_of_column_zero` says the colour-`a₀` magnetic factor is a *multiplication* by
`magLin · a₀`, a polynomial in the nine derivative coordinates of that colour and in nothing
else.  Two consequences, and one failure of a third, are recorded here.

* `pderiv_idxD_magPoly_of_ne_column` — no *other* colour's magnetic field sees those nine
derivative coordinates, so the factor is decoupled from the rest of the symbol;
* `piOps_comp_magOps_comm_of_column_zero`, `magOps_comp_magOps_comm_of_column_zero` — at the
operator level the factor commutes with every momentum `π_m` and every other `B_m`;
* `piOps_magOps_not_comm_singleStruct` — the momenta `π_{j,a₀}` are **not** part of any such
factor.  They act on the field coordinates `A_{j,a₀}`, which another colour's quadratic half
does see: for `singleStruct` (`f_{1,0,2} = 1`, colour-`0` column zero) the derivative
`∂_{A_{1,0}}B_{0,1}` is the nonzero monomial `A_{2,2}`, and `π_{1,0}` fails to commute with
`B_{0,1}`.  The vanishing column therefore decouples one multiplication factor; it does not
decouple a sector containing the momenta, and it does not split `H₁` into a tensor product.
-/

/-- **No other colour sees the vanishing colour's derivative coordinates.** -/
theorem pderiv_idxD_magPoly_of_ne_column (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ)
    (a a₀ : Fin 8) (h : a ≠ a₀) (i : Fin 3) (p q : Fin 3) :
    pderiv (idxD p q a₀) (magPoly fabc i a) = 0 := by
  have hA : ∀ (r : Fin 3) (c : Fin 8), idxD p q a₀ ≠ idxA r c := by
    intro r c he
    have h1 : ((idxA r c : Fin 99) : ℕ) < 27 := by
      simp only [idxA]
      omega
    have h2 : 27 ≤ ((idxD p q a₀ : Fin 99) : ℕ) := by
      simp only [idxD]
      omega
    rw [he] at h2
    omega
  rw [magPoly_eq_lin_add_quad, map_add,
    pderiv_magQuadSum_eq_zero (idxD p q a₀) hA fabc i a,
    pderiv_idxD_magLin (j := i) (a := a₀) (a' := a) p q, if_neg (Ne.symm h), add_zero]

/-! ### The operator algebra of the factor -/

/-- Multiplication operators compose to multiplication by the product. -/
theorem mulOp_comp (f g : MvPolynomial (Fin 99) ℂ) :
    (mulOp f).comp (mulOp g) = mulOp (f * g) := by
  refine LinearMap.ext fun p => ?_
  simp only [LinearMap.comp_apply, mulOp_apply, mul_assoc]

/-- Two multiplication operators commute. -/
theorem mulOp_comp_comm (f g : MvPolynomial (Fin 99) ℂ) :
    (mulOp f).comp (mulOp g) = (mulOp g).comp (mulOp f) := by
  rw [mulOp_comp, mulOp_comp, mul_comm]

/-- Transport of a composition to the core. -/
theorem CoreRep.op_comp (Φ : CoreRep 99 (polyGaussCore (d := 99)))
    (S T : Module.End ℂ (MvPolynomial (Fin 99) ℂ)) :
    (Φ.op S).comp (Φ.op T) = Φ.op (S.comp T) := by
  refine LinearMap.ext fun x => ?_
  simp only [LinearMap.comp_apply, CoreRep.op_apply, LinearEquiv.symm_apply_apply]

/-- **The canonical commutation relation**: `π_j ∘ (·f) − (·f) ∘ π_j = −i ·(∂_j f)`.  This is
`momOp_mulOp` of the polynomial calculus, transported to the fixed dimension `99`. -/
theorem momOp_comp_mulOp_sub (j : Fin 99) (f : MvPolynomial (Fin 99) ℂ) :
    (momOp j).comp (mulOp f) - (mulOp f).comp (momOp j)
      = (-Complex.I) • mulOp (pderiv j f) := by
  refine LinearMap.ext fun p => ?_
  have hleib : pderiv j (f * p) = f * pderiv j p + pderiv j f * p := by
    rw [Derivation.leibniz]
    simp only [smul_eq_mul]
    ring
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, mulOp_apply, momOp_apply,
    LinearMap.smul_apply, hleib, smul_eq_C_mul]
  ring

/-- A momentum commutes with a multiplication as soon as the multiplier does not depend on that
coordinate. -/
theorem momOp_comp_mulOp_comm_of_pderiv_zero {j : Fin 99} {f : MvPolynomial (Fin 99) ℂ}
    (hf : pderiv j f = 0) :
    (momOp j).comp (mulOp f) = (mulOp f).comp (momOp j) := by
  have hz : mulOp (0 : MvPolynomial (Fin 99) ℂ) = 0 := by
    refine LinearMap.ext fun p => ?_
    simp only [mulOp_apply, LinearMap.zero_apply, zero_mul]
  have h := momOp_comp_mulOp_sub j f
  rw [hf, hz, smul_zero, sub_eq_zero] at h
  exact h

/-- **The vanishing colour's magnetic factor commutes with every momentum.**  Its multiplier is
a polynomial in derivative coordinates only, so it is untouched by all `24` momenta. -/
theorem piOps_comp_magOps_comm_of_column_zero (Φ : CoreRep 99 (polyGaussCore (d := 99)))
    (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) (a₀ : Fin 8) (m m₀ : Fin 24)
    (hm : decodeColor m₀ = a₀) (h : ∀ b c, fabc a₀ b c = 0) :
    (piOps Φ m).comp (magOps Φ fabc m₀) = (magOps Φ fabc m₀).comp (piOps Φ m) := by
  have hp : pderiv (idxA (decodeSpace m) (decodeColor m))
      (magPoly fabc (decodeSpace m₀) (decodeColor m₀)) = 0 := by
    rw [hm]
    exact pderiv_idxA_magPoly_of_column_zero fabc a₀ h (decodeSpace m₀) (decodeSpace m)
      (decodeColor m)
  unfold piOps magOps
  rw [CoreRep.op_comp, CoreRep.op_comp]
  exact congrArg (fun S => Φ.op S) (momOp_comp_mulOp_comm_of_pderiv_zero hp)

/-- **A momentum commutes with a magnetic factor exactly when the factor does not see that field
coordinate.** -/
theorem piOps_comp_magOps_comm_iff (Φ : CoreRep 99 (polyGaussCore (d := 99)))
    (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) (m m₀ : Fin 24) :
    (piOps Φ m).comp (magOps Φ fabc m₀) = (magOps Φ fabc m₀).comp (piOps Φ m)
      ↔ pderiv (idxA (decodeSpace m) (decodeColor m))
          (magPoly fabc (decodeSpace m₀) (decodeColor m₀)) = 0 := by
  constructor
  · intro h
    have hval := LinearMap.congr_fun h (Φ.equiv 1)
    have hpoly : ((momOp (idxA (decodeSpace m) (decodeColor m))).comp
          (mulOp (magPoly fabc (decodeSpace m₀) (decodeColor m₀)))) 1
        = ((mulOp (magPoly fabc (decodeSpace m₀) (decodeColor m₀))).comp
          (momOp (idxA (decodeSpace m) (decodeColor m)))) 1 := by
      have hval' : Φ.equiv (((momOp (idxA (decodeSpace m) (decodeColor m))).comp
            (mulOp (magPoly fabc (decodeSpace m₀) (decodeColor m₀)))) 1)
          = Φ.equiv (((mulOp (magPoly fabc (decodeSpace m₀) (decodeColor m₀))).comp
            (momOp (idxA (decodeSpace m) (decodeColor m)))) 1) := by
        simpa [piOps, magOps, CoreRep.op_comp, CoreRep.op_apply] using hval
      exact Φ.equiv.injective hval'
    have hz : ((momOp (idxA (decodeSpace m) (decodeColor m))).comp
          (mulOp (magPoly fabc (decodeSpace m₀) (decodeColor m₀)))
        - (mulOp (magPoly fabc (decodeSpace m₀) (decodeColor m₀))).comp
          (momOp (idxA (decodeSpace m) (decodeColor m)))) 1 = 0 := by
      rw [LinearMap.sub_apply, hpoly, sub_self]
    rw [momOp_comp_mulOp_sub, LinearMap.smul_apply, mulOp_apply, mul_one] at hz
    rcases (smul_eq_zero.1 hz) with hI | hq
    · exact absurd hI (by simp)
    · exact hq
  · intro hp
    unfold piOps magOps
    rw [CoreRep.op_comp, CoreRep.op_comp]
    exact congrArg (fun S => Φ.op S) (momOp_comp_mulOp_comm_of_pderiv_zero hp)

/-- **The vanishing colour's magnetic factor commutes with every other magnetic factor.** -/
theorem magOps_comp_magOps_comm_of_column_zero (Φ : CoreRep 99 (polyGaussCore (d := 99)))
    (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) (m m₀ : Fin 24) :
    (magOps Φ fabc m).comp (magOps Φ fabc m₀)
      = (magOps Φ fabc m₀).comp (magOps Φ fabc m) := by
  unfold magOps
  rw [CoreRep.op_comp, CoreRep.op_comp, mulOp_comp, mulOp_comp, mul_comm]

/-! ### What the factor does not cover: the momenta of the vanishing colour -/

/-- The structure constants with a single non-zero entry, `f_{1,0,2} = 1`.  The column of
colour `0` vanishes, yet colour `1` sees the field coordinate `A_{·,0}`. -/
def singleStruct (a b c : Fin 8) : ℝ :=
  if a = 1 then (if b = 0 then (if c = 2 then 1 else 0) else 0) else 0

/-- The colour-`0` column of `singleStruct` vanishes. -/
theorem singleStruct_column_zero (b c : Fin 8) : singleStruct 0 b c = 0 := by
  simp [singleStruct, show (0 : Fin 8) ≠ 1 from by decide]

/-- The nonzero entry of `singleStruct` at colour `1`. -/
theorem singleStruct_one (b c : Fin 8) :
    singleStruct 1 b c = if b = 0 then (if c = 2 then 1 else 0) else 0 := by
  simp [singleStruct]

/-- **The quadratic half of `singleStruct` at colour `1` is a single monomial.** -/
theorem magQuad_singleStruct_one (j k : Fin 3) :
    magQuad singleStruct j k 1 = X (idxA j 0) * X (idxA k 2) := by
  rw [magQuad]
  rw [Finset.sum_eq_single (0 : Fin 8)]
  · rw [Finset.sum_eq_single (2 : Fin 8)]
    · simp [singleStruct_one]
    · intro c _ hc
      rw [singleStruct_one]
      simp [show ¬((c : Fin 8) = 2) from hc]
    · intro h
      exact absurd (Finset.mem_univ (2 : Fin 8)) h
  · intro b _ hb
    refine Finset.sum_eq_zero fun c _ => ?_
    rw [singleStruct_one]
    simp [show ¬((b : Fin 8) = 0) from hb]
  · intro h
    exact absurd (Finset.mem_univ (0 : Fin 8)) h

/-- **The derivative of the surviving monomial in the colour-`0` field coordinate.** -/
theorem pderiv_idxA_magQuad_singleStruct (j k p : Fin 3) :
    pderiv (idxA p 0) (magQuad singleStruct j k 1) = if j = p then X (idxA k 2) else 0 := by
  rw [magQuad_singleStruct_one, pderiv_mul]
  have hX : pderiv (idxA p 0) ((X (idxA k 2) : MvPolynomial (Fin 99) ℂ)) = 0 := by
    refine pderiv_X_of_ne ?_
    intro he
    exact absurd (idxA_eq_iff.1 he).2 (by decide)
  rw [hX, mul_zero, add_zero]
  by_cases h : p = j
  · subst h
    rw [if_pos rfl, pderiv_X_self, one_mul]
  · rw [if_neg (fun hj => h hj.symm), pderiv_X_of_ne]
    · simp
    · intro he
      exact h (idxA_eq_iff.1 he).1.symm

/-- **The derivative of the quadratic half of `singleStruct` at colour `1`.**  Only the spatial
row `j = p` survives, and with it the coefficient `ε_{ipk}`. -/
theorem pderiv_idxA_magQuadSum_singleStruct (i p : Fin 3) :
    pderiv (idxA p 0) (magQuadSum singleStruct i 1)
      = ∑ k : Fin 3, ((levi i p k : ℝ) : ℂ) • X (idxA k 2) := by
  rw [magQuadSum, pderiv_sum]
  have hstep : ∀ j : Fin 3, pderiv (idxA p 0)
      (∑ k : Fin 3, ((levi i j k : ℝ) : ℂ) • magQuad singleStruct j k 1)
      = ∑ k : Fin 3, ((levi i j k : ℝ) : ℂ) • (if j = p then X (idxA k 2) else 0) := by
    intro j
    rw [pderiv_sum]
    exact Finset.sum_congr rfl fun k _ => by
      rw [smul_eq_C_mul, pderiv_C_mul, pderiv_idxA_magQuad_singleStruct, smul_eq_C_mul]
  trans ∑ j : Fin 3, ∑ k : Fin 3, ((levi i j k : ℝ) : ℂ) • (if j = p then X (idxA k 2) else 0)
  · exact Finset.sum_congr rfl fun j _ => hstep j
  · rw [Finset.sum_eq_single p]
    · simp
    · intro j _ hj
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [if_neg hj, smul_zero]
    · intro h
      exact absurd (Finset.mem_univ p) h

/-- **The colour-`1` magnetic field of `singleStruct` really sees the colour-`0` field
coordinate `A_{1,0}`**: its derivative there is the nonzero monomial `A_{2,2}`. -/
theorem pderiv_idxA_magPoly_singleStruct :
    pderiv (idxA 1 0) (magPoly singleStruct 0 1) = X (idxA 2 2) := by
  rw [magPoly_eq_lin_add_quad, map_add,
    pderiv_magLin_eq_zero (idxA 1 0) (fun p q a he => idxA_ne_idxD 1 0 p q a he) 0 1, zero_add,
    pderiv_idxA_magQuadSum_singleStruct (i := 0) (p := 1), Fin.sum_univ_three]
  norm_num [levi]

/-- The derivative above is not the zero polynomial. -/
theorem pderiv_idxA_magPoly_singleStruct_ne :
    pderiv (idxA 1 0) (magPoly singleStruct 0 1) ≠ 0 := by
  rw [pderiv_idxA_magPoly_singleStruct]
  intro h
  have hev := congrArg
    (MvPolynomial.eval (fun j : Fin 99 => if j = idxA 2 2 then (1 : ℂ) else 0)) h
  simp at hev

/-- The `8`-th field/colour pair is `(space 1, colour 0)`. -/
theorem decodeSpace_eight : decodeSpace (8 : Fin 24) = 1 := by decide

theorem decodeColor_eight : decodeColor (8 : Fin 24) = 0 := by decide

/-- The `1`-st field/colour pair is `(space 0, colour 1)`. -/
theorem decodeSpace_one : decodeSpace (1 : Fin 24) = 0 := by decide

theorem decodeColor_one : decodeColor (1 : Fin 24) = 1 := by decide

/-- **The momenta of the vanishing colour are not part of the factor.**  For `singleStruct` the
momentum `π_{1,0}` — the `A_{1,0}` momentum of the vanishing colour `0` — fails to commute with
the colour-`1` magnetic factor `B_{0,1}`: the vanishing column decouples no sector that contains
the momenta. -/
theorem piOps_magOps_not_comm_singleStruct (Φ : CoreRep 99 (polyGaussCore (d := 99))) :
    (piOps Φ (8 : Fin 24)).comp (magOps Φ singleStruct (1 : Fin 24))
      ≠ (magOps Φ singleStruct (1 : Fin 24)).comp (piOps Φ (8 : Fin 24)) := by
  intro h
  have hp := (piOps_comp_magOps_comm_iff Φ singleStruct (8 : Fin 24) (1 : Fin 24)).1 h
  have hp' : pderiv (idxA 1 0) (magPoly singleStruct 0 1) = 0 := by
    simpa [decodeSpace_eight, decodeColor_eight, decodeSpace_one, decodeColor_one] using hp
  exact pderiv_idxA_magPoly_singleStruct_ne hp'

/-! ## 4. The affine graph: the potential vanishes on `b = −c(A)`

Write `D_{ia} := magLin i a` for the three visible differences of colour `a` (the first three
lemmas below pin them down to the coordinate pairs `(1,2)`, `(2,0)`, `(0,1)`).  The magnetic
component is `magPoly fabc i a = D_{ia} + c_{ia}(A)`, where `c_{ia} := magQuadSum fabc i a` is a
polynomial in the `24` field coordinates alone.  So the component is *affine* in `D`: fixing `A`
and setting `D_{ia} = −c_{ia}(A)` kills all three components of colour `a` at once.

`graphVarAll` is a lift of that graph to the `72` derivative coordinates — it sends
`X (idxD (i+1) (i+2) a)` to `−c_{ia}` and the reversed coordinate `X (idxD (i+2) (i+1) a)` to
`0`, leaving the diagonal coordinates and every field coordinate alone — and
`aeval_graphVarAll_magPoly` says that after this substitution every magnetic component is the
zero polynomial in the field coordinates, i.e. it vanishes at every `A`.  The lift is a choice:
only the *difference* is pinned down, which is why the graph is stated on `D`, not on the
individual derivative coordinates.

Nothing here is a statement about the spectrum; the affine graph is the geometric reason a state
can be placed where the potential vanishes, which is one half of the hand-worked picture in §7c
of `BookProof.YangMillsFockGapChain`. -/

/-- **The `0`-th visible difference.**  The curl half of component `0` is the difference of the
pair `(1,2)`. -/
theorem magLin_zero (a : Fin 8) : magLin 0 a = X (idxD 1 2 a) - X (idxD 2 1 a) := by
  rw [magLin]
  simp only [Fin.sum_univ_three]
  norm_num [levi]
  module

/-- **The `1`-st visible difference.**  The curl half of component `1` is the difference of the
pair `(2,0)`. -/
theorem magLin_one (a : Fin 8) : magLin 1 a = X (idxD 2 0 a) - X (idxD 0 2 a) := by
  rw [magLin]
  simp only [Fin.sum_univ_three]
  norm_num [levi]
  module

/-- **The `2`-nd visible difference.**  The curl half of component `2` is the difference of the
pair `(0,1)`. -/
theorem magLin_two (a : Fin 8) : magLin 2 a = X (idxD 0 1 a) - X (idxD 1 0 a) := by
  rw [magLin]
  simp only [Fin.sum_univ_three]
  norm_num [levi]
  module

noncomputable def decodeD (i : Fin 99) : Fin 3 × Fin 3 × Fin 8 :=
  if h : ∃ t : Fin 3 × (Fin 3 × Fin 8), idxD t.1 t.2.1 t.2.2 = i then h.choose else (0, (0, 0))

theorem decodeD_idxD (p q : Fin 3) (a : Fin 8) : decodeD (idxD p q a) = (p, (q, a)) := by
  have hex : ∃ t : Fin 3 × (Fin 3 × Fin 8), idxD t.1 t.2.1 t.2.2 = idxD p q a := ⟨(p, (q, a)), rfl⟩
  rw [decodeD, dif_pos hex]
  obtain ⟨hp, hq, ha⟩ := idxD_inj (Exists.choose_spec hex)
  exact Prod.ext hp (Prod.ext hq ha)

theorem decodeD_idxA (p : Fin 3) (b : Fin 8) : decodeD (idxA p b) = (0, (0, 0)) := by
  have h : ¬ ∃ t : Fin 3 × (Fin 3 × Fin 8), idxD t.1 t.2.1 t.2.2 = idxA p b := by
    intro hx
    obtain ⟨t, ht⟩ := hx
    obtain ⟨j, k, c⟩ := t
    exact idxA_ne_idxD p b j k c ht.symm
  rw [decodeD, dif_neg h]

noncomputable def graphVarAll (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) (i : Fin 99) :
    MvPolynomial (Fin 99) ℂ :=
  let t := decodeD i
  if t.1 = (1 : Fin 3) ∧ t.2.1 = (2 : Fin 3) then -magQuadSum fabc 0 t.2.2
  else if t.1 = (2 : Fin 3) ∧ t.2.1 = (1 : Fin 3) then 0
  else if t.1 = (2 : Fin 3) ∧ t.2.1 = (0 : Fin 3) then -magQuadSum fabc 1 t.2.2
  else if t.1 = (0 : Fin 3) ∧ t.2.1 = (2 : Fin 3) then 0
  else if t.1 = (0 : Fin 3) ∧ t.2.1 = (1 : Fin 3) then -magQuadSum fabc 2 t.2.2
  else if t.1 = (1 : Fin 3) ∧ t.2.1 = (0 : Fin 3) then 0
  else X i

theorem graphVarAll_idxD_12 (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) (a : Fin 8) :
    graphVarAll fabc (idxD 1 2 a) = -magQuadSum fabc 0 a := by
  simp only [graphVarAll, decodeD_idxD]
  rw [if_pos (by decide)]

theorem graphVarAll_idxD_21 (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) (a : Fin 8) :
    graphVarAll fabc (idxD 2 1 a) = 0 := by
  simp only [graphVarAll, decodeD_idxD]
  rw [if_neg (by decide), if_pos (by decide)]

theorem graphVarAll_idxD_20 (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) (a : Fin 8) :
    graphVarAll fabc (idxD 2 0 a) = -magQuadSum fabc 1 a := by
  simp only [graphVarAll, decodeD_idxD]
  rw [if_neg (by decide), if_neg (by decide), if_pos (by decide)]

theorem graphVarAll_idxD_02 (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) (a : Fin 8) :
    graphVarAll fabc (idxD 0 2 a) = 0 := by
  simp only [graphVarAll, decodeD_idxD]
  rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos (by decide)]

theorem graphVarAll_idxD_01 (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) (a : Fin 8) :
    graphVarAll fabc (idxD 0 1 a) = -magQuadSum fabc 2 a := by
  simp only [graphVarAll, decodeD_idxD]
  rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide),
    if_pos (by decide)]

theorem graphVarAll_idxD_10 (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) (a : Fin 8) :
    graphVarAll fabc (idxD 1 0 a) = 0 := by
  simp only [graphVarAll, decodeD_idxD]
  rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide),
    if_neg (by decide), if_pos (by decide)]

theorem graphVarAll_idxA (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) (p : Fin 3) (b : Fin 8) :
    graphVarAll fabc (idxA p b) = X (idxA p b) := by
  simp only [graphVarAll, decodeD_idxA]
  rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide),
    if_neg (by decide), if_neg (by decide)]

theorem graphVarAll_idxD_diag (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) (p : Fin 3) (b : Fin 8) :
    graphVarAll fabc (idxD p p b) = X (idxD p p b) := by
  simp only [graphVarAll, decodeD_idxD]
  fin_cases p <;> simp

theorem aeval_graphVarAll_magQuad (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) (a : Fin 8)
    (j k : Fin 3) : aeval (graphVarAll fabc) (magQuad fabc j k a) = magQuad fabc j k a := by
  rw [magQuad]
  simp only [map_sum, map_smul, map_mul, aeval_X, graphVarAll_idxA]

theorem aeval_graphVarAll_magQuadSum (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) (i : Fin 3)
    (a : Fin 8) :
    aeval (graphVarAll fabc) (magQuadSum fabc i a) = magQuadSum fabc i a := by
  rw [magQuadSum]
  simp only [map_sum, map_smul, aeval_graphVarAll_magQuad]

theorem aeval_graphVarAll_magLin_zero (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) (a : Fin 8) :
    aeval (graphVarAll fabc) (magLin 0 a) = -magQuadSum fabc 0 a := by
  simp only [magLin_zero, map_sub, aeval_X, graphVarAll_idxD_12, graphVarAll_idxD_21,
    sub_zero]

theorem aeval_graphVarAll_magLin_one (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) (a : Fin 8) :
    aeval (graphVarAll fabc) (magLin 1 a) = -magQuadSum fabc 1 a := by
  simp only [magLin_one, map_sub, aeval_X, graphVarAll_idxD_20, graphVarAll_idxD_02,
    sub_zero]

theorem aeval_graphVarAll_magLin_two (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) (a : Fin 8) :
    aeval (graphVarAll fabc) (magLin 2 a) = -magQuadSum fabc 2 a := by
  simp only [magLin_two, map_sub, aeval_X, graphVarAll_idxD_01, graphVarAll_idxD_10,
    sub_zero]

theorem aeval_graphVarAll_magPoly_zero (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) (a : Fin 8) :
    aeval (graphVarAll fabc) (magPoly fabc 0 a) = 0 := by
  rw [magPoly_eq_lin_add_quad, map_add, aeval_graphVarAll_magLin_zero,
    aeval_graphVarAll_magQuadSum]
  exact neg_add_cancel _

theorem aeval_graphVarAll_magPoly_one (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) (a : Fin 8) :
    aeval (graphVarAll fabc) (magPoly fabc 1 a) = 0 := by
  rw [magPoly_eq_lin_add_quad, map_add, aeval_graphVarAll_magLin_one,
    aeval_graphVarAll_magQuadSum]
  exact neg_add_cancel _

theorem aeval_graphVarAll_magPoly_two (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) (a : Fin 8) :
    aeval (graphVarAll fabc) (magPoly fabc 2 a) = 0 := by
  rw [magPoly_eq_lin_add_quad, map_add, aeval_graphVarAll_magLin_two,
    aeval_graphVarAll_magQuadSum]
  exact neg_add_cancel _

/-- **The magnetic square vanishes on the affine graph `b = −c(A)`.**  One substitution of the
`99` coordinates fixes the `24` field coordinates and the `24` diagonal derivative coordinates,
sends each visible difference `D_{ia}` to `−c_{ia}(A)`, and makes every one of the `24` magnetic
components the zero polynomial in `A` — so it vanishes at every `A`.  Only the differences are
pinned down; the lift over the two coordinates of each pair is this choice. -/
theorem affineGraph_magnetic (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) :
    ∃ σ : MvPolynomial (Fin 99) ℂ →ₐ[ℂ] MvPolynomial (Fin 99) ℂ,
      (∀ (p : Fin 3) (b : Fin 8), σ (X (idxA p b)) = X (idxA p b)) ∧
        (∀ (p : Fin 3) (b : Fin 8), σ (X (idxD p p b)) = X (idxD p p b)) ∧
        (∀ (i : Fin 3) (a : Fin 8), σ (magLin i a) = -magQuadSum fabc i a) ∧
        (∀ (i : Fin 3) (a : Fin 8), σ (magPoly fabc i a) = 0) := by
  refine ⟨MvPolynomial.aeval (graphVarAll fabc), ?_, ?_, ?_, ?_⟩
  · intro p b
    simpa using graphVarAll_idxA fabc p b
  · intro p b
    simpa using graphVarAll_idxD_diag fabc p b
  · intro i a
    fin_cases i
    · exact aeval_graphVarAll_magLin_zero fabc a
    · exact aeval_graphVarAll_magLin_one fabc a
    · exact aeval_graphVarAll_magLin_two fabc a
  · intro i a
    fin_cases i
    · exact aeval_graphVarAll_magPoly_zero fabc a
    · exact aeval_graphVarAll_magPoly_one fabc a
    · exact aeval_graphVarAll_magPoly_two fabc a

/-! ## 4b. The narrowing substitution

§7d of `ChapterYangMillsFockGapChain` names the narrowing construction as the input the equality
`ritzInf = sInf restForm` is missing: every core state should be approachable by a product whose
colour-`a₀` magnetic energy is arbitrarily small.  This section supplies the symbol level of that
construction — the substitution `X_c ↦ t·X_c` on the nine derivative coordinates of colour `a₀`
(`narrowPoly`) — and records exactly what it does and does not give.

* `narrowPoly_magPoly_of_ne_column` — every *other* colour's magnetic component is built from
  coordinates outside those nine, so narrowing leaves it unchanged, term by term;
* `narrowPoly_magPoly_of_column_zero` — for a vanishing colour column the narrowed component is
  exactly `C t · B_{i a₀}`: the magnetic symbol of that colour scales by `t`, so its square scales
  by `t²`, the factor the energy would need;
* `narrowPoly_idxA`, `pderiv_idxA_narrowPoly` — the `24` field coordinates and every derivative in
  them are untouched, so all `24` momenta see the narrowed symbol exactly as they see the
  original;
* `narrowPoly_mul_magLin_of_column_zero` — multiplication by the scaled component carries the
  same factor, which is the shape the magnetic energy is written in.

**What this does not give.**  `pgLp` is a Gaussian-weighted embedding and `narrowPoly` changes no
measure, so nothing here relates `‖pgLp (narrowPoly a₀ t p)‖` to `‖pgLp p‖` — the same obstruction
that keeps the graded dilation off `L²` (`dilOp_no_bounded_extension` in
`ChapterYangMillsAbelianNoGap`).  The additivity of the two bottoms over the tensor factor
therefore stays open, but what is now exact is that the missing ingredient is the measure, not any
algebraic property of the magnetic form.

The measure half is now quantitative rather than a remark:

* `norm_pgLp_narrowPoly_X` — on a narrowed coordinate the substitution scales the Gaussian norm
  *exactly* by `‖t‖`: `‖pgLp (narrowPoly a t (X c))‖ = ‖t‖·‖pgLp (X c)‖` for `c ∈ narrowCoords a`;
* `not_uniform_norm_narrowPoly` — hence no constant compares the two norms uniformly in `t`, in
  either direction.  A proof of `NarrowingInterface` cannot come from `narrowPoly` at a fixed
  scale: the interface fixes the replacement state's norm at `1`, and the substitution moves that
  norm by `‖t‖`, so whatever smallness is bought on the colour-`a₀` component is bought in the
  normalisation as well.  The state, not the symbol, is where the interface has to be met.
-/

section Narrowing

/-- The nine derivative coordinates carrying the magnetic field of colour `a`. -/
def narrowCoords (a : Fin 8) : Finset (Fin 99) :=
  (Finset.univ : Finset (Fin 3 × Fin 3)).image fun p => idxD p.1 p.2 a

theorem mem_narrowCoords (a : Fin 8) (j k : Fin 3) : idxD j k a ∈ narrowCoords a :=
  Finset.mem_image.mpr ⟨(j, k), Finset.mem_univ _, rfl⟩

/-- Only the derivative coordinates of colour `a` lie in `narrowCoords a`. -/
theorem eq_of_mem_narrowCoords {a b : Fin 8} {p q : Fin 3}
    (h : idxD p q b ∈ narrowCoords a) : b = a := by
  obtain ⟨⟨j, k⟩, -, he⟩ := Finset.mem_image.1 h
  exact (idxD_inj he).2.2.symm

/-- **The narrowing substitution**: `X_c ↦ t·X_c` on the nine derivative coordinates of colour
`a`, the identity on every other coordinate. -/
noncomputable def narrowPoly (a : Fin 8) (t : ℂ) :
    MvPolynomial (Fin 99) ℂ →ₐ[ℂ] MvPolynomial (Fin 99) ℂ :=
  MvPolynomial.aeval fun c =>
    MvPolynomial.C (if c ∈ narrowCoords a then t else 1) * MvPolynomial.X c

theorem narrowPoly_X (a : Fin 8) (t : ℂ) (c : Fin 99) :
    narrowPoly a t (X c) = MvPolynomial.C (if c ∈ narrowCoords a then t else 1) * X c := by
  simp [narrowPoly]

theorem narrowPoly_C (a : Fin 8) (t c : ℂ) : narrowPoly a t (C c) = C c := by
  rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, MvPolynomial.algebraMap_eq]

/-- The narrowing at `1` is the identity of the symbol algebra. -/
theorem narrowPoly_one (a : Fin 8) (p : MvPolynomial (Fin 99) ℂ) : narrowPoly a 1 p = p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp => rw [map_mul, hp, narrowPoly_X]; simp

/-- The field coordinates are untouched by narrowing. -/
theorem narrowPoly_idxA (a : Fin 8) (t : ℂ) (j : Fin 3) (b : Fin 8) :
    narrowPoly a t (X (idxA j b)) = X (idxA j b) := by
  rw [narrowPoly_X]
  have h : idxA j b ∉ narrowCoords a := by
    intro hm
    obtain ⟨⟨r, s⟩, -, he⟩ := Finset.mem_image.1 hm
    exact idxA_ne_idxD j b r s a he.symm
  rw [if_neg h]
  simp

/-- A derivative coordinate of another colour is untouched by narrowing. -/
theorem narrowPoly_idxD_of_ne {a b : Fin 8} (h : b ≠ a) (t : ℂ) (j k : Fin 3) :
    narrowPoly a t (X (idxD j k b)) = X (idxD j k b) := by
  rw [narrowPoly_X]
  have hmem : idxD j k b ∉ narrowCoords a := fun hm => h (eq_of_mem_narrowCoords hm)
  rw [if_neg hmem]
  simp

/-- **No other colour's magnetic component is touched by narrowing.** -/
theorem narrowPoly_magPoly_of_ne_column (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) {a a₀ : Fin 8}
    (h : a ≠ a₀) (i : Fin 3) (t : ℂ) :
    narrowPoly a₀ t (magPoly fabc i a) = magPoly fabc i a := by
  have hterm : ∀ j k : Fin 3,
      narrowPoly a₀ t (((levi i j k : ℝ) : ℂ) •
          (X (idxD j k a) + ∑ b : Fin 8, ∑ c : Fin 8,
            ((fabc a b c : ℝ) : ℂ) • (X (idxA j b) * X (idxA k c))))
        = ((levi i j k : ℝ) : ℂ) •
          (X (idxD j k a) + ∑ b : Fin 8, ∑ c : Fin 8,
            ((fabc a b c : ℝ) : ℂ) • (X (idxA j b) * X (idxA k c))) := by
    intro j k
    have hS : narrowPoly a₀ t (∑ b : Fin 8, ∑ c : Fin 8,
        ((fabc a b c : ℝ) : ℂ) • (X (idxA j b) * X (idxA k c)))
        = ∑ b : Fin 8, ∑ c : Fin 8,
          ((fabc a b c : ℝ) : ℂ) • (X (idxA j b) * X (idxA k c)) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [map_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [smul_eq_C_mul, map_mul, narrowPoly_C, map_mul, narrowPoly_idxA, narrowPoly_idxA]
    rw [smul_eq_C_mul, map_mul, narrowPoly_C, map_add,
      narrowPoly_idxD_of_ne (a := a₀) (b := a) h t j k, hS]
  rw [magPoly]
  simp only [map_sum]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => hterm j k

/-- **The vanishing colour's magnetic symbol scales by `t`.** -/
theorem narrowPoly_magPoly_of_column_zero (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) (a₀ : Fin 8)
    (h : ∀ b c, fabc a₀ b c = 0) (i : Fin 3) (t : ℂ) :
    narrowPoly a₀ t (magPoly fabc i a₀) = MvPolynomial.C t * magPoly fabc i a₀ := by
  rw [magPoly_eq_magLin_of_column_zero fabc a₀ h i, magLin]
  have hterm : ∀ j k : Fin 3,
      narrowPoly a₀ t (((levi i j k : ℝ) : ℂ) • X (idxD j k a₀))
        = MvPolynomial.C t * (((levi i j k : ℝ) : ℂ) • X (idxD j k a₀)) := by
    intro j k
    rw [smul_eq_C_mul, map_mul, narrowPoly_C, narrowPoly_X, if_pos (mem_narrowCoords a₀ j k)]
    ring
  simp only [map_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => hterm j k

/-- **The magnetic multiplier of the vanishing colour scales with the state.** -/
theorem narrowPoly_mul_magLin_of_column_zero (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) (a₀ : Fin 8)
    (h : ∀ b c, fabc a₀ b c = 0) (i : Fin 3) (t : ℂ) (p : MvPolynomial (Fin 99) ℂ) :
    narrowPoly a₀ t (magPoly fabc i a₀ * p)
      = MvPolynomial.C t * (magPoly fabc i a₀ * narrowPoly a₀ t p) := by
  rw [map_mul, narrowPoly_magPoly_of_column_zero fabc a₀ h i t]
  ring

/-- **The chain rule for narrowing**, one factor `t` on each narrowed coordinate. -/
theorem pderiv_narrowPoly (a : Fin 8) (t : ℂ) (c : Fin 99) (p : MvPolynomial (Fin 99) ℂ) :
    pderiv c (narrowPoly a t p)
      = MvPolynomial.C (if c ∈ narrowCoords a then t else 1) * narrowPoly a t (pderiv c p) := by
  induction p using MvPolynomial.induction_on with
  | C x => simp
  | add p q hp hq => simp [map_add, hp, hq, mul_add]
  | mul_X p i hp =>
      have key : MvPolynomial.C (if i ∈ narrowCoords a then t else 1) * pderiv c (X i)
          = MvPolynomial.C (if c ∈ narrowCoords a then t else 1) *
              narrowPoly a t (pderiv c (X i)) := by
        by_cases hci : c = i
        · subst hci
          simp
        · rw [pderiv_X_of_ne (Ne.symm hci)]
          simp
      rw [map_mul, narrowPoly_X, pderiv_mul, hp, pderiv_C_mul]
      conv_rhs => rw [pderiv_mul, map_add, map_mul, map_mul, narrowPoly_X, mul_add]
      rw [key]
      ring

/-- **Every derivative in a field coordinate commutes with narrowing**: the momentum symbols are
untouched. -/
theorem pderiv_idxA_narrowPoly (a : Fin 8) (t : ℂ) (j : Fin 3) (b : Fin 8)
    (p : MvPolynomial (Fin 99) ℂ) :
    pderiv (idxA j b) (narrowPoly a t p) = narrowPoly a t (pderiv (idxA j b) p) := by
  rw [pderiv_narrowPoly]
  have h : idxA j b ∉ narrowCoords a := by
    intro hm
    obtain ⟨⟨r, s⟩, -, he⟩ := Finset.mem_image.1 hm
    exact idxA_ne_idxD j b r s a he.symm
  rw [if_neg h, map_one, one_mul]

/-- **The measure half is exact on a narrowed coordinate**: `pgLp` is the Gaussian-weighted
embedding, so the substitution `X_c ↦ t·X_c` scales the `L²` norm by `‖t‖`. -/
theorem norm_pgLp_narrowPoly_X (a : Fin 8) (c : Fin 99) (hc : c ∈ narrowCoords a) (t : ℂ) :
    ‖pgLp (d := 99) (narrowPoly a t (X c))‖ = ‖t‖ * ‖pgLp (d := 99) (X c)‖ := by
  rw [narrowPoly_X, if_pos hc, ← MvPolynomial.smul_eq_C_mul]
  change ‖pgMap (t • (X c : MvPolynomial (Fin 99) ℂ))‖ = ‖t‖ * ‖pgMap (X c)‖
  rw [map_smul, norm_smul]

/-- **No constant compares the Gaussian norm under narrowing.**  For every `C` some scale makes
`‖pgLp (narrowPoly a t (X c))‖` larger than `C‖pgLp (X c)‖`, and for every `C > 0` some scale makes
it smaller.  Together with the homogeneity of both energies (`restForm_smul`,
`colourMagForm_smul`) this says the universal quantifier over scales cannot be discharged on the
symbol side: §7d's measure half is a statement about the state, not about `narrowPoly`. -/
theorem not_uniform_norm_narrowPoly (a : Fin 8) (c : Fin 99) (hc : c ∈ narrowCoords a) :
    (∀ C : ℝ, ∃ t : ℂ, C * ‖pgLp (d := 99) (X c)‖
        < ‖pgLp (d := 99) (narrowPoly a t (X c))‖) ∧
      (∀ C : ℝ, 0 < C → ∃ t : ℂ, ‖pgLp (d := 99) (narrowPoly a t (X c))‖
        < C * ‖pgLp (d := 99) (X c)‖) := by
  have hX : (0 : ℝ) < ‖pgLp (d := 99) (X c)‖ := by
    rw [norm_pos_iff]
    intro h
    have hz : pgMap (X c : MvPolynomial (Fin 99) ℂ)
        = pgMap (0 : MvPolynomial (Fin 99) ℂ) := by
      have h0 : pgMap (X c : MvPolynomial (Fin 99) ℂ) = 0 := by
        rw [pgMap_apply]; exact h
      rw [h0, map_zero]
    exact MvPolynomial.X_ne_zero c (pgMap_injective hz)
  constructor
  · intro C
    refine ⟨((C + |C| + 1 : ℝ) : ℂ), ?_⟩
    rw [norm_pgLp_narrowPoly_X a c hc, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by have := abs_nonneg C; have := neg_abs_le C; linarith)]
    have h1 : C * ‖pgLp (d := 99) (X c)‖ ≤ |C| * ‖pgLp (d := 99) (X c)‖ :=
      mul_le_mul_of_nonneg_right (le_abs_self C) (le_of_lt hX)
    have h2 : 0 < (|C| + 1) * ‖pgLp (d := 99) (X c)‖ :=
      mul_pos (by have := abs_nonneg C; linarith) hX
    nlinarith
  · intro C hC
    refine ⟨((C / 2 : ℝ) : ℂ), ?_⟩
    rw [norm_pgLp_narrowPoly_X a c hc, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by linarith : (0 : ℝ) < C / 2)]
    nlinarith [hX, hC]

end Narrowing

/-! ## 5. Axiom audit -/

section Audit

#print axioms magLin_eq_half_diff
#print axioms pderiv_magQuadSum_eq_zero
#print axioms pderiv_magLin_eq_zero
#print axioms pderiv_idxD_magLin
#print axioms pderiv_spatial_magPoly
#print axioms pderiv_idxD_diag_magPoly
#print axioms pderiv_idxD_swap_add_magPoly
#print axioms magPoly_invisible_directions
#print axioms magQuad_eq_zero_of_column_zero
#print axioms magPoly_eq_magLin_of_column_zero
#print axioms pderiv_idxA_magPoly_of_column_zero
#print axioms magOps_of_column_zero
#print axioms pderiv_idxD_magPoly_of_ne_column
#print axioms mulOp_comp
#print axioms mulOp_comp_comm
#print axioms CoreRep.op_comp
#print axioms momOp_comp_mulOp_sub
#print axioms momOp_comp_mulOp_comm_of_pderiv_zero
#print axioms piOps_comp_magOps_comm_of_column_zero
#print axioms piOps_comp_magOps_comm_iff
#print axioms magOps_comp_magOps_comm_of_column_zero
#print axioms singleStruct
#print axioms singleStruct_column_zero
#print axioms singleStruct_one
#print axioms magQuad_singleStruct_one
#print axioms pderiv_idxA_magQuad_singleStruct
#print axioms pderiv_idxA_magQuadSum_singleStruct
#print axioms pderiv_idxA_magPoly_singleStruct
#print axioms pderiv_idxA_magPoly_singleStruct_ne
#print axioms decodeSpace_eight
#print axioms decodeColor_eight
#print axioms decodeSpace_one
#print axioms decodeColor_one
#print axioms piOps_magOps_not_comm_singleStruct
#print axioms magLin_zero
#print axioms magLin_one
#print axioms magLin_two
#print axioms decodeD_idxD
#print axioms decodeD_idxA
#print axioms graphVarAll_idxD_12
#print axioms graphVarAll_idxD_21
#print axioms graphVarAll_idxD_20
#print axioms graphVarAll_idxD_02
#print axioms graphVarAll_idxD_01
#print axioms graphVarAll_idxD_10
#print axioms graphVarAll_idxA
#print axioms graphVarAll_idxD_diag
#print axioms aeval_graphVarAll_magQuad
#print axioms aeval_graphVarAll_magQuadSum
#print axioms aeval_graphVarAll_magLin_zero
#print axioms aeval_graphVarAll_magLin_one
#print axioms aeval_graphVarAll_magLin_two
#print axioms aeval_graphVarAll_magPoly_zero
#print axioms aeval_graphVarAll_magPoly_one
#print axioms aeval_graphVarAll_magPoly_two
#print axioms affineGraph_magnetic
#print axioms mem_narrowCoords
#print axioms eq_of_mem_narrowCoords
#print axioms narrowPoly_one
#print axioms narrowPoly_idxA
#print axioms narrowPoly_idxD_of_ne
#print axioms narrowPoly_magPoly_of_ne_column
#print axioms narrowPoly_magPoly_of_column_zero
#print axioms narrowPoly_mul_magLin_of_column_zero
#print axioms pderiv_narrowPoly
#print axioms pderiv_idxA_narrowPoly
#print axioms norm_pgLp_narrowPoly_X
#print axioms not_uniform_norm_narrowPoly

end Audit

end BookProof.YangMillsCoordinateReduction

end
