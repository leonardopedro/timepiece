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
* **`affineGraph_magnetic`** — the magnetic components are affine in the `24` visible
  differences, so on the affine graph `b = −c(A)` the whole magnetic square is the zero
  polynomial in the field coordinates, i.e. it vanishes at every `A`.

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
coordinates — fails.  What the vanishing column gives is an abelian sector (`π_{j,a₀}` and the
three curl components on `∂_{jk a₀}`) whose own bottom is `0`, coupled to the rest only by
tensor product; the bottom of the sum is therefore the bottom of the remaining colours, not `0`.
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

end Audit

end BookProof.YangMillsCoordinateReduction

end
