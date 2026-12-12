import Mathlib
import BookProof.Toolbox.ChapterFockFieldPerturbation
import BookProof.ChapterBandEnclosure
import BookProof.Qym.ChapterYangMillsMehlerBridge
import BookProof.Qym.ChapterYangMillsFieldStrengthSplit
import BookProof.Qym.ChapterYangMillsCoordinateReduction
import BookProof.Qym.ChapterYangMillsAbelianNoGap

/-!
# Chapter YangMillsFockGapChain — the abstract gap chain, instantiated for gauge-fixed QYM

`CONSOLIDATED_PLAN.md`, "Next specialist package — instantiate the abstract gap chain",
asks that the abstract modules of the 2026-08-28 wave **not** be re-proved but instead be
instantiated for the concrete gauge-fixed Yang–Mills one-particle Hamiltonian, and that
their hypotheses be discharged as far as they honestly can be.

The concrete one-particle datum already exists in the project:

* `BookProof.YangMillsHermite.ymHamiltonian (coreRepBasis e) fabc` — the gauge-fixed
  one-particle Hamiltonian `H₁ = ½Σπ² + ½ΣB²` on the Gauss–polynomial core of `L²(ℝ⁹⁹)`;
* `BookProof.FockSecondQuantization.ymOnePart e fabc` — the same operator as an
  endomorphism of the finite-mode core `finiteModeDomain (coreBasis e)`;
* `BookProof.FockSecondQuantization.ymFockCol e fabc = opCol (coreBasis e) (ymOnePart e fabc)`
  — its matrix in the enumerated `coreBasis` (Gram–Schmidt) basis, whose second quantization
  `dΓ(ymFockCol e fabc) = Σ_{j,k} ⟪e_j, H₁ e_k⟫ a†_j a_k` is the final nested-Fock
  Hamiltonian in the project's uniform creation-left/annihilation-right convention.

This chapter connects that datum to the abstract chain.

## Deliverables

* `isPosCol_shiftCol_opCol_of_form_gap` — the general bridge from a one-particle *form* gap
  `⟪x, A x⟫ ≥ μ‖x‖²` on the finite-mode core to the matrix gap condition
  `IsPosCol (shiftCol (opCol b A) μ)` consumed by `ChapterFockNumberPreservingGap`;
* `ym_quadForm_eq` — the one-particle Yang–Mills form is the form of `ymOnePart`;
* **`ym_fock_vacuum_annihilated`** — unconditionally, `dΓ(H₁) Ω = 0`: the outer vacuum is an
  exact zero-energy eigenstate of the final Hamiltonian;
* **`ym_isPosCol_shiftCol`** — the concrete matrix gap condition, from the one-particle form
  gap;
* **`ym_fock_gap_of_one_particle_form_gap`** — the `dΓ` lift: `dΓ(H₁) Ω = 0` and
  `Re⟪u, dΓ(H₁) u⟫ ≥ μ‖u‖²` for every vacuum-orthogonal finite-particle state;
* **`ym_fock_mass_gap_of_one_particle_form_gap`** — the same with `μ > 0`, together with the
  positive self-adjoint (Friedrichs) extension of `dΓ(H₁)` supplied by
  `ChapterFockSecondQuantization.ym_fock_friedrichs_extension`;
* **`ym_fock_gap_of_field_perturbation`** — the gap of `dΓ(H₁) + Φ(f)` under the unbounded,
  number-changing linear field coupling of `ChapterFockFieldPerturbation`, with the explicit
  smallness condition `2‖f‖ < μ`;
* **`ym_fock_gap_of_nested_ritz_bands`** — the certified-band route: nested certified bands
  containing the Galerkin Ritz values of the concrete one-particle operator give the
  one-particle form gap through
  `BandEnclosure.friedrichs_form_gap_of_nested_ritz_bands`, hence the whole nested-Fock
  conclusion, without ever reading a displayed Ritz value as a lower bound;
* **`hasOneParticleFormGap_iff_le_ritzInf`** — the signature is exactly a lower bound on the
  Ritz bottom `ritzInf (ymHamiltonian (coreRepBasis e) fabc) (finiteModeDomain (coreBasis e))`,
  so the open input is the single inequality of
  `exists_pos_hasOneParticleFormGap_iff_ritzInf_pos`; `ym_abelian_ritzInf_eq_zero` shows the
  abelian instance sits at the threshold `0`, where that inequality fails;
* **`hasOneParticleFormGap_iff_poly`, `ritzInf_coreRepBasis_eq_poly`** — the gap and its Ritz
  bottom do not depend on the mode enumeration, so the open input has a canonical form on
  `coreRepPoly 99` (`exists_pos_hasOneParticleFormGapPoly_iff_ritzInf_pos`);
* **`quarticWeight_le_ritzInf_of_minimiser`** — at a Ritz minimiser the quartic magnetic weight
  is bounded by the Ritz bottom plus the derivative weight, the only unconditional direction
  (`FieldStrengthSplit.ymHamiltonian_quadForm_ge_comm`);
* **§7c** — what the symbol of `H₁` actually depends on: `BookProof.YangMillsCoordinateReduction`
  shows that only `48` of the `99` coordinates reach the magnetic field, that a vanishing colour
  column of `fabc` leaves a pure curl, and that the magnetic square vanishes on the affine graph
  `b = −c(A)` in the `24` visible differences.  That is a decoupling statement, not a vanishing
  of `ritzInf`; the paragraph in §7c says exactly why;
* **§7d — the narrowing interface** — `NarrowingInterface` is the state-level property the
  equality `ritzInf = sInf restForm` needs (each unit state is replaced by one with the same
  remaining-colours energy up to `ε` and colour-`a₀` magnetic energy at most `ε`), and
  **`ritzInf_eq_sInf_restForm_of_narrowing`** derives the equality from it;
  **`narrowingInterface_abelian`** shows the interface is satisfiable (abelian instance,
  `ritzInf_eq_sInf_restForm_of_abelian`), and `restForm_smul` / `colourMagForm_smul` are the
  degree-`2` homogeneity the normalisation uses.  The interface itself is open for `fabc ≠ 0`;
  its measure half is now exact rather than prose: `norm_pgLp_narrowPoly_X` computes the Gaussian
  norm of a narrowed coordinate, and `not_uniform_norm_narrowPoly` rules out any uniform
  comparison of the two norms in `t` (`ChapterYangMillsCoordinateReduction`).

## Honest boundary

Everything here is **conditional on the one-particle form gap** `⟪x, H₁ x⟫ ≥ μ‖x‖²` on the
Gauss–polynomial core.  That hypothesis is exactly the input the certificate chain aims to
supply and is *not* proved here: the SIRK/Hashimoto certificate remains a statement about a
finite truncation, and `1.932` remains a certified truncated number.  What *is* proved is
that once such a form gap is available for the concrete gauge-fixed one-particle operator,
the whole nested-Fock conclusion follows for the concrete final Hamiltonian, including
under the separately specified linear field perturbation. The full cubic cross and quartic
magnetic terms already belong to `H₁`; the unproved task is their absolute coercivity, not an
additional outer vertex. The input may moreover be assumed to concern only the antisymmetric
part `f_abc - f_acb`: `exists_antisymm_ritzInf_eq` produces an antisymmetric `g` with the
same Ritz bottom, because `magEnergy_antisymmStruct` is idempotent and `ritzInf_antisymmStruct`
makes the bottom depend on `g` alone, while a symmetric `f_abc` sits at the abelian threshold
`ritzInf_eq_zero_of_symm`. That is a reduction of the open inequality, not a proof of it.
Inner products and squares must be formed before applying `dΓ`:
`dΓ(B²)` generally differs from `dΓ(B)²`. An inner scalar shift adds `c N_out`, so it changes the
occupied outer sectors. The vacuum lemma itself needs no gap or positivity. No mass gap of the
physical Yang–Mills Hamiltonian is claimed. See `BookProof/HAMILTONIAN_SCOPE.md`.

Everything is `sorry`-free and introduces no axioms.
-/

noncomputable section

namespace BookProof.YangMillsFockGapChain

open BookProof.FockSecondQuantization BookProof.FockOneParticleGap
open BookProof.FockNumberPreservingGap BookProof.FockInteractionStability
open BookProof.FockFieldPerturbation
open BookProof.FarisLavine BookProof.HermiteGalerkin
open BookProof.YangMillsHermite BookProof.HermiteProductCore
open BookProof.YangMillsFieldStrengthSplit
open BookProof.YangMillsFriedrichs BookProof.BandEnclosure
open BookProof.YangMillsMehlerBridge

/-! ## 1. From a one-particle form gap to the matrix gap condition -/

section General

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-- **The bridge.**  A one-particle *form* gap `⟪x, A x⟫ ≥ μ‖x‖²` on the finite-mode core
is exactly the matrix gap condition `h − μ ≥ 0` consumed by
`ChapterFockNumberPreservingGap.fock_gap_of_number_preserving`.

This is the step that `fock_gap_of_one_particle_form_gap` performs internally; it is
isolated here because the field-perturbation theorems of `ChapterFockFieldPerturbation`
consume `IsPosCol (shiftCol · μ)` directly. -/
theorem isPosCol_shiftCol_opCol_of_form_gap (b : HilbertBasis ℕ ℂ F)
    (A : finiteModeDomain b →ₗ[ℂ] finiteModeDomain b) {mu : ℝ}
    (hgap : ∀ x : finiteModeDomain b,
      mu * ‖(x : F)‖ ^ 2 ≤ quadForm ((finiteModeDomain b).subtype.comp A) x) :
    IsPosCol (shiftCol (opCol b A) mu) := by
  have hpos : ∀ x : finiteModeDomain b,
      0 ≤ quadForm ((finiteModeDomain b).subtype.comp
        (A - ((mu : ℝ) : ℂ) • LinearMap.id)) x := by
    intro x
    have hval : quadForm ((finiteModeDomain b).subtype.comp
        (A - ((mu : ℝ) : ℂ) • LinearMap.id)) x
        = quadForm ((finiteModeDomain b).subtype.comp A) x - mu * ‖(x : F)‖ ^ 2 := by
      simp only [quadForm, LinearMap.coe_comp, Function.comp_apply, Submodule.subtype_apply,
        LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, Submodule.coe_sub,
        Submodule.coe_smul, inner_sub_right, inner_smul_right, Complex.sub_re,
        Complex.re_ofReal_mul, inner_self_eq_norm_sq_to_K]
      norm_cast
    rw [hval]
    linarith [hgap x]
  rw [shiftCol_opCol]
  exact isPosCol_opCol hpos

end General

/-! ## 2. The concrete gauge-fixed Yang–Mills one-particle operator -/

variable (e : ℕ ≃ (Fin 99 →₀ ℕ)) (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ)

/-- The quadratic form of the gauge-fixed one-particle Yang–Mills Hamiltonian is the form of
`ymOnePart`, the endomorphism of the finite-mode core whose matrix is `ymFockCol`. -/
theorem ym_quadForm_eq (x : finiteModeDomain (coreBasis e)) :
    quadForm (ymHamiltonian (coreRepBasis e) fabc) x
      = quadForm ((finiteModeDomain (coreBasis e)).subtype.comp (ymOnePart e fabc)) x := rfl

/-- **The outer vacuum is an exact zero-energy eigenstate of the final Yang–Mills
Hamiltonian.**  This is unconditional: it needs no gap and no positivity, only that the
final Hamiltonian is the outer creation-left/annihilation-right enclosure `dΓ` of the
one-particle operator. -/
theorem ym_fock_vacuum_annihilated : dGamma (ymFockCol e fabc) vac = 0 :=
  dGamma_vac _

/-- **The concrete matrix gap condition.**  A one-particle form gap for the gauge-fixed
Yang–Mills Hamiltonian on the Gauss–polynomial core gives `h − μ ≥ 0` for its matrix in the
product Hermite basis. -/
theorem ym_isPosCol_shiftCol {mu : ℝ}
    (hgap : ∀ x : finiteModeDomain (coreBasis e),
      mu * ‖(x : L2d 99)‖ ^ 2 ≤ quadForm (ymHamiltonian (coreRepBasis e) fabc) x) :
    IsPosCol (shiftCol (ymFockCol e fabc) mu) :=
  isPosCol_shiftCol_opCol_of_form_gap (coreBasis e) (ymOnePart e fabc) hgap

/-! ## 3. The `dΓ` lift for the concrete Hamiltonian -/

/-- **The one-particle edge lifts to the outer nested-Fock Yang–Mills Hamiltonian.**  Given
the one-particle form gap `⟪x, H₁ x⟫ ≥ μ‖x‖²` on the Gauss–polynomial core with `μ ≥ 0`, the
final Hamiltonian `dΓ(H₁)` annihilates the outer vacuum and has energy at least `μ‖u‖²` on
every vacuum-orthogonal finite-particle state. -/
theorem ym_fock_gap_of_one_particle_form_gap {mu : ℝ} (hmu : 0 ≤ mu)
    (hgap : ∀ x : finiteModeDomain (coreBasis e),
      mu * ‖(x : L2d 99)‖ ^ 2 ≤ quadForm (ymHamiltonian (coreRepBasis e) fabc) x) :
    dGamma (ymFockCol e fabc) vac = 0 ∧
      ∀ u : FockAlg, u 0 = 0 →
        mu * ‖toLp u‖ ^ 2
          ≤ (inner ℂ (toLp u) (toLp (dGamma (ymFockCol e fabc) u)) : ℂ).re :=
  fock_gap_of_one_particle_form_gap (coreBasis e) (ymOnePart e fabc) hmu hgap

/-- **The conditional Yang–Mills nested-Fock mass gap.**  With a *strictly positive*
one-particle form gap `μ > 0` on the Gauss–polynomial core:

* `dΓ(H₁)` has a positive self-adjoint (Friedrichs) extension;
* the outer vacuum has energy exactly `0`;
* every vacuum-orthogonal finite-particle state has energy at least `μ‖u‖² > 0` when
  `u ≠ 0`.

The one-particle form gap is a hypothesis, not a conclusion; see the honest boundary in the
chapter header. -/
theorem ym_fock_mass_gap_of_one_particle_form_gap {mu : ℝ} (hmu : 0 < mu)
    (hgap : ∀ x : finiteModeDomain (coreBasis e),
      mu * ‖(x : L2d 99)‖ ^ 2 ≤ quadForm (ymHamiltonian (coreRepBasis e) fabc) x) :
    (∃ (Dom : Submodule ℂ Fock) (A : Dom →ₗ[ℂ] Fock),
        IsPositiveSelfAdjointExtension (dGammaOp (ymFockCol e fabc)) A) ∧
      dGamma (ymFockCol e fabc) vac = 0 ∧
      ∀ u : FockAlg, u 0 = 0 → u ≠ 0 →
        0 < (inner ℂ (toLp u) (toLp (dGamma (ymFockCol e fabc) u)) : ℂ).re := by
  obtain ⟨hvac, hgapFock⟩ := ym_fock_gap_of_one_particle_form_gap e fabc hmu.le hgap
  refine ⟨ym_fock_friedrichs_extension e fabc, hvac, fun u h0 hu => ?_⟩
  have hnorm : 0 < ‖toLp u‖ := by
    have : toLp u ≠ 0 := fun hc => hu (toLp_injective (by simpa using hc))
    exact norm_pos_iff.mpr this
  have hquad := hgapFock u h0
  have hpos : 0 < mu * ‖toLp u‖ ^ 2 := by positivity
  linarith

/-! ## 4. The concrete Hamiltonian under an unbounded field perturbation -/

/-- **The conditional Yang–Mills gap survives a linear unbounded field coupling.**  With the
one-particle form gap `μ > 0` on the Gauss–polynomial core and a coupling vector `f` with
`2‖f‖ < μ`, the perturbed final Hamiltonian `dΓ(H₁) + Φ(f)` still has energy at least
`(μ − 2‖f‖)‖u‖²` on every vacuum-orthogonal finite-particle state, and `μ − 2‖f‖ > 0`.

`Φ(f) = a†(f) + a(f)` is neither bounded (`fieldVec_unbounded`) nor number-preserving
(`fieldVec_vac`), so this is not a corollary of the bounded interaction theory. -/
theorem ym_fock_gap_of_field_perturbation {mu : ℝ} (hmu : 0 < mu)
    (hgap : ∀ x : finiteModeDomain (coreBasis e),
      mu * ‖(x : L2d 99)‖ ^ 2 ≤ quadForm (ymHamiltonian (coreRepBasis e) fabc) x)
    {f : ℕ →₀ ℂ} (hf : 2 * l2norm f < mu) {u : FockAlg} (h0 : u 0 = 0) :
    0 < mu - 2 * l2norm f ∧
      (mu - 2 * l2norm f) * ‖toLp u‖ ^ 2
        ≤ (inner ℂ (toLp u) (toLp (dGamma (ymFockCol e fabc) u)) : ℂ).re
          + (inner ℂ (toLp u) (toLp (fieldVec f u)) : ℂ).re :=
  fock_gap_of_field_perturbation_pos hmu (ym_isPosCol_shiftCol e fabc hgap) hf h0

/-! ## 5. The certified-band route, instantiated -/

/-- **The SIRK/Hashimoto certified bands, fed into the concrete Yang–Mills chain.**  Suppose
the certified bands nest (`ChapterH8.sirk_band_contained`, abstracted as `NestedBands`) and
the order-`m` Galerkin Ritz value of the *concrete* gauge-fixed one-particle Yang–Mills
Hamiltonian on the Gauss–polynomial core lies in the order-`m` band, and suppose one band has
lower end at least `μ ≥ 0`.  Then every band encloses the form bottom of the core, and the
final nested-Fock Hamiltonian `dΓ(H₁)` annihilates the outer vacuum and has energy at least
`μ‖u‖²` on every vacuum-orthogonal finite-particle state.

This is the composition the plan asks for: the Ritz/band data are consumed through
`BandEnclosure.friedrichs_form_gap_of_nested_ritz_bands`, never by reading a displayed Ritz
value as a lower bound.  The nesting and the membership of the Ritz values in the bands are
hypotheses about the emitted certificate data; they are not proved here. -/
theorem ym_fock_gap_of_nested_ritz_bands {mu : ℝ} (hmu : 0 ≤ mu)
    {lo hi : ℕ → ℝ} (hnest : NestedBands lo hi)
    (hritz : ∀ m, ritzInf (ymHamiltonian (coreRepBasis e) fabc)
      (galerkinSpan (coreBasis e) (m + 1)) ∈ Set.Icc (lo m) (hi m))
    {m₀ : ℕ} (hlo : mu ≤ lo m₀) :
    (∀ m, ritzInf (ymHamiltonian (coreRepBasis e) fabc)
        (finiteModeDomain (coreBasis e)) ∈ Set.Icc (lo m) (hi m)) ∧
      dGamma (ymFockCol e fabc) vac = 0 ∧
      ∀ u : FockAlg, u 0 = 0 →
        mu * ‖toLp u‖ ^ 2
          ≤ (inner ℂ (toLp u) (toLp (dGamma (ymFockCol e fabc) u)) : ℂ).re := by
  obtain ⟨hband, hmuInf, -⟩ := friedrichs_form_gap_of_nested_ritz_bands (coreBasis e)
    (ymHamiltonian (coreRepBasis e) fabc)
    (ymHamiltonian_symmetricOn (coreRepBasis e) fabc)
    (ymHamiltonian_quadForm_nonneg (coreRepBasis e) fabc) hnest hritz hlo
  have hgap := quadForm_ge_of_le_ritzInf (ymHamiltonian (coreRepBasis e) fabc)
    (ymHamiltonian_quadForm_nonneg (coreRepBasis e) fabc) hmuInf
  obtain ⟨hvac, hfock⟩ := ym_fock_gap_of_one_particle_form_gap e fabc hmu hgap
  exact ⟨hband, hvac, hfock⟩

/-! ## 6. The named form gap as the positivity of one Ritz number

The signature `HasOneParticleFormGap` carries no structure beyond a lower bound on the
Rayleigh–Ritz bottom of the concrete gauge-fixed operator: the gap exists exactly when
`ritzInf (ymHamiltonian (coreRepBasis e) fabc) (finiteModeDomain (coreBasis e))` is positive.
This is the single number a certified-band run approximates, so the open analytic input is
now a statement about it rather than about the quantified signature. -/

/-- **The signature is a lower bound on the Ritz bottom.**  The named one-particle form gap
holds exactly when `mu` is at most the Ritz infimum of the concrete operator on the
Gauss–polynomial core. -/
theorem hasOneParticleFormGap_iff_le_ritzInf {mu : ℝ} :
    HasOneParticleFormGap e fabc mu ↔
      mu ≤ ritzInf (ymHamiltonian (coreRepBasis e) fabc)
        (finiteModeDomain (coreBasis e)) := by
  rw [hasOneParticleFormGap_iff]
  constructor
  · intro hgap
    refine le_csInf ?_ ?_
    · refine ⟨quadForm (ymHamiltonian (coreRepBasis e) fabc)
          ⟨coreBasis e 0, Submodule.subset_span ⟨0, rfl⟩⟩, ?_⟩
      exact ⟨⟨coreBasis e 0, Submodule.subset_span ⟨0, rfl⟩⟩,
        Submodule.subset_span ⟨0, rfl⟩, (coreBasis e).orthonormal.1 0, rfl⟩
    · rintro t ⟨x, _hx, hx1, rfl⟩
      simpa [hx1] using hgap x
  · intro hm
    exact quadForm_ge_of_le_ritzInf _ (ymHamiltonian_quadForm_nonneg _ _) hm

/-- **The open input, as one inequality.**  A strictly positive one-particle form gap exists
exactly when the Ritz bottom of the concrete gauge-fixed operator on the Gauss-polynomial
core is positive. -/
theorem exists_pos_hasOneParticleFormGap_iff_ritzInf_pos :
    (∃ mu : ℝ, 0 < mu ∧ HasOneParticleFormGap e fabc mu) ↔
      0 < ritzInf (ymHamiltonian (coreRepBasis e) fabc)
        (finiteModeDomain (coreBasis e)) := by
  constructor
  · rintro ⟨mu, hmu, hgap⟩
    exact lt_of_lt_of_le hmu ((hasOneParticleFormGap_iff_le_ritzInf e fabc).mp hgap)
  · intro hpos
    exact ⟨_, hpos, (hasOneParticleFormGap_iff_le_ritzInf e fabc).mpr le_rfl⟩

/-- **The abelian instance sits exactly at the threshold.**  When the structure constants
vanish the Ritz bottom is `0`: the form is non-negative but no positive form gap exists, so
the open inequality of the previous theorem is sharp and cannot be met without `fabc`.
-/
theorem ym_abelian_ritzInf_eq_zero (e : ℕ ≃ (Fin 99 →₀ ℕ)) :
    ritzInf (ymHamiltonian (coreRepBasis e) (fun _ _ _ => (0 : ℝ)))
      (finiteModeDomain (coreBasis e)) = 0 := by
  have hne : (ritzSet (ymHamiltonian (coreRepBasis e) (fun _ _ _ => (0 : ℝ)))
      (finiteModeDomain (coreBasis e))).Nonempty :=
    ⟨quadForm (ymHamiltonian (coreRepBasis e) (fun _ _ _ => (0 : ℝ)))
        ⟨coreBasis e 0, Submodule.subset_span ⟨0, rfl⟩⟩,
      ⟨⟨coreBasis e 0, Submodule.subset_span ⟨0, rfl⟩⟩,
        Submodule.subset_span ⟨0, rfl⟩, (coreBasis e).orthonormal.1 0, rfl⟩⟩
  have hnonneg : 0 ≤ ritzInf (ymHamiltonian (coreRepBasis e) (fun _ _ _ => (0 : ℝ)))
      (finiteModeDomain (coreBasis e)) :=
    ritzInf_nonneg _ (ymHamiltonian_quadForm_nonneg _ _) _ hne
  have hnot : ¬ 0 < ritzInf (ymHamiltonian (coreRepBasis e) (fun _ _ _ => (0 : ℝ)))
      (finiteModeDomain (coreBasis e)) := by
    intro hpos
    exact abelian_no_one_particle_form_gap e hpos
      ((hasOneParticleFormGap_iff_le_ritzInf e _).mpr le_rfl)
  exact le_antisymm (le_of_not_gt hnot) hnonneg

/-! ## 7. Independence of the enumeration, and the canonical form of the input

The signature mentions a mode enumeration `e`, but the energy does not depend on it: two
enumerations index the same Gauss–polynomial core, and `CoreRep.instSubsingleton` makes the two
representations literally equal, so `ymHamiltonian_quadForm_eq_of_coe_eq` compares the energies
by `rfl`.  So the gap is a property of `fabc` alone, and the open inequality can be stated on
the canonical `coreRepPoly 99`. -/

/-- **The gap is independent of the enumeration.**  Corresponding vectors under the two
submodule identifications have the same `L²` representative, so their energies agree. -/
theorem hasOneParticleFormGap_iff_poly (e : ℕ ≃ (Fin 99 →₀ ℕ))
    (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) {m : ℝ} :
    HasOneParticleFormGap e fabc m ↔ HasOneParticleFormGapPoly fabc m := by
  constructor
  · intro h x
    have hmem : (x : L2d 99) ∈ finiteModeDomain (coreBasis e) := by
      rw [finiteModeDomain_coreBasis]
      exact x.2
    have hcoe : ((⟨(x : L2d 99), hmem⟩ : finiteModeDomain (coreBasis e)) : L2d 99)
        = (x : L2d 99) := rfl
    have henergy := ymHamiltonian_quadForm_eq_of_coe_eq (finiteModeDomain_coreBasis e)
      (coreRepBasis e) (coreRepPoly 99) fabc (x := ⟨(x : L2d 99), hmem⟩) (y := x) hcoe
    calc m * ‖(x : L2d 99)‖ ^ 2
        = m * ‖((⟨(x : L2d 99), hmem⟩ : finiteModeDomain (coreBasis e)) : L2d 99)‖ ^ 2 := by
          rw [hcoe]
      _ ≤ quadForm (ymHamiltonian (coreRepBasis e) fabc) ⟨(x : L2d 99), hmem⟩ := h _
      _ = quadForm (ymHamiltonian (coreRepPoly 99) fabc) x := henergy
  · intro h x
    have hmem : (x : L2d 99) ∈ polyGaussCore (d := 99) := by
      rw [← finiteModeDomain_coreBasis]
      exact x.2
    have hcoe : ((x : finiteModeDomain (coreBasis e)) : L2d 99)
        = ((⟨(x : L2d 99), hmem⟩ : polyGaussCore (d := 99)) : L2d 99) := rfl
    have henergy := ymHamiltonian_quadForm_eq_of_coe_eq (finiteModeDomain_coreBasis e)
      (coreRepBasis e) (coreRepPoly 99) fabc (x := x) (y := ⟨(x : L2d 99), hmem⟩) hcoe
    calc m * ‖(x : L2d 99)‖ ^ 2
        = m * ‖((⟨(x : L2d 99), hmem⟩ : polyGaussCore (d := 99)) : L2d 99)‖ ^ 2 := by simp
      _ ≤ quadForm (ymHamiltonian (coreRepPoly 99) fabc) ⟨(x : L2d 99), hmem⟩ := h _
      _ = quadForm (ymHamiltonian (coreRepBasis e) fabc) x := henergy.symm

/-- **Two enumerations give the same gap**, as a direct corollary. -/
theorem hasOneParticleFormGap_independent (e e' : ℕ ≃ (Fin 99 →₀ ℕ))
    (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) (m : ℝ) :
    HasOneParticleFormGap e fabc m ↔ HasOneParticleFormGap e' fabc m :=
  (hasOneParticleFormGap_iff_poly e fabc).trans (hasOneParticleFormGap_iff_poly e' fabc).symm

/-- **The Ritz sets of the two core descriptions coincide.** -/
theorem ritzSet_coreRepBasis_eq_poly (e : ℕ ≃ (Fin 99 →₀ ℕ))
    (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) :
    ritzSet (ymHamiltonian (coreRepBasis e) fabc) (finiteModeDomain (coreBasis e))
      = ritzSet (ymHamiltonian (coreRepPoly 99) fabc) (polyGaussCore (d := 99)) := by
  ext t
  constructor
  · rintro ⟨x, hx, hx1, rfl⟩
    have hmem : (x : L2d 99) ∈ polyGaussCore (d := 99) := by
      rw [← finiteModeDomain_coreBasis]
      exact hx
    refine ⟨⟨(x : L2d 99), hmem⟩, hmem, ?_, ?_⟩
    · simpa using hx1
    · exact ymHamiltonian_quadForm_eq_of_coe_eq (finiteModeDomain_coreBasis e)
        (coreRepBasis e) (coreRepPoly 99) fabc rfl
  · rintro ⟨x, hx, hx1, rfl⟩
    have hmem : (x : L2d 99) ∈ finiteModeDomain (coreBasis e) := by
      rw [finiteModeDomain_coreBasis]
      exact hx
    refine ⟨⟨(x : L2d 99), hmem⟩, hmem, ?_, ?_⟩
    · simpa using hx1
    · exact (ymHamiltonian_quadForm_eq_of_coe_eq (finiteModeDomain_coreBasis e)
        (coreRepBasis e) (coreRepPoly 99) fabc (x := ⟨(x : L2d 99), hmem⟩) (y := x) rfl).symm

/-- **The Ritz bottom is independent of the enumeration**, hence a number attached to `fabc`. -/
theorem ritzInf_coreRepBasis_eq_poly (e : ℕ ≃ (Fin 99 →₀ ℕ))
    (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) :
    ritzInf (ymHamiltonian (coreRepBasis e) fabc) (finiteModeDomain (coreBasis e))
      = ritzInf (ymHamiltonian (coreRepPoly 99) fabc) (polyGaussCore (d := 99)) := by
  unfold ritzInf
  rw [ritzSet_coreRepBasis_eq_poly]

/-- **The open input, on the canonical core.**  A positive one-particle form gap exists exactly
when the Ritz bottom of `H₁` on `polyGaussCore` is positive: no enumeration appears, so this is
the inequality an unconditional proof of target 1 has to establish. -/
theorem exists_pos_hasOneParticleFormGapPoly_iff_ritzInf_pos
    (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) :
    (∃ mu : ℝ, 0 < mu ∧ HasOneParticleFormGapPoly fabc mu) ↔
      0 < ritzInf (ymHamiltonian (coreRepPoly 99) fabc) (polyGaussCore (d := 99)) := by
  constructor
  · rintro ⟨mu, hmu, hgap⟩
    have hgap' : HasOneParticleFormGap ymEnum fabc mu :=
      (hasOneParticleFormGap_iff_poly ymEnum fabc).mpr hgap
    have hle := (hasOneParticleFormGap_iff_le_ritzInf ymEnum fabc).mp hgap'
    rw [ritzInf_coreRepBasis_eq_poly] at hle
    exact lt_of_lt_of_le hmu hle
  · intro hpos
    have hgap : HasOneParticleFormGap ymEnum fabc
        (ritzInf (ymHamiltonian (coreRepPoly 99) fabc) (polyGaussCore (d := 99))) := by
      rw [← ritzInf_coreRepBasis_eq_poly]
      exact (hasOneParticleFormGap_iff_le_ritzInf ymEnum fabc).mpr le_rfl
    exact ⟨_, hpos, (hasOneParticleFormGap_iff_poly ymEnum fabc).mp hgap⟩

/-! ## 7b. Only the antisymmetric part of `fabc` enters the open input

`magPoly` is an `ε`-contraction of the structure constants, so its commutator half sees only
the antisymmetrisation `(f_{abc} − f_{acb})/2` (`FieldStrengthSplit.magPoly_antisymmStruct`).
Since `ymHamiltonian` is built from `π` and these magnetic polynomials, the whole one-particle
operator — and therefore the Ritz bottom — is unchanged by a symmetric shift of `fabc`:

* `ymHamiltonian_antisymmStruct` — the operator depends only on the antisymmetrised tensor;
* `ritzInf_antisymmStruct` — so does `ritzInf` on `polyGaussCore`;
* `ritzInf_eq_zero_of_symm` — in particular a symmetric `fabc` sits at the abelian threshold `0`.

So the open inequality of §7 is a statement about `f_{abc} − f_{acb}` alone: no symmetric part
of the structure constants can supply the missing positivity. -/

/-- **The Hamiltonian depends only on the antisymmetric part of `fabc`.** -/
theorem ymHamiltonian_antisymmStruct {D : Submodule ℂ (L2d 99)} (Φ : CoreRep 99 D)
    (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) :
    ymHamiltonian Φ (BookProof.YangMillsFieldStrengthSplit.antisymmStruct fabc)
      = ymHamiltonian Φ fabc := by
  have hm : magOps Φ (BookProof.YangMillsFieldStrengthSplit.antisymmStruct fabc)
      = magOps Φ fabc := by
    funext m
    simp only [magOps, BookProof.YangMillsFieldStrengthSplit.magPoly_antisymmStruct]
  simp only [ymHamiltonian, weylOp, hm]

/-- **The Ritz bottom depends only on the antisymmetric part of `fabc`.** -/
theorem ritzInf_antisymmStruct (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) :
    ritzInf (ymHamiltonian (coreRepPoly 99)
        (BookProof.YangMillsFieldStrengthSplit.antisymmStruct fabc)) (polyGaussCore (d := 99))
      = ritzInf (ymHamiltonian (coreRepPoly 99) fabc) (polyGaussCore (d := 99)) := by
  rw [ymHamiltonian_antisymmStruct]

/-- **A symmetric `fabc` sits at the abelian threshold.**  If `f_{abc} = f_{acb}` the antisymmetric
part vanishes, so the Ritz bottom is the abelian one, `0`. -/
theorem ritzInf_eq_zero_of_symm (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ)
    (hsym : ∀ a b c, fabc a b c = fabc a c b) :
    ritzInf (ymHamiltonian (coreRepPoly 99) fabc) (polyGaussCore (d := 99)) = 0 := by
  have hanti : BookProof.YangMillsFieldStrengthSplit.antisymmStruct fabc
      = fun _ _ _ => (0 : ℝ) := by
    funext a b c
    simp [BookProof.YangMillsFieldStrengthSplit.antisymmStruct, hsym a b c]
  rw [← ritzInf_antisymmStruct fabc, hanti]
  rw [← ritzInf_coreRepBasis_eq_poly ymEnum]
  exact ym_abelian_ritzInf_eq_zero ymEnum

/-- **WLOG the structure constants are antisymmetric.**  Every `fabc` has the same Ritz bottom as
its antisymmetrisation, and that tensor is antisymmetric in the two colour slots
(`antisymmStruct_antisymm`) and fixed by antisymmetrising again (`antisymmStruct_idem`).  So the
open inequality of §7 may be stated for antisymmetric tensors alone. -/
theorem exists_antisymm_ritzInf_eq (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) :
    ∃ g : Fin 8 → Fin 8 → Fin 8 → ℝ,
      (∀ a b c, g a b c = - g a c b) ∧
        ritzInf (ymHamiltonian (coreRepPoly 99) g) (polyGaussCore (d := 99))
          = ritzInf (ymHamiltonian (coreRepPoly 99) fabc) (polyGaussCore (d := 99)) :=
  ⟨BookProof.YangMillsFieldStrengthSplit.antisymmStruct fabc,
    BookProof.YangMillsFieldStrengthSplit.antisymmStruct_antisymm fabc,
    ritzInf_antisymmStruct fabc⟩

/-! ## 7c. What `fabc` can and cannot be asked for

Three structural facts about the symbol of `H₁` are now proved in
`BookProof.YangMillsCoordinateReduction`, and all three narrow the open inequality without
proving it.

* *Only `48` of the `99` coordinates reach the magnetic field.*  The curl half of each component
  sees, per colour, the three antisymmetric differences `∂_jA_{k,a} − ∂_kA_{j,a}` out of the nine
  derivative coordinates (`magLin_eq_half_diff`), i.e. `24` combinations in all; the quadratic
  half is a polynomial in the `24` field coordinates `A_{j,b}`.  The remaining `51` directions —
  the `3` spatial coordinates, the `24` diagonal derivative coordinates and the `24` symmetric
  combinations — are invisible (`magPoly_invisible_directions`).  So the symbol of `H₁` is a
  function of those `48` coordinates; nothing about the spectrum follows.
* *A vanishing colour column leaves a pure curl of that colour.*  If `fabc a₀ b c = 0` for all
  `b, c` then `magQuad fabc j k a₀ = 0`, so `magPoly fabc j a₀ = magLin j a₀`
  (`magPoly_eq_magLin_of_column_zero`) and the colour-`a₀` magnetic factor depends on no field
  coordinate (`pderiv_idxA_magPoly_of_column_zero`, `magOps_of_column_zero`).

**This does not force `ritzInf = 0`, and the abelian squeezed-state argument of
`ChapterYangMillsAbelianNoGap` cannot be extended to it.**  That argument needs two things of the
potential: it is a linear function of the derivative coordinates, and therefore *independent of
the field coordinates*.  A vanishing column supplies both only for its own colour.  The other
`21` magnetic components keep the products `Σ_{bc} f_{abc}A_{j,b}A_{k,c}`, so a state wide in the
field coordinates — the first step of the abelian construction, which makes the momentum small —
now makes the potential *large*, not small.  What the vanishing column gives is a
*multiplication* factor: the three curl components of colour `a₀` are a tensor factor in its nine
derivative coordinates, and they commute with every momentum and every other magnetic factor
(`ChapterYangMillsCoordinateReduction.piOps_comp_magOps_comm_of_column_zero`,
`magOps_comp_magOps_comm_of_column_zero`).  The momenta `π_{j,a₀}` are **not** part of that
factor: they act on the field coordinates `A_{j,a₀}`, which another colour's quadratic half does
see (`piOps_magOps_not_comm_singleStruct`), so no sector containing them decouples.  The factor's
square is non-negative, so the factorisation yields exactly one bottom comparison —
`restForm`'s bottom `≤ ritzInf`, §7d — and a vanishing column thereby neither proves nor refutes
the open inequality.

* *The potential vanishes on an affine graph.*  Organising the `72` derivative coordinates into
  the `24` visible differences `b` and the `48` invisible directions, `magPoly fabc i a` is
  `D_{ia} + c_{ia}(A)` with `D` linear in the visible differences and `c` quadratic in `A`
  (`magPoly_eq_lin_add_quad`, and `magLin_zero`/`one`/`two` pin the three differences per colour
  to the coordinate pairs `(1,2)`, `(2,0)`, `(0,1)`).  Hence for every `A` it vanishes on the
  affine graph `b = −c(A)`: `affineGraph_magnetic` exhibits a substitution of the `99`
  coordinates that fixes the `24` field coordinates and the `24` diagonal derivative coordinates,
  sends each visible difference to `−c_{ia}(A)`, and makes every magnetic component the zero
  polynomial in `A`.  The lift to the individual derivative coordinates is a choice — only the
  difference is pinned down — and the statement is about the symbol, not the spectrum.

One further observation from working the symbol by hand is **only partly formalised**.  A state
concentrated along that graph pays for the correlation, and the graded dilation
`(A, b) ↦ (λA, λ²b)` scales the form as `λ⁻²·½Σπ² + λ⁴·½Σ(c)²`, whose minimisation is positive but
proportional to the size of the structure constants.  The *operator* that sentence is about now
exists in `ChapterYangMillsAbelianNoGap`: the grading `gradW` gives a field coordinate weight `1`
and a derivative coordinate weight `2` (`gradW_idxA`, `gradW_idxD`), `dilPoly t` is the symbol
substitution `X_c ↦ t ^ gradW c · X_c`, `dilLp t` is its image on the core
(`dilLp_mem_core`), the chain rule `∂_c (dilPoly t p) = t ^ gradW c · dilPoly t (∂_c p)`
(`pderiv_dilPoly`) is what carries the factor to the momentum part, and for the abelian column the
whole magnetic symbol is homogeneous of degree `2` (`dilPoly_magPoly_zero`), hence the quadratic
magnetic energy `B_{ia}²` homogeneous of degree `4` (`dilPoly_magPoly_zero_sq`).  The operator
itself is `dilOp` (`dilOp_apply`, `dilOp_polyCoreEquiv`), a linear map on `L²` whose exact domain
is the Gauss–polynomial core: the core is dense (`dilOp_domain_dense`) and invariant
(`dilOp_mem_core`), and no bounded operator on `L²` agrees with `dilOp` there
(`dilOp_no_bounded_extension`) — a dilation is not measure-preserving for the Gaussian weight, so
the form does not scale as a scalar multiple of itself and no statement about its infimum follows
from the chain rule.  What remains reasoning is the *minimisation*.  That is why no
uniform-in-`fabc` positive bound can exist and why the missing input is a *uniform* bound on the
normal curvature of the commuting variety together with a quartic estimate at `a₁ = a₂ = a₃`,
where `not_quartic_relativeBound` blocks the relative-bound route.  The inequality above stays
open.
-/

/-! ## 7d. The vanishing colour's magnetic square, and the one bottom comparison it gives

For a vanishing colour column the colour-`a₀` magnetic square is a tensor factor of the form (see
`ChapterYangMillsCoordinateReduction` §3b): it is a multiplication by `magLin · a₀`, it commutes
with every momentum and every other magnetic factor, and no other colour sees those nine
derivative coordinates.  The form therefore splits exactly,

`⟪x, H₁x⟫ = restForm x + ½ Σ_{m : colour a₀} ‖B_m x‖²`
(`quadForm_ymHamiltonian_eq_restForm_add`), where `restForm` keeps all `24` momenta and the `21`
remaining magnetic components.

The block added back is a sum of squares, so it can only *raise* the bottom:
`restForm x ≤ ⟪x, H₁x⟫` (`restForm_le_quadForm`), hence the bottom of `restForm` is at most the
Ritz bottom of `H₁` (`restBddBelow`, `restForm_sInf_le_ritzInf`).  That is the only comparison the
tensor factorisation yields, and it is the direction that transfers a lower bound *from* the
remaining form *to* `H₁` (`ymHamiltonian_quadForm_ge_of_restForm`): a positive bottom for
`restForm` implies the open inequality.

The equality `ritzInf = restForm`'s bottom — the reading "the bottom is the bottom of the
remaining colours" — is **not** proved for `fabc ≠ 0`, and it does not follow from the algebra. It
needs `ritzInf` additivity over a tensor factor: every core state must be approachable by a
product of a state in the remaining coordinates with one whose `magLin · a₀` energy is arbitrarily
small, i.e. a narrowing construction.  Three pieces of that construction are now proved, and none
of them gives the additivity.  The norm half of the product factorisation is
`norm_pgLp_prod_coordFactor` (multiplicative form `norm_pgLp_prod_coordFactor_pow`): it factors the
squared norm of a coordinate-disjoint product through the Gaussian constants of the factors.  It
applies only to *independent* factors, which is exactly what the equality would need and what the
narrowing factor is not.  What survives without independence is the Cauchy–Schwarz comparison
`norm_pgLp_mul_sq_le`: for arbitrary real-coefficient factors `q, R` — sharing coordinates or not
— `‖qR‖² ≤ ‖q²‖‖R²‖`, an inequality rather than a factorisation.  The narrowing estimate itself
is `norm_magPoly_zero_mul_bigP_le`: on the squeezed product state, if each of the nine derivative
coordinates carrying `B_{ia}` costs at most `s` times its own factor's weight, then
`‖B_{ia}ψ‖ ≤ 9√s‖ψ‖`.  Specialised to a vanishing column it gives
`exists_core_state_small_colour_magnetic`: for every `ε > 0` a nonzero core state has
`½Σ_{m : colour a₀}‖B_m x‖² ≤ ε‖x‖²`.

Two further statements sharpen what "small" means, and both stop short of additivity.
`norm_magPoly_zero_mul_bigP_mul_le` keeps the nine `a₀` factors and replaces the other ninety
coordinates by an *arbitrary* real-coefficient polynomial independent of them:
`‖B_{ia}(φR)‖ ≤ 9√s‖φR‖`, so the `a₀` magnetic addend of the split is bounded by
`(243/2)s‖x‖²` (`magForm_zero_bigP_mul_le`) uniformly in the remainder.  That is the coupling
between the two energies: by `quadForm_ymHamiltonian_eq_restForm_add` the total is the
remaining-colours form plus a controlled `a₀` addend.  What it does not give is the reverse
comparison needed for `ritzInf = sInf restForm`: the admissible remainders are polynomials
independent of the nine `a₀` coordinates, not the whole remaining-coordinate space, and no
statement identifies `sInf restForm` with the remainder states.  `norm_magPoly_zero_mul_le` drops
the product structure entirely: for any real-coefficient state,
`‖B_{ia}q‖² ≤ 81√3‖1‖‖q²‖`, a bound in the quartic norm `‖q²‖` rather than `‖q‖²` —
multiplication by a coordinate is unbounded on `L²`, so no bound linear in `‖q‖²` exists.
That boundary is a theorem, not only a remark: `not_uniform_norm_X_mul` gives, for every constant
`C`, a coordinate power with `‖X_c · X_c^k‖² > C‖X_c^k‖²`, and `norm_X_mul_pow_sq` computes the
ratio as `2k + 1`.  For a non-vanishing column the split that defines `magComm`
(`magPoly_eq_deriv_add`) extends the coupling: the narrowed derivative part is still bounded by
`243s‖φR‖²` and the quadratic part is carried explicitly,
`½Σ_i‖B_{ia}(φR)‖² ≤ 243s‖φR‖² + Σ_i‖[A,A]_{ia}(φR)‖²` (`magForm_colour_magnetic_le`).  The
quadratic summand multiplies the remaining field coordinates and cannot be narrowed away, so the
non-abelian coupling stops there — it is a bound, not a vanishing addend.

This is also why the equality does not follow from it.  A general core state is a finite *sum* of
products, `Σ_j φ_j R_j`, and the form of the sum carries the cross terms between different `j`,
which no pairing of one `φ` with the test state controls relative to `‖x‖²`.  The finite sum does
not escape the estimate: `magForm_zero_bigP_mul_finset_le` carries the coupling to a finite family
of remainders, `½Σ_i‖B_{ia}(φ Σ_j R_j)‖² ≤ (card S)·(243/2)s·Σ_j‖φ R_j‖²`, because the
single-product bound is uniform in the remainder.  What the cross terms cost is exactly the
cardinality — the factor `card S` does not improve as the summands are refined — so in general this
is still a bound and not the additivity the equality would need, and the reverse implication stays
open.  The one case where the cardinality drops out is orthogonality:
`magForm_zero_bigP_mul_finset_orthogonal_le` gives `½Σ_i‖B_{ia}(φ Σ_j R_j)‖² ≤ (243/2)s·Σ_j‖φ R_j‖²`
when the magnetic images of the summands are pairwise orthogonal in the Gaussian inner product
(`norm_sum_sq_of_pairwise_orthogonal` is the norm-additivity behind it), and for at least two
summands the constant `1` is strictly below the `card S` the general bound costs.  Orthogonality is
an extra hypothesis on the state, not a consequence of the split, so it sharpens the estimate
without supplying the missing reverse comparison.

For two summands the cross term is identified rather than bounded: `magForm_zero_bigP_mul_pair_eq`
writes the energy of `φ(R₁ + R₂)` as the two individual energies plus the real part of the summed
inner product `Σ_i ⟪B_{ia}φR₁, B_{ia}φR₂⟫`, so the `card S` factor is exactly the non-vanishing of
that term at `S = {1, 2}`.  It follows that orthogonality is sufficient and not necessary:
`magForm_zero_bigP_mul_pair_le_of_cross_nonpos` needs only a non-positive cross term for the
constant `1` in the two-summand energy, and `magForm_zero_bigP_mul_pair_le` carries the
single-product bound to that weaker hypothesis.  What the identity does not do is supply such a
pair: the sign belongs to the chosen remainders, and nothing in the split picks a pair whose
magnetic images have non-positive inner product, so the reverse comparison stays open for the same
reason as before.

The narrowing construction itself now has its symbol half, in
`ChapterYangMillsCoordinateReduction`: `narrowPoly a₀ t` is the substitution `X_c ↦ t · X_c` on the
nine derivative coordinates `narrowCoords a₀` and the identity on every other coordinate.
`narrowPoly_magPoly_of_column_zero` makes a vanishing colour's magnetic symbol exactly
`C t · B_{i a₀}`, so its square scales by `t²` — the factor the energy would need. The substitution
is otherwise inert on the form's symbol: `narrowPoly_magPoly_of_ne_column` leaves every other
colour's magnetic component unchanged term by term, `narrowPoly_idxA` fixes the `24` field
coordinates, and `pderiv_idxA_narrowPoly` says every derivative in a field coordinate commutes
with it, so all `24` momentum symbols see the narrowed state exactly as they see the original;
`narrowPoly_mul_magLin_of_column_zero` carries the factor to the multiplier form in which the
magnetic energy is written. What it does not touch is the measure: `pgLp` is a Gaussian-weighted
embedding and `narrowPoly` changes no measure, so no single factor relates
`‖pgLp (narrowPoly a₀ t p)‖` to `‖pgLp p‖` for a general `p` — the same obstruction
`dilOp_no_bounded_extension` records for the graded dilation. That obstruction is now quantitative
on the narrowed coordinates: `norm_pgLp_narrowPoly_X` computes
`‖pgLp (narrowPoly a₀ t (X c))‖ = ‖t‖·‖pgLp (X c)‖` for `c ∈ narrowCoords a₀`, and
`not_uniform_norm_narrowPoly` shows that every constant fails in both directions as `t` varies.

What that costs, and no more, is now a theorem. `NarrowingInterface` writes down the state-level
property the equality needs: every unit state of the truncation is replaced by a unit state of
the same truncation whose remaining-colours energy is no larger up to `ε` and whose colour-`a₀`
magnetic energy is at most `ε`. `ritzInf_eq_sInf_restForm_of_narrowing` proves
`ritzInf = sInf restForm` from it — the second direction is `restForm_sInf_le_ritzInf`, and the
first is the replacement state's `restForm + colourMagForm` split — so the open half of §7d is
the interface itself, not an inequality between the two bottoms. The interface is not vacuous:
`narrowingInterface_abelian` proves it in the abelian instance from the squeezed states of
`exists_core_state_small_energy`, normalised with the degree-`2` homogeneity of the two addends
(`restForm_smul`, `colourMagForm_smul`), and `ritzInf_eq_sInf_restForm_of_abelian` reads the
equality through it, agreeing with the direct calculation `restForm_sInf_eq_ritzInf_of_abelian`.
For `fabc ≠ 0` the interface stays open: its symbol half is the `narrowPoly` list above, and the
measure half is what the Gaussian weight still withholds — with the exact scaling above fixing
what a proof cannot do. The interface fixes the replacement state's norm at `1`, while the
substitution moves it by `‖t‖`; since both addends are homogeneous of degree `2`, rescaling the
substituted state back does not change their ratio. So the interface has to be met by *choosing*
the state, not by narrowing a given one — which is why the abelian proof works from the squeezed
states rather than from `narrowPoly`.

Note also that the remaining form still carries the `24` momenta — including `π_{j,a₀}`, which
does not commute with another colour's magnetic factor (`piOps_magOps_not_comm_singleStruct`) —
so this is not a reduction to a smaller set of colours.  The one case in which both bottoms are
known is the abelian one, where each is `0`: `restForm_sInf_eq_ritzInf_of_abelian` records that
equality.
-/

/-- The form of `H₁` with the colour-`a₀` magnetic squares deleted. -/
noncomputable def restForm {D : Submodule ℂ (L2d 99)} (Φ : CoreRep 99 D)
    (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) (a₀ : Fin 8) (x : D) : ℝ :=
  1 / 2 * (∑ m : Fin 24, ‖((piOps Φ m x : D) : L2d 99)‖ ^ 2)
    + 1 / 2 * ∑ m : Fin 24,
        if decodeColor m = a₀ then 0 else ‖((magOps Φ fabc m x : D) : L2d 99)‖ ^ 2

set_option maxHeartbeats 1000000 in
-- the `L²` coercions inside the two sums exceed the default budget
/-- **The exact split**: the Yang–Mills form is `restForm` plus the colour-`a₀` magnetic squares. -/
theorem quadForm_ymHamiltonian_eq_restForm_add {D : Submodule ℂ (L2d 99)}
    (Φ : CoreRep 99 D) (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) (a₀ : Fin 8) (x : D) :
    quadForm (ymHamiltonian Φ fabc) x
      = restForm Φ fabc a₀ x
        + 1 / 2 * ∑ m : Fin 24,
            if decodeColor m = a₀ then ‖((magOps Φ fabc m x : D) : L2d 99)‖ ^ 2 else 0 := by
  have hsplit : (∑ m : Fin 24,
        if decodeColor m = a₀ then 0 else ‖((magOps Φ fabc m x : D) : L2d 99)‖ ^ 2)
      + (∑ m : Fin 24,
        if decodeColor m = a₀ then ‖((magOps Φ fabc m x : D) : L2d 99)‖ ^ 2 else 0)
      = ∑ m : Fin 24, ‖((magOps Φ fabc m x : D) : L2d 99)‖ ^ 2 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    by_cases h : decodeColor m = a₀ <;> simp [h]
  rw [ymHamiltonian_quadForm, restForm, ← hsplit]
  ring

/-- The remaining form is non-negative. -/
theorem restForm_nonneg {D : Submodule ℂ (L2d 99)} (Φ : CoreRep 99 D)
    (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) (a₀ : Fin 8) (x : D) :
    0 ≤ restForm Φ fabc a₀ x := by
  refine add_nonneg (by positivity) (mul_nonneg (by norm_num) ?_)
  refine Finset.sum_nonneg fun m _ => ?_
  by_cases h : decodeColor m = a₀ <;> simp [h]

/-- **The a₀ squares can only raise the form.** -/
theorem restForm_le_quadForm {D : Submodule ℂ (L2d 99)} (Φ : CoreRep 99 D)
    (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) (a₀ : Fin 8) (x : D) :
    restForm Φ fabc a₀ x ≤ quadForm (ymHamiltonian Φ fabc) x := by
  have hb : (∑ m : Fin 24,
        if decodeColor m = a₀ then 0 else ‖((magOps Φ fabc m x : D) : L2d 99)‖ ^ 2)
      ≤ ∑ m : Fin 24, ‖((magOps Φ fabc m x : D) : L2d 99)‖ ^ 2 := by
    refine Finset.sum_le_sum fun m _ => ?_
    by_cases hm : decodeColor m = a₀ <;> simp [hm]
  have hπ : (0 : ℝ) ≤ ∑ m : Fin 24, ‖((piOps Φ m x : D) : L2d 99)‖ ^ 2 :=
    Finset.sum_nonneg fun m _ => by positivity
  rw [ymHamiltonian_quadForm, restForm]
  linarith

/-- **A positive bottom for the remaining form gives the one-particle form gap.** -/
theorem ymHamiltonian_quadForm_ge_of_restForm {D : Submodule ℂ (L2d 99)} (Φ : CoreRep 99 D)
    (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) (a₀ : Fin 8) {μ : ℝ}
    (hrest : ∀ x : D, μ * ‖(x : L2d 99)‖ ^ 2 ≤ restForm Φ fabc a₀ x) (x : D) :
    μ * ‖(x : L2d 99)‖ ^ 2 ≤ quadForm (ymHamiltonian Φ fabc) x :=
  (hrest x).trans (restForm_le_quadForm Φ fabc a₀ x)

/-- The set of normalised `restForm` values is bounded below. -/
theorem restSet_bddBelow {D : Submodule ℂ (L2d 99)} (Φ : CoreRep 99 D)
    (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) (a₀ : Fin 8) (V : Submodule ℂ (L2d 99)) :
    BddBelow {t : ℝ | ∃ x : D, (x : L2d 99) ∈ V ∧ ‖(x : L2d 99)‖ = 1 ∧
      t = restForm Φ fabc a₀ x} :=
  ⟨0, by rintro t ⟨x, _, _, rfl⟩; exact restForm_nonneg Φ fabc a₀ x⟩

/-- **The bottom of the remaining-colours form is at most the Ritz bottom of `H₁`.**  This is the
only inequality the tensor factorisation gives; the equality is §7d's open half. -/
theorem restForm_sInf_le_ritzInf {D : Submodule ℂ (L2d 99)} (Φ : CoreRep 99 D)
    (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) (a₀ : Fin 8) (V : Submodule ℂ (L2d 99))
    (hV : (ritzSet (ymHamiltonian Φ fabc) V).Nonempty) :
    sInf {t : ℝ | ∃ x : D, (x : L2d 99) ∈ V ∧ ‖(x : L2d 99)‖ = 1 ∧
        t = restForm Φ fabc a₀ x} ≤ ritzInf (ymHamiltonian Φ fabc) V := by
  refine le_csInf hV ?_
  rintro t ⟨x, hxV, hx1, rfl⟩
  exact (csInf_le (restSet_bddBelow Φ fabc a₀ V) ⟨x, hxV, hx1, rfl⟩).trans
    (restForm_le_quadForm Φ fabc a₀ x)


/-! ### The narrowing interface: the equality as a sufficient condition

§7d says the equality needs a narrowing construction without saying what statement about states
would supply it.  The two theorems below make that statement a named proposition and prove that
it implies the equality, so the open half of §7d is exactly this proposition and nothing else.

The proposition is weaker than "every state is a product": it asks only that each *unit* state be
replaced by a unit state with the same truncation membership, an energy that is no larger up to
`ε`, and a colour-`a₀` magnetic energy at most `ε`.  Nothing about `pgLp` norms, products or
`narrowPoly` appears in it — those are the instruments of a proof of the interface, not the
interface itself. -/

/-- The colour-`a₀` magnetic addend of the Yang–Mills form: the part the split
`quadForm_ymHamiltonian_eq_restForm_add` removes. -/
noncomputable def colourMagForm {D : Submodule ℂ (L2d 99)} (Φ : CoreRep 99 D)
    (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) (a₀ : Fin 8) (x : D) : ℝ :=
  1 / 2 * ∑ m : Fin 24,
    if decodeColor m = a₀ then ‖((magOps Φ fabc m x : D) : L2d 99)‖ ^ 2 else 0

/-- The split of the Yang–Mills form in terms of the two named addends. -/
theorem quadForm_eq_restForm_add_colourMag {D : Submodule ℂ (L2d 99)} (Φ : CoreRep 99 D)
    (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) (a₀ : Fin 8) (x : D) :
    quadForm (ymHamiltonian Φ fabc) x
      = restForm Φ fabc a₀ x + colourMagForm Φ fabc a₀ x :=
  quadForm_ymHamiltonian_eq_restForm_add Φ fabc a₀ x

/-- The colour-`a₀` magnetic addend is non-negative. -/
theorem colourMagForm_nonneg {D : Submodule ℂ (L2d 99)} (Φ : CoreRep 99 D)
    (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) (a₀ : Fin 8) (x : D) :
    0 ≤ colourMagForm Φ fabc a₀ x := by
  refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun m _ => ?_)
  by_cases h : decodeColor m = a₀ <;> simp [h]

set_option maxHeartbeats 1200000 in
-- the two `Fin 24` sums and the `L²` coercions exceed the default heartbeat budget
/-- The remaining-colours form is homogeneous of degree `2` under scaling. -/
theorem restForm_smul {D : Submodule ℂ (L2d 99)} (Φ : CoreRep 99 D)
    (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) (a₀ : Fin 8) (c : ℂ) (x : D) :
    restForm Φ fabc a₀ (c • x) = ‖c‖ ^ 2 * restForm Φ fabc a₀ x := by
  unfold restForm
  have h1 : (∑ m, ‖((piOps Φ m (c • x) : D) : L2d 99)‖ ^ 2)
      = ‖c‖ ^ 2 * ∑ m, ‖((piOps Φ m x : D) : L2d 99)‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [map_smul, Submodule.coe_smul, norm_smul, mul_pow]
  have h2 : (∑ m, if decodeColor m = a₀ then 0 else
        ‖((magOps Φ fabc m (c • x) : D) : L2d 99)‖ ^ 2)
      = ‖c‖ ^ 2 * ∑ m, (if decodeColor m = a₀ then 0 else
        ‖((magOps Φ fabc m x : D) : L2d 99)‖ ^ 2) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    by_cases hm : decodeColor m = a₀ <;>
      simp [hm, map_smul, norm_smul, mul_pow]
  rw [h1, h2]
  ring

set_option maxHeartbeats 1200000 in
-- the `Fin 24` sum and the `L²` coercions exceed the default heartbeat budget
/-- The colour-`a₀` magnetic addend is homogeneous of degree `2` under scaling. -/
theorem colourMagForm_smul {D : Submodule ℂ (L2d 99)} (Φ : CoreRep 99 D)
    (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) (a₀ : Fin 8) (c : ℂ) (x : D) :
    colourMagForm Φ fabc a₀ (c • x) = ‖c‖ ^ 2 * colourMagForm Φ fabc a₀ x := by
  unfold colourMagForm
  have h2 : (∑ m, if decodeColor m = a₀ then
        ‖((magOps Φ fabc m (c • x) : D) : L2d 99)‖ ^ 2 else 0)
      = ‖c‖ ^ 2 * ∑ m, (if decodeColor m = a₀ then
        ‖((magOps Φ fabc m x : D) : L2d 99)‖ ^ 2 else 0) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    by_cases hm : decodeColor m = a₀ <;>
      simp [hm, map_smul, norm_smul, mul_pow]
  rw [h2]
  ring

/-- **The narrowing interface**: every unit state of the truncation can be replaced by a unit
state of the same truncation whose remaining-colours energy is no larger up to `ε` and whose
colour-`a₀` magnetic energy is at most `ε`.  This is the precise statement §7d's prose was
asking for; it is not proved for `fabc ≠ 0`, and its symbol-side ingredient is
`ChapterYangMillsCoordinateReduction`'s `narrowPoly`. -/
def NarrowingInterface {D : Submodule ℂ (L2d 99)} (Φ : CoreRep 99 D)
    (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) (a₀ : Fin 8) (V : Submodule ℂ (L2d 99)) : Prop :=
  ∀ x : D, (x : L2d 99) ∈ V → ‖(x : L2d 99)‖ = 1 → ∀ ε : ℝ, 0 < ε →
    ∃ y : D, (y : L2d 99) ∈ V ∧ ‖(y : L2d 99)‖ = 1 ∧
      restForm Φ fabc a₀ y ≤ restForm Φ fabc a₀ x + ε ∧
      colourMagForm Φ fabc a₀ y ≤ ε

/-- The values of `restForm` on the unit sphere of the truncation, as a set. -/
def restSet {D : Submodule ℂ (L2d 99)} (Φ : CoreRep 99 D)
    (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) (a₀ : Fin 8) (V : Submodule ℂ (L2d 99)) : Set ℝ :=
  {t : ℝ | ∃ x : D, (x : L2d 99) ∈ V ∧ ‖(x : L2d 99)‖ = 1 ∧
    t = restForm Φ fabc a₀ x}

theorem restSet_nonempty_of_ritzSet_nonempty {D : Submodule ℂ (L2d 99)} (Φ : CoreRep 99 D)
    (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) (a₀ : Fin 8) {V : Submodule ℂ (L2d 99)}
    (hV : (ritzSet (ymHamiltonian Φ fabc) V).Nonempty) : (restSet Φ fabc a₀ V).Nonempty := by
  obtain ⟨t, x, hxV, hx1, -⟩ := hV
  exact ⟨restForm Φ fabc a₀ x, x, hxV, hx1, rfl⟩

/-- **The narrowing interface bounds the Ritz bottom by the remaining-colours bottom.**  Under
the interface, each remaining-colours value `t` is at least `ritzInf - 2ε` for every `ε`, because
the replacement state's total energy is `restForm + colourMagForm`. -/
theorem ritzInf_le_sInf_restForm_of_narrowing {D : Submodule ℂ (L2d 99)} (Φ : CoreRep 99 D)
    (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) (a₀ : Fin 8) (V : Submodule ℂ (L2d 99))
    (hN : NarrowingInterface Φ fabc a₀ V)
    (hV : (ritzSet (ymHamiltonian Φ fabc) V).Nonempty) :
    ritzInf (ymHamiltonian Φ fabc) V ≤ sInf (restSet Φ fabc a₀ V) := by
  refine le_csInf (restSet_nonempty_of_ritzSet_nonempty Φ fabc a₀ hV) ?_
  rintro t ⟨x, hxV, hx1, rfl⟩
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨y, hyV, hy1, hrest, hcol⟩ := hN x hxV hx1 (ε / 2) (by linarith)
  have hle : ritzInf (ymHamiltonian Φ fabc) V ≤ quadForm (ymHamiltonian Φ fabc) y :=
    csInf_le (ritzSet_bddBelow _ (ymHamiltonian_quadForm_nonneg Φ fabc) V)
      ⟨y, hyV, hy1, rfl⟩
  calc ritzInf (ymHamiltonian Φ fabc) V
      ≤ quadForm (ymHamiltonian Φ fabc) y := hle
    _ = restForm Φ fabc a₀ y + colourMagForm Φ fabc a₀ y :=
        quadForm_eq_restForm_add_colourMag Φ fabc a₀ y
    _ ≤ (restForm Φ fabc a₀ x + ε / 2) + ε / 2 := add_le_add hrest hcol
    _ = restForm Φ fabc a₀ x + ε := by ring

/-- **The equality of bottoms follows from the narrowing interface.**  Together with
`restForm_sInf_le_ritzInf`, the interface gives both directions: `ritzInf = sInf restForm`.  The
open input of §7d is therefore the interface itself, not a missing inequality between the two
bottoms. -/
theorem ritzInf_eq_sInf_restForm_of_narrowing {D : Submodule ℂ (L2d 99)} (Φ : CoreRep 99 D)
    (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) (a₀ : Fin 8) (V : Submodule ℂ (L2d 99))
    (hN : NarrowingInterface Φ fabc a₀ V)
    (hV : (ritzSet (ymHamiltonian Φ fabc) V).Nonempty) :
    ritzInf (ymHamiltonian Φ fabc) V = sInf (restSet Φ fabc a₀ V) := by
  refine le_antisymm (ritzInf_le_sInf_restForm_of_narrowing Φ fabc a₀ V hN hV) ?_
  refine restForm_sInf_le_ritzInf Φ fabc a₀ V hV

/-- **The equality of bottoms in the abelian instance.**  For `fabc = 0` the whole form has bottom
`0` (`ym_abelian_ritzInf_eq_zero`) while the remaining-colour form is non-negative, so
`restForm_sInf_le_ritzInf` is sharp there: `sInf restForm = 0 = ritzInf`.  This is the only case
in the development where both bottoms are known, and it says nothing about `fabc ≠ 0` — the
non-abelian equality stays open. -/
theorem restForm_sInf_eq_ritzInf_of_abelian (e : ℕ ≃ (Fin 99 →₀ ℕ)) (a₀ : Fin 8) :
    sInf {t : ℝ | ∃ x : finiteModeDomain (coreBasis e),
        (x : L2d 99) ∈ finiteModeDomain (coreBasis e) ∧ ‖(x : L2d 99)‖ = 1 ∧
        t = restForm (coreRepBasis e) (fun _ _ _ => (0 : ℝ)) a₀ x} = 0 := by
  have hmem : coreBasis e 0 ∈ finiteModeDomain (coreBasis e) :=
    Submodule.subset_span ⟨0, rfl⟩
  have hx1 : ‖(coreBasis e 0 : L2d 99)‖ = 1 := (coreBasis e).orthonormal.1 0
  have hne : (ritzSet (ymHamiltonian (coreRepBasis e) (fun _ _ _ => (0 : ℝ)))
      (finiteModeDomain (coreBasis e))).Nonempty :=
    ⟨quadForm (ymHamiltonian (coreRepBasis e) (fun _ _ _ => (0 : ℝ)))
        ⟨coreBasis e 0, hmem⟩,
      ⟨⟨coreBasis e 0, hmem⟩, hmem, hx1, rfl⟩⟩
  have hSne : ({t : ℝ | ∃ x : finiteModeDomain (coreBasis e),
      (x : L2d 99) ∈ finiteModeDomain (coreBasis e) ∧ ‖(x : L2d 99)‖ = 1 ∧
      t = restForm (coreRepBasis e) (fun _ _ _ => (0 : ℝ)) a₀ x}).Nonempty :=
    ⟨restForm (coreRepBasis e) (fun _ _ _ => (0 : ℝ)) a₀ ⟨coreBasis e 0, hmem⟩,
      ⟨coreBasis e 0, hmem⟩, hmem, hx1, rfl⟩
  refine le_antisymm ?_ (le_csInf hSne ?_)
  · have h := restForm_sInf_le_ritzInf (Φ := coreRepBasis e) (fabc := fun _ _ _ => (0 : ℝ))
      a₀ (V := finiteModeDomain (coreBasis e)) hne
    rwa [ym_abelian_ritzInf_eq_zero e] at h
  · rintro t ⟨x, -, -, rfl⟩
    exact restForm_nonneg (coreRepBasis e) (fun _ _ _ => (0 : ℝ)) a₀ x

set_option maxHeartbeats 1200000 in
-- the two `Fin 24` sums and the `L²` coercions exceed the default heartbeat budget
/-- **The narrowing interface is satisfiable**: it holds in the abelian instance, so
`ritzInf_eq_sInf_restForm_of_narrowing` is not vacuous there.  The replacement state is the
abelian squeezed state `exists_core_state_small_energy` supplies, normalised; the two energies
are homogeneous of degree `2` (`restForm_smul`, `colourMagForm_smul`), so the normalisation
costs only the factor `‖z‖⁻²` that the small-energy inequality already scales. -/
theorem narrowingInterface_abelian (e : ℕ ≃ (Fin 99 →₀ ℕ)) (a₀ : Fin 8) :
    NarrowingInterface (coreRepBasis e) (fun _ _ _ => (0 : ℝ)) a₀
      (finiteModeDomain (coreBasis e)) := by
  intro x _hxV _hx1 ε hε
  obtain ⟨z, hz0, hz⟩ :=
    BookProof.YangMillsAbelianNoGap.exists_core_state_small_energy e (ε := ε / 4)
      (by linarith)
  have hmpos : 0 < ‖(z : L2d 99)‖ := norm_pos_iff.mpr hz0
  have hc : ‖(((‖(z : L2d 99)‖ : ℂ))⁻¹ : ℂ)‖ = (‖(z : L2d 99)‖)⁻¹ := by
    rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hmpos]
  have hcoef : ‖(((‖(z : L2d 99)‖ : ℂ))⁻¹ : ℂ)‖ ^ 2 = ((‖(z : L2d 99)‖) ^ 2)⁻¹ := by
    rw [hc, inv_pow]
  refine ⟨(((‖(z : L2d 99)‖ : ℂ))⁻¹) • z,
    (finiteModeDomain (coreBasis e)).smul_mem _ z.2, ?_, ?_, ?_⟩
  · rw [Submodule.coe_smul, norm_smul, hc, inv_mul_cancel₀ (ne_of_gt hmpos)]
  · have hrest_z : restForm (coreRepBasis e) (fun _ _ _ => (0 : ℝ)) a₀ z
        ≤ quadForm (ymHamiltonian (coreRepBasis e) (fun _ _ _ => (0 : ℝ))) z :=
      restForm_le_quadForm _ _ a₀ z
    have hstep : ((‖(z : L2d 99)‖) ^ 2)⁻¹
          * restForm (coreRepBasis e) (fun _ _ _ => (0 : ℝ)) a₀ z
        ≤ ((‖(z : L2d 99)‖) ^ 2)⁻¹
            * ((ε / 4) * ‖(z : L2d 99)‖ ^ 2) :=
      mul_le_mul_of_nonneg_left (hrest_z.trans hz) (by positivity)
    have hval : ((‖(z : L2d 99)‖) ^ 2)⁻¹ * ((ε / 4) * ‖(z : L2d 99)‖ ^ 2) = ε / 4 := by
      field_simp
    have hx_nonneg : 0 ≤ restForm (coreRepBasis e) (fun _ _ _ => (0 : ℝ)) a₀ x :=
      restForm_nonneg _ _ a₀ x
    rw [restForm_smul, hcoef]
    linarith
  · have hcol_z : colourMagForm (coreRepBasis e) (fun _ _ _ => (0 : ℝ)) a₀ z
        ≤ quadForm (ymHamiltonian (coreRepBasis e) (fun _ _ _ => (0 : ℝ))) z := by
      have hq := quadForm_eq_restForm_add_colourMag (coreRepBasis e)
        (fun _ _ _ => (0 : ℝ)) a₀ z
      have hr := restForm_nonneg (coreRepBasis e) (fun _ _ _ => (0 : ℝ)) a₀ z
      linarith
    have hstep : ((‖(z : L2d 99)‖) ^ 2)⁻¹
          * colourMagForm (coreRepBasis e) (fun _ _ _ => (0 : ℝ)) a₀ z
        ≤ ((‖(z : L2d 99)‖) ^ 2)⁻¹
            * ((ε / 4) * ‖(z : L2d 99)‖ ^ 2) :=
      mul_le_mul_of_nonneg_left (hcol_z.trans hz) (by positivity)
    have hval : ((‖(z : L2d 99)‖) ^ 2)⁻¹ * ((ε / 4) * ‖(z : L2d 99)‖ ^ 2) = ε / 4 := by
      field_simp
    rw [colourMagForm_smul, hcoef]
    linarith

/-- The abelian equality read through the interface.  `restForm_sInf_eq_ritzInf_of_abelian`
records the same value by the direct calculation, so this is a consistency check on the interface
rather than a new case: it is the abelian instance of the reduction the two theorems above make. -/
theorem ritzInf_eq_sInf_restForm_of_abelian (e : ℕ ≃ (Fin 99 →₀ ℕ)) (a₀ : Fin 8) :
    ritzInf (ymHamiltonian (coreRepBasis e) (fun _ _ _ => (0 : ℝ)))
        (finiteModeDomain (coreBasis e))
      = sInf (restSet (coreRepBasis e) (fun _ _ _ => (0 : ℝ)) a₀
          (finiteModeDomain (coreBasis e))) := by
  have hmem : coreBasis e 0 ∈ finiteModeDomain (coreBasis e) :=
    Submodule.subset_span ⟨0, rfl⟩
  refine ritzInf_eq_sInf_restForm_of_narrowing _ _ a₀ _
    (narrowingInterface_abelian e a₀) ?_
  exact ⟨quadForm (ymHamiltonian (coreRepBasis e) (fun _ _ _ => (0 : ℝ)))
      ⟨coreBasis e 0, hmem⟩,
    ⟨coreBasis e 0, hmem⟩, hmem, (coreBasis e).orthonormal.1 0, rfl⟩

section ColourCoupling

open BookProof.YangMillsAbelianNoGap BookProof.SqueezedGaussStates
  BookProof.GaussCoordCombo MvPolynomial

set_option maxHeartbeats 2000000 in
-- The per-component split is squared and summed three times, exceeding the default budget.
/-- **The coupling bound for a non-vanishing colour column.**  With the commutator term present,
`B_{ia} = ∂B_{ia} + [A,A]_{ia}` (`magPoly_eq_deriv_add`), so the narrowed derivative part is
bounded exactly as in the abelian column and the quadratic part is carried along explicitly:

`½ Σ_i ‖B_{ia}(φR)‖² ≤ 243 s ‖φR‖² + Σ_i ‖[A,A]_{ia}(φR)‖²`.

The second summand cannot be made small by narrowing — `[A,A]_{ia}` multiplies the remaining field
coordinates — so this is where the non-abelian coupling stops: the quadratic term is bounded, not
negligible.  The vanishing column is the case in which it is zero (`magComm_zero`). -/
theorem magForm_colour_magnetic_le (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) (a : Fin 8)
    (vf : Fin 99 → ℝ) (Mf : Fin 99 → ℕ) {s : ℝ} (hs : 0 ≤ s)
    (hX : ∀ j k : Fin 3,
      coordComboSum (opCoef 1 0 (vf (idxD j k a)) (Mf (idxD j k a))) 1 (Mf (idxD j k a))
        ≤ s * facS vf Mf (idxD j k a))
    {R : MvPolynomial (Fin 99) ℂ} (hReal : RealCoeff R)
    (hR : ∀ j k : Fin 3, pderiv (idxD j k a) R = 0) :
    1 / 2 * (∑ i : Fin 3, ‖pgLp (magPoly fabc i a * (bigP vf Mf * R))‖ ^ 2)
      ≤ 243 * s * ‖pgLp (bigP vf Mf * R)‖ ^ 2
        + ∑ i : Fin 3, ‖pgLp (magComm fabc i a * (bigP vf Mf * R))‖ ^ 2 := by
  have hpgadd : ∀ x y : MvPolynomial (Fin 99) ℂ, pgLp (x + y) = pgLp x + pgLp y := by
    intro x y
    rw [← pgMap_apply, ← pgMap_apply, ← pgMap_apply, map_add]
  have hterm : ∀ i : Fin 3,
      ‖pgLp (magPoly fabc i a * (bigP vf Mf * R))‖ ^ 2
        ≤ 2 * (81 * s * ‖pgLp (bigP vf Mf * R)‖ ^ 2)
          + 2 * ‖pgLp (magComm fabc i a * (bigP vf Mf * R))‖ ^ 2 := by
    intro i
    have hderiv : magDeriv i a = magPoly (fun _ _ _ => (0 : ℝ)) i a := by
      rw [magPoly_eq_deriv_add, magComm_zero, add_zero]
    have hL := norm_magPoly_zero_mul_bigP_mul_le (vf := vf) (Mf := Mf) i a hs hX hReal hR
    have hL2 : ‖pgLp (magDeriv i a * (bigP vf Mf * R))‖ ^ 2
        ≤ 81 * s * ‖pgLp (bigP vf Mf * R)‖ ^ 2 := by
      rw [hderiv]
      have hsq := pow_le_pow_left₀ (norm_nonneg _) hL 2
      calc ‖pgLp (magPoly (fun _ _ _ => (0 : ℝ)) i a * (bigP vf Mf * R))‖ ^ 2
          ≤ (9 * (Real.sqrt s * ‖pgLp (bigP vf Mf * R)‖)) ^ 2 := hsq
        _ = 81 * s * ‖pgLp (bigP vf Mf * R)‖ ^ 2 := by
            rw [mul_pow, mul_pow, Real.sq_sqrt hs]
            ring
    have hb : pgLp (magPoly fabc i a * (bigP vf Mf * R))
        = pgLp (magDeriv i a * (bigP vf Mf * R))
          + pgLp (magComm fabc i a * (bigP vf Mf * R)) := by
      rw [magPoly_eq_deriv_add, add_mul, hpgadd]
    have hsum : ‖pgLp (magPoly fabc i a * (bigP vf Mf * R))‖
        ≤ ‖pgLp (magDeriv i a * (bigP vf Mf * R))‖
          + ‖pgLp (magComm fabc i a * (bigP vf Mf * R))‖ := by
      rw [hb]
      exact norm_add_le _ _
    have hsq : ‖pgLp (magPoly fabc i a * (bigP vf Mf * R))‖ ^ 2
        ≤ (‖pgLp (magDeriv i a * (bigP vf Mf * R))‖
            + ‖pgLp (magComm fabc i a * (bigP vf Mf * R))‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hsum 2
    nlinarith [hsq, hL2, sq_nonneg
      (‖pgLp (magDeriv i a * (bigP vf Mf * R))‖
        - ‖pgLp (magComm fabc i a * (bigP vf Mf * R))‖)]
  calc 1 / 2 * (∑ i : Fin 3, ‖pgLp (magPoly fabc i a * (bigP vf Mf * R))‖ ^ 2)
      ≤ 1 / 2 * (∑ i : Fin 3, (2 * (81 * s * ‖pgLp (bigP vf Mf * R)‖ ^ 2)
          + 2 * ‖pgLp (magComm fabc i a * (bigP vf Mf * R))‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hterm i) (by norm_num)
    _ = 243 * s * ‖pgLp (bigP vf Mf * R)‖ ^ 2
        + ∑ i : Fin 3, ‖pgLp (magComm fabc i a * (bigP vf Mf * R))‖ ^ 2 := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          ← Finset.mul_sum]
        simp only [nsmul_eq_mul]
        ring

end ColourCoupling

/-! ### The sector's own bottom is `0`

The withdrawn 2026-12-10b sentence had a true first half: the `a₀` sector — the three momenta
and the three magnetic squares of that colour — has bottom `0` on the core.  For a vanishing
column the sector's magnetic part is the pure curl (`magOps_eq_magDerivOps_of_column_zero`),
the same operator the abelian Hamiltonian carries (`magOps_zero_eq_magDerivOps`), so the sector
form is a summand of the abelian form (`sectorForm_le_quadForm_abelian`), and the abelian
squeezed states of `BookProof.YangMillsAbelianNoGap` drive the sector energy below every `ε`
(`exists_core_state_small_sector`); the magnetic half alone is
`exists_core_state_small_colour_magnetic`.

What this does *not* give is additivity: those states are cheap in the sector and unconstrained
in the remaining coordinates, and pairing them with an arbitrary state of the remaining
coordinates needs a product comparison that neither the coordinate-disjoint factorisation nor its
Cauchy–Schwarz extension provides (after the pairing both factors live on the same coordinates).
So the sector's own bottom being `0` still does not produce the equality of §7d. -/

/-- The `a₀` **sector** of the form: the coloured momenta and magnetic squares only. -/
noncomputable def sectorForm {D : Submodule ℂ (L2d 99)} (Φ : CoreRep 99 D)
    (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) (a₀ : Fin 8) (x : D) : ℝ :=
  1 / 2 * (∑ m : Fin 24, if decodeColor m = a₀ then ‖((piOps Φ m x : D) : L2d 99)‖ ^ 2 else 0)
    + 1 / 2 * ∑ m : Fin 24,
        if decodeColor m = a₀ then ‖((magOps Φ fabc m x : D) : L2d 99)‖ ^ 2 else 0

/-- A vanishing colour column kills the bilinear half of that colour's field strength. -/
theorem magBilin_eq_zero_of_column_zero (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) (a₀ : Fin 8)
    (h : ∀ b c, fabc a₀ b c = 0) (j k : Fin 3) : magBilin fabc j k a₀ = 0 := by
  rw [magBilin]
  refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun c _ => ?_
  rw [h b c, Complex.ofReal_zero, zero_smul]

/-- A vanishing colour column kills the commutator half of that colour's field strength. -/
theorem magComm_eq_zero_of_column_zero (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) (a₀ : Fin 8)
    (h : ∀ b c, fabc a₀ b c = 0) (i : Fin 3) : magComm fabc i a₀ = 0 := by
  rw [magComm]
  exact Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun k _ => by
    rw [magBilin_eq_zero_of_column_zero fabc a₀ h j k, smul_zero]

/-- A vanishing column makes the magnetic polynomial the pure curl. -/
theorem magPoly_eq_magDeriv_of_column_zero (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) (a₀ : Fin 8)
    (h : ∀ b c, fabc a₀ b c = 0) (i : Fin 3) : magPoly fabc i a₀ = magDeriv i a₀ := by
  rw [magPoly_eq_deriv_add, magComm_eq_zero_of_column_zero fabc a₀ h i, add_zero]

/-- **The vanishing colour's magnetic factor is the pure curl**, the same operator as in the
abelian Hamiltonian. -/
theorem magOps_eq_magDerivOps_of_column_zero {D : Submodule ℂ (L2d 99)} (Φ : CoreRep 99 D)
    (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) (a₀ : Fin 8) (h : ∀ b c, fabc a₀ b c = 0)
    (m : Fin 24) (hm : decodeColor m = a₀) : magOps Φ fabc m = magDerivOps Φ m := by
  unfold magOps magDerivOps
  rw [show magPoly fabc (decodeSpace m) (decodeColor m) = magDeriv (decodeSpace m) (decodeColor m)
    from by
      rw [hm]
      exact magPoly_eq_magDeriv_of_column_zero fabc a₀ h (decodeSpace m)]

/-- In the abelian Hamiltonian every magnetic factor is the pure curl. -/
theorem magOps_zero_eq_magDerivOps {D : Submodule ℂ (L2d 99)} (Φ : CoreRep 99 D) (m : Fin 24) :
    magOps Φ (fun _ _ _ => (0 : ℝ)) m = magDerivOps Φ m := by
  unfold magOps magDerivOps
  rw [magPoly_eq_deriv_add, magComm_zero, add_zero]

set_option maxHeartbeats 1000000 in
-- the `L²` coercions inside the sector sums exceed the default budget
/-- The sector form is non-negative. -/
theorem sectorForm_nonneg {D : Submodule ℂ (L2d 99)} (Φ : CoreRep 99 D)
    (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) (a₀ : Fin 8) (x : D) :
    0 ≤ sectorForm Φ fabc a₀ x := by
  refine add_nonneg (mul_nonneg (by norm_num) ?_) (mul_nonneg (by norm_num) ?_)
  · refine Finset.sum_nonneg fun m _ => ?_
    by_cases h : decodeColor m = a₀ <;> simp [h]
  · refine Finset.sum_nonneg fun m _ => ?_
    by_cases h : decodeColor m = a₀ <;> simp [h]

set_option maxHeartbeats 1000000 in
-- the `L²` coercions inside the sector sums exceed the default budget
/-- **The sector is a summand of the abelian form**: its momenta are three of the `24`, and its
magnetic squares are the pure-curl operators the abelian Hamiltonian carries for every colour. -/
theorem sectorForm_le_quadForm_abelian {D : Submodule ℂ (L2d 99)} (Φ : CoreRep 99 D)
    (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) (a₀ : Fin 8) (hcol : ∀ b c, fabc a₀ b c = 0)
    (x : D) :
    sectorForm Φ fabc a₀ x ≤ quadForm (ymHamiltonian Φ (fun _ _ _ => (0 : ℝ))) x := by
  have hπ : (∑ m : Fin 24,
        if decodeColor m = a₀ then ‖((piOps Φ m x : D) : L2d 99)‖ ^ 2 else 0)
      ≤ ∑ m : Fin 24, ‖((piOps Φ m x : D) : L2d 99)‖ ^ 2 := by
    refine Finset.sum_le_sum fun m _ => ?_
    by_cases hm : decodeColor m = a₀ <;> simp [hm]
  have hB : (∑ m : Fin 24,
        if decodeColor m = a₀ then ‖((magOps Φ fabc m x : D) : L2d 99)‖ ^ 2 else 0)
      ≤ ∑ m : Fin 24, ‖((magOps Φ (fun _ _ _ => (0 : ℝ)) m x : D) : L2d 99)‖ ^ 2 := by
    refine Finset.sum_le_sum fun m _ => ?_
    by_cases hm : decodeColor m = a₀
    · rw [if_pos hm, magOps_eq_magDerivOps_of_column_zero Φ fabc a₀ hcol m hm,
        magOps_zero_eq_magDerivOps Φ m]
    · simp [hm]
  rw [sectorForm, ymHamiltonian_quadForm]
  linarith [hπ, hB]

set_option maxHeartbeats 1000000 in
-- the `L²` coercions inside the sector sums exceed the default budget
/-- **The `a₀` sector has bottom `0` on the core**: for every `ε > 0` there is a nonzero core
state whose sector energy is at most `ε‖x‖²`.  The state comes from the abelian theorem, where
the sector is a summand of the whole form. -/
theorem exists_core_state_small_sector (e : ℕ ≃ (Fin 99 →₀ ℕ))
    (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) (a₀ : Fin 8) (hcol : ∀ b c, fabc a₀ b c = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ x : finiteModeDomain (coreBasis e), ((x : L2d 99) ≠ 0) ∧
      sectorForm (coreRepBasis e) fabc a₀ x ≤ ε * ‖(x : L2d 99)‖ ^ 2 := by
  obtain ⟨x, hx0, hxle⟩ := BookProof.YangMillsAbelianNoGap.exists_core_state_small_energy e hε
  exact ⟨x, hx0,
    (sectorForm_le_quadForm_abelian (coreRepBasis e) fabc a₀ hcol x).trans hxle⟩


set_option maxHeartbeats 1000000 in
-- the `L²` coercions inside the colour-`a₀` sum exceed the default heartbeat budget
/-- **The narrowing estimate for the colour-`a₀` magnetic form.**  The squeezed states that drive
the abelian energy to `0` also drive the colour-`a₀` magnetic squares to `0`: for a vanishing
column those squares are the pure curls the abelian Hamiltonian carries for every colour, so their
total is at most the abelian form.  For every `ε > 0` there is a nonzero core state with
`½ Σ_{m : colour a₀} ‖B_m x‖² ≤ ε‖x‖²`.  This isolates the magnetic half of `sectorForm`'s bottom;
it still does not add the energy of the remaining colours (see §7d). -/
theorem exists_core_state_small_colour_magnetic (e : ℕ ≃ (Fin 99 →₀ ℕ))
    (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) (a₀ : Fin 8) (hcol : ∀ b c, fabc a₀ b c = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ x : finiteModeDomain (coreBasis e), ((x : L2d 99) ≠ 0) ∧
      1 / 2 * (∑ m : Fin 24,
        if decodeColor m = a₀ then
          ‖((magOps (coreRepBasis e) fabc m x : finiteModeDomain (coreBasis e)) : L2d 99)‖ ^ 2
        else 0)
        ≤ ε * ‖(x : L2d 99)‖ ^ 2 := by
  obtain ⟨x, hx0, hxle⟩ := BookProof.YangMillsAbelianNoGap.exists_core_state_small_energy e hε
  refine ⟨x, hx0, ?_⟩
  have hB : (∑ m : Fin 24,
        if decodeColor m = a₀ then
          ‖((magOps (coreRepBasis e) fabc m x : finiteModeDomain (coreBasis e)) : L2d 99)‖ ^ 2
        else 0)
      ≤ ∑ m : Fin 24,
        ‖((magOps (coreRepBasis e) (fun _ _ _ => (0 : ℝ)) m x :
          finiteModeDomain (coreBasis e)) : L2d 99)‖ ^ 2 := by
    refine Finset.sum_le_sum fun m _ => ?_
    by_cases hm : decodeColor m = a₀
    · rw [if_pos hm,
        magOps_eq_magDerivOps_of_column_zero (coreRepBasis e) fabc a₀ hcol m hm,
        magOps_zero_eq_magDerivOps]
    · simp [hm]
  have hhalf : 1 / 2 * (∑ m : Fin 24,
        ‖((magOps (coreRepBasis e) (fun _ _ _ => (0 : ℝ)) m x :
          finiteModeDomain (coreBasis e)) : L2d 99)‖ ^ 2)
      ≤ quadForm (ymHamiltonian (coreRepBasis e) (fun _ _ _ => (0 : ℝ))) x := by
    rw [ymHamiltonian_quadForm]
    have hπ : (0 : ℝ) ≤ ∑ m : Fin 24,
        ‖((piOps (coreRepBasis e) m x : finiteModeDomain (coreBasis e)) : L2d 99)‖ ^ 2 :=
      Finset.sum_nonneg fun m _ => by positivity
    linarith
  have hmul : 1 / 2 * (∑ m : Fin 24,
        if decodeColor m = a₀ then
          ‖((magOps (coreRepBasis e) fabc m x : finiteModeDomain (coreBasis e)) : L2d 99)‖ ^ 2
        else 0)
      ≤ 1 / 2 * (∑ m : Fin 24,
        ‖((magOps (coreRepBasis e) (fun _ _ _ => (0 : ℝ)) m x :
          finiteModeDomain (coreBasis e)) : L2d 99)‖ ^ 2) :=
    mul_le_mul_of_nonneg_left hB (by norm_num)
  linarith [hmul, hhalf, hxle]

/-! ## 8. The quartic magnetic weight against the Ritz bottom

The energy split gives the only unconditional comparison available between the quartic part of
the magnetic weight and the functional whose infimum is the open input
(`FieldStrengthSplit.ymHamiltonian_quadForm_ge_comm`): at every core vector
`(1 − ε)/2 · Σ‖C‖² − (ε⁻¹ − 1)/2 · Σ‖D‖² ≤ ⟪x, H₁x⟫`.  So at a vector that attains the Ritz
bottom, the quartic weight is bounded by that bottom plus the derivative weight — no relative
bound `Σ‖C‖² ≤ κ Σ‖D‖²` is claimed, and that direction is false (`not_quartic_relativeBound`). -/

/-- **At a Ritz minimiser the quartic weight is bounded by the Ritz bottom.** -/
theorem quarticWeight_le_ritzInf_of_minimiser (e : ℕ ≃ (Fin 99 →₀ ℕ))
    (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) {x : finiteModeDomain (coreBasis e)}
    (hmin : quadForm (ymHamiltonian (coreRepBasis e) fabc) x
      = ritzInf (ymHamiltonian (coreRepBasis e) fabc) (finiteModeDomain (coreBasis e)))
    {ε : ℝ} (hε : 0 < ε) :
    (1 - ε) / 2 * (∑ m : Fin 24, ‖(((BookProof.YangMillsFieldStrengthSplit.magCommOps
        (coreRepBasis e) fabc m) x : finiteModeDomain (coreBasis e)) : L2d 99)‖ ^ 2)
      - (ε⁻¹ - 1) / 2 * (∑ m : Fin 24, ‖(((BookProof.YangMillsFieldStrengthSplit.magDerivOps
        (coreRepBasis e) m) x : finiteModeDomain (coreBasis e)) : L2d 99)‖ ^ 2)
    ≤ ritzInf (ymHamiltonian (coreRepBasis e) fabc) (finiteModeDomain (coreBasis e)) := by
  rw [← hmin]
  exact BookProof.YangMillsFieldStrengthSplit.ymHamiltonian_quadForm_ge_comm
    (coreRepBasis e) fabc x hε

/-! ## 9. Axiom audit -/

section Audit

#print axioms hasOneParticleFormGap_iff_le_ritzInf
#print axioms exists_pos_hasOneParticleFormGap_iff_ritzInf_pos
#print axioms ym_abelian_ritzInf_eq_zero
#print axioms hasOneParticleFormGap_iff_poly
#print axioms hasOneParticleFormGap_independent
#print axioms ritzInf_coreRepBasis_eq_poly
#print axioms exists_pos_hasOneParticleFormGapPoly_iff_ritzInf_pos
#print axioms ymHamiltonian_antisymmStruct
#print axioms ritzInf_antisymmStruct
#print axioms ritzInf_eq_zero_of_symm
#print axioms exists_antisymm_ritzInf_eq
#print axioms BookProof.YangMillsFieldStrengthSplit.antisymmStruct_antisymm
#print axioms BookProof.YangMillsFieldStrengthSplit.antisymmStruct_idem
#print axioms restForm
#print axioms quadForm_ymHamiltonian_eq_restForm_add
#print axioms restForm_nonneg
#print axioms restForm_le_quadForm
#print axioms ymHamiltonian_quadForm_ge_of_restForm
#print axioms restSet_bddBelow
#print axioms restForm_sInf_le_ritzInf
#print axioms restForm_sInf_eq_ritzInf_of_abelian
#print axioms sectorForm
#print axioms magBilin_eq_zero_of_column_zero
#print axioms magComm_eq_zero_of_column_zero
#print axioms magPoly_eq_magDeriv_of_column_zero
#print axioms magOps_eq_magDerivOps_of_column_zero
#print axioms magOps_zero_eq_magDerivOps
#print axioms sectorForm_nonneg
#print axioms sectorForm_le_quadForm_abelian
#print axioms exists_core_state_small_sector
#print axioms exists_core_state_small_colour_magnetic
#print axioms BookProof.YangMillsAbelianNoGap.norm_magPoly_zero_mul_bigP_le
#print axioms BookProof.YangMillsAbelianNoGap.norm_magPoly_zero_mul_le
#print axioms BookProof.YangMillsAbelianNoGap.norm_magPoly_zero_mul_bigP_mul_le
#print axioms BookProof.YangMillsAbelianNoGap.magForm_zero_bigP_mul_le
#print axioms BookProof.YangMillsAbelianNoGap.magOps_zero_norm_le_q4
#print axioms BookProof.YangMillsAbelianNoGap.gaussInt_X_pow_eq
#print axioms BookProof.YangMillsAbelianNoGap.norm_X_pow_sq
#print axioms BookProof.YangMillsAbelianNoGap.norm_X_mul_pow_sq
#print axioms BookProof.YangMillsAbelianNoGap.not_uniform_norm_X_mul
#print axioms magForm_colour_magnetic_le
#print axioms BookProof.YangMillsAbelianNoGap.magForm_zero_bigP_mul_finset_le
#print axioms BookProof.YangMillsAbelianNoGap.norm_sum_sq_of_pairwise_orthogonal
#print axioms BookProof.YangMillsAbelianNoGap.magForm_zero_bigP_mul_finset_orthogonal_le
#print axioms BookProof.YangMillsAbelianNoGap.magForm_zero_bigP_mul_pair_eq
#print axioms BookProof.YangMillsAbelianNoGap.magForm_zero_bigP_mul_pair_le_of_cross_nonpos
#print axioms BookProof.YangMillsAbelianNoGap.magForm_zero_bigP_mul_pair_le
#print axioms BookProof.YangMillsCoordinateReduction.mem_narrowCoords
#print axioms BookProof.YangMillsCoordinateReduction.narrowPoly_one
#print axioms BookProof.YangMillsCoordinateReduction.narrowPoly_magPoly_of_column_zero
#print axioms BookProof.YangMillsCoordinateReduction.narrowPoly_magPoly_of_ne_column
#print axioms BookProof.YangMillsCoordinateReduction.pderiv_idxA_narrowPoly
#print axioms BookProof.YangMillsAbelianNoGap.gradW_idxA
#print axioms BookProof.YangMillsAbelianNoGap.gradW_idxD
#print axioms BookProof.YangMillsAbelianNoGap.dilPoly
#print axioms BookProof.YangMillsAbelianNoGap.dilPoly_X
#print axioms BookProof.YangMillsAbelianNoGap.dilPoly_C
#print axioms BookProof.YangMillsAbelianNoGap.pderiv_dilPoly
#print axioms BookProof.YangMillsAbelianNoGap.dilPoly_magPoly_zero
#print axioms BookProof.YangMillsAbelianNoGap.dilLp
#print axioms BookProof.YangMillsAbelianNoGap.dilLp_mem_core
#print axioms BookProof.YangMillsAbelianNoGap.dilLp_X
#print axioms BookProof.YangMillsAbelianNoGap.dilPoly_magPoly_zero_sq
#print axioms BookProof.YangMillsAbelianNoGap.dilPoly_X_pow
#print axioms BookProof.YangMillsAbelianNoGap.dilOp_apply
#print axioms BookProof.YangMillsAbelianNoGap.dilOp_mem_core
#print axioms BookProof.YangMillsAbelianNoGap.dilOp_domain_dense
#print axioms BookProof.YangMillsAbelianNoGap.dilOp_X_pow
#print axioms BookProof.YangMillsAbelianNoGap.dilOp_no_bounded_extension
#print axioms BookProof.YangMillsAbelianNoGap.norm_pgLp_mul_sq_le
#print axioms quadForm_eq_restForm_add_colourMag
#print axioms colourMagForm_nonneg
#print axioms restSet_nonempty_of_ritzSet_nonempty
#print axioms ritzInf_le_sInf_restForm_of_narrowing
#print axioms ritzInf_eq_sInf_restForm_of_narrowing
#print axioms restForm_smul
#print axioms colourMagForm_smul
#print axioms narrowingInterface_abelian
#print axioms ritzInf_eq_sInf_restForm_of_abelian
#print axioms quarticWeight_le_ritzInf_of_minimiser
#print axioms isPosCol_shiftCol_opCol_of_form_gap
#print axioms ym_fock_vacuum_annihilated
#print axioms ym_isPosCol_shiftCol
#print axioms ym_fock_gap_of_one_particle_form_gap
#print axioms ym_fock_mass_gap_of_one_particle_form_gap
#print axioms ym_fock_gap_of_field_perturbation
#print axioms ym_fock_gap_of_nested_ritz_bands

end Audit

end BookProof.YangMillsFockGapChain

end
