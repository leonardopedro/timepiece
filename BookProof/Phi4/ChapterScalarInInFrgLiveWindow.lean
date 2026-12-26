import BookProof.Phi4.ChapterScalarInInFrgLiveMatrix
import BookProof.Phi4.ChapterScalarLiveMatrixPrelude
import BookProof.Phi4.ChapterScalarSectorOps
import BookProof.Toolbox.ChapterHermiteMvMatrixElement

/-!
# Continuous Hermite-window embedding of the live in-in Krylov basis (`X3b`)

The Rust exporter writes the degree-4 Hermite-window Krylov basis vectors as
sparse window coordinates in `../target/phi4_inin_frg_live_matrix.json`.
The 20 occupation labels and the five basis vectors for each regulator are
transcribed below.  Each basis vector is embedded into the continuous Hermite
core `polyGaussCore (d := 4) ⊂ formDomain (momContRegCSPosSymOp p κ)` by
`ininWindowFormDomain`, and its squared norm is kernel-checked to be within
`10⁻¹⁴` of `1`.  This supplies the continuous form-domain states for the
finite-window Krylov layer of `momContRegCS_field_shift_formDomain_zero_error_le`.

Everything is `sorry`-free and `axiom`-free.
-/

namespace BookProof.Phi4.InInLiveMatrix

open BookProof.HermiteProductCore BookProof.HermiteProductBasis
open MvPolynomial BookProof.YangMillsHermite
open BookProof.FriedrichsCanonical BookProof.FriedrichsExtension
open BookProof.FriedrichsExtension.FormDom
open BookProof.Phi4.LiveMatrix (toCVec)

/-- The multi-index with occupations `(a, b, c, d)` in the four modes. -/
noncomputable def ininOcc4 (a b c d : ℕ) : Fin 4 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm ![a, b, c, d]

/-- The 20 occupation labels of the degree-4 Hermite window, in Rust
`BTreeSet` order. -/
noncomputable def ininWindowOcc : Fin 20 → (Fin 4 →₀ ℕ) := ![
  ininOcc4 0 0 0 0,
  ininOcc4 1 0 0 0,
  ininOcc4 1 2 0 0,
  ininOcc4 1 0 2 0,
  ininOcc4 1 0 0 2,
  ininOcc4 2 0 0 0,
  ininOcc4 2 2 0 0,
  ininOcc4 2 0 2 0,
  ininOcc4 2 0 0 2,
  ininOcc4 3 0 0 0,
  ininOcc4 4 0 0 0,
  ininOcc4 0 2 0 0,
  ininOcc4 0 2 2 0,
  ininOcc4 0 2 0 2,
  ininOcc4 0 4 0 0,
  ininOcc4 0 0 2 0,
  ininOcc4 0 0 2 2,
  ininOcc4 0 0 4 0,
  ininOcc4 0 0 0 2,
  ininOcc4 0 0 0 4
]

noncomputable def ininWindowKey (i : Fin 20) : ℕ :=
  (ininWindowOcc i) 0 + 16 * (ininWindowOcc i) 1 +
    256 * (ininWindowOcc i) 2 + 4096 * (ininWindowOcc i) 3

lemma ininWindowKey_injective : Function.Injective ininWindowKey := by
  decide +kernel

lemma ininWindowOcc_injective : Function.Injective ininWindowOcc := by
  intro i j h
  apply ininWindowKey_injective
  simp [ininWindowKey, h]

/-- The continuous Hermite-window vector `∑ i, v i • ψ_{occ i}` in `L²(ℝ⁴)`. -/
noncomputable def ininWindowSpan (v : Fin 20 → ℂ) : L2d 4 :=
  BookProof.Phi4.LiveMatrix.hermiteSpanCLM ininWindowOcc v

theorem ininWindowSpan_norm_sq (v : Fin 20 → ℂ) :
    ‖ininWindowSpan v‖ ^ 2 = ∑ i, ‖v i‖ ^ 2 :=
  BookProof.Phi4.LiveMatrix.hermiteSpanCLM_norm_sq
    ininWindowOcc_injective v

lemma sum_norm_sq_toCVec {m : ℕ} (v : Fin m → QI) :
    ∑ i, ‖toCVec v i‖ ^ 2 = (BookProof.Phi4.LiveMatrix.frobSqVec v : ℝ) := by
  unfold BookProof.Phi4.LiveMatrix.frobSqVec
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [toCVec, BookProof.Phi4.LiveMatrix.norm_toCMat_entry_sq]

/-- The same vector as an element of the Hermite polynomial core. -/
noncomputable def ininWindowCore (v : Fin 20 → ℂ) :
    polyGaussCore (d := 4) :=
  ⟨ininWindowSpan v, by
    rw [ininWindowSpan, BookProof.Phi4.LiveMatrix.hermiteSpanCLM_apply]
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (hermiteMvLp_mem_core (ininWindowOcc i))⟩

theorem ininWindowCore_coe (v : Fin 20 → ℂ) :
    (ininWindowCore v : L2d 4) = ininWindowSpan v := rfl

/-! ## Field operator on the embedded Hermite window -/

/-- The ladder coefficient `⟪ψ_{occ l}, x₀ ψ_{occ k}⟫` in the degree-4 window. -/
noncomputable def ininFieldCoeff (l k : Fin 20) : ℝ :=
  (if ininWindowOcc l = ininWindowOcc k + Finsupp.single (0 : Fin 4) 1 then
      Real.sqrt ((ininWindowOcc k 0 : ℝ) + 1) else 0) +
    (if ininWindowOcc l = ininWindowOcc k - Finsupp.single (0 : Fin 4) 1 then
      Real.sqrt ((ininWindowOcc k 0 : ℝ)) else 0)

lemma coreFieldOp_hermiteMvLp (a : Fin 4 →₀ ℕ) :
    coreFieldOp ⟨hermiteMvLp a, hermiteMvLp_mem_core a⟩ =
      ((Real.sqrt ((a 0 : ℝ) + 1) : ℝ) : ℂ) •
          hermiteMvLp (a + Finsupp.single (0 : Fin 4) 1) +
        ((Real.sqrt ((a 0 : ℝ)) : ℝ) : ℂ) •
          hermiteMvLp (a - Finsupp.single (0 : Fin 4) 1) := by
  let c : ℂ := ((hermiteMvNorm a : ℝ) : ℂ)⁻¹
  let x : polyGaussCore (d := 4) := ⟨pgLp (hermiteMv a), pgLp_mem_core (hermiteMv a)⟩
  have hx : (⟨hermiteMvLp a, hermiteMvLp_mem_core a⟩ : polyGaussCore (d := 4)) = c • x := by
    apply Subtype.ext
    rfl
  have hbase : coreFieldOp x = pgLp (X 0 * hermiteMv a) := by
    change (((coreRepPoly 4).op (mulOp (X 0)) x : polyGaussCore (d := 4)) : L2d 4) = _
    rw [show x = ⟨pgLp (hermiteMv a), pgLp_mem_core (hermiteMv a)⟩ from rfl]
    rw [BookProof.YangMillsNonAbelianEsa.op_pgLp_d (d := 4)
      (mulOp (X 0)) (hermiteMv a), mulOp_apply]
  have hop : coreFieldOp ⟨hermiteMvLp a, hermiteMvLp_mem_core a⟩ =
      c • pgLp (X 0 * hermiteMv a) := by
    rw [hx, map_smul, hbase]
  have hX : pgLp (X 0 * hermiteMv a) =
      pgLp (crePoly (0 : Fin 4) (hermiteMv a)) +
        pgLp (annPoly (0 : Fin 4) (hermiteMv a)) := by
    rw [← BookProof.HermiteMvMatrixElement.pgLp_add]
    congr 1
    simp [crePoly_apply, annPoly_apply]
  rw [hop, hX, smul_add]
  have hcre := crePoly_hermiteMvLp (d := 4) (0 : Fin 4) a
  have hann := annPoly_hermiteMvLp (d := 4) (0 : Fin 4) a
  change c • pgLp (crePoly (0 : Fin 4) (hermiteMv a)) +
      c • pgLp (annPoly (0 : Fin 4) (hermiteMv a)) = _
  rw [hcre, hann]

lemma coreFieldOp_ininWindowCore_apply (v : Fin 20 → ℂ) :
    coreFieldOp (ininWindowCore v) =
      ∑ k : Fin 20, v k •
        (((Real.sqrt ((ininWindowOcc k 0 : ℝ) + 1) : ℝ) : ℂ) •
            hermiteMvLp (ininWindowOcc k + Finsupp.single (0 : Fin 4) 1) +
          ((Real.sqrt ((ininWindowOcc k 0 : ℝ)) : ℝ) : ℂ) •
            hermiteMvLp (ininWindowOcc k - Finsupp.single (0 : Fin 4) 1)) := by
  have hdecomp : ininWindowCore v =
      ∑ k : Fin 20, v k • (⟨hermiteMvLp (ininWindowOcc k),
        hermiteMvLp_mem_core (ininWindowOcc k)⟩ : polyGaussCore (d := 4)) := by
    apply Subtype.ext
    rw [ininWindowCore_coe, ininWindowSpan,
      BookProof.Phi4.LiveMatrix.hermiteSpanCLM_apply]
    simp
  rw [hdecomp, map_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [map_smul, coreFieldOp_hermiteMvLp]

theorem inner_ininWindow_field_eq (v w : Fin 20 → ℂ) :
    inner ℂ (ininWindowSpan v) (coreFieldOp (ininWindowCore w)) =
      ∑ l : Fin 20, ∑ k : Fin 20,
        star (v l) * w k * (ininFieldCoeff l k : ℂ) := by
  rw [ininWindowSpan, BookProof.Phi4.LiveMatrix.hermiteSpanCLM_apply, sum_inner]
  apply Finset.sum_congr rfl
  intro l _
  rw [inner_smul_left]
  rw [coreFieldOp_ininWindowCore_apply w, inner_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [inner_smul_right]
  simp only [inner_add_right, inner_smul_right]
  have hplus := orthonormal_iff_ite.mp (orthonormal_hermiteMvLp (d := 4))
    (ininWindowOcc l) (ininWindowOcc k + Finsupp.single (0 : Fin 4) 1)
  have hminus := orthonormal_iff_ite.mp (orthonormal_hermiteMvLp (d := 4))
    (ininWindowOcc l) (ininWindowOcc k - Finsupp.single (0 : Fin 4) 1)
  have hcast : ∀ (P : Prop) [Decidable P] (x : ℝ),
      ((if P then x else 0 : ℝ) : ℂ) = if P then (x : ℂ) else 0 := by
    intro P _ x
    split_ifs <;> simp
  rw [hplus, hminus, ininFieldCoeff]
  by_cases h1 : ininWindowOcc l = ininWindowOcc k + Finsupp.single (0 : Fin 4) 1 <;>
    by_cases h2 : ininWindowOcc l = ininWindowOcc k - Finsupp.single (0 : Fin 4) 1 <;>
    simp [h1, h2, hcast] <;> ring

/-- The field quadratic form on window coordinates. -/
noncomputable def ininWindowFieldForm (v w : Fin 20 → ℂ) : ℂ :=
  ∑ l : Fin 20, ∑ k : Fin 20,
    star (v l) * w k * (ininFieldCoeff l k : ℂ)

/-- The field matrix in a Krylov basis, in its occupation coordinates. -/
noncomputable def ininKrylovFieldMatrix {m : ℕ} (b : Fin m → Fin 20 → QI) :
    Matrix (Fin m) (Fin m) ℂ :=
  fun i j => ininWindowFieldForm (toCVec (b i)) (toCVec (b j))

lemma ininWindowFieldForm_sum_left {ι : Type*} [Fintype ι]
    (a : ι → ℂ) (u : ι → Fin 20 → ℂ) (w : Fin 20 → ℂ) :
    ininWindowFieldForm (∑ i, a i • u i) w =
      ∑ i, star (a i) * ininWindowFieldForm (u i) w := by
  unfold ininWindowFieldForm
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  simp_rw [star_sum, star_mul]
  calc
    ∑ l : Fin 20, ∑ k : Fin 20,
        (∑ i, star (u i l) * star (a i)) * w k * (ininFieldCoeff l k : ℂ)
      = ∑ l : Fin 20, ∑ i, ∑ k : Fin 20,
          (star (u i l) * star (a i)) * w k * (ininFieldCoeff l k : ℂ) := by
          refine Finset.sum_congr rfl fun l _ => ?_
          simp_rw [Finset.sum_mul]
          rw [Finset.sum_comm]
    _ = ∑ i, ∑ l : Fin 20, ∑ k : Fin 20,
          (star (u i l) * star (a i)) * w k * (ininFieldCoeff l k : ℂ) := by
          rw [Finset.sum_comm]
    _ = ∑ i, star (a i) * ininWindowFieldForm (u i) w := by
          refine Finset.sum_congr rfl fun i _ => ?_
          unfold ininWindowFieldForm
          simp_rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun l _ => ?_
          refine Finset.sum_congr rfl fun k _ => ?_
          ring

lemma ininWindowFieldForm_sum_right {ι : Type*} [Fintype ι]
    (v : Fin 20 → ℂ) (a : ι → ℂ) (u : ι → Fin 20 → ℂ) :
    ininWindowFieldForm v (∑ i, a i • u i) =
      ∑ i, a i * ininWindowFieldForm v (u i) := by
  unfold ininWindowFieldForm
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  calc
    ∑ l : Fin 20, ∑ k : Fin 20,
        star (v l) * (∑ i, a i * u i k) * (ininFieldCoeff l k : ℂ)
      = ∑ l : Fin 20, ∑ i, ∑ k : Fin 20,
          a i * (star (v l) * u i k * (ininFieldCoeff l k : ℂ)) := by
          refine Finset.sum_congr rfl fun l _ => ?_
          simp_rw [Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => ?_
          refine Finset.sum_congr rfl fun k _ => ?_
          ring
    _ = ∑ i, ∑ l : Fin 20, ∑ k : Fin 20,
          a i * (star (v l) * u i k * (ininFieldCoeff l k : ℂ)) := by
          rw [Finset.sum_comm]
    _ = ∑ i, a i * ininWindowFieldForm v (u i) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          unfold ininWindowFieldForm
          simp_rw [Finset.mul_sum]

/-- The embedded core vector as a member of the Friedrichs form domain. -/
noncomputable def ininWindowFormDomain (p : Parameters) (κ : ℝ)
    (v : Fin 20 → ℂ) : formDomain (momContRegCSPosSymOp p κ) :=
  ⟨(ininWindowCore v : L2d 4),
    dom_le_formDomain (momContRegCSPosSymOp p κ) (ininWindowCore v).2⟩

theorem ininWindowFormDomain_coe (p : Parameters) (κ : ℝ)
    (v : Fin 20 → ℂ) :
    (ininWindowFormDomain p κ v).1 = ininWindowSpan v := rfl

lemma ininWindowSpan_toCVec_norm_sq_bounds {v : Fin 20 → QI}
    (hlo : 1 - 1 / 10 ^ 14 ≤ BookProof.Phi4.LiveMatrix.frobSqVec v)
    (hhi : BookProof.Phi4.LiveMatrix.frobSqVec v ≤ 1 + 1 / 10 ^ 14) :
    1 - 1 / 10 ^ 14 ≤ ‖ininWindowSpan (toCVec v)‖ ^ 2 ∧
      ‖ininWindowSpan (toCVec v)‖ ^ 2 ≤ 1 + 1 / 10 ^ 14 := by
  have heq : ‖ininWindowSpan (toCVec v)‖ ^ 2 =
      (BookProof.Phi4.LiveMatrix.frobSqVec v : ℝ) := by
    rw [ininWindowSpan_norm_sq, sum_norm_sq_toCVec]
  rw [heq]
  constructor
  · calc (1 : ℝ) - 1 / 10 ^ 14
        = (((1 : ℚ) - 1 / 10 ^ 14 : ℚ) : ℝ) := by norm_num
      _ ≤ (BookProof.Phi4.LiveMatrix.frobSqVec v : ℝ) :=
        by exact_mod_cast hlo
  · calc (BookProof.Phi4.LiveMatrix.frobSqVec v : ℝ)
        ≤ (((1 : ℚ) + 1 / 10 ^ 14 : ℚ) : ℝ) := by exact_mod_cast hhi
      _ = 1 + 1 / 10 ^ 14 := by norm_num

/-- Exported `κ = 1` Krylov basis vector 0 in the
degree-4 Hermite window, in `BTreeSet` occupation order. -/
def ininKappa1Basis0 : Fin 20 → QI := ![
  qi (qq (8356228441570731) 53) (qq (4088527985352197) 58),
  qi (qq (6410742914722267) 54) (qq (-2555329990845121) 56),
  qi (qq (-4221690523436185) 59) (qq (-7622727356421467) 59),
  qi (qq (-4221690523436185) 59) (qq (-7622727356421467) 59),
  qi (qq (-4221690523436185) 59) (qq (-7622727356421467) 59),
  qi (qq (-1690577719526547) 56) (qq (-4566441189396813) 56),
  qi (qq (-224878675001359) 54) (qq (-5892745836110171) 59),
  qi (qq (-224878675001359) 54) (qq (-5892745836110171) 59),
  qi (qq (-224878675001359) 54) (qq (-5892745836110171) 59),
  qi (qq (-2950542346118335) 56) (qq (-3606326560993653) 56),
  qi (qq (-6491880940843441) 58) (qq (3453761293141315) 59),
  qi (qq (-1992206961242825) 59) (qq (-6814350236728917) 59),
  qi (qq (-911751047564657) 60) (qq (3092792117953065) 62),
  qi (qq (-911751047564657) 60) (qq (3092792117953065) 62),
  qi (qq (-2233324838981445) 61) (qq (7575762569486689) 63),
  qi (qq (-7968827844971301) 61) (qq (-6814350236728917) 59),
  qi (qq (-911751047564657) 60) (qq (3092792117953065) 62),
  qi (qq (-2233324838981445) 61) (qq (7575762569486689) 63),
  qi (qq (-1992206961242825) 59) (qq (-6814350236728917) 59),
  qi (qq (-2233324838981445) 61) (qq (7575762569486689) 63)
]

/-- Exported `κ = 1` Krylov basis vector 1 in the
degree-4 Hermite window, in `BTreeSet` occupation order. -/
def ininKappa1Basis1 : Fin 20 → QI := ![
  qi (qq (-1245618386518039) 54) (qq (8742916237872571) 56),
  qi (qq (-4671315941133631) 55) (qq (-1366080662167587) 52),
  qi (qq (-4508761184860175) 56) (qq (-8438309833585615) 56),
  qi (qq (-4508761184860175) 56) (qq (-8438309833585615) 56),
  qi (qq (-4508761184860175) 56) (qq (-8438309833585615) 56),
  qi (qq (-2517175654840401) 54) (qq (-1183051464800363) 51),
  qi (qq (-4619079708076359) 55) (qq (-5629027822709891) 56),
  qi (qq (-4619079708076359) 55) (qq (-5629027822709891) 56),
  qi (qq (-4619079708076359) 55) (qq (-5629027822709891) 56),
  qi (qq (-7200907873883409) 54) (qq (-955121811167865) 51),
  qi (qq (-4672355425403683) 54) (qq (4670778201547061) 55),
  qi (qq (-305781559180641) 54) (qq (-3588243597880249) 55),
  qi (qq (-6347337305367271) 59) (qq (58823942719031) 53),
  qi (qq (-6347337305367271) 59) (qq (58823942719031) 53),
  qi (qq (-485866800733817) 55) (qq (4610836618250609) 59),
  qi (qq (-305781559180641) 54) (qq (-7176487195760497) 56),
  qi (qq (-3173668652683635) 58) (qq (3764732334017983) 59),
  qi (qq (-485866800733817) 55) (qq (4610836618250609) 59),
  qi (qq (-305781559180641) 54) (qq (-3588243597880249) 55),
  qi (qq (-485866800733817) 55) (qq (4610836618250609) 59)
]

/-- Exported `κ = 1` Krylov basis vector 2 in the
degree-4 Hermite window, in `BTreeSet` occupation order. -/
def ininKappa1Basis2 : Fin 20 → QI := ![
  qi (qq (-2097203187558027) 55) (qq (-2448822057967001) 56),
  qi (qq (3394882499881909) 54) (qq (6122055144917981) 56),
  qi (qq (6551285229100021) 59) (qq (-4604065192512997) 59),
  qi (qq (6551285229100021) 59) (qq (-4604065192512997) 59),
  qi (qq (6551285229100021) 59) (qq (-4604065192512997) 59),
  qi (qq (4530655582626113) 53) (qq (4814427312728191) 54),
  qi (qq (-4507979039369397) 55) (qq (1335408232953305) 54),
  qi (qq (-2253989519684699) 54) (qq (1335408232953305) 54),
  qi (qq (-4507979039369397) 55) (qq (1335408232953305) 54),
  qi (qq (-5384983047289103) 54) (qq (7051881864591343) 56),
  qi (qq (-6701149706577503) 54) (qq (4845320639240175) 53),
  qi (qq (6742343090748231) 56) (qq (2975049670671385) 56),
  qi (qq (-4126455867954631) 57) (qq (5249309302935317) 61),
  qi (qq (-4126455867954631) 57) (qq (5249309302935317) 61),
  qi (qq (-5053855661301157) 57) (qq (1607266161779537) 59),
  qi (qq (6742343090748233) 56) (qq (2975049670671385) 56),
  qi (qq (-4126455867954629) 57) (qq (2624654651467643) 60),
  qi (qq (-5053855661301157) 57) (qq (1607266161779537) 59),
  qi (qq (6742343090748231) 56) (qq (2975049670671385) 56),
  qi (qq (-5053855661301157) 57) (qq (1607266161779537) 59)
]

/-- Exported `κ = 1` Krylov basis vector 3 in the
degree-4 Hermite window, in `BTreeSet` occupation order. -/
def ininKappa1Basis3 : Fin 20 → QI := ![
  qi (qq (5624904607083359) 56) (qq (-8603032089493525) 57),
  qi (qq (-1790692667702877) 53) (qq (5376895055933905) 55),
  qi (qq (-6069680823098327) 57) (qq (-5772883292866471) 56),
  qi (qq (-6069680823098327) 57) (qq (-5772883292866471) 56),
  qi (qq (-6069680823098327) 57) (qq (-5772883292866471) 56),
  qi (qq (2792905089428511) 53) (qq (8559929123195137) 55),
  qi (qq (8093728511676517) 60) (qq (-5339744394733435) 55),
  qi (qq (8093728511676645) 60) (qq (-5339744394733435) 55),
  qi (qq (8093728511676517) 60) (qq (-5339744394733435) 55),
  qi (qq (-7138652872857541) 54) (qq (-6632246395467271) 54),
  qi (qq (5468631545608751) 53) (qq (-3883710482434571) 57),
  qi (qq (-2232932257625199) 56) (qq (41737257621583) 49),
  qi (qq (-8312691268374299) 61) (qq (-6606285332651959) 58),
  qi (qq (-8312691268374299) 61) (qq (-6606285332651959) 58),
  qi (qq (-5090462999201477) 60) (qq (-2022753520028745) 56),
  qi (qq (-2232932257625167) 56) (qq (41737257621583) 49),
  qi (qq (-8312691268374043) 61) (qq (-6606285332651995) 58),
  qi (qq (-5090462999201477) 60) (qq (-2022753520028745) 56),
  qi (qq (-2232932257625199) 56) (qq (41737257621583) 49),
  qi (qq (-5090462999201477) 60) (qq (-2022753520028745) 56)
]

/-- Exported `κ = 1` Krylov basis vector 4 in the
degree-4 Hermite window, in `BTreeSet` occupation order. -/
def ininKappa1Basis4 : Fin 20 → QI := ![
  qi (qq (514529098236837) 51) (qq (-3129272084423515) 58),
  qi (qq (-2572230076288719) 52) (qq (7823180211335333) 58),
  qi (qq (2023810592174863) 53) (qq (-2487302735156955) 57),
  qi (qq (2023810592174863) 53) (qq (-2487302735156955) 57),
  qi (qq (2023810592174863) 53) (qq (-2487302735156955) 57),
  qi (qq (6021245230209375) 54) (qq (-8309860890039491) 56),
  qi (qq (1400722986873207) 54) (qq (-7872838528701727) 56),
  qi (qq (1400722986873207) 54) (qq (-7872838528701727) 56),
  qi (qq (1400722986873207) 54) (qq (-7872838528701727) 56),
  qi (qq (1294974962612201) 58) (qq (2396606968624433) 53),
  qi (qq (-4181379949741979) 54) (qq (-785858474313485) 55),
  qi (qq (-3945164603496583) 54) (qq (-5888428764833509) 56),
  qi (qq (7345840159790239) 60) (qq (3145619534342983) 61),
  qi (qq (7345840159790239) 60) (qq (3145619534342983) 61),
  qi (qq (8996780061766657) 60) (qq (3852581392026603) 61),
  qi (qq (-3945164603496967) 54) (qq (-5888428764833509) 56),
  qi (qq (7345840159792287) 60) (qq (3145619534333767) 61),
  qi (qq (8996780061766657) 60) (qq (3852581392026603) 61),
  qi (qq (-3945164603496455) 54) (qq (-5888428764833509) 56),
  qi (qq (8996780061766657) 60) (qq (3852581392026603) 61)
]

/-- The five exported `κ = 1` Krylov basis vectors. -/
def ininKappa1Basis : Fin 5 → (Fin 20 → QI) := ![
  ininKappa1Basis0, ininKappa1Basis1,
  ininKappa1Basis2, ininKappa1Basis3,
  ininKappa1Basis4]

/-- The five exported `κ = 1` basis vectors have squared continuous norm
within `10⁻¹⁴` of `1`. -/
theorem ininKappa1Basis_norm_sq_close (i : Fin 5) :
    1 - 1 / 10 ^ 14 ≤ ‖ininWindowSpan (toCVec (ininKappa1Basis i))‖ ^ 2 ∧
      ‖ininWindowSpan (toCVec (ininKappa1Basis i))‖ ^ 2 ≤ 1 + 1 / 10 ^ 14 := by
  fin_cases i
  · change 1 - 1 / 10 ^ 14 ≤
      ‖ininWindowSpan (toCVec ininKappa1Basis0)‖ ^ 2 ∧
      ‖ininWindowSpan (toCVec ininKappa1Basis0)‖ ^ 2 ≤ 1 + 1 / 10 ^ 14
    exact ininWindowSpan_toCVec_norm_sq_bounds
      (by decide +kernel) (by decide +kernel)
  · change 1 - 1 / 10 ^ 14 ≤
      ‖ininWindowSpan (toCVec ininKappa1Basis1)‖ ^ 2 ∧
      ‖ininWindowSpan (toCVec ininKappa1Basis1)‖ ^ 2 ≤ 1 + 1 / 10 ^ 14
    exact ininWindowSpan_toCVec_norm_sq_bounds
      (by decide +kernel) (by decide +kernel)
  · change 1 - 1 / 10 ^ 14 ≤
      ‖ininWindowSpan (toCVec ininKappa1Basis2)‖ ^ 2 ∧
      ‖ininWindowSpan (toCVec ininKappa1Basis2)‖ ^ 2 ≤ 1 + 1 / 10 ^ 14
    exact ininWindowSpan_toCVec_norm_sq_bounds
      (by decide +kernel) (by decide +kernel)
  · change 1 - 1 / 10 ^ 14 ≤
      ‖ininWindowSpan (toCVec ininKappa1Basis3)‖ ^ 2 ∧
      ‖ininWindowSpan (toCVec ininKappa1Basis3)‖ ^ 2 ≤ 1 + 1 / 10 ^ 14
    exact ininWindowSpan_toCVec_norm_sq_bounds
      (by decide +kernel) (by decide +kernel)
  · change 1 - 1 / 10 ^ 14 ≤
      ‖ininWindowSpan (toCVec ininKappa1Basis4)‖ ^ 2 ∧
      ‖ininWindowSpan (toCVec ininKappa1Basis4)‖ ^ 2 ≤ 1 + 1 / 10 ^ 14
    exact ininWindowSpan_toCVec_norm_sq_bounds
      (by decide +kernel) (by decide +kernel)

/-- Exported `κ = 0` Krylov basis vector 0 in the
degree-4 Hermite window, in `BTreeSet` occupation order. -/
def ininKappa0Basis0 : Fin 20 → QI := ![
  qi (qq (8358443374500489) 53) (qq (7106512329096815) 59),
  qi (qq (6463475244222559) 54) (qq (-555196275710689) 54),
  qi (qq (-977913706541719) 57) (qq (-8013811095733181) 59),
  qi (qq (-977913706541719) 57) (qq (-8013811095733181) 59),
  qi (qq (-977913706541719) 57) (qq (-8013811095733181) 59),
  qi (qq (-1414583691206383) 56) (qq (-3802699911726027) 56),
  qi (qq (-3433198521743261) 58) (qq (-415129675803471) 55),
  qi (qq (-3433198521743261) 58) (qq (-415129675803471) 55),
  qi (qq (-3433198521743261) 58) (qq (-415129675803471) 55),
  qi (qq (-1214970018282399) 55) (qq (-106619344157763) 51),
  qi (qq (-6135514305803993) 58) (qq (4721823247569983) 63),
  qi (qq (-7422300545051403) 61) (qq (-7020875970127211) 59),
  qi (qq (-7883433986341117) 63) (qq (5898160379748911) 63),
  qi (qq (-7883433986341117) 63) (qq (5898160379748911) 63),
  qi (qq (-4827597671862717) 62) (qq (3611870837871271) 62),
  qi (qq (-7422300545051403) 61) (qq (-7020875970127211) 59),
  qi (qq (-7883433986341117) 63) (qq (5898160379748911) 63),
  qi (qq (-4827597671862717) 62) (qq (3611870837871271) 62),
  qi (qq (-7422300545051403) 61) (qq (-7020875970127211) 59),
  qi (qq (-4827597671862717) 62) (qq (3611870837871271) 62)
]

/-- Exported `κ = 0` Krylov basis vector 1 in the
degree-4 Hermite window, in `BTreeSet` occupation order. -/
def ininKappa0Basis1 : Fin 20 → QI := ![
  qi (qq (-4449314751108455) 56) (qq (8620941120910473) 56),
  qi (qq (-4186758443120449) 55) (qq (-84188878133891) 48),
  qi (qq (-140758231574943) 51) (qq (-5001560702212983) 55),
  qi (qq (-140758231574943) 51) (qq (-5001560702212983) 55),
  qi (qq (-140758231574943) 51) (qq (-5001560702212983) 55),
  qi (qq (-5003775940650013) 55) (qq (-8815528442175909) 54),
  qi (qq (-608210034632129) 52) (qq (-1860340094637681) 54),
  qi (qq (-608210034632129) 52) (qq (-1860340094637681) 54),
  qi (qq (-608210034632129) 52) (qq (-1860340094637681) 54),
  qi (qq (-6495875017633987) 54) (qq (-4149373172615235) 53),
  qi (qq (-4891821210949211) 54) (qq (2626488824585307) 55),
  qi (qq (-1166800671751885) 56) (qq (-4169472204857993) 55),
  qi (qq (-7585158957770355) 59) (qq (7746139496997267) 60),
  qi (qq (-7585158957770355) 59) (qq (7746139496997267) 60),
  qi (qq (-580617783263701) 55) (qq (1185880577753903) 57),
  qi (qq (-1166800671751885) 56) (qq (-4169472204857993) 55),
  qi (qq (-7585158957770355) 59) (qq (7746139496997267) 60),
  qi (qq (-580617783263701) 55) (qq (1185880577753903) 57),
  qi (qq (-1166800671751885) 56) (qq (-4169472204857993) 55),
  qi (qq (-580617783263701) 55) (qq (1185880577753903) 57)
]

/-- Exported `κ = 0` Krylov basis vector 2 in the
degree-4 Hermite window, in `BTreeSet` occupation order. -/
def ininKappa0Basis2 : Fin 20 → QI := ![
  qi (qq (-1200906308365679) 54) (qq (-6585302355489655) 58),
  qi (qq (3624523054490261) 54) (qq (8231627944362787) 57),
  qi (qq (2355415922837437) 56) (qq (-2337711379232949) 57),
  qi (qq (2355415922837437) 56) (qq (-2337711379232949) 57),
  qi (qq (2355415922837437) 56) (qq (-2337711379232949) 57),
  qi (qq (2057031034459957) 52) (qq (322220999947623) 50),
  qi (qq (-4784439301894227) 55) (qq (5190700388851491) 56),
  qi (qq (-4784439301894227) 55) (qq (5190700388851491) 56),
  qi (qq (-4784439301894227) 55) (qq (5190700388851491) 56),
  qi (qq (-2159000252026197) 53) (qq (8252185724354131) 58),
  qi (qq (-7734438987198437) 54) (qq (4810858982814275) 53),
  qi (qq (8692571534261297) 56) (qq (6692748923091253) 57),
  qi (qq (-2667463998860893) 56) (qq (6052222711733289) 64),
  qi (qq (-2667463998860893) 56) (qq (6052222711733289) 64),
  qi (qq (-6533925704453159) 57) (qq (7412428726714627) 64),
  qi (qq (8692571534261297) 56) (qq (6692748923091253) 57),
  qi (qq (-2667463998860893) 56) (qq (6052222711733289) 64),
  qi (qq (-6533925704453159) 57) (qq (7412428726714627) 64),
  qi (qq (8692571534261297) 56) (qq (6692748923091253) 57),
  qi (qq (-6533925704453159) 57) (qq (7412428726714627) 64)
]

/-- Exported `κ = 0` Krylov basis vector 3 in the
degree-4 Hermite window, in `BTreeSet` occupation order. -/
def ininKappa0Basis3 : Fin 20 → QI := ![
  qi (qq (5188890206477563) 56) (qq (-6944621950302563) 57),
  qi (qq (-3294557196598363) 54) (qq (1085097179736361) 53),
  qi (qq (-6016724774355335) 57) (qq (-6033918211893837) 56),
  qi (qq (-6016724774355335) 57) (qq (-6033918211893837) 56),
  qi (qq (-6016724774355335) 57) (qq (-6033918211893837) 56),
  qi (qq (4965333585187865) 54) (qq (5817752989792105) 54),
  qi (qq (1320617971583333) 56) (qq (-5551610631556703) 55),
  qi (qq (1320617971583333) 56) (qq (-5551610631556703) 55),
  qi (qq (1320617971583333) 56) (qq (-5551610631556703) 55),
  qi (qq (-6618848215841611) 54) (qq (-7466687334636227) 54),
  qi (qq (5068877130631083) 53) (qq (602208718428291) 54),
  qi (qq (-4437461633327347) 57) (qq (3617222766825067) 55),
  qi (qq (-1478748336462417) 59) (qq (-2356167770098769) 56),
  qi (qq (-1478748336462417) 59) (qq (-2356167770098769) 56),
  qi (qq (-3622178882322073) 60) (qq (-5771408785133257) 57),
  qi (qq (-4437461633327347) 57) (qq (3617222766825067) 55),
  qi (qq (-1478748336462417) 59) (qq (-2356167770098769) 56),
  qi (qq (-3622178882322073) 60) (qq (-5771408785133257) 57),
  qi (qq (-4437461633327347) 57) (qq (3617222766825067) 55),
  qi (qq (-3622178882322073) 60) (qq (-5771408785133257) 57)
]

/-- Exported `κ = 0` Krylov basis vector 4 in the
degree-4 Hermite window, in `BTreeSet` occupation order. -/
def ininKappa0Basis4 : Fin 20 → QI := ![
  qi (qq (7301648814185211) 55) (qq (-4974102164521739) 60),
  qi (qq (-4563009755999727) 53) (qq (6217627707663723) 59),
  qi (qq (2359303177191995) 53) (qq (-818670318936965) 55),
  qi (qq (2359303177191995) 53) (qq (-818670318936965) 55),
  qi (qq (2359303177191995) 53) (qq (-818670318936965) 55),
  qi (qq (6176537891764421) 54) (qq (-5974559692810153) 56),
  qi (qq (6838580310636455) 56) (qq (-3824125892076407) 55),
  qi (qq (6838580310636455) 56) (qq (-3824125892076407) 55),
  qi (qq (6838580310636455) 56) (qq (-3824125892076407) 55),
  qi (qq (-5676867708861621) 56) (qq (2278663814494483) 53),
  qi (qq (-997844922804125) 52) (qq (-337162853888719) 55),
  qi (qq (-8574319441250407) 55) (qq (-1442008652089225) 54),
  qi (qq (6604901971676293) 59) (qq (473541104756259) 58),
  qi (qq (6604901971676293) 59) (qq (473541104756259) 58),
  qi (qq (8089319815855147) 59) (qq (2319868157771027) 60),
  qi (qq (-8574319441250407) 55) (qq (-1442008652089225) 54),
  qi (qq (6604901971676293) 59) (qq (473541104756259) 58),
  qi (qq (8089319815855147) 59) (qq (2319868157771027) 60),
  qi (qq (-8574319441250407) 55) (qq (-1442008652089225) 54),
  qi (qq (8089319815855147) 59) (qq (2319868157771027) 60)
]

/-- The five exported `κ = 0` Krylov basis vectors. -/
def ininKappa0Basis : Fin 5 → (Fin 20 → QI) := ![
  ininKappa0Basis0, ininKappa0Basis1,
  ininKappa0Basis2, ininKappa0Basis3,
  ininKappa0Basis4]

/-- The five exported `κ = 0` basis vectors have squared continuous norm
within `10⁻¹⁴` of `1`. -/
theorem ininKappa0Basis_norm_sq_close (i : Fin 5) :
    1 - 1 / 10 ^ 14 ≤ ‖ininWindowSpan (toCVec (ininKappa0Basis i))‖ ^ 2 ∧
      ‖ininWindowSpan (toCVec (ininKappa0Basis i))‖ ^ 2 ≤ 1 + 1 / 10 ^ 14 := by
  fin_cases i
  · change 1 - 1 / 10 ^ 14 ≤
      ‖ininWindowSpan (toCVec ininKappa0Basis0)‖ ^ 2 ∧
      ‖ininWindowSpan (toCVec ininKappa0Basis0)‖ ^ 2 ≤ 1 + 1 / 10 ^ 14
    exact ininWindowSpan_toCVec_norm_sq_bounds
      (by decide +kernel) (by decide +kernel)
  · change 1 - 1 / 10 ^ 14 ≤
      ‖ininWindowSpan (toCVec ininKappa0Basis1)‖ ^ 2 ∧
      ‖ininWindowSpan (toCVec ininKappa0Basis1)‖ ^ 2 ≤ 1 + 1 / 10 ^ 14
    exact ininWindowSpan_toCVec_norm_sq_bounds
      (by decide +kernel) (by decide +kernel)
  · change 1 - 1 / 10 ^ 14 ≤
      ‖ininWindowSpan (toCVec ininKappa0Basis2)‖ ^ 2 ∧
      ‖ininWindowSpan (toCVec ininKappa0Basis2)‖ ^ 2 ≤ 1 + 1 / 10 ^ 14
    exact ininWindowSpan_toCVec_norm_sq_bounds
      (by decide +kernel) (by decide +kernel)
  · change 1 - 1 / 10 ^ 14 ≤
      ‖ininWindowSpan (toCVec ininKappa0Basis3)‖ ^ 2 ∧
      ‖ininWindowSpan (toCVec ininKappa0Basis3)‖ ^ 2 ≤ 1 + 1 / 10 ^ 14
    exact ininWindowSpan_toCVec_norm_sq_bounds
      (by decide +kernel) (by decide +kernel)
  · change 1 - 1 / 10 ^ 14 ≤
      ‖ininWindowSpan (toCVec ininKappa0Basis4)‖ ^ 2 ∧
      ‖ininWindowSpan (toCVec ininKappa0Basis4)‖ ^ 2 ≤ 1 + 1 / 10 ^ 14
    exact ininWindowSpan_toCVec_norm_sq_bounds
      (by decide +kernel) (by decide +kernel)

/-! ## Continuous residual paths from the finite-window matrix curves -/

lemma polyGauss_mem_innerFriedrichs (p : Parameters) (κ : ℝ)
    (x : polyGaussCore (d := 4)) :
    (x : L2d 4) ∈ (momContRegCSInnerFriedrichs p κ).domain :=
  ((momContRegCS_innerFlow_isSelfAdjointExtension p κ).1 x).choose

lemma polyGauss_op_innerFriedrichs (p : Parameters) (κ : ℝ)
    (x : polyGaussCore (d := 4))
    (hx : (x : L2d 4) ∈ (momContRegCSInnerFriedrichs p κ).domain) :
    (momContRegCSInnerFriedrichs p κ).op ⟨(x : L2d 4), hx⟩ =
      (((momContRegCSModel p κ).innerHamCore x : polyGaussCore (d := 4)) : L2d 4) := by
  have h := (momContRegCS_innerFlow_isSelfAdjointExtension p κ).1 x
  have hval : (momContRegCSInnerFriedrichs p κ).op
      ⟨(x : L2d 4), h.choose⟩ =
        (momContRegCSModel p κ).innerHam x := h.choose_spec
  calc (momContRegCSInnerFriedrichs p κ).op ⟨(x : L2d 4), hx⟩
      = (momContRegCSInnerFriedrichs p κ).op ⟨(x : L2d 4), h.choose⟩ := by
          apply congrArg _; apply Subtype.ext; rfl
    _ = (momContRegCSModel p κ).innerHam x := hval
    _ = (((momContRegCSModel p κ).innerHamCore x : polyGaussCore (d := 4)) : L2d 4) :=
          ((momContRegCSModel p κ).innerHamCore_coe x).symm

noncomputable def ininWindowCoreLM :
    (Fin 20 → ℂ) →ₗ[ℂ] polyGaussCore (d := 4) where
  toFun := ininWindowCore
  map_add' v w := by
    apply Subtype.ext
    change ininWindowSpan (v + w) = ininWindowSpan v + ininWindowSpan w
    simp [ininWindowSpan, map_add]
  map_smul' a v := by
    apply Subtype.ext
    change ininWindowSpan (a • v) = a • ininWindowSpan v
    simp [ininWindowSpan, map_smul]

noncomputable def ininWindowCoordsLM {m : ℕ} (b : Fin m → Fin 20 → QI) :
    (Fin m → ℂ) →ₗ[ℂ] (Fin 20 → ℂ) where
  toFun v j := ∑ i, v i * (toCVec (b i) j)
  map_add' v w := by
    funext j
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' a v := by
    funext j
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring

noncomputable def ininWindowCoordsCLM {m : ℕ} (b : Fin m → Fin 20 → QI) :
    (Fin m → ℂ) →L[ℂ] (Fin 20 → ℂ) :=
  LinearMap.toContinuousLinearMap (ininWindowCoordsLM b)

noncomputable def ininWindowBasisCLM {m : ℕ} (b : Fin m → Fin 20 → QI) :
    (Fin m → ℂ) →L[ℂ] L2d 4 :=
  (BookProof.Phi4.LiveMatrix.hermiteSpanCLM ininWindowOcc).comp
    (ininWindowCoordsCLM b)

noncomputable def ininWindowOpCLM (p : Parameters) (κ : ℝ) {m : ℕ}
    (b : Fin m → Fin 20 → QI) : (Fin m → ℂ) →L[ℂ] L2d 4 :=
  let coreV : (Fin m → ℂ) →ₗ[ℂ] polyGaussCore (d := 4) :=
    ininWindowCoreLM.comp (ininWindowCoordsLM b)
  let opV : (Fin m → ℂ) →ₗ[ℂ] polyGaussCore (d := 4) :=
    ((momContRegCSModel p κ).innerHamCore).comp coreV
  LinearMap.toContinuousLinearMap ((polyGaussCore (d := 4)).subtype.comp opV)

noncomputable def ininWindowOp2CLM (p : Parameters) (κ : ℝ) {m : ℕ}
    (b : Fin m → Fin 20 → QI) : (Fin m → ℂ) →L[ℂ] L2d 4 :=
  let coreV : (Fin m → ℂ) →ₗ[ℂ] polyGaussCore (d := 4) :=
    ininWindowCoreLM.comp (ininWindowCoordsLM b)
  let opV : (Fin m → ℂ) →ₗ[ℂ] polyGaussCore (d := 4) :=
    ((momContRegCSModel p κ).innerHamCore).comp coreV
  let op2V : (Fin m → ℂ) →ₗ[ℂ] polyGaussCore (d := 4) :=
    ((momContRegCSModel p κ).innerHamCore).comp opV
  LinearMap.toContinuousLinearMap ((polyGaussCore (d := 4)).subtype.comp op2V)

noncomputable def ininWindowPath {m : ℕ} (b : Fin m → Fin 20 → QI)
    (G : BookProof.Phi4.LiveMatrix.Mat m m) (c : Fin m → QI) (s : ℝ) : L2d 4 :=
  ininWindowBasisCLM b (BookProof.Phi4.LiveMatrix.matrixExpVec G c s)

noncomputable def ininWindowPathDeriv {m : ℕ} (b : Fin m → Fin 20 → QI)
    (G : BookProof.Phi4.LiveMatrix.Mat m m) (c : Fin m → QI) (s : ℝ) : L2d 4 :=
  ininWindowBasisCLM b
    (BookProof.Phi4.LiveMatrix.toCLin G
      (BookProof.Phi4.LiveMatrix.matrixExpVec G c s))

noncomputable def ininWindowResidual (p : Parameters) (κ : ℝ) {m : ℕ}
    (b : Fin m → Fin 20 → QI) (G : BookProof.Phi4.LiveMatrix.Mat m m)
    (c : Fin m → QI) (s : ℝ) : L2d 4 :=
  ininWindowPathDeriv b G c s +
    Complex.I • ininWindowOpCLM p κ b (BookProof.Phi4.LiveMatrix.matrixExpVec G c s)

lemma ininWindowCore_coords_eq_path {m : ℕ} (b : Fin m → Fin 20 → QI)
    (G : BookProof.Phi4.LiveMatrix.Mat m m) (c : Fin m → QI) (s : ℝ) :
    (ininWindowCore (ininWindowCoordsCLM b
      (BookProof.Phi4.LiveMatrix.matrixExpVec G c s)) : L2d 4) =
      ininWindowPath b G c s := rfl

lemma ininWindowPath_mem_domain (p : Parameters) (κ : ℝ) {m : ℕ}
    (b : Fin m → Fin 20 → QI) (G : BookProof.Phi4.LiveMatrix.Mat m m)
    (c : Fin m → QI) (s : ℝ) :
    ininWindowPath b G c s ∈ (momContRegCSInnerFriedrichs p κ).domain := by
  exact polyGauss_mem_innerFriedrichs p κ
    (ininWindowCore (ininWindowCoordsCLM b
      (BookProof.Phi4.LiveMatrix.matrixExpVec G c s)))

lemma ininWindowPath_op_eq (p : Parameters) (κ : ℝ) {m : ℕ}
    (b : Fin m → Fin 20 → QI) (G : BookProof.Phi4.LiveMatrix.Mat m m)
    (c : Fin m → QI) (s : ℝ) :
    (momContRegCSInnerFriedrichs p κ).op
      ⟨ininWindowPath b G c s, ininWindowPath_mem_domain p κ b G c s⟩ =
      ininWindowOpCLM p κ b (BookProof.Phi4.LiveMatrix.matrixExpVec G c s) := by
  let x := ininWindowCore (ininWindowCoordsCLM b
    (BookProof.Phi4.LiveMatrix.matrixExpVec G c s))
  have hx : ininWindowPath b G c s = (x : L2d 4) := rfl
  have hop := polyGauss_op_innerFriedrichs p κ x (polyGauss_mem_innerFriedrichs p κ x)
  calc (momContRegCSInnerFriedrichs p κ).op
        ⟨ininWindowPath b G c s, ininWindowPath_mem_domain p κ b G c s⟩
      = (momContRegCSInnerFriedrichs p κ).op
          ⟨(x : L2d 4), polyGauss_mem_innerFriedrichs p κ x⟩ := by
          apply congrArg _; apply Subtype.ext; exact hx
    _ = (((momContRegCSModel p κ).innerHamCore x : polyGaussCore (d := 4)) : L2d 4) :=
          hop
    _ = ininWindowOpCLM p κ b (BookProof.Phi4.LiveMatrix.matrixExpVec G c s) := by
          rfl


lemma csFieldFormDomain_ininWindowFormDomain (p : Parameters) (κ : ℝ) (hκ : κ ≠ 0)
    (v : Fin 20 → ℂ) :
    csFieldFormDomain p κ hκ (ininWindowFormDomain p κ v) =
      coreFieldOp (ininWindowCore v) := by
  have h := csFieldFormDomain_apply_core (p := p) (κ := κ) (hκ := hκ)
    (x := ininWindowCore v)
  simpa [ininWindowFormDomain] using h

lemma zeroFieldFormDomain_ininWindowFormDomain (p : Parameters)
    (v : Fin 20 → ℂ) :
    zeroFieldFormDomain p (ininWindowFormDomain p 0 v) =
      coreFieldOp (ininWindowCore v) := by
  have h := zeroFieldFormDomain_apply_core (p := p) (x := ininWindowCore v)
  simpa [ininWindowFormDomain] using h

lemma ininWindowBasis_inner_field_eq (p : Parameters) (κ : ℝ) (hκ : κ ≠ 0)
    {m : ℕ} (b : Fin m → Fin 20 → QI) (v : Fin m → ℂ) :
    inner ℂ (ininWindowBasisCLM b v)
      (csFieldFormDomain p κ hκ
        (ininWindowFormDomain p κ (ininWindowCoordsCLM b v))) =
      ininWindowFieldForm (ininWindowCoordsCLM b v)
        (ininWindowCoordsCLM b v) := by
  rw [csFieldFormDomain_ininWindowFormDomain]
  change inner ℂ (ininWindowSpan (ininWindowCoordsCLM b v))
    (coreFieldOp (ininWindowCore (ininWindowCoordsCLM b v))) = _
  exact inner_ininWindow_field_eq _ _

lemma ininWindowBasis_inner_zeroField_eq (p : Parameters)
    {m : ℕ} (b : Fin m → Fin 20 → QI) (v : Fin m → ℂ) :
    inner ℂ (ininWindowBasisCLM b v)
      (zeroFieldFormDomain p
        (ininWindowFormDomain p 0 (ininWindowCoordsCLM b v))) =
      ininWindowFieldForm (ininWindowCoordsCLM b v)
        (ininWindowCoordsCLM b v) := by
  rw [zeroFieldFormDomain_ininWindowFormDomain]
  change inner ℂ (ininWindowSpan (ininWindowCoordsCLM b v))
    (coreFieldOp (ininWindowCore (ininWindowCoordsCLM b v))) = _
  exact inner_ininWindow_field_eq _ _

lemma ininWindowPath_inner_field_eq (p : Parameters) {m : ℕ}
    (b : Fin m → Fin 20 → QI) (G : BookProof.Phi4.LiveMatrix.Mat m m)
    (c : Fin m → QI) (s : ℝ) :
    inner ℂ (ininWindowPath b G c s)
      (csFieldFormDomain p 1 (by norm_num : (1 : ℝ) ≠ 0)
        ⟨ininWindowPath b G c s,
          friedrichsDomain_le_formDomain (momContRegCSPosSymOp p 1)
            (by simpa [momContRegCSInnerFriedrichs] using
              (ininWindowPath_mem_domain p 1 b G c s))⟩) =
      ininWindowFieldForm
        (ininWindowCoordsCLM b (BookProof.Phi4.LiveMatrix.matrixExpVec G c s))
        (ininWindowCoordsCLM b (BookProof.Phi4.LiveMatrix.matrixExpVec G c s)) := by
  let v := ininWindowCoordsCLM b (BookProof.Phi4.LiveMatrix.matrixExpVec G c s)
  have hform : (⟨ininWindowPath b G c s,
      friedrichsDomain_le_formDomain (momContRegCSPosSymOp p 1)
        (by simpa [momContRegCSInnerFriedrichs] using
          (ininWindowPath_mem_domain p 1 b G c s))⟩ :
      formDomain (momContRegCSPosSymOp p 1)) = ininWindowFormDomain p 1 v := by
    apply Subtype.ext
    exact (ininWindowCore_coords_eq_path b G c s).symm
  rw [hform]
  change inner ℂ (ininWindowBasisCLM b
      (BookProof.Phi4.LiveMatrix.matrixExpVec G c s))
    (csFieldFormDomain p 1 (by norm_num : (1 : ℝ) ≠ 0)
      (ininWindowFormDomain p 1 v)) = _
  exact ininWindowBasis_inner_field_eq p 1 (by norm_num : (1 : ℝ) ≠ 0) b
    (BookProof.Phi4.LiveMatrix.matrixExpVec G c s)

lemma ininWindowPath_inner_zeroField_eq (p : Parameters) {m : ℕ}
    (b : Fin m → Fin 20 → QI) (G : BookProof.Phi4.LiveMatrix.Mat m m)
    (c : Fin m → QI) (s : ℝ) :
    inner ℂ (ininWindowPath b G c s)
      (zeroFieldFormDomain p
        ⟨ininWindowPath b G c s,
          friedrichsDomain_le_formDomain (momContRegCSPosSymOp p 0)
            (by simpa [momContRegCSInnerFriedrichs] using
              (ininWindowPath_mem_domain p 0 b G c s))⟩) =
      ininWindowFieldForm
        (ininWindowCoordsCLM b (BookProof.Phi4.LiveMatrix.matrixExpVec G c s))
        (ininWindowCoordsCLM b (BookProof.Phi4.LiveMatrix.matrixExpVec G c s)) := by
  let v := ininWindowCoordsCLM b (BookProof.Phi4.LiveMatrix.matrixExpVec G c s)
  have hform : (⟨ininWindowPath b G c s,
      friedrichsDomain_le_formDomain (momContRegCSPosSymOp p 0)
        (by simpa [momContRegCSInnerFriedrichs] using
          (ininWindowPath_mem_domain p 0 b G c s))⟩ :
      formDomain (momContRegCSPosSymOp p 0)) = ininWindowFormDomain p 0 v := by
    apply Subtype.ext
    exact (ininWindowCore_coords_eq_path b G c s).symm
  rw [hform]
  change inner ℂ (ininWindowBasisCLM b
      (BookProof.Phi4.LiveMatrix.matrixExpVec G c s))
    (zeroFieldFormDomain p (ininWindowFormDomain p 0 v)) = _
  exact ininWindowBasis_inner_zeroField_eq p b
    (BookProof.Phi4.LiveMatrix.matrixExpVec G c s)

lemma ininWindowCoords_eq_sum {m : ℕ} (b : Fin m → Fin 20 → QI)
    (v : Fin m → ℂ) :
    ininWindowCoordsCLM b v = ∑ i, v i • toCVec (b i) := by
  funext l
  simp [ininWindowCoordsCLM, ininWindowCoordsLM, Finset.sum_apply]

lemma ininWindowFieldForm_coords_eq_matrix {m : ℕ}
    (b : Fin m → Fin 20 → QI) (v w : Fin m → ℂ) :
    ininWindowFieldForm (ininWindowCoordsCLM b v)
        (ininWindowCoordsCLM b w) =
      ∑ i : Fin m, ∑ j : Fin m,
        star (v i) * w j * ininKrylovFieldMatrix b i j := by
  rw [ininWindowCoords_eq_sum b v, ininWindowCoords_eq_sum b w,
    ininWindowFieldForm_sum_left]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ininWindowFieldForm_sum_right, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [ininKrylovFieldMatrix]
  ring

lemma ininWindowPath_inner_field_eq_matrix (p : Parameters) {m : ℕ}
    (b : Fin m → Fin 20 → QI) (G : BookProof.Phi4.LiveMatrix.Mat m m)
    (c : Fin m → QI) (s : ℝ) :
    inner ℂ (ininWindowPath b G c s)
      (csFieldFormDomain p 1 (by norm_num : (1 : ℝ) ≠ 0)
        ⟨ininWindowPath b G c s,
          friedrichsDomain_le_formDomain (momContRegCSPosSymOp p 1)
            (by simpa [momContRegCSInnerFriedrichs] using
              (ininWindowPath_mem_domain p 1 b G c s))⟩) =
      ∑ i : Fin m, ∑ j : Fin m,
        star ((BookProof.Phi4.LiveMatrix.matrixExpVec G c s) i) *
          (BookProof.Phi4.LiveMatrix.matrixExpVec G c s) j *
          ininKrylovFieldMatrix b i j := by
  rw [ininWindowPath_inner_field_eq]
  exact ininWindowFieldForm_coords_eq_matrix b _ _

lemma ininWindowPath_inner_zeroField_eq_matrix (p : Parameters) {m : ℕ}
    (b : Fin m → Fin 20 → QI) (G : BookProof.Phi4.LiveMatrix.Mat m m)
    (c : Fin m → QI) (s : ℝ) :
    inner ℂ (ininWindowPath b G c s)
      (zeroFieldFormDomain p
        ⟨ininWindowPath b G c s,
          friedrichsDomain_le_formDomain (momContRegCSPosSymOp p 0)
            (by simpa [momContRegCSInnerFriedrichs] using
              (ininWindowPath_mem_domain p 0 b G c s))⟩) =
      ∑ i : Fin m, ∑ j : Fin m,
        star ((BookProof.Phi4.LiveMatrix.matrixExpVec G c s) i) *
          (BookProof.Phi4.LiveMatrix.matrixExpVec G c s) j *
          ininKrylovFieldMatrix b i j := by
  rw [ininWindowPath_inner_zeroField_eq]
  exact ininWindowFieldForm_coords_eq_matrix b _ _

lemma toComplex_ininExpVal {m : ℕ} (F : BookProof.Phi4.LiveMatrix.Mat m m)
    (v : Fin m → QI) :
    BookProof.Phi4.MomRankTwo.toComplex (ininExpVal F v) =
      dotProduct (star (toCVec v))
        (Matrix.mulVec (BookProof.Phi4.LiveMatrix.toCMat F) (toCVec v)) := by
  unfold ininExpVal qdot
  rw [BookProof.Phi4.LiveMatrix.toCMat_mulVec_toCVec]
  simp [BookProof.Phi4.LiveMatrix.toCVec, Matrix.mulVec, dotProduct,
    map_sum, map_mul, BookProof.Phi4.MomRankTwo.toComplex_star]

/-! ## Rational-radical split of the field matrix (`√2`, `√3`) -/

/-- Computable occupation table matching `ininWindowOcc`. -/
def ininOccTable : Fin 20 → Fin 4 → ℕ := ![
  ![0, 0, 0, 0], ![1, 0, 0, 0], ![1, 2, 0, 0], ![1, 0, 2, 0],
  ![1, 0, 0, 2], ![2, 0, 0, 0], ![2, 2, 0, 0], ![2, 0, 2, 0],
  ![2, 0, 0, 2], ![3, 0, 0, 0], ![4, 0, 0, 0], ![0, 2, 0, 0],
  ![0, 2, 2, 0], ![0, 2, 0, 2], ![0, 4, 0, 0], ![0, 0, 2, 0],
  ![0, 0, 2, 2], ![0, 0, 4, 0], ![0, 0, 0, 2], ![0, 0, 0, 4]
]

/-- Computable key table matching `ininWindowKey`. -/
def ininKeyTable : Fin 20 → ℕ := ![
  0, 1, 33, 513, 8193, 2, 34, 514, 8194, 3,
  4, 32, 544, 8224, 64, 512, 8704, 1024, 8192, 16384
]

lemma ininWindowOcc_apply_table (i : Fin 20) (j : Fin 4) :
    ininWindowOcc i j = ininOccTable i j := by
  revert i j; decide +kernel

lemma ininWindowKey_table (i : Fin 20) : ininWindowKey i = ininKeyTable i := by
  revert i; decide +kernel

lemma ininOccTable_fst_le (i : Fin 20) : ininOccTable i 0 ≤ 4 := by
  revert i; decide +kernel

lemma occ_add_iff_key (l k : Fin 20) :
    ininWindowOcc l = ininWindowOcc k + Finsupp.single (0 : Fin 4) 1 ↔
      ininKeyTable l = ininKeyTable k + 1 := by
  rw [← ininWindowKey_table l, ← ininWindowKey_table k, Finsupp.ext_iff]
  simp only [Finsupp.add_apply, Finsupp.single_apply, ininWindowOcc_apply_table]
  revert l k
  decide +kernel

lemma occ_sub_of_key (l k : Fin 20)
    (h : ininKeyTable l + 1 = ininKeyTable k) :
    ininWindowOcc l = ininWindowOcc k - Finsupp.single (0 : Fin 4) 1 := by
  rw [← ininWindowKey_table l, ← ininWindowKey_table k] at h
  rw [Finsupp.ext_iff]
  simp only [Finsupp.tsub_apply, Finsupp.single_apply, ininWindowOcc_apply_table]
  revert l k h
  decide +kernel

lemma occ_sub_key_of_ne (l k : Fin 20)
    (h : ininWindowOcc l = ininWindowOcc k - Finsupp.single (0 : Fin 4) 1)
    (hk0 : ininOccTable k 0 ≠ 0) :
    ininKeyTable l + 1 = ininKeyTable k := by
  rw [Finsupp.ext_iff] at h
  simp only [Finsupp.tsub_apply, Finsupp.single_apply, ininWindowOcc_apply_table] at h
  rw [← ininWindowKey_table l, ← ininWindowKey_table k]
  revert l k h hk0
  decide +kernel

lemma occ_sub_eq_of_zero (l k : Fin 20)
    (h : ininWindowOcc l = ininWindowOcc k - Finsupp.single (0 : Fin 4) 1)
    (hk0 : ininOccTable k 0 = 0) : l = k := by
  rw [Finsupp.ext_iff] at h
  simp only [Finsupp.tsub_apply, Finsupp.single_apply, ininWindowOcc_apply_table] at h
  revert l k h hk0
  decide +kernel

/-- The decomposition `√n = c0 + c2 √2 + c3 √3` for `n ≤ 4`. -/
def ininSqrtSplit (n : ℕ) : ℚ × ℚ × ℚ :=
  if n = 0 then (0, 0, 0)
  else if n = 1 then (1, 0, 0)
  else if n = 2 then (0, 1, 0)
  else if n = 3 then (0, 0, 1)
  else if n = 4 then (2, 0, 0)
  else (0, 0, 0)

/-- Rational coefficient of `1` in `ininFieldCoeff`. -/
def ininFieldCoeff0 (l k : Fin 20) : ℚ :=
  (if ininKeyTable l = ininKeyTable k + 1 then
      (ininSqrtSplit (ininOccTable k 0 + 1)).1 else 0) +
    (if ininKeyTable l + 1 = ininKeyTable k then
      (ininSqrtSplit (ininOccTable k 0)).1 else 0)

/-- Rational coefficient of `√2` in `ininFieldCoeff`. -/
def ininFieldCoeff2 (l k : Fin 20) : ℚ :=
  (if ininKeyTable l = ininKeyTable k + 1 then
      (ininSqrtSplit (ininOccTable k 0 + 1)).2.1 else 0) +
    (if ininKeyTable l + 1 = ininKeyTable k then
      (ininSqrtSplit (ininOccTable k 0)).2.1 else 0)

/-- Rational coefficient of `√3` in `ininFieldCoeff`. -/
def ininFieldCoeff3 (l k : Fin 20) : ℚ :=
  (if ininKeyTable l = ininKeyTable k + 1 then
      (ininSqrtSplit (ininOccTable k 0 + 1)).2.2 else 0) +
    (if ininKeyTable l + 1 = ininKeyTable k then
      (ininSqrtSplit (ininOccTable k 0)).2.2 else 0)

lemma sqrt_nat_split (n : ℕ) (hn : n ≤ 4) :
    Real.sqrt (n : ℝ) =
      ((ininSqrtSplit n).1 : ℝ) +
        ((ininSqrtSplit n).2.1 : ℝ) * Real.sqrt 2 +
        ((ininSqrtSplit n).2.2 : ℝ) * Real.sqrt 3 := by
  have h4 : Real.sqrt (4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  interval_cases n <;> simp [ininSqrtSplit, h4]

lemma ininWindowOcc_fst_le (i : Fin 20) : ininWindowOcc i 0 ≤ 4 := by
  rw [ininWindowOcc_apply_table i 0]
  exact ininOccTable_fst_le i

lemma ininFieldCoeff_split (l k : Fin 20) :
    ininFieldCoeff l k =
      (ininFieldCoeff0 l k : ℝ) + (ininFieldCoeff2 l k : ℝ) * Real.sqrt 2 +
        (ininFieldCoeff3 l k : ℝ) * Real.sqrt 3 := by
  set A : Prop := ininWindowOcc l = ininWindowOcc k + Finsupp.single (0 : Fin 4) 1
  set B : Prop := ininWindowOcc l = ininWindowOcc k - Finsupp.single (0 : Fin 4) 1
  by_cases h1 : A
  · by_cases h2 : B
    · exfalso
      have hsub : ininWindowOcc k + Finsupp.single (0 : Fin 4) 1 =
          ininWindowOcc k - Finsupp.single (0 : Fin 4) 1 := by
        rw [← h1, h2]
      have hap := (Finsupp.ext_iff.mp hsub) 0
      simp at hap
      omega
    · have hkey1 : ininKeyTable l = ininKeyTable k + 1 := by
        have h1' : ininWindowOcc l =
            ininWindowOcc k + Finsupp.single (0 : Fin 4) 1 := h1
        exact (occ_add_iff_key l k).mp h1'
      have hkey2 : ¬ ininKeyTable l + 1 = ininKeyTable k := by
        intro hk
        exact h2 (occ_sub_of_key l k hk)
      have hcoeff : ininFieldCoeff l k =
          Real.sqrt ((ininWindowOcc k 0 : ℝ) + 1) := by
        unfold ininFieldCoeff
        have h1' : ininWindowOcc l =
            ininWindowOcc k + Finsupp.single (0 : Fin 4) 1 := h1
        have h2' : ¬ ininWindowOcc l =
            ininWindowOcc k - Finsupp.single (0 : Fin 4) 1 := h2
        rw [if_pos h1', if_neg h2']
        ring
      have hc0 : ininFieldCoeff0 l k =
          (ininSqrtSplit (ininOccTable k 0 + 1)).1 := by
        unfold ininFieldCoeff0
        rw [if_pos hkey1, if_neg hkey2]; ring
      have hc2 : ininFieldCoeff2 l k =
          (ininSqrtSplit (ininOccTable k 0 + 1)).2.1 := by
        unfold ininFieldCoeff2
        rw [if_pos hkey1, if_neg hkey2]; ring
      have hc3 : ininFieldCoeff3 l k =
          (ininSqrtSplit (ininOccTable k 0 + 1)).2.2 := by
        unfold ininFieldCoeff3
        rw [if_pos hkey1, if_neg hkey2]; ring
      have h1t : ininOccTable l 0 = ininOccTable k 0 + 1 := by
        have h1' : ininWindowOcc l =
            ininWindowOcc k + Finsupp.single (0 : Fin 4) 1 := h1
        have h0' := (Finsupp.ext_iff.mp h1') 0
        simpa [Finsupp.add_apply, Finsupp.single_apply,
          ininWindowOcc_apply_table] using h0'
      have hb : ininOccTable k 0 + 1 ≤ 4 := by
        rw [← h1t]
        exact ininOccTable_fst_le l
      have hocc : (ininWindowOcc k 0 : ℝ) + 1 =
          ((ininOccTable k 0 + 1 : ℕ) : ℝ) := by
        rw [ininWindowOcc_apply_table k 0]
        push_cast
        ring
      have hs := sqrt_nat_split (ininOccTable k 0 + 1) hb
      rw [hcoeff, hc0, hc2, hc3, hocc, hs]
  · by_cases h2 : B
    · by_cases hk0 : ininOccTable k 0 = 0
      · have hk0' : (ininWindowOcc k 0 : ℝ) = 0 := by
          rw [ininWindowOcc_apply_table k 0]
          exact_mod_cast hk0
        have hlk : l = k := occ_sub_eq_of_zero l k h2 hk0
        have hkey1 : ¬ ininKeyTable l = ininKeyTable k + 1 := by
          rw [hlk]; omega
        have hkey2 : ¬ ininKeyTable l + 1 = ininKeyTable k := by
          rw [hlk]; omega
        have hcoeff : ininFieldCoeff l k = 0 := by
          unfold ininFieldCoeff
          rw [if_neg h1, if_pos h2, hk0']
          simp
        have hc0 : ininFieldCoeff0 l k = 0 := by
          unfold ininFieldCoeff0
          rw [if_neg hkey1, if_neg hkey2]; ring
        have hc2 : ininFieldCoeff2 l k = 0 := by
          unfold ininFieldCoeff2
          rw [if_neg hkey1, if_neg hkey2]; ring
        have hc3 : ininFieldCoeff3 l k = 0 := by
          unfold ininFieldCoeff3
          rw [if_neg hkey1, if_neg hkey2]; ring
        rw [hcoeff, hc0, hc2, hc3]
        ring
      · have hkey2 : ininKeyTable l + 1 = ininKeyTable k :=
          occ_sub_key_of_ne l k h2 hk0
        have hkey1 : ¬ ininKeyTable l = ininKeyTable k + 1 := by
          intro hk
          exact h1 ((occ_add_iff_key l k).mpr hk)
        have hcoeff : ininFieldCoeff l k =
            Real.sqrt (ininWindowOcc k 0 : ℝ) := by
          unfold ininFieldCoeff
          rw [if_neg h1, if_pos h2]
          ring
        have hc0 : ininFieldCoeff0 l k =
            (ininSqrtSplit (ininOccTable k 0)).1 := by
          unfold ininFieldCoeff0
          rw [if_neg hkey1, if_pos hkey2]; ring
        have hc2 : ininFieldCoeff2 l k =
            (ininSqrtSplit (ininOccTable k 0)).2.1 := by
          unfold ininFieldCoeff2
          rw [if_neg hkey1, if_pos hkey2]; ring
        have hc3 : ininFieldCoeff3 l k =
            (ininSqrtSplit (ininOccTable k 0)).2.2 := by
          unfold ininFieldCoeff3
          rw [if_neg hkey1, if_pos hkey2]; ring
        have hb := ininOccTable_fst_le k
        have hocc : (ininWindowOcc k 0 : ℝ) =
            ((ininOccTable k 0 : ℕ) : ℝ) := by
          rw [ininWindowOcc_apply_table k 0]
        have hs := sqrt_nat_split (ininOccTable k 0) hb
        rw [hcoeff, hc0, hc2, hc3, hocc, hs]
    · have hkey1 : ¬ ininKeyTable l = ininKeyTable k + 1 := by
        intro hk
        exact h1 ((occ_add_iff_key l k).mpr hk)
      have hkey2 : ¬ ininKeyTable l + 1 = ininKeyTable k := by
        intro hk
        exact h2 (occ_sub_of_key l k hk)
      have hcoeff : ininFieldCoeff l k = 0 := by
        unfold ininFieldCoeff
        rw [if_neg h1, if_neg h2]; ring
      have hc0 : ininFieldCoeff0 l k = 0 := by
        unfold ininFieldCoeff0
        rw [if_neg hkey1, if_neg hkey2]; ring
      have hc2 : ininFieldCoeff2 l k = 0 := by
        unfold ininFieldCoeff2
        rw [if_neg hkey1, if_neg hkey2]; ring
      have hc3 : ininFieldCoeff3 l k = 0 := by
        unfold ininFieldCoeff3
        rw [if_neg hkey1, if_neg hkey2]; ring
      rw [hcoeff, hc0, hc2, hc3]
      ring

/-- Rational-radical part of the field matrix in any basis.  Setting `c` to
`ininFieldCoeff0`, `ininFieldCoeff2`, or `ininFieldCoeff3` gives the three
rational coefficients of `ininKrylovFieldMatrix` in `ℚ[√2, √3]`. -/
noncomputable def ininFieldSymMat {m : ℕ} (b : Fin m → Fin 20 → QI)
    (c : Fin 20 → Fin 20 → ℚ) : Mat m m :=
  fun i j => ∑ l : Fin 20, ∑ k : Fin 20,
    star (b i l) * (b j k) * q (c l k)

lemma toComplex_ininFieldSymMat {m : ℕ} (b : Fin m → Fin 20 → QI)
    (c : Fin 20 → Fin 20 → ℚ) (i j : Fin m) :
    BookProof.Phi4.MomRankTwo.toComplex (ininFieldSymMat b c i j) =
      ∑ l : Fin 20, ∑ k : Fin 20,
        star (toCVec (b i) l) * toCVec (b j) k * ((c l k : ℚ) : ℂ) := by
  unfold ininFieldSymMat
  simp only [map_sum, map_mul, BookProof.Phi4.MomRankTwo.toComplex_star]
  apply Finset.sum_congr rfl; intro l _
  apply Finset.sum_congr rfl; intro k _
  simp [toCVec, q, BookProof.Phi4.MomRankTwo.toComplex, mul_assoc]

/-- Expand the field matrix as a rational matrix plus `√2` and `√3` parts. -/
lemma ininKrylovFieldMatrix_eq_sym {m : ℕ} (b : Fin m → Fin 20 → QI)
    (i j : Fin m) :
    ininKrylovFieldMatrix b i j =
      BookProof.Phi4.MomRankTwo.toComplex (ininFieldSymMat b ininFieldCoeff0 i j) +
        (Real.sqrt 2 : ℂ) *
          BookProof.Phi4.MomRankTwo.toComplex (ininFieldSymMat b ininFieldCoeff2 i j) +
        (Real.sqrt 3 : ℂ) *
          BookProof.Phi4.MomRankTwo.toComplex (ininFieldSymMat b ininFieldCoeff3 i j) := by
  unfold ininKrylovFieldMatrix ininWindowFieldForm
  rw [toComplex_ininFieldSymMat, toComplex_ininFieldSymMat, toComplex_ininFieldSymMat]
  have hterm : ∀ l k : Fin 20,
      star (toCVec (b i) l) * toCVec (b j) k * (ininFieldCoeff l k : ℂ) =
        star (toCVec (b i) l) * toCVec (b j) k * ((ininFieldCoeff0 l k : ℚ) : ℂ) +
          (Real.sqrt 2 : ℂ) *
            (star (toCVec (b i) l) * toCVec (b j) k *
              ((ininFieldCoeff2 l k : ℚ) : ℂ)) +
          (Real.sqrt 3 : ℂ) *
            (star (toCVec (b i) l) * toCVec (b j) k *
              ((ininFieldCoeff3 l k : ℚ) : ℂ)) := by
    intro l k
    rw [ininFieldCoeff_split]
    push_cast
    ring
  simp_rw [hterm]
  simp only [Finset.sum_add_distrib, Finset.mul_sum]

/-- Sparse filtered version of `ininFieldSymMat` for kernel evaluation. -/
def ininFieldSymMatSparse {m : ℕ} (b : Fin m → Fin 20 → QI)
    (c : Fin 20 → Fin 20 → ℚ) : Mat m m :=
  fun i j => ∑ l : Fin 20,
    ∑ k ∈ (Finset.univ.filter (fun k : Fin 20 => c l k ≠ 0)),
      star (b i l) * (b j k) * q (c l k)

lemma ininFieldSymMat_eq_sparse {m : ℕ} (b : Fin m → Fin 20 → QI)
    (c : Fin 20 → Fin 20 → ℚ) (i j : Fin m) :
    ininFieldSymMat b c i j = ininFieldSymMatSparse b c i j := by
  unfold ininFieldSymMat ininFieldSymMatSparse
  apply Finset.sum_congr rfl
  intro l _
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro k _ hk
  have hc : c l k = 0 := by
    by_contra h
    exact hk (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
  simp [hc, q, QuadraticAlgebra.ext_iff]

lemma toComplex_re (z : QI) :
    (BookProof.Phi4.MomRankTwo.toComplex z).re = (z.re : ℝ) := by
  simp [BookProof.Phi4.MomRankTwo.toComplex]

lemma toComplex_im (z : QI) :
    (BookProof.Phi4.MomRankTwo.toComplex z).im = (z.im : ℝ) := by
  simp [BookProof.Phi4.MomRankTwo.toComplex]

/-- Rational approximation to `√2` with error at most `10⁻¹⁰`. -/
def ininSqrt2Approx : ℚ := 141421356237 / 10 ^ 11

/-- Rational approximation to `√3` with error at most `10⁻¹⁰`. -/
def ininSqrt3Approx : ℚ := 173205080756 / 10 ^ 11

/-- Rational error bound for `ininSqrt2Approx` and `ininSqrt3Approx`. -/
def ininSqrtApproxErr : ℚ := 1 / 10 ^ 10

lemma ininSqrt2Approx_abs_le :
    |Real.sqrt 2 - (ininSqrt2Approx : ℝ)| ≤ (ininSqrtApproxErr : ℝ) := by
  unfold ininSqrt2Approx ininSqrtApproxErr
  push_cast
  rw [abs_le]
  constructor
  · have h : ((141421356237 / 10 ^ 11 : ℝ) - 1 / 10 ^ 10) ^ 2 ≤ 2 := by
      norm_num
    have h0 : 0 ≤ (141421356237 / 10 ^ 11 : ℝ) - 1 / 10 ^ 10 := by norm_num
    have hle : (141421356237 / 10 ^ 11 : ℝ) - 1 / 10 ^ 10 ≤ Real.sqrt 2 :=
      (Real.le_sqrt h0 (by norm_num)).mpr h
    linarith
  · have h : (2 : ℝ) ≤
        ((141421356237 / 10 ^ 11 : ℝ) + 1 / 10 ^ 10) ^ 2 := by norm_num
    have h0 : 0 ≤ (141421356237 / 10 ^ 11 : ℝ) + 1 / 10 ^ 10 := by norm_num
    have hup : Real.sqrt 2 ≤ (141421356237 / 10 ^ 11 : ℝ) + 1 / 10 ^ 10 := by
      calc Real.sqrt 2 ≤
            Real.sqrt (((141421356237 / 10 ^ 11 : ℝ) + 1 / 10 ^ 10) ^ 2) :=
          Real.sqrt_le_sqrt h
        _ = (141421356237 / 10 ^ 11 : ℝ) + 1 / 10 ^ 10 := Real.sqrt_sq h0
    linarith

lemma ininSqrt3Approx_abs_le :
    |Real.sqrt 3 - (ininSqrt3Approx : ℝ)| ≤ (ininSqrtApproxErr : ℝ) := by
  unfold ininSqrt3Approx ininSqrtApproxErr
  push_cast
  rw [abs_le]
  constructor
  · have h : ((173205080756 / 10 ^ 11 : ℝ) - 1 / 10 ^ 10) ^ 2 ≤ 3 := by
      norm_num
    have h0 : 0 ≤ (173205080756 / 10 ^ 11 : ℝ) - 1 / 10 ^ 10 := by norm_num
    have hle : (173205080756 / 10 ^ 11 : ℝ) - 1 / 10 ^ 10 ≤ Real.sqrt 3 :=
      (Real.le_sqrt h0 (by norm_num)).mpr h
    linarith
  · have h : (3 : ℝ) ≤
        ((173205080756 / 10 ^ 11 : ℝ) + 1 / 10 ^ 10) ^ 2 := by norm_num
    have h0 : 0 ≤ (173205080756 / 10 ^ 11 : ℝ) + 1 / 10 ^ 10 := by norm_num
    have hup : Real.sqrt 3 ≤ (173205080756 / 10 ^ 11 : ℝ) + 1 / 10 ^ 10 := by
      calc Real.sqrt 3 ≤
            Real.sqrt (((173205080756 / 10 ^ 11 : ℝ) + 1 / 10 ^ 10) ^ 2) :=
          Real.sqrt_le_sqrt h
        _ = (173205080756 / 10 ^ 11 : ℝ) + 1 / 10 ^ 10 := Real.sqrt_sq h0
    linarith

lemma rat_radical_abs_le (q0 q2 q3 f r2 r3 δ2 δ3 : ℚ)
    (h2 : |Real.sqrt 2 - (r2 : ℝ)| ≤ (δ2 : ℝ))
    (h3 : |Real.sqrt 3 - (r3 : ℝ)| ≤ (δ3 : ℝ)) :
    |(q0 : ℝ) + (q2 : ℝ) * Real.sqrt 2 + (q3 : ℝ) * Real.sqrt 3 - (f : ℝ)|
      ≤ ((|q0 - f + r2 * q2 + r3 * q3| + δ2 * |q2| + δ3 * |q3| : ℚ) : ℝ) := by
  have hsplit : (q0 : ℝ) + (q2 : ℝ) * Real.sqrt 2 +
        (q3 : ℝ) * Real.sqrt 3 - (f : ℝ) =
      ((q0 - f + r2 * q2 + r3 * q3 : ℚ) : ℝ) +
        (q2 : ℝ) * (Real.sqrt 2 - (r2 : ℝ)) +
        (q3 : ℝ) * (Real.sqrt 3 - (r3 : ℝ)) := by
    push_cast
    ring
  have habs : |((q0 - f + r2 * q2 + r3 * q3 : ℚ) : ℝ) +
        (q2 : ℝ) * (Real.sqrt 2 - (r2 : ℝ)) +
        (q3 : ℝ) * (Real.sqrt 3 - (r3 : ℝ))| ≤
      |((q0 - f + r2 * q2 + r3 * q3 : ℚ) : ℝ)| +
        |(q2 : ℝ) * (Real.sqrt 2 - (r2 : ℝ))| +
        |(q3 : ℝ) * (Real.sqrt 3 - (r3 : ℝ))| := by
    exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
  rw [hsplit]
  refine habs.trans ?_
  rw [abs_mul, abs_mul]
  have hterm2 : |(q2 : ℝ)| * |Real.sqrt 2 - (r2 : ℝ)| ≤
      ((δ2 * |q2| : ℚ) : ℝ) := by
    rw [show |(q2 : ℝ)| = ((|q2| : ℚ) : ℝ) by simp]
    have hnon : (0 : ℝ) ≤ ((|q2| : ℚ) : ℝ) := by exact_mod_cast abs_nonneg q2
    calc ((|q2| : ℚ) : ℝ) * |Real.sqrt 2 - (r2 : ℝ)|
        ≤ ((|q2| : ℚ) : ℝ) * (δ2 : ℝ) := mul_le_mul_of_nonneg_left h2 hnon
      _ = ((δ2 * |q2| : ℚ) : ℝ) := by push_cast; ring
  have hterm3 : |(q3 : ℝ)| * |Real.sqrt 3 - (r3 : ℝ)| ≤
      ((δ3 * |q3| : ℚ) : ℝ) := by
    rw [show |(q3 : ℝ)| = ((|q3| : ℚ) : ℝ) by simp]
    have hnon : (0 : ℝ) ≤ ((|q3| : ℚ) : ℝ) := by exact_mod_cast abs_nonneg q3
    calc ((|q3| : ℚ) : ℝ) * |Real.sqrt 3 - (r3 : ℝ)|
        ≤ ((|q3| : ℚ) : ℝ) * (δ3 : ℝ) := mul_le_mul_of_nonneg_left h3 hnon
      _ = ((δ3 * |q3| : ℚ) : ℝ) := by push_cast; ring
  have hbase : |((q0 - f + r2 * q2 + r3 * q3 : ℚ) : ℝ)| =
      ((|q0 - f + r2 * q2 + r3 * q3| : ℚ) : ℝ) := by simp
  have hsum : ((|q0 - f + r2 * q2 + r3 * q3| + δ2 * |q2| + δ3 * |q3| : ℚ) : ℝ) =
      ((|q0 - f + r2 * q2 + r3 * q3| : ℚ) : ℝ) +
        ((δ2 * |q2| : ℚ) : ℝ) + ((δ3 * |q3| : ℚ) : ℝ) := by
    push_cast
    ring
  rw [hsum, hbase]
  linarith [hterm2, hterm3]

/-- Rational entry bound for a complex radical combination. -/
abbrev ininFieldApproxBound (r2 r3 δ2 δ3 A0 A2 A3 F : ℚ) : ℚ :=
  |A0 - F + r2 * A2 + r3 * A3| + δ2 * |A2| + δ3 * |A3|

/-- Entrywise rational check for a pair of symbolic matrices and an export matrix. -/
abbrev ininFieldApproxBoundMat {m : ℕ} (r2 r3 δ2 δ3 : ℚ)
    (A0 A2 A3 F : Mat m m) (ε : ℚ) : Prop :=
  ∀ i j : Fin m,
    ininFieldApproxBound r2 r3 δ2 δ3 (A0 i j).re (A2 i j).re (A3 i j).re
        (F i j).re ≤ ε ∧
      ininFieldApproxBound r2 r3 δ2 δ3 (A0 i j).im (A2 i j).im (A3 i j).im
        (F i j).im ≤ ε

/-- Kernel-checked rational entry bounds comparing the sparse field matrices with the
`κ = 1` and `κ = 0` exported matrices `F`. -/
theorem ininKrylovFieldMatrices_export_bound_rat :
    ininFieldApproxBoundMat ininSqrt2Approx ininSqrt3Approx
        ininSqrtApproxErr ininSqrtApproxErr
        (ininFieldSymMatSparse ininKappa1Basis ininFieldCoeff0)
        (ininFieldSymMatSparse ininKappa1Basis ininFieldCoeff2)
        (ininFieldSymMatSparse ininKappa1Basis ininFieldCoeff3)
        ininKappa1F (1 / 1000000000) ∧
      ininFieldApproxBoundMat ininSqrt2Approx ininSqrt3Approx
        ininSqrtApproxErr ininSqrtApproxErr
        (ininFieldSymMatSparse ininKappa0Basis ininFieldCoeff0)
        (ininFieldSymMatSparse ininKappa0Basis ininFieldCoeff2)
        (ininFieldSymMatSparse ininKappa0Basis ininFieldCoeff3)
        ininKappa0F (1 / 1000000000) := by
  decide +kernel

lemma ininKrylovFieldMatrix_sub_toCMat_re {m : ℕ}
    (b : Fin m → Fin 20 → QI) (F : Mat m m) (i j : Fin m) :
    (ininKrylovFieldMatrix b i j -
        BookProof.Phi4.LiveMatrix.toCMat F i j).re =
      ((ininFieldSymMatSparse b ininFieldCoeff0 i j).re : ℝ) +
        Real.sqrt 2 * ((ininFieldSymMatSparse b ininFieldCoeff2 i j).re : ℝ) +
        Real.sqrt 3 * ((ininFieldSymMatSparse b ininFieldCoeff3 i j).re : ℝ) -
        ((F i j).re : ℝ) := by
  rw [ininKrylovFieldMatrix_eq_sym]
  simp_rw [ininFieldSymMat_eq_sparse]
  simp [Complex.sub_re, Complex.add_re, Complex.mul_re,
    BookProof.Phi4.LiveMatrix.toCMat, BookProof.Phi4.MomRankTwo.toCMat,
    Matrix.map_apply, toComplex_re]

lemma ininKrylovFieldMatrix_sub_toCMat_im {m : ℕ}
    (b : Fin m → Fin 20 → QI) (F : Mat m m) (i j : Fin m) :
    (ininKrylovFieldMatrix b i j -
        BookProof.Phi4.LiveMatrix.toCMat F i j).im =
      ((ininFieldSymMatSparse b ininFieldCoeff0 i j).im : ℝ) +
        Real.sqrt 2 * ((ininFieldSymMatSparse b ininFieldCoeff2 i j).im : ℝ) +
        Real.sqrt 3 * ((ininFieldSymMatSparse b ininFieldCoeff3 i j).im : ℝ) -
        ((F i j).im : ℝ) := by
  rw [ininKrylovFieldMatrix_eq_sym]
  simp_rw [ininFieldSymMat_eq_sparse]
  simp [Complex.sub_im, Complex.add_im, Complex.mul_im,
    BookProof.Phi4.LiveMatrix.toCMat, BookProof.Phi4.MomRankTwo.toCMat,
    Matrix.map_apply, toComplex_re, toComplex_im]

lemma ininKrylovFieldMatrix_sub_toCMat_entry_norm_le {m : ℕ}
    (b : Fin m → Fin 20 → QI) (F : Mat m m) (i j : Fin m)
    (hre : ininFieldApproxBound ininSqrt2Approx ininSqrt3Approx
        ininSqrtApproxErr ininSqrtApproxErr
        (ininFieldSymMatSparse b ininFieldCoeff0 i j).re
        (ininFieldSymMatSparse b ininFieldCoeff2 i j).re
        (ininFieldSymMatSparse b ininFieldCoeff3 i j).re (F i j).re ≤
      1 / 1000000000)
    (him : ininFieldApproxBound ininSqrt2Approx ininSqrt3Approx
        ininSqrtApproxErr ininSqrtApproxErr
        (ininFieldSymMatSparse b ininFieldCoeff0 i j).im
        (ininFieldSymMatSparse b ininFieldCoeff2 i j).im
        (ininFieldSymMatSparse b ininFieldCoeff3 i j).im (F i j).im ≤
      1 / 1000000000) :
    ‖ininKrylovFieldMatrix b i j -
        BookProof.Phi4.LiveMatrix.toCMat F i j‖ ≤ 2 / 1000000000 := by
  have hre' : |(ininKrylovFieldMatrix b i j -
        BookProof.Phi4.LiveMatrix.toCMat F i j).re| ≤ 1 / 1000000000 := by
    have h := rat_radical_abs_le
      (ininFieldSymMatSparse b ininFieldCoeff0 i j).re
      (ininFieldSymMatSparse b ininFieldCoeff2 i j).re
      (ininFieldSymMatSparse b ininFieldCoeff3 i j).re
      (F i j).re ininSqrt2Approx ininSqrt3Approx
      ininSqrtApproxErr ininSqrtApproxErr
      ininSqrt2Approx_abs_le ininSqrt3Approx_abs_le
    have h' : |(ininKrylovFieldMatrix b i j -
          BookProof.Phi4.LiveMatrix.toCMat F i j).re| ≤
        ((ininFieldApproxBound ininSqrt2Approx ininSqrt3Approx
          ininSqrtApproxErr ininSqrtApproxErr
          (ininFieldSymMatSparse b ininFieldCoeff0 i j).re
          (ininFieldSymMatSparse b ininFieldCoeff2 i j).re
          (ininFieldSymMatSparse b ininFieldCoeff3 i j).re (F i j).re : ℚ) : ℝ) :=
      by
        rw [ininKrylovFieldMatrix_sub_toCMat_re]
        simpa [mul_comm] using h
    have hb : ((ininFieldApproxBound ininSqrt2Approx ininSqrt3Approx
        ininSqrtApproxErr ininSqrtApproxErr
        (ininFieldSymMatSparse b ininFieldCoeff0 i j).re
        (ininFieldSymMatSparse b ininFieldCoeff2 i j).re
        (ininFieldSymMatSparse b ininFieldCoeff3 i j).re (F i j).re : ℚ) : ℝ) ≤
        (1 / 1000000000 : ℝ) :=
      (by simpa using (Rat.cast_le.mpr hre :
        ((ininFieldApproxBound ininSqrt2Approx ininSqrt3Approx
          ininSqrtApproxErr ininSqrtApproxErr
          (ininFieldSymMatSparse b ininFieldCoeff0 i j).re
          (ininFieldSymMatSparse b ininFieldCoeff2 i j).re
          (ininFieldSymMatSparse b ininFieldCoeff3 i j).re (F i j).re : ℚ) : ℝ) ≤
        ((1 / 1000000000 : ℚ) : ℝ)))
    exact h'.trans hb
  have him' : |(ininKrylovFieldMatrix b i j -
        BookProof.Phi4.LiveMatrix.toCMat F i j).im| ≤ 1 / 1000000000 := by
    have h := rat_radical_abs_le
      (ininFieldSymMatSparse b ininFieldCoeff0 i j).im
      (ininFieldSymMatSparse b ininFieldCoeff2 i j).im
      (ininFieldSymMatSparse b ininFieldCoeff3 i j).im
      (F i j).im ininSqrt2Approx ininSqrt3Approx
      ininSqrtApproxErr ininSqrtApproxErr
      ininSqrt2Approx_abs_le ininSqrt3Approx_abs_le
    have h' : |(ininKrylovFieldMatrix b i j -
          BookProof.Phi4.LiveMatrix.toCMat F i j).im| ≤
        ((ininFieldApproxBound ininSqrt2Approx ininSqrt3Approx
          ininSqrtApproxErr ininSqrtApproxErr
          (ininFieldSymMatSparse b ininFieldCoeff0 i j).im
          (ininFieldSymMatSparse b ininFieldCoeff2 i j).im
          (ininFieldSymMatSparse b ininFieldCoeff3 i j).im (F i j).im : ℚ) : ℝ) :=
      by
        rw [ininKrylovFieldMatrix_sub_toCMat_im]
        simpa [mul_comm] using h
    have hb : ((ininFieldApproxBound ininSqrt2Approx ininSqrt3Approx
        ininSqrtApproxErr ininSqrtApproxErr
        (ininFieldSymMatSparse b ininFieldCoeff0 i j).im
        (ininFieldSymMatSparse b ininFieldCoeff2 i j).im
        (ininFieldSymMatSparse b ininFieldCoeff3 i j).im (F i j).im : ℚ) : ℝ) ≤
        (1 / 1000000000 : ℝ) :=
      (by simpa using (Rat.cast_le.mpr him :
        ((ininFieldApproxBound ininSqrt2Approx ininSqrt3Approx
          ininSqrtApproxErr ininSqrtApproxErr
          (ininFieldSymMatSparse b ininFieldCoeff0 i j).im
          (ininFieldSymMatSparse b ininFieldCoeff2 i j).im
          (ininFieldSymMatSparse b ininFieldCoeff3 i j).im (F i j).im : ℚ) : ℝ) ≤
        ((1 / 1000000000 : ℚ) : ℝ)))
    exact h'.trans hb
  exact (Complex.norm_le_abs_re_add_abs_im _).trans
    (by linarith)

lemma ininKrylovFieldMatrix_kappa1_entry_norm_le (i j : Fin 5) :
    ‖ininKrylovFieldMatrix ininKappa1Basis i j -
        BookProof.Phi4.LiveMatrix.toCMat ininKappa1F i j‖ ≤
      2 / 1000000000 := by
  have h := ininKrylovFieldMatrices_export_bound_rat.1 i j
  exact ininKrylovFieldMatrix_sub_toCMat_entry_norm_le
    ininKappa1Basis ininKappa1F i j h.1 h.2

lemma ininKrylovFieldMatrix_kappa0_entry_norm_le (i j : Fin 5) :
    ‖ininKrylovFieldMatrix ininKappa0Basis i j -
        BookProof.Phi4.LiveMatrix.toCMat ininKappa0F i j‖ ≤
      2 / 1000000000 := by
  have h := ininKrylovFieldMatrices_export_bound_rat.2 i j
  exact ininKrylovFieldMatrix_sub_toCMat_entry_norm_le
    ininKappa0Basis ininKappa0F i j h.1 h.2

lemma sum_quadratic_form_eq_dotProduct {m : ℕ}
    (M : Matrix (Fin m) (Fin m) ℂ) (v : Fin m → ℂ) :
    (∑ i : Fin m, ∑ j : Fin m, star (v i) * v j * M i j) =
      dotProduct (star v) (Matrix.mulVec M v) := by
  simp [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc, mul_comm]

lemma dot_mulVec_bound {m : ℕ} (E : Matrix (Fin m) (Fin m) ℂ)
    {ε : ℝ} (hε : 0 ≤ ε) (hE : ∀ i j, ‖E i j‖ ≤ ε) (v : Fin m → ℂ) :
    ‖dotProduct (star v) (Matrix.mulVec E v)‖ ≤
      (m : ℝ) ^ 2 * ε * ‖v‖ ^ 2 := by
  have hrow : ∀ i, ‖Matrix.mulVec E v i‖ ≤ (m : ℝ) * ε * ‖v‖ := by
    intro i
    have hmul : Matrix.mulVec E v i = ∑ j : Fin m, E i j * v j := rfl
    rw [hmul]
    calc ‖∑ j : Fin m, E i j * v j‖
        ≤ ∑ j : Fin m, ‖E i j * v j‖ := norm_sum_le _ _
      _ ≤ ∑ j : Fin m, ε * ‖v‖ := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [norm_mul]
          exact mul_le_mul (hE i j) (norm_le_pi_norm v j) (norm_nonneg _) hε
      _ = (m : ℝ) * (ε * ‖v‖) := by
          simp [Finset.card_univ, Fintype.card_fin]
      _ = (m : ℝ) * ε * ‖v‖ := by ring
  have hdot : ‖dotProduct (star v) (Matrix.mulVec E v)‖ ≤
      ∑ i : Fin m, ‖v i‖ * ‖Matrix.mulVec E v i‖ := by
    rw [dotProduct]
    refine (norm_sum_le _ _).trans ?_
    apply Finset.sum_le_sum
    intro i _
    rw [Pi.star_apply, norm_mul, norm_star]
  refine hdot.trans ?_
  calc ∑ i : Fin m, ‖v i‖ * ‖Matrix.mulVec E v i‖
      ≤ ∑ i : Fin m, ‖v‖ * ((m : ℝ) * ε * ‖v‖) := by
        refine Finset.sum_le_sum fun i _ => ?_
        exact mul_le_mul (norm_le_pi_norm v i) (hrow i) (norm_nonneg _) (norm_nonneg v)
    _ = (m : ℝ) ^ 2 * ε * ‖v‖ ^ 2 := by
        simp [Finset.card_univ, Fintype.card_fin]
        ring

lemma sum_quadratic_form_sub_toCMat_bound {m : ℕ}
    (b : Fin m → Fin 20 → QI) (F : Mat m m)
    {ε : ℝ} (hε : 0 ≤ ε)
    (hE : ∀ i j, ‖ininKrylovFieldMatrix b i j -
      BookProof.Phi4.LiveMatrix.toCMat F i j‖ ≤ ε)
    (v : Fin m → ℂ) :
    ‖(∑ i : Fin m, ∑ j : Fin m,
          star (v i) * v j * ininKrylovFieldMatrix b i j) -
        dotProduct (star v)
          (Matrix.mulVec (BookProof.Phi4.LiveMatrix.toCMat F) v)‖ ≤
      (m : ℝ) ^ 2 * ε * ‖v‖ ^ 2 := by
  have hmulvec : Matrix.mulVec (ininKrylovFieldMatrix b -
        BookProof.Phi4.LiveMatrix.toCMat F) v =
      Matrix.mulVec (ininKrylovFieldMatrix b) v -
        Matrix.mulVec (BookProof.Phi4.LiveMatrix.toCMat F) v := by
    ext i
    simp [Matrix.mulVec, dotProduct, sub_mul, Finset.sum_sub_distrib]
  have hdiff : (∑ i : Fin m, ∑ j : Fin m,
          star (v i) * v j * ininKrylovFieldMatrix b i j) -
        dotProduct (star v)
          (Matrix.mulVec (BookProof.Phi4.LiveMatrix.toCMat F) v) =
      dotProduct (star v)
        (Matrix.mulVec (ininKrylovFieldMatrix b -
          BookProof.Phi4.LiveMatrix.toCMat F) v) := by
    rw [hmulvec, sum_quadratic_form_eq_dotProduct (ininKrylovFieldMatrix b) v]
    simp [dotProduct, mul_sub, Finset.sum_sub_distrib]
  rw [hdiff]
  exact dot_mulVec_bound _ hε hE v

lemma ininKappa1Path_field_sub_export_le (p : Parameters) (s : ℝ) :
    ‖(inner ℂ (ininWindowPath ininKappa1Basis ininKappa1G ininKappa1c s)
        (csFieldFormDomain p 1 (by norm_num : (1 : ℝ) ≠ 0)
          ⟨ininWindowPath ininKappa1Basis ininKappa1G ininKappa1c s,
            friedrichsDomain_le_formDomain (momContRegCSPosSymOp p 1)
              (by simpa [momContRegCSInnerFriedrichs] using
                (ininWindowPath_mem_domain p 1 ininKappa1Basis ininKappa1G
                  ininKappa1c s))⟩) : ℂ) -
      dotProduct (star (BookProof.Phi4.LiveMatrix.matrixExpVec
          ininKappa1G ininKappa1c s))
        (Matrix.mulVec (BookProof.Phi4.LiveMatrix.toCMat ininKappa1F)
          (BookProof.Phi4.LiveMatrix.matrixExpVec ininKappa1G ininKappa1c s))‖ ≤
      (1 / 20000000 : ℝ) *
        ‖BookProof.Phi4.LiveMatrix.matrixExpVec ininKappa1G ininKappa1c s‖ ^ 2 := by
  rw [ininWindowPath_inner_field_eq_matrix p ininKappa1Basis
    ininKappa1G ininKappa1c s]
  have h := sum_quadratic_form_sub_toCMat_bound ininKappa1Basis ininKappa1F
    (by norm_num : (0 : ℝ) ≤ 2 / 1000000000)
    ininKrylovFieldMatrix_kappa1_entry_norm_le
    (BookProof.Phi4.LiveMatrix.matrixExpVec ininKappa1G ininKappa1c s)
  refine h.trans ?_
  norm_num

lemma ininKappa0Path_field_sub_export_le (p : Parameters) (s : ℝ) :
    ‖(inner ℂ (ininWindowPath ininKappa0Basis ininKappa0G ininKappa0c s)
        (zeroFieldFormDomain p
          ⟨ininWindowPath ininKappa0Basis ininKappa0G ininKappa0c s,
            friedrichsDomain_le_formDomain (momContRegCSPosSymOp p 0)
              (by simpa [momContRegCSInnerFriedrichs] using
                (ininWindowPath_mem_domain p 0 ininKappa0Basis ininKappa0G
                  ininKappa0c s))⟩) : ℂ) -
      dotProduct (star (BookProof.Phi4.LiveMatrix.matrixExpVec
          ininKappa0G ininKappa0c s))
        (Matrix.mulVec (BookProof.Phi4.LiveMatrix.toCMat ininKappa0F)
          (BookProof.Phi4.LiveMatrix.matrixExpVec ininKappa0G ininKappa0c s))‖ ≤
      (1 / 20000000 : ℝ) *
        ‖BookProof.Phi4.LiveMatrix.matrixExpVec ininKappa0G ininKappa0c s‖ ^ 2 := by
  rw [ininWindowPath_inner_zeroField_eq_matrix p ininKappa0Basis
    ininKappa0G ininKappa0c s]
  have h := sum_quadratic_form_sub_toCMat_bound ininKappa0Basis ininKappa0F
    (by norm_num : (0 : ℝ) ≤ 2 / 1000000000)
    ininKrylovFieldMatrix_kappa0_entry_norm_le
    (BookProof.Phi4.LiveMatrix.matrixExpVec ininKappa0G ininKappa0c s)
  refine h.trans ?_
  norm_num

lemma ininKappaWindow_shift_sub_export_le (p : Parameters) (s : ℝ) :
    ‖((inner ℂ (ininWindowPath ininKappa1Basis ininKappa1G ininKappa1c s)
          (csFieldFormDomain p 1 (by norm_num : (1 : ℝ) ≠ 0)
            ⟨ininWindowPath ininKappa1Basis ininKappa1G ininKappa1c s,
              friedrichsDomain_le_formDomain (momContRegCSPosSymOp p 1)
                (by simpa [momContRegCSInnerFriedrichs] using
                  (ininWindowPath_mem_domain p 1 ininKappa1Basis ininKappa1G
                    ininKappa1c s))⟩) : ℂ) -
        (inner ℂ (ininWindowPath ininKappa0Basis ininKappa0G ininKappa0c s)
          (zeroFieldFormDomain p
            ⟨ininWindowPath ininKappa0Basis ininKappa0G ininKappa0c s,
              friedrichsDomain_le_formDomain (momContRegCSPosSymOp p 0)
                (by simpa [momContRegCSInnerFriedrichs] using
                  (ininWindowPath_mem_domain p 0 ininKappa0Basis ininKappa0G
                    ininKappa0c s))⟩) : ℂ)) -
      (dotProduct (star (BookProof.Phi4.LiveMatrix.matrixExpVec
            ininKappa1G ininKappa1c s))
          (Matrix.mulVec (BookProof.Phi4.LiveMatrix.toCMat ininKappa1F)
            (BookProof.Phi4.LiveMatrix.matrixExpVec ininKappa1G ininKappa1c s)) -
        dotProduct (star (BookProof.Phi4.LiveMatrix.matrixExpVec
            ininKappa0G ininKappa0c s))
          (Matrix.mulVec (BookProof.Phi4.LiveMatrix.toCMat ininKappa0F)
            (BookProof.Phi4.LiveMatrix.matrixExpVec ininKappa0G ininKappa0c s)))‖ ≤
      (1 / 20000000 : ℝ) *
        (‖BookProof.Phi4.LiveMatrix.matrixExpVec ininKappa1G ininKappa1c s‖ ^ 2 +
          ‖BookProof.Phi4.LiveMatrix.matrixExpVec ininKappa0G ininKappa0c s‖ ^ 2) := by
  have h1 := ininKappa1Path_field_sub_export_le p s
  have h0 := ininKappa0Path_field_sub_export_le p s
  have hsplit :
      ((inner ℂ (ininWindowPath ininKappa1Basis ininKappa1G ininKappa1c s)
            (csFieldFormDomain p 1 (by norm_num : (1 : ℝ) ≠ 0)
              ⟨ininWindowPath ininKappa1Basis ininKappa1G ininKappa1c s,
                friedrichsDomain_le_formDomain (momContRegCSPosSymOp p 1)
                  (by simpa [momContRegCSInnerFriedrichs] using
                    (ininWindowPath_mem_domain p 1 ininKappa1Basis ininKappa1G
                      ininKappa1c s))⟩) : ℂ) -
          (inner ℂ (ininWindowPath ininKappa0Basis ininKappa0G ininKappa0c s)
            (zeroFieldFormDomain p
              ⟨ininWindowPath ininKappa0Basis ininKappa0G ininKappa0c s,
                friedrichsDomain_le_formDomain (momContRegCSPosSymOp p 0)
                  (by simpa [momContRegCSInnerFriedrichs] using
                    (ininWindowPath_mem_domain p 0 ininKappa0Basis ininKappa0G
                      ininKappa0c s))⟩) : ℂ)) -
        (dotProduct (star (BookProof.Phi4.LiveMatrix.matrixExpVec
              ininKappa1G ininKappa1c s))
            (Matrix.mulVec (BookProof.Phi4.LiveMatrix.toCMat ininKappa1F)
              (BookProof.Phi4.LiveMatrix.matrixExpVec ininKappa1G ininKappa1c s)) -
          dotProduct (star (BookProof.Phi4.LiveMatrix.matrixExpVec
              ininKappa0G ininKappa0c s))
            (Matrix.mulVec (BookProof.Phi4.LiveMatrix.toCMat ininKappa0F)
              (BookProof.Phi4.LiveMatrix.matrixExpVec ininKappa0G ininKappa0c s))) =
      ((inner ℂ (ininWindowPath ininKappa1Basis ininKappa1G ininKappa1c s)
            (csFieldFormDomain p 1 (by norm_num : (1 : ℝ) ≠ 0)
              ⟨ininWindowPath ininKappa1Basis ininKappa1G ininKappa1c s,
                friedrichsDomain_le_formDomain (momContRegCSPosSymOp p 1)
                  (by simpa [momContRegCSInnerFriedrichs] using
                    (ininWindowPath_mem_domain p 1 ininKappa1Basis ininKappa1G
                      ininKappa1c s))⟩) : ℂ) -
          dotProduct (star (BookProof.Phi4.LiveMatrix.matrixExpVec
              ininKappa1G ininKappa1c s))
            (Matrix.mulVec (BookProof.Phi4.LiveMatrix.toCMat ininKappa1F)
              (BookProof.Phi4.LiveMatrix.matrixExpVec ininKappa1G ininKappa1c s))) -
        ((inner ℂ (ininWindowPath ininKappa0Basis ininKappa0G ininKappa0c s)
            (zeroFieldFormDomain p
              ⟨ininWindowPath ininKappa0Basis ininKappa0G ininKappa0c s,
                friedrichsDomain_le_formDomain (momContRegCSPosSymOp p 0)
                  (by simpa [momContRegCSInnerFriedrichs] using
                    (ininWindowPath_mem_domain p 0 ininKappa0Basis ininKappa0G
                      ininKappa0c s))⟩) : ℂ) -
          dotProduct (star (BookProof.Phi4.LiveMatrix.matrixExpVec
              ininKappa0G ininKappa0c s))
            (Matrix.mulVec (BookProof.Phi4.LiveMatrix.toCMat ininKappa0F)
              (BookProof.Phi4.LiveMatrix.matrixExpVec ininKappa0G ininKappa0c s))) := by
    ring
  rw [hsplit]
  refine (norm_sub_le (E := ℂ) _ _).trans ?_
  have hsum := add_le_add h1 h0
  have hrhs : (1 / 20000000 : ℝ) *
        (‖BookProof.Phi4.LiveMatrix.matrixExpVec ininKappa1G ininKappa1c s‖ ^ 2 +
          ‖BookProof.Phi4.LiveMatrix.matrixExpVec ininKappa0G ininKappa0c s‖ ^ 2) =
      (1 / 20000000 : ℝ) *
          ‖BookProof.Phi4.LiveMatrix.matrixExpVec ininKappa1G ininKappa1c s‖ ^ 2 +
        (1 / 20000000 : ℝ) *
          ‖BookProof.Phi4.LiveMatrix.matrixExpVec ininKappa0G ininKappa0c s‖ ^ 2 := by
    ring
  rw [hrhs]
  exact hsum

lemma ininWindowPath_hasDerivAt {m : ℕ} (b : Fin m → Fin 20 → QI)
    (G : BookProof.Phi4.LiveMatrix.Mat m m) (c : Fin m → QI) (s : ℝ) :
    HasDerivAt (fun r => ininWindowPath b G c r)
      (ininWindowPathDeriv b G c s) s := by
  have h := ((ininWindowBasisCLM b).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s
    (BookProof.Phi4.LiveMatrix.matrixExpVec_hasDerivAt G c s)
  simpa [ininWindowPath, ininWindowPathDeriv, Function.comp] using h

lemma ininWindowPathDeriv_mem_domain (p : Parameters) (κ : ℝ) {m : ℕ}
    (b : Fin m → Fin 20 → QI) (G : BookProof.Phi4.LiveMatrix.Mat m m)
    (c : Fin m → QI) (s : ℝ) :
    ininWindowPathDeriv b G c s ∈ (momContRegCSInnerFriedrichs p κ).domain := by
  change (ininWindowCore (ininWindowCoordsCLM b
    (BookProof.Phi4.LiveMatrix.toCLin G
      (BookProof.Phi4.LiveMatrix.matrixExpVec G c s))) : L2d 4) ∈ _
  exact polyGauss_mem_innerFriedrichs p κ _

lemma ininWindowResidual_mem_domain (p : Parameters) (κ : ℝ) {m : ℕ}
    (b : Fin m → Fin 20 → QI) (G : BookProof.Phi4.LiveMatrix.Mat m m)
    (c : Fin m → QI) (s : ℝ) :
    ininWindowResidual p κ b G c s ∈
      (momContRegCSInnerFriedrichs p κ).domain := by
  let T := momContRegCSInnerFriedrichs p κ
  have h1 : ininWindowPathDeriv b G c s ∈ T.domain :=
    ininWindowPathDeriv_mem_domain p κ b G c s
  have h2 : ininWindowOpCLM p κ b
      (BookProof.Phi4.LiveMatrix.matrixExpVec G c s) ∈ T.domain :=
    polyGauss_mem_innerFriedrichs p κ
      ((momContRegCSModel p κ).innerHamCore
        (ininWindowCore (ininWindowCoordsCLM b
          (BookProof.Phi4.LiveMatrix.matrixExpVec G c s))))
  have hsum : ininWindowPathDeriv b G c s +
      Complex.I • ininWindowOpCLM p κ b
        (BookProof.Phi4.LiveMatrix.matrixExpVec G c s) ∈ T.domain :=
    T.domain.add_mem h1 (T.domain.smul_mem Complex.I h2)
  simpa [ininWindowResidual, T] using hsum

lemma ininWindowResidual_continuous (p : Parameters) (κ : ℝ) {m : ℕ}
    (b : Fin m → Fin 20 → QI) (G : BookProof.Phi4.LiveMatrix.Mat m m)
    (c : Fin m → QI) : Continuous (ininWindowResidual p κ b G c) := by
  have hv : Continuous (fun s : ℝ =>
      BookProof.Phi4.LiveMatrix.matrixExpVec G c s) :=
    continuous_iff_continuousAt.mpr fun s =>
      (BookProof.Phi4.LiveMatrix.matrixExpVec_hasDerivAt G c s).continuousAt
  have h1 : Continuous (fun s : ℝ => ininWindowPathDeriv b G c s) :=
    (ininWindowBasisCLM b).continuous.comp
      ((BookProof.Phi4.LiveMatrix.toCLin G).continuous.comp hv)
  have h2 : Continuous (fun s : ℝ =>
      ininWindowOpCLM p κ b
        (BookProof.Phi4.LiveMatrix.matrixExpVec G c s)) :=
    (ininWindowOpCLM p κ b).continuous.comp hv
  exact h1.add (continuous_const.smul h2)

lemma ininWindowResidual_op_eq (p : Parameters) (κ : ℝ) {m : ℕ}
    (b : Fin m → Fin 20 → QI) (G : BookProof.Phi4.LiveMatrix.Mat m m)
    (c : Fin m → QI) (s : ℝ) :
    (momContRegCSInnerFriedrichs p κ).op
      ⟨ininWindowResidual p κ b G c s,
        ininWindowResidual_mem_domain p κ b G c s⟩ =
      ininWindowOpCLM p κ b
          (BookProof.Phi4.LiveMatrix.toCLin G
            (BookProof.Phi4.LiveMatrix.matrixExpVec G c s)) +
        Complex.I • ininWindowOp2CLM p κ b
          (BookProof.Phi4.LiveMatrix.matrixExpVec G c s) := by
  let M := momContRegCSModel p κ
  let v := BookProof.Phi4.LiveMatrix.matrixExpVec G c s
  let v' := BookProof.Phi4.LiveMatrix.toCLin G v
  let x := ininWindowCore (ininWindowCoordsCLM b v)
  let y := ininWindowCore (ininWindowCoordsCLM b v')
  have hcore : ininWindowResidual p κ b G c s =
      ((y + Complex.I • (M.innerHamCore x) : polyGaussCore (d := 4)) : L2d 4) :=
    rfl
  have hsub : (⟨ininWindowResidual p κ b G c s,
        ininWindowResidual_mem_domain p κ b G c s⟩ :
          (momContRegCSInnerFriedrichs p κ).domain) =
      ⟨((y + Complex.I • (M.innerHamCore x) : polyGaussCore (d := 4)) : L2d 4),
        polyGauss_mem_innerFriedrichs p κ
          (y + Complex.I • (M.innerHamCore x))⟩ :=
    Subtype.ext hcore
  rw [hsub, polyGauss_op_innerFriedrichs p κ]
  have hlin : M.innerHamCore (y + Complex.I • M.innerHamCore x) =
      M.innerHamCore y + Complex.I • M.innerHamCore (M.innerHamCore x) := by
    simp only [map_add, map_smul]
  rw [hlin]
  rfl

/-- Exponential growth factor of a finite-window matrix curve. -/
noncomputable def ininWindowFactor {m : ℕ}
    (G : BookProof.Phi4.LiveMatrix.Mat m m) (s : ℝ) : ℝ :=
  1 + ‖BookProof.Phi4.LiveMatrix.toCLin G‖ * |s| *
    Real.exp (‖BookProof.Phi4.LiveMatrix.toCLin G‖ * |s|)

lemma ininWindowFactor_le_of_mem_Icc {m : ℕ}
    (G : BookProof.Phi4.LiveMatrix.Mat m m) {s t : ℝ}
    (hs0 : 0 ≤ s) (hst : s ≤ t) :
    ininWindowFactor G s ≤ ininWindowFactor G t := by
  unfold ininWindowFactor
  have hK : 0 ≤ ‖BookProof.Phi4.LiveMatrix.toCLin G‖ := norm_nonneg _
  have ht0 : 0 ≤ t := le_trans hs0 hst
  have hsabs : |s| = s := abs_of_nonneg hs0
  have htabs : |t| = t := abs_of_nonneg ht0
  simp only [hsabs, htabs]
  have hx : ‖BookProof.Phi4.LiveMatrix.toCLin G‖ * s ≤
      ‖BookProof.Phi4.LiveMatrix.toCLin G‖ * t :=
    mul_le_mul_of_nonneg_left hst hK
  have hexp : Real.exp (‖BookProof.Phi4.LiveMatrix.toCLin G‖ * s) ≤
      Real.exp (‖BookProof.Phi4.LiveMatrix.toCLin G‖ * t) :=
    Real.exp_le_exp.mpr hx
  have hprod : ‖BookProof.Phi4.LiveMatrix.toCLin G‖ * s *
        Real.exp (‖BookProof.Phi4.LiveMatrix.toCLin G‖ * s) ≤
      ‖BookProof.Phi4.LiveMatrix.toCLin G‖ * t *
        Real.exp (‖BookProof.Phi4.LiveMatrix.toCLin G‖ * t) :=
    mul_le_mul hx hexp (Real.exp_nonneg _) (mul_nonneg hK ht0)
  linarith

lemma ininWindowResidual_norm_le (p : Parameters) (κ : ℝ) {m : ℕ}
    (b : Fin m → Fin 20 → QI) (G : BookProof.Phi4.LiveMatrix.Mat m m)
    (c : Fin m → QI) (s : ℝ) :
    ‖ininWindowResidual p κ b G c s‖ ≤
      (‖ininWindowBasisCLM b‖ * ‖BookProof.Phi4.LiveMatrix.toCLin G‖ +
        ‖ininWindowOpCLM p κ b‖) *
        (ininWindowFactor G s * ‖BookProof.Phi4.LiveMatrix.toCVec c‖) := by
  let v := BookProof.Phi4.LiveMatrix.matrixExpVec G c s
  let v' := BookProof.Phi4.LiveMatrix.toCLin G v
  have hv := BookProof.Phi4.LiveMatrix.matrixExpVec_norm_le G c s
  have hv' : ‖v'‖ ≤ ‖BookProof.Phi4.LiveMatrix.toCLin G‖ * ‖v‖ :=
    (BookProof.Phi4.LiveMatrix.toCLin G).le_opNorm v
  have hB : ‖ininWindowBasisCLM b v'‖ ≤
      ‖ininWindowBasisCLM b‖ * (‖BookProof.Phi4.LiveMatrix.toCLin G‖ * ‖v‖) :=
    ((ininWindowBasisCLM b).le_opNorm v').trans
      (mul_le_mul_of_nonneg_left hv' (norm_nonneg _))
  have hC : ‖ininWindowOpCLM p κ b v‖ ≤ ‖ininWindowOpCLM p κ b‖ * ‖v‖ :=
    (ininWindowOpCLM p κ b).le_opNorm v
  have htri : ‖ininWindowResidual p κ b G c s‖ ≤
      ‖ininWindowBasisCLM b v'‖ + ‖ininWindowOpCLM p κ b v‖ := by
    change ‖ininWindowBasisCLM b v' +
      Complex.I • ininWindowOpCLM p κ b v‖ ≤ _
    calc ‖ininWindowBasisCLM b v' +
          Complex.I • ininWindowOpCLM p κ b v‖
        ≤ ‖ininWindowBasisCLM b v'‖ +
            ‖Complex.I • ininWindowOpCLM p κ b v‖ := norm_add_le _ _
      _ = ‖ininWindowBasisCLM b v'‖ +
            ‖ininWindowOpCLM p κ b v‖ := by rw [norm_smul]; simp
  have htake : ‖ininWindowBasisCLM b v'‖ + ‖ininWindowOpCLM p κ b v‖ ≤
      (‖ininWindowBasisCLM b‖ * ‖BookProof.Phi4.LiveMatrix.toCLin G‖ +
        ‖ininWindowOpCLM p κ b‖) * ‖v‖ :=
    (add_le_add hB hC).trans (by ring_nf; exact le_rfl)
  have hcoef : 0 ≤ ‖ininWindowBasisCLM b‖ *
      ‖BookProof.Phi4.LiveMatrix.toCLin G‖ + ‖ininWindowOpCLM p κ b‖ :=
    add_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)
  calc ‖ininWindowResidual p κ b G c s‖
      ≤ (‖ininWindowBasisCLM b‖ * ‖BookProof.Phi4.LiveMatrix.toCLin G‖ +
          ‖ininWindowOpCLM p κ b‖) * ‖v‖ := htri.trans htake
    _ ≤ (‖ininWindowBasisCLM b‖ * ‖BookProof.Phi4.LiveMatrix.toCLin G‖ +
          ‖ininWindowOpCLM p κ b‖) *
          (ininWindowFactor G s * ‖BookProof.Phi4.LiveMatrix.toCVec c‖) :=
        mul_le_mul_of_nonneg_left (by simpa [ininWindowFactor, abs_mul] using hv) hcoef

lemma ininWindowResidual_op_norm_le (p : Parameters) (κ : ℝ) {m : ℕ}
    (b : Fin m → Fin 20 → QI) (G : BookProof.Phi4.LiveMatrix.Mat m m)
    (c : Fin m → QI) (s : ℝ) :
    ‖(momContRegCSInnerFriedrichs p κ).op
        ⟨ininWindowResidual p κ b G c s,
          ininWindowResidual_mem_domain p κ b G c s⟩‖ ≤
      (‖ininWindowOpCLM p κ b‖ * ‖BookProof.Phi4.LiveMatrix.toCLin G‖ +
        ‖ininWindowOp2CLM p κ b‖) *
        (ininWindowFactor G s * ‖BookProof.Phi4.LiveMatrix.toCVec c‖) := by
  let v := BookProof.Phi4.LiveMatrix.matrixExpVec G c s
  let v' := BookProof.Phi4.LiveMatrix.toCLin G v
  have hv := BookProof.Phi4.LiveMatrix.matrixExpVec_norm_le G c s
  have hv' : ‖v'‖ ≤ ‖BookProof.Phi4.LiveMatrix.toCLin G‖ * ‖v‖ :=
    (BookProof.Phi4.LiveMatrix.toCLin G).le_opNorm v
  have hC : ‖ininWindowOpCLM p κ b v'‖ ≤
      ‖ininWindowOpCLM p κ b‖ * (‖BookProof.Phi4.LiveMatrix.toCLin G‖ * ‖v‖) :=
    ((ininWindowOpCLM p κ b).le_opNorm v').trans
      (mul_le_mul_of_nonneg_left hv' (norm_nonneg _))
  have hD : ‖ininWindowOp2CLM p κ b v‖ ≤ ‖ininWindowOp2CLM p κ b‖ * ‖v‖ :=
    (ininWindowOp2CLM p κ b).le_opNorm v
  have htri : ‖(momContRegCSInnerFriedrichs p κ).op
        ⟨ininWindowResidual p κ b G c s,
          ininWindowResidual_mem_domain p κ b G c s⟩‖ ≤
      ‖ininWindowOpCLM p κ b v'‖ + ‖ininWindowOp2CLM p κ b v‖ := by
    rw [ininWindowResidual_op_eq p κ b G c s]
    change ‖ininWindowOpCLM p κ b v' +
      Complex.I • ininWindowOp2CLM p κ b v‖ ≤ _
    calc ‖ininWindowOpCLM p κ b v' +
          Complex.I • ininWindowOp2CLM p κ b v‖
        ≤ ‖ininWindowOpCLM p κ b v'‖ +
            ‖Complex.I • ininWindowOp2CLM p κ b v‖ := norm_add_le _ _
      _ = ‖ininWindowOpCLM p κ b v'‖ +
            ‖ininWindowOp2CLM p κ b v‖ := by rw [norm_smul]; simp
  have htake : ‖ininWindowOpCLM p κ b v'‖ + ‖ininWindowOp2CLM p κ b v‖ ≤
      (‖ininWindowOpCLM p κ b‖ * ‖BookProof.Phi4.LiveMatrix.toCLin G‖ +
        ‖ininWindowOp2CLM p κ b‖) * ‖v‖ :=
    (add_le_add hC hD).trans (by ring_nf; exact le_rfl)
  have hcoef : 0 ≤ ‖ininWindowOpCLM p κ b‖ *
      ‖BookProof.Phi4.LiveMatrix.toCLin G‖ + ‖ininWindowOp2CLM p κ b‖ :=
    add_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)
  calc ‖(momContRegCSInnerFriedrichs p κ).op
        ⟨ininWindowResidual p κ b G c s,
          ininWindowResidual_mem_domain p κ b G c s⟩‖
      ≤ (‖ininWindowOpCLM p κ b‖ * ‖BookProof.Phi4.LiveMatrix.toCLin G‖ +
          ‖ininWindowOp2CLM p κ b‖) * ‖v‖ := htri.trans htake
    _ ≤ (‖ininWindowOpCLM p κ b‖ * ‖BookProof.Phi4.LiveMatrix.toCLin G‖ +
          ‖ininWindowOp2CLM p κ b‖) *
          (ininWindowFactor G s * ‖BookProof.Phi4.LiveMatrix.toCVec c‖) :=
        mul_le_mul_of_nonneg_left (by simpa [ininWindowFactor, abs_mul] using hv) hcoef

lemma ininWindowResidual_integral_le (p : Parameters) (κ : ℝ) {m : ℕ}
    (b : Fin m → Fin 20 → QI) (G : BookProof.Phi4.LiveMatrix.Mat m m)
    (c : Fin m → QI) (t : ℝ) (ht : 0 ≤ t) :
    ∫ s in (0 : ℝ)..t, ‖ininWindowResidual p κ b G c s‖ ≤
      t * ((‖ininWindowBasisCLM b‖ * ‖BookProof.Phi4.LiveMatrix.toCLin G‖ +
        ‖ininWindowOpCLM p κ b‖) *
        (ininWindowFactor G t * ‖BookProof.Phi4.LiveMatrix.toCVec c‖)) := by
  let M := (‖ininWindowBasisCLM b‖ * ‖BookProof.Phi4.LiveMatrix.toCLin G‖ +
      ‖ininWindowOpCLM p κ b‖) *
      (ininWindowFactor G t * ‖BookProof.Phi4.LiveMatrix.toCVec c‖)
  have hcont : Continuous (fun s : ℝ => ‖ininWindowResidual p κ b G c s‖) :=
    (ininWindowResidual_continuous p κ b G c).norm
  have hint1 : IntervalIntegrable (fun s : ℝ =>
      ‖ininWindowResidual p κ b G c s‖) MeasureTheory.volume 0 t :=
    hcont.intervalIntegrable 0 t
  have hint2 : IntervalIntegrable (fun _ : ℝ => M) MeasureTheory.volume 0 t :=
    intervalIntegrable_const
  have hcoef : 0 ≤ ‖ininWindowBasisCLM b‖ *
      ‖BookProof.Phi4.LiveMatrix.toCLin G‖ + ‖ininWindowOpCLM p κ b‖ :=
    add_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)
  have hmono : ∀ s ∈ Set.Icc (0 : ℝ) t,
      ‖ininWindowResidual p κ b G c s‖ ≤ M := by
    intro s hs
    have h := ininWindowResidual_norm_le p κ b G c s
    have hf := ininWindowFactor_le_of_mem_Icc G hs.1 hs.2
    have hfac : ininWindowFactor G s * ‖BookProof.Phi4.LiveMatrix.toCVec c‖ ≤
        ininWindowFactor G t * ‖BookProof.Phi4.LiveMatrix.toCVec c‖ :=
      mul_le_mul_of_nonneg_right hf (norm_nonneg _)
    exact h.trans (mul_le_mul_of_nonneg_left hfac hcoef)
  have hint := intervalIntegral.integral_mono_on ht hint1 hint2 hmono
  calc ∫ s in (0 : ℝ)..t, ‖ininWindowResidual p κ b G c s‖
      ≤ ∫ _ in (0 : ℝ)..t, M := hint
    _ = t * M := by rw [intervalIntegral.integral_const]; simp [smul_eq_mul]

lemma ininWindowResidual_op_integral_le (p : Parameters) (κ : ℝ) {m : ℕ}
    (b : Fin m → Fin 20 → QI) (G : BookProof.Phi4.LiveMatrix.Mat m m)
    (c : Fin m → QI) (t : ℝ) (ht : 0 ≤ t) :
    ∫ s in (0 : ℝ)..t, ‖(momContRegCSInnerFriedrichs p κ).op
        ⟨ininWindowResidual p κ b G c s,
          ininWindowResidual_mem_domain p κ b G c s⟩‖ ≤
      t * ((‖ininWindowOpCLM p κ b‖ * ‖BookProof.Phi4.LiveMatrix.toCLin G‖ +
        ‖ininWindowOp2CLM p κ b‖) *
        (ininWindowFactor G t * ‖BookProof.Phi4.LiveMatrix.toCVec c‖)) := by
  let M := (‖ininWindowOpCLM p κ b‖ * ‖BookProof.Phi4.LiveMatrix.toCLin G‖ +
      ‖ininWindowOp2CLM p κ b‖) *
      (ininWindowFactor G t * ‖BookProof.Phi4.LiveMatrix.toCVec c‖)
  have hv : Continuous (fun s : ℝ =>
      BookProof.Phi4.LiveMatrix.matrixExpVec G c s) :=
    continuous_iff_continuousAt.mpr fun s =>
      (BookProof.Phi4.LiveMatrix.matrixExpVec_hasDerivAt G c s).continuousAt
  have hv' : Continuous (fun s : ℝ =>
      BookProof.Phi4.LiveMatrix.toCLin G
        (BookProof.Phi4.LiveMatrix.matrixExpVec G c s)) :=
    (BookProof.Phi4.LiveMatrix.toCLin G).continuous.comp hv
  have h1 : Continuous (fun s : ℝ => ininWindowOpCLM p κ b
      (BookProof.Phi4.LiveMatrix.toCLin G
        (BookProof.Phi4.LiveMatrix.matrixExpVec G c s))) :=
    (ininWindowOpCLM p κ b).continuous.comp hv'
  have h2 : Continuous (fun s : ℝ => ininWindowOp2CLM p κ b
      (BookProof.Phi4.LiveMatrix.matrixExpVec G c s)) :=
    (ininWindowOp2CLM p κ b).continuous.comp hv
  have hcont_eq : (fun s : ℝ =>
      (momContRegCSInnerFriedrichs p κ).op
        ⟨ininWindowResidual p κ b G c s,
          ininWindowResidual_mem_domain p κ b G c s⟩) =
      (fun s : ℝ => ininWindowOpCLM p κ b
          (BookProof.Phi4.LiveMatrix.toCLin G
            (BookProof.Phi4.LiveMatrix.matrixExpVec G c s)) +
        Complex.I • ininWindowOp2CLM p κ b
          (BookProof.Phi4.LiveMatrix.matrixExpVec G c s)) := by
    funext s
    exact ininWindowResidual_op_eq p κ b G c s
  have hraw : Continuous (fun s : ℝ =>
      (momContRegCSInnerFriedrichs p κ).op
        ⟨ininWindowResidual p κ b G c s,
          ininWindowResidual_mem_domain p κ b G c s⟩) := by
    rw [hcont_eq]
    exact h1.add (continuous_const.smul h2)
  have hcont : Continuous (fun s : ℝ =>
      ‖(momContRegCSInnerFriedrichs p κ).op
        ⟨ininWindowResidual p κ b G c s,
          ininWindowResidual_mem_domain p κ b G c s⟩‖) := hraw.norm
  have hint1 : IntervalIntegrable (fun s : ℝ =>
      ‖(momContRegCSInnerFriedrichs p κ).op
        ⟨ininWindowResidual p κ b G c s,
          ininWindowResidual_mem_domain p κ b G c s⟩‖) MeasureTheory.volume 0 t :=
    hcont.intervalIntegrable 0 t
  have hint2 : IntervalIntegrable (fun _ : ℝ => M) MeasureTheory.volume 0 t :=
    intervalIntegrable_const
  have hcoef : 0 ≤ ‖ininWindowOpCLM p κ b‖ *
      ‖BookProof.Phi4.LiveMatrix.toCLin G‖ + ‖ininWindowOp2CLM p κ b‖ :=
    add_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)
  have hmono : ∀ s ∈ Set.Icc (0 : ℝ) t,
      ‖(momContRegCSInnerFriedrichs p κ).op
        ⟨ininWindowResidual p κ b G c s,
          ininWindowResidual_mem_domain p κ b G c s⟩‖ ≤ M := by
    intro s hs
    have h := ininWindowResidual_op_norm_le p κ b G c s
    have hf := ininWindowFactor_le_of_mem_Icc G hs.1 hs.2
    have hfac : ininWindowFactor G s * ‖BookProof.Phi4.LiveMatrix.toCVec c‖ ≤
        ininWindowFactor G t * ‖BookProof.Phi4.LiveMatrix.toCVec c‖ :=
      mul_le_mul_of_nonneg_right hf (norm_nonneg _)
    exact h.trans (mul_le_mul_of_nonneg_left hfac hcoef)
  have hint := intervalIntegral.integral_mono_on ht hint1 hint2 hmono
  calc ∫ s in (0 : ℝ)..t, ‖(momContRegCSInnerFriedrichs p κ).op
        ⟨ininWindowResidual p κ b G c s,
          ininWindowResidual_mem_domain p κ b G c s⟩‖
      ≤ ∫ _ in (0 : ℝ)..t, M := hint
    _ = t * M := by rw [intervalIntegral.integral_const]; simp [smul_eq_mul]

lemma ininWindowResidual_op_continuous (p : Parameters) (κ : ℝ) {m : ℕ}
    (b : Fin m → Fin 20 → QI) (G : BookProof.Phi4.LiveMatrix.Mat m m)
    (c : Fin m → QI) :
    Continuous (fun s : ℝ =>
      (momContRegCSInnerFriedrichs p κ).op
        ⟨ininWindowResidual p κ b G c s,
          ininWindowResidual_mem_domain p κ b G c s⟩) := by
  let M := momContRegCSModel p κ
  let T := momContRegCSInnerFriedrichs p κ
  let coreV : (Fin m → ℂ) →ₗ[ℂ] polyGaussCore (d := 4) :=
    ininWindowCoreLM.comp (ininWindowCoordsLM b)
  let coreVop : (Fin m → ℂ) →ₗ[ℂ] polyGaussCore (d := 4) :=
    (M.innerHamCore).comp coreV
  let rCore : ((Fin m → ℂ) × (Fin m → ℂ)) →ₗ[ℂ] polyGaussCore (d := 4) :=
    (coreV.comp (LinearMap.snd ℂ (Fin m → ℂ) (Fin m → ℂ))) +
      Complex.I • (coreVop.comp (LinearMap.fst ℂ (Fin m → ℂ) (Fin m → ℂ)))
  let rCLM : ((Fin m → ℂ) × (Fin m → ℂ)) →L[ℂ] L2d 4 :=
    LinearMap.toContinuousLinearMap
      ((polyGaussCore (d := 4)).subtype.comp ((M.innerHamCore).comp rCore))
  have hv : Continuous (fun s : ℝ =>
      BookProof.Phi4.LiveMatrix.matrixExpVec G c s) :=
    continuous_iff_continuousAt.mpr fun s =>
      (BookProof.Phi4.LiveMatrix.matrixExpVec_hasDerivAt G c s).continuousAt
  have hv' : Continuous (fun s : ℝ =>
      BookProof.Phi4.LiveMatrix.toCLin G
        (BookProof.Phi4.LiveMatrix.matrixExpVec G c s)) :=
    (BookProof.Phi4.LiveMatrix.toCLin G).continuous.comp hv
  have hcont : Continuous (fun s : ℝ =>
      rCLM (BookProof.Phi4.LiveMatrix.matrixExpVec G c s,
        BookProof.Phi4.LiveMatrix.toCLin G
          (BookProof.Phi4.LiveMatrix.matrixExpVec G c s))) :=
    rCLM.continuous.comp (hv.prodMk hv')
  refine hcont.congr fun s => ?_
  let v := BookProof.Phi4.LiveMatrix.matrixExpVec G c s
  let v' := BookProof.Phi4.LiveMatrix.toCLin G v
  have hcore : ininWindowResidual p κ b G c s =
      (rCore (v, v') : L2d 4) := by
    rfl
  have hsub : (⟨ininWindowResidual p κ b G c s,
        ininWindowResidual_mem_domain p κ b G c s⟩ : T.domain) =
      ⟨(rCore (v, v') : L2d 4), polyGauss_mem_innerFriedrichs p κ (rCore (v, v'))⟩ :=
    Subtype.ext hcore
  calc rCLM (v, v')
      = (((M.innerHamCore (rCore (v, v')) : polyGaussCore (d := 4)) : L2d 4)) := by
          simp [rCLM, rCore, coreV, coreVop]
    _ = (T.op ⟨(rCore (v, v') : L2d 4),
          polyGauss_mem_innerFriedrichs p κ (rCore (v, v'))⟩ : L2d 4) :=
          (polyGauss_op_innerFriedrichs p κ (rCore (v, v'))
            (polyGauss_mem_innerFriedrichs p κ (rCore (v, v')))).symm
    _ = (T.op ⟨ininWindowResidual p κ b G c s,
          ininWindowResidual_mem_domain p κ b G c s⟩ : L2d 4) := by
          rw [hsub]

/-- The complete residual-path data needed by the `IF4` Duhamel wrappers,
for the continuous path obtained from an exported finite-window matrix curve. -/
theorem ininWindow_residual_path_data (p : Parameters) (κ : ℝ) {m : ℕ}
    (b : Fin m → Fin 20 → QI) (G : BookProof.Phi4.LiveMatrix.Mat m m)
    (c : Fin m → QI) (t : ℝ) :
    let T := momContRegCSInnerFriedrichs p κ
    let w : ℝ → L2d 4 := ininWindowPath b G c
    let r : ℝ → L2d 4 := ininWindowResidual p κ b G c
    w 0 ∈ T.domain ∧
    (∀ s ∈ Set.uIcc 0 t, w s ∈ T.domain) ∧
    (∀ s ∈ Set.uIcc 0 t, HasDerivAt w (ininWindowPathDeriv b G c s) s) ∧
    (∀ s ∈ Set.uIcc 0 t, r s = ininWindowPathDeriv b G c s +
      Complex.I • T.op ⟨w s, ininWindowPath_mem_domain p κ b G c s⟩) ∧
    ContinuousOn r (Set.uIcc 0 t) ∧
    (∀ s, r s ∈ T.domain) ∧
    ContinuousOn (fun s =>
      T.op ⟨r s, ininWindowResidual_mem_domain p κ b G c s⟩) (Set.uIcc 0 t) := by
  dsimp only
  refine ⟨ininWindowPath_mem_domain p κ b G c 0, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s hs
    exact ininWindowPath_mem_domain p κ b G c s
  · intro s _
    exact ininWindowPath_hasDerivAt b G c s
  · intro s hs
    simp only [ininWindowResidual, ininWindowPathDeriv]
    have hop : (momContRegCSInnerFriedrichs p κ).op
        ⟨ininWindowPath b G c s,
          ininWindowPath_mem_domain p κ b G c s⟩ =
        ininWindowOpCLM p κ b (BookProof.Phi4.LiveMatrix.matrixExpVec G c s) :=
      ininWindowPath_op_eq p κ b G c s
    rw [hop]
  · exact (ininWindowResidual_continuous p κ b G c).continuousOn
  · intro s
    exact ininWindowResidual_mem_domain p κ b G c s
  · exact (ininWindowResidual_op_continuous p κ b G c).continuousOn

/-- The live `κ = 1` finite-window matrix curve embedded in `L²(ℝ⁴)`. -/
noncomputable def ininKappa1Path (s : ℝ) : L2d 4 :=
  ininWindowPath ininKappa1Basis ininKappa1G ininKappa1c s

/-- The live `κ = 0` finite-window matrix curve embedded in `L²(ℝ⁴)`. -/
noncomputable def ininKappa0Path (s : ℝ) : L2d 4 :=
  ininWindowPath ininKappa0Basis ininKappa0G ininKappa0c s

/-- Residual of the live `κ = 1` embedded matrix curve. -/
noncomputable def ininKappa1Residual (p : Parameters) (s : ℝ) : L2d 4 :=
  ininWindowResidual p 1 ininKappa1Basis ininKappa1G ininKappa1c s

/-- Residual of the live `κ = 0` embedded matrix curve. -/
noncomputable def ininKappa0Residual (p : Parameters) (s : ℝ) : L2d 4 :=
  ininWindowResidual p 0 ininKappa0Basis ininKappa0G ininKappa0c s

/-- Complete residual-path data for the live `κ = 1` embedded curve. -/
theorem ininKappa1_residual_path_data (p : Parameters) (t : ℝ) :
    let T := momContRegCSInnerFriedrichs p 1
    let w : ℝ → L2d 4 := ininKappa1Path
    let r : ℝ → L2d 4 := ininKappa1Residual p
    w 0 ∈ T.domain ∧
    (∀ s ∈ Set.uIcc 0 t, w s ∈ T.domain) ∧
    (∀ s ∈ Set.uIcc 0 t, HasDerivAt w
      (ininWindowPathDeriv ininKappa1Basis ininKappa1G ininKappa1c s) s) ∧
    (∀ s ∈ Set.uIcc 0 t, r s =
      ininWindowPathDeriv ininKappa1Basis ininKappa1G ininKappa1c s +
        Complex.I • T.op ⟨w s,
          ininWindowPath_mem_domain p 1 ininKappa1Basis ininKappa1G ininKappa1c s⟩) ∧
    ContinuousOn r (Set.uIcc 0 t) ∧
    (∀ s, r s ∈ T.domain) ∧
    ContinuousOn (fun s => T.op ⟨r s,
      ininWindowResidual_mem_domain p 1 ininKappa1Basis ininKappa1G ininKappa1c s⟩)
      (Set.uIcc 0 t) :=
  ininWindow_residual_path_data p 1 ininKappa1Basis ininKappa1G ininKappa1c t

/-- Complete residual-path data for the live `κ = 0` embedded curve. -/
theorem ininKappa0_residual_path_data (p : Parameters) (t : ℝ) :
    let T := momContRegCSInnerFriedrichs p 0
    let w : ℝ → L2d 4 := ininKappa0Path
    let r : ℝ → L2d 4 := ininKappa0Residual p
    w 0 ∈ T.domain ∧
    (∀ s ∈ Set.uIcc 0 t, w s ∈ T.domain) ∧
    (∀ s ∈ Set.uIcc 0 t, HasDerivAt w
      (ininWindowPathDeriv ininKappa0Basis ininKappa0G ininKappa0c s) s) ∧
    (∀ s ∈ Set.uIcc 0 t, r s =
      ininWindowPathDeriv ininKappa0Basis ininKappa0G ininKappa0c s +
        Complex.I • T.op ⟨w s,
          ininWindowPath_mem_domain p 0 ininKappa0Basis ininKappa0G ininKappa0c s⟩) ∧
    ContinuousOn r (Set.uIcc 0 t) ∧
    (∀ s, r s ∈ T.domain) ∧
    ContinuousOn (fun s => T.op ⟨r s,
      ininWindowResidual_mem_domain p 0 ininKappa0Basis ininKappa0G ininKappa0c s⟩)
      (Set.uIcc 0 t) :=
  ininWindow_residual_path_data p 0 ininKappa0Basis ininKappa0G ininKappa0c t

lemma csFormExtEquiv_symm_norm_sq_eq_graph
    (p : Parameters) (κ : ℝ)
    (v : (momContRegCSInnerFriedrichs p κ).domain) :
    ‖(csFormExtEquiv p κ).symm
      ⟨v.1, friedrichsDomain_le_formDomain (momContRegCSPosSymOp p κ)
        (by simp [momContRegCSInnerFriedrichs])⟩‖ ^ 2 =
      ‖v.1‖ ^ 2 +
        (inner ℂ v.1 ((momContRegCSInnerFriedrichs p κ).op v) : ℂ).re := by
  let P := momContRegCSPosSymOp p κ
  let T := momContRegCSInnerFriedrichs p κ
  have hv : v.1 ∈ friedrichsDomain P := by
    simp [P, momContRegCSInnerFriedrichs]
  obtain ⟨u, hu⟩ := hv
  let v1 : (BookProof.YangMillsNonAbelianEsa.L2dSpace 4).carrier := v.1
  have hu1 : friedrichsResolvent P u = v1 := hu
  have heq : csFormExtEquiv p κ (formRiesz P u) =
      ⟨friedrichsResolvent P u,
        friedrichsDomain_le_formDomain P (resolvent_mem_friedrichsDomain P u)⟩ := by
    apply Subtype.ext
    simp [csFormExtEquiv, friedrichsResolvent_apply, P]
  have hsub : (⟨v.1, friedrichsDomain_le_formDomain P
        (by simp [P, momContRegCSInnerFriedrichs])⟩ : formDomain P) =
      ⟨friedrichsResolvent P u,
        friedrichsDomain_le_formDomain P (resolvent_mem_friedrichsDomain P u)⟩ := by
    apply Subtype.ext
    exact hu.symm
  have hsymm : (csFormExtEquiv p κ).symm
      ⟨v.1, friedrichsDomain_le_formDomain P
        (by simp [P, momContRegCSInnerFriedrichs])⟩ =
      formRiesz P u := by
    rw [hsub, ← heq, LinearEquiv.symm_apply_apply]
  have hvsub : v = ⟨friedrichsResolvent P u,
      by simpa [P, T, momContRegCSInnerFriedrichs] using
        (show friedrichsResolvent P u ∈ T.domain from by
          simpa [P, T, momContRegCSInnerFriedrichs] using
            resolvent_mem_friedrichsDomain P u)⟩ := by
    apply Subtype.ext
    exact hu.symm
  have hop : (momContRegCSInnerFriedrichs p κ).op v = u - v1 := by
    rw [hvsub]
    have h := friedrichsOp_resolvent P (polyGaussCore_dense (d := 4)) u
    change friedrichsOp P (polyGaussCore_dense (d := 4)) _ = u - v1
    rw [h, hu1]
  calc ‖(csFormExtEquiv p κ).symm
        ⟨v.1, friedrichsDomain_le_formDomain P
          (by simp [P, momContRegCSInnerFriedrichs])⟩‖ ^ 2
      = (inner ℂ (formRiesz P u) (formRiesz P u) : ℂ).re := by
          rw [hsymm]
          exact (re_inner_self _).symm
    _ = (inner ℂ u (formExt P (formRiesz P u)) : ℂ).re := by
          rw [formRiesz_spec]
    _ = (inner ℂ u (friedrichsResolvent P u) : ℂ).re := by
          rw [friedrichsResolvent_apply]
    _ = (inner ℂ u v1 : ℂ).re := by
          rw [hu1]
    _ = (inner ℂ v1 u : ℂ).re := by
          have hconj := inner_conj_symm (𝕜 := ℂ) v1 u
          rw [← hconj, Complex.conj_re]
    _ = (inner ℂ v1 v1 : ℂ).re +
          (inner ℂ v1 (u - v1) : ℂ).re := by
          rw [inner_sub_right, Complex.sub_re]
          ring
    _ = ‖v.1‖ ^ 2 +
          (inner ℂ v.1 ((momContRegCSInnerFriedrichs p κ).op v) : ℂ).re := by
          rw [hop]
          change (inner ℂ v1 v1 : ℂ).re + (inner ℂ v1 (u - v1) : ℂ).re =
            ‖v1‖ ^ 2 + (inner ℂ v1 (u - v1) : ℂ).re
          rw [re_inner_self v1]

lemma ininWindow_stoneU_form_norm_le (p : Parameters) (κ : ℝ) {m : ℕ}
    (b : Fin m → Fin 20 → QI) (G : BookProof.Phi4.LiveMatrix.Mat m m)
    (c : Fin m → QI) (t : ℝ) :
    ‖(csFormExtEquiv p κ).symm
      ⟨(momContRegCSInnerFriedrichs p κ).stoneU t (ininWindowPath b G c 0),
        friedrichsDomain_le_formDomain (momContRegCSPosSymOp p κ)
          (by simpa [momContRegCSInnerFriedrichs] using
            ((momContRegCSInnerFriedrichs p κ).stoneU_mem_domain t
              ⟨ininWindowPath b G c 0,
                ininWindowPath_mem_domain p κ b G c 0⟩))⟩‖ ≤
      ‖BookProof.Phi4.LiveMatrix.toCVec c‖ *
        Real.sqrt (‖ininWindowBasisCLM b‖ ^ 2 +
          ‖ininWindowBasisCLM b‖ * ‖ininWindowOpCLM p κ b‖) := by
  let T := momContRegCSInnerFriedrichs p κ
  let P := momContRegCSPosSymOp p κ
  let ψ := ininWindowPath b G c 0
  let x : T.domain := ⟨ψ, ininWindowPath_mem_domain p κ b G c 0⟩
  let v : T.domain := ⟨T.stoneU t ψ, T.stoneU_mem_domain t x⟩
  have hvnorm : ‖T.stoneU t ψ‖ = ‖ψ‖ := T.norm_stoneU_apply t ψ
  have hinner : (inner ℂ (T.stoneU t ψ) (T.op v) : ℂ) =
      inner ℂ ψ (T.op x) := by
    have hop : T.op v = T.stoneU t (T.op x) := T.stoneU_op t x
    rw [hop]
    exact BookProof.ChapterStoneMeasurable.WeakMeasurableUnitaryGroup.inner_stoneU_map_map
      T t ψ (T.op x)
  have hsqeq : ‖(csFormExtEquiv p κ).symm
      ⟨T.stoneU t ψ, friedrichsDomain_le_formDomain P
        (by simpa [T, P] using T.stoneU_mem_domain t x)⟩‖ ^ 2 =
      ‖ψ‖ ^ 2 + (inner ℂ ψ (T.op x) : ℂ).re := by
    have h0 := csFormExtEquiv_symm_norm_sq_eq_graph p κ v
    calc ‖(csFormExtEquiv p κ).symm
          ⟨T.stoneU t ψ, friedrichsDomain_le_formDomain P
            (by simpa [T, P] using T.stoneU_mem_domain t x)⟩‖ ^ 2
        = ‖T.stoneU t ψ‖ ^ 2 +
            (inner ℂ (T.stoneU t ψ) (T.op v) : ℂ).re := by
            simpa only [P, v] using h0
      _ = ‖ψ‖ ^ 2 + (inner ℂ ψ (T.op x) : ℂ).re := by
            rw [hvnorm, hinner]
  have hre_le : (inner ℂ ψ (T.op x) : ℂ).re ≤ ‖ψ‖ * ‖T.op x‖ :=
    (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
  have hψeq : ψ = ininWindowBasisCLM b
      (BookProof.Phi4.LiveMatrix.toCVec c) := by
    change ininWindowPath b G c 0 = _
    unfold ininWindowPath
    rw [BookProof.Phi4.LiveMatrix.matrixExpVec_zero]
  have hψ : ‖ψ‖ ≤ ‖ininWindowBasisCLM b‖ *
      ‖BookProof.Phi4.LiveMatrix.toCVec c‖ :=
    (by rw [hψeq]; exact (ininWindowBasisCLM b).le_opNorm _)
  have hhop : T.op x = ininWindowOpCLM p κ b
      (BookProof.Phi4.LiveMatrix.toCVec c) := by
    have h := ininWindowPath_op_eq p κ b G c 0
    rw [h, BookProof.Phi4.LiveMatrix.matrixExpVec_zero]
  have hH : ‖T.op x‖ ≤ ‖ininWindowOpCLM p κ b‖ *
      ‖BookProof.Phi4.LiveMatrix.toCVec c‖ :=
    (by rw [hhop]; exact (ininWindowOpCLM p κ b).le_opNorm _)
  let B := ‖ininWindowBasisCLM b‖
  let H := ‖ininWindowOpCLM p κ b‖
  let C := ‖BookProof.Phi4.LiveMatrix.toCVec c‖
  have hB0 : 0 ≤ B := norm_nonneg _
  have hH0 : 0 ≤ H := norm_nonneg _
  have hC0 : 0 ≤ C := norm_nonneg _
  have hBC : 0 ≤ B * C := mul_nonneg hB0 hC0
  have hq : ‖ψ‖ ^ 2 + ‖ψ‖ * ‖T.op x‖ ≤
      (B * C) ^ 2 + (B * C) * (H * C) := by
    have hψ' : ‖ψ‖ ≤ B * C := by simpa only [B, C] using hψ
    have hH' : ‖T.op x‖ ≤ H * C := by simpa only [H, C] using hH
    have hsqψ : ‖ψ‖ ^ 2 ≤ (B * C) ^ 2 := by
      rw [sq, sq]
      exact mul_le_mul hψ' hψ' (norm_nonneg _) hBC
    have hprod : ‖ψ‖ * ‖T.op x‖ ≤ (B * C) * (H * C) :=
      mul_le_mul hψ' hH' (norm_nonneg _) hBC
    exact add_le_add hsqψ hprod
  have hinside : 0 ≤ B ^ 2 + B * H := add_nonneg (sq_nonneg _) (mul_nonneg hB0 hH0)
  have hRnonneg : 0 ≤ C * Real.sqrt (B ^ 2 + B * H) :=
    mul_nonneg hC0 (Real.sqrt_nonneg _)
  have hsqR : (C * Real.sqrt (B ^ 2 + B * H)) ^ 2 =
      (B * C) ^ 2 + (B * C) * (H * C) := by
    rw [mul_pow, Real.sq_sqrt hinside]
    ring
  have htarget : ‖(csFormExtEquiv p κ).symm
      ⟨T.stoneU t ψ, friedrichsDomain_le_formDomain P
        (by simpa [T, P] using T.stoneU_mem_domain t x)⟩‖ ≤
      Real.sqrt (‖ψ‖ ^ 2 + ‖ψ‖ * ‖T.op x‖) := by
    have hnonneg : 0 ≤ ‖(csFormExtEquiv p κ).symm
        ⟨T.stoneU t ψ, friedrichsDomain_le_formDomain P
          (by simpa [T, P] using T.stoneU_mem_domain t x)⟩‖ := norm_nonneg _
    calc ‖(csFormExtEquiv p κ).symm
          ⟨T.stoneU t ψ, friedrichsDomain_le_formDomain P
            (by simpa [T, P] using T.stoneU_mem_domain t x)⟩‖
        = Real.sqrt (‖(csFormExtEquiv p κ).symm
            ⟨T.stoneU t ψ, friedrichsDomain_le_formDomain P
              (by simpa [T, P] using T.stoneU_mem_domain t x)⟩‖ ^ 2) :=
            (Real.sqrt_sq hnonneg).symm
      _ ≤ Real.sqrt (‖ψ‖ ^ 2 + ‖ψ‖ * ‖T.op x‖) := by
            exact Real.sqrt_le_sqrt (by linarith [hsqeq, hre_le])
  calc ‖(csFormExtEquiv p κ).symm
        ⟨T.stoneU t ψ, friedrichsDomain_le_formDomain P
          (by simpa [T, P] using T.stoneU_mem_domain t x)⟩‖
      ≤ Real.sqrt (‖ψ‖ ^ 2 + ‖ψ‖ * ‖T.op x‖) := htarget
    _ ≤ Real.sqrt ((B * C) ^ 2 + (B * C) * (H * C)) :=
        Real.sqrt_le_sqrt hq
    _ ≤ Real.sqrt ((C * Real.sqrt (B ^ 2 + B * H)) ^ 2) := by
        rw [hsqR]
    _ = C * Real.sqrt (B ^ 2 + B * H) := Real.sqrt_sq hRnonneg

noncomputable def ininKappa1FormBound (p : Parameters) : ℝ :=
  ‖BookProof.Phi4.LiveMatrix.toCVec ininKappa1c‖ *
    Real.sqrt (‖ininWindowBasisCLM ininKappa1Basis‖ ^ 2 +
      ‖ininWindowBasisCLM ininKappa1Basis‖ *
        ‖ininWindowOpCLM p 1 ininKappa1Basis‖)

noncomputable def ininKappa0FormBound (p : Parameters) : ℝ :=
  ‖BookProof.Phi4.LiveMatrix.toCVec ininKappa0c‖ *
    Real.sqrt (‖ininWindowBasisCLM ininKappa0Basis‖ ^ 2 +
      ‖ininWindowBasisCLM ininKappa0Basis‖ *
        ‖ininWindowOpCLM p 0 ininKappa0Basis‖)

lemma ininKappa1_form_norm_bound (p : Parameters) (t : ℝ) :
    ‖(csFormExtEquiv p 1).symm
      ⟨momContRegCSInnerFlow p 1 t (ininKappa1Path 0),
        friedrichsDomain_le_formDomain (momContRegCSPosSymOp p 1)
          (by simpa [momContRegCSInnerFriedrichs] using
            ((momContRegCSInnerFriedrichs p 1).stoneU_mem_domain t
              ⟨ininKappa1Path 0,
                ininWindowPath_mem_domain p 1 ininKappa1Basis ininKappa1G
                  ininKappa1c 0⟩))⟩‖ ≤
      ininKappa1FormBound p := by
  simpa only [ininKappa1FormBound, ininKappa1Path, momContRegCSInnerFlow] using
    ininWindow_stoneU_form_norm_le p 1 ininKappa1Basis ininKappa1G ininKappa1c t

lemma ininKappa0_form_norm_bound (p : Parameters) (t : ℝ) :
    ‖(csFormExtEquiv p 0).symm
      ⟨momContRegCSInnerFlow p 0 t (ininKappa0Path 0),
        friedrichsDomain_le_formDomain (momContRegCSPosSymOp p 0)
          (by simpa [momContRegCSInnerFriedrichs] using
            ((momContRegCSInnerFriedrichs p 0).stoneU_mem_domain t
              ⟨ininKappa0Path 0,
                ininWindowPath_mem_domain p 0 ininKappa0Basis ininKappa0G
                  ininKappa0c 0⟩))⟩‖ ≤
      ininKappa0FormBound p := by
  simpa only [ininKappa0FormBound, ininKappa0Path, momContRegCSInnerFlow] using
    ininWindow_stoneU_form_norm_le p 0 ininKappa0Basis ininKappa0G ininKappa0c t

noncomputable def ininResidualNormBound (p : Parameters) (κ : ℝ) {m : ℕ}
    (b : Fin m → Fin 20 → QI) (G : BookProof.Phi4.LiveMatrix.Mat m m)
    (c : Fin m → QI) (t : ℝ) : ℝ :=
  t * ((‖ininWindowBasisCLM b‖ * ‖BookProof.Phi4.LiveMatrix.toCLin G‖ +
    ‖ininWindowOpCLM p κ b‖) *
    (ininWindowFactor G t * ‖BookProof.Phi4.LiveMatrix.toCVec c‖))

noncomputable def ininResidualOpNormBound (p : Parameters) (κ : ℝ) {m : ℕ}
    (b : Fin m → Fin 20 → QI) (G : BookProof.Phi4.LiveMatrix.Mat m m)
    (c : Fin m → QI) (t : ℝ) : ℝ :=
  t * ((‖ininWindowOpCLM p κ b‖ * ‖BookProof.Phi4.LiveMatrix.toCLin G‖ +
    ‖ininWindowOp2CLM p κ b‖) *
    (ininWindowFactor G t * ‖BookProof.Phi4.LiveMatrix.toCVec c‖))

/-- The live field-shift defect norm. -/
noncomputable def ininLiveFieldShiftDefect (p : Parameters) (t : ℝ) : ℝ :=
  ‖((inner ℂ (momContRegCSInnerFlow p 1 t (ininKappa1Path 0))
          (csFieldFormDomain p 1 (by norm_num : (1 : ℝ) ≠ 0)
            ⟨momContRegCSInnerFlow p 1 t (ininKappa1Path 0),
              friedrichsDomain_le_formDomain (momContRegCSPosSymOp p 1)
                (by simpa [momContRegCSInnerFriedrichs] using
                  ((momContRegCSInnerFriedrichs p 1).stoneU_mem_domain t
                    ⟨ininKappa1Path 0,
                      ininWindowPath_mem_domain p 1 ininKappa1Basis ininKappa1G
                        ininKappa1c 0⟩))⟩) : ℂ) -
        (inner ℂ (momContRegCSInnerFlow p 0 t (ininKappa0Path 0))
          (zeroFieldFormDomain p
            ⟨momContRegCSInnerFlow p 0 t (ininKappa0Path 0),
              friedrichsDomain_le_formDomain (momContRegCSPosSymOp p 0)
                (by simpa [momContRegCSInnerFriedrichs] using
                  ((momContRegCSInnerFriedrichs p 0).stoneU_mem_domain t
                    ⟨ininKappa0Path 0,
                      ininWindowPath_mem_domain p 0 ininKappa0Basis ininKappa0G
                        ininKappa0c 0⟩))⟩) : ℂ)) -
      ((inner ℂ (ininKappa1Path t)
          (csFieldFormDomain p 1 (by norm_num : (1 : ℝ) ≠ 0)
            ⟨ininKappa1Path t,
              friedrichsDomain_le_formDomain (momContRegCSPosSymOp p 1)
                (by simpa [momContRegCSInnerFriedrichs] using
                  (ininWindowPath_mem_domain p 1 ininKappa1Basis ininKappa1G
                    ininKappa1c t))⟩) : ℂ) -
        (inner ℂ (ininKappa0Path t)
          (zeroFieldFormDomain p
            ⟨ininKappa0Path t,
              friedrichsDomain_le_formDomain (momContRegCSPosSymOp p 0)
                (by simpa [momContRegCSInnerFriedrichs] using
                  (ininWindowPath_mem_domain p 0 ininKappa0Basis ininKappa0G
                    ininKappa0c t))⟩) : ℂ))‖

/-- The residual bound from the live shift theorem. -/
noncomputable def ininLiveFieldShiftResidualBound (p : Parameters) (t : ℝ) : ℝ :=
  (Real.sqrt 2 / |(1 : ℝ)|) *
        ((‖ininKappa1Path 0 - ininKappa1Path 0‖ +
            ∫ s in (0 : ℝ)..t, ‖ininKappa1Residual p s‖) * ininKappa1FormBound p +
          ‖ininKappa1Path t‖ *
            ((‖(momContRegCSInnerFriedrichs p 1).op
                ⟨ininKappa1Path 0 - ininKappa1Path 0,
                  (momContRegCSInnerFriedrichs p 1).domain.sub_mem
                    (ininWindowPath_mem_domain p 1 ininKappa1Basis ininKappa1G
                      ininKappa1c 0)
                    (ininWindowPath_mem_domain p 1 ininKappa1Basis ininKappa1G
                      ininKappa1c 0)⟩‖ +
              ∫ s in (0 : ℝ)..t,
                ‖(momContRegCSInnerFriedrichs p 1).op
                  ⟨ininKappa1Residual p s,
                    ininWindowResidual_mem_domain p 1 ininKappa1Basis
                      ininKappa1G ininKappa1c s⟩‖) +
              (‖ininKappa1Path 0 - ininKappa1Path 0‖ +
                ∫ s in (0 : ℝ)..t, ‖ininKappa1Residual p s‖))) +
        momContFieldCoeff p *
        ((‖ininKappa0Path 0 - ininKappa0Path 0‖ +
            ∫ s in (0 : ℝ)..t, ‖ininKappa0Residual p s‖) * ininKappa0FormBound p +
          ‖ininKappa0Path t‖ *
            ((‖(momContRegCSInnerFriedrichs p 0).op
                ⟨ininKappa0Path 0 - ininKappa0Path 0,
                  (momContRegCSInnerFriedrichs p 0).domain.sub_mem
                    (ininWindowPath_mem_domain p 0 ininKappa0Basis ininKappa0G
                      ininKappa0c 0)
                    (ininWindowPath_mem_domain p 0 ininKappa0Basis ininKappa0G
                      ininKappa0c 0)⟩‖ +
              ∫ s in (0 : ℝ)..t,
                ‖(momContRegCSInnerFriedrichs p 0).op
                  ⟨ininKappa0Residual p s,
                    ininWindowResidual_mem_domain p 0 ininKappa0Basis
                      ininKappa0G ininKappa0c s⟩‖) +
              (‖ininKappa0Path 0 - ininKappa0Path 0‖ +
                ∫ s in (0 : ℝ)..t, ‖ininKappa0Residual p s‖)))

/-- The closed finite-window residual bound. -/
noncomputable def ininLiveFieldShiftClosedBound (p : Parameters) (t : ℝ) : ℝ :=
  (Real.sqrt 2 / |(1 : ℝ)|) *
        (ininResidualNormBound p 1 ininKappa1Basis ininKappa1G ininKappa1c t *
            ininKappa1FormBound p +
          ‖ininKappa1Path t‖ *
            (ininResidualOpNormBound p 1 ininKappa1Basis ininKappa1G ininKappa1c t +
              ininResidualNormBound p 1 ininKappa1Basis ininKappa1G ininKappa1c t)) +
        momContFieldCoeff p *
        (ininResidualNormBound p 0 ininKappa0Basis ininKappa0G ininKappa0c t *
            ininKappa0FormBound p +
          ‖ininKappa0Path t‖ *
            (ininResidualOpNormBound p 0 ininKappa0Basis ininKappa0G ininKappa0c t +
              ininResidualNormBound p 0 ininKappa0Basis ininKappa0G ininKappa0c t))

/-- **Live field-shift residual bound.**  Plug the two embedded live finite-window
paths into `momContRegCS_field_shift_formDomain_zero_error_le_residual`.  All
SIRK residual-path hypotheses are discharged by the `ininKappa1` and `ininKappa0`
data theorems, and the two exact-flow form norms are bounded by
`ininKappa1FormBound p` and `ininKappa0FormBound p`. -/
theorem momContRegCS_field_shift_live_residual_error_le
    (p : Parameters) (t : ℝ) (ht : 0 ≤ t) :
    ininLiveFieldShiftDefect p t ≤ ininLiveFieldShiftResidualBound p t := by
  have h1 := ininKappa1_residual_path_data p t
  have h0 := ininKappa0_residual_path_data p t
  dsimp only at h1 h0
  rcases h1 with ⟨hψ₁, hw₁_dom, hw₁_deriv, hr₁_eq, hr₁_cont, hr₁_dom, hTr₁_cont⟩
  rcases h0 with ⟨hψ₀, hw₀_dom, hw₀_deriv, hr₀_eq, hr₀_cont, hr₀_dom, hTr₀_cont⟩
  exact momContRegCS_field_shift_formDomain_zero_error_le_residual p 1
    (by norm_num : (1 : ℝ) ≠ 0) t ht (ininKappa1Path 0)
    hψ₁ hw₁_dom hw₁_deriv hr₁_eq hr₁_cont hr₁_dom hTr₁_cont
    (ininKappa1_form_norm_bound p t)
    (ininKappa0Path 0) hψ₀ hw₀_dom hw₀_deriv hr₀_eq hr₀_cont hr₀_dom hTr₀_cont
    (ininKappa0_form_norm_bound p t)

set_option maxHeartbeats 1000000 in
-- Unfolding both residual bound definitions traverses large norm expressions.
/-- Substitute the explicit residual integral bounds into the live residual bound. -/
theorem ininLiveFieldShiftResidualBound_le_closed
    (p : Parameters) (t : ℝ) (ht : 0 ≤ t) :
    ininLiveFieldShiftResidualBound p t ≤ ininLiveFieldShiftClosedBound p t := by
  unfold ininLiveFieldShiftResidualBound ininLiveFieldShiftClosedBound
  have hInt1 := ininWindowResidual_integral_le p 1 ininKappa1Basis ininKappa1G
    ininKappa1c t ht
  have hOp1 := ininWindowResidual_op_integral_le p 1 ininKappa1Basis ininKappa1G
    ininKappa1c t ht
  have hInt0 := ininWindowResidual_integral_le p 0 ininKappa0Basis ininKappa0G
    ininKappa0c t ht
  have hOp0 := ininWindowResidual_op_integral_le p 0 ininKappa0Basis ininKappa0G
    ininKappa0c t ht
  have hq1 : (⟨ininKappa1Path 0 - ininKappa1Path 0,
      (momContRegCSInnerFriedrichs p 1).domain.sub_mem
        (ininWindowPath_mem_domain p 1 ininKappa1Basis ininKappa1G ininKappa1c 0)
        (ininWindowPath_mem_domain p 1 ininKappa1Basis ininKappa1G ininKappa1c 0)⟩ :
      (momContRegCSInnerFriedrichs p 1).domain) = 0 := by
    apply Subtype.ext
    simp
  have hq1op : (momContRegCSInnerFriedrichs p 1).op
      ⟨ininKappa1Path 0 - ininKappa1Path 0,
        (momContRegCSInnerFriedrichs p 1).domain.sub_mem
          (ininWindowPath_mem_domain p 1 ininKappa1Basis ininKappa1G ininKappa1c 0)
          (ininWindowPath_mem_domain p 1 ininKappa1Basis ininKappa1G ininKappa1c 0)⟩ = 0 := by
    rw [hq1, map_zero]
  have hq0 : (⟨ininKappa0Path 0 - ininKappa0Path 0,
      (momContRegCSInnerFriedrichs p 0).domain.sub_mem
        (ininWindowPath_mem_domain p 0 ininKappa0Basis ininKappa0G ininKappa0c 0)
        (ininWindowPath_mem_domain p 0 ininKappa0Basis ininKappa0G ininKappa0c 0)⟩ :
      (momContRegCSInnerFriedrichs p 0).domain) = 0 := by
    apply Subtype.ext
    simp
  have hq0op : (momContRegCSInnerFriedrichs p 0).op
      ⟨ininKappa0Path 0 - ininKappa0Path 0,
        (momContRegCSInnerFriedrichs p 0).domain.sub_mem
          (ininWindowPath_mem_domain p 0 ininKappa0Basis ininKappa0G ininKappa0c 0)
          (ininWindowPath_mem_domain p 0 ininKappa0Basis ininKappa0G ininKappa0c 0)⟩ = 0 := by
    rw [hq0, map_zero]
  have hI1 : ∫ s in (0 : ℝ)..t, ‖ininKappa1Residual p s‖ ≤
      ininResidualNormBound p 1 ininKappa1Basis ininKappa1G ininKappa1c t := by
    exact hInt1
  have hIop1 : ∫ s in (0 : ℝ)..t,
      ‖(momContRegCSInnerFriedrichs p 1).op
        ⟨ininKappa1Residual p s,
          ininWindowResidual_mem_domain p 1 ininKappa1Basis ininKappa1G ininKappa1c s⟩‖ ≤
      ininResidualOpNormBound p 1 ininKappa1Basis ininKappa1G ininKappa1c t := by
    exact hOp1
  have hI0 : ∫ s in (0 : ℝ)..t, ‖ininKappa0Residual p s‖ ≤
      ininResidualNormBound p 0 ininKappa0Basis ininKappa0G ininKappa0c t := by
    exact hInt0
  have hIop0 : ∫ s in (0 : ℝ)..t,
      ‖(momContRegCSInnerFriedrichs p 0).op
        ⟨ininKappa0Residual p s,
          ininWindowResidual_mem_domain p 0 ininKappa0Basis ininKappa0G ininKappa0c s⟩‖ ≤
      ininResidualOpNormBound p 0 ininKappa0Basis ininKappa0G ininKappa0c t := by
    exact hOp0
  rw [hq1op, hq0op]
  simp only [norm_zero, sub_self, zero_add]
  have hB1 : 0 ≤ ininKappa1FormBound p := by
    unfold ininKappa1FormBound
    positivity
  have hB0 : 0 ≤ ininKappa0FormBound p := by
    unfold ininKappa0FormBound
    positivity
  have hq : 0 ≤ Real.sqrt 2 / |(1 : ℝ)| := by positivity
  have hC0 := momContFieldCoeff_nonneg p
  gcongr

/-- **Closed live field-shift residual bound.**  Substitute
`ininWindowResidual_integral_le` and `ininWindowResidual_op_integral_le` into
`momContRegCS_field_shift_live_residual_error_le`: every residual integral is
bounded by the explicit finite-window norms in `ininResidualNormBound` and
`ininResidualOpNormBound`. -/
theorem momContRegCS_field_shift_live_residual_closed_le
    (p : Parameters) (t : ℝ) (ht : 0 ≤ t) :
    ininLiveFieldShiftDefect p t ≤ ininLiveFieldShiftClosedBound p t := by
  exact (momContRegCS_field_shift_live_residual_error_le p t ht).trans
    (ininLiveFieldShiftResidualBound_le_closed p t ht)

open Matrix
open scoped Matrix.Norms.Operator

/-- Complex matrix quadratic form `v^* F v` at the exponential vector `v = e^{tG} c`. -/
noncomputable def ininExportQuad {m : ℕ}
    (F G : BookProof.Phi4.LiveMatrix.Mat m m) (c : Fin m → QI) (s : ℝ) : ℂ :=
  dotProduct (star (BookProof.Phi4.LiveMatrix.matrixExpVec G c s))
    (Matrix.mulVec (BookProof.Phi4.LiveMatrix.toCMat F)
      (BookProof.Phi4.LiveMatrix.matrixExpVec G c s))

/-- Complex matrix quadratic form `v^* F v` at the rational Taylor vector. -/
noncomputable def ininTaylorQuad {m : ℕ}
    (F G : BookProof.Phi4.LiveMatrix.Mat m m) (c : Fin m → QI)
    (t : ℚ) (d : ℕ) : ℂ :=
  dotProduct (star (BookProof.Phi4.LiveMatrix.toCVec (ininTaylorVec G c t d)))
    (Matrix.mulVec (BookProof.Phi4.LiveMatrix.toCMat F)
      (BookProof.Phi4.LiveMatrix.toCVec (ininTaylorVec G c t d)))

lemma toCVec_ininTaylorVec {m : ℕ} (G : BookProof.Phi4.LiveMatrix.Mat m m)
    (c : Fin m → QI) (t : ℚ) (d : ℕ) :
    BookProof.Phi4.LiveMatrix.toCVec (ininTaylorVec G c t d) =
      BookProof.Phi4.LiveMatrix.matrixTaylorVec G c (t : ℝ) d := by
  unfold ininTaylorVec BookProof.Phi4.LiveMatrix.matrixTaylorVec
  rw [← BookProof.Phi4.LiveMatrix.toCMat_mulVec_toCVec]
  have hp : ininTaylorPoly G t d =
      BookProof.Phi4.LiveMatrix.taylorPoly G t d := rfl
  rw [hp, BookProof.Phi4.LiveMatrix.toCMat_taylorPoly,
    BookProof.Phi4.LiveMatrix.matrixTaylorVecC_eq_mulVec]
  rfl

lemma norm_dotProduct_star_le {m : ℕ} (u w : Fin m → ℂ) :
    ‖dotProduct (star u) w‖ ≤ (m : ℝ) * ‖u‖ * ‖w‖ := by
  rw [dotProduct]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ i : Fin m, ‖star u i * w i‖
      ≤ ∑ i : Fin m, ‖u‖ * ‖w‖ := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [Pi.star_apply, norm_mul, norm_star]
        exact mul_le_mul (norm_le_pi_norm u i) (norm_le_pi_norm w i)
          (norm_nonneg _) (norm_nonneg u)
    _ = (m : ℝ) * ‖u‖ * ‖w‖ := by
        simp [Finset.card_univ, Fintype.card_fin]
        ring

lemma ininExportQuad_sub_taylor_le {m : ℕ}
    (F G : BookProof.Phi4.LiveMatrix.Mat m m) (c : Fin m → QI)
    (t : ℚ) (d : ℕ) {BF Rv Bve : ℝ}
    (hF : ‖BookProof.Phi4.LiveMatrix.toCLin F‖ ≤ BF)
    (hR : ‖BookProof.Phi4.LiveMatrix.matrixExpVec G c (t : ℝ) -
      BookProof.Phi4.LiveMatrix.matrixTaylorVec G c (t : ℝ) d‖ ≤ Rv)
    (hVe : ‖BookProof.Phi4.LiveMatrix.matrixExpVec G c (t : ℝ)‖ ≤ Bve) :
    ‖ininExportQuad F G c (t : ℝ) - ininTaylorQuad F G c t d‖ ≤
      (m : ℝ) * BF * Rv * (2 * Bve + Rv) := by
  unfold ininExportQuad ininTaylorQuad
  rw [toCVec_ininTaylorVec]
  set ve := BookProof.Phi4.LiveMatrix.matrixExpVec G c (t : ℝ) with hve
  set vt := BookProof.Phi4.LiveMatrix.matrixTaylorVec G c (t : ℝ) d with hvt
  set A := BookProof.Phi4.LiveMatrix.toCMat F with hA
  have hsplit :
      star ve ⬝ᵥ (A *ᵥ ve) - star vt ⬝ᵥ (A *ᵥ vt) =
      star (ve - vt) ⬝ᵥ (A *ᵥ ve) +
        star vt ⬝ᵥ (A *ᵥ (ve - vt)) := by
    simp [Matrix.mulVec, dotProduct, Pi.sub_apply, Finset.sum_sub_distrib,
      mul_sub, sub_mul]
  rw [hsplit]
  have hdot : ∀ u w : Fin m → ℂ,
      ‖star u ⬝ᵥ (A *ᵥ w)‖ ≤ (m : ℝ) * BF * ‖u‖ * ‖w‖ := by
    intro u w
    have hAw : ‖A *ᵥ w‖ ≤ BF * ‖w‖ := by
      have hop := (BookProof.Phi4.LiveMatrix.toCLin F).le_opNorm w
      calc ‖A *ᵥ w‖ = ‖BookProof.Phi4.LiveMatrix.toCLin F w‖ := rfl
        _ ≤ ‖BookProof.Phi4.LiveMatrix.toCLin F‖ * ‖w‖ := hop
        _ ≤ BF * ‖w‖ := mul_le_mul_of_nonneg_right hF (norm_nonneg w)
    calc ‖star u ⬝ᵥ (A *ᵥ w)‖
        ≤ (m : ℝ) * ‖u‖ * ‖A *ᵥ w‖ :=
          norm_dotProduct_star_le u (A *ᵥ w)
      _ ≤ (m : ℝ) * ‖u‖ * (BF * ‖w‖) := by
          exact mul_le_mul_of_nonneg_left hAw
            (mul_nonneg (Nat.cast_nonneg m) (norm_nonneg u))
      _ = (m : ℝ) * BF * ‖u‖ * ‖w‖ := by ring
  have h1 := hdot (ve - vt) ve
  have h2 := hdot vt (ve - vt)
  have hsum : ‖star (ve - vt) ⬝ᵥ (A *ᵥ ve)‖ +
      ‖star vt ⬝ᵥ (A *ᵥ (ve - vt))‖ ≤
      (m : ℝ) * BF * Rv * (2 * Bve + Rv) := by
    have hve_le : ‖ve‖ ≤ Bve := by simpa [hve] using hVe
    have hdiff_le : ‖ve - vt‖ ≤ Rv := by simpa [hve, hvt] using hR
    have hBF0 : 0 ≤ BF := le_trans (norm_nonneg _) hF
    have hBve0 : 0 ≤ Bve := le_trans (norm_nonneg _) hve_le
    have hvt_le : ‖vt‖ ≤ Bve + Rv := by
      calc ‖vt‖ = ‖ve - (ve - vt)‖ := by abel_nf
        _ ≤ ‖ve‖ + ‖ve - vt‖ := norm_sub_le _ _
        _ ≤ Bve + Rv := add_le_add hve_le hdiff_le
    have hne : 0 ≤ Rv := le_trans (norm_nonneg _) hdiff_le
    have hm0 : (0 : ℝ) ≤ (m : ℝ) := by positivity
    have h1' : ‖star (ve - vt) ⬝ᵥ (A *ᵥ ve)‖ ≤
        (m : ℝ) * BF * Rv * Bve := by
      refine h1.trans ?_
      gcongr
    have h2' : ‖star vt ⬝ᵥ (A *ᵥ (ve - vt))‖ ≤
        (m : ℝ) * BF * (Bve + Rv) * Rv := by
      refine h2.trans ?_
      gcongr
    calc ‖star (ve - vt) ⬝ᵥ (A *ᵥ ve)‖ +
          ‖star vt ⬝ᵥ (A *ᵥ (ve - vt))‖
        ≤ (m : ℝ) * BF * Rv * Bve +
          (m : ℝ) * BF * (Bve + Rv) * Rv := add_le_add h1' h2'
      _ = (m : ℝ) * BF * Rv * (2 * Bve + Rv) := by ring
  exact (norm_add_le _ _).trans hsum

def reImAbsRow {m n : ℕ}
    (A : BookProof.Phi4.LiveMatrix.Mat m n) (i : Fin m) : ℚ :=
  ∑ j : Fin n, (|(A i j).re| + |(A i j).im|)

lemma linfty_norm_toCMat_le_of_reImRow {m n : ℕ}
    (A : BookProof.Phi4.LiveMatrix.Mat m n) {R : ℚ} (hR0 : 0 ≤ R)
    (hR : ∀ i, reImAbsRow A i ≤ R) :
    ‖BookProof.Phi4.LiveMatrix.toCMat A‖ ≤ (R : ℝ) := by
  rw [Matrix.linfty_opNorm_def]
  let B : NNReal := ⟨(R : ℝ), by exact_mod_cast hR0⟩
  change (((Finset.univ.sup fun i =>
      ∑ j, ‖BookProof.Phi4.LiveMatrix.toCMat A i j‖₊) : NNReal) : ℝ) ≤ (B : ℝ)
  rw [NNReal.coe_le_coe]
  apply Finset.sup_le
  intro i _
  rw [← NNReal.coe_le_coe]
  simp only [NNReal.coe_sum, coe_nnnorm, B, NNReal.coe_mk]
  have hrow : ∑ j : Fin n,
      ‖BookProof.Phi4.LiveMatrix.toCMat A i j‖ ≤ (R : ℝ) := by
    calc ∑ j : Fin n, ‖BookProof.Phi4.LiveMatrix.toCMat A i j‖
        ≤ ∑ j : Fin n, (|(A i j).re| + |(A i j).im| : ℝ) := by
          refine Finset.sum_le_sum fun j _ => ?_
          simp only [BookProof.Phi4.LiveMatrix.toCMat,
            BookProof.Phi4.MomRankTwo.toCMat, Matrix.map_apply]
          have h := Complex.norm_le_abs_re_add_abs_im
            (BookProof.Phi4.MomRankTwo.toComplex (A i j))
          simpa [toComplex_re, toComplex_im] using h
      _ = ((reImAbsRow A i : ℚ) : ℝ) := by
          simp [reImAbsRow]
      _ ≤ (R : ℝ) := by exact_mod_cast hR i
  exact hrow

theorem ininKappa1G_reImRow_le :
    ∀ i : Fin 5, reImAbsRow ininKappa1G i ≤ 69 := by
  decide +kernel

theorem ininKappa0G_reImRow_le :
    ∀ i : Fin 5, reImAbsRow ininKappa0G i ≤ 61 := by
  decide +kernel

theorem ininKappa1F_reImRow_le :
    ∀ i : Fin 5, reImAbsRow ininKappa1F i ≤ 6 := by
  decide +kernel

theorem ininKappa0F_reImRow_le :
    ∀ i : Fin 5, reImAbsRow ininKappa0F i ≤ 6 := by
  decide +kernel

theorem ininKappa1c_frobSq_le :
    BookProof.Phi4.LiveMatrix.frobSqVec ininKappa1c ≤ 2 := by
  decide +kernel

theorem ininKappa0c_frobSq_le :
    BookProof.Phi4.LiveMatrix.frobSqVec ininKappa0c ≤ 2 := by
  decide +kernel

lemma inin_exp_69_20_le_55 : Real.exp (69 / 20 : ℝ) ≤ 55 := by
  have hle : (69 / 20 : ℝ) ≤ 4 := by norm_num
  have h := Real.exp_le_exp.mpr hle
  have h4 : Real.exp 4 ≤ 55 := by
    have he : Real.exp 4 = (Real.exp 1) ^ 4 := by
      rw [show (4 : ℝ) = 1 + 1 + 1 + 1 by norm_num,
        Real.exp_add, Real.exp_add, Real.exp_add]
      ring
    rw [he]
    have h1 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
    have h2 : (Real.exp 1) ^ 4 ≤ (2.7182818286 : ℝ) ^ 4 :=
      pow_le_pow_left₀ (le_of_lt (Real.exp_pos 1)) (le_of_lt h1) 4
    have h3 : (2.7182818286 : ℝ) ^ 4 < 55 := by norm_num
    linarith
  exact h.trans h4

set_option maxHeartbeats 1000000 in
-- reason: numeric Taylor remainder bound with rational entry norm estimates.
lemma inin_taylor_remainder_and_norm_le {m : ℕ}
    (G : BookProof.Phi4.LiveMatrix.Mat m m) (c : Fin m → QI)
    (hG : ‖BookProof.Phi4.LiveMatrix.toCLin G‖ ≤ 69)
    (hc : ‖BookProof.Phi4.LiveMatrix.toCVec c‖ ≤ 2) :
    ‖BookProof.Phi4.LiveMatrix.matrixExpVec G c (1 / 20 : ℝ) -
      BookProof.Phi4.LiveMatrix.matrixTaylorVec G c (1 / 20 : ℝ) 22‖ ≤
      1 / 50000000 ∧
    ‖BookProof.Phi4.LiveMatrix.matrixExpVec G c (1 / 20 : ℝ)‖ ≤ 400 := by
  constructor
  · have hrem := BookProof.Phi4.norm_apply_exp_sub_taylor_le
      (BookProof.Phi4.LiveMatrix.toCLin G) (1 / 20 : ℝ) 22
      (BookProof.Phi4.LiveMatrix.toCVec c)
    have hx_abs : |(1 / 20 : ℝ)| = 1 / 20 := by norm_num
    have hx : ‖BookProof.Phi4.LiveMatrix.toCLin G‖ *
        |(1 / 20 : ℝ)| ≤ 69 / 20 := by
      rw [hx_abs]
      calc ‖BookProof.Phi4.LiveMatrix.toCLin G‖ * (1 / 20 : ℝ)
          ≤ 69 * (1 / 20 : ℝ) :=
            mul_le_mul_of_nonneg_right hG (by norm_num)
        _ = 69 / 20 := by norm_num
    have hexp : Real.exp (‖BookProof.Phi4.LiveMatrix.toCLin G‖ *
        |(1 / 20 : ℝ)|) ≤ 55 :=
      (Real.exp_le_exp.mpr hx).trans (by simpa using inin_exp_69_20_le_55)
    have hbase_nonneg : 0 ≤
        ‖BookProof.Phi4.LiveMatrix.toCLin G‖ * |(1 / 20 : ℝ)| :=
      mul_nonneg (norm_nonneg _) (abs_nonneg _)
    have hpow : (‖BookProof.Phi4.LiveMatrix.toCLin G‖ *
        |(1 / 20 : ℝ)|) ^ (22 + 1) ≤ (69 / 20 : ℝ) ^ (22 + 1) :=
      pow_le_pow_left₀ hbase_nonneg hx (22 + 1)
    have hpow' : (‖BookProof.Phi4.LiveMatrix.toCLin G‖ *
        |(1 / 20 : ℝ)|) ^ (22 + 1) /
        ((22 + 1).factorial : ℝ) ≤
        (69 / 20 : ℝ) ^ (22 + 1) / ((22 + 1).factorial : ℝ) :=
      div_le_div_of_nonneg_right hpow (by positivity)
    have h1 : (‖BookProof.Phi4.LiveMatrix.toCLin G‖ *
        |(1 / 20 : ℝ)|) ^ (22 + 1) /
        ((22 + 1).factorial : ℝ) *
        Real.exp (‖BookProof.Phi4.LiveMatrix.toCLin G‖ *
          |(1 / 20 : ℝ)|) ≤
        (69 / 20 : ℝ) ^ (22 + 1) / ((22 + 1).factorial : ℝ) * 55 :=
      mul_le_mul hpow' hexp (Real.exp_nonneg _) (by positivity)
    have h2 := mul_le_mul h1 hc (norm_nonneg _) (by positivity)
    refine hrem.trans (h2.trans ?_)
    norm_num
  · have h := BookProof.Phi4.LiveMatrix.matrixExpVec_norm_le G c (1 / 20 : ℝ)
    have hx_abs : |(1 / 20 : ℝ)| = 1 / 20 := by norm_num
    have hx : ‖BookProof.Phi4.LiveMatrix.toCLin G‖ *
        |(1 / 20 : ℝ)| ≤ 69 / 20 := by
      rw [hx_abs]
      calc ‖BookProof.Phi4.LiveMatrix.toCLin G‖ * (1 / 20 : ℝ)
          ≤ 69 * (1 / 20 : ℝ) :=
            mul_le_mul_of_nonneg_right hG (by norm_num)
        _ = 69 / 20 := by norm_num
    have hexp : Real.exp (‖BookProof.Phi4.LiveMatrix.toCLin G‖ *
        |(1 / 20 : ℝ)|) ≤ 55 :=
      (Real.exp_le_exp.mpr hx).trans (by simpa using inin_exp_69_20_le_55)
    have hprod : ‖BookProof.Phi4.LiveMatrix.toCLin G‖ *
        |(1 / 20 : ℝ)| *
        Real.exp (‖BookProof.Phi4.LiveMatrix.toCLin G‖ *
          |(1 / 20 : ℝ)|) ≤ 69 / 20 * 55 :=
      mul_le_mul hx hexp (Real.exp_nonneg _) (by positivity)
    calc ‖BookProof.Phi4.LiveMatrix.matrixExpVec G c (1 / 20 : ℝ)‖
        ≤ (1 + ‖BookProof.Phi4.LiveMatrix.toCLin G‖ *
            |(1 / 20 : ℝ)| *
            Real.exp (‖BookProof.Phi4.LiveMatrix.toCLin G‖ *
              |(1 / 20 : ℝ)|)) *
            ‖BookProof.Phi4.LiveMatrix.toCVec c‖ := h
      _ ≤ (1 + 69 / 20 * 55) * 2 := by
          gcongr
      _ ≤ 400 := by norm_num

set_option maxHeartbeats 4000000 in
-- reason: numeric Taylor bound with rational entry norm estimates.
lemma ininKappa1_export_quad_taylor22_le :
    ‖ininExportQuad ininKappa1F ininKappa1G ininKappa1c ((1 / 20 : ℚ) : ℝ) -
      ininTaylorQuad ininKappa1F ininKappa1G ininKappa1c (1 / 20) 22‖ ≤
      1 / 2000 := by
  have hG : ‖BookProof.Phi4.LiveMatrix.toCLin ininKappa1G‖ ≤ 69 := by
    rw [BookProof.Phi4.LiveMatrix.toCLin_norm_eq]
    exact linfty_norm_toCMat_le_of_reImRow ininKappa1G (by norm_num)
      ininKappa1G_reImRow_le
  have hF : ‖BookProof.Phi4.LiveMatrix.toCLin ininKappa1F‖ ≤ 6 := by
    rw [BookProof.Phi4.LiveMatrix.toCLin_norm_eq]
    exact linfty_norm_toCMat_le_of_reImRow ininKappa1F (by norm_num)
      ininKappa1F_reImRow_le
  have hc : ‖BookProof.Phi4.LiveMatrix.toCVec ininKappa1c‖ ≤ 2 := by
    have h := BookProof.Phi4.LiveMatrix.norm_toCVec_le ininKappa1c
    have hs : Real.sqrt
        (BookProof.Phi4.LiveMatrix.frobSqVec ininKappa1c : ℝ) ≤ 2 := by
      rw [Real.sqrt_le_iff]
      refine ⟨by norm_num, ?_⟩
      have h2 : (BookProof.Phi4.LiveMatrix.frobSqVec ininKappa1c : ℝ) ≤ 2 := by
        have hrat := Rat.cast_le (K := ℝ).mpr ininKappa1c_frobSq_le
        norm_num at hrat
        exact hrat
      linarith
    exact h.trans hs
  rcases inin_taylor_remainder_and_norm_le ininKappa1G ininKappa1c hG hc with
    ⟨hR, hVe⟩
  have hcast : ((1 / 20 : ℚ) : ℝ) = (1 / 20 : ℝ) := by norm_num
  have hR' : ‖BookProof.Phi4.LiveMatrix.matrixExpVec ininKappa1G ininKappa1c
        ((1 / 20 : ℚ) : ℝ) -
      BookProof.Phi4.LiveMatrix.matrixTaylorVec ininKappa1G ininKappa1c
        ((1 / 20 : ℚ) : ℝ) 22‖ ≤ 1 / 50000000 := by
    simpa [hcast] using hR
  have hVe' : ‖BookProof.Phi4.LiveMatrix.matrixExpVec ininKappa1G ininKappa1c
        ((1 / 20 : ℚ) : ℝ)‖ ≤ 400 := by
    simpa [hcast] using hVe
  have h := ininExportQuad_sub_taylor_le (F := ininKappa1F)
    (G := ininKappa1G) (c := ininKappa1c) (t := 1 / 20) (d := 22)
    (BF := 6) (Rv := 1 / 50000000) (Bve := 400) hF hR' hVe'
  exact h.trans (by norm_num)

set_option maxHeartbeats 4000000 in
-- reason: numeric Taylor bound with rational entry norm estimates.
lemma ininKappa0_export_quad_taylor22_le :
    ‖ininExportQuad ininKappa0F ininKappa0G ininKappa0c ((1 / 20 : ℚ) : ℝ) -
      ininTaylorQuad ininKappa0F ininKappa0G ininKappa0c (1 / 20) 22‖ ≤
      1 / 2000 := by
  have hG : ‖BookProof.Phi4.LiveMatrix.toCLin ininKappa0G‖ ≤ 69 := by
    rw [BookProof.Phi4.LiveMatrix.toCLin_norm_eq]
    exact (linfty_norm_toCMat_le_of_reImRow ininKappa0G (by norm_num)
      (fun i => (ininKappa0G_reImRow_le i).trans (by norm_num)))
  have hF : ‖BookProof.Phi4.LiveMatrix.toCLin ininKappa0F‖ ≤ 6 := by
    rw [BookProof.Phi4.LiveMatrix.toCLin_norm_eq]
    exact linfty_norm_toCMat_le_of_reImRow ininKappa0F (by norm_num)
      ininKappa0F_reImRow_le
  have hc : ‖BookProof.Phi4.LiveMatrix.toCVec ininKappa0c‖ ≤ 2 := by
    have h := BookProof.Phi4.LiveMatrix.norm_toCVec_le ininKappa0c
    have hs : Real.sqrt
        (BookProof.Phi4.LiveMatrix.frobSqVec ininKappa0c : ℝ) ≤ 2 := by
      rw [Real.sqrt_le_iff]
      refine ⟨by norm_num, ?_⟩
      have h2 : (BookProof.Phi4.LiveMatrix.frobSqVec ininKappa0c : ℝ) ≤ 2 := by
        have hrat := Rat.cast_le (K := ℝ).mpr ininKappa0c_frobSq_le
        norm_num at hrat
        exact hrat
      linarith
    exact h.trans hs
  rcases inin_taylor_remainder_and_norm_le ininKappa0G ininKappa0c hG hc with
    ⟨hR, hVe⟩
  have hcast : ((1 / 20 : ℚ) : ℝ) = (1 / 20 : ℝ) := by norm_num
  have hR' : ‖BookProof.Phi4.LiveMatrix.matrixExpVec ininKappa0G ininKappa0c
        ((1 / 20 : ℚ) : ℝ) -
      BookProof.Phi4.LiveMatrix.matrixTaylorVec ininKappa0G ininKappa0c
        ((1 / 20 : ℚ) : ℝ) 22‖ ≤ 1 / 50000000 := by
    simpa [hcast] using hR
  have hVe' : ‖BookProof.Phi4.LiveMatrix.matrixExpVec ininKappa0G ininKappa0c
        ((1 / 20 : ℚ) : ℝ)‖ ≤ 400 := by
    simpa [hcast] using hVe
  have h := ininExportQuad_sub_taylor_le (F := ininKappa0F)
    (G := ininKappa0G) (c := ininKappa0c) (t := 1 / 20) (d := 22)
    (BF := 6) (Rv := 1 / 50000000) (Bve := 400) hF hR' hVe'
  exact h.trans (by norm_num)

/-- Complexification of the rational Taylor expectation is the Taylor quadratic form. -/
lemma toComplex_ininTaylor {m : ℕ}
    (F G : BookProof.Phi4.LiveMatrix.Mat m m) (c : Fin m → QI)
    (t : ℚ) (d : ℕ) :
    BookProof.Phi4.MomRankTwo.toComplex
        (ininExpVal F (ininTaylorVec G c t d)) =
      ininTaylorQuad F G c t d := by
  unfold ininTaylorQuad
  exact toComplex_ininExpVal F (ininTaylorVec G c t d)

/-- The exported complex shift constant `φ⁴ κ = 1` minus `κ = 0`. -/
noncomputable def ininShiftComplex : ℂ :=
  (((phi4InInShiftRe : ℚ) : ℝ) : ℂ) +
    (((phi4InInShiftIm : ℚ) : ℝ) : ℂ) * Complex.I

lemma toComplex_ininTaylor22_sub_shift_le :
    ‖(BookProof.Phi4.MomRankTwo.toComplex
          (ininExpVal ininKappa1F
            (ininTaylorVec ininKappa1G ininKappa1c (1 / 20) 22)) -
        BookProof.Phi4.MomRankTwo.toComplex
          (ininExpVal ininKappa0F
            (ininTaylorVec ininKappa0G ininKappa0c (1 / 20) 22))) -
      ininShiftComplex‖ ≤ 2 / 50000000 := by
  have h := phi4InInMatrix_shift_taylor22_bound
  have hre : |(((BookProof.Phi4.MomRankTwo.toComplex
          (ininExpVal ininKappa1F
            (ininTaylorVec ininKappa1G ininKappa1c (1 / 20) 22)) -
        BookProof.Phi4.MomRankTwo.toComplex
          (ininExpVal ininKappa0F
            (ininTaylorVec ininKappa0G ininKappa0c (1 / 20) 22))) -
      ininShiftComplex).re)| ≤ 1 / 50000000 := by
    have hc := Rat.cast_le (K := ℝ).mpr h.1
    rw [Rat.cast_abs, Rat.cast_sub, Rat.cast_sub] at hc
    norm_num at hc
    simpa [ininShiftComplex, Complex.sub_re, toComplex_re, toComplex_im] using hc
  have him : |(((BookProof.Phi4.MomRankTwo.toComplex
          (ininExpVal ininKappa1F
            (ininTaylorVec ininKappa1G ininKappa1c (1 / 20) 22)) -
        BookProof.Phi4.MomRankTwo.toComplex
          (ininExpVal ininKappa0F
            (ininTaylorVec ininKappa0G ininKappa0c (1 / 20) 22))) -
      ininShiftComplex).im)| ≤ 1 / 50000000 := by
    have hc := Rat.cast_le (K := ℝ).mpr h.2
    rw [Rat.cast_abs, Rat.cast_sub, Rat.cast_sub] at hc
    norm_num at hc
    simpa [ininShiftComplex, Complex.sub_im, toComplex_re, toComplex_im] using hc
  exact (Complex.norm_le_abs_re_add_abs_im _).trans (by linarith)

/-- Live `κ = 1` path field insertion in the continuous form domain. -/
noncomputable def ininKappa1PathField (p : Parameters) (s : ℝ) : ℂ :=
  inner ℂ (ininWindowPath ininKappa1Basis ininKappa1G ininKappa1c s)
    (csFieldFormDomain p 1 (by norm_num : (1 : ℝ) ≠ 0)
      ⟨ininWindowPath ininKappa1Basis ininKappa1G ininKappa1c s,
        friedrichsDomain_le_formDomain (momContRegCSPosSymOp p 1)
          (by simpa [momContRegCSInnerFriedrichs] using
            (ininWindowPath_mem_domain p 1 ininKappa1Basis ininKappa1G
              ininKappa1c s))⟩)

/-- Live `κ = 0` path field insertion in the continuous form domain. -/
noncomputable def ininKappa0PathField (p : Parameters) (s : ℝ) : ℂ :=
  inner ℂ (ininWindowPath ininKappa0Basis ininKappa0G ininKappa0c s)
    (zeroFieldFormDomain p
      ⟨ininWindowPath ininKappa0Basis ininKappa0G ininKappa0c s,
        friedrichsDomain_le_formDomain (momContRegCSPosSymOp p 0)
          (by simpa [momContRegCSInnerFriedrichs] using
            (ininWindowPath_mem_domain p 0 ininKappa0Basis ininKappa0G
              ininKappa0c s))⟩)

lemma ininKappaWindow_shift_sub_export_defs_le (p : Parameters) (s : ℝ) :
    ‖(ininKappa1PathField p s - ininKappa0PathField p s) -
      (ininExportQuad ininKappa1F ininKappa1G ininKappa1c s -
        ininExportQuad ininKappa0F ininKappa0G ininKappa0c s)‖ ≤
      (1 / 20000000 : ℝ) *
        (‖BookProof.Phi4.LiveMatrix.matrixExpVec ininKappa1G ininKappa1c s‖ ^ 2 +
          ‖BookProof.Phi4.LiveMatrix.matrixExpVec ininKappa0G ininKappa0c s‖ ^ 2) := by
  simpa [ininKappa1PathField, ininKappa0PathField, ininExportQuad]
    using ininKappaWindow_shift_sub_export_le p s

/-- Live `κ = 1` exact-flow field insertion. -/
noncomputable def ininKappa1FlowField (p : Parameters) (t : ℝ) : ℂ :=
  inner ℂ (momContRegCSInnerFlow p 1 t (ininKappa1Path 0))
    (csFieldFormDomain p 1 (by norm_num : (1 : ℝ) ≠ 0)
      ⟨momContRegCSInnerFlow p 1 t (ininKappa1Path 0),
        friedrichsDomain_le_formDomain (momContRegCSPosSymOp p 1)
          (by simpa [momContRegCSInnerFriedrichs] using
            ((momContRegCSInnerFriedrichs p 1).stoneU_mem_domain t
              ⟨ininKappa1Path 0,
                ininWindowPath_mem_domain p 1 ininKappa1Basis ininKappa1G
                  ininKappa1c 0⟩))⟩)

/-- Live `κ = 0` exact-flow field insertion. -/
noncomputable def ininKappa0FlowField (p : Parameters) (t : ℝ) : ℂ :=
  inner ℂ (momContRegCSInnerFlow p 0 t (ininKappa0Path 0))
    (zeroFieldFormDomain p
      ⟨momContRegCSInnerFlow p 0 t (ininKappa0Path 0),
        friedrichsDomain_le_formDomain (momContRegCSPosSymOp p 0)
          (by simpa [momContRegCSInnerFriedrichs] using
            ((momContRegCSInnerFriedrichs p 0).stoneU_mem_domain t
              ⟨ininKappa0Path 0,
                ininWindowPath_mem_domain p 0 ininKappa0Basis ininKappa0G
                  ininKappa0c 0⟩))⟩)

lemma ininKappa1_matrix_norm_bounds :
    ‖BookProof.Phi4.LiveMatrix.toCLin ininKappa1G‖ ≤ 69 ∧
      ‖BookProof.Phi4.LiveMatrix.toCVec ininKappa1c‖ ≤ 2 := by
  constructor
  · rw [BookProof.Phi4.LiveMatrix.toCLin_norm_eq]
    exact linfty_norm_toCMat_le_of_reImRow ininKappa1G (by norm_num)
      ininKappa1G_reImRow_le
  · have h := BookProof.Phi4.LiveMatrix.norm_toCVec_le ininKappa1c
    have hs : Real.sqrt
        (BookProof.Phi4.LiveMatrix.frobSqVec ininKappa1c : ℝ) ≤ 2 := by
      rw [Real.sqrt_le_iff]
      refine ⟨by norm_num, ?_⟩
      have h2 : (BookProof.Phi4.LiveMatrix.frobSqVec ininKappa1c : ℝ) ≤ 2 := by
        have hrat := Rat.cast_le (K := ℝ).mpr ininKappa1c_frobSq_le
        norm_num at hrat
        exact hrat
      linarith
    exact h.trans hs

lemma ininKappa0_matrix_norm_bounds :
    ‖BookProof.Phi4.LiveMatrix.toCLin ininKappa0G‖ ≤ 69 ∧
      ‖BookProof.Phi4.LiveMatrix.toCVec ininKappa0c‖ ≤ 2 := by
  constructor
  · rw [BookProof.Phi4.LiveMatrix.toCLin_norm_eq]
    exact linfty_norm_toCMat_le_of_reImRow ininKappa0G (by norm_num)
      (fun i => (ininKappa0G_reImRow_le i).trans (by norm_num))
  · have h := BookProof.Phi4.LiveMatrix.norm_toCVec_le ininKappa0c
    have hs : Real.sqrt
        (BookProof.Phi4.LiveMatrix.frobSqVec ininKappa0c : ℝ) ≤ 2 := by
      rw [Real.sqrt_le_iff]
      refine ⟨by norm_num, ?_⟩
      have h2 : (BookProof.Phi4.LiveMatrix.frobSqVec ininKappa0c : ℝ) ≤ 2 := by
        have hrat := Rat.cast_le (K := ℝ).mpr ininKappa0c_frobSq_le
        norm_num at hrat
        exact hrat
      linarith
    exact h.trans hs

/-- **Live exact-flow field shift near the exported constant.**  Combine the
live residual defect, the path/export matrix bridge, the degree-22 Taylor
remainder bound, and the kernel-checked matrix shift constant. -/
theorem ininLiveFieldShift_sub_shiftComplex_le (p : Parameters) :
    ‖(ininKappa1FlowField p (1 / 20 : ℝ) -
        ininKappa0FlowField p (1 / 20 : ℝ)) -
      ininShiftComplex‖ ≤
      ininLiveFieldShiftDefect p (1 / 20 : ℝ) +
        (1 / 20000000 : ℝ) *
          (‖BookProof.Phi4.LiveMatrix.matrixExpVec ininKappa1G ininKappa1c
              (1 / 20 : ℝ)‖ ^ 2 +
            ‖BookProof.Phi4.LiveMatrix.matrixExpVec ininKappa0G ininKappa0c
              (1 / 20 : ℝ)‖ ^ 2) +
        1 / 1000 + 2 / 50000000 := by
  let F1 : ℂ := ininKappa1FlowField p (1 / 20 : ℝ)
  let F0 : ℂ := ininKappa0FlowField p (1 / 20 : ℝ)
  let K1 : ℂ := ininKappa1PathField p (1 / 20 : ℝ)
  let K0 : ℂ := ininKappa0PathField p (1 / 20 : ℝ)
  let X1 : ℂ := ininExportQuad ininKappa1F ininKappa1G ininKappa1c (1 / 20 : ℝ)
  let X0 : ℂ := ininExportQuad ininKappa0F ininKappa0G ininKappa0c (1 / 20 : ℝ)
  let T1 : ℂ :=
    ininTaylorQuad ininKappa1F ininKappa1G ininKappa1c (1 / 20) 22
  let T0 : ℂ :=
    ininTaylorQuad ininKappa0F ininKappa0G ininKappa0c (1 / 20) 22
  let S : ℂ := ininShiftComplex
  have hDef : ininLiveFieldShiftDefect p (1 / 20 : ℝ) =
      ‖(F1 - F0) - (K1 - K0)‖ := by rfl
  have hPath : ‖(K1 - K0) - (X1 - X0)‖ ≤
      (1 / 20000000 : ℝ) *
        (‖BookProof.Phi4.LiveMatrix.matrixExpVec ininKappa1G ininKappa1c
            (1 / 20 : ℝ)‖ ^ 2 +
          ‖BookProof.Phi4.LiveMatrix.matrixExpVec ininKappa0G ininKappa0c
            (1 / 20 : ℝ)‖ ^ 2) := by
    simpa [K1, K0, X1, X0, ininKappa1PathField, ininKappa0PathField,
      ininExportQuad] using ininKappaWindow_shift_sub_export_le p (1 / 20 : ℝ)
  have hcast : ((1 / 20 : ℚ) : ℝ) = (1 / 20 : ℝ) := by norm_num
  have hC : ‖(X1 - X0) - (T1 - T0)‖ ≤ 1 / 1000 := by
    have h1 : ‖X1 - T1‖ ≤ 1 / 2000 := by
      simpa [X1, T1, hcast] using ininKappa1_export_quad_taylor22_le
    have h0 : ‖X0 - T0‖ ≤ 1 / 2000 := by
      simpa [X0, T0, hcast] using ininKappa0_export_quad_taylor22_le
    have hsplit : (X1 - X0) - (T1 - T0) = (X1 - T1) - (X0 - T0) := by ring
    rw [hsplit]
    have htri := norm_sub_le (E := ℂ) (X1 - T1) (X0 - T0)
    linarith
  have hD : ‖(T1 - T0) - S‖ ≤ 2 / 50000000 := by
    simpa [T1, T0, S, toComplex_ininTaylor]
      using toComplex_ininTaylor22_sub_shift_le
  have hmain : (F1 - F0) - S =
      ((F1 - F0) - (K1 - K0)) + ((K1 - K0) - (X1 - X0)) +
        ((X1 - X0) - (T1 - T0)) + ((T1 - T0) - S) := by ring
  change ‖(F1 - F0) - S‖ ≤ ininLiveFieldShiftDefect p (1 / 20 : ℝ) +
    (1 / 20000000 : ℝ) *
      (‖BookProof.Phi4.LiveMatrix.matrixExpVec ininKappa1G ininKappa1c
          (1 / 20 : ℝ)‖ ^ 2 +
        ‖BookProof.Phi4.LiveMatrix.matrixExpVec ininKappa0G ininKappa0c
          (1 / 20 : ℝ)‖ ^ 2) +
    1 / 1000 + 2 / 50000000
  rw [hmain, hDef]
  have htri4 : ∀ a b c d : ℂ,
      ‖a + b + c + d‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ := by
    intro a b c d
    calc ‖a + b + c + d‖
        ≤ ‖a + b + c‖ + ‖d‖ := norm_add_le _ _
      _ ≤ ‖a + b‖ + ‖c‖ + ‖d‖ := by
          have h := norm_add_le (a + b) c
          linarith
      _ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ := by
          have h := norm_add_le a b
          linarith
  refine (htri4 _ _ _ _).trans ?_
  linarith

/-- **Rational-constant exact-flow field shift.**  Use the kernel-checked
matrix norm bounds to absorb the path/export term into a single constant. -/
theorem ininLiveFieldShift_sub_shiftComplex_const_le (p : Parameters) :
    ‖(ininKappa1FlowField p (1 / 20 : ℝ) -
        ininKappa0FlowField p (1 / 20 : ℝ)) -
      ininShiftComplex‖ ≤
      ininLiveFieldShiftDefect p (1 / 20 : ℝ) + 1 / 50 := by
  have h := ininLiveFieldShift_sub_shiftComplex_le p
  rcases ininKappa1_matrix_norm_bounds with ⟨hG1, hc1⟩
  rcases ininKappa0_matrix_norm_bounds with ⟨hG0, hc0⟩
  have hV1 : ‖BookProof.Phi4.LiveMatrix.matrixExpVec ininKappa1G ininKappa1c
      (1 / 20 : ℝ)‖ ≤ 400 :=
    (inin_taylor_remainder_and_norm_le ininKappa1G ininKappa1c hG1 hc1).2
  have hV0 : ‖BookProof.Phi4.LiveMatrix.matrixExpVec ininKappa0G ininKappa0c
      (1 / 20 : ℝ)‖ ≤ 400 :=
    (inin_taylor_remainder_and_norm_le ininKappa0G ininKappa0c hG0 hc0).2
  have hsq1 : ‖BookProof.Phi4.LiveMatrix.matrixExpVec ininKappa1G ininKappa1c
      (1 / 20 : ℝ)‖ ^ 2 ≤ 400 ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hV1 2
  have hsq0 : ‖BookProof.Phi4.LiveMatrix.matrixExpVec ininKappa0G ininKappa0c
      (1 / 20 : ℝ)‖ ^ 2 ≤ 400 ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hV0 2
  have hterm : (1 / 20000000 : ℝ) *
      (‖BookProof.Phi4.LiveMatrix.matrixExpVec ininKappa1G ininKappa1c
          (1 / 20 : ℝ)‖ ^ 2 +
        ‖BookProof.Phi4.LiveMatrix.matrixExpVec ininKappa0G ininKappa0c
          (1 / 20 : ℝ)‖ ^ 2) ≤
      (1 / 20000000 : ℝ) * (400 ^ 2 + 400 ^ 2) :=
    mul_le_mul_of_nonneg_left (by linarith) (by norm_num)
  have hconst : (1 / 20000000 : ℝ) * (400 ^ 2 + 400 ^ 2) +
      1 / 1000 + 2 / 50000000 ≤ 1 / 50 := by norm_num
  linarith

/-- **Closed exact-flow field shift near the exported constant.**  Combine the
rational-constant shift bound with the explicit finite-window residual bound,
removing the live defect norm from the right-hand side. -/
theorem ininLiveFieldShift_sub_shiftComplex_closed_le (p : Parameters) :
    ‖(ininKappa1FlowField p (1 / 20 : ℝ) -
        ininKappa0FlowField p (1 / 20 : ℝ)) -
      ininShiftComplex‖ ≤
      ininLiveFieldShiftClosedBound p (1 / 20 : ℝ) + 1 / 50 := by
  have h := ininLiveFieldShift_sub_shiftComplex_const_le p
  have hclosed := momContRegCS_field_shift_live_residual_closed_le p
    (1 / 20 : ℝ) (by norm_num)
  linarith

end BookProof.Phi4.InInLiveMatrix
