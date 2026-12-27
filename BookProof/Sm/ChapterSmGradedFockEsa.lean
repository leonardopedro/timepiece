import Mathlib
import BookProof.ChapterSecondQuantizationFriedrichs
import BookProof.Sm.ChapterSmMomContFullEsa
import BookProof.Sm.ChapterSmMatterRepresentation
import BookProof.Sm.ChapterSmFullYukawaData
import BookProof.ChapterGellMann
import BookProof.Toolbox.ChapterTensorSumEsa
import BookProof.Toolbox.ChapterFockStatisticsCompletion

/-!
# Concrete 96-Mode Standard-Model Couplings, Negative-Dirac Unboundedness, and Mixed Graded Outer Lift (`SM-DF2`/`SM-DF3`)

This module completes the core operator-theoretic assembly of the direct-Fourier Standard Model
on `L²(ℝ³_k × ℝ⁴⁰_Q) ⊗ FermiFock 96`:

1. **Concrete 3-generation, 96-mode SM couplings (`smPhysicalCouplings`):**
   Constructed structurally (zero `2^96` enumeration) from `SmMatter.SmMatterIndex`
   (`3 × 16 × 2 = 96` complex CAR modes incl. `3` right-handed neutrinos),
   `SmGaugeRep.pauli` / `su2gen`, `ChapterGellMann.su3gen`, and
   `SmFullYukawa.higgsGen` / `SmYukawaData` (`Yu, Yd, Ye, Ynu`), yielding:
   * `smPhysical96_momCont_h_esa`, `smPhysical96_momCont_inner_flow`,
     `smPhysical96_momCont_dGamma_esa`, `smPhysical96_momCont_even_esa`,
     `smPhysical96_momCont_odd_esa`.
2. **Negative-Dirac unboundedness (separating ESA from lower boundedness):**
   * `card_negHelicityOcc` (`48` negative-helicity Weyl modes);
   * `smDiracMatrix_z_negHelicity` (exact eigenvalue `-48`, exceeding the `14` zero-point energy
     of the `28` transverse + Higgs bosonic oscillators);
   * `smPhysical96_freeDirac_unbounded_below` (explicit sequence in
     `polyGaussCore 43 ⊗ FermiFock 96` driving the Rayleigh quotient of `∑ k_j ⊗ α^j` below
     every `-M`).
3. **Single Koszul-signed mixed graded outer Fock lift `Γ_s(H_even) ⊗ Γ_a(H_odd)` (`SM-DF3`):**
   Built via `ChapterTensorSumEsa` and `ChapterFockStatisticsCompletion` (requiring only ESA,
   **not** lower boundedness):
   * `dGammaGraded_symmetricOn`, `dGammaGraded_esa`, `dGammaGraded_stone_flow`;
   * `dGammaGraded_vacuum_annihilation` (`dΓ_graded(h)(Ω_s ⊗ Ω_a) = 0`);
   * `dGammaGraded_shift_law` (`dΓ_graded(h + cI) = dΓ_graded(h) + c(N_s ⊗ 1 + 1 ⊗ N_a)`);
   * `koszulSwapSign` (`(-1)^{|x||y|}`);
   * `smPhysical96_gradedOuter_esa` & `smPhysical96_gradedOuter_stone_flow`.

## Honest boundary

This proves unconditional ESA, unique inner and graded-outer unitary flows, vacuum annihilation,
shift law, and negative-Dirac unboundedness for the direct-Fourier SM operator with concrete
3-generation couplings. Physical gauge-singlet reduction, BRST cohomology descent, Tier-3
sectorwise mass-gap dichotomy, and the Tier-4 Clay/OS 4D continuum SM live in separate modules.
-/

namespace BookProof.SmGradedFockEsa

open MeasureTheory Complex MvPolynomial Filter Topology Matrix
open scoped TensorProduct BigOperators InnerProductSpace Matrix
open BookProof.HermiteProductCore BookProof.FarisLavine BookProof.YangMillsHermite
open BookProof.EsaClosure BookProof.StoneBridge BookProof.ChapterStoneResolvent
open BookProof.SmHamiltonian BookProof.SmMomCont BookProof.SmMomContFullEsa
open BookProof.SmCar BookProof.SmMatter BookProof.SmGaugeRep BookProof.SmFullYukawa
open BookProof.ChapterGellMann
open BookProof.TensorCore BookProof.DirectSumEsa BookProof.SecondQuantizationCore
open BookProof.FockStatistics BookProof.ReducedEsa BookProof.TensorSumEsa
open BookProof.GroupAverage BookProof.FlowDGamma BookProof.SecondQuantizationFriedrichs
open BookProof.GraphCore BookProof.TensorPerm

noncomputable section

/-! ## Part 1 — Concrete 3-generation, 96-mode SM couplings (`SM-DF2`) -/

/-- Lift a one-particle matrix on `SmMatterIndex` (`96` complex CAR modes)
to a `Finset (Fin 96)` occupation-basis matrix via `matterBilin`. -/
def toFermiMatrix (M : Matrix SmMatterIndex SmMatterIndex ℂ) :
    Matrix (Finset (Fin 96)) (Finset (Fin 96)) ℂ :=
  fermiOpMatrix (matterBilin M)

theorem toFermiMatrix_hermitian {M : Matrix SmMatterIndex SmMatterIndex ℂ} (hM : Mᴴ = M) :
    (toFermiMatrix M).conjTranspose = toFermiMatrix M :=
  fermiOpMatrix_hermitian (matterBilin M) (matterBilin_symmetric hM)

/-- Boolean chirality tag: `false` on left-handed Weyl doublets (`Q, L`),
`true` on right-handed singlets (`uR, dR, eR, nuR`). -/
def isRightHanded : SmWeylField → Bool
  | .Q _ _ => false
  | .L _ => false
  | .uR _ => true
  | .dR _ => true
  | .eR => true
  | .nuR => true

/-- Chirality sign: `-1` on left-handed Weyl doublets (`Q, L`), `+1` on right-handed singlets. -/
def weylChirality (f : SmWeylField) : ℝ := if isRightHanded f then 1 else -1

/-- Standard-Model weak hypercharge `Y` of each Weyl field. -/
def weylHypercharge : SmWeylField → ℝ
  | .Q _ _ => 1 / 6
  | .uR _ => 2 / 3
  | .dR _ => -1 / 3
  | .L _ => -1 / 2
  | .eR => -1
  | .nuR => 0

private theorem star_pauli_entry (j : Fin 3) (s₁ s₂ : Fin 2) :
    (starRingEnd ℂ) (pauli j s₂ s₁) = pauli j s₁ s₂ := by
  have := congrArg (fun M => M s₁ s₂) (pauli_conjTranspose j)
  simpa [Matrix.conjTranspose_apply, Complex.star_def] using this

private theorem star_su2gen_entry (w : Fin 3) (s₁ s₂ : Fin 2) :
    (starRingEnd ℂ) (su2gen w s₂ s₁) = su2gen w s₁ s₂ := by
  have := congrArg (fun M => M s₁ s₂) (su2gen_hermitian w)
  simpa [Matrix.conjTranspose_apply, Complex.star_def] using this

private theorem star_su3gen_entry (a : Fin 8) (c₁ c₂ : Fin 3) :
    (starRingEnd ℂ) (su3gen a c₂ c₁) = su3gen a c₁ c₂ := by
  have := congrArg (fun M => M c₁ c₂) (su3gen_isHermitian a)
  simpa [Matrix.conjTranspose_apply, Complex.star_def] using this

/-- **Chiral spatial Dirac one-particle matrix** `α^j = ± σ_j` on all `96` complex CAR modes. -/
def smDirac1P (j : Fin 3) : Matrix SmMatterIndex SmMatterIndex ℂ :=
  fun x y =>
    if x.1 = y.1 ∧ x.2.1 = y.2.1 then
      ((weylChirality x.2.1 : ℝ) : ℂ) * pauli j x.2.2 y.2.2
    else 0

theorem smDirac1P_hermitian (j : Fin 3) : (smDirac1P j)ᴴ = smDirac1P j := by
  ext x y
  change (starRingEnd ℂ) (smDirac1P j y x) = smDirac1P j x y
  unfold smDirac1P
  by_cases h : x.1 = y.1 ∧ x.2.1 = y.2.1
  · have h' : y.1 = x.1 ∧ y.2.1 = x.2.1 := ⟨h.1.symm, h.2.symm⟩
    rw [if_pos h', if_pos h, map_mul, Complex.conj_ofReal, h.2, star_pauli_entry]
  · have h' : ¬ (y.1 = x.1 ∧ y.2.1 = x.2.1) := fun ⟨a, b⟩ => h ⟨a.symm, b.symm⟩
    rw [if_neg h', if_neg h, map_zero]

/-- **Gluon gauge-matter current matrix** `g_s T^a ⊗ σ_j` on quarks (`Q, uR, dR`). -/
def smGluonBlock (P : SmParams) (a : Fin 8) (j : Fin 3) :
    SmWeylField → SmWeylField → Fin 2 → Fin 2 → ℂ
  | .Q c₁ s₁, .Q c₂ s₂, σ₁, σ₂ =>
    if s₁ = s₂ then ((P.gs : ℝ) : ℂ) * su3gen a c₁ c₂ * pauli j σ₁ σ₂ else 0
  | .uR c₁, .uR c₂, σ₁, σ₂ => ((P.gs : ℝ) : ℂ) * su3gen a c₁ c₂ * pauli j σ₁ σ₂
  | .dR c₁, .dR c₂, σ₁, σ₂ => ((P.gs : ℝ) : ℂ) * su3gen a c₁ c₂ * pauli j σ₁ σ₂
  | _, _, _, _ => 0

private theorem smGluonBlock_herm (P : SmParams) (a : Fin 8) (j : Fin 3)
    (f₁ f₂ : SmWeylField) (σ₁ σ₂ : Fin 2) :
    (starRingEnd ℂ) (smGluonBlock P a j f₂ f₁ σ₂ σ₁) = smGluonBlock P a j f₁ f₂ σ₁ σ₂ := by
  cases f₁ with
  | Q c₁ s₁ => cases f₂ with
    | Q c₂ s₂ =>
      dsimp [smGluonBlock]
      by_cases hs : s₁ = s₂
      · rw [if_pos hs.symm, if_pos hs, map_mul, map_mul, Complex.conj_ofReal,
          star_su3gen_entry, star_pauli_entry]
      · have hs' : s₂ ≠ s₁ := Ne.symm hs
        rw [if_neg hs', if_neg hs, map_zero]
    | uR _ | dR _ | L _ | eR | nuR => dsimp [smGluonBlock]; exact map_zero _
  | uR c₁ => cases f₂ with
    | uR c₂ =>
      dsimp [smGluonBlock]
      rw [map_mul, map_mul, Complex.conj_ofReal, star_su3gen_entry, star_pauli_entry]
    | Q _ _ | dR _ | L _ | eR | nuR => dsimp [smGluonBlock]; exact map_zero _
  | dR c₁ => cases f₂ with
    | dR c₂ =>
      dsimp [smGluonBlock]
      rw [map_mul, map_mul, Complex.conj_ofReal, star_su3gen_entry, star_pauli_entry]
    | Q _ _ | uR _ | L _ | eR | nuR => dsimp [smGluonBlock]; exact map_zero _
  | L _ | eR | nuR => cases f₂ <;> (dsimp [smGluonBlock]; exact map_zero _)

def smGluon1P (P : SmParams) (a : Fin 8) (j : Fin 3) : Matrix SmMatterIndex SmMatterIndex ℂ :=
  fun x y => if x.1 = y.1 then smGluonBlock P a j x.2.1 y.2.1 x.2.2 y.2.2 else 0

theorem smGluon1P_hermitian (P : SmParams) (a : Fin 8) (j : Fin 3) :
    (smGluon1P P a j)ᴴ = smGluon1P P a j := by
  ext x y
  change (starRingEnd ℂ) (smGluon1P P a j y x) = smGluon1P P a j x y
  unfold smGluon1P
  by_cases hg : x.1 = y.1
  · rw [if_pos hg.symm, if_pos hg]; exact smGluonBlock_herm P a j _ _ _ _
  · have hg' : y.1 ≠ x.1 := Ne.symm hg
    rw [if_neg hg', if_neg hg, map_zero]

/-- **Weak `SU(2)_L` gauge-matter current matrix** `g_w (τ_w/2) ⊗ σ_j` on doublets (`Q, L`). -/
def smWeakBlock (P : SmParams) (w : Fin 3) (j : Fin 3) :
    SmWeylField → SmWeylField → Fin 2 → Fin 2 → ℂ
  | .Q c₁ s₁, .Q c₂ s₂, σ₁, σ₂ =>
    if c₁ = c₂ then ((P.gw : ℝ) : ℂ) * su2gen w s₁ s₂ * pauli j σ₁ σ₂ else 0
  | .L s₁, .L s₂, σ₁, σ₂ => ((P.gw : ℝ) : ℂ) * su2gen w s₁ s₂ * pauli j σ₁ σ₂
  | _, _, _, _ => 0

private theorem smWeakBlock_herm (P : SmParams) (w : Fin 3) (j : Fin 3)
    (f₁ f₂ : SmWeylField) (σ₁ σ₂ : Fin 2) :
    (starRingEnd ℂ) (smWeakBlock P w j f₂ f₁ σ₂ σ₁) = smWeakBlock P w j f₁ f₂ σ₁ σ₂ := by
  cases f₁ with
  | Q c₁ s₁ => cases f₂ with
    | Q c₂ s₂ =>
      dsimp [smWeakBlock]
      by_cases hc : c₁ = c₂
      · rw [if_pos hc.symm, if_pos hc, map_mul, map_mul, Complex.conj_ofReal,
          star_su2gen_entry, star_pauli_entry]
      · have hc' : c₂ ≠ c₁ := Ne.symm hc
        rw [if_neg hc', if_neg hc, map_zero]
    | uR _ | dR _ | L _ | eR | nuR => dsimp [smWeakBlock]; exact map_zero _
  | L s₁ => cases f₂ with
    | L s₂ =>
      dsimp [smWeakBlock]
      rw [map_mul, map_mul, Complex.conj_ofReal, star_su2gen_entry, star_pauli_entry]
    | Q _ _ | uR _ | dR _ | eR | nuR => dsimp [smWeakBlock]; exact map_zero _
  | uR _ | dR _ | eR | nuR => cases f₂ <;> (dsimp [smWeakBlock]; exact map_zero _)

def smWeak1P (P : SmParams) (w : Fin 3) (j : Fin 3) : Matrix SmMatterIndex SmMatterIndex ℂ :=
  fun x y => if x.1 = y.1 then smWeakBlock P w j x.2.1 y.2.1 x.2.2 y.2.2 else 0

theorem smWeak1P_hermitian (P : SmParams) (w : Fin 3) (j : Fin 3) :
    (smWeak1P P w j)ᴴ = smWeak1P P w j := by
  ext x y
  change (starRingEnd ℂ) (smWeak1P P w j y x) = smWeak1P P w j x y
  unfold smWeak1P
  by_cases hg : x.1 = y.1
  · rw [if_pos hg.symm, if_pos hg]; exact smWeakBlock_herm P w j _ _ _ _
  · have hg' : y.1 ≠ x.1 := Ne.symm hg
    rw [if_neg hg', if_neg hg, map_zero]

/-- **Hypercharge `U(1)_Y` gauge-matter current matrix** `g' Y σ_j` on all chiral Weyl fields. -/
def smHyper1P (P : SmParams) (j : Fin 3) : Matrix SmMatterIndex SmMatterIndex ℂ :=
  fun x y =>
    if x.1 = y.1 ∧ x.2.1 = y.2.1 then
      ((P.gy * weylHypercharge x.2.1 : ℝ) : ℂ) * pauli j x.2.2 y.2.2
    else 0

theorem smHyper1P_hermitian (P : SmParams) (j : Fin 3) : (smHyper1P P j)ᴴ = smHyper1P P j := by
  ext x y
  change (starRingEnd ℂ) (smHyper1P P j y x) = smHyper1P P j x y
  unfold smHyper1P
  by_cases h : x.1 = y.1 ∧ x.2.1 = y.2.1
  · have h' : y.1 = x.1 ∧ y.2.1 = x.2.1 := ⟨h.1.symm, h.2.symm⟩
    rw [if_pos h', if_pos h, map_mul, Complex.conj_ofReal, h.2, star_pauli_entry]
  · have h' : ¬ (y.1 = x.1 ∧ y.2.1 = x.2.1) := fun ⟨a, b⟩ => h ⟨a.symm, b.symm⟩
    rw [if_neg h', if_neg h, map_zero]

/-- Raw chiral Yukawa coupling block for the `a`-th real Higgs component (`higgsGen a`),
connecting all 3 generations of `Q ↔ uR, dR` and `L ↔ eR, nuR`. -/
def smYukawaRaw (Y : SmYukawaData) (a : Fin 4) : Matrix SmMatterIndex SmMatterIndex ℂ :=
  fun x y =>
    if x.2.2 = y.2.2 then
      match x.2.1, y.2.1 with
      | .Q c₁ s, .uR c₂ => if c₁ = c₂ then higgsGen a s 0 * Y.Yu x.1 y.1 else 0
      | .Q c₁ s, .dR c₂ => if c₁ = c₂ then higgsGen a s 1 * Y.Yd x.1 y.1 else 0
      | .L s, .nuR => higgsGen a s 0 * Y.Ynu x.1 y.1
      | .L s, .eR => higgsGen a s 1 * Y.Ye x.1 y.1
      | _, _ => 0
    else 0

/-- **Hermitianized 4-component Yukawa matrix** `M_a + M_aᴴ` (including `h.c.` and all
3 generations + 3 right-handed neutrinos). -/
def smYukawa1P (Y : SmYukawaData) (a : Fin 4) : Matrix SmMatterIndex SmMatterIndex ℂ :=
  smYukawaRaw Y a + (smYukawaRaw Y a)ᴴ

theorem smYukawa1P_hermitian (Y : SmYukawaData) (a : Fin 4) :
    (smYukawa1P Y a)ᴴ = smYukawa1P Y a := by
  unfold smYukawa1P
  rw [Matrix.conjTranspose_add, Matrix.conjTranspose_conjTranspose, add_comm]

/-- Select the Hermitian `96`-mode coupling matrix for each of the `40` `smQCoord` field slots:
`0..23` gluons, `24..32` weak bosons, `33..35` hypercharge, `36..39` four real Higgs components. -/
def smField1P (P : SmParams) (Y : SmYukawaData) (m : Fin 40) :
    Matrix SmMatterIndex SmMatterIndex ℂ :=
  if _h1 : m.val < 24 then
    smGluon1P P ⟨m.val / 3, by omega⟩ ⟨m.val % 3, by omega⟩
  else if _h2 : m.val < 33 then
    smWeak1P P ⟨(m.val - 24) / 3, by omega⟩ ⟨(m.val - 24) % 3, by omega⟩
  else if _h3 : m.val < 36 then
    smHyper1P P ⟨m.val - 33, by omega⟩
  else
    smYukawa1P Y ⟨m.val - 36, by omega⟩

theorem smField1P_hermitian (P : SmParams) (Y : SmYukawaData) (m : Fin 40) :
    (smField1P P Y m)ᴴ = smField1P P Y m := by
  unfold smField1P
  split_ifs
  · exact smGluon1P_hermitian P _ _
  · exact smWeak1P_hermitian P _ _
  · exact smHyper1P_hermitian P _
  · exact smYukawa1P_hermitian Y _

/-- **Concrete 3-generation, 96-mode Standard-Model coupling bundle** (`SM-DF2`). -/
def smPhysicalCouplings (P : SmParams) (Y : SmYukawaData) :
    SmCoupledCouplings (Finset (Fin 96)) where
  diracA j := toFermiMatrix (smDirac1P j)
  diracA_herm j := toFermiMatrix_hermitian (smDirac1P_hermitian j)
  fieldJ m := toFermiMatrix (smField1P P Y m)
  fieldJ_herm m := toFermiMatrix_hermitian (smField1P_hermitian P Y m)
  massM0 := 0
  massM0_herm := by simp

/-- **Unconditional ESA of the complete concrete direct-Fourier Standard-Model inner Hamiltonian**
on `L²(ℝ³_k × ℝ⁴⁰_Q) ⊗ FermiFock 96` (3 generations, complex Yukawa, 3 right-handed neutrinos). -/
theorem smPhysical96_momCont_h_esa (P : SmParams) (Y : SmYukawaData) :
    EssentiallySelfAdjointOn (coupledCore (polyGaussCore (d := 43)) (Finset (Fin 96)))
      (smMomContFullHam P (smPhysicalCouplings P Y)) :=
  sm96_momCont_h_esa P (smPhysicalCouplings P Y)

/-- **Unique self-adjoint extension and unitary inner Stone flow of the concrete `h_SM^cont`.** -/
theorem smPhysical96_momCont_inner_flow (P : SmParams) (Y : SmYukawaData) :
    ∃ (T : UnboundedSelfAdjoint (CoupledSpace (L2d 43) (Finset (Fin 96))))
      (U : ℝ → (CoupledSpace (L2d 43) (Finset (Fin 96)) →L[ℂ]
        CoupledSpace (L2d 43) (Finset (Fin 96)))),
      IsSelfAdjointExtension (smMomContFullHam P (smPhysicalCouplings P Y)) T.op ∧
        IsStoneFlow T U :=
  sm96_momCont_inner_flow P (smPhysicalCouplings P Y)

/-- **Outer `dΓ(h_SM^cont)` ESA on the finite-particle domain.** -/
theorem smPhysical96_momCont_dGamma_esa (P : SmParams) (Y : SmYukawaData) :
    EssentiallySelfAdjointOn
      (dsCore (fun n : ℕ =>
        fockSectorCore (coupledIPSpace (L2d 43) (Finset (Fin 96)))
          (coupledCore (polyGaussCore (d := 43)) (Finset (Fin 96)))
          (coupledCore (polyGaussCore (d := 43)) (Finset (Fin 96))) n))
      (dGammaCoreOp (coupledIPSpace (L2d 43) (Finset (Fin 96)))
        (coupledCore (polyGaussCore (d := 43)) (Finset (Fin 96)))
        (smMomContFullHam P (smPhysicalCouplings P Y))
        (coupledCore (polyGaussCore (d := 43)) (Finset (Fin 96)))) :=
  sm96_momCont_dGamma_esa P (smPhysicalCouplings P Y)

/-- **Parity-even sector ESA** for the concrete 96-mode SM inner operator. -/
theorem smPhysical96_momCont_even_esa (P : SmParams) (Y : SmYukawaData) :
    EssentiallySelfAdjointOn (coupledCore (polyGaussCore (d := 43)) EvenOcc)
      (smMomContFullHam P (restrictEven (smPhysicalCouplings P Y))) :=
  sm96_momCont_even_esa P (smPhysicalCouplings P Y)

/-- **Parity-odd sector ESA** for the concrete 96-mode SM inner operator. -/
theorem smPhysical96_momCont_odd_esa (P : SmParams) (Y : SmYukawaData) :
    EssentiallySelfAdjointOn (coupledCore (polyGaussCore (d := 43)) OddOcc)
      (smMomContFullHam P (restrictOdd (smPhysicalCouplings P Y))) :=
  sm96_momCont_odd_esa P (smPhysicalCouplings P Y)

/-! ## Part 2 — Negative-Dirac unboundedness (separating ESA from lower boundedness) -/

/-- Decidable negative-helicity test along `z`: `RH` with `s = 1`, or `LH` with `s = 0`. -/
def isNegHelicityIdx (idx : SmMatterIndex) : Bool :=
  (isRightHanded idx.2.1 && (idx.2.2 == 1)) || ((!isRightHanded idx.2.1) && (idx.2.2 == 0))

/-- The `48`-mode negative-helicity occupation set in `Finset (Fin 96)`. -/
def negHelicityOcc : Finset (Fin 96) :=
  Finset.univ.filter (fun m => isNegHelicityIdx (smMatterMode.symm m) = true)

theorem card_negHelicityOcc : negHelicityOcc.card = 48 := by
  have hbij : negHelicityOcc.card =
      (Finset.univ.filter (fun idx : SmMatterIndex => isNegHelicityIdx idx = true)).card := by
    refine Finset.card_bij (fun m _ => smMatterMode.symm m) ?_ ?_ ?_
    · intro m hm
      simp only [negHelicityOcc, Finset.mem_filter, Finset.mem_univ, true_and] at hm ⊢
      exact hm
    · intro a _ b _ h; exact smMatterMode.symm.injective h
    · intro idx hidx
      refine ⟨smMatterMode idx, ?_, smMatterMode.symm_apply_apply idx⟩
      simp only [negHelicityOcc, Finset.mem_filter, Finset.mem_univ, true_and] at hidx ⊢
      rw [smMatterMode.symm_apply_apply]; exact hidx
  rw [hbij]
  have hcard : ∀ f : SmWeylField,
      (Finset.univ.filter (fun s : Fin 2 =>
        ((isRightHanded f && (s == 1)) || ((!isRightHanded f) && (s == 0))) = true)).card = 1 := by
    intro f; cases hr : isRightHanded f <;> decide
  have hsum :
      (Finset.univ.filter (fun idx : SmMatterIndex => isNegHelicityIdx idx = true)).card =
      ∑ _g : Fin 3, ∑ f : SmWeylField,
        (Finset.univ.filter (fun s : Fin 2 =>
          ((isRightHanded f && (s == 1)) || ((!isRightHanded f) && (s == 0))) = true)).card := by
    rw [Finset.card_eq_sum_ones, Finset.sum_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [Finset.card_eq_sum_ones, Finset.sum_filter]; rfl
  rw [hsum]
  simp only [hcard, Finset.sum_const, Finset.card_univ, Fintype.card_fin, SmWeylField.card_field,
    smul_eq_mul, mul_one]

/-- The diagonal action of `smDirac1P 2` (`± σ_z`) in the mode basis. -/
theorem smDirac1P_two_apply (x y : SmMatterIndex) :
    smDirac1P 2 x y = if x = y then
      ((weylChirality x.2.1 * (if x.2.2 = 0 then (1 : ℝ) else -1) : ℝ) : ℂ) else 0 := by
  unfold smDirac1P
  by_cases hxy : x = y
  · subst hxy
    rw [if_pos ⟨rfl, rfl⟩, if_pos rfl, Complex.ofReal_mul]
    congr 1
    rcases Fin.exists_fin_two.mp ⟨x.2.2, rfl⟩ with hs | hs <;> rw [hs] <;> simp [pauli]
  · rw [if_neg hxy]
    by_cases h1 : x.1 = y.1 ∧ x.2.1 = y.2.1
    · have hs : x.2.2 ≠ y.2.2 := fun hs => hxy (Prod.ext h1.1 (Prod.ext h1.2 hs))
      rw [if_pos h1]
      have hp : pauli 2 x.2.2 y.2.2 = 0 := by
        rcases Fin.exists_fin_two.mp ⟨x.2.2, rfl⟩ with hx | hx <;>
        rcases Fin.exists_fin_two.mp ⟨y.2.2, rfl⟩ with hy | hy
        · exact absurd (hx.trans hy.symm) hs
        · rw [hx, hy]; simp [pauli]
        · rw [hx, hy]; simp [pauli]
        · exact absurd (hx.trans hy.symm) hs
      rw [hp, mul_zero]
    · rw [if_neg h1]

private theorem inner_occ_eq (S T : Finset (Fin 96)) :
    (inner ℂ (occ S) (occ T) : ℂ) = if S = T then 1 else 0 := by
  rw [occ, occ, EuclideanSpace.inner_single_left]
  simp [EuclideanSpace.single_apply]

/-- **The `48`-mode negative-helicity state is an exact eigenvector of the chiral `z`-Dirac
operator with eigenvalue `-48`** (strictly exceeding the `14` zero-point energy of the `28`
transverse + Higgs bosonic oscillators). -/
theorem smDiracMatrix_z_negHelicity :
    matterBilin (smDirac1P 2) (occ negHelicityOcc) = (-48 : ℂ) • occ negHelicityOcc := by
  rw [matterBilin_apply]
  have hterm : ∀ x y : SmMatterIndex,
      smDirac1P 2 x y • (matterCreat x (matterAnnih y (occ negHelicityOcc))) =
        if x = y then
          ((weylChirality x.2.1 * (if x.2.2 = 0 then (1 : ℝ) else -1) : ℝ) : ℂ) •
            (creat (smMatterMode x) (annih (smMatterMode x) (occ negHelicityOcc)))
        else 0 := by
    intro x y
    rw [smDirac1P_two_apply]
    by_cases hxy : x = y
    · subst hxy; rw [if_pos rfl, if_pos rfl]; rfl
    · rw [if_neg hxy, if_neg hxy, zero_smul]
  simp_rw [hterm]
  simp [Finset.sum_ite_eq]
  have hdiag : ∀ x : Fin 96,
      creat x (annih x (occ negHelicityOcc)) =
        if x ∈ negHelicityOcc then occ negHelicityOcc else 0 := by
    intro x
    by_cases hmem : x ∈ negHelicityOcc
    · rw [if_pos hmem]
      have hcar := congrArg (fun L => L (occ negHelicityOcc))
        (car_annih_creat_self x)
      simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply] at hcar
      have hcr : creat x (occ negHelicityOcc) = 0 := by
        ext S
        rw [creat_apply]
        by_cases hS : x ∈ S
        · rw [if_pos hS]
          have hne : S.erase x ≠ negHelicityOcc := fun heq =>
            Finset.notMem_erase x S (heq.symm ▸ hmem)
          simp [occ, EuclideanSpace.single_apply, hne]
        · rw [if_neg hS]; rfl
      rw [hcr, map_zero, zero_add] at hcar
      exact hcar
    · rw [if_neg hmem]
      have han : annih x (occ negHelicityOcc) = 0 := by
        ext S
        rw [annih_apply]
        by_cases hS : x ∈ S
        · rw [if_pos hS]; rfl
        · rw [if_neg hS]
          have hne : insert x S ≠ negHelicityOcc := fun heq =>
            hmem (heq ▸ Finset.mem_insert_self _ _)
          simp [occ, EuclideanSpace.single_apply, hne]
      rw [han, map_zero]
  have hrw : ∀ x ∈ (Finset.univ : Finset (Fin 96)),
      (if (smMatterMode.symm x).2.2 = 0 then
          weylChirality (smMatterMode.symm x).2.1 • creat x (annih x (occ negHelicityOcc))
        else -(weylChirality (smMatterMode.symm x).2.1 • creat x (annih x (occ negHelicityOcc)))) =
      if x ∈ negHelicityOcc then
        ((weylChirality (smMatterMode.symm x).2.1 *
          (if (smMatterMode.symm x).2.2 = 0 then (1 : ℝ) else -1) : ℝ) : ℂ) •
          occ negHelicityOcc
      else 0 := by
    intro x _
    rw [hdiag x]
    by_cases hmem : x ∈ negHelicityOcc <;> by_cases hs : (smMatterMode.symm x).2.2 = 0 <;>
      simp [hmem, hs]
  rw [Finset.sum_congr rfl hrw, Finset.sum_ite, Finset.sum_const_zero, add_zero,
    ← Finset.sum_smul]
  have hval : ∀ x ∈ Finset.univ.filter (fun x : Fin 96 => x ∈ negHelicityOcc),
      ((weylChirality (smMatterMode.symm x).2.1 *
        (if (smMatterMode.symm x).2.2 = 0 then (1 : ℝ) else -1) : ℝ) : ℂ) = -1 := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, negHelicityOcc, isNegHelicityIdx,
      Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hx
    rcases hx with ⟨hr, hs⟩ | ⟨hr, hs⟩
    · simp [weylChirality, hr, hs]
    · simp [weylChirality, hr, hs]
  rw [Finset.sum_congr rfl hval, Finset.sum_const, nsmul_eq_mul, mul_neg_one]
  have hcard : (Finset.univ.filter (fun x : Fin 96 => x ∈ negHelicityOcc)).card = 48 := by
    have heq : Finset.univ.filter (fun x : Fin 96 => x ∈ negHelicityOcc) = negHelicityOcc := by
      ext x; simp
    rw [heq, card_negHelicityOcc]
  rw [hcard]; norm_num

/-- Diagonal entry of `toFermiMatrix (smDirac1P 2)` at `negHelicityOcc` is `-48`. -/
theorem toFermiMatrix_diracZ_negHelicity :
    toFermiMatrix (smDirac1P 2) negHelicityOcc negHelicityOcc = -48 := by
  unfold toFermiMatrix fermiOpMatrix
  rw [smDiracMatrix_z_negHelicity, inner_smul_right, inner_occ_eq, if_pos rfl, mul_one]

private theorem toFermiMatrix_dirac_offdiag_zero (j : Fin 2) :
    toFermiMatrix (smDirac1P ⟨j.val, by omega⟩) negHelicityOcc negHelicityOcc = 0 := by
  unfold toFermiMatrix fermiOpMatrix
  rw [matterBilin_apply, inner_sum]
  refine Finset.sum_eq_zero fun x _ => ?_
  rw [inner_sum]
  refine Finset.sum_eq_zero fun y _ => ?_
  set xi : SmMatterIndex := smMatterMode.symm x
  set yi : SmMatterIndex := smMatterMode.symm y
  by_cases h0 : smDirac1P ⟨j.val, by omega⟩ xi yi = 0
  · rw [h0, zero_smul, inner_zero_right]
  · have hs : xi.2.2 ≠ yi.2.2 := by
      unfold smDirac1P at h0
      split_ifs at h0 with h
      · intro heq; rw [heq] at h0
        fin_cases j <;> rcases Fin.exists_fin_two.mp ⟨yi.2.2, rfl⟩ with hy | hy <;>
          simp [hy, pauli] at h0
      · exact absurd rfl h0
    have hne_xy : x ≠ y := fun heq => hs (by
      have hxy : xi = yi := congrArg smMatterMode.symm heq
      exact congrArg (fun z => z.2.2) hxy)
    rw [inner_smul_right]
    have hperp : (inner ℂ (occ negHelicityOcc)
        (matterCreat xi (matterAnnih yi (occ negHelicityOcc))) : ℂ) = 0 := by
      rw [occ, EuclideanSpace.inner_single_left, map_one, one_mul]
      rw [matterCreat, matterAnnih, smMatterMode.apply_symm_apply, smMatterMode.apply_symm_apply]
      change (creat x (annih y (occ negHelicityOcc))) negHelicityOcc = 0
      rw [creat_apply]
      split_ifs with hx
      · rw [annih_apply]
        by_cases hy : y ∈ negHelicityOcc.erase x
        · rw [if_pos hy]; simp
        · rw [if_neg hy]
          have hne : insert y (negHelicityOcc.erase x) ≠ negHelicityOcc := fun heq => by
            have hx_in : x ∈ insert y (negHelicityOcc.erase x) := heq.symm ▸ hx
            simp [hne_xy] at hx_in
          simp [occ, EuclideanSpace.single_apply, hne]
      · rfl
    rw [hperp, mul_zero]

private theorem continuous_gaussD {d : ℕ} : Continuous (gaussD (d := d)) := by
  unfold gaussD; fun_prop

/-- Positive-momentum Gaussian trial polynomial `∑_{n<N} (t k_z)^n / n!` in `L2d 43`. -/
private def momPosTaylorPoly (t : ℝ) (N : ℕ) : MvPolynomial (Fin 43) ℂ :=
  ∑ n ∈ Finset.range N, (((t : ℝ) ^ n / (n.factorial : ℝ) : ℝ) : ℂ) • X (smKCoord 2) ^ n

private theorem eval_momPosTaylorPoly (t : ℝ) (N : ℕ) (x : Vd 43) :
    MvPolynomial.eval (fun j : Fin 43 => ((x j : ℝ) : ℂ)) (momPosTaylorPoly t N) =
      ((∑ n ∈ Finset.range N, (t * x (smKCoord 2)) ^ n / (n.factorial : ℝ) : ℝ) : ℂ) := by
  unfold momPosTaylorPoly
  simp only [map_sum, MvPolynomial.smul_eq_C_mul, map_mul, eval_C, map_pow, eval_X]
  push_cast
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [mul_pow]; ring

private theorem momPos_exp_memLp (t : ℝ) :
    MemLp (fun x : Vd 43 => ((Real.exp (t * x (smKCoord 2)) * gaussD x : ℝ) : ℂ)) 2
      (volume : Measure (Vd 43)) := by
  have hsq : Integrable (fun x : Vd 43 =>
      Real.exp (4 * t ^ 2) * Real.exp (-(1 / 4 : ℝ) * ‖x‖ ^ 2)) volume :=
    (integrable_gauss (d := 43) (c := 1 / 4) (by norm_num)).const_mul _
  have hm : MemLp (fun x : Vd 43 =>
      Real.exp (2 * t ^ 2) * Real.exp (-(1 / 8 : ℝ) * ‖x‖ ^ 2)) 2 volume := by
    rw [memLp_two_iff_integrable_sq (by fun_prop)]
    refine hsq.congr (Filter.Eventually.of_forall fun x => ?_)
    dsimp only
    rw [mul_pow, ← Real.exp_nat_mul, ← Real.exp_nat_mul]
    ring_nf
  have hcont : Continuous (fun x : Vd 43 =>
      ((Real.exp (t * x (smKCoord 2)) * gaussD x : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp
      ((Real.continuous_exp.comp (continuous_const.mul (PiLp.continuous_apply 2 _ _))).mul
        continuous_gaussD)
  refine hm.mono hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
  have hcoord : x (smKCoord 2) ^ 2 ≤ ‖x‖ ^ 2 := by
    have h1 : |x (smKCoord 2)| ≤ ‖x‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x (smKCoord 2)
    have hsq1 : |x (smKCoord 2)| ^ 2 ≤ ‖x‖ ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
    rwa [sq_abs] at hsq1
  have hcs : t * x (smKCoord 2) - ‖x‖ ^ 2 / 4 ≤ 2 * t ^ 2 - (1 / 8 : ℝ) * ‖x‖ ^ 2 := by
    have h1 : t * x (smKCoord 2) ≤ 2 * t ^ 2 + x (smKCoord 2) ^ 2 / 8 := by
      nlinarith [sq_nonneg (x (smKCoord 2) / 2 - 2 * t)]
    linarith [h1, hcoord]
  rw [Complex.norm_real, Real.norm_of_nonneg (mul_pos (Real.exp_pos _) (gaussD_pos x)).le,
    Real.norm_of_nonneg (mul_pos (Real.exp_pos _) (Real.exp_pos _)).le]
  unfold gaussD
  rw [← Real.exp_add, ← Real.exp_add]
  exact Real.exp_le_exp.mpr (by linarith)

private theorem abs_sum_taylor_le (a b : ℝ) (hab : |a| ≤ b) (hb : 0 ≤ b) (N : ℕ) :
    |∑ n ∈ Finset.range N, a ^ n / (n.factorial : ℝ)| ≤ Real.exp b := by
  calc |∑ n ∈ Finset.range N, a ^ n / (n.factorial : ℝ)|
      ≤ ∑ n ∈ Finset.range N, |a ^ n / (n.factorial : ℝ)| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ n ∈ Finset.range N, |a| ^ n / (n.factorial : ℝ) :=
        Finset.sum_congr rfl fun n _ => by
          rw [abs_div, abs_pow, abs_of_pos (show (0 : ℝ) < (n.factorial : ℝ) from by positivity)]
    _ ≤ ∑ n ∈ Finset.range N, b ^ n / (n.factorial : ℝ) :=
        Finset.sum_le_sum fun n _ =>
          div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hab n) (by positivity)
    _ ≤ Real.exp b := Real.sum_le_exp_of_nonneg hb N

private theorem tendsto_pgLp_exp_mul (w : MvPolynomial (Fin 43) ℂ) (hw : ∀ x : Vd 43,
    ‖MvPolynomial.eval (fun j => ((x j : ℝ) : ℂ)) w‖ ≤ 1 + ‖x‖) (t : ℝ) :
    ∃ (lim : L2d 43),
      ((lim : Vd 43 → ℂ) =ᵐ[volume] fun x =>
        MvPolynomial.eval (fun j => ((x j : ℝ) : ℂ)) w *
          ((Real.exp (t * x (smKCoord 2)) * gaussD x : ℝ) : ℂ)) ∧
      Tendsto (fun N => pgLp (w * momPosTaylorPoly t N)) atTop (𝓝 lim) := by
  let g : Vd 43 → ℂ := fun x =>
    MvPolynomial.eval (fun j => ((x j : ℝ) : ℂ)) w *
      ((Real.exp (t * x (smKCoord 2)) * gaussD x : ℝ) : ℂ)
  have hcw : Continuous (fun x : Vd 43 => MvPolynomial.eval (fun j => ((x j : ℝ) : ℂ)) w) :=
    continuous_polyEval w
  have hcg : Continuous g :=
    hcw.mul (Complex.continuous_ofReal.comp
      ((Real.continuous_exp.comp (continuous_const.mul (PiLp.continuous_apply 2 _ _))).mul
        continuous_gaussD))
  have hdom_bd : ∀ x : Vd 43,
      2 * (1 + ‖x‖) * Real.exp (|t| * ‖x‖) * gaussD x ≤
        10 * Real.exp (2 * t ^ 2) * Real.exp (-(1 / 16 : ℝ) * ‖x‖ ^ 2) := fun x => by
    have hcs : |t| * ‖x‖ ≤ 2 * t ^ 2 + ‖x‖ ^ 2 / 8 := by
      have hsq1 : 0 ≤ (‖x‖ / (2 * Real.sqrt 2) - Real.sqrt 2 * |t|) ^ 2 := sq_nonneg _
      have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
      have hta : |t| ^ 2 = t ^ 2 := sq_abs t
      have hmul : 2 * (‖x‖ / (2 * Real.sqrt 2)) * (Real.sqrt 2 * |t|) = |t| * ‖x‖ := by
        have hne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
        field_simp [hne]
      have hexp : (‖x‖ / (2 * Real.sqrt 2) - Real.sqrt 2 * |t|) ^ 2 =
          ‖x‖ ^ 2 / 8 - |t| * ‖x‖ + 2 * t ^ 2 := by
        have h1 : (‖x‖ / (2 * Real.sqrt 2)) ^ 2 = ‖x‖ ^ 2 / 8 := by rw [div_pow, mul_pow, hs2]; ring
        have h2 : (Real.sqrt 2 * |t|) ^ 2 = 2 * t ^ 2 := by rw [mul_pow, hs2, hta]
        linarith [show (‖x‖ / (2 * Real.sqrt 2) - Real.sqrt 2 * |t|) ^ 2 =
          (‖x‖ / (2 * Real.sqrt 2)) ^ 2 -
          2 * (‖x‖ / (2 * Real.sqrt 2)) * (Real.sqrt 2 * |t|) +
          (Real.sqrt 2 * |t|) ^ 2 by ring]
      linarith
    have hxb : (1 + ‖x‖) * Real.exp (-(1 / 16 : ℝ) * ‖x‖ ^ 2) ≤ 5 := by
      have h1 : Real.exp (-(1 / 16 : ℝ) * ‖x‖ ^ 2) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ‖x‖])
      have h2 : ‖x‖ * Real.exp (-(1 / 16 : ℝ) * ‖x‖ ^ 2) ≤ 4 := by
        have hlin : (1 / 16 : ℝ) * ‖x‖ ^ 2 + 1 ≤ Real.exp ((1 / 16 : ℝ) * ‖x‖ ^ 2) :=
          Real.add_one_le_exp _
        have hm : Real.exp ((1 / 16 : ℝ) * ‖x‖ ^ 2) * Real.exp (-(1 / 16 : ℝ) * ‖x‖ ^ 2) = 1 := by
          rw [← Real.exp_add]; ring_nf; simp
        have h3 : ‖x‖ ≤ 4 * ((1 / 16 : ℝ) * ‖x‖ ^ 2 + 1) := by nlinarith [sq_nonneg (‖x‖ / 4 - 1)]
        have h4 : ‖x‖ ≤ 4 * Real.exp ((1 / 16 : ℝ) * ‖x‖ ^ 2) := by linarith
        calc ‖x‖ * Real.exp (-(1 / 16 : ℝ) * ‖x‖ ^ 2)
            ≤ (4 * Real.exp ((1 / 16 : ℝ) * ‖x‖ ^ 2)) * Real.exp (-(1 / 16 : ℝ) * ‖x‖ ^ 2) :=
              mul_le_mul_of_nonneg_right h4 (Real.exp_pos _).le
          _ = 4 := by rw [mul_assoc, hm, mul_one]
      linarith
    unfold gaussD
    calc 2 * (1 + ‖x‖) * Real.exp (|t| * ‖x‖) * Real.exp (-‖x‖ ^ 2 / 4)
        = 2 * (1 + ‖x‖) * Real.exp (|t| * ‖x‖ - ‖x‖ ^ 2 / 4) := by
          rw [mul_assoc, ← Real.exp_add]; ring_nf
      _ ≤ 2 * (1 + ‖x‖) * Real.exp (2 * t ^ 2 - (1 / 8 : ℝ) * ‖x‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [hcs]))
            (by linarith [norm_nonneg x])
      _ = 2 * ((1 + ‖x‖) * Real.exp (-(1 / 16 : ℝ) * ‖x‖ ^ 2)) *
            Real.exp (2 * t ^ 2) * Real.exp (-(1 / 16 : ℝ) * ‖x‖ ^ 2) := by
          rw [show 2 * t ^ 2 - (1 / 8 : ℝ) * ‖x‖ ^ 2 =
              (-(1 / 16 : ℝ) * ‖x‖ ^ 2) + 2 * t ^ 2 + (-(1 / 16 : ℝ) * ‖x‖ ^ 2) by ring,
              Real.exp_add, Real.exp_add]; ring
      _ ≤ 2 * 5 * Real.exp (2 * t ^ 2) * Real.exp (-(1 / 16 : ℝ) * ‖x‖ ^ 2) := by
          have h1 : 2 * ((1 + ‖x‖) * Real.exp (-(1 / 16 : ℝ) * ‖x‖ ^ 2)) ≤ 2 * 5 := by
            linarith [hxb]
          have h2 : 0 ≤ Real.exp (2 * t ^ 2) * Real.exp (-(1 / 16 : ℝ) * ‖x‖ ^ 2) :=
            mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
          calc 2 * ((1 + ‖x‖) * Real.exp (-(1 / 16 : ℝ) * ‖x‖ ^ 2)) *
                  Real.exp (2 * t ^ 2) * Real.exp (-(1 / 16 : ℝ) * ‖x‖ ^ 2)
              = (2 * ((1 + ‖x‖) * Real.exp (-(1 / 16 : ℝ) * ‖x‖ ^ 2))) *
                  (Real.exp (2 * t ^ 2) * Real.exp (-(1 / 16 : ℝ) * ‖x‖ ^ 2)) := by ring
            _ ≤ (2 * 5) * (Real.exp (2 * t ^ 2) * Real.exp (-(1 / 16 : ℝ) * ‖x‖ ^ 2)) :=
                mul_le_mul_of_nonneg_right h1 h2
            _ = 2 * 5 * Real.exp (2 * t ^ 2) * Real.exp (-(1 / 16 : ℝ) * ‖x‖ ^ 2) := by ring
      _ = 10 * Real.exp (2 * t ^ 2) * Real.exp (-(1 / 16 : ℝ) * ‖x‖ ^ 2) := by ring
  have hdom : Integrable (fun x : Vd 43 =>
      (10 * Real.exp (2 * t ^ 2)) ^ 2 * Real.exp (-(1 / 8 : ℝ) * ‖x‖ ^ 2)) volume :=
    (integrable_gauss (d := 43) (c := 1 / 8) (by norm_num)).const_mul _
  have hg_mem : MemLp g 2 volume := by
    have hm : MemLp (fun x : Vd 43 =>
        10 * Real.exp (2 * t ^ 2) * Real.exp (-(1 / 16 : ℝ) * ‖x‖ ^ 2)) 2 volume := by
      rw [memLp_two_iff_integrable_sq (by fun_prop)]
      refine hdom.congr (Filter.Eventually.of_forall fun x => ?_)
      dsimp only
      calc (10 * Real.exp (2 * t ^ 2)) ^ 2 * Real.exp (-(1 / 8 : ℝ) * ‖x‖ ^ 2)
          = 10 ^ 2 * Real.exp (2 * t ^ 2) ^ 2 *
              Real.exp ((2 : ℕ) * (-(1 / 16 : ℝ) * ‖x‖ ^ 2)) := by
            rw [mul_pow]; congr 1; push_cast; ring_nf
        _ = 10 ^ 2 * Real.exp (2 * t ^ 2) ^ 2 *
              Real.exp (-(1 / 16 : ℝ) * ‖x‖ ^ 2) ^ 2 := by
            rw [Real.exp_nat_mul]
        _ = (10 * Real.exp (2 * t ^ 2) * Real.exp (-(1 / 16 : ℝ) * ‖x‖ ^ 2)) ^ 2 := by
            ring
    refine hm.mono hcg.aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
    have h2 : Real.exp (t * x (smKCoord 2)) ≤ Real.exp (|t| * ‖x‖) :=
      Real.exp_le_exp.mpr ((le_abs_self _).trans (by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left
          (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x (smKCoord 2)) (abs_nonneg _)))
    have hnn : 0 ≤ 10 * Real.exp (2 * t ^ 2) * Real.exp (-(1 / 16 : ℝ) * ‖x‖ ^ 2) := by positivity
    rw [Real.norm_of_nonneg hnn]
    calc ‖g x‖ = ‖MvPolynomial.eval (fun j => ((x j : ℝ) : ℂ)) w‖ *
            (Real.exp (t * x (smKCoord 2)) * gaussD x) := by
          dsimp only [g]
          rw [norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (mul_pos (Real.exp_pos _) (gaussD_pos x)).le]
      _ ≤ (1 + ‖x‖) * (Real.exp (|t| * ‖x‖) * gaussD x) :=
          mul_le_mul (hw x) (mul_le_mul_of_nonneg_right h2 (gaussD_pos x).le)
            (mul_pos (Real.exp_pos _) (gaussD_pos x)).le (by linarith [norm_nonneg x])
      _ ≤ 2 * (1 + ‖x‖) * Real.exp (|t| * ‖x‖) * gaussD x := by
          have : 0 ≤ (1 + ‖x‖) * Real.exp (|t| * ‖x‖) * gaussD x :=
            mul_nonneg (mul_nonneg (by linarith [norm_nonneg x]) (Real.exp_pos _).le)
              (gaussD_pos x).le
          linarith
      _ ≤ 10 * Real.exp (2 * t ^ 2) * Real.exp (-(1 / 16 : ℝ) * ‖x‖ ^ 2) := hdom_bd x
  refine ⟨hg_mem.toLp g, hg_mem.coeFn_toLp, ?_⟩
  let F : ℕ → Vd 43 → ℝ := fun N x => ‖pgFun (w * momPosTaylorPoly t N) x - g x‖ ^ 2
  have hbound : ∀ N, ∀ᵐ x : Vd 43 ∂volume,
      ‖F N x‖ ≤ (10 * Real.exp (2 * t ^ 2)) ^ 2 * Real.exp (-(1 / 8 : ℝ) * ‖x‖ ^ 2) := fun N => by
    filter_upwards with x
    have hx : |t * x (smKCoord 2)| ≤ |t| * ‖x‖ := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left
        (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x (smKCoord 2)) (abs_nonneg _)
    have h1 := abs_sum_taylor_le _ _ hx (by positivity) N
    have h2 : Real.exp (t * x (smKCoord 2)) ≤ Real.exp (|t| * ‖x‖) :=
      Real.exp_le_exp.mpr ((le_abs_self _).trans hx)
    have hsub : ‖pgFun (w * momPosTaylorPoly t N) x - g x‖ ≤
        10 * Real.exp (2 * t ^ 2) * Real.exp (-(1 / 16 : ℝ) * ‖x‖ ^ 2) := by
      have heq : pgFun (w * momPosTaylorPoly t N) x - g x =
          MvPolynomial.eval (fun j => ((x j : ℝ) : ℂ)) w *
            (((∑ n ∈ Finset.range N, (t * x (smKCoord 2)) ^ n / (n.factorial : ℝ)) -
              Real.exp (t * x (smKCoord 2))) * gaussD x : ℝ) := by
        unfold pgFun; simp only [g, map_mul, eval_momPosTaylorPoly]
        push_cast; ring
      rw [heq, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul,
        abs_of_pos (gaussD_pos x)]
      have hst : |(∑ n ∈ Finset.range N, (t * x (smKCoord 2)) ^ n / (n.factorial : ℝ)) -
            Real.exp (t * x (smKCoord 2))| ≤ 2 * Real.exp (|t| * ‖x‖) :=
        (abs_sub _ _).trans (by rw [abs_of_pos (Real.exp_pos _)]; linarith)
      calc ‖MvPolynomial.eval (fun j => ((x j : ℝ) : ℂ)) w‖ *
              (|(∑ n ∈ Finset.range N, (t * x (smKCoord 2)) ^ n / (n.factorial : ℝ)) -
                Real.exp (t * x (smKCoord 2))| * gaussD x)
          ≤ (1 + ‖x‖) * ((2 * Real.exp (|t| * ‖x‖)) * gaussD x) :=
            mul_le_mul (hw x) (mul_le_mul_of_nonneg_right hst (gaussD_pos x).le)
              (mul_nonneg (abs_nonneg _) (gaussD_pos x).le) (by linarith [norm_nonneg x])
        _ = 2 * (1 + ‖x‖) * Real.exp (|t| * ‖x‖) * gaussD x := by ring
        _ ≤ 10 * Real.exp (2 * t ^ 2) * Real.exp (-(1 / 16 : ℝ) * ‖x‖ ^ 2) := hdom_bd x
    dsimp only [F]; rw [Real.norm_of_nonneg (sq_nonneg _)]
    calc ‖pgFun (w * momPosTaylorPoly t N) x - g x‖ ^ 2
        ≤ (10 * Real.exp (2 * t ^ 2) * Real.exp (-(1 / 16 : ℝ) * ‖x‖ ^ 2)) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hsub 2
      _ = (10 * Real.exp (2 * t ^ 2)) ^ 2 * Real.exp (-(1 / 8 : ℝ) * ‖x‖ ^ 2) := by
          rw [mul_pow, sq (Real.exp (-(1 / 16 : ℝ) * ‖x‖ ^ 2)), ← Real.exp_add]; ring_nf
  have hlim : ∀ᵐ x : Vd 43 ∂volume, Tendsto (fun N => F N x) atTop (𝓝 0) := by
    filter_upwards with x
    have hsum := Real.exp_eq_exp_ℝ ▸ (NormedSpace.expSeries_div_hasSum_exp
      (t * x (smKCoord 2))).tendsto_sum_nat
    have heq : (fun N => F N x) = fun N =>
        (‖MvPolynomial.eval (fun j => ((x j : ℝ) : ℂ)) w‖ * gaussD x *
          ((∑ n ∈ Finset.range N, (t * x (smKCoord 2)) ^ n / (n.factorial : ℝ)) -
            Real.exp (t * x (smKCoord 2)))) ^ 2 := by
      funext N; dsimp only [F]
      have hs : pgFun (w * momPosTaylorPoly t N) x - g x =
          MvPolynomial.eval (fun j => ((x j : ℝ) : ℂ)) w *
            (((∑ n ∈ Finset.range N, (t * x (smKCoord 2)) ^ n / (n.factorial : ℝ)) -
              Real.exp (t * x (smKCoord 2))) * gaussD x : ℝ) := by
        unfold pgFun; simp only [g, map_mul, eval_momPosTaylorPoly]; push_cast; ring
      rw [hs, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
      ring
    rw [heq]
    have hsub := ((hsum.sub (tendsto_const_nhds (x := Real.exp (t * x (smKCoord 2))))).const_mul
      (‖MvPolynomial.eval (fun j => ((x j : ℝ) : ℂ)) w‖ * gaussD x)).pow 2
    simpa only [sub_self, mul_zero, zero_pow two_ne_zero] using hsub
  have hInt := MeasureTheory.tendsto_integral_of_dominated_convergence _
    (fun N => (((continuous_pgFun _).sub hcg).norm.pow 2).aestronglyMeasurable)
    hdom hbound hlim
  simp only [integral_zero] at hInt
  have hsq_norm : ∀ N, ‖pgLp (w * momPosTaylorPoly t N) - hg_mem.toLp g‖ ^ 2 =
      ∫ x : Vd 43, F N x := fun N => by
    let dLp : L2d 43 := pgLp (w * momPosTaylorPoly t N) - hg_mem.toLp g
    have hcoe : (dLp : Vd 43 → ℂ) =ᵐ[volume] fun x => pgFun (w * momPosTaylorPoly t N) x - g x := by
      filter_upwards [Lp.coeFn_sub (pgLp (w * momPosTaylorPoly t N)) (hg_mem.toLp g),
        pgLp_coeFn _, hg_mem.coeFn_toLp] with x hsub hp hg
      rw [hsub, Pi.sub_apply, hp, hg]
    have hre : ‖dLp‖ ^ 2 = RCLike.re ⟪dLp, dLp⟫_ℂ := @norm_sq_eq_re_inner ℂ _ _ _ _ dLp
    have hin : ⟪dLp, dLp⟫_ℂ = ∫ x : Vd 43, ((F N x : ℝ) : ℂ) := by
      rw [L2.inner_def]; refine integral_congr_ae ?_
      filter_upwards [hcoe] with x hx; rw [hx, RCLike.inner_apply', Complex.conj_mul']; simp [F]
    rw [hre, hin, integral_complex_ofReal]; simp
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hrt : Tendsto (fun N => Real.sqrt (∫ x : Vd 43, F N x)) atTop (𝓝 (Real.sqrt 0)) :=
    (Real.continuous_sqrt.tendsto 0).comp hInt
  have heq : (fun N => Real.sqrt (∫ x : Vd 43, F N x)) =
      fun N => ‖pgLp (w * momPosTaylorPoly t N) - hg_mem.toLp g‖ := by
    funext N; rw [← hsq_norm N, Real.sqrt_sq (norm_nonneg _)]
  rw [heq, Real.sqrt_zero] at hrt
  exact hrt

private def singleCoupledVec {d : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (s₀ : ι) (u : polyGaussCore (d := d)) : coupledCore (polyGaussCore (d := d)) ι :=
  ⟨WithLp.toLp 2 (fun s => if s = s₀ then (u : L2d d) else 0), by
    intro s; dsimp only; split_ifs
    · exact u.2
    · exact (polyGaussCore (d := d)).zero_mem⟩

private theorem singleCoupledVec_norm_sq {d : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (s₀ : ι) (u : polyGaussCore (d := d)) :
    ‖(singleCoupledVec s₀ u : CoupledSpace (L2d d) ι)‖ ^ 2 = ‖(u : L2d d)‖ ^ 2 := by
  rw [coupledSpace_norm_sq]
  change ∑ s : ι, ‖(if s = s₀ then (u : L2d d) else 0)‖ ^ 2 = _
  rw [Finset.sum_eq_single s₀
    (fun s _ hs => by rw [if_neg hs, norm_zero, sq, mul_zero])
    (fun h => absurd (Finset.mem_univ _) h), if_pos rfl]

private theorem tensorMatOp_singleCoupledVec_inner {d : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (T : polyGaussCore (d := d) →ₗ[ℂ] L2d d) (M : Matrix ι ι ℂ)
    (s₀ : ι) (u : polyGaussCore (d := d)) :
    inner ℂ (singleCoupledVec s₀ u : CoupledSpace (L2d d) ι)
      (tensorMatOp T M (singleCoupledVec s₀ u)) =
    M s₀ s₀ * inner ℂ (u : L2d d) (T u) := by
  rw [PiLp.inner_apply, Finset.sum_eq_single s₀]
  · have hv : (singleCoupledVec s₀ u : CoupledSpace (L2d d) ι) s₀ = (u : L2d d) := if_pos rfl
    have ht : (tensorMatOp T M (singleCoupledVec s₀ u)) s₀ = M s₀ s₀ • T u := by
      rw [tensorMatOp_ofLp, Finset.sum_eq_single s₀]
      · congr 1
        exact congrArg T (Subtype.ext (if_pos rfl))
      · intro s _ hs
        have h0 : (⟨(singleCoupledVec s₀ u).1.ofLp s, (singleCoupledVec s₀ u).2 s⟩ :
            polyGaussCore (d := d)) = 0 := Subtype.ext (if_neg hs)
        rw [h0, map_zero, smul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hv, ht, inner_smul_right]
  · intro s _ hs
    have h0 : (singleCoupledVec s₀ u : CoupledSpace (L2d d) ι) s = 0 := if_neg hs
    rw [h0, inner_zero_left]
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem quadForm_add3_singleCoupledVec {d : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (T0 T1 T2 : polyGaussCore (d := d) →ₗ[ℂ] L2d d)
    (M0 M1 M2 : Matrix ι ι ℂ) (s₀ : ι) (u : polyGaussCore (d := d)) :
    quadForm (tensorMatOp T0 M0 + tensorMatOp T1 M1 + tensorMatOp T2 M2)
        (singleCoupledVec s₀ u) =
      (M0 s₀ s₀ * inner ℂ (u : L2d d) (T0 u)).re +
      (M1 s₀ s₀ * inner ℂ (u : L2d d) (T1 u)).re +
      (M2 s₀ s₀ * inner ℂ (u : L2d d) (T2 u)).re := by
  unfold quadForm
  simp only [LinearMap.add_apply, inner_add_right, Complex.add_re,
    tensorMatOp_singleCoupledVec_inner]

private theorem smDirac_sum_eq :
    (∑ j : Fin 3, tensorMatOp (xL (smKCoord j)) (toFermiMatrix (smDirac1P j))) =
      tensorMatOp (xL (smKCoord 0)) (toFermiMatrix (smDirac1P 0)) +
      tensorMatOp (xL (smKCoord 1)) (toFermiMatrix (smDirac1P 1)) +
      tensorMatOp (xL (smKCoord 2)) (toFermiMatrix (smDirac1P 2)) :=
  Fin.sum_univ_three _

private theorem smDirac_quadForm_single (s₀ : Finset (Fin 96)) (u : polyGaussCore (d := 43)) :
    quadForm (∑ j : Fin 3, tensorMatOp (xL (smKCoord j)) (toFermiMatrix (smDirac1P j)))
        (singleCoupledVec s₀ u) =
      (toFermiMatrix (smDirac1P 0) s₀ s₀ * inner ℂ (u : L2d 43) (xL (smKCoord 0) u)).re +
      (toFermiMatrix (smDirac1P 1) s₀ s₀ * inner ℂ (u : L2d 43) (xL (smKCoord 1) u)).re +
      (toFermiMatrix (smDirac1P 2) s₀ s₀ * inner ℂ (u : L2d 43) (xL (smKCoord 2) u)).re := by
  rw [smDirac_sum_eq]
  exact quadForm_add3_singleCoupledVec _ _ _ _ _ _ s₀ u

private theorem toFermiMatrix_dirac0_zero :
    toFermiMatrix (smDirac1P 0) negHelicityOcc negHelicityOcc = 0 :=
  toFermiMatrix_dirac_offdiag_zero 0

private theorem toFermiMatrix_dirac1_zero :
    toFermiMatrix (smDirac1P 1) negHelicityOcc negHelicityOcc = 0 :=
  toFermiMatrix_dirac_offdiag_zero 1

private theorem xL_pgLp (α : Fin 43) (p : MvPolynomial (Fin 43) ℂ) :
    xL α ⟨pgLp p, pgLp_mem_core p⟩ = pgLp (X α * p) := by
  rw [xL, LinearMap.comp_apply, xOp, BookProof.YangMillsNonAbelianEsa.op_pgLp_d]
  exact congrArg pgLp (mulOp_apply (X α) p)

private theorem smDirac_quadForm_negHelicity (u : polyGaussCore (d := 43)) :
    quadForm (∑ j : Fin 3, tensorMatOp (xL (smKCoord j)) (toFermiMatrix (smDirac1P j)))
        (singleCoupledVec negHelicityOcc u) =
      -48 * (inner ℂ (u : L2d 43) (xL (smKCoord 2) u)).re := by
  have h := smDirac_quadForm_single negHelicityOcc u
  have h0 : (toFermiMatrix (smDirac1P 0) negHelicityOcc negHelicityOcc *
      inner ℂ (u : L2d 43) (xL (smKCoord 0) u)).re = 0 := by
    simpa using congrArg (fun z : ℂ => (z * inner ℂ (u : L2d 43) (xL (smKCoord 0) u)).re)
      toFermiMatrix_dirac0_zero
  have h1 : (toFermiMatrix (smDirac1P 1) negHelicityOcc negHelicityOcc *
      inner ℂ (u : L2d 43) (xL (smKCoord 1) u)).re = 0 := by
    simpa using congrArg (fun z : ℂ => (z * inner ℂ (u : L2d 43) (xL (smKCoord 1) u)).re)
      toFermiMatrix_dirac1_zero
  have h2 : (toFermiMatrix (smDirac1P 2) negHelicityOcc negHelicityOcc *
      inner ℂ (u : L2d 43) (xL (smKCoord 2) u)).re =
      -48 * (inner ℂ (u : L2d 43) (xL (smKCoord 2) u)).re := by
    simpa using congrArg (fun z : ℂ => (z * inner ℂ (u : L2d 43) (xL (smKCoord 2) u)).re)
      toFermiMatrix_diracZ_negHelicity
  linarith

private theorem momPos_gaussian_mean (t : ℝ) :
    ∫ x : Vd 43, x (smKCoord 2) * (Real.exp (t * x (smKCoord 2)) * gaussD x) ^ 2 =
      (2 * t) * ∫ x : Vd 43, (Real.exp (t * x (smKCoord 2)) * gaussD x) ^ 2 := by
  let w : Vd 43 := EuclideanSpace.single (smKCoord 2) (2 * t)
  have hshift_eq : ∀ x : Vd 43,
      Real.exp (t * x (smKCoord 2)) * gaussD x = Real.exp (t ^ 2) * gaussD (x - w) := by
    intro x; unfold gaussD; rw [← Real.exp_add, ← Real.exp_add]; congr 1
    have hnorm : ‖x - w‖ ^ 2 = ‖x‖ ^ 2 - 4 * t * x (smKCoord 2) + 4 * t ^ 2 := by
      rw [norm_sub_sq_real]
      have hinner : inner ℝ x w = 2 * t * x (smKCoord 2) := by
        simp [w, EuclideanSpace.inner_single_right]
      have hw : ‖w‖ ^ 2 = 4 * t ^ 2 := by
        rw [EuclideanSpace.norm_single, Real.norm_eq_abs, sq_abs]
        ring
      rw [hinner, hw]; ring
    linarith
  have h1 : ∫ x : Vd 43, x (smKCoord 2) * (Real.exp (t * x (smKCoord 2)) * gaussD x) ^ 2 =
      ∫ y : Vd 43, (y (smKCoord 2) + 2 * t) * (Real.exp (t ^ 2) * gaussD y) ^ 2 := by
    have hshift := MeasureTheory.integral_add_right_eq_self (μ := (volume : Measure (Vd 43)))
      (fun x : Vd 43 => x (smKCoord 2) * (Real.exp (t * x (smKCoord 2)) * gaussD x) ^ 2) w
    rw [← hshift]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    simp only [hshift_eq, add_sub_cancel_right]
    have hyw : (y + w) (smKCoord 2) = y (smKCoord 2) + 2 * t := by
      simp [w, EuclideanSpace.single_apply]
    rw [hyw]
  have h2 : ∫ x : Vd 43, (Real.exp (t * x (smKCoord 2)) * gaussD x) ^ 2 =
      ∫ y : Vd 43, (Real.exp (t ^ 2) * gaussD y) ^ 2 := by
    have hshift := MeasureTheory.integral_add_right_eq_self (μ := (volume : Measure (Vd 43)))
      (fun x : Vd 43 => (Real.exp (t * x (smKCoord 2)) * gaussD x) ^ 2) w
    rw [← hshift]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    simp only [hshift_eq, add_sub_cancel_right]
  have hodd : ∫ y : Vd 43, y (smKCoord 2) * (Real.exp (t ^ 2) * gaussD y) ^ 2 = 0 := by
    have hneg := MeasureTheory.integral_neg_eq_self (μ := (volume : Measure (Vd 43)))
      (fun y : Vd 43 => y (smKCoord 2) * (Real.exp (t ^ 2) * gaussD y) ^ 2)
    have hev : (fun y : Vd 43 => (-y) (smKCoord 2) * (Real.exp (t ^ 2) * gaussD (-y)) ^ 2) =
        fun y : Vd 43 => -(y (smKCoord 2) * (Real.exp (t ^ 2) * gaussD y) ^ 2) := by
      funext y; simp [gaussD, norm_neg]
    rw [hev, integral_neg] at hneg; linarith
  have hint_odd : Integrable (fun y : Vd 43 => y (smKCoord 2) * (Real.exp (t ^ 2) * gaussD y) ^ 2)
      volume := by
    have hcm : Continuous (fun y : Vd 43 => y (smKCoord 2) * (Real.exp (t ^ 2) * gaussD y) ^ 2) :=
      (PiLp.continuous_apply 2 _ _).mul ((continuous_const.mul continuous_gaussD).pow 2)
    have hm := (integrable_gauss (d := 43) (c := 1 / 4) (by norm_num)).const_mul
      (4 * Real.exp (2 * t ^ 2))
    refine hm.mono' hcm.aestronglyMeasurable (Filter.Eventually.of_forall fun y => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg (Real.exp (t ^ 2) * gaussD y)),
      mul_pow, sq (Real.exp (t ^ 2)), ← Real.exp_add]
    unfold gaussD; rw [sq (Real.exp _), ← Real.exp_add]
    have hy : |y (smKCoord 2)| ≤ ‖y‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le y (smKCoord 2)
    have hbd : ‖y‖ * Real.exp (-‖y‖ ^ 2 / 4) ≤ 4 := by
      have hlin := Real.add_one_le_exp (‖y‖ ^ 2 / 4)
      have hm1 : Real.exp (‖y‖ ^ 2 / 4) * Real.exp (-‖y‖ ^ 2 / 4) = 1 := by
        rw [← Real.exp_add]; ring_nf; simp
      nlinarith [sq_nonneg (‖y‖ - 2), Real.exp_pos (-‖y‖ ^ 2 / 4)]
    calc |y (smKCoord 2)| * (Real.exp (t ^ 2 + t ^ 2) * Real.exp (-‖y‖ ^ 2 / 4 + -‖y‖ ^ 2 / 4))
        = Real.exp (2 * t ^ 2) * (|y (smKCoord 2)| * Real.exp (-‖y‖ ^ 2 / 4)) *
            Real.exp (-(1 / 4 : ℝ) * ‖y‖ ^ 2) := by
          rw [show t ^ 2 + t ^ 2 = 2 * t ^ 2 by ring,
              show -‖y‖ ^ 2 / 4 + -‖y‖ ^ 2 / 4 = -‖y‖ ^ 2 / 4 + -(1 / 4 : ℝ) * ‖y‖ ^ 2 by ring,
              Real.exp_add]; ring
      _ ≤ Real.exp (2 * t ^ 2) * 4 * Real.exp (-(1 / 4 : ℝ) * ‖y‖ ^ 2) := by
          gcongr; exact (mul_le_mul_of_nonneg_right hy (Real.exp_pos _).le).trans hbd
      _ = 4 * Real.exp (2 * t ^ 2) * Real.exp (-(1 / 4 : ℝ) * ‖y‖ ^ 2) := by ring
  have hint_ev : Integrable (fun y : Vd 43 => (2 * t) * (Real.exp (t ^ 2) * gaussD y) ^ 2)
      volume := by
    have hm := (integrable_gauss (d := 43) (c := 1 / 2) (by norm_num)).const_mul
      ((2 * t) * Real.exp (2 * t ^ 2))
    refine hm.congr (Filter.Eventually.of_forall fun y => ?_)
    dsimp only
    unfold gaussD
    rw [mul_pow, ← Real.exp_nat_mul, ← Real.exp_nat_mul]
    ring_nf
  rw [h1, h2]
  have hsplit : (fun y : Vd 43 => (y (smKCoord 2) + 2 * t) * (Real.exp (t ^ 2) * gaussD y) ^ 2) =
      fun y : Vd 43 => y (smKCoord 2) * (Real.exp (t ^ 2) * gaussD y) ^ 2 +
        (2 * t) * (Real.exp (t ^ 2) * gaussD y) ^ 2 := by funext y; ring
  rw [hsplit, integral_add hint_odd hint_ev, hodd, zero_add, integral_const_mul]

private theorem momPos_dirac_scalar_unbounded (M : ℝ) :
    ∃ u : polyGaussCore (d := 43),
      (u : L2d 43) ≠ 0 ∧
      -48 * (inner ℂ (u : L2d 43) (xL (smKCoord 2) u)).re <
        -M * ‖(u : L2d 43)‖ ^ 2 := by
  let t : ℝ := max M 0 + 1
  obtain ⟨gLp, hg_coe, hg_tend⟩ := tendsto_pgLp_exp_mul 1 (fun x => by simp) t
  obtain ⟨kgLp, hkg_coe, hkg_tend⟩ := tendsto_pgLp_exp_mul (X (smKCoord 2))
    (fun x => by
      simp only [eval_X, Complex.norm_real, Real.norm_eq_abs]
      linarith [show |x (smKCoord 2)| ≤ ‖x‖ from by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x (smKCoord 2)]) t
  have hg_ne : gLp ≠ 0 := by
    intro h0
    have hae : (gLp : Vd 43 → ℂ) =ᵐ[volume] 0 := by rw [h0]; exact Lp.coeFn_zero _ _ _
    have hfalse : ∀ᵐ _x : Vd 43 ∂volume, False := by
      filter_upwards [hae, hg_coe] with x h1 h2
      rw [h1, Pi.zero_apply, map_one, one_mul] at h2
      have h0r : Real.exp (t * x (smKCoord 2)) * gaussD x = 0 := by
        exact_mod_cast h2.symm
      exact (mul_pos (Real.exp_pos _) (gaussD_pos x)).ne' h0r
    have huniv : (volume : Measure (Vd 43)) Set.univ = 0 := by simpa using ae_iff.mp hfalse
    exact (Metric.measure_ball_pos (volume : Measure (Vd 43)) 0 one_pos).ne'
      (measure_mono_null (Set.subset_univ _) huniv)
  have hnorm_gLp : ‖gLp‖ ^ 2 = ∫ x : Vd 43, (Real.exp (t * x (smKCoord 2)) * gaussD x) ^ 2 := by
    have hre : ‖gLp‖ ^ 2 = RCLike.re ⟪gLp, gLp⟫_ℂ := @norm_sq_eq_re_inner ℂ _ _ _ _ gLp
    have hin : ⟪gLp, gLp⟫_ℂ = ∫ x : Vd 43,
        (((Real.exp (t * x (smKCoord 2)) * gaussD x) ^ 2 : ℝ) : ℂ) := by
      rw [L2.inner_def]; refine integral_congr_ae ?_
      filter_upwards [hg_coe] with x hx
      rw [hx, map_one, one_mul, RCLike.inner_apply', Complex.conj_ofReal, ← Complex.ofReal_mul]
      congr 1; ring
    rw [hre, hin, integral_complex_ofReal]; simp
  have hpos_int : 0 < ∫ x : Vd 43, (Real.exp (t * x (smKCoord 2)) * gaussD x) ^ 2 := by
    rw [← hnorm_gLp]; exact sq_pos_of_pos (norm_pos_iff.mpr hg_ne)
  have hmean_eq := momPos_gaussian_mean t
  have hlim_norm : Tendsto (fun N => ‖pgLp (1 * momPosTaylorPoly t N)‖ ^ 2) atTop
      (𝓝 (∫ x : Vd 43, (Real.exp (t * x (smKCoord 2)) * gaussD x) ^ 2)) := by
    simpa only [hnorm_gLp] using hg_tend.norm.pow 2
  have hlim_k : Tendsto (fun N => (inner ℂ (pgLp (1 * momPosTaylorPoly t N))
        (pgLp (X (smKCoord 2) * momPosTaylorPoly t N))).re) atTop
      (𝓝 ((2 * t) * ∫ x : Vd 43, (Real.exp (t * x (smKCoord 2)) * gaussD x) ^ 2)) := by
    have hre : Tendsto (fun N => (inner ℂ (pgLp (1 * momPosTaylorPoly t N))
        (pgLp (X (smKCoord 2) * momPosTaylorPoly t N))).re) atTop
        (𝓝 (inner ℂ gLp kgLp : ℂ).re) :=
      (Complex.continuous_re.tendsto _).comp (Filter.Tendsto.inner (𝕜 := ℂ) hg_tend hkg_tend)
    have hval : (inner ℂ gLp kgLp : ℂ).re =
        (2 * t) * ∫ x : Vd 43, (Real.exp (t * x (smKCoord 2)) * gaussD x) ^ 2 := by
      have hin : inner ℂ gLp kgLp = ∫ x : Vd 43,
          ((x (smKCoord 2) * (Real.exp (t * x (smKCoord 2)) * gaussD x) ^ 2 : ℝ) : ℂ) := by
        rw [L2.inner_def]; refine integral_congr_ae ?_
        filter_upwards [hg_coe, hkg_coe] with x hx hy
        rw [hx, hy, map_one, one_mul, eval_X, RCLike.inner_apply', Complex.conj_ofReal,
          ← Complex.ofReal_mul, ← Complex.ofReal_mul]
        congr 1; ring
      rw [hin, integral_complex_ofReal, Complex.ofReal_re, hmean_eq]
    simpa only [hval] using hre
  have hdiff : Tendsto (fun N =>
      -48 * (inner ℂ (pgLp (1 * momPosTaylorPoly t N))
        (pgLp (X (smKCoord 2) * momPosTaylorPoly t N))).re +
        M * ‖pgLp (1 * momPosTaylorPoly t N)‖ ^ 2) atTop
      (𝓝 ((-96 * t + M) * ∫ x : Vd 43, (Real.exp (t * x (smKCoord 2)) * gaussD x) ^ 2)) := by
    have h1 := (hlim_k.const_mul (-48 : ℝ)).add (hlim_norm.const_mul M)
    convert h1 using 2; ring
  have hneg : (-96 * t + M) * ∫ x : Vd 43, (Real.exp (t * x (smKCoord 2)) * gaussD x) ^ 2 < 0 :=
    mul_neg_of_neg_of_pos
      (by have := le_max_left M 0; have := le_max_right M 0; dsimp [t]; linarith) hpos_int
  obtain ⟨N, hN1, hN2⟩ :=
    ((hdiff.eventually (Iio_mem_nhds hneg)).and (hlim_norm.eventually (Ioi_mem_nhds hpos_int))).exists
  let uN : polyGaussCore (d := 43) := ⟨pgLp (1 * momPosTaylorPoly t N), pgLp_mem_core _⟩
  refine ⟨uN, ?_, ?_⟩
  · intro h0
    have hcz : ‖pgLp (1 * momPosTaylorPoly t N)‖ ^ 2 = 0 := by
      change ‖(uN : L2d 43)‖ ^ 2 = 0; rw [h0, norm_zero, sq, mul_zero]
    linarith
  · have hx : xL (smKCoord 2) uN = pgLp (X (smKCoord 2) * momPosTaylorPoly t N) :=
      (xL_pgLp (smKCoord 2) (1 * momPosTaylorPoly t N)).trans (by rw [one_mul])
    rw [hx]; change -48 * _ < -M * ‖pgLp (1 * momPosTaylorPoly t N)‖ ^ 2
    linarith

/-- **The free chiral spatial Dirac term `∑ k_j ⊗ α^j` of the Standard Model is unbounded below**
on `polyGaussCore 43 ⊗ FermiFock 96` — separating unconditional ESA from lower boundedness. -/
theorem smPhysical96_freeDirac_unbounded_below (M : ℝ) :
    ∃ v : coupledCore (polyGaussCore (d := 43)) (Finset (Fin 96)),
      (v : CoupledSpace (L2d 43) (Finset (Fin 96))) ≠ 0 ∧
      quadForm
        (∑ j : Fin 3, tensorMatOp (xL (smKCoord j)) (toFermiMatrix (smDirac1P j))) v <
      -M * ‖(v : CoupledSpace (L2d 43) (Finset (Fin 96)))‖ ^ 2 := by
  obtain ⟨u, hu_ne, hu_lt⟩ := momPos_dirac_scalar_unbounded M
  refine ⟨singleCoupledVec negHelicityOcc u, ?_, ?_⟩
  · intro h0
    have hns := singleCoupledVec_norm_sq negHelicityOcc u
    rw [h0, norm_zero, sq, mul_zero] at hns
    have hpos : 0 < ‖(u : L2d 43)‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu_ne)
    linarith
  · rw [smDirac_quadForm_negHelicity u, singleCoupledVec_norm_sq negHelicityOcc u]
    exact hu_lt

/-! ## Part 3 — Single Koszul-signed mixed graded outer Fock lift `Γ_s(H_even) ⊗ Γ_a(H_odd)` (`SM-DF3`) -/

/-- Density of the finite-particle fermionic Fock domain `hfermionicFockDom Ho Do`. -/
theorem dense_hfermionicFockDom (Ho : IPSpace) [CompleteSpace Ho.carrier]
    (Do : Submodule ℂ Ho.carrier) (hd : Dense (Do : Set Ho.carrier)) :
    Dense (hfermionicFockDom Ho Do : Set (hfermionicFock Ho)) := by
  refine dsCore_dense (fun n => ?_)
  rw [Metric.dense_iff]
  intro y ε hε
  obtain ⟨x, hxD, hdist⟩ := Metric.mem_closure_iff.mp
    (dense_fockSectorDom Ho Do hd n (y : fockSector Ho n)) ε hε
  refine ⟨⟨cfermionicProj Ho n x, ⟨x, rfl⟩⟩, ?_, ?_⟩
  · rw [Metric.mem_ball, dist_comm, dist_eq_norm]
    rw [dist_eq_norm] at hdist
    have hnorm_proj : ∀ v : fockSector Ho n, ‖cfermionicProj Ho n v‖ ≤ ‖v‖ := fun v => by
      rw [cfermionicProj, UnitaryRep.avgProj_apply, norm_smul]
      have hinv : ‖(Fintype.card (Equiv.Perm (Fin n)) : ℂ)⁻¹‖ =
          (Fintype.card (Equiv.Perm (Fin n)) : ℝ)⁻¹ := by
        rw [norm_inv, Complex.norm_natCast]
      rw [hinv]
      have hsum : ‖∑ σ : Equiv.Perm (Fin n), (csignRep Ho n).act σ v‖ ≤
          (Fintype.card (Equiv.Perm (Fin n)) : ℝ) * ‖v‖ :=
        (norm_sum_le _ _).trans (by
          rw [Finset.sum_congr rfl fun σ _ => (csignRep Ho n).norm_act σ v,
              Finset.sum_const, Finset.card_univ, nsmul_eq_mul])
      have hpos : (0 : ℝ) < (Fintype.card (Equiv.Perm (Fin n)) : ℝ) := by
        exact_mod_cast Fintype.card_pos (α := Equiv.Perm (Fin n))
      calc (Fintype.card (Equiv.Perm (Fin n)) : ℝ)⁻¹ *
              ‖∑ σ : Equiv.Perm (Fin n), (csignRep Ho n).act σ v‖
          ≤ (Fintype.card (Equiv.Perm (Fin n)) : ℝ)⁻¹ *
              ((Fintype.card (Equiv.Perm (Fin n)) : ℝ) * ‖v‖) :=
            mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hpos.le)
        _ = ‖v‖ := by field_simp [hpos.ne']
    have hy : cfermionicProj Ho n (y : fockSector Ho n) = (y : fockSector Ho n) := by
      obtain ⟨w, hw⟩ := y.2
      rw [← hw]
      exact (isReducingProjection_cfermionicProj Ho n).apply_of_mem_range ⟨w, rfl⟩
    rw [norm_sub_rev]
    change ‖cfermionicProj Ho n x - (y : fockSector Ho n)‖ < ε
    rw [← hy, ← map_sub]
    calc ‖cfermionicProj Ho n (x - (y : fockSector Ho n))‖
        ≤ ‖x - (y : fockSector Ho n)‖ := hnorm_proj _
      _ = ‖(y : fockSector Ho n) - x‖ := norm_sub_rev _ _
      _ < ε := hdist
  · show cfermionicProj Ho n x ∈ fockSectorDom Ho Do n
    exact (csignRep Ho n).avgProj_mem (csignRep_mem_fockSectorDom Ho Do n) x hxD

/-- Bundled Hilbert space of the bosonic (symmetric) Fock space over `He`. -/
def hbosonicFockIP (He : IPSpace) [CompleteSpace He.carrier] : IPSpace :=
  ⟨hbosonicFock He⟩

instance completeSpace_hbosonicFockIP (He : IPSpace) [CompleteSpace He.carrier] :
    CompleteSpace (hbosonicFockIP He).carrier :=
  inferInstanceAs (CompleteSpace (hbosonicFock He))

/-- Bundled Hilbert space of the fermionic (antisymmetric) Fock space over `Ho`. -/
def hfermionicFockIP (Ho : IPSpace) [CompleteSpace Ho.carrier] : IPSpace :=
  ⟨hfermionicFock Ho⟩

instance completeSpace_hfermionicFockIP (Ho : IPSpace) [CompleteSpace Ho.carrier] :
    CompleteSpace (hfermionicFockIP Ho).carrier :=
  inferInstanceAs (CompleteSpace (hfermionicFock Ho))

/-- **Mixed graded outer Fock space** `Γ_s(H_even) ⊗̂ Γ_a(H_odd)`. -/
abbrev GradedOuterFock (He Ho : IPSpace) [CompleteSpace He.carrier] [CompleteSpace Ho.carrier] :
    Type :=
  ctensor (hbosonicFockIP He) (hfermionicFockIP Ho)

/-- The dense finite-particle domain of `dΓ_graded(h)`. -/
def gradedOuterDom (He Ho : IPSpace) [CompleteSpace He.carrier] [CompleteSpace Ho.carrier]
    (De : Submodule ℂ He.carrier) (Do : Submodule ℂ Ho.carrier) :
    Submodule ℂ (GradedOuterFock He Ho) :=
  cpairDom (hbosonicFockIP He) (hfermionicFockIP Ho)
    (hbosonicFockDom He De) (hfermionicFockDom Ho Do)

/-- **The single mixed graded outer Hamiltonian**
`dΓ_graded(h) = dΓ_s(h_even) ⊗ 1 + 1 ⊗ dΓ_a(h_odd)` on `Γ_s(H_even) ⊗̂ Γ_a(H_odd)`. -/
def dGammaGraded (He Ho : IPSpace) [CompleteSpace He.carrier] [CompleteSpace Ho.carrier]
    (De : Submodule ℂ He.carrier) (Do : Submodule ℂ Ho.carrier)
    (Ae : De →ₗ[ℂ] He.carrier) (Ao : Do →ₗ[ℂ] Ho.carrier) :
    gradedOuterDom He Ho De Do →ₗ[ℂ] GradedOuterFock He Ho :=
  cpairOp (hbosonicFockIP He) (hfermionicFockIP Ho)
    (hbosonicFockDom He De) (hfermionicFockDom Ho Do)
    (hbosonicFockOp He De Ae) (hfermionicFockOp Ho Do Ao)

/-- **Symmetry of `dΓ_graded(h)`** on the mixed graded finite-particle domain. -/
theorem dGammaGraded_symmetricOn (He Ho : IPSpace) [CompleteSpace He.carrier]
    [CompleteSpace Ho.carrier]
    {De : Submodule ℂ He.carrier} {Do : Submodule ℂ Ho.carrier}
    (Ae : De →ₗ[ℂ] He.carrier) (Ao : Do →ₗ[ℂ] Ho.carrier)
    (hSe : SymmetricOn De Ae) (hSo : SymmetricOn Do Ao) :
    SymmetricOn (gradedOuterDom He Ho De Do) (dGammaGraded He Ho De Do Ae Ao) :=
  symmetricOn_cpairOp (hbosonicFockIP He) (hfermionicFockIP Ho)
    (hbosonicFockDom He De) (hfermionicFockDom Ho Do)
    (hbosonicFockOp He De Ae) (hfermionicFockOp Ho Do Ao)
    (hbosonicFock_symmetricOn Ae hSe) (hfermionicFock_symmetricOn Ao hSo)

/-- **Essential self-adjointness of `dΓ_graded(h)`** — requires only ESA of each sector,
**not** lower boundedness (so it handles chiral Dirac Hamiltonians directly!). -/
theorem dGammaGraded_esa (He Ho : IPSpace) [CompleteSpace He.carrier]
    [CompleteSpace Ho.carrier]
    {De : Submodule ℂ He.carrier} {Do : Submodule ℂ Ho.carrier}
    (Ae : De →ₗ[ℂ] He.carrier) (Ao : Do →ₗ[ℂ] Ho.carrier)
    (hDe : Dense (De : Set He.carrier)) (hDo : Dense (Do : Set Ho.carrier))
    (hSe : SymmetricOn De Ae) (hSo : SymmetricOn Do Ao)
    (hEe : EssentiallySelfAdjointOn De Ae) (hEo : EssentiallySelfAdjointOn Do Ao) :
    EssentiallySelfAdjointOn (gradedOuterDom He Ho De Do) (dGammaGraded He Ho De Do Ae Ao) :=
  essentiallySelfAdjointOn_cpairDom_esa
    (Hs := hbosonicFockIP He) (Ks := hfermionicFockIP Ho)
    (hbosonicFockOp He De Ae) (hfermionicFockOp Ho Do Ao)
    (dense_hbosonicFockDom He De hDe) (dense_hfermionicFockDom Ho Do hDo)
    (hbosonicFock_symmetricOn Ae hSe) (hfermionicFock_symmetricOn Ao hSo)
    (hbosonicFock_esa Ae hDe hSe hEe) (hfermionicFock_esa Ao hDo hSo hEo)

/-- **Complete unitary Stone flow of `dΓ_graded(h)`** on `Γ_s(H_even) ⊗̂ Γ_a(H_odd)`. -/
theorem dGammaGraded_stone_flow (He Ho : IPSpace) [CompleteSpace He.carrier]
    [CompleteSpace Ho.carrier]
    {De : Submodule ℂ He.carrier} {Do : Submodule ℂ Ho.carrier}
    (Ae : De →ₗ[ℂ] He.carrier) (Ao : Do →ₗ[ℂ] Ho.carrier)
    (hDe : Dense (De : Set He.carrier)) (hDo : Dense (Do : Set Ho.carrier))
    (hSe : SymmetricOn De Ae) (hSo : SymmetricOn Do Ao)
    (hEe : EssentiallySelfAdjointOn De Ae) (hEo : EssentiallySelfAdjointOn Do Ao) :
    ∃ (T : UnboundedSelfAdjoint (GradedOuterFock He Ho))
      (U : ℝ → (GradedOuterFock He Ho →L[ℂ] GradedOuterFock He Ho)),
      IsSelfAdjointExtension (dGammaGraded He Ho De Do Ae Ao) T.op ∧ IsStoneFlow T U :=
  tensorSum_stone_flow_esa
    (Hs := hbosonicFockIP He) (Ks := hfermionicFockIP Ho)
    (hbosonicFockOp He De Ae) (hfermionicFockOp Ho Do Ao)
    (dense_hbosonicFockDom He De hDe) (dense_hfermionicFockDom Ho Do hDo)
    (hbosonicFock_symmetricOn Ae hSe) (hfermionicFock_symmetricOn Ao hSo)
    (hbosonicFock_esa Ae hDe hSe hEe) (hfermionicFock_esa Ao hDo hSo hEo)

/-- The empty outer vacuum vector `Ω_s` in `hbosonicFock He`. -/
def bosonicVac (He : IPSpace) [CompleteSpace He.carrier] (De : Submodule ℂ He.carrier) :
    hbosonicFockDom He De :=
  let v0 : ↥(sector (cbosonicProj He 0)) :=
    ⟨sectorEmb He 0 ((1 : ℂ) : (He.pow 0).carrier), by
      rw [mem_cbosonicSector_iff]
      intro σ
      have h1 : σ = 1 := Subsingleton.elim σ 1
      subst h1
      exact (cpermRep He 0).act_one _⟩
  let f : hbosonicFock He := lp.single 2 0 v0
  ⟨f,
    ⟨({0} : Finset ℕ).finite_toSet.subset (fun n hn => by
        by_contra hne
        have hne' : n ≠ 0 := by simpa using hne
        have hz : f n = 0 := by
          dsimp only [f]
          exact lp.single_apply_ne (E := fun n => ↥(sector (cbosonicProj He n))) 2 0 v0 hne'
        exact hn hz),
      fun n => by
        by_cases hn : n = 0
        · subst hn
          refine ⟨((1 : ℂ) : ((domSpace He De).pow 0).carrier), ?_, ?_⟩
          · exact ⟨((1 : ℂ) : ((domSpace He De).pow 0).carrier), rfl⟩
          · have hf0 : f 0 = v0 := by
              dsimp only [f]
              exact lp.single_apply_self (E := fun n => ↥(sector (cbosonicProj He n))) 2 0 v0
            change sectorEmb He 0 ((1 : ℂ) : (He.pow 0).carrier) = (f 0 : fockSector He 0)
            rw [hf0]
        · have hfn : f n = 0 := by
            dsimp only [f]
            exact lp.single_apply_ne (E := fun n => ↥(sector (cbosonicProj He n))) 2 0 v0 hn
          exact ⟨0, Submodule.zero_mem _, by
            change (sectorEmb He n) 0 = (f n : fockSector He n)
            rw [hfn, map_zero]; rfl⟩⟩⟩

/-- The empty outer vacuum vector `Ω_a` in `hfermionicFock Ho`. -/
def fermionicVac (Ho : IPSpace) [CompleteSpace Ho.carrier] (Do : Submodule ℂ Ho.carrier) :
    hfermionicFockDom Ho Do :=
  let v0 : ↥(sector (cfermionicProj Ho 0)) :=
    ⟨sectorEmb Ho 0 ((1 : ℂ) : (Ho.pow 0).carrier), by
      rw [mem_cfermionicSector_iff]
      intro σ
      have h1 : σ = 1 := Subsingleton.elim σ 1
      subst h1
      exact (csignRep Ho 0).act_one _⟩
  let f : hfermionicFock Ho := lp.single 2 0 v0
  ⟨f,
    ⟨({0} : Finset ℕ).finite_toSet.subset (fun n hn => by
        by_contra hne
        have hne' : n ≠ 0 := by simpa using hne
        have hz : f n = 0 := by
          dsimp only [f]
          exact lp.single_apply_ne (E := fun n => ↥(sector (cfermionicProj Ho n))) 2 0 v0 hne'
        exact hn hz),
      fun n => by
        by_cases hn : n = 0
        · subst hn
          refine ⟨((1 : ℂ) : ((domSpace Ho Do).pow 0).carrier), ?_, ?_⟩
          · exact ⟨((1 : ℂ) : ((domSpace Ho Do).pow 0).carrier), rfl⟩
          · have hf0 : f 0 = v0 := by
              dsimp only [f]
              exact lp.single_apply_self (E := fun n => ↥(sector (cfermionicProj Ho n))) 2 0 v0
            change sectorEmb Ho 0 ((1 : ℂ) : (Ho.pow 0).carrier) = (f 0 : fockSector Ho 0)
            rw [hf0]
        · have hfn : f n = 0 := by
            dsimp only [f]
            exact lp.single_apply_ne (E := fun n => ↥(sector (cfermionicProj Ho n))) 2 0 v0 hn
          exact ⟨0, Submodule.zero_mem _, by
            change (sectorEmb Ho n) 0 = (f n : fockSector Ho n)
            rw [hfn, map_zero]; rfl⟩⟩⟩

/-- **Outer vacuum annihilation:** `dΓ_graded(h)(Ω_s ⊗ Ω_a) = 0` identically (from the
rightmost outer annihilator, never from stripping inner constants). -/
theorem dGammaGraded_vacuum_annihilation (He Ho : IPSpace) [CompleteSpace He.carrier]
    [CompleteSpace Ho.carrier]
    (De : Submodule ℂ He.carrier) (Do : Submodule ℂ Ho.carrier)
    (Ae : De →ₗ[ℂ] He.carrier) (Ao : Do →ₗ[ℂ] Ho.carrier) :
    sumPoly (hbosonicFockIP He) (hfermionicFockIP Ho)
      (hbosonicFockDom He De) (hfermionicFockDom Ho Do)
      (hbosonicFockOp He De Ae) (hfermionicFockOp Ho Do Ao)
      (bosonicVac He De ⊗ₜ[ℂ] fermionicVac Ho Do) = 0 := by
  rw [sumPoly_tmul]
  have hbe : hbosonicFockOp He De Ae (bosonicVac He De) = 0 := by
    refine lp.ext (funext fun n => Subtype.ext ?_)
    cases n with
    | zero =>
      have hv : ((bosonicVac He De).val 0 : fockSector He 0) =
          sectorEmb He 0 ((1 : ℂ) : (He.pow 0).carrier) := by
        dsimp only [bosonicVac]; rw [lp.single_apply_self]
      have hpush := pushOp_apply (sectorEmb He 0) (sectorOp He De Ae 0)
        ⟨((bosonicVac He De).val 0 : fockSector He 0), (bosonicVac He De).2.2 0⟩
        ⟨((1 : ℂ) : (He.pow 0).carrier), ⟨((1 : ℂ) : ((domSpace He De).pow 0).carrier), rfl⟩⟩ hv
      have hzero : sectorOp He De Ae 0
          ⟨((1 : ℂ) : (He.pow 0).carrier),
            ⟨((1 : ℂ) : ((domSpace He De).pow 0).carrier), rfl⟩⟩ = 0 := by
        change derPow He De Ae 0 ((1 : ℂ) : ((domSpace He De).pow 0).carrier) = 0; rfl
      exact hpush.trans (by rw [hzero, map_zero]; rfl)
    | succ n =>
      have hv : ((bosonicVac He De).val (n + 1) : fockSector He (n + 1)) = 0 := by
        dsimp only [bosonicVac]; rw [lp.single_apply_ne 2 0 _ (Nat.succ_ne_zero n)]; rfl
      have h0 : (⟨((bosonicVac He De).val (n + 1) : fockSector He (n + 1)),
          (bosonicVac He De).2.2 (n + 1)⟩ : fockSectorDom He De (n + 1)) = 0 := Subtype.ext hv
      change fockSectorOp He De Ae (n + 1) ⟨((bosonicVac He De).val (n + 1) : fockSector He (n + 1)),
        (bosonicVac He De).2.2 (n + 1)⟩ = 0
      rw [h0, map_zero]
  have hfo : hfermionicFockOp Ho Do Ao (fermionicVac Ho Do) = 0 := by
    refine lp.ext (funext fun n => Subtype.ext ?_)
    cases n with
    | zero =>
      have hv : ((fermionicVac Ho Do).val 0 : fockSector Ho 0) =
          sectorEmb Ho 0 ((1 : ℂ) : (Ho.pow 0).carrier) := by
        dsimp only [fermionicVac]; rw [lp.single_apply_self]
      have hpush := pushOp_apply (sectorEmb Ho 0) (sectorOp Ho Do Ao 0)
        ⟨((fermionicVac Ho Do).val 0 : fockSector Ho 0), (fermionicVac Ho Do).2.2 0⟩
        ⟨((1 : ℂ) : (Ho.pow 0).carrier), ⟨((1 : ℂ) : ((domSpace Ho Do).pow 0).carrier), rfl⟩⟩ hv
      have hzero : sectorOp Ho Do Ao 0
          ⟨((1 : ℂ) : (Ho.pow 0).carrier),
            ⟨((1 : ℂ) : ((domSpace Ho Do).pow 0).carrier), rfl⟩⟩ = 0 := by
        change derPow Ho Do Ao 0 ((1 : ℂ) : ((domSpace Ho Do).pow 0).carrier) = 0; rfl
      exact hpush.trans (by rw [hzero, map_zero]; rfl)
    | succ n =>
      have hv : ((fermionicVac Ho Do).val (n + 1) : fockSector Ho (n + 1)) = 0 := by
        dsimp only [fermionicVac]; rw [lp.single_apply_ne 2 0 _ (Nat.succ_ne_zero n)]; rfl
      have h0 : (⟨((fermionicVac Ho Do).val (n + 1) : fockSector Ho (n + 1)),
          (fermionicVac Ho Do).2.2 (n + 1)⟩ : fockSectorDom Ho Do (n + 1)) = 0 := Subtype.ext hv
      change fockSectorOp Ho Do Ao (n + 1) ⟨((fermionicVac Ho Do).val (n + 1) : fockSector Ho (n + 1)),
        (fermionicVac Ho Do).2.2 (n + 1)⟩ = 0
      rw [h0, map_zero]
  change (hbosonicFockOp He De Ae (bosonicVac He De)) ⊗ₜ[ℂ] ((fermionicVac Ho Do).val) +
    ((bosonicVac He De).val) ⊗ₜ[ℂ] (hfermionicFockOp Ho Do Ao (fermionicVac Ho Do)) = 0
  rw [hbe, hfo, TensorProduct.zero_tmul, TensorProduct.tmul_zero, add_zero]

private theorem derPow_add_smul (Hs : IPSpace) {D : Submodule ℂ Hs.carrier}
    (A B : D →ₗ[ℂ] Hs.carrier) (c : ℂ) :
    ∀ (n : ℕ) (w : ((domSpace Hs D).pow n).carrier),
      derPow Hs D (A + c • B) n w = derPow Hs D A n w + c • derPow Hs D B n w
  | 0, w => by simp [derPow_zero]
  | n + 1, w => by
      induction w using TensorProduct.induction_on with
      | zero => simp
      | tmul a b =>
        change (TensorProduct.map (A + c • B) (inclPow Hs D n).toLinearMap +
            TensorProduct.map D.subtype (derPow Hs D (A + c • B) n)) (a ⊗ₜ[ℂ] b) =
          (TensorProduct.map A (inclPow Hs D n).toLinearMap +
            TensorProduct.map D.subtype (derPow Hs D A n)) (a ⊗ₜ[ℂ] b) +
          c • (TensorProduct.map B (inclPow Hs D n).toLinearMap +
            TensorProduct.map D.subtype (derPow Hs D B n)) (a ⊗ₜ[ℂ] b)
        simp only [LinearMap.add_apply, TensorProduct.map_tmul, LinearMap.smul_apply,
          TensorProduct.add_tmul, TensorProduct.tmul_add, TensorProduct.smul_tmul',
          TensorProduct.tmul_smul, smul_add, derPow_add_smul Hs A B c n b]
        abel
      | add x y hx hy => simp [hx, hy, smul_add]; abel

private theorem sumPoly_shift_generic (Hs Ks : IPSpace)
    (DH : Submodule ℂ Hs.carrier) (DK : Submodule ℂ Ks.carrier)
    (AH NH : DH →ₗ[ℂ] Hs.carrier) (AK NK : DK →ₗ[ℂ] Ks.carrier) (c : ℂ)
    (uh : DH) (uk : DK)
    (hH : AH uh + c • NH uh = AH uh + c • NH uh) :
    ∀ (AH' : DH →ₗ[ℂ] Hs.carrier) (AK' : DK →ₗ[ℂ] Ks.carrier),
      AH' uh = AH uh + c • NH uh →
      AK' uk = AK uk + c • NK uk →
      sumPoly Hs Ks DH DK AH' AK' (uh ⊗ₜ[ℂ] uk) =
        sumPoly Hs Ks DH DK AH AK (uh ⊗ₜ[ℂ] uk) +
        c • sumPoly Hs Ks DH DK NH NK (uh ⊗ₜ[ℂ] uk) := by
  intro AH' AK' h1 h2
  have _ := hH
  have hs1 : (c • NH uh) ⊗ₜ[ℂ] (uk : Ks.carrier) = c • (NH uh ⊗ₜ[ℂ] (uk : Ks.carrier)) := by
    exact ((TensorProduct.mk ℂ Hs.carrier Ks.carrier).flip (uk : Ks.carrier)).map_smul c (NH uh)
  have hs2 : (uh : Hs.carrier) ⊗ₜ[ℂ] (c • NK uk) = c • ((uh : Hs.carrier) ⊗ₜ[ℂ] NK uk) := by
    exact (TensorProduct.mk ℂ Hs.carrier Ks.carrier (uh : Hs.carrier)).map_smul c (NK uk)
  rw [sumPoly_tmul, sumPoly_tmul, sumPoly_tmul, h1, h2,
    TensorProduct.add_tmul, TensorProduct.tmul_add, hs1, hs2, smul_add]
  abel

/-- **Graded outer shift law:** adding a constant `c • I` inside both parity sectors shifts
`dΓ_graded(h)` by `c (N_even ⊗ 1 + 1 ⊗ N_odd)` on every `(n_e, n_o)` sector. -/
theorem dGammaGraded_shift_law (He Ho : IPSpace) [CompleteSpace He.carrier]
    [CompleteSpace Ho.carrier]
    (De : Submodule ℂ He.carrier) (Do : Submodule ℂ Ho.carrier)
    (Ae : De →ₗ[ℂ] He.carrier) (Ao : Do →ₗ[ℂ] Ho.carrier) (c : ℂ)
    (ue : hbosonicFockDom He De) (uo : hfermionicFockDom Ho Do) :
    sumPoly (hbosonicFockIP He) (hfermionicFockIP Ho)
      (hbosonicFockDom He De) (hfermionicFockDom Ho Do)
      (hbosonicFockOp He De (Ae + c • De.subtype))
      (hfermionicFockOp Ho Do (Ao + c • Do.subtype))
      (ue ⊗ₜ[ℂ] uo) =
    sumPoly (hbosonicFockIP He) (hfermionicFockIP Ho)
      (hbosonicFockDom He De) (hfermionicFockDom Ho Do)
      (hbosonicFockOp He De Ae) (hfermionicFockOp Ho Do Ao)
      (ue ⊗ₜ[ℂ] uo) +
    c • sumPoly (hbosonicFockIP He) (hfermionicFockIP Ho)
      (hbosonicFockDom He De) (hfermionicFockDom Ho Do)
      (hbosonicFockOp He De De.subtype)
      (hfermionicFockOp Ho Do Do.subtype)
      (ue ⊗ₜ[ℂ] uo) := by
  have hadd_b : (hbosonicFockOp He De (Ae + c • De.subtype) ue : (hbosonicFockIP He).carrier) =
      (hbosonicFockOp He De Ae ue : (hbosonicFockIP He).carrier) +
        c • (hbosonicFockOp He De De.subtype ue : (hbosonicFockIP He).carrier) := by
    refine lp.ext (funext fun n => Subtype.ext ?_)
    obtain ⟨w, hw, hwe⟩ := ue.2.2 n
    have h1 := pushOp_apply (sectorEmb He n) (sectorOp He De (Ae + c • De.subtype) n)
      ⟨(ue.val n : fockSector He n), ue.2.2 n⟩ ⟨w, hw⟩ hwe.symm
    have h2 := pushOp_apply (sectorEmb He n) (sectorOp He De Ae n)
      ⟨(ue.val n : fockSector He n), ue.2.2 n⟩ ⟨w, hw⟩ hwe.symm
    have h3 := pushOp_apply (sectorEmb He n) (sectorOp He De De.subtype n)
      ⟨(ue.val n : fockSector He n), ue.2.2 n⟩ ⟨w, hw⟩ hwe.symm
    change pushOp (sectorEmb He n) (sectorOp He De (Ae + c • De.subtype) n)
        ⟨(ue.val n : fockSector He n), ue.2.2 n⟩ =
      pushOp (sectorEmb He n) (sectorOp He De Ae n)
        ⟨(ue.val n : fockSector He n), ue.2.2 n⟩ +
      c • pushOp (sectorEmb He n) (sectorOp He De De.subtype n)
        ⟨(ue.val n : fockSector He n), ue.2.2 n⟩
    rw [h1, h2, h3, ← map_smul, ← map_add]
    obtain ⟨w0, hw0⟩ := hw
    exact congrArg (sectorEmb He n) (by
      rw [sectorOp_apply He De (Ae + c • De.subtype) n _ w0 hw0.symm,
          sectorOp_apply He De Ae n _ w0 hw0.symm,
          sectorOp_apply He De De.subtype n _ w0 hw0.symm]
      exact derPow_add_smul He Ae De.subtype c n w0)
  have hadd_f : (hfermionicFockOp Ho Do (Ao + c • Do.subtype) uo : (hfermionicFockIP Ho).carrier) =
      (hfermionicFockOp Ho Do Ao uo : (hfermionicFockIP Ho).carrier) +
        c • (hfermionicFockOp Ho Do Do.subtype uo : (hfermionicFockIP Ho).carrier) := by
    refine lp.ext (funext fun n => Subtype.ext ?_)
    obtain ⟨w, hw, hwe⟩ := uo.2.2 n
    have h1 := pushOp_apply (sectorEmb Ho n) (sectorOp Ho Do (Ao + c • Do.subtype) n)
      ⟨(uo.val n : fockSector Ho n), uo.2.2 n⟩ ⟨w, hw⟩ hwe.symm
    have h2 := pushOp_apply (sectorEmb Ho n) (sectorOp Ho Do Ao n)
      ⟨(uo.val n : fockSector Ho n), uo.2.2 n⟩ ⟨w, hw⟩ hwe.symm
    have h3 := pushOp_apply (sectorEmb Ho n) (sectorOp Ho Do Do.subtype n)
      ⟨(uo.val n : fockSector Ho n), uo.2.2 n⟩ ⟨w, hw⟩ hwe.symm
    change pushOp (sectorEmb Ho n) (sectorOp Ho Do (Ao + c • Do.subtype) n)
        ⟨(uo.val n : fockSector Ho n), uo.2.2 n⟩ =
      pushOp (sectorEmb Ho n) (sectorOp Ho Do Ao n)
        ⟨(uo.val n : fockSector Ho n), uo.2.2 n⟩ +
      c • pushOp (sectorEmb Ho n) (sectorOp Ho Do Do.subtype n)
        ⟨(uo.val n : fockSector Ho n), uo.2.2 n⟩
    rw [h1, h2, h3, ← map_smul, ← map_add]
    obtain ⟨w0, hw0⟩ := hw
    exact congrArg (sectorEmb Ho n) (by
      rw [sectorOp_apply Ho Do (Ao + c • Do.subtype) n _ w0 hw0.symm,
          sectorOp_apply Ho Do Ao n _ w0 hw0.symm,
          sectorOp_apply Ho Do Do.subtype n _ w0 hw0.symm]
      exact derPow_add_smul Ho Ao Do.subtype c n w0)
  exact sumPoly_shift_generic (hbosonicFockIP He) (hfermionicFockIP Ho)
    (hbosonicFockDom He De) (hfermionicFockDom Ho Do)
    (hbosonicFockOp He De Ae) (hbosonicFockOp He De De.subtype)
    (hfermionicFockOp Ho Do Ao) (hfermionicFockOp Ho Do Do.subtype) c ue uo rfl
    (hbosonicFockOp He De (Ae + c • De.subtype))
    (hfermionicFockOp Ho Do (Ao + c • Do.subtype)) hadd_b hadd_f

/-- Koszul exchange sign `(-1)^{|x||y|}` for homogeneous outer grades `|x|, |y| ∈ ℕ`. -/
def koszulSwapSign (a b : ℕ) : ℂ := (-1 : ℂ) ^ (a * b)

theorem koszulSwapSign_symm (a b : ℕ) : koszulSwapSign a b = koszulSwapSign b a := by
  unfold koszulSwapSign; rw [mul_comm]

theorem koszulSwapSign_sq (a b : ℕ) : koszulSwapSign a b * koszulSwapSign a b = 1 := by
  unfold koszulSwapSign; rw [← pow_add, ← two_mul, pow_mul]; norm_num

theorem koszulSwapSign_even_left (a b : ℕ) (ha : Even a) : koszulSwapSign a b = 1 := by
  unfold koszulSwapSign; exact Even.neg_one_pow (ha.mul_right b)

theorem koszulSwapSign_odd_odd (a b : ℕ) (ha : Odd a) (hb : Odd b) : koszulSwapSign a b = -1 := by
  unfold koszulSwapSign; exact Odd.neg_one_pow (ha.mul hb)

/-- Concrete SM parity-even/odd Hilbert spaces. -/
abbrev SmEvenSpace : IPSpace := coupledIPSpace (L2d 43) EvenOcc
abbrev SmOddSpace : IPSpace := coupledIPSpace (L2d 43) OddOcc

instance : CompleteSpace SmEvenSpace.carrier :=
  inferInstanceAs (CompleteSpace (CoupledSpace (L2d 43) EvenOcc))

instance : CompleteSpace SmOddSpace.carrier :=
  inferInstanceAs (CompleteSpace (CoupledSpace (L2d 43) OddOcc))

/-- **Concrete `96`-mode SM mixed graded outer Fock lift `Γ_s(H_even) ⊗̂ Γ_a(H_odd)` is ESA**
(works unconditionally even though chiral Dirac is unbounded below!). -/
theorem smPhysical96_gradedOuter_esa (P : SmParams) (Y : SmYukawaData) :
    EssentiallySelfAdjointOn
      (gradedOuterDom SmEvenSpace SmOddSpace
        (coupledCore (polyGaussCore (d := 43)) EvenOcc)
        (coupledCore (polyGaussCore (d := 43)) OddOcc))
      (dGammaGraded SmEvenSpace SmOddSpace
        (coupledCore (polyGaussCore (d := 43)) EvenOcc)
        (coupledCore (polyGaussCore (d := 43)) OddOcc)
        (smMomContFullHam P (restrictEven (smPhysicalCouplings P Y)))
        (smMomContFullHam P (restrictOdd (smPhysicalCouplings P Y)))) :=
  dGammaGraded_esa SmEvenSpace SmOddSpace _ _
    (coupledCore_dense polyGaussCore_dense)
    (coupledCore_dense polyGaussCore_dense)
    (coupledFullHam_symmetricOn (smMomContScalarData P) _)
    (coupledFullHam_symmetricOn (smMomContScalarData P) _)
    (smPhysical96_momCont_even_esa P Y)
    (smPhysical96_momCont_odd_esa P Y)

/-- **Unique self-adjoint extension and complete unitary Stone flow of the concrete `96`-mode
SM mixed graded outer Hamiltonian `dΓ_graded(h_SM^cont)`.** -/
theorem smPhysical96_gradedOuter_stone_flow (P : SmParams) (Y : SmYukawaData) :
    ∃ (T : UnboundedSelfAdjoint (GradedOuterFock SmEvenSpace SmOddSpace))
      (U : ℝ → (GradedOuterFock SmEvenSpace SmOddSpace →L[ℂ]
        GradedOuterFock SmEvenSpace SmOddSpace)),
      IsSelfAdjointExtension
        (dGammaGraded SmEvenSpace SmOddSpace
          (coupledCore (polyGaussCore (d := 43)) EvenOcc)
          (coupledCore (polyGaussCore (d := 43)) OddOcc)
          (smMomContFullHam P (restrictEven (smPhysicalCouplings P Y)))
          (smMomContFullHam P (restrictOdd (smPhysicalCouplings P Y)))) T.op ∧
      IsStoneFlow T U :=
  dGammaGraded_stone_flow SmEvenSpace SmOddSpace _ _
    (coupledCore_dense polyGaussCore_dense)
    (coupledCore_dense polyGaussCore_dense)
    (coupledFullHam_symmetricOn (smMomContScalarData P) _)
    (coupledFullHam_symmetricOn (smMomContScalarData P) _)
    (smPhysical96_momCont_even_esa P Y)
    (smPhysical96_momCont_odd_esa P Y)

end

end BookProof.SmGradedFockEsa
