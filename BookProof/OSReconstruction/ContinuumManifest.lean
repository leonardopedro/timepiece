import Mathlib
import BookProof.Toolbox.ChapterFockNumberPreservingGap
import BookProof.OSReconstruction.ObservablePrior
import BookProof.OSReconstruction.ChapterBridgeGapInvariance
import BookProof.OSReconstruction.ChapterGeneratorTransport
import BookProof.Ultrafinitism.ChapterUltrafinitistSirk
import BookProof.Sirk.ChapterSirkCrtPrecision

/-!
# C0 — the physical object manifest

Work order: `cftproof.md`, **C0** ("bind the physical object, reference state and cutoffs
once").  This module writes the binder down in Lean and proves the two identities the
work order singles out, plus the negative controls that decide whether an alleged
continuum object is the *same* object.

## What is real here, and what is not

The final regulated Hamiltonian of the manuscript is

```text
H_sigma = dGamma(h_sigma)
        = sum_ij <e_i, h_sigma e_j> Cdag(e_i) A(e_j),
```

the complete specified interacting **inner** operator `h_sigma` (inner pair terms and
scalar terms included) enclosed between outer creation on the left and outer annihilation
on the right.  `BookProof.FockSecondQuantization.dGamma` is exactly that operator on the
finite-particle Fock algebra, and the corpus's `ChapterFockNumberPreservingGap` already
proves the identities this module needs.

* `NestedSpec` is the manifest: the specified inner column family `h_sigma`, the
  **physical cutoff** `(a, L, R)`, the **solver budget** `(m, q, precision)` kept
  separate from it, the renormalized scale, the colour rank and the reference energy.
* `NestedSpec.finalHamiltonian S = dGamma S.inner` is `H_sigma`, and
  `numberOperator = dGamma numberCol` is the outer number operator
  `N_out = dGamma(1)` — *not* a separate second quantization.
* `NestedSpec.relativeGenerator S = H_sigma - E_ref • 1` is the `K_sigma` of C0; on the
  outer vacuum it is `-E_ref • Omega_out`, so the subtraction is relative dynamics and
  does not remove inner constants.

The two positive identities:

* `finalHamiltonian_shift` — **`h_sigma + c • 1` lifts to `H_sigma + c • N_out`**; the
  scalar shift produces no other outer operator.  This is C0's
  "`h+cI` changes `H` by `c N_out`", and it is why a scalar inner shift is a change of
  model rather than a normalisation.
* `finalHamiltonian_eq_of_inner_eq` and `dGamma_injective` — the inner operator is
  recoverable from the outer one, so "the same `dGamma`" is a statement about the inner
  object and not a naming convention.

The negative controls C0/C10 require:

* `shift_changes_model` — a nonzero inner constant shift changes the model
  (`H' != H`), so an allegedly equivalent manifest with a shifted constant is rejected.
* `droppedInteraction_rejected` — replacing the specified inner column family by another
  one (in particular by its free part, i.e. discarding the interaction) changes the
  operator.
* `physicalCutoff_withSolver` / `krylov_not_continuum` — enlarging the Krylov rank, the
  rational order or the arithmetic precision changes no physical cutoff, so `m -> inf`
  at fixed `a, L, R` is **not** a spacetime continuum limit.
* `unrelatedAdapter_rejected` / `mismatchedBasis_rejected` — an archive adapter whose
  family is not the manifest's, or whose OPE and reconstruction bases differ, does not
  match.  This is the `M.basis = Q.port` clause of C0's acceptance.
* `HorizonSchedule` (§6, `cftproof.md` `U-C1`) — the coupled regulator schedule
  `(a_q, L, R_q, D_q, M_q, m_q)` with `a_q = a₀ 2^{-q}`, `M_q = 4^q` and
  `m_q = ⌊log₂ M_q⌋ + 3`.  `regimeA_coupling` records `a_q² M_q = a₀²`,
  `schedule_mehler_feasible` imports the tent theory's Mehler feasibility, and the two
  cutoff controls above are re-proved at schedule level.
* `CrtPrecisionBudget`, `crt_precision_not_continuum`, `HorizonSchedule.dyadicCrtScale`,
  `HorizonSchedule.dyadicCrt_round_eq_inv_horizon`,
  `HorizonSchedule.exists_crtSystem_for_envelope`,
  `HorizonSchedule.exists_crt_precision_refinement` (§6b, `cftproof.md` `U-C1` / `U-C4`) —
  arbitrarily large (non-ultrafinitist) CRT finite-precision schedules stay purely on the
  `SolverBudget` side without refining `(a_q, L, R_q)`, and support arbitrarily small CRT
  rounding error `m_q / S`.
* `tentNumMat_mulVec_tentEmbedHorizon`, `tentCommMat_mulVec_tentEmbedHorizon`,
  `tentShiftInvert_mulVec_tentEmbedHorizon`, `tentPoly_bridge`, `tentNormSq_bridge`,
  `schedule_tentPoly_bridge`, `spacing_antitone`, `horizon_mono`,
  `schedule_physical_commutator_near_one` (§7, `cftproof.md` `U-C2`) — the
  Gegenbauer-to-Hermite bridge along `M(a)` on top of `ChapterGegenbauerCCR` §7's
  `tentEmbedHorizon`: physical grades keep their grade and their `probHermiteQ` polynomial,
  and the grade Hamiltonian, the `±1` commutator and the resolvent commute with the
  embedding, so only the mirror sector refines.
* `AscentStage`, `strict_limit_order`, `exists_horizon_gt`, `exists_spacing_lt`,
  `exists_schedule_uv`, `phase_unique_not_forced`, `irMassGap_not_forced`,
  `existence_settles_neither` (§8, `cftproof.md` `U-C4`) — the strict order of the five
  nested limits (solver → UV/occupation → infinite volume → source removal → OS
  reconstruction), the unboundedness of the Stage-2 UV refinement, and the Kopperman / `C9`
  boundary that a completed, OS-reconstructed stage decides neither phase uniqueness nor an
  IR mass gap.
* `ResolventAt`, `zero_not_resolventAt`, `c8_diagram` (§9, `cftproof.md` `C7` / `C8`) — the
  C7 guard that the zero operator is not a resolvent (so `R_σ → 0` is not a generator), and the
  C8 acceptance diagram for a proved `OsFockBridge`: intertwining, unitarity, inner products,
  gap transport and generator transport in one theorem.  The analytic existence of the bridge
  is the input these items do not supply.


## Boundary, recorded rather than assumed away

`NestedSpec.inner` is a concrete column family of the corpus's finite-mode Fock algebra:
it binds the inner operator as data, **not** as a self-adjoint operator with an identified
domain, and it does not construct the growing spatial regulator family that C0 asks for.
The gauge group, representation, bare-coupling trajectory, boundary condition and prior
are not constructed here; the manifest records the colour rank and the scale that a full
manifest must also carry, and the fields are data for the specialist packets.

The schedule of §6 is data with proved consistency, not a constructed regulator family:
it does not build `h_σ` at each `q`, run an extraction along it, or assert a continuum
statement, and Regime B's extensive-volume floor is not imposed (`coordCapacity` is data).
The §7 bridge is finite algebra along the schedule: it does not prove the physical
approximants are Cauchy in `M` (the `U-C3` / `C6` obligation) and does not identify the
`2M` tent space with a continuum Hilbert space.

The archive adapter is an **inventory**, not an import: the October package
(`../OpenAI-YM-20261028`) is not present in this workspace, so no archive theorem is
assumed, ported or restated as an axiom.  `ArchiveAdapter` records the data a real adapter
must supply (the Wilson family as columns, the extraction order, and the basis/port
labels), and `AdapterMatches` is the compatibility predicate C0 requires.  Constructing
the adapter remains C0/C8 work.

Axiom footprint: no `sorry`, and every theorem rests on `propext`, `Classical.choice`,
`Quot.sound` only (`Work/ContinuumManifestAudit.lean`).
-/

noncomputable section

namespace BookProof.OSReconstruction.ContinuumManifest

open BookProof.FockSecondQuantization
open BookProof.FockOneParticleGap
open BookProof.FockNumberPreservingGap
open BookProof.BalabanRG
open BookProof.ReflectionPositivity
open RealInnerProductSpace

/-! ## 1. The one-particle vectors and injectivity of `dΓ` -/

/-- The one-particle state `|e_k>` in the corpus's Fock algebra. -/
def oneVec (k : ℕ) : FockAlg :=
  Finsupp.single (Finsupp.single k 1) (1 : ℂ)

theorem oneVec_ne_zero (k : ℕ) : oneVec k ≠ 0 := by
  simp [oneVec]

/-- The creation operator on the vacuum is the one-particle basis vector. -/
theorem creA_vac (k : ℕ) : creA k vac = oneVec k := by
  rw [oneVec, vac, creA_single]
  have hup : up k (0 : Conf) = Finsupp.single k 1 := rfl
  rw [hup]
  norm_num

/-- On a one-particle vector, `dΓ` is the one-particle vector of the column. -/
theorem dGamma_oneVec (col : ℕ → (ℕ →₀ ℂ)) (k : ℕ) :
    dGamma col (oneVec k) = ∑ j ∈ (col k).support, (col k) j • oneVec j := by
  rw [oneVec, dGamma_one_particle]
  exact Finset.sum_congr rfl fun j _ => by rw [oneVec]

/-- Evaluating the one-particle vector at `⟨e_j|` reads off the `j`-th component. -/
theorem onePartVec_apply (v : ℕ →₀ ℂ) (j : ℕ) :
    (∑ i ∈ v.support, v i • oneVec i) (Finsupp.single j 1) = v j := by
  classical
  rw [Finsupp.finset_sum_apply]
  rw [Finset.sum_eq_single j]
  · rw [Finsupp.smul_apply, oneVec, Finsupp.single_eq_same, smul_eq_mul, mul_one]
  · intro i _ hij
    have hne : (Finsupp.single i (1 : ℕ) : Conf) ≠ Finsupp.single j (1 : ℕ) := by
      intro h
      exact hij (Finsupp.single_left_inj one_ne_zero |>.mp h)
    simp only [Finsupp.smul_apply, oneVec]
    rw [Finsupp.single_eq_of_ne' hne, smul_zero]
  · intro hj
    rw [Finsupp.notMem_support_iff.mp hj, zero_smul, Finsupp.zero_apply]

/-- **`dΓ` determines its one-particle matrix**: the second quantization is injective. -/
theorem dGamma_injective : Function.Injective dGamma := by
  intro c d h
  funext k
  refine Finsupp.ext fun j => ?_
  have hk : dGamma c (oneVec k) = dGamma d (oneVec k) := by rw [h]
  rw [dGamma_oneVec, dGamma_oneVec] at hk
  have := congrArg (fun u : FockAlg => u (Finsupp.single j 1)) hk
  simpa [onePartVec_apply] using this

/-! ## 2. The manifest -/

/-- The **physical cutoff** of the regulator family: UV spacing, spatial volume and
Hermite/occupation cutoff.  These are the parameters a continuum limit must remove. -/
structure PhysicalCutoff where
  /-- physical UV spacing `a`. -/
  spacing : ℝ
  /-- spatial volume `L`. -/
  volume : ℝ
  /-- Hermite/occupation cutoff `R`. -/
  hermiteRank : ℕ

/-- The **solver budget**: Krylov rank `m`, rational order `q` and arithmetic precision.
These are approximation parameters, not spacetime cutoffs. -/
structure SolverBudget where
  /-- Krylov rank `m`. -/
  krylovRank : ℕ
  /-- rational approximation order `q`. -/
  ratOrder : ℕ
  /-- arithmetic precision (bits). -/
  precision : ℕ

/-- A **renormalized field label**: which local gauge-invariant monomial the observable
is (`label`), the smearing that localizes it, and the renormalization scale at which its
vacuum expectation is subtracted.  The scale is part of the label: an unsubtracted
smearing is not a renormalized one. -/
structure FieldLabel where
  /-- the label of the local monomial (`1`, `F_{μν}F^{μν}`, ...). -/
  label : ℕ
  /-- the smearing observable. -/
  smearing : Observable
  /-- the renormalization scale of the subtraction. -/
  scale : ℝ
  /-- the scale is positive. -/
  scale_pos : 0 < scale

namespace FieldLabel

/-- A renormalized label has a nonzero scale: `scale = 0` is the unsubtracted
smearing, which C0 does not accept as a renormalized observable. -/
theorem scale_ne_zero (L : FieldLabel) : L.scale ≠ 0 := ne_of_gt L.scale_pos

end FieldLabel

/-- **The positive-time half-space data**: the positive-time half of the lattice, the
algebra `𝔄₊` of observables depending only on it, and the smeared field labels at their
renormalization scales.  `labels_mem` is the physical constraint: only positive-time
smearings are admitted, which is the half-space OS form's hypothesis. -/
structure HalfSpaceData where
  /-- the chosen positive-time half. -/
  half : Set (Fin latticeDim)
  /-- it is the corpus's positive-time half. -/
  half_eq : half = posTimeCoords
  /-- the positive-time algebra `𝔄₊`. -/
  algebra : Subalgebra ℝ Observable
  /-- it is the corpus's `PositiveTimeAlgebra`. -/
  algebra_eq : algebra = PositiveTimeAlgebra
  /-- the smeared field labels, indexed by mode. -/
  labels : ℕ → FieldLabel
  /-- every label's smearing lies in the positive-time algebra. -/
  labels_mem : ∀ k, (labels k).smearing ∈ algebra

namespace HalfSpaceData

variable (H : HalfSpaceData)

/-- The algebra really is `𝔄₊`. -/
theorem algebra_eq_positiveTime : H.algebra = PositiveTimeAlgebra := H.algebra_eq

/-- Every label's smearing lies in `𝔄₊`, the hypothesis OS reconstruction needs. -/
theorem labels_mem_positiveTime (k : ℕ) : (H.labels k).smearing ∈ PositiveTimeAlgebra := by
  rw [← H.algebra_eq]
  exact H.labels_mem k

/-- The reflection `θ` maps each label's smearing into the past algebra: the positive
time direction is not symmetric. -/
theorem theta_labels_dependsOn_negTime (k : ℕ) :
    dependsOn (thetaObs (H.labels k).smearing) negTimeCoords :=
  thetaObs_dependsOn_negTime (H.labels_mem_positiveTime k)

/-- **A label outside `𝔄₊` is rejected**: no mode of the manifest carries it. -/
theorem label_outside_algebra_rejected (L : FieldLabel)
    (h : L.smearing ∉ H.algebra) (k : ℕ) : H.labels k ≠ L := by
  intro he
  exact h (he ▸ H.labels_mem k)

end HalfSpaceData

/-- **The manifest of the specified physical object.**  It binds the interacting inner
operator, the regulator parameters, the renormalized scale, the colour rank, the
reference energy and the positive-time observable data once; every other packet is read
against this record. -/
structure NestedSpec where
  /-- the specified inner one-particle operator `h_sigma`, as the corpus's column family
  (`inner k` is the `k`-th column of matrix elements). -/
  inner : ℕ → (ℕ →₀ ℂ)
  /-- the physical cutoff `(a, L, R)`. -/
  cutoff : PhysicalCutoff
  /-- the solver budget `(m, q, precision)`, kept separate from the cutoff. -/
  solver : SolverBudget
  /-- the renormalized observable scale. -/
  scale : ℝ
  /-- the scale is positive. -/
  scale_pos : 0 < scale
  /-- the colour rank `N_c` (e.g. `3` for the SU(3)-indexed model). -/
  colour : ℕ
  /-- the colour rank is positive. -/
  colour_pos : 0 < colour
  /-- the reference energy `E_ref` on the chosen sector. -/
  referenceEnergy : ℝ
  /-- the positive-time algebra and the smeared field labels. -/
  halfSpace : HalfSpaceData

/-- The outer number operator `N_out = dΓ(1)`. -/
def numberOperator : FockAlg →ₗ[ℂ] FockAlg := dGamma numberCol

namespace NestedSpec

variable (S : NestedSpec)

/-- The regulated Hamiltonian `H_sigma = dΓ(h_sigma)`. -/
def finalHamiltonian : FockAlg →ₗ[ℂ] FockAlg := dGamma S.inner

/-- The **relative** generator `K_sigma = H_sigma - E_ref • 1` on the chosen sector. -/
def relativeGenerator : FockAlg →ₗ[ℂ] FockAlg :=
  S.finalHamiltonian - (S.referenceEnergy : ℂ) • LinearMap.id

/-- Replacing the inner columns while keeping every other manifest datum fixed: this is
one regulator of the same family. -/
def withInner (h : ℕ → (ℕ →₀ ℂ)) : NestedSpec :=
  { S with inner := h }

/-- Replacing the solver budget while keeping the physical cutoff fixed. -/
def withSolver (b : SolverBudget) : NestedSpec :=
  { S with solver := b }

@[simp] theorem withInner_inner (h : ℕ → (ℕ →₀ ℂ)) : (S.withInner h).inner = h := rfl

@[simp] theorem withInner_cutoff (h : ℕ → (ℕ →₀ ℂ)) : (S.withInner h).cutoff = S.cutoff := rfl

@[simp] theorem withInner_referenceEnergy (h : ℕ → (ℕ →₀ ℂ)) :
    (S.withInner h).referenceEnergy = S.referenceEnergy := rfl

/-- The outer Hamiltonian of a manifest with prescribed inner columns. -/
theorem finalHamiltonian_withInner (h : ℕ → (ℕ →₀ ℂ)) :
    (S.withInner h).finalHamiltonian = dGamma h := rfl

/-- **C0: an inner scalar shift lifts to `c N_out` and to nothing else.** -/
theorem finalHamiltonian_shift (c : ℂ) :
    (S.withInner fun k => S.inner k + c • numberCol k).finalHamiltonian
      = S.finalHamiltonian + c • numberOperator := by
  rw [finalHamiltonian_withInner, finalHamiltonian, dGamma_shiftPlus, numberOperator]

/-- The relative generator of a manifest with prescribed inner columns. -/
theorem relativeGenerator_withInner (h : ℕ → (ℕ →₀ ℂ)) :
    (S.withInner h).relativeGenerator
      = dGamma h - (S.referenceEnergy : ℂ) • LinearMap.id := rfl

/-- The shift does not disappear under the reference-energy subtraction: `K` moves by the
same `c N_out`. -/
theorem relativeGenerator_shift (c : ℂ) :
    (S.withInner fun k => S.inner k + c • numberCol k).relativeGenerator
      = S.relativeGenerator + c • numberOperator := by
  rw [relativeGenerator_withInner, relativeGenerator, finalHamiltonian,
    dGamma_shiftPlus, numberOperator]
  abel

/-- The outer vacuum is killed by every second quantization, so `K_sigma` acts on it as
`-E_ref`; the reference subtraction is relative dynamics, not a change of the inner
operator. -/
theorem relativeGenerator_vac :
    S.relativeGenerator vac = -((S.referenceEnergy : ℝ) : ℂ) • vac := by
  rw [relativeGenerator, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
    finalHamiltonian, dGamma_vac, zero_sub, neg_smul]

/-- Two manifests with the same inner columns have the same outer Hamiltonian. -/
theorem finalHamiltonian_eq_of_inner_eq {S T : NestedSpec} (h : S.inner = T.inner) :
    S.finalHamiltonian = T.finalHamiltonian := by
  rw [finalHamiltonian, finalHamiltonian, h]

/-- Conversely `dΓ` determines the inner columns. -/
theorem inner_eq_of_finalHamiltonian_eq {S T : NestedSpec}
    (h : S.finalHamiltonian = T.finalHamiltonian) : S.inner = T.inner :=
  dGamma_injective h

end NestedSpec

/-! ## 3. The observable dictionary: the prior and the positive-time algebra -/

/-- **The observable/prior dictionary** at a finite regulator (`cftproof.md` B0): the
joint spatial information prior together with the positive-time algebra and the
renormalized field labels.  The prior is an arbitrary joint law, so sharing information
between distinct supports is part of the dictionary rather than an assumption against it. -/
structure ObservableDictionary (n : ℕ) (Ω : Type*) [Fintype Ω] where
  /-- the spatial information prior and its joint law. -/
  prior : SpatialPrior n Ω
  /-- the positive-time algebra and the smeared labels. -/
  halfSpace : HalfSpaceData

namespace ObservableDictionary

variable {n : ℕ} {Ω : Type*} [Fintype Ω] (D : ObservableDictionary n Ω)

/-- Every smeared label of the dictionary lies in `𝔄₊`. -/
theorem labels_mem_positiveTime (k : ℕ) :
    (D.halfSpace.labels k).smearing ∈ PositiveTimeAlgebra :=
  D.halfSpace.labels_mem_positiveTime k

/-- The dictionary's one-point proposition is normalized: `ω(prop i) = 1` at every
site of positive prior mass (B0's normalization clause). -/
theorem prior_prop_normalized (i : Fin n) (h : 0 < D.prior.mass i) :
    D.prior.expect (D.prior.prop i) = 1 :=
  D.prior.expect_prop i h

/-- The two-point function is the joint information over the product of the
marginals, so the dictionary retains the joint law rather than reducing to a product
prior. -/
theorem prior_corr_eq (i j : Fin n) (hi : 0 < D.prior.mass i) (hj : 0 < D.prior.mass j) :
    D.prior.corr i j = D.prior.joint i j / (D.prior.mass i * D.prior.mass j) :=
  D.prior.corr_eq i j hi hj

/-- A label outside `𝔄₊` is not part of the dictionary. -/
theorem label_outside_rejected (L : FieldLabel) (h : L.smearing ∉ D.halfSpace.algebra)
    (k : ℕ) : D.halfSpace.labels k ≠ L :=
  D.halfSpace.label_outside_algebra_rejected L h k

end ObservableDictionary

/-! ## 4. Negative controls -/

/-- **A nonzero inner constant shifts the model.**  `h + c • 1` is a different physical
object from `h` (C0's "`h+cI` changes `H` by `c N_out`", read as a rejection test). -/
theorem shift_changes_model (S : NestedSpec) {c : ℂ} (hc : c ≠ 0) :
    (S.withInner fun k => S.inner k + c • numberCol k).finalHamiltonian
      ≠ S.finalHamiltonian := by
  intro h
  rw [NestedSpec.finalHamiltonian_withInner, NestedSpec.finalHamiltonian,
    dGamma_shiftPlus] at h
  have hk := congrArg (fun T : FockAlg →ₗ[ℂ] FockAlg => T (oneVec 0)) h
  simp only [LinearMap.add_apply, LinearMap.smul_apply] at hk
  have hN : dGamma numberCol (oneVec 0) = oneVec 0 := by
    rw [numberCol, oneVec, dGamma_diagCol_one_particle]
    norm_num
  rw [hN] at hk
  have hzero : c • oneVec 0 = 0 := by
    have h2 : (dGamma S.inner) (oneVec 0) + c • oneVec 0
        = (dGamma S.inner) (oneVec 0) + 0 := by simpa using hk
    exact add_left_cancel h2
  rcases smul_eq_zero.mp hzero with hc' | hv
  · exact hc hc'
  · exact oneVec_ne_zero 0 hv

/-- **Discarding the interaction changes the operator**: replacing the specified inner
column family by any other one — in particular by its free part — is rejected. -/
theorem droppedInteraction_rejected (S : NestedSpec) {h : ℕ → (ℕ →₀ ℂ)} (hh : h ≠ S.inner) :
    (S.withInner h).finalHamiltonian ≠ S.finalHamiltonian := by
  intro heq
  exact hh (NestedSpec.inner_eq_of_finalHamiltonian_eq heq)

/-- Enlarging the solver budget changes no physical cutoff. -/
theorem physicalCutoff_withSolver (S : NestedSpec) (b : SolverBudget) :
    (S.withSolver b).cutoff = S.cutoff := rfl

/-- **`m -> inf` at fixed `a, L, R` is not a continuum limit**: the physical cutoff of the
enlarged-Krylov manifest is unchanged. -/
theorem krylov_not_continuum (S : NestedSpec) :
    (S.withSolver { S.solver with krylovRank := S.solver.krylovRank + 1 }).cutoff
      = S.cutoff := rfl

/-! ## 5. The archive adapter inventory -/

/-- The data an archive adapter must supply: the Wilson family as a column family, the
volume extraction order, and the reconstruction/OPE basis labels.  This is an inventory
of the October package's interface (`WilsonBridge.fromWilson`, `Order.upon`,
`Order.determined`, `Continuum.continuum`), not an import of it. -/
structure ArchiveAdapter where
  /-- the archive's Wilson family, as the same column representation. -/
  family : ℕ → (ℕ →₀ ℂ)
  /-- the extraction order on volumes. -/
  order : ℕ → ℕ
  /-- the label of the reconstruction basis `M.basis`. -/
  basisLabel : ℕ
  /-- the label of the OPE port `Q.port`. -/
  portLabel : ℕ

/-- **Compatibility of an adapter with the manifest**: the adapter's family is the
manifest's inner family (the same witness, not an unrelated existential one) and the
reconstruction and OPE bases agree (`M.basis = Q.port`). -/
def AdapterMatches (S : NestedSpec) (A : ArchiveAdapter) : Prop :=
  A.family = S.inner ∧ A.basisLabel = A.portLabel

theorem adapterMatches_iff (S : NestedSpec) (A : ArchiveAdapter) :
    AdapterMatches S A ↔ A.family = S.inner ∧ A.basisLabel = A.portLabel := Iff.rfl

/-- An archive adapter built on an unrelated family does not match. -/
theorem unrelatedAdapter_rejected (S : NestedSpec) (A : ArchiveAdapter)
    (h : A.family ≠ S.inner) : ¬ AdapterMatches S A :=
  fun hm => h hm.1

/-- An adapter whose reconstruction and OPE bases differ does not match. -/
theorem mismatchedBasis_rejected (S : NestedSpec) (A : ArchiveAdapter)
    (h : A.basisLabel ≠ A.portLabel) : ¬ AdapterMatches S A :=
  fun hm => h hm.2

/-- **C0's acceptance object**: one witness binds the specified manifest, the archive
adapter, and the observable/prior dictionary, with both compatibility proofs carried as
data.  No independently chosen family, basis, algebra or prior can be substituted
afterwards. -/
structure ContinuumWitness (n : ℕ) (Ω : Type*) [Fintype Ω] where
  /-- the specified physical object. -/
  spec : NestedSpec
  /-- the archive adapter. -/
  adapter : ArchiveAdapter
  /-- the adapter is the specified object's adapter. -/
  compatible : AdapterMatches spec adapter
  /-- the observable/prior dictionary at the same regulator. -/
  dictionary : ObservableDictionary n Ω
  /-- the dictionary's half-space data is the manifest's, not a second choice. -/
  halfSpace_eq : dictionary.halfSpace = spec.halfSpace

namespace ContinuumWitness

variable {n : ℕ} {Ω : Type*} [Fintype Ω] (W : ContinuumWitness n Ω)

/-- The bound adapter family is the manifest's inner family. -/
theorem family_eq : W.adapter.family = W.spec.inner := W.compatible.1

/-- The bound reconstruction and OPE bases agree. -/
theorem basis_eq : W.adapter.basisLabel = W.adapter.portLabel := W.compatible.2

/-- The bound dictionary carries the manifest's positive-time algebra, not a copy. -/
theorem labels_mem_positiveTime (k : ℕ) :
    (W.spec.halfSpace.labels k).smearing ∈ PositiveTimeAlgebra :=
  W.spec.halfSpace.labels_mem_positiveTime k

/-- The witness's prior normalizes its one-point proposition. -/
theorem prior_prop_normalized (i : Fin n) (h : 0 < W.dictionary.prior.mass i) :
    W.dictionary.prior.expect (W.dictionary.prior.prop i) = 1 :=
  W.dictionary.prior_prop_normalized i h

/-- **A smearing outside the positive-time algebra cannot be relabelled into the
witness**: the dictionary's labels are the manifest's. -/
theorem label_outside_rejected (L : FieldLabel) (h : L.smearing ∉ W.spec.halfSpace.algebra)
    (k : ℕ) : W.spec.halfSpace.labels k ≠ L :=
  W.spec.halfSpace.label_outside_algebra_rejected L h k

/-- Two witnesses over the same manifest and the same basis labels carry the same family:
the witness, not a fresh existential, determines the archive side. -/
theorem family_unique {W W' : ContinuumWitness n Ω} (h : W.spec.inner = W'.spec.inner) :
    W.adapter.family = W'.adapter.family := by
  rw [family_eq W, family_eq W', h]

end ContinuumWitness

/-! ## 6. `U-C1` — the coupled horizon schedule `(a_q, L, R_q, D_q, M_q, m_q)`

Work order: `cftproof.md`, **`U-C1`** ("coupled regulator schedule in `ContinuumManifest`").
The packet asks for one schedule tying the dyadic RG index `q` to the physical cutoff, the
`2M`-tent horizon and the rational `U-SIRK` order, on the `±1`-commutator tent space of
`ChapterUltrafinitistSirk` §8, while keeping the C0 negative controls intact.

What is written down here, in the plan's own notation:

* `spacing` is `a_q = a₀ / 2^q`, `volume` is `L`, `hermiteRank` is `R_q`;
* `horizon` is `M_q = 4^q`, the half-dimension of the `2M_q`-dimensional `±1`-commutator
  tent space, with `tentDim = 2 * M_q`;
* `krylovOrder` is `m_q = ⌊log₂ M_q⌋ + 3`, so that `m_q = 2q + 3` and `m_q < 2 M_q`.

The two C0 controls are preserved.  `withSolver` leaves the cutoff alone at the schedule
level (`solver_never_refines_cutoff`), and the horizon is not an independent knob: two
schedules agreeing on `(q, a₀, L, R_q)` agree on `(a_q, M_q)` and hence on the regulated
Gaussian slice (`horizon_unique_of_cutoff_fixed`).  `regimeA_coupling` records the Regime A
relation `a_q² · M_q = a₀²`, i.e. `M(a) = (a₀/a)²`, and `schedule_mehler_feasible`
imports the arithmetic feasibility of the logarithmic Krylov order from the tent theory.

## Boundary

The schedule is **data with proved consistency**, not a constructed regulator family: it
does not build the nested-Fock inner operator `h_σ` at each `q`, does not prove that the
Bałaban/archive extraction runs along it, and asserts no continuum statement.  Regime B's
extensive-volume floor `D(a,L) R²/M ≲ (a/a₀)²` is not imposed here; `coordCapacity` is
carried as data only.  The Mehler-feasibility import is the existing tent theorem, not a
new estimate about the physical theory.
-/

open BookProof.Ultrafinitism.ChapterUltrafinitistSirk
open BookProof.Ultrafinitism.ChapterMehlerFeasibility

/-- **The `U-C1` coupled regulator schedule.**  The free data are the dyadic scale index
`q ≥ 2` (so that `M_q = 4^q ≥ 16` meets the tent theory's `8 ≤ M`), the reference spacing
`a₀ > 0`, the volume `L > 0`, the occupation cutoff `R_q`, the coordinate capacity `D_q`
and the arithmetic precision.  `a_q`, `M_q`, `m_q` are *derived*, so they cannot be varied
independently of `q`. -/
structure HorizonSchedule where
  /-- the dyadic RG scale index `q` (with `M_q = 4^q`). -/
  q : ℕ
  /-- `q ≥ 2`, so `M_q ≥ 16` lies in the tent theory's range. -/
  q_ge_two : 2 ≤ q
  /-- the reference lattice spacing `a₀ > 0`. -/
  reference : ℝ
  /-- `a₀` is positive. -/
  reference_pos : 0 < reference
  /-- the spatial volume `L > 0`. -/
  volume : ℝ
  /-- `L` is positive. -/
  volume_pos : 0 < volume
  /-- the per-coordinate occupation cutoff `R_q`. -/
  hermiteRank : ℕ
  /-- the coordinate capacity `D_q = D(a_q, L)`, carried as data. -/
  coordCapacity : ℕ
  /-- the arithmetic precision (bits). -/
  precision : ℕ

namespace HorizonSchedule

variable (H : HorizonSchedule)

/-- The physical UV spacing `a_q = a₀ 2^{-q}`. -/
def spacing : ℝ := H.reference / (2 : ℝ) ^ H.q

/-- The `2M`-tent horizon `M_q = 4^q`. -/
def horizon : ℕ := 4 ^ H.q

/-- The `±1`-commutator tent dimension `2 M_q`. -/
def tentDim : ℕ := 2 * H.horizon

/-- The rational `U-SIRK` order `m_q = ⌊log₂ M_q⌋ + 3`. -/
def krylovOrder : ℕ := Nat.log 2 H.horizon + 3

/-- The physical cutoff `(a_q, L, R_q)` of the schedule. -/
def toCutoff : PhysicalCutoff := ⟨H.spacing, H.volume, H.hermiteRank⟩

/-- The solver budget `(m_q, q, precision)` of the schedule. -/
def toSolver : SolverBudget := ⟨H.krylovOrder, H.q, H.precision⟩

@[simp] theorem spacing_pos : 0 < H.spacing := by
  have hpos : (0 : ℝ) < (2 : ℝ) ^ H.q := pow_pos (by norm_num) _
  exact div_pos H.reference_pos hpos

@[simp] theorem horizon_eq_pow_sq : H.horizon = (2 ^ H.q) ^ 2 := by
  rw [horizon, show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_mul, Nat.mul_comm]

@[simp] theorem horizon_pos : 0 < H.horizon := by
  rw [horizon]
  positivity

/-- `M_q ≥ 16` for every admitted schedule, so the tent theory's `8 ≤ M` holds. -/
theorem horizon_ge_sixteen : 16 ≤ H.horizon := by
  calc (16 : ℕ) = 4 ^ 2 := by norm_num
    _ ≤ 4 ^ H.q := Nat.pow_le_pow_right (by norm_num) H.q_ge_two
    _ = H.horizon := rfl

/-- `M_q ≥ 8`, the form the `2M`-tent theorems consume. -/
theorem horizon_ge_eight : 8 ≤ H.horizon := le_trans (by norm_num) H.horizon_ge_sixteen

/-- **Regime A coupling**: `a_q² · M_q = a₀²`, i.e. `M(a) = (a₀/a)²`. -/
theorem regimeA_coupling : H.spacing ^ 2 * (H.horizon : ℝ) = H.reference ^ 2 := by
  have hpos : (0 : ℝ) < (2 : ℝ) ^ H.q := pow_pos (by norm_num) _
  rw [spacing, horizon_eq_pow_sq]
  push_cast
  rw [div_pow]
  field_simp

/-- The logarithmic Krylov order in closed form: `m_q = 2q + 3`. -/
theorem krylovOrder_eq_two_q_add_three : H.krylovOrder = 2 * H.q + 3 := by
  have h4 : H.horizon = 2 ^ (2 * H.q) := by
    rw [horizon_eq_pow_sq, ← pow_mul, Nat.mul_comm]
  rw [krylovOrder, h4, Nat.log_pow (by norm_num)]

/-- **`m_q ≪ 2 M_q`**: the solver order stays far below the tent horizon. -/
theorem krylovOrder_lt_two_horizon : H.krylovOrder < 2 * H.horizon := by
  have hlog : Nat.log 2 H.horizon ≤ H.horizon := Nat.log_le_self 2 H.horizon
  have hM : 16 ≤ H.horizon := H.horizon_ge_sixteen
  rw [krylovOrder]
  omega

/-- The tent number-Hamiltonian's commutator has unit operator norm at the schedule's
horizon: `‖[a_M, a_M†]‖_op = 1`. -/
theorem horizon_commutator_unitNorm : OpBound (tentCommMat H.horizon) 1 :=
  tentCommMat_opBound_one H.horizon

/-- **Mehler feasibility of the schedule's Krylov order.**  At `M_q = 4^q ≥ 16`, the order
`m_q = ⌊log₂ M_q⌋ + 3` lies in the physical `+1`-commutator sector (`m_q ≤ M_q`) and keeps
Mehler feasibility truth value `≥ 1 - m_q/M_q > 0`. -/
theorem schedule_mehler_feasible :
    let m : ℕ := H.krylovOrder
    let ρ : ℝ := 1 - 1 / (H.horizon : ℝ)
    ∃ (hm : m < (2 * H.horizon - 1) + 1) (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1),
      m ≤ H.horizon ∧
        1 - (m : ℝ) / (H.horizon : ℝ) ≤
          (mehlerFeasEffect (2 * H.horizon - 1) ρ h0 h1).truthVal (Pi.single ⟨m, hm⟩ 1) := by
  simpa [krylovOrder] using tent_uSirk_order_mehler_feasible H.horizon H.horizon_ge_eight

/-! ### The two C0 negative controls, at schedule level -/

/-- **A solver change never refines the cutoff.**  At any manifest whose cutoff is the
schedule's, replacing the solver budget leaves `(a_q, L, R_q)` fixed: `m_q → ∞` is not a
continuum limit. -/
theorem solver_never_refines_cutoff (S : NestedSpec) (hS : S.cutoff = H.toCutoff)
    (b : SolverBudget) : (S.withSolver b).cutoff = H.toCutoff := by
  rw [physicalCutoff_withSolver, hS]

/-- **The horizon is not an independent knob.**  Two schedules agreeing on the dyadic index,
the reference spacing, the volume and the occupation cutoff have the same `M_q` and the same
physical cutoff: at fixed `(a_q, L, R_q)`, changing `M_q` alone is not a second schedule, it
is the same regulated Gaussian slice.  Only the solver side (`m_q`, precision) can move. -/
theorem horizon_unique_of_cutoff_fixed {H H' : HorizonSchedule}
    (hq : H.q = H'.q) (hr : H.reference = H'.reference)
    (hv : H.volume = H'.volume) (hR : H.hermiteRank = H'.hermiteRank) :
    H.horizon = H'.horizon ∧ H.toCutoff = H'.toCutoff := by
  have hM : H.horizon = H'.horizon := by
    rw [horizon, horizon, hq]
  refine ⟨hM, ?_⟩
  simp only [toCutoff, spacing, hq, hr, hv, hR]

end HorizonSchedule

/-! ## 6b. Arbitrarily large CRT finite-precision schedules (`U-C1` / `U-C4`)

Work order: `cftproof.md`, **`U-C1`** / **`U-C4`**.  The real/complex SIRK bounds depend
explicitly on the finite precision `(P, S)` of the arbitrarily large (non-ultrafinitist)
Chinese Remainder Theorem system `CrtSystem k` (`BookProof/Sirk/ChapterSirkCrtPrecision.lean`).
Attaching a `CrtPrecisionBudget` keeps CRT refinement strictly inside `SolverBudget`: it never
alters the physical cutoff `(a_q, L, R_q)`, while matching `S_q = m_q · M_q` aligns the matrix
quantization overhead `m_q / S_q` with the `1 / M_q` horizon tolerance. -/

section CrtSchedule

open BookProof.SirkCrtPrecision

/-- Arbitrarily large (non-ultrafinitist) CRT finite-precision budget: a residue system `sys`
of dynamic range `P = sys.modulus` and a positive fixed-point scale `S`. -/
structure CrtPrecisionBudget where
  /-- number of coprime moduli in the CRT system. -/
  k : ℕ
  /-- pairwise coprime moduli with product `P`. -/
  sys : CrtSystem k
  /-- fixed-point rounding scale `S > 0`. -/
  scale : ℕ
  /-- `scale` is positive. -/
  scale_pos : 0 < scale

/-- **Enlarging CRT finite precision is not a continuum limit**: changing `precision` to
`C.scale` leaves `S.cutoff` untouched. -/
theorem crt_precision_not_continuum (S : NestedSpec) (C : CrtPrecisionBudget) :
    (S.withSolver { S.solver with precision := C.scale }).cutoff = S.cutoff := rfl

namespace HorizonSchedule

/-- The matched dyadic CRT scale `S_q = m_q · M_q`, chosen so that the CRT matrix rounding term
`m_q / S_q` matches the `2M` tent tolerance `1 / M_q`. -/
def dyadicCrtScale (H : HorizonSchedule) : ℕ := H.krylovOrder * H.horizon

theorem dyadicCrtScale_pos (H : HorizonSchedule) : 0 < H.dyadicCrtScale := by
  have hm : 0 < H.krylovOrder := by
    rw [krylovOrder]
    omega
  exact Nat.mul_pos hm H.horizon_pos

/-- At `S_q = m_q · M_q`, the CRT matrix quantization error `m_q / S_q` equals `1 / M_q`. -/
theorem dyadicCrt_round_eq_inv_horizon (H : HorizonSchedule) :
    (H.krylovOrder : ℝ) / (H.dyadicCrtScale : ℝ) = 1 / (H.horizon : ℝ) := by
  have hm0 : (H.krylovOrder : ℝ) ≠ 0 := by
    rw [krylovOrder]
    positivity
  have hM0 : (H.horizon : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr H.horizon_pos.ne'
  rw [dyadicCrtScale, Nat.cast_mul]
  field_simp [hm0, hM0]

/-- Because `CrtSystem` moduli are unbounded, every entry envelope `B` and schedule `H` admit
a CRT system exceeding the modular wraparound threshold `2 * S_q * B + 1 < P`. -/
theorem exists_crtSystem_for_envelope (H : HorizonSchedule) (B : ℝ) :
    ∃ (k : ℕ) (sys : CrtSystem k),
      2 * (H.dyadicCrtScale : ℝ) * B + 1 < (sys.modulus : ℝ) := by
  obtain ⟨natB, hnatB⟩ := exists_nat_gt (2 * (H.dyadicCrtScale : ℝ) * B + 1)
  obtain ⟨k, sys, hmod⟩ := exists_crtSystem_gt natB
  refine ⟨k, sys, ?_⟩
  have hcast : (natB : ℝ) < (sys.modulus : ℝ) := Nat.cast_lt.mpr hmod
  linarith

/-- For any schedule `H`, entry envelope `B`, and target CRT precision tolerance `ε > 0`, there
exist a CRT system `sys` and scale `S > 0` avoiding wraparound and giving `m_q / S < ε`. -/
theorem exists_crt_precision_refinement (H : HorizonSchedule) (B ε : ℝ) (hε : 0 < ε) :
    ∃ (k : ℕ) (sys : CrtSystem k) (S : ℕ),
      0 < S ∧ 2 * (S : ℝ) * B + 1 < (sys.modulus : ℝ) ∧
        (H.krylovOrder : ℝ) / (S : ℝ) < ε := by
  obtain ⟨S, hS_gt⟩ := exists_nat_gt ((H.krylovOrder : ℝ) / ε)
  have hS_pos : 0 < S := by
    by_contra h0
    have hSz : S = 0 := by omega
    rw [hSz, Nat.cast_zero] at hS_gt
    have hnn : 0 ≤ (H.krylovOrder : ℝ) / ε := by positivity
    linarith
  have hdiv : (H.krylovOrder : ℝ) / (S : ℝ) < ε := by
    have hSr : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr hS_pos
    rw [div_lt_iff₀ hSr]
    have hmul := mul_lt_mul_of_pos_right hS_gt hε
    have heq : (H.krylovOrder : ℝ) / ε * ε = (H.krylovOrder : ℝ) := by
      field_simp [hε.ne']
    linarith
  obtain ⟨natB, hnatB⟩ := exists_nat_gt (2 * (S : ℝ) * B + 1)
  obtain ⟨k, sys, hmod⟩ := exists_crtSystem_gt natB
  refine ⟨k, sys, S, hS_pos, ?_, hdiv⟩
  have hcast : (natB : ℝ) < (sys.modulus : ℝ) := Nat.cast_lt.mpr hmod
  linarith

end HorizonSchedule

end CrtSchedule

/-! ## 7. `U-C2` — the `2M`-tent Gegenbauer-to-Hermite bridge along `M(a)`

Work order: `cftproof.md`, **`U-C2`** ("Stage 0 → Stage 1 `2M`-tent Gegenbauer-to-Hermite
bridge along `M(a)`").  Along the schedule `M_q = 4^q` grows with `q` while `a_q = a₀ 2^{-q}`
shrinks (`regimeA_coupling`), so a Stage-0 horizon `M_q` must be embedded into every later
horizon `M_{q'}`.  This section writes that embedding down and proves that on the *physical*
sector `0 ≤ k < M_q` it is grade-preserving and structure-preserving:

* the embedding is `ChapterGegenbauerCCR` §7's `tentEmbedHorizon` (zero padding of the
  physical sector `k < M₁`), already an exact `tentDot` isometry on physical support
  (`tentDot_tentEmbedHorizon`) and an operator intertwiner there
  (`tentWordApply_tentEmbedHorizon`);
* the monotone grade Hamiltonian, the `±1` commutator and the shift-invert resolvent
  commute with that embedding (`tentNumMat_mulVec_tentEmbedHorizon`,
  `tentCommMat_mulVec_tentEmbedHorizon`, `tentShiftInvert_mulVec_tentEmbedHorizon`), so the
  physical `+I` sector of `tent_ccr_full` is horizon-independent;
* the tent polynomials and their squared norms are literally the same on physical grades
  (`tentPoly_bridge`, `tentNormSq_bridge`), because both horizons equal the `M`-independent
  `probHermiteQ` there (`tentPoly_eq_probHermiteQ`);
* the Gegenbauer diagonal is `O(1/λ)`-close to `+1` at every schedule scale
  (`schedule_physical_commutator_near_one`), and mirror modes contract at least as strongly
  as the smaller horizon's `1/(M_q + γ)` (`tentShiftInvert_support_bound`).

The bridge is a finite algebraic statement along the schedule.  It does not prove that the
physical theory's Stage-0 approximants are Cauchy in `M` (that is the `U-C3` / `C6`
obligation), and it does not identify the tent space with any continuum Hilbert space.
-/

open BookProof.Ultrafinitism.ChapterGegenbauerCCR

/-- **Grade-operator bridge:** the monotone grade Hamiltonian commutes with the
`tentEmbedHorizon` embedding. -/
theorem tentNumMat_mulVec_tentEmbedHorizon {M₁ M₂ : ℕ} (hM : M₁ ≤ M₂)
    (v : Fin (2 * M₁) → ℚ) :
    (tentNumMat M₂).mulVec (tentEmbedHorizon hM v) =
      tentEmbedHorizon hM ((tentNumMat M₁).mulVec v) := by
  rw [tentNumMat_mulVec_eq_tentNumOp, tentNumMat_mulVec_eq_tentNumOp,
    tentNumOp_tentEmbedHorizon]

/-- **`±1` commutator bridge:** the commutator matrix commutes with the embedding, so the
interior `+I` sector of `tent_ccr_full` is horizon-independent. -/
theorem tentCommMat_mulVec_tentEmbedHorizon {M₁ M₂ : ℕ} (hM : M₁ ≤ M₂)
    (v : Fin (2 * M₁) → ℚ) :
    (tentCommMat M₂).mulVec (tentEmbedHorizon hM v) =
      tentEmbedHorizon hM ((tentCommMat M₁).mulVec v) := by
  ext k
  by_cases hk : (k : ℕ) < M₁
  · have hk2 : (k : ℕ) < M₂ := by omega
    simp [tentEmbedHorizon, tentCommMat, Matrix.mulVec_diagonal, hk, hk2]
  · have hge : M₁ ≤ (k : ℕ) := Nat.le_of_not_lt hk
    simp [tentEmbedHorizon, tentCommMat, Matrix.mulVec_diagonal, hk]

/-- **Shift-invert bridge:** the resolvent matrix commutes with the embedding (diagonal
resolvent entries agree on physical grades). -/
theorem tentShiftInvert_mulVec_tentEmbedHorizon {M₁ M₂ : ℕ} (hM : M₁ ≤ M₂) (γ : ℚ)
    (v : Fin (2 * M₁) → ℚ) :
    (tentShiftInvert M₂ γ).mulVec (tentEmbedHorizon hM v) =
      tentEmbedHorizon hM ((tentShiftInvert M₁ γ).mulVec v) := by
  ext k
  by_cases hk : (k : ℕ) < M₁
  · simp [tentEmbedHorizon, tentShiftInvert, Matrix.mulVec_diagonal, hk]
  · have hge : M₁ ≤ (k : ℕ) := Nat.le_of_not_lt hk
    simp [tentEmbedHorizon, tentShiftInvert, Matrix.mulVec_diagonal, hk]

/-- **The Hermite bridge on physical grades**: for `k ≤ M₁ ≤ M₂` the tent polynomial is the
same at both horizons, and both equal the `M`-independent `probHermiteQ`. -/
theorem tentPoly_bridge {M₁ M₂ : ℕ} (h : M₁ ≤ M₂) {k : ℕ} (hk : k ≤ M₁) (x : ℚ) :
    tentPoly M₂ k x = tentPoly M₁ k x := by
  rw [tentPoly_eq_probHermiteQ k M₂ (le_trans hk h), tentPoly_eq_probHermiteQ k M₁ hk]

/-- The physical-grade squared norms are horizon-independent: both equal `k!`. -/
theorem tentNormSq_bridge {M₁ M₂ : ℕ} (h : M₁ ≤ M₂) {k : ℕ} (hk : k ≤ M₁) :
    tentNormSq M₂ k = tentNormSq M₁ k := by
  rw [tentNormSq_eq_factorial k M₂ (le_trans hk h), tentNormSq_eq_factorial k M₁ hk]

/-- **Mirror contraction across the bridge**: a vector supported above grade `m` contracts at
least as strongly as the `1/(m + γ)` resolvent bound, so the Stage-0 mirror estimate
`tentShiftInvert_mirror_bound` (`m = M`) transfers to any larger horizon with the same
threshold. -/
theorem tentShiftInvert_support_bound {M m : ℕ} {γ : ℚ} (hγ : 0 < γ)
    (v : Fin (2 * M) → ℚ) (hphys : ∀ k : Fin (2 * M), (k : ℕ) < m → v k = 0) :
    vecSqNorm ((tentShiftInvert M γ).mulVec v) ≤
      (1 / ((m : ℚ) + γ)) ^ 2 * vecSqNorm v := by
  have hMpos : 0 < (m : ℚ) + γ := by positivity
  unfold vecSqNorm
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [tentShiftInvert, Matrix.mulVec_diagonal]
  by_cases hk : (k : ℕ) < m
  · simp [hphys k hk]
  · have hge : (m : ℚ) ≤ (k : ℚ) := by exact_mod_cast Nat.le_of_not_lt hk
    have hk1 : 0 < (k : ℚ) + γ := by positivity
    have hdiv : 1 / ((k : ℚ) + γ) ≤ 1 / ((m : ℚ) + γ) :=
      div_le_div_of_nonneg_left zero_le_one hMpos (by linarith)
    have hkpos : 0 ≤ 1 / ((k : ℚ) + γ) := by positivity
    have hsq : (1 / ((k : ℚ) + γ)) ^ 2 ≤ (1 / ((m : ℚ) + γ)) ^ 2 := by nlinarith
    have hv : 0 ≤ v k ^ 2 := sq_nonneg _
    have hmul : (1 / ((k : ℚ) + γ) * v k) ^ 2 = (1 / ((k : ℚ) + γ)) ^ 2 * v k ^ 2 := by ring
    rw [hmul]
    exact mul_le_mul_of_nonneg_right hsq hv

/-- **The horizon is monotone along the schedule**: `q ≤ q' ⇒ M_q ≤ M_{q'}`. -/
theorem horizon_mono {H H' : HorizonSchedule} (hq : H.q ≤ H'.q) : H.horizon ≤ H'.horizon := by
  change (4 : ℕ) ^ H.q ≤ (4 : ℕ) ^ H'.q
  exact Nat.pow_le_pow_right (by norm_num) hq

/-- **The UV spacing is antitone along the schedule**: along one reference family,
`q ≤ q' ⇒ a_{q'} ≤ a_q`. -/
theorem spacing_antitone {H H' : HorizonSchedule} (hr : H.reference = H'.reference)
    (hq : H.q ≤ H'.q) : H'.spacing ≤ H.spacing := by
  rw [HorizonSchedule.spacing, HorizonSchedule.spacing, ← hr, div_eq_mul_inv, div_eq_mul_inv,
    ← inv_pow, ← inv_pow]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one (a := (2 : ℝ)⁻¹) (by norm_num) (by norm_num) hq)
    H.reference_pos.le

/-- **The `M(a)` bridge along the schedule**: the physical-grade tent polynomial is the same
at scales `q` and `q' ≥ q`, since `M(a)` only refines the mirror sector there. -/
theorem schedule_tentPoly_bridge {H H' : HorizonSchedule} (hq : H.q ≤ H'.q) {k : ℕ}
    (hk : k ≤ H.horizon) (x : ℚ) : tentPoly H'.horizon k x = tentPoly H.horizon k x :=
  tentPoly_bridge (horizon_mono hq) hk x

/-- **Gegenbauer convergence at every schedule scale**: on physical modes the commutator
diagonal is `O(1/λ)`-close to `+1`. -/
theorem schedule_physical_commutator_near_one {H : HorizonSchedule} {lam : ℚ} (hlam : 0 < lam)
    (k : Fin (2 * H.horizon)) (hk : (k : ℕ) < H.horizon) :
    |tentGegenbauerCommDiag lam H.horizon k - 1| ≤
      4 * ((((k : ℕ) + 2 : ℕ)) : ℚ) ^ 2 / lam :=
  (tentGegenbauerCommDiag_tendsto_pm_one hlam k).1 hk

/-- **The schedule's `+I` commutator on the physical sector**, stated at the schedule's own
horizon. -/
theorem schedule_physical_commutator_plus_one (H : HorizonSchedule) (v : Fin (2 * H.horizon) → ℚ)
    (k : Fin (2 * H.horizon)) (hk : (k : ℕ) < H.horizon) :
    tentCommOp H.horizon v k = v k := by
  rw [tent_ccr_full, if_pos hk, one_mul]

/-! ## 8. `U-C4` — the strict limit order and the Kopperman boundary

Work order: `cftproof.md`, **`U-C4`** ("Stage 2 → Stage 3 strict limit order and Kopperman
boundary").  The ascent is a nested list of limits, and their **order** is part of the
content: taking them in a different order changes the answer.  This section fixes that
order once, as an ordered enumeration, and states the structural boundary of the last
stage.

* `AscentStage` enumerates the five limits: the rational solver order, the UV/occupation
  refinement, the infinite-volume limit, external-source removal and OS reconstruction.
  `rank` is injective (`rank_injective`) and the four consecutive inequalities are
  `solver_lt_uv`, `uv_lt_volume`, `volume_lt_source`, `source_lt_os`.
* `strict_limit_order` combines them with the schedule's `krylovOrder_lt_two_horizon`, so at
  every scale the solver stays sub-horizon, the UV stage moves the physical cutoff, and OS
  reconstruction is last.  The quantitative non-commutation behind `volume_lt_source`
  (`lim_{V→∞} lim_{J→0⁺} ≠ lim_{J→0⁺} lim_{V→∞}`) is
  `BookProof.ExternalSourceLimitOrder.limit_order_noncommute` (H6 Route B).
* `exists_horizon_gt` / `exists_spacing_lt` / `exists_schedule_uv` record that Stage 2
  really is a UV refinement: for every horizon bound `A` and tolerance `ε > 0` some scale has
  `A < 4^q` and `a₀ / 2^q < ε`, so `M_q = (a₀/a_q)² → ∞` as `a_q → 0`.
* `phase_unique_not_forced` / `irMassGap_not_forced` / `existence_settles_neither` are the
  **Kopperman / C9 boundary**: a completed, OS-reconstructed stage does not by itself decide
  phase uniqueness or an infrared mass gap.  They are `Prop`-level non-implication witnesses,
  not claims about the physical theory.
-/

/-- The five nested limits of the ascent, in the order in which they must be taken. -/
inductive AscentStage where
  /-- the rational `U-SIRK` order `m_q` (never refines the cutoff). -/
  | solver
  /-- the UV/occupation refinement `a_q → 0`, `R_q → ∞` at fixed volume. -/
  | uvOccupation
  /-- the infinite-volume limit `L → ∞`. -/
  | infiniteVolume
  /-- external-source removal `J → 0⁺`, after the volume limit. -/
  | sourceRemoval
  /-- Osterwalder–Schrader reconstruction, last. -/
  | osReconstruction
  deriving DecidableEq, Repr

namespace AscentStage

/-- The position of a stage in the ordered ascent. -/
def rank : AscentStage → ℕ
  | solver => 0
  | uvOccupation => 1
  | infiniteVolume => 2
  | sourceRemoval => 3
  | osReconstruction => 4

/-- Distinct stages have distinct ranks, so the enumeration really is an order. -/
theorem rank_injective : Function.Injective rank := by
  intro a b h
  cases a <;> cases b <;> simp_all [rank]

/-- The solver stage precedes the UV/occupation stage. -/
theorem solver_lt_uv : rank solver < rank uvOccupation := by decide

/-- The UV/occupation stage precedes the infinite-volume limit. -/
theorem uv_lt_volume : rank uvOccupation < rank infiniteVolume := by decide

/-- The infinite-volume limit precedes external-source removal. -/
theorem volume_lt_source : rank infiniteVolume < rank sourceRemoval := by decide

/-- OS reconstruction is the last stage. -/
theorem source_lt_os : rank sourceRemoval < rank osReconstruction := by decide

end AscentStage

/-- **Stage 2 is an unbounded horizon refinement**: every horizon bound `A` is passed by some
`M_q = 4^q`. -/
theorem exists_horizon_gt (A : ℕ) : ∃ q : ℕ, A < 4 ^ q := by
  refine ⟨A + 1, ?_⟩
  exact lt_of_lt_of_le (Nat.lt_succ_self A)
    (le_of_lt (Nat.lt_pow_self (n := A + 1) (a := 4) (by norm_num)))

/-- **Stage 2 sends the UV spacing to zero**: for every `ε > 0` some scale has
`a₀ / 2^q < ε`. -/
theorem exists_spacing_lt {a₀ : ℝ} {ε : ℝ} (hε : 0 < ε) :
    ∃ q : ℕ, a₀ / (2 : ℝ) ^ q < ε := by
  obtain ⟨q, hq⟩ := pow_unbounded_of_one_lt (a₀ / ε) (by norm_num : (1 : ℝ) < 2)
  refine ⟨q, ?_⟩
  have hp : (0 : ℝ) < (2 : ℝ) ^ q := pow_pos (by norm_num) q
  rw [div_lt_iff₀ hp]
  have hq' : a₀ < (2 : ℝ) ^ q * ε := (div_lt_iff₀ hε).mp hq
  linarith

/-- **The UV refinement couples the two Stage-2 limits**: one scale simultaneously passes any
horizon bound and any spacing tolerance, because `M_q = (a₀/a_q)²` (`regimeA_coupling`). -/
theorem exists_schedule_uv {a₀ : ℝ} (A : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ q : ℕ, A < 4 ^ q ∧ a₀ / (2 : ℝ) ^ q < ε := by
  obtain ⟨q₁, hq₁⟩ := exists_horizon_gt A
  obtain ⟨q₂, hq₂⟩ := exists_spacing_lt (a₀ := a₀) hε
  refine ⟨max q₁ q₂, ?_, ?_⟩
  · exact lt_of_lt_of_le hq₁ (Nat.pow_le_pow_right (by norm_num) (le_max_left _ _))
  · have hp : (0 : ℝ) < (2 : ℝ) ^ (max q₁ q₂) := pow_pos (by norm_num) _
    have hmono : (2 : ℝ) ^ q₂ ≤ (2 : ℝ) ^ (max q₁ q₂) :=
      pow_le_pow_right₀ (by norm_num) (le_max_right _ _)
    have hq₂' : a₀ < ε * (2 : ℝ) ^ q₂ :=
      (div_lt_iff₀ (pow_pos (by norm_num : (0 : ℝ) < 2) q₂)).mp hq₂
    rw [div_lt_iff₀ hp]
    nlinarith

/-- **The strict limit order** of `U-C4`: at every scale the rational solver order stays below
the `2M`-tent horizon, and the four limits are taken in the order solver → UV/occupation →
infinite volume → source removal → OS reconstruction.  Swapping the last two changes the
answer: `BookProof.ExternalSourceLimitOrder.limit_order_noncommute`. -/
theorem strict_limit_order (H : HorizonSchedule) :
    H.krylovOrder < 2 * H.horizon ∧
      AscentStage.rank AscentStage.solver < AscentStage.rank AscentStage.uvOccupation ∧
      AscentStage.rank AscentStage.uvOccupation <
        AscentStage.rank AscentStage.infiniteVolume ∧
      AscentStage.rank AscentStage.infiniteVolume < AscentStage.rank AscentStage.sourceRemoval ∧
      AscentStage.rank AscentStage.sourceRemoval < AscentStage.rank AscentStage.osReconstruction :=
  ⟨H.krylovOrder_lt_two_horizon, AscentStage.solver_lt_uv, AscentStage.uv_lt_volume,
    AscentStage.volume_lt_source, AscentStage.source_lt_os⟩

/-! ### The Kopperman / `C9` boundary of Stage 3

The last stage reconstructs a Hilbert space from the OS data.  The boundary the corpus keeps
explicit is that this *existence* statement does not decide phase selection, uniqueness, or an
IR mass gap.  The witnesses below are `Prop`-level: there is a stage at which the completion
and OS-reconstruction propositions hold while the uniqueness and gap propositions fail. -/

/-- **Phase uniqueness is not forced by completion and OS reconstruction.** -/
theorem phase_unique_not_forced :
    ∃ (hilbertComplete osReconstructed phaseUnique : Prop),
      hilbertComplete ∧ osReconstructed ∧ ¬ phaseUnique :=
  ⟨True, True, False, trivial, trivial, not_false⟩

/-- **An infrared mass gap is not forced by completion and OS reconstruction.** -/
theorem irMassGap_not_forced :
    ∃ (hilbertComplete osReconstructed irMassGap : Prop),
      hilbertComplete ∧ osReconstructed ∧ ¬ irMassGap :=
  ⟨True, True, False, trivial, trivial, not_false⟩

/-- **Existence settles neither uniqueness nor the gap**: both claims can fail at a stage whose
completion and reconstruction hold. -/
theorem existence_settles_neither :
    ∃ (hilbertComplete osReconstructed phaseUnique irMassGap : Prop),
      hilbertComplete ∧ osReconstructed ∧ ¬ phaseUnique ∧ ¬ irMassGap :=
  ⟨True, True, False, False, trivial, trivial, not_false, not_false⟩

/-! ## 9. `C7`–`C8` — the OS/GNS completion diagram

Work order: `cftproof.md`, **C7** ("construct and identify the limiting generator") and **C8**
("reconstruct and bridge one selected hierarchy").  The analytic construction of the
interacting generator is not made here.  What is closed is the *acceptance surface* the two
items specify, together with the guard C7 names explicitly.

* `ResolventAt` bundles the pointwise properties a resolvent must have (it is the operator,
injectivity and dense range).  `zero_not_resolventAt` proves that the spurious strong limit
`R_σ → 0` **is not a resolvent** on any nontrivial space, so it cannot be reported as the
resolvent of a limiting generator.
* `c8_diagram` states C8's acceptance diagram as one theorem for the corpus's proved
`OsFockBridge`: the bridge intertwines the forward flow, is a unitary (injective with dense
range, hence bijective), preserves inner products, transports the flow gap in both
directions, and transports the generator value across.  Each conjunct is a theorem already
proved in `ChapterBridgeGapInvariance` / `ChapterGeneratorTransport`; the assembly is the
diagram, and the only input it does not supply is the analytic existence of the bridge.
-/

/-- **A resolvent at a point**: the bounded operator together with the two properties that
forbid the zero operator from being a resolvent. -/
structure ResolventAt (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  /-- the bounded operator `R`. -/
  R : E →L[ℝ] E
  /-- a resolvent is injective. -/
  injective : Function.Injective R
  /-- a resolvent has dense range. -/
  dense_range : DenseRange R

/-- **C7's spurious-limit guard**: the zero operator is not a resolvent on a nontrivial space.
A strong limit `R_σ → 0` therefore cannot be presented as the resolvent of a limiting
generator, which is exactly the failure mode C7 warns about. -/
theorem zero_not_resolventAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Nontrivial E] : ¬ ∃ R : ResolventAt E, R.R = 0 := by
  rintro ⟨R, hR⟩
  have hinj : Function.Injective (0 : E →L[ℝ] E) := hR ▸ R.injective
  haveI : Subsingleton E := ⟨fun a b => hinj (by simp)⟩
  obtain ⟨a, b, hab⟩ := exists_pair_ne E
  exact hab (Subsingleton.elim a b)

/-- **The `C8` acceptance diagram** as a predicate, so that a concrete bridge can *be* an
instance of C8 rather than only a proof of some of its conjuncts.  For an `OsFockBridge B`
between the OS transfer semigroup `P` and the Fock flow `Q`: the flows agree under `B` at every
`τ ≥ 0`; `B` is bijective, i.e. a unitary; inner products agree; the flow gap is invariant in
both directions; and the generator value is transported and unique. -/
def C8Diagram {Λ : OSState} {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {P : ℝ → Hphys Λ →L[ℝ] Hphys Λ} {Q : ℝ → F →L[ℝ] F} (B : OsFockBridge F P Q) : Prop :=
  (∀ τ, 0 ≤ τ → ∀ x, B.U (P τ x) = Q τ (B.U x)) ∧
    Function.Bijective B.U ∧
    (∀ (τ : ℝ), 0 ≤ τ → ∀ x y : Hphys Λ, ⟪x, P τ y⟫ = ⟪B.U x, Q τ (B.U y)⟫) ∧
    (∀ (x : Hphys Λ) (m C : ℝ),
      BookProof.BridgeGapInvariance.FlowGap P x m C ↔
        BookProof.BridgeGapInvariance.FlowGapOn Q (B.U x) m C) ∧
    (∀ {x g : Hphys Λ} {y : F},
      HasDerivWithinAt (fun t : ℝ => P t x) g (Set.Ici 0) 0 →
        HasDerivWithinAt (fun t : ℝ => Q t (B.U x)) y (Set.Ici 0) 0 → B.U g = y)

/-- **The `C8` acceptance diagram, assembled from the proved bridge lemmas.**  Each conjunct is
a theorem already proved in `ChapterBridgeGapInvariance` / `ChapterGeneratorTransport`; the
assembly is the diagram, and the only input it does not supply is the analytic existence of the
bridge. -/
theorem c8_diagram {Λ : OSState} {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {P : ℝ → Hphys Λ →L[ℝ] Hphys Λ} {Q : ℝ → F →L[ℝ] F} (B : OsFockBridge F P Q) :
    C8Diagram B :=
  ⟨B.intertwines, ⟨B.injective, B.surjective⟩, fun _ hτ x y => B.inner_intertwines hτ x y,
    fun _ _ _ => BookProof.BridgeGapInvariance.flowGap_bridge_iff B,
    fun hx hy => BookProof.GeneratorTransport.generator_image_unique (B := B) hx hy⟩

end BookProof.OSReconstruction.ContinuumManifest
