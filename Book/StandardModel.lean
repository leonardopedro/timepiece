import VersoManual

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "The Standard Model Hamiltonian" =>
%%%
tag := "standard-model"
%%%

# Orientation and Status

:::paragraph
This chapter assembles the bosonic and finite-mode fermionic content of the
Standard Model in the frame built by the preceding chapters: temporal (Weyl)
gauge, nested Fock state space, final Hamiltonian as the outer second
quantization $`d\Gamma(h)`, and Faris–Lavine comparison certificates. Read it
after {ref "quantization-time-evolution"}[the Yang–Mills quantization chapter]
and {ref "second-quantization-esa"}[the transfer chapter], whose
Standard-Model instance already discharged the outer lift obligations used here.
:::

:::paragraph
The route moves from the collective coordinates and the CKM/PMNS mixing algebra
to the bosonic one-particle operator, its comparison operators, and the
enclosure $`d\Gamma(h)`; then to the fermionic CAR algebra, the Dirac/Yukawa
Faris–Lavine certificate, the bosonic Faris–Lavine certificate and Kato-type
input, the proved potential self-bound and parity-sector reduction, the
combined one-particle and Yukawa-coupled Hamiltonians, the static Higgs vacuum,
the continuum CAR algebra, the gauge connection, and finally the ghost/BRST
sector (quartet, contracting-homotopy obstructions, and all twelve Gauss
directions) — closing with what is *not* claimed.
:::

:::paragraph
The Yang–Mills chapter quantized a single non-abelian gauge field; this chapter
puts the bosonic content of the Standard Model into the same frame. The
setting is the temporal (Weyl) gauge $`A_0 = W_0 = B_0 = 0`, the state space is
the nested Fock space of excitations, and the Hamiltonian of record is — as
everywhere in this development — the *outer second quantization* $`d\Gamma(h)` of
a one-particle operator $`h`, never the bare $`h`.
:::

:::paragraph
The formalization spans several layers of `BookProof/Sm/` and its supporting
modules. `BookProof/Sm/ChapterSmOneParticle.lean`,
`BookProof/Sm/ChapterSmHamiltonian.lean`, `BookProof/Sm/ChapterSmComparison.lean`,
and `BookProof/Sm/ChapterSmOuterFock.lean` set up the 163 collective
coordinates, mixing unitarity, the bosonic one-particle operator, and the outer
enclosure. `BookProof/Sm/ChapterSmCarAlgebra.lean`,
`BookProof/Sm/ChapterSmDiracYukawa.lean`, `BookProof/Sm/ChapterSmDiracSpinor.lean`,
`BookProof/Sm/ChapterSmYukawaCoupling.lean`,
`BookProof/Sm/ChapterSmFullEnclosure.lean`, and
`BookProof/Sm/ChapterSmComparisonFull.lean` formalize the finite fermionic CAR
algebra, Dirac/Yukawa Faris–Lavine certificates, and two-component Higgs
coupling.
:::

:::paragraph
Infinite-mode and gauge-algebraic extensions live in
`BookProof/Sm/ChapterSmCarContinuum.lean`,
`BookProof/Sm/ChapterSmGaugeConnection.lean`,
`BookProof/Sm/ChapterSmBrstGhost.lean`,
`BookProof/Sm/ChapterSmGaugeRepresentation.lean`,
`BookProof/Sm/ChapterSmQuartet.lean`,
`BookProof/Sm/ChapterSmBghostFormula.lean`,
`BookProof/Sm/ChapterSmIndexGhostRemainder.lean`,
`BookProof/ChapterSmHiggsVacuum.lean`, and the manuscript BRST modules
`BookProof/ChapterBookBrstYangMills.lean`,
`BookProof/ChapterBookBrstGaugeFixing.lean`, and
`BookProof/ChapterBookBrstInstances.lean`.
:::

:::paragraph
Finally, unconditional bosonic essential self-adjointness and the elliptic
potential self-bound run through `BookProof/Sm/ChapterSmFarisLavine.lean`,
`BookProof/Toolbox/ChapterDegSchrodingerCore.lean`,
`BookProof/ChapterMollifierL2.lean`, `BookProof/ChapterConvolutionCalc.lean`,
`BookProof/ChapterDegEnergyEstimate.lean`, `BookProof/ChapterDegKatoEsa.lean`,
`BookProof/Toolbox/ChapterHermiteLadderOrder.lean`,
`BookProof/Toolbox/ChapterHermiteGraphApprox.lean`,
`BookProof/Sm/ChapterSmComparisonEsa.lean`,
`BookProof/Sm/ChapterSmFockEsa.lean`,
`BookProof/Sm/ChapterSmReverseEllipticQuartic.lean`,
`BookProof/Sm/ChapterSmGradDomStructural.lean`,
`BookProof/Sm/ChapterSmGradDomTransfer.lean`,
`BookProof/Sm/ChapterSmGradTable.lean`, and
`BookProof/Sm/ChapterSmPhysicalReductionEsa.lean`,
`BookProof/Sm/ChapterSmFullComparisonEsa.lean`,
`BookProof/Sm/ChapterSmPhysicalData.lean`,
`BookProof/Sm/ChapterSmFullMatterHamiltonian.lean`,
`BookProof/Sm/ChapterSmBrstQuotient.lean`, and
`BookProof/Sm/ChapterSmSectorFormDomain.lean`. Every theorem cited in this
chapter is machine-checked in Lean 4 with no `sorry` and no custom axioms.
:::

# Mainstream Standard Model vs. the Nested-Fock Formalism of `book.tex`

:::paragraph
Just as in {ref "quantization-time-evolution"}[Yang–Mills quantization],
distinguishing *mainstream* QFT from `book.tex`'s nested-Fock / Mehler formalism
is essential when reading the Standard Model chapter. On `book.tex`'s decoupled
inner Hilbert space $`L^2(\mathbb{R}^3_x \times \mathbb{R}^{40}_Q) \otimes
\mathcal{F}_{\mathrm{CAR}}(96)`, spatial coordinates $`x \in \mathbb{R}^3` and
the $`40` real bosonic field amplitudes $`Q = (G^a_i, W^m_i, B_i, \varphi_a)`
are independent ($`[\partial_{x_j}, Q_m] = 0`, $`\partial_{x_j}^\dagger =
-\partial_{x_j}`). For *all 49 bosonic squares* — gluons $`B^G`, weak $`B^W`,
hypercharge $`B^B`, and the $`12` realified Higgs covariant derivatives
$`(D_i\varphi)_a = \partial_{x_i}\varphi_a + (M_i(W,B)\varphi)_a` — the
derivative part $`U_r` is anti-Hermitian and the algebraic interaction $`W_r` is
Hermitian, with $`[W_r, U_r] = 0` identically:
:::

$$`\frac{1}{2}(U_r + W_r)^\dagger(U_r + W_r) = \frac{1}{2}U_r^\dagger U_r + \frac{1}{2}W_r^2 + \underbrace{\frac{1}{2}[W_r, U_r]}_{=\,0}.`

:::paragraph
A direct 3D Fourier transform $`\mathcal{F}_x` ($`\partial_{x_j} \mapsto i k_j`)
therefore places the exact continuous-momentum `book.tex` SM inner operator on
$`L^2(\mathbb{R}^3_k \times \mathbb{R}^{40}_Q) \otimes \mathcal{F}_{\mathrm{CAR}}(96)`
— *43 continuous bosonic coordinates, zero static derivative-jet coordinates,
and zero bosonic momentum convolutions* — with the spatial Dirac term becoming
the commuting multiplier $`\sum_{j=1}^3 k_j \otimes \alpha^j` (target
`SM-DF1`–`SM-DF6` in `SM_ESA_COMPLETION_PLAN.md`). Three SM arenas are kept
strictly separate:
:::

| Arena | Hilbert space | Exact role & status |
| :--- | :--- | :--- |
| *Direct-Fourier `smMomCont`* (primary continuum-momentum target) | $`L^2(\mathbb{R}^3_k \times \mathbb{R}^{40}_Q) \otimes \mathcal{F}_{\mathrm{CAR}}(96)` lifted to $`\Gamma^s \otimes \Gamma^a` | `SM-DF1`–`SM-DF5` *proved* across 4 modules (`ChapterSmMomCont.lean`, `ChapterSmMomContFullEsa.lean`, `ChapterSmGradedFockEsa.lean`, `ChapterSmExistenceUniqueness.lean`), audited in `Work/SmMomContAudit.lean` (33/33) and `Work/SmFullFormalizationAudit.lean` (49/49) = *82 audited theorems*: `[W_r, U_r] = 0`, concrete 3-gen couplings, negative-Dirac unboundedness, Koszul-signed $`\Gamma_s \otimes \Gamma_a`, `DensityMix` + $`\vec{k} \to \vec{0}` observable limit, local-vs-global boundary, and sectorwise rest-frame mass-gap dichotomy. Staged all-states Weyl-gauge CAR-ghost BRST ladder *proved* (zero `sorry`): QYM (`78/78`) $`\to` QCD (`22/22`) $`\to` EW + full 4-component Higgs + `yν/ye` Yukawas (`31/31`) $`\to` 1-gen Full SM + 4 exact chiral anomaly cancellations (`30/30`), establishing the two-part longitudinal obstruction forcing $`A_\parallel`-diagonal densities while $`G_\perp, W_\perp, B_\perp`, Higgs $`\varphi`, and fermions stay arbitrary (this positive-definite CAR-ghost Coulomb/longitudinal route avoids any indefinite Krein-metric problem; what remains open is the unbounded $`L^2` closure of $`\Omega_{\mathrm{SM}}`, Stone-flow descent onto $`\ker\overline{\Omega}/\overline{\operatorname{im}\Omega}`, and the outer nested-Fock lift). |
| *Algebraic 163-coord E1 jet arena* | $`L^2(\mathbb{R}^{163}) \otimes \mathcal{F}_{\mathrm{CAR}}(96)` | Proved baseline (74 E1 `sorry`-free modules; *84 total* in `BookProof/Sm/`, *25 `Work/Sm*Audit.lean`*: `sm_h_esa`, `sm_dGamma_esa`, `smFullComparison_esa`, `exists_potSelfBound_sm`, `smNormalForm` parity reduction, finite-dim BRST harmonic metric); 1,241-row `sm_dictionary.rs` and 6 `nanoda` payloads. |
| *Classical packet-convolution contrast* | `nested_fock_algebra/src/sm_momentum.rs` | Multi-packet convolution contrast control (analogous to `qym_magnetic_packet`), *not* the primary direct-Fourier `book.tex` SM operator. |

:::paragraph
*How the Standard Model assembles the book's sub-theories.* A helpful way to
read this chapter is as the synthesis of three simpler models you have already
met, coupled to three generations of chiral fermions:
:::

| Sub-theory | Chapter | Role inside the full Standard Model | Gap behavior at $`\vec{k} = \vec{0}` |
| :--- | :--- | :--- | :--- |
| Real scalar $`\lambda\phi^4` | {ref "lambda4-sector"}[Scalar field] | Four real Higgs components $`\varphi_a` and Mexican-hat wall $`\tfrac{\lambda}{4}(\|\varphi\|^2 - v^2)^2` | *Gapped* radial excitation (`sm_higgs_k0_excitation_gap`) |
| Abelian QED | {ref "free-field"}[Continuous-momentum QED] | Hypercharge $`B_i` and unbroken $`U(1)_{\mathrm{em}}` photon | *Gapless* (`smMomCont_photon_ir_no_gap`) |
| Non-abelian QYM | {ref "quantization-time-evolution"}[Yang–Mills quantization] | $`SU(3)_C` gluons $`G_i^a` and $`SU(2)_L` weak bosons $`W_i^m` | *Gapped* colour/weak singlets (`sm_qcd_k0_singlet_mass_gap`, `sm_weak_k0_singlet_mass_gap`) |
| Chiral matter CAR(96) | This chapter (`ChapterSmGradedFockEsa`) | 3 generations (incl. $`3\,\nu_R`, no Majorana terms), spatial Dirac, gauge currents, Yukawa | Unbounded below along negative helicity; ESA & unitary flow intact |

:::paragraph
*Four-tier mass-gap hierarchy for the Standard Model:* (1) *Tier 1* — empty
outer vacuum $`\Omega_{\mathrm{out}}` ($`d\Gamma(h)\Omega_{\mathrm{out}} = 0`);
(2) *Tier 2* — unshifted bosonic floor $`\lambda_0(h_B^{\mathrm{cont}}) \ge
\mu_{\mathrm{SM}} > 0` (`smMomCont_bosonic_outer_gap`, combining non-abelian
gluon and weak floors with the Higgs wall, while unbroken hypercharge $`B` is
gapless and first-order chiral Dirac is unbounded below); (3) *Tier 3* —
sector-dependent rest-frame ($`\vec{k} = \vec{0}`) excitation gap
$`\lambda_1(h(\vec{0})) - \lambda_0(h(\vec{0})) > 0`: *proved positive* for
confining QCD ($`SU(3)_C`), weak ($`SU(2)_L`), and radial Higgs sectors, and
*provably gapless* for the unbroken $`U(1)_{\mathrm{em}}` photon
(`sm_sector_mass_gap_dichotomy`) — so the SM has no universal global gap across
all sectors; (4) *Tier 4* — formally distinct Clay/OS 4D continuum SM (local 4D
$`O(4)` covariance, chiral gauge measure/anomalies, UV triviality, dynamical
EWSB), strictly separate and *open*.
:::

# Counting the Coordinates

:::paragraph
A single Standard-Model excitation carries the spatial position, the three gauge
fields with their spatial derivatives as independent coordinates, and the Higgs
doublet written in four real components with its derivatives. The count is not
taken on trust: the nine blocks are assembled as a type and their cardinality is
computed, giving $`D_B = 163` as a theorem:
:::

$$`3 + 24 + 72 + 9 + 27 + 3 + 9 + 4 + 12 = 163.`

:::paragraph
The Grassmann coordinates of the fermions are deliberately *not* in that type:
the CAR algebra is a separate development, and what the fermionic sector
contributes at this level is the mixing algebra of the next section.
:::

```
#check @BookProof.SmOneParticle.SmCoord
#check @BookProof.SmOneParticle.card_smCoord
#check @BookProof.SmOneParticle.smIdx
#check @BookProof.SmOneParticle.smG
#check @BookProof.SmOneParticle.smPhi
```

# The CKM and PMNS Matrices

:::paragraph
The quark and lepton Yukawa couplings enter the Hamiltonian through two unitary
$`3\times 3` matrices: the CKM matrix in the quark sector, the PMNS matrix in the
lepton sector. What the operator theory needs from them is not their measured
angles but their *unitarity identities*, and those are the theorems here: each row
has unit length, so no entry exceeds one in modulus; a real mixing matrix is
orthogonal, $`VV^{T} = I`, the Cabibbo case; the biunitary mass matrix
$`M = U_L V^{\dagger} D U_R^{\dagger}` satisfies
$`M^{\dagger}M = U_R D^{\dagger}D\,U_R^{\dagger}`, so the mixing drops out of the
squared masses; and a mixing rotation cannot amplify a Yukawa coupling by more
than the number of generations.
:::

:::paragraph
The measured Wolfenstein parameters, the PMNS angles, the mass ordering and the
absolute neutrino masses are experimental input and are claimed nowhere.
:::

```
#check @BookProof.SmOneParticle.IsMixing
#check @BookProof.SmOneParticle.unitary_row_sum_normSq
#check @BookProof.SmOneParticle.unitary_entry_norm_le_one
#check @BookProof.SmOneParticle.unitary_transpose_of_real
#check @BookProof.SmOneParticle.biunitary_massSq
#check @BookProof.SmOneParticle.norm_mulVec_le_sum
#check @BookProof.SmOneParticle.yukawa_bound
```

# The One-Particle Operator

:::paragraph
The one-particle operator is built on the Gauss–polynomial core of
$`L^2(\mathbb{R}^{163})` out of genuine differentiation and multiplication
operators, exactly as the Yang–Mills one is: forty momenta — one for each gauge
and Higgs field coordinate — and forty-nine squared real field polynomials. The
squares are the twenty-four gluon magnetic components
$`B^G_{a,i} = \tfrac12\varepsilon_{ijk}(G^a_{k,j} - G^a_{j,k} + g_s f^{abc}G^b_jG^c_k)`,
the nine weak ones, the three hypercharge ones, the twelve covariant Higgs
derivatives
$`(D_i\varphi)_a = \varphi_{a,i} + g W^j_i(\tau_j/2\,\varphi)_a + g'B_i(\sigma_3/2\,\varphi)_a`,
and the Higgs wall. The structure constants are arbitrary reals, so the genuinely
non-abelian — quartic — magnetic energy is the case proved, not an abelian
simplification.
:::

:::paragraph
The Higgs potential appears in its square form $`\tfrac{\lambda}{4}(\lVert\varphi\rVert^2 - v^2)^2`,
which differs from $`-\tfrac{\mu^2}{2}\lVert\varphi\rVert^2 + \tfrac{\lambda}{4}\lVert\varphi\rVert^4`
by the constant $`\mu^4/4\lambda` when $`v^2 = \mu^2/\lambda`; that identity is
proved, and it is what makes the operator a sum of squares. Being a sum of
squares, it is symmetric and bounded below, and the Friedrichs extension applies
to it directly — the same route the Yang–Mills chapter takes, and the one the
doctrine prescribes whenever the inner operator is bounded below.
:::

```
#check @BookProof.SmHamiltonian.SmParams
#check @BookProof.SmHamiltonian.smMagG
#check @BookProof.SmHamiltonian.smMagW
#check @BookProof.SmHamiltonian.smMagB
#check @BookProof.SmHamiltonian.smCovD
#check @BookProof.SmHamiltonian.smWall
#check @BookProof.SmHamiltonian.card_smMom
#check @BookProof.SmHamiltonian.card_smForm
#check @BookProof.SmHamiltonian.smHamiltonian
#check @BookProof.SmHamiltonian.smHamiltonian_symmetricOn
#check @BookProof.SmHamiltonian.smHamiltonian_quadForm
#check @BookProof.SmHamiltonian.smHamiltonian_quadForm_nonneg
#check @BookProof.SmHamiltonian.sm_friedrichs_extension
#check @BookProof.SmHamiltonian.higgs_mexican_hat
#check @BookProof.SmHamiltonian.wall_sq
```

# The Comparison Operator

:::paragraph
The Faris–Lavine route — the alternative instrument, used where the inner
operator is *not* bounded below — needs a comparison operator, and for the
Standard Model that operator has a characteristic shape: the confinement is
*quartic* in the non-abelian and Higgs coordinates and *quadratic* in the
abelian field and in the derivative coordinates. One commutation with such an
$`N` removes one power of $`(q,p)`, which is what makes the two commutator
hypotheses of the criterion plausible; a purely quadratic confinement would fail
to dominate the quartic magnetic and Higgs terms.
:::

:::paragraph
What is proved here is the operator itself, its symmetry, and the lower bound
$`\langle x, N x\rangle \ge \lVert x\rVert^2` for $`c_0 \ge 1`. Its dynamical
part — the forty uncoupled one-dimensional factors $`-d^2/dq^2 + q^4` and
$`-d^2/dq^2 + q^2` — is essentially self-adjoint: each factor by the
bounded-below wall theorem, and their tensor sum by the chain theorem of the
second-quantization chapter.
:::

:::paragraph
One caution carries the reader into the next two sections: this $`N`, despite
its name, is *not* the comparison operator the Faris–Lavine criterion consumes
for $`h`. Which operator does, why this one cannot, and what has to be proved
about the replacement instead are the subject of “The Bosonic Faris–Lavine
Certificate” below.
:::

```
#check @BookProof.SmComparison.card_smConf
#check @BookProof.SmComparison.smComparison
#check @BookProof.SmComparison.smComparison_symmetricOn
#check @BookProof.SmComparison.smComparison_quadForm
#check @BookProof.SmComparison.sm_N_positive
#check @BookProof.SmComparison.quarticEsaOp
#check @BookProof.SmComparison.quadraticEsaOp
#check @BookProof.SmComparison.sm_N_dyn_esa
#check @BookProof.SmComparison.sm_N_dyn_stone_flow
```

# The Enclosure

:::paragraph
The Hamiltonian of record is the enclosure $`H = d\Gamma(h)` on the nested Fock
space $`\bigoplus_n L^2(\mathbb{R}^{163n})`: one copy of the one-particle
operator per excitation, in every particle-number sector. Symmetry and positivity
of the quadratic form are fibrewise, so they lift sector by sector; the Friedrichs
extension and its Stone flow follow, and the enclosure is block diagonal in the
particle number — the number sectors, not a spatial lattice, are what decomposes
the problem.
:::

:::paragraph
A statement about the bare $`h` is a one-particle statement and is labelled as
such; a statement that calls itself *the* Standard-Model Hamiltonian must exhibit
the $`d\Gamma`.
:::

```
#check @BookProof.SmOuterFock.smSectorHam
#check @BookProof.SmOuterFock.smSectorHam_symmetricOn
#check @BookProof.SmOuterFock.smSectorHam_quadForm_nonneg
#check @BookProof.SmOuterFock.smSector_friedrichs_extension
#check @BookProof.SmOuterFock.smFockSpace
#check @BookProof.SmOuterFock.smFockCore
#check @BookProof.SmOuterFock.smFockCore_dense
#check @BookProof.SmOuterFock.smFockHam
#check @BookProof.SmOuterFock.smFockHam_symmetricOn
#check @BookProof.SmOuterFock.smFockHam_quadForm_nonneg
#check @BookProof.SmOuterFock.sm_dGamma_friedrichs_extension
#check @BookProof.SmOuterFock.sm_dGamma_stone_flow
#check @BookProof.SmOuterFock.smFockHam_number_conserving
```

:::paragraph
For any positive symmetric bosonic one-particle operator $`h_B`,
`BookProof/ChapterSecondQuantizationFriedrichs.lean` now additionally provides
unconditional Friedrichs and unitary-flow conservation
$`\Gamma(e^{-it h_F}) = e^{-it (d\Gamma(h))_F}` with no eigenbasis hypothesis
(ready to wire onto `smHamiltonian` and `smMomContBosonic`). By contrast, once
the non-semibounded first-order chiral Dirac operator $`\sum_j k_j \otimes
\alpha^j` is included, the coupled SM inner operator is unbounded below, so its
outer lift requires Faris–Lavine ESA together with the mixed graded lift
$`\Gamma_s(H_{\mathrm{even}}) \otimes \Gamma_a(H_{\mathrm{odd}})`.
:::

# The CAR Algebra of the Fermions

:::paragraph
The fermionic sector needs an algebra before it can have operators. It is built
here over a finite set of modes, on the occupation-number Fock space with one
orthonormal basis vector for each occupied set, and with the Jordan–Wigner sign
that turns commutation into *anti*commutation. The four canonical relations are
theorems: $`\{a_i, a_i^{\dagger}\} = 1`, and $`\{a_i, a_j^{\dagger}\} = 0` for
$`i \neq j`, $`\{a_i, a_j\} = 0`, $`\{a_i^{\dagger}, a_j^{\dagger}\} = 0` — the
last two containing the Pauli principle $`a_i^2 = 0`. Creation and annihilation
are mutually adjoint and are contractions, so every polynomial in them is a
bounded operator; the second quantization $`\sum_{i,j} h_{ij} a_i^{\dagger} a_j`
of a Hermitian one-particle matrix is symmetric, its diagonal case is diagonal in
the occupation basis with eigenvalue the sum of the occupied mode energies, and a
one-particle energy floor $`\mu` becomes a gap above the Fock vacuum. All of it
is built over a *finite* mode set — the first honest boundary — and the section
on the continuum CAR algebra below reports what it takes to remove that
restriction.
:::

```
#check @BookProof.SmCar.FermiFock
#check @BookProof.SmCar.jwSign
#check @BookProof.SmCar.annih
#check @BookProof.SmCar.creat
#check @BookProof.SmCar.car_annih_creat_self
#check @BookProof.SmCar.car_annih_creat_of_ne
#check @BookProof.SmCar.car_annih_annih
#check @BookProof.SmCar.car_creat_creat
#check @BookProof.SmCar.inner_creat_left
#check @BookProof.SmCar.norm_annih_le
#check @BookProof.SmCar.fermiBilin
#check @BookProof.SmCar.fermiBilin_symmetric
#check @BookProof.SmCar.fermiEnergy_occ
#check @BookProof.SmCar.fermi_mass_gap
```

# Dirac, Yukawa, and the Faris–Lavine Certificate

:::paragraph
On that algebra the two fermionic operators of the record can finally be written:
the Dirac operator as the second quantization of a Hermitian one-particle matrix,
the Yukawa operator as the bilinear $`zM + (zM)^{\dagger}` in a Higgs background
$`z`, with $`M = U_L V^{\dagger} D U_R^{\dagger}` the biunitary mass matrix. The
mixing algebra of the second section is exactly what bounds it: no entry of $`M`
exceeds the sum of the diagonal masses, uniformly in the mixing angles.
:::

:::paragraph
For this sector the three Faris–Lavine hypotheses are theorems, with explicit
constants, against the comparison operator
$`N = \sum_i \omega_i a_i^{\dagger} a_i + c_0`: the relative bound
$`\pm h \le c_1 N`, the first-commutator bound and the double-commutator bound.
Together with $`N \ge 1` and the surjectivity of $`N + 1` they feed the project's
proof of Faris–Lavine Corollary 1.1 and give essential self-adjointness of the
Dirac–Yukawa Hamiltonian. The concrete spinor content comes from the $`4\times4`
Majorana model of the CPT chapter: that one-particle matrix is Hermitian and
squares to $`(k^2 + m_1^2 + m_2^2)\cdot 1`, so its eigenvalues are the
relativistic energies $`\pm\sqrt{k^2 + m_1^2 + m_2^2}`.
:::

```
#check @BookProof.SmDiracYukawa.smDirac
#check @BookProof.SmDiracYukawa.smYukawa
#check @BookProof.SmDiracYukawa.smFermiHam
#check @BookProof.SmDiracYukawa.smFermiHam_symmetricOn
#check @BookProof.SmDiracYukawa.yukawa_entry_bound
#check @BookProof.SmDiracYukawa.smFermiN
#check @BookProof.SmDiracYukawa.sm_fermi_N_ge_one
#check @BookProof.SmDiracYukawa.sm_fermi_N_add_one_surjective
#check @BookProof.SmDiracYukawa.sm_fermi_fl_i
#check @BookProof.SmDiracYukawa.sm_fermi_fl_ii
#check @BookProof.SmDiracYukawa.sm_fermi_fl_iii
#check @BookProof.SmDiracYukawa.sm_fermi_esa
#check @BookProof.SmDiracSpinor.diracOneParticle
#check @BookProof.SmDiracSpinor.diracOneParticle_hermitian
#check @BookProof.SmDiracSpinor.diracOneParticle_sq
#check @BookProof.SmDiracSpinor.diracOneParticle_eigenvalue_sq
#check @BookProof.SmDiracSpinor.diracFieldHam
#check @BookProof.SmDiracSpinor.dirac_field_esa
```

# Every Summand of the Comparison Operator

:::paragraph
The derivative coordinates of $`N_0` carry no conjugate momentum: their summand is
multiplication by $`q^2`. That is not an obstruction — multiplication by a smooth
real function is essentially self-adjoint on the compactly supported smooth core,
with no growth or boundedness hypothesis — so each derivative coordinate is a
factor of the same kind as the dynamical ones, and the chain runs over all one
hundred and sixty summands: one for each collective coordinate except the three
spatial ones, which do not appear in $`N_0`.
:::

```
#check @BookProof.SmComparisonFull.derivEsaOp
#check @BookProof.SmComparisonFull.deriv_coordinate_esa
#check @BookProof.SmComparisonFull.smFullChain
#check @BookProof.SmComparisonFull.smFullChain_length
#check @BookProof.SmComparisonFull.sm_N_full_esa
#check @BookProof.SmComparisonFull.sm_N_full_stone_flow
```

# The Bosonic Faris–Lavine Certificate

:::paragraph
The Faris–Lavine route needs a comparison operator $`N` against which the
one-particle Hamiltonian satisfies two bounds: a relative bound and a form
commutator bound $`\pm i[h,N] \le cN`. The quartic operator of the previous
sections *cannot* serve, and the obstruction is a theorem rather than a
gap in the formalization. Write $`h = \tfrac12 T + V_h` and
$`N = T + V_N + c_0` with $`T = \sum_m \pi_m^2`. The commutator is first
order, $`i[h,N] = \sum_m (\pi_m G_m + G_m \pi_m)` with
$`G = \nabla(\tfrac12 V_N - V_h)`, and the bound forces the pointwise
inequality $`|G|^2 \le c^2 (V_N + c_0)` — test the form on a wave packet
$`e^{i\xi \cdot x}\varphi` concentrated at a point and optimize in $`\xi`.
For a quartic $`V_N` the gradient is cubic: along a single gluon direction,
where the totally antisymmetric structure constants and $`\varphi = 0` make
$`\nabla V_h = 0`, the requirement reads $`4R^6 \le c^2 R^4` — false for
large $`R`, already for the free Hamiltonian. The confinement of the
comparison operator itself is what fails, not the interaction.
:::

:::paragraph
The cure is the one Faris and Lavine use in their own application: let the
comparison operator *contain* the Hamiltonian, so that $`\nabla V_h`
cancels. With $`N = 2h + \sum_m q_m^2 + c_0` the difference becomes
$`G = \tfrac12 \nabla(\sum_m q_m^2)`, which is linear, and both inequalities
hold with the absolute constants $`c = 1` and $`K = 1` — for every choice
of couplings, structure constants and electroweak generators. That is the
operator `smFlN` of this section, together with its symmetry, its quadratic
form and the Friedrichs comparison built from it. What the two inequalities
leave behind is exactly one hypothesis: essential self-adjointness of this
$`N` itself on the Gauss–polynomial core, isolated as
`sm_h_esa_of_comparison_esa` (and, in its packaged form through the abstract
last mile `CoreData.esa_core`, as `sm_h_esa_of_graph_core`). The next
section discharges it with an instrument Faris–Lavine does not provide.
:::

```
#check @BookProof.SmFarisLavine.smFlN
#check @BookProof.SmFarisLavine.smFlN_symmetricOn
#check @BookProof.SmFarisLavine.smFlN_quadForm_nonneg
#check @BookProof.SmFarisLavine.sm_commForm_le
#check @BookProof.SmFarisLavine.sm_norm_le_shift
#check @BookProof.SmFarisLavine.smFlPosSymOp
#check @BookProof.SmFarisLavine.smFlComparison
#check @BookProof.SmFarisLavine.smFlComparison_extends
#check @BookProof.SmFarisLavine.smCoreData
#check @BookProof.SmFarisLavine.sm_h_esa_of_graph_core
#check @BookProof.SmFarisLavine.isGraphCore_of_esa
#check @BookProof.SmFarisLavine.sm_h_esa_of_comparison_esa
```

# The Kato-Type Input, and the Unconditional Theorem

:::paragraph
The remaining hypothesis — essential self-adjointness of a coupled quartic
Schrödinger operator in 163 variables — is of a kind the Faris–Lavine
criterion structurally cannot produce, since every admissible comparison
contains $`2V_h` and is therefore as hard as $`h` itself. It is supplied
instead by an independent theorem, proved in four chapters whose content is
worth walking through because the instrument is general.
:::

:::paragraph
`BookProof/Toolbox/ChapterDegSchrodingerCore.lean` sets up the class: operators
$`-\Delta_S + W` whose kinetic term differentiates only a subset $`S` of
the coordinates, on both cores the project works with. The analytic heart is
`BookProof/ChapterDegKatoEsa.lean`: a deficiency vector $`w` at a purely
imaginary $`z` is *mollified* — for a smooth compactly supported mollifier
$`\rho_\varepsilon` the translate-average $`w * \rho_\varepsilon` is smooth,
which is what `BookProof/ChapterMollifierL2.lean` (mollification converges in
$`L^2`) and `BookProof/ChapterConvolutionCalc.lean` (the mollified function
is smooth, and every derivative falls on the smooth factor) make precise — and
the smoothed deficiency equation is tested against a cut-off
$`\chi_R^2 \bar w_\varepsilon`. One integration by parts per direction of
$`S`, the Young absorption of `BookProof/ChapterDegEnergyEstimate.lean`, and
the limit $`\varepsilon \to 0` at fixed $`R` leave
$`\int_{\lVert x \rVert \le R} |w|^2 \le (2C^2/R^2)\lVert w\rVert^2`; letting
$`R \to \infty` gives $`w = 0`. No elliptic regularity is used, and no
regularity of $`W` beyond smoothness with $`W \ge 1`.
:::

:::paragraph
The theorem lives on the compactly supported smooth core; the comparison
operator is consumed on the Gauss–polynomial core. The bridge is the Hermite
expansion: `BookProof/Toolbox/ChapterHermiteLadderOrder.lean` shows that every
polynomial differential operator has a finite *ladder order* against the
Hermite weights, and `BookProof/Toolbox/ChapterHermiteGraphApprox.lean` uses it to
make the Hermite truncations of a compactly supported smooth vector Cauchy in
the graph norm — so essential self-adjointness transfers from one core to the
other. Finally `BookProof/Sm/ChapterSmComparisonEsa.lean` identifies, on the
core, $`N = 2h + \sum_m q_m^2 + c_0` with exactly such an operator — $`S`
the forty momentum-carrying coordinates, $`W = \sum_r \Phi_r^2 + \sum_m q_m^2 + c_0`
— proves the theorem for every real $`c_0` (values below one by a bounded
shift), and concludes the unconditional `sm_h_esa`.
:::

:::paragraph
What this chain establishes for the record must be read under the chapter's
doctrine: `sm_h_esa` is a *one-particle* theorem — it says nothing about
outer ladders — and its implication for the final Hamiltonian is exactly the
reduction the doctrine prescribes. Essential self-adjointness of $`h` on the
Gauss–polynomial core feeds `dGamma_essentiallySelfAdjointOn_of_esa`, so the
enclosure $`H = d\Gamma(h) = \sum_{i,j} h_{ij} C^{\dagger}(e_i) A(e_j)` —
creation on the left, annihilation on the right — is essentially self-adjoint
on the finite-particle core over that core, with no hypothesis beyond
$`P : \mathrm{SmParams}`: both essential self-adjointness obligations for the
bosonic sector are discharged. What remains separate is the full assembly of
$`h` across all bosonic and fermionic matter couplings into that enclosure. The
instrument itself is sector-agnostic — `ccHamS_esa` and `hamCoreS_esa` hold for
every smooth, respectively polynomial, $`W \ge 1` and every coordinate subset
$`S` — so the same two theorems also give the non-abelian Yang–Mills instance
of the same shape (`BookProof/Qym/ChapterYangMillsNonAbelianEsa.lean`, next
section). One vocabulary detail keeps the two convolutions apart: the
convolution of `BookProof/ChapterConvolutionCalc.lean` is the *mollifier*
convolution of analysis; the momentum-space convolution that disposes of
products of fields with spatial derivatives is the NS/QG device of
`BookProof/ChapterNsAdvectionConvolution.lean` and plays no role here.
:::

```
#check @BookProof.DegSchrodinger.ccHamS
#check @BookProof.DegSchrodinger.hamCoreS
#check @BookProof.DegSchrodinger.hamCoreS_symmetricOn
#check @BookProof.MollifierL2.tendsto_mollify_L2
#check @BookProof.ConvolutionCalc.contDiff_cnv
#check @BookProof.ConvolutionCalc.dcoord_cnv
#check @BookProof.ConvolutionCalc.lapCS_cnv
#check @BookProof.DegEnergy.energy_bound
#check @BookProof.DegKatoEsa.deficiencyTrivialAt_ccHamS
#check @BookProof.DegKatoEsa.ccHamS_esa
#check @BookProof.HermiteLadder.exists_ladderOrd_hamPolyL
#check @BookProof.HermiteGraphApprox.exists_core_graph_approx
#check @BookProof.HermiteGraphApprox.hamCoreS_esa
#check @BookProof.SmComparisonEsa.smFlN_eq_hamCoreS
#check @BookProof.SmComparisonEsa.smFlN_esa_one_le
#check @BookProof.SmComparisonEsa.smFlN_esa
#check @BookProof.SmComparisonEsa.sm_h_esa
#check @BookProof.EsaOneParticle.dGamma_essentiallySelfAdjointOn_of_esa
```

# Gradient Domination, the Proved Potential Self-Bound, and Parity Reduction

:::paragraph
With bosonic essential self-adjointness proved unconditionally by `sm_h_esa`,
the next analytic question is the relative bound of the coupled matter normal
form against the bosonic comparison operator. Write
$`W = \sum_{r<49} \Phi_r^2 + \sum_m q_m^2 + c_0` for the quartic comparison
potential of the $`163`-coordinate operator. The key estimate is the
*potential self-bound*,
:::

$$`\lVert W p + p \rVert \;\le\; \beta\, \lVert (-\Delta_S + W + 1) p \rVert
  \qquad \text{for every } p \text{ on the Gauss–polynomial core,}`

:::paragraph
named `PotSelfBound P c₀ β`. It is not needed to define $`h_B` or $`d\Gamma(h_B)`;
rather, it controls the kinetic sum and the second-order coupled normal form
relative to the shifted comparison operator (`kineticSum_norm_le_of_pot_self_bound`,
`smNormalForm_norm_le_of_pot_self_bound`).
:::

:::paragraph
Direct Hessian sign arguments could not close this estimate. Two integrations by
parts on the core express the cross term through a Hessian weight
(`commutator_cross_eq`, `crossTerm_eq`, `potSelfBound_one_iff_hessForm`), and on
the twisted Gaussian core the vector $`p = 1` (the Gaussian
$`e^{-\lVert x \rVert^2/4}`) gives the identity test
$`\mathbb{E}[\Delta_S W] \le 105 + \tfrac12 \mathbb{E}[(W+1)\lVert x_S \rVert^2]`,
with $`\mathbb{E}[\Delta_S W] = 80 + \mathbb{E}[G] + 48\lambda - 8\lambda v^2`.
At the origin the momentum Laplacian evaluates to $`80 - 8\lambda v^2`, which is
negative when $`\lambda v^2 > 10`, so the Hessian trace is not sign-definite.
:::

:::paragraph
Instead, the estimate is proved by *gradient domination* via a short reverse
elliptic inequality (`BookProof/Sm/ChapterSmReverseEllipticQuartic.lean`).
Setting $`B = (W+1)p`, $`k = \Delta_S p`, and $`N = k + B`, weighted
integration by parts leaves a single commutator term
$`\sum_{j\in S} \Re\langle(\partial_j W)p, D_j p\rangle` together with a
nonnegative weighted Dirichlet energy. Applying Cauchy–Schwarz and Young's
inequality reduces `PotSelfBound` directly to the $`L^2` gradient domination
$`\sum_{j\in S} \lVert (\partial_j W) p \rVert^2 \le a \lVert W p \rVert^2 + b \lVert p \rVert^2`
(`exists_potSelfBound_of_gradDom`).
:::

:::paragraph
Whether a quartic potential satisfies gradient domination is a genuine
structural distinction, not an automatic consequence of nonnegativity and
degree four. A coercive quartic such as $`X_0^4 + X_1^4` obeys it
(`gradDom_coercive_quartic`, with $`a = 16`, $`b = 32`), whereas the flat
quartic $`X_0^2 X_1^2` violates it for every pair of constants
(`not_gradDom_flat_quartic`): along the curve $`(t, 1/t)` the squared gradient
grows as $`4(t^2 + t^{-2})` while the potential stays equal to $`1`. The same
obstruction holds for the Yang–Mills Weyl potential
$`\mathrm{weylPotPoly}` at $`X_0 X_1` (`not_gradDom_weylFlat`). What rescues
the Standard Model potential — and restores domination for modified Weyl
potentials (`gradDom_weylCoercive`) — is the coercive quadratic term
$`\sum_m q_m^2` inside $`W`, provided every active momentum derivative
$`\partial_j \Phi_r` is linear and supported inside the active momentum
coordinates (`GradBound`, `pointwise_dom_of_sq_sum`).
:::

:::paragraph
`BookProof/Sm/ChapterSmGradTable.lean` discharges that support table
uniformly across all $`49` field strengths, covariant Higgs derivatives, and the
Higgs wall by recognizing every summand as a `Biform A T` normal form — constant
plus linear terms in the derivative coordinates $`T` and bilinear terms in the
momentum coordinates $`A` (`pderiv_eq`, `sq_le`, `gradBound_smPhi`). Gaussian
integral monotonicity transports the pointwise bound to $`L^2`, proving
`exists_potSelfBound_sm` with *no hypothesis on the forms* for every
$`c_0 \ge 0`, and instantiating both the kinetic sum bound
`exists_kineticSum_bound_sm` and the normal-form relative bound
`exists_smNormalForm_norm_le`.
:::

:::paragraph
In parallel, `BookProof/Sm/ChapterSmPhysicalReductionEsa.lean` settles the
closure-level parity split of the coupled matter operator. For any unitary
involution $`U` commuting with a symmetric core operator on a dense invariant
core, triviality of deficiency indices at $`z` holds if and only if it holds on
both orthogonal parity sectors (`deficiencyTrivialAt_iff_sectors`, with dense
sector cores `topologicalClosure_evenCore`, `topologicalClosure_oddCore`).
Applied to the matter normal form under `ParityGradedCoeffs`,
`smNormalForm_esd_iff_parity_sectors` proves that `smNormalForm D` is
essentially self-adjoint if and only if both its even and odd parity sectors
are. Note honestly that `exists_smNormalForm_norm_le` still carries the
support and graph-core hypotheses of the coupled data structure, and the
complete 43-direction coupled matter ESA bridge remains open.
:::

```
#check @BookProof.SmKineticGarding.PotSelfBound
#check @BookProof.SmCrossTermHessian.commutator_cross_eq
#check @BookProof.SmCrossTermHessian.crossTerm_eq
#check @BookProof.SmCrossTermHessian.potSelfBound_one_iff_hessForm
#check @BookProof.SmReverseEllipticQuartic.exists_potSelfBound_of_gradDom
#check @BookProof.SmReverseEllipticQuartic.gradDom_coercive_quartic
#check @BookProof.SmReverseEllipticQuartic.not_gradDom_flat_quartic
#check @BookProof.SmGradDomStructural.GradBound
#check @BookProof.SmGradDomStructural.pointwise_dom_of_sq_sum
#check @BookProof.SmGradTable.Biform
#check @BookProof.SmGradTable.pderiv_eq
#check @BookProof.SmGradTable.sq_le
#check @BookProof.SmGradTable.gradBound_smPhi
#check @BookProof.SmGradTable.exists_potSelfBound_sm
#check @BookProof.SmGradTable.exists_kineticSum_bound_sm
#check @BookProof.SmGradTable.exists_smNormalForm_norm_le
#check @BookProof.SmGradTable.not_gradDom_weylFlat
#check @BookProof.SmGradTable.gradDom_weylCoercive
#check @BookProof.SmPhysicalReduction.deficiencyTrivialAt_iff_sectors
#check @BookProof.SmPhysicalReduction.smNormalForm_esd_iff_parity_sectors
#check @BookProof.SmPhysicalReduction.topologicalClosure_evenCore
#check @BookProof.SmPhysicalReduction.topologicalClosure_oddCore
```

# The Enclosure, Made Explicit

:::paragraph
The reduction of the previous sections is now carried out as theorems.
`BookProof/Qym/ChapterYangMillsNonAbelianEsa.lean` packages the instrument once:
every Weyl-type operator $`\tfrac12\sum_m \pi_{\iota(m)}^2 + \tfrac12\sum_j \Phi_j^2`
on the Gauss–polynomial core, with momenta in pairwise distinct coordinates and
real polynomial fields $`\Phi_j`, satisfies $`2H + 1 = -\Delta_S + W` with
$`W = \sum_j \Phi_j^2 + 1 \ge 1`, hence is essentially self-adjoint
(`weylPoly_esa`; the passage from $`2H+1` back to $`H` uses that trivial
deficiency at $`\pm i` gives trivial deficiency at every non-real point).
The non-abelian Yang–Mills Hamiltonian is such an operator, for arbitrary real
structure constants (`ym_h_esa`, a one-particle statement), and so is every
particle-number sector of the Standard-Model Hamiltonian of record.
`BookProof/Sm/ChapterSmFockEsa.lean` records the consequences: each sector
`smSectorHam_esa`, the outer operator `smFockHam` $`= d\Gamma(h)` on
$`\bigoplus_n L^2(\mathbb{R}^{163n})` essentially self-adjoint on its
finite-particle core (`smFockHam_esa`), and, in the creation-left /
annihilation-right spelling of the general second quantization,
`sm_dGamma_esa` — the lift `dGamma_essentiallySelfAdjointOn_of_esa` applied
to `sm_h_esa`. The enclosed operator here is the bosonic sector; the Dirac and
Yukawa operators act on the CAR algebra, and the assembly of the full $`h` is the
next section. No spectral statement follows.
:::

```
#check @BookProof.YangMillsNonAbelianEsa.deficiencyTrivialAt_of_esa
#check @BookProof.YangMillsNonAbelianEsa.essentiallySelfAdjointOn_affine
#check @BookProof.YangMillsNonAbelianEsa.weylPoly_eq_hamCoreS
#check @BookProof.YangMillsNonAbelianEsa.weylPoly_esa
#check @BookProof.YangMillsNonAbelianEsa.ym_h_esa
#check @BookProof.YangMillsNonAbelianEsa.ym_dGamma_esa
#check @BookProof.SmFockEsa.smSectorHam_esa
#check @BookProof.SmFockEsa.smFockHam_esa
#check @BookProof.SmFockEsa.sm_dGamma_esa
#check @BookProof.SmFullComparisonEsa.smFullComparison_esa
#check @BookProof.SmPhysicalData.smCoord_partition
#check @BookProof.SmFullMatter.smNormalForm_symmetricOn
#check @BookProof.SmFullMatter.smNormalForm_parity
#check @BookProof.SmBrstQuotient.kform_well_defined
#check @BookProof.SmBrstQuotient.finiteWindow_matter_finrank
#check @BookProof.SmBrstQuotient.finiteWindow_jet_finrank
#check @BookProof.SmBrstQuotient.jetWindowCharge_sq
#check @BookProof.SmSectorFormDomain.scalarBound_of_evenSectorBound
```

# The Full One-Particle Hamiltonian: Bosonic and Fermionic Sectors Together

:::paragraph
`BookProof/Sm/ChapterSmFullEnclosure.lean` assembles the full one-particle Hamiltonian
before enclosure. The one-particle space is the completed tensor product
$`L^2(\mathbb{R}^{163}) \mathbin{\hat\otimes} \mathcal{F}_{\rm CAR}` of the bosonic
space with the (finite-mode) fermionic Fock space, and the Hamiltonian is the tensor sum
$`h_{\rm full} = h_B \otimes 1 + 1 \otimes (h_{\rm Dirac} + h_{\rm Yukawa})`
(`smFullHam`, checked on elementary tensors by `smFullHam_tmul`). The two-factor
theorem of `ChapterTensorSumEsa`, fed with `sm_h_esa` and the Faris–Lavine certificate
`sm_fermi_esa`, gives essential self-adjointness on the tensor product of the
Gauss–polynomial core with the fermionic space (`smFull_h_esa`, a one-particle
statement), and the lift gives the enclosure: $`d\Gamma(h_{\rm full})`, creation on the
left and annihilation on the right, is essentially self-adjoint on the finite-particle
domain (`smFull_dGamma_esa`). The Yukawa term is taken in a fixed Higgs background, as
`smYukawa` is defined, so no boson–fermion coupling operator is included: a tensor sum is
not an interaction. No spectral statement follows.
:::

```
#check @BookProof.SmFullEnclosure.smFullHam
#check @BookProof.SmFullEnclosure.smFullHam_tmul
#check @BookProof.SmFullEnclosure.smFull_h_esa
#check @BookProof.SmFullEnclosure.smFull_dGamma_esa
```

# The Yukawa Coupling as an Operator

:::paragraph
`BookProof/Sm/ChapterSmYukawaCoupling.lean` replaces the constant Higgs value in the
Yukawa term by the Higgs field itself. The fixed-background operator splits as
$`h_{\rm Yukawa}(z) = \operatorname{Re} z \, h_{\rm Yukawa}(1) + \operatorname{Im} z \, h_{\rm Yukawa}(i)`
(`smYukawa_eq_re_im`), and the coupling
$`H_Y = \varphi_0 \otimes h_{\rm Yukawa}(1) + \varphi_1 \otimes h_{\rm Yukawa}(i)`
multiplies two real Higgs components on the bosonic side by the corresponding
fermion bilinears: a genuine boson–fermion interaction, not a tensor sum. For a
positive quartic $`\lambda > 0` the Higgs wall confines the Higgs coordinates
(`higgs_sq_le`), so multiplication by a Higgs component is bounded relative to
$`h_B` with arbitrarily small relative bound (`higgsMul_relBound`). Because the
fermionic factor is finite-dimensional, a Kato–Rellich theorem for product
couplings on a tensor sum (`essentiallySelfAdjointOn_tensorSum_add_coupling`)
applies: $`h_B \otimes 1 + 1 \otimes h_{\rm Dirac} + H_Y` is essentially
self-adjoint on the same core (`smYukawa_h_esa`), and its enclosure is
essentially self-adjoint on the finite-particle domain (`smYukawa_dGamma_esa`).
Which two components of the doublet carry the coupling is a modelling choice.
:::

```
#check @BookProof.SmYukawaCoupling.smYukawa_eq_re_im
#check @BookProof.SmYukawaCoupling.higgs_sq_le
#check @BookProof.SmYukawaCoupling.higgsMul_relBound
#check @BookProof.TensorKatoRellich.essentiallySelfAdjointOn_tensorSum_add_coupling
#check @BookProof.SmYukawaCoupling.smYukawaFullHam
#check @BookProof.SmYukawaCoupling.smYukawa_h_esa
#check @BookProof.SmYukawaCoupling.smYukawa_dGamma_esa
```

# The Higgs Vacuum, as Statics

:::paragraph
Symmetry breaking has a static half that is a theorem about the potential. The
Mexican-hat potential is bounded below by $`-\mu^4/4\lambda` and attains that
value exactly on the vacuum manifold $`\lVert\varphi\rVert^2 = \mu^2/\lambda`.
Transverse to a vacuum the potential has no quadratic term at all — it rises as
$`(\lambda/4)t^4\lVert w\rVert^4`, the flatness of the Goldstone directions —
while along the radial direction it is exactly
$`V(u) + \mu^2\lVert u\rVert^2 t^2 (1 + t + t^2/4)`, a curvature $`m^2 = 2\mu^2`.
And the covariant-derivative term at a constant vacuum is a positive
semidefinite quadratic form in the gauge fields which vanishes precisely on the
generator combinations that annihilate the vacuum: the broken generators acquire
a mass term, the unbroken ones do not.
:::

```
#check @BookProof.SmHiggsVacuum.higgsV
#check @BookProof.SmHiggsVacuum.higgsV_sq_form
#check @BookProof.SmHiggsVacuum.higgsV_ge_min
#check @BookProof.SmHiggsVacuum.higgsV_eq_min_iff
#check @BookProof.SmHiggsVacuum.higgs_goldstone
#check @BookProof.SmHiggsVacuum.higgs_radial
#check @BookProof.SmHiggsVacuum.gaugeMassForm
#check @BookProof.SmHiggsVacuum.gaugeMassForm_nonneg
#check @BookProof.SmHiggsVacuum.gaugeMassForm_eq_zero_iff
```

# The Continuum CAR Algebra

:::paragraph
The finite mode set of the CAR section was the honest boundary: the algebra of
the fermions was over $`n` modes, not over the continuum. That restriction is
gone. The mode set is now $`\mathbb{N}`, the one-particle space the
infinite-dimensional $`\ell^2(\mathbb{N})`, and the Fock space the
antisymmetric Fock space in its occupation-number presentation
$`\ell^2(\mathrm{Finset}\,\mathbb{N})` — one basis vector per *finite*
occupied set, with the same Jordan–Wigner signs. The single-mode ladder
operators carry the four anticommutation relations and mutual adjointness as
before, but the operators that matter are the *smeared* ones
$`a^{\dagger}(f)`, $`a(f)` for an arbitrary $`f \in \ell^2(\mathbb{N})`:
since $`\sum_i |f_i|` may diverge, $`a^{\dagger}(f)` is not an absolutely
convergent sum of single-mode operators, and its boundedness
$`\lVert a^{\dagger}(f)\rVert \le \lVert f\rVert` is the *fermionic*
boundedness with no bosonic analogue. The canonical relation holds in the
smeared form $`\{a(f), a^{\dagger}(g)\} = \langle f, g\rangle\cdot 1`, the
map $`f \mapsto a^{\dagger}(f)\Omega` is a linear isometry of
$`\ell^2(\mathbb{N})` into the Fock space — so the algebra really is over an
infinite-dimensional one-particle space — and the same relations are proved
over an *arbitrary* separable one-particle Hilbert space presented by a
Hilbert basis indexed by $`\mathbb{N}`, in particular over the
$`L^2(\mathbb{R}^3)` of a continuum field.
:::

:::paragraph
What is *not* claimed here: the representation constructed is the Fock
representation on the vacuum; nothing is said about inequivalent
representations, about the C\*-completion as an abstract algebra, or about a
Hamiltonian on this space.
:::

```
#check @BookProof.SmCarContinuum.Ell2
#check @BookProof.SmCarContinuum.CFock
#check @BookProof.SmCarContinuum.cAnn
#check @BookProof.SmCarContinuum.cCre
#check @BookProof.SmCarContinuum.car_cAnn_cCre_self
#check @BookProof.SmCarContinuum.car_cAnn_cCre_of_ne
#check @BookProof.SmCarContinuum.car_cAnn_cAnn
#check @BookProof.SmCarContinuum.car_cCre_cCre
#check @BookProof.SmCarContinuum.inner_cCre_left
#check @BookProof.SmCarContinuum.cCreS
#check @BookProof.SmCarContinuum.cAnnS
#check @BookProof.SmCarContinuum.norm_cCreS_le
#check @BookProof.SmCarContinuum.norm_cAnnS_le
#check @BookProof.SmCarContinuum.cCreS_add
#check @BookProof.SmCarContinuum.cCreS_smul
#check @BookProof.SmCarContinuum.car_smeared
#check @BookProof.SmCarContinuum.car_cCreS_cCreS
#check @BookProof.SmCarContinuum.car_cAnnS_cAnnS
#check @BookProof.SmCarContinuum.oneParticleIsometry
#check @BookProof.SmCarContinuum.norm_cCreS_eq
#check @BookProof.SmCarContinuum.car_hilbert
#check @BookProof.SmCarContinuum.car_hilbert_cre
#check @BookProof.SmCarContinuum.norm_carCre_le
```

# The Gauge Connection

:::paragraph
Minimal coupling, for one plane-wave matter mode in the constant
collective-coordinate background: $`D_j = i(k_j + A_j)` with
$`A_j = g \sum_a A^a_j T_a`. The connection is Hermitian and $`D` is
anti-Hermitian; at zero coupling $`D_j = i k_j`. The commutator
$`[D_j, D_l]` is — up to a factor — $`-ig^2 \sum_c (\sum_{a,b} f_{abc}
A^a_j A^b_l) T_c`, the non-abelian field strength: the operator form of
$`W^j_{\mu\nu} = -(i/g)\,\mathrm{tr}([D_\mu,D_\nu]\tau^j)` of the manuscript
and of the $`g_s f^{abc} G^b_j G^c_k` term of the magnetic energy, now
*inside* the covariant derivative rather than asserted about it. A constant
abelian background is pure gauge, conjugating $`D` by a unitary conjugates the
connection, and if the adjoint action rotates the generators by a real matrix
the conjugated connection is again a connection with rotated components. On
that base sits the gauged Dirac one-particle matrix — Hermitian, equal to the
free matrix of the spinor section at zero field, splitting as free plus
interaction — and its second quantization over the twelve colour–spinor modes
is essentially self-adjoint through the very same three Faris–Lavine
hypotheses that certificate the ungauged operator.
:::

:::paragraph
What is *not* claimed here: the background is constant, so $`D_j` carries
$`i k_j` rather than an unbounded derivative, and this module’s commutator
$`[D_j, D_l]` therefore sees only the non-abelian part of $`F` ($`\partial A = 0`);
the full $`F_{\mu\nu} = \partial_\mu A_\nu - \partial_\nu A_\mu + [A_\mu, A_\nu]` is in the tree as
`smMagG`/`smMagW`/`smMagB`, but there is no gauge-field dynamics and no
continuum limit of $`D`. On `book.tex`'s decoupled $`(x, Q)` arena, spatial
derivatives across all four bosonic sectors (`G`, `W`, `B`, and realified Higgs
$`D_i\varphi`) enter strictly quadratically via $`[W_r, U_r] = 0`, so the
curl/continuum half maps directly into momentum $`\vec{k} \in \mathbb{R}^3`
*without* momentum-space convolution (matching `ymMomContModel` and
`qedMomContModel`, while `sm_momentum.rs`'s packet convolutions remain
classical contrast controls).
:::

```
#check @BookProof.SmGaugeConnection.conn
#check @BookProof.SmGaugeConnection.conn_conjTranspose
#check @BookProof.SmGaugeConnection.covD_conjTranspose
#check @BookProof.SmGaugeConnection.covD_zero_coupling
#check @BookProof.SmGaugeConnection.covD_commutator
#check @BookProof.SmGaugeConnection.covD_commutator_abelian
#check @BookProof.SmGaugeConnection.covD_conj
#check @BookProof.SmGaugeConnection.conn_gauge_transform
#check @BookProof.SmGaugeConnection.diracGaugeMat
#check @BookProof.SmGaugeConnection.diracGaugeMat_conjTranspose
#check @BookProof.SmGaugeConnection.diracGaugeMat_free
#check @BookProof.SmGaugeConnection.diracGaugeMat_split
#check @BookProof.SmGaugeConnection.diracGaugeField
#check @BookProof.SmGaugeConnection.diracGaugeField_symmetric
#check @BookProof.SmGaugeConnection.dirac_gauge_field_esa
```

# The Ghosts, the Generators, and the BRST Charge

:::paragraph
The ghost/BRST sector needed structure constants before it could have a
charge. The structure constants of $`su(3)\oplus su(2)\oplus u(1)` are
assembled from an $`su(3)` family, the Levi-Civita $`su(2)` family and the
abelian one, and their antisymmetry and Jacobi identity are theorems, not
data. Twelve ghosts live as the last twelve modes of the CAR algebra, with the
ghost-number operator and its commutators with the ghosts. The bridge from
matrices to operators is the identity $`[d\Gamma(A), d\Gamma(B)] =
d\Gamma([A,B])`: the Gauss-law generators $`G_a = -i\,d\Gamma(T_a)` close
with the *real* structure constants, and they commute with the ghosts — they
are even. With that in hand the abstract charge
$`\Omega = \sum_a c^a G_a - \tfrac12 f_{abc} c^a c^b b_c` satisfies
$`\Omega^2 = 0` in any ring carrying ghosts with the CAR relations and
first-class constraints, hence on the joint matter–ghost Fock space of the
Standard Model.
:::

:::paragraph
The representation-level hypothesis is removed one step further: the Pauli
generators $`\tau_k/2` close with $`\varepsilon_{jkl}`; the twelve
generators of one coloured weak doublet — $`T_a\otimes 1`, $`1\otimes\tau_k/2`,
$`y\cdot 1` — close with the structure constants; and on the eighteen-mode
Fock space (six matter modes, twelve ghosts) the Standard-Model BRST charge of
that multiplet squares to zero, with the antisymmetry and Jacobi identity of
the structure constants *derived* from the two defining relations of the
$`su(3)` generators rather than assumed. Moreover, all twelve Gauss-law
generators act non-trivially on ghost-free single-matter occupation states:
each of the eight gluons (`matterGen_smGen_gluon_occ_ne_zero` through
`matterGen_smGen_gluon7_occ_ne_zero`), each of the three weak generators
(`matterGen_smGen_weak_occ_ne_zero`, `matterGen_smGen_weak9_occ_ne_zero`,
`matterGen_smGen_weak10_occ_ne_zero`), and the hypercharge generator for
$`y \ne 0` (`matterGen_smGen_hyper_occ_ne_zero`) moves or scales an occupied
matter state nontrivially.
:::

:::paragraph
On the ghost sector alone, the cubic ghost term
$`\Omega_3 = -\tfrac12 f_{abe} c^a c^b b_e` kills every pure-weak ghost pair
state at ghost number two (`smGhostCharge_occ_weakPair`), forcing
$`\dim\ker\Omega_3 \ge 3` independently of the number of matter modes $`m` and
the gluon constants $`f_3` (`finrank_ker_smGhostCharge_ge_three`). At the same
time, because $`\Omega_3` contains no matter-mode operator, it annihilates
every matter-only occupation state (`smGhostCharge_occ_matterOnly`), giving
$`\dim\ker\Omega_3 \ge 2^m` (`finrank_ker_smGhostCharge_ge_two_pow`). Whereas
for $`m = 2, 3` the matter-only lower bound ($`4` and $`8`) stays below $`11`,
at $`m = 4` it reaches $`16 > 11`, refuting any unconditional upper bound of
$`11` (`not_finrank_ker_le_eleven`) and showing that the $`11`-dimensional
kernel statement is strictly a ghost-degree-two phenomenon.
:::

:::paragraph
Moving to cohomology and positivity, the finite Standard-Model charge admits
both a choice-based contracting homotopy and a canonical finite-dimensional
formula $`P = (\Omega \upharpoonright (\ker \Omega)^\perp)^{-1} \circ
\pi_{\operatorname{im} \Omega}` (`ChapterSmBghostFormula.lean`), which
identifies the harmonic range with $`\ker\Omega \cap (\operatorname{im}\Omega)^\perp`
in the ambient Hilbert metric. `BookProof/Sm/ChapterSmQuartet.lean` proves that
no-ghost positivity is equivalent to a positive definite charge form on that
harmonic range (`smPhysicalPositivity_iff_physForm`, and
`smPhysicalPositivity_iff_parityNorms` in terms of even minus odd ghost-parity
norms). For the canonical projection metric `smPhysMetric`, positivity holds on
$`\ker\Omega`, its radical is precisely the exact subspace
$`\operatorname{im}\Omega`, and it descends to a positive definite inner
product on the cohomology (`smPhysicalPositivity_physMetric`,
`smPhysMetric_radical_eq_gauge`, `smPhysMetric_descends`,
`smPhysMetric_definite`).
:::

:::paragraph
By contrast, two tempting shortcuts fail by theorem. First, contracting the
explicit antighost sum $`b = \sum_a \beta_a` against the full charge leaves
$`\{\Omega, b\} = \sum_a G_a - \sum_{x,e} (\sum_y f_{yxe})\,\chi_x \beta_e`
(`bGhost_quartet_iff`). Its first-slot trace decomposes block-diagonally into a
gluon block depending on $`f_3`, an $`f_3`-independent weak block, a zero
hypercharge block, and zero mixed terms (`smStruct_trace_su3`,
`smStruct_trace_weak`, `smStruct_trace_hyper`, `smStruct_trace_mixed`); on weak
labels $`(9,8)` it equals $`-1` for every $`f_3`, and for trace-orthonormal
$`su(3)` generators `YangMillsSU3.sum_f_eq_trace_commutator` and
`ChapterGellMann.su3gen_firstSlot_zero_one` evaluate the $`(0,1)` gluon trace
to $`1`. Second, a parity-even contracting homotopy for an odd charge forces
$`\Omega = 0` (`BrstQuartet.even_homotopy_imp_charge_eq_zero`), and on the
six-mode doublet representation the ghost-parity operator itself cannot serve
as a no-ghost metric (`smGhostParity_not_noGhost_doublet`, using the nonzero
hypercharge action). An invariant projection can still be built by averaging
(`BrstQuartet.exists_invariant_projection`), while constructing a positive
physical metric and closed dynamics for the full interacting gauge–matter
Hamiltonian remains separate from this finite-dimensional splitting.
:::

```
#check @BookProof.SmBrstGhost.smStruct
#check @BookProof.SmBrstGhost.smStruct_antisymm
#check @BookProof.SmBrstGhost.smStruct_jacobi
#check @BookProof.SmBrstGhost.ghostCre
#check @BookProof.SmBrstGhost.ghostAnn
#check @BookProof.SmBrstGhost.smGhostCAR
#check @BookProof.SmBrstGhost.ghostNumber
#check @BookProof.SmBrstGhost.ghostNumber_occ
#check @BookProof.SmBrstGhost.fermiBilin_lie
#check @BookProof.SmBrstGhost.matterGen_lie
#check @BookProof.SmBrstGhost.matterGen_comm_ghostCre
#check @BookProof.SmBrstGhost.matterGen_comm_ghostAnn
#check @BookProof.SmBrstGhost.smBrstCharge
#check @BookProof.SmBrstGhost.smBrstCharge_nilpotent
#check @BookProof.SmBrstGhost.smGhostCharge_occ_weakPair
#check @BookProof.SmBrstGhost.finrank_ker_smGhostCharge_ge_three
#check @BookProof.SmBrstGhost.smGhostCharge_occ_matterOnly
#check @BookProof.SmBrstGhost.finrank_ker_smGhostCharge_ge_two_pow
#check @BookProof.SmBrstGhost.not_finrank_ker_le_eleven
#check @BookProof.SmGaugeRep.su2gen
#check @BookProof.SmGaugeRep.su2gen_closes
#check @BookProof.SmGaugeRep.smGenP
#check @BookProof.SmGaugeRep.smGen
#check @BookProof.SmGaugeRep.smGen_closes
#check @BookProof.SmGaugeRep.sm_brst_nilpotent_of_su3_relations
#check @BookProof.SmGaugeRep.sm_brst_nilpotent_rep
#check @BookProof.SmGaugeRep.matterGen_smGen_hyper_occ_ne_zero
#check @BookProof.SmGaugeRep.matterGen_smGen_weak_occ_ne_zero
#check @BookProof.SmGaugeRep.matterGen_smGen_weak9_occ_ne_zero
#check @BookProof.SmGaugeRep.matterGen_smGen_weak10_occ_ne_zero
#check @BookProof.SmGaugeRep.matterGen_smGen_gluon_occ_ne_zero
#check @BookProof.SmGaugeRep.matterGen_smGen_gluon1_occ_ne_zero
#check @BookProof.SmGaugeRep.matterGen_smGen_gluon2_occ_ne_zero
#check @BookProof.SmGaugeRep.matterGen_smGen_gluon3_occ_ne_zero
#check @BookProof.SmGaugeRep.matterGen_smGen_gluon4_occ_ne_zero
#check @BookProof.SmGaugeRep.matterGen_smGen_gluon5_occ_ne_zero
#check @BookProof.SmGaugeRep.matterGen_smGen_gluon6_occ_ne_zero
#check @BookProof.SmGaugeRep.matterGen_smGen_gluon7_occ_ne_zero
#check @BookProof.SmQuartet.smPhysicalPositivity_iff_physForm
#check @BookProof.SmQuartet.smPhysicalPositivity_iff_parityNorms
#check @BookProof.SmQuartet.smPhysicalPositivity_physMetric
#check @BookProof.SmQuartet.smPhysMetric_radical_eq_gauge
#check @BookProof.SmQuartet.smPhysMetric_descends
#check @BookProof.SmQuartet.smPhysMetric_definite
#check @BookProof.SmQuartet.BrstQuartet.even_homotopy_imp_charge_eq_zero
#check @BookProof.SmQuartet.BrstQuartet.exists_invariant_projection
#check @BookProof.SmQuartet.smGhostParity_not_noGhost_doublet
#check @BookProof.SmGhostRemainder.smStruct_trace_weak
#check @BookProof.SmGhostRemainder.smStruct_trace_su3
#check @BookProof.SmGhostRemainder.smStruct_trace_mixed
#check @BookProof.SmGhostRemainder.smStruct_trace_hyper
#check @BookProof.SmGhostRemainder.bGhost_quartet_iff
#check @BookProof.YangMillsSU3.sum_f_eq_trace_commutator
#check @BookProof.ChapterGellMann.su3gen_firstSlot_zero_one
```

# The BRST Charge as the Book Defines It

:::paragraph
The charge of the previous section is the abstract one, with the constraints
given as data. The manuscript itself defines the charge by a *density* —
$`\Omega(x) = \pi^\mu_a \partial_\mu \psi^\dagger_a - \pi^\mu_a f_{abc}
A_{\mu b}\psi^\dagger_c - (i/2) f_{abc}\psi^\dagger_a\psi^\dagger_b\psi_c`,
together with $`[A_{\mu a},\pi^\nu_b] = i\delta^\nu_\mu\delta_{ab}` and
$`\{\psi_a,\psi^\dagger_b\} = \delta_{ab}` — and that definition is now
implemented on the graded state space
$`\mathbb{C}[A_{\mu a}]\otimes\Lambda(\mathbb{C}^N)`: the canonical
relations hold in the realization, the bosonic operators commute with the
ghosts, and the three terms of the density are assembled into the book's
charge, with the derivative term written through the derivations
$`\partial_\mu` of the gauge algebra.
:::

:::paragraph
The decisive step is that the *Gauss law is derived, not assumed*: the
coefficient of the ghost $`\psi^\dagger_c` in the book's charge closes into
the gauge algebra, from the canonical relations, the Leibniz property of
$`\partial_\mu` and the Jacobi identity. Nilpotency $`\Omega^2 = 0` follows,
and identifying the book's charge with $`i` times the abstract charge shows
that the book's coefficient $`-i/2` of the cubic ghost term is exactly the
one nilpotency requires. On that foundation the gauge-fixing fermion
$`\Psi = i\psi_a A_{0a}` of the manuscript's Weyl-gauge section is built, the
generated term $`\{\Omega,\Psi\}` is computed in closed form — the Gauss law
contracted with $`A_0`, the ghost kinetic term, the non-abelian ghost–field
coupling — and is proved BRST invariant, which is what allows the manuscript
to add it to the Hamiltonian. On the temporal-gauge slice $`A_0 = 0` that
entire BRST-exact term vanishes — $`\{\Omega, \Psi\} = 0` — so the records of
$`h` and $`N` need no extra gauge-fixing or ghost summand (the accounting
identity `bookGfTerm_eq_zero_of_Afield0`, with the $`su(2)` and
Standard-Model instances). For pure Yang–Mills the same
identity lets the Weyl gauge work with the spatial field components only. For
quantum gravity the manuscript's three-dimensional reduction is *not* the ADM
one: the time-like vector is fixed to $`v^\mu = \delta^\mu_0`, the ghosts of
the resulting charge are constant in the timepiece, and the charge keeps the
same functional form as the four-dimensional one — explicitly different from
the ADM BRST charge. The BRST cohomology is well defined:
$`\ker\Omega / \operatorname{im}\Omega`, with $`\operatorname{im}\Omega \subseteq \ker\Omega` from
$`\Omega^2 = 0`, the gauge-fixing term preserving both subspaces so that it
descends to the quotient, and gauge-invariant observables — anything
commuting with the constraints and the ghosts — commuting with the charge,
exemplified by the Casimir of constant gauge fields. The $`su(2)` and
Standard-Model instances supply the concrete algebras, their nilpotency, and
the fact that the constraints are not the zero operator.
:::

:::paragraph
What is *not* claimed here: the local gauge algebra is modelled by a
finite-dimensional Lie algebra with derivations $`\partial_\mu` (the
manuscript's totally antisymmetric $`SU(N)` structure constants are used), so
the Gauss law is local in that algebra rather than at every point of a
continuum space; temporal $`A_0=0` fixes the multiplier and leaves the spatial
Gauss-law physical reduction to be established; the manuscript's operator
formalism uses no Faddeev–Popov
determinant and none is constructed; and, while the cohomology is defined and
shown well defined, nothing is claimed about its *size*.
:::

```
#check @BookProof.BookBrstYangMills.GaugeAlgebra
#check @BookProof.BookBrstYangMills.Afield
#check @BookProof.BookBrstYangMills.mom
#check @BookProof.BookBrstYangMills.chiOp
#check @BookProof.BookBrstYangMills.betaOp
#check @BookProof.BookBrstYangMills.bookCCR
#check @BookProof.BookBrstYangMills.bookGhostCar
#check @BookProof.BookBrstYangMills.bookOmega
#check @BookProof.BookBrstYangMills.gaussGen_bracket
#check @BookProof.BookBrstYangMills.bookOmega_eq_brstCharge
#check @BookProof.BookBrstYangMills.bookOmega_nilpotent
#check @BookProof.BookBrstYangMills.bookConstraintAlgebra
#check @BookProof.BookBrstGaugeFixing.bookGfFermion
#check @BookProof.BookBrstGaugeFixing.bookGfTerm
#check @BookProof.BookBrstGaugeFixing.bookGfTerm_eq
#check @BookProof.BookBrstGaugeFixing.bookGfTerm_brst_closed
#check @BookProof.BookBrstGaugeFixing.gfFermion_eq_zero
#check @BookProof.BookBrstGaugeFixing.bookGfFermion_eq_zero_of_Afield0
#check @BookProof.BookBrstGaugeFixing.bookGfTerm_eq_zero_of_Afield0
#check @BookProof.BookBrstGaugeFixing.physicalStates
#check @BookProof.BookBrstGaugeFixing.exactStates
#check @BookProof.BookBrstGaugeFixing.exactStates_le_physicalStates
#check @BookProof.BookBrstGaugeFixing.brstCohomology
#check @BookProof.BookBrstGaugeFixing.bookGfTerm_mem_physicalStates
#check @BookProof.BookBrstGaugeFixing.bookGfTerm_mem_exactStates
#check @BookProof.BookBrstGaugeFixing.bookOmega_comm_multOp
#check @BookProof.BookBrstGaugeFixing.casimir_bookOmega_comm
#check @BookProof.BookBrstInstances.innerDeriv_leibniz
#check @BookProof.BookBrstInstances.su2BookAlgebra
#check @BookProof.BookBrstInstances.smBookAlgebra
#check @BookProof.BookBrstInstances.su2_bookOmega_nilpotent
#check @BookProof.BookBrstInstances.sm_bookOmega_nilpotent
#check @BookProof.BookBrstInstances.su2_gaussGenPoly_ne_zero
#check @BookProof.BookBrstInstances.su2_casimir_bookOmega_comm
#check @BookProof.BookBrstInstances.su2_bookGfTerm_eq_zero_of_Afield0
#check @BookProof.BookBrstInstances.sm_bookGfTerm_eq_zero_of_Afield0
```

# Direct-Fourier Continuous-Momentum Realization (`SM-DF1`–`SM-DF5`)

:::paragraph
Four modules implement the complete direct-Fourier Standard Model in
`book.tex`'s nested-Fock formalism with no static derivative-jet coordinates
and no bosonic momentum convolutions — audited across 82 `#audit_axioms` checks
(`Work/SmMomContAudit.lean` 33/33, `Work/SmFullFormalizationAudit.lean` 49/49),
every one depending solely on `propext`, `Classical.choice`, and `Quot.sound`.
:::

## Bosonic Sector and `[W, U] = 0` (`SM-DF1`)

:::paragraph
`BookProof/Sm/ChapterSmMomCont.lean` establishes the 94-form bosonic model
`smMomContModel P : Model 43 40 94` on $`L^2(\mathbb{R}^3_k \times \mathbb{R}^{40}_Q)`:
exact $`[W_r, U_r] = 0` splitting for the gluon, weak, and realified Higgs
covariant-derivative squares, unconditional inner and outer ESA, Friedrichs and
Stone-flow conservation $`\Gamma(e^{-it h_F}) = e^{-it (d\Gamma(h))_F}`, window
solve convergence, the Tier-2 bosonic outer floor, and the contrasting
unbroken-$`U(1)_{\mathrm{em}}` photon dispersion and IR gaplessness.
:::

```
#check @BookProof.SmMomCont.smG_mag_sq_split
#check @BookProof.SmMomCont.smW_mag_sq_split
#check @BookProof.SmMomCont.smHiggs_covD_sq_split
#check @BookProof.SmMomCont.smMomCont_inner_esa
#check @BookProof.SmMomCont.smMomCont_outer_esa
#check @BookProof.SmMomCont.smMomCont_outerStoneFlow_eq_gammaBosonic
#check @BookProof.SmMomCont.smMomCont_window_solve_convergence
#check @BookProof.SmMomCont.smMomCont_mehler_sirk
#check @BookProof.SmMomCont.smMomCont_gluon_inner_gap
#check @BookProof.SmMomCont.smMomCont_weak_inner_gap
#check @BookProof.SmMomCont.smMomCont_bosonic_closure_floor
#check @BookProof.SmMomCont.smMomCont_bosonic_outer_gap
#check @BookProof.SmMomCont.smMomCont_photon_dispersion
#check @BookProof.SmMomCont.smMomCont_photon_ir_no_gap
```

## Coupled Abstract-`C` Faris–Lavine ESA (`SM-DF2`)

:::paragraph
`BookProof/Sm/ChapterSmMomContFullEsa.lean` proves unconditional Faris–Lavine
ESA for the coupled continuous-momentum SM operator against $`N_B^{\mathrm{cont}}
\otimes I` in three layers (generic `Model d k r`, abstract `CoupledScalarData`,
and concrete `smMomContModel P` coupled to `FermiFock 96` and its `EvenOcc` /
`OddOcc` parity sectors).
:::

```
#check @BookProof.SmMomContFullEsa.modelFlN_esa
#check @BookProof.SmMomContFullEsa.coupledFull_h_esa
#check @BookProof.SmMomContFullEsa.coupledFull_inner_flow
#check @BookProof.SmMomContFullEsa.coupledFull_dGamma_esa
#check @BookProof.SmMomContFullEsa.smMomFlN_esa
#check @BookProof.SmMomContFullEsa.smMom_k_comm_flN
#check @BookProof.SmMomContFullEsa.smMom_q_comm_flN
#check @BookProof.SmMomContFullEsa.smMomContFull_h_esa
#check @BookProof.SmMomContFullEsa.smMomContFull_dGamma_esa
#check @BookProof.SmMomContFullEsa.fermiOpMatrix_hermitian
#check @BookProof.SmMomContFullEsa.sm96_momCont_h_esa
#check @BookProof.SmMomContFullEsa.sm96_momCont_dGamma_esa
#check @BookProof.SmMomContFullEsa.sm96_momCont_even_esa
#check @BookProof.SmMomContFullEsa.sm96_momCont_odd_esa
#check @BookProof.SmMomContFullEsa.sm96_momCont_even_dGamma_esa
#check @BookProof.SmMomContFullEsa.sm96_momCont_odd_dGamma_esa
```

## Concrete 96-Mode Couplings, Negative-Dirac Unboundedness, and Graded Outer Lift (`SM-DF2`–`SM-DF3`)

:::paragraph
`BookProof/Sm/ChapterSmGradedFockEsa.lean` replaces the abstract coupling
matrices `C` with the *concrete* 96-mode, 3-generation Standard Model one-particle
Dirac, gluon, weak, hypercharge, and Yukawa operators (including the three
right-handed neutrinos and zero Majorana terms), proves every block Hermitian,
and establishes unconditional ESA, Stone flow, and even/odd parity-sector ESA.
:::

:::paragraph
*Why unboundedness below does not break unitary evolution.* Because the spatial
Dirac term $`\sum_{j=1}^3 k_j \otimes \alpha^j` is linear in the momentum
$`\vec{k}` and $`\alpha^3` has negative-helicity eigenvalues, sending
$`k_3 \to \pm\infty` drives the energy of occupied negative-helicity states to
$`-\infty` (`card_negHelicityOcc`, `smDiracMatrix_z_negHelicity`,
`smPhysical96_freeDirac_unbounded_below`). In naive treatments one might fear
that an unbounded-below operator lacks a unique time evolution. Here the
Faris–Lavine criterion uses the *positive* bosonic comparison operator
$`N_B^{\mathrm{cont}} \otimes I` — which commutes identically with $`k_j` — so
uniqueness of the self-adjoint extension and unitary time evolution hold
*without* semiboundedness. Finally, combining the even and odd sectors into the
single Koszul-signed mixed graded outer Fock space
$`\Gamma^s(\mathcal{H}_{\mathrm{even}}) \otimes \Gamma^a(\mathcal{H}_{\mathrm{odd}})`
yields `smPhysical96_gradedOuter_esa` and `smPhysical96_gradedOuter_stone_flow`,
while preserving exact outer-vacuum annihilation (`dGammaGraded_vacuum_annihilation`)
and the shift law (`dGammaGraded_shift_law`).
:::

```
#check @BookProof.SmGradedFockEsa.smDirac1P_hermitian
#check @BookProof.SmGradedFockEsa.smGluon1P_hermitian
#check @BookProof.SmGradedFockEsa.smWeak1P_hermitian
#check @BookProof.SmGradedFockEsa.smHyper1P_hermitian
#check @BookProof.SmGradedFockEsa.smYukawa1P_hermitian
#check @BookProof.SmGradedFockEsa.smField1P_hermitian
#check @BookProof.SmGradedFockEsa.smPhysical96_momCont_h_esa
#check @BookProof.SmGradedFockEsa.smPhysical96_momCont_inner_flow
#check @BookProof.SmGradedFockEsa.smPhysical96_momCont_dGamma_esa
#check @BookProof.SmGradedFockEsa.smPhysical96_momCont_even_esa
#check @BookProof.SmGradedFockEsa.smPhysical96_momCont_odd_esa
#check @BookProof.SmGradedFockEsa.card_negHelicityOcc
#check @BookProof.SmGradedFockEsa.smDiracMatrix_z_negHelicity
#check @BookProof.SmGradedFockEsa.smPhysical96_freeDirac_unbounded_below
#check @BookProof.SmGradedFockEsa.dGammaGraded_esa
#check @BookProof.SmGradedFockEsa.dGammaGraded_stone_flow
#check @BookProof.SmGradedFockEsa.dGammaGraded_vacuum_annihilation
#check @BookProof.SmGradedFockEsa.dGammaGraded_shift_law
#check @BookProof.SmGradedFockEsa.koszulSwapSign_symm
#check @BookProof.SmGradedFockEsa.koszulSwapSign_sq
#check @BookProof.SmGradedFockEsa.smPhysical96_gradedOuter_esa
#check @BookProof.SmGradedFockEsa.smPhysical96_gradedOuter_stone_flow
```

## Momentum Constraint, Gauge Boundary, and Sectorwise Mass-Gap Dichotomy (`SM-DF4`–`SM-DF5`)

:::paragraph
`BookProof/Sm/ChapterSmExistenceUniqueness.lean` brings together the three
structural pillars that mirror Yang–Mills and $`\lambda\phi^4` inside the full
Standard Model:
:::

1. *Center-of-mass momentum constraint and $`\vec{k} \to \vec{0}` limit.*
   Spatial translations commute unconditionally with both inner and outer Stone
   flows (`smMomContTranslationU_comm_innerStoneFlow`,
   `smMomContOuterTranslationU_comm_outerStoneFlow`). No nonzero $`L^2` vector
   or pure projector is translation-invariant, and constant-in-$`\vec{k}` plane
   waves fail square integrability; finite-weight `DensityMix` ensembles restore
   exact return-amplitude invariance (`smTranslationMix_return_amplitude_eq`),
   and bounded continuous-in-$`\vec{k}` observables converge to their direct
   rest-frame $`\vec{k} = \vec{0}` value
   (`smMomCont_k0_bounded_continuous_observable_limit`).
2. *Sharp local-vs-global gauge boundary.* Exactly as in QED vs. QYM, the
   abelian hypercharge local Gauss generator commutes identically with the
   operator (`smMomCont_hypercharge_local_gauss_comm`), whereas non-abelian
   gluon and weak local shifts fail to commute
   (`smMomCont_gluon_local_shift_not_comm`, `smMomCont_weak_local_shift_not_comm`).
   On the 163-coordinate algebraic jet core, the analogue of QYM's obstruction
   holds as well (`sm163_not_hamControlsChargeOnCore`).
3. *Headline sectorwise mass-gap dichotomy.* The Standard Model never has a
   universal positive gap across all sectors. Instead, compact-resolvent
   Friedrichs spectral theory (`isCompactOperator_formExt_of_quadOp_le`,
   `compact_friedrichs_discrete_excitation_gap`) proves strictly positive
   rest-frame ($`\vec{k} = \vec{0}`) excitation gaps for the radial Higgs
   sector (`sm_higgs_k0_excitation_gap`), the closed $`SU(3)_C` colour-singlet
   QCD sector (`sm_qcd_k0_singlet_mass_gap`, `sm_qcd_k0_excitation_gap`), and
   the closed $`SU(2)_L` weak-singlet sector (`sm_weak_k0_singlet_mass_gap`,
   `sm_weak_k0_excitation_gap`) — while the unbroken $`U(1)_{\mathrm{em}}` photon
   remains *provably gapless*. `sm_sector_mass_gap_dichotomy` packages all four
   sectors in a single theorem.

```
#check @BookProof.SmExistenceUniqueness.smMomContTranslationU_comm_innerStoneFlow
#check @BookProof.SmExistenceUniqueness.smMomContOuterTranslationU_comm_outerStoneFlow
#check @BookProof.SmExistenceUniqueness.smTranslationMix_return_amplitude_eq
#check @BookProof.SmExistenceUniqueness.smMomCont_no_translation_invariant_nonzero_vector
#check @BookProof.SmExistenceUniqueness.smMomCont_pure_projector_not_translation_invariant
#check @BookProof.SmExistenceUniqueness.smMomCont_const_k_not_square_integrable
#check @BookProof.SmExistenceUniqueness.smMomCont_k0_bounded_continuous_observable_limit
#check @BookProof.SmExistenceUniqueness.smMomCont_hypercharge_local_gauss_comm
#check @BookProof.SmExistenceUniqueness.smMomCont_gluon_local_shift_not_comm
#check @BookProof.SmExistenceUniqueness.smMomCont_weak_local_shift_not_comm
#check @BookProof.SmExistenceUniqueness.sm163_not_hamControlsChargeOnCore
#check @BookProof.SmExistenceUniqueness.isCompactOperator_formExt_of_quadOp_le
#check @BookProof.SmExistenceUniqueness.compact_friedrichs_discrete_excitation_gap
#check @BookProof.SmExistenceUniqueness.sm_higgs_k0_excitation_gap
#check @BookProof.SmExistenceUniqueness.isClosed_smColorSingletSubspace
#check @BookProof.SmExistenceUniqueness.isClosed_smWeakSingletSubspace
#check @BookProof.SmExistenceUniqueness.sm_qcd_k0_singlet_mass_gap
#check @BookProof.SmExistenceUniqueness.sm_weak_k0_singlet_mass_gap
#check @BookProof.SmExistenceUniqueness.sm_qcd_k0_excitation_gap
#check @BookProof.SmExistenceUniqueness.sm_weak_k0_excitation_gap
#check @BookProof.SmExistenceUniqueness.sm_sector_mass_gap_dichotomy
```

# What Is Not Claimed

:::paragraph
Both essential self-adjointness of the bosonic one-particle operator and the
potential self-bound behind the normal-form relative bound are now proved
unconditionally. The direct-Fourier realization (`SM-DF1`–`SM-DF5`) is now
complete across `ChapterSmMomCont.lean`, `ChapterSmMomContFullEsa.lean`,
`ChapterSmGradedFockEsa.lean`, and `ChapterSmExistenceUniqueness.lean` (82
audited theorems strictly under `propext`, `Classical.choice`, `Quot.sound`),
covering `[W_r, U_r] = 0`, concrete 3-generation Dirac/gauge/Yukawa couplings
(including $`3\,\nu_R`), explicit negative-Dirac unboundedness below, the single
Koszul-signed mixed graded outer lift $`\Gamma^s \otimes \Gamma^a`,
center-of-mass `DensityMix` translation invariance and the $`\vec{k} \to \vec{0}`
observable limit, global $`SU(3)_C \times SU(2)_L \times U(1)_Y` singlets and
the local-vs-global gauge boundary, and the sectorwise rest-frame mass-gap
dichotomy (`sm_sector_mass_gap_dichotomy`). On the 163-coordinate E1 baseline,
`sm_h_esa`, `sm_dGamma_esa`, `exists_potSelfBound_sm`, and
`smNormalForm_esd_iff_parity_sectors` remain verified.
:::

:::paragraph
The boundaries of this chapter are equally explicit. First, the continuum
unbounded BRST cohomology physical inner product (beyond the finite-dimensional
algebraic and canonical-harmonic quotients proved above) and live Rust
`ShiftInvert` dyadic certificates for the complete coupled direct-Fourier
operator (resolving `N11`) remain open (`SMN-DF1`–`SMN-DF4` in
`unfer/docs/SM_RESEARCH_PLAN.md`). Second, Majorana masses and the see-saw,
dynamical electroweak symmetry breaking (beyond the static Higgs potential,
Goldstone flatness, radial curvature, and broken-generator mass form), and
measured CKM/PMNS parameters are not claimed here. Third, the formally distinct
Tier-4 Clay/OS 4D continuum Standard Model — full local 4D $`O(4)` Euclidean
covariance across all frames, non-perturbative chiral gauge measure and anomaly
cancellation, and UV triviality of $`U(1)_Y` and $`\lambda\phi^4` — remains
strictly separate and open.
:::
