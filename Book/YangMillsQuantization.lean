import VersoManual

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "Quantization Due to Time-Evolution: Yang–Mills and Classical Statistical Field Theory" =>
%%%
tag := "quantization-time-evolution"
%%%

# Orientation and Status

:::paragraph
This chapter develops the Yang–Mills quantization programme in the Standard-Model thread of Part V. It sits after {ref "real-representations"}[real representations] and {ref "physical-parity"}[physical parity], draws on {ref "gauge-symmetry"}[the gauge-symmetry chapter], {ref "free-field"}[the free-field chapter], and {ref "second-quantization-esa"}[the second-quantization transfer chapter], and leads directly into {ref "gribov-ambiguity"}[Timepiece and the Gribov ambiguity].
:::

The chapter follows a clean, forward progression from motivation and framework clarity to full operator-theoretic and spectral results:

1. *The Problem* — why naive infinite-dimensional Lebesgue path integrals fail, why a gauge-variant Gaussian measure with gauge-invariant observables forces the *in-in* scattering picture and rules out spontaneous gauge-symmetry breaking (Elitzur's theorem), and how the canonical Weyl relations emerge from unitary time-evolution via the Trotter product formula.
2. *Mainstream Yang–Mills vs. the Nested-Fock Formalism of `book.tex`* — why `book.tex`'s decoupled inner space $`L^2(\mathbb{R}^3_x \times \mathbb{R}^{3 N_c}_A)` kills the cubic cross term $`[W_{ia}, U_{ia}] = 0` so a direct 3D Fourier transform gives $`h_{\mathrm{QYM}}^{\mathrm{cont}}(\vec{k}, A) = h_0 + g^2 V_4` (`ymMomContModel`) *with no convolution and no 72 static derivative-jet coordinates*, how the three QYM arenas stay strictly separated, and the *four-tier mass-gap hierarchy*.
3. *SU(3) Structure Constants, Field Strength, Weyl Relations, and BRST* — the algebraic core: Gell-Mann generators, the non-abelian commutator field strength and Bianchi identity, the Heisenberg/Weyl CCR, the nilpotent BRST charge on graded ghost factors, and positivity of the Weyl-gauge Hamiltonian.
4. *Field-Space Realization, Mehler Bridge, and Non-Abelian ESA* — concrete realization on the product Hermite core of $`L^2(\mathbb{R}^{99})`, the unitary Mehler bridge to Lebesgue space, the unconditional Friedrichs extension and Hashimoto/SIRK selection, and unconditional essential self-adjointness (`ym_h_esa`, `ym_dGamma_esa`) for arbitrary real structure constants.
5. *Tensor and Symmetric Fock Second Quantization and the Occupation Basis* — bosonic, fermionic, and graded Fock spaces, the product-flow bridge $`\Gamma(e^{-itA}) \leftrightarrow d\Gamma(-iA)` on both the full tensor Fock space and the symmetric sector, the multinomial occupation-basis isometry `sectorIsometryGen` alongside the basis-free finite-support sector, and the countable occupation/Fock isometry `fockEquivHbosonicFock : ℓ²(Conf) ≃ₗᵢ hbosonicFock (L²(ℝ⁹⁹))` (`ChapterYangMillsFockOccupation.lean`; the completed symmetric Fock space is used because the algebraic `bosonicFock` is incomplete). The non-diagonal `dΓ(A)` lift is proved in `ChapterYangMillsFockOccupationLift.lean`: `fockEquivHbosonicFock e` identifies `lpFiniteModes Conf` with the completed symmetric-Fock domain, intertwines `dGammaOp (ymFockCol e fabc)` with `hbosonicFockOp Hs99 D99 (A99 fabc)`, and yields essential self-adjointness on `lpFiniteModes Conf` (`ymFockCol_esa_of_hbosonic`).
6. *The Weighted-Commutator Gate Dichotomy* — the degree-compatible Gram–Schmidt/Hermite bridge (`coreBasis_eq_hermBasisN`) and the exact split of the $`(\deg + 1)^2` weighted commutator gate: *proved* for symmetric structure constants (which reduce identically to the abelian pure-curl operator) and *refuted* on a quartic row for asymmetric non-abelian constants.
7. *Gauss Flow, the `idxD` and `HamControlsChargeOnCore` Refutations, and Classical Packet Comparison Controls* — the residual colour-rotation flow identified with Stone's unitary group (`gaussFlowOp_eq_stoneU`), the refutations of per-monomial domination (`not_monomialDomination`) and `HamControlsChargeOnCore` (`not_hamControlsChargeOnCore`) on the `99`-coordinate jet core, and classical three-profile magnetic packet comparison controls.
8. *Arbitrary SU(N) Symmetry, Colour Flows, and the Local-vs-Global Boundary* — generalized Gell-Mann generators for all $`N \ge 2`, unconditional global colour-rotation Stone/PVM commutation, and the sharp abelian-vs-nonabelian local-shift boundary on decoupled `(k, A)`.
9. *Unconditional Unshifted Ground-Energy Floor (Tier 2: Bilinear Slicing)* — `bilinear_slice_lower_bound` giving $`\lambda_0(h) \ge \mu > 0` above empty $`\Omega_{\mathrm{out}}` for both `ymMomContModel` (`su2MomCont_outer_gap` with $`\mu = (g^2/32)^{1/3}`) and `99`-coord `ymHamiltonian` (`ym_ritzInf_pos_iff_not_symm`, `ym_fock_mass_gap_unconditional`).
10. *Existence, Uniqueness, Momentum Constraint, and BRST Descent* — `suN`/`su2`/`su3_ymMomCont_existence_and_uniqueness`, unconditional $`\Gamma(e^{-it h_F}) = e^{-it (d\Gamma(h))_F}` with $`n`-Universe return factorization, spatial translations and Dirac's $`L^2` obstructions, finite-weight `DensityMix` invariance, the general bounded continuous-in-$`\vec{k}` observable limit (`ymMomCont_k0_bounded_continuous_observable_limit`), closed global-$`SU(N)` singlet subspaces, and unique BRST cohomology Hamiltonian descent.
11. *Unconditional Rest-Frame Excitation Mass Gap for All SU(N) (Tier 3)* — rest-frame $`\vec{k} = \vec{0}` concentration and full-vector $`\vec{q} \to \vec{0}` strong-resolvent continuity, Simon's confining bound and Rellich compact resolvent, elementary positivity improving of $`(H + 1)^{-1}` (no Brownian motion, Feynman–Kac, or Trotter formula), simple real colour-invariant ground state, unconditional $`M_{\mathrm{phys}}(g) = \lambda_1(h(\vec{0})) - \lambda_0(h(\vec{0})) > 0` with global-$`SU(N)` singlet inheritance and PVM spectral gap for all $`N \ge 2`, $`g \neq 0` (including explicit `SU(2)` and `SU(3)` specializations), Lüscher $`g^{2/3}` scaling and glueball seeds, and finite-core dyadic SIRK witnesses.
12. *Summary and Honest Boundaries* — the four-tier status separating what is machine-checked without `sorry` from quantitative infinite-space SIRK bounds (`SM7`/`Y15b`/`YA8(a)-(b)`) and the formally distinct Clay/OS 4D continuum Yang–Mills Millennium statement.

:::paragraph
The proofs live in `BookProof/ChapterQuantizationWeyl.lean`, `BookProof/ChapterGaugeVariantVanishing.lean`, `BookProof/ChapterGellMann.lean`, `BookProof/ChapterYangMillsBianchi.lean`, `BookProof/FieldStrength/ChapterYangMillsFieldStrength.lean`, `BookProof/ChapterBRSTNilpotent.lean`, `BookProof/ChapterGhostField.lean`, `BookProof/ChapterSuperBracket.lean`, `BookProof/ChapterGradedFock.lean`, `BookProof/ChapterGradedFriedrichs.lean`, `BookProof/ChapterGradedHashimoto.lean`, `BookProof/Toolbox/` (`ChapterWeylHamiltonian`, `ChapterFriedrichsExtension`, `ChapterFriedrichsFormGap`, `ChapterHermiteFunctions`, `ChapterHermiteProductCore`, `ChapterFockSecondQuantization`, `ChapterFermionFock`, `ChapterStoneBridge`, `ChapterStoneFlows`, `ChapterDegreeEnumeration`, `ChapterHermiteBridgePhases`, `ChapterHermiteGalerkinFriedrichs`), `BookProof/Sirk/` (`ChapterRitzCertificate`, `ChapterTempleSeparationNecessary`), and the `BookProof/Qym/` modules (`ChapterYangMillsSU3`, `ChapterYangMillsHermite`, `ChapterYangMillsMehlerBridge`, `ChapterYangMillsMehlerLp`, `ChapterYangMillsMehlerProduct`, `ChapterYangMillsFriedrichs`, `ChapterYangMillsFriedrichsLimit`, `ChapterYangMillsNonAbelianEsa`, `ChapterYangMillsAbelianNoGap`, `ChapterYangMillsFockGapChain`, `ChapterYangMillsFockSymmetric`, `ChapterYangMillsSecondQuantizationFock`, `ChapterYangMillsSecondQuantizationSymmetricFock`, `ChapterYangMillsSecondQuantization99`, `ChapterYangMillsOccupationBasis`, `ChapterYangMillsOccupationBasisFree`, `ChapterYangMillsCoreBasisGates`, `ChapterYangMillsCoreComparison`, `ChapterYangMillsSingleSlotRow`, `ChapterYangMillsAbelianGate`, `ChapterYangMillsQuarticGateRefutation`, `ChapterYangMillsGaussRotationFlow`, `ChapterYangMillsGaussGenerator`, `ChapterYangMillsIdxDBound`, `ChapterYangMillsGaussDominationBoundary`, `ChapterYangMillsPacketFloor`, `ChapterYangMillsPacketCharge`, `ChapterYangMillsMomCont`, `ChapterYangMillsMomContGap`, `ChapterYangMillsSUNSymmetry`, `ChapterYangMillsSUNFlow`, `ChapterYangMillsExistenceUniqueness`, `ChapterYangMillsK0ExcitationGap`, `ChapterYangMillsK0FreeResolvent`, `ChapterYangMillsK0MassGap`, `ChapterYangMillsLuscherScaling`, `ChapterYangMillsGlueballSeeds`, `ChapterYangMillsResolventBudget`, `ChapterYangMillsExcitationGapCert`).
:::

# The Problem

:::paragraph
Quantum Yang–Mills theory, classical statistical field theory with non-polynomial Hamiltonians (such as general-relativistic statistical mechanics), and quantum gravity all face severe mathematical obstructions when formulated via formal infinite-dimensional Feynman path integrals. The Timepiece programme replaces that formal integral with a class of statistical field theories in which the probability distribution over infinite-dimensional phase space is parametrized by a wave-function in a Fock space—even for classical statistical mechanics and non-polynomial interactions—and gauge symmetries are formulated through algebraic ideals.
:::

## Gauge-Variant Gaussian Measures and In-In Scattering

:::paragraph
A naive path integral attempts to construct a gauge-invariant vacuum state by integrating against an infinite-dimensional translation-invariant, $`\sigma`-finite (Lebesgue-like) measure on field configurations. As proved in {ref "free-field"}[the free-field chapter], no such infinite-dimensional Lebesgue measure exists, which renders the naive notion of a gauge-invariant path-integral vacuum mathematically inconsistent. By contrast, a *gauge-variant* probability measure—such as a Gaussian (Mehler) measure on field space—is completely rigorous in infinite dimensions.
:::

:::paragraph
Because the cyclic wave-function necessarily breaks gauge invariance while physical observables are strictly gauge-invariant (from which gauge potentials can in principle be reconstructed up to equivalence), scattering and expectation calculations take place naturally in the *in-in* formalism. Any bounded normal observable admits a spectral resolution built from gauge-invariant operators acting on the cyclic initial state, so the complex amplitudes of the usual in-out formalism can be written as in-in expectation values. Complex amplitudes remain essential: they allow constant shifts of the center-of-mass energy without changing local commutators, preserving compatibility with Poincaré covariance in massive positive-energy sectors.
:::

## No Spontaneous Breaking of Gauge Symmetry (Elitzur)

:::paragraph
Even though the cyclic wave-function breaks gauge symmetry, there is *no* spontaneous symmetry breaking of either the full local gauge group or its global gauge remnant. In any gauge-invariant state $`\psi`, every operator $`O` that transforms covariantly with a non-trivial scalar factor $`\chi(g) \neq 1` under some gauge unitary $`U(g)` has identically vanishing expectation value:
:::

$$`\langle \psi, O \psi \rangle = \langle U(g)\psi, O U(g)\psi \rangle = \chi(g)\,\langle \psi, O \psi \rangle \implies \langle \psi, O \psi \rangle = 0.`

:::paragraph
By contrast, gauge-invariant operators commuting with $`U(g)`—such as Casimir invariants of global colour charges—have identical expectation values across every gauge copy $`U(g)\psi` and define genuine observables on gauge orbits. (A phase diagram may still respond to boundary conditions at spatial infinity, as in the Higgs mechanism, without violating the vanishing of gauge-variant one-point functions.) This Elitzur-type dichotomy is formalized unconditionally in `BookProof.ChapterGaugeVariantVanishing`:
:::

```
#check @BookProof.ChapterGaugeVariantVanishing.expectation_gauge_variant_eq_zero
#check @BookProof.ChapterGaugeVariantVanishing.no_spontaneous_gauge_symmetry_breaking
#check @BookProof.ChapterGaugeVariantVanishing.expectation_gauge_invariant_operator
```

## Quantization Arises from Time-Evolution: The Trotter Derivation

:::paragraph
The manuscript's central thesis is that canonical quantization is not an independent physical postulate, but an algebraic consequence of unitary time-evolution acting on an initially commutative algebra of observables. Time-ordering along an evolution parameter turns a commuting family of observables at separate times into a non-commuting algebra acting on a single time slice of the wave-function.
:::

:::paragraph
To see this concretely for a particle Hamiltonian $`H = p^2 + V(x)` with unitary step $`U(\epsilon) = e^{i\epsilon(p^2 + V(x))}`, work with the bounded Weyl observable $`F(a) = U(a) e^{ix} U^\dagger(a)` (avoiding domain issues of the unbounded position operator $`x`). Using the Trotter product formula for self-adjoint operators $`A, B`,
:::

$$`e^{i\epsilon A} e^{i\epsilon B} = e^{i\epsilon(A + B) - \frac{\epsilon^2}{2}[A, B] + i\mathcal{O}(\epsilon^3)},`

:::paragraph
setting $`\epsilon = 1/n` yields
:::

$$`e^{i\epsilon A} e^{iB} e^{-i\epsilon A} = \bigl(e^{i\epsilon A} e^{i\epsilon B} e^{-i\epsilon A}\bigr)^n = e^{iB - \epsilon[A,B] + i\mathcal{O}(\epsilon^2)}.`

:::paragraph
For a non-commutative observable algebra, the exponential covariant time-derivative of $`F` is defined via repeated Trotter steps:
:::

$$`\lim_{\epsilon \to 0} \lim_{n \to \infty} \Bigl(F^{\frac{1}{n\epsilon}}(0)\,\bigl(F^{\frac{1}{n\epsilon}}(\epsilon)\bigr)^\dagger\Bigr)^n = \lim_{\epsilon \to 0} \lim_{n \to \infty} \Bigl(e^{i\frac{1}{n\epsilon}x}\, U(\epsilon)\, e^{-i\frac{1}{n\epsilon}x}\, U^\dagger(\epsilon)\Bigr)^n.`

:::paragraph
Because $`V(x)` commutes with $`e^{ix}`, only the kinetic generator $`p^2` fails to commute with $`x` inside the inner product: conjugating $`e^{i\epsilon p^2}` by $`e^{\pm i x/(n\epsilon)}` extracts the commutator $`[x, p^2]` to order $`1/n` (producing $`e^{i p}` under the manuscript's $`\frac{1}{2}`-absorbed kinetic normalization, or $`e^{2ip}` if $`H = p^2 + V(x)` with $`[x,p] = i`). Raising that step to the $`n`-th power and taking $`n \to \infty`, $`\epsilon \to 0` recovers the bounded Weyl operator $`e^{ip}` directly from time-evolution, and $`e^{ia x}`, $`e^{ib p}` automatically satisfy the Weyl relations. The same mechanism extends directly to fermionic, ghost, and gauge degrees of freedom.
:::

# Mainstream Yang–Mills vs. the Nested-Fock Formalism of `book.tex`

:::paragraph
Much confusion about Yang–Mills existence, renormalization, and the mass gap stems from conflating *mainstream* quantum Yang–Mills with the *nested-Fock / Mehler* formulation in `book.tex`. In mainstream QFT, the gauge potential $`A_i^a(x)` is treated as an operator-valued distribution at every spacetime point, so products of fields and spatial derivatives require lattice or UV regularization, momentum-space convolutions, and renormalization of vacuum divergences. In `book.tex`, probability distributions over field configurations are parametrized by a wave-function in a *nested Fock space* $`\Gamma^s(H_{\mathrm{inner}})` (or the graded product $`\Gamma^s \otimes \Gamma^a` with ghosts), where the inner Hilbert space $`H_{\mathrm{inner}}` carries continuous coordinates $`(x, A)` (or $`(\vec{k}, A)` after Fourier transform), and the outer Hamiltonian is a *single quadratic lift* $`H = d\Gamma(h) = \sum_{i,j} h_{ij} C^\dagger(e_i) A(e_j)` with creation on the left and annihilation on the right (`book.tex`'s Quadratic Ordering).
:::

## Why Spatial Derivatives Need No Convolution (`[W, U] = 0`)

:::paragraph
On `book.tex`'s decoupled inner Hilbert space $`L^2(\mathbb{R}^3_x \times \mathbb{R}^{3 N_c}_A)`, spatial coordinates $`x_j` and field amplitudes $`A_{k a}` are independent variables: $`[\partial_{x_j}, A_{k a}] = 0` and $`\partial_{x_j}^\dagger = -\partial_{x_j}`. Splitting the Weyl-gauge magnetic field $`B_{i a} = U_{i a} + W_{i a}` into the anti-Hermitian linear curl $`U_{i a} = \varepsilon_{ijk}\partial_{x_j} A_{k a}` ($`U_{i a}^\dagger = -U_{i a}`) and the Hermitian quadratic commutator $`W_{i a} = -\tfrac{g}{2}\varepsilon_{ijk} f_{abc} A_{j b} A_{k c}` ($`W_{i a}^\dagger = +W_{i a}`) eliminates the cubic cross term identically:
:::

$$`\frac{1}{2} B_{i a}^\dagger B_{i a} = \frac{1}{2}(-U_{i a} + W_{i a})(U_{i a} + W_{i a}) = \frac{1}{2} U_{i a}^\dagger U_{i a} + \frac{1}{2} W_{i a}^2 + \underbrace{\frac{1}{2}[W_{i a}, U_{i a}]}_{=\,0}.`

:::paragraph
Spatial derivatives therefore enter *strictly quadratically*. Applying the direct 3D unitary Fourier transform $`\mathcal{F}_x` ($`\partial_{x_j} \mapsto i k_j`) produces the continuous-momentum operator `ymMomContModel` directly — *without any momentum-space convolution and without 72 static derivative-jet coordinates*:
:::

$$`h_{\mathrm{QYM}}^{\mathrm{cont}}(\vec{k}, A) = \frac{1}{2}\sum_{j,a}\pi_{j a}^2 + \frac{1}{2}\sum_a |\vec{k} \times \vec{A}_a|^2 + \frac{g^2}{8}\sum_{i,a}\bigl(\varepsilon_{ijk} f_{abc} A_{j b} A_{k c}\bigr)^2 = h_0 + g^2 V_4.`

## Three Separated QYM Arenas

:::paragraph
Throughout the rest of this chapter and the companion chapters, three distinct QYM operators are kept strictly separated so that a theorem or negative control about one is never misread as a statement about another:
:::

| Arena | Hilbert space | Exact role in the programme |
| :--- | :--- | :--- |
| *Direct-Fourier `ymMomContModel`* (primary continuum-momentum operator) | $`L^2(\mathbb{R}^3_k \times \mathbb{R}^{3 N_c}_A)` (`12` coords for $`SU(2)`, `27` for $`SU(3)`) | Exact direct 3D Fourier transform of decoupled $`(x, A)` Weyl-gauge QYM: zero convolution, zero derivative-jet coordinates; primary arena for existence, uniqueness, momentum-constraint limit, and rest-frame ($`\vec{k} = \vec{0}`) excitation gap. |
| *First-order jet `ymHamiltonian`* | $`L^2(\mathbb{R}^{99} \times \mathbb{Z}_2^{31})` (`3` space + `24` fields + `72` derivative coords + ghosts) | Algebraic jet-space realization matching `book.tex`'s explicit $`\mathbb{R}^{99}` presentation; proves `ym_h_esa`, `ym_bosonicFock_esa`, and `ymHamiltonian_inner_gap`, while refuting `not_monomialDomination` and `not_hamControlsChargeOnCore`. |
| *Classical spatial-profile comparison controls* | Finite packet profiles (`ChapterYangMillsPacketFloor`, {ref "yang-mills-spectators"}[Two spectator modes]) | Diagnostic coordinate-space / transverse-chart controls testing widening $`1/L` scaling, gauge-orbit projections, and two-mode magnetic floors — *not* the primary nested-Fock QYM operator of `book.tex`. |

## The Four-Tier Mass-Gap Hierarchy

:::paragraph
Because an outer vacuum $`\Omega_{\mathrm{out}}` represents *zero* physical Universes rather than the ground state of a single Universe, four logically distinct statements must never be conflated:
:::

1. *Tier 1 — Empty outer vacuum $`\Omega_{\mathrm{out}}` ($`n = 0`, zero physical Universes):* $`d\Gamma(h)\Omega_{\mathrm{out}} = 0` holds identically for every $`h` because every term ends in an outer annihilator.
2. *Tier 2 — Unshifted 1-Universe ground-energy floor $`\lambda_0(h) \ge \mu > 0` (`Y2`/`U4`):* *PROVED unconditionally* in `ChapterYangMillsMomContGap.lean` for both `ymMomContModel` (`su2MomCont_outer_gap` with $`\mu = (g^2/32)^{1/3}`, `su3MomCont_outer_gap`) and `99`-coord `ymHamiltonian` (`ym_ritzInf_pos_iff_not_symm`, `ym_fock_mass_gap_unconditional`). Separating empty $`\Omega_{\mathrm{out}}` from $`n = 1`, this floor cancels if one shifts $`h_{\mathrm{phys}} = h - \lambda_0(h) I` to set the 1-Universe ground energy to $`0`.
3. *Tier 3 — Physical 1-Universe rest-frame ($`\vec{k} = \vec{0}`) excitation mass gap $`M_{\mathrm{phys}}(g) = \lambda_1(h(\vec{0})) - \lambda_0(h(\vec{0})) > 0`:* Strictly invariant under constant shifts $`h \mapsto h + c I`! Its *qualitative positivity is PROVED unconditionally (2026-12-25) for all $`SU(N)` ($`N \ge 2`, $`g \neq 0`)* — including explicit $`SU(2)` and $`SU(3)` specializations, global-$`SU(N)` colour-singlet inheritance, and PVM spectral gap — in `ChapterYangMillsK0ExcitationGap.lean`, `ChapterYangMillsK0FreeResolvent.lean`, and `ChapterYangMillsK0MassGap.lean` (audited in `Work/YangMillsK0MassGapAudit.lean`, no Brownian motion, Feynman–Kac, or Trotter formula). *Quantitative infinite-space SIRK lower bounds* (`SM7`/`Y15b`/`YA8(a)-(b)`) beyond finite-core dyadic witnesses (`ChapterYangMillsExcitationGapCert.lean`) remain separate and *open*.
4. *Tier 4 — Formally distinct Clay/OS 4D continuum Yang–Mills Millennium statement:* Requires local 4D $`O(4)` Euclidean covariance and microcausality across all frames. By contrast, `book.tex`'s rest-frame ($`\vec{P}_{\mathrm{tot}} = \vec{0}`) formalism uses the exact stabilizer $`O(3) \times \mathbb{Z}_2^\Theta` together with Euclidean time translations $`\mathbb{R}_\tau` and global total-momentum relativistic QM boosts — covering every experimental system that admits a center-of-mass frame (excluding only a strictly isolated lightlike particle such as a single photon, which needs no interacting field theory). Mathematically, Tier 4 remains strictly separate and *open*.

# SU(3) Structure Constants, Field Strength, Weyl Relations, and BRST

## The Structure Constants of SU(3)

:::paragraph
Non-abelian gauge theory is governed by the structure constants $`f_{abc}` of the gauge group. For unitary generators $`T_a` satisfying trace orthonormality $`\operatorname{tr}(T_a T_b) = \tfrac12\delta_{ab}` and the Lie bracket $`[T_a, T_b] = i f_{abc} T_c`, the constants $`f_{abc}` are *totally antisymmetric* and satisfy the *Jacobi identity*. Concretely, the eight Hermitian, traceless Gell-Mann matrices $`\lambda^a` with $`\operatorname{tr}(\lambda^a\lambda^b) = 2\delta_{ab}` provide the generators $`T_a = \tfrac12\lambda^a` realizing $`SU(3)`:
:::

```
#check @BookProof.YangMillsSU3.TraceOrthonormal
#check @BookProof.YangMillsSU3.ClosesWithStructureConstants
#check @BookProof.YangMillsSU3.structureConstant_formula
#check @BookProof.YangMillsSU3.structureConstant_totally_antisymmetric
#check @BookProof.YangMillsSU3.structureConstant_jacobi
#check @BookProof.ChapterGellMann.gellMann_isHermitian
#check @BookProof.ChapterGellMann.gellMann_trace_orthonormal
#check @BookProof.ChapterGellMann.su3gen_traceOrthonormal
```

## Covariant Derivative, Field Strength, and Bianchi Identity

:::paragraph
Given commuting partial derivations $`\partial_j` and a connection $`a_j`, the covariant derivative $`D_j = \partial_j + a_j` has commutator $`[D_j, D_k]` acting purely as multiplication by the antisymmetric field strength $`F_{jk} = \partial_j a_k - \partial_k a_j + [a_j, a_k]`—all second-order derivatives cancel identically. The Bianchi identity $`\varepsilon_{ijk}[D_i, [D_j, D_k]] = 0` is the cyclic Jacobi identity for double commutators. Specializing to the physical connection $`a_j = -ig A_j` recovers $`F^{\mathrm{book}}_{jk} = (\partial_j A_k - \partial_k A_j) - ig[A_j, A_k]`:
:::

```
#check @BookProof.YangMillsFieldStrength.nonabelian_fieldStrength
#check @BookProof.YangMillsFieldStrength.fieldStrengthMul_antisymm
#check @BookProof.YangMillsFieldStrength.Fbook
#check @BookProof.YangMillsFieldStrength.commutator_eq_coupling
#check @BookProof.YangMillsBianchi.bianchi
#check @BookProof.YangMillsBianchi.bianchi_fieldStrength
```

## The Algebraic Weyl Relations

:::paragraph
At the algebraic level, the canonical commutation relation $`[X, Y] = Z` with central element $`Z` ($`Z^2 = 0`) exponentiates to the finite Heisenberg/Weyl relation $`e^{aX} e^{bY} = e^{aX + bY + (ab/2)Z}` and the conjugation law $`e^{aX} e^{bY} e^{-aX} = e^{bY + abZ}`: acting by a momentum translation shifts the position observable by the commutator.
:::

```
#check @BookProof.QuantizationWeyl.comm_XY
#check @BookProof.QuantizationWeyl.Zgen_central
#check @BookProof.QuantizationWeyl.Heis_mul
#check @BookProof.QuantizationWeyl.weyl
#check @BookProof.QuantizationWeyl.weyl_shift
```

## The Nilpotent BRST Charge and Temporal Gauge

:::paragraph
The {ref "gauge-symmetry"}[gauge-symmetry chapter] distinguishes comprehensive orbit coverage, invariant observables, a physical state quotient, and numerical compression. Temporal (Weyl) gauge $`A_0 = 0` eliminates the Lagrange multiplier $`A_0`, leaving a residual spatial Gauss constraint generated by $`D_i \pi^i`. Because the algebra of operators is non-commutative, multiplying left and right constraint ideals preserves an ideal only when the BRST charge is nilpotent, $`\Omega^2 = 0`.
:::

:::paragraph
Given canonical anticommutation relations (CAR) on the fermionic ghosts and the Jacobi identity for $`f_{abc}`, the cubic ghost charge $`Q = \sum_{a,b,e} f_{abe} \chi_a \chi_b \beta_e` squares to zero (`BookProof.BRSTNilpotent`). At the single-ghost level (`BookProof.GhostField`), $`\{\psi, \psi^\dagger\} = 1` and $`\psi^2 = 0` yield $`(b\cdot f)^2 = 0` for commuting $`b` and square-zero $`f`; and `BookProof.ChapterSuperBracket` shows that the Koszul-signed super-bracket $`\{a, b\} = ab - (-1)^{pq}ba` satisfies the graded Jacobi identity:
:::

```
#check @BookProof.BRSTNilpotent.GhostCAR
#check @BookProof.BRSTNilpotent.Q
#check @BookProof.BRSTNilpotent.brst_charge_nilpotent
#check @BookProof.GhostField.car
#check @BookProof.GhostField.psi_sq
#check @BookProof.GhostField.brst_charge_nilpotent
#check @BookProof.ChapterSuperBracket.sbracket
#check @BookProof.ChapterSuperBracket.super_jacobi
#check @BookProof.ChapterSuperBracket.commutator_jacobi
```

## Positivity of the Weyl-Gauge Hamiltonian

:::paragraph
In the Weyl gauge, the Yang–Mills Hamiltonian density in the positive sum-of-squares convention is
:::

$$`H_W = \frac{1}{2}\sum_i \pi_i^2 + \frac{1}{2}\sum_a B_a^2,`

:::paragraph
which is manifestly symmetric and positive: every expectation value is non-negative (`BookProof.WeylHamiltonian`). At the same time, finite-rank spectral diagnostics must be read with strict care: `BookProof/Sirk/ChapterRitzCertificate.lean` turns a Ritz value and residual into a spectral band via Temple's inequality only under a spectral-separation hypothesis, and `BookProof/Sirk/ChapterTempleSeparationNecessary.lean` proves that this separation hypothesis cannot be dropped—Rayleigh data and residuals alone never exclude an unseen lower eigenvalue. `BookProof/ChapterBandEnclosure.lean` and `BookProof/Toolbox/ChapterFockOneParticleGap.lean` then give the conditional bridge from compatible finite bands to a one-particle gap.
:::

```
#check @BookProof.WeylHamiltonian.weylHamiltonian
#check @BookProof.WeylHamiltonian.weylHamiltonian_isPositive
#check @BookProof.WeylHamiltonian.weylHamiltonian_expectation_nonneg
#check @BookProof.WeylHamiltonian.weylHamiltonian_isSelfAdjoint
```

# Field-Space Realization, Mehler Bridge, and Non-Abelian ESA

## Configuration Space L²(ℝ⁹⁹) and the Product Hermite Core

:::paragraph
To pass from abstract operator identities to a concrete field-space operator, we realize the gauge fields on $`L^2(\mathbb{R}^{99})` equipped with the standard Gaussian measure. The $`99 = 3 + 24 + 72` coordinates represent $`3` spatial coordinates $`x`, $`24 = 3 \times 8` gauge potentials $`A_{j,a}`, and $`72 = 3 \times 3 \times 8` independent first spatial derivatives $`\partial_j A_{k,a}`.
:::

:::paragraph
The dense operator domain is `polyGaussCore`, the span of all $`p(x)\,e^{-\|x\|^2/4}` with $`p` a polynomial—equivalently, the span of the product Hermite functions $`\prod_i He_{\alpha_i}(x_i)\,e^{-\|x\|^2/4}`. The companion module `BookProof/Toolbox/ChapterHermiteFunctions.lean` (`BookProof.HermiteCore`) develops the one-dimensional probabilists' Hermite polynomials and normalized Hermite functions from scratch (including their ODE, Gaussian integration by parts, completeness via a Fourier/moment argument, and harmonic-oscillator eigen-relation $`-\partial^2 + x^2/4`), while `BookProof/Toolbox/ChapterHermiteProductCore.lean` (`BookProof.HermiteProductCore`) assembles the $`99`-dimensional product core and Gram–Schmidt basis `coreBasis`:
:::

```
#check @BookProof.HermiteCore.hermiteR
#check @BookProof.HermiteCore.hermiteR_ode
#check @BookProof.HermiteCore.gint_ibp
#check @BookProof.HermiteCore.orthonormal_hermiteLp
#check @BookProof.HermiteCore.hermiteLp_span_dense
#check @BookProof.HermiteCore.hermiteBasis
#check @BookProof.HermiteCore.hermiteFun_oscillator
#check @BookProof.HermiteProductCore.pgMap_injective
#check @BookProof.HermiteProductCore.polyGaussCore_dense
#check @BookProof.HermiteProductCore.gaussInt_pderiv
#check @BookProof.HermiteProductCore.hermiteMv
#check @BookProof.HermiteProductCore.polyGaussCore_eq_hermiteSpan
#check @BookProof.HermiteProductCore.coreBasis
#check @BookProof.HermiteProductCore.span_range_coreBasis
```

:::paragraph
On `polyGaussCore`, multiplication by $`A_{j,a}`, the momentum $`\pi = -i\,\partial/\partial A` (symmetric by Gaussian integration by parts), and the magnetic polynomial $`B_{ia} = \varepsilon_{ijk}(\partial_j A_{k,a} + f_{abc} A_{j,b} A_{k,c})` are well-defined polynomial operators (`BookProof.YangMillsHermite`). Non-commuting products $`[A_j, \pi_j] = i` are Weyl ordered as $`\tfrac12(PQ + QP)`, preserving symmetry, and the concrete one-particle Hamiltonian $`H_1 = \tfrac12\sum \pi^2 + \tfrac12\sum B^2` is symmetric with a sum-of-squares non-negative quadratic form:
:::

```
#check @BookProof.YangMillsHermite.mulOp_polySym
#check @BookProof.YangMillsHermite.momOp_polySym
#check @BookProof.YangMillsHermite.commutator_coord_mom
#check @BookProof.YangMillsHermite.weylProd_polySym
#check @BookProof.YangMillsHermite.magPoly
#check @BookProof.YangMillsHermite.realCoeff_magPoly
#check @BookProof.YangMillsHermite.ymHamiltonian
#check @BookProof.YangMillsHermite.ymHamiltonian_quadForm
#check @BookProof.YangMillsHermite.ymHamiltonian_symmetricOn
#check @BookProof.YangMillsHermite.ymHamiltonian_quadForm_nonneg
```

## The Mehler Bridge

:::paragraph
To relate the Gaussian-weighted space to standard Lebesgue $`L^2`, `BookProof/Qym/ChapterYangMillsMehlerBridge.lean`, `ChapterYangMillsMehlerLp.lean`, and `ChapterYangMillsMehlerProduct.lean` make the Mehler representation change explicit. For the standard Gaussian density $`\gamma(x) = e^{-x^2/2}`, multiplication by $`g(x) = \gamma(x)^{1/2} = e^{-x^2/4}` gives a unitary equivalence $`U : L^2(\gamma\,dx) \to L^2(dx)` (`mehlerLpEquiv`). On differentiable functions, $`U\partial U^{-1} = \partial + x/2`, so $`(\partial + x/2)g = 0` and $`g` is the zero-energy ground state of $`-\partial^2 + x^2/4 - 1/2`. In $`99` dimensions, `conj_dirichletVec99` conjugates the Dirichlet operator to $`-\Delta + |x|^2/4 - 99/2`.
:::

:::paragraph
Crucially, this unitary Gaussian conjugation leaves multiplication operators unchanged (`conj_mult`): it cannot create confinement or a magnetic interaction. The oscillator gap $`1/2` belongs to the reference Dirichlet operator, not to the Yang–Mills Hamiltonian $`h`. `HasOneParticleFormGap` states the true whole-inner-space target $`h \ge \mu I` ($`\mu > 0`); `abelian_no_one_particle_form_gap` shows it fails at $`f_{abc} = 0`, and `no_absolute_gap_of_kernel_vector` shows why an inner zero mode creates a non-vacuum outer one-particle zero-energy state:
:::

```
#check @BookProof.YangMillsMehlerBridge.gaussRoot_sq
#check @BookProof.YangMillsMehlerBridge.conj_deriv
#check @BookProof.YangMillsMehlerBridge.gaussRoot_vacuum
#check @BookProof.YangMillsMehlerBridge.gaussRoot_oscillator_ground
#check @BookProof.YangMillsMehlerBridge.HasOneParticleFormGap
#check @BookProof.YangMillsMehlerBridge.abelian_no_one_particle_form_gap
#check @BookProof.YangMillsMehlerBridge.no_absolute_gap_of_kernel_vector
#check @BookProof.YangMillsMehlerLp.mehlerLpEquiv
#check @BookProof.YangMillsMehlerProduct.conj_dirichletVec99
```

:::paragraph
The signature carries no structure beyond one number. `hasOneParticleFormGap_iff_le_ritzInf`
identifies it with a lower bound on the Rayleigh–Ritz bottom
$`\operatorname{ritzInf}` of the concrete gauge-fixed operator on the Gauss–polynomial core,
and `exists_pos_hasOneParticleFormGap_iff_ritzInf_pos` reads the Tier-2 unshifted ground-energy
floor input as the single strict inequality $`0 < \operatorname{ritzInf}` — the number every
certified-band run approximates from above. The abelian instance lands exactly at the threshold:
`ym_abelian_ritzInf_eq_zero` gives $`\operatorname{ritzInf} = 0` when $`f_{abc} = 0`, so no
positive constant can survive there. (*Update:* the strict inequality $`0 < \operatorname{ritzInf}`
for every non-abelian $`f_{abc}` is now *proved unconditionally* by bilinear-slice coercivity
in `ChapterYangMillsMomContGap.lean`, via `ym_ritzInf_pos_iff_not_symm` below; the structural
reductions in this subsection show why antisymmetry is the exact boundary.)
:::

:::paragraph
Neither the signature nor the Ritz bottom depends on the chosen mode enumeration: the energy of
a core vector is a function of the underlying $`L^2` element, and two presentations of the core
are literally the same representation (`CoreRep.instSubsingleton`, exported as
`coreRepBasis_heq_coreRepPoly`). Hence `hasOneParticleFormGap_iff_poly` and
`ritzInf_coreRepBasis_eq_poly` identify every enumerated core with the canonical
`coreRepPoly 99`, and the Tier-2 input takes the basis-free form
$`0 < \operatorname{ritzInf}(H_1, \text{polyGaussCore})`
(`exists_pos_hasOneParticleFormGapPoly_iff_ritzInf_pos`) — no enumeration appears in it.
:::

:::paragraph
The quartic part of the magnetic weight is not relatively bounded by the derivative weight on this
core: `not_quartic_relativeBound` exhibits, for every $`\kappa` and $`b`, a single mode of large
occupation $`N` with $`(dN)^2 > \kappa\,(dN) + b`, so no inequality
$`\sum\lVert C\rVert^2 \le \kappa\sum\lVert D\rVert^2 + b\lVert x\rVert^2` can hold. What survives
unconditionally is the additive comparison
`ymHamiltonian_quadForm_ge_comm`,
$`\frac{1-\varepsilon}{2}\sum\lVert C\rVert^2 - \frac{\varepsilon^{-1}-1}{2}\sum\lVert D\rVert^2
\le \langle x, H_1 x\rangle` for every $`\varepsilon > 0`. At a vector attaining the Ritz bottom
it yields `quarticWeight_le_ritzInf_of_minimiser`: the quartic weight is bounded by the Ritz bottom
plus the derivative weight.
:::

:::paragraph
Only the antisymmetric part of $`f_{abc}` reaches the Ritz bottom. `magEnergy_antisymmStruct`
and `ritzInf_antisymmStruct` show that replacing $`f_{abc}` by its antisymmetrisation
$`f_{abc} - f_{acb}` leaves the magnetic energy — and therefore the Ritz bottom — unchanged;
`antisymmStruct_antisymm` and `antisymmStruct_idem` show that the replacement lands on a tensor
antisymmetric in the two colour slots and is fixed by repeating it. `exists_antisymm_ritzInf_eq`
packages this as a WLOG, and `ritzInf_eq_zero_of_symm` settles the complementary case: a
symmetric $`f_{abc}` sits exactly at the abelian threshold $`0`. Together with the bilinear-slice
theorem `ym_ritzInf_pos_iff_not_symm` proved below, this gives an exact *if-and-only-if*
characterization: $`0 < \operatorname{ritzInf}` holds if and only if $`f_{abc}` is not symmetric
in its last two colour slots.
:::

:::paragraph
A vanishing colour column ($`f_{a_0bc} = 0`$ for every $`b,c`$) is the one structural case where a
colour's field strength loses its quadratic half. `magPoly_eq_magLin_of_column_zero` and
`magOps_of_column_zero` make that component a pure curl, and
`piOps_comp_magOps_comm_of_column_zero` together with
`magOps_comp_magOps_comm_of_column_zero` shows that the resulting *magnetic* factor commutes with
every momentum and with every other magnetic factor: a tensor factor in that colour's nine
derivative coordinates, and the only one. The momenta are not part of it — they act on the field
coordinates $`A_{j,a_0}`$, which another colour's quadratic half does see. At $`f_{1,0,2} = 1`$
the derivative $`\partial_{A_{1,0}} B_{0,1}`$ is the monomial $`A_{2,2} \ne 0`$, so
`piOps_magOps_not_comm_singleStruct` refutes the sector reading. The energy form therefore splits
as `restForm` plus that square (`quadForm_ymHamiltonian_eq_restForm_add`), and since the deleted
square is a sum of squares the factorisation yields exactly one comparison,
`restForm_sInf_le_ritzInf`: the bottom of the remaining form is at most
$`\operatorname{ritzInf}`$, so a lower bound for it transfers to $`h`$
(`ymHamiltonian_quadForm_ge_of_restForm`). The equality — the reading "the bottom is the bottom of
the remaining colours" — would need an additivity of $`\operatorname{ritzInf}` over the factor,
which is not proved for non-zero structure constants. Three pieces of that construction are
proved, and none closes it. The norm factorisation
(`norm_pgLp_prod_coordFactor`, `norm_pgLp_prod_coordFactor_pow`) applies only to
*coordinate-disjoint* products; what survives without that independence is the Cauchy–Schwarz
comparison `norm_pgLp_mul_sq_le`,
$`\lVert qR\rVert^2 \le \lVert q^2\rVert\,\lVert R^2\rVert`$ for arbitrary real-coefficient
factors — an inequality rather than a factorisation. The narrowing estimate itself is
`norm_magPoly_zero_mul_bigP_le`: on the squeezed product state, if each of the nine derivative
coordinates carrying $`B_{ia}`$ costs at most $`s`$ times its own factor's weight, then
$`\lVert B_{ia}\psi\rVert \le 9\sqrt{s}\lVert\psi\rVert`$. Specialised to a vanishing column,
`exists_core_state_small_colour_magnetic` drives the whole colour-$`a_0`$ magnetic sum below
$`\varepsilon\lVert x\rVert^2`$. Two further statements bound that addend without closing the
equality. `norm_magPoly_zero_mul_bigP_mul_le` keeps the nine $`a_0`$ factors and replaces the
other ninety coordinates by an arbitrary real-coefficient polynomial independent of them, so the
colour-$`a_0`$ magnetic energy stays below $`(243/2)\,s`$ times the squared norm
(`magForm_zero_bigP_mul_le`) however the remainder is chosen; through the split above the total is
then the remaining-colours energy plus that controlled addend. It is a coupling bound, not
additivity: the admissible remainders are polynomials independent of the nine coordinates, and
nothing identifies $`\operatorname{sInf}\,\texttt{restForm}`$ with them. And
`norm_magPoly_zero_mul_le` drops the product structure entirely: for an arbitrary
real-coefficient state $`q`$,
$`\lVert B_{ia}q\rVert^2 \le 81\sqrt{3}\,\lVert 1\rVert\,\lVert q^2\rVert`$ — a bound in the
quartic norm, since multiplication by a coordinate is unbounded on $`L^2`$ and no bound linear in
$`\lVert q\rVert^2`$ exists. That boundary is itself formalised: `not_uniform_norm_X_mul` finds,
for every constant $`C`$, a coordinate power with
$`\lVert X_c X_c^k\rVert^2 > C\lVert X_c^k\rVert^2`$, and `norm_X_mul_pow_sq` computes the ratio as
$`2k+1`$. For a non-vanishing column, writing $`B_{ia} = \partial B_{ia} + [A,A]_{ia}`$
(`magPoly_eq_deriv_add`), the coupling keeps the same narrowed part and carries the quadratic part
explicitly:
$`\tfrac12 \sum_i \lVert B_{ia}(\varphi R)\rVert^2 \le 243s\lVert\varphi R\rVert^2 + \sum_i \lVert [A,A]_{ia}(\varphi R)\rVert^2`$
(`magForm_colour_magnetic_le`) — bounded, but not negligible, because the quadratic term acts on
the remaining field coordinates. The cross terms of a finite sum cost exactly the number of
summands: `magForm_zero_bigP_mul_finset_le` gives
$`\tfrac12 \sum_i \lVert B_{ia}(\varphi\sum_j R_j)\rVert^2 \le (\#S)\,(243/2)\,s \sum_j \lVert \varphi R_j\rVert^2`$,
so the single-product bound survives summation, but the factor $`\#S`$ does not improve as the
summands are refined — a bound, not additivity. When the summands are orthogonal in the Gaussian
inner product the cardinality disappears: `magForm_zero_bigP_mul_finset_orthogonal_le` gives
$`\tfrac12 \sum_i \lVert B_{ia}(\varphi\sum_j R_j)\rVert^2 \le (243/2)\,s \sum_j \lVert \varphi R_j\rVert^2`$,
with `norm_sum_sq_of_pairwise_orthogonal` supplying the norm additivity behind it; for at least two
summands the constant $`1`$ is strictly below the $`\#S`$ of the general bound. Orthogonality is a
hypothesis on the state, not a consequence of the split. For two summands the cross term is
identified rather than bounded: `magForm_zero_bigP_mul_pair_eq` writes the energy of
$`\varphi(R_1 + R_2)`$ as the two individual energies plus the real part of
$`\sum_i \langle B_{ia}\varphi R_1, B_{ia}\varphi R_2\rangle`$, so orthogonality is sufficient but
not necessary — `magForm_zero_bigP_mul_pair_le_of_cross_nonpos` keeps the constant $`1`$ as soon as
that cross term is non-positive, and `magForm_zero_bigP_mul_pair_le` carries the single-product
bound to that hypothesis. No step of the split produces a pair with that sign, so the reverse
comparison stays open.

The operator behind the graded-dilation scaling is now in place together with its exact domain:
the grading `gradW` (weight $`1`$ on a field coordinate, $`2`$ on a derivative coordinate), the
symbol substitution `dilPoly t`, the chain rule `pderiv_dilPoly`, the degree-$`2`$ homogeneity of
the abelian magnetic symbol (`dilPoly_magPoly_zero`) and hence the degree-$`4`$ homogeneity of the
quadratic magnetic energy (`dilPoly_magPoly_zero_sq`). Its operator form `dilOp` acts on $`L^2`$
with domain exactly the Gauss–polynomial core: the core is dense (`dilOp_domain_dense`) and
invariant (`dilOp_mem_core`), and no bounded operator on $`L^2`$ agrees with `dilOp` there
(`dilOp_no_bounded_extension`) — a dilation is not measure-preserving for the Gaussian weight, so
the infimum argument itself stays reasoning. The substitution is nevertheless reversible on the
symbol: the dilations compose (`dilPoly_comp`), `dilPoly 1` is the identity (`dilPoly_one`), and
each nonzero factor is inverted by `dilPoly` at its reciprocal (`dilPoly_comp_inv`); on the core the
operator inherits both laws (`dilOp_one`, `dilOp_comp`), and on the core `dilOp t⁻¹` inverts
`dilOp t` (`dilOp_inv`), so the core-to-core map `v ↦ ⟨dilOp t v, dilOp_mem_core t v⟩` is a
bijection for `t ≠ 0` (`dilOpCore_bijective`) and `dilOp` is injective there (`dilOp_injective`) —
none of which says anything about a bounded extension.

The narrowing construction §7d names now has its symbol half as well: `narrowPoly a₀ t` scales the
nine derivative coordinates of one colour by $`t`$ (`narrowCoords`), and `narrowPoly_one` makes
the factor $`1`$ the identity. For a vanishing colour column
`narrowPoly_magPoly_of_column_zero` proves the magnetic symbol scales exactly,
$`B_{ia_0} \mapsto t\,B_{ia_0}`$ — so its square scales by $`t^2`$, the factor an energy would need
— while `narrowPoly_magPoly_of_ne_column` leaves every other colour's magnetic component unchanged
term by term, `narrowPoly_idxA` fixes the $`24`$ field coordinates, and `pderiv_idxA_narrowPoly`
says every derivative in a field coordinate commutes with the substitution, so all $`24`$ momentum
symbols are untouched. The one thing narrowing does not touch is the measure: $`\text{pgLp}`$ is
Gaussian-weighted and the substitution changes no measure, so no inequality relates
$`\lVert\text{pgLp}(\text{narrowPoly}\,p)\rVert`$ to $`\lVert\text{pgLp}\,p\rVert`$ — the same
obstruction `dilOp_no_bounded_extension` records for the graded dilation. On the narrowed
coordinates that obstruction is now exact: `norm_pgLp_narrowPoly_X` computes
$`\lVert\text{pgLp}(\text{narrowPoly}\,a_0\,t\,X_c)\rVert = |t|\,\lVert\text{pgLp}\,X_c\rVert`$ for
$`c \in \text{narrowCoords}\,a_0`$, and `not_uniform_norm_narrowPoly` shows that every constant
fails in both directions as $`t`$ varies — no factor is uniform in the scale.

What that costs, and no more, is now a theorem. `NarrowingInterface` writes down the state-level
property the equality needs: every unit state of the truncation is replaced by a unit state of the
same truncation whose remaining-colours energy is no larger up to $`\varepsilon`$ and whose
colour-$`a_0`$ magnetic energy is at most $`\varepsilon`$. The theorem
`ritzInf_eq_sInf_restForm_of_narrowing` derives
$`\text{ritzInf} = \inf\text{restForm}`$ from it, so the open half of §7d is the interface and
not an inequality between the two bottoms. The interface is satisfiable: `narrowingInterface_abelian`
proves it in the abelian instance, normalising the squeezed states of
`exists_core_state_small_energy` with the degree-$`2`$ homogeneity of the two addends
(`restForm_smul`, `colourMagForm_smul`), and `ritzInf_eq_sInf_restForm_of_abelian` reads the
equality through it. For $`f_{abc} \ne 0`$ the interface stays open, so additivity of the two
bottoms is missing its measure step, not its algebra — and that step cannot be taken by narrowing
a given state: the interface fixes the replacement's norm at $`1`$, the substitution moves that
norm by $`|t|`$, and both addends are homogeneous of degree $`2`$, so normalising the substituted
state back leaves their ratio unchanged. The state has to be chosen, which is what the abelian
proof does with the squeezed states.
In the one case where both bottoms are known, the abelian
$`f_{abc} = 0`$, each is $`0`$ (`restForm_sInf_eq_ritzInf_of_abelian`). What *is* proved for a vanishing column is the sector's
own bottom:
`sectorForm_le_quadForm_abelian` exhibits the sector form as a summand of the abelian form, whose
squeezed states then drive the sector energy below every $`\varepsilon\lVert x\rVert^2`$
(`exists_core_state_small_sector`). A vanishing column therefore neither proves nor refutes the
open inequality.
:::

```
#check @BookProof.YangMillsFockGapChain.hasOneParticleFormGap_iff_le_ritzInf
#check @BookProof.YangMillsFockGapChain.exists_pos_hasOneParticleFormGap_iff_ritzInf_pos
#check @BookProof.YangMillsFockGapChain.ym_abelian_ritzInf_eq_zero
#check @BookProof.YangMillsHermite.CoreRep.instSubsingleton
#check @BookProof.YangMillsHermite.coreRepBasis_heq_coreRepPoly
#check @BookProof.YangMillsFockGapChain.hasOneParticleFormGap_iff_poly
#check @BookProof.YangMillsFockGapChain.ritzInf_coreRepBasis_eq_poly
#check @BookProof.YangMillsFockGapChain.exists_pos_hasOneParticleFormGapPoly_iff_ritzInf_pos
#check @BookProof.YangMillsFockGapChain.quarticWeight_le_ritzInf_of_minimiser
#check @BookProof.YangMillsFieldStrengthSplit.magEnergy_antisymmStruct
#check @BookProof.YangMillsFockGapChain.ritzInf_antisymmStruct
#check @BookProof.YangMillsFieldStrengthSplit.antisymmStruct_antisymm
#check @BookProof.YangMillsFieldStrengthSplit.antisymmStruct_idem
#check @BookProof.YangMillsFockGapChain.exists_antisymm_ritzInf_eq
#check @BookProof.YangMillsFockGapChain.ritzInf_eq_zero_of_symm
#check @BookProof.YangMillsFieldStrengthSplit.ymHamiltonian_quadForm_ge_comm
#check @BookProof.YangMillsFieldStrengthSplit.not_quartic_relativeBound
#check @BookProof.YangMillsCoordinateReduction.magPoly_eq_magLin_of_column_zero
#check @BookProof.YangMillsCoordinateReduction.magOps_of_column_zero
#check @BookProof.YangMillsCoordinateReduction.piOps_comp_magOps_comm_of_column_zero
#check @BookProof.YangMillsCoordinateReduction.magOps_comp_magOps_comm_of_column_zero
#check @BookProof.YangMillsCoordinateReduction.piOps_magOps_not_comm_singleStruct
#check @BookProof.YangMillsFockGapChain.quadForm_ymHamiltonian_eq_restForm_add
#check @BookProof.YangMillsFockGapChain.restForm_sInf_le_ritzInf
#check @BookProof.YangMillsFockGapChain.restForm_sInf_eq_ritzInf_of_abelian
#check @BookProof.YangMillsAbelianNoGap.norm_pgLp_prod_coordFactor
#check @BookProof.YangMillsAbelianNoGap.norm_pgLp_mul_sq_le
#check @BookProof.YangMillsAbelianNoGap.norm_magPoly_zero_mul_bigP_le
#check @BookProof.YangMillsAbelianNoGap.norm_magPoly_zero_mul_le
#check @BookProof.YangMillsAbelianNoGap.norm_magPoly_zero_mul_bigP_mul_le
#check @BookProof.YangMillsAbelianNoGap.magForm_zero_bigP_mul_le
#check @BookProof.YangMillsAbelianNoGap.magOps_zero_norm_le_q4
#check @BookProof.YangMillsAbelianNoGap.norm_X_pow_sq
#check @BookProof.YangMillsAbelianNoGap.norm_X_mul_pow_sq
#check @BookProof.YangMillsAbelianNoGap.not_uniform_norm_X_mul
#check @BookProof.YangMillsAbelianNoGap.magForm_zero_bigP_mul_finset_le
#check @BookProof.YangMillsAbelianNoGap.norm_sum_sq_of_pairwise_orthogonal
#check @BookProof.YangMillsAbelianNoGap.magForm_zero_bigP_mul_finset_orthogonal_le
#check @BookProof.YangMillsAbelianNoGap.magForm_zero_bigP_mul_pair_eq
#check @BookProof.YangMillsAbelianNoGap.magForm_zero_bigP_mul_pair_le_of_cross_nonpos
#check @BookProof.YangMillsAbelianNoGap.magForm_zero_bigP_mul_pair_le
#check @BookProof.YangMillsAbelianNoGap.gradW
#check @BookProof.YangMillsAbelianNoGap.gradW_idxA
#check @BookProof.YangMillsAbelianNoGap.gradW_idxD
#check @BookProof.YangMillsAbelianNoGap.dilPoly
#check @BookProof.YangMillsAbelianNoGap.dilPoly_X
#check @BookProof.YangMillsAbelianNoGap.dilPoly_C
#check @BookProof.YangMillsAbelianNoGap.pderiv_dilPoly
#check @BookProof.YangMillsAbelianNoGap.dilPoly_magPoly_zero
#check @BookProof.YangMillsAbelianNoGap.dilLp
#check @BookProof.YangMillsAbelianNoGap.dilLp_mem_core
#check @BookProof.YangMillsAbelianNoGap.dilPoly_magPoly_zero_sq
#check @BookProof.YangMillsCoordinateReduction.narrowCoords
#check @BookProof.YangMillsCoordinateReduction.narrowPoly
#check @BookProof.YangMillsCoordinateReduction.narrowPoly_one
#check @BookProof.YangMillsCoordinateReduction.narrowPoly_magPoly_of_column_zero
#check @BookProof.YangMillsCoordinateReduction.narrowPoly_magPoly_of_ne_column
#check @BookProof.YangMillsCoordinateReduction.pderiv_idxA_narrowPoly
#check @BookProof.YangMillsCoordinateReduction.norm_pgLp_narrowPoly_X
#check @BookProof.YangMillsCoordinateReduction.not_uniform_norm_narrowPoly
#check @BookProof.YangMillsAbelianNoGap.dilPoly_X_pow
#check @BookProof.YangMillsAbelianNoGap.dilOp
#check @BookProof.YangMillsAbelianNoGap.dilOp_apply
#check @BookProof.YangMillsAbelianNoGap.dilOp_mem_core
#check @BookProof.YangMillsAbelianNoGap.dilOp_domain_dense
#check @BookProof.YangMillsAbelianNoGap.dilOp_X_pow
#check @BookProof.YangMillsAbelianNoGap.dilOp_no_bounded_extension
#check @BookProof.YangMillsFockGapChain.NarrowingInterface
#check @BookProof.YangMillsFockGapChain.restForm_smul
#check @BookProof.YangMillsFockGapChain.colourMagForm_smul
#check @BookProof.YangMillsFockGapChain.ritzInf_eq_sInf_restForm_of_narrowing
#check @BookProof.YangMillsFockGapChain.narrowingInterface_abelian
#check @BookProof.YangMillsFockGapChain.ritzInf_eq_sInf_restForm_of_abelian
#check @BookProof.YangMillsAbelianNoGap.dilPoly_one
#check @BookProof.YangMillsAbelianNoGap.dilPoly_comp
#check @BookProof.YangMillsAbelianNoGap.dilPoly_comp_inv
#check @BookProof.YangMillsAbelianNoGap.dilOp_one
#check @BookProof.YangMillsAbelianNoGap.dilOp_comp
#check @BookProof.YangMillsAbelianNoGap.dilOp_inv
#check @BookProof.YangMillsAbelianNoGap.dilOp_injective
#check @BookProof.YangMillsAbelianNoGap.dilOpCore_bijective
#check @BookProof.YangMillsFockGapChain.magForm_colour_magnetic_le
#check @BookProof.YangMillsFockGapChain.ymHamiltonian_quadForm_ge_of_restForm
#check @BookProof.YangMillsFockGapChain.sectorForm_le_quadForm_abelian
#check @BookProof.YangMillsFockGapChain.exists_core_state_small_sector
#check @BookProof.YangMillsFockGapChain.exists_core_state_small_colour_magnetic
```

## The Unconditional Friedrichs Extension and Hashimoto/SIRK Selection

:::paragraph
Every densely defined, symmetric, positive operator $`H` on a complex Hilbert space has a canonical positive self-adjoint extension—the *Friedrichs extension*—constructed outright with no boundedness hypothesis in `BookProof/Toolbox/ChapterFriedrichsExtension.lean` (complemented by the form-domain variational analysis in `BookProof/Toolbox/ChapterFriedrichsFormGap.lean`). One equips the domain with the inner product $`\langle x, y\rangle_1 = \langle x, y\rangle + \langle x, Hy\rangle`, takes its Hilbert completion `FormDom`, proves via `formExt_injective` (form closability) that the continuous inclusion into the ambient space adds no ghost vectors, produces the bounded resolvent $`S = (H+1)^{-1}` by Riesz representation, and sets $`A = S^{-1} - 1`. By shifting $`H \mapsto H + c`, the same construction extends to any semibounded symmetric operator.
:::

:::paragraph
For the concrete Weyl-gauge operator, `BookProof.YangMillsFriedrichs` proves symmetry and closability of the sum-of-squares form (`weylForm_closable`), while `BookProof.FriedrichsExtension`, `BookProof.YangMillsFriedrichsLimit`, and `BookProof.HermiteGalerkin` prove that both Krylov/SIRK compressions (in the bounded regime) and finite-mode Hermite–Galerkin truncations (for the general unbounded Friedrichs extension) converge in the strong resolvent sense and select exactly this Friedrichs extension (`weyl_hashimoto_selects_friedrichs`, `hermiteGalerkin_selects_friedrichs`):
:::

```
#check @BookProof.YangMillsFriedrichs.weylOpDom
#check @BookProof.YangMillsFriedrichs.weylOpDom_symmetricOn
#check @BookProof.YangMillsFriedrichs.weylOpDom_quadForm
#check @BookProof.YangMillsFriedrichs.weylOpDom_quadForm_nonneg
#check @BookProof.YangMillsFriedrichs.formInner
#check @BookProof.YangMillsFriedrichs.formNormSq_ge_normSq
#check @BookProof.YangMillsFriedrichs.re_formInner_sq_le
#check @BookProof.YangMillsFriedrichs.form_closable
#check @BookProof.YangMillsFriedrichs.weylForm_closable
#check @BookProof.FriedrichsExtension.PosSymOp
#check @BookProof.FriedrichsExtension.FormDom.norm_toAmbient_le
#check @BookProof.FriedrichsExtension.FormDom.inner_coe_eq
#check @BookProof.FriedrichsExtension.FormDom.formExt_injective
#check @BookProof.FriedrichsExtension.FormDom.friedrichsResolvent
#check @BookProof.FriedrichsExtension.FormDom.friedrichsResolvent_shift
#check @BookProof.FriedrichsExtension.friedrichs_extension_exists_of_complete_explicit
#check @BookProof.FriedrichsExtension.weyl_friedrichs_extension_of_complete_explicit
#check @BookProof.FriedrichsExtension.friedrichs_extension_semibounded_of_complete_explicit
#check @BookProof.FriedrichsExtension.friedrichs_hashimoto_selects
#check @BookProof.FriedrichsExtension.weyl_hashimoto_selects_friedrichs
#check @BookProof.FriedrichsExtension.unbounded_friedrichs_example
#check @BookProof.YangMillsHermite.ym_hermite_friedrichs_extension
#check @BookProof.YangMillsHermite.ym_hermite_hashimoto_selects
#check @BookProof.YangMillsFriedrichsLimit.friedrichs_of_bounded
#check @BookProof.YangMillsFriedrichsLimit.friedrichs_bounded_proper_domain_example
#check @BookProof.YangMillsFriedrichsLimit.sirk_compression_tendsto
#check @BookProof.YangMillsFriedrichsLimit.sirk_limit_unique
#check @BookProof.YangMillsFriedrichsLimit.sirk_limit_eq_positive_selfadjoint_extension
#check @BookProof.YangMillsFriedrichsLimit.weyl_friedrichs_bounded
#check @BookProof.HermiteGalerkin.inner_galerkinCompression
#check @BookProof.HermiteGalerkin.ritzInf_antitone
#check @BookProof.HermiteGalerkin.ritzInf_tendsto_domainInf
#check @BookProof.HermiteGalerkin.ritzInf_extension_le
#check @BookProof.HermiteGalerkin.exists_mem_galerkinSpan
#check @BookProof.HermiteGalerkin.galerkinProj_tendsto
#check @BookProof.HermiteGalerkin.resolvent_tendsto_of_strong_tendsto
#check @BookProof.HermiteGalerkin.galerkinResolvent_tendsto
#check @BookProof.HermiteGalerkin.positive_selfadjoint_extension_unique
#check @BookProof.HermiteGalerkin.hermiteGalerkin_selects_friedrichs
#check @BookProof.HermiteGalerkin.finiteModeDomain_ne_top
```

## Unconditional Non-Abelian Essential Self-Adjointness

:::paragraph
Beyond Friedrichs selection, `BookProof/Qym/ChapterYangMillsNonAbelianEsa.lean` establishes *unique* self-adjointness outright via a Kato-type criterion on the Gauss–polynomial core. Any Weyl-type operator $`\tfrac12\sum_m \pi_{\iota(m)}^2 + \tfrac12\sum_j \Phi_j^2` with momenta in pairwise distinct coordinates and real polynomial fields $`\Phi_j` satisfies $`2H + 1 = -\Delta_S + W` with $`W = \sum_j \Phi_j^2 + 1 \ge 1`, and has trivial deficiency indices at $`\pm i` (`weylPoly_esa`). Applying this to the $`24` gauge potentials and $`24` magnetic polynomials proves `ym_h_esa`: the non-abelian Hamiltonian `ymHamiltonian (coreRepPoly 99) fabc` is *essentially self-adjoint on `polyGaussCore 99` for arbitrary real structure constants `fabc`*. Moreover, `ym_dGamma_esa` lifts this immediately to the outer nested Fock operator $`d\Gamma(H_1)` on the finite-particle domain.
:::

:::paragraph
As explained in {ref "second-quantization-esa"}[the second-quantization ESA chapter], every final Hamiltonian of record in this programme uses the nested-Fock enclosure $`d\Gamma(h) = \sum_{i,j} h_{ij} C^\dagger(e_i) A(e_j)` with all physical interactions retained inside $`h`. Neither of the two Yang–Mills realizations requires a momentum-space convolution: in direct-Fourier `ymMomContModel`, the identity $`[W_{ia}, U_{ia}] = 0` on decoupled $`L^2(\mathbb{R}^3_x \times \mathbb{R}^{3 N_c}_A)` keeps spatial derivatives strictly quadratic so $`\partial_{x_j} \mapsto i k_j` directly; in the `99`-coordinate jet realization `ymHamiltonian`, $`A_{j,a}`, $`\pi`, and the first-derivative coordinates inside $`B_{ia}` are independent variables on $`L^2(\mathbb{R}^{99})`. (By contrast, Navier–Stokes and quantum gravity rewrite spatial derivatives of field products as momentum convolutions inside $`h`.) The abelian case ($`f_{abc} = 0`) has zero infimum by squeezed Gaussian states (`ym_abelian_no_one_particle_form_gap` in `BookProof.YangMillsAbelianNoGap`); `BookProof.YangMillsFockGapChain` proves the conditional lift from a strict one-particle form gap $`h \ge \mu I` to an outer floor above empty $`\Omega_{\mathrm{out}}` (discharged unconditionally for non-abelian constants below in `ChapterYangMillsMomContGap.lean`); and `BookProof.YangMillsFormDomination` / `BookProof.YangMillsFormClosureND` establish finite-matrix comparison bounds and KLMN form stability for diagonal symbol models.
:::

```
#check @BookProof.YangMillsNonAbelianEsa.weylPoly_esa
#check @BookProof.YangMillsNonAbelianEsa.weylPoly_eq_hamCoreS
#check @BookProof.YangMillsNonAbelianEsa.essentiallySelfAdjointOn_affine
#check @BookProof.YangMillsNonAbelianEsa.ym_h_esa
#check @BookProof.YangMillsNonAbelianEsa.ym_dGamma_esa
#check @BookProof.YangMillsAbelianNoGap.ym_abelian_no_one_particle_form_gap
#check @BookProof.YangMillsFockGapChain.ym_fock_vacuum_annihilated
#check @BookProof.YangMillsFockGapChain.ym_fock_mass_gap_of_one_particle_form_gap
#check @BookProof.YangMillsFormDomination.certified_separation
#check @BookProof.YangMillsFormClosureND.magCore_single_apply
#check @BookProof.YangMillsFormClosureND.magKernel_asymm
#check @BookProof.YangMillsFormClosureND.formDom_of_relativeBound_add
#check @BookProof.YangMillsFormClosureND.klmn
```

:::paragraph
At the Fock-perturbation level, the toolbox chapters `ChapterFockFieldPerturbation.lean`, `ChapterFockPairPerturbation.lean`, `ChapterFockInteractionStability.lean`, `ChapterFockCubicUnbounded.lean`, and `ChapterFockCubicQuarticStability.lean` chart the exact stability boundary: linear and quadratic couplings preserve a positive gap under small norms (`μ - 2‖f‖` and `μ - 2√2‖f‖‖g‖`), a bare cubic coupling is unbounded below at every nonzero coupling, and adding a quartic term restores semiboundedness on all finite states.
:::

# Tensor and Symmetric Fock Second Quantization and the Occupation Basis

## Bosonic, Fermionic, and Graded Fock Second Quantization

:::paragraph
On the occupation-number Fock space $`\ell^2(\mathbb{N} \to_0 \mathbb{N})`, `BookProof.FockSecondQuantization` constructs the canonical ladder operators $`[a_j, a_j^\dagger] = 1`, defines $`d\Gamma(A) = \sum_{j,k} \langle e_j, A e_k\rangle C_j^\dagger A_k`, proves symmetry and non-negativity for positive $`A`, and instantiates Friedrichs extensions, Hashimoto selection, and—via `BookProof.StoneBridge` and `BookProof.StoneFlows`—the complete unitary Schrödinger flow `ym_fock_stone_flow`.
:::

:::paragraph
The full Yang–Mills Hilbert space is the graded tensor product $`\Gamma^s \otimes \Gamma^a` of a bosonic (symmetric) factor and a fermionic (antisymmetric, ghost) factor. `BookProof.FermionFock` builds the antisymmetric factor over finite occupied mode sets with Jordan–Wigner signs $`(-1)^{\#\{i \in S : i < j\}}`, proves all four CAR relations, second-quantizes positive operators, and realizes `GhostCAR` concretely so that $`Q^2 = 0` holds in an actual operator algebra (`brst_charge_nilpotent_fermiFock`). `BookProof.GradedFock` then combines both factors on $`\ell^2(\mathrm{Conf} \times \mathrm{FConf})`, establishes the unified Koszul-signed super-canonical relation $`\llbracket a(p,j), a^\dagger(q,k) \rrbracket = \delta_{pq}\delta_{jk}` (`super_canonical`) and the $`\mathbb{Z}_2` grading $`(-1)^{N_f}`, and `BookProof.GradedFriedrichs` / `BookProof.GradedHashimoto` lift the Friedrichs extension, Hashimoto/SIRK selection, and Stone flow (`graded_stone_flow`) to the full graded space:
:::

```
#check @BookProof.FockSecondQuantization.ccr_annA_creA
#check @BookProof.FockSecondQuantization.inner_creA_left
#check @BookProof.FockSecondQuantization.dGamma
#check @BookProof.FockSecondQuantization.dGamma_one_particle
#check @BookProof.FockSecondQuantization.dGammaOp_symmetricOn
#check @BookProof.FockSecondQuantization.dGammaOp_quadForm_nonneg
#check @BookProof.FockSecondQuantization.secondQuantization_friedrichs
#check @BookProof.FockSecondQuantization.ym_fock_friedrichs_extension
#check @BookProof.FockSecondQuantization.finiteModeDomain_fockBasisN
#check @BookProof.FockSecondQuantization.dGamma_hashimoto_selects
#check @BookProof.FockSecondQuantization.secondQuantization_hashimoto_selects
#check @BookProof.FockSecondQuantization.ym_fock_hashimoto_selects
#check @BookProof.StoneFlows.ym_fock_stone_flow
#check @BookProof.FermionFock.car_annF_creF_self
#check @BookProof.FermionFock.creF_creF_self
#check @BookProof.FermionFock.car_annF_annF
#check @BookProof.FermionFock.car_annF_creF_of_ne
#check @BookProof.FermionFock.inner_creF_left
#check @BookProof.FermionFock.dGammaF_one_particle
#check @BookProof.FermionFock.dGammaF_friedrichs_extension
#check @BookProof.FermionFock.secondQuantizationF_friedrichs
#check @BookProof.FermionFock.dGammaF_hashimoto_selects
#check @BookProof.FermionFock.parityF_involutive
#check @BookProof.FermionFock.ghostCAR_creF_annF
#check @BookProof.FermionFock.brst_charge_nilpotent_fermiFock
#check @BookProof.GradedFock.liftFst_liftSnd_comm
#check @BookProof.GradedFock.super_canonical
#check @BookProof.GradedFock.super_canonical_cre
#check @BookProof.GradedFock.super_canonical_ann
#check @BookProof.GradedFock.gradeOp_involutive
#check @BookProof.GradedFock.gradeOp_bcre
#check @BookProof.GradedFock.gradeOp_fcre
#check @BookProof.GradedFock.even_add_odd
#check @BookProof.GradedFock.gradeOp_evenPart
#check @BookProof.GradedFock.gradeOp_oddPart
#check @BookProof.GradedFriedrichs.gradedHamiltonian_friedrichs_extension
#check @BookProof.GradedFriedrichs.gradedSecondQuantization_friedrichs
#check @BookProof.GradedFriedrichs.gradedNumber_one_particle
#check @BookProof.GradedHashimoto.gradedHamiltonianAlg_otimes
#check @BookProof.GradedHashimoto.gradeOp_gradedHamiltonianAlg
#check @BookProof.GradedHashimoto.gradedHamiltonianAlg_evenPart
#check @BookProof.GradedHashimoto.gradedHamiltonianAlg_oddPart
#check @BookProof.GradedHashimoto.graded_hashimoto_selects
#check @BookProof.GradedHashimoto.gradedSecondQuantization_hashimoto_selects
#check @BookProof.GradedHashimoto.gradedNumber_hashimoto_selects
#check @BookProof.GradedHashimoto.graded_stone_flow
#check @BookProof.GradedHashimoto.gradedNumber_stone_flow
```

## Symmetric Fock ESA and the Product-Flow Bridge

:::paragraph
Once we work directly on the symmetric Fock space $`\Gamma^s(L^2(\mathbb{R}^{99}))` built from symmetrized tensor powers, one-particle essential self-adjointness lifts *unconditionally* for arbitrary real structure constants (`BookProof.YangMillsFockSymmetric.ym_bosonicFock_esa` and `BookProof.FockStatistics.bosonicFock_esa`), with no weighted-commutator gate required.
:::

:::paragraph
Furthermore, the dynamic bridge connecting Stone's one-particle unitary flow $`U(t) = e^{-itA}` to the second-quantized generator $`d\Gamma(-iA)` is now assembled on both the full tensor Fock space and the symmetric Fock space:
:::

* *`BookProof.SecondQuantFock`* (`ChapterYangMillsSecondQuantizationFock.lean`) builds the tensor Fock space `tensorFock Hs` ($`\ell^2`-direct sum of tensor powers), constructs the continuous linear isometry `gammaFockCLM`, proves strong continuity and the group law on the entire tensor Fock space (`gammaFockCLM_flow`), and proves the coordinatewise differentiation bridge `yangMills_fock_gammaBridge` at $`L^2(\mathbb{R}^{99})`.
* *`BookProof.SecondQuantFockSym`* (`ChapterYangMillsSecondQuantizationSymmetricFock.lean`) proves that the product form commutes with every slot permutation (`GammaProd_permOp`), hence preserves the symmetric sector (`GammaProd_mem_sector`), assembles `gammaBosonicFockOp` on the finite-particle subspace `bosonicFockFin`, and proves both `gammaBosonicFockOp_stoneFlow_hasDerivAt` and the $`99`-mode instantiation `yangMills_bosonicFock_gammaBridge`. (Note the boundary: `gammaBosonicFockOp` is defined on `bosonicFockFin`, whereas the full `CLM` $`\ell^2` estimate is carried out on `tensorFock`.)
* *`BookProof.SecondQuant99`* (`ChapterYangMillsSecondQuantization99.lean`) connects the abstract sum form `dGammaSum` at `Hs99 = L2dSpace 99` directly to the core derivation `derPow` (`dGammaSum99_eq_derPow`) and to `sectorOp` (`dGammaSum99_eq_sectorOp`).

```
#check @BookProof.YangMillsFockSymmetric.ym_bosonicFock_esa
#check @BookProof.YangMillsFockSymmetric.ymFockCol_esa_of_bridge
#check @BookProof.FockStatistics.bosonicFock_esa
#check @BookProof.SecondQuantFock.tensorFock
#check @BookProof.SecondQuantFock.tensorFockFin
#check @BookProof.SecondQuantFock.gammaFockCLM
#check @BookProof.SecondQuantFock.gammaFockCLM_flow
#check @BookProof.SecondQuantFock.yangMills_fock_gammaBridge
#check @BookProof.SecondQuantFockSym.GammaProd_permOp
#check @BookProof.SecondQuantFockSym.GammaProd_mem_sector
#check @BookProof.SecondQuantFockSym.gammaBosonicFockOp
#check @BookProof.SecondQuantFockSym.gammaBosonicFockOp_stoneFlow_hasDerivAt
#check @BookProof.SecondQuantFockSym.yangMills_bosonicFock_gammaBridge
#check @BookProof.SecondQuant99.dGammaSum99_eq_derPow
#check @BookProof.SecondQuant99.dGammaSum99_eq_sectorOp
#check @BookProof.SecondQuant99.finiteSupport99_eq_sector
```

## The Occupation Basis and What Remains Open at Infinite Dimension

:::paragraph
How does the symmetric tensor sector relate to the occupation-number space $`\ell^2(\mathrm{occIndex}\ n)`? This identification is now *proved* in full generality for any finite one-particle Hilbert basis:
:::

* *`BookProof.OccupationBasis`* (`ChapterYangMillsOccupationBasis.lean`) computes the exact cardinality of an occupation fibre via the permutation stabilizer (`fiberPermEquiv`, `card_fib`: $`\#\mathrm{fib}(k) = \mathrm{multinomial}(k)`), normalizes the orbit sums by $`1/\sqrt{\mathrm{multinomial}(k)}` (`occVecGen`), proves orthonormality (`orthonormal_occVecGen`) and spanning (`span_occVecGen`), and constructs both the orthonormal basis `occOnbGen` and the explicit isometric isomorphism `sectorIsometryGen : EuclideanSpace ℂ (occIndex n) ≃ₗᵢ[ℂ] sector (bosonicProj Hs n)`.
* *`BookProof.OccupationBasisFree`* (`ChapterYangMillsOccupationBasisFree.lean`) complements this without any basis choice: `span_symPure_eq_sector` proves that the $`n`-particle symmetric sector equals the finite linear span of symmetrized pure tensors.

:::paragraph
The *infinite-dimensional* instantiation for Yang–Mills is supplied by `BookProof.OccupationGeneral` and `BookProof.Qym.ChapterYangMillsFockOccupation`: the product-Hermite basis gives the countable occupation Hilbert basis `occFockBasis`, hence the completed isometry `fockEquivHbosonicFock e : ℓ²(Conf) ≃ₗᵢ hbosonicFock (L²(ℝ⁹⁹))`. The lift module `ChapterYangMillsFockOccupationLift` then identifies the domains (`pushDom_lpFiniteModes_eq_hbosonicFockDom`), proves the operator intertwining law (`pushOp_dGammaOp_apply`), and transfers essential self-adjointness from `hbosonicFock_esa` to the occupation picture (`ymFockCol_esa_of_hbosonic`), for arbitrary `f_{abc}`. The refuted asymmetric weighted-gate route on `Conf` is not used.
:::

```
#check @BookProof.OccupationBasis.card_fib
#check @BookProof.OccupationBasis.occVecGen
#check @BookProof.OccupationBasis.orthonormal_occVecGen
#check @BookProof.OccupationBasis.span_occVecGen
#check @BookProof.OccupationBasis.occOnbGen
#check @BookProof.OccupationBasis.sectorIsometryGen
#check @BookProof.OccupationBasisFree.span_symPure_eq_sector
```

# The Weighted-Commutator Gate Dichotomy

## From Monomials to Hermite Coordinates

:::paragraph
Before proving `ym_h_esa` directly on `polyGaussCore`, an earlier route sought essential self-adjointness of `dΓ(H₁)` on the finite-occupation core over `coreBasis` via weighted row-sum and commutator gates (`WCommBound`) at quadratic weight $`w_k = (\deg k + 1)^2`. Comparing the Gram–Schmidt monomial basis `coreBasis e` with the product Hermite basis `hermBasisN e` is the first step: because $`x^\alpha - He_\alpha` has strictly lower total degree, any degree-compatible enumeration makes Gram–Schmidt strip off exactly the lower-degree part, leaving `coreBasis e k = hermBasisN e k` with phase $`1` (`coreBasis_eq_hermBasisN`, `bridgePhases_one`). `DegreeEnumeration.exists_degreeCompatible` builds such an enumeration (`ymEnum`) in every dimension, including $`99`, and `YangMillsCoreComparison.ymCoreCol_eq_ymFockCol` identifies the resulting column matrix with the Fock one-particle matrix.
:::

```
#check @BookProof.DegreeEnumeration.exists_degreeCompatible
#check @BookProof.HermiteBridgePhases.coreBasis_eq_hermBasisN
#check @BookProof.YangMillsCoreBasisGates.ymEnum_degreeCompatible
#check @BookProof.YangMillsCoreBasisGates.bridgePhases_one
#check @BookProof.YangMillsCoreBasisGates.ymCoreCol_essentiallySelfAdjointOn_core
#check @BookProof.YangMillsCoreComparison.ymCoreCol_eq_ymFockCol
```

## The Quartic Entry and the Sharp Dichotomy

:::paragraph
Evaluating the matrix entries of `ymHermCol` in product Hermite coordinates completely settles the weighted-commutator gate `WCommBound (ymW e) (ymHermCol e fabc) B` in *both* directions:
:::

* *Asymmetric structure constants ($`f_{abc} \neq f_{acb}`): the gate is REFUTED.* Fix $`b_0, c_0` and $`p \neq q` with $`\sum_a (f_{ab_0c_0} - f_{ac_0b_0})^2 > 0`, and inspect the quartic row $`e^{-1}(e k + 2e_{A(p,b_0)} + 2e_{A(q,c_0)})` raising two distinct field coordinates by $`2`. Because each momentum square $`\pi_m^2` alters only a single coordinate, the entire electric sum vanishes at this row (`ymHermCol_momentum_half_eq_zero`), and all off-pair magnetic components vanish, leaving the exact closed form (`ymHermCol_entry_quartic`):
  $$`\frac{1}{2}\sum_a (f_{ab_0c_0} - f_{ac_0b_0})^2 \sqrt{(\beta_p+1)(\beta_p+2)}\sqrt{(\beta_q+1)(\beta_q+2)}.`
  Along the probe column $`k_m = e^{-1}(m\,e_{A(0,b_0)} + m\,e_{A(1,c_0)})`, this entry norm grows as $`c(m+1)^2/2`, whereas the quadratic weight difference ratio decays only as $`1/m`. Thus the weighted commutator entry grows linearly in $`m`, violating `WCommBound` for every constant $`B` (`not_wCommBound_ymHermCol`). The row and column gates still hold, so the obstruction lies specifically in the quadratic-weight commutator gate.
* *Symmetric structure constants ($`f_{abc} = f_{acb}`): the gate is PROVED.* The quadratic part of $`B_{ia}` is $`\sum_{jk}\varepsilon_{ijk}\sum_{bc} f_{abc} A_{jb}A_{kc}`; when $`f` is symmetric in its last two colour slots, $`\sum_{bc} f_{abc} A_{jb} A_{kc}` is symmetric in $`(j,k)` and contracts against $`\varepsilon_{ijk}` to *zero* (`magPoly_eq_curl_of_symm`). Hence the entire magnetic field reduces to the abelian pure curl $`\sum_{jk}\varepsilon_{ijk}\partial_j A_{k,a}`, all $`f`-dependent terms (including every degree-three mixed linear-quadratic term $`2\varepsilon_{ijk}\varepsilon_{ipq}(f_{abc}-f_{acb})`) vanish identically, and `ymHermCol` coincides with the abelian column (`ymHermCol_eq_ymHermCol_zero_of_symm`). Because the abelian magnetic field has band order $`1` instead of $`2`, its entries grow as $`O(\deg + 1)` rather than $`O((\deg + 1)^2)`. Symbolic $`\sqrt{2}` tracking gives `M = 7872`, `C = 99007`, and `B = 798088298496` (`wCommBound_ymHermCol_zero_explicit`), closing the gate (`wCommBound_of_symm`) and giving unconditional essential self-adjointness on the finite-occupation core (`ymCoreCol_essentiallySelfAdjointOn_core_of_symm`, `ymFockCol_essentiallySelfAdjointOn_core_of_symm`).

```
#check @BookProof.YangMillsQuartic.coeff_magPoly_sq_one
#check @BookProof.YangMillsQuarticEntry.ymHermCol_entry_quartic
#check @BookProof.YangMillsQuarticGate.ymHermCol_entry_probe
#check @BookProof.YangMillsQuarticGate.not_wCommBound_ymHermCol
#check @BookProof.YangMillsSingleSlotRow.ymPoly_eq_zero_of_symm
#check @BookProof.YangMillsSingleSlotRow.ymHermCol_eq_ymHermCol_zero_of_symm
#check @BookProof.YangMillsSingleSlotRow.wCommBound_symm_iff_abelian
#check @BookProof.YangMillsAbelianGate.wCommBound_ymHermCol_zero_explicit
#check @BookProof.YangMillsAbelianGate.wCommBound_of_symm
#check @BookProof.YangMillsAbelianGate.wCommBound_ymCoreCol_of_symm
#check @BookProof.YangMillsAbelianGate.ymCoreCol_essentiallySelfAdjointOn_core_of_symm
#check @BookProof.YangMillsCoreComparison.ymFockCol_essentiallySelfAdjointOn_core_of_symm
```

:::paragraph
In short, the weighted-gate dichotomy is completely settled (`wCommBound_symm_iff_abelian`): for symmetric constants it holds with explicit constants, and for physical asymmetric non-abelian constants it is provably false—so the physical ESA theorem relies instead on `ym_h_esa` and `ym_dGamma_esa` on `polyGaussCore` and symmetric Fock space (`ym_bosonicFock_esa`), not on the quadratic-weight commutator gate.
:::

# Gauss Flow, the `idxD` Counterexample, and Magnetic Packet Floors

## Residual Colour Rotation and the Gauss Generator

:::paragraph
Because temporal gauge $`A_0 = 0` leaves the spatial Gauss constraint as a residual symmetry, one must show that the Gauss charge operator is skew-adjoint (so $`i\mathcal{G}_d` is self-adjoint) and generates a unitary colour-rotation group on $`L^2(\mathbb{R}^{99})`. `BookProof/Qym/ChapterYangMillsGaussRotationFlow.lean` observes that the Gauss vector field `ymGaussVec G d` is linear in the $`99` coordinates with an antisymmetric matrix `gaussMat G d`. Consequently, $`E(t) = \exp(t M)` is a one-parameter group of orthogonal matrices preserving the Gaussian measure, inducing a strongly continuous group of linear isometries `gaussFlowOp G d t` that preserves `polyGaussCore`.
:::

:::paragraph
`BookProof/Qym/ChapterYangMillsGaussGenerator.lean` discharges the analytic generator identity: combining the chain rule for `MvPolynomial.eval` along $`E(t)`, polynomial growth estimates, and dominated convergence proves `hasDerivAt_gaussFlowOp` in $`L^2(\mathbb{R}^{99})`. As a result, the closure of `gaussPMap` is skew-adjoint (`gaussPMap_closure_skewAdjoint`), `gaussChargeSelfAdjoint` makes $`i\mathcal{G}_d` self-adjoint, and `gaussFlowOp_eq_stoneU` identifies the concrete rotation flow with Stone's unitary group of the Gauss charge. Meanwhile, the proposed graph-norm core-density condition `HamControlsChargeOnCore` is *refuted* on the `99`-coordinate jet core by `BookProof/Qym/ChapterYangMillsGaussDominationBoundary.lean` (`not_hamControlsChargeOnCore`): on $`x_N = X_{\mathrm{idxD}\,0\,0\,1}^N`, the Gauss charge equals one monomial block growing as $`N\sqrt{2N - 1}` while `ymHamiltonian` remains bounded by $`\mathrm{hamConst}(G)\,\|x_N\|`. Any graph-norm regularity statement for the closed non-abelian Gauss charge therefore requires a different formulation or arena.
:::

```
#check @BookProof.Qym.GaussRotationFlow.gaussFlowOp
#check @BookProof.Qym.GaussRotationFlow.gaussFlowOp_mem_core
#check @BookProof.Qym.GaussGenerator.hasDerivAt_gaussFlowOp
#check @BookProof.Qym.GaussGenerator.gaussPMap_closure_skewAdjoint
#check @BookProof.Qym.GaussGenerator.gaussChargeSelfAdjoint
#check @BookProof.Qym.GaussGenerator.gaussFlowOp_eq_stoneU
#check @BookProof.Qym.GaussDominationBoundary.gaussEndo_X_pow_eq_monomial
#check @BookProof.Qym.GaussDominationBoundary.not_hamControlsChargeOnCore
```

## The `idxD` Counterexample: No Per-Monomial Domination

:::paragraph
One tempting approach to proving graph-norm domination between the Gauss charge and the Hamiltonian is to bound each monomial block $`v_i \partial_i` individually against $`H`, i.e. $`\|v_i \partial_i x\| \le C(\|H x\| + \|x\|)`. `BookProof/Qym/ChapterYangMillsIdxDBound.lean` refutes this per-monomial domination for every non-abelian `GaugeAlgebra 8` with $`f_{012} \neq 0` (`not_monomialDomination`).
:::

:::paragraph
The counterexample chooses the jet coordinate $`i = \mathrm{idxD}\ 0\ 0\ 1`, colour $`d = 2`, and the monomial family $`x_N = X_i^N`. Because `idxD 0 0 1` appears in the magnetic polynomial $`B_m` only with the vanishing Levi-Civita factor $`\varepsilon_{\cdot 0 0} = 0` and all momenta $`\pi_m` act only on field coordinates `idxA`, the Hamiltonian $`H` is completely independent of $`X_i`. Fubini factorization over Gaussian integrals then keeps $`\|H x_N\| \le K \|x_N\|` uniformly in $`N` (`ham_pow`), whereas $`\|v_i \partial_i x_N\| / \|x_N\| \sim N / \sqrt{2N-1} \to \infty` (`monoBlock_pow`). Any genuine graph-norm comparison between the Gauss charge and $`H` must therefore exploit cancellation across the full Gauss sum rather than bounding individual monomials.
:::

```
#check @BookProof.Qym.IdxDBound.monoBlock_pow
#check @BookProof.Qym.IdxDBound.ham_pow
#check @BookProof.Qym.IdxDBound.not_monomialDomination
```

## Classical Spatial-Profile Comparison Controls (Packet Floors and Widening Scaling)

:::paragraph
As *comparison controls* — distinct from `book.tex`'s primary direct-Fourier nested-Fock operator `ymMomContModel` — `BookProof/Qym/ChapterYangMillsPacketFloor.lean` and `ChapterYangMillsPacketCharge.lean` analyze finite sets of localized spatial profiles whose amplitudes serve as inner Mehler coordinates (see also {ref "yang-mills-spectators"}[Two spectator modes]):
:::

* *Three-profile floor ($`18.5`) and seeded Ritz bound.* Completing the square pairs the cubic interaction with one quartic wall ($`X^2 Y^2`), leaving three harmonic oscillators whose stiffnesses exceed frequencies $`6, 12, 19` (`packet_form_floor`). Hence at every Hermite degree and every coupling $`g`, the three-profile packet energy is bounded below by $`(6 + 12 + 19)/2 = 37/2 = 18.5` (`fixture_form_floor`). At $`g = 2`, an explicit Gaussian seed has energy below $`32`, bounding the lowest Ritz error by less than $`13.5` (`seeded_ritz_error`).
* *Widening scaling ($`1/L`) destroys fixed-profile floors.* Dilating the three spatial profiles by $`x \mapsto x/L` (`widen`) and squeezing the Gaussian amplitude standard deviation to $`1/L` scales the trial Gaussian energy precisely as $`1/L` (`widened_gaussian_energy`), so no positive constant bounds those raw widened trial energies below at fixed bare coupling (`widened_gaussian_below`).
* *Two-profile Gauss-charge check.* A local gauge transformation at the same spatial width shifts the first amplitude by half its standard deviation. `BookProof.YangMillsPacketCharge` formalizes the projected Weyl-ordered Gauss charge (`charge_dense_symmetric`): on divergence-free (transverse) spatial profiles, every projected Gauss charge annihilates the Gaussian vacuum (`transverse_charge_vacuum`), whereas including a longitudinal profile driven by the same gauge parameter reveals a finite full-direction charge norm (`local_charge_vacuum`, `squeezed_charge_floor`). A zero projected residual can therefore hide a finite full-direction gauge error unless the full orbit and omitted modes are accounted for.

```
#check @BookProof.YangMillsPacketFloor.packet_form_floor
#check @BookProof.YangMillsPacketFloor.fixture_form_floor
#check @BookProof.YangMillsPacketFloor.widened_gaussian_energy
#check @BookProof.YangMillsPacketFloor.widened_gaussian_below
#check @BookProof.YangMillsPacketFloor.seeded_ritz_error
#check @BookProof.YangMillsPacketCharge.charge_dense_symmetric
#check @BookProof.YangMillsPacketCharge.local_charge_vacuum
#check @BookProof.YangMillsPacketCharge.transverse_charge_vacuum
#check @BookProof.YangMillsPacketCharge.squeezed_charge_floor
```

# Arbitrary SU(N) Symmetry, Colour Flows, and the Local-vs-Global Boundary

:::paragraph
Moving beyond $`SU(3)` alone, `BookProof/Qym/ChapterYangMillsSUNSymmetry.lean` (`BookProof.YangMillsSUNSymmetry`) constructs the Hermitian traceless generalized Gell-Mann generators `suNGen N hN` and totally antisymmetric structure constants `suNFabc N hN` for *every* $`N \ge 2` (`suNGen_isHermitian`, `suNGen_trace_zero`, `suNGen_traceOrthonormal`, `suNGen_closes`, `suNFabc_nonabelian`), yielding `suNGaugeAlgebra N hN : GaugeAlgebra (N^2 - 1)` alongside the concrete 8-generator $`SU(3)` closure `su3gen_closes`, `su3GaugeAlgebra`, and the unshifted ground-energy floor `su3_ym_fock_mass_gap_unconditional` ($`\lambda_0(H_1) \ge 1/2` above the empty zero-Universe outer vacuum $`\Omega_{\mathrm{out}}`, *not* the physical 1-Universe excitation mass gap $`\lambda_1(H_1) - \lambda_0(H_1)`). On the continuous-momentum `(k, A)` model `ymMomContModel`, the BRST charge is strictly nilpotent and commutes with `ymMomContH` (`ymMomContOmega_nilpotent`, `ymMomContOmega_comm_H`), while the adjoint flow `adFlow` preserves structure constants (`adFlow_preserves_f`) and induces inner and outer global colour-rotation unitaries that commute unconditionally with the Friedrichs Stone flows and spectral PVMs (`ymMomContColorFlowOp_comm_stoneFlows`, `ymMomContColorFlowOp_comm_innerStoneFlow`, `ymMomContOuterColorFlowOp_comm_outerStoneFlow`), packaged alongside the unshifted ground-energy floor in `suNMomCont_gauge_invariant_mass_gap`.
:::

:::paragraph
`BookProof/Qym/ChapterYangMillsSUNFlow.lean` (`BookProof.YangMillsSUNFlow`) closes the matching unconditional global colour-rotation bridge on the $`99`-coordinate jet Hamiltonian `ymHamiltonian`: `gaussFlow_eq_blockAdFlow` identifies the matrix flow `gaussFlow` with block-diagonal adjoint rotations (`ymBlockColorMat`), `rotPoly_ymPoly` establishes polynomial invariance, `ymColourRotationU_comm_stoneFlows`, `ymColourRotationU_comm_ymInnerPvm`, and `ymOuterColourRotationU_comm_ymOuterPvm` establish inner/outer Stone and PVM commutation, and `ymGaussStone_comm_ymInnerStone` connects the residual Gauss Stone group directly to the inner dynamics. At the same time, the local-vs-global boundary on decoupled `(k, A)` is pinned sharply: the abelian local Gauss divergence shift commutes with the $`g = 0` Hamiltonian (`ymMomCont_abelian_local_gauss_comm`), whereas for every $`N \ge 2` and $`g \neq 0` that non-covariant abelian shift fails to commute with the interacting Hamiltonian (`ymMomCont_local_shift_not_comm_of_nonabelian`, `suNMomCont_local_shift_not_comm`).
:::

```
#check @BookProof.YangMillsSUNSymmetry.suNGen_closes
#check @BookProof.YangMillsSUNSymmetry.suNFabc_nonabelian
#check @BookProof.YangMillsSUNSymmetry.su3gen_closes
#check @BookProof.YangMillsSUNSymmetry.ymMomContOmega_nilpotent
#check @BookProof.YangMillsSUNSymmetry.ymMomContOmega_comm_H
#check @BookProof.YangMillsSUNSymmetry.suNMomCont_gauge_invariant_mass_gap
#check @BookProof.YangMillsSUNFlow.gaussFlow_eq_blockAdFlow
#check @BookProof.YangMillsSUNFlow.ymColourRotationU_comm_ymInnerPvm
#check @BookProof.YangMillsSUNFlow.ymOuterColourRotationU_comm_ymOuterPvm
#check @BookProof.YangMillsSUNFlow.ymGaussStone_comm_ymInnerStone
#check @BookProof.YangMillsSUNFlow.ymMomCont_abelian_local_gauss_comm
#check @BookProof.YangMillsSUNFlow.suNMomCont_local_shift_not_comm
```

# Unconditional Unshifted Ground-Energy Floor (Tier 2: Bilinear Slicing)

:::paragraph
`BookProof/Qym/ChapterYangMillsMomContGap.lean` (`BookProof.YangMillsMomContGap`) proves the unconditional *Tier-2* unshifted ground-state energy floor $`\lambda_0(h) \ge \mu > 0` separating the empty zero-Universe outer vacuum $`\Omega_{\mathrm{out}}` from the one-Universe sector — for *both* direct-Fourier `ymMomContModel` on $`L^2(\mathbb{R}^3_k \times \mathbb{R}^{3 N_c}_A)` and the `99`-coordinate jet Hamiltonian `ymHamiltonian` on $`L^2(\mathbb{R}^{99})`.
:::

:::paragraph
The analytic mechanism is elementary two-coordinate bilinear uncertainty slicing (`bilinear_slice_lower_bound`): whenever a positive symmetric operator controls two conjugate momenta $`p_1, p_2` plus a bilinear magnetic commutator term $`\alpha^2 (q_1 - s_0)^2 (q_2 - t_0)^2`, integrating the 1D shifted harmonic oscillator bound against the resulting linear well gives the exact cube-root floor $`(\alpha^2 / 32)^{1/3}`. Slicing two distinct gauge-field coordinates $`(A_{0,b}, A_{1,c})` in $`B_{2,a}` yields `su2MomCont_outer_gap` with $`\mu = (g^2 / 32)^{1/3} > 0` for $`g \neq 0`, `su3MomCont_outer_gap`, and the exact jet-space dichotomy `ym_ritzInf_pos_iff_not_symm`: $`0 < \operatorname{ritzInf}(H_1, \mathrm{polyGaussCore})` holds *if and only if* $`f_{abc}` is not symmetric in its last two colour slots. Crucially, this Tier-2 floor concerns the *unshifted* Hamiltonian above empty $`\Omega_{\mathrm{out}}`: subtracting $`\lambda_0(h) I` to set the 1-Universe ground state to energy $`0` cancels it out, so the physical 1-Universe excitation mass gap requires the separate Tier-3 spectral proof below.
:::

```
#check @BookProof.YangMillsMomContGap.bilinear_slice_lower_bound
#check @BookProof.YangMillsMomContGap.commForm_bilinear_decomp
#check @BookProof.YangMillsMomContGap.ymMomCont_inner_gap
#check @BookProof.YangMillsMomContGap.ymMomCont_closure_floor
#check @BookProof.YangMillsMomContGap.ymMomCont_outer_gap
#check @BookProof.YangMillsMomContGap.su2MomCont_outer_gap
#check @BookProof.YangMillsMomContGap.su3MomCont_outer_gap
#check @BookProof.YangMillsMomContGap.magPoly_bilinear_decomp
#check @BookProof.YangMillsMomContGap.ymHamiltonian_inner_gap
#check @BookProof.YangMillsMomContGap.ym_ritzInf_pos_iff_not_symm
#check @BookProof.YangMillsMomContGap.ym_fock_mass_gap_unconditional
```

# Existence, Uniqueness, Momentum Constraint, and BRST Descent

:::paragraph
In `book.tex`'s continuous-momentum nested-Fock formalism, `BookProof/Qym/ChapterYangMillsExistenceUniqueness.lean` (`BookProof.YangMillsExistenceUniqueness`) closes full existence and uniqueness for arbitrary $`SU(N)` ($`N \ge 2`, including explicit `SU(2)` and `SU(3)` bundles `suN`/`su2`/`su3_ymMomCont_existence_and_uniqueness`):
:::

* *Unique self-adjoint extensions and Stone flows:* Essential self-adjointness yields unique inner and outer self-adjoint extensions and unique Stone unitary flows (`ymMomCont_inner_unique_selfAdjointExtension`, `ymMomCont_outer_unique_selfAdjointExtension`, `ymMomCont_innerStoneFlow_unique`, `ymMomCont_outerStoneFlow_unique`), linked unconditionally by $`\Gamma(e^{-it h_F}) = e^{-it (d\Gamma(h))_F}` (`ymMomCont_outerStoneFlow_eq_gammaBosonic`) and $`n`-Universe pure-power return-amplitude factorization (`ymMomCont_outer_purePow_return_amplitude`).
* *Spatial translations, Dirac obstructions, and the `book.tex` $`\vec{k} = \vec{0}` observable limit:* Spatial translations `ymMomContTranslationU a` and `ymMomContOuterTranslationU a` commute unconditionally with the inner/outer Stone flows and global $`SU(N)` colour rotations. Extending Dirac's obstruction to continuous $`L^2(\mathbb{R}^3_k \times \mathbb{R}^{3 N_c}_A)`, no nonzero vector is translation-invariant, no pure projector commutes with all translations, and constant-in-$`\vec{k}` plane waves fail square integrability (`ymMomCont_no_translation_invariant_nonzero_vector`, `ymMomCont_pure_projector_not_translation_invariant`, `ymMomCont_const_k_not_square_integrable`). Instead, finite-weight `DensityMix` ensembles preserve exact return amplitudes (`ymTranslationMix_return_amplitude_eq`), and `ymMomCont_k0_bounded_continuous_observable_limit` proves `book.tex`'s momentum-constraint concentration theorem: for every bounded strongly measurable observable continuous at $`\vec{k} = \vec{0}`, the expectation in normalized momentum-constrained states converges to its direct $`\vec{k} = \vec{0}` value.
* *Closed colour-singlet subspaces and algebraic BRST descent:* Global $`SU(N)` colour-singlet subspaces are closed and invariant under both Stone evolution and spatial translations (`ymMomContInnerSinglet_isClosed`, `ymMomContOuterSinglet_isClosed`), and the Hamiltonian descends uniquely to algebraic BRST cohomology $`\ker \Omega / \operatorname{im} \Omega` (`ymMomContBrstHam_mkQ`, `ymMomContBrstHam_unique`), with ghost-vacuum equivalence `ymMomCont_brst_ghostVac_iff_gauss_zero`.

```
#check @BookProof.YangMillsExistenceUniqueness.ymMomCont_inner_unique_selfAdjointExtension
#check @BookProof.YangMillsExistenceUniqueness.ymMomCont_outer_unique_selfAdjointExtension
#check @BookProof.YangMillsExistenceUniqueness.ymMomCont_outerStoneFlow_eq_gammaBosonic
#check @BookProof.YangMillsExistenceUniqueness.ymMomCont_outer_purePow_return_amplitude
#check @BookProof.YangMillsExistenceUniqueness.ymMomContTranslationU_comm_innerStoneFlow
#check @BookProof.YangMillsExistenceUniqueness.ymMomContOuterTranslationU_comm_outerStoneFlow
#check @BookProof.YangMillsExistenceUniqueness.ymMomCont_no_translation_invariant_nonzero_vector
#check @BookProof.YangMillsExistenceUniqueness.ymMomCont_pure_projector_not_translation_invariant
#check @BookProof.YangMillsExistenceUniqueness.ymMomCont_const_k_not_square_integrable
#check @BookProof.YangMillsExistenceUniqueness.ymTranslationMix_return_amplitude_eq
#check @BookProof.YangMillsExistenceUniqueness.ymMomCont_k0_bounded_continuous_observable_limit
#check @BookProof.YangMillsExistenceUniqueness.ymMomContInnerSinglet_isClosed
#check @BookProof.YangMillsExistenceUniqueness.ymMomContOuterSinglet_isClosed
#check @BookProof.YangMillsExistenceUniqueness.ymMomContBrstHam_mkQ
#check @BookProof.YangMillsExistenceUniqueness.ymMomContBrstHam_unique
#check @BookProof.YangMillsExistenceUniqueness.ymMomCont_brst_ghostVac_iff_gauss_zero
#check @BookProof.YangMillsExistenceUniqueness.suN_ymMomCont_existence_and_uniqueness
#check @BookProof.YangMillsExistenceUniqueness.su2_ymMomCont_existence_and_uniqueness
#check @BookProof.YangMillsExistenceUniqueness.su3_ymMomCont_existence_and_uniqueness
```

# Unconditional Rest-Frame Excitation Mass Gap for All SU(N) (Tier 3)

:::paragraph
*Intuition: why non-abelian $`SU(N)` is gapped while abelian QED is not.*
In {ref "free-field"}[continuous-momentum QED] ($`f_{abc} = 0`), setting
$`\vec{k} = \vec{0}` erases the magnetic energy $`\tfrac12|\vec{k} \times \vec{A}|^2`
completely, leaving a free particle on $`\mathbb{R}^3_A` with continuous,
gapless spectrum down to zero. In non-abelian $`SU(N)` Yang–Mills ($`N \ge 2`,
$`g \neq 0`), setting $`\vec{k} = \vec{0}` leaves behind the quartic commutator
potential $`\tfrac{g^2}{8}\sum_{i,a}(\varepsilon_{ijk} f_{abc} A_{jb} A_{kc})^2`.
Although that potential vanishes along flat abelian valleys where all
$`\vec{A}_a` commute, moving transversely out of a valley raises the energy as
a quadratic harmonic wall whose frequency *grows linearly with distance* along
the valley. By the quantum uncertainty principle (Simon's slice inequality),
zero-point confinement turns the classical flat valley into a discrete quantum
spectrum! In {ref "standard-model"}[the Standard Model chapter], this exact
contrast reappears inside one unified theory as `sm_sector_mass_gap_dichotomy`:
massive confining QCD ($`SU(3)_C`), weak ($`SU(2)_L`), and radial Higgs sectors
alongside the gapless unbroken $`U(1)_{\mathrm{em}}` photon.
:::

:::paragraph
Combining `BookProof/Qym/ChapterYangMillsK0ExcitationGap.lean`, `ChapterYangMillsK0FreeResolvent.lean`, and `ChapterYangMillsK0MassGap.lean` proves the *unconditional qualitative physical 1-Universe rest-frame ($`\vec{k} = \vec{0}`) excitation mass gap* $`M_{\mathrm{phys}}(g) = \lambda_1(h(\vec{0})) - \lambda_0(h(\vec{0})) > 0` for *every* $`SU(N)` ($`N \ge 2`, $`g \neq 0`) — including explicit `SU(2)` and `SU(3)` specializations, global-$`SU(N)` colour-singlet sector inheritance, and a vanishing Borel PVM spectral projection on $`(\mu, \mu + \delta)`. The proof proceeds in four transparent steps and uses *no* Brownian motion, Feynman–Kac formula, or Trotter product formula:
:::

1. *Rest-frame $`\vec{k} = \vec{0}` concentration, full-vector $`\vec{q} \to \vec{0}` continuity, and Lüscher scaling.* `ymMomCont_k0_concentration` concentrates `ymMomContModel` onto the rest-frame core `ymK0Model` on $`L^2(\mathbb{R}^{3 N_c}_A)` (`ymK0_inner_esa`, `ymK0_outer_esa`), and `ymK0_fiberModel_strong_resolvent_continuity_momentum` proves strong-resolvent continuity as the full momentum vector $`\vec{q} \to \vec{0}`. The abelian $`g = 0` control has no gap (`ymK0_abelian_no_gap`). Under unitary dilation $`A_{ia} \mapsto g^{-1/3} A_{ia}`, `evalR_commPotential_dilation` (`ChapterYangMillsLuscherScaling.lean`) establishes exact $`g^{2/3}` homogeneity of the $`\vec{k} = \vec{0}` potential, and `ChapterYangMillsGlueballSeeds.lean` constructs colour-singlet $`0^{++}`, $`2^{++}`, and $`0^{-+}` polynomial seeds (`colorDer_seed0pp`, `colorDer_seed2ppTraceless`, `colorDer_seed0mp`).
2. *Simon confining bound and Rellich compact resolvent for all $`SU(N)` ($`N \ge 2`, $`g \neq 0`).* Trivial center and compact-sphere $`\ell^1` adjoint coercivity (`suNFabc_ad_injective`, `suNFabc_ad_l1_lower_bound`) establish Simon's confining lower bound `suN_ymK0_confining_bound`: $`c_1 \sum_m \|\pi_m p\|^2 + c_2 \int \|A\|\,|p|^2 \le Q_{k=0}(p)`. Cutoff approximation and Hermite truncation discharge Rellich compactness of the form embedding unconditionally (`suN_ymK0_compactFormEmbedding`), yielding compact Friedrichs resolvent and a discrete bottom spectrum.
3. *Elementary positivity improving of $`(H + 1)^{-1}`.* `ChapterYangMillsK0FreeResolvent.lean` builds the Gaussian heat kernel, free heat semigroup, and free resolvent $`R_0(\lambda) = (-\tfrac12\Delta + \lambda)^{-1}` on $`L^2(\mathbb{R}^{3 N_c}_A)`. `ChapterYangMillsK0MassGap.lean` then proves positivity preservation of $`R = (H + 1)^{-1}` and $`R_2 = (H + 2)^{-1}` by a strongly convergent truncated-potential Neumann series, derives $`L^2`-nonnegativity of $`R f - R_2 (R f) = R_2 f`, shows that the positivity support $`S = \{x \mid 0 < (R f)(x)\}` commutes with $`R_2`, and concludes by 1D $`H^1`-slice FTC/Cauchy–Schwarz and connectedness of $`\mathbb{R}` that $`\mathrm{vol}(S) = 0` or $`\mathrm{vol}(S^c) = 0`. Injectivity of $`R` rules out $`\mathrm{vol}(S) = 0`, establishing `ymK0_friedrichsResolvent_positivityImproving` unconditionally.
4. *Simple real colour-invariant ground state, strict excitation gap, colour-singlet inheritance, and PVM spectral gap.* Perron–Frobenius uniqueness combines with compact resolvent and global colour covariance (`ymK0_simpleGround_real_colorInvariant`) to produce a unique real unit ground state $`\psi` at energy $`\mu = \|R\|^{-1} - 1 > 0` that is automatically invariant under every global $`SU(N)` colour rotation, plus a strict gap $`\delta > 0` on $`\psi^\perp` (`suN_ymK0Inner_exists_excited_form_gap`, `suN_ymK0Inner_singlet_excited_mass_gap`, `suN_ymK0InnerPvm_excited_spectral_gap`), along with explicit `SU(2)` and `SU(3)` specializations. On the numerical side, `ChapterYangMillsExcitationGapCert.lean` verifies finite-core dyadic stopping-rule witnesses (`su2_certified_positive_margin`, `su3_certified_positive_margin`) while the infinite-space quantitative SIRK tail/leakage bound remains open.

```
#check @BookProof.YangMillsK0ExcitationGap.ymK0_inner_esa
#check @BookProof.YangMillsK0ExcitationGap.ymK0_outer_esa
#check @BookProof.YangMillsK0ExcitationGap.ymMomCont_k0_concentration
#check @BookProof.YangMillsK0ExcitationGap.ymK0_fiberModel_strong_resolvent_continuity_momentum
#check @BookProof.YangMillsK0ExcitationGap.suNFabc_ad_injective
#check @BookProof.YangMillsK0ExcitationGap.suNFabc_ad_l1_lower_bound
#check @BookProof.YangMillsK0ExcitationGap.suN_ymK0_confining_bound
#check @BookProof.YangMillsK0ExcitationGap.suN_ymK0_compactFormEmbedding
#check @BookProof.YangMillsK0ExcitationGap.ymK0_simpleGround_real_colorInvariant
#check @BookProof.YangMillsK0ExcitationGap.ymK0_abelian_no_gap
#check @BookProof.YangMillsK0MassGap.ymK0_friedrichsResolvent_positivityImproving
#check @BookProof.YangMillsK0MassGap.suN_ymK0_friedrichsResolvent_positivityImproving
#check @BookProof.YangMillsK0MassGap.suN_ymK0Inner_exists_excited_form_gap
#check @BookProof.YangMillsK0MassGap.suN_ymK0Inner_singlet_excited_mass_gap
#check @BookProof.YangMillsK0MassGap.suN_ymK0InnerPvm_excited_spectral_gap
#check @BookProof.YangMillsK0MassGap.su2_ymK0_friedrichsResolvent_positivityImproving
#check @BookProof.YangMillsK0MassGap.su2_ymK0Inner_exists_excited_form_gap
#check @BookProof.YangMillsK0MassGap.su2_ymK0InnerPvm_top_ground_projection
#check @BookProof.YangMillsK0MassGap.su2_ymK0FiberModel_zero_exists_excited_form_gap
#check @BookProof.YangMillsK0MassGap.su2_ymK0Inner_singlet_excited_mass_gap
#check @BookProof.YangMillsK0MassGap.su3_ymK0_friedrichsResolvent_positivityImproving
#check @BookProof.YangMillsK0MassGap.su3_ymK0Inner_exists_excited_form_gap
#check @BookProof.YangMillsK0MassGap.su3_ymK0Inner_singlet_excited_mass_gap
#check @BookProof.YangMillsK0MassGap.su3_ymK0InnerPvm_excited_spectral_gap
#check @BookProof.Qym.LuscherScaling.evalR_commPotential_dilation
#check @BookProof.Qym.GlueballSeeds.colorDer_seed0pp
#check @BookProof.Qym.GlueballSeeds.colorDer_seed2ppTraceless
#check @BookProof.Qym.GlueballSeeds.colorDer_seed0mp
#check @BookProof.YangMillsExcitationGapCert.su2_certified_positive_margin
#check @BookProof.YangMillsExcitationGapCert.su3_certified_positive_margin
```

# Longitudinal Gauge Fixing and Partially-Diagonal Densities

:::paragraph
After Weyl gauge $`A_0^a = 0`, `BookProof/Qym/ChapterYangMillsLongitudinalBrstDensity.lean`
(`BookProof.YangMillsLongitudinalBrstDensity`, 78 audited theorems in
`Work/YangMillsLongitudinalBrstDensityAudit.lean` strictly under `propext`,
`Classical.choice`, `Quot.sound`) formalizes longitudinal momentum-space gauge
fixing for arbitrary $`SU(N)` ($`N \ge 2`), with explicit `SU(3)`, `SU(2)`, and
`U(1)` specializations:
:::

* *Helmholtz split and direct-Fourier Faddeev–Popov operator.* Decomposing each colour potential along $`\hat{k}` as $`\vec{A}^a = A_\parallel^a \hat{k} + \vec{A}_\perp^a` (`ymGaugeVec_eq_long_add_trans`, `ymGaugeVec_norm_sq`), the cross product depends only on transverse modes (`vec3Cross_eq_cross_trans`), global adjoint rotations preserve $`\vec{k}` and Lebesgue measure (`measurePreserving_adFlow`, `measurePreserving_adFlow_complex`), and the real single-mode direct-Fourier Faddeev–Popov operator $`M_{\mathrm{YM}}(k, A_\parallel) = |k| I_{N_c} - g\,\mathrm{ad}(A_\parallel)` is strictly coercive ($`\|M_{\mathrm{YM}} v\|^2 \ge |k|^2 \|v\|^2`), giving *zero single-mode Gribov horizon* ($`\det M_{\mathrm{YM}} \ne 0`, `ymFpMat_det_ne_zero`) for all $`\vec{k} \ne \vec{0}` and real $`A_\parallel`.
* *Positive-definite CAR-ghost BRST gauge fixing.* With positive-definite CAR ghosts (zero Krein metric), the longitudinal gauge-fixing fermion $`\Psi_\parallel = \sum_a (\vec{k}\cdot\vec{A}^a)\beta_a` produces a BRST-closed gauge-fixing term (`ymLongBrstGaugeFix_brst_closed`, `ymLongBrstGaugeFix_exact_formula`) whose $`U(1)` local specialization yields the exact ghost mass term (`ymU1LongBrstGaugeFix_eq`) and its annihilation-operator counterpart (`ymU1AnnihBrstGaugeFix_eq`).
* *Two-part longitudinal obstruction (neither $`a_\parallel^a` nor coherent states).* First, with $`[A, \pi_A] = i` and $`\pi_A = -i\partial_A`, we have $`i\pi_A = \partial_A`, so the *plus* sign $`a_\parallel^a = (A_\parallel^a + i\pi_\parallel^a)/\sqrt{2}` (Mehler $`e^{-\|x\|^2/4}` form: $`\tfrac{1}{2}A_\parallel^a + i\pi_\parallel^a = \hat{k}\cdot\nabla_{A^a}`) is annihilation (`ymLongAnnihPoly_eq_plus_i_pi`, `ymLongAnnihPoly_one_eq_zero`), while the minus sign is creation; since $`[a_\parallel^a, (a_\parallel^b)^\dagger] = \delta_{ab} \ne 0`, $`a_\parallel^a` is *non-normal* (`ymLongAnnih_nonNormal`) and has no orthonormal eigenbasis. Second, *longitudinal coherent states* $`|\alpha_\parallel\rangle\langle\alpha_\parallel|` are *also* impossible for the longitudinal sector: distinct states are non-orthogonal ($`|\langle\psi_\alpha, \psi_\beta\rangle|^2 = e^{-|\alpha-\beta|^2} > 0`, `cohWavefn1D_overlap_norm_sq`), every projector kernel $`\psi_\alpha(x)\psi_\alpha(y)^*` is nonzero off the $`A_\parallel`-diagonal (`cohWavefn1D_kernel_offDiag_ne_zero`, with strictly positive real part for every real-slice convex mixture `cohWavefn1D_real_mix_offDiag_pos`), every state or convex mixture satisfies $`\langle\pi_\parallel^2\rangle = \tfrac{1}{2} + 2(\operatorname{Im}\alpha)^2 \ge \tfrac{1}{2} > 0` (`cohWavefn1D_longMomSq_eq`, `cohMix_longMomSq_ge_half`, `cohMultiMode_longMomSq_ge`, violating $`\pi_\parallel = 0`), and complexifying $`A_\parallel \to \alpha_\parallel` destroys global Faddeev–Popov invertibility (`su2_ymCohFpMat_singular_imag`: $`\det M_{\mathrm{coh}} = 0` at $`\alpha_2 = i|k|/(g\sqrt{2})` despite real-slice reduction and small-imaginary ball invertibility).
* *Mandatory $`A_\parallel`-diagonal longitudinal density and arbitrary perpendicular sector.* Consequently, the density matrix *must be diagonal in $`A_\parallel^a` itself* (`YmLongDiagDensity`, `YmLongDiagMixedDensity`), killing all longitudinal off-diagonal kernels while *only the perpendicular components* $`\vec{A}_\perp^a` in $`H_\perp` admit an arbitrary quantum density matrix — pure superpositions, mixed states, and transverse coherent states (`ymLongDiagMixedDensity_allows_transverse_cohState`).

:::paragraph
*Honest boundary.* The zero-horizon theorem governs the real single-mode
direct-Fourier operator $`M_{\mathrm{YM}}(k, A_\parallel)` (while complexified
$`M_{\mathrm{coh}}(k, \alpha_\parallel)` stays invertible only inside a bounded
imaginary-part ball and develops spurious zeros outside it); multi-mode continuum
spatial-gradient operators $`M(\vec{x})` and interacting non-abelian local-shift
BRST invariance (`suNMomCont_local_shift_not_comm`) remain separate open boundaries.
:::

# Summary and Honest Boundaries

The formal core of the Timepiece Yang–Mills quantization programme establishes:

* the gauge-variant vanishing theorem (Elitzur-type no-SSB for gauge symmetry), well-definedness of gauge-invariant observables on orbits, and the clear separation between mainstream operator-valued-distribution QYM and `book.tex`'s nested-Fock/Mehler formalism (where $`[W_{ia}, U_{ia}] = 0` yields direct-Fourier `ymMomContModel` with zero convolution);
* the algebraic core of $`SU(3)` (Gell-Mann generators, Jacobi identity) and arbitrary $`SU(N)` ($`N \ge 2`), the non-abelian field strength and Bianchi identity, the Heisenberg/Weyl relations, and the nilpotent BRST charge (`ymMomContOmega_nilpotent`, `ymMomContOmega_comm_H`);
* concrete realization on $`L^2(\mathbb{R}^{99})` (`ym_h_esa`, `ym_dGamma_esa`, `ym_bosonicFock_esa`), the unitary Mehler bridge, Friedrichs extension and Hashimoto/Galerkin selection, full fermionic/graded Fock spaces $`\Gamma^s \otimes \Gamma^a`, the product-to-sum Stone bridge, the countable occupation/Fock isometry and non-diagonal `dΓ(A)` lift on `hbosonicFock (L²(ℝ⁹⁹))`, and the weighted-commutator gate dichotomy (`wCommBound_symm_iff_abelian`);
* *full existence and uniqueness in `book.tex`'s nested-Fock formalism* (`ChapterYangMillsExistenceUniqueness.lean`): unique self-adjoint extensions and Stone flows, $`\Gamma(e^{-it h_F}) = e^{-it (d\Gamma(h))_F}` with $`n`-Universe factorization, spatial translations and Dirac's $`L^2` obstructions, `DensityMix` invariance, the bounded continuous-in-$`\vec{k}` observable limit (`ymMomCont_k0_bounded_continuous_observable_limit`), closed global-$`SU(N)` singlet subspaces, and unique BRST cohomology Hamiltonian descent;
* *Tier-2 unconditional unshifted ground-energy floor* (`ChapterYangMillsMomContGap.lean`): $`\lambda_0(h) \ge \mu > 0` above empty $`\Omega_{\mathrm{out}}` for both `ymMomContModel` (`su2MomCont_outer_gap` with $`\mu = (g^2/32)^{1/3}`, `su3MomCont_outer_gap`) and `99`-coord `ymHamiltonian` (`ym_ritzInf_pos_iff_not_symm`, `ym_fock_mass_gap_unconditional`);
* *Tier-3 unconditional qualitative physical 1-Universe rest-frame ($`\vec{k} = \vec{0}`) excitation mass gap for all $`SU(N)` ($`N \ge 2`, $`g \neq 0`)* (`ChapterYangMillsK0ExcitationGap.lean`, `ChapterYangMillsK0FreeResolvent.lean`, `ChapterYangMillsK0MassGap.lean`): Simon confining bound, Rellich compact resolvent, full-vector $`\vec{q} \to \vec{0}` strong-resolvent continuity, elementary positivity improving of $`(H + 1)^{-1}` (no Brownian motion, Feynman–Kac, or Trotter formula), simple real colour-invariant ground state, strict excitation gap $`M_{\mathrm{phys}}(g) = \lambda_1(h(\vec{0})) - \lambda_0(h(\vec{0})) > 0`, global-$`SU(N)` singlet inheritance, and PVM spectral gap (with explicit `SU(2)` and `SU(3)` specializations);
* skew-adjointness of the residual Gauss charge closure and global colour-rotation Stone/PVM commutation, the sharp abelian-vs-nonabelian local-shift boundary (`ymMomCont_abelian_local_gauss_comm` vs. `suNMomCont_local_shift_not_comm`), the `idxD` and `HamControlsChargeOnCore` refutations (`not_monomialDomination`, `not_hamControlsChargeOnCore`), Lüscher $`g^{2/3}` scaling and glueball seeds, and finite-core dyadic SIRK witnesses (`ChapterYangMillsExcitationGapCert.lean`).

:::paragraph
*Honest boundaries.* Keep the four tiers strictly separated: (1) empty outer vacuum $`\Omega_{\mathrm{out}}` ($`n = 0`); (2) proved Tier-2 unshifted ground-energy floor $`\lambda_0(h) \ge \mu > 0` (`Y2`/`U4`); (3) Tier-3 physical 1-Universe rest-frame ($`\vec{k} = \vec{0}`) excitation mass gap $`M_{\mathrm{phys}}(g) = \lambda_1(h(\vec{0})) - \lambda_0(h(\vec{0})) > 0` — *qualitative positivity is proved unconditionally for all $`SU(N)` ($`N \ge 2`, $`g \neq 0`)*, while *quantitative infinite-space SIRK lower bounds (`SM7`/`Y15b`/`YA8(a)-(b)`)* beyond finite-core dyadic witnesses remain *open*; and (4) Tier-4, the formally distinct Clay/OS 4D continuum Yang–Mills Millennium statement (full local 4D $`O(4)` Euclidean covariance and microcausality across all frames, whereas `book.tex`'s rest-frame $`\vec{P}_{\mathrm{tot}} = \vec{0}` theory uses $`O(3) \times \mathbb{Z}_2^\Theta \times \mathbb{R}_\tau` plus global total-momentum relativistic QM boosts), which remains strictly separate and *open*. On the `99`-coordinate jet core, `HamControlsChargeOnCore` is refuted (`not_hamControlsChargeOnCore`), and carrying the tensor-Fock product-flow `CLM` bound to `hbosonicFock` plus $`n \ge 2` relative-momentum scattering remain separate open items. For the free-field Gaussian measure and QED jet-space construction, see {ref "free-field"}[the free-field chapter]; for Navier–Stokes operator theory, see {ref "ns-one-particle-hamiltonian"}[the Navier–Stokes operator chapters].
:::

:::paragraph
*Archived classical spatial-profile comparison layer (aligned charts).* Five `sorry`-free chapters also sit inside the axiom gate: `ChapterYangMillsAlignedBound`, `AlignedDensity`, `AlignedHorizontal`, `AlignedVolume`, and `ChapterYangMillsFourthPacket`. They supply conditional positivity bounds and exact Gauss Gram normalisations $`\operatorname{diag}(S,M,M,M)` and $`\pi^2/\sqrt{\det}` for classical spatial-profile comparison charts (see {ref "yang-mills-spectators"}[Two spectator modes]). They belong to the classical comparison layer rather than `book.tex`'s primary direct-Fourier nested-Fock proof of the rest-frame excitation mass gap above.
:::
