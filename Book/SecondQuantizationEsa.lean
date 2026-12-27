import VersoManual

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "Second Quantization of an Essentially Self-Adjoint One-Particle Operator" =>
%%%
tag := "second-quantization-esa"
%%%

# Orientation and Status

:::paragraph
This chapter supplies the *core transfer principle* that lifts a one-particle essential
self-adjointness obligation to the nested Fock space. Every final Hamiltonian of record in
this programme is an outer second quantization $`d\Gamma(h)`, so a theorem about the
one-particle operator $`h` becomes a theorem about every particle-number sector at once. It
sits between the Navier–Stokes operator chapters
({ref "ns-one-particle-hamiltonian"}[one-particle Hamiltonian],
{ref "ns-comparison-operator"}[comparison operator]) and the field-theory sectors that
consume the lift ({ref "quantization-time-evolution"}[Yang–Mills],
{ref "lambda4-sector"}[$`\lambda\phi^4`], {ref "standard-model"}[the Standard Model],
and {ref "qg-elimination"}[quantum gravity]). Through the Kopperman–CRT bridge
(`BookProof.Ultrafinitism.ChapterKoppermanBridge`), these nested-Fock operators supply
the ZFC continuum Quantum-Hamiltonian targets approximated at large finite horizons $`M`
by the $`2M`-dimensional $`\pm 1`-commutator formalism in
{ref "ultrafinitist-smk"}[Foundations].
:::

:::paragraph
The route moves from concrete structure to abstract machinery and back to sector
instances: first, the nested Fock space built concretely (two levels of "particle", the
enclosure formula, the vacuum identity and its positivity hypothesis, and the two
algebraic checks); second, the unified six-sector enclosure table; third, the core transfer
principle and multilinear estimate assembling $`d\Gamma(h)` on the nested Fock space;
fourth, the sequence of one-particle weakenings culminating in essential self-adjointness
from $`h` alone; fifth, the Standard-Model and non-abelian Yang–Mills discharges; sixth,
restriction to the symmetric and antisymmetric sectors; seventh, general one-particle
comparison cores, stability moves, and tensor sums; eighth, the product-flow group
$`\Gamma(e^{-itA})` and general occupation orthonormal basis; ninth, the graph-norm
domain on which the closure of $`d\Gamma(A)` is a closed operator; and tenth, the
unconditional conservation of the canonical Friedrichs extension under both
$`h \mapsto d\Gamma(h)` and its unitary flow $`\Gamma(e^{-it h_F}) = e^{-it (d\Gamma(h))_F}` on
completed tensor and bosonic Fock spaces without assuming one-particle essential
self-adjointness or boundedness.
:::

:::paragraph
The proofs live in `BookProof/ChapterSecondQuantizationCoreEsa.lean`,
`BookProof/ChapterEsaOneParticleDGamma.lean`, the `*DGammaEsa` family (bounded, diagonal,
scalar, flow), `BookProof/Toolbox/ChapterTensorSumEsa.lean` and
`ChapterTensorSumChain.lean`, the permutation and statistics chapters
(`ChapterReducingSubspaceEsa`, `ChapterGroupAverageEsa`, `ChapterTensorPermutation`,
`ChapterPermutationSectorEsa`, `ChapterFockStatisticsEsa`,
`ChapterFockStatisticsCompletion`), `ChapterComparisonCoreEsa`, `ChapterSelfAdjointCoreEsa`,
the `BookProof/Qym/` product-flow, occupation-basis and graph-norm modules
(`ChapterYangMillsSecondQuantizationTensorCLM`, `Sharpness`, `Fock`, `SymmetricFock`,
`ChapterYangMillsOccupationBasis`, `ChapterYangMillsSecondQuantizationGraphNorm`, and
`ChapterYangMillsSecondQuantizationFockGraphNorm`), and
`BookProof/ChapterSecondQuantizationFriedrichs.lean`.
:::

# Nested Fock Space, Concretely

:::paragraph
An ordinary Fock space counts quanta of *one* kind. A *nested* Fock space puts a Fock
space inside a Fock space — turning a nonlinear field theory into an operator that is
*quadratic* in its outer creation and annihilation ladders:
:::

* the *inner* level holds the single-excitation state space $`\mathcal{H}_{\mathrm{inner}}` —
  continuous spatial momenta $`\vec{k} \in \mathbb{R}^3`, field amplitudes (scalar $`\varphi`,
  gauge potentials $`A_i^a`, Higgs doublet $`\varphi_a`, or fluid parcel variables), and
  any finite matter/spinor CAR space (such as the $`96` complex fermion modes of the Standard
  Model);
* the *outer* level counts whole excitations ("Universes" in the terminology of `book.tex`):
  bosonic (parity-even) inner excitations live in the symmetric Fock space
  $`\Gamma^s(\mathcal{H}_{\mathrm{even}})`, fermionic (parity-odd) inner excitations live in
  the antisymmetric Fock space $`\Gamma^a(\mathcal{H}_{\mathrm{odd}})`, and the full state
  space is the Koszul-signed tensor product
  $`\Gamma^s(\mathcal{H}_{\mathrm{even}}) \otimes \Gamma^a(\mathcal{H}_{\mathrm{odd}})`.

:::paragraph
A basis state is then as concrete as a shopping list: *two quanta of inner type $`e_3`, one
of type $`e_{17}`, none of the rest* — an occupation-number vector, finite by default. The
outer creation operator $`C^\dagger(e_i)` adds one quantum of inner type $`e_i`; the outer
annihilation operator $`A(e_j)` removes one.
:::

:::paragraph
Every final Hamiltonian of record in the programme has the same shape:
:::

$$`H \;=\; \sum_{i,j} h_{ij}\, C^\dagger(e_i)\, A(e_j) \;=\; d\Gamma(h),`

:::paragraph
with creation on the left and annihilation on the right. A quartic nonlinearity, a
non-abelian gauge interaction, a Yukawa coupling, an exponential wall, or a singular
potential enters *only* the one-particle matrix elements $`h_{ij}`; at the outer level the
operator is quadratic in the outer ladders whatever the inner operator $`h` is. On the
$`n`-particle sector, $`d\Gamma(h)` acts as the derivation
$`\sum_{r=1}^n 1 \otimes \cdots \otimes h \otimes \cdots \otimes 1`, so spectral and
self-adjointness questions for the outer Hamiltonian reduce directly to questions about
$`h`.
:::

:::paragraph
The source manuscript states this recursive construction explicitly. Its historical signed
Navier–Stokes Koopman presentation is written in the same enclosure form,
$`H = \int d^3\vec x\, a^\dagger(\vec x)\, H(\vec x)\, a(\vec x)` with
$`H(\vec x) = \pi^i(u_j u_{i,j} - \nu u_{i,jj}) + (h.c.)` — one-particle operator inside,
creation on the left and annihilation on the right — and introduces the nested Fock space
recursively: *"Since the second-quantization procedure can be applied recursively … in case
the Hamiltonian acting in the Fock-space is not quadratic in the creation/annihilation
operators, then we can consider instead a new Fock-space where the base Hilbert space is
the original Fock-space. The new Hamiltonian is quadratic in the creation/annihilation
operators."* (The historical signed inner operator is distinct from the positive eliminated
and compressible Lagrangian Navier–Stokes operators in the table below; the quotation
defines the recursive enclosure architecture, not an equality between those inner
operators.) Combined with Quadratic Ordering ({ref "free-field"}[Free fields]),
non-derivative interactions remain inside $`h`, keeping the outer Hamiltonian purely
quadratic $`d\Gamma(h)` without introducing outer quartic vertices.
:::

:::paragraph
*Four structural rules* govern every field-theory and fluid chapter that follows, and each
one prevents a classic misreading:
:::

1. *Outer vacuum annihilation vs. ground-state status (and Tier 2 vs. Tier 3).* Because every
   summand of $`\sum_{i,j} h_{ij} C^\dagger(e_i) A(e_j)` ends in an outer annihilator and
   $`A(e_j)|\Omega\rangle_{\mathrm{out}} = 0` for every $`j`, one has
   $`d\Gamma(h)|\Omega\rangle_{\mathrm{out}} = 0` for *any* one-particle operator $`h` —
   positive or not, and *without deleting any inner scalar constant*
   (`ym_fock_vacuum_annihilated`, `dGammaGraded_vacuum_annihilation`). Calling
   $`|\Omega\rangle_{\mathrm{out}}` a *ground state*, however, requires $`h \ge 0`: if $`h`
   has a negative-energy state (as happens with the first-order chiral Dirac operator),
   occupying $`n` outer quanta drives the energy to $`-\infty` as $`n \to \infty`; only when
   $`h \ge m I` with $`m > 0` on the entire inner space does the $`n`-particle sector have
   unshifted floor at least $`nm`, giving a *Tier-2* zero-Universe $`\to` one-Universe
   floor above the unique outer vacuum. An inner excitation difference
   $`M_{\mathrm{phys}} = \lambda_1(h(\vec{0})) - \lambda_0(h(\vec{0})) > 0` is the
   shift-invariant *Tier-3* physical 1-Universe excitation mass gap.
2. *The inner shift law.* For any real constant $`c`,
   $`d\Gamma(h + cI) = d\Gamma(h) + c\,\mathcal{N}_{\mathrm{out}}`, where
   $`\mathcal{N}_{\mathrm{out}} = \sum_i C^\dagger(e_i) A(e_i)` is the outer number
   operator (`outerHam_add_const`, `dGammaGraded_shift_law`). Dropping or adding a scalar
   constant inside $`h` changes the energy of every occupied outer sector by $`nc`, so inner
   constants are always preserved in the operator of record.
3. *Why products stay inside $`h` while commutators lift linearly.* Take $`B = I`: then
   $`d\Gamma(I) = \mathcal{N}_{\mathrm{out}}` acts as $`n` on the $`n`-particle sector, so
   $`d\Gamma(I)^2` acts as $`n^2` whereas $`d\Gamma(I^2) = d\Gamma(I)` acts as $`n`. They
   agree for $`n \in \{0, 1\}` and differ for every $`n \ge 2` because $`d\Gamma(B)^2`
   creates cross terms acting on two *distinct* outer particles. Interactions such as
   $`B^2` must therefore be multiplied inside $`h` first before lifting once to $`d\Gamma(h)`.
   By contrast, those cross terms cancel identically in a *commutator*, yielding the exact
   Lie-algebra homomorphism $`[d\Gamma(A), d\Gamma(B)] = d\Gamma([A, B])`
   (`hbosonicFockOp_comm`).
4. *Direct-Fourier (`[W, U] = 0`) vs. momentum convolution inside $`h`.* On `book.tex`'s
   decoupled inner space $`L^2(\mathbb{R}^3_x \times \mathbb{R}^m_Q)`, spatial coordinates
   $`x_j` and field amplitudes $`Q_a` satisfy $`[\partial_{x_j}, Q_a] = 0` and
   $`\partial_{x_j}^\dagger = -\partial_{x_j}`. Whenever a squared field-strength or
   covariant-derivative form splits as $`U_r + W_r` with anti-Hermitian linear derivative
   $`U_r` and Hermitian algebraic interaction $`W_r`, the cubic cross term vanishes
   identically:
   $`\tfrac12(U_r + W_r)^\dagger(U_r + W_r) = \tfrac12 U_r^\dagger U_r + \tfrac12 W_r^2 + \tfrac12[W_r, U_r]`
   with $`[W_r, U_r] = 0`. A direct 3D Fourier transform $`\partial_{x_j} \mapsto i k_j`
   therefore puts $`\lambda\phi^4`, QED, QYM, and all $`49` bosonic squares of the Standard
   Model directly into continuous momentum space *with zero static derivative-jet coordinates
   and zero bosonic momentum convolutions*. By contrast, Navier–Stokes advection
   $`u_j\,\partial_m u_i`, Lagrangian $`\det(I + \nabla_a \xi)`, and compressible
   density-weighted pressure $`(1/\rho)\partial_i p` genuinely multiply fields with spatial
   derivatives and become *Schwartz momentum-space convolutions* inside $`h`
   (`fourier_advection_convolution`, `fourier_densityWeightedPressure_convolution`,
   `fourier_gradProd_convolution`).

```
#check @BookProof.YangMillsFockGapChain.ym_fock_vacuum_annihilated
#check @BookProof.Phi4.Model.outerHam_add_const
#check @BookProof.Phi4.Model.hbosonicFockOp_comm
#check @BookProof.NsAdvectionConvolution.fourier_advection_convolution
#check @BookProof.NsAdvectionConvolution.fourier_advection_sum
#check @BookProof.NsCompressibleLagrangian.fourier_densityWeightedPressure_convolution
#check @BookProof.NsCompressibleLagrangian.fourier_gradProd_convolution
```

:::paragraph
The analytic question addressed by the rest of this chapter is the one the Faris–Lavine
route keeps returning to: *when is `dΓ(h)` essentially self-adjoint, and on what
domain?* The answer proved here is unconditional: whenever $`h` is essentially
self-adjoint on its own domain $`D`, $`d\Gamma(h)` is essentially self-adjoint on the
finite-particle domain built from $`D` *alone* — $`D` need only be a graph-norm core,
not an invariant domain, and no resolvent of $`h` on $`D` is required.
:::

# Six Sectors, One Outer Enclosure

:::paragraph
Before applying any lift theorem, one must identify the inner one-particle operator $`h`
verbatim; comparison operators require their own explicit identification maps. Across the
programme's six physical sectors, the same outer enclosure $`d\Gamma(h)` holds:
:::

| Sector | Operator inside the enclosure |
| :--- | :--- |
| $`\lambda\phi^4` | Continuous-momentum scalar $`h = \tfrac12 p_\varphi^2 + \tfrac12 |k|^2\varphi^2 + \tfrac{\lambda}{4}(\varphi^2 - v^2)^2` on $`L^2(\mathbb{R}^3_k \times \mathbb{R}_\varphi)` (zero convolution, zero jets; `momContModel`) |
| QED | Continuous-momentum Maxwell $`h = \tfrac12|\pi_A|^2 + \tfrac12|k \times A|^2` on $`L^2(\mathbb{R}^3_k \times \mathbb{R}^3_A)` (zero convolution, exact Gauss commutation, gapless transverse photon; `qedMomContModel`) |
| QYM | *Direct-Fourier:* $`h_0 + g^2 V_4` on $`L^2(\mathbb{R}^3_k \times \mathbb{R}^{3 N_c}_A)` (`ymMomContModel`, zero convolution since $`[W_{ia}, U_{ia}] = 0`). *Jet:* Weyl-gauge kinetic and full magnetic square on $`L^2(\mathbb{R}^{99})` (`ymHamiltonian`). |
| SM | *Direct-Fourier:* 43 continuous bosonic coords $`(\vec{k}, G, W, B, \varphi)` + concrete 96-mode 3-generation chiral CAR matter with Dirac, gauge–matter, and Yukawa couplings inside $`h`, lifted once to $`\Gamma^s \otimes \Gamma^a` (`smMomContModel`, `ChapterSmGradedFockEsa`, `ChapterSmExistenceUniqueness`). *Jet comparison:* 163-coord E1 algebraic arena. |
| NS | *Unconstrained compressible barotropic Lagrangian NS:* kinematic $`\rho J = \rho_0`, $`W(J) = \rho_0 e(\rho_0/J)`, $`p = \rho^2 e'(\rho)`, shear/bulk viscosity, and Schwartz convolutions (`ChapterNsCompressibleLagrangian`; finite-$`\kappa` $`V_\kappa` is the quadratic special case). *Eulerian:* positive $`H_{\rm sp}` on $`L^2(\mathbb{R}^6)` and signed KvN comparison. |
| QG | Unmodified Starobinsky $`R^2` scalaron (`starobinskyEdgeHam`, `QG-1` full-Fock lift & PVM, `QG-3a` sub-plateau bound state, `QG-3b` confining gap) + direct-Fourier continuous-$`\mathbb{R}^3_k` triad/torsion (`ChapterQgMomCont`, `QG-2` & `QG-4`, *26/26* audited), with dynamical-$`e` convolution and `QG-7` explicitly open |

:::paragraph
Several sector boundaries belong next to this table. For Navier–Stokes, the general
unconstrained compressible barotropic Lagrangian theory eliminates the pressure-Poisson
constraint completely because pressure is a local equation of state $`p = \rho^2 e'(\rho)`;
its acoustic fiber has gapless sound waves $`\omega = c|\vec{k}|`, distinct from the
confined oscillator comparison `lagCanData` and from the signed Eulerian KvN generator.
For the Standard Model, all $`49` bosonic squares satisfy $`[W_r, U_r] = 0`, so spatial
derivatives transform directly to $`\vec{k} \in \mathbb{R}^3` without bosonic convolutions;
the full chiral Dirac term makes the inner operator unbounded below without obstructing
essential self-adjointness or unitary time evolution, and the physical spectrum splits into
gapped QCD/weak/Higgs sectors alongside the gapless unbroken $`U(1)_{\mathrm{em}}` photon.
:::

:::paragraph
Finally, any field or pair perturbation estimate must declare which Fock level its
ladders act on. Inner number-changing interactions may remain inside $`h` while
$`d\Gamma(h)` preserves outer particle number; adding an outer creation-only or
pair-creating perturbation at the outer level would alter the record Hamiltonian $`d\Gamma(h)`
and its zero-vacuum argument.
:::

# The Core Transfer Principle

:::paragraph
Everything in the project renders essential self-adjointness of a symmetric operator
`T : D →ₗ[ℂ] F` by the vanishing of the deficiency spaces of its adjoint. Criteria
available elsewhere (Faris–Lavine, Nelson-type commutator bounds) verify this on the domain
on which the operator is given. What was missing was a *domain-changing* instrument, and
`IsGraphCore D₁ T` supplies it: `D₁` is a subspace of the domain of `T` that is dense
there for the *graph norm* $`\|x\| + \|T x\|`. A deficiency vector then transfers from
the full domain to any core of it, because the defect
$`\langle T v, w\rangle - z\langle v, w\rangle` is bounded by $`(1 + |z|)\|w\|` times the
graph distance from `v` to `D₁`. Cores compose, a domain is a core for its own operator,
and the notion transports along a linear isometry — which is how a core inside an
incomplete algebraic space becomes a core inside its Hilbert completion.
:::

```
#check @BookProof.GraphCore.IsGraphCore
#check @BookProof.GraphCore.IsGraphCore.refl
#check @BookProof.GraphCore.IsGraphCore.trans
#check @BookProof.GraphCore.deficiencyTrivialAt_of_graphCore
#check @BookProof.GraphCore.essentiallySelfAdjointOn_of_graphCore
#check @BookProof.GraphCore.restrictOp
#check @BookProof.GraphCore.symmetricOn_restrictOp
#check @BookProof.GraphCore.pushOp
#check @BookProof.GraphCore.isGraphCore_pushOp
#check @BookProof.GraphCore.symmetricOn_pushOp
#check @BookProof.GraphCore.essentiallySelfAdjointOn_of_bounded_dense
```

:::paragraph
The last lemma is an unconditional criterion in its own right: a symmetric operator that
is *bounded* on a dense domain has trivial deficiency spaces at $`\pm i`, hence is
essentially self-adjoint there. It discharges the sectorwise input in the bounded and
scalar cases below.
:::

# The Multilinear Core Estimate

:::paragraph
The core transfer is a one-variable statement; the sectors of a Fock space are tensor
powers, so it must be lifted to `n` variables. `IPSpace.pow` is the `n`-fold algebraic
tensor power of an inner product space, `inclPow` the isometric inclusion
$`D_2^{\otimes n} \to H^{\otimes n}`, `derPow` the sector derivation
$`d\Gamma(A)^{(n)} = \sum_j 1 \otimes \cdots \otimes A \otimes \cdots \otimes 1` defined by
the Leibniz recursion, and `corePow` the tensor power $`D^{\otimes n}` of a one-particle
core. The telescoping estimate `graphPow_tmul_mem_closure` on an elementary tensor `a ⊗ b`
— replacing `a` costs $`\|a - a'\|\|b\| + \|Aa - Aa'\|\|b\|` and replacing `b` costs the
graph distance of `b` — is the whole of the analysis; span induction then gives
`exists_core_approx` and `isGraphCore_sectorCore`: *if `D` is a core for `A`, then
`D^{⊗n}` is a core for the sector derivation*. Symmetry transfers as well.
:::

```
#check @BookProof.TensorCore.IPSpace.pow
#check @BookProof.TensorCore.derPow
#check @BookProof.TensorCore.corePow
#check @BookProof.TensorCore.graphPow_tmul_mem_closure
#check @BookProof.TensorCore.exists_core_approx
#check @BookProof.TensorCore.isGraphCore_sectorCore
#check @BookProof.TensorCore.derPow_symm
#check @BookProof.TensorCore.symmetricOn_sectorOp
```

# The Assembly on the Nested Fock Space

:::paragraph
The outer space is the $`\ell^2`-direct sum of the *completed* sectors $`\mathcal F_n` =
completion of $`H^{\otimes n}`, the finite-particle domain over the core is the algebraic
direct sum of the sector cores, and `dGammaCoreOp` is `dΓ(A)` on it. Gluing across
sectors is `BookProof.DirectSumEsa.dsOp_essentiallySelfAdjointOn`, so passing to the
completion is already settled; the new content is the descent to the core, sector by
sector. The hypothesis carried in this abstract assembly is sectorwise essential
self-adjointness of the sector derivation on the tensor powers of the closure's domain —
which the next section discharges completely.
:::

```
#check @BookProof.SecondQuantizationCore.fockSector
#check @BookProof.SecondQuantizationCore.fockSectorDom
#check @BookProof.SecondQuantizationCore.fockSectorCore
#check @BookProof.SecondQuantizationCore.dGammaCoreOp
#check @BookProof.SecondQuantizationCore.essentiallySelfAdjointOn_fockSectorCore
#check @BookProof.SecondQuantizationCore.dGamma_essentiallySelfAdjointOn_fockCore
#check @BookProof.SecondQuantizationCore.symmetricOn_dGammaCoreOp
#check @BookProof.SecondQuantizationCore.exists_ne_zero_mem_dGammaCoreDomain
```

# The Carried Input, Discharged

:::paragraph
The sectorwise input is not an axiom and not an obstruction — it is a consequence of
essential self-adjointness of the one-particle operator, proved in a sequence of five
increasingly general theorems:
:::

* *bounded symmetric `h`* — the tensor operator bound (`exists_orthonormal_repr`
  writes any tensor as `∑ xᵢ ⊗ eᵢ` with orthonormal right legs,
  `norm_sum_tmul_orthonormal` is Pythagoras for such sums, and `norm_map_le` gives
  `‖(S ⊗ T)u‖ ≤ ‖S‖‖T‖‖u‖` for arbitrary bounded — in particular *indefinite* —
  factors) run through the Leibniz recursion gives `‖dΓ(A)⁽ⁿ⁾‖ ≤ n‖A‖`. The
  conclusion `dGamma_bounded_essentiallySelfAdjointOn_fockCore` carries *no*
  hypothesis beyond a dense `D`; `dGamma_neg_id_essentiallySelfAdjointOn_fockCore`
  (minus the number operator) shows that no positivity is smuggled in.
* *scalar `h`* (`h = c·id`) — the sector derivation is the bounded scalar `n·c`
  on a dense domain, so `dGamma_scalar_essentiallySelfAdjointOn_fockCore` is unconditional
  for *any* dense `D`.
* *unbounded `h` with pure point spectrum* — `essentiallySelfAdjointOn_of_dense_eigenvectors`
  (a total family of eigenvectors with real eigenvalues kills both deficiency spaces),
  `derPow_eigTensor` and `dense_eigSpan` lift it to every sector, giving
  `dGamma_diagonal_essentiallySelfAdjointOn_fockCore` with no completeness and no
  self-adjointness of a reference operator assumed; `diagOp` builds such operators
  and `not_bounded_diagOp` shows they are genuinely unbounded.
* *every self-adjoint `h`* — `deficiencyTrivialAt_of_orbits` is Nelson's
  invariant-domain criterion in orbit form, `OneParticleFlow` bundles the unitary
  group with invariant domain (built from Stone's theorem), `hasDerivAt_tpow` is the
  Leibniz rule for the tensor flow, and
  `dGamma_selfAdjoint_essentiallySelfAdjointOn_fockCore` concludes: for any
  self-adjoint `A` and any graph-norm core `D`, `dΓ(A)` is essentially self-adjoint
  on the finite-particle domain over `D`. `dGamma_position_essentiallySelfAdjointOn_fockCore`
  is the unbounded instance (multiplication by `k` on `ℓ²(ℤ)`).
* *`h` only essentially self-adjoint on `D`* — the final weakening, and the one the
  programme actually needs. `closureSelfAdjoint` packages the graph closure of such an
  `h` as a genuine self-adjoint operator, `isGraphCore_clDom` shows `D` is a core of it,
  the self-adjoint theorem is applied to the closure, and `esa_graph_le` with the tensor
  lemmas `exists_pow_of_mem_corePow`, `sectorCore_graph_le`, and `fockSectorCore_graph_le`
  brings the statement back to `h` *on `D` itself*.
  `dGamma_essentiallySelfAdjointOn_of_esa` is the main theorem; no domain of a closure
  appears in its statement. That the hypothesis is strictly weaker than self-adjointness is
  shown by `essentiallySelfAdjointOn_restrict` / `not_isSelfAdjointOn_restrict`, and by
  the concrete witness `positionCore` on `ℓ²(ℤ)`: symmetric, essentially self-adjoint,
  and provably *not* self-adjoint on finitely supported vectors, with
  `dGamma_positionCore_essentiallySelfAdjoint` applying the theorem to it.

```
#check @BookProof.TensorOpBound.exists_orthonormal_repr
#check @BookProof.TensorOpBound.norm_sum_tmul_orthonormal
#check @BookProof.TensorOpBound.norm_map_le
#check @BookProof.BoundedDGamma.norm_derPow_le
#check @BookProof.BoundedDGamma.dGamma_bounded_essentiallySelfAdjointOn_fockCore
#check @BookProof.BoundedDGamma.dGamma_neg_id_essentiallySelfAdjointOn_fockCore
#check @BookProof.ScalarDGamma.dGamma_scalar_essentiallySelfAdjointOn_fockCore
#check @BookProof.DiagonalDGamma.essentiallySelfAdjointOn_of_dense_eigenvectors
#check @BookProof.DiagonalDGamma.dGamma_diagonal_essentiallySelfAdjointOn_fockCore
#check @BookProof.DiagonalDGamma.not_bounded_diagOp
#check @BookProof.FlowDGamma.dGamma_selfAdjoint_essentiallySelfAdjointOn_fockCore
#check @BookProof.FlowDGamma.dGamma_position_essentiallySelfAdjointOn_fockCore
#check @BookProof.EsaOneParticle.closureSelfAdjoint
#check @BookProof.EsaOneParticle.isGraphCore_clDom
#check @BookProof.EsaOneParticle.dGamma_essentiallySelfAdjointOn_of_esa
#check @BookProof.EsaOneParticle.essentiallySelfAdjointOn_restrict
#check @BookProof.EsaOneParticle.not_isSelfAdjointOn_restrict
#check @BookProof.EsaOneParticle.positionCore_essentiallySelfAdjoint
#check @BookProof.EsaOneParticle.positionCore_not_isSelfAdjointOn
#check @BookProof.EsaOneParticle.dGamma_positionCore_essentiallySelfAdjoint
```

# The Packaged Form

:::paragraph
For use in the sector chapters, `ESAPair` bundles the three pieces of data — a symmetric
one-particle operator on the domain of its closure, a graph-norm core `D`, and the
sectorwise input — and `ESAPair.dGamma_essentiallySelfAdjoint` is the main theorem over
the package. `ESAPair.norm_sub_smul_sq` records the only quantitative ingredient,
$`\|Ax - d\,i\,x\|^2 = \|Ax\|^2 + d^2\|x\|^2`, valid with no spectral lower bound, so no
quadratic-form domain and no Friedrichs extension is required. `ESAPair.ofBounded`
produces packages for all bounded symmetric one-particle operators (with the sectorwise
input proved, not assumed), and `esaPairOfSelfAdjoint` does the same for self-adjoint ones.
:::

```
#check @BookProof.EsaPair.ESAPair.dGamma_essentiallySelfAdjoint
#check @BookProof.EsaPair.ESAPair.norm_sub_smul_sq
#check @BookProof.EsaPair.dGamma_essentiallySelfAdjoint_ofBounded
#check @BookProof.FlowDGamma.esaPairOfSelfAdjoint
```

# What This Discharges for the Programme

:::paragraph
Every physical sector faces a second-quantization obligation (ii): *the lifted Hamiltonian
`dΓ(H₁)` must be proved essentially self-adjoint on the lifted core, and essential
self-adjointness does not lift for free*. The results of this chapter are exactly the
instrument that discharges it: once `H₁` is essentially self-adjoint on the one-particle
core `C₀`, the core transfer principle descends the sectorwise statement to `C₀^{⊗n}`,
the multilinear estimate says `C₀^{⊗n}` is a core for the sector derivation, and the
`ℓ²`-sum assembly glues the sectors — giving essential self-adjointness of `dΓ(H₁)` on
the finite-particle domain built from `C₀` alone. Nothing about the *inner* model (quartic,
exponential, singular) enters: the inner nonlinearity only changes the one-particle matrix
elements, and the hypothesis is a property of `H₁`, not of the outer ladders.
:::

:::paragraph
The carried input in the fully general case — the sectorwise statement for a self-adjoint
one-particle operator — is proved for every self-adjoint `H₁`
(`dGamma_selfAdjoint_essentiallySelfAdjointOn_fockCore`), with the bounded, scalar, and
diagonal cases unconditional as well. The tensor powers used in `SecondQuantizationCore`
are the full powers $`H^{\otimes n}`; the passage to the physical symmetric (bosonic) and
antisymmetric (fermionic) subspaces is proved in the symmetrization section below.
:::

# The Standard-Model and Yang–Mills Instances

:::paragraph
The reduction formalized in this chapter has complete worked sector instances. For the
Standard-Model one-particle operator $`h` of {ref "standard-model"}[the Standard-Model
chapter], essential self-adjointness on the Gauss–polynomial core of
$`L^2(\mathbb{R}^{163})` is a theorem with no hypothesis beyond the model parameters:
`BookProof.SmComparisonEsa.sm_h_esa`, obtained by combining the two Faris–Lavine
inequalities of `BookProof/Sm/ChapterSmFarisLavine.lean` with the degenerate Kato-type
theorem of `BookProof/Sm/ChapterSmComparisonEsa.lean` and its transfer between cores. Fed
into `BookProof.EsaOneParticle.dGamma_essentiallySelfAdjointOn_of_esa`, it yields
essential self-adjointness of the enclosure
$`H = d\Gamma(h) = \sum_{i,j} h_{ij} C^{\dagger}(e_i) A(e_j)` on the finite-particle core
over the Gauss–polynomial core.
:::

:::paragraph
In this way both the one-particle obligation (i) and the second-quantization obligation (ii)
are discharged on the bosonic Standard-Model sector: `BookProof/Sm/ChapterSmFockEsa.lean`
states `sm_dGamma_esa` (this chapter's main theorem applied to `sm_h_esa`) and
`smFockHam_esa` (the Standard-Model outer operator on $`\bigoplus_n L^2(\mathbb{R}^{163n})`),
and `BookProof/Qym/ChapterYangMillsNonAbelianEsa.lean` supplies the non-abelian Yang–Mills
analogue for arbitrary real structure constants (`ym_h_esa` one-particle, `ym_dGamma_esa`
enclosed). The instrument is not sector-specific: the degenerate Kato theorem behind (i)
holds for any polynomial potential bounded below by one. What remains open on the full
Standard-Model side is combining the bosonic and fermionic halves inside $`h` with the
interacting Yukawa coupling before outer enclosure.
:::

```
#check @BookProof.SmFarisLavine.sm_commForm_le
#check @BookProof.SmFarisLavine.sm_norm_le_shift
#check @BookProof.SmFarisLavine.sm_h_esa_of_comparison_esa
#check @BookProof.DegKatoEsa.ccHamS_esa
#check @BookProof.HermiteGraphApprox.hamCoreS_esa
#check @BookProof.SmComparisonEsa.smFlN_eq_hamCoreS
#check @BookProof.SmComparisonEsa.smFlN_esa
#check @BookProof.SmComparisonEsa.sm_h_esa
#check @BookProof.SmFockEsa.sm_dGamma_esa
#check @BookProof.SmFockEsa.smFockHam_esa
#check @BookProof.YangMillsNonAbelianEsa.ym_h_esa
#check @BookProof.YangMillsNonAbelianEsa.ym_dGamma_esa
```

# The Symmetric and Antisymmetric Sectors, at Every Particle Number

:::paragraph
The enclosure $`H = d\Gamma(h)` above acts on the full tensor powers $`H^{\otimes n}`,
whereas physical states live in the symmetric (bosonic) and antisymmetric (fermionic)
subspaces of each sector. That passage is proved in four reusable steps:
:::

:::paragraph
*Step one — reduction.* `BookProof/ChapterReducingSubspaceEsa.lean` (namespace
`BookProof.ReducedEsa`): if $`P` is an idempotent symmetric *reducing* projection that
preserves the domain and commutes with $`T`, then essential self-adjointness of $`T`
descends to the sector $`D \cap P F`. The proof is the deficiency argument in miniature —
for $`w` in the range, $`\langle T v, w \rangle = \langle P(Tv), w \rangle = \langle T(Pv), w \rangle` —
and needs no completeness, no closedness, and no spectral theory
(`essentiallySelfAdjointOn_red`). Applied to a self-inverse isometry $`U` preserving $`D`
and commuting with $`T`, the two canonical projections $`(1 \pm U)/2` (`symProj`,
`asymProj`) give `essentiallySelfAdjointOn_symSector` and
`essentiallySelfAdjointOn_asymSector` on the eigenspaces $`Ux = \pm x`.
:::

:::paragraph
*Step two — finite groups.* `BookProof/ChapterGroupAverageEsa.lean` (namespace
`BookProof.GroupAverage`) generalizes a single involution to any finite group of
symmetries: `UnitaryRep G F` is an action by inner-preserving linear maps,
`avgProj = |G|^{-1} \sum_g \rho(g)` is the Haar average, its range is the joint fixed
space (`mem_range_avgProj_iff`), it is a reducing projection (`isReducingProjection_avgProj`,
by the reindexing $`\sum_g\sum_h \rho(gh) = |G|\sum_k \rho(k)`), and hence
`essentiallySelfAdjointOn_invariantSector` transfers essential self-adjointness to the
invariant sector — the instrument needed for the symmetric group of $`n` factors, twisted
by the sign character in the fermionic case.
:::

:::paragraph
*Step three — the permutation action.* `BookProof/Toolbox/ChapterTensorPermutation.lean`
(namespace `BookProof.TensorPerm`) builds the $`S_n` action from two elementary isometries
only: `swapFirst`, exchanging the first two factors of $`E^{\otimes(n+2)}`, and
`liftTail u`, acting on the last $`n` factors; `permOp n σ` follows
`Equiv.Perm.decomposeFin`. Because every generator is a composite of linear isometry
equivalences, `permOp_purePow` yields
$`U_\sigma(x_0 \otimes \cdots \otimes x_{n-1}) = x_{\sigma 0} \otimes \cdots \otimes x_{\sigma(n-1)}`,
from which the group law `permOp_mul` follows. `permRep` and `signRep` package the
bosonic action and its sign twist as `UnitaryRep`s.
:::

:::paragraph
*Step four — the two sectors.* `BookProof/ChapterPermutationSectorEsa.lean` (namespace
`BookProof.PermSector`) checks the three compatibilities — with the domain inclusion, the
sector derivation $`d\Gamma(A)^{(n)}`, and the core power $`D^{\otimes n}` — for the two
generators (`good_swapFirst`, `good_liftTail`) and passes them along the recursion
(`good_permOp`). Applying `essentiallySelfAdjointOn_invariantSector` yields the four
headline statements: `essentiallySelfAdjointOn_bosonic` and
`essentiallySelfAdjointOn_fermionic` on $`D_2^{\otimes n}`, and
`essentiallySelfAdjointOn_bosonic_core` / `essentiallySelfAdjointOn_fermionic_core` on the
symmetrized and antisymmetrized one-particle core $`D^{\otimes n}` for any core $`D` of
$`A`. `mem_bosonicSector_iff` and `mem_fermionicSector_iff` identify the two sectors as
the symmetric and antisymmetric tensors; `exists_ne_zero_bosonic` and
`exists_ne_zero_fermionic` (Slater determinants) prove non-vacuity.
:::

:::paragraph
Two companion modules complete the statistics chain. The two-particle case in isolation,
verified against the general construction (`permOp_two_eq_swapH`), is
`BookProof/ChapterTwoParticleSectorEsa.lean` (namespace `BookProof.TwoParticleSector`).
`BookProof/Toolbox/ChapterFockStatisticsEsa.lean` (namespace `BookProof.FockStatistics`)
discharges the sectorwise hypothesis from essential self-adjointness of $`A` alone
(`essentiallySelfAdjointOn_bosonic_of_esa`, `bosonicFock_esa`, `fermionicFock_esa`), and
`BookProof/Toolbox/ChapterFockStatisticsCompletion.lean` passes to the *completed*
sectors and takes the Hilbert direct sum over particle numbers: `hbosonicFock_esa` and
`hfermionicFock_esa` hold under no hypothesis beyond essential self-adjointness of $`A` on
a dense domain.
:::

```
#check @BookProof.ReducedEsa.IsReducingProjection
#check @BookProof.ReducedEsa.essentiallySelfAdjointOn_red
#check @BookProof.ReducedEsa.symmetricOn_redOp
#check @BookProof.ReducedEsa.symProj
#check @BookProof.ReducedEsa.asymProj
#check @BookProof.ReducedEsa.essentiallySelfAdjointOn_symSector
#check @BookProof.ReducedEsa.essentiallySelfAdjointOn_asymSector
#check @BookProof.GroupAverage.UnitaryRep
#check @BookProof.GroupAverage.UnitaryRep.avgProj
#check @BookProof.GroupAverage.UnitaryRep.mem_range_avgProj_iff
#check @BookProof.GroupAverage.UnitaryRep.isReducingProjection_avgProj
#check @BookProof.GroupAverage.UnitaryRep.essentiallySelfAdjointOn_invariantSector
#check @BookProof.GroupAverage.repOfInvolution
#check @BookProof.GroupAverage.avgProj_repOfInvolution
#check @BookProof.TensorPerm.permOp
#check @BookProof.TensorPerm.permOp_purePow
#check @BookProof.TensorPerm.permOp_mul
#check @BookProof.TensorPerm.permRep
#check @BookProof.TensorPerm.signRep
#check @BookProof.PermSector.good_permOp
#check @BookProof.PermSector.essentiallySelfAdjointOn_bosonic
#check @BookProof.PermSector.essentiallySelfAdjointOn_fermionic
#check @BookProof.PermSector.essentiallySelfAdjointOn_bosonic_core
#check @BookProof.PermSector.essentiallySelfAdjointOn_fermionic_core
#check @BookProof.PermSector.mem_bosonicSector_iff
#check @BookProof.PermSector.mem_fermionicSector_iff
#check @BookProof.PermSector.permOp_two_eq_swapH
#check @BookProof.TwoParticleSector.essentiallySelfAdjointOn_bosonic
#check @BookProof.TwoParticleSector.essentiallySelfAdjointOn_fermionic
#check @BookProof.FockStatistics.essentiallySelfAdjointOn_bosonic_of_esa
#check @BookProof.FockStatistics.bosonicFock_esa
#check @BookProof.FockStatistics.fermionicFock_esa
#check @BookProof.FockStatistics.hbosonicFock_esa
#check @BookProof.FockStatistics.hfermionicFock_esa
#check @BookProof.GroupAverage.UnitaryRep.completionRep
```

:::paragraph
*Honest boundary of the symmetrization.* The statements above pass from $`H^{\otimes n}`
at each fixed particle number $`n` to the bosonic and fermionic subspaces and their Hilbert
direct sums (`hbosonicFock_esa`, `hfermionicFock_esa`). The passage is *statistics*, not
dynamics: it determines which vectors are physical and guarantees that the physical
subspace inherits essential self-adjointness, without making claims about the spectrum.
:::

# The One-Particle Obligation, Discharged in General

:::paragraph
There are two distinct obligations behind every Faris–Lavine route chapter. Obligation (ii)
was that the *lifted* operator $`d\Gamma(N)` must be essentially self-adjoint on the lifted
core — discharged by the core-transfer chain of the earlier sections. Obligation (i) is
the *inner* one: the comparison operator $`N` of record must itself be essentially
self-adjoint on the core the proof actually chooses. Two short modules discharge it in
general.
:::

:::paragraph
`BookProof/ChapterSelfAdjointCoreEsa.lean` (namespace `BookProof.SelfAdjointCoreEsa`):
if $`T` has a self-adjoint extension, then it was already essentially self-adjoint on its
own domain. At any non-real $`z`, the deficiency equation puts $`w` in the adjoint domain
with $`A w = z \bullet w`, and symmetry forces $`(\bar z - z)\langle w, w \rangle = 0`,
so $`w = 0` (`deficiencyTrivialAt_dom_of_isSelfAdjointExtension`); composing with graph
transfer gives `essentiallySelfAdjointOn_of_graphCore_selfAdjoint`.
:::

:::paragraph
`BookProof/Toolbox/ChapterComparisonCoreEsa.lean` (namespace
`BookProof.ComparisonCoreEsa`) states the same fact in the vocabulary of the route
chapters: `comparison_isSelfAdjointExtension` and
`comparison_essentiallySelfAdjointOn_dom` (a `Comparison` is self-adjoint, hence
essentially self-adjoint, on its own domain), `graphCore_of_isGraphCore` (the two
graph-core notions agree), `esa_of_isGraphCore` — obligation (i) — and
`isGraphCore_iff_esa`, the equivalence obtained with the converse
`ScalaronFiberFL.isGraphCore_of_esa`: *for a Faris–Lavine comparison operator, "graph core"
and "core of essential self-adjointness" are the same notion.* Wherever a route chapter
exhibits a graph core for its comparison operator — `QgOuterFockFullFL.harmFried_isGraphCore`
(the Gauss–polynomial core of $`-\Delta + \lVert x\rVert^2/4` in every dimension) and
`ScalaronOuterFockFL.secN_isGraphCore` (the compactly supported smooth core of the
scalaron-wall comparison) — obligation (i) needs no further work.
:::

```
#check @BookProof.SelfAdjointCoreEsa.deficiencyTrivialAt_dom_of_isSelfAdjointExtension
#check @BookProof.SelfAdjointCoreEsa.essentiallySelfAdjointOn_dom_of_isSelfAdjointExtension
#check @BookProof.SelfAdjointCoreEsa.essentiallySelfAdjointOn_of_graphCore_selfAdjoint
#check @BookProof.ComparisonCoreEsa.comparison_isSelfAdjointExtension
#check @BookProof.ComparisonCoreEsa.comparison_essentiallySelfAdjointOn_dom
#check @BookProof.ComparisonCoreEsa.graphCore_of_isGraphCore
#check @BookProof.ComparisonCoreEsa.esa_of_isGraphCore
#check @BookProof.ComparisonCoreEsa.isGraphCore_iff_esa
```

# Two Stability Moves: Real Shifts and Unitary Conjugation

:::paragraph
The enclosure of $`d\Gamma(h)` consumes essential self-adjointness of $`h` wherever it
finds it, and two general one-particle tools produce essential self-adjointness where it
is not initially stated. Both operate at the one-particle level before outer enclosure.
:::

:::paragraph
*A real shift preserves essential self-adjointness*
(`BookProof/ChapterEsaRealShift.lean`, namespace `BookProof.EsaRealShift`). Because
essential self-adjointness is defined via trivial deficiency spaces at $`\pm i` only, the
statement "$`h` ESA $`\Rightarrow h + c` ESA" for real $`c` is not automatic: shifting
moves the deficiency check from $`\pm i` to $`\pm i - c`. The module supplies the missing
general theorem — a symmetric operator that is essentially self-adjoint has *trivial
deficiency spaces at every non-real* $`z`
(`deficiencyTrivialAt_of_essentiallySelfAdjointOn`, built on the non-real lower bound
$`|\operatorname{Im} z|\,\|v\| \le \|Tv - \bar z v\|` and the disk-stability lemma
`deficiencyTrivialAt_of_near`) — and concludes `essentiallySelfAdjointOn_add_const`. Under
the final-Hamiltonian convention, a real shift of $`h` preserves ESA while changing
$`d\Gamma(h)` by $`c\mathcal{N}_{\mathrm{out}}` (and the `+ 1` of the Navier–Stokes lifted
comparison in {ref "ns-one-particle-hamiltonian"}[the one-particle chapter] is the same
move applied to an explicitly labeled comparison operator, not a Hamiltonian of record).
:::

:::paragraph
*Unitary conjugation transports essential self-adjointness*
(`BookProof/Ode/ChapterOdeChartTransfer.lean`, namespace `BookProof.OdeChartTransfer`):
if $`W` is a unitary carrying a dense domain $`D` onto $`D'`, then $`T` essentially
self-adjoint on $`D` implies $`W T W^{-1}` essentially self-adjoint on $`D'`
(`conj_essentiallySelfAdjointOn`, with `conj_deficiencyTrivialAt` and `conjDomain_dense`).
Its first instance was the ODE chart of {ref "ode-chapter"}[the ODE singularity chapter],
and its structural sibling is the half-density transfer of
{ref "diffeomorphisms-gravity"}[Diffeomorphisms and gravity]; its pedagogical lesson is
that a change of variables always moves the domain alongside the operator.
:::

```
#check @BookProof.EsaRealShift.deficiencyTrivialAt_of_essentiallySelfAdjointOn
#check @BookProof.EsaRealShift.deficiencyTrivialAt_of_near
#check @BookProof.EsaRealShift.essentiallySelfAdjointOn_add_const
#check @BookProof.OdeChartTransfer.conj_essentiallySelfAdjointOn
#check @BookProof.OdeChartTransfer.conj_deficiencyTrivialAt
#check @BookProof.OdeChartTransfer.conjDomain_dense
```

# Non-Interacting Degrees of Freedom: the Tensor Sum

:::paragraph
When a one-particle system decomposes into non-interacting degrees of freedom with
potential $`V(u, v) = V_1(u) + V_2(v)`, its Hamiltonian is the tensor sum
$`A \otimes 1 + 1 \otimes B`. `BookProof/Toolbox/ChapterTensorSumEsa.lean` (namespace
`BookProof.TensorSumEsa`) builds this operator on the completed tensor product
$`H \hat\otimes K` with domain $`D_A \otimes D_B`, proving symmetry
(`symmetricOn_cpairOp`) and density (`dense_cpairDom`). The product flow
$`U(t) \otimes V(t)` (`pflow`) is isometric, preserves the domain, and satisfies the
Leibniz rule, solving the Schrödinger equation of the tensor sum; Nelson's invariant-domain
criterion yields `essentiallySelfAdjointOn_cpairDom_flow`, the self-adjoint case
`essentiallySelfAdjointOn_cpairDom_selfAdjoint` (with Stone's theorem supplying the flows,
requiring no boundedness, positivity, or relative bound), and the weakest form
`essentiallySelfAdjointOn_cpairDom_esa` requiring only essential self-adjointness of each
factor. `isGraphCore_pairCore` shows that a core of $`A` tensor a core of $`B` is a core
of the sum.
:::

:::paragraph
`BookProof/Toolbox/ChapterTensorSumChain.lean` (namespace `BookProof.TensorSumChain`)
iterates this step: `EsaOp` bundles the data and `chain` folds along a finite list, so
`chain_esa` covers $`A_1 \otimes 1 \otimes \cdots + \cdots + 1 \otimes \cdots \otimes A_n`
for any finite family of symmetric, essentially self-adjoint operators on the algebraic
tensor product of their domains, with unitary group `chain_stone_flow`. Whenever a model
splits into uncoupled pieces — such as the TEGR shear fibres plus the scalaron mass in the
$`R^2` vielbein small-field limit — `chain_esa` discharges essential self-adjointness
uniformly.
:::

```
#check @BookProof.TensorSumEsa.symmetricOn_cpairOp
#check @BookProof.TensorSumEsa.dense_cpairDom
#check @BookProof.TensorSumEsa.essentiallySelfAdjointOn_cpairDom_flow
#check @BookProof.TensorSumEsa.essentiallySelfAdjointOn_cpairDom_selfAdjoint
#check @BookProof.TensorSumEsa.essentiallySelfAdjointOn_cpairDom_esa
#check @BookProof.TensorSumEsa.isGraphCore_pairCore
#check @BookProof.TensorSumEsa.essentiallySelfAdjointOn_cpairCore
#check @BookProof.TensorSumEsa.tensorSum_stone_flow
#check @BookProof.TensorSumChain.EsaOp
#check @BookProof.TensorSumChain.chain
#check @BookProof.TensorSumChain.chain_esa
#check @BookProof.TensorSumChain.chain_symmetric
#check @BookProof.TensorSumChain.chain_dense
#check @BookProof.TensorSumChain.chain_stone_flow
```

:::paragraph
*Honest boundary.* The tensor-sum gluing covers finitely many uncoupled factors (by
iteration); it is not a direct integral, and it says nothing about potentials that do not
split as a sum across factors. Genuine interaction terms — scalaron–vielbein couplings,
$`B^2` commutator terms, advection convolutions — cannot be handled by a tensor sum; they
live inside the one-particle operator $`h` of a single factor and enter the outer
enclosure via $`h_{ij}`.
:::

# Product-Flow and Occupation-Basis Second Quantization

:::paragraph
Alongside the additive generator $`d\Gamma(A)`, second quantization has a multiplicative
partner: for a one-particle operator $`B`, the *product form* acts on the $`n`-particle
tensor power by $`\Gamma(B)^{(n)} = B^{\otimes n}`. When $`U(t) = e^{-itA}` is the Stone
unitary flow of $`A`, its product lift $`\Gamma(U(t))` gives the unitary time evolution on
Fock space whose infinitesimal generator at $`t = 0` is $`d\Gamma(-iA)`. Four modules in
`BookProof/Qym/` make this bridge completely rigorous in arbitrary dimension and across
arbitrary finite mode sets.
:::

:::paragraph
*Bounded sum form and sharpness (`ChapterYangMillsSecondQuantizationTensorCLM.lean`,
`ChapterYangMillsSecondQuantizationSharpness.lean`).* Using the tensor norm bound
$`\|(S \otimes T)u\| \le \|S\|\|T\|\|u\|`, `TensorProduct.mapCLM` bundles the tensor
product of arbitrary bounded linear maps as a continuous linear map with
$`\|S \otimes T\| \le \|S\|\|T\|` (`opNorm_mapCLM_le`), with no finite-dimensionality
hypothesis. The Leibniz recursion then constructs the bounded $`n`-particle sum form
`dGammaSumCLM` (`dGammaSumCLM_coe` identifies it with the algebraic sum form) and proves
$`\|d\Gamma(A)^{(n)}\| \le n\|A\|` (`dGammaSumCLM_opNorm_le`). Whenever $`\|A\|` is an
eigenvalue of $`A` with eigenvector $`a \neq 0`, the constant pure tensor
$`a \otimes \cdots \otimes a` is an eigenvector of $`d\Gamma(A)^{(n)}` with eigenvalue
$`n\|A\|` (`dGammaSum_purePow_const`, `dGammaSum_opNorm_attained`), giving exact equality
$`\|d\Gamma(A)^{(n)}\| = n\|A\|` (`dGammaSumCLM_opNorm_eq_of_eigen`). (Honest boundary:
if $`\|A\|` is not attained on an eigenvector — for instance a shift or multiplication
operator — the operator norm is still $`n\|A\|` via near-maximizing vectors, though no
single pure tensor attains it.)
:::

:::paragraph
*Product flow on tensor and symmetric Fock spaces
(`ChapterYangMillsSecondQuantizationFock.lean`,
`ChapterYangMillsSecondQuantizationSymmetricFock.lean`).* On the $`\ell^2`-direct sum
`tensorFock`, each level $`\Gamma(U(t))^{(n)}` is isometric, assembling into the
continuous linear isometry `gammaFockCLM`. `gammaFockCLM_flow` proves that
$`t \mapsto \Gamma(U(t))` is a strongly continuous one-parameter group of isometries on the
*entire* tensor Fock space, while `gammaFockOp_stoneFlow_hasDerivAt` and
`yangMills_fock_gammaBridge` differentiate it at $`t = 0` to $`d\Gamma(-iA)` coordinate by
coordinate on finite-particle domain vectors (including the 99-mode Yang–Mills operator).
Because $`\Gamma(B)^{(n)}` commutes with slot permutations (`GammaProd_permOp`) and
preserves the symmetric subspace (`GammaProd_mem_sector`), it descends to
`gammaBosonicFockOp` on the finite-particle symmetric Fock subspace `bosonicFockFin`,
yielding `gammaBosonicFockOp_stoneFlow_hasDerivAt` and `yangMills_bosonicFock_gammaBridge`.
(Honest boundary: `gammaBosonicFockOp` is assembled on the finite-particle symmetric
subspace `bosonicFockFin`, while the full `ℓ²` continuous-linear-map assembly is proved on
`tensorFock`; for positive symmetric one-particle generators, the next section removes this
restriction on `hbosonicFock` as well via `gammaBosonicCompleteCLM`.)
:::

:::paragraph
*General occupation-number orthonormal basis (`ChapterYangMillsOccupationBasis.lean`).*
To connect abstract symmetric tensor powers to concrete Fock occupation-number vectors over
any finite mode label type $`\iota` and one-particle orthonormal basis $`b`, `card_fib`
computes the cardinality of the fibre of $`n`-tuples with occupation counts $`k : \iota \to \mathbb{N}`
($`\sum_i k_i = n`) by counting permutations modulo the label-class stabilizer: the fibre
has exact size `Nat.multinomial Finset.univ k`. Normalizing each orbit sum by
$`1/\sqrt{\mathrm{multinomial}(k)}` (`occVecGen`) produces an orthonormal basis
(`orthonormal_occVecGen`, `span_occVecGen`, `occOnbGen`) and hence the explicit linear
isometric equivalence `sectorIsometryGen` from $`\ell^2(\mathrm{occIndex}\,n)` onto the
$`n`-particle bosonic sector.
:::

:::paragraph
*Graph-norm domain and the closure of $`d\Gamma(A)`*
(`ChapterYangMillsSecondQuantizationGraphNorm.lean`,
`ChapterYangMillsSecondQuantizationFockGraphNorm.lean`). The bound
$`\|d\Gamma(A)x\| \le \|A\|\|N x\|` is a statement about the *graph norm*, and these two
chapters turn it into an operator defined off the algebraic direct sum — once on the
symmetric Fock space and once on the tensor one. The number operator $`N = d\Gamma(1)` is the
second coordinate of a graph, so the pairs $`(x, N x)` form a submodule `graphDom` of the
product on which $`d\Gamma(A)` is bounded with constant $`\|A\|` (`norm_dGamma_le_number`,
and `norm_dGammaGraph_le` on the tensor route). Truncating a vector at particle number $`k`
stays finite-particle and converges in both coordinates (`tendsto_trunc`), so the
finite-particle graph pairs are dense in the graph domain (`dense_range_graphOfFin`) and the
graph of the completed map lies in the closure of the finite-particle graph
(`complGraph_subset_closure`).
:::

:::paragraph
That closure is the graph of a *function*, so the sum form on finite-particle vectors is
closable. The finite-particle graph is the range of the linear map
$`x \mapsto (x, d\Gamma(A)x)` (`finGraph_eq_range`), hence its closure is a closed submodule
of the product; single-valuedness then reduces to the origin, where the adjoint identity
$`\langle d\Gamma(A)x, y\rangle = \langle x, d\Gamma(A')y\rangle` pairs the second coordinate
against any finite-particle $`y` while the first tends to $`0` (`closure_finGraph_single_valued`,
no symmetry of $`A` needed, since $`A' = A^\dagger` discharges the hypothesis). The *domain
of the closure* is then the first-coordinate projection `closureDom` of that closed graph
(`mem_closureDom_iff`); it contains the completion images of the finite-particle vectors, it
is dense (`dense_closureDom`), and it can be read sequentially as the limits of
finite-particle vectors whose $`d\Gamma(A)`-images converge (`mem_closureDom_iff_seq`).
Choosing the second coordinate gives a linear operator `closureOp` whose graph is exactly the
closure (`closure_finGraph_eq_graph`); that graph is closed (`isClosed_graph_closureOp`), so
the closure is a *closed operator* on `closureDom`, and `closureOp` agrees with
$`d\Gamma(A)` on the completion images of finite-particle vectors (`closureOp_coe_fin`).
:::

:::paragraph
*Honest boundary.* The domain is characterized only as that projection: no criterion beyond
the approximating sequence is proved, and nothing here says it is the whole graph-norm
completion. The completed operator `dGammaGraphCompletion` is the closure *on the completion
of the graph domain*, not the whole closure of $`d\Gamma(A)` (the inclusion
`complGraph_subset_closure` is strict for $`A = 0`). Self-adjointness and essential
self-adjointness of a symmetric $`d\Gamma(A)` are not claimed on either route; what is proved
is the symmetry a self-adjointness criterion would consume, on the graph domain and on its
completion (`inner_dGammaGraph_self`, `inner_dGammaGraphCompletion_self`).
:::

```
#check @TensorProduct.mapCLM
#check @TensorProduct.opNorm_mapCLM_le
#check @BookProof.SecondQuantTensorCLM.dGammaSumCLM
#check @BookProof.SecondQuantTensorCLM.dGammaSumCLM_coe
#check @BookProof.SecondQuantTensorCLM.dGammaSumCLM_opNorm_le
#check @BookProof.SecondQuantSharp.dGammaSum_purePow_const
#check @BookProof.SecondQuantSharp.dGammaSum_opNorm_attained
#check @BookProof.SecondQuantSharp.dGammaSumCLM_opNorm_eq_of_eigen
#check @BookProof.SecondQuantFock.tensorFock
#check @BookProof.SecondQuantFock.gammaFockCLM
#check @BookProof.SecondQuantFock.gammaFockCLM_flow
#check @BookProof.SecondQuantFock.gammaFockOp_stoneFlow_hasDerivAt
#check @BookProof.SecondQuantFock.yangMills_fock_gammaBridge
#check @BookProof.SecondQuantFockSym.GammaProd_permOp
#check @BookProof.SecondQuantFockSym.GammaProd_mem_sector
#check @BookProof.SecondQuantFockSym.gammaBosonicFockOp
#check @BookProof.SecondQuantFockSym.gammaBosonicFockOp_stoneFlow_hasDerivAt
#check @BookProof.SecondQuantFockSym.yangMills_bosonicFock_gammaBridge
#check @BookProof.OccupationBasis.card_fib
#check @BookProof.OccupationBasis.occVecGen
#check @BookProof.OccupationBasis.orthonormal_occVecGen
#check @BookProof.OccupationBasis.span_occVecGen
#check @BookProof.OccupationBasis.occOnbGen
#check @BookProof.OccupationBasis.sectorIsometryGen
#check @BookProof.SecondQuantGraphNorm.norm_dGamma_le_number
#check @BookProof.SecondQuantGraphNorm.tendsto_trunc
#check @BookProof.SecondQuantGraphNorm.dense_range_graphOfFin
#check @BookProof.SecondQuantGraphNorm.complGraph_subset_closure
#check @BookProof.SecondQuantGraphNorm.finGraph_eq_range
#check @BookProof.SecondQuantGraphNorm.closure_finGraph_single_valued
#check @BookProof.SecondQuantGraphNorm.mem_closureDom_iff
#check @BookProof.SecondQuantGraphNorm.dense_closureDom
#check @BookProof.SecondQuantGraphNorm.closure_finGraph_eq_graph
#check @BookProof.SecondQuantGraphNorm.isClosed_graph_closureOp
#check @BookProof.SecondQuantGraphNorm.closureOp_coe_fin
#check @BookProof.SecondQuantGraphNorm.mem_closureDom_iff_seq
#check @BookProof.SecondQuantFockGraphNorm.norm_dGammaGraph_le
#check @BookProof.SecondQuantFockGraphNorm.closure_finGraph_single_valued
#check @BookProof.SecondQuantFockGraphNorm.closure_finGraph_eq_graph
#check @BookProof.SecondQuantFockGraphNorm.isClosed_graph_closureOp
#check @BookProof.SecondQuantFockGraphNorm.closureOp_coe_fin
```

# Conservation of the Friedrichs Extension and Its Stone Flow

:::paragraph
All earlier lifts of essential self-adjointness and Stone flows to Fock space assumed
either that the one-particle operator was already essentially self-adjoint
(`ChapterFlowDGammaEsa`, `ChapterFockStatisticsCompletion`) or that it was bounded (as in
the `norm_dGamma_le_number` graph-norm route). When the inner one-particle operator is
only given as a densely defined, positive symmetric operator `P : PosSymOp Hs.carrier`,
one has its canonical one-particle Friedrichs extension $`h_F`, its outer Friedrichs
extension $`(d\Gamma(h))_F`, and the question whether second quantization and the product
flow $`\Gamma(e^{-it h_F})` agree with the outer Friedrichs dynamics without assuming
one-particle essential self-adjointness or boundedness. `BookProof/ChapterSecondQuantizationFriedrichs.lean`
(namespace `BookProof.SecondQuantizationFriedrichs`) answers both questions affirmatively in
five steps:
:::

1. *Unconditional sector positivity.* Writing any $`n`-particle domain tensor with
   orthonormal right legs (`exists_orthonormal_expansion_left`), the sector quadratic form
   is non-negative (`derPow_quadForm_nonneg`, `fockSectorOp_quadForm_nonneg`), packaging
   $`d\Gamma(h)` as `PosSymOp` objects `dGammaPosSymOp P` on `FockH Hs` and
   `hbosonicDGammaPosSymOp P` on `hbosonicFock Hs`.
2. *Form-domain lift without ESA.* On elementary tensors, the multiplicative form-norm
   bound `norm_mkSectorFormDom_tmul_le` allows one-particle form-domain Cauchy sequences to
   lift slot-by-slot by induction, proving $`(\mathrm{formDomain}\,P)^{\otimes n} \le \mathrm{formDomain}(d\Gamma(P)^{(n)})`
   (`fockSectorDom_formDomain_le`) and, along `lp.single 2 n`, the outer inclusion
   `dGammaFDom_le_formDomain` (so `friedrichsOp (dGammaPosSymOp P)` extends $`d\Gamma(h_F)` on
   `dGammaFDom P`).
3. *Friedrichs conservation on `FockH`.* Stone's theorem gives the unitary flow of
   $`h_F`, `ChapterFlowDGammaEsa` makes $`d\Gamma(h_F)^{(n)}` essentially self-adjoint on
   each sector, and `ChapterDirectSumEsa` yields essential self-adjointness of
   $`d\Gamma(h_F)` on `dGammaFDom P` (`dGammaFOp_esa`). Uniqueness of self-adjoint
   extensions of an ESA operator then identifies the canonical Friedrichs extension with the
   operator closure: $`(d\Gamma(h))_F = \overline{d\Gamma(h_F)}`
   (`dGamma_friedrichs_eq_closure`).
4. *Unitary flow conservation on `FockH`.* Assembling $`\Gamma(U)^{(n)}` into the full
   $`\ell^2` continuous linear map `gammaFockCompleteCLM` and differentiating along
   `OneParticleFlow.fockOrbit` on the dense core `dGammaFDom P` identifies the Schrödinger
   generator via `eq_stoneU_of_dense_core`, proving
   $`\Gamma(e^{-it h_F}) = e^{-it (d\Gamma(h))_F}` (`gammaFock_stoneU_eq_friedrichs_stoneU`,
   `gammaFock_isStoneFlow_friedrichs`).
5. *Descent to the completed bosonic Fock space `hbosonicFock`.* The bounded orthogonal
   symmetrization projection `cbosonicProjCLM` is a form-norm contraction that commutes
   with both $`d\Gamma(h)^{(n)}` and $`\Gamma(U)^{(n)}` (`gammaSectorCLM_comm_cpermRep`).
   Transferring the form-domain inclusion gives `hbosonicDGammaFDom_le_formDomain` and
   restricting `gammaSectorCLM` yields the completed bosonic flow `gammaBosonicCompleteCLM`,
   establishing both $`(d\Gamma(h))_F = \overline{d\Gamma(h_F)}`
   (`hbosonic_dGamma_friedrichs_eq_closure`) and
   $`\Gamma(e^{-it h_F}) = e^{-it (d\Gamma(h))_F}` (`gammaBosonic_stoneU_eq_friedrichs_stoneU`)
   on `hbosonicFock Hs`.

```
#check @BookProof.SecondQuantizationFriedrichs.dGammaPosSymOp
#check @BookProof.SecondQuantizationFriedrichs.fockSectorDom_formDomain_le
#check @BookProof.SecondQuantizationFriedrichs.dGammaFDom_le_formDomain
#check @BookProof.SecondQuantizationFriedrichs.dGammaFOp_esa
#check @BookProof.SecondQuantizationFriedrichs.dGamma_friedrichs_eq_closure
#check @BookProof.SecondQuantizationFriedrichs.gammaFockCompleteCLM
#check @BookProof.SecondQuantizationFriedrichs.gammaFock_stoneU_eq_friedrichs_stoneU
#check @BookProof.SecondQuantizationFriedrichs.gammaFock_isStoneFlow_friedrichs
#check @BookProof.SecondQuantizationFriedrichs.hbosonicDGammaPosSymOp
#check @BookProof.SecondQuantizationFriedrichs.hbosonicDGammaFDom_le_formDomain
#check @BookProof.SecondQuantizationFriedrichs.hbosonic_dGamma_friedrichs_eq_closure
#check @BookProof.SecondQuantizationFriedrichs.gammaBosonicCompleteCLM
#check @BookProof.SecondQuantizationFriedrichs.gammaBosonic_stoneU_eq_friedrichs_stoneU
```

# Mixed Bosonic–Fermionic Graded Outer Lift

:::paragraph
Purely bosonic sectors ($`\lambda\phi^4`, pure QED, pure QYM, and bosonic fluid models)
need only the symmetric outer Fock space $`\Gamma^s(\mathcal{H})`. As soon as chiral matter
fermions enter — as in the full Standard Model — each inner one-particle configuration
carries a $`\mathbb{Z}_2` fermion-number parity: even-occupation inner states carry bosonic
outer statistics, while odd-occupation inner states carry fermionic outer statistics. The
combined outer Hilbert space is therefore the graded tensor product
$`\Gamma^s(\mathcal{H}_{\mathrm{even}}) \otimes \Gamma^a(\mathcal{H}_{\mathrm{odd}})`,
equipped with the Koszul swap sign $`(-1)^{p_1 p_2}` that guarantees anticommutation
between odd-sector outer creation/annihilation operators while bosonic operators commute
with everything.
:::

:::paragraph
`BookProof/Sm/ChapterSmGradedFockEsa.lean` builds this single mixed graded outer lift
$`d\Gamma_{\mathrm{graded}}(h)` unconditionally from essential self-adjointness on the
even and odd inner sectors: it is symmetric and essentially self-adjoint on the completed
graded domain, generates a unique unitary Stone flow, annihilates the empty outer vacuum
$`\Omega_{\mathrm{out}}` automatically via its right outer annihilators, and satisfies the
exact shift law $`d\Gamma_{\mathrm{graded}}(h + cI) = d\Gamma_{\mathrm{graded}}(h) + c\,\mathcal{N}_{\mathrm{out}}`
across both even and odd outer particle counts.
:::

```
#check @BookProof.SmGradedFockEsa.dense_hfermionicFockDom
#check @BookProof.SmGradedFockEsa.dGammaGraded_symmetricOn
#check @BookProof.SmGradedFockEsa.dGammaGraded_esa
#check @BookProof.SmGradedFockEsa.dGammaGraded_stone_flow
#check @BookProof.SmGradedFockEsa.dGammaGraded_vacuum_annihilation
#check @BookProof.SmGradedFockEsa.dGammaGraded_shift_law
#check @BookProof.SmGradedFockEsa.koszulSwapSign_symm
#check @BookProof.SmGradedFockEsa.koszulSwapSign_sq
```
