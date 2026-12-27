import VersoManual

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "NS Numerics: Laminar Decay, Advection Symmetry, Turbulence Laws" =>
%%%
tag := "ns-numerics"
%%%

# Orientation and Status

:::paragraph
The Navier–Stokes numerics companion of the part: what the SIRK measurements
on the NS generator actually measure, and how they sit against the analytic
statements of {ref "ns-one-particle-hamiltonian"}[the operator chapters],
{ref "navier-stokes-hashimoto"}[the Hashimoto selection chapter], and
{ref "sirk-reliability"}[the reliability chapter]. Like
{ref "constants-suite"}[the constants suite] before it in the tour, it closes
with what is verified and what is open.
:::

:::paragraph
The route: what the NS numerics measure (and how the signed Koopman–von Neumann
fiber sits alongside the positive eliminated one-particle operator), the laminar
decay rate (diffusive decay of the parabolic part), advection symmetry (the
generator is a Hamiltonian), and the turbulence laws (energy bookkeeping on the
truncation).
:::

:::paragraph
The verified pieces live in `BookProof/Sirk/ChapterSirkDiffusiveDecay.lean` and
the `BookProof/Ns/` modules (`ChapterNavierStokesEulerian.lean`,
`ChapterNavierStokesFlow.lean`, `ChapterNavierStokesDiffHashimoto.lean`).
:::

# What the NS Numerics Measure

:::paragraph
The companion solver's Navier–Stokes validation suite measures three things:
the *laminar decay rate* $`\nu k^2` of a diffusing velocity mode, the
*advection symmetry* that makes the quadratic generator a legitimate
Hamiltonian, and the *energy bookkeeping* (Ehrenfest identities, conserved
norm, no-blowup bounds) that distinguishes a computation about the
Navier–Stokes generator from an artifact of the discretization. Each of the
three has a verified counterpart in `BookProof`, and this chapter is the
map from the measured number to the theorem that licenses it.
:::

:::paragraph
One scope distinction governs the whole chapter: the SIRK–Hashimoto fiber
measurements studied here target the *signed* Koopman–von Neumann generator
$`H = \sum_i (\pi_i A_i + A_i \pi_i)` — an indefinite first-order operator
whose quadratic form carries no positive one-particle gap — rather than the
positive eliminated one-particle operator
$`H_{\mathrm{sp}} = H_{\mathrm{visc}} + H_{\mathrm{advect}}` constructed in
{ref "ns-one-particle-hamiltonian"}[the one-particle Hamiltonian chapter]. Both
belong to the Navier–Stokes programme, and keeping their domains and spectral
signs separate prevents reading a fiber decay rate as a mass gap.
:::

:::paragraph
This is an honesty page in the same style as
{ref "constants-suite"}[the constants-suite chapter]:
where the verified layer proves the statement, the theorem is named; where
the physical claim (a real viscosity, a real turbulence cascade) enters as
an *input*, we say so. Nothing here claims a continuum Navier–Stokes
result — the truncation boundary is stated with the theorems that live on
it.
:::

# The Laminar Decay Rate: Diffusive Decay of the Parabolic Part

:::paragraph
The laminar-regime test evolves $`du/dt = -\nu k^2 u` and measures the
exponential decay rate. The verified counterpart is the parabolic-semigroup
theorem of `BookProof/Sirk/ChapterSirkDiffusiveDecay.lean`: for a *coercive*
bounded generator $`A` — one satisfying
$`\mu\|x\|^2 \le \operatorname{Re}\langle x, A x\rangle` — the heat
semigroup $`e^{-tA}` decays at exactly the coercivity rate, in vector norm
and in operator norm (`norm_heatFlow_apply_le`, `norm_heatFlow_le`). The
coercivity constant $`\mu` is precisely the $`\nu k^2` the numerics read off
the reduced model.
:::

:::paragraph
The decay bound is proved by a Grönwall argument on the weighted energy
$`\|e^{-tA}v\|^2 e^{2\mu t}`: the energy identity
$`d/dt\,\|u(t)\|^2 = -2\operatorname{Re}\langle u(t), Au(t)\rangle` makes
the weight antitone, and the bound $`\|e^{-tA}v\| \le e^{-\mu t}\|v\|`
follows for every $`t \ge 0`. Crucially, the theorem is *exact at the
rate* — not merely asymptotic — which is what makes the measured decay
constant a certificate rather than a fit.
:::

:::paragraph
The reduction-invariance half of the statement connects the theorem directly
to the solver's Galerkin/SIRK reduction: the compression $`V^*AV` of a
coercive generator along an isometry is coercive with the *same* constant
(`isCoercive_compress`), so the reduced propagator obeys the identical decay
bound at every reduction order (`norm_heatFlow_compress_apply_le`). The
measured laminar rate is therefore not an artifact of the truncation; see
{ref "sirk-reliability"}[the SIRK reliability chapter] for the full
`ChapterSirkDiffusiveDecay` lemma list.
:::

```
#check @BookProof.ChapterSirkDiffusiveDecay.heatFlow
#check @BookProof.ChapterSirkDiffusiveDecay.isCoercive_compress
```

:::paragraph
The honest boundary: identifying $`\mu` with $`\nu k^2` for a
*particular* discretization is the content of the per-mode symbol
computations in the Navier–Stokes chapters, and the numerical value of
$`\nu` is an input, not a theorem. The generator in the decay theorem is
bounded — the regime in which the project's Galerkin/Hashimoto reduction is
an operator statement; the unbounded case is the standing
Stone/Trotter–Kato boundary.
:::

# Advection Symmetry: The Generator is a Hamiltonian

:::paragraph
Every decay and energy statement above silently assumes the generator is
*symmetric* — otherwise there is no self-adjoint evolution and no conserved
energy to track. For the truncated Navier–Stokes Hamiltonian
$`H = \sum_i (\pi_i A_i + A_i \pi_i)` with the advective term
$`A_i = \sum_j u_j u_{i,j} - \nu u_{i,jj}`, symmetry is proved term by
term: the advective part is symmetric on the domain because the modes are
symmetric and pairwise commuting and the viscosity is real:
:::

```
#check @BookProof.NavierStokesFlow.FullEsa.NSFullData.advection
#check @BookProof.NavierStokesFlow.FullEsa.NSFullData.advection_isSymmetricDom
#check @BookProof.NavierStokesFlow.FullEsa.NSFullData.hamiltonian_isSymmetricDom
```

:::paragraph
The same structure holds *untruncated*: on a dense domain of an arbitrary
inner-product space, with fifteen symmetric pairwise-commuting field modes
and three symmetric momenta, the full Hamiltonian is symmetric on its
domain unconditionally — and for concrete realizations (bounded lattice
modes on $`\ell^2(\mathbb{Z})`, diagonal modes on $`\ell^2(\mathbb{N})`)
it is essentially self-adjoint. The sharpness companion proves the
converse boundary: structural hypotheses alone can never yield essential
self-adjointness, so the analytic input (a complete flow) is indispensable:
:::

```
#check @BookProof.NavierStokesFlow.FullEsa.latticeFull_hasZeroDeficiencyOn
#check @BookProof.NavierStokesFlow.FullEsa.diagFull_hasZeroDeficiencyOn
#check @BookProof.NavierStokesFlow.FullEsa.exists_nsFullData_not_hasZeroDeficiencyOn
```

:::paragraph
The differential realization carries the polynomial-transport route, proved in
full in {ref "navier-stokes-hashimoto"}[the Hashimoto selection chapter]
(`BookProof.NavierStokesFlow.DiffHashimoto`): the Weyl-ordered Hamiltonian is
the core realization of an explicit polynomial (`nsDiffPoly`,
`nsDiffH_eq_coreOp`) whose Gauss symmetry is checked algebraically
(`nsDiffH_symmetricOn`), its closure is the *unique* self-adjoint extension
(`nsDiffH_selfAdjoint_extension_unique`), and the Hashimoto selection theorem
(`nsDiffH_hashimoto_selects`, `nsDiffH_shiftInvert_selects`) pins down the
operator the SIRK Krylov iteration computes — the shift-inverted resolvents
exist, are bounded by $`1/|\operatorname{Im}\gamma_j|`, and each single one
determines the generator completely.
:::

:::paragraph
For the numerics this is the difference between measuring *something* and
measuring *the* generator: the selection theorem guarantees the Krylov
subspace reconstructs spectral information about the differential
Navier–Stokes operator rather than an artifact of the shifts. The
Ehrenfest identities the validation checks exactly on probes
($`i\langle[H, u]\rangle = 4\kappa\langle u\rangle + 4c` on the affine
fiber) are statements about this selected signed operator — which, as
`BookProof.NavierStokesFlow.FiberGap.nsFiber_no_form_gap` proves, has no
one-particle form gap, unlike the positive eliminated generator $`H_{\mathrm{sp}}`.
:::

# Turbulence Laws: Energy Bookkeeping on the Truncation

:::paragraph
The classical turbulence laws — kinetic-energy balance, enstrophy
bookkeeping for the 2D inverse cascade, the Kolmogorov $`-5/3` inertial
spectrum — are *statistical* statements about solutions the verified layer
does not construct. What it does prove is the exact finite-dimensional
energy bookkeeping the numerical pipeline relies on: the truncated flow is
a one-parameter unitary group (norm preserving, no finite-time blowup,
unique global solutions of the Cauchy problem), and the expectation of the
Hamiltonian is conserved along it:
:::

```
#check @BookProof.NavierStokesFlow.nsFlow_unitary
#check @BookProof.NavierStokesFlow.nsFlow_norm_preserving
#check @BookProof.NavierStokesFlow.nsFlow_noBlowup
#check @BookProof.NavierStokesFlow.nsCauchy_existsUnique
#check @BookProof.NavierStokesFlow.nsFlow_energy_conserved
```

:::paragraph
The Lagrangian (parcel) form of the generator — the four-term operator
with positive advective Laplacian, positive viscous term, force drift, and
the volume-preservation constraint — is Hermitian on the truncation, so the
same completeness carries over: its flow is unitary and its Cauchy problem
has exactly one global solution. This is the truncated form of the
transformation route; the continuum statement remains unclaimed:
:::

```
#check @BookProof.NavierStokesFlow.LagrangianNS.flowUnitary_unitary
#check @BookProof.NavierStokesFlow.LagrangianNS.cauchy_existsUnique
```

:::paragraph
At the kinematic layer, the Eulerian constraint algebra is verified
symbolically: the momentum constraint and the divergence-free constraint
are consistent under the derivative field's consistency identities, and
the cyclic-shear test field is exactly divergence-free — the decidability
core that any turbulence-law computation must respect before it can claim
to represent an incompressible flow:
:::

```
#check @BookProof.NavierStokesEulerian.eulerian_momentum_constraint
#check @BookProof.NavierStokesEulerian.eulerian_divergence_constraint
#check @BookProof.NavierStokesEulerian.cyclicShear_divergence_free
```

# Lagrangian, Penalty-Lyapunov, and Unconstrained Compressible Validations

:::paragraph
Alongside the Eulerian laminar-decay and energy-bookkeeping checks above, three
Lagrangian validation suites sit in `unfer/fock_sirk/tests/` and must be read
with strict honesty about their solver generation and physical scope:
:::

 * *Canonical & penalty Lagrangian SIRK* (`ns_lagrangian_sirk_certified.rs`, 4 tests;
   `ns_lagrangian_validation.rs`, 7 tests) — currently run legacy
   `solve_forward_sirk_with_opts` with `f64` Ritz bands (documenting fixed-depth
   capture failure for bulk modulus $`\kappa \ge 4`). Its confined oscillator gap
   $`\omega = \sqrt{2\nu}` comes from the harmonic potential $`\nu\sum Q^2`, not
   from a physical NS mass gap.
 * *Penalty-Lyapunov face* (`ns_penalty_lyapunov_validation.rs`, 10 tests) —
   checks the 2D-interaction face of `NsLagrangianDetFL` on Galerkin tensor-Hermite
   $`m = 0, 1, 2` Fock sectors (no SIRK run).
 * *Unconstrained compressible barotropic Lagrangian NS*
   (`ns_compressible_lagrangian_validation.rs`, 12 tests;
   `unfer/docs/VERIFY_NS_COMPRESSIBLE.md`) — pure `f64` DFT/algebra checks of
   `ns_compressible_lagrangian.cdb` CHECK 1–19 (kinematic $`\rho J = \rho_0`,
   variational pressure $`p = \rho^2 e'(\rho)`, enthalpy $`dp = \rho dh`,
   density-weighted pressure convolution $`(1/\rho)\partial_i p = r \star (iqp)`).
   The corresponding Lean 4 formalization is now *PROVED* in
   `BookProof/Ns/ChapterNsCompressibleLagrangian.lean` (`Work/NsCompressibleAudit.lean`
   32/32), including unconditional `CompLagNsData` Koopman ESA, the gapless
   acoustic dispersion $`\omega = c|k|` (`nsAcoustic_ir_no_gap`), Friedrichs
   conservation, Borel PVM, `DensityMix`, and Schwartz convolutions. On the Rust
   side, `fock_sirk` does not yet perform a `ShiftInvert` SIRK live-certificate
   run on the full compressible operator.

:::paragraph
Migrating these suites to `JointKrylovMethod::ShiftInvert` with the 4-layer error
budget, bilinear `.T` signed Duhamel overlaps, and exact IEEE-754 `DyadicRat`
exports feeding a zero-hypothesis Lean certificate is tracked in
`unfer/docs/NS_LAGRANGIAN_PLAN.md` (`NSN-1`–`NSN-4`).
:::

# What Is Verified, and What Is Open

:::paragraph
The exactly-verified laminar decay bound $`\|e^{-tA}\| \le e^{-\mu t}`
for coercive generators with reduction-invariance of the rate; advection
symmetry of the truncated and untruncated Navier–Stokes Hamiltonians with
essential self-adjointness on concrete realizations and the Hashimoto
selection of the differential generator; and the complete finite-dimensional
energy bookkeeping — unitary flow, norm preservation, no blowup, unique
global Cauchy solutions, conserved Hamiltonian expectation — on the
truncation and its Lagrangian transform.
:::

:::paragraph
Deliberately left open is everything statistical: the inertial-range spectrum
($`E(k) \sim k^{-5/3}`), the enstrophy cascade and its 2D inverse
counterpart, intermittency, and any claim about a *continuum* solution.
The viscosity $`\nu` and the per-mode identification $`\mu = \nu k^2` are
numerical inputs consumed by the theorems, not outputs of them. The
sharpness theorem
(`BookProof.NavierStokesFlow.FullEsa.exists_nsFullData_not_hasZeroDeficiencyOn`)
marks exactly where structural reasoning must stop and analytic input must
begin — the same boundary the $`\dot{x} = x^2` warning of the ODE chapter
draws for flows.
:::
