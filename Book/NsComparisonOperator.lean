import VersoManual

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "The Comparison Operator of the Navier–Stokes Hamiltonian" =>
%%%
tag := "ns-comparison-operator"
%%%

# Orientation and Status

:::paragraph
The other half of the Navier–Stokes operator story: the Faris–Lavine
*comparison operator* $`N` — the Leray energy on the mainstream leg, the lifted
auxiliary Friedrichs extension on the full nonlinear leg — with the theorems
that establish each, and the reasons the Hamiltonian itself (or its square)
cannot serve as $`N`. Read it after
{ref "ns-one-particle-hamiltonian"}[the one-particle Hamiltonian chapter];
together the two discharge the operator obligations that
{ref "second-quantization-esa"}[the next chapter] transfers to Fock space.
:::

:::paragraph
The route: the question and the one-line answer, why $`N` cannot be the
Hamiltonian (nor $`H^2`), layer 1 (the mainstream Hamiltonian as Leray energy,
and the rebuilt affine-drifts-are-quadratic view), the criterion on a core and
the nonlinear instance, layer 2 (the lifted auxiliary Friedrichs extension), the
transformed Lagrangian leg and the unconditional Koopman comparison $`N_L` (plus
the gradient-domination and flat-sextic obstruction), why the pressure does not
change the comparison operator, and the one-particle obligation discharged.
:::

:::paragraph
The proofs live in `BookProof/Toolbox/ChapterFarisLavine.lean`,
`BookProof/Toolbox/ChapterFarisLavineDenseCore.lean`,
`BookProof/Ns/ChapterNsNonlinearFarisLavine.lean`,
`BookProof/Ns/ChapterNsLinearKoopmanEsa.lean`,
`BookProof/Ns/ChapterNsComparisonEsa.lean`,
`BookProof/Ns/ChapterNsLagrangianComparisonEsa.lean`,
`BookProof/Ns/ChapterNsGradDomCoercive.lean`, and the `NsFullEuler` /
`NsFullLagrangian` / `NavierStokesEulerian` modules they feed.
:::

# The Question, and the Answer in One Line

:::paragraph
The Faris–Lavine criterion does not ask that the Hamiltonian be positive. It asks for a *positive*
symmetric operator $`N`, with $`N + 1` onto, and a constant $`c` with
$`|\langle x, i[H,N]x\rangle| \le c\langle x,Nx\rangle` on a core; the conclusion is that $`H` is
essentially self-adjoint there. So for a Hamiltonian that is itself indefinite, $`N` must be a
*different* operator, and the question "what is $`N`?" is a genuine question.
:::

:::paragraph
For Navier–Stokes the answer depends on which Hamiltonian is meant, and the two answers are proved
separately in the library:
:::

 * the *mainstream (truncated Leray–Galerkin) Hamiltonian* $`H_{\rm NS} = \tfrac12\sum_m(\pi_m F_m + F_m\pi_m)` takes
   the *Leray energy* $`N_E`, multiplication by $`E(u) = 1 + \|u\|^2`, with $`c = 2\nu\Lambda`;
 * the *full nonlinear Hamiltonian* (exact advection, exact pressure, derivative coordinates kept
   as fields) takes the *lifted Friedrichs extension of the auxiliary sum-of-squares operator*, with
   $`c = 0`.

:::paragraph
In neither case is $`N` the Hamiltonian, and in particular the once-tempting $`N = H^2` is invalid.
This chapter states both answers and points to the theorems that are the evidence.
:::

# Why `N` Cannot Be the Hamiltonian — and Why Not `H²` Either

:::paragraph
The mainstream generator is symmetric on the Gauss–polynomial core (`nsKoopmanOp_symmetricOn`), so it
passes the first requirement of the criterion, but it is *not bounded below*: for $`\nu > 0` and one
positive Stokes eigenvalue the quadratic form of $`H_{\rm NS}` is unbounded below
(`nsKoopmanOp_not_bounded_below`, `nsKoopmanOp_not_positive`). An indefinite operator can never be
the positive $`N`. The mechanism is explicit: the antiunitary conjugation $`C\psi = \bar\psi` anticommutes with
$`H_{\rm NS}` (`quadP_starP`), so the numerical range is symmetric about zero, and the exact one-mode
Hermite matrix element (`gpair_hermite_kvn`) shows the advection dropping out by a parity selection
rule while the viscous part grows with the mode number.
:::

:::paragraph
The replacement $`N = H_{\rm NS}^2` fails for two independent reasons, and both are structural rather than
technical:
:::

 * *the wrong domain*: $`\mathcal{D}(H^2) \subsetneq \mathcal{D}(H)`, so $`H^2` is not even a comparison operator on the common
   Faris–Lavine domain;
 * *`N + 1` is not onto*: on the domain $`H^2 + 1 = (H - i)(H + i)`, so
   $`\operatorname{ran}(H^2 + 1) \subseteq \operatorname{ran}(H - i)`, and surjectivity fails exactly when $`H` has a non-trivial
   deficiency — the very situation the criterion exists to settle.

:::paragraph
The general shape of this obstruction is formalized in the library for the case $`N = H`:
`BookProof.FarisLavine.not_farisLavine_criterion_of_relative_bound` exhibits a limit-circle Jacobi
operator for which the commutator and relative-bound inequalities both hold with $`a = 1`, $`b = 0`
and essential self-adjointness still fails. The criterion is used as a criterion, not as a definition
of $`N`.
:::

```
#check @BookProof.NsKoopman.nsKoopmanOp_symmetricOn
#check @BookProof.NsKoopman.quadP_starP
#check @BookProof.NsKoopman.gpair_hermite_kvn
#check @BookProof.NsKoopman.nsKoopmanOp_not_bounded_below
#check @BookProof.NsKoopman.nsKoopmanOp_not_positive
#check @BookProof.FarisLavine.not_farisLavine_criterion_of_relative_bound
```

# Layer 1 — The Mainstream Hamiltonian: the Leray Energy

:::paragraph
The mainstream incompressible system is $`\dot u = -\nu Au + B(u,u)`, with the nonlinearity the exact
quadratic advection $`B_i(u,u) = \sum_{j,k} b_{ijk}u_j u_k`, and with the two structural identities of
incompressible flow carried as hypotheses of the system (`BookProof.NsKoopman.NsSystem`): *Leray's
energy identity* $`\sum_i u_i B_i(u,u) = 0` and the *Liouville identity* $`\sum_i \partial_i B_i = 0`.
:::

:::paragraph
The comparison operator is the *Leray energy*
$`N_E = \mathrm{mulOp}(E(u))`, with $`E(u) = 1 + \|u\|^2` (`energyPoly` / `nsEnergyOp`).
It is a positive multiplication operator dominating the identity:
:::

 * `nsEnergyOp_quadForm_ge` — $`\langle x, N_E x\rangle \ge \|x\|^2`, so $`N_E` is positive with
   $`N_E \ge 1`;
 * `kvn_comm_energy` — the commutator is computed exactly, $`i[H_{\rm NS}, N_E] = F\cdot\nabla E`, multiplication by
   the *energy flux*;
 * `fluxPoly_eq` — and the flux identity collapses it, using Leray's identity, to the *sign-definite
   viscous dissipation* $`F\cdot\nabla E = -2\nu\sum_i\lambda_i u_i^2 \le 0`. The advection and the
   pressure gradient cancel: this is where the $`\sum_i u_i B_i = 0` hypothesis is consumed;
 * `commForm_kvn_energy_bound` — the resulting Faris–Lavine commutator inequality,
   $`\big|\langle x, i[H_{\rm NS},N_E]x\rangle\big| \le 2\nu\Lambda\,\langle x,N_E x\rangle`,
   with $`\Lambda = \max_i \lambda_i` the largest Stokes eigenvalue of the truncation (the cutoff's role here is
   exactly to make $`\Lambda` finite);
 * `nsKoopman_esa_of_energy_comparison` — the Faris–Lavine conclusion for the mainstream generator,
   with the Leray energy as comparison.

:::paragraph
Non-vacuity of the leg is not assumed: `nsTriad` is the resonant Navier–Stokes Fourier triad with
$`a + b + c = 0` on which the identities are satisfied non-trivially.
:::

:::paragraph
The one input this leg does *not* supply by itself is the surjectivity of $`N_E + 1` from the common
domain, which is the part of the criterion the Gauss–polynomial core does not deliver. It is carried
as a named hypothesis in `nsKoopman_esa_of_energy_comparison` and never asserted as an axiom.
That hypothesis, as stated — surjectivity *from the Gauss core itself* — is false in every
dimension $`d \ge 1`: $`N_E + 1` maps the core into the core, and a countably spanned subspace
of the infinite-dimensional $`L^2(\mathbb{R}^d)` is proper by Baire's theorem
(`not_nsEnergy_surjective`). The theorem is therefore vacuous as stated, and the surjectivity
input must be supplied on a larger domain together with a separate core argument.
:::

```
#check @BookProof.NsKoopman.energyPoly
#check @BookProof.NsKoopman.nsEnergyOp
#check @BookProof.NsKoopman.nsEnergyOp_quadForm_ge
#check @BookProof.NsKoopman.kvn_comm_energy
#check @BookProof.NsKoopman.fluxPoly_eq
#check @BookProof.NsKoopman.commForm_kvn_energy_bound
#check @BookProof.NsKoopman.nsKoopman_esa_of_energy_comparison
#check @BookProof.NsKoopman.nsTriad
```

# Layer 1, Rebuilt: Affine Drifts Are Quadratic Hamiltonians

:::paragraph
The Baire refutation above is a statement about the Leray-energy route *as stated*, and the
repair is not a change of domain: informally, no multiplication operator can dominate a
first-order generator.  The mainstream leg was therefore rebuilt where it can be closed with
the instruments of this project — in `BookProof/Ns/ChapterNsLinearKoopmanEsa.lean` — around one
observation: the Koopman–von Neumann generator of an *affine* drift $`F(u) = Au + c` is a
*real quadratic Hamiltonian*.  Its Weyl-ordered symbol $`\sum_i
\tfrac12(\pi_iF_i + F_i\pi_i)` (`linKvnPoly`) *is* `fqPoly 0 0 Aᵀ 0 c`
(`linKvnPoly_eq_fqPoly`) — cross terms and momenta only, no kinetic and no potential part — so
the Carleman-flux theorem for general quadratic Hamiltonians,
`FullQuadratic.fqOp_essentiallySelfAdjoint` of `BookProof/ChapterFullQuadraticEsa.lean`, applies
with *no comparison
operator, no surjectivity hypothesis and no sign condition*: the generator is essentially
self-adjoint on the Gauss–polynomial core (`linKoopman_esa`), generates a complete unitary flow
(`linKoopman_stone_flow`), and its second quantization — creation on the left, annihilation on
the right — is essentially self-adjoint on the finite-occupation core
(`linKoopman_dGammaOp_esa`).  Two named systems are instances: the *Stokes system* (vanishing
advection), for which the mainstream operator `nsKoopmanOp S` of the previous layers is itself
essentially self-adjoint (`nsKoopman_stokes_esa`, with `drift_eq_linDrift_of_stokes` identifying
its drift), and the *Oseen linearization* of the full Navier–Stokes drift about an *arbitrary*
point `ū` (`oseenKoopman_esa`; `oseenDrift_eq` identifies that affine drift as the first-order
Taylor polynomial of the true drift, the remainder being exactly $`B(u - \bar u, u - \bar u)`).
:::

```
#check @BookProof.NsLinearKoopmanEsa.linKvnPoly_eq_fqPoly
#check @BookProof.NsLinearKoopmanEsa.linKoopman_esa
#check @BookProof.NsLinearKoopmanEsa.linKoopman_stone_flow
#check @BookProof.NsLinearKoopmanEsa.linKoopman_dGammaOp_esa
#check @BookProof.NsLinearKoopmanEsa.nsKoopman_stokes_esa
#check @BookProof.NsLinearKoopmanEsa.oseenDrift_eq
#check @BookProof.NsLinearKoopmanEsa.oseenKoopman_esa
```

:::paragraph
The *nonlinear* part of the mainstream generator (advection $`B \ne 0`) is not covered: it
is cubic, and neither instrument above applies.  Its recorded route is no longer a comparison
operator but the classical flow — completeness of the Galerkin flow (the energy inequality plus
$`\operatorname{div} F = -\nu\sum\lambda_i`) together with the orbit criterion
`BookProof.FlowDGamma.deficiencyTrivialAt_of_orbits` on a flow-invariant core, which needs the smooth
dependence of the flow on its initial data — infrastructure Mathlib does not yet provide.  That,
and the conditional comparison below, are the two open inputs of this leg.
:::

# The Criterion on a Core, and the Nonlinear Instance

:::paragraph
The criterion itself was sharpened so that its hypotheses can hold on an algebraic core.
`BookProof/Toolbox/ChapterFarisLavineDenseCore.lean` states Faris–Lavine Corollary 1.1 with every
hypothesis on a dense subspace `D` and with `N + 1` required to have only *dense range* from
`D` rather than to be onto (`essentiallySelfAdjointOn_of_farisLavine_dense`) — on a polynomial
core, onto never happens — and proves that for a positive symmetric `N` this density hypothesis
*is* essential self-adjointness of `N` (`dense_range_add_one_of_esa_of_pos`).  The same module
proves the *square comparison*: for an `H` mapping `D` into itself and $`E \ge 0`, the choice
$`N = H^2 + E` satisfies every Faris–Lavine inequality — $`\langle x, Nx\rangle = \|Hx\|^2 +
\langle x, Ex\rangle`, $`\|Hx\| \le \|Nx\| + \|x\|`, and the commutator identity
$`\langle x, i[H,N]x\rangle = \langle x, i[H,E]x\rangle` exactly — so that essential
self-adjointness of `N` on `D` implies essential self-adjointness of `H`
(`essentiallySelfAdjointOn_of_square_comparison`).  The proof of the core form is the paper's
test-vector argument with the inverse replaced by a sequence: given `w`, pick `g_n ∈ D` with
$`(N + 1) g_n \to w` by density — the relative bound keeps `H g_n` bounded, the commutator
bound forces $`\langle g_n, (N+1) g_n\rangle \to 0`, and closability of $`N + 1` (symmetry
plus density of `D`) turns $`g_n \to 0` together with $`(N+1) g_n \to w` into $`w = 0` — the
deficiency spaces are trivial.  The module imports only `ChapterFarisLavineCore`: no spectral
hypothesis, no boundedness, no onto.
:::

:::paragraph
`BookProof/Ns/ChapterNsNonlinearFarisLavine.lean` is the nonlinear instance, with the exact
quadratic advection and no linearization: the coefficients $`b_{mjk}` are the momentum-space
form of $`(u \cdot \nabla)u` after the Leray projection — the coordinate-space product with
spatial derivatives becomes the triad convolution $`\sum_{p+q=k} i(\hat u_p \cdot q)\hat u_q`
(`NsAdvectionConvolution.fourier_advection_convolution`), the momentum-space convolution device
that this project uses for NS and QG only.  The comparison is
$`N_{\rm NS} = H_{\rm NS}^2 + 1 + \|u\|^2`: it dominates the first-order generator, and its
commutator against $`H_{\rm NS}` is exactly the Leray dissipation, giving
$`|\langle i[H_{\rm NS},N_{\rm NS}]\rangle| \le 2\nu\Lambda\langle N_{\rm NS}\rangle`
(`nsSquareComparison_commForm_bound`).  The Leray energy `1 + ‖u‖²` is a polynomial Lyapunov
function for the exact nonlinear drift, so `N_NS` is essentially self-adjoint on the
Gauss–polynomial core and hence the nonlinear generator is too
(`ChapterNsSquareComparisonEsa.nsSquareComparison_esa`, `nsKoopman_esa`).  The generic instrument behind the instance — the
Lyapunov criterion $`N = H_G^2 + E` for *any* polynomial vector field `G` with real
$`E \ge 0` and $`|G \cdot \nabla E| \le cE` pointwise — is
`KoopmanLyapunov.kvnGen_esa_of_lyapunov` (`BookProof/ChapterKoopmanLyapunovFarisLavine.lean`),
whose other instance is the Lagrangian system of
{ref "fourier-elimination"}[the Fourier elimination of the derivative variables].
:::

```
#check @BookProof.FarisLavine.essentiallySelfAdjointOn_of_farisLavine_dense
#check @BookProof.FarisLavine.dense_range_add_one_of_esa_of_pos
#check @BookProof.FarisLavine.essentiallySelfAdjointOn_iff_dense_range_add_one_of_pos
#check @BookProof.FarisLavine.essentiallySelfAdjointOn_of_square_comparison
#check @BookProof.NsNonlinearFarisLavine.nsKoopman_esa_of_squareComparison_esa
#check @BookProof.NsSquareComparisonEsa.nsSquareComparison_esa
#check @BookProof.NsSquareComparisonEsa.nsKoopman_esa
#check @BookProof.NsEnergySurjectivityObstruction.not_nsSquareComparison_surjective
#check @BookProof.NsEnergySurjectivityObstruction.nsSquareComparison_esa_iff_dense_range
#check @BookProof.KoopmanLyapunov.kvnGen_esa_of_lyapunov
```

:::paragraph
*Boundary.*  Essential self-adjointness of `N_NS` is proved unconditionally for every
finite-mode `NsSystem` in `ChapterNsSquareComparisonEsa` (the Leray energy is a proper polynomial
Lyapunov function, so `KvnKato.lyapunovComparison_esa_poly` applies).  The earlier reduction
`nsKoopman_esa_of_squareComparison_esa` remains as a reusable theorem for any system supplying
that hypothesis.  For the positive symmetric `N_NS` it is *equivalent* to density of `(N_NS + 1)` applied to the core
(`essentiallySelfAdjointOn_iff_dense_range_add_one_of_pos`, the converse of
`dense_range_add_one_of_esa_of_pos`), and that is the only form available:
`not_nsSquareComparison_surjective` shows `(N_NS + 1)` cannot be onto $`L^2` from the
Gauss–polynomial core — the same counting obstruction that refutes the Leray-energy
surjectivity (`not_nsEnergy_surjective`).  So the Eulerian square-comparison input is correctly
posed as an essential-self-adjointness statement, and the onto strengthening that was refuted
is not what it asks for (`nsSquareComparison_esa_iff_dense_range`).  Why no simpler comparison works is
recorded informally in the module — the quadratic advection stretches momenta at a rate
proportional to $`\|u\|`, so no polynomial harmonic-type `N` satisfies the bound — and with
*all* Fourier modes the constant $`2\nu\Lambda` is infinite, which is the formal face of the
backward ill-posedness of viscous Navier–Stokes.  The statements are for every finite mode set,
with the exact nonlinearity on those modes.
:::

# Layer 2 — The Full Hamiltonian: the Lifted Auxiliary Friedrichs Extension

:::paragraph
Written without the Leray–Galerkin truncation — the exact advection $`u\cdot\nabla u`, the exact pressure, and
the derivative coordinates kept as independent fields — the Hamiltonian's potential is no longer
quadratic and the Leray energy alone does not control it. The library records the precise failure of
the truncated picture: `nsResPoly_not_affine` shows that the full residual is not an affine function
of the fields, so the model is genuinely nonlinear and not an Oseen linearization in disguise. The
advection then contributes a cubic multiplying function to the commutator, which the quadratic energy
flux cannot bound.
:::

:::paragraph
The route that works is the one non-abelian Yang–Mills uses, and it needs no new positivity input
from Navier–Stokes at all. The library builds the *auxiliary positive Weyl-ordered sum of squares*
of the constraint forms,
$`H_{\rm sos} = \tfrac12\sum_m \pi_m^2 + \tfrac12\sum_r \big(\mathrm{mulOp}\,\Phi_r\big)^2`,
which *is* bounded below, so that it admits a *Friedrichs extension directly* — no Faris–Lavine
detour is needed to realize *it*. That Friedrichs realization is then lifted fibre by fibre to the
nested Fock space, and it is the lifted object that is used as the comparison operator $`N` with
commutator constant $`c = 0`:
:::

 * `nsFullFockHam_quadForm_nonneg` — the auxiliary operator's quadratic form is non-negative;
 * `nsFullFock_friedrichs_extension` — its Friedrichs extension exists;
 * `nsFullOuterN_esa` — Faris–Lavine on the *outer* Fock space, i.e. essential self-adjointness of
   the lifted Hamiltonian on the domain of the lifted comparison;
 * the Lagrangian face is the same construction: `lagFullFockHam_quadForm_nonneg`,
   `lagFullFock_friedrichs_extension`, `lagFullOuterN_esa`.

:::paragraph
The distinction must be kept in view, because it is easy to misread the $`c = 0`: it is a statement
about the *auxiliary* sum-of-squares operator, not about the Navier–Stokes Hamiltonian, which
remains unbounded below. What is *not* claimed on this leg is uniqueness of the self-adjoint extension
from the finite-parcel core.
:::

```
#check @BookProof.NsFullEuler.nsResPoly_not_affine
#check @BookProof.NsFullEuler.nsFullFockHam_quadForm_nonneg
#check @BookProof.NsFullEuler.nsFullFock_friedrichs_extension
#check @BookProof.NsFullEuler.nsFullOuterN_esa
#check @BookProof.NsFullEuler.nsFullFock_stone_flow
#check @BookProof.NsFullLagrangian.lagFullFockHam_quadForm_nonneg
#check @BookProof.NsFullLagrangian.lagFullFock_friedrichs_extension
#check @BookProof.NsFullLagrangian.lagFullOuterN_esa
```

# The Transformed Lagrangian Leg: Constraint, Completed Square, and the Lift

:::paragraph
A third leg runs the criterion where the Lagrangian parcel Hamiltonian lives in its
*canonical (Hermite/ladder) realization* — the same operator
{ref "ns-one-particle-hamiltonian"}[the one-particle chapter] records as
$`h = \tfrac12\sum_i P_i^2 + \nu\sum_i Q_i^2 + \sum_i f_i P_i` on
$`\ell^2(\mathrm{Fin}\,3 \to \mathbb{N})`, with $`[P_i, Q_i] = -i`. Two questions were
open there, and both are now theorems in `BookProof/Ns/ChapterNsComparisonEsa.lean`.
:::

:::paragraph
*The constraint term.*  The transformed operator of a real
gauge/penalty treatment carries, besides the squares, a *constraint* term —
the penalty or pressure contribution — written as an arbitrary bounded
symmetric operator `C` on the Hermite core.  `lagConstrData` adds it to the
canonical data, and `lagConstr_esa` / `lagConstr_hasZeroDeficiencyOn` prove
that $`\hat h_{\rm full} = \tfrac12\sum_i P_i^2 + \nu\sum_i Q_i^2 +
\sum_i f_i P_i + C` is essentially self-adjoint there.  The route is worth
recording because the *obvious* route is impossible: the common-eigenvector
criterion `LagrangianFullData.hasZeroDeficiencyOn_of_commonEigenvectors` cannot be instantiated
in this realization — a common eigenvector of $`P_i` and $`Q_i` would
violate $`[P_i, Q_i] = -i` — so the closing route is the Kato–Rellich
theorem `hFull_essentiallySelfAdjointOn_of_drive_eq_P` on top of the
diagonalization of the second-order part by the Hermite states.  Symmetry of
the addition is separate (`symmetricOn_add_const` for real scalars, and the
bounded-symmetric case is `lagConstr_esa`'s hypothesis, never silently
assumed).
:::

:::paragraph
*The completed square.*  The comparison question for $`h` has a
classical answer, now checked: complete the square,
:::

$$`N = h + \tfrac12|f|^2 = \tfrac12\sum_i (P_i + f_i)^2 + \nu\sum_i Q_i^2.`

:::paragraph
`lagCompN` builds `N`, `lagCompN_eq` states the shift identity as operators on
the Hermite core, and the three properties the criterion consumes are each a
theorem: `lagCompN_symmetricOn`, *`lagCompN_esa`* (essentially self-adjoint —
and note *how*: it is the constraint theorem above itself, instantiated at the scalar
constraint $`C = (\tfrac12|f|^2)\cdot 1` via `isSymmetricDom_real_smul_id`,
so the completed square falls out of the constraint result with no fresh
deficiency computation), *`lagCompN_nonneg`* (the completed square is
$`\ge 0`) and
`lagCompN_add_one_ge` (form bound $`\langle v, (N+1)v\rangle \ge \|v\|^2`).
Pedagogically the point is the same one the Oseen/Lyapunov legs make: the
force term $`f \cdot P` is *not* a perturbation to be estimated — it is
absorbed exactly by the shift $`P_i \mapsto P_i + f_i`, at the price of the
constant $`\tfrac12|f|^2` that the shift leaves behind.
:::

:::paragraph
*The lift.*  The lifted form of the same statement —
$`d\Gamma(N) + 1` essentially self-adjoint on the finite-particle core of the
outer Fock space — is the three-step chain of
`BookProof/ChapterLiftedComparisonEsa.lean` (comparison ESA on the core →
second-quantization lift → the real-shift lemma
`EsaRealShift.essentiallySelfAdjointOn_add_const`), recorded with its
resolvent face `liftedComparison_resolvent_deficiency` (trivial deficiency at
*every* non-real $`z`, the analytic counterpart of the finite-dimensional
resolvent-bound checks). It is discussed in full at the end of
{ref "ns-one-particle-hamiltonian"}[the one-particle chapter].
:::

:::paragraph
*Honest boundary — and the convention reading.*  None of $`h + C`, $`N` or
$`d\Gamma(N) + 1` is a Hamiltonian of record: under the final-Hamiltonian
convention the NS record remains the enclosure $`d\Gamma(H_{\rm sp})` (and
$`d\Gamma(h)` on the Lagrangian face), and these are *comparison and lifted
comparison* objects — enclosing $`N` does not promote it.  In particular the
completed square is the comparison operator of the *canonical parcel*
$`h`; it does *not* discharge the standing hypothesis of
`lagKoopman_esa_of_comparison_esa`, which is about a different operator —
$`N_L = H_L^2 + E` of the Koopman–von Neumann generator of the Galerkin
Lagrangian flow with the exact degree-five constraint force, on
$`L^2(\mathbb{R}^{\mathrm{PIdx}\,K})` (see
{ref "fourier-elimination"}[the Fourier-elimination chapter]).  That
input is discharged unconditionally by `NsLagrangianComparisonEsa.lagComparison_esa`
in the next section.
:::

```
#check @BookProof.NsComparisonEsa.lagConstr_esa
#check @BookProof.NsComparisonEsa.lagConstr_hasZeroDeficiencyOn
#check @BookProof.NsComparisonEsa.lagCompN_eq
#check @BookProof.NsComparisonEsa.lagCompN_symmetricOn
#check @BookProof.NsComparisonEsa.lagCompN_esa
#check @BookProof.NsComparisonEsa.lagCompN_nonneg
#check @BookProof.NsComparisonEsa.lagCompN_add_one_ge
#check @BookProof.LiftedComparisonEsa.liftedComparison_dGamma_esa
#check @BookProof.LiftedComparisonEsa.liftedComparison_esa
#check @BookProof.LiftedComparisonEsa.liftedComparison_resolvent_deficiency
#check @BookProof.LiftedComparisonEsa.lagKoopman_liftedComparison_esa_of_comparison_esa
#check @BookProof.NavierStokesFlow.LagrangianKatoRellich.hFull_essentiallySelfAdjointOn_of_drive_eq_P
#check @BookProof.NavierStokesFlow.LagrangianEsa.LagrangianFullData.hasZeroDeficiencyOn_of_commonEigenvectors
```

# Closing the Standing Hypothesis: the Koopman Comparison `N_L`

:::paragraph
*The one input, and its closure.*  Every step of the Lagrangian line above ended in a
single named hypothesis — `lagKoopman_esa_of_comparison_esa`: essential self-adjointness
of the Faris–Lavine comparison $`N_L = H_L^2 + E` on the Gauss–polynomial core of
$`L^2(\mathbb{R}^{\mathrm{PIdx}\,K})`, for the Galerkin Lagrangian Koopman generator
with the exact degree-five constraint force.  The Koopman–Kato pipeline closes it
*unconditionally* (every finite `K`, $`\nu \ge 0`, $`\kappa \ge 0`):
`BookProof/Ns/ChapterNsLagrangianComparisonEsa.lean` proves *`lagComparison_esa`* (the
comparison) and hence *`lagKoopman_esa`* (the generator), literally as the
instantiation `lagKoopman_esa_of_comparison_esa S (lagComparison_esa S)`.
:::

:::paragraph
*Route — a Lyapunov polynomial, then Kato's argument.*  The generic criterion is
`KvnKato.lyapunovComparison_esa_poly` (in `BookProof/Toolbox/ChapterKvnKatoPoly.lean`): for a
real polynomial vector field `G` and a real polynomial $`E \ge 1`, the comparison
$`N = H_G^2 + E` is essentially self-adjoint on the Gauss–polynomial core as soon as
some real polynomial `P` satisfies $`\|y\| \le P(y)` and
$`|G \cdot \nabla P| \le c_0 P` — a deficiency vector is transferred to a weak
solution against $`C_c^\infty` by the Hermite graph approximation, then killed by
Kato's argument along the complete flow.  The energy here is *not* proper (the penalty
vanishes on the unbounded incompressible set), so the Lyapunov function is the
completed $`P = E + \tfrac12|\xi|^2`: the flux identity `lagLyapFlux_eq`
($`F \cdot \nabla P = -\nu\sum|k|^2v^2 + \xi\cdot v`), the bound
`abs_eval_lagLyapFlux_le` ($`|F \cdot \nabla P| \le (2\nu\Lambda + 1)P`), and
`norm_le_lagP` ($`\|y\| \le 1 + \tfrac12\|y\|^2 \le P`).
:::

:::paragraph
*The seven-chapter machine.*  The Kato route is not a single lemma but a pipeline,
one chapter per step: `ChapterKvnKatoCalc` (pointwise rules for the coordinate
derivative `dcoord`), `ChapterKvnKatoMol` (mollifiers and the Schur test),
`ChapterKvnKatoKernel` (explicit commutator kernels), `ChapterKvnKatoFriedrichs`
(Friedrichs' lemma for those kernels), `ChapterKvnKatoEnergy` (the energy inequality
for the mollified deficiency equation), `ChapterKvnKatoEsa` (the deficiency vectors
vanish), and `ChapterKvnKatoPoly` (the polynomial core).  All seven enter
`BookProof.lean` transitively through `BookProof.Ns.ChapterNsLagrangianComparisonEsa`;
the two closing statements carry their `#print axioms` lines in
`BookProof/RoadmapAudit/ChapterRoadmapAudit.lean` and report only `propext`, `Classical.choice`, `Quot.sound`.
:::

:::paragraph
*What this does not touch.*  Boundaries are exactly those of
`BookProof/Ns/ChapterNsLagrangianDetFarisLavine.lean`: Galerkin truncation (finite `K`), the volume
penalty at finite bulk modulus `κ` (no $`\kappa \to \infty` limit), the viscous term evaluated at
$`F = I`; no continuum NS regularity and no mass gap.  The *Eulerian*
square-comparison hypothesis (`nsKoopman_esa_of_squareComparison_esa`) stays open — its onto
strengthening is refuted (`not_nsSquareComparison_surjective`), so only the dense-range form
is live — and the energy surjectivity input is refuted outright (`not_nsEnergy_surjective`).  And under the final-Hamiltonian convention nothing
changes about what is enclosed: `N_L` is a comparison operator and is never enclosed —
the NS record remains $`d\Gamma(h)` (resp. $`d\Gamma(H_{\rm sp})`), creation left,
annihilation right.
:::

```
#check @BookProof.KvnKato.lyapunovComparison_esa_poly
#check @BookProof.NsLagrangianComparisonEsa.lagLyapFlux_eq
#check @BookProof.NsLagrangianComparisonEsa.abs_eval_lagLyapFlux_le
#check @BookProof.NsLagrangianComparisonEsa.norm_le_lagP
#check @BookProof.NsLagrangianComparisonEsa.lagComparison_esa
#check @BookProof.NsLagrangianComparisonEsa.lagKoopman_esa
```

## Gradient Domination and the Flat-Sextic Obstruction

:::paragraph
Before settling on Kato's flow pipeline, it is natural to ask whether the reverse
elliptic estimate that closes the Standard Model's bosonic sector — pointwise
*gradient domination* $`\sum_i (\partial_i W)^2 \le a W^2 + b` — works for
the Lagrangian Navier–Stokes potential as well.
`BookProof/Ns/ChapterNsGradDomCoercive.lean` (`BookProof.NsGradDomCoercive`)
gives the exact answer, and it splits cleanly into a free coercive piece, a
conditional reduction, and a sharp obstruction.
:::

:::paragraph
Unlike the Yang–Mills Weyl potential, where a quadratic term had to be added by
hand, the Lagrangian energy $`E = 1 + \tfrac12\sum_j v_j^2 + V_\kappa(\xi)` and
the Lyapunov potential $`W = E + \tfrac12\sum_j \xi_j^2` already contain coercive
quadratics in both velocity and displacement. Consequently, the velocity block
obeys $`\sum_j (\partial_{v_j} E)^2 = \sum_j v_j^2 \le 2E` with *no* constant term
(`lagEnergy_vel_gradDom`), and `lagGradDom_of_volDom` reduces gradient domination
of the entire Lyapunov potential $`W` to a single condition `VolDom A B` on the
degree-six volume penalty $`V_\kappa` alone, with explicit constants
$`a = 2A + 3` and $`b = 2B + 3`.
:::

:::paragraph
That reduction raises the concrete question: does every non-negative degree-six
polynomial satisfy `VolDom`? `not_gradDom_flatSextic` proves *no* by exhibiting
the flat sextic $`P(x) = (x_0 x_1 x_2)^2`. Along the hyperbolic curve
$`(t, 1/t, 1)`, the potential stays constant at $`1` while
$`|\nabla P|^2 = 4t^2 + 4/t^2 + 4` grows without bound, defeating every pair
$`(a, b)` — the exact sixth-degree companion to the Standard Model's
flat-quartic obstruction `not_gradDom_flat_quartic` ($`X_0^2 X_1^2` along
$`(t, 1/t)`). Moreover, `VolDom` itself fails for the determinant penalty
$`V_\kappa` along unimodular shears $`I + t(e_x \otimes e_y) + \varepsilon(e_y \otimes e_x)`,
where $`|\nabla V_\kappa|^2 / V_\kappa^2 \to 4/\varepsilon^2` as $`t \to \infty`
and blows up as $`\varepsilon \to 0`. Thus gradient domination does not replace
the Kato flow route (`lagComparison_esa` / `lagKoopman_esa`) that closed the
standing hypothesis unconditionally above (at finite bulk modulus $`\kappa \ge 0` —
recall that $`V_\kappa` is a *weakly compressible* quadratic-in-$`(J - 1)` barotropic
material potential; `BookProof/Ns/ChapterNsCompressibleLagrangian.lean` now
generalizes this exact Kato-flow closure to any coercive polynomial barotropic
energy $`W(F) \ge 0` with nonnegative shear/bulk viscosity via
`CompLagNsData.compLagComparison_esa` and `CompLagNsData.compLagKoopman_esa`,
recovering $`V_\kappa` by `compLagData_of_penalty_pot`, while keeping
non-polynomial $`e(\rho)` growth and cavitation $`J \to 0^+` as explicit
analytic boundaries).
:::

```
#check @BookProof.NsGradDomCoercive.VolDom
#check @BookProof.NsGradDomCoercive.lagEnergy_vel_gradDom
#check @BookProof.NsGradDomCoercive.lagGradDom_of_volDom
#check @BookProof.NsGradDomCoercive.not_gradDom_flatSextic
#check @BookProof.NsVolDomShear.not_volDom_shear
#check @BookProof.NsVolDomExpansion.det_one_add_smul
#check @BookProof.NsVolDomExpansion.volDom_fails_of_normal_form
#check @BookProof.NsVolDomMuLagrangian.lagGradDom_mu
#check @BookProof.SmReverseEllipticQuartic.not_gradDom_flat_quartic
#check @BookProof.NsCompressibleLagrangian.CompLagNsData.compLagComparison_esa
#check @BookProof.NsCompressibleLagrangian.CompLagNsData.compLagKoopman_esa
#check @BookProof.NsCompressibleLagrangian.compLagData_of_penalty_pot
```

# The Pressure Does Not Change the Comparison Operator

:::paragraph
For *incompressible* Navier–Stokes, the pressure enters the residual only through the
pressure-gradient coordinate `q_i = ∂_ip`, and it does *no work* on the velocity:
`Σ_k u_kq_k = 0` on the divergence-free sector. It therefore contributes nothing to the
energy flux `F·∇E` that the criterion bounds, and nothing to the definition of `N`. It is
the Lagrange multiplier of incompressibility, a *second-class* constraint fixed by the
pressure-Poisson equation `Δp = −∂_i(u_j∂_ju_i) + ∂_if_i`, and it is handled by
*elimination* — the same strategy the programme uses for the derivative variables — rather
than by a new gauge symmetry. (*Contrast with unconstrained compressible NS:* when the
incompressibility constraint $`\operatorname{div} u = 0` / $`\det F = 1` is dropped,
pressure is *not* a second-class Lagrange multiplier at all, but a local thermodynamic
equation of state $`p = \rho^2 e'(\rho)` derived from $`W(J) = \rho_0 e(\rho_0/J)` under
kinematic mass conservation $`\rho J = \rho_0`, verified in Lean by
`BarotropicEOS.hasDerivAt_storedEnergy` and `BarotropicEOS.hamDensity_legendre`;
no pressure-Poisson inversion occurs.)
:::

:::paragraph
A BRST charge for it would be cosmetic: a first-class constraint generates residual gauge freedom and
needs BRST, but here `Δp` determines `p` up to an additive constant whose gradient is zero, so there
is no residual freedom to gauge. The constraint algebra is exactly the one classified in
`BookProof/Ns/ChapterNavierStokesEulerian.lean` (`BookProof.NavierStokesEulerian`) and lifted to
the derivative-field BRST charge in `BookProof/Ns/ChapterNsBrstDerivativeGauge.lean`
(`nsDerivBrstCharge_comm_hamiltonian`): the *derivative* relations $`u_{i,j} = \partial_j u_i` are
the ones that carry the gauge generator and the nilpotent charge, while $`\operatorname{div} u = 0`
is an explicit-solution constraint. Consequently the comparison operator is unchanged by the
pressure: the Leray energy in the truncated system, the lifted auxiliary Friedrichs extension in
the full model.
:::

```
#check @BookProof.NsBrstDerivativeGauge.nsDerivBrstCharge_comm_hamiltonian
```

# The One-Particle Obligation, Discharged

:::paragraph
Every comparison layer has two core obligations: lifting $`N` to the nested Fock space, and
verifying that $`N` itself is essentially self-adjoint on the core the proof actually chooses. Both
are solved in full generality in {ref "second-quantization-esa"}[Second Quantization and Essential
Self-Adjointness] (`BookProof.SelfAdjointCoreEsa` and `BookProof.ComparisonCoreEsa`): a
self-adjoint operator is essentially self-adjoint on every graph core of its domain
(`isGraphCore_iff_esa` and `esa_of_isGraphCore`), so any positive Friedrichs comparison operator
automatically discharges its inner core obligation once a graph core is exhibited. For Navier–Stokes,
that leaves only the concrete surjectivity obstruction on the Leray-energy leg (`not_nsEnergy_surjective`),
which is why that leg was rebuilt via affine quadratic Hamiltonians and the square comparison above.
:::

```
#check @BookProof.NsEnergySurjectivityObstruction.not_nsEnergy_surjective
```

# Summary: the Comparison Operator, Per Layer

 * *Mainstream Hamiltonian* $`H_{\rm NS} = \tfrac12\sum_m(\pi_m F_m + F_m\pi_m)`, with the exact quadratic $`B` and the
   hypotheses `leray`, `liouville`: $`N` is the *Leray energy*
   $`N_E = \mathrm{mulOp}(1 + \|u\|^2)`, positive and $`\ge 1` by `nsEnergyOp_quadForm_ge`; the commutator is the
   energy flux (`kvn_comm_energy`), which Leray's identity makes the sign-definite viscous
   dissipation (`fluxPoly_eq`), giving the bound $`2\nu\Lambda\langle x,N_E x\rangle` (`commForm_kvn_energy_bound`) and the
   conclusion `nsKoopman_esa_of_energy_comparison`. The open input is the surjectivity of $`N_E + 1` —
   refuted for this core (`not_nsEnergy_surjective`), which is why the leg is rebuilt via affine
   quadratic Hamiltonians and the square comparison.
 * *Full nonlinear Hamiltonian*, Eulerian or Lagrangian variables: $`N` is the *lifted Friedrichs
   extension of the auxiliary Weyl sum of squares* $`H_{\rm sos}`, which is bounded below
   (`nsFullFockHam_quadForm_nonneg`, `lagFullFockHam_quadForm_nonneg`), so its Friedrichs extension
   exists without a Faris–Lavine detour and lifts to the nested Fock space; the criterion is then run
   with $`c = 0` (`nsFullOuterN_esa`, `lagFullOuterN_esa`). The $`c = 0` is a statement about the
   auxiliary operator, not about $`H_{\rm NS}`.
 * *Mainstream leg, rebuilt in two parts.*  Affine drifts (Stokes, Oseen, any $`Au + c`) are
   quadratic Hamiltonians and are *unconditionally* ESA, with their $`d\Gamma` enclosures
   (`linKoopman_esa`, `nsKoopman_stokes_esa`, `oseenKoopman_esa`, `linKoopman_dGammaOp_esa`); the
   nonlinear generator is ESA on the finite-mode Gauss–polynomial core via the square comparison
   $`N_{\rm NS} = H^2 + 1 + \|u\|^2` (`nsSquareComparison_esa`, `nsKoopman_esa` in
   `ChapterNsSquareComparisonEsa.lean`, and the reduction `nsKoopman_esa_of_squareComparison_esa`),
   through the dense-core form of the criterion (`essentiallySelfAdjointOn_of_farisLavine_dense`,
   `essentiallySelfAdjointOn_of_square_comparison`).
 * *Transformed Lagrangian leg (canonical realization):* the operator
   $`\tfrac12\sum P_i^2 + \nu\sum Q_i^2 + \sum f_i P_i` with an arbitrary
   bounded symmetric constraint term `C` is essentially self-adjoint on the Hermite core
   (`lagConstr_esa`, closing route Kato–Rellich — the common-eigenvector criterion is
   structurally unavailable because $`[P_i,Q_i] = -i`); its comparison is the completed
   square $`N = h + \tfrac12|f|^2`, with `lagCompN_esa`, `lagCompN_nonneg` and the form
   bound `lagCompN_add_one_ge`; the lift $`d\Gamma(N) + 1` is ESA on the finite-particle
   core (`LiftedComparisonEsa.liftedComparison_esa`).  The completed square does *not*
   discharge the `lagKoopman_esa_of_comparison_esa` hypothesis — that is a different
   operator, $`N_L = H_L^2 + E`, on $`L^2(\mathbb{R}^{\mathrm{PIdx}\,K})` — which is
   closed unconditionally by `NsLagrangianComparisonEsa.lagComparison_esa` / `lagKoopman_esa`
   via Kato's flow argument (while `NsGradDomCoercive.not_gradDom_flatSextic` explains why
   the gradient-domination shortcut is obstructed).
 * *In neither layer* is $`N` the Hamiltonian, and $`N = H^2` is invalid for the wrong-domain and the
   $`N + 1`-not-onto reasons above; the general obstruction for $`N = H` is the formalized
   `not_farisLavine_criterion_of_relative_bound`.  Under the final-Hamiltonian convention none of
   these $`N` is ever enclosed: what gets enclosed — creation left, annihilation right — is the
   one-particle Hamiltonian $`h` once its own essential self-adjointness is in hand.

:::paragraph
An independent symbolic cross-check confirms that the pressure-gradient and forcing terms enter
the drift exactly as the residual does, that the pressure and the constraint vanish on the Leray
sector, and that the pressure-Poisson equation fixes $`p` rather than leaving a gauge symmetry; the
Lean theorems cited above provide the machine-checked proof layer.
:::
