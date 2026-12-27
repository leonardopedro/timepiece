import VersoManual

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "Eliminating the Derivative Variables in Quantum Gravity" =>
%%%
tag := "qg-elimination"
%%%

# Orientation and Status

:::paragraph
The derivative-variables thread's service for gravity: the same elimination
that {ref "fourier-elimination"}[the Fourier-elimination chapter] states as
strategy is carried out here for the vielbein sector of the $`R^2`
Starobinsky model — deleting twenty-seven derivative components per momentum
while reproducing the vielbein self-interaction and the scalaron coupling
verbatim. It is the structural companion of
{ref "starobinsky-scalaron"}[the Starobinsky scalaron] chapter that follows.
:::

:::paragraph
The route: the problem (twenty-seven derivative components per momentum), step
one (the torsion is a form in the physical modes alone), step two (the whole
Hamiltonian on the nine components), and what the elimination establishes — and
what it leaves open.
:::

:::paragraph
The proofs live in `BookProof/Qg/ChapterQgFourierElimination.lean`
(`BookProof.QgFourierElim`) and `BookProof/Qg/ChapterQgFullEliminated.lean`
(`BookProof.QgFullEliminated`), reusing the comparison, convolution, and
tensor-sum machinery developed in the Navier–Stokes and Part IV operator
chapters.
:::

# What the Rebuilt Operator Does and Does Not Prove

:::paragraph
The retained exact wall and trace coupling are part of the inner $`h`.
The final outer operator is $`d\Gamma(h)`; its outer quadraticity does not
remove any of these interactions. The eliminated mode-family ESA theorem
concerns that defined realization. Identification with another Jordan,
Einstein, densitized or numerical realization needs a domain/core map and
term-by-term intertwining, including the coupling.
:::

:::paragraph
A scalaron fiber with the exact exponential is a useful comparison, but its
strict edge is not automatically an edge of the coupled vielbein model.
Likewise, a conditional multiplier norm-gap criterion cannot supply that
identification or positivity. Across NS, QG, QYM, SM, and $`\lambda\phi^4`,
spatial-derivative products enter $`h` through momentum-space convolutions; what
is specific to the derivative-variable formulation of NS and QG here is the
algebraic elimination of auxiliary jet/torsion coordinates by Fourier
substitution, which does not replace the gauge field-strength and matter
constructions of QYM or the Standard Model.
:::

# The Gauge-Reduction Scope of This Elimination

:::paragraph
The {ref "gauge-symmetry"}[gauge-symmetry chapter] asks whether every physical
orbit is retained and how observables and measures descend. The substitution
here establishes the stated eliminated realization; it does not by itself
identify a full diffeomorphism/BRST quotient. That identification needs the
actual gauge action, measure, domains and closed-dynamics map. Keep the
complete vielbein $`R^2` operator, exact exponential and interactions in that
map. The subsequent SIRK subspace is a numerical approximation space, not a
replacement for the physical quotient.
:::

# Modewise Substitution Versus Spatial Products

:::paragraph
As shown in {ref "fourier-elimination"}[the Fourier-elimination chapter], keep
the direct-Fourier vs. convolution split explicit: at *frozen* density $`e`,
the eliminated linear torsion $`T_{\mu\nu}^i(k) = i(k_\mu e_\nu^i - k_\nu e_\mu^i)`
and its quadratic square are momentum-diagonal (*direct-Fourier*, zero
convolution), whereas nonlinear products involving *dynamical* $`e = \det e_i^a`,
$`1/e`, and $`e\mathcal{T}^2` genuinely require a momentum convolution over
distinct momenta. Note also that `EGMode = Mom × EComp` uses the discrete
periodic-box index `Mom := Fin 3 → ℤ`, distinct from `book.tex`'s continuous
$`\mathbb{R}^3_k` arena (`QG-2` in `PLAN_LEAN_SPECIALIST_QG_FLOW.md`). A
same-momentum parcel polynomial or a momentum-diagonal Gram matrix is therefore
a specified reduced realization (`qgElimFullModes`), not automatically
identical to every spatial product of the full field theory until all
convolution coefficients, transform normalizations, reality constraints, and a
common inner core are matched inside $`h` before outer enclosure.
:::

# The Problem: Twenty-Seven Derivative Components Per Momentum

:::paragraph
The quantum-gravity model of record is the $`R^2` (Starobinsky) Hamiltonian in *vielbein* form,
with the *full exponential* Einstein-frame scalaron wall and the interaction (coupling) terms. Its
field-space model carries `36` components per momentum: the nine vielbein components
$`e_\nu^i(k)` *and* the twenty-seven independent derivative variables $`D_{\mu\nu}^i(k)`, the latter
present because the derivative gauge forms $`G_{\mu\nu}^i = D_{\mu\nu}^i - i k_\mu e_\nu^i` are imposed
inside the quadratic form.
:::

:::paragraph
The {ref "fourier-elimination"}[Fourier-elimination chapter] explained for Navier–Stokes why the
strategy of record *eliminates* such variables instead of fixing them by a BRST gauge symmetry:
the substitution is used when the operator is *defined*, so the auxiliary variables never have to
exist. This chapter is the quantum-gravity half of that strategy, and it is done in two steps — first
the derivative components alone (which is where the vielbein self-interaction lives), then the whole
Hamiltonian, rebuilt on the nine physical components with nothing else left over.
:::

# Step One: the Torsion Is a Form in the Physical Modes Alone

:::paragraph
Read the gauge condition as a substitution, $`\sigma(D_{\mu\nu}^i(k)) = k_\mu e_\nu^i(k)`, and the
torsion becomes a linear form in the physical vielbein modes `CMode` only — the extended space
`EMode` appears neither in the definition nor in the domain of the operator built from it:
:::

 * `elimD` is the elimination and `elimTorsion` the torsion $`T = D - D^{\mathsf T}` *after* it; both
   have type $`\mathrm{CMode} \to \mathbb C`;
 * `elimTorsion_eq_torsionCoef`: the eliminated torsion is exactly the physical Fourier torsion
   $`k_\mu e_\nu^i - k_\nu e_\mu^i` at momentum `k` (and zero on the other momenta), so the
   substitution is *lossless*; `elimTorsion_eq_gaugeReduce` identifies it with the gauge-reduced
   extended form of the BRST chapter, which is how that chapter's identities are restated as an
   elimination rather than as a symmetry;
 * `elimTorsion_antisymm`, `elimTorsion_diag`, `elimTorsion_conj`: the structural facts — the
   torsion is antisymmetric in the derivative indices, vanishes on the diagonal, and is
   real-coefficient;
 * `elimGram_eq_contTorsionGram`: the Gram matrix of *all* eliminated torsion forms is exactly the
   vielbein self-interaction `contTorsionGram` of the continuum model, with no hypothesis relating
   the two momenta (off the momentum diagonal both sides vanish). This is the statement that makes
   the elimination admissible: the interaction of the model survives it verbatim;
 * consequently `qgElimModes` is the continuum mode data (`qgElimModes_A` states that its
   self-interaction matrix *is* the eliminated Gram matrix), and `qgElim_esa` /
   `starobinsky_qgElim_esa` give essential self-adjointness of the model it defines on the outer Fock
   space, with the full exponential Einstein-frame wall and *arbitrary coupling constant*. No BRST
   charge, no ghost sector and no restriction-to-a-subset argument is used: the physical torsion is
   the only torsion from the start.

```
#check @BookProof.QgFourierElim.elimD
#check @BookProof.QgFourierElim.elimTorsion
#check @BookProof.QgFourierElim.elimTorsion_eq_torsionCoef
#check @BookProof.QgFourierElim.elimTorsion_eq_gaugeReduce
#check @BookProof.QgFourierElim.elimTorsion_antisymm
#check @BookProof.QgFourierElim.elimTorsion_conj
#check @BookProof.QgFourierElim.elimGram_eq_contTorsionGram
#check @BookProof.QgFourierElim.qgElimModes
#check @BookProof.QgFourierElim.qgElimModes_A
#check @BookProof.QgFourierElim.qgElim_esa
#check @BookProof.QgFourierElim.starobinsky_qgElim_esa
```

:::paragraph
In the *full* vielbein–scalaron model, whose modes carry the nine vielbein components together with
the twenty-seven derivative components, `elimConfig` parameterizes the derivative-gauge constraint
surface *exactly*: an eliminated configuration satisfies all twenty-seven constraints identically
(`formValue_dGauge_elimConfig`), and every configuration satisfying them is eliminated
(`eq_elimConfig_of_gauge_fixed`). On that surface the torsion form is the exact Fourier torsion
(`formValue_torsion_elimConfig`) and the transverse gauge form is unchanged
(`formValue_gauge3d_elimConfig`). The elimination is not vacuous — `elimTorsion_ne_zero` exhibits a
torsion that the elimination genuinely produces.
:::

```
#check @BookProof.QgFourierElim.elimConfig
#check @BookProof.QgFourierElim.formValue_dGauge_elimConfig
#check @BookProof.QgFourierElim.eq_elimConfig_of_gauge_fixed
#check @BookProof.QgFourierElim.formValue_torsion_elimConfig
#check @BookProof.QgFourierElim.formValue_gauge3d_elimConfig
#check @BookProof.QgFourierElim.elimTorsion_ne_zero
```

# Step Two: the Whole Hamiltonian on the Nine Components

:::paragraph
Step one still leaves the derivative-gauge *form* in the quadratic form of the full model. Step two
rebuilds the entire Hamiltonian — vielbein self-interaction (torsion), derivative gauge fixing, 3D
transverse gauge fixing, the scalaron in position representation with the full exponential
Einstein-frame wall, and the coupling to the trace of the vielbein — on the nine eliminated
components `EComp` alone, i.e. on `EGMode = Mom × EComp`, and proves its essential self-adjointness
again, by the same Faris–Lavine route, on the *smaller* outer Fock space:
:::

 * `elimCoef` is the coefficient vector of each form *in the nine vielbein components only*, and
   `eFormValue` evaluates it; `eFormValue_torsion`, `eFormValue_dGauge`,
   `eFormValue_gauge3d` are the three families of forms, and
   `eFormValue_eq_formValue_elimConfig` is the agreement with the eliminated configurations of step
   one — the two steps describe the same forms;
 * the coefficient bound is uniform in the momentum, `norm_elimCoef_le` — needed because the
   elimination trades the extended index for momentum-dependent coefficients;
 * `eGram` is the self-interaction Gram matrix on the physical modes, with `eGram_herm`,
   `eGram_off` (the neighbourhood sparsity) and the Schur-type bound `norm_eGram_le`; then
   `eGram_eq_torsion_add_gauge3d` decomposes it and `eGram_quadForm` / `gGram_quadForm` are the
   quadratic forms of the eliminated and gauge-fixed presentations, identified by
   `quadForm_eq_of_gauge_fixed`;
 * `eCoupling` is the coupling to the trace (`eTrace`), with `eCoupling_herm`, `eCoupling_off` and
   `norm_eCoupling_le`; this is where the scalaron-vielbein *interaction terms* enter;
 * `qgElimFullModes` assembles the mode data (carrying `WallPot.pot = φ²/4 + V(φ) + σ` inside
   each mode fiber for the Faris–Lavine comparison `N` — distinct from the unmodified flat-plateau
   Starobinsky potential `starobinskyV`), and the results are
   `qgElimFull_esa_farisLavine`, `qgElimFull_esa_core_fl` (the essential self-adjointness on the
   finite-occupation core), `eSecCore_dense`, and the scalaron instances `starobinsky_qgElimFull_esa`
   / `starobinsky_qgElimFull_esa_core` — with the full exponential wall and arbitrary coupling.

```
#check @BookProof.QgFullEliminated.EComp
#check @BookProof.QgFullEliminated.EGMode
#check @BookProof.QgFullEliminated.elimCoef
#check @BookProof.QgFullEliminated.eFormValue
#check @BookProof.QgFullEliminated.eFormValue_eq_formValue_elimConfig
#check @BookProof.QgFullEliminated.norm_elimCoef_le
#check @BookProof.QgFullEliminated.eGram
#check @BookProof.QgFullEliminated.eGram_eq_torsion_add_gauge3d
#check @BookProof.QgFullEliminated.eGram_quadForm
#check @BookProof.QgFullEliminated.quadForm_eq_of_gauge_fixed
#check @BookProof.QgFullEliminated.eCoupling
#check @BookProof.QgFullEliminated.norm_eCoupling_le
#check @BookProof.QgFullEliminated.qgElimFullModes
#check @BookProof.QgFullEliminated.qgElimFull_esa_farisLavine
#check @BookProof.QgFullEliminated.qgElimFull_esa_core_fl
#check @BookProof.QgFullEliminated.starobinsky_qgElimFull_esa
```

:::paragraph
Under the nested-Fock architecture of
{ref "second-quantization-esa"}[Second Quantization and Essential Self-Adjointness],
the outer Hamiltonian is quadratic in the outer creation and annihilation
ladders $`H = d\Gamma(h)`, while the fields and their eliminated spatial
derivatives enter the inner operator $`h` through the spatial Fourier
substitution of {ref "fourier-elimination"}[the Fourier-elimination chapter]
(`BookProof.QgFourierElim`, `BookProof.QgFullEliminated`).
:::

:::paragraph
The final Hamiltonian of the sector is again the one-particle Hamiltonian enclosed in creation (on
the left) and annihilation (on the right) operators on the outer Fock space, and the chapter proves
the structural clauses that make that enclosure usable: `qgElimFull_momentum_conserving` (momentum),
`qgElimFull_number_conserving` (the one-particle operator of each mode, so that every
particle-number sector is preserved), `qgElimFull_stone_flow` and `starobinsky_qgElimFull_stone_flow`
(the single-time package by Stone's theorem). The model is not degenerate:
`elimCoef_torsion_ne_zero`, `elimCoef_gauge3d_ne_zero`, `eGram_diag_ne_zero` and `eCoupling_ne_zero`
exhibit non-vanishing torsion, transverse gauge and trace coupling at non-zero momentum and coupling,
and `infinite_egmode` records that the eliminated mode set is infinite, so the outer Fock space is a
genuine infinite-dimensional one.
:::

```
#check @BookProof.QgFullEliminated.qgElimFull_momentum_conserving
#check @BookProof.QgFullEliminated.qgElimFull_number_conserving
#check @BookProof.QgFullEliminated.qgElimFull_stone_flow
#check @BookProof.QgFullEliminated.starobinsky_qgElimFull_stone_flow
#check @BookProof.QgFullEliminated.eCoupling_ne_zero
#check @BookProof.QgFullEliminated.elimCoef_gauge3d_ne_zero
#check @BookProof.QgFullEliminated.infinite_egmode
```

# What This Establishes, and What It Leaves Open

:::paragraph
The verified layer:
:::

 * the derivative variables of the vielbein sector carry *no independent content*: the constraint
   surface is exactly the image of the elimination (`formValue_dGauge_elimConfig`,
   `eq_elimConfig_of_gauge_fixed`), the eliminated torsion is the physical torsion
   (`elimTorsion_eq_torsionCoef`), and the vielbein self-interaction is reproduced verbatim
   (`elimGram_eq_contTorsionGram`);
 * the full model — $`R^2` vielbein, full exponential wall, interaction terms — is essentially
   self-adjoint on the nine-component representation with arbitrary coupling, both on the Friedrichs
   domain and on the finite-occupation core (`qgElimFull_esa_farisLavine`,
   `qgElimFull_esa_core_fl`, `starobinsky_qgElimFull_esa`, `starobinsky_qgElimFull_esa_core`), with
   momentum and particle number conserved and the Stone flow available;
 * the BRST material is thereby *restated*, not discarded: it survives as the consistency check that
   the elimination agrees with the gauge reduction (`elimTorsion_eq_gaugeReduce`).

:::paragraph
Open items, as standing obligations (see `PLAN_LEAN_SPECIALIST_QG_FLOW.md` `QG-1`–`QG-7`):
:::

 * the coupling across *differing bases* — sums of the form $`\sum_\ell d\Gamma(h_\ell)` — is
   already proved separately (`ChapterQgCouplingDGammaSum.lean`, `ChapterFockDifferingBasesEsa.lean`)
   under its stated bounds, making the multi-gauge-sector model a single second-quantized operator;
 * upgrading `Mom := Fin 3 → ℤ` to `book.tex`'s continuous $`\mathbb{R}^3_k` arena (`qgMomContModel`,
   `QG-2`), wiring `ChapterSecondQuantizationFriedrichs` onto the unmodified `starobinskyEdgeHam`
   (`QG-1`), and handling dynamical non-frozen $`e = \det e_i^a` (`QG-7`);
 * the four-tier QG mass-gap hierarchy (Tier-3 excitation gap below plateau $`M^4/(16\alpha)` and
   confining shear+scalaron, `QG-3`), `DensityMix` global Poincaré/Lorentz/diffeomorphism constraints
   (`QG-4`), and Shift-Invert SIRK live dyadic certificates (`QG-5`).

:::paragraph
The general lifted-core, graph-core, and decoupled tensor-sum obligations are
already discharged once and for all in
{ref "second-quantization-esa"}[Second Quantization and Essential Self-Adjointness]
(via `dGamma_essentiallySelfAdjointOn_of_esa`,
`BookProof.ComparisonCoreEsa.esa_of_isGraphCore`, and
`BookProof.TensorSumChain.chain_esa`, respectively): both the Gauss-polynomial
graph core and the compactly supported smooth scalaron core are cores of
essential self-adjointness, and any decoupled TEGR-plus-scalaron tensor sum is
essentially self-adjoint automatically. What remains genuinely open is the
*interaction* content: the full exponential wall and the scalaron–vielbein
coupling live inside $`h` as one-particle matrix elements, and their combined
spectral theory beyond essential self-adjointness is where the mass-gap
investigation continues.
:::
