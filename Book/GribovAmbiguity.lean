import VersoManual

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "Timepiece and the Gribov Ambiguity" =>
%%%
tag := "gribov-ambiguity"
%%%

# Orientation and Status

:::paragraph
This chapter closes the Standard-Model thread of Part V after {ref "quantization-time-evolution"}[quantization due to time-evolution] and links the Hamiltonian operator programme back to {ref "gauge-symmetry"}[the gauge-symmetry chapter]. It develops the source-field ("timepiece") architecture from the manuscript, traces the dimensional reduction from 4D spacetime fields to the 3D Weyl-gauge Hamiltonian via $`A_0`-integration, tests local observables in the free electromagnetic field, and draws the exact mathematical boundary between algebraic number-shift invariance and a genuine physical Yang–Mills mass gap.
:::

:::paragraph
The verified theorems cited here live in `BookProof/FieldStrength/ChapterFreeEMField.lean` (`BookProof.FreeEMField`), `BookProof/ChapterMassGap.lean` (`BookProof.MassGap`), and the orbit/comprehensive-fixing modules covered in {ref "gauge-symmetry"}[the gauge-symmetry chapter].
:::

# Singular Lagrangians and Statistical Source Field Theory

## Why Singular Lagrangians Clash with Canonical Quantization

:::paragraph
In classical field theory, gauge symmetry arises from a *singular Lagrangian*—a Lagrangian that fails to determine the time-evolution of every field component, leaving arbitrary gauge parameters whose transformations connect physically equivalent trajectories. In the canonical Hamiltonian formalism, a singular Lagrangian constrains certain conjugate momenta to vanish while the corresponding fields remain specified. That constraint clashes directly with canonical commutation relations: forcing a momentum operator to vanish makes its conjugate coordinate completely undefined, and for non-abelian gauge theories standard BRST gauge-fixing encounters global obstructions—the *Gribov ambiguity*—when trying to pick a unique smooth representative per gauge orbit.
:::

:::paragraph
Rather than deriving quantization from a singular Lagrangian, the Timepiece programme starts directly from a wave-function parametrization of probability distributions over field configurations and defines gauge symmetry through algebraic ideals of operators, using BRST cohomology only as an auxiliary simplification on gauge-invariant observables.
:::

## Schwinger Source Inspiration: Timepiece t vs. Evolution Time τ

:::paragraph
To dispense with the singular Lagrangian altogether, the manuscript adapts Schwinger's source formalism into a *statistical source field theory*. Consider first a field $`\varphi(t)` depending on a one-dimensional parameter $`t`—called the *timepiece*—while reserving spatial coordinates for a later separation in the center-of-mass frame. Crucially, the two time parameters play distinct mathematical roles:
:::

* *The timepiece $`t`* indexes the *phase-space trajectories* themselves: the state of the system at any instant is a wave-function over configurations $`t \mapsto \varphi(t)`, so the Fock space behaves like a continuous tensor product of Cauchy spaces over infinitesimal timepiece intervals $`\varphi(t)\,dt`.
* *The evolution parameter $`\tau`* drives the unitary dynamics: advancing $`\tau` both shifts the timepiece intervals and modifies the wave-function on each interval via a Hamiltonian acting as a connection in a covariant derivative $`D_\tau`.

:::paragraph
To match the free-field parametrization of {ref "free-field"}[the free-field chapter], the operator algebra is required to be invariant under translations in the timepiece $`t` ($`i D_t = 0`), while the cyclic state defining the Hilbert space need not be translation-invariant. When the underlying theory comes from a non-singular Lagrangian, imposing $`i D_t = 0` allows one to push the measure forward, eliminate the redundant timepiece axis, and recover the standard single-slice Hamiltonian mechanics directly.
:::

# From 4D Spacetime Fields to the 3D Weyl-Gauge Hamiltonian

:::paragraph
Extending statistical source field theory to four-dimensional $`SU(3)` Yang–Mills places the fields on the 4D jet configuration space $`\mathbb{R}^{164} \times \mathbb{Z}_2^{39}`, where $`164 = 4 + 32 + 128` counts the $`4` spacetime coordinates $`x^\mu`, $`4 \times 8 = 32` gauge potentials $`A_{\mu a}`, and $`4 \times 4 \times 8 = 128` derivatives $`\partial_\mu A_{\nu a}`, while $`\mathbb{Z}_2^{39}` carries the $`8` ghost fields $`\psi_a` and their $`32` spacetime derivatives (minus one $`\mathbb{Z}_2` factor from the graded tensor product).
:::

:::paragraph
In the manuscript's 4D Hamiltonian action, the one-particle density takes the form
:::

$$`H_{\mathrm{4D}}(x,\dots) = i\partial_0 - \pi^i_a A_{ia,0} + \pi^i_a (D_i A_{0a}) - \frac{1}{2}\pi^i_a\pi^i_a - \frac{1}{2} B_{ia} B_{ia}`

:::paragraph
(with the positive sum-of-squares convention $`\tfrac12\pi^i_a\pi^i_a + \tfrac12 B_{ia}B_{ia}` used for the spectral and Friedrichs analysis in {ref "quantization-time-evolution"}[the previous chapter]). Adding the BRST-exact term $`\{\Omega, i\psi_a A_{0a}\} = -\pi^\mu_a A_{0a,\mu} - i\psi^\dagger_a\partial_0\psi_a` together with the timepiece translation-invariance constraint eliminates the $`\partial_0` and $`A_{0a,\mu}` couplings, reducing on a single time slice (via pushforward measure to 3D space) to the 3D Weyl-gauge Hamiltonian $`H_W = \tfrac12\pi^i_a\pi^i_a + \tfrac12 B_{ia}B_{ia}`.
:::

:::paragraph
Because Weyl gauge $`A_0 = 0` is an incomplete fixing, $`H_W` remains invariant under *time-independent* spatial gauge transformations generated by $`\theta_a (D_i \pi^i)_a`. Notice that the time-evolution and remnant gauge transformations of $`A_{0a}` decouple completely from those of the spatial potentials $`A_{ia}`: $`A_{0a}` commutes both with $`H_W` and with the remnant Gauss generators. Integrating out the decoupled $`A_{0a}` variables first—keeping $`A_{ia}` external—therefore yields a consistent description in terms of remnant-gauge-invariant operators depending solely on the 3D spatial fields $`A_{ia}`, which are automatically fully gauge-invariant.
:::

# The Free Electromagnetic Field: Local Observables Without Coulomb Gauge

:::paragraph
For the free electromagnetic field ($`f_{abc} = 0`), there is no Gribov ambiguity and the Hamiltonian is quadratic in the fields, so the abelian field strength reduces to
:::

$$`F_{jk} = \partial_j A_k - \partial_k A_j.`

:::paragraph
Because commuting partial derivations satisfy $`\partial_j\partial_k = \partial_k\partial_j`, any gauge shift $`A_k \mapsto A_k + \partial_k \theta` leaves $`F_{jk}` strictly unchanged (`emFieldStrength_gauge_invariant`). Moreover, when connection components commute, the non-abelian field strength loses its quadratic commutator $`[A_j, A_k]` and collapses identically to the linear Maxwell field strength (`fieldStrengthMul_eq_emFieldStrength_of_commute`, `Fbook_eq_emFieldStrength_of_commute`).
:::

:::paragraph
Crucially, this local identity avoids the non-locality of Coulomb-gauge transverse projectors. In the unconstrained Weyl-gauge formulation, the gauge potential $`A` is excluded from the gauge-invariant observable algebra, and the Gauss constraint $`\nabla \cdot \vec{\pi} = 0` (the vanishing divergence of the electric field) is already enforced in the constraint ideal rather than as an unconstrained Hilbert-space operator. One therefore starts from the local self-adjoint magnetic field $`B_i = \tfrac12\varepsilon_{ijk}F_{jk}` and generates, via unitary time-evolution, the local self-adjoint curl of the electric field $`\vec{\partial} \times \vec{\pi}` (`emFieldStrength_isSelfAdjoint` applied to the conjugate momenta $`\pi_k`), keeping all physical observables strictly local:
:::

```
#check @BookProof.FreeEMField.emFieldStrength
#check @BookProof.FreeEMField.emFieldStrength_antisymm
#check @BookProof.FreeEMField.emFieldStrength_gauge_invariant
#check @BookProof.FreeEMField.fieldStrengthMul_eq_emFieldStrength_of_commute
#check @BookProof.FreeEMField.Fbook_eq_emFieldStrength_of_commute
#check @BookProof.FreeEMField.emFieldStrength_isSelfAdjoint
```

:::paragraph
This proves a local observable identity and its abelian self-adjointness; constructing global non-abelian gauge representatives or settling boundary conditions and zero modes are separate questions.
:::

# Number-Shift Invariance and the Mass-Gap Boundary

:::paragraph
In the manuscript's closing discussion of renormalization and the mass gap, it is suggested that whenever the Hamiltonian $`H` and all observables $`O` commute with the particle-number operator $`N`, one can add $`\lambda N` to $`H` to introduce an arbitrary mass gap without changing any observable expectation value. The exact operator-algebraic content of that manipulation is verified in `BookProof.MassGap`:
:::

* *Observable invariance on the $`N`-commutant.* In any complex Banach algebra, if $`[H, N] = 0` and $`[O, N] = 0`, then Heisenberg evolution under $`H + \lambda N` coincides identically with evolution under $`H` (`heisenberg_number_shift_invariant`).
* *Diagonal spectral shift.* For a diagonal spectrum $`E` with vacuum $`E_0 = 0` and number operator $`N_i = 0` at $`i = 0`, $`1` at $`i \neq 0`, adding $`\lambda N` leaves the vacuum energy at $`0` (`shiftedSpectrum_vacuum`) and shifts every excited level by $`\lambda` (`shiftedSpectrum_excited`), turning a gapless spectrum $`E \equiv 0` into one with gap $`\lambda` (`massGap_shifted_gapless`).

```
#check @BookProof.MassGap.numberOp
#check @BookProof.MassGap.heisenberg_number_shift_invariant
#check @BookProof.MassGap.shiftedSpectrum_vacuum
#check @BookProof.MassGap.shiftedSpectrum_excited
#check @BookProof.MassGap.massGap_shifted_gapless
```

:::paragraph
*Why this does not solve the physical mass-gap problem.* Although the algebraic theorems above are exact within their hypotheses, the manuscript's conclusion that Yang–Mills theory can be endowed with or stripped of a mass gap "without observable consequences" is *not* valid for the physical theory:
:::

1. *Nested-Fock dispersion and vacuum shift.* In the nested-Fock Hamiltonian $`H = d\Gamma(h)`, shifting the one-particle operator $`h \mapsto h + c I` alters the outer Hamiltonian by
   $$`d\Gamma(h + c I) = d\Gamma(h) + c N_{\mathrm{out}}.`
   Although the outer vacuum still has energy zero, every occupied outer sector receives an extra energy $`c N_{\mathrm{out}}`, which alters the relativistic dispersion relation, breaks Poincaré covariance in the physical sector, and defines a *different* shifted model rather than an equivalent gauge choice of the unshifted theory.
2. *Commutant restriction.* Invariance under $`H \mapsto H + \lambda N` holds *only* for observables that commute with $`N` (number-conserving operators). Creation and annihilation operators, particle-number-changing correlation functions, and the spectral gap of the physical Hamiltonian itself are not invariant under shifting by $`\lambda N`.

:::paragraph
Consequently, establishing a genuine Yang–Mills mass gap requires keeping two distinct
statements strictly apart:
:::

* *Unshifted zero-Universe $`\to` one-Universe floor (Tier 2):* an absolute positive
  lower bound $`h \ge \mu I` ($`\mu > 0`) on the unshifted inner Hamiltonian $`h`,
  separating empty $`\Omega_{\mathrm{out}}` ($`n = 0`) from occupied sectors ($`n \ge 1`).
  This is *proved unconditionally* in `BookProof/Qym/ChapterYangMillsMomContGap.lean`
  for both `ymMomContModel` (`su2MomCont_outer_gap` with $`\mu = (g^2/32)^{1/3}`) and
  `99`-coord `ymHamiltonian` (`ym_fock_mass_gap_unconditional`), and it cancels out if
  one subtracts $`\lambda_0(h) I` inside $`h`.
* *Physical 1-Universe excitation mass gap (Tier 3):* because $`\Omega_{\mathrm{out}}`
  holds no physical Universe, the physical 1-Universe ground state sits at energy
  $`\lambda_0(h)` inside $`n = 1`. Shifting $`h_{\mathrm{phys}} = h - \lambda_0(h) I`
  places that ground state at energy $`0`, leaving the *shift-invariant* excitation mass
  gap $`M_{\mathrm{phys}}(g) = \lambda_1(h(\vec{0})) - \lambda_0(h(\vec{0})) > 0`
  (unchanged by $`h \mapsto h + c I`!). Its *qualitative positivity is now proved
  unconditionally for all $`SU(N)` ($`N \ge 2`, $`g \neq 0`)* — including explicit
  `SU(2)` and `SU(3)` specializations and global-$`SU(N)` colour-singlet inheritance —
  in `BookProof/Qym/ChapterYangMillsK0MassGap.lean` (see
  {ref "quantization-time-evolution"}[Yang–Mills quantization]). Quantitative
  infinite-space SIRK lower bounds (`SM7`/`Y15b`) and the formally distinct Clay/OS 4D
  continuum Yang–Mills Millennium statement remain separate and *open*.

# What the Topology Theorem Actually Excludes

:::paragraph
In non-abelian gauge theories, the Gribov ambiguity is often summarized as the impossibility of continuous global gauge fixing. The topological theorem formalized in {ref "gauge-symmetry"}[the gauge-symmetry chapter] pins down what is genuinely excluded: for a non-trivial free group action on a nonempty preconnected configuration carrier, there is no *clopen* comprehensive slice picking a single representative per orbit. That statement does not by itself exclude every smooth local section, nor does it construct a measurable global non-abelian gauge fixing. The Timepiece programme avoids choosing a global representative map by keeping all gauge orbits in the underlying configuration measure and restricting physical observables to the gauge-invariant subalgebra.
:::

# The Algebraic-Ideals View of Gauge

:::paragraph
At the algebraic level, {ref "gauge-symmetry"}[the gauge-symmetry chapter] proves that gauge-invariant functions on configuration space factor faithfully through the orbit quotient, so a comprehensive gauge fixing retains all invariant observables even when multiple points per orbit remain in the support of the measure. Distinguishing a literal ideal quotient, a commutant subalgebra, and BRST state cohomology—and supplying explicit maps between them on dense operator cores—is what separates a well-posed algebraic skeleton from a complete field-theoretic construction.
:::

:::paragraph
On the continuous and jet-space Yang–Mills realizations (`BookProof.YangMillsSUNSymmetry`, `BookProof.YangMillsSUNFlow`, and `BookProof.YangMillsExistenceUniqueness`), this orbit-quotient picture is instantiated concretely for every $`SU(N)` ($`N \ge 2`): global adjoint colour rotations generated by `suNGaugeAlgebra N hN` commute unconditionally with the inner and outer Friedrichs Stone flows and spectral PVMs (`suNMomCont_gauge_invariant_mass_gap` — packaging the Tier-2 unshifted ground-energy floor $`\lambda_0(h) \ge \mu > 0` above empty $`\Omega_{\mathrm{out}}` together with global $`SU(N)` invariance — `ymColourRotationU_comm_ymInnerPvm`, `ymGaussStone_comm_ymInnerStone`), global colour-singlet subspaces are closed and dynamically invariant (`ymMomContInnerSinglet_isClosed`, `ymMomContOuterSinglet_isClosed`), and `[ymMomContOmega, ymMomContH] = 0` descends uniquely to algebraic BRST cohomology $`\ker \Omega / \operatorname{im} \Omega` (`ymMomContBrstHam_mkQ`, `ymMomContBrstHam_unique`, `ymMomCont_brst_ghostVac_iff_gauss_zero`). Moreover, on the rest-frame $`\vec{k} = \vec{0}` core, the unique real ground state of the unconditional Tier-3 excitation mass gap automatically lies in the global-$`SU(N)` colour-singlet sector (`suN_ymK0Inner_singlet_excited_mass_gap` in `BookProof.YangMillsK0MassGap`). Crucially, however, an abelian local Gauss shift commutes with the free $`g = 0` Hamiltonian (`ymMomCont_abelian_local_gauss_comm`) yet fails to commute for every $`N \ge 2` at $`g \neq 0` (`suNMomCont_local_shift_not_comm`), marking the exact local-vs-global boundary of the decoupled `(k, A)` model without claiming a global non-abelian Gribov section or the formally distinct Clay/OS 4D continuum Yang–Mills statement.
:::

:::paragraph
*Single-mode direct-Fourier contrast.* In `BookProof/Qym/ChapterYangMillsLongitudinalBrstDensity.lean` (`Work/YangMillsLongitudinalBrstDensityAudit.lean`, 78/78 clean), restricting to the single-mode direct-Fourier longitudinal gauge condition $`\vec{k}\cdot\vec{A}^a = |k|A_\parallel^a` gives the real algebraic Faddeev–Popov matrix $`M_{\mathrm{YM}}(k, A_\parallel) = |k|I_{N_c} - g\,\mathrm{ad}(A_\parallel)`. Because $`\mathrm{ad}(A_\parallel)` is skew-symmetric, $`\|M_{\mathrm{YM}} v\|^2 \ge |k|^2\|v\|^2`, so $`\det M_{\mathrm{YM}} \ne 0` (`ymFpMat_det_ne_zero`) for all $`\vec{k} \ne \vec{0}` and all real $`A_\parallel` — *zero single-mode Gribov horizon*. By contrast, complexifying $`A_\parallel \to \alpha_\parallel` yields $`M_{\mathrm{coh}}(k, \alpha_\parallel)`, which stays invertible only inside $`\|\mathrm{ad}(\mathrm{Im}\,\alpha_\parallel)\|_F < |k|/\sqrt{2}` (`ymCohFpMat_det_ne_zero_of_small_imag`) and develops an explicit *spurious Gribov zero* at $`\alpha_2 = i|k|/(g\sqrt{2})` for `SU(2)` (`su2_ymCohFpMat_singular_imag`). Together with non-normality of $`a_\parallel^a` (`ymLongAnnih_nonNormal`), non-orthogonality and nonzero off-diagonal $`A_\parallel`-kernels of coherent states (`cohWavefn1D_overlap_norm_sq`, `cohWavefn1D_kernel_offDiag_ne_zero`), and the minimum-uncertainty momentum floor $`\langle\pi_\parallel^2\rangle \ge \tfrac{1}{2} > 0` (`cohWavefn1D_longMomSq_ge_half`), the density matrix *must be diagonal in $`A_\parallel^a` itself* (`YmLongDiagDensity`, `YmLongDiagMixedDensity`), while only the perpendicular components $`\vec{A}_\perp^a` admit an arbitrary quantum density matrix (including transverse coherent states). This does not eliminate the continuum multi-mode spatial-gradient Gribov horizon of $`M(\vec{x})` or establish interacting non-abelian local-shift BRST invariance.
:::

# Scope and Summary

:::paragraph
This chapter establishes the statistical source-field ("timepiece" $`t` vs. evolution parameter $`\tau`) framework, the 4D-to-3D Weyl-gauge $`A_0`-integration reduction, the local abelian observables $`B_i` and $`\nabla \times \vec{\pi}` of `BookProof.FreeEMField`, the arbitrary-$`SU(N)` global-rotation, BRST cohomology descent, and local-shift dichotomy (`suNMomCont_gauge_invariant_mass_gap`, `ymMomContBrstHam_unique`, `suN_ymK0Inner_singlet_excited_mass_gap`, and `suNMomCont_local_shift_not_comm`), and the exact operator-algebraic scope and limitation of number-shift invariance in `BookProof.MassGap`. Together with the topological orbit-obstruction and invariant-factorization theorems of {ref "gauge-symmetry"}[the gauge-symmetry chapter], these results clarify the four-tier mass-gap boundary: neither $`\lambda N` shifts nor the Tier-2 unshifted floor prove the physical 1-Universe excitation gap; the *qualitative* rest-frame ($`\vec{k} = \vec{0}`) excitation mass gap is now proved unconditionally for all $`SU(N)` ($`N \ge 2`, $`g \neq 0`) in `ChapterYangMillsK0MassGap.lean`, while quantitative infinite-space SIRK lower bounds (`SM7`/`Y15b`) and the formally distinct Clay/OS 4D continuum Yang–Mills statement remain open, and `HamControlsChargeOnCore` is refuted on the `99`-coordinate jet core by `not_hamControlsChargeOnCore`.
:::
