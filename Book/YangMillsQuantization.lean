import VersoManual

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "Quantization Due to Time-Evolution: Yang–Mills and Classical Statistical Field Theory" =>
%%%
tag := "quantization-time-evolution"
%%%

# Orientation and Status

:::paragraph
The quantization chapter of the Standard-Model thread: the manuscript's proposal
that quantization *arises from time-evolution* rather than being postulated,
worked out for Yang–Mills. It needs the BRST vocabulary of
{ref "gauge-symmetry"}[the gauge-symmetry chapter] and belongs with
{ref "real-representations"}[real representations] before it and
{ref "gribov-ambiguity"}[the Gribov ambiguity] after it.
:::

:::paragraph
The route: the problem (the inconsistencies of quantum Yang–Mills, classical
statistical field theory, and quantum gravity), the structure constants of
SU(3), the field strength and the Bianchi identity, the Weyl relations as the
engine of quantization, the nilpotent BRST charge, positivity of the
Weyl–Gauge Hamiltonian, its quadratic form and the Friedrichs route, the
Friedrichs extension without a boundedness hypothesis, and the field-space
realization on the product Hermite core.
:::

:::paragraph
The proofs include `BookProof/QuantizationWeyl`, `BookProof/WeylHamiltonian`,
the Yang–Mills chapters (`YangMillsSU`, `YangMillsFieldStrength`,
`YangMillsBianchi`, `YangMillsFriedrichs` and its limit/abelian variants), and
the graded Fock/Friedrichs/Hashimoto chapters that the field-space realization
rests on.
:::

# Gauge Fixing Before the Operator Estimates

The {ref "gauge-symmetry"}[gauge chapter] distinguishes comprehensive orbit
coverage, invariant observables, a physical state quotient and numerical
compression. Temporal gauge $`A_0=0` removes a multiplier; its bookkeeping
identity for the BRST-exact gauge-fixing term does not solve the residual
spatial Gauss law. The positivity and ESA results below apply to their
specified realizations. Their physical interpretation needs the actual charge,
measure, domains and a dynamics intertwiner. A Mehler isometry transfers a
representation only after the operator identity on a suitable core is proved.
The later SIRK window is an approximation to that identified operator.

# Reading the New Core Proofs

The new `Qym/ChapterYangMillsMehlerBridge` makes the representation issue
concrete. For the Gaussian density $`\gamma(x)=e^{-x^2/2}`, let
$`g(x)=\gamma(x)^{1/2}=e^{-x^2/4}`. Multiplication by $`g` formally moves
from the weighted space to Lebesgue space. On differentiable functions its
first-order identity is $`U\partial U^{-1}=\partial+x/2`, and
$`(\partial+x/2)g=0`. The second-derivative calculation shows that $`g`
has energy zero for $`-\partial^2+x^2/4-1/2`.

```
#check @BookProof.YangMillsMehlerBridge.gaussRoot_sq
#check @BookProof.YangMillsMehlerBridge.conj_deriv
#check @BookProof.YangMillsMehlerBridge.gaussRoot_vacuum
#check @BookProof.YangMillsMehlerBridge.gaussRoot_oscillator_ground
#check @BookProof.YangMillsMehlerBridge.HasOneParticleFormGap
#check @BookProof.YangMillsMehlerBridge.abelian_no_one_particle_form_gap
#check @BookProof.YangMillsMehlerBridge.no_absolute_gap_of_kernel_vector
```

The later modules now supply more than that scalar identity.
`YangMillsMehlerLp.mehlerLpEquiv` constructs the real one-coordinate
$`L^2` isometric equivalence for the stated Gaussian measure, and
`YangMillsMehlerProduct.conj_dirichletVec99` proves the product conjugation
$`-\Delta+|x|^2/4-99/2` on functions with the stated coordinate derivatives.
These are different levels of transfer: an isometry of spaces and an identity
on differentiable functions. A common complex operator core, its graph closure
and the normalized measure conventions still have to be matched when applying
them to a particular Hamiltonian. The Gaussian reference calculation by itself
proves no QYM coercivity; it cannot supply the physical magnetic interaction.

```
#check @BookProof.YangMillsMehlerLp.mehlerLpEquiv
#check @BookProof.YangMillsMehlerProduct.conj_dirichletVec99
```

`HasOneParticleFormGap` now names the precise whole-inner-space target.
The abelian instance cannot satisfy it with a positive constant, and the
kernel-vector obstruction explains why a gap only on an inner ground
complement does not suffice: an inner zero mode is a non-vacuum outer
one-particle zero-energy state. These new source declarations still need
the specialist's import, axiom and elaboration checks in this book wave.

`YangMillsFieldStrength` proves the action of ordered pairs and diagonal
finite-matrix sandwiches. It does not identify its occupation-diagonal magnetic
model with the full physical nonabelian field strength. In particular,
$`d\Gamma(M)d\Gamma(N)\ne d\Gamma(MN)` on general outer states: form
the magnetic square inside $`h` first. `YangMillsFormDomination` gives lower
comparison thresholds; subtracting them cannot prove a target excitation gap.
The new polynomial ladder identities explain inner core bookkeeping without
discharging this physical identification or nonabelian coercivity.

```
#check @BookProof.YangMillsFockGapChain.ym_fock_vacuum_annihilated
#check @BookProof.YangMillsFockGapChain.ym_fock_mass_gap_of_one_particle_form_gap
#check @BookProof.YangMillsFormDomination.certified_separation
```

The first result is structural; the second retains its strict one-particle
form-gap hypothesis; the third is comparison arithmetic. See
{ref "proof-plans"}[the specialist work order] for the remaining analytic
and OS identification tasks. This wave updates interpretation and citations;
it does not claim a new compilation or continuum QYM gap.

Two further model results explain what useful analytic progress looks like.
`YangMillsLadderL2` removes a finite box from the coefficient-core creation
ladder identity; its amplitudes grow with occupation, and the nonzero bare
creation kernel is asymmetric. The modeled symmetric form must therefore
be distinguished from the creation ladder itself.
`YangMillsFormKLMN` proves form-domain stability, a lower bound and a
self-adjoint realization for the diagonal symbol model with relative bound
less than one. These are substantive model theorems, but neither identifies
the physical nonabelian magnetic operator or supplies its uniform bound.

```
#check @BookProof.YangMillsFormClosureND.magCore_single_apply
#check @BookProof.YangMillsFormClosureND.magKernel_asymm
#check @BookProof.YangMillsFormClosureND.formDom_of_relativeBound_add
#check @BookProof.YangMillsFormClosureND.klmn
```

# From Monomials to Hermite Coordinates: What Has Closed

Gram–Schmidt starts with weighted monomials; the band estimates use product
Hermite functions. To compare their matrices one must compare the normalized
vectors, not just their spans. The recurrence shows that $`x^\alpha-He_\alpha`
has smaller total degree. List all lower degrees first: Gram–Schmidt then
removes exactly that smaller-degree part, and normalization leaves the Hermite
function itself. The phase is $`1`. `DegreeEnumeration` constructs such an
enumeration for every positive dimension, including the QYM dimension $`99`.

```
#check @BookProof.DegreeEnumeration.exists_degreeCompatible
#check @BookProof.HermiteBridgePhases.coreBasis_eq_hermBasisN
#check @BookProof.YangMillsCoreBasisGates.ymEnum_degreeCompatible
#check @BookProof.YangMillsCoreBasisGates.bridgePhases_one
#check @BookProof.YangMillsCoreBasisGates.ymCoreCol_essentiallySelfAdjointOn_core
```

The last theorem still assumes the weighted commutator gate. The row and column
gates are proved at weight $`w_k=(\deg k+1)^2`; the basis construction does not
prove the third gate. This is a boundary of that comparison method, separate
from the existing `YangMillsNonAbelianEsa.ym_h_esa` and `ym_dGamma_esa` for the
defined gauge-fixed operator and its enclosure. ESA and a strict form gap are
also different conclusions.

Why might the gate fail? Multiplication by $`x^4` has the exact entry
$`\langle\psi_{n+4},x^4\psi_n\rangle
=\sqrt{(n+1)(n+2)(n+3)(n+4)}`. It grows quadratically with $`n`, whereas the
commutator weight across this band decays only as $`1/n`. The single-entry
model therefore violates every constant commutator bound. Applying this
obstruction to QYM requires an actual nonzero coefficient and control of
cancellation in the full magnetic square. An upper band estimate cannot
establish that lower bound.

The bridge and the enumeration above are theorems, and so is the quartic
coefficient this obstruction needs, for each of the three magnetic components.
`YangMillsQuartic.coeff_magPoly_sq_one` computes the coefficient of
$`x_{A(0,b)}^2x_{A(2,c)}^2` in the square $`(B_{1a})^2` of one magnetic
component as $`(f_{abc}-f_{acb})^2`; `coeff_magPoly_sq_zero` and
`coeff_magPoly_sq_two` are the same computation at the monomials of $`B_{0a}`
and $`B_{2a}`. The three `exists_quartic_coeff*` lemmas turn nonsymmetry of the
structure constants in the last two colour slots into a nonzero coefficient.
The symmetric case gives $`0`, so this is a hypothesis on $`f_{abc}` and not a
consequence of $`f_{abc}\neq 0` alone; for totally antisymmetric constants the
coefficient is $`4f^2`.

The matrix element itself is now computed rather than estimated.
`HermiteMvMatrixElement.inner_mulOp_hermiteMv_eq_sum` writes the entry of an
arbitrary polynomial as its coefficients against the product-form Hermite
weights of `entry_hermiteMvLp_prod`, and
`YangMillsQuarticEntry.magPoly_sq_entry_eq_coeff_mul_weight` shows that at the
quartic row $`\beta+2e_p+2e_q` the entry of $`(B_{ia})^2` is *exactly* the
coefficient times the explicit weight
$`\sqrt{(\beta_p+1)(\beta_p+2)}\sqrt{(\beta_q+1)(\beta_q+2)}`. There is no
remainder: every other monomial of the square has a coordinate whose exponent
is below the row's, and the one-dimensional Hermite factor there vanishes by
orthogonality. On a degree-compatible enumeration the row index is strictly
beyond the column, with degree gap at most $`4` (`ymEnum_quartic_row`);
`magPoly_sq_entry_three` sums the three components of one colour at their own
quartic rows, `ymHermCol_magnetic_half_three_components` groups the magnetic
half of a column entry by the three spatial components at each colour, and
`ymHermCol_magHalf_diagonal` exhibits the diagonal term of a component as its
summand inside that half.

A column entry is one half of a momentum sum plus one half of a magnetic sum
(`ymHermCol_entry_decomposition`). At such a row the momentum sum vanishes, and
the reason deserves separating from the magnetic computation because it uses no
magnetic information at all. The electric part is $`\frac12\sum_m \pi_m^2`$ over the $`24`$ directions
$`\mathrm{ymMomIdx}\,m = A(i,a)`$ — exactly the slots the field strength
occupies, one per space and colour. On a core state a momentum polynomial at
one slot is a two-term ladder operator: `momPoly_hpsi` writes
$`\pi_i\,\psi_\alpha`$ as $`\sqrt{\alpha_i+1}\,\psi_{\alpha+e_i}`$ minus
$`\sqrt{\alpha_i}\,\psi_{\alpha-e_i}`$, up to the fixed factor $`i/2`$. Its
square therefore stays inside that single slot: it moves the exponent at $`i`$
by $`-2`, $`0`$ or $`+2`$ and leaves every other coordinate untouched.
`momPoly_sq_entry_eq_zero_of_two_support` states the consequence with no
ladder algebra left in it. If a row $`m`$ raises two distinct coordinates
$`j \ne k`$, and $`i`$ is any single direction, then the entry of
$`\pi_i^2\psi_\alpha`$ against $`\psi_{\alpha+m}`$ is zero: the row must
raise whichever of $`j, k`$ is not $`i`$, and $`\pi_i^2`$ cannot, so
orthogonality of the product Hermite basis (`inner_hermiteMvLp`) finishes it.
At the quartic row the two raised coordinates are $`A(p,b_0)`$ and
$`A(q,c_0)`$ — distinct for $`p \ne q`$ (`idxA_ne_of_ne`) and each raised by
exactly two (`twoTwoAt_eq_singles`) — so all $`24`$ terms vanish, and so does
the sum (`ymHermCol_momentum_half_eq_zero`). What is left is one half of the
magnetic half (`ymHermCol_entry_eq_half_magnetic`). Notice the scope of the
argument: it is a statement about rows that raise two distinct coordinates, and
it says nothing about the momentum half at a row that raises one coordinate —
which is the shape a square of a single field component produces.

The magnetic half is then cut down the same way, once. A component whose
quartic pair is not the row's pair has a monomial with an exponent on a slot it
never uses, so its coefficient at that row is zero
(`magPoly_sq_entry_eq_zero_of_slot_free`, summed over the off-pair components
in `ymHermCol_magHalf_offPair_eq_zero`); the bookkeeping is `slotDeg`, the
total exponent a monomial carries on one spatial slot, with a single $`X`$
putting $`1`$ on its own slot and the quartic row putting $`2`$ on each of its
two. Only the matching component survives, and there it is the coefficient
times the Hermite weight. Hence the whole column entry is a closed form
(`ymHermCol_entry_quartic`): one half of
$`\sum_a (f_{ab_0c_0} - f_{ac_0b_0})^2`$ times the weight of the row.

*The remaining magnetic gap.* After these two deletions one object is left,
the magnetic half, and it is worth stating exactly how much of it this buys.
Every column entry of `ymHermCol` evaluated anywhere in the corpus has the
quartic row shape $`e^{-1}(e k + 2e_{A(p,b_0)} + 2e_{A(q,c_0)})`$ with
$`p \ne q`$; at that shape the magnetic half is a closed form, while the
rest of the square — the degree-two and degree-three monomials of the sum of a
linear and a quadratic part, and the degree-four monomials other than the row's
— is known only as far as its vanishing at that row. Two specific things are therefore still
open, and neither is a bookkeeping detail:

* *Rows of other shapes.* Rows that raise three coordinates, or raise two by
  different amounts, have no closed form of their magnetic half anywhere in the
  corpus, and the quartic coefficient carries no information about them. The
  gate is a statement about _every_ column, so this is where a single-entry
  computation still stops short of a description of the operator.
* *Symmetric structure constants.* The surviving coefficient is
  $`(f_{ab_0c_0} - f_{ac_0b_0})^2`$, which is $`0`$ when the constants are
  symmetric in their last two colour slots — the abelian case included. There
  the quartic entry is zero, the probe column of the refutation below has
  nothing to say, and the gate is not decided by this mechanism at all.

One family of one-coordinate rows *is* closed, and it is worth separating from
the rows above because it needs no structure constants at all. The linear part
of $`B_{ia}`$ uses only the derivative slots $`\partial_jA_{k,a}`$ and the
quadratic part only the field slots $`A_{j,b}`$, and the two index ranges are
disjoint (`idxA_ne_idxD`). So a monomial of $`B_{ia}`$ is either a single
derivative slot or a field-slot pair (`mem_support_magPoly_elim`), it never
raises a derivative slot twice (`exp_le_one_of_mem_support_magPoly`), and a
monomial of the square that raises one derivative slot twice is exactly the row
`coeff_magPoly_sq_single_two_col` computes. At the row
$`e k + 2e_d`$, $`d = \mathrm{idxD}\,j\,k_0\,a`$, the entry of
$`(B_{ia'})^2`$ is again one monomial times one weight
(`magPoly_sq_entry_single_col`), the coefficient being $`\varepsilon_{ijk}^2`$
for $`a' = a`$ and $`0`$ otherwise; summing the three spatial components of the
colour $`a`$ gives `sum_magPoly_sq_entry_single`, namely $`1`$ (and $`0`$ when
$`j = k_0`$) times $`\sqrt{(\beta_d+1)(\beta_d+2)}`$, while every other colour
contributes nothing (`magPoly_sq_entry_single_ne_col`). Reindexing the `24`
magnetic components as three colours times eight spatial directions
(`sum_fin24_decode`) turns the per-colour sum into the whole magnetic half of
the column entry (`ymHermCol_magHalf_single_slot`), with no complement and no
cancellation. The coefficient is a
pure number, so this row is a lower bound that needs no nonsymmetry of
$`f_{abc}`$ — but it is also the wrong tool for the gate: the row raises a
single coordinate, so the growth $`\sqrt{(\beta_d+1)(\beta_d+2)}`$ of the
entry is matched by the ratio of the row and column weights, and no unbounded
probe comes out of it.

```
#check @BookProof.YangMillsSingleSlotRow.mem_support_magPoly_elim
#check @BookProof.YangMillsSingleSlotRow.exp_le_one_of_mem_support_magPoly
#check @BookProof.YangMillsSingleSlotRow.coeff_magPoly_sq_single_two_col
#check @BookProof.YangMillsSingleSlotRow.magPoly_sq_entry_single_col
#check @BookProof.YangMillsSingleSlotRow.magPoly_sq_entry_single_ne_col
#check @BookProof.YangMillsSingleSlotRow.sum_magPoly_sq_entry_single
#check @BookProof.YangMillsSingleSlotRow.ymHermCol_magHalf_single_slot
#check @BookProof.YangMillsSingleSlotRow.coeff_magPoly_sq_eq_zero_of_degree_ge_five
#check @BookProof.YangMillsSingleSlotRow.ymHermCol_momentum_half_eq_zero_single
#check @BookProof.YangMillsSingleSlotRow.ymHermCol_entry_single_slot
#check @BookProof.YangMillsSingleSlotRow.magQuad_swap
#check @BookProof.YangMillsSingleSlotRow.magPoly_eq_curl_of_symm
#check @BookProof.YangMillsSingleSlotRow.magPoly_eq_magPoly_zero_of_symm
#check @BookProof.YangMillsSingleSlotRow.ymHermCol_eq_ymHermCol_zero_of_symm
#check @BookProof.YangMillsSingleSlotRow.wCommBound_symm_iff_abelian
#check @BookProof.YangMillsAbelianGate.ymHermCol_zero_graded
#check @BookProof.YangMillsAbelianGate.ymW_factor_le
#check @BookProof.YangMillsAbelianGate.wCommBound_ymHermCol_zero
#check @BookProof.YangMillsAbelianGate.wCommBound_of_symm
#check @BookProof.YangMillsAbelianGate.wCommBound_ymHermCol_zero_of_band
#check @BookProof.YangMillsAbelianGate.ymHermCol_zero_row_gate
#check @BookProof.YangMillsAbelianGate.band_num_ymPoly_zero
#check @BookProof.YangMillsAbelianGate.wCommBound_ymHermCol_zero_explicit
```

Those two numerals are the abelian Hamiltonian's band data `M = 7872`,
`C = 99007` and the gate constant `B = 7872·99007·1024`. They are *bounds*, and
the slack is now a single rounding at the very end: each `√2` in the chain is
carried symbolically, so `C` is exactly `(24·2√2 + 24·5832√2)/2 = 70008√2`,
and the one place a numeral appears is `70008√2 ≤ 99007`. A smaller `C` would
need a sharper composition bound than `M₁·C₁·C₂·√((r₁+1)^{m₂})`, not a sharper
rounding.

## The symmetric case is the abelian case

The quadratic part of $`B_{ia}`$ is $`\sum_{jk}\varepsilon_{ijk}
Q_{jk}`$ with $`Q_{jk} = \sum_{bc} f_{abc} A_{jb}A_{kc}`$. If $`f`$ is
symmetric in its last two colour slots then $`Q_{jk} = Q_{kj}`$, and a
symmetric matrix contracted with $`\varepsilon`$ gives zero. So for symmetric
structure constants *the quadratic part of every magnetic component
vanishes*, and the magnetic field is the pure curl
$`\sum_{jk}\varepsilon_{ijk}\partial_j A_{k,a}`$ — literally the abelian field
with $`f_{abc} = 0`$. Every coefficient of the magnetic half that depends on
$`f_{abc}`$ is therefore zero, at every degree: the degree-three row, whose
mixed term is $`2\varepsilon_{ijk}\varepsilon_{ipq}(f_{abc} - f_{acb})`$, is not
a surviving probe after all, and neither is any other.

Consequently the gate splits in two, and neither half is a magnetic gap. For
asymmetric constants it is false, refuted on the quartic row. For symmetric
constants it *is* the abelian gate: the polynomial Hamiltonians coincide
(`ymPoly_eq_zero_of_symm`), so the Hermite matrices do
(`ymHermCol_eq_ymHermCol_zero_of_symm`), and the two gates are equivalent
(`wCommBound_symm_iff_abelian`). And that gate is true, by a sharper count
than the quartic row allows: the abelian magnetic field is a pure curl, so each
magnetic factor is a band operator of order one rather than two, and the entry
bound is `C(deg + 1)` (`ymHermCol_zero_graded`) instead of `C(deg + 1)²`; at a
degree distance of at most two the weight ratio is at most
`1024/(deg + 1)` (`ymW_factor_le`); and a row carries boundedly many entries, so
the row sum is bounded (`wCommBound_ymHermCol_zero`). With the column identity
the symmetric case follows (`wCommBound_of_symm`). The constant is not a black
box: `wCommBound_ymHermCol_zero_of_band` gives it as `M·1024·C` in the band data,
and with the sharpened entry bound the *row* gate of the abelian column improves
from `49·M·C` to `M·C` (`ymHermCol_zero_row_gate`) — the column gate keeps the
`49`, which is the reversed weight ratio. The band data itself can be reduced to
numbers: replaying the band calculus with `Band` instead of the existential
`IsBandR` gives `M = 7872`, `C = 99007` (`band_num_ymPoly_zero`), so the gate
holds with `B = 798088298496` (`wCommBound_ymHermCol_zero_explicit`). The chain
is replayed one combinator at a time, and the `√2`s are not rounded where they
appear: the momentum square costs `2√2`, the magnetic square `18·18·18·√2 =
5832√2`, so after the two sums over the `24` field coordinates and the outer
`1/2` the constant is exactly `(48√2 + 139968√2)/2 = 70008√2 = 99006.2…`, and
the single rounding is `70008√2 ≤ 99007`. Rounding the magnetic step to the
integer `8248` — the smallest that works there, since `5832√2 = 8247.69…` — and
then summing loses `7.4` in `C` before the outer half; carrying the symbol is
what moves `C` below the old `99012`. These are bounds, not optima: a smaller
`C` would need a sharper composition bound than `Band.compGen`'s.

The last check is the ceiling: every monomial of $`(B_{ia})^2`$ has total
degree at most `4`, so a row more than four degrees above the column carries no
coefficient at all. The magnetic half cannot see a degree-six row, and the
lowest degree at which a coefficient depends on $`f_{abc}`$ in a way that
survives symmetric structure constants is three, from the mixed
linear-times-quadratic term.

The weighted commutator the gate asks about — where this entry enters with the
difference of the row and column weights — is settled below for structure
constants that are _not_ symmetric in their last two colour slots: for those it
fails, and the failure is driven by the very entry just computed. For symmetric
constants the gate is a different problem than it looks, because of the next
theorem: the quadratic part of the magnetic field disappears.

On a component's *own* quartic row the same computation reads as a diagonal
entry. Take $`(p,q)` to be the component's own pair, the one `magPair` names;
then `ymHermCol_entry_at_magPair_row` states the entry at that row
as half the magnetic half, and `ymHermCol_entry_quartic` turns it into the
closed form: exactly one half of
$`\sum_a (f_{ab_0c_0} - f_{ac_0b_0})^2`$ times
$`\sqrt{(\beta_{j_i}+1)(\beta_{j_i}+2)}\sqrt{(\beta_{k_i}+1)(\beta_{k_i}+2)}`$,
with no remainder and no estimate. Inside the half,
`ymHermCol_magHalf_diagonal` is the same statement with the complement
written out — the component's exact term, then the other colours
(`Finset.univ.erase a`) and the other spatial components
(`Finset.univ.erase i`) — and `ymHermCol_three_diagonal` sums the three
components' diagonal terms at the column $`e k`.

Since the entry is exact, the gate itself can be decided. Take the probe
column $`k_m = e^{-1}(m\,e_{A(0,b_0)} + m\,e_{A(1,c_0)})`$, whose quartic row
$`e^{-1}(e(k_m) + 2e_{A(0,b_0)} + 2e_{A(1,c_0)})`$ is four degrees higher.
`ymHermCol_entry_probe` evaluates the entry there: exactly one half of
$`\sum_a (f_{ab_0c_0} - f_{ac_0b_0})^2`$ times $`(m+1)(m+2)`$, so
`probe_entry_norm_ge` bounds its norm below by $`c(m+1)^2/2`$ with
$`c = (f_{ab_0c_0} - f_{ac_0b_0})^2`$. The weight factor at that pair of
indices (`probe_weight_factor`) is a ratio of fourth powers of $`2m+1`$ and
$`2m+5`$, which decays only like $`1/m`$ (`probe_weight_factor_ge`), so the
weighted entry grows like $`m`$: `exists_probe_entry_gt` finds, for every
$`B`$, a single entry that exceeds it, and `not_wCommBound_ymHermCol` concludes
$`\neg\,\mathrm{WCommBound}\,(\mathrm{ymW}\,e)\,(\mathrm{ymHermCol}\,e\,f)\,B`$
whenever some $`f_{abc} \ne f_{acb}`$. The row and column gates are not
affected (`ymHermCol_row_col_gates`): it is the doubly weighted commutator that
a quadratic degree weight cannot support, and every theorem that consumes it is
vacuous on asymmetric structure constants. For structure constants symmetric in
the last two slots this argument gives no obstruction — there the gate is not
open but *proved*, which is the subject of the next section.

```
#check @BookProof.YangMillsQuarticGate.ymHermCol_entry_probe
#check @BookProof.YangMillsQuarticGate.probe_entry_norm_ge
#check @BookProof.YangMillsQuarticGate.probe_weight_factor
#check @BookProof.YangMillsQuarticGate.probe_weight_factor_ge
#check @BookProof.YangMillsQuarticGate.exists_probe_entry_gt
#check @BookProof.YangMillsQuarticGate.not_wCommBound_ymHermCol
#check @BookProof.HermiteQuartic.quartic_hermite_entry
#check @BookProof.FockWeightedGateSharpness.not_wCommBound_quartic
#check @BookProof.YangMillsQuartic.coeff_magPoly_sq_one
#check @BookProof.YangMillsQuartic.coeff_magPoly_sq_zero
#check @BookProof.YangMillsQuartic.coeff_magPoly_sq_two
#check @BookProof.YangMillsQuartic.exists_quartic_coeff
#check @BookProof.YangMillsQuarticEntry.ymHermCol_entry_eq_half_magnetic
#check @BookProof.YangMillsQuarticEntry.magPoly_sq_entry_eq_zero_of_slot_free
#check @BookProof.YangMillsQuarticEntry.ymHermCol_entry_quartic
#check @BookProof.HermiteMvMatrixElement.inner_mulOp_hermiteMv_eq_sum
#check @BookProof.YangMillsQuarticEntry.magPoly_sq_entry_eq_coeff_mul_weight_add_rest
#check @BookProof.YangMillsQuarticEntry.magPoly_sq_entry_eq_coeff_mul_weight
#check @BookProof.YangMillsQuarticEntry.magPoly_sq_entry_three
#check @BookProof.YangMillsQuarticEntry.ymEnum_quartic_row
#check @BookProof.YangMillsQuarticEntry.ymHermCol_quartic_summand
#check @BookProof.YangMillsQuarticEntry.ymHermCol_magnetic_half_three_components
#check @BookProof.YangMillsQuarticEntry.ymHermCol_entry_at_magPair_row
#check @BookProof.YangMillsQuarticEntry.ymHermCol_magHalf_entry_quartic
#check @BookProof.YangMillsQuarticEntry.ymHermCol_magHalf_diagonal
#check @BookProof.YangMillsNonAbelianEsa.ym_h_esa
#check @BookProof.YangMillsNonAbelianEsa.ym_dGamma_esa
```

All of these matrices describe the inner $`h`. Its kinetic and complete
nonabelian magnetic square, including the cubic cross and quartic terms,
are formed before $`H=d\Gamma(h)` is constructed. A failed weighted gate
would rule out that estimate; it would establish neither failure of ESA nor
absence of a gap for the physical operator.

## The gate closes in both directions, and what that settles

The two halves now meet. For structure constants symmetric in the last two
colour slots the gate is a theorem — with the numeral just quoted — so the whole
chain becomes unconditional: the `coreBasis` matrix of the Hamiltonian is related
to the Hermite one by the diagonal phase `1` (`ymCoreCol_eq_phase` with
`bridgePhases_one`), and the phase changes neither the gates nor their constants
(`WCommBound.phase`). Hence `wCommBound_ymCoreCol_of_symm` states the gate in the
coordinates the finite-mode theorems use, and
`ymCoreCol_essentiallySelfAdjointOn_core_of_symm` states essential
self-adjointness on the finite-occupation core with no hypothesis at all; the
Hermite-coordinate version is `ymHermCol_essentiallySelfAdjointOn_core_of_symm`.
Nothing in those statements is conditional, and no new estimate enters: the
transport was already proved, only the hypothesis is gone.

For asymmetric structure constants the gate is refuted, so this route stops
there by theorem rather than by omission. That is a boundary of the *weighted
row-sum method with weight* $`(\deg+1)^2`$, not of the Yang–Mills operator: the
physical non-abelian one-particle Hamiltonian is already essentially
self-adjoint for *arbitrary* real structure constants by a different argument,
`ym_h_esa` and its second quantization `ym_dGamma_esa`, which write
$`2H+1 = -\Delta_S + W`$ with $`W = \sum_{i,a} B_{ia}^2 + 1`$ of total degree at
most four and apply the Kato-type criterion on the Gauss–polynomial core. The
two routes differ in the core they use — the polynomial (Gauss) core there, the
finite-occupation core over `coreBasis` here — and it is the comparison of those
cores, not the gate, that the asymmetric case would still need. The corpus
records that as the decision for this track: the weighted-gate chain is closed
at symmetric constants and is not a route to the asymmetric physical case, so no
proof work is queued against it.

```
#check @BookProof.YangMillsAbelianGate.ymCoreCol_eq_zero_of_symm
#check @BookProof.YangMillsAbelianGate.wCommBound_ymCoreCol_zero
#check @BookProof.YangMillsAbelianGate.wCommBound_ymCoreCol_of_symm
#check @BookProof.YangMillsAbelianGate.ymHermCol_essentiallySelfAdjointOn_core_of_symm
#check @BookProof.YangMillsAbelianGate.ymCoreCol_essentiallySelfAdjointOn_core_of_symm
#check @BookProof.YangMillsNonAbelianEsa.ym_h_esa
#check @BookProof.YangMillsNonAbelianEsa.ym_dGamma_esa
```

# The Problem

:::paragraph
The manuscript observes that Quantum Yang–Mills theory, Classical Statistical
Field Theory (for Hamiltonians non-polynomial in the fields) and Quantum Gravity
all suffer from severe mathematical inconsistencies. Its proposal is to define a
class of statistical field theories where the probability distribution of the
infinite-dimensional phase-space is defined by a wave-function in a Fock space,
allowing non-polynomial Hamiltonians; and to define gauge symmetries through
algebraic ideals. The verified content here is the algebraic core of that
programme: the structure constants and Jacobi identity of $`SU(3)`, the field
strength and Bianchi identity, the Weyl/CCR quantization relations that arise
from time-evolution, the nilpotent BRST charge, and the positive-definite
Weyl-gauge Hamiltonian.
:::

# The Structure Constants of SU(3)

:::paragraph
Non-abelian gauge theory is controlled by the structure constants $`f_{abc}` of
the gauge group. For unitary generators $`T_a` with $`\operatorname{tr}(T_a T_b) =
\tfrac12\delta_{ab}` and $`[T_a,T_b] = if_{abc} T_c`, the structure constants are
*totally antisymmetric* and satisfy the *Jacobi identity* — the algebraic
conditions that make the Lie algebra of $`SU(3)` consistent:
:::

```
#check @BookProof.YangMillsSU3.TraceOrthonormal
#check @BookProof.YangMillsSU3.ClosesWithStructureConstants
#check @BookProof.YangMillsSU3.structureConstant_formula
#check @BookProof.YangMillsSU3.structureConstant_totally_antisymmetric
#check @BookProof.YangMillsSU3.structureConstant_jacobi
```

:::paragraph
Concretely, the Gell-Mann matrices $`\lambda^a` are hermitian, traceless and
$`\operatorname{tr}(\lambda^a\lambda^b) = 2\delta_{ab}`, and the generators
$`T_a = \tfrac12\lambda^a` realize the abstract orthonormal structure:
:::

```
#check @BookProof.ChapterGellMann.gellMann_isHermitian
#check @BookProof.ChapterGellMann.gellMann_trace_orthonormal
#check @BookProof.ChapterGellMann.su3gen_traceOrthonormal
```

# The Field Strength and the Bianchi Identity

:::paragraph
The covariant derivative $`D_j = \partial_j + a_j` and the field strength
$`F_{jk} = \{D_j, D_k\}` satisfy the key identity: the commutator of two
covariant derivatives is multiplication by the field strength, and the field
strength is antisymmetric. The Bianchi identity $`\varepsilon_{ijk}[D_i,[D_j,D_k]] = 0`
is the cyclic Jacobi identity for double commutators:
:::

```
#check @BookProof.YangMillsFieldStrength.nonabelian_fieldStrength
#check @BookProof.YangMillsFieldStrength.fieldStrengthMul_antisymm
#check @BookProof.YangMillsBianchi.bianchi
#check @BookProof.YangMillsBianchi.bianchi_fieldStrength
```

:::paragraph
Specializing to the book's connection $`a_j = -igA_j` recovers the physical
field-strength combination $`F^book_{jk} = (\partial_j A_k - \partial_k A_j) -
ig[A_j,A_k]`:
:::

```
#check @BookProof.YangMillsFieldStrength.Fbook
#check @BookProof.YangMillsFieldStrength.commutator_eq_coupling
```

# Quantization Arises from Time-Evolution: the Weyl Relations

:::paragraph
The manuscript's central slogan is that quantization comes from *time-evolution*
rather than being imposed. The verified content is the finite Heisenberg/Weyl
algebra: position $`X`, momentum $`Y` and central $`Z` obey the CCR
$`[X,Y] = Z`, $`Z` is central with $`Z^2 = 0`, and the Weyl relation
$`e^{aX}e^{bY} = e^{aX + bY + (ab/2)Z}` encodes the exponentiated commutation:
:::

```
#check @BookProof.QuantizationWeyl.comm_XY
#check @BookProof.QuantizationWeyl.Zgen_central
#check @BookProof.QuantizationWeyl.Heis_mul
#check @BookProof.QuantizationWeyl.weyl
#check @BookProof.QuantizationWeyl.weyl_shift
```

:::paragraph
The conjugation identity $`e^{aX}e^{bY}e^{-aX} = e^{bY + abZ}` is the
quantization-by-time-evolution statement: acting by a momentum translation shifts
the position coordinate by the commutator.
:::

# The Nilpotent BRST Charge

:::paragraph
Gauge symmetries are defined through algebraic ideals, and the physical
(gauge-invariant) algebra is the BRST cohomology — which is well-defined because
the BRST charge is nilpotent, $`\Omega^2 = 0`. The cubic ghost part
$`Q = \sum_{a,b,e} f_{abe}(\chi_a\chi_b\beta_e)` of the charge squares to zero,
given the canonical anticommutation relations and the Jacobi identity for the
structure constants:
:::

```
#check @BookProof.BRSTNilpotent.GhostCAR
#check @BookProof.BRSTNilpotent.Q
#check @BookProof.BRSTNilpotent.brst_charge_nilpotent
```

:::paragraph
At the level of the single fermionic ghost factor, the operators $`\psi, \psi^\dagger`
satisfy $`\{\psi,\psi^\dagger\} = 1`, $`\psi^2 = 0`, and the abstract nilpotency
$`(b\cdot f)^2 = 0` for a commuting $`b` and square-zero $`f`:
:::

```
#check @BookProof.GhostField.car
#check @BookProof.GhostField.psi_sq
#check @BookProof.GhostField.brst_charge_nilpotent
```

:::paragraph
The super-bracket $`\{a,b\} = ab - (-1)^{pq}ba` with Koszul sign makes the
graded algebra a Lie superalgebra, satisfying the graded Jacobi identity — the
algebraic skeleton of the fermionic ghost structure:
:::

```
#check @BookProof.ChapterSuperBracket.sbracket
#check @BookProof.ChapterSuperBracket.super_jacobi
#check @BookProof.ChapterSuperBracket.commutator_jacobi
```

# The Weyl-Gauge Hamiltonian Is Positive

:::paragraph
The new gap-proof layer makes the logical order precise. `ChapterRitzCertificate.lean` turns a finite Ritz value and residual into a spectral band using Temple's inequality, but only with a separation hypothesis. `ChapterTempleSeparationNecessary.lean` proves that this hypothesis cannot be removed: Rayleigh data and residuals alone do not control an unseen lower eigenvalue. `ChapterBandEnclosure.lean` and `ChapterFockOneParticleGap.lean` then state the conditional bridge from compatible finite bands to the one-particle edge.
:::

:::paragraph
For the mass-gap route, distinguish the real one-particle Hamiltonian from its finite
certificate and from the outer-particle Fock lift. The positivity below is the input for
applying the Friedrichs/Hashimoto construction to the specified one-particle operator;
it is not, by itself, a statement that a finite numerical gap has already transferred to
the full Hamiltonian.
:::

:::paragraph
In the Weyl gauge the Yang–Mills Hamiltonian density is
$`H_W = \tfrac12\sum_i \pi_i^2 + \tfrac12\sum_a B_a^2` — a sum of squares of
self-adjoint operators — hence a *positive* operator: every expectation value is
non-negative. This is the fact the manuscript invokes for the mass-gap discussion:
:::

```
#check @BookProof.WeylHamiltonian.weylHamiltonian
#check @BookProof.WeylHamiltonian.weylHamiltonian_isPositive
#check @BookProof.WeylHamiltonian.weylHamiltonian_expectation_nonneg
#check @BookProof.WeylHamiltonian.weylHamiltonian_isSelfAdjoint
```

# The Weyl-Gauge Quadratic Form and the Friedrichs Route

:::paragraph
`BookProof/Toolbox/ChapterFriedrichsFormGap.lean` supplies the form-theoretic part of this route. The claim is that a semibounded symmetric quadratic form determines a positive Friedrichs extension and that the finite form restrictions preserve the variational information needed for a gap. The proof uses closability, form-domain inclusion, and the variational characterization; it does not identify a continuum gap without a separate convergence theorem.
:::

:::paragraph
**Manuscript provenance — why the Hamiltonian may be taken quadratic in the ladders.**  The
manuscript fixes this shape and justifies the passage to the outer level by a recursive
construction: *“Since the second-quantization procedure can be applied recursively … in case the
Hamiltonian acting in the Fock-space is not quadratic in the creation/annihilation operators, then
we can consider instead a new Fock-space where the base Hilbert space is the original Fock-space.
The new Hamiltonian is quadratic in the creation/annihilation operators.”*  It writes each sector's
Hamiltonian as a one-particle operator enclosed between creation and annihilation,
$`H = \int d^3\vec x\, a^\dagger(\vec x)\, H(\vec x)\, a(\vec x)` — its Navier–Stokes instance is
$`H(\vec x) = \pi^i(u_j u_{i,j} - \nu u_{i,jj}) + (h.c.)`, and the Yang–Mills instance is the same
envelope with the one-particle Weyl Hamiltonian $`\tfrac12\sum_i\pi_i^2 + \tfrac12\sum_a B_a^2` on the
Gauss–polynomial core of $`L^2(\mathbb{R}^{99})`.  One point of scope, because
the phrase "spatial derivative of a field" occurs in more than one sector: the
passage to a momentum-space **convolution** is the device of the Navier–Stokes
and quantum-gravity routes, where a *product* of fields carrying a spatial
derivative has to be written without a differential operator
(`BookProof.NsAdvectionConvolution`, and the QG elimination chapters
`ChapterQgFourierElimination` / `ChapterQgFullEliminated`). Yang–Mills needs no
such device: in the Weyl-gauge field space of this chapter the coordinates
$`A_{j,a}` and the momenta $`\pi` — together with the magnetic field $`B`, which
is a polynomial in them — are already the independent variables, so no product of
fields with a spatial derivative ever has to be reinterpreted. Nothing is gauge
*fixed* by the convolution in the other two sectors either; it is a change of
description, not a constraint.
:::

:::paragraph
The final operator is $`d\Gamma(h)` with the full magnetic square retained
inside $`h`. Its outer vacuum has energy zero. Positivity of $`h` makes it a
ground state, but the mass-gap lift needs a strictly positive absolute bound
$`h\ge mI` on the entire inner space. Semiboundedness alone does not provide
that bound. A specified shift $`h+cI` changes the outer operator by
$`c\mathcal N_{\rm out}`; a positive gap created this way belongs to that
shifted model. It is not a harmless choice of the full theory's energy origin.
An inner difference $`E_1-E_0` or reflection-sector difference is a diagnostic
until an absolute-edge and full-sector identification has been proved.
:::


:::paragraph
Positivity of the Weyl-gauge Hamiltonian is the hypothesis of the *Friedrichs
extension theorem*: a densely defined symmetric operator that is bounded below has
a canonical positive self-adjoint extension. For the unbounded (densely defined)
version the sum-of-squares structure survives: on a domain left invariant by the
electric and magnetic field operators, $`H = \tfrac12\sum_i\pi_i^2 +
\tfrac12\sum_a B_a^2` is symmetric and its quadratic form is
$`q(x) = \tfrac12\sum_i\|\pi_i x\|^2 + \tfrac12\sum_a\|B_a x\|^2 \ge 0`:
:::

```
#check @BookProof.YangMillsFriedrichs.weylOpDom
#check @BookProof.YangMillsFriedrichs.weylOpDom_symmetricOn
#check @BookProof.YangMillsFriedrichs.weylOpDom_quadForm
#check @BookProof.YangMillsFriedrichs.weylOpDom_quadForm_nonneg
```

:::paragraph
The analytic heart of the Friedrichs construction is that the form
$`\langle x,y\rangle_H = \langle x,y\rangle + \langle x, Hy\rangle` is a genuine
inner product dominating the ambient norm, and that it is *closable*: a sequence
that is Cauchy in the form norm and tends to $`0` in the ambient space has form
norm tending to $`0`, so the closed form — and with it the extension — is well
defined. This is proved here in general and applied to the Weyl-gauge form:
:::

```
#check @BookProof.YangMillsFriedrichs.formInner
#check @BookProof.YangMillsFriedrichs.formNormSq_ge_normSq
#check @BookProof.YangMillsFriedrichs.re_formInner_sq_le
#check @BookProof.YangMillsFriedrichs.form_closable
#check @BookProof.YangMillsFriedrichs.weylForm_closable
```

:::paragraph
The Friedrichs theorem itself was first carried as a *named hypothesis*
(Friedrichs 1934; Reed–Simon Thm X.23), never as an axiom, and shown to be
satisfiable; the conclusion for the Weyl-gauge Hamiltonian was conditional on it.
That hypothesis is now *discharged outright* — see the section "The Friedrichs
Extension Without a Boundedness Hypothesis" below — so the statements in this
block are the conditional forms that the unconditional theorem supersedes. Nothing is claimed
about the continuum Yang–Mills operator, and the mass gap remains out of scope.
The Hashimoto/SIRK order-$`n` approximations supply the proved supporting facts —
the best-approximation error is antitone in the order and, for a cyclic seed,
tends to $`0` — while the identification of the limit with the Friedrichs
extension is recorded as a conjecture, not a theorem:
:::

```
#check @BookProof.YangMillsFriedrichs.IsPositiveSelfAdjointExtension
#check @BookProof.YangMillsFriedrichs.friedrichs_extension_of_semibounded
#check @BookProof.YangMillsFriedrichs.friedrichs_hypothesis_satisfiable
#check @BookProof.YangMillsFriedrichs.weyl_friedrichs_extension
#check @BookProof.YangMillsFriedrichs.weylKrylov_bestApprox_antitone
#check @BookProof.YangMillsFriedrichs.weylKrylov_bestApprox_tendsto_zero
```

:::paragraph
In the *bounded* regime the named hypothesis is no longer needed: the positive
self-adjoint extension is constructed outright as the continuous extension of the
operator from its dense domain, and the construction applies to genuinely proper
dense domains (in $`\ell^2(\mathbb{N})` the span of the canonical basis is dense
but misses every vector of infinite support):
:::

```
#check @BookProof.YangMillsFriedrichsLimit.friedrichs_of_bounded
#check @BookProof.YangMillsFriedrichsLimit.friedrichs_bounded_proper_domain_example
```

:::paragraph
In the same regime the Hashimoto/SIRK limit becomes an operator limit: the
order-$`n` compressions $`P_n A P_n` converge strongly to $`A` for any cyclic
seed, and no other bounded operator agrees with the limit on the Krylov flag, so
the infinite Hashimoto limit recovers exactly the positive self-adjoint extension
of the Weyl-gauge Hamiltonian. The unbounded continuum case remains open:
:::

```
#check @BookProof.YangMillsFriedrichsLimit.sirk_compression_tendsto
#check @BookProof.YangMillsFriedrichsLimit.sirk_limit_unique
#check @BookProof.YangMillsFriedrichsLimit.sirk_limit_eq_positive_selfadjoint_extension
#check @BookProof.YangMillsFriedrichsLimit.weyl_friedrichs_bounded
```

:::paragraph
The same analysis can be run in the *Hermite (oscillator) basis* rather than
along a Krylov flag, and there it takes its classical Rayleigh–Ritz shape.
Truncating to the span of the first $`m` basis vectors replaces the Hamiltonian
by its compression $`P_m H P_m`, and on that subspace the compression carries
exactly the energy form of $`H`; the resulting Ritz values are antitone in $`m`
and converge to the infimum of the energy form over the whole finite-mode
domain. Neither statement needs a boundedness hypothesis:
:::

```
#check @BookProof.HermiteGalerkin.inner_galerkinCompression
#check @BookProof.HermiteGalerkin.ritzInf_antitone
#check @BookProof.HermiteGalerkin.ritzInf_tendsto_domainInf
#check @BookProof.HermiteGalerkin.ritzInf_extension_le
#check @BookProof.HermiteGalerkin.exists_mem_galerkinSpan
#check @BookProof.HermiteGalerkin.galerkinProj_tendsto
```

:::paragraph
In the bounded regime the truncations converge in the strong *resolvent* sense —
$`(P_m A P_m - z)^{-1} \to (A - z)^{-1}` strongly at every non-real $`z` — and the
positive self-adjoint extension the algorithm converges to is the only one there
is, so no boundary condition has to be supplied to the algorithm. The finite-mode
domain is a proper dense subspace, so this is not the degenerate case of an
operator already defined everywhere. As everywhere above, the unbounded case is
not claimed:
:::

```
#check @BookProof.HermiteGalerkin.resolvent_tendsto_of_strong_tendsto
#check @BookProof.HermiteGalerkin.galerkinResolvent_tendsto
#check @BookProof.HermiteGalerkin.positive_selfadjoint_extension_unique
#check @BookProof.HermiteGalerkin.hermiteGalerkin_selects_friedrichs
#check @BookProof.HermiteGalerkin.finiteModeDomain_ne_top
```

# The Friedrichs Extension Without a Boundedness Hypothesis

:::paragraph
The two constructions above build the positive self-adjoint extension only in the
*bounded* regime. The general theorem needs no boundedness at all, and it is
proved here. The domain is retyped with the form inner product
$`\langle x,y\rangle_1 = \langle x,y\rangle + \langle x, Hy\rangle`; symmetry makes
it Hermitian and positivity makes it positive definite, so the domain becomes an
inner product space whose completion is a Hilbert space. Its inclusion into the
ambient space is norm-decreasing, so it extends continuously, and the key identity
$`\langle x, k\rangle_1 = \langle x + Hx, \iota k\rangle` — closability of the form
in disguise — shows that extension is *injective*: the form completion adds no
ghost vectors.
:::

```
#check @BookProof.FriedrichsExtension.PosSymOp
#check @BookProof.FriedrichsExtension.FormDom.norm_toAmbient_le
#check @BookProof.FriedrichsExtension.FormDom.inner_coe_eq
#check @BookProof.FriedrichsExtension.FormDom.formExt_injective
```

:::paragraph
Riesz representation in the form space then produces the resolvent
$`S = (H+1)^{-1}` as a bounded, injective, positive, self-adjoint operator of norm
at most one which sends $`x + Hx` back to $`x`, and the project's own
shift-invert converse turns $`S` into the extension $`A = S^{-1} - 1`. The result
is the Friedrichs extension theorem as a *theorem*: every densely defined,
symmetric, positive operator on a complex Hilbert space has a positive
self-adjoint extension — in particular the Weyl-gauge Yang–Mills Hamiltonian, with
no boundedness of the electric or magnetic field operators assumed:
:::

```
#check @BookProof.FriedrichsExtension.FormDom.friedrichsResolvent
#check @BookProof.FriedrichsExtension.FormDom.friedrichsResolvent_shift
#check @BookProof.FriedrichsExtension.friedrichs_extension_exists_of_complete_explicit
#check @BookProof.FriedrichsExtension.friedrichs_hypothesis_holds_of_complete_explicit
#check @BookProof.FriedrichsExtension.weyl_friedrichs_extension_of_complete_explicit
#check @BookProof.FriedrichsExtension.friedrichs_extension_semibounded_of_complete_explicit
```

:::paragraph
The last statement is the classical form of the theorem: symmetry plus a lower
bound $`\langle x, Hx\rangle \ge -c\|x\|^2` — positivity is not needed — gives a
self-adjoint extension with the same lower bound, by the shift $`H \mapsto H + c`.
:::

:::paragraph
Combining the construction with the shift-invert theory closes the loop for the
unbounded case: in the occupation-number (Hermite) realization the extension
*exists*, its shift-invert $`R = (A+\gamma)^{-1}` is bounded and self-adjoint, the
Galerkin truncations of $`R` converge to it strongly and in the resolvent sense,
and $`R` determines $`A` — so the infinite Hashimoto/SIRK limit selects exactly
the constructed extension. The construction is not vacuous: it applies to the
genuinely unbounded diagonal operator $`A e_n = n e_n` on $`\ell^2(\mathbb{N})`.
What stays outside is, as always, the mass gap:
:::

```
#check @BookProof.FriedrichsExtension.friedrichs_hashimoto_selects
#check @BookProof.FriedrichsExtension.weyl_hashimoto_selects_friedrichs
#check @BookProof.FriedrichsExtension.unbounded_friedrichs_example
```

# The Field-Space Realization on the Product Hermite Core

:::paragraph
The perturbative boundary is now explicit — and largely closed — in the unbounded-perturbation ladder. `ChapterFockFieldPerturbation.lean` (now `sorry`-free) develops the field-level form estimates for the *linear* unbounded coupling $`\Phi(f) = a^\dagger(f) + a(f)` and proves the surviving gap `(μ − 2‖f‖)‖u‖²`. `ChapterFockPairPerturbation.lean` extends this to the *quadratic*, pair-creating operator $`P(f,g) = a^\dagger(f)a^\dagger(g) + a(g)a(f)` — the unbounded form estimate that the abstract bounded theorem could not supply — leaving the gap `(μ − 2√2‖f‖‖g‖)‖u‖²`. `ChapterFockInteractionStability.lean` records the quantitative degradation of a positive edge under a relative form bound, and `ChapterFockCubicUnbounded.lean` proves the boundary of the whole route: a bare cubic term admits no relative form bound, so `dΓ(N) + λC` is unbounded below at every coupling strength, and only the quartic term (bounded below) restores a lower bound. `ChapterFockCubicQuarticStability.lean` then converts that boundary result into a stability theorem on all finite states: the cubic–quartic pair `λC_k + Q_k` is jointly bounded below by `−(2λ² + (2λ² + ½ − μ)²/2)‖u‖²` against the free form — one copy of the free form pays for every mode of a finite set, the constant growing linearly in its cardinality. The picture is exact: degree one and degree two keep the gap; degree three alone destroys it; degree three *with* degree four is semibounded (stable, though not gapped).
:::

:::paragraph
The statements above are formulated for abstract electric and magnetic operators
on the finite-mode domain of an orthonormal basis. The field-space realization
makes them concrete on $`L^2(\mathbb{R}^{99})`, the configuration space with
$`99 = 3 + 24 + 72` coordinates: three spatial coordinates, the $`24 = 3\times 8`
gauge fields $`A_{j,a}` and the $`72 = 3\times3\times8` independent derivative
coordinates $`\partial_j A_{k,a}`. The core is the span of the *product Hermite
functions* — equivalently, of all $`p(x)\,e^{-\|x\|^2/4}` with $`p` a polynomial,
since the products $`\prod_i He_{\alpha_i}(x_i)` of probabilists' Hermite
polynomials span the whole polynomial ring. The map
$`p \mapsto p\,e^{-\|x\|^2/4}` is injective, the core is dense, and Gram–Schmidt
turns the enumerated monomials into an orthonormal basis whose finite-mode domain
is exactly the core:
:::

```
#check @BookProof.HermiteProductCore.pgMap_injective
#check @BookProof.HermiteProductCore.polyGaussCore_dense
#check @BookProof.HermiteProductCore.gaussInt_pderiv
#check @BookProof.HermiteProductCore.hermiteMv
#check @BookProof.HermiteProductCore.polyGaussCore_eq_hermiteSpan
#check @BookProof.HermiteProductCore.coreBasis
#check @BookProof.HermiteProductCore.span_range_coreBasis
```

:::paragraph
The core is built from Hermite material, and the companion chapter
`BookProof/Toolbox/ChapterHermiteFunctions.lean` (namespace `BookProof.HermiteCore`)
supplies that material from scratch: the probabilists' Hermite polynomials
`hermiteR` with their ODE (`hermiteR_ode`) and integration-by-parts identity
(`gint_ibp`), the normalized Hermite functions `hermiteLp`, their orthonormality
`orthonormal_hermiteLp`, their density `hermiteLp_span_dense` — assembled into
the Hilbert basis `hermiteBasis` — and the eigen-relation
`hermiteFun_oscillator`: the functions $`H_n e^{-x^2/4}` are exactly the
eigenfunctions of the harmonic oscillator $`-\partial^2 + x^2/4`, which is the
comparison operator the QYM Faris–Lavine route runs on. The completeness of the
basis is proved internally, by a moment/Fourier argument, so the Gauss-polynomial
core above is anchored in a basis that does not presuppose the spectral theory it
is used to establish.
:::

```
#check @BookProof.HermiteCore.hermiteR
#check @BookProof.HermiteCore.hermiteR_ode
#check @BookProof.HermiteCore.gint_ibp
#check @BookProof.HermiteCore.orthonormal_hermiteLp
#check @BookProof.HermiteCore.hermiteLp_span_dense
#check @BookProof.HermiteCore.hermiteBasis
#check @BookProof.HermiteCore.hermiteFun_oscillator
```

:::paragraph
On that core the fields act as genuine operators: multiplication by the
coordinate $`A_{j,a}`, the momentum $`\pi = -i\,\partial/\partial A` (symmetric
by Gaussian integration by parts), and the magnetic field
$`B_{ia} = \varepsilon_{ijk}(\partial_j A_{k,a} + f_{abc}A_{j,b}A_{k,c})`, which
is multiplication by a polynomial with *real* coefficients and hence symmetric.
The coordinate and momentum operators do not commute — $`[A_j, \pi_j] = i` — so
products of them are Weyl ordered as $`\tfrac12(PQ+QP)`, and the Weyl-ordered
product of two symmetric operators is symmetric:
:::

```
#check @BookProof.YangMillsHermite.mulOp_polySym
#check @BookProof.YangMillsHermite.momOp_polySym
#check @BookProof.YangMillsHermite.commutator_coord_mom
#check @BookProof.YangMillsHermite.weylProd_polySym
#check @BookProof.YangMillsHermite.magPoly
#check @BookProof.YangMillsHermite.realCoeff_magPoly
```

:::paragraph
The Hamiltonian is taken in the *positive* sum-of-squares convention
$`H_1 = \tfrac12\sum \pi^2 + \tfrac12\sum B^2` (the manuscript writes
$`-\tfrac12\pi\pi - \tfrac12 BB`; the positive sign is the one bounded below, to
which the Friedrichs machinery applies). It is well defined, symmetric and
positive on the core, its quadratic form is a sum of squares, and therefore the
Friedrichs extension theorem and the Hashimoto/SIRK selection theorem apply to
the concrete field-space operator:
:::

```
#check @BookProof.YangMillsHermite.ymHamiltonian
#check @BookProof.YangMillsHermite.ymHamiltonian_quadForm
#check @BookProof.YangMillsHermite.ymHamiltonian_symmetricOn
#check @BookProof.YangMillsHermite.ymHamiltonian_quadForm_nonneg
#check @BookProof.YangMillsHermite.ym_hermite_friedrichs_extension
#check @BookProof.YangMillsHermite.ym_hermite_hashimoto_selects
```

:::paragraph
Finally the one-particle Hamiltonian is *enclosed and second quantized* on the
outer finite-occupation states over the inner core. This is the final-Hamiltonian
convention for QYM, QED, QG, and NS: retain the complete inner `h` (including
inner pair terms), and write the outer operator with creation on the left and
annihilation on the right. The Fock space is $`\ell^2` over the
configurations $`\mathbb{N} \to_0 \mathbb{N}` (occupation numbers, finitely many
modes excited); the ladder operators satisfy $`[a_j, a_j^\dagger] = 1` and the
adjoint pairing $`\langle a_j^\dagger u, v\rangle = \langle u, a_j v\rangle`,
and $`d\Gamma(A) = \sum_{j,k} \langle e_j, A e_k\rangle C_j^\dagger A_k`
restricts on the one-particle sector to $`A` itself. Hermiticity and positivity
of the one-particle matrix make $`d\Gamma(A)` symmetric and positive on the
dense finite-occupation domain, so it too has a positive self-adjoint
(Friedrichs) extension — in particular for the field-space Yang–Mills
$`H_1 = \tfrac12\sum \pi^2 + \tfrac12\sum B^2`:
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
```

:::paragraph
The one-particle essential self-adjointness can be second quantized *without any gate* once
the Fock space is taken to be the symmetric one: `ym_h_esa` holds for arbitrary real
$`f_{abc}`, including structure constants that are not symmetric in their last two colour
slots, and `ym_bosonicFock_esa` carries it to $`d\Gamma(H_1)` on the finite-particle domain of
the symmetric Fock space over $`L^2(\mathbb{R}^{99})`.  Nothing about $`f_{abc}` enters beyond
the one-particle statement.

The occupation-number picture is a different Hilbert space — $`\ell^2` over
$`\mathbb{N} \to_0 \mathbb{N}`, where the gate chapters live — so the two statements are not
the same theorem in different notation.  `ymFockCol_esa_of_bridge` records the exact transfer:
if an isometric isomorphism carries the finite-occupation domain to the symmetric finite-
particle domain and intertwines $`d\Gamma` with the symmetric second quantization, the
occupation statement follows; the isometry itself, which needs a Hilbert-basis theory for
tensor powers and its symmetrization, is not constructed in the corpus.  Nor is the gap
closable by the weighted commutator gate: for asymmetric $`f_{abc}` that gate is a theorem's
negation (`not_wCommBound_ymHermCol`).
:::

```
#check @BookProof.YangMillsFockSymmetric.ym_bosonicFock_esa
#check @BookProof.YangMillsFockSymmetric.ymFockCol_esa_of_bridge
#check @BookProof.FockStatistics.bosonicFock_esa
```

:::paragraph
The manuscript's Hilbert space is not the symmetric Fock space alone but the
*graded* tensor product $`\Gamma^s \otimes \Gamma^a` of a symmetric (bosonic)
and an antisymmetric (fermionic, ghost) factor, on which the creation and
annihilation operators form a graded Lie superalgebra. The antisymmetric factor
is built in `BookProof.FermionFock`: a fermionic configuration *is* its finite
set of occupied modes (so the Pauli principle is part of the type), the
Jordan–Wigner sign $`(-1)^{\#\{i \in S : i < j\}}` gives the creation and
annihilation operators, and they satisfy all four canonical *anti*commutation
relations, are formal adjoints of each other, and second quantize exactly as in
the bosonic case — with the same Friedrichs extension and Hashimoto/SIRK
selection theorems. The abstract ghost relations `GhostCAR` assumed by the BRST
chapter are realized by these operators, so the nilpotency $`Q^2 = 0` holds for
a concrete operator algebra:
:::

```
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
```

:::paragraph
Putting the two factors together, `BookProof.GradedFock` realizes the graded
Fock space as $`\ell^2` over the pairs (bosonic configuration, fermionic
occupied set), lifts the operators of either factor to it — operators on
different factors commute — and proves the manuscript's *single unified graded
relation*: with the Koszul sign $`\varepsilon(p,q) = (-1)^{pq}` of the
super-bracket, $`⟦a(p,j), a^\dagger(q,k)⟧ = \delta_{pq}\delta_{jk}`, which is
the bosonic *commutator* CCR when both operators are even, the fermionic
*anticommutator* CAR when both are odd, and $`0` across the two sectors. The
fermion-number parity $`(-1)^{N_f}` is the $`\mathbb{Z}_2` grading operator: an
involution that commutes with the bosonic operators, anticommutes with the
fermionic ones, and splits the graded Fock space into its even and odd parts:
:::

```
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
```

:::paragraph
The analytic half of that construction lives on the graded space itself, not
factorwise. `BookProof.GradedFriedrichs` shows that the total graded Hamiltonian
$`d\Gamma^s(A) \otimes 1 + 1 \otimes d\Gamma^a(B)` is densely defined, symmetric
and positive on $`\ell^2(\mathrm{Conf} \times \mathrm{FConf})` and therefore has
a positive self-adjoint (Friedrichs) extension, and
`BookProof.GradedHashimoto` adds the two structural facts the two factors
already had: the Hamiltonian is an *even* operator — it commutes with the
$`\mathbb{Z}_2` grading $`(-1)^{N_f}` and so preserves the even and the odd
subspace — and the Hashimoto/SIRK shift-invert limit selects exactly its
Friedrichs extension, with the Galerkin truncations converging strongly and in
the resolvent sense. The total number operator $`N_b \otimes 1 + 1 \otimes N_f`
is a concrete instance, so neither statement is vacuous.
:::

```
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

:::paragraph
Each of these positive self-adjoint extensions now yields a *complete unitary
flow*. `BookProof.ChapterStoneBridge` packages the passage from a selected
self-adjoint extension to the one-parameter group Stone's theorem guarantees as
the `IsStoneFlow` structure ($`U 0 = 1`, the group law, isometry of each $`U t`,
and the Schrödinger equation on the domain), and
`BookProof.ChapterStoneFlows` applies it to the concrete Fock Hamiltonian: the
second-quantized Yang–Mills generator $`d\Gamma(\tfrac12\sum\pi^2 +
\tfrac12\sum B^2)` on the finite-occupation domain over the product Hermite core
has the complete unitary flow `ym_fock_stone_flow` — global in $`t`, unitary,
and agreeing with the Schrödinger evolution on the domain. This is the precise
formal content of the manuscript's "wave-function evolution" of the gauge field
configuration: the Fock representation is unitary, hence probability-conserving,
at every instant.
:::

```
#check @BookProof.StoneFlows.ym_fock_stone_flow
```

:::paragraph
One sharper instrument has landed since the sections above, and it changes the status of this
row.  `BookProof/Qym/ChapterYangMillsNonAbelianEsa.lean` packages a single Kato-type theorem —
every Weyl-type operator $`\tfrac12\sum_m \pi_{\iota(m)}^2 + \tfrac12\sum_j \Phi_j^2` on the
Gauss–polynomial core, with momenta in pairwise distinct coordinates and real polynomial
fields, is essentially self-adjoint (`weylPoly_esa`: $`2H + 1 = -\Delta_S + W` with
$`W = \sum_j \Phi_j^2 + 1 \ge 1`, the affine transfer `essentiallySelfAdjointOn_affine` from
trivial deficiency at $`\pm i`) — and applies it to the gauge-fixed Hamiltonian itself:
`ym_h_esa` — the non-abelian `ymHamiltonian (coreRepPoly 99) fabc` is essentially self-adjoint
on `polyGaussCore 99` for **arbitrary real** structure constants `fabc`, with no Friedrichs
selection needed — and its enclosure `ym_dGamma_esa`: the final Hamiltonian in the
creation-left / annihilation-right spelling is essentially self-adjoint on the finite-particle
domain.  What the Friedrichs route above contributes to this row is then the *selection* of the
positive realization by the Hashimoto criterion, not existence or uniqueness of the
self-adjoint realization.  The gap statements stay on the one-particle `h` of this enclosure:
the abelian case has no one-particle form gap (`ym_abelian_no_one_particle_form_gap`), and the
non-abelian form gap — a gap of the direct-integral fibres uniform in the 72 derivative
coordinates — is the single open analytic input of the gap programme.
:::

```
#check @BookProof.YangMillsNonAbelianEsa.weylPoly_esa
#check @BookProof.YangMillsNonAbelianEsa.weylPoly_eq_hamCoreS
#check @BookProof.YangMillsNonAbelianEsa.essentiallySelfAdjointOn_affine
#check @BookProof.YangMillsNonAbelianEsa.ym_h_esa
#check @BookProof.YangMillsNonAbelianEsa.ym_dGamma_esa
#check @BookProof.YangMillsAbelianNoGap.ym_abelian_no_one_particle_form_gap
```

:::paragraph
No continuum mass gap or global existence statement is claimed here. Outer
annihilation proves zero energy; positivity is a separate inner hypothesis.
A shifted positive inner model has an outer vacuum ground, but its shift
adds $`cN_{\rm out}` and does not settle the unshifted physical gap.
The analytic target is the absolute positive edge of the identified full $`h`.
:::

# Summary

:::paragraph
The physical route starts with the complete inner operator, including its
interactions, and proves an absolute positive form edge on the identified
core. The sector/ESA and gap lifts then apply to that same $`h`.
Finite SIRK/Ritz information needs spectral separation and cutoff control
before it can discharge the hypothesis. The linear, pair and cubic–quartic
modules supply model estimates, with their Fock level and physical comparison
still to be identified in each application. Scalaron constant-energy and
massive diagonal examples are unconditional examples within their models;
they do not replace the full coupled QG or nonabelian QYM inputs.
:::

The algebraic core of the manuscript's quantization programme:

 * the totally antisymmetric structure constants and the Jacobi identity of $`SU(3)`, realized by the Gell-Mann generators;
 * the field-strength and Bianchi identities for the covariant derivative;
 * quantization as arising from time-evolution via the Heisenberg/Weyl relations;
 * the nilpotent BRST charge (and the graded Jacobi identity of the super-bracket) defining the gauge-invariant algebra;
 * the positive-definite Weyl-gauge Hamiltonian;
 * the densely-defined Weyl-gauge Hamiltonian, its sum-of-squares quadratic form and the closability of that form — the Friedrichs route to a self-adjoint extension;
 * the Friedrichs extension theorem itself, proved with no boundedness hypothesis, and the resulting unbounded statement: the Weyl-gauge Hamiltonian has a positive self-adjoint extension and the infinite Hashimoto/SIRK limit selects exactly that extension;
*  the field-space realization of that Hamiltonian on the dense product Hermite
   core of $`L^2(\mathbb{R}^{99})`, with the coordinate, momentum and
   magnetic-field operators defined concretely, the canonical commutation
   relation and the Weyl ordering it forces, and the Friedrichs/Hashimoto
   theorems instantiated by it;
 *  the fermionic (CAR) factor $`\Gamma^a` with its own Friedrichs and
   Hashimoto theorems, the concrete realization of the BRST ghost relations, and
   the graded Fock space $`\Gamma^s \otimes \Gamma^a` on which one Koszul-signed
   formula (`super_canonical`) yields the bosonic CCR, the fermionic CAR and the
   vanishing mixed brackets at once, together with the $`\mathbb{Z}_2` grading;
 *  the second-quantized Fock form of the same Hamiltonian and its complete
   unitary flow `ym_fock_stone_flow` — the Stone bridge turning each positive
   self-adjoint extension into a global, norm-preserving Schrödinger evolution.

:::paragraph
The manuscript's Navier–Stokes existence/uniqueness thesis is deliberately *not*
carried by any theorem in this book. What *is* formalized is the finite subset of
the same programme that the free-field thread supports — the truncated
Navier–Stokes Hamiltonian with a complete, norm-preserving flow and a unique
global Cauchy solution, the nilpotent BRST divergence constraint, the Lagrangian
(volume-preservation) change of variables, and the Faris–Lavine commutator
criterion as the named-hypothesis route to essential self-adjointness. See the
section "The Navier–Stokes Hamiltonian: a Complete Flow on the Truncation" in
`Book/FreeField.lean`.
:::
