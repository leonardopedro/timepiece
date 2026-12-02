import VersoManual

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "The Physical Parity Transformation and Antiparticles" =>
%%%
tag := "physical-parity"
%%%

# Orientation and Status

:::paragraph
The closing chapter of the Standard-Model thread of this part: the physical
parity transformation, the double cover $`\operatorname{Pin}(3,1)`, why quantum
fields must form real representations, and how the Standard Model reads in
Majorana form. Read it after
{ref "real-representations"}[the real-representations chapter] — whose Majorana
Clifford algebra, CPT Hamiltonian, and $`16 = 4+6+4+2` decomposition are the
direct prerequisites — and before
{ref "diffeomorphisms-gravity"}[the gravity chapter], which opens the part's
final block.
:::

:::paragraph
The route: the Lee–Wick (1966) observation and why quantum fields must be real;
order-four parity and the double cover $`\operatorname{Pin}(3,1)`; Majorana
quantization and the Higgs real structure; CP violation from $`m_2` and
$`SU(3)` outer automorphisms; the Majorana-form Standard Model ($`Q_L` 72,
$`d_R` 36, $`u_R` 36, $`i\gamma^5` hypercharge, Yukawa couplings, and the CKM
matrix); custodial symmetry, unified finite-dimensional Schur / concrete Pauli
commutant irreducibility, and complete reducibility; and consequences for
beyond-the-Standard-Model physics.
:::

# The Question: Lee–Wick (1966) and Real Quantum Fields

:::paragraph
In 1966, T. D. Lee and G. C. Wick observed that there exists a basis — using
Majorana spinors and the Majorana representation of the Dirac matrices — in
which charge-parity ($`\mathrm{CP}`) becomes an ordinary parity transformation:
_"Any non-Hermitian field can always be decomposed into a sum of two Hermitian
fields. The use of Hermitian fields simplifies some of the general discussions,
and there is no loss of generality."_ At the level of field matrices, every
complex matrix decomposes into real-linear Hermitian parts
$`X = A + i B` with $`A = \tfrac12(X + X^\dagger)` and
$`B = \tfrac{1}{2i}(X - X^\dagger)` both Hermitian:
:::

```
#check @BookProof.ChapterParity.field_hermitian_decomp
#check @BookProof.ChapterParity.hermPart_isHermitian
#check @BookProof.ChapterParity.antihermPart_isHermitian
```

:::paragraph
In such a basis there are no complex-conjugate partner fields encoding charge
conjugation; in canonical quantization every particle is its own antiparticle,
and the distinction between $`\mathrm{CP}` and $`\mathrm{P}` dissolves.
Moreover, whereas Weyl spinors do not carry a representation of parity at all,
Majorana spinors do. Because the Poincaré group is the quotient of the full
symmetry group by its normal subgroup of internal symmetries — and charge
conjugation $`\mathrm{C}` need not even exist as a symmetry of a given
Lagrangian (as happens in the Standard Model) — $`\mathrm{CP}` is naturally a
candidate physical parity transformation inside the full Poincaré group.
:::

:::paragraph
Lee and Wick left ambiguous whether complex field representations still play a
fundamental role at the quantum level, and their paper predated the Standard
Model. Modern quantum field theory resolves that ambiguity cleanly: *classical*
fields may transform in complex representations, but *quantum* fields cannot
(except as an intermediate algebraic parametrization). Two independent structural
reasons force this:
:::

 * *Preserving self-adjointness:* a quantum system is specified by the real
   expectation values of self-adjoint operators representing observables. Even
   though the vacuum and state vectors live in a complex Hilbert space, any
   physical symmetry acts on the fields by mapping self-adjoint operators to
   self-adjoint operators — so the linear space of quantum field operators is
   necessarily a *real* representation space (preserving a real structure, just
   as the adjoint representation of a compact Lie group preserves its real Lie
   algebra).
 * *Linearity of CP:* in a classical action used for path-integral quantization,
   treating the fields as complex representations forces $`\mathrm{CP}` to act
   *anti-linearly*, whereas physical symmetries of operators in a quantum theory
   must act *linearly*. Expressing all fields in a real (Majorana/Hermitian)
   basis restores linear $`\mathrm{CP}`.

:::paragraph
Standard physics texts often claim that "Schur's lemma fails for real
representations", and avoid them because irreducible real representations of a
product group $`G \times H` are not simply tensor products of real irreducibles
of $`G` and $`H`. As shown via the functorial realification/complexification
dictionary in {ref "real-representations"}[the real-representations chapter],
Schur's lemma holds with equal precision over $`\mathbb{R}` — yielding the
$`\mathbb{R}/\mathbb{C}/\mathbb{H}` commutant trichotomy — and omitting real
representations obscures genuine linear operators with direct physical
consequences (custodial symmetry, pseudo-Goldstone bosons, Majorana neutrinos,
and physical parity). Nor does self-adjointness forbid conserved charges: global
$`U(1)` symmetries such as lepton or baryon number remain conserved whenever the
Lagrangian and path-integral measure preserve them (in the Standard Model,
baryon number is broken non-perturbatively by the measure anomaly).
:::

# The Order-Four Parity Transformation and the Double Cover Pin(3,1)

:::paragraph
The chapter's central algebraic fact is that the physical parity transformation
has *order four* — not order two — and this selects the double cover
$`\operatorname{Pin}(3,1)` (where $`(i\gamma^0)^2 = -1`) over
$`\operatorname{Pin}(1,3)` (where $`(\gamma^0)^2 = +1`). Both the Higgs
parity $`i\sigma_2` and the fermion parity $`i\gamma^0` satisfy
$`P^2 = -1 \neq 1` and $`P^4 = 1`:
:::

```
#check @BookProof.ChapterParity.higgsParity_order_four
#check @BookProof.ChapterParity.fermionParity_order_four
#check @BookProof.ChapterParity.dgamma0_sq
```

:::paragraph
At the level of the discrete subgroup, the quaternion generators
$`i\gamma^0, \gamma^0\gamma^5, i\gamma^5` satisfy $`i^2 = j^2 = k^2 = -1`,
$`ij = k`, and generate the 8-element nonabelian group $`\Omega \cong Q_8`. The
covering map $`\Lambda : \Omega \to \Delta` onto the Klein four-group
$`\Delta = \{1, \eta, -\eta, -1\}` is a surjective two-to-one homomorphism —
$`\Omega` is the double cover of the discrete parity × time-reversal group:
:::

```
#check @BookProof.ChapterPinOmega.Omega
#check @BookProof.ChapterPinOmega.Omega_card
#check @BookProof.ChapterPinOmega.Omega_mul_closed
#check @BookProof.ChapterPinOmega.noncomm
#check @BookProof.ChapterPinDoubleCover.LamZ_surjective
#check @BookProof.ChapterPinDoubleCover.LamZ_hom
#check @BookProof.ChapterPinDoubleCover.LamZ_fiber_card
```

:::paragraph
Acting simultaneously on the Standard-Model matter fields (the Higgs doublet,
the left-handed quark doublet, and the right-handed quarks), this order-four
parity generates the cyclic background-symmetry factor $`\mathbb{Z}_4`:
:::

```
#check @BookProof.ChapterParityZ4.combinedParity
#check @BookProof.ChapterParityZ4.combinedParity_order_four
#check @BookProof.ChapterParityZ4.combinedParity_orderOf
#check @BookProof.ChapterParityQL.QLParity_order_four
```

# Majorana Quantization and the Higgs Real Structure

:::paragraph
As established in {ref "real-representations"}[the real-representations chapter]
via `BookProof.MajoranaClifford`, a fermionic field $`a(v) = \iota Q v`
generated from a real Hilbert space $`V` into its Clifford algebra is
self-adjoint ($`a^*(v) = a(v)`), obeys the CAR
$`\{a(v), a(w)\} = 2\langle v,w\rangle\cdot 1`, and preserves self-adjointness
under every real symmetry $`a(v) \mapsto a(Tv)` — with `BookProof.Bosonic`
providing the matching self-adjoint symplectic CCR for bosons. To define the
vacuum functional $`\langle O\, a(v + iJv)\rangle = 0`, one equips the real
Hilbert space $`V` with a compatible skew-symmetric complex structure $`J`
($`J^2 = -1`, so $`(iJ)^2 = 1`), splitting $`V` via the orthogonal projectors
$`\tfrac12(1 \pm iJ)` into annihilation ($`v + iJv`, $`-i`-eigenspace) and
creation ($`v - iJv`) directions:
:::

```
#check @BookProof.ChapterParityMajoranaQuant.J_unitary
#check @BookProof.ChapterParityMajoranaQuant.annihProj
#check @BookProof.ChapterParityMajoranaQuant.proj_add
#check @BookProof.ChapterParityMajoranaQuant.J_annih
#check @BookProof.ChapterParityMajoranaQuant.stdJ
```

:::paragraph
For the scalar sector, complex conjugation on a single $`SU(2)` doublet is
pseudoreal ($`\sigma_2\sigma_2^* = -1`), so a single complex doublet cannot
satisfy a real condition on its own. Coupling the $`SU(2)_L` gauge action to the
$`SU(2)` custodial action produces the Higgs bidoublet
$`(\tau_2 \otimes \sigma_2)` obeying the Majorana condition
$`i\sigma_2\phi = i\tau_2\phi^*`: because *pseudoreal ⊗ pseudoreal = real*, the
Higgs field carries a genuine real structure:
:::

```
#check @BookProof.ChapterParityHiggs.pauli2_pseudoreal
#check @BookProof.ChapterParityHiggs.pseudoreal_kron_pseudoreal_real
#check @BookProof.ChapterParityHiggs.higgs_real_structure
#check @BookProof.ChapterParitySU2.su2_conj_inner
```

# CP Violation: The Parity-Odd Mass Term and SU(3) Outer Automorphisms

:::paragraph
In {ref "real-representations"}[the real-representations chapter], we saw that
the most general Lorentz-covariant Dirac mass Hamiltonian
$`iH = \vec{\partial}\cdot\vec{\gamma}\,\gamma^0 + i\gamma^0 m_1 + \gamma^0\gamma^5 m_2`
is automatically self-adjoint and PT/CPT invariant. Resolving its three pieces
under pure spatial parity $`P = i\gamma^0` (together with
$`\vec{k} \mapsto -\vec{k}`) isolates the exact algebraic origin of CP
violation: the kinetic term and the $`m_1` mass matrix $`i\gamma^0` are
parity-even, whereas the $`m_2` mass matrix $`\gamma^0\gamma^5` is *parity-odd*.
Thus $`m_2 = 0` yields exact parity conservation, and a nonzero $`m_2` is the
sole source of CP violation:
:::

```
#check @BookProof.ChapterCPTParity.parity_Kin
#check @BookProof.ChapterCPTParity.parity_MassA
#check @BookProof.ChapterCPTParity.parity_MassB
#check @BookProof.ChapterCPTParity.parity_diracHamOp
#check @BookProof.ChapterCPTParity.parity_diracHamOp_invariant
```

:::paragraph
In the Standard Model gauge sector, complex conjugation on the eight Gell-Mann
generators of $`SU(3)_C` realizes a *nontrivial* $`\mathbb{Z}_2` outer
automorphism: it fixes the real generators
$`\lambda^1, \lambda^3, \lambda^4, \lambda^6, \lambda^8` and negates the
imaginary generators $`\lambda^2, \lambda^5, \lambda^7`, giving the gluon parity sign pattern
$`G_\mu^a(t,\vec{x}) \mapsto s^a G_\mu^a(t,-\vec{x})` ($`s^{1,3,4,6,8} = -1`,
$`s^{2,5,7} = +1`), whereas $`SU(2)_L` has trivial outer automorphism group:
:::

```
#check @BookProof.ChapterParity.gellMann_conj
#check @BookProof.ChapterParity.gellMann_parity_sign
#check @BookProof.ChapterParitySU3.gellMann_conj_involutive
#check @BookProof.ChapterParitySU3.gellMann_bracket_conj
#check @BookProof.ChapterParitySU3.gellMann_conj_nontrivial
```

# Majorana Spinors in the Standard Model

:::paragraph
Every sector of the Standard Model with gauge group
$`SU(2)_L \times U(1)_Y \times SU(3)_C` can be written explicitly in real
Majorana variables. In the weak-Higgs sector, the Higgs doublet $`\phi` couples
to the $`SU(2)_L` gauge fields $`W_\mu^j` via generators $`i\tau_j/2` and to
the hypercharge field $`B_\mu` via the custodial generator $`\sigma_3/2`:
:::

$$`D_\mu\phi = \Bigl(\partial_\mu + i g W_\mu^j \frac{\tau_j}{2} + i g' \frac{\sigma_3}{2} B_\mu\Bigr)\phi, \qquad i\sigma_2\phi = i\tau_2\phi^*.`

:::paragraph
For the quark sector across 3 flavours, all fermions are Majorana spinors:
:::

 * $`Q_L` has $`3 \times 3 \times 2 \times 4 = 72` real components
   (3 flavours $`\times` $`SU(3)_C` triplet $`\times` $`SU(2)_L` doublet
   $`\times` 4 Majorana components), satisfying the chirality constraint
   $`i\gamma^5 Q_L = i\sigma_3 Q_L` and the Majorana condition
   $`i\sigma_2 Q_L = i\tau_2 Q_L^*`;
 * $`d_R` and $`u_R` each have $`3 \times 3 \times 4 = 36` real components
   (3 flavours $`\times` $`SU(3)_C` anti-triplet $`\times` 4 Majorana
   components) and are invariant under $`SU(2)_L`;
 * the imaginary unit $`i` in both $`SU(3)_C` and hypercharge $`U(1)_Y` is
   replaced by the *real* matrix $`i\gamma^5`, with hypercharges
   $`Q_L(1/6_Y)`, $`i\gamma^0 d_R(1/3_Y)`, $`i\gamma^0 u_R(-2/3_Y)` (so
   $`\phi \mapsto e^{i(\sigma_3/2)\vartheta}\phi` accompanies
   $`Q_L \mapsto e^{i\gamma^5(\vartheta/6)}Q_L` and
   $`u_R \mapsto e^{-i\gamma^5(2\vartheta/3)}u_R`);
 * the most general $`SU(2)_L`-invariant Yukawa Lagrangian uses the two
   products $`\overline{Q_L}\phi` and $`\overline{Q_L}i\sigma_2\phi`:
   $`-\tfrac12 \mathcal{L}_Y = Q_L^\dagger\gamma^0 M_d\phi\,d_R + Q_L^\dagger\gamma^0 i\sigma_2 M_u\phi\,u_R`
   with $`M_w = M_{w,r} - M_{w,i}\,i\gamma^5` ($`w = u, d`), encoding the CKM
   matrix $`V` with $`-i\gamma^5` in place of $`i`.

:::paragraph
Three leptonic generations with right-handed neutrinos are analogous in the
absence of Majorana neutrino masses, leaving a global $`U(1)_{n_b} \times U(1)_{n_l}`
symmetry. Promoting the CKM matrix to a background field makes the Standard-Model
Lagrangian invariant under $`SU(2)_L \times (SU(3)_C \times U(1)_Y) \rtimes \mathbb{Z}_4`,
where the simultaneous order-4 parity reversal acts by
$`\phi(t,\vec{x}) \mapsto i\sigma_2\phi(t,-\vec{x})`,
$`Q_L(t,\vec{x}) \mapsto -\sigma_2\gamma_0 Q_L(t,-\vec{x})`,
$`u_R, d_R(t,\vec{x}) \mapsto i\gamma_0 u_R, d_R(t,-\vec{x})`,
$`B_\mu \mapsto -B_\mu(t,-\vec{x})`, and $`G_\mu^a \mapsto s^a G_\mu^a(t,-\vec{x})`.
In `BookProof`, the chirality operator $`\chi = (i\sigma_3)\otimes(i\gamma^5)`
($`\chi^2 = 1`, $`\operatorname{tr}\chi = 0`) and projector
$`P = \tfrac12(1-\chi)` explain why the 4 custodial matrices $`\{1, i\sigma_j\}`
are halved to 2 independent Yukawa terms, and `ChapterParityHypercharge`
verifies the real-matrix $`U(1)_Y` phase group $`e^{\vartheta i\gamma^5}`:
:::

```
#check @BookProof.ChapterParityChirality.chi
#check @BookProof.ChapterParityChirality.chi_sq
#check @BookProof.ChapterParityChirality.chi_trace
#check @BookProof.ChapterParityChirality.QLProj
#check @BookProof.ChapterParityChirality.chirality_iff
#check @BookProof.ChapterParityHypercharge.mgamma5_real
#check @BookProof.ChapterParityHypercharge.hyperPhase_add
#check @BookProof.ChapterParityHypercharge.hyperPhase_neg_mul
```

# Custodial Symmetry, Concrete Irreducibility, and Complete Reducibility

:::paragraph
The custodial $`SU(2)` structure and the uniqueness of the Majorana matrices
rest on two pillars of representation theory: Schur's lemma (both concrete and
abstract) and complete reducibility. First, on the $`2\times 2` custodial factor,
any matrix commuting with $`\sigma_1, \sigma_2, \sigma_3` is scalar, and
$`\{1, \sigma_1, \sigma_2, \sigma_3\}` are linearly independent — giving the
four-dimensional commutant of $`SU(2)_L` (which the chirality projector $`P` in
$`Q_L` then divides by 2):
:::

```
#check @BookProof.ChapterParityCustodial.commutant_pauli_scalar
#check @BookProof.ChapterParityCustodial.pauli_basis_indep
```

:::paragraph
Second, for the concrete $`4\times 4` Majorana algebra $`\{i\gamma^\mu\}`,
*Pauli's commutant theorem* (the irreducibility core of Pauli's fundamental
theorem) is proved outright as a finite computation with no external input, in
two complementary ways across `BookProof.ChapterA3` and
`BookProof.ChapterGammaCommutant`: `ChapterA3` solves the explicit $`4\times 4`
linear system directly, whereas `ChapterGammaCommutant` observes that the two
diagonal elements $`i\gamma^1` and $`i\gamma^0 i\gamma^2` separate all four
basis vectors (forcing any commuting matrix to be diagonal) and the off-diagonal
gammas $`i\gamma^0, i\gamma^3` identify all four diagonal entries. Hence the
commutant of $`\{i\gamma^\mu\}` is exactly $`\mathbb{C}\cdot 1`, and any two
invertible matrices conjugating the $`i\gamma^\mu` to the same family differ by
a nonzero scalar:
:::

```
#check @BookProof.ChapterA3.mgamma_commutant_scalar
#check @BookProof.ChapterA3.mgamma_commutant_iff
#check @BookProof.ChapterA3.dgamma_commutant_scalar
#check @BookProof.ChapterA3.mgamma_conjugation_unique_up_to_scalar
#check @BookProof.ChapterA3.mgamma_conj_eq_self_iff
#check @BookProof.ChapterA3.mgamma_conjTranspose
#check @BookProof.ChapterA3.mgamma_irreducible
#check @BookProof.ChapterGammaCommutant.gamma_commutant_scalar
#check @BookProof.ChapterGammaCommutant.gamma_commutant_eq_scalars
#check @BookProof.ChapterGammaCommutant.gamma_intertwiner_unique
```

:::paragraph
Both concrete commutant results are instances of the general finite-dimensional
*Schur's lemma* (`ChapterSchurFiniteDim` and `ChapterSchurFullFiniteDim`): on a
nonzero finite-dimensional complex space, any operator commuting with an
irreducible system has an eigenvalue whose eigenspace is invariant, hence equals
the whole space, so the commutant is $`\mathbb{C}\cdot 1` (discharging both
`IsSchurUnitary` and `IsSchurFull` in finite dimension, complementing the
infinite-dimensional functional-calculus proof in
{ref "real-representations"}[the real-representations chapter]):
:::

```
#check @BookProof.ChapterSchurFiniteDim.schur_scalar_of_irreducible
#check @BookProof.ChapterSchurFiniteDim.isSchurUnitary_of_irreducible
#check @BookProof.ChapterSchurFullFiniteDim.isSchurFull_of_irreducible
#check @BookProof.ChapterSchurFullFiniteDim.commutant_eq_scalars_of_irreducible
#check @BookProof.ChapterSchurFullFiniteDim.commutant_eq_span_one
```

:::paragraph
The companion half is *complete reducibility*: for a unitary representation,
the orthogonal complement of an invariant subspace is invariant; for a finite
group, Maschke's averaging of a projection produces an equivariant projection and
invariant complement without unitarity; and on tensor powers of the $`4`-dimensional
spinor space $`V`, the decomposition is explicit —
$`V \otimes V = \operatorname{Sym}^2 V \oplus \Lambda^2 V` on the tensor square,
and $`V^{\otimes 3} = \operatorname{Sym}^3 V \oplus \Lambda^3 V \oplus \mathrm{Mixed}`
with nonzero Lorentz- and parity-commuting projector
$`\Pi_{\mathrm{mix}} = 1 - \Pi_{\mathrm{sym}} - \Pi_{\mathrm{anti}}` on the
tensor cube:
:::

```
#check @BookProof.ChapterUnitaryCompleteReducibility.orthogonal_isInvariant
#check @BookProof.ChapterUnitaryCompleteReducibility.unitary_complete_reducibility
#check @BookProof.ChapterUnitaryCompleteReducibility.exists_irreducible_invariant_le
#check @BookProof.ChapterUnitaryCompleteReducibility.exists_irreducible_decomposition
#check @BookProof.ChapterMaschkeFiniteGroup.maschke_invariant_complement
#check @BookProof.ChapterMaschkeFiniteGroup.avgProj_idempotent
#check @BookProof.ChapterMaschkeFiniteGroup.avgProj_range_eq_W
#check @BookProof.ChapterMaschkeFiniteGroup.maschke_decomposition
#check @BookProof.ChapterA3p.tensorSquare_complete_reducibility
#check @BookProof.ChapterA3x.projMixed
#check @BookProof.ChapterA3x.projMixed_idem
#check @BookProof.ChapterA3x.projMixed_spinGenDiag_comm
#check @BookProof.ChapterA3x.projMixed_parityDiag_comm
#check @BookProof.ChapterA3x.projMixed_two_eq_zero
#check @BookProof.ChapterA3x.projMixed_three_ne_zero
#check @BookProof.ChapterA3x.tensorCube_complete_reducibility
```

# Consequences for Extensions to the Standard Model

:::paragraph
Rewriting the Standard Model in real Majorana variables has direct implications
for three widely cited beyond-the-Standard-Model (BSM) motivations (which belong
to the physical interpretation layer beyond the finite-dimensional Lean core):
:::

 * *Left–Right symmetric models:* because $`\mathrm{CP}` and $`\mathrm{P}`
   both identify with parity in the Majorana basis, parity in the Standard Model
   is broken *solely* by the CKM matrix. Consequently, Left–Right symmetric
   models accomplish no more regarding parity restoration than any model with
   spontaneous CP violation (and spontaneous parity breaking can be formulated
   as a special case of explicit breaking in a gauge-invariant description).
   Left–Right models may still be motivated by introducing a well-defined charge
   conjugation $`\mathrm{C}`, which is absent in the Standard Model, but their
   usual parity-restoration motivation is misleading.
 * *Order-4 CP Higgs models:* in the Standard Model itself, physical parity is
   already order four on both the Higgs doublet and the fermions; after passing
   to $`SU(2)_L`-gauge-invariant observables (or after electroweak "symmetry
   breaking"), parity acts trivially on the physical Higgs boson while
   remaining order four on the $`SU(2)_L`-invariant right-handed quarks. Hence
   an order-4 CP symmetry broken to order-2 in the Higgs sector is not unique
   to extended Higgs models.
 * *Pin(3,1) vs. Pin(1,3) and neutrino mass:* contrary to Berg's claim that the
   choice between $`\operatorname{Pin}(1,3)` and $`\operatorname{Pin}(3,1)`
   depends on how neutrinos acquire mass, the Lorentz double cover *must* be
   $`\operatorname{Pin}(3,1)` because parity is already order four on the
   right-handed quarks (and likewise on right-handed neutrinos if added).
   Finally, because the vacuum is neither CP nor CPT invariant owing to the
   spinor frame, cosmological matter–antimatter asymmetry is not unexpected.

# Summary

The algebraic and physical core of the parity/antiparticles chapter:

 * *Lee–Wick & real quantum fields:* every complex field splits into two
   Hermitian fields (`field_hermitian_decomp`), and preserving self-adjointness
   plus linearity of CP forces quantum fields into real representations;
 * *Order-four parity & Pin(3,1):* Higgs parity $`i\sigma_2` and fermion parity
   $`i\gamma^0` both have order four, selecting $`\operatorname{Pin}(3,1)` and
   lifting $`\Delta` to $`\Omega \cong Q_8` and $`\mathbb{Z}_4`;
 * *Majorana quantization & Higgs real structure:* complex structures $`J`
   split creation/annihilation on real Hilbert spaces, while the Higgs
   bidoublet $`\tau_2 \otimes \sigma_2` turns pseudoreal $`\otimes` pseudoreal
   into a real representation;
 * *CP violation & Standard Model:* parity violation traces to the parity-odd
   $`m_2` ($`\gamma^0\gamma^5`) term and the CKM matrix with $`-i\gamma^5`,
   accompanied by the $`\mathbb{Z}_2` outer automorphism of $`SU(3)_C`,
   72-component $`Q_L`, 36-component $`d_R, u_R`, and the chirality projector
   $`P = \tfrac12(1-\chi)`;
 * *Schur, Pauli & complete reducibility:* custodial $`SU(2)`, concrete Pauli
   commutant irreducibility (`ChapterA3` and `ChapterGammaCommutant`), abstract
   finite-dimensional Schur's lemma, Maschke/unitary splitting, and
   $`V^{\otimes 2}, V^{\otimes 3}` tensor decompositions are verified;
 * *BSM consequences:* Left–Right parity restoration, order-4 CP Higgs uniqueness,
   and neutrino-dependent $`\operatorname{Pin}(1,3)` vs. $`\operatorname{Pin}(3,1)`
   ambiguity are all ruled out by the Majorana-form Standard Model.
