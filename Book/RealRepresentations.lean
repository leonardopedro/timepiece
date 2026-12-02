import VersoManual

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "Real Representations, the CPT Theorem and the Relativistic Position Operator" =>
%%%
tag := "real-representations"
%%%

# Orientation and Status

:::paragraph
The opening chapter of the Standard-Model thread of this part — the block
(this chapter, {ref "quantization-time-evolution"}[quantization by
time-evolution], {ref "gribov-ambiguity"}[the Gribov ambiguity],
{ref "physical-parity"}[physical parity]) that explains how Lorentz covariance
and quantum mechanics fit together without forcing fields to be complex. It needs
only the wave-function parametrization of the Born part behind it, and supplies
the representation-theoretic spine on which
{ref "physical-parity"}[the physical parity chapter] builds.
:::

:::paragraph
The route covers ten linked pillars: proper-time translations in a
momentum-diagonal basis; realification, complexification, and Schur's
$`\mathbb{R}/\mathbb{C}/\mathbb{H}` trichotomy; the Lorentz group and Weyl's
complete reducibility theorem; the $`2\times 2` Pauli double cover and Pauli's
fundamental theorem; the $`16 = 4+6+4+2` real Clifford decomposition; Wigner's
symmetry theorem, Poincaré little-group orbits, and Mackey's imprimitivity
theorem; the CPT theorem from the general covariant Dirac mass Hamiltonian;
Majorana–Fourier and spherical Plancherel harmonic analysis; the spin-$`\tfrac12`
localization obstruction and spinor frame; and the bosonic CCR companion. Full
CP/parity and Standard-Model details live in
{ref "physical-parity"}[the physical parity chapter].
:::

# The Question: Two Formalisms and Real Representations

:::paragraph
Lorentz covariance in quantum physics connects two mutually compatible
formalisms: a diffeomorphism-invariant theory with tetrad fields reducing to
Minkowski space-time, and a purely Poincaré-invariant theory requiring neither
tetrads nor an underlying coordinate space-time. Whenever predictions concern
Minkowski space-time or its non-relativistic limit, the Poincaré-invariant
theory is the practical stepping stone, and checking that its foundations agree
with the diffeomorphism-invariant framework is a vital consistency test.
:::

:::paragraph
A persistent objection claims that canonical Hamiltonian time-evolution clashes
with Lorentz symmetry. In a complete free system with $`M^2 > 0`, that
objection fails: in the center-of-mass frame time translations and spatial
rotations separate cleanly into the little group, and boosts transport that
splitting to every momentum sector. Three theses organize the chapter: *real*
(self-conjugate) representations are fundamental; the CPT theorem falls out of
the most general Lorentz-covariant Dirac mass term; and a Poincaré-covariant
projection-valued position operator is irreducible exactly for real
spin-$`\tfrac12` (or massless helicity-$`\tfrac12`).
:::

# Proper-Time Covariance and Space-Time Translations

:::paragraph
Work in a basis of the Hilbert space where the spatial 3-momentum operator
$`\vec{P} = M\gamma\vec{v}` is diagonal, parametrized by the dimensionless
velocity-momentum $`w = \gamma\vec{v} \in \mathbb{R}^3`. Its temporal partner is
$`\gamma(w) = \sqrt{1 + \|w\|^2}` on the unit mass shell
$`\gamma(w)^2 - \|w\|^2 = 1`. Space-time translation by $`x = (x_0, \vec{x})`
multiplies a momentum eigenstate of invariant mass $`M` by the unitary phase
:::

$$`T(x)\Psi(w) = e^{i M \tau(w, x)} \Psi(w), \qquad \tau(w, x) = \gamma(w)\, x_0 - w \cdot \vec{x}.`

:::paragraph
In this basis, space-time translation has the exact formal structure of
non-relativistic time-evolution: invariant mass $`M` plays the role of the
Hamiltonian and proper time $`\tau(w, x)` plays the role of time. Additivity of
$`\tau` yields $`T(x+y) = T(x)T(y)`, and at rest ($`w = 0`) the phase collapses
to $`e^{i M x_0}`:
:::

```
#check @BookProof.ChapterLorentzTranslation.gamma
#check @BookProof.ChapterLorentzTranslation.mass_shell
#check @BookProof.ChapterLorentzTranslation.properTime
#check @BookProof.ChapterLorentzTranslation.properTime_add
#check @BookProof.ChapterLorentzTranslation.transPhase
#check @BookProof.ChapterLorentzTranslation.transPhase_add
#check @BookProof.ChapterLorentzTranslation.transPhase_norm
#check @BookProof.ChapterLorentzTranslation.transPhase_rest
```

# Realification, Complexification, and Schur's ℝ/ℂ/ℍ Trichotomy

:::paragraph
Real and complex Hilbert-space systems are linked by an exact functorial
dictionary. Given a system $`(M, W)` on a real Hilbert space $`W`, its
*complexification* $`W^c = \mathbb{C} \otimes_{\mathbb{R}} W` carries the
Hermitian inner product
:::

$$`\langle v_r + i v_i,\, u_r + i u_i \rangle_c = \langle v_r, u_r \rangle + \langle v_i, u_i \rangle + i\bigl(\langle v_r, u_i \rangle - \langle v_i, u_r \rangle\bigr)`

:::paragraph
and a canonical anti-unitary involution $`\theta(u + iv) = u - iv` fixing $`W`.
Conversely, a complex system $`(M, V)` has a *realification* $`(M, V^r)` with
real inner product $`\langle v, u \rangle_r = \operatorname{Re}\langle v, u \rangle`
and an orthogonal $`\mathbb{R}`-imaginary operator $`J(v) = iv` ($`J^2 = -1`).
In `BookProof.Complexification`, `Cx W` constructs this complex inner-product
structure from scratch.
:::

:::paragraph
An irreducible complex system $`(M, V)` falls into three mutually exclusive
types: *C-real* (admitting a commuting anti-unitary involution $`\theta^2 = 1`),
*C-pseudoreal* (admitting a commuting anti-unitary, necessarily with
$`\theta^2 = -1`, but no involution), or *C-complex* (admitting no commuting
anti-unitary). Under realification, C-real systems split as $`V = W \oplus iW`
and become reducible, whereas C-pseudoreal and C-complex systems remain
irreducible as real systems. Passing back via complexification gives the
matching R-real, R-complex, and R-pseudoreal classification of real irreducible
systems.
:::

:::paragraph
To determine the commutant algebras without assuming finite dimensions (where an
operator need not have eigenvalues), `BookProof.ChapterSchurIrreducible` proves
Schur's lemma for every *normal* topologically irreducible complex system via
the continuous functional calculus: if a commuting self-adjoint operator $`T`
had two distinct spectral points $`p < q`, splitting functions $`f, g` supported
on opposite sides of $`\tfrac12(p+q)` would give nonzero $`F = f(T)`,
$`G = g(T)` with $`GF = 0`, making $`\overline{\operatorname{ran} F}` a proper
nontrivial closed invariant subspace. Thus $`\sigma(T)` is a singleton,
$`T = c\cdot 1`, and splitting any commuting $`S = A + iB` forces
$`S \in \mathbb{C}\cdot 1`.
:::

:::paragraph
From Schur's lemma, `BookProof.ChapterSchurTrichotomy` derives the
Frobenius–Schur division-algebra trichotomy: the commutant of a real
irreducible normal system is isomorphic to $`\mathbb{R}` (R-real), $`\mathbb{C}`
(R-complex), or the quaternions $`\mathbb{H}` (R-pseudoreal, generated by $`J`
and an anticommuting anti-unitary $`\theta` with $`\theta^2 = -1`). Because a
position operator commutes with spatial symmetries, the most general position
operator on an irreducible real Poincaré system is real-linear — so real
representations strictly generalize complex and quaternionic ones:
:::

```
#check @BookProof.Complexification.Cx
#check @BookProof.ChapterA.realification_irreducible_iff
#check @BookProof.ChapterA.realification_classification
#check @BookProof.ChapterA.IsRReal.excludes_other_types
#check @BookProof.ChapterSchurIrreducible.commutant_scalar_of_irreducible
#check @BookProof.ChapterSchurIrreducible.isIrreducible_iff_schur
#check @BookProof.ChapterSchurTrichotomy.antiisometry_unique_up_to_phase'
#check @BookProof.ChapterSchurTrichotomy.Rreal_commutant_eq_real_scalars'
#check @BookProof.ChapterSchurTrichotomy.Rcomplex_realCommutant_eq_complex'
#check @BookProof.ChapterSchurTrichotomy.Rpseudoreal_realCommutant_eq_quaternion'
```

# The Lorentz Group, Discrete Subgroup, and Complete Reducibility

:::paragraph
Minkowski space-time symmetries form the full Lorentz group $`O(1,3)` of real
$`4\times 4` matrices preserving $`\eta = \operatorname{diag}(1,-1,-1,-1)`.
Every element has determinant $`\pm 1` and factors uniquely as $`\lambda = \delta s`
with $`\delta` in the Klein four-group $`\Delta = \{1, \eta, -\eta, -1\}` and
$`s` in the normal proper orthochronous subgroup
$`SO^+(1,3) = \{\lambda \in O(1,3) : \det\lambda = 1,\ \lambda^0{}_0 > 0\}`:
:::

```
#check @BookProof.LorentzGroup.IsLorentz
#check @BookProof.LorentzGroup.isLorentz_inv
#check @BookProof.LorentzGroup.lorentz_det_sq_one
#check @BookProof.LorentzGroup.Delta
#check @BookProof.LorentzGroup.delta_card_four
#check @BookProof.LorentzOrthochronous.IsProperOrthochronous
#check @BookProof.LorentzOrthochronous.isPO_conj
#check @BookProof.LorentzDecomp.lorentz_delta_decomp
#check @BookProof.LorentzDecomp.lorentz_delta_decomp_unique
```

:::paragraph
Finite-dimensional representations reduce to irreducibles by *Weyl's complete
reducibility theorem*: every invariant subspace has an invariant complement.
`BookProof` proves this across all three regimes required by the manuscript:
first for $`\mathfrak{sl}(2,\mathbb{C})` via the Casimir operator
$`C = 2(EF + FE) + H^2`; next for $`SL(2,\mathbb{C})` by factoring every group
element into four unipotent matrices $`u_+(x)u_-(y)u_+(z)u_-(w)` (indeed,
unipotence of the two one-parameter subgroups alone implies the
$`\mathfrak{sl}_2` relations); and finally for arbitrary compact groups such as
$`SU(2)` and $`SU(N)` by Haar-averaging any projection onto an invariant
subspace:
:::

```
#check @BookProof.ChapterWeylSL2Algebra.Sl2Rep.weyl_complete_reducibility
#check @BookProof.ChapterWeylSL2Group.exists_factorization
#check @BookProof.ChapterWeylSL2Group.weyl_complete_reducibility_SL2
#check @BookProof.ChapterWeylSL2Unipotent.sl2_relations_of_unipotent
#check @BookProof.ChapterWeylSL2Unipotent.weyl_complete_reducibility_SL2_unipotent
#check @BookProof.ChapterCompactCompleteReducibility.compact_invariant_complement
#check @BookProof.ChapterCompactCompleteReducibility.compact_invariant_complement_haar
```

# Pauli Matrices, the Double Cover, and Pauli's Fundamental Theorem

:::paragraph
The bridge from $`SL(2,\mathbb{C})` to $`SO^+(1,3)` encodes each real Minkowski
4-vector $`x = (x_0, x_1, x_2, x_3)` as a $`2\times 2` Hermitian matrix using
$`\sigma^0 = I` and the Pauli matrices $`\sigma^1, \sigma^2, \sigma^3`:
:::

$$`X = x_\mu \sigma^\mu = x_0 \sigma^0 + x_1 \sigma^1 + x_2 \sigma^2 + x_3 \sigma^3 = \begin{pmatrix} x_0 + x_3 & x_1 - i x_2 \\ x_1 + i x_2 & x_0 - x_3 \end{pmatrix}.`

:::paragraph
Its determinant is directly the Minkowski quadratic form:
:::

$$`\det X = (x_0 + x_3)(x_0 - x_3) - (x_1 - i x_2)(x_1 + i x_2) = x_0^2 - x_1^2 - x_2^2 - x_3^2 = \langle x, x \rangle.`

:::paragraph
For $`T \in SL(2,\mathbb{C})` ($`\det T = 1`), spinor conjugation
$`X \mapsto T^\dagger X T` preserves Hermiticity and determinant
($`\det(T^\dagger X T) = |\det T|^2 \det X = \det X`), defining
$`\Upsilon(T) \in SO^+(1,3)`. Since $`-T` induces the same map, the kernel is
$`\{\pm I\}` — the double cover $`SL(2,\mathbb{C}) \to SO^+(1,3)`.
Restricting to $`SU(2)` fixes $`x_0 = \tfrac12\operatorname{tr} X` and gives the
spatial double cover $`SU(2) \to SO(3)`:
:::

```
#check @BookProof.ChapterPauliLorentz.hermMat
#check @BookProof.ChapterPauliLorentz.det_hermMat
#check @BookProof.ChapterPauliLorentz.spinorMap_preserves_mink
#check @BookProof.ChapterPauliSU2.spinorAction_neg
#check @BookProof.ChapterPauliSU2.su2_preserves_spatialNormSq
```

:::paragraph
For $`4\times 4` spinors, *Pauli's fundamental theorem* asserts that any two
complex Clifford sets $`A^\mu, B^\mu` with $`\{A^\mu, A^\nu\} = -2\eta^{\mu\nu}`
are conjugate by an invertible matrix $`S` ($`B^\mu = S A^\mu S^{-1}`), unique
up to a nonzero scalar. `BookProof.ChapterPauliFundamental` proves this
constructively via the explicit real Majorana matrices `mgamma` ($`i\gamma^\mu`)
of `ChapterA3`: summing over the 16 ordered Clifford products yields a
nonvanishing intertwiner whose kernel must vanish by irreducibility, while
uniqueness reduces to the scalar commutant of `mgamma`. For real Clifford sets,
$`S` can be chosen real with $`|\det S| = 1`, unique up to sign. In the Majorana
basis, charge conjugation $`\Theta` is simply entrywise complex conjugation,
commuting with every $`i\gamma^\mu`:
:::

```
#check @BookProof.ChapterPauliFundamental.pauli_exists
#check @BookProof.ChapterPauliFundamental.pauli_unique
#check @BookProof.ChapterPauliFundamental.pauliFundamental
#check @BookProof.ChapterPauliFundamental.real_pauli'
#check @BookProof.ChapterA3.mgamma
#check @BookProof.ChapterA3.mgamma_clifford
#check @BookProof.ChapterA3.mgamma_map_conj
#check @BookProof.ChapterA3.chargeConj_mgamma_commutes
```

# Real Representations of SL(2,ℂ) and the 16 = 4 + 6 + 4 + 2 Decomposition

:::paragraph
Complex finite-dimensional irreducible representations $`V_{(m,n)}`
($`2m, 2n \in \mathbb{N}`) fail to carry parity when $`m \neq n`, because parity
swaps $`V_m^+ \otimes V_n^- \leftrightarrow V_n^+ \otimes V_m^-`. Passing to
real representations $`W_{(m,n)}` ($`m \ge n`, with
$`W_{(m,n)}^c \cong V_{(m,n)} \oplus V_{(n,m)}` for $`m > n`) automatically
restores invariance under both parity and time reversal: every real irreducible
finite-dimensional representation of $`SL(2,\mathbb{C})` extends to a projective
representation of the full Lorentz group.
:::

:::paragraph
Inside the $`16`-dimensional real Clifford algebra
$`\operatorname{Mat}(4\times 4, \mathbb{R})`, conjugation by the discrete Pin
subgroup $`\Omega = \{\pm 1, \pm i\gamma^0, \pm \gamma^0\gamma^5, \pm i\gamma^5\}`
(which double-covers $`\Delta`, as detailed in
{ref "physical-parity"}[the physical parity chapter]) splits the algebra into an
orthogonal internal direct sum with dimensions $`16 = 4 + 6 + 4 + 2`:
:::

 * `WHalf` ($`\dim = 4`): the $`(1/2, 1/2)` vector representation, spanned by
   $`\{1, \gamma^0\gamma^1, \gamma^0\gamma^2, \gamma^0\gamma^3\}`;
 * `W10` ($`\dim = 6`): the $`(1, 0)` antisymmetric representation, spanned by
   $`\{i\gamma^1, i\gamma^2, i\gamma^3, \gamma^1\gamma^5, \gamma^2\gamma^5, \gamma^3\gamma^5\}`;
 * `WPs` ($`\dim = 4`): the pseudo-$`(1/2, 1/2)` representation, spanned by
   $`\{i\gamma^5, i\gamma^5\gamma^1\gamma^0, i\gamma^5\gamma^2\gamma^0, i\gamma^5\gamma^3\gamma^0\}`;
 * `WTwo` ($`\dim = 2`): the two discrete Majorana directions spanning
   $`\{i\gamma^0, \gamma^0\gamma^5\}`.

:::paragraph
Their concatenated $`16`-element basis has Frobenius Gram matrix $`4 I_{16}`,
and every summand is preserved under conjugation by $`\Omega` — each summand is
the carrier of a _self-conjugate (real)_ representation:
:::

```
#check @BookProof.ChapterLorentzRealRep.WHalf_invariant
#check @BookProof.ChapterLorentzRealRepSum.gram_half10R
#check @BookProof.ChapterLorentzRealRepSum.finrank_WHalf
#check @BookProof.ChapterLorentzRealRepFull.finrank_full_eq_add
#check @BookProof.ChapterLorentzRealRepDirect.WFam_isInternal
#check @BookProof.ChapterLorentzRealRepDirect.WFam_conj_invariant
```

# Wigner's Symmetry Theorem, Little-Group Orbits, and Mackey's Imprimitivity

:::paragraph
*Wigner's symmetry theorem* proves that every map on a complex Hilbert space
preserving transition probabilities $`|\langle x, y \rangle|` agrees, up to a
vector-dependent phase, with a single unitary or anti-unitary operator — unique
up to a global complex phase, and mutually exclusive once $`\dim \ge 2`. On a
real Hilbert space, every symmetry is unitary up to a sign. `BookProof` proves
this in finite dimensions, for arbitrary complete Hilbert spaces (with
surjectivity, needed to exclude the unilateral shift), and for the uniqueness
and mutual-exclusivity clauses:
:::

```
#check @BookProof.ChapterWignerSymmetry.wigner_symmetry
#check @BookProof.ChapterWignerSymmetryInfinite.wigner_symmetry_of_completeSpace
#check @BookProof.ChapterWignerSymmetryUniqueness.wigner_unique_unitary
#check @BookProof.ChapterWignerSymmetryUniqueness.not_linear_and_antiunitary
```

:::paragraph
For the Poincaré group $`\operatorname{IPin}(3,1) = \operatorname{Pin}(3,1) \ltimes \mathbb{R}^4`
and $`\operatorname{ISL}(2,\mathbb{C})`, irreducible representations are
governed by the *little group* stabilizing a reference momentum
($`A\,\operatorname{hermOfMom}(p)\,A^\dagger = \operatorname{hermOfMom}(p)`).
Because the action preserves both the Minkowski square $`p\cdot p` and the
energy sign when $`p\cdot p \ge 0`, `BookProof` classifies all momentum orbits:
massive shells ($`m^2 > 0`, little group conjugate to $`SU(2)`), light cones
($`m^2 = 0, p \neq 0`, little group conjugate to the $`SE(2)` double cover),
the origin $`p = 0` (little group $`SL(2,\mathbb{C})`), and spacelike shells
($`p\cdot p = -m^2 < 0`, little group conjugate to $`SU(1,1)`):
:::

```
#check @BookProof.ChapterIPin.IPin
#check @BookProof.ChapterIPin.ipin_right
#check @BookProof.ChapterIPin.ipin_left
#check @BookProof.ChapterLittleGroup.littleGroup
#check @BookProof.ChapterLittleGroup.prop79
#check @BookProof.ChapterSE2.Nmat_mul
#check @BookProof.ChapterSE2.NmatHom
#check @BookProof.ChapterWignerLittleGroup.hermOfMom
#check @BookProof.ChapterWignerLittleGroup.littleGroup_rest
#check @BookProof.ChapterWignerLittleGroup.littleGroup_massive_conj_SU2
#check @BookProof.ChapterWignerLittleGroup.littleGroup_null_conj_SE2
#check @BookProof.ChapterWignerLittleGroupOrbits.energy_pos_of_act
#check @BookProof.ChapterWignerOrbitClassification.orbit_classification
```

:::paragraph
Position operators are formalized as *systems of imprimitivity*: a unitary
representation $`U` paired with a projection-valued measure $`\pi` obeying
$`U(g)\pi(A)U(g)^{-1} = \pi(gA)`. *Mackey's imprimitivity theorem* identifies
every system on $`G/H` with the system induced from a stabilizer representation
on the fibre. `BookProof` proves both directions in the transitive discrete case
and builds the continuous induced system on $`L^2(X,\mu;K)` for any
quasi-invariant measure via its Radon–Nikodym cocycle. (Honest boundary: the
measure-theoretic converse over continuous bases such as $`\mathbb{R}^3`
remains analytic prose.)
:::

```
#check @BookProof.ChapterMackeyImprimitivity.ImprimitivitySystem
#check @BookProof.ChapterMackeyImprimitivity.mackey_imprimitivity
#check @BookProof.ChapterMackeyInducedSystem.mackey_correspondence
#check @BookProof.ChapterMackeyQuasiInvariant.mackey_inducedSystem_continuous
```

# Majorana Spinors, the CPT Theorem, and Harmonic Analysis

:::paragraph
The CPT theorem follows from the most general Dirac mass Hamiltonian covariant
under the connected Lorentz group:
:::

$$`iH = \vec{\partial}\cdot\vec{\gamma}\,\gamma^0 + i\gamma^0 m_1 + \gamma^0\gamma^5 m_2.`

:::paragraph
In `BookProof.ChapterCPTHamiltonian` and `ChapterCPTPT`, this Hamiltonian is
self-adjoint, squares to the relativistic mass shell
$`D^2 = -(k^2 + m_1^2 + m_2^2)\cdot 1`, and is invariant under PT (hence CPT).
Under spatial parity $`P = i\gamma^0` with $`\vec{k} \mapsto -\vec{k}`, only
$`m_2` flips sign (`parity_diracHamOp`); the detailed CP/parity analysis and
why physical parity has order four (selecting $`\operatorname{Pin}(3,1)`) are
developed in {ref "physical-parity"}[the physical parity chapter]:
:::

```
#check @BookProof.ChapterCPTHamiltonian.diracHamOp
#check @BookProof.ChapterCPTHamiltonian.diracHamOp_conjTranspose
#check @BookProof.ChapterCPTHamiltonian.diracHamOp_sq
#check @BookProof.ChapterCPTParity.parity_diracHamOp
#check @BookProof.ChapterCPTPT.cpt_diracHamOp
```

:::paragraph
At the quantum level, a fermionic field $`a(v) = \iota Q v` generated from a real
Hilbert space $`V` satisfies $`\{a(v), a(w)\} = 2\langle v, w\rangle\cdot 1`
and is *self-adjoint* ($`a^*(v) = a(v)`): every particle is its own
antiparticle, and real linear symmetries preserve self-adjointness (see
{ref "physical-parity"}[the physical parity chapter] for its role in quantum
field theory and the Standard Model):
:::

```
#check @BookProof.MajoranaClifford.a
#check @BookProof.MajoranaClifford.a_sq
#check @BookProof.MajoranaClifford.car
#check @BookProof.MajoranaClifford.a_selfAdjoint
#check @BookProof.MajoranaClifford.a_map_selfAdjoint
```

:::paragraph
To relate coordinate space to linear and angular momentum spaces on real
Bargmann–Wigner fields, the manuscript introduces the unitary *Majorana–Fourier*
transform $`\mathcal{F}_M`, the *energy transform* $`\mathcal{E}`, and the
*Hankel–Majorana* (spherical) transform $`\mathcal{H}_M`. On the linear side,
the boost block $`(E_p + H(\vec{x})\gamma^0)/\sqrt{2E_p(E_p+m)}` is unitary,
$`\mathcal{F}_M` intertwines the spatial Dirac Hamiltonian with
$`i\gamma^0 E_p`, and composing with $`\mathcal{E}` gives a unitary
energy–momentum transform. On the spherical side, $`j_l` solves the spherical
Bessel ODE for every $`l \ge 0` and diagonalizes the radial Laplacian with
eigenvalue $`p^2`; the circular harmonics $`e^{i\mu\varphi}` diagonalize
$`L_3 = -i(x^1\partial_2 - x^2\partial_1)` with eigenvalue $`\mu`; and for
$`l = 0` ($`j_0(x) = \sin x / x`), the spherical transform satisfies Plancherel's
identity on radial profiles with $`r f(r)` an odd Schwartz function. (Honest
boundary: extending spherical Plancherel to $`l \ge 1` and all of
$`L^2((0,\infty), r^2\,dr)` remains analytic prose.)
:::

```
#check @BookProof.ChapterMajoranaFourier.majoranaFourier_boostBlock_unitary
#check @BookProof.ChapterMajoranaProp61.prop61_isUnit
#check @BookProof.ChapterMajoranaProp74.prop74_intertwine
#check @BookProof.ChapterMajoranaProp76.energyMomentum_unitary
#check @BookProof.ChapterMajoranaProp76.fourierTransform_isNote4Unitary
#check @BookProof.ChapterSphericalBesselODE.sbessel_ode
#check @BookProof.ChapterSphericalBesselODE.sbessel_radial_eigen
#check @BookProof.ChapterSphericalPlancherel.sineKernel_plancherel
#check @BookProof.ChapterSphericalPlancherel.spherical_plancherel
#check @BookProof.ChapterAngularMomentum.angularMomentum_eigen
#check @BookProof.ChapterAngularMomentum.circHarm_angularMomentum_eigen
```

# The Relativistic Position Operator, Localization, and Spinor Frame

:::paragraph
In standard relativistic quantum mechanics, enforcing strict energy positivity
($`H > 0`) collides with spatial localization: the Newton–Wigner operator
diagonalizes the free Dirac equation via a Foldy–Wouthuysen transformation, yet
differs from the Dirac coordinate $`\vec{x}` and exhibits instantaneous spreading
(Hegerfeldt's theorem), while in algebraic QFT the Reeh–Schlieder theorem
reflects the non-commutativity of energy projectors with spatial localization.
In the manuscript's framework (Props 87–88 and Corollary 1), imposing a
Poincaré-covariant system of imprimitivity on $`\mathbb{R}^3` directly rules
out tachyonic, trivial, and infinite-spin sectors; moreover, any *complex*
localizable representation with positive energy must also contain negative
energy, and an irreducible localizable representation must be *real* and massive
spin-$`\tfrac12` (or massless helicity-$`\tfrac12`).
:::

:::paragraph
The load-bearing algebraic obstruction (`BookProof.ChapterLocalization`) is that
projectors onto $`i\gamma^0`-eigenspaces fail to commute with the boost-type
matrices $`(i\gamma^i)(i\gamma^0)` appearing in the momentum-to-coordinate
transform, whereas the spatial rotation generators $`(i\gamma^i)(i\gamma^j)`
($`i, j \neq 0`) *do* commute with $`i\gamma^0` (preserving the rest-frame
energy sign under the massive little group $`SU(2)`):
:::

$$`[i\gamma^0,\,(i\gamma^i)(i\gamma^0)] = 2\,i\gamma^i \neq 0 \qquad (i \in \{1,2,3\}).`

```
#check @BookProof.ChapterLocalization.gamma0_not_comm_spatial
#check @BookProof.ChapterLocalization.comm_gamma0_rotation
```

:::paragraph
(Honest scope note: `book.tex` accommodates arbitrary higher spins by coupling
them to a *spinor frame* — four orthogonal Majorana spinors parametrizing
$`\mathbb{R}^3 \times \operatorname{Pin}(3,1)` — to define a Poincaré-invariant
*dressed spin*, analogous to tetrads in general relativity; both that spinor-frame
geometry and the spacelike vanishing of the causality propagator
$`\Delta(x) = 0` for $`x^2 < 0` remain analytic prose.)
:::

# The Bosonic CCR

:::paragraph
Canonical quantization of real bosonic fields replaces the Clifford algebra of
`MajoranaClifford` by a real symplectic space $`(V, J)` ($`J^2 = -1`,
$`\omega(v,w) = \langle v, Jw\rangle`) and the commutation relation
$`[a(v), a(w)] = (i\langle v, Jw\rangle)\cdot 1`. Each $`a(v)` remains
self-adjoint, real symplectic symmetries preserve the CCR, the involution swaps
$`a(v + iJv)` and $`a(v - iJv)`, and $`[c(v), a(v)] = (2\|v\|^2)\cdot 1`
(compare {ref "physical-parity"}[the physical parity chapter]):
:::

```
#check @BookProof.Bosonic.BosonicCCR
#check @BookProof.Bosonic.ccr_symplectic_invariant
#check @BookProof.Bosonic.commutator_cre_ann
#check @BookProof.Bosonic.star_ann
```

# Summary and Honest Boundaries

The relativistic representation theory of the chapter, in its verified form:

 * *Proper-time translations:* in the momentum-diagonal basis, translations act
   by $`e^{iM\tau}` with $`\tau = \gamma x_0 - (\gamma\vec{v})\cdot\vec{x}`,
   reconciling Hamiltonian evolution with Lorentz covariance;
 * *Realification & Schur's trichotomy:* Schur's lemma holds for normal
   irreducible Hilbert-space systems via continuous functional calculus, fixing
   the commutant algebras $`\mathbb{R}` / $`\mathbb{C}` / $`\mathbb{H}`;
 * *Lorentz structure & complete reducibility:* $`O(1,3) = \Delta \ltimes SO^+(1,3)`,
   with Weyl's complete reducibility proved for $`\mathfrak{sl}(2,\mathbb{C})`,
   $`SL(2,\mathbb{C})`, and compact groups;
 * *Double cover & Pauli's theorem:* $`\det(x_\mu\sigma^\mu) = \langle x, x\rangle`
   gives $`SL(2,\mathbb{C}) \to SO^+(1,3)` and $`SU(2) \to SO(3)`, while Pauli's
   fundamental theorem and the $`16 = 4+6+4+2` Majorana Clifford decomposition
   are verified constructively;
 * *Wigner, orbits & Mackey:* Wigner's symmetry theorem, the full orbit
   classification of $`SL(2,\mathbb{C})` on momentum space, and Mackey's
   imprimitivity theorem (discrete correspondence + continuous induced system)
   are verified;
 * *CPT, harmonic analysis & localization:* CPT invariance of the general
   covariant Dirac mass Hamiltonian, Majorana–Fourier unitarity, spherical Bessel
   ODEs and $`l = 0` Plancherel, and the $`[i\gamma^0, (i\gamma^i)(i\gamma^0)] \neq 0`
   localization obstruction are verified.

:::paragraph
_Honest boundaries._ Three analytic extensions remain prose following the
manuscript: the measure-theoretic converse of Mackey's imprimitivity theorem over
continuous bases such as $`\mathbb{R}^3`; the extension of spherical Plancherel
from $`l = 0` on odd Schwartz profiles to $`l \ge 1` and all of
$`L^2((0,\infty), r^2\,dr)`; and the spinor-frame / dressed-spin geometry on
$`\mathbb{R}^3 \times \operatorname{Pin}(3,1)` together with the spacelike
vanishing of the causality propagator $`\Delta(x)`.
:::
