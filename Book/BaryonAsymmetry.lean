import VersoManual

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "Cosmological Amplification of the Matter/Radiation Ratio" =>
%%%
tag := "baryon-asymmetry"
%%%

# Orientation and Status

:::paragraph
The formal result in this chapter is the Friedmann–Robertson–Walker (FRW)
scaling calculation: matter and radiation energy densities obey the stated
power laws forced by the continuity equation, and their ratio grows linearly
with the cosmological scale factor $`a`. The origin and observed magnitude of
the baryon asymmetry are physical model questions, not consequences of this
kinematic calculation alone.
:::

:::paragraph
In Part X (Finite Non-Invertibility and Cosmological Scaling), this is the
cosmological application — the place the scaling thread connects to the gravity
thread, via the flat-FLRW continuity law and the Teleparallel Equivalent of General
Relativity (TEGR) divergence identity used in
{ref "diffeomorphisms-gravity"}[Diffeomorphisms and Gravity] and
{ref "starobinsky-scalaron"}[the Starobinsky scalaron chapter]. Infinite-space
irreversibility, uncountable null sets, and infinite-sequence SLLN now sit in
{ref "part-appendices"}[Appendices]. The route: a small asymmetry amplified; the FRW
scaling of densities; the linear growth of the matter/radiation ratio; a quantitative
cosmological amplification estimate; the flat-FLRW Ricci scalar and TEGR divergence
identity; and the closing caution that amplification is not an explanation of the origin.
:::

:::paragraph
The FRW continuity equations and ratio-growth theorems are verified in
`BookProof/ChapterBaryonAsymmetry.lean` (namespace
`BookProof.ChapterBaryonAsymmetry`).
:::

# A Small Asymmetry, Amplified

In its chapter on entropy and irreversible time-evolution, the source manuscript
turns to *baryon asymmetry*: why the observable universe contains matter but
almost no antimatter. The physical argument is that a tiny CP-violating
asymmetry in the early universe is "much amplified by the expansion of the
Universe." This chapter isolates the clean, self-contained mathematical core of
that amplification: the classical FRW scaling of perfect-fluid energy densities,
and the fact that the *matter-to-radiation ratio grows in proportion to the
scale factor of the Universe*.

# FRW Scaling of the Densities

Let $`a > 0` be the dimensionless cosmological *scale factor* (with present-day
value $`a = 1`). A perfect fluid with equation of state $`p = w\rho` has an
energy density that dilutes as the Universe expands. In terms of cosmic time,
energy conservation reads $`\dot\rho + 3H(1+w)\rho = 0` where $`H = \dot a/a`.
Rewriting $`\frac{d}{dt} = \dot a\frac{d}{da} = a H\frac{d}{da}` eliminates
$`H` and yields the scale-factor continuity equation

$$`a\,\rho'(a) + 3(1+w)\,\rho(a) = 0.`

Its positive solutions are the power laws $`\rho(a) \propto a^{-3(1+w)}`:

 * *Pressureless matter* ($`w = 0`, dust) dilutes purely with the expanding
   spatial volume: $`\rho_m(a) = \rho_{m0}/a^3`.
 * *Radiation* ($`w = 1/3`) dilutes one power faster: $`\rho_r(a) = \rho_{r0}/a^4`,
   with three powers from spatial volume dilution and one extra power from the
   cosmological redshift of each photon's energy/momentum.

Both scaling laws are verified by direct differentiation against the FRW
continuity equation:

```
#check @BookProof.ChapterBaryonAsymmetry.matter_satisfies_continuity
#check @BookProof.ChapterBaryonAsymmetry.radiation_satisfies_continuity
```

# The Ratio Grows Like the Scale Factor

Dividing the two scaling laws cancels the common $`a^{-3}` volume dilution and
leaves a single factor of $`a`:

$$`\frac{\rho_m(a)}{\rho_r(a)} = \frac{\rho_{m0}/a^3}{\rho_{r0}/a^4} = \frac{\rho_{m0}}{\rho_{r0}}\, a.`

```
#check @BookProof.ChapterBaryonAsymmetry.matterRadiationRatio_eq
```

For positive present-day densities $`\rho_{m0}, \rho_{r0} > 0`, the ratio is
strictly increasing on $`(0,\infty)` and diverges linearly as $`a \to +\infty`:

```
#check @BookProof.ChapterBaryonAsymmetry.matterRadiationRatio_strictMonoOn
#check @BookProof.ChapterBaryonAsymmetry.matterRadiationRatio_tendsto_atTop
```

This unbounded linear growth in $`a` is the precise kinematic sense in which
expansion amplifies matter relative to radiation.

# Quantitative Amplification from the Early Universe

The verified identity `matterRadiationRatio_eq` lets us read off the amplification
factor directly from redshift ratios: between any earlier epoch with scale
factor $`a_{\mathrm{init}}` and today ($`a_{\mathrm{today}} = 1`), the
matter-to-radiation energy ratio increases by

$$`\frac{(\rho_m/\rho_r)_{\mathrm{today}}}{(\rho_m/\rho_r)_{\mathrm{init}}} = \frac{a_{\mathrm{today}}}{a_{\mathrm{init}}} = 1 + z_{\mathrm{init}}.`

Concretely, in standard cosmology, matter–radiation equality occurs at redshift
$`z_{\mathrm{eq}} \approx 3400`, meaning

$$`\frac{a_{\mathrm{today}}}{a_{\mathrm{eq}}} \approx 3400.`

Thus between matter–radiation equality and the present day alone, the
matter/radiation energy ratio has grown by a factor of roughly $`3400` (from
$`\rho_m/\rho_r = 1` at equality to $`\rho_m/\rho_r \approx 3400` today). Going
farther back to Big Bang nucleosynthesis ($`z \sim 10^9`) gives an amplification
factor of $`\sim 10^9`, and back to the electroweak scale ($`T \sim 100\,\mathrm{GeV}`,
$`a_{\mathrm{today}}/a_{\mathrm{EW}} \sim 10^{15}`) gives $`\sim 10^{15}` (up to
changes in the effective number of relativistic species). A tiny primordial
matter excess that was energetically negligible in the radiation-dominated era
inevitably comes to dominate the energy density once the universe expands past
equality.

# Connection to Flat-FLRW Dynamics and the TEGR Equivalence

The continuity equation $`a\,\rho'(a) + 3(1+w)\rho(a) = 0` sits inside the same
flat-FLRW kinematics ($`ds^2 = -dt^2 + a(t)^2\,d\mathbf{x}^2`, Hubble parameter
$`H = \dot a/a`, tetrad determinant $`e = \det(e_\mu{}^a) = a^3`) used across
the gravity chapters ({ref "diffeomorphisms-gravity"}[Diffeomorphisms and
Gravity], {ref "starobinsky-scalaron"}[Starobinsky Scalaron]). Since
$`\dot H = \ddot a/a - H^2`, the flat-FLRW Ricci scalar is

$$`R = 6\!\left(\frac{\ddot a}{a} + \frac{\dot a^2}{a^2}\right) = 6(\dot H + 2H^2).`

In the Teleparallel Equivalent of General Relativity (TEGR), the curvature scalar
$`R` differs from the torsion scalar by a pure boundary divergence $`B`. On a
flat FLRW background ($`e = a^3`), that boundary term is

$$`B = \frac{1}{a^3}\frac{d}{dt}(6a^3 H) = \frac{6(3a^2\dot a H + a^3\dot H)}{a^3} = 6(\dot H + 3H^2).`

Under the sign convention $`T = +6H^2` for the torsion scalar, the two scalars
satisfy

$$`R = -T + B = -6H^2 + 6(\dot H + 3H^2) = 6(\dot H + 2H^2),`

so $`eR = -eT + \frac{d}{dt}(6a^3 H)`. (In the opposite sign convention
$`T_{\mathrm{book}} = -6H^2` used in the vielbein gravity chapters, the same
boundary term $`B = 6(\dot H + 3H^2)` gives $`R = T_{\mathrm{book}} + B`, i.e.
$`eR = e\,T_{\mathrm{book}} + \text{divergence}`.) In either convention, the
$`\dot H` term sits entirely inside the total time derivative $`\frac{d}{dt}(6a^3 H)`
and drops out of the field equations, yielding the same first Friedmann equation
$`3H^2 = 8\pi G\rho` alongside the continuity equation verified in Lean above.
(Note that `BookProof/ChapterBaryonAsymmetry.lean` formalizes the FRW continuity
and ratio-scaling theorems; the flat-FLRW Ricci/TEGR divergence identity above
is a classical calculus check connecting this chapter to the gravity thread.)

# A Caution: Amplification Is Not Explanation of the Origin

It is worth keeping the two claims separate. What is proved here — and what the
manuscript's argument uses — is that *if* a small matter excess exists, cosmic
expansion amplifies the matter-to-radiation energy ratio linearly in $`a`. That
is a clean, verified statement about FRW kinematics.

What is *not* supplied by this chapter is the *origin* or *magnitude* of the
baryon-to-photon asymmetry itself: the manuscript turns to CP violation in the
Standard Model for that, and notes that the Standard Model's CP asymmetry is too
small to match observation within standard cosmology unless either high-energy
physics beyond the Standard Model enters or the cosmological expansion history
differs. The verified mathematics stops at the $`a`-linear amplification of
$`\rho_m/\rho_r`; the microphysical generation of the initial imbalance is
physics beyond it.

# Summary

From the FRW continuity equation $`a\,\rho'(a) + 3(1+w)\rho(a) = 0`, pressureless
matter ($`w = 0`) dilutes as $`a^{-3}` and radiation ($`w = 1/3`) dilutes as
$`a^{-4}` (`matter_satisfies_continuity`, `radiation_satisfies_continuity`).
Consequently, the matter-to-radiation ratio grows strictly monotonically and
linearly with the scale factor, $`\rho_m(a)/\rho_r(a) = (\rho_{m0}/\rho_{r0})a`
(`matterRadiationRatio_eq`, `matterRadiationRatio_tendsto_atTop`), giving an
amplification of $`a_{\mathrm{today}}/a_{\mathrm{eq}} \approx 3400` since
matter–radiation equality. The same flat-FLRW kinematics has Ricci scalar
$`R = 6(\dot H + 2H^2)` and TEGR boundary divergence
$`B = \frac{1}{a^3}\frac{d}{dt}(6a^3 H) = 6(\dot H + 3H^2)`, linking this
cosmological scaling directly to the gravity thread.
