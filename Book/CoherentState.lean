import VersoManual

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "The Coherent State of Attention" =>
%%%
tag := "coherent-state-attention"
%%%

# Orientation and Status

:::paragraph
The Softmax attention mechanism of the Transformer is usually introduced as an
engineering trick: a dot product measures compatibility between a query and a key,
and the exponential Softmax squashes those scores into a probability distribution.
This chapter shows that the trick is not arbitrary. When the objects being
measured are *coherent states*—the most classical-like states of a quantum
harmonic oscillator—the Softmax function and the quantum Born rule are the
*same equation*. The classical sharpness of attention is the natural
consequence of measuring the overlap of Gaussian wave-packets in a quantum
phase space.
:::

:::paragraph
This chapter closes Part IX by bridging the probability-theoretic core of the
book to machine learning. It reuses the tools already formalized in the
{ref "born-reproduces"}[Born-rule chapter] (a probability distribution is the
squared modulus of a wave-function), the {ref "free-field"}[free-field chapter]
(the Gaussian as the canonical rotation-invariant prior), and the
{ref "aligned-deep-learning"}[deep-learning chapter] (Bayesian updating as the
collapse of a posterior).
:::

:::paragraph
Every algebraic, geometric, statistical-mechanical, and coherent-state identity
presented here is formalized in `BookProof`. In particular, both the coherent-state
Softmax–Born identity (for real and complex parameters) and the thermal
temperature law $`\tau = \bar n + \tfrac12` are proved: the temperature identity
is established statistically via Bose–Einstein and maximum-entropy laws, in phase
space via Gaussian quadrature convolution (`BookProof/ChapterDisplacedThermalOverlap.lean`
and `BookProof/ChapterDisplacedThermalMulti.lean`), and in occupation-number
coordinates via thermal–coherent fidelity
(`BookProof/Attention/ChapterCoherentThermalFidelity.lean`). What remains outside
the formal layer is only the construction of displaced thermal states as
trace-class density operators on an infinite-dimensional bosonic Fock space and
the operator-valued Uhlmann fidelity between them.
:::

:::paragraph
The route moves from the sharpness-versus-flatness divergence, wave-packet
geometry, and the Softmax–Born identity through five thematic parts:
(1) temperature, thermal fidelity, and the statistical mechanics of Softmax;
(2) symmetries, positional geometry, and QK/OV circuits; (3) masking, sparsity,
sinks, and streaming; (4) concentration, mixing, and deep residual dynamics; and
(5) multi-head mixtures, informational superposition, observable operators, and
the Bayesian cascade.
:::

# The Divergence: Classical Sharpness versus Quantum Flatness

:::paragraph
For years, a natural proposal for "quantum attention" was to treat the dot
product $`q \cdot k` as a probability *amplitude* and apply Born's rule—the
normalized squared modulus:
:::

$$`P(q \to k) = \frac{|q \cdot k|^2}{\sum_j |q \cdot k_j|^2}.`

:::paragraph
This behaves quite differently from Softmax. Squaring creates a flat, polynomial
curve that spreads probability across many tokens; exponentiating
$`e^{q \cdot k}` creates a sharp, winner-takes-all distribution. The dichotomy
rests on a single assumption: that a word is a classical *point*. If instead a
word is a *wave-packet*, the two regimes coincide.
:::

:::paragraph
Both halves of the dichotomy, and the resolution, are theorems.
`ampBorn_smul_query` is the flatness: the amplitude-squared rule is unchanged
when the query is amplified by any nonzero factor, so it has no temperature to
lower. `softmax_smul_query` says that amplifying the query in Softmax *is* a
change of inverse temperature; `scoreSoftmax_zero` is the flat extreme (at
$`\beta = 0` Softmax is uniform); and `tendsto_scoreSoftmax_max` /
`tendsto_scoreSoftmax_ne` are the sharp extreme: with a strictly best-aligned
key, its weight tends to $`1` and all others to $`0` as $`\beta \to \infty`.
Finally `tendsto_coherentBorn_smul_query` is the reconciliation: on *coherent*
states the Born rule is Softmax, so—unlike the naive amplitude-squared rule—it
sharpens exponentially under amplification:
:::

```
#check @BookProof.ChapterSoftmaxSharpness.ampBorn
#check @BookProof.ChapterSoftmaxSharpness.ampBorn_smul_query
#check @BookProof.ChapterSoftmaxSharpness.softmax_smul_query
#check @BookProof.ChapterSoftmaxSharpness.scoreSoftmax_zero
#check @BookProof.ChapterSoftmaxSharpness.tendsto_scoreSoftmax_max
#check @BookProof.ChapterSoftmaxSharpness.tendsto_scoreSoftmax_ne
#check @BookProof.ChapterSoftmaxSharpness.tendsto_coherentBorn_smul_query
#check @BookProof.ChapterSoftmaxSharpness.tendsto_coherentBorn_smul_query_ne
```

# The Geometry of the Wave-packet

:::paragraph
Map the latent space of the network onto a Bosonic Fock space and represent each
query and key as the parameter of a *coherent state* $`|q\rangle, |k\rangle`—a
localized wave-packet, the "most classical" quantum state. The overlap of two
coherent states is Gaussian:
:::

$$`\langle q | k \rangle = \exp\!\Big(-\tfrac12 |q|^2 - \tfrac12 |k|^2 + q \cdot k\Big).`

:::paragraph
The baseline magnitudes $`|q|^2, |k|^2` pull the amplitude down; their alignment
$`q \cdot k` pushes it up. This is the *reproducing kernel* of the
Bargmann–Fock space.
:::

:::paragraph
For real coherent-state parameters this is a theorem. `coherentOverlap` is the
overlap; `coherentOverlap_eq` is its explicit coordinate formula;
`coherentOverlap_eq_gaussian` records that the two baseline penalties and the
alignment reward recombine into minus one half the squared distance, so the
kernel is the Gaussian $`\exp(-\|q-k\|^2/2)`; and `coherentOverlap_self` is
the normalization $`\langle q|q\rangle = 1` of a coherent state (with
`coherentOverlap_unit` the unit-parameter special case). The overlap is always
strictly positive, never exceeds one, and equals one exactly on the diagonal:
:::

```
#check @BookProof.ChapterCoherentOverlap.coherentOverlap
#check @BookProof.ChapterCoherentOverlap.coherentOverlap_eq
#check @BookProof.ChapterCoherentOverlap.coherentOverlap_eq_gaussian
#check @BookProof.ChapterCoherentOverlap.coherentOverlap_pos
#check @BookProof.ChapterCoherentOverlap.coherentOverlap_le_one
#check @BookProof.ChapterCoherentOverlap.coherentOverlap_self
#check @BookProof.ChapterCoherentOverlap.coherentOverlap_unit
#check @BookProof.ChapterCoherentOverlap.coherentOverlap_eq_one_iff
```

:::paragraph
The genuine Bargmann kernel takes *complex* coherent-state parameters, where
the overlap acquires a phase $`\exp(i\,\operatorname{Im}\langle q,k\rangle)`.
`coherentOverlapC` is the complex kernel; `coherentOverlapC_eq_modulus_mul_phase`
factors it into a positive real Gaussian modulus times a pure phase, and
`norm_coherentOverlapC` computes the modulus. The real theory above is the
restriction of the complex one to real parameters (`coherentOverlapC_ofReal`):
:::

```
#check @BookProof.ChapterCoherentOverlapComplex.coherentOverlapC
#check @BookProof.ChapterCoherentOverlapComplex.coherentOverlapC_eq_sum
#check @BookProof.ChapterCoherentOverlapComplex.coherentOverlapC_eq_modulus_mul_phase
#check @BookProof.ChapterCoherentOverlapComplex.norm_coherentOverlapC
#check @BookProof.ChapterCoherentOverlapComplex.coherentOverlapC_self
#check @BookProof.ChapterCoherentOverlapComplex.norm_coherentOverlapC_le_one
#check @BookProof.ChapterCoherentOverlapComplex.coherentOverlapC_ofReal
```

:::paragraph
The geometric reading—that a key is a wave-packet and the query interrogates
packets by *proximity*—is also verified. `neg_two_mul_log_coherentOverlap`
shows that the kernel gives a lossless readout of distance,
$`-2\log\langle q|k\rangle = \|q-k\|^2`, and `coherentOverlap_le_iff_dist_le`
shows the overlap decreases strictly with distance. Consequently the Born weight
is a Softmax over minus the squared distances (`bornWeight_eq_scoreSoftmax_neg_dist_sq`,
with no unit-norm hypothesis on the keys, since squared distance absorbs the key
norms), and the nearest key receives the largest attention:
:::

```
#check @BookProof.ChapterCoherentGeometry.neg_two_mul_log_coherentOverlap
#check @BookProof.ChapterCoherentGeometry.coherentOverlap_le_iff_dist_le
#check @BookProof.ChapterCoherentGeometry.coherentOverlap_lt_iff_dist_lt
#check @BookProof.ChapterCoherentGeometry.bornNumer_eq_exp_neg_dist_sq
#check @BookProof.ChapterCoherentGeometry.bornWeight_eq_scoreSoftmax_neg_dist_sq
#check @BookProof.ChapterCoherentGeometry.bornWeight_le_iff_dist_le
#check @BookProof.ChapterCoherentGeometry.bornWeight_max_of_nearest
#check @BookProof.ChapterCoherentGeometry.bornWeight_lt_of_nearest
```

# Softmax Is the Born Rule on Coherent States

:::paragraph
Apply the Born rule to the overlap. Squaring the exponential multiplies its
exponent by two, and the laws of exponents split the result into three factors:
:::

$$`|\langle q | k \rangle|^2 = \exp(-|q|^2)\cdot\exp(-|k|^2)\cdot\exp(2\,q \cdot k).`

:::paragraph
Normalizing across the keys completes the Born rule. The term $`\exp(-|q|^2)` is
constant across the row and cancels between numerator and denominator. In
normalized Transformers (LayerNorm, RMSNorm, or hyperspherical projection), each
$`\exp(-|k_j|^2)` is also constant across keys and factors out too. What
remains is exactly Softmax attention:
:::

$$`\text{Attention Weight} = \frac{\exp(2\,q \cdot k_j)}{\sum_l \exp(2\,q \cdot k_l)}.`

:::paragraph
This is a finite algebraic identity about Gaussians and normalization.
`coherentBorn_sq_eq` is the three-factor split; `bornWeight` is the normalized
squared overlap and `softmax` the attention weight at inverse temperature
$`\beta`; `bornWeight_sum_one` and `softmax_sum_one` say each is a probability
distribution over the keys. `coherentBorn_cancel_q` cancels the query factor,
and `coherentBorn_eq_softmax` proves that under constant key norm the two
distributions are *equal* at inverse temperature $`2`:
:::

```
#check @BookProof.ChapterSoftmaxBorn.coherentBorn_sq_eq
#check @BookProof.ChapterSoftmaxBorn.bornWeight_sum_one
#check @BookProof.ChapterSoftmaxBorn.softmax_sum_one
#check @BookProof.ChapterSoftmaxBorn.coherentBorn_cancel_q
#check @BookProof.ChapterSoftmaxBorn.coherentBorn_eq_softmax
#check @BookProof.ChapterSoftmaxBorn.coherentBorn_eq_softmax_of_unit_keys
#check @BookProof.ChapterSoftmaxBorn.coherentBorn_temperature_half
```

:::paragraph
The same headline holds for complex coherent-state parameters, where the phase
drops out cleanly: squaring a modulus discards the Bargmann phase and leaves
the real part $`\operatorname{Re}\langle q, k_j\rangle` as the attention logit:
:::

```
#check @BookProof.ChapterCoherentOverlapComplex.bornNumerC_eq
#check @BookProof.ChapterCoherentOverlapComplex.bornWeightC_sum_one
#check @BookProof.ChapterCoherentOverlapComplex.coherentBornC_cancel_q
#check @BookProof.ChapterCoherentOverlapComplex.coherentBornC_eq_softmax
#check @BookProof.ChapterCoherentOverlapComplex.coherentBornC_eq_softmax_of_unit_keys
#check @BookProof.ChapterCoherentOverlapComplex.bornWeightC_phase_invariant
#check @BookProof.ChapterCoherentOverlapComplex.bornWeightC_ofReal
```

:::paragraph
The two underlying ingredients—rotation-invariant Gaussian priors and Born-rule
normalization—connect directly to the free-field and Born-rule chapters:
:::

```
#check @BookProof.ChapterFreeFieldGaussian.stdGaussian_map_linearIsometryEquiv
#check @BookProof.ChapterEulerNState.euler_reproduces
#check @BookProof.ChapterBornPhaseFiber.born_fiber_complex
```

:::paragraph
Between the temperature extremes, measurement obeys a rigid order structure.
`scoreSoftmax_shift` expresses gauge invariance under shifting all scores by a
constant (the abstract form of cancelling $`e^{-|q|^2}`), so only score
*differences* are physical. At any positive inverse temperature, Softmax is
strictly monotone in the score, preserving the argmax identically across
temperatures:
:::

```
#check @BookProof.ChapterSoftmaxOrder.scoreSoftmax_sum_one
#check @BookProof.ChapterSoftmaxOrder.scoreSoftmax_le_one
#check @BookProof.ChapterSoftmaxOrder.scoreSoftmax_shift
#check @BookProof.ChapterSoftmaxOrder.scoreSoftmax_le_iff
#check @BookProof.ChapterSoftmaxOrder.scoreSoftmax_lt_iff
#check @BookProof.ChapterSoftmaxOrder.scoreSoftmax_inj_iff
#check @BookProof.ChapterSoftmaxOrder.scoreSoftmax_argmax
#check @BookProof.ChapterSoftmaxOrder.scoreSoftmax_const
#check @BookProof.ChapterSoftmaxOrder.softmax_le_iff_inner_le
```

# Temperature, Thermal Fidelity, and Statistical Mechanics of Softmax

## Thermal Occupation, Bose–Einstein Law, and Maximum Entropy

:::paragraph
In standard Transformers, dot products are scaled by an inverse temperature
$`\beta = 1/\tau` (the derivation above produced $`\beta = 2`, or baseline
temperature $`\tau = 0.5`). The manuscript interprets this in two regimes. In
the *pure quantum* regime, wave-packet variance is set by the zero-point limit;
in the *thermodynamic* regime—a displaced thermal state at temperature $`T > 0`
with $`\bar n` background thermal bosons—the bath adds thermal variance on top
of the vacuum zero-point energy:
:::

$$`\tau = \bar n + \tfrac12.`

:::paragraph
The $`\tfrac12` is the zero-point energy of the vacuum. On the occupation-number
side, the thermal law $`\Pr(n) \propto (\bar n/(\bar n + 1))^n` is a normalized
probability distribution with mean $`\bar n` and variance $`\bar n + \bar n^2`,
collapsing to $`\tau = 1/2` at $`\bar n = 0`:
:::

```
#check @BookProof.ChapterCoherentTemperature.thermalProb
#check @BookProof.ChapterCoherentTemperature.thermalProb_tsum_one
#check @BookProof.ChapterCoherentTemperature.thermalProb_mean
#check @BookProof.ChapterCoherentTemperature.thermalProb_second_moment
#check @BookProof.ChapterCoherentTemperature.thermalProb_variance
#check @BookProof.ChapterCoherentTemperature.thermalTemperature_eq_mean_add_half
#check @BookProof.ChapterCoherentTemperature.thermalTemperature_vacuum
#check @BookProof.ChapterCoherentTemperature.half_lt_thermalTemperature
```

:::paragraph
Comparing against a pure coherent state makes the bath's extra noise precise:
the occupation law of a coherent state is the Poisson law
$`p(n) = e^{-\lambda}\lambda^n/n!`, whose variance equals its mean $`\lambda`
(`coherentOccupation_variance`), strictly below the thermal variance
$`\bar n + \bar n^2` at equal mean occupation (`coherent_variance_lt_thermal_variance`).
Moreover, $`\tau = \bar n + \tfrac12` is the exact expectation of the harmonic
oscillator energy observable $`n + \tfrac12`:
:::

```
#check @BookProof.ChapterCoherentOccupation.coherentOccupation
#check @BookProof.ChapterCoherentOccupation.coherentOccupation_eq_poissonPMFReal
#check @BookProof.ChapterCoherentOccupation.coherentOccupation_tsum_one
#check @BookProof.ChapterCoherentOccupation.coherentOccupation_mean
#check @BookProof.ChapterCoherentOccupation.coherentOccupation_second_moment
#check @BookProof.ChapterCoherentOccupation.coherentOccupation_variance
#check @BookProof.ChapterCoherentOccupation.coherentOccupation_energy
#check @BookProof.ChapterCoherentOccupation.thermalOccupation_energy
#check @BookProof.ChapterCoherentOccupation.thermalTemperature_eq_energy_expectation
#check @BookProof.ChapterCoherentOccupation.coherent_variance_lt_thermal_variance
```

:::paragraph
Writing $`x = \hbar\omega/kT` for the dimensionless inverse physical temperature,
the mean occupation is the Bose–Einstein function $`\bar n(x) = 1/(e^x - 1)`,
the level probabilities are the Boltzmann–Gibbs weights $`(1 - e^{-x})e^{-nx}`,
and the attention temperature takes the closed form
$`\tau(x) = \bar n(x) + \tfrac12 = \tfrac12\coth(x/2)`, cooling smoothly to the
vacuum floor $`\tfrac12`:
:::

```
#check @BookProof.ChapterBoseEinstein.boseEinstein
#check @BookProof.ChapterBoseEinstein.thermalRatio_boseEinstein
#check @BookProof.ChapterBoseEinstein.thermalProb_boseEinstein
#check @BookProof.ChapterBoseEinstein.boseEinstein_mean
#check @BookProof.ChapterBoseEinstein.boseEinstein_strictAntiOn
#check @BookProof.ChapterBoseEinstein.thermalTemperature_boseEinstein
#check @BookProof.ChapterBoseEinstein.thermalTemperature_boseEinstein_eq_coth
#check @BookProof.ChapterBoseEinstein.tendsto_thermalTemperature_boseEinstein
```

:::paragraph
Among all occupation distributions with fixed mean $`\bar n`, the thermal
geometric law uniquely maximizes Shannon entropy (`shannonEntropy_le_thermalEntropy`),
and rewriting it via its decay ratio $`r` confirms the energy floor $`\ge \tfrac12`:
:::

```
#check @BookProof.ChapterThermalMaxEntropy.thermalEntropy
#check @BookProof.ChapterThermalMaxEntropy.thermalEntropy_eq
#check @BookProof.ChapterThermalMaxEntropy.thermalEntropy_boseEinstein
#check @BookProof.ChapterThermalMaxEntropy.gibbs_pointwise
#check @BookProof.ChapterThermalMaxEntropy.shannonEntropy_le_thermalEntropy
#check @BookProof.ChapterThermalTemperatureCore.geometricOccupancy
#check @BookProof.ChapterThermalTemperatureCore.geometricOccupancy_mean
#check @BookProof.ChapterThermalTemperatureCore.geometricOccupancy_variance
#check @BookProof.ChapterThermalTemperatureCore.half_integer_floor
#check @BookProof.ChapterThermalTemperatureCore.thermal_temperature_eq_mean_half
```

## Displaced Thermal Overlaps and Thermal–Coherent Fidelity

:::paragraph
Where does $`\tau = \bar n + \tfrac12` come from geometrically and in Fock
coordinates? Two complementary derivations are formalized. First, in phase
space, a displaced thermal quadrature state is the convolution of vacuum
zero-point noise (variance $`\tfrac12`) with thermal noise (variance $`\bar n`),
recentered at displacement $`a`. Convolution adds variances, giving width
$`\tau = \bar n + \tfrac12`:
:::

```
#check @BookProof.ChapterDisplacedThermalOverlap.displacedThermal
#check @BookProof.ChapterDisplacedThermalOverlap.thermal_plus_zeroPoint_conv
#check @BookProof.ChapterDisplacedThermalOverlap.displacedThermal_mean
#check @BookProof.ChapterDisplacedThermalOverlap.displacedThermal_variance
```

:::paragraph
The overlap of two displaced thermal quadrature states is then the Gaussian
$`\exp(-(a-b)^2/(4\tau))/\sqrt{4\pi\tau}`, so normalizing overlaps across keys
reproduces Softmax *exactly* at inverse temperature $`\beta = 1/(4\tau)`—which
is maximal at the vacuum and falls monotonically as the bath heats up:
:::

```
#check @BookProof.ChapterDisplacedThermalOverlap.dtOverlap_eq
#check @BookProof.ChapterDisplacedThermalOverlap.dtOverlap_pos
#check @BookProof.ChapterDisplacedThermalOverlap.dtOverlap_lt_of_dist_lt
#check @BookProof.ChapterDisplacedThermalOverlap.inverseTemperature
#check @BookProof.ChapterDisplacedThermalOverlap.inverseTemperature_zero
#check @BookProof.ChapterDisplacedThermalOverlap.inverseTemperature_strictAnti
#check @BookProof.ChapterDisplacedThermalOverlap.dtBorn_eq_softmax
#check @BookProof.ChapterDisplacedThermalOverlap.dtBorn_temperature_coth
```

:::paragraph
Across $`n` independent modes, the overlap factorizes into the Euclidean
squared distance $`\|a - b\|^2`, reproducing multi-mode Softmax attention at
$`\beta = 1/(4\tau)` and recovering the pure coherent-state Born weights at
$`\bar n = 0` after the standard $`\sqrt{2}` quadrature-to-coherent rescaling:
:::

```
#check @BookProof.ChapterDisplacedThermalMulti.dtOverlapMulti_eq_integral
#check @BookProof.ChapterDisplacedThermalMulti.dtOverlapMulti_eq
#check @BookProof.ChapterDisplacedThermalMulti.dtOverlapMulti_pos
#check @BookProof.ChapterDisplacedThermalMulti.dtBornMulti_eq_softmax
#check @BookProof.ChapterDisplacedThermalMulti.dtBornMulti_vacuum_eq_bornWeight
```

:::paragraph
Second, the zero-point half need not be posited via a phase-space convolution at
all—it follows directly in Fock occupation numbers from *fidelity*. For pure
coherent states, the fidelity $`|\langle q|k\rangle|^2 = e^{-\|q-k\|^2}` is
the normalized Born numerator of attention:
:::

```
#check @BookProof.ChapterCoherentFidelity.fidelityC
#check @BookProof.ChapterCoherentFidelity.fidelityC_eq_exp_neg_dist_sq
#check @BookProof.ChapterCoherentFidelity.fidelityC_symm
#check @BookProof.ChapterCoherentFidelity.fidelityC_eq_one_iff
#check @BookProof.ChapterCoherentFidelity.fidelityC_translation_invariant
#check @BookProof.ChapterCoherentFidelity.bornWeightC_eq_fidelity_normalized
```

:::paragraph
Pairing the coherent state's Poisson occupation probabilities against the bath's
geometric ones computes the thermal–coherent fidelity
$`\langle\beta|\rho_{\mathrm{th}}(\bar n)|\beta\rangle` at intensity
$`\lambda = \|\beta\|^2` in closed form:
:::

$$`\langle\beta|\rho_{\mathrm{th}}(\bar n)|\beta\rangle = \frac{e^{-\lambda/(\bar n+1)}}{\bar n+1}.`

:::paragraph
At $`\bar n = 0`, this coincides with the coherent-state fidelity of width
$`1 = \tfrac12 + \tfrac12`, pinning the coherent probe's own width at
$`\tfrac12`. Subtracting that probe width from the total thermal–coherent width
$`\bar n + 1` leaves the thermal state's width $`\tau = \bar n + \tfrac12`—in
exact agreement with the Gaussian phase-space model (`dtOverlap_coherentParameter`):
:::

```
#check @BookProof.ChapterCoherentThermalFidelity.coherentThermalFidelity
#check @BookProof.ChapterCoherentThermalFidelity.coherentThermalFidelity_eq
#check @BookProof.ChapterCoherentThermalFidelity.coherentThermalFidelity_vacuum_eq_fidelityC
#check @BookProof.ChapterCoherentThermalFidelity.fidelityC_width
#check @BookProof.ChapterCoherentThermalFidelity.coherentThermalFidelity_width_eq
#check @BookProof.ChapterCoherentThermalFidelity.thermalTemperature_eq_fidelity_width_sub_coherent_half
#check @BookProof.ChapterCoherentThermalFidelity.dtOverlap_coherentParameter
```

:::paragraph
*Scope boundary.* The Gaussian quadrature model and the Fock occupation-number
calculation establish $`\tau = \bar n + \tfrac12` in finite/diagonal coordinates;
constructing displaced thermal states as trace-class density operators on an
infinite-dimensional Fock space and proving their operator-valued Uhlmann
fidelity remains outside this finite-mode layer.
:::

## Fluctuation–Response, Free Energy, and Bregman Convexity

:::paragraph
Once $`\beta` is a physical inverse temperature, differentiating the partition
function $`Z(\beta) = \sum_j e^{\beta s_j}` recovers the full statistical
mechanics of Softmax. The first derivative of $`\log Z(\beta)` is the
attention-weighted mean score; the second is the score variance—so raising
$`\beta` increases mean alignment at a rate equal to the score variance:
:::

```
#check @BookProof.ChapterSoftmaxFluctuation.hasDerivAt_logPartition
#check @BookProof.ChapterSoftmaxFluctuation.hasDerivAt_scoreSoftmax
#check @BookProof.ChapterSoftmaxFluctuation.hasDerivAt_meanScore
#check @BookProof.ChapterSoftmaxFluctuation.varScore_eq_zero_iff
#check @BookProof.ChapterSoftmaxFluctuation.meanScore_monotone
```

:::paragraph
Why Softmax rather than another normalization? Among all distributions with a
prescribed mean alignment score, Softmax maximizes Shannon entropy and minimizes
the free energy $`\beta\langle s\rangle_p - H(p)`, attaining $`-\log Z(\beta)`:
:::

```
#check @BookProof.ChapterSoftmaxMaxEntropy.shannonEntropy_le_crossEntropy
#check @BookProof.ChapterSoftmaxMaxEntropy.shannonEntropy_scoreSoftmax
#check @BookProof.ChapterSoftmaxMaxEntropy.shannonEntropy_le_of_meanScore_eq
#check @BookProof.ChapterSoftmaxMaxEntropy.softmax_free_energy_le
#check @BookProof.ChapterSoftmaxMaxEntropy.softmax_free_energy_eq
```

:::paragraph
Differentiating $`H(\beta) = \log Z(\beta) - \beta\langle s\rangle_\beta`
gives $`dH/d\beta = -\beta\,\mathrm{Var}_\beta(s) \le 0` for $`\beta \ge 0`:
cooling an attention head monotonically destroys entropy along the path from
$`\log m` to $`0`:
:::

```
#check @BookProof.ChapterEntropyTemperature.attentionEntropy_eq
#check @BookProof.ChapterEntropyTemperature.hasDerivAt_attentionEntropy
#check @BookProof.ChapterEntropyTemperature.heatCapacity_nonneg
#check @BookProof.ChapterEntropyTemperature.attentionEntropy_antitoneOn
#check @BookProof.ChapterEntropyTemperature.attentionEntropy_le_log_card
```

:::paragraph
Comparing two temperatures gives the Bregman divergence of the log-partition
function,
$`\mathrm{KL}(p_\beta \| p_\gamma) = \log Z(\gamma) - \log Z(\beta) - (\gamma - \beta)\langle s\rangle_\beta`,
identifying the Fisher information with the score variance and showing that
$`\log Z(\beta)` is convex (strictly convex whenever two keys score differently)
and equals the Legendre transform of Shannon entropy:
:::

```
#check @BookProof.ChapterSoftmaxDivergence.klDiv
#check @BookProof.ChapterSoftmaxDivergence.klDiv_nonneg
#check @BookProof.ChapterSoftmaxDivergence.klDiv_scoreSoftmax
#check @BookProof.ChapterSoftmaxDivergence.logPartition_tangent_le
#check @BookProof.ChapterSoftmaxDivergence.fisherInformation_eq_varScore
#check @BookProof.ChapterLogPartitionConvex.hasDerivAt_deriv_logPartition
#check @BookProof.ChapterLogPartitionConvex.convexOn_logPartition
#check @BookProof.ChapterLogPartitionConvex.strictConvexOn_logPartition
#check @BookProof.ChapterLogPartitionConvex.logPartition_isGreatest
```

## Position-Space Wave-Packets, Free-Energy Bounds, and Temperature Calibration

:::paragraph
The reproducing kernel need not be posited abstractly: writing the coherent
state centered at $`a` as the normalized $`L^2(\mathbb{R})` Gaussian wave-packet
$`\psi_a(x) = \pi^{-1/4} e^{-(x-a)^2/2}`, its inner product with $`\psi_b` is
$`e^{-(a-b)^2/4}`, whose square recovers `coherentOverlap`:
:::

```
#check @BookProof.ChapterCoherentPositionSpace.gaussianPacket
#check @BookProof.ChapterCoherentPositionSpace.gaussianPacket_sq_integral
#check @BookProof.ChapterCoherentPositionSpace.gaussianPacket_inner
#check @BookProof.ChapterCoherentPositionSpace.gaussianPacket_inner_sq_eq_coherentOverlap
#check @BookProof.ChapterCoherentPositionSpace.packetBorn_eq_scoreSoftmax
```

:::paragraph
Moreover, $`\tfrac1\beta \log Z(\beta)` approximates the maximum score within
$`(\log m)/\beta`, while the odds of any two keys equal $`e^{\beta(s_i - s_j)}`.
Cooling helps the winner and hurts the loser monotonically, and if scores span at
most $`D`, the entropy remains at least $`\log m - \beta D`. Because entropy is
strictly decreasing in $`\beta` whenever scores are non-constant, every
achievable entropy uniquely calibrates an inverse temperature $`\beta`:
:::

```
#check @BookProof.ChapterAttentionFreeEnergy.le_logPartition
#check @BookProof.ChapterAttentionFreeEnergy.abs_logPartition_div_sub_le
#check @BookProof.ChapterAttentionFreeEnergy.sub_meanScore_le
#check @BookProof.ChapterAttentionFreeEnergy.tendsto_meanScore_atTop
#check @BookProof.ChapterAttentionTemperature.scoreSoftmax_odds
#check @BookProof.ChapterAttentionTemperature.scoreSoftmax_monotone_of_isMax
#check @BookProof.ChapterAttentionTemperature.scoreSoftmax_antitone_of_isMin
#check @BookProof.ChapterAttentionTemperature.inv_card_le_scoreSoftmax_of_isMax
#check @BookProof.ChapterAttentionTemperature.log_card_sub_le_shannonEntropy
#check @BookProof.ChapterAttentionCalibration.attentionEntropy_strictAntiOn
#check @BookProof.ChapterAttentionCalibration.exists_beta_attentionEntropy_eq
#check @BookProof.ChapterAttentionCalibration.existsUnique_beta_attentionEntropy_eq
```

# Symmetries, Positional Geometry, and Circuits

## Unitary Frame, Weyl Displacement, and Permutation Equivariance

:::paragraph
The Bargmann kernel depends only on norms and inner products, so it is invariant
under common unitary frame changes (including free harmonic evolution
$`\alpha \mapsto e^{-i\omega t}\alpha`: attention is a constant of motion) and
under common Weyl displacements of queries and keys: only relative phase-space
positions are physical. Discretely, permuting the key–value pairs permutes the
attention weights identically and leaves both the head output and Shannon
entropy invariant—a head reads its context as a *set*, not a list:
:::

```
#check @BookProof.ChapterCoherentDynamics.coherentOverlapC_isometry
#check @BookProof.ChapterCoherentDynamics.bornWeightC_isometry
#check @BookProof.ChapterCoherentDynamics.bornWeightC_evolution_const
#check @BookProof.ChapterCoherentDynamics.fidelityC_phaseRotate
#check @BookProof.ChapterCoherentDynamics.bornWeightC_translation_invariant
#check @BookProof.ChapterAttentionEquivariance.scoreSoftmax_perm
#check @BookProof.ChapterAttentionEquivariance.headOutput_perm
#check @BookProof.ChapterAttentionEquivariance.attentionOutput_perm
#check @BookProof.ChapterAttentionEquivariance.shannonEntropy_scoreSoftmax_perm
```

## Positional Encodings: Rotary, Sinusoidal, and ALiBi Locality

:::paragraph
How does sequence position enter without breaking translation symmetry? Rotary
positional encoding (RoPE) rotates the $`i`-th complex coordinate by
$`e^{i p \omega_i}`, which is unitary, additive in position, and makes the
query–key overlap depend solely on the offset $`b - a`. The classical sinusoidal
encoding has the same shift invariance (`peInner_eq_sum_cos`). Alternatively,
subtracting a linear distance penalty $`\gamma |i - j|` (ALiBi) produces
exponential decay in distance, bounding far-away attention mass and sliding-window
truncation error explicitly:
:::

```
#check @BookProof.ChapterRotaryPosition.norm_rotaryEncode
#check @BookProof.ChapterRotaryPosition.rotaryEncode_add
#check @BookProof.ChapterRotaryPosition.inner_rotaryEncode
#check @BookProof.ChapterRotaryPosition.coherentOverlapC_rotaryEncode
#check @BookProof.ChapterRotaryPosition.bornWeightC_rotaryEncode_shift
#check @BookProof.ChapterSinusoidalPosition.peInner_eq_sum_cos
#check @BookProof.ChapterSinusoidalPosition.peInner_self
#check @BookProof.ChapterSinusoidalPosition.scoreSoftmax_sinusoidal_shift
#check @BookProof.ChapterSinusoidalPosition.scoreSoftmax_sinusoidal_ge
#check @BookProof.ChapterAttentionLocality.scoreSoftmax_alibi_le
#check @BookProof.ChapterAttentionLocality.farMass_le
#check @BookProof.ChapterAttentionLocality.norm_headOutput_window_sub_le
```

## QK/OV Circuit Factorization, Rank Bottlenecks, and Normalization

:::paragraph
Mechanistically, the query and key matrices enter only through the bilinear
*QK circuit* $`W_Q^{\mathsf T}W_K`, and the value and output matrices enter
only through the *OV circuit* $`W_O W_V`—each carrying an exact $`GL(d)` gauge
symmetry and having rank at most the head dimension $`d`. Because the entire
$`m \times m` score table has rank at most $`d`, when $`d < m` no single head
can realize the identity routing matrix (`not_exists_scoreMatrix_one`). Meanwhile,
layer normalization centers and projects vectors onto the sphere of squared
radius $`d` (capping score spread at $`2d`), and dividing dot products by
$`\sqrt{d}` preserves unit mean-square score under random Rademacher queries so
that attention does not freeze as width grows:
:::

```
#check @BookProof.ChapterAttentionQKCircuit.qkScore_eq_bilinear
#check @BookProof.ChapterAttentionQKCircuit.qkScore_gauge
#check @BookProof.ChapterAttentionQKCircuit.scoreSoftmax_qkScore_gauge
#check @BookProof.ChapterAttentionQKCircuit.rank_qkMatrix_le
#check @BookProof.ChapterAttentionOVCircuit.mulVec_headOutput
#check @BookProof.ChapterAttentionOVCircuit.ovOutput_eq_headOutput
#check @BookProof.ChapterAttentionOVCircuit.ovOutput_gauge
#check @BookProof.ChapterAttentionOVCircuit.rank_ovMatrix_le
#check @BookProof.ChapterAttentionLowRank.rank_scoreMatrix_le
#check @BookProof.ChapterAttentionLowRank.not_exists_scoreMatrix_one
#check @BookProof.ChapterAttentionLowRank.exists_scoreMatrix_one_of_le
#check @BookProof.ChapterLayerNorm.sum_sq_layerNorm
#check @BookProof.ChapterLayerNorm.layerNorm_smul_pos
#check @BookProof.ChapterLayerNorm.layerNorm_layerNorm
#check @BookProof.ChapterLayerNorm.scoreSoftmax_layerNorm_ge
#check @BookProof.ChapterScaledDotProduct.rademacherMean_dot
#check @BookProof.ChapterScaledDotProduct.rademacherMean_dot_sq
#check @BookProof.ChapterScaledDotProduct.scoreSoftmax_scaled
#check @BookProof.ChapterScaledDotProduct.rademacherMean_scaledDot_sq_of_unit_entries
```

# Masking, Sparsity, Sinks, and Streaming

## Masking as Bayesian Conditioning and Learned Priors

:::paragraph
An attention mask (such as the causal mask $`\{l \le i\}`) restricts keys to an
admissible subset $`S`, which is literally *Bayesian conditioning*:
$`p(j \mid S) = p(j)/p(S)`, leaving odds among admissible keys unchanged and
composing masks idempotently. Similarly, adding a per-key bias to the logits is
equivalent to incorporating a *Bayesian prior* $`w_j` via
$`s_j \mapsto s_j + (\log w_j)/\beta`, recovering the normalized prior at
$`\beta = 0`:
:::

```
#check @BookProof.ChapterAttentionMasking.maskedSoftmax_sum_one
#check @BookProof.ChapterAttentionMasking.maskedSoftmax_eq_conditional
#check @BookProof.ChapterAttentionMasking.maskedSoftmax_odds
#check @BookProof.ChapterAttentionMasking.maskedSoftmax_restrict
#check @BookProof.ChapterAttentionMasking.causalSoftmax_eq_zero_of_lt
#check @BookProof.ChapterAttentionPrior.priorSoftmax_eq_posterior
#check @BookProof.ChapterAttentionPrior.priorSoftmax_odds
#check @BookProof.ChapterAttentionPrior.priorSoftmax_eq_scoreSoftmax_bias
#check @BookProof.ChapterAttentionPrior.priorSoftmax_zero
```

## Attention Sinks, Coarse-Graining, and Streaming KV Caches

:::paragraph
Three structural features of deployed Transformers follow from the same Born
algebra:
:::

 * *Attention sinks:* prepending one uninformative sink key of weight $`w`
   rescales all ordinary weights by $`1 - w` without changing their relative
   odds, turns the output into $`w\,v_0 + (1-w)\,o`, and splits entropy into
   binary sink entropy plus $`(1-w)` times the residual entropy.
 * *Coarse-graining:* grouping keys pushes the distribution forward cleanly for
   group-constant values, obeys the data-processing inequality for entropy, and
   weights constant-score groups by their multiplicity.
 * *Streaming KV caches:* appending one new key–value pair multiplies cached
   weights by $`1 - w` and updates the output by exact convex interpolation
   $`(1-w)\,o_{\text{old}} + w\,v_{\text{new}}`—so KV caching is an algebraic
   identity, not an approximation.

```
#check @BookProof.ChapterAttentionSink.scoreSoftmax_sink_succ
#check @BookProof.ChapterAttentionSink.scoreSoftmax_sink_odds
#check @BookProof.ChapterAttentionSink.headOutput_sink
#check @BookProof.ChapterAttentionSink.shannonEntropy_sink
#check @BookProof.ChapterAttentionCoarseGrain.observableExpectation_merge
#check @BookProof.ChapterAttentionCoarseGrain.headOutput_merge
#check @BookProof.ChapterAttentionCoarseGrain.shannonEntropy_mergeWeights_le
#check @BookProof.ChapterAttentionCoarseGrain.mergeWeights_scoreSoftmax_of_fiber_const
#check @BookProof.ChapterAttentionStreaming.scoreSoftmax_snoc_castSucc
#check @BookProof.ChapterAttentionStreaming.headOutput_snoc
#check @BookProof.ChapterAttentionStreaming.norm_headOutput_snoc_sub_le
#check @BookProof.ChapterAttentionStreaming.scoreSoftmax_snoc_odds
```

## Shortlists, Top-k Selection, and Sparse Approximation Error

:::paragraph
When a long-context head restricts attention to a shortlist $`S` (such as a
sliding window or top-$`k` keys), the exact $`\ell^1` discrepancy from dense
attention is $`2(1 - P(S))` (`l1dist_maskedSoftmax_eq`), bounding the output
error by $`2(1 - P(S))C`. Among all size-$`k` shortlists, selecting the top-$`k`
scores greedily maximizes the captured mass $`P(S)` and therefore minimizes both
$`\ell^1` and output approximation errors:
:::

```
#check @BookProof.ChapterAttentionSparse.l1dist_maskedSoftmax_eq
#check @BookProof.ChapterAttentionSparse.l1dist_maskedSoftmax_le_of_mass
#check @BookProof.ChapterAttentionSparse.norm_headOutput_masked_sub_le
#check @BookProof.ChapterAttentionSparse.one_sub_attendedMass_le
#check @BookProof.ChapterAttentionTopK.attendedMass_le_of_isTop
#check @BookProof.ChapterAttentionTopK.l1dist_maskedSoftmax_le_of_isTop
#check @BookProof.ChapterAttentionTopK.isTopWeight_of_isTopScore
```

# Concentration, Mixing, and Deep Residual Dynamics

## Softmax Stability, Jacobian, and Training Saturation

:::paragraph
Perturbing every score by at most $`d` shifts no Softmax probability by more than
a factor $`e^{2|\beta| d}` (so large $`\beta` creates score fragility).
Differentially, $`\partial\log Z/\partial s_i = \beta p_i`, and the Softmax
Jacobian $`\partial p_j/\partial s_i = \beta\,p_j(\delta_{ij} - p_i)` is
symmetric, row-sum-zero, and positive semidefinite for $`\beta \ge 0`. Its row
$`\ell^1` norm—the head's teachability—equals $`2\beta p_i(1-p_i) \le \beta/2`,
vanishing whenever one key dominates at $`1 - \varepsilon`: a confident head
saturates. Training with cross-entropy $`L = \log Z_\beta(s) - \beta s_y`
produces the exact gradient $`\beta(p_i - \delta_{iy})` summing to zero and is
convex in $`\beta`:
:::

```
#check @BookProof.ChapterSoftmaxStability.abs_logPartition_sub_le
#check @BookProof.ChapterSoftmaxStability.abs_log_scoreSoftmax_sub_le
#check @BookProof.ChapterSoftmaxStability.scoreSoftmax_le_mul
#check @BookProof.ChapterSoftmaxStability.abs_scoreSoftmax_sub_le
#check @BookProof.ChapterSoftmaxJacobian.hasDerivAt_logPartition_score
#check @BookProof.ChapterSoftmaxJacobian.hasDerivAt_scoreSoftmax_score
#check @BookProof.ChapterSoftmaxJacobian.softmaxJacobian_symm
#check @BookProof.ChapterSoftmaxJacobian.softmaxJacobian_row_sum_zero
#check @BookProof.ChapterSoftmaxJacobian.softmaxJacobian_quadratic_form
#check @BookProof.ChapterSoftmaxJacobian.softmaxJacobian_quadratic_form_score
#check @BookProof.ChapterAttentionSaturation.sum_abs_softmaxJacobian_row
#check @BookProof.ChapterAttentionSaturation.sum_abs_softmaxJacobian_le_half
#check @BookProof.ChapterAttentionSaturation.sum_abs_softmaxJacobian_le_of_confident
#check @BookProof.ChapterCrossEntropyGradient.crossEntropyLoss_eq_neg_log
#check @BookProof.ChapterCrossEntropyGradient.crossEntropyLoss_nonneg
#check @BookProof.ChapterCrossEntropyGradient.hasDerivAt_crossEntropyLoss_score
#check @BookProof.ChapterCrossEntropyGradient.crossEntropyGradient_sum_zero
#check @BookProof.ChapterCrossEntropyGradient.convexOn_crossEntropyLoss
```

## Effective Support, Associative Retrieval, and Depth Mixing

:::paragraph
How many tokens does a head actually read? The participation ratio
$`N_{\mathrm{eff}} = 1/\sum_j p_j^2` (the exponential of Rényi-2 collision
entropy) lies in $`[1, m]`, bounds $`e^H` from below since Rényi-2 never
exceeds Shannon entropy, and satisfies $`p_{\max} \ge e^{-H}` while at most
$`1/t` keys can exceed weight $`t`. Quantitatively, if a target key beats every
rival by score margin $`\delta`, total distractor leakage is at most
$`(m-1)e^{-\beta\delta}`—making an attention head an associative memory with
exponential recall accuracy, whereas at finite $`\beta` and bounded spread
$`D`, every key retains at least $`e^{-\beta D}/m` weight.
:::

:::paragraph
Viewed row-by-row across positions, an attention layer is a stochastic Markov
matrix. Under Doeblin minorization with score spread $`D`, each layer contracts
$`\ell^1` discrepancies between positional beliefs by $`1 - e^{-\beta D}`, so
iterating $`n` layers erases initial positional differences geometrically at rate
$`(1 - e^{-\beta D})^n` unless score spread grows with depth:
:::

```
#check @BookProof.ChapterAttentionCollision.effectiveSupport_scoreSoftmax_mem_Icc
#check @BookProof.ChapterAttentionCollision.effectiveSupport_scoreSoftmax_zero
#check @BookProof.ChapterAttentionCollision.renyi2_le_shannonEntropy
#check @BookProof.ChapterAttentionConcentration.card_filter_le_inv
#check @BookProof.ChapterAttentionConcentration.exists_inv_card_le
#check @BookProof.ChapterAttentionConcentration.neg_log_le_shannonEntropy
#check @BookProof.ChapterAttentionConcentration.inv_le_effectiveSupport
#check @BookProof.ChapterAttentionRetrieval.scoreSoftmax_le_exp_neg_margin
#check @BookProof.ChapterAttentionRetrieval.one_sub_scoreSoftmax_le_of_margin
#check @BookProof.ChapterAttentionRetrieval.scoreSoftmax_ge_inv_of_margin
#check @BookProof.ChapterAttentionRetrieval.norm_headOutput_sub_le_of_margin
#check @BookProof.ChapterAttentionRetrieval.bornWeight_ge_of_dist_margin
#check @BookProof.ChapterAttentionRetrieval.scoreSoftmax_ge_of_spread
#check @BookProof.ChapterAttentionMarkov.attentionMatrix_isStochastic
#check @BookProof.ChapterAttentionMarkov.push_compose
#check @BookProof.ChapterAttentionMarkov.l1dist_push_le
#check @BookProof.ChapterAttentionMarkov.l1dist_push_attentionMatrix_le
#check @BookProof.ChapterAttentionMixing.l1dist_pushIter_le
#check @BookProof.ChapterAttentionMixing.tendsto_l1dist_pushIter
#check @BookProof.ChapterAttentionMixing.eq_of_stationary
#check @BookProof.ChapterAttentionMixing.tendsto_l1dist_pushIter_attentionMatrix
```

## Output Variance and Residual Stream Transport

:::paragraph
By the bias–variance (König–Huygens) identity, the head output
$`o = \sum_j p_j v_j` is the unique least-squares summary of the value vectors,
with output variance vanishing at finite $`\beta` if and only if all values
agree. Writing that update into a residual stream $`x \mapsto x + f(x)` moves
the state by at most $`C` per layer (and $`nC` across $`n` layers), while any
contractive block leaves the residual map injective and expansive by $`1 - L`,
preventing earlier information from being overwritten:
:::

```
#check @BookProof.ChapterAttentionOutputVariance.sum_dist_sq_eq
#check @BookProof.ChapterAttentionOutputVariance.observableExpectation_minimizes
#check @BookProof.ChapterAttentionOutputVariance.outputVariance_eq_sub
#check @BookProof.ChapterAttentionOutputVariance.outputVariance_scoreSoftmax_eq_zero_iff
#check @BookProof.ChapterResidualStream.norm_residual_sub_self_le
#check @BookProof.ChapterResidualStream.norm_sub_residual_ge
#check @BookProof.ChapterResidualStream.residual_injective
#check @BookProof.ChapterResidualStream.norm_iterate_residual_sub_le
```

# Multi-Head Mixtures, Informational Superposition, and the Bayesian Cascade

## Product Modes and Multi-Head Mixtures

:::paragraph
Independent modes never entangle: if product-key scores add across modes, the
joint attention distribution factorizes as a product with additive Shannon
entropy. Conversely, combining a bank of heads forms a *mixture* of Born
measurements whose output equals the average of the per-head outputs, and by
concavity of $`-x\log x` the entropy of the mixture is at least the average
head entropy—confident heads that disagree produce an uncertain layer:
:::

```
#check @BookProof.ChapterAttentionFactorization.prodSoftmax_eq_mul
#check @BookProof.ChapterAttentionFactorization.prodSoftmax_marginal_left
#check @BookProof.ChapterAttentionFactorization.shannonEntropy_prodSoftmax
#check @BookProof.ChapterAttentionMixture.mixture_isProb
#check @BookProof.ChapterAttentionMixture.observableExpectation_mixture
#check @BookProof.ChapterAttentionMixture.multiHead_output_eq_mean
#check @BookProof.ChapterAttentionMixture.le_shannonEntropy_mixture
```

## Informational Superposition and Collapse Entropy

:::paragraph
Attention ends by aggregating *Value* vectors:
:::

$$`\mathbf{o}_i = \sum_j a_{ij}\,\mathbf{v}_j.`

:::paragraph
Before context enters, an isolated token embedding (like a straight grey patch
in an image that might be a skyscraper edge, table leg, or shadow) is a
high-entropy *prior superposition* of structural meanings. Broadcasting the
query against the keys uses the surrounding context as a measurement apparatus,
transporting and conditioning that prior into a context-specific posterior
(`ChapterKernelTransport`, `ChapterBayesInference`). Shannon entropy measures
this collapse quantitatively, sitting at $`\log m` at $`\beta = 0` and decaying
to $`0` when scores have a unique maximizer as $`\beta \to \infty` or as the
coherent query is amplified:
:::

```
#check @BookProof.ChapterKernelTransport.kernel_transport_isProbability
#check @BookProof.ChapterKernelTransport.kernel_transport_apply
#check @BookProof.ChapterBayesInference.posterior
#check @BookProof.ChapterBayesInference.posterior_sum_one
#check @BookProof.ChapterBayesInference.exists_unitary_reproduces_posterior
#check @BookProof.ChapterAttentionEntropy.shannonEntropy
#check @BookProof.ChapterAttentionEntropy.shannonEntropy_nonneg
#check @BookProof.ChapterAttentionEntropy.shannonEntropy_le_log_card
#check @BookProof.ChapterAttentionEntropy.shannonEntropy_uniform
#check @BookProof.ChapterAttentionEntropy.shannonEntropy_scoreSoftmax_zero
#check @BookProof.ChapterAttentionEntropy.shannonEntropy_scoreSoftmax_le_log_card
#check @BookProof.ChapterAttentionEntropy.tendsto_shannonEntropy_scoreSoftmax
#check @BookProof.ChapterAttentionEntropy.tendsto_shannonEntropy_bornWeight_smul_query
```

## Observable Operators and Expectation Values

:::paragraph
Physically, the environment acts as a contextual *observable operator* fixed by
its eigenstates $`|k_j\rangle` and vector-valued eigenvalues $`\mathbf{v}_j`:
:::

$$`\hat V = \sum_j \mathbf{v}_j\,|k_j\rangle\langle k_j|, \qquad \langle \hat V \rangle = \sum_j p_j\,\mathbf{v}_j.`

:::paragraph
Thus the attention output $`\mathbf{o}_i = \sum_j a_{ij}\,\mathbf{v}_j` is the
expectation value of $`\hat V` over the collapsed posterior, guaranteed to stay
inside the convex hull of the values (`attention_mem_convexHull`), interpolating
between the plain mean at $`\beta = 0` and hard table lookup as
$`\beta \to \infty`. Moreover, `observableOp` constructs the Hermitian operator
itself on $`\mathbb{C}^n`, verifying Parseval normalization and
$`\langle q|\hat V|q\rangle = \sum_j p_j v_j` directly:
:::

```
#check @BookProof.ChapterObservableExpectation.observableExpectation
#check @BookProof.ChapterObservableExpectation.observableExpectation_scalar
#check @BookProof.ChapterObservableExpectation.attention_eq_expectation
#check @BookProof.ChapterObservableExpectation.prob_weighted_sum_mem_convexHull
#check @BookProof.ChapterObservableExpectation.attention_mem_convexHull
#check @BookProof.ChapterObservableExpectation.attention_eq_softmax_expectation
#check @BookProof.ChapterObservableExpectation.bayes_posterior_expectation_mem_convexHull
#check @BookProof.ChapterAttentionOutput.headOutput_zero
#check @BookProof.ChapterAttentionOutput.tendsto_headOutput
#check @BookProof.ChapterAttentionOutput.headOutput_mem_convexHull
#check @BookProof.ChapterAttentionOutput.norm_observableExpectation_sub_le
#check @BookProof.ChapterAttentionOutput.attentionOutput_eq_headOutput
#check @BookProof.ChapterObservableOperator.observableOp
#check @BookProof.ChapterObservableOperator.observableOp_isHermitian
#check @BookProof.ChapterObservableOperator.expectation_outerProj
#check @BookProof.ChapterObservableOperator.bornProb_sum_one
#check @BookProof.ChapterObservableOperator.observableOp_expectation
#check @BookProof.ChapterObservableOperator.observableOp_expectation_real
#check @BookProof.ChapterObservableOperator.observableOp_expectation_mem_convexHull
#check @BookProof.ChapterObservableOperator.observable_expectation_born
#check @BookProof.ChapterConditional.pCond_nonneg
#check @BookProof.ChapterConditional.pCond_sum_one
#check @BookProof.ChapterConditional.pJoint_eq_cond_mul_marg
#check @BookProof.ChapterBayesInference.posterior_eq_joint_div_evidence
```

## The Deep Cascade of Bayesian Updates

:::paragraph
If one attention layer resolves uncertainty into a definite expectation vector,
why are deep networks multi-layered? Because the definite expectation vector
produced by layer one becomes the new prior input to layer two, which resolves a
higher-level contextual ambiguity. Stacking layers executes a cascade of
Bayesian updates whose coherence rests on sequential associativity and the
collapse of hierarchical kernels:
:::

```
#check @BookProof.ChapterSequentialBayes.sequential_eq_batch
#check @BookProof.ChapterSequentialBayes.posterior_sequential_eq_batch
#check @BookProof.ChapterHierarchicalBayes.outerPosterior_eq_bayesUpdate
#check @BookProof.ChapterHierarchicalBayes.outerPosterior_eq_sum_flat
#check @BookProof.ChapterHierarchicalBayesComposition.compKernel_assoc
```

# Summary

:::paragraph
Setting query and key representations to coherent states turns Softmax
attention into the quantum Born rule, the attention output into the expectation
value of a contextual observable over a collapsed posterior, and deep stacks
into cascades of associative Bayesian updates. Both core identifications of this
chapter are proved in `BookProof`:
:::

 * the coherent-state overlap and Softmax–Born identity (for both real and
   complex Bargmann parameters) alongside wave-packet geometry, order structure,
   sharpness versus flatness, and observable-operator expectations in
   `BookProof/Attention/ChapterCoherentOverlap.lean`,
   `BookProof/Attention/ChapterCoherentOverlapComplex.lean`,
   `BookProof/Attention/ChapterCoherentGeometry.lean`,
   `BookProof/Attention/ChapterSoftmaxBorn.lean`,
   `BookProof/Attention/ChapterSoftmaxSharpness.lean`,
   `BookProof/Attention/ChapterSoftmaxOrder.lean`,
   `BookProof/Attention/ChapterAttentionEntropy.lean`,
   `BookProof/ChapterObservableExpectation.lean`, and
   `BookProof/ChapterObservableOperator.lean`;
 * the thermal temperature identity $`\tau = \bar n + \tfrac12`, proved in its
   occupation-number statistics (`BookProof/Attention/ChapterCoherentTemperature.lean`,
   `BookProof/Attention/ChapterCoherentOccupation.lean`), Bose–Einstein
   $`\tfrac12\coth(x/2)` closed form (`BookProof/ChapterBoseEinstein.lean`),
   variational maximum-entropy characterization
   (`BookProof/Attention/ChapterThermalMaxEntropy.lean`), Gaussian phase-space
   quadrature overlap (`BookProof/ChapterDisplacedThermalOverlap.lean`,
   `BookProof/ChapterDisplacedThermalMulti.lean`), and Fock thermal–coherent
   fidelity (`BookProof/Attention/ChapterCoherentThermalFidelity.lean`);
 * together with the statistical-mechanical, symmetry, positional, masking,
   circuit, sparsity, streaming, mixing, and residual-stream modules in
   `BookProof/Attention/`.

:::paragraph
Only constructing displaced thermal states as trace-class density operators on
an infinite-dimensional bosonic Fock space and proving their operator-valued
Uhlmann fidelity lies outside this verified finite-mode and quadrature layer.
:::
