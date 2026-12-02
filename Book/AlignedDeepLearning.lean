import VersoManual

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "Aligned Deep Learning as a Random Sampling Method" =>
%%%
tag := "aligned-deep-learning"
%%%

# Orientation and Status

:::paragraph
This chapter develops the Bayesian learning core of the agency part: why
randomized deep learning behaves as a *random sampling method* over
budget-feasible computable models rather than a black-box optimizer aiming at a
unique global minimum. Where the {ref "consciousness-bayesian-prior"}[preceding
chapter] showed that priors are unavoidable and subjective, this chapter
translates that thesis into the mechanics of training, ensembles, PAC-Bayes
generalization bounds, and posterior distillation.
:::

:::paragraph
We distinguish clearly between the verified theorems and the empirical or
architectural motivation. The finite Bayesian algebra of seed-induced priors,
MAP equivalence, nullity of isolated maximizers, hierarchical collapse, finite
arithmetic extensions, Markov kernel transport, the uncomputability of almost all
functions, PAC-Bayes basin bounds, Jensen–Shannon distillation, and Pinsker
policy-return stability are proved in Lean 4. Empirical hypotheses about
high-dimensional neural loss landscapes and real-world alignment trade-offs
remain interpretation and engineering design guidance.
:::

:::paragraph
The proofs cited here live in `BookProof/ChapterComputableScarcity.lean`,
`BookProof/Attention/ChapterDeepLearningSampling.lean`,
`BookProof/Attention/ChapterDeepLearningEnsemble.lean`,
`BookProof/Attention/ChapterDeepLearningMAP.lean`, `BookProof/ChapterMAPNull.lean`,
`BookProof/ChapterHierarchicalBayes.lean`,
`BookProof/ChapterHierarchicalBayesComposition.lean`,
`BookProof/ChapterFiniteBayesHierarchy.lean`,
`BookProof/ChapterFiniteArithmeticPrior.lean`,
`BookProof/ChapterKernelTransport.lean`, `BookProof/MCMC/PacBayesBasin.lean`,
`BookProof/MCMC/PosteriorDistillation.lean`, and
`BookProof/MCMC/PolicyDistillationReturn.lean`. The next chapter,
{ref "bayesian-transformer"}[Bayesian Adaptation: Geometry, Mehler Modes, and the
Sampler Proof], examines hyperspherical geometry and dimension-robust MCMC
samplers on these spaces, and {ref "coherent-state-attention"}[The Coherent State
of Attention] closes the part by identifying Softmax attention with the Born rule.
:::

# Problem A versus Problem B: Uncertainties and Computable Scarcity

:::paragraph
The manuscript splits the alignment problem in deep learning into two distinct
sub-problems:
:::

 * *Problem A (systematic uncertainties):* estimating task-specific prior
   knowledge, safety margins, and systematic uncertainties—the classic
   engineering and institutional problem.
 * *Problem B (sampling computable models under Big Data):* randomly sampling
   _computable_ models from a Bayesian model class in which almost all functions
   are uncomputable.

:::paragraph
Why is Problem A so hard in real-world AI? Moravec's paradox observes that
conscious logical reasoning requires very little computation, whereas
unconscious sensorimotor competence—recognizing faces, walking across a room,
handling physical ambiguity—relies on vast accumulated prior knowledge. Within a
finite number of random variables, Bayesian inference is the principled
framework for automated reasoning under uncertainty, and in both human
institutions and modular software architectures, safety requires isolating
modules whose systematic uncertainties are poorly calibrated from unilateral
authority, trading raw decision speed for safety margin.
:::

:::paragraph
Problem B arises because almost all functions are beyond the reach of any
algorithm—*not even approximately*. On $`\mathbb{N} \to \mathbb{N}`, every
computable function is named by one of only countably many finite programs,
whereas the full function space is uncountable. Diagonalization produces a
single function that differs from *every* computable function at infinitely many
arguments, so no computable function even agrees with it eventually:
:::

```
#check @BookProof.ComputableScarcity.countable_computable
#check @BookProof.ComputableScarcity.uncountable_natFun
#check @BookProof.ComputableScarcity.exists_differs_infinitely_often_from_all_computable
#check @BookProof.ComputableScarcity.exists_not_eventually_eq_computable
#check @BookProof.ComputableScarcity.exists_not_computable
```

:::paragraph
In complex systems, no single simple statistical metric stays immune to gaming
or distortion (just as GDP can become a rogue proxy in economics). Controlled
randomness is therefore a *feature*, not a defect: if Problem B did not sample
randomly across budget-feasible hypotheses near (rather than strictly at) the
maximum likelihood, the predictor would collapse onto a brittle memorizer that
fails to generalize out of sample. Even empirical trial-and-error over
heuristics is itself a coarse approximation to Bayesian inference, carrying an
unavoidable prior commitment.
:::

# Randomized Training Induces a Prior and Posterior

:::paragraph
Whether a prior is "uniform" or "skewed" is always relative to a chosen
parametrization and reference measure. In deep learning, a network architecture
together with a finite compute budget defines the reachable class of models:
a distribution on random initialization and batch seeds $`\text{seedProb}` is
pushed forward through the deterministic training map $`\text{train}` to an
*induced prior* on models. The mass of any event in model space equals the mass
of its preimage in seed space, and models outside the reachable range receive
zero prior and zero posterior mass:
:::

```
#check @BookProof.ChapterDeepLearningSampling.inducedPrior
#check @BookProof.ChapterDeepLearningSampling.inducedPrior_isProbability
#check @BookProof.ChapterDeepLearningSampling.sum_inducedPrior_event
#check @BookProof.ChapterDeepLearningSampling.inducedPrior_supported
#check @BookProof.ChapterDeepLearningSampling.evidence
#check @BookProof.ChapterDeepLearningSampling.posterior
#check @BookProof.ChapterDeepLearningSampling.posterior_sum_one
#check @BookProof.ChapterDeepLearningSampling.posterior_eq_zero_of_not_mem_range
```

:::paragraph
Expectations and evidence under the induced prior reduce to seed averages, and
posterior expectations are ratios of seed-level weighted averages:
:::

```
#check @BookProof.ChapterDeepLearningEnsemble.inducedPrior_expectation
#check @BookProof.ChapterDeepLearningEnsemble.evidence_eq_seed_average
#check @BookProof.ChapterDeepLearningEnsemble.posterior_expectation_eq_seed_ratio
```

:::paragraph
*Worked numerical example (4 seeds, 2 reachable models).* Let the seed space be
$`S = \{s_1, s_2, s_3, s_4\}` with uniform seed probability
$`\text{seedProb}(s_i) = \tfrac14`, and consider three candidate models
$`\{m_A, m_B, m_C\}` where training maps
$`\text{train}(s_1) = \text{train}(s_2) = \text{train}(s_3) = m_A`,
$`\text{train}(s_4) = m_B`, and $`m_C \notin \operatorname{range}(\text{train})`
is unreachable within the compute budget. Then the induced prior sums fiber
masses:
:::

$$`\pi_0(m_A) = \sum_{s : \text{train}(s)=m_A} \text{seedProb}(s) = \frac{3}{4}, \qquad \pi_0(m_B) = \frac{1}{4}, \qquad \pi_0(m_C) = 0.`

:::paragraph
Suppose observed data $`d` assign likelihoods $`L(m_A, d) = \tfrac15`,
$`L(m_B, d) = \tfrac35`, and $`L(m_C, d) = 1`. The Bayesian evidence and
posterior are
:::

$$`Z(d) = \sum_m \pi_0(m)\,L(m, d) = \frac{3}{4}\cdot\frac{1}{5} + \frac{1}{4}\cdot\frac{3}{5} + 0\cdot 1 = \frac{3}{10},`

$$`p(m_A \mid d) = \frac{3/20}{3/10} = \frac{1}{2}, \qquad p(m_B \mid d) = \frac{3/20}{3/10} = \frac{1}{2}, \qquad p(m_C \mid d) = 0.`

:::paragraph
Notice two lessons immediately. First, $`m_C` receives zero posterior mass
despite having the highest likelihood, because no seed within the compute budget
reaches it (`posterior_eq_zero_of_not_mem_range`). Second, $`m_A` and $`m_B`
tie in posterior weight because $`m_A`'s three-fold prior volume advantage
exactly offsets $`m_B`'s three-fold likelihood advantage. Comparing their
additive logarithmic objectives gives the identical tie:
:::

$$`\log\pi_0(m_A) + \log L(m_A, d) = \log\!\left(\frac{3}{20}\right) = \log\pi_0(m_B) + \log L(m_B, d).`

# Deep Learning as MAP Estimation and Nullity of Point Optima

:::paragraph
Whenever prior and likelihood are strictly positive, maximizing the additive
logarithmic objective $`\log\pi_0(m) + \log L(m, d)` is algebraically identical
to maximizing the normalized posterior, because the evidence $`Z(d)` is common
to all models:
:::

```
#check @BookProof.ChapterDeepLearningMAP.logObjective
#check @BookProof.ChapterDeepLearningMAP.exp_logObjective
#check @BookProof.ChapterDeepLearningMAP.isMAP_iff_maximizes_logObjective
#check @BookProof.ChapterDeepLearningMAP.posterior_le_iff_weight
```

:::paragraph
At the same time, no single point maximizer is "the answer" in a continuous
posterior. Under any atomless posterior measure, every fixed MAP point—and any
countable collection of maximizers—has measure zero, so a genuine posterior draw
almost surely avoids any single fixed optimum:
:::

```
#check @BookProof.ChapterMAPNull.map_point_measure_zero
#check @BookProof.ChapterMAPNull.ae_ne_map_point
#check @BookProof.ChapterMAPNull.countable_map_set_measure_zero
```

# Depth as Redundancy, Predictive Coding, and PAC-Bayes Basin Bounds

:::paragraph
Why do deep overparameterized networks avoid overfitting even when they have far
more parameters than training examples? Early intuition sometimes described deep
networks as minimal circuits compressing data into a single lean structure.
In practice, deep narrow networks often converge *slower* in wall-clock time
than shallow ones, and that slowdown reflects *parameter-to-function
redundancy*: because every few wide layers already approximate any smooth map,
stacking dozens of layers creates vast equivalence classes of parameters
realizing similar functions. Deviations in early layers can be compensated in
countless ways downstream.
:::

:::paragraph
Under posterior tempering $`\pi_T(d\theta) \propto \exp(-U(\theta)/T)\,P_0(d\theta)`,
energy competes against *prior volume*. A broad flat tolerance basin $`A` at
slightly higher loss carries exponentially more prior mass $`P_0(A)` than a
razor-thin global minimum. Pushing $`T \to 0` drives parameters out of that
high-volume plateau into sharp, over-compressed crevices that memorize training
noise—the precise Bayesian meaning of overfitting ("too good to be true"
relative to $`P_0`).
:::

:::paragraph
This also resolves an apparent tension with *predictive coding* (the principle
that better language and sequence models yield shorter compressed codes for
future observations). Grinding weights to $`T \to 0` over-compresses
*parameters* onto training noise while inflating the description length of the
posterior relative to $`P_0`. Under *PAC-Bayes*, the total bound combines
empirical risk with the Kullback–Leibler cost $`\mathrm{KL}(Q \| P_0)` of
moving from the prior to the learned distribution $`Q`. Crucially, width is
always *prior-dependent*: conditioning $`P_0` on a basin $`A` of prior mass
$`m = P_0(A)` costs exactly
:::

$$`\mathrm{KL}(P_0|_A \| P_0) = -\log P_0(A),`

:::paragraph
and the Boltzmann density $`\pi_T` minimizes expected energy plus
$`T\,\mathrm{KL}(Q \| P_0)` (`gibbs_variational_ineq`). Combining Donsker–Varadhan
with a Chernoff bound over $`N` independent examples yields the McAllester/Maurer
square-root PAC-Bayes risk certificate, while mixture convexity
(`klFin_mixture_le`) ensures that averaging basin posteriors never costs more
information than averaging their individual divergences:
:::

```
#check @BookProof.MCMC.PacBayesBasin.klDens_gibbs
#check @BookProof.MCMC.PacBayesBasin.gibbs_variational_ineq
#check @BookProof.MCMC.PacBayesBasin.klDens_conditioning
#check @BookProof.MCMC.PacBayesBasin.klFin_mixture_le
#check @BookProof.MCMC.PacBayesBasin.dv_inequality
#check @BookProof.MCMC.PacBayesBasin.pacBayes_bound
#check @BookProof.MCMC.PacBayesBasin.pacBayes_sqrt_bound
```

:::paragraph
Hence parameter anti-over-compression and out-of-sample predictive coding
efficiency work together: wide-basin posteriors and their ensembles keep
$`-\log P_0(A)` modest while achieving lower held-out cross-entropy than a
memorizing $`T \to 0` point estimate.
:::

# Inter-Basin Posterior Distillation and Policy Return Stability

:::paragraph
Sampling $`M` distinct basins $`\{\theta_1, \dots, \theta_M\}` captures
multi-modal epistemic uncertainty, but serving $`M` models multiplies inference
cost by $`M`. *Posterior distillation* recovers single-model serving cost by
training one student $`q` to match the ensemble predictive mixture
$`p_{\mathrm{ens}}(y \mid x) = \sum_{m=1}^M \omega_m\,p_m(y \mid x)` via KL
minimization.
:::

:::paragraph
What does the student learn beyond hard $`0/1` labels? The exact *dark
knowledge* carried by the mixture is the Jensen–Shannon divergence—the gap
between the entropy of the mixture and the weighted mean entropy of its members:
:::

$$`H(p_{\mathrm{ens}}) - \sum_{m=1}^M \omega_m\,H(p_m) = \sum_{m=1}^M \omega_m\,\mathrm{KL}(p_m \| p_{\mathrm{ens}}) \ge 0.`

:::paragraph
Whenever distinct basins disagree, the ensemble mixture carries strictly higher
entropy than the average member, blocking $`0/1` overconfidence. For vector
outputs, however, matching only the ensemble mean loses spread information: the
squared-error ambiguity identity decomposes mean-square error into member error
minus ensemble spread, and on an opposing $`\{+v, -v\}` pair the mean collapses
identically to $`0` while the true spread energy remains $`\|v\|^2`—so
vector-valued distillation requires an explicit spread head alongside the mean.
Moreover, sharp Pinsker's inequality (`tvFin_le_sqrt_half_kl`) converts a KL
distillation budget directly into a total-variation guarantee:
:::

```
#check @BookProof.MCMC.PosteriorDistillation.jsd_identity
#check @BookProof.MCMC.PosteriorDistillation.jsd_nonneg
#check @BookProof.MCMC.PosteriorDistillation.tvFin_le_sqrt_half_kl
#check @BookProof.MCMC.PosteriorDistillation.sq_ambiguity_identity
#check @BookProof.MCMC.PosteriorDistillation.mean_only_collapse
```

:::paragraph
In sequential decision-making and reinforcement learning, the same sharp Pinsker
bound propagates per-state KL control between an ensemble policy $`\pi_1` and a
distilled student policy $`\pi_2` across a finite horizon $`H`. When rewards are
bounded in $`[0, R]` and every state satisfies
$`\sqrt{\mathrm{KL}(\pi_1(s)\|\pi_2(s))/2} \le K`, the $`H`-step expected
returns satisfy
:::

$$`\left|V^{\pi_1}_H(s) - V^{\pi_2}_H(s)\right| \le \frac{1}{2}\,R\,H(H+1)\,K,`

:::paragraph
with an analogous off-policy bound weighted by state-reachability frequencies:
:::

```
#check @BookProof.MCMC.PolicyDistillationReturn.value_diff_bound
#check @BookProof.MCMC.PolicyDistillationReturn.distilled_return_bound
#check @BookProof.MCMC.PolicyDistillationReturn.distilled_return_bound_one_sided
#check @BookProof.MCMC.PolicyDistillationReturn.distilled_return_bound_offpolicy
```

# Hierarchical and Subjective Structure

:::paragraph
Real learning and alignment problems are hierarchical: hyperparameters,
architectures, and domain contexts sit above individual model weights. In a
finite hierarchy, marginalizing out intermediate levels collapses any finite
chain of kernels to a single composite kernel, and the outer posterior reduces
to an ordinary Bayes update:
:::

```
#check @BookProof.ChapterHierarchicalBayes.outerPosterior_eq_bayesUpdate
#check @BookProof.ChapterHierarchicalBayes.outerPosterior_eq_sum_flat
#check @BookProof.ChapterHierarchicalBayesComposition.compKernel_assoc
#check @BookProof.ChapterFiniteBayesHierarchy.nestedMarginal_eq_terminalMarginal
```

:::paragraph
Because no prior uniformly dominates all utilities and distinct priors produce
distinct posteriors, alignment targets cannot be derived from data alone: the
sampling prior and loss threshold encode an explicit choice of what matters:
:::

```
#check @BookProof.ChapterNoBestPrior.distinct_priors_each_preferred
#check @BookProof.ChapterPriorDependence.distinct_priors_distinct_posteriors
```

# Previous Knowledge, Finite Arithmetic, and Kernel Transport

:::paragraph
How can deterministic, verified background knowledge coexist with probabilistic
learning? In the manuscript's "previous knowledge as step-by-step learning"
and "digital-first mathematics" view, exact results can be carried directly
alongside uncertain hypotheses rather than re-learned destructively from
scratch (avoiding catastrophic forgetting of verified facts). Formally, a
finite exact arithmetic table admits a coherent Bayesian extension over a finite
hypothesis space that preserves every known entry exactly while treating the
unknown part as a genuine probability distribution:
:::

```
#check @BookProof.ChapterFiniteArithmeticPrior.BoundedArithmetic
#check @BookProof.ChapterFiniteArithmeticPrior.BayesianArithmeticExtension
#check @BookProof.ChapterFiniteArithmeticPrior.prior_is_probability
#check @BookProof.ChapterFiniteArithmeticPrior.certainExtension_known
```

:::paragraph
Underlying the entire chapter is the view that probability is a *universal
language*: any mechanism turning a state $`x` into a distribution over outputs—a
Markov kernel $`\kappa : X \to \mathrm{Pr}(Y)`—transports a prior $`\mu` on
$`X` into a genuine predictive probability law on $`Y` with total mass $`1`,
recovering deterministic maps as the Dirac-kernel special case:
:::

```
#check @BookProof.ChapterKernelTransport.kernel_transport_isProbability
#check @BookProof.ChapterKernelTransport.kernel_transport_apply
#check @BookProof.ChapterKernelTransport.kernel_transport_lintegral
#check @BookProof.ChapterKernelTransport.map_transport_isProbability
#check @BookProof.ChapterKernelTransport.kernel_transport_deterministic
```

# Summary

The verified mathematical core of aligned deep learning as random sampling establishes:

 * almost all functions $`\mathbb{N} \to \mathbb{N}` are uncomputable, not even approximately (`BookProof/ChapterComputableScarcity.lean`);
 * randomized training pushes a seed distribution forward to an induced prior supported on budget-reachable models, turning Bayesian evidence and posterior expectations into seed averages (`BookProof/Attention/ChapterDeepLearningSampling.lean`, `BookProof/Attention/ChapterDeepLearningEnsemble.lean`);
 * maximizing the additive log-objective is MAP estimation (`BookProof/Attention/ChapterDeepLearningMAP.lean`), while any single point or countable set of maximizers is null under an atomless posterior (`BookProof/ChapterMAPNull.lean`);
 * conditioning a prior on a basin $`A` costs $`-\log P_0(A)` in KL, and Donsker–Varadhan plus Gibbs variational inequalities bound out-of-sample risk via PAC-Bayes (`BookProof/MCMC/PacBayesBasin.lean`);
 * posterior distillation preserves ensemble disagreement as Jensen–Shannon divergence ("dark knowledge") while requiring explicit spread heads for opposing vector outputs (`BookProof/MCMC/PosteriorDistillation.lean`), and Pinsker's inequality bounds the $`H`-step return gap of distilled policies (`BookProof/MCMC/PolicyDistillationReturn.lean`);
 * finite Bayesian hierarchies collapse to single-kernel updates (`BookProof/ChapterHierarchicalBayes.lean`, `BookProof/ChapterFiniteBayesHierarchy.lean`), exact tables extend coherently (`BookProof/ChapterFiniteArithmeticPrior.lean`), and Markov kernels transport priors without losing mass (`BookProof/ChapterKernelTransport.lean`).
