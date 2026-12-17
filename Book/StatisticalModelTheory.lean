import VersoManual

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "Appendix: Classical Model Theory, Uncountable Cardinals, and Sharp Projections" =>
%%%
tag := "statistical-model-theory"
number := false
%%%

# Orientation and Status

:::paragraph
*Why this chapter is in the Appendices:* Although this model-theoretic chapter connects
to {ref "solovay-tensor"}[the Solovay–Kopperman tensor product], two of its main topics
conflict with the strictly finite $`\mathrm{U\text{-}SMK}_{2M}` formalism: (i) upward
Löwenheim–Skolem uncountable cardinals $`\kappa \ge \mathfrak{c}` and second-order
categoricity of uncountable $`\mathbb{R}`, and (ii) sharp idempotent projections
$`P^2 = P`, which are incompatible with Sorites-consistent ultrafinitist reasoning and
are replaced in {ref "ultrafinitist-smk"}[Foundations] by Mehler-damped effects
`FiniteEffect`. Both classical studies are preserved here (`sorry`-free) for reference.
:::

:::paragraph
This model-theoretic chapter builds on
{ref "solovay-tensor"}[the Solovay–Kopperman tensor product]: it keeps the same
completed-space discipline ({ref "pa-free-chapter"}[no named infinite elements])
but turns from *spaces* to *language* — what a theory can pin down, and what a
statement becomes once its models form a Hilbert space. It prepares the
probabilistic grading of truth values used by {ref "ultrafinitist-smk"}[the
ultrafinitist companion] and complements {ref "dutch-book"}[the Dutch-book
theory] from Part I.
:::

:::paragraph
The chapter has two halves that answer one question from opposite sides. First,
over a countable language, first-order axioms never select a single uncountable
structure up to isomorphism, whereas second-order completeness can pin down
$`\mathbb{R}` categorically. Second, a statement on a Hilbert space of models
becomes an orthogonal projection whose truth value is a continuous number in
$`[0, \|\psi\|^2]` rather than a binary bit.
:::

:::paragraph
Both halves are `sorry`-free and custom-axiom-free in
`BookProof/ChapterStatisticalModelTheory.lean` and
`BookProof/ChapterStatementOperator.lean`. They stop deliberately at the
verified boundary: no infinitary $`L_{\omega_1,\omega_1}` proof calculus, no
completeness claim for Abstraction Logic, and no number-theoretic priors on the
Möbius function are asserted.
:::

# What First-Order Logic Cannot Do

:::paragraph
The first half centers on the *upward Löwenheim–Skolem theorem*: if a
first-order theory $`T` has an infinite model, then it has models of *every*
infinite cardinality $`\kappa \ge \max(\aleph_0, |L|)`
(`upward_lowenheim_skolem`). In particular, it has an uncountable model
(`exists_uncountable_model`), and when the language $`L` is countable it admits
a "monster" model of cardinality the continuum $`\mathfrak{c}`
(`monster_model_continuum`, `exists_uncountable_model_of_countable_language`).
:::

:::paragraph
*Why compactness forces arbitrarily large models (proof sketch).* Given an
infinite model $`M \models T` and a target cardinal $`\kappa \ge \max(\aleph_0,
|L|)`, expand the language $`L` by adjoining $`\kappa` fresh constant symbols
$`\{c_\alpha : \alpha < \kappa\}` together with the axioms $`c_\alpha \neq
c_\beta` for all $`\alpha < \beta < \kappa`. Any finite subset of these axioms
mentions only finitely many new constants $`c_{\alpha_1}, \dots, c_{\alpha_n}`,
which can be interpreted as $`n` distinct elements of the infinite set $`M`. By
the first-order compactness theorem, the expanded theory is satisfiable and
therefore has a model $`N \models T` of cardinality at least $`\kappa`;
combining this with the downward Löwenheim–Skolem construction yields a model
of cardinality exactly $`\kappa`.
:::

:::paragraph
The negative consequence is that *countability cannot be axiomatized in
first-order logic* (`countability_not_first_order_axiomatizable`). Whatever
countable set of first-order axioms one writes, if it has an infinite model at
all then it also admits uncountable models and pairwise non-isomorphic models
(`exists_nonisomorphic_models`) — which is why decidable theories such as
Presburger arithmetic inevitably have non-standard models
(`exists_nonstandard_model`). Conversely, over a countable language, a theory
with an uncountable model always also has a countable model
(`exists_countable_model`, `exists_model_not_bijective_of_uncountable`).
:::

:::paragraph
The sharp contrast is the *second-order case*:
`secondOrder_categoricity_real` proves that every conditionally complete linear
ordered field is order-ring-isomorphic to $`\mathbb{R}` by a unique isomorphism.
Because Dedekind completeness quantifies over arbitrary subsets, second-order
axioms *are* categorical where first-order schemes are not — separating
expressive uniqueness from recursive enumerability.
:::

```
#check @BookProof.ChapterStatisticalModelTheory.upward_lowenheim_skolem
#check @BookProof.ChapterStatisticalModelTheory.exists_uncountable_model
#check @BookProof.ChapterStatisticalModelTheory.monster_model_continuum
#check @BookProof.ChapterStatisticalModelTheory.exists_uncountable_model_of_countable_language
#check @BookProof.ChapterStatisticalModelTheory.countability_not_first_order_axiomatizable
#check @BookProof.ChapterStatisticalModelTheory.exists_nonisomorphic_models
#check @BookProof.ChapterStatisticalModelTheory.exists_nonstandard_model
#check @BookProof.ChapterStatisticalModelTheory.exists_countable_model
#check @BookProof.ChapterStatisticalModelTheory.exists_model_not_bijective_of_uncountable
#check @BookProof.ChapterStatisticalModelTheory.secondOrder_categoricity_real
```

# Statements as Operators in a Hilbert Space

:::paragraph
The second half turns statements into operators on a Hilbert space $`H` of
models. A `ModelStatement` is an orthogonal projection — a bounded,
self-adjoint, idempotent operator `S.op` on $`H` — and its *truth value* on a
model vector $`\psi` is $`\operatorname{Re}\langle\psi, S\psi\rangle =
\|S\psi\|^2`, a real number in $`[0, \lVert\psi\rVert^2]` (`truthValue_nonneg`,
`truthValue_le_norm_sq`, `truthValue_mem_unitInterval`). The extreme values
characterize outright truth and falsehood: the value vanishes precisely on
$`\ker S` (`truthValue_eq_zero_iff`) and reaches $`\|\psi\|^2` precisely on
$`\operatorname{ran} S` (`truthValue_eq_norm_sq_iff`). Thus "true", "false",
and "undecidable" become positions on a continuous numerical spectrum.
:::

:::paragraph
*Worked example in $`\mathbb{C}^2`.* Take $`H = \mathbb{C}^2` with the
projection $`S = \operatorname{diag}(1, 0)` (so $`S^* = S` and $`S^2 = S`,
with $`\operatorname{ran} S = \operatorname{span}\{e_1\}` and $`\ker S =
\operatorname{span}\{e_2\}`). On the unit model vector
$`\psi(\theta) = (\cos\theta, \sin\theta)^\top`, the truth value is
:::

$$`\operatorname{Re}\langle\psi(\theta), S\psi(\theta)\rangle = \cos^2\theta \in [0, 1].`

:::paragraph
At $`\theta = 0` ($`\psi = e_1`), the truth value is $`1` (`S.op ψ = ψ`); at
$`\theta = \pi/2` ($`\psi = e_2`), it is $`0` (`S.op ψ = 0`); and at
intermediate angles it interpolates smoothly across $`[0, 1]`. Because $`S` is
neither $`0` nor $`I`, it models an *undecidable* statement (`Undecidable`,
`undecidable_iff`): there exists a nonzero model $`e_1` where it holds outright
and a nonzero model $`e_2` where it fails outright.
:::

:::paragraph
The propositional calculus becomes the operator calculus: negation is $`1 - S`
(`truthValue_not`), and the conjunction of two *commuting* projections is their
composition (`and`, `truthValue_and_le_left`, `truthValue_and_le_right`). Stepping
outside projections yields `UncertainStatement` — a self-adjoint operator $`A`
with $`0 \le \operatorname{Re}\langle\psi, A\psi\rangle \le \|\psi\|^2` that
need not satisfy $`A^2 = A`. In $`\mathbb{C}^2`, the half-true operator
`halfUncertain` is $`A = \tfrac{1}{2} I_2`: it gives truth value
$`\tfrac{1}{2}\|\psi\|^2` on every vector, yet $`A^2 = \tfrac{1}{4} I_2 \neq A`
(`halfUncertain_not_idempotent`). Finally, `approximate_proof_error` bounds the
evaluation error of any operator $`A` within operator norm $`\varepsilon` of a
projection $`S`:
$`|\operatorname{Re}\langle\psi, A\psi\rangle - S.\mathrm{truthValue}\,\psi| \le \varepsilon\,\|\psi\|^2`.
:::

```
#check @BookProof.ChapterStatementOperator.ModelStatement
#check @BookProof.ChapterStatementOperator.ModelStatement.truthValue
#check @BookProof.ChapterStatementOperator.ModelStatement.truthValue_nonneg
#check @BookProof.ChapterStatementOperator.ModelStatement.truthValue_mem_unitInterval
#check @BookProof.ChapterStatementOperator.ModelStatement.truthValue_eq_zero_iff
#check @BookProof.ChapterStatementOperator.ModelStatement.truthValue_eq_norm_sq_iff
#check @BookProof.ChapterStatementOperator.ModelStatement.not
#check @BookProof.ChapterStatementOperator.ModelStatement.truthValue_not
#check @BookProof.ChapterStatementOperator.ModelStatement.and
#check @BookProof.ChapterStatementOperator.ModelStatement.truthValue_and_le_left
#check @BookProof.ChapterStatementOperator.ModelStatement.Undecidable
#check @BookProof.ChapterStatementOperator.ModelStatement.undecidable_iff
#check @BookProof.ChapterStatementOperator.UncertainStatement
#check @BookProof.ChapterStatementOperator.halfUncertain_not_idempotent
#check @BookProof.ChapterStatementOperator.approximate_proof_error
```

:::paragraph
*Honest boundary.* Nothing above asserts a proof calculus or completeness
theorem for infinitary $`L_{\omega_1,\omega_1}` logic or Abstraction Logic, and
nothing touches number-theoretic priors on the Möbius function. The projection
framework is a mathematically verified operator calculus on Hilbert spaces,
complemented in {ref "ultrafinitist-smk"}[the next chapter] by finite-horizon
Mehler-damped effects that also resolve Sorites-style chains.
:::

# Summary

* `upward_lowenheim_skolem`, `monster_model_continuum`,
  `countability_not_first_order_axiomatizable` — first-order theories with an
  infinite model have models of every sufficiently large cardinality, so
  countability is not first-order axiomatizable.
* `exists_nonisomorphic_models`, `exists_nonstandard_model` — the non-uniqueness
  that Presburger arithmetic's non-standard models exemplify.
* `secondOrder_categoricity_real` — the second-order completeness axiom is
  categorical: $`\mathbb{R}` is unique up to order-ring isomorphism.
* `ModelStatement.truthValue`, `truthValue_not`, `truthValue_and_le_left` —
  statements as projections, with truth values in $`[0, \lVert\psi\rVert^2]` and
  the propositional calculus as the operator calculus.
* `undecidable_iff`, `halfUncertain_not_idempotent`,
  `approximate_proof_error` — undecidability as a proper nonzero range,
  uncertainty as non-idempotence, and the error bound of an approximated proof.
* Open boundaries: infinitary $`L_{\omega_1,\omega_1}` completeness,
  Abstraction Logic, and Möbius-function priors remain out of scope by
  construction.
