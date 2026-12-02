import VersoManual

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "The Bell Inequalities" =>
%%%
tag := "bell-inequalities"
%%%

# Orientation and Status

:::paragraph
The second laboratory situation of Part III: the CHSH inequality, its quantum
violation in the Bell state, the Tsirelson bound via Landau's identity, and the
manuscript's reading of what the violation does and does not show. Read it after
{ref "double-slit"}[the double-slit chapter] — both experiments are governed by
{ref "deterministic-transformations"}[the stochastic-process theorem] that opened
this part.
:::

:::paragraph
The route: the local hidden-variable bound $`|S| \le 2` and its three-line
factoring proof, the two-qubit Bell state $`|\Phi^+\rangle` and its four explicit
correlators yielding $`2\sqrt 2`, Tsirelson's bound and Landau's identity
$`S^2 = 4\mathbf{1} - [A_0, A_1][B_0, B_1]`, and the manuscript's interpretive
reading — including the Frequentist-versus-Bayesian contrast.
:::

:::paragraph
The formal proofs live in `BookProof/Bell/ChapterBell.lean` and
`BookProof/Bell/ChapterTsirelson.lean` (together with Mathlib's abstract
`tsirelson_inequality`). The algebraic local bound, the two-qubit expectation
$`2\sqrt 2`, and the tightness witness showing $`|\Phi^+\rangle` is an
eigenvector of $`S` with eigenvalue $`2\sqrt 2` are all formally proved; the
philosophical reading of what Bell assumptions mean for Frequentist versus
Bayesian interpretations is explicitly interpretive.
:::

# What the Inequality Bounds

:::paragraph
The Clauser–Horne–Shimony–Holt (CHSH) inequality constrains any *local
hidden-variable* model. Two space-like separated parties, Alice and Bob, each
choose one of two binary measurements — yielding outcomes $`a_0, a_1 \in [-1,1]`
for Alice and $`b_0, b_1 \in [-1,1]` for Bob (in the dichotomic case,
$`\pm 1`). The CHSH combination is
:::

$$`S = a_0 b_0 + a_0 b_1 + a_1 b_0 - a_1 b_1.`

:::paragraph
Suppose a single probability space $`(\Omega, \mu)` carries shared hidden
variables $`\omega \in \Omega` that simultaneously assign values
$`A_0(\omega), A_1(\omega), B_0(\omega), B_1(\omega) \in [-1, 1]` to all four
observables before any measurement choice is made. Pointwise at each $`\omega`,
the CHSH combination obeys $`|S| \le 2` by a three-line factoring argument:
:::

$$`S = a_0(b_0 + b_1) + a_1(b_0 - b_1)`

$$`|S| \le |a_0|\,|b_0 + b_1| + |a_1|\,|b_0 - b_1| \le |b_0 + b_1| + |b_0 - b_1|`

$$`= 2\max(|b_0|, |b_1|) \le 2.`

:::paragraph
In the special case $`b_0, b_1 \in \{-1, +1\}`, one of $`b_0 + b_1` and
$`b_0 - b_1` is $`0` while the other is $`\pm 2`, making the bound immediate;
the identity $`|x + y| + |x - y| = 2\max(|x|, |y|)` shows it holds across the
entire interval $`[-1, 1]`. Integrating over $`(\Omega, \mu)` and applying the
triangle inequality $`|\int S\,d\mu| \le \int |S|\,d\mu \le 2` lifts the pointwise
algebraic bound to the expectation value:
:::

```
#check @BookProof.ChapterBell.chsh_pointwise
#check @BookProof.ChapterBell.chsh_local
```

:::paragraph
Any local hidden-variable model therefore satisfies
$`|\langle A_0 B_0 \rangle + \langle A_0 B_1 \rangle + \langle A_1 B_0 \rangle - \langle A_1 B_1 \rangle| \le 2`.
:::

# Quantum Mechanics Violates It

:::paragraph
Quantum mechanics does not assign joint values to incompatible observables on a
single hidden-variable space. Prepare two qubits in the maximally entangled *Bell
state*
:::

$$`|\Phi^+\rangle = \frac{1}{\sqrt 2}\big(|00\rangle + |11\rangle\big),`

:::paragraph
and choose the Pauli observables
:::

$$`A_0 = \sigma_z, \qquad A_1 = \sigma_x, \qquad B_0 = \frac{\sigma_z + \sigma_x}{\sqrt 2}, \qquad B_1 = \frac{\sigma_z - \sigma_x}{\sqrt 2},`

:::paragraph
acting on Alice's and Bob's qubits respectively (so the two-qubit CHSH operator
is $`S_{\mathrm{op}} = A_0\otimes B_0 + A_0\otimes B_1 + A_1\otimes B_0 - A_1\otimes B_1`).
Let us compute the four correlators directly. Since $`\sigma_z|0\rangle = |0\rangle`,
$`\sigma_z|1\rangle = -|1\rangle`, $`\sigma_x|0\rangle = |1\rangle`, and
$`\sigma_x|1\rangle = |0\rangle`, we have
:::

$$`(\sigma_z \otimes \sigma_z)|\Phi^+\rangle = |\Phi^+\rangle, \qquad (\sigma_x \otimes \sigma_x)|\Phi^+\rangle = |\Phi^+\rangle,`

$$`(\sigma_z \otimes \sigma_x)|\Phi^+\rangle = \frac{|01\rangle - |10\rangle}{\sqrt 2}, \qquad (\sigma_x \otimes \sigma_z)|\Phi^+\rangle = \frac{|10\rangle - |01\rangle}{\sqrt 2}.`

:::paragraph
Taking inner products with $`|\Phi^+\rangle` gives
$`\langle \sigma_z \otimes \sigma_z \rangle = \langle \sigma_x \otimes \sigma_x \rangle = 1`
and $`\langle \sigma_z \otimes \sigma_x \rangle = \langle \sigma_x \otimes \sigma_z \rangle = 0`.
By bilinearity, the four CHSH correlators evaluate to
:::

$$`\langle A_0 \otimes B_0 \rangle = \frac{1}{\sqrt 2}(1 + 0) = +\frac{1}{\sqrt 2}, \qquad \langle A_0 \otimes B_1 \rangle = \frac{1}{\sqrt 2}(1 - 0) = +\frac{1}{\sqrt 2},`

$$`\langle A_1 \otimes B_0 \rangle = \frac{1}{\sqrt 2}(0 + 1) = +\frac{1}{\sqrt 2}, \qquad \langle A_1 \otimes B_1 \rangle = \frac{1}{\sqrt 2}(0 - 1) = -\frac{1}{\sqrt 2}.`

:::paragraph
Combining them with the CHSH signs yields
:::

$$`\langle \Phi^+ | S_{\mathrm{op}} | \Phi^+ \rangle = \frac{1}{\sqrt 2} + \frac{1}{\sqrt 2} + \frac{1}{\sqrt 2} - \left(-\frac{1}{\sqrt 2}\right) = \frac{4}{\sqrt 2} = 2\sqrt 2 \approx 2.828 > 2.`

```
#check @BookProof.ChapterBell.chsh_quantum_value
#check @BookProof.ChapterBell.chsh_quantum_violates_local_bound
```

:::paragraph
Quantum mechanics strictly exceeds the classical local bound $`2`.
:::

# The Tsirelson Bound and Landau's Identity

:::paragraph
The value $`2\sqrt 2` is not merely one convenient violation; it is the exact
*maximum* achievable in quantum mechanics — the *Tsirelson bound*. Why cannot
quantum observables reach the algebraic ceiling $`4`? The structural reason is
*Landau's identity*.
:::

:::paragraph
Let $`A_0, A_1, B_0, B_1` be any four self-adjoint involutions
($`A_i^2 = B_j^2 = \mathbf{1}`) in a unital $`*`-algebra such that Alice's
observables commute with Bob's ($`[A_i, B_j] = 0`). Factor
$`S = A_0(B_0 + B_1) + A_1(B_0 - B_1)` and square it:
:::

$$`S^2 = A_0^2(B_0 + B_1)^2 + A_1^2(B_0 - B_1)^2 + A_0 A_1(B_0 + B_1)(B_0 - B_1) + A_1 A_0(B_0 - B_1)(B_0 + B_1).`

:::paragraph
Because $`A_0^2 = A_1^2 = B_0^2 = B_1^2 = \mathbf{1}`, we have
$`(B_0 + B_1)^2 + (B_0 - B_1)^2 = 2(B_0^2 + B_1^2) = 4\mathbf{1}`, while the
cross factors simplify to $`(B_0 + B_1)(B_0 - B_1) = -(B_0 B_1 - B_1 B_0) = -[B_0, B_1]`
and $`(B_0 - B_1)(B_0 + B_1) = +[B_0, B_1]`. Collecting terms gives *Landau's
identity*:
:::

$$`S^2 = 4\mathbf{1} - [A_0, A_1]\,[B_0, B_1].`

:::paragraph
Look at how cleanly this separates classical from quantum correlations:
:::

 * If either Alice's observables commute ($`[A_0, A_1] = 0`) or Bob's do
   ($`[B_0, B_1] = 0`), the commutator product vanishes, giving
   $`S^2 = 4\mathbf{1}` and recovering the classical bound $`\|S\| \le 2`.
 * In general, $`\|A_i\| = \|B_j\| = 1` implies $`\|[A_0, A_1]\| \le 2` and
   $`\|[B_0, B_1]\| \le 2`, so $`\|S^2\| \le 4 + 4 = 8`, whence
   $`\|S\| \le \sqrt{8} = 2\sqrt 2 = (\sqrt 2)^3`.

:::paragraph
Mathlib proves this universal upper bound in ordered $`*`-algebras as
`tsirelson_inequality`, and `BookProof.ChapterTsirelson` proves that the
two-qubit Pauli tuple above satisfies the CHSH-tuple axioms and *saturates* the
bound: $`|\Phi^+\rangle` is literally an eigenvector of $`S_{\mathrm{op}}` with
eigenvalue $`2\sqrt 2 = (\sqrt 2)^3`:
:::

```
#check @tsirelson_inequality
#check @BookProof.ChapterTsirelson.chshTuple_isCHSHTuple
#check @BookProof.ChapterTsirelson.chshOp_eq_tuple
#check @BookProof.ChapterTsirelson.tsirelson_value_eq
#check @BookProof.ChapterTsirelson.chshOp_eigenvector
#check @BookProof.ChapterTsirelson.tsirelson_bound_tight
```

:::paragraph
Quantum correlations thus sit strictly between the local ceiling $`2` and the
algebraic maximum $`4`, pinned at $`2\sqrt 2` by the commutator structure of
non-commuting involutions.
:::

# The Manuscript's Reading: Stochastic Processes, Frequentists, and Bayesians

:::paragraph
Standard textbooks conclude from the CHSH violation that *local hidden-variable
theories* are ruled out. The source manuscript proposes a sharper diagnosis,
grounded in {ref "deterministic-transformations"}[the stochastic-process theorem]:
the Bell derivation assumes a joint probability space assigning outcomes to all
four measurements $`A_0, A_1, B_0, B_1` across intermediate times — implicitly
treating time-evolution as a *stochastic process*. Yet the stochastic-process
theorem shows that quantum time-evolution is a stochastic process *if and only if
it is deterministic*.
:::

:::paragraph
On this reading, what the Bell inequalities separate is not quantum mechanics
from "any complete statistical theory," but theories whose time-evolution is a
stochastic process from theories with non-deterministic symmetries (which define
no joint probability distribution across intermediate times). Moreover, as
{ref "epr-complete"}[the next chapter] verifies, one can even build an explicit
deterministic theory (inverse-transform sampling) that matches single-experiment
quantum statistics and respects relativistic no-signalling — though matching
bipartite Bell correlations forces its joint decoder to depend on both wings'
measurement settings, violating Bell's factorizability condition.
:::

:::paragraph
The manuscript adds a candid *interpretive* remark comparing Frequentist and
Bayesian readings of probability. The author does not expect a contrived
pseudo-random deterministic theory to replace quantum mechanics in practice.
Even so, once quantum mechanics is viewed as a complete statistical theory,
claiming that deterministic underlying theories are impossible in principle
amounts to insisting on the *Bayesian* reading — where probability itself is a
primitive degree of belief — and ruling out the *Frequentist* reading — where
probabilities arise from missing deterministic information revealed across
events. Just as two logical foundations can be individually consistent while
mutually incompatible, the Bayesian and Frequentist interpretations offer
distinct readings of the same mathematical inequalities.
:::

:::paragraph
This entire philosophical reading is an *interpretive* claim about the meaning
of the Bell assumptions; the machine-verified mathematical core consists of the
local bound $`2`, the two-qubit expectation $`2\sqrt 2`, and the tight
Tsirelson bound $`(\sqrt 2)^3`.
:::

# Summary

 * Any local hidden-variable model satisfies $`|\langle S \rangle| \le 2`,
   proved by factoring $`S = a_0(b_0 + b_1) + a_1(b_0 - b_1)` and using
   $`|b_0 + b_1| + |b_0 - b_1| = 2\max(|b_0|, |b_1|) \le 2`.
 * On the Bell state $`|\Phi^+\rangle = \tfrac{1}{\sqrt 2}(|00\rangle + |11\rangle)`
   with $`A_0 = \sigma_z`, $`A_1 = \sigma_x`, $`B_{0,1} = (\sigma_z \pm \sigma_x)/\sqrt 2`,
   the four correlators are $`+\tfrac{1}{\sqrt 2}, +\tfrac{1}{\sqrt 2}, +\tfrac{1}{\sqrt 2}, -\tfrac{1}{\sqrt 2}`,
   yielding $`\langle S_{\mathrm{op}} \rangle = 2\sqrt 2 > 2`.
 * Landau's identity $`S^2 = 4\mathbf{1} - [A_0, A_1][B_0, B_1]` explains why
   commuting observables stay within $`2` while non-commuting involutions reach
   and saturate Tsirelson's bound $`2\sqrt 2 = (\sqrt 2)^3`
   (`tsirelson_bound_tight`).
 * Interpretively, the manuscript reads the Bell violation as separating
   stochastic-process evolutions from non-deterministic ones, and notes that
   declaring deterministic models impossible in principle privileges a Bayesian
   over a Frequentist view of missing information.
