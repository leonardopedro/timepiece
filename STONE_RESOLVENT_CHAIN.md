# The Stone/resolvent chain — one reading of the whole thread

A reader-level summary of the `BookProof/Toolbox/ChapterStone*` development: what is claimed,
which module proves which step, what is verified, and what is deliberately not done. The
authoritative dated record is `CONSOLIDATED_PLAN.md` — this thread's entries are
§2026-11-29i, k, n, q, r, s and t (the intermediate letters belong to other tracks); the prose
version is the book chapter `Book/StoneResolventChain.lean` (tag `stone-resolvent-chain`).

## The claim

Let `A` and `B` be self-adjoint operators on a Hilbert space, `e^{-itA}` and `e^{-isB}` their
Stone groups. Suppose they commute on a common core `C` — a dense subspace of both domains on
which both generators act and which both groups preserve. Then the resolvents commute, and hence
the groups commute:

```text
e^{-itA} e^{-isB} = e^{-isB} e^{-itA}
```

and `(t, s) ↦ e^{-itA} e^{-isB}` is a two-parameter unitary group solving `∂ₜU = -iAU` and
`∂ₛU = -iBU` on the core. Everything is proved from the spectral-theorem-free presentation of
`UnboundedSelfAdjoint` (graph and resolvent identities only); nothing is assumed beyond the
hypotheses named in each statement.

## The modules, in dependency order

| Module | What it supplies |
| :--- | :--- |
| `ChapterStoneResolvent` | `UnboundedSelfAdjoint` as a record (domain, operator, closed graph, symmetry, self-adjointness); `shift`, `res`, `resCLM`, their identities and norm bound |
| `ChapterStoneGroup` | `WeakMeasurableUnitaryGroup`: the group structure, the generator `G.gen`, and the Yosida approximation `UnboundedSelfAdjoint.yosida_apply` |
| `ChapterStoneUnitary` | `approxU_cauchy`, `tendsto_stoneFun`, `norm_stoneFun`: the Yosida sequence converges strongly and the limit is isometric, which is how `stoneU` is *defined* |
| `ChapterStoneGenerator` | `UnboundedSelfAdjoint.gen_stoneGroup_eq` (`(stoneGroup T).gen = T`) |
| `ChapterStoneMeasurable` | `WeakMeasurableUnitaryGroup.genDomain`/`genOp` and the orbit derivative `hasDerivAt_orbit` |
| `ChapterStoneConverse` | the generator is densely defined, symmetric and self-adjoint: `WeakMeasurableUnitaryGroup.denseDomain`, `.symmetric`, `.selfAdjoint` |
| `ChapterStoneTheorem` | Stone's theorem: `BookProof.ChapterStoneTheorem.stone_bijection`; `UnboundedSelfAdjoint.ext'` (an operator is determined by its domain and action) |
| `ChapterStoneSeparable` | uniqueness: `gen_eq_of_hasDerivAt`, `eq_stoneU_of_hasDerivAt`, `stone_exists_unique_group`, `stone_exists_unique_generator` |
| `ChapterStoneBridge` | `StoneBridge.isStoneFlow_stoneU`, `StoneBridge.exists_stone_flow_of_esa`, and the predicate `StoneBridge.IsStoneFlow` |
| `ChapterStoneEvolution` | the Yosida exponentials and their convergence to the Stone group |
| `ChapterStoneFlows` | the named flows the other tracks consume: `ns_stone_flow`, `lagrangian_stone_flow`, `diagKR_stone_flow`, `ym_fock_stone_flow` |
| `ChapterStoneEigenflow` | `BookProof.StoneEigenflow.isSelfAdjointExtension_eigenvector`, `.stoneFlow_apply_eigenvector` |
| `ChapterStoneTwoParameter` | `GeneratorPairCore` (the common-core record), the two-parameter calculus |
| `ChapterStoneResolventCommute` | the reduction: `resolventsCommute_of_commutesOnCore`, `resCLM_mem_iff_shift_mem`, `resolventsCommute_of_commutesOnCore_shift` |
| `ChapterStoneEigenCore` | `EigenPairData` (shared eigenvectors with real eigenvalues, dense span) and the eigenvector-core discharge |
| `ChapterStoneEigenInstance` | the oscillator instance: `exists_eigenPairData_quadOp_pair`, `exists_stone_group_comm_quadOp` |
| `ChapterStoneTwoParamFlow` | `twoParamFlow` — the joint flow: group law, unitarity, strong continuity, both Schrödinger equations |

## The chain in five steps

1. **Common core to commuting resolvents.** `GeneratorPairCore` bundles a dense `C`, `C ≤ A.domain`,
   `C ≤ B.domain`, invariance under both generators and both groups, and commutation of the
   generators on `C`. `resolventsCommute_of_commutesOnCore` turns that into
   `ResolventsCommute A B`. The one analytic input is that the resolvents map `C` back into `C`; a
   resolvent of a general self-adjoint operator does not preserve a dense core.

2. **What that invariance really is.** `resCLM_mem_iff_shift_mem` proves
   `res l '' C ⊆ C` for every `l ≠ 0` **iff** `A - il` maps `C` onto `C`. So the hypothesis is a
   solvability statement about `A`, not an extra analytic assumption.
   `resolventsCommute_of_commutesOnCore_shift` states the whole reduction in that form.

3. **Commuting resolvents to commuting groups.** `stoneU_mul_comm_of_resolvents`: the resolvent
   commutation identity propagates through the Yosida exponentials to the groups.

4. **Two instances where the invariance hypothesis is free.**
   `BoundedPair` takes the whole space as the core (every field is `Submodule.mem_top`), reducing
   everything to `AB = BA`. `EigenPairData` takes a total family of shared eigenvectors with real
   eigenvalues: on an eigenvector the resolvent is multiplication by `1/(λ - il)`, so the core is
   invariant for free, and commutation on the core is scalar multiplication in two orders
   (`UnboundedSelfAdjoint.commute_on_span`). Both give `stoneU_mul_comm` with no hypothesis.

5. **From identity to dynamics.** `twoParamFlow A B t s = e^{-itA} e^{-isB}` with `twoParamFlow_add`
   (`U(t+t', s+s') = U(t,s)U(t',s')`, where the commutation is spent), unitarity, joint strong
   continuity (`continuous_twoParamFlow`), and the two equations `hasDerivAt_twoParamFlow_t` /
   `hasDerivAt_twoParamFlow_s`.

## The named instance

For a real weight vector `c`, `H_c = Σᵢ cᵢ(-∂ᵢ² + xᵢ²/4)` is symmetric and essentially self-adjoint
on the polynomial–Gauss core (`ChapterHyperbolicQuadraticEsa`), and the product Hermite family is a
Hilbert basis of eigenvectors with eigenvalue `Σᵢ cᵢ(aᵢ + 1/2)`. Two different weight vectors give
two different unbounded operators with a shared eigenbasis, hence:

```text
exists_eigenPairData_quadOp_pair c c'     -- the shared eigenbasis, factored out
exists_stone_group_comm_quadOp c c'       -- commuting Stone groups
exists_twoParamFlow_quadOp c c'           -- the two-parameter group, jointly continuous
exists_twoParamFlow_quadOp_schrodinger c c' -- both Schrödinger equations on the Hermite core
```

No hypothesis, no spectral theorem — but the realizations are existential: the theorems assert that
such operators exist, not which closed extension realizes `H_c`.

## The hypotheses, and which of them are data

A review of the chain asked, for each hypothesis, whether it could be *derived* rather than
assumed. The answer, per field of `GeneratorPairCore` (the only place hypotheses are bundled):

| Hypothesis | Status |
| :--- | :--- |
| `core`, `dense`, `le_left`, `le_right` | data: a core is a choice, and no operator determines it |
| `op_left_mem`, `op_right_mem` | data. `A x = shift (res l x) + il·res l x`, so deriving `x ∈ core → A x ∈ core` needs the shift to map the core into itself — which is the statement being derived |
| `group_left_mem`, `group_right_mem` | derivable **only if the core is closed** (`stoneU_mem_of_closed`, `GeneratorPairCore.group_left_mem_of_closed`): resolvent invariance propagates through the Yosida series. But a closed *dense* submodule is the whole space, so for a dense proper core this route is what fails, and the fields stay independent |
| `commutesOnCore` | derived for an eigenbasis core and for a bounded pair; open in general |
| resolvent invariance (`hresL`, `hresR`) | not extra structure: equivalent to `A - il` mapping the core onto itself (`resCLM_mem_iff_shift_mem`); free for both instances |
| commutation of the groups (given above) | derived by the chain, not assumed |

So in the general case exactly one analytic statement is left — `A - il` onto the core — and the
rest is either a choice of core or an irreducible invariance statement about it. The Yosida
argument is the reason `group_*_mem` cannot simply be dropped: the series `Σ (m!)⁻¹ (t A_n)^m x`
converges in norm, so its limit lies in the *closure* of the core, not in the core.

## What is not proved

- **An unbounded pair whose common core is not spanned by eigenvectors.** By step 2 this is exactly
  the question whether `A - il` maps that core onto itself for every `l ≠ 0` — the sharp form of the
  open item, not a weaker restatement.
- **Identification of the realization.** The oscillator theorems are existential; picking the
  Friedrichs extension explicitly is not done.
- **Bounded-potential widening.** The instance covers quadratic Hamiltonians only.

## How to check it

```bash
export PATH="/home/leo/.elan/bin:$PATH"
lake build BookProof                                  # whole aggregator, no `sorry`
bash scripts/axiom-audit                              # ledger: only propext, choice, Quot.sound
./patches/build-book.sh && ./patches/check-katex.sh    # the prose version renders
```

`evidence/axiom-ledger.tsv` carries one row per declaration; the Stone chain's rows are the
`BookProof.ChapterStoneResolvent.UnboundedSelfAdjoint.*` entries. The cone covers these modules
(`scripts/axiom-audit`), so a new axiom inside them fails the gate.
