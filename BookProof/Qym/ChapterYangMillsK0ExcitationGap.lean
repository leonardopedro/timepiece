import Mathlib
import BookProof.Qym.ChapterYangMillsMomContGap
import BookProof.Qym.ChapterYangMillsSUNSymmetry
import BookProof.Qym.ChapterYangMillsAbelianNoGap
import BookProof.Toolbox.ChapterHermiteGalerkinFriedrichs
import BookProof.Toolbox.ChapterHermiteGraphApprox
import BookProof.ChapterLinftyMultiplication
import BookProof.OSReconstruction.RelativeBoundFormDomain

/-!
# The `k = 0` Lüscher core, `book.tex` 1-Universe constraint reduction, and `SU(N)` coercivity

Workstream `SM8` / `Y13` (`softmodes.md`, `PLAN_LEAN_SPECIALIST_QYM_FLOW.md`):

On the **1-Universe (`n = 1`)** sector of `book.tex`'s nested Fock space, the spatial-translation
momentum generator is `P_tot|_{n=1} = k`.  Because a literal `δ(k)` state is not in `L²(ℝ³_k)`,
`book.tex` implements `P_tot = 0` via the constrained pushforward / concentration limit on
translation-invariant observables.  This module formalizes:

1. **`ymK0Model`** — the `k = 0` Lüscher / 1-Universe center-of-mass inner Hamiltonian
   `h(0, A) = ½ |π_A|² + (g² / 8) Σ_{i,a} (ε_{ijk} f_{abc} A_{j,b} A_{k,c})²`
   on `L²(ℝ^{3 Nc}_A)`, with inner/outer ESA, symmetry, and non-negativity.
2. **`ymMomCont_k0_concentration`** — for every gauge-field core polynomial `P_A` and every
   `ε > 0`, there is a normalized-in-`k` core state `Ψ ∈ polyGaussCore (d := 3 + 3 Nc)` with
   `‖Ψ‖ = ‖pgLp P_A‖` and
   `0 ≤ quadForm (ymMomContModel Nc g fabc).innerHam Ψ - quadForm (ymK0Model ...).innerHam φ ≤ ε`.
   `ymMomCont_k0_concentration_seq` upgrades this to a sequence whose energies converge to the
   `k = 0` core energy. The inner-product factorization `inner_pgLp_liftK_mul_liftA` gives the
   exact gauge-field polynomial observable limit `ymMomCont_k0_observable_expectation`:
   every normalized constrained state `liftK K * liftA P` has the same field-polynomial
   expectations as the `k = 0` core state `P`. The exact fibre-form identity
   `ymMomCont_k0_fiber_quadForm_eq` decomposes the constrained energy as the `k = 0` energy
   plus the cross potential, `ymMomCont_k0_energy_error_bound` controls it by
   `∑_j ‖X_j K‖²`,
   and `ymMomCont_k0_constrained_sequence` packages a sequence of normalized constrained
   states with converging energy, exact field-polynomial expectations, and vanishing momentum
   first-moment sum. `ymMomCont_k0_affine_observable_expectation` gives the exact expectation
   of an affine-in-momentum observable `O₀(A) + Σ_j k_j O_j(A)`, and
   `ymMomCont_k0_affine_observable_limit` shows its expectations converge to the `k = 0`
   core expectation of `O₀` along a constrained sequence.
   `ymMomCont_k0_quadratic_observable_expectation` gives the exact expectation of a
   quadratic-in-momentum observable `O₀(A) + Σ_j k_j O₁_j(A) + Σ_{j,l} k_j k_l O₂_{jl}(A)`,
   and `ymMomCont_k0_quadratic_observable_limit` shows its expectations converge to the
   `k = 0` core expectation of `O₀` along a constrained sequence.
3. **Semisimplicity of `suNGaugeAlgebra N hN` (`N ≥ 2`)** — `suNFabc_ad_injective` and the
   compact-sphere `ℓ¹` lower bound `suNFabc_ad_l1_lower_bound`.
4. **Simon's confining `‖A‖₂` operator lower bound (`suN_ymK0_confining_bound`)** — for every
   `N ≥ 2` and every `g ≠ 0`, there exist `c₁, c₂ > 0` such that
   `c₁ ∑ m ‖coreP m ψ‖² + c₂ ∫ ‖x‖ ‖pgFun p x‖² ≤ quadForm (ymK0Model ...).innerHam ψ`.
5. **Unconditional positive `k = 0` inner form gap (`ymK0_inner_gap`, `suN_ymK0_inner_gap`)**
   — the concentration enclosure of `ymMomCont_k0_concentration` transfers the positive
   `ymMomContModel` gap down to `ymK0Model`, with its closed-domain form
   `ymK0_closure_floor` / `suN_ymK0_closure_floor` and the outer nested-Fock sectors
   `ymK0_outer_gap` / `ymK0_outer_gap_sub` / `suN_ymK0_outer_gap`.
6. **Closed-operator spectral consequences (`ymK0_closure_norm_gap`,
   `ymK0_clExt_eq_zero_iff`, `ymK0_no_low_eigenvalues`, and their `suN_` versions)** —
   `μ ‖x‖ ≤ ‖A x‖` on `clDom`, trivial energy-zero kernel, and no eigenvalues below the gap.
   The bundled `ymK0PosSymOp` / `ymK0InnerFriedrichsUSA` then transfer the gap to the
   Friedrichs self-adjoint realization (`ymK0_friedrichs_form_gap`,
   `ymK0_friedrichs_coercive`, `ymK0_formSpace_norm_bound`, and `suN_` versions).
7. **QED (`g = 0`) negative control (`ymK0_abelian_no_gap`)** — at `g = 0`, `h(0, A)` has
   form infimum `0` on `polyGaussCore (d := 3 * Nc)`.
8. **Inner spectral PVM and gap projection (`ymK0InnerPvm`, `ymK0InnerPvm_Ioo_zero_gap_eq_zero`,
   `ymK0InnerPvm_Iio_zero_eq_zero`, `ymK0InnerPvm_singleton_zero_eq_zero`,
   `ymK0InnerPvm_Iio_gap_eq_zero`, `ymK0InnerPvm_Iio_zero_gap_eq_zero_of_gap`,
   `suN_ymK0InnerPvm_Iio_gap_eq_zero`, and `Ioo` versions)** — conditional Borel PVM on `ℝ`
   for the `k = 0` inner Friedrichs extension, with no spectral mass on `(-∞, μ)` under a form
   gap `μ`; the closed form gap makes this unconditional.
9. **Variational minimizer eigenvector (`ground_state_eigenvector_of_formGap`,
   `ymK0Inner_ground_state_of_minimizer`)** — any unit vector attaining the form-gap floor
   is a ground-state eigenvector with that eigenvalue.
10. **Ground-state spectral projection (`ymK0InnerPvm_singleton_ground_eq_self`,
    `ymK0InnerPvm_ground_minimizer_eq_self`, `ymK0InnerPvm_ground_minimizer_ne_zero`)** — the
    PVM projection at the bottom energy `{μ}` fixes each `μ`-eigenvector, fixes every unit
    minimizer of the form gap, and is nonzero when such a minimizer exists.
11. **Ground-energy projection characterization and rank-one simplicity
    (`ymK0InnerPvm_singleton_eq_self_iff_eigen`, `ymK0InnerPvm_singleton_range_eigen`,
    `HasK0InnerSimpleGroundState`, `ymK0InnerPvm_eq_inner_smul_of_simple_ground`,
    `ymK0InnerPvm_rank_one_of_simple`, `ymK0InnerPvm_simple_ground_range_eq_span`,
    `ymK0InnerPvm_simple_ground_apply_eq_zero_iff`,
    `ymK0InnerPvm_simple_ground_excited_support`,
    `ymK0Inner_simple_ground_strict_gap_off_ground`,
    `ymK0Inner_minimizer_unique_up_to_phase`,
    `ymK0Inner_simple_ground_of_rank_one`,
    `ymK0InnerPvm_simple_ground_excited_projection_eq_sub`,
    `ymK0Inner_quadForm_inf_eq`)** — `p {μ} ψ = ψ` holds for a domain
    vector exactly when it is a `μ`-eigenvector; every fixed vector of `p {μ}` lies in the
    domain and is a `μ`-eigenvector; and a simple unit ground eigenvector makes `p {μ}` the
    rank-one projection `φ ↦ ⟪ψ, φ⟫ ψ`, with range `ℂ • ψ`, kernel `ψ⊥`, and excited
    orthogonal-complement vectors fixed by the spectral projection onto `(μ, ∞)`. Moreover
    under a form gap `μ` and a simple ground state at `μ`, nonzero vectors orthogonal to
    `ψ` have quadratic form strictly above `μ ‖φ‖²`, any two unit minimizers at `μ` are
    proportional, the rank-one projection condition conversely implies a simple ground
    state, the projection onto `(μ, ∞)` equals `φ ↦ φ - ⟪ψ, φ⟫ ψ`, and `μ` is the infimum
    of the quadratic form over unit Friedrichs-domain vectors.
12. **`SU(2)` specialization (`N = 2`, `N_c = 3`, `L²(ℝ⁹)`)** — `su2_ymK0_confining_bound`,
    `su2_ymK0_inner_gap`, `su2_ymK0_outer_gap`, `su2_ymK0_closure_floor`,
    `su2_ymK0_friedrichs_form_gap`, and `su2_ymK0_friedrichs_coercive` state the confining
    lower bound and positive `k = 0` gap consequences directly for the `SU(2)` core, whose
    gauge-field components have spatial indices `i = 0, 1, 2` (`x, y, z`) and colour index
    `a ∈ Fin 3`.
13. **Positivity ingredient for the ground-state simplicity route (`L2Nonnegative`,
    `L2StrictlyPositive`, `K0SemigroupPositivityImproving`)** — the `L²` cone lemmas give
    positive inner products for strictly positive vectors; a positivity-improving semigroup
    sends a nonnegative nonzero ground eigenvector to a strictly positive one, and two
    nonnegative nonzero ground eigenvector candidates at the same energy are not orthogonal.
    Positivity improving itself and the full bridge to `HasK0InnerSimpleGroundState` remain
    open. The real-eigenvector decomposition `L2Real`, `l2Real_eq_posReal_sub_negReal`
    (with disjoint positive/negative parts) and the Perron–Frobenius uniqueness theorem
    `l2_eigenvector_proportional_of_positivityImproving` add the cone-level uniqueness
    step for an operator that is positivity improving at the top of its numerical range;
    `l2_eigenvector_proportional_of_positivityImproving_semigroup` and
    `l2_eigenvector_proportional_of_positivityImproving_nonnegative` specialize this to a
    positivity-improving semigroup at `e^{-t μ}`, while `l2RealPart` / `l2ImagPart` and
    `l2_eigenvector_proportional_of_positivityImproving_conjInvariant` extend the
    uniqueness from real-valued to every complex eigenvector of a conjugation-invariant
    operator.
14. **Resolvent bridge and concrete conjugation invariance** —
    `friedrichsResolvent_numericalRange_bound`, `friedrichsOp_eigen_to_resolvent_eigen`
    and `hasK0InnerSimpleGroundState_of_friedrichsResolvent_positivityImproving` connect
    the top-of-numerical-range bound and the Perron–Frobenius uniqueness theorem to
    `HasK0InnerSimpleGroundState`. The concrete `k = 0` inner conjugation law
    `conjL2_friedrichsResolvent_ymK0PosSymOp` shows that pointwise complex conjugation
    commutes with `friedrichsResolvent (ymK0PosSymOp ...)`; hence the conjugation-invariance
    hypothesis is discharged in
    `hasK0InnerSimpleGroundState_of_friedrichsResolvent_positivityImproving_concrete`.
    `exists_l2Nonnegative_eigenvector_of_positivityImproving_realEigenvector` turns a
    real top eigenvector of a positivity-improving operator into a nonnegative unit
    eigenvector, and
    `hasK0InnerSimpleGroundState_of_friedrichsResolvent_positivityImproving_realEigenvector`
    weakens the concrete bridge existence hypothesis from a nonnegative to a real unit
    `μ`-eigenvector. The conjugation-invariance lemma
    `exists_l2Real_eigenvector_of_conjInvariant` turns any nonzero `μ`-eigenvector of a
    conjugation-invariant operator into a real unit `μ`-eigenvector, so
    `hasK0InnerSimpleGroundState_of_friedrichsResolvent_positivityImproving_eigenvector`
    weakens the bridge existence hypothesis to any unit `μ`-eigenvector. Conversely,
    `friedrichsResolvent_eigen_to_friedrichsOp_eigen`,
    `friedrichsResolvent_real_eigen_to_friedrichsOp_eigen`, and
    `ymK0Inner_resolvent_eigen_to_friedrichsOp_eigen` turn a nonzero (or unit) resolvent
    eigenvector at a real eigenvalue `lam ≠ 0` into an inner unit eigenvector at the real
    energy `lam⁻¹ - 1`. Positivity improving of the concrete resolvent remains open.
    The generic compactness theorem `exists_unit_eigenvector_of_isCompactOperator_pos`
    gives a unit eigenvector at `‖T‖` for any compact positive self-adjoint operator;
    `friedrichsResolvent_exists_unit_eigenvector_of_compact`,
    `ymK0Inner_exists_unit_eigenvector_of_compact_resolvent`, and
    `ymK0Inner_exists_unit_eigenvector_of_compactFormEmbedding` turn compactness of the
    `k = 0` inner resolvent (or of its form embedding) into existence of a unit inner
    eigenvector at a real energy, so the remaining existence input is the Step 3b
    compactness itself. Their `SU(2)` specializations are
    `su2_ymK0Inner_exists_unit_eigenvector_of_compact_resolvent` and
    `su2_ymK0Inner_exists_unit_eigenvector_of_compactFormEmbedding`. With a compact
    resolvent and a simple ground state, `friedrichsOp_form_gap_of_compact_resolvent_simple`
    and its concrete forms `ymK0Inner_exists_quadForm_gap_of_compact_resolvent_simple` /
    `ymK0Inner_exists_quadForm_gap_of_compactFormEmbedding_simple` produce a uniform
    quadratic-form gap on the ground-state orthogonal complement; the `SU(2)`
    specializations are recorded in section 13, including the concrete
    conjugation-free bridge
    `su2_hasK0InnerSimpleGroundState_of_friedrichsResolvent_positivityImproving_concrete`
    the eigen-to-resolvent bridge `su2_ymK0Inner_eigen_to_resolvent_eigen`, the
    numerical-range bound `su2_ymK0_friedrichsResolvent_numericalRange_bound`, and the
    compactness-plus-positivity-improving nonnegative top eigenvector
    `su2_ymK0_friedrichsResolvent_exists_nonnegative_top_eigenvector`, together with the
    positive-norm lemma `su2_ymK0_friedrichsResolvent_norm_ne_zero` and its nonnegative
    unit inner eigenvector consequence
    `su2_ymK0Inner_exists_nonnegative_unit_eigenvector_of_resolvent_compact_positivityImproving`.
    Unconditional Step 3b compactness then discharges the compactness hypothesis, yielding
    `su2_ymK0_friedrichsResolvent_exists_nonnegative_top_eigenvector_of_positivityImproving`
    and the positive-energy nonnegative unit inner eigenvector
    `su2_ymK0Inner_exists_nonnegative_unit_eigenvector_pos_of_positivityImproving`
    (both for `g ≠ 0`, with positivity improving as the only remaining Step 3c input),
    and their strict-positivity upgrades
    `su2_ymK0_friedrichsResolvent_top_eigenvector_strictlyPositive_of_positivityImproving`
    and
    `su2_ymK0Inner_exists_strictlyPositive_unit_eigenvector_pos_of_positivityImproving`;
    Perron–Frobenius uniqueness then makes the top resolvent eigenvector simple
    (`su2_ymK0_friedrichsResolvent_top_eigenvector_unique_of_positivityImproving`), and
    the explicit top-energy Step 3c specialization
    `su2_hasK0InnerSimpleGroundState_top_of_positivityImproving` gives
    `HasK0InnerSimpleGroundState` at `‖(P + 1)⁻¹‖⁻¹ - 1` with positivity improving as the
    only remaining input.  The top energy is strictly positive for `g ≠ 0` by
    `su2_ymK0_friedrichs_form_gap_top_pos`.  The sharp top energy form gap
    `su2_ymK0_friedrichs_form_gap_top` then combines with compact resolvent and the simple
    top state to give the excited-state orthogonal-complement form gap
    `su2_ymK0Inner_exists_excited_form_gap_of_positivityImproving` (`δ > 0`); its
    operator corollaries exclude every orthogonal-complement real eigenvalue below
    `μ + δ` (`su2_ymK0Inner_no_excited_eigenvalue_below_gap_of_positivityImproving`)
    and give excited-state coercivity
    `su2_ymK0Inner_excited_coercive_of_positivityImproving`, which yields the explicit
    excited resolvent contraction bound
    `su2_ymK0Inner_excited_resolvent_bound_of_positivityImproving` off the top
    ground vector.  At `q = 0` the fibre model has the `k = 0` inner domain and
    resolvent, transferring this bound to
    `su2_ymK0FiberModel_zero_excited_resolvent_bound_of_positivityImproving`; the
    explicit operator comparison `su2_ymK0FiberModel_zero_friedrichsOp_eq_of_coe`
    transfers the fibre excited-state form gap, no-eigenvalue exclusion, and
    coercivity as `su2_ymK0FiberModel_zero_exists_excited_form_gap_of_positivityImproving`,
    `su2_ymK0FiberModel_zero_no_excited_eigenvalue_below_gap_of_positivityImproving`,
    and `su2_ymK0FiberModel_zero_excited_coercive_of_positivityImproving`.  At the top
    energy `μ = ‖(P + 1)⁻¹‖⁻¹ - 1`, the `SU(2)` inner PVM package
    `su2_ymK0InnerPvm_top_ground_projection_of_positivityImproving` records the empty
    projections on `(-∞, μ)` and `(0, μ)`, the rank-one projection at `{μ}`, and the
    complementary `(μ, ∞)` projection.  The geometric iterate decay
    `su2_ymK0Inner_excited_resolvent_iterate_bound_of_positivityImproving` and its
    zero-momentum fibre transport
    `su2_ymK0FiberModel_zero_excited_resolvent_iterate_bound_of_positivityImproving`
    record `‖(P + 1)⁻¹ ^ n u‖ ≤ (1 / (μ + δ + 1))^n ‖u‖` on `ψ⊥` for every `n`.
15. **Step 3b Galerkin-tail equivalence and compactness discharge** — the toolbox theorem
    `isCompactOperator_tendsto_norm_sub_starProjection_comp` gives a vanishing Galerkin
    tail for every compact operator, and `ymK0_compactFormEmbedding_iff_tail_tendsto`
    shows that, for every Hilbert basis `b`, the `k = 0` Galerkin-tail condition is
    equivalent to compactness of the form embedding. The Rellich compactness input is
    then discharged by cutoff approximation and Hermite truncation: the Hermite-tail
    estimate `htrunc_tail_bound_of_ann` and the finite-dimensional truncation `htruncCLM`
    combine with the cutoff `cutCLFun`, annihilation estimate `annCutLp_norm_sq_le`, and
    the approximating form embeddings `approxFormExt`, `norm_formExt_sub_approxFormExt_le`,
    `approxFormExt_seq_bound`, and `isCompactOperator_formExt_of_confining` to prove
    `ymK0_compactFormEmbedding_of_confining`, `suN_ymK0_compactFormEmbedding` (all
    `N ≥ 2`, `g ≠ 0`), and `su2_ymK0_compactFormEmbedding` (`g ≠ 0`). No Rellich input
    remains. Composing this compactness with the compact-resolvent transfer gives
    `su2_ymK0_friedrichsResolvent_isCompactOperator` (`g ≠ 0`), and composing with the
    compact-form-embedding eigenvector theorem gives the unconditional `SU(2)` unit inner
    eigenvector `su2_ymK0Inner_exists_unit_eigenvector` (`g ≠ 0`). The inner form gap
    then gives a positive-energy unit inner eigenvector
    `su2_ymK0Inner_exists_unit_eigenvector_pos` (`g ≠ 0`) and a unit concrete resolvent
    eigenvector `su2_ymK0Inner_exists_resolvent_unit_eigenvector` at an eigenvalue in
    `(0, 1)`.
16. **Step 2b strong-resolvent continuity `k → 0` under the momentum cross potential** —
    the abstract positive form perturbation `posSquarePerturb` adds `t² W` on the same
    form domain; `posSquarePerturb_quadForm`, `norm_friedrichsResolvent_le_one`,
    `form_expr_le_resolvent_inner`, `re_inner_posSquarePerturb_le`,
    `friedrichsResolvent_posSquarePerturb_isSelfAdjoint`,
    `friedrichsResolvent_posSquarePerturb_shift`,
    `tendsto_posSquarePerturb_on_shift_range`, `tendsto_inner_posSquarePerturb`, and
    `tendsto_friedrichsResolvent_posSquarePerturb` prove strong resolvent continuity
    `(P + t² W + 1)⁻¹ → (P + 1)⁻¹` from density of the core shift range. For an arbitrary
    family `W a → 0` pointwise on the core, `tendsto_posPerturb_on_shift_range`,
    `tendsto_inner_posPerturb`, and `tendsto_friedrichsResolvent_posPerturb` give the
    family strong-resolvent continuity with `t = 1`.
    `ymK0_shiftRange_dense` supplies that density from `ymK0_inner_esa`. On the concrete
    `k = 0` core, `kFiberCrossForm` is the fibre cross form `(q × A)_{i,a}`,
    `kFiberCrossOp` is the positive Weyl operator `½ Σ_{i,a} (q × A)_{i,a}²`,
    `kFiberCrossOp_sym` / `kFiberCrossOp_nonneg` give its symmetry and non-negativity, and
    `ymK0_fiber_strong_resolvent_continuity` proves the concrete `k → 0` strong
    resolvent continuity for every fixed momentum direction `q`, with `SU(2)`
    specialization `su2_ymK0_fiber_strong_resolvent_continuity`. The fixed-momentum fibre
    model `ymK0FiberModel` has forms `(q × A)_{i,a}` and the commutator forms;
    `kFiberCrossOp_quadForm` computes the cross potential's quadratic form,
    `ymK0FiberModel_quadForm_eq` and `ymK0FiberModel_quadForm_eq_posSquarePerturb`
    identify the fibre form with the `k = 0` form plus `kFiberCrossOp`, the scaled form
    identity is `ymK0FiberModel_quadForm_eq_fiberPosSymOp` (using
    `kFiberCrossForm_smul`), and `ymK0FiberPosSymOp` / `ymK0_fiberModel_strong_resolvent_continuity`
    package the fibre operator and its strong resolvent continuity as `t → 0`, with
    `SU(2)` specialization `su2_ymK0_fiberModel_strong_resolvent_continuity`. The fibre
    model's own positive symmetric operator `ymK0FiberModelPosSymOp` is identified with
    `ymK0FiberPosSymOp` by polarization (`ymK0FiberPosSymOp_op_eq`,
    `ymK0FiberPosSymOp_eq_fiberModelPosSymOp`), giving the model's own strong-resolvent
    continuity `ymK0_fiberModel_op_strong_resolvent_continuity` and its `SU(2)`
    specialization `su2_ymK0_fiberModel_op_strong_resolvent_continuity`. The same continuity
    holds for every momentum vector `q → 0` in `ℝ³`: `continuous_kFiberCrossOp_apply` and
    `kFiberCrossOp_zero_apply` give `W_q → 0` pointwise, yielding
    `ymK0_fiberModel_strong_resolvent_continuity_all_directions`,
    `ymK0_fiberModel_op_strong_resolvent_continuity_all_directions`, and
    `su2_ymK0_fiberModel_strong_resolvent_continuity_all_directions`.  Each fixed-momentum
    level, `re_inner_posSquarePerturb_mono`, `norm_sub_posSquarePerturb_sq_le`, and
    `tendsto_friedrichsResolvent_of_dominated_posSquarePerturb` handle a family of positive
    form perturbations dominated by `c(q) W_*`; `kFiberCoordOp` (`kFiberCoordOp_sym`,
    `kFiberCoordOp_nonneg`, `kFiberCoordOp_quadForm`),
    `kFiberCrossOp_quadForm_le_coord`, and `kFiberCrossOp_quadForm_le_coord_core` give the
    domination on the core, and `ymK0_fiberModel_strong_resolvent_continuity_momentum` with
    `SU(2)` specialization `su2_ymK0_fiberModel_strong_resolvent_continuity_momentum`
    proves strong-resolvent continuity as the whole momentum vector `q → 0`.  Each fixed-momentum
    fibre already carries the positive `k = 0` form gap (`ymK0FiberModel_inner_gap`,
    `ymK0FiberModelPosSymOp_inner_gap`, `ymK0FiberPosSymOp_inner_gap`) and its bundled
    Friedrichs realization inherits it (`ymK0FiberModelPosSymOp_dense`,
    `ymK0FiberModelFriedrichsUSA`, `ymK0FiberModel_friedrichs_form_gap`,
    `ymK0FiberModel_friedrichs_coercive`); the fibre form-completion norm bound and
    resolvent numerical-range bound are `ymK0FiberModel_formSpace_norm_bound` and
    `ymK0FiberModel_friedrichsResolvent_numericalRange_bound`, with `SU(2)`
    specializations `su2_ymK0FiberModel_friedrichs_form_gap`,
    `su2_ymK0FiberModel_friedrichs_coercive`, and
    `su2_ymK0FiberModel_friedrichsResolvent_numericalRange_bound`; the fibre closure
    inherits the floor in norm form (`ymK0FiberModel_closure_floor`,
    `ymK0FiberModel_closure_norm_gap`, `ymK0FiberModel_clExt_eq_zero_iff`,
    `ymK0FiberModel_no_low_eigenvalues`), with `SU(2)` specializations
    `su2_ymK0FiberModel_closure_floor`, `su2_ymK0FiberModel_closure_norm_gap`, and
    `su2_ymK0FiberModel_no_low_eigenvalues`; the bundled fibre Friedrichs operator
    also has no zero-energy state or sub-gap eigenvalue
    (`ymK0FiberModel_friedrichs_op_eq_zero_iff`,
    `ymK0FiberModel_friedrichs_no_low_eigenvalues`, and their `SU(2)` forms
    `su2_ymK0FiberModel_friedrichs_op_eq_zero_iff`,
    `su2_ymK0FiberModel_friedrichs_no_low_eigenvalues`).  The `q = 0` end of the fibre
    family is identified with the `k = 0` model at operator level
    (`ymK0FiberPosSymOp_zero`, `ymK0FiberModelPosSymOp_zero_eq`,
    `ymK0FiberModel_zero_innerHam_eq`, `ymK0FiberModel_zero_friedrichsResolvent_eq`),
    with the same inner and outer essential self-adjointness statements, outer Fock
    Hamiltonian, and Friedrichs domain (`ymK0FiberModel_zero_inner_esa`,
    `ymK0FiberModel_zero_outerHam_eq`, `ymK0FiberModel_zero_outer_esa`,
    `ymK0FiberModel_zero_friedrichs_domain_eq`), and `SU(2)` forms
    `su2_ymK0FiberModelPosSymOp_zero_eq`, `su2_ymK0FiberModel_zero_friedrichsResolvent_eq`,
    `su2_ymK0FiberModel_zero_inner_esa`, `su2_ymK0FiberModel_zero_outerHam_eq`,
    `su2_ymK0FiberModel_zero_outer_esa`, `su2_ymK0FiberModel_zero_friedrichs_domain_eq`.

## Honest boundary

Step 2b strong-resolvent continuity `k → 0` is proved in item 16 at the form/resolvent
level for the positive cross-potential perturbation `P + t² W_q`, with the fixed-momentum
fibre model `ymK0FiberModel` identified on the core by
`ymK0FiberModel_quadForm_eq_fiberPosSymOp` and at operator level by
`ymK0FiberPosSymOp_eq_fiberModelPosSymOp`, with fixed-direction continuity
`ymK0_fiberModel_op_strong_resolvent_continuity`, all-direction `q → 0` continuity
`ymK0_fiberModel_op_strong_resolvent_continuity_all_directions`, and the full momentum-vector
continuity `ymK0_fiberModel_strong_resolvent_continuity_momentum` /
`su2_ymK0_fiberModel_strong_resolvent_continuity_momentum`. The full `book.tex`
momentum-constraint measure identification and degree-`≥ 3` momentum or general bounded
observable limit remain open; the form-level constrained-state sequence, exact gauge-field
polynomial expectation factorization, and affine- and quadratic-in-momentum observable
limits are proved.
Step 3c
(Perron–Frobenius ground-state simplicity yielding `λ₁(h(0)) - λ₀(h(0)) > 0`) is **not**
proved here and remains open. Step 3b compactness of the `k = 0` form embedding is proved
in item 15. No Clay/OS 4D continuum Yang–Mills mass gap is claimed.
-/

namespace BookProof.YangMillsK0ExcitationGap

open MeasureTheory Complex MvPolynomial Filter Topology
open scoped InnerProductSpace BigOperators

open BookProof.Phi4
open BookProof.YangMillsMomCont
open BookProof.YangMillsMomContGap
open BookProof.YangMillsSUNSymmetry
open BookProof.YangMillsHermite
open BookProof.YangMillsNonAbelianEsa
open BookProof.YangMillsFriedrichs
open BookProof.YangMillsAbelianNoGap
open BookProof.SqueezedGaussStates
open BookProof.HermiteProductCore
open BookProof.FarisLavine
open BookProof.EsaClosure
open BookProof.BookBrstYangMills
open BookProof.FriedrichsExtension
open BookProof.FriedrichsExtension.FormDom
open BookProof.FriedrichsCanonical
open BookProof.HashimotoShiftInvert
open BookProof.FriedrichsFormGap
open BookProof.SecondQuantizationFriedrichs
open BookProof.ChapterStoneResolvent
open BookProof.HermiteGalerkin
open BookProof.ChapterSpectralMultiplication
open BookProof.ChapterSpectralPvmGeneral
open BookProof.ChapterPvmMeasure
open BookProof.ChapterBorelFunctionalCalculus
open BookProof.ChapterCayleyTransform
open BookProof.ChapterCayleySpectralModel
open BookProof.StoneBridge
open BookProof.OSReconstruction

noncomputable section

/-! ## 1. The `k = 0` Lüscher / 1-Universe center-of-mass model `ymK0Model` -/

/-- Gauge-field coordinate index `A_{j,a}` inside `Fin (3 * Nc)`. -/
def ymK0Coord (Nc : ℕ) (j : Fin 3) (a : Fin Nc) : Fin (3 * Nc) :=
  finProdFinEquiv (j, a)

/-- Non-abelian magnetic component at `k = 0`:
`(g/2) Σ_{j,l} ε_{ijl} Σ_{b,c} f_{abc} A_{j,b} A_{l,c}`. -/
def ymK0CommForm (Nc : ℕ) (g : ℝ) (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) (i : Fin 3)
    (a : Fin Nc) : MvPolynomial (Fin (3 * Nc)) ℂ :=
  (((g / 2 : ℝ) : ℂ) • ∑ j : Fin 3, ∑ l : Fin 3, ((levi i j l : ℝ) : ℂ) •
    (∑ b : Fin Nc, ∑ c : Fin Nc, ((fabc a b c : ℝ) : ℂ) •
      (X (ymK0Coord Nc j b) * X (ymK0Coord Nc l c))))

theorem realCoeff_ymK0CommForm (Nc : ℕ) (g : ℝ) (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ)
    (i : Fin 3) (a : Fin Nc) : RealCoeff (ymK0CommForm Nc g fabc i a) := by
  unfold ymK0CommForm
  refine RealCoeff.smul ?_
  refine RealCoeff.sum (s := Finset.univ) fun j _ =>
    RealCoeff.sum (s := Finset.univ) fun l _ => ?_
  refine RealCoeff.smul ?_
  refine RealCoeff.sum (s := Finset.univ) fun b _ =>
    RealCoeff.sum (s := Finset.univ) fun c _ => ?_
  refine RealCoeff.smul ?_
  exact (realCoeff_X _).mul (realCoeff_X _)

/-- The `k = 0` Lüscher / 1-Universe center-of-mass inner Yang–Mills model on `L²(ℝ^{3 Nc})`. -/
def ymK0Model (Nc : ℕ) (g : ℝ) (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) :
    Model (3 * Nc) (3 * Nc) (3 * Nc) where
  momentum := id
  distinct := Function.injective_id
  form r := ymK0CommForm Nc g fabc (finProdFinEquiv.symm r).1 (finProdFinEquiv.symm r).2
  real_form _ := realCoeff_ymK0CommForm Nc g fabc _ _

theorem ymK0_inner_esa (Nc : ℕ) (g : ℝ) (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) :
    EssentiallySelfAdjointOn (polyGaussCore (d := 3 * Nc))
      (ymK0Model Nc g fabc).innerHam :=
  Model.inner_esa _

theorem ymK0_inner_symmetric (Nc : ℕ) (g : ℝ) (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) :
    SymmetricOn (polyGaussCore (d := 3 * Nc)) (ymK0Model Nc g fabc).innerHam :=
  Model.symmetric _

theorem ymK0_inner_nonneg (Nc : ℕ) (g : ℝ) (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) :
    ∀ x : polyGaussCore (d := 3 * Nc),
      0 ≤ quadForm (ymK0Model Nc g fabc).innerHam x :=
  Model.nonneg _

theorem ymK0_outer_esa (Nc : ℕ) (g : ℝ) (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) :
    EssentiallySelfAdjointOn
      (FockStatistics.hbosonicFockDom (L2dSpace (3 * Nc)) polyGaussCore)
      (ymK0Model Nc g fabc).outerHam :=
  Model.outer_esa _

private theorem model_quadForm_eq {d n r : ℕ} (M : Model d n r) (x : polyGaussCore (d := d)) :
    quadForm M.innerHam x =
      (1 / 2 : ℝ) * (∑ m : Fin n,
          ‖((coreRepPoly d).op (momOp (M.momentum m)) x : L2d d)‖ ^ 2) +
        (1 / 2 : ℝ) * (∑ j : Fin r,
          ‖((coreRepPoly d).op (mulOp (M.form j)) x : L2d d)‖ ^ 2) := by
  have hpi : ∀ m : Fin n,
      SymmetricOn polyGaussCore (polyGaussCore.subtype.comp
        ((coreRepPoly d).op (momOp (M.momentum m)))) :=
    fun m => (coreRepPoly d).symmetricOn_op (momOp_polySym (M.momentum m))
  have hB : ∀ j : Fin r,
      SymmetricOn polyGaussCore (polyGaussCore.subtype.comp
        ((coreRepPoly d).op (mulOp (M.form j)))) :=
    fun j => (coreRepPoly d).symmetricOn_op (mulOp_polySym (M.real_form j))
  exact weylOpDom_quadForm hpi hB x

private lemma coreRepPoly_equiv_symm_pgLp {d : ℕ} (p : MvPolynomial (Fin d) ℂ) :
    (coreRepPoly d).equiv.symm ⟨pgLp p, pgLp_mem_core p⟩ = p := by
  apply pgMap_injective
  rw [pgMap_apply, pgMap_apply]
  exact ((coreRepPoly d).coe_symm ⟨pgLp p, pgLp_mem_core p⟩).symm

private lemma coreRepPoly_coe_op_pgLp {d : ℕ}
    (T : Module.End ℂ (MvPolynomial (Fin d) ℂ)) (p : MvPolynomial (Fin d) ℂ) :
    (((coreRepPoly d).op T ⟨pgLp p, pgLp_mem_core p⟩ : polyGaussCore (d := d)) : L2d d) =
      pgLp (T p) := by
  rw [(coreRepPoly d).coe_op, coreRepPoly_equiv_symm_pgLp]

theorem ymK0_quadForm_eq (Nc : ℕ) (g : ℝ) (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ)
    (p : MvPolynomial (Fin (3 * Nc)) ℂ) :
    quadForm (ymK0Model Nc g fabc).innerHam ⟨pgLp p, pgLp_mem_core p⟩ =
      (1 / 2 : ℝ) * (∑ m : Fin (3 * Nc), ‖pgLp (momOp m p)‖ ^ 2) +
        (1 / 2 : ℝ) * (∑ i : Fin 3, ∑ a : Fin Nc,
          ‖pgLp (mulOp (ymK0CommForm Nc g fabc i a) p)‖ ^ 2) := by
  rw [model_quadForm_eq (ymK0Model Nc g fabc) ⟨pgLp p, pgLp_mem_core p⟩]
  refine congrArg₂ (· + ·) (congrArg ((1 / 2 : ℝ) * ·) ?_) (congrArg ((1 / 2 : ℝ) * ·) ?_)
  · refine Finset.sum_congr rfl fun m _ => ?_
    rw [show (ymK0Model Nc g fabc).momentum m = m from rfl, coreRepPoly_coe_op_pgLp]
  · rw [← Fintype.sum_prod_type' (fun i a => ‖pgLp (mulOp (ymK0CommForm Nc g fabc i a) p)‖ ^ 2)]
    refine Fintype.sum_equiv finProdFinEquiv.symm _ _ fun r => ?_
    dsimp only [ymK0Model]
    rw [coreRepPoly_coe_op_pgLp]

/-! ## 2. `book.tex` 1-Universe `P₁ = k = 0` constraint concentration reduction -/

/-- Embed momentum-only polynomials `ℂ[k₁,k₂,k₃]` into `ℂ[k, A]`. -/
def liftK (Nc : ℕ) : MvPolynomial (Fin 3) ℂ →ₐ[ℂ] MvPolynomial (Fin (3 + 3 * Nc)) ℂ :=
  MvPolynomial.rename (kCoord Nc)

/-- Embed field-only polynomials `ℂ[A]` into `ℂ[k, A]`. -/
def liftA (Nc : ℕ) : MvPolynomial (Fin (3 * Nc)) ℂ →ₐ[ℂ] MvPolynomial (Fin (3 + 3 * Nc)) ℂ :=
  MvPolynomial.rename (fun p => finSumFinEquiv (Sum.inr p))

private def isKPred (Nc : ℕ) (r : Fin (3 + 3 * Nc)) : Prop := r.val < 3

private instance (Nc : ℕ) : DecidablePred (isKPred Nc) :=
  fun r => inferInstanceAs (Decidable (r.val < 3))

private def subK_equiv (Nc : ℕ) : Fin 3 ≃ {r : Fin (3 + 3 * Nc) // isKPred Nc r} where
  toFun i := ⟨kCoord Nc i, by simp [isKPred, kCoord]⟩
  invFun r := ⟨r.1.val, r.2⟩
  left_inv i := by ext; simp [kCoord]
  right_inv r := by ext; simp [kCoord]

private def subA_equiv (Nc : ℕ) : Fin (3 * Nc) ≃ {r : Fin (3 + 3 * Nc) // ¬ isKPred Nc r} where
  toFun p := ⟨finSumFinEquiv (Sum.inr p), by simp [isKPred]⟩
  invFun r := ⟨r.1.val - 3, by have := r.2; simp [isKPred] at this; omega⟩
  left_inv p := by ext; simp
  right_inv r := by
    ext; have := r.2; simp [isKPred] at this; simp [Nat.add_sub_of_le this]

/-- Measure-preserving split of `Fin (3 + 3 * Nc) → ℝ` into `(Fin 3 → ℝ) × (Fin (3 * Nc) → ℝ)`. -/
private def splitKAEquiv (Nc : ℕ) :
    (Fin (3 + 3 * Nc) → ℝ) ≃ᵐ (Fin 3 → ℝ) × (Fin (3 * Nc) → ℝ) :=
  (MeasurableEquiv.piEquivPiSubtypeProd (fun _ => ℝ) (isKPred Nc)).trans
    (MeasurableEquiv.prodCongr
      (MeasurableEquiv.piCongrLeft (fun _ => ℝ) (subK_equiv Nc).symm)
      (MeasurableEquiv.piCongrLeft (fun _ => ℝ) (subA_equiv Nc).symm))

private lemma volume_preserving_splitKA (Nc : ℕ) :
    MeasurePreserving (splitKAEquiv Nc) volume (volume.prod volume) := by
  have h1 := volume_preserving_piEquivPiSubtypeProd (fun _ : Fin (3 + 3 * Nc) => ℝ) (isKPred Nc)
  have h2 := volume_measurePreserving_piCongrLeft
    (fun _ : Fin 3 => ℝ) (subK_equiv Nc).symm
  have h3 := volume_measurePreserving_piCongrLeft
    (fun _ : Fin (3 * Nc) => ℝ) (subA_equiv Nc).symm
  exact (h2.prod h3).comp h1

private lemma splitKAEquiv_symm_kCoord (Nc : ℕ) (k : Fin 3 → ℝ) (a : Fin (3 * Nc) → ℝ)
    (i : Fin 3) :
    (splitKAEquiv Nc).symm (k, a) (kCoord Nc i) = k i := by
  have hp : isKPred Nc (kCoord Nc i) := by simp [isKPred, kCoord]
  have h1 : (splitKAEquiv Nc).symm (k, a) (kCoord Nc i) =
      (MeasurableEquiv.piEquivPiSubtypeProd (fun _ => ℝ) (isKPred Nc)).symm
        (((MeasurableEquiv.piCongrLeft (fun _ => ℝ) (subK_equiv Nc).symm).symm k),
         ((MeasurableEquiv.piCongrLeft (fun _ => ℝ) (subA_equiv Nc).symm).symm a))
        (kCoord Nc i) := rfl
  rw [h1, MeasurableEquiv.piEquivPiSubtypeProd_symm_apply]
  dsimp only
  rw [dif_pos hp]
  rfl

private lemma splitKAEquiv_symm_inr (Nc : ℕ) (k : Fin 3 → ℝ) (a : Fin (3 * Nc) → ℝ)
    (p : Fin (3 * Nc)) :
    (splitKAEquiv Nc).symm (k, a) (finSumFinEquiv (Sum.inr p)) = a p := by
  have hp : ¬ isKPred Nc (finSumFinEquiv (Sum.inr p)) := by simp [isKPred]
  have h1 : (splitKAEquiv Nc).symm (k, a) (finSumFinEquiv (Sum.inr p)) =
      (MeasurableEquiv.piEquivPiSubtypeProd (fun _ => ℝ) (isKPred Nc)).symm
        (((MeasurableEquiv.piCongrLeft (fun _ => ℝ) (subK_equiv Nc).symm).symm k),
         ((MeasurableEquiv.piCongrLeft (fun _ => ℝ) (subA_equiv Nc).symm).symm a))
        (finSumFinEquiv (Sum.inr p)) := rfl
  rw [h1, MeasurableEquiv.piEquivPiSubtypeProd_symm_apply]
  dsimp only
  rw [dif_neg hp]
  simp [MeasurableEquiv.piCongrLeft, subA_equiv]

private lemma norm_toLp_sq {d : ℕ} (x : Fin d → ℝ) :
    ‖WithLp.toLp 2 x‖ ^ 2 = ∑ r : Fin d, x r ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  exact Finset.sum_congr rfl fun r _ => by simp [sq_abs]

private lemma gaussD_splitKA (Nc : ℕ) (k : Fin 3 → ℝ) (a : Fin (3 * Nc) → ℝ) :
    gaussD (WithLp.toLp 2 ((splitKAEquiv Nc).symm (k, a))) =
      gaussD (WithLp.toLp 2 k) * gaussD (WithLp.toLp 2 a) := by
  unfold gaussD
  rw [← Real.exp_add]
  congr 1
  rw [norm_toLp_sq, norm_toLp_sq, norm_toLp_sq]
  have hsum : (∑ r : Fin (3 + 3 * Nc), ((splitKAEquiv Nc).symm (k, a) r) ^ 2) =
      (∑ i : Fin 3, k i ^ 2) + ∑ p : Fin (3 * Nc), a p ^ 2 := by
    let e := finSumFinEquiv (m := 3) (n := 3 * Nc)
    have hk : ∀ i : Fin 3, e (Sum.inl i) = kCoord Nc i := fun i => by ext; simp [e, kCoord]
    rw [← Fintype.sum_equiv e
      (fun s => ((splitKAEquiv Nc).symm (k, a) (e s)) ^ 2)
      (fun r => ((splitKAEquiv Nc).symm (k, a) r) ^ 2) (fun _ => rfl)]
    rw [Fintype.sum_sum_type]
    refine congrArg₂ (· + ·) ?_ ?_
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [hk i, splitKAEquiv_symm_kCoord]
    · refine Finset.sum_congr rfl fun p _ => ?_
      rw [show e (Sum.inr p) = finSumFinEquiv (Sum.inr p) from rfl, splitKAEquiv_symm_inr]
  rw [hsum]; ring

private lemma pgFun_liftK_mul_liftA (Nc : ℕ)
    (K : MvPolynomial (Fin 3) ℂ) (P : MvPolynomial (Fin (3 * Nc)) ℂ)
    (k : Fin 3 → ℝ) (a : Fin (3 * Nc) → ℝ) :
    pgFun (liftK Nc K * liftA Nc P) (WithLp.toLp 2 ((splitKAEquiv Nc).symm (k, a))) =
      pgFun K (WithLp.toLp 2 k) * pgFun P (WithLp.toLp 2 a) := by
  have hK : MvPolynomial.eval (fun r => (((splitKAEquiv Nc).symm (k, a) r : ℝ) : ℂ)) (liftK Nc K) =
      MvPolynomial.eval (fun i => ((k i : ℝ) : ℂ)) K := by
    simp only [liftK, MvPolynomial.eval_rename]
    have hfun : ((fun r => (((splitKAEquiv Nc).symm (k, a) r : ℝ) : ℂ)) ∘ kCoord Nc) =
        fun i => ((k i : ℝ) : ℂ) := by
      funext i
      exact congrArg (fun r : ℝ => (r : ℂ)) (splitKAEquiv_symm_kCoord Nc k a i)
    rw [hfun]
  have hP : MvPolynomial.eval (fun r => (((splitKAEquiv Nc).symm (k, a) r : ℝ) : ℂ)) (liftA Nc P) =
      MvPolynomial.eval (fun p => ((a p : ℝ) : ℂ)) P := by
    simp only [liftA, MvPolynomial.eval_rename]
    have hfun :
        ((fun r => (((splitKAEquiv Nc).symm (k, a) r : ℝ) : ℂ)) ∘
          fun p => finSumFinEquiv (Sum.inr p)) = fun p => ((a p : ℝ) : ℂ) := by
      funext p
      exact congrArg (fun r : ℝ => (r : ℂ)) (splitKAEquiv_symm_inr Nc k a p)
    rw [hfun]
  simp only [pgFun, map_mul]
  rw [hK, hP, gaussD_splitKA]
  push_cast; ring

private lemma norm_pgLp_sq_eq_int {d : ℕ} (p : MvPolynomial (Fin d) ℂ) :
    ‖pgLp p‖ ^ 2 = ∫ x : Vd d, ‖pgFun p x‖ ^ 2 := by
  rw [← Complex.ofReal_inj]
  have h1 : ((‖pgLp p‖ ^ 2 : ℝ) : ℂ) = inner ℂ (pgLp p) (pgLp p) := by
    exact_mod_cast (inner_self_eq_norm_sq_to_K (pgLp p)).symm
  rw [h1, L2.inner_def]
  have h2 : (fun x : Vd d => inner ℂ ((pgLp p : Vd d → ℂ) x) ((pgLp p : Vd d → ℂ) x)) =ᵐ[volume]
      fun x : Vd d => ((‖pgFun p x‖ ^ 2 : ℝ) : ℂ) := by
    filter_upwards [pgLp_coeFn p] with x hx
    rw [hx]
    exact_mod_cast inner_self_eq_norm_sq_to_K (pgFun p x)
  rw [integral_congr_ae h2]
  exact integral_ofReal

private lemma integrable_pgFun_sq' {d : ℕ} (p : MvPolynomial (Fin d) ℂ) :
    Integrable (fun x : Vd d => ‖pgFun p x‖ ^ 2) :=
  (memLp_two_iff_integrable_sq_norm (continuous_pgFun p).aestronglyMeasurable).mp (memLp_pgFun p)

theorem norm_pgLp_liftK_mul_liftA_sq (Nc : ℕ)
    (K : MvPolynomial (Fin 3) ℂ) (P : MvPolynomial (Fin (3 * Nc)) ℂ) :
    ‖pgLp (liftK Nc K * liftA Nc P)‖ ^ 2 = ‖pgLp K‖ ^ 2 * ‖pgLp P‖ ^ 2 := by
  rw [norm_pgLp_sq_eq_int, norm_pgLp_sq_eq_int, norm_pgLp_sq_eq_int]
  have htoLp := ((PiLp.volume_preserving_toLp (Fin (3 + 3 * Nc))).integral_comp
    (MeasurableEquiv.toLp 2 (Fin (3 + 3 * Nc) → ℝ)).measurableEmbedding
    (fun x => ‖pgFun (liftK Nc K * liftA Nc P) x‖ ^ 2)).symm
  have hKtoLp := ((PiLp.volume_preserving_toLp (Fin 3)).integral_comp
    (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).measurableEmbedding
    (fun x => ‖pgFun K x‖ ^ 2)).symm
  have hPtoLp := ((PiLp.volume_preserving_toLp (Fin (3 * Nc))).integral_comp
    (MeasurableEquiv.toLp 2 (Fin (3 * Nc) → ℝ)).measurableEmbedding
    (fun x => ‖pgFun P x‖ ^ 2)).symm
  rw [htoLp, hKtoLp, hPtoLp]
  have hsplit := (((volume_preserving_splitKA Nc).symm (splitKAEquiv Nc)).integral_comp
    (splitKAEquiv Nc).symm.measurableEmbedding
    (fun x => ‖pgFun (liftK Nc K * liftA Nc P) (WithLp.toLp 2 x)‖ ^ 2)).symm
  rw [hsplit]
  have hpt : (fun q : (Fin 3 → ℝ) × (Fin (3 * Nc) → ℝ) =>
      ‖pgFun (liftK Nc K * liftA Nc P) (WithLp.toLp 2 ((splitKAEquiv Nc).symm q))‖ ^ 2) =
      fun q => ‖pgFun K (WithLp.toLp 2 q.1)‖ ^ 2 * ‖pgFun P (WithLp.toLp 2 q.2)‖ ^ 2 := by
    funext ⟨k, a⟩
    rw [pgFun_liftK_mul_liftA, norm_mul, mul_pow]
  rw [hpt]
  exact integral_prod_mul (μ := (volume : Measure (Fin 3 → ℝ)))
    (ν := (volume : Measure (Fin (3 * Nc) → ℝ)))
    (fun k => ‖pgFun K (WithLp.toLp 2 k)‖ ^ 2)
    (fun a => ‖pgFun P (WithLp.toLp 2 a)‖ ^ 2)

private lemma pderiv_liftK_inr (Nc : ℕ) (p : Fin (3 * Nc)) (K : MvPolynomial (Fin 3) ℂ) :
    pderiv (finSumFinEquiv (Sum.inr p)) (liftK Nc K) = 0 := by
  induction K using MvPolynomial.induction_on with
  | C c => simp [liftK]
  | add f g hf hg => rw [map_add, map_add, hf, hg, add_zero]
  | mul_X f i hf =>
      have hne : kCoord Nc i ≠ finSumFinEquiv (Sum.inr p) := by
        intro he
        exact Sum.inl_ne_inr (finSumFinEquiv.injective he)
      rw [map_mul, liftK, MvPolynomial.rename_X, Derivation.leibniz, pderiv_X_of_ne hne,
        smul_zero, zero_add]
      change X (kCoord Nc i) • pderiv (finSumFinEquiv (Sum.inr p)) (liftK Nc f) = 0
      rw [hf, smul_zero]

private lemma pderiv_liftA_inr (Nc : ℕ) (p : Fin (3 * Nc)) (P : MvPolynomial (Fin (3 * Nc)) ℂ) :
    pderiv (finSumFinEquiv (Sum.inr p)) (liftA Nc P) = liftA Nc (pderiv p P) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp [liftA]
  | add f g hf hg => rw [map_add, map_add, map_add, map_add, hf, hg]
  | mul_X f q hf =>
      have hXq : liftA Nc (X q) = X (finSumFinEquiv (Sum.inr q)) := by simp [liftA]
      rw [map_mul, Derivation.leibniz, Derivation.leibniz, map_add,
        smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, map_mul, map_mul, hf, hXq]
      by_cases hpq : q = p
      · subst hpq
        simp only [pderiv_X_self, map_one]
      · have hne : finSumFinEquiv (m := 3) (n := 3 * Nc) (Sum.inr q) ≠
            finSumFinEquiv (m := 3) (n := 3 * Nc) (Sum.inr p) := by
          intro he
          exact hpq (Sum.inr.inj (finSumFinEquiv.injective he))
        simp only [pderiv_X_of_ne hne, pderiv_X_of_ne hpq, map_zero]

private lemma momOp_aCoord_lift (Nc : ℕ) (p : Fin (3 * Nc))
    (K : MvPolynomial (Fin 3) ℂ) (P : MvPolynomial (Fin (3 * Nc)) ℂ) :
    momOp (finSumFinEquiv (Sum.inr p)) (liftK Nc K * liftA Nc P) =
      liftK Nc K * liftA Nc (momOp p P) := by
  have hX : (X (finSumFinEquiv (Sum.inr p)) : MvPolynomial (Fin (3 + 3 * Nc)) ℂ) =
      liftA Nc (X p) := by simp [liftA]
  simp only [momOp_apply, Derivation.leibniz, smul_eq_C_mul, smul_eq_mul]
  rw [pderiv_liftK_inr, pderiv_liftA_inr]
  simp only [mul_zero, add_zero, hX, map_sub, map_mul, liftA, MvPolynomial.rename_C]
  ring

private lemma commForm_eq_liftA (Nc : ℕ) (g : ℝ) (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ)
    (i : Fin 3) (a : Fin Nc) :
    BookProof.YangMillsMomCont.commForm Nc g fabc i a = liftA Nc (ymK0CommForm Nc g fabc i a) := by
  unfold BookProof.YangMillsMomCont.commForm ymK0CommForm
  simp only [liftA, map_smul, map_sum, map_mul, MvPolynomial.rename_X, aCoord, ymK0Coord]

private lemma abs_levi_le_one (i j l : Fin 3) : |levi i j l| ≤ 1 := by
  fin_cases i <;> fin_cases j <;> fin_cases l <;> norm_num [levi]

private lemma eq_mul_of_sq_eq {u v w : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w)
    (h : u ^ 2 = v ^ 2 * w ^ 2) : u = v * w :=
  (sq_eq_sq₀ hu (mul_nonneg hv hw)).mp (by rw [mul_pow]; exact h)

private lemma norm_sum_sum_smul_le {ι κ : Type*} [Fintype ι] [Fintype κ]
    {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℂ E]
    (c : ι → κ → ℝ) (v : ι → κ → E) (a : ι → ℝ) (b : κ → ℝ)
    (hc : ∀ j l, |c j l| ≤ 1) (hv : ∀ j l, ‖v j l‖ = a j * b l)
    (ha : ∀ j, 0 ≤ a j) (hb : ∀ l, 0 ≤ b l) :
    ‖∑ j : ι, ∑ l : κ, ((c j l : ℝ) : ℂ) • v j l‖ ≤ ∑ j : ι, ∑ l : κ, a j * b l := by
  calc ‖∑ j : ι, ∑ l : κ, ((c j l : ℝ) : ℂ) • v j l‖
      ≤ ∑ j : ι, ‖∑ l : κ, ((c j l : ℝ) : ℂ) • v j l‖ := norm_sum_le _ _
    _ ≤ ∑ j : ι, ∑ l : κ, ‖((c j l : ℝ) : ℂ) • v j l‖ :=
        Finset.sum_le_sum fun _ _ => norm_sum_le _ _
    _ ≤ ∑ j : ι, ∑ l : κ, a j * b l := by
        refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun l _ => ?_
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, hv j l]
        calc |c j l| * (a j * b l) ≤ 1 * (a j * b l) :=
              mul_le_mul_of_nonneg_right (hc j l) (mul_nonneg (ha j) (hb l))
          _ = a j * b l := one_mul _

set_option maxHeartbeats 400000 in
-- `pgLp` coercions across `liftK`/`liftA` and `Fin 3` Cauchy–Schwarz sums.
private lemma crossForm_norm_sq_le (Nc : ℕ) (i : Fin 3) (a : Fin Nc)
    (K : MvPolynomial (Fin 3) ℂ) (P : MvPolynomial (Fin (3 * Nc)) ℂ) :
    ‖pgLp (mulOp (crossForm Nc i a) (liftK Nc K * liftA Nc P))‖ ^ 2 ≤
      36 * (∑ j : Fin 3, ‖pgLp (X j * K)‖ ^ 2) *
        (∑ l : Fin 3, ‖pgLp (X (ymK0Coord Nc l a) * P)‖ ^ 2) := by
  have hexp : mulOp (crossForm Nc i a) (liftK Nc K * liftA Nc P) =
      ∑ j : Fin 3, ∑ l : Fin 3, ((levi i j l : ℝ) : ℂ) •
        (liftK Nc (X j * K) * liftA Nc (X (ymK0Coord Nc l a) * P)) := by
    rw [mulOp_apply, crossForm, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [smul_mul_assoc, map_mul, map_mul]
    have hXk : liftK Nc (X j) = X (kCoord Nc j) := by simp [liftK]
    have hXa : liftA Nc (X (ymK0Coord Nc l a)) = X (aCoord Nc l a) := by
      simp [liftA, aCoord, ymK0Coord]
    rw [hXk, hXa]
    congr 1; ring
  have hpg : pgLp (mulOp (crossForm Nc i a) (liftK Nc K * liftA Nc P)) =
      ∑ j : Fin 3, ∑ l : Fin 3, ((levi i j l : ℝ) : ℂ) •
        pgLp (liftK Nc (X j * K) * liftA Nc (X (ymK0Coord Nc l a) * P)) := by
    rw [hexp, ← pgMap_apply, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_smul, pgMap_apply]
  have htri : ‖pgLp (mulOp (crossForm Nc i a) (liftK Nc K * liftA Nc P))‖ ≤
      ∑ j : Fin 3, ∑ l : Fin 3, ‖pgLp (X j * K)‖ * ‖pgLp (X (ymK0Coord Nc l a) * P)‖ := by
    rw [hpg]
    exact norm_sum_sum_smul_le (fun j l => levi i j l)
      (fun j l => pgLp (liftK Nc (X j * K) * liftA Nc (X (ymK0Coord Nc l a) * P)))
      (fun j => ‖pgLp (X j * K)‖) (fun l => ‖pgLp (X (ymK0Coord Nc l a) * P)‖)
      (fun j l => abs_levi_le_one i j l)
      (fun j l => eq_mul_of_sq_eq (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
        (norm_pgLp_liftK_mul_liftA_sq Nc (X j * K) (X (ymK0Coord Nc l a) * P)))
      (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
  have hprod : (∑ j : Fin 3, ∑ l : Fin 3,
      ‖pgLp (X j * K)‖ * ‖pgLp (X (ymK0Coord Nc l a) * P)‖) =
      (∑ j : Fin 3, ‖pgLp (X j * K)‖) * (∑ l : Fin 3, ‖pgLp (X (ymK0Coord Nc l a) * P)‖) := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => (Finset.mul_sum _ _ _).symm
  have hcs3 : ∀ f : Fin 3 → ℝ, (∑ j : Fin 3, f j) ^ 2 ≤ 3 * ∑ j : Fin 3, f j ^ 2 := fun f => by
    have := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin 3))) (f := f)
    simpa only [Finset.card_univ, Fintype.card_fin, Nat.cast_ofNat] using this
  have hsq1 : ‖pgLp (mulOp (crossForm Nc i a) (liftK Nc K * liftA Nc P))‖ ^ 2 ≤
      (∑ j : Fin 3, ‖pgLp (X j * K)‖) ^ 2 *
        (∑ l : Fin 3, ‖pgLp (X (ymK0Coord Nc l a) * P)‖) ^ 2 := by
    have hnn := norm_nonneg (pgLp (mulOp (crossForm Nc i a) (liftK Nc K * liftA Nc P)))
    rw [← mul_pow]
    exact pow_le_pow_left₀ hnn (by rwa [hprod] at htri) 2
  have hb1 := hcs3 (fun j => ‖pgLp (X j * K)‖)
  have hb2 := hcs3 (fun l => ‖pgLp (X (ymK0Coord Nc l a) * P)‖)
  have hA0 : 0 ≤ ∑ j : Fin 3, ‖pgLp (X j * K)‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hB0 : 0 ≤ ∑ l : Fin 3, ‖pgLp (X (ymK0Coord Nc l a) * P)‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  calc ‖pgLp (mulOp (crossForm Nc i a) (liftK Nc K * liftA Nc P))‖ ^ 2
      ≤ (∑ j : Fin 3, ‖pgLp (X j * K)‖) ^ 2 *
          (∑ l : Fin 3, ‖pgLp (X (ymK0Coord Nc l a) * P)‖) ^ 2 := hsq1
    _ ≤ (3 * ∑ j : Fin 3, ‖pgLp (X j * K)‖ ^ 2) *
          (3 * ∑ l : Fin 3, ‖pgLp (X (ymK0Coord Nc l a) * P)‖ ^ 2) :=
        mul_le_mul hb1 hb2 (sq_nonneg _) (mul_nonneg (by norm_num) hA0)
    _ = 9 * ((∑ j : Fin 3, ‖pgLp (X j * K)‖ ^ 2) *
          (∑ l : Fin 3, ‖pgLp (X (ymK0Coord Nc l a) * P)‖ ^ 2)) := by ring
    _ ≤ 36 * ((∑ j : Fin 3, ‖pgLp (X j * K)‖ ^ 2) *
          (∑ l : Fin 3, ‖pgLp (X (ymK0Coord Nc l a) * P)‖ ^ 2)) :=
        mul_le_mul_of_nonneg_right (by norm_num) (mul_nonneg hA0 hB0)
    _ = 36 * (∑ j : Fin 3, ‖pgLp (X j * K)‖ ^ 2) *
          (∑ l : Fin 3, ‖pgLp (X (ymK0Coord Nc l a) * P)‖ ^ 2) := by ring

set_option maxHeartbeats 800000 in
-- Unifying `coreRepPoly (3 + 3 * Nc)` coercions across `crossForm` and `commForm` sums.
/-- **`book.tex` 1-Universe `P₁ = k = 0` constraint concentration reduction**:
for any gauge-field polynomial state `P_A` and any `ε > 0`, there is a core state `Ψ` on
`L²(ℝ³_k × ℝ^{3 Nc}_A)` normalized to `‖Ψ‖ = ‖pgLp P_A‖` whose `ymMomContModel` energy
encloses the `k = 0` Lüscher core energy within `[0, ε]`. -/
theorem ymMomCont_k0_concentration (Nc : ℕ) (g : ℝ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ)
    (P : MvPolynomial (Fin (3 * Nc)) ℂ) {ε : ℝ} (hε : 0 < ε) :
    ∃ Ψ : polyGaussCore (d := 3 + 3 * Nc),
      ‖(Ψ : L2d (3 + 3 * Nc))‖ = ‖pgLp P‖ ∧
      quadForm (ymK0Model Nc g fabc).innerHam ⟨pgLp P, pgLp_mem_core P⟩ ≤
        quadForm (ymMomContModel Nc g fabc).innerHam Ψ ∧
      quadForm (ymMomContModel Nc g fabc).innerHam Ψ ≤
        quadForm (ymK0Model Nc g fabc).innerHam ⟨pgLp P, pgLp_mem_core P⟩ + ε := by
  let S : ℝ := ∑ i : Fin 3, ∑ a : Fin Nc, ∑ l : Fin 3, ‖pgLp (X (ymK0Coord Nc l a) * P)‖ ^ 2
  have hS0 : 0 ≤ S :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => sq_nonneg _
  let δ : ℝ := ε / (54 * (S + 1))
  have hδ : 0 < δ := by positivity
  obtain ⟨v, M, -, hvM⟩ := exists_position_small (ε := δ) hδ
  let K : MvPolynomial (Fin 3) ℂ := bigP (fun _ : Fin 3 => v) (fun _ : Fin 3 => M)
  have hKpos : 0 < ‖pgLp K‖ ^ 2 := norm_bigP_pos (fun _ => v) (fun _ => M)
  have hKnpos : 0 < ‖pgLp K‖ :=
    lt_of_le_of_ne (norm_nonneg _) fun h => by
      rw [← h, zero_pow two_ne_zero] at hKpos
      exact lt_irrefl _ hKpos
  let Kn : MvPolynomial (Fin 3) ℂ := ((‖pgLp K‖⁻¹ : ℝ) : ℂ) • K
  have hKn_norm : ‖pgLp Kn‖ ^ 2 = 1 := by
    have hsm : pgLp Kn = ((‖pgLp K‖⁻¹ : ℝ) : ℂ) • pgLp K := by
      simp only [Kn, ← pgMap_apply, map_smul]
    rw [hsm, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hKnpos),
      mul_pow, inv_pow, inv_mul_cancel₀ (ne_of_gt hKpos)]
  have hKn_X : ∀ j : Fin 3, ‖pgLp (X j * Kn)‖ ^ 2 ≤ δ := by
    intro j
    have hbound : ‖pgLp ((((1 : ℝ)) : ℂ) • (X j * K) + (((0 : ℝ)) : ℂ) • pderiv j K)‖ ^ 2 ≤
        δ * ‖pgLp K‖ ^ 2 := by
      refine norm_op_bigP_le (d := 3) (fun _ => v) (fun _ => M) j 1 0 δ ?_
      rw [facS]
      exact hvM
    have hsimp : (((1 : ℝ)) : ℂ) • (X j * K) + (((0 : ℝ)) : ℂ) • pderiv j K = X j * K := by
      push_cast; module
    rw [hsimp] at hbound
    have hsm : pgLp (X j * Kn) = ((‖pgLp K‖⁻¹ : ℝ) : ℂ) • pgLp (X j * K) := by
      simp only [Kn, mul_smul_comm, ← pgMap_apply, map_smul]
    rw [hsm, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hKnpos),
      mul_pow, inv_pow]
    have hmul := mul_le_mul_of_nonneg_left hbound (inv_nonneg.mpr (le_of_lt hKpos))
    simpa [mul_left_comm, ne_of_gt hKpos] using hmul
  let Ψp : MvPolynomial (Fin (3 + 3 * Nc)) ℂ := liftK Nc Kn * liftA Nc P
  have hkin : (∑ m : Fin (3 * Nc),
      ‖((coreRepPoly (3 + 3 * Nc)).op (momOp ((ymMomContModel Nc g fabc).momentum m))
        ⟨pgLp Ψp, pgLp_mem_core Ψp⟩ : L2d (3 + 3 * Nc))‖ ^ 2) =
      ∑ m : Fin (3 * Nc), ‖pgLp (momOp m P)‖ ^ 2 := by
    refine Finset.sum_congr rfl fun m _ => ?_
    have hm : (ymMomContModel Nc g fabc).momentum m = finSumFinEquiv (Sum.inr m) := by
      change aCoord Nc (finProdFinEquiv.symm m).1 (finProdFinEquiv.symm m).2 = _
      unfold aCoord
      rw [Equiv.apply_symm_apply]
    rw [hm, coreRepPoly_coe_op_pgLp]
    dsimp only [Ψp]
    rw [momOp_aCoord_lift, norm_pgLp_liftK_mul_liftA_sq, hKn_norm, one_mul]
  have hforms : (∑ r : Fin (3 * Nc + 3 * Nc),
        ‖((coreRepPoly (3 + 3 * Nc)).op (mulOp ((ymMomContModel Nc g fabc).form r))
          ⟨pgLp Ψp, pgLp_mem_core Ψp⟩ : L2d (3 + 3 * Nc))‖ ^ 2) =
      (∑ i : Fin 3, ∑ a : Fin Nc, ‖pgLp (mulOp (crossForm Nc i a) Ψp)‖ ^ 2) +
        ∑ i : Fin 3, ∑ a : Fin Nc, ‖pgLp (mulOp (ymK0CommForm Nc g fabc i a) P)‖ ^ 2 := by
    rw [← Fintype.sum_equiv (finSumFinEquiv (m := 3 * Nc) (n := 3 * Nc))
      (fun s => ‖pgLp (mulOp (formOf Nc g fabc (finSumFinEquiv s)) Ψp)‖ ^ 2)
      (fun r => ‖((coreRepPoly (3 + 3 * Nc)).op (mulOp ((ymMomContModel Nc g fabc).form r))
        ⟨pgLp Ψp, pgLp_mem_core Ψp⟩ : L2d (3 + 3 * Nc))‖ ^ 2)
      (fun s => by dsimp only [ymMomContModel]; rw [coreRepPoly_coe_op_pgLp])]
    rw [Fintype.sum_sum_type]
    congr 1
    · rw [← Fintype.sum_prod_type' (fun i a => ‖pgLp (mulOp (crossForm Nc i a) Ψp)‖ ^ 2)]
      refine Fintype.sum_equiv finProdFinEquiv.symm _ _ fun q => ?_
      change ‖pgLp (mulOp (formOf Nc g fabc (finSumFinEquiv (Sum.inl q))) Ψp)‖ ^ 2 = _
      unfold formOf
      rw [Equiv.symm_apply_apply]
    · rw [← Fintype.sum_prod_type' (fun i a =>
        ‖pgLp (mulOp (ymK0CommForm Nc g fabc i a) P)‖ ^ 2)]
      refine Fintype.sum_equiv finProdFinEquiv.symm _ _ fun q => ?_
      change ‖pgLp (mulOp (formOf Nc g fabc (finSumFinEquiv (Sum.inr q))) Ψp)‖ ^ 2 = _
      unfold formOf
      rw [Equiv.symm_apply_apply, mulOp_apply]
      dsimp only
      rw [commForm_eq_liftA]
      have he : liftA Nc (ymK0CommForm Nc g fabc
            (finProdFinEquiv.symm q).1 (finProdFinEquiv.symm q).2) * Ψp =
          liftK Nc Kn * liftA Nc (ymK0CommForm Nc g fabc
            (finProdFinEquiv.symm q).1 (finProdFinEquiv.symm q).2 * P) := by
        simp only [Ψp, map_mul]; ring
      rw [he, norm_pgLp_liftK_mul_liftA_sq, hKn_norm, one_mul, ← mulOp_apply]
  have hQ_eq : quadForm (ymMomContModel Nc g fabc).innerHam ⟨pgLp Ψp, pgLp_mem_core Ψp⟩ =
      quadForm (ymK0Model Nc g fabc).innerHam ⟨pgLp P, pgLp_mem_core P⟩ +
        (1 / 2 : ℝ) * ∑ i : Fin 3, ∑ a : Fin Nc, ‖pgLp (mulOp (crossForm Nc i a) Ψp)‖ ^ 2 := by
    have hL := model_quadForm_eq (ymMomContModel Nc g fabc) ⟨pgLp Ψp, pgLp_mem_core Ψp⟩
    have hK := ymK0_quadForm_eq Nc g fabc P
    linarith only [hL, hK, hkin, hforms]
  refine ⟨⟨pgLp Ψp, pgLp_mem_core Ψp⟩, ?_, ?_, ?_⟩
  · have hsq := norm_pgLp_liftK_mul_liftA_sq Nc Kn P
    rw [hKn_norm, one_mul] at hsq
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  · rw [hQ_eq]
    exact le_add_of_nonneg_right (mul_nonneg (by norm_num)
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _))
  · rw [hQ_eq]
    have hKsum : ∑ j : Fin 3, ‖pgLp (X j * Kn)‖ ^ 2 ≤ 3 * δ := by
      calc ∑ j : Fin 3, ‖pgLp (X j * Kn)‖ ^ 2 ≤ ∑ _j : Fin 3, δ :=
            Finset.sum_le_sum fun j _ => hKn_X j
        _ = 3 * δ := by simp
    have hbd : ∑ i : Fin 3, ∑ a : Fin Nc, ‖pgLp (mulOp (crossForm Nc i a) Ψp)‖ ^ 2 ≤
        108 * δ * S := by
      calc ∑ i : Fin 3, ∑ a : Fin Nc, ‖pgLp (mulOp (crossForm Nc i a) Ψp)‖ ^ 2
          ≤ ∑ i : Fin 3, ∑ a : Fin Nc,
              36 * (∑ j : Fin 3, ‖pgLp (X j * Kn)‖ ^ 2) *
                (∑ l : Fin 3, ‖pgLp (X (ymK0Coord Nc l a) * P)‖ ^ 2) :=
            Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun a _ =>
              crossForm_norm_sq_le Nc i a Kn P
        _ ≤ ∑ i : Fin 3, ∑ a : Fin Nc,
              36 * (3 * δ) * (∑ l : Fin 3, ‖pgLp (X (ymK0Coord Nc l a) * P)‖ ^ 2) :=
            Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun a _ =>
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hKsum (by norm_num))
                (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        _ = 108 * δ * S := by
            simp only [S, ← Finset.mul_sum]; ring
    have h54 : 54 * δ * S ≤ ε := by
      dsimp only [δ]
      have hpos : (0 : ℝ) < S + 1 := by linarith
      calc 54 * (ε / (54 * (S + 1))) * S = ε * (S / (S + 1)) := by field_simp [ne_of_gt hpos]
        _ ≤ ε * 1 := mul_le_mul_of_nonneg_left
            (div_le_one_of_le₀ (by linarith) (le_of_lt hpos)) (le_of_lt hε)
        _ = ε := mul_one ε
    linarith

/-! ## 2b. Observable expectations and a convergent concentration sequence -/

private lemma starP_liftK (Nc : ℕ) (K : MvPolynomial (Fin 3) ℂ) :
    starP (liftK Nc K) = liftK Nc (starP K) := by
  unfold starP
  rw [liftK, MvPolynomial.map_rename]

private lemma starP_liftA (Nc : ℕ) (P : MvPolynomial (Fin (3 * Nc)) ℂ) :
    starP (liftA Nc P) = liftA Nc (starP P) := by
  unfold starP
  rw [liftA, MvPolynomial.map_rename]

private lemma gaussWD_splitKA (Nc : ℕ) (k : Fin 3 → ℝ) (a : Fin (3 * Nc) → ℝ) :
    gaussWD (WithLp.toLp 2 ((splitKAEquiv Nc).symm (k, a))) =
      gaussWD (WithLp.toLp 2 k) * gaussWD (WithLp.toLp 2 a) := by
  rw [gaussWD_eq_sq, gaussWD_eq_sq, gaussWD_eq_sq, gaussD_splitKA]
  ring

private lemma eval_liftK_mul_liftA_split (Nc : ℕ)
    (a : MvPolynomial (Fin 3) ℂ) (b : MvPolynomial (Fin (3 * Nc)) ℂ)
    (k : Fin 3 → ℝ) (q : Fin (3 * Nc) → ℝ) :
    MvPolynomial.eval
        (fun r => (((splitKAEquiv Nc).symm (k, q) r : ℝ) : ℂ))
        (liftK Nc a * liftA Nc b) =
      MvPolynomial.eval (fun i => ((k i : ℝ) : ℂ)) a *
        MvPolynomial.eval (fun p => ((q p : ℝ) : ℂ)) b := by
  have hK : MvPolynomial.eval
      (fun r => (((splitKAEquiv Nc).symm (k, q) r : ℝ) : ℂ)) (liftK Nc a) =
      MvPolynomial.eval (fun i => ((k i : ℝ) : ℂ)) a := by
    simp only [liftK, MvPolynomial.eval_rename]
    have hfun : (fun r => (((splitKAEquiv Nc).symm (k, q) r : ℝ) : ℂ)) ∘ kCoord Nc =
        fun i => ((k i : ℝ) : ℂ) := by
      funext i
      exact congrArg (fun r : ℝ => (r : ℂ)) (splitKAEquiv_symm_kCoord Nc k q i)
    rw [hfun]
  have hA : MvPolynomial.eval
      (fun r => (((splitKAEquiv Nc).symm (k, q) r : ℝ) : ℂ)) (liftA Nc b) =
      MvPolynomial.eval (fun p => ((q p : ℝ) : ℂ)) b := by
    simp only [liftA, MvPolynomial.eval_rename]
    have hfun : (fun r => (((splitKAEquiv Nc).symm (k, q) r : ℝ) : ℂ)) ∘
        (fun p => finSumFinEquiv (Sum.inr p)) = fun p => ((q p : ℝ) : ℂ) := by
      funext p
      exact congrArg (fun r : ℝ => (r : ℂ)) (splitKAEquiv_symm_inr Nc k q p)
    rw [hfun]
  rw [map_mul, hK, hA]

set_option maxHeartbeats 400000 in
-- The Gaussian integral over `ℝ³ × ℝ^{3Nc}` is factored through `integral_prod_mul`.
private lemma gaussInt_liftK_mul_liftA (Nc : ℕ)
    (a : MvPolynomial (Fin 3) ℂ) (b : MvPolynomial (Fin (3 * Nc)) ℂ) :
    gaussInt (liftK Nc a * liftA Nc b) = gaussInt a * gaussInt b := by
  unfold gaussInt
  have htoLp := ((PiLp.volume_preserving_toLp (Fin (3 + 3 * Nc))).integral_comp
    (MeasurableEquiv.toLp 2 (Fin (3 + 3 * Nc) → ℝ)).measurableEmbedding
    (fun x : Vd (3 + 3 * Nc) =>
      MvPolynomial.eval (fun i => ((x i : ℝ) : ℂ)) (liftK Nc a * liftA Nc b) *
        (gaussWD x : ℂ))).symm
  have haToLp := ((PiLp.volume_preserving_toLp (Fin 3)).integral_comp
    (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).measurableEmbedding
    (fun x : Vd 3 =>
      MvPolynomial.eval (fun i => ((x i : ℝ) : ℂ)) a * (gaussWD x : ℂ))).symm
  have hbToLp := ((PiLp.volume_preserving_toLp (Fin (3 * Nc))).integral_comp
    (MeasurableEquiv.toLp 2 (Fin (3 * Nc) → ℝ)).measurableEmbedding
    (fun x : Vd (3 * Nc) =>
      MvPolynomial.eval (fun i => ((x i : ℝ) : ℂ)) b * (gaussWD x : ℂ))).symm
  rw [htoLp, haToLp, hbToLp]
  have hsplit :=
    (((volume_preserving_splitKA Nc).symm (splitKAEquiv Nc)).integral_comp
      (splitKAEquiv Nc).symm.measurableEmbedding
      (fun x : Fin (3 + 3 * Nc) → ℝ =>
        MvPolynomial.eval (fun i => ((WithLp.toLp 2 x i : ℝ) : ℂ))
            (liftK Nc a * liftA Nc b) *
          (gaussWD (WithLp.toLp 2 x) : ℂ))).symm
  rw [hsplit]
  have hpt : (fun q : (Fin 3 → ℝ) × (Fin (3 * Nc) → ℝ) =>
      MvPolynomial.eval
          (fun i => (((WithLp.toLp 2 ((splitKAEquiv Nc).symm q) i : ℝ) : ℂ)))
          (liftK Nc a * liftA Nc b) *
        (gaussWD (WithLp.toLp 2 ((splitKAEquiv Nc).symm q)) : ℂ)) =
      fun q : (Fin 3 → ℝ) × (Fin (3 * Nc) → ℝ) =>
        (MvPolynomial.eval (fun i => ((q.1 i : ℝ) : ℂ)) a *
          (gaussWD (WithLp.toLp 2 q.1) : ℂ)) *
        (MvPolynomial.eval (fun p => ((q.2 p : ℝ) : ℂ)) b *
          (gaussWD (WithLp.toLp 2 q.2) : ℂ)) := by
    funext ⟨k, q⟩
    rw [eval_liftK_mul_liftA_split, gaussWD_splitKA]
    push_cast
    ring
  rw [hpt]
  exact integral_prod_mul (μ := (volume : Measure (Fin 3 → ℝ)))
    (ν := (volume : Measure (Fin (3 * Nc) → ℝ)))
    (fun k => MvPolynomial.eval (fun i => ((k i : ℝ) : ℂ)) a *
      (gaussWD (WithLp.toLp 2 k) : ℂ))
    (fun q => MvPolynomial.eval (fun p => ((q p : ℝ) : ℂ)) b *
      (gaussWD (WithLp.toLp 2 q) : ℂ))

private lemma inner_pgLp_liftK_mul_liftA (Nc : ℕ)
    (K L : MvPolynomial (Fin 3) ℂ)
    (F P : MvPolynomial (Fin (3 * Nc)) ℂ) :
    inner ℂ (pgLp (liftK Nc K * liftA Nc F)) (pgLp (liftK Nc L * liftA Nc P)) =
      inner ℂ (pgLp K) (pgLp L) * inner ℂ (pgLp F) (pgLp P) := by
  rw [inner_pgLp_pgLp, inner_pgLp_pgLp, inner_pgLp_pgLp]
  have hstar : starP (liftK Nc K * liftA Nc F) =
      liftK Nc (starP K) * liftA Nc (starP F) := by
    rw [starP_mul, starP_liftK, starP_liftA]
  have hprod : liftK Nc (starP K) * liftA Nc (starP F) *
      (liftK Nc L * liftA Nc P) =
      liftK Nc (starP K * L) * liftA Nc (starP F * P) := by
    rw [map_mul, map_mul]
    ring
  rw [hstar, hprod]
  exact gaussInt_liftK_mul_liftA Nc (starP K * L) (starP F * P)

private lemma inner_pgLp_mulOp_liftK_liftA (Nc : ℕ)
    (K Q : MvPolynomial (Fin 3) ℂ)
    (P O : MvPolynomial (Fin (3 * Nc)) ℂ) :
    inner ℂ (pgLp (liftK Nc K * liftA Nc P))
      (pgLp (mulOp (liftK Nc Q * liftA Nc O) (liftK Nc K * liftA Nc P))) =
      inner ℂ (pgLp K) (pgLp (Q * K)) * inner ℂ (pgLp P) (pgLp (O * P)) := by
  have h : mulOp (liftK Nc Q * liftA Nc O) (liftK Nc K * liftA Nc P) =
      liftK Nc (Q * K) * liftA Nc (O * P) := by
    rw [mulOp_apply, map_mul, map_mul]
    ring
  rw [h]
  exact inner_pgLp_liftK_mul_liftA Nc K (Q * K) P (O * P)

/-- **Gauge-field polynomial observable limit in constrained momentum states**: for a
normalized momentum profile `K` (`‖pgLp K‖ = 1`), every gauge-field polynomial `O` has the
same expectation in the constrained core state `liftK K * liftA P` as in the `k = 0` core
state `P`. -/
theorem ymMomCont_k0_observable_expectation (Nc : ℕ)
    (K : MvPolynomial (Fin 3) ℂ) (hK : ‖pgLp K‖ = 1)
    (P O : MvPolynomial (Fin (3 * Nc)) ℂ) :
    inner ℂ (pgLp (liftK Nc K * liftA Nc P))
      (pgLp (mulOp (liftA Nc O) (liftK Nc K * liftA Nc P))) =
    inner ℂ (pgLp P) (pgLp (mulOp O P)) := by
  have hlift : mulOp (liftA Nc O) (liftK Nc K * liftA Nc P) =
      liftK Nc K * liftA Nc (mulOp O P) := by
    rw [mulOp_apply, mulOp_apply, map_mul]
    ring
  rw [hlift, inner_pgLp_liftK_mul_liftA]
  have hKK : inner ℂ (pgLp K) (pgLp K) = (1 : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K, hK]
    norm_num
  rw [hKK, one_mul]

/-- **Affine-in-momentum observable expectation**: for a normalized momentum profile `K`,
the expectation of an observable `O₀(A) + Σ_j k_j O_j(A)` in `liftK K * liftA P` equals the
`k = 0` expectation of `O₀` plus the momentum cross terms
`⟪K, X_j K⟫ · ⟪P, O_j P⟫`. -/
theorem ymMomCont_k0_affine_observable_expectation (Nc : ℕ)
    (K : MvPolynomial (Fin 3) ℂ) (hK : ‖pgLp K‖ = 1)
    (P O0 : MvPolynomial (Fin (3 * Nc)) ℂ)
    (O1 : Fin 3 → MvPolynomial (Fin (3 * Nc)) ℂ) :
    inner ℂ (pgLp (liftK Nc K * liftA Nc P))
      (pgLp (mulOp (liftA Nc O0 + ∑ j : Fin 3,
        liftK Nc (X j) * liftA Nc (O1 j))
        (liftK Nc K * liftA Nc P))) =
      inner ℂ (pgLp P) (pgLp (mulOp O0 P)) +
        ∑ j : Fin 3, inner ℂ (pgLp K) (pgLp (X j * K)) *
          inner ℂ (pgLp P) (pgLp (mulOp (O1 j) P)) := by
  let Ψ : MvPolynomial (Fin (3 + 3 * Nc)) ℂ := liftK Nc K * liftA Nc P
  have hsum : mulOp (liftA Nc O0 + ∑ j : Fin 3,
      liftK Nc (X j) * liftA Nc (O1 j)) Ψ =
      mulOp (liftA Nc O0) Ψ + ∑ j : Fin 3,
        mulOp (liftK Nc (X j) * liftA Nc (O1 j)) Ψ := by
    simp only [mulOp_apply, add_mul, Finset.sum_mul]
  have hsum_pg : pgLp (mulOp (liftA Nc O0 + ∑ j : Fin 3,
      liftK Nc (X j) * liftA Nc (O1 j)) Ψ) =
      pgLp (mulOp (liftA Nc O0) Ψ) +
        ∑ j : Fin 3, pgLp (mulOp (liftK Nc (X j) * liftA Nc (O1 j)) Ψ) := by
    rw [hsum]
    change pgMap (mulOp (liftA Nc O0) Ψ +
      ∑ j : Fin 3, mulOp (liftK Nc (X j) * liftA Nc (O1 j)) Ψ) = _
    rw [map_add, map_sum]
    rfl
  rw [hsum_pg, inner_add_right, inner_sum]
  congr 1
  · simpa [Ψ] using ymMomCont_k0_observable_expectation Nc K hK P O0
  · refine Finset.sum_congr rfl fun j _ => ?_
    dsimp only [Ψ]
    rw [inner_pgLp_mulOp_liftK_liftA, mulOp_apply]

private lemma inner_pgLp_mul_X_left (K : MvPolynomial (Fin 3) ℂ) (j l : Fin 3) :
    inner ℂ (pgLp K) (pgLp (X j * (X l * K))) =
      inner ℂ (pgLp (X j * K)) (pgLp (X l * K)) := by
  rw [inner_pgLp_pgLp, inner_pgLp_pgLp]
  congr 1
  simp only [starP_mul, starP_X]
  ring

/-- **Quadratic-in-momentum observable expectation**: for a normalized momentum profile `K`,
the expectation of an observable `O₀(A) + Σ_j k_j O₁_j(A) + Σ_{j,l} k_j k_l O₂_{jl}(A)` in
`liftK K * liftA P` equals the `k = 0` expectation of `O₀` plus the linear and quadratic
momentum cross terms. -/
theorem ymMomCont_k0_quadratic_observable_expectation (Nc : ℕ)
    (K : MvPolynomial (Fin 3) ℂ) (hK : ‖pgLp K‖ = 1)
    (P O0 : MvPolynomial (Fin (3 * Nc)) ℂ)
    (O1 : Fin 3 → MvPolynomial (Fin (3 * Nc)) ℂ)
    (O2 : Fin 3 → Fin 3 → MvPolynomial (Fin (3 * Nc)) ℂ) :
    inner ℂ (pgLp (liftK Nc K * liftA Nc P))
      (pgLp (mulOp (liftA Nc O0 +
        ∑ j : Fin 3, liftK Nc (X j) * liftA Nc (O1 j) +
        ∑ j : Fin 3, ∑ l : Fin 3,
          liftK Nc (X j * X l) * liftA Nc (O2 j l))
        (liftK Nc K * liftA Nc P))) =
      inner ℂ (pgLp P) (pgLp (mulOp O0 P)) +
        ∑ j : Fin 3, inner ℂ (pgLp K) (pgLp (X j * K)) *
          inner ℂ (pgLp P) (pgLp (mulOp (O1 j) P)) +
        ∑ j : Fin 3, ∑ l : Fin 3,
          inner ℂ (pgLp K) (pgLp (X j * (X l * K))) *
            inner ℂ (pgLp P) (pgLp (mulOp (O2 j l) P)) := by
  let Ψ : MvPolynomial (Fin (3 + 3 * Nc)) ℂ := liftK Nc K * liftA Nc P
  have hsum : mulOp (liftA Nc O0 +
      ∑ j : Fin 3, liftK Nc (X j) * liftA Nc (O1 j) +
      ∑ j : Fin 3, ∑ l : Fin 3,
        liftK Nc (X j * X l) * liftA Nc (O2 j l)) Ψ =
      mulOp (liftA Nc O0) Ψ +
        ∑ j : Fin 3, mulOp (liftK Nc (X j) * liftA Nc (O1 j)) Ψ +
        ∑ j : Fin 3, ∑ l : Fin 3,
          mulOp (liftK Nc (X j * X l) * liftA Nc (O2 j l)) Ψ := by
    simp only [mulOp_apply, add_mul, Finset.sum_mul]
  have hsum_pg : pgLp (mulOp (liftA Nc O0 +
      ∑ j : Fin 3, liftK Nc (X j) * liftA Nc (O1 j) +
      ∑ j : Fin 3, ∑ l : Fin 3,
        liftK Nc (X j * X l) * liftA Nc (O2 j l)) Ψ) =
      pgLp (mulOp (liftA Nc O0) Ψ) +
        ∑ j : Fin 3, pgLp (mulOp (liftK Nc (X j) * liftA Nc (O1 j)) Ψ) +
        ∑ j : Fin 3, ∑ l : Fin 3,
          pgLp (mulOp (liftK Nc (X j * X l) * liftA Nc (O2 j l)) Ψ) := by
    rw [hsum]
    change pgMap (mulOp (liftA Nc O0) Ψ +
        ∑ j : Fin 3, mulOp (liftK Nc (X j) * liftA Nc (O1 j)) Ψ +
        ∑ j : Fin 3, ∑ l : Fin 3,
          mulOp (liftK Nc (X j * X l) * liftA Nc (O2 j l)) Ψ) = _
    simp only [map_add, map_sum, pgMap_apply]
  rw [hsum_pg, inner_add_right, inner_add_right]
  simp only [inner_sum]
  congr 1
  · congr 1
    · simpa [Ψ] using ymMomCont_k0_observable_expectation Nc K hK P O0
    · refine Finset.sum_congr rfl fun j _ => ?_
      dsimp only [Ψ]
      rw [inner_pgLp_mulOp_liftK_liftA, mulOp_apply]
  · refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
    dsimp only [Ψ]
    rw [inner_pgLp_mulOp_liftK_liftA, mulOp_apply, mul_assoc]

/-- **Convergent `book.tex` 1-Universe `P₁ = k = 0` concentration sequence**: for every
gauge-field polynomial `P` there is a normalized-in-`k` core sequence whose
`ymMomContModel` energies converge to the `k = 0` Lüscher core energy. -/
theorem ymMomCont_k0_concentration_seq (Nc : ℕ) (g : ℝ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ)
    (P : MvPolynomial (Fin (3 * Nc)) ℂ) :
    ∃ Ψ : ℕ → polyGaussCore (d := 3 + 3 * Nc),
      (∀ n, ‖(Ψ n : L2d (3 + 3 * Nc))‖ = ‖pgLp P‖) ∧
      Tendsto (fun n => quadForm (ymMomContModel Nc g fabc).innerHam (Ψ n))
        atTop (𝓝 (quadForm (ymK0Model Nc g fabc).innerHam ⟨pgLp P, pgLp_mem_core P⟩)) := by
  let ε : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hε : ∀ n, 0 < ε n := by intro n; positivity
  choose Ψ hΨ using fun n => ymMomCont_k0_concentration Nc g fabc P (hε n)
  refine ⟨Ψ, fun n => (hΨ n).1, ?_⟩
  let q0 : ℝ := quadForm (ymK0Model Nc g fabc).innerHam ⟨pgLp P, pgLp_mem_core P⟩
  have hsub : Tendsto
      (fun n => quadForm (ymMomContModel Nc g fabc).innerHam (Ψ n) - q0)
      atTop (𝓝 0) := by
    have hupper : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) := by
      simpa using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    refine squeeze_zero (fun n => ?_) (fun n => ?_) hupper
    · exact sub_nonneg.mpr (hΨ n).2.1
    · have hhi := (hΨ n).2.2
      dsimp only [q0, ε] at hhi ⊢
      linarith
  have h := hsub.add_const q0
  simpa [q0, sub_add_cancel] using h

private lemma exists_momentum_profile_small {ε : ℝ} (hε : 0 < ε) :
    ∃ K : MvPolynomial (Fin 3) ℂ,
      ‖pgLp K‖ = 1 ∧ ∑ j : Fin 3, ‖pgLp (X j * K)‖ ^ 2 ≤ ε := by
  let δ : ℝ := ε / 3
  have hδ : 0 < δ := by positivity
  obtain ⟨v, M, -, hvM⟩ := exists_position_small (ε := δ) hδ
  let K : MvPolynomial (Fin 3) ℂ := bigP (fun _ : Fin 3 => v) (fun _ : Fin 3 => M)
  have hKpos : 0 < ‖pgLp K‖ ^ 2 := norm_bigP_pos (fun _ => v) (fun _ => M)
  have hKnpos : 0 < ‖pgLp K‖ :=
    lt_of_le_of_ne (norm_nonneg _) fun h => by
      rw [← h, zero_pow two_ne_zero] at hKpos
      exact lt_irrefl _ hKpos
  let Kn : MvPolynomial (Fin 3) ℂ := ((‖pgLp K‖⁻¹ : ℝ) : ℂ) • K
  have hKn_norm : ‖pgLp Kn‖ ^ 2 = 1 := by
    have hsm : pgLp Kn = ((‖pgLp K‖⁻¹ : ℝ) : ℂ) • pgLp K := by
      simp only [Kn, ← pgMap_apply, map_smul]
    rw [hsm, norm_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hKnpos), mul_pow, inv_pow,
      inv_mul_cancel₀ (ne_of_gt hKpos)]
  have hKn_X : ∀ j : Fin 3, ‖pgLp (X j * Kn)‖ ^ 2 ≤ δ := by
    intro j
    have hbound : ‖pgLp ((((1 : ℝ)) : ℂ) • (X j * K) +
        (((0 : ℝ)) : ℂ) • pderiv j K)‖ ^ 2 ≤ δ * ‖pgLp K‖ ^ 2 := by
      refine norm_op_bigP_le (d := 3) (fun _ => v) (fun _ => M) j 1 0 δ ?_
      rw [facS]
      exact hvM
    have hsimp : (((1 : ℝ)) : ℂ) • (X j * K) +
        (((0 : ℝ)) : ℂ) • pderiv j K = X j * K := by
      push_cast; module
    rw [hsimp] at hbound
    have hsm : pgLp (X j * Kn) = ((‖pgLp K‖⁻¹ : ℝ) : ℂ) • pgLp (X j * K) := by
      simp only [Kn, mul_smul_comm, ← pgMap_apply, map_smul]
    rw [hsm, norm_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hKnpos), mul_pow, inv_pow]
    have hmul := mul_le_mul_of_nonneg_left hbound (inv_nonneg.mpr (le_of_lt hKpos))
    simpa [mul_left_comm, ne_of_gt hKpos] using hmul
  refine ⟨Kn, ?_, ?_⟩
  · have hsq : ‖pgLp Kn‖ ^ 2 = (1 : ℝ) ^ 2 := by simpa using hKn_norm
    exact (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp hsq
  · calc ∑ j : Fin 3, ‖pgLp (X j * Kn)‖ ^ 2 ≤ ∑ _j : Fin 3, δ :=
        Finset.sum_le_sum fun j _ => hKn_X j
      _ = 3 * δ := by simp
      _ = ε := by dsimp only [δ]; field_simp

set_option maxHeartbeats 800000 in
-- Folding the `coreRepPoly` momentum and form sums into the fibre form identity.
theorem ymMomCont_k0_fiber_quadForm_eq (Nc : ℕ) (g : ℝ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ)
    (P : MvPolynomial (Fin (3 * Nc)) ℂ)
    (K : MvPolynomial (Fin 3) ℂ) (hK : ‖pgLp K‖ = 1) :
    quadForm (ymMomContModel Nc g fabc).innerHam
        ⟨pgLp (liftK Nc K * liftA Nc P),
          pgLp_mem_core (liftK Nc K * liftA Nc P)⟩ =
      quadForm (ymK0Model Nc g fabc).innerHam ⟨pgLp P, pgLp_mem_core P⟩ +
        (1 / 2 : ℝ) * ∑ i : Fin 3, ∑ a : Fin Nc,
          ‖pgLp (mulOp (crossForm Nc i a) (liftK Nc K * liftA Nc P))‖ ^ 2 := by
  let Ψp : MvPolynomial (Fin (3 + 3 * Nc)) ℂ := liftK Nc K * liftA Nc P
  have hkin : (∑ m : Fin (3 * Nc),
      ‖((coreRepPoly (3 + 3 * Nc)).op (momOp ((ymMomContModel Nc g fabc).momentum m))
        ⟨pgLp Ψp, pgLp_mem_core Ψp⟩ : L2d (3 + 3 * Nc))‖ ^ 2) =
      ∑ m : Fin (3 * Nc), ‖pgLp (momOp m P)‖ ^ 2 := by
    refine Finset.sum_congr rfl fun m _ => ?_
    have hm : (ymMomContModel Nc g fabc).momentum m = finSumFinEquiv (Sum.inr m) := by
      change aCoord Nc (finProdFinEquiv.symm m).1 (finProdFinEquiv.symm m).2 = _
      unfold aCoord
      rw [Equiv.apply_symm_apply]
    rw [hm, coreRepPoly_coe_op_pgLp]
    dsimp only [Ψp]
    rw [momOp_aCoord_lift, norm_pgLp_liftK_mul_liftA_sq, hK]
    norm_num
  have hforms : (∑ r : Fin (3 * Nc + 3 * Nc),
        ‖((coreRepPoly (3 + 3 * Nc)).op (mulOp ((ymMomContModel Nc g fabc).form r))
          ⟨pgLp Ψp, pgLp_mem_core Ψp⟩ : L2d (3 + 3 * Nc))‖ ^ 2) =
      (∑ i : Fin 3, ∑ a : Fin Nc, ‖pgLp (mulOp (crossForm Nc i a) Ψp)‖ ^ 2) +
        ∑ i : Fin 3, ∑ a : Fin Nc, ‖pgLp (mulOp (ymK0CommForm Nc g fabc i a) P)‖ ^ 2 := by
    rw [← Fintype.sum_equiv (finSumFinEquiv (m := 3 * Nc) (n := 3 * Nc))
      (fun s => ‖pgLp (mulOp (formOf Nc g fabc (finSumFinEquiv s)) Ψp)‖ ^ 2)
      (fun r => ‖((coreRepPoly (3 + 3 * Nc)).op (mulOp ((ymMomContModel Nc g fabc).form r))
        ⟨pgLp Ψp, pgLp_mem_core Ψp⟩ : L2d (3 + 3 * Nc))‖ ^ 2)
      (fun s => by dsimp only [ymMomContModel]; rw [coreRepPoly_coe_op_pgLp])]
    rw [Fintype.sum_sum_type]
    congr 1
    · rw [← Fintype.sum_prod_type' (fun i a => ‖pgLp (mulOp (crossForm Nc i a) Ψp)‖ ^ 2)]
      refine Fintype.sum_equiv finProdFinEquiv.symm _ _ fun q => ?_
      change ‖pgLp (mulOp (formOf Nc g fabc (finSumFinEquiv (Sum.inl q))) Ψp)‖ ^ 2 = _
      unfold formOf
      rw [Equiv.symm_apply_apply]
    · rw [← Fintype.sum_prod_type' (fun i a =>
        ‖pgLp (mulOp (ymK0CommForm Nc g fabc i a) P)‖ ^ 2)]
      refine Fintype.sum_equiv finProdFinEquiv.symm _ _ fun q => ?_
      change ‖pgLp (mulOp (formOf Nc g fabc (finSumFinEquiv (Sum.inr q))) Ψp)‖ ^ 2 = _
      unfold formOf
      rw [Equiv.symm_apply_apply, mulOp_apply]
      dsimp only
      rw [commForm_eq_liftA]
      have he : liftA Nc (ymK0CommForm Nc g fabc
            (finProdFinEquiv.symm q).1 (finProdFinEquiv.symm q).2) * Ψp =
          liftK Nc K * liftA Nc (ymK0CommForm Nc g fabc
            (finProdFinEquiv.symm q).1 (finProdFinEquiv.symm q).2 * P) := by
        simp only [Ψp, map_mul]; ring
      rw [he, norm_pgLp_liftK_mul_liftA_sq, hK, ← mulOp_apply]
      norm_num
  have hL := model_quadForm_eq (ymMomContModel Nc g fabc) ⟨pgLp Ψp, pgLp_mem_core Ψp⟩
  have hK0 := ymK0_quadForm_eq Nc g fabc P
  linarith only [hL, hK0, hkin, hforms]

set_option maxHeartbeats 400000 in
-- Summing the per-`(i, a)` cross-form estimates over the finite colour-spatial indices.
theorem ymMomCont_k0_energy_error_bound (Nc : ℕ) (g : ℝ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ)
    (P : MvPolynomial (Fin (3 * Nc)) ℂ)
    (K : MvPolynomial (Fin 3) ℂ) (hK : ‖pgLp K‖ = 1) :
    quadForm (ymMomContModel Nc g fabc).innerHam
        ⟨pgLp (liftK Nc K * liftA Nc P),
          pgLp_mem_core (liftK Nc K * liftA Nc P)⟩ ≤
      quadForm (ymK0Model Nc g fabc).innerHam ⟨pgLp P, pgLp_mem_core P⟩ +
        18 * (∑ j : Fin 3, ‖pgLp (X j * K)‖ ^ 2) *
          (∑ _i : Fin 3, ∑ a : Fin Nc, ∑ l : Fin 3,
            ‖pgLp (X (ymK0Coord Nc l a) * P)‖ ^ 2) := by
  let A : ℝ := ∑ j : Fin 3, ‖pgLp (X j * K)‖ ^ 2
  let S : ℝ := ∑ _i : Fin 3, ∑ a : Fin Nc, ∑ l : Fin 3,
    ‖pgLp (X (ymK0Coord Nc l a) * P)‖ ^ 2
  change quadForm (ymMomContModel Nc g fabc).innerHam
      ⟨pgLp (liftK Nc K * liftA Nc P),
        pgLp_mem_core (liftK Nc K * liftA Nc P)⟩ ≤
    quadForm (ymK0Model Nc g fabc).innerHam ⟨pgLp P, pgLp_mem_core P⟩ + 18 * A * S
  rw [ymMomCont_k0_fiber_quadForm_eq Nc g fabc P K hK]
  have hbd : (∑ i : Fin 3, ∑ a : Fin Nc,
      ‖pgLp (mulOp (crossForm Nc i a) (liftK Nc K * liftA Nc P))‖ ^ 2) ≤
      36 * A * S := by
    have hterm : (∑ i : Fin 3, ∑ a : Fin Nc,
        ‖pgLp (mulOp (crossForm Nc i a) (liftK Nc K * liftA Nc P))‖ ^ 2) ≤
        ∑ i : Fin 3, ∑ a : Fin Nc,
          36 * A * (∑ l : Fin 3,
            ‖pgLp (X (ymK0Coord Nc l a) * P)‖ ^ 2) := by
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun a _ => ?_
      exact crossForm_norm_sq_le Nc i a K P
    refine le_trans hterm ?_
    dsimp only [S]
    simp only [Finset.mul_sum]
    exact le_rfl
  have hle : (1 / 2 : ℝ) * (∑ i : Fin 3, ∑ a : Fin Nc,
      ‖pgLp (mulOp (crossForm Nc i a) (liftK Nc K * liftA Nc P))‖ ^ 2) ≤
      18 * A * S := by
    have := mul_le_mul_of_nonneg_left hbd (by norm_num : (0 : ℝ) ≤ 1 / 2)
    have hring : (1 / 2 : ℝ) * (36 * A * S) = 18 * A * S := by ring
    linarith
  linarith

/-- **Combined explicit constrained-state sequence**: there is a sequence of normalized
momentum profiles `K n` whose `liftK (K n) * liftA P` states have `ymMomContModel` energies
converging to the `k = 0` core energy, whose gauge-field polynomial expectations equal the
`k = 0` core expectations at every `n`, and whose momentum first-moment sum
`Σ_j ‖X_j K n‖²` vanishes. -/
theorem ymMomCont_k0_constrained_sequence (Nc : ℕ) (g : ℝ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ)
    (P : MvPolynomial (Fin (3 * Nc)) ℂ) :
    ∃ K : ℕ → MvPolynomial (Fin 3) ℂ,
      (∀ n, ‖pgLp (K n)‖ = 1) ∧
      Tendsto (fun n => quadForm (ymMomContModel Nc g fabc).innerHam
        ⟨pgLp (liftK Nc (K n) * liftA Nc P),
          pgLp_mem_core (liftK Nc (K n) * liftA Nc P)⟩)
        atTop (𝓝 (quadForm (ymK0Model Nc g fabc).innerHam
          ⟨pgLp P, pgLp_mem_core P⟩)) ∧
      (∀ n O, inner ℂ (pgLp (liftK Nc (K n) * liftA Nc P))
        (pgLp (mulOp (liftA Nc O) (liftK Nc (K n) * liftA Nc P))) =
        inner ℂ (pgLp P) (pgLp (mulOp O P))) ∧
      Tendsto (fun n => ∑ j : Fin 3, ‖pgLp (X j * K n)‖ ^ 2) atTop (𝓝 0) := by
  let S : ℝ := ∑ i : Fin 3, ∑ a : Fin Nc, ∑ l : Fin 3,
    ‖pgLp (X (ymK0Coord Nc l a) * P)‖ ^ 2
  have hS0 : 0 ≤ S :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hEx : ∀ n : ℕ, ∃ K : MvPolynomial (Fin 3) ℂ,
      ‖pgLp K‖ = 1 ∧
      ∑ j : Fin 3, ‖pgLp (X j * K)‖ ^ 2 ≤
        1 / (18 * (S + 1) * ((n : ℝ) + 1)) := by
    intro n
    have hε : 0 < 1 / (18 * (S + 1) * ((n : ℝ) + 1)) := by positivity
    exact exists_momentum_profile_small hε
  choose K hKprops using hEx
  have hK : ∀ n, ‖pgLp (K n)‖ = 1 := fun n => (hKprops n).1
  have hA : ∀ n, ∑ j : Fin 3, ‖pgLp (X j * K n)‖ ^ 2 ≤
      1 / (18 * (S + 1) * ((n : ℝ) + 1)) := fun n => (hKprops n).2
  refine ⟨K, hK, ?_, ?_, ?_⟩
  · let q0 : ℝ := quadForm (ymK0Model Nc g fabc).innerHam ⟨pgLp P, pgLp_mem_core P⟩
    have hsub : Tendsto (fun n => quadForm (ymMomContModel Nc g fabc).innerHam
        ⟨pgLp (liftK Nc (K n) * liftA Nc P),
          pgLp_mem_core (liftK Nc (K n) * liftA Nc P)⟩ - q0)
        atTop (𝓝 0) := by
      have hupper : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) := by
        simpa using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
      refine squeeze_zero (fun n => ?_) (fun n => ?_) hupper
      · have heq := ymMomCont_k0_fiber_quadForm_eq Nc g fabc P (K n) (hK n)
        have hnonneg : (0 : ℝ) ≤ (1 / 2 : ℝ) * ∑ i : Fin 3, ∑ a : Fin Nc,
            ‖pgLp (mulOp (crossForm Nc i a)
              (liftK Nc (K n) * liftA Nc P))‖ ^ 2 :=
          mul_nonneg (by norm_num)
            (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
        dsimp only [q0]
        rw [heq]
        linarith
      · have hbound := ymMomCont_k0_energy_error_bound Nc g fabc P (K n) (hK n)
        have hstep : 18 * (∑ j : Fin 3, ‖pgLp (X j * K n)‖ ^ 2) * S ≤
            18 * (1 / (18 * (S + 1) * ((n : ℝ) + 1))) * S := by
          have h18 := mul_le_mul_of_nonneg_left (hA n) (by norm_num : (0 : ℝ) ≤ 18)
          exact mul_le_mul_of_nonneg_right h18 hS0
        have hS1 : 0 < S + 1 := by linarith
        have ht : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        have hcalc : 18 * (1 / (18 * (S + 1) * ((n : ℝ) + 1))) * S =
            (S / (S + 1)) * (1 / ((n : ℝ) + 1)) := by
          field_simp [ne_of_gt hS1, ne_of_gt ht]
        have hfrac : S / (S + 1) ≤ 1 := by
          rw [div_le_one hS1]
          linarith
        have hle : (S / (S + 1)) * (1 / ((n : ℝ) + 1)) ≤ 1 / ((n : ℝ) + 1) := by
          calc (S / (S + 1)) * (1 / ((n : ℝ) + 1))
              ≤ 1 * (1 / ((n : ℝ) + 1)) :=
                mul_le_mul_of_nonneg_right hfrac (by positivity)
            _ = 1 / ((n : ℝ) + 1) := one_mul _
        dsimp only [q0]
        linarith
    have h := hsub.add_const q0
    simpa [q0, sub_add_cancel] using h
  · intro n O
    exact ymMomCont_k0_observable_expectation Nc (K n) (hK n) P O
  · have hupper : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) := by
      simpa using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    refine squeeze_zero (fun n => ?_) (fun n => ?_) hupper
    · exact Finset.sum_nonneg fun _ _ => sq_nonneg _
    · have hbound := hA n
      have hS1 : 0 < S + 1 := by linarith
      have ht : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have h18 : (1 : ℝ) ≤ 18 * (S + 1) := by nlinarith
      have hmul : (n : ℝ) + 1 ≤ 18 * (S + 1) * ((n : ℝ) + 1) := by
        calc (n : ℝ) + 1 = 1 * ((n : ℝ) + 1) := by ring
          _ ≤ 18 * (S + 1) * ((n : ℝ) + 1) :=
            mul_le_mul_of_nonneg_right h18 (le_of_lt ht)
      exact le_trans hbound (one_div_le_one_div_of_le ht hmul)

/-- **Affine-in-momentum observable limit**: for every gauge-field polynomial `P` and every
affine-in-momentum observable `O₀(A) + Σ_j k_j O_j(A)`, there is a sequence of normalized
constrained states whose energies converge to the `k = 0` core energy, whose gauge-field
expectations equal the `k = 0` core expectations, and whose affine observable expectations
converge to the `k = 0` core expectation of `O₀`. -/
theorem ymMomCont_k0_affine_observable_limit (Nc : ℕ) (g : ℝ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ)
    (P O0 : MvPolynomial (Fin (3 * Nc)) ℂ)
    (O1 : Fin 3 → MvPolynomial (Fin (3 * Nc)) ℂ) :
    ∃ K : ℕ → MvPolynomial (Fin 3) ℂ,
      (∀ n, ‖pgLp (K n)‖ = 1) ∧
      Tendsto (fun n => ∑ j : Fin 3, ‖pgLp (X j * K n)‖ ^ 2) atTop (𝓝 0) ∧
      Tendsto (fun n => inner ℂ (pgLp (liftK Nc (K n) * liftA Nc P))
        (pgLp (mulOp (liftA Nc O0 + ∑ j : Fin 3,
          liftK Nc (X j) * liftA Nc (O1 j))
          (liftK Nc (K n) * liftA Nc P))))
        atTop (𝓝 (inner ℂ (pgLp P) (pgLp (mulOp O0 P)))) := by
  obtain ⟨K, hK, -, -, hS⟩ := ymMomCont_k0_constrained_sequence Nc g fabc P
  refine ⟨K, hK, hS, ?_⟩
  let q : ℂ := inner ℂ (pgLp P) (pgLp (mulOp O0 P))
  let C : Fin 3 → ℂ := fun j => inner ℂ (pgLp P) (pgLp (mulOp (O1 j) P))
  have hterm : Tendsto (fun n : ℕ =>
      ∑ j : Fin 3, inner ℂ (pgLp (K n)) (pgLp (X j * K n)) * C j)
      atTop (𝓝 0) := by
    have hsingle : ∀ j : Fin 3, Tendsto (fun n : ℕ =>
        inner ℂ (pgLp (K n)) (pgLp (X j * K n)) * C j) atTop (𝓝 0) := by
      intro j
      have hcomp : Tendsto (fun n : ℕ => ‖pgLp (X j * K n)‖) atTop (𝓝 0) := by
        have hsq : Tendsto (fun n : ℕ => ‖pgLp (X j * K n)‖ ^ 2) atTop (𝓝 0) := by
          refine squeeze_zero (fun n => sq_nonneg _) (fun n => ?_) hS
          exact Finset.single_le_sum (f := fun l : Fin 3 => ‖pgLp (X l * K n)‖ ^ 2)
            (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
        simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using
          (Real.continuous_sqrt.tendsto (0 : ℝ)).comp hsq
      have hbd : Tendsto (fun n : ℕ => ‖pgLp (X j * K n)‖ * ‖C j‖)
          atTop (𝓝 0) := by
        simpa using hcomp.mul_const ‖C j‖
      refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
      refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) hbd
      rw [Complex.norm_mul]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      calc ‖inner ℂ (pgLp (K n)) (pgLp (X j * K n))‖
          ≤ ‖pgLp (K n)‖ * ‖pgLp (X j * K n)‖ :=
            norm_inner_le_norm _ _
        _ = ‖pgLp (X j * K n)‖ := by rw [hK n, one_mul]
    simpa using tendsto_finset_sum (Finset.univ : Finset (Fin 3))
      (fun j _ => hsingle j)
  have hlim := hterm.add_const q
  have hfun : (fun n : ℕ => inner ℂ (pgLp (liftK Nc (K n) * liftA Nc P))
      (pgLp (mulOp (liftA Nc O0 + ∑ j : Fin 3,
        liftK Nc (X j) * liftA Nc (O1 j))
        (liftK Nc (K n) * liftA Nc P)))) =
      fun n : ℕ => q + ∑ j : Fin 3,
        inner ℂ (pgLp (K n)) (pgLp (X j * K n)) * C j := by
    funext n
    rw [ymMomCont_k0_affine_observable_expectation Nc (K n) (hK n) P O0 O1]
  rw [hfun]
  simpa [q, add_comm] using hlim

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
-- The quadratic observable limit expands the momentum sums.
/-- **Quadratic-in-momentum observable limit**: for every gauge-field polynomial `P` and every
quadratic-in-momentum observable
`O₀(A) + Σ_j k_j O₁_j(A) + Σ_{j,l} k_j k_l O₂_{jl}(A)`, there
is a sequence of normalized constrained states whose energies converge to the `k = 0` core
energy, whose gauge-field expectations equal the `k = 0` core expectations, and whose quadratic
observable expectations converge to the `k = 0` core expectation of `O₀`. -/
theorem ymMomCont_k0_quadratic_observable_limit (Nc : ℕ) (g : ℝ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ)
    (P O0 : MvPolynomial (Fin (3 * Nc)) ℂ)
    (O1 : Fin 3 → MvPolynomial (Fin (3 * Nc)) ℂ)
    (O2 : Fin 3 → Fin 3 → MvPolynomial (Fin (3 * Nc)) ℂ) :
    ∃ K : ℕ → MvPolynomial (Fin 3) ℂ,
      (∀ n, ‖pgLp (K n)‖ = 1) ∧
      Tendsto (fun n => ∑ j : Fin 3, ‖pgLp (X j * K n)‖ ^ 2) atTop (𝓝 0) ∧
      Tendsto (fun n => inner ℂ (pgLp (liftK Nc (K n) * liftA Nc P))
        (pgLp (mulOp (liftA Nc O0 +
          ∑ j : Fin 3, liftK Nc (X j) * liftA Nc (O1 j) +
          ∑ j : Fin 3, ∑ l : Fin 3,
            liftK Nc (X j * X l) * liftA Nc (O2 j l))
          (liftK Nc (K n) * liftA Nc P))))
        atTop (𝓝 (inner ℂ (pgLp P) (pgLp (mulOp O0 P)))) := by
  obtain ⟨K, hK, -, -, hS⟩ := ymMomCont_k0_constrained_sequence Nc g fabc P
  refine ⟨K, hK, hS, ?_⟩
  let q : ℂ := inner ℂ (pgLp P) (pgLp (mulOp O0 P))
  let C1 : Fin 3 → ℂ := fun j => inner ℂ (pgLp P) (pgLp (mulOp (O1 j) P))
  let C2 : Fin 3 → Fin 3 → ℂ := fun j l =>
    inner ℂ (pgLp P) (pgLp (mulOp (O2 j l) P))
  have hX : ∀ j : Fin 3, Tendsto (fun n : ℕ => ‖pgLp (X j * K n)‖) atTop (𝓝 0) := by
    intro j
    have hsq : Tendsto (fun n : ℕ => ‖pgLp (X j * K n)‖ ^ 2) atTop (𝓝 0) := by
      refine squeeze_zero (fun n => sq_nonneg _) (fun n => ?_) hS
      exact Finset.single_le_sum (f := fun l : Fin 3 => ‖pgLp (X l * K n)‖ ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
    simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using
      (Real.continuous_sqrt.tendsto (0 : ℝ)).comp hsq
  have hA : Tendsto (fun n : ℕ => ∑ j : Fin 3,
      inner ℂ (pgLp (K n)) (pgLp (X j * K n)) * C1 j) atTop (𝓝 0) := by
    have hsingle : ∀ j : Fin 3, Tendsto (fun n : ℕ =>
        inner ℂ (pgLp (K n)) (pgLp (X j * K n)) * C1 j) atTop (𝓝 0) := by
      intro j
      refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
      have hbd : Tendsto (fun n : ℕ => ‖pgLp (X j * K n)‖ * ‖C1 j‖)
          atTop (𝓝 0) := by
        simpa using (hX j).mul_const ‖C1 j‖
      refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) hbd
      rw [Complex.norm_mul]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      calc ‖inner ℂ (pgLp (K n)) (pgLp (X j * K n))‖
          ≤ ‖pgLp (K n)‖ * ‖pgLp (X j * K n)‖ := norm_inner_le_norm _ _
        _ = ‖pgLp (X j * K n)‖ := by rw [hK n, one_mul]
    simpa using tendsto_finset_sum (Finset.univ : Finset (Fin 3))
      (fun j _ => hsingle j)
  have hB : Tendsto (fun n : ℕ => ∑ j : Fin 3, ∑ l : Fin 3,
      inner ℂ (pgLp (K n)) (pgLp (X j * (X l * K n))) * C2 j l) atTop (𝓝 0) := by
    have hpair : ∀ j l : Fin 3, Tendsto (fun n : ℕ =>
        inner ℂ (pgLp (K n)) (pgLp (X j * (X l * K n))) * C2 j l)
        atTop (𝓝 0) := by
      intro j l
      refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
      have hbd : Tendsto (fun n : ℕ =>
          ‖pgLp (X j * K n)‖ * ‖pgLp (X l * K n)‖ * ‖C2 j l‖)
          atTop (𝓝 0) := by
        simpa using ((hX j).mul (hX l)).mul_const ‖C2 j l‖
      refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) hbd
      rw [Complex.norm_mul]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      rw [inner_pgLp_mul_X_left]
      exact norm_inner_le_norm _ _
    have hrow : ∀ j : Fin 3, Tendsto (fun n : ℕ => ∑ l : Fin 3,
        inner ℂ (pgLp (K n)) (pgLp (X j * (X l * K n))) * C2 j l)
        atTop (𝓝 0) := by
      intro j
      simpa using tendsto_finset_sum (Finset.univ : Finset (Fin 3))
        (fun l _ => hpair j l)
    simpa using tendsto_finset_sum (Finset.univ : Finset (Fin 3))
      (fun j _ => hrow j)
  have hfun : (fun n : ℕ => inner ℂ (pgLp (liftK Nc (K n) * liftA Nc P))
      (pgLp (mulOp (liftA Nc O0 +
        ∑ j : Fin 3, liftK Nc (X j) * liftA Nc (O1 j) +
        ∑ j : Fin 3, ∑ l : Fin 3,
          liftK Nc (X j * X l) * liftA Nc (O2 j l))
        (liftK Nc (K n) * liftA Nc P)))) =
      fun n : ℕ => q + (∑ j : Fin 3,
        inner ℂ (pgLp (K n)) (pgLp (X j * K n)) * C1 j) +
        ∑ j : Fin 3, ∑ l : Fin 3,
          inner ℂ (pgLp (K n)) (pgLp (X j * (X l * K n))) * C2 j l := by
    funext n
    simpa only [q, C1, C2] using
      ymMomCont_k0_quadratic_observable_expectation Nc (K n) (hK n) P O0 O1 O2
  have hsum : Tendsto (fun n : ℕ =>
      (∑ j : Fin 3, inner ℂ (pgLp (K n)) (pgLp (X j * K n)) * C1 j) +
      ∑ j : Fin 3, ∑ l : Fin 3,
        inner ℂ (pgLp (K n)) (pgLp (X j * (X l * K n))) * C2 j l)
      atTop (𝓝 0) := by simpa using hA.add hB
  have hlim := hsum.add_const q
  rw [hfun]
  simpa [q, add_comm, add_left_comm, add_assoc] using hlim

/-! ## 3. Semisimplicity of `suNGaugeAlgebra N hN` (`N ≥ 2`) -/

private def matUnitK (N : ℕ) (i j : Fin N) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun r s => if r = i ∧ s = j then 1 else 0

private lemma comm_matUnitK_of_sym_antisym {N : ℕ} (M : Matrix (Fin N) (Fin N) ℂ)
    (i j : Fin N) (h : i < j)
    (hsym : M * suNGenRaw N (.sym i j h) = suNGenRaw N (.sym i j h) * M)
    (hanti : M * suNGenRaw N (.antisym i j h) = suNGenRaw N (.antisym i j h) * M) :
    M * matUnitK N i j = matUnitK N i j * M ∧ M * matUnitK N j i = matUnitK N j i * M := by
  have hS_eq : (2 : ℂ) • suNGenRaw N (.sym i j h) = matUnitK N i j + matUnitK N j i := by
    ext r s
    change (2 : ℂ) * ((1 / 2 : ℂ) *
        ((if r = i ∧ s = j then (1 : ℂ) else 0) + (if r = j ∧ s = i then 1 else 0))) =
      (if r = i ∧ s = j then 1 else 0) + (if r = j ∧ s = i then 1 else 0)
    ring
  have hA_eq : ((-2 : ℂ) * Complex.I) • suNGenRaw N (.antisym i j h) =
      matUnitK N j i - matUnitK N i j := by
    ext r s
    change ((-2 : ℂ) * Complex.I) * ((1 / 2 : ℂ) *
        ((-Complex.I) * (if r = i ∧ s = j then (1 : ℂ) else 0) +
          Complex.I * (if r = j ∧ s = i then 1 else 0))) =
      (if r = j ∧ s = i then 1 else 0) - (if r = i ∧ s = j then 1 else 0)
    linear_combination
      (if r = i ∧ s = j then (1 : ℂ) else 0) * Complex.I_mul_I -
      (if r = j ∧ s = i then (1 : ℂ) else 0) * Complex.I_mul_I
  have h1 : M * (matUnitK N i j + matUnitK N j i) = (matUnitK N i j + matUnitK N j i) * M := by
    rw [← hS_eq, mul_smul_comm, smul_mul_assoc, hsym]
  have h2 : M * (matUnitK N j i - matUnitK N i j) = (matUnitK N j i - matUnitK N i j) * M := by
    rw [← hA_eq, mul_smul_comm, smul_mul_assoc, hanti]
  constructor
  · have hsub : M * (matUnitK N i j + matUnitK N j i) - M * (matUnitK N j i - matUnitK N i j) =
        (matUnitK N i j + matUnitK N j i) * M - (matUnitK N j i - matUnitK N i j) * M :=
      congrArg₂ (· - ·) h1 h2
    have hhalf := congrArg (fun A : Matrix (Fin N) (Fin N) ℂ => (1 / 2 : ℂ) • A) hsub
    dsimp only at hhalf
    rw [← mul_sub, ← mul_smul_comm, ← sub_mul, ← smul_mul_assoc] at hhalf
    have hmat : (1 / 2 : ℂ) • ((matUnitK N i j + matUnitK N j i) -
        (matUnitK N j i - matUnitK N i j)) = matUnitK N i j := by
      ext r s; simp; ring
    rwa [hmat] at hhalf
  · have hadd : M * (matUnitK N i j + matUnitK N j i) + M * (matUnitK N j i - matUnitK N i j) =
        (matUnitK N i j + matUnitK N j i) * M + (matUnitK N j i - matUnitK N i j) * M :=
      congrArg₂ (· + ·) h1 h2
    have hhalf := congrArg (fun A : Matrix (Fin N) (Fin N) ℂ => (1 / 2 : ℂ) • A) hadd
    dsimp only at hhalf
    rw [← mul_add, ← mul_smul_comm, ← add_mul, ← smul_mul_assoc] at hhalf
    have hmat : (1 / 2 : ℂ) • ((matUnitK N i j + matUnitK N j i) +
        (matUnitK N j i - matUnitK N i j)) = matUnitK N j i := by
      ext r s; simp; ring
    rwa [hmat] at hhalf

/-- **Trivial center of `su(N)` (`N ≥ 2`)**: if `∑_b f_{abc} v_b = 0` for all `a, c`, then
`v = 0`. -/
theorem suNFabc_ad_injective (N : ℕ) (hN : 2 ≤ N) (v : Fin (N ^ 2 - 1) → ℝ)
    (hv : ∀ a c : Fin (N ^ 2 - 1), ∑ b : Fin (N ^ 2 - 1), suNFabc N hN a b c * v b = 0) :
    v = 0 := by
  let M : Matrix (Fin N) (Fin N) ℂ := ∑ b : Fin (N ^ 2 - 1), ((v b : ℝ) : ℂ) • suNGen N hN b
  have hcomm : ∀ c : Fin (N ^ 2 - 1), M * suNGen N hN c = suNGen N hN c * M := by
    intro c
    apply sub_eq_zero.mp
    have hsub : M * suNGen N hN c - suNGen N hN c * M =
        ∑ b : Fin (N ^ 2 - 1), ((v b : ℝ) : ℂ) •
          (suNGen N hN b * suNGen N hN c - suNGen N hN c * suNGen N hN b) := by
      simp only [M, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm,
        ← Finset.sum_sub_distrib, smul_sub]
    rw [hsub]
    have hcl : ∀ b : Fin (N ^ 2 - 1),
        suNGen N hN b * suNGen N hN c - suNGen N hN c * suNGen N hN b =
          Complex.I • ∑ a : Fin (N ^ 2 - 1), ((suNFabc N hN b c a : ℝ) : ℂ) • suNGen N hN a :=
      fun b => suNGen_closes N hN b c
    simp_rw [hcl]
    have hpull : (∑ b : Fin (N ^ 2 - 1), ((v b : ℝ) : ℂ) •
          (Complex.I • ∑ a : Fin (N ^ 2 - 1), ((suNFabc N hN b c a : ℝ) : ℂ) • suNGen N hN a)) =
        Complex.I • ∑ b : Fin (N ^ 2 - 1), ((v b : ℝ) : ℂ) •
          ∑ a : Fin (N ^ 2 - 1), ((suNFabc N hN b c a : ℝ) : ℂ) • suNGen N hN a := by
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun b _ => smul_comm ((v b : ℝ) : ℂ) Complex.I _
    rw [hpull]
    have hswap : (∑ b : Fin (N ^ 2 - 1), ((v b : ℝ) : ℂ) •
          ∑ a : Fin (N ^ 2 - 1), ((suNFabc N hN b c a : ℝ) : ℂ) • suNGen N hN a) =
        ∑ a : Fin (N ^ 2 - 1),
          ((∑ b : Fin (N ^ 2 - 1), suNFabc N hN a b c * v b : ℝ) : ℂ) • suNGen N hN a := by
      simp_rw [Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.sum_smul]
      congr 1
      push_cast
      refine Finset.sum_congr rfl fun b _ => ?_
      have hcyc : suNFabc N hN b c a = suNFabc N hN a b c :=
        ((suNGaugeAlgebra N hN).cyclic a b c).symm
      rw [hcyc]; ring
    rw [hswap]
    have hz : ∀ a : Fin (N ^ 2 - 1),
        ((∑ b : Fin (N ^ 2 - 1), suNFabc N hN a b c * v b : ℝ) : ℂ) • suNGen N hN a = 0 := by
      intro a; rw [hv a c]; simp
    rw [Finset.sum_eq_zero fun a _ => hz a, smul_zero]
  have hE : ∀ i j : Fin N, i ≠ j → M * matUnitK N i j = matUnitK N i j * M := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have hs := hcomm ((sunIdxEquiv N (by omega)).symm (.sym i j hlt))
      have ha := hcomm ((sunIdxEquiv N (by omega)).symm (.antisym i j hlt))
      simp only [suNGen, Equiv.apply_symm_apply] at hs ha
      exact (comm_matUnitK_of_sym_antisym M i j hlt hs ha).1
    · have hs := hcomm ((sunIdxEquiv N (by omega)).symm (.sym j i hgt))
      have ha := hcomm ((sunIdxEquiv N (by omega)).symm (.antisym j i hgt))
      simp only [suNGen, Equiv.apply_symm_apply] at hs ha
      exact (comm_matUnitK_of_sym_antisym M j i hgt hs ha).2
  have hdiag : ∀ r s : Fin N, r ≠ s → M r s = 0 := by
    intro r s hrs
    have he2 := congrArg (fun A : Matrix (Fin N) (Fin N) ℂ => A s s) (hE s r hrs.symm)
    simp only [Matrix.mul_apply, matUnitK, Matrix.of_apply, true_and] at he2
    have hL2 : (∑ k : Fin N, M s k * if k = s ∧ s = r then (1 : ℂ) else 0) = 0 :=
      Finset.sum_eq_zero fun k _ => by simp [hrs.symm]
    have hR2 : (∑ k : Fin N, (if k = r then (1 : ℂ) else 0) * M k s) = M r s := by
      rw [Finset.sum_eq_single r]
      · simp
      · intro k _ hk; simp [hk]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    have heq : (0 : ℂ) = M r s := by rwa [hL2, hR2] at he2
    exact heq.symm
  have hconst : ∀ i j : Fin N, M i i = M j j := by
    intro i j
    by_cases hij : i = j
    · subst hij; rfl
    · have he := congrArg (fun A : Matrix (Fin N) (Fin N) ℂ => A i j) (hE i j hij)
      simp only [Matrix.mul_apply, matUnitK, Matrix.of_apply, true_and, and_true] at he
      have hL : (∑ k : Fin N, M i k * if k = i then (1 : ℂ) else 0) = M i i := by
        rw [Finset.sum_eq_single i]
        · simp
        · intro k _ hk; simp [hk]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      have hR : (∑ k : Fin N, (if k = j then (1 : ℂ) else 0) * M k j) = M j j := by
        rw [Finset.sum_eq_single j]
        · simp
        · intro k _ hk; simp [hk]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      rwa [hL, hR] at he
  let i0 : Fin N := ⟨0, by omega⟩
  have hMtr : M.trace = 0 := by
    simp only [M, Matrix.trace_sum, Matrix.trace_smul, suNGen_trace_zero, smul_zero,
      Finset.sum_const_zero]
  have hMtr2 : M.trace = (N : ℂ) * M i0 i0 := by
    simp only [Matrix.trace, Matrix.diag]
    calc ∑ r : Fin N, M r r = ∑ _r : Fin N, M i0 i0 :=
          Finset.sum_congr rfl fun r _ => hconst r i0
      _ = (N : ℂ) * M i0 i0 := by simp
  have hM00 : M i0 i0 = 0 := by
    rw [hMtr2] at hMtr
    exact (mul_eq_zero.mp hMtr).resolve_left (by exact_mod_cast (by omega : N ≠ 0))
  have hM0 : M = 0 := by
    ext r s
    by_cases hrs : r = s
    · subst hrs; rw [hconst r i0, hM00]; rfl
    · rw [hdiag r s hrs]; rfl
  funext d
  have htrd : (suNGen N hN d * M).trace = 0 := by rw [hM0, mul_zero, Matrix.trace_zero]
  have htrd2 : (suNGen N hN d * M).trace = ((v d : ℝ) : ℂ) * (1 / 2 : ℂ) := by
    simp only [M, Finset.mul_sum, mul_smul_comm, Matrix.trace_sum, Matrix.trace_smul]
    rw [Finset.sum_eq_single d]
    · rw [suNGen_traceOrthonormal N hN d d]; simp [smul_eq_mul]
    · intro b _ hb
      rw [suNGen_traceOrthonormal N hN d b, if_neg (Ne.symm hb)]; simp
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  rw [htrd2] at htrd
  have hvdC : ((v d : ℝ) : ℂ) = 0 := (mul_eq_zero.mp htrd).resolve_right (by norm_num)
  exact Complex.ofReal_injective hvdC

/-- **Compact-sphere `ℓ¹` adjoint lower bound for arbitrary `SU(N)` (`N ≥ 2`)**. -/
theorem suNFabc_ad_l1_lower_bound (N : ℕ) (hN : 2 ≤ N) :
    ∃ κ : ℝ, 0 < κ ∧
      ∀ v : Fin (N ^ 2 - 1) → ℝ,
        κ * Real.sqrt (∑ b : Fin (N ^ 2 - 1), v b ^ 2) ≤
          ∑ a : Fin (N ^ 2 - 1), ∑ c : Fin (N ^ 2 - 1),
            |∑ b : Fin (N ^ 2 - 1), suNFabc N hN a b c * v b| := by
  let Nc := N ^ 2 - 1
  have hNc_pos : 0 < Nc := by
    have : 4 ≤ N ^ 2 := by nlinarith
    omega
  let f : EuclideanSpace ℝ (Fin Nc) → ℝ := fun v =>
    ∑ a : Fin Nc, ∑ c : Fin Nc, |∑ b : Fin Nc, suNFabc N hN a b c * v b|
  have hcont : Continuous f := by
    refine continuous_finset_sum _ fun a _ => continuous_finset_sum _ fun c _ => ?_
    refine continuous_abs.comp (continuous_finset_sum _ fun b _ => ?_)
    exact continuous_const.mul ((continuous_apply b).comp (PiLp.continuous_ofLp 2 _))
  have hS_ne : (Metric.sphere (0 : EuclideanSpace ℝ (Fin Nc)) 1).Nonempty := by
    let e0 : EuclideanSpace ℝ (Fin Nc) := WithLp.toLp 2 (fun b => if b.val = 0 then (1 : ℝ) else 0)
    refine ⟨e0, ?_⟩
    rw [Metric.mem_sphere, dist_zero_right, EuclideanSpace.norm_eq]
    have hs : (∑ b : Fin Nc, ‖e0 b‖ ^ 2) = 1 := by
      rw [Finset.sum_eq_single ⟨0, hNc_pos⟩]
      · simp [e0]
      · intro b _ hb
        have : b.val ≠ 0 := fun h => hb (Fin.ext h)
        simp [e0, this]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    rw [hs, Real.sqrt_one]
  obtain ⟨v₀, hv₀_mem, hv₀_min⟩ :=
    (isCompact_sphere (0 : EuclideanSpace ℝ (Fin Nc)) 1).exists_isMinOn hS_ne hcont.continuousOn
  have hv₀_pos : 0 < f v₀ := by
    have hnn : 0 ≤ f v₀ :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
    by_contra hle
    have h0 : f v₀ = 0 := le_antisymm (not_lt.mp hle) hnn
    have hall : ∀ a c : Fin Nc, ∑ b : Fin Nc, suNFabc N hN a b c * v₀ b = 0 := by
      intro a c
      have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun a' _ =>
        Finset.sum_nonneg fun _ _ => abs_nonneg _)).mp h0 a (Finset.mem_univ a)
      have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => abs_nonneg _)).mp
        h1 c (Finset.mem_univ c)
      exact abs_eq_zero.mp h2
    have hv0 : (v₀ : Fin Nc → ℝ) = 0 := suNFabc_ad_injective N hN v₀ hall
    have hnorm1 : ‖v₀‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hv₀_mem
    have hnorm0 : ‖v₀‖ = 0 := by
      rw [EuclideanSpace.norm_eq]
      simp [show ∀ b, v₀ b = 0 from fun b => congrFun hv0 b]
    linarith
  refine ⟨f v₀, hv₀_pos, fun v => ?_⟩
  let u : EuclideanSpace ℝ (Fin Nc) := WithLp.toLp 2 v
  have hnorm_u : ‖u‖ = Real.sqrt (∑ b : Fin Nc, v b ^ 2) := by
    rw [EuclideanSpace.norm_eq]
    congr 1; refine Finset.sum_congr rfl fun b _ => ?_
    simp [u, sq_abs]
  by_cases hu : ‖u‖ = 0
  · rw [← hnorm_u, hu, mul_zero]
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  · have hpos : 0 < ‖u‖ := lt_of_le_of_ne (norm_nonneg u) (Ne.symm hu)
    let w : EuclideanSpace ℝ (Fin Nc) := ‖u‖⁻¹ • u
    have hw_mem : w ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin Nc)) 1 := by
      rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hu]
    have hmin : f v₀ ≤ f w := hv₀_min hw_mem
    have hhom : f w = ‖u‖⁻¹ * f u := by
      simp only [f, w]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      have : (∑ b : Fin Nc, suNFabc N hN a b c * (‖u‖⁻¹ • u) b) =
          ‖u‖⁻¹ * ∑ b : Fin Nc, suNFabc N hN a b c * u b := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        change suNFabc N hN a b c * (‖u‖⁻¹ * u b) = _
        ring
      rw [this, abs_mul, abs_of_pos (inv_pos.mpr hpos)]
    rw [hhom] at hmin
    have hmul := mul_le_mul_of_nonneg_left hmin (le_of_lt hpos)
    rw [← mul_assoc, mul_inv_cancel₀ hu, one_mul, mul_comm] at hmul
    simpa only [hnorm_u, f, u, WithLp.ofLp_toLp] using hmul

/-! ## 4. Simon's confining `‖A‖₂` operator lower bound for arbitrary `SU(N)` (`N ≥ 2`, `g ≠ 0`) -/

private lemma ymK0CommForm_cyclic_split (Nc : ℕ) (g : ℝ) (G : GaugeAlgebra Nc)
    (j : Fin 3) (a c : Fin Nc) :
    let l : Fin 3 := j + 1
    let i : Fin 3 := j + 2
    let L : MvPolynomial (Fin (3 * Nc)) ℂ :=
      ∑ b : Fin Nc, ((g * G.f a b c : ℝ) : ℂ) • X (ymK0Coord Nc j b)
    let R : MvPolynomial (Fin (3 * Nc)) ℂ :=
      ∑ b : Fin Nc, ∑ c' ∈ Finset.univ.erase c,
        ((g * G.f a b c' : ℝ) : ℂ) • (X (ymK0Coord Nc j b) * X (ymK0Coord Nc l c'))
    ymK0CommForm Nc g G.f i a = L * X (ymK0Coord Nc l c) + R ∧
      RealCoeff L ∧ RealCoeff R ∧
      pderiv (ymK0Coord Nc l c) L = 0 ∧ pderiv (ymK0Coord Nc l c) R = 0 := by
  intro l i L R
  have hlevi_sum : ∀ F : Fin 3 → Fin 3 → MvPolynomial (Fin (3 * Nc)) ℂ,
      (∑ j' : Fin 3, ∑ l' : Fin 3, ((levi i j' l' : ℝ) : ℂ) • F j' l') = F j l - F l j := by
    intro F
    have hadd : (j = 0 ∧ j + 1 = 1 ∧ j + 2 = 2) ∨ (j = 1 ∧ j + 1 = 2 ∧ j + 2 = 0) ∨
        (j = 2 ∧ j + 1 = 0 ∧ j + 2 = 1) := by revert j; decide
    rcases hadd with ⟨rfl, hl, hi⟩ | ⟨rfl, hl, hi⟩ | ⟨rfl, hl, hi⟩ <;>
      (dsimp only [l, i]; rw [hl, hi]; simp only [Fin.sum_univ_three, levi]; norm_num;
        simp [sub_eq_add_neg]; try abel)
  have hswap : (∑ b : Fin Nc, ∑ c' : Fin Nc,
        ((G.f a b c' : ℝ) : ℂ) •
          ((X (ymK0Coord Nc j b) : MvPolynomial (Fin (3 * Nc)) ℂ) * X (ymK0Coord Nc l c'))) -
      (∑ b : Fin Nc, ∑ c' : Fin Nc,
        ((G.f a b c' : ℝ) : ℂ) •
          ((X (ymK0Coord Nc l b) : MvPolynomial (Fin (3 * Nc)) ℂ) * X (ymK0Coord Nc j c'))) =
      ∑ b : Fin Nc, ∑ c' : Fin Nc,
        ((2 * G.f a b c' : ℝ) : ℂ) •
          ((X (ymK0Coord Nc j b) : MvPolynomial (Fin (3 * Nc)) ℂ) * X (ymK0Coord Nc l c')) := by
    have hr : (∑ x : Fin Nc, ∑ y : Fin Nc,
          ((G.f a x y : ℝ) : ℂ) •
            ((X (ymK0Coord Nc l x) : MvPolynomial (Fin (3 * Nc)) ℂ) * X (ymK0Coord Nc j y))) =
        ∑ b : Fin Nc, ∑ c' : Fin Nc,
          ((G.f a c' b : ℝ) : ℂ) •
            ((X (ymK0Coord Nc j b) : MvPolynomial (Fin (3 * Nc)) ℂ) * X (ymK0Coord Nc l c')) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c' _ => ?_
      rw [mul_comm (X (ymK0Coord Nc l c'))]
    rw [hr, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun c' _ => ?_
    have hant : G.f a b c' - G.f a c' b = 2 * G.f a b c' := by
      have h1 := G.cyclic a c' b
      have h2 := G.antisymm c' b a
      have h3 := G.cyclic a b c'
      linarith
    rw [← sub_smul]; congr 1; exact_mod_cast hant
  have hform : ymK0CommForm Nc g G.f i a =
      ∑ b : Fin Nc, ∑ c' : Fin Nc,
        ((g * G.f a b c' : ℝ) : ℂ) • (X (ymK0Coord Nc j b) * X (ymK0Coord Nc l c')) := by
    unfold ymK0CommForm
    rw [hlevi_sum, hswap, Finset.smul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun c' _ => ?_
    rw [smul_smul]; congr 1; push_cast; ring
  have hdec : ymK0CommForm Nc g G.f i a = L * X (ymK0Coord Nc l c) + R := by
    rw [hform]
    have hsplit : ∀ b : Fin Nc,
        (∑ c' : Fin Nc,
          ((g * G.f a b c' : ℝ) : ℂ) •
            ((X (ymK0Coord Nc j b) : MvPolynomial (Fin (3 * Nc)) ℂ) * X (ymK0Coord Nc l c'))) =
        ((g * G.f a b c : ℝ) : ℂ) •
            (X (ymK0Coord Nc j b) : MvPolynomial (Fin (3 * Nc)) ℂ) * X (ymK0Coord Nc l c) +
          ∑ c' ∈ Finset.univ.erase c,
            ((g * G.f a b c' : ℝ) : ℂ) •
              ((X (ymK0Coord Nc j b) : MvPolynomial (Fin (3 * Nc)) ℂ) * X (ymK0Coord Nc l c')) := by
      intro b
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c)]
      congr 1; simp [smul_mul_assoc]
    simp_rw [hsplit, Finset.sum_add_distrib]
    congr 1
    simp [L, Finset.sum_mul]
  have hLreal : RealCoeff L :=
    RealCoeff.sum (s := Finset.univ) fun b _ => RealCoeff.smul (realCoeff_X _)
  have hRreal : RealCoeff R :=
    RealCoeff.sum (s := Finset.univ) fun b _ => RealCoeff.sum (s := Finset.univ.erase c) fun c' _ =>
      RealCoeff.smul ((realCoeff_X _).mul (realCoeff_X _))
  have hjl : j ≠ l := by fin_cases j <;> decide
  have hLl : pderiv (ymK0Coord Nc l c) L = 0 := by
    rw [map_sum]
    refine Finset.sum_eq_zero fun b _ => ?_
    have hne : ymK0Coord Nc j b ≠ ymK0Coord Nc l c := by
      intro he; exact hjl (Prod.mk.inj (finProdFinEquiv.injective he)).1
    simp [smul_eq_C_mul, Derivation.leibniz, pderiv_X_of_ne hne]
  have hRl : pderiv (ymK0Coord Nc l c) R = 0 := by
    rw [map_sum]
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [map_sum]
    refine Finset.sum_eq_zero fun c' hc' => ?_
    have hne1 : ymK0Coord Nc j b ≠ ymK0Coord Nc l c := by
      intro he; exact hjl (Prod.mk.inj (finProdFinEquiv.injective he)).1
    have hne2 : ymK0Coord Nc l c' ≠ ymK0Coord Nc l c := by
      intro he
      exact (Finset.mem_erase.mp hc').1 (Prod.mk.inj (finProdFinEquiv.injective he)).2
    simp [smul_eq_C_mul, Derivation.leibniz, pderiv_X_of_ne hne1, pderiv_X_of_ne hne2]
  exact ⟨hdec, hLreal, hRreal, hLl, hRl⟩

private lemma linear_slice_osc_bound_dim {d : ℕ} (hd : 0 < d) (l : Fin d)
    {L R B : MvPolynomial (Fin d) ℂ}
    (hdecomp : B = L * X l + R)
    (hL_real : RealCoeff L) (hR_real : RealCoeff R)
    (hL_l : pderiv l L = 0) (hR_l : pderiv l R = 0)
    (p : MvPolynomial (Fin d) ℂ) :
    (1 / 2 : ℝ) * ∫ x : Vd d, |(evalR L x).re| * ‖pgFun p x‖ ^ 2 ≤
      (1 / 2 : ℝ) * ‖pgLp (momOp l p)‖ ^ 2 + (1 / 2 : ℝ) * ‖pgLp (mulOp B p)‖ ^ 2 := by
  cases d with
  | zero => exact absurd hd (lt_irrefl 0)
  | succ n => exact linear_slice_osc_bound l hdecomp hL_real hR_real hL_l hR_l p

/-- **Simon's confining `‖A‖₂` operator lower bound for arbitrary `SU(N)` (`N ≥ 2`, `g ≠ 0`)**
on the `k = 0` Lüscher / 1-Universe center-of-mass core `L²(ℝ^{3 (N² - 1)})`. -/
theorem suN_ymK0_confining_bound (N : ℕ) (hN : 2 ≤ N) {g : ℝ} (hg : g ≠ 0) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ p : MvPolynomial (Fin (3 * (N ^ 2 - 1))) ℂ,
        c₁ * (∑ m : Fin (3 * (N ^ 2 - 1)), ‖pgLp (momOp m p)‖ ^ 2) +
          c₂ * ∫ x : Vd (3 * (N ^ 2 - 1)), ‖x‖ * ‖pgFun p x‖ ^ 2 ≤
            quadForm (ymK0Model (N ^ 2 - 1) g (suNFabc N hN)).innerHam
              ⟨pgLp p, pgLp_mem_core p⟩ := by
  let Nc := N ^ 2 - 1
  let G := suNGaugeAlgebra N hN
  have hNc_pos : 0 < Nc := by
    have : 4 ≤ N ^ 2 := by nlinarith
    omega
  obtain ⟨κ, hκ_pos, hκ⟩ := suNFabc_ad_l1_lower_bound N hN
  refine ⟨1 / 4, |g| * κ / (4 * (Nc : ℝ)), by norm_num, by positivity, fun p => ?_⟩
  let Q := quadForm (ymK0Model Nc g (suNFabc N hN)).innerHam ⟨pgLp p, pgLp_mem_core p⟩
  have hkin_le : (1 / 2 : ℝ) * ∑ m : Fin (3 * Nc), ‖pgLp (momOp m p)‖ ^ 2 ≤ Q := by
    rw [show Q = _ from ymK0_quadForm_eq Nc g (suNFabc N hN) p]
    exact le_add_of_nonneg_right (mul_nonneg (by norm_num)
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _))
  -- Slice inequality summed over `(j, a, c)`.
  have hslice : ∀ (j : Fin 3) (a c : Fin Nc),
      (|g| / 2) * ∫ x : Vd (3 * Nc),
          |∑ b : Fin Nc, G.f a b c * x (ymK0Coord Nc j b)| * ‖pgFun p x‖ ^ 2 ≤
        (1 / 2 : ℝ) * ‖pgLp (momOp (ymK0Coord Nc (j + 1) c) p)‖ ^ 2 +
          (1 / 2 : ℝ) * ‖pgLp (mulOp (ymK0CommForm Nc g G.f (j + 2) a) p)‖ ^ 2 := by
    intro j a c
    have ⟨hdec, hLr, hRr, hLl, hRl⟩ := ymK0CommForm_cyclic_split Nc g G j a c
    let L : MvPolynomial (Fin (3 * Nc)) ℂ :=
      ∑ b : Fin Nc, ((g * G.f a b c : ℝ) : ℂ) • X (ymK0Coord Nc j b)
    have hosc := linear_slice_osc_bound_dim (by omega : 0 < 3 * Nc) (ymK0Coord Nc (j + 1) c)
      hdec hLr hRr hLl hRl p
    have hLev : ∀ x : Vd (3 * Nc),
        |(evalR L x).re| = |g| * |∑ b : Fin Nc, G.f a b c * x (ymK0Coord Nc j b)| := by
      intro x
      have hev : (evalR L x).re = g * ∑ b : Fin Nc, G.f a b c * x (ymK0Coord Nc j b) := by
        simp only [L, evalR, map_sum, smul_eq_C_mul, map_mul, MvPolynomial.eval_C,
          MvPolynomial.eval_X]
        have hcast : (∑ b : Fin Nc, ((g * G.f a b c : ℝ) : ℂ) * ((x (ymK0Coord Nc j b) : ℝ) : ℂ)) =
            ((g * ∑ b : Fin Nc, G.f a b c * x (ymK0Coord Nc j b) : ℝ) : ℂ) := by
          push_cast; rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun b _ => by ring
        rw [hcast, Complex.ofReal_re]
      rw [hev, abs_mul]
    have hlhs : (1 / 2 : ℝ) * ∫ x : Vd (3 * Nc), |(evalR L x).re| * ‖pgFun p x‖ ^ 2 =
        (|g| / 2) * ∫ x : Vd (3 * Nc),
          |∑ b : Fin Nc, G.f a b c * x (ymK0Coord Nc j b)| * ‖pgFun p x‖ ^ 2 := by
      simp_rw [hLev, mul_assoc, integral_const_mul]; ring
    linarith
  -- Integrability of each summand on the LHS.
  have hint_term : ∀ (j : Fin 3) (a c : Fin Nc),
      Integrable (fun x : Vd (3 * Nc) =>
        |∑ b : Fin Nc, G.f a b c * x (ymK0Coord Nc j b)| * ‖pgFun p x‖ ^ 2) := by
    intro j a c
    let L : MvPolynomial (Fin (3 * Nc)) ℂ :=
      ∑ b : Fin Nc, ((G.f a b c : ℝ) : ℂ) • X (ymK0Coord Nc j b)
    have hcont : Continuous (fun x : Vd (3 * Nc) =>
        |∑ b : Fin Nc, G.f a b c * x (ymK0Coord Nc j b)| * ‖pgFun p x‖ ^ 2) :=
      (continuous_abs.comp (continuous_finset_sum _ fun b _ =>
        continuous_const.mul
          ((continuous_apply (ymK0Coord Nc j b)).comp (PiLp.continuous_ofLp 2 _)))).mul
        ((continuous_pgFun p).norm.pow 2)
    refine ((integrable_pgFun_sq' p).add (integrable_pgFun_sq' (L * p))).mono'
      hcont.aestronglyMeasurable ?_
    filter_upwards with x
    have hLev : ‖pgFun (L * p) x‖ ^ 2 =
        (∑ b : Fin Nc, G.f a b c * x (ymK0Coord Nc j b)) ^ 2 * ‖pgFun p x‖ ^ 2 := by
      have hev : evalR L x = ((∑ b : Fin Nc, G.f a b c * x (ymK0Coord Nc j b) : ℝ) : ℂ) := by
        simp only [L, evalR, map_sum, smul_eq_C_mul, map_mul, MvPolynomial.eval_C,
          MvPolynomial.eval_X]
        push_cast; rfl
      have hpt : pgFun (L * p) x =
          ((∑ b : Fin Nc, G.f a b c * x (ymK0Coord Nc j b) : ℝ) : ℂ) * pgFun p x := by
        simp only [pgFun, map_mul]
        rw [show MvPolynomial.eval (fun r => ((x r : ℝ) : ℂ)) L = evalR L x from rfl, hev]
        ring
      rw [hpt, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    dsimp only [Pi.add_apply]
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) (sq_nonneg _)), hLev]
    have hab : |∑ b : Fin Nc, G.f a b c * x (ymK0Coord Nc j b)| ≤
        1 + (∑ b : Fin Nc, G.f a b c * x (ymK0Coord Nc j b)) ^ 2 := by
      have : |∑ b : Fin Nc, G.f a b c * x (ymK0Coord Nc j b)| ^ 2 =
          (∑ b : Fin Nc, G.f a b c * x (ymK0Coord Nc j b)) ^ 2 := sq_abs _
      nlinarith [sq_nonneg (|∑ b : Fin Nc, G.f a b c * x (ymK0Coord Nc j b)| - 1),
        abs_nonneg (∑ b : Fin Nc, G.f a b c * x (ymK0Coord Nc j b))]
    nlinarith [sq_nonneg ‖pgFun p x‖]
  have hint_norm : Integrable (fun x : Vd (3 * Nc) => ‖x‖ * ‖pgFun p x‖ ^ 2) := by
    have hcont : Continuous (fun x : Vd (3 * Nc) => ‖x‖ * ‖pgFun p x‖ ^ 2) :=
      continuous_norm.mul ((continuous_pgFun p).norm.pow 2)
    refine ((integrable_pgFun_sq' p).add
      (integrable_finset_sum (Finset.univ : Finset (Fin (3 * Nc)))
        fun m _ => integrable_pgFun_sq' (X m * p))).mono'
      hcont.aestronglyMeasurable ?_
    filter_upwards with x
    dsimp only [Pi.add_apply]
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg x) (sq_nonneg _))]
    have hsum_x : ∑ m : Fin (3 * Nc), ‖pgFun (X m * p) x‖ ^ 2 = ‖x‖ ^ 2 * ‖pgFun p x‖ ^ 2 := by
      have hm : ∀ m : Fin (3 * Nc), ‖pgFun (X m * p) x‖ ^ 2 = x m ^ 2 * ‖pgFun p x‖ ^ 2 := by
        intro m
        simp only [pgFun, map_mul, MvPolynomial.eval_X, norm_mul, mul_pow, Complex.norm_real,
          Real.norm_eq_abs, sq_abs]
        ring
      simp_rw [hm, ← Finset.sum_mul]
      congr 1
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      exact Finset.sum_congr rfl fun m _ => by simp [sq_abs]
    rw [hsum_x]
    nlinarith [sq_nonneg (‖x‖ - 1), norm_nonneg x, sq_nonneg ‖pgFun p x‖]
  have hsum_ineq :
      (|g| * κ / 2) * ∫ x : Vd (3 * Nc), ‖x‖ * ‖pgFun p x‖ ^ 2 ≤ (Nc : ℝ) * Q := by
    have hpt : ∀ x : Vd (3 * Nc),
        κ * ‖x‖ ≤ ∑ j : Fin 3, ∑ a : Fin Nc, ∑ c : Fin Nc,
          |∑ b : Fin Nc, G.f a b c * x (ymK0Coord Nc j b)| := by
      intro x
      have hnorm_le : ‖x‖ ≤ ∑ j : Fin 3, Real.sqrt (∑ b : Fin Nc, x (ymK0Coord Nc j b) ^ 2) := by
        have hsq : ‖x‖ ^ 2 = ∑ j : Fin 3, ∑ b : Fin Nc, x (ymK0Coord Nc j b) ^ 2 := by
          rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
          rw [← Fintype.sum_prod_type' (fun j b => x (ymK0Coord Nc j b) ^ 2)]
          refine Fintype.sum_equiv finProdFinEquiv.symm _ _ fun m => ?_
          rw [Real.norm_eq_abs, sq_abs]
          unfold ymK0Coord
          rw [Prod.mk.eta, Equiv.apply_symm_apply]
        have hnn : 0 ≤ ∑ j : Fin 3, Real.sqrt (∑ b : Fin Nc, x (ymK0Coord Nc j b) ^ 2) :=
          Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _
        have hsq_le : ‖x‖ ^ 2 ≤
            (∑ j : Fin 3, Real.sqrt (∑ b : Fin Nc, x (ymK0Coord Nc j b) ^ 2)) ^ 2 := by
          rw [hsq, Fin.sum_univ_three, Fin.sum_univ_three]
          have hr : ∀ j : Fin 3, Real.sqrt (∑ b : Fin Nc, x (ymK0Coord Nc j b) ^ 2) ^ 2 =
              ∑ b : Fin Nc, x (ymK0Coord Nc j b) ^ 2 := fun j =>
            Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
          have ha := Real.sqrt_nonneg (∑ b : Fin Nc, x (ymK0Coord Nc 0 b) ^ 2)
          have hb := Real.sqrt_nonneg (∑ b : Fin Nc, x (ymK0Coord Nc 1 b) ^ 2)
          have hc := Real.sqrt_nonneg (∑ b : Fin Nc, x (ymK0Coord Nc 2 b) ^ 2)
          nlinarith [hr 0, hr 1, hr 2]
        exact le_of_sq_le_sq hsq_le hnn
      calc κ * ‖x‖ ≤ κ * ∑ j : Fin 3, Real.sqrt (∑ b : Fin Nc, x (ymK0Coord Nc j b) ^ 2) :=
            mul_le_mul_of_nonneg_left hnorm_le (le_of_lt hκ_pos)
        _ = ∑ j : Fin 3, κ * Real.sqrt (∑ b : Fin Nc, x (ymK0Coord Nc j b) ^ 2) :=
            Finset.mul_sum _ _ _
        _ ≤ ∑ j : Fin 3, ∑ a : Fin Nc, ∑ c : Fin Nc,
              |∑ b : Fin Nc, G.f a b c * x (ymK0Coord Nc j b)| :=
            Finset.sum_le_sum fun j _ => hκ (fun b => x (ymK0Coord Nc j b))
    have hL : (|g| * κ / 2) * ∫ x : Vd (3 * Nc), ‖x‖ * ‖pgFun p x‖ ^ 2 ≤
        (|g| / 2) * ∑ j : Fin 3, ∑ a : Fin Nc, ∑ c : Fin Nc,
          ∫ x : Vd (3 * Nc),
            |∑ b : Fin Nc, G.f a b c * x (ymK0Coord Nc j b)| * ‖pgFun p x‖ ^ 2 := by
      rw [show (|g| * κ / 2) * ∫ x : Vd (3 * Nc), ‖x‖ * ‖pgFun p x‖ ^ 2 =
          (|g| / 2) * ∫ x : Vd (3 * Nc), (κ * ‖x‖) * ‖pgFun p x‖ ^ 2 by
        simp_rw [mul_assoc, integral_const_mul]; ring]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hsum_eq :
          (∑ j : Fin 3, ∑ a : Fin Nc, ∑ c : Fin Nc,
            ∫ x : Vd (3 * Nc), |∑ b : Fin Nc, G.f a b c * x (ymK0Coord Nc j b)| * ‖pgFun p x‖ ^ 2) =
          ∫ x : Vd (3 * Nc), (∑ j : Fin 3, ∑ a : Fin Nc, ∑ c : Fin Nc,
            |∑ b : Fin Nc, G.f a b c * x (ymK0Coord Nc j b)| * ‖pgFun p x‖ ^ 2) := by
        rw [integral_finset_sum _ fun j _ =>
          integrable_finset_sum _ fun a _ =>
            integrable_finset_sum _ fun c _ => hint_term j a c]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [integral_finset_sum _ fun a _ =>
          integrable_finset_sum _ fun c _ => hint_term j a c]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [integral_finset_sum _ fun c _ => hint_term j a c]
      rw [hsum_eq]
      refine integral_mono (by simpa [mul_assoc] using hint_norm.const_mul κ)
        (integrable_finset_sum _ fun j _ =>
          integrable_finset_sum _ fun a _ =>
            integrable_finset_sum _ fun c _ => hint_term j a c) ?_
      intro x
      dsimp only
      simp only [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (hpt x) (sq_nonneg _)
    have hR : (|g| / 2) * ∑ j : Fin 3, ∑ a : Fin Nc, ∑ c : Fin Nc,
          ∫ x : Vd (3 * Nc), |∑ b : Fin Nc, G.f a b c * x (ymK0Coord Nc j b)| * ‖pgFun p x‖ ^ 2 ≤
        (Nc : ℝ) * Q := by
      calc (|g| / 2) * ∑ j : Fin 3, ∑ a : Fin Nc, ∑ c : Fin Nc,
            ∫ x : Vd (3 * Nc), |∑ b : Fin Nc, G.f a b c * x (ymK0Coord Nc j b)| * ‖pgFun p x‖ ^ 2
          = ∑ j : Fin 3, ∑ a : Fin Nc, ∑ c : Fin Nc,
              (|g| / 2) * ∫ x : Vd (3 * Nc),
                |∑ b : Fin Nc, G.f a b c * x (ymK0Coord Nc j b)| * ‖pgFun p x‖ ^ 2 := by
            simp only [Finset.mul_sum]
        _ ≤ ∑ j : Fin 3, ∑ a : Fin Nc, ∑ c : Fin Nc,
              ((1 / 2 : ℝ) * ‖pgLp (momOp (ymK0Coord Nc (j + 1) c) p)‖ ^ 2 +
                (1 / 2 : ℝ) * ‖pgLp (mulOp (ymK0CommForm Nc g G.f (j + 2) a) p)‖ ^ 2) :=
            Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun a _ =>
              Finset.sum_le_sum fun c _ => hslice j a c
        _ = (Nc : ℝ) * Q := by
            simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
              Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
            have h1 : (∑ j : Fin 3, ∑ c : Fin Nc, ‖pgLp (momOp (ymK0Coord Nc (j + 1) c) p)‖ ^ 2) =
                ∑ m : Fin (3 * Nc), ‖pgLp (momOp m p)‖ ^ 2 := by
              rw [← Fintype.sum_prod_type' (fun j c =>
                ‖pgLp (momOp (ymK0Coord Nc (j + 1) c) p)‖ ^ 2)]
              let e : Fin 3 × Fin Nc ≃ Fin (3 * Nc) :=
                (Equiv.prodCongr (Equiv.addRight (1 : Fin 3)) (Equiv.refl _)).trans finProdFinEquiv
              exact Fintype.sum_equiv e _ _ fun ⟨j, c⟩ => rfl
            have h2 : (∑ j : Fin 3, ∑ a : Fin Nc,
                  ‖pgLp (mulOp (ymK0CommForm Nc g G.f (j + 2) a) p)‖ ^ 2) =
                ∑ i : Fin 3, ∑ a : Fin Nc,
                  ‖pgLp (mulOp (ymK0CommForm Nc g G.f i a) p)‖ ^ 2 := by
              exact Fintype.sum_equiv (Equiv.addRight (2 : Fin 3)) _ _ fun j => rfl
            have hG : G.f = suNFabc N hN := rfl
            rw [h1, h2, hG]
            rw [show Q = _ from ymK0_quadForm_eq Nc g (suNFabc N hN) p]
            ring
    exact le_trans hL hR
  have hdiv : (|g| * κ / (2 * (Nc : ℝ))) * ∫ x : Vd (3 * Nc), ‖x‖ * ‖pgFun p x‖ ^ 2 ≤ Q := by
    have hpos : (0 : ℝ) < (Nc : ℝ) := by exact_mod_cast hNc_pos
    have h := mul_le_mul_of_nonneg_left hsum_ineq (inv_nonneg.mpr (le_of_lt hpos))
    have hL_eq : (Nc : ℝ)⁻¹ * ((|g| * κ / 2) * ∫ x : Vd (3 * Nc), ‖x‖ * ‖pgFun p x‖ ^ 2) =
        (|g| * κ / (2 * (Nc : ℝ))) * ∫ x : Vd (3 * Nc), ‖x‖ * ‖pgFun p x‖ ^ 2 := by
      field_simp [ne_of_gt hpos]
    have hR_eq : (Nc : ℝ)⁻¹ * ((Nc : ℝ) * Q) = Q := by field_simp [ne_of_gt hpos]
    rwa [hL_eq, hR_eq] at h
  change (1 / 4 : ℝ) * ∑ m : Fin (3 * Nc), ‖pgLp (momOp m p)‖ ^ 2 +
      (|g| * κ / (4 * (Nc : ℝ))) * ∫ x : Vd (3 * Nc), ‖x‖ * ‖pgFun p x‖ ^ 2 ≤ Q
  have hhalf_eq : (|g| * κ / (4 * (Nc : ℝ))) * ∫ x : Vd (3 * Nc), ‖x‖ * ‖pgFun p x‖ ^ 2 =
      (1 / 2 : ℝ) * ((|g| * κ / (2 * (Nc : ℝ))) * ∫ x : Vd (3 * Nc), ‖x‖ * ‖pgFun p x‖ ^ 2) := by
    ring
  rw [hhalf_eq]
  linarith

/-! ## 5. Unconditional positive `k = 0` inner form gap (from `k → 0` concentration) -/

/-- **Unconditional positive `k = 0` inner form gap** on the `k = 0` Lüscher core
`L²(ℝ^{3 Nc}_A)`: the concentration enclosure of `ymMomCont_k0_concentration` transfers
the positive gap of `ymMomContModel` down to `ymK0Model`.  For every core state the
`k = 0` energy dominates `ymMomContGap` times its squared norm. -/
theorem ymK0_inner_gap (Nc : ℕ) {g : ℝ} (hg : g ≠ 0)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) {a b c : Fin Nc}
    (hfabc : fabc a b c ≠ fabc a c b) (ψ : polyGaussCore (d := 3 * Nc)) :
    ymMomContGap g fabc a b c * ‖(ψ : L2d (3 * Nc))‖ ^ 2 ≤
      quadForm (ymK0Model Nc g fabc).innerHam ψ := by
  let p := (coreRepPoly (3 * Nc)).equiv.symm ψ
  have hp : (ψ : L2d (3 * Nc)) = pgLp p := by
    simpa [p] using (coreRepPoly (3 * Nc)).coe_symm ψ
  have heq : (⟨pgLp p, pgLp_mem_core p⟩ : polyGaussCore (d := 3 * Nc)) = ψ :=
    Subtype.ext hp.symm
  by_contra hlt
  push_neg at hlt
  let δ : ℝ := ymMomContGap g fabc a b c * ‖(ψ : L2d (3 * Nc))‖ ^ 2 -
    quadForm (ymK0Model Nc g fabc).innerHam ψ
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hε : (0 : ℝ) < δ / 2 := by positivity
  obtain ⟨Ψ, hnorm, -, hhi⟩ := ymMomCont_k0_concentration Nc g fabc p hε
  have hgap := ymMomCont_inner_gap Nc hg fabc hfabc Ψ
  rw [hnorm, ← hp] at hgap
  rw [heq] at hhi
  linarith

/-- **Unconditional positive `k = 0` inner form gap for arbitrary `SU(N)`** (`N ≥ 2`,
`g ≠ 0`) on `L²(ℝ^{3 (N² - 1)}_A)`. -/
theorem suN_ymK0_inner_gap (N : ℕ) (hN : 2 ≤ N) {g : ℝ} (hg : g ≠ 0) :
    let G := suNGaugeAlgebra N hN
    ∃ a b c : Fin (N ^ 2 - 1),
      0 < ymMomContGap g G.f a b c ∧
      ∀ ψ : polyGaussCore (d := 3 * (N ^ 2 - 1)),
        ymMomContGap g G.f a b c * ‖ψ.1‖ ^ 2 ≤
          quadForm (ymK0Model (N ^ 2 - 1) g G.f).innerHam ψ := by
  dsimp only
  let G := suNGaugeAlgebra N hN
  obtain ⟨a, b, c, hne⟩ := suNFabc_nonabelian N hN
  have hne' : G.f a b c ≠ G.f a c b := hne
  exact ⟨a, b, c, ymMomContGap_pos hg hne',
    fun ψ => ymK0_inner_gap (N ^ 2 - 1) hg G.f hne' ψ⟩

private noncomputable def ymK0Factor {d k r : ℕ} (M : Model d k r) :
    Fin k ⊕ Fin r → polyGaussCore (d := d) →ₗ[ℂ] L2d d :=
  Sum.elim (fun i => polyGaussCore.subtype.comp ((coreRepPoly d).op (momOp (M.momentum i))))
    (fun j => polyGaussCore.subtype.comp ((coreRepPoly d).op (mulOp (M.form j))))

private theorem ymK0Inner_pair {d k r : ℕ} (M : Model d k r)
    (x y : polyGaussCore (d := d)) :
    inner ℂ (x : L2d d) (Model.innerHam M y) = (1 / 2 : ℂ) *
      ∑ i, inner ℂ (ymK0Factor M i x) (ymK0Factor M i y) := by
  rw [Model.innerHam, YangMillsNonAbelianEsa.weylPoly, weylOp_apply, inner_smul_right,
    inner_add_right, inner_sum, inner_sum]
  conv_rhs => arg 2; rw [Fintype.sum_sum_type]
  have hpi (i : Fin k) := (coreRepPoly d).symmetricOn_op
    (momOp_polySym (M.momentum i)) x ((coreRepPoly d).op (momOp (M.momentum i)) y)
  have hf (j : Fin r) := (coreRepPoly d).symmetricOn_op
    (mulOp_polySym (M.real_form j)) x ((coreRepPoly d).op (mulOp (M.form j)) y)
  simp only [LinearMap.comp_apply, Submodule.subtype_apply] at hpi hf
  simp only [ymK0Factor, Sum.elim_inl, Sum.elim_inr, LinearMap.comp_apply,
    Submodule.subtype_apply, hpi, hf, Complex.ofReal_div, Complex.ofReal_one,
    Complex.ofReal_ofNat]

set_option maxHeartbeats 800000 in
-- Unifying the `(3 * Nc)` factor sum over `Fin ⊕ Fin` needs extra heartbeats.
private lemma ymK0_factor_norm (Nc : ℕ) {g : ℝ} (hg : g ≠ 0)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) {a b c : Fin Nc}
    (hfabc : fabc a b c ≠ fabc a c b) (ψ : polyGaussCore (d := 3 * Nc)) :
    2 * ymMomContGap g fabc a b c * ‖(ψ : L2d (3 * Nc))‖ ^ 2 ≤
      ∑ i, ‖ymK0Factor (ymK0Model Nc g fabc) i ψ‖ ^ 2 := by
  have hgap := ymK0_inner_gap Nc hg fabc hfabc ψ
  have hpair := ymK0Inner_pair (ymK0Model Nc g fabc) ψ ψ
  have hre : quadForm (ymK0Model Nc g fabc).innerHam ψ =
      (1 / 2 : ℝ) * ∑ i, ‖ymK0Factor (ymK0Model Nc g fabc) i ψ‖ ^ 2 := by
    unfold quadForm
    rw [hpair, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
      Complex.re_ofReal_mul, Complex.re_sum]
    refine congrArg ((1 / 2 : ℝ) * ·) ?_
    refine Finset.sum_congr rfl fun i _ => ?_
    exact inner_self_eq_norm_sq (𝕜 := ℂ) _
  rw [hre] at hgap
  linarith

/-- **Unconditional `k = 0` outer bosonic Fock gap above `Ω_out`** on
`L²(ℝ^{3 Nc}_A)`. -/
theorem ymK0_outer_gap (Nc : ℕ) {g : ℝ} (hg : g ≠ 0)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) {a b c : Fin Nc}
    (hfabc : fabc a b c ≠ fabc a c b)
    (x : FockStatistics.hbosonicFockDom (L2dSpace (3 * Nc)) polyGaussCore)
    (hx0 : (x : FockStatistics.hbosonicFock (L2dSpace (3 * Nc))) 0 = 0) :
    ymMomContGap g fabc a b c *
        ‖(x : FockStatistics.hbosonicFock (L2dSpace (3 * Nc)))‖ ^ 2 ≤
      quadForm (ymK0Model Nc g fabc).outerHam x :=
  Model.outer_gap_of_sector_gap (ymK0Model Nc g fabc)
    (ymMomContGap_pos hg hfabc).le
    (Model.sector_gap (ymK0Model Nc g fabc)
      (ymK0_factor_norm Nc hg fabc hfabc)) x hx0

/-- **Unconditional `k = 0` outer form bound off the vacuum sector**. -/
theorem ymK0_outer_gap_sub (Nc : ℕ) {g : ℝ} (hg : g ≠ 0)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) {a b c : Fin Nc}
    (hfabc : fabc a b c ≠ fabc a c b)
    (x : FockStatistics.hbosonicFockDom (L2dSpace (3 * Nc)) polyGaussCore) :
    ymMomContGap g fabc a b c *
        (‖(x : FockStatistics.hbosonicFock (L2dSpace (3 * Nc)))‖ ^ 2 -
          ‖(x : FockStatistics.hbosonicFock (L2dSpace (3 * Nc))) 0‖ ^ 2) ≤
      quadForm (ymK0Model Nc g fabc).outerHam x :=
  Model.outer_gap_of_sector_gap_sub (ymK0Model Nc g fabc)
    (ymMomContGap_pos hg hfabc).le
    (Model.sector_gap (ymK0Model Nc g fabc)
      (ymK0_factor_norm Nc hg fabc hfabc)) x

/-- **Arbitrary-`SU(N)` `k = 0` outer nested-Fock gap above `Ω_out`** (`N ≥ 2`, `g ≠ 0`). -/
theorem suN_ymK0_outer_gap (N : ℕ) (hN : 2 ≤ N) {g : ℝ} (hg : g ≠ 0) :
    let G := suNGaugeAlgebra N hN
    ∃ a b c : Fin (N ^ 2 - 1),
      0 < ymMomContGap g G.f a b c ∧
      ∀ x : FockStatistics.hbosonicFockDom (L2dSpace (3 * (N ^ 2 - 1))) polyGaussCore,
        (x : FockStatistics.hbosonicFock (L2dSpace (3 * (N ^ 2 - 1)))) 0 = 0 →
        ymMomContGap g G.f a b c *
            ‖(x : FockStatistics.hbosonicFock (L2dSpace (3 * (N ^ 2 - 1))))‖ ^ 2 ≤
          quadForm (ymK0Model (N ^ 2 - 1) g G.f).outerHam x := by
  dsimp only
  let G := suNGaugeAlgebra N hN
  obtain ⟨a, b, c, hne⟩ := suNFabc_nonabelian N hN
  have hne' : G.f a b c ≠ G.f a c b := hne
  exact ⟨a, b, c, ymMomContGap_pos hg hne',
    fun x hx0 => ymK0_outer_gap (N ^ 2 - 1) hg G.f hne' x hx0⟩

private theorem ymK0_floor_on_closure {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] {D : Submodule ℂ F} (T : D →ₗ[ℂ] F) (hd : Dense (D : Set F))
    (hs : SymmetricOn D T) (m : ℝ)
    (hm : ∀ ψ : D, m * ‖(ψ : F)‖ ^ 2 ≤ (inner ℂ (ψ : F) (T ψ)).re) (x : clDom T) :
    m * ‖(x : F)‖ ^ 2 ≤ (inner ℂ (x : F) (clExt T hd hs x)).re := by
  let S : Set (F × F) := {p | m * ‖p.1‖ ^ 2 ≤ (inner ℂ p.1 p.2).re}
  have hl : Continuous (fun p : F × F => m * ‖p.1‖ ^ 2) :=
    continuous_const.mul (continuous_fst.norm.pow 2)
  have hr : Continuous (fun p : F × F => (inner ℂ p.1 p.2).re) :=
    Complex.continuous_re.comp (continuous_fst.inner continuous_snd)
  have hclosed : IsClosed S := isClosed_le hl hr
  have hsub : (opGraph T : Set _) ⊆ S := by
    rintro _ ⟨ψ, rfl⟩
    exact hm ψ
  have hgraph : ((x : F), clFun T x) ∈ closure (opGraph T : Set _) := clFun_spec T x
  exact (closure_minimal hsub hclosed) hgraph

/-- **The continuous-momentum form gap passes to the closed `k = 0` operator domain.** -/
theorem ymK0_closure_floor (Nc : ℕ) {g : ℝ} (hg : g ≠ 0)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) {a b c : Fin Nc}
    (hfabc : fabc a b c ≠ fabc a c b)
    (x : clDom (ymK0Model Nc g fabc).innerHam) :
    ymMomContGap g fabc a b c * ‖(x : L2d (3 * Nc))‖ ^ 2 ≤
      quadForm (clExt (ymK0Model Nc g fabc).innerHam polyGaussCore_dense
        (ymK0Model Nc g fabc).symmetric) x :=
  ymK0_floor_on_closure (ymK0Model Nc g fabc).innerHam polyGaussCore_dense
    (ymK0Model Nc g fabc).symmetric (ymMomContGap g fabc a b c)
    (fun ψ => by simpa [quadForm] using ymK0_inner_gap Nc hg fabc hfabc ψ) x

/-- **Closed-domain `k = 0` floor for arbitrary `SU(N)`** (`N ≥ 2`, `g ≠ 0`). -/
theorem suN_ymK0_closure_floor (N : ℕ) (hN : 2 ≤ N) {g : ℝ} (hg : g ≠ 0) :
    let G := suNGaugeAlgebra N hN
    ∃ a b c : Fin (N ^ 2 - 1),
      0 < ymMomContGap g G.f a b c ∧
      ∀ x : clDom (ymK0Model (N ^ 2 - 1) g G.f).innerHam,
        ymMomContGap g G.f a b c * ‖(x : L2d (3 * (N ^ 2 - 1)))‖ ^ 2 ≤
          quadForm (clExt (ymK0Model (N ^ 2 - 1) g G.f).innerHam polyGaussCore_dense
            (ymK0Model (N ^ 2 - 1) g G.f).symmetric) x := by
  dsimp only
  let G := suNGaugeAlgebra N hN
  obtain ⟨a, b, c, hne⟩ := suNFabc_nonabelian N hN
  have hne' : G.f a b c ≠ G.f a c b := hne
  exact ⟨a, b, c, ymMomContGap_pos hg hne',
    fun x => ymK0_closure_floor (N ^ 2 - 1) hg G.f hne' x⟩

/-! ## 5b. Closed-operator spectral consequences (`norm gap`, `no low eigenvalues`) -/

set_option maxHeartbeats 800000 in
-- Unfolding `ymK0Model` inside the `clExt` norm estimate uses extra heartbeats.
/-- **The `k = 0` closure floor in norm form**: the closed operator satisfies
`μ ‖x‖ ≤ ‖A x‖` on its whole domain. -/
theorem ymK0_closure_norm_gap (Nc : ℕ) {g : ℝ} (hg : g ≠ 0)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) {a b c : Fin Nc}
    (hfabc : fabc a b c ≠ fabc a c b)
    (x : clDom (ymK0Model Nc g fabc).innerHam) :
    ymMomContGap g fabc a b c * ‖(x : L2d (3 * Nc))‖ ≤
      ‖clExt (ymK0Model Nc g fabc).innerHam polyGaussCore_dense
        (ymK0Model Nc g fabc).symmetric x‖ := by
  have hbound : ymMomContGap g fabc a b c * ‖(x : L2d (3 * Nc))‖ ^ 2 ≤
      ‖(x : L2d (3 * Nc))‖ * ‖clExt (ymK0Model Nc g fabc).innerHam polyGaussCore_dense
        (ymK0Model Nc g fabc).symmetric x‖ := by
    refine le_trans (ymK0_closure_floor Nc hg fabc hfabc x) ?_
    calc quadForm (clExt (ymK0Model Nc g fabc).innerHam polyGaussCore_dense
          (ymK0Model Nc g fabc).symmetric) x
        = ((inner ℂ (x : L2d (3 * Nc))
            (clExt (ymK0Model Nc g fabc).innerHam polyGaussCore_dense
              (ymK0Model Nc g fabc).symmetric x)).re : ℝ) := rfl
      _ ≤ ‖inner ℂ (x : L2d (3 * Nc))
            (clExt (ymK0Model Nc g fabc).innerHam polyGaussCore_dense
              (ymK0Model Nc g fabc).symmetric x)‖ := Complex.re_le_norm _
      _ ≤ ‖(x : L2d (3 * Nc))‖ * ‖clExt (ymK0Model Nc g fabc).innerHam polyGaussCore_dense
            (ymK0Model Nc g fabc).symmetric x‖ := norm_inner_le_norm _ _
  rcases eq_or_lt_of_le (norm_nonneg (x : L2d (3 * Nc))) with hzero | hpos
  · rw [← hzero]
    simp
  · have h2 : ymMomContGap g fabc a b c * ‖(x : L2d (3 * Nc))‖ ^ 2 =
        ‖(x : L2d (3 * Nc))‖ * (ymMomContGap g fabc a b c * ‖(x : L2d (3 * Nc))‖) := by
      ring
    rw [h2] at hbound
    exact le_of_mul_le_mul_left hbound hpos

/-- **The closed `k = 0` operator has no zero-energy state.** -/
theorem ymK0_clExt_eq_zero_iff (Nc : ℕ) {g : ℝ} (hg : g ≠ 0)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) {a b c : Fin Nc}
    (hfabc : fabc a b c ≠ fabc a c b)
    (x : clDom (ymK0Model Nc g fabc).innerHam) :
    clExt (ymK0Model Nc g fabc).innerHam polyGaussCore_dense
        (ymK0Model Nc g fabc).symmetric x = 0 ↔ x = 0 := by
  constructor
  · intro hx
    have hgap := ymK0_closure_norm_gap Nc hg fabc hfabc x
    rw [hx, norm_zero] at hgap
    have hnorm : ‖(x : L2d (3 * Nc))‖ = 0 := by
      by_contra hne
      have hpos : 0 < ‖(x : L2d (3 * Nc))‖ :=
        lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)
      have : 0 < ymMomContGap g fabc a b c * ‖(x : L2d (3 * Nc))‖ :=
        mul_pos (ymMomContGap_pos hg hfabc) hpos
      linarith
    exact Subtype.ext (norm_eq_zero.mp hnorm)
  · intro hx
    rw [hx, map_zero]

/-- **No `k = 0` eigenvalues below the gap.** -/
theorem ymK0_no_low_eigenvalues (Nc : ℕ) {g : ℝ} (hg : g ≠ 0)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) {a b c : Fin Nc}
    (hfabc : fabc a b c ≠ fabc a c b)
    (x : clDom (ymK0Model Nc g fabc).innerHam) (z : ℂ)
    (hz : ‖z‖ < ymMomContGap g fabc a b c)
    (hx : clExt (ymK0Model Nc g fabc).innerHam polyGaussCore_dense
        (ymK0Model Nc g fabc).symmetric x = z • (x : L2d (3 * Nc))) :
    x = 0 := by
  have hgap := ymK0_closure_norm_gap Nc hg fabc hfabc x
  rw [hx, norm_smul] at hgap
  by_contra hne
  have hpos : 0 < ‖(x : L2d (3 * Nc))‖ :=
    lt_of_le_of_ne (norm_nonneg _) (Ne.symm fun hzero =>
      hne (Subtype.ext (norm_eq_zero.mp hzero)))
  have hle : ymMomContGap g fabc a b c * ‖(x : L2d (3 * Nc))‖ ≤
      ‖z‖ * ‖(x : L2d (3 * Nc))‖ := hgap
  have : ymMomContGap g fabc a b c ≤ ‖z‖ := le_of_mul_le_mul_right hle hpos
  linarith

/-- **Arbitrary-`SU(N)` closed-domain norm gap** (`N ≥ 2`, `g ≠ 0`). -/
theorem suN_ymK0_closure_norm_gap (N : ℕ) (hN : 2 ≤ N) {g : ℝ} (hg : g ≠ 0) :
    let G := suNGaugeAlgebra N hN
    ∃ a b c : Fin (N ^ 2 - 1),
      0 < ymMomContGap g G.f a b c ∧
      ∀ x : clDom (ymK0Model (N ^ 2 - 1) g G.f).innerHam,
        ymMomContGap g G.f a b c * ‖(x : L2d (3 * (N ^ 2 - 1)))‖ ≤
          ‖clExt (ymK0Model (N ^ 2 - 1) g G.f).innerHam polyGaussCore_dense
            (ymK0Model (N ^ 2 - 1) g G.f).symmetric x‖ := by
  dsimp only
  let G := suNGaugeAlgebra N hN
  obtain ⟨a, b, c, hne⟩ := suNFabc_nonabelian N hN
  have hne' : G.f a b c ≠ G.f a c b := hne
  exact ⟨a, b, c, ymMomContGap_pos hg hne',
    fun x => ymK0_closure_norm_gap (N ^ 2 - 1) hg G.f hne' x⟩

set_option maxHeartbeats 800000 in
-- Instantiating `suNGaugeAlgebra` inside the low-eigenvalue statement uses extra heartbeats.
/-- **Arbitrary-`SU(N)` exclusion of low eigenvalues of the closed `k = 0` operator.** -/
theorem suN_ymK0_no_low_eigenvalues (N : ℕ) (hN : 2 ≤ N) {g : ℝ} (hg : g ≠ 0) :
    let G := suNGaugeAlgebra N hN
    ∃ a b c : Fin (N ^ 2 - 1),
      0 < ymMomContGap g G.f a b c ∧
      ∀ (x : clDom (ymK0Model (N ^ 2 - 1) g G.f).innerHam) (z : ℂ),
        ‖z‖ < ymMomContGap g G.f a b c →
        clExt (ymK0Model (N ^ 2 - 1) g G.f).innerHam polyGaussCore_dense
            (ymK0Model (N ^ 2 - 1) g G.f).symmetric x = z • (x : L2d (3 * (N ^ 2 - 1))) →
          x = 0 := by
  dsimp only
  let G := suNGaugeAlgebra N hN
  obtain ⟨a, b, c, hne⟩ := suNFabc_nonabelian N hN
  have hne' : G.f a b c ≠ G.f a c b := hne
  exact ⟨a, b, c, ymMomContGap_pos hg hne',
    fun x z hz hx => ymK0_no_low_eigenvalues (N ^ 2 - 1) hg G.f hne' x z hz hx⟩

/-! ## 5c. Friedrichs self-adjoint realization of the `k = 0` core -/

/-- Positive symmetric operator of `ymK0Model Nc g fabc` on `L²(ℝ^{3 Nc}_A)`. -/
def ymK0PosSymOp (Nc : ℕ) (g : ℝ) (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) :
    PosSymOp (L2d (3 * Nc)) where
  dom := polyGaussCore (d := 3 * Nc)
  op := (ymK0Model Nc g fabc).innerHam
  sym := ymK0_inner_symmetric Nc g fabc
  pos := ymK0_inner_nonneg Nc g fabc

/-- The Gauss–polynomial core is dense for the `k = 0` positive operator. -/
theorem ymK0PosSymOp_dense (Nc : ℕ) (g : ℝ) (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) :
    Dense ((ymK0PosSymOp Nc g fabc).dom : Set (L2d (3 * Nc))) := by
  simpa [ymK0PosSymOp] using polyGaussCore_dense (d := 3 * Nc)

/-- The bundled Friedrichs self-adjoint realization of `ymK0Model Nc g fabc`. -/
def ymK0InnerFriedrichsUSA (Nc : ℕ) (g : ℝ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) :
    UnboundedSelfAdjoint (L2d (3 * Nc)) :=
  friedrichsUSA (Hs := L2dSpace (3 * Nc)) (ymK0PosSymOp Nc g fabc)
    (ymK0PosSymOp_dense Nc g fabc)

private lemma ymK0PosSymOp_inner_gap (Nc : ℕ) {g : ℝ} (hg : g ≠ 0)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) {a b c : Fin Nc}
    (hfabc : fabc a b c ≠ fabc a c b) (x : (ymK0PosSymOp Nc g fabc).dom) :
    ymMomContGap g fabc a b c * ‖(x : L2d (3 * Nc))‖ ^ 2 ≤
      quadForm (ymK0PosSymOp Nc g fabc).op x := by
  have h := ymK0_inner_gap Nc hg fabc hfabc x
  simpa [ymK0PosSymOp] using h

/-- **The `k = 0` form-completion norm bound** from the inner gap. -/
theorem ymK0_formSpace_norm_bound (Nc : ℕ) {g : ℝ} (hg : g ≠ 0)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) {a b c : Fin Nc}
    (hfabc : fabc a b c ≠ fabc a c b)
    (k : FormSpace (ymK0PosSymOp Nc g fabc)) :
    (1 + ymMomContGap g fabc a b c) *
        ‖formExt (ymK0PosSymOp Nc g fabc) k‖ ^ 2 ≤ ‖k‖ ^ 2 :=
  formSpace_norm_bound (ymK0PosSymOp Nc g fabc)
    (ymK0PosSymOp_inner_gap Nc hg fabc hfabc) k

set_option maxHeartbeats 800000 in
-- Unfolding the bundled Friedrichs extension inside `form_gap` uses extra heartbeats.
/-- **The Friedrichs realization of the `k = 0` core inherits the inner gap.** -/
theorem ymK0_friedrichs_form_gap (Nc : ℕ) {g : ℝ} (hg : g ≠ 0)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) {a b c : Fin Nc}
    (hfabc : fabc a b c ≠ fabc a c b) :
    ∀ y : (ymK0InnerFriedrichsUSA Nc g fabc).domain,
      ymMomContGap g fabc a b c * ‖(y : L2d (3 * Nc))‖ ^ 2 ≤
        quadForm (ymK0InnerFriedrichsUSA Nc g fabc).op y := by
  intro y
  have hgap' : ∀ x : (ymK0PosSymOp Nc g fabc).dom,
      ymMomContGap g fabc a b c * ‖(x : L2d (3 * Nc))‖ ^ 2 ≤
        quadForm (ymK0PosSymOp Nc g fabc).op x :=
    ymK0PosSymOp_inner_gap Nc hg fabc hfabc
  have hinj : Function.Injective
      (friedrichsResolvent (ymK0PosSymOp Nc g fabc) :
        (L2d (3 * Nc)) →ₗ[ℂ] (L2d (3 * Nc))) :=
    friedrichsResolvent_injective (ymK0PosSymOp Nc g fabc)
      (ymK0PosSymOp_dense Nc g fabc)
  have hy : (y : L2d (3 * Nc)) ∈ LinearMap.range
      (friedrichsResolvent (ymK0PosSymOp Nc g fabc) :
        (L2d (3 * Nc)) →ₗ[ℂ] (L2d (3 * Nc))) := by
    simpa only [ymK0InnerFriedrichsUSA, friedrichsUSA_domain,
      friedrichsDomain] using y.2
  have hbound := friedrichs_quadForm_lower_bound (ymK0PosSymOp Nc g fabc) hinj hgap'
    ⟨(y : L2d (3 * Nc)), hy⟩
  simpa only [ymK0InnerFriedrichsUSA, friedrichsUSA_op, friedrichsUSA_domain,
    friedrichsOp, ymK0PosSymOp] using hbound

private theorem coercive_of_form_gap {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] {dom : Submodule ℂ F} (op : dom →ₗ[ℂ] F) {mu lam : ℝ}
    (hfloor : ∀ y : dom, mu * ‖(y : F)‖ ^ 2 ≤ quadForm op y)
    (hlam : lam < mu) :
    ∀ y : dom, (mu - lam) * ‖(y : F)‖ ≤ ‖op y - (lam : ℂ) • (y : F)‖ := by
  intro y
  have hpos : 0 < mu - lam := sub_pos.mpr hlam
  have hfloor' := hfloor y
  have hquad : quadForm op y = (⟪(y : F), op y⟫_ℂ).re := rfl
  rw [hquad] at hfloor'
  have hre_sub : (mu - lam) * ‖(y : F)‖ ^ 2 ≤
      (⟪(y : F), op y - (lam : ℂ) • (y : F)⟫_ℂ).re := by
    rw [inner_sub_right, inner_smul_right, Complex.sub_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      show (⟪(y : F), (y : F)⟫_ℂ).re =
        ‖(y : F)‖ ^ 2 from inner_self_eq_norm_sq (𝕜 := ℂ) _]
    linarith
  have hcs : (⟪(y : F), op y - (lam : ℂ) • (y : F)⟫_ℂ).re ≤
      ‖(y : F)‖ * ‖op y - (lam : ℂ) • (y : F)‖ :=
    (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
  by_cases hy0 : ‖(y : F)‖ = 0
  · simp [hy0]
  · have hypos : 0 < ‖(y : F)‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hy0)
    nlinarith

set_option maxHeartbeats 800000 in
-- Unfolding the bundled Friedrichs extension inside `coercive` uses extra heartbeats.
/-- **Coercivity of the `k = 0` Friedrichs realization** below the form gap. -/
theorem ymK0_friedrichs_coercive (Nc : ℕ) {g : ℝ} (hg : g ≠ 0)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) {a b c : Fin Nc}
    (hfabc : fabc a b c ≠ fabc a c b) {lam : ℝ}
    (hlam : lam < ymMomContGap g fabc a b c) :
    ∀ y : (ymK0InnerFriedrichsUSA Nc g fabc).domain,
      (ymMomContGap g fabc a b c - lam) * ‖(y : L2d (3 * Nc))‖ ≤
        ‖(ymK0InnerFriedrichsUSA Nc g fabc).op y -
          (lam : ℂ) • (y : L2d (3 * Nc))‖ :=
  coercive_of_form_gap (ymK0InnerFriedrichsUSA Nc g fabc).op
    (ymK0_friedrichs_form_gap Nc hg fabc hfabc) hlam

set_option maxHeartbeats 800000 in
-- Instantiating `suNGaugeAlgebra` inside the Friedrichs gap statement uses extra heartbeats.
/-- **Arbitrary-`SU(N)` Friedrichs realization gap** (`N ≥ 2`, `g ≠ 0`). -/
theorem suN_ymK0_friedrichs_form_gap (N : ℕ) (hN : 2 ≤ N) {g : ℝ} (hg : g ≠ 0) :
    let G := suNGaugeAlgebra N hN
    ∃ a b c : Fin (N ^ 2 - 1),
      0 < ymMomContGap g G.f a b c ∧
      ∀ y : (ymK0InnerFriedrichsUSA (N ^ 2 - 1) g G.f).domain,
        ymMomContGap g G.f a b c * ‖(y : L2d (3 * (N ^ 2 - 1)))‖ ^ 2 ≤
          quadForm (ymK0InnerFriedrichsUSA (N ^ 2 - 1) g G.f).op y := by
  dsimp only
  let G := suNGaugeAlgebra N hN
  obtain ⟨a, b, c, hne⟩ := suNFabc_nonabelian N hN
  have hne' : G.f a b c ≠ G.f a c b := hne
  exact ⟨a, b, c, ymMomContGap_pos hg hne',
    fun y => ymK0_friedrichs_form_gap (N ^ 2 - 1) hg G.f hne' y⟩

set_option maxHeartbeats 800000 in
-- Instantiating `suNGaugeAlgebra` inside the Friedrichs coercivity uses extra heartbeats.
/-- **Arbitrary-`SU(N)` coercivity of the `k = 0` Friedrichs realization.** -/
theorem suN_ymK0_friedrichs_coercive (N : ℕ) (hN : 2 ≤ N) {g : ℝ} (hg : g ≠ 0) :
    let G := suNGaugeAlgebra N hN
    ∃ a b c : Fin (N ^ 2 - 1),
      0 < ymMomContGap g G.f a b c ∧
      ∀ lam : ℝ, lam < ymMomContGap g G.f a b c →
        ∀ y : (ymK0InnerFriedrichsUSA (N ^ 2 - 1) g G.f).domain,
          (ymMomContGap g G.f a b c - lam) * ‖(y : L2d (3 * (N ^ 2 - 1)))‖ ≤
            ‖(ymK0InnerFriedrichsUSA (N ^ 2 - 1) g G.f).op y -
              (lam : ℂ) • (y : L2d (3 * (N ^ 2 - 1)))‖ := by
  dsimp only
  let G := suNGaugeAlgebra N hN
  obtain ⟨a, b, c, hne⟩ := suNFabc_nonabelian N hN
  have hne' : G.f a b c ≠ G.f a c b := hne
  exact ⟨a, b, c, ymMomContGap_pos hg hne',
    fun lam hlam y => ymK0_friedrichs_coercive (N ^ 2 - 1) hg G.f hne' hlam y⟩

/-! ## 5d. Compact-resolvent interface for Step 3b -/

/-- The Riesz map `F → FormSpace P` as a continuous linear map. -/
noncomputable def formRieszCLM {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] [CompleteSpace F] (P : PosSymOp F) :
    F →L[ℂ] FormSpace P :=
  LinearMap.mkContinuous
    { toFun := formRiesz P
      map_add' := formRiesz_add P
      map_smul' := formRiesz_smul P } 1
    (fun u => by simpa using norm_formRiesz_le P u)

/-- The Friedrichs resolvent factors through the form-space embedding. -/
theorem friedrichsResolvent_eq_formExt_comp_formRiesz {F : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (P : PosSymOp F) :
    friedrichsResolvent P = (formExt P).comp (formRieszCLM P) := by
  ext u
  simp [friedrichsResolvent_apply, formRieszCLM]

/-- **Compact form-space embedding implies compact Friedrichs resolvent.** -/
theorem isCompactOperator_friedrichsResolvent_of_formExt {F : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (P : PosSymOp F) (hcompact : IsCompactOperator (formExt P)) :
    IsCompactOperator (friedrichsResolvent P) := by
  rw [friedrichsResolvent_eq_formExt_comp_formRiesz P]
  exact hcompact.comp_clm (formRieszCLM P)

/-- The Galerkin-projected form embedding at truncation level `m`. -/
noncomputable def galerkinFormExt {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] [CompleteSpace F] (P : PosSymOp F)
    (b : HilbertBasis ℕ ℂ F) (m : ℕ) : FormSpace P →L[ℂ] F :=
  ((galerkinSpan b m).starProjection : F →L[ℂ] F).comp (formExt P)

/-- The Galerkin-projected form embedding has range in the finite-dimensional
Galerkin span. -/
theorem galerkinFormExt_range_le {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] [CompleteSpace F] (P : PosSymOp F)
    (b : HilbertBasis ℕ ℂ F) (m : ℕ) :
    LinearMap.range (galerkinFormExt P b m).toLinearMap ≤ galerkinSpan b m := by
  rintro _ ⟨v, rfl⟩
  exact (galerkinSpan b m).starProjection_apply_mem (formExt P v)

/-- A continuous linear map with finite-dimensional range is compact. -/
private theorem isCompactOperator_of_finiteDimensional_range' {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    (T : E →L[ℂ] F) (hfin : FiniteDimensional ℂ (LinearMap.range T.toLinearMap)) :
    IsCompactOperator T := by
  set p := LinearMap.range T.toLinearMap with hp
  haveI : FiniteDimensional ℂ p := hfin
  haveI : ProperSpace p := FiniteDimensional.proper ℂ p
  refine (isCompactOperator_iff_image_closedBall_subset_compact (T : E →ₗ[ℂ] F)
    zero_lt_one).2 ?_
  refine ⟨((↑) : p → F) '' Metric.closedBall (0 : p) ‖T‖,
    (isCompact_closedBall (0 : p) ‖T‖).image continuous_subtype_val, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right] at hx
  refine ⟨⟨T x, (LinearMap.mem_range).2 ⟨x, rfl⟩⟩, ?_, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  exact (T.le_opNorm x).trans (mul_le_of_le_one_right (norm_nonneg T) hx)

/-- Each Galerkin-projected form embedding is a compact operator. -/
theorem isCompactOperator_galerkinFormExt {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] [CompleteSpace F] (P : PosSymOp F)
    (b : HilbertBasis ℕ ℂ F) (m : ℕ) :
    IsCompactOperator (galerkinFormExt P b m) :=
  isCompactOperator_of_finiteDimensional_range' (galerkinFormExt P b m)
    (Submodule.finiteDimensional_of_le (galerkinFormExt_range_le P b m))

/-- **Galerkin-tail criterion for compactness of the form embedding.** -/
theorem isCompactOperator_formExt_of_tail_tendsto {F : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (P : PosSymOp F) (b : HilbertBasis ℕ ℂ F)
    (htail : Tendsto (fun m : ℕ => formExt P - galerkinFormExt P b m)
      atTop (nhds 0)) :
    IsCompactOperator (formExt P) := by
  have hlim : Tendsto (fun m : ℕ => galerkinFormExt P b m) atTop (nhds (formExt P)) := by
    have h1 : Tendsto (fun m : ℕ => formExt P - (formExt P - galerkinFormExt P b m))
        atTop (nhds (formExt P - 0)) :=
      (tendsto_const_nhds.sub htail)
    simpa [sub_sub_cancel_left] using h1
  exact isCompactOperator_of_tendsto hlim
    (Filter.Eventually.of_forall fun m => isCompactOperator_galerkinFormExt P b m)

/-- **Step 3b Rellich compactness input**: compact embedding of the `k = 0` form
space into `L²(ℝ^{3 Nc}_A)`. -/
def ymK0CompactFormEmbedding (Nc : ℕ) (g : ℝ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) : Prop :=
  IsCompactOperator (formExt (ymK0PosSymOp Nc g fabc))

/-- **The Galerkin-tail criterion gives the Step 3b compact embedding input.** -/
theorem ymK0_compactFormEmbedding_of_tail_tendsto (Nc : ℕ) (g : ℝ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) (b : HilbertBasis ℕ ℂ (L2d (3 * Nc)))
    (htail : Tendsto (fun m : ℕ => formExt (ymK0PosSymOp Nc g fabc) -
      galerkinFormExt (ymK0PosSymOp Nc g fabc) b m) atTop (nhds 0)) :
    ymK0CompactFormEmbedding Nc g fabc :=
  isCompactOperator_formExt_of_tail_tendsto (ymK0PosSymOp Nc g fabc) b htail

/-- **Step 3b compact-resolvent transfer**: the `k = 0` Friedrichs resolvent is
compact whenever the form embedding is compact. -/
theorem ymK0_compact_resolvent_of_compact_formExt (Nc : ℕ) (g : ℝ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ)
    (hcompact : ymK0CompactFormEmbedding Nc g fabc) :
    IsCompactOperator (friedrichsResolvent (ymK0PosSymOp Nc g fabc)) :=
  isCompactOperator_friedrichsResolvent_of_formExt (ymK0PosSymOp Nc g fabc) hcompact

/-- **The Galerkin-tail criterion directly gives compactness of the `k = 0`
Friedrichs resolvent.** -/
theorem ymK0_compact_resolvent_of_tail_tendsto (Nc : ℕ) (g : ℝ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) (b : HilbertBasis ℕ ℂ (L2d (3 * Nc)))
    (htail : Tendsto (fun m : ℕ => formExt (ymK0PosSymOp Nc g fabc) -
      galerkinFormExt (ymK0PosSymOp Nc g fabc) b m) atTop (nhds 0)) :
    IsCompactOperator (friedrichsResolvent (ymK0PosSymOp Nc g fabc)) :=
  ymK0_compact_resolvent_of_compact_formExt Nc g fabc
    (ymK0_compactFormEmbedding_of_tail_tendsto Nc g fabc b htail)

/-- **The Step 3b Galerkin-tail criterion is equivalent to compactness of the form
embedding.** For every Hilbert basis `b`, the tail
`formExt - galerkinFormExt b m` vanishes in operator norm if and only if the
`k = 0` form embedding is compact. -/
theorem ymK0_compactFormEmbedding_iff_tail_tendsto (Nc : ℕ) (g : ℝ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) (b : HilbertBasis ℕ ℂ (L2d (3 * Nc))) :
    ymK0CompactFormEmbedding Nc g fabc ↔
      Tendsto (fun m : ℕ => formExt (ymK0PosSymOp Nc g fabc) -
        galerkinFormExt (ymK0PosSymOp Nc g fabc) b m) atTop (nhds 0) := by
  constructor
  · intro hcompact
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h := isCompactOperator_tendsto_norm_sub_starProjection_comp
      b (formExt (ymK0PosSymOp Nc g fabc)) hcompact
    simpa only [galerkinFormExt] using h
  · exact ymK0_compactFormEmbedding_of_tail_tendsto Nc g fabc b

set_option maxHeartbeats 1000000 in
-- the CFC square-root estimate and the compactness subsequence need extra elaboration budget
/-- **A compact positive self-adjoint operator attains its norm at an eigenvector.**
If `T` is bounded, self-adjoint, positive, and compact on a nontrivial complex Hilbert
space, then there is a unit vector `u` with `T u = ‖T‖ • u`. -/
theorem exists_unit_eigenvector_of_isCompactOperator_pos {F : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F] [Nontrivial F]
    (T : F →L[ℂ] F) (hT : IsSelfAdjoint T)
    (hpos : ∀ x : F, 0 ≤ (inner ℂ x (T x)).re)
    (hcompact : IsCompactOperator T) :
    ∃ u : F, ‖u‖ = 1 ∧ T u = ((‖T‖ : ℝ) : ℂ) • u := by
  have hTpos : T.IsPositive := by
    rw [ContinuousLinearMap.isPositive_def']
    refine ⟨hT, fun x => ?_⟩
    rw [ContinuousLinearMap.reApplyInnerSelf_apply]
    have hxy : (inner ℂ (T x) x) = inner ℂ x (T x) := by
      simpa using (hT.isSymmetric : (T : F →ₗ[ℂ] F).IsSymmetric).apply_clm x x
    rw [hxy]
    exact hpos x
  have hTnn : (0 : F →L[ℂ] F) ≤ T :=
    (ContinuousLinearMap.nonneg_iff_isPositive T).2 hTpos
  set S : F →L[ℂ] F := CFC.sqrt T with hSdef
  have hSsa : IsSelfAdjoint S :=
    (ContinuousLinearMap.nonneg_iff_isPositive S).1 (CFC.sqrt_nonneg T) |>.isSelfAdjoint
  have hSsq : S * S = T := CFC.sqrt_mul_sqrt_self T hTnn
  have hSnorm_sq : ‖S‖ ^ 2 = ‖T‖ := by
    have h := CStarRing.norm_star_mul_self (x := S)
    rw [hSsa.star_eq, hSsq] at h
    rw [h, sq]
  let Q : F → ℝ := fun x => (inner ℂ x (T x)).re
  have hQ_innerS : ∀ x : F, Q x = ‖S x‖ ^ 2 := by
    intro x
    have h1 : ‖S x‖ ^ 2 = (inner ℂ (S x) (S x)).re := by
      simpa using (inner_self_eq_norm_sq (𝕜 := ℂ) (S x)).symm
    have h2 : (inner ℂ (S x) (S x) : ℂ) = inner ℂ x (T x) := by
      calc inner ℂ (S x) (S x) = inner ℂ x (S.adjoint (S x)) := by
            rw [ContinuousLinearMap.adjoint_inner_right]
        _ = inner ℂ x (S (S x)) := by rw [hSsa.adjoint_eq]
        _ = inner ℂ x (T x) := by
            have := congrArg (fun A : F →L[ℂ] F => A x) hSsq
            simpa only [ContinuousLinearMap.mul_apply] using congrArg (inner ℂ x) this
    change (inner ℂ x (T x)).re = ‖S x‖ ^ 2
    rw [← h2, h1]
  have hineq : ∀ x : F, ‖T x‖ ^ 2 ≤ ‖T‖ * Q x := by
    intro x
    have hTx : T x = S (S x) := by
      have := congrArg (fun A : F →L[ℂ] F => A x) hSsq
      simpa only [ContinuousLinearMap.mul_apply] using this.symm
    have hle : ‖S (S x)‖ ≤ ‖S‖ * ‖S x‖ := S.le_opNorm (S x)
    have hsq : ‖S (S x)‖ ^ 2 ≤ ‖S‖ ^ 2 * ‖S x‖ ^ 2 := by
      nlinarith [norm_nonneg (S (S x)), norm_nonneg (S x), norm_nonneg S]
    calc ‖T x‖ ^ 2 = ‖S (S x)‖ ^ 2 := by rw [hTx]
      _ ≤ ‖S‖ ^ 2 * ‖S x‖ ^ 2 := hsq
      _ = ‖T‖ * Q x := by rw [hSnorm_sq, hQ_innerS]
  have hQ_le : ∀ x : F, Q x ≤ ‖T‖ * ‖x‖ ^ 2 := by
    intro x
    rw [hQ_innerS]
    have hle : ‖S x‖ ≤ ‖S‖ * ‖x‖ := S.le_opNorm x
    calc ‖S x‖ ^ 2 ≤ (‖S‖ * ‖x‖) ^ 2 := by
          nlinarith [norm_nonneg (S x), mul_nonneg (norm_nonneg S) (norm_nonneg x), hle]
      _ = ‖S‖ ^ 2 * ‖x‖ ^ 2 := by ring
      _ = ‖T‖ * ‖x‖ ^ 2 := by rw [hSnorm_sq]
  have hnorm_nonneg : 0 ≤ ‖T‖ := norm_nonneg T
  by_cases hM0 : ‖T‖ = 0
  · obtain ⟨w, hw⟩ := exists_ne (0 : F)
    have hwpos : 0 < ‖w‖ := norm_pos_iff.mpr hw
    let u : F := ((‖w‖⁻¹ : ℝ) : ℂ) • w
    have hu : ‖u‖ = 1 := by
      show ‖((‖w‖⁻¹ : ℝ) : ℂ) • w‖ = 1
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hwpos), inv_mul_cancel₀ (ne_of_gt hwpos)]
    have hTzero : T = 0 := by
      ext x
      have hx := hineq x
      rw [hM0, zero_mul] at hx
      have hnorm : ‖T x‖ = 0 := by nlinarith [norm_nonneg (T x)]
      exact norm_eq_zero.mp hnorm
    refine ⟨u, hu, ?_⟩
    simp [hTzero]
  · have hMpos : 0 < ‖T‖ := lt_of_le_of_ne hnorm_nonneg (Ne.symm hM0)
    have hSpos : 0 < ‖S‖ := by
      have hsqpos : 0 < ‖S‖ ^ 2 := by rw [hSnorm_sq]; exact hMpos
      nlinarith [norm_nonneg S]
    have hSnorm_eq : ‖S‖ = Real.sqrt ‖T‖ := by
      rw [← hSnorm_sq, Real.sqrt_sq (norm_nonneg S)]
    let r : ℕ → ℝ := fun n => ‖S‖ * (((n : ℝ) + 1) / ((n : ℝ) + 2))
    have hr_nonneg : ∀ n, 0 ≤ r n := fun n => by positivity
    have hratio_lt : ∀ n : ℕ, ((n : ℝ) + 1) / ((n : ℝ) + 2) < 1 := by
      intro n
      rw [div_lt_one (by positivity)]
      linarith
    have hr_lt : ∀ n : ℕ, r n < ‖S‖ := by
      intro n
      have h := mul_lt_mul_of_pos_left (hratio_lt n) hSpos
      simpa [r, mul_one] using h
    have hchoice : ∀ n : ℕ, ∃ y : F, ‖y‖ = 1 ∧ (r n) ^ 2 < Q y ∧ Q y ≤ ‖T‖ := by
      intro n
      obtain ⟨x, hxnorm_lt, hSx_gt⟩ := S.exists_lt_apply_of_lt_opNorm (hr_lt n)
      have hxne : x ≠ 0 := by
        intro hx0
        rw [hx0, map_zero, norm_zero] at hSx_gt
        linarith [hr_nonneg n]
      have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hxne
      have hinv_gt : 1 < ‖x‖⁻¹ := by
        have hmul : ‖x‖ * ‖x‖⁻¹ = 1 := mul_inv_cancel₀ (ne_of_gt hxpos)
        have := hxnorm_lt
        nlinarith [hxpos, this, hmul]
      let y : F := ((‖x‖⁻¹ : ℝ) : ℂ) • x
      have hy : ‖y‖ = 1 := by
        show ‖((‖x‖⁻¹ : ℝ) : ℂ) • x‖ = 1
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hxpos), inv_mul_cancel₀ (ne_of_gt hxpos)]
      have hSy : ‖S y‖ = ‖x‖⁻¹ * ‖S x‖ := by
        show ‖S (((‖x‖⁻¹ : ℝ) : ℂ) • x)‖ = ‖x‖⁻¹ * ‖S x‖
        rw [map_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hxpos)]
      refine ⟨y, hy, ?_, ?_⟩
      · rw [hQ_innerS, hSy]
        have hSx_pos : 0 < ‖S x‖ := by
          have : 0 < r n := by
            have : 0 < ((n : ℝ) + 1) / ((n : ℝ) + 2) := by positivity
            exact mul_pos hSpos this
          linarith
        have hlow : r n < ‖x‖⁻¹ * ‖S x‖ := by nlinarith
        have hsq : (r n) ^ 2 < (‖x‖⁻¹ * ‖S x‖) ^ 2 := by
          nlinarith [hr_nonneg n, norm_nonneg (S x), hxpos, hinv_gt, hlow]
        simpa using hsq
      · rw [hQ_innerS]
        have hle : ‖S y‖ ≤ ‖S‖ * ‖y‖ := S.le_opNorm y
        have hle' : ‖S y‖ ≤ ‖S‖ := by simpa [hy] using hle
        have hsq : ‖S y‖ ^ 2 ≤ ‖S‖ ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg (S y)) hle' 2
        rw [hSnorm_sq] at hsq
        exact hsq
    choose y hy_norm hy_low hy_high using hchoice
    have h_inv : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 2)) atTop (nhds 0) := by
      have h := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
      have h2 := (tendsto_add_atTop_iff_nat 1).2 h
      refine h2.congr' (Eventually.of_forall fun n => ?_)
      push_cast
      ring
    have h_ratio : Tendsto (fun n : ℕ => ((n : ℝ) + 1) / ((n : ℝ) + 2))
        atTop (nhds 1) := by
      have h2 : Tendsto (fun n : ℕ => 1 - 1 / ((n : ℝ) + 2)) atTop (nhds (1 - 0)) :=
        tendsto_const_nhds.sub h_inv
      rw [sub_zero] at h2
      refine h2.congr' (Eventually.of_forall fun n => ?_)
      field_simp
      ring
    have h_r_sq_lim : Tendsto (fun n : ℕ => (r n) ^ 2) atTop (nhds ‖T‖) := by
      have hconst : Tendsto (fun n : ℕ => ‖S‖ * (((n : ℝ) + 1) / ((n : ℝ) + 2)))
          atTop (nhds (‖S‖ * 1)) := tendsto_const_nhds.mul h_ratio
      have hsq : Tendsto (fun n : ℕ => (‖S‖ * (((n : ℝ) + 1) / ((n : ℝ) + 2))) ^ 2)
          atTop (nhds ((‖S‖ * 1) ^ 2)) := hconst.pow 2
      have hlim : (‖S‖ * 1) ^ 2 = ‖T‖ := by rw [mul_one, hSnorm_sq]
      rw [hlim] at hsq
      simpa [r] using hsq
    have hQ_lim : Tendsto (fun n : ℕ => Q (y n)) atTop (nhds ‖T‖) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le h_r_sq_lim tendsto_const_nhds
        (fun n => (hy_low n).le) (fun n => hy_high n)
    have hTyn_le : ∀ n : ℕ, ‖T (y n)‖ ≤ ‖T‖ := by
      intro n
      have hsq : ‖T (y n)‖ ^ 2 ≤ ‖T‖ * Q (y n) := hineq (y n)
      have hMQle : ‖T‖ * Q (y n) ≤ ‖T‖ * ‖T‖ :=
        mul_le_mul_of_nonneg_left (hy_high n) hnorm_nonneg
      have hsquares : ‖T (y n)‖ ^ 2 ≤ ‖T‖ ^ 2 :=
        calc ‖T (y n)‖ ^ 2 ≤ ‖T‖ * Q (y n) := hsq
          _ ≤ ‖T‖ * ‖T‖ := hMQle
          _ = ‖T‖ ^ 2 := by ring
      exact le_of_sq_le_sq hsquares hnorm_nonneg
    have hTyn_lim : Tendsto (fun n : ℕ => ‖T (y n)‖) atTop (nhds ‖T‖) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le hQ_lim tendsto_const_nhds
        (fun n => ?_) hTyn_le
      have h1 : Q (y n) ≤ ‖inner ℂ (y n) (T (y n))‖ := by
        change (inner ℂ (y n) (T (y n))).re ≤ ‖inner ℂ (y n) (T (y n))‖
        exact Complex.re_le_norm _
      have h2 : ‖inner ℂ (y n) (T (y n))‖ ≤ ‖y n‖ * ‖T (y n)‖ :=
        norm_inner_le_norm _ _
      rw [hy_norm n, one_mul] at h2
      exact h1.trans h2
    let w : ℕ → F := fun n => T (y n) - ((‖T‖ : ℝ) : ℂ) • y n
    have hw_sq : Tendsto (fun n : ℕ => ‖w n‖ ^ 2) atTop (nhds 0) := by
      have hlim : Tendsto (fun n : ℕ =>
          ‖T (y n)‖ ^ 2 - 2 * ‖T‖ * Q (y n) + ‖T‖ ^ 2) atTop
          (nhds (‖T‖ ^ 2 - 2 * ‖T‖ * ‖T‖ + ‖T‖ ^ 2)) := by
        have h1 : Tendsto (fun n : ℕ => ‖T (y n)‖ ^ 2 - 2 * ‖T‖ * Q (y n))
            atTop (nhds (‖T‖ ^ 2 - 2 * ‖T‖ * ‖T‖)) :=
          (hTyn_lim.pow 2).sub (hQ_lim.const_mul (2 * ‖T‖))
        exact h1.add tendsto_const_nhds
      have hzero : ‖T‖ ^ 2 - 2 * ‖T‖ * ‖T‖ + ‖T‖ ^ 2 = 0 := by ring
      rw [hzero] at hlim
      refine hlim.congr' (Eventually.of_forall fun n => ?_)
      change ‖T (y n)‖ ^ 2 - 2 * ‖T‖ * Q (y n) + ‖T‖ ^ 2 =
        ‖T (y n) - ((‖T‖ : ℝ) : ℂ) • y n‖ ^ 2
      rw [norm_sub_sq (𝕜 := ℂ)]
      simp only [RCLike.re_to_complex]
      have hcross : (inner ℂ (T (y n)) (((‖T‖ : ℝ) : ℂ) • y n)).re =
          ‖T‖ * Q (y n) := by
        rw [inner_smul_right]
        rw [Complex.re_ofReal_mul]
        congr 1
        have hsymm : (inner ℂ (T (y n)) (y n)).re = (inner ℂ (y n) (T (y n))).re := by
          have h := congrArg Complex.re
            (inner_conj_symm (𝕜 := ℂ) (y n) (T (y n)))
          simp only [Complex.conj_re] at h
          exact h
        exact hsymm
      rw [hcross]
      have hb : ‖((‖T‖ : ℝ) : ℂ) • y n‖ = ‖T‖ := by
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg hnorm_nonneg, hy_norm n, mul_one]
      rw [hb]
      ring
    have hw_norm : Tendsto (fun n : ℕ => ‖w n‖) atTop (nhds 0) := by
      have hsqrt : Tendsto (fun n : ℕ => Real.sqrt (‖w n‖ ^ 2)) atTop (nhds (Real.sqrt 0)) :=
        (Real.continuous_sqrt.tendsto 0).comp hw_sq
      rw [Real.sqrt_zero] at hsqrt
      refine hsqrt.congr' (Eventually.of_forall fun n => ?_)
      exact Real.sqrt_sq (norm_nonneg (w n))
    have hw_vec : Tendsto (fun n : ℕ => w n) atTop (nhds 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr hw_norm
    obtain ⟨K, hKcompact, hKT⟩ := hcompact.image_closedBall_subset_compact (1 : ℝ)
    have hy_mem : ∀ n : ℕ, T (y n) ∈ K := by
      intro n
      apply hKT
      refine ⟨y n, ?_, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right, hy_norm n]
    obtain ⟨v, -, φ, hφmono, hTsub⟩ :=
      hKcompact.tendsto_subseq (fun n : ℕ => hy_mem n)
    have hφ_atTop : Tendsto φ atTop atTop := hφmono.tendsto_atTop
    have hw_sub : Tendsto (fun n : ℕ => w (φ n)) atTop (nhds 0) :=
      hw_vec.comp hφ_atTop
    have hMs : Tendsto (fun n : ℕ => ((‖T‖ : ℝ) : ℂ) • y (φ n)) atTop (nhds v) := by
      have hsub : Tendsto (fun n : ℕ => T (y (φ n)) - w (φ n)) atTop (nhds (v - 0)) :=
        hTsub.sub hw_sub
      rw [sub_zero] at hsub
      refine hsub.congr' (Eventually.of_forall fun n => ?_)
      simp only [w, sub_sub_cancel]
    let u : F := (((‖T‖⁻¹ : ℝ)) : ℂ) • v
    have hy_sub_u : Tendsto (fun n : ℕ => y (φ n)) atTop (nhds u) := by
      have hinv := hMs.const_smul (((‖T‖⁻¹ : ℝ)) : ℂ)
      refine hinv.congr' (Eventually.of_forall fun n => ?_)
      rw [smul_smul]
      have hmul : (((‖T‖⁻¹ : ℝ)) : ℂ) * ((‖T‖ : ℝ) : ℂ) = 1 := by
        rw [← Complex.ofReal_mul, inv_mul_cancel₀ (ne_of_gt hMpos), Complex.ofReal_one]
      rw [hmul, one_smul]
    have hu_norm : ‖u‖ = 1 := by
      have hnorm := hy_sub_u.norm
      have hlimnorm : Tendsto (fun n : ℕ => ‖y (φ n)‖) atTop (nhds 1) := by
        refine tendsto_const_nhds.congr' (Eventually.of_forall fun n => ?_)
        exact (hy_norm (φ n)).symm
      exact tendsto_nhds_unique hnorm hlimnorm
    have hTu : T u = v := by
      have hTcont := (T.continuous.tendsto u).comp hy_sub_u
      exact tendsto_nhds_unique hTcont hTsub
    refine ⟨u, hu_norm, ?_⟩
    rw [hTu]
    simp only [u]
    rw [smul_smul]
    have hmul : ((‖T‖ : ℝ) : ℂ) * (((‖T‖⁻¹ : ℝ)) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, mul_inv_cancel₀ (ne_of_gt hMpos), Complex.ofReal_one]
    rw [hmul, one_smul]

/-! ## 5e. Inner spectral PVM and conditional gap projection for `k = 0` -/

/-- The Cayley transform of the `k = 0` inner Friedrichs extension. -/
noncomputable def ymK0InnerCayleyCLM (Nc : ℕ) (g : ℝ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) :
    L2d (3 * Nc) →L[ℂ] L2d (3 * Nc) :=
  cayleyCLM (ymK0InnerFriedrichsUSA Nc g fabc)

/-- The `k = 0` inner Cayley transform is normal. -/
theorem ymK0InnerCayley_isStarNormal (Nc : ℕ) (g : ℝ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) :
    IsStarNormal (ymK0InnerCayleyCLM Nc g fabc) :=
  isStarNormal_cayleyCLM _

/-- The real energy coordinate of the `k = 0` Cayley spectrum. -/
def ymK0InnerEnergy {Nc : ℕ} {g : ℝ} {fabc : Fin Nc → Fin Nc → Fin Nc → ℝ}
    (z : spectrum ℂ (ymK0InnerCayleyCLM Nc g fabc)) : ℝ :=
  (cayleyInv (z : ℂ)).re

/-- The `k = 0` inner energy coordinate is Borel. -/
theorem measurable_ymK0InnerEnergy (Nc : ℕ) (g : ℝ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) :
    Measurable (ymK0InnerEnergy (Nc := Nc) (g := g) (fabc := fabc)) := by
  unfold ymK0InnerEnergy cayleyInv
  measurability

/-- **The `k = 0` inner spectral PVM on `ℝ`.** -/
noncomputable def ymK0InnerPvm (Nc : ℕ) (g : ℝ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) :
    Pvm ℝ (L2d (3 * Nc)) :=
  (spectralPvmGeneral (ymK0InnerCayleyCLM Nc g fabc)
    (ymK0InnerCayley_isStarNormal Nc g fabc)).map
    (measurable_ymK0InnerEnergy Nc g fabc)

@[simp] theorem ymK0InnerPvm_p_apply (Nc : ℕ) (g : ℝ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) (E : Set ℝ) :
    (ymK0InnerPvm Nc g fabc).p E =
      (spectralPvmGeneral (ymK0InnerCayleyCLM Nc g fabc)
        (ymK0InnerCayley_isStarNormal Nc g fabc)).p
        (ymK0InnerEnergy (Nc := Nc) (g := g) (fabc := fabc) ⁻¹' E) := rfl

/-- The scalar measure of `ymK0InnerPvm` is the pushforward of the inner Cayley
spectral measure. -/
theorem pvmMeasure_ymK0InnerPvm (Nc : ℕ) (g : ℝ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) (ξ : L2d (3 * Nc)) :
    pvmMeasure (ymK0InnerPvm Nc g fabc) ξ =
      (spectralMeasure (ymK0InnerCayleyCLM Nc g fabc)
        (ymK0InnerCayley_isStarNormal Nc g fabc) ξ).map
        (ymK0InnerEnergy (Nc := Nc) (g := g) (fabc := fabc)) := by
  rw [ymK0InnerPvm, Pvm.pvmMeasure_map,
    pvmMeasure_spectralPvmGeneral_eq_spectralMeasure]

/-- **The `k = 0` inner Friedrichs form gap hypothesis** on the whole Friedrichs domain. -/
def HasK0InnerFriedrichsFormGap (Nc : ℕ) (g : ℝ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) (μ : ℝ) : Prop :=
  ∀ y : (ymK0InnerFriedrichsUSA Nc g fabc).domain,
    μ * ‖(y : L2d (3 * Nc))‖ ^ 2 ≤
      quadForm (ymK0InnerFriedrichsUSA Nc g fabc).op y

/-- Coercivity of the `k = 0` inner Friedrichs realization from its form gap. -/
theorem ymK0Inner_coercive_of_formGap (Nc : ℕ) (g : ℝ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) {μ : ℝ}
    (hgap : HasK0InnerFriedrichsFormGap Nc g fabc μ) {lam : ℝ} (hlam : lam < μ) :
    ∀ y : (ymK0InnerFriedrichsUSA Nc g fabc).domain,
      (μ - lam) * ‖(y : L2d (3 * Nc))‖ ≤
        ‖(ymK0InnerFriedrichsUSA Nc g fabc).op y -
          (lam : ℂ) • (y : L2d (3 * Nc))‖ :=
  coercive_of_form_gap (ymK0InnerFriedrichsUSA Nc g fabc).op hgap hlam

private theorem cayleyInv_eq_of_norm_one_k0 {z : ℂ} (hnorm : ‖z‖ = 1) (hz1 : z ≠ 1) :
    z = (((cayleyInv z).re : ℂ) - Complex.I) / (((cayleyInv z).re : ℂ) + Complex.I) := by
  have hz_im : (cayleyInv z).im = 0 := cayleyInv_im_eq_zero hnorm hz1
  have hz_eq : z = (cayleyInv z - Complex.I) / (cayleyInv z + Complex.I) := by
    have hne : 1 - z ≠ 0 := sub_ne_zero.mpr hz1.symm
    unfold cayleyInv at hne ⊢
    field_simp [hne]
    ring
  have hc : cayleyInv z = ((cayleyInv z).re : ℂ) := by
    apply Complex.ext <;> simp [hz_im]
  calc z = (cayleyInv z - Complex.I) / (cayleyInv z + Complex.I) := hz_eq
    _ = (((cayleyInv z).re : ℂ) - Complex.I) /
        (((cayleyInv z).re : ℂ) + Complex.I) := by conv_lhs => rw [hc]

/-- The `k = 0` inner Friedrichs realization is nonnegative on its domain. -/
private lemma ymK0Inner_quadForm_nonneg (Nc : ℕ) (g : ℝ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) :
    ∀ y : (ymK0InnerFriedrichsUSA Nc g fabc).domain,
      0 ≤ quadForm (ymK0InnerFriedrichsUSA Nc g fabc).op y := by
  intro y
  have hpos := friedrichsOp_isPositiveSelfAdjointExtension (ymK0PosSymOp Nc g fabc)
    (ymK0PosSymOp_dense Nc g fabc)
  simpa only [ymK0InnerFriedrichsUSA, friedrichsUSA, friedrichsUSA_op, ymK0PosSymOp] using
    hpos.2.2.1 y

/-- Coercivity of the `k = 0` inner Friedrichs realization below zero. -/
private lemma ymK0Inner_coercive_neg (Nc : ℕ) (g : ℝ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) {lam : ℝ} (hlam : lam < 0) :
    ∀ y : (ymK0InnerFriedrichsUSA Nc g fabc).domain,
      (-lam) * ‖(y : L2d (3 * Nc))‖ ≤
        ‖(ymK0InnerFriedrichsUSA Nc g fabc).op y -
          (lam : ℂ) • (y : L2d (3 * Nc))‖ := by
  have hfloor : ∀ y : (ymK0InnerFriedrichsUSA Nc g fabc).domain,
      (0 : ℝ) * ‖(y : L2d (3 * Nc))‖ ^ 2 ≤
        quadForm (ymK0InnerFriedrichsUSA Nc g fabc).op y := by
    intro y
    simpa using ymK0Inner_quadForm_nonneg Nc g fabc y
  intro y
  simpa using coercive_of_form_gap (ymK0InnerFriedrichsUSA Nc g fabc).op hfloor hlam y

set_option maxHeartbeats 800000 in
-- the projection estimate instantiates the Cayley spectral model on the k = 0 space
/-- **No negative spectral mass** for the `k = 0` inner PVM. -/
theorem ymK0InnerPvm_Iio_zero_eq_zero (Nc : ℕ) (g : ℝ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) :
    (ymK0InnerPvm Nc g fabc).p (Set.Iio 0) = 0 := by
  refine ContinuousLinearMap.ext fun ξ => ?_
  change (ymK0InnerPvm Nc g fabc).p (Set.Iio 0) ξ = 0
  rw [← pvmMeasure_eq_zero_iff (ymK0InnerPvm Nc g fabc) ξ measurableSet_Iio,
    pvmMeasure_ymK0InnerPvm,
    Measure.map_apply (measurable_ymK0InnerEnergy Nc g fabc) measurableSet_Iio]
  have hsub : ymK0InnerEnergy (Nc := Nc) (g := g) (fabc := fabc) ⁻¹' Set.Iio 0 ⊆
      {z : spectrum ℂ (ymK0InnerCayleyCLM Nc g fabc) | (z : ℂ) = 1} := by
    intro z hz
    by_contra hz1
    have hz1' : (z : ℂ) ≠ 1 := by simpa using hz1
    have hnorm : ‖(z : ℂ)‖ = 1 := by
      simpa only [ymK0InnerCayleyCLM] using
        cayley_spectrum_norm (ymK0InnerFriedrichsUSA Nc g fabc) z
    have hlam0 : ymK0InnerEnergy (Nc := Nc) (g := g) (fabc := fabc) z < 0 := hz
    have hcoer := ymK0Inner_coercive_neg Nc g fabc (lam := ymK0InnerEnergy
      (Nc := Nc) (g := g) (fabc := fabc) z) hlam0
    have hc : 0 < -ymK0InnerEnergy (Nc := Nc) (g := g) (fabc := fabc) z :=
      neg_pos.mpr hlam0
    have hnot := not_mem_spectrum_cayley_of_coercive (ymK0InnerFriedrichsUSA Nc g fabc)
      (ymK0InnerEnergy (Nc := Nc) (g := g) (fabc := fabc) z)
      (-ymK0InnerEnergy (Nc := Nc) (g := g) (fabc := fabc) z)
      hc (fun x => by simpa using hcoer x)
    have hz_eq := cayleyInv_eq_of_norm_one_k0 hnorm (by simpa using hz1')
    have hz_eq' : (z : ℂ) =
        (((ymK0InnerEnergy (Nc := Nc) (g := g) (fabc := fabc) z : ℂ) - Complex.I) /
          ((ymK0InnerEnergy (Nc := Nc) (g := g) (fabc := fabc) z : ℂ) + Complex.I)) := by
      simpa only [ymK0InnerEnergy] using hz_eq
    exact hnot (by simpa only [ymK0InnerCayleyCLM] using hz_eq' ▸ z.2)
  refine measure_mono_null hsub ?_
  simpa only [ymK0InnerCayleyCLM, ymK0InnerCayley_isStarNormal] using
    cayley_spectralMeasure_singleton_one_eq_zero (ymK0InnerFriedrichsUSA Nc g fabc) ξ

/-- Trivial kernel of the `k = 0` inner Friedrichs realization under a positive form gap. -/
private lemma ymK0Inner_kernel_trivial_of_formGap (Nc : ℕ) (g : ℝ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) {μ : ℝ} (hμ : 0 < μ)
    (hgap : HasK0InnerFriedrichsFormGap Nc g fabc μ)
    (y : (ymK0InnerFriedrichsUSA Nc g fabc).domain)
    (hy : (ymK0InnerFriedrichsUSA Nc g fabc).op y = 0) : y = 0 := by
  have hcoer := ymK0Inner_coercive_of_formGap Nc g fabc hgap hμ (y := y)
  have hcoer0 : μ * ‖(y : L2d (3 * Nc))‖ ≤ 0 := by simpa [hy] using hcoer
  have hnorm : ‖(y : L2d (3 * Nc))‖ = 0 := by
    nlinarith [norm_nonneg (y : L2d (3 * Nc))]
  exact Subtype.ext (norm_eq_zero.mp hnorm)

private lemma ymK0InnerCayley_add_one_eq_zero (Nc : ℕ) (g : ℝ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) {μ : ℝ} (hμ : 0 < μ)
    (hgap : HasK0InnerFriedrichsFormGap Nc g fabc μ)
    {x : L2d (3 * Nc)} (hx : ymK0InnerCayleyCLM Nc g fabc x + x = 0) : x = 0 := by
  let T := ymK0InnerFriedrichsUSA Nc g fabc
  have hsym : cfcHom (ymK0InnerCayley_isStarNormal Nc g fabc) (opSymbol T) x
      = T.op (T.res (-1) x) := by
    simpa only [ymK0InnerCayleyCLM, ymK0InnerCayley_isStarNormal] using
      cfcHom_opSymbol T x
  have hsym2 : cfcHom (ymK0InnerCayley_isStarNormal Nc g fabc) (opSymbol T) x
      = (2 : ℂ)⁻¹ • (x + ymK0InnerCayleyCLM Nc g fabc x) := by
    have h := congrArg (fun L : L2d (3 * Nc) →L[ℂ] L2d (3 * Nc) => L x)
      (cfcHom_opSymbol_eq T)
    simpa only [ymK0InnerCayleyCLM, ymK0InnerCayley_isStarNormal,
      ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.one_apply] using h
  have hzero : x + ymK0InnerCayleyCLM Nc g fabc x = 0 := by
    simpa [add_comm] using hx
  have hop0 : T.op (T.res (-1) x) = 0 := by
    have hc : cfcHom (ymK0InnerCayley_isStarNormal Nc g fabc) (opSymbol T) x = 0 := by
      rw [hsym2, hzero, smul_zero]
    rw [hsym] at hc
    exact hc
  have hy0 : T.res (-1) x = 0 :=
    ymK0Inner_kernel_trivial_of_formGap Nc g fabc hμ hgap (T.res (-1) x) hop0
  have hshift : T.shift (-1) (T.res (-1) x) = x :=
    T.shift_res (by norm_num : (-1 : ℝ) ≠ 0) x
  rw [hy0, map_zero] at hshift
  exact hshift.symm

private lemma ymK0InnerCayley_add_one_injective (Nc : ℕ) (g : ℝ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) {μ : ℝ} (hμ : 0 < μ)
    (hgap : HasK0InnerFriedrichsFormGap Nc g fabc μ) :
    Function.Injective (fun x : L2d (3 * Nc) => ymK0InnerCayleyCLM Nc g fabc x + x) := by
  intro x y hxy
  have hzero : ymK0InnerCayleyCLM Nc g fabc (x - y) + (x - y) = 0 := by
    have hsub : (ymK0InnerCayleyCLM Nc g fabc x + x) -
        (ymK0InnerCayleyCLM Nc g fabc y + y) = 0 := sub_eq_zero.mpr hxy
    calc ymK0InnerCayleyCLM Nc g fabc (x - y) + (x - y)
        = (ymK0InnerCayleyCLM Nc g fabc x + x) -
            (ymK0InnerCayleyCLM Nc g fabc y + y) := by
          rw [map_sub]
          abel
      _ = 0 := hsub
  exact sub_eq_zero.mp (ymK0InnerCayley_add_one_eq_zero Nc g fabc hμ hgap hzero)

set_option maxHeartbeats 800000 in
-- the singleton estimate instantiates the Cayley spectral model on the k = 0 space
/-- **No spectral mass at energy zero** for the `k = 0` inner PVM under a positive form gap. -/
theorem ymK0InnerPvm_singleton_zero_eq_zero (Nc : ℕ) (g : ℝ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) {μ : ℝ} (hμ : 0 < μ)
    (hgap : HasK0InnerFriedrichsFormGap Nc g fabc μ) :
    (ymK0InnerPvm Nc g fabc).p ({0} : Set ℝ) = 0 := by
  refine ContinuousLinearMap.ext fun ξ => ?_
  change (ymK0InnerPvm Nc g fabc).p ({0} : Set ℝ) ξ = 0
  rw [← pvmMeasure_eq_zero_iff (ymK0InnerPvm Nc g fabc) ξ
      (measurableSet_singleton (0 : ℝ)),
    pvmMeasure_ymK0InnerPvm,
    Measure.map_apply (measurable_ymK0InnerEnergy Nc g fabc)
      (measurableSet_singleton (0 : ℝ))]
  have hsub : ymK0InnerEnergy (Nc := Nc) (g := g) (fabc := fabc) ⁻¹' ({0} : Set ℝ) ⊆
      {z : spectrum ℂ (ymK0InnerCayleyCLM Nc g fabc) | (z : ℂ) = 1} ∪
        {z : spectrum ℂ (ymK0InnerCayleyCLM Nc g fabc) | (z : ℂ) = -1} := by
    intro z hz
    by_cases hz1 : (z : ℂ) = 1
    · exact Or.inl (by simpa using hz1)
    · refine Or.inr ?_
      have hnorm : ‖(z : ℂ)‖ = 1 := by
        simpa only [ymK0InnerCayleyCLM] using
          cayley_spectrum_norm (ymK0InnerFriedrichsUSA Nc g fabc) z
      have hz_eq := cayleyInv_eq_of_norm_one_k0 hnorm hz1
      have hE : ymK0InnerEnergy (Nc := Nc) (g := g) (fabc := fabc) z = 0 := by
        simpa using hz
      have hE' : (cayleyInv (z : ℂ)).re = 0 := by
        simpa only [ymK0InnerEnergy] using hE
      have hz_eq' : (z : ℂ) = ((0 : ℂ) - Complex.I) / ((0 : ℂ) + Complex.I) := by
        rw [hE'] at hz_eq
        simpa using hz_eq
      have hval : ((0 : ℂ) - Complex.I) / ((0 : ℂ) + Complex.I) = -1 := by
        have hI : Complex.I ≠ 0 := Complex.I_ne_zero
        field_simp [hI]
        ring
      change (z : ℂ) = -1
      rw [hz_eq', hval]
  refine measure_mono_null hsub ?_
  have hnull1 : spectralMeasure (ymK0InnerCayleyCLM Nc g fabc)
      (ymK0InnerCayley_isStarNormal Nc g fabc) ξ
      {z : spectrum ℂ (ymK0InnerCayleyCLM Nc g fabc) | (z : ℂ) = 1} = 0 := by
    simpa only [ymK0InnerCayleyCLM, ymK0InnerCayley_isStarNormal] using
      cayley_spectralMeasure_singleton_one_eq_zero (ymK0InnerFriedrichsUSA Nc g fabc) ξ
  have hnullm : spectralMeasure (ymK0InnerCayleyCLM Nc g fabc)
      (ymK0InnerCayley_isStarNormal Nc g fabc) ξ
      {z : spectrum ℂ (ymK0InnerCayleyCLM Nc g fabc) | (z : ℂ) = -1} = 0 := by
    by_cases hminus : (-1 : ℂ) ∈ spectrum ℂ (ymK0InnerCayleyCLM Nc g fabc)
    · have hInj : Function.Injective fun x : L2d (3 * Nc) =>
          ymK0InnerCayleyCLM Nc g fabc x - (-1 : ℂ) • x := by
        have hfun : (fun x : L2d (3 * Nc) =>
            ymK0InnerCayleyCLM Nc g fabc x - (-1 : ℂ) • x) =
            fun x : L2d (3 * Nc) => ymK0InnerCayleyCLM Nc g fabc x + x := by
          funext x
          rw [neg_one_smul, sub_neg_eq_add]
        rw [hfun]
        exact ymK0InnerCayley_add_one_injective Nc g fabc hμ hgap
      exact spectralMeasure_singleton_eq_zero_of_injective
        (ymK0InnerCayleyCLM Nc g fabc) (ymK0InnerCayley_isStarNormal Nc g fabc)
        ξ hminus hInj
    · have hEq : {z : spectrum ℂ (ymK0InnerCayleyCLM Nc g fabc) | (z : ℂ) = -1} = ∅ := by
        ext z
        simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
        intro hz
        apply hminus
        rw [← hz]
        exact z.2
      rw [hEq, measure_empty]
  exact measure_union_null hnull1 hnullm

set_option maxHeartbeats 800000 in
-- the projection estimate instantiates the Cayley spectral model on the k = 0 space
/-- **Conditional inner gap projection for the `k = 0` core.**  If the `k = 0` inner
Friedrichs realization has form gap `μ`, then `ymK0InnerPvm` has no spectral mass on
`(0, μ)`. -/
theorem ymK0InnerPvm_Ioo_zero_gap_eq_zero (Nc : ℕ) (g : ℝ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) {μ : ℝ} (_hμ : 0 < μ)
    (hgap : HasK0InnerFriedrichsFormGap Nc g fabc μ) :
    (ymK0InnerPvm Nc g fabc).p (Set.Ioo 0 μ) = 0 := by
  refine ContinuousLinearMap.ext fun ξ => ?_
  change (ymK0InnerPvm Nc g fabc).p (Set.Ioo 0 μ) ξ = 0
  rw [← pvmMeasure_eq_zero_iff (ymK0InnerPvm Nc g fabc) ξ measurableSet_Ioo,
    pvmMeasure_ymK0InnerPvm,
    Measure.map_apply (measurable_ymK0InnerEnergy Nc g fabc) measurableSet_Ioo]
  have hsub : ymK0InnerEnergy (Nc := Nc) (g := g) (fabc := fabc) ⁻¹' Set.Ioo 0 μ ⊆
      {z : spectrum ℂ (ymK0InnerCayleyCLM Nc g fabc) | (z : ℂ) = 1} := by
    intro z hz
    by_contra hz1
    have hnorm : ‖(z : ℂ)‖ = 1 := by
      simpa only [ymK0InnerCayleyCLM] using
        cayley_spectrum_norm (ymK0InnerFriedrichsUSA Nc g fabc) z
    have hlam0 : 0 < ymK0InnerEnergy (Nc := Nc) (g := g) (fabc := fabc) z := hz.1
    have hlam1 : ymK0InnerEnergy (Nc := Nc) (g := g) (fabc := fabc) z < μ := hz.2
    let c : ℝ := min (ymK0InnerEnergy (Nc := Nc) (g := g) (fabc := fabc) z)
      (μ - ymK0InnerEnergy (Nc := Nc) (g := g) (fabc := fabc) z)
    have hc : 0 < c := lt_min hlam0 (sub_pos.mpr hlam1)
    have hcoer := ymK0Inner_coercive_of_formGap Nc g fabc hgap hlam1
    have hnot := not_mem_spectrum_cayley_of_coercive (ymK0InnerFriedrichsUSA Nc g fabc)
      (ymK0InnerEnergy (Nc := Nc) (g := g) (fabc := fabc) z)
      (min (ymK0InnerEnergy (Nc := Nc) (g := g) (fabc := fabc) z)
        (μ - ymK0InnerEnergy (Nc := Nc) (g := g) (fabc := fabc) z))
      hc (fun x => by
        refine le_trans ?_ (hcoer x)
        exact mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _))
    have hz_eq := cayleyInv_eq_of_norm_one_k0 hnorm (by simpa using hz1)
    have hz_eq' : (z : ℂ) =
        (((ymK0InnerEnergy (Nc := Nc) (g := g) (fabc := fabc) z : ℂ) - Complex.I) /
          ((ymK0InnerEnergy (Nc := Nc) (g := g) (fabc := fabc) z : ℂ) + Complex.I)) := by
      simpa only [ymK0InnerEnergy] using hz_eq
    exact hnot (hz_eq' ▸ z.2)
  refine measure_mono_null hsub ?_
  have hker : ∀ x : L2d (3 * Nc),
      cayleyCLM (ymK0InnerFriedrichsUSA Nc g fabc) x - (1 : ℂ) • x = 0 → x = 0 := by
    intro x hx0
    have hx' : x - cayleyCLM (ymK0InnerFriedrichsUSA Nc g fabc) x = 0 := by
      have h := sub_eq_zero.mp hx0
      simp only [one_smul] at h
      exact sub_eq_zero.mpr h.symm
    have hres : (((ymK0InnerFriedrichsUSA Nc g fabc).res (-1)) x : L2d (3 * Nc)) = 0 := by
      rw [res_neg_one_eq_cayley]
      have hzero : x - cayley (ymK0InnerFriedrichsUSA Nc g fabc) x = 0 := by
        simpa only [cayleyCLM_apply] using hx'
      rw [hzero, smul_zero]
    have hshift : (ymK0InnerFriedrichsUSA Nc g fabc).shift (-1)
        ((ymK0InnerFriedrichsUSA Nc g fabc).res (-1) x) = x :=
      (ymK0InnerFriedrichsUSA Nc g fabc).shift_res (by norm_num : (-1 : ℝ) ≠ 0) x
    have hres' : (ymK0InnerFriedrichsUSA Nc g fabc).res (-1) x = 0 := Subtype.ext hres
    rw [hres'] at hshift
    simpa using hshift.symm
  have hinj : Function.Injective fun x : L2d (3 * Nc) =>
      cayleyCLM (ymK0InnerFriedrichsUSA Nc g fabc) x - (1 : ℂ) • x := by
    intro x y hxy
    have hdiff : cayleyCLM (ymK0InnerFriedrichsUSA Nc g fabc) (x - y) -
        (1 : ℂ) • (x - y) = 0 := by
      rw [map_sub, smul_sub, sub_sub_sub_comm]
      rw [show cayleyCLM (ymK0InnerFriedrichsUSA Nc g fabc) x - (1 : ℂ) • x -
          (cayleyCLM (ymK0InnerFriedrichsUSA Nc g fabc) y - (1 : ℂ) • y) = 0 from
        sub_eq_zero.mpr hxy]
    exact sub_eq_zero.mp (hker (x - y) hdiff)
  by_cases h1 : (1 : ℂ) ∈ spectrum ℂ (ymK0InnerCayleyCLM Nc g fabc)
  · have h1' : (1 : ℂ) ∈ spectrum ℂ
        (cayleyCLM (ymK0InnerFriedrichsUSA Nc g fabc)) := by
      simpa only [ymK0InnerCayleyCLM] using h1
    have hnull : spectralMeasure (ymK0InnerCayleyCLM Nc g fabc)
        (ymK0InnerCayley_isStarNormal Nc g fabc)
        ξ {z : spectrum ℂ (ymK0InnerCayleyCLM Nc g fabc) | (z : ℂ) = 1} = 0 := by
      simpa only [ymK0InnerCayleyCLM, ymK0InnerCayley_isStarNormal] using
        spectralMeasure_singleton_eq_zero_of_injective
          (cayleyCLM (ymK0InnerFriedrichsUSA Nc g fabc))
          (isStarNormal_cayleyCLM (ymK0InnerFriedrichsUSA Nc g fabc)) ξ h1' hinj
    exact hnull
  · have hEq : {z : spectrum ℂ (ymK0InnerCayleyCLM Nc g fabc) | (z : ℂ) = 1} = ∅ := by
      ext z
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      intro hz
      have hzmem : (1 : ℂ) ∈ spectrum ℂ (ymK0InnerCayleyCLM Nc g fabc) := by
        rw [← hz]
        exact z.2
      exact h1 hzmem
    rw [hEq, measure_empty]

/-- **Unconditional `k = 0` inner spectral gap projection** from the closed form gap. -/
theorem ymK0InnerPvm_Ioo_zero_gap_eq_zero_of_gap (Nc : ℕ) {g : ℝ} (hg : g ≠ 0)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) {a b c : Fin Nc}
    (hfabc : fabc a b c ≠ fabc a c b) :
    (ymK0InnerPvm Nc g fabc).p (Set.Ioo 0 (ymMomContGap g fabc a b c)) = 0 :=
  ymK0InnerPvm_Ioo_zero_gap_eq_zero Nc g fabc (ymMomContGap_pos hg hfabc)
    (ymK0_friedrichs_form_gap Nc hg fabc hfabc)

set_option maxHeartbeats 800000 in
-- unfolding `suNGaugeAlgebra` inside the k = 0 PVM gap statement uses extra heartbeats
/-- **Arbitrary-`SU(N)` `k = 0` inner spectral gap projection** (`N ≥ 2`, `g ≠ 0`). -/
theorem suN_ymK0InnerPvm_Ioo_zero_gap_eq_zero (N : ℕ) (hN : 2 ≤ N) {g : ℝ} (hg : g ≠ 0) :
    let G := suNGaugeAlgebra N hN
    ∃ a b c : Fin (N ^ 2 - 1),
      0 < ymMomContGap g G.f a b c ∧
      (ymK0InnerPvm (N ^ 2 - 1) g G.f).p (Set.Ioo 0 (ymMomContGap g G.f a b c)) = 0 := by
  dsimp only
  let G := suNGaugeAlgebra N hN
  obtain ⟨a, b, c, hμ, hgap⟩ := suN_ymK0_friedrichs_form_gap N hN hg
  exact ⟨a, b, c, hμ,
    ymK0InnerPvm_Ioo_zero_gap_eq_zero (N ^ 2 - 1) g G.f hμ (fun y => hgap y)⟩

/-- **No spectral mass below the form gap** for the `k = 0` inner PVM. -/
theorem ymK0InnerPvm_Iio_gap_eq_zero (Nc : ℕ) (g : ℝ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) {μ : ℝ} (hμ : 0 < μ)
    (hgap : HasK0InnerFriedrichsFormGap Nc g fabc μ) :
    (ymK0InnerPvm Nc g fabc).p (Set.Iio μ) = 0 := by
  refine ContinuousLinearMap.ext fun ξ => ?_
  change (ymK0InnerPvm Nc g fabc).p (Set.Iio μ) ξ = 0
  rw [← pvmMeasure_eq_zero_iff (ymK0InnerPvm Nc g fabc) ξ measurableSet_Iio]
  have h1m : pvmMeasure (ymK0InnerPvm Nc g fabc) ξ (Set.Iio 0) = 0 := by
    rw [pvmMeasure_eq_zero_iff (ymK0InnerPvm Nc g fabc) ξ measurableSet_Iio]
    exact congrArg (fun L : L2d (3 * Nc) →L[ℂ] L2d (3 * Nc) => L ξ)
      (ymK0InnerPvm_Iio_zero_eq_zero Nc g fabc)
  have h2m : pvmMeasure (ymK0InnerPvm Nc g fabc) ξ ({0} : Set ℝ) = 0 := by
    rw [pvmMeasure_eq_zero_iff (ymK0InnerPvm Nc g fabc) ξ
      (measurableSet_singleton (0 : ℝ))]
    exact congrArg (fun L : L2d (3 * Nc) →L[ℂ] L2d (3 * Nc) => L ξ)
      (ymK0InnerPvm_singleton_zero_eq_zero Nc g fabc hμ hgap)
  have h3m : pvmMeasure (ymK0InnerPvm Nc g fabc) ξ (Set.Ioo 0 μ) = 0 := by
    rw [pvmMeasure_eq_zero_iff (ymK0InnerPvm Nc g fabc) ξ measurableSet_Ioo]
    exact congrArg (fun L : L2d (3 * Nc) →L[ℂ] L2d (3 * Nc) => L ξ)
      (ymK0InnerPvm_Ioo_zero_gap_eq_zero Nc g fabc hμ hgap)
  have hEq : Set.Iio μ = Set.Iio (0 : ℝ) ∪ ({0} : Set ℝ) ∪ Set.Ioo 0 μ := by
    ext x
    constructor
    · intro hx
      rcases lt_trichotomy x 0 with h | h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr (by simpa using h))
      · exact Or.inr ⟨h, hx⟩
    · intro hx
      rcases hx with (h | h) | h
      · exact h.trans hμ
      · rw [Set.mem_singleton_iff.mp h]
        exact hμ
      · exact h.2
  rw [hEq]
  exact measure_union_null (measure_union_null h1m h2m) h3m

/-- **Unconditional `k = 0` no-mass-below-gap projection** from the closed form gap. -/
theorem ymK0InnerPvm_Iio_zero_gap_eq_zero_of_gap (Nc : ℕ) {g : ℝ} (hg : g ≠ 0)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) {a b c : Fin Nc}
    (hfabc : fabc a b c ≠ fabc a c b) :
    (ymK0InnerPvm Nc g fabc).p (Set.Iio (ymMomContGap g fabc a b c)) = 0 :=
  ymK0InnerPvm_Iio_gap_eq_zero Nc g fabc (ymMomContGap_pos hg hfabc)
    (ymK0_friedrichs_form_gap Nc hg fabc hfabc)

set_option maxHeartbeats 800000 in
-- unfolding `suNGaugeAlgebra` inside the k = 0 PVM gap statement uses extra heartbeats
/-- **Arbitrary-`SU(N)` `k = 0` no-mass-below-gap projection** (`N ≥ 2`, `g ≠ 0`). -/
theorem suN_ymK0InnerPvm_Iio_gap_eq_zero (N : ℕ) (hN : 2 ≤ N) {g : ℝ} (hg : g ≠ 0) :
    let G := suNGaugeAlgebra N hN
    ∃ a b c : Fin (N ^ 2 - 1),
      0 < ymMomContGap g G.f a b c ∧
      (ymK0InnerPvm (N ^ 2 - 1) g G.f).p (Set.Iio (ymMomContGap g G.f a b c)) = 0 := by
  dsimp only
  let G := suNGaugeAlgebra N hN
  obtain ⟨a, b, c, hμ, hgap⟩ := suN_ymK0_friedrichs_form_gap N hN hg
  exact ⟨a, b, c, hμ,
    ymK0InnerPvm_Iio_gap_eq_zero (N ^ 2 - 1) g G.f hμ (fun y => hgap y)⟩

/-! ## 5f. Variational minimizer is a ground-state eigenvector -/

private lemma quadForm_add_of_symmetricOn' {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] {D : Submodule ℂ F} (H : D →ₗ[ℂ] F)
    (hsym : SymmetricOn D H) (x w : D) :
    quadForm H (x + w) = quadForm H x + quadForm H w +
      2 * (inner ℂ (x : F) (H w) : ℂ).re := by
  have hcross : (inner ℂ (w : F) (H x) : ℂ).re = (inner ℂ (x : F) (H w) : ℂ).re := by
    have h1 : (inner ℂ (H x) (w : F) : ℂ) = inner ℂ (x : F) (H w) := hsym x w
    have h2 : (inner ℂ (w : F) (H x) : ℂ) =
        starRingEnd ℂ (inner ℂ (H x) (w : F) : ℂ) :=
      (inner_conj_symm (𝕜 := ℂ) (w : F) (H x)).symm
    rw [h2, h1, Complex.conj_re]
  simp only [quadForm, Submodule.coe_add, map_add, inner_add_left, inner_add_right,
    Complex.add_re]
  rw [hcross]
  ring

private lemma quadForm_real_smul' {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] {D : Submodule ℂ F} (H : D →ₗ[ℂ] F) (c : ℝ) (x : D) :
    quadForm H ((c : ℂ) • x) = c ^ 2 * quadForm H x := by
  have h : (inner ℂ (((c : ℂ) • x : D) : F) (H ((c : ℂ) • x)) : ℂ)
      = ((c ^ 2 : ℝ) : ℂ) * inner ℂ (x : F) (H x) := by
    rw [map_smul, Submodule.coe_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
    push_cast
    ring
  rw [quadForm, quadForm, h, Complex.re_ofReal_mul]

private lemma quadForm_sub_mu_norm_sq' {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] {D : Submodule ℂ F} (H : D →ₗ[ℂ] F) (μ : ℝ) (x : D) :
    quadForm H x - μ * ‖(x : F)‖ ^ 2 =
      (inner ℂ (x : F) (H x - (μ : ℂ) • (x : F)) : ℂ).re := by
  have hx : (inner ℂ (x : F) (x : F) : ℂ).re = ‖(x : F)‖ ^ 2 :=
    inner_self_eq_norm_sq (𝕜 := ℂ) (x : F)
  rw [quadForm, inner_sub_right, inner_smul_right, Complex.sub_re, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, ← hx]

private lemma linear_coeff_eq_zero_of_quadratic_nonneg {B C : ℝ}
    (h : ∀ t : ℝ, 0 ≤ 2 * t * B + t ^ 2 * C) : B = 0 := by
  by_contra hB
  let D : ℝ := 2 * (|C| + 1)
  have hD : 0 < D := by dsimp only [D]; positivity
  let t : ℝ := -B / D
  have ht := h t
  have hval : 2 * t * B + t ^ 2 * C = -(B ^ 2 * (2 * D - C)) / D ^ 2 := by
    dsimp only [t]
    field_simp [ne_of_gt hD]
    ring
  have hpos : 0 < -(2 * t * B + t ^ 2 * C) := by
    rw [hval]
    have hnum : 0 < B ^ 2 * (2 * D - C) := by
      refine mul_pos (sq_pos_of_ne_zero hB) ?_
      dsimp only [D]
      nlinarith [abs_nonneg C, le_abs_self C, neg_abs_le C]
    have hden : 0 < D ^ 2 := pow_pos hD 2
    have hdiv : 0 < B ^ 2 * (2 * D - C) / D ^ 2 := div_pos hnum hden
    convert hdiv using 1
    ring
  linarith

set_option maxHeartbeats 800000 in
-- the minimizer argument expands the energy form and uses density of the domain
/-- **A minimizer of a positive form gap is a ground-state eigenvector.** -/
theorem ground_state_eigenvector_of_formGap {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] {D : Submodule ℂ F} (H : D →ₗ[ℂ] F)
    (hsym : SymmetricOn D H) (hdense : Dense (D : Set F)) {μ : ℝ}
    (hgap : ∀ x : D, μ * ‖(x : F)‖ ^ 2 ≤ quadForm H x)
    (ψ : D) (hψnorm : ‖(ψ : F)‖ = 1) (hψgap : quadForm H ψ = μ) :
    H ψ = (μ : ℂ) • (ψ : F) := by
  let H' : D →ₗ[ℂ] F := H - (μ : ℂ) • D.subtype
  have hH'apply : ∀ x : D, H' x = H x - (μ : ℂ) • (x : F) := by
    intro x
    rfl
  have hsym' : SymmetricOn D H' := by
    intro x y
    have hxy := hsym x y
    simp only [H', hH'apply, inner_sub_left, inner_smul_left, inner_sub_right,
      inner_smul_right, Complex.conj_ofReal]
    rw [hxy]
  have hquad : ∀ x : D, quadForm H' x = quadForm H x - μ * ‖(x : F)‖ ^ 2 := by
    intro x
    rw [quadForm_sub_mu_norm_sq' H μ x]
    rfl
  have hgap' : ∀ x : D, 0 ≤ quadForm H' x := by
    intro x
    rw [hquad x]
    linarith [hgap x]
  have hpsi' : quadForm H' ψ = 0 := by
    rw [hquad ψ, hψgap, hψnorm]
    norm_num
  set w : F := H ψ - (μ : ℂ) • (ψ : F) with hw
  have hinner : ∀ h : D, (inner ℂ (h : F) w : ℂ) = 0 := by
    intro h
    set B : ℝ := (inner ℂ (h : F) w : ℂ).re with hB
    set C : ℝ := quadForm H' h with hC
    have hineq : ∀ t : ℝ, 0 ≤ 2 * t * B + t ^ 2 * C := by
      intro t
      have hx := hgap' (ψ + (t : ℂ) • h)
      have hexp : quadForm H' (ψ + (t : ℂ) • h) = 2 * t * B + t ^ 2 * C := by
        rw [quadForm_add_of_symmetricOn' H' hsym' ψ ((t : ℂ) • h)]
        rw [quadForm_real_smul' H' t h]
        have hcross : (inner ℂ (ψ : F) (H' ((t : ℂ) • h)) : ℂ).re = t * B := by
          have hinner_eq : (inner ℂ (ψ : F) (H' ((t : ℂ) • h)) : ℂ) =
              (t : ℂ) * inner ℂ (ψ : F) (H' h) := by
            rw [map_smul, inner_smul_right]
          rw [hinner_eq, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
            sub_zero]
          congr 1
          have hsymψh : (inner ℂ (H' ψ) (h : F) : ℂ) = inner ℂ (ψ : F) (H' h) := hsym' ψ h
          have hreal : (inner ℂ (ψ : F) (H' h) : ℂ).re = B := by
            rw [← hsymψh, show H' ψ = w from rfl]
            rw [show (inner ℂ w (h : F) : ℂ) =
                starRingEnd ℂ (inner ℂ (h : F) w) from
              (inner_conj_symm (𝕜 := ℂ) w (h : F)).symm]
            exact Complex.conj_re _
          rw [hreal]
        rw [hpsi', hcross]
        ring
      linarith
    have hBzero : B = 0 := linear_coeff_eq_zero_of_quadratic_nonneg hineq
    have hBzero' : (inner ℂ (h : F) w : ℂ).re = 0 := hBzero
    let hI : D := (Complex.I : ℂ) • h
    have hBI : (inner ℂ (hI : F) w : ℂ).re = 0 :=
      linear_coeff_eq_zero_of_quadratic_nonneg (B := (inner ℂ (hI : F) w : ℂ).re)
        (C := quadForm H' hI) (by
          intro t
          have hineqI := hgap' (ψ + (t : ℂ) • hI)
          have hexpI : quadForm H' (ψ + (t : ℂ) • hI) =
              2 * t * (inner ℂ (hI : F) w : ℂ).re + t ^ 2 * quadForm H' hI := by
            rw [quadForm_add_of_symmetricOn' H' hsym' ψ ((t : ℂ) • hI)]
            rw [quadForm_real_smul' H' t hI]
            have hcrossI :
                (inner ℂ (ψ : F) (H' ((t : ℂ) • hI)) : ℂ).re =
                  t * (inner ℂ (hI : F) w : ℂ).re := by
              have hinner_eq : (inner ℂ (ψ : F) (H' ((t : ℂ) • hI)) : ℂ) =
                  (t : ℂ) * inner ℂ (ψ : F) (H' hI) := by
                rw [map_smul, inner_smul_right]
              rw [hinner_eq, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
                zero_mul, sub_zero]
              congr 1
              have hsymψh : (inner ℂ (H' ψ) (hI : F) : ℂ) =
                  inner ℂ (ψ : F) (H' hI) := hsym' ψ hI
              have hreal : (inner ℂ (ψ : F) (H' hI) : ℂ).re =
                  (inner ℂ (hI : F) w : ℂ).re := by
                rw [← hsymψh, show H' ψ = w from rfl]
                rw [show (inner ℂ w (hI : F) : ℂ) =
                    starRingEnd ℂ (inner ℂ (hI : F) w) from
                  (inner_conj_symm (𝕜 := ℂ) w (hI : F)).symm]
                exact Complex.conj_re _
              rw [hreal]
            rw [hpsi', hcrossI]
            ring
          linarith)
    have himag : (inner ℂ (h : F) w : ℂ).im = 0 := by
      have hIeq : (inner ℂ (hI : F) w : ℂ) =
          (-Complex.I) * inner ℂ (h : F) w := by
        dsimp only [hI]
        rw [Submodule.coe_smul, inner_smul_left]
        simp
      rw [hIeq] at hBI
      simpa [Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im]
        using hBI
    apply Complex.ext
    · simpa using hBzero'
    · simpa using himag
  have horth : ∀ v : F, (inner ℂ v w : ℂ) = 0 := by
    intro v
    have hzero_swapped : ∀ x : D, (inner ℂ w (x : F) : ℂ) = 0 := by
      intro x
      rw [show (inner ℂ w (x : F) : ℂ) =
          starRingEnd ℂ (inner ℂ (x : F) w) from
        (inner_conj_symm (𝕜 := ℂ) w (x : F)).symm]
      rw [hinner x]
      simp
    have hc : Continuous fun x : F => (inner ℂ w x : ℂ) := (innerSL ℂ w).continuous
    have heq : Set.EqOn (fun x : F => (inner ℂ w x : ℂ)) (fun _ => (0 : ℂ)) (D : Set F) :=
      fun x hx => hzero_swapped ⟨x, hx⟩
    have hwv : (inner ℂ w v : ℂ) = 0 :=
      congrFun (Continuous.ext_on hdense hc continuous_const heq) v
    rw [show (inner ℂ v w : ℂ) = starRingEnd ℂ (inner ℂ w v) from
      (inner_conj_symm (𝕜 := ℂ) v w).symm]
    rw [hwv]
    simp
  have hw0 : w = 0 := by
    have hself : (inner ℂ w w : ℂ) = 0 := horth w
    exact inner_self_eq_zero.mp hself
  exact sub_eq_zero.mp hw0

/-- **`k = 0` inner minimizer**: any unit vector attaining the inner form gap `μ`
of `ymK0InnerFriedrichsUSA` is an eigenvector with eigenvalue `μ`. -/
theorem ymK0Inner_ground_state_of_minimizer (Nc : ℕ) (g : ℝ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) {μ : ℝ}
    (hgap : HasK0InnerFriedrichsFormGap Nc g fabc μ)
    (ψ : (ymK0InnerFriedrichsUSA Nc g fabc).domain)
    (hψnorm : ‖(ψ : L2d (3 * Nc))‖ = 1)
    (hψgap : quadForm (ymK0InnerFriedrichsUSA Nc g fabc).op ψ = μ) :
    (ymK0InnerFriedrichsUSA Nc g fabc).op ψ =
      (μ : ℂ) • (ψ : L2d (3 * Nc)) :=
  ground_state_eigenvector_of_formGap (ymK0InnerFriedrichsUSA Nc g fabc).op
    (fun x y => (ymK0InnerFriedrichsUSA Nc g fabc).symmetric x y)
    (ymK0InnerFriedrichsUSA Nc g fabc).denseDomain hgap ψ hψnorm hψgap

/-! ## 5g. Ground-state spectral projection at the bottom energy -/

/-- `cayleyInv` inverts the Cayley map at every real energy. -/
private lemma cayleyInv_zmu_k0 (μ : ℝ) :
    cayleyInv (((μ : ℂ) - Complex.I) / ((μ : ℂ) + Complex.I)) = (μ : ℂ) := by
  have hden : ((μ : ℂ) + Complex.I) ≠ 0 := by
    intro h
    have him := congrArg Complex.im h
    simp at him
  have hnum : ((μ : ℂ) - Complex.I) / ((μ : ℂ) + Complex.I) ≠ 1 := by
    intro h
    have h' : (μ : ℂ) - Complex.I = (μ : ℂ) + Complex.I := by
      have hm := congrArg (fun w => w * ((μ : ℂ) + Complex.I)) h
      dsimp at hm
      rw [div_mul_cancel₀ _ hden, one_mul] at hm
      exact hm
    have him := congrArg Complex.im h'
    simp at him
    norm_num at him
  have hplus : (1 : ℂ) + ((μ : ℂ) - Complex.I) / ((μ : ℂ) + Complex.I) =
      (2 * (μ : ℂ)) / ((μ : ℂ) + Complex.I) := by
    field_simp [hden]
    ring
  have hminus : (1 : ℂ) - ((μ : ℂ) - Complex.I) / ((μ : ℂ) + Complex.I) =
      (2 * Complex.I) / ((μ : ℂ) + Complex.I) := by
    field_simp [hden]
    ring
  unfold cayleyInv
  rw [hplus, hminus]
  have h2I : (2 * Complex.I : ℂ) ≠ 0 := by simp [Complex.I_ne_zero]
  field_simp [hden, h2I]

set_option maxHeartbeats 1600000 in
-- the eigenvector estimate instantiates the Cayley model on the k = 0 space
/-- An eigenvector of the `k = 0` inner Friedrichs realization at energy `μ` is an
eigenvector of its Cayley transform at the Cayley image of `μ`. -/
private lemma ymK0InnerCayley_eigen_of_ground (Nc : ℕ) (g : ℝ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) {μ : ℝ}
    (ψ : (ymK0InnerFriedrichsUSA Nc g fabc).domain)
    (hψ : (ymK0InnerFriedrichsUSA Nc g fabc).op ψ =
      (μ : ℂ) • (ψ : L2d (3 * Nc))) :
    ymK0InnerCayleyCLM Nc g fabc (ψ : L2d (3 * Nc)) =
      (((μ : ℂ) - Complex.I) / ((μ : ℂ) + Complex.I)) • (ψ : L2d (3 * Nc)) := by
  let T := ymK0InnerFriedrichsUSA Nc g fabc
  have hden : ((μ : ℂ) + Complex.I) ≠ 0 := by
    intro h
    have him := congrArg Complex.im h
    simp at him
  have hshiftm : T.shift (-1) ψ = ((μ : ℂ) + Complex.I) • (ψ : L2d (3 * Nc)) := by
    rw [T.shift_apply, hψ]
    module
  have hshiftp : T.shift 1 ψ = ((μ : ℂ) - Complex.I) • (ψ : L2d (3 * Nc)) := by
    rw [T.shift_apply, hψ]
    module
  have hx_eq : (ψ : L2d (3 * Nc)) =
      (((μ : ℂ) + Complex.I)⁻¹) • T.shift (-1) ψ := by
    rw [hshiftm, smul_smul, inv_mul_cancel₀ hden, one_smul]
  calc ymK0InnerCayleyCLM Nc g fabc (ψ : L2d (3 * Nc))
      = cayley T (ψ : L2d (3 * Nc)) := rfl
    _ = cayley T ((((μ : ℂ) + Complex.I)⁻¹) • T.shift (-1) ψ) := by rw [hx_eq]
    _ = (((μ : ℂ) + Complex.I)⁻¹) • cayley T (T.shift (-1) ψ) := by rw [map_smul]
    _ = (((μ : ℂ) + Complex.I)⁻¹) • T.shift 1 ψ := by rw [cayley_shift T ψ]
    _ = (((μ : ℂ) + Complex.I)⁻¹) •
        (((μ : ℂ) - Complex.I) • (ψ : L2d (3 * Nc))) := by rw [hshiftp]
    _ = (((μ : ℂ) - Complex.I) / ((μ : ℂ) + Complex.I)) •
        (ψ : L2d (3 * Nc)) := by
      rw [smul_smul]
      congr 1
      rw [div_eq_mul_inv, mul_comm]

set_option maxHeartbeats 10000000 in
-- the projection estimate instantiates the Cayley spectral model on the k = 0 space
/-- **A fixed vector of the ground-energy PVM projection is a Cayley eigenvalue.** -/
private lemma ymK0Inner_cayley_eigen_of_pvm_fix (Nc : ℕ) (g : ℝ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) {μ : ℝ} (φ : L2d (3 * Nc))
    (hfix : (ymK0InnerPvm Nc g fabc).p ({μ} : Set ℝ) φ = φ) :
    ymK0InnerCayleyCLM Nc g fabc φ =
      (((μ : ℂ) - Complex.I) / ((μ : ℂ) + Complex.I)) • φ := by
  let T := ymK0InnerFriedrichsUSA Nc g fabc
  have hmeas0 : MeasurableSet ({μ} : Set ℝ) := measurableSet_singleton μ
  have hmeasC : MeasurableSet ({μ} : Set ℝ)ᶜ := hmeas0.compl
  have hsplit : (ymK0InnerPvm Nc g fabc).p ({μ} : Set ℝ) φ +
      (ymK0InnerPvm Nc g fabc).p ({μ} : Set ℝ)ᶜ φ = φ := by
    rw [← Pvm.add_of_disjoint (ymK0InnerPvm Nc g fabc) hmeas0 hmeasC disjoint_compl_right,
      Set.union_compl_self, (ymK0InnerPvm Nc g fabc).univ]
  rw [hfix] at hsplit
  have hcompl : (ymK0InnerPvm Nc g fabc).p ({μ} : Set ℝ)ᶜ φ = 0 := by
    have h := congrArg (fun v : L2d (3 * Nc) => v - φ) hsplit
    simpa using h
  have hpvm : pvmMeasure (ymK0InnerPvm Nc g fabc) φ ({μ} : Set ℝ)ᶜ = 0 :=
    (pvmMeasure_eq_zero_iff (ymK0InnerPvm Nc g fabc) φ hmeasC).mpr hcompl
  have hnull_raw : spectralMeasure (ymK0InnerCayleyCLM Nc g fabc)
      (ymK0InnerCayley_isStarNormal Nc g fabc) φ
      (ymK0InnerEnergy (Nc := Nc) (g := g) (fabc := fabc) ⁻¹' ({μ} : Set ℝ)ᶜ) = 0 := by
    rw [pvmMeasure_ymK0InnerPvm,
      Measure.map_apply (measurable_ymK0InnerEnergy Nc g fabc) hmeasC] at hpvm
    exact hpvm
  set C : L2d (3 * Nc) →L[ℂ] L2d (3 * Nc) := ymK0InnerCayleyCLM Nc g fabc with hCdef
  have hC : IsStarNormal C := by
    rw [hCdef]
    exact ymK0InnerCayley_isStarNormal Nc g fabc
  let zμ : ℂ := ((μ : ℂ) - Complex.I) / ((μ : ℂ) + Complex.I)
  let gg : C(spectrum ℂ C, ℂ) := coordFn C - ContinuousMap.const (spectrum ℂ C) zμ
  have hgg_apply : ∀ z : spectrum ℂ C, gg z = (z : ℂ) - zμ := by
    intro z
    simp [gg, coordFn]
  have hnullE : spectralMeasure C hC φ
      (ymK0InnerEnergy (Nc := Nc) (g := g) (fabc := fabc) ⁻¹' ({μ} : Set ℝ)ᶜ) = 0 := by
    change spectralMeasure (ymK0InnerCayleyCLM Nc g fabc)
      (ymK0InnerCayley_isStarNormal Nc g fabc) φ
      (ymK0InnerEnergy (Nc := Nc) (g := g) (fabc := fabc) ⁻¹' ({μ} : Set ℝ)ᶜ) = 0
    exact hnull_raw
  have hnull1 : spectralMeasure C hC φ {z : spectrum ℂ C | (z : ℂ) = 1} = 0 := by
    change spectralMeasure (ymK0InnerCayleyCLM Nc g fabc)
      (ymK0InnerCayley_isStarNormal Nc g fabc) φ
      {z : spectrum ℂ (ymK0InnerCayleyCLM Nc g fabc) | (z : ℂ) = 1} = 0
    simpa only [ymK0InnerCayleyCLM, ymK0InnerCayley_isStarNormal] using
      cayley_spectralMeasure_singleton_one_eq_zero T φ
  have hE_ae : ∀ᵐ z : spectrum ℂ C ∂(spectralMeasure C hC φ),
      ymK0InnerEnergy (Nc := Nc) (g := g) (fabc := fabc) z = μ := by
    filter_upwards [compl_mem_ae_iff.mpr hnullE] with z hz
    simpa using hz
  have h1_ae : ∀ᵐ z : spectrum ℂ C ∂(spectralMeasure C hC φ), (z : ℂ) ≠ 1 := by
    filter_upwards [compl_mem_ae_iff.mpr hnull1] with z hz
    exact hz
  have hgg_ae : ∀ᵐ z : spectrum ℂ C ∂(spectralMeasure C hC φ), gg z = 0 := by
    filter_upwards [hE_ae, h1_ae] with z hzE hz1
    have hCunit : C ∈ unitary (L2d (3 * Nc) →L[ℂ] L2d (3 * Nc)) := by
      rw [hCdef]
      exact cayley_mem_unitary T
    have hnorm : ‖(z : ℂ)‖ = 1 := spectrum.norm_eq_one_of_unitary hCunit z.2
    have hz_eq := cayleyInv_eq_of_norm_one_k0 hnorm hz1
    have hz_eq' : (z : ℂ) = zμ := by
      have hzE' : (cayleyInv (z : ℂ)).re = μ := hzE
      rw [hzE'] at hz_eq
      exact hz_eq
    simp [gg, coordFn, hz_eq']
  have hnorm_cfc : ‖cfcHom hC gg φ‖ =
      ‖ContinuousMap.toLp 2 (spectralMeasure C hC φ) ℂ gg‖ :=
    norm_cfcHom_apply C hC φ gg
  have hsq : ‖cfcHom hC gg φ‖ ^ 2 =
      ∫ z : spectrum ℂ C, ‖gg z‖ ^ 2 ∂(spectralMeasure C hC φ) := by
    rw [hnorm_cfc]
    calc ‖ContinuousMap.toLp 2 (spectralMeasure C hC φ) ℂ gg‖ ^ 2
        = ∫ x, ‖((ContinuousMap.toLp 2 (spectralMeasure C hC φ) ℂ gg :
            spectrum ℂ C → ℂ) x)‖ ^ 2
            ∂(spectralMeasure C hC φ) :=
          BookProof.ChapterPvmCyclicUnitary.lp2_norm_sq_eq_integral
            (spectralMeasure C hC φ)
            (ContinuousMap.toLp 2 (spectralMeasure C hC φ) ℂ gg)
      _ = ∫ z, ‖gg z‖ ^ 2 ∂(spectralMeasure C hC φ) := by
          refine integral_congr_ae ?_
          filter_upwards [ContinuousMap.coeFn_toLp (p := 2)
            (spectralMeasure C hC φ) (𝕜 := ℂ) gg] with z hz
          rw [hz]
  have hint : Integrable (fun z : spectrum ℂ C => ‖gg z‖ ^ 2)
      (spectralMeasure C hC φ) := by
    refine MeasureTheory.Integrable.of_bound
      (gg.continuous.measurable.norm.pow_const 2).aestronglyMeasurable (‖gg‖ ^ 2)
      (Filter.Eventually.of_forall fun z => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hle : ‖gg z‖ ≤ ‖gg‖ := gg.norm_coe_le_norm z
    nlinarith [norm_nonneg (gg z), norm_nonneg ‖gg‖]
  have hzero_int : ∫ z : spectrum ℂ C, ‖gg z‖ ^ 2
      ∂(spectralMeasure C hC φ) = 0 := by
    refine (integral_eq_zero_iff_of_nonneg (fun z => sq_nonneg _) hint).mpr ?_
    filter_upwards [hgg_ae] with z hz
    simp [hz]
  have hnorm_zero : ‖cfcHom hC gg φ‖ = 0 := by
    have hsq0 : ‖cfcHom hC gg φ‖ ^ 2 = 0 := by rw [hsq, hzero_int]
    exact eq_zero_of_pow_eq_zero hsq0
  have hcfc_apply : cfcHom hC gg φ = 0 := norm_eq_zero.mp hnorm_zero
  have hconst_apply : cfcHom hC (ContinuousMap.const (spectrum ℂ C) zμ) =
      zμ • (1 : L2d (3 * Nc) →L[ℂ] L2d (3 * Nc)) := by
    rw [show ContinuousMap.const (spectrum ℂ C) zμ =
        zμ • (1 : C(spectrum ℂ C, ℂ)) by ext z; simp, map_smul, map_one]
  have hcoord : cfcHom hC (coordFn C) = C :=
    cfcHom_coordFn (T := C) (hT := hC)
  have hsubmap : cfcHom hC (coordFn C - ContinuousMap.const (spectrum ℂ C) zμ) =
      cfcHom hC (coordFn C) - cfcHom hC (ContinuousMap.const (spectrum ℂ C) zμ) :=
    map_sub (cfcHom hC) _ _
  have hcoordinate : cfcHom hC gg =
      C - zμ • (1 : L2d (3 * Nc) →L[ℂ] L2d (3 * Nc)) :=
    hsubmap.trans (by rw [hcoord, hconst_apply])
  have hCφ : C φ = zμ • φ := by
    have h0 := hcfc_apply
    rw [hcoordinate] at h0
    have hsub := sub_eq_zero.mp h0
    simpa [ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.one_apply] using hsub
  have hCφ' : ymK0InnerCayleyCLM Nc g fabc φ = zμ • φ := by
    rw [← hCdef]
    exact hCφ
  simpa [zμ] using hCφ'

set_option maxHeartbeats 800000 in
-- the resolvent reconstruction inverts the Cayley eigenvalue at the real energy μ
/-- **A Cayley eigenvector at the image of `μ` is a Friedrichs eigenvector at `μ`.** -/
private lemma ymK0Inner_res_eigen_of_cayley (Nc : ℕ) (g : ℝ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) {μ : ℝ} (φ : L2d (3 * Nc))
    (hφ : ymK0InnerCayleyCLM Nc g fabc φ =
      (((μ : ℂ) - Complex.I) / ((μ : ℂ) + Complex.I)) • φ) :
    ∃ ψ : (ymK0InnerFriedrichsUSA Nc g fabc).domain,
      (ψ : L2d (3 * Nc)) = φ ∧
      (ymK0InnerFriedrichsUSA Nc g fabc).op ψ = (μ : ℂ) • φ := by
  let T := ymK0InnerFriedrichsUSA Nc g fabc
  let zμ : ℂ := ((μ : ℂ) - Complex.I) / ((μ : ℂ) + Complex.I)
  have hden : ((μ : ℂ) + Complex.I) ≠ 0 := by
    intro h
    have him := congrArg Complex.im h
    simp at him
  have h2I : (2 * Complex.I : ℂ) ≠ 0 := by simp [Complex.I_ne_zero]
  have hz1 : zμ ≠ 1 := by
    intro h
    have h1 : (μ : ℂ) - Complex.I = (μ : ℂ) + Complex.I := by
      have hm := congrArg (fun w => w * ((μ : ℂ) + Complex.I)) h
      dsimp [zμ] at hm
      rw [div_mul_cancel₀ _ hden, one_mul] at hm
      exact hm
    have him := congrArg Complex.im h1
    simp at him
    norm_num at him
  have hV : cayley T φ = zμ • φ := by
    simpa [T, zμ, ymK0InnerCayleyCLM, cayleyCLM_apply] using hφ
  let w : T.domain := T.res (-1) φ
  let c : ℂ := (2 * Complex.I)⁻¹ * (1 - zμ)
  have hc_eq : c = ((μ : ℂ) + Complex.I)⁻¹ := by
    dsimp only [c, zμ]
    field_simp [hden, h2I]
    ring
  have hc : c ≠ 0 := by
    rw [hc_eq]
    exact inv_ne_zero hden
  have hw : (w : L2d (3 * Nc)) = c • φ := by
    have hres := res_neg_one_eq_cayley T φ
    have hdiff : φ - cayley T φ = (1 - zμ) • φ := by
      rw [hV, sub_smul, one_smul]
    calc (w : L2d (3 * Nc))
        = (2 * Complex.I)⁻¹ • (φ - cayley T φ) := hres
      _ = (2 * Complex.I)⁻¹ • ((1 - zμ) • φ) := by rw [hdiff]
      _ = c • φ := by rw [smul_smul]
  let x : T.domain := c⁻¹ • w
  have hx : (x : L2d (3 * Nc)) = φ := by
    dsimp only [x]
    rw [Submodule.coe_smul, hw, smul_smul, inv_mul_cancel₀ hc, one_smul]
  have hop_w : T.op w = φ + (((-1 : ℝ) : ℂ) * Complex.I) • (w : L2d (3 * Nc)) :=
    T.op_res (by norm_num : (-1 : ℝ) ≠ 0) φ
  have hscalar : c⁻¹ * (1 + (((-1 : ℝ) : ℂ) * Complex.I) * c) = (μ : ℂ) := by
    rw [hc_eq, inv_inv]
    push_cast
    field_simp [hden]
    ring
  have hop_x : T.op x = (μ : ℂ) • φ := by
    calc T.op x = c⁻¹ • T.op w := by
          dsimp only [x]
          rw [map_smul]
      _ = c⁻¹ • (φ + (((-1 : ℝ) : ℂ) * Complex.I) • (w : L2d (3 * Nc))) := by
          rw [hop_w]
      _ = c⁻¹ • (φ + (((-1 : ℝ) : ℂ) * Complex.I) • (c • φ)) := by rw [hw]
      _ = (μ : ℂ) • φ := by
          rw [← hscalar]
          module
  exact ⟨x, hx, hop_x⟩

private lemma ymK0Inner_op_eigen_of_cayley (Nc : ℕ) (g : ℝ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) {μ : ℝ}
    (ψ : (ymK0InnerFriedrichsUSA Nc g fabc).domain)
    (hψ : ymK0InnerCayleyCLM Nc g fabc (ψ : L2d (3 * Nc)) =
      (((μ : ℂ) - Complex.I) / ((μ : ℂ) + Complex.I)) • (ψ : L2d (3 * Nc))) :
    (ymK0InnerFriedrichsUSA Nc g fabc).op ψ =
      (μ : ℂ) • (ψ : L2d (3 * Nc)) := by
  obtain ⟨x, hxcoe, hopx⟩ :=
    ymK0Inner_res_eigen_of_cayley Nc g fabc (ψ : L2d (3 * Nc)) hψ
  have hxeq : x = ψ := Subtype.ext hxcoe
  rw [hxeq] at hopx
  exact hopx

set_option maxHeartbeats 10000000 in
-- the singleton estimate instantiates the Cayley spectral model on the k = 0 space
/-- **The `k = 0` inner PVM ground-energy projection fixes its eigenvector**: if
`ψ` is an eigenvector of the inner Friedrichs realization at energy `μ`, then the
spectral projection `p {μ}` fixes `ψ`. -/
theorem ymK0InnerPvm_singleton_ground_eq_self (Nc : ℕ) (g : ℝ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ)
    (ψ : (ymK0InnerFriedrichsUSA Nc g fabc).domain) {μ : ℝ}
    (hψ : (ymK0InnerFriedrichsUSA Nc g fabc).op ψ =
      (μ : ℂ) • (ψ : L2d (3 * Nc))) :
    (ymK0InnerPvm Nc g fabc).p ({μ} : Set ℝ) (ψ : L2d (3 * Nc)) =
      (ψ : L2d (3 * Nc)) := by
  set C : L2d (3 * Nc) →L[ℂ] L2d (3 * Nc) := ymK0InnerCayleyCLM Nc g fabc with hCdef
  have hC : IsStarNormal C := by
    rw [hCdef]
    exact ymK0InnerCayley_isStarNormal Nc g fabc
  let zμ : ℂ := ((μ : ℂ) - Complex.I) / ((μ : ℂ) + Complex.I)
  have hcay : C (ψ : L2d (3 * Nc)) = zμ • (ψ : L2d (3 * Nc)) := by
    rw [hCdef]
    exact ymK0InnerCayley_eigen_of_ground Nc g fabc ψ hψ
  let gg : C(spectrum ℂ C, ℂ) := coordFn C - ContinuousMap.const (spectrum ℂ C) zμ
  have hgg_apply : ∀ z : spectrum ℂ C, gg z = (z : ℂ) - zμ := by
    intro z
    simp [gg, coordFn]
  have hconst_apply : cfcHom hC (ContinuousMap.const (spectrum ℂ C) zμ) =
      zμ • (1 : L2d (3 * Nc) →L[ℂ] L2d (3 * Nc)) := by
    rw [show ContinuousMap.const (spectrum ℂ C) zμ =
        zμ • (1 : C(spectrum ℂ C, ℂ)) by ext z; simp, map_smul, map_one]
  have hcoord : cfcHom hC (coordFn C) = C :=
    cfcHom_coordFn (T := C) (hT := hC)
  have hsubmap : cfcHom hC (coordFn C - ContinuousMap.const (spectrum ℂ C) zμ) =
      cfcHom hC (coordFn C) - cfcHom hC (ContinuousMap.const (spectrum ℂ C) zμ) :=
    map_sub (cfcHom hC) _ _
  have hcoordinate : cfcHom hC (coordFn C - ContinuousMap.const (spectrum ℂ C) zμ) =
      C - zμ • (1 : L2d (3 * Nc) →L[ℂ] L2d (3 * Nc)) :=
    hsubmap.trans (by rw [hcoord, hconst_apply])
  have hcfc_apply : cfcHom hC gg (ψ : L2d (3 * Nc)) = 0 := by
    have hgg_eq : gg = coordFn C - ContinuousMap.const (spectrum ℂ C) zμ := rfl
    rw [hgg_eq, hcoordinate, ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.smul_apply, ContinuousLinearMap.one_apply, hcay, sub_self]
  have hnorm_cfc : ‖cfcHom hC gg (ψ : L2d (3 * Nc))‖ =
      ‖ContinuousMap.toLp 2 (spectralMeasure C hC (ψ : L2d (3 * Nc))) ℂ gg‖ :=
    norm_cfcHom_apply C hC (ψ : L2d (3 * Nc)) gg
  have hsq : ‖cfcHom hC gg (ψ : L2d (3 * Nc))‖ ^ 2 =
      ∫ z : spectrum ℂ C, ‖gg z‖ ^ 2
        ∂(spectralMeasure C hC (ψ : L2d (3 * Nc))) := by
    rw [hnorm_cfc]
    calc ‖ContinuousMap.toLp 2 (spectralMeasure C hC (ψ : L2d (3 * Nc))) ℂ gg‖ ^ 2
        = ∫ x, ‖((ContinuousMap.toLp 2 (spectralMeasure C hC (ψ : L2d (3 * Nc))) ℂ gg :
            spectrum ℂ C → ℂ) x)‖ ^ 2
            ∂(spectralMeasure C hC (ψ : L2d (3 * Nc))) :=
          BookProof.ChapterPvmCyclicUnitary.lp2_norm_sq_eq_integral
            (spectralMeasure C hC (ψ : L2d (3 * Nc)))
            (ContinuousMap.toLp 2 (spectralMeasure C hC (ψ : L2d (3 * Nc))) ℂ gg)
      _ = ∫ z, ‖gg z‖ ^ 2
            ∂(spectralMeasure C hC (ψ : L2d (3 * Nc))) := by
          refine integral_congr_ae ?_
          filter_upwards [ContinuousMap.coeFn_toLp (p := 2)
            (spectralMeasure C hC (ψ : L2d (3 * Nc))) (𝕜 := ℂ) gg] with z hz
          rw [hz]
  have hint : Integrable (fun z : spectrum ℂ C => ‖gg z‖ ^ 2)
      (spectralMeasure C hC (ψ : L2d (3 * Nc))) := by
    refine MeasureTheory.Integrable.of_bound
      (gg.continuous.measurable.norm.pow_const 2).aestronglyMeasurable (‖gg‖ ^ 2)
      (Filter.Eventually.of_forall fun z => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hle : ‖gg z‖ ≤ ‖gg‖ := gg.norm_coe_le_norm z
    nlinarith [norm_nonneg (gg z), norm_nonneg ‖gg‖]
  have hzero_int : ∫ z : spectrum ℂ C, ‖gg z‖ ^ 2
      ∂(spectralMeasure C hC (ψ : L2d (3 * Nc))) = 0 := by
    rw [← hsq, hcfc_apply, norm_zero, zero_pow two_ne_zero]
  have hgg_ae : ∀ᵐ z : spectrum ℂ C
      ∂(spectralMeasure C hC (ψ : L2d (3 * Nc))), gg z = 0 := by
    have h0ae := (integral_eq_zero_iff_of_nonneg (fun z => sq_nonneg _) hint).mp hzero_int
    filter_upwards [h0ae] with z hz
    exact norm_eq_zero.mp (eq_zero_of_pow_eq_zero hz)
  have hnullC : spectralMeasure C hC (ψ : L2d (3 * Nc)) {z : spectrum ℂ C | gg z ≠ 0} = 0 :=
    ae_iff.mp hgg_ae
  let eC : spectrum ℂ C → ℝ := fun z => (cayleyInv (z : ℂ)).re
  have hnullE : spectralMeasure C hC (ψ : L2d (3 * Nc))
      (eC ⁻¹' ({μ} : Set ℝ)ᶜ) = 0 := by
    refine measure_mono_null ?_ hnullC
    intro z hz
    simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_singleton_iff] at hz
    simp only [Set.mem_setOf_eq]
    intro hg0
    apply hz
    have hzeq : (z : ℂ) = zμ := by
      have hsub : (z : ℂ) - zμ = 0 := by
        rw [← hgg_apply z]
        exact hg0
      exact sub_eq_zero.mp hsub
    change (cayleyInv (z : ℂ)).re = μ
    rw [hzeq, cayleyInv_zmu_k0]
    simp
  have hnullE' : spectralMeasure (ymK0InnerCayleyCLM Nc g fabc)
      (ymK0InnerCayley_isStarNormal Nc g fabc) (ψ : L2d (3 * Nc))
      (ymK0InnerEnergy (Nc := Nc) (g := g) (fabc := fabc) ⁻¹' ({μ} : Set ℝ)ᶜ) = 0 := by
    subst C
    simpa [ymK0InnerEnergy, eC] using hnullE
  have hpvm : pvmMeasure (ymK0InnerPvm Nc g fabc) (ψ : L2d (3 * Nc))
      ({μ} : Set ℝ)ᶜ = 0 := by
    rw [pvmMeasure_ymK0InnerPvm,
      Measure.map_apply (measurable_ymK0InnerEnergy Nc g fabc)
        (measurableSet_singleton μ).compl]
    exact hnullE'
  have hmeas0 : MeasurableSet ({μ} : Set ℝ) := measurableSet_singleton μ
  have hmeasC : MeasurableSet ({μ} : Set ℝ)ᶜ := hmeas0.compl
  have hcompl : (ymK0InnerPvm Nc g fabc).p ({μ} : Set ℝ)ᶜ (ψ : L2d (3 * Nc)) = 0 :=
    (pvmMeasure_eq_zero_iff (ymK0InnerPvm Nc g fabc) (ψ : L2d (3 * Nc)) hmeasC).mp hpvm
  have hsplit : (ymK0InnerPvm Nc g fabc).p ({μ} : Set ℝ) (ψ : L2d (3 * Nc)) +
      (ymK0InnerPvm Nc g fabc).p ({μ} : Set ℝ)ᶜ (ψ : L2d (3 * Nc)) =
      (ψ : L2d (3 * Nc)) := by
    rw [← Pvm.add_of_disjoint (ymK0InnerPvm Nc g fabc) hmeas0 hmeasC disjoint_compl_right,
      Set.union_compl_self, (ymK0InnerPvm Nc g fabc).univ]
  rw [hcompl, add_zero] at hsplit
  exact hsplit

/-- **A minimizer of the `k = 0` inner form gap is fixed by the ground-energy
spectral projection.** -/
theorem ymK0InnerPvm_ground_minimizer_eq_self (Nc : ℕ) (g : ℝ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) {μ : ℝ}
    (hgap : HasK0InnerFriedrichsFormGap Nc g fabc μ)
    (ψ : (ymK0InnerFriedrichsUSA Nc g fabc).domain)
    (hψnorm : ‖(ψ : L2d (3 * Nc))‖ = 1)
    (hψgap : quadForm (ymK0InnerFriedrichsUSA Nc g fabc).op ψ = μ) :
    (ymK0InnerPvm Nc g fabc).p ({μ} : Set ℝ) (ψ : L2d (3 * Nc)) =
      (ψ : L2d (3 * Nc)) :=
  ymK0InnerPvm_singleton_ground_eq_self Nc g fabc ψ
    (ymK0Inner_ground_state_of_minimizer Nc g fabc hgap ψ hψnorm hψgap)

/-- **A minimizer makes the `k = 0` inner ground-energy spectral projection nonzero.** -/
theorem ymK0InnerPvm_ground_minimizer_ne_zero (Nc : ℕ) (g : ℝ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) {μ : ℝ}
    (hgap : HasK0InnerFriedrichsFormGap Nc g fabc μ)
    (ψ : (ymK0InnerFriedrichsUSA Nc g fabc).domain)
    (hψnorm : ‖(ψ : L2d (3 * Nc))‖ = 1)
    (hψgap : quadForm (ymK0InnerFriedrichsUSA Nc g fabc).op ψ = μ) :
    (ymK0InnerPvm Nc g fabc).p ({μ} : Set ℝ) ≠ 0 := by
  have hfix := ymK0InnerPvm_ground_minimizer_eq_self Nc g fabc hgap ψ hψnorm hψgap
  intro hzero
  have hψzero : (ψ : L2d (3 * Nc)) = 0 := by
    rw [← hfix, hzero, ContinuousLinearMap.zero_apply]
  have hnorm0 : ‖(ψ : L2d (3 * Nc))‖ = 0 := by rw [hψzero, norm_zero]
  linarith

/-- **The ground-energy projection characterizes eigenvectors**: for `ψ` in the
`k = 0` inner Friedrichs domain, `p {μ} ψ = ψ` holds exactly when `ψ` is an
eigenvector at energy `μ`. -/
theorem ymK0InnerPvm_singleton_eq_self_iff_eigen (Nc : ℕ) (g : ℝ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) {μ : ℝ}
    (ψ : (ymK0InnerFriedrichsUSA Nc g fabc).domain) :
    (ymK0InnerPvm Nc g fabc).p ({μ} : Set ℝ) (ψ : L2d (3 * Nc)) =
        (ψ : L2d (3 * Nc)) ↔
      (ymK0InnerFriedrichsUSA Nc g fabc).op ψ =
        (μ : ℂ) • (ψ : L2d (3 * Nc)) := by
  constructor
  · intro hfix
    exact ymK0Inner_op_eigen_of_cayley Nc g fabc ψ
      (ymK0Inner_cayley_eigen_of_pvm_fix Nc g fabc (ψ : L2d (3 * Nc)) hfix)
  · intro hop
    exact ymK0InnerPvm_singleton_ground_eq_self Nc g fabc ψ hop

/-- **Every fixed vector of the ground-energy PVM projection is an eigenvector**:
if `p {μ} φ = φ`, then `φ` lies in the inner Friedrichs domain and is an
eigenvector at energy `μ`. -/
theorem ymK0InnerPvm_singleton_range_eigen (Nc : ℕ) (g : ℝ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) {μ : ℝ} (φ : L2d (3 * Nc))
    (hφ : (ymK0InnerPvm Nc g fabc).p ({μ} : Set ℝ) φ = φ) :
    ∃ ψ : (ymK0InnerFriedrichsUSA Nc g fabc).domain,
      (ψ : L2d (3 * Nc)) = φ ∧
      (ymK0InnerFriedrichsUSA Nc g fabc).op ψ = (μ : ℂ) • φ :=
  ymK0Inner_res_eigen_of_cayley Nc g fabc φ
    (ymK0Inner_cayley_eigen_of_pvm_fix Nc g fabc φ hφ)

/-- The `k = 0` inner Friedrichs realization has a **simple** ground eigenstate at
energy `μ`: the eigenvalue `μ` has a unit eigenvector, and every `μ`-eigenvector is
a scalar multiple of it. -/
def HasK0InnerSimpleGroundState (Nc : ℕ) (g : ℝ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) (μ : ℝ) : Prop :=
  ∃ ψ : (ymK0InnerFriedrichsUSA Nc g fabc).domain,
    ‖(ψ : L2d (3 * Nc))‖ = 1 ∧
    (ymK0InnerFriedrichsUSA Nc g fabc).op ψ =
      (μ : ℂ) • (ψ : L2d (3 * Nc)) ∧
    ∀ φ : (ymK0InnerFriedrichsUSA Nc g fabc).domain,
      (ymK0InnerFriedrichsUSA Nc g fabc).op φ =
        (μ : ℂ) • (φ : L2d (3 * Nc)) →
      ∃ c : ℂ, (φ : L2d (3 * Nc)) = c • (ψ : L2d (3 * Nc))

set_option maxHeartbeats 10000000 in
-- the rank-one statement instantiates the inner product on the k = 0 space
/-- **Rank-one ground-energy projection under a simple ground state**: if the
`k = 0` inner realization has a simple unit ground eigenvector `ψ` at energy `μ`,
then `p {μ}` is the rank-one projection `φ ↦ ⟪ψ, φ⟫ ψ`. -/
theorem ymK0InnerPvm_eq_inner_smul_of_simple_ground (Nc : ℕ) (g : ℝ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) {μ : ℝ}
    (ψ : (ymK0InnerFriedrichsUSA Nc g fabc).domain)
    (hψnorm : ‖(ψ : L2d (3 * Nc))‖ = 1)
    (hψeig : (ymK0InnerFriedrichsUSA Nc g fabc).op ψ =
      (μ : ℂ) • (ψ : L2d (3 * Nc)))
    (hsimple : ∀ φ : (ymK0InnerFriedrichsUSA Nc g fabc).domain,
      (ymK0InnerFriedrichsUSA Nc g fabc).op φ =
        (μ : ℂ) • (φ : L2d (3 * Nc)) →
      ∃ c : ℂ, (φ : L2d (3 * Nc)) = c • (ψ : L2d (3 * Nc)))
    (φ : L2d (3 * Nc)) :
    (ymK0InnerPvm Nc g fabc).p ({μ} : Set ℝ) φ =
      (inner ℂ (ψ : L2d (3 * Nc)) φ : ℂ) • (ψ : L2d (3 * Nc)) := by
  let P := ymK0InnerPvm Nc g fabc
  let T := ymK0InnerFriedrichsUSA Nc g fabc
  have hmeas : MeasurableSet ({μ} : Set ℝ) := measurableSet_singleton μ
  have hψfix : P.p ({μ} : Set ℝ) (ψ : L2d (3 * Nc)) = (ψ : L2d (3 * Nc)) :=
    ymK0InnerPvm_singleton_ground_eq_self Nc g fabc ψ hψeig
  have hidem : P.p ({μ} : Set ℝ) (P.p ({μ} : Set ℝ) φ) = P.p ({μ} : Set ℝ) φ :=
    P.idem hmeas φ
  obtain ⟨x, hxcoe, hxop⟩ :=
    ymK0InnerPvm_singleton_range_eigen Nc g fabc (P.p ({μ} : Set ℝ) φ) hidem
  have hxop' : T.op x = (μ : ℂ) • (x : L2d (3 * Nc)) := by
    simpa [hxcoe] using hxop
  obtain ⟨c, hc⟩ := hsimple x hxop'
  have hpsmul : P.p ({μ} : Set ℝ) φ = c • (ψ : L2d (3 * Nc)) := by
    rw [← hxcoe]
    exact hc
  have hc_eq : c = (inner ℂ (ψ : L2d (3 * Nc)) φ : ℂ) := by
    have hs := P.symm hmeas (ψ : L2d (3 * Nc)) φ
    rw [hψfix] at hs
    have hinner : (inner ℂ (ψ : L2d (3 * Nc)) (P.p ({μ} : Set ℝ) φ) : ℂ) = c := by
      rw [hpsmul, inner_smul_right, inner_self_eq_norm_sq_to_K, hψnorm]
      norm_num
    exact (hs.trans hinner).symm
  rw [hpsmul, hc_eq]

set_option maxHeartbeats 2000000 in
-- the rank-one existence statement unfolds the simple-ground-state predicate
/-- **Rank-one ground-energy projection from a simple ground state predicate.** -/
theorem ymK0InnerPvm_rank_one_of_simple (Nc : ℕ) (g : ℝ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) {μ : ℝ}
    (hsimple : HasK0InnerSimpleGroundState Nc g fabc μ) :
    ∃ ψ : (ymK0InnerFriedrichsUSA Nc g fabc).domain,
      ‖(ψ : L2d (3 * Nc))‖ = 1 ∧
      (ymK0InnerFriedrichsUSA Nc g fabc).op ψ =
        (μ : ℂ) • (ψ : L2d (3 * Nc)) ∧
      ∀ φ : L2d (3 * Nc),
        (ymK0InnerPvm Nc g fabc).p ({μ} : Set ℝ) φ =
          (inner ℂ (ψ : L2d (3 * Nc)) φ : ℂ) • (ψ : L2d (3 * Nc)) := by
  obtain ⟨ψ, hψnorm, hψeig, huniq⟩ := hsimple
  exact ⟨ψ, hψnorm, hψeig, fun φ =>
    ymK0InnerPvm_eq_inner_smul_of_simple_ground Nc g fabc ψ hψnorm hψeig
      (fun φ' hφ' => huniq φ' hφ') φ⟩

set_option maxHeartbeats 2000000 in
-- the range characterization unfolds the k = 0 singleton-energy PVM projection
/-- **The range of the ground-energy projection under a simple ground state** is
exactly the one-dimensional span of the simple ground eigenvector. -/
theorem ymK0InnerPvm_simple_ground_range_eq_span (Nc : ℕ) (g : ℝ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) {μ : ℝ}
    (hsimple : HasK0InnerSimpleGroundState Nc g fabc μ) :
    ∃ ψ : (ymK0InnerFriedrichsUSA Nc g fabc).domain,
      ‖(ψ : L2d (3 * Nc))‖ = 1 ∧
      (ymK0InnerFriedrichsUSA Nc g fabc).op ψ =
        (μ : ℂ) • (ψ : L2d (3 * Nc)) ∧
      ∀ φ : L2d (3 * Nc),
        (ymK0InnerPvm Nc g fabc).p ({μ} : Set ℝ) φ = φ ↔
          ∃ c : ℂ, φ = c • (ψ : L2d (3 * Nc)) := by
  obtain ⟨ψ, hψnorm, hψeig, huniq⟩ := hsimple
  refine ⟨ψ, hψnorm, hψeig, fun φ => ?_⟩
  have hformula := ymK0InnerPvm_eq_inner_smul_of_simple_ground Nc g fabc
    ψ hψnorm hψeig huniq φ
  have hψfix := ymK0InnerPvm_singleton_ground_eq_self Nc g fabc ψ hψeig
  constructor
  · intro hfix
    refine ⟨inner ℂ (ψ : L2d (3 * Nc)) φ, ?_⟩
    calc φ = (ymK0InnerPvm Nc g fabc).p ({μ} : Set ℝ) φ := hfix.symm
      _ = (inner ℂ (ψ : L2d (3 * Nc)) φ : ℂ) • (ψ : L2d (3 * Nc)) := hformula
  · rintro ⟨c, rfl⟩
    rw [map_smul, hψfix]

set_option maxHeartbeats 2000000 in
-- the zero characterization unfolds the k = 0 singleton-energy PVM projection
/-- **Orthogonal complement of the simple ground state is killed by the
ground-energy projection.** -/
theorem ymK0InnerPvm_simple_ground_apply_eq_zero_iff (Nc : ℕ) (g : ℝ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) {μ : ℝ}
    (hsimple : HasK0InnerSimpleGroundState Nc g fabc μ) :
    ∃ ψ : (ymK0InnerFriedrichsUSA Nc g fabc).domain,
      ‖(ψ : L2d (3 * Nc))‖ = 1 ∧
      (ymK0InnerFriedrichsUSA Nc g fabc).op ψ =
        (μ : ℂ) • (ψ : L2d (3 * Nc)) ∧
      ∀ φ : L2d (3 * Nc),
        (ymK0InnerPvm Nc g fabc).p ({μ} : Set ℝ) φ = 0 ↔
          inner ℂ (ψ : L2d (3 * Nc)) φ = 0 := by
  obtain ⟨ψ, hψnorm, hψeig, huniq⟩ := hsimple
  have hψne : (ψ : L2d (3 * Nc)) ≠ 0 := by
    intro hzero
    have hzero' : ‖(ψ : L2d (3 * Nc))‖ = 0 := by rw [hzero, norm_zero]
    linarith
  refine ⟨ψ, hψnorm, hψeig, fun φ => ?_⟩
  have hformula := ymK0InnerPvm_eq_inner_smul_of_simple_ground Nc g fabc
    ψ hψnorm hψeig huniq φ
  constructor
  · intro hzero
    rw [hformula] at hzero
    rcases smul_eq_zero.mp hzero with hc | hψ
    · exact hc
    · exact absurd hψ hψne
  · intro hinner
    rw [hformula, hinner]
    simp

set_option maxHeartbeats 2000000 in
-- the excited-support statement combines the PVM gap projection and simple ground state
/-- **Excited states orthogonal to a simple ground state sit above the ground
energy.**  If the `k = 0` inner realization has form gap `μ > 0` and a simple
ground eigenstate at `μ`, then every vector orthogonal to that eigenstate is
fixed by the spectral projection onto `(μ, ∞)`. -/
theorem ymK0InnerPvm_simple_ground_excited_support (Nc : ℕ) (g : ℝ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) {μ : ℝ} (hμ : 0 < μ)
    (hgap : HasK0InnerFriedrichsFormGap Nc g fabc μ)
    (hsimple : HasK0InnerSimpleGroundState Nc g fabc μ) :
    ∃ ψ : (ymK0InnerFriedrichsUSA Nc g fabc).domain,
      ‖(ψ : L2d (3 * Nc))‖ = 1 ∧
      (ymK0InnerFriedrichsUSA Nc g fabc).op ψ =
        (μ : ℂ) • (ψ : L2d (3 * Nc)) ∧
      ∀ φ : L2d (3 * Nc),
        inner ℂ (ψ : L2d (3 * Nc)) φ = 0 →
          (ymK0InnerPvm Nc g fabc).p (Set.Ioi μ) φ = φ := by
  obtain ⟨ψ, hψnorm, hψeig, huniq⟩ := hsimple
  refine ⟨ψ, hψnorm, hψeig, fun φ horth => ?_⟩
  let P := ymK0InnerPvm Nc g fabc
  have hsing : P.p ({μ} : Set ℝ) φ = 0 := by
    have hformula := ymK0InnerPvm_eq_inner_smul_of_simple_ground Nc g fabc
      ψ hψnorm hψeig huniq φ
    rw [hformula, horth]
    simp
  have hIio : P.p (Set.Iio μ) φ = 0 := by
    have h := ymK0InnerPvm_Iio_gap_eq_zero Nc g fabc hμ hgap
    exact congrArg (fun L : L2d (3 * Nc) →L[ℂ] L2d (3 * Nc) => L φ) h
  have hunion1 : Set.Iic μ = Set.Iio μ ∪ ({μ} : Set ℝ) := by
    ext x
    simp only [Set.mem_Iic, Set.mem_union, Set.mem_Iio, Set.mem_singleton_iff]
    constructor
    · intro hx
      rcases lt_or_eq_of_le hx with hlt | heq
      · exact Or.inl hlt
      · exact Or.inr heq
    · rintro (hlt | heq)
      · exact le_of_lt hlt
      · rw [heq]
  have hdisj1 : Disjoint (Set.Iio μ) ({μ} : Set ℝ) := by
    rw [Set.disjoint_iff_inter_eq_empty]
    ext x
    simp
  have hIic : P.p (Set.Iic μ) φ = 0 := by
    have hadd := P.add_of_disjoint measurableSet_Iio (measurableSet_singleton μ) hdisj1 φ
    rw [← hunion1, hIio, hsing, zero_add] at hadd
    exact hadd
  have hunion2 : Set.Iic μ ∪ Set.Ioi μ = (Set.univ : Set ℝ) := by
    ext x
    simp only [Set.mem_union, Set.mem_Iic, Set.mem_Ioi, Set.mem_univ, iff_true]
    exact le_or_gt x μ
  have hdisj2 : Disjoint (Set.Iic μ) (Set.Ioi μ) := by
    rw [Set.disjoint_iff_inter_eq_empty]
    ext x
    simp
  have hadd := P.add_of_disjoint measurableSet_Iic measurableSet_Ioi hdisj2 φ
  rw [hunion2, P.univ, hIic, zero_add] at hadd
  exact hadd.symm

set_option maxHeartbeats 2000000 in
-- the strict-gap statement combines the form gap with the simple ground state
/-- **Strict energy separation off a simple ground state.** If the `k = 0` inner
realization has form gap `μ` and a simple unit ground eigenvector `ψ` at `μ`, then
every nonzero Friedrichs-domain vector orthogonal to `ψ` has quadratic form strictly
above `μ ‖φ‖²`. -/
theorem ymK0Inner_simple_ground_strict_gap_off_ground (Nc : ℕ) (g : ℝ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) {μ : ℝ}
    (hgap : HasK0InnerFriedrichsFormGap Nc g fabc μ)
    (hsimple : HasK0InnerSimpleGroundState Nc g fabc μ) :
    ∃ ψ : (ymK0InnerFriedrichsUSA Nc g fabc).domain,
      ‖(ψ : L2d (3 * Nc))‖ = 1 ∧
      (ymK0InnerFriedrichsUSA Nc g fabc).op ψ =
        (μ : ℂ) • (ψ : L2d (3 * Nc)) ∧
      ∀ φ : (ymK0InnerFriedrichsUSA Nc g fabc).domain,
        inner ℂ (ψ : L2d (3 * Nc)) (φ : L2d (3 * Nc)) = 0 →
          (φ : L2d (3 * Nc)) ≠ 0 →
          μ * ‖(φ : L2d (3 * Nc))‖ ^ 2 <
            quadForm (ymK0InnerFriedrichsUSA Nc g fabc).op φ := by
  obtain ⟨ψ, hψnorm, hψeig, huniq⟩ := hsimple
  refine ⟨ψ, hψnorm, hψeig, fun φ horth hφne => ?_⟩
  refine lt_of_le_of_ne (hgap φ) (Ne.symm ?_)
  intro hφeq
  let T := ymK0InnerFriedrichsUSA Nc g fabc
  let n : ℝ := ‖(φ : L2d (3 * Nc))‖
  have hnpos : 0 < n := by
    rw [norm_pos_iff]
    exact hφne
  let η : T.domain := ((n⁻¹ : ℝ) : ℂ) • φ
  have hηcoe : (η : L2d (3 * Nc)) = ((n⁻¹ : ℝ) : ℂ) • (φ : L2d (3 * Nc)) := rfl
  have hηnorm : ‖(η : L2d (3 * Nc))‖ = 1 := by
    rw [hηcoe, norm_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hnpos)]
    simp only [n]
    exact inv_mul_cancel₀ (ne_of_gt hnpos)
  have hηgap : quadForm T.op η = μ := by
    change quadForm T.op (((n⁻¹ : ℝ) : ℂ) • φ) = μ
    rw [quadForm_real_smul', hφeq]
    change n⁻¹ ^ 2 * (μ * n ^ 2) = μ
    have hn2 : n ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt hnpos)
    field_simp [hn2]
  have hηeig : T.op η = (μ : ℂ) • (η : L2d (3 * Nc)) :=
    ymK0Inner_ground_state_of_minimizer Nc g fabc hgap η hηnorm hηgap
  obtain ⟨c, hc⟩ := huniq η hηeig
  have hinner0 : inner ℂ (ψ : L2d (3 * Nc)) (η : L2d (3 * Nc)) = 0 := by
    rw [hηcoe, inner_smul_right, horth, mul_zero]
  have hinnerc : inner ℂ (ψ : L2d (3 * Nc)) (η : L2d (3 * Nc)) = c := by
    rw [hc, inner_smul_right, inner_self_eq_norm_sq_to_K, hψnorm]
    norm_num
  have hc0 : c = 0 := by
    rw [← hinnerc, hinner0]
  have hηzero : (η : L2d (3 * Nc)) = 0 := by
    rw [hc, hc0, zero_smul]
  have hnorm0 : ‖(η : L2d (3 * Nc))‖ = 0 := by rw [hηzero, norm_zero]
  linarith

set_option maxHeartbeats 2000000 in
-- the uniqueness statement applies the simple ground state to two minimizers
/-- **Minimizer uniqueness up to phase.** Under a form gap `μ` and a simple ground
eigenstate at `μ`, any two unit minimizers of the `k = 0` inner quadratic form at
energy `μ` are proportional. -/
theorem ymK0Inner_minimizer_unique_up_to_phase (Nc : ℕ) (g : ℝ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) {μ : ℝ}
    (hgap : HasK0InnerFriedrichsFormGap Nc g fabc μ)
    (hsimple : HasK0InnerSimpleGroundState Nc g fabc μ)
    (ψ φ : (ymK0InnerFriedrichsUSA Nc g fabc).domain)
    (hψnorm : ‖(ψ : L2d (3 * Nc))‖ = 1)
    (hφnorm : ‖(φ : L2d (3 * Nc))‖ = 1)
    (hψgap : quadForm (ymK0InnerFriedrichsUSA Nc g fabc).op ψ = μ)
    (hφgap : quadForm (ymK0InnerFriedrichsUSA Nc g fabc).op φ = μ) :
    ∃ c : ℂ, (φ : L2d (3 * Nc)) = c • (ψ : L2d (3 * Nc)) := by
  obtain ⟨ψ₀, _, _, huniq₀⟩ := hsimple
  have hψeig := ymK0Inner_ground_state_of_minimizer Nc g fabc hgap ψ hψnorm hψgap
  have hφeig := ymK0Inner_ground_state_of_minimizer Nc g fabc hgap φ hφnorm hφgap
  obtain ⟨a, ha⟩ := huniq₀ ψ hψeig
  obtain ⟨b, hb⟩ := huniq₀ φ hφeig
  have ha_ne : a ≠ 0 := by
    intro ha0
    have hψ0 : (ψ : L2d (3 * Nc)) = 0 := by rw [ha, ha0, zero_smul]
    have hnorm0 : ‖(ψ : L2d (3 * Nc))‖ = 0 := by rw [hψ0, norm_zero]
    linarith
  refine ⟨b / a, ?_⟩
  rw [hb, ha, smul_smul]
  congr 1
  field_simp [ha_ne]

set_option maxHeartbeats 2000000 in
-- the converse characterization unwraps the rank-one projection formula
/-- **Rank-one ground projection iff simple ground state.** A unit `μ`-eigenvector
whose ground-energy projection is the rank-one map `φ ↦ ⟪ψ, φ⟫ ψ` gives a simple
ground state. -/
theorem ymK0Inner_simple_ground_of_rank_one (Nc : ℕ) (g : ℝ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) {μ : ℝ}
    (ψ : (ymK0InnerFriedrichsUSA Nc g fabc).domain)
    (hψnorm : ‖(ψ : L2d (3 * Nc))‖ = 1)
    (hψeig : (ymK0InnerFriedrichsUSA Nc g fabc).op ψ =
      (μ : ℂ) • (ψ : L2d (3 * Nc)))
    (hrank : ∀ φ : L2d (3 * Nc),
      (ymK0InnerPvm Nc g fabc).p ({μ} : Set ℝ) φ =
        (inner ℂ (ψ : L2d (3 * Nc)) φ : ℂ) • (ψ : L2d (3 * Nc))) :
    HasK0InnerSimpleGroundState Nc g fabc μ := by
  refine ⟨ψ, hψnorm, hψeig, fun φ hφeig => ?_⟩
  have hfix := ymK0InnerPvm_singleton_ground_eq_self Nc g fabc φ hφeig
  refine ⟨inner ℂ (ψ : L2d (3 * Nc)) (φ : L2d (3 * Nc)), ?_⟩
  calc (φ : L2d (3 * Nc))
      = (ymK0InnerPvm Nc g fabc).p ({μ} : Set ℝ) (φ : L2d (3 * Nc)) := hfix.symm
    _ = (inner ℂ (ψ : L2d (3 * Nc)) (φ : L2d (3 * Nc)) : ℂ) •
        (ψ : L2d (3 * Nc)) := hrank (φ : L2d (3 * Nc))

private lemma quadForm_eigen_eq_k0 (Nc : ℕ) (g : ℝ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) {μ : ℝ}
    (ψ : (ymK0InnerFriedrichsUSA Nc g fabc).domain)
    (hψnorm : ‖(ψ : L2d (3 * Nc))‖ = 1)
    (hψeig : (ymK0InnerFriedrichsUSA Nc g fabc).op ψ =
      (μ : ℂ) • (ψ : L2d (3 * Nc))) :
    quadForm (ymK0InnerFriedrichsUSA Nc g fabc).op ψ = μ := by
  have hinner : inner ℂ (ψ : L2d (3 * Nc)) (ψ : L2d (3 * Nc)) = (1 : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K, hψnorm]
    norm_num
  rw [quadForm, hψeig, inner_smul_right, hinner]
  simp

set_option maxHeartbeats 2000000 in
-- the excited-projection identity combines the gap projection with the rank-one formula
/-- **Excited spectral projection is the complement of the rank-one ground projection.**
If the `k = 0` inner realization has form gap `μ > 0` and a simple unit ground eigenvector
`ψ` at `μ`, then the spectral projection onto `(μ, ∞)` is
`φ ↦ φ - ⟪ψ, φ⟫ ψ`. -/
theorem ymK0InnerPvm_simple_ground_excited_projection_eq_sub (Nc : ℕ) (g : ℝ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) {μ : ℝ} (hμ : 0 < μ)
    (hgap : HasK0InnerFriedrichsFormGap Nc g fabc μ)
    (hsimple : HasK0InnerSimpleGroundState Nc g fabc μ) :
    ∃ ψ : (ymK0InnerFriedrichsUSA Nc g fabc).domain,
      ‖(ψ : L2d (3 * Nc))‖ = 1 ∧
      (ymK0InnerFriedrichsUSA Nc g fabc).op ψ =
        (μ : ℂ) • (ψ : L2d (3 * Nc)) ∧
      ∀ φ : L2d (3 * Nc),
        (ymK0InnerPvm Nc g fabc).p (Set.Ioi μ) φ =
          φ - (inner ℂ (ψ : L2d (3 * Nc)) φ : ℂ) • (ψ : L2d (3 * Nc)) := by
  obtain ⟨ψ, hψnorm, hψeig, huniq⟩ := hsimple
  refine ⟨ψ, hψnorm, hψeig, fun φ => ?_⟩
  let P := ymK0InnerPvm Nc g fabc
  have hsing : P.p ({μ} : Set ℝ) φ =
      (inner ℂ (ψ : L2d (3 * Nc)) φ : ℂ) • (ψ : L2d (3 * Nc)) :=
    ymK0InnerPvm_eq_inner_smul_of_simple_ground Nc g fabc
      ψ hψnorm hψeig huniq φ
  have hIio : P.p (Set.Iio μ) φ = 0 := by
    have h := ymK0InnerPvm_Iio_gap_eq_zero Nc g fabc hμ hgap
    exact congrArg (fun L : L2d (3 * Nc) →L[ℂ] L2d (3 * Nc) => L φ) h
  have hunion1 : Set.Iic μ = Set.Iio μ ∪ ({μ} : Set ℝ) := by
    ext x
    simp only [Set.mem_Iic, Set.mem_union, Set.mem_Iio, Set.mem_singleton_iff]
    constructor
    · intro hx
      rcases lt_or_eq_of_le hx with hlt | heq
      · exact Or.inl hlt
      · exact Or.inr heq
    · rintro (hlt | heq)
      · exact le_of_lt hlt
      · rw [heq]
  have hdisj1 : Disjoint (Set.Iio μ) ({μ} : Set ℝ) := by
    rw [Set.disjoint_iff_inter_eq_empty]
    ext x
    simp
  have hIic : P.p (Set.Iic μ) φ =
      (inner ℂ (ψ : L2d (3 * Nc)) φ : ℂ) • (ψ : L2d (3 * Nc)) := by
    have hadd := P.add_of_disjoint measurableSet_Iio (measurableSet_singleton μ) hdisj1 φ
    rw [← hunion1, hIio, hsing, zero_add] at hadd
    exact hadd
  have hunion2 : Set.Iic μ ∪ Set.Ioi μ = (Set.univ : Set ℝ) := by
    ext x
    simp only [Set.mem_union, Set.mem_Iic, Set.mem_Ioi, Set.mem_univ, iff_true]
    exact le_or_gt x μ
  have hdisj2 : Disjoint (Set.Iic μ) (Set.Ioi μ) := by
    rw [Set.disjoint_iff_inter_eq_empty]
    ext x
    simp
  have hadd := P.add_of_disjoint measurableSet_Iic measurableSet_Ioi hdisj2 φ
  rw [hunion2, P.univ, hIic] at hadd
  rw [eq_sub_iff_add_eq, add_comm]
  exact hadd.symm

set_option maxHeartbeats 2000000 in
-- the variational infimum statement reads the form gap and the simple ground eigenvector
/-- **Variational infimum at a simple ground state.** Under a form gap `μ` and a simple
unit ground eigenvector at `μ`, the infimum of the `k = 0` inner quadratic form over unit
Friedrichs-domain vectors equals `μ`. -/
theorem ymK0Inner_quadForm_inf_eq (Nc : ℕ) (g : ℝ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) {μ : ℝ}
    (hgap : HasK0InnerFriedrichsFormGap Nc g fabc μ)
    (hsimple : HasK0InnerSimpleGroundState Nc g fabc μ) :
    sInf {t : ℝ | ∃ y : (ymK0InnerFriedrichsUSA Nc g fabc).domain,
      ‖(y : L2d (3 * Nc))‖ = 1 ∧
        quadForm (ymK0InnerFriedrichsUSA Nc g fabc).op y = t} = μ := by
  let T := ymK0InnerFriedrichsUSA Nc g fabc
  obtain ⟨ψ, hψnorm, hψeig, _⟩ := hsimple
  have hψgap : quadForm T.op ψ = μ := quadForm_eigen_eq_k0 Nc g fabc ψ hψnorm hψeig
  have hbdd : BddBelow {t : ℝ | ∃ y : T.domain,
      ‖(y : L2d (3 * Nc))‖ = 1 ∧ quadForm T.op y = t} :=
    ⟨μ, by
      rintro t ⟨y, hy, rfl⟩
      simpa [hy] using hgap y⟩
  refine le_antisymm ?_ ?_
  · have hle : sInf {t : ℝ | ∃ y : T.domain,
        ‖(y : L2d (3 * Nc))‖ = 1 ∧ quadForm T.op y = t} ≤ quadForm T.op ψ :=
      csInf_le hbdd ⟨ψ, hψnorm, rfl⟩
    rwa [hψgap] at hle
  · refine le_csInf ⟨quadForm T.op ψ, ψ, hψnorm, rfl⟩ ?_
    rintro t ⟨y, hy, rfl⟩
    simpa [hy] using hgap y

/-! ## 6. QED (`g = 0`) negative control at `k = 0` -/

set_option maxHeartbeats 400000 in
-- `norm_op_bigP_le` instantiates `d = 3 * Nc` with symbolic `Nc`.
/-- **QED (`g = 0`) negative control at `k = 0`**: when the non-abelian coupling vanishes,
`h(0, A) = ½ |π_A|²` has quadratic-form infimum `0` on `polyGaussCore (d := 3 * Nc)`. -/
theorem ymK0_abelian_no_gap (Nc : ℕ) (hNc : 0 < Nc)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ ψ : polyGaussCore (d := 3 * Nc),
      (ψ : L2d (3 * Nc)) ≠ 0 ∧
      quadForm (ymK0Model Nc 0 fabc).innerHam ψ ≤ ε * ‖(ψ : L2d (3 * Nc))‖ ^ 2 := by
  have hden : (0 : ℝ) < 3 * (Nc : ℝ) := by positivity
  obtain ⟨v, M, -, hvM⟩ := exists_momentum_small (ε := ε / (3 * (Nc : ℝ))) (by positivity)
  let P : MvPolynomial (Fin (3 * Nc)) ℂ := bigP (fun _ => v) (fun _ => M)
  have hPpos : 0 < ‖pgLp P‖ ^ 2 := norm_bigP_pos (fun _ => v) (fun _ => M)
  refine ⟨⟨pgLp P, pgLp_mem_core P⟩, ?_, ?_⟩
  · intro h0
    have h0' : pgLp P = 0 := h0
    rw [h0', norm_zero, zero_pow two_ne_zero] at hPpos
    linarith
  · rw [ymK0_quadForm_eq]
    have hmag0 : ∑ i : Fin 3, ∑ a : Fin Nc,
        ‖pgLp (mulOp (ymK0CommForm Nc 0 fabc i a) P)‖ ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun a _ => ?_
      have hz : ymK0CommForm Nc 0 fabc i a = 0 := by simp [ymK0CommForm]
      simp [hz, mulOp_apply, ← pgMap_apply]
    have hkin : ∀ m : Fin (3 * Nc),
        ‖pgLp (momOp m P)‖ ^ 2 ≤ (ε / (3 * (Nc : ℝ))) * ‖pgLp P‖ ^ 2 := by
      intro m
      have hmom : momOp m P =
          (-Complex.I) • ((((-(1 / 2) : ℝ)) : ℂ) • (X m * P) + (((1 : ℝ)) : ℂ) • pderiv m P) := by
        rw [momOp_apply]; push_cast; module
      have hnorm : ‖pgLp (momOp m P)‖ =
          ‖pgLp ((((-(1 / 2) : ℝ)) : ℂ) • (X m * P) + (((1 : ℝ)) : ℂ) • pderiv m P)‖ := by
        rw [hmom, ← pgMap_apply, map_smul, pgMap_apply, norm_smul]; simp
      rw [hnorm]
      refine norm_op_bigP_le (d := 3 * Nc) (fun _ => v) (fun _ => M) m (-(1 / 2)) 1
        (ε / (3 * (Nc : ℝ))) ?_
      rw [facS]
      exact hvM
    rw [hmag0, mul_zero, add_zero]
    have hsum : ∑ m : Fin (3 * Nc), ‖pgLp (momOp m P)‖ ^ 2 ≤ ε * ‖pgLp P‖ ^ 2 := by
      calc ∑ m : Fin (3 * Nc), ‖pgLp (momOp m P)‖ ^ 2
          ≤ ∑ _m : Fin (3 * Nc), (ε / (3 * (Nc : ℝ))) * ‖pgLp P‖ ^ 2 :=
            Finset.sum_le_sum fun m _ => hkin m
        _ = (3 * (Nc : ℝ)) * ((ε / (3 * (Nc : ℝ))) * ‖pgLp P‖ ^ 2) := by
            simp [Nat.cast_mul]
        _ = ε * ‖pgLp P‖ ^ 2 := by field_simp [ne_of_gt hden]
    linarith [mul_nonneg (le_of_lt hε) (le_of_lt hPpos)]

/-! ## 7. `SU(2)` specialization (`N = 2`, `N_c = 3`)

The `k = 0` core on `L²(ℝ⁹)` has gauge-field coordinates `A_{i,a}` with spatial
index `i ∈ {0, 1, 2}` (the `x, y, z` directions) and colour index `a ∈ Fin 3`. -/

/-- **`SU(2)` confining bound** on the `k = 0` core: Simon's `‖A‖` lower bound at
`N = 2` (`N_c = 3`, `L²(ℝ⁹)`). -/
theorem su2_ymK0_confining_bound {g : ℝ} (hg : g ≠ 0) :
    let G := suNGaugeAlgebra 2 (by norm_num)
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ p : MvPolynomial (Fin (3 * (2 ^ 2 - 1))) ℂ,
        c₁ * (∑ m : Fin (3 * (2 ^ 2 - 1)), ‖pgLp (momOp m p)‖ ^ 2) +
          c₂ * ∫ x : Vd (3 * (2 ^ 2 - 1)), ‖x‖ * ‖pgFun p x‖ ^ 2 ≤
            quadForm (ymK0Model (2 ^ 2 - 1) g G.f).innerHam
              ⟨pgLp p, pgLp_mem_core p⟩ := by
  exact suN_ymK0_confining_bound 2 (by norm_num) (g := g) hg

/-- **`SU(2)` positive `k = 0` inner form gap** on `L²(ℝ⁹)`. -/
theorem su2_ymK0_inner_gap {g : ℝ} (hg : g ≠ 0) :
    let G := suNGaugeAlgebra 2 (by norm_num)
    ∃ a b c : Fin (2 ^ 2 - 1),
      0 < ymMomContGap g G.f a b c ∧
      ∀ ψ : polyGaussCore (d := 3 * (2 ^ 2 - 1)),
        ymMomContGap g G.f a b c * ‖ψ.1‖ ^ 2 ≤
          quadForm (ymK0Model (2 ^ 2 - 1) g G.f).innerHam ψ := by
  exact suN_ymK0_inner_gap 2 (by norm_num) (g := g) hg

/-- **`SU(2)` outer nested-Fock gap** transferred from the `k = 0` inner gap. -/
theorem su2_ymK0_outer_gap {g : ℝ} (hg : g ≠ 0) :
    let G := suNGaugeAlgebra 2 (by norm_num)
    ∃ a b c : Fin (2 ^ 2 - 1),
      0 < ymMomContGap g G.f a b c ∧
      ∀ x : FockStatistics.hbosonicFockDom (L2dSpace (3 * (2 ^ 2 - 1))) polyGaussCore,
        (x : FockStatistics.hbosonicFock (L2dSpace (3 * (2 ^ 2 - 1)))) 0 = 0 →
        ymMomContGap g G.f a b c *
            ‖(x : FockStatistics.hbosonicFock
              (L2dSpace (3 * (2 ^ 2 - 1))))‖ ^ 2 ≤
          quadForm (ymK0Model (2 ^ 2 - 1) g G.f).outerHam x := by
  exact suN_ymK0_outer_gap 2 (by norm_num) (g := g) hg

/-- **`SU(2)` closed-domain `k = 0` floor** on `L²(ℝ⁹)`. -/
theorem su2_ymK0_closure_floor {g : ℝ} (hg : g ≠ 0) :
    let G := suNGaugeAlgebra 2 (by norm_num)
    ∃ a b c : Fin (2 ^ 2 - 1),
      0 < ymMomContGap g G.f a b c ∧
      ∀ x : clDom (ymK0Model (2 ^ 2 - 1) g G.f).innerHam,
        ymMomContGap g G.f a b c * ‖(x : L2d (3 * (2 ^ 2 - 1)))‖ ^ 2 ≤
          quadForm (clExt (ymK0Model (2 ^ 2 - 1) g G.f).innerHam polyGaussCore_dense
            (ymK0Model (2 ^ 2 - 1) g G.f).symmetric) x := by
  exact suN_ymK0_closure_floor 2 (by norm_num) (g := g) hg

/-- **`SU(2)` Friedrichs realization gap** on the `k = 0` core. -/
theorem su2_ymK0_friedrichs_form_gap {g : ℝ} (hg : g ≠ 0) :
    let G := suNGaugeAlgebra 2 (by norm_num)
    ∃ a b c : Fin (2 ^ 2 - 1),
      0 < ymMomContGap g G.f a b c ∧
      ∀ y : (ymK0InnerFriedrichsUSA (2 ^ 2 - 1) g G.f).domain,
        ymMomContGap g G.f a b c * ‖(y : L2d (3 * (2 ^ 2 - 1)))‖ ^ 2 ≤
          quadForm (ymK0InnerFriedrichsUSA (2 ^ 2 - 1) g G.f).op y := by
  exact suN_ymK0_friedrichs_form_gap 2 (by norm_num) (g := g) hg

/-- **`SU(2)` Friedrichs coercivity** below the `k = 0` ground-energy floor. -/
theorem su2_ymK0_friedrichs_coercive {g : ℝ} (hg : g ≠ 0) :
    let G := suNGaugeAlgebra 2 (by norm_num)
    ∃ a b c : Fin (2 ^ 2 - 1),
      0 < ymMomContGap g G.f a b c ∧
      ∀ lam : ℝ, lam < ymMomContGap g G.f a b c →
        ∀ y : (ymK0InnerFriedrichsUSA (2 ^ 2 - 1) g G.f).domain,
          (ymMomContGap g G.f a b c - lam) * ‖(y : L2d (3 * (2 ^ 2 - 1)))‖ ≤
            ‖(ymK0InnerFriedrichsUSA (2 ^ 2 - 1) g G.f).op y -
              (lam : ℂ) • (y : L2d (3 * (2 ^ 2 - 1)))‖ := by
  exact suN_ymK0_friedrichs_coercive 2 (by norm_num) (g := g) hg

/-- The `SU(2)` structure constants used by the `k = 0` specializations. -/
def su2K0Fabc : Fin 3 → Fin 3 → Fin 3 → ℝ := suNFabc 2 (by norm_num)

/-- **`SU(2)` Step 3b Rellich compactness input** for the `k = 0` form embedding. -/
def su2_ymK0CompactFormEmbedding (g : ℝ) : Prop :=
  ymK0CompactFormEmbedding 3 g su2K0Fabc

set_option maxHeartbeats 800000 in
-- Instantiating `ymK0PosSymOp` at the `SU(2)` structure constants uses extra heartbeats.
/-- **`SU(2)` Galerkin-tail criterion gives the Step 3b compact embedding input. -/
theorem su2_ymK0_compactFormEmbedding_of_tail_tendsto {g : ℝ}
    (b : HilbertBasis ℕ ℂ (L2d (3 * 3)))
    (htail : Tendsto (fun m : ℕ =>
      formExt (ymK0PosSymOp 3 g su2K0Fabc) -
        galerkinFormExt (ymK0PosSymOp 3 g su2K0Fabc) b m)
      atTop (nhds 0)) :
    su2_ymK0CompactFormEmbedding g :=
  ymK0_compactFormEmbedding_of_tail_tendsto 3 g su2K0Fabc b htail

set_option maxHeartbeats 800000 in
-- Instantiating `ymK0PosSymOp` at the `SU(2)` structure constants uses extra heartbeats.
/-- **`SU(2)` Step 3b Galerkin-tail equivalence.**  For every Hilbert basis `b`, the
`SU(2)` Galerkin tail vanishes in operator norm if and only if the `SU(2)` form
embedding is compact. -/
theorem su2_ymK0_compactFormEmbedding_iff_tail_tendsto {g : ℝ}
    (b : HilbertBasis ℕ ℂ (L2d (3 * 3))) :
    su2_ymK0CompactFormEmbedding g ↔
      Tendsto (fun m : ℕ =>
        formExt (ymK0PosSymOp 3 g su2K0Fabc) -
          galerkinFormExt (ymK0PosSymOp 3 g su2K0Fabc) b m)
        atTop (nhds 0) :=
  ymK0_compactFormEmbedding_iff_tail_tendsto 3 g su2K0Fabc b

set_option maxHeartbeats 800000 in
-- Instantiating `ymK0PosSymOp` at the `SU(2)` structure constants uses extra heartbeats.
/-- **`SU(2)` Step 3b compact-resolvent transfer** from a compact form embedding. -/
theorem su2_ymK0_compact_resolvent_of_compact_formExt {g : ℝ}
    (hcompact : su2_ymK0CompactFormEmbedding g) :
    IsCompactOperator (friedrichsResolvent (ymK0PosSymOp 3 g su2K0Fabc)) :=
  ymK0_compact_resolvent_of_compact_formExt 3 g su2K0Fabc hcompact

set_option maxHeartbeats 800000 in
-- Instantiating `ymK0PosSymOp` at the `SU(2)` structure constants uses extra heartbeats.
/-- **`SU(2)` Step 3b compact-resolvent transfer directly from the Galerkin tail. -/
theorem su2_ymK0_compact_resolvent_of_tail_tendsto {g : ℝ}
    (b : HilbertBasis ℕ ℂ (L2d (3 * 3)))
    (htail : Tendsto (fun m : ℕ =>
      formExt (ymK0PosSymOp 3 g su2K0Fabc) -
        galerkinFormExt (ymK0PosSymOp 3 g su2K0Fabc) b m)
      atTop (nhds 0)) :
    IsCompactOperator (friedrichsResolvent (ymK0PosSymOp 3 g su2K0Fabc)) :=
  ymK0_compact_resolvent_of_tail_tendsto 3 g su2K0Fabc b htail

/-! ## 8. Positivity ingredient for the `k = 0` ground-state simplicity route

These lemmas are the elementary `L²(ℝ^d)` cone step behind the Trotter /
positivity-improving argument in `softmodes.md`.  If the `k = 0` semigroup is positivity
improving, every ground state is (up to sign) strictly positive; two strictly positive
states can then not be orthogonal.  Positivity improving itself is still open. -/

/-- A real-valued, almost-everywhere nonnegative vector in `L²(ℝ^d)`. -/
def L2Nonnegative {d : ℕ} (f : L2d d) : Prop :=
  ∀ᵐ x ∂(volume : Measure (Vd d)), (f x).im = 0 ∧ 0 ≤ (f x).re

/-- A real-valued, almost-everywhere strictly positive vector in `L²(ℝ^d)`. -/
def L2StrictlyPositive {d : ℕ} (f : L2d d) : Prop :=
  ∀ᵐ x ∂(volume : Measure (Vd d)), (f x).im = 0 ∧ 0 < (f x).re

/-- A strictly positive `L²` vector is nonzero. -/
theorem ne_zero_of_l2StrictlyPositive {d : ℕ} {f : L2d d}
    (hf : L2StrictlyPositive f) : f ≠ 0 := by
  intro h0
  have hf0 : f =ᵐ[volume] 0 := Lp.eq_zero_iff_ae_eq_zero.mp h0
  have hcontra : ∀ᵐ x ∂(volume : Measure (Vd d)), False := by
    filter_upwards [hf, hf0] with x hx hx0
    have hpos : 0 < (f x).re := hx.2
    rw [hx0] at hpos
    simp at hpos
  obtain ⟨_, hfalse⟩ := hcontra.exists
  exact hfalse

/-- **Inner product positivity on the `L²` cone.**  The complex inner product of a
strictly positive vector and a nonzero nonnegative vector has positive real part. -/
theorem inner_re_pos_of_strict_positive_nonnegative {d : ℕ} {f g : L2d d}
    (hf : L2StrictlyPositive f) (hg : L2Nonnegative g) (hg_ne : g ≠ 0) :
    0 < (inner ℂ f g).re := by
  let μ : Measure (Vd d) := volume
  have hf' : ∀ᵐ x ∂μ, (f x).im = 0 ∧ 0 < (f x).re := hf
  have hg' : ∀ᵐ x ∂μ, (g x).im = 0 ∧ 0 ≤ (g x).re := hg
  have hin : Integrable (fun x : Vd d => inner ℂ (f x) (g x)) μ :=
    L2.integrable_inner f g
  have hreal : (fun x : Vd d => (inner ℂ (f x) (g x)).re) =ᵐ[μ]
      (fun x : Vd d => (f x).re * (g x).re) := by
    filter_upwards [hf', hg'] with x hfx hgx
    have hinner : inner ℂ (f x) (g x) = (((f x).re * (g x).re : ℝ) : ℂ) := by
      apply Complex.ext
      · simp [hfx.1, hgx.1, Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
      · simp [hfx.1, hgx.1, Complex.mul_im, Complex.conj_re, Complex.conj_im]
    rw [hinner, Complex.ofReal_re]
  have hint : Integrable (fun x : Vd d => (inner ℂ (f x) (g x)).re) μ :=
    Complex.reCLM.integrable_comp hin
  have hint_prod : Integrable (fun x : Vd d => (f x).re * (g x).re) μ :=
    hint.congr hreal
  have hnonneg : 0 ≤ᵐ[μ] (fun x : Vd d => (f x).re * (g x).re) := by
    filter_upwards [hf', hg'] with x hfx hgx
    exact mul_nonneg (le_of_lt hfx.2) hgx.2
  have hEq : (inner ℂ f g).re = ∫ x : Vd d, (inner ℂ (f x) (g x)).re ∂μ := by
    rw [L2.inner_def]
    exact (Complex.reCLM.integral_comp_comm hin).symm
  have hEq' : (inner ℂ f g).re = ∫ x : Vd d, (f x).re * (g x).re ∂μ := by
    rw [hEq, integral_congr_ae hreal]
  rw [hEq']
  have h_nonneg_int : 0 ≤ ∫ x : Vd d, (f x).re * (g x).re ∂μ :=
    integral_nonneg_of_ae hnonneg
  refine lt_of_le_of_ne h_nonneg_int (Ne.symm fun hzero_int => ?_)
  have hzero_ae : (fun x : Vd d => (f x).re * (g x).re) =ᵐ[μ] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hnonneg hint_prod).mp hzero_int
  have hg_ae_zero : g =ᵐ[μ] 0 := by
    filter_upwards [hzero_ae, hf', hg'] with x hx hfx hgx
    have hprod0 : (f x).re * (g x).re = 0 := hx
    have hg_re0 : (g x).re = 0 := by
      rcases mul_eq_zero.mp hprod0 with h | h
      · exact absurd h (ne_of_gt hfx.2)
      · exact h
    exact Complex.ext hg_re0 hgx.1
  exact hg_ne (Lp.eq_zero_iff_ae_eq_zero.mpr hg_ae_zero)

/-- The nonnegative cone contains every strictly positive vector. -/
theorem l2Nonnegative_of_l2StrictlyPositive {d : ℕ} {f : L2d d}
    (hf : L2StrictlyPositive f) : L2Nonnegative f :=
  hf.mono fun _ hx => ⟨hx.1, le_of_lt hx.2⟩

/-- **Two strictly positive `L²` vectors have positive real inner product.** -/
theorem inner_re_pos_of_l2StrictlyPositive {d : ℕ} {f g : L2d d}
    (hf : L2StrictlyPositive f) (hg : L2StrictlyPositive g) :
    0 < (inner ℂ f g).re :=
  inner_re_pos_of_strict_positive_nonnegative hf
    (l2Nonnegative_of_l2StrictlyPositive hg) (ne_zero_of_l2StrictlyPositive hg)

/-- **Two strictly positive `L²` vectors are not orthogonal.** -/
theorem inner_ne_zero_of_l2StrictlyPositive {d : ℕ} {f g : L2d d}
    (hf : L2StrictlyPositive f) (hg : L2StrictlyPositive g) :
    inner ℂ f g ≠ 0 := by
  have h := inner_re_pos_of_l2StrictlyPositive hf hg
  intro hzero
  rw [hzero, Complex.zero_re] at h
  exact lt_irrefl 0 h

/-- Multiplying a nonnegative `L²` vector by a positive real scalar preserves nonnegativity. -/
theorem l2Nonnegative_smul_of_pos {d : ℕ} {c : ℝ} (hc : 0 < c) {f : L2d d}
    (hf : L2Nonnegative f) : L2Nonnegative ((c : ℂ) • f) := by
  filter_upwards [Lp.coeFn_smul (c : ℂ) f, hf] with x hx hfx
  rw [hx, Pi.smul_apply, smul_eq_mul]
  constructor
  · simp [Complex.mul_im, hfx.1]
  · rw [Complex.mul_re]
    simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    exact mul_nonneg (le_of_lt hc) hfx.2

/-- Multiplying a strictly positive `L²` vector by a positive real scalar preserves strict
positivity. -/
theorem l2StrictlyPositive_smul_of_pos {d : ℕ} {c : ℝ} (hc : 0 < c) {f : L2d d}
    (hf : L2StrictlyPositive f) : L2StrictlyPositive ((c : ℂ) • f) := by
  filter_upwards [Lp.coeFn_smul (c : ℂ) f, hf] with x hx hfx
  rw [hx, Pi.smul_apply, smul_eq_mul]
  constructor
  · simp [Complex.mul_im, hfx.1]
  · simp [Complex.mul_re, hfx.1, hfx.2, hc]

/-- A family of bounded operators `S t` on `L²(ℝ^d)` is **positivity improving** if every
positive time sends each nonzero nonnegative vector to a strictly positive vector. -/
def K0SemigroupPositivityImproving {d : ℕ}
    (S : ℝ → L2d d →L[ℂ] L2d d) : Prop :=
  ∀ ⦃t : ℝ⦄, 0 < t → ∀ f : L2d d,
    L2Nonnegative f → f ≠ 0 → L2StrictlyPositive (S t f)

/-- A positivity-improving semigroup sends a nonnegative nonzero vector that is a positive
scalar multiple of its image to a strictly positive vector. -/
theorem l2StrictlyPositive_of_positivityImproving_scale {d : ℕ}
    {S : ℝ → L2d d →L[ℂ] L2d d} (himp : K0SemigroupPositivityImproving S)
    {t : ℝ} (ht : 0 < t) {c : ℝ} (hc : 0 < c) {ψ : L2d d}
    (hnonneg : L2Nonnegative ψ) (hne : ψ ≠ 0)
    (hscale : S t ψ = (c : ℂ) • ψ) : L2StrictlyPositive ψ := by
  have hpos : L2StrictlyPositive (S t ψ) := himp ht ψ hnonneg hne
  have h := l2StrictlyPositive_smul_of_pos (inv_pos.mpr hc) (f := S t ψ) hpos
  have hcoe : (((c⁻¹ : ℝ) : ℂ) • S t ψ) = ψ := by
    rw [hscale, smul_smul]
    have hmul : (((c⁻¹ : ℝ) : ℂ) * (c : ℂ)) = 1 := by
      rw [← Complex.ofReal_mul, inv_mul_cancel₀ (ne_of_gt hc), Complex.ofReal_one]
    rw [hmul, one_smul]
  rwa [hcoe] at h

/-- A positivity-improving heat semigroup makes any nonnegative nonzero eigenvector with
exponential decay factor `e^{-t μ}` strictly positive. -/
theorem l2StrictlyPositive_of_positivityImproving_ground_eigenvector {d : ℕ}
    {S : ℝ → L2d d →L[ℂ] L2d d} (himp : K0SemigroupPositivityImproving S)
    {t μ : ℝ} (ht : 0 < t) {ψ : L2d d}
    (hnonneg : L2Nonnegative ψ) (hne : ψ ≠ 0)
    (heig : S t ψ = (Real.exp (-t * μ) : ℂ) • ψ) :
    L2StrictlyPositive ψ :=
  l2StrictlyPositive_of_positivityImproving_scale himp ht (Real.exp_pos _)
    hnonneg hne heig

/-- Under a positivity-improving semigroup, two nonnegative nonzero `e^{-t μ}`-eigenvectors
have positive real inner product. -/
theorem inner_re_pos_of_positivityImproving_ground_eigenvectors {d : ℕ}
    {S : ℝ → L2d d →L[ℂ] L2d d} (himp : K0SemigroupPositivityImproving S)
    {t μ : ℝ} (ht : 0 < t) {ψ φ : L2d d}
    (hψnonneg : L2Nonnegative ψ) (hψne : ψ ≠ 0)
    (hψeig : S t ψ = (Real.exp (-t * μ) : ℂ) • ψ)
    (hφnonneg : L2Nonnegative φ) (hφne : φ ≠ 0) :
    0 < (inner ℂ ψ φ).re :=
  inner_re_pos_of_strict_positive_nonnegative
    (l2StrictlyPositive_of_positivityImproving_ground_eigenvector himp ht hψnonneg hψne hψeig)
    hφnonneg hφne

/-- Under a positivity-improving semigroup, two nonnegative nonzero `e^{-t μ}`-eigenvectors
are not orthogonal. -/
theorem inner_ne_zero_of_positivityImproving_ground_eigenvectors {d : ℕ}
    {S : ℝ → L2d d →L[ℂ] L2d d} (himp : K0SemigroupPositivityImproving S)
    {t μ : ℝ} (ht : 0 < t) {ψ φ : L2d d}
    (hψnonneg : L2Nonnegative ψ) (hψne : ψ ≠ 0)
    (hψeig : S t ψ = (Real.exp (-t * μ) : ℂ) • ψ)
    (hφnonneg : L2Nonnegative φ) (hφne : φ ≠ 0) :
    inner ℂ ψ φ ≠ 0 := by
  have h := inner_re_pos_of_positivityImproving_ground_eigenvectors himp ht
    hψnonneg hψne hψeig hφnonneg hφne
  intro hzero
  rw [hzero, Complex.zero_re] at h
  exact lt_irrefl 0 h


/-! ## 9. Positivity-cone Perron–Frobenius uniqueness interface

These results complete the elementary cone step toward Step 3c of `softmodes.md`:
a real-eigenvector decomposition with positive and negative parts, and the
Perron–Frobenius uniqueness theorem saying a positivity-improving operator has at most
one real-valued eigenvector at the top of its numerical range.  Positivity improving of
the concrete `k = 0` inner semigroup itself is still open. -/

/-- Almost-everywhere real-valued vector in `L²(ℝ^d)`. -/
def L2Real {d : ℕ} (f : L2d d) : Prop :=
  ∀ᵐ x ∂(volume : Measure (Vd d)), (f x).im = 0

theorem l2Real_of_l2StrictlyPositive {d : ℕ} {f : L2d d}
    (hf : L2StrictlyPositive f) : L2Real f :=
  hf.mono fun _ hx => hx.1

theorem l2Real_of_l2Nonnegative {d : ℕ} {f : L2d d}
    (hf : L2Nonnegative f) : L2Real f :=
  hf.mono fun _ hx => hx.1

theorem l2Real_sub {d : ℕ} {f g : L2d d} (hf : L2Real f) (hg : L2Real g) :
    L2Real (f - g) := by
  filter_upwards [Lp.coeFn_sub f g, hf, hg] with x hx hfx hgx
  rw [hx, Pi.sub_apply]
  simp [Complex.sub_im, hfx, hgx]

theorem l2Real_smul_of_im_eq_zero {d : ℕ} {c : ℂ} (hc : c.im = 0) {f : L2d d}
    (hf : L2Real f) : L2Real (c • f) := by
  filter_upwards [Lp.coeFn_smul c f, hf] with x hx hfx
  rw [hx, Pi.smul_apply]
  simp [Complex.mul_im, hc, hfx]

/-- Two almost-everywhere real-valued `L²` vectors have real inner product. -/
theorem inner_im_eq_zero_of_l2Real {d : ℕ} {f g : L2d d}
    (hf : L2Real f) (hg : L2Real g) : (inner ℂ f g).im = 0 := by
  let μ : Measure (Vd d) := volume
  have hin : Integrable (fun x : Vd d => inner ℂ (f x) (g x)) μ :=
    L2.integrable_inner f g
  have hzero : (fun x : Vd d => (inner ℂ (f x) (g x)).im) =ᵐ[μ] 0 := by
    filter_upwards [hf, hg] with x hfx hgx
    have hinner : inner ℂ (f x) (g x) = (((f x).re * (g x).re : ℝ) : ℂ) := by
      apply Complex.ext
      · simp [hfx, hgx, Complex.mul_re]; ring
      · simp [hfx, hgx, Complex.mul_im]
    rw [hinner]
    simp
  calc (inner ℂ f g).im
      = (∫ x : Vd d, inner ℂ (f x) (g x) ∂μ).im := by rw [L2.inner_def]
    _ = ∫ x : Vd d, (inner ℂ (f x) (g x)).im ∂μ := by
        simpa using (integral_im hin).symm
    _ = 0 := by rw [integral_congr_ae hzero]; simp

private lemma continuous_realPos : Continuous (fun a : ℝ => max a 0) :=
  continuous_id.max continuous_const

private lemma abs_realPos_le (a : ℝ) : |max a 0| ≤ |a| := by
  rw [abs_of_nonneg (le_max_right a 0)]
  exact max_le (le_abs_self a) (abs_nonneg a)

private lemma continuous_realNeg : Continuous (fun a : ℝ => max (-a) 0) :=
  continuous_neg.max continuous_const

private lemma abs_realNeg_le (a : ℝ) : |max (-a) 0| ≤ |a| := by
  rw [abs_of_nonneg (le_max_right _ 0)]
  refine max_le ?_ (abs_nonneg a)
  have h := le_abs_self (-a)
  rwa [abs_neg] at h

private lemma memLp_realFun {d : ℕ} (f : L2d d) (Φ : ℝ → ℝ) (hcont : Continuous Φ)
    (hbound : ∀ a : ℝ, |Φ a| ≤ |a|) :
    MemLp (fun x : Vd d => ((Φ (f x).re : ℝ) : ℂ)) 2 (volume : Measure (Vd d)) := by
  have hc : Continuous (fun z : ℂ => ((Φ z.re : ℝ) : ℂ)) :=
    Complex.ofRealCLM.continuous.comp (hcont.comp Complex.reCLM.continuous)
  have hmeas : AEStronglyMeasurable
      (fun x : Vd d => ((Φ (f x).re : ℝ) : ℂ)) (volume : Measure (Vd d)) :=
    hc.comp_aestronglyMeasurable (Lp.aestronglyMeasurable f)
  refine (Lp.memLp f).of_le hmeas ?_
  filter_upwards with x
  rw [Complex.norm_real, Real.norm_eq_abs]
  exact le_trans (hbound (f x).re) (Complex.abs_re_le_norm (f x))

/-- Positive part of a real-valued `L²` vector (as a complex-valued vector). -/
noncomputable def l2PosReal {d : ℕ} (f : L2d d) : L2d d :=
  (memLp_realFun f (fun a => max a 0) continuous_realPos abs_realPos_le).toLp
    (fun x : Vd d => ((max (f x).re 0 : ℝ) : ℂ))

/-- Negative part of a real-valued `L²` vector (as a complex-valued vector). -/
noncomputable def l2NegReal {d : ℕ} (f : L2d d) : L2d d :=
  (memLp_realFun f (fun a => max (-a) 0) continuous_realNeg abs_realNeg_le).toLp
    (fun x : Vd d => ((max (-(f x).re) 0 : ℝ) : ℂ))

theorem l2PosReal_nonnegative {d : ℕ} (f : L2d d) : L2Nonnegative (l2PosReal f) := by
  filter_upwards [MemLp.coeFn_toLp (memLp_realFun f (fun a => max a 0)
      continuous_realPos abs_realPos_le)] with x hx
  have hx' : (l2PosReal f x) = ((max (f x).re 0 : ℝ) : ℂ) := by
    simpa [l2PosReal] using hx
  rw [hx']
  exact ⟨by simp, by simp⟩

theorem l2NegReal_nonnegative {d : ℕ} (f : L2d d) : L2Nonnegative (l2NegReal f) := by
  filter_upwards [MemLp.coeFn_toLp (memLp_realFun f (fun a => max (-a) 0)
      continuous_realNeg abs_realNeg_le)] with x hx
  have hx' : (l2NegReal f x) = ((max (-(f x).re) 0 : ℝ) : ℂ) := by
    simpa [l2NegReal] using hx
  rw [hx']
  exact ⟨by simp, by simp⟩

theorem inner_l2PosReal_l2NegReal_eq_zero {d : ℕ} (f : L2d d) :
    inner ℂ (l2PosReal f) (l2NegReal f) = 0 := by
  let μ : Measure (Vd d) := volume
  have hpos : (l2PosReal f : Vd d → ℂ) =ᵐ[μ]
      fun x => ((max (f x).re 0 : ℝ) : ℂ) := by
    simpa [μ] using (MemLp.coeFn_toLp (memLp_realFun f (fun a => max a 0)
      continuous_realPos abs_realPos_le))
  have hneg : (l2NegReal f : Vd d → ℂ) =ᵐ[μ]
      fun x => ((max (-(f x).re) 0 : ℝ) : ℂ) := by
    simpa [μ] using (MemLp.coeFn_toLp (memLp_realFun f (fun a => max (-a) 0)
      continuous_realNeg abs_realNeg_le))
  have hzero : (fun x : Vd d => inner ℂ (l2PosReal f x) (l2NegReal f x)) =ᵐ[μ] 0 := by
    filter_upwards [hpos, hneg] with x hxpos hxneg
    rw [hxpos, hxneg]
    set p : ℝ := max (f x).re 0
    set n : ℝ := max (-(f x).re) 0
    have hpn : p * n = 0 := by
      rcases le_or_gt 0 (f x).re with h | h
      · rw [show p = (f x).re from max_eq_left h,
          show n = 0 from max_eq_right (by linarith)]
        simp
      · rw [show p = 0 from max_eq_right (le_of_not_ge (not_le.mpr h))]
        simp
    have hinner : inner ℂ (p : ℂ) (n : ℂ) = ((p * n : ℝ) : ℂ) := by
      apply Complex.ext
      · simp [Complex.mul_re]; ring
      · simp [Complex.mul_im]
    rw [hinner, hpn]
    simp
  rw [L2.inner_def, integral_congr_ae hzero]
  simp

theorem l2Real_eq_posReal_sub_negReal {d : ℕ} {f : L2d d} (hf : L2Real f) :
    f = l2PosReal f - l2NegReal f := by
  apply Lp.ext
  have hpos : (l2PosReal f : Vd d → ℂ) =ᵐ[volume]
      fun x => ((max (f x).re 0 : ℝ) : ℂ) :=
    MemLp.coeFn_toLp (memLp_realFun f (fun a => max a 0)
      continuous_realPos abs_realPos_le)
  have hneg : (l2NegReal f : Vd d → ℂ) =ᵐ[volume]
      fun x => ((max (-(f x).re) 0 : ℝ) : ℂ) :=
    MemLp.coeFn_toLp (memLp_realFun f (fun a => max (-a) 0)
      continuous_realNeg abs_realNeg_le)
  filter_upwards [hf, hpos, hneg, Lp.coeFn_sub (l2PosReal f) (l2NegReal f)]
    with x hfx hpx hnx hsub
  rw [hsub, Pi.sub_apply, hpx, hnx]
  have hfx' : f x = ((f x).re : ℂ) := Complex.ext rfl (by simpa using hfx)
  rw [hfx']
  apply Complex.ext
  · simp only [Complex.sub_re, Complex.ofReal_re]
    set a : ℝ := (f x).re
    set p : ℝ := max a 0
    set n : ℝ := max (-a) 0
    rcases le_or_gt 0 a with h | h
    · rw [show p = a from max_eq_left h, show n = 0 from max_eq_right (by linarith)]
      simp
    · rw [show p = 0 from max_eq_right (le_of_not_ge (not_le.mpr h)),
        show n = -a from max_eq_left (by linarith)]
      ring
  · simp

/-- **Perron–Frobenius uniqueness of a top eigenvector.**  If a bounded operator maps
every nonzero nonnegative `L²` vector to a strictly positive one, and `lam` bounds its
numerical range from above, then every real-valued eigenvector at `lam` is proportional to
any strictly positive eigenvector at `lam`. -/
theorem l2_eigenvector_proportional_of_positivityImproving {d : ℕ}
    {R : L2d d →L[ℂ] L2d d} {lam : ℝ}
    (hRpos : ∀ g : L2d d, L2Nonnegative g → g ≠ 0 → L2StrictlyPositive (R g))
    {ψ φ : L2d d} (hψpos : L2StrictlyPositive ψ) (hφreal : L2Real φ)
    (hψeig : R ψ = (lam : ℂ) • ψ) (hφeig : R φ = (lam : ℂ) • φ)
    (hmax : ∀ x : L2d d, (inner ℂ x (R x)).re ≤ lam * ‖x‖ ^ 2) :
    ∃ c : ℂ, φ = c • ψ := by
  have hψreal : L2Real ψ := l2Real_of_l2StrictlyPositive hψpos
  have hψne : ψ ≠ 0 := ne_zero_of_l2StrictlyPositive hψpos
  have hnum_im : (inner ℂ ψ φ).im = 0 := inner_im_eq_zero_of_l2Real hψreal hφreal
  have hden_im : (inner ℂ ψ ψ).im = 0 := inner_im_eq_zero_of_l2Real hψreal hψreal
  let a : ℝ := (inner ℂ ψ φ).re
  let b : ℝ := (inner ℂ ψ ψ).re
  let c : ℂ := ((a / b : ℝ) : ℂ)
  have hb_eq : b = ‖ψ‖ ^ 2 := by
    change (inner ℂ ψ ψ).re = ‖ψ‖ ^ 2
    exact BookProof.FriedrichsExtension.re_inner_self ψ
  have hbpos : 0 < b := by
    rw [hb_eq]
    exact sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hψne)
  have hnum : inner ℂ ψ φ = (a : ℂ) := Complex.ext rfl (by simpa using hnum_im)
  have hden : inner ℂ ψ ψ = (b : ℂ) := Complex.ext rfl (by simpa using hden_im)
  have hmul : c * inner ℂ ψ ψ = inner ℂ ψ φ := by
    rw [hden, hnum, ← Complex.ofReal_mul]
    congr 1
    field_simp
  refine ⟨c, ?_⟩
  let w : L2d d := φ - c • ψ
  have hwreal : L2Real w :=
    l2Real_sub hφreal (l2Real_smul_of_im_eq_zero (by simp [c]) hψreal)
  have hword : inner ℂ ψ w = 0 := by
    simp only [w, inner_sub_right, inner_smul_right, hmul, sub_self]
  have hweig : R w = (lam : ℂ) • w := by
    simp only [w, map_sub, map_smul, hφeig, hψeig, smul_sub, smul_smul]
    rw [mul_comm c (lam : ℂ)]
  have hwzero : w = 0 := by
    by_contra hwne
    by_cases hnonneg : L2Nonnegative w
    · have hpos := inner_re_pos_of_strict_positive_nonnegative hψpos hnonneg hwne
      have hre : (inner ℂ ψ w).re = 0 := by rw [hword]; simp
      rw [hre] at hpos
      exact lt_irrefl 0 hpos
    · by_cases hneg : L2Nonnegative (-w)
      · have hne_neg : (-w) ≠ 0 := by simpa using hwne
        have hpos :=
          inner_re_pos_of_strict_positive_nonnegative hψpos hneg hne_neg
        have hw2 : inner ℂ ψ (-w) = 0 := by rw [inner_neg_right, hword, neg_zero]
        have hre : (inner ℂ ψ (-w)).re = 0 := by rw [hw2]; simp
        rw [hre] at hpos
        exact lt_irrefl 0 hpos
      · set wp : L2d d := l2PosReal w with hwp_def
        set wm : L2d d := l2NegReal w with hwm_def
        have hwp_nonneg : L2Nonnegative wp := l2PosReal_nonnegative w
        have hwm_nonneg : L2Nonnegative wm := l2NegReal_nonnegative w
        have hwd : w = wp - wm := l2Real_eq_posReal_sub_negReal hwreal
        have hwp_ne : wp ≠ 0 := by
          intro hzero
          apply hneg
          have hnegw : -w = wm := by rw [hwd, hzero]; simp
          rw [hnegw]
          exact hwm_nonneg
        have hwm_ne : wm ≠ 0 := by
          intro hzero
          apply hnonneg
          have hw' : w = wp := by rw [hwd, hzero]; simp
          rw [hw']
          exact hwp_nonneg
        have horth : inner ℂ wp wm = 0 := inner_l2PosReal_l2NegReal_eq_zero w
        have horth_re : (inner ℂ wp wm).re = 0 := by rw [horth]; simp
        have hRwp_pos : L2StrictlyPositive (R wp) := hRpos wp hwp_nonneg hwp_ne
        have hRwm_pos : L2StrictlyPositive (R wm) := hRpos wm hwm_nonneg hwm_ne
        have hcross1 : 0 < (inner ℂ (R wp) wm).re :=
          inner_re_pos_of_strict_positive_nonnegative hRwp_pos hwm_nonneg hwm_ne
        have hcross2 : 0 < (inner ℂ (R wm) wp).re :=
          inner_re_pos_of_strict_positive_nonnegative hRwm_pos hwp_nonneg hwp_ne
        have hdiff : (inner ℂ (wp + wm) (R (wp + wm))).re
            - (inner ℂ w (R w)).re
            = 2 * ((inner ℂ wp (R wm)).re + (inner ℂ wm (R wp)).re) := by
          have hRadd : R (wp + wm) = R wp + R wm := map_add R wp wm
          have hwR : R w = R wp - R wm := by
            rw [hwd]; exact map_sub R wp wm
          rw [hRadd, hwR, hwd]
          simp only [inner_sub_left, inner_sub_right, inner_add_left, inner_add_right,
            Complex.sub_re, Complex.add_re]
          ring
        have hcross2' : 0 < (inner ℂ wp (R wm)).re := by
          have hre : (inner ℂ wp (R wm)).re = (inner ℂ (R wm) wp).re := by
            have h := congrArg Complex.re (inner_conj_symm wp (R wm))
            simp only [Complex.conj_re] at h
            exact h.symm
          rw [hre]
          exact hcross2
        have hcross1' : 0 < (inner ℂ wm (R wp)).re := by
          have hre : (inner ℂ wm (R wp)).re = (inner ℂ (R wp) wm).re := by
            have h := congrArg Complex.re (inner_conj_symm wm (R wp))
            simp only [Complex.conj_re] at h
            exact h.symm
          rw [hre]
          exact hcross1
        have hdiff_pos : 0 < (inner ℂ (wp + wm) (R (wp + wm))).re
            - (inner ℂ w (R w)).re := by
          rw [hdiff]
          have hsum : 0 < (inner ℂ wp (R wm)).re + (inner ℂ wm (R wp)).re :=
            add_pos hcross2' hcross1'
          linarith
        have hgt : (inner ℂ w (R w)).re <
            (inner ℂ (wp + wm) (R (wp + wm))).re := by
          linarith
        have hnorm_add : ‖wp + wm‖ ^ 2 = ‖w‖ ^ 2 := by
          rw [hwd, norm_add_sq (𝕜 := ℂ) wp wm, norm_sub_sq (𝕜 := ℂ) wp wm]
          rw [show RCLike.re (K := ℂ) (inner ℂ wp wm) = 0 from by
            simpa using horth_re]
          ring
        have hself : (inner ℂ w w).re = ‖w‖ ^ 2 :=
          BookProof.FriedrichsExtension.re_inner_self w
        have hinner_w : (inner ℂ w (R w)).re = lam * ‖w‖ ^ 2 := by
          rw [hweig, inner_smul_right, Complex.re_ofReal_mul, hself]
        have hle := hmax (wp + wm)
        rw [hnorm_add, ← hinner_w] at hle
        linarith
  have hw' : φ - c • ψ = 0 := hwzero
  exact sub_eq_zero.mp hw'

/-- Positivity-improving semigroup form of Perron–Frobenius uniqueness: at the top of the
numerical range of `S t`, a nonnegative nonzero `e^{-t μ}`-eigenvector is a ground-state
candidate, and any real-valued `e^{-t μ}`-eigenvector is proportional to it. -/
theorem l2_eigenvector_proportional_of_positivityImproving_semigroup {d : ℕ}
    {S : ℝ → L2d d →L[ℂ] L2d d} (himp : K0SemigroupPositivityImproving S)
    {t μ : ℝ} (ht : 0 < t)
    {ψ φ : L2d d} (hψnonneg : L2Nonnegative ψ) (hψne : ψ ≠ 0)
    (hψeig : S t ψ = (Real.exp (-t * μ) : ℂ) • ψ)
    (hφreal : L2Real φ)
    (hφeig : S t φ = (Real.exp (-t * μ) : ℂ) • φ)
    (hmax : ∀ x : L2d d,
      (inner ℂ x (S t x)).re ≤ Real.exp (-t * μ) * ‖x‖ ^ 2) :
    ∃ a : ℂ, φ = a • ψ :=
  l2_eigenvector_proportional_of_positivityImproving
    (fun g hg hgne => himp ht g hg hgne)
    (l2StrictlyPositive_of_positivityImproving_ground_eigenvector
      himp ht hψnonneg hψne hψeig)
    hφreal hψeig hφeig hmax

/-- Two nonnegative nonzero `e^{-t μ}`-eigenvectors of a positivity-improving semigroup at
the top of the numerical range of `S t` are proportional. -/
theorem l2_eigenvector_proportional_of_positivityImproving_nonnegative {d : ℕ}
    {S : ℝ → L2d d →L[ℂ] L2d d} (himp : K0SemigroupPositivityImproving S)
    {t μ : ℝ} (ht : 0 < t)
    {ψ φ : L2d d} (hψnonneg : L2Nonnegative ψ) (hψne : ψ ≠ 0)
    (hψeig : S t ψ = (Real.exp (-t * μ) : ℂ) • ψ)
    (hφnonneg : L2Nonnegative φ)
    (hφeig : S t φ = (Real.exp (-t * μ) : ℂ) • φ)
    (hmax : ∀ x : L2d d,
      (inner ℂ x (S t x)).re ≤ Real.exp (-t * μ) * ‖x‖ ^ 2) :
    ∃ a : ℂ, φ = a • ψ :=
  l2_eigenvector_proportional_of_positivityImproving_semigroup himp ht
    hψnonneg hψne hψeig (l2Real_of_l2Nonnegative hφnonneg) hφeig hmax

/-! ### Complex eigenvector uniqueness for conjugation-invariant operators

The preceding uniqueness theorem is stated for real-valued eigenvectors.  Here
pointwise complex conjugation on `L²(ℝ^d)` (`star`) gives the real and imaginary
parts of any vector, and a conjugation-invariant operator preserves those parts.
The Perron–Frobenius uniqueness therefore extends to every complex eigenvector at
the top of the numerical range. -/

/-- Pointwise complex conjugation on `L²(ℝ^d)` has coefficient `star`. -/
theorem coeFn_star_l2 {d : ℕ} (f : L2d d) :
    ((star f : L2d d) : Vd d → ℂ) =ᵐ[volume] fun x => star (f x) := by
  filter_upwards [Lp.coeFn_star f] with x hx
  simpa [Pi.star_apply] using hx

/-- Complex conjugation is additive on `L²(ℝ^d)`. -/
theorem star_add_l2 {d : ℕ} (f g : L2d d) : star (f + g) = star f + star g := by
  apply Lp.ext
  filter_upwards [coeFn_star_l2 (f + g), Lp.coeFn_add f g, coeFn_star_l2 f,
    coeFn_star_l2 g, Lp.coeFn_add (star f) (star g)] with x h1 h2 h3 h4 h5
  simp only [h1, h2, h3, h4, h5, Pi.add_apply, star_add]

/-- Complex conjugation is additive on differences in `L²(ℝ^d)`. -/
theorem star_sub_l2 {d : ℕ} (f g : L2d d) : star (f - g) = star f - star g := by
  apply Lp.ext
  filter_upwards [coeFn_star_l2 (f - g), Lp.coeFn_sub f g, coeFn_star_l2 f,
    coeFn_star_l2 g, Lp.coeFn_sub (star f) (star g)] with x h1 h2 h3 h4 h5
  simp only [h1, h2, h3, h4, h5, Pi.sub_apply, star_sub]

/-- Complex conjugation is conjugate-linear on `L²(ℝ^d)`. -/
theorem star_smul_l2 {d : ℕ} (c : ℂ) (f : L2d d) :
    star (c • f) = star c • star f := by
  apply Lp.ext
  filter_upwards [coeFn_star_l2 (c • f), Lp.coeFn_smul c f, coeFn_star_l2 f,
    Lp.coeFn_smul (star c) (star f)] with x h1 h2 h3 h4
  simp only [h1, h2, h3, h4, Pi.smul_apply, smul_eq_mul, star_mul']

/-- Complex conjugation is an involution on `L²(ℝ^d)`. -/
theorem star_star_l2 {d : ℕ} (f : L2d d) : star (star f) = f := by
  apply Lp.ext
  filter_upwards [coeFn_star_l2 (star f), coeFn_star_l2 f] with x _ _
  simp only [star_star]

/-- A conjugation-fixed `L²` vector is almost-everywhere real-valued. -/
theorem l2Real_of_star_eq_self {d : ℕ} {f : L2d d} (hf : star f = f) : L2Real f := by
  filter_upwards [coeFn_star_l2 f] with x hstar
  have hfix : star (f x) = f x := by
    have h : ((star f : L2d d) : Vd d → ℂ) x = f x := by rw [hf]
    rw [hstar] at h
    exact h
  have him := congrArg Complex.im hfix
  simp only [Complex.star_def, Complex.conj_im] at him
  linarith

/-- Real part of an `L²(ℝ^d)` vector: `(f + conj f) / 2`. -/
noncomputable def l2RealPart {d : ℕ} (f : L2d d) : L2d d :=
  ((1 / 2 : ℂ)) • (f + star f)

/-- Imaginary part of an `L²(ℝ^d)` vector: `(f - conj f) / (2 i)`. -/
noncomputable def l2ImagPart {d : ℕ} (f : L2d d) : L2d d :=
  ((1 / (2 * Complex.I) : ℂ)) • (f - star f)

theorem star_l2RealPart {d : ℕ} (f : L2d d) : star (l2RealPart f) = l2RealPart f := by
  simp only [l2RealPart]
  rw [star_smul_l2, star_add_l2, star_star_l2]
  have hhalf : star ((1 / 2 : ℂ)) = (1 / 2 : ℂ) := by simp
  rw [hhalf, add_comm]

theorem star_l2ImagPart {d : ℕ} (f : L2d d) : star (l2ImagPart f) = l2ImagPart f := by
  simp only [l2ImagPart]
  rw [star_smul_l2, star_sub_l2, star_star_l2]
  have hc : star ((1 / (2 * Complex.I) : ℂ)) = -(1 / (2 * Complex.I) : ℂ) := by
    apply Complex.ext <;> simp
  rw [hc, neg_smul]
  have hneg : star f - f = -(f - star f) := by abel
  rw [hneg, smul_neg, neg_neg]

/-- The real part is almost-everywhere real-valued. -/
theorem l2RealPart_real {d : ℕ} (f : L2d d) : L2Real (l2RealPart f) :=
  l2Real_of_star_eq_self (star_l2RealPart f)

/-- The imaginary part is almost-everywhere real-valued. -/
theorem l2ImagPart_real {d : ℕ} (f : L2d d) : L2Real (l2ImagPart f) :=
  l2Real_of_star_eq_self (star_l2ImagPart f)

/-- Real and imaginary parts reconstruct every `L²(ℝ^d)` vector. -/
theorem eq_l2RealPart_add_smul_l2ImagPart {d : ℕ} (f : L2d d) :
    f = l2RealPart f + Complex.I • l2ImagPart f := by
  simp only [l2RealPart, l2ImagPart, smul_add, smul_sub, smul_smul]
  have hI : Complex.I * (1 / (2 * Complex.I)) = 1 / 2 := by
    field_simp [Complex.I_ne_zero]
  rw [hI]
  module

/-- **Perron–Frobenius uniqueness for every complex eigenvector.**  If a bounded
conjugation-invariant operator `R` maps every nonzero nonnegative `L²` vector to a
strictly positive one, `lam` bounds its numerical range from above, and `ψ` is a
strictly positive `lam`-eigenvector, then every `lam`-eigenvector of `R` is a complex
scalar multiple of `ψ`. -/
theorem l2_eigenvector_proportional_of_positivityImproving_conjInvariant {d : ℕ}
    {R : L2d d →L[ℂ] L2d d} {lam : ℝ}
    (hRpos : ∀ g : L2d d, L2Nonnegative g → g ≠ 0 → L2StrictlyPositive (R g))
    (hconj : ∀ f : L2d d, R (star f) = star (R f))
    {ψ φ : L2d d} (hψpos : L2StrictlyPositive ψ)
    (hψeig : R ψ = (lam : ℂ) • ψ) (hφeig : R φ = (lam : ℂ) • φ)
    (hmax : ∀ x : L2d d, (inner ℂ x (R x)).re ≤ lam * ‖x‖ ^ 2) :
    ∃ c : ℂ, φ = c • ψ := by
  have hstar_lam : star (lam : ℂ) = (lam : ℂ) := by simp
  have hRstar : R (star φ) = (lam : ℂ) • star φ := by
    rw [hconj φ, hφeig, star_smul_l2, hstar_lam]
  have hφr_eig : R (l2RealPart φ) = (lam : ℂ) • l2RealPart φ := by
    simp only [l2RealPart]
    rw [map_smul, map_add, hφeig, hRstar]
    simp only [smul_add, smul_smul]
    module
  have hφi_eig : R (l2ImagPart φ) = (lam : ℂ) • l2ImagPart φ := by
    simp only [l2ImagPart]
    rw [map_smul, map_sub, hφeig, hRstar]
    simp only [smul_sub, smul_smul]
    module
  obtain ⟨cr, hcr⟩ := l2_eigenvector_proportional_of_positivityImproving hRpos hψpos
    (l2RealPart_real φ) hψeig hφr_eig hmax
  obtain ⟨ci, hci⟩ := l2_eigenvector_proportional_of_positivityImproving hRpos hψpos
    (l2ImagPart_real φ) hψeig hφi_eig hmax
  refine ⟨cr + Complex.I * ci, ?_⟩
  calc φ = l2RealPart φ + Complex.I • l2ImagPart φ :=
        eq_l2RealPart_add_smul_l2ImagPart φ
    _ = cr • ψ + Complex.I • (ci • ψ) := by rw [hcr, hci]
    _ = (cr + Complex.I * ci) • ψ := by rw [smul_smul, add_smul]

/-- The Friedrichs resolvent `(P + 1)^{-1}` inherits a top-of-numerical-range bound from a
core form gap `mu`: `Re⟪u, (P+1)^{-1}u⟫ ≤ (1+mu)^{-1}‖u‖²`. -/
theorem friedrichsResolvent_numericalRange_bound {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] [CompleteSpace F] (P : PosSymOp F) {mu : ℝ} (hmu : 0 ≤ mu)
    (hcore : ∀ x : P.dom, mu * ‖(x : F)‖ ^ 2 ≤ quadForm P.op x) :
    ∀ u : F,
      (inner ℂ u (friedrichsResolvent P u)).re ≤
        (1 / (mu + 1)) * ‖u‖ ^ 2 := by
  intro u
  let R := friedrichsResolvent P
  have hq : (inner ℂ u (R u)).re = ‖formRiesz P u‖ ^ 2 := by
    rw [inner_friedrichsResolvent]
    exact BookProof.FriedrichsExtension.re_inner_self (F := FormSpace P) (formRiesz P u)
  have hspec := formSpace_norm_bound P hcore (formRiesz P u)
  rw [← friedrichsResolvent_apply P u] at hspec
  have hlower : (mu + 1) * ‖R u‖ ^ 2 ≤ (inner ℂ u (R u)).re := by
    rw [hq]
    have hrew : (mu + 1) * ‖R u‖ ^ 2 = (1 + mu) * ‖R u‖ ^ 2 := by ring
    rw [hrew]
    exact hspec
  have hupper : (inner ℂ u (R u)).re ≤ ‖u‖ * ‖R u‖ := by
    calc (inner ℂ u (R u)).re ≤ ‖inner ℂ u (R u)‖ := Complex.re_le_norm _
      _ ≤ ‖u‖ * ‖R u‖ := norm_inner_le_norm _ _
  have h1mu : 0 < mu + 1 := by linarith
  have hnormR : ‖R u‖ ≤ ‖u‖ / (mu + 1) := by
    by_cases ht : ‖R u‖ = 0
    · rw [ht]
      positivity
    · have htpos : 0 < ‖R u‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm ht)
      have hle : (mu + 1) * ‖R u‖ ≤ ‖u‖ := by
        have hmul : ((mu + 1) * ‖R u‖ - ‖u‖) * ‖R u‖ ≤ 0 := by
          nlinarith [hlower.trans hupper, norm_nonneg (R u), norm_nonneg u]
        have hnonpos : (mu + 1) * ‖R u‖ - ‖u‖ ≤ 0 := by
          by_contra hpos
          push_neg at hpos
          have := mul_pos hpos htpos
          linarith
        linarith
      rw [le_div_iff₀ h1mu]
      linarith
  calc (inner ℂ u (R u)).re ≤ ‖u‖ * ‖R u‖ := hupper
    _ ≤ ‖u‖ * (‖u‖ / (mu + 1)) :=
        mul_le_mul_of_nonneg_left hnormR (norm_nonneg u)
    _ = (1 / (mu + 1)) * ‖u‖ ^ 2 := by
        field_simp

/-- An eigenvector of the Friedrichs operator at `mu` is an eigenvector of `(P + 1)^{-1}`
at `1 / (mu + 1)`. -/
theorem friedrichsOp_eigen_to_resolvent_eigen {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] [CompleteSpace F] (P : PosSymOp F)
    (hdense : Dense (P.dom : Set F))
    {y : friedrichsDomain P} {mu : ℝ} (hmu1 : mu + 1 ≠ 0)
    (heig : friedrichsOp P hdense y = (mu : ℂ) • (y : F)) :
    friedrichsResolvent P (y : F) =
      ((1 / (mu + 1) : ℝ) : ℂ) • (y : F) := by
  have hpre : preim (friedrichsResolvent P) y =
      ((mu + 1 : ℝ) : ℂ) • (y : F) := by
    rw [friedrichsOp_apply] at heig
    have h1 : preim (friedrichsResolvent P) y =
        (mu : ℂ) • (y : F) + ((1 : ℝ) : ℂ) • (y : F) := by
      rw [sub_eq_iff_eq_add] at heig
      exact heig
    rw [h1, ← add_smul]
    congr 1
    push_cast
    ring
  have hRpre : friedrichsResolvent P (preim (friedrichsResolvent P) y) = (y : F) :=
    preim_spec _ y
  rw [hpre, map_smul] at hRpre
  have hne : ((mu + 1 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hmu1
  have hscale : friedrichsResolvent P (y : F) =
      (((mu + 1 : ℝ) : ℂ)⁻¹) • (y : F) := by
    calc friedrichsResolvent P (y : F)
        = ((((mu + 1 : ℝ) : ℂ)⁻¹) * ((mu + 1 : ℝ) : ℂ)) •
            friedrichsResolvent P (y : F) := by
          rw [inv_mul_cancel₀ hne, one_smul]
      _ = (((mu + 1 : ℝ) : ℂ)⁻¹) •
            (((mu + 1 : ℝ) : ℂ) • friedrichsResolvent P (y : F)) := by
          rw [smul_smul]
      _ = (((mu + 1 : ℝ) : ℂ)⁻¹) • (y : F) := by rw [hRpre]
  have hcoef : ((1 / (mu + 1) : ℝ) : ℂ) = (((mu + 1 : ℝ) : ℂ))⁻¹ := by
    rw [one_div, Complex.ofReal_inv]
  rw [hcoef]
  exact hscale

/-- **A nonzero resolvent eigenvector gives an operator eigenvector.**  If the shifted
Friedrichs resolvent `(P + 1)⁻¹` has an eigenvector `u` at `lam ≠ 0`, then `u` lies in
the Friedrichs domain and is an eigenvector of the Friedrichs operator at
`lam⁻¹ - 1`. -/
theorem friedrichsResolvent_eigen_to_friedrichsOp_eigen {F : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (P : PosSymOp F) (hdense : Dense (P.dom : Set F))
    {u : F} {lam : ℂ} (hlam : lam ≠ 0)
    (heig : friedrichsResolvent P u = lam • u) :
    ∃ y : friedrichsDomain P,
      (y : F) = u ∧
      friedrichsOp P hdense y = (lam⁻¹ - 1) • u := by
  have hy : u ∈ LinearMap.range (friedrichsResolvent P : F →ₗ[ℂ] F) := by
    refine ⟨lam⁻¹ • u, ?_⟩
    calc (friedrichsResolvent P) (lam⁻¹ • u)
        = lam⁻¹ • (friedrichsResolvent P) u := map_smul _ _ _
      _ = lam⁻¹ • (lam • u) := by rw [heig]
      _ = (lam⁻¹ * lam) • u := smul_smul _ _ _
      _ = (1 : ℂ) • u := by rw [inv_mul_cancel₀ hlam]
      _ = u := one_smul _ _
  let y : friedrichsDomain P := ⟨u, hy⟩
  have hv : (friedrichsResolvent P) (lam⁻¹ • u) = u := by
    calc (friedrichsResolvent P) (lam⁻¹ • u)
        = lam⁻¹ • (friedrichsResolvent P) u := map_smul _ _ _
      _ = lam⁻¹ • (lam • u) := by rw [heig]
      _ = (lam⁻¹ * lam) • u := smul_smul _ _ _
      _ = (1 : ℂ) • u := by rw [inv_mul_cancel₀ hlam]
      _ = u := one_smul _ _
  have hcongr : (⟨friedrichsResolvent P (lam⁻¹ • u),
      resolvent_mem_friedrichsDomain P (lam⁻¹ • u)⟩ : friedrichsDomain P) = y :=
    Subtype.ext hv
  have hfop : friedrichsOp P hdense y =
      (lam⁻¹ • u) - friedrichsResolvent P (lam⁻¹ • u) := by
    rw [← hcongr]
    exact friedrichsOp_resolvent P hdense (lam⁻¹ • u)
  refine ⟨y, rfl, ?_⟩
  rw [hfop, hv, sub_smul, one_smul]

/-- **A unit real resolvent eigenvector gives a unit operator eigenvector.**  For a nonzero
real eigenvalue `lam` of the shifted Friedrichs resolvent, a unit eigenvector `u` is a
unit eigenvector of the Friedrichs operator at the real energy `lam⁻¹ - 1`. -/
theorem friedrichsResolvent_real_eigen_to_friedrichsOp_eigen {F : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (P : PosSymOp F) (hdense : Dense (P.dom : Set F))
    {u : F} {lam : ℝ} (hlam : lam ≠ 0) (hune : ‖u‖ = 1)
    (heig : friedrichsResolvent P u = ((lam : ℝ) : ℂ) • u) :
    ∃ y : friedrichsDomain P,
      ‖(y : F)‖ = 1 ∧
      friedrichsOp P hdense y = (((lam⁻¹ - 1 : ℝ) : ℂ)) • (y : F) := by
  obtain ⟨y, hycoe, hyop⟩ :=
    friedrichsResolvent_eigen_to_friedrichsOp_eigen P hdense
      (Complex.ofReal_ne_zero.mpr hlam) heig
  refine ⟨y, ?_, ?_⟩
  · rw [hycoe]
    exact hune
  · rw [hyop, hycoe]
    congr 1
    push_cast
    ring

/-- **Concrete `k = 0` resolvent eigenvector to inner eigenvector.**  A unit eigenvector of
`friedrichsResolvent (ymK0PosSymOp Nc g fabc)` at a nonzero real eigenvalue `lam` is a
unit eigenvector of `ymK0InnerFriedrichsUSA Nc g fabc` at energy `lam⁻¹ - 1`. -/
theorem ymK0Inner_resolvent_eigen_to_friedrichsOp_eigen (Nc : ℕ) (g : ℝ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) {u : L2d (3 * Nc)} {lam : ℝ}
    (hlam : lam ≠ 0) (hune : ‖u‖ = 1)
    (heig : friedrichsResolvent (ymK0PosSymOp Nc g fabc) u =
      ((lam : ℝ) : ℂ) • u) :
    ∃ ψ : (ymK0InnerFriedrichsUSA Nc g fabc).domain,
      ‖(ψ : L2d (3 * Nc))‖ = 1 ∧
      (ymK0InnerFriedrichsUSA Nc g fabc).op ψ =
        (((lam⁻¹ - 1 : ℝ) : ℂ)) • (ψ : L2d (3 * Nc)) := by
  let P := ymK0PosSymOp Nc g fabc
  let A := ymK0InnerFriedrichsUSA Nc g fabc
  have hdense : Dense (P.dom : Set (L2d (3 * Nc))) := ymK0PosSymOp_dense Nc g fabc
  obtain ⟨y, hynorm, hyeig⟩ :=
    friedrichsResolvent_real_eigen_to_friedrichsOp_eigen P hdense hlam hune heig
  let ψA : A.domain :=
    ⟨(y : L2d (3 * Nc)),
      by simpa only [A, ymK0InnerFriedrichsUSA, friedrichsUSA_domain] using y.2⟩
  refine ⟨ψA, ?_, ?_⟩
  · simpa only [ψA] using hynorm
  · exact (show A.op ψA = friedrichsOp P hdense y from rfl).trans hyeig

/-- **Compact Friedrichs resolvent gives a unit Friedrichs eigenvector.**  If the
shifted resolvent `(P + 1)⁻¹` is compact on a nontrivial complex Hilbert space, then
the Friedrichs operator has a unit eigenvector at a real energy. -/
theorem friedrichsResolvent_exists_unit_eigenvector_of_compact {F : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F] [Nontrivial F]
    (P : PosSymOp F) (hdense : Dense (P.dom : Set F))
    (hcompact : IsCompactOperator (friedrichsResolvent P)) :
    ∃ (E : ℝ) (y : friedrichsDomain P),
      ‖(y : F)‖ = 1 ∧
      friedrichsOp P hdense y = ((E : ℝ) : ℂ) • (y : F) := by
  let R := friedrichsResolvent P
  have hRsa : IsSelfAdjoint R := friedrichsResolvent_isSelfAdjoint P
  have hRpos : ∀ x : F, 0 ≤ (inner ℂ x (R x)).re := by
    intro x
    have hre : (inner ℂ x (R x)).re = ‖formRiesz P x‖ ^ 2 := by
      rw [inner_friedrichsResolvent]
      exact inner_self_eq_norm_sq (𝕜 := ℂ) (formRiesz P x)
    rw [hre]
    exact sq_nonneg _
  obtain ⟨u, hunorm, hueig⟩ :=
    exists_unit_eigenvector_of_isCompactOperator_pos R hRsa hRpos hcompact
  have hRne : R ≠ 0 := by
    intro hR0
    have hinj := friedrichsResolvent_injective P hdense
    have hu0 : u = 0 := hinj (by
      change R u = R 0
      rw [hR0]
      simp)
    rw [hu0, norm_zero] at hunorm
    norm_num at hunorm
  have hlam : (‖R‖ : ℝ) ≠ 0 := fun h0 => hRne (norm_eq_zero.mp h0)
  have hueig' : friedrichsResolvent P u = ((‖R‖ : ℝ) : ℂ) • u := by
    simpa only [R] using hueig
  obtain ⟨y, hynorm, hyeig⟩ :=
    friedrichsResolvent_real_eigen_to_friedrichsOp_eigen P hdense hlam hunorm hueig'
  exact ⟨‖R‖⁻¹ - 1, y, hynorm, hyeig⟩

/-- **Compact `k = 0` inner resolvent gives a unit inner eigenvector.**  If the
concrete `k = 0` inner Friedrichs resolvent is compact, then
`ymK0InnerFriedrichsUSA` has a unit eigenvector at a real energy. -/
theorem ymK0Inner_exists_unit_eigenvector_of_compact_resolvent
    (Nc : ℕ) (g : ℝ) (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ)
    (hcompact : IsCompactOperator
      (friedrichsResolvent (ymK0PosSymOp Nc g fabc))) :
    ∃ (E : ℝ) (ψ : (ymK0InnerFriedrichsUSA Nc g fabc).domain),
      ‖(ψ : L2d (3 * Nc))‖ = 1 ∧
      (ymK0InnerFriedrichsUSA Nc g fabc).op ψ =
        ((E : ℝ) : ℂ) • (ψ : L2d (3 * Nc)) := by
  haveI : Nontrivial (L2d (3 * Nc)) := by
    refine ⟨⟨pgLp (1 : MvPolynomial (Fin (3 * Nc)) ℂ), 0, ?_⟩⟩
    intro h
    have hmap : pgMap (d := 3 * Nc) (1 : MvPolynomial (Fin (3 * Nc)) ℂ) = 0 := by
      simpa [pgMap_apply] using h
    have h0 : (1 : MvPolynomial (Fin (3 * Nc)) ℂ) = 0 :=
      pgMap_injective (hmap.trans (map_zero pgMap).symm)
    exact one_ne_zero h0
  let P := ymK0PosSymOp Nc g fabc
  let A := ymK0InnerFriedrichsUSA Nc g fabc
  obtain ⟨E, y, hynorm, hyeig⟩ :=
    friedrichsResolvent_exists_unit_eigenvector_of_compact P (ymK0PosSymOp_dense Nc g fabc)
      hcompact
  let ψA : A.domain :=
    ⟨(y : L2d (3 * Nc)),
      by simpa only [A, ymK0InnerFriedrichsUSA, friedrichsUSA_domain] using y.2⟩
  refine ⟨E, ψA, ?_, ?_⟩
  · simpa only [ψA] using hynorm
  · exact (show A.op ψA = friedrichsOp P (ymK0PosSymOp_dense Nc g fabc) y from rfl).trans hyeig

/-- **Step 3b compact embedding gives a unit inner eigenvector.**  The compact
`k = 0` form embedding `ymK0CompactFormEmbedding` yields a unit eigenvector of the
concrete inner Friedrichs realization. -/
theorem ymK0Inner_exists_unit_eigenvector_of_compactFormEmbedding
    (Nc : ℕ) (g : ℝ) (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ)
    (hcompact : ymK0CompactFormEmbedding Nc g fabc) :
    ∃ (E : ℝ) (ψ : (ymK0InnerFriedrichsUSA Nc g fabc).domain),
      ‖(ψ : L2d (3 * Nc))‖ = 1 ∧
      (ymK0InnerFriedrichsUSA Nc g fabc).op ψ =
        ((E : ℝ) : ℂ) • (ψ : L2d (3 * Nc)) :=
  ymK0Inner_exists_unit_eigenvector_of_compact_resolvent Nc g fabc
    (ymK0_compact_resolvent_of_compact_formExt Nc g fabc hcompact)

set_option maxHeartbeats 1000000 in
-- the spectral-gap proof uses a CFC square root and an orthogonal projection
/-- A compact positive self-adjoint operator with a simple top eigenvector has a
uniform spectral gap on the orthogonal complement. -/
theorem compact_pos_selfAdjoint_gap_of_simple {F : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (T : F →L[ℂ] F) (hTsa : IsSelfAdjoint T)
    (hpos : ∀ x : F, 0 ≤ (inner ℂ x (T x)).re)
    (hcompact : IsCompactOperator T)
    (hMpos : 0 < ‖T‖)
    (u : F) (hunorm : ‖u‖ = 1) (hueig : T u = ((‖T‖ : ℝ) : ℂ) • u)
    (hsimple : ∀ v : F, T v = ((‖T‖ : ℝ) : ℂ) • v → ∃ c : ℂ, v = c • u) :
    ∃ δ > 0, δ ≤ ‖T‖ ∧ ∀ x : F, inner ℂ u x = 0 →
      ‖T x‖ ≤ (‖T‖ - δ) * ‖x‖ := by
  let K : Submodule ℂ F := (ℂ ∙ u)ᗮ
  let Q : F →L[ℂ] F := K.starProjection
  have hQmem : ∀ x : F, Q x ∈ K := fun x => K.starProjection_apply_mem x
  have hQfix : ∀ x : F, x ∈ K → Q x = x :=
    fun x hx => K.starProjection_eq_self_iff.mpr hx
  have hTmem : ∀ x : F, x ∈ K → T x ∈ K := by
    intro x hx
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right] at hx ⊢
    calc inner ℂ u (T x) = inner ℂ (T u) x := (hTsa.isSymmetric u x).symm
      _ = inner ℂ (((‖T‖ : ℝ) : ℂ) • u) x := by rw [hueig]
      _ = 0 := by rw [inner_smul_left, hx, mul_zero]
  let S : F →L[ℂ] F := Q ∘L T ∘L Q
  have hSsa : IsSelfAdjoint S := hTsa.conj_starProjection K
  have hSpos : ∀ x : F, 0 ≤ (inner ℂ x (S x)).re := by
    intro x
    have hinner : inner ℂ x (S x) = inner ℂ (Q x) (T (Q x)) := by
      change inner ℂ x (Q (T (Q x))) = inner ℂ (Q x) (T (Q x))
      exact ((isSelfAdjoint_starProjection K).isSymmetric x (T (Q x))).symm
    rw [hinner]
    exact hpos (Q x)
  have hScompact : IsCompactOperator S := by
    have h1 : IsCompactOperator (Q ∘L T) := hcompact.clm_comp Q
    have h2 : IsCompactOperator ((Q ∘L T) ∘L Q) := h1.comp_clm Q
    simpa only [S, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_assoc] using h2
  have hSleT : ‖S‖ ≤ ‖T‖ := by
    refine ContinuousLinearMap.opNorm_le_bound S (norm_nonneg T) fun x => ?_
    calc ‖S x‖ = ‖Q (T (Q x))‖ := rfl
      _ ≤ ‖T (Q x)‖ := K.norm_starProjection_apply_le (T (Q x))
      _ ≤ ‖T‖ * ‖Q x‖ := T.le_opNorm (Q x)
      _ ≤ ‖T‖ * ‖x‖ := by
          exact mul_le_mul_of_nonneg_left (K.norm_starProjection_apply_le x) (norm_nonneg T)
  have hSltT : ‖S‖ < ‖T‖ := by
    rcases lt_or_eq_of_le hSleT with hlt | heq
    · exact hlt
    · exfalso
      haveI : Nontrivial F := by
        obtain ⟨x, hx⟩ : ∃ x : F, x ≠ 0 := by
          by_contra h
          push_neg at h
          have hT0 : T = 0 := by
            ext y
            rw [h y]
            simp
          exact hMpos.ne' (by rw [hT0]; simp)
        exact ⟨x, 0, hx⟩
      obtain ⟨v, hvnorm, hveig⟩ :=
        exists_unit_eigenvector_of_isCompactOperator_pos S hSsa hSpos hScompact
      rw [heq] at hveig
      have hvK : v ∈ K := by
        have hv_eq : v = (((‖T‖ : ℝ) : ℂ)⁻¹) • S v := by
          rw [hveig, smul_smul]
          have hne : ((‖T‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hMpos.ne'
          rw [inv_mul_cancel₀ hne, one_smul]
        rw [hv_eq]
        exact K.smul_mem _ (hQmem (T (Q v)))
      have hQv : Q v = v := hQfix v hvK
      have hTvK : T v ∈ K := hTmem v hvK
      have hS_eq_T : S v = T v := by
        change Q (T (Q v)) = T v
        rw [hQv]
        exact hQfix (T v) hTvK
      have hTeig : T v = ((‖T‖ : ℝ) : ℂ) • v := by
        rw [← hS_eq_T]
        exact hveig
      obtain ⟨c, hc⟩ := hsimple v hTeig
      have hinner0 : inner ℂ u v = 0 :=
        (Submodule.mem_orthogonal_singleton_iff_inner_right).1 hvK
      have hc0 : c = 0 := by
        have huu : inner ℂ u u = 1 := by
          have h := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) u
          rw [hunorm] at h
          simpa using h
        rw [hc, inner_smul_right, huu, mul_one] at hinner0
        exact hinner0
      rw [hc, hc0, zero_smul] at hvnorm
      simp at hvnorm
  refine ⟨‖T‖ - ‖S‖, sub_pos.mpr hSltT, by linarith [norm_nonneg S], fun x hx => ?_⟩
  have hxK : x ∈ K := (Submodule.mem_orthogonal_singleton_iff_inner_right).2 hx
  have hSx_eq_Tx : S x = T x := by
    change Q (T (Q x)) = T x
    rw [hQfix x hxK]
    exact hQfix (T x) (hTmem x hxK)
  calc ‖T x‖ = ‖S x‖ := by rw [hSx_eq_Tx]
    _ ≤ ‖S‖ * ‖x‖ := S.le_opNorm x
    _ = (‖T‖ - (‖T‖ - ‖S‖)) * ‖x‖ := by ring

set_option maxHeartbeats 1000000 in
-- the CFC square-root estimate needs extra elaboration budget
/-- For a positive self-adjoint bounded operator `T`, the norm of `T x` is controlled
by `‖T‖` times the quadratic form `Re⟪x,T x⟫`. -/
theorem norm_sq_le_opNorm_mul_re_inner_of_pos {F : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (T : F →L[ℂ] F) (hTsa : IsSelfAdjoint T)
    (hpos : ∀ x : F, 0 ≤ (inner ℂ x (T x)).re) :
    ∀ x : F, ‖T x‖ ^ 2 ≤ ‖T‖ * (inner ℂ x (T x)).re := by
  have hTpos : T.IsPositive := by
    rw [ContinuousLinearMap.isPositive_def']
    refine ⟨hTsa, fun x => ?_⟩
    rw [ContinuousLinearMap.reApplyInnerSelf_apply]
    have hxy : (inner ℂ (T x) x) = inner ℂ x (T x) := by
      simpa using (hTsa.isSymmetric x x)
    rw [hxy]
    exact hpos x
  have hTnn : (0 : F →L[ℂ] F) ≤ T :=
    (ContinuousLinearMap.nonneg_iff_isPositive T).2 hTpos
  set S : F →L[ℂ] F := CFC.sqrt T with hSdef
  have hSsa : IsSelfAdjoint S :=
    (ContinuousLinearMap.nonneg_iff_isPositive S).1 (CFC.sqrt_nonneg T) |>.isSelfAdjoint
  have hSsq : S * S = T := CFC.sqrt_mul_sqrt_self T hTnn
  have hSnorm_sq : ‖S‖ ^ 2 = ‖T‖ := by
    have h := CStarRing.norm_star_mul_self (x := S)
    rw [hSsa.star_eq, hSsq] at h
    rw [h, sq]
  intro x
  have hTx : T x = S (S x) := by
    have := congrArg (fun A : F →L[ℂ] F => A x) hSsq
    simpa only [ContinuousLinearMap.mul_apply] using this.symm
  have hQ : (inner ℂ x (T x)).re = ‖S x‖ ^ 2 := by
    have h1 : ‖S x‖ ^ 2 = (inner ℂ (S x) (S x)).re := by
      simpa using (inner_self_eq_norm_sq (𝕜 := ℂ) (S x)).symm
    have h2 : (inner ℂ (S x) (S x) : ℂ) = inner ℂ x (T x) := by
      calc inner ℂ (S x) (S x) = inner ℂ x (S.adjoint (S x)) := by
            rw [ContinuousLinearMap.adjoint_inner_right]
        _ = inner ℂ x (S (S x)) := by rw [hSsa.adjoint_eq]
        _ = inner ℂ x (T x) := by
            have := congrArg (fun A : F →L[ℂ] F => A x) hSsq
            simpa only [ContinuousLinearMap.mul_apply] using congrArg (inner ℂ x) this
    change (inner ℂ x (T x)).re = ‖S x‖ ^ 2
    rw [← h2, h1]
  have hle : ‖S (S x)‖ ≤ ‖S‖ * ‖S x‖ := S.le_opNorm (S x)
  have hsq : ‖S (S x)‖ ^ 2 ≤ ‖S‖ ^ 2 * ‖S x‖ ^ 2 := by
    nlinarith [norm_nonneg (S (S x)), norm_nonneg (S x), norm_nonneg S]
  calc ‖T x‖ ^ 2 = ‖S (S x)‖ ^ 2 := by rw [hTx]
    _ ≤ ‖S‖ ^ 2 * ‖S x‖ ^ 2 := hsq
    _ = ‖T‖ * (inner ℂ x (T x)).re := by rw [hSnorm_sq, hQ]

set_option maxHeartbeats 1000000 in
-- the resolvent norm bound and CFC square-root estimate need extra elaboration budget
/-- **A compact Friedrichs resolvent plus a simple ground state gives a uniform
orthogonal-complement form gap.**  If the shifted Friedrichs resolvent `(P+1)⁻¹` is
compact, the core form has gap `mu > 0`, and the Friedrichs operator has a simple
unit eigenvector `ψ` at energy `mu`, then there is `δ > 0` such that
`(mu + δ)‖y‖² ≤ quadForm (friedrichsOp P) y` for every domain vector `y`
orthogonal to `ψ`. -/
theorem friedrichsOp_form_gap_of_compact_resolvent_simple {F : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (P : PosSymOp F) (hdense : Dense (P.dom : Set F))
    (hcompact : IsCompactOperator (friedrichsResolvent P))
    {mu : ℝ} (hmu : 0 < mu)
    (hcore : ∀ x : P.dom, mu * ‖(x : F)‖ ^ 2 ≤ quadForm P.op x)
    (ψ0 : friedrichsDomain P) (hψnorm : ‖(ψ0 : F)‖ = 1)
    (hψeig : friedrichsOp P hdense ψ0 = (mu : ℂ) • (ψ0 : F))
    (hsimple : ∀ φ : friedrichsDomain P,
      friedrichsOp P hdense φ = (mu : ℂ) • (φ : F) →
      ∃ c : ℂ, (φ : F) = c • (ψ0 : F)) :
    ∃ δ > 0, ∀ y : friedrichsDomain P,
      inner ℂ (ψ0 : F) (y : F) = 0 →
      (mu + δ) * ‖(y : F)‖ ^ 2 ≤ quadForm (friedrichsOp P hdense) y := by
  let R := friedrichsResolvent P
  have hRsa : IsSelfAdjoint R := friedrichsResolvent_isSelfAdjoint P
  have hRpos : ∀ x : F, 0 ≤ (inner ℂ x (R x)).re := by
    intro x
    have hre : (inner ℂ x (R x)).re = ‖formRiesz P x‖ ^ 2 := by
      rw [inner_friedrichsResolvent]
      exact BookProof.FriedrichsExtension.re_inner_self
        (F := FormSpace P) (formRiesz P x)
    rw [hre]
    exact sq_nonneg _
  let lam : ℝ := 1 / (mu + 1)
  have hmu1 : mu + 1 ≠ 0 := by linarith
  have hlampos : 0 < lam := by dsimp [lam]; positivity
  have hRψ : R (ψ0 : F) = (lam : ℂ) • (ψ0 : F) := by
    simpa only [R, lam] using friedrichsOp_eigen_to_resolvent_eigen P hdense hmu1 hψeig
  have hnum := friedrichsResolvent_numericalRange_bound P (le_of_lt hmu) hcore
  have hRnorm_le : ‖R‖ ≤ lam := by
    refine ContinuousLinearMap.opNorm_le_bound R (le_of_lt hlampos) fun u => ?_
    have hq : (inner ℂ u (R u)).re = ‖formRiesz P u‖ ^ 2 := by
      rw [inner_friedrichsResolvent]
      exact BookProof.FriedrichsExtension.re_inner_self
        (F := FormSpace P) (formRiesz P u)
    have hspec := formSpace_norm_bound P hcore (formRiesz P u)
    rw [← friedrichsResolvent_apply P u] at hspec
    have hlower : (mu + 1) * ‖R u‖ ^ 2 ≤ (inner ℂ u (R u)).re := by
      rw [hq]
      have hrew : (mu + 1) * ‖R u‖ ^ 2 = (1 + mu) * ‖R u‖ ^ 2 := by ring
      rw [hrew]
      exact hspec
    have hupper : (inner ℂ u (R u)).re ≤ ‖u‖ * ‖R u‖ := by
      calc (inner ℂ u (R u)).re ≤ ‖inner ℂ u (R u)‖ := Complex.re_le_norm _
        _ ≤ ‖u‖ * ‖R u‖ := norm_inner_le_norm _ _
    have h1mu : 0 < mu + 1 := by linarith
    have hnormR : ‖R u‖ ≤ ‖u‖ / (mu + 1) := by
      by_cases ht : ‖R u‖ = 0
      · rw [ht]
        positivity
      · have htpos : 0 < ‖R u‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm ht)
        have hle : (mu + 1) * ‖R u‖ ≤ ‖u‖ := by
          have hmul : ((mu + 1) * ‖R u‖ - ‖u‖) * ‖R u‖ ≤ 0 := by
            nlinarith [hlower.trans hupper, norm_nonneg (R u), norm_nonneg u]
          have hnonpos : (mu + 1) * ‖R u‖ - ‖u‖ ≤ 0 := by
            by_contra hpos
            push_neg at hpos
            have := mul_pos hpos htpos
            linarith
          linarith
        rw [le_div_iff₀ h1mu]
        linarith
    calc ‖R u‖ ≤ ‖u‖ / (mu + 1) := hnormR
      _ = lam * ‖u‖ := by dsimp [lam]; field_simp
  have hRnorm_ge : lam ≤ ‖R‖ := by
    have hRψnorm : ‖R (ψ0 : F)‖ = lam := by
      rw [hRψ, norm_smul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hlampos, hψnorm, mul_one]
    have h := R.le_opNorm (ψ0 : F)
    rw [hRψnorm, hψnorm, mul_one] at h
    exact h
  have hReq : ‖R‖ = lam := le_antisymm hRnorm_le hRnorm_ge
  have hMpos : 0 < ‖R‖ := by rw [hReq]; exact hlampos
  have hRψnorm_eig : R (ψ0 : F) = ((‖R‖ : ℝ) : ℂ) • (ψ0 : F) := by
    rw [hReq]
    exact hRψ
  have hlamne : lam ≠ 0 := ne_of_gt hlampos
  have hsimpleR : ∀ v : F, R v = ((‖R‖ : ℝ) : ℂ) • v →
      ∃ c : ℂ, v = c • (ψ0 : F) := by
    intro v hv
    have hv' : R v = (lam : ℂ) • v := by simpa only [hReq] using hv
    obtain ⟨y, hycoe, hyop⟩ :=
      friedrichsResolvent_eigen_to_friedrichsOp_eigen P hdense
        (Complex.ofReal_ne_zero.mpr hlamne) hv'
    have hE : (lam : ℂ)⁻¹ - 1 = (mu : ℂ) := by
      have hlamc : (lam : ℂ) = (((mu + 1 : ℝ) : ℂ))⁻¹ := by
        simp [lam, one_div]
      rw [hlamc, inv_inv]
      push_cast
      ring
    have hyop_mu : friedrichsOp P hdense y = (mu : ℂ) • v := by
      rw [hyop, hE]
    have hyop_mu' : friedrichsOp P hdense y = (mu : ℂ) • (y : F) := by
      simpa only [hycoe] using hyop_mu
    obtain ⟨c, hc⟩ := hsimple y hyop_mu'
    refine ⟨c, ?_⟩
    rw [← hycoe, hc]
  obtain ⟨δ0, hδ0pos, hδ0le, hboundR⟩ :=
    compact_pos_selfAdjoint_gap_of_simple R hRsa hRpos hcompact hMpos
      (ψ0 : F) hψnorm hRψnorm_eig hsimpleR
  have hδ0le' : δ0 ≤ lam := by simpa only [hReq] using hδ0le
  let ρ : ℝ := lam - δ0 / 2
  have hρpos : 0 < ρ := by dsimp [ρ]; linarith
  have hρlt : ρ < lam := by dsimp [ρ]; linarith
  let K : Submodule ℂ F := (ℂ ∙ (ψ0 : F))ᗮ
  let Q : F →L[ℂ] F := K.starProjection
  have hQmem : ∀ x : F, Q x ∈ K := fun x => K.starProjection_apply_mem x
  have hQfix : ∀ x : F, x ∈ K → Q x = x :=
    fun x hx => K.starProjection_eq_self_iff.mpr hx
  have hRmem : ∀ x : F, x ∈ K → R x ∈ K := by
    intro x hx
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right] at hx ⊢
    calc inner ℂ (ψ0 : F) (R x) = inner ℂ (R (ψ0 : F)) x :=
          (hRsa.isSymmetric (ψ0 : F) x).symm
      _ = inner ℂ ((lam : ℂ) • (ψ0 : F)) x := by rw [hRψ]
      _ = 0 := by rw [inner_smul_left, hx, mul_zero]
  have hboundK : ∀ x : F, inner ℂ (ψ0 : F) x = 0 →
      ‖R x‖ ≤ ρ * ‖x‖ := by
    intro x hx
    have hxK : x ∈ K := (Submodule.mem_orthogonal_singleton_iff_inner_right).2 hx
    have h1 := hboundR x hx
    rw [hReq] at h1
    have h2 : lam - δ0 ≤ ρ := by dsimp [ρ]; linarith
    calc ‖R x‖ ≤ (lam - δ0) * ‖x‖ := h1
      _ ≤ ρ * ‖x‖ := mul_le_mul_of_nonneg_right h2 (norm_nonneg x)
  let S : F →L[ℂ] F := Q ∘L R ∘L Q
  have hSsa : IsSelfAdjoint S := hRsa.conj_starProjection K
  have hSpos : ∀ x : F, 0 ≤ (inner ℂ x (S x)).re := by
    intro x
    have hinner : inner ℂ x (S x) = inner ℂ (Q x) (R (Q x)) := by
      change inner ℂ x (Q (R (Q x))) = inner ℂ (Q x) (R (Q x))
      exact ((isSelfAdjoint_starProjection K).isSymmetric x (R (Q x))).symm
    rw [hinner]
    exact hRpos (Q x)
  have hSleρ : ‖S‖ ≤ ρ := by
    refine ContinuousLinearMap.opNorm_le_bound S (le_of_lt hρpos) fun x => ?_
    calc ‖S x‖ = ‖Q (R (Q x))‖ := rfl
      _ ≤ ‖R (Q x)‖ := K.norm_starProjection_apply_le (R (Q x))
      _ ≤ ρ * ‖Q x‖ := hboundK (Q x)
          (Submodule.inner_right_of_mem_orthogonal (Submodule.subset_span
            (Set.mem_singleton (ψ0 : F))) (hQmem x))
      _ ≤ ρ * ‖x‖ :=
          mul_le_mul_of_nonneg_left (K.norm_starProjection_apply_le x) (le_of_lt hρpos)
  have hSineq := norm_sq_le_opNorm_mul_re_inner_of_pos S hSsa hSpos
  have hρ1 : ρ < 1 := by
    have hlam1 : lam < 1 := by
      dsimp [lam]
      rw [div_lt_one (by linarith)]
      linarith
    linarith
  refine ⟨(1 - ρ) / ρ - mu, ?_, fun y hψorth => ?_⟩
  · have hρinv : mu + 1 < 1 / ρ := by
      rw [lt_div_iff₀ hρpos]
      have hmul : ρ * (mu + 1) < 1 := by
        calc ρ * (mu + 1) < lam * (mu + 1) := by
              exact mul_lt_mul_of_pos_right hρlt (by linarith)
          _ = 1 := by
              dsimp [lam]
              field_simp
      linarith [mul_comm ρ (mu + 1)]
    have hfrac : (1 - ρ) / ρ = 1 / ρ - 1 := by
      field_simp [ne_of_gt hρpos]
    linarith [hρinv, hfrac]
  · let z : F := friedrichsOp P hdense y + (y : F)
    have hSymm := friedrichsOp_symmetricOn P hdense
    have hoporth : inner ℂ (ψ0 : F) (friedrichsOp P hdense y) = 0 := by
      rw [← hSymm ψ0 y, hψeig, inner_smul_left, hψorth]
      simp
    have hzK : z ∈ K := by
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
      dsimp only [z]
      rw [inner_add_right, hoporth, hψorth, add_zero]
    have hRz : R z = (y : F) := by
      have hpre : z = preim (friedrichsResolvent P) y := by
        dsimp only [z]
        rw [friedrichsOp_apply]
        simp
      change friedrichsResolvent P z = (y : F)
      rw [hpre]
      exact preim_spec (friedrichsResolvent P) y
    have hz_inner : (inner ℂ z (y : F)).re =
        quadForm (friedrichsOp P hdense) y + ‖(y : F)‖ ^ 2 := by
      have hadd : inner ℂ z (y : F) =
          inner ℂ (friedrichsOp P hdense y) (y : F) + inner ℂ (y : F) (y : F) := by
        dsimp only [z]
        rw [inner_add_left]
      rw [hadd, Complex.add_re]
      congr 1
      · have hs := hSymm y y
        change (inner ℂ (friedrichsOp P hdense y) (y : F)).re =
          (inner ℂ (y : F) (friedrichsOp P hdense y)).re
        rw [hs]
      · exact BookProof.FriedrichsExtension.re_inner_self (y : F)
    have hSz : S z = R z := by
      change Q (R (Q z)) = R z
      rw [hQfix z hzK]
      exact hQfix (R z) (hRmem z hzK)
    have hbound_z : ‖R z‖ ^ 2 ≤ ρ * (inner ℂ z (R z)).re := by
      have h := hSineq z
      rw [hSz] at h
      have h2 : ‖S‖ * (inner ℂ z (R z)).re ≤ ρ * (inner ℂ z (R z)).re :=
        mul_le_mul_of_nonneg_right hSleρ (hRpos z)
      exact h.trans h2
    have hmain : ‖(y : F)‖ ^ 2 ≤ ρ * (quadForm (friedrichsOp P hdense) y +
        ‖(y : F)‖ ^ 2) := by
      calc ‖(y : F)‖ ^ 2 = ‖R z‖ ^ 2 := by rw [hRz]
        _ ≤ ρ * (inner ℂ z (R z)).re := hbound_z
        _ = ρ * (quadForm (friedrichsOp P hdense) y + ‖(y : F)‖ ^ 2) := by
            rw [hRz, hz_inner]
    have hrearr : (1 - ρ) * ‖(y : F)‖ ^ 2 ≤
        ρ * quadForm (friedrichsOp P hdense) y := by
      nlinarith [hmain]
    have hq_lower : ((1 - ρ) / ρ) * ‖(y : F)‖ ^ 2 ≤
        quadForm (friedrichsOp P hdense) y := by
      calc ((1 - ρ) / ρ) * ‖(y : F)‖ ^ 2
          = (1 - ρ) * ‖(y : F)‖ ^ 2 / ρ := by ring
        _ ≤ quadForm (friedrichsOp P hdense) y := by
            rw [div_le_iff₀ hρpos]
            nlinarith [hrearr]
    have hsum : mu + ((1 - ρ) / ρ - mu) = (1 - ρ) / ρ := by ring
    rw [hsum]
    exact hq_lower

set_option maxHeartbeats 1000000 in
-- converting to the concrete Friedrichs domain needs extra elaboration budget
/-- **Concrete `k = 0` compact-resolvent plus simple ground state gives a uniform
orthogonal-complement form gap.**  If the `k = 0` inner Friedrichs resolvent is compact,
the inner form has gap `μ > 0`, and the inner realization has a simple unit ground state
at `μ`, then there is `δ > 0` such that
`(μ + δ)‖y‖² ≤ quadForm (ymK0InnerFriedrichsUSA ...).op y` for every domain vector `y`
orthogonal to the ground vector. -/
theorem ymK0Inner_exists_quadForm_gap_of_compact_resolvent_simple
    (Nc : ℕ) (g : ℝ) (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ)
    (hcompact : IsCompactOperator
      (friedrichsResolvent (ymK0PosSymOp Nc g fabc)))
    {μ : ℝ} (hμ : 0 < μ)
    (hgap : HasK0InnerFriedrichsFormGap Nc g fabc μ)
    (hsimple : HasK0InnerSimpleGroundState Nc g fabc μ) :
    ∃ ψ : (ymK0InnerFriedrichsUSA Nc g fabc).domain, ∃ δ > 0,
      ‖(ψ : L2d (3 * Nc))‖ = 1 ∧
      (ymK0InnerFriedrichsUSA Nc g fabc).op ψ =
        (μ : ℂ) • (ψ : L2d (3 * Nc)) ∧
      ∀ y : (ymK0InnerFriedrichsUSA Nc g fabc).domain,
        inner ℂ (ψ : L2d (3 * Nc)) (y : L2d (3 * Nc)) = 0 →
          (μ + δ) * ‖(y : L2d (3 * Nc))‖ ^ 2 ≤
            quadForm (ymK0InnerFriedrichsUSA Nc g fabc).op y := by
  let P := ymK0PosSymOp Nc g fabc
  let A := ymK0InnerFriedrichsUSA Nc g fabc
  have hdense : Dense (P.dom : Set (L2d (3 * Nc))) := ymK0PosSymOp_dense Nc g fabc
  obtain ⟨ψ0, hψnorm, hψeig, hψuniq⟩ := hsimple
  have hcore : ∀ x : P.dom, μ * ‖(x : L2d (3 * Nc))‖ ^ 2 ≤ quadForm P.op x := by
    intro x
    obtain ⟨hx, hAx⟩ :=
      (friedrichsOp_isPositiveSelfAdjointExtension P hdense).1 x
    let xA : A.domain :=
      ⟨(x : L2d (3 * Nc)),
        by simpa only [A, ymK0InnerFriedrichsUSA, friedrichsUSA_domain, P] using hx⟩
    have h := hgap xA
    have hAop : (ymK0InnerFriedrichsUSA Nc g fabc).op xA = P.op x := by
      simpa only [A, ymK0InnerFriedrichsUSA, friedrichsUSA_op, P] using hAx
    have hq : quadForm (ymK0InnerFriedrichsUSA Nc g fabc).op xA = quadForm P.op x := by
      change (inner ℂ (xA : L2d (3 * Nc))
          ((ymK0InnerFriedrichsUSA Nc g fabc).op xA)).re =
        (inner ℂ (x : L2d (3 * Nc)) (P.op x)).re
      have hxval : (xA : L2d (3 * Nc)) = (x : L2d (3 * Nc)) := rfl
      rw [hxval, hAop]
    rw [← hq]
    exact h
  let ψP : friedrichsDomain P :=
    ⟨(ψ0 : L2d (3 * Nc)),
      by simpa only [P, A, ymK0InnerFriedrichsUSA, friedrichsUSA_domain] using ψ0.2⟩
  have hψnormP : ‖(ψP : L2d (3 * Nc))‖ = 1 := by simpa only [ψP] using hψnorm
  have hψeigP : friedrichsOp P hdense ψP = (μ : ℂ) • (ψP : L2d (3 * Nc)) := by
    have hval : (ψP : L2d (3 * Nc)) = (ψ0 : L2d (3 * Nc)) := rfl
    rw [hval]
    simpa only [P, A, ymK0InnerFriedrichsUSA, friedrichsUSA_op, ymK0PosSymOp] using hψeig
  have hψuniqP : ∀ φ : friedrichsDomain P,
      friedrichsOp P hdense φ = (μ : ℂ) • (φ : L2d (3 * Nc)) →
      ∃ c : ℂ, (φ : L2d (3 * Nc)) = c • (ψP : L2d (3 * Nc)) := by
    intro φ hφeig
    let φA : A.domain :=
      ⟨(φ : L2d (3 * Nc)),
        by simpa only [A, ymK0InnerFriedrichsUSA, friedrichsUSA_domain, P] using φ.2⟩
    have hφAeig : A.op φA = (μ : ℂ) • (φA : L2d (3 * Nc)) := by
      simpa only [A, ymK0InnerFriedrichsUSA, friedrichsUSA_op] using hφeig
    obtain ⟨c, hc⟩ := hψuniq φA hφAeig
    exact ⟨c, by simpa only [φA, ψP] using hc⟩
  obtain ⟨δ, hδpos, hbound⟩ :=
    friedrichsOp_form_gap_of_compact_resolvent_simple P hdense hcompact hμ hcore
      ψP hψnormP hψeigP hψuniqP
  refine ⟨ψ0, δ, hδpos, hψnorm, hψeig, fun y hψorth => ?_⟩
  let yP : friedrichsDomain P :=
    ⟨(y : L2d (3 * Nc)),
      by simpa only [A, ymK0InnerFriedrichsUSA, friedrichsUSA_domain, P] using y.2⟩
  have horthP : inner ℂ (ψP : L2d (3 * Nc)) (yP : L2d (3 * Nc)) = 0 := by
    simpa only [ψP, yP] using hψorth
  have h := hbound yP horthP
  simpa only [yP, P, A, ymK0InnerFriedrichsUSA, friedrichsUSA_op] using h

/-- **Concrete `k = 0` compact form embedding plus simple ground state gives the
uniform orthogonal-complement form gap.** -/
theorem ymK0Inner_exists_quadForm_gap_of_compactFormEmbedding_simple
    (Nc : ℕ) (g : ℝ) (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ)
    (hcompact : ymK0CompactFormEmbedding Nc g fabc)
    {μ : ℝ} (hμ : 0 < μ)
    (hgap : HasK0InnerFriedrichsFormGap Nc g fabc μ)
    (hsimple : HasK0InnerSimpleGroundState Nc g fabc μ) :
    ∃ ψ : (ymK0InnerFriedrichsUSA Nc g fabc).domain, ∃ δ > 0,
      ‖(ψ : L2d (3 * Nc))‖ = 1 ∧
      (ymK0InnerFriedrichsUSA Nc g fabc).op ψ =
        (μ : ℂ) • (ψ : L2d (3 * Nc)) ∧
      ∀ y : (ymK0InnerFriedrichsUSA Nc g fabc).domain,
        inner ℂ (ψ : L2d (3 * Nc)) (y : L2d (3 * Nc)) = 0 →
          (μ + δ) * ‖(y : L2d (3 * Nc))‖ ^ 2 ≤
            quadForm (ymK0InnerFriedrichsUSA Nc g fabc).op y :=
  ymK0Inner_exists_quadForm_gap_of_compact_resolvent_simple Nc g fabc
    (ymK0_compact_resolvent_of_compact_formExt Nc g fabc hcompact) hμ hgap hsimple

set_option maxHeartbeats 2000000 in
-- the resolvent bridge unfolds the concrete Friedrichs domain and resolvent in several places
/-- **Conditional ground-state simplicity from positivity improving of the Friedrichs
resolvent.**  If the `k = 0` inner realization has form gap `mu > 0`, its Friedrichs
resolvent `(H + 1)^{-1}` is positivity improving and conjugation invariant, and a
nonnegative unit `mu`-eigenvector exists, then the ground eigenspace at `mu` is
one-dimensional (`HasK0InnerSimpleGroundState`). -/
theorem hasK0InnerSimpleGroundState_of_friedrichsResolvent_positivityImproving
    (Nc : ℕ) (g : ℝ) (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) {mu : ℝ} (hmu : 0 < mu)
    (hgap : HasK0InnerFriedrichsFormGap Nc g fabc mu)
    (hRpos : ∀ f : L2d (3 * Nc), L2Nonnegative f → f ≠ 0 →
      L2StrictlyPositive ((friedrichsResolvent (ymK0PosSymOp Nc g fabc)) f))
    (hconj : ∀ f : L2d (3 * Nc),
      (friedrichsResolvent (ymK0PosSymOp Nc g fabc)) (star f) =
        star ((friedrichsResolvent (ymK0PosSymOp Nc g fabc)) f))
    (hex : ∃ ψ : (ymK0InnerFriedrichsUSA Nc g fabc).domain,
      ‖(ψ : L2d (3 * Nc))‖ = 1 ∧
      (ymK0InnerFriedrichsUSA Nc g fabc).op ψ =
        (mu : ℂ) • (ψ : L2d (3 * Nc)) ∧
      L2Nonnegative (ψ : L2d (3 * Nc))) :
    HasK0InnerSimpleGroundState Nc g fabc mu := by
  let P := ymK0PosSymOp Nc g fabc
  let R := friedrichsResolvent P
  let A := ymK0InnerFriedrichsUSA Nc g fabc
  have hdense : Dense (P.dom : Set (L2d (3 * Nc))) := ymK0PosSymOp_dense Nc g fabc
  have hcore : ∀ x : P.dom, mu * ‖(x : L2d (3 * Nc))‖ ^ 2 ≤ quadForm P.op x := by
    intro x
    obtain ⟨hdom, hop⟩ :=
      (friedrichsOp_isPositiveSelfAdjointExtension P hdense).1 x
    have hx : (x : L2d (3 * Nc)) ∈ A.domain := by
      simpa only [A, ymK0InnerFriedrichsUSA, friedrichsUSA_domain] using hdom
    have hb := hgap ⟨(x : L2d (3 * Nc)), hx⟩
    have hquad : quadForm A.op ⟨(x : L2d (3 * Nc)), hx⟩ = quadForm P.op x := by
      simp only [quadForm]
      have hop' : A.op ⟨(x : L2d (3 * Nc)), hx⟩ = P.op x := by
        simpa only [A, ymK0InnerFriedrichsUSA, friedrichsUSA_op] using hop
      rw [hop']
    rwa [hquad] at hb
  have hmax : ∀ u : L2d (3 * Nc),
      (inner ℂ u (R u)).re ≤ (1 / (mu + 1)) * ‖u‖ ^ 2 :=
    friedrichsResolvent_numericalRange_bound P hmu.le hcore
  have heigR : ∀ y : A.domain, A.op y = (mu : ℂ) • (y : L2d (3 * Nc)) →
      R (y : L2d (3 * Nc)) =
        ((1 / (mu + 1) : ℝ) : ℂ) • (y : L2d (3 * Nc)) := by
    intro y hy
    have hyeig : friedrichsOp P hdense y = (mu : ℂ) • (y : L2d (3 * Nc)) := by
      simpa only [A, ymK0InnerFriedrichsUSA, friedrichsUSA_op] using hy
    have h := friedrichsOp_eigen_to_resolvent_eigen P hdense
      (by linarith : mu + 1 ≠ 0) hyeig
    simpa only [R] using h
  obtain ⟨ψ, hψnorm, hψeig, hψnonneg⟩ := hex
  have hψeigR : R (ψ : L2d (3 * Nc)) =
      ((1 / (mu + 1) : ℝ) : ℂ) • (ψ : L2d (3 * Nc)) :=
    heigR ψ hψeig
  have hψne : (ψ : L2d (3 * Nc)) ≠ 0 := by
    intro hzero
    rw [hzero] at hψnorm
    simp at hψnorm
  have hψpos : L2StrictlyPositive (ψ : L2d (3 * Nc)) := by
    have hRψpos : L2StrictlyPositive (R (ψ : L2d (3 * Nc))) :=
      hRpos (ψ : L2d (3 * Nc)) hψnonneg hψne
    have hsc := l2StrictlyPositive_smul_of_pos (by linarith : (0 : ℝ) < 1 + mu) hRψpos
    have hscale : (((1 + mu : ℝ) : ℂ) • R (ψ : L2d (3 * Nc))) =
        (ψ : L2d (3 * Nc)) := by
      rw [hψeigR, smul_smul]
      have hmul : ((1 + mu : ℝ) : ℂ) * ((1 / (mu + 1) : ℝ) : ℂ) = 1 := by
        rw [← Complex.ofReal_mul]
        have hreal : (1 + mu : ℝ) * (1 / (mu + 1)) = 1 := by
          field_simp
          ring
        rw [hreal, Complex.ofReal_one]
      rw [hmul, one_smul]
    rwa [hscale] at hsc
  refine ⟨ψ, hψnorm, hψeig, fun φ hφeig => ?_⟩
  have hφeigR : R (φ : L2d (3 * Nc)) =
      ((1 / (mu + 1) : ℝ) : ℂ) • (φ : L2d (3 * Nc)) :=
    heigR φ hφeig
  exact l2_eigenvector_proportional_of_positivityImproving_conjInvariant
    hRpos hconj hψpos hψeigR hφeigR hmax

/-! ## 10. Concrete conjugation invariance of the `k = 0` inner Friedrichs resolvent

The Gauss-polynomial core of `ymK0Model` has real coefficients
(`realCoeff_ymK0CommForm`), so pointwise complex conjugation `conjL2` commutes
with its inner Hamiltonian on the core
(`BookProof.Phi4.conjL2_extension_intertwines`) and therefore with every
self-adjoint extension, in particular the Friedrichs extension. The shifted
resolvent `(H + 1)^{-1}` inherits this conjugation law. -/

/-- For a vector `y` in the Friedrichs domain, the shifted resolvent inverts
`1 + H` on `y`. -/
theorem friedrichsResolvent_friedrichsOp_add {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] [CompleteSpace F] (P : PosSymOp F)
    (hdense : Dense (P.dom : Set F)) (y : friedrichsDomain P) :
    friedrichsResolvent P ((y : F) + friedrichsOp P hdense y) = (y : F) := by
  obtain ⟨u, hu⟩ := y.2
  have hcongr : (⟨friedrichsResolvent P u, resolvent_mem_friedrichsDomain P u⟩ :
      friedrichsDomain P) = y := Subtype.ext hu
  have hfop : friedrichsOp P hdense y = u - (y : F) := by
    rw [← hcongr]
    exact friedrichsOp_resolvent P hdense u
  have hsum : (y : F) + friedrichsOp P hdense y = u := by
    rw [hfop, ← hu]
    abel
  rw [hsum]
  exact hu

/-- **Concrete conjugation invariance of the `k = 0` inner Friedrichs resolvent.**
Pointwise complex conjugation `conjL2` commutes with
`friedrichsResolvent (ymK0PosSymOp Nc g fabc)` for every `Nc`, `g` and structure
constants `fabc`. -/
theorem conjL2_friedrichsResolvent_ymK0PosSymOp (Nc : ℕ) (g : ℝ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) (u : L2d (3 * Nc)) :
    conjL2 (3 * Nc) (friedrichsResolvent (ymK0PosSymOp Nc g fabc) u) =
      friedrichsResolvent (ymK0PosSymOp Nc g fabc) (conjL2 (3 * Nc) u) := by
  let P := ymK0PosSymOp Nc g fabc
  let T := ymK0InnerFriedrichsUSA Nc g fabc
  have hdense : Dense (P.dom : Set (L2d (3 * Nc))) := ymK0PosSymOp_dense Nc g fabc
  have hT : IsSelfAdjointExtension (ymK0Model Nc g fabc).innerHam T.op := by
    have hext : IsSelfAdjointExtension P.op (friedrichsOp P hdense) :=
      isSelfAdjointExtension_of_positive
        (friedrichsOp_isPositiveSelfAdjointExtension P hdense)
    simpa only [T, P, ymK0InnerFriedrichsUSA, friedrichsUSA_op, ymK0PosSymOp] using hext
  obtain ⟨hdomC, hopC⟩ :=
    BookProof.Phi4.conjL2_extension_intertwines (ymK0Model Nc g fabc) hT
  have hvdom : friedrichsResolvent P u ∈ T.domain :=
    resolvent_mem_friedrichsDomain P u
  let yT : T.domain := ⟨friedrichsResolvent P u, hvdom⟩
  have hyop : T.op yT = u - friedrichsResolvent P u :=
    friedrichsOp_resolvent P hdense u
  have hCvdom : conjL2 (3 * Nc) (friedrichsResolvent P u) ∈ T.domain :=
    hdomC yT
  have hwop : T.op ⟨conjL2 (3 * Nc) (friedrichsResolvent P u), hCvdom⟩ =
      conjL2 (3 * Nc) u - conjL2 (3 * Nc) (friedrichsResolvent P u) := by
    rw [(hopC yT hCvdom).symm, hyop]
    exact conjL2_sub (3 * Nc) u (friedrichsResolvent P u)
  have hCvD : conjL2 (3 * Nc) (friedrichsResolvent P u) ∈ friedrichsDomain P :=
    hCvdom
  let wD : friedrichsDomain P :=
    ⟨conjL2 (3 * Nc) (friedrichsResolvent P u), hCvD⟩
  have hsum : (wD : L2d (3 * Nc)) + friedrichsOp P hdense wD = conjL2 (3 * Nc) u := by
    have hwopD : friedrichsOp P hdense wD =
        conjL2 (3 * Nc) u - conjL2 (3 * Nc) (friedrichsResolvent P u) := hwop
    rw [hwopD]
    abel
  have hres := friedrichsResolvent_friedrichsOp_add P hdense wD
  rw [hsum] at hres
  exact hres.symm

/-- The Step 3c bridge with the conjugation-invariance hypothesis discharged by the
concrete resolvent law `conjL2_friedrichsResolvent_ymK0PosSymOp`. -/
theorem hasK0InnerSimpleGroundState_of_friedrichsResolvent_positivityImproving_concrete
    (Nc : ℕ) (g : ℝ) (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) {mu : ℝ} (hmu : 0 < mu)
    (hgap : HasK0InnerFriedrichsFormGap Nc g fabc mu)
    (hRpos : ∀ f : L2d (3 * Nc), L2Nonnegative f → f ≠ 0 →
      L2StrictlyPositive ((friedrichsResolvent (ymK0PosSymOp Nc g fabc)) f))
    (hex : ∃ ψ : (ymK0InnerFriedrichsUSA Nc g fabc).domain,
      ‖(ψ : L2d (3 * Nc))‖ = 1 ∧
      (ymK0InnerFriedrichsUSA Nc g fabc).op ψ =
        (mu : ℂ) • (ψ : L2d (3 * Nc)) ∧
      L2Nonnegative (ψ : L2d (3 * Nc))) :
    HasK0InnerSimpleGroundState Nc g fabc mu :=
  hasK0InnerSimpleGroundState_of_friedrichsResolvent_positivityImproving Nc g fabc hmu hgap
    hRpos     (fun f => by
      have h := conjL2_friedrichsResolvent_ymK0PosSymOp Nc g fabc f
      simpa only [conjL2_def] using h.symm) hex

/-! ## 11. Real eigenvector to nonnegative eigenvector for positivity-improving operators

A positivity-improving operator that attains its top-of-numerical-range bound at a real
eigenvector has a nonnegative eigenvector at the same value: the positive and negative
parts of a real eigenvector cannot both be nonzero. This removes the nonnegativity
assumption from the existence hypothesis of the Step 3c bridge. -/

/-- **A real top eigenvector of a positivity-improving operator has a nonnegative
unit eigenvector.** -/
theorem exists_l2Nonnegative_eigenvector_of_positivityImproving_realEigenvector
    {d : ℕ} {R : L2d d →L[ℂ] L2d d} {lam : ℝ}
    (hRpos : ∀ g : L2d d, L2Nonnegative g → g ≠ 0 → L2StrictlyPositive (R g))
    {ψ : L2d d} (hψreal : L2Real ψ) (hψne : ψ ≠ 0)
    (hψeig : R ψ = (lam : ℂ) • ψ)
    (hmax : ∀ x : L2d d, (inner ℂ x (R x)).re ≤ lam * ‖x‖ ^ 2) :
    ∃ φ : L2d d, ‖φ‖ = 1 ∧ L2Nonnegative φ ∧ R φ = (lam : ℂ) • φ := by
  have hnormψ : 0 < ‖ψ‖ := norm_pos_iff.mpr hψne
  let η : L2d d := ((‖ψ‖⁻¹ : ℝ) : ℂ) • ψ
  have hηreal : L2Real η := l2Real_smul_of_im_eq_zero (by simp) hψreal
  have hηnorm : ‖η‖ = 1 := by
    show ‖((‖ψ‖⁻¹ : ℝ) : ℂ) • ψ‖ = 1
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hnormψ)]
    exact inv_mul_cancel₀ (ne_of_gt hnormψ)
  have hηeig : R η = (lam : ℂ) • η := by
    show R (((‖ψ‖⁻¹ : ℝ) : ℂ) • ψ) = (lam : ℂ) • (((‖ψ‖⁻¹ : ℝ) : ℂ) • ψ)
    rw [map_smul, hψeig, smul_smul, smul_smul]
    rw [mul_comm ((‖ψ‖⁻¹ : ℝ) : ℂ) (lam : ℂ)]
  let p : L2d d := l2PosReal η
  let n : L2d d := l2NegReal η
  have hηdecomp : η = p - n := l2Real_eq_posReal_sub_negReal hηreal
  have hp_nonneg : L2Nonnegative p := l2PosReal_nonnegative η
  have hn_nonneg : L2Nonnegative n := l2NegReal_nonnegative η
  by_cases hp0 : p = 0
  · have hn_eq : n = -η := by
      have h : η = -n := by rw [hηdecomp, hp0]; simp
      have h' : -η = n := by rw [h]; simp
      exact h'.symm
    refine ⟨n, ?_, hn_nonneg, ?_⟩
    · rw [hn_eq, norm_neg, hηnorm]
    · rw [hn_eq, map_neg, hηeig, smul_neg]
  · by_cases hn0 : n = 0
    · refine ⟨η, hηnorm, ?_, hηeig⟩
      have hηp : η = p := by rw [hηdecomp, hn0, sub_zero]
      rw [hηp]
      exact hp_nonneg
    · exfalso
      have horth : inner ℂ p n = 0 := inner_l2PosReal_l2NegReal_eq_zero η
      have horth_re : (inner ℂ p n).re = 0 := by rw [horth]; simp
      let v : L2d d := p + n
      have hnorm_eq : ‖v‖ ^ 2 = ‖η‖ ^ 2 := by
        rw [show η = p - n from hηdecomp]
        rw [show v = p + n from rfl, norm_add_sq (𝕜 := ℂ) p n,
          norm_sub_sq (𝕜 := ℂ) p n]
        rw [show RCLike.re (K := ℂ) (inner ℂ p n) = 0 from by simpa using horth_re]
        ring
      have hpRpos : L2StrictlyPositive (R p) := hRpos p hp_nonneg hp0
      have hnRpos : L2StrictlyPositive (R n) := hRpos n hn_nonneg hn0
      have hcross1 : 0 < (inner ℂ (R p) n).re :=
        inner_re_pos_of_strict_positive_nonnegative hpRpos hn_nonneg hn0
      have hcross2 : 0 < (inner ℂ (R n) p).re :=
        inner_re_pos_of_strict_positive_nonnegative hnRpos hp_nonneg hp0
      have hB : 0 < (inner ℂ p (R n)).re := by
        have hre : (inner ℂ p (R n)).re = (inner ℂ (R n) p).re := by
          have h := congrArg Complex.re (inner_conj_symm p (R n))
          simp only [Complex.conj_re] at h
          exact h.symm
        rw [hre]
        exact hcross2
      have hC : 0 < (inner ℂ n (R p)).re := by
        have hre : (inner ℂ n (R p)).re = (inner ℂ (R p) n).re := by
          have h := congrArg Complex.re (inner_conj_symm n (R p))
          simp only [Complex.conj_re] at h
          exact h.symm
        rw [hre]
        exact hcross1
      have hdiff : (inner ℂ v (R v)).re - (inner ℂ η (R η)).re
          = 2 * ((inner ℂ p (R n)).re + (inner ℂ n (R p)).re) := by
        have hRv : R v = R p + R n := map_add R p n
        have hRη : R η = R p - R n := by
          rw [hηdecomp]
          exact map_sub R p n
        rw [hRv, hRη, hηdecomp]
        dsimp only [v]
        simp only [inner_sub_left, inner_sub_right, inner_add_left, inner_add_right,
          Complex.sub_re, Complex.add_re]
        ring
      have hdiff_pos : 0 < (inner ℂ v (R v)).re - (inner ℂ η (R η)).re := by
        rw [hdiff]
        have hsum : 0 < (inner ℂ p (R n)).re + (inner ℂ n (R p)).re :=
          add_pos hB hC
        linarith
      have hself : (inner ℂ η η).re = ‖η‖ ^ 2 :=
        BookProof.FriedrichsExtension.re_inner_self η
      have hinner_η : (inner ℂ η (R η)).re = lam * ‖η‖ ^ 2 := by
        rw [hηeig, inner_smul_right, Complex.re_ofReal_mul, hself]
      have hle := hmax v
      rw [hnorm_eq, ← hinner_η] at hle
      linarith

set_option maxHeartbeats 2000000 in
-- the concrete bridge unfolds the Friedrichs domain, resolvent, and operator
/-- **Step 3c bridge with a real unit eigenvector.**  Under a form gap `mu > 0`,
positivity improving of the concrete `k = 0` inner Friedrichs resolvent, and the
existence of a real-valued unit `mu`-eigenvector, the ground eigenspace at `mu`
is one-dimensional.  Nonnegativity of the eigenvector is not assumed. -/
theorem hasK0InnerSimpleGroundState_of_friedrichsResolvent_positivityImproving_realEigenvector
    (Nc : ℕ) (g : ℝ) (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) {mu : ℝ} (hmu : 0 < mu)
    (hgap : HasK0InnerFriedrichsFormGap Nc g fabc mu)
    (hRpos : ∀ f : L2d (3 * Nc), L2Nonnegative f → f ≠ 0 →
      L2StrictlyPositive ((friedrichsResolvent (ymK0PosSymOp Nc g fabc)) f))
    (hex : ∃ ψ : (ymK0InnerFriedrichsUSA Nc g fabc).domain,
      ‖(ψ : L2d (3 * Nc))‖ = 1 ∧
      (ymK0InnerFriedrichsUSA Nc g fabc).op ψ =
        (mu : ℂ) • (ψ : L2d (3 * Nc)) ∧
      L2Real (ψ : L2d (3 * Nc))) :
    HasK0InnerSimpleGroundState Nc g fabc mu := by
  let P := ymK0PosSymOp Nc g fabc
  let R := friedrichsResolvent P
  let A := ymK0InnerFriedrichsUSA Nc g fabc
  have hdense : Dense (P.dom : Set (L2d (3 * Nc))) := ymK0PosSymOp_dense Nc g fabc
  have hcore : ∀ x : P.dom, mu * ‖(x : L2d (3 * Nc))‖ ^ 2 ≤ quadForm P.op x := by
    intro x
    obtain ⟨hdom, hop⟩ :=
      (friedrichsOp_isPositiveSelfAdjointExtension P hdense).1 x
    have hx : (x : L2d (3 * Nc)) ∈ A.domain := by
      simpa only [A, ymK0InnerFriedrichsUSA, friedrichsUSA_domain] using hdom
    have hb := hgap ⟨(x : L2d (3 * Nc)), hx⟩
    have hquad : quadForm A.op ⟨(x : L2d (3 * Nc)), hx⟩ = quadForm P.op x := by
      simp only [quadForm]
      have hop' : A.op ⟨(x : L2d (3 * Nc)), hx⟩ = P.op x := by
        simpa only [A, ymK0InnerFriedrichsUSA, friedrichsUSA_op] using hop
      rw [hop']
    rwa [hquad] at hb
  have hmax : ∀ u : L2d (3 * Nc),
      (inner ℂ u (R u)).re ≤ (1 / (mu + 1)) * ‖u‖ ^ 2 :=
    friedrichsResolvent_numericalRange_bound P hmu.le hcore
  obtain ⟨ψ, hψnorm, hψeig, hψreal⟩ := hex
  have hψne : (ψ : L2d (3 * Nc)) ≠ 0 := by
    intro hzero
    rw [hzero] at hψnorm
    simp at hψnorm
  have hψeigR : R (ψ : L2d (3 * Nc)) =
      ((1 / (mu + 1) : ℝ) : ℂ) • (ψ : L2d (3 * Nc)) := by
    have hyeig : friedrichsOp P hdense ψ = (mu : ℂ) • (ψ : L2d (3 * Nc)) := by
      simpa only [A, ymK0InnerFriedrichsUSA, friedrichsUSA_op] using hψeig
    have h := friedrichsOp_eigen_to_resolvent_eigen P hdense
      (by linarith : mu + 1 ≠ 0) hyeig
    simpa only [R] using h
  obtain ⟨φ, hφnorm, hφnonneg, hφeigR⟩ :=
    exists_l2Nonnegative_eigenvector_of_positivityImproving_realEigenvector hRpos
      hψreal hψne hψeigR hmax
  let u : L2d (3 * Nc) := ((mu + 1 : ℝ) : ℂ) • φ
  have hRu : R u = φ := by
    show R (((mu + 1 : ℝ) : ℂ) • φ) = φ
    rw [map_smul, hφeigR, smul_smul]
    have hc : ((mu + 1 : ℝ) : ℂ) * ((1 / (mu + 1) : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul]
      have hreal : (mu + 1 : ℝ) * (1 / (mu + 1)) = 1 := by
        field_simp
      rw [hreal, Complex.ofReal_one]
    rw [hc, one_smul]
  let y : friedrichsDomain P :=
    ⟨R u, resolvent_mem_friedrichsDomain P u⟩
  have hycoe : (y : L2d (3 * Nc)) = φ := hRu
  have hyop : friedrichsOp P hdense y = (mu : ℂ) • (y : L2d (3 * Nc)) := by
    have hyeq : (⟨friedrichsResolvent P u,
        resolvent_mem_friedrichsDomain P u⟩ : friedrichsDomain P) = y := rfl
    have h := friedrichsOp_resolvent P hdense u
    rw [hyeq] at h
    rw [h, hycoe]
    show ((mu + 1 : ℝ) : ℂ) • φ - R u = (mu : ℂ) • φ
    rw [hRu]
    rw [show ((mu + 1 : ℝ) : ℂ) = (mu : ℂ) + 1 by push_cast; ring]
    rw [add_smul, one_smul, add_sub_cancel_right]
  have hφmem : φ ∈ friedrichsDomain P := by
    rw [← hycoe]
    exact y.2
  let yφ : friedrichsDomain P := ⟨φ, hφmem⟩
  have hyφ_eq : yφ = y := Subtype.ext hycoe.symm
  have hyφop : friedrichsOp P hdense yφ = (mu : ℂ) • φ := by
    rw [hyφ_eq]
    rw [hyop, hycoe]
  let ψA : A.domain :=
    ⟨φ, by simpa only [A, ymK0InnerFriedrichsUSA, friedrichsUSA_domain] using hφmem⟩
  have hψAeig : A.op ψA = (mu : ℂ) • (ψA : L2d (3 * Nc)) := by
    have h : A.op ψA = friedrichsOp P hdense yφ := rfl
    rw [h, hyφop]
  exact hasK0InnerSimpleGroundState_of_friedrichsResolvent_positivityImproving_concrete
    Nc g fabc hmu hgap hRpos ⟨ψA, hφnorm, hψAeig, hφnonneg⟩

/-! ## 12. Any eigenvector to a real unit eigenvector

Complex conjugation gives the real and imaginary parts of any eigenvector of a
conjugation-invariant symmetric operator.  At a real eigenvalue, one of those parts is a
nonzero real eigenvector, so no realness or nonnegativity assumption is needed in the
existence hypothesis of the Step 3c bridge. -/

set_option maxHeartbeats 1000000 in
-- the proof expands the L² real/imaginary-part decomposition on a general submodule
/-- A conjugation-invariant symmetric operator with a nonzero eigenvector at a real
eigenvalue also has a real unit eigenvector at that eigenvalue. -/
theorem exists_l2Real_eigenvector_of_conjInvariant
    {d : ℕ} (D : Submodule ℂ (L2d d)) (T : D →ₗ[ℂ] L2d d)
    (hstar_mem : ∀ x : D, star (x : L2d d) ∈ D)
    (hstar_comm : ∀ (x : D) (hx : star (x : L2d d) ∈ D),
      star (T x) = T ⟨star (x : L2d d), hx⟩)
    {μ : ℝ} {ψ : D}
    (heig : T ψ = (μ : ℂ) • (ψ : L2d d)) (hψne : (ψ : L2d d) ≠ 0) :
    ∃ φ : D, ‖(φ : L2d d)‖ = 1 ∧ L2Real (φ : L2d d) ∧
      T φ = (μ : ℂ) • (φ : L2d d) := by
  have hmem : star (ψ : L2d d) ∈ D := hstar_mem ψ
  let ψc : D := ⟨star (ψ : L2d d), hmem⟩
  have hstar_eig : T ψc = (μ : ℂ) • (ψc : L2d d) := by
    rw [show T ψc = star (T ψ) from (hstar_comm ψ hmem).symm, heig, star_smul_l2]
    have hμ : star (μ : ℂ) = (μ : ℂ) := by simp
    rw [hμ]
  let rD : D := ((1 / 2 : ℂ)) • (ψ + ψc)
  let iD : D := ((1 / (2 * Complex.I) : ℂ)) • (ψ - ψc)
  have hr_coe : (rD : L2d d) = l2RealPart (ψ : L2d d) := rfl
  have hi_coe : (iD : L2d d) = l2ImagPart (ψ : L2d d) := rfl
  have hr_eig : T rD = (μ : ℂ) • (rD : L2d d) := by
    change T (((1 / 2 : ℂ)) • (ψ + ψc)) = _
    rw [map_smul, map_add, heig, hstar_eig]
    change ((1 / 2 : ℂ)) • ((μ : ℂ) • (ψ : L2d d) + (μ : ℂ) • (ψc : L2d d)) =
      (μ : ℂ) • (((1 / 2 : ℂ)) • ((ψ : L2d d) + (ψc : L2d d)))
    module
  have hi_eig : T iD = (μ : ℂ) • (iD : L2d d) := by
    change T (((1 / (2 * Complex.I) : ℂ)) • (ψ - ψc)) = _
    rw [map_smul, map_sub, heig, hstar_eig]
    change ((1 / (2 * Complex.I) : ℂ)) • ((μ : ℂ) • (ψ : L2d d) - (μ : ℂ) • (ψc : L2d d)) =
      (μ : ℂ) • (((1 / (2 * Complex.I) : ℂ)) • ((ψ : L2d d) - (ψc : L2d d)))
    module
  have hdecomp : (ψ : L2d d) = (rD : L2d d) + Complex.I • (iD : L2d d) := by
    have h := eq_l2RealPart_add_smul_l2ImagPart (ψ : L2d d)
    rw [← hr_coe, ← hi_coe] at h
    exact h
  have finish : ∀ vD : D, vD ≠ 0 → L2Real (vD : L2d d) →
      T vD = (μ : ℂ) • (vD : L2d d) →
      ∃ φ : D, ‖(φ : L2d d)‖ = 1 ∧ L2Real (φ : L2d d) ∧
        T φ = (μ : ℂ) • (φ : L2d d) := by
    intro vD hvne hvreal hveig
    have hnormpos : 0 < ‖(vD : L2d d)‖ :=
      norm_pos_iff.mpr (fun h => hvne (Subtype.ext h))
    let c : ℂ := ((‖(vD : L2d d)‖⁻¹ : ℝ) : ℂ)
    refine ⟨c • vD, ?_, ?_, ?_⟩
    · change ‖c • (vD : L2d d)‖ = 1
      rw [norm_smul]
      have hnormc : ‖c‖ = ‖(vD : L2d d)‖⁻¹ := by
        change ‖((‖(vD : L2d d)‖⁻¹ : ℝ) : ℂ)‖ = ‖(vD : L2d d)‖⁻¹
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnormpos)]
      rw [hnormc]
      exact inv_mul_cancel₀ (ne_of_gt hnormpos)
    · exact l2Real_smul_of_im_eq_zero
        (by change (((‖(vD : L2d d)‖⁻¹ : ℝ) : ℂ)).im = 0; exact Complex.ofReal_im _)
        hvreal
    · have hcoe : ((c • vD : D) : L2d d) = c • (vD : L2d d) := rfl
      have h1 : T (c • vD) = c • T vD := map_smul T c vD
      rw [hcoe, h1, hveig]
      module
  by_cases hr0 : rD = 0
  · apply finish iD
    · intro hi0
      apply hψne
      rw [hdecomp, hr0, hi0]
      simp
    · rw [hi_coe]
      exact l2ImagPart_real (ψ : L2d d)
    · exact hi_eig
  · apply finish rD hr0
    · rw [hr_coe]
      exact l2RealPart_real (ψ : L2d d)
    · exact hr_eig

set_option maxHeartbeats 2000000 in
-- the bridge unfolds the Friedrichs domain and the extension intertwining
/-- **Step 3c bridge with any eigenvector.**  Under a form gap `mu > 0`, positivity
improving of the concrete `k = 0` inner Friedrichs resolvent, and the existence of any
unit `mu`-eigenvector, the ground eigenspace at `mu` is one-dimensional.  Realness and
nonnegativity are derived, not assumed. -/
theorem hasK0InnerSimpleGroundState_of_friedrichsResolvent_positivityImproving_eigenvector
    (Nc : ℕ) (g : ℝ) (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) {mu : ℝ} (hmu : 0 < mu)
    (hgap : HasK0InnerFriedrichsFormGap Nc g fabc mu)
    (hRpos : ∀ f : L2d (3 * Nc), L2Nonnegative f → f ≠ 0 →
      L2StrictlyPositive ((friedrichsResolvent (ymK0PosSymOp Nc g fabc)) f))
    (hex : ∃ ψ : (ymK0InnerFriedrichsUSA Nc g fabc).domain,
      ‖(ψ : L2d (3 * Nc))‖ = 1 ∧
      (ymK0InnerFriedrichsUSA Nc g fabc).op ψ =
        (mu : ℂ) • (ψ : L2d (3 * Nc))) :
    HasK0InnerSimpleGroundState Nc g fabc mu := by
  let P := ymK0PosSymOp Nc g fabc
  let T := ymK0InnerFriedrichsUSA Nc g fabc
  have hdense : Dense (P.dom : Set (L2d (3 * Nc))) := ymK0PosSymOp_dense Nc g fabc
  have hT : IsSelfAdjointExtension (ymK0Model Nc g fabc).innerHam T.op := by
    have hext : IsSelfAdjointExtension P.op (friedrichsOp P hdense) :=
      isSelfAdjointExtension_of_positive
        (friedrichsOp_isPositiveSelfAdjointExtension P hdense)
    simpa only [T, P, ymK0InnerFriedrichsUSA, friedrichsUSA_op, ymK0PosSymOp] using hext
  obtain ⟨hdomC, hopC⟩ :=
    BookProof.Phi4.conjL2_extension_intertwines (ymK0Model Nc g fabc) hT
  have hstar_mem : ∀ x : T.domain, star (x : L2d (3 * Nc)) ∈ T.domain := by
    intro x
    simpa only [conjL2_def] using hdomC x
  have hstar_comm : ∀ (x : T.domain) (hx : star (x : L2d (3 * Nc)) ∈ T.domain),
      star (T.op x) = T.op ⟨star (x : L2d (3 * Nc)), hx⟩ := by
    intro x hx
    simpa only [conjL2_def] using hopC x (by simpa only [conjL2_def] using hx)
  obtain ⟨ψ, hψnorm, hψeig⟩ := hex
  have hψne : (ψ : L2d (3 * Nc)) ≠ 0 := by
    intro hzero
    rw [hzero] at hψnorm
    simp at hψnorm
  obtain ⟨φ, hφnorm, hφreal, hφeig⟩ :=
    exists_l2Real_eigenvector_of_conjInvariant T.domain T.op hstar_mem hstar_comm
      hψeig hψne
  exact hasK0InnerSimpleGroundState_of_friedrichsResolvent_positivityImproving_realEigenvector
    Nc g fabc hmu hgap hRpos ⟨φ, hφnorm, hφeig, hφreal⟩

/-- **Step 3c bridge from a unit minimizer.**  A unit vector attaining the `k = 0` inner
form gap `mu > 0` is a `mu`-eigenvector (`ymK0Inner_ground_state_of_minimizer`), so
positivity improving of the concrete `k = 0` inner Friedrichs resolvent gives
one-dimensionality of the ground eigenspace (`HasK0InnerSimpleGroundState`). -/
theorem hasK0InnerSimpleGroundState_of_friedrichsResolvent_positivityImproving_minimizer
    (Nc : ℕ) (g : ℝ) (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) {mu : ℝ} (hmu : 0 < mu)
    (hgap : HasK0InnerFriedrichsFormGap Nc g fabc mu)
    (hRpos : ∀ f : L2d (3 * Nc), L2Nonnegative f → f ≠ 0 →
      L2StrictlyPositive ((friedrichsResolvent (ymK0PosSymOp Nc g fabc)) f))
    (ψ : (ymK0InnerFriedrichsUSA Nc g fabc).domain)
    (hψnorm : ‖(ψ : L2d (3 * Nc))‖ = 1)
    (hψgap : quadForm (ymK0InnerFriedrichsUSA Nc g fabc).op ψ = mu) :
    HasK0InnerSimpleGroundState Nc g fabc mu := by
  have heig := ymK0Inner_ground_state_of_minimizer Nc g fabc hgap ψ hψnorm hψgap
  exact hasK0InnerSimpleGroundState_of_friedrichsResolvent_positivityImproving_eigenvector
    Nc g fabc hmu hgap hRpos ⟨ψ, hψnorm, heig⟩

/-! ## 13. `SU(2)` Step 3c specializations

The adapted two-step template works on the `SU(2)` `k = 0` core on `L²(ℝ⁹)`
(`N_c = 3`, structure constants `su2K0Fabc`).  These wrappers state the
eigenvector and minimizer simplicity bridges directly for that core. -/

/-- **`SU(2)` inner minimizer eigenvector** on `L²(ℝ⁹)`: a unit vector attaining the
`k = 0` inner form gap `mu` is a `mu`-eigenvector. -/
theorem su2_ymK0Inner_ground_state_of_minimizer {g : ℝ} {mu : ℝ}
    (hgap : HasK0InnerFriedrichsFormGap 3 g su2K0Fabc mu)
    (ψ : (ymK0InnerFriedrichsUSA 3 g su2K0Fabc).domain)
    (hψnorm : ‖(ψ : L2d (3 * 3))‖ = 1)
    (hψgap : quadForm (ymK0InnerFriedrichsUSA 3 g su2K0Fabc).op ψ = mu) :
    (ymK0InnerFriedrichsUSA 3 g su2K0Fabc).op ψ =
      (mu : ℂ) • (ψ : L2d (3 * 3)) :=
  ymK0Inner_ground_state_of_minimizer 3 g su2K0Fabc hgap ψ hψnorm hψgap

/-- **`SU(2)` Step 3c bridge from a unit eigenvector** on `L²(ℝ⁹)`. -/
theorem su2_hasK0InnerSimpleGroundState_of_friedrichsResolvent_positivityImproving_eigenvector
    {g : ℝ} {mu : ℝ} (hmu : 0 < mu)
    (hgap : HasK0InnerFriedrichsFormGap 3 g su2K0Fabc mu)
    (hRpos : ∀ f : L2d (3 * 3), L2Nonnegative f → f ≠ 0 →
      L2StrictlyPositive ((friedrichsResolvent (ymK0PosSymOp 3 g su2K0Fabc)) f))
    (hex : ∃ ψ : (ymK0InnerFriedrichsUSA 3 g su2K0Fabc).domain,
      ‖(ψ : L2d (3 * 3))‖ = 1 ∧
      (ymK0InnerFriedrichsUSA 3 g su2K0Fabc).op ψ =
        (mu : ℂ) • (ψ : L2d (3 * 3))) :
    HasK0InnerSimpleGroundState 3 g su2K0Fabc mu :=
  hasK0InnerSimpleGroundState_of_friedrichsResolvent_positivityImproving_eigenvector
    3 g su2K0Fabc hmu hgap hRpos hex

/-- **`SU(2)` Step 3c bridge from a unit minimizer** on `L²(ℝ⁹)`. -/
theorem su2_hasK0InnerSimpleGroundState_of_friedrichsResolvent_positivityImproving_minimizer
    {g : ℝ} {mu : ℝ} (hmu : 0 < mu)
    (hgap : HasK0InnerFriedrichsFormGap 3 g su2K0Fabc mu)
    (hRpos : ∀ f : L2d (3 * 3), L2Nonnegative f → f ≠ 0 →
      L2StrictlyPositive ((friedrichsResolvent (ymK0PosSymOp 3 g su2K0Fabc)) f))
    (ψ : (ymK0InnerFriedrichsUSA 3 g su2K0Fabc).domain)
    (hψnorm : ‖(ψ : L2d (3 * 3))‖ = 1)
    (hψgap : quadForm (ymK0InnerFriedrichsUSA 3 g su2K0Fabc).op ψ = mu) :
    HasK0InnerSimpleGroundState 3 g su2K0Fabc mu :=
  hasK0InnerSimpleGroundState_of_friedrichsResolvent_positivityImproving_minimizer
    3 g su2K0Fabc hmu hgap hRpos ψ hψnorm hψgap

/-- **`SU(2)` compact-resolvent existence of a unit inner eigenvector** on `L²(ℝ⁹)`. -/
theorem su2_ymK0Inner_exists_unit_eigenvector_of_compact_resolvent {g : ℝ}
    (hcompact : IsCompactOperator
      (friedrichsResolvent (ymK0PosSymOp 3 g su2K0Fabc))) :
    ∃ (E : ℝ) (ψ : (ymK0InnerFriedrichsUSA 3 g su2K0Fabc).domain),
      ‖(ψ : L2d (3 * 3))‖ = 1 ∧
      (ymK0InnerFriedrichsUSA 3 g su2K0Fabc).op ψ =
        ((E : ℝ) : ℂ) • (ψ : L2d (3 * 3)) :=
  ymK0Inner_exists_unit_eigenvector_of_compact_resolvent 3 g su2K0Fabc hcompact

/-- **`SU(2)` compact-embedding existence of a unit inner eigenvector** on `L²(ℝ⁹)`. -/
theorem su2_ymK0Inner_exists_unit_eigenvector_of_compactFormEmbedding {g : ℝ}
    (hcompact : su2_ymK0CompactFormEmbedding g) :
    ∃ (E : ℝ) (ψ : (ymK0InnerFriedrichsUSA 3 g su2K0Fabc).domain),
      ‖(ψ : L2d (3 * 3))‖ = 1 ∧
      (ymK0InnerFriedrichsUSA 3 g su2K0Fabc).op ψ =
        ((E : ℝ) : ℂ) • (ψ : L2d (3 * 3)) :=
  ymK0Inner_exists_unit_eigenvector_of_compactFormEmbedding 3 g su2K0Fabc hcompact

/-- **`SU(2)` uniform quadratic-form gap from a compact resolvent and simple ground
state** on `L²(ℝ⁹)`. -/
theorem su2_ymK0Inner_exists_quadForm_gap_of_compact_resolvent_simple {g : ℝ}
    (hcompact : IsCompactOperator
      (friedrichsResolvent (ymK0PosSymOp 3 g su2K0Fabc)))
    {μ : ℝ} (hμ : 0 < μ)
    (hgap : HasK0InnerFriedrichsFormGap 3 g su2K0Fabc μ)
    (hsimple : HasK0InnerSimpleGroundState 3 g su2K0Fabc μ) :
    ∃ ψ : (ymK0InnerFriedrichsUSA 3 g su2K0Fabc).domain, ∃ δ > 0,
      ‖(ψ : L2d (3 * 3))‖ = 1 ∧
      (ymK0InnerFriedrichsUSA 3 g su2K0Fabc).op ψ =
        (μ : ℂ) • (ψ : L2d (3 * 3)) ∧
      ∀ y : (ymK0InnerFriedrichsUSA 3 g su2K0Fabc).domain,
        inner ℂ (ψ : L2d (3 * 3)) (y : L2d (3 * 3)) = 0 →
          (μ + δ) * ‖(y : L2d (3 * 3))‖ ^ 2 ≤
            quadForm (ymK0InnerFriedrichsUSA 3 g su2K0Fabc).op y :=
  ymK0Inner_exists_quadForm_gap_of_compact_resolvent_simple 3 g su2K0Fabc
    hcompact hμ hgap hsimple

/-- **`SU(2)` uniform quadratic-form gap from a compact form embedding and simple ground
state** on `L²(ℝ⁹)`. -/
theorem su2_ymK0Inner_exists_quadForm_gap_of_compactFormEmbedding_simple {g : ℝ}
    (hcompact : su2_ymK0CompactFormEmbedding g)
    {μ : ℝ} (hμ : 0 < μ)
    (hgap : HasK0InnerFriedrichsFormGap 3 g su2K0Fabc μ)
    (hsimple : HasK0InnerSimpleGroundState 3 g su2K0Fabc μ) :
    ∃ ψ : (ymK0InnerFriedrichsUSA 3 g su2K0Fabc).domain, ∃ δ > 0,
      ‖(ψ : L2d (3 * 3))‖ = 1 ∧
      (ymK0InnerFriedrichsUSA 3 g su2K0Fabc).op ψ =
        (μ : ℂ) • (ψ : L2d (3 * 3)) ∧
      ∀ y : (ymK0InnerFriedrichsUSA 3 g su2K0Fabc).domain,
        inner ℂ (ψ : L2d (3 * 3)) (y : L2d (3 * 3)) = 0 →
          (μ + δ) * ‖(y : L2d (3 * 3))‖ ^ 2 ≤
            quadForm (ymK0InnerFriedrichsUSA 3 g su2K0Fabc).op y :=
  ymK0Inner_exists_quadForm_gap_of_compactFormEmbedding_simple 3 g su2K0Fabc
    hcompact hμ hgap hsimple

/-- **`SU(2)` concrete Step 3c bridge** on `L²(ℝ⁹)`: the conjugation-invariance
hypothesis is discharged by `conjL2_friedrichsResolvent_ymK0PosSymOp`. -/
theorem su2_hasK0InnerSimpleGroundState_of_friedrichsResolvent_positivityImproving_concrete
    {g : ℝ} {mu : ℝ} (hmu : 0 < mu)
    (hgap : HasK0InnerFriedrichsFormGap 3 g su2K0Fabc mu)
    (hRpos : ∀ f : L2d (3 * 3), L2Nonnegative f → f ≠ 0 →
      L2StrictlyPositive ((friedrichsResolvent (ymK0PosSymOp 3 g su2K0Fabc)) f))
    (hex : ∃ ψ : (ymK0InnerFriedrichsUSA 3 g su2K0Fabc).domain,
      ‖(ψ : L2d (3 * 3))‖ = 1 ∧
      (ymK0InnerFriedrichsUSA 3 g su2K0Fabc).op ψ =
        (mu : ℂ) • (ψ : L2d (3 * 3)) ∧
      L2Nonnegative (ψ : L2d (3 * 3))) :
    HasK0InnerSimpleGroundState 3 g su2K0Fabc mu :=
  hasK0InnerSimpleGroundState_of_friedrichsResolvent_positivityImproving_concrete
    3 g su2K0Fabc hmu hgap hRpos hex

/-- **`SU(2)` resolvent eigenvector to inner eigenvector** on `L²(ℝ⁹)`: a unit
eigenvector of the concrete resolvent at a nonzero real eigenvalue `lam` gives a unit
inner eigenvector at energy `lam⁻¹ - 1`. -/
theorem su2_ymK0Inner_resolvent_eigen_to_friedrichsOp_eigen {g : ℝ}
    {u : L2d (3 * 3)} {lam : ℝ}
    (hlam : lam ≠ 0) (hune : ‖u‖ = 1)
    (heig : friedrichsResolvent (ymK0PosSymOp 3 g su2K0Fabc) u =
      ((lam : ℝ) : ℂ) • u) :
    ∃ ψ : (ymK0InnerFriedrichsUSA 3 g su2K0Fabc).domain,
      ‖(ψ : L2d (3 * 3))‖ = 1 ∧
      (ymK0InnerFriedrichsUSA 3 g su2K0Fabc).op ψ =
        (((lam⁻¹ - 1 : ℝ) : ℂ)) • (ψ : L2d (3 * 3)) :=
  ymK0Inner_resolvent_eigen_to_friedrichsOp_eigen 3 g su2K0Fabc hlam hune heig

/-- **`SU(2)` inner eigenvector to concrete resolvent eigenvector** on `L²(ℝ⁹)`:
a unit inner eigenvector at energy `mu` gives a resolvent eigenvector at `1 / (mu + 1)`. -/
theorem su2_ymK0Inner_eigen_to_resolvent_eigen {g : ℝ} {mu : ℝ}
    (hmu1 : mu + 1 ≠ 0)
    (y : (ymK0InnerFriedrichsUSA 3 g su2K0Fabc).domain)
    (heig : (ymK0InnerFriedrichsUSA 3 g su2K0Fabc).op y =
      (mu : ℂ) • (y : L2d (3 * 3))) :
    friedrichsResolvent (ymK0PosSymOp 3 g su2K0Fabc) (y : L2d (3 * 3)) =
      ((1 / (mu + 1) : ℝ) : ℂ) • (y : L2d (3 * 3)) := by
  have heig' : friedrichsOp (ymK0PosSymOp 3 g su2K0Fabc)
      (ymK0PosSymOp_dense 3 g su2K0Fabc) y =
      (mu : ℂ) • (y : L2d (3 * 3)) := heig
  exact friedrichsOp_eigen_to_resolvent_eigen (ymK0PosSymOp 3 g su2K0Fabc)
    (ymK0PosSymOp_dense 3 g su2K0Fabc) hmu1 heig'

/-- **`SU(2)` numerical-range bound for the concrete resolvent** on `L²(ℝ⁹)`:
the core form gap gives
`Re⟪u, (P + 1)^{-1}u⟫ ≤ (1 + mu)^{-1}‖u‖²`. -/
theorem su2_ymK0_friedrichsResolvent_numericalRange_bound {g : ℝ} (hg : g ≠ 0) :
    let G := suNGaugeAlgebra 2 (by norm_num)
    ∃ a b c : Fin (2 ^ 2 - 1),
      0 < ymMomContGap g G.f a b c ∧
      ∀ u : L2d (3 * 3),
        (inner ℂ u (friedrichsResolvent (ymK0PosSymOp 3 g su2K0Fabc) u)).re ≤
          (1 / (ymMomContGap g G.f a b c + 1)) * ‖u‖ ^ 2 := by
  dsimp only
  let G := suNGaugeAlgebra 2 (by norm_num)
  obtain ⟨a, b, c, hne⟩ := suNFabc_nonabelian 2 (by norm_num)
  have hne' : G.f a b c ≠ G.f a c b := hne
  have hpos : 0 < ymMomContGap g G.f a b c := ymMomContGap_pos hg hne'
  refine ⟨a, b, c, hpos, ?_⟩
  have hcore : ∀ x : (ymK0PosSymOp 3 g su2K0Fabc).dom,
      ymMomContGap g G.f a b c * ‖(x : L2d (3 * 3))‖ ^ 2 ≤
        quadForm (ymK0PosSymOp 3 g su2K0Fabc).op x := by
    intro x
    have h := ymK0_inner_gap 3 hg su2K0Fabc hne' x
    simpa [ymK0PosSymOp] using h
  exact friedrichsResolvent_numericalRange_bound (ymK0PosSymOp 3 g su2K0Fabc)
    (le_of_lt hpos) hcore

set_option maxHeartbeats 2000000 in
/-- **`SU(2)` top eigenvector of the concrete resolvent** on `L²(ℝ⁹)`: compactness of
the concrete resolvent and positivity improving give a nonnegative unit eigenvector at
the resolvent norm. -/
theorem su2_ymK0_friedrichsResolvent_exists_nonnegative_top_eigenvector {g : ℝ}
    (hcompact : IsCompactOperator
      (friedrichsResolvent (ymK0PosSymOp 3 g su2K0Fabc)))
    (hRpos : ∀ f : L2d (3 * 3), L2Nonnegative f → f ≠ 0 →
      L2StrictlyPositive ((friedrichsResolvent (ymK0PosSymOp 3 g su2K0Fabc)) f)) :
    ∃ φ : L2d (3 * 3), ‖φ‖ = 1 ∧ L2Nonnegative φ ∧
      friedrichsResolvent (ymK0PosSymOp 3 g su2K0Fabc) φ =
        ((‖friedrichsResolvent (ymK0PosSymOp 3 g su2K0Fabc)‖ : ℝ) : ℂ) • φ := by
  haveI : Nontrivial (L2d (3 * 3)) := by
    refine ⟨⟨pgLp (1 : MvPolynomial (Fin (3 * 3)) ℂ), 0, ?_⟩⟩
    intro h
    have hmap : pgMap (d := 3 * 3) (1 : MvPolynomial (Fin (3 * 3)) ℂ) = 0 := by
      simpa [pgMap_apply] using h
    have h0 : (1 : MvPolynomial (Fin (3 * 3)) ℂ) = 0 :=
      pgMap_injective (hmap.trans (map_zero pgMap).symm)
    exact one_ne_zero h0
  let P := ymK0PosSymOp 3 g su2K0Fabc
  let R := friedrichsResolvent P
  have hRsa : IsSelfAdjoint R := friedrichsResolvent_isSelfAdjoint P
  have hRnum : ∀ x : L2d (3 * 3), 0 ≤ (inner ℂ x (R x)).re := by
    intro x
    have hre : (inner ℂ x (R x)).re = ‖formRiesz P x‖ ^ 2 := by
      rw [inner_friedrichsResolvent]
      exact BookProof.FriedrichsExtension.re_inner_self
        (F := FormSpace P) (formRiesz P x)
    rw [hre]
    exact sq_nonneg _
  obtain ⟨u, hu1, hueig⟩ :=
    exists_unit_eigenvector_of_isCompactOperator_pos R hRsa hRnum hcompact
  have hune : u ≠ 0 := by
    intro h
    rw [h] at hu1
    simp at hu1
  have hconj : ∀ f : L2d (3 * 3), R (star f) = star (R f) := by
    intro f
    have h := conjL2_friedrichsResolvent_ymK0PosSymOp 3 g su2K0Fabc f
    simpa only [conjL2_def, P, R] using h.symm
  let D : Submodule ℂ (L2d (3 * 3)) := ⊤
  let T : D →ₗ[ℂ] L2d (3 * 3) := R.toLinearMap.comp D.subtype
  have hstar_mem : ∀ x : D, star (x : L2d (3 * 3)) ∈ D := fun _ => trivial
  have hstar_comm : ∀ (x : D) (hx : star (x : L2d (3 * 3)) ∈ D),
      star (T x) = T ⟨star (x : L2d (3 * 3)), hx⟩ := by
    intro x hx
    exact (hconj (x : L2d (3 * 3))).symm
  have hueigT : T ⟨u, (trivial : u ∈ D)⟩ =
      ((‖R‖ : ℝ) : ℂ) • (⟨u, (trivial : u ∈ D)⟩ : D) := by
    change R u = ((‖R‖ : ℝ) : ℂ) • u
    exact hueig
  obtain ⟨ψ, hψnorm, hψreal, hψeig⟩ :=
    exists_l2Real_eigenvector_of_conjInvariant D T
      hstar_mem hstar_comm hueigT hune
  let w : L2d (3 * 3) := (ψ : L2d (3 * 3))
  have hwne : w ≠ 0 := by
    intro hw
    have : ‖w‖ = 0 := norm_eq_zero.mpr hw
    rw [show ‖w‖ = 1 from hψnorm] at this
    norm_num at this
  have hweig : R w = ((‖R‖ : ℝ) : ℂ) • w := by
    simpa only [w, R, T] using hψeig
  have hmax : ∀ x : L2d (3 * 3), (inner ℂ x (R x)).re ≤ ‖R‖ * ‖x‖ ^ 2 := by
    intro x
    calc (inner ℂ x (R x)).re ≤ ‖inner ℂ x (R x)‖ := Complex.re_le_norm _
      _ ≤ ‖x‖ * ‖R x‖ := norm_inner_le_norm _ _
      _ ≤ ‖x‖ * (‖R‖ * ‖x‖) := by
          gcongr
          exact R.le_opNorm x
      _ = ‖R‖ * ‖x‖ ^ 2 := by ring
  obtain ⟨φ, hφnorm, hφnonneg, hφeig⟩ :=
    exists_l2Nonnegative_eigenvector_of_positivityImproving_realEigenvector
      (R := R) hRpos hψreal hwne hweig hmax
  exact ⟨φ, hφnorm, hφnonneg, by simpa only [P, R] using hφeig⟩

/-- **`SU(2)` concrete resolvent has positive norm** on `L²(ℝ⁹)`: the shifted
resolvent is injective and the ambient space is nontrivial. -/
theorem su2_ymK0_friedrichsResolvent_norm_ne_zero {g : ℝ} :
    ‖friedrichsResolvent (ymK0PosSymOp 3 g su2K0Fabc)‖ ≠ 0 := by
  intro h0
  let P := ymK0PosSymOp 3 g su2K0Fabc
  let R := friedrichsResolvent P
  have hR0 : R = 0 := norm_eq_zero.mp h0
  haveI : Nontrivial (L2d (3 * 3)) := by
    refine ⟨⟨pgLp (1 : MvPolynomial (Fin (3 * 3)) ℂ), 0, ?_⟩⟩
    intro h
    have hmap : pgMap (d := 3 * 3) (1 : MvPolynomial (Fin (3 * 3)) ℂ) = 0 := by
      simpa [pgMap_apply] using h
    have h10 : (1 : MvPolynomial (Fin (3 * 3)) ℂ) = 0 :=
      pgMap_injective (hmap.trans (map_zero pgMap).symm)
    exact one_ne_zero h10
  obtain ⟨x, hx⟩ := exists_ne (0 : L2d (3 * 3))
  have hRx : R x = R 0 := by
    rw [hR0, ContinuousLinearMap.zero_apply, map_zero]
  exact hx (friedrichsResolvent_injective P (ymK0PosSymOp_dense 3 g su2K0Fabc) hRx)

set_option maxHeartbeats 1000000 in
-- The concrete `L²(ℝ⁹)` coercions and the resolvent norm unfold slowly here.
/-- **`SU(2)` nonnegative unit inner eigenvector from the compact resolvent** on
`L²(ℝ⁹)`: compactness of the concrete resolvent and positivity improving give a
nonnegative unit inner eigenvector at the positive resolvent energy
`‖(P + 1)⁻¹‖⁻¹ - 1`. -/
theorem su2_ymK0Inner_exists_nonnegative_unit_eigenvector_of_resolvent_compact_positivityImproving
    {g : ℝ}
    (hcompact : IsCompactOperator
      (friedrichsResolvent (ymK0PosSymOp 3 g su2K0Fabc)))
    (hRpos : ∀ f : L2d (3 * 3), L2Nonnegative f → f ≠ 0 →
      L2StrictlyPositive ((friedrichsResolvent (ymK0PosSymOp 3 g su2K0Fabc)) f)) :
    ∃ E : ℝ, -1 < E ∧
      ∃ ψ : (ymK0InnerFriedrichsUSA 3 g su2K0Fabc).domain,
        ‖(ψ : L2d (3 * 3))‖ = 1 ∧
        L2Nonnegative (ψ : L2d (3 * 3)) ∧
        (ymK0InnerFriedrichsUSA 3 g su2K0Fabc).op ψ =
          (E : ℂ) • (ψ : L2d (3 * 3)) := by
  let P := ymK0PosSymOp 3 g su2K0Fabc
  let A := ymK0InnerFriedrichsUSA 3 g su2K0Fabc
  let R := friedrichsResolvent P
  obtain ⟨φ, hφ1, hφnonneg, hφeig⟩ :=
    su2_ymK0_friedrichsResolvent_exists_nonnegative_top_eigenvector hcompact hRpos
  have hlam : ‖R‖ ≠ 0 := su2_ymK0_friedrichsResolvent_norm_ne_zero
  obtain ⟨y, hycoe, hyop⟩ :=
    friedrichsResolvent_eigen_to_friedrichsOp_eigen P (ymK0PosSymOp_dense 3 g su2K0Fabc)
      (Complex.ofReal_ne_zero.mpr hlam) hφeig
  let ψ : A.domain :=
    ⟨(y : L2d (3 * 3)),
      by simpa only [A, ymK0InnerFriedrichsUSA, friedrichsUSA_domain] using y.2⟩
  have hψcoe : (ψ : L2d (3 * 3)) = (y : L2d (3 * 3)) := rfl
  have hcast : ((((‖R‖ : ℝ) : ℂ))⁻¹ - 1) = ((‖R‖⁻¹ - 1 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_inv]
    push_cast
    ring
  refine ⟨‖R‖⁻¹ - 1, ?_, ψ, ?_, ?_, ?_⟩
  · have hpos : 0 < ‖R‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hlam)
    have hinv : 0 < ‖R‖⁻¹ := inv_pos.mpr hpos
    linarith
  · rw [hψcoe, hycoe, hφ1]
  · rw [hψcoe, hycoe]
    exact hφnonneg
  · have hop : A.op ψ = friedrichsOp P (ymK0PosSymOp_dense 3 g su2K0Fabc) y := rfl
    rw [hop, hyop, hcast, ← hycoe]

end

section CompactFormEmbedding

open scoped ENNReal
open BookProof.HermiteGraphApprox BookProof.HermiteProductBasis BookProof.HermiteLadder
open BookProof.QgOneParticleCc BookProof.QgHermiteFriedrichs
open BookProof.ChapterLinftyMultiplication

private theorem norm_sq_L2_eq_integral {d : ℕ} (u : L2d d) :
    ‖u‖ ^ 2 = ∫ x : Vd d, ‖(u : Vd d → ℂ) x‖ ^ 2 :=
  BookProof.ChapterPvmCyclicUnitary.lp2_norm_sq_eq_integral (volume : Measure (Vd d)) u

private theorem integrable_sq_norm_L2 {d : ℕ} (u : L2d d) :
    Integrable (fun x : Vd d => ‖(u : Vd d → ℂ) x‖ ^ 2) :=
  (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable u)).mp (Lp.memLp u)

private theorem integrable_norm_mul_pgFun_sq {d : ℕ} (p : MvPolynomial (Fin d) ℂ) :
    Integrable (fun x : Vd d => ‖x‖ * ‖pgFun p x‖ ^ 2) := by
  have hcont : Continuous (fun x : Vd d => ‖x‖ * ‖pgFun p x‖ ^ 2) :=
    continuous_norm.mul ((continuous_pgFun p).norm.pow 2)
  refine ((integrable_pgFun_sq' p).add
    (integrable_finset_sum (Finset.univ : Finset (Fin d))
      fun m _ => integrable_pgFun_sq' (X m * p))).mono'
    hcont.aestronglyMeasurable ?_
  filter_upwards with x
  dsimp only [Pi.add_apply]
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg x) (sq_nonneg _))]
  have hsum_x : ∑ m : Fin d, ‖pgFun (X m * p) x‖ ^ 2 = ‖x‖ ^ 2 * ‖pgFun p x‖ ^ 2 := by
    have hm : ∀ m : Fin d, ‖pgFun (X m * p) x‖ ^ 2 = x m ^ 2 * ‖pgFun p x‖ ^ 2 := by
      intro m
      simp only [pgFun, map_mul, MvPolynomial.eval_X, norm_mul, mul_pow, Complex.norm_real,
        Real.norm_eq_abs, sq_abs]
      ring
    simp_rw [hm, ← Finset.sum_mul]
    congr 1
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    exact Finset.sum_congr rfl fun m _ => by simp [sq_abs]
  change ‖x‖ * ‖pgFun p x‖ ^ 2 ≤ ‖pgFun p x‖ ^ 2 + ∑ m : Fin d, ‖pgFun (X m * p) x‖ ^ 2
  rw [hsum_x]
  nlinarith [sq_nonneg (‖x‖ - 1), norm_nonneg x, sq_nonneg ‖pgFun p x‖]

private noncomputable def hermiteTruncSpan (d : ℕ) (F : Finset (Fin d →₀ ℕ)) :
    Submodule ℂ (L2d d) :=
  Submodule.span ℂ (hermiteMvLp '' (F : Set (Fin d →₀ ℕ)))

private instance hermiteTruncSpan_finiteDimensional (d : ℕ) (F : Finset (Fin d →₀ ℕ)) :
    FiniteDimensional ℂ (hermiteTruncSpan d F) :=
  FiniteDimensional.span_of_finite ℂ (F.finite_toSet.image _)

private noncomputable def htruncCLM (d : ℕ) (F : Finset (Fin d →₀ ℕ)) :
    L2d d →L[ℂ] L2d d :=
  letI : CompleteSpace (hermiteTruncSpan d F) := FiniteDimensional.complete ℂ _
  letI : (hermiteTruncSpan d F).HasOrthogonalProjection :=
    Submodule.HasOrthogonalProjection.ofCompleteSpace _
  ((hermiteTruncSpan d F).starProjection : L2d d →L[ℂ] L2d d)

private theorem htruncCLM_apply (d : ℕ) (F : Finset (Fin d →₀ ℕ)) (v : L2d d) :
    htruncCLM d F v = htrunc v F := by
  classical
  set K := hermiteTruncSpan d F
  haveI : CompleteSpace K := FiniteDimensional.complete ℂ K
  haveI : K.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace K
  have hmem : htrunc v F ∈ K := by
    unfold htrunc
    exact Submodule.sum_mem _ fun a ha =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, ha, rfl⟩)
  have hortho : v - htrunc v F ∈ Kᗮ := by
    rw [Submodule.mem_orthogonal]
    intro y hy
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
    · intro b hb
      rcases hb with ⟨a, ha, rfl⟩
      rw [inner_sub_right]
      have h1 : inner ℂ (hermiteMvLp a) v = coef a v := rfl
      have h2 : inner ℂ (hermiteMvLp a) (htrunc v F) = coef a v := by
        rw [htrunc, inner_sum]
        simp only [inner_smul_right, inner_hermiteMvLp]
        rw [Finset.sum_eq_single a]
        · simp
        · intro b _ hba
          have hab : a ≠ b := fun h => hba h.symm
          simp [hab]
        · intro ha'; exact absurd ha ha'
      rw [h1, h2, sub_self]
    · simp
    · intro z w hz hw ihz ihw
      rw [inner_add_left, ihz, ihw, add_zero]
    · intro c z hz ihz
      rw [inner_smul_left, ihz, mul_zero]
  change K.starProjection v = htrunc v F
  exact Submodule.eq_starProjection_of_mem_orthogonal hmem hortho

private theorem isCompactOperator_htruncCLM (d : ℕ) (F : Finset (Fin d →₀ ℕ)) :
    IsCompactOperator (htruncCLM d F) := by
  refine isCompactOperator_of_finiteDimensional_range' (htruncCLM d F) ?_
  have hrange : LinearMap.range (htruncCLM d F).toLinearMap ≤ hermiteTruncSpan d F := by
    rintro _ ⟨v, rfl⟩
    change htruncCLM d F v ∈ hermiteTruncSpan d F
    rw [htruncCLM_apply]
    unfold htrunc
    exact Submodule.sum_mem _ fun a ha =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, ha, rfl⟩)
  exact Submodule.finiteDimensional_of_le hrange

private noncomputable def cutCLFun (d : ℕ) (R : ℝ) (x : Vd d) : ℂ :=
  ((cut d R x : ℝ) : ℂ)

private theorem memLp_cutCLFun {d : ℕ} (R : ℝ) :
    MemLp (cutCLFun d R) ⊤ (volume : Measure (Vd d)) := by
  refine memLp_top_of_bound
    (Complex.continuous_ofReal.comp (contDiff_cut (d := d) R).continuous).aestronglyMeasurable
    1 ?_
  filter_upwards with x
  rw [cutCLFun, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (cut_mem_Icc x).1]
  exact (cut_mem_Icc x).2

private theorem norm_cutCLFun_le_one {d : ℕ} (R : ℝ) (x : Vd d) :
    ‖cutCLFun d R x‖ ≤ 1 := by
  rw [cutCLFun, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (cut_mem_Icc x).1]
  exact (cut_mem_Icc x).2

private theorem cut_eq_zero_of_two_mul_le {d : ℕ} {R : ℝ} (hR : 0 < R) {x : Vd d}
    (hx : 2 * R ≤ ‖x‖) : cut d R x = 0 := by
  unfold cut
  refine (bump_spec d).2.2.2.2.1 _ ?_
  rw [norm_smul]
  have hnorm : ‖(R⁻¹ : ℝ)‖ = R⁻¹ := by
    rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR)]
  rw [hnorm]
  have h2 : (1 : ℝ) + 1 ≤ R⁻¹ * ‖x‖ := by
    have hmul := mul_le_mul_of_nonneg_left hx (inv_pos.mpr hR).le
    have heq : R⁻¹ * (2 * R) = 2 := by
      field_simp [ne_of_gt hR]
    rw [heq] at hmul
    linarith
  simpa using h2

private theorem norm_weight_cut_le {d : ℕ} {R : ℝ} (hR : 0 < R) (i : Fin d) (x : Vd d) :
    ‖(((x i : ℝ) : ℂ) / 2 * cutCLFun d R x)‖ ≤ R := by
  by_cases hχ : cut d R x = 0
  · simp [cutCLFun, hχ]
    positivity
  · have hx : ‖x‖ < 2 * R := by
      by_contra h
      push_neg at h
      exact hχ (cut_eq_zero_of_two_mul_le hR h)
    have hxi : |x i| ≤ ‖x‖ := coord_abs_le_norm x i
    have hhalf : |x i| / 2 ≤ R := by nlinarith
    calc ‖(((x i : ℝ) : ℂ) / 2 * cutCLFun d R x)‖
        = (|x i| / 2) * |cut d R x| := by
          rw [norm_mul]
          have h1 : ‖(((x i : ℝ) : ℂ) / 2)‖ = |x i| / 2 := by
            rw [show (((x i : ℝ) : ℂ) / 2) = ((x i / 2 : ℝ) : ℂ) by push_cast; ring]
            rw [Complex.norm_real, Real.norm_eq_abs, abs_div,
              abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          have h2 : ‖cutCLFun d R x‖ = |cut d R x| := by
            rw [cutCLFun, Complex.norm_real, Real.norm_eq_abs]
          rw [h1, h2]
      _ ≤ (|x i| / 2) * 1 := by
          exact mul_le_mul_of_nonneg_left (by
            rw [abs_of_nonneg (cut_mem_Icc x).1]; exact (cut_mem_Icc x).2) (by positivity)
      _ ≤ R := by linarith

private theorem norm_pgLp_sub_cut_le {d : ℕ} {R : ℝ} (hR : 0 < R)
    (p : MvPolynomial (Fin d) ℂ) :
    ‖pgLp p - multOp (cutCLFun d R) (memLp_cutCLFun R) (pgLp p)‖ ^ 2
      ≤ (1 / R) * ∫ x : Vd d, ‖x‖ * ‖pgFun p x‖ ^ 2 := by
  set u := pgLp p
  set v := multOp (cutCLFun d R) (memLp_cutCLFun R) u
  rw [norm_sq_L2_eq_integral (u - v)]
  have hdiff : (((u - v : L2d d) : Vd d → ℂ)) =ᵐ[volume]
      fun x : Vd d => (1 - cutCLFun d R x) * pgFun p x := by
    filter_upwards [Lp.coeFn_sub u v, pgLp_coeFn p,
      multOp_coeFn (cutCLFun d R) (memLp_cutCLFun R) u] with x hsub hu hv
    have hu' : (u : Vd d → ℂ) x = pgFun p x := hu
    rw [hsub, Pi.sub_apply, hv, hu', cutCLFun]
    ring
  have hpt : ∀ᵐ x ∂(volume : Measure (Vd d)),
      ‖((u - v : L2d d) : Vd d → ℂ) x‖ ^ 2
        ≤ (1 / R) * (‖x‖ * ‖pgFun p x‖ ^ 2) := by
    filter_upwards [hdiff] with x hx
    rw [hx, norm_mul, mul_pow]
    have hchi : ‖1 - cutCLFun d R x‖ ^ 2 ≤ ‖x‖ / R := by
      by_cases hxR : ‖x‖ ≤ R
      · have h1 : cutCLFun d R x = 1 := by
          rw [cutCLFun, cut_eq_one hR hxR]
          norm_num
        simp [h1]
        positivity
      · have hgt : R < ‖x‖ := lt_of_not_ge hxR
        have hχ0 : 0 ≤ cut d R x := (cut_mem_Icc x).1
        have hχ1 : cut d R x ≤ 1 := (cut_mem_Icc x).2
        have hnorm : ‖1 - cutCLFun d R x‖ ≤ 1 := by
          rw [show 1 - cutCLFun d R x = ((1 - cut d R x : ℝ) : ℂ) by
            unfold cutCLFun; push_cast; ring]
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
          linarith
        have hsq : ‖1 - cutCLFun d R x‖ ^ 2 ≤ 1 := by
          nlinarith [norm_nonneg (1 - cutCLFun d R x)]
        have hdiv : (1 : ℝ) ≤ ‖x‖ / R := by
          rw [one_le_div hR]; exact le_of_lt hgt
        linarith
    have hpow : ‖1 - cutCLFun d R x‖ ^ 2 * ‖pgFun p x‖ ^ 2
        ≤ (‖x‖ / R) * ‖pgFun p x‖ ^ 2 :=
      mul_le_mul_of_nonneg_right hchi (sq_nonneg _)
    have hrewrite : (1 / R) * (‖x‖ * ‖pgFun p x‖ ^ 2)
        = (‖x‖ / R) * ‖pgFun p x‖ ^ 2 := by ring
    rw [hrewrite]
    exact hpow
  calc ∫ x : Vd d, ‖((u - v : L2d d) : Vd d → ℂ) x‖ ^ 2
      ≤ ∫ x : Vd d, (1 / R) * (‖x‖ * ‖pgFun p x‖ ^ 2) :=
        integral_mono_ae (integrable_sq_norm_L2 (u - v))
          ((integrable_norm_mul_pgFun_sq p).const_mul (1 / R)) hpt
    _ = (1 / R) * ∫ x : Vd d, ‖x‖ * ‖pgFun p x‖ ^ 2 := by rw [integral_const_mul]

private theorem norm_cut_mulLp_sq_le {d : ℕ} (R : ℝ) (p : MvPolynomial (Fin d) ℂ) :
    ‖multOp (cutCLFun d R) (memLp_cutCLFun R) (pgLp p)‖ ^ 2
      ≤ ‖pgLp p‖ ^ 2 := by
  set u := pgLp p
  set v := multOp (cutCLFun d R) (memLp_cutCLFun R) u
  rw [norm_sq_L2_eq_integral v, norm_sq_L2_eq_integral u]
  have hpt : ∀ᵐ x ∂(volume : Measure (Vd d)),
      ‖(v : Vd d → ℂ) x‖ ^ 2 ≤ ‖(u : Vd d → ℂ) x‖ ^ 2 := by
    filter_upwards [multOp_coeFn (cutCLFun d R) (memLp_cutCLFun R) u] with x hx
    rw [hx, norm_mul, mul_pow]
    have hχ := norm_cutCLFun_le_one R x
    have hsq : ‖cutCLFun d R x‖ ^ 2 ≤ 1 := by
      nlinarith [norm_nonneg (cutCLFun d R x)]
    calc ‖cutCLFun d R x‖ ^ 2 * ‖(u : Vd d → ℂ) x‖ ^ 2
        ≤ 1 * ‖(u : Vd d → ℂ) x‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
      _ = ‖(u : Vd d → ℂ) x‖ ^ 2 := one_mul _
  exact integral_mono_ae (integrable_sq_norm_L2 v) (integrable_sq_norm_L2 u) hpt

private noncomputable def annCutLp {d : ℕ} {R : ℝ} (hR : 0 < R)
    (p : MvPolynomial (Fin d) ℂ) (i : Fin d) : L2d d :=
  MemLp.toLp (annFun i (cutFun R p))
    ((contDiff_annFun (contDiff_cutFun R p) i).continuous.memLp_of_hasCompactSupport
      (hasCompactSupport_annFun (hasCompactSupport_cutFun hR p) i))

private theorem annCutLp_coeFn {d : ℕ} {R : ℝ} (hR : 0 < R)
    (p : MvPolynomial (Fin d) ℂ) (i : Fin d) :
    ((annCutLp hR p i : L2d d) : Vd d → ℂ) =ᵐ[volume] annFun i (cutFun R p) :=
  MemLp.coeFn_toLp _

private theorem norm_annFun_cutFun_le {d : ℕ} {R C : ℝ} (hR : 0 < R)
    (hder : ∀ x : Vd d, ∀ j : Fin d, ‖dcoord j (cutCLFun d R) x‖ ≤ C / R)
    (p : MvPolynomial (Fin d) ℂ) (i : Fin d) (x : Vd d) :
    ‖annFun i (cutFun R p) x‖
      ≤ (C / R + R) * ‖pgFun p x‖ + ‖dcoord i (pgFun p) x‖ := by
  have hχfun : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (cutCLFun d R) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_cut R)
  have hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (pgFun p) := contDiff_pgFun p
  have hderiv : dcoord i (cutFun R p) x =
      cutCLFun d R x * dcoord i (pgFun p) x +
        pgFun p x * dcoord i (cutCLFun d R) x := by
    have h := congrFun (dcoord_mul hχfun hf i) x
    simpa [cutFun, cutCLFun] using h
  have hterm : annFun i (cutFun R p) x =
      cutCLFun d R x * dcoord i (pgFun p) x +
        pgFun p x * (dcoord i (cutCLFun d R) x + (((x i : ℝ) : ℂ) / 2) * cutCLFun d R x) := by
    simp only [annFun]
    rw [hderiv]
    unfold cutFun cutCLFun
    ring
  rw [hterm]
  calc ‖cutCLFun d R x * dcoord i (pgFun p) x +
        pgFun p x * (dcoord i (cutCLFun d R) x + (((x i : ℝ) : ℂ) / 2) * cutCLFun d R x)‖
      ≤ ‖cutCLFun d R x * dcoord i (pgFun p) x‖ +
          ‖pgFun p x * (dcoord i (cutCLFun d R) x +
            (((x i : ℝ) : ℂ) / 2) * cutCLFun d R x)‖ := norm_add_le _ _
    _ = ‖cutCLFun d R x‖ * ‖dcoord i (pgFun p) x‖ +
          ‖pgFun p x‖ * ‖dcoord i (cutCLFun d R) x +
            (((x i : ℝ) : ℂ) / 2) * cutCLFun d R x‖ := by rw [norm_mul, norm_mul]
    _ ≤ 1 * ‖dcoord i (pgFun p) x‖ +
          ‖pgFun p x‖ * (‖dcoord i (cutCLFun d R) x‖ +
            ‖(((x i : ℝ) : ℂ) / 2) * cutCLFun d R x‖) := by
          gcongr
          · exact norm_cutCLFun_le_one R x
          · exact norm_add_le _ _
    _ ≤ 1 * ‖dcoord i (pgFun p) x‖ +
          ‖pgFun p x‖ * (C / R + R) := by
          gcongr
          · exact hder x i
          · exact norm_weight_cut_le hR i x
    _ = (C / R + R) * ‖pgFun p x‖ + ‖dcoord i (pgFun p) x‖ := by ring

private theorem annCutLp_norm_sq_le {d : ℕ} {R C : ℝ} (hR0 : 0 < R) (hC : 0 ≤ C)
    (hder : ∀ x : Vd d, ∀ j : Fin d, ‖dcoord j (cutCLFun d R) x‖ ≤ C / R)
    (p : MvPolynomial (Fin d) ℂ) (i : Fin d) :
    ‖annCutLp hR0 p i‖ ^ 2 ≤
      2 * (C / R + R) ^ 2 * ‖pgLp p‖ ^ 2 + 2 * ‖pgLp (momOp i p)‖ ^ 2 := by
  rw [norm_sq_L2_eq_integral (annCutLp hR0 p i)]
  have heq : (fun x : Vd d => ‖((annCutLp hR0 p i : L2d d) : Vd d → ℂ) x‖ ^ 2)
      =ᵐ[volume] fun x : Vd d => ‖annFun i (cutFun R p) x‖ ^ 2 := by
    filter_upwards [annCutLp_coeFn hR0 p i] with x hx
    rw [hx]
  rw [integral_congr_ae heq]
  have hpt : ∀ᵐ x ∂(volume : Measure (Vd d)),
      ‖annFun i (cutFun R p) x‖ ^ 2 ≤
        2 * (C / R + R) ^ 2 * ‖pgFun p x‖ ^ 2 +
          2 * ‖dcoord i (pgFun p) x‖ ^ 2 := by
    filter_upwards with x
    have h := norm_annFun_cutFun_le hR0 hder p i x
    have hnn1 : 0 ≤ ‖annFun i (cutFun R p) x‖ := norm_nonneg _
    have hnn2 : 0 ≤ (C / R + R) * ‖pgFun p x‖ + ‖dcoord i (pgFun p) x‖ := by
      have hcR : 0 ≤ C / R + R := add_nonneg (div_nonneg hC hR0.le) hR0.le
      positivity
    nlinarith [sq_nonneg (‖annFun i (cutFun R p) x‖),
      sq_nonneg ((C / R + R) * ‖pgFun p x‖ + ‖dcoord i (pgFun p) x‖),
      sq_nonneg ((C / R + R) * ‖pgFun p x‖ - ‖dcoord i (pgFun p) x‖)]
  have hAnn_int : Integrable (fun x : Vd d => ‖annFun i (cutFun R p) x‖ ^ 2) := by
    have hcont : Continuous (fun x : Vd d => annFun i (cutFun R p) x) :=
      (contDiff_annFun (contDiff_cutFun R p) i).continuous
    exact (memLp_two_iff_integrable_sq_norm hcont.aestronglyMeasurable).mp
      (hcont.memLp_of_hasCompactSupport
        (hasCompactSupport_annFun (hasCompactSupport_cutFun hR0 p) i))
  have hder_int : Integrable (fun x : Vd d => ‖dcoord i (pgFun p) x‖ ^ 2) := by
    simpa [dcoord_pgFun p i] using integrable_pgFun_sq' (coreD i p)
  have hrhs_int : Integrable (fun x : Vd d =>
      2 * (C / R + R) ^ 2 * ‖pgFun p x‖ ^ 2 + 2 * ‖dcoord i (pgFun p) x‖ ^ 2) :=
    ((integrable_pgFun_sq' p).const_mul _).add (hder_int.const_mul 2)
  have hcalc : ∀ C0 : ℝ, ∫ x : Vd d, C0 * ‖pgFun p x‖ ^ 2
      = C0 * ‖pgLp p‖ ^ 2 := fun C0 => by
    rw [integral_const_mul, ← norm_pgLp_sq_eq_int p]
  have hcalcD : ∫ x : Vd d, ‖dcoord i (pgFun p) x‖ ^ 2
      = ‖pgLp (coreD i p)‖ ^ 2 := by
    rw [show (fun x : Vd d => ‖dcoord i (pgFun p) x‖ ^ 2)
        = fun x => ‖pgFun (coreD i p) x‖ ^ 2 by
          funext x; rw [dcoord_pgFun p i]]
    rw [← norm_pgLp_sq_eq_int (coreD i p)]
  have hmom : momOp i p = (-Complex.I) • coreD i p := by
    rw [momOp_apply, coreD]
    congr 1
    congr 1
    rw [MvPolynomial.smul_eq_C_mul]
    norm_num
  have hnorm_mom : ‖pgLp (coreD i p)‖ = ‖pgLp (momOp i p)‖ := by
    have hpg : pgLp (momOp i p) = (-Complex.I) • pgLp (coreD i p) := by
      rw [hmom, pgLp_smul']
    rw [hpg, norm_smul, norm_neg, Complex.norm_I, one_mul]
  have hcalcD2 : ∫ x : Vd d, 2 * ‖dcoord i (pgFun p) x‖ ^ 2
      = 2 * ‖pgLp (coreD i p)‖ ^ 2 := by
    rw [integral_const_mul, hcalcD]
  calc ∫ x : Vd d, ‖annFun i (cutFun R p) x‖ ^ 2
      ≤ ∫ x : Vd d, (2 * (C / R + R) ^ 2 * ‖pgFun p x‖ ^ 2 +
          2 * ‖dcoord i (pgFun p) x‖ ^ 2) :=
        integral_mono_ae hAnn_int hrhs_int hpt
    _ = 2 * (C / R + R) ^ 2 * ‖pgLp p‖ ^ 2 +
          2 * ‖pgLp (coreD i p)‖ ^ 2 := by
        rw [integral_add ((integrable_pgFun_sq' p).const_mul _) (hder_int.const_mul 2),
          hcalc, hcalcD2]
    _ = 2 * (C / R + R) ^ 2 * ‖pgLp p‖ ^ 2 +
          2 * ‖pgLp (momOp i p)‖ ^ 2 := by rw [hnorm_mom]


private theorem htrunc_tail_bound_cutFun' {d : ℕ} {R C : ℝ} (hR0 : 0 < R) (hC : 0 ≤ C)
    (hder : ∀ x : Vd d, ∀ j : Fin d, ‖dcoord j (cutCLFun d R) x‖ ≤ C / R)
    (p : MvPolynomial (Fin d) ℂ) (N : ℕ) :
    let v := multOp (cutCLFun d R) (memLp_cutCLFun R) (pgLp p)
    ((N + 1 : ℕ) : ℝ) * ‖v - htrunc v (degreeLE d N)‖ ^ 2
      ≤ (1 + 2 * (d : ℝ) * (C / R + R) ^ 2) * ‖pgLp p‖ ^ 2 +
          2 * ∑ i : Fin d, ‖pgLp (momOp i p)‖ ^ 2 := by
  intro v
  have hv : (v : Vd d → ℂ) =ᵐ[volume] cutFun R p := by
    filter_upwards [multOp_coeFn (cutCLFun d R) (memLp_cutCLFun R) (pgLp p),
      pgLp_coeFn p] with x hx hu
    rw [hx, hu, cutFun]
    rfl
  have htail := htrunc_tail_bound_of_ann (contDiff_cutFun R p)
    (hasCompactSupport_cutFun hR0 p) hv (fun i => annCutLp hR0 p i)
    (fun i => annCutLp_coeFn hR0 p i) N
  have hcut := norm_cut_mulLp_sq_le R p
  have hsum : ∑ i : Fin d, ‖annCutLp hR0 p i‖ ^ 2
      ≤ ∑ i : Fin d, (2 * (C / R + R) ^ 2 * ‖pgLp p‖ ^ 2 +
          2 * ‖pgLp (momOp i p)‖ ^ 2) :=
    Finset.sum_le_sum fun i _ => annCutLp_norm_sq_le hR0 hC hder p i
  calc ((N + 1 : ℕ) : ℝ) * ‖v - htrunc v (degreeLE d N)‖ ^ 2
      ≤ ‖v‖ ^ 2 + ∑ i : Fin d, ‖annCutLp hR0 p i‖ ^ 2 := htail
    _ ≤ ‖pgLp p‖ ^ 2 + ∑ i : Fin d,
          (2 * (C / R + R) ^ 2 * ‖pgLp p‖ ^ 2 + 2 * ‖pgLp (momOp i p)‖ ^ 2) :=
        add_le_add hcut hsum
    _ = (1 + 2 * (d : ℝ) * (C / R + R) ^ 2) * ‖pgLp p‖ ^ 2 +
          2 * ∑ i : Fin d, ‖pgLp (momOp i p)‖ ^ 2 := by
        simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
        rw [← Finset.mul_sum]
        ring

private noncomputable def approxFormExt (Nc : ℕ) (g : ℝ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) (R : ℝ) (N : ℕ) :
    FormSpace (ymK0PosSymOp Nc g fabc) →L[ℂ] L2d (3 * Nc) :=
  (htruncCLM (3 * Nc) (degreeLE (3 * Nc) N)).comp
    ((multOp (cutCLFun (3 * Nc) R) (memLp_cutCLFun R)).comp
      (formExt (ymK0PosSymOp Nc g fabc)))

private theorem isCompactOperator_approxFormExt (Nc : ℕ) (g : ℝ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) (R : ℝ) (N : ℕ) :
    IsCompactOperator (approxFormExt Nc g fabc R N) := by
  refine isCompactOperator_of_finiteDimensional_range' _ ?_
  have hrange : LinearMap.range (approxFormExt Nc g fabc R N).toLinearMap ≤
      hermiteTruncSpan (3 * Nc) (degreeLE (3 * Nc) N) := by
    rintro _ ⟨x, rfl⟩
    change htruncCLM (3 * Nc) (degreeLE (3 * Nc) N)
      (multOp (cutCLFun (3 * Nc) R) (memLp_cutCLFun R)
        (formExt (ymK0PosSymOp Nc g fabc) x)) ∈ _ 
    rw [htruncCLM_apply]
    unfold htrunc
    exact Submodule.sum_mem _ fun a ha =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, ha, rfl⟩)
  exact Submodule.finiteDimensional_of_le hrange

set_option maxHeartbeats 3000000 in
-- The cutoff and Hermite-tail estimates need a larger heartbeat budget.
private theorem norm_formExt_sub_approxFormExt_dom_le (Nc : ℕ) (g : ℝ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ)
    {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hconf : ∀ p : MvPolynomial (Fin (3 * Nc)) ℂ,
      c₁ * (∑ m : Fin (3 * Nc), ‖pgLp (momOp m p)‖ ^ 2) +
        c₂ * ∫ x : Vd (3 * Nc), ‖x‖ * ‖pgFun p x‖ ^ 2 ≤
          quadForm (ymK0Model Nc g fabc).innerHam ⟨pgLp p, pgLp_mem_core p⟩)
    (C : ℝ) (hC : 0 ≤ C)
    (hderAll : ∀ (R' : ℝ), 1 ≤ R' → ∀ (x : Vd (3 * Nc)) (j : Fin (3 * Nc)),
      ‖dcoord j (cutCLFun (3 * Nc) R') x‖ ≤ C / R')
    {R : ℝ} (hR : 1 ≤ R) (N : ℕ)
    (x : FormDom (ymK0PosSymOp Nc g fabc)) :
    ‖formExt (ymK0PosSymOp Nc g fabc) (x : FormSpace (ymK0PosSymOp Nc g fabc)) -
        approxFormExt Nc g fabc R N (x : FormSpace (ymK0PosSymOp Nc g fabc))‖
      ≤ (Real.sqrt (1 / (c₂ * R)) +
          Real.sqrt (max (1 + 2 * ((3 * Nc : ℕ) : ℝ) * (C / R + R) ^ 2) (2 / c₁)
            / ((N : ℝ) + 1))) * ‖(x : FormSpace (ymK0PosSymOp Nc g fabc))‖ := by
  let P := ymK0PosSymOp Nc g fabc
  obtain ⟨p, hp⟩ := x.toDom.2
  have hu_eq : ((x.toDom : P.dom) : L2d (3 * Nc)) = pgLp p := by
    simpa [P, BookProof.HermiteProductCore.pgMap_apply] using hp.symm
  have hu : x.toAmbient = pgLp p := by
    change ((x.toDom : P.dom) : L2d (3 * Nc)) = pgLp p
    exact hu_eq
  have hxdom : x.toDom = (⟨pgLp p, pgLp_mem_core p⟩ : P.dom) := by
    apply Subtype.ext
    exact hu_eq
  have hx_eq : x = (⟨pgLp p, pgLp_mem_core p⟩ : P.dom) := Subtype.ext hu_eq
  have hQ : quadForm P.op x =
      quadForm (ymK0Model Nc g fabc).innerHam ⟨pgLp p, pgLp_mem_core p⟩ := by
    rw [hx_eq]
    rfl
  have hnorm_x : ‖x‖ ^ 2 = ‖pgLp p‖ ^ 2 + quadForm P.op x := by
    rw [FormDom.norm_sq_eq (P := P) x, hu]
    unfold quadForm
    rw [← hu]
    rfl
  let u := pgLp p
  let v := multOp (cutCLFun (3 * Nc) R) (memLp_cutCLFun R) u
  have hform : formExt P (x : FormSpace P) = u := by
    rw [formExt_coe]
    exact hu
  have happrox : approxFormExt Nc g fabc R N (x : FormSpace P) =
      htrunc v (degreeLE (3 * Nc) N) := by
    simp only [approxFormExt, P, ContinuousLinearMap.comp_apply]
    rw [formExt_coe, hu]
    rw [htruncCLM_apply]
  have hR0 : (0 : ℝ) < R := lt_of_lt_of_le zero_lt_one hR
  have htri : ‖u - htrunc v (degreeLE (3 * Nc) N)‖
      ≤ ‖u - v‖ + ‖v - htrunc v (degreeLE (3 * Nc) N)‖ := by
    have hsplit : u - htrunc v (degreeLE (3 * Nc) N) =
        (u - v) + (v - htrunc v (degreeLE (3 * Nc) N)) := by abel
    rw [hsplit]
    exact norm_add_le _ _
  have hQeq : quadForm P.op x =
      quadForm (ymK0Model Nc g fabc).innerHam ⟨pgLp p, pgLp_mem_core p⟩ := hQ
  set W := ∫ x : Vd (3 * Nc), ‖x‖ * ‖pgFun p x‖ ^ 2
  set S := ∑ m : Fin (3 * Nc), ‖pgLp (momOp m p)‖ ^ 2
  have hconf_p := hconf p
  have hW_nonneg : 0 ≤ W := integral_nonneg fun x => by positivity
  have hS_nonneg : 0 ≤ S := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hQ_nonneg : 0 ≤ quadForm P.op x := P.pos x
  have hconf_p' : c₁ * S + c₂ * W ≤ quadForm P.op x := by
    rw [hQeq]
    exact hconf_p
  have hc₂W_le : c₂ * W ≤ quadForm P.op x :=
    (le_add_of_nonneg_left (mul_nonneg hc₁.le hS_nonneg)).trans hconf_p'
  have hcut_sq0 := norm_pgLp_sub_cut_le hR0 p
  -- hcut_sq0 is for u - v with u = pgLp p and v.
  have hcut_sq : ‖u - v‖ ^ 2 ≤ (1 / (c₂ * R)) * ‖x‖ ^ 2 := by
    have h1 : ‖u - v‖ ^ 2 ≤ (1 / R) * W := hcut_sq0
    have h2 : (1 / R) * W ≤ (1 / (c₂ * R)) * quadForm P.op x := by
      have hcR : 0 < c₂ * R := mul_pos hc₂ hR0
      have : (1 / R) * W = (1 / (c₂ * R)) * (c₂ * W) := by
        field_simp [ne_of_gt hR0, ne_of_gt hcR]
      rw [this]
      exact mul_le_mul_of_nonneg_left hc₂W_le (by positivity)
    have hQ_le : quadForm P.op x ≤ ‖x‖ ^ 2 := by
      rw [hnorm_x]; linarith [sq_nonneg ‖pgLp p‖]
    have h3 : (1 / (c₂ * R)) * quadForm P.op x ≤ (1 / (c₂ * R)) * ‖x‖ ^ 2 :=
      mul_le_mul_of_nonneg_left hQ_le (by positivity)
    exact h1.trans (h2.trans h3)
  have hcut_le : ‖u - v‖
      ≤ Real.sqrt (1 / (c₂ * R)) * ‖(x : FormSpace P)‖ := by
    have hxnorm : ‖(x : FormSpace P)‖ = ‖x‖ := UniformSpace.Completion.norm_coe x
    rw [hxnorm]
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    exact hcut_sq
  have htail_bound := htrunc_tail_bound_cutFun' hR0 hC (hderAll R hR) p N
  -- htail_bound for v exactly
  set K_R := max (1 + 2 * ((3 * Nc : ℕ) : ℝ) * (C / R + R) ^ 2) (2 / c₁)
  have hKN1 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have htail_sq : ‖v - htrunc v (degreeLE (3 * Nc) N)‖ ^ 2
      ≤ (K_R / ((N : ℝ) + 1)) * ‖x‖ ^ 2 := by
    have hS_le : c₁ * S ≤ quadForm P.op x :=
      (le_add_of_nonneg_right (mul_nonneg hc₂.le hW_nonneg)).trans hconf_p'
    have hS_bound : 2 * S ≤ (2 / c₁) * quadForm P.op x := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hc₁]
      linarith
    have hcoef1 : 0 ≤ 1 + 2 * ((3 * Nc : ℕ) : ℝ) * (C / R + R) ^ 2 := by positivity
    have hcoef2 : 0 ≤ 2 / c₁ := by positivity
    have hu_sq_nonneg : 0 ≤ ‖u‖ ^ 2 := sq_nonneg _
    have h1 : (1 + 2 * ((3 * Nc : ℕ) : ℝ) * (C / R + R) ^ 2) * ‖u‖ ^ 2
        ≤ K_R * ‖u‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) hu_sq_nonneg
    have h2 : (2 / c₁) * quadForm P.op x ≤ K_R * quadForm P.op x :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) hQ_nonneg
    have hcomb : (1 + 2 * ((3 * Nc : ℕ) : ℝ) * (C / R + R) ^ 2) * ‖u‖ ^ 2 +
          2 * S ≤ K_R * ‖x‖ ^ 2 := by
      have hx2 : ‖x‖ ^ 2 = ‖u‖ ^ 2 + quadForm P.op x := by
        rw [hnorm_x]
      have hC1 : (1 + 2 * ((3 * Nc : ℕ) : ℝ) * (C / R + R) ^ 2) * ‖u‖ ^ 2 +
          2 * S ≤ (1 + 2 * ((3 * Nc : ℕ) : ℝ) * (C / R + R) ^ 2) * ‖u‖ ^ 2 +
            (2 / c₁) * quadForm P.op x := add_le_add le_rfl hS_bound
      have hC2 : (1 + 2 * ((3 * Nc : ℕ) : ℝ) * (C / R + R) ^ 2) * ‖u‖ ^ 2 +
          (2 / c₁) * quadForm P.op x ≤ K_R * ‖u‖ ^ 2 + K_R * quadForm P.op x :=
        add_le_add h1 h2
      calc (1 + 2 * ((3 * Nc : ℕ) : ℝ) * (C / R + R) ^ 2) * ‖u‖ ^ 2 + 2 * S
          ≤ (1 + 2 * ((3 * Nc : ℕ) : ℝ) * (C / R + R) ^ 2) * ‖u‖ ^ 2 +
              (2 / c₁) * quadForm P.op x := hC1
        _ ≤ K_R * ‖u‖ ^ 2 + K_R * quadForm P.op x := hC2
        _ = K_R * (‖u‖ ^ 2 + quadForm P.op x) := by ring
        _ = K_R * ‖x‖ ^ 2 := by rw [← hx2]
    have htail1 : ((N + 1 : ℕ) : ℝ) *
        ‖v - htrunc v (degreeLE (3 * Nc) N)‖ ^ 2 ≤ K_R * ‖x‖ ^ 2 :=
      htail_bound.trans hcomb
    have htail1' : ((N : ℝ) + 1) *
        ‖v - htrunc v (degreeLE (3 * Nc) N)‖ ^ 2 ≤ K_R * ‖x‖ ^ 2 := by
      simpa [Nat.cast_add, Nat.cast_one] using htail1
    rw [div_mul_eq_mul_div, le_div_iff₀ hKN1]
    linarith
  have htail_le : ‖v - htrunc v (degreeLE (3 * Nc) N)‖
      ≤ Real.sqrt (K_R / ((N : ℝ) + 1)) * ‖(x : FormSpace P)‖ := by
    have hxnorm : ‖(x : FormSpace P)‖ = ‖x‖ := UniformSpace.Completion.norm_coe x
    rw [hxnorm]
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    exact htail_sq
  have hbound : ‖formExt P (x : FormSpace P) -
      approxFormExt Nc g fabc R N (x : FormSpace P)‖
      ≤ (Real.sqrt (1 / (c₂ * R)) + Real.sqrt (K_R / ((N : ℝ) + 1))) *
          ‖(x : FormSpace P)‖ := by
    rw [hform, happrox]
    calc ‖u - htrunc v (degreeLE (3 * Nc) N)‖
        ≤ ‖u - v‖ + ‖v - htrunc v (degreeLE (3 * Nc) N)‖ := htri
      _ ≤ Real.sqrt (1 / (c₂ * R)) * ‖(x : FormSpace P)‖ +
            Real.sqrt (K_R / ((N : ℝ) + 1)) * ‖(x : FormSpace P)‖ :=
          add_le_add hcut_le htail_le
      _ = (Real.sqrt (1 / (c₂ * R)) + Real.sqrt (K_R / ((N : ℝ) + 1))) *
            ‖(x : FormSpace P)‖ := by ring
  simpa [K_R] using hbound


set_option maxHeartbeats 800000 in
-- The operator-norm estimate combines the cutoff and Hermite-tail bounds.
private theorem norm_formExt_sub_approxFormExt_le (Nc : ℕ) (g : ℝ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ)
    {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hconf : ∀ p : MvPolynomial (Fin (3 * Nc)) ℂ,
      c₁ * (∑ m : Fin (3 * Nc), ‖pgLp (momOp m p)‖ ^ 2) +
        c₂ * ∫ x : Vd (3 * Nc), ‖x‖ * ‖pgFun p x‖ ^ 2 ≤
          quadForm (ymK0Model Nc g fabc).innerHam ⟨pgLp p, pgLp_mem_core p⟩)
    (C : ℝ) (hC : 0 ≤ C)
    (hderAll : ∀ (R' : ℝ), 1 ≤ R' → ∀ (x : Vd (3 * Nc)) (j : Fin (3 * Nc)),
      ‖dcoord j (cutCLFun (3 * Nc) R') x‖ ≤ C / R')
    {R : ℝ} (hR : 1 ≤ R) (N : ℕ) :
    ‖formExt (ymK0PosSymOp Nc g fabc) - approxFormExt Nc g fabc R N‖
      ≤ Real.sqrt (1 / (c₂ * R)) +
          Real.sqrt (max (1 + 2 * ((3 * Nc : ℕ) : ℝ) * (C / R + R) ^ 2) (2 / c₁)
            / ((N : ℝ) + 1)) := by
  let P := ymK0PosSymOp Nc g fabc
  let B := Real.sqrt (1 / (c₂ * R)) +
    Real.sqrt (max (1 + 2 * ((3 * Nc : ℕ) : ℝ) * (C / R + R) ^ 2) (2 / c₁)
      / ((N : ℝ) + 1))
  have hB0 : 0 ≤ B := add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  refine ContinuousLinearMap.opNorm_le_bound _ hB0 fun k => ?_
  let T : FormSpace P →L[ℂ] L2d (3 * Nc) :=
    formExt P - approxFormExt Nc g fabc R N
  have hclosed : IsClosed {k : FormSpace P | ‖T k‖ ≤ B * ‖k‖} :=
    isClosed_le T.continuous.norm (continuous_const.mul continuous_norm)
  have hdom : ∀ x : FormDom P, ‖T ((UniformSpace.Completion.toComplL
      (𝕜 := ℂ) (E := FormDom P)) x)‖
        ≤ B * ‖(UniformSpace.Completion.toComplL (𝕜 := ℂ) (E := FormDom P)) x‖ := by
    intro x
    have hx := norm_formExt_sub_approxFormExt_dom_le Nc g fabc hc₁ hc₂ hconf C hC
      hderAll hR N x
    simpa [T, B, ContinuousLinearMap.sub_apply] using hx
  have hprop := isClosed_property (FormDom.denseRange_toComplL P) hclosed hdom k
  have hdiff : T k = formExt P k - approxFormExt Nc g fabc R N k := rfl
  rw [hdiff]
  simpa [B] using hprop


set_option maxHeartbeats 1500000 in
-- The explicit dying sequence bound needs a larger heartbeat budget.
private theorem approxFormExt_seq_bound (Nc : ℕ) (g : ℝ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ)
    {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hconf : ∀ p : MvPolynomial (Fin (3 * Nc)) ℂ,
      c₁ * (∑ m : Fin (3 * Nc), ‖pgLp (momOp m p)‖ ^ 2) +
        c₂ * ∫ x : Vd (3 * Nc), ‖x‖ * ‖pgFun p x‖ ^ 2 ≤
          quadForm (ymK0Model Nc g fabc).innerHam ⟨pgLp p, pgLp_mem_core p⟩)
    (C : ℝ) (hC : 0 ≤ C)
    (hderAll : ∀ (R' : ℝ), 1 ≤ R' → ∀ (x : Vd (3 * Nc)) (j : Fin (3 * Nc)),
      ‖dcoord j (cutCLFun (3 * Nc) R') x‖ ≤ C / R')
    (n : ℕ) :
    ‖formExt (ymK0PosSymOp Nc g fabc) -
        approxFormExt Nc g fabc ((n : ℝ) + 1) ((n + 1) ^ 3)‖
      ≤ 2 * Real.sqrt
          (max (max (1 + 2 * ((3 * Nc : ℕ) : ℝ) * (C + 1) ^ 2) (2 / c₁)) (1 / c₂)
            / ((n : ℝ) + 1)) := by
  let P := ymK0PosSymOp Nc g fabc
  set r : ℝ := (n : ℝ) + 1
  set M : ℕ := (n + 1) ^ 3
  have hr_ge : 1 ≤ r := by
    dsimp [r]
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith
  have hrpos : 0 < r := lt_of_lt_of_le zero_lt_one hr_ge
  let Kc := max (1 + 2 * ((3 * Nc : ℕ) : ℝ) * (C + 1) ^ 2) (2 / c₁)
  let Kall := max Kc (1 / c₂)
  have hKc_nonneg : 0 ≤ Kc := by
    have h1 : 0 ≤ 1 + 2 * ((3 * Nc : ℕ) : ℝ) * (C + 1) ^ 2 := by positivity
    exact le_trans h1 (le_max_left _ _)
  have hKall_nonneg : 0 ≤ Kall := le_trans hKc_nonneg (le_max_left _ _)
  have hmain := norm_formExt_sub_approxFormExt_le Nc g fabc hc₁ hc₂ hconf C hC
    hderAll hr_ge M
  have hC_le_Cr : C ≤ C * r := by
    calc C = C * 1 := by ring
      _ ≤ C * r := mul_le_mul_of_nonneg_left hr_ge hC
  have hCR_le : C / r ≤ C := by
    rw [div_le_iff₀ hrpos]
    exact hC_le_Cr
  have hcR_le : C / r + r ≤ (C + 1) * r := by
    have hcr : C + r ≤ C * r + r := by linarith
    have hc1 : C * r + r = (C + 1) * r := by ring
    linarith
  have hcR_nonneg : 0 ≤ C / r + r := add_nonneg (div_nonneg hC hrpos.le) hrpos.le
  have hbase_nonneg : 0 ≤ (C + 1) * r := by positivity
  have hsq_le : (C / r + r) ^ 2 ≤ (C + 1) ^ 2 * r ^ 2 := by
    have h := pow_le_pow_left₀ hcR_nonneg hcR_le 2
    simpa [mul_pow] using h
  have hr2_ge : 1 ≤ r ^ 2 := by
    simpa using one_le_pow₀ hr_ge (n := 2)
  have hcoef_le : 1 + 2 * ((3 * Nc : ℕ) : ℝ) * (C / r + r) ^ 2 ≤ Kc * r ^ 2 := by
    let D : ℝ := 2 * ((3 * Nc : ℕ) : ℝ) * (C + 1) ^ 2
    have hD_nonneg : 0 ≤ D := by dsimp [D]; positivity
    have hstep1 : 1 + 2 * ((3 * Nc : ℕ) : ℝ) * (C / r + r) ^ 2 ≤
        1 + D * r ^ 2 := by
      have h := mul_le_mul_of_nonneg_left hsq_le
        (by positivity : (0 : ℝ) ≤ 2 * ((3 * Nc : ℕ) : ℝ))
      calc 1 + 2 * ((3 * Nc : ℕ) : ℝ) * (C / r + r) ^ 2
          = 1 + (2 * ((3 * Nc : ℕ) : ℝ)) * (C / r + r) ^ 2 := by ring
        _ ≤ 1 + (2 * ((3 * Nc : ℕ) : ℝ)) * ((C + 1) ^ 2 * r ^ 2) := by
            linarith [h]
        _ = 1 + D * r ^ 2 := by dsimp [D]; ring
    have hstep2 : 1 + D * r ^ 2 ≤ (1 + D) * r ^ 2 := by
      rw [show (1 + D) * r ^ 2 = r ^ 2 + D * r ^ 2 by ring]
      linarith [hr2_ge]
    have hstep3 : 1 + D ≤ Kc := by
      dsimp [Kc, D]
      exact le_max_left _ _
    have hstep4 : (1 + D) * r ^ 2 ≤ Kc * r ^ 2 :=
      mul_le_mul_of_nonneg_right hstep3 (sq_nonneg r)
    exact hstep1.trans (hstep2.trans hstep4)
  have hcoef2_le : 2 / c₁ ≤ Kc * r ^ 2 := by
    have hle : 2 / c₁ ≤ Kc := le_max_right _ _
    have hKc_le : Kc ≤ Kc * r ^ 2 := by
      calc Kc = Kc * 1 := by ring
        _ ≤ Kc * r ^ 2 := mul_le_mul_of_nonneg_left hr2_ge hKc_nonneg
    exact hle.trans hKc_le
  have hKR_le_Kcr2 :
      max (1 + 2 * ((3 * Nc : ℕ) : ℝ) * (C / r + r) ^ 2) (2 / c₁) ≤ Kc * r ^ 2 :=
    max_le hcoef_le hcoef2_le
  have hKR_le_Kallr2 :
      max (1 + 2 * ((3 * Nc : ℕ) : ℝ) * (C / r + r) ^ 2) (2 / c₁) ≤ Kall * r ^ 2 := by
    have h := mul_le_mul_of_nonneg_right (le_max_left Kc (1 / c₂)) (sq_nonneg r)
    exact hKR_le_Kcr2.trans h
  have hMcast : ((M : ℕ) : ℝ) = r ^ 3 := by
    dsimp [M, r]
    push_cast
    ring
  have hMpos : (0 : ℝ) < (M : ℝ) + 1 := by positivity
  have hden_ge : r ^ 3 ≤ (M : ℝ) + 1 := by
    rw [hMcast]
    linarith
  have hKR_div :
      max (1 + 2 * ((3 * Nc : ℕ) : ℝ) * (C / r + r) ^ 2) (2 / c₁) / ((M : ℝ) + 1)
        ≤ Kall / r := by
    rw [div_le_iff₀ hMpos]
    calc max (1 + 2 * ((3 * Nc : ℕ) : ℝ) * (C / r + r) ^ 2) (2 / c₁)
        ≤ Kall * r ^ 2 := hKR_le_Kallr2
      _ = (Kall / r) * r ^ 3 := by field_simp [ne_of_gt hrpos]
      _ ≤ (Kall / r) * ((M : ℝ) + 1) :=
          mul_le_mul_of_nonneg_left hden_ge (div_nonneg hKall_nonneg hrpos.le)
  have harg1 : (1 : ℝ) / (c₂ * r) ≤ Kall / r := by
    have hle : 1 / c₂ ≤ Kall := le_max_right Kc (1 / c₂)
    rw [div_le_iff₀ (mul_pos hc₂ hrpos)]
    calc (1 : ℝ) = (1 / c₂) * c₂ := by field_simp [ne_of_gt hc₂]
      _ ≤ Kall * c₂ := mul_le_mul_of_nonneg_right hle hc₂.le
      _ = (Kall / r) * (c₂ * r) := by field_simp [ne_of_gt hrpos]
  have hsqrt1 : Real.sqrt (1 / (c₂ * r)) ≤ Real.sqrt (Kall / r) :=
    Real.sqrt_le_sqrt harg1
  have hsqrt2 : Real.sqrt
        (max (1 + 2 * ((3 * Nc : ℕ) : ℝ) * (C / r + r) ^ 2) (2 / c₁) / ((M : ℝ) + 1))
      ≤ Real.sqrt (Kall / r) := Real.sqrt_le_sqrt hKR_div
  have hsum := hmain.trans (add_le_add hsqrt1 hsqrt2)
  have hfinal : Real.sqrt (1 / (c₂ * r)) + Real.sqrt
      (max (1 + 2 * ((3 * Nc : ℕ) : ℝ) * (C / r + r) ^ 2) (2 / c₁) / ((M : ℝ) + 1))
      ≤ 2 * Real.sqrt (Kall / r) := by
    have h := add_le_add hsqrt1 hsqrt2
    calc Real.sqrt (1 / (c₂ * r)) + Real.sqrt
          (max (1 + 2 * ((3 * Nc : ℕ) : ℝ) * (C / r + r) ^ 2) (2 / c₁) / ((M : ℝ) + 1))
        ≤ Real.sqrt (Kall / r) + Real.sqrt (Kall / r) := h
      _ = 2 * Real.sqrt (Kall / r) := by ring
  calc ‖formExt P - approxFormExt Nc g fabc r M‖
      ≤ Real.sqrt (1 / (c₂ * r)) + Real.sqrt
          (max (1 + 2 * ((3 * Nc : ℕ) : ℝ) * (C / r + r) ^ 2) (2 / c₁)
            / ((M : ℝ) + 1)) := hmain
    _ ≤ 2 * Real.sqrt (Kall / r) := hfinal
    _ = 2 * Real.sqrt
          (max (max (1 + 2 * ((3 * Nc : ℕ) : ℝ) * (C + 1) ^ 2) (2 / c₁)) (1 / c₂)
            / ((n : ℝ) + 1)) := by
        dsimp [Kall, Kc, r, M]

set_option maxHeartbeats 800000 in
-- The dying sequence estimate is combined with the sqrt limit.
private theorem tendsto_formExt_sub_approxFormExt_seq (Nc : ℕ) (g : ℝ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ)
    {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hconf : ∀ p : MvPolynomial (Fin (3 * Nc)) ℂ,
      c₁ * (∑ m : Fin (3 * Nc), ‖pgLp (momOp m p)‖ ^ 2) +
        c₂ * ∫ x : Vd (3 * Nc), ‖x‖ * ‖pgFun p x‖ ^ 2 ≤
          quadForm (ymK0Model Nc g fabc).innerHam ⟨pgLp p, pgLp_mem_core p⟩) :
    Tendsto (fun n : ℕ => formExt (ymK0PosSymOp Nc g fabc) -
        approxFormExt Nc g fabc ((n : ℝ) + 1) ((n + 1) ^ 3)) atTop (nhds 0) := by
  obtain ⟨C, hC, hCbound⟩ := exists_cut_derivative_bounds (3 * Nc)
  have hCbound' : ∀ (R' : ℝ), 1 ≤ R' → ∀ (x : Vd (3 * Nc)) (j : Fin (3 * Nc)),
      ‖dcoord j (cutCLFun (3 * Nc) R') x‖ ≤ C / R' := by
    intro R' hR' x j
    simpa [cutCLFun] using (hCbound R' hR' x).1 j
  let Kall := max (max (1 + 2 * ((3 * Nc : ℕ) : ℝ) * (C + 1) ^ 2) (2 / c₁)) (1 / c₂)
  have hbound : ∀ n : ℕ,
      ‖formExt (ymK0PosSymOp Nc g fabc) -
        approxFormExt Nc g fabc ((n : ℝ) + 1) ((n + 1) ^ 3)‖
        ≤ 2 * Real.sqrt (Kall / ((n : ℝ) + 1)) := by
    intro n
    exact approxFormExt_seq_bound Nc g fabc hc₁ hc₂ hconf C hC hCbound' n
  refine (tendsto_zero_iff_norm_tendsto_zero (f := fun n : ℕ =>
    formExt (ymK0PosSymOp Nc g fabc) -
      approxFormExt Nc g fabc ((n : ℝ) + 1) ((n + 1) ^ 3))).mpr ?_
  refine squeeze_zero (fun n => norm_nonneg _) (fun n => hbound n) ?_
  have hR : Tendsto (fun n : ℕ => ((n : ℝ) + 1)) atTop atTop :=
    tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  have hK : Tendsto (fun n : ℕ => Kall / ((n : ℝ) + 1)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hR
  have hsqrt : Tendsto (fun n : ℕ => Real.sqrt (Kall / ((n : ℝ) + 1))) atTop (nhds 0) := by
    have hcomp := (Real.continuous_sqrt.tendsto 0).comp hK
    simpa using hcomp
  simpa using hsqrt.const_mul 2

set_option maxHeartbeats 800000 in
-- The compactness conclusion assembles the cutoff and Hermite-tail maps.
private theorem isCompactOperator_formExt_of_confining (Nc : ℕ) (g : ℝ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ)
    {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hconf : ∀ p : MvPolynomial (Fin (3 * Nc)) ℂ,
      c₁ * (∑ m : Fin (3 * Nc), ‖pgLp (momOp m p)‖ ^ 2) +
        c₂ * ∫ x : Vd (3 * Nc), ‖x‖ * ‖pgFun p x‖ ^ 2 ≤
          quadForm (ymK0Model Nc g fabc).innerHam ⟨pgLp p, pgLp_mem_core p⟩) :
    ymK0CompactFormEmbedding Nc g fabc := by
  let P := ymK0PosSymOp Nc g fabc
  have htail := tendsto_formExt_sub_approxFormExt_seq Nc g fabc hc₁ hc₂ hconf
  have hlim : Tendsto (fun n : ℕ => approxFormExt Nc g fabc ((n : ℝ) + 1) ((n + 1) ^ 3))
      atTop (nhds (formExt P)) := by
    have h1 := (tendsto_const_nhds (x := formExt P)).sub htail
    have hfun : (fun n : ℕ => formExt P - (formExt P -
        approxFormExt Nc g fabc ((n : ℝ) + 1) ((n + 1) ^ 3)))
        = fun n : ℕ => approxFormExt Nc g fabc ((n : ℝ) + 1) ((n + 1) ^ 3) := by
      funext n
      abel
    rw [hfun] at h1
    rwa [sub_zero] at h1
  exact isCompactOperator_of_tendsto hlim
    (Filter.Eventually.of_forall fun n => isCompactOperator_approxFormExt Nc g fabc
      ((n : ℝ) + 1) ((n + 1) ^ 3))

theorem ymK0_compactFormEmbedding_of_confining (Nc : ℕ) (g : ℝ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ)
    {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hconf : ∀ p : MvPolynomial (Fin (3 * Nc)) ℂ,
      c₁ * (∑ m : Fin (3 * Nc), ‖pgLp (momOp m p)‖ ^ 2) +
        c₂ * ∫ x : Vd (3 * Nc), ‖x‖ * ‖pgFun p x‖ ^ 2 ≤
          quadForm (ymK0Model Nc g fabc).innerHam ⟨pgLp p, pgLp_mem_core p⟩) :
    ymK0CompactFormEmbedding Nc g fabc :=
  isCompactOperator_formExt_of_confining Nc g fabc hc₁ hc₂ hconf

theorem suN_ymK0_compactFormEmbedding (N : ℕ) (hN : 2 ≤ N) {g : ℝ} (hg : g ≠ 0) :
    ymK0CompactFormEmbedding (N ^ 2 - 1) g (suNFabc N hN) := by
  obtain ⟨c₁, c₂, hc₁, hc₂, hconf⟩ := suN_ymK0_confining_bound N hN hg
  exact ymK0_compactFormEmbedding_of_confining (N ^ 2 - 1) g (suNFabc N hN)
    hc₁ hc₂ hconf

theorem su2_ymK0_compactFormEmbedding {g : ℝ} (hg : g ≠ 0) :
    su2_ymK0CompactFormEmbedding g := by
  have h := suN_ymK0_compactFormEmbedding 2 (by norm_num) (g := g) hg
  simpa [su2_ymK0CompactFormEmbedding, su2K0Fabc] using h

set_option maxHeartbeats 800000 in
-- Composing the `SU(2)` compact form embedding with the compact-resolvent transfer needs
-- extra heartbeats.
/-- **`SU(2)` concrete resolvent is compact for every `g ≠ 0`** on `L²(ℝ⁹)`.  Composes the
unconditional `SU(2)` Step 3b form-embedding compactness with the compact-resolvent
transfer. -/
theorem su2_ymK0_friedrichsResolvent_isCompactOperator {g : ℝ} (hg : g ≠ 0) :
    IsCompactOperator (friedrichsResolvent (ymK0PosSymOp 3 g su2K0Fabc)) :=
  su2_ymK0_compact_resolvent_of_compact_formExt (su2_ymK0_compactFormEmbedding hg)

set_option maxHeartbeats 800000 in
-- Composing the `SU(2)` compact form embedding with the unit-eigenvector theorem needs
-- extra heartbeats.
/-- **`SU(2)` concrete inner realization has a unit eigenvector for every `g ≠ 0`** on
`L²(ℝ⁹)`.  This is the unconditional `k = 0` `SU(2)` point-spectrum nonemptiness obtained
from the compact form embedding; it makes no claim about the ground energy or a gap. -/
theorem su2_ymK0Inner_exists_unit_eigenvector {g : ℝ} (hg : g ≠ 0) :
    ∃ (E : ℝ) (ψ : (ymK0InnerFriedrichsUSA 3 g su2K0Fabc).domain),
      ‖(ψ : L2d (3 * 3))‖ = 1 ∧
      (ymK0InnerFriedrichsUSA 3 g su2K0Fabc).op ψ =
        ((E : ℝ) : ℂ) • (ψ : L2d (3 * 3)) :=
  su2_ymK0Inner_exists_unit_eigenvector_of_compactFormEmbedding
    (su2_ymK0_compactFormEmbedding hg)

set_option maxHeartbeats 800000 in
-- Composing the `SU(2)` unit eigenvector with the unconditional inner form gap needs
-- extra heartbeats.
/-- **`SU(2)` unit inner eigenvector at positive energy** on `L²(ℝ⁹)` for every `g ≠ 0`.
The unconditional inner form gap bounds every unit `k = 0` inner eigenvector below, so the
compactness unit eigenvector has strictly positive energy.  This makes no gap claim. -/
theorem su2_ymK0Inner_exists_unit_eigenvector_pos {g : ℝ} (hg : g ≠ 0) :
    ∃ (E : ℝ) (ψ : (ymK0InnerFriedrichsUSA 3 g su2K0Fabc).domain),
      0 < E ∧ ‖(ψ : L2d (3 * 3))‖ = 1 ∧
      (ymK0InnerFriedrichsUSA 3 g su2K0Fabc).op ψ =
        ((E : ℝ) : ℂ) • (ψ : L2d (3 * 3)) := by
  obtain ⟨E, ψ, hnorm, heig⟩ := su2_ymK0Inner_exists_unit_eigenvector hg
  obtain ⟨a, b, c, hpos, hgap⟩ := suN_ymK0_friedrichs_form_gap 2 (by norm_num) hg
  have hgapψ : ymMomContGap g (suNGaugeAlgebra 2 (by norm_num)).f a b c *
        ‖(ψ : L2d (3 * 3))‖ ^ 2 ≤
      quadForm (ymK0InnerFriedrichsUSA 3 g su2K0Fabc).op ψ := by
    have h := hgap ψ
    simpa [su2K0Fabc] using h
  have hquad : quadForm (ymK0InnerFriedrichsUSA 3 g su2K0Fabc).op ψ = E := by
    have hinner : inner ℂ (ψ : L2d (3 * 3)) (ψ : L2d (3 * 3)) = (1 : ℂ) := by
      rw [inner_self_eq_norm_sq_to_K, hnorm]
      norm_num
    rw [quadForm, heig, inner_smul_right, hinner]
    simp
  rw [hquad, hnorm] at hgapψ
  refine ⟨E, ψ, ?_, hnorm, heig⟩
  linarith

/-- **`SU(2)` unit resolvent eigenvector at a positive eigenvalue** on `L²(ℝ⁹)` for every
`g ≠ 0`.  A positive-energy unit inner eigenvector gives a unit eigenvector of the concrete
Friedrichs resolvent at `1 / (E + 1) ∈ (0, 1)`. -/
theorem su2_ymK0Inner_exists_resolvent_unit_eigenvector {g : ℝ} (hg : g ≠ 0) :
    ∃ (lam : ℝ) (φ : L2d (3 * 3)),
      0 < lam ∧ lam < 1 ∧ ‖φ‖ = 1 ∧
      friedrichsResolvent (ymK0PosSymOp 3 g su2K0Fabc) φ =
        ((lam : ℝ) : ℂ) • φ := by
  obtain ⟨E, ψ, hEpos, hnorm, heig⟩ := su2_ymK0Inner_exists_unit_eigenvector_pos hg
  have hmu1 : E + 1 ≠ 0 := by linarith
  refine ⟨1 / (E + 1), (ψ : L2d (3 * 3)), one_div_pos.mpr (by linarith),
    (div_lt_one (by linarith)).2 (by linarith), hnorm, ?_⟩
  exact su2_ymK0Inner_eigen_to_resolvent_eigen hmu1 ψ heig

/-- **`SU(2)` top eigenvector of the concrete resolvent under positivity improving** on
`L²(ℝ⁹)` for every `g ≠ 0`.  Unconditional Step 3b compactness discharges the
compactness hypothesis; positivity improving is the only remaining Step 3c input. -/
theorem su2_ymK0_friedrichsResolvent_exists_nonnegative_top_eigenvector_of_positivityImproving
    {g : ℝ} (hg : g ≠ 0)
    (hRpos : ∀ f : L2d (3 * 3), L2Nonnegative f → f ≠ 0 →
      L2StrictlyPositive ((friedrichsResolvent (ymK0PosSymOp 3 g su2K0Fabc)) f)) :
    ∃ φ : L2d (3 * 3), ‖φ‖ = 1 ∧ L2Nonnegative φ ∧
      friedrichsResolvent (ymK0PosSymOp 3 g su2K0Fabc) φ =
        ((‖friedrichsResolvent (ymK0PosSymOp 3 g su2K0Fabc)‖ : ℝ) : ℂ) • φ :=
  su2_ymK0_friedrichsResolvent_exists_nonnegative_top_eigenvector
    (su2_ymK0_friedrichsResolvent_isCompactOperator hg) hRpos

set_option maxHeartbeats 1000000 in
-- The concrete `SU(2)` form gap and resolvent eigenvector coercions unfold slowly here.
/-- **`SU(2)` positive-energy nonnegative unit inner eigenvector under positivity
improving** on `L²(ℝ⁹)` for every `g ≠ 0`.  Unconditional resolvent compactness plus
positivity improving give a nonnegative unit inner eigenvector, and the proved inner
form gap forces its energy to be strictly positive.  Positivity improving itself remains
open (Step 3c). -/
theorem su2_ymK0Inner_exists_nonnegative_unit_eigenvector_pos_of_positivityImproving
    {g : ℝ} (hg : g ≠ 0)
    (hRpos : ∀ f : L2d (3 * 3), L2Nonnegative f → f ≠ 0 →
      L2StrictlyPositive ((friedrichsResolvent (ymK0PosSymOp 3 g su2K0Fabc)) f)) :
    ∃ E : ℝ, 0 < E ∧
      ∃ ψ : (ymK0InnerFriedrichsUSA 3 g su2K0Fabc).domain,
        ‖(ψ : L2d (3 * 3))‖ = 1 ∧
        L2Nonnegative (ψ : L2d (3 * 3)) ∧
        (ymK0InnerFriedrichsUSA 3 g su2K0Fabc).op ψ =
          (E : ℂ) • (ψ : L2d (3 * 3)) := by
  obtain ⟨E, _hEm1, ψ, hnorm, hnonneg, heig⟩ :=
    su2_ymK0Inner_exists_nonnegative_unit_eigenvector_of_resolvent_compact_positivityImproving
      (su2_ymK0_friedrichsResolvent_isCompactOperator hg) hRpos
  refine ⟨E, ?_, ψ, hnorm, hnonneg, heig⟩
  obtain ⟨a, b, c, _hpos, hgap⟩ := suN_ymK0_friedrichs_form_gap 2 (by norm_num) hg
  have hgapψ : ymMomContGap g (suNGaugeAlgebra 2 (by norm_num)).f a b c *
        ‖(ψ : L2d (3 * 3))‖ ^ 2 ≤
      quadForm (ymK0InnerFriedrichsUSA 3 g su2K0Fabc).op ψ := by
    have h := hgap ψ
    simpa [su2K0Fabc] using h
  have hquad : quadForm (ymK0InnerFriedrichsUSA 3 g su2K0Fabc).op ψ = E := by
    have hinner : inner ℂ (ψ : L2d (3 * 3)) (ψ : L2d (3 * 3)) = (1 : ℂ) := by
      rw [inner_self_eq_norm_sq_to_K, hnorm]
      norm_num
    rw [quadForm, heig, inner_smul_right, hinner]
    simp
  rw [hquad, hnorm] at hgapψ
  linarith

/-- **`SU(2)` strictly positive top resolvent eigenvector under positivity improving** on
`L²(ℝ⁹)` for every `g ≠ 0`.  Positivity improving upgrades the nonnegative top
eigenvector to a strictly positive one; the positivity improving input itself stays
open (Step 3c). -/
theorem su2_ymK0_friedrichsResolvent_top_eigenvector_strictlyPositive_of_positivityImproving
    {g : ℝ} (hg : g ≠ 0)
    (hRpos : ∀ f : L2d (3 * 3), L2Nonnegative f → f ≠ 0 →
      L2StrictlyPositive ((friedrichsResolvent (ymK0PosSymOp 3 g su2K0Fabc)) f)) :
    ∃ φ : L2d (3 * 3), ‖φ‖ = 1 ∧ L2StrictlyPositive φ ∧
      friedrichsResolvent (ymK0PosSymOp 3 g su2K0Fabc) φ =
        ((‖friedrichsResolvent (ymK0PosSymOp 3 g su2K0Fabc)‖ : ℝ) : ℂ) • φ := by
  let R := friedrichsResolvent (ymK0PosSymOp 3 g su2K0Fabc)
  obtain ⟨φ, hnorm, hnonneg, heig⟩ :=
    su2_ymK0_friedrichsResolvent_exists_nonnegative_top_eigenvector_of_positivityImproving
      hg hRpos
  have hne : φ ≠ 0 := by
    intro h
    rw [h, norm_zero] at hnorm
    exact zero_ne_one hnorm
  have hpos : L2StrictlyPositive (R φ) := hRpos φ hnonneg hne
  have hRne : R φ ≠ 0 := ne_zero_of_l2StrictlyPositive hpos
  have hlam_ne : ‖R‖ ≠ 0 := by
    intro h
    apply hRne
    rw [heig]
    change ((‖R‖ : ℝ) : ℂ) • φ = 0
    rw [Complex.ofReal_eq_zero.mpr h, zero_smul]
  have hlam_pos : 0 < ‖R‖ := lt_of_le_of_ne (norm_nonneg R) (Ne.symm hlam_ne)
  have hscaled : L2StrictlyPositive (((‖R‖⁻¹ : ℝ) : ℂ) • R φ) :=
    l2StrictlyPositive_smul_of_pos (inv_pos.mpr hlam_pos) (f := R φ) hpos
  have hEq : (((‖R‖⁻¹ : ℝ) : ℂ) • R φ) = φ := by
    rw [heig, smul_smul]
    have hmul : ((‖R‖⁻¹ : ℝ) : ℂ) * ((‖R‖ : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, inv_mul_cancel₀ (ne_of_gt hlam_pos), Complex.ofReal_one]
    rw [hmul, one_smul]
  rw [hEq] at hscaled
  exact ⟨φ, hnorm, hscaled, heig⟩

set_option maxHeartbeats 1000000 in
-- The concrete `SU(2)` inner eigenvector and resolvent coercions unfold slowly here.
set_option maxHeartbeats 800000 in
-- Unfolding the bundled Friedrichs resolvent inside the scalar scaling step is heavy.
/-- **`SU(2)` strictly positive positive-energy unit inner eigenvector under positivity
improving** on `L²(ℝ⁹)` for every `g ≠ 0`.  Positivity improving upgrades the
nonnegative inner eigenvector to a strictly positive one; the positivity improving input
itself stays open (Step 3c). -/
theorem su2_ymK0Inner_exists_strictlyPositive_unit_eigenvector_pos_of_positivityImproving
    {g : ℝ} (hg : g ≠ 0)
    (hRpos : ∀ f : L2d (3 * 3), L2Nonnegative f → f ≠ 0 →
      L2StrictlyPositive ((friedrichsResolvent (ymK0PosSymOp 3 g su2K0Fabc)) f)) :
    ∃ E : ℝ, 0 < E ∧
      ∃ ψ : (ymK0InnerFriedrichsUSA 3 g su2K0Fabc).domain,
        ‖(ψ : L2d (3 * 3))‖ = 1 ∧
        L2StrictlyPositive (ψ : L2d (3 * 3)) ∧
        (ymK0InnerFriedrichsUSA 3 g su2K0Fabc).op ψ =
          (E : ℂ) • (ψ : L2d (3 * 3)) := by
  obtain ⟨E, hEpos, ψ, hnorm, hnonneg, heig⟩ :=
    su2_ymK0Inner_exists_nonnegative_unit_eigenvector_pos_of_positivityImproving hg hRpos
  have hne : (ψ : L2d (3 * 3)) ≠ 0 := by
    intro h
    rw [h, norm_zero] at hnorm
    exact zero_ne_one hnorm
  have hmu1 : E + 1 ≠ 0 := by linarith
  have hres : friedrichsResolvent (ymK0PosSymOp 3 g su2K0Fabc) (ψ : L2d (3 * 3)) =
      ((1 / (E + 1) : ℝ) : ℂ) • (ψ : L2d (3 * 3)) :=
    su2_ymK0Inner_eigen_to_resolvent_eigen hmu1 ψ heig
  have hpos : L2StrictlyPositive
      (friedrichsResolvent (ymK0PosSymOp 3 g su2K0Fabc) (ψ : L2d (3 * 3))) :=
    hRpos (ψ : L2d (3 * 3)) hnonneg hne
  rw [hres] at hpos
  have hscaled : L2StrictlyPositive
      (((E + 1 : ℝ) : ℂ) • (((1 / (E + 1) : ℝ) : ℂ) • (ψ : L2d (3 * 3)))) :=
    l2StrictlyPositive_smul_of_pos (by linarith : 0 < E + 1) hpos
  have hmul : ((E + 1 : ℝ) * (1 / (E + 1))) = 1 := by
    field_simp
  have hEq : (((E + 1 : ℝ) : ℂ) • (((1 / (E + 1) : ℝ) : ℂ) • (ψ : L2d (3 * 3)))) =
      (ψ : L2d (3 * 3)) := by
    rw [smul_smul, ← Complex.ofReal_mul, hmul, Complex.ofReal_one, one_smul]
  rw [hEq] at hscaled
  exact ⟨E, hEpos, ψ, hnorm, hscaled, heig⟩

set_option maxHeartbeats 1000000 in
-- The concrete conjugation law and resolvent norm coercions unfold slowly here.
/-- **`SU(2)` top resolvent eigenvector is simple under positivity improving** on
`L²(ℝ⁹)` for every `g ≠ 0`.  Any eigenvector of the concrete resolvent at its norm
`‖(P + 1)⁻¹‖` is a complex scalar multiple of the strictly positive top eigenvector.
The positivity improving input itself stays open (Step 3c). -/
theorem su2_ymK0_friedrichsResolvent_top_eigenvector_unique_of_positivityImproving
    {g : ℝ} (hg : g ≠ 0)
    (hRpos : ∀ f : L2d (3 * 3), L2Nonnegative f → f ≠ 0 →
      L2StrictlyPositive ((friedrichsResolvent (ymK0PosSymOp 3 g su2K0Fabc)) f)) :
    ∃ φ : L2d (3 * 3),
      ‖φ‖ = 1 ∧ L2StrictlyPositive φ ∧
      friedrichsResolvent (ymK0PosSymOp 3 g su2K0Fabc) φ =
        ((‖friedrichsResolvent (ymK0PosSymOp 3 g su2K0Fabc)‖ : ℝ) : ℂ) • φ ∧
      ∀ ψ : L2d (3 * 3),
        friedrichsResolvent (ymK0PosSymOp 3 g su2K0Fabc) ψ =
          ((‖friedrichsResolvent (ymK0PosSymOp 3 g su2K0Fabc)‖ : ℝ) : ℂ) • ψ →
        ∃ c : ℂ, ψ = c • φ := by
  let P := ymK0PosSymOp 3 g su2K0Fabc
  let R := friedrichsResolvent P
  obtain ⟨φ, hnorm, hpos, heig⟩ :=
    su2_ymK0_friedrichsResolvent_top_eigenvector_strictlyPositive_of_positivityImproving
      hg hRpos
  refine ⟨φ, hnorm, hpos, heig, ?_⟩
  intro ψ hψeig
  have hconj : ∀ f : L2d (3 * 3), R (star f) = star (R f) := by
    intro f
    have h := conjL2_friedrichsResolvent_ymK0PosSymOp 3 g su2K0Fabc f
    simpa only [conjL2_def, P, R] using h.symm
  have hmax : ∀ x : L2d (3 * 3), (inner ℂ x (R x)).re ≤ ‖R‖ * ‖x‖ ^ 2 := by
    intro x
    calc (inner ℂ x (R x)).re ≤ ‖inner ℂ x (R x)‖ := Complex.re_le_norm _
      _ ≤ ‖x‖ * ‖R x‖ := norm_inner_le_norm _ _
      _ ≤ ‖x‖ * (‖R‖ * ‖x‖) := by
          gcongr
          exact R.le_opNorm x
      _ = ‖R‖ * ‖x‖ ^ 2 := by ring
  exact l2_eigenvector_proportional_of_positivityImproving_conjInvariant hRpos hconj hpos
    (by simpa only [P, R] using heig) (by simpa only [P, R] using hψeig) hmax

set_option maxHeartbeats 1000000 in
-- Unfolding the bundled Friedrichs resolvent and inner domain coercions is slow here.
/-- **`SU(2)` top energy inner ground-state simplicity under positivity improving** on
`L²(ℝ⁹)` for every `g ≠ 0`.  This discharges the existence and form-gap inputs of the
Step 3c bridge at the concrete top energy `‖(P + 1)⁻¹‖⁻¹ - 1`: positivity improving is the
only remaining input. -/
theorem su2_hasK0InnerSimpleGroundState_top_of_positivityImproving
    {g : ℝ} (hg : g ≠ 0)
    (hRpos : ∀ f : L2d (3 * 3), L2Nonnegative f → f ≠ 0 →
      L2StrictlyPositive ((friedrichsResolvent (ymK0PosSymOp 3 g su2K0Fabc)) f)) :
    HasK0InnerSimpleGroundState 3 g su2K0Fabc
      (‖friedrichsResolvent (ymK0PosSymOp 3 g su2K0Fabc)‖⁻¹ - 1) := by
  let P := ymK0PosSymOp 3 g su2K0Fabc
  let R := friedrichsResolvent P
  have hlam : ‖R‖ ≠ 0 := by
    simpa only [P, R] using su2_ymK0_friedrichsResolvent_norm_ne_zero (g := g)
  obtain ⟨φ, hφ1, _hφpos, hφeig, huniq⟩ :=
    su2_ymK0_friedrichsResolvent_top_eigenvector_unique_of_positivityImproving hg hRpos
  obtain ⟨ψ, hψ1, hψeig⟩ :=
    su2_ymK0Inner_resolvent_eigen_to_friedrichsOp_eigen (g := g) hlam hφ1 hφeig
  refine ⟨ψ, hψ1, ?_, ?_⟩
  · simpa only [P, R] using hψeig
  · intro φ' hφ'eig
    let mu : ℝ := ‖R‖⁻¹ - 1
    have hmu_eq : mu + 1 = ‖R‖⁻¹ := by
      dsimp only [mu]
      ring
    have hmu1 : mu + 1 ≠ 0 := by
      rw [hmu_eq]
      exact inv_ne_zero hlam
    have hcoef : (1 / (mu + 1) : ℝ) = ‖R‖ := by
      rw [hmu_eq, one_div, inv_inv]
    have hres : R (φ' : L2d (3 * 3)) =
        ((‖R‖ : ℝ) : ℂ) • (φ' : L2d (3 * 3)) := by
      have h := su2_ymK0Inner_eigen_to_resolvent_eigen (g := g) hmu1 φ'
        (by simpa only [mu] using hφ'eig)
      rwa [hcoef] at h
    obtain ⟨c1, hc1⟩ := huniq (φ' : L2d (3 * 3)) hres
    have hψres : R (ψ : L2d (3 * 3)) =
        ((‖R‖ : ℝ) : ℂ) • (ψ : L2d (3 * 3)) := by
      have h := su2_ymK0Inner_eigen_to_resolvent_eigen (g := g) hmu1 ψ
        (by simpa only [mu] using hψeig)
      rwa [hcoef] at h
    obtain ⟨c2, hc2⟩ := huniq (ψ : L2d (3 * 3)) hψres
    have hc2ne : c2 ≠ 0 := by
      intro h0
      have hzero : (ψ : L2d (3 * 3)) = 0 := by
        rw [hc2, h0, zero_smul]
      rw [hzero, norm_zero] at hψ1
      exact zero_ne_one hψ1
    refine ⟨c1 / c2, ?_⟩
    rw [hc1, hc2, smul_smul, div_mul_cancel₀ c1 hc2ne]

set_option maxHeartbeats 1000000 in
-- Unfolding the bundled Friedrichs resolvent and inner domain coercions is slow here.
/-- **`SU(2)` top energy form gap** on `L²(ℝ⁹)` for every `g`.  The concrete Friedrichs
resolvent norm gives the sharp lower bound `‖(P + 1)⁻¹‖⁻¹ - 1` for the `k = 0` inner
quadratic form. -/
theorem su2_ymK0_friedrichs_form_gap_top (g : ℝ) :
    HasK0InnerFriedrichsFormGap 3 g su2K0Fabc
      (‖friedrichsResolvent (ymK0PosSymOp 3 g su2K0Fabc)‖⁻¹ - 1) := by
  let P := ymK0PosSymOp 3 g su2K0Fabc
  let A := ymK0InnerFriedrichsUSA 3 g su2K0Fabc
  let R := friedrichsResolvent P
  have hdense : Dense (P.dom : Set (L2d (3 * 3))) := ymK0PosSymOp_dense 3 g su2K0Fabc
  have hRsa : IsSelfAdjoint R := friedrichsResolvent_isSelfAdjoint P
  have hRpos : ∀ x : L2d (3 * 3), 0 ≤ (inner ℂ x (R x)).re := by
    intro x
    have hre : (inner ℂ x (R x)).re = ‖formRiesz P x‖ ^ 2 := by
      rw [inner_friedrichsResolvent]
      exact BookProof.FriedrichsExtension.re_inner_self (F := FormSpace P) (formRiesz P x)
    rw [hre]
    exact sq_nonneg _
  have hnorm_sq := norm_sq_le_opNorm_mul_re_inner_of_pos R hRsa hRpos
  have hlam_ne : ‖R‖ ≠ 0 := by
    simpa only [P, R] using su2_ymK0_friedrichsResolvent_norm_ne_zero (g := g)
  have hlam_pos : 0 < ‖R‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hlam_ne)
  intro y
  obtain ⟨u, hu⟩ : ∃ u : L2d (3 * 3), R u = (y : L2d (3 * 3)) := y.2
  have hop : A.op y = u - (y : L2d (3 * 3)) := by
    have hpre : preim R y = u :=
      preim_eq R (friedrichsResolvent_injective P hdense) y hu
    have happ : A.op y = preim R y - ((1 : ℝ) : ℂ) • (y : L2d (3 * 3)) :=
      friedrichsOp_apply P hdense y
    rw [happ, hpre, Complex.ofReal_one, one_smul]
  have hq : quadForm A.op y = (inner ℂ (R u) (u - R u)).re := by
    unfold quadForm
    rw [hop, ← hu]
  have hA : (inner ℂ (R u) (u - R u)).re =
      (inner ℂ u (R u)).re - ‖R u‖ ^ 2 := by
    rw [inner_sub_right, Complex.sub_re]
    have hsym : (inner ℂ (R u) u).re = (inner ℂ u (R u)).re := by
      have h := congrArg Complex.re (inner_conj_symm (𝕜 := ℂ) u (R u))
      simpa only [Complex.conj_re] using h
    rw [hsym]
    congr 1
    exact BookProof.FriedrichsExtension.re_inner_self (R u)
  have hdiv : ‖R‖⁻¹ * ‖R u‖ ^ 2 ≤ (inner ℂ u (R u)).re := by
    have hmul := mul_le_mul_of_nonneg_left (hnorm_sq u) (inv_nonneg.mpr hlam_pos.le)
    have hrew : ‖R‖⁻¹ * (‖R‖ * (inner ℂ u (R u)).re) = (inner ℂ u (R u)).re := by
      rw [← mul_assoc, inv_mul_cancel₀ hlam_ne, one_mul]
    rwa [hrew] at hmul
  rw [hq, ← hu, hA]
  linarith

set_option maxHeartbeats 1000000 in
-- Unfolding the bundled Friedrichs resolvent and inner form coercions is slow here.
/-- **`SU(2)` top energy is strictly positive for `g ≠ 0`** on `L²(ℝ⁹)`.  Compactness
gives a unit eigenvector of the concrete resolvent at `‖(P + 1)⁻¹‖`; the unconditional
inner form gap bounds its energy `‖(P + 1)⁻¹‖⁻¹ - 1` from below by a positive gap. -/
theorem su2_ymK0_friedrichs_form_gap_top_pos {g : ℝ} (hg : g ≠ 0) :
    0 < ‖friedrichsResolvent (ymK0PosSymOp 3 g su2K0Fabc)‖⁻¹ - 1 := by
  let P := ymK0PosSymOp 3 g su2K0Fabc
  let R := friedrichsResolvent P
  let A := ymK0InnerFriedrichsUSA 3 g su2K0Fabc
  let μ : ℝ := ‖R‖⁻¹ - 1
  haveI : Nontrivial (L2d (3 * 3)) := by
    refine ⟨⟨pgLp (1 : MvPolynomial (Fin (3 * 3)) ℂ), 0, ?_⟩⟩
    intro h
    have hmap : pgMap (d := 3 * 3) (1 : MvPolynomial (Fin (3 * 3)) ℂ) = 0 := by
      simpa [HermiteProductCore.pgMap_apply] using h
    have h0 : (1 : MvPolynomial (Fin (3 * 3)) ℂ) = 0 :=
      pgMap_injective (hmap.trans (map_zero pgMap).symm)
    exact one_ne_zero h0
  have hRsa : IsSelfAdjoint R := friedrichsResolvent_isSelfAdjoint P
  have hRnum : ∀ x : L2d (3 * 3), 0 ≤ (inner ℂ x (R x)).re := by
    intro x
    have hre : (inner ℂ x (R x)).re = ‖formRiesz P x‖ ^ 2 := by
      rw [inner_friedrichsResolvent]
      exact BookProof.FriedrichsExtension.re_inner_self (F := FormSpace P) (formRiesz P x)
    rw [hre]
    exact sq_nonneg _
  have hcompact : IsCompactOperator R :=
    su2_ymK0_friedrichsResolvent_isCompactOperator (g := g) hg
  obtain ⟨φ, hφ1, hφeig⟩ :=
    exists_unit_eigenvector_of_isCompactOperator_pos R hRsa hRnum hcompact
  have hlam_ne : ‖R‖ ≠ 0 := by
    simpa only [P, R] using su2_ymK0_friedrichsResolvent_norm_ne_zero (g := g)
  have heig' : friedrichsResolvent (ymK0PosSymOp 3 g su2K0Fabc) φ =
      ((‖friedrichsResolvent (ymK0PosSymOp 3 g su2K0Fabc)‖ : ℝ) : ℂ) • φ := by
    simpa only [P, R] using hφeig
  have hlam_ne' : ‖friedrichsResolvent (ymK0PosSymOp 3 g su2K0Fabc)‖ ≠ 0 := by
    simpa only [P, R] using hlam_ne
  obtain ⟨ψ, hψ1, hψeig⟩ :=
    ymK0Inner_resolvent_eigen_to_friedrichsOp_eigen 3 g su2K0Fabc hlam_ne' hφ1 heig'
  obtain ⟨a, b, c, hmpos, hm⟩ := suN_ymK0_friedrichs_form_gap 2 (by norm_num) hg
  have hle : ymMomContGap g (suNGaugeAlgebra 2 (by norm_num)).f a b c *
        ‖(ψ : L2d (3 * 3))‖ ^ 2 ≤ quadForm A.op ψ := by
    have h := hm ψ
    simpa [su2K0Fabc] using h
  have hinner : inner ℂ (ψ : L2d (3 * 3)) (ψ : L2d (3 * 3)) = (1 : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K, hψ1]
    norm_num
  have hψeig' : A.op ψ = ((μ : ℝ) : ℂ) • (ψ : L2d (3 * 3)) := by
    simpa only [A, P, R, μ] using hψeig
  have hq : quadForm A.op ψ = μ := by
    unfold quadForm
    rw [hψeig', inner_smul_right, hinner]
    simp
  rw [hq, hψ1] at hle
  exact lt_of_lt_of_le hmpos (by simpa using hle)

set_option maxHeartbeats 1000000 in
-- Unfolding the bundled Friedrichs resolvent and inner domain coercions is slow here.
/-- **`SU(2)` excited-state form gap above the top ground energy under positivity
improving** on `L²(ℝ⁹)` for every `g ≠ 0`.  The sharp top energy form gap, the simple top
ground state, and compact resolvent produce `δ > 0` such that every domain vector
orthogonal to the top ground state satisfies `(μ + δ)‖y‖² ≤ quadForm(A.op y)` at the
concrete `μ = ‖(P + 1)⁻¹‖⁻¹ - 1`.  Positivity improving remains the only open Step 3c
input. -/
theorem su2_ymK0Inner_exists_excited_form_gap_of_positivityImproving
    {g : ℝ} (hg : g ≠ 0)
    (hRpos : ∀ f : L2d (3 * 3), L2Nonnegative f → f ≠ 0 →
      L2StrictlyPositive ((friedrichsResolvent (ymK0PosSymOp 3 g su2K0Fabc)) f)) :
    ∃ ψ : (ymK0InnerFriedrichsUSA 3 g su2K0Fabc).domain, ∃ δ > 0,
      ‖(ψ : L2d (3 * 3))‖ = 1 ∧
      (ymK0InnerFriedrichsUSA 3 g su2K0Fabc).op ψ =
        (((‖friedrichsResolvent (ymK0PosSymOp 3 g su2K0Fabc)‖⁻¹ - 1 : ℝ) : ℂ)) •
          (ψ : L2d (3 * 3)) ∧
      ∀ y : (ymK0InnerFriedrichsUSA 3 g su2K0Fabc).domain,
        inner ℂ (ψ : L2d (3 * 3)) (y : L2d (3 * 3)) = 0 →
          ((‖friedrichsResolvent (ymK0PosSymOp 3 g su2K0Fabc)‖⁻¹ - 1) + δ) *
              ‖(y : L2d (3 * 3))‖ ^ 2 ≤
            quadForm (ymK0InnerFriedrichsUSA 3 g su2K0Fabc).op y := by
  let P := ymK0PosSymOp 3 g su2K0Fabc
  let R := friedrichsResolvent P
  let A := ymK0InnerFriedrichsUSA 3 g su2K0Fabc
  let μ : ℝ := ‖R‖⁻¹ - 1
  have hsimple : HasK0InnerSimpleGroundState 3 g su2K0Fabc μ := by
    simpa only [P, R, μ] using
      su2_hasK0InnerSimpleGroundState_top_of_positivityImproving (g := g) hg hRpos
  have hgap : HasK0InnerFriedrichsFormGap 3 g su2K0Fabc μ := by
    simpa only [P, R, μ] using su2_ymK0_friedrichs_form_gap_top (g := g)
  have hμ : 0 < μ := by
    simpa only [P, R, μ] using su2_ymK0_friedrichs_form_gap_top_pos (g := g) hg
  have hcompact : IsCompactOperator (friedrichsResolvent (ymK0PosSymOp 3 g su2K0Fabc)) :=
    su2_ymK0_friedrichsResolvent_isCompactOperator (g := g) hg
  have hex := ymK0Inner_exists_quadForm_gap_of_compact_resolvent_simple 3 g su2K0Fabc
    hcompact hμ hgap hsimple
  simpa only [P, R, A, μ] using hex

set_option maxHeartbeats 2000000 in
-- Unfolding the bundled Friedrichs resolvent and inner domain coercions is slow here.
/-- **`SU(2)` no excited eigenvalue below the gap under positivity improving** on
`L²(ℝ⁹)` for every `g ≠ 0`.  Positivity improving of the concrete resolvent gives a
unit top ground eigenvector `ψ` at `μ = ‖(P + 1)⁻¹‖⁻¹ - 1` and `δ > 0` such that no
Friedrichs-domain eigenvector orthogonal to `ψ` has a real eigenvalue `λ < μ + δ`. -/
theorem su2_ymK0Inner_no_excited_eigenvalue_below_gap_of_positivityImproving
    {g : ℝ} (hg : g ≠ 0)
    (hRpos : ∀ f : L2d (3 * 3), L2Nonnegative f → f ≠ 0 →
      L2StrictlyPositive ((friedrichsResolvent (ymK0PosSymOp 3 g su2K0Fabc)) f)) :
    ∃ ψ : (ymK0InnerFriedrichsUSA 3 g su2K0Fabc).domain, ∃ δ > 0,
      ‖(ψ : L2d (3 * 3))‖ = 1 ∧
      (ymK0InnerFriedrichsUSA 3 g su2K0Fabc).op ψ =
        (((‖friedrichsResolvent (ymK0PosSymOp 3 g su2K0Fabc)‖⁻¹ - 1 : ℝ) : ℂ)) •
          (ψ : L2d (3 * 3)) ∧
      ∀ (lam : ℝ),
        lam < (‖friedrichsResolvent (ymK0PosSymOp 3 g su2K0Fabc)‖⁻¹ - 1) + δ →
        ∀ y : (ymK0InnerFriedrichsUSA 3 g su2K0Fabc).domain,
          inner ℂ (ψ : L2d (3 * 3)) (y : L2d (3 * 3)) = 0 →
          (ymK0InnerFriedrichsUSA 3 g su2K0Fabc).op y =
            (lam : ℂ) • (y : L2d (3 * 3)) →
          (y : L2d (3 * 3)) = 0 := by
  let A := ymK0InnerFriedrichsUSA 3 g su2K0Fabc
  obtain ⟨ψ, δ, hδ, hψnorm, hψeig, hbound⟩ :=
    su2_ymK0Inner_exists_excited_form_gap_of_positivityImproving (g := g) hg hRpos
  refine ⟨ψ, δ, hδ, hψnorm, hψeig, ?_⟩
  intro lam hlam y horth hyeig
  have hq : quadForm A.op y = lam * ‖(y : L2d (3 * 3))‖ ^ 2 := by
    unfold quadForm
    rw [hyeig, inner_smul_right]
    have hinner : inner ℂ (y : L2d (3 * 3)) (y : L2d (3 * 3)) =
        ((‖(y : L2d (3 * 3))‖ : ℂ)) ^ 2 :=
      inner_self_eq_norm_sq_to_K (y : L2d (3 * 3))
    rw [hinner, ← Complex.ofReal_pow]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hle := hbound y horth
  have hle' : (‖friedrichsResolvent (ymK0PosSymOp 3 g su2K0Fabc)‖⁻¹ - 1 + δ) *
      ‖(y : L2d (3 * 3))‖ ^ 2 ≤ lam * ‖(y : L2d (3 * 3))‖ ^ 2 := by
    rw [hq] at hle
    exact hle
  have hpos :
      0 < ((‖friedrichsResolvent (ymK0PosSymOp 3 g su2K0Fabc)‖⁻¹ - 1) + δ) - lam :=
    sub_pos.mpr hlam
  have hmul :
      0 ≤ (((‖friedrichsResolvent (ymK0PosSymOp 3 g su2K0Fabc)‖⁻¹ - 1) + δ) - lam) *
        ‖(y : L2d (3 * 3))‖ ^ 2 :=
    mul_nonneg (le_of_lt hpos) (sq_nonneg _)
  have hzero : ‖(y : L2d (3 * 3))‖ ^ 2 ≤ 0 := by nlinarith [hle', hmul]
  have hnorm : ‖(y : L2d (3 * 3))‖ = 0 := by
    nlinarith [norm_nonneg (y : L2d (3 * 3))]
  exact norm_eq_zero.mp hnorm

set_option maxHeartbeats 2000000 in
-- Unfolding the bundled Friedrichs resolvent and inner domain coercions is slow here.
/-- **`SU(2)` excited-state coercivity under positivity improving** on `L²(ℝ⁹)` for
every `g ≠ 0`.  Positivity improving of the concrete resolvent gives a unit top
ground eigenvector `ψ` at `μ = ‖(P + 1)⁻¹‖⁻¹ - 1` and `δ > 0` such that every
domain vector `y` orthogonal to `ψ` satisfies
`(μ + δ - λ)‖y‖ ≤ ‖A y - λ y‖` for all `λ < μ + δ`. -/
theorem su2_ymK0Inner_excited_coercive_of_positivityImproving
    {g : ℝ} (hg : g ≠ 0)
    (hRpos : ∀ f : L2d (3 * 3), L2Nonnegative f → f ≠ 0 →
      L2StrictlyPositive ((friedrichsResolvent (ymK0PosSymOp 3 g su2K0Fabc)) f)) :
    ∃ ψ : (ymK0InnerFriedrichsUSA 3 g su2K0Fabc).domain, ∃ δ > 0,
      ‖(ψ : L2d (3 * 3))‖ = 1 ∧
      (ymK0InnerFriedrichsUSA 3 g su2K0Fabc).op ψ =
        (((‖friedrichsResolvent (ymK0PosSymOp 3 g su2K0Fabc)‖⁻¹ - 1 : ℝ) : ℂ)) •
          (ψ : L2d (3 * 3)) ∧
      ∀ (lam : ℝ),
        lam < (‖friedrichsResolvent (ymK0PosSymOp 3 g su2K0Fabc)‖⁻¹ - 1) + δ →
        ∀ y : (ymK0InnerFriedrichsUSA 3 g su2K0Fabc).domain,
          inner ℂ (ψ : L2d (3 * 3)) (y : L2d (3 * 3)) = 0 →
          (((‖friedrichsResolvent (ymK0PosSymOp 3 g su2K0Fabc)‖⁻¹ - 1) + δ) - lam) *
              ‖(y : L2d (3 * 3))‖ ≤
            ‖(ymK0InnerFriedrichsUSA 3 g su2K0Fabc).op y -
              (lam : ℂ) • (y : L2d (3 * 3))‖ := by
  let A := ymK0InnerFriedrichsUSA 3 g su2K0Fabc
  obtain ⟨ψ, δ, hδ, hψnorm, hψeig, hbound⟩ :=
    su2_ymK0Inner_exists_excited_form_gap_of_positivityImproving (g := g) hg hRpos
  refine ⟨ψ, δ, hδ, hψnorm, hψeig, ?_⟩
  intro lam hlam y horth
  have hfloor := hbound y horth
  have hpos :
      0 < ((‖friedrichsResolvent (ymK0PosSymOp 3 g su2K0Fabc)‖⁻¹ - 1) + δ) - lam :=
    sub_pos.mpr hlam
  have hself : (inner ℂ (y : L2d (3 * 3)) (y : L2d (3 * 3))).re =
      ‖(y : L2d (3 * 3))‖ ^ 2 :=
    inner_self_eq_norm_sq (𝕜 := ℂ) (y : L2d (3 * 3))
  have hquad : quadForm A.op y = (inner ℂ (y : L2d (3 * 3)) (A.op y)).re := rfl
  have hre_sub :
      (((‖friedrichsResolvent (ymK0PosSymOp 3 g su2K0Fabc)‖⁻¹ - 1) + δ) - lam) *
          ‖(y : L2d (3 * 3))‖ ^ 2 ≤
        (inner ℂ (y : L2d (3 * 3))
          (A.op y - (lam : ℂ) • (y : L2d (3 * 3)))).re := by
    rw [inner_sub_right, inner_smul_right]
    rw [Complex.sub_re, Complex.mul_re]
    simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    rw [hself]
    rw [← hquad]
    linarith
  have hcs : (inner ℂ (y : L2d (3 * 3))
        (A.op y - (lam : ℂ) • (y : L2d (3 * 3)))).re ≤
      ‖(y : L2d (3 * 3))‖ * ‖A.op y - (lam : ℂ) • (y : L2d (3 * 3))‖ :=
    (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
  by_cases hy0 : ‖(y : L2d (3 * 3))‖ = 0
  · rw [hy0, mul_zero]
    exact norm_nonneg _
  · have hypos : 0 < ‖(y : L2d (3 * 3))‖ :=
      lt_of_le_of_ne (norm_nonneg _) (Ne.symm hy0)
    nlinarith [hre_sub, hcs, hypos]

set_option maxHeartbeats 2000000 in
-- Unfolding the bundled Friedrichs resolvent and inner domain coercions is slow here.
/-- **`SU(2)` excited-state resolvent bound under positivity improving** on `L²(ℝ⁹)`
for every `g ≠ 0`.  Positivity improving gives a unit top ground eigenvector `ψ` at
`μ = ‖(P + 1)⁻¹‖⁻¹ - 1` and `δ > 0` such that the concrete resolvent is a contraction
with explicit constant `1 / (μ + δ + 1)` on the orthogonal complement of `ψ`, in both
operator norm and numerical-range form. -/
theorem su2_ymK0Inner_excited_resolvent_bound_of_positivityImproving
    {g : ℝ} (hg : g ≠ 0)
    (hRpos : ∀ f : L2d (3 * 3), L2Nonnegative f → f ≠ 0 →
      L2StrictlyPositive ((friedrichsResolvent (ymK0PosSymOp 3 g su2K0Fabc)) f)) :
    ∃ ψ : (ymK0InnerFriedrichsUSA 3 g su2K0Fabc).domain, ∃ δ > 0,
      ‖(ψ : L2d (3 * 3))‖ = 1 ∧
      (ymK0InnerFriedrichsUSA 3 g su2K0Fabc).op ψ =
        (((‖friedrichsResolvent (ymK0PosSymOp 3 g su2K0Fabc)‖⁻¹ - 1 : ℝ) : ℂ)) •
          (ψ : L2d (3 * 3)) ∧
      ∀ u : L2d (3 * 3),
        inner ℂ (ψ : L2d (3 * 3)) u = 0 →
          ‖friedrichsResolvent (ymK0PosSymOp 3 g su2K0Fabc) u‖ ≤
            (1 / ((‖friedrichsResolvent (ymK0PosSymOp 3 g su2K0Fabc)‖⁻¹ - 1) + δ + 1)) *
              ‖u‖ ∧
          (inner ℂ u (friedrichsResolvent (ymK0PosSymOp 3 g su2K0Fabc) u)).re ≤
            (1 / ((‖friedrichsResolvent (ymK0PosSymOp 3 g su2K0Fabc)‖⁻¹ - 1) + δ + 1)) *
              ‖u‖ ^ 2 := by
  let P := ymK0PosSymOp 3 g su2K0Fabc
  let A := ymK0InnerFriedrichsUSA 3 g su2K0Fabc
  let R := friedrichsResolvent P
  obtain ⟨ψ, δ, hδ, hψnorm, hψeig, hbound⟩ :=
    su2_ymK0Inner_exists_excited_form_gap_of_positivityImproving (g := g) hg hRpos
  refine ⟨ψ, δ, hδ, hψnorm, hψeig, ?_⟩
  intro u horth
  have hdense : Dense (P.dom : Set (L2d (3 * 3))) := ymK0PosSymOp_dense 3 g su2K0Fabc
  let M : ℝ := (‖R‖⁻¹ - 1) + δ + 1
  have hMpos : 0 < M := by
    have hμpos : 0 < ‖R‖⁻¹ - 1 := by
      simpa only [P, R] using su2_ymK0_friedrichs_form_gap_top_pos (g := g) hg
    dsimp only [M]
    linarith
  have hRψ : R (ψ : L2d (3 * 3)) = ((‖R‖ : ℝ) : ℂ) • (ψ : L2d (3 * 3)) := by
    let μ : ℝ := ‖R‖⁻¹ - 1
    have hμ1 : μ + 1 ≠ 0 := by
      have hnorm_ne : ‖R‖ ≠ 0 := by
        simpa only [P, R] using su2_ymK0_friedrichsResolvent_norm_ne_zero (g := g)
      have heq : μ + 1 = ‖R‖⁻¹ := by dsimp [μ]; ring
      rw [heq]
      exact inv_ne_zero hnorm_ne
    have h := su2_ymK0Inner_eigen_to_resolvent_eigen (g := g) (mu := μ) hμ1 ψ
      (by simpa only [P, A, R, μ] using hψeig)
    have hcoef : (1 / (μ + 1) : ℝ) = ‖R‖ := by
      dsimp [μ]
      rw [show (‖R‖⁻¹ - 1) + 1 = ‖R‖⁻¹ by ring]
      rw [one_div, inv_inv]
    rw [hcoef] at h
    simpa only [P, A, R] using h
  have hRorth :
      inner ℂ (ψ : L2d (3 * 3)) ((R : L2d (3 * 3) →L[ℂ] L2d (3 * 3)) u) = 0 := by
    have hsa : IsSelfAdjoint R := friedrichsResolvent_isSelfAdjoint P
    have h1 : inner ℂ (R (ψ : L2d (3 * 3))) u = 0 := by
      rw [hRψ, inner_smul_left, horth, mul_zero]
    calc inner ℂ (ψ : L2d (3 * 3)) (R u)
        = inner ℂ (R (ψ : L2d (3 * 3))) u := (hsa.isSymmetric _ _).symm
      _ = 0 := h1
  let y : A.domain :=
    ⟨R u, by simpa only [P, A, R] using resolvent_mem_friedrichsDomain P u⟩
  have hyorth : inner ℂ (ψ : L2d (3 * 3)) (y : L2d (3 * 3)) = 0 := hRorth
  have hybound := hbound y hyorth
  have hop : A.op y = u - R u := by
    have hpre : preim R y = u := by
      have hinj : Function.Injective R :=
        friedrichsResolvent_injective P hdense
      refine preim_eq R hinj y ?_
      rfl
    have happ := friedrichsOp_apply P hdense y
    rw [show (A.op y) = friedrichsOp P hdense y from rfl, happ]
    rw [show (preim R y) = u from hpre]
    simp [y]
  have hq : quadForm A.op y = (inner ℂ u (R u)).re - ‖R u‖ ^ 2 := by
    unfold quadForm
    rw [hop]
    change (inner ℂ (R u) (u - R u)).re = (inner ℂ u (R u)).re - ‖R u‖ ^ 2
    rw [inner_sub_right, Complex.sub_re]
    have hself : (inner ℂ (R u) (R u)).re = ‖R u‖ ^ 2 :=
      inner_self_eq_norm_sq (𝕜 := ℂ) (R u)
    rw [hself]
    have hsym : (inner ℂ (R u) u).re = (inner ℂ u (R u)).re := by
      have h := congrArg Complex.re (inner_conj_symm (𝕜 := ℂ) (R u) u)
      simpa only [Complex.conj_re] using h.symm
    rw [hsym]
  rw [hq] at hybound
  have hMineq : M * ‖R u‖ ^ 2 ≤ (inner ℂ u (R u)).re := by
    have hM' : ((‖R‖⁻¹ - 1) + δ) * ‖R u‖ ^ 2 ≤
        (inner ℂ u (R u)).re - ‖R u‖ ^ 2 := by
      simpa only [M] using hybound
    dsimp only [M]
    linarith
  have hcs : (inner ℂ u (R u)).re ≤ ‖u‖ * ‖R u‖ :=
    (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
  have hnorm_le : ‖R u‖ ≤ (1 / M) * ‖u‖ := by
    by_cases h0 : ‖R u‖ = 0
    · rw [h0]
      positivity
    · have hpos : 0 < ‖R u‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
      have hle : M * ‖R u‖ ≤ ‖u‖ := by
        have hmul : ‖R u‖ * (M * ‖R u‖) ≤ ‖R u‖ * ‖u‖ := by
          nlinarith [hMineq, hcs]
        exact le_of_mul_le_mul_left hmul hpos
      rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hMpos]
      linarith
  refine ⟨hnorm_le, ?_⟩
  calc (inner ℂ u (R u)).re ≤ ‖u‖ * ‖R u‖ := hcs
    _ ≤ ‖u‖ * ((1 / M) * ‖u‖) :=
        mul_le_mul_of_nonneg_left hnorm_le (norm_nonneg u)
    _ = (1 / M) * ‖u‖ ^ 2 := by ring

set_option maxHeartbeats 1000000 in
-- Unfolding the bundled Friedrichs resolvent inside the iteration bound is slow.
/-- **`SU(2)` excited resolvent geometric decay under positivity improving** on
`L²(ℝ⁹)` for every `g ≠ 0`.  The top ground eigenvector `ψ` and gap `δ > 0` from
`su2_ymK0Inner_excited_resolvent_bound_of_positivityImproving` also give the explicit
geometric decay `‖(P + 1)⁻¹ ^ n u‖ ≤ (1 / (μ + δ + 1))^n ‖u‖` on `ψ⊥` for every `n`. -/
theorem su2_ymK0Inner_excited_resolvent_iterate_bound_of_positivityImproving
    {g : ℝ} (hg : g ≠ 0)
    (hRpos : ∀ f : L2d (3 * 3), L2Nonnegative f → f ≠ 0 →
      L2StrictlyPositive ((friedrichsResolvent (ymK0PosSymOp 3 g su2K0Fabc)) f)) :
    ∃ ψ : (ymK0InnerFriedrichsUSA 3 g su2K0Fabc).domain, ∃ δ > 0,
      ‖(ψ : L2d (3 * 3))‖ = 1 ∧
      (ymK0InnerFriedrichsUSA 3 g su2K0Fabc).op ψ =
        (((‖friedrichsResolvent (ymK0PosSymOp 3 g su2K0Fabc)‖⁻¹ - 1 : ℝ) : ℂ)) •
          (ψ : L2d (3 * 3)) ∧
      ∀ (n : ℕ) (u : L2d (3 * 3)),
        inner ℂ (ψ : L2d (3 * 3)) u = 0 →
          ‖((friedrichsResolvent (ymK0PosSymOp 3 g su2K0Fabc) :
              L2d (3 * 3) →L[ℂ] L2d (3 * 3)) ^ n) u‖ ≤
            (1 / ((‖friedrichsResolvent (ymK0PosSymOp 3 g su2K0Fabc)‖⁻¹ - 1) + δ + 1)) ^ n *
              ‖u‖ := by
  let P := ymK0PosSymOp 3 g su2K0Fabc
  let A := ymK0InnerFriedrichsUSA 3 g su2K0Fabc
  let R : L2d (3 * 3) →L[ℂ] L2d (3 * 3) := friedrichsResolvent P
  obtain ⟨ψ, δ, hδ, hψnorm, hψeig, hbound⟩ :=
    su2_ymK0Inner_excited_resolvent_bound_of_positivityImproving (g := g) hg hRpos
  refine ⟨ψ, δ, hδ, hψnorm, hψeig, ?_⟩
  let c : ℝ := 1 / ((‖R‖⁻¹ - 1) + δ + 1)
  have hcM : 0 ≤ c := by
    have hμpos : 0 < ‖R‖⁻¹ - 1 := by
      simpa only [P, R] using su2_ymK0_friedrichs_form_gap_top_pos (g := g) hg
    dsimp only [c]
    exact le_of_lt (one_div_pos.mpr (by linarith))
  have hRψ : R (ψ : L2d (3 * 3)) = ((‖R‖ : ℝ) : ℂ) • (ψ : L2d (3 * 3)) := by
    let μ : ℝ := ‖R‖⁻¹ - 1
    have hnorm_ne : ‖R‖ ≠ 0 := by
      simpa only [P, R] using su2_ymK0_friedrichsResolvent_norm_ne_zero (g := g)
    have hμ1 : μ + 1 ≠ 0 := by
      have heq : μ + 1 = ‖R‖⁻¹ := by dsimp [μ]; ring
      rw [heq]
      exact inv_ne_zero hnorm_ne
    have h := su2_ymK0Inner_eigen_to_resolvent_eigen (g := g) (mu := μ) hμ1 ψ
      (by simpa only [P, A, R, μ] using hψeig)
    have hcoef : (1 / (μ + 1) : ℝ) = ‖R‖ := by
      dsimp [μ]
      rw [show (‖R‖⁻¹ - 1) + 1 = ‖R‖⁻¹ by ring]
      rw [one_div, inv_inv]
    rw [hcoef] at h
    simpa only [P, A, R] using h
  have hRorth : ∀ v : L2d (3 * 3),
      inner ℂ (ψ : L2d (3 * 3)) v = 0 →
        inner ℂ (ψ : L2d (3 * 3)) (R v) = 0 := by
    intro v hv
    have hsa : IsSelfAdjoint R := friedrichsResolvent_isSelfAdjoint P
    have h1 : inner ℂ (R (ψ : L2d (3 * 3))) v = 0 := by
      rw [hRψ, inner_smul_left, hv, mul_zero]
    calc inner ℂ (ψ : L2d (3 * 3)) (R v)
        = inner ℂ (R (ψ : L2d (3 * 3))) v := (hsa.isSymmetric _ _).symm
      _ = 0 := h1
  have horth_all : ∀ (n : ℕ) (u : L2d (3 * 3)),
      inner ℂ (ψ : L2d (3 * 3)) u = 0 →
        inner ℂ (ψ : L2d (3 * 3)) ((R ^ n) u) = 0 := by
    intro n
    induction n with
    | zero =>
        intro u hu
        simpa using hu
    | succ n ih =>
        intro u hu
        rw [pow_succ']
        exact hRorth ((R ^ n) u) (ih u hu)
  intro n
  induction n with
  | zero =>
      intro u hu
      rw [pow_zero]
      change ‖(1 : L2d (3 * 3) →L[ℂ] L2d (3 * 3)) u‖ ≤ 1 * ‖u‖
      rw [ContinuousLinearMap.one_apply, one_mul]
  | succ n ih =>
      intro u hu
      have horth := horth_all n u hu
      have hnorm := ih u hu
      have hstep : ‖R ((R ^ n) u)‖ ≤ c * ‖(R ^ n) u‖ := (hbound _ horth).1
      have hpow : ((R : L2d (3 * 3) →L[ℂ] L2d (3 * 3)) ^ (n + 1)) u =
          R ((R ^ n) u) := by
        rw [pow_succ']
        rfl
      change ‖((R : L2d (3 * 3) →L[ℂ] L2d (3 * 3)) ^ (n + 1)) u‖ ≤
        c ^ (n + 1) * ‖u‖
      rw [hpow]
      calc ‖R ((R ^ n) u)‖ ≤ c * ‖(R ^ n) u‖ := hstep
        _ ≤ c * (c ^ n * ‖u‖) := mul_le_mul_of_nonneg_left hnorm hcM
        _ = c ^ (n + 1) * ‖u‖ := by
            rw [pow_succ]
            ring

set_option maxHeartbeats 1000000 in
-- Unfolding the bundled Friedrichs resolvent and inner domain coercions is slow here.
/-- **`SU(2)` top-energy ground spectral projection under positivity improving** on
`L²(ℝ⁹)` for every `g ≠ 0`.  At `μ = ‖(P + 1)⁻¹‖⁻¹ - 1`, the inner PVM has no mass
below `μ` or on `(0, μ)`, and the projection at `{μ}` is the rank-one ground projection
`φ ↦ ⟪ψ, φ⟫ ψ` whose complement on `(μ, ∞)` is `φ ↦ φ - ⟪ψ, φ⟫ ψ`.  Positivity improving
remains the only open Step 3c input. -/
theorem su2_ymK0InnerPvm_top_ground_projection_of_positivityImproving
    {g : ℝ} (hg : g ≠ 0)
    (hRpos : ∀ f : L2d (3 * 3), L2Nonnegative f → f ≠ 0 →
      L2StrictlyPositive ((friedrichsResolvent (ymK0PosSymOp 3 g su2K0Fabc)) f)) :
    let μ : ℝ := ‖friedrichsResolvent (ymK0PosSymOp 3 g su2K0Fabc)‖⁻¹ - 1
    ∃ ψ : (ymK0InnerFriedrichsUSA 3 g su2K0Fabc).domain,
      ‖(ψ : L2d (3 * 3))‖ = 1 ∧
      (ymK0InnerFriedrichsUSA 3 g su2K0Fabc).op ψ = (μ : ℂ) • (ψ : L2d (3 * 3)) ∧
      (ymK0InnerPvm 3 g su2K0Fabc).p (Set.Iio μ) = 0 ∧
      (ymK0InnerPvm 3 g su2K0Fabc).p (Set.Ioo 0 μ) = 0 ∧
      (∀ φ : L2d (3 * 3),
        (ymK0InnerPvm 3 g su2K0Fabc).p ({μ} : Set ℝ) φ =
          (inner ℂ (ψ : L2d (3 * 3)) φ : ℂ) • (ψ : L2d (3 * 3))) ∧
      (∀ φ : L2d (3 * 3),
        (ymK0InnerPvm 3 g su2K0Fabc).p (Set.Ioi μ) φ =
          φ - (inner ℂ (ψ : L2d (3 * 3)) φ : ℂ) • (ψ : L2d (3 * 3))) := by
  dsimp only
  let P := ymK0PosSymOp 3 g su2K0Fabc
  let R := friedrichsResolvent P
  let μ : ℝ := ‖R‖⁻¹ - 1
  have hμ : 0 < μ := by
    simpa only [P, R, μ] using su2_ymK0_friedrichs_form_gap_top_pos (g := g) hg
  have hgap : HasK0InnerFriedrichsFormGap 3 g su2K0Fabc μ := by
    simpa only [P, R, μ] using su2_ymK0_friedrichs_form_gap_top (g := g)
  have hsimple : HasK0InnerSimpleGroundState 3 g su2K0Fabc μ := by
    simpa only [P, R, μ] using
      su2_hasK0InnerSimpleGroundState_top_of_positivityImproving (g := g) hg hRpos
  obtain ⟨ψ, hψnorm, hψeig, huniq⟩ := hsimple
  have hsing : ∀ φ : L2d (3 * 3),
      (ymK0InnerPvm 3 g su2K0Fabc).p ({μ} : Set ℝ) φ =
        (inner ℂ (ψ : L2d (3 * 3)) φ : ℂ) • (ψ : L2d (3 * 3)) := fun φ =>
    ymK0InnerPvm_eq_inner_smul_of_simple_ground 3 g su2K0Fabc ψ hψnorm hψeig huniq φ
  refine ⟨ψ, hψnorm, hψeig, ?_, ?_, hsing, ?_⟩
  · exact ymK0InnerPvm_Iio_gap_eq_zero 3 g su2K0Fabc hμ hgap
  · exact ymK0InnerPvm_Ioo_zero_gap_eq_zero 3 g su2K0Fabc hμ hgap
  · intro φ
    let Q := ymK0InnerPvm 3 g su2K0Fabc
    have hIio : Q.p (Set.Iio μ) φ = 0 := by
      have h := ymK0InnerPvm_Iio_gap_eq_zero 3 g su2K0Fabc hμ hgap
      exact congrArg (fun L : L2d (3 * 3) →L[ℂ] L2d (3 * 3) => L φ) h
    have hunion1 : Set.Iic μ = Set.Iio μ ∪ ({μ} : Set ℝ) := by
      ext x
      simp only [Set.mem_Iic, Set.mem_union, Set.mem_Iio, Set.mem_singleton_iff]
      constructor
      · intro hx
        rcases lt_or_eq_of_le hx with hlt | heq
        · exact Or.inl hlt
        · exact Or.inr heq
      · rintro (hlt | heq)
        · exact le_of_lt hlt
        · rw [heq]
    have hdisj1 : Disjoint (Set.Iio μ) ({μ} : Set ℝ) := by
      rw [Set.disjoint_iff_inter_eq_empty]
      ext x
      simp
    have hIic : Q.p (Set.Iic μ) φ =
        (inner ℂ (ψ : L2d (3 * 3)) φ : ℂ) • (ψ : L2d (3 * 3)) := by
      have hadd := Q.add_of_disjoint measurableSet_Iio (measurableSet_singleton μ) hdisj1 φ
      rw [← hunion1, hIio, hsing φ, zero_add] at hadd
      exact hadd
    have hunion2 : Set.Iic μ ∪ Set.Ioi μ = (Set.univ : Set ℝ) := by
      ext x
      simp only [Set.mem_union, Set.mem_Iic, Set.mem_Ioi, Set.mem_univ, iff_true]
      exact le_or_gt x μ
    have hdisj2 : Disjoint (Set.Iic μ) (Set.Ioi μ) := by
      rw [Set.disjoint_iff_inter_eq_empty]
      ext x
      simp
    have hadd := Q.add_of_disjoint measurableSet_Iic measurableSet_Ioi hdisj2 φ
    rw [hunion2, Q.univ, hIic] at hadd
    rw [eq_sub_iff_add_eq, add_comm]
    exact hadd.symm

end CompactFormEmbedding

/-! ## Step 2b: strong-resolvent continuity `k → 0` under a positive form perturbation -/

section StrongResolventContinuity

noncomputable section

section Abstract

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- A positive symmetric operator with the positive form perturbation `t² W`
added on the same domain. -/
noncomputable def posSquarePerturb (P : PosSymOp F) (W : P.dom →ₗ[ℂ] F)
    (hWsym : SymmetricOn P.dom W)
    (hWpos : ∀ x : P.dom, 0 ≤ quadForm W x) (t : ℝ) : PosSymOp F where
  dom := P.dom
  op := P.op + (((t ^ 2 : ℝ) : ℂ)) • W
  sym := by
    intro x y
    simp only [LinearMap.add_apply, LinearMap.smul_apply, inner_add_left, inner_add_right,
      inner_smul_left, inner_smul_right, Complex.conj_ofReal]
    rw [P.sym x y, hWsym x y]
  pos := by
    intro x
    have hq : quadForm (P.op + (((t ^ 2 : ℝ) : ℂ)) • W) x
        = quadForm P.op x + t ^ 2 * quadForm W x := by
      simp only [quadForm, LinearMap.add_apply, LinearMap.smul_apply, inner_add_right,
        inner_smul_right, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]
    rw [hq]
    have ht : (0 : ℝ) ≤ t ^ 2 := sq_nonneg t
    have h1 := P.pos x
    have h2 := hWpos x
    nlinarith [mul_nonneg ht h2]

omit [CompleteSpace F] in
theorem posSquarePerturb_quadForm (P : PosSymOp F) (W : P.dom →ₗ[ℂ] F)
    (hWsym : SymmetricOn P.dom W) (hWpos : ∀ x : P.dom, 0 ≤ quadForm W x)
    (t : ℝ) (x : P.dom) :
    quadForm (posSquarePerturb P W hWsym hWpos t).op x
      = quadForm P.op x + t ^ 2 * quadForm W x := by
  simp only [posSquarePerturb, quadForm, LinearMap.add_apply, LinearMap.smul_apply,
    inner_add_right, inner_smul_right, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]

/-- The Friedrichs resolvent is a contraction. -/
theorem norm_friedrichsResolvent_le_one (P : PosSymOp F) :
    ‖friedrichsResolvent P‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u => ?_
  calc ‖friedrichsResolvent P u‖
      = ‖formExt P (formRiesz P u)‖ := rfl
    _ ≤ ‖formRiesz P u‖ := norm_formExt_apply_le P _
    _ ≤ ‖u‖ := norm_formRiesz_le P u
    _ = 1 * ‖u‖ := by ring

theorem norm_friedrichsResolvent_apply_le (P : PosSymOp F) (u : F) :
    ‖friedrichsResolvent P u‖ ≤ ‖u‖ := by
  calc ‖friedrichsResolvent P u‖ ≤ ‖friedrichsResolvent P‖ * ‖u‖ :=
        (friedrichsResolvent P).le_opNorm u
    _ ≤ 1 * ‖u‖ := mul_le_mul_of_nonneg_right (norm_friedrichsResolvent_le_one P)
        (norm_nonneg u)
    _ = ‖u‖ := one_mul _

omit [CompleteSpace F] in
private lemma norm_sub_sq_eq_complex (a b : F) :
    ‖a - b‖ ^ 2 = ‖a‖ ^ 2 - 2 * (inner ℂ a b).re + ‖b‖ ^ 2 := by
  have h : ‖a - b‖ ^ 2 = ((inner ℂ (a - b) (a - b) : ℂ)).re := by
    simpa using (re_inner_self (F := F) (a - b)).symm
  rw [h, inner_sub_left, inner_sub_right, inner_sub_right]
  simp only [Complex.sub_re]
  have hba : (inner ℂ b a : ℂ).re = (inner ℂ a b : ℂ).re := by
    have h := congrArg Complex.re (inner_conj_symm (𝕜 := ℂ) a b)
    simpa only [Complex.conj_re] using h
  have h1 : (inner ℂ a a : ℂ).re = ‖a‖ ^ 2 := re_inner_self a
  have h2 : (inner ℂ b b : ℂ).re = ‖b‖ ^ 2 := re_inner_self b
  rw [h1, h2, hba]
  ring

/-- Pointwise Cauchy-Schwarz bound for the Riesz vector: for any core vector `x`,
the `P`-form expression `2 Re⟪u,x⟫ − ‖x‖² − q(x)` is bounded by `Re⟪u,(P+1)⁻¹u⟫`. -/
theorem form_expr_le_resolvent_inner (P : PosSymOp F) (u : F) (x : P.dom) :
    2 * (inner ℂ u (x : F)).re - ‖(x : F)‖ ^ 2 - quadForm P.op x ≤
      (inner ℂ u (friedrichsResolvent P u)).re := by
  let xP : FormDom P := x
  have hxP_amb : toAmbient xP = (x : F) := by
    dsimp only [xP, FormDom.toAmbient, FormDom.toDom]
  have hxP_dom : toDom xP = x := by
    dsimp only [xP, FormDom.toDom]
  let y : FormSpace P := formRiesz P u
  let k : FormSpace P := (xP : FormSpace P)
  have hk_ext : formExt P k = (x : F) := by
    simp only [k, formExt_coe]
    exact hxP_amb
  have hk_inner : inner ℂ y k = inner ℂ u (x : F) := by
    rw [formRiesz_spec, hk_ext]
  have hk_norm : ‖k‖ ^ 2 = ‖(x : F)‖ ^ 2 + quadForm P.op x := by
    have h := FormDom.norm_sq_eq (P := P) xP
    have hnorm : ‖k‖ = ‖xP‖ := by
      simp [k]
    rw [hnorm, h, hxP_amb, hxP_dom]
    rfl
  have hy_norm : ‖y‖ ^ 2 = (inner ℂ u (friedrichsResolvent P u)).re := by
    have h := inner_friedrichsResolvent P u u
    have hre := congrArg Complex.re h
    dsimp only [y]
    rw [hre]
    exact (re_inner_self (formRiesz P u)).symm
  have hcs : (inner ℂ y k).re ≤ ‖y‖ * ‖k‖ :=
    le_trans (Complex.re_le_norm _) (norm_inner_le_norm y k)
  have hcs2 : 2 * (inner ℂ y k).re ≤ ‖y‖ ^ 2 + ‖k‖ ^ 2 := by
    have hsq : 2 * ‖y‖ * ‖k‖ ≤ ‖y‖ ^ 2 + ‖k‖ ^ 2 := by
      have : 0 ≤ (‖y‖ - ‖k‖) ^ 2 := sq_nonneg _
      nlinarith [norm_nonneg y, norm_nonneg k]
    nlinarith [hcs, hsq]
  rw [hk_inner] at hcs2
  rw [hy_norm, hk_norm] at hcs2
  linarith

private lemma le_of_forall_pos_le_add' {a b : ℝ} (h : ∀ ε > 0, a ≤ b + ε) : a ≤ b := by
  by_contra hlt
  push_neg at hlt
  have hpos : 0 < a - b := sub_pos.mpr hlt
  have := h ((a - b) / 2) (by positivity)
  linarith

/-- **Form monotonicity of the Friedrichs resolvent under the positive form perturbation**
`P ↦ P + t² W`: `Re⟪u, (P_t + 1)⁻¹ u⟫ ≤ Re⟪u, (P + 1)⁻¹ u⟫`. -/
theorem re_inner_posSquarePerturb_le (P : PosSymOp F) (W : P.dom →ₗ[ℂ] F)
    (hWsym : SymmetricOn P.dom W) (hWpos : ∀ x : P.dom, 0 ≤ quadForm W x)
    (t : ℝ) (u : F) :
    (inner ℂ u (friedrichsResolvent (posSquarePerturb P W hWsym hWpos t) u)).re ≤
      (inner ℂ u (friedrichsResolvent P u)).re := by
  let Q := posSquarePerturb P W hWsym hWpos t
  have hQt : ∀ x : P.dom,
      quadForm Q.op x = quadForm P.op x + t ^ 2 * quadForm W x :=
    fun x => posSquarePerturb_quadForm P W hWsym hWpos t x
  -- every core expression for `Q` is bounded by `Re⟪u, (P+1)⁻¹ u⟫`
  have hcore : ∀ x : P.dom,
      2 * (inner ℂ u (x : F)).re - ‖(x : F)‖ ^ 2 - quadForm Q.op x ≤
        (inner ℂ u (friedrichsResolvent P u)).re := by
    intro x
    have hPQ : quadForm P.op x ≤ quadForm Q.op x := by
      rw [hQt x]
      have hnn : 0 ≤ t ^ 2 * quadForm W x := mul_nonneg (sq_nonneg t) (hWpos x)
      linarith
    have hP := form_expr_le_resolvent_inner P u x
    linarith
  -- the value `Re⟪u, (Q+1)⁻¹ u⟫` is approached by the `Q`-core expressions
  let y : FormSpace Q := formRiesz Q u
  have hy_norm : ‖y‖ ^ 2 = (inner ℂ u (friedrichsResolvent Q u)).re := by
    have h := inner_friedrichsResolvent Q u u
    have hre := congrArg Complex.re h
    dsimp only [y]
    rw [hre]
    exact (re_inner_self (formRiesz Q u)).symm
  have hbound : (inner ℂ u (friedrichsResolvent Q u)).re ≤
      (inner ℂ u (friedrichsResolvent P u)).re := by
    refine le_of_forall_pos_le_add' fun eps heps => ?_
    have hdense : DenseRange
        (UniformSpace.Completion.toComplL (𝕜 := ℂ) (E := FormDom Q)) :=
      FormDom.denseRange_toComplL Q
    have hmem : (y : FormSpace Q) ∈ closure (Set.range
        (UniformSpace.Completion.toComplL (𝕜 := ℂ) (E := FormDom Q))) :=
      hdense y
    obtain ⟨z, ⟨xQ, rfl⟩, hdist⟩ :=
      Metric.mem_closure_iff.mp hmem (Real.sqrt eps) (Real.sqrt_pos.mpr heps)
    let x : P.dom := xQ
    let xF : FormSpace Q := (xQ : FormSpace Q)
    have hx_amb : (x : F) = toAmbient xQ := rfl
    have hdist' : ‖y - xF‖ < Real.sqrt eps := by
      simpa [dist_eq_norm] using hdist
    have hsq_lt : ‖y - xF‖ ^ 2 < eps := by
      have h1 : ‖y - xF‖ ^ 2 < (Real.sqrt eps) ^ 2 := by
        exact sq_lt_sq.mpr (by
          rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (Real.sqrt_nonneg _)]
          exact hdist')
      rwa [Real.sq_sqrt (le_of_lt heps)] at h1
    have hx_norm : ‖xF‖ ^ 2 = ‖(x : F)‖ ^ 2 + quadForm Q.op x := by
      have h := FormDom.norm_sq_eq (P := Q) xQ
      have hnorm : ‖xF‖ = ‖xQ‖ := by simp [xF]
      have hamb : toAmbient xQ = (x : F) := hx_amb.symm
      rw [hnorm, h, hamb]
      rfl
    have hx_inner : inner ℂ y xF = inner ℂ u (x : F) := by
      have h := formRiesz_spec Q u xF
      have hx_ext : formExt Q xF = (x : F) := by
        simpa only [xF, formExt_coe] using hx_amb.symm
      rw [hx_ext] at h
      exact h
    have hexpr : 2 * (inner ℂ u (x : F)).re - ‖(x : F)‖ ^ 2 - quadForm Q.op x
        = ‖y‖ ^ 2 - ‖y - xF‖ ^ 2 := by
      have hsub := norm_sub_sq_eq_complex y xF
      have hre_inner : (inner ℂ y xF).re = (inner ℂ u (x : F)).re := by
        rw [hx_inner]
      rw [hsub, hx_norm, ← hre_inner]
      ring
    have hx_le := hcore x
    have hy_ge : ‖y‖ ^ 2 - ‖y - xF‖ ^ 2 ≤
        (inner ℂ u (friedrichsResolvent P u)).re := by
      rw [← hexpr]
      exact hx_le
    have hlt : ‖y‖ ^ 2 < (inner ℂ u (friedrichsResolvent P u)).re + eps := by
      linarith
    rw [← hy_norm]
    exact le_of_lt hlt
  exact hbound

/-- The perturbation family is symmetric/self-adjoint at every `t`. -/
theorem friedrichsResolvent_posSquarePerturb_isSelfAdjoint (P : PosSymOp F)
    (W : P.dom →ₗ[ℂ] F) (hWsym : SymmetricOn P.dom W)
    (hWpos : ∀ x : P.dom, 0 ≤ quadForm W x) (t : ℝ) :
    IsSelfAdjoint (friedrichsResolvent (posSquarePerturb P W hWsym hWpos t)) :=
  friedrichsResolvent_isSelfAdjoint _

/-- The shift identity for the perturbation family:
`(P_t + 1)⁻¹ ((x + P x)) = x − t² (P_t + 1)⁻¹ (W x)`. -/
theorem friedrichsResolvent_posSquarePerturb_shift (P : PosSymOp F)
    (W : P.dom →ₗ[ℂ] F) (hWsym : SymmetricOn P.dom W)
    (hWpos : ∀ x : P.dom, 0 ≤ quadForm W x) (t : ℝ) (x : P.dom) :
    friedrichsResolvent (posSquarePerturb P W hWsym hWpos t)
        ((x : F) + P.op x)
      = (x : F) - ((t ^ 2 : ℝ) : ℂ) •
          friedrichsResolvent (posSquarePerturb P W hWsym hWpos t) (W x) := by
  let Q := posSquarePerturb P W hWsym hWpos t
  have hsplit : (x : F) + P.op x
      = ((x : F) + Q.op x) - (((t ^ 2 : ℝ) : ℂ)) • W x := by
    dsimp only [Q, posSquarePerturb]
    simp only [LinearMap.add_apply, LinearMap.smul_apply]
    module
  rw [hsplit, map_sub, map_smul]
  have hshift : friedrichsResolvent Q ((x : F) + Q.op x) = (x : F) :=
    friedrichsResolvent_shift Q x
  simp only [Q] at hshift
  rw [hshift]

/-- Shift-range convergence of the perturbation family: on the core shift range
`(1 + P) x`, the resolvents converge strongly to `x`. -/
theorem tendsto_posSquarePerturb_on_shift_range (P : PosSymOp F)
    (W : P.dom →ₗ[ℂ] F) (hWsym : SymmetricOn P.dom W)
    (hWpos : ∀ x : P.dom, 0 ≤ quadForm W x) (x : P.dom) :
    Tendsto (fun t : ℝ => friedrichsResolvent
        (posSquarePerturb P W hWsym hWpos t) ((x : F) + P.op x))
      (𝓝 0) (𝓝 (x : F)) := by
  have hnorm : ∀ t : ℝ,
      ‖friedrichsResolvent (posSquarePerturb P W hWsym hWpos t) ((x : F) + P.op x)
          - (x : F)‖ ≤ t ^ 2 * ‖W x‖ := by
    intro t
    have hsh := friedrichsResolvent_posSquarePerturb_shift P W hWsym hWpos t x
    have hdiff : friedrichsResolvent (posSquarePerturb P W hWsym hWpos t)
          ((x : F) + P.op x) - (x : F)
        = - (((t ^ 2 : ℝ) : ℂ)) • friedrichsResolvent
            (posSquarePerturb P W hWsym hWpos t) (W x) := by
      rw [hsh]
      module
    rw [hdiff]
    have hnorm_scalar : ‖(-(((t ^ 2 : ℝ) : ℂ)))‖ = t ^ 2 := by
      rw [norm_neg, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (sq_nonneg t)]
    rw [norm_smul, hnorm_scalar]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg t)
    exact norm_friedrichsResolvent_apply_le _ _
  have hbound0 : Tendsto (fun t : ℝ => t ^ 2 * ‖W x‖) (𝓝 0) (𝓝 0) := by
    have hsq : Tendsto (fun t : ℝ => t ^ 2) (𝓝 0) (𝓝 0) := by
      simpa using ((continuous_id (X := ℝ)).pow 2).tendsto (0 : ℝ)
    simpa using hsq.mul_const ‖W x‖
  have hzero : Tendsto (fun t : ℝ => ‖friedrichsResolvent
      (posSquarePerturb P W hWsym hWpos t) ((x : F) + P.op x) - (x : F)‖)
      (𝓝 0) (𝓝 0) :=
    squeeze_zero (fun t => norm_nonneg _) (fun t => hnorm t) hbound0
  rwa [tendsto_iff_norm_sub_tendsto_zero]

/-- Weak convergence of the perturbation resolvents on arbitrary vectors, from
density of the core shift range `range (x ↦ x + P.op x)`. -/
theorem tendsto_inner_posSquarePerturb (P : PosSymOp F)
    (W : P.dom →ₗ[ℂ] F) (hWsym : SymmetricOn P.dom W)
    (hWpos : ∀ x : P.dom, 0 ≤ quadForm W x)
    (hdense : Dense (Set.range fun x : P.dom => (x : F) + P.op x))
    (u w : F) :
    Tendsto (fun t : ℝ => inner ℂ (friedrichsResolvent
        (posSquarePerturb P W hWsym hWpos t) u) w)
      (𝓝 0) (𝓝 (inner ℂ (friedrichsResolvent P u) w)) := by
  let S : ℝ → F →L[ℂ] F := fun t =>
    friedrichsResolvent (posSquarePerturb P W hWsym hWpos t)
  let R : F →L[ℂ] F := friedrichsResolvent P
  -- strong convergence on the shift range, pulled through the inner product
  have hconv_range : ∀ x : P.dom,
      Tendsto (fun t : ℝ => inner ℂ (S t u) ((x : F) + P.op x))
        (𝓝 0) (𝓝 (inner ℂ (R u) ((x : F) + P.op x))) := by
    intro x
    have hself : ∀ t : ℝ, inner ℂ (S t u) ((x : F) + P.op x)
        = inner ℂ u (S t ((x : F) + P.op x)) :=
      fun t =>
        (friedrichsResolvent_posSquarePerturb_isSelfAdjoint P W hWsym hWpos t).isSymmetric u _
    have hshift_t := tendsto_posSquarePerturb_on_shift_range P W hWsym hWpos x
    have hlim : Tendsto (fun t : ℝ => inner ℂ u (S t ((x : F) + P.op x)))
        (𝓝 0) (𝓝 (inner ℂ u (x : F))) :=
      ((innerSL ℂ u).continuous.tendsto (x : F)).comp hshift_t
    have htarget : inner ℂ (R u) ((x : F) + P.op x) = inner ℂ u (x : F) := by
      dsimp only [R]
      calc inner ℂ (friedrichsResolvent P u) ((x : F) + P.op x)
          = inner ℂ u (friedrichsResolvent P ((x : F) + P.op x)) :=
            (friedrichsResolvent_isSelfAdjoint P).isSymmetric u ((x : F) + P.op x)
        _ = inner ℂ u (x : F) := by rw [friedrichsResolvent_shift P x]
    rw [htarget]
    have heq : (fun t : ℝ => inner ℂ (S t u) ((x : F) + P.op x))
        = fun t : ℝ => inner ℂ u (S t ((x : F) + P.op x)) :=
      funext hself
    rw [heq]
    exact hlim
  -- density upgrade to all `w`
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hpos : 0 < ε / (8 * (‖u‖ + 1)) := by positivity
  obtain ⟨w', hw'mem, hw'close⟩ :=
    Metric.mem_closure_iff.mp (hdense w) (ε / (8 * (‖u‖ + 1))) hpos
  obtain ⟨x, rfl⟩ := hw'mem
  have hcentral := hconv_range x
  have hcentral_norm : Tendsto (fun t : ℝ =>
      ‖inner ℂ (S t u) ((x : F) + P.op x) -
        inner ℂ (R u) ((x : F) + P.op x)‖) (𝓝 0) (𝓝 0) := by
    have h0 : Tendsto (fun t : ℝ => inner ℂ (S t u) ((x : F) + P.op x) -
        inner ℂ (R u) ((x : F) + P.op x)) (𝓝 0) (𝓝 0) := by
      simpa using hcentral.sub_const (inner ℂ (R u) ((x : F) + P.op x))
    simpa using h0.norm
  have hbound_all : ∀ t : ℝ,
      ‖inner ℂ (S t u) w - inner ℂ (R u) w‖
        ≤ 2 * ‖u‖ * ‖w - ((x : F) + P.op x)‖ +
          ‖inner ℂ (S t u) ((x : F) + P.op x) -
            inner ℂ (R u) ((x : F) + P.op x)‖ := by
    intro t
    have hsplit : inner ℂ (S t u) w - inner ℂ (R u) w
        = inner ℂ (S t u) (w - ((x : F) + P.op x))
          - inner ℂ (R u) (w - ((x : F) + P.op x))
          + (inner ℂ (S t u) ((x : F) + P.op x)
            - inner ℂ (R u) ((x : F) + P.op x)) := by
      simp only [inner_sub_right]
      abel
    rw [hsplit]
    have h1 : ‖inner ℂ (S t u) (w - ((x : F) + P.op x))‖ ≤ ‖u‖ * ‖w - ((x : F) + P.op x)‖ := by
      calc ‖inner ℂ (S t u) (w - ((x : F) + P.op x))‖
          ≤ ‖S t u‖ * ‖w - ((x : F) + P.op x)‖ := norm_inner_le_norm _ _
        _ ≤ ‖u‖ * ‖w - ((x : F) + P.op x)‖ :=
            mul_le_mul_of_nonneg_right (norm_friedrichsResolvent_apply_le _ u) (norm_nonneg _)
    have h2 : ‖inner ℂ (R u) (w - ((x : F) + P.op x))‖ ≤ ‖u‖ * ‖w - ((x : F) + P.op x)‖ := by
      calc ‖inner ℂ (R u) (w - ((x : F) + P.op x))‖
          ≤ ‖R u‖ * ‖w - ((x : F) + P.op x)‖ := norm_inner_le_norm _ _
        _ ≤ ‖u‖ * ‖w - ((x : F) + P.op x)‖ :=
            mul_le_mul_of_nonneg_right (norm_friedrichsResolvent_apply_le _ u) (norm_nonneg _)
    have htri := norm_add_le
      (inner ℂ (S t u) (w - ((x : F) + P.op x)) -
        inner ℂ (R u) (w - ((x : F) + P.op x)))
      (inner ℂ (S t u) ((x : F) + P.op x) -
        inner ℂ (R u) ((x : F) + P.op x))
    have hsub_le : ‖inner ℂ (S t u) (w - ((x : F) + P.op x)) -
        inner ℂ (R u) (w - ((x : F) + P.op x))‖
        ≤ ‖inner ℂ (S t u) (w - ((x : F) + P.op x))‖ +
          ‖inner ℂ (R u) (w - ((x : F) + P.op x))‖ := norm_sub_le _ _
    nlinarith
  have hw'bound : 2 * ‖u‖ * ‖w - ((x : F) + P.op x)‖ < ε / 2 := by
    have hdist : ‖w - ((x : F) + P.op x)‖ < ε / (8 * (‖u‖ + 1)) := by
      simpa [dist_eq_norm] using hw'close
    have h1 : 2 * ‖u‖ * ‖w - ((x : F) + P.op x)‖
        ≤ 2 * ‖u‖ * (ε / (8 * (‖u‖ + 1))) :=
      mul_le_mul_of_nonneg_left hdist.le (by positivity)
    have h2 : 2 * ‖u‖ * (ε / (8 * (‖u‖ + 1))) ≤ ε / 4 := by
      have hu0 : 0 ≤ ‖u‖ := norm_nonneg u
      have hu1 : 0 < ‖u‖ + 1 := by linarith
      have hfrac : ‖u‖ / (‖u‖ + 1) ≤ 1 := by
        rw [div_le_one hu1]
        linarith
      calc 2 * ‖u‖ * (ε / (8 * (‖u‖ + 1)))
          = (‖u‖ / (‖u‖ + 1)) * (ε / 4) := by
            field_simp [ne_of_gt hu1]
            ring
        _ ≤ 1 * (ε / 4) := mul_le_mul_of_nonneg_right hfrac (by positivity)
        _ = ε / 4 := one_mul _
    have hlt : ε / 4 < ε / 2 := by linarith
    linarith
  filter_upwards [hcentral_norm.eventually (gt_mem_nhds (show (0:ℝ) < ε / 2 by positivity))]
    with t ht
  calc dist (inner ℂ (S t u) w) (inner ℂ (R u) w)
      = ‖inner ℂ (S t u) w - inner ℂ (R u) w‖ := by rw [dist_eq_norm]
    _ ≤ 2 * ‖u‖ * ‖w - ((x : F) + P.op x)‖ +
          ‖inner ℂ (S t u) ((x : F) + P.op x) -
            inner ℂ (R u) ((x : F) + P.op x)‖ := hbound_all t
    _ < ε := by linarith

set_option maxHeartbeats 1000000 in
-- unfolding the resolvent difference is heartbeat-intensive
/-- **Strong resolvent continuity under the positive form perturbation** `P + t² W`:
if the core shift range `range (x ↦ x + P.op x)` is dense, then
`(P + t² W + 1)⁻¹ → (P + 1)⁻¹` strongly as `t → 0`. -/
theorem tendsto_friedrichsResolvent_posSquarePerturb (P : PosSymOp F)
    (W : P.dom →ₗ[ℂ] F) (hWsym : SymmetricOn P.dom W)
    (hWpos : ∀ x : P.dom, 0 ≤ quadForm W x)
    (hdense : Dense (Set.range fun x : P.dom => (x : F) + P.op x))
    (u : F) :
    Tendsto (fun t : ℝ => friedrichsResolvent
        (posSquarePerturb P W hWsym hWpos t) u)
      (𝓝 0) (𝓝 (friedrichsResolvent P u)) := by
  let S : ℝ → F →L[ℂ] F := fun t =>
    friedrichsResolvent (posSquarePerturb P W hWsym hWpos t)
  let R : F →L[ℂ] F := friedrichsResolvent P
  have hweak := tendsto_inner_posSquarePerturb P W hWsym hWpos hdense u u
  have hf : Tendsto (fun t : ℝ => (inner ℂ u (S t u)).re) (𝓝 0)
      (𝓝 (inner ℂ u (R u)).re) := by
    have hre : Tendsto (fun t : ℝ => (inner ℂ (S t u) u).re) (𝓝 0)
        (𝓝 (inner ℂ (R u) u).re) :=
      (Complex.continuous_re.tendsto _).comp hweak
    have hcongr : (fun t : ℝ => (inner ℂ u (S t u)).re)
        = fun t : ℝ => (inner ℂ (S t u) u).re := by
      funext t
      have hsa : IsSelfAdjoint (S t) :=
        friedrichsResolvent_posSquarePerturb_isSelfAdjoint P W hWsym hWpos t
      have hsym : inner ℂ u (S t u) = inner ℂ (S t u) u := by
        simpa using (hsa.isSymmetric u u).symm
      rw [hsym]
    have hcongr2 : (inner ℂ u (R u)).re = (inner ℂ (R u) u).re := by
      have hsa : IsSelfAdjoint R := friedrichsResolvent_isSelfAdjoint P
      have hsym : inner ℂ u (R u) = inner ℂ (R u) u := by
        simpa using (hsa.isSymmetric u u).symm
      rw [hsym]
    rw [hcongr, hcongr2]
    exact hre
  have hbound : ∀ t : ℝ, ‖S t u - R u‖ ^ 2 ≤
      2 * ((inner ℂ u (R u)).re - (inner ℂ u (S t u)).re) := by
    intro t
    let A : F →L[ℂ] F := R - S t
    have hAsa : IsSelfAdjoint A := by
      rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
      intro x y
      simp only [A, ContinuousLinearMap.sub_apply, ContinuousLinearMap.coe_coe, inner_sub_left,
        inner_sub_right]
      have h1 : inner ℂ (R x) y = inner ℂ x (R y) := by
        simpa using (friedrichsResolvent_isSelfAdjoint P).isSymmetric x y
      have h2 : inner ℂ (S t x) y = inner ℂ x (S t y) := by
        simpa using
          (friedrichsResolvent_posSquarePerturb_isSelfAdjoint P W hWsym hWpos t).isSymmetric x y
      rw [h1, h2]
    have hApos : ∀ x : F, 0 ≤ (inner ℂ x (A x)).re := by
      intro x
      have hcmp := re_inner_posSquarePerturb_le P W hWsym hWpos t x
      have hinner : inner ℂ x (A x)
          = inner ℂ x (R x) - inner ℂ x (S t x) := by
        simp only [A, ContinuousLinearMap.sub_apply, inner_sub_right]
      rw [hinner, Complex.sub_re]
      linarith
    have hnormA : ‖A‖ ≤ 2 := by
      calc ‖A‖ = ‖R - S t‖ := rfl
        _ ≤ ‖R‖ + ‖S t‖ := norm_sub_le _ _
        _ ≤ 1 + 1 := add_le_add (norm_friedrichsResolvent_le_one P)
            (norm_friedrichsResolvent_le_one _)
        _ = 2 := by norm_num
    have hnorm_sq := norm_sq_le_opNorm_mul_re_inner_of_pos A hAsa hApos u
    have hnorm_sq' := mul_le_mul_of_nonneg_right hnormA
      (show 0 ≤ (inner ℂ u (A u)).re from hApos u)
    have hAval : ‖A u‖ = ‖S t u - R u‖ := by
      simp only [A, ContinuousLinearMap.sub_apply]
      rw [norm_sub_rev]
    have hAinner : (inner ℂ u (A u)).re =
        (inner ℂ u (R u)).re - (inner ℂ u (S t u)).re := by
      simp only [A, ContinuousLinearMap.sub_apply, inner_sub_right, Complex.sub_re]
    calc ‖S t u - R u‖ ^ 2 = ‖A u‖ ^ 2 := by rw [hAval]
      _ ≤ ‖A‖ * (inner ℂ u (A u)).re := hnorm_sq
      _ ≤ 2 * (inner ℂ u (A u)).re := hnorm_sq'
      _ = 2 * ((inner ℂ u (R u)).re - (inner ℂ u (S t u)).re) := by rw [hAinner]
  have hsq_tend : Tendsto (fun t : ℝ => ‖S t u - R u‖ ^ 2) (𝓝 0) (𝓝 0) := by
    have hrhs : Tendsto (fun t : ℝ =>
        2 * ((inner ℂ u (R u)).re - (inner ℂ u (S t u)).re)) (𝓝 0) (𝓝 0) := by
      have hsub : Tendsto
          (fun t : ℝ => (inner ℂ u (R u)).re - (inner ℂ u (S t u)).re)
          (𝓝 0) (𝓝 ((inner ℂ u (R u)).re - (inner ℂ u (R u)).re)) :=
        tendsto_const_nhds.sub hf
      have := hsub.const_mul 2
      simpa using this
    exact squeeze_zero (fun t => sq_nonneg _) (fun t => hbound t) hrhs
  have hnorm_tend : Tendsto (fun t : ℝ => ‖S t u - R u‖) (𝓝 0) (𝓝 0) := by
    have hcomp := (Real.continuous_sqrt.tendsto 0).comp hsq_tend
    have hsqrt : (fun t : ℝ => Real.sqrt (‖S t u - R u‖ ^ 2))
        = fun t : ℝ => ‖S t u - R u‖ := by
      funext t
      exact Real.sqrt_sq (norm_nonneg _)
    simpa [Function.comp_def, hsqrt] using hcomp
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact hnorm_tend

set_option maxHeartbeats 1000000 in
/-- Strong convergence on the core shift range for a family of positive form
perturbations `W a` that tends to zero pointwise on the core. -/
theorem tendsto_posPerturb_on_shift_range {α : Type*} {l : Filter α}
    (P : PosSymOp F) (W : α → P.dom →ₗ[ℂ] F)
    (hWsym : ∀ a, SymmetricOn P.dom (W a))
    (hWpos : ∀ a, ∀ x : P.dom, 0 ≤ quadForm (W a) x)
    (hWzero : ∀ x : P.dom, Tendsto (fun a => W a x) l (𝓝 0))
    (x : P.dom) :
    Tendsto (fun a => friedrichsResolvent
        (posSquarePerturb P (W a) (hWsym a) (hWpos a) 1)
        ((x : F) + P.op x)) l (𝓝 (x : F)) := by
  have hnorm : ∀ a,
      ‖friedrichsResolvent (posSquarePerturb P (W a) (hWsym a) (hWpos a) 1)
          ((x : F) + P.op x) - (x : F)‖ ≤ ‖W a x‖ := by
    intro a
    have hsh := friedrichsResolvent_posSquarePerturb_shift P (W a) (hWsym a)
      (hWpos a) 1 x
    have hdiff : friedrichsResolvent (posSquarePerturb P (W a) (hWsym a) (hWpos a) 1)
          ((x : F) + P.op x) - (x : F)
        = - friedrichsResolvent (posSquarePerturb P (W a) (hWsym a) (hWpos a) 1)
            (W a x) := by
      rw [hsh]
      norm_num
    rw [hdiff, norm_neg]
    exact norm_friedrichsResolvent_apply_le _ _
  have hzero : Tendsto (fun a => ‖W a x‖) l (𝓝 0) := by
    simpa using (hWzero x).norm
  have hlim : Tendsto (fun a => friedrichsResolvent
      (posSquarePerturb P (W a) (hWsym a) (hWpos a) 1)
      ((x : F) + P.op x) - (x : F)) l (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    exact squeeze_zero (fun a => norm_nonneg _) (fun a => hnorm a) hzero
  have hconst : Tendsto (fun _ : α => (x : F)) l (𝓝 (x : F)) := tendsto_const_nhds
  simpa using hlim.add hconst

set_option maxHeartbeats 1000000 in
/-- Weak convergence of the perturbation resolvents on arbitrary vectors for a
family of positive form perturbations tending pointwise to zero on the core. -/
theorem tendsto_inner_posPerturb {α : Type*} {l : Filter α}
    (P : PosSymOp F) (W : α → P.dom →ₗ[ℂ] F)
    (hWsym : ∀ a, SymmetricOn P.dom (W a))
    (hWpos : ∀ a, ∀ x : P.dom, 0 ≤ quadForm (W a) x)
    (hWzero : ∀ x : P.dom, Tendsto (fun a => W a x) l (𝓝 0))
    (hdense : Dense (Set.range fun x : P.dom => (x : F) + P.op x))
    (u w : F) :
    Tendsto (fun a => inner ℂ (friedrichsResolvent
        (posSquarePerturb P (W a) (hWsym a) (hWpos a) 1) u) w)
      l (𝓝 (inner ℂ (friedrichsResolvent P u) w)) := by
  let S : α → F →L[ℂ] F := fun a =>
    friedrichsResolvent (posSquarePerturb P (W a) (hWsym a) (hWpos a) 1)
  let R : F →L[ℂ] F := friedrichsResolvent P
  have hconv_range : ∀ x : P.dom,
      Tendsto (fun a => inner ℂ (S a u) ((x : F) + P.op x))
        l (𝓝 (inner ℂ (R u) ((x : F) + P.op x))) := by
    intro x
    have hself : ∀ a, inner ℂ (S a u) ((x : F) + P.op x)
        = inner ℂ u (S a ((x : F) + P.op x)) :=
      fun a =>
        (friedrichsResolvent_posSquarePerturb_isSelfAdjoint P (W a) (hWsym a)
          (hWpos a) 1).isSymmetric u _
    have hshift_t := tendsto_posPerturb_on_shift_range P W hWsym hWpos hWzero x
    have hlim : Tendsto (fun a => inner ℂ u (S a ((x : F) + P.op x)))
        l (𝓝 (inner ℂ u (x : F))) :=
      ((innerSL ℂ u).continuous.tendsto (x : F)).comp hshift_t
    have htarget : inner ℂ (R u) ((x : F) + P.op x) = inner ℂ u (x : F) := by
      dsimp only [R]
      calc inner ℂ (friedrichsResolvent P u) ((x : F) + P.op x)
          = inner ℂ u (friedrichsResolvent P ((x : F) + P.op x)) :=
            (friedrichsResolvent_isSelfAdjoint P).isSymmetric u ((x : F) + P.op x)
        _ = inner ℂ u (x : F) := by rw [friedrichsResolvent_shift P x]
    rw [htarget]
    have heq : (fun a => inner ℂ (S a u) ((x : F) + P.op x))
        = fun a => inner ℂ u (S a ((x : F) + P.op x)) :=
      funext hself
    rw [heq]
    exact hlim
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hpos : 0 < ε / (8 * (‖u‖ + 1)) := by positivity
  obtain ⟨w', hw'mem, hw'close⟩ :=
    Metric.mem_closure_iff.mp (hdense w) (ε / (8 * (‖u‖ + 1))) hpos
  obtain ⟨x, rfl⟩ := hw'mem
  have hcentral := hconv_range x
  have hcentral_norm : Tendsto (fun a =>
      ‖inner ℂ (S a u) ((x : F) + P.op x) -
        inner ℂ (R u) ((x : F) + P.op x)‖) l (𝓝 0) := by
    have h0 : Tendsto (fun a => inner ℂ (S a u) ((x : F) + P.op x) -
        inner ℂ (R u) ((x : F) + P.op x)) l (𝓝 0) := by
      simpa using hcentral.sub_const (inner ℂ (R u) ((x : F) + P.op x))
    simpa using h0.norm
  have hbound_all : ∀ a,
      ‖inner ℂ (S a u) w - inner ℂ (R u) w‖
        ≤ 2 * ‖u‖ * ‖w - ((x : F) + P.op x)‖ +
          ‖inner ℂ (S a u) ((x : F) + P.op x) -
            inner ℂ (R u) ((x : F) + P.op x)‖ := by
    intro a
    have hsplit : inner ℂ (S a u) w - inner ℂ (R u) w
        = inner ℂ (S a u) (w - ((x : F) + P.op x))
          - inner ℂ (R u) (w - ((x : F) + P.op x))
          + (inner ℂ (S a u) ((x : F) + P.op x)
            - inner ℂ (R u) ((x : F) + P.op x)) := by
      simp only [inner_sub_right]
      abel
    rw [hsplit]
    have h1 : ‖inner ℂ (S a u) (w - ((x : F) + P.op x))‖ ≤
        ‖u‖ * ‖w - ((x : F) + P.op x)‖ := by
      calc ‖inner ℂ (S a u) (w - ((x : F) + P.op x))‖
          ≤ ‖S a u‖ * ‖w - ((x : F) + P.op x)‖ := norm_inner_le_norm _ _
        _ ≤ ‖u‖ * ‖w - ((x : F) + P.op x)‖ :=
            mul_le_mul_of_nonneg_right (norm_friedrichsResolvent_apply_le _ u)
              (norm_nonneg _)
    have h2 : ‖inner ℂ (R u) (w - ((x : F) + P.op x))‖ ≤
        ‖u‖ * ‖w - ((x : F) + P.op x)‖ := by
      calc ‖inner ℂ (R u) (w - ((x : F) + P.op x))‖
          ≤ ‖R u‖ * ‖w - ((x : F) + P.op x)‖ := norm_inner_le_norm _ _
        _ ≤ ‖u‖ * ‖w - ((x : F) + P.op x)‖ :=
            mul_le_mul_of_nonneg_right (norm_friedrichsResolvent_apply_le _ u)
              (norm_nonneg _)
    have htri := norm_add_le
      (inner ℂ (S a u) (w - ((x : F) + P.op x)) -
        inner ℂ (R u) (w - ((x : F) + P.op x)))
      (inner ℂ (S a u) ((x : F) + P.op x) -
        inner ℂ (R u) ((x : F) + P.op x))
    have hsub_le : ‖inner ℂ (S a u) (w - ((x : F) + P.op x)) -
        inner ℂ (R u) (w - ((x : F) + P.op x))‖
        ≤ ‖inner ℂ (S a u) (w - ((x : F) + P.op x))‖ +
          ‖inner ℂ (R u) (w - ((x : F) + P.op x))‖ := norm_sub_le _ _
    nlinarith
  have hw'bound : 2 * ‖u‖ * ‖w - ((x : F) + P.op x)‖ < ε / 2 := by
    have hdist : ‖w - ((x : F) + P.op x)‖ < ε / (8 * (‖u‖ + 1)) := by
      simpa [dist_eq_norm] using hw'close
    have h1 : 2 * ‖u‖ * ‖w - ((x : F) + P.op x)‖
        ≤ 2 * ‖u‖ * (ε / (8 * (‖u‖ + 1))) :=
      mul_le_mul_of_nonneg_left hdist.le (by positivity)
    have h2 : 2 * ‖u‖ * (ε / (8 * (‖u‖ + 1))) ≤ ε / 4 := by
      have hu0 : 0 ≤ ‖u‖ := norm_nonneg u
      have hu1 : 0 < ‖u‖ + 1 := by linarith
      have hfrac : ‖u‖ / (‖u‖ + 1) ≤ 1 := by
        rw [div_le_one hu1]
        linarith
      calc 2 * ‖u‖ * (ε / (8 * (‖u‖ + 1)))
          = (‖u‖ / (‖u‖ + 1)) * (ε / 4) := by
            field_simp [ne_of_gt hu1]
            ring
        _ ≤ 1 * (ε / 4) := mul_le_mul_of_nonneg_right hfrac (by positivity)
        _ = ε / 4 := one_mul _
    have hlt : ε / 4 < ε / 2 := by linarith
    linarith
  filter_upwards [hcentral_norm.eventually
      (gt_mem_nhds (show (0 : ℝ) < ε / 2 by positivity))] with a ha
  calc dist (inner ℂ (S a u) w) (inner ℂ (R u) w)
      = ‖inner ℂ (S a u) w - inner ℂ (R u) w‖ := by rw [dist_eq_norm]
    _ ≤ 2 * ‖u‖ * ‖w - ((x : F) + P.op x)‖ +
          ‖inner ℂ (S a u) ((x : F) + P.op x) -
            inner ℂ (R u) ((x : F) + P.op x)‖ := hbound_all a
    _ < ε := by linarith

set_option maxHeartbeats 1000000 in
/-- **Strong resolvent continuity for a family of positive form perturbations**
`W a` tending pointwise to zero on the core. -/
theorem tendsto_friedrichsResolvent_posPerturb {α : Type*} {l : Filter α}
    (P : PosSymOp F) (W : α → P.dom →ₗ[ℂ] F)
    (hWsym : ∀ a, SymmetricOn P.dom (W a))
    (hWpos : ∀ a, ∀ x : P.dom, 0 ≤ quadForm (W a) x)
    (hWzero : ∀ x : P.dom, Tendsto (fun a => W a x) l (𝓝 0))
    (hdense : Dense (Set.range fun x : P.dom => (x : F) + P.op x))
    (u : F) :
    Tendsto (fun a => friedrichsResolvent
        (posSquarePerturb P (W a) (hWsym a) (hWpos a) 1) u)
      l (𝓝 (friedrichsResolvent P u)) := by
  let S : α → F →L[ℂ] F := fun a =>
    friedrichsResolvent (posSquarePerturb P (W a) (hWsym a) (hWpos a) 1)
  let R : F →L[ℂ] F := friedrichsResolvent P
  have hweak := tendsto_inner_posPerturb P W hWsym hWpos hWzero hdense u u
  have hf : Tendsto (fun a => (inner ℂ u (S a u)).re) l
      (𝓝 (inner ℂ u (R u)).re) := by
    have hre : Tendsto (fun a => (inner ℂ (S a u) u).re) l
        (𝓝 (inner ℂ (R u) u).re) :=
      (Complex.continuous_re.tendsto _).comp hweak
    have hcongr : (fun a => (inner ℂ u (S a u)).re)
        = fun a => (inner ℂ (S a u) u).re := by
      funext a
      have hsa : IsSelfAdjoint (S a) :=
        friedrichsResolvent_posSquarePerturb_isSelfAdjoint P (W a) (hWsym a)
          (hWpos a) 1
      have hsym : inner ℂ u (S a u) = inner ℂ (S a u) u := by
        simpa using (hsa.isSymmetric u u).symm
      rw [hsym]
    have hcongr2 : (inner ℂ u (R u)).re = (inner ℂ (R u) u).re := by
      have hsa : IsSelfAdjoint R := friedrichsResolvent_isSelfAdjoint P
      have hsym : inner ℂ u (R u) = inner ℂ (R u) u := by
        simpa using (hsa.isSymmetric u u).symm
      rw [hsym]
    rw [hcongr, hcongr2]
    exact hre
  have hbound : ∀ a, ‖S a u - R u‖ ^ 2 ≤
      2 * ((inner ℂ u (R u)).re - (inner ℂ u (S a u)).re) := by
    intro a
    let A : F →L[ℂ] F := R - S a
    have hAsa : IsSelfAdjoint A := by
      rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
      intro x y
      simp only [A, ContinuousLinearMap.sub_apply, ContinuousLinearMap.coe_coe,
        inner_sub_left, inner_sub_right]
      have h1 : inner ℂ (R x) y = inner ℂ x (R y) := by
        simpa using (friedrichsResolvent_isSelfAdjoint P).isSymmetric x y
      have h2 : inner ℂ (S a x) y = inner ℂ x (S a y) := by
        simpa using
          (friedrichsResolvent_posSquarePerturb_isSelfAdjoint P (W a) (hWsym a)
            (hWpos a) 1).isSymmetric x y
      rw [h1, h2]
    have hApos : ∀ x : F, 0 ≤ (inner ℂ x (A x)).re := by
      intro x
      have hcmp := re_inner_posSquarePerturb_le P (W a) (hWsym a) (hWpos a) 1 x
      have hinner : inner ℂ x (A x)
          = inner ℂ x (R x) - inner ℂ x (S a x) := by
        simp only [A, ContinuousLinearMap.sub_apply, inner_sub_right]
      rw [hinner, Complex.sub_re]
      linarith
    have hnormA : ‖A‖ ≤ 2 := by
      calc ‖A‖ = ‖R - S a‖ := rfl
        _ ≤ ‖R‖ + ‖S a‖ := norm_sub_le _ _
        _ ≤ 1 + 1 := add_le_add (norm_friedrichsResolvent_le_one P)
            (norm_friedrichsResolvent_le_one _)
        _ = 2 := by norm_num
    have hnorm_sq := norm_sq_le_opNorm_mul_re_inner_of_pos A hAsa hApos u
    have hnorm_sq' := mul_le_mul_of_nonneg_right hnormA
      (show 0 ≤ (inner ℂ u (A u)).re from hApos u)
    have hAval : ‖A u‖ = ‖S a u - R u‖ := by
      simp only [A, ContinuousLinearMap.sub_apply]
      rw [norm_sub_rev]
    have hAinner : (inner ℂ u (A u)).re =
        (inner ℂ u (R u)).re - (inner ℂ u (S a u)).re := by
      simp only [A, ContinuousLinearMap.sub_apply, inner_sub_right, Complex.sub_re]
    calc ‖S a u - R u‖ ^ 2 = ‖A u‖ ^ 2 := by rw [hAval]
      _ ≤ ‖A‖ * (inner ℂ u (A u)).re := hnorm_sq
      _ ≤ 2 * (inner ℂ u (A u)).re := hnorm_sq'
      _ = 2 * ((inner ℂ u (R u)).re - (inner ℂ u (S a u)).re) := by rw [hAinner]
  have hsq_tend : Tendsto (fun a => ‖S a u - R u‖ ^ 2) l (𝓝 0) := by
    have hrhs : Tendsto (fun a =>
        2 * ((inner ℂ u (R u)).re - (inner ℂ u (S a u)).re)) l (𝓝 0) := by
      have hsub : Tendsto
          (fun a => (inner ℂ u (R u)).re - (inner ℂ u (S a u)).re) l
          (𝓝 ((inner ℂ u (R u)).re - (inner ℂ u (R u)).re)) :=
        tendsto_const_nhds.sub hf
      have := hsub.const_mul 2
      simpa using this
    exact squeeze_zero (fun a => sq_nonneg _) (fun a => hbound a) hrhs
  have hnorm_tend : Tendsto (fun a => ‖S a u - R u‖) l (𝓝 0) := by
    have hcomp := (Real.continuous_sqrt.tendsto 0).comp hsq_tend
    have hsqrt : (fun a => Real.sqrt (‖S a u - R u‖ ^ 2))
        = fun a => ‖S a u - R u‖ := by
      funext a
      exact Real.sqrt_sq (norm_nonneg _)
    simpa [Function.comp_def, hsqrt] using hcomp
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact hnorm_tend
/-- **Form monotonicity for two positive form perturbations of the same core operator.**
If `t₁² W₁ ≤ t₂² W₂` as quadratic forms on the core, then the Friedrichs resolvent of
`P + t₂² W₂` has numerical-range value at most that of `P + t₁² W₁`. -/
theorem re_inner_posSquarePerturb_mono (P : PosSymOp F)
    (W₁ W₂ : P.dom →ₗ[ℂ] F)
    (hW₁sym : SymmetricOn P.dom W₁) (hW₁pos : ∀ x : P.dom, 0 ≤ quadForm W₁ x)
    (hW₂sym : SymmetricOn P.dom W₂) (hW₂pos : ∀ x : P.dom, 0 ≤ quadForm W₂ x)
    (t₁ t₂ : ℝ)
    (hle : ∀ x : P.dom,
      t₁ ^ 2 * quadForm W₁ x ≤ t₂ ^ 2 * quadForm W₂ x) (u : F) :
    (inner ℂ u (friedrichsResolvent
        (posSquarePerturb P W₂ hW₂sym hW₂pos t₂) u)).re ≤
      (inner ℂ u (friedrichsResolvent
        (posSquarePerturb P W₁ hW₁sym hW₁pos t₁) u)).re := by
  let Q₁ := posSquarePerturb P W₁ hW₁sym hW₁pos t₁
  let Q₂ := posSquarePerturb P W₂ hW₂sym hW₂pos t₂
  have hcore : ∀ x : P.dom,
      2 * (inner ℂ u (x : F)).re - ‖(x : F)‖ ^ 2 - quadForm Q₂.op x ≤
        (inner ℂ u (friedrichsResolvent Q₁ u)).re := by
    intro x
    have h12 : quadForm Q₁.op x ≤ quadForm Q₂.op x := by
      rw [posSquarePerturb_quadForm P W₁ hW₁sym hW₁pos t₁ x,
        posSquarePerturb_quadForm P W₂ hW₂sym hW₂pos t₂ x]
      linarith [hle x]
    have h1 := form_expr_le_resolvent_inner Q₁ u x
    linarith
  let y : FormSpace Q₂ := formRiesz Q₂ u
  have hy_norm : ‖y‖ ^ 2 = (inner ℂ u (friedrichsResolvent Q₂ u)).re := by
    have h := inner_friedrichsResolvent Q₂ u u
    have hre := congrArg Complex.re h
    dsimp only [y]
    rw [hre]
    exact (re_inner_self (formRiesz Q₂ u)).symm
  have hbound : (inner ℂ u (friedrichsResolvent Q₂ u)).re ≤
      (inner ℂ u (friedrichsResolvent Q₁ u)).re := by
    refine le_of_forall_pos_le_add' fun eps heps => ?_
    have hdense : DenseRange
        (UniformSpace.Completion.toComplL (𝕜 := ℂ) (E := FormDom Q₂)) :=
      FormDom.denseRange_toComplL Q₂
    have hmem : (y : FormSpace Q₂) ∈ closure (Set.range
        (UniformSpace.Completion.toComplL (𝕜 := ℂ) (E := FormDom Q₂))) :=
      hdense y
    obtain ⟨z, ⟨xQ, rfl⟩, hdist⟩ :=
      Metric.mem_closure_iff.mp hmem (Real.sqrt eps) (Real.sqrt_pos.mpr heps)
    let x : P.dom := xQ
    let xF : FormSpace Q₂ := (xQ : FormSpace Q₂)
    have hx_amb : (x : F) = toAmbient xQ := rfl
    have hdist' : ‖y - xF‖ < Real.sqrt eps := by
      simpa [dist_eq_norm] using hdist
    have hsq_lt : ‖y - xF‖ ^ 2 < eps := by
      have h1 : ‖y - xF‖ ^ 2 < (Real.sqrt eps) ^ 2 := by
        exact sq_lt_sq.mpr (by
          rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (Real.sqrt_nonneg _)]
          exact hdist')
      rwa [Real.sq_sqrt (le_of_lt heps)] at h1
    have hx_norm : ‖xF‖ ^ 2 = ‖(x : F)‖ ^ 2 + quadForm Q₂.op x := by
      have h := FormDom.norm_sq_eq (P := Q₂) xQ
      have hnorm : ‖xF‖ = ‖xQ‖ := by simp [xF]
      have hamb : toAmbient xQ = (x : F) := hx_amb.symm
      rw [hnorm, h, hamb]
      rfl
    have hx_inner : inner ℂ y xF = inner ℂ u (x : F) := by
      have h := formRiesz_spec Q₂ u xF
      have hx_ext : formExt Q₂ xF = (x : F) := by
        simpa only [xF, formExt_coe] using hx_amb.symm
      rw [hx_ext] at h
      exact h
    have hexpr : 2 * (inner ℂ u (x : F)).re - ‖(x : F)‖ ^ 2 - quadForm Q₂.op x
        = ‖y‖ ^ 2 - ‖y - xF‖ ^ 2 := by
      have hsub := norm_sub_sq_eq_complex y xF
      have hre_inner : (inner ℂ y xF).re = (inner ℂ u (x : F)).re := by
        rw [hx_inner]
      rw [hsub, hx_norm, ← hre_inner]
      ring
    have hx_le := hcore x
    have hy_ge : ‖y‖ ^ 2 - ‖y - xF‖ ^ 2 ≤
        (inner ℂ u (friedrichsResolvent Q₁ u)).re := by
      rw [← hexpr]
      exact hx_le
    have hlt : ‖y‖ ^ 2 < (inner ℂ u (friedrichsResolvent Q₁ u)).re + eps := by
      linarith
    rw [← hy_norm]
    exact le_of_lt hlt
  exact hbound

/-- **Resolvent-difference square bound between two positive form perturbations.**  If
`t₁² W₁ ≤ t₂² W₂`, the square norm of the difference of the two Friedrichs resolvents
is bounded by twice the gap of their numerical-range values. -/
theorem norm_sub_posSquarePerturb_sq_le (P : PosSymOp F)
    (W₁ W₂ : P.dom →ₗ[ℂ] F)
    (hW₁sym : SymmetricOn P.dom W₁) (hW₁pos : ∀ x : P.dom, 0 ≤ quadForm W₁ x)
    (hW₂sym : SymmetricOn P.dom W₂) (hW₂pos : ∀ x : P.dom, 0 ≤ quadForm W₂ x)
    (t₁ t₂ : ℝ)
    (hle : ∀ x : P.dom,
      t₁ ^ 2 * quadForm W₁ x ≤ t₂ ^ 2 * quadForm W₂ x) (u : F) :
    ‖friedrichsResolvent (posSquarePerturb P W₂ hW₂sym hW₂pos t₂) u -
        friedrichsResolvent (posSquarePerturb P W₁ hW₁sym hW₁pos t₁) u‖ ^ 2 ≤
      2 * ((inner ℂ u (friedrichsResolvent
          (posSquarePerturb P W₁ hW₁sym hW₁pos t₁) u)).re -
        (inner ℂ u (friedrichsResolvent
          (posSquarePerturb P W₂ hW₂sym hW₂pos t₂) u)).re) := by
  let Q₁ := posSquarePerturb P W₁ hW₁sym hW₁pos t₁
  let Q₂ := posSquarePerturb P W₂ hW₂sym hW₂pos t₂
  let R₁ := friedrichsResolvent Q₁
  let R₂ := friedrichsResolvent Q₂
  let A : F →L[ℂ] F := R₁ - R₂
  have hAsa : IsSelfAdjoint A := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
    intro x y
    simp only [A, ContinuousLinearMap.sub_apply, ContinuousLinearMap.coe_coe, inner_sub_left,
      inner_sub_right]
    have h1 : inner ℂ (R₁ x) y = inner ℂ x (R₁ y) := by
      simpa using (friedrichsResolvent_isSelfAdjoint Q₁).isSymmetric x y
    have h2 : inner ℂ (R₂ x) y = inner ℂ x (R₂ y) := by
      simpa using (friedrichsResolvent_isSelfAdjoint Q₂).isSymmetric x y
    rw [h1, h2]
  have hApos : ∀ x : F, 0 ≤ (inner ℂ x (A x)).re := by
    intro x
    have hcmp := re_inner_posSquarePerturb_mono P W₁ W₂ hW₁sym hW₁pos hW₂sym hW₂pos
      t₁ t₂ hle x
    have hinner : inner ℂ x (A x)
        = inner ℂ x (R₁ x) - inner ℂ x (R₂ x) := by
      simp only [A, ContinuousLinearMap.sub_apply, inner_sub_right]
    rw [hinner, Complex.sub_re]
    exact sub_nonneg.mpr hcmp
  have hnormA : ‖A‖ ≤ 2 := by
    calc ‖A‖ = ‖R₁ - R₂‖ := rfl
      _ ≤ ‖R₁‖ + ‖R₂‖ := norm_sub_le _ _
      _ ≤ 1 + 1 := add_le_add (norm_friedrichsResolvent_le_one Q₁)
          (norm_friedrichsResolvent_le_one Q₂)
      _ = 2 := by norm_num
  have hnorm_sq := norm_sq_le_opNorm_mul_re_inner_of_pos A hAsa hApos u
  have hnorm_sq' := mul_le_mul_of_nonneg_right hnormA
    (show 0 ≤ (inner ℂ u (A u)).re from hApos u)
  have hAval : ‖A u‖ = ‖R₂ u - R₁ u‖ := by
    simp only [A, ContinuousLinearMap.sub_apply]
    rw [norm_sub_rev]
  have hAinner : (inner ℂ u (A u)).re =
      (inner ℂ u (R₁ u)).re - (inner ℂ u (R₂ u)).re := by
    simp only [A, ContinuousLinearMap.sub_apply, inner_sub_right, Complex.sub_re]
  calc ‖R₂ u - R₁ u‖ ^ 2 = ‖A u‖ ^ 2 := by rw [hAval]
    _ ≤ ‖A‖ * (inner ℂ u (A u)).re := hnorm_sq
    _ ≤ 2 * (inner ℂ u (A u)).re := hnorm_sq'
    _ = 2 * ((inner ℂ u (R₁ u)).re - (inner ℂ u (R₂ u)).re) := by rw [hAinner]

/-- **Strong resolvent continuity under a dominated family of positive perturbations.**
If `0 ≤ W_i ≤ c_i W_star` on the core with `c_i → 0`, and the core shift range of `P`
is dense, then `(P + W_i + 1)⁻¹ → (P + 1)⁻¹` strongly. -/
theorem tendsto_friedrichsResolvent_of_dominated_posSquarePerturb
    {ι : Type*} {l : Filter ι} (P : PosSymOp F)
    (Wstar : P.dom →ₗ[ℂ] F)
    (hWstarsym : SymmetricOn P.dom Wstar)
    (hWstarpos : ∀ x : P.dom, 0 ≤ quadForm Wstar x)
    (hdense : Dense (Set.range fun x : P.dom => (x : F) + P.op x))
    (W : ι → P.dom →ₗ[ℂ] F)
    (hWsym : ∀ i, SymmetricOn P.dom (W i))
    (hWpos : ∀ i, ∀ x : P.dom, 0 ≤ quadForm (W i) x)
    (c : ι → ℝ) (hc_nonneg : ∀ i, 0 ≤ c i)
    (hle : ∀ i, ∀ x : P.dom, quadForm (W i) x ≤ c i * quadForm Wstar x)
    (hc : Tendsto c l (𝓝 0)) (u : F) :
    Tendsto (fun i => friedrichsResolvent
        (posSquarePerturb P (W i) (hWsym i) (hWpos i) 1) u) l
      (𝓝 (friedrichsResolvent P u)) := by
  let S : ι → F →L[ℂ] F := fun i =>
    friedrichsResolvent (posSquarePerturb P (W i) (hWsym i) (hWpos i) 1)
  let T : ℝ → F →L[ℂ] F := fun t =>
    friedrichsResolvent (posSquarePerturb P Wstar hWstarsym hWstarpos t)
  let R : F →L[ℂ] F := friedrichsResolvent P
  have hzeroSym : SymmetricOn P.dom (0 : P.dom →ₗ[ℂ] F) := by
    intro x y; simp
  have hzeroPos : ∀ x : P.dom, 0 ≤ quadForm (0 : P.dom →ₗ[ℂ] F) x := by
    intro x; simp [quadForm]
  have hzeroeq : posSquarePerturb P (0 : P.dom →ₗ[ℂ] F) hzeroSym hzeroPos 1 = P := by
    cases P with
    | mk dom op sym pos => simp [posSquarePerturb]
  have hsqrt : Tendsto (fun i => Real.sqrt (c i)) l (𝓝 0) := by
    have h0 : Real.sqrt 0 = 0 := Real.sqrt_zero
    simpa [h0] using (Real.continuous_sqrt.tendsto 0).comp hc
  have hT : Tendsto (fun i => T (Real.sqrt (c i)) u) l (𝓝 (R u)) :=
    (tendsto_friedrichsResolvent_posSquarePerturb P Wstar hWstarsym hWstarpos
      hdense u).comp hsqrt
  have hReT : Tendsto (fun i => (inner ℂ u (T (Real.sqrt (c i)) u)).re) l
      (𝓝 (inner ℂ u (R u)).re) :=
    (Complex.continuous_re.tendsto _).comp
      ((innerSL ℂ u).continuous.tendsto _ |>.comp hT)
  have hupper : ∀ i, (inner ℂ u (S i u)).re ≤ (inner ℂ u (R u)).re := by
    intro i
    have hmono := re_inner_posSquarePerturb_mono P (0 : P.dom →ₗ[ℂ] F) (W i)
      hzeroSym hzeroPos (hWsym i) (hWpos i) 1 1 ?_ u
    · have hEq : friedrichsResolvent
          (posSquarePerturb P (0 : P.dom →ₗ[ℂ] F) hzeroSym hzeroPos 1) = R := by
        simp only [R, hzeroeq]
      simpa only [hEq] using hmono
    · intro x
      have h0 : quadForm (0 : P.dom →ₗ[ℂ] F) x = 0 := by simp [quadForm]
      rw [h0]
      nlinarith [hWpos i x]
  have hlower : ∀ i, (inner ℂ u (T (Real.sqrt (c i)) u)).re ≤
      (inner ℂ u (S i u)).re := by
    intro i
    have hmono := re_inner_posSquarePerturb_mono P (W i) Wstar
      (hWsym i) (hWpos i) hWstarsym hWstarpos 1 (Real.sqrt (c i)) ?_ u
    · simpa only [S, T] using hmono
    · intro x
      rw [one_pow, Real.sq_sqrt (hc_nonneg i)]
      simpa using hle i x
  have hbound1 : ∀ i, ‖S i u - R u‖ ^ 2 ≤
      2 * ((inner ℂ u (R u)).re - (inner ℂ u (S i u)).re) := by
    intro i
    have hb := norm_sub_posSquarePerturb_sq_le P (0 : P.dom →ₗ[ℂ] F) (W i)
      hzeroSym hzeroPos (hWsym i) (hWpos i) 1 1 ?_ u
    · have hEq : friedrichsResolvent
          (posSquarePerturb P (0 : P.dom →ₗ[ℂ] F) hzeroSym hzeroPos 1) = R := by
        simp only [R, hzeroeq]
      simpa only [S, hEq] using hb
    · intro x
      have h0 : quadForm (0 : P.dom →ₗ[ℂ] F) x = 0 := by simp [quadForm]
      rw [h0]
      nlinarith [hWpos i x]
  have hbound : ∀ i, ‖S i u - R u‖ ^ 2 ≤
      2 * ((inner ℂ u (R u)).re - (inner ℂ u (T (Real.sqrt (c i)) u)).re) := by
    intro i
    have h1 := hbound1 i
    have h2 := hlower i
    linarith
  have hrhs : Tendsto (fun i =>
      2 * ((inner ℂ u (R u)).re - (inner ℂ u (T (Real.sqrt (c i)) u)).re)) l (𝓝 0) := by
    have hconst : Tendsto (fun _ : ι => (inner ℂ u (R u)).re) l
        (𝓝 (inner ℂ u (R u)).re) := tendsto_const_nhds
    have hsub := hconst.sub hReT
    simpa using hsub.const_mul 2
  have hsq : Tendsto (fun i => ‖S i u - R u‖ ^ 2) l (𝓝 0) :=
    squeeze_zero (fun i => sq_nonneg _) (fun i => hbound i) hrhs
  have hnorm : Tendsto (fun i => ‖S i u - R u‖) l (𝓝 0) := by
    have hcomp := (Real.continuous_sqrt.tendsto 0).comp hsq
    have hsqrt_fun : (fun i => Real.sqrt (‖S i u - R u‖ ^ 2))
        = fun i => ‖S i u - R u‖ := by
      funext i
      exact Real.sqrt_sq (norm_nonneg _)
    simpa [Function.comp_def, hsqrt_fun] using hcomp
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact hnorm

end Abstract

/-! ## Concrete momentum-fibre perturbation on the `k = 0` core -/

section ConcreteFiber

open BookProof.YangMillsHermite
open BookProof.YangMillsMomCont
open BookProof.YangMillsMomContGap

variable {Nc : ℕ} {g : ℝ} {fabc : Fin Nc → Fin Nc → Fin Nc → ℝ}

/-- The fibre cross form `(q × A)_{i,a}` at a fixed momentum vector `q : Fin 3 → ℝ`. -/
def kFiberCrossForm (Nc : ℕ) (q : Fin 3 → ℝ) (i : Fin 3) (a : Fin Nc) :
    MvPolynomial (Fin (3 * Nc)) ℂ :=
  ∑ j : Fin 3, ∑ l : Fin 3,
    (((levi i j l * q j : ℝ)) : ℂ) • X (ymK0Coord Nc l a)

theorem realCoeff_kFiberCrossForm (Nc : ℕ) (q : Fin 3 → ℝ) (i : Fin 3) (a : Fin Nc) :
    RealCoeff (kFiberCrossForm Nc q i a) := by
  unfold kFiberCrossForm
  refine RealCoeff.sum (s := Finset.univ) fun j _ =>
    RealCoeff.sum (s := Finset.univ) fun l _ => ?_
  exact RealCoeff.smul (realCoeff_X _)

/-- The positive form perturbation `½ Σ_{i,a} (q × A)_{i,a}²` on the `k = 0` core,
built as a Weyl operator with no momenta and the cross forms as fields. -/
noncomputable def kFiberCrossOp (Nc : ℕ) (g : ℝ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) (q : Fin 3 → ℝ) :
    (ymK0PosSymOp Nc g fabc).dom →ₗ[ℂ] L2d (3 * Nc) :=
  weylOp (fun i : Fin 0 => i.elim0)
    (fun r : Fin (3 * Nc) =>
      (coreRepPoly (3 * Nc)).op (mulOp (kFiberCrossForm Nc q
        (finProdFinEquiv.symm r).1 (finProdFinEquiv.symm r).2)))

theorem kFiberCrossOp_sym (Nc : ℕ) (g : ℝ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) (q : Fin 3 → ℝ) :
    SymmetricOn (ymK0PosSymOp Nc g fabc).dom (kFiberCrossOp Nc g fabc q) := by
  refine weylOpDom_symmetricOn (D := polyGaussCore (d := 3 * Nc))
    (pi := fun i : Fin 0 => i.elim0)
    (Bf := fun r : Fin (3 * Nc) =>
      (coreRepPoly (3 * Nc)).op (mulOp (kFiberCrossForm Nc q
        (finProdFinEquiv.symm r).1 (finProdFinEquiv.symm r).2))) ?_ ?_
  · intro i
    exact i.elim0
  · intro r
    exact (coreRepPoly (3 * Nc)).symmetricOn_op
      (mulOp_polySym (realCoeff_kFiberCrossForm Nc q _ _))

theorem kFiberCrossOp_nonneg (Nc : ℕ) (g : ℝ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) (q : Fin 3 → ℝ) :
    ∀ x : (ymK0PosSymOp Nc g fabc).dom, 0 ≤ quadForm (kFiberCrossOp Nc g fabc q) x := by
  intro x
  refine weylOpDom_quadForm_nonneg (D := polyGaussCore (d := 3 * Nc))
    (pi := fun i : Fin 0 => i.elim0)
    (Bf := fun r : Fin (3 * Nc) =>
      (coreRepPoly (3 * Nc)).op (mulOp (kFiberCrossForm Nc q
        (finProdFinEquiv.symm r).1 (finProdFinEquiv.symm r).2))) ?_ ?_ x
  · intro i
    exact i.elim0
  · intro r
    exact (coreRepPoly (3 * Nc)).symmetricOn_op
      (mulOp_polySym (realCoeff_kFiberCrossForm Nc q _ _))

/-- The squared `L²` norm of a real-coefficient polynomial multiple is the real part of
its Gaussian self-pairing. -/
private lemma ofReal_norm_sq_pgLp_mul {d : ℕ} (f p : MvPolynomial (Fin d) ℂ)
    (hf : RealCoeff f) :
    ((‖pgLp (f * p)‖ ^ 2 : ℝ) : ℂ) =
      gaussInt (starP p * p * f * f) := by
  have h := inner_pgLp_pgLp (f * p) (f * p)
  rw [inner_self_eq_norm_sq_to_K] at h
  norm_cast at h
  have hp : starP (f * p) * (f * p) = starP p * p * f * f := by
    rw [starP_mul, hf]
    ring
  rwa [hp] at h

private lemma realCoeff_C_real {d : ℕ} (r : ℝ) :
    RealCoeff (C ((r : ℝ) : ℂ) : MvPolynomial (Fin d) ℂ) := by
  rw [RealCoeff, starP_C, Complex.conj_ofReal]

private lemma realCoeff_dot (Nc : ℕ) (q : Fin 3 → ℝ) (a : Fin Nc) :
    RealCoeff (∑ j : Fin 3, C ((q j : ℝ) : ℂ) *
      (X (ymK0Coord Nc j a) : MvPolynomial (Fin (3 * Nc)) ℂ)) := by
  refine RealCoeff.sum fun j _ => ?_
  refine RealCoeff.mul (realCoeff_C_real (q j)) (realCoeff_X _)

/-- **Cross-product quadratic-form bound on the polynomial core.**  The sum of the
squared cross forms is bounded by `|q|²` times the sum of the squared coordinate forms. -/
private lemma sum_cross_norm_le_coord (Nc : ℕ) (q : Fin 3 → ℝ)
    (p : MvPolynomial (Fin (3 * Nc)) ℂ) :
    (∑ i : Fin 3, ∑ a : Fin Nc, ‖pgLp (kFiberCrossForm Nc q i a * p)‖ ^ 2) ≤
      (∑ j : Fin 3, (q j) ^ 2) *
        ∑ l : Fin 3, ∑ a : Fin Nc,
          ‖pgLp (X (ymK0Coord Nc l a) * p)‖ ^ 2 := by
  have hper : ∀ a : Fin Nc,
      (∑ i : Fin 3, ‖pgLp (kFiberCrossForm Nc q i a * p)‖ ^ 2) ≤
        (∑ j : Fin 3, (q j) ^ 2) *
          ∑ l : Fin 3, ‖pgLp (X (ymK0Coord Nc l a) * p)‖ ^ 2 := by
    intro a
    let dot : MvPolynomial (Fin (3 * Nc)) ℂ := ∑ j : Fin 3, C ((q j : ℝ) : ℂ) *
      (X (ymK0Coord Nc j a) : MvPolynomial (Fin (3 * Nc)) ℂ)
    have hreal (i : Fin 3) : RealCoeff (kFiberCrossForm Nc q i a) :=
      realCoeff_kFiberCrossForm Nc q i a
    have hrealX : ∀ l : Fin 3,
        RealCoeff (X (ymK0Coord Nc l a) : MvPolynomial (Fin (3 * Nc)) ℂ) :=
      fun l => realCoeff_X _
    have hdot : RealCoeff dot := realCoeff_dot Nc q a
    have hid : (∑ i : Fin 3, (kFiberCrossForm Nc q i a) ^ 2) + dot ^ 2 =
        C ((∑ j : Fin 3, (q j) ^ 2 : ℝ) : ℂ) *
          ∑ l : Fin 3, (X (ymK0Coord Nc l a) : MvPolynomial (Fin (3 * Nc)) ℂ) ^ 2 := by
      simp only [dot, Complex.ofReal_pow, Complex.ofReal_sum]
      simp only [kFiberCrossForm, Fin.sum_univ_three, smul_eq_C_mul]
      norm_num [levi]
      ring
    have hmain : (∑ i : Fin 3, ‖pgLp (kFiberCrossForm Nc q i a * p)‖ ^ 2) +
        ‖pgLp (dot * p)‖ ^ 2 =
        (∑ j : Fin 3, (q j) ^ 2) *
          ∑ l : Fin 3, ‖pgLp (X (ymK0Coord Nc l a) * p)‖ ^ 2 := by
      rw [← Complex.ofReal_inj]
      have hL : (((∑ i : Fin 3, ‖pgLp (kFiberCrossForm Nc q i a * p)‖ ^ 2 +
            ‖pgLp (dot * p)‖ ^ 2 : ℝ) : ℂ)) =
          gaussInt (starP p * p *
            ((∑ i : Fin 3, (kFiberCrossForm Nc q i a) ^ 2) + dot ^ 2)) := by
        rw [Complex.ofReal_add, Complex.ofReal_sum]
        simp only [ofReal_norm_sq_pgLp_mul _ _ (hreal _),
          ofReal_norm_sq_pgLp_mul _ _ hdot]
        have hpoly : starP p * p * ((∑ i : Fin 3, (kFiberCrossForm Nc q i a) ^ 2) +
            dot ^ 2) =
            (∑ i : Fin 3, starP p * p * kFiberCrossForm Nc q i a *
              kFiberCrossForm Nc q i a) + starP p * p * dot * dot := by
          rw [mul_add, Finset.mul_sum]
          congr 1
          · refine Finset.sum_congr rfl fun i _ => ?_
            ring
          · ring
        rw [hpoly, gaussInt_add, gaussInt_sum]
      have hR : ((((∑ j : Fin 3, (q j) ^ 2) *
            ∑ l : Fin 3,
              ‖pgLp (X (ymK0Coord Nc l a) * p)‖ ^ 2 : ℝ) : ℂ)) =
          ((∑ j : Fin 3, (q j) ^ 2 : ℝ) : ℂ) *
            gaussInt (starP p * p * ∑ l : Fin 3,
              (X (ymK0Coord Nc l a) : MvPolynomial (Fin (3 * Nc)) ℂ) ^ 2) := by
        rw [Complex.ofReal_mul]
        congr 1
        rw [Complex.ofReal_sum]
        simp only [ofReal_norm_sq_pgLp_mul _ _ (hrealX _)]
        rw [← gaussInt_sum]
        congr 1
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        ring
      rw [hL, hR]
      rw [hid]
      have hC : starP p * p * (C ((∑ j : Fin 3, (q j) ^ 2 : ℝ) : ℂ) *
          ∑ l : Fin 3, (X (ymK0Coord Nc l a) : MvPolynomial (Fin (3 * Nc)) ℂ) ^ 2)
          = ((∑ j : Fin 3, (q j) ^ 2 : ℝ) : ℂ) •
            (starP p * p * ∑ l : Fin 3,
              (X (ymK0Coord Nc l a) : MvPolynomial (Fin (3 * Nc)) ℂ) ^ 2) := by
        rw [smul_eq_C_mul]
        ring
      rw [hC, gaussInt_smul]
    have hnn : 0 ≤ ‖pgLp (dot * p)‖ ^ 2 := sq_nonneg _
    linarith
  calc (∑ i : Fin 3, ∑ a : Fin Nc, ‖pgLp (kFiberCrossForm Nc q i a * p)‖ ^ 2)
      = ∑ a : Fin Nc, ∑ i : Fin 3, ‖pgLp (kFiberCrossForm Nc q i a * p)‖ ^ 2 :=
        Finset.sum_comm
    _ ≤ ∑ a : Fin Nc, (∑ j : Fin 3, (q j) ^ 2) *
          ∑ l : Fin 3, ‖pgLp (X (ymK0Coord Nc l a) * p)‖ ^ 2 :=
        Finset.sum_le_sum fun a _ => hper a
    _ = (∑ j : Fin 3, (q j) ^ 2) *
          ∑ a : Fin Nc, ∑ l : Fin 3, ‖pgLp (X (ymK0Coord Nc l a) * p)‖ ^ 2 := by
        rw [← Finset.mul_sum]
    _ = (∑ j : Fin 3, (q j) ^ 2) *
          ∑ l : Fin 3, ∑ a : Fin Nc, ‖pgLp (X (ymK0Coord Nc l a) * p)‖ ^ 2 := by
        rw [Finset.sum_comm]

private lemma sum_coord_norm_eq (Nc : ℕ) (p : MvPolynomial (Fin (3 * Nc)) ℂ) :
    (∑ l : Fin 3, ∑ a : Fin Nc, ‖pgLp (X (ymK0Coord Nc l a) * p)‖ ^ 2) =
      ∑ r : Fin (3 * Nc), ‖pgLp (X r * p)‖ ^ 2 := by
  rw [← Fintype.sum_prod_type' (fun l a => ‖pgLp (X (ymK0Coord Nc l a) * p)‖ ^ 2)]
  exact Fintype.sum_equiv finProdFinEquiv _ _ fun z => by
    simp [ymK0Coord]

/-- The coordinate positive form `½ Σ_r A_r²` on the `k = 0` core. -/
noncomputable def kFiberCoordOp (Nc : ℕ) (g : ℝ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) :
    (ymK0PosSymOp Nc g fabc).dom →ₗ[ℂ] L2d (3 * Nc) :=
  weylOp (fun i : Fin 0 => i.elim0)
    (fun r : Fin (3 * Nc) =>
      (coreRepPoly (3 * Nc)).op (mulOp (X r)))

theorem kFiberCoordOp_sym (Nc : ℕ) (g : ℝ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) :
    SymmetricOn (ymK0PosSymOp Nc g fabc).dom (kFiberCoordOp Nc g fabc) := by
  refine weylOpDom_symmetricOn (D := polyGaussCore (d := 3 * Nc))
    (pi := fun i : Fin 0 => i.elim0)
    (Bf := fun r : Fin (3 * Nc) =>
      (coreRepPoly (3 * Nc)).op (mulOp (X r))) ?_ ?_
  · intro i
    exact i.elim0
  · intro r
    exact (coreRepPoly (3 * Nc)).symmetricOn_op
      (mulOp_polySym (realCoeff_X r))

theorem kFiberCoordOp_nonneg (Nc : ℕ) (g : ℝ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) :
    ∀ x : (ymK0PosSymOp Nc g fabc).dom, 0 ≤ quadForm (kFiberCoordOp Nc g fabc) x := by
  intro x
  refine weylOpDom_quadForm_nonneg (D := polyGaussCore (d := 3 * Nc))
    (pi := fun i : Fin 0 => i.elim0)
    (Bf := fun r : Fin (3 * Nc) =>
      (coreRepPoly (3 * Nc)).op (mulOp (X r))) ?_ ?_ x
  · intro i
    exact i.elim0
  · intro r
    exact (coreRepPoly (3 * Nc)).symmetricOn_op
      (mulOp_polySym (realCoeff_X r))

set_option maxHeartbeats 2000000 in
theorem kFiberCoordOp_quadForm (Nc : ℕ) (g : ℝ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ)
    (p : MvPolynomial (Fin (3 * Nc)) ℂ) :
    quadForm (kFiberCoordOp Nc g fabc) ⟨pgLp p, pgLp_mem_core p⟩ =
      (1 / 2 : ℝ) * ∑ r : Fin (3 * Nc), ‖pgLp (X r * p)‖ ^ 2 := by
  let pi0 : Fin 0 → polyGaussCore (d := 3 * Nc) →ₗ[ℂ] polyGaussCore (d := 3 * Nc) :=
    fun i => i.elim0
  let Bf0 : Fin (3 * Nc) → polyGaussCore (d := 3 * Nc) →ₗ[ℂ] polyGaussCore (d := 3 * Nc) :=
    fun r => (coreRepPoly (3 * Nc)).op (mulOp (X r))
  have hpi : ∀ i : Fin 0,
      SymmetricOn (polyGaussCore (d := 3 * Nc))
        (polyGaussCore.subtype.comp (pi0 i)) := by
    intro i
    exact i.elim0
  have hB : ∀ r : Fin (3 * Nc),
      SymmetricOn (polyGaussCore (d := 3 * Nc))
        (polyGaussCore.subtype.comp (Bf0 r)) := by
    intro r
    exact (coreRepPoly (3 * Nc)).symmetricOn_op
      (mulOp_polySym (realCoeff_X r))
  change quadForm (weylOp pi0 Bf0) ⟨pgLp p, pgLp_mem_core p⟩ = _
  rw [weylOpDom_quadForm (pi := pi0) (Bf := Bf0) hpi hB]
  have hpi_sum : (∑ i : Fin 0,
      ‖((pi0 i ⟨pgLp p, pgLp_mem_core p⟩ : polyGaussCore (d := 3 * Nc)) :
        L2d (3 * Nc))‖ ^ 2) = 0 := by simp
  rw [hpi_sum, mul_zero, zero_add]
  refine congrArg ((1 / 2 : ℝ) * ·) ?_
  refine Finset.sum_congr rfl fun r _ => ?_
  change ‖((Bf0 r ⟨pgLp p, pgLp_mem_core p⟩ : polyGaussCore (d := 3 * Nc)) :
    L2d (3 * Nc))‖ ^ 2 = ‖pgLp (X r * p)‖ ^ 2
  rw [coreRepPoly_coe_op_pgLp]
  simp only [mulOp_apply]

/-- Density of the `k = 0` core shift range, from essential self-adjointness. -/
theorem ymK0_shiftRange_dense (Nc : ℕ) (g : ℝ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) :
    Dense (Set.range fun x : (ymK0PosSymOp Nc g fabc).dom =>
      (x : L2d (3 * Nc)) + (ymK0PosSymOp Nc g fabc).op x) := by
  have hesa' : EssentiallySelfAdjointOn (ymK0PosSymOp Nc g fabc).dom
      (ymK0PosSymOp Nc g fabc).op := by
    simpa [ymK0PosSymOp] using ymK0_inner_esa Nc g fabc
  exact dense_range_add_one_of_positive_esa (ymK0PosSymOp Nc g fabc).sym
    (ymK0PosSymOp Nc g fabc).pos hesa'

/-- **Concrete `k → 0` strong-resolvent continuity on the `k = 0` core.**  For every
fixed momentum direction `q`, the Friedrichs resolvent of the core form perturbed by
the momentum cross potential `t² · ½ Σ (q × A)²` converges strongly to the `k = 0`
Friedrichs resolvent as `t → 0`. -/
theorem ymK0_fiber_strong_resolvent_continuity (Nc : ℕ) (g : ℝ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) (q : Fin 3 → ℝ) (u : L2d (3 * Nc)) :
    Tendsto (fun t : ℝ => friedrichsResolvent
        (posSquarePerturb (ymK0PosSymOp Nc g fabc) (kFiberCrossOp Nc g fabc q)
          (kFiberCrossOp_sym Nc g fabc q) (kFiberCrossOp_nonneg Nc g fabc q) t) u)
      (𝓝 0) (𝓝 (friedrichsResolvent (ymK0PosSymOp Nc g fabc) u)) :=
  tendsto_friedrichsResolvent_posSquarePerturb _ _ _ _
    (ymK0_shiftRange_dense Nc g fabc) u

/-- **`SU(2)` concrete `k → 0` strong-resolvent continuity** on `L²(ℝ⁹)`: the `SU(2)`
specialization of the fixed-direction momentum cross-potential continuity. -/
theorem su2_ymK0_fiber_strong_resolvent_continuity {g : ℝ}
    (q : Fin 3 → ℝ) (u : L2d (3 * 3)) :
    Tendsto (fun t : ℝ => friedrichsResolvent
        (posSquarePerturb (ymK0PosSymOp 3 g su2K0Fabc)
          (kFiberCrossOp 3 g su2K0Fabc q)
          (kFiberCrossOp_sym 3 g su2K0Fabc q)
          (kFiberCrossOp_nonneg 3 g su2K0Fabc q) t) u)
      (𝓝 0) (𝓝 (friedrichsResolvent (ymK0PosSymOp 3 g su2K0Fabc) u)) :=
  ymK0_fiber_strong_resolvent_continuity 3 g su2K0Fabc q u

/-- The fixed-momentum fibre forms: first the `3 Nc` cross forms `(q × A)_{i,a}`, then
the `3 Nc` commutator forms. -/
def ymK0FiberForm (Nc : ℕ) (g : ℝ) (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ)
    (q : Fin 3 → ℝ) (r : Fin (3 * Nc + 3 * Nc)) : MvPolynomial (Fin (3 * Nc)) ℂ :=
  match finSumFinEquiv.symm r with
  | Sum.inl s =>
      kFiberCrossForm Nc q (finProdFinEquiv.symm s).1 (finProdFinEquiv.symm s).2
  | Sum.inr s =>
      ymK0CommForm Nc g fabc (finProdFinEquiv.symm s).1 (finProdFinEquiv.symm s).2

theorem realCoeff_ymK0FiberForm (Nc : ℕ) (g : ℝ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) (q : Fin 3 → ℝ)
    (r : Fin (3 * Nc + 3 * Nc)) : RealCoeff (ymK0FiberForm Nc g fabc q r) := by
  unfold ymK0FiberForm
  split
  · exact realCoeff_kFiberCrossForm Nc q _ _
  · exact realCoeff_ymK0CommForm Nc g fabc _ _

/-- The fixed-momentum fibre Hamiltonian `h(q, A)` on `L²(ℝ^{3 Nc}_A)`. -/
def ymK0FiberModel (Nc : ℕ) (g : ℝ) (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ)
    (q : Fin 3 → ℝ) : Model (3 * Nc) (3 * Nc) (3 * Nc + 3 * Nc) where
  momentum := id
  distinct := Function.injective_id
  form := ymK0FiberForm Nc g fabc q
  real_form := realCoeff_ymK0FiberForm Nc g fabc q

set_option maxHeartbeats 800000 in
-- unfolding the Weyl operator and matching the local `pi0`/`Bf0` is heartbeat-intensive
theorem kFiberCrossOp_quadForm (Nc : ℕ) (g : ℝ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) (q : Fin 3 → ℝ)
    (p : MvPolynomial (Fin (3 * Nc)) ℂ) :
    quadForm (kFiberCrossOp Nc g fabc q) ⟨pgLp p, pgLp_mem_core p⟩ =
      (1 / 2 : ℝ) * ∑ i : Fin 3, ∑ a : Fin Nc,
        ‖pgLp (mulOp (kFiberCrossForm Nc q i a) p)‖ ^ 2 := by
  let pi0 : Fin 0 → polyGaussCore (d := 3 * Nc) →ₗ[ℂ] polyGaussCore (d := 3 * Nc) :=
    fun i => i.elim0
  let Bf0 : Fin (3 * Nc) → polyGaussCore (d := 3 * Nc) →ₗ[ℂ] polyGaussCore (d := 3 * Nc) :=
    fun r => (coreRepPoly (3 * Nc)).op (mulOp (kFiberCrossForm Nc q
      (finProdFinEquiv.symm r).1 (finProdFinEquiv.symm r).2))
  have hpi : ∀ i : Fin 0,
      SymmetricOn (polyGaussCore (d := 3 * Nc))
        (polyGaussCore.subtype.comp (pi0 i)) := by
    intro i
    exact i.elim0
  have hB : ∀ r : Fin (3 * Nc),
      SymmetricOn (polyGaussCore (d := 3 * Nc))
        (polyGaussCore.subtype.comp (Bf0 r)) := by
    intro r
    exact (coreRepPoly (3 * Nc)).symmetricOn_op
      (mulOp_polySym (realCoeff_kFiberCrossForm Nc q _ _))
  change quadForm (weylOp pi0 Bf0) ⟨pgLp p, pgLp_mem_core p⟩ = _
  rw [weylOpDom_quadForm (pi := pi0) (Bf := Bf0) hpi hB]
  have hpi_sum : (∑ i : Fin 0,
      ‖((pi0 i ⟨pgLp p, pgLp_mem_core p⟩ : polyGaussCore (d := 3 * Nc)) :
        L2d (3 * Nc))‖ ^ 2) = 0 := by simp
  rw [hpi_sum]
  rw [show (1 / 2 : ℝ) * 0 + 1 / 2 * (∑ r : Fin (3 * Nc),
      ‖((Bf0 r ⟨pgLp p, pgLp_mem_core p⟩ : polyGaussCore (d := 3 * Nc)) :
        L2d (3 * Nc))‖ ^ 2)
      = (1 / 2 : ℝ) * ∑ r : Fin (3 * Nc),
      ‖((Bf0 r ⟨pgLp p, pgLp_mem_core p⟩ : polyGaussCore (d := 3 * Nc)) :
        L2d (3 * Nc))‖ ^ 2 by ring]
  refine congrArg ((1 / 2 : ℝ) * ·) ?_
  rw [← Fintype.sum_prod_type'
    (fun i a => ‖pgLp (mulOp (kFiberCrossForm Nc q i a) p)‖ ^ 2)]
  refine Fintype.sum_equiv finProdFinEquiv.symm _ _ fun r => ?_
  change ‖((Bf0 r ⟨pgLp p, pgLp_mem_core p⟩ : polyGaussCore (d := 3 * Nc)) :
      L2d (3 * Nc))‖ ^ 2
    = ‖pgLp (mulOp (kFiberCrossForm Nc q
      (finProdFinEquiv.symm r).1 (finProdFinEquiv.symm r).2) p)‖ ^ 2
  rw [coreRepPoly_coe_op_pgLp]

theorem kFiberCrossOp_quadForm_le_coord (Nc : ℕ) (g : ℝ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) (q : Fin 3 → ℝ)
    (p : MvPolynomial (Fin (3 * Nc)) ℂ) :
    quadForm (kFiberCrossOp Nc g fabc q) ⟨pgLp p, pgLp_mem_core p⟩ ≤
      (∑ j : Fin 3, (q j) ^ 2) *
        quadForm (kFiberCoordOp Nc g fabc) ⟨pgLp p, pgLp_mem_core p⟩ := by
  rw [kFiberCrossOp_quadForm, kFiberCoordOp_quadForm]
  have h := sum_cross_norm_le_coord Nc q p
  rw [sum_coord_norm_eq] at h
  have h2 := mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 1 / 2)
  calc (1 / 2 : ℝ) * ∑ i : Fin 3, ∑ a : Fin Nc,
        ‖pgLp (kFiberCrossForm Nc q i a * p)‖ ^ 2
      ≤ (1 / 2 : ℝ) * ((∑ j : Fin 3, (q j) ^ 2) *
          ∑ r : Fin (3 * Nc), ‖pgLp (X r * p)‖ ^ 2) := h2
    _ = (∑ j : Fin 3, (q j) ^ 2) *
          ((1 / 2 : ℝ) * ∑ r : Fin (3 * Nc), ‖pgLp (X r * p)‖ ^ 2) := by ring

theorem kFiberCrossOp_quadForm_le_coord_core (Nc : ℕ) (g : ℝ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) (q : Fin 3 → ℝ)
    (x : (ymK0PosSymOp Nc g fabc).dom) :
    quadForm (kFiberCrossOp Nc g fabc q) x ≤
      (∑ j : Fin 3, (q j) ^ 2) * quadForm (kFiberCoordOp Nc g fabc) x := by
  obtain ⟨p, hp⟩ := x.property
  have hx : x = ⟨pgLp p, pgLp_mem_core p⟩ :=
    Subtype.ext (by simpa [pgMap_apply] using hp.symm)
  rw [hx]
  exact kFiberCrossOp_quadForm_le_coord Nc g fabc q p

set_option maxHeartbeats 2000000 in
-- splitting the sum over the cross and commutator form blocks is heartbeat-intensive
/-- **Quadratic form of the fixed-momentum fibre model.**  It equals the `k = 0`
quadratic form plus the squared momentum cross potential `½ Σ_{i,a} (q × A)_{i,a}²`. -/
theorem ymK0FiberModel_quadForm_eq (Nc : ℕ) (g : ℝ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) (q : Fin 3 → ℝ)
    (p : MvPolynomial (Fin (3 * Nc)) ℂ) :
    quadForm (ymK0FiberModel Nc g fabc q).innerHam ⟨pgLp p, pgLp_mem_core p⟩ =
      quadForm (ymK0Model Nc g fabc).innerHam ⟨pgLp p, pgLp_mem_core p⟩ +
        (1 / 2 : ℝ) * ∑ i : Fin 3, ∑ a : Fin Nc,
          ‖pgLp (mulOp (kFiberCrossForm Nc q i a) p)‖ ^ 2 := by
  rw [model_quadForm_eq (ymK0FiberModel Nc g fabc q) ⟨pgLp p, pgLp_mem_core p⟩]
  rw [model_quadForm_eq (ymK0Model Nc g fabc) ⟨pgLp p, pgLp_mem_core p⟩]
  have hmom : (∑ m : Fin (3 * Nc),
      ‖((coreRepPoly (3 * Nc)).op (momOp ((ymK0FiberModel Nc g fabc q).momentum m))
        ⟨pgLp p, pgLp_mem_core p⟩ : L2d (3 * Nc))‖ ^ 2)
      = ∑ m : Fin (3 * Nc),
      ‖((coreRepPoly (3 * Nc)).op (momOp ((ymK0Model Nc g fabc).momentum m))
        ⟨pgLp p, pgLp_mem_core p⟩ : L2d (3 * Nc))‖ ^ 2 := rfl
  have hform : (∑ r : Fin (3 * Nc + 3 * Nc),
      ‖((coreRepPoly (3 * Nc)).op (mulOp ((ymK0FiberModel Nc g fabc q).form r))
        ⟨pgLp p, pgLp_mem_core p⟩ : L2d (3 * Nc))‖ ^ 2)
      = (∑ s : Fin (3 * Nc),
          ‖((coreRepPoly (3 * Nc)).op (mulOp (kFiberCrossForm Nc q
            (finProdFinEquiv.symm s).1 (finProdFinEquiv.symm s).2))
            ⟨pgLp p, pgLp_mem_core p⟩ : L2d (3 * Nc))‖ ^ 2) +
        (∑ s : Fin (3 * Nc),
          ‖((coreRepPoly (3 * Nc)).op (mulOp ((ymK0Model Nc g fabc).form s))
            ⟨pgLp p, pgLp_mem_core p⟩ : L2d (3 * Nc))‖ ^ 2) := by
    let F : Fin (3 * Nc + 3 * Nc) → ℝ := fun r =>
      ‖((coreRepPoly (3 * Nc)).op (mulOp ((ymK0FiberModel Nc g fabc q).form r))
        ⟨pgLp p, pgLp_mem_core p⟩ : L2d (3 * Nc))‖ ^ 2
    rw [show (∑ r : Fin (3 * Nc + 3 * Nc), F r)
        = ∑ x : Fin (3 * Nc) ⊕ Fin (3 * Nc), F (finSumFinEquiv x) from
      (Fintype.sum_equiv finSumFinEquiv
        (fun x => F (finSumFinEquiv x)) F (fun x => rfl)).symm]
    rw [Fintype.sum_sum_type]
    congr 1
    · refine Finset.sum_congr rfl fun s _ => ?_
      dsimp only [F, ymK0FiberModel, ymK0FiberForm]
      simp only [Equiv.symm_apply_apply]
    · refine Finset.sum_congr rfl fun s _ => ?_
      dsimp only [F, ymK0FiberModel, ymK0FiberForm, ymK0Model]
      simp only [Equiv.symm_apply_apply]
  have hcross : (∑ s : Fin (3 * Nc),
      ‖((coreRepPoly (3 * Nc)).op (mulOp (kFiberCrossForm Nc q
        (finProdFinEquiv.symm s).1 (finProdFinEquiv.symm s).2))
        ⟨pgLp p, pgLp_mem_core p⟩ : L2d (3 * Nc))‖ ^ 2)
      = ∑ i : Fin 3, ∑ a : Fin Nc,
          ‖pgLp (mulOp (kFiberCrossForm Nc q i a) p)‖ ^ 2 := by
    let g : Fin 3 → Fin Nc → ℝ :=
      fun i a => ‖pgLp (mulOp (kFiberCrossForm Nc q i a) p)‖ ^ 2
    have hpair : (∑ i : Fin 3, ∑ a : Fin Nc, g i a)
        = ∑ s : Fin (3 * Nc), g (finProdFinEquiv.symm s).1
            (finProdFinEquiv.symm s).2 := by
      rw [← Fintype.sum_prod_type' g]
      exact (Fintype.sum_equiv finProdFinEquiv.symm
        (fun s => g (finProdFinEquiv.symm s).1 (finProdFinEquiv.symm s).2)
        (fun z : Fin 3 × Fin Nc => g z.1 z.2) (fun s => rfl)).symm
    calc (∑ s : Fin (3 * Nc),
        ‖((coreRepPoly (3 * Nc)).op (mulOp (kFiberCrossForm Nc q
          (finProdFinEquiv.symm s).1 (finProdFinEquiv.symm s).2))
          ⟨pgLp p, pgLp_mem_core p⟩ : L2d (3 * Nc))‖ ^ 2)
        = ∑ s : Fin (3 * Nc), g (finProdFinEquiv.symm s).1
            (finProdFinEquiv.symm s).2 := by
          refine Finset.sum_congr rfl fun s _ => ?_
          dsimp only [g]
          rw [coreRepPoly_coe_op_pgLp]
      _ = ∑ i : Fin 3, ∑ a : Fin Nc, g i a := hpair.symm
  -- Replace the cross sum in `hform` and rearrange.
  have hcomm : (∑ s : Fin (3 * Nc),
      ‖((coreRepPoly (3 * Nc)).op (mulOp ((ymK0Model Nc g fabc).form s))
        ⟨pgLp p, pgLp_mem_core p⟩ : L2d (3 * Nc))‖ ^ 2)
      = ∑ j : Fin (3 * Nc),
          ‖((coreRepPoly (3 * Nc)).op (mulOp ((ymK0Model Nc g fabc).form j))
            ⟨pgLp p, pgLp_mem_core p⟩ : L2d (3 * Nc))‖ ^ 2 := rfl
  rw [hform, hcross]
  rw [hmom]
  ring

/-- **The fixed-momentum fibre model is the `k = 0` core plus the positive cross-potential
perturbation `kFiberCrossOp` at `t = 1`.** -/
theorem ymK0FiberModel_quadForm_eq_posSquarePerturb (Nc : ℕ) (g : ℝ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) (q : Fin 3 → ℝ)
    (p : MvPolynomial (Fin (3 * Nc)) ℂ) :
    quadForm (ymK0FiberModel Nc g fabc q).innerHam ⟨pgLp p, pgLp_mem_core p⟩ =
      quadForm (posSquarePerturb (ymK0PosSymOp Nc g fabc) (kFiberCrossOp Nc g fabc q)
        (kFiberCrossOp_sym Nc g fabc q) (kFiberCrossOp_nonneg Nc g fabc q) 1).op
        ⟨pgLp p, pgLp_mem_core p⟩ := by
  rw [posSquarePerturb_quadForm, ymK0FiberModel_quadForm_eq, kFiberCrossOp_quadForm]
  norm_num
  rfl

/-- The fixed-momentum fibre operator `h(t q, A)` on the common `k = 0` core. -/
noncomputable def ymK0FiberPosSymOp (Nc : ℕ) (g : ℝ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) (q : Fin 3 → ℝ) (t : ℝ) :
    PosSymOp (L2d (3 * Nc)) :=
  posSquarePerturb (ymK0PosSymOp Nc g fabc) (kFiberCrossOp Nc g fabc q)
    (kFiberCrossOp_sym Nc g fabc q) (kFiberCrossOp_nonneg Nc g fabc q) t

/-- **Concrete `k → 0` strong-resolvent continuity for the fibre operator `h(t q, A)`.** -/
theorem ymK0_fiberModel_strong_resolvent_continuity (Nc : ℕ) (g : ℝ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) (q : Fin 3 → ℝ) (u : L2d (3 * Nc)) :
    Tendsto (fun t : ℝ => friedrichsResolvent (ymK0FiberPosSymOp Nc g fabc q t) u)
      (𝓝 0) (𝓝 (friedrichsResolvent (ymK0PosSymOp Nc g fabc) u)) :=
  ymK0_fiber_strong_resolvent_continuity Nc g fabc q u

theorem kFiberCrossForm_smul (Nc : ℕ) (q : Fin 3 → ℝ) (t : ℝ)
    (i : Fin 3) (a : Fin Nc) :
    kFiberCrossForm Nc (fun j => t * q j) i a =
      (t : ℂ) • kFiberCrossForm Nc q i a := by
  unfold kFiberCrossForm
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [smul_smul]
  congr 1
  push_cast
  ring

private lemma mulOp_smul_real {d : ℕ} (t : ℝ) (f : MvPolynomial (Fin d) ℂ)
    (p : MvPolynomial (Fin d) ℂ) :
    mulOp ((t : ℂ) • f) p = (t : ℂ) • mulOp f p := by
  rw [mulOp_apply, mulOp_apply, Algebra.smul_mul_assoc]

private lemma norm_pgLp_smul_real {d : ℕ} (t : ℝ) (p : MvPolynomial (Fin d) ℂ) :
    ‖pgLp ((t : ℂ) • p)‖ = |t| * ‖pgLp p‖ := by
  have hsm : pgLp ((t : ℂ) • p) = (t : ℂ) • pgLp p := by
    simpa only [pgMap_apply] using (pgMap (d := d)).map_smul (t : ℂ) p
  rw [hsm, norm_smul, Complex.norm_real, Real.norm_eq_abs]

set_option maxHeartbeats 800000 in
-- scaling the double sum of cross-form squares needs extra heartbeats
/-- **Quadratic form of the fixed-momentum fibre model `h(t q, A)`.**  It is the
quadratic form of the fibre operator `ymK0FiberPosSymOp ... q t` on the common core. -/
theorem ymK0FiberModel_quadForm_eq_fiberPosSymOp (Nc : ℕ) (g : ℝ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) (q : Fin 3 → ℝ) (t : ℝ)
    (p : MvPolynomial (Fin (3 * Nc)) ℂ) :
    quadForm (ymK0FiberModel Nc g fabc (fun j => t * q j)).innerHam
        ⟨pgLp p, pgLp_mem_core p⟩ =
      quadForm (ymK0FiberPosSymOp Nc g fabc q t).op ⟨pgLp p, pgLp_mem_core p⟩ := by
  unfold ymK0FiberPosSymOp ymK0PosSymOp
  rw [ymK0FiberModel_quadForm_eq, posSquarePerturb_quadForm, kFiberCrossOp_quadForm]
  have hterm : ∀ (i : Fin 3) (a : Fin Nc),
      ‖pgLp (mulOp (kFiberCrossForm Nc (fun j => t * q j) i a) p)‖ ^ 2
        = t ^ 2 * ‖pgLp (mulOp (kFiberCrossForm Nc q i a) p)‖ ^ 2 := by
    intro i a
    rw [kFiberCrossForm_smul, mulOp_smul_real]
    have hsm : pgLp ((t : ℂ) • mulOp (kFiberCrossForm Nc q i a) p)
        = (t : ℂ) • pgLp (mulOp (kFiberCrossForm Nc q i a) p) := by
      simpa only [pgMap_apply] using (pgMap (d := 3 * Nc)).map_smul (t : ℂ)
        (mulOp (kFiberCrossForm Nc q i a) p)
    rw [hsm, norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  have hsum : (∑ i : Fin 3, ∑ a : Fin Nc,
      ‖pgLp (mulOp (kFiberCrossForm Nc (fun j => t * q j) i a) p)‖ ^ 2)
      = t ^ 2 * ∑ i : Fin 3, ∑ a : Fin Nc,
          ‖pgLp (mulOp (kFiberCrossForm Nc q i a) p)‖ ^ 2 := by
    simp_rw [hterm]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
  rw [hsum]
  ring

/-- **`SU(2)` concrete `k → 0` strong-resolvent continuity for the fibre operator**
on `L²(ℝ⁹)`: the `SU(2)` specialization of `ymK0_fiberModel_strong_resolvent_continuity`. -/
theorem su2_ymK0_fiberModel_strong_resolvent_continuity {g : ℝ}
    (q : Fin 3 → ℝ) (u : L2d (3 * 3)) :
    Tendsto (fun t : ℝ => friedrichsResolvent
        (ymK0FiberPosSymOp 3 g su2K0Fabc q t) u)
      (𝓝 0) (𝓝 (friedrichsResolvent (ymK0PosSymOp 3 g su2K0Fabc) u)) :=
  ymK0_fiberModel_strong_resolvent_continuity 3 g su2K0Fabc q u

private lemma quadForm_polarization_re {F : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    {D : Submodule ℂ F} {N : D →ₗ[ℂ] F}
    (hNsym : SymmetricOn D N) (x y : D) :
    (inner ℂ (x : F) (N y)).re =
      (quadForm N (x + y) - quadForm N (x - y)) / 4 := by
  have hswap : (inner ℂ (y : F) (N x)).re = (inner ℂ (x : F) (N y)).re := by
    have hconj := congrArg Complex.re (inner_conj_symm (𝕜 := ℂ) (y : F) (N x))
    rw [Complex.conj_re] at hconj
    exact hconj.symm.trans (congrArg Complex.re (hNsym x y))
  unfold quadForm
  change (inner ℂ (x : F) (N y)).re =
    ((inner ℂ ((x + y : D) : F) (N (x + y))).re -
      (inner ℂ ((x - y : D) : F) (N (x - y))).re) / 4
  rw [Submodule.coe_add, map_add, inner_add_left, inner_add_right, inner_add_right]
  rw [Submodule.coe_sub, map_sub, inner_sub_left, inner_sub_right, inner_sub_right]
  simp only [Complex.add_re, Complex.sub_re]
  rw [hswap]
  ring

private lemma quadForm_polarization_im {F : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    {D : Submodule ℂ F} {N : D →ₗ[ℂ] F}
    (hNsym : SymmetricOn D N) (x y : D) :
    (inner ℂ (x : F) (N y)).im =
      -((quadForm N (x + Complex.I • y) - quadForm N (x - Complex.I • y)) / 4) := by
  let z : D := Complex.I • y
  have hz : (z : F) = Complex.I • (y : F) := rfl
  have hNz : N z = Complex.I • N y := by simp [z]
  calc (inner ℂ (x : F) (N y)).im = -(inner ℂ (x : F) (N z)).re := by
        rw [hNz, inner_smul_right, Complex.I_mul_re]
        ring
    _ = -((quadForm N (x + z) - quadForm N (x - z)) / 4) := by
        rw [quadForm_polarization_re hNsym x z]

private lemma inner_eq_of_quadForm_eq_of_symmetric {F : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    {D : Submodule ℂ F} {A B : D →ₗ[ℂ] F}
    (hAsym : SymmetricOn D A) (hBsym : SymmetricOn D B)
    (hq : ∀ x : D, quadForm A x = quadForm B x) (x y : D) :
    inner ℂ (x : F) (A y) = inner ℂ (x : F) (B y) := by
  apply Complex.ext
  · rw [quadForm_polarization_re hAsym x y, quadForm_polarization_re hBsym x y,
      hq (x + y), hq (x - y)]
  · rw [quadForm_polarization_im hAsym x y, quadForm_polarization_im hBsym x y,
      hq (x + Complex.I • y), hq (x - Complex.I • y)]

private theorem linearMap_eq_of_quadForm_eq_of_symmetric {F : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    {D : Submodule ℂ F} {A B : D →ₗ[ℂ] F}
    (hAsym : SymmetricOn D A) (hBsym : SymmetricOn D B)
    (hdense : Dense (D : Set F))
    (hq : ∀ x : D, quadForm A x = quadForm B x) : A = B := by
  ext y
  have horth : ∀ x : D, inner ℂ (x : F) (A y - B y) = 0 := by
    intro x
    rw [inner_sub_right, inner_eq_of_quadForm_eq_of_symmetric hAsym hBsym hq x y,
      sub_self]
  have hzero : ∀ v : F, inner ℂ (A y - B y) v = 0 := by
    intro v
    have hconj : ∀ x : D, inner ℂ (A y - B y) (x : F) = 0 := by
      intro x
      have hst := congrArg star (horth x)
      simpa [inner_conj_symm] using hst
    have hEq : Set.EqOn (fun w : F => inner ℂ (A y - B y) w) (fun _ => 0)
        (D : Set F) := fun x hx => hconj ⟨x, hx⟩
    exact congrFun (Continuous.ext_on hdense (innerSL ℂ (A y - B y)).continuous
      continuous_const hEq) v
  have hself : inner ℂ (A y - B y) (A y - B y) = 0 := hzero _
  have : A y - B y = 0 := inner_self_eq_zero.mp hself
  exact sub_eq_zero.mp this

private theorem posSymOp_eq_of_heq_op {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] {P Q : PosSymOp F}
    (hdom : P.dom = Q.dom) (hop : HEq P.op Q.op) : P = Q := by
  cases P with
  | mk dom op sym pos =>
    cases Q with
    | mk dom' op' sym' pos' =>
      dsimp only at hdom hop
      subst hdom
      have hopEq : op = op' := eq_of_heq hop
      subst hopEq
      simp

/-- The fixed-momentum fibre model as a bundled positive symmetric operator on the
common Gauss-polynomial core. -/
noncomputable def ymK0FiberModelPosSymOp (Nc : ℕ) (g : ℝ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) (q : Fin 3 → ℝ) :
    PosSymOp (L2d (3 * Nc)) where
  dom := polyGaussCore (d := 3 * Nc)
  op := (ymK0FiberModel Nc g fabc q).innerHam
  sym := (ymK0FiberModel Nc g fabc q).symmetric
  pos := (ymK0FiberModel Nc g fabc q).nonneg

/-- The quadratic forms of the fibre model and of the cross-potential perturbation agree
on the common core, hence the operators agree by polarization. -/
theorem ymK0FiberPosSymOp_op_eq (Nc : ℕ) (g : ℝ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) (q : Fin 3 → ℝ) (t : ℝ) :
    (ymK0FiberPosSymOp Nc g fabc q t).op =
      (ymK0FiberModelPosSymOp Nc g fabc (fun j => t * q j)).op := by
  refine linearMap_eq_of_quadForm_eq_of_symmetric
    (D := polyGaussCore (d := 3 * Nc))
    (A := (ymK0FiberPosSymOp Nc g fabc q t).op)
    (B := (ymK0FiberModelPosSymOp Nc g fabc (fun j => t * q j)).op)
    (ymK0FiberPosSymOp Nc g fabc q t).sym
    (ymK0FiberModelPosSymOp Nc g fabc (fun j => t * q j)).sym
    (polyGaussCore_dense (d := 3 * Nc)) ?_
  intro x
  obtain ⟨p, hp⟩ := x.property
  have hx : x = ⟨pgLp p, pgLp_mem_core p⟩ :=
    Subtype.ext (by simpa [pgMap_apply] using hp.symm)
  rw [hx]
  exact (ymK0FiberModel_quadForm_eq_fiberPosSymOp Nc g fabc q t p).symm

/-- The fibre model and the cross-potential perturbation are the same positive symmetric
operator on the common core. -/
theorem ymK0FiberPosSymOp_eq_fiberModelPosSymOp (Nc : ℕ) (g : ℝ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) (q : Fin 3 → ℝ) (t : ℝ) :
    ymK0FiberPosSymOp Nc g fabc q t =
      ymK0FiberModelPosSymOp Nc g fabc (fun j => t * q j) := by
  have hop := ymK0FiberPosSymOp_op_eq Nc g fabc q t
  let P := ymK0FiberPosSymOp Nc g fabc q t
  let Q := ymK0FiberModelPosSymOp Nc g fabc (fun j => t * q j)
  change P = Q
  have hdom : P.dom = Q.dom := rfl
  have hopEq : P.op = Q.op := hop
  have hop' : HEq P.op Q.op := heq_of_eq hopEq
  exact posSymOp_eq_of_heq_op hdom hop'

/-- The fibre resolvent at a general momentum vector is strongly continuous at `q = 0`
in the full `ℝ³` momentum topology. -/
theorem ymK0_fiberModel_strong_resolvent_continuity_momentum
    (Nc : ℕ) (g : ℝ) (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ)
    (u : L2d (3 * Nc)) :
    Tendsto (fun q : Fin 3 → ℝ =>
      friedrichsResolvent (ymK0FiberModelPosSymOp Nc g fabc q) u)
      (𝓝 0) (𝓝 (friedrichsResolvent (ymK0PosSymOp Nc g fabc) u)) := by
  have hc : Tendsto (fun q : Fin 3 → ℝ => ∑ j : Fin 3, (q j) ^ 2) (𝓝 0) (𝓝 0) := by
    have hcont : Continuous (fun q : Fin 3 → ℝ => ∑ j : Fin 3, (q j) ^ 2) := by
      refine continuous_finset_sum _ fun j _ => ?_
      exact (continuous_apply j).pow 2
    simpa using hcont.tendsto 0
  have hle : ∀ q : Fin 3 → ℝ, ∀ x : (ymK0PosSymOp Nc g fabc).dom,
      quadForm (kFiberCrossOp Nc g fabc q) x ≤
        (∑ j : Fin 3, (q j) ^ 2) * quadForm (kFiberCoordOp Nc g fabc) x :=
    fun q x => kFiberCrossOp_quadForm_le_coord_core Nc g fabc q x
  have hbase := tendsto_friedrichsResolvent_of_dominated_posSquarePerturb
    (ymK0PosSymOp Nc g fabc)
    (kFiberCoordOp Nc g fabc)
    (kFiberCoordOp_sym Nc g fabc) (kFiberCoordOp_nonneg Nc g fabc)
    (ymK0_shiftRange_dense Nc g fabc)
    (fun q => kFiberCrossOp Nc g fabc q)
    (fun q => kFiberCrossOp_sym Nc g fabc q)
    (fun q => kFiberCrossOp_nonneg Nc g fabc q)
    (fun q => ∑ j : Fin 3, (q j) ^ 2)
    (fun q => Finset.sum_nonneg fun j _ => sq_nonneg (q j)) hle hc u
  have hbase' : Tendsto (fun q : Fin 3 → ℝ =>
      friedrichsResolvent (ymK0FiberPosSymOp Nc g fabc q 1) u)
      (𝓝 0) (𝓝 (friedrichsResolvent (ymK0PosSymOp Nc g fabc) u)) := hbase
  have hfun : ∀ q : Fin 3 → ℝ,
      friedrichsResolvent (ymK0FiberPosSymOp Nc g fabc q 1) u =
        friedrichsResolvent (ymK0FiberModelPosSymOp Nc g fabc q) u := by
    intro q
    have hq : (fun j : Fin 3 => (1 : ℝ) * q j) = q := by
      funext j; simp
    rw [ymK0FiberPosSymOp_eq_fiberModelPosSymOp Nc g fabc q 1, hq]
  refine Filter.Tendsto.congr
    (f₁ := fun q : Fin 3 → ℝ =>
      friedrichsResolvent (ymK0FiberPosSymOp Nc g fabc q 1) u)
    (f₂ := fun q : Fin 3 → ℝ =>
      friedrichsResolvent (ymK0FiberModelPosSymOp Nc g fabc q) u)
    (fun q => hfun q) hbase'

/-- **`SU(2)` full-momentum strong-resolvent continuity at `q = 0`** on `L²(ℝ⁹)`. -/
theorem su2_ymK0_fiberModel_strong_resolvent_continuity_momentum
    {g : ℝ} (u : L2d (3 * 3)) :
    Tendsto (fun q : Fin 3 → ℝ =>
      friedrichsResolvent (ymK0FiberModelPosSymOp 3 g su2K0Fabc q) u)
      (𝓝 0) (𝓝 (friedrichsResolvent (ymK0PosSymOp 3 g su2K0Fabc) u)) :=
  ymK0_fiberModel_strong_resolvent_continuity_momentum 3 g su2K0Fabc u

/-- The cross-potential perturbation at `t = 0` is the unperturbed `k = 0` operator. -/
theorem ymK0FiberPosSymOp_zero (Nc : ℕ) (g : ℝ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) (q : Fin 3 → ℝ) :
    ymK0FiberPosSymOp Nc g fabc q 0 = ymK0PosSymOp Nc g fabc := by
  let P := ymK0PosSymOp Nc g fabc
  let Q := ymK0FiberPosSymOp Nc g fabc q 0
  have hdom : P.dom = Q.dom := rfl
  have hop : P.op = Q.op := by
    simp [P, Q, ymK0FiberPosSymOp, posSquarePerturb]
  exact (posSymOp_eq_of_heq_op hdom (heq_of_eq hop)).symm

/-- **The fixed-momentum fibre model at zero momentum is the `k = 0` model.**  The fresh
momentum cross potential vanishes at `q = 0`, so the fibre positive symmetric operator
coincides with `ymK0PosSymOp`. -/
theorem ymK0FiberModelPosSymOp_zero_eq (Nc : ℕ) (g : ℝ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) :
    ymK0FiberModelPosSymOp Nc g fabc (fun _ => 0) =
      ymK0PosSymOp Nc g fabc := by
  have h := ymK0FiberPosSymOp_eq_fiberModelPosSymOp Nc g fabc (fun _ => 0) 0
  have hfun : (fun j : Fin 3 => (0 : ℝ) * (fun _ : Fin 3 => (0 : ℝ)) j) =
      (fun _ : Fin 3 => (0 : ℝ)) := by
    funext j
    simp
  rw [hfun] at h
  exact h.symm.trans (ymK0FiberPosSymOp_zero Nc g fabc (fun _ => 0))

/-- The fibre model and the `k = 0` model have the same inner operator at `q = 0`. -/
theorem ymK0FiberModel_zero_innerHam_eq (Nc : ℕ) (g : ℝ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) :
    (ymK0FiberModel Nc g fabc (fun _ => 0)).innerHam =
      (ymK0Model Nc g fabc).innerHam := by
  have h := ymK0FiberPosSymOp_op_eq Nc g fabc (fun _ => 0) 0
  have hfun : (fun j : Fin 3 => (0 : ℝ) * (fun _ : Fin 3 => (0 : ℝ)) j) =
      (fun _ : Fin 3 => (0 : ℝ)) := by
    funext j
    simp
  rw [hfun] at h
  simpa [ymK0FiberPosSymOp, posSquarePerturb, ymK0FiberModelPosSymOp,
    ymK0PosSymOp] using h.symm

/-- The fibre model Friedrichs resolvent at `q = 0` is the `k = 0` resolvent. -/
theorem ymK0FiberModel_zero_friedrichsResolvent_eq (Nc : ℕ) (g : ℝ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) :
    friedrichsResolvent (ymK0FiberModelPosSymOp Nc g fabc (fun _ => 0)) =
      friedrichsResolvent (ymK0PosSymOp Nc g fabc) :=
  congrArg friedrichsResolvent (ymK0FiberModelPosSymOp_zero_eq Nc g fabc)

/-- **`SU(2)` fibre model at zero momentum equals the `k = 0` model.** -/
theorem su2_ymK0FiberModelPosSymOp_zero_eq {g : ℝ} :
    ymK0FiberModelPosSymOp 3 g su2K0Fabc (fun _ => 0) =
      ymK0PosSymOp 3 g su2K0Fabc :=
  ymK0FiberModelPosSymOp_zero_eq 3 g su2K0Fabc

/-- **`SU(2)` fibre model Friedrichs resolvent at zero momentum equals the `k = 0`
resolvent.** -/
theorem su2_ymK0FiberModel_zero_friedrichsResolvent_eq {g : ℝ} :
    friedrichsResolvent (ymK0FiberModelPosSymOp 3 g su2K0Fabc (fun _ => 0)) =
      friedrichsResolvent (ymK0PosSymOp 3 g su2K0Fabc) :=
  ymK0FiberModel_zero_friedrichsResolvent_eq 3 g su2K0Fabc

/-- The zero-momentum fibre model and the `k = 0` model have the same inner
essential-self-adjointness statement. -/
theorem ymK0FiberModel_zero_inner_esa (Nc : ℕ) (g : ℝ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) :
    EssentiallySelfAdjointOn (polyGaussCore (d := 3 * Nc))
      (ymK0FiberModel Nc g fabc (fun _ => 0)).innerHam := by
  rw [ymK0FiberModel_zero_innerHam_eq]
  exact ymK0_inner_esa Nc g fabc

/-- The zero-momentum fibre model and the `k = 0` model have the same outer Fock
Hamiltonian. -/
theorem ymK0FiberModel_zero_outerHam_eq (Nc : ℕ) (g : ℝ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) :
    (ymK0FiberModel Nc g fabc (fun _ => 0)).outerHam =
      (ymK0Model Nc g fabc).outerHam := by
  simp only [Model.outerHam]
  rw [ymK0FiberModel_zero_innerHam_eq]

/-- The zero-momentum fibre model and the `k = 0` model have the same outer Fock
essential-self-adjointness statement. -/
theorem ymK0FiberModel_zero_outer_esa (Nc : ℕ) (g : ℝ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) :
    EssentiallySelfAdjointOn
      (FockStatistics.hbosonicFockDom (L2dSpace (3 * Nc)) polyGaussCore)
      (ymK0FiberModel Nc g fabc (fun _ => 0)).outerHam := by
  rw [ymK0FiberModel_zero_outerHam_eq]
  exact ymK0_outer_esa Nc g fabc

/-- **`SU(2)` zero-momentum fibre inner essential self-adjointness** on `L²(ℝ⁹)`. -/
theorem su2_ymK0FiberModel_zero_inner_esa {g : ℝ} :
    EssentiallySelfAdjointOn (polyGaussCore (d := 3 * 3))
      (ymK0FiberModel 3 g su2K0Fabc (fun _ => 0)).innerHam :=
  ymK0FiberModel_zero_inner_esa 3 g su2K0Fabc

/-- **`SU(2)` zero-momentum fibre outer Fock Hamiltonian equals the `k = 0` outer
Hamiltonian.** -/
theorem su2_ymK0FiberModel_zero_outerHam_eq {g : ℝ} :
    (ymK0FiberModel 3 g su2K0Fabc (fun _ => 0)).outerHam =
      (ymK0Model 3 g su2K0Fabc).outerHam :=
  ymK0FiberModel_zero_outerHam_eq 3 g su2K0Fabc

/-- **`SU(2)` zero-momentum fibre outer essential self-adjointness** on the bosonic
Fock space over `L²(ℝ⁹)`. -/
theorem su2_ymK0FiberModel_zero_outer_esa {g : ℝ} :
    EssentiallySelfAdjointOn
      (FockStatistics.hbosonicFockDom (L2dSpace (3 * 3)) polyGaussCore)
      (ymK0FiberModel 3 g su2K0Fabc (fun _ => 0)).outerHam :=
  ymK0FiberModel_zero_outer_esa 3 g su2K0Fabc

/-- **The fixed-momentum fibre model's own Friedrichs resolvent converges strongly to
the `k = 0` resolvent** along every fixed momentum direction. -/
theorem ymK0_fiberModel_op_strong_resolvent_continuity (Nc : ℕ) (g : ℝ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) (q : Fin 3 → ℝ) (u : L2d (3 * Nc)) :
    Tendsto (fun t : ℝ => friedrichsResolvent
        (ymK0FiberModelPosSymOp Nc g fabc (fun j => t * q j)) u)
      (𝓝 0) (𝓝 (friedrichsResolvent (ymK0PosSymOp Nc g fabc) u)) := by
  have hfun : (fun t : ℝ => friedrichsResolvent
        (ymK0FiberModelPosSymOp Nc g fabc (fun j => t * q j)) u) =
      (fun t : ℝ => friedrichsResolvent (ymK0FiberPosSymOp Nc g fabc q t) u) := by
    funext t
    rw [ymK0FiberPosSymOp_eq_fiberModelPosSymOp]
  rw [hfun]
  exact ymK0_fiberModel_strong_resolvent_continuity Nc g fabc q u

/-- **`SU(2)` version of the fibre model's own strong-resolvent continuity** on
`L²(ℝ⁹)`. -/
theorem su2_ymK0_fiberModel_op_strong_resolvent_continuity {g : ℝ}
    (q : Fin 3 → ℝ) (u : L2d (3 * 3)) :
    Tendsto (fun t : ℝ => friedrichsResolvent
        (ymK0FiberModelPosSymOp 3 g su2K0Fabc (fun j => t * q j)) u)
      (𝓝 0) (𝓝 (friedrichsResolvent (ymK0PosSymOp 3 g su2K0Fabc) u)) :=
  ymK0_fiberModel_op_strong_resolvent_continuity 3 g su2K0Fabc q u

private lemma kFiberCrossForm_eq_sum_basis (Nc : ℕ) (q : Fin 3 → ℝ)
    (i : Fin 3) (a : Fin Nc) :
    kFiberCrossForm Nc q i a =
      ∑ j : Fin 3, (q j : ℂ) •
        (∑ l : Fin 3, ((levi i j l : ℝ) : ℂ) • X (ymK0Coord Nc l a)) := by
  unfold kFiberCrossForm
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [smul_smul]
  congr 1
  push_cast
  ring

set_option maxHeartbeats 4000000 in
private noncomputable def kFiberCrossBasisOp (Nc : ℕ) (i : Fin 3) (a : Fin Nc)
    (j : Fin 3) : polyGaussCore (d := 3 * Nc) →ₗ[ℂ] polyGaussCore (d := 3 * Nc) :=
  (coreRepPoly (3 * Nc)).op
    (mulOp (∑ l : Fin 3, ((levi i j l : ℝ) : ℂ) • X (ymK0Coord Nc l a)))

set_option maxHeartbeats 4000000 in
private lemma kFiberCrossMul_basis_expansion (Nc : ℕ) (q : Fin 3 → ℝ)
    (i : Fin 3) (a : Fin Nc) (y : polyGaussCore (d := 3 * Nc)) :
    (coreRepPoly (3 * Nc)).op (mulOp (kFiberCrossForm Nc q i a)) y =
      ∑ j : Fin 3, (q j : ℂ) • kFiberCrossBasisOp Nc i a j y := by
  let Φ := coreRepPoly (3 * Nc)
  let p : MvPolynomial (Fin (3 * Nc)) ℂ := Φ.equiv.symm y
  let F : Fin 3 → MvPolynomial (Fin (3 * Nc)) ℂ := fun j =>
    ∑ l : Fin 3, ((levi i j l : ℝ) : ℂ) • X (ymK0Coord Nc l a)
  have hform : kFiberCrossForm Nc q i a = ∑ j : Fin 3, (q j : ℂ) • F j :=
    kFiberCrossForm_eq_sum_basis Nc q i a
  change Φ.equiv (mulOp (kFiberCrossForm Nc q i a) p) =
    ∑ j : Fin 3, (q j : ℂ) • Φ.equiv (mulOp (F j) p)
  rw [hform]
  have hmul : ∀ r : MvPolynomial (Fin (3 * Nc)) ℂ,
      mulOp (∑ j : Fin 3, (q j : ℂ) • F j) r =
        ∑ j : Fin 3, (q j : ℂ) • mulOp (F j) r := by
    intro r
    simp only [mulOp_apply, Finset.sum_mul, Algebra.smul_mul_assoc]
  rw [hmul, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul]

private lemma continuous_kFiberCrossMul_apply (Nc : ℕ) (i : Fin 3) (a : Fin Nc)
    (y : polyGaussCore (d := 3 * Nc)) :
    Continuous (fun q : Fin 3 → ℝ =>
      (coreRepPoly (3 * Nc)).op (mulOp (kFiberCrossForm Nc q i a)) y) := by
  have hrep : (fun q : Fin 3 → ℝ =>
      (coreRepPoly (3 * Nc)).op (mulOp (kFiberCrossForm Nc q i a)) y) =
      fun q : Fin 3 → ℝ => ∑ j : Fin 3, (q j : ℂ) • kFiberCrossBasisOp Nc i a j y := by
    funext q
    exact kFiberCrossMul_basis_expansion Nc q i a y
  rw [hrep]
  refine continuous_finset_sum _ fun j _ => ?_
  have hq : Continuous (fun q : Fin 3 → ℝ => (q j : ℂ)) :=
    Complex.continuous_ofReal.comp (continuous_apply j)
  exact hq.smul continuous_const

set_option maxHeartbeats 4000000 in
private lemma continuous_kFiberCrossOp_apply (Nc : ℕ) (g : ℝ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ)
    (x : (ymK0PosSymOp Nc g fabc).dom) :
    Continuous (fun q : Fin 3 → ℝ => kFiberCrossOp Nc g fabc q x) := by
  let Φ := coreRepPoly (3 * Nc)
  let B : (Fin 3 → ℝ) → Fin (3 * Nc) → polyGaussCore (d := 3 * Nc) →ₗ[ℂ]
      polyGaussCore (d := 3 * Nc) := fun q r =>
    Φ.op (mulOp (kFiberCrossForm Nc q
      (finProdFinEquiv.symm r).1 (finProdFinEquiv.symm r).2))
  let B0 : Fin (3 * Nc) → Fin 3 → polyGaussCore (d := 3 * Nc) →ₗ[ℂ]
      polyGaussCore (d := 3 * Nc) := fun r j =>
    kFiberCrossBasisOp Nc (finProdFinEquiv.symm r).1
      (finProdFinEquiv.symm r).2 j
  have hrep : (fun q : Fin 3 → ℝ => kFiberCrossOp Nc g fabc q x) =
      fun q : Fin 3 → ℝ => ((1 / 2 : ℝ) : ℂ) •
        ∑ r : Fin (3 * Nc),
          ((B q r (B q r x) : polyGaussCore (d := 3 * Nc)) : L2d (3 * Nc)) := by
    funext q
    unfold kFiberCrossOp
    rw [weylOp_apply]
    simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_add]
    rfl
  rw [hrep]
  have hsum : Continuous (fun q : Fin 3 → ℝ =>
      ∑ r : Fin (3 * Nc),
        ((B q r (B q r x) : polyGaussCore (d := 3 * Nc)) : L2d (3 * Nc))) := by
    refine continuous_finset_sum _ fun r _ => ?_
    have hterm : (fun q : Fin 3 → ℝ => B q r (B q r x)) =
        fun q : Fin 3 → ℝ => ∑ j : Fin 3, ∑ k : Fin 3,
          ((q j : ℂ) * (q k : ℂ)) • B0 r j (B0 r k x) := by
      funext q
      have h1 := kFiberCrossMul_basis_expansion Nc q
        (finProdFinEquiv.symm r).1 (finProdFinEquiv.symm r).2 (B q r x)
      have h2 := kFiberCrossMul_basis_expansion Nc q
        (finProdFinEquiv.symm r).1 (finProdFinEquiv.symm r).2 x
      change B q r (B q r x) = _
      rw [h1]
      refine Finset.sum_congr rfl fun j _ => ?_
      change (q j : ℂ) • B0 r j (B q r x) = _
      rw [h2]
      have hlin : B0 r j (∑ k : Fin 3, (q k : ℂ) • B0 r k x) =
          ∑ k : Fin 3, (q k : ℂ) • B0 r j (B0 r k x) := by
        simp
      rw [hlin, Finset.smul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [smul_smul]
    have hcont : Continuous (fun q : Fin 3 → ℝ => B q r (B q r x)) := by
      rw [hterm]
      refine continuous_finset_sum _ fun j _ => continuous_finset_sum _ fun k _ => ?_
      have hj : Continuous (fun q : Fin 3 → ℝ => (q j : ℂ)) :=
        Complex.continuous_ofReal.comp (continuous_apply j)
      have hk : Continuous (fun q : Fin 3 → ℝ => (q k : ℂ)) :=
        Complex.continuous_ofReal.comp (continuous_apply k)
      exact (hj.mul hk).smul continuous_const
    exact continuous_subtype_val.comp hcont
  exact continuous_const.smul hsum

set_option maxHeartbeats 4000000 in
private lemma kFiberCrossOp_zero_apply (Nc : ℕ) (g : ℝ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ)
    (x : polyGaussCore (d := 3 * Nc)) :
    kFiberCrossOp Nc g fabc (0 : Fin 3 → ℝ) x = 0 := by
  have hform : ∀ (i : Fin 3) (a : Fin Nc),
      kFiberCrossForm Nc (0 : Fin 3 → ℝ) i a = 0 := by
    intro i a
    unfold kFiberCrossForm
    simp
  unfold kFiberCrossOp
  rw [weylOp_apply]
  simp [hform]
  change (3 * Nc) •
    ((coreRepPoly (3 * Nc)).equiv
      ((mulOp (0 : MvPolynomial (Fin (3 * Nc)) ℂ))
        ((coreRepPoly (3 * Nc)).equiv.symm
          ((coreRepPoly (3 * Nc)).equiv
            ((mulOp (0 : MvPolynomial (Fin (3 * Nc)) ℂ))
              ((coreRepPoly (3 * Nc)).equiv.symm x))))) : L2d (3 * Nc)) = 0
  simp [mulOp_apply]

set_option maxHeartbeats 1000000 in
/-- **Strong resolvent continuity in every momentum direction.**  For all momenta `q → 0`
in `ℝ³` (not only along one scaled direction), the fixed-momentum fibre operator `h(q, A)`
has strongly convergent Friedrichs resolvent to the `k = 0` core resolvent. -/
theorem ymK0_fiberModel_strong_resolvent_continuity_all_directions
    (Nc : ℕ) (g : ℝ) (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) (u : L2d (3 * Nc)) :
    Tendsto (fun q : Fin 3 → ℝ => friedrichsResolvent
        (ymK0FiberPosSymOp Nc g fabc q 1) u)
      (𝓝 0) (𝓝 (friedrichsResolvent (ymK0PosSymOp Nc g fabc) u)) := by
  refine tendsto_friedrichsResolvent_posPerturb
    (P := ymK0PosSymOp Nc g fabc)
    (W := fun q : Fin 3 → ℝ => kFiberCrossOp Nc g fabc q)
    (fun q => kFiberCrossOp_sym Nc g fabc q)
    (fun q => kFiberCrossOp_nonneg Nc g fabc q) ?_ (ymK0_shiftRange_dense Nc g fabc) u
  intro x
  have hcont := (continuous_kFiberCrossOp_apply Nc g fabc x).tendsto (0 : Fin 3 → ℝ)
  have h0 := kFiberCrossOp_zero_apply Nc g fabc x
  simpa [h0] using hcont

set_option maxHeartbeats 1000000 in
/-- The fixed-momentum fibre model's own Friedrichs resolvent converges strongly to the
`k = 0` resolvent as the full momentum vector `q → 0`. -/
theorem ymK0_fiberModel_op_strong_resolvent_continuity_all_directions
    (Nc : ℕ) (g : ℝ) (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) (u : L2d (3 * Nc)) :
    Tendsto (fun q : Fin 3 → ℝ => friedrichsResolvent
        (ymK0FiberModelPosSymOp Nc g fabc q) u)
      (𝓝 0) (𝓝 (friedrichsResolvent (ymK0PosSymOp Nc g fabc) u)) := by
  have hfun : (fun q : Fin 3 → ℝ => friedrichsResolvent
      (ymK0FiberModelPosSymOp Nc g fabc q) u) =
      fun q : Fin 3 → ℝ => friedrichsResolvent
        (ymK0FiberPosSymOp Nc g fabc q 1) u := by
    funext q
    have h := ymK0FiberPosSymOp_eq_fiberModelPosSymOp Nc g fabc q 1
    have hq : (fun j : Fin 3 => (1 : ℝ) * q j) = q := by funext j; ring
    rw [h, hq]
  rw [hfun]
  exact ymK0_fiberModel_strong_resolvent_continuity_all_directions Nc g fabc u

/-- `SU(2)` specialization of all-direction momentum strong-resolvent continuity. -/
theorem su2_ymK0_fiberModel_strong_resolvent_continuity_all_directions
    {g : ℝ} (u : L2d (3 * 3)) :
    Tendsto (fun q : Fin 3 → ℝ => friedrichsResolvent
        (ymK0FiberPosSymOp 3 g su2K0Fabc q 1) u)
      (𝓝 0) (𝓝 (friedrichsResolvent (ymK0PosSymOp 3 g su2K0Fabc) u)) :=
  ymK0_fiberModel_strong_resolvent_continuity_all_directions 3 g su2K0Fabc u


/-- **Each fixed-momentum fibre model inherits the positive inner form gap.**  The
fibre energy is the `k = 0` energy plus the nonnegative cross potential, so the `k = 0`
floor `ymMomContGap` applies to every fixed momentum vector `q`. -/
theorem ymK0FiberModel_inner_gap (Nc : ℕ) {g : ℝ} (hg : g ≠ 0)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) {a b c : Fin Nc}
    (hfabc : fabc a b c ≠ fabc a c b) (q : Fin 3 → ℝ)
    (x : polyGaussCore (d := 3 * Nc)) :
    ymMomContGap g fabc a b c * ‖(x : L2d (3 * Nc))‖ ^ 2 ≤
      quadForm (ymK0FiberModel Nc g fabc q).innerHam x := by
  let p := (coreRepPoly (3 * Nc)).equiv.symm x
  have hp : (x : L2d (3 * Nc)) = pgLp p := by
    simpa [p] using (coreRepPoly (3 * Nc)).coe_symm x
  have hx : x = ⟨pgLp p, pgLp_mem_core p⟩ := Subtype.ext hp
  rw [hx, ymK0FiberModel_quadForm_eq]
  have hgap := ymK0_inner_gap Nc hg fabc hfabc ⟨pgLp p, pgLp_mem_core p⟩
  have hcross : 0 ≤ (1 / 2 : ℝ) * ∑ i : Fin 3, ∑ a : Fin Nc,
      ‖pgLp (mulOp (kFiberCrossForm Nc q i a) p)‖ ^ 2 := by positivity
  linarith

/-- The fibre model's bundled positive symmetric operator inherits the inner gap. -/
theorem ymK0FiberModelPosSymOp_inner_gap (Nc : ℕ) {g : ℝ} (hg : g ≠ 0)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) {a b c : Fin Nc}
    (hfabc : fabc a b c ≠ fabc a c b) (q : Fin 3 → ℝ)
    (x : (ymK0FiberModelPosSymOp Nc g fabc q).dom) :
    ymMomContGap g fabc a b c * ‖(x : L2d (3 * Nc))‖ ^ 2 ≤
      quadForm (ymK0FiberModelPosSymOp Nc g fabc q).op x := by
  simpa [ymK0FiberModelPosSymOp] using
    ymK0FiberModel_inner_gap Nc hg fabc hfabc q x

/-- The cross-potential fibre operator `ymK0FiberPosSymOp` inherits the inner gap at
every scale `t`. -/
theorem ymK0FiberPosSymOp_inner_gap (Nc : ℕ) {g : ℝ} (hg : g ≠ 0)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) {a b c : Fin Nc}
    (hfabc : fabc a b c ≠ fabc a c b) (q : Fin 3 → ℝ) (t : ℝ)
    (x : (ymK0FiberPosSymOp Nc g fabc q t).dom) :
    ymMomContGap g fabc a b c * ‖(x : L2d (3 * Nc))‖ ^ 2 ≤
      quadForm (ymK0FiberPosSymOp Nc g fabc q t).op x := by
  have hop : (ymK0FiberPosSymOp Nc g fabc q t).op =
      (ymK0FiberModelPosSymOp Nc g fabc (fun j => t * q j)).op :=
    ymK0FiberPosSymOp_op_eq Nc g fabc q t
  rw [hop]
  exact ymK0FiberModelPosSymOp_inner_gap Nc hg fabc hfabc (fun j => t * q j) x

/-- The Gauss–polynomial core is dense for the fibre model operator. -/
theorem ymK0FiberModelPosSymOp_dense (Nc : ℕ) (g : ℝ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) (q : Fin 3 → ℝ) :
    Dense ((ymK0FiberModelPosSymOp Nc g fabc q).dom : Set (L2d (3 * Nc))) := by
  simpa [ymK0FiberModelPosSymOp] using polyGaussCore_dense (d := 3 * Nc)

/-- The bundled Friedrichs self-adjoint realization of the fixed-momentum fibre model. -/
noncomputable def ymK0FiberModelFriedrichsUSA (Nc : ℕ) (g : ℝ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) (q : Fin 3 → ℝ) :
    UnboundedSelfAdjoint (L2d (3 * Nc)) :=
  friedrichsUSA (Hs := L2dSpace (3 * Nc)) (ymK0FiberModelPosSymOp Nc g fabc q)
    (ymK0FiberModelPosSymOp_dense Nc g fabc q)

/-- The zero-momentum fibre Friedrichs operator and the `k = 0` Friedrichs operator
have the same domain. -/
theorem ymK0FiberModel_zero_friedrichs_domain_eq (Nc : ℕ) (g : ℝ)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) :
    (ymK0FiberModelFriedrichsUSA Nc g fabc (fun _ => 0)).domain =
      (ymK0InnerFriedrichsUSA Nc g fabc).domain := by
  simp only [ymK0FiberModelFriedrichsUSA, ymK0InnerFriedrichsUSA, friedrichsUSA_domain,
    friedrichsDomain]
  rw [ymK0FiberModel_zero_friedrichsResolvent_eq]

/-- **`SU(2)` zero-momentum fibre Friedrichs domain equals the `k = 0` domain.** -/
theorem su2_ymK0FiberModel_zero_friedrichs_domain_eq {g : ℝ} :
    (ymK0FiberModelFriedrichsUSA 3 g su2K0Fabc (fun _ => 0)).domain =
      (ymK0InnerFriedrichsUSA 3 g su2K0Fabc).domain :=
  ymK0FiberModel_zero_friedrichs_domain_eq 3 g su2K0Fabc

/-- **`SU(2)` zero-momentum fibre Friedrichs operator equals the `k = 0` inner
Friedrichs operator.** -/
theorem su2_ymK0FiberModel_zero_friedrichsUSA_eq {g : ℝ} :
    ymK0FiberModelFriedrichsUSA 3 g su2K0Fabc (fun _ => 0) =
      ymK0InnerFriedrichsUSA 3 g su2K0Fabc := by
  unfold ymK0FiberModelFriedrichsUSA ymK0InnerFriedrichsUSA
  simp only [su2_ymK0FiberModelPosSymOp_zero_eq]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
-- Unfolding the bundled fibre resolvent inside the transport statement is slow.
/-- **`SU(2)` zero-momentum fibre excited resolvent bound under positivity improving**
on `L²(ℝ⁹)` for every `g ≠ 0`.  At `q = 0` the fibre model has the `k = 0` inner
domain and resolvent, so positivity improving of the fibre resolvent yields a unit top
ground vector `ψ` and `δ > 0` such that the fibre resolvent is a contraction with
explicit constant `1 / (μ + δ + 1)` on `ψ⊥`, in operator-norm and numerical-range
form. -/
theorem su2_ymK0FiberModel_zero_excited_resolvent_bound_of_positivityImproving
    {g : ℝ} (hg : g ≠ 0)
    (hRpos : ∀ f : L2d (3 * 3), L2Nonnegative f → f ≠ 0 →
      L2StrictlyPositive ((friedrichsResolvent
        (ymK0FiberModelPosSymOp 3 g su2K0Fabc (fun _ => 0))) f)) :
    ∃ ψ : (ymK0FiberModelFriedrichsUSA 3 g su2K0Fabc (fun _ => 0)).domain, ∃ δ > 0,
      ‖(ψ : L2d (3 * 3))‖ = 1 ∧
      (ymK0FiberModelFriedrichsUSA 3 g su2K0Fabc (fun _ => 0)).op ψ =
        (((‖friedrichsResolvent
          (ymK0FiberModelPosSymOp 3 g su2K0Fabc (fun _ => 0))‖⁻¹ - 1 : ℝ) : ℂ)) •
          (ψ : L2d (3 * 3)) ∧
      ∀ u : L2d (3 * 3),
        inner ℂ (ψ : L2d (3 * 3)) u = 0 →
          ‖friedrichsResolvent
              (ymK0FiberModelPosSymOp 3 g su2K0Fabc (fun _ => 0)) u‖ ≤
            (1 / ((‖friedrichsResolvent
              (ymK0FiberModelPosSymOp 3 g su2K0Fabc (fun _ => 0))‖⁻¹ - 1) + δ + 1)) *
                ‖u‖ ∧
          (inner ℂ u (friedrichsResolvent
              (ymK0FiberModelPosSymOp 3 g su2K0Fabc (fun _ => 0)) u)).re ≤
            (1 / ((‖friedrichsResolvent
              (ymK0FiberModelPosSymOp 3 g su2K0Fabc (fun _ => 0))‖⁻¹ - 1) + δ + 1)) *
                ‖u‖ ^ 2 := by
  let F := ymK0FiberModelFriedrichsUSA 3 g su2K0Fabc (fun _ => 0)
  let I := ymK0InnerFriedrichsUSA 3 g su2K0Fabc
  let PF := ymK0FiberModelPosSymOp 3 g su2K0Fabc (fun _ => 0)
  let PI := ymK0PosSymOp 3 g su2K0Fabc
  have hF : F = I := su2_ymK0FiberModel_zero_friedrichsUSA_eq
  have hPF : PF = PI := su2_ymK0FiberModelPosSymOp_zero_eq
  have hres : friedrichsResolvent PF = friedrichsResolvent PI :=
    congrArg friedrichsResolvent hPF
  have hRpos' : ∀ f : L2d (3 * 3), L2Nonnegative f → f ≠ 0 →
      L2StrictlyPositive ((friedrichsResolvent PI) f) := by
    intro f hf hne
    rw [← su2_ymK0FiberModel_zero_friedrichsResolvent_eq]
    exact hRpos f hf hne
  obtain ⟨ψ, δ, hδ, hψnorm, hψeig, hbound⟩ :=
    su2_ymK0Inner_excited_resolvent_bound_of_positivityImproving (g := g) hg hRpos'
  let P := ymK0FiberModelPosSymOp 3 g su2K0Fabc (fun _ => 0)
  let Q := ymK0PosSymOp 3 g su2K0Fabc
  let F := ymK0FiberModelFriedrichsUSA 3 g su2K0Fabc (fun _ => 0)
  let A := ymK0InnerFriedrichsUSA 3 g su2K0Fabc
  have hR : friedrichsResolvent P = friedrichsResolvent Q :=
    su2_ymK0FiberModel_zero_friedrichsResolvent_eq (g := g)
  have hψmem : (ψ : L2d (3 * 3)) ∈ F.domain := by
    have hdom : F.domain = A.domain :=
      su2_ymK0FiberModel_zero_friedrichs_domain_eq (g := g)
    rw [hdom]
    exact ψ.2
  let ψF : F.domain := ⟨(ψ : L2d (3 * 3)), hψmem⟩
  have hpre_eq : preim (friedrichsResolvent P) ψF =
      preim (friedrichsResolvent Q) ψ := by
    apply friedrichsResolvent_injective Q (ymK0PosSymOp_dense 3 g su2K0Fabc)
    calc friedrichsResolvent Q (preim (friedrichsResolvent P) ψF)
        = friedrichsResolvent P (preim (friedrichsResolvent P) ψF) :=
          congrArg (fun T : L2d (3 * 3) →L[ℂ] L2d (3 * 3) =>
            T (preim (friedrichsResolvent P) ψF)) hR.symm
      _ = (ψF : L2d (3 * 3)) := preim_spec (friedrichsResolvent P) ψF
      _ = (ψ : L2d (3 * 3)) := rfl
      _ = friedrichsResolvent Q (preim (friedrichsResolvent Q) ψ) :=
          (preim_spec (friedrichsResolvent Q) ψ).symm
  have hop : F.op ψF = A.op ψ := by
    have hFop : F.op ψF =
        preim (friedrichsResolvent P) ψF - (1 : ℂ) • (ψF : L2d (3 * 3)) := by
      change friedrichsOp P (ymK0FiberModelPosSymOp_dense 3 g su2K0Fabc
        (fun _ => 0)) ψF = _
      rw [friedrichsOp_apply]
      norm_num
    have hAop : A.op ψ =
        preim (friedrichsResolvent Q) ψ - (1 : ℂ) • (ψ : L2d (3 * 3)) := by
      change friedrichsOp Q (ymK0PosSymOp_dense 3 g su2K0Fabc) ψ = _
      rw [friedrichsOp_apply]
      norm_num
    calc F.op ψF
        = preim (friedrichsResolvent P) ψF - (1 : ℂ) • (ψF : L2d (3 * 3)) := hFop
      _ = preim (friedrichsResolvent Q) ψ - (1 : ℂ) • (ψ : L2d (3 * 3)) := by
          rw [hpre_eq]
      _ = A.op ψ := hAop.symm
  refine ⟨ψF, δ, hδ, ?_, ?_, ?_⟩
  · change ‖(ψ : L2d (3 * 3))‖ = 1
    exact hψnorm
  · rw [hR]
    calc F.op ψF = A.op ψ := hop
      _ = (((‖friedrichsResolvent Q‖⁻¹ - 1 : ℝ) : ℂ)) • (ψ : L2d (3 * 3)) := hψeig
  · intro u horth
    have horth' : inner ℂ (ψ : L2d (3 * 3)) u = 0 := horth
    have hb := hbound u horth'
    rw [hR]
    exact hb

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
-- Unfolding the bundled fibre resolvent inside the transport lemma is slow.
/-- **Explicit operator comparison for the zero-momentum fibre Friedrichs operator.**
The zero-momentum fibre operator `F = ymK0FiberModelFriedrichsUSA 3 g su2K0Fabc 0` and
the `k = 0` inner operator agree on domain vectors with the same ambient image. -/
theorem su2_ymK0FiberModel_zero_friedrichsOp_eq_of_coe {g : ℝ}
    (yF : (ymK0FiberModelFriedrichsUSA 3 g su2K0Fabc (fun _ => 0)).domain)
    (y : (ymK0InnerFriedrichsUSA 3 g su2K0Fabc).domain)
    (hy : (yF : L2d (3 * 3)) = (y : L2d (3 * 3))) :
    (ymK0FiberModelFriedrichsUSA 3 g su2K0Fabc (fun _ => 0)).op yF =
      (ymK0InnerFriedrichsUSA 3 g su2K0Fabc).op y := by
  let P := ymK0FiberModelPosSymOp 3 g su2K0Fabc (fun _ => 0)
  let Q := ymK0PosSymOp 3 g su2K0Fabc
  let F := ymK0FiberModelFriedrichsUSA 3 g su2K0Fabc (fun _ => 0)
  let A := ymK0InnerFriedrichsUSA 3 g su2K0Fabc
  have hR : friedrichsResolvent P = friedrichsResolvent Q :=
    su2_ymK0FiberModel_zero_friedrichsResolvent_eq (g := g)
  have hpre_eq : preim (friedrichsResolvent P) yF =
      preim (friedrichsResolvent Q) y := by
    apply friedrichsResolvent_injective Q (ymK0PosSymOp_dense 3 g su2K0Fabc)
    calc friedrichsResolvent Q (preim (friedrichsResolvent P) yF)
        = friedrichsResolvent P (preim (friedrichsResolvent P) yF) :=
          congrArg (fun T : L2d (3 * 3) →L[ℂ] L2d (3 * 3) =>
            T (preim (friedrichsResolvent P) yF)) hR.symm
      _ = (yF : L2d (3 * 3)) := preim_spec (friedrichsResolvent P) yF
      _ = (y : L2d (3 * 3)) := hy
      _ = friedrichsResolvent Q (preim (friedrichsResolvent Q) y) :=
          (preim_spec (friedrichsResolvent Q) y).symm
  have hFop : F.op yF =
      preim (friedrichsResolvent P) yF - (1 : ℂ) • (yF : L2d (3 * 3)) := by
    change friedrichsOp P (ymK0FiberModelPosSymOp_dense 3 g su2K0Fabc
      (fun _ => 0)) yF = _
    rw [friedrichsOp_apply]
    norm_num
  have hAop : A.op y =
      preim (friedrichsResolvent Q) y - (1 : ℂ) • (y : L2d (3 * 3)) := by
    change friedrichsOp Q (ymK0PosSymOp_dense 3 g su2K0Fabc) y = _
    rw [friedrichsOp_apply]
    norm_num
  rw [hFop, hAop, hpre_eq, hy]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
-- Unfolding the bundled fibre operator inside the transport is slow.
/-- **`SU(2)` zero-momentum fibre excited form gap under positivity improving** on
`L²(ℝ⁹)` for every `g ≠ 0`.  At `q = 0` the fibre model has the `k = 0` inner
Friedrichs operator, so positivity improving yields a unit top ground vector `ψ` and
`δ > 0` such that every fibre-domain vector orthogonal to `ψ` satisfies
`(μ + δ)‖y‖² ≤ quadForm(F.op y)` at `μ = ‖(P + 1)⁻¹‖⁻¹ - 1`. -/
theorem su2_ymK0FiberModel_zero_exists_excited_form_gap_of_positivityImproving
    {g : ℝ} (hg : g ≠ 0)
    (hRpos : ∀ f : L2d (3 * 3), L2Nonnegative f → f ≠ 0 →
      L2StrictlyPositive ((friedrichsResolvent
        (ymK0FiberModelPosSymOp 3 g su2K0Fabc (fun _ => 0))) f)) :
    ∃ ψ : (ymK0FiberModelFriedrichsUSA 3 g su2K0Fabc (fun _ => 0)).domain, ∃ δ > 0,
      ‖(ψ : L2d (3 * 3))‖ = 1 ∧
      (ymK0FiberModelFriedrichsUSA 3 g su2K0Fabc (fun _ => 0)).op ψ =
        (((‖friedrichsResolvent
          (ymK0FiberModelPosSymOp 3 g su2K0Fabc (fun _ => 0))‖⁻¹ - 1 : ℝ) : ℂ)) •
          (ψ : L2d (3 * 3)) ∧
      ∀ y : (ymK0FiberModelFriedrichsUSA 3 g su2K0Fabc (fun _ => 0)).domain,
        inner ℂ (ψ : L2d (3 * 3)) (y : L2d (3 * 3)) = 0 →
          ((‖friedrichsResolvent
            (ymK0FiberModelPosSymOp 3 g su2K0Fabc (fun _ => 0))‖⁻¹ - 1) + δ) *
              ‖(y : L2d (3 * 3))‖ ^ 2 ≤
            quadForm (ymK0FiberModelFriedrichsUSA 3 g su2K0Fabc (fun _ => 0)).op y := by
  let PF := ymK0FiberModelPosSymOp 3 g su2K0Fabc (fun _ => 0)
  let P := ymK0PosSymOp 3 g su2K0Fabc
  let F := ymK0FiberModelFriedrichsUSA 3 g su2K0Fabc (fun _ => 0)
  let A := ymK0InnerFriedrichsUSA 3 g su2K0Fabc
  have hR : friedrichsResolvent PF = friedrichsResolvent P :=
    su2_ymK0FiberModel_zero_friedrichsResolvent_eq (g := g)
  have hRpos' : ∀ f : L2d (3 * 3), L2Nonnegative f → f ≠ 0 →
      L2StrictlyPositive ((friedrichsResolvent (ymK0PosSymOp 3 g su2K0Fabc)) f) := by
    intro f hf hne
    rw [← hR]
    exact hRpos f hf hne
  have hdom : F.domain = A.domain :=
    su2_ymK0FiberModel_zero_friedrichs_domain_eq (g := g)
  obtain ⟨ψ, δ, hδ, hψnorm, hψeig, hbound⟩ :=
    su2_ymK0Inner_exists_excited_form_gap_of_positivityImproving (g := g) hg hRpos'
  have hψmem : (ψ : L2d (3 * 3)) ∈ F.domain := by
    rw [hdom]
    exact ψ.2
  let ψF : F.domain := ⟨(ψ : L2d (3 * 3)), hψmem⟩
  have hFop : F.op ψF = A.op ψ :=
    su2_ymK0FiberModel_zero_friedrichsOp_eq_of_coe ψF ψ rfl
  have hnormR : ‖friedrichsResolvent PF‖ = ‖friedrichsResolvent P‖ := by rw [hR]
  refine ⟨ψF, δ, hδ, ?_, ?_, ?_⟩
  · change ‖(ψ : L2d (3 * 3))‖ = 1
    exact hψnorm
  · rw [hnormR, hFop]
    exact hψeig
  · intro yF hyorth
    let y : A.domain := ⟨(yF : L2d (3 * 3)), by rw [← hdom]; exact yF.2⟩
    have horth : inner ℂ (ψ : L2d (3 * 3)) (y : L2d (3 * 3)) = 0 := hyorth
    have hb := hbound y horth
    have hyop : F.op yF = A.op y :=
      su2_ymK0FiberModel_zero_friedrichsOp_eq_of_coe yF y rfl
    have hq : quadForm F.op yF = quadForm A.op y := by
      unfold quadForm
      rw [hyop]
    rw [hnormR, hq]
    exact hb

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
-- Unfolding the bundled fibre operator inside the transport is slow.
/-- **`SU(2)` zero-momentum fibre no excited eigenvalue below the gap under positivity
improving** on `L²(ℝ⁹)` for every `g ≠ 0`. -/
theorem su2_ymK0FiberModel_zero_no_excited_eigenvalue_below_gap_of_positivityImproving
    {g : ℝ} (hg : g ≠ 0)
    (hRpos : ∀ f : L2d (3 * 3), L2Nonnegative f → f ≠ 0 →
      L2StrictlyPositive ((friedrichsResolvent
        (ymK0FiberModelPosSymOp 3 g su2K0Fabc (fun _ => 0))) f)) :
    ∃ ψ : (ymK0FiberModelFriedrichsUSA 3 g su2K0Fabc (fun _ => 0)).domain, ∃ δ > 0,
      ‖(ψ : L2d (3 * 3))‖ = 1 ∧
      (ymK0FiberModelFriedrichsUSA 3 g su2K0Fabc (fun _ => 0)).op ψ =
        (((‖friedrichsResolvent
          (ymK0FiberModelPosSymOp 3 g su2K0Fabc (fun _ => 0))‖⁻¹ - 1 : ℝ) : ℂ)) •
          (ψ : L2d (3 * 3)) ∧
      ∀ (lam : ℝ),
        lam < (‖friedrichsResolvent
          (ymK0FiberModelPosSymOp 3 g su2K0Fabc (fun _ => 0))‖⁻¹ - 1) + δ →
        ∀ y : (ymK0FiberModelFriedrichsUSA 3 g su2K0Fabc (fun _ => 0)).domain,
          inner ℂ (ψ : L2d (3 * 3)) (y : L2d (3 * 3)) = 0 →
          (ymK0FiberModelFriedrichsUSA 3 g su2K0Fabc (fun _ => 0)).op y =
            (lam : ℂ) • (y : L2d (3 * 3)) →
          (y : L2d (3 * 3)) = 0 := by
  let PF := ymK0FiberModelPosSymOp 3 g su2K0Fabc (fun _ => 0)
  let P := ymK0PosSymOp 3 g su2K0Fabc
  let F := ymK0FiberModelFriedrichsUSA 3 g su2K0Fabc (fun _ => 0)
  let A := ymK0InnerFriedrichsUSA 3 g su2K0Fabc
  have hR : friedrichsResolvent PF = friedrichsResolvent P :=
    su2_ymK0FiberModel_zero_friedrichsResolvent_eq (g := g)
  have hRpos' : ∀ f : L2d (3 * 3), L2Nonnegative f → f ≠ 0 →
      L2StrictlyPositive ((friedrichsResolvent (ymK0PosSymOp 3 g su2K0Fabc)) f) := by
    intro f hf hne
    rw [← hR]
    exact hRpos f hf hne
  have hdom : F.domain = A.domain :=
    su2_ymK0FiberModel_zero_friedrichs_domain_eq (g := g)
  obtain ⟨ψ, δ, hδ, hψnorm, hψeig, hbound⟩ :=
    su2_ymK0Inner_no_excited_eigenvalue_below_gap_of_positivityImproving
      (g := g) hg hRpos'
  have hψmem : (ψ : L2d (3 * 3)) ∈ F.domain := by
    rw [hdom]
    exact ψ.2
  let ψF : F.domain := ⟨(ψ : L2d (3 * 3)), hψmem⟩
  have hFop : F.op ψF = A.op ψ :=
    su2_ymK0FiberModel_zero_friedrichsOp_eq_of_coe ψF ψ rfl
  have hnormR : ‖friedrichsResolvent PF‖ = ‖friedrichsResolvent P‖ := by rw [hR]
  refine ⟨ψF, δ, hδ, ?_, ?_, ?_⟩
  · change ‖(ψ : L2d (3 * 3))‖ = 1
    exact hψnorm
  · rw [hnormR, hFop]
    exact hψeig
  · intro lam hlam yF hyorth hyeig
    have hlam' : lam < (‖friedrichsResolvent P‖⁻¹ - 1) + δ := by
      rwa [hnormR] at hlam
    let y : A.domain := ⟨(yF : L2d (3 * 3)), by rw [← hdom]; exact yF.2⟩
    have horth : inner ℂ (ψ : L2d (3 * 3)) (y : L2d (3 * 3)) = 0 := hyorth
    have hyop : F.op yF = A.op y :=
      su2_ymK0FiberModel_zero_friedrichsOp_eq_of_coe yF y rfl
    have hyeig' : A.op y = (lam : ℂ) • (y : L2d (3 * 3)) := by
      calc A.op y = F.op yF := hyop.symm
        _ = (lam : ℂ) • (yF : L2d (3 * 3)) := hyeig
        _ = (lam : ℂ) • (y : L2d (3 * 3)) := rfl
    have hyzero : (y : L2d (3 * 3)) = 0 := hbound lam hlam' y horth hyeig'
    exact hyzero

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
-- Unfolding the bundled fibre operator inside the transport is slow.
/-- **`SU(2)` zero-momentum fibre excited coercivity under positivity improving** on
`L²(ℝ⁹)` for every `g ≠ 0`. -/
theorem su2_ymK0FiberModel_zero_excited_coercive_of_positivityImproving
    {g : ℝ} (hg : g ≠ 0)
    (hRpos : ∀ f : L2d (3 * 3), L2Nonnegative f → f ≠ 0 →
      L2StrictlyPositive ((friedrichsResolvent
        (ymK0FiberModelPosSymOp 3 g su2K0Fabc (fun _ => 0))) f)) :
    ∃ ψ : (ymK0FiberModelFriedrichsUSA 3 g su2K0Fabc (fun _ => 0)).domain, ∃ δ > 0,
      ‖(ψ : L2d (3 * 3))‖ = 1 ∧
      (ymK0FiberModelFriedrichsUSA 3 g su2K0Fabc (fun _ => 0)).op ψ =
        (((‖friedrichsResolvent
          (ymK0FiberModelPosSymOp 3 g su2K0Fabc (fun _ => 0))‖⁻¹ - 1 : ℝ) : ℂ)) •
          (ψ : L2d (3 * 3)) ∧
      ∀ (lam : ℝ),
        lam < (‖friedrichsResolvent
          (ymK0FiberModelPosSymOp 3 g su2K0Fabc (fun _ => 0))‖⁻¹ - 1) + δ →
        ∀ y : (ymK0FiberModelFriedrichsUSA 3 g su2K0Fabc (fun _ => 0)).domain,
          inner ℂ (ψ : L2d (3 * 3)) (y : L2d (3 * 3)) = 0 →
          (((‖friedrichsResolvent
            (ymK0FiberModelPosSymOp 3 g su2K0Fabc (fun _ => 0))‖⁻¹ - 1) + δ) - lam) *
              ‖(y : L2d (3 * 3))‖ ≤
            ‖(ymK0FiberModelFriedrichsUSA 3 g su2K0Fabc (fun _ => 0)).op y -
              (lam : ℂ) • (y : L2d (3 * 3))‖ := by
  let PF := ymK0FiberModelPosSymOp 3 g su2K0Fabc (fun _ => 0)
  let P := ymK0PosSymOp 3 g su2K0Fabc
  let F := ymK0FiberModelFriedrichsUSA 3 g su2K0Fabc (fun _ => 0)
  let A := ymK0InnerFriedrichsUSA 3 g su2K0Fabc
  have hR : friedrichsResolvent PF = friedrichsResolvent P :=
    su2_ymK0FiberModel_zero_friedrichsResolvent_eq (g := g)
  have hRpos' : ∀ f : L2d (3 * 3), L2Nonnegative f → f ≠ 0 →
      L2StrictlyPositive ((friedrichsResolvent (ymK0PosSymOp 3 g su2K0Fabc)) f) := by
    intro f hf hne
    rw [← hR]
    exact hRpos f hf hne
  have hdom : F.domain = A.domain :=
    su2_ymK0FiberModel_zero_friedrichs_domain_eq (g := g)
  obtain ⟨ψ, δ, hδ, hψnorm, hψeig, hbound⟩ :=
    su2_ymK0Inner_excited_coercive_of_positivityImproving (g := g) hg hRpos'
  have hψmem : (ψ : L2d (3 * 3)) ∈ F.domain := by
    rw [hdom]
    exact ψ.2
  let ψF : F.domain := ⟨(ψ : L2d (3 * 3)), hψmem⟩
  have hFop : F.op ψF = A.op ψ :=
    su2_ymK0FiberModel_zero_friedrichsOp_eq_of_coe ψF ψ rfl
  have hnormR : ‖friedrichsResolvent PF‖ = ‖friedrichsResolvent P‖ := by rw [hR]
  refine ⟨ψF, δ, hδ, ?_, ?_, ?_⟩
  · change ‖(ψ : L2d (3 * 3))‖ = 1
    exact hψnorm
  · rw [hnormR, hFop]
    exact hψeig
  · intro lam hlam yF hyorth
    have hlam' : lam < (‖friedrichsResolvent P‖⁻¹ - 1) + δ := by
      rwa [hnormR] at hlam
    let y : A.domain := ⟨(yF : L2d (3 * 3)), by rw [← hdom]; exact yF.2⟩
    have horth : inner ℂ (ψ : L2d (3 * 3)) (y : L2d (3 * 3)) = 0 := hyorth
    have hb := hbound lam hlam' y horth
    have hyop : F.op yF = A.op y :=
      su2_ymK0FiberModel_zero_friedrichsOp_eq_of_coe yF y rfl
    have hnorm_eq : ‖F.op yF - (lam : ℂ) • (yF : L2d (3 * 3))‖ =
        ‖A.op y - (lam : ℂ) • (y : L2d (3 * 3))‖ := by
      rw [hyop]
    rw [hnormR, hnorm_eq]
    exact hb

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
-- Unfolding the bundled fibre resolvent inside the transport is slow.
/-- **`SU(2)` zero-momentum fibre excited resolvent geometric decay under positivity
improving** on `L²(ℝ⁹)` for every `g ≠ 0`.  At `q = 0` the fibre model has the `k = 0`
inner resolvent, so positivity improving yields a unit top ground vector `ψ` and `δ > 0`
with `‖(P + 1)⁻¹ ^ n u‖ ≤ (1 / (μ + δ + 1))^n ‖u‖` on `ψ⊥` for every `n`. -/
theorem su2_ymK0FiberModel_zero_excited_resolvent_iterate_bound_of_positivityImproving
    {g : ℝ} (hg : g ≠ 0)
    (hRpos : ∀ f : L2d (3 * 3), L2Nonnegative f → f ≠ 0 →
      L2StrictlyPositive ((friedrichsResolvent
        (ymK0FiberModelPosSymOp 3 g su2K0Fabc (fun _ => 0))) f)) :
    ∃ ψ : (ymK0FiberModelFriedrichsUSA 3 g su2K0Fabc (fun _ => 0)).domain, ∃ δ > 0,
      ‖(ψ : L2d (3 * 3))‖ = 1 ∧
      (ymK0FiberModelFriedrichsUSA 3 g su2K0Fabc (fun _ => 0)).op ψ =
        (((‖friedrichsResolvent
          (ymK0FiberModelPosSymOp 3 g su2K0Fabc (fun _ => 0))‖⁻¹ - 1 : ℝ) : ℂ)) •
          (ψ : L2d (3 * 3)) ∧
      ∀ (n : ℕ) (u : L2d (3 * 3)),
        inner ℂ (ψ : L2d (3 * 3)) u = 0 →
          ‖((friedrichsResolvent
              (ymK0FiberModelPosSymOp 3 g su2K0Fabc (fun _ => 0)) :
                L2d (3 * 3) →L[ℂ] L2d (3 * 3)) ^ n) u‖ ≤
            (1 / ((‖friedrichsResolvent
              (ymK0FiberModelPosSymOp 3 g su2K0Fabc (fun _ => 0))‖⁻¹ - 1) + δ + 1)) ^ n *
              ‖u‖ := by
  let PF := ymK0FiberModelPosSymOp 3 g su2K0Fabc (fun _ => 0)
  let P := ymK0PosSymOp 3 g su2K0Fabc
  let F := ymK0FiberModelFriedrichsUSA 3 g su2K0Fabc (fun _ => 0)
  let A := ymK0InnerFriedrichsUSA 3 g su2K0Fabc
  have hR : friedrichsResolvent PF = friedrichsResolvent P :=
    su2_ymK0FiberModel_zero_friedrichsResolvent_eq (g := g)
  have hRpos' : ∀ f : L2d (3 * 3), L2Nonnegative f → f ≠ 0 →
      L2StrictlyPositive ((friedrichsResolvent P) f) := by
    intro f hf hne
    rw [← hR]
    exact hRpos f hf hne
  have hdom : F.domain = A.domain :=
    su2_ymK0FiberModel_zero_friedrichs_domain_eq (g := g)
  obtain ⟨ψ, δ, hδ, hψnorm, hψeig, hbound⟩ :=
    su2_ymK0Inner_excited_resolvent_iterate_bound_of_positivityImproving
      (g := g) hg hRpos'
  have hψmem : (ψ : L2d (3 * 3)) ∈ F.domain := by
    rw [hdom]
    exact ψ.2
  let ψF : F.domain := ⟨(ψ : L2d (3 * 3)), hψmem⟩
  have hFop : F.op ψF = A.op ψ :=
    su2_ymK0FiberModel_zero_friedrichsOp_eq_of_coe ψF ψ rfl
  have hnormR : ‖friedrichsResolvent PF‖ = ‖friedrichsResolvent P‖ := by rw [hR]
  refine ⟨ψF, δ, hδ, ?_, ?_, ?_⟩
  · change ‖(ψ : L2d (3 * 3))‖ = 1
    exact hψnorm
  · rw [hnormR, hFop]
    exact hψeig
  · intro n u hu
    rw [hR]
    exact hbound n u hu

set_option maxHeartbeats 800000 in
-- Unfolding the bundled Friedrichs extension inside `form_gap` uses extra heartbeats.
/-- **The Friedrichs realization of each fixed-momentum fibre inherits the inner gap.** -/
theorem ymK0FiberModel_friedrichs_form_gap (Nc : ℕ) {g : ℝ} (hg : g ≠ 0)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) {a b c : Fin Nc}
    (hfabc : fabc a b c ≠ fabc a c b) (q : Fin 3 → ℝ) :
    ∀ y : (ymK0FiberModelFriedrichsUSA Nc g fabc q).domain,
      ymMomContGap g fabc a b c * ‖(y : L2d (3 * Nc))‖ ^ 2 ≤
        quadForm (ymK0FiberModelFriedrichsUSA Nc g fabc q).op y := by
  intro y
  have hgap' : ∀ x : (ymK0FiberModelPosSymOp Nc g fabc q).dom,
      ymMomContGap g fabc a b c * ‖(x : L2d (3 * Nc))‖ ^ 2 ≤
        quadForm (ymK0FiberModelPosSymOp Nc g fabc q).op x :=
    ymK0FiberModelPosSymOp_inner_gap Nc hg fabc hfabc q
  have hinj : Function.Injective
      (friedrichsResolvent (ymK0FiberModelPosSymOp Nc g fabc q) :
        (L2d (3 * Nc)) →ₗ[ℂ] (L2d (3 * Nc))) :=
    friedrichsResolvent_injective (ymK0FiberModelPosSymOp Nc g fabc q)
      (ymK0FiberModelPosSymOp_dense Nc g fabc q)
  have hy : (y : L2d (3 * Nc)) ∈ LinearMap.range
      (friedrichsResolvent (ymK0FiberModelPosSymOp Nc g fabc q) :
        (L2d (3 * Nc)) →ₗ[ℂ] (L2d (3 * Nc))) := by
    simpa only [ymK0FiberModelFriedrichsUSA, friedrichsUSA_domain,
      friedrichsDomain] using y.2
  have hbound := friedrichs_quadForm_lower_bound (ymK0FiberModelPosSymOp Nc g fabc q) hinj hgap'
    ⟨(y : L2d (3 * Nc)), hy⟩
  simpa only [ymK0FiberModelFriedrichsUSA, friedrichsUSA_op, friedrichsUSA_domain,
    friedrichsOp, ymK0FiberModelPosSymOp] using hbound

set_option maxHeartbeats 800000 in
-- Unfolding the bundled Friedrichs extension inside `coercive` uses extra heartbeats.
/-- **Coercivity of each fixed-momentum fibre Friedrichs realization** below the gap. -/
theorem ymK0FiberModel_friedrichs_coercive (Nc : ℕ) {g : ℝ} (hg : g ≠ 0)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) {a b c : Fin Nc}
    (hfabc : fabc a b c ≠ fabc a c b) (q : Fin 3 → ℝ) {lam : ℝ}
    (hlam : lam < ymMomContGap g fabc a b c) :
    ∀ y : (ymK0FiberModelFriedrichsUSA Nc g fabc q).domain,
      (ymMomContGap g fabc a b c - lam) * ‖(y : L2d (3 * Nc))‖ ≤
        ‖(ymK0FiberModelFriedrichsUSA Nc g fabc q).op y -
          (lam : ℂ) • (y : L2d (3 * Nc))‖ :=
  coercive_of_form_gap (ymK0FiberModelFriedrichsUSA Nc g fabc q).op
    (ymK0FiberModel_friedrichs_form_gap Nc hg fabc hfabc q) hlam

/-- **Each fixed-momentum fibre satisfies the form-completion norm bound** from its
inner gap. -/
theorem ymK0FiberModel_formSpace_norm_bound (Nc : ℕ) {g : ℝ} (hg : g ≠ 0)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) {a b c : Fin Nc}
    (hfabc : fabc a b c ≠ fabc a c b) (q : Fin 3 → ℝ)
    (k : FormSpace (ymK0FiberModelPosSymOp Nc g fabc q)) :
    (1 + ymMomContGap g fabc a b c) *
        ‖formExt (ymK0FiberModelPosSymOp Nc g fabc q) k‖ ^ 2 ≤ ‖k‖ ^ 2 :=
  formSpace_norm_bound (ymK0FiberModelPosSymOp Nc g fabc q)
    (ymK0FiberModelPosSymOp_inner_gap Nc hg fabc hfabc q) k

/-- **Numerical-range bound for each fixed-momentum fibre Friedrichs resolvent.**  The
inner gap of the fibre gives `Re⟪u, (P + 1)⁻¹u⟫ ≤ (1 + μ)⁻¹‖u‖²` for all `u`. -/
theorem ymK0FiberModel_friedrichsResolvent_numericalRange_bound (Nc : ℕ) {g : ℝ}
    (hg : g ≠ 0) (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) {a b c : Fin Nc}
    (hfabc : fabc a b c ≠ fabc a c b) (q : Fin 3 → ℝ) (u : L2d (3 * Nc)) :
    (inner ℂ u (friedrichsResolvent (ymK0FiberModelPosSymOp Nc g fabc q) u)).re ≤
      (1 / (ymMomContGap g fabc a b c + 1)) * ‖u‖ ^ 2 :=
  friedrichsResolvent_numericalRange_bound (ymK0FiberModelPosSymOp Nc g fabc q)
    (le_of_lt (ymMomContGap_pos hg hfabc))
    (ymK0FiberModelPosSymOp_inner_gap Nc hg fabc hfabc q) u

/-- **`SU(2)` fixed-momentum fibre Friedrichs gap** on `L²(ℝ⁹)`. -/
theorem su2_ymK0FiberModel_friedrichs_form_gap {g : ℝ} (hg : g ≠ 0)
    (q : Fin 3 → ℝ) :
    let G := suNGaugeAlgebra 2 (by norm_num)
    ∃ a b c : Fin (2 ^ 2 - 1),
      0 < ymMomContGap g G.f a b c ∧
      ∀ y : (ymK0FiberModelFriedrichsUSA 3 g su2K0Fabc q).domain,
        ymMomContGap g G.f a b c * ‖(y : L2d (3 * 3))‖ ^ 2 ≤
          quadForm (ymK0FiberModelFriedrichsUSA 3 g su2K0Fabc q).op y := by
  dsimp only
  let G := suNGaugeAlgebra 2 (by norm_num)
  obtain ⟨a, b, c, hne⟩ := suNFabc_nonabelian 2 (by norm_num)
  have hne' : G.f a b c ≠ G.f a c b := hne
  exact ⟨a, b, c, ymMomContGap_pos hg hne',
    fun y => ymK0FiberModel_friedrichs_form_gap 3 hg su2K0Fabc hne' q y⟩

/-- **`SU(2)` fixed-momentum fibre Friedrichs coercivity** below the fibre floor. -/
theorem su2_ymK0FiberModel_friedrichs_coercive {g : ℝ} (hg : g ≠ 0)
    (q : Fin 3 → ℝ) :
    let G := suNGaugeAlgebra 2 (by norm_num)
    ∃ a b c : Fin (2 ^ 2 - 1),
      0 < ymMomContGap g G.f a b c ∧
      ∀ lam : ℝ, lam < ymMomContGap g G.f a b c →
        ∀ y : (ymK0FiberModelFriedrichsUSA 3 g su2K0Fabc q).domain,
          (ymMomContGap g G.f a b c - lam) * ‖(y : L2d (3 * 3))‖ ≤
            ‖(ymK0FiberModelFriedrichsUSA 3 g su2K0Fabc q).op y -
              (lam : ℂ) • (y : L2d (3 * 3))‖ := by
  dsimp only
  let G := suNGaugeAlgebra 2 (by norm_num)
  obtain ⟨a, b, c, hne⟩ := suNFabc_nonabelian 2 (by norm_num)
  have hne' : G.f a b c ≠ G.f a c b := hne
  exact ⟨a, b, c, ymMomContGap_pos hg hne',
    fun lam hlam y => ymK0FiberModel_friedrichs_coercive 3 hg su2K0Fabc hne' q hlam y⟩

/-- **`SU(2)` fixed-momentum fibre resolvent numerical-range bound** on `L²(ℝ⁹)`. -/
theorem su2_ymK0FiberModel_friedrichsResolvent_numericalRange_bound {g : ℝ} (hg : g ≠ 0)
    (q : Fin 3 → ℝ) :
    let G := suNGaugeAlgebra 2 (by norm_num)
    ∃ a b c : Fin (2 ^ 2 - 1),
      0 < ymMomContGap g G.f a b c ∧
      ∀ u : L2d (3 * 3),
        (inner ℂ u (friedrichsResolvent (ymK0FiberModelPosSymOp 3 g su2K0Fabc q) u)).re ≤
          (1 / (ymMomContGap g G.f a b c + 1)) * ‖u‖ ^ 2 := by
  dsimp only
  let G := suNGaugeAlgebra 2 (by norm_num)
  obtain ⟨a, b, c, hne⟩ := suNFabc_nonabelian 2 (by norm_num)
  have hne' : G.f a b c ≠ G.f a c b := hne
  exact ⟨a, b, c, ymMomContGap_pos hg hne',
    fun u => ymK0FiberModel_friedrichsResolvent_numericalRange_bound 3 hg su2K0Fabc
      hne' q u⟩

/-- **The fixed-momentum fibre form gap passes to the closed operator domain.** -/
theorem ymK0FiberModel_closure_floor (Nc : ℕ) {g : ℝ} (hg : g ≠ 0)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) {a b c : Fin Nc}
    (hfabc : fabc a b c ≠ fabc a c b) (q : Fin 3 → ℝ)
    (x : clDom (ymK0FiberModel Nc g fabc q).innerHam) :
    ymMomContGap g fabc a b c * ‖(x : L2d (3 * Nc))‖ ^ 2 ≤
      quadForm (clExt (ymK0FiberModel Nc g fabc q).innerHam polyGaussCore_dense
        (ymK0FiberModel Nc g fabc q).symmetric) x :=
  ymK0_floor_on_closure (ymK0FiberModel Nc g fabc q).innerHam polyGaussCore_dense
    (ymK0FiberModel Nc g fabc q).symmetric (ymMomContGap g fabc a b c)
    (fun ψ => by simpa [quadForm] using ymK0FiberModel_inner_gap Nc hg fabc hfabc q ψ) x

set_option maxHeartbeats 800000 in
-- Unfolding the fibre model inside the closed-domain norm estimate uses extra heartbeats.
/-- **The fixed-momentum fibre closure floor in norm form**: `μ ‖x‖ ≤ ‖A x‖` on its whole
domain. -/
theorem ymK0FiberModel_closure_norm_gap (Nc : ℕ) {g : ℝ} (hg : g ≠ 0)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) {a b c : Fin Nc}
    (hfabc : fabc a b c ≠ fabc a c b) (q : Fin 3 → ℝ)
    (x : clDom (ymK0FiberModel Nc g fabc q).innerHam) :
    ymMomContGap g fabc a b c * ‖(x : L2d (3 * Nc))‖ ≤
      ‖clExt (ymK0FiberModel Nc g fabc q).innerHam polyGaussCore_dense
        (ymK0FiberModel Nc g fabc q).symmetric x‖ := by
  have hbound : ymMomContGap g fabc a b c * ‖(x : L2d (3 * Nc))‖ ^ 2 ≤
      ‖(x : L2d (3 * Nc))‖ * ‖clExt (ymK0FiberModel Nc g fabc q).innerHam polyGaussCore_dense
        (ymK0FiberModel Nc g fabc q).symmetric x‖ := by
    refine le_trans (ymK0FiberModel_closure_floor Nc hg fabc hfabc q x) ?_
    calc quadForm (clExt (ymK0FiberModel Nc g fabc q).innerHam polyGaussCore_dense
          (ymK0FiberModel Nc g fabc q).symmetric) x
        = ((inner ℂ (x : L2d (3 * Nc))
            (clExt (ymK0FiberModel Nc g fabc q).innerHam polyGaussCore_dense
              (ymK0FiberModel Nc g fabc q).symmetric x)).re : ℝ) := rfl
      _ ≤ ‖inner ℂ (x : L2d (3 * Nc))
            (clExt (ymK0FiberModel Nc g fabc q).innerHam polyGaussCore_dense
              (ymK0FiberModel Nc g fabc q).symmetric x)‖ := Complex.re_le_norm _
      _ ≤ ‖(x : L2d (3 * Nc))‖ * ‖clExt (ymK0FiberModel Nc g fabc q).innerHam polyGaussCore_dense
            (ymK0FiberModel Nc g fabc q).symmetric x‖ := norm_inner_le_norm _ _
  rcases eq_or_lt_of_le (norm_nonneg (x : L2d (3 * Nc))) with hzero | hpos
  · rw [← hzero]
    simp
  · have h2 : ymMomContGap g fabc a b c * ‖(x : L2d (3 * Nc))‖ ^ 2 =
        ‖(x : L2d (3 * Nc))‖ * (ymMomContGap g fabc a b c * ‖(x : L2d (3 * Nc))‖) := by
      ring
    rw [h2] at hbound
    exact le_of_mul_le_mul_left hbound hpos

/-- **The closed fixed-momentum fibre model has no zero-energy state.** -/
theorem ymK0FiberModel_clExt_eq_zero_iff (Nc : ℕ) {g : ℝ} (hg : g ≠ 0)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) {a b c : Fin Nc}
    (hfabc : fabc a b c ≠ fabc a c b) (q : Fin 3 → ℝ)
    (x : clDom (ymK0FiberModel Nc g fabc q).innerHam) :
    clExt (ymK0FiberModel Nc g fabc q).innerHam polyGaussCore_dense
        (ymK0FiberModel Nc g fabc q).symmetric x = 0 ↔ x = 0 := by
  constructor
  · intro hx
    have hgap := ymK0FiberModel_closure_norm_gap Nc hg fabc hfabc q x
    rw [hx, norm_zero] at hgap
    have hnorm : ‖(x : L2d (3 * Nc))‖ = 0 := by
      by_contra hne
      have hpos : 0 < ‖(x : L2d (3 * Nc))‖ :=
        lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)
      have : 0 < ymMomContGap g fabc a b c * ‖(x : L2d (3 * Nc))‖ :=
        mul_pos (ymMomContGap_pos hg hfabc) hpos
      linarith
    exact Subtype.ext (norm_eq_zero.mp hnorm)
  · intro hx
    rw [hx, map_zero]

/-- **No fixed-momentum fibre eigenvalues of the closure below the gap.** -/
theorem ymK0FiberModel_no_low_eigenvalues (Nc : ℕ) {g : ℝ} (hg : g ≠ 0)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) {a b c : Fin Nc}
    (hfabc : fabc a b c ≠ fabc a c b) (q : Fin 3 → ℝ)
    (x : clDom (ymK0FiberModel Nc g fabc q).innerHam) (z : ℂ)
    (hz : ‖z‖ < ymMomContGap g fabc a b c)
    (hx : clExt (ymK0FiberModel Nc g fabc q).innerHam polyGaussCore_dense
        (ymK0FiberModel Nc g fabc q).symmetric x = z • (x : L2d (3 * Nc))) :
    x = 0 := by
  have hgap := ymK0FiberModel_closure_norm_gap Nc hg fabc hfabc q x
  rw [hx, norm_smul] at hgap
  by_contra hne
  have hpos : 0 < ‖(x : L2d (3 * Nc))‖ :=
    lt_of_le_of_ne (norm_nonneg _) (Ne.symm fun hzero =>
      hne (Subtype.ext (norm_eq_zero.mp hzero)))
  have hle : ymMomContGap g fabc a b c * ‖(x : L2d (3 * Nc))‖ ≤
      ‖z‖ * ‖(x : L2d (3 * Nc))‖ := hgap
  have : ymMomContGap g fabc a b c ≤ ‖z‖ := le_of_mul_le_mul_right hle hpos
  linarith

/-- **`SU(2)` fixed-momentum fibre closed-domain gap.** -/
theorem su2_ymK0FiberModel_closure_norm_gap {g : ℝ} (hg : g ≠ 0)
    (q : Fin 3 → ℝ) :
    let G := suNGaugeAlgebra 2 (by norm_num)
    ∃ a b c : Fin (2 ^ 2 - 1),
      0 < ymMomContGap g G.f a b c ∧
      ∀ x : clDom (ymK0FiberModel 3 g su2K0Fabc q).innerHam,
        ymMomContGap g G.f a b c * ‖(x : L2d (3 * 3))‖ ≤
          ‖clExt (ymK0FiberModel 3 g su2K0Fabc q).innerHam polyGaussCore_dense
            (ymK0FiberModel 3 g su2K0Fabc q).symmetric x‖ := by
  dsimp only
  let G := suNGaugeAlgebra 2 (by norm_num)
  obtain ⟨a, b, c, hne⟩ := suNFabc_nonabelian 2 (by norm_num)
  have hne' : G.f a b c ≠ G.f a c b := hne
  exact ⟨a, b, c, ymMomContGap_pos hg hne',
    fun x => ymK0FiberModel_closure_norm_gap 3 hg su2K0Fabc hne' q x⟩

set_option maxHeartbeats 800000 in
-- Instantiating `suNGaugeAlgebra` inside the low-eigenvalue statement uses extra heartbeats.
/-- **`SU(2)` fixed-momentum fibre exclusion of low closure eigenvalues.** -/
theorem su2_ymK0FiberModel_no_low_eigenvalues {g : ℝ} (hg : g ≠ 0)
    (q : Fin 3 → ℝ) :
    let G := suNGaugeAlgebra 2 (by norm_num)
    ∃ a b c : Fin (2 ^ 2 - 1),
      0 < ymMomContGap g G.f a b c ∧
      ∀ (x : clDom (ymK0FiberModel 3 g su2K0Fabc q).innerHam) (z : ℂ),
        ‖z‖ < ymMomContGap g G.f a b c →
        clExt (ymK0FiberModel 3 g su2K0Fabc q).innerHam polyGaussCore_dense
            (ymK0FiberModel 3 g su2K0Fabc q).symmetric x = z • (x : L2d (3 * 3)) →
          x = 0 := by
  dsimp only
  let G := suNGaugeAlgebra 2 (by norm_num)
  obtain ⟨a, b, c, hne⟩ := suNFabc_nonabelian 2 (by norm_num)
  have hne' : G.f a b c ≠ G.f a c b := hne
  exact ⟨a, b, c, ymMomContGap_pos hg hne',
    fun x z hz hx => ymK0FiberModel_no_low_eigenvalues 3 hg su2K0Fabc hne' q x z hz hx⟩

/-- **Each fixed-momentum fibre Friedrichs operator has no zero-energy state.** -/
theorem ymK0FiberModel_friedrichs_op_eq_zero_iff (Nc : ℕ) {g : ℝ} (hg : g ≠ 0)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) {a b c : Fin Nc}
    (hfabc : fabc a b c ≠ fabc a c b) (q : Fin 3 → ℝ)
    (y : (ymK0FiberModelFriedrichsUSA Nc g fabc q).domain) :
    (ymK0FiberModelFriedrichsUSA Nc g fabc q).op y = 0 ↔ y = 0 := by
  constructor
  · intro hy
    have hgap := ymK0FiberModel_friedrichs_form_gap Nc hg fabc hfabc q y
    have hquad : quadForm (ymK0FiberModelFriedrichsUSA Nc g fabc q).op y = 0 := by
      unfold quadForm
      rw [hy, inner_zero_right]
      rfl
    rw [hquad] at hgap
    have hnorm : ‖(y : L2d (3 * Nc))‖ = 0 := by
      rcases eq_or_lt_of_le (norm_nonneg (y : L2d (3 * Nc))) with h0 | hpos
      · exact h0.symm
      · have hpos2 : 0 < ‖(y : L2d (3 * Nc))‖ ^ 2 := sq_pos_of_pos hpos
        have hμ := ymMomContGap_pos hg hfabc
        nlinarith
    exact Subtype.ext (norm_eq_zero.mp hnorm)
  · intro hy
    rw [hy, map_zero]

set_option maxHeartbeats 1000000 in
-- Unfolding the bundled fibre Friedrichs operator inside the eigenvalue rewrite is slow.
/-- **No fixed-momentum fibre Friedrichs eigenvalue lies below the gap.** -/
theorem ymK0FiberModel_friedrichs_no_low_eigenvalues (Nc : ℕ) {g : ℝ} (hg : g ≠ 0)
    (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) {a b c : Fin Nc}
    (hfabc : fabc a b c ≠ fabc a c b) (q : Fin 3 → ℝ)
    (y : (ymK0FiberModelFriedrichsUSA Nc g fabc q).domain) (z : ℂ)
    (hz : ‖z‖ < ymMomContGap g fabc a b c)
    (hy : (ymK0FiberModelFriedrichsUSA Nc g fabc q).op y =
      z • (y : L2d (3 * Nc))) :
    y = 0 := by
  have hgap := ymK0FiberModel_friedrichs_form_gap Nc hg fabc hfabc q y
  have hinner : inner ℂ (y : L2d (3 * Nc)) (y : L2d (3 * Nc)) =
      ((‖(y : L2d (3 * Nc))‖ : ℂ) ^ 2) :=
    inner_self_eq_norm_sq_to_K _
  have hsq : ((‖(y : L2d (3 * Nc))‖ : ℂ) ^ 2) =
      ((‖(y : L2d (3 * Nc))‖ ^ 2 : ℝ) : ℂ) := by
    rw [sq, sq, ← Complex.ofReal_mul]
  have hquad : quadForm (ymK0FiberModelFriedrichsUSA Nc g fabc q).op y =
      z.re * ‖(y : L2d (3 * Nc))‖ ^ 2 := by
    unfold quadForm
    rw [hy, inner_smul_right, hinner, hsq]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  rw [hquad] at hgap
  by_contra hne
  have hpos : 0 < ‖(y : L2d (3 * Nc))‖ :=
    lt_of_le_of_ne (norm_nonneg (y : L2d (3 * Nc))) (Ne.symm fun hzero =>
      hne (Subtype.ext (norm_eq_zero.mp hzero)))
  have hzre : z.re < ymMomContGap g fabc a b c :=
    lt_of_le_of_lt (Complex.re_le_norm z) hz
  have hlt : z.re * ‖(y : L2d (3 * Nc))‖ ^ 2 <
      ymMomContGap g fabc a b c * ‖(y : L2d (3 * Nc))‖ ^ 2 :=
    mul_lt_mul_of_pos_right hzre (sq_pos_of_pos hpos)
  linarith

/-- **`SU(2)` fixed-momentum fibre closed-domain floor** on `L²(ℝ⁹)`. -/
theorem su2_ymK0FiberModel_closure_floor {g : ℝ} (hg : g ≠ 0)
    (q : Fin 3 → ℝ) :
    let G := suNGaugeAlgebra 2 (by norm_num)
    ∃ a b c : Fin (2 ^ 2 - 1),
      0 < ymMomContGap g G.f a b c ∧
      ∀ x : clDom (ymK0FiberModel 3 g su2K0Fabc q).innerHam,
        ymMomContGap g G.f a b c * ‖(x : L2d (3 * 3))‖ ^ 2 ≤
          quadForm (clExt (ymK0FiberModel 3 g su2K0Fabc q).innerHam polyGaussCore_dense
            (ymK0FiberModel 3 g su2K0Fabc q).symmetric) x := by
  dsimp only
  let G := suNGaugeAlgebra 2 (by norm_num)
  obtain ⟨a, b, c, hne⟩ := suNFabc_nonabelian 2 (by norm_num)
  have hne' : G.f a b c ≠ G.f a c b := hne
  exact ⟨a, b, c, ymMomContGap_pos hg hne',
    fun x => ymK0FiberModel_closure_floor 3 hg su2K0Fabc hne' q x⟩

/-- **`SU(2)` fixed-momentum fibre Friedrichs operator has no zero-energy state.** -/
theorem su2_ymK0FiberModel_friedrichs_op_eq_zero_iff {g : ℝ} (hg : g ≠ 0)
    (q : Fin 3 → ℝ) :
    let G := suNGaugeAlgebra 2 (by norm_num)
    ∃ a b c : Fin (2 ^ 2 - 1),
      0 < ymMomContGap g G.f a b c ∧
      ∀ y : (ymK0FiberModelFriedrichsUSA 3 g su2K0Fabc q).domain,
        (ymK0FiberModelFriedrichsUSA 3 g su2K0Fabc q).op y = 0 ↔ y = 0 := by
  dsimp only
  let G := suNGaugeAlgebra 2 (by norm_num)
  obtain ⟨a, b, c, hne⟩ := suNFabc_nonabelian 2 (by norm_num)
  have hne' : G.f a b c ≠ G.f a c b := hne
  exact ⟨a, b, c, ymMomContGap_pos hg hne',
    fun y => ymK0FiberModel_friedrichs_op_eq_zero_iff 3 hg su2K0Fabc hne' q y⟩

/-- **`SU(2)` fixed-momentum fibre Friedrichs exclusion of low eigenvalues.** -/
theorem su2_ymK0FiberModel_friedrichs_no_low_eigenvalues {g : ℝ} (hg : g ≠ 0)
    (q : Fin 3 → ℝ) :
    let G := suNGaugeAlgebra 2 (by norm_num)
    ∃ a b c : Fin (2 ^ 2 - 1),
      0 < ymMomContGap g G.f a b c ∧
      ∀ (y : (ymK0FiberModelFriedrichsUSA 3 g su2K0Fabc q).domain) (z : ℂ),
        ‖z‖ < ymMomContGap g G.f a b c →
        (ymK0FiberModelFriedrichsUSA 3 g su2K0Fabc q).op y =
            z • (y : L2d (3 * 3)) →
          y = 0 := by
  dsimp only
  let G := suNGaugeAlgebra 2 (by norm_num)
  obtain ⟨a, b, c, hne⟩ := suNFabc_nonabelian 2 (by norm_num)
  have hne' : G.f a b c ≠ G.f a c b := hne
  exact ⟨a, b, c, ymMomContGap_pos hg hne',
    fun y z hz hy =>
      ymK0FiberModel_friedrichs_no_low_eigenvalues 3 hg su2K0Fabc hne' q y z hz hy⟩

end ConcreteFiber

end

end StrongResolventContinuity


/-! ## Global `SU(N)` colour-rotation symmetry of the `k = 0` inner Hamiltonian -/

open BookProof.QuadraticRotation
open BookProof.YangMillsSpectralPvm

/-- The `3 Nc × 3 Nc` orthogonal colour-rotation matrix on `ℝ^{3 Nc}_A`:
`adFlow G d t` on each spatial colour multiplet `A_{j,·}`. -/
noncomputable def ymK0ColorMat {Nc : ℕ} (G : GaugeAlgebra Nc) (d : Fin Nc) (t : ℝ) :
    Matrix (Fin (3 * Nc)) (Fin (3 * Nc)) ℝ :=
  fun m n =>
    let p := finProdFinEquiv.symm m
    let q := finProdFinEquiv.symm n
    if p.1 = q.1 then adFlow G d t p.2 q.2 else 0

@[simp] theorem ymK0ColorMat_coord {Nc : ℕ} (G : GaugeAlgebra Nc) (d : Fin Nc) (t : ℝ)
    (j l : Fin 3) (a b : Fin Nc) :
    ymK0ColorMat G d t (ymK0Coord Nc j a) (ymK0Coord Nc l b) =
      if j = l then adFlow G d t a b else 0 := by
  simp [ymK0ColorMat, ymK0Coord]

@[simp] theorem ymK0ColorMat_zero {Nc : ℕ} (G : GaugeAlgebra Nc) (d : Fin Nc) :
    ymK0ColorMat G d 0 = 1 := by
  ext m n
  let p := finProdFinEquiv.symm m
  let q := finProdFinEquiv.symm n
  have hm : m = ymK0Coord Nc p.1 p.2 := by
    simpa [ymK0Coord, p] using (Equiv.apply_symm_apply finProdFinEquiv m).symm
  have hn : n = ymK0Coord Nc q.1 q.2 := by
    simpa [ymK0Coord, q] using (Equiv.apply_symm_apply finProdFinEquiv n).symm
  rw [hm, hn, ymK0ColorMat_coord, Matrix.one_apply]
  simp only [adFlow_zero, Matrix.one_apply]
  by_cases h : p.1 = q.1
  · rw [if_pos h]
    by_cases h2 : p.2 = q.2
    · rw [if_pos h2, if_pos]
      unfold ymK0Coord
      rw [h, h2]
    · rw [if_neg h2, if_neg]
      intro he
      unfold ymK0Coord at he
      exact h2 (Prod.ext_iff.mp (finProdFinEquiv.injective he)).2
  · rw [if_neg h, if_neg]
    intro he
    unfold ymK0Coord at he
    exact h (Prod.ext_iff.mp (finProdFinEquiv.injective he)).1

theorem ymK0ColorMat_add {Nc : ℕ} (G : GaugeAlgebra Nc) (d : Fin Nc) (s t : ℝ) :
    ymK0ColorMat G d s * ymK0ColorMat G d t = ymK0ColorMat G d (s + t) := by
  ext m n
  let p := finProdFinEquiv.symm m
  let q := finProdFinEquiv.symm n
  have hm : m = ymK0Coord Nc p.1 p.2 := by
    simpa [ymK0Coord, p] using (Equiv.apply_symm_apply finProdFinEquiv m).symm
  have hn : n = ymK0Coord Nc q.1 q.2 := by
    simpa [ymK0Coord, q] using (Equiv.apply_symm_apply finProdFinEquiv n).symm
  rw [hm, hn, Matrix.mul_apply]
  rw [← Equiv.sum_comp (finProdFinEquiv (m := 3) (n := Nc))]
  rw [Fintype.sum_prod_type]
  change (∑ l : Fin 3, ∑ b : Fin Nc,
      ymK0ColorMat G d s (ymK0Coord Nc p.1 p.2) (ymK0Coord Nc l b) *
        ymK0ColorMat G d t (ymK0Coord Nc l b) (ymK0Coord Nc q.1 q.2)) =
    ymK0ColorMat G d (s + t) (ymK0Coord Nc p.1 p.2) (ymK0Coord Nc q.1 q.2)
  simp only [ymK0ColorMat_coord]
  by_cases h12 : p.1 = q.1
  · have hmain : (∑ l : Fin 3, ∑ b : Fin Nc,
        (if p.1 = l then adFlow G d s p.2 b else 0) *
          (if l = q.1 then adFlow G d t b q.2 else 0)) =
        adFlow G d (s + t) p.2 q.2 := by
      calc
        (∑ l : Fin 3, ∑ b : Fin Nc,
            (if p.1 = l then adFlow G d s p.2 b else 0) *
              (if l = q.1 then adFlow G d t b q.2 else 0))
            = ∑ b : Fin Nc, (if p.1 = p.1 then adFlow G d s p.2 b else 0) *
                (if p.1 = q.1 then adFlow G d t b q.2 else 0) := by
              refine Finset.sum_eq_single p.1 ?_ ?_
              · intro l _ hl
                refine Finset.sum_eq_zero fun b _ => ?_
                rw [if_neg (Ne.symm hl), zero_mul]
              · intro hmem; exact absurd (Finset.mem_univ _) hmem
        _ = adFlow G d (s + t) p.2 q.2 := by
              simp [h12]
              simpa [Matrix.mul_apply] using congrFun (congrFun (adFlow_add G d s t) p.2) q.2
    rw [if_pos h12, hmain]
  · rw [if_neg h12]
    refine Finset.sum_eq_zero fun l _ => ?_
    by_cases hl : p.1 = l
    · have hlq : l ≠ q.1 := fun h => h12 (hl.trans h)
      refine Finset.sum_eq_zero fun b _ => ?_
      rw [if_pos hl, if_neg hlq, mul_zero]
    · refine Finset.sum_eq_zero fun b _ => ?_
      rw [if_neg hl, zero_mul]

theorem ymK0ColorMat_transpose {Nc : ℕ} (G : GaugeAlgebra Nc) (d : Fin Nc) (t : ℝ) :
    Matrix.transpose (ymK0ColorMat G d t) = ymK0ColorMat G d (-t) := by
  have had_inv : Matrix.transpose (adFlow G d t) = adFlow G d (-t) := by
    calc Matrix.transpose (adFlow G d t)
        = Matrix.transpose (adFlow G d t) * (adFlow G d t * adFlow G d (-t)) := by
            rw [adFlow_add, add_neg_cancel, adFlow_zero, mul_one]
      _ = (Matrix.transpose (adFlow G d t) * adFlow G d t) * adFlow G d (-t) :=
            (Matrix.mul_assoc _ _ _).symm
      _ = adFlow G d (-t) := by rw [adFlow_transpose_mul, one_mul]
  ext m n
  let p := finProdFinEquiv.symm m
  let q := finProdFinEquiv.symm n
  have hm : m = ymK0Coord Nc p.1 p.2 := by
    simpa [ymK0Coord, p] using (Equiv.apply_symm_apply finProdFinEquiv m).symm
  have hn : n = ymK0Coord Nc q.1 q.2 := by
    simpa [ymK0Coord, q] using (Equiv.apply_symm_apply finProdFinEquiv n).symm
  rw [Matrix.transpose_apply, hm, hn]
  simp only [ymK0ColorMat_coord]
  by_cases h : q.1 = p.1
  · rw [if_pos h, if_pos h.symm]
    simpa [Matrix.transpose_apply] using
      congrFun (congrFun had_inv p.2) q.2
  · rw [if_neg h, if_neg (Ne.symm h)]

theorem ymK0ColorMat_transpose_mul {Nc : ℕ} (G : GaugeAlgebra Nc) (d : Fin Nc) (t : ℝ) :
    Matrix.transpose (ymK0ColorMat G d t) * ymK0ColorMat G d t = 1 := by
  rw [ymK0ColorMat_transpose, ymK0ColorMat_add, neg_add_cancel, ymK0ColorMat_zero]

theorem ymK0ColorMat_mul_transpose {Nc : ℕ} (G : GaugeAlgebra Nc) (d : Fin Nc) (t : ℝ) :
    ymK0ColorMat G d t * Matrix.transpose (ymK0ColorMat G d t) = 1 := by
  rw [ymK0ColorMat_transpose, ymK0ColorMat_add, add_neg_cancel, ymK0ColorMat_zero]

theorem rotPoly_ymK0Color_X {Nc : ℕ} (G : GaugeAlgebra Nc) (d : Fin Nc) (t : ℝ)
    (j : Fin 3) (a : Fin Nc) :
    rotPoly (ymK0ColorMat G d t) (X (ymK0Coord Nc j a) : MvPolynomial (Fin (3 * Nc)) ℂ) =
      ∑ b : Fin Nc, ((adFlow G d t b a : ℝ) : ℂ) • X (ymK0Coord Nc j b) := by
  rw [rotPoly_X, ← Equiv.sum_comp (finProdFinEquiv (m := 3) (n := Nc))]
  rw [Fintype.sum_prod_type]
  change (∑ l : Fin 3, ∑ b : Fin Nc,
      C ((ymK0ColorMat G d t (ymK0Coord Nc l b) (ymK0Coord Nc j a) : ℝ) : ℂ) *
        X (ymK0Coord Nc l b)) = _
  simp only [ymK0ColorMat_coord]
  rw [Finset.sum_eq_single j]
  · refine Finset.sum_congr rfl fun b _ => ?_
    rw [if_pos rfl, smul_eq_C_mul]
  · intro l _ hl
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [if_neg hl]
    simp
  · intro hmem; exact absurd (Finset.mem_univ _) hmem


private theorem rotPoly_ymK0Color_commForm {Nc : ℕ} (G : GaugeAlgebra Nc) (g : ℝ)
    (d : Fin Nc) (t : ℝ) (i : Fin 3) (a : Fin Nc) :
    rotPoly (ymK0ColorMat G d t) (ymK0CommForm Nc g G.f i a) =
      ∑ a' : Fin Nc, ((adFlow G d t a' a : ℝ) : ℂ) •
        ymK0CommForm Nc g G.f i a' := by
  have hinner : ∀ j l : Fin 3,
      rotPoly (ymK0ColorMat G d t) (∑ b : Fin Nc, ∑ c : Fin Nc, ((G.f a b c : ℝ) : ℂ) •
          ((X (ymK0Coord Nc j b) : MvPolynomial (Fin (3 * Nc)) ℂ) *
            X (ymK0Coord Nc l c))) =
        ∑ a' : Fin Nc, ((adFlow G d t a' a : ℝ) : ℂ) •
          (∑ b' : Fin Nc, ∑ c' : Fin Nc, ((G.f a' b' c' : ℝ) : ℂ) •
            ((X (ymK0Coord Nc j b') : MvPolynomial (Fin (3 * Nc)) ℂ) *
              X (ymK0Coord Nc l c'))) := by
    intro j l
    simp only [map_sum, map_smul, map_mul, rotPoly_ymK0Color_X]
    have hprod : ∀ b c : Fin Nc, ((G.f a b c : ℝ) : ℂ) •
        ((∑ b' : Fin Nc, ((adFlow G d t b' b : ℝ) : ℂ) •
            (X (ymK0Coord Nc j b') : MvPolynomial (Fin (3 * Nc)) ℂ)) *
          (∑ c' : Fin Nc, ((adFlow G d t c' c : ℝ) : ℂ) •
            (X (ymK0Coord Nc l c') : MvPolynomial (Fin (3 * Nc)) ℂ))) =
        ∑ b' : Fin Nc, ∑ c' : Fin Nc,
          ((G.f a b c * adFlow G d t b' b * adFlow G d t c' c : ℝ) : ℂ) •
          ((X (ymK0Coord Nc j b') : MvPolynomial (Fin (3 * Nc)) ℂ) *
            X (ymK0Coord Nc l c')) := by
      intro b c
      rw [Finset.sum_mul, Finset.smul_sum]
      refine Finset.sum_congr rfl fun b' _ => ?_
      rw [Finset.mul_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun c' _ => ?_
      rw [smul_mul_assoc, mul_smul_comm, smul_smul, smul_smul]
      exact congrArg (fun z : ℂ =>
        z • ((X (ymK0Coord Nc j b') : MvPolynomial (Fin (3 * Nc)) ℂ) *
          X (ymK0Coord Nc l c'))) (by push_cast; ring)
    simp_rw [hprod]
    have hswap1 : ∀ b : Fin Nc, (∑ c : Fin Nc, ∑ b' : Fin Nc, ∑ c' : Fin Nc,
          ((G.f a b c * adFlow G d t b' b * adFlow G d t c' c : ℝ) : ℂ) •
            ((X (ymK0Coord Nc j b') : MvPolynomial (Fin (3 * Nc)) ℂ) *
              X (ymK0Coord Nc l c'))) =
        ∑ b' : Fin Nc, ∑ c' : Fin Nc, ∑ c : Fin Nc,
          ((G.f a b c * adFlow G d t b' b * adFlow G d t c' c : ℝ) : ℂ) •
            ((X (ymK0Coord Nc j b') : MvPolynomial (Fin (3 * Nc)) ℂ) *
              X (ymK0Coord Nc l c')) := by
      intro b
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b' _ => Finset.sum_comm
    simp_rw [hswap1]
    rw [Finset.sum_comm]
    have hL : (∑ b' : Fin Nc, ∑ b : Fin Nc, ∑ c' : Fin Nc, ∑ c : Fin Nc,
          ((G.f a b c * adFlow G d t b' b * adFlow G d t c' c : ℝ) : ℂ) •
            ((X (ymK0Coord Nc j b') : MvPolynomial (Fin (3 * Nc)) ℂ) *
              X (ymK0Coord Nc l c'))) =
        ∑ b' : Fin Nc, ∑ c' : Fin Nc,
          ((∑ b : Fin Nc, ∑ c : Fin Nc,
            G.f a b c * adFlow G d t b' b * adFlow G d t c' c : ℝ) : ℂ) •
            ((X (ymK0Coord Nc j b') : MvPolynomial (Fin (3 * Nc)) ℂ) *
              X (ymK0Coord Nc l c')) := by
      refine Finset.sum_congr rfl fun b' _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c' _ => ?_
      have hs : (∑ x : Fin Nc, ∑ x_1 : Fin Nc,
            ((G.f a x x_1 * adFlow G d t b' x * adFlow G d t c' x_1 : ℝ) : ℂ) •
              ((X (ymK0Coord Nc j b') : MvPolynomial (Fin (3 * Nc)) ℂ) *
                X (ymK0Coord Nc l c'))) =
          ((∑ b : Fin Nc, ∑ c : Fin Nc,
              G.f a b c * adFlow G d t b' b * adFlow G d t c' c : ℝ) : ℂ) •
            ((X (ymK0Coord Nc j b') : MvPolynomial (Fin (3 * Nc)) ℂ) *
              X (ymK0Coord Nc l c')) := by
        simp_rw [← Finset.sum_smul]
        exact congrArg (fun z : ℂ =>
          z • ((X (ymK0Coord Nc j b') : MvPolynomial (Fin (3 * Nc)) ℂ) *
            X (ymK0Coord Nc l c'))) (by push_cast; rfl)
      exact hs
    have hR : (∑ a' : Fin Nc, ((adFlow G d t a' a : ℝ) : ℂ) •
          ∑ b' : Fin Nc, ∑ c' : Fin Nc, ((G.f a' b' c' : ℝ) : ℂ) •
            ((X (ymK0Coord Nc j b') : MvPolynomial (Fin (3 * Nc)) ℂ) *
              X (ymK0Coord Nc l c'))) =
        ∑ b' : Fin Nc, ∑ c' : Fin Nc,
          ((∑ a' : Fin Nc, adFlow G d t a' a * G.f a' b' c' : ℝ) : ℂ) •
            ((X (ymK0Coord Nc j b') : MvPolynomial (Fin (3 * Nc)) ℂ) *
              X (ymK0Coord Nc l c')) := by
      have hs : ∀ a' : Fin Nc, ((adFlow G d t a' a : ℝ) : ℂ) •
            (∑ b' : Fin Nc, ∑ c' : Fin Nc, ((G.f a' b' c' : ℝ) : ℂ) •
              ((X (ymK0Coord Nc j b') : MvPolynomial (Fin (3 * Nc)) ℂ) *
                X (ymK0Coord Nc l c'))) =
          ∑ b' : Fin Nc, ∑ c' : Fin Nc,
            ((adFlow G d t a' a * G.f a' b' c' : ℝ) : ℂ) •
              ((X (ymK0Coord Nc j b') : MvPolynomial (Fin (3 * Nc)) ℂ) *
                X (ymK0Coord Nc l c')) := by
        intro a'
        simp_rw [Finset.smul_sum, smul_smul]
        refine Finset.sum_congr rfl fun b' _ => Finset.sum_congr rfl fun c' _ => ?_
        push_cast; rfl
      simp_rw [hs]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b' _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c' _ => ?_
      rw [← Finset.sum_smul]
      exact congrArg (fun z : ℂ =>
        z • ((X (ymK0Coord Nc j b') : MvPolynomial (Fin (3 * Nc)) ℂ) *
          X (ymK0Coord Nc l c'))) (by push_cast; rfl)
    rw [hL, hR]
    refine Finset.sum_congr rfl fun b' _ => Finset.sum_congr rfl fun c' _ => ?_
    rw [adFlow_comm_f G d t a b' c']
  simp only [ymK0CommForm, map_smul, map_sum, hinner]
  have hswap1 : ∀ j : Fin 3, (∑ l : Fin 3, ((levi i j l : ℝ) : ℂ) •
      (∑ a' : Fin Nc, ((adFlow G d t a' a : ℝ) : ℂ) •
        ∑ b' : Fin Nc, ∑ c' : Fin Nc, ((G.f a' b' c' : ℝ) : ℂ) •
          ((X (ymK0Coord Nc j b') : MvPolynomial (Fin (3 * Nc)) ℂ) *
            X (ymK0Coord Nc l c')))) =
      ∑ a' : Fin Nc, ∑ l : Fin 3, ((adFlow G d t a' a : ℝ) : ℂ) • (((levi i j l : ℝ) : ℂ) •
        ∑ b' : Fin Nc, ∑ c' : Fin Nc, ((G.f a' b' c' : ℝ) : ℂ) •
          ((X (ymK0Coord Nc j b') : MvPolynomial (Fin (3 * Nc)) ℂ) *
            X (ymK0Coord Nc l c'))) := by
    intro j
    have hs : ∀ l : Fin 3, ((levi i j l : ℝ) : ℂ) •
        (∑ a' : Fin Nc, ((adFlow G d t a' a : ℝ) : ℂ) •
          ∑ b' : Fin Nc, ∑ c' : Fin Nc, ((G.f a' b' c' : ℝ) : ℂ) •
            ((X (ymK0Coord Nc j b') : MvPolynomial (Fin (3 * Nc)) ℂ) *
              X (ymK0Coord Nc l c'))) =
        ∑ a' : Fin Nc, ((adFlow G d t a' a : ℝ) : ℂ) • (((levi i j l : ℝ) : ℂ) •
          ∑ b' : Fin Nc, ∑ c' : Fin Nc, ((G.f a' b' c' : ℝ) : ℂ) •
            ((X (ymK0Coord Nc j b') : MvPolynomial (Fin (3 * Nc)) ℂ) *
              X (ymK0Coord Nc l c'))) := by
      intro l
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun a' _ => smul_comm _ _ _
    rw [Finset.sum_congr rfl fun l _ => hs l, Finset.sum_comm]
  have hstep1 : (∑ j : Fin 3, ∑ l : Fin 3, ((levi i j l : ℝ) : ℂ) •
      ∑ a' : Fin Nc, ((adFlow G d t a' a : ℝ) : ℂ) •
        ∑ b' : Fin Nc, ∑ c' : Fin Nc, ((G.f a' b' c' : ℝ) : ℂ) •
          ((X (ymK0Coord Nc j b') : MvPolynomial (Fin (3 * Nc)) ℂ) *
            X (ymK0Coord Nc l c'))) =
      ∑ j : Fin 3, ∑ a' : Fin Nc, ∑ l : Fin 3, ((adFlow G d t a' a : ℝ) : ℂ) •
        (((levi i j l : ℝ) : ℂ) • ∑ b' : Fin Nc, ∑ c' : Fin Nc, ((G.f a' b' c' : ℝ) : ℂ) •
          ((X (ymK0Coord Nc j b') : MvPolynomial (Fin (3 * Nc)) ℂ) *
            X (ymK0Coord Nc l c'))) :=
    Finset.sum_congr rfl fun j _ => hswap1 j
  rw [hstep1, Finset.sum_comm, Finset.smul_sum]
  refine Finset.sum_congr rfl fun a' _ => ?_
  symm
  rw [smul_comm]
  congr 1
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.smul_sum]

noncomputable def ymK0HamPoly (Nc : ℕ) (g : ℝ) (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ) :
    Module.End ℂ (MvPolynomial (Fin (3 * Nc)) ℂ) :=
  ((1 / 2 : ℝ) : ℂ) •
    ((∑ m : Fin (3 * Nc), momOp m * momOp m) +
      (∑ r : Fin (3 * Nc),
        mulOp (ymK0CommForm Nc g fabc (finProdFinEquiv.symm r).1
            (finProdFinEquiv.symm r).2) *
          mulOp (ymK0CommForm Nc g fabc (finProdFinEquiv.symm r).1
            (finProdFinEquiv.symm r).2)))

theorem ymK0Model_innerHam_pgLp (Nc : ℕ) (g : ℝ) (fabc : Fin Nc → Fin Nc → Fin Nc → ℝ)
    (p : MvPolynomial (Fin (3 * Nc)) ℂ) :
    (ymK0Model Nc g fabc).innerHam ⟨pgLp p, pgLp_mem_core p⟩ =
      pgLp (ymK0HamPoly Nc g fabc p) := by
  rw [Model.innerHam_pgLp (M := ymK0Model Nc g fabc) p]
  congr 1
  simp only [ymK0HamPoly, ymK0Model, LinearMap.smul_apply, LinearMap.add_apply,
    LinearMap.sum_apply, Module.End.mul_apply, mulOp_apply, id]


private theorem momOp_rotPoly_ymK0Color {Nc : ℕ} (G : GaugeAlgebra Nc) (d : Fin Nc) (t : ℝ)
    (j : Fin 3) (a : Fin Nc) (p : MvPolynomial (Fin (3 * Nc)) ℂ) :
    momOp (ymK0Coord Nc j a) (rotPoly (ymK0ColorMat G d t) p) =
      ∑ b : Fin Nc, ((adFlow G d t a b : ℝ) : ℂ) •
        rotPoly (ymK0ColorMat G d t) (momOp (ymK0Coord Nc j b) p) := by
  rw [momOp_rotPoly _ (ymK0ColorMat_mul_transpose G d t),
    ← Equiv.sum_comp (finProdFinEquiv (m := 3) (n := Nc))]
  rw [Fintype.sum_prod_type]
  change (∑ l : Fin 3, ∑ b : Fin Nc,
      C ((ymK0ColorMat G d t (ymK0Coord Nc j a) (ymK0Coord Nc l b) : ℝ) : ℂ) *
        rotPoly (ymK0ColorMat G d t) (momOp (ymK0Coord Nc l b) p)) =
    ∑ b : Fin Nc, ((adFlow G d t a b : ℝ) : ℂ) •
      rotPoly (ymK0ColorMat G d t) (momOp (ymK0Coord Nc j b) p)
  simp only [ymK0ColorMat_coord]
  rw [Finset.sum_eq_single j]
  · refine Finset.sum_congr rfl fun b _ => ?_
    change C ((if j = j then adFlow G d t a b else 0 : ℝ) : ℂ) *
        rotPoly (ymK0ColorMat G d t) (momOp (ymK0Coord Nc j b) p) =
      ((adFlow G d t a b : ℝ) : ℂ) •
        rotPoly (ymK0ColorMat G d t) (momOp (ymK0Coord Nc j b) p)
    rw [if_pos rfl, smul_eq_C_mul]
  · intro l _ hl
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [if_neg (Ne.symm hl)]
    simp
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

private theorem ymK0_hsq_collapse_orth {Nc : ℕ}
    (O : Matrix (Fin (3 * Nc)) (Fin (3 * Nc)) ℝ)
    (R : Matrix (Fin Nc) (Fin Nc) ℝ)
    (hM_orth : ∀ a1 a2 : Fin Nc,
      (∑ a : Fin Nc, R a1 a * R a2 a) = if a1 = a2 then 1 else 0)
    (F : Fin Nc → MvPolynomial (Fin (3 * Nc)) ℂ)
    (p : MvPolynomial (Fin (3 * Nc)) ℂ) :
    (∑ a : Fin Nc, (∑ a' : Fin Nc, ((R a' a : ℝ) : ℂ) • F a') *
        ((∑ a'' : Fin Nc, ((R a'' a : ℝ) : ℂ) • F a'') * rotPoly O p)) =
      ∑ a' : Fin Nc, F a' * (F a' * rotPoly O p) := by
  have h1 : ∀ a : Fin Nc, (∑ a' : Fin Nc, ((R a' a : ℝ) : ℂ) • F a') *
      ((∑ a'' : Fin Nc, ((R a'' a : ℝ) : ℂ) • F a'') * rotPoly O p) =
      ∑ a' : Fin Nc, ∑ a'' : Fin Nc, ((R a' a * R a'' a : ℝ) : ℂ) •
        (F a' * (F a'' * rotPoly O p)) := by
    intro a
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a' _ => ?_
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a'' _ => ?_
    rw [smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul]
    exact congrArg (fun z : ℂ => z • (F a' * (F a'' * rotPoly O p)))
      (by push_cast; rfl)
  have hs1 : (∑ a : Fin Nc, (∑ a' : Fin Nc, ((R a' a : ℝ) : ℂ) • F a') *
        ((∑ a'' : Fin Nc, ((R a'' a : ℝ) : ℂ) • F a'') * rotPoly O p)) =
      ∑ a' : Fin Nc, ∑ a : Fin Nc, ∑ a'' : Fin Nc, ((R a' a * R a'' a : ℝ) : ℂ) •
        (F a' * (F a'' * rotPoly O p)) := by
    rw [Finset.sum_congr rfl fun a _ => h1 a, Finset.sum_comm]
  have hs2 : ∀ a' : Fin Nc,
      (∑ a : Fin Nc, ∑ a'' : Fin Nc, ((R a' a * R a'' a : ℝ) : ℂ) •
        (F a' * (F a'' * rotPoly O p))) =
      F a' * (F a' * rotPoly O p) := by
    intro a'
    rw [Finset.sum_comm]
    rw [Finset.sum_eq_single a']
    · simp_rw [← Finset.sum_smul]
      have hc : ((∑ x : Fin Nc, ((R a' x * R a' x : ℝ) : ℂ))) = 1 := by
        rw [← Complex.ofReal_sum, hM_orth a' a', if_pos rfl, Complex.ofReal_one]
      rw [hc, one_smul]
    · intro a'' _ ha''
      simp_rw [← Finset.sum_smul]
      have hc : ((∑ x : Fin Nc, ((R a' x * R a'' x : ℝ) : ℂ))) = 0 := by
        rw [← Complex.ofReal_sum, hM_orth a' a'', if_neg ha''.symm, Complex.ofReal_zero]
      rw [hc, zero_smul]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  rw [hs1, Finset.sum_congr rfl fun a' _ => hs2 a']

private theorem ymK0_comm_collapse {Nc : ℕ} (G : GaugeAlgebra Nc) (g : ℝ)
    (d : Fin Nc) (t : ℝ) (i : Fin 3) (p : MvPolynomial (Fin (3 * Nc)) ℂ) :
    (∑ a : Fin Nc, mulOp (ymK0CommForm Nc g G.f i a)
        (mulOp (ymK0CommForm Nc g G.f i a) (rotPoly (ymK0ColorMat G d t) p))) =
      rotPoly (ymK0ColorMat G d t)
        (∑ a : Fin Nc, mulOp (ymK0CommForm Nc g G.f i a)
          (mulOp (ymK0CommForm Nc g G.f i a) p)) := by
  have hM_orth : ∀ a1 a2 : Fin Nc,
      (∑ a : Fin Nc, adFlow G d t a1 a * adFlow G d t a2 a) = if a1 = a2 then 1 else 0 :=
    fun a1 a2 => by
      simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using
        congrFun (congrFun (adFlow_mul_transpose G d t) a1) a2
  simp only [mulOp_apply]
  have hR : rotPoly (ymK0ColorMat G d t)
        (∑ a : Fin Nc, ymK0CommForm Nc g G.f i a *
          (ymK0CommForm Nc g G.f i a * p)) =
      ∑ a : Fin Nc,
        (∑ a' : Fin Nc, ((adFlow G d t a' a : ℝ) : ℂ) • ymK0CommForm Nc g G.f i a') *
          ((∑ a'' : Fin Nc, ((adFlow G d t a'' a : ℝ) : ℂ) • ymK0CommForm Nc g G.f i a'') *
            rotPoly (ymK0ColorMat G d t) p) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_mul, map_mul, rotPoly_ymK0Color_commForm]
  exact (ymK0_hsq_collapse_orth (ymK0ColorMat G d t) (adFlow G d t) hM_orth
    (ymK0CommForm Nc g G.f i) p).symm.trans hR.symm

private theorem ymK0_mom_collapse_orth {Nc : ℕ} (G : GaugeAlgebra Nc) (d : Fin Nc) (t : ℝ)
    (hT_orth : ∀ b1 b2 : Fin Nc,
      (∑ a : Fin Nc, adFlow G d t a b1 * adFlow G d t a b2) = if b1 = b2 then 1 else 0)
    (j : Fin 3) (p : MvPolynomial (Fin (3 * Nc)) ℂ) :
    (∑ a : Fin Nc, momOp (ymK0Coord Nc j a)
        (momOp (ymK0Coord Nc j a) (rotPoly (ymK0ColorMat G d t) p))) =
      rotPoly (ymK0ColorMat G d t)
        (∑ a : Fin Nc, momOp (ymK0Coord Nc j a) (momOp (ymK0Coord Nc j a) p)) := by
  have hstep : ∀ a : Fin Nc, momOp (ymK0Coord Nc j a)
        (momOp (ymK0Coord Nc j a) (rotPoly (ymK0ColorMat G d t) p)) =
      ∑ b1 : Fin Nc, ∑ b2 : Fin Nc, ((adFlow G d t a b1 * adFlow G d t a b2 : ℝ) : ℂ) •
        rotPoly (ymK0ColorMat G d t)
          (momOp (ymK0Coord Nc j b1) (momOp (ymK0Coord Nc j b2) p)) := by
    intro a
    rw [momOp_rotPoly_ymK0Color G d t j a p, map_sum]
    have hstep_inner : (∑ b2 : Fin Nc, momOp (ymK0Coord Nc j a)
          (((adFlow G d t a b2 : ℝ) : ℂ) •
            rotPoly (ymK0ColorMat G d t) (momOp (ymK0Coord Nc j b2) p))) =
        ∑ b2 : Fin Nc, ∑ b1 : Fin Nc,
          ((adFlow G d t a b1 * adFlow G d t a b2 : ℝ) : ℂ) •
            rotPoly (ymK0ColorMat G d t)
              (momOp (ymK0Coord Nc j b1) (momOp (ymK0Coord Nc j b2) p)) := by
      refine Finset.sum_congr rfl fun b2 _ => ?_
      rw [LinearMap.map_smul, momOp_rotPoly_ymK0Color G d t j a, Finset.smul_sum]
      refine Finset.sum_congr rfl fun b1 _ => ?_
      have hscalar : ((adFlow G d t a b2 : ℝ) : ℂ) * ((adFlow G d t a b1 : ℝ) : ℂ) =
          ((adFlow G d t a b1 * adFlow G d t a b2 : ℝ) : ℂ) := by
        push_cast; ring
      rw [smul_smul, hscalar]
    rw [hstep_inner, Finset.sum_comm]
  have hs1 : (∑ a : Fin Nc, momOp (ymK0Coord Nc j a)
        (momOp (ymK0Coord Nc j a) (rotPoly (ymK0ColorMat G d t) p))) =
      ∑ b1 : Fin Nc, ∑ a : Fin Nc, ∑ b2 : Fin Nc,
        ((adFlow G d t a b1 * adFlow G d t a b2 : ℝ) : ℂ) •
          rotPoly (ymK0ColorMat G d t)
            (momOp (ymK0Coord Nc j b1) (momOp (ymK0Coord Nc j b2) p)) := by
    rw [Finset.sum_congr rfl fun a _ => hstep a, Finset.sum_comm]
  have hs2 : ∀ b1 : Fin Nc,
      (∑ a : Fin Nc, ∑ b2 : Fin Nc,
        ((adFlow G d t a b1 * adFlow G d t a b2 : ℝ) : ℂ) •
          rotPoly (ymK0ColorMat G d t)
            (momOp (ymK0Coord Nc j b1) (momOp (ymK0Coord Nc j b2) p))) =
      rotPoly (ymK0ColorMat G d t)
        (momOp (ymK0Coord Nc j b1) (momOp (ymK0Coord Nc j b1) p)) := by
    intro b1
    rw [Finset.sum_comm]
    rw [Finset.sum_eq_single b1]
    · simp_rw [← Finset.sum_smul]
      have hc : ((∑ x : Fin Nc, ((adFlow G d t x b1 * adFlow G d t x b1 : ℝ) : ℂ))) = 1 := by
        rw [← Complex.ofReal_sum, hT_orth b1 b1, if_pos rfl, Complex.ofReal_one]
      rw [hc, one_smul]
    · intro b2 _ hb2
      simp_rw [← Finset.sum_smul]
      have hc : ((∑ x : Fin Nc, ((adFlow G d t x b1 * adFlow G d t x b2 : ℝ) : ℂ))) = 0 := by
        rw [← Complex.ofReal_sum, hT_orth b1 b2, if_neg hb2.symm, Complex.ofReal_zero]
      rw [hc, zero_smul]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  rw [hs1, Finset.sum_congr rfl fun b1 _ => hs2 b1, ← map_sum]

private lemma ymK0_sum_reindex {M : Type*} [AddCommMonoid M] {Nc : ℕ}
    (f : Fin 3 → Fin Nc → M) :
    (∑ r : Fin (3 * Nc), f (finProdFinEquiv.symm r).1 (finProdFinEquiv.symm r).2) =
      ∑ i : Fin 3, ∑ a : Fin Nc, f i a := by
  rw [← Equiv.sum_comp (finProdFinEquiv (m := 3) (n := Nc)), Fintype.sum_prod_type]
  simp

private theorem ymK0_mom_collapse {Nc : ℕ} (G : GaugeAlgebra Nc) (d : Fin Nc) (t : ℝ)
    (p : MvPolynomial (Fin (3 * Nc)) ℂ) :
    (∑ m : Fin (3 * Nc), momOp m (momOp m (rotPoly (ymK0ColorMat G d t) p))) =
      rotPoly (ymK0ColorMat G d t)
        (∑ m : Fin (3 * Nc), momOp m (momOp m p)) := by
  have hT_orth : ∀ b1 b2 : Fin Nc,
      (∑ a : Fin Nc, adFlow G d t a b1 * adFlow G d t a b2) = if b1 = b2 then 1 else 0 :=
    fun b1 b2 => by
      simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using
        congrFun (congrFun (adFlow_transpose_mul G d t) b1) b2
  let O := ymK0ColorMat G d t
  have hleft : (∑ m : Fin (3 * Nc), momOp m (momOp m (rotPoly O p))) =
      ∑ j : Fin 3, ∑ a : Fin Nc,
        momOp (ymK0Coord Nc j a) (momOp (ymK0Coord Nc j a) (rotPoly O p)) := by
    rw [← Equiv.sum_comp (finProdFinEquiv (m := 3) (n := Nc)), Fintype.sum_prod_type]
    rfl
  have hsum : (∑ m : Fin (3 * Nc), momOp m (momOp m p)) =
      ∑ j : Fin 3, ∑ a : Fin Nc,
        momOp (ymK0Coord Nc j a) (momOp (ymK0Coord Nc j a) p) := by
    rw [← Equiv.sum_comp (finProdFinEquiv (m := 3) (n := Nc)), Fintype.sum_prod_type]
    rfl
  rw [hleft, hsum]
  have hstep : (∑ j : Fin 3, ∑ a : Fin Nc,
        momOp (ymK0Coord Nc j a) (momOp (ymK0Coord Nc j a) (rotPoly O p))) =
      ∑ j : Fin 3, rotPoly O
        (∑ a : Fin Nc, momOp (ymK0Coord Nc j a) (momOp (ymK0Coord Nc j a) p)) :=
    Finset.sum_congr rfl fun j _ => ymK0_mom_collapse_orth G d t hT_orth j p
  rw [hstep, ← map_sum]

private theorem ymK0_pot_collapse {Nc : ℕ} (G : GaugeAlgebra Nc) (g : ℝ)
    (d : Fin Nc) (t : ℝ) (p : MvPolynomial (Fin (3 * Nc)) ℂ) :
    (∑ r : Fin (3 * Nc),
        mulOp (ymK0CommForm Nc g G.f (finProdFinEquiv.symm r).1
            (finProdFinEquiv.symm r).2)
          (mulOp (ymK0CommForm Nc g G.f (finProdFinEquiv.symm r).1
            (finProdFinEquiv.symm r).2) (rotPoly (ymK0ColorMat G d t) p))) =
      rotPoly (ymK0ColorMat G d t)
        (∑ r : Fin (3 * Nc),
          mulOp (ymK0CommForm Nc g G.f (finProdFinEquiv.symm r).1
              (finProdFinEquiv.symm r).2)
            (mulOp (ymK0CommForm Nc g G.f (finProdFinEquiv.symm r).1
              (finProdFinEquiv.symm r).2) p)) := by
  let O := ymK0ColorMat G d t
  let F : Fin 3 → Fin Nc → MvPolynomial (Fin (3 * Nc)) ℂ :=
    fun i a => ymK0CommForm Nc g G.f i a
  change (∑ r : Fin (3 * Nc),
      mulOp (F (finProdFinEquiv.symm r).1 (finProdFinEquiv.symm r).2)
        (mulOp (F (finProdFinEquiv.symm r).1 (finProdFinEquiv.symm r).2)
          (rotPoly O p))) =
    rotPoly O (∑ r : Fin (3 * Nc),
      mulOp (F (finProdFinEquiv.symm r).1 (finProdFinEquiv.symm r).2)
        (mulOp (F (finProdFinEquiv.symm r).1 (finProdFinEquiv.symm r).2) p))
  rw [ymK0_sum_reindex (fun i a => mulOp (F i a) (mulOp (F i a) (rotPoly O p)))]
  rw [ymK0_sum_reindex (fun i a => mulOp (F i a) (mulOp (F i a) p))]
  have hstep : (∑ i : Fin 3, ∑ a : Fin Nc,
        mulOp (F i a) (mulOp (F i a) (rotPoly O p))) =
      ∑ i : Fin 3, rotPoly O (∑ a : Fin Nc, mulOp (F i a) (mulOp (F i a) p)) :=
    Finset.sum_congr rfl fun i _ => ymK0_comm_collapse G g d t i p
  rw [hstep, ← map_sum]

private theorem rotPoly_ymK0HamPoly {Nc : ℕ} (G : GaugeAlgebra Nc) (g : ℝ)
    (d : Fin Nc) (t : ℝ) (p : MvPolynomial (Fin (3 * Nc)) ℂ) :
    rotPoly (ymK0ColorMat G d t) (ymK0HamPoly Nc g G.f p) =
      ymK0HamPoly Nc g G.f (rotPoly (ymK0ColorMat G d t) p) := by
  have hmom := ymK0_mom_collapse G d t p
  have hpot := ymK0_pot_collapse G g d t p
  simp only [ymK0HamPoly, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.sum_apply,
    Module.End.mul_apply, map_smul, map_add]
  rw [← hmom, ← hpot]


noncomputable def ymK0ColorFlowOp {Nc : ℕ} (G : GaugeAlgebra Nc) (d : Fin Nc) (t : ℝ) :
    L2d (3 * Nc) ≃ₗᵢ[ℂ] L2d (3 * Nc) where
  toFun := parityL2 (ymK0ColorMat_transpose_mul G d t)
  invFun := parityL2 (ymK0ColorMat_transpose_mul G d (-t))
  map_add' := (parityL2 (ymK0ColorMat_transpose_mul G d t)).map_add
  map_smul' := (parityL2 (ymK0ColorMat_transpose_mul G d t)).map_smul
  norm_map' := (parityL2 (ymK0ColorMat_transpose_mul G d t)).norm_map
  left_inv x := by
    have hcont₁ : Continuous fun y : L2d (3 * Nc) =>
        parityL2 (ymK0ColorMat_transpose_mul G d (-t))
          (parityL2 (ymK0ColorMat_transpose_mul G d t) y) :=
      (parityL2 _).continuous.comp (parityL2 _).continuous
    have hcore : Set.EqOn (fun y : L2d (3 * Nc) =>
        parityL2 (ymK0ColorMat_transpose_mul G d (-t))
          (parityL2 (ymK0ColorMat_transpose_mul G d t) y)) id
        (polyGaussCore (d := 3 * Nc)) := by
      intro y ⟨p, hp⟩
      rw [← hp]
      change parityL2 (ymK0ColorMat_transpose_mul G d (-t))
        (parityL2 (ymK0ColorMat_transpose_mul G d t) (pgLp p)) = pgLp p
      rw [parityL2_pgLp, parityL2_pgLp, rotPoly_mul, ymK0ColorMat_add, neg_add_cancel,
        ymK0ColorMat_zero, rotPoly_one]
      rfl
    exact congrFun (Continuous.ext_on polyGaussCore_dense hcont₁ continuous_id hcore) x
  right_inv x := by
    have hcont₁ : Continuous fun y : L2d (3 * Nc) =>
        parityL2 (ymK0ColorMat_transpose_mul G d t)
          (parityL2 (ymK0ColorMat_transpose_mul G d (-t)) y) :=
      (parityL2 _).continuous.comp (parityL2 _).continuous
    have hcore : Set.EqOn (fun y : L2d (3 * Nc) =>
        parityL2 (ymK0ColorMat_transpose_mul G d t)
          (parityL2 (ymK0ColorMat_transpose_mul G d (-t)) y)) id
        (polyGaussCore (d := 3 * Nc)) := by
      intro y ⟨p, hp⟩
      rw [← hp]
      change parityL2 (ymK0ColorMat_transpose_mul G d t)
        (parityL2 (ymK0ColorMat_transpose_mul G d (-t)) (pgLp p)) = pgLp p
      rw [parityL2_pgLp, parityL2_pgLp, rotPoly_mul, ymK0ColorMat_add, add_neg_cancel,
        ymK0ColorMat_zero, rotPoly_one]
      rfl
    exact congrFun (Continuous.ext_on polyGaussCore_dense hcont₁ continuous_id hcore) x

theorem ymK0ColorFlowOp_pgLp {Nc : ℕ} (G : GaugeAlgebra Nc) (d : Fin Nc) (t : ℝ)
    (p : MvPolynomial (Fin (3 * Nc)) ℂ) :
    ymK0ColorFlowOp G d t (pgLp p) =
      pgLp (rotPoly (ymK0ColorMat G d t) p) :=
  parityL2_pgLp (ymK0ColorMat_transpose_mul G d t) p

theorem ymK0ColorFlowOp_mem_core {Nc : ℕ} (G : GaugeAlgebra Nc) (d : Fin Nc) (t : ℝ)
    (v : polyGaussCore (d := 3 * Nc)) :
    ymK0ColorFlowOp G d t (v : L2d (3 * Nc)) ∈ polyGaussCore (d := 3 * Nc) := by
  obtain ⟨p, hp⟩ := v.2
  have hp' : (v : L2d (3 * Nc)) = pgLp p := hp.symm
  rw [hp', ymK0ColorFlowOp_pgLp]
  exact pgLp_mem_core _

theorem ymK0ColorFlowOp_symm_mem_core {Nc : ℕ} (G : GaugeAlgebra Nc) (d : Fin Nc) (t : ℝ)
    (v : polyGaussCore (d := 3 * Nc)) :
    (ymK0ColorFlowOp G d t).symm (v : L2d (3 * Nc)) ∈ polyGaussCore (d := 3 * Nc) := by
  obtain ⟨p, hp⟩ := v.2
  have hp' : (v : L2d (3 * Nc)) = pgLp p := hp.symm
  rw [hp']
  change parityL2 (ymK0ColorMat_transpose_mul G d (-t)) (pgLp p) ∈ polyGaussCore (d := 3 * Nc)
  rw [parityL2_pgLp]
  exact pgLp_mem_core _

private theorem ymK0ColorFlowOp_comm_innerHam_pgLp {Nc : ℕ} (G : GaugeAlgebra Nc) (g : ℝ)
    (d : Fin Nc) (t : ℝ) (p : MvPolynomial (Fin (3 * Nc)) ℂ) :
    ymK0ColorFlowOp G d t
        ((ymK0Model Nc g G.f).innerHam ⟨pgLp p, pgLp_mem_core p⟩) =
      (ymK0Model Nc g G.f).innerHam
        ⟨pgLp (rotPoly (ymK0ColorMat G d t) p), pgLp_mem_core _⟩ := by
  rw [ymK0Model_innerHam_pgLp, ymK0ColorFlowOp_pgLp,
    ymK0Model_innerHam_pgLp, rotPoly_ymK0HamPoly]

theorem ymK0ColorFlowOp_comm_innerHam {Nc : ℕ} (G : GaugeAlgebra Nc) (g : ℝ) (d : Fin Nc)
    (t : ℝ) (v : polyGaussCore (d := 3 * Nc)) :
    ymK0ColorFlowOp G d t ((ymK0Model Nc g G.f).innerHam v) =
      (ymK0Model Nc g G.f).innerHam
        ⟨ymK0ColorFlowOp G d t (v : L2d (3 * Nc)), ymK0ColorFlowOp_mem_core G d t v⟩ := by
  obtain ⟨p, hp⟩ := v.2
  have hv1 : (v : L2d (3 * Nc)) = pgLp p := hp.symm
  have hv : v = ⟨pgLp p, pgLp_mem_core p⟩ := Subtype.ext hv1
  have hL : ymK0ColorFlowOp G d t ((ymK0Model Nc g G.f).innerHam v) =
      ymK0ColorFlowOp G d t ((ymK0Model Nc g G.f).innerHam ⟨pgLp p, pgLp_mem_core p⟩) :=
    congrArg (fun u : polyGaussCore (d := 3 * Nc) =>
      ymK0ColorFlowOp G d t ((ymK0Model Nc g G.f).innerHam u)) hv
  have hpg : ymK0ColorFlowOp G d t (v : L2d (3 * Nc)) =
      pgLp (rotPoly (ymK0ColorMat G d t) p) :=
    (congrArg (ymK0ColorFlowOp G d t) hv1).trans (ymK0ColorFlowOp_pgLp G d t p)
  have hR : (ymK0Model Nc g G.f).innerHam
        ⟨ymK0ColorFlowOp G d t (v : L2d (3 * Nc)), ymK0ColorFlowOp_mem_core G d t v⟩ =
      (ymK0Model Nc g G.f).innerHam
        ⟨pgLp (rotPoly (ymK0ColorMat G d t) p), pgLp_mem_core _⟩ :=
    congrArg (ymK0Model Nc g G.f).innerHam (Subtype.ext hpg)
  exact hL.trans ((ymK0ColorFlowOp_comm_innerHam_pgLp G g d t p).trans hR.symm)

/-- **Unconditional colour-rotation commutation with the `k = 0` inner Friedrichs
Stone flow**: for every `G : GaugeAlgebra Nc`, `d : Fin Nc`, and `t, s : ℝ`,
`ymK0ColorFlowOp G d t` commutes with `exp(-i s (h(0))_F)`. -/
theorem ymK0ColorFlowOp_comm_stoneFlows {Nc : ℕ} (G : GaugeAlgebra Nc) (g : ℝ)
    (d : Fin Nc) (t : ℝ) :
    (∀ s : ℝ,
      (ymK0ColorFlowOp G d t).toLinearIsometry.toContinuousLinearMap.comp
          ((ymK0InnerFriedrichsUSA Nc g G.f).stoneU s) =
        ((ymK0InnerFriedrichsUSA Nc g G.f).stoneU s).comp
          (ymK0ColorFlowOp G d t).toLinearIsometry.toContinuousLinearMap) ∧
    (∀ s : ℝ,
      (gammaBosonicEquiv (L2dSpace (3 * Nc))
          (ymK0ColorFlowOp G d t)).toLinearIsometry.toContinuousLinearMap.comp
          ((hbosonicFriedrichsUSA (ymK0PosSymOp Nc g G.f)
            (ymK0PosSymOp_dense Nc g G.f)).stoneU s) =
        ((hbosonicFriedrichsUSA (ymK0PosSymOp Nc g G.f)
            (ymK0PosSymOp_dense Nc g G.f)).stoneU s).comp
          (gammaBosonicEquiv (L2dSpace (3 * Nc))
            (ymK0ColorFlowOp G d t)).toLinearIsometry.toContinuousLinearMap) :=
  unitary_comm_friedrichsStoneFlow_of_core (Hs := L2dSpace (3 * Nc))
    (ymK0PosSymOp Nc g G.f) (ymK0PosSymOp_dense Nc g G.f)
    (ymK0_inner_esa Nc g G.f) (ymK0ColorFlowOp G d t)
    (ymK0ColorFlowOp_mem_core G d t) (ymK0ColorFlowOp_symm_mem_core G d t)
    (ymK0ColorFlowOp_comm_innerHam G g d t)

theorem ymK0ColorFlowOp_comm_innerStoneFlow {Nc : ℕ} (G : GaugeAlgebra Nc) (g : ℝ)
    (d : Fin Nc) (t s : ℝ) :
    (ymK0ColorFlowOp G d t).toLinearIsometry.toContinuousLinearMap.comp
        ((ymK0InnerFriedrichsUSA Nc g G.f).stoneU s) =
      ((ymK0InnerFriedrichsUSA Nc g G.f).stoneU s).comp
        (ymK0ColorFlowOp G d t).toLinearIsometry.toContinuousLinearMap :=
  (ymK0ColorFlowOp_comm_stoneFlows G g d t).1 s

/-- **The global colour rotation commutes with the `k = 0` inner spectral PVM.** -/
theorem ymK0ColorFlowOp_comm_ymK0InnerPvm {Nc : ℕ} (G : GaugeAlgebra Nc) (g : ℝ)
    (d : Fin Nc) (t : ℝ) {E : Set ℝ} (hE : MeasurableSet E) :
    (ymK0ColorFlowOp G d t).toLinearIsometry.toContinuousLinearMap.comp
        ((ymK0InnerPvm Nc g G.f).p E) =
      ((ymK0InnerPvm Nc g G.f).p E).comp
        (ymK0ColorFlowOp G d t).toLinearIsometry.toContinuousLinearMap := by
  have h := ym_pvm_comm_of_comm_stoneFlow (ymK0InnerFriedrichsUSA Nc g G.f)
    (ymK0ColorFlowOp G d t) (ymK0ColorFlowOp_comm_innerStoneFlow G g d t)
    (E := E) hE
  simpa [ymK0InnerPvm, ymK0InnerCayleyCLM, ymK0InnerCayley_isStarNormal,
    ymK0InnerEnergy, measurable_ymK0InnerEnergy] using h



theorem ymK0ColorFlowOp_l2Real {Nc : ℕ} (G : GaugeAlgebra Nc) (d : Fin Nc) (t : ℝ)
    {ψ : L2d (3 * Nc)} (hψ : L2Real ψ) :
    L2Real (ymK0ColorFlowOp G d t ψ) := by
  let hO := ymK0ColorMat_transpose_mul G d t
  have hcomp : (ymK0ColorFlowOp G d t ψ) =ᵐ[volume]
      fun y : Vd (3 * Nc) => ψ (rotIso hO y) :=
    Lp.coeFn_compMeasurePreserving ψ (rotIso hO).measurePreserving
  have hpull : ∀ᵐ y : Vd (3 * Nc), (ψ (rotIso hO y)).im = 0 := by
    simpa [Function.comp_def] using
      (rotIso hO).measurePreserving.quasiMeasurePreserving.ae_eq_comp
        (g := fun x : Vd (3 * Nc) => (ψ x).im) (g' := fun _ => 0) hψ
  filter_upwards [hcomp, hpull] with y hy hp
  rw [hy, hp]

theorem ymK0ColorFlowOp_comp {Nc : ℕ} (G : GaugeAlgebra Nc) (d : Fin Nc) (s t : ℝ) :
    ∀ ψ : L2d (3 * Nc),
      ymK0ColorFlowOp G d s (ymK0ColorFlowOp G d t ψ) =
        ymK0ColorFlowOp G d (s + t) ψ := by
  intro ψ
  have hcont₁ : Continuous fun y : L2d (3 * Nc) =>
      ymK0ColorFlowOp G d s (ymK0ColorFlowOp G d t y) :=
    (ymK0ColorFlowOp G d s).continuous.comp (ymK0ColorFlowOp G d t).continuous
  have hcont₂ : Continuous fun y : L2d (3 * Nc) =>
      ymK0ColorFlowOp G d (s + t) y :=
    (ymK0ColorFlowOp G d (s + t)).continuous
  refine congrFun (Continuous.ext_on polyGaussCore_dense hcont₁ hcont₂ ?_) ψ
  intro y ⟨p, hp⟩
  rw [← hp]
  change ymK0ColorFlowOp G d s (ymK0ColorFlowOp G d t (pgLp p)) =
    ymK0ColorFlowOp G d (s + t) (pgLp p)
  rw [ymK0ColorFlowOp_pgLp, ymK0ColorFlowOp_pgLp, ymK0ColorFlowOp_pgLp,
    rotPoly_mul, ymK0ColorMat_add]

set_option maxHeartbeats 4000000 in
-- The PVM and simple-ground uniqueness steps need a larger elaboration budget.
theorem ymK0_simpleGround_real_colorInvariant {Nc : ℕ} (G : GaugeAlgebra Nc) (g : ℝ)
    (d : Fin Nc) {μ : ℝ} (hsimple : HasK0InnerSimpleGroundState Nc g G.f μ) :
    ∃ ψ : (ymK0InnerFriedrichsUSA Nc g G.f).domain,
      ‖(ψ : L2d (3 * Nc))‖ = 1 ∧
      (ymK0InnerFriedrichsUSA Nc g G.f).op ψ =
        (μ : ℂ) • (ψ : L2d (3 * Nc)) ∧
      L2Real (ψ : L2d (3 * Nc)) ∧
      ∀ t : ℝ, ymK0ColorFlowOp G d t (ψ : L2d (3 * Nc)) = (ψ : L2d (3 * Nc)) := by
  let P := ymK0PosSymOp Nc g G.f
  let A := ymK0InnerFriedrichsUSA Nc g G.f
  obtain ⟨ψ0, hψ0norm, hψ0eig, huniq⟩ := hsimple
  have hdense : Dense (P.dom : Set (L2d (3 * Nc))) := ymK0PosSymOp_dense Nc g G.f
  have hT : IsSelfAdjointExtension (ymK0Model Nc g G.f).innerHam A.op := by
    have hext : IsSelfAdjointExtension P.op (friedrichsOp P hdense) :=
      isSelfAdjointExtension_of_positive
        (friedrichsOp_isPositiveSelfAdjointExtension P hdense)
    simpa only [A, P, ymK0InnerFriedrichsUSA, friedrichsUSA_op, ymK0PosSymOp] using hext
  obtain ⟨hdomC, hopC⟩ :=
    BookProof.Phi4.conjL2_extension_intertwines (ymK0Model Nc g G.f) hT
  have hstar_mem : ∀ x : A.domain, star (x : L2d (3 * Nc)) ∈ A.domain := by
    intro x
    simpa only [conjL2_def] using hdomC x
  have hstar_comm : ∀ (x : A.domain) (hx : star (x : L2d (3 * Nc)) ∈ A.domain),
      star (A.op x) = A.op ⟨star (x : L2d (3 * Nc)), hx⟩ := by
    intro x hx
    simpa only [conjL2_def] using hopC x (by simpa only [conjL2_def] using hx)
  have hψ0ne : (ψ0 : L2d (3 * Nc)) ≠ 0 := by
    intro hzero
    rw [hzero] at hψ0norm
    simp at hψ0norm
  obtain ⟨φ, hφnorm, hφreal, hφeig⟩ :=
    exists_l2Real_eigenvector_of_conjInvariant A.domain A.op hstar_mem hstar_comm
      hψ0eig hψ0ne
  refine ⟨φ, hφnorm, hφeig, hφreal, ?_⟩
  intro t
  have hfix_half : ∀ s : ℝ, ∃ c : ℂ,
      ymK0ColorFlowOp G d s (φ : L2d (3 * Nc)) = c • (φ : L2d (3 * Nc)) ∧
        c * c = 1 := by
    intro s
    have hPfix : (ymK0InnerPvm Nc g G.f).p ({μ} : Set ℝ) (φ : L2d (3 * Nc)) =
        (φ : L2d (3 * Nc)) :=
      ymK0InnerPvm_singleton_ground_eq_self Nc g G.f φ hφeig
    have hcomm := ymK0ColorFlowOp_comm_ymK0InnerPvm G g d s (measurableSet_singleton μ)
    have hPfixU : (ymK0InnerPvm Nc g G.f).p ({μ} : Set ℝ)
        (ymK0ColorFlowOp G d s (φ : L2d (3 * Nc))) =
        ymK0ColorFlowOp G d s (φ : L2d (3 * Nc)) := by
      have h : ymK0ColorFlowOp G d s ((ymK0InnerPvm Nc g G.f).p ({μ} : Set ℝ)
            (φ : L2d (3 * Nc))) =
          (ymK0InnerPvm Nc g G.f).p ({μ} : Set ℝ)
            (ymK0ColorFlowOp G d s (φ : L2d (3 * Nc))) := by
        simpa only [ContinuousLinearMap.comp_apply] using
          DFunLike.congr_fun hcomm (φ : L2d (3 * Nc))
      rw [hPfix] at h
      exact h.symm
    obtain ⟨x, hxcoe, hxop⟩ :=
      ymK0InnerPvm_singleton_range_eigen Nc g G.f
        (ymK0ColorFlowOp G d s (φ : L2d (3 * Nc))) hPfixU
    have hxeig : A.op x = (μ : ℂ) • (x : L2d (3 * Nc)) := by
      rw [hxop, hxcoe]
    obtain ⟨c0, hc0⟩ := huniq φ hφeig
    have hc0norm : ‖c0‖ = 1 := by
      have hnorm : ‖(φ : L2d (3 * Nc))‖ = ‖c0‖ * ‖(ψ0 : L2d (3 * Nc))‖ := by
        rw [hc0, norm_smul]
      rw [hφnorm, hψ0norm, mul_one] at hnorm
      exact hnorm.symm
    have hc0ne : c0 ≠ 0 := by
      intro hzero
      rw [hzero] at hc0norm
      simp at hc0norm
    obtain ⟨c, hc⟩ := huniq x hxeig
    let c' : ℂ := c * c0⁻¹
    have hc'_mul : c' * c0 = c := by
      dsimp only [c']
      rw [mul_assoc, inv_mul_cancel₀ hc0ne, mul_one]
    have hUs : ymK0ColorFlowOp G d s (φ : L2d (3 * Nc)) =
        c' • (φ : L2d (3 * Nc)) := by
      rw [← hxcoe, hc, hc0, smul_smul, ← hc'_mul]
    have hnormc : ‖c'‖ = 1 := by
      have hU : ‖ymK0ColorFlowOp G d s (φ : L2d (3 * Nc))‖ =
          ‖(φ : L2d (3 * Nc))‖ :=
        (ymK0ColorFlowOp G d s).norm_map (φ : L2d (3 * Nc))
      rw [hUs, norm_smul, hφnorm, mul_one] at hU
      exact hU
    have hUreal : L2Real (ymK0ColorFlowOp G d s (φ : L2d (3 * Nc))) :=
      ymK0ColorFlowOp_l2Real G d s hφreal
    have hc_real : c'.im = 0 := by
      have hin : (inner ℂ (φ : L2d (3 * Nc))
          (ymK0ColorFlowOp G d s (φ : L2d (3 * Nc)))).im = 0 :=
        inner_im_eq_zero_of_l2Real hφreal hUreal
      have hval : inner ℂ (φ : L2d (3 * Nc))
          (ymK0ColorFlowOp G d s (φ : L2d (3 * Nc))) = c' := by
        rw [hUs, inner_smul_right, inner_self_eq_norm_sq_to_K, hφnorm]
        norm_num
      rwa [hval] at hin
    have hc2 : c' * c' = 1 := by
      have hcext : c' = ((c'.re : ℝ) : ℂ) := Complex.ext rfl (by simpa using hc_real)
      have hcabs : |c'.re| = 1 := by
        rw [hcext, Complex.norm_real, Real.norm_eq_abs] at hnormc
        exact hnormc
      have hre2 : c'.re * c'.re = 1 := by
        have hs := sq_abs c'.re
        rw [hcabs] at hs
        norm_num at hs
        linarith
      rw [hcext, ← Complex.ofReal_mul, hre2, Complex.ofReal_one]
    exact ⟨c', hUs, hc2⟩
  obtain ⟨c, hc, hc2⟩ := hfix_half (t / 2)
  have ht : t / 2 + t / 2 = t := by ring
  calc
    ymK0ColorFlowOp G d t (φ : L2d (3 * Nc))
        = ymK0ColorFlowOp G d (t / 2 + t / 2) (φ : L2d (3 * Nc)) := by rw [ht]
    _ = ymK0ColorFlowOp G d (t / 2)
        (ymK0ColorFlowOp G d (t / 2) (φ : L2d (3 * Nc))) :=
          (ymK0ColorFlowOp_comp G d (t / 2) (t / 2) (φ : L2d (3 * Nc))).symm
    _ = ymK0ColorFlowOp G d (t / 2) (c • (φ : L2d (3 * Nc))) := by rw [hc]
    _ = c • ymK0ColorFlowOp G d (t / 2) (φ : L2d (3 * Nc)) := by rw [map_smul]
    _ = c • (c • (φ : L2d (3 * Nc))) := by rw [hc]
    _ = (c * c) • (φ : L2d (3 * Nc)) := by rw [smul_smul]
    _ = (φ : L2d (3 * Nc)) := by rw [hc2, one_smul]

end BookProof.YangMillsK0ExcitationGap
