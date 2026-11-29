import BookProof.Qym.ChapterYangMillsBandBounds
import BookProof.Qym.ChapterYangMillsQuarticEntry
import BookProof.Qym.ChapterYangMillsQuarticGateRefutation
import BookProof.Qym.ChapterYangMillsSingleSlotRow
import BookProof.Qym.ChapterYangMillsAbelianGate
import BookProof.Qed.ChapterQedAbelianConsolidation
import BookProof.RoadmapAudit.AxiomAudit

/-!
Axiom audit for the 2026-09-07 wave: the **band calculus of arbitrary order** and the
Hermite matrix data (sparsity, band radius, entry bounds) of the **full non-abelian**
gauge-fixed Yang–Mills Hamiltonian; the **Faddeev–Popov ghost sector** of the gauge-fixed
Yang–Mills Hamiltonian and its essential self-adjointness in the abelian (QED) case; and the
abelian/QED consolidation index.

It also audits the 2026-11-28 quartic wave of `BookProof/Qym/ChapterYangMillsQuarticCoeff.lean`
and `BookProof/Qym/ChapterYangMillsQuarticEntry.lean`: the **quartic coefficient** of the squared
magnetic field for all three spatial components, the **matrix element** of that square in the
product Hermite basis, the exactness of the diagonal summand (its complement is zero), and the
summation of the three components into the magnetic half of a column of `ymHermCol`; and the
vanishing of the **momentum half** at the quartic row, which leaves the entry as half the magnetic
half; and the **exact column entry**, for which the other `23` magnetic components are shown to
have zero coefficient at that row.

Every result below must report only `propext`, `Classical.choice` and `Quot.sound`.
-/

-- The band calculus of arbitrary order.
#audit_axioms BookProof.HermiteBandHigher.gpow_mono
#audit_axioms BookProof.HermiteBandHigher.gpow_add
#audit_axioms BookProof.HermiteBandHigher.Band.monoR
#audit_axioms BookProof.HermiteBandHigher.Band.monoG
#audit_axioms BookProof.HermiteBandHigher.Band.compGen
#audit_axioms BookProof.HermiteBandHigher.IsBandR.comp
#audit_axioms BookProof.HermiteBandHigher.IsBandR.add
#audit_axioms BookProof.HermiteBandHigher.IsBandR.sum
#audit_axioms BookProof.HermiteBandHigher.IsBandDeg.comp
#audit_axioms BookProof.HermiteBandHigher.isBandR1_mulXPoly
#audit_axioms BookProof.HermiteBandHigher.isBandR1_momPoly
#audit_axioms BookProof.HermiteBandHigher.isBandR_one_op
#audit_axioms BookProof.HermiteBandHigher.isBandDeg_mulOp_multiset
#audit_axioms BookProof.HermiteBandHigher.isBandDeg_mulOp_monomial
#audit_axioms BookProof.HermiteBandHigher.isBandDeg_mulOp

-- The Yang–Mills matrix data.
#audit_axioms BookProof.YangMillsBandBounds.ymHermOp_eq
#audit_axioms BookProof.YangMillsBandBounds.ymHermCol_eq
#audit_axioms BookProof.YangMillsBandBounds.isHermCol_ymHermCol
#audit_axioms BookProof.YangMillsBandBounds.isBandR2_magMulOp
#audit_axioms BookProof.YangMillsBandBounds.isBandR4_ymPoly
#audit_axioms BookProof.YangMillsBandBounds.gradedBand_of_isBandR
#audit_axioms BookProof.YangMillsBandBounds.ym_hermCol_band_bounds

-- The quartic coefficient of the squared magnetic field (all three spatial components).
#audit_axioms BookProof.YangMillsQuartic.coeff_magQuad_sq
#audit_axioms BookProof.YangMillsQuartic.coeff_magQuad_cross
#audit_axioms BookProof.YangMillsQuartic.coeff_sq_two_terms
#audit_axioms BookProof.YangMillsQuartic.coeff_magPoly_sq_one
#audit_axioms BookProof.YangMillsQuartic.coeff_magPoly_sq_zero
#audit_axioms BookProof.YangMillsQuartic.coeff_magPoly_sq_two
#audit_axioms BookProof.YangMillsQuartic.squareCoeff_ne_zero
#audit_axioms BookProof.YangMillsQuartic.exists_quartic_coeff
#audit_axioms BookProof.YangMillsQuartic.exists_quartic_coeff_zero
#audit_axioms BookProof.YangMillsQuartic.exists_quartic_coeff_two

-- The matrix element of the magnetic square, its exact diagonal summand, and the three-component
-- summation into the magnetic half of `ymHermCol`.
#audit_axioms BookProof.HermiteMvMatrixElement.inner_mulOp_hermiteMv_eq_sum
#audit_axioms BookProof.YangMillsQuarticEntry.magPoly_sq_matrix_element
#audit_axioms BookProof.YangMillsQuarticEntry.weight_twoTwoAt
#audit_axioms BookProof.YangMillsQuarticEntry.magPoly_sq_entry_eq_coeff_mul_weight_add_rest
#audit_axioms BookProof.YangMillsQuarticEntry.degree_twoTwoAt
#audit_axioms BookProof.YangMillsQuarticEntry.eq_of_le_of_degree_le
#audit_axioms BookProof.YangMillsQuarticEntry.neighbor_weight_eq_zero
#audit_axioms BookProof.YangMillsQuarticEntry.magPoly_sq_entry_eq_coeff_mul_weight
#audit_axioms BookProof.YangMillsQuarticEntry.magPoly_sq_rest_eq_zero
#audit_axioms BookProof.YangMillsQuarticEntry.ymEnum_quartic_row
#audit_axioms BookProof.YangMillsQuarticEntry.ymHermCol_entry_decomposition
#audit_axioms BookProof.YangMillsQuarticEntry.ymHermCol_quartic_summand
#audit_axioms BookProof.YangMillsQuarticEntry.magPoly_sq_entry_three
#audit_axioms BookProof.YangMillsQuarticEntry.sum_fin24_decode
#audit_axioms BookProof.YangMillsQuarticEntry.ymHermCol_magnetic_half_three_components
#audit_axioms BookProof.YangMillsQuarticEntry.ymHermCol_entry_three_components
#audit_axioms BookProof.YangMillsQuarticEntry.ymHermCol_magHalf_diagonal
#audit_axioms BookProof.YangMillsQuarticEntry.ymHermCol_three_diagonal

-- The momentum half vanishes at the quartic row.
#audit_axioms BookProof.YangMillsQuarticEntry.momPoly_hpsi
#audit_axioms BookProof.YangMillsQuarticEntry.inner_smul_hpsi_eq_zero
#audit_axioms BookProof.YangMillsQuarticEntry.momPoly_sq_entry_eq_zero_of_two_support
#audit_axioms BookProof.YangMillsQuarticEntry.idxA_ne_of_ne
#audit_axioms BookProof.YangMillsQuarticEntry.momOp_sq_quartic_entry_eq_zero
#audit_axioms BookProof.YangMillsQuarticEntry.ymHermCol_momentum_half_eq_zero
#audit_axioms BookProof.YangMillsQuarticEntry.ymHermCol_entry_eq_half_magnetic
#audit_axioms BookProof.YangMillsQuarticEntry.ymHermCol_entry_at_magPair_row

-- The other 23 magnetic components vanish at the quartic row, and the entry is exact.
#audit_axioms BookProof.YangMillsQuarticEntry.slotDeg_add
#audit_axioms BookProof.YangMillsQuarticEntry.slotDeg_single_zero
#audit_axioms BookProof.YangMillsQuarticEntry.slotDeg_single_self
#audit_axioms BookProof.YangMillsQuarticEntry.slotDeg_twoTwoAt_left
#audit_axioms BookProof.YangMillsQuarticEntry.slotDeg_twoTwoAt
#audit_axioms BookProof.YangMillsQuarticEntry.mono_ne_twoTwoAt_of_slot_free
#audit_axioms BookProof.YangMillsQuarticEntry.coeff_X_four_eq_zero_of_slot_free
#audit_axioms BookProof.YangMillsQuarticEntry.coeff_magQuad_mul_eq_zero_of_slot_free
#audit_axioms BookProof.YangMillsQuarticEntry.coeff_pairForm_sq_eq_zero
#audit_axioms BookProof.YangMillsQuarticEntry.coeff_magPoly_zero_sq_eq_zero_of_slot_free
#audit_axioms BookProof.YangMillsQuarticEntry.coeff_magPoly_one_sq_eq_zero_of_slot_free
#audit_axioms BookProof.YangMillsQuarticEntry.coeff_magPoly_two_sq_eq_zero_of_slot_free
#audit_axioms BookProof.YangMillsQuarticEntry.coeff_magPoly_sq_eq_zero_of_slot_free
#audit_axioms BookProof.YangMillsQuarticEntry.magPoly_sq_entry_eq_zero_of_slot_free
#audit_axioms BookProof.YangMillsQuarticEntry.coeff_magPoly_sq_of_magPair_left
#audit_axioms BookProof.YangMillsQuarticEntry.coeff_magPoly_sq_of_magPair_right
#audit_axioms BookProof.YangMillsQuarticEntry.magPair_matchSpace
#audit_axioms BookProof.YangMillsQuarticEntry.exists_slot_free
#audit_axioms BookProof.YangMillsQuarticEntry.ymHermCol_magHalf_entry_quartic
#audit_axioms BookProof.YangMillsQuarticEntry.magPoly_sq_offPair_coeff_eq_zero
#audit_axioms BookProof.YangMillsQuarticEntry.ymHermCol_magHalf_offPair_eq_zero
#audit_axioms BookProof.YangMillsQuarticEntry.ymHermCol_entry_quartic

-- The **refutation of the weighted commutator gate** for `ymHermCol`
-- (`ChapterYangMillsQuarticGateRefutation`): the exact quartic entry at a probe column is
-- `½ (Σ_a (f_ab₀c₀ − f_ac₀b₀)²)(m+1)(m+2)`, the gate's weight factor there is `≥ 1/(2m)`, and the
-- product is unbounded, so `¬ WCommBound (ymW e) (ymHermCol e fabc) B` for every `B` as soon as the
-- structure constants are not symmetric in their last two colour slots.
#audit_axioms BookProof.YangMillsQuarticGate.probeIndex_degree
#audit_axioms BookProof.YangMillsQuarticGate.quarticSum_pos
#audit_axioms BookProof.YangMillsQuarticGate.ymW_probe
#audit_axioms BookProof.YangMillsQuarticGate.ymW_probe_row
#audit_axioms BookProof.YangMillsQuarticGate.ymHermCol_entry_probe
#audit_axioms BookProof.YangMillsQuarticGate.probe_entry_mem_support
#audit_axioms BookProof.YangMillsQuarticGate.probe_entry_norm_ge
#audit_axioms BookProof.YangMillsQuarticGate.probe_weight_factor
#audit_axioms BookProof.YangMillsQuarticGate.probe_weight_factor_ge
#audit_axioms BookProof.YangMillsQuarticGate.exists_probe_entry_gt
#audit_axioms BookProof.YangMillsQuarticGate.not_wCommBound_ymHermCol

-- The ghost sector.
#audit_axioms BookProof.YangMillsGhost.ghostCore_dense
#audit_axioms BookProof.YangMillsGhost.fibreHam_symmetricOn
#audit_axioms BookProof.YangMillsGhost.ymGhostHam_symmetricOn
#audit_axioms BookProof.YangMillsGhost.ymGhostHam_preserves_ghostNumber
#audit_axioms BookProof.YangMillsGhost.ymGhostHam_vacuum_fibre
#audit_axioms BookProof.YangMillsGhost.fibreHam_abelian_esa
#audit_axioms BookProof.YangMillsGhost.ymGhostHam_essentiallySelfAdjointOn_core
#audit_axioms BookProof.YangMillsGhost.ymGhostHam_stone_flow
#audit_axioms BookProof.YangMillsGhost.ymGhostHam_add_bounded_coupling_esa

-- The abelian/QED index.
#audit_axioms BookProof.QedConsolidation.qed_one_particle_esa
#audit_axioms BookProof.QedConsolidation.qed_fock_esa
#audit_axioms BookProof.QedConsolidation.qed_fock_exists_selfAdjoint_realization
#audit_axioms BookProof.QedConsolidation.qed_fock_time_translation
#audit_axioms BookProof.QedConsolidation.qed_no_one_particle_form_gap
#audit_axioms BookProof.QedConsolidation.qed_photon_no_one_particle_gap
#audit_axioms BookProof.QedConsolidation.qed_ghost_esa
#audit_axioms BookProof.QedConsolidation.qed_ghost_vacuum_decouples

-- The single-coordinate-row wave (`ChapterYangMillsSingleSlotRow`): the coefficient of
-- `(B_{ia'})²` at `2e_{idxD j k a}` is the square of the Levy-Civita entry (zero for `a' ≠ a`), a
-- monomial of the square raising a derivative slot twice is that row itself, and the magnetic
-- half's three spatial components sum to `1` (or `0` if `j = k`) times `√((β_d+1)(β_d+2))`.
#audit_axioms BookProof.YangMillsSingleSlotRow.mem_support_magPoly_elim
#audit_axioms BookProof.YangMillsSingleSlotRow.exp_le_one_of_mem_support_magPoly
#audit_axioms BookProof.YangMillsSingleSlotRow.eq_single_two_of_mem_support_sq
#audit_axioms BookProof.YangMillsSingleSlotRow.coeff_magPoly_sq_single_two_col
#audit_axioms BookProof.YangMillsSingleSlotRow.entry_two_pow
#audit_axioms BookProof.YangMillsSingleSlotRow.weight_single_two
#audit_axioms BookProof.YangMillsSingleSlotRow.magPoly_sq_entry_single_col
#audit_axioms BookProof.YangMillsSingleSlotRow.magPoly_sq_entry_single_ne_col
#audit_axioms BookProof.YangMillsSingleSlotRow.sum_magPoly_sq_entry_single

-- The magnetic half over the full `Fin 24`, and the degree ceiling of the square.
#audit_axioms BookProof.YangMillsSingleSlotRow.ymHermCol_magHalf_single_slot
#audit_axioms BookProof.YangMillsSingleSlotRow.coeff_magPoly_sq_eq_zero_of_degree_ge_five

-- The full column entry at the single-coordinate row, and the symmetric-fabc cancellation.
#audit_axioms BookProof.YangMillsSingleSlotRow.ymHermCol_momentum_half_eq_zero_single
#audit_axioms BookProof.YangMillsSingleSlotRow.ymHermCol_entry_single_slot
#audit_axioms BookProof.YangMillsSingleSlotRow.magQuad_swap
#audit_axioms BookProof.YangMillsSingleSlotRow.magPoly_eq_curl_of_symm
#audit_axioms BookProof.YangMillsSingleSlotRow.magPoly_eq_magPoly_zero_of_symm

-- The symmetric column is the abelian column.
#audit_axioms BookProof.YangMillsSingleSlotRow.ymPoly_eq_zero_of_symm
#audit_axioms BookProof.YangMillsSingleSlotRow.ymHermCol_eq_ymHermCol_zero_of_symm
#audit_axioms BookProof.YangMillsSingleSlotRow.wCommBound_symm_iff_abelian

-- The abelian gate and the symmetric case.
#audit_axioms BookProof.YangMillsAbelianGate.ymW_factor_le
#audit_axioms BookProof.YangMillsAbelianGate.isBandR2_ymPoly_zero
#audit_axioms BookProof.YangMillsAbelianGate.ymHermCol_zero_graded
#audit_axioms BookProof.YangMillsAbelianGate.wCommBound_ymHermCol_zero
#audit_axioms BookProof.YangMillsAbelianGate.wCommBound_of_symm

-- The explicit constant and the sharpened row/column gates.
#audit_axioms BookProof.YangMillsAbelianGate.wCommBound_ymHermCol_zero_of_band
#audit_axioms BookProof.YangMillsAbelianGate.wCommBound_ymHermCol_zero_nonneg
#audit_axioms BookProof.YangMillsAbelianGate.ymHermCol_zero_row_gate
#audit_axioms BookProof.YangMillsAbelianGate.ymHermCol_zero_row_col_gates

-- The explicit band constants and the numeral gate.
#audit_axioms BookProof.YangMillsAbelianGate.band_num_ymPoly_zero
#audit_axioms BookProof.YangMillsAbelianGate.gradedBand_of_band
#audit_axioms BookProof.YangMillsAbelianGate.wCommBound_ymHermCol_zero_explicit
