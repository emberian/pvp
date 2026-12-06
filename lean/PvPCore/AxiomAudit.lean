/-
  PvPCore/AxiomAudit.lean
  Axiom verification across all flagship theorems in PvPCore.
  Every theorem must depend strictly on standard Lean 4 axioms
  (or zero axioms for fully constructive proofs) with zero `sorryAx` and zero custom axioms.
-/

import PvPCore.Algebra
import PvPCore.Tactics
import PvPCore.Dyadic
import PvPCore.ZPhi
import PvPCore.GoldenTL
import PvPCore.FinGoI
import PvPCore.Catalytic
import PvPCore.SensitivityBounds
import PvPCore.CatalyticMonogamy
import PvPCore.KrylovSquier
import PvPCore.GaloisJW4
import PvPCore.Crystallographic
import PvPCore.PositivMonotone
import PvPCore.ExactSpaceCollapse
import PvPCore.TotalSearchMQ
import PvPCore.CubicPhase

-- Pillar 1: Dyadic ring Z[1/sqrt(2)] and orthogonal gates
#print axioms PvPCore.Dyadic.add_comm
#print axioms PvPCore.Dyadic.add_assoc
#print axioms PvPCore.Dyadic.mul_comm
#print axioms PvPCore.Dyadic.mul_assoc
#print axioms PvPCore.Dyadic.left_distrib
#print axioms PvPCore.Dyadic.invSqrt2_sq
#print axioms PvPCore.Dyadic.reduce_equiv
#print axioms PvPCore.hadamard2_orthogonal
#print axioms PvPCore.hadamard2_sq
#print axioms PvPCore.cnot4_orthogonal
#print axioms PvPCore.toffoli8_orthogonal
#print axioms PvPCore.mixed_parity_sum_closed

-- Pillar 2: Cyclotomic ring Z[zeta_10], JW_4 units, Kauffman-Artin braids, Galois dualization
#print axioms PvPCore.Zeta10.mul_comm
#print axioms PvPCore.Zeta10.mul_assoc
#print axioms PvPCore.Zeta10.left_distrib
#print axioms PvPCore.Zeta10.phi_mul_phiInv
#print axioms PvPCore.Zeta10.phi_sq
#print axioms PvPCore.Zeta10.kauffmanA_mul_inv
#print axioms PvPCore.Zeta10.kauffman_loop_id
#print axioms PvPCore.Zeta10.jw4_qdim_units
#print axioms PvPCore.Zeta10.galoisTau_mul
#print axioms PvPCore.Zeta10.galoisTau_sq_eq_conj
#print axioms PvPCore.Zeta10.galoisTau_pow4
#print axioms PvPCore.Zeta10.galoisTau_phi
#print axioms PvPCore.Zeta10Algebra.kauffman_braid_mul_inv
#print axioms PvPCore.Zeta10Algebra.kauffman_artin_braid
#print axioms PvPCore.Zeta10Algebra.jw2_idempotent

-- Pillar 3: FinGoI nilpotent trace trap, SubPerm closure, and certified 1-query separation
#print axioms PvPCore.strictlyLower_nilpotent
#print axioms PvPCore.strictlyLower_trace_pow_zero
#print axioms PvPCore.interfU6_orthogonal
#print axioms PvPCore.interf_feedback_trace_trap
#print axioms PvPCore.interf_execGoI_eq_id2
#print axioms PvPCore.isSubPerm_iff_partialInj
#print axioms PvPCore.execGoINat_isSubPerm
#print axioms PvPCore.execGoINat_nilpotent_stable
#print axioms PvPCore.execGoI_subPerm_dyadic_sde_zero
#print axioms PvPCore.uDeutschQ_orthogonal
#print axioms PvPCore.uDeutschQ_separates_I2_vs_Z_1q
#print axioms PvPCore.exhaustive_subperm_1q_2x2_cannot_separate_decide
#print axioms PvPCore.classical_subperm_1q_blind_to_sign_oracles
#print axioms PvPCore.no_classical_subperm_separates_I2_vs_Z_1q

-- Pillar 4: DQC1 tracial collapse of classical permutations vs. quantum catalysis
#print axioms PvPCore.permMat_orthogonal
#print axioms PvPCore.permMatProd_orthogonal
#print axioms PvPCore.dqc1AcceptCount_eq_eventCard
#print axioms PvPCore.dqc1AcceptRaw_permMatProd_eq_card
#print axioms PvPCore.dqc1ZTraceRaw_permMatProd_eq
#print axioms PvPCore.strictlyCatalytic_rigid
#print axioms PvPCore.strictlyCatalytic_dqc1_exact
#print axioms PvPCore.ctrlH4_orthogonal
#print axioms PvPCore.ctrlH4_dqc1_witness
#print axioms PvPCore.no_classical_perm_matches_ctrlH4

-- Pillar 5: Clean-Space Hessian Monogamy & Bounded-Error BQCSPACE Sensitivity Trade-Offs
#print axioms PvPCore.no_one_by_two_orthogonal_gram_int
#print axioms PvPCore.no_two_by_three_orthogonal_gram_int
#print axioms PvPCore.no_two_by_four_orthogonal_gram_int

-- Pillar 6: Arbitrary-Rank Hessian Monogamy, BCKLS Disjoint Trajectories, & Specht Decoupling
#print axioms PvPCore.exists_nonzero_kernel_int
#print axioms PvPCore.quadForm_gram_eq_sum_sq
#print axioms PvPCore.no_r_by_m_pos_diag_gram_int
#print axioms PvPCore.gram_rank_bound
#print axioms PvPCore.gram_rank_bound_tight
#print axioms PvPCore.gram_rank_bound_real_amplitudes
#print axioms PvPCore.gram_rank_bound_product
#print axioms PvPCore.bckls_trajectory_injective
#print axioms PvPCore.bckls_trajectories_disjoint
#print axioms PvPCore.bckls_trajectory_nodup
#print axioms PvPCore.bckls_total_visited_states_le
#print axioms PvPCore.bckls_sum_halting_time_add_C_le
#print axioms PvPCore.bckls_expected_halting_time_le
#print axioms PvPCore.bckls_markov_slow_catalysts_le
#print axioms PvPCore.bckls_markov_2S_le
#print axioms PvPCore.bckls_exists_fast_catalyst
#print axioms PvPCore.specht_decoupling_iff_const
#print axioms PvPCore.perm_heisenberg_z0_diagonal
#print axioms PvPCore.perm_specht_decoupling_iff_output_const
#print axioms PvPCore.strictlyCatalytic_specht_decoupled
#print axioms PvPCore.chGate01_orthogonal
#print axioms PvPCore.swap4_orthogonal
#print axioms PvPCore.wGateCH_orthogonal
#print axioms PvPCore.wGateCH_symm
#print axioms PvPCore.ch_commutator_s1_c1_and_exact
#print axioms PvPCore.ch_commutator_s1_c1_restores_all_real_paulis
#print axioms PvPCore.ch_commutator_s1_c1_shatters_on_hadamard
#print axioms PvPCore.treeAnd_eq_true_iff
#print axioms PvPCore.chAndTree_correct
#print axioms PvPCore.chAndTree_orthogonal
#print axioms PvPCore.chAndTree_restores_catalyst

-- Pillar 7: HHL Clock Krylov Collapse, Hankel Blindness, & Squier H^2 Cohomology
#print axioms PvPCore.clockMat_lightcone_propagation
#print axioms PvPCore.clockMat_return_blind_le_two_T
#print axioms PvPCore.clockMat_return_odd_zero
#print axioms PvPCore.clockMat_return_first_split
#print axioms PvPCore.scaled_projector_e0_norm_sq
#print axioms PvPCore.two_projector_krylov_invariant
#print axioms PvPCore.fk_clock_krylov_invariant
#print axioms PvPCore.fk_clock_mat_pow_in_span
#print axioms PvPCore.fk_history_conjugated_krylov_invariant
#print axioms PvPCore.coboundary_holonomy_trivial
#print axioms PvPCore.squier_sphere_frustrates_coboundary
#print axioms PvPCore.idemp_a4_is_sphere
#print axioms PvPCore.idemp_a4_frustrated_witness
#print axioms PvPCore.idemp_a4_simplicial_flat
#print axioms PvPCore.scalar_curvature_loop_no_invertible_connection
#print axioms PvPCore.frustrated_sphere_no_invertible_connection
#print axioms PvPCore.frustrated_sphere_no_orthogonal_dyadic_connection

-- Pillar 8: Z[phi] Galois-Hyperbolic Norm Floor & Exact 14-Diagram TL_4(phi) / JW_4 Radical
#print axioms PvPCore.ZPhi.toZeta10_mul
#print axioms PvPCore.ZPhi.toZeta10_injective
#print axioms PvPCore.ZPhi.toZeta10_conj
#print axioms PvPCore.ZPhi.mul_conj_eq_norm
#print axioms PvPCore.ZPhi.norm_mul
#print axioms PvPCore.ZPhi.norm_eq_zero_iff
#print axioms PvPCore.ZPhi.galois_hyperbolic_floor
#print axioms PvPCore.ZPhi.galois_hyperbolic_floor_zeta10
#print axioms PvPCore.ZPhi.isPos_trichotomy
#print axioms PvPCore.ZPhi.tr_w1_norm
#print axioms PvPCore.ZPhi.tr_w1_conj_sub2_gt_29
#print axioms PvPCore.ZPhi.tr_sk0_norm
#print axioms PvPCore.ZPhi.tr_sk0_conj_sub2_gt_199
#print axioms PvPCore.Mat2Z10.evalBraid_preserves_H
#print axioms PvPCore.Mat2Z10.evalBraid_tau_preserves_HTau
#print axioms PvPCore.Mat2Z10.w1Word_trace_eq
#print axioms PvPCore.Mat2Z10.skPair0Word_trace_eq
#print axioms PvPCore.Zeta10Algebra.kauffman_sigma_pow10_eq_one
#print axioms PvPCore.diag4_isPlanar
#print axioms PvPCore.diag4_injective
#print axioms PvPCore.mulDiag4_sound
#print axioms PvPCore.mulDiag4_assoc
#print axioms PvPCore.tl4_e_sq
#print axioms PvPCore.tl4_jones_rel
#print axioms PvPCore.traceLoops4_id_and_e
#print axioms PvPCore.tl4_braid_relations
#print axioms PvPCore.jw4_nonzero
#print axioms PvPCore.jw4_idempotent
#print axioms PvPCore.jw4_central
#print axioms PvPCore.jw4_annihilates_all_e
#print axioms PvPCore.jw4_markov_trace_zero
#print axioms PvPCore.jw4_in_markov_radical

-- Pillar 9: Crystallographic Galois Degree Dichotomy & SU(p, q) Signature Flips
#print axioms PvPCore.qDimInt_pair
#print axioms PvPCore.qDimOddDiv_2_factored
#print axioms PvPCore.qDimOddDiv_3_factored
#print axioms PvPCore.qDimCoeffsPair_spec
#print axioms PvPCore.open_unitary_int_trichotomy
#print axioms PvPCore.monic_rat_root_den_eq_one
#print axioms PvPCore.monic_rat_root_is_int
#print axioms PvPCore.monic_rat_root_in_unitary_interval
#print axioms PvPCore.monic_poly_no_rat_root_in_unitary_interval
#print axioms PvPCore.crystallographic_all_levels_dichotomy
#print axioms PvPCore.crystallographic_all_levels_dichotomy_unreduced
#print axioms PvPCore.P5_no_rat_root
#print axioms PvPCore.P7_no_rat_root
#print axioms PvPCore.P8_no_rat_root
#print axioms PvPCore.crystallographic_classification_r3_to_r8
#print axioms PvPCore.ZPhi.toZeta10_qdim
#print axioms PvPCore.ZPhi.golden_galois_signature_flip
#print axioms PvPCore.dyadic_r8_roots_and_flip
#print axioms PvPCore.su11_signature_flip_r5
#print axioms PvPCore.su_indefinite_r7
#print axioms PvPCore.su11_signature_flip_r8

-- Consolidation: shared algebra, reflective normalizer, canonical forms
#print axioms PvPCore.matMul_assoc
#print axioms PvPCore.transpose_matPow
#print axioms PvPCore.Poly.PExpr.eq_of_check
#print axioms PvPCore.DyadicQ.instCommRingOps
#print axioms PvPCore.Dyadic.equiv_trans
#print axioms PvPCore.Dyadic.equiv_iff_reduce_eq
#print axioms PvPCore.Dyadic.toQ_eq_iff
#print axioms PvPCore.DyadicQ.mk_eq_mk_iff_toQ
#print axioms PvPCore.DyadicQ.toQ_injective
#print axioms PvPCore.Dyadic.sde_spec
#print axioms PvPCore.Dyadic.sde_eq_zero_iff_isIntegral
#print axioms PvPCore.matMul_assoc_dyadic
#print axioms PvPCore.ZPhi.instCommRingOps
#print axioms PvPCore.ZPhi.instLinearOrderedCommRing
#print axioms PvPCore.ZPhi.norm_eq_zero_iff

-- Gram monogamy over ordered rings, Hessian factorization, OR trees, classical 2-wire bound
#print axioms PvPCore.exists_nonzero_kernel_ordered_ring
#print axioms PvPCore.no_r_by_m_pos_diag_gram_ordered_ring
#print axioms PvPCore.no_r_by_m_scalar_gram_ordered_ring
#print axioms PvPCore.no_one_by_two_orthogonal_gram_int
#print axioms PvPCore.no_two_by_three_orthogonal_gram_int
#print axioms PvPCore.sum_sq_hessian_eq_two_gram
#print axioms PvPCore.no_pos_diag_hessian_sum_sq
#print axioms PvPCore.chOrTree_correct
#print axioms PvPCore.chOrTree_restores_catalyst
#print axioms PvPCore.no_s4_classical_2wire_catalytic_and
#print axioms PvPCore.classical_2wire_xor

-- Hypercube calculus, exact Walsh-Fourier identities, projector trace cancellation
#print axioms PvPCore.boolean_or_sensitivity_tradeoff
#print axioms PvPCore.walshCoeff_discDeriv
#print axioms PvPCore.walsh_level2_derivative_identity
#print axioms PvPCore.walsh_level2_derivative_double_count
#print axioms PvPCore.shao_prop53_level2_bound
#print axioms PvPCore.catalytic_oracle_trace_cancel
#print axioms PvPCore.coordProj_sum

-- Feynman-Kitaev over commutative rings, Squier 3-complexes
#print axioms PvPCore.fk_circuit_krylov_invariant
#print axioms PvPCore.fk_orthogonal_dyadic_circuit_krylov_invariant
#print axioms PvPCore.fk_hadamard_circuit_krylov_invariant
#print axioms PvPCore.fk_fibonacci_braid_krylov_invariant
#print axioms PvPCore.idemp_a4_sphere_is_boundary
#print axioms PvPCore.idemp_a4_cycles_are_boundaries
#print axioms PvPCore.idemp_a4_cocycles_are_coboundaries
#print axioms PvPCore.twoTetra_H2_nonzero

-- TL_4 structure constants and Jones-Wenzl
#print axioms PvPCore.scMul_assoc
#print axioms PvPCore.tl4Const_assoc

-- Pillar 10: Householder GoI contraction, Archimedean kills, Diophantine octagon, & minor sde monotone
#print axioms PvPCore.finSum_succ
#print axioms PvPCore.finSum_perm
#print axioms PvPCore.int_sq_eq_two_sq
#print axioms PvPCore.DyadicQ.instLinearOrderedCommRing
#print axioms PvPCore.contractWire0_householderLift
#print axioms PvPCore.contractWire0_eq_execGoI_1wire
#print axioms PvPCore.householderLift_orthogonal_left
#print axioms PvPCore.householderLift_orthogonal_right
#print axioms PvPCore.householderReflection_eq_conj_diag
#print axioms PvPCore.householder_reflection_lift_factorization
#print axioms PvPCore.householder_17_32gates_factorization
#print axioms PvPCore.motifM4_blockDiag
#print axioms PvPCore.deficitM4_blockDiag
#print axioms PvPCore.motifM4_signedPerm_left
#print axioms PvPCore.motifM4_signedPerm_right
#print axioms PvPCore.deficitM4_signedPerm_eq_zero
#print axioms PvPCore.motifM4_swapCol0
#print axioms PvPCore.lie_tangent_bulk_first_variation
#print axioms PvPCore.motifM4_rational_kill_m3_to_2
#print axioms PvPCore.motifM4_rational_kill_m3_to_2_ordered
#print axioms PvPCore.motifM4_dyadic_householder_kill_k16
#print axioms PvPCore.even_of_sq_sum_mod8
#print axioms PvPCore.diophantine_octagon_descent
#print axioms PvPCore.dyadic_unit_circle_finite_octagon
#print axioms PvPCore.dyadic_unit_sphere_S2_nontrivial
#print axioms PvPCore.deficitM4_monotone_on_dyadic_O2
#print axioms PvPCore.deficitM4_hadamard2_continuous_circle_fails
#print axioms PvPCore.deficitCrown8_id2_sos
#print axioms PvPCore.deficitCrown8_hadamard2_sos
#print axioms PvPCore.Dyadic.sde_add_le_max
#print axioms PvPCore.Dyadic.sde_neg
#print axioms PvPCore.Dyadic.sde_sub_le_max
#print axioms PvPCore.Dyadic.sde_mul_le_add
#print axioms PvPCore.matDet_two
#print axioms PvPCore.det_rank1_border_identity
#print axioms PvPCore.DyadicQ.mk_matDet
#print axioms PvPCore.minor_sde_monotone_contractWire0
#print axioms PvPCore.integral_dyadic_ortho_row_is_signed_basis
#print axioms PvPCore.integral_dyadic_ortho_entries_pm1
#print axioms PvPCore.pythagorean_345_sde_zero_yet_non_perm
#print axioms PvPCore.matDet_borderedMat
#print axioms PvPCore.det_redheffer_nonzero_loop_identity
#print axioms PvPCore.det_redheffer_minor_identity
#print axioms PvPCore.redheffer_common_denom_bound
#print axioms PvPCore.redheffer_prime_birth_7_to_13

-- Pillar 11: Exact space collapse (Chebyshev-T3, bent-shift orthogonality) & k-design impostor hierarchy
#print axioms PvPCore.chebyshev_T3_unit_norm
#print axioms PvPCore.chebyshev_T3_at_quarter_sq
#print axioms PvPCore.chebyshevT3Mat_orthogonal
#print axioms PvPCore.chebyshevT3Mat_col0_decomp
#print axioms PvPCore.cleanConjZ4_exact_phase_cancel
#print axioms PvPCore.cleanConjZ4_exact_orth_identity
#print axioms PvPCore.chebyshev_T3_exact_amplification_yes
#print axioms PvPCore.chebyshev_T3_exact_amplification_no
#print axioms PvPCore.bent_shift_forrelation_zero
#print axioms PvPCore.bent_shift_forrelation_yes
#print axioms PvPCore.walshCoeff_xorShift
#print axioms PvPCore.exact_catalytic_requires_every_basis_state
#print axioms PvPCore.no_degree1_sym_matrix_dj
#print axioms PvPCore.pauli_exact_1design
#print axioms PvPCore.pauli_snaps_at_k2
#print axioms PvPCore.r6_qutrit_cl1_impostor_moments
#print axioms PvPCore.clifford_stabilizer_exact_3design
#print axioms PvPCore.clifford_stabilizer_snaps_at_k4
#print axioms PvPCore.d4_clifford_and_witting_4design_barrier
#print axioms PvPCore.twoO_exact_3design_snaps_k4
#print axioms PvPCore.twoI_exact_5design_and_k6_snap_zphi
#print axioms PvPCore.dictator_sensitivity_tradeoff
#print axioms PvPCore.ctrlDiagOracle_orthogonal
#print axioms PvPCore.ctrlDiag_clean_zero_exact
#print axioms PvPCore.bent_deriv_walsh_vanishes_off_hyperplane
#print axioms PvPCore.matTrace_mul_comm
#print axioms PvPCore.dqc1_four_query_self_dual_trace
#print axioms PvPCore.dqc1_self_dual_bent_shift_leak

-- Pillar 12: Mask-free TFNP total search (Yamakawa-Zhandry) & Kipnis-Patarin isotropic MQ collapse
#print axioms PvPCore.quadratic_affine_on_isotropic_pair
#print axioms PvPCore.IsQuadratic.comp_linear
#print axioms PvPCore.IsQuadratic_iff_T3_zero
#print axioms PvPCore.IsQuadratic.B_shift_invariant
#print axioms PvPCore.IsQuadratic.eval_linComb
#print axioms PvPCore.IsQuadratic_iff_exists_evalQuadForm
#print axioms PvPCore.quadratic_linearizes_on_isotropic_span
#print axioms PvPCore.quadratic_linearizes_on_isotropic_coset
#print axioms PvPCore.simultaneous_quadratic_system_linearizes
#print axioms PvPCore.exists_nonzero_kernel_f2
#print axioms PvPCore.exists_common_isotropic_subspace_f2
#print axioms PvPCore.exists_n_dim_isotropic_subspace_of_sq_le
#print axioms PvPCore.reed_solomon_pinned_isotropic_subspace
#print axioms PvPCore.cubicAnd3_pairwise_isotropic_yet_non_affine
#print axioms PvPCore.high_degree_andAll_isotropic_yet_non_affine
#print axioms PvPCore.dual_subspace_walsh_vanishes_of_violator
#print axioms PvPCore.dual_subspace_walsh_on_primal
#print axioms PvPCore.yzPostQftAmp_factorizes
#print axioms PvPCore.yzPostQftAmp_vanishes_outside_code
#print axioms PvPCore.yzPostQftAmp_on_primal_codeword
#print axioms PvPCore.walshTransformInt_parseval
#print axioms PvPCore.hashWalsh_nonzero_error_mass
#print axioms PvPCore.concrete_mq_2x4_isotropic_witness
#print axioms PvPCore.concrete_yz_parity4_interference_witness

-- Pillar 13: Cubic F_2 phase-hypergraphs, alternating radical law, coPromiseBQP refutation hierarchy, & Gold APN
#print axioms PvPCore.deriv2_self_zero
#print axioms PvPCore.trilinear_radical_contains_dir
#print axioms PvPCore.cubic_deriv1_is_quadratic
#print axioms PvPCore.cubic_forrelation_polarization_blind_to_hadamard
#print axioms PvPCore.phaseSum_sq_eq_cubeSum_deriv1
#print axioms PvPCore.phaseSum_eq_zero_of_involution
#print axioms PvPCore.phaseSum_eq_zero_of_shift_flip
#print axioms PvPCore.phaseSum_eq_zero_of_affine_involution
#print axioms PvPCore.no_shift_flips_P_no_shift
#print axioms PvPCore.affine_involution_flips_P_no_shift
#print axioms PvPCore.rm26_no_annihilator_of_not_P_no_affine
#print axioms PvPCore.no_affine_bijection_flips_P_no_affine
#print axioms PvPCore.one_sandwich_path_sum
#print axioms PvPCore.two_sandwich_cubic_forrelation
#print axioms PvPCore.evalDiagCircuitMat_eq_compileDiagCircuit
#print axioms PvPCore.gold_cubic_forrelation_unit_amplitude
#print axioms PvPCore.goldBent10_all_nonzero_shifts_balanced
#print axioms PvPCore.goldBent10_walsh_sq_eq_1024
