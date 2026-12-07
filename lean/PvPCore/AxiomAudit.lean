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
import PvPCore.Syntax
import PvPCore.MetaCAPP
import PvPCore.WAYCatalytic
import PvPCore.KoszulGoI
import PvPCore.QuantumMCSP
import PvPCore.QuantumKolmogorovEFI
import PvPCore.TensorIdempotence
import PvPCore.QuantumNaturalProofs
import PvPCore.QuantumWilliamsWinWin
import PvPCore.ShallowSupremacyBGK
import PvPCore.WhiteBoxForrelation
import PvPCore.BaryonicPhysicsBounds
import PvPCore.HeavyTailQCL
import PvPCore.PermutedROBPForrelation
import PvPCore.AdaptiveBQCLCollapse
import PvPCore.Width3ExtremalForrelation
import PvPCore.QuantumCatalyticOracleClosing
import PvPCore.HeavyTailCircuitCompiler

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

-- Pillar 14: Multi-qubit syntax, catalytic subroutine contracts, path-gap & Cramer PromiseBQL -> PromiseCLP
#print axioms PvPCore.QReg.Disjoint.symm
#print axioms PvPCore.QReg.comp_assoc
#print axioms PvPCore.basisBits_basisIndex
#print axioms PvPCore.basisIndex_basisBits
#print axioms PvPCore.evalGateMat_matches_concrete_gates
#print axioms PvPCore.evalGateMat_orthogonal
#print axioms PvPCore.evalCircuitMat_append
#print axioms PvPCore.evalCircuitMat_reverse_eq_transpose
#print axioms PvPCore.evalCircuitMat_orthogonal
#print axioms PvPCore.RealizesClean.toCatalytic
#print axioms PvPCore.RealizesCatalytic.seq
#print axioms PvPCore.RealizesCatalytic.inv
#print axioms PvPCore.RealizesCatalytic.circuit_reverse
#print axioms PvPCore.evalCircuitMat_eq_pathGap
#print axioms PvPCore.evalCircuitMat_eq_scaled_intPathGap
#print axioms PvPCore.pathGapMat_orthogonal
#print axioms PvPCore.evalCircuitMat_born_scaled_int_bound
#print axioms PvPCore.zsqrt2Block_id
#print axioms PvPCore.zsqrt2Block_add
#print axioms PvPCore.zsqrt2Block_mul
#print axioms PvPCore.twiceCircuitAB_eval
#print axioms PvPCore.evalCircuitMat_4pow_sq_eq_zsqrt2
#print axioms PvPCore.matDet_lowerTriangular_unit
#print axioms PvPCore.matDet_eq_zero_of_row_eq
#print axioms PvPCore.matMul_adjugate_right
#print axioms PvPCore.cramer_unit_det_inv_eq_adjugate
#print axioms PvPCore.cramer_unit_det_entry
#print axioms PvPCore.bidiag_det_eq_one
#print axioms PvPCore.bidiag_mul_lowerInverse_eq_id
#print axioms PvPCore.bidiag_cramer_iterated_prod
#print axioms PvPCore.circuitZSqrt2Blocks_iteratedProd
#print axioms PvPCore.bql_circuit_cramer_minor

-- Pillar 15: MetaCAPP vs. PromiseGap algebra, 2-design midpoint variance cliff, & hybrid off-promise blindness
#print axioms PvPCore.sq_le_sq_of_absLe
#print axioms PvPCore.offPromise_not_inPromiseGap
#print axioms PvPCore.CAPPOracle.toPromiseGapOracle
#print axioms PvPCore.capp_derandomizes_promise_gap
#print axioms PvPCore.capp_derandomizes_bpp
#print axioms PvPCore.capp_search_to_decision_step
#print axioms PvPCore.capp_search_to_decision_chain
#print axioms PvPCore.capp_conditional_step_cross_bound
#print axioms PvPCore.capp_prefix_conditional_sampling
#print axioms PvPCore.cInner_normSq_le_one_of_unit
#print axioms PvPCore.real_inner_sq_le_one_of_unit
#print axioms PvPCore.pauli_plus_hadamard_1q_is_exact_2design
#print axioms PvPCore.dyadic_octagon_1q_is_exact_real_2design
#print axioms PvPCore.real_octagon_has_nonzero_bell_term
#print axioms PvPCore.midpoint_1cut_unbiased
#print axioms PvPCore.one_design_overlap_norm_sum
#print axioms PvPCore.midpoint_1cut_second_moment_exact
#print axioms PvPCore.midpoint_1cut_second_moment_lt_two
#print axioms PvPCore.midpoint_1cut_real_unbiased
#print axioms PvPCore.midpoint_1cut_real_second_moment_exact
#print axioms PvPCore.midpoint_1cut_real_second_moment_lt_three
#print axioms PvPCore.multi_cut_2_unbiased
#print axioms PvPCore.multi_cut_2_second_moment_exact
#print axioms PvPCore.multi_cut_variance_exponential_blowup
#print axioms PvPCore.multi_cut_r_moment_closed_form
#print axioms PvPCore.multi_cut_r_exponential_lower_bound
#print axioms PvPCore.hybrid_gate_verification_soundness
#print axioms PvPCore.capp_hybrid_rejects_cheating_prover
#print axioms PvPCore.echo_circuits_exact
#print axioms PvPCore.half_in_offPromiseZone
#print axioms PvPCore.promise_gap_blind_at_midpoint

-- Pillar 16: Wigner-Araki-Yanase obstructions, Åberg marginal catalysis lock, battery drain, & dual-rail DFS
#print axioms PvPCore.finSum_prod_encodePair
#print axioms PvPCore.matKron_mul
#print axioms PvPCore.transpose_matKron
#print axioms PvPCore.matKron_id
#print axioms PvPCore.matTrace_matKron
#print axioms PvPCore.matVec_matKron
#print axioms PvPCore.ketDot_vecKron
#print axioms PvPCore.matTrace_partialTraceCat
#print axioms PvPCore.matTrace_partialTraceSys
#print axioms PvPCore.partialTraceCat_matKron
#print axioms PvPCore.partialTraceSys_matKron
#print axioms PvPCore.trace_matKron_id_right
#print axioms PvPCore.trace_matKron_id_left
#print axioms PvPCore.trace_additiveCharge_decomp
#print axioms PvPCore.conserved_charge_trace_invariant
#print axioms PvPCore.way_product_state_expectation_eq
#print axioms PvPCore.symm_eq_zero_of_basis_and_pair_quad
#print axioms PvPCore.way_product_catalysis_pullback_eq
#print axioms PvPCore.way_product_catalysis_commutes
#print axioms PvPCore.no_exact_catalytic_hadamard_any_finite_catalyst
#print axioms PvPCore.no_exact_catalytic_hadamard_under_conserved_Z
#print axioms PvPCore.partialTraceCat_gram
#print axioms PvPCore.partialTraceCat_conj_kron_gram
#print axioms PvPCore.conserved_charge_marginal_balance
#print axioms PvPCore.aberg_marginal_catalysis_locks_first_moment
#print axioms PvPCore.finSum_sq_eq_zero_iff
#print axioms PvPCore.gram_diag_zero_vanish
#print axioms PvPCore.aberg_extremal_eigenstate_frozen
#print axioms PvPCore.aberg_unique_max_eigenstate_frozen
#print axioms PvPCore.aberg_no_marginal_catalytic_hadamard
#print axioms PvPCore.way_battery_drain_bound
#print axioms PvPCore.way_battery_min_l1_drift
#print axioms PvPCore.cyclicShiftMat_orthogonal
#print axioms PvPCore.cyclicShift_conserves_charge_away_from_boundary
#print axioms PvPCore.abergLadderUnitary_commutes_charge
#print axioms PvPCore.abergLadderUnitary_orthogonal
#print axioms PvPCore.aberg_ladder_general_drift
#print axioms PvPCore.aberg_ladder_uniform_drift_exact
#print axioms PvPCore.way_battery_drain_tight_aberg_ladder
#print axioms PvPCore.aberg_hadamard_ladder_drift_exact
#print axioms PvPCore.dual_rail_dfs_exact_hadamard

-- Pillar 17: Z_2-graded super-algebra, Koszul braiding, superselection GoI, & 4-Majorana matchgate Pfaffians
#print axioms PvPCore.isEvenMat_iff_comm_parityDiag
#print axioms PvPCore.isOddMat_iff_anticomm_parityDiag
#print axioms PvPCore.IsEvenMat.mul_even
#print axioms PvPCore.IsOddMat.mul_odd_is_even
#print axioms PvPCore.IsEvenMat.mul_odd_is_odd
#print axioms PvPCore.superTrace_even_comm_zero
#print axioms PvPCore.superTrace_odd_anticomm_zero
#print axioms PvPCore.superTrace_superComm_zero
#print axioms PvPCore.koszulTensor_interchange
#print axioms PvPCore.koszulTensor_distant_exchange
#print axioms PvPCore.koszulTensor_distant_odd_anticommute
#print axioms PvPCore.koszulSwap_involutive
#print axioms PvPCore.koszulSwap_orthogonal
#print axioms PvPCore.koszulSwap_even
#print axioms PvPCore.koszulSwap_yang_baxter
#print axioms PvPCore.koszulSwap_hexagon
#print axioms PvPCore.contractWire0_preserves_even
#print axioms PvPCore.contractWire0Loop_preserves_even
#print axioms PvPCore.execGoIR_preserves_even
#print axioms PvPCore.execGoI_preserves_even
#print axioms PvPCore.majorana4_odd
#print axioms PvPCore.majorana4_hermitian
#print axioms PvPCore.majorana4_clifford_anticomm
#print axioms PvPCore.majorana4_chiral_parity
#print axioms PvPCore.majoranaBraid_unitary
#print axioms PvPCore.majoranaBraid_ivanov_exchange
#print axioms PvPCore.majoranaBraid_artin
#print axioms PvPCore.majoranaBraid_isMatchgate
#print axioms PvPCore.matchgate_pfaffian_identity
#print axioms PvPCore.matchgate_group_closure
#print axioms PvPCore.matchgate_wick_pfaffian_zero
#print axioms PvPCore.fswap_is_matchgate
#print axioms PvPCore.bosonic_swap_mul_fswap_eq_cz
#print axioms PvPCore.bosonic_swap_breaks_matchgate
#print axioms PvPCore.fswap_linear_vs_bosonic_swap_cubic_majorana

-- Pillar 18: Quantum MCSP hierarchy, constructive Cantor anti-largeness, & UMCSP gate-peeling self-reduction
#print axioms PvPCore.evalCircuitMat_of_isClassicalCircuit
#print axioms PvPCore.InUMCSP_mono
#print axioms PvPCore.InUMCSP_mul
#print axioms PvPCore.InUMCSP_transpose
#print axioms PvPCore.InRevUMCSP_transpose
#print axioms PvPCore.boolTargetMat_orthogonal
#print axioms PvPCore.BornComputesBool.eq_mqcspEval
#print axioms PvPCore.ComputesBoolCatalytic.eq_cmcspEval
#print axioms PvPCore.ComputesBoolClean.toBornComputesBool
#print axioms PvPCore.InCleanMCSP.toCMCSP
#print axioms PvPCore.InCleanMCSP.toMQCSP
#print axioms PvPCore.and2_in_clean_mcsp_size_1
#print axioms PvPCore.and2_in_quantum_catalytic_not_classical_2wire
#print axioms PvPCore.mem_allGateCodes
#print axioms PvPCore.length_allGateCodes_bound
#print axioms PvPCore.mem_allCircuitsLe
#print axioms PvPCore.length_allCircuitsLe_bound
#print axioms PvPCore.hardSeq_disagrees
#print axioms PvPCore.hardTable_disagrees_witness
#print axioms PvPCore.hardTable_not_computed_by_list
#print axioms PvPCore.exists_bool_table_outside_circuit_list
#print axioms PvPCore.nodup_allBoolTables
#print axioms PvPCore.anti_largeness_count_le_circuit_list
#print axioms PvPCore.shannon_quantum_mcsp_anti_largeness
#print axioms PvPCore.shannon_catalytic_mcsp_hard_table
#print axioms PvPCore.peelCircuitTraced_queries_bound
#print axioms PvPCore.peelCircuit_sound_and_complete
#print axioms PvPCore.decideUMCSP_eq_true_iff
#print axioms PvPCore.umcsp_search_to_decision

-- Pillar 19: Quantum state Kolmogorov GapH, EFI/1-PRS equivalence core, Kretschmer CAPP schism, & Aaronson-Kuperberg oracle synthesis
#print axioms PvPCore.cFrobNormSq_projKet_sub
#print axioms PvPCore.cFrobNormSq_projKet_sub_unit
#print axioms PvPCore.cInner_normSq_le_mul_cNormSq
#print axioms PvPCore.fidelity_loss_triangle_bound
#print axioms PvPCore.HasFidelityAtLeast_symm
#print axioms PvPCore.HasFidelityAtLeast_refl_unit
#print axioms PvPCore.HasFidelityAtLeast_unitary_iff
#print axioms PvPCore.no_fidelity_gt_one_unit
#print axioms PvPCore.HasStateKtLe.toSmooth
#print axioms PvPCore.HasSmoothStateKtLe_stability
#print axioms PvPCore.stateGapH_yes_no_disjoint
#print axioms PvPCore.purification_local_measurement_eq_marginal
#print axioms PvPCore.efi_requires_restricted_observables
#print axioms PvPCore.maximally_mixed_pure_state_fidelity
#print axioms PvPCore.dyadic_efi_marginals_and_purity
#print axioms PvPCore.rhoProd0_rank1_stateKt_zero
#print axioms PvPCore.bell_marginal_not_high_fidelity_any_pure_state
#print axioms PvPCore.dyadic_plus_vs_bell_efiPair
#print axioms PvPCore.gapH_decider_breaks_1prs
#print axioms PvPCore.secure_1prs_implies_gapH_hardness
#print axioms PvPCore.one_design_c1_overlap_norm_sum
#print axioms PvPCore.prsMembershipScore_exact_mean_on_1design
#print axioms PvPCore.prsMembershipScore_exact_mean_on_2design
#print axioms PvPCore.classical_oracle_query_state_blind
#print axioms PvPCore.prsMembershipScore_ge_one_on_family
#print axioms PvPCore.swapTest_uniform_key_in_offPromiseZone
#print axioms PvPCore.capp_prs_continuous_scaled_gap
#print axioms PvPCore.capp_breaks_bounded_key_prs
#print axioms PvPCore.dyadic_capp_breaks_prs_witness
#print axioms PvPCore.fin_card_le_of_inj
#print axioms PvPCore.bool_table_card_le_two_pow
#print axioms PvPCore.prefixFree_short_code_card_le
#print axioms PvPCore.plain_short_code_card_le
#print axioms PvPCore.separated_states_require_distinct_oracles
#print axioms PvPCore.StateCloseL1_triangle_two
#print axioms PvPCore.separated_states_require_distinct_oracles_fidelity
#print axioms PvPCore.aaronson_kuperberg_prefixFree_incompressibility
#print axioms PvPCore.aaronson_kuperberg_plain_incompressibility

-- Pillar 20: Metric/Euclidean tensor cut pricing, 1D vs 2D grid isoperimetry, permanent vs determinant, & Boolean x^2=x idempotence collapse
#print axioms PvPCore.triPrice3_symm
#print axioms PvPCore.triPrice3_nonneg
#print axioms PvPCore.triPrice3_dominates_each_edge
#print axioms PvPCore.triHalfPerim3_dominates_each_edge
#print axioms PvPCore.triPrice3_steiner_star_lower_bound
#print axioms PvPCore.triCut_boundary_sandwich
#print axioms PvPCore.cutEdgePrice_submodular
#print axioms PvPCore.cutEdgePrice_subadditive
#print axioms PvPCore.lineCutCount_pos_of_mixed
#print axioms PvPCore.chain1D_prefix_cut_eq_one
#print axioms PvPCore.chain1D_prefix_cut_le_one
#print axioms PvPCore.grid2D_isoperimetric_lower_bound
#print axioms PvPCore.grid2D_monochromatic_or_mixed_dichotomy
#print axioms PvPCore.grid2D_balanced_cut_lower_bound
#print axioms PvPCore.matchgate_1D_vs_grid_2D_crossing_synthesis
#print axioms PvPCore.matPerm_eq_matDet_of_char_two
#print axioms PvPCore.matPerm_eq_matDet_gf2
#print axioms PvPCore.matPerm_allOnes_eq_factorial
#print axioms PvPCore.matDet_allOnes_eq_zero
#print axioms PvPCore.matPerm_ne_matDet_allOnes_ordered
#print axioms PvPCore.matPerm_ne_matDet_int_2x2
#print axioms PvPCore.matPerm_ne_matDet_int_3x3
#print axioms PvPCore.polya_2x2_signed_det_eq_perm
#print axioms PvPCore.polya_3x3_no_hadamard_det_eq_perm
#print axioms PvPCore.evalFormal_boolean_eq_multilinearize
#print axioms PvPCore.multilinearize_isMultilinear
#print axioms PvPCore.multilinearize_idem
#print axioms PvPCore.multilinear_poly_unique_on_cube
#print axioms PvPCore.evalBoolPoly_eq_iff_multilinearize_eq
#print axioms PvPCore.evalFormal_idempVanishPoly_eq_prod
#print axioms PvPCore.idempVanishPoly_eval_two_eq_two_pow
#print axioms PvPCore.idempVanishPoly_zero_on_cube_and_multilinearize
#print axioms PvPCore.idempVanishPoly_support_card_int
#print axioms PvPCore.idempVanishPoly_nonzero_formal_yet_zero_on_cube

-- Pillar 21: Quantum natural proofs barrier (arXiv:2610.06826), Lipschitz magic trap, & O(3, Z[1/sqrt(2)]) 2-adic evasion
#print axioms PvPCore.acceptCount_le_card
#print axioms PvPCore.acceptCount_eq_zero_of_forall_false
#print axioms PvPCore.acceptCount_add_neg
#print axioms PvPCore.isConstructiveOnTrunc_of_margin
#print axioms PvPCore.disjoint_of_constructive_refl
#print axioms PvPCore.acceptCount_ge_of_yes_witnesses
#print axioms PvPCore.unitary_natural_proofs_barrier
#print axioms PvPCore.unitary_natural_proofs_barrier_of_large
#print axioms PvPCore.cNormSq_scaleStatePhase_of_unit
#print axioms PvPCore.state_pral_natural_proofs_barrier
#print axioms PvPCore.magic_rung_natural_barrier
#print axioms PvPCore.relaxed_net_two_step_decomp
#print axioms PvPCore.absLe_mul
#print axioms PvPCore.absLe_one_of_sq_le_one
#print axioms PvPCore.finSum_absLe
#print axioms PvPCore.ortho_entries_bounded_by_one
#print axioms PvPCore.lInfClose_triangle
#print axioms PvPCore.lInfClose_mul_bounded_left
#print axioms PvPCore.lInfClose_mul_bounded_right
#print axioms PvPCore.relaxed_net_two_step_lInf_bound
#print axioms PvPCore.sq_diff_lipschitz_bound
#print axioms PvPCore.pow4_diff_lipschitz_bound
#print axioms PvPCore.ipr4Sum_lipschitz_on_bounded
#print axioms PvPCore.ipr4Sum_lipschitz_on_orthogonal
#print axioms PvPCore.ipr4_threshold_is_constructive_on_trunc
#print axioms PvPCore.ipr4_threshold_trapped_by_natural_barrier
#print axioms PvPCore.sdeQ_add_le_max
#print axioms PvPCore.sdeQ_mul_le_add
#print axioms PvPCore.maxEntrySde_matMul_le_add
#print axioms PvPCore.dyadic_O2_sde_bounded_by_one
#print axioms PvPCore.rot3DyadicQ_orthogonal
#print axioms PvPCore.rot3Pow_orthogonal
#print axioms PvPCore.rot3DyadicQ_cayley_hamilton
#print axioms PvPCore.matTrace_rot3Pow_recurrence
#print axioms PvPCore.chebRot3_odd_of_pos
#print axioms PvPCore.matTrace_rot3Pow_closed_form
#print axioms PvPCore.sdeQ_matTrace_rot3Pow
#print axioms PvPCore.rot3Pow_sde_strict_growth
#print axioms PvPCore.rot3Pow_injective
#print axioms PvPCore.unbounded_sde_on_O3_dyadic
#print axioms PvPCore.rot4Pow_orthogonal_and_sde
#print axioms PvPCore.dyadic_identity_perturbation_unbounded_sde
#print axioms PvPCore.natSqrt_spec
#print axioms PvPCore.intFloorSqrt2_spec
#print axioms PvPCore.sdeQ_roundDyadic_le
#print axioms PvPCore.sde_not_tau_invariant_on_O3
#print axioms PvPCore.roundDyadic_floor_bracket
#print axioms PvPCore.roundDyadicInt_bounds_of_absLe_one
#print axioms PvPCore.finPigeonholePair_spec
#print axioms PvPCore.evasionWitnessO3_spec
#print axioms PvPCore.sde_evades_unitary_natural_proofs_on_O3

-- Pillar 22: Grover/Chebyshev quadratic CAPP, Williams NEXP vs sub-quadratic BQP simulation win-win, Tseitin ceiling, & AGG+21 learning-to-lower-bounds
#print axioms PvPCore.groverProjGood_idempotent
#print axioms PvPCore.groverOracle_orthogonal
#print axioms PvPCore.groverDiffusion_orthogonal
#print axioms PvPCore.groverIterate_orthogonal
#print axioms PvPCore.grover_2d_subspace_closure
#print axioms PvPCore.groverStepMat_det_one
#print axioms PvPCore.groverStepMat_cayley_hamilton
#print axioms PvPCore.grover_norm_invariant
#print axioms PvPCore.grover_iterate_chebyshev
#print axioms PvPCore.grover_step_recurrence
#print axioms PvPCore.grover_step1_matches_chebyshev_T3
#print axioms PvPCore.grover_one_step_quarter_exact
#print axioms PvPCore.grover_2qubit_concrete_circuit_exact
#print axioms PvPCore.grover_quadratic_slope_lower_bound
#print axioms PvPCore.grover_half_window_linear_amplitude
#print axioms PvPCore.grover_quadratic_amplification_exists
#print axioms PvPCore.grover_vs_classical_or_quadratic_gap
#print axioms PvPCore.exists_m0_poly_lt_two_pow
#print axioms PvPCore.subquadratic_sim_beats_exhaustive_capp
#print axioms PvPCore.exists_m0_subquadratic_capp_savings
#print axioms PvPCore.bqp_subquadratic_or_fast_capp_winwin
#print axioms PvPCore.williamsEasyWitnessLaw_nonvacuous
#print axioms PvPCore.subquadratic_bqp_disallow_or_circuit_lower_bound
#print axioms PvPCore.subquadratic_capp_oracle_derandomizes_and_separates
#print axioms PvPCore.tseitin_savings_iff_linear_budget
#print axioms PvPCore.tseitin_variable_blowup_stalls_at_superlinear
#print axioms PvPCore.grover_vs_tseitin_poly_circuit_contrast
#print axioms PvPCore.learn_then_diagonalize_escapes_class
#print axioms PvPCore.padded_hardTable_escapes_poly_circuits
#print axioms PvPCore.cubeSum_rademacher_prod_eq_two_pow
#print axioms PvPCore.boolean_hypothesis_approx_count_bound
#print axioms PvPCore.dyadic_amgm_nat
#print axioms PvPCore.quantum_hypothesis_approx_count_bound
#print axioms PvPCore.agg_theorem_3_1_union_bound_density
#print axioms PvPCore.agg_theorem_3_1_quantum_circuit_density
#print axioms PvPCore.prg_language_circuit_restriction_breaks_natprop
#print axioms PvPCore.prg_security_forbids_easy_slice
#print axioms PvPCore.agg_theorem_3_4_natprop_winwin
#print axioms PvPCore.agg_theorem_1_learning_implies_bqe_not_subset_poly
#print axioms PvPCore.agg21_interfaces_nonvacuous

-- Pillar 23: Unconditional oracle-free shallow quantum supremacy (Bravyi-Gosset-Konig Science 2018: QNC^0 vs NC^0 / RNC^0)
#print axioms PvPCore.cHad2_unitary
#print axioms PvPCore.cSdag2_unitary
#print axioms PvPCore.cLocalGHZGate_unitary
#print axioms PvPCore.ghzH0_unitary
#print axioms PvPCore.ghzCnot01_unitary
#print axioms PvPCore.ghzCnot02_unitary
#print axioms PvPCore.ghzPrepState_closed_form
#print axioms PvPCore.ghzPrepState_unit
#print axioms PvPCore.ghzMeasureLayer_unitary
#print axioms PvPCore.ghz_quantum_circuit_wins_every_valid_input_with_certainty
#print axioms PvPCore.no_local_classical_strategy_wins_all_ghz
#print axioms PvPCore.local_deterministic_strategy_wins_at_most_three
#print axioms PvPCore.local_probabilistic_strategy_max_three_quarters
#print axioms PvPCore.hlfQuadMod4_xor
#print axioms PvPCore.hlfQuadMod4_even_on_kernel
#print axioms PvPCore.hlfHiddenLinear_xor
#print axioms PvPCore.walsh_char_sum_complex
#print axioms PvPCore.hadLayerN_unitary
#print axioms PvPCore.diagPhaseOp_unitary
#print axioms PvPCore.hlfQuantumState_unit
#print axioms PvPCore.hlf_quantum_symmetry_identity
#print axioms PvPCore.hlf_quantum_zero_on_invalid_output
#print axioms PvPCore.hlf_quantum_wins_with_certainty
#print axioms PvPCore.gridColorPartner_matching
#print axioms PvPCore.gridColorEdge_partition
#print axioms PvPCore.depth6QNC0Mat_unitary
#print axioms PvPCore.grid_hlf_factors_depth6_qnc0
#print axioms PvPCore.depth6_qnc0_solves_2d_hlf_with_certainty
#print axioms PvPCore.star3_arms_disjoint
#print axioms PvPCore.star3HLF_gridSupported
#print axioms PvPCore.star3Kernel_in_kernel
#print axioms PvPCore.bipartite_kernel_upperEdge_even
#print axioms PvPCore.star3Kernel_hiddenLinear
#print axioms PvPCore.BoolGateExpr.support_length_le
#print axioms PvPCore.BoolGateExpr.eval_eq_of_support_agree
#print axioms PvPCore.clean_triple_local_ghz_decomp
#print axioms PvPCore.clean_triple_wins_at_most_three
#print axioms PvPCore.clean_triple_refutes_deterministic
#print axioms PvPCore.countFinHitList_le
#print axioms PvPCore.badTripleCount_le
#print axioms PvPCore.star3_threshold_lt
#print axioms PvPCore.exists_clean_triple_of_large_grid
#print axioms PvPCore.nc0_cannot_solve_2d_hlf
#print axioms PvPCore.rnc0_fixed_cone_max_three_quarters
#print axioms PvPCore.nc0_average_case_2d_hlf_bound
#print axioms PvPCore.rnc0_mixture_average_case_2d_hlf_bound

-- Pillar 24: White-Box Forrelation PromiseBQP-completeness, Gap-CubicPhase compiler, bent parity-flip, & GL(M, F_2) contragredient invariance
#print axioms PvPCore.evalCircuitMat_hadamardAll_eq_hadamardCubeQ
#print axioms PvPCore.two_mul_bornAcceptProb_eq_one_sub_echo
#print axioms PvPCore.two_mul_bornAcceptWire_eq_one_sub_echo
#print axioms PvPCore.promiseBQP_iff_echo_amplitude_gap
#print axioms PvPCore.bornAcceptScaledMass_prepInput_eq_bornScaledMass
#print axioms PvPCore.evalHDiagCircuitMat_rewrite
#print axioms PvPCore.circuit_reduces_to_cubic_phase_sum
#print axioms PvPCore.echo_reduces_to_cubic_phase_sum
#print axioms PvPCore.promiseBQP_iff_cubic_phase_gap
#print axioms PvPCore.kForrMat_cz_triple
#print axioms PvPCore.circuit_reduces_to_whitebox_kforrelation
#print axioms PvPCore.echo_reduces_to_whitebox_kforrelation
#print axioms PvPCore.promiseBQP_iff_kforrelation_gap
#print axioms PvPCore.kforrelation_in_circuitCode
#print axioms PvPCore.selfDualBent_hadamard_eigenstate
#print axioms PvPCore.kForr_bent_parity_flip
#print axioms PvPCore.kForrAmplitude_padFn1_of_odd
#print axioms PvPCore.adjXor_suffixXor
#print axioms PvPCore.suffixXor_adjXor
#print axioms PvPCore.kForrWalshMat_even_eq_twoForr_phaseSum
#print axioms PvPCore.kForr_even_folds_to_2forrelation
#print axioms PvPCore.circuit_reduces_to_whitebox_2forrelation
#print axioms PvPCore.echo_reduces_to_whitebox_2forrelation
#print axioms PvPCore.echo_2forrelation_gap_iff
#print axioms PvPCore.forrelation_contragredient_invariance

-- Pillar 25: Baryonic physical complexity bounds (local-depolarizing D_C-cancellation, 3-Rung Gauss-law rigidity, & 3+1D Schwarzschild/Landauer staircase)
#print axioms PvPCore.bernoulli_decay_bound
#print axioms PvPCore.lagrange_identity
#print axioms PvPCore.finSum_cauchy_schwarz
#print axioms PvPCore.matTrace_transpose_mul_sq_le_frob
#print axioms PvPCore.matTrace_mul_sq_le_frob_of_symm
#print axioms PvPCore.frobNormSq_conj_orthogonal
#print axioms PvPCore.frobNormSq_sub_scalar_id
#print axioms PvPCore.depol1_eq_kraus_sum
#print axioms PvPCore.pauli1_orthogonality
#print axioms PvPCore.pauliStrMat_orthogonality
#print axioms PvPCore.localDepol_pauliStrMat
#print axioms PvPCore.localDepol_selfAdjoint
#print axioms PvPCore.pauliCoeff_localDepol
#print axioms PvPCore.pauli_parseval_frobNormSq
#print axioms PvPCore.frobNormSq_localDepol_pauli_sum
#print axioms PvPCore.local_depol_pauli_frobenius_contraction
#print axioms PvPCore.noisyCircuitState_traceless_frob_bound
#print axioms PvPCore.closed_box_noisy_bqcl_dc_cancellation
#print axioms PvPCore.qubit0AcceptProj_balanced
#print axioms PvPCore.universal_pure_catalyst_implies_maximally_mixed
#print axioms PvPCore.closed_box_noisy_bqcl_depth_collapse
#print axioms PvPCore.open_pump_steady_state_bound
#print axioms PvPCore.open_pump_negentropy_ceiling
#print axioms PvPCore.open_pump_episodic_ceiling
#print axioms PvPCore.boundary_cooling_area_law_sub_volume
#print axioms PvPCore.rung1_global_z2_product_catalysis_flips_parity
#print axioms PvPCore.rung2_global_u1_marginal_catalysis_unlocks_second_moment
#print axioms PvPCore.gauss_law_region_sum_eq_boundary_flux
#print axioms PvPCore.u1_closed_graph_total_charge_zero
#print axioms PvPCore.gauss_law_region_parity_eq_boundary_flux
#print axioms PvPCore.z2_closed_graph_total_parity_false
#print axioms PvPCore.U1GaugeSubspace.qRVal_eq_phiBdryVal
#print axioms PvPCore.u1_gauss_charge_op_factors_to_boundary
#print axioms PvPCore.u1_gauss_expectation_eq_boundary_marginal
#print axioms PvPCore.rung3_local_gauss_marginal_catalysis_locks_all_moments
#print axioms PvPCore.rung3_local_z2_gauss_locks_parity
#print axioms PvPCore.rung3_local_gauss_tv_data_processing_bound
#print axioms PvPCore.interior_dipole_preserves_gauss_and_boundary
#print axioms PvPCore.closed_plaquette_wilson_loop_preserves_gauss_and_boundary
#print axioms PvPCore.neutral_dipole_and_wilson_loop_preserve_gauss_and_boundary
#print axioms PvPCore.wilson_line_disturbs_boundary_flux
#print axioms PvPCore.rung1_and_rung2_dyadicQ_witnesses
#print axioms PvPCore.lightcone_packing_cubic_tax
#print axioms PvPCore.landauer_surface_cooling_quadratic_tax
#print axioms PvPCore.schwarzschild_hoop_linear_tax
#print axioms PvPCore.baryonic_exponent_staircase_dominance
#print axioms PvPCore.desitter_finite_qubit_ceiling
#print axioms PvPCore.no_unbounded_baryonic_qubits_in_desitter

-- Pillar 26: Heavy-tail CL vs QCL / EQ_U CL dichotomy (LMT00 rotation system, collision-free stall bijection, RCLP in EQ_U CL, Adelman/HSG shift-counter lift, falling-factorial CL^O != QCL^O, & F_2-symplectic Clifford obstruction)
#print axioms PvPCore.alpha_involutive
#print axioms PvPCore.rho_bijective
#print axioms PvPCore.phi_bijective
#print axioms PvPCore.lmt00_phi_bijective
#print axioms PvPCore.disjoint_trajectory_kac_sum_le
#print axioms PvPCore.disjoint_trajectory_markov_2S_le
#print axioms PvPCore.lmt00_euler_kac_sum_le
#print axioms PvPCore.lmt00_markov_slow_le
#print axioms PvPCore.lmt00_reversible_exact_hit_time
#print axioms PvPCore.stallStep_left_inv
#print axioms PvPCore.stallStep_right_inv
#print axioms PvPCore.stallStep_bijective
#print axioms PvPCore.bennettProbe_involutive
#print axioms PvPCore.truncated_bennett_probe_exact_epr
#print axioms PvPCore.variable_halting_rclp_in_equ_cl
#print axioms PvPCore.exists_shift_cover_constructive
#print axioms PvPCore.shiftCounterUnitary_involutive
#print axioms PvPCore.shift_counter_exact_epr_of_hitting
#print axioms PvPCore.cl_poly_in_equ_cl_poly
#print axioms PvPCore.hsg_derandomizes_cl_to_equ_cl
#print axioms PvPCore.matching_monomial_falling_factorial_identity
#print axioms PvPCore.matching_monomial_falling_factorial_ring
#print axioms PvPCore.allMatchings_length
#print axioms PvPCore.allMatchings_valid
#print axioms PvPCore.mem_allMatchings_of_valid
#print axioms PvPCore.uniPoly_factor_of_root
#print axioms PvPCore.poly_roots_bound_degree
#print axioms PvPCore.monomialPoly_vanishes_at_N0
#print axioms PvPCore.eqp_oracle_degree_lower_bound
#print axioms PvPCore.eqp_oracle_terms_lower_bound
#print axioms PvPCore.OracleSlice.oPi_involutive
#print axioms PvPCore.cl_oracle_alg_correct_and_restores
#print axioms PvPCore.hadamard_frobenius_half_bound
#print axioms PvPCore.htF2_kernel_indep_basis
#print axioms PvPCore.htF2_exists_dual_basis
#print axioms PvPCore.htF2_kernel_count_eq
#print axioms PvPCore.symplectic_lagrangian_double_intersection
#print axioms PvPCore.symplectic_clifford_isotropic_half_support

-- Pillar 27: Permuted ROBP 2-Forrelation phase transition (same-order transfer collapse, width-2 Fourier L1 & exact rank-1 collapse, width-4 Ring-Copy GapP/PromiseBQP reduction, & FGHZ-style lightcone quantization + non-local width-6 escape)
#print axioms PvPCore.forrTransferProd_entry
#print axioms PvPCore.sameOrder_robp_2forr_eq_transfer_product
#print axioms PvPCore.sameOrder_robp_2forr_eq_start_row_dot
#print axioms PvPCore.forrelation_eq_walsh_dot
#print axioms PvPCore.walsh_parseval_int
#print axioms PvPCore.cubeSum_cauchy_schwarz_int
#print axioms PvPCore.fourier_l1_bounded_forrelation_approx
#print axioms PvPCore.forrelation_heavy_fourier_parseval_approx
#print axioms PvPCore.width2_robp_state_fourier_l1_le
#print axioms PvPCore.width2_robp_fourier_l1_le
#print axioms PvPCore.width2_robp_permuted_2forr_bound
#print axioms PvPCore.width2_robp_rank1_decomp
#print axioms PvPCore.width2_vs_permuted_robp_exact_eval
#print axioms PvPCore.bentMatchingROBP_eval
#print axioms PvPCore.bentMatching_walsh_sum
#print axioms PvPCore.forrelation_with_permuted_bent
#print axioms PvPCore.robp_width_ge_of_distinct_residuals
#print axioms PvPCore.myhill_nerode_width4_lower_bound
#print axioms PvPCore.ringCopyRowROBP_eval
#print axioms PvPCore.ringCopyPerm_left_inv
#print axioms PvPCore.ringCopyPerm_right_inv
#print axioms PvPCore.ringCopy_2forr_eq_pow2_mul_cubicSum
#print axioms PvPCore.cubicHypergraph_to_width4_ringCopy_2forr
#print axioms PvPCore.echo_circuit_reduces_to_width4_ringCopy_2forr
#print axioms PvPCore.dyadic_marginal_quantization_gap
#print axioms PvPCore.independent_marginal_product_le
#print axioms PvPCore.psiForr_at_zero
#print axioms PvPCore.psiForr_unit_norm
#print axioms PvPCore.cubeSum_masked_dot
#print axioms PvPCore.forr_marginal_eq_lightcone_restriction
#print axioms PvPCore.forr_lightcone_marginal_quantization_gap
#print axioms PvPCore.psi_vanishes_outside_imperfect_set
#print axioms PvPCore.unit_marginals_factor_pure_state
#print axioms PvPCore.forr_sign_recovery_identity
#print axioms PvPCore.bentXorAllOnesROBP_eval
#print axioms PvPCore.psiForrUnnorm_bentXorAllOnes
#print axioms PvPCore.nonlocal_width6_breaks_quantization_gap

-- Pillar 28: Adaptive BQCL in DQC_1 algebraic core, 2-register F_4 Quantum Ben-Or-Cleve, & s=0,c=1 Clifford+T NC^1 phase oracle
#print axioms PvPCore.cmatComm_scale_both
#print axioms PvPCore.cmatComm_scale_both_normSq
#print axioms PvPCore.cH2_unitary
#print axioms PvPCore.cT2_unitary
#print axioms PvPCore.cliffordT_1qubit_and_commutator
#print axioms PvPCore.cmatComm_cX2Pow_cZ2
#print axioms PvPCore.DeMorganFormula.queryCount_le_four_pow_depth
#print axioms PvPCore.evalCliffordTPhase_unit
#print axioms PvPCore.evalCliffordTTree_correct
#print axioms PvPCore.evalCliffordTTree_unitary
#print axioms PvPCore.zero_clean_qubit_nc1_phase_oracle
#print axioms PvPCore.zero_clean_qubit_nc1_phase_oracle_unitary
#print axioms PvPCore.f4Mul_inv
#print axioms PvPCore.f4Trace_add
#print axioms PvPCore.controlled_conj_commutator_block_decomp
#print axioms PvPCore.swapKron_conj_kron
#print axioms PvPCore.dft4_orthogonal
#print axioms PvPCore.heisenberg_weyl_f4_comm
#print axioms PvPCore.wGateF4_orthogonal
#print axioms PvPCore.quantum_ben_or_cleve_f4_mul
#print axioms PvPCore.evalArithF4_correct
#print axioms PvPCore.evalArithF4_orthogonal
#print axioms PvPCore.evalArithF4_restores_catalyst
#print axioms PvPCore.exact_catalyst_reflection_decoupling
#print axioms PvPCore.exact_catalyst_grover_iterate_decoupling
#print axioms PvPCore.exact_catalyst_reflection_decoupling_complex
#print axioms PvPCore.exact_trajectory_channel_factorization
#print axioms PvPCore.exact_prefix_scalar_gram
#print axioms PvPCore.psd_gram_trace_sq_le_sq_trace
#print axioms PvPCore.frobNormSq_liouvilleMat_eq_choi_trace_sq
#print axioms PvPCore.cptp_liouville_frobenius_le_dim_sq
#print axioms PvPCore.block_lower_tri_cptp_frob_bound
#print axioms PvPCore.markov_small_sv_count_bound
#print axioms PvPCore.neumann_series_telescope
#print axioms PvPCore.neumann_truncation_shrinkage
#print axioms PvPCore.neumann_small_sv_4c_cancellation
#print axioms PvPCore.szegedy_walk_chebyshev_step
#print axioms PvPCore.szegedy_walk_projector_chebyshev
#print axioms PvPCore.szegedy_walk_block_encoding_chebyshev
#print axioms PvPCore.binomial_chebyshev_expansion
#print axioms PvPCore.altMultilinearRow_eq_det_mul_id
#print axioms PvPCore.matDet_mul
#print axioms PvPCore.matDet_matScale
#print axioms PvPCore.det_commutator_eq_one
#print axioms PvPCore.det_commutator_eq_one_of_inv
#print axioms PvPCore.center_commutator_root_of_unity
#print axioms PvPCore.su2_rx_rz_commutator_trace
#print axioms PvPCore.su2_rx_rz_exact_restoration_locus

-- Pillar 29: Double critical ROBP width threshold (w*_exact = 3 < w*_approx = 4), exact 11/4 3-step L1-contraction, & White-Box Extremal Forrelation cryptanalysis
#print axioms PvPCore.w3ef_forrSum_le_fourierL1
#print axioms PvPCore.w3ef_parseval
#print axioms PvPCore.w3ef_width2_affine_recurrence
#print axioms PvPCore.w3ef_width2_cp_rank_le_succ
#print axioms PvPCore.w3ef_width2_fourier_l1_le_succ
#print axioms PvPCore.w3ef_width2_forrelation_bound
#print axioms PvPCore.w3ef_finProd_bijection
#print axioms PvPCore.w3ef_rank1_permuted_forr_eq
#print axioms PvPCore.w3ef_finXor_bijection
#print axioms PvPCore.w3ef_cnfROBP_eval
#print axioms PvPCore.w3ef_evenParityGroupsROBP_eval
#print axioms PvPCore.w3ef_grouped_evenParityROBP_eq_inDualCopy
#print axioms PvPCore.w3ef_inDualCopy_walsh_expansion
#print axioms PvPCore.w3ef_width3_cnf_dualCopy_ring_identity
#print axioms PvPCore.w3ef_width3_cnf_dualCopy_exact_identity
#print axioms PvPCore.w3ef_gapP_cnf_selector_identity
#print axioms PvPCore.w3ef_pure_perm_vertexCover_identity
#print axioms PvPCore.w3ef_hexagon_decomp
#print axioms PvPCore.w3ef_canonMap3_exists
#print axioms PvPCore.w3ef_one_step_l1_le
#print axioms PvPCore.w3ef_two_step_l1_le
#print axioms PvPCore.w3ef_width3_three_step_l1_le_11_div_4
#print axioms PvPCore.w3ef_walshUnnorm_robp_eq_dot
#print axioms PvPCore.w3ef_branchL1Sum_inW_bound
#print axioms PvPCore.w3ef_branchL1Sum_nonneg_bound
#print axioms PvPCore.w3ef_width3_fourier_l1_le
#print axioms PvPCore.w3ef_width3_forrelation_sixth_pow_decay
#print axioms PvPCore.w3ef_no_width3_bent_for_N_ge_3
#print axioms PvPCore.w3ef_no_width3_robp_bent_ge_4
#print axioms PvPCore.w3ef_no_width3_bent_for_N_ge_4
#print axioms PvPCore.w3ef_extremal_single_point_sign
#print axioms PvPCore.w3ef_extremal_forrSum_eq
#print axioms PvPCore.w3ef_iterDeriv_top_shift_invariant
#print axioms PvPCore.w3ef_deriv1_cocycle
#print axioms PvPCore.w3ef_top_degree_derivative_linear
#print axioms PvPCore.w3ef_linear_chain_subspace
#print axioms PvPCore.w3ef_gs_kernel_in_V2
#print axioms PvPCore.w3ef_finXor_symm_zero_diag
#print axioms PvPCore.w3ef_char2_cubic_slice_singular
#print axioms PvPCore.w3ef_cubic_block_slice_kernel
#print axioms PvPCore.w3ef_mm_subspace_single_query_break

-- End-to-End Relativized Mixed-Oracle Quantum Circuit Lower Bound, BFM+25 QCL^O <= EQP^O, & CL^O !<= QCL^O Separation
#print axioms PvPCore.exists_nonzero_kernel_complex
#print axioms PvPCore.complex_linIndep_card_le
#print axioms PvPCore.allMatchings_nodup
#print axioms PvPCore.oracleAnsPerm_involutive
#print axioms PvPCore.oraclePiPerm_involutive
#print axioms PvPCore.oracleAnsMat_unitary
#print axioms PvPCore.oraclePiMat_unitary
#print axioms PvPCore.oracleMat_unitary
#print axioms PvPCore.mixedAlgStatePolyTriple_spec
#print axioms PvPCore.mixedAlgDiffSymPoly_spec
#print axioms PvPCore.dedupSymMonomial_eval_eq
#print axioms PvPCore.pruneSymMonomial_spec
#print axioms PvPCore.cleanMonomial_matching_count_eq
#print axioms PvPCore.compileToDiffTerms_deg_le
#print axioms PvPCore.compileToDiffTerms_eval_eq
#print axioms PvPCore.mixed_quantum_alg_diff_expectation_is_poly_vanishing_at_N0
#print axioms PvPCore.no_T_query_mixed_eqp_alg_solves_oracleSlice
#print axioms PvPCore.no_T_query_mixed_quantum_alg_decides_oracle_slice
#print axioms PvPCore.qcl_kraus_scalar_of_pure_restoration
#print axioms PvPCore.qcl_kraus_scalar_of_epr_restoration
#print axioms PvPCore.stepwise_norm_conservation
#print axioms PvPCore.StepwiseQCLMachine.restoresPure_of_restoresEPR
#print axioms PvPCore.qcl_step_halt_prob_catalyst_independent
#print axioms PvPCore.StepwiseQCLMachine.runState_catalyst_orth
#print axioms PvPCore.qcl_worst_case_runtime_le_clean_dim
#print axioms PvPCore.qcl_kac_worst_case_halting_bound
#print axioms PvPCore.qco_matCast_oracleMat_eq_blockDiag
#print axioms PvPCore.StepOracleBlock.evalMat_unitary
#print axioms PvPCore.compileOracleQCLToMixedAlg_unitary
#print axioms PvPCore.compileOracleQCLToMixedAlg_acceptProb_eq
#print axioms PvPCore.oracle_qcl_clean_dim_lower_bound
#print axioms PvPCore.oracle_qcl_clean_dim_lower_bound_epr
#print axioms PvPCore.oracleSlice_size_lt
#print axioms PvPCore.cl_separates_from_qcl_on_oracleSlice

-- Gate-Level {X, CNOT, Toffoli} Syntax.CircuitCode Compiler & Polynomial Size Bounds for HeavyTailQCL (RCLP <= EQ_U CL & CL/poly <= EQ_U CL/poly)
#print axioms PvPCore.evalCircuitMat_perm_of_basisAction
#print axioms PvPCore.evalCircuitMat_reverse_inv
#print axioms PvPCore.applyCircuitTensor_eq_applyBijectionTensor
#print axioms PvPCore.mcxClean_toffoliOnly
#print axioms PvPCore.mcxClean_length_le
#print axioms PvPCore.mcxClean_action_on_zero_scratch
#print axioms PvPCore.compileLutXor_toffoliOnly
#print axioms PvPCore.compileLutXor_length_le
#print axioms PvPCore.compileLutXor_action
#print axioms PvPCore.compileLocalBijection_toffoliOnly
#print axioms PvPCore.compileLocalBijection_length_le
#print axioms PvPCore.compileLocalBijection_action
#print axioms PvPCore.obliviousReadBit_action
#print axioms PvPCore.obliviousReadWindow_action
#print axioms PvPCore.obliviousXorCatBit_action
#print axioms PvPCore.compileObliviousInvolution_toffoliOnly
#print axioms PvPCore.compileObliviousInvolution_gate_count_poly
#print axioms PvPCore.compileObliviousInvolution_exact_action
#print axioms PvPCore.compileLocalPortRotation_toffoliOnly
#print axioms PvPCore.compileLocalPortRotation_length_le
#print axioms PvPCore.compileLocalPortRotation_exact_action
#print axioms PvPCore.compileLMTPhi_toffoliOnly
#print axioms PvPCore.compileLMTPhi_gate_count_poly
#print axioms PvPCore.compileLMTPhi_exact_action
#print axioms PvPCore.compileControlledLMTPhi_toffoliOnly
#print axioms PvPCore.compileControlledLMTPhi_length_le
#print axioms PvPCore.compileControlledLMTPhi_exact_action
#print axioms PvPCore.compileControlledInc_toffoliOnly
#print axioms PvPCore.compileControlledInc_length_le
#print axioms PvPCore.compileControlledInc_action
#print axioms PvPCore.compileStallStep_toffoliOnly
#print axioms PvPCore.compileStallStep_length_le
#print axioms PvPCore.compileStallStep_exact_action
#print axioms PvPCore.compileStallWalk_exact_action
#print axioms PvPCore.compileStallWalk_reverse_exact_action
#print axioms PvPCore.compileBennettProbe_toffoliOnly
#print axioms PvPCore.compileBennettProbe_length_le
#print axioms PvPCore.compileBennettProbe_exact_action
#print axioms PvPCore.compiled_rclp_evalCircuitMat_exact
#print axioms PvPCore.compiled_rclp_realizesCatalytic
#print axioms PvPCore.compileXorShift_toffoliOnly
#print axioms PvPCore.compileXorShift_length_le
#print axioms PvPCore.compileShiftedProbeInc_exact_action
#print axioms PvPCore.compileShiftCounterCircuit_toffoliOnly
#print axioms PvPCore.compileShiftCounterCircuit_length_le
#print axioms PvPCore.compiled_shiftCounter_realizesCatalytic
#print axioms PvPCore.compiled_cl_poly_realizesCatalytic
#print axioms PvPCore.compiled_hsg_derandomizes_cl_to_equ_cl
#print axioms PvPCore.compiled_lmt00_cl_poly_realizesCatalytic
