/-
  PvPBridge/BridgeAudit.lean
  Kernel axiom audit across all flagship dual-layer bridge theorems in `PvPBridge`.
  Every declaration must depend strictly on standard Lean 4 axioms
  (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorryAx`, zero `Lean.ofReduceBool`,
  and zero custom `.megatheoremAx` axioms.
-/

import PvPCore.CatalyticMonogamy
import PvPBridge.RingBridge
import PvPBridge.DyadicCrtBQL
import PvPBridge.CatalyticQuantumBridge
import PvPBridge.BentDesignBridge
import PvPBridge.KolmogorovEFIBridge
import PvPBridge.NaturalProofsBridge
import PvPBridge.QuantumMCSPBridge
import PvPBridge.QuantumWilliamsBridge
import PvPBridge.WhiteBoxForrelationBridge
import PvPBridge.HeavyTailQCLBridge
import PvPBridge.AdaptiveBQCLBridge
import PvPBridge.FrontierAssuranceBridge

-- Module 0: RingBridge (Shared CommRingOps <-> Mathlib CommRing, finSum, natCast, & CharP 2 bridges)
#print axioms PvPBridge.commRingOfCommRingOps
#print axioms PvPBridge.commRingOpsOfCommRing
#print axioms PvPBridge.pvp_finSum_eq_univ_sum
#print axioms PvPBridge.pvp_natCast_eq_natCast
#print axioms PvPBridge.instCharP2OfAddSelfZero

-- Module 1: DyadicCrtBQL (ZSqrt2 / DyadicQ CommRing, regular rep, bi-diagonal Cramer minors, Primorial CRT)
#print axioms PvPCore.ZSqrt2.instCommRing
#print axioms PvPCore.instCommRingDyadicQ
#print axioms PvPBridge.zsqrt2ToDyadicQ_injective
#print axioms PvPBridge.range_zsqrt2ToDyadicQ_eq_isIntegral
#print axioms PvPBridge.zsqrt2ToMat2_injective
#print axioms PvPBridge.det_zsqrt2ToMat2
#print axioms PvPBridge.trace_zsqrt2ToMat2
#print axioms PvPBridge.bqlHistoryMat_mul_inv
#print axioms PvPBridge.bqlHistoryInv_mul_mat
#print axioms PvPBridge.det_bqlHistoryMat
#print axioms PvPBridge.adjugate_bqlHistoryMat
#print axioms PvPBridge.stepProd_eq_bqlHistoryMat_adjugate
#print axioms PvPBridge.stepProd_eq_signed_submatrix_det
#print axioms PvPBridge.signed_minor_primorial_crt_exact
#print axioms PvPBridge.promiseBQL_acceptance_threshold_iff

-- Module 2: CatalyticQuantumBridge (BCKLS14 over ZSqrt2, ZSqrt2 -> Z compiler, Hadamard eigenstates & RealEncoding, plus underlying Kitaev & PvPCore commutator theorems audited directly)
#print axioms PvPBridge.zsqrt2BilinearCommProg_computes
#print axioms PvPBridge.exec_compileZSqrt2Program
#print axioms PvPBridge.compileZSqrt2Program_preserves_catalytic_restoration
#print axioms PvPBridge.norm_antiCatalystQubit
#print axioms PvPBridge.eval_hadamard_antiCatalystQubit
#print axioms PvPBridge.catalystQubit_spectral_orthogonality
#print axioms PvPBridge.hadamard_placedGate_realSimulates
#print axioms PaperLib.Computability.Quantum.eval_controlledGateCodes
#print axioms PvPCore.chAndTree_correct
#print axioms PvPCore.chAndTree_restores_catalyst
#print axioms PvPCore.chOrTree_restores_catalyst
#print axioms PvPCore.no_s4_classical_2wire_catalytic_and

-- Module 3: BentDesignBridge (Universal Bent Hyperplane Law, ZPhi -> R, 2I character-histogram moments & unitary design bridge)
#print axioms PvPCore.instCommRingZPhi
#print axioms PvPBridge.boolEquivZMod2_finXor
#print axioms PvPBridge.boolEquivZMod2_bitVecDot
#print axioms PvPBridge.bitVecDot_eq_true_iff_dotProduct_eq_one
#print axioms PvPBridge.boolFunEquivZMod2_vecXor
#print axioms PvPBridge.walshHadamardInt_firstDeriv_eq_zero_of_dotProduct_eq_one
#print axioms PvPBridge.isBentZMod2_iff_forall_ne_zero_walshHadamardInt_firstDeriv_zero
#print axioms PvPBridge.walshHadamardTransform_boolDirDeriv_eq_zero_of_bitVecDot
#print axioms PvPBridge.isBentFunction_iff_forall_ne_zero_walshHadamardTransform_boolDirDeriv_zero
#print axioms PvPBridge.bent_boolDirDeriv_walsh_vanishes_hyperplane_and_zero
#print axioms PvPBridge.zphiToReal_phi
#print axioms PvPBridge.zphiToReal_phiSq
#print axioms PvPBridge.zphiToReal_injective
#print axioms PvPBridge.twoICharHistogram_real_moments
#print axioms PvPBridge.unitaryEnsemble_is_5design_not_6design_of_twoICharHistogram
#print axioms Matrix.haarFramePotential_le_unitaryFramePotential
#print axioms Matrix.unitaryFramePotential_eq_haarFramePotential_iff_isUnitaryDesign

-- Module 4: KolmogorovEFIBridge (Levin Kt conservation, GapMKtP oracle pullback, Aaronson-Kuperberg state synthesis, & DyadicQ EFI Matrix bridge)
#print axioms PvPBridge.exists_levinKtNat_le_length_add_clog_of_computableInPolyTime
#print axioms PvPBridge.exists_levinKtNat_comp_le_of_computableInPolyTime
#print axioms PvPBridge.gapMKtP_noSet_oracle_lower_bounds
#print axioms PvPBridge.gapMKtP_noSet_pullback
#print axioms PvPBridge.oracleTableBits_injective
#print axioms PvPBridge.card_gapMKtP_noSet_of_injective_oracles
#print axioms PvPBridge.aaronson_kuperberg_states_force_gapMKtP_hard_oracles
#print axioms PvPBridge.aaronson_kuperberg_fidelity_states_force_gapMKtP_hard_oracles
#print axioms PvPBridge.aaronson_kuperberg_polytime_seed_gapMKtP_hard
#print axioms PvPBridge.pvp_matTrace_eq_matrix_trace
#print axioms PvPBridge.pvp_matMul_eq_matrix_mul
#print axioms PvPBridge.dyadic_efi_marginals_matrix_bridge

-- Module 5: NaturalProofsBridge (Diagonal phase-oracle embedding, stabilizer flatness, PvPCore <-> CslibFrontier Razborov-Rudich pullback)
#print axioms PvPBridge.phaseEmbed_injective
#print axioms PvPBridge.phaseEmbed_orthogonal
#print axioms PvPBridge.phaseEmbed_mul_eq_xor
#print axioms PvPBridge.phaseEmbed_ipr4Sum_and_deficitM4
#print axioms PvPBridge.acceptCount_allPhaseOracles_eq_ncard
#print axioms PvPBridge.pvpcore_barrier_on_phase_oracles
#print axioms PvPBridge.phasePullback_disjoint
#print axioms PvPBridge.phasePullback_ncard_eq
#print axioms PvPBridge.phasePullback_isLarge_iff
#print axioms PvPBridge.phasePullback_isUseful_PPoly_iff
#print axioms PvPBridge.phasePullback_isUseful_of_promise
#print axioms PvPBridge.phasePullback_isNatural_PPoly_of_diag_recognizer
#print axioms PvPBridge.unitary_phase_pullback_natural_barrier

-- Module 6: QuantumMCSPBridge (Circuit finsets, <=16b sparse quantum anticheckers, GapMCSP magnification, & OPS19 majority sharpness)
#print axioms PvPBridge.mem_circuitFinsetLe
#print axioms PvPBridge.card_circuitFinsetLe_poly_bound
#print axioms PvPBridge.inMQCSP_mem_quantumComputableSet
#print axioms PvPBridge.inCleanMCSP_mem_quantumComputableSet
#print axioms PvPBridge.inCMCSP_mem_quantumComputableSet
#print axioms PvPBridge.hardTable_notMem_quantumComputableSet
#print axioms PvPBridge.quantum_good_string_sixteenth_refutation
#print axioms PvPBridge.quantum_exists_sparse_antichecker
#print axioms PvPBridge.quantum_exists_sparse_antichecker_of_le
#print axioms PvPBridge.quantum_exists_sparse_antichecker_poly
#print axioms PvPBridge.mqcsp_exists_sparse_antichecker
#print axioms PvPBridge.cmcsp_exists_sparse_antichecker
#print axioms PvPBridge.gapMCSP_noSet_forces_quantum_antichecker
#print axioms PvPBridge.point_indicators_require_full_antichecker

-- Module 7: QuantumWilliamsBridge (Real/Matrix Grover, Williams expLazyDiagonal & MCSP/EXP win-win, Tseitin 3-CNF ceiling, AGG+21 NaturalProof/SIZE/PPoly)
#print axioms PvPBridge.grover_real_chebyshev_and_quarter_exact
#print axioms PvPBridge.grover_2qubit_mathlib_matrix_exact
#print axioms PvPBridge.subquadratic_grover_sat_implies_hard_witness_expLazyDiagonal
#print axioms PvPBridge.grover_sat_super_exhaustive_budget_inhabited
#print axioms PvPBridge.williamsEasyWitnessLaw_cslib_nexp_winwin
#print axioms PvPBridge.subquadratic_bqp_and_mcsp_npHard_implies_exp_not_subset_PPoly
#print axioms PvPBridge.tseitinFloorSqrt_eq_natSqrt
#print axioms PvPBridge.tseitinSatCNF_linear_savings_iff
#print axioms PvPBridge.tseitinSatCNF_quadratic_and_poly_circuit_stalls
#print axioms PvPBridge.allBoolVecs_filter_length_eq_ncard
#print axioms PvPBridge.agg_theorem_3_1_implies_naturalProof_isLarge
#print axioms PvPBridge.agg_theorem_3_1_quantum_circuits_isLarge
#print axioms PvPBridge.padded_hardTable_notMem_cslib_SIZE
#print axioms PvPBridge.agg21_cslib_learning_implies_bqe_not_subset_SIZE
#print axioms PvPBridge.agg21_cslib_universal_bqe_not_subset_PPoly

-- Module 8: WhiteBoxForrelationBridge (Cslib.Complexity PromiseProblem / conditional PromiseP transfers for WB-kForr & Gap-CubicPhase, semantic folded 2-Forrelation, & MQCSP evaluation collapse)
#print axioms PvPBridge.reduceCircuitToEcho_mapsTo
#print axioms PvPBridge.reduceCircuitToWBKForr_mapsTo
#print axioms PvPBridge.reduceCircuitToWBKForr_length_le
#print axioms PvPBridge.reduceWBKForrToEcho_mapsTo
#print axioms PvPBridge.reduceCircuitToGapCubic_mapsTo
#print axioms PvPBridge.reduceCircuitToSemanticScaled2Forr_mapsTo
#print axioms PvPBridge.contragredientMask_preserves_PromiseSemanticScaled2Forr
#print axioms PvPBridge.wbKForr_in_PromiseP_implies_circuitAccept_of_polyTime
#print axioms PvPBridge.circuitAccept_notMem_PromiseP_implies_wbKForr_of_polyTime
#print axioms PvPBridge.echoAmp_in_PromiseP_implies_wbKForr_of_polyTime
#print axioms PvPBridge.gapCubic_in_PromiseP_implies_circuitAccept_of_polyTime
#print axioms PvPBridge.bornComputesBool_reduces_to_PromiseCircuitAccept
#print axioms PvPBridge.wbKForr_decider_evaluates_all_MQCSP
#print axioms PvPBridge.gapCubic_decider_evaluates_all_MQCSP
#print axioms PvPBridge.semanticScaled2Forr_decider_evaluates_all_MQCSP
#print axioms PvPBridge.promiseP_wbKForr_yields_polyTime_MQCSP_evaluator

-- Module 9: HeavyTailQCLBridge (Mathlib Polynomial.card_roots' over Q[X]/R[X], complex EuclideanSpace unitary EPR restoration for RCLP/Shift-Counter, genuine PaperLib Program lift, & real symplectic Clifford density)
#print axioms PvPBridge.htFact_eq_factorial
#print axioms PvPBridge.htChoose_eq_choose
#print axioms PvPBridge.fallingNat_eq_descFactorial
#print axioms PvPBridge.matching_monomial_rat_expectation
#print axioms PvPBridge.natDegree_uniPolyToMathlib_le
#print axioms PvPBridge.eval_uniPolyToMathlib_intCast
#print axioms PvPBridge.mathlib_poly_roots_oracle_degree_lb
#print axioms PvPBridge.mathlib_poly_roots_oracle_degree_lb_rat
#print axioms PvPBridge.mathlib_poly_roots_oracle_degree_lb_real
#print axioms PvPBridge.pvpcore_diffPoly_mathlib_roots_lb
#print axioms PvPBridge.bijectionTensorUnitary_apply
#print axioms PvPBridge.bijectionTensorUnitary_inner
#print axioms PvPBridge.complex_hilbert_rclp_in_equ_cl
#print axioms PvPBridge.complex_hilbert_shift_counter_epr
#print axioms PvPBridge.paperlib_program_stallStep_bijective
#print axioms PvPBridge.paperlib_transparent_program_bennett_epr
#print axioms PvPBridge.symplectic_clifford_real_density

-- Module 10: AdaptiveBQCLBridge (End-to-end BQCL_{EPR,eps} subseteq DQC_{O(log n)} + Shor-Jordan DQC_k -> DQC_1 complex bridge: doubled-catalyst trace, Binomial-Chebyshev Szegedy walk, SVD 4^c-cancellation, & composed acceptance-bias theorems)
#print axioms PvPBridge.bipartiteLiouvilleMat_id
#print axioms PvPBridge.bipartiteLiouvilleMat_comp
#print axioms PvPBridge.complex_cptp_liouville_frob_sq_le_dim_sq
#print axioms PvPBridge.accObservable_isHermitian
#print axioms PvPBridge.psiOutVec_accObservable_norm_sq
#print axioms PvPBridge.channelApplyEPR_isHermitian
#print axioms PvPBridge.obsTensorEPR_isHermitian
#print axioms PvPBridge.doubled_catalyst_liouville_trace_eq_epr_fidelity
#print axioms PvPBridge.norm_trace_mul_le_hermitianTraceNorm
#print axioms PvPBridge.obsTensorEPR_accObservable_num_radius_le_one
#print axioms PvPBridge.trace_obsTensorEPR_ideal
#print axioms PvPBridge.epr_catalytic_trace_norm_to_bias_error
#print axioms PvPBridge.chebyshevT_eval_eq_pvpChebyshevT
#print axioms PvPBridge.dqcCoinSteps_lt
#print axioms PvPBridge.binomial_chebyshev_coin_expansion
#print axioms PvPBridge.binomial_chebyshev_coin_poly_eq
#print axioms PvPBridge.uniform_coin_walk_expectation_eq_neumann
#print axioms PvPBridge.szegedyWalkMat_unitary
#print axioms PvPBridge.complex_szegedy_walk_block_encoding_chebyshev
#print axioms PvPBridge.uniform_coin_szegedy_walk_eq_truncated_neumann
#print axioms PvPBridge.exists_complex_svd_of_invertible
#print axioms PvPBridge.halmos_unitary_block_encoding_exists
#print axioms PvPBridge.truncatedNeumannInv_sub_inv_svd
#print axioms PvPBridge.truncated_neumann_svd_4c_error_bound
#print axioms PvPBridge.clockTransitionMat_mul_inv
#print axioms PvPBridge.clockInvMat_block_T_0
#print axioms PvPBridge.clockInvMat_frob_sq_le
#print axioms PvPBridge.clockVIn_norm_sq
#print axioms PvPBridge.clockVOut_accObservable_norm_sq
#print axioms PvPBridge.clockInvMat_pin_frob_sq_le
#print axioms PvPBridge.trace_clockInvMat_shiftOp_eq
#print axioms PvPBridge.clockTransitionMat_op_norm_ge_one
#print axioms PvPBridge.clockTransitionMat_op_norm_of_step_bound
#print axioms PvPBridge.dqcDelta0_pos
#print axioms PvPBridge.dqcDelta0_le_inv24
#print axioms PvPBridge.dqcDelta0_inv_poly_bound
#print axioms PvPBridge.dqcWalkK_pos
#print axioms PvPBridge.dqcWalkK_poly_bound
#print axioms PvPBridge.dqcWalkK_large_mode_error_le
#print axioms PvPBridge.dqcDelta0_small_mode_error_eq
#print axioms PvPBridge.dqcHadamardAcceptProb_mem_Icc
#print axioms PvPBridge.bqcl_epr_eps_in_dqcLog_composed_bias_gap
#print axioms PvPBridge.bqcl_epr_eps_in_dqcLog_exists_svd_block_encoding
#print axioms PvPBridge.shor_jordan_dqck_trace_eq_avg_dqc1_complex

-- Module 11: FrontierAssuranceBridge (ExactRat ->+*o Q, DyadicQ/ComplexPair ->+* R/C unitary & Gram-PSD, FinChar2Field GF(16)/GF(32) Field & CharP 2, matDet <-> Matrix.det)
#print axioms PvPCore.instCommRingExactRat
#print axioms PvPCore.instCommRingComplexPairDyadicQ
#print axioms PvPBridge.exactRatToRatRingHom
#print axioms PvPBridge.exactRatToRat_add
#print axioms PvPBridge.exactRatToRat_mul
#print axioms PvPBridge.exactRatToRat_neg
#print axioms PvPBridge.exactRatToRat_sub
#print axioms PvPBridge.exactRatToRat_inv
#print axioms PvPBridge.exactRatToRat_injective
#print axioms PvPBridge.exactRatToRat_surjective
#print axioms PvPBridge.exactRatToRat_lt_iff
#print axioms PvPBridge.exactRatToRat_le_iff
#print axioms PvPBridge.robpk_sequential_sampler_chain_rule_rat
#print axioms PvPBridge.crk4_three_perm_4forr_chebyshev_bound_rat
#print axioms PvPBridge.dyadicQToReal
#print axioms PvPBridge.dyadicQToReal_injective
#print axioms PvPBridge.dyadicQToReal_lt_iff
#print axioms PvPBridge.dyadicQToReal_le_iff
#print axioms PvPBridge.complexPairDyadicToComplex
#print axioms PvPBridge.complexPairDyadicToComplex_injective
#print axioms PvPBridge.complexPairDyadicToComplex_conj
#print axioms PvPBridge.complexPairDyadicToComplex_cNormSq
#print axioms PvPBridge.isUnitaryMat_iff_complex_unitary
#print axioms PvPBridge.tci_isGramPSD_implies_complex_posSemidef
#print axioms PvPBridge.instFieldFinChar2Field
#print axioms PvPBridge.instCharPFinChar2Field
#print axioms PvPBridge.card_bridgeGF16
#print axioms PvPBridge.bridgeGF16_add_self_eq_zero
#print axioms PvPBridge.bridgeGF16_frobenius_eq_sq_and_kfj
#print axioms PvPBridge.card_bridgeGF32
#print axioms PvPBridge.bridgeGF32_add_self_eq_zero
#print axioms PvPBridge.bridgeGF32_frobenius_eq_sq
#print axioms PvPBridge.pvPCoreSkipIdx_eq_succAbove
#print axioms PvPBridge.pvPCoreEraseRowCol_eq_submatrix
#print axioms PvPBridge.pvPCoreAltSign_int_eq_neg_one_pow
#print axioms PvPBridge.pvPCoreMatDet_eq_mathlibDet
#print axioms PvPBridge.bql_circuit_cramer_minor_mathlibDet
