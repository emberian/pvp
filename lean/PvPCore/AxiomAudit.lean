/-
  PvPCore/AxiomAudit.lean
  Axiom verification across all flagship theorems in PvPCore.
  Every theorem must depend strictly on standard Lean 4 axioms
  (or zero axioms for fully constructive proofs) with zero `sorryAx` and zero custom axioms.
-/

import PvPCore.Dyadic
import PvPCore.GoldenTL
import PvPCore.FinGoI
import PvPCore.Catalytic
import PvPCore.SensitivityBounds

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
#print axioms PvPCore.no_s1_catalytic_quantum_or_hessian_int
#print axioms PvPCore.bqcspace_or_tradeoff_nat
#print axioms PvPCore.bqcspace_level2_fourier_bound_nat
#print axioms PvPCore.bqcspace_forrelation_tradeoff_nat
