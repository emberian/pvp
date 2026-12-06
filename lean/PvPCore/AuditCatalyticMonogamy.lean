/-
  PvPCore/AuditCatalyticMonogamy.lean
  Axiom verification for all flagship theorems in `PvPCore/CatalyticMonogamy.lean`.
  Every theorem must depend strictly on standard Lean 4 axioms
  (or zero axioms) with zero `sorryAx` and zero custom axioms.
-/

import PvPCore.CatalyticMonogamy

-- Suite 1: General Arbitrary-Rank Clean-Space Jacobian/Hessian Monogamy
#print axioms PvPCore.exists_nonzero_kernel_int
#print axioms PvPCore.quadForm_gram_eq_sum_sq
#print axioms PvPCore.no_r_by_r_succ_pos_diag_gram_int
#print axioms PvPCore.no_r_by_m_pos_diag_gram_int
#print axioms PvPCore.no_r_by_m_scalar_gram_int
#print axioms PvPCore.no_r_by_r_succ_scalar_gram_int
#print axioms PvPCore.no_quantum_or_tree_jacobian_lt
#print axioms PvPCore.quantum_or_tree_clean_space_bound
#print axioms PvPCore.quantum_or_tree_jacobian_tight
#print axioms PvPCore.real_quantum_or_tree_clean_space_bound
#print axioms PvPCore.quantum_or_general_clean_space_bound

-- Suite 2: BCKLS Disjoint-Trajectory Expected Halting Bound (PromiseCL ⊆ PromiseZPP)
#print axioms PvPCore.bckls_trajectory_injective
#print axioms PvPCore.bckls_trajectories_disjoint
#print axioms PvPCore.bckls_trajectory_nodup
#print axioms PvPCore.bckls_total_visited_states_le
#print axioms PvPCore.bckls_sum_halting_time_add_C_le
#print axioms PvPCore.bckls_expected_halting_time_le
#print axioms PvPCore.bckls_markov_slow_catalysts_le
#print axioms PvPCore.bckls_markov_2S_le
#print axioms PvPCore.bckls_exists_fast_catalyst

-- Suite 3: Specht Zero-Sum Decoupling & Exact s=1, c=1 Quantum Catalytic AND Gadget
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
