"""Verification and soundness test suite for White-Box PvP Game 1 & Game 2."""

import math
import random
import sys
import unittest
from pathlib import Path

import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))

from pvp_core.dyadic import Dyadic, DyadicMat
from pvp_core import whitebox_pvp as w


class TestWhiteBoxPvP(unittest.TestCase):
    def test_gf2_linalg_and_trace_matrix(self) -> None:
        rng = random.Random(101)
        for n in (4, 6, 8, 10):
            L, Linv = w.random_gl_n(n, rng)
            self.assertTrue(np.array_equal(w.gf2_matmul(L, Linv), np.eye(n, dtype=np.uint8)))
            W = L[: n // 2]
            W_perp = w.gf2_nullspace(W)
            self.assertEqual(W_perp.shape, (n // 2, n))
            self.assertTrue(np.all(w.gf2_matmul(W, W_perp.T) == 0))
            U = w.gf2_complementary_subspace(W)
            self.assertEqual(w.gf2_rank(np.vstack([W, U])), n)
        for m in (2, 3, 4, 5, 6, 7):
            T = w.gf2m_trace_matrix(m)
            self.assertEqual(T.shape, (m, m))
            self.assertTrue(np.array_equal(T, T.T))
            self.assertEqual(w.gf2_rank(T), m)

    def test_game1_forrelation_exact_and_dyadic(self) -> None:
        # Cross-check exact DyadicMat vs FWHT on n=4, 6
        for n in (4, 6):
            for builder in (w.build_maiorana_mcfarland_pair, w.build_dillon_ps_pair):
                inst = builder(n, is_yes=True, seed=17)
                ftt, gtt = inst.circ_f.truth_table(), inst.circ_g.truth_table()
                phi_fwht = w.exact_forrelation(ftt, gtt)
                phi_dy = w.dyadic_forrelation(ftt, gtt)
                self.assertEqual(phi_dy, Dyadic.one())
                self.assertAlmostEqual(phi_fwht, 1.0, places=12)

        # Check high-degree exact Phi=1.0 on n=8, 10, 12 across all 3 families
        for n in (8, 10, 12):
            m = n // 2
            mm = w.build_maiorana_mcfarland_pair(n, is_yes=True, seed=31)
            dps = w.build_dillon_ps_pair(n, is_yes=True, seed=31)
            is_d = w.build_indirect_sum_pair(n, base_family="dillon", is_yes=True, seed=31)
            for inst in (mm, dps, is_d):
                ftt, gtt = inst.circ_f.truth_table(), inst.circ_g.truth_table()
                self.assertAlmostEqual(w.exact_forrelation(ftt, gtt), 1.0, places=10)
                self.assertEqual(w.algebraic_degree(ftt), m)
                # Exact bent nonlinearity = 2^{n-1} - 2^{n/2 - 1}
                expected_nl = (1 << (n - 1)) - (1 << (m - 1))
                self.assertEqual(w.nonlinearity(ftt), expected_nl)
                self.assertAlmostEqual(w.gowers_u2(ftt), 2.0 ** (-n / 4.0), places=10)

        # Non-bent perturbed variant still has high Forrelation >= 0.65 and is strictly non-bent
        dps10 = w.build_dillon_ps_pair(10, is_yes=True, seed=31)
        pert = w.perturb_to_nonbent(dps10, seed=5)
        ftt_p, gtt_p = pert.circ_f.truth_table(), pert.circ_g.truth_table()
        phi_p = w.exact_forrelation(ftt_p, gtt_p)
        self.assertGreaterEqual(phi_p, 0.65)
        self.assertLess(phi_p, 0.95)
        self.assertLess(w.nonlinearity(ftt_p), (1 << 9) - (1 << 4))

        # NO instances have small Forrelation
        for builder in (w.build_maiorana_mcfarland_pair, w.build_dillon_ps_pair):
            no_inst = builder(10, is_yes=False, seed=42)
            phi_no = w.exact_forrelation(no_inst.circ_f.truth_table(), no_inst.circ_g.truth_table())
            self.assertLess(abs(phi_no), 0.25)

    def test_game1_obfuscation_soundness(self) -> None:
        for builder in (w.build_maiorana_mcfarland_pair, w.build_dillon_ps_pair, w.build_indirect_sum_pair):
            raw = builder(8, is_yes=True, seed=13)
            aff = w.obfuscate_forrelation_pair(raw, mode="affine", seed=77)
            isw = w.obfuscate_forrelation_pair(raw, mode="isw_masked", seed=77)
            ftt_a, gtt_a = aff.circ_f.truth_table(), aff.circ_g.truth_table()
            ftt_m, gtt_m = isw.circ_f.truth_table(), isw.circ_g.truth_table()
            self.assertAlmostEqual(w.exact_forrelation(ftt_a, gtt_a), 1.0, places=10)
            self.assertTrue(np.array_equal(ftt_a, ftt_m))
            self.assertTrue(np.array_equal(gtt_a, gtt_m))
            if aff.true_flat_subspace is not None:
                self.assertTrue(w.verify_flat_subspace(aff.circ_f, aff.true_flat_subspace, seed=1))
                self.assertTrue(w.verify_flat_subspace(isw.circ_f, isw.true_flat_subspace, seed=1))

    def test_game1_blue_team_attacks_and_dillon_immunity(self) -> None:
        # 1. Low-degree Fourier & Pauli truncation
        mm8 = w.obfuscate_forrelation_pair(w.build_maiorana_mcfarland_pair(8, is_yes=True, seed=5), "affine", seed=9)
        ftt, gtt = mm8.circ_f.truth_table(), mm8.circ_g.truth_table()
        # Exact sum of binomial(8, <=2)/256 = (1 + 8 + 28)/256 = 37/256
        self.assertAlmostEqual(w.attack_low_degree_fourier(ftt, gtt, max_deg=2), 37.0 / 256.0, places=10)
        p_full, n_full = w.attack_pauli_forrelation(ftt, gtt, max_weight=8)
        self.assertAlmostEqual(p_full, 1.0, places=10)
        self.assertAlmostEqual(n_full, 1.0, places=10)
        p_tr, _ = w.attack_pauli_forrelation(ftt, gtt, max_weight=3)
        self.assertLess(abs(p_tr), 0.35)

        # 2. DAG linear-cone succeeds on affine MM, blinded on ISW-masked MM and DillonPS
        dag_aff = w.attack_dag_linear_cone(mm8.circ_f, mm8.circ_g, seed=1)
        self.assertTrue(dag_aff.recovered)
        self.assertIsNotNone(dag_aff.W_basis)
        self.assertTrue(w.gf2_same_subspace(dag_aff.W_basis, mm8.true_flat_subspace))
        self.assertAlmostEqual(dag_aff.phi_est, 1.0, places=6)

        mm8_no = w.obfuscate_forrelation_pair(w.build_maiorana_mcfarland_pair(8, is_yes=False, seed=5), "affine", seed=9)
        dag_no = w.attack_dag_linear_cone(mm8_no.circ_f, mm8_no.circ_g, num_samples=512, seed=1)
        self.assertTrue(dag_no.recovered)
        exact_no = w.exact_forrelation(mm8_no.circ_f.truth_table(), mm8_no.circ_g.truth_table())
        self.assertLess(abs(dag_no.phi_est - exact_no), 0.12)

        mm8_isw = w.obfuscate_forrelation_pair(w.build_maiorana_mcfarland_pair(8, is_yes=True, seed=5), "isw_masked", seed=9)
        dag_isw = w.attack_dag_linear_cone(mm8_isw.circ_f, mm8_isw.circ_g, seed=1)
        self.assertFalse(dag_isw.recovered)
        self.assertEqual(dag_isw.status, "BLINDED")

        # 3. Z3 recovers W on affine MM AND even ISW-masked MM!
        z3_aff = w.attack_z3_flat_subspace(mm8.circ_f, mm8.circ_g, timeout_ms=5000, seed=1)
        self.assertTrue(z3_aff.recovered)
        self.assertTrue(w.gf2_same_subspace(z3_aff.W_basis, mm8.true_flat_subspace))
        self.assertAlmostEqual(z3_aff.phi_est, 1.0, places=6)

        z3_isw = w.attack_z3_flat_subspace(mm8_isw.circ_f, mm8_isw.circ_g, timeout_ms=12000, seed=1)
        self.assertTrue(z3_isw.recovered)
        self.assertTrue(w.gf2_same_subspace(z3_isw.W_basis, mm8_isw.true_flat_subspace))
        self.assertAlmostEqual(z3_isw.phi_est, 1.0, places=6)

        # 4. DillonPS on n=8 has ZERO exact second-derivative zero pairs (completely immune!)
        dps8 = w.obfuscate_forrelation_pair(w.build_dillon_ps_pair(8, is_yes=True, seed=5), "affine", seed=9)
        zeros, total = w.count_exact_second_deriv_zeros(dps8.circ_f.truth_table())
        self.assertEqual(zeros, 0)
        self.assertEqual(total, math.comb(255, 2))
        dag_dps = w.attack_dag_linear_cone(dps8.circ_f, dps8.circ_g, seed=1)
        self.assertFalse(dag_dps.recovered)

    def test_game2_exact_dyadic_rewrite_soundness(self) -> None:
        # Exhaustive commutation predicate check on 3-qubit gate library
        sample_gates = [
            w.Gate("H", (0,)), w.Gate("H", (1,)),
            w.Gate("X", (0,)), w.Gate("Z", (0,)), w.Gate("X", (2,)), w.Gate("Z", (2,)),
            w.Gate("CNOT", (0, 1)), w.Gate("CNOT", (1, 0)), w.Gate("CNOT", (0, 2)),
            w.Gate("CZ", (0, 1)), w.Gate("CZ", (1, 2)),
            w.Gate("CCX", (0, 1, 2)), w.Gate("CCX", (0, 2, 1)), w.Gate("CCZ", (0, 1, 2)),
        ]
        mats = [w.circuit_to_dyadic_mat([g], 3) for g in sample_gates]
        for i, g1 in enumerate(sample_gates):
            for j, g2 in enumerate(sample_gates):
                if w.gates_commute(g1, g2):
                    self.assertEqual(mats[i] @ mats[j], mats[j] @ mats[i], f"Unsound commute: {g1}, {g2}")

        # Exact DyadicMat equality of all rewrite identities
        g_ccx = w.Gate("CCX", (0, 2, 3))
        U_ccx = w.circuit_to_dyadic_mat([g_ccx], 4)
        self.assertEqual(w.circuit_to_dyadic_mat(w.rewrite_dirty_toffoli_split(g_ccx, 1), 4), U_ccx)
        self.assertEqual(w.circuit_to_dyadic_mat(w.rewrite_hadamard_rotate_toffoli(g_ccx, 0), 4), U_ccx)
        self.assertEqual(w.circuit_to_dyadic_mat(w.rewrite_hadamard_rotate_toffoli(g_ccx, 1), 4), U_ccx)
        self.assertEqual(w.circuit_to_dyadic_mat(w.rewrite_fredkin_swap_toffoli(g_ccx), 4), U_ccx)
        self.assertEqual(w.circuit_to_dyadic_mat(w._to_h_diagonal_form([g_ccx]), 4), U_ccx)

        g_cx = w.Gate("CNOT", (0, 2))
        U_cx = w.circuit_to_dyadic_mat([g_cx], 3)
        self.assertEqual(w.circuit_to_dyadic_mat(w.rewrite_cnot_triangle(g_cx, 1), 3), U_cx)
        self.assertEqual(w.circuit_to_dyadic_mat(w._to_h_diagonal_form([g_cx]), 3), U_cx)

        # Exact DyadicMat equality of MMD synthesis + Barenco dirty-qubit C^3X on 5 qubits
        patch = [
            w.Gate("CCX", (0, 1, 2)),
            w.Gate("CCX", (2, 3, 0)),
            w.Gate("CNOT", (1, 3)),
            w.Gate("CCX", (0, 3, 1)),
            w.Gate("X", (2,)),
        ]
        perm = w._eval_reversible_perm(patch, [2, 0, 3, 1])
        inv_patch = w.mmd_synthesize_reversible(perm, [2, 0, 3, 1], [4], invert=True)
        fwd_patch = w.mmd_synthesize_reversible(perm, [2, 0, 3, 1], [4], invert=False)
        self.assertEqual(w.circuit_to_dyadic_mat(patch + inv_patch, 5), DyadicMat.eye(32))
        self.assertEqual(w.circuit_to_dyadic_mat(fwd_patch, 5), w.circuit_to_dyadic_mat(patch, 5))

    def test_game2_pauli_tables_and_exact_backprop(self) -> None:
        for name in ("H", "X", "Z", "CNOT", "CZ", "CCX", "CCZ"):
            tbl = w.get_pauli_table(name)
            for p, terms in tbl.items():
                norm_sq = sum(c * c for _, c in terms)
                self.assertAlmostEqual(norm_sq, 1.0, places=9, msg=f"Norm violation in {name} for p={p}")

        # Verify untruncated Pauli back-propagation matches exact statevector <0|W^dagger Z_avg W|0> on n=5
        U = w.generate_chaotic_toffoli_h(5, depth=6, seed=19)
        psi0 = np.zeros(32, dtype=np.float64)
        psi0[0] = 1.0
        psi = w.apply_circuit_to_states(U, 5, psi0)
        probs = psi * psi
        idx = np.arange(32)
        exact_z_avg = sum(float(np.sum(probs * (1.0 - 2.0 * ((idx >> (4 - q)) & 1)))) for q in range(5)) / 5.0
        res = w.pauli_backprop_echo(U, 5, max_terms=4096, num_z_strings=0)
        self.assertAlmostEqual(res.z_avg_expectation, exact_z_avg, places=9)
        self.assertAlmostEqual(res.retained_norm_sq, 1.0, places=9)

    def test_game2_obfuscation_ladder_and_ablations(self) -> None:
        n = 8
        U, Vp, _, ov0 = w.build_loschmidt_echo(n, depth=20, is_yes=True, seed=3)
        self.assertAlmostEqual(ov0, 1.0, places=12)

        # Level 1: syntactic stuck, greedy ({H,Z,CZ,CCZ}) -> 0
        W1 = w.obfuscate_loschmidt_echo(U, Vp, n, level=1, seed=11)
        self.assertAlmostEqual(w.exact_echo_overlap(W1, n), 1.0, places=9)
        self.assertGreater(len(w.rewrite_saturate(W1, n, mode="syntactic")), 20)
        self.assertEqual(len(w.rewrite_saturate(W1, n, mode="greedy")), 0)

        # Level 2: greedy stuck, full (window + H-diag) -> 0
        W2 = w.obfuscate_loschmidt_echo(U, Vp, n, level=2, seed=11)
        self.assertAlmostEqual(w.exact_echo_overlap(W2, n), 1.0, places=9)
        self.assertGreater(len(w.rewrite_saturate(W2, n, mode="greedy")), 50)
        self.assertEqual(len(w.rewrite_saturate(W2, n, mode="full")), 0)

        # Level 3 ablation: WITHOUT internal H in bridge -> classical probing in 'full' breaks it!
        W3_no_h = w.obfuscate_loschmidt_echo(U, Vp, n, level=3, seam_rounds=1, interleave_h_in_bridge=False, seed=11)
        self.assertAlmostEqual(w.exact_echo_overlap(W3_no_h, n), 1.0, places=9)
        red_win = w.rewrite_saturate(W3_no_h, n, mode="window")
        red_full = w.rewrite_saturate(W3_no_h, n, mode="full")
        self.assertGreater(len(red_win), len(red_full))
        self.assertAlmostEqual(w.exact_echo_overlap(red_full, n), 1.0, places=9)

        # Level 3 WITH internal H in bridge -> full rewrite saturation hits obfuscation horizon!
        W3 = w.obfuscate_loschmidt_echo(U, Vp, n, level=3, seam_rounds=2, interleave_h_in_bridge=True, seed=11)
        self.assertAlmostEqual(w.exact_echo_overlap(W3, n), 1.0, places=9)
        red3 = w.rewrite_saturate(W3, n, mode="full")
        self.assertAlmostEqual(w.exact_echo_overlap(red3, n), 1.0, places=9)
        self.assertGreater(sum(1 for g in red3 if g.name in ("CCX", "CCZ")), 40)

        # NO instance soundness check
        U_no, Vp_no, _, ov_no = w.build_loschmidt_echo(n, depth=20, is_yes=False, seed=3)
        self.assertLess(abs(ov_no), 0.15)
        W3_no = w.obfuscate_loschmidt_echo(U_no, Vp_no, n, level=3, seam_rounds=2, seed=11)
        self.assertAlmostEqual(w.exact_echo_overlap(W3_no, n), ov_no, places=9)
        red3_no = w.rewrite_saturate(W3_no, n, mode="full")
        self.assertAlmostEqual(w.exact_echo_overlap(red3_no, n), ov_no, places=9)


if __name__ == "__main__":
    unittest.main(verbosity=2)
