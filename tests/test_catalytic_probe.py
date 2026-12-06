"""Verification suite for Investigation A (QCL tree merging) and Investigation B (CL / DQC1 / Specht)."""

import itertools
import math
import sys
from pathlib import Path
import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))

from pvp_core.dyadic import Dyadic, DyadicMat
from pvp_core.goi import dqc1_trace_dyadic
from pvp_core.catalytic_probe import (
    barrington_s1_c0_and,
    catalytic_defect_dyadic,
    catalytic_defect_matrix,
    ch_commutator_s1_c1,
    ch_commutator_s1_c1_complex,
    clean_f_or_tree_circuit,
    clean_f_or_two_bqubit_circuit,
    clifford_pauli_frame_gadgets,
    cook_mertz_classical_and,
    cook_mertz_operator_test,
    cook_mertz_specht_leakage_trajectory,
    d4_clifford_commutator_detector,
    d4_clifford_commutator_detector_complex,
    grover_trace_escape_witnesses,
    hadamard_l1_sign_blowup,
    hessian_rank_f_or,
    hessian_rank_f_overlap,
    miracle_so2_complex_state,
    monte_carlo_dqc1_toffoli_estimator,
    real_clifford_d4_elements,
    recursive_ch_and_tree,
    specht_sector_report,
    verify_bckls_disjoint_trajectories,
    verify_q2_decoupling_numerically,
    verify_s4_affine_impossibility,
    z3_prove_nonrestoring_sector_identity,
    z3_prove_specht_decoupling,
)


def test_classical_and_s4_vs_cook_mertz_vs_barrington() -> None:
    # 1. Classical s=1, c=1 impossibility: S_4 == AGL(2, F_2)
    s4 = verify_s4_affine_impossibility()
    assert s4["order_S4"] == 24
    assert s4["order_AGL2_F2"] == 24
    assert s4["S4_equals_AGL2_F2"] is True

    # 2. Zero-catalyst s=1, c=0 Barrington commutators compute AND up to phase (cannot beat det for exact X^{x1 x2})
    I2 = np.eye(2, dtype=np.complex128)
    X = np.array([[0, 1], [1, 0]], dtype=np.complex128)
    Ry_m90 = np.array([[0, 1], [-1, 0]], dtype=np.complex128)
    for x1, x2 in itertools.product((0, 1), repeat=2):
        u_su2, u_o2 = barrington_s1_c0_and(x1, x2)
        if x1 and x2:
            assert np.allclose(u_su2, 1j * X)
            assert abs(np.linalg.det(u_su2) - 1.0) < 1e-12  # det = +1 != det(X) = -1
            assert np.allclose(u_o2, Ry_m90)
        else:
            assert np.allclose(u_su2, I2)
            assert np.allclose(u_o2, I2)

    # 3. Classical s=1, c=2 Cook-Mertz AND: exact restoration & classical subperm at every step
    for x1, x2 in itertools.product((0, 1), repeat=2):
        P, prefixes = cook_mertz_classical_and(x1, x2)
        assert len(prefixes) == 8
        for Pk in prefixes:
            assert Pk.is_classical_subperm()
            assert Pk.sde() == 0
            assert abs(Pk.l1_row_norm() - 1.0) < 1e-12
        expected = DyadicMat.embed_gate(
            DyadicMat.pauli_x() if (x1 and x2) else DyadicMat.eye(2), 3, [0]
        )
        assert P == expected
        exact, defect = catalytic_defect_dyadic(P, clean_qubits=1)
        assert exact and defect < 1e-24
        assert dqc1_trace_dyadic(P, clean_qubits=1) == Dyadic(-1 if (x1 and x2) else 1)


def test_ch_commutator_s1_c1_and_recursive_tree() -> None:
    I2 = DyadicMat.eye(2)
    X = DyadicMat.pauli_x()
    Z = DyadicMat.pauli_z()
    H = DyadicMat.hadamard()

    # Exact s=1, c=1 real-orthogonal CH commutator computes phase-free X^{x1 x2} (x) I_2!
    for x1, x2 in itertools.product((0, 1), repeat=2):
        C = ch_commutator_s1_c1(X if x1 else I2, X if x2 else I2)
        assert C.is_orthogonal()
        expected = DyadicMat.embed_gate(X if (x1 and x2) else I2, 2, [0])
        assert C == expected
        exact, defect = catalytic_defect_dyadic(C, clean_qubits=1)
        assert exact and defect < 1e-24

    # Restores |tau> across all 16 complex Pauli pairs {I, X, Y, Z}^2
    I2c = np.eye(2, dtype=np.complex128)
    Xc = np.array([[0, 1], [1, 0]], dtype=np.complex128)
    Yc = np.array([[0, -1j], [1j, 0]], dtype=np.complex128)
    Zc = np.array([[1, 0], [0, -1]], dtype=np.complex128)
    for u1 in (I2c, Xc, Yc, Zc):
        for u2 in (I2c, Xc, Yc, Zc):
            defect, _ = catalytic_defect_matrix(ch_commutator_s1_c1_complex(u1, u2), clean_qubits=1)
            assert defect < 1e-24

    # Rejection test: CH commutator SHATTERS when Clifford H is plugged in!
    exact_h, defect_h = catalytic_defect_dyadic(ch_commutator_s1_c1(H, X), clean_qubits=1)
    assert not exact_h and defect_h > 1.0

    # Recursive height-2 (4 leaves, all 16 inputs) and height-3 (8 leaves, sample + all-1s) binary AND tree in s=1, c=1!
    for bits in itertools.product((0, 1), repeat=4):
        U = recursive_ch_and_tree(bits)
        expected = DyadicMat.embed_gate(X if all(bits) else I2, 2, [0])
        assert U == expected

    # Height-3 (8 leaves): all-1s and single-0 flips
    assert recursive_ch_and_tree([1] * 8) == DyadicMat.embed_gate(X, 2, [0])
    for zero_pos in range(8):
        bits = [1] * 8
        bits[zero_pos] = 0
        assert recursive_ch_and_tree(bits) == DyadicMat.eye(4)


def test_clifford_pauli_frame_and_d4_nilpotency_ladder() -> None:
    # Pauli-frame stabilizer extraction gadgets
    res = clifford_pauli_frame_gadgets()
    assert all(res.values()), f"Clifford Pauli-frame check failed: {res}"

    # Real Clifford D_4 = <H, X, Z> (3-step nilpotent): q=8 pure-Clifford detector restores ALL 64 pairs!
    D4 = real_clifford_d4_elements()
    assert len(D4) == 8
    I4 = DyadicMat.eye(4)
    X0 = DyadicMat.embed_gate(DyadicMat.pauli_x(), 2, [0])
    flips = 0
    for u1 in D4:
        for u2 in D4:
            C = d4_clifford_commutator_detector(u1, u2)
            assert C.is_orthogonal()
            exact, defect = catalytic_defect_dyadic(C, clean_qubits=1)
            assert exact and defect < 1e-24
            assert C in (I4, X0)
            if C == X0:
                flips += 1
    assert flips == 24

    # Rejection test: D_4 detector SHATTERS immediately on non-Clifford T gate!
    Hc = np.array([[1, 1], [1, -1]], dtype=np.complex128) / math.sqrt(2.0)
    Tc = np.diag([1.0, np.exp(1j * math.pi / 4.0)])
    defect_t, _ = catalytic_defect_matrix(d4_clifford_commutator_detector_complex(Hc, Tc), clean_qubits=1)
    assert defect_t > 0.25


def test_q2_decoupling_and_hessian_monogamy_bounds() -> None:
    # 1. Theorem A1 numerical verification: s=1, c=1, q=2 decouples on Pauli & SU(2)
    for grp in ("Pauli", "SU2"):
        cat_loss, max_ent = verify_q2_decoupling_numerically(group=grp, seed=42)
        assert cat_loss < 1e-10, f"Unexpected cat_loss={cat_loss} on {grp}"
        assert max_ent < 1e-8, f"Expected decoupling (0 entanglement) on {grp}, got {max_ent}"

    # 2. Theorem A3 numerical Hessian rank verification for F_OR across (d, b) and real SO(2^b)
    for d, b, real_sub in [
        (2, 1, False),
        (3, 1, False),
        (4, 1, False),
        (2, 2, False),
        (2, 3, False),
        (2, 1, True),
        (4, 1, True),
        (2, 2, True),
    ]:
        num_r, thy_r = hessian_rank_f_or(d, b, real_subgroup=real_sub)
        assert num_r == thy_r, f"Hessian rank mismatch for (d={d}, b={b}, real={real_sub}): {num_r} vs {thy_r}"

    # 3. Sharp geometric separation: F_overlap (sequential 1-wire) has HALF the rank of F_OR (tree fan-in)!
    ov_r, ov_thy = hessian_rank_f_overlap(b=1, real_subgroup=False)
    for_r, for_thy = hessian_rank_f_or(d=2, b=1, real_subgroup=False)
    assert ov_r == ov_thy == 2  # <= 2^1, realizable with s=1, c=0!
    assert for_r == for_thy == 4  # > 2^1, forces s >= 2 for ALL c, q!

    # 4. Tightness: zero-catalyst clean upper bounds match Theorem A3 to the exact single qubit!
    rng = np.random.default_rng(2025)
    for h in (1, 2, 3):
        d = 1 << h
        Us = []
        for _ in range(d):
            z = rng.normal(size=4)
            z /= np.linalg.norm(z)
            Us.append(np.array([[z[0] + 1j * z[1], -z[2] + 1j * z[3]], [z[2] + 1j * z[3], z[0] - 1j * z[1]]]))
        expected = 1.0 - math.prod(abs(U[0, 0]) ** 2 for U in Us)
        got = clean_f_or_tree_circuit(Us)
        assert abs(got - expected) < 1e-13

    for b in (1, 2, 3):
        N = 1 << b
        A = rng.normal(size=(N, N)) + 1j * rng.normal(size=(N, N))
        B = rng.normal(size=(N, N)) + 1j * rng.normal(size=(N, N))
        U1, _ = np.linalg.qr(A)
        U2, _ = np.linalg.qr(B)
        expected = 1.0 - (abs(U1[0, 0]) ** 2) * (abs(U2[0, 0]) ** 2)
        p_b1, p_b2 = clean_f_or_two_bqubit_circuit(U1, U2)
        assert abs(p_b1 - expected) < 1e-13
        assert abs(p_b2 - expected) < 1e-13

    # 5. Miracle complex SO(2)^2 state (norm 1, |phi_1|^2 = sin^2 t1 sin^2 t2)
    for t1, t2 in [(0.3, 1.1), (1.7, 2.4), (0.0, 0.9), (math.pi / 2, math.pi / 2)]:
        psi = miracle_so2_complex_state(t1, t2)
        assert abs(np.vdot(psi, psi) - 1.0) < 1e-14
        assert abs(abs(psi[1]) ** 2 - (math.sin(t1) * math.sin(t2)) ** 2) < 1e-14


def test_investigation_b_specht_z3_bckls_and_sign_blowup() -> None:
    # 1. Cook-Mertz mid-circuit Specht leakage vs exact 0 leakage at restoration + BCKLS disjointness
    for x1, x2 in itertools.product((0, 1), repeat=2):
        _, prefixes = cook_mertz_classical_and(x1, x2)
        leaks = cook_mertz_specht_leakage_trajectory(x1, x2)
        assert max(leaks) > 0.6  # genuinely enters Specht sector R^2 x W_C mid-circuit!
        assert leaks[-1] < 1e-14  # returns strictly to 0 at restoration!
        bckls = verify_bckls_disjoint_trajectories(prefixes, clean_qubits=1)
        assert bckls["all_steps_injective_disjoint"] is True
        assert bckls["bckls_expected_time_upper_bound"] == 2

    # 2. Specht vs Uniform DQC1 sector report: classical permutation (zero split, diagonal) vs Toffoli+H (nonzero split!)
    T_cm = DyadicMat.embed_gate(DyadicMat.toffoli(), 3, [1, 2, 0])
    H1 = DyadicMat.embed_gate(DyadicMat.hadamard(), 3, [1])
    rep_cl = specht_sector_report(T_cm, clean_qubits=1)
    assert rep_cl["is_classical_perm"] is True
    assert rep_cl["sector_split"] < 1e-14
    assert rep_cl["heisenberg_offdiag_norm"] < 1e-14
    assert rep_cl["sde"] == 0 and abs(rep_cl["l1_row_norm"] - 1.0) < 1e-12

    rep_q = specht_sector_report(H1 @ T_cm @ H1, clean_qubits=1)
    assert rep_q["is_classical_perm"] is False
    assert abs(rep_q["uniform_sector_A0"] - 1.0) < 1e-12
    assert abs(rep_q["specht_sector_AW_avg"] - (1.0 / 3.0)) < 1e-12
    assert abs(rep_q["sector_split"] - (2.0 / 3.0)) < 1e-12
    assert rep_q["heisenberg_offdiag_norm"] > 1.9
    assert rep_q["sde"] == 2 and abs(rep_q["l1_row_norm"] - 2.0) < 1e-12

    # 3. Z3 SMT proofs over ALL permutations in S_8 (c=2) and S_16 (c=3)
    for c in (2, 3):
        assert z3_prove_specht_decoupling(c) == "unsat"
        assert z3_prove_nonrestoring_sector_identity(c) == "unsat"

    # 4. Exact Dyadic trace-lattice escape witnesses: Grover^m on s=1, c=2
    grover_rows = grover_trace_escape_witnesses(max_power=4)
    expected_traces = [Dyadic(1, 0, 1), Dyadic(5, 0, 3), Dyadic(25, 0, 5), Dyadic(65, 0, 7)]
    for row, exp_tr in zip(grover_rows, expected_traces):
        assert row["trace"] == exp_tr
        assert row["denominator_k"] == 2 * row["power"] - 1
        assert row["escapes_S8_lattice"] == (row["power"] >= 2)

    # 5. Exponential 2^{h/2} L1 sign blowup for H^{otimes h} vs zero-sign-problem Monte Carlo for Toffoli
    blowup = hadamard_l1_sign_blowup(max_h=4)
    for row in blowup:
        assert row["sde"] == row["h"]
        assert abs(row["l1_row_norm"] - row["expected_2_pow_h_over_2"]) < 1e-12

    mc = monte_carlo_dqc1_toffoli_estimator(T_cm, clean_qubits=1, num_samples=1000, seed=7)
    assert abs(mc["exact_trace"] - 0.5) < 1e-12
    assert mc["abs_error"] < 0.1
    assert mc["sample_variance"] <= 1.0 + 1e-12


if __name__ == "__main__":
    test_classical_and_s4_vs_cook_mertz_vs_barrington()
    test_ch_commutator_s1_c1_and_recursive_tree()
    test_clifford_pauli_frame_and_d4_nilpotency_ladder()
    test_q2_decoupling_and_hessian_monogamy_bounds()
    test_investigation_b_specht_z3_bckls_and_sign_blowup()
    print("ALL CATALYTIC_PROBE VERIFICATION CHECKS PASSED!")
