"""Verification suite for Blueprint 3: White-box QLSP (HHL) Krylov structure vs. Chebyshev contraction."""

from __future__ import annotations

import math
import sys
from pathlib import Path
import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))

from pvp_core.dyadic import Dyadic, DyadicMat
from pvp_core.qlsp_chebyshev import (
    HHLClockMatrix,
    OrthogonalGate,
    RealPauliSum,
    ToffoliHCircuit,
    analyze_krylov_structure,
    build_bipartite_expander_qlsp,
    build_bipartite_hypercube_qlsp,
    build_ccz_scrambler_gates,
    build_chaotic_toffoli_h_circuit,
    build_edge_aligned_frustrated_hamiltonian,
    build_frustrated_local_hamiltonian,
    build_loschmidt_echo_circuit,
    chebyshev_hhl_exact,
    chebyshev_hhl_per_slice_truncated,
    chebyshev_hhl_truncated,
    chebyshev_pauli_truncated,
    chebyshev_state_truncated,
    cks_odd_chebyshev_coeffs,
    eval_odd_chebyshev,
    spd_chebyshev_coeffs,
)


def test_cks_and_spd_chebyshev_approximation() -> None:
    for kappa in (2.0, 4.0, 8.0, 16.0, 40.0):
        eps = 1e-3
        odd_coeffs, max_err = cks_odd_chebyshev_coeffs(kappa, eps=eps)
        assert max_err <= eps, f"CKS error {max_err} > {eps} for kappa={kappa}"
        # Verify odd symmetry p(-x) = -p(x) and accuracy on negative interval too
        xs = np.linspace(1.0 / kappa, 1.0, 513)
        p_pos = eval_odd_chebyshev(odd_coeffs, xs)
        p_neg = eval_odd_chebyshev(odd_coeffs, -xs)
        assert np.allclose(p_neg, -p_pos, atol=1e-13)
        assert float(np.max(np.abs(p_neg - (-1.0 / xs)))) <= eps

    # SPD Joukowsky-Chebyshev check on [1/kappa, 1]
    for kappa in (4.0, 16.0, 64.0):
        eps = 1e-4
        coeffs, scale, shift = spd_chebyshev_coeffs(kappa, eps=eps)
        xs = np.linspace(1.0 / kappa, 1.0, 1025)
        u = scale * xs + shift
        # Evaluate sum c_k T_k(u)
        t0 = np.ones_like(u)
        t1 = u.copy()
        val = coeffs[0] * t0 + coeffs[1] * t1
        for k in range(2, len(coeffs)):
            tn = 2.0 * u * t1 - t0
            val = val + coeffs[k] * tn
            t0, t1 = t1, tn
        assert float(np.max(np.abs(val - 1.0 / xs))) <= eps


def test_real_pauli_engine_and_commuting_recurrence() -> None:
    # Antisymmetric XZ (popcount(x & z) = 1, odd) must be rejected
    try:
        RealPauliSum(1, [1], [1], [1.0])
        raise AssertionError("Expected ValueError for antisymmetric XZ Pauli")
    except ValueError:
        pass

    # Symmetric (XZ) x (XZ) = -Y x Y (popcount(3 & 3) = 2, even) must be accepted and symmetric
    yy = RealPauliSum(2, [3], [3], [1.0])
    M_yy = yy.to_dense()
    assert np.allclose(M_yy, M_yy.T)
    assert np.allclose(M_yy @ M_yy, np.eye(4))

    # Exact agreement of dense Chebyshev vs untruncated sparse state vs untruncated Pauli propagation
    for builder in (
        lambda: build_frustrated_local_hamiltonian(5, kappa=4.0, seed=11),
        lambda: build_edge_aligned_frustrated_hamiltonian(5, kappa=4.0, seed=12),
        lambda: build_bipartite_expander_qlsp(5, kappa=4.0, degree=8, seed=13, noncommuting=True),
        lambda: build_bipartite_hypercube_qlsp(5, kappa=4.0),
    ):
        A = builder()
        M = A.to_dense()
        assert np.allclose(M, M.T, atol=1e-14)
        # Exact Frobenius norm identity: ||A||_F = 2^{n/2} * ||coeffs||_2
        assert abs(A.frobenius_norm() - float(np.linalg.norm(M, "fro"))) < 1e-12
        # Exact matvec check
        rng = np.random.default_rng(0)
        v = rng.standard_normal(A.dim)
        assert np.allclose(A.apply_dense(v), M @ v, atol=1e-13)

        inv_ex, op_n, kap = A.exact_inverse_00()
        assert abs(op_n - 1.0) < 1e-10
        assert kap <= 4.05

        odd_coeffs, _ = cks_odd_chebyshev_coeffs(kap, eps=1e-3)
        ch_dense, _ = A.exact_chebyshev_00(odd_coeffs)
        ch_state = chebyshev_state_truncated(A, odd_coeffs, max_states=A.dim)
        ch_pauli = chebyshev_pauli_truncated(A, odd_coeffs, max_paulis=None)
        assert abs(ch_dense - inv_ex) < 2e-3
        assert abs(ch_dense - ch_state.estimate) < 1e-12
        assert abs(ch_dense - ch_pauli.estimate) < 1e-12


def test_local_vs_expander_truncation_separation() -> None:
    n = 8
    kappa = 8.0
    A_loc = build_frustrated_local_hamiltonian(n, kappa=kappa, seed=108)
    A_exp = build_bipartite_expander_qlsp(n, kappa=kappa, degree=12, seed=208, noncommuting=True)

    inv_loc, op_loc, k_loc = A_loc.exact_inverse_00()
    inv_exp, op_exp, k_exp = A_exp.exact_inverse_00()
    assert abs(op_loc - 1.0) < 1e-10 and abs(op_exp - 1.0) < 1e-10
    assert A_loc.frobenius_norm() > 5.0 and A_exp.frobenius_norm() > 5.0

    c_loc, _ = cks_odd_chebyshev_coeffs(k_loc, eps=2e-3)
    c_exp, _ = cks_odd_chebyshev_coeffs(k_exp, eps=2e-3)

    # At M = 32 (12.5% of 2^8), local Hamiltonian stays accurate while expander suffers heavy error
    r_loc = chebyshev_state_truncated(A_loc, c_loc, max_states=32)
    r_exp = chebyshev_state_truncated(A_exp, c_exp, max_states=32)
    rel_loc = abs(r_loc.estimate - inv_loc) / abs(inv_loc)
    rel_exp = abs(r_exp.estimate - inv_exp) / abs(inv_exp)
    assert rel_loc < 0.05, f"Expected local Hamiltonian M=32 rel err < 5%, got {rel_loc:.2%}"
    assert rel_exp > 0.20, f"Expected expander M=32 rel err > 20%, got {rel_exp:.2%}"


def test_dyadic_exact_hhl_hopping_and_moments() -> None:
    # Exact Z[1/sqrt(2)] verification of c * A_hop and the moment-separation theorem at m = 2T + 1
    c_chaos = build_chaotic_toffoli_h_circuit(3, depth=5, seed=3)
    c_echo = build_loschmidt_echo_circuit(3, half_depth=2, seed=3, mid_gate="I")

    for circ in (c_chaos, c_echo):
        hhl = HHLClockMatrix(circ, mode="hopping", readout="all_zero", gamma=0.5)
        D_mat = hhl.build_unscaled_dyadic_mat()
        assert D_mat == D_mat.T, "c * A_hop must be exactly symmetric in DyadicMat"

        # Exact entrywise agreement with apply_dense
        N = hhl.total_dim
        M_float = np.column_stack([hhl.apply_dense(np.eye(N)[:, j]) for j in range(N)])
        assert np.allclose(D_mat.to_float() / hhl.c, M_float, atol=1e-13)

        # Compute exact Dyadic moments (c * A_hop)^m [0, 0] for m = 1 .. 2T + 1
        # Compute exact p in Dyadic via gate products!
        U_dyad = DyadicMat.eye(1 << circ.n_qubits)
        for g in circ.gates:
            U_dyad = circ.gate_to_dyadic(g) @ U_dyad
        alpha_dyad = U_dyad.entry(0, 0)
        p_dyad = alpha_dyad * alpha_dyad
        gamma_dyad = Dyadic(1, 0, 1)  # 1/2

        cur = D_mat
        for m in range(1, 2 * hhl.T + 2):
            entry00 = cur.entry(0, 0)
            if m <= 2 * hhl.T and (m % 2 == 1):
                assert entry00.is_zero(), f"Odd moment m={m} <= 2T must vanish identically!"
            if m == 2 * hhl.T + 1:
                assert entry00 == (gamma_dyad * p_dyad), (
                    f"Exact Dyadic moment mismatch at m=2T+1: {entry00} vs {gamma_dyad * p_dyad}"
                )
            cur = cur @ D_mat


def test_hhl_exact_krylov_collapse_all_modes() -> None:
    n = 6
    fwd = build_ccz_scrambler_gates(n, num_targets=2, toffolis_per_target=2, seed=42)
    c_echo = ToffoliHCircuit(n, fwd + [OrthogonalGate("I", ())] + list(reversed(fwd)))
    c_pert = ToffoliHCircuit(n, fwd + [OrthogonalGate("H", (0,))] + list(reversed(fwd)))
    c_chaos = build_chaotic_toffoli_h_circuit(n, depth=c_echo.depth, seed=99)
    T = c_echo.depth
    L = T + 1

    # 1. Hopping mode: exact Krylov dim T+1 (p in {0,1}) vs 2(T+1) (0 < p < 1), exact tridiagonal
    h_echo = HHLClockMatrix(c_echo, mode="hopping", readout="all_zero", gamma=0.5)
    h_pert = HHLClockMatrix(c_pert, mode="hopping", readout="all_zero", gamma=0.5)
    h_chaos = HHLClockMatrix(c_chaos, mode="hopping", readout="all_zero", gamma=0.5)
    h_q0 = HHLClockMatrix(c_chaos, mode="hopping", readout="qubit0", gamma=0.5)

    ka_echo = analyze_krylov_structure(h_echo)
    ka_pert = analyze_krylov_structure(h_pert)
    ka_chaos = analyze_krylov_structure(h_chaos)
    ka_q0 = analyze_krylov_structure(h_q0)

    assert ka_echo.krylov_dim == L
    assert ka_echo.tridiag_max_err is not None and ka_echo.tridiag_max_err < 1e-13
    assert ka_echo.inv_00_abs_err < 1e-12
    assert ka_echo.termination_residual < 1e-12

    for ka in (ka_pert, ka_chaos, ka_q0):
        expected = L if (ka.exact_readout_prob < 1e-12 or ka.exact_readout_prob > 1 - 1e-12) else 2 * L
        assert ka.krylov_dim == expected, f"Expected kdim={expected}, got {ka.krylov_dim}"
        assert ka.tridiag_max_err is not None and ka.tridiag_max_err < 1e-13
        assert ka.inv_00_abs_err < 1e-12
        assert ka.termination_residual < 1e-12

    # 2. Exact Hankel moment obstruction: moments m <= 2T identical; m = 2T+1 splits by gamma/c^(2T+1) * dp
    max_diff_le_2T = float(np.max(np.abs(ka_echo.moments[: 2 * T + 1] - ka_pert.moments[: 2 * T + 1])))
    assert max_diff_le_2T < 1e-14
    diff_2Tp1 = ka_echo.moments[2 * T + 1] - ka_pert.moments[2 * T + 1]
    pred = (h_echo.gamma / (h_echo.c ** (2 * T + 1))) * (
        ka_echo.exact_readout_prob - ka_pert.exact_readout_prob
    )
    assert abs(diff_2Tp1 - pred) <= 1e-12 * max(abs(pred), 1e-30)

    # 3. Laplacian mode (both beta_in = 0 and beta_in = 1.0 with H_in turned on!)
    for beta_in in (0.0, 1.0):
        h_lap = HHLClockMatrix(c_pert, mode="laplacian", readout="all_zero", gamma=0.5, beta_in=beta_in)
        ka_lap = analyze_krylov_structure(h_lap)
        assert ka_lap.krylov_dim <= 2 * L
        assert ka_lap.inv_00_abs_err < 1e-9
        assert ka_lap.termination_residual < 1e-11
        if beta_in == 0.0:
            assert ka_lap.tridiag_max_err is not None and ka_lap.tridiag_max_err < 1e-13

    # 4. Dirac linear-overlap mode: exact linear encoding 2 * c * gamma * <0^n|U|0^n>, kdim <= 4(T+1)
    h_dir = HHLClockMatrix(c_pert, mode="dirac_linear", readout="all_zero", gamma=0.5)
    ka_dir = analyze_krylov_structure(h_dir)
    assert ka_dir.krylov_dim <= 4 * L
    assert ka_dir.inv_00_abs_err < 1e-12
    assert abs(ka_dir.inv_00_lanczos - 2.0 * h_dir.c * h_dir.gamma * c_pert.exact_overlap_0()) < 1e-12
    assert ka_dir.termination_residual < 1e-11


def test_hhl_dispersion_wall_chebyshev_truncation() -> None:
    n = 6
    c_echo = build_loschmidt_echo_circuit(n, half_depth=8, seed=506, mid_gate="I")
    hhl = HHLClockMatrix(c_echo, mode="hopping", readout="all_zero", gamma=0.5)
    odd_coeffs, _ = cks_odd_chebyshev_coeffs(hhl.kappa, eps=5e-3)

    ex_inv = hhl.exact_inverse_00_analytic()
    ex_ch = chebyshev_hhl_exact(hhl, odd_coeffs)
    assert abs(ex_ch - ex_inv) < 5e-3

    # Untruncated sparse global and per-slice solvers match dense exact Chebyshev to machine precision
    r_full_g = chebyshev_hhl_truncated(hhl, odd_coeffs, max_states=hhl.total_dim)
    r_full_s = chebyshev_hhl_per_slice_truncated(hhl, odd_coeffs, max_states_per_slice=1 << n)
    assert abs(r_full_g.estimate - ex_ch) < 1e-12
    assert abs(r_full_s.estimate - ex_ch) < 1e-12

    # Aggressive truncation below midpoint 2^{-n/2} dispersion crashes completely (>80% relative error)
    r_small_s = chebyshev_hhl_per_slice_truncated(hhl, odd_coeffs, max_states_per_slice=4)
    r_small_g = chebyshev_hhl_truncated(hhl, odd_coeffs, max_states=64)
    assert abs(r_small_s.estimate - ex_inv) / abs(ex_inv) > 0.80
    assert abs(r_small_g.estimate - ex_inv) / abs(ex_inv) > 0.80


if __name__ == "__main__":
    test_cks_and_spd_chebyshev_approximation()
    test_real_pauli_engine_and_commuting_recurrence()
    test_local_vs_expander_truncation_separation()
    test_dyadic_exact_hhl_hopping_and_moments()
    test_hhl_exact_krylov_collapse_all_modes()
    test_hhl_dispersion_wall_chebyshev_truncation()
    print("ALL QLSP_CHEBYSHEV VERIFICATION CHECKS PASSED!")
