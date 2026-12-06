"""Comprehensive tests for Probe 1 (Global-Clifford Two-MASA Normalizer Defect Omega_MASA),
Probe 2 (Pure Real Z[1/sqrt(2)] Synthetic-Flux Fock-Space Cooperon),
Probe 3 (Growing-Genus g = Theta(n) Laurent Artin-Schreier Curves), and
Probe 4 (Jarzynski Forward-Only Variance Blowup vs. Crooks Bidirectional Acceptance).
"""

import math
import sys
import time
from pathlib import Path

import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))

from pvp_core.dyadic import Dyadic, DyadicMat
from pvp_core.goi_monotone import (
    build_reflective_echo_conduct,
    eval_cj_forward_echo,
    weingarten_echo_upper_bound,
)
from pvp_core.goi import exec_goi_dyadic
from pvp_core.kloosterman_triple import PRIM_POLYS, gf2n_mul, gf2n_pow, gf2n_trace_table
from pvp_core.two_masa_jarzynski import (
    artin_schreier_point_count_char2,
    build_peierls_diag_dyadic,
    build_random_clifford,
    compute_omega_masa,
    compute_ptm_and_anticommutator,
    cooperon_return_dyadic,
    cooperon_return_real,
    crooks_bar_variance_exact,
    echo_forward_vs_crooks_variance_exact,
    embed_unitary,
    enumerate_lagrangians,
    haar_orthogonal,
    jarzynski_quench_variance_exact,
    peierls_rotation_dyadic_pi4,
    probe1_benchmark_suite,
    recover_single_masa_decomposition,
    run_cooperon_regime_comparison,
    run_dyadic_coe_to_cue_crossover,
    run_growing_genus_sweep,
    run_jarzynski_crooks_scaling,
    symplectic_anticomm_matrix,
    symplectic_j_dyadic,
)


# =============================================================================
# Probe 1 Tests: Global-Clifford Two-MASA Normalizer Defect Omega_MASA(U)
# =============================================================================


def test_probe1_symplectic_fwht_and_lagrangians() -> None:
    """Verify symplectic FWHT matches dense anticommutator multiplication and
    canonical RREF Lagrangian counts equal prod_{k=1}^n (2^k + 1).
    """
    for n in (2, 3, 4):
        lags = enumerate_lagrangians(n)
        expected = math.prod((1 << k) + 1 for k in range(1, n + 1))
        assert len(lags) == expected, f"n={n}: got {len(lags)}, expected {expected}"
        anti = symplectic_anticomm_matrix(n)
        # Spot-check first 20 Lagrangians are genuine commuting subgroups of size 2^n
        for elems in lags[:20]:
            assert len(elems) == (1 << n)
            assert elems[0] == 0
            sub_anti = anti[np.ix_(elems, elems)]
            assert np.all(sub_anti == 0.0)

    # Verify FWHT anticommutator equals dense matmul on a nontrivial 4-qubit gate
    H = DyadicMat.hadamard().to_float().astype(np.complex128)
    TOFF = DyadicMat.toffoli().to_float().astype(np.complex128)
    P4 = embed_unitary(TOFF, 4, [0, 1, 2]) @ embed_unitary(TOFF, 4, [1, 2, 3])
    H4 = np.kron(np.kron(H, H), np.kron(H, H))
    U = P4 @ H4 @ P4
    R1, W1, K1 = compute_ptm_and_anticommutator(U, use_fwht=True)
    R2, W2, K2 = compute_ptm_and_anticommutator(U, use_fwht=False)
    assert np.allclose(R1, R2, atol=1e-13)
    assert np.allclose(W1, W2, atol=1e-13)
    assert np.allclose(K1, K2, atol=1e-12)


def test_probe1_global_clifford_spoofs_and_recovery() -> None:
    """Verify:
    1. Global-Clifford spoofs fool BOTH naive branching_excess AND exact exhaustive
       local 1-qubit Clifford minimization (and have M_2 > 0, MajoranaLeakage > 0),
       while Omega_MASA == 0 identically and zero-locus symplectic recovery reconstructs
       exact Clifford frames (C1_hat, C2_hat) reducing U to a monomial matrix (< 1e-11).
    2. Alternating Two-MASA BQP gates (Toffoli * H^{otimes n} * Toffoli) have strictly
       positive Omega_MASA > 0 (and at n=4 even rank_threshold_tau > 0).
    3. Exact global-Clifford bi-invariance: Omega_MASA(C_L U C_R) == Omega_MASA(U).
    """
    profiles = probe1_benchmark_suite()
    by_name = {p.name: p for p in profiles}

    # 3-qubit LC-reducibility surprise for symmetric single-Toffoli conjugation
    p_lc = by_name["n=3 Symm Spoof C*Toff*C^dag (LC-reducible)"]
    assert p_lc.branching_excess > 0.9
    assert p_lc.min_local_clifford_branching == 0.0
    assert p_lc.omega_masa == 0.0
    assert p_lc.is_single_masa

    # All genuine global-Clifford spoofs fool BOTH naive branching and local Clifford min!
    spoof_names = [
        "n=3 Asymm Spoof C1*Toff*C2^dag",
        "n=3 Symm Spoof C*P_2Toff*C^dag",
        "n=4 Symm Spoof C_cl*C3X*C_cl^dag",
        "n=4 Symm Spoof C_st*P_2Toff*C_st^dag",
        "n=4 Full Spoof C1*D_rand*P4*C2",
    ]
    for nm in spoof_names:
        p = by_name[nm]
        assert p.branching_excess > 0.9, f"{nm}: branching={p.branching_excess}"
        assert p.min_local_clifford_branching > 0.35, f"{nm}: loc_min={p.min_local_clifford_branching}"
        assert p.channel_magic_m2 > 1.0, f"{nm}: M2={p.channel_magic_m2}"
        assert p.majorana_leakage > 0.2, f"{nm}: Maj={p.majorana_leakage}"
        assert p.omega_masa == 0.0, f"{nm}: Omega_MASA={p.omega_masa}"
        assert p.is_single_masa, f"{nm}: failed zero-locus recovery"
        assert p.recovered_monomial_residual is not None and p.recovered_monomial_residual < 1e-11

    # Alternating Two-MASA BQP gates have strictly positive Omega_MASA
    p_bqp3 = by_name["n=3 Two-MASA Toff*H3*Toff"]
    p_bqp4 = by_name["n=4 Two-MASA P4*H4*P4"]
    assert abs(p_bqp3.omega_masa - 3.0 / 16.0) < 1e-10
    assert not p_bqp3.is_single_masa
    assert abs(p_bqp4.omega_masa - 9.0 / 32.0) < 1e-10
    assert not p_bqp4.is_single_masa
    assert p_bqp4.rank_threshold_tau > 0.05  # Fast O(n * 4^n) certificate without Lagrangian search!

    # Verify global Clifford bi-invariance Omega_MASA(C_L U C_R) == Omega_MASA(U) on n=3, 4
    H = DyadicMat.hadamard().to_float().astype(np.complex128)
    TOFF = DyadicMat.toffoli().to_float().astype(np.complex128)
    H3 = np.kron(np.kron(H, H), H)
    U3 = TOFF @ H3 @ TOFF
    CL3 = build_random_clifford(3, depth=20, seed=77)
    CR3 = build_random_clifford(3, depth=20, seed=88)
    p3_rot = compute_omega_masa(CL3 @ U3 @ CR3, name="n=3 rotated BQP")
    assert abs(p3_rot.omega_masa - p_bqp3.omega_masa) < 1e-11

    H4 = np.kron(H3, H)
    P4 = embed_unitary(TOFF, 4, [0, 1, 2]) @ embed_unitary(TOFF, 4, [1, 2, 3])
    U4 = P4 @ H4 @ P4
    CL4 = build_random_clifford(4, depth=24, seed=101)
    CR4 = build_random_clifford(4, depth=24, seed=202)
    p4_rot = compute_omega_masa(CL4 @ U4 @ CR4, name="n=4 rotated BQP")
    assert abs(p4_rot.omega_masa - p_bqp4.omega_masa) < 1e-11

    # Verify real-Lagrangian synthesis emits ZERO S gates for purely real Clifford spoof!
    CNOT = DyadicMat.cnot().to_float().astype(np.complex128)
    C_real = embed_unitary(CNOT, 3, [1, 2]) @ embed_unitary(CNOT, 3, [0, 1]) @ H3
    P3_2toff = embed_unitary(TOFF, 3, [0, 1, 2]) @ embed_unitary(TOFF, 3, [1, 2, 0])
    U_real_spoof = C_real @ P3_2toff @ C_real.T
    rec_real = recover_single_masa_decomposition(U_real_spoof)
    assert rec_real is not None
    assert rec_real.monomial_branching_residual < 1e-11
    assert not any(g.startswith("S(") for g in rec_real.C1_inv_gates)
    assert not any(g.startswith("S(") for g in rec_real.C2_gates)
    assert np.allclose(rec_real.C1_hat.imag, 0.0, atol=1e-12)
    assert np.allclose(rec_real.C2_hat.imag, 0.0, atol=1e-12)


# =============================================================================
# Probe 2 Tests: Pure Real Z[1/sqrt(2)] Synthetic-Flux Fock-Space Cooperon
# =============================================================================


def test_probe2_exact_dyadic_cooperon_algebra() -> None:
    """Verify exact Z[1/sqrt(2)] identities for J = XZ, R_J(pi/4) = HZ, U^T U == I,
    and exact dyadic Cooperon return amplitude decay across {Toffoli, H} depth on n = 3.
    """
    J = symplectic_j_dyadic()
    Z = DyadicMat.pauli_z()
    I2 = DyadicMat.eye(2)
    assert (J @ J) == (-I2)
    assert J.T == (-J)
    assert (Z @ J @ Z) == (-J)

    R = peierls_rotation_dyadic_pi4()
    assert R.is_orthogonal()
    assert (R @ R) == J  # (e^{i pi/4})^2 = i -> J!
    assert (Z @ R.T @ Z @ R) == J  # (e^{i pi/4})^2 = J, trace == 0!
    assert (Z @ R.T @ Z @ R).trace() == Dyadic.zero()

    # Exact n = 3 real dyadic circuit in O(16, Z[1/sqrt(2)])
    n = 3
    dim = 1 << n
    phi_bits = [bin(x).count("1") & 1 for x in range(dim)]
    D_dy = build_peierls_diag_dyadic(n, phi_bits)
    assert D_dy.is_orthogonal()

    H0 = DyadicMat.embed_gate(DyadicMat.hadamard(), n, [0]).kron(I2)
    H1 = DyadicMat.embed_gate(DyadicMat.hadamard(), n, [1]).kron(I2)
    H2 = DyadicMat.embed_gate(DyadicMat.hadamard(), n, [2]).kron(I2)
    T012 = DyadicMat.embed_gate(DyadicMat.toffoli(), n, [0, 1, 2]).kron(I2)
    T120 = DyadicMat.embed_gate(DyadicMat.toffoli(), n, [1, 2, 0]).kron(I2)

    # Pure classical MASA: exact Cooperon == 1
    assert cooperon_return_dyadic(T012 @ T120) == Dyadic.one()

    # Single-MASA Hadamard dressed by D: C == 1/2 (1 step), 1 (2 steps -> cancels!)
    H_dr0 = D_dy.T @ H0 @ D_dy
    assert H_dr0.is_orthogonal()
    assert cooperon_return_dyadic(H_dr0) == Dyadic(1, 0, 1)
    assert cooperon_return_dyadic(H_dr0 @ H_dr0) == Dyadic.one()

    # Chaotic {Toffoli, H} real dyadic circuit: U^T U == I identically, yet C drops < 1/2!
    U_ch = T120 @ (D_dy.T @ H1 @ H2 @ D_dy) @ T012 @ (D_dy.T @ H0 @ H1 @ D_dy)
    assert U_ch.is_orthogonal()
    c_dy = cooperon_return_dyadic(U_ch)
    c_fl = cooperon_return_real(U_ch.to_float())
    assert abs(c_dy.to_float() - c_fl) < 1e-13
    assert c_dy.to_float() < 0.45


def test_probe2_regime_separation_and_coe_to_cue_crossover() -> None:
    """Verify:
    1. Localized / Single-MASA / Commuting-Flux regimes stay non-decaying (>= cos^2(theta)),
       while delocalized chaotic {Toffoli, H} decays exponentially C(theta, T) ~ exp(-gamma T)
       with quadratic small-flux scaling gamma(theta) / sin^2(theta) ~= const.
    2. Palindromic real-dyadic Floquet circuits in O(64, Z[1/sqrt(2)]) cross over from
       COE (beta=1, exact F^T = F, <r> ~ 0.531) at theta=0 to CUE (beta=2, <r> ~ 0.600)
       at theta = pi/4.
    """
    summaries = run_cooperon_regime_comparison(n=4, max_depth=16, num_chaotic_trials=10, seed=2026)
    by_lbl = {s.theta_label: s for s in summaries}

    for s in summaries:
        cos2 = math.cos(s.theta) ** 2
        assert all(abs(v - 1.0) < 1e-12 for v in s.classical_masa)
        assert min(s.single_masa_hadamard) >= cos2 - 1e-9
        assert min(s.commuting_diag_ccz_h) >= cos2 - 1e-9
        assert s.fitted_decay_rate > 0.0
        # Final chaotic Cooperon strictly below localized regimes
        assert s.chaotic_toffoli_h_mean[-1] < min(s.commuting_diag_ccz_h) - 0.08

    # Quadratic small-flux Cooperon mass scaling: gamma / sin^2(theta) consistent between 0.20 and 5-12-13
    r_small = by_lbl["small (0.20)"].decay_rate_over_sin2
    r_pyth = by_lbl["Pythagorean 5-12-13"].decay_rate_over_sin2
    assert 0.25 < r_small < 0.85
    assert abs(r_small - r_pyth) / r_small < 0.25

    # Strong exponential suppression at dyadic pi/4 and Pythagorean 3-4-5
    assert by_lbl["dyadic pi/4 (1/sqrt(2))"].chaotic_toffoli_h_mean[-1] < 0.15
    assert by_lbl["Pythagorean 3-4-5"].chaotic_toffoli_h_mean[-1] < 0.12

    # COE (beta=1) -> CUE (beta=2) spectral crossover purely inside real dyadic O(64, Z[1/sqrt(2)])
    xover = run_dyadic_coe_to_cue_crossover(n=5, num_trials=40, half_depth=8, seed=2026)
    assert xover.max_trs_defect_theta0 < 1e-12
    assert xover.min_trs_defect_pi4 > 1.0
    assert 0.50 < xover.mean_r_theta0_coe < 0.565
    assert 0.58 < xover.mean_r_pi4_cue < 0.63
    assert xover.mean_r_pi4_cue - xover.mean_r_theta0_coe > 0.04


# =============================================================================
# Probe 3 Tests: Growing-Genus g = Theta(n) Laurent Artin-Schreier Curves
# =============================================================================


def test_probe3_artin_schreier_point_counting_identity() -> None:
    """Verify exact Hilbert Theorem 90 identity W_h(b) == #C_b(GF(2^n)) - 2^n and
    Hasse-Weil bound |#C_b - (2^n + 1)| <= 2 * g * 2^{n/2} for all nonzero b in GF(2^n)*
    at n = 5, 6, 7 with growing genus g = floor(n/2).
    """
    for n, coeffs in ((5, (17, 21)), (6, (33, 22, 13)), (7, (104, 113, 62))):
        poly = PRIM_POLYS[n]
        N = 1 << n
        g = len(coeffs)
        tr = gf2n_trace_table(n, poly)
        inv = [0] + [gf2n_pow(z, N - 2, n, poly) for z in range(1, N)]
        L_vals = [0] * N
        for z in range(1, N):
            iz = inv[z]
            iz2 = gf2n_mul(iz, iz, n, poly)
            cur = iz
            acc = 0
            for aj in coeffs:
                acc ^= gf2n_mul(aj, cur, n, poly)
                cur = gf2n_mul(cur, iz2, n, poly)
            L_vals[z] = acc
        h_bits = [int(tr[L_vals[z]]) for z in range(N)]
        for b in range(1, N):
            wf = sum((-1 if (h_bits[z] ^ int(tr[gf2n_mul(b, z, n, poly)])) else 1) for z in range(N))
            pts = artin_schreier_point_count_char2(coeffs, b, n, poly, tr=tr)
            assert wf == pts - N, f"n={n}, b={b}: wf={wf} vs pts-N={pts - N}"
            assert abs(pts - (N + 1)) <= 2 * g * math.sqrt(N) + 1e-9


def test_probe3_growing_genus_ai_and_gaussian_forrelation() -> None:
    """Verify across n = 5, 6, 7, 8, 9, 10, 11, 12:
    1. Bare Kloosterman suffers Feng-Liao-Yang O(sqrt(n)) drops at n = 9 (4 < 5),
       n = 11 (5 < 6), and n = 12 (5 < 6).
    2. Growing-genus Laurent Artin-Schreier (g = k = floor(n/2), Theta(n^2) key entropy)
       achieves EXACT optimal linear AI(h_n) == ceil(n/2) for EVERY n in 5..12.
    3. Forrelation Phi_{f, sgn(f_hat)} stays cleanly above 2/3 (~0.798 = sqrt(2/pi)
       USp(2g) Katz-Sarnak Gaussian limit), while shifted NO instances stay near 0.
    """
    profiles = run_growing_genus_sweep(ns=(5, 6, 7, 8, 9, 10, 11, 12), seed=1000)
    by_n = {p.n: p for p in profiles}
    gauss_limit = math.sqrt(2.0 / math.pi)

    # Confirm bare Kloosterman's exact Feng-Liao-Yang drops at n = 9, 11, 12
    assert by_n[9].kloosterman_ai == 4 and by_n[9].kloosterman_annihilator_nullity == 3
    assert by_n[11].kloosterman_ai == 5 and by_n[11].kloosterman_annihilator_nullity == 33
    assert by_n[12].kloosterman_ai == 5 and by_n[12].kloosterman_annihilator_nullity == 7

    for p in profiles:
        assert p.genus == p.n // 2
        assert p.key_entropy_bits == p.genus * p.n
        assert p.as_ai == p.optimal_ai, f"n={p.n}: AS AI={p.as_ai} < opt={p.optimal_ai}"
        assert p.as_annihilator_nullity == 0
        assert p.as_forrelation_yes > 0.77, f"n={p.n}: Phi={p.as_forrelation_yes}"
        assert abs(p.as_forrelation_shifted_no) < 0.25
        assert p.as_max_hasse_weil_ratio <= 1.0 + 1e-9
        if p.n >= 8:
            assert abs(p.as_forrelation_yes - gauss_limit) < 0.015
        if p.n >= 10:
            assert abs(p.as_forrelation_shifted_no) < 0.08
        if p.n in (6, 7, 8):
            assert p.as_flat_2planes == 0


# =============================================================================
# Probe 4 Tests: Jarzynski Forward-Only Blowup vs. Crooks Bidirectional Acceptance
# =============================================================================


def test_probe4_crooks_fluctuation_and_fingoI_duality() -> None:
    """Verify exact Jarzynski equality E_F[e^{-beta W}] == 1, exact Crooks microreversibility
    P_R(-W) / P_F(W) == e^{-beta W}, and direct FinGoI Weingarten echo duality (O(1/d) vs 1.0).
    """
    rng = np.random.default_rng(777)
    d = 8
    A = haar_orthogonal(d, rng)
    B = np.kron(np.eye(d // 2), np.array([[0.0, 1.0], [1.0, 0.0]]))

    # Exact FinGoI Choi-Jamiolkowski forward-only echo == (1/d) * (A^T B A)
    E_true = A.T @ B @ A
    E_cj = eval_cj_forward_echo(A, B)
    assert np.allclose(E_cj, E_true / d, atol=1e-12)
    cj_fid = float(np.trace(E_true.T @ E_cj) / d)
    assert abs(cj_fid - 1.0 / d) < 1e-12
    assert cj_fid <= weingarten_echo_upper_bound(d)

    # Exact FinGoI bidirectional A (+) A^T echo achieves fidelity 1.0 identically (dyadic check d=4)
    B_dy = DyadicMat.eye(2).kron(DyadicMat.pauli_x())
    U_echo = build_reflective_echo_conduct(B_dy)
    A_dy = DyadicMat.hadamard().kron(DyadicMat.hadamard()) @ DyadicMat.cnot()
    E_bi = exec_goi_dyadic(U_echo, A_dy.direct_sum(A_dy.T))
    assert E_bi == (A_dy.T @ B_dy @ A_dy)

    # Exact Jarzynski equality & Crooks fluctuation theorem on sudden quench
    Z0 = 2.0 - 1.0 / d
    beta_delta = math.log(d)
    E0 = np.array([0.0] + [beta_delta] * (d - 1))
    p0 = np.exp(-E0) / Z0
    T_fi = (B.T @ A) ** 2  # Forward transition matrix P_F(f | i)
    T_if = (A.T @ B) ** 2  # Reverse transition matrix P_R(i | f) == T_fi.T
    assert np.allclose(T_if, T_fi.T, atol=1e-14)

    P_F = T_fi * p0[None, :]  # Joint forward probability P_F(f, i)
    P_R = T_if * p0[None, :]  # Joint reverse probability P_R(i, f)
    W_fi = E0[:, None] - E0[None, :]  # Work W(i -> f) = E_1(f) - E_0(i)
    # Jarzynski equality: sum_{i,f} P_F(f, i) exp(-W(i -> f)) == 1
    jarz_mean = float(np.sum(P_F * np.exp(-W_fi)))
    assert abs(jarz_mean - 1.0) < 1e-13
    # Crooks fluctuation theorem: P_R(i, f) == P_F(f, i) exp(-W(i -> f)) entrywise!
    assert np.allclose(P_R.T, P_F * np.exp(-W_fi), atol=1e-13)
    # Renyi-2 chi^2-divergence identity: chi^2(P_R || P_F) == Var_F(e^{-W})
    chi2 = float(np.sum((P_R.T ** 2) / np.maximum(P_F, 1e-300)) - 1.0)
    var_j = float(np.sum(P_F * np.exp(-2.0 * W_fi)) - 1.0)
    assert abs(chi2 - var_j) < 1e-11


def test_probe4_jarzynski_vs_crooks_scaling() -> None:
    """Verify exact analytical + empirical + Monte Carlo Theta(d) Jarzynski variance blowup
    vs. O(1) Crooks / Bennett Acceptance Ratio variance across d = 4, 8, 16, 32, 64.
    """
    pts = run_jarzynski_crooks_scaling(
        dims=(4, 8, 16, 32, 64),
        num_oracles=120,
        mc_queries_per_trial=400,
        mc_replicates=80,
        seed=2026,
    )
    for pt in pts:
        # Exact analytical closed forms
        assert abs(pt.jarzynski_var_exact - jarzynski_quench_variance_exact(pt.d)) < 1e-12
        assert abs(pt.crooks_bar_var_exact - crooks_bar_variance_exact(pt.d)) < 1e-12
        fh, ch, ct = echo_forward_vs_crooks_variance_exact(pt.d)
        assert abs(pt.echo_fwd_house_exact - fh) < 1e-12

        # Empirical Haar conditional averages match analytical formulas closely
        assert abs(pt.jarzynski_var_cond_emp - pt.jarzynski_var_exact) / pt.jarzynski_var_exact < 0.08
        assert abs(pt.crooks_bar_var_cond_emp - pt.crooks_bar_var_exact) / pt.crooks_bar_var_exact < 0.05
        assert abs(pt.echo_fwd_house_emp - pt.echo_fwd_house_exact) / max(pt.echo_fwd_house_exact, 1.0) < 0.12
        assert pt.echo_crooks_house_emp <= 1.0
        assert pt.echo_crooks_traceless_emp <= 1.0

        # Crooks BAR remains O(1) (< 4.0 analytically, < 5.5 in finite-sample MC) at all d
        assert pt.crooks_bar_var_exact < 4.0
        assert pt.crooks_bar_var_mc_emp < 6.0

    # Verify linear Theta(d) power-law scaling of Jarzynski variance vs O(1) Crooks
    ds = np.array([pt.d for pt in pts], dtype=np.float64)
    j_cond = np.array([pt.jarzynski_var_cond_emp for pt in pts], dtype=np.float64)
    j_mc = np.array([pt.jarzynski_var_mc_emp for pt in pts], dtype=np.float64)
    slope_cond = float(np.polyfit(np.log(ds), np.log(j_cond), 1)[0])
    slope_mc = float(np.polyfit(np.log(ds), np.log(j_mc), 1)[0])
    assert 1.00 < slope_cond < 1.25  # d/2 - 3/4 has local log-slope slightly > 1 approaching 1.0
    assert 0.80 < slope_mc < 1.40
    # At d = 64: Jarzynski variance is > 7x larger than Crooks BAR and > 50x larger for Householder echo
    pt64 = pts[-1]
    assert pt64.jarzynski_var_cond_emp > 28.0 and pt64.crooks_bar_var_cond_emp < 4.0
    assert pt64.jarzynski_var_mc_emp > 18.0 and pt64.crooks_bar_var_mc_emp < 5.5
    assert pt64.echo_fwd_house_emp > 50.0 and pt64.echo_crooks_house_emp < 0.1


if __name__ == "__main__":
    t0 = time.time()
    test_probe1_symplectic_fwht_and_lagrangians()
    test_probe1_global_clifford_spoofs_and_recovery()
    t1 = time.time()
    print(f"[PASS] Probe 1 (Global-Clifford Omega_MASA & Symplectic Recovery) in {t1 - t0:.2f}s")

    test_probe2_exact_dyadic_cooperon_algebra()
    test_probe2_regime_separation_and_coe_to_cue_crossover()
    t2 = time.time()
    print(f"[PASS] Probe 2 (Real Z[1/sqrt(2)] Synthetic-Flux Cooperon & COE->CUE) in {t2 - t1:.2f}s")

    test_probe3_artin_schreier_point_counting_identity()
    test_probe3_growing_genus_ai_and_gaussian_forrelation()
    t3 = time.time()
    print(f"[PASS] Probe 3 (Growing-Genus Laurent Artin-Schreier Curves n=5..12) in {t3 - t2:.2f}s")

    test_probe4_crooks_fluctuation_and_fingoI_duality()
    test_probe4_jarzynski_vs_crooks_scaling()
    t4 = time.time()
    print(f"[PASS] Probe 4 (Jarzynski vs. Crooks/BAR Scaling d=4..64) in {t4 - t3:.2f}s")
    print(f"ALL TWO-MASA & JARZYNSKI TESTS PASSED in {t4 - t0:.2f}s!")
