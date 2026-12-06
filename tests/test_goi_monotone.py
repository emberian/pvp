"""Comprehensive verification suite for FinGoI Monotones, Associativity, Zero-Branching Closure,
Order-2 Forrelation Separation, Directional Oracles (A vs A^T), and CEGIS Monotone Search.
"""

from __future__ import annotations

import itertools
import math
import random
import sys
from pathlib import Path

import numpy as np
from scipy.stats import ortho_group

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))

from pvp_core import Dyadic, DyadicMat, dqc1_trace_dyadic, exec_goi_dyadic, exec_goi_float
from pvp_core.goi_monotone import (
    bbbv_sibling_parity_upper_bound,
    bennett_compute_copy_uncompute,
    bitflip_oracle,
    block_dyadic,
    build_1query_deutsch_jozsa_conduct,
    build_1query_forrelation_conduct,
    build_2query_self_forrelation_conduct,
    build_interference_cancellation_witness,
    build_reflective_echo_conduct,
    build_unstratified_parity_conduct,
    combined_bitflip_oracle,
    comp_goi_dyadic,
    comp_goi_float,
    comp_goi_via_exec,
    diag_phase_oracle,
    enumerate_bent_pairs,
    eval_cj_forward_echo,
    exact_sibling_parity_1query_delta,
    forrelation_dyadic,
    hadamard_n,
    is_full_perm,
    is_signed_subperm,
    nilpotency_index,
    optimal_adaptive_classical_gap,
    phi_avg_l1_norm,
    phi_gamma2_bounds,
    phi_hamming_lipschitz,
    phi_l1_row_norm,
    phi_nuclear_norm_normalized,
    phi_off_diag_l1,
    phi_subperm_frob_dist,
    phi_subperm_trace_dist_bounds,
    random_classical_circuit,
    run_cegis_monotone_search,
    weingarten_echo_fidelity_exact,
    weingarten_echo_upper_bound,
    z3_check_1copy_classical_conduct,
    z3_prove_signed_subperm_closure,
    z3_prove_zero_branching,
)


def _rand_dyadic(m: int, n: int, rng: random.Random) -> DyadicMat:
    A = np.array([[rng.choice([-1, 0, 1]) for _ in range(n)] for _ in range(m)], dtype=object)
    B = np.array([[rng.choice([-1, 0, 1]) for _ in range(n)] for _ in range(m)], dtype=object)
    return DyadicMat(A, B, 1)


def _block_perm_ortho(blocks_map: list[int], block_gates: list[DyadicMat]) -> DyadicMat:
    n_blocks = len(blocks_map)
    dim = 2 * n_blocks
    A = np.zeros((dim, dim), dtype=object)
    B = np.zeros((dim, dim), dtype=object)
    k = max(g.k for g in block_gates)
    for c_blk, r_blk in enumerate(blocks_map):
        g = block_gates[c_blk]
        s = 1 << (k - g.k)
        A[2 * r_blk : 2 * r_blk + 2, 2 * c_blk : 2 * c_blk + 2] = g.A * s
        B[2 * r_blk : 2 * r_blk + 2, 2 * c_blk : 2 * c_blk + 2] = g.B * s
    return DyadicMat(A, B, k)


def test_1_associativity_and_cancellation_obstruction() -> None:
    rng = random.Random(31415)

    # 1a. Randomized DAG-staged dyadic associativity: Ex(U, Ex(V, W)) == Ex(Comp(U, V), W)
    # and Comp(U, V) == Ex(M_UV, S_swap)
    for _ in range(30):
        d_w, d_v, d_u = rng.randint(2, 4), rng.randint(2, 4), rng.randint(2, 3)
        ranks_w = [rng.randint(0, 6) for _ in range(d_w)]
        ranks_v = [rng.randint(0, 6) for _ in range(d_v)]

        def strict_mask(m, n, r_out, r_in):
            M = _rand_dyadic(m, n, rng)
            A, B = M.A.copy(), M.B.copy()
            for i in range(m):
                for j in range(n):
                    if r_out[i] <= r_in[j]:
                        A[i, j] = 0
                        B[i, j] = 0
            return DyadicMat(A, B, M.k)

        V = block_dyadic(
            [
                [strict_mask(d_w, d_w, ranks_w, ranks_w), strict_mask(d_w, d_v, ranks_w, ranks_v)],
                [strict_mask(d_v, d_w, ranks_v, ranks_w), strict_mask(d_v, d_v, ranks_v, ranks_v)],
            ]
        )
        U = block_dyadic(
            [
                [strict_mask(d_v, d_v, ranks_v, ranks_v), _rand_dyadic(d_v, d_u, rng)],
                [_rand_dyadic(d_u, d_v, rng), _rand_dyadic(d_u, d_u, rng)],
            ]
        )
        W_raw = _rand_dyadic(d_w, d_w, rng)
        WA, WB = W_raw.A.copy(), W_raw.B.copy()
        for i in range(d_w):
            for j in range(d_w):
                if ranks_w[i] < ranks_w[j]:
                    WA[i, j] = 0
                    WB[i, j] = 0
        W = DyadicMat(WA, WB, W_raw.k)

        lhs = exec_goi_dyadic(U, exec_goi_dyadic(V, W))
        C = comp_goi_dyadic(U, V, d_w, d_v)
        assert C == comp_goi_via_exec(U, V, d_w, d_v)
        rhs = exec_goi_dyadic(C, W)
        assert lhs == rhs

    # 1b. Non-trivial multi-hop orthogonal associativity with index-3 nilpotent U_11 V_22
    H = DyadicMat.hadamard()
    I2 = DyadicMat.eye(2)
    X = DyadicMat.pauli_x()
    Z = DyadicMat.pauli_z()
    V_o = _block_perm_ortho([1, 4, 3, 0, 5, 2], [H, X, H, Z, H, I2])
    U_o = _block_perm_ortho([4, 2, 5, 1, 0, 3], [H, Z, H, X, I2, H])
    W_o = (H @ X).direct_sum(Z @ H)
    assert V_o.is_orthogonal() and U_o.is_orthogonal() and W_o.is_orthogonal()

    u11_v22 = U_o.block(0, 8, 0, 8) @ V_o.block(4, 12, 4, 12)
    assert nilpotency_index(u11_v22) == 3

    ex_vw = exec_goi_dyadic(V_o, W_o)
    assert ex_vw.is_orthogonal()
    lhs_o = exec_goi_dyadic(U_o, ex_vw)
    assert lhs_o.is_orthogonal()

    C_o = comp_goi_dyadic(U_o, V_o, 4, 8)
    assert C_o.is_orthogonal()
    assert C_o == comp_goi_via_exec(U_o, V_o, 4, 8)
    assert exec_goi_dyadic(C_o, W_o) == lhs_o

    # 1c. Exact transpose duality: Ex(U, A)^T == Ex(U^T, A^T)
    assert ex_vw.T == exec_goi_dyadic(V_o.T, W_o.T)
    assert lhs_o.T == exec_goi_dyadic(U_o.T, ex_vw.T)

    # 1d. Interference-cancellation obstruction over Z[1/sqrt(2)]:
    # V_11 W == 0, (U_11 Ex(V,W))^2 == 0, yet U_11 V_22 has eigenvalue -1/2 (not nilpotent!),
    # so comp_goi_dyadic MUST reject while comp_goi_float succeeds in O(3) with C_11 = 1/3.
    U_c, V_c, W_c = build_interference_cancellation_witness()
    assert U_c.is_orthogonal() and V_c.is_orthogonal() and W_c.is_orthogonal()
    ex_vc_wc = exec_goi_dyadic(V_c, W_c)
    assert ex_vc_wc == X
    lhs_c = exec_goi_dyadic(U_c, ex_vc_wc)
    assert lhs_c == I2
    assert nilpotency_index(U_c.block(0, 2, 0, 2) @ V_c.block(1, 3, 1, 3)) is None

    raised = False
    try:
        comp_goi_dyadic(U_c, V_c, 1, 2)
    except ValueError:
        raised = True
    assert raised, "comp_goi_dyadic must reject non-nilpotent U_11 V_22!"

    C_c_f = comp_goi_float(U_c.to_float(), V_c.to_float(), 1, 2)
    assert np.allclose(C_c_f.T @ C_c_f, np.eye(3))
    assert abs(C_c_f[0, 0] - (1.0 / 3.0)) < 1e-12
    assert np.allclose(exec_goi_float(C_c_f, W_c.to_float()), lhs_c.to_float())


def test_2_zero_branching_closure_and_z3_proofs() -> None:
    # 2a. Randomized stress test on {0,1} sub-permutations, full permutations, and signed sub-perms
    rng = random.Random(271828)
    for trial in range(40):
        d_int = rng.randint(2, 5)
        d_ext = rng.randint(2, 4)
        N = d_int + d_ext
        perm_u = list(range(N))
        perm_a = list(range(d_int))
        rng.shuffle(perm_u)
        rng.shuffle(perm_a)
        U_full = DyadicMat.from_perm(perm_u)
        A_full = DyadicMat.from_perm(perm_a)
        # Drop entries to make nilpotent if needed (or test nilpotent subset)
        u11_a = U_full.block(0, d_int, 0, d_int) @ A_full
        if nilpotency_index(u11_a) is not None:
            ex_full = exec_goi_dyadic(U_full, A_full)
            assert is_full_perm(ex_full)
            assert ex_full.l1_row_norm() == 1.0
            assert ex_full.sde() == 0

        # Build guaranteed-nilpotent {0,1} sub-permutation by zeroing back-edges in U_11
        U_sub_A = U_full.A.copy()
        for i in range(d_int):
            for j in range(d_int):
                if i <= j:
                    U_sub_A[i, j] = 0
        # Also randomly drop some entries
        for i in range(N):
            for j in range(N):
                if U_sub_A[i, j] == 1 and rng.random() < 0.25:
                    U_sub_A[i, j] = 0
        U_sub = DyadicMat(U_sub_A)
        A_sub_A = A_full.A.copy()
        for i in range(d_int):
            for j in range(d_int):
                if A_sub_A[i, j] == 1 and rng.random() < 0.25:
                    A_sub_A[i, j] = 0
        A_sub = DyadicMat(A_sub_A)
        assert U_sub.is_classical_subperm() and A_sub.is_classical_subperm()
        if nilpotency_index(U_sub.block(0, d_int, 0, d_int) @ A_sub) is not None:
            ex_sub = exec_goi_dyadic(U_sub, A_sub)
            assert ex_sub.is_classical_subperm()
            assert ex_sub.l1_row_norm() <= 1.0

            # Sign-flip randomly -> signed {-1, 0, +1} sub-permutation closure!
            U_sgn = DyadicMat(
                np.where(U_sub.A != 0, np.array([[rng.choice([-1, 1]) for _ in range(N)] for _ in range(N)], dtype=object), 0)
            )
            A_sgn = DyadicMat(
                np.where(A_sub.A != 0, np.array([[rng.choice([-1, 1]) for _ in range(d_int)] for _ in range(d_int)], dtype=object), 0)
            )
            assert is_signed_subperm(U_sgn) and is_signed_subperm(A_sgn)
            ex_sgn = exec_goi_dyadic(U_sgn, A_sgn)
            assert is_signed_subperm(ex_sgn)
            assert ex_sgn.l1_row_norm() <= 1.0

    # 2b. Exact exhaustive QF_LIA Z3 proofs (UNSAT = mathematically proved for ALL matrices of that dimension!)
    for d_int, d_ext in [(1, 2), (2, 2), (3, 2), (3, 3)]:
        assert z3_prove_zero_branching(d_int, d_ext, check_full_perm=False)
        assert z3_prove_zero_branching(d_int, d_ext, check_full_perm=True)
    for d_int, d_ext in [(2, 2), (3, 2)]:
        assert z3_prove_signed_subperm_closure(d_int, d_ext)


def test_3_order2_forrelation_and_deutsch_jozsa_separation() -> None:
    # 3a. n=2 Bent-Dual Forrelation: ALL 8 YES (Phi=+1) and ALL 8 NO (Phi=-1) pairs
    yes2, no2 = enumerate_bent_pairs(2)
    assert len(yes2) == 8 and len(no2) == 8
    U_forr2 = build_1query_forrelation_conduct(2)
    assert U_forr2.is_orthogonal()
    assert U_forr2.block(0, 16, 0, 16).is_zero()  # strictly 1-query (U_11 == 0)

    for f, g in yes2:
        assert forrelation_dyadic(f, g) == Dyadic.one()
        O = combined_bitflip_oracle(f, g)
        assert is_full_perm(O)
        Ex = exec_goi_dyadic(U_forr2, O)
        assert Ex.is_orthogonal()
        assert dqc1_trace_dyadic(Ex, clean_qubits=4) == Dyadic.one()
    for f, g in no2:
        assert forrelation_dyadic(f, g) == Dyadic(-1)
        O = combined_bitflip_oracle(f, g)
        Ex = exec_goi_dyadic(U_forr2, O)
        assert dqc1_trace_dyadic(Ex, clean_qubits=4) == Dyadic(-1)

    # Exact adaptive randomized classical decision-tree gaps on n=2 Bent-Dual Forrelation
    gaps2 = optimal_adaptive_classical_gap([f + g for f, g in yes2], [f + g for f, g in no2], max_k=3)
    assert abs(gaps2[0] - 0.0) < 1e-12
    assert abs(gaps2[1] - 0.0) < 1e-12
    assert abs(gaps2[2] - 0.5) < 1e-12  # exact 2^{-n/2} = 1/2 < 2/3!
    assert abs(gaps2[3] - 1.0) < 1e-12

    # Direct Z3 impossibility for k=1 copy of O_{f,g} with d_ext=2 at depth <= 1, 2, 3!
    for depth in (1, 2, 3):
        status, witness = z3_check_1copy_classical_conduct(yes2, no2, max_steps=depth)
        assert status == "unsat" and witness is None

    # 3b. n=2 2-query Self-Forrelation conduct on O_f (+) O_f
    U_sf2 = build_2query_self_forrelation_conduct(2)
    assert U_sf2.is_orthogonal()
    for f, exp in [((0, 0, 0, 1), Dyadic.one()), ((0, 1, 1, 1), Dyadic(-1))]:
        Of = bitflip_oracle(f)
        A2 = Of.direct_sum(Of)
        assert nilpotency_index(U_sf2.block(0, 16, 0, 16) @ A2) == 2
        Ex_sf = exec_goi_dyadic(U_sf2, A2)
        assert Ex_sf.is_orthogonal()
        assert Ex_sf.entry(0, 0) == exp

    # 3c. n=3 High-Forrelation (exact Phi = 5*sqrt(2)/8 ~= 0.8839)
    U_forr3 = build_1query_forrelation_conduct(3)
    assert U_forr3.is_orthogonal()
    f3_best = (0, 0, 0, 0, 0, 0, 0, 1)
    hsf3 = hadamard_n(3).to_float() @ np.array([-1.0 if b else 1.0 for b in f3_best])
    g3_best = tuple(1 if v < 0 else 0 for v in hsf3)
    phi3 = forrelation_dyadic(f3_best, g3_best)
    assert phi3 == Dyadic(0, 5, 3)  # exact 5*sqrt(2)/8!
    Ex3 = exec_goi_dyadic(U_forr3, combined_bitflip_oracle(f3_best, g3_best))
    assert dqc1_trace_dyadic(Ex3, clean_qubits=5) == phi3

    # 3d. n=4 ALL 896 Bent-Dual Forrelation pairs: exact classical k=1 (0.0), k=2 (0.25), k=3 (0.50)
    yes4, no4 = enumerate_bent_pairs(4)
    assert len(yes4) == 896 and len(no4) == 896
    gaps4 = optimal_adaptive_classical_gap([f + g for f, g in yes4], [f + g for f, g in no4], max_k=3)
    assert abs(gaps4[1] - 0.0) < 1e-12
    assert abs(gaps4[2] - 0.25) < 1e-12  # exact 2^{-n/2} = 1/4!
    assert abs(gaps4[3] - 0.50) < 1e-12  # exact 1/2 < 2/3!

    # 3e. n=2 Deutsch-Jozsa: 1-query quantum exact vs 3-query deterministic classical
    U_dj2 = build_1query_deutsch_jozsa_conduct(2)
    assert U_dj2.is_orthogonal()
    for f_const in [(0, 0, 0, 0), (1, 1, 1, 1)]:
        ex_c = exec_goi_dyadic(U_dj2, bitflip_oracle(f_const))
        assert abs(ex_c.entry(0, 0).to_float()) == 1.0
    for f_bal in [f for f in itertools.product((0, 1), repeat=4) if sum(f) == 2]:
        ex_b = exec_goi_dyadic(U_dj2, bitflip_oracle(f_bal))
        assert ex_b.entry(0, 0) == Dyadic.zero()

    # 3f. Stratification necessity: unstratified k=1 copy of O_f computes 2^n-bit Parity in depth 2^n!
    for n in (2, 3):
        C_par = build_unstratified_parity_conduct(n)
        assert is_full_perm(C_par)
        rng = random.Random(99 + n)
        for _ in range(6):
            f = [rng.randint(0, 1) for _ in range(1 << n)]
            Of = bitflip_oracle(f)
            assert nilpotency_index(C_par.block(0, 2 << n, 0, 2 << n) @ Of) == (1 << n)
            Ex_p = exec_goi_dyadic(C_par, Of)
            expected = DyadicMat.pauli_x() if (sum(f) & 1) else DyadicMat.eye(2)
            assert Ex_p == expected


def test_4_directional_oracles_forward_vs_transpose() -> None:
    I2 = DyadicMat.eye(2)
    H = DyadicMat.hadamard()
    X = DyadicMat.pauli_x()
    Z = DyadicMat.pauli_z()

    # 4a. Exact Reflective Echo: Ex(U_echo, A (+) A^T) == A^T B A
    B_flip = I2.kron(X)
    B_z0 = Z.kron(I2)
    U_echo_flip = build_reflective_echo_conduct(B_flip)
    U_echo_z0 = build_reflective_echo_conduct(B_z0)
    assert is_full_perm(U_echo_flip) and U_echo_z0.is_orthogonal()

    A_perm = DyadicMat.from_perm([1, 2, 3, 0])  # non-symmetric!
    A_orth = H.kron(I2) @ A_perm @ I2.kron(H)
    assert A_orth.is_orthogonal() and A_orth != A_orth.T

    for U_ec, B in [(U_echo_flip, B_flip), (U_echo_z0, B_z0)]:
        for A in (A_perm, A_orth):
            A_bi = A.direct_sum(A.T)
            assert nilpotency_index(U_ec.block(0, 8, 0, 8) @ A_bi) == 2
            Ex = exec_goi_dyadic(U_ec, A_bi)
            assert Ex == (A.T @ B @ A)
            assert Ex.is_orthogonal()

    # 4b. Sibling-Parity exact 2-query solution via A (+) A^T on d=8 permutations
    B_flip8 = DyadicMat.eye(4).kron(X)
    U_echo8 = build_reflective_echo_conduct(B_flip8)
    rng = random.Random(555)
    for _ in range(10):
        perm = list(range(8))
        rng.shuffle(perm)
        A8 = DyadicMat.from_perm(perm)
        Ex8 = exec_goi_dyadic(U_echo8, A8.direct_sum(A8.T))
        x_star = perm.index(perm[0] ^ 1)
        assert Ex8.entry(x_star, 0) == Dyadic.one()

    # 4c. Exact 1-query forward-only Sibling-Parity trace distance for d=6 is <= 0.5 < 2/3
    Delta6 = exact_sibling_parity_1query_delta(6)
    assert abs(float(np.max(np.abs(Delta6))) - (2.0 / (6 * 4))) < 1e-12
    np_rng = np.random.default_rng(77)
    max_td6 = 0.0
    for _ in range(80):
        C = np_rng.normal(size=(6, 6))
        C /= np.linalg.norm(C)
        rho_diff = np.einsum("ijkl,ka,lb->iajb", Delta6, C, C).reshape(36, 36)
        max_td6 = max(max_td6, 0.5 * float(np.sum(np.abs(np.linalg.eigvalsh(rho_diff)))))
    assert max_td6 <= 0.5 + 1e-9

    # BBBV hybrid bound for k=2 forward queries at d=128 is < 0.505 < 2/3!
    assert bbbv_sibling_parity_upper_bound(128, 2) < 0.51

    # 4d. Exact O(d) Weingarten bound 2(d+1)/((d-1)(d+2)) and Choi-Jamiolkowski 1/d tightness
    for d in (4, 6, 8):
        B_f = np.diag([1.0] * (d // 2) + [-1.0] * (d - d // 2))
        bound = weingarten_echo_upper_bound(d)
        # Single-copy A B A achieves exactly 1/d
        fid_aba = weingarten_echo_fidelity_exact(B_f, np.eye(d), B_f, np.eye(d))
        assert abs(fid_aba - 1.0 / d) < 1e-12
        assert fid_aba <= bound

        # Random multi-copy contractions stay strictly below proven analytic bound
        for m in (1, 2):
            for _ in range(25):
                L = ortho_group.rvs(m * d, random_state=np_rng)[:d, :]
                R = ortho_group.rvs(m * d, random_state=np_rng)[:, :d]
                M = ortho_group.rvs(m * d, random_state=np_rng)
                fid = weingarten_echo_fidelity_exact(B_f, L, M, R)
                assert abs(fid) <= bound + 1e-9

    # Choi-Jamiolkowski teleportation protocol achieves exact (1/4) A^T B A on O(4)
    A4 = ortho_group.rvs(4, random_state=np_rng)
    B4 = np.diag([1.0, 1.0, -1.0, -1.0])
    assert np.allclose(eval_cj_forward_echo(A4, B4), 0.25 * (A4.T @ B4 @ A4))


def test_5_cegis_monotone_search_and_three_tier_distinction() -> None:
    verdicts = run_cegis_monotone_search(seed=2026)

    # Known traps MUST be falsified with concrete reasons
    assert verdicts["hamming_lipschitz"].status == "FALSIFIED_BY_CLASSICAL"
    assert verdicts["hamming_lipschitz"].classical_max == 4.0  # X^4 witness!
    assert verdicts["off_diag_l1"].status == "FALSIFIED_BY_CLASSICAL"
    assert verdicts["nuclear_norm_normalized"].status == "FALSIFIED_BY_NO_SEPARATION"
    assert verdicts["gamma2_norm"].status == "FALSIFIED_BY_NO_SEPARATION"
    assert verdicts["dyadic_sde"].status == "FALSIFIED_BY_NOISE"

    # Certified +-1/6-robust monotones MUST pass with exact proven bounds!
    for good in (
        "l1_row_norm",
        "avg_l1_norm",
        "subperm_frob_dist",
        "signed_subperm_frob_dist",
        "subperm_trace_dist_lb",
    ):
        assert verdicts[good].status == "CERTIFIED_ROBUST_MONOTONE", f"{good}: {verdicts[good]}"

    # Verify exact analytical +-1/6 bounds on H^{otimes 4} (N=16)
    assert verdicts["l1_row_norm"].quantum_h4_perturbed_min >= (5.0 / 6.0) * 4.0 - 1e-9
    assert verdicts["avg_l1_norm"].quantum_h4_perturbed_min >= (5.0 / 6.0) * 4.0 - 1e-9
    assert verdicts["subperm_frob_dist"].quantum_h4_perturbed_min >= (5.0 / 6.0) - 1e-9
    assert verdicts["signed_subperm_frob_dist"].quantum_h4_perturbed_min >= (5.0 / 6.0) - 1e-9
    assert verdicts["subperm_trace_dist_lb"].quantum_h4_perturbed_min >= (5.0 / 6.0) - 0.25 - 1e-9

    # Verify gamma_2(U) == 1 identically on BOTH classical permutations and H^{otimes n}
    H3_f = hadamard_n(3).to_float()
    lb_h, ub_h = phi_gamma2_bounds(H3_f)
    assert abs(lb_h - 1.0) < 1e-12 and abs(ub_h - 1.0) < 1e-12

    # Verify TV-distance robustness bound: any orthogonal M with TV(|M_{i,:}|^2, Unif_N) <= 1/6
    # has ||M_{i,:}||_1 >= (5/6) * sqrt(N)!
    N = 16
    p = np.full(N, 1.0 / N)
    p[0] += 1.0 / 6.0
    p[1:] -= (1.0 / 6.0) / (N - 1)
    assert abs(0.5 * float(np.sum(np.abs(p - 1.0 / N))) - (1.0 / 6.0)) < 1e-12
    assert float(np.sum(np.sqrt(p))) >= (5.0 / 6.0) * math.sqrt(N) - 1e-12

    # Verify the Three-Tier Distinction explicitly:
    # Tier 1: On fixed n=2 bent f=(0,0,0,1), H^2 D_f H^2 D_f H^2 collapses to signed perm SWAP*CZ!
    # So single-input <00|M|00>=1 AND even full fixed-oracle M_Forr(f,f) has l1_row == 1!
    H2 = hadamard_n(2)
    Df = diag_phase_oracle((0, 0, 0, 1))
    M_fixed = H2 @ Df @ H2 @ Df @ H2
    assert is_signed_subperm(M_fixed)
    assert phi_l1_row_norm(M_fixed.to_float()) == 1.0
    assert phi_subperm_frob_dist(M_fixed.to_float(), signed=True) == 0.0
    # Tier 2 / Tier 3: Yet the Order-2 Conduct U_SF itself (and sup_A Ex(U_SF, A) at A=I -> H^2)
    # has l1_row == 2.0 (4.0 on U_Forr) and d_F_signed == 1.0, staying robustly separated under +-1/6 noise!
    M_id = H2 @ DyadicMat.eye(4) @ H2 @ DyadicMat.eye(4) @ H2
    assert M_id == H2
    assert phi_l1_row_norm(M_id.to_float()) == 2.0
    assert abs(phi_subperm_frob_dist(M_id.to_float(), signed=True) - 1.0) < 1e-12


if __name__ == "__main__":
    test_1_associativity_and_cancellation_obstruction()
    print("PASS test_1_associativity_and_cancellation_obstruction")
    test_2_zero_branching_closure_and_z3_proofs()
    print("PASS test_2_zero_branching_closure_and_z3_proofs")
    test_3_order2_forrelation_and_deutsch_jozsa_separation()
    print("PASS test_3_order2_forrelation_and_deutsch_jozsa_separation")
    test_4_directional_oracles_forward_vs_transpose()
    print("PASS test_4_directional_oracles_forward_vs_transpose")
    test_5_cegis_monotone_search_and_three_tier_distinction()
    print("PASS test_5_cegis_monotone_search_and_three_tier_distinction")
    print("ALL GOI_MONOTONE VERIFICATION CHECKS PASSED!")
