"""Tests for Blue-Team Feng-Liao-Yang Annihilator Attack vs. Laurent Artin-Schreier Forrelation
and Basis-Free / Orbit-Invariant Psi_BQP_inv(U) + OTOC / Voiculescu Cumulants.
"""

from __future__ import annotations

import math
import sys
from pathlib import Path
import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))

from pvp_core.gf2 import PRIM_POLYS, fwht_inplace, gf2m_mul, gf2m_trace_table
from pvp_core.kloosterman_triple import (
    build_kloosterman_schoof_pair,
    build_pauli_group_matrices,
    count_flat_2planes_exhaustive,
)
from pvp_core.quantum_ops import kron_all, local_clifford_min_branching
from pvp_core.artin_schreier_otoc import (
    GAUSSIAN_FORRELATION_LIMIT,
    SATO_TATE_FORRELATION_LIMIT,
    analyze_laurent_forrelation,
    anf_degree,
    apply_gl_affine_transform,
    artin_schreier_curve_point_count,
    build_benchmark_zoo_4q,
    build_carlet_feng_tt,
    build_kloosterman_tt,
    build_laurent_artin_schreier_tt,
    build_spoofing_and_benchmark_zoo_3q,
    construct_feng_liao_yang_annihilator,
    eval_anf_from_masks,
    evaluate_invariant_triple_functional,
    evaluate_otoc_and_voiculescu,
    exact_algebraic_immunity,
    feng_liao_yang_bound,
    find_balanced_optimal_ai_laurent,
    laurent_key_entropy_bits,
    min_operator_entanglement,
    operator_schmidt_entropy,
    psi_bqp_4factor,
    psi_bqp_inv_entangled,
    qubit_perm_matrix,
    random_gl_n_matrix,
    usp_haar_trace_moments,
)


def test_bare_kloosterman_ai_and_feng_liao_yang_attack() -> None:
    """Verify bare Kloosterman h_Kloos(z) = Tr(z^{2^n-2}) follows exact Feng-Liao-Yang scaling
    AI(h_Kloos) == ceil(2*sqrt(n)) - 2 across n = 5..12, strictly dropping below ceil(n/2)
    at n = 9 (dim 3), n = 11 prime (dim 33), and n = 12 (dim 7), and verify explicit annihilators.
    """
    expected_ai = {5: 3, 6: 3, 7: 4, 8: 4, 9: 4, 10: 5, 11: 5, 12: 5}
    expected_subopt_dims = {9: (4, 3), 11: (5, 33), 12: (5, 7)}

    for n in range(5, 13):
        tt = build_kloosterman_tt(n)
        opt = (n + 1) // 2
        min_d = 0 if n <= 10 else opt - 2
        prof = exact_algebraic_immunity(tt, min_d=min_d, max_d=opt, extract_witness=(n <= 10))
        assert prof.is_balanced
        assert prof.algebraic_immunity == expected_ai[n], f"n={n}: got {prof.algebraic_immunity}"
        assert prof.algebraic_immunity == feng_liao_yang_bound(n)

        if n <= 10:
            # Verify extracted witness annihilator polynomial q explicitly!
            q_tt = eval_anf_from_masks(n, prof.witness_monomial_masks)
            assert np.any(q_tt), f"Witness polynomial vanished at n={n}"
            assert anf_degree(q_tt) == prof.algebraic_immunity
            target_tt = tt if prof.witness_target == "h" else (1 ^ tt)
            assert not np.any(q_tt & target_tt), f"Witness failed q*target==0 at n={n}"

        if n in expected_subopt_dims:
            drop_d, exp_dim = expected_subopt_dims[n]
            row = [r for r in prof.degree_table if r[0] == drop_d][0]
            assert row[2] == exp_dim and row[3] == exp_dim, f"n={n} d={drop_d}: {row}"
            assert prof.algebraic_immunity < opt

    # Explicitly verify analytic Feng-Liao-Yang annihilator construction at n = 9, 11, 12
    for n in (9, 11, 12):
        h_kloos = build_kloosterman_tt(n)
        q_fly, deg_fly, _exp_e = construct_feng_liao_yang_annihilator(n)
        assert np.any(q_fly)
        assert not np.any(q_fly & h_kloos)
        assert deg_fly == feng_liao_yang_bound(n) < (n + 1) // 2


def test_gl_n_affine_invariance_of_algebraic_immunity() -> None:
    """Verify exact GL(n, F_2) affine invariance of AI(h) and every annihilator dimension."""
    rng = np.random.default_rng(12345)
    cases = [
        ("Kloosterman n=7", 7, build_kloosterman_tt(7)),
        ("Kloosterman n=9", 9, build_kloosterman_tt(9)),
        ("Laurent g=3 n=7", 7, build_laurent_artin_schreier_tt(7, [1, 3], [11, 5])),
        ("Carlet-Feng n=7", 7, build_carlet_feng_tt(7)),
    ]
    for label, n, tt in cases:
        base_prof = exact_algebraic_immunity(tt, min_d=1, max_d=(n + 1) // 2, extract_witness=False)
        for _ in range(2):
            L = random_gl_n_matrix(n, rng)
            shift = int(rng.integers(1, 1 << n))
            tt_aff = apply_gl_affine_transform(tt, L, shift)
            aff_prof = exact_algebraic_immunity(tt_aff, min_d=1, max_d=(n + 1) // 2, extract_witness=False)
            assert aff_prof.algebraic_immunity == base_prof.algebraic_immunity, label
            assert aff_prof.degree_table == base_prof.degree_table, label


def test_artin_schreier_curve_point_count_identity() -> None:
    """Verify exact W_L(b) == #C_{L,b}(GF(2^n)) - 2^n and Hasse-Arf genus g across all b in GF(2^n)."""
    families = [
        ("g=2 neg", [1, 3], [0], 2),
        ("g=3 sym", [1, 3], [1, 5], 3),
        ("g=5 sym", [1, 3, 5], [1, 7, 11], 5),
    ]
    for n in (5, 6):
        poly = PRIM_POLYS[n]
        N = 1 << n
        tr = gf2m_trace_table(n, poly)
        for name, a_c, c_c, exp_g in families:
            tt = build_laurent_artin_schreier_tt(n, a_c, c_c)
            for b in range(N):
                wf = sum(
                    (-1 if (int(tt[z]) ^ int(tr[gf2m_mul(b, z, n, poly)])) else 1)
                    for z in range(N)
                )
                pts, genus = artin_schreier_curve_point_count(a_c, c_c, b, n, poly=poly, tr=tr)
                c_eff0 = (c_c[0] if c_c else 0) ^ b
                has_inf_pole = any(x != 0 for x in c_c[1:]) or (c_eff0 != 0)
                expected_pts = (N + wf) if has_inf_pole else (N + 1 + wf)
                assert pts == expected_pts, f"{name} n={n} b={b}: pts={pts} vs {expected_pts}"
                if has_inf_pole:
                    assert genus == exp_g


def test_laurent_artin_schreier_ai_restoration_and_katz_sarnak() -> None:
    """Verify balanced symmetric Laurent Artin-Schreier curves (k=2 g=3 and k=3 g=5):
    1. Restore exact optimal AI == ceil(n/2) across n = 5..12 (including n = 9, 11, 12!),
    2. Converge to Katz-Sarnak Gaussian Forrelation limit sqrt(2/pi) ~= 0.7979 > 2/3
       (distinct from Sato-Tate 8/(3*pi) ~= 0.8488) with 4th moment E[X^4] ~= 3.0,
    3. Shifted NO instances drop to O(2^{-n/2}),
    4. Exhaustively zero flat 2-planes at n = 6, 7, 8,
    5. Theta(k*n) bits of key entropy.
    """
    # Restoration of optimal AI across n = 5..12 for BOTH k=2 (g=3) and k=3 (g=5)
    for label, base_a, base_c in [
        ("g=3 sym (k=2)", [1, 3], [0, 5]),
        ("g=5 sym (k=3)", [1, 3, 5], [0, 7, 11]),
    ]:
        for n in (5, 6, 7, 8, 9, 10, 11, 12):
            opt = (n + 1) // 2
            c1, tt, prof = find_balanced_optimal_ai_laurent(n, base_a, base_c, max_candidates=24)
            assert prof.is_balanced, f"{label} n={n} not balanced"
            assert prof.algebraic_immunity == opt, f"{label} n={n}: AI={prof.algebraic_immunity} != {opt}"
            # Confirm zero annihilators at degree opt - 1
            row_below = [r for r in prof.degree_table if r[0] == opt - 1][0]
            assert row_below[2] == 0 and row_below[3] == 0

    # Katz-Sarnak Gaussian Forrelation limit & zero flat 2-planes across n = 6..12
    for label, a_c, c_c, genus in [
        ("g=2 neg (k=2)", [1, 3], [0], 2),
        ("g=3 sym (k=2)", [1, 3], [1, 5], 3),
        ("g=5 sym (k=3)", [1, 3, 5], [1, 7, 11], 5),
    ]:
        for n in (6, 7, 8):
            spec = analyze_laurent_forrelation(label, n, a_c, c_c, generic_genus=genus, check_flat_up_to=8)
            assert spec.flat_2plane_count == 0, f"{label} n={n} had {spec.flat_2plane_count} flat 2-planes"
            assert spec.forrelation_yes > 0.75

        spec12 = analyze_laurent_forrelation(label, 12, a_c, c_c, generic_genus=genus, check_flat_up_to=8)
        assert spec12.forrelation_yes > 2.0 / 3.0
        # Cleanly closer to Gaussian sqrt(2/pi) ~= 0.7979 than to Sato-Tate 8/(3*pi) ~= 0.8488!
        assert abs(spec12.forrelation_yes - GAUSSIAN_FORRELATION_LIMIT) < 0.015
        assert abs(spec12.forrelation_yes - SATO_TATE_FORRELATION_LIMIT) > 0.04
        assert abs(spec12.forrelation_shifted_no) < 0.05
        assert 2.85 < spec12.fourth_moment_m4 < 3.20

    # Verify Weyl USp(2g) separation between g=1 (Sato-Tate) and g>=2 (Katz-Sarnak -> Gaussian)
    e1, m4_1 = usp_haar_trace_moments(1)
    e2, m4_2 = usp_haar_trace_moments(2, n_samples=150_000, seed=1)
    e3, m4_3 = usp_haar_trace_moments(3, n_samples=150_000, seed=2)
    assert abs(e1 - SATO_TATE_FORRELATION_LIMIT) < 1e-9 and abs(m4_1 - 2.0) < 1e-9
    assert 0.785 < e2 < 0.796 and abs(m4_2 - 3.0) < 0.05
    assert abs(e3 - GAUSSIAN_FORRELATION_LIMIT) < 0.01 and abs(m4_3 - 3.0) < 0.05

    # Key entropy Theta(k*n) vs bare Kloosterman O(n)
    assert laurent_key_entropy_bits(64, 1, 0) == 0.0
    assert laurent_key_entropy_bits(64, 2, 2) == 3 * 64 - 6.0  # 186 bits
    assert laurent_key_entropy_bits(64, 3, 3) == 5 * 64 - 6.0  # 314 bits


def test_carlet_feng_optimal_ai_and_walsh_spectrum() -> None:
    """Verify Carlet-Feng indicator achieves optimal AI == ceil(n/2) for n = 5..10,
    stays balanced, has zero flat 2-planes (n = 5..7), and Phi_{f, sgn(f_hat)} > 0.80 > 2/3.
    """
    for n in range(5, 11):
        tt = build_carlet_feng_tt(n)
        opt = (n + 1) // 2
        prof = exact_algebraic_immunity(tt, min_d=max(1, opt - 1), max_d=opt, extract_witness=False)
        assert prof.is_balanced
        assert prof.algebraic_immunity == opt
        f = np.where(tt == 1, -1.0, 1.0)
        w = fwht_inplace(f) / math.sqrt(1 << n)
        phi = float(np.mean(np.abs(w)))
        assert phi > 0.80 > 2.0 / 3.0
        if n <= 7:
            z2, _ = count_flat_2planes_exhaustive(tt)
            assert z2 == 0


def test_spoofing_counterexamples_and_psi_bqp_inv_3q() -> None:
    """Verify both spoofing counterexamples fool naive Psi_BQP and collapse to 0 under Psi_BQP_inv,
    all three classical P islands vanish (with each factor independently necessary),
    and 2D matchgate triangle / {Toffoli, H} / Haar remain strictly > 0.
    """
    zoo = dict(build_spoofing_and_benchmark_zoo_3q())
    profiles = {name: evaluate_invariant_triple_functional(name, U) for name, U in zoo.items()}

    # 1. Spoofing counterexample 1: X-basis and mixed local-Clifford Toffoli fool naive Psi_raw > 0.9,
    #    and collapse to exact branching_inv == 0.0, psi_inv == 0.0!
    for spoof_name in ("SPOOF 1: H3 @ Toffoli @ H3", "SPOOF 1b: Mixed-Cl1 Toffoli"):
        p = profiles[spoof_name]
        assert p.psi_raw > 0.9, f"{spoof_name} should fool naive Psi_BQP"
        assert p.branching_inv == 0.0
        assert p.psi_inv == 0.0

    # 2. Spoofing counterexample 2: Permuted 1D matchgate (0, 2, 1) fools naive Psi_raw > 0.9,
    #    and collapses to exact majorana_inv == 0.0, psi_inv == 0.0!
    p_pm = profiles["SPOOF 2: Perm Match (0,2,1)"]
    assert p_pm.psi_raw > 0.9
    assert p_pm.majorana_raw > 0.5
    assert p_pm.majorana_inv == 0.0
    assert p_pm.best_wire_perm in ((0, 2, 1), (1, 2, 0))  # reverse ordering is also 1D Gaussian!
    assert p_pm.majorana_w1_gaussian > 1.0 - 1e-11
    assert p_pm.majorana_w3_4fermion == 0.0
    assert p_pm.psi_inv == 0.0

    # 3. Deep entangling Clifford proves M_2 is independently needed (Br_inv > 0 AND Mj_inv > 0, ONLY M2 == 0!)
    p_cd = profiles["Clifford Deep CZ-H3-CZ"]
    assert p_cd.branching_inv > 0.3
    assert p_cd.majorana_inv > 0.5
    assert p_cd.magic_m2 == 0.0
    assert p_cd.psi_inv == 0.0

    # 4. All classical P islands vanish under Psi_inv
    for cname in (
        "Classical Toffoli+CNOT+X",
        "Clifford H3 + CNOT_02",
        "Clifford Deep CZ-H3-CZ",
        "1D Matchgate (0,1,2)",
    ):
        assert profiles[cname].psi_inv == 0.0

    # 5. Universal BQP & 2D Matchgate Triangle remain strictly positive!
    for qname in (
        "2D/Triangle Matchgate",
        "BQP: H3 Toff H3 Toff",
        "BQP: H3 Toff H3 CNOT Toff",
        "Haar Random U(8)",
    ):
        p = profiles[qname]
        assert p.branching_inv > 0.4, f"{qname} Br_inv={p.branching_inv}"
        assert p.magic_m2 > 1.5, f"{qname} M2={p.magic_m2}"
        assert p.majorana_inv > 0.5, f"{qname} Mj_inv={p.majorana_inv}"
        assert p.psi_inv > 0.9, f"{qname} Psi_inv={p.psi_inv}"

    # 6. Physical 4-fermion vs parity-breaking distinction:
    #    2D Matchgate Triangle preserves fermion parity (W_even == 0) and leaks into W_3 (4-fermion)!
    p_tri = profiles["2D/Triangle Matchgate"]
    assert p_tri.majorana_weven_parity_break == 0.0
    assert p_tri.majorana_w3_4fermion > 0.5
    #    Toffoli+H breaks fermion parity (W_even > 0)!
    assert profiles["BQP: H3 Toff H3 Toff"].majorana_weven_parity_break > 0.1

    # 7. Verify coordinate descent agrees with exact global minimum on key 3q circuits
    for name in ("SPOOF 1: H3 @ Toffoli @ H3", "SPOOF 1b: Mixed-Cl1 Toffoli", "BQP: H3 Toff H3 Toff"):
        br_cd, _, _ = local_clifford_min_branching(zoo[name], exact=False, restarts=16, seed=7)
        assert abs(br_cd - profiles[name].branching_inv) < 1e-9


def test_4q_grid_and_composite_vs_prime_forrelation() -> None:
    """Verify on 4 qubits:
    - Permuted 1D matchgate collapses to Mj_inv == 0.0 over S_4,
    - 2x2 Matchgate Grid stays strictly > 0 over all 24 wire orders & all 81x81 local Clifford frames,
    - Deep Clifford has Br_inv > 0, Mj_inv > 0, M2 == 0,
    - Composite n = 4 Kloosterman Forrelation dequantizes to Br_inv == 0.0 via (I,I,H,H)/(H,H,I,I),
      whereas PRIME n = 5 Kloosterman Forrelation survives all 243x243 exact local Clifford frames!
    """
    zoo4 = dict(build_benchmark_zoo_4q())
    profs4 = {name: evaluate_invariant_triple_functional(name, U, compute_otoc=False) for name, U in zoo4.items()}

    assert profs4["4q 1D Matchgate (0,1,2,3)"].psi_inv == 0.0
    p_perm = profs4["4q Perm Match (0,2,1,3)"]
    assert p_perm.psi_raw > 1.0 and p_perm.majorana_inv == 0.0 and p_perm.psi_inv == 0.0

    p_grid = profs4["4q 2x2 Matchgate Grid"]
    assert p_grid.branching_inv > 1.0
    assert p_grid.magic_m2 > 1.0
    assert p_grid.majorana_inv > 0.5
    assert p_grid.majorana_weven_parity_break == 0.0
    assert abs(p_grid.majorana_wodd_interacting - p_grid.majorana_inv) < 1e-11 and p_grid.majorana_wodd_interacting > 0.5
    assert p_grid.psi_inv > 1.0

    p_c4 = profs4["4q Deep Clifford CZ-H4-CZ"]
    assert p_c4.branching_inv > 0.4 and p_c4.majorana_inv > 0.5
    assert p_c4.magic_m2 == 0.0 and p_c4.psi_inv == 0.0

    # Cross-probe discovery: composite n=4 Kloosterman Forrelation collapses to Br_inv == 0.0!
    p_f4 = profs4["4q Kloosterman Forr (comp)"]
    assert p_f4.psi_raw > 4.0
    assert p_f4.branching_inv == 0.0
    assert p_f4.best_left_frame == ("Z", "Z", "X", "X")
    assert p_f4.best_right_frame == ("X", "X", "Z", "Z")
    assert p_f4.psi_inv == 0.0

    # Prime n=5 Kloosterman Forrelation (zero subfields, zero flat 2-planes!) survives all 59,049 frames!
    H2 = np.array([[1, 1], [1, -1]], dtype=np.complex128) / math.sqrt(2.0)
    H5 = kron_all([H2] * 5)
    _, f5, g5 = build_kloosterman_schoof_pair(5, shift_delta=0)
    U_forr5 = H5 @ np.diag(g5) @ H5 @ np.diag(f5) @ H5
    br5, _, _ = local_clifford_min_branching(U_forr5, exact=True)
    assert abs(br5 - 1.5) < 1e-9


def test_otoc_theorems_and_continuous_local_invariance() -> None:
    """Verify:
    1. Exact Pauli-twirl identity: mean_{P,Q} O_U(P,Q) == 1/4^n identically,
    2. Direct matrix-trace O(P,Q) matches symplectic formula T.T @ chi to < 1e-12,
    3. Exact 8-point OTOC / magic theorem: magic_from_otoc == M_2(U) and delta_otoc4 == 1 - 2^{-M_2(U)},
    4. Exact U(2)^{otimes n} x U(2)^{otimes n} x S_n invariance of local OTOC & bipartite op-entanglement!
    """
    zoo = dict(build_spoofing_and_benchmark_zoo_3q())
    for name, U in zoo.items():
        prof = evaluate_invariant_triple_functional(name, U, compute_otoc=True)
        assert prof.otoc is not None
        assert abs(prof.otoc.otoc_all_pauli_mean - 1.0 / 64.0) < 1e-12
        assert abs(prof.otoc.magic_from_otoc - prof.magic_m2) < 1e-10
        assert abs(prof.otoc.delta_otoc4 - (1.0 - 2.0 ** (-prof.magic_m2))) < 1e-10
        if "Clifford" in name:
            assert prof.otoc.delta_otoc4 == 0.0
            assert prof.otoc.voiculescu_kappa4_deficit == 0.0

    # Verify direct matrix trace O(P, Q) == Tr(U P U^dag Q U P U^dag Q) / 8 matches fast symplectic formula
    U_test = zoo["BQP: H3 Toff H3 Toff"]
    paulis = build_pauli_group_matrices(3)
    U_dag = U_test.conj().T
    conj_p = [U_test @ P @ U_dag for P in paulis]
    direct_sq = 0.0
    for UP in conj_p:
        for Q in paulis:
            M = UP @ Q
            o_pq = float(np.real(np.sum(M * M.T)) / 8.0)
            direct_sq += o_pq * o_pq
    direct_sq /= len(paulis) ** 2
    otoc_fast = evaluate_otoc_and_voiculescu(U_test)
    assert abs((1.0 - direct_sq) - otoc_fast.delta_otoc4) < 1e-12

    # Verify exact U(2)^{otimes 3} x U(2)^{otimes 3} x S_3 invariance of local OTOC & operator entanglement
    rng = np.random.default_rng(99)
    def rand_u2():
        A = rng.standard_normal((2, 2)) + 1j * rng.standard_normal((2, 2))
        Q, R = np.linalg.qr(A)
        return Q @ np.diag(np.diag(R) / np.abs(np.diag(R)))

    VL = kron_all([rand_u2(), rand_u2(), rand_u2()])
    VR = kron_all([rand_u2(), rand_u2(), rand_u2()])
    P_perm = qubit_perm_matrix((2, 0, 1))
    U_rot = P_perm @ VL @ U_test @ VR @ P_perm.conj().T
    otoc_rot = evaluate_otoc_and_voiculescu(U_rot)
    assert abs(otoc_rot.local_otoc_commutator - otoc_fast.local_otoc_commutator) < 1e-11
    assert abs(otoc_rot.bipartite_op_ent_mean - otoc_fast.bipartite_op_ent_mean) < 1e-11
    assert abs(otoc_rot.bipartite_op_ent_min - otoc_fast.bipartite_op_ent_min) < 1e-11


def test_entanglement_gated_psi_4factor() -> None:
    """The 3-factor Psi_inv is positive on tensor products of single-qubit gates; gating by the
    minimum single-qubit-vs-rest operator Schmidt entropy removes them. The gated functional is
    still a necessary-condition filter, not a simulability witness (block products fool it).
    """
    # Operator Schmidt entropy calibration: CNOT = 1 bit, SWAP = 2 bits, product = 0.
    cnot = np.array([[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 0, 1], [0, 0, 1, 0]], dtype=np.complex128)
    swap = np.array([[1, 0, 0, 0], [0, 0, 1, 0], [0, 1, 0, 0], [0, 0, 0, 1]], dtype=np.complex128)
    assert abs(operator_schmidt_entropy(cnot, (0,)) - 1.0) < 1e-12
    assert abs(operator_schmidt_entropy(swap, (0,)) - 2.0) < 1e-12
    H2 = np.array([[1, 1], [1, -1]], dtype=np.complex128) / math.sqrt(2.0)
    T2 = np.diag([1.0, np.exp(1j * math.pi / 4)]).astype(np.complex128)
    assert operator_schmidt_entropy(np.kron(H2, T2), (0,)) == 0.0

    # Product counterexample to the 3-factor functional: (T H T)^{(x)3}.
    tht = T2 @ H2 @ T2
    U_prod = kron_all([tht, tht, tht])
    p_prod = psi_bqp_inv_entangled(U_prod, "(THT)^3")
    assert p_prod.psi_inv > 2.5            # 3-factor functional is fooled
    assert p_prod.min_op_entanglement == 0.0
    assert p_prod.psi_4factor == 0.0
    # (H T H)^{(x)3} is diagonal in the X basis, so the 3-factor functional already scores it 0.
    hth = H2 @ T2 @ H2
    assert psi_bqp_inv_entangled(kron_all([hth, hth, hth])).psi_inv == 0.0
    # A generic Euler-angle product also fools the 3-factor functional and is removed by the gate.
    def rz(t: float) -> np.ndarray:
        return np.diag([np.exp(-0.5j * t), np.exp(0.5j * t)])
    def ry(t: float) -> np.ndarray:
        return np.array([[math.cos(t / 2), -math.sin(t / 2)], [math.sin(t / 2), math.cos(t / 2)]], dtype=np.complex128)
    g = rz(0.3) @ ry(0.7) @ rz(1.1)
    p_gen = psi_bqp_inv_entangled(kron_all([g, g, g]))
    assert p_gen.psi_inv > 0.3 and p_gen.psi_4factor == 0.0

    # Entangling universal {Toffoli, H} circuits and the 2D matchgate triangle stay strictly positive.
    zoo = dict(build_spoofing_and_benchmark_zoo_3q())
    for name in ("BQP: H3 Toff H3 Toff", "BQP: H3 Toff H3 CNOT Toff", "2D/Triangle Matchgate"):
        val = psi_bqp_4factor(zoo[name], n_qubits=3)
        assert val > 1.0, f"{name}: {val}"
    # Every classical island stays at 0.
    for name in ("Classical Toffoli+CNOT+X", "Clifford H3 + CNOT_02", "Clifford Deep CZ-H3-CZ",
                 "1D Matchgate (0,1,2)", "SPOOF 1: H3 @ Toffoli @ H3", "SPOOF 2: Perm Match (0,2,1)"):
        assert psi_bqp_4factor(zoo[name], n_qubits=3) == 0.0

    # Known limit: G (x) G on disjoint qubit pairs (simulable block by block) fools the
    # single-qubit gate; the all-cuts gate removes it.
    rng = np.random.default_rng(1)
    Zg = rng.standard_normal((4, 4)) + 1j * rng.standard_normal((4, 4))
    Qg, Rg = np.linalg.qr(Zg)
    G = Qg @ np.diag(np.diag(Rg) / np.abs(np.diag(Rg)))
    U_blocks = np.kron(G, G)
    assert psi_bqp_4factor(U_blocks, n_qubits=4, cuts="single") > 1.0
    ent_all, cut = min_operator_entanglement(U_blocks, cuts="all")
    assert ent_all == 0.0 and cut == (0, 1)
    assert psi_bqp_4factor(U_blocks, n_qubits=4, cuts="all") == 0.0


if __name__ == "__main__":
    test_bare_kloosterman_ai_and_feng_liao_yang_attack()
    print("[PASS] test_bare_kloosterman_ai_and_feng_liao_yang_attack")
    test_gl_n_affine_invariance_of_algebraic_immunity()
    print("[PASS] test_gl_n_affine_invariance_of_algebraic_immunity")
    test_artin_schreier_curve_point_count_identity()
    print("[PASS] test_artin_schreier_curve_point_count_identity")
    test_laurent_artin_schreier_ai_restoration_and_katz_sarnak()
    print("[PASS] test_laurent_artin_schreier_ai_restoration_and_katz_sarnak")
    test_carlet_feng_optimal_ai_and_walsh_spectrum()
    print("[PASS] test_carlet_feng_optimal_ai_and_walsh_spectrum")
    test_spoofing_counterexamples_and_psi_bqp_inv_3q()
    print("[PASS] test_spoofing_counterexamples_and_psi_bqp_inv_3q")
    test_4q_grid_and_composite_vs_prime_forrelation()
    print("[PASS] test_4q_grid_and_composite_vs_prime_forrelation")
    test_otoc_theorems_and_continuous_local_invariance()
    print("[PASS] test_otoc_theorems_and_continuous_local_invariance")
    test_entanglement_gated_psi_4factor()
    print("[PASS] test_entanglement_gated_psi_4factor")
    print("ALL ARTIN-SCHREIER & BASIS-FREE OTOC TESTS PASSED!")
