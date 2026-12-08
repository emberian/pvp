"""Tests for Kloosterman-Schoof elliptic-curve white-box Forrelation and Triple-Island Psi_BQP."""

import math
import sys
from pathlib import Path
import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))

from pvp_core.dyadic import DyadicMat
from pvp_core.gf2 import PRIM_POLYS, gf2m_mul, gf2m_pow, gf2m_trace_table
from pvp_core.kloosterman_triple import (
    elliptic_curve_point_count_char2,
    analyze_kloosterman_schoof,
    evaluate_triple_island_functional,
    AA_NO_THRESHOLD,
    AA_YES_THRESHOLD,
    build_kloosterman_schoof_pair,
    elliptic_curve_point_count_fast,
    estimate_forrelation_via_point_counting,
    exact_forrelation_pm1,
    gf2n_tables,
    grz_epsilon,
    random_permutation_no_instance,
    satisfies_aa_promise,
    satisfies_grz_promise,
)


def test_lachaud_wolfmann_elliptic_curve_identity() -> None:
    """Verify W_f(b) == #E_{b^2}(GF(2^n)) - 2^n for ALL nonzero b in GF(2^5), GF(2^6), GF(2^7)."""
    for n in (5, 6, 7):
        poly = PRIM_POLYS[n]
        N = 1 << n
        tr = gf2m_trace_table(n, poly)
        inv = [0] + [gf2m_pow(z, N - 2, n, poly) for z in range(1, N)]
        for b in range(1, N):
            wf = sum((-1 if (tr[inv[z]] ^ tr[gf2m_mul(b, z, n, poly)]) else 1) for z in range(N))
            a = gf2m_mul(b, b, n, poly)
            pts = elliptic_curve_point_count_char2(a, n, poly, tr=tr)
            assert wf == pts - N, f"Mismatch at n={n}, b={b}: wf={wf} vs pts-N={pts - N}"


def test_kloosterman_prime_field_immunity_and_sato_tate() -> None:
    """At prime n = 7 (zero proper subfields, zero partial spreads!):
    1. Exact Forrelation Phi_{f, g} > 0.83 (approaching 8/(3*pi) ~= 0.8488 > 2/3),
    2. The fixed-shift pair has small Phi, but it is NOT an Aaronson-Ambainis NO instance
       (|Phi| > 1/100 at every tested n); see test_random_permutation_no_baseline for valid ones.
    3. Exhaustively ZERO flat 2-planes (0 / 8,001 pairs {u, v} satisfy D_u D_v F == 0)!,
    4. Non-constant Sato-Tate spectrum (>= 6 distinct Walsh magnitudes).
    """
    res7 = analyze_kloosterman_schoof(7)
    assert res7.forrelation_yes > 0.83
    assert abs(res7.forrelation_shifted_no) < 0.20
    assert satisfies_aa_promise(res7.forrelation_shifted_no) is None  # neither YES nor NO
    assert res7.flat_2plane_count == 0
    assert res7.total_2plane_pairs == (127 * 126) // 2
    assert res7.distinct_walsh_magnitudes >= 6

    # Even at n = 6 (where Dillon PS_ap has 21 flat 2-planes inside 3D spread petals!), Kloosterman has ZERO!
    res6 = analyze_kloosterman_schoof(6)
    assert res6.flat_2plane_count == 0
    assert res6.total_2plane_pairs == (63 * 62) // 2

    res10 = analyze_kloosterman_schoof(10)
    target = 8.0 / (3.0 * math.pi)
    assert abs(res10.forrelation_yes - target) < 0.01
    assert abs(res10.forrelation_shifted_no) < 0.06
    assert satisfies_aa_promise(res10.forrelation_shifted_no) is None
    assert res10.distinct_walsh_magnitudes >= 15


def test_triple_island_obstruction_functional() -> None:
    """Verify Psi_BQP(U) == 0 on ALL THREE classical P-simulable gate islands (3 qubits, dim=8),
    and Psi_BQP(U) > 0 strictly on universal {Toffoli, H} / 2D-non-local quantum unitaries!
    """
    H = DyadicMat.hadamard().to_float()
    X = DyadicMat.pauli_x().to_float()
    CNOT = DyadicMat.cnot().to_float()
    TOFF = DyadicMat.toffoli().to_float()
    I2 = np.eye(2)

    # Island 1: Classical Reversible {Toffoli, CNOT, X} -> Branching == 0, Magic > 0, Non-Gaussian > 0
    U_toff = TOFF @ np.kron(CNOT, I2) @ np.kron(X, np.eye(4))
    p_toff = evaluate_triple_island_functional("Classical Toffoli+CNOT+X", U_toff)
    assert p_toff.branching_excess == 0.0
    assert p_toff.channel_magic_m2 > 0.5
    assert p_toff.majorana_leakage > 0.2
    assert p_toff.psi_bqp_product == 0.0

    # Island 2: Clifford {H, CNOT, Z} -> Branching > 0, Magic == 0, Non-Gaussian > 0 (via SWAP/CNOT_02)
    # Note: non-nearest-neighbor CNOT / H^{\otimes 3} @ CNOT_{0->2} breaks 1D Jordan-Wigner Gaussianity while staying Clifford!
    H3 = np.kron(np.kron(H, H), H)
    SWAP = np.array([[1, 0, 0, 0], [0, 0, 1, 0], [0, 1, 0, 0], [0, 0, 0, 1]], dtype=float)
    U_cliff = H3 @ np.kron(I2, SWAP) @ np.kron(CNOT, I2) @ np.kron(I2, SWAP)
    p_cliff = evaluate_triple_island_functional("Clifford H3 + CNOT_02", U_cliff)
    assert p_cliff.branching_excess > 1.5
    assert p_cliff.channel_magic_m2 == 0.0
    assert p_cliff.majorana_leakage > 0.1
    assert p_cliff.psi_bqp_product == 0.0

    # Island 3: 1D Free-Fermion Matchgates (det(even)=det(odd)=+1 nearest-neighbor)
    # Build generic 2-qubit matchgate G(theta, phi) on (0,1) then (1,2) with irrational-angle non-Clifford rotations!
    th1, th2 = 0.37, 0.83
    mg1 = np.array([
        [math.cos(th1), 0, 0, -math.sin(th1)],
        [0, math.cos(th2), -math.sin(th2), 0],
        [0, math.sin(th2), math.cos(th2), 0],
        [math.sin(th1), 0, 0, math.cos(th1)],
    ])
    U_match = np.kron(mg1, I2) @ np.kron(I2, mg1) @ np.kron(mg1, I2)
    p_match = evaluate_triple_island_functional("1D Non-Clifford Matchgate", U_match)
    assert p_match.branching_excess > 0.5
    assert p_match.channel_magic_m2 > 0.2
    assert p_match.majorana_leakage == 0.0
    assert p_match.psi_bqp_product == 0.0

    # Universal BQP: {Toffoli + H} circuit -> ALL THREE strictly > 0 => Psi_BQP > 0!
    U_bqp = H3 @ TOFF @ H3 @ np.kron(CNOT, I2) @ TOFF
    p_bqp = evaluate_triple_island_functional("Universal Toffoli+H", U_bqp)
    assert p_bqp.branching_excess > 1.0
    assert p_bqp.channel_magic_m2 > 0.5
    assert p_bqp.majorana_leakage > 0.2
    assert p_bqp.psi_bqp_product > 0.25


def test_point_counting_estimator_dequantizes_unmasked_forrelation() -> None:
    """With the basis map y -> b known, Phi = E_y[W_f(y) g(y) / 2^{n/2}] and each W_f(y) is one
    elliptic-curve point count (poly(n) by Schoof/SEA), bounded by Hasse-Weil |W_f/2^{n/2}| <= 2 + 2^{-n/2}.
    So O(1) samples decide the Aaronson-Ambainis promise classically.
    """
    for n in (5, 7, 9):
        tb = gf2n_tables(n)
        poly = PRIM_POLYS[n]
        tr = gf2m_trace_table(n, poly)
        for a in range(1, 1 << n):
            assert elliptic_curve_point_count_fast(a, tb) == elliptic_curve_point_count_char2(a, n, poly, tr=tr)

    threshold = (AA_YES_THRESHOLD + AA_NO_THRESHOLD) / 2.0
    for n in (7, 10, 12):
        _, f, g_yes = build_kloosterman_schoof_pair(n, shift_delta=0)
        g_no, phi_no = random_permutation_no_instance(f, g_yes, np.random.default_rng(n), max_abs_phi=AA_NO_THRESHOLD)
        phi_yes = exact_forrelation_pm1(f, g_yes)
        assert satisfies_aa_promise(phi_yes) == "YES" and satisfies_aa_promise(phi_no) == "NO"
        rng = np.random.default_rng(1000 + n)
        est_yes = estimate_forrelation_via_point_counting(lambda y: g_yes[y], n, num_samples=600, rng=rng)
        est_no = estimate_forrelation_via_point_counting(lambda y: g_no[y], n, num_samples=600, rng=rng)
        # Hoeffding half-width at 99% confidence is below the promise half-gap
        assert est_yes.hoeffding_halfwidth < threshold - AA_NO_THRESHOLD
        assert abs(est_yes.estimate - phi_yes) <= est_yes.hoeffding_halfwidth
        assert abs(est_no.estimate - phi_no) <= est_no.hoeffding_halfwidth
        assert est_yes.estimate > threshold > est_no.estimate

    # A secret relabeling of the wires breaks the estimator: with the wrong basis map the
    # samples decorrelate from g and the YES instance is no longer recognized.
    n = 10
    _, f, g_yes = build_kloosterman_schoof_pair(n, shift_delta=0)
    wrong_map = np.random.default_rng(7).permutation(1 << n)
    est_wrong = estimate_forrelation_via_point_counting(
        lambda y: g_yes[y], n, num_samples=500, rng=np.random.default_rng(3), y_to_b=wrong_map
    )
    assert est_wrong.estimate < threshold


def test_random_permutation_no_baseline() -> None:
    """Random relabelings g o pi give |Phi_NO| = O(2^{-n/2}). The fixed shift is erratic: it misses
    AA's 1/100 at n = 5..10 and 12 (Phi = 0.0125 at n = 12) and happens to meet it at n = 11 (0.0069).
    """
    for n in (5, 6, 7, 8, 9, 10, 12):
        _, f_s, g_s = build_kloosterman_schoof_pair(n, shift_delta=1)
        assert satisfies_aa_promise(exact_forrelation_pm1(f_s, g_s)) is None
    for n in (11, 12):
        _, f, g_yes = build_kloosterman_schoof_pair(n, shift_delta=0)
        phis = [abs(random_permutation_no_instance(f, g_yes, np.random.default_rng(s))[1]) for s in range(20)]
        assert float(np.mean(phis)) <= 1.5 * 2.0 ** (-n / 2)
        _, phi_no = random_permutation_no_instance(f, g_yes, np.random.default_rng(99), max_abs_phi=AA_NO_THRESHOLD)
        assert abs(phi_no) < 0.01
        assert satisfies_aa_promise(phi_no) == "NO"
        # GRZ single-copy promise: NO means Phi <= eps/4 with eps = 1/(60 ln N)
        _, phi_grz = random_permutation_no_instance(
            f, g_yes, np.random.default_rng(5), max_abs_phi=None
        )
        eps = grz_epsilon(n)
        assert satisfies_grz_promise(exact_forrelation_pm1(f, g_yes), n) == "YES"
        assert satisfies_grz_promise(-abs(phi_grz), n) == "NO"
        assert eps / 4 < AA_NO_THRESHOLD


if __name__ == "__main__":
    test_lachaud_wolfmann_elliptic_curve_identity()
    test_kloosterman_prime_field_immunity_and_sato_tate()
    test_triple_island_obstruction_functional()
    test_point_counting_estimator_dequantizes_unmasked_forrelation()
    test_random_permutation_no_baseline()
    print("ALL KLOOSTERMAN & TRIPLE-ISLAND TESTS PASSED!")
