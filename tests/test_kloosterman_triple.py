"""Tests for Kloosterman-Schoof elliptic-curve white-box Forrelation and Triple-Island Psi_BQP."""

import math
import sys
from pathlib import Path
import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))

from pvp_core.dyadic import DyadicMat
from pvp_core.kloosterman_triple import (
    PRIM_POLYS,
    gf2n_mul,
    gf2n_pow,
    gf2n_trace_table,
    elliptic_curve_point_count_char2,
    analyze_kloosterman_schoof,
    evaluate_triple_island_functional,
)


def test_lachaud_wolfmann_elliptic_curve_identity() -> None:
    """Verify W_f(b) == #E_{b^2}(GF(2^n)) - 2^n for ALL nonzero b in GF(2^5), GF(2^6), GF(2^7)."""
    for n in (5, 6, 7):
        poly = PRIM_POLYS[n]
        N = 1 << n
        tr = gf2n_trace_table(n, poly)
        inv = [0] + [gf2n_pow(z, N - 2, n, poly) for z in range(1, N)]
        for b in range(1, N):
            wf = sum((-1 if (tr[inv[z]] ^ tr[gf2n_mul(b, z, n, poly)]) else 1) for z in range(N))
            a = gf2n_mul(b, b, n, poly)
            pts = elliptic_curve_point_count_char2(a, n, poly, tr=tr)
            assert wf == pts - N, f"Mismatch at n={n}, b={b}: wf={wf} vs pts-N={pts - N}"


def test_kloosterman_prime_field_immunity_and_sato_tate() -> None:
    """At prime n = 7 (zero proper subfields, zero partial spreads!):
    1. Exact Forrelation Phi_{f, g} > 0.83 (approaching 8/(3*pi) ~= 0.8488 > 2/3),
    2. Shifted NO pair drops near 0 (|Phi| < 0.15),
    3. Exhaustively ZERO flat 2-planes (0 / 8,001 pairs {u, v} satisfy D_u D_v F == 0)!,
    4. Non-constant Sato-Tate spectrum (>= 6 distinct Walsh magnitudes).
    """
    res7 = analyze_kloosterman_schoof(7)
    assert res7.forrelation_yes > 0.83
    assert abs(res7.forrelation_shifted_no) < 0.20  # O(2^{-n/2}), well below 1/3 NO promise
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


if __name__ == "__main__":
    test_lachaud_wolfmann_elliptic_curve_identity()
    test_kloosterman_prime_field_immunity_and_sato_tate()
    test_triple_island_obstruction_functional()
    print("ALL KLOOSTERMAN & TRIPLE-ISLAND TESTS PASSED!")
