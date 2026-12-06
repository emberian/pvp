"""Verification suite for pvp_core exact algebraic substrates."""

import math
import random
import sys
from pathlib import Path
import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))

from pvp_core import (
    Dyadic,
    DyadicMat,
    exec_goi_dyadic,
    exec_goi_float,
    dqc1_trace_dyadic,
    Zeta10,
    TemperleyLiebFib,
    FibonacciRep,
)


def test_dyadic_and_goi() -> None:
    H = DyadicMat.hadamard()
    assert H.is_orthogonal()
    assert H.sde() == 1
    assert (H @ H) == DyadicMat.eye(2)

    T = DyadicMat.toffoli()
    assert T.is_orthogonal()
    assert T.is_classical_subperm()
    assert T.sde() == 0

    # Mixed parity sum I_2 + H lives cleanly in DyadicMat without crashing!
    S = DyadicMat.eye(2) + H
    assert np.allclose(S.to_float(), np.eye(2) + H.to_float())

    # Test GoI execution on a nilpotent 2-step Hadamard interferometer loop:
    # Internal dim = 4 (two directed stages: 0..1 -> 2..3), external dim = 2.
    # Let A route stage 0..1 -> stage 2..3 via H: A = [[0, 0], [H, 0]] (strictly nilpotent: A^2 = 0!)
    Z2 = DyadicMat.zeros(2, 2)
    A = DyadicMat(
        np.block([[Z2.A, Z2.A], [H.A, Z2.A]]),
        np.block([[Z2.B, Z2.B], [H.B, Z2.B]]),
        H.k,
    )
    # Let U inject external -> stage 0..1 via H, pass stage 2..3 -> stage 0..1 = 0, and read stage 2..3 -> external via I_2:
    # External -> stage 0..1 (u12 = [H; 0]), stage 2..3 -> external (u21 = [0, I_2]), u11 = 0, u22 = 0
    I2 = DyadicMat.eye(2)
    u11 = DyadicMat.zeros(4, 4)
    u12 = DyadicMat(np.vstack([H.A, Z2.A]), np.vstack([H.B, Z2.B]), H.k)
    u21 = DyadicMat(np.hstack([Z2.A, I2.A]), np.hstack([Z2.B, I2.B]), 0)
    u22 = DyadicMat.zeros(2, 2)
    U_A = np.block([[u11.A, u12.A * (1 << (u12.k - 0))], [u21.A * (1 << u12.k), u22.A]])
    U_B = np.block([[u11.B, u12.B], [u21.B * (1 << u12.k), u22.B]])
    U = DyadicMat(U_A, U_B, u12.k)
    # Ex(U, A) should equal u21 @ A @ u12 = H @ H = I_2!
    out = exec_goi_dyadic(U, A)
    assert out == I2, f"Expected I_2 from H*H interferometer, got {out.to_float()}"
    out_f = exec_goi_float(U.to_float(), A.to_float())
    assert np.allclose(out_f, np.eye(2))

    # DQC1 trace test: on |0><0| x (I_2 / 2), I_4 has <Z_0> = 1; X_0 has <Z_0> = -1; H_0 has <Z_0> = 0
    assert dqc1_trace_dyadic(DyadicMat.eye(4), clean_qubits=1) == Dyadic.one()
    X0 = DyadicMat.embed_gate(DyadicMat.pauli_x(), 2, [0])
    assert dqc1_trace_dyadic(X0, clean_qubits=1) == Dyadic(-1)
    H0 = DyadicMat.embed_gate(H, 2, [0])
    assert dqc1_trace_dyadic(H0, clean_qubits=1) == Dyadic.zero()


def test_tl_jw4_and_fibonacci_rep() -> None:
    tl4 = TemperleyLiebFib(4)
    assert tl4.dim == 14  # C_4 = 14
    phi = Zeta10.phi()

    # Check TL relations e_i^2 = phi * e_i and e_i e_{i+1} e_i = e_i
    for i in range(3):
        ei = tl4.generator_e_vec(i)
        ei_sq = tl4.mul_vecs(ei, ei)
        assert ei_sq == [phi * c for c in ei]
    for i in range(2):
        ei = tl4.generator_e_vec(i)
        ej = tl4.generator_e_vec(i + 1)
        assert tl4.mul_vecs(tl4.mul_vecs(ei, ej), ei) == ei
        assert tl4.mul_vecs(tl4.mul_vecs(ej, ei), ej) == ej

    # Check Artin braid relation s1 s2 s1 == s2 s1 s2 in Z[zeta_10]
    s1 = tl4.braid_gen_vec(0)
    s2 = tl4.braid_gen_vec(1)
    lhs = tl4.mul_vecs(tl4.mul_vecs(s1, s2), s1)
    rhs = tl4.mul_vecs(tl4.mul_vecs(s2, s1), s2)
    assert lhs == rhs
    s1_inv = tl4.braid_gen_vec(0, inverse=True)
    assert tl4.mul_vecs(s1, s1_inv) == tl4.identity_vec()

    # Check JW_4 properties: idempotent, annihilated by e_0, e_1, e_2, and Markov trace == 0!
    jw4 = tl4.jones_wenzl_4(0)
    assert jw4 != [Zeta10.zero()] * tl4.dim
    assert tl4.mul_vecs(jw4, jw4) == jw4
    for i in range(3):
        ei = tl4.generator_e_vec(i)
        assert tl4.mul_vecs(ei, jw4) == [Zeta10.zero()] * tl4.dim
        assert tl4.mul_vecs(jw4, ei) == [Zeta10.zero()] * tl4.dim
    assert tl4.markov_trace(jw4) == Zeta10.zero(), "JW_4 must have exact zero Markov trace!"

    # Verify exact agreement between TL_5(phi) Markov trace and A_4 FibonacciRep on random 5-strand braids!
    tl5 = TemperleyLiebFib(5)
    fib5 = FibonacciRep(5)
    phi_f = (1.0 + math.sqrt(5.0)) / 2.0
    rng = random.Random(42)
    for _ in range(8):
        word = [rng.choice([-4, -3, -2, -1, 1, 2, 3, 4]) for _ in range(12)]
        vec = tl5.identity_vec()
        for g in word:
            gen_v = tl5.braid_gen_vec(abs(g) - 1, inverse=(g < 0))
            vec = tl5.mul_vecs(gen_v, vec)
        tr_exact = tl5.markov_trace(vec).to_complex() / (phi_f**5)
        U_fib = fib5.eval_braid(word)
        # Verify unitarity of FibonacciRep
        assert np.allclose(U_fib.conj().T @ U_fib, np.eye(fib5.dim))
        tr_fib = fib5.normalized_markov_trace(U_fib)
        assert abs(tr_exact - tr_fib) < 1e-11, f"Mismatch: {tr_exact} vs {tr_fib}"


if __name__ == "__main__":
    test_dyadic_and_goi()
    test_tl_jw4_and_fibonacci_rep()
    print("ALL PVP_CORE VERIFICATION CHECKS PASSED!")
