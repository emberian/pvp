"""Verification tests for pvp_core.tl_probe:
- Exact A_4 Fibonacci MPO vs FibonacciRep dense evaluation,
- Four-tier algebraic kernel separation theorem in Z[zeta_10] & Burau,
- Dehornoy handle reduction & symbolic TL_n(phi)/<JW_4> rewriter,
- Three-Class Braid Gauntlet (Families A, B, C1, C2a/C2b/C2c).
"""

from __future__ import annotations

import random
import sys
from pathlib import Path

import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))

from pvp_core.tl_fib import FibonacciRep, TemperleyLiebFib, Zeta10
from pvp_core.tl_probe import (
    FibonacciMPO,
    build_fib3_approx_inverse_bank,
    dehornoy_reduce,
    exact_max_mpo_bond_dim,
    make_family_b_unknot,
    make_family_c1_exact_kernel,
    make_family_c2_commutator_braid,
    make_family_c2_disguised_echo,
    make_family_c2_two_stage_echo,
    mpo_forward_trace,
    mpo_midpoint_trace,
    random_braid_word,
    solovay_kitaev_commutator_near_id,
    symbolic_tl_reduce,
    verify_burau_delta3_separation,
    verify_galois_hyperbolic_obstruction,
)


def test_exact_mpo_matches_fibonacci_rep() -> None:
    rng = random.Random(77)
    for n in (3, 4, 5, 6, 7):
        fib = FibonacciRep(n)
        w = random_braid_word(n, 24, rng)
        U_exact = fib.eval_braid(w)
        tr_exact = fib.normalized_markov_trace(U_exact)

        mpo = FibonacciMPO(n, chi=None)
        mpo.apply_word(w)
        U_mpo = mpo.to_dense_fibonacci_matrix(fib)
        tr_mpo = mpo.normalized_markov_trace()

        assert np.allclose(U_exact, U_mpo, atol=1e-11), f"Dense MPO mismatch at n={n}"
        assert abs(tr_exact - tr_mpo) < 1e-12, f"MPO trace mismatch at n={n}"
        assert abs(mpo.frobenius_norm() - 1.0) < 1e-12, f"MPO norm drift at n={n}"
        assert mpo.max_bond_dim <= exact_max_mpo_bond_dim(n)

        raw_mid, cos_mid, n1, n2 = mpo_midpoint_trace(n, w, chi=None)
        assert abs(tr_exact - raw_mid) < 1e-12
        assert abs(tr_exact - cos_mid) < 1e-12
        assert abs(n1 - 1.0) < 1e-12 and abs(n2 - 1.0) < 1e-12


def test_exact_kernel_hierarchy() -> None:
    # 1. sigma_0^{10} == 1 in TL_4(phi), order is exactly 10
    tl4 = TemperleyLiebFib(4)
    s0 = tl4.braid_gen_vec(0)
    cur = tl4.identity_vec()
    for p in range(1, 10):
        cur = tl4.mul_vecs(s0, cur)
        assert cur != tl4.identity_vec(), f"sigma_0^{p} unexpectedly == 1"
    cur = tl4.mul_vecs(s0, cur)
    assert cur == tl4.identity_vec()

    # 2. (Delta_3^2)^5 == 1 in TL_4(phi), yet NOT in <<sigma_1^{10}>> (via Burau at t=e^{i pi/5})
    g3 = tl4.identity_vec()
    for x in [1, 2] * 3:
        g3 = tl4.mul_vecs(tl4.braid_gen_vec(x - 1), g3)
    v3 = tl4.identity_vec()
    for _ in range(5):
        v3 = tl4.mul_vecs(g3, v3)
    assert v3 == tl4.identity_vec()

    burau = verify_burau_delta3_separation()
    assert burau["sigma1_10_is_I"] is True
    assert burau["sigma2_10_is_I"] is True
    assert burau["delta3_sq_5_is_neg_I"] is True

    # 3. (Delta_5^2)^5 == I in Fib(5), yet == 1 + N (N != 0, N^2 == 0, infinite order!) in TL_5(phi)
    tl5 = TemperleyLiebFib(5)
    fib5 = FibonacciRep(5)
    assert np.allclose(fib5.eval_braid([1, 2, 3, 4] * 25), np.eye(fib5.dim), atol=1e-11)

    g5 = tl5.identity_vec()
    for x in [1, 2, 3, 4] * 5:
        g5 = tl5.mul_vecs(tl5.braid_gen_vec(x - 1), g5)
    v5 = tl5.identity_vec()
    for _ in range(5):
        v5 = tl5.mul_vecs(g5, v5)
    id5 = tl5.identity_vec()
    N = [a - b for a, b in zip(v5, id5)]
    assert any(c != Zeta10.zero() for c in N)
    assert all(c == Zeta10.zero() for c in tl5.mul_vecs(N, N))
    assert tl5.markov_trace(N) == Zeta10.zero()
    assert tl5.mul_vecs(v5, v5) == [id5[i] + 2 * N[i] for i in range(tl5.dim)]

    # 4. Solovay-Kitaev commutator near-identity is NOT in ker(TL_3(phi)) nor B_3 unknot
    fib3 = FibonacciRep(3)
    c_sk = solovay_kitaev_commutator_near_id()
    U_sk = fib3.eval_braid(c_sk)
    err = float(np.linalg.norm(U_sk - np.eye(3), 2))
    assert 0.01 < err < 0.06
    assert fib3.normalized_markov_trace(U_sk).real > 0.998
    dw, _, conv = dehornoy_reduce(c_sk)
    assert conv and len(dw) > 20


def test_family_b_and_c1_separation() -> None:
    rng = random.Random(2026)

    # Family B: Artin-scrambled unknots collapse under Dehornoy while defeating low-chi MPO
    for n in (6, 8):
        fib = FibonacciRep(n)
        w = make_family_b_unknot(n, half_len=12 * n, rng=rng, scramble_steps=260)
        assert len(w) >= 80
        assert abs(fib.normalized_markov_trace(fib.eval_braid(w)) - 1.0) < 1e-10
        dw, _, conv = dehornoy_reduce(w)
        assert conv and dw == []
        if n == 8:
            res4 = mpo_forward_trace(n, w, chi=4)
            assert abs(res4.trace - 1.0) > 0.50

    # Family C1a/C1b: exact kernel defeats Dehornoy, collapses under symbolic TL rewriter
    fib7 = FibonacciRep(7)
    for kind in ("sigma10", "delta3"):
        w_c1 = make_family_c1_exact_kernel(7, half_len=36, rng=rng, num_conjugates=1, kernel_kind=kind)
        assert abs(fib7.normalized_markov_trace(fib7.eval_braid(w_c1)) - 1.0) < 1e-10
        dw, _, conv = dehornoy_reduce(w_c1)
        assert conv and len(dw) > 0, f"Dehornoy should NOT collapse non-trivial B_7 braid ({kind})"
        sym = symbolic_tl_reduce(w_c1, allow_cyclic=True)
        assert sym.collapsed, f"Symbolic TL rewriter failed to collapse single-conjugate {kind}"

    # Family C1c: 5-strand Jordan-block kernel (Delta_5^2)^5 defeats both Dehornoy & 4-strand SymTL
    w_d5 = make_family_c1_exact_kernel(6, half_len=24, rng=rng, num_conjugates=1, kernel_kind="delta5")
    fib6 = FibonacciRep(6)
    assert abs(fib6.normalized_markov_trace(fib6.eval_braid(w_d5)) - 1.0) < 1e-10
    dw5, _, _ = dehornoy_reduce(w_d5)
    sym5 = symbolic_tl_reduce(w_d5, allow_cyclic=True)
    assert len(dw5) > 50 and not sym5.collapsed


def test_family_c2_killer_braids() -> None:
    rng = random.Random(909)
    bank = build_fib3_approx_inverse_bank()
    assert len(bank) >= 40 and bank[0].op_err < 0.08

    n = 8
    fib8 = FibonacciRep(n)

    # C2a: Pure non-algebraic brick-wall disguised echo
    yes_w, no_w = make_family_c2_disguised_echo(n, layers=8, rng=rng, shifted=False, pair_bank=bank)
    tr_y = fib8.normalized_markov_trace(fib8.eval_braid(yes_w))
    tr_n = fib8.normalized_markov_trace(fib8.eval_braid(no_w))
    assert abs(tr_y) >= 0.85, f"Expected YES trace >= 0.85, got {tr_y}"
    assert abs(tr_n) <= 0.20, f"Expected NO trace <= 0.20, got {tr_n}"

    dw_y, _, _ = dehornoy_reduce(yes_w)
    sym_y = symbolic_tl_reduce(yes_w, allow_cyclic=True)
    assert len(dw_y) >= 150
    assert sym_y.final_len >= 150 and not sym_y.collapsed

    res4 = mpo_forward_trace(n, yes_w, chi=4)
    assert abs(res4.trace - tr_y) > 0.65
    res_ex = mpo_forward_trace(n, yes_w, chi=None)
    assert abs(res_ex.trace - tr_y) < 1e-11

    # C2b: Conjugated SK commutator locked by SK outer wall
    cy, cn = make_family_c2_commutator_braid(n, rng=rng, conjugator_len=70, pair_bank=bank)
    tr_cy = fib8.normalized_markov_trace(fib8.eval_braid(cy))
    tr_cn = fib8.normalized_markov_trace(fib8.eval_braid(cn))
    assert abs(tr_cy) >= 0.85 and abs(tr_cn) <= 0.20
    sym_cy = symbolic_tl_reduce(cy, allow_cyclic=True)
    assert not sym_cy.collapsed and sym_cy.final_len >= 150

    # C2c: Two-stage disguised echo defeats even cosine-normalized midpoint MPO at low chi
    t2_y, t2_n = make_family_c2_two_stage_echo(n, layers_per_stage=6, rng=rng, pair_bank=bank)
    tr_t2y = fib8.normalized_markov_trace(fib8.eval_braid(t2_y))
    tr_t2n = fib8.normalized_markov_trace(fib8.eval_braid(t2_n))
    assert abs(tr_t2y) >= 0.85 and abs(tr_t2n) <= 0.20
    raw_m, cos_m, _, _ = mpo_midpoint_trace(n, t2_y, chi=4)
    assert abs(raw_m - tr_t2y) > 0.70
    assert abs(cos_m - tr_t2y) > 0.35




def test_galois_hyperbolic_obstruction() -> None:
    res = verify_galois_hyperbolic_obstruction()
    assert res["w1"]["norm_int"] == -1
    assert res["w1"]["is_hyperbolic"] is True
    assert abs(res["w1"]["tau_tr_2d_real"] - (2.0 + ((1.0 + 5.0**0.5) / 2.0) ** 7)) < 1e-6

    assert res["sk_pair0"]["norm_int"] == -1
    assert res["sk_pair0"]["is_hyperbolic"] is True
    assert abs(res["sk_pair0"]["tau_tr_2d_real"] - (2.0 + ((1.0 + 5.0**0.5) / 2.0) ** 11)) < 1e-6

    assert res["sk_commutator"]["norm_int"] == 605
    assert res["sk_commutator"]["is_hyperbolic"] is True
    assert abs(res["sk_commutator"]["tau_tr_2d_real"]) > 200000.0


if __name__ == "__main__":
    test_exact_mpo_matches_fibonacci_rep()
    test_exact_kernel_hierarchy()
    test_family_b_and_c1_separation()
    test_family_c2_killer_braids()
    test_galois_hyperbolic_obstruction()
    print("ALL TL_PROBE VERIFICATION TESTS PASSED!")
