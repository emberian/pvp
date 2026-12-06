"""Verification suite for the Archimedean vs. Non-Archimedean FinGoI Monotone Foundry."""

from __future__ import annotations

import math
import random
import sys
from pathlib import Path

import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))

from pvp_core.dyadic import DyadicMat
from pvp_core.goi import exec_goi_dyadic
from pvp_core.monotone_foundry import (
    BipartiteMotif,
    BipartiteMotifEnumerator,
    ZSqrt2,
    asymptotic_householder_deficit_diff,
    build_dyadic_k3_entropy_counterexample,
    build_householder_doubling_counterexample,
    build_l1_excess_counterexample,
    build_rational_entropy_counterexample,
    cegis_motif_search,
    contract_wire0,
    crown_31_motif,
    dvr_snf_exponents,
    dvr_snf_fuel,
    entry_shannon_entropy,
    enumerate_o2_dyadic_group,
    hadamard_tensor_fuel_formula,
    householder_lift,
    householder_motif_deficit_diff_at_k,
    householder_reflection,
    householder_symmetric_minor_sde_fuel,
    l1_excess_deficit,
    lie_tangent_obstruction_probe,
    minor_sde_fuel,
    random_dyadic_orthogonal,
    run_named_candidate_counterexamples,
    sample_causal_fingoi_contractions,
    verify_o2_dyadic_sos_witness,
    verify_u17_butterfly_factorization,
    wire0_feedback_context,
)


def test_1_householder_master_equation_bijection() -> None:
    rng = random.Random(101)
    for k in (2, 3, 4, 5):
        C_ctx = wire0_feedback_context(k)
        I1 = DyadicMat.eye(1)
        for _ in range(8):
            V = random_dyadic_orthogonal(k, 4, rng)
            R_src = random_dyadic_orthogonal(k, 3, rng)
            r = R_src.block(0, k, 0, 1)

            U = householder_lift(V, r)
            assert isinstance(U, DyadicMat)
            assert U.is_orthogonal()
            assert U.entry(0, 0).is_zero()

            # Verify exact reflection factorization U(V, r) == (1 (+) V) R(r)
            refl = householder_reflection(r)
            assert isinstance(refl, DyadicMat)
            assert refl.is_orthogonal()
            assert refl == refl.T
            assert U == (I1.direct_sum(V) @ refl)

            # Verify all three realizations of wire-0 contraction agree with V
            V_back = contract_wire0(U)
            assert V_back == V
            assert exec_goi_dyadic(U, I1) == V
            assert exec_goi_dyadic(C_ctx, U) == V

            # Verify float path matches dyadic path
            U_f = householder_lift(V.to_float(), r.to_float())
            assert np.allclose(U_f, U.to_float(), atol=1e-13)
            assert np.allclose(contract_wire0(U_f), V.to_float(), atol=1e-13)


def test_2_four_counterexample_kills() -> None:
    reports = run_named_candidate_counterexamples()
    assert len(reports) == 4
    for rep in reports:
        assert rep.delta < 0.0
        assert np.allclose(rep.U_float.T @ rep.U_float, np.eye(rep.dim_before), atol=1e-12)
        assert np.allclose(rep.V_float.T @ rep.V_float, np.eye(rep.dim_after), atol=1e-12)
        assert np.allclose(contract_wire0(rep.U_float), rep.V_float, atol=1e-12)

    # 1. L1 excess Lambda(U) at m = 4 -> 3: 4*sqrt(2) - 4 < 2*sqrt(2) - 1
    c_l1 = build_l1_excess_counterexample()
    assert abs(c_l1.val_before - (4.0 * math.sqrt(2.0) - 4.0)) < 1e-12
    assert abs(c_l1.val_after - (2.0 * math.sqrt(2.0) - 1.0)) < 1e-12
    assert abs(c_l1.delta - (-(3.0 - 2.0 * math.sqrt(2.0)))) < 1e-12

    # 2. Householder doubling trap at k = 16 (m = 17 -> 16) + 32-butterfly factorization
    c_hh = build_householder_doubling_counterexample(4)
    assert abs(c_hh.val_before - 18.118701998510417) < 1e-9
    assert abs(c_hh.val_after - 27.219804409588697) < 1e-9
    U17_circ, V16_circ = verify_u17_butterfly_factorization()
    assert c_hh.U_dyadic == U17_circ
    assert c_hh.V_dyadic == V16_circ

    # Also check asymptotic scaling 4 log2 k + 2/ln(2) vs 8 log2 k - 8 + 4/ln(2) + O(log(k)/k) at k = 64
    c_hh64 = build_householder_doubling_counterexample(6)
    k64 = 64
    asymp_u = (2.0 + 2.0 * (1.0 - 1.0 / k64)) * math.log2(k64) + 2.0 / math.log(2.0)
    asymp_v = 4.0 * (1.0 - 1.0 / k64) * (2.0 * math.log2(k64) - 2.0) + 4.0 / math.log(2.0)
    assert abs(c_hh64.val_before - asymp_u) < 0.08
    assert abs(c_hh64.val_after - asymp_v) < 0.30

    # 3. Rational Pythagorean m = 3 -> 2 kill
    c_rat = build_rational_entropy_counterexample()
    assert abs(c_rat.val_before - 1.873992) < 1e-5
    assert abs(c_rat.val_after - 1.885366) < 1e-5

    # 4. Exact dyadic dense O(3, Z[1/sqrt(2)]) m = 4 -> 3 kill (words of len 5 <= 7)
    c_o3 = build_dyadic_k3_entropy_counterexample()
    assert c_o3.V_dyadic is not None and c_o3.V_dyadic.sde() <= 7
    assert abs(c_o3.val_before - 3.393579) < 1e-5
    assert abs(c_o3.val_after - 3.623482) < 1e-5
    assert abs(c_o3.delta - (-0.229903)) < 1e-5


def test_3_bipartite_motifs_and_asymptotic_householder_formula() -> None:
    motifs_4 = BipartiteMotifEnumerator.enumerate_degree(4)
    motifs_6 = BipartiteMotifEnumerator.enumerate_degree(6)
    motifs_8 = BipartiteMotifEnumerator.enumerate_degree(8, up_to_transpose=True)
    assert len(motifs_4) == 1
    assert len(motifs_6) == 1
    # Degree 8 up to transpose: [8], [4, 4], [[3,1],[1,3]], [[2,2],[2,2]]
    assert len(motifs_8) == 4

    rng = random.Random(202)
    U = random_dyadic_orthogonal(3, 4, rng)
    W = random_dyadic_orthogonal(2, 2, rng)
    P_b3 = DyadicMat(np.array([[0, -1, 0], [0, 0, 1], [1, 0, 0]], dtype=object))
    Q_b3 = DyadicMat(np.array([[-1, 0, 0], [0, 0, -1], [0, 1, 0]], dtype=object))

    for g in motifs_4 + motifs_6 + motifs_8:
        assert g.is_valid()
        # Vanishing deficit on B_m
        assert abs(g.eval_deficit(P_b3)) < 1e-12
        # B_m x B_m invariance
        assert abs(g.eval_moment(P_b3 @ U @ Q_b3) - g.eval_moment(U)) < 1e-11
        # Direct-sum additivity M_G(U (+) W) == M_G(U) + M_G(W)
        assert abs(g.eval_moment(U.direct_sum(W)) - (g.eval_moment(U) + g.eval_moment(W))) < 1e-11
        # Tensor multiplicativity M_G(U (x) W) == M_G(U) * M_G(W)
        assert abs(g.eval_moment(U.kron(W)) - (g.eval_moment(U) * g.eval_moment(W))) < 1e-11

    # Verify exact asymptotic Householder limits
    m4 = BipartiteMotif("M_4", ((4,),))
    m8_u8 = BipartiteMotif("M_{8,u^8}", ((8,),))
    m8_31 = crown_31_motif(2)
    assert asymptotic_householder_deficit_diff(m4) == -3
    assert asymptotic_householder_deficit_diff(m8_u8) == -7
    assert asymptotic_householder_deficit_diff(m8_31) == -4

    for ell in (1, 2, 3, 4):
        c_ell = crown_31_motif(ell)
        expected = 1 - 3 * ell + ((-1) ** ell)
        assert asymptotic_householder_deficit_diff(c_ell) == expected
        # Richardson extrapolation 2*f(2k) - f(k) cancels O(1/k) and matches to O(1/k^2)
        val_k = householder_motif_deficit_diff_at_k(c_ell, 10000)
        val_2k = householder_motif_deficit_diff_at_k(c_ell, 20000)
        assert abs((2.0 * val_2k - val_k) - expected) < 1e-5

    # Also test a degree-12 motif with a genuine O(1) wire-0 border 2+2 split
    border_split_12 = BipartiteMotif("BorderSplit_12", ((2, 2), (4, 0), (0, 4)))
    asymp_bs = asymptotic_householder_deficit_diff(border_split_12)
    assert asymp_bs == -6
    bs_k = householder_motif_deficit_diff_at_k(border_split_12, 5000)
    bs_2k = householder_motif_deficit_diff_at_k(border_split_12, 10000)
    assert abs((2.0 * bs_2k - bs_k) - (-6.0)) < 1e-5


def test_4_lie_tangent_collapse_and_o2_sos_witness() -> None:
    # 1. Verify Lie-tangent derivative identity F_V'(0) == D Phi_V(V(E_{ji} - E_{ij}))
    c_o3 = build_dyadic_k3_entropy_counterexample()
    V3 = c_o3.V_float
    m4 = crown_31_motif(1)
    m8_31 = crown_31_motif(2)

    for phi_fn in (m4.eval_deficit, m8_31.eval_deficit, entry_shannon_entropy):
        probes = lie_tangent_obstruction_probe(phi_fn, V3, eps=1e-7)
        assert len(probes) == 3
        max_slope = max(abs(p.lift_slope) for p in probes)
        assert max_slope > 0.05, "Interior dense O(3) matrix must have nonzero Lie gradient"
        for p in probes:
            assert abs(p.f_at_zero) < 1e-12
            assert p.border_sq_max_slope < 1e-6
            assert p.abs_error < 1e-8

    # At V in O(2, Z[1/sqrt(2)]) ~= D_8, theta in {0, pi/4, pi/2} are critical points -> slope == 0
    _, o2_mats = enumerate_o2_dyadic_group()
    assert len(o2_mats) == 16
    for V2 in (o2_mats[0].to_float(), o2_mats[8].to_float()):
        probes_o2 = lie_tangent_obstruction_probe(m8_31.eval_deficit, V2, eps=1e-7)
        assert abs(probes_o2[0].lie_directional_deriv) < 1e-10
        assert abs(probes_o2[0].lift_slope) < 1e-10

    # 2. Verify exact rational Positivstellensatz / SOS witness over O(2, Z[1/sqrt(2)]) x S^1(R)
    sos_info = verify_o2_dyadic_sos_witness()
    assert sos_info["o2_matrix_count"] == 16
    assert sos_info["exact_evaluations_verified"] == 16 * 7

    # 3. Verify LP/CEGIS feasibility on O(2, Z[1/sqrt(2)]) slice vs collapse on dense O(3)
    res_o2 = cegis_motif_search(max_degree=8, regime="o2_dyadic_slice")
    assert res_o2.feasible
    assert res_o2.min_margin > 1e-4

    res_o3 = cegis_motif_search(max_degree=8, regime="full_dyadic_o3")
    assert not res_o3.feasible
    assert res_o3.min_margin < -1e-2


def test_5_bruhat_tits_fuel_gauge_and_causal_fingoi_monotonicity() -> None:
    # 0. Parity-exact ZSqrt2 valuation sanity checks
    assert ZSqrt2(0, 0).val_sqrt2() is None
    assert ZSqrt2(3, 5).val_sqrt2() == 0 and ZSqrt2(3, 5).is_dvr_unit()
    assert ZSqrt2(2, 3).val_sqrt2() == 1  # min(2*1, 2*0 + 1) == 1
    assert ZSqrt2(2, 2).val_sqrt2() == 2  # min(2*1, 2*1 + 1) == 2

    # 1. Exact agreement between O(m^3) DVR SNF and brute-force minor sde across random circuits
    rng = random.Random(303)
    for _ in range(45):
        m = rng.choice([2, 3, 4, 5])
        U = random_dyadic_orthogonal(m, rng.randint(0, 7), rng)
        exps = dvr_snf_exponents(U)
        assert exps == tuple(-v for v in reversed(exps))
        f_snf = dvr_snf_fuel(U)
        f_minor = minor_sde_fuel(U)
        assert f_snf == f_minor
        assert f_snf == sum(e for e in exps if e > 0)

    # 2. Faithfulness V_{sqrt(2)}(U) == 0 <=> U in B_m, B_m x B_m invariance, additivity, tensor law
    _, o2_mats = enumerate_o2_dyadic_group()
    for idx, M2 in enumerate(o2_mats):
        if idx < 8:
            assert dvr_snf_fuel(M2) == 0
        else:
            assert dvr_snf_fuel(M2) == 1

    H2 = DyadicMat.hadamard()
    P3 = DyadicMat(np.array([[0, -1, 0], [1, 0, 0], [0, 0, -1]], dtype=object))
    for k_gates in range(5):
        acc = P3
        for _ in range(k_gates):
            acc = H2.direct_sum(acc)
        assert dvr_snf_fuel(acc) == k_gates

    expected_tensor = [1, 2, 6, 12, 30]
    Hn = H2
    for n, exp_val in enumerate(expected_tensor, start=1):
        assert hadamard_tensor_fuel_formula(n) == exp_val
        assert dvr_snf_fuel(Hn) == exp_val
        if n < len(expected_tensor):
            Hn = Hn.kron(H2)

    # 3. Camouflage detection on U_17 vs V_16 (including S_16 symmetric minor enumeration!)
    c_hh = build_householder_doubling_counterexample(4)
    assert c_hh.U_dyadic is not None and c_hh.V_dyadic is not None
    snf_u17 = dvr_snf_exponents(c_hh.U_dyadic)
    snf_v16 = dvr_snf_exponents(c_hh.V_dyadic)
    assert snf_u17 == (-8,) + (0,) * 15 + (8,)
    assert snf_v16 == (-6,) + (0,) * 14 + (6,)
    assert dvr_snf_fuel(c_hh.U_dyadic) == 8
    assert dvr_snf_fuel(c_hh.V_dyadic) == 6
    assert householder_symmetric_minor_sde_fuel(c_hh.U_dyadic, has_wire0_border=True) == 8
    assert householder_symmetric_minor_sde_fuel(c_hh.V_dyadic, has_wire0_border=False) == 6

    # Also verify non-Archimedean survival on the two other dyadic counterexamples!
    c_l1 = build_l1_excess_counterexample()
    c_o3 = build_dyadic_k3_entropy_counterexample()
    assert c_l1.U_dyadic is not None and c_l1.V_dyadic is not None
    assert c_o3.U_dyadic is not None and c_o3.V_dyadic is not None
    assert dvr_snf_fuel(c_l1.U_dyadic) >= dvr_snf_fuel(c_l1.V_dyadic)
    assert dvr_snf_fuel(c_o3.U_dyadic) >= dvr_snf_fuel(c_o3.V_dyadic)

    # 4. Zero violations across 540 random multi-wire causal FinGoI contractions!
    samples = sample_causal_fingoi_contractions(num_samples=540, seed=20261206)
    assert len(samples) == 540
    max_nilp = max(s.nilpotency_steps for s in samples)
    assert max_nilp >= 3, "Must exercise multi-hop causal feedback paths"
    violations = [s for s in samples if s.fuel_after > s.fuel_before]
    assert len(violations) == 0
