"""Comprehensive verification suite for oriented multiway rewriting, Squier homology,
Z3 cohomology, exact DyadicMat multiway quantum walks, and operator Schmidt rank.
"""

from __future__ import annotations

import math
import sys
from pathlib import Path
import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))

from pvp_core.dyadic import Dyadic, DyadicMat
import pvp_core.multiway_squier as ms


def test_knuth_bendix_completion_and_confluence() -> None:
    """Verify automated shortlex Knuth-Bendix completion on both length-reducing and
    length-preserving non-confluent systems."""
    # 1. Length-reducing Z2 semigroup
    z2_r0 = ms.srs_z2_nonconfluent()
    assert not z2_r0.is_locally_confluent()
    assert z2_r0.normal_forms("aaaa") == ["b", "bb"]

    z2_kb = ms.knuth_bendix_complete(z2_r0)
    assert z2_kb.is_locally_confluent()
    assert {(r.lhs, r.rhs) for r in z2_kb.rules} == {
        ("aa", "b"),
        ("ab", "a"),
        ("ba", "a"),
        ("bb", "b"),
    }
    # Every non-empty binary word reduces uniquely to parity of 'a'
    for w in ("a", "b", "aa", "ab", "ba", "aaa", "aaaa", "aabba", "bababa"):
        nfs = z2_kb.normal_forms(w)
        expected = "a" if (w.count("a") % 2 == 1) else "b"
        assert nfs == [expected], f"Expected {[expected]} for {w}, got {nfs}"

    # 2. Length-preserving 2-symbol system
    lp_r0 = ms.srs_lp_nonconfluent()
    assert not lp_r0.is_locally_confluent()
    assert lp_r0.normal_forms("bbb") == ["aaa", "aab"]

    lp_kb = ms.knuth_bendix_complete(lp_r0)
    assert lp_kb.is_locally_confluent()
    assert {(r.lhs, r.rhs) for r in lp_kb.rules} == {
        ("ba", "aa"),
        ("bb", "aa"),
        ("aab", "aaa"),
    }
    for w in ("bbb", "bbbb", "bbbbb", "baba", "abbb"):
        assert lp_kb.normal_forms(w) == ["a" * len(w)]


def test_system1_confluent_2coherent_sorting_and_permutohedron() -> None:
    """System 1: Bubble-sort / permutohedron systems are confluent (beta_1=0) and
    uniformly 2-coherent (all 4 uniform (eps_crit, eps_peif) flat in H^2), yet exhibit
    exact destructive path interference under non-trivial flat curvature and a per-rule
    Zamolodchikov Peiffer parity obstruction on the 3-permutohedron S_4."""
    # Sort2 on bbbaaa: 3-cube Squier 2-sphere (beta_2 = 1), all 4 uniform signs flat
    cpx_s2 = ms.srs_sort(2).build_squier_complex(["bbbaaa"])
    assert cpx_s2.betti_numbers() == (1, 0, 1)
    assert cpx_s2.uniform_obstruction_rank()[0] == 0
    cls_s2 = ms.z3_classify_uniform_orientations(cpx_s2)
    assert all(res.is_flat for res in cls_s2.values())
    # Flat (+1, -1) fermionic Peiffer squares completely annihilate all 42 paths -> 0!
    pf_s2_triv = ms.analyze_path_flip_laplacian(cpx_s2, "bbbaaa", cpx_s2.uniform_cell_signs(+1, +1))
    pf_s2_peif = ms.analyze_path_flip_laplacian(cpx_s2, "bbbaaa", cpx_s2.uniform_cell_signs(+1, -1))
    assert pf_s2_triv.is_flat and pf_s2_triv.signed_path_sum == 42
    assert pf_s2_peif.is_flat and pf_s2_peif.signed_path_sum == 0

    # Sort4 on dcba: exact 3-permutohedron (24 vertices, 36 edges, 14 faces = 8 hex + 6 sq)
    cpx_s4 = ms.srs_sort(4).build_squier_complex(["dcba"])
    assert (len(cpx_s4.verts), len(cpx_s4.edges), len(cpx_s4.cells2)) == (24, 36, 14)
    assert cpx_s4.betti_numbers() == (1, 0, 1)
    assert cpx_s4.uniform_obstruction_rank()[0] == 0
    cls_s4 = ms.z3_classify_uniform_orientations(cpx_s4)
    assert all(res.is_flat for res in cls_s4.values())
    # Check exact signed path sums on the 16 reduced expressions of w_0 in S_4
    pf_s4_pp = ms.analyze_path_flip_laplacian(cpx_s4, "dcba", cpx_s4.uniform_cell_signs(+1, +1))
    pf_s4_mp = ms.analyze_path_flip_laplacian(cpx_s4, "dcba", cpx_s4.uniform_cell_signs(-1, +1))
    pf_s4_pm = ms.analyze_path_flip_laplacian(cpx_s4, "dcba", cpx_s4.uniform_cell_signs(+1, -1))
    assert pf_s4_pp.signed_path_sum == 16
    assert abs(pf_s4_mp.signed_path_sum) == 8  # 50% cancellation from antisymmetric Yang-Baxter
    assert pf_s4_pm.signed_path_sum == 0      # 100% cancellation from fermionic Peiffer squares

    # Breaking per-rule-pair Peiffer symmetry on the 3-permutohedron yields a 14-face MUS sphere!
    _, _, pivs_s4 = cpx_s4.obstruction_equations()
    assert len(pivs_s4) == 1
    broken = [-1 if (c.kind == "peiffer" and c.cell_type == (0, 5)) else +1 for c in cpx_s4.cells2]
    z_broken = ms.z3_check_2cocycle_flatness(cpx_s4, broken)
    assert not z_broken.is_flat
    assert len(z_broken.frustrated_sphere_indices) == 14
    pf_broken = ms.analyze_path_flip_laplacian(cpx_s4, "dcba", broken)
    assert not pf_broken.is_flat and pf_broken.lambda_min > 0.04


def test_system2_confluent_frustrated_squier_spheres_and_rigidity() -> None:
    """System 2: Globally confluent O(|w|) systems (Idemp and CommIdemp) exhibit non-trivial
    Squier 2-sphere cohomology obstructions, Z3 MUS 2-spheres, strictly positive path-flip
    Laplacian frustration gaps, and total 2-parameter rigidity on CommIdemp(bbbbaa)."""
    # 1. Idemp {aa -> a}: exact Betti formula beta_2(a^n) = C(n-1, 3) and CRIT XOR PEIF == 0
    idemp = ms.srs_idempotent()
    for n in (3, 4, 5, 6):
        w = "a" * n
        assert idemp.normal_forms(w) == ["a"]
        cpx = idemp.build_squier_complex([w])
        expected_b2 = math.comb(n - 1, 3)
        assert cpx.betti_numbers() == (1, 0, expected_b2)
        if n >= 4:
            rk, eqs = cpx.uniform_obstruction_rank()
            assert rk == 1 and eqs == ["CRIT XOR PEIF == 0"]
            cls = ms.z3_classify_uniform_orientations(cpx)
            assert cls[(+1, +1)].is_flat and cls[(-1, -1)].is_flat
            assert not cls[(-1, +1)].is_flat and not cls[(+1, -1)].is_flat
            # Minimal frustrated Squier 2-sphere at aaaa has size 4 (3 critical + 1 Peiffer)
            assert len(cls[(-1, +1)].frustrated_sphere_indices) == 4
            if n <= 5:
                pf_frust = ms.analyze_path_flip_laplacian(cpx, w, cpx.uniform_cell_signs(-1, +1))
                pf_flat = ms.analyze_path_flip_laplacian(cpx, w, cpx.uniform_cell_signs(-1, -1))
                assert not pf_frust.is_flat and pf_frust.lambda_min > 0.4
                assert pf_flat.is_flat and pf_flat.signed_path_sum == 0
                # Cross-check Z3 gauge DP matches Laplacian path sum
                g = cls[(-1, -1)].edge_gauge
                dp = ms.signed_path_integral_dp(idemp, w, lambda u, p, r, v, g=g: g[(u, p, r, v)])
                assert dp == {"a": 0}

    # 2. CommIdemp {aa->a, bb->b, ba->ab}: phase transition to total cohomological rigidity
    cidemp = ms.srs_comm_idempotent()
    assert cidemp.is_locally_confluent()
    cpx_bbaa = cidemp.build_squier_complex(["bbaa"])
    assert cpx_bbaa.betti_numbers() == (1, 0, 1)
    assert cpx_bbaa.uniform_obstruction_rank() == (1, ["PEIF == 0"])
    cls_bbaa = ms.z3_classify_uniform_orientations(cpx_bbaa)
    assert cls_bbaa[(-1, +1)].is_flat
    assert not cls_bbaa[(+1, -1)].is_flat and not cls_bbaa[(-1, -1)].is_flat

    # On bbbbaa, BOTH S_{bbaa} (PEIF==0) and S_{bbbb} (CRIT XOR PEIF==0) fire -> 2/2 rigidity!
    cpx_bbbbaa = cidemp.build_squier_complex(["bbbbaa"])
    assert cpx_bbbbaa.betti_numbers()[1] == 0
    assert cpx_bbbbaa.uniform_obstruction_rank() == (2, ["CRIT == 0", "PEIF == 0"])
    cls_bbbbaa = ms.z3_classify_uniform_orientations(cpx_bbbbaa)
    assert cls_bbbbaa[(+1, +1)].is_flat
    for pair in [(-1, +1), (+1, -1), (-1, -1)]:
        assert not cls_bbbbaa[pair].is_flat
        assert cls_bbbbaa[pair].frustrated_sphere_indices is not None


def test_model_b1_exact_dyadic_walks_gauge_and_h1_surgery() -> None:
    """Model B1: Exact DyadicMat coined multiway walks verify:
    1. Exact orthogonality U^T U = I over Z[1/sqrt(2)].
    2. Exact vertex-gauge invariance U_{phi'} = D_psi U_phi D_psi on confluent slices.
    3. Aharonov-Bohm diamond flux interference when delta^1(phi) = eps != +1.
    4. Knuth-Bendix H^1 surgery: non-confluent Z2_R0(aaaa) supports curvature-free H^1
       Aharonov-Bohm holonomy (beta_1=1); Z2_KB kills H^1 (beta_1=0) while birthing H_2 (beta_2=1).
    """
    # 1. Sort3(cba) Yang-Baxter hexagon: gauge invariance vs AB flux
    cpx_cba = ms.srs_sort(3).build_squier_complex(["cba"])
    U0, p0, e0 = ms.walk_nf_probabilities_and_echo(cpx_cba, None, "cba", ["abc"], steps=8)
    assert U0.is_orthogonal()
    _, v_darts = ms.coined_multiway_walk(cpx_cba, None)
    psi = {v: (-1 if v in ("bca", "cab") else 1) for v in cpx_cba.verts}
    phi_gauge = {e: psi[e[0]] * psi[e[3]] for e in cpx_cba.edges}
    Ug, pg, eg = ms.walk_nf_probabilities_and_echo(cpx_cba, phi_gauge, "cba", ["abc"], steps=8)
    D_psi = ms.vertex_gauge_matrix(cpx_cba, v_darts, psi)
    assert Ug == (D_psi @ U0 @ D_psi)
    assert p0 == pg and e0 == eg

    # Non-trivial AB flux eps(hexagon) = -1 via Z3 gauge
    z_flux = ms.z3_check_2cocycle_flatness(cpx_cba, [-1])
    assert z_flux.is_flat
    Uf, pf, ef = ms.walk_nf_probabilities_and_echo(cpx_cba, z_flux.edge_gauge, "cba", ["abc"], steps=8)
    assert Uf.is_orthogonal()
    # Exact Dyadic separation at t=5: P_5(abc) jumps from 9/16 to 13/16!
    assert p0[4] == Dyadic(9, 0, 4)
    assert pf[4] == Dyadic(13, 0, 4)
    assert e0[4] == Dyadic(-1, 0, 3)  # 1 - 2*(9/16) = -1/8
    assert ef[4] == Dyadic(-5, 0, 3)  # 1 - 2*(13/16) = -5/8

    # 2. Idemp(aaaa): exact destructive trapping under (+1,+1) lifted by flat (-1,-1) curvature
    cpx_a4 = ms.srs_idempotent().build_squier_complex(["aaaa"])
    z_a4_mm = ms.z3_check_2cocycle_flatness(cpx_a4, cpx_a4.uniform_cell_signs(-1, -1))
    assert z_a4_mm.is_flat
    _, pa4_pp, _ = ms.walk_nf_probabilities_and_echo(cpx_a4, None, "aaaa", ["a"], steps=6)
    _, pa4_mm, _ = ms.walk_nf_probabilities_and_echo(cpx_a4, z_a4_mm.edge_gauge, "aaaa", ["a"], steps=6)
    assert all(p == Dyadic.zero() for p in pa4_pp)
    assert pa4_mm[4] == Dyadic(1, 0, 3)  # Exact 1/8 at t=5!

    # 3. Knuth-Bendix H^1 -> H^2 surgery on Z2_R0 vs Z2_KB
    z2_r0 = ms.srs_z2_nonconfluent()
    z2_kb = ms.knuth_bendix_complete(z2_r0)
    cpx_z0 = z2_r0.build_squier_complex(["aaaa"])
    cpx_zkb = z2_kb.build_squier_complex(["aaaa"])
    assert cpx_z0.betti_numbers() == (1, 1, 0)
    assert cpx_zkb.betti_numbers() == (1, 0, 1)

    phi_h1 = ms.z3_synthesize_h1_holonomy(cpx_z0)
    assert phi_h1 is not None
    assert ms.z3_synthesize_h1_holonomy(cpx_zkb) is None

    nfs_z0 = z2_r0.normal_forms("aaaa")
    _, pz0_triv, _ = ms.walk_nf_probabilities_and_echo(cpx_z0, None, "aaaa", nfs_z0, steps=6)
    _, pz0_h1, _ = ms.walk_nf_probabilities_and_echo(cpx_z0, phi_h1, "aaaa", nfs_z0, steps=6)
    assert pz0_triv != pz0_h1
    assert abs(pz0_h1[3].to_float() - pz0_triv[3].to_float()) > 0.3


def test_model_b2_1d_vs_2d_confluent_operator_schmidt_separation() -> None:
    """Model B2: On 100% globally confluent rewrite systems (Sort2 and R_par):
    1. 1D det=+1 (matchgate R_{pi/4}) collapses Echo(Z0) operator Schmidt rank to O(1)=4.
    2. Flipping a single local sign to det=-1 (Hadamard H) drives Echo(Z0) rank to 4^{n/2}.
    3. Moving the EXACT SAME confluent R_par + det=+1 matchgate onto a 2D confluent grid
       (R_par2D) breaks 1D Jordan-Wigner locality and drives Echo(Z0) rank exponentially up!
    """
    # 1. Exhaustive 2D confluence proof for R_par2D
    assert ms.verify_grid2d_parity_confluence(2, 2)
    assert ms.verify_grid2d_parity_confluence(2, 3)
    assert ms.verify_grid2d_parity_confluence(2, 4)

    # 2. Exact DyadicMat 1D separation on Sort2 and R_par for n=4, 6
    for srs in (ms.srs_sort(2), ms.srs_parity_sort()):
        for n in (4, 6):
            Z0 = DyadicMat.embed_gate(DyadicMat.pauli_z(), n, [0])
            Up = ms.srs_circuit_sweep_dyadic(srs, n, det_sign=+1)
            Um = ms.srs_circuit_sweep_dyadic(srs, n, det_sign=-1)
            assert Up.is_orthogonal() and Um.is_orthogonal()
            Up_t = Up.pow(n)
            Um_t = Um.pow(n)
            rk_p, _, _ = ms.operator_schmidt_stats(Up_t.T @ Z0 @ Up_t, list(range(n // 2)), n)
            rk_m, _, _ = ms.operator_schmidt_stats(Um_t.T @ Z0 @ Um_t, list(range(n // 2)), n)
            assert rk_p == 4, f"Expected O(1)=4 matchgate echo rank on {srs.name} n={n}, got {rk_p}"
            if n == 6:
                assert rk_m == 64, f"Expected maximal 4^(n/2)=64 rank on {srs.name} n=6, got {rk_m}"

    # 3. 2D confluent grid R_par2D with det=+1 matchgate explodes past O(1)=4!
    U23 = ms.grid2d_parity_sweep_dyadic(2, 3, det_sign=+1)
    assert U23.is_orthogonal()
    U23_t = U23.pow(6)
    Z0_6 = DyadicMat.embed_gate(DyadicMat.pauli_z(), 6, [0])
    rk23, ent23, _ = ms.operator_schmidt_stats(U23_t.T @ Z0_6 @ U23_t, [0, 3], 6)
    assert rk23 == 16 and ent23 > 3.9  # Maximal 4^2 = 16 across 2|4 spatial cut!

    U24 = ms.grid2d_parity_sweep_float(2, 4, det_sign=+1)
    U24_t = np.linalg.matrix_power(U24, 8)
    Z0_8 = DyadicMat.embed_gate(DyadicMat.pauli_z(), 8, [0]).to_float()
    rk24, ent24, _ = ms.operator_schmidt_stats(U24_t.T @ Z0_8 @ U24_t, [0, 1, 4, 5], 8)
    assert rk24 >= 240 and ent24 > 7.0  # Near-maximal 240/256 even with det=+1 matchgates!


def test_system3_knuth_bendix_operator_entanglement_and_hankel_ranks() -> None:
    """System 3: Knuth-Bendix completion on LP_R0 -> LP_R0_KB achieves 100% confluence
    (collapsing all words of length >= 3 to a single classical normal form a^n) while
    simultaneously creating total H^2 rigidity, jumping boundary Echo(Z0) Schmidt rank from
    4 -> 64 (det=-1, n=6), and exploding Hankel path-integral rank from linear to 2^{n/2}-1."""
    lp_r0 = ms.srs_lp_nonconfluent()
    lp_kb = ms.knuth_bendix_complete(lp_r0)

    # Homological birth of Squier 2-spheres + total rigidity
    assert lp_r0.build_squier_complex(["bbbb"]).betti_numbers()[2] == 0
    cpx_kb5 = lp_kb.build_squier_complex(["bbbbb"])
    assert cpx_kb5.betti_numbers() == (1, 0, 7)
    assert cpx_kb5.uniform_obstruction_rank() == (2, ["CRIT == 0", "PEIF == 0"])

    # Unitary Echo(Z0) rank jumps 4 -> 64 at n=6 (det=-1) upon Knuth-Bendix completion!
    Z0 = DyadicMat.embed_gate(DyadicMat.pauli_z(), 6, [0])
    U_r0 = ms.srs_circuit_sweep_dyadic(lp_r0, 6, det_sign=-1).pow(6)
    U_kb = ms.srs_circuit_sweep_dyadic(lp_kb, 6, det_sign=-1).pow(6)
    rk_r0, ent_r0, _ = ms.operator_schmidt_stats(U_r0.T @ Z0 @ U_r0, [0, 1, 2], 6)
    rk_kb, ent_kb, _ = ms.operator_schmidt_stats(U_kb.T @ Z0 @ U_kb, [0, 1, 2], 6)
    assert rk_r0 == 4 and rk_kb == 64
    assert ent_kb > ent_r0 + 3.0

    # Hankel transfer-matrix rank contrast across KB pairs
    st_r0 = ms.hankel_transfer_ranks(lp_r0, half_len=4)
    st_kb = ms.hankel_transfer_ranks(lp_kb, half_len=4)
    assert st_r0.num_multi_nf_words == 32 and st_kb.num_multi_nf_words == 0
    assert st_kb.classical_mn_classes == 1
    assert st_kb.unsigned_path_rank == 15 and st_r0.unsigned_path_rank == 5
    assert st_kb.signed_path_rank == 15 and st_r0.signed_path_rank == 9

    # Contrast with Z2_KB where symmetric all-pair completion collapses unsigned rank to 1
    # and flat (-1)^pos edge phase annihilates 100% of strings (256/256 exact zeros!)
    z2_kb = ms.knuth_bendix_complete(ms.srs_z2_nonconfluent())
    st_z2 = ms.hankel_transfer_ranks(z2_kb, half_len=4)
    assert st_z2.classical_mn_classes == 2
    assert st_z2.unsigned_path_rank == 1
    assert st_z2.signed_path_rank == 0 and st_z2.signed_exact_zeros == 256


if __name__ == "__main__":
    test_knuth_bendix_completion_and_confluence()
    test_system1_confluent_2coherent_sorting_and_permutohedron()
    test_system2_confluent_frustrated_squier_spheres_and_rigidity()
    test_model_b1_exact_dyadic_walks_gauge_and_h1_surgery()
    test_model_b2_1d_vs_2d_confluent_operator_schmidt_separation()
    test_system3_knuth_bendix_operator_entanglement_and_hankel_ranks()
    print("ALL MULTIWAY_SQUIER VERIFICATION TESTS PASSED!")
