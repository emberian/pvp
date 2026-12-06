"""Verification suite for Sporadic Re-Entrant Complexity (TL_n, r=3..7) & Fock-Space Mesoscopic Physics."""

import cmath
import math
import sys
from pathlib import Path
import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))

from pvp_core.dyadic import DyadicMat
from pvp_core.tl_fib import FibonacciRep
from pvp_core.qlsp_chebyshev import (
    build_bipartite_expander_qlsp,
    build_frustrated_local_hamiltonian,
    chebyshev_state_truncated,
    cks_odd_chebyshev_coeffs,
)
from pvp_core.sporadic_physics import (
    DynkinPathRep,
    QutritPhaseSpace,
    R_GOE,
    R_GUE,
    R_POISSON,
    adjacent_gap_ratio,
    adjoint_spectral_gap,
    build_anderson_pauli_qlsp,
    build_toffoli_matrix,
    continuous_lie_algebra_dim,
    evaluate_covariant_triple_island,
    measure_fock_spectral_regime,
    projective_element_order,
    projective_group_order,
    run_cooperon_flux_probe,
    run_hamiltonian_cooperon_echo,
    sample_frame_potentials,
    single_qubit_clifford_frame_branching,
    state_ipr,
    symplectic_group_orders_f3,
    verify_r6_qutrit_clifford_collapse,
)


def test_dynkin_path_rep_axioms_and_fibonacci_match() -> None:
    """Verify exact TL_n(delta_r)/<JW_{r-1}> & Artin braid axioms across r = 3, 4, 5, 6, 7
    and bit-for-bit agreement with FibonacciRep at r = 5.
    """
    for r in (3, 4, 5, 6, 7):
        for n in (4, 6):
            rep = DynkinPathRep(r=r, n=n)
            # A_r^2 + A_r^{-2} == -delta_r
            assert abs((rep.kauffman_A**2 + rep.kauffman_A_inv**2) + rep.delta) < 1e-13
            res = rep.verify_axioms()
            for key, err in res.items():
                assert err < 1e-12, f"Axiom {key} failed at r={r}, n={n}: err={err}"

    # Bit-for-bit match with FibonacciRep at r = 5
    for n in (4, 6):
        fib = FibonacciRep(n)
        dyn = DynkinPathRep(r=5, n=n)
        assert dyn.walks == fib.walks
        assert np.allclose(dyn.weights, fib.weights, atol=1e-14)
        for e1, e2 in zip(dyn.e_mats, fib.e_mats):
            assert np.allclose(e1, e2, atol=1e-14)
        for s1, s2 in zip(dyn.sigma_mats, fib.sigma_mats):
            assert np.allclose(s1, s2, atol=1e-14)

    # Exact 3^m qutrit sector dimension miracle at r = 6: dim V_{2m+2, 2} == 3^m
    for m in (0, 1, 2, 3, 4):
        rep6 = DynkinPathRep(r=6, n=2 * m + 2)
        assert rep6.sector_dims()[2] == 3**m
        assert rep6.sector_dims()[0] == (3**m + 1) // 2
        if m >= 1:
            assert rep6.sector_dims()[4] == (3**m - 1) // 2


def test_sporadic_reentrant_group_orders_and_lie_algebras() -> None:
    """Verify non-monotone P / P / BQP / P / BQP sequence across r = 3, 4, 5, 6, 7:
      - Projective group orders on n = 3, 4:
          r=3: 1; r=4: 24 (S_4); r=5: INF; r=6: 12 (A_4) & 216 (PCl_1(3)); r=7: INF!
      - Generator projective orders: 1, 4, 10, 3, 14.
      - Single-word witness sigma_0 * sigma_1^{-1}: finite at r=3,4,6; infinite at r=5,7!
      - Continuous Lie algebra at n=8: r=4 collapses to so(8) (dim 28 < 63),
        whereas r=6 has FULL su(3^m) (dim 8/8 at n=4, 80/80 at n=6) yet locks discretely!
    """
    expected_gen_orders = {3: 1, 4: 4, 5: 10, 6: 3, 7: 14}
    for r, exp_ord in expected_gen_orders.items():
        rep4 = DynkinPathRep(r=r, n=4)
        v = 0 if r in (3, 4) else 2
        sf, _ = rep4.sector_sigma_mats(v)
        assert projective_element_order(sf[0], max_order=50) == exp_ord

        # Witness word sigma_0 * sigma_1^{-1}
        w_ord = projective_element_order(sf[0] @ sf[1].conj().T, max_order=200)
        if r in (3, 4, 6):
            assert w_ord in (1, 3, 4)
        else:
            assert w_ord is None  # irrational eigenphase -> infinite projective order

    # Exact projective image orders in PSU(V_{n, v})
    assert projective_group_order(DynkinPathRep(3, 4).sector_sigma_mats(0)[0], limit=100) == 1
    assert projective_group_order(DynkinPathRep(4, 3).sector_sigma_mats(1)[0], limit=100) == 24
    assert projective_group_order(DynkinPathRep(4, 4).sector_sigma_mats(0)[0], limit=100) == 24
    assert projective_group_order(DynkinPathRep(5, 3).sector_sigma_mats(1)[0], limit=1500) is None
    assert projective_group_order(DynkinPathRep(5, 4).sector_sigma_mats(2)[0], limit=1500) is None
    assert projective_group_order(DynkinPathRep(6, 3).sector_sigma_mats(1)[0], limit=100) == 12
    assert projective_group_order(DynkinPathRep(6, 4).sector_sigma_mats(0)[0], limit=100) == 12
    assert projective_group_order(DynkinPathRep(6, 4).sector_sigma_mats(2)[0], limit=500) == 216
    assert projective_group_order(DynkinPathRep(7, 3).sector_sigma_mats(1)[0], limit=1500) is None
    assert projective_group_order(DynkinPathRep(7, 4).sector_sigma_mats(2)[0], limit=1500) is None

    # Continuous Lie algebra contrast: r=4 collapses to so(8) (28 < 63), r=6 is full su(d) (8, 80)
    assert continuous_lie_algebra_dim(DynkinPathRep(4, 8).sector_e_mats(0)) == 28
    assert continuous_lie_algebra_dim(DynkinPathRep(6, 4).sector_e_mats(2)) == 8
    assert continuous_lie_algebra_dim(DynkinPathRep(6, 6).sector_e_mats(2)) == 80
    assert continuous_lie_algebra_dim(DynkinPathRep(5, 4).sector_e_mats(2)) == 8
    assert continuous_lie_algebra_dim(DynkinPathRep(7, 4).sector_e_mats(2)) == 8

    # Strictly positive 1-design adjoint spectral gap on irreducible sectors for r = 4, 5, 6, 7
    for r in (4, 5, 6, 7):
        rep6 = DynkinPathRep(r=r, n=6)
        v = 0 if r == 4 else 2
        sf, si = rep6.sector_sigma_mats(v)
        gap = adjoint_spectral_gap(sf, si)
        assert gap > 0.05, f"Expected positive 1-design gap at r={r}, got {gap}"


def test_frame_potentials_2design_camouflage_and_34design_separation() -> None:
    """Verify Haar frame potentials (F_2, F_3, F_4) at n = 8:
      - r = 4 (d = 8, Spin(8)): fails even 2-design (F_2 ~= 3 > 2, F_3 > 10).
      - r = 5 (d = 21) & r = 7 (d = 28): match Haar 2-, 3-, 4-design (F_2 ~= 2, F_3 ~= 6, F_4 ~= 24).
      - r = 6 (d = 27, Cl_3(3)): camouflages as a 2-design (F_2 ~= 2), yet FAILS 3- & 4-design
        (F_3 > 7.2 toward 8, F_4 > 50 toward 80)!
    """
    rep4 = DynkinPathRep(4, 8)
    fp4 = sample_frame_potentials(*rep4.sector_sigma_mats(0), r=4, n=8, v_end=0, n_samples=180, word_len=160, seed=11)
    assert 2.6 < fp4.f2 < 3.4
    assert fp4.f3 > 11.0

    rep5 = DynkinPathRep(5, 8)
    fp5 = sample_frame_potentials(*rep5.sector_sigma_mats(2), r=5, n=8, v_end=2, n_samples=180, word_len=160, seed=12)
    assert 1.80 < fp5.f2 < 2.20
    assert 5.0 < fp5.f3 < 7.0
    assert 17.0 < fp5.f4 < 33.0

    rep6 = DynkinPathRep(6, 8)
    fp6 = sample_frame_potentials(*rep6.sector_sigma_mats(2), r=6, n=8, v_end=2, n_samples=240, word_len=450, seed=13)
    assert 1.80 < fp6.f2 < 2.25   # exact 2-design camouflage!
    assert fp6.f3 > 7.1           # breaks 3-design (theoretical Cl_3(3) = 8 vs Haar 6)
    assert fp6.f4 > 50.0          # breaks 4-design (theoretical Cl_3(3) = 80 vs Haar 24)

    rep7 = DynkinPathRep(7, 8)
    fp7 = sample_frame_potentials(*rep7.sector_sigma_mats(2), r=7, n=8, v_end=2, n_samples=180, word_len=160, seed=14)
    assert 1.80 < fp7.f2 < 2.20
    assert 5.0 < fp7.f3 < 7.0
    assert 17.0 < fp7.f4 < 33.0


def test_r6_qutrit_gross_wigner_and_symplectic_collapse() -> None:
    """Prove explicit unitary isomorphism V_{2m+2, 2} <-> (C^3)^{otimes m} for m = 1, 2, 3 (n = 4, 6, 8):
      1. Exact intertwiner (< 1e-13) mapping Dynkin e_i, sigma_i -> qutrit Potts/Clifford generators,
      2. Exact affine symplectic Sp(2m, F_3) Gross Wigner permutation for EVERY generator,
      3. Zero qutrit stabilizer magic M_2^{(3)} == 0 & zero Gross Wigner negativity on random braids,
      4. Exact surjection onto PCl_1(3) (order 216) and Sp(4, F_3) (order 51,840, full translation span 4),
      5. Real rejection check: a non-Clifford qutrit magic gate T_3 and r=5/r=7 braids on dim=3
         produce STRICTLY POSITIVE magic M_2^{(3)} > 0 and Gross Wigner negativity > 0!
    """
    for m in (1, 2, 3):
        iso = verify_r6_qutrit_clifford_collapse(
            m=m, n_random_braids=6 if m == 3 else 12, braid_len=25, seed=100 + m
        )
        assert iso.dim == 3**m
        assert iso.unitarity_err < 1e-13
        assert iso.max_e_err < 1e-13
        assert iso.max_sigma_err < 1e-13
        assert iso.max_wigner_perm_err < 1e-12
        assert iso.all_affine_symplectic is True
        assert iso.max_generator_magic_m2 == 0.0
        assert iso.max_random_braid_magic_m2 == 0.0
        assert iso.max_random_braid_wigner_negativity == 0.0

        if m == 1:
            ords = symplectic_group_orders_f3(iso.symplectic_gens, compute_affine=True)
            assert ords["linear_order"] == 24      # |Sp(2, F_3)| = 24
            assert ords["affine_order"] == 216     # |F_3^2 x| Sp(2, F_3)| = |PCl_1(3)| = 216
            assert ords["translation_orbit_dim_f3"] == 2
        elif m == 2:
            ords = symplectic_group_orders_f3(iso.symplectic_gens, compute_affine=False)
            assert ords["linear_order"] == 51840   # |Sp(4, F_3)| = 51,840
            assert ords["translation_orbit_dim_f3"] == 4  # full F_3^4 => |Im| = 81 * 51840 = 4,199,040

    # Real rejection path: non-Clifford qutrit T_3 gate and r=5 / r=7 braids on d=3 break Gross positivity!
    qps1 = QutritPhaseSpace(1)
    T3 = np.diag([1.0, cmath.exp(2j * math.pi / 9.0), cmath.exp(-2j * math.pi / 9.0)])
    assert qps1.channel_magic_m2(T3) > 0.25
    plus3 = np.ones(3, dtype=np.complex128) / math.sqrt(3.0)
    assert qps1.wigner_negativity(plus3) == 0.0
    assert qps1.wigner_negativity(T3 @ plus3) > 0.10

    # Compare r = 5, 7 on the SAME 3D sector V_{4, 2} mapped via r=6 intertwiner
    iso1 = verify_r6_qutrit_clifford_collapse(m=1, n_random_braids=4, braid_len=10, seed=1)
    U1 = iso1.intertwiner
    for r_univ in (5, 7):
        rep_u = DynkinPathRep(r=r_univ, n=4)
        B_u = rep_u.eval_braid_sector([1, -2, 1, 3, -2, 1], v_end=2)
        Bq_u = U1 @ B_u @ U1.conj().T
        assert qps1.channel_magic_m2(Bq_u) > 0.15


def test_fock_space_anderson_goe_gue_and_qlsp_bridge() -> None:
    """Verify Fock-space spectral transition Poisson -> GOE -> GUE (under plaquette magnetic flux)
    and its direct link to Chebyshev top-M solvability in qlsp_chebyshev.py.
    """
    loc = measure_fock_spectral_regime("Anderson", 8, disorder_W=8.0, hopping_Gamma=0.15, flux=0.0, seeds=range(6))
    goe = measure_fock_spectral_regime("Ergodic GOE", 8, disorder_W=1.0, hopping_Gamma=1.2, flux=0.0, seeds=range(6))
    gue = measure_fock_spectral_regime("Ergodic GUE", 8, disorder_W=1.0, hopping_Gamma=1.2, flux=0.7, seeds=range(6))

    assert abs(loc.mean_gap_ratio - R_POISSON) < 0.04
    assert loc.mean_mid_ipr > 0.70

    assert abs(goe.mean_gap_ratio - R_GOE) < 0.03
    assert goe.mean_mid_ipr < 0.03

    assert abs(gue.mean_gap_ratio - R_GUE) < 0.03
    assert gue.mean_gap_ratio > goe.mean_gap_ratio + 0.04
    assert gue.mean_mid_ipr < 0.02

    # Direct bridge to qlsp_chebyshev.py sparse top-M Chebyshev truncation
    odd_c, _ = cks_odd_chebyshev_coeffs(kappa=8.0, eps=1e-3)
    A_and = build_anderson_pauli_qlsp(8, kappa=8.0, disorder_W=6.0, hopping_Gamma=0.15, seed=1)
    A_loc = build_frustrated_local_hamiltonian(8, kappa=8.0, seed=1)
    A_exp = build_bipartite_expander_qlsp(8, kappa=8.0, degree=12, seed=1)

    errs = {}
    sol_iprs = {}
    for label, A in [("anderson", A_and), ("frustrated", A_loc), ("expander", A_exp)]:
        exact_00, _, _ = A.exact_inverse_00()
        e0 = np.zeros(1 << 8); e0[0] = 1.0
        sol = np.linalg.solve(A.to_dense(), e0)
        sol_iprs[label] = state_ipr(sol)
        res = chebyshev_state_truncated(A, odd_c, max_states=32)
        errs[label] = abs(res.estimate - exact_00) / abs(exact_00)

    assert sol_iprs["anderson"] > 0.95 and errs["anderson"] < 0.005
    assert sol_iprs["frustrated"] > 0.70 and errs["frustrated"] < 0.08
    assert sol_iprs["expander"] < 0.20 and errs["expander"] > 0.25


def test_cooperon_magnetic_flux_echo_suppression_vs_localization() -> None:
    """Verify synthetic magnetic-flux Cooperon test on n = 8, 10 qubits:
      - At theta = 0: ALL three regimes have exact echo 1.0000 (TRS intact, U^T U = I).
      - As theta sweeps [0, 0.3]:
          * chaotic_toffoli_h collapses exponentially down to O(2^{-n}) Drude floor,
          * anderson_localized stays flux-insensitive on an O(1) plateau (> 0.65),
          * classical_toffoli remains identically 1.0000 for all theta.
      - Verify diffusive depth scaling: deeper circuits (T=24) decay strictly faster than shallow (T=6).
      - Verify continuous-time Hamiltonian plaquette-flux Cooperon echo behaves identically!
    """
    thetas = (0.0, 0.02, 0.05, 0.10, 0.15, 0.20, 0.30)
    for n in (8, 10):
        c_chaos = run_cooperon_flux_probe(n, depth=12, mode="chaotic_toffoli_h", thetas=thetas, seeds=range(6))
        c_loc = run_cooperon_flux_probe(n, depth=12, mode="anderson_localized", thetas=thetas, seeds=range(6))
        c_cls = run_cooperon_flux_probe(n, depth=12, mode="classical_toffoli", thetas=thetas, seeds=range(6))

        assert abs(c_chaos.mean_echo_probs[0] - 1.0) < 1e-12
        assert abs(c_loc.mean_echo_probs[0] - 1.0) < 1e-12
        assert abs(c_cls.mean_echo_probs[0] - 1.0) < 1e-12

        # Sharp exponential collapse to O(2^{-n}) floor in chaotic regime
        assert c_chaos.mean_echo_probs[-1] < 0.03
        assert c_chaos.mean_echo_probs[2] < 0.65  # already below 0.65 at theta=0.05
        assert c_chaos.mean_ipr_zero_flux < 0.03

        # Flux-insensitive high plateau in Anderson-localized regime
        assert c_loc.mean_echo_probs[-1] > 0.65
        assert c_loc.mean_ipr_zero_flux > 0.55

        # Identically 1.0 in classical reversible regime
        assert all(abs(p - 1.0) < 1e-12 for p in c_cls.mean_echo_probs)

    # Diffusive scaling with circuit depth T: T=24 decays far faster at theta=0.03 than T=6
    c_t6 = run_cooperon_flux_probe(8, depth=6, mode="chaotic_toffoli_h", thetas=(0.0, 0.03), seeds=range(8))
    c_t24 = run_cooperon_flux_probe(8, depth=24, mode="chaotic_toffoli_h", thetas=(0.0, 0.03), seeds=range(8))
    assert c_t24.mean_echo_probs[1] < c_t6.mean_echo_probs[1] - 0.25

    # Continuous-time Hamiltonian plaquette-flux Cooperon echo (n=7, dim=128)
    h_loc = run_hamiltonian_cooperon_echo(7, t_evolve=5.0, disorder_W=8.0, hopping_Gamma=0.15, fluxes=(0.0, 0.20, 0.70), seeds=range(4))
    h_erg = run_hamiltonian_cooperon_echo(7, t_evolve=5.0, disorder_W=1.0, hopping_Gamma=1.2, fluxes=(0.0, 0.20, 0.70), seeds=range(4))
    assert abs(h_loc["mean_echo_probs"][0] - 1.0) < 1e-12
    assert abs(h_erg["mean_echo_probs"][0] - 1.0) < 1e-12
    assert h_loc["mean_echo_probs"][-1] > 0.85
    assert h_erg["mean_echo_probs"][-1] < 0.03


def test_duality_covariant_frame_minimized_branching() -> None:
    """Verify single-qubit Clifford frame-minimized branching exposes disguised classical circuits
    (X-basis Toffoli, Y-basis Toffoli, mixed-basis multi-Toffoli on 3 and 4 qubits) while
    keeping genuine universal {Toffoli, H} circuits strictly positive across all 3^n frames.
    """
    I2 = np.eye(2, dtype=np.complex128)
    H = DyadicMat.hadamard().to_float().astype(np.complex128)
    S = np.diag([1.0, 1j])
    SH = S @ H
    HSdg = H @ np.diag([1.0, -1j])
    CNOT = DyadicMat.cnot().to_float().astype(np.complex128)
    TOFF = DyadicMat.toffoli().to_float().astype(np.complex128)

    H3 = np.kron(np.kron(H, H), H)
    SH3 = np.kron(np.kron(SH, SH), SH)
    HSdg3 = np.kron(np.kron(HSdg, HSdg), HSdg)

    # 1. X-basis Toffoli: exact raw l1 row norm == 2.0 (fools naive Psi_BQP > 0), frame-min == 0.0!
    p_xtoff = evaluate_covariant_triple_island("X-basis Toffoli", H3 @ TOFF @ H3)
    assert abs(p_xtoff.frame_branching.raw_l1_norm - 2.0) < 1e-12
    assert abs(p_xtoff.frame_branching.raw_branching - 1.0) < 1e-12
    assert p_xtoff.raw_profile.psi_bqp_product > 0.9  # naive computational-basis false positive!
    assert p_xtoff.frame_branching.min_branching == 0.0
    assert p_xtoff.psi_bqp_covariant == 0.0

    # 2. Y-basis Toffoli & Mixed-basis Multi-Toffoli: naive > 0, frame-min == 0!
    p_ytoff = evaluate_covariant_triple_island("Y-basis Toffoli", SH3 @ TOFF @ HSdg3)
    assert abs(p_ytoff.frame_branching.raw_l1_norm - 2.0) < 1e-12
    assert p_ytoff.psi_bqp_covariant == 0.0

    C3 = build_toffoli_matrix(3, 0, 1, 2) @ build_toffoli_matrix(3, 1, 2, 0) @ build_toffoli_matrix(3, 0, 2, 1)
    F_mix = np.kron(np.kron(H, I2), SH)
    p_mix = evaluate_covariant_triple_island("Mixed-basis Multi-Toffoli", F_mix @ C3 @ F_mix.conj().T)
    assert p_mix.frame_branching.raw_branching > 1.2
    assert p_mix.raw_profile.psi_bqp_product > 3.0
    assert p_mix.frame_branching.min_branching == 0.0
    assert p_mix.frame_branching.best_frame == ("H", "I", "HS^dag")
    assert p_mix.psi_bqp_covariant == 0.0

    # 3. Genuine universal {Toffoli, H} circuit resists ALL 27 single-qubit Clifford frames!
    U_bqp3 = H3 @ TOFF @ H3 @ np.kron(CNOT, I2) @ TOFF
    p_bqp3 = evaluate_covariant_triple_island("Universal {Toffoli, H}", U_bqp3)
    assert p_bqp3.frame_branching.min_branching >= 0.99
    assert p_bqp3.psi_bqp_covariant > 2.5

    # 4. 4-qubit X-basis multi-Toffoli (81 frames): high raw l1 norm -> exact 0 after frame minimization
    H4 = np.kron(H3, H)
    C4 = (
        build_toffoli_matrix(4, 0, 1, 2)
        @ build_toffoli_matrix(4, 1, 2, 3)
        @ build_toffoli_matrix(4, 2, 3, 0)
        @ build_toffoli_matrix(4, 3, 0, 1)
    )
    fb4_cls = single_qubit_clifford_frame_branching(H4 @ C4 @ H4)
    assert fb4_cls.num_frames_checked == 81
    assert fb4_cls.raw_l1_norm > 2.5
    assert fb4_cls.min_branching == 0.0
    assert fb4_cls.best_frame == ("H", "H", "H", "H")

    # 4-qubit universal {Toffoli, H} stays strictly > 0 across all 81 frames
    U_bqp4 = H4 @ C4 @ H4 @ build_toffoli_matrix(4, 0, 2, 3)
    fb4_bqp = single_qubit_clifford_frame_branching(U_bqp4)
    assert fb4_bqp.min_branching > 1.0


if __name__ == "__main__":
    test_dynkin_path_rep_axioms_and_fibonacci_match()
    print("[PASS] test_dynkin_path_rep_axioms_and_fibonacci_match")
    test_sporadic_reentrant_group_orders_and_lie_algebras()
    print("[PASS] test_sporadic_reentrant_group_orders_and_lie_algebras")
    test_frame_potentials_2design_camouflage_and_34design_separation()
    print("[PASS] test_frame_potentials_2design_camouflage_and_34design_separation")
    test_r6_qutrit_gross_wigner_and_symplectic_collapse()
    print("[PASS] test_r6_qutrit_gross_wigner_and_symplectic_collapse")
    test_fock_space_anderson_goe_gue_and_qlsp_bridge()
    print("[PASS] test_fock_space_anderson_goe_gue_and_qlsp_bridge")
    test_cooperon_magnetic_flux_echo_suppression_vs_localization()
    print("[PASS] test_cooperon_magnetic_flux_echo_suppression_vs_localization")
    test_duality_covariant_frame_minimized_branching()
    print("[PASS] test_duality_covariant_frame_minimized_branching")
    print("\nALL SPORADIC PHYSICS & MESOSCOPIC COOPERON TESTS PASSED!")
