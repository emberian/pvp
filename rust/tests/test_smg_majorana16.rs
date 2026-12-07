//! Release integration test suite for `smg_majorana16`:
//! 1. Exact integer Clifford algebra checks for `N_f in {2, 4, 6, 8}` (`Cl_{8,0}(Z)`,
//!    fermion parity `P_8 = Z_2 ⊗ I_8`, skew-symmetry of all 28 quadratic bilinears).
//! 2. Random ensemble audit over 1,000 `T`-even, parity-even quartic Hamiltonians at `N_f = 4`
//!    and 1,000 at `N_f = 6`, verifying 100% ground-state degeneracy `>= 2` (`|E_1 - E_0| < 1e-12`)
//!    and exact Kramers orthogonal pairing `w = J_6 v`.
//! 3. Exact `N_f = 8` Fidkowski-Kitaev 14-term `[8,4,4]` Hamiltonian (`-14 [x1], 0 [x8], +2 [x7]`),
//!    idempotent gap-projector identity `M_gap^2 = 16 M_gap`, 7-term Fano-line Hamiltonian
//!    (`-7 [x1], +1 [x7]` on the even-parity sector), exact zero condensates across all 28
//!    bilinears and all 8 single Majoranas, and full `PSL(2, 7)` (168) / `AGL(3, 2)` (1,344)
//!    signed-Clifford automorphism invariance.
//! 4. Two-site (`L = 2`, 16 Majoranas, `256 x 256` Hilbert space) continuous Fidkowski-Kitaev
//!    adiabatic interpolation `H(s) = (1 - s) H_dimer + s H_FK_AB`, confirming an unbroken
//!    spectral gap (`gap > 1.85` across `[0, 1]`), zero intra-site condensates throughout,
//!    and exact vanishing of all 120 bilinear and 16 single-Majorana expectations at pure
//!    quartic SMG (`s = 1`).

use pvp_core_rs::smg_majorana16::{
    Fk8System, Lattice2Site16, MatI, Nf4System, Nf6System, audit_nf4_random_ensemble,
    audit_nf6_random_ensemble, build_cl8_alphas, build_cl8_fermion_parity, build_cl8_gammas,
    mat_x2, mat_z2,
};

#[test]
fn test_cl8_and_subalgebra_exact_identities() {
    // N_f = 2 check.
    let x2 = mat_x2();
    let z2 = mat_z2();
    assert!(x2.is_symmetric() && z2.is_symmetric());
    assert_eq!(x2.mul(&x2), MatI::eye(2));
    assert_eq!(z2.mul(&z2), MatI::eye(2));
    assert!(x2.mul(&z2).add(&z2.mul(&x2)).is_zero());
    assert!(x2.mul(&z2).is_skew_symmetric());

    // Cl_{0,7}(Z) alphas check.
    let alphas = build_cl8_alphas();
    let neg_i8 = MatI::eye(8).neg();
    for j in 0..7 {
        assert!(alphas[j].is_skew_symmetric());
        assert_eq!(alphas[j].mul(&alphas[j]), neg_i8);
        for k in (j + 1)..7 {
            assert!(alphas[j].mul(&alphas[k]).add(&alphas[k].mul(&alphas[j])).is_zero());
        }
    }

    // Cl_{8,0}(Z) gammas and P_8 = Z_2 kron I_8.
    let gammas = build_cl8_gammas();
    let i16 = MatI::eye(16);
    for a in 0..8 {
        assert!(gammas[a].is_symmetric());
        assert_eq!(gammas[a].mul(&gammas[a]), i16);
        for b in (a + 1)..8 {
            assert!(gammas[a].mul(&gammas[b]).add(&gammas[b].mul(&gammas[a])).is_zero());
            let bab = gammas[a].mul(&gammas[b]);
            assert!(bab.is_skew_symmetric());
        }
    }
    let p8 = build_cl8_fermion_parity(&gammas);
    assert_eq!(p8, z2.kron(&MatI::eye(8)));
    assert!(p8.is_symmetric());
    assert_eq!(p8.mul(&p8), i16);
    for a in 0..8 {
        assert!(p8.mul(&gammas[a]).add(&gammas[a].mul(&p8)).is_zero());
    }

    // N_f = 4 and N_f = 6 exact algebraic structures.
    let nf4 = Nf4System::build();
    assert_eq!(nf4.gamma4.mul(&nf4.gamma4), MatI::eye(4));
    assert_eq!(nf4.gamma4.trace(), 0);
    assert!(nf4.u_t.is_skew_symmetric());
    assert_eq!(nf4.u_t.mul(&nf4.u_t), MatI::eye(4).neg());

    let nf6 = Nf6System::build();
    assert_eq!(nf6.j6, alphas[6].neg());
    assert!(nf6.j6.is_skew_symmetric());
    assert_eq!(nf6.j6.mul(&nf6.j6), neg_i8);
    assert_eq!(nf6.quartics15.len(), 15);
    for q in &nf6.quartics15 {
        assert!(q.is_symmetric());
        assert_eq!(q.mul(q), MatI::eye(8));
        assert_eq!(q.mul(&nf6.j6), nf6.j6.mul(q));
    }
    println!(
        "[cl8_identities] Verified N_f in {{2, 4, 6, 8}} exact integer Clifford & parity relations"
    );
}

#[test]
fn test_nf4_and_nf6_thousand_sample_kramers_degeneracy() {
    let audit4 = audit_nf4_random_ensemble(1_000, 0x5EED_0004);
    assert_eq!(audit4.degenerate_ground_count, 1_000);
    assert!(
        audit4.max_ground_splitting < 1e-12,
        "N_f=4 ground splitting {}",
        audit4.max_ground_splitting
    );
    assert!(
        audit4.max_all_pair_splitting < 1e-12,
        "N_f=4 pair splitting {}",
        audit4.max_all_pair_splitting
    );
    assert!(audit4.max_kramers_orthogonality_err < 1e-13);
    assert!(audit4.max_kramers_eigen_residual < 1e-12);
    println!(
        "[nf4_audit] {}/{} degenerate (100%), max |E1-E0| = {:.2e}, max pair split = {:.2e}, max |<v, U4 v>| = {:.2e}",
        audit4.degenerate_ground_count,
        audit4.samples,
        audit4.max_ground_splitting,
        audit4.max_all_pair_splitting,
        audit4.max_kramers_orthogonality_err
    );

    let audit6 = audit_nf6_random_ensemble(1_000, 0x5EED_0006);
    assert_eq!(audit6.degenerate_ground_count, 1_000);
    assert!(
        audit6.max_ground_splitting < 1e-12,
        "N_f=6 ground splitting {}",
        audit6.max_ground_splitting
    );
    assert!(
        audit6.max_all_pair_splitting < 1e-12,
        "N_f=6 pair splitting {}",
        audit6.max_all_pair_splitting
    );
    assert!(audit6.max_kramers_orthogonality_err < 1e-13);
    assert!(audit6.max_kramers_eigen_residual < 1e-12);
    println!(
        "[nf6_audit] {}/{} degenerate (100%), max |E1-E0| = {:.2e}, max pair split = {:.2e}, max |<v, J6 v>| = {:.2e}, max ||H(J6 v)-E(J6 v)|| = {:.2e}",
        audit6.degenerate_ground_count,
        audit6.samples,
        audit6.max_ground_splitting,
        audit6.max_all_pair_splitting,
        audit6.max_kramers_orthogonality_err,
        audit6.max_kramers_eigen_residual
    );
}

#[test]
fn test_fk8_exact_spectrum_gap_zero_condensates_and_psl27_symmetry() {
    let fk8 = Fk8System::build();
    let i16 = MatI::eye(16);

    // Exact integer rank-1 projector identity H_FK = I_16 + P_8 - 2 (Omega Omega^T).
    let expected_h = i16
        .add(&fk8.parity)
        .sub(&MatI::outer(&fk8.omega).scale(2));
    assert_eq!(fk8.h_fk14, expected_h);

    // Exact ground state and idempotent gap projector M_gap^2 = 16 M_gap.
    let norm_sq: i64 = fk8.omega.iter().map(|&x| x * x).sum();
    assert_eq!(norm_sq, 8);
    let h_om = fk8.h_fk14.mat_vec(&fk8.omega);
    let target_om: Vec<i64> = fk8.omega.iter().map(|&x| -14 * x).collect();
    assert_eq!(h_om, target_om);
    assert_eq!(fk8.parity.mat_vec(&fk8.omega), fk8.omega.to_vec());
    for q in &fk8.quartics14 {
        assert_eq!(q.mat_vec(&fk8.omega), fk8.omega.to_vec());
    }
    assert!(fk8.m_gap.is_symmetric());
    assert_eq!(fk8.m_gap.mul(&fk8.m_gap), fk8.m_gap.scale(16));

    // Exact integer zero single-Majorana and bilinear condensates on Omega.
    for a in 0..8 {
        assert_eq!(fk8.gammas[a].quad_form(&fk8.omega), 0);
        for b in (a + 1)..8 {
            assert_eq!(fk8.gammas[a].mul(&fk8.gammas[b]).quad_form(&fk8.omega), 0);
        }
    }

    // Floating-point exact spectrum of 14-term H_FK: -14 [x1], 0 [x8], +2 [x7].
    let hf14 = fk8.h_fk14.to_f64();
    let eig14 = hf14.symmetric_eigen();
    assert!(hf14.sym_eigen_residual_max(&eig14) < 1e-12);
    let expected14 = [
        -14.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 2.0, 2.0, 2.0, 2.0, 2.0, 2.0, 2.0,
    ];
    for (got, exp) in eig14.evals.iter().zip(expected14.iter()) {
        assert!(
            (got - exp).abs() < 1e-12,
            "H_FK eigenvalue mismatch: got {}, expected {}",
            got,
            exp
        );
    }
    let (max_single, max_bil) = fk8.max_condensates_f64(&eig14.evecs[0]);
    assert!(max_single < 1e-14, "single condensate {}", max_single);
    assert!(max_bil < 1e-14, "bilinear condensate {}", max_bil);

    // 7-term Fano-line Hamiltonian H_fano7:
    // Full 16D spectrum is -7 [x2], +1 [x14]; even-parity 8D block is -7 [x1], +1 [x7].
    let hf7 = fk8.h_fano7.to_f64();
    let eig7 = hf7.symmetric_eigen();
    assert!(hf7.sym_eigen_residual_max(&eig7) < 1e-12);
    assert!((eig7.evals[0] - (-7.0)).abs() < 1e-12);
    assert!((eig7.evals[1] - (-7.0)).abs() < 1e-12);
    for &ev in &eig7.evals[2..] {
        assert!((ev - 1.0).abs() < 1e-12);
    }
    let even_idx: Vec<usize> = (0..8).collect();
    let hf7_even = fk8.h_fano7.submatrix(&even_idx).to_f64();
    let eig7_even = hf7_even.symmetric_eigen();
    assert!(hf7_even.sym_eigen_residual_max(&eig7_even) < 1e-12);
    assert!((eig7_even.evals[0] - (-7.0)).abs() < 1e-12);
    for &ev in &eig7_even.evals[1..] {
        assert!((ev - 1.0).abs() < 1e-12);
    }
    println!(
        "[fk8_spectrum] H_FK14: E0=-14 [x1], 0 [x8], +2 [x7] (gap=14, even_gap=16); H_fano7 even: -7 [x1], +1 [x7] (gap=8); max|single|={:.2e}, max|bilinear|={:.2e}",
        max_single, max_bil
    );

    // PSL(2, 7) = GL(3, 2) (168) and AGL(3, 2) (1,344) automorphism invariance.
    let auto = fk8.audit_psl27_and_agl32_invariance();
    assert_eq!(auto.psl27_order, 168);
    assert_eq!(auto.psl27_fano_lines_preserved, 168);
    assert_eq!(auto.psl27_unsigned_invariants, 21);
    assert_eq!(auto.psl27_signed_clifford_invariants, 168);
    assert_eq!(auto.agl32_order, 1_344);
    assert_eq!(auto.agl32_signed_clifford_invariants, 1_344);
    println!(
        "[fk8_symmetry] PSL(2,7) = GL(3,2): {}/{} Fano-line preserving, {}/{} unsigned, {}/{} signed Clifford invariants; AGL(3,2): {}/{} signed Clifford invariants",
        auto.psl27_fano_lines_preserved,
        auto.psl27_order,
        auto.psl27_unsigned_invariants,
        auto.psl27_order,
        auto.psl27_signed_clifford_invariants,
        auto.psl27_order,
        auto.agl32_signed_clifford_invariants,
        auto.agl32_order
    );
}

#[test]
fn test_l2_16majorana_256d_adiabatic_smg_interpolation_and_zero_condensates() {
    let lat = Lattice2Site16::build();
    let path = lat.sweep_adiabatic_path(20);
    assert_eq!(path.len(), 21);

    let mut min_gap = f64::INFINITY;
    let mut min_gap_s = 0.0f64;
    for pt in &path {
        assert!(
            pt.eigen_residual < 1e-11,
            "s={:.2} residual {:.2e}",
            pt.s,
            pt.eigen_residual
        );
        assert!(
            pt.gap > 1.85,
            "gap closed at s={:.2}: gap={:.6}",
            pt.s,
            pt.gap
        );
        assert!(
            pt.max_intra_bilinear < 1e-12,
            "nonzero intra-site bilinear at s={:.2}: {:.2e}",
            pt.s,
            pt.max_intra_bilinear
        );
        assert!(
            pt.max_inter_offdiag_bilinear < 1e-12,
            "nonzero inter-site off-diagonal bilinear at s={:.2}: {:.2e}",
            pt.s,
            pt.max_inter_offdiag_bilinear
        );
        assert!(
            pt.max_single_majorana < 1e-12,
            "nonzero single Majorana at s={:.2}: {:.2e}",
            pt.s,
            pt.max_single_majorana
        );
        if pt.gap < min_gap {
            min_gap = pt.gap;
            min_gap_s = pt.s;
        }
    }

    // Endpoint s = 0.0: pure BDI free dimer H_dimer (E0 = -8, gap = 2, <i a_k b_k> = +1).
    let p0 = &path[0];
    assert!((p0.e0 - (-8.0)).abs() < 1e-11);
    assert!((p0.gap - 2.0).abs() < 1e-11);
    assert!((p0.mean_inter_diag_bilinear - 1.0).abs() < 1e-12);

    // Endpoint s = 1.0: pure onsite quartic SMG H_16 (E0 = -28, gap = 14, ALL 120 bilinears = 0).
    let p1 = path.last().unwrap();
    assert!((p1.e0 - (-28.0)).abs() < 1e-11);
    assert!((p1.e1 - (-14.0)).abs() < 1e-11);
    assert!((p1.gap - 14.0).abs() < 1e-11);
    assert!(p1.mean_inter_diag_bilinear.abs() < 1e-12);
    assert!(p1.max_inter_offdiag_bilinear < 1e-12);
    assert!(p1.max_intra_bilinear < 1e-12);
    assert!(p1.max_single_majorana < 1e-12);

    println!(
        "[l2_256d_path] 21-point adiabatic sweep s in [0, 1]: unbroken min_gap = {:.6} at s = {:.2}",
        min_gap, min_gap_s
    );
    for idx in [0usize, 2, 4, 6, 10, 14, 18, 20] {
        let pt = &path[idx];
        println!(
            "  s={:.2}: E0={:+8.4}, E1={:+8.4}, gap={:7.4}, <i a_k b_k>={:+.6}, max|intra|={:.2e}, max|single|={:.2e}",
            pt.s,
            pt.e0,
            pt.e1,
            pt.gap,
            pt.mean_inter_diag_bilinear,
            pt.max_intra_bilinear,
            pt.max_single_majorana
        );
    }
}
