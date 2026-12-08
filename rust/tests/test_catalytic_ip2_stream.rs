use pvp_core_rs::catalytic_ip2_stream::{
    EntangledFourPassIp2, pass_cnot_in_place, pass_toffoli_in_place, run_four_pass_catalytic_ip2,
    run_four_pass_gate_level, simulate_bqskincl_s3_c12, simulate_four_pass_cptp_stream,
    skin3_forrelation_pair, skin_two_forrelation_amplitude, skin_two_forrelation_circuit_prob,
};
use pvp_core_rs::common::{BitVec, SplitMix64};

#[test]
fn test_four_pass_catalytic_ip2_10000_random_up_to_4096() {
    let mut rng = SplitMix64::new(0xCA7A_171C_1920_4096);
    let lengths = [1usize, 7, 16, 63, 64, 65, 128, 257, 512, 1024, 2048, 4096];

    // 10,000 random (x, y, tau_0) triples distributed across lengths up to N = 4,096,
    // with heavy coverage at N = 4,096.
    let total_trials = 10_000usize;
    for trial in 0..total_trials {
        let n = if trial < 2_500 {
            4096
        } else {
            lengths[trial % lengths.len()]
        };
        let x = BitVec::random(n, &mut rng);
        let y = BitVec::random(n, &mut rng);
        let tau0 = BitVec::random(n, &mut rng);

        let (res, tau_final) = run_four_pass_catalytic_ip2(&x, &y, &tau0);
        assert_eq!(
            res.output_bit, res.expected_ip2,
            "IP_2 mismatch at trial {trial}, N = {n}"
        );
        assert!(
            res.tau_restored_after_pass3,
            "Catalyst not restored after Pass 3 at trial {trial}, N = {n}"
        );
        assert!(
            res.tau_restored_final,
            "Catalyst not restored after Pass 4 at trial {trial}, N = {n}"
        );
        assert_eq!(tau_final, tau0);

        // Cross-check bit-sliced word engine against single-bit gate-by-gate reversible CNOT/Toffoli
        // on a representative subset (including N = 4,096).
        if trial < 200 || trial % 250 == 0 {
            let (gate_out, gate_tau) = run_four_pass_gate_level(&x, &y, &tau0);
            assert_eq!(gate_out, res.output_bit);
            assert_eq!(gate_tau, tau0);
        }
    }
}

#[test]
fn test_four_pass_reversibility_involution_check() {
    let mut rng = SplitMix64::new(0xBEEF_CAFE_0004);
    for &n in &[5usize, 64, 131, 1024, 4096] {
        let x = BitVec::random(n, &mut rng);
        let y = BitVec::random(n, &mut rng);
        let tau0 = BitVec::random(n, &mut rng);

        // Pass 1 / Pass 3 CNOT is an involution:
        let mut t = tau0.clone();
        pass_cnot_in_place(&mut t, &x);
        pass_cnot_in_place(&mut t, &x);
        assert_eq!(t, tau0);

        // Pass 2 / Pass 4 Toffoli is an involution:
        let mut acc = true;
        pass_toffoli_in_place(&tau0, &y, &mut acc);
        pass_toffoli_in_place(&tau0, &y, &mut acc);
        assert!(acc);

        // Applying the full 4-pass map twice restores both tau and acc identically.
        let (res1, tau1) = run_four_pass_catalytic_ip2(&x, &y, &tau0);
        assert_eq!(tau1, tau0);
        let mut tau2 = tau1.clone();
        let mut acc2 = res1.output_bit;
        pass_cnot_in_place(&mut tau2, &x);
        pass_toffoli_in_place(&tau2, &y, &mut acc2);
        pass_cnot_in_place(&mut tau2, &x);
        pass_toffoli_in_place(&tau2, &y, &mut acc2);
        assert_eq!(tau2, tau0);
        assert!(!acc2, "Applying 4-pass IP_2 twice must uncompute acc back to false");
    }
}

#[test]
fn test_liouville_four_pass_cptp_rank_and_fidelity_wall_n2_to_n6() {
    let mut rng = SplitMix64::new(0x1010_C979_4444);

    // Exhaustively test N = 2..=6 across S_q in {0, 1} (L in {1, 4}, D_q^6 + 1 in {2, 65})
    // under pure unitary, depolarizing, and amplitude-damping 4-pass CPTP channels.
    let noise_profiles = [
        (0.0, 0.0),   // Pure reversible unitary CPTP
        (0.15, 0.0),  // Local depolarizing noise
        (0.10, 0.20), // Combined depolarizing + irreversible amplitude damping
    ];

    for n_bits in 2..=6usize {
        for &(p_depol, gamma) in &noise_profiles {
            // S_q = 0 (D_q = 1, L = 1, ceiling = 2):
            let rep0 = simulate_four_pass_cptp_stream(n_bits, 0, p_depol, gamma, &mut rng);
            assert_eq!(rep0.liouville_dim, 1);
            assert_eq!(rep0.theoretical_rank_ceiling, 2);
            assert!(
                rep0.observed_sign_rank <= rep0.theoretical_rank_ceiling,
                "Rank exceeded ceiling for N={n_bits}, S_q=0: {} > {}",
                rep0.observed_sign_rank,
                rep0.theoretical_rank_ceiling
            );
            assert!(
                rep0.cvdnt_lhs <= rep0.cvdnt_rhs + 1e-9,
                "Fidelity wall violated for N={n_bits}, S_q=0: {} > {}",
                rep0.cvdnt_lhs,
                rep0.cvdnt_rhs
            );

            // S_q = 1 (D_q = 2, L = 4, ceiling = 4^3 + 1 = 65):
            let rep1 = simulate_four_pass_cptp_stream(n_bits, 1, p_depol, gamma, &mut rng);
            assert_eq!(rep1.liouville_dim, 4);
            assert_eq!(rep1.theoretical_rank_ceiling, 65);
            assert!(
                rep1.observed_sign_rank <= rep1.theoretical_rank_ceiling,
                "Rank exceeded ceiling for N={n_bits}, S_q=1: {} > {}",
                rep1.observed_sign_rank,
                rep1.theoretical_rank_ceiling
            );
            assert!(
                rep1.cvdnt_lhs <= rep1.cvdnt_rhs + 1e-9,
                "Fidelity wall violated for N={n_bits}, S_q=1: {} > {}",
                rep1.cvdnt_lhs,
                rep1.cvdnt_rhs
            );
        }
    }

    // Also test S_q = 2 (D_q = 4, L = 16, ceiling = 16^3 + 1 = 4097) at N = 2, 3, 4:
    for n_bits in 2..=4usize {
        let rep2 = simulate_four_pass_cptp_stream(n_bits, 2, 0.12, 0.10, &mut rng);
        assert_eq!(rep2.liouville_dim, 16);
        assert_eq!(rep2.theoretical_rank_ceiling, 4097);
        assert!(rep2.observed_sign_rank <= rep2.theoretical_rank_ceiling);
        assert!(rep2.cvdnt_lhs <= rep2.cvdnt_rhs + 1e-9);
    }
}

#[test]
fn test_entangled_cvdnt98_phase_kickback_and_nayak_salzman_wall() {
    let mut rng = SplitMix64::new(0xE991_C7D9_1998);

    // 1. Zero-error superdense-assisted 4-pass protocol at N = 2, S_q = 1 (D_q = 2, 1 EPR pair):
    let exact_p = EntangledFourPassIp2::exact_superdense_n2_protocol();
    let exact_rep = exact_p.verify_cvdnt_kickback();
    assert!(
        exact_rep.worst_case_error < 1e-12,
        "Superdense N=2 protocol must have zero error, got {}",
        exact_rep.worst_case_error
    );
    assert!(
        exact_rep.max_kickback_identity_residual < 1e-12,
        "CvDNT98 kickback identity residual too large: {}",
        exact_rep.max_kickback_identity_residual
    );
    // Exact recovery of all 2^2 = 4 inputs: sum_x Pr[x | x] == 4.0 <= 2^6 = 64.0.
    assert!((exact_rep.sum_recovery_prob - 4.0).abs() < 1e-10);
    assert_eq!(exact_rep.nayak_salzman_ceiling, 64.0);
    assert!(exact_rep.cvdnt_lhs <= exact_rep.nayak_salzman_ceiling + 1e-9);

    // 2. Random EPR-assisted 4-pass protocols across N = 2..=6 with S_q = 0 (D_q = 1, ceiling = 1)
    //    and S_q = 1 (D_q = 2, ceiling = 64) and varying prior EPR dimensions d_epr in {2, 3}:
    for n_bits in 2..=6usize {
        for &d_epr in &[2usize, 3] {
            let p0 = EntangledFourPassIp2::random_epr_protocol(n_bits, 0, d_epr, &mut rng);
            let r0 = p0.verify_cvdnt_kickback();
            assert!(r0.max_kickback_identity_residual < 1e-10);
            assert!(
                r0.sum_recovery_prob <= r0.nayak_salzman_ceiling + 1e-9,
                "Nayak-Salzman bound violated at N={n_bits}, S_q=0, d_epr={d_epr}: {} > {}",
                r0.sum_recovery_prob,
                r0.nayak_salzman_ceiling
            );
            assert!(r0.cvdnt_lhs <= r0.nayak_salzman_ceiling + 1e-9);
        }

        // S_q = 1, d_epr = 2 (D_q = 2, D_q^6 = 64)
        let p1 = EntangledFourPassIp2::random_epr_protocol(n_bits, 1, 2, &mut rng);
        let r1 = p1.verify_cvdnt_kickback();
        assert!(r1.max_kickback_identity_residual < 1e-10);
        assert!(
            r1.sum_recovery_prob <= r1.nayak_salzman_ceiling + 1e-9,
            "Nayak-Salzman bound violated at N={n_bits}, S_q=1: {} > {}",
            r1.sum_recovery_prob,
            r1.nayak_salzman_ceiling
        );
        assert!(r1.cvdnt_lhs <= r1.nayak_salzman_ceiling + 1e-9);
    }
}

#[test]
fn test_bqskincl_s3_c12_simultaneous_dominance() {
    let rep = simulate_bqskincl_s3_c12(0xB05C_1C12_0003);

    assert_eq!(rep.skin_qubits, 3);
    assert_eq!(rep.bulk_bits, 12);
    assert_eq!(rep.total_bulk_states, 4096);

    // 1. Dephased bulk defeats exact QCL on OracleSlice(4088, 8):
    //    exact answer + exact restoration across all 4,096 bulk states, with variable halting times.
    assert!(rep.all_bulk_answers_exact);
    assert!(rep.all_bulk_catalysts_restored);
    assert_eq!(rep.min_bulk_queries, 1);
    assert!(
        rep.max_bulk_queries > rep.min_bulk_queries,
        "Variable-time liberation requires strictly varying halting times"
    );
    assert!(rep.bulk_pinch_trace_distance < 1e-15);
    assert!((rep.coherent_superposition_coherence_loss - 0.5).abs() < 1e-12);

    // 2. Quantum 3-qubit skin defeats classical CL on 2-Forrelation:
    //    exact |Phi|^2 = 0.5 for high-Forrelation vs 0.0 for low-Forrelation.
    assert!(
        (rep.high_forr_prob - 0.5).abs() < 1e-12,
        "Expected exact 0.5 Forrelation acceptance prob, got {}",
        rep.high_forr_prob
    );
    assert!(
        rep.low_forr_prob.abs() < 1e-12,
        "Expected exact 0.0 orthogonal Forrelation prob, got {}",
        rep.low_forr_prob
    );
    assert!(
        rep.classical_1q_skin_success_rate < 0.8,
        "Classical 1-query skin rule must fail to separate all shifts, got {}",
        rep.classical_1q_skin_success_rate
    );

    // Verify all 8 shifts of skin3_forrelation_pair.
    for shift in 0..8usize {
        let (fh, gh) = skin3_forrelation_pair(true, shift);
        let (fl, gl) = skin3_forrelation_pair(false, shift);
        let ph = skin_two_forrelation_circuit_prob(3, &fh, &gh);
        let pl = skin_two_forrelation_circuit_prob(3, &fl, &gl);
        let ah = skin_two_forrelation_amplitude(3, &fh, &gh);
        let al = skin_two_forrelation_amplitude(3, &fl, &gl);
        assert!((ph - 0.5).abs() < 1e-12);
        assert!(pl.abs() < 1e-12);
        assert!((ah.abs() - (0.5f64).sqrt()).abs() < 1e-12);
        assert!(al.abs() < 1e-12);
    }

    // 3. Joint BQSkinCL dominance verified across all 4,096 bulk states.
    assert!(rep.joint_xor_all_exact);
}
