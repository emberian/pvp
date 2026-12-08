use pvp_core_rs::common::{GlMatrixF2, SplitMix64};
use pvp_core_rs::wbforr_hinge_lab::{
    GateCode, Junta3Gate, analyze_joint_phase, analyze_single_func, born_accept_prob,
    compile_circuit_to_cubic, compile_circuit_to_even_kforr, compile_circuit_to_kforr,
    contragredient_mask_pair, echo_circuit, eval_2forr, eval_circuit_entry00, eval_kforr_juntas,
    eval_kforr_juntas_f64, eval_kforr_tables, fold_even_kforr_to_2forr, kforr_to_circuit,
    make_dillon_ps_ap_pair, make_mm_feistel_pair, run_hinge_suite_for_m,
};

fn random_circuit(n: usize, len: usize, rng: &mut SplitMix64) -> Vec<GateCode> {
    let mut c = Vec::with_capacity(len);
    for _ in 0..len {
        let kind = rng.next_usize(if n >= 3 { 5 } else { 4 });
        match kind {
            0 => c.push(GateCode::H(rng.next_usize(n))),
            1 => c.push(GateCode::X(rng.next_usize(n))),
            2 => c.push(GateCode::Z(rng.next_usize(n))),
            3 => {
                let a = rng.next_usize(n);
                let mut b = rng.next_usize(n);
                while b == a {
                    b = rng.next_usize(n);
                }
                c.push(GateCode::Cnot(a, b));
            }
            _ => {
                let a = rng.next_usize(n);
                let mut b = rng.next_usize(n);
                while b == a {
                    b = rng.next_usize(n);
                }
                let mut t = rng.next_usize(n);
                while t == a || t == b {
                    t = rng.next_usize(n);
                }
                c.push(GateCode::Toffoli(a, b, t));
            }
        }
    }
    c
}

#[test]
fn test_echo_and_gap_cubic_phase_exact() {
    let mut rng = SplitMix64::new(0x51A7_E001);
    for n in 3..=4 {
        for trial in 0..15 {
            let len = 3 + (trial % 4);
            let c = random_circuit(n, len, &mut rng);
            let q = rng.next_usize(n);
            let (mass, h_c, prob) = born_accept_prob(n, &c, q);
            let ec = echo_circuit(&c, q);
            let (echo_amp, echo_int, echo_h) = eval_circuit_entry00(n, &ec);

            // Exact integer echo identity: `echo_int == 2^{h_c} - 2 * mass` (since `echo_h == 2 * h_c`)
            assert_eq!(echo_h, 2 * h_c);
            assert_eq!(echo_int, (1i128 << h_c) - 2 * mass);
            assert!((echo_amp - (1.0 - 2.0 * prob)).abs() < 1e-12);

            // Exact Gap-CubicPhase compilation on `c`
            let (poly_c, hp_c) = compile_circuit_to_cubic(n, &c);
            assert_eq!(poly_c.num_vars, hp_c + n);
            assert!(poly_c.num_vars <= 2 * c.len() + n);
            let (amp_c, _, _) = eval_circuit_entry00(n, &c);
            if poly_c.num_vars <= 18 {
                let psum = poly_c.phase_sum();
                let cubic_amp = (psum as f64) * 2.0f64.powf(-0.5 * ((hp_c + 2 * n) as f64));
                assert!(
                    (cubic_amp - amp_c).abs() < 1e-11,
                    "circuit cubic mismatch: {cubic_amp} vs {amp_c}"
                );
            }

            // Exact Gap-CubicPhase compilation on `echo(c, q)`: pure dyadic `halfQ^K` scale!
            let (poly_e, hp_e) = compile_circuit_to_cubic(n, &ec);
            assert_eq!(hp_e, 2 * hp_c);
            assert_eq!(poly_e.num_vars, 2 * hp_c + n);
            if poly_e.num_vars <= 18 {
                let psum_e = poly_e.phase_sum();
                let k_pow = hp_c + n;
                let cubic_echo = (psum_e as f64) * 2.0f64.powi(-(k_pow as i32));
                assert!(
                    (cubic_echo - (1.0 - 2.0 * prob)).abs() < 1e-11,
                    "echo cubic mismatch: {cubic_echo} vs {}",
                    1.0 - 2.0 * prob
                );
            }
        }
    }
}

#[test]
fn test_aaronson_ambainis_kforr_and_converse_exact() {
    let mut rng = SplitMix64::new(0xAA15_2015);
    for n in 3..=4 {
        for trial in 0..15 {
            let c = random_circuit(n, 4 + (trial % 4), &mut rng);
            let q = rng.next_usize(n);
            let (_, _, prob) = born_accept_prob(n, &c, q);
            let (amp_c, _, _) = eval_circuit_entry00(n, &c);

            // Direct circuit -> k-Forrelation
            let (gs_c, hp_c) = compile_circuit_to_kforr(n, &c);
            assert!(gs_c.len() <= 1 + 12 * c.len());
            let kforr_c = eval_kforr_juntas_f64(n + 1, &gs_c);
            let parity_scale = if hp_c % 2 == 1 {
                std::f64::consts::FRAC_1_SQRT_2
            } else {
                1.0
            };
            assert!(
                (kforr_c - parity_scale * amp_c).abs() < 1e-11,
                "k-Forr circuit mismatch: {kforr_c} vs {}",
                parity_scale * amp_c
            );

            // Echo circuit -> k-Forrelation: EXACT scale 1 (no sqrt(2)!)
            let ec = echo_circuit(&c, q);
            let (gs_e, hp_e) = compile_circuit_to_kforr(n, &ec);
            assert_eq!(hp_e % 2, 0);
            let kforr_e = eval_kforr_juntas_f64(n + 1, &gs_e);
            assert!(
                (kforr_e - (1.0 - 2.0 * prob)).abs() < 1e-11,
                "k-Forr echo scale-1 mismatch: {kforr_e} vs {}",
                1.0 - 2.0 * prob
            );

            // Converse: `kforr_to_circuit` round-trips back to exact `CircuitCode (n + 1)`!
            let short_gs: Vec<Junta3Gate> = gs_c.iter().take(7).copied().collect();
            let (_, amp_short) = eval_kforr_juntas(n + 1, &short_gs);
            let back_circ = kforr_to_circuit(n + 1, &short_gs);
            let (amp_back, _, _) = eval_circuit_entry00(n + 1, &back_circ);
            assert!(
                (amp_back - amp_short).abs() < 1e-11,
                "converse kForr->Circuit mismatch: {amp_back} vs {amp_short}"
            );
        }
    }
}

#[test]
fn test_bent_parity_flip_suffix_xor_2forr_and_contragredient_mask() {
    let mut rng = SplitMix64::new(0x2F08_B347);

    // 1. Exact bent parity-flip + suffix-XOR 2-Forrelation folding on small universal circuits
    // (`n = 2, 3`, 1-2 gates -> `M = m_even * K <= 18` so exact 2-Forrelation FWHT runs in ms!)
    let circuits: Vec<(usize, Vec<GateCode>, usize)> = vec![
        (2, vec![GateCode::H(0), GateCode::Cnot(0, 1)], 1),
        (2, vec![GateCode::H(0), GateCode::Z(0), GateCode::H(0)], 0),
        (3, vec![GateCode::H(0), GateCode::H(1), GateCode::Toffoli(0, 1, 2)], 2),
        (3, vec![GateCode::H(0), GateCode::Cnot(0, 2)], 2),
    ];

    for (n, c, _q) in &circuits {
        let (amp_c, _, _) = eval_circuit_entry00(*n, c);
        let (gs_c, hp_c) = compile_circuit_to_kforr(*n, c);
        let (_, kforr_amp) = eval_kforr_juntas(*n + 1, &gs_c);

        // Self-dual bent parity-flip preserves `kForrAmplitude` identically!
        let (m_even, even_fs) = compile_circuit_to_even_kforr(*n, c);
        assert_eq!(even_fs.len() % 2, 0);
        let (walsh_int, even_amp) = eval_kforr_tables(m_even, &even_fs);
        assert!(
            (even_amp - kforr_amp).abs() < 1e-11,
            "bent parity flip broke amplitude: {even_amp} vs {kforr_amp}"
        );
        let parity_scale = if hp_c % 2 == 1 {
            std::f64::consts::FRAC_1_SQRT_2
        } else {
            1.0
        };
        assert!((even_amp - parity_scale * amp_c).abs() < 1e-11);

        // Exact suffix-XOR folding when `M = m_even * K <= 20`
        let k_blocks = even_fs.len() / 2;
        if m_even * k_blocks <= 20 {
            let (big_m, f_even, g_odd) = fold_even_kforr_to_2forr(m_even, &even_fs);
            assert_eq!(big_m, m_even * k_blocks);
            let (two_sum, two_phi) = eval_2forr(big_m, &f_even, &g_odd);
            // EXACT `i128` phase-sum equality (`kForrWalshMat_even_eq_twoForr_phaseSum`)!
            assert_eq!(two_sum, walsh_int);
            // Exact depth-folding scaling law (`kForr_even_folds_to_2forrelation`)!
            let fold_scale = 2.0f64.powf(-0.5 * (((k_blocks - 1) * m_even) as f64));
            assert!(
                (two_phi - fold_scale * even_amp).abs() < 1e-11,
                "2-Forr fold scale mismatch: {two_phi} vs {}",
                fold_scale * even_amp
            );

            // Verify contragredient `GL(M, F_2)` + affine mask invariance on the folded circuit!
            if big_m <= 14 {
                let mat = GlMatrixF2::sample_random(big_m, &mut rng);
                let mask = (1usize << big_m) - 1;
                let c_shift = (rng.next_u64() as usize) & mask;
                let a_shift = (rng.next_u64() as usize) & mask;
                let alpha = (rng.next_u64() & 1) as u8;
                let (fp, gp) =
                    contragredient_mask_pair(big_m, &f_even, &g_odd, &mat, c_shift, a_shift, alpha);
                let (masked_sum, _) = eval_2forr(big_m, &fp, &gp);
                assert_eq!(masked_sum, two_sum);
            }
        }

        // Also test echo 2-Forrelation folding on 1-qubit echo (`m_e = 2, K = 7 => M = 14 <= 20`)
        if *n == 2 && c.len() == 2 {
            let ec = echo_circuit(&[GateCode::H(0)], 0);
            let (_, _, prob) = born_accept_prob(1, &[GateCode::H(0)], 0);
            let (m_e, even_e) = compile_circuit_to_even_kforr(1, &ec);
            let k_e = even_e.len() / 2;
            assert_eq!(m_e * k_e, 14);
            let (big_m_e, fe, ge) = fold_even_kforr_to_2forr(m_e, &even_e);
            let (_, phi_e) = eval_2forr(big_m_e, &fe, &ge);
            let exp_e = (k_e - 1) * (m_e / 2);
            let expected = 2.0f64.powi(-(exp_e as i32)) * (1.0 - 2.0 * prob);
            assert!(
                (phi_e - expected).abs() < 1e-11,
                "echo 2-Forr mismatch: {phi_e} vs {expected}"
            );
        }
    }

    // 2. Verify exact contragredient invariance on Dillon PS_ap and MM-Feistel4 for M = 6, 8, 10
    for m in [6usize, 8, 10] {
        let (df, dg) = make_dillon_ps_ap_pair(m, 1);
        let (sum0, phi0) = eval_2forr(m, &df, &dg);
        assert!((phi0 - 1.0).abs() < 1e-12);
        let mat = GlMatrixF2::sample_random(m, &mut rng);
        let mask = (1usize << m) - 1;
        let (fp, gp) = contragredient_mask_pair(
            m,
            &df,
            &dg,
            &mat,
            (rng.next_u64() as usize) & mask,
            (rng.next_u64() as usize) & mask,
            1,
        );
        let (sum1, phi1) = eval_2forr(m, &fp, &gp);
        assert_eq!(sum1, sum0);
        assert!((phi1 - 1.0).abs() < 1e-12);

        let (mf, mg) = make_mm_feistel_pair(m, 4, &mut rng);
        let (ms0, mphi0) = eval_2forr(m, &mf, &mg);
        assert!((mphi0 - 1.0).abs() < 1e-12);
        let (mfp, mgp) = contragredient_mask_pair(m, &mf, &mg, &mat, 5, 9, 0);
        let (ms1, _) = eval_2forr(m, &mfp, &mgp);
        assert_eq!(ms1, ms0);
    }
}

#[test]
fn test_adversarial_whitebox_hinge_lab() {
    println!();
    println!("=== Adversarial White-Box Forrelation Hinge Lab (M in {{6, 8, 10, 12}}) ===");
    println!(
        "| M  | Family & Scrambler     | deg(f,g) | affD(f) | meanRk(f) | flat2P%(f) | ||f||_U3^8 | Phi(YES) | ker(YES/NO) | 4^M*U2(YES) | 4^M*U2(NO_ind) | 4^M*U2(NO_anti) |"
    );
    println!(
        "|----|------------------------|----------|---------|-----------|------------|------------|----------|-------------|-------------|----------------|-----------------|"
    );

    for m in [6usize, 8, 10, 12] {
        let rows = run_hinge_suite_for_m(m, 0x2026_B001);
        for row in &rows {
            println!(
                "| {:2} | {:22} | ({:2},{:2})  | {:7} | {:9.3} | {:9.4}% | {:10.6} | {:+8.4} | {:4.1} / {:4.1} | {:11.3} | {:14.3} | {:15.3} |",
                row.m,
                row.label,
                row.f_hinges.deg,
                row.g_hinges.deg,
                row.f_hinges.affine_deriv_count,
                row.f_hinges.mean_deriv_effective_rank,
                100.0 * row.f_hinges.flat_2plane_frac,
                row.f_hinges.u3_pow8,
                row.yes_joint.phi,
                row.yes_joint.joint_linear_kernel_dim,
                row.no_indep_joint.joint_linear_kernel_dim,
                row.yes_joint.joint_u2_scaled_by_4pow_m,
                row.no_indep_joint.joint_u2_scaled_by_4pow_m,
                row.no_antidual_joint.joint_u2_scaled_by_4pow_m,
            );

            // Universal invariants that MUST hold across every single family & M:
            assert!(
                (row.yes_joint.phi - 1.0).abs() < 1e-11,
                "{} M={}: YES must have Phi = +1",
                row.label,
                m
            );
            assert!(
                (row.no_antidual_joint.phi + 1.0).abs() < 1e-11,
                "{} M={}: Anti-Dual NO must have Phi = -1",
                row.label,
                m
            );
            // Single-function U^2 is strictly `2^{-M}` for ALL bent functions of ANY degree!
            let expected_u2 = 2.0f64.powi(-(m as i32));
            assert!((row.f_hinges.u2_pow4 - expected_u2).abs() < 1e-12);
            assert!((row.g_hinges.u2_pow4 - expected_u2).abs() < 1e-12);
            // Exact algebraic law discovered for every bent YES pair `(f, g = f^*)`:
            // `4^M * ||P_YES||_{U^2}^4 == 2^M * ||g||_{U^3}^8` identically!
            let expected_scaled = ((1usize << m) as f64) * row.g_hinges.u3_pow8;
            assert!(
                (row.yes_joint.joint_u2_scaled_by_4pow_m - expected_scaled).abs() < 1e-6,
                "{} M={m}: 4^M*U2(YES)={} vs 2^M*||g||_U3^8={}",
                row.label,
                row.yes_joint.joint_u2_scaled_by_4pow_m,
                expected_scaled
            );
            // Anti-Dual NO (`Phi = -1`) has IDENTICAL `joint_u2_pow4` and IDENTICAL `joint_linear_kernel_size` to YES (`Phi = +1`)!
            assert!(
                (row.yes_joint.joint_u2_pow4 - row.no_antidual_joint.joint_u2_pow4).abs() < 1e-12
            );
            assert_eq!(
                row.yes_joint.joint_linear_kernel_size,
                row.no_antidual_joint.joint_linear_kernel_size
            );
        }

        // Row 0 = Quad-Bent + GL-Mask: exact linear kernel dim == M, 4^M * ||P||_{U^2}^4 == 2^M!
        let quad = &rows[0];
        assert_eq!(quad.f_hinges.deg, 2);
        assert!((quad.yes_joint.joint_linear_kernel_dim - (m as f64)).abs() < 1e-12);
        assert!(
            (quad.yes_joint.joint_u2_scaled_by_4pow_m - (1usize << m) as f64).abs() < 1e-6
        );

        // Row 1 = Cubic-Bent + GL-Mask: exact algebraic degree 3!
        let cubic = &rows[1];
        assert_eq!(cubic.f_hinges.deg, 3);

        // Row 2 vs Row 3 = MM-Feistel4 (raw vs GL-Mask): GL masking preserves ALL affine-invariant
        // single-function hinges (`deg`, `affine_deriv_count`, `flat_2plane_count`, `u3_pow8`)
        // while destroying coordinate alignment!
        let mm_raw = &rows[2];
        let mm_gl = &rows[3];
        assert_eq!(mm_raw.f_hinges.deg, mm_gl.f_hinges.deg);
        assert_eq!(
            mm_raw.f_hinges.affine_deriv_count,
            mm_gl.f_hinges.affine_deriv_count
        );
        assert_eq!(
            mm_raw.f_hinges.flat_2plane_count,
            mm_gl.f_hinges.flat_2plane_count
        );
        assert!((mm_raw.f_hinges.u3_pow8 - mm_gl.f_hinges.u3_pow8).abs() < 1e-11);
        // Nonlinear Feistel kills affine first-derivatives `affD`, yet MM retains its `M/2`-dim
        // hidden flat half-space in second derivatives (`flat_2plane_count >= C(2^{M/2} - 1, 2)`)!
        let half_nz = (1usize << (m / 2)) - 1;
        let min_mm_2planes = half_nz * (half_nz - 1) / 2;
        assert!(mm_gl.f_hinges.flat_2plane_count >= min_mm_2planes);

        // Row 4 = Dillon PS_ap + GL-Mask: maximal bent degree `M/2`, ZERO affine derivatives,
        // ZERO linear kernel of `P(x, y)` (`ker == 0.0`), and `4^M * ||P||_{U^2}^4` collapsed
        // exponentially from `2^M` (quadratic) down to `O(2^{M/2})`!
        let dillon = &rows[4];
        assert_eq!(dillon.f_hinges.deg, m / 2);
        assert_eq!(dillon.g_hinges.deg, m / 2);
        assert_eq!(dillon.f_hinges.affine_deriv_count, 0);
        assert_eq!(dillon.yes_joint.joint_linear_kernel_size, 1); // trivial {(0, 0)} only -> dim 0.0!
        assert!(dillon.yes_joint.joint_linear_kernel_dim.abs() < 1e-12);
        if m >= 8 {
            assert!(
                dillon.yes_joint.joint_u2_scaled_by_4pow_m < (1usize << (m / 2)) as f64,
                "Dillon PS_ap M={m}: expected < 2^(M/2), got {}",
                dillon.yes_joint.joint_u2_scaled_by_4pow_m
            );
        }
    }

    // Also inspect a concrete compiled quantum circuit folded to 2-Forrelation (`M = 10` bits)
    let c_bell = vec![GateCode::H(0)];
    let (m_e, even_fs) = compile_circuit_to_even_kforr(1, &c_bell);
    let (big_m, f_circ, g_circ) = fold_even_kforr_to_2forr(m_e, &even_fs);
    let f_h = analyze_single_func(big_m, &f_circ);
    let g_h = analyze_single_func(big_m, &g_circ);
    let j_h = analyze_joint_phase(big_m, &f_circ, &g_circ);
    println!(
        "\nCompiled 1-qubit H(0) -> folded 2-Forr M={big_m}: deg(f,g)=({},{}), Phi={:+.6}, 4^M*U2={:.3}, ker_dim={:.1}",
        f_h.deg, g_h.deg, j_h.phi, j_h.joint_u2_scaled_by_4pow_m, j_h.joint_linear_kernel_dim
    );
    assert!(f_h.deg <= 3 && g_h.deg <= 3);
}
