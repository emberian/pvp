//! Mechanized Rust-to-Lean Golden-Vector Parity Suite.
//!
//! Paired 1-to-1 with `lean/PvPCore/GoldenVectorAssurance.lean` (prefix `gva_`).
//! Asserts identical hardcoded integer and bitmask golden vectors independently computed by
//! Rust runtime algorithms and Lean 4 kernel `decide` theorems across seven subsystems:
//! 1. `GF(16)` and `GF(32)` arithmetic and prime-5 Kloosterman matrix entries.
//! 2. Permuted ROBP `2`-Forrelation non-involution `pi = [1, 2, 0, 3]` direction pin.
//! 3. ROBP Walsh transfer, `O(w^2)` prefix marginals, and `2`-, `3`-, `4`-Forrelation sums.
//! 4. Width-3 `11/4` tight 3-step witness trajectory and `n = 3` MCSP Toffoli certificates.
//! 5. Characteristic-2 Frobenius-truncated jet `J_2(4)` and `F_4`-even projection.
//! 6. 3D cubical torus homology (`d = 3, l = 4, m = 2`) Ising droplet volume and surface tension.
//! 7. 4-pass reversible catalytic `IP_2` streaming trajectory (`N = 4`).

use pvp_core_rs::catalytic_ip2_stream::{
    BitVec, run_four_pass_catalytic_ip2, run_four_pass_gate_level,
};
use pvp_core_rs::crossed_robp_k4::{
    exact_4forr_same_order_i256, right_paired_half_amp_i128, robp_read_once_cnf_width3,
};
use pvp_core_rs::extremal_forr_crypt::{
    gf2_invert, gf2m_mul, gf2m_pow, gf2m_trace, verify_width3_contraction_exact,
    width3_tight_3step_witness_trajectory,
};
use pvp_core_rs::homological_peierls::CubicalTorusComplex;
use pvp_core_rs::kasami_jet_crypt::{Jet2Poly, quad_lie_action};
use pvp_core_rs::mcsp_quantum::{
    RevGate, oracle_perm16_of_tt3, pack_perm16, perm16_is_odd, synthesize_n3_all_256,
};
use pvp_core_rs::prime_kloosterman_qsvt::{
    PhaseModulation, PrimeKloostermanUnitary, eval_semi_bent_odd, prime_field_poly,
    verify_prime_field_inversion,
};
use pvp_core_rs::psap_kloosterman_frontier::{
    ext_primitive_poly, gf2_mat_add, gf2_mat_id, gf2_mat_mul,
};
use pvp_core_rs::robp_forr::{
    build_bent_matching_robp, cutwidth_robp_2forr_sum, exact_2forr_sum_fwht,
    same_order_robp_2forr_sum,
};
use pvp_core_rs::robp_kforr_bpp::{
    RobpFourierSampler, exact_3forr_fwht, exact_4forr_fwht, robp_permuted_bent_matching,
    robp_walsh_at_point_u64,
};

fn mask_to_bits4(mask: u64) -> [bool; 4] {
    [
        (mask & 1) != 0,
        ((mask >> 1) & 1) != 0,
        ((mask >> 2) & 1) != 0,
        ((mask >> 3) & 1) != 0,
    ]
}

fn bitvec_to_mask4(bv: &BitVec) -> u64 {
    assert_eq!(bv.len(), 4);
    let mut m = 0u64;
    for i in 0..4 {
        if bv.get(i) {
            m |= 1u64 << i;
        }
    }
    m
}

fn pack_jet4_mask(jet: &Jet2Poly) -> u64 {
    assert_eq!(jet.n, 4);
    let mut mask = 0u64;
    for &m in &jet.monomials {
        assert!(m < 16);
        mask |= 1u64 << m;
    }
    mask
}

#[test]
fn test_gva_gf16_gf32_kloosterman_vectors() {
    // Polynomial modulus parity across Rust modules and Lean (sek_gf16 / pks_gf32).
    let poly16 = ext_primitive_poly(4);
    let poly32 = prime_field_poly(5);
    assert_eq!(poly16, 0x13);
    assert_eq!(prime_field_poly(4), 0x13);
    assert_eq!(poly32, 37);
    assert_eq!(ext_primitive_poly(5), 37);
    assert!(verify_prime_field_inversion(4));
    assert!(verify_prime_field_inversion(5));

    // GF(16) multiplication triples matching Lean gva_gf16_gf32_kloosterman_vectors.
    for &(a, b, expected) in &[(3u64, 5u64, 15u64), (7, 11, 4), (9, 13, 15), (6, 7, 1)] {
        assert_eq!(gf2m_mul(a, b, 4, poly16), expected);
    }

    // GF(16) inversion pairs (x -> x^14 with 0 -> 0).
    let gf16_inv = |x: u64| -> u64 {
        if x == 0 { 0 } else { gf2m_pow(x, 14, 4, poly16) }
    };
    for &(x, expected) in &[(0u64, 0u64), (3, 14), (6, 7), (11, 5), (15, 8)] {
        assert_eq!(gf16_inv(x), expected);
    }

    // GF(16) full 16-bit trace mask and sample points.
    let mut tr16_mask = 0u32;
    for x in 0..16u64 {
        if gf2m_trace(x, 4, poly16) != 0 {
            tr16_mask |= 1u32 << x;
        }
    }
    assert_eq!(tr16_mask, 0xff00);
    assert_eq!(gf2m_trace(3, 4, poly16), 0);
    assert_eq!(gf2m_trace(6, 4, poly16), 0);
    assert_eq!(gf2m_trace(8, 4, poly16), 1);
    assert_eq!(gf2m_trace(15, 4, poly16), 1);

    // GF(32) multiplication triples.
    for &(a, b, expected) in &[(3u64, 7u64, 9u64), (13, 19, 25), (21, 26, 1), (29, 31, 9)] {
        assert_eq!(gf2m_mul(a, b, 5, poly32), expected);
    }

    // GF(32) inversion pairs (x -> x^30 with 0 -> 0).
    let gf32_inv = |x: u64| -> u64 {
        if x == 0 { 0 } else { gf2m_pow(x, 30, 5, poly32) }
    };
    for &(x, expected) in &[(0u64, 0u64), (2, 18), (5, 23), (21, 26), (27, 31)] {
        assert_eq!(gf32_inv(x), expected);
    }

    // GF(32) full 32-bit trace mask.
    let mut tr32_mask = 0u64;
    for x in 0..32u64 {
        if gf2m_trace(x, 5, poly32) != 0 {
            tr32_mask |= 1u64 << x;
        }
    }
    assert_eq!(tr32_mask, 0x55aa_55aa);

    // Prime-5 Kloosterman matrices 8 * W_base and 8 * W_sb at 6 concrete (u, v) coordinates.
    let w_base = PrimeKloostermanUnitary::build(5, PhaseModulation::PureTrace { alpha: 0 });
    let w_sb = PrimeKloostermanUnitary::build(5, PhaseModulation::SemiBent { alpha: 0, rot: 0 });
    let dense_base = w_base.to_dense();
    let dense_sb = w_sb.to_dense();

    let golden_k32: &[(usize, usize, i32, i32)] = &[
        (0, 0, 8, 2),
        (1, 19, 3, 2),
        (4, 8, 1, 4),
        (10, 1, -1, -4),
        (26, 7, 1, -5),
        (31, 21, 3, -1),
    ];

    for &(u, v, exp_base8, exp_sb8) in golden_k32 {
        let b8_f64 = 8.0 * dense_base[u * 32 + v];
        let s8_f64 = 8.0 * dense_sb[u * 32 + v];
        assert!(
            (b8_f64 - (exp_base8 as f64)).abs() < 1e-12,
            "8*W_base({}, {}) mismatch: got {}, expected {}",
            u,
            v,
            b8_f64,
            exp_base8
        );
        assert!(
            (s8_f64 - (exp_sb8 as f64)).abs() < 1e-12,
            "8*W_sb({}, {}) mismatch: got {}, expected {}",
            u,
            v,
            s8_f64,
            exp_sb8
        );

        // Also cross-check against exact integer 32-scaled Kloosterman sums.
        let mut raw_base32 = 0i32;
        let mut raw_sb32 = 0i32;
        for x in 0..32usize {
            let inv_x = w_base.inv_table[x];
            let dot_ux = ((u & x).count_ones() & 1) as u8;
            let dot_vinv = ((v & inv_x).count_ones() & 1) as u8;
            let sb = eval_semi_bent_odd(5, 0, x as u64);
            raw_base32 += if (dot_ux ^ dot_vinv) != 0 { -1 } else { 1 };
            raw_sb32 += if (dot_ux ^ sb ^ dot_vinv) != 0 { -1 } else { 1 };
        }
        assert_eq!(raw_base32, 4 * exp_base8);
        assert_eq!(raw_sb32, 4 * exp_sb8);
    }
    println!("[GVA-1] GF(16), GF(32), and prime-5 Kloosterman golden vectors verified");
}

#[test]
fn test_gva_permuted_robp_convention_vector() {
    // Audit P3-1: non-involution 3-cycle pi = [1, 2, 0, 3] vs inverse pi_inv = [2, 0, 1, 3].
    let pi = vec![1usize, 2, 0, 3];
    let pi_inv = vec![2usize, 0, 1, 3];
    assert_ne!(pi, pi_inv);
    for i in 0..4 {
        assert_eq!(pi_inv[pi[i]], i);
        assert_eq!(pi[pi_inv[i]], i);
    }

    // Lean's `fun x => (bentMatchingROBP 2).eval (fun i => x (pi i))` reads input bit `pi[i]`
    // at layer `i`, which corresponds directly to `Robp::with_order(pi)` (and NOT `pi_inv`).
    let base_bent = build_bent_matching_robp(2);
    let f_pi = base_bent.with_order(pi.clone()).unwrap();
    let f_pi_alt = robp_permuted_bent_matching(2, pi.clone()).unwrap();
    let f_pi_inv = base_bent.with_order(pi_inv.clone()).unwrap();

    let mut tt_pi = 0u32;
    let mut tt_pi_inv = 0u32;
    for x in 0..16u64 {
        assert_eq!(f_pi.eval_u64(x), f_pi_alt.eval_u64(x));
        if f_pi.eval_u64(x) {
            tt_pi |= 1u32 << x;
        }
        if f_pi_inv.eval_u64(x) {
            tt_pi_inv |= 1u32 << x;
        }
    }
    assert_eq!(tt_pi, 0x6ac0);
    assert_eq!(tt_pi_inv, 0x6ca0);
    assert_ne!(tt_pi, tt_pi_inv);

    // g_1(x) = (x_0 & x_1) ^ x_2 and asymmetric discriminator g_2(x) = (x_0 & x_3) ^ x_1.
    let g1 = |x: u64| -> bool { (((x & 1) & ((x >> 1) & 1)) ^ ((x >> 2) & 1)) != 0 };
    let g2 = |x: u64| -> bool { (((x & 1) & ((x >> 3) & 1)) ^ ((x >> 1) & 1)) != 0 };

    let s_pi_g1 = exact_2forr_sum_fwht(4, |x| f_pi.eval_u64(x), g1);
    let s_pi_g2 = exact_2forr_sum_fwht(4, |x| f_pi.eval_u64(x), g2);
    let s_pi_inv_g2 = exact_2forr_sum_fwht(4, |x| f_pi_inv.eval_u64(x), g2);

    assert_eq!(s_pi_g1, 16);
    assert_eq!(s_pi_g2, 32);
    assert_eq!(s_pi_inv_g2, 16);
    assert_ne!(s_pi_g2, s_pi_inv_g2);

    // Also verify bounded-cutwidth ROBP 2-Forrelation DP agrees when g_2 is compiled as an ROBP.
    // g_2(x_0, x_1, x_2, x_3) in order [0, 3, 1, 2] is (x_0 & x_3) ^ x_1 (width 4).
    let g2_robp = {
        let mut r = build_bent_matching_robp(2)
            .with_order(vec![0, 3, 1, 2])
            .unwrap();
        // Replace second pair (x_1 & x_2) by linear x_1: at layer 2 (var 1), toggle parity on bit=1;
        // at layer 3 (var 2), identity on all states.
        r.trans[2] = vec![[0, 2], [0, 2], [2, 0], [2, 0]];
        r.trans[3] = vec![[0, 0], [1, 1], [2, 2], [3, 3]];
        r
    };
    for x in 0..16u64 {
        assert_eq!(g2_robp.eval_u64(x), g2(x));
    }
    assert_eq!(cutwidth_robp_2forr_sum(&f_pi, &g2_robp, 4).unwrap().0, 32);
    assert_eq!(
        cutwidth_robp_2forr_sum(&f_pi_inv, &g2_robp, 4).unwrap().0,
        16
    );
    println!(
        "[GVA-2] Permuted ROBP non-involution pi convention locked: S(f_pi, g1)={}, S(f_pi, g2)={} vs S(f_pi_inv, g2)={}",
        s_pi_g1, s_pi_g2, s_pi_inv_g2
    );
}

#[test]
fn test_gva_robp_kforr_vectors() {
    let b4 = build_bent_matching_robp(2);
    let c4 = robp_read_once_cnf_width3(&[vec![false, true], vec![false, false]], vec![0, 1, 2, 3])
        .unwrap();

    // Exact Walsh values at masks [0, 3, 5, 15].
    for &(mask, exp_b, exp_c) in &[(0u64, 4i128, -2i128), (3, -4, -6), (5, 4, -2), (15, 4, 2)] {
        assert_eq!(robp_walsh_at_point_u64(&b4, mask).unwrap(), exp_b);
        assert_eq!(robp_walsh_at_point_u64(&c4, mask).unwrap(), exp_c);
    }

    // Exact O(n w^2) quadratic-form prefix marginals along y = [true, false, true, true] (mask 13).
    let y_path = [true, false, true, true];
    let sampler_b = RobpFourierSampler::new(b4.clone()).unwrap();
    let sampler_c = RobpFourierSampler::new(c4.clone()).unwrap();
    let exp_marg_b = [256i128, 128, 64, 32, 16];
    let exp_marg_c = [256i128, 96, 48, 8, 4];
    for k in 0..=4 {
        assert_eq!(
            sampler_b
                .prefix_marginal(&y_path[..k])
                .unwrap()
                .to_i128()
                .unwrap(),
            exp_marg_b[k]
        );
        assert_eq!(
            sampler_c
                .prefix_marginal(&y_path[..k])
                .unwrap()
                .to_i128()
                .unwrap(),
            exp_marg_c[k]
        );
    }

    // 2-Forrelation sum.
    assert_eq!(same_order_robp_2forr_sum(&b4, &c4).unwrap(), 8);
    assert_eq!(
        exact_2forr_sum_fwht(4, |x| b4.eval_u64(x), |y| c4.eval_u64(y)),
        8
    );

    // 3-Forrelation sums (normalized Phi_3 * 2^{2n} = Phi_3 * 256).
    let phi3_bcb = exact_3forr_fwht(&b4, |y| c4.eval_u64(y as u64), &b4);
    let phi3_cbc = exact_3forr_fwht(&c4, |y| b4.eval_u64(y as u64), &c4);
    assert!((phi3_bcb * 256.0 - (-32.0)).abs() < 1e-12);
    assert!((phi3_cbc * 256.0 - 80.0).abs() < 1e-12);

    // Right-half 4-Forrelation integer amplitudes crk4_rightHalfAmpInt(C4, B4; y).
    for &(mask, exp_rh) in &[(0u64, 8i128), (3, -8), (5, 8), (13, 8)] {
        let y_bits = mask_to_bits4(mask);
        assert_eq!(right_paired_half_amp_i128(&c4, &b4, &y_bits).unwrap(), exp_rh);
    }

    // 4-Forrelation integer sum (normalized Phi_4 * 2^{5n/2} = Phi_4 * 1024).
    let s4_exact = exact_4forr_same_order_i256(&b4, &c4, &c4, &b4)
        .unwrap()
        .to_i128()
        .unwrap();
    assert_eq!(s4_exact, -320);
    let phi4_fwht = exact_4forr_fwht(
        &b4,
        |y| c4.eval_u64(y as u64),
        |z| c4.eval_u64(z as u64),
        &b4,
    );
    assert!((phi4_fwht * 1024.0 - (-320.0)).abs() < 1e-12);
    println!("[GVA-3] ROBP Walsh, prefix marginals, and 2/3/4-Forrelation golden vectors verified");
}

#[test]
fn test_gva_width3_and_mcsp_vectors() {
    // Audit P3-2: exact tight 3-step width-3 witness trajectory and exhaustive contraction cert.
    let (step1, step2, step3, witness_sum) = width3_tight_3step_witness_trajectory();
    assert_eq!(step1, [[2, -1, -1], [0, -1, 1]]);
    assert_eq!(
        step2,
        [[1, -3, 2], [3, -1, -2], [-1, 1, 0], [1, -1, 0]]
    );
    assert_eq!(
        step3,
        [
            [3, -2, -1],
            [-1, -4, 5],
            [1, 2, -3],
            [5, -4, -1],
            [-1, 0, 1],
            [-1, 2, -1],
            [1, 0, -1],
            [1, -2, 1],
        ]
    );
    assert_eq!(witness_sum, 44);

    let cert = verify_width3_contraction_exact();
    assert_eq!(cert.max_1step_scaled, 6);
    assert_eq!(cert.max_2step_scaled, 16);
    assert_eq!(cert.max_3step_scaled, 44);
    assert_eq!(cert.witness_3step_scaled, 44);
    assert_eq!(cert.max_4step_scaled, 120);
    assert!(cert.all_reachable_zero_sum);
    assert!(cert.all_reachable_1step_le_3x);

    // Audit P3-3: n = 3 reversible Toffoli certificates for AND_3 (0x80) and MAJ_3 (0xE8).
    let report = synthesize_n3_all_256();
    assert_eq!(report.output_wire_min_size[0x80], 3);
    assert_eq!(report.clean_4wire_oracle_size[0x80], None);
    assert!(perm16_is_odd(oracle_perm16_of_tt3(0x80)));
    assert_eq!(report.catalytic_5wire_oracle_size[0x80], 4);

    assert_eq!(report.output_wire_min_size[0xE8], 3);
    assert_eq!(report.clean_4wire_oracle_size[0xE8], Some(3));
    assert!(!perm16_is_odd(oracle_perm16_of_tt3(0xE8)));

    let apply_u8_4 = |wires: &mut [u8; 4], g: RevGate| match g {
        RevGate::X(q) => wires[q as usize] = !wires[q as usize],
        RevGate::Cnot(c, t) => wires[t as usize] ^= wires[c as usize],
        RevGate::Toffoli(c1, c2, t) => {
            wires[t as usize] ^= wires[c1 as usize] & wires[c2 as usize];
        }
    };
    let apply_u16_4 = |wires: &mut [u16; 4], g: RevGate| match g {
        RevGate::X(q) => wires[q as usize] = !wires[q as usize],
        RevGate::Cnot(c, t) => wires[t as usize] ^= wires[c as usize],
        RevGate::Toffoli(c1, c2, t) => {
            wires[t as usize] ^= wires[c1 as usize] & wires[c2 as usize];
        }
    };

    // 3-gate 4-wire AND_3 output certificate matching Lean gva_and3OutCircuit4.
    let and3_out_circ = [
        RevGate::Toffoli(0, 1, 3),
        RevGate::Toffoli(2, 3, 0),
        RevGate::Toffoli(0, 1, 3),
    ];
    let mut w_and3 = [0xAAu8, 0xCC, 0xF0, 0x00];
    for g in and3_out_circ {
        apply_u8_4(&mut w_and3, g);
    }
    assert_eq!(w_and3, [0x2A, 0xCC, 0xF0, 0x80]);

    // 3-gate 4-wire MAJ_3 clean-oracle certificate matching Lean gva_maj3CleanCircuit4.
    let maj3_clean_circ = [
        RevGate::Toffoli(0, 1, 3),
        RevGate::Toffoli(0, 2, 3),
        RevGate::Toffoli(1, 2, 3),
    ];
    let mut w_maj3 = [0xAAAAu16, 0xCCCC, 0xF0F0, 0xFF00];
    for g in maj3_clean_circ {
        apply_u16_4(&mut w_maj3, g);
    }
    assert_eq!(pack_perm16(&w_maj3), oracle_perm16_of_tt3(0xE8));

    // 4-gate 5-wire Barenco catalytic clean-oracle certificate for AND_3 matching Lean gva_and3CatCircuit5.
    let and3_cat_circ = [
        (0usize, 1usize, 4usize),
        (2, 4, 3),
        (0, 1, 4),
        (2, 4, 3),
    ];
    for s in 0..32u8 {
        let mut bits = [
            (s & 1) != 0,
            ((s >> 1) & 1) != 0,
            ((s >> 2) & 1) != 0,
            ((s >> 3) & 1) != 0,
            ((s >> 4) & 1) != 0,
        ];
        let orig = bits;
        for &(c1, c2, t) in &and3_cat_circ {
            bits[t] ^= bits[c1] && bits[c2];
        }
        let and3 = orig[0] && orig[1] && orig[2];
        assert_eq!(
            bits,
            [orig[0], orig[1], orig[2], orig[3] ^ and3, orig[4]]
        );
    }
    println!(
        "[GVA-4] Width-3 44/16 tight witness ({} reachable zero-sum vectors) and MCSP n=3 certificates verified",
        cert.distinct_reachable_vec_count
    );
}

#[test]
fn test_gva_kasami_jet_vectors() {
    // J_2(4) exterior multiplication and GL(4, F_2) action on all 16 bitmasks 0..16.
    let f = Jet2Poly::from_monomials(4, vec![0, 1, 6]);
    let g = Jet2Poly::from_monomials(4, vec![2, 4, 9]);
    assert_eq!(pack_jet4_mask(&f), 67);
    assert_eq!(pack_jet4_mask(&g), 532);

    let prod = f.mul(&g);
    assert_eq!(prod.monomials, vec![2, 3, 4, 5, 9, 15]);
    assert_eq!(pack_jet4_mask(&prod), 33340);
    for m in 0..16u64 {
        let in_prod = prod.monomials.binary_search(&m).is_ok();
        let in_golden = ((33340u64 >> m) & 1) != 0;
        assert_eq!(in_prod, in_golden);
    }

    let a_mat = vec![3u64, 6, 12, 8];
    let a_inv = gf2_invert(&a_mat).expect("A must be invertible over GF(2)");
    assert_eq!(a_inv, vec![15u64, 14, 12, 8]);
    assert_eq!(gf2_mat_mul(&a_mat, &a_inv, 4), gf2_mat_id(4));
    assert_eq!(gf2_mat_mul(&a_inv, &a_mat, 4), gf2_mat_id(4));

    let act = f.apply_gl(&a_mat);
    assert_eq!(act.monomials, vec![0, 1, 2, 6, 10, 12]);
    assert_eq!(pack_jet4_mask(&act), 5191);
    for m in 0..16u64 {
        let in_act = act.monomials.binary_search(&m).is_ok();
        let in_golden = ((5191u64 >> m) & 1) != 0;
        assert_eq!(in_act, in_golden);
    }
    assert_eq!(act.apply_gl(&a_inv), f);

    // F_4-even projection Pi_even(M_omega, Q) = Q ^ Delta_{M_omega}(Q).
    let m_omega = vec![2u64, 3, 12, 4];
    let m2 = gf2_mat_mul(&m_omega, &m_omega, 4);
    let min_poly = gf2_mat_add(&gf2_mat_add(&m2, &m_omega), &gf2_mat_id(4));
    assert_eq!(min_poly, vec![0, 0, 0, 0]);

    let q_mat = vec![14u64, 1, 9, 5];
    let dq = quad_lie_action(&m_omega, &q_mat, 4);
    assert_eq!(dq, vec![10u64, 13, 10, 7]);

    let q_even = gf2_mat_add(&q_mat, &dq);
    assert_eq!(q_even, vec![4u64, 12, 3, 2]);

    let dq_even = quad_lie_action(&m_omega, &q_even, 4);
    assert_eq!(dq_even, vec![0, 0, 0, 0]);
    assert_eq!(gf2_mat_add(&q_even, &dq_even), q_even);
    println!("[GVA-5] Kasami J_2(4) multiplication, GL(4, F_2) action, and F_4-even projection verified");
}

#[test]
fn test_gva_homological_vectors() {
    // 3D cubical torus T_4^3 (d = 3, l = 4) with Ising droplet side m = 2.
    let complex = CubicalTorusComplex::new(3, 4);
    let d0 = complex.coboundary_map(0);
    let d1 = complex.coboundary_map(1);
    let b3 = complex.boundary_map(3);

    let droplet = complex.ising_droplet(2);
    let cob_droplet = d0.apply(&droplet);
    let cob2_droplet = d1.apply(&cob_droplet);
    let dual_droplet = complex.poincare_dual(0, &droplet);
    let bdry_dual = b3.apply(&dual_droplet);

    assert_eq!(droplet.weight(), 8);
    assert_eq!(cob_droplet.weight(), 24);
    assert_eq!(cob2_droplet.weight(), 0);
    assert_eq!(dual_droplet.weight(), 8);
    assert_eq!(bdry_dual.weight(), 24);

    // Pointwise cell checks matching Lean gva_homological_vectors.
    let v_111 = complex.encode_vertex(&[1, 1, 1]);
    let v_211 = complex.encode_vertex(&[2, 1, 1]);
    assert!(droplet.get(complex.encode_cell(0b000, v_111)));
    assert!(!droplet.get(complex.encode_cell(0b000, v_211)));

    let v_000 = complex.encode_vertex(&[0, 0, 0]);
    let v_100 = complex.encode_vertex(&[1, 0, 0]);
    let v_300 = complex.encode_vertex(&[3, 0, 0]);
    assert!(!cob_droplet.get(complex.encode_cell(0b001, v_000)));
    assert!(cob_droplet.get(complex.encode_cell(0b001, v_100)));
    assert!(cob_droplet.get(complex.encode_cell(0b001, v_300)));

    assert_eq!(
        [
            complex.betti_number(0),
            complex.betti_number(1),
            complex.betti_number(2),
            complex.betti_number(3),
        ],
        [1, 3, 3, 1]
    );
    println!("[GVA-6] 3D cubical torus Ising droplet (8) and coboundary surface tension (24) verified");
}

#[test]
fn test_gva_catalytic_ip2_vectors() {
    // Step-by-step 4-pass catalytic IP_2 trajectories on N = 4 bits matching Lean gva_catalytic_ip2_vectors.
    let check_case = |x_m: u64,
                      y_m: u64,
                      tau0_m: u64,
                      expected_passes: [(u64, bool); 4],
                      expected_ip2: bool| {
        let x = BitVec::from_u64(4, x_m);
        let y = BitVec::from_u64(4, y_m);
        let tau0 = BitVec::from_u64(4, tau0_m);

        let mut tau = tau0.clone();
        let mut acc = false;

        // Pass 1 (CNOT stream reading x)
        tau.pass_cnot_in_place(&x);
        assert_eq!((bitvec_to_mask4(&tau), acc), expected_passes[0]);

        // Pass 2 (Toffoli stream reading y)
        tau.pass_toffoli_in_place(&y, &mut acc);
        assert_eq!((bitvec_to_mask4(&tau), acc), expected_passes[1]);

        // Pass 3 (CNOT stream reading x)
        tau.pass_cnot_in_place(&x);
        assert_eq!((bitvec_to_mask4(&tau), acc), expected_passes[2]);

        // Pass 4 (Toffoli stream reading y)
        tau.pass_toffoli_in_place(&y, &mut acc);
        assert_eq!((bitvec_to_mask4(&tau), acc), expected_passes[3]);
        assert_eq!(bitvec_to_mask4(&tau), tau0_m);
        assert_eq!(acc, expected_ip2);

        let (res, final_tau) = run_four_pass_catalytic_ip2(&x, &y, &tau0);
        assert_eq!(res.output_bit, expected_ip2);
        assert_eq!(res.expected_ip2, expected_ip2);
        assert!(res.tau_restored_after_pass3);
        assert!(res.tau_restored_final);
        assert_eq!(bitvec_to_mask4(&final_tau), tau0_m);

        let (gate_acc, gate_tau) = run_four_pass_gate_level(&x, &y, &tau0);
        assert_eq!(gate_acc, expected_ip2);
        assert_eq!(bitvec_to_mask4(&gate_tau), tau0_m);
    };

    // Case 0: x = 11 (0b1011), y = 13 (0b1101), tau_0 = 6 (0b0110) -> P1=(13,false), P2=(13,true), P3=(6,true), P4=(6,false)
    check_case(
        11,
        13,
        6,
        [(13, false), (13, true), (6, true), (6, false)],
        false,
    );

    // Case 1: x = 3 (0b0011), y = 13 (0b1101), tau_0 = 11 (0b1011) -> P1=(8,false), P2=(8,true), P3=(11,true), P4=(11,true)
    check_case(
        3,
        13,
        11,
        [(8, false), (8, true), (11, true), (11, true)],
        true,
    );
    println!("[GVA-7] 4-pass reversible catalytic IP_2 intermediate trajectories verified");
}
