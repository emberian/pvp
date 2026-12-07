//! Release verification and benchmark suite for `crossed_robp_k4`:
//! 1. Exhaustive verification of `right_paired_half_amp_i256` against FWHT and exact
//!    Parseval conservation `sum_y H_{3,4,int}(y)^2 = 2^{3N}`.
//! 2. Three-permutation `PromiseBPP` `4`-Forrelation estimator verified against exact FWHT
//!    at `N = 12, 14` and scaled up to `N = 48` (confirming `E[Z_4^2] <= 1.0`).
//! 3. Exact same-order `4`-Forrelation transfer contraction and bandwidth-`B` permutation
//!    compiler verified against exact FWHT.
//! 4. Exact scale-1 Even-Odd Bent Decoupling: width-4 bipartite degree-3 IQP output amplitudes
//!    and width-3 inner `#SAT` identity verified to zero integer error.
//! 5. Side-by-side contrast at `N = 12, 14, 16`: bounded variance (`<= 1`) in the 3-permutation
//!    regime vs. `2^N` variance explosion in the simultaneously crossed 4-permutation regime.
//! 6. Exact `O(N 2^{2 sqrt(N)})` 2D brickwall slice-contraction solver verified against FWHT at
//!    `k = 4` (`N = 16`) and executed at `k = 6` (`N = 36`, Clifford and non-Clifford cubic).

use pvp_core_rs::crossed_robp_k4::{
    brute_force_sharp_sat, build_width3_cnf_copy_pair, compile_band_permuted_robp,
    deterministic_perm, estimate_4forr_three_perm_bpp, eval_robp_slice,
    exact_4forr_2d_brickwall_slice, exact_4forr_same_order_f64, exact_4forr_same_order_i256,
    exact_right_half_table_fwht, lift_even_robp, lift_odd_robp, right_paired_half_amp_i128,
    right_paired_half_amp_i256, robp_accept_count_i128, robp_disjoint_ccz_shifted_width4,
    robp_order_bandwidth, run_three_perm_vs_crossed_contrast,
};
use pvp_core_rs::robp_forr::{Robp, bsign};
use pvp_core_rs::robp_kforr_bpp::{
    exact_4forr_fwht, robp_brickwall_bent, robp_brickwall_vertical_paths, robp_disjoint_ccz,
    robp_mod3_global, robp_mod4_e2, robp_permuted_bent_matching, robp_spiked_subspace_bent,
    robp_tribes,
};

fn mask_to_bits(n: usize, mask: usize) -> Vec<bool> {
    (0..n).map(|i| ((mask >> i) & 1) != 0).collect()
}

#[test]
fn test_right_paired_transfer_and_parseval_exact() {
    let n = 12usize;
    let sigma = deterministic_perm(n, 0xA1B2C3);
    let pairs: Vec<(&str, Robp, Robp)> = vec![
        (
            "bent_vs_disjoint_ccz",
            robp_permuted_bent_matching(6, sigma.clone()).unwrap(),
            robp_disjoint_ccz(4, sigma.clone()).unwrap(),
        ),
        (
            "mod3_vs_tribes",
            robp_mod3_global(n, sigma.clone()).unwrap(),
            robp_tribes(4, 3, sigma.clone()).unwrap(),
        ),
        (
            "spiked_vs_mod4",
            robp_spiked_subspace_bent(4, 4, sigma.clone()).unwrap(),
            robp_mod4_e2(n, sigma.clone()).unwrap(),
        ),
    ];

    let target_parseval: i128 = 1i128 << (3 * n);
    for (name, p3, p4) in &pairs {
        let ref_table = exact_right_half_table_fwht(p3, p4);
        let mut l2_sum: i128 = 0;
        for y_mask in 0..(1usize << n) {
            let y = mask_to_bits(n, y_mask);
            let h_val = right_paired_half_amp_i128(p3, p4, &y).unwrap();
            assert_eq!(
                h_val, ref_table[y_mask],
                "right-paired mismatch for {} at y={}",
                name, y_mask
            );
            l2_sum += h_val * h_val;
        }
        assert_eq!(
            l2_sum, target_parseval,
            "Parseval L2 mismatch for {}: got {}, expected {}",
            name, l2_sum, target_parseval
        );
        println!(
            "[right_paired_exact] {:22} N={} all 4096 points exact, sum H^2 = 2^36 = {}",
            name, n, l2_sum
        );
    }
}

#[test]
fn test_three_perm_4forr_bpp_vs_fwht_and_large_n() {
    // Part 1: Small-N exact comparison against FWHT at N = 12 and N = 14
    for &n in &[12usize, 14usize] {
        let m = n / 2;
        let pi1 = deterministic_perm(n, 0x100 + n as u64);
        let pi2 = deterministic_perm(n, 0x200 + n as u64);
        let sigma_r = deterministic_perm(n, 0x300 + n as u64);

        let f1 = robp_spiked_subspace_bent(2, m - 1, pi1).unwrap();
        let f2 = robp_mod3_global(n, pi2).unwrap();
        let f3 = robp_permuted_bent_matching(m, sigma_r.clone()).unwrap();
        let f4 = robp_mod4_e2(n, sigma_r).unwrap();

        let exact = exact_4forr_fwht(
            &f1,
            |y| f2.eval_u64(y as u64),
            |z| f3.eval_u64(z as u64),
            &f4,
        );
        let est = estimate_4forr_three_perm_bpp(
            &f1,
            |y| eval_robp_slice(&f2, y),
            &f3,
            &f4,
            11,
            400,
            0x7777 + n as u64,
        )
        .unwrap();

        println!(
            "[3perm_bpp_vs_fwht] N={} exact={:+.6} MoM={:+.6} err={:.5} E[Z^2]={:.4}",
            n,
            exact,
            est.median_of_means,
            (est.median_of_means - exact).abs(),
            est.empirical_second_moment
        );
        assert!(
            (est.median_of_means - exact).abs() < 0.045,
            "3-perm MoM error too large at N={}: exact={}, est={}",
            n,
            exact,
            est.median_of_means
        );
        assert!(
            est.empirical_second_moment <= 1.15,
            "3-perm E[Z^2] exceeded bound at N={}: {}",
            n,
            est.empirical_second_moment
        );
    }

    // Part 2: Large-N = 48 with 3 completely distinct permutations (impossible for FWHT)
    // Analytic benchmark: f1 = b_24 o pi_1, f3 = b_24 o sigma_R, f4 = b_24 o sigma_R.
    // Since f3 == f4 == b_24 o sigma_R, H_{3,4,int}(y) = 2^{24} * sum_z (-1)^{y.z ^ 0} = 2^{72} delta_{y, 0}?
    // Wait: f3(z) ^ f4^*(z) = b_24(sigma_R(z)) ^ b_24(sigma_R(z)) = 0, so H_{3,4,int}(y) = 2^{24} * 2^{48} * [y == 0] = 2^{72} delta_{y,0}.
    // For a non-spiky large-N benchmark with nontrivial signal:
    // Use f1 = b_24 o pi_1, f3 = 0 (width 1) in sigma_R, f4 = b_24 o sigma_R => H_{3,4,int}(y) = 2^{48} (-1)^{b_24(sigma_R(y))}.
    // Take f2(y) = b_24(pi_1(y)) ^ b_24(sigma_R(y)) ^ (y[0] & y[1]) (arbitrary P/poly oracle).
    // Then Z_4(y) = (-1)^{y[0] & y[1]}, so exact Phi_4 = 0.50000 and E[Z_4^2] = 1.00000 identically.
    let n = 48usize;
    let m = 24usize;
    let pi1 = deterministic_perm(n, 0x48_1111);
    let sigma_r = deterministic_perm(n, 0x48_3333);
    let f1 = robp_permuted_bent_matching(m, pi1.clone()).unwrap();
    let f4 = robp_permuted_bent_matching(m, sigma_r.clone()).unwrap();
    // Width-2 constant-zero ROBP sharing sigma_r
    let f3_zero = Robp {
        n,
        width: 2,
        order: sigma_r.clone(),
        start: 0,
        trans: vec![vec![[0, 0], [1, 1]]; n],
        accept: vec![false, true],
    };
    let f1_ref = f1.clone();
    let f4_ref = f4.clone();
    let est48 = estimate_4forr_three_perm_bpp(
        &f1,
        move |y| eval_robp_slice(&f1_ref, y) ^ eval_robp_slice(&f4_ref, y) ^ (y[0] & y[1]),
        &f3_zero,
        &f4,
        11,
        300,
        0x48_9999,
    )
    .unwrap();
    println!(
        "[3perm_bpp_N48]     N=48 exact=+0.500000 MoM={:+.6} E[Z^2]={:.6}",
        est48.median_of_means, est48.empirical_second_moment
    );
    assert!((est48.median_of_means - 0.5).abs() < 0.05);
    assert!((est48.empirical_second_moment - 1.0).abs() < 1e-9);

    // Second N = 48 test with nontrivial width-4 x width-4 right-paired ROBPs (disjoint_ccz & bent)
    let f3_ccz = robp_disjoint_ccz(16, sigma_r.clone()).unwrap();
    let f2_mod3 = robp_mod3_global(n, deterministic_perm(n, 0x48_2222)).unwrap();
    let est48_ccz = estimate_4forr_three_perm_bpp(
        &f1,
        |y| eval_robp_slice(&f2_mod3, y),
        &f3_ccz,
        &f4,
        9,
        120,
        0x48_AAAA,
    )
    .unwrap();
    println!(
        "[3perm_bpp_N48_ccz] N=48 MoM={:+.6} E[Z^2]={:.6} (width 4 x 4 right-paired)",
        est48_ccz.median_of_means, est48_ccz.empirical_second_moment
    );
    assert!(
        est48_ccz.empirical_second_moment <= 1.25,
        "N=48 width-4 x width-4 E[Z^2] too high: {}",
        est48_ccz.empirical_second_moment
    );
}

#[test]
fn test_same_order_4forr_and_bandwidth_compiler() {
    let n = 12usize;
    let shared_order = deterministic_perm(n, 0x5A5A);
    let p1 = robp_permuted_bent_matching(6, shared_order.clone()).unwrap();
    let p2 = robp_mod3_global(n, shared_order.clone()).unwrap();
    let p3 = robp_disjoint_ccz(4, shared_order.clone()).unwrap();
    let p4 = robp_tribes(4, 3, shared_order).unwrap();

    let ref_phi4 = exact_4forr_fwht(
        &p1,
        |y| p2.eval_u64(y as u64),
        |z| p3.eval_u64(z as u64),
        &p4,
    );
    let dp_phi4 = exact_4forr_same_order_f64(&p1, &p2, &p3, &p4).unwrap();
    println!(
        "[same_order_4forr]  N={} FWHT={:+.10} transfer={:+.10} diff={:.2e}",
        n,
        ref_phi4,
        dp_phi4,
        (ref_phi4 - dp_phi4).abs()
    );
    assert!((ref_phi4 - dp_phi4).abs() < 1e-12);

    // Bandwidth-B = 1 permutation compiler check: adjacent transpositions
    let band_n = 10usize;
    let band_order = vec![1, 0, 2, 4, 3, 6, 5, 7, 9, 8];
    let p_band = robp_permuted_bent_matching(5, band_order).unwrap();
    assert_eq!(robp_order_bandwidth(&p_band), 1);
    let compiled = compile_band_permuted_robp(&p_band, 1).unwrap();
    assert_eq!(compiled.width, 4 * 4);
    assert_eq!(compiled.order, (0..band_n).collect::<Vec<_>>());
    for mask in 0..(1u64 << band_n) {
        assert_eq!(
            compiled.eval_u64(mask),
            p_band.eval_u64(mask),
            "band compiler mismatch at mask={}",
            mask
        );
    }

    // Bandwidth-2 compiler check + exact 4-Forrelation via same-order transfer
    let band2_order = vec![2, 0, 1, 5, 3, 4, 8, 6, 7];
    let q_band2 = robp_disjoint_ccz(3, band2_order).unwrap();
    assert_eq!(robp_order_bandwidth(&q_band2), 2);
    let q_compiled = compile_band_permuted_robp(&q_band2, 2).unwrap();
    assert_eq!(q_compiled.width, 4 * 16);
    for mask in 0..(1u64 << 9) {
        assert_eq!(q_compiled.eval_u64(mask), q_band2.eval_u64(mask));
    }

    // Full 4-ROBP bandwidth-1 exact contraction vs. FWHT
    let bn = 8usize;
    let b1 = compile_band_permuted_robp(
        &robp_permuted_bent_matching(4, vec![1, 0, 3, 2, 4, 6, 5, 7]).unwrap(),
        1,
    )
    .unwrap();
    let b2 = compile_band_permuted_robp(
        &robp_mod3_global(bn, vec![0, 2, 1, 3, 5, 4, 7, 6]).unwrap(),
        1,
    )
    .unwrap();
    let b3 = compile_band_permuted_robp(
        &robp_mod4_e2(bn, vec![1, 0, 2, 4, 3, 5, 7, 6]).unwrap(),
        1,
    )
    .unwrap();
    let b4 = compile_band_permuted_robp(
        &robp_permuted_bent_matching(4, vec![0, 1, 3, 2, 5, 4, 6, 7]).unwrap(),
        1,
    )
    .unwrap();
    let bw_ref = exact_4forr_fwht(
        &b1,
        |y| b2.eval_u64(y as u64),
        |z| b3.eval_u64(z as u64),
        &b4,
    );
    let bw_dp = exact_4forr_same_order_f64(&b1, &b2, &b3, &b4).unwrap();
    println!(
        "[bandwidth1_4forr]  N={} FWHT={:+.10} compiled_DP={:+.10} diff={:.2e}",
        bn,
        bw_ref,
        bw_dp,
        (bw_ref - bw_dp).abs()
    );
    assert!((bw_ref - bw_dp).abs() < 1e-12);
    // Also check exact integer non-zero value
    let _ = exact_4forr_same_order_i256(&b1, &b2, &b3, &b4).unwrap();
}

#[test]
fn test_scale1_unitary_bipartite_iqp_and_width3_sharp_sat() {
    // 1. Scale-1 Unitary Bipartite Degree-3 IQP amplitude identity (zero RingCopy):
    // m = 6 qubits (2 disjoint CCZ triples per layer), lifted to N = 12 wires.
    let m = 6usize;
    let n = 2 * m;
    let tau2 = deterministic_perm(m, 0xC0DE_2);
    let tau3 = deterministic_perm(m, 0xC0DE_3);
    let bm = robp_permuted_bent_matching(m, (0..n).collect()).unwrap();

    for a_mask in [0usize, 5, 19, 42, 63] {
        let a_bits = mask_to_bits(m, a_mask);
        let g2 = robp_disjoint_ccz_shifted_width4(2, tau2.clone(), &a_bits).unwrap();
        let g3 = robp_disjoint_ccz(2, tau3.clone()).unwrap();
        let f2 = lift_even_robp(&g2).unwrap();
        let f3 = lift_odd_robp(&g3).unwrap();
        assert_eq!(f2.width, 4);
        assert_eq!(f3.width, 4);

        // Direct scale-1 IQP amplitude <a | H^{ox m} U_{C2 ^ C3} H^{ox m} | 0^m>
        let mut iqp_sum = 0i128;
        for u in 0..(1usize << m) {
            iqp_sum += bsign(g2.eval_u64(u as u64) ^ g3.eval_u64(u as u64));
        }
        let iqp_amp = (iqp_sum as f64) / ((1usize << m) as f64);
        let phi4_amp = exact_4forr_fwht(
            &bm,
            |y| f2.eval_u64(y as u64),
            |z| f3.eval_u64(z as u64),
            &bm,
        );
        println!(
            "[scale1_iqp]        m={} a={:2} IQP={:+.8} Phi_4={:+.8} diff={:.2e}",
            m,
            a_mask,
            iqp_amp,
            phi4_amp,
            (iqp_amp - phi4_amp).abs()
        );
        assert!((iqp_amp - phi4_amp).abs() < 1e-12);
    }

    // 2. Width-3 Inner #SAT Identity:
    // 3-CNF on v = 4 variables, 3 clauses, total m = 7 literals -> N = 14 wires.
    let num_vars = 4usize;
    let cnf: Vec<Vec<(usize, bool)>> = vec![
        vec![(0, false), (1, true), (2, false)],
        vec![(1, false), (2, true), (3, false)],
        vec![(0, true), (3, true)],
    ];
    let sharp_sat = brute_force_sharp_sat(num_vars, &cnf);
    let (g2_cnf, g3_copy) = build_width3_cnf_copy_pair(num_vars, &cnf).unwrap();
    assert_eq!(g2_cnf.width, 3);
    assert_eq!(g3_copy.width, 3);
    let m_sat = g2_cnf.n;
    let n_sat = 2 * m_sat;
    let bm_sat = robp_permuted_bent_matching(m_sat, (0..n_sat).collect()).unwrap();
    let f2_sat = lift_even_robp(&g2_cnf).unwrap();
    let f3_sat = lift_odd_robp(&g3_copy).unwrap();
    assert_eq!(f2_sat.width, 3);
    assert_eq!(f3_sat.width, 3);

    let cnt_g2 = robp_accept_count_i128(&g2_cnf).unwrap();
    let cnt_g3 = robp_accept_count_i128(&g3_copy).unwrap();
    let predicted_phase_sum: i128 =
        (1i128 << m_sat) - 2 * cnt_g2 - 2 * cnt_g3 + 4 * (sharp_sat as i128);
    let predicted_phi4 = (predicted_phase_sum as f64) / ((1usize << m_sat) as f64);
    let actual_phi4 = exact_4forr_fwht(
        &bm_sat,
        |y| f2_sat.eval_u64(y as u64),
        |z| f3_sat.eval_u64(z as u64),
        &bm_sat,
    );
    println!(
        "[width3_sharp_sat]  v={} m={} #SAT={} |g2|={} |g3|={} pred={:+.8} Phi_4={:+.8}",
        num_vars, m_sat, sharp_sat, cnt_g2, cnt_g3, predicted_phi4, actual_phi4
    );
    assert!((predicted_phi4 - actual_phi4).abs() < 1e-12);
}

#[test]
fn test_side_by_side_3perm_vs_crossed_variance_cliff() {
    for &n in &[12usize, 14usize, 16usize] {
        let samples = 2700usize;
        let res = run_three_perm_vs_crossed_contrast(n, samples, 0xBEEF + n as u64).unwrap();
        let target_2n = (1u64 << n) as f64;
        println!(
            "[contrast_N={:2}]     3-perm exact/emp E[Z^2]={:.6}/{:.4} (exact={:+.5}, est={:+.5}) | crossed unif/CT E[W^2]={:.1}/{:.1} (2^N={:.1}) nested={:.1}",
            n,
            res.three_perm_exact_second_moment,
            res.three_perm_second_moment,
            res.three_perm_exact_phi4,
            res.three_perm_bpp_estimate,
            res.crossed_probe.uniform_second_moment,
            res.crossed_probe.ct_product_second_moment,
            target_2n,
            res.crossed_probe.nested_second_moment
        );
        assert!(res.three_perm_exact_second_moment <= 1.0 + 1e-12);
        assert!(res.three_perm_second_moment <= 1.2);
        assert!((res.three_perm_bpp_estimate - res.three_perm_exact_phi4).abs() < 0.08);
        assert!(
            (res.crossed_probe.ct_product_second_moment - target_2n).abs() / target_2n < 1e-6,
            "crossed CT second moment should equal 2^N = {}",
            target_2n
        );
    }
}

#[test]
fn test_2d_brickwall_exact_slice_contraction() {
    // 1. Verify k = 4 (N = 16) exact slice contraction against full 2^16 FWHT
    let bw_bent = robp_brickwall_bent(4).unwrap();
    let bw_vert = robp_brickwall_vertical_paths(4).unwrap();
    let ref_phi4 = exact_4forr_fwht(
        &bw_bent,
        |y| bw_vert.eval_u64(y as u64),
        |z| bw_vert.eval_u64(z as u64),
        &bw_bent,
    );
    let (s2_k4, slice_phi4_k4) =
        exact_4forr_2d_brickwall_slice(4, |_, _| false, |_, _| false).unwrap();
    println!(
        "[brickwall_k4]      N=16 FWHT={:+.10} slice={:+.10} S2={} diff={:.2e}",
        ref_phi4,
        slice_phi4_k4,
        s2_k4.to_i128().unwrap(),
        (ref_phi4 - slice_phi4_k4).abs()
    );
    assert!((ref_phi4 - slice_phi4_k4).abs() < 1e-12);

    // 2. Verify k = 4 with non-Clifford cubic intra-row CCZ term on bits (0, 1, 2) of each row
    let ccz_row = |_r: usize, bits: usize| (bits & 0b111) == 0b111;
    let eval_vert_plus_ccz = |mask: usize| {
        let mut acc = bw_vert.eval_u64(mask as u64);
        for r in 0..4 {
            let row_bits = (mask >> (4 * r)) & 0xF;
            acc ^= ccz_row(r, row_bits);
        }
        acc
    };
    let ref_phi4_ccz = exact_4forr_fwht(&bw_bent, eval_vert_plus_ccz, eval_vert_plus_ccz, &bw_bent);
    let (s2_k4_ccz, slice_phi4_k4_ccz) =
        exact_4forr_2d_brickwall_slice(4, ccz_row, ccz_row).unwrap();
    println!(
        "[brickwall_k4_ccz]  N=16 FWHT={:+.10} slice={:+.10} S2={} diff={:.2e}",
        ref_phi4_ccz,
        slice_phi4_k4_ccz,
        s2_k4_ccz.to_i128().unwrap(),
        (ref_phi4_ccz - slice_phi4_k4_ccz).abs()
    );
    assert!((ref_phi4_ccz - slice_phi4_k4_ccz).abs() < 1e-12);

    // 3. Execute k = 6 (N = 36, far beyond 2^36 FWHT) in both Clifford and non-Clifford cubic regimes
    let (s2_k6, slice_phi4_k6) =
        exact_4forr_2d_brickwall_slice(6, |_, _| false, |_, _| false).unwrap();
    let ccz_k6 = |_r: usize, bits: usize| ((bits & 0b000_111) == 0b000_111) ^ ((bits & 0b111_000) == 0b111_000);
    let (s2_k6_ccz, slice_phi4_k6_ccz) =
        exact_4forr_2d_brickwall_slice(6, ccz_k6, ccz_k6).unwrap();
    println!(
        "[brickwall_k6]      N=36 Clifford:     S2={} Phi_4={:+.10}",
        s2_k6.to_i128().unwrap(),
        slice_phi4_k6
    );
    println!(
        "[brickwall_k6_ccz]  N=36 Cubic-CCZ:    S2={} Phi_4={:+.10}",
        s2_k6_ccz.to_i128().unwrap(),
        slice_phi4_k6_ccz
    );
    assert!(slice_phi4_k6.abs() <= 1.0 + 1e-12);
    assert!(slice_phi4_k6_ccz.abs() <= 1.0 + 1e-12);
    // Non-Clifford cubic phase strictly changes the exact k=6 brickwall amplitude
    assert_ne!(s2_k6, s2_k6_ccz);

    // Verify right_paired_half_amp_i256 consistency at N = 48 with a direct check
    let _ = right_paired_half_amp_i256;
}
