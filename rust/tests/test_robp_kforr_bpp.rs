//! Integration tests and discovery benchmarks for `pvp_core_rs::robp_kforr_bpp`.
//!
//! Verifies:
//! 1. Exact O(N w) permuted ROBP Walsh evaluation vs. full FWHT.
//! 2. Exact O(N w^2) doubled-transfer suffix Gram marginals and Fourier distribution sampling.
//! 3. PromiseBPP median-of-means estimators for 2-Forrelation and 3-Forrelation against
//!    exact FWHT (N = 12..18) and analytic closed-form benchmarks at N = 48, 60, and 64.
//! 4. k = 4 bent reduction, exponential 2^N variance blowup across uniform, CT-product,
//!    and nested samplers, and 2D brickwall XOR ROBP width blowup.
//! 5. Derandomization barriers: exponentially small-bias bent zero set S_0 and exact
//!    (sqrt(2N) - 1)-wise independent self-dual Reed-Muller codes RM(1, 3) and RM(2, 5).

use pvp_core_rs::common::{SplitMix64, exact_2forr_amplitude_fwht};
use pvp_core_rs::robp_forr::build_bent_matching_robp;
use pvp_core_rs::robp_kforr_bpp::{
    I256, RobpFourierSampler, estimate_2forr_bpp, estimate_3forr_bpp, eval_bent_matching_u64,
    exact_3forr_fwht, exact_4forr_fwht, exact_fwht_bool, probe_4forr_samplers,
    reed_muller_self_dual_basis, robp_and_all, robp_brickwall_bent, robp_brickwall_vertical_paths,
    robp_disjoint_ccz, robp_linear_parity, robp_mod3_global, robp_mod4_e2,
    robp_permuted_bent_matching, robp_spiked_subspace_bent, robp_tribes, robp_walsh_at_point,
    robp_walsh_at_point_i256, robp_walsh_at_point_u64, sample_robp_fourier_distribution,
    xor_min_robp_width,
};

fn pseudo_perm(n: usize, seed: u64) -> Vec<usize> {
    let mut order: Vec<usize> = (0..n).collect();
    let mut rng = SplitMix64::new(seed);
    for i in (1..n).rev() {
        let j = (rng.next_u64() as usize) % (i + 1);
        order.swap(i, j);
    }
    order
}

#[test]
fn test_permuted_walsh_exact_vs_fwht() {
    let n = 12usize;
    let perm1 = pseudo_perm(n, 0x101);
    let perm2 = pseudo_perm(n, 0x202);
    let perm3 = pseudo_perm(n, 0x303);

    let cases = vec![
        robp_permuted_bent_matching(n / 2, perm1.clone()).unwrap(),
        robp_disjoint_ccz(n / 3, perm2.clone()).unwrap(),
        robp_mod3_global(n, perm3.clone()).unwrap(),
        robp_mod4_e2(n, perm1.clone()).unwrap(),
        robp_tribes(4, 3, perm2.clone()).unwrap(),
        robp_spiked_subspace_bent(4, 4, perm3.clone()).unwrap(),
    ];

    for robp in &cases {
        let fwht = exact_fwht_bool(n, |x| robp.eval_u64(x as u64));
        for y_mask in 0..(1usize << n) {
            let w_fast = robp_walsh_at_point_u64(robp, y_mask as u64).unwrap();
            assert_eq!(w_fast, fwht[y_mask], "Walsh mismatch at mask {}", y_mask);
            if y_mask % 67 == 0 {
                let y_bits: Vec<bool> = (0..n).map(|i| ((y_mask >> i) & 1) != 0).collect();
                let w_256 = robp_walsh_at_point_i256(robp, &y_bits).unwrap();
                assert_eq!(w_256.to_i128(), Some(fwht[y_mask]));
            }
        }
    }

    // Spot check N = 16 on 256 random frequencies against full FWHT.
    let n16 = 16usize;
    let r16 = robp_disjoint_ccz(5, (0..15).collect()).unwrap();
    let fwht15 = exact_fwht_bool(15, |x| r16.eval_u64(x as u64));
    let mut rng = SplitMix64::new(0x5555);
    for _ in 0..256 {
        let mask = (rng.next_u64() as usize) & ((1 << 15) - 1);
        assert_eq!(
            robp_walsh_at_point_u64(&r16, mask as u64).unwrap(),
            fwht15[mask]
        );
    }
    let bw16 = robp_brickwall_bent(4).unwrap();
    let fwht16 = exact_fwht_bool(n16, |x| bw16.eval_u64(x as u64));
    for _ in 0..256 {
        let mask = (rng.next_u64() as usize) & ((1 << n16) - 1);
        assert_eq!(
            robp_walsh_at_point_u64(&bw16, mask as u64).unwrap(),
            fwht16[mask]
        );
    }
}

#[test]
fn test_doubled_transfer_marginal_exact_and_sampling_chi2() {
    let n = 10usize;
    let perm = pseudo_perm(n, 0xCAFE);
    let robp = robp_spiked_subspace_bent(4, 3, perm.clone()).unwrap();
    let sampler = RobpFourierSampler::new(robp.clone()).unwrap();
    let fwht = exact_fwht_bool(n, |x| robp.eval_u64(x as u64));

    // Verify exact prefix marginals for a range of prefixes at every depth k = 0..=n.
    let mut rng = SplitMix64::new(0xBEEF);
    let mut full_native = vec![false; n];
    rng.fill_bits(&mut full_native);
    // Force first 4 native coordinates to false so we visit the nonzero support.
    for bit in full_native.iter_mut().take(4) {
        *bit = false;
    }

    for k in 0..=n {
        let pref = &full_native[..k];
        let got = sampler.prefix_marginal(pref).unwrap().to_i128().unwrap();
        let mut expected = 0i128;
        for y_mask in 0..(1usize << n) {
            let mut ok = true;
            for (layer, &pbit) in pref.iter().enumerate() {
                let ext = robp.order[layer];
                if (((y_mask >> ext) & 1) != 0) != pbit {
                    ok = false;
                    break;
                }
            }
            if ok {
                expected += fwht[y_mask] * fwht[y_mask];
            }
        }
        assert_eq!(got, expected, "prefix marginal mismatch at depth {}", k);
    }

    // Also test a non-uniform spectrum (disjoint CCZ on N = 9 bits) and verify sample frequencies.
    let n9 = 9usize;
    let ccz = robp_disjoint_ccz(3, pseudo_perm(n9, 0x777)).unwrap();
    let fwht9 = exact_fwht_bool(n9, |x| ccz.eval_u64(x as u64));
    let total_mass = (1u64 << (2 * n9)) as f64;
    let num_samples = 40_000usize;
    let samples = sample_robp_fourier_distribution(&ccz, num_samples, 0x999).unwrap();
    let mut counts = vec![0usize; 1 << n9];
    for (y_bits, w_val) in &samples {
        let mut mask = 0usize;
        for (i, &b) in y_bits.iter().enumerate() {
            if b {
                mask |= 1 << i;
            }
        }
        assert_eq!(*w_val, fwht9[mask]);
        assert_ne!(*w_val, 0, "sampler must never output zero-probability y");
        counts[mask] += 1;
    }
    let mut max_tv_entry = 0.0f64;
    for mask in 0..(1 << n9) {
        let emp = (counts[mask] as f64) / (num_samples as f64);
        let exact = ((fwht9[mask] * fwht9[mask]) as f64) / total_mass;
        if exact == 0.0 {
            assert_eq!(counts[mask], 0);
        }
        max_tv_entry = max_tv_entry.max((emp - exact).abs());
    }
    assert!(
        max_tv_entry < 0.01,
        "max empirical probability deviation {} too large",
        max_tv_entry
    );
}

#[test]
fn test_2forr_bpp_vs_exact_fwht_n12_to_n18() {
    for &n in &[12usize, 16, 18] {
        let perm_f = pseudo_perm(n, 0xA000 + n as u64);
        let perm_g = pseudo_perm(n, 0xB000 + n as u64);
        let f = robp_permuted_bent_matching(n / 2, perm_f).unwrap();
        let g = robp_mod3_global(n, perm_g).unwrap();

        let exact = exact_2forr_amplitude_fwht(n, |x| f.eval_u64(x), |y| g.eval_u64(y));
        let est = estimate_2forr_bpp(&f, |y| g.eval_slice(y), 11, 2000, 0xC000 + n as u64).unwrap();
        let err = (est.median_of_means - exact).abs();
        assert!(
            err < 0.035,
            "2-Forr N={}: exact={:.5}, est={:.5}, err={:.5}",
            n,
            exact,
            est.median_of_means,
            err
        );
        assert!(
            (est.empirical_second_moment - 1.0).abs() < 0.05,
            "2-Forr N={}: expected second moment near 1.0, got {:.5}",
            n,
            est.empirical_second_moment
        );
    }

    // High-correlation non-local witness at N = 16: f = bent_8, g = bent_8 ^ AND_16.
    let n = 16usize;
    let f = build_bent_matching_robp(n / 2);
    let exact = exact_2forr_amplitude_fwht(n, |x| f.eval_u64(x), |y| {
        f.eval_u64(y) ^ (y == (1u64 << n) - 1)
    });
    let est = estimate_2forr_bpp(
        &f,
        |y| f.eval_slice(y) ^ y.iter().all(|&b| b),
        11,
        2000,
        0xD016,
    )
    .unwrap();
    assert!((exact - (1.0 - (-((n - 1) as f64)).exp2())).abs() < 1e-12);
    assert!((est.median_of_means - exact).abs() < 0.01);
}

#[test]
fn test_3forr_bpp_vs_exact_fwht_including_spiked_spectrum() {
    // Case 1: Flat bent f1, permuted non-local f2 (tribes), permuted bent f3 at N = 12, 16.
    for &n in &[12usize, 16] {
        let f1 = robp_permuted_bent_matching(n / 2, pseudo_perm(n, 0x1100 + n as u64)).unwrap();
        let f2 = robp_tribes(n / 4, 4, pseudo_perm(n, 0x2200 + n as u64)).unwrap();
        let f3 = robp_disjoint_ccz(n / 3, pseudo_perm(n, 0x3300 + n as u64))
            .unwrap_or_else(|_| robp_mod4_e2(n, pseudo_perm(n, 0x3300 + n as u64)).unwrap());

        let exact = exact_3forr_fwht(&f1, |y| f2.eval_u64(y as u64), &f3);
        let est = estimate_3forr_bpp(
            &f1,
            |y| f2.eval_slice(y),
            &f3,
            11,
            2500,
            0x4400 + n as u64,
        )
        .unwrap();
        let err = (est.median_of_means - exact).abs();
        assert!(
            err < 0.035,
            "3-Forr flat N={}: exact={:.5}, est={:.5}, err={:.5}",
            n,
            exact,
            est.median_of_means,
            err
        );
        assert!(
            est.empirical_second_moment <= 1.05,
            "3-Forr flat N={}: empirical E[Z^2]={:.5} exceeded 1",
            n,
            est.empirical_second_moment
        );
    }

    // Case 2: Spiked spectrum f1 = f3 = spiked_subspace_bent(k_fix=8, m=4) at N = 16.
    // Uniform-y importance variance is 2^8 = 256, while doubled-transfer Fourier sampling
    // cancels W(f1, y)^2 identically and keeps E[Z^2] = 1.0.
    let perm = pseudo_perm(16, 0xFACE);
    let f1 = robp_spiked_subspace_bent(8, 4, perm.clone()).unwrap();
    let f3 = robp_spiked_subspace_bent(8, 4, perm).unwrap();
    let f2 = robp_mod3_global(16, pseudo_perm(16, 0xDEAD)).unwrap();

    let exact = exact_3forr_fwht(&f1, |y| f2.eval_u64(y as u64), &f3);
    let est = estimate_3forr_bpp(&f1, |y| f2.eval_slice(y), &f3, 11, 2000, 0xBEE1).unwrap();
    let err = (est.median_of_means - exact).abs();
    assert!(
        err < 0.03,
        "3-Forr spiked N=16: exact={:.5}, est={:.5}, err={:.5}",
        exact,
        est.median_of_means,
        err
    );
    assert!(
        (est.empirical_second_moment - 1.0).abs() < 0.05,
        "3-Forr spiked N=16: E[Z^2] = {:.5}",
        est.empirical_second_moment
    );
}

#[test]
fn test_large_n_48_60_64_closed_form_benchmarks() {
    // Benchmark A: N = 48 and N = 60 permuted bent 2-Forrelation against analytic targets.
    for &n in &[48usize, 60] {
        let perm = pseudo_perm(n, 0x6000 + n as u64);
        let f = robp_permuted_bent_matching(n / 2, perm.clone()).unwrap();
        let v0 = perm[0];
        let v1 = perm[1];

        // Target 1: g(y) = f(y) ^ (y[v0] & y[v1]) => exact Phi_2 = 0.5.
        let est_half = estimate_2forr_bpp(
            &f,
            |y| f.eval_slice(y) ^ (y[v0] && y[v1]),
            11,
            2000,
            0x7000 + n as u64,
        )
        .unwrap();
        assert!(
            (est_half.median_of_means - 0.5).abs() < 0.03,
            "N={} 2-Forr target 0.5 got {:.5}",
            n,
            est_half.median_of_means
        );
        assert!((est_half.empirical_second_moment - 1.0).abs() < 0.01);

        // Target 2: g(y) = f(y) ^ AND_N(y) => exact Phi_2 = 1 - 2^{-(N-1)}.
        let est_one = estimate_2forr_bpp(
            &f,
            |y| f.eval_slice(y) ^ y.iter().all(|&b| b),
            9,
            1000,
            0x7100 + n as u64,
        )
        .unwrap();
        assert!((est_one.median_of_means - 1.0).abs() < 1e-6);
    }

    // Benchmark B: N = 60 spiked-subspace 3-Forrelation (k_fix = 20, m = 20, giving 2^20 spikes).
    // Uniform sampling would have second moment 2^20 = 1,048,576; doubled-transfer sampler
    // achieves exact unit second moment in milliseconds.
    let perm60 = pseudo_perm(60, 0x6060);
    let f60 = robp_spiked_subspace_bent(20, 20, perm60.clone()).unwrap();
    let b0 = perm60[20];
    let b1 = perm60[21];
    // On the support, f2(y) = (y[b0] & y[b1]) has mean (-1)^{f2} = 0.5 since (y[b0], y[b1])
    // is uniformly distributed on the bent support.
    let est_3_60 = estimate_3forr_bpp(
        &f60,
        |y| y[b0] && y[b1],
        &f60,
        11,
        2000,
        0x3060,
    )
    .unwrap();
    assert!(
        (est_3_60.median_of_means - 0.5).abs() < 0.03,
        "N=60 spiked 3-Forr target 0.5 got {:.5}",
        est_3_60.median_of_means
    );
    assert!(
        (est_3_60.empirical_second_moment - 1.0).abs() < 0.01,
        "N=60 spiked 3-Forr E[Z^2] = {:.5}",
        est_3_60.empirical_second_moment
    );

    // Benchmark C: N = 64 bits (total squared Walsh mass 2^128, exercising exact I256).
    let perm64 = pseudo_perm(64, 0x6464);
    let f64 = robp_spiked_subspace_bent(24, 20, perm64.clone()).unwrap();
    let c0 = perm64[24];
    let c1 = perm64[25];
    let c2 = perm64[26];
    // On the support, f2(y) = y[c0] & y[c1] & y[c2] has E[(-1)^{f2}] = 1 - 2/8 = 0.75.
    let est_3_64 = estimate_3forr_bpp(
        &f64,
        |y| y[c0] && y[c1] && y[c2],
        &f64,
        11,
        1500,
        0x3064,
    )
    .unwrap();
    println!(
        "N=60 spiked 3-Forr (2^20 spikes): exact=0.50000, MoM={:.5}, E[Z^2]={:.5}",
        est_3_60.median_of_means, est_3_60.empirical_second_moment
    );
    println!(
        "N=64 spiked 3-Forr (2^24 spikes, I256): exact=0.75000, MoM={:.5}, E[Z^2]={:.5}",
        est_3_64.median_of_means, est_3_64.empirical_second_moment
    );
    assert!(
        (est_3_64.median_of_means - 0.75).abs() < 0.03,
        "N=64 spiked 3-Forr target 0.75 got {:.5}",
        est_3_64.median_of_means
    );
    assert!(
        (est_3_64.empirical_second_moment - 1.0).abs() < 0.01,
        "N=64 spiked 3-Forr E[Z^2] = {:.5}",
        est_3_64.empirical_second_moment
    );

    // Direct I256 exact Walsh consistency check at N = 64.
    let y64 = vec![false; 64];
    let w64 = robp_walsh_at_point_i256(&f64, &y64).unwrap();
    assert_eq!(w64, I256::pow2(44));
    assert_eq!(robp_walsh_at_point(&f64, &y64).unwrap(), 1i128 << 44);
}

#[test]
fn test_k4_bent_reduction_variance_blowup_and_brickwall_width() {
    // 1. Exact k = 4 bent reduction: Phi_4(b_m, f2, f3, b_m) == Phi_2(b_m ^ f2, b_m ^ f3).
    let n = 12usize;
    let bm = build_bent_matching_robp(n / 2);
    let f2 = robp_disjoint_ccz(n / 3, pseudo_perm(n, 0x401)).unwrap();
    let f3 = robp_mod3_global(n, pseudo_perm(n, 0x402)).unwrap();

    let phi4 = exact_4forr_fwht(&bm, |y| f2.eval_u64(y as u64), |z| f3.eval_u64(z as u64), &bm);
    // Compute Phi_2(b_m ^ f2, b_m ^ f3) directly via FWHT.
    let w_left = exact_fwht_bool(n, |y| bm.eval_u64(y as u64) ^ f2.eval_u64(y as u64));
    let mut sum2 = 0i128;
    for (z, &wl) in w_left.iter().enumerate() {
        let right = bm.eval_u64(z as u64) ^ f3.eval_u64(z as u64);
        sum2 += wl * if right { -1 } else { 1 };
    }
    let phi2 = (sum2 as f64) * (-1.5 * (n as f64)).exp2();
    assert!(
        (phi4 - phi2).abs() < 1e-12,
        "k=4 bent reduction mismatch: phi4={:.12}, phi2={:.12}",
        phi4,
        phi2
    );

    // Non-local constant-amplitude k = 4 witness: Phi_4(b_m, AND_N, 0, b_m) = 1 - 2^{-(N-1)}.
    let and_n = robp_and_all(n, (0..n).collect()).unwrap();
    let phi4_nonlocal = exact_4forr_fwht(&bm, |y| and_n.eval_u64(y as u64), |_| false, &bm);
    let target_nonlocal = 1.0 - (-((n - 1) as f64)).exp2();
    assert!((phi4_nonlocal - target_nonlocal).abs() < 1e-12);

    // 2. Empirical exponential 2^N variance blowup across N = 6, 8, 10, 12.
    let inner_b = 16usize;
    for &n_k4 in &[6usize, 8, 10, 12] {
        let b = build_bent_matching_robp(n_k4 / 2);
        let probe = probe_4forr_samplers(
            &b,
            |y| y.iter().all(|&bit| bit),
            |_| false,
            &b,
            10_000,
            inner_b,
            0x4440 + n_k4 as u64,
        )
        .unwrap();
        let expected_2n = (1usize << n_k4) as f64;
        // For bent f1 = f4 = b_m, EVERY single sample of uniform and CT-product has square == 2^N.
        assert!(
            (probe.uniform_second_moment - expected_2n).abs() / expected_2n < 1e-9,
            "N={}: uniform E[U^2]={:.3}, expected {}",
            n_k4,
            probe.uniform_second_moment,
            expected_2n
        );
        assert!(
            (probe.ct_product_second_moment - expected_2n).abs() / expected_2n < 1e-9,
            "N={}: CT-product E[W^2]={:.3}, expected {}",
            n_k4,
            probe.ct_product_second_moment,
            expected_2n
        );
        // Nested estimator: E[(C(z) Phi2_hat)^2] = E[(C(z) Phi2)^2] + (2^N / B) * E[Var(X|z)]
        // Here E[Var(X|z)] = 1 - E[Phi2(z)^2] = 1 - 2^{-N}, so total E[nest^2] = 1 + (2^N - 1)/B.
        let expected_nested = 1.0 + (expected_2n - 1.0) / (inner_b as f64);
        println!(
            "k=4 N={:2}: unif_E2={:.1} (exact {:.0}), ct_E2={:.1} (exact {:.0}), nested_E2(B={})={:.2} (theory {:.2})",
            n_k4,
            probe.uniform_second_moment,
            expected_2n,
            probe.ct_product_second_moment,
            expected_2n,
            inner_b,
            probe.nested_second_moment,
            expected_nested
        );
        let rel_err = (probe.nested_second_moment - expected_nested).abs() / expected_nested;
        assert!(
            rel_err < 0.12,
            "N={}: nested E[est^2]={:.3}, expected {:.3} (rel_err {:.3})",
            n_k4,
            probe.nested_second_moment,
            expected_nested,
            rel_err
        );
    }

    // 3. 2D Brickwall XOR ROBP width blowup on 4 x 4 grid (N = 16):
    // both robp_brickwall_bent(4) and robp_brickwall_vertical_paths(4) have width 4,
    // yet their XOR requires minimal ROBP width >= 16 in both row-major and column-major orders.
    let bw_h = robp_brickwall_bent(4).unwrap();
    let bw_v = robp_brickwall_vertical_paths(4).unwrap();
    assert_eq!(bw_h.width, 4);
    assert_eq!(bw_v.width, 4);
    let row_major: Vec<usize> = (0..16).collect();
    let col_major: Vec<usize> = (0..4).flat_map(|c| (0..4).map(move |r| r * 4 + c)).collect();
    let w_row = xor_min_robp_width(&bw_h, &bw_v, &row_major);
    let w_col = xor_min_robp_width(&bw_h, &bw_v, &col_major);
    println!("4x4 brickwall (width-4 ^ width-4): min_width row_major={}, col_major={}", w_row, w_col);
    assert!(w_row >= 16, "expected 4x4 brickwall row-major width >= 16, got {}", w_row);
    assert!(w_col >= 16, "expected 4x4 brickwall col-major width >= 16, got {}", w_col);
}

#[test]
fn test_derandomization_barriers_small_bias_and_reed_muller() {
    // 1. Bent zero set S_0 = {y : b_m(y) = 0} at m = 5 (N = 10):
    // exact size 2^9 + 2^4 = 528, exact bias +-1 / 33 on every nonzero character,
    // empirical estimator +1.0 vs true Phi_2(b_5, 0) = 1/32 = 0.03125.
    let m = 5usize;
    let n = 2 * m;
    let mut s0 = Vec::new();
    for y in 0u64..(1u64 << n) {
        if !eval_bent_matching_u64(m, y) {
            s0.push(y);
        }
    }
    assert_eq!(s0.len(), (1 << (n - 1)) + (1 << (m - 1)));
    for alpha in 1u64..(1u64 << n) {
        let mut sum = 0i64;
        for &y in &s0 {
            let dot = ((y & alpha).count_ones() & 1) != 0;
            sum += if dot { -1 } else { 1 };
        }
        assert_eq!(sum.abs(), 1i64 << (m - 1));
    }

    // 2. Exact self-dual Reed-Muller RM(1, 3) (N = 8, 3-wise independent) and
    //    RM(2, 5) (N = 32, 7-wise independent): b_m(y) == 0 on 100% of codewords.
    for &(r, expected_min_dist) in &[(1usize, 4u32), (2usize, 8u32)] {
        let basis = reed_muller_self_dual_basis(r);
        let n_rm = 1usize << (2 * r + 1);
        let m_rm = n_rm / 2;
        assert_eq!(basis.len(), m_rm, "self-dual RM({}, {}) must have dim N/2", r, 2 * r + 1);

        let num_cw = 1usize << basis.len();
        let mut min_weight = u32::MAX;
        // Enumerate all codewords via Gray-like / linear combination loop.
        let mut cw = vec![0u64; num_cw];
        for b_idx in 0..basis.len() {
            let step = 1usize << b_idx;
            let basis_vec = basis[b_idx];
            for i in 0..step {
                cw[step + i] = cw[i] ^ basis_vec;
            }
        }
        for (idx, &y) in cw.iter().enumerate() {
            assert!(
                !eval_bent_matching_u64(m_rm, y),
                "RM({}, {}) codeword {} violated b_m(y) == 0",
                r,
                2 * r + 1,
                idx
            );
            if idx > 0 {
                min_weight = min_weight.min(y.count_ones());
            }
        }
        assert_eq!(
            min_weight, expected_min_dist,
            "RM({}, {}) minimum weight mismatch",
            r,
            2 * r + 1
        );
        // Verify self-orthogonality under swapped Euclidean inner product (confirming dual distance = min_weight).
        for &g1 in &basis {
            for &g2 in &basis {
                // Swap pairs (2j, 2j+1) in g2 to check symplectic orthogonality.
                let mut g2_swap = 0u64;
                for j in 0..m_rm {
                    let b0 = (g2 >> (2 * j)) & 1;
                    let b1 = (g2 >> (2 * j + 1)) & 1;
                    g2_swap |= (b1 << (2 * j)) | (b0 << (2 * j + 1));
                }
                assert_eq!((g1 & g2_swap).count_ones() % 2, 0);
            }
        }
    }

    // 3. Raw-estimator PRG barrier witness: width-2 linear parity f_a(x) = a . x vs g = 0.
    let n_prg = 24usize;
    let mut rng = SplitMix64::new(0x9999);
    let mut a = vec![false; n_prg];
    rng.fill_bits(&mut a);
    let f_a = robp_linear_parity(&a, (0..n_prg).collect()).unwrap();
    assert_eq!(f_a.width, 2);
    let w_at_a = robp_walsh_at_point(&f_a, &a).unwrap();
    assert_eq!(w_at_a, 1i128 << n_prg);
    // Any generator of size M = 1024 hitting `a` once gets empirical mean >= 2^{12}/1024 = 4.0
    // while true Phi_2 = 2^{-12} = 0.000244.
    let emp_lower = ((w_at_a as f64) * (-0.5 * (n_prg as f64)).exp2()) / 1024.0;
    assert!((emp_lower - 4.0).abs() < 1e-12);
}
