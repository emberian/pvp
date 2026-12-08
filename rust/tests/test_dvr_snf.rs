use std::time::Instant;

use pvp_core_rs::common::SplitMix64;
use pvp_core_rs::dvr_snf::{
    DyadicMatrix, ZSqrt2, bruhat_tits_monotone, dvr_invariant_valuations,
    dyadic_m4_to_m3_counterexample, exact_minor_invariant_valuations, hbs_normalized, hbs_total,
    m4_normalized, m4_total, random_causal_dyadic_pair, rational_m3_to_m2_counterexample,
};

#[test]
fn test_zsqrt2_arithmetic_and_valuation() {
    assert_eq!(ZSqrt2::zero().val_sqrt2(), u32::MAX);
    assert_eq!(ZSqrt2::one().val_sqrt2(), 0);
    assert_eq!(ZSqrt2::sqrt2().val_sqrt2(), 1);
    assert_eq!(ZSqrt2::new(2, 0).val_sqrt2(), 2);
    assert_eq!(ZSqrt2::new(2, 1).val_sqrt2(), 1);
    assert_eq!(ZSqrt2::new(4, 2).val_sqrt2(), 3);
    assert_eq!(ZSqrt2::new(8, 4).val_sqrt2(), 5);

    let x = ZSqrt2::new(6, 5); // 6 + 5*sqrt(2), val = 1
    assert_eq!(x.val_sqrt2(), 1);
    let q = x.div_sqrt2(); // 5 + 3*sqrt(2)
    assert_eq!(q, ZSqrt2::new(5, 3));
    assert_eq!(q * ZSqrt2::sqrt2(), x);
}

#[test]
fn test_exact_minors_and_hadamard_spectrum() {
    // 1. H_2^{oplus k} for k = 1, 2, 3
    for k in 1..=3 {
        let hk = DyadicMatrix::hadamard_direct_sum(k);
        assert!(hk.is_orthogonal());
        let snf = dvr_invariant_valuations(&hk);
        let minors = exact_minor_invariant_valuations(&hk);
        assert_eq!(snf, minors);
        assert_eq!(bruhat_tits_monotone(&hk), k as u32);
    }

    // 2. Canonical U_3
    let u3 = DyadicMatrix::u3_canonical();
    assert!(u3.is_orthogonal());
    let snf_u3 = dvr_invariant_valuations(&u3);
    let min_u3 = exact_minor_invariant_valuations(&u3);
    assert_eq!(snf_u3, vec![-2, 0, 2]);
    assert_eq!(snf_u3, min_u3);
    assert_eq!(bruhat_tits_monotone(&u3), 2);

    // 3. H_2^{otimes n} for n = 1..5 -> V_{sqrt(2)} = 1, 2, 6, 12, 30
    let expected = [1u32, 2, 6, 12, 30];
    for (idx, &exp_v) in expected.iter().enumerate() {
        let n = idx + 1;
        let hn = DyadicMatrix::hadamard_kron_n(n);
        let v = bruhat_tits_monotone(&hn);
        assert_eq!(v, exp_v, "Mismatch on H_2^{{otimes {n}}}");
        if n <= 2 {
            assert_eq!(
                dvr_invariant_valuations(&hn),
                exact_minor_invariant_valuations(&hn)
            );
        }
    }
}

#[test]
fn test_u17_vs_v16_householder_camouflage() {
    let u17 = DyadicMatrix::u17_householder();
    let v16 = DyadicMatrix::v16_householder();
    assert!(u17.is_orthogonal());
    assert!(v16.is_orthogonal());

    // Verify V_16 is literally the causal 1-wire FinGoI contraction Ex(U_17, [-1])!
    let contracted = u17.contract_wire0_causal(-1);
    assert_eq!(contracted, v16);

    let inv_u17 = dvr_invariant_valuations(&u17);
    let inv_v16 = dvr_invariant_valuations(&v16);

    let mut exp_u17 = vec![0i32; 17];
    exp_u17[0] = -8;
    exp_u17[16] = 8;
    let mut exp_v16 = vec![0i32; 16];
    exp_v16[0] = -6;
    exp_v16[15] = 6;

    assert_eq!(inv_u17, exp_u17);
    assert_eq!(inv_v16, exp_v16);
    assert_eq!(bruhat_tits_monotone(&u17), 8);
    assert_eq!(bruhat_tits_monotone(&v16), 6);

    // Verify Archimedean camouflage: H_bs and M_4 jump UP when contracting U_17 -> V_16!
    let u17_f = u17.to_f64_vec();
    let v16_f = v16.to_f64_vec();
    assert!(hbs_total(&u17_f) < hbs_total(&v16_f));
    assert!(m4_total(&u17_f, 17) < m4_total(&v16_f, 16));
    println!(
        "[Householder camouflage] V_sqrt2: U_17={} >= V_16={} | H_bs: U_17={:.4} < V_16={:.4} | M_4: U_17={:.4} < V_16={:.4}",
        bruhat_tits_monotone(&u17),
        bruhat_tits_monotone(&v16),
        hbs_total(&u17_f),
        hbs_total(&v16_f),
        m4_total(&u17_f, 17),
        m4_total(&v16_f, 16),
    );
}

#[test]
fn test_archimedean_hbs_and_m4_counterexamples() {
    // 1. Exact rational m = 3 -> 2 counterexample: V = 1/5[[4,-3],[3,4]], r = 1/25[24,-7]
    let (u_3125, v_5) = rational_m3_to_m2_counterexample();
    let uf: Vec<f64> = u_3125.iter().map(|&x| (x as f64) / 3125.0).collect();
    let vf: Vec<f64> = v_5.iter().map(|&x| (x as f64) / 5.0).collect();

    // Check orthogonality of U and V + exact causal contraction V = W + c r^T
    for i in 0..3 {
        for j in 0..3 {
            let dot: i64 = (0..3).map(|k| u_3125[i * 3 + k] * u_3125[j * 3 + k]).sum();
            let exp = if i == j { 3125i64 * 3125 } else { 0 };
            assert_eq!(dot, exp);
        }
    }
    for i in 0..2 {
        for j in 0..2 {
            let wij = u_3125[(i + 1) * 3 + (j + 1)] * 3125;
            let ci_rj = u_3125[(i + 1) * 3] * u_3125[j + 1];
            assert_eq!(wij + ci_rj, v_5[i * 2 + j] * (3125 * 625));
        }
    }
    assert!(hbs_total(&uf) < hbs_total(&vf));
    assert!(hbs_normalized(&uf, 3) < hbs_normalized(&vf, 2));
    assert!(m4_total(&uf, 3) < m4_total(&vf, 2));
    assert!(m4_normalized(&uf, 3) < m4_normalized(&vf, 2));
    println!(
        "[Rational m=3->2] H_bs: {:.6} -> {:.6} | M_4: {:.6} -> {:.6}",
        hbs_total(&uf),
        hbs_total(&vf),
        m4_total(&uf, 3),
        m4_total(&vf, 2)
    );

    // 2. Exact dyadic m = 4 -> 3 (sde <= 7) counterexample
    let (u4, v3) = dyadic_m4_to_m3_counterexample();
    assert!(u4.is_orthogonal());
    assert!(v3.is_orthogonal());
    assert!(u4.sde() <= 7);
    assert_eq!(u4.contract_wire0_causal(1), v3);

    let u4_f = u4.to_f64_vec();
    let v3_f = v3.to_f64_vec();
    assert!(hbs_total(&u4_f) < hbs_total(&v3_f));
    assert!(hbs_normalized(&u4_f, 4) < hbs_normalized(&v3_f, 3));
    assert!(m4_total(&u4_f, 4) < m4_total(&v3_f, 3));
    assert!(m4_normalized(&u4_f, 4) < m4_normalized(&v3_f, 3));
    assert!(bruhat_tits_monotone(&u4) >= bruhat_tits_monotone(&v3));
    println!(
        "[Dyadic m=4->3, sde={}] V_sqrt2: {} -> {} | H_bs: {:.6} -> {:.6} | M_4: {:.6} -> {:.6}",
        u4.sde(),
        bruhat_tits_monotone(&u4),
        bruhat_tits_monotone(&v3),
        hbs_total(&u4_f),
        hbs_total(&v3_f),
        m4_total(&u4_f, 4),
        m4_total(&v3_f, 3)
    );
}

#[test]
fn test_2000_random_causal_contractions_monotone_and_fast() {
    let mut rng = SplitMix64::new(0xC0FF_EE42_2026_0001);
    let dims = [6usize, 8, 12, 16, 20, 24, 32];
    let mut pairs = Vec::with_capacity(2000);
    for t in 0..2000 {
        let m = dims[t % dims.len()];
        let depth = 4 + (t % 8);
        pairs.push(random_causal_dyadic_pair(m, depth, &mut rng));
    }

    let t0 = Instant::now();
    let mut violations = 0usize;
    let mut strict_drops = 0usize;
    for (u, v) in &pairs {
        let vu = bruhat_tits_monotone(u);
        let vv = bruhat_tits_monotone(v);
        if vv > vu {
            violations += 1;
        } else if vv < vu {
            strict_drops += 1;
        }
    }
    let elapsed = t0.elapsed();
    println!(
        "[DVR SNF 2,000 causal pairs up to m=32] elapsed = {:?} ({:.2} ms), violations = {}, strict_drops = {}",
        elapsed,
        elapsed.as_secs_f64() * 1e3,
        violations,
        strict_drops
    );
    assert_eq!(violations, 0, "Bruhat-Tits monotone violated!");
    assert!(
        elapsed.as_secs_f64() < 0.020,
        "Expected < 20ms for 2,000 DVR SNF pairs, took {:?}",
        elapsed
    );
}
