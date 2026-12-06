use std::time::Instant;

use pvp_core_rs::bent_impostor::{
    BentNoMode, RationalU128, ZPhi, build_binary_icosahedral_2i,
    exact_population_walsh_discrepancies, exhaustive_bent_walsh_scan_small, factorial_u128,
    frame_potential_binary_icosahedral, frame_potential_hyperoctahedral,
    frame_potential_qubit_clifford_stable, frame_potential_qutrit_clifford_stable,
    haar_unitary_frame_potential, qubit_stabilizer_rising_product,
    sample_and_scan_cubic_bent_discrepancies, sample_masked_cubic_bent_yes_pair,
};
use pvp_core_rs::cubic_f2::exact_fwht_forrelation_sum;
use pvp_core_rs::dvr_snf::SplitMix64;

#[test]
fn test_masked_cubic_bent_forrelation_and_exhaustive_m2_m4_walsh() {
    let mut rng = SplitMix64::new(0xB347_2026_0006_ABCD);

    // 1. Verify sampled GL+affine masked cubic-bent YES pairs at m = 2, 4, 6 have EXACT Phi == +1.0
    //    and genuine algebraic degree 3 at m = 6!
    for m in [2usize, 4, 6] {
        let exp_sum = 1i128 << (3 * m / 2);
        for c in [0u8, 1u8] {
            let (f, g) = sample_masked_cubic_bent_yes_pair(m, c, &mut rng);
            assert_eq!(exact_fwht_forrelation_sum(&f, &g), exp_sum);
            if m == 6 {
                // Fast Mobius ANF check that deg(f) == 3 and deg(g) == 3
                for tt in [&f, &g] {
                    let mut anf = tt.clone();
                    let mut step = 1usize;
                    while step < 64 {
                        for base in (0..64).step_by(step << 1) {
                            for i in 0..step {
                                anf[base + step + i] ^= anf[base + i];
                            }
                        }
                        step <<= 1;
                    }
                    let deg = anf
                        .iter()
                        .enumerate()
                        .filter(|&(_, &v)| v == 1)
                        .map(|(idx, _)| idx.count_ones())
                        .max()
                        .unwrap_or(0);
                    assert_eq!(deg, 3, "Expected genuine degree-3 cubic bent at m=6!");
                }
            }
        }
    }

    // 2. Verify exhaustive u64-bitplane scan at m = 2 (all 8 bent pairs) and m = 4 (all 896 bent pairs)
    //    matches our exact analytical Parseval/Gowers formula to 1e-14!
    for m in [2usize, 4] {
        let exh = exhaustive_bent_walsh_scan_small(m);
        let th = exact_population_walsh_discrepancies(m, BentNoMode::AntiDual);
        assert!((exh.delta_1 - th.delta_1).abs() < 1e-14);
        assert!((exh.delta_2 - th.delta_2).abs() < 1e-14);
        assert!((exh.delta_3 - th.delta_3).abs() < 1e-14);
        assert!((exh.delta_4 - th.delta_4).abs() < 1e-14);
        println!(
            "[Exhaustive Bent Walsh m={m} (K={})] Delta_1..4 = ({:.6}, {:.6}, {:.6}, {:.6})",
            exh.num_samples, exh.delta_1, exh.delta_2, exh.delta_3, exh.delta_4
        );
    }
}

#[test]
fn test_m6_10_67m_4tuples_u64_walsh_scanner_under_200ms() {
    let mut rng = SplitMix64::new(0x0064_0128_1066_8000);

    // Print exact population scaling m = 2 -> 4 -> 6 alongside empirical u64-sliced scan
    for m in [2usize, 4, 6] {
        let pop_ind = exact_population_walsh_discrepancies(m, BentNoMode::Independent);
        let pop_anti = exact_population_walsh_discrepancies(m, BentNoMode::AntiDual);
        println!(
            "[Exact Population Scaling m={m} (2N={})] Indep: Delta_2={:.6}, Delta_4={:.6} | AntiDual: Delta_2={:.6}, Delta_4={:.6}",
            pop_ind.n_coords, pop_ind.delta_2, pop_ind.delta_4, pop_anti.delta_2, pop_anti.delta_4
        );
    }

    // Run u64-sliced empirical scan across ALL C(128, 4) = 10,668,000 4-tuples at m = 6
    // for BOTH K = 64 (1 x u64 bitplane) and K = 256 (4 x u64 bitplanes) in < 0.2s!
    for (m, samples) in [(2usize, 256usize), (4, 256), (6, 64), (6, 256)] {
        let t0 = Instant::now();
        let emp = sample_and_scan_cubic_bent_discrepancies(m, samples, BentNoMode::Independent, &mut rng);
        let elapsed = t0.elapsed();
        println!(
            "[Empirical u64 Scan m={m} (2N={}, K={samples}, Indep)] elapsed = {:?} ({:.2} ms) | Delta_1..4 = ({:.4}, {:.4}, {:.4}, {:.4})",
            emp.n_coords,
            elapsed,
            elapsed.as_secs_f64() * 1e3,
            emp.delta_1,
            emp.delta_2,
            emp.delta_3,
            emp.delta_4
        );
        assert_eq!(emp.delta_1, 0.0);
        assert_eq!(emp.delta_3, 0.0);
        if m == 6 {
            assert_eq!(emp.n_coords, 128);
            assert!(
                elapsed.as_secs_f64() < 0.200,
                "Expected < 0.2s for 10,668,000 4-tuples at m=6 (K={samples}), took {:?}",
                elapsed
            );
        }
    }
}

#[test]
fn test_k_design_impostor_hierarchy_exact_u128() {
    // 1. Haar U(d) frame potentials: d >= 6 -> k! = 1, 2, 6, 24, 120, 720; d = 2 -> Catalan 1, 2, 5, 14, 42, 132
    let haar_large: Vec<u128> = (1..=6).map(|k| haar_unitary_frame_potential(6, k)).collect();
    assert_eq!(haar_large, vec![1, 2, 6, 24, 120, 720]);
    let haar_su2: Vec<u128> = (1..=6).map(|k| haar_unitary_frame_potential(2, k)).collect();
    assert_eq!(haar_su2, vec![1, 2, 5, 14, 42, 132]);

    // 2. Rung k = 1: Hyperoctahedral signed-permutation group B_{2^3} = B_8 (D = 8 >= 6)
    let f_b8: Vec<RationalU128> = (1..=6)
        .map(|k| frame_potential_hyperoctahedral(3, k))
        .collect();
    assert_eq!(f_b8[0], RationalU128::from_int(1)); // Exact 1-design!
    assert_eq!(f_b8[1], RationalU128::from_int(4)); // Snaps > 2 at k = 2!
    assert_eq!(f_b8[2], RationalU128::from_int(31));
    assert_eq!(f_b8[3], RationalU128::from_int(379));
    println!(
        "[Impostor k=1: B_8] F_1..6 = {:?}",
        f_b8.iter().map(|r| r.num).collect::<Vec<_>>()
    );

    // 3. Rung k = 2: r = 6 Metaplectic Qutrit Clifford Cl_m(3) (stable m >= 5)
    let f_cl3: Vec<u128> = (1..=6)
        .map(|k| frame_potential_qutrit_clifford_stable(k).num)
        .collect();
    assert_eq!(f_cl3, vec![1, 2, 8, 80, 2240, 183680]);
    println!("[Impostor k=2: r=6 Cl_m(3)] F_1..6 = {:?}", f_cl3);

    // 4. Rung k = 3: Qubit Clifford Cl_n(2) (exact 3-design, snaps to 30 > 24 at k = 4!)
    let f_cl2: Vec<u128> = (1..=6)
        .map(|k| frame_potential_qubit_clifford_stable(k).num)
        .collect();
    assert_eq!(f_cl2, vec![1, 2, 6, 30, 270, 4590]);
    for k in 1..=3 {
        assert_eq!(f_cl2[k - 1], factorial_u128(k));
    }
    assert_eq!(f_cl2[3], 30);
    let stab_prod_n4: Vec<u128> = (1..=4).map(|k| qubit_stabilizer_rising_product(4, k)).collect();
    assert_eq!(
        stab_prod_n4,
        vec![17, 17 * 18, 17 * 18 * 20, 17 * 18 * 20 * 24]
    );
    println!("[Impostor k=3: Cl_n(2)] F_1..6 = {:?}", f_cl2);

    // 5. Rung k = 5: Binary Icosahedral 2I subset SU(2) (120 exact golden-field elements!)
    let elems_2i = build_binary_icosahedral_2i();
    assert_eq!(elems_2i.len(), 120);
    // Verify unit norm (q0^2 + q1^2 + q2^2 + q3^2 == 4) and exact group closure on all 14,400 pairs!
    for q in &elems_2i {
        assert_eq!(q.norm_sq_times_4(), ZPhi::new(4, 0));
    }
    for a in &elems_2i {
        for b in &elems_2i {
            let prod = a.mul_2i(*b);
            assert!(
                elems_2i.binary_search(&prod).is_ok(),
                "2I closure failed on {:?} * {:?}",
                a,
                b
            );
        }
    }

    let mut raw_2i = Vec::new();
    let mut norm_2i = Vec::new();
    for k in 1..=6 {
        let (raw, norm_kfact) = frame_potential_binary_icosahedral(&elems_2i, k);
        raw_2i.push(raw);
        norm_2i.push(norm_kfact);
    }
    // Raw SU(2) frame potentials match Catalan C_1..C_5 = 1, 2, 5, 14, 42 and snap to 133 > 132 = C_6!
    let raw_ints: Vec<u128> = raw_2i.iter().map(|r| { assert_eq!(r.den, 1); r.num }).collect();
    assert_eq!(raw_ints, vec![1, 2, 5, 14, 42, 133]);

    // Haar-normalized k!-scaled potentials match 1, 2, 6, 24, 120 = k! for k=1..5 and snap to 7980/11 > 720 at k=6!
    for k in 1..=5 {
        assert_eq!(norm_2i[k - 1], RationalU128::from_int(factorial_u128(k)));
    }
    assert_eq!(norm_2i[5], RationalU128::new(7980, 11));
    assert!(norm_2i[5].to_f64() > 720.0);
    println!(
        "[Impostor k=5: 2I < SU(2) (120 elems)] Raw SU(2) F_1..6 = {:?} (vs Catalan {:?}) | Haar-norm k! scale = 1, 2, 6, 24, 120, {}/{} ({:.4} > 720)",
        raw_ints,
        haar_su2,
        norm_2i[5].num,
        norm_2i[5].den,
        norm_2i[5].to_f64()
    );
}
