use std::cell::Cell;

use pvp_core_rs::common::{KloostermanUnitary, SplitMix64};
use pvp_core_rs::extremal_forr_crypt::{
    is_in_completed_mm_exact, random_anf_of_degree, GirishServedioInstance, GoldApnCubicInstance,
};
use pvp_core_rs::psap_kloosterman_frontier::{
    compute_ext_deriv_algebra, compute_lie_center, diagnose_bent_instance,
    frob_orbit_probe_vectors, frobenius_semisimple_projection, psap_ext_deriv_attack,
    run_kloosterman_benchmark, ScrambledKasamiInstance, ScrambledPsApInstance,
};

#[test]
fn test_psap_exact_dual_and_1query_attack_n8_n10_n12() {
    for &(m, trials) in &[(4usize, 16usize), (5usize, 8usize), (6usize, 4usize)] {
        let mut rng = SplitMix64::new(0x505a_0000 + m as u64);
        let mut broken = 0usize;
        let mut field_hits = 0usize;
        let mut nil_hits = 0usize;
        let mut non_mm_count = 0usize;

        for t in 0..trials {
            let sigma = (t & 1) as u8;
            let inst = ScrambledPsApInstance::generate(m, sigma, &mut rng);
            assert!(
                inst.verify_exact_dual(),
                "Dillon PS_ap m={} trial={} failed exact dual verification",
                m,
                t
            );

            // At m = 4 (n = 8), certify whether the instance sits outside M#.
            let in_mm = if m == 4 {
                is_in_completed_mm_exact(&inst.f_anf)
            } else {
                false
            };
            if !in_mm {
                non_mm_count += 1;
            }

            let queries = Cell::new(0usize);
            let res = psap_ext_deriv_attack(&inst.f_anf, |y| {
                queries.set(queries.get() + 1);
                inst.eval_g(y)
            });

            if in_mm {
                // Degenerate m = 4 instance that landed in M#; handled by M# LinearChain.
                if let Ok(r) = res {
                    assert_eq!(r.recovered_sigma, sigma);
                    assert_eq!(queries.get(), 1);
                }
                continue;
            }

            let r = res.unwrap_or_else(|e| {
                panic!("PS_ap m={} trial={} attack failed: {}", m, t, e);
            });
            assert_eq!(
                r.recovered_sigma, sigma,
                "PS_ap m={} trial={} recovered wrong sigma",
                m, t
            );
            assert_eq!(
                queries.get(),
                1,
                "PS_ap m={} trial={} used {} queries (expected 1)",
                m,
                t,
                queries.get()
            );
            if r.branch == "frobenius_field" {
                assert_eq!(
                    r.recovered_origin,
                    inst.true_origin(),
                    "PS_ap m={} trial={} recovered wrong secret origin",
                    m,
                    t
                );
                assert_eq!(r.dim_frob_field, m);
                field_hits += 1;
            } else {
                nil_hits += 1;
            }
            broken += 1;
        }

        assert_eq!(
            broken, non_mm_count,
            "Every non-M# scrambled Dillon PS_ap instance at m={} must break in 1 query",
            m
        );
        if m >= 5 {
            assert_eq!(
                field_hits, trials,
                "All m={} trials should isolate the exact m-dim Frobenius field directly",
                m
            );
        }
        eprintln!(
            "[PS_ap m={} n={}] non-M# broken = {}/{} (field={}, nilpotent={})",
            m,
            2 * m,
            broken,
            non_mm_count,
            field_hits,
            nil_hits
        );
    }
}

#[test]
fn test_kasami_vs_psap_vs_mm_structural_separation() {
    let mut rng = SplitMix64::new(0x4a5a_0001);

    // 1. Girish-Servedio degree-4 M# on n = 10.
    let h_gs = random_anf_of_degree(5, 4, &mut rng);
    let gs = GirishServedioInstance::generate(10, h_gs, 1, &mut rng);
    let diag_gs = diagnose_bent_instance("GS_M#_deg4", &gs.f_anf, 0, gs.sigma, |y| gs.eval_g(y));

    // 2. Canonne-Chen-Mestre Gold-APN cubic M# on n = 10.
    let gold = GoldApnCubicInstance::generate(5, 0, &mut rng);
    let diag_gold =
        diagnose_bent_instance("Gold_M#_deg3", &gold.f_anf, 0, gold.sigma, |y| gold.eval_g(y));

    // 3. Scrambled Dillon PS_ap on n = 8, 10, 12.
    let mut psap_diags = Vec::new();
    for m in [4usize, 5, 6] {
        let inst = ScrambledPsApInstance::generate(m, (m & 1) as u8, &mut rng);
        assert!(inst.verify_exact_dual());
        let d = diagnose_bent_instance("Dillon_PS_ap", &inst.f_anf, inst.true_origin(), inst.sigma, |y| {
            inst.eval_g(y)
        });
        assert_eq!(d.dim_v2, 0);
        if m >= 5 {
            assert_eq!(d.dim_ext_deriv, m);
            assert_eq!(d.dim_frob_field, m);
            assert!(d.origin_recovered);
            assert!(d.single_query_break_ok);
        }
        psap_diags.push(d);
    }

    // 4. Scrambled Kasami bent on (n, k) in {(8, 3), (10, 3), (12, 5)}.
    let mut kasami_diags = Vec::new();
    for &(n, k) in &[(8usize, 3usize), (10usize, 3usize), (12usize, 5usize)] {
        let inst = ScrambledKasamiInstance::generate(n, k, (n / 2 & 1) as u8, &mut rng);
        let d = diagnose_bent_instance("Kasami_bent", &inst.f_anf, inst.true_origin(), inst.sigma, |y| {
            inst.eval_g(y)
        });
        assert_eq!(d.dim_v2, 0, "Kasami n={} must have dim(V_2) == 0", n);
        assert_eq!(d.dim_centroid, 1, "Kasami n={} centroid must be trivial (dim 1)", n);
        if n >= 10 {
            assert_eq!(
                d.dim_ext_deriv, 2,
                "Kasami n={} extended derivation algebra must collapse to F_4 (dim 2)",
                n
            );
            assert_eq!(
                d.dim_frob_field, 2,
                "Kasami n={} Frobenius semisimple center must equal F_4 (dim 2)",
                n
            );
            assert!(
                d.origin_recovered,
                "Kasami n={} F_4 symmetry M_omega still recovers the secret affine origin z_0",
                n
            );
            assert!(
                !d.single_query_break_ok,
                "Kasami n={} must escape the projective-spread m-plane attack",
                n
            );
        }
        kasami_diags.push(d);
    }

    assert!(diag_gs.dim_v2 >= 5);
    assert_eq!(diag_gold.degree, 3);

    eprintln!("\n=== Frontier B Algebraic Invariant Comparison ===");
    eprintln!(
        "{:<14} {:>3} {:>4} {:>6} {:>8} {:>7} {:>6} {:>6} {:>7} {:>6}",
        "Family", "n", "deg", "dimV2", "dimCent", "dimExt", "dimZ", "dimFr", "z0_ok", "1q_brk"
    );
    for d in std::iter::once(&diag_gs)
        .chain(std::iter::once(&diag_gold))
        .chain(psap_diags.iter())
        .chain(kasami_diags.iter())
    {
        eprintln!(
            "{:<14} {:>3} {:>4} {:>6} {:>8} {:>7} {:>6} {:>6} {:>7} {:>6}",
            d.family,
            d.n,
            d.degree,
            d.dim_v2,
            d.dim_centroid,
            d.dim_ext_deriv,
            d.dim_center,
            d.dim_frob_field,
            d.origin_recovered,
            d.single_query_break_ok
        );
    }
}

#[test]
fn test_kloosterman_weil_bounds_and_unitarity_c6_c8_c10_c12() {
    for &c in &[6usize, 8, 10, 12] {
        let dim = 1usize << c;
        let weil = 2.0 / ((1usize << (c / 2)) as f64);
        let pure = KloostermanUnitary::pure(c, 1);
        let bent = KloostermanUnitary::bent_modulated(c, 0);

        // Verify exact orthogonality W^T W v = v on a pseudo-random vector.
        let mut rng = SplitMix64::new(0x7e57_0000 + c as u64);
        let v: Vec<f64> = (0..dim)
            .map(|_| ((rng.next_u64() >> 11) as f64) * (1.0 / ((1u64 << 53) as f64)) - 0.5)
            .collect();
        let norm_v: f64 = v.iter().map(|x| x * x).sum::<f64>().sqrt();
        for u in [&pure, &bent] {
            let mut wv = vec![0.0; dim];
            let mut wtwv = vec![0.0; dim];
            u.apply(&v, &mut wv);
            u.apply_transpose(&wv, &mut wtwv);
            let norm_wv: f64 = wv.iter().map(|x| x * x).sum::<f64>().sqrt();
            let err: f64 = v
                .iter()
                .zip(wtwv.iter())
                .map(|(a, b)| (a - b).abs())
                .fold(0.0, f64::max);
            assert!((norm_wv - norm_v).abs() < 1e-11);
            assert!(err < 1e-11);
        }

        // Exact full-matrix Weil check for c <= 10 (all 2^{2c} entries).
        if c <= 10 {
            let (max_all, max_off) = pure.max_entry_amplitude(true);
            assert!(
                (max_all - 1.0).abs() < 1e-11,
                "Pure Kloosterman spike (t_alpha, 0) must equal 1.0"
            );
            assert!(
                max_off <= weil + 1e-11,
                "c={} pure Kloosterman off-spike max {} exceeded Weil bound {}",
                c,
                max_off,
                weil
            );
            let (bent_max, _) = bent.max_entry_amplitude(true);
            assert!(
                bent_max < 0.55,
                "c={} bent-modulated Kloosterman must eliminate unit spike (got {})",
                c,
                bent_max
            );
        }
    }
}

#[test]
fn test_kloosterman_heavy_tail_stabilizer_and_adversarial_benchmarks() {
    eprintln!("\n=== Frontier C Kloosterman / Weil Non-Clifford Scrambling Benchmarks ===");
    eprintln!(
        "{:>2} {:>7} {:>7} {:>7} | {:>6} {:>7} {:>7} {:>7} {:>7} | {:>6} {:>6} {:>6} | {:>6} {:>6} {:>6} {:>6} {:>6} {:>6} | {:>6} {:>6} {:>6} {:>6} {:>6}",
        "c",
        "Weil",
        "MaxOff",
        "MaxBnt",
        "ClfLag",
        "LagPmn",
        "LagBnt",
        "U2Pmn",
        "U2Bnt",
        "SubP1",
        "SubPmn",
        "SubBnt",
        "L4Pmn",
        "L4Bnt",
        "L8Pmn",
        "L8Bnt",
        "L16Pm",
        "L16Bn",
        "AdvW1",
        "AdvPm",
        "AdvBn",
        "Ad8Bn",
        "Ad8Fm"
    );

    for &c in &[6usize, 8, 10, 12] {
        let row = run_kloosterman_benchmark(c, c <= 10);
        eprintln!(
            "{:>2} {:>7.4} {:>7.4} {:>7.4} | {:>6.4} {:>7.4} {:>7.4} {:>7.4} {:>7.4} | {:>6.4} {:>6.4} {:>6.4} | {:>6.4} {:>6.4} {:>6.4} {:>6.4} {:>6.4} {:>6.4} | {:>6.4} {:>6.4} {:>6.4} {:>6.4} {:>6.4}",
            row.c,
            row.weil_bound,
            row.pure_max_off_spike,
            row.bent_max_all,
            row.lagrangian_clifford_norm,
            row.lagrangian_pure_basis_min_max,
            row.lagrangian_bent_max,
            row.union2_pure_basis_min_max,
            row.union2_bent_max,
            row.subfield_trap_single_pure,
            row.subfield_trap_pure_basis_min,
            row.subfield_trap_bent,
            row.lmt_d4_pure_min,
            row.lmt_d4_bent,
            row.lmt_d8_pure_min,
            row.lmt_d8_bent,
            row.lmt_d16_pure_min,
            row.lmt_d16_bent,
            row.adv_sqrt_n_fixed_w1,
            row.adv_sqrt_n_crushed_by_basis_min,
            row.adv_sqrt_n_fixed_bent,
            row.adv_d8_fixed_bent,
            row.adv_d8_crushed_by_bent_family_min
        );

        // Quantitative assertions:
        assert!(row.pure_max_off_spike <= row.weil_bound + 1e-10);
        assert!((row.lagrangian_clifford_norm - 1.0).abs() < 1e-10);
        assert!(
            row.lagrangian_pure_basis_min_max < 0.90,
            "c={} pure Kloosterman basis min on Lagrangian subspaces must stay strictly < 0.90",
            c
        );
        assert!(
            row.lagrangian_bent_max < 0.90,
            "c={} bent-modulated Kloosterman on Lagrangian subspaces must stay strictly < 0.90",
            c
        );
        assert!(
            (row.subfield_trap_single_pure - 1.0).abs() < 1e-9,
            "c={} subfield annihilator trap F_{{2^(c/2)}}^perp must hit 1.0 for some single W_alpha",
            c
        );
        assert!(
            row.subfield_trap_pure_basis_min < 0.90 && row.subfield_trap_bent < 0.90,
            "c={} basis family min and bent-modulated Kloosterman must both break the subfield trap",
            c
        );
        // Heavy-tail LMT00 bad sets stay close to Marchenko-Pastur 2*sqrt(delta*(1-delta)):
        assert!(row.lmt_d4_bent < 0.95);
        assert!(row.lmt_d8_bent < 0.80);
        assert!(row.lmt_d16_bent < 0.65);
    }
}

#[test]
fn test_psap_frob_spread_transversal_meets_every_member_n10_n12() {
    use pvp_core_rs::common::gf2_mat_vec;
    use std::collections::BTreeSet;
    for m in [5usize, 6] {
        let n = 2 * m;
        let mut rng = SplitMix64::new(0x7a7a_0000 + m as u64);
        let inst = ScrambledPsApInstance::generate(m, 0, &mut rng);
        let ext = compute_ext_deriv_algebra(&inst.f_anf);
        let center = compute_lie_center(&ext, n);
        let frob = frobenius_semisimple_projection(&center, n);
        assert_eq!(frob.len(), m, "hidden field E has dimension m");

        // Canonical label of the plane E v: its full point set.
        let plane = |v: u64| -> Vec<u64> {
            let basis: Vec<u64> = frob.iter().map(|b| gf2_mat_vec(b, v)).collect();
            let mut pts = vec![0u64];
            for &b in &basis {
                let cur = pts.len();
                for j in 0..cur {
                    let x = pts[j] ^ b;
                    pts.push(x);
                }
            }
            pts.sort_unstable();
            pts.dedup();
            pts
        };

        let probes = frob_orbit_probe_vectors(&frob, n);
        // Skip the 32 pseudo-random prefix; the transversal alone must meet all members.
        let transversal = &probes[32..];
        assert_eq!(transversal.len(), (1usize << m) + 1);
        let members: BTreeSet<Vec<u64>> = transversal.iter().map(|&v| plane(v)).collect();
        assert_eq!(members.len(), (1usize << m) + 1, "one probe per spread member at m={}", m);
        let mut covered = BTreeSet::new();
        for p in &members {
            assert_eq!(p.len(), 1usize << m, "E v is an m-plane");
            covered.extend(p.iter().copied().filter(|&x| x != 0));
        }
        assert_eq!(covered.len(), (1usize << n) - 1, "spread partitions F_2^n minus 0");
    }
}
