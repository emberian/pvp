use std::cell::Cell;
use std::time::Instant;

use pvp_core_rs::extremal_forr_crypt::{
    AnfPoly, Robp, SplitMix64, build_cnf_dual_copy_perm, build_cubic_tensor_slices,
    build_dillon_ps_ap_n8, build_even_parity_groups_robp, build_read_once_cnf_robp,
    combine_cubic_slice, compute_linear_derivative_chain_v2, corank2_kernel_rank_harvest_attack,
    exact_forr_sum_fwht, fwht_in_place, gf2_rank, gf2m_pow, gold_apn_anf_coords, gold_apn_inv_exp,
    is_in_completed_mm_exact, linear_chain_dickson_arf_attack, primitive_poly,
    random_anf_of_degree, solve_extremal_forr_robp, verify_width3_contraction_exact,
    width2_cp_decomp, width2_permuted_forr_exact, GirishServedioInstance, GoldApnCubicInstance,
};

fn random_perm(n: usize, rng: &mut SplitMix64) -> Vec<usize> {
    let mut p: Vec<usize> = (0..n).collect();
    for i in (1..n).rev() {
        let j = rng.next_usize(i + 1);
        p.swap(i, j);
    }
    p
}

fn random_robp(width: usize, n: usize, rng: &mut SplitMix64) -> Robp {
    let mut step = Vec::with_capacity(n);
    for _ in 0..n {
        let mut t0 = vec![0usize; width];
        let mut t1 = vec![0usize; width];
        for s in 0..width {
            t0[s] = rng.next_usize(width);
            t1[s] = rng.next_usize(width);
        }
        step.push([t0, t1]);
    }
    let mut out = vec![false; width];
    for s in 0..width {
        out[s] = (rng.next_u64() & 1) != 0;
    }
    // Ensure non-constant output if width >= 2.
    if width >= 2 && out.iter().all(|&b| b == out[0]) {
        out[1] = !out[0];
    }
    Robp {
        width,
        init: rng.next_usize(width),
        step,
        out,
    }
}

/// Builds a rich non-degenerate width-2 ROBP mixing parity toggles and conditional resets
/// so that CP-rank is non-trivial (produces non-power-of-2 Forrelation sums).
fn rich_width2_robp(n: usize, rng: &mut SplitMix64) -> Robp {
    // Catalog of non-trivial 2-state transitions: id, flip, const0, const1.
    let maps: [[usize; 2]; 4] = [[0, 1], [1, 0], [0, 0], [1, 1]];
    let mut step = Vec::with_capacity(n);
    for i in 0..n {
        // Alternate mostly-bijective layers with conditional single-bit resets.
        let (m0, m1) = if i % 2 == 1 {
            let r = rng.next_usize(2); // 0 or 1
            let p = rng.next_usize(2);
            if (rng.next_u64() & 1) == 0 {
                (maps[p], maps[2 + r])
            } else {
                (maps[2 + r], maps[p])
            }
        } else {
            (maps[rng.next_usize(2)], maps[rng.next_usize(2)])
        };
        step.push([m0.to_vec(), m1.to_vec()]);
    }
    Robp {
        width: 2,
        init: rng.next_usize(2),
        step,
        out: vec![false, true],
    }
}

#[test]
fn test_width2_cp_rank_and_permuted_forr_exact() {
    let mut rng = SplitMix64::new(0x1122_3344_5566_7788);
    let n = 10usize;
    let mut non_pow2_seen = 0usize;

    for trial in 0..24 {
        let f = if trial < 12 {
            rich_width2_robp(n, &mut rng)
        } else if trial == 23 {
            // Constant width-2 ROBP edge case.
            let mut r = random_robp(2, n, &mut rng);
            r.out = vec![true, true];
            r
        } else {
            random_robp(2, n, &mut rng)
        };
        let g = random_robp(5, n, &mut rng);
        let perm = random_perm(n, &mut rng);

        let terms = width2_cp_decomp(&f);
        assert!(
            terms.len() <= n + 1,
            "CP-rank {} exceeded N+1={}",
            terms.len(),
            n + 1
        );

        let fast_sum = width2_permuted_forr_exact(&f, &g, &perm);
        let brute_sum = exact_forr_sum_fwht(&f, &g, &perm);
        assert_eq!(
            fast_sum, brute_sum,
            "trial {}: fast {} != brute {}",
            trial, fast_sum, brute_sum
        );

        // Verify Fourier L1 bound: sum_y |f_hat(y)| <= (N + 1) * 2^N.
        let mut f_hat = f.truth_table_pm1();
        fwht_in_place(&mut f_hat);
        let l1_scaled: i128 = f_hat.iter().map(|v| v.abs()).sum();
        assert!(
            l1_scaled <= ((n as i128) + 1) * (1i128 << n),
            "Fourier L1 violated: {} > {}",
            l1_scaled,
            ((n as i128) + 1) * (1i128 << n)
        );
        assert!(fast_sum.abs() <= ((n as i128) + 1) * (1i128 << n));

        let abs_s = fast_sum.unsigned_abs();
        if abs_s > 0 && !abs_s.is_power_of_two() {
            non_pow2_seen += 1;
        }
    }
    assert!(
        non_pow2_seen >= 3,
        "expected non-power-of-2 exact sums from rich width-2 ROBPs, saw {}",
        non_pow2_seen
    );

    // Large N = 40 stress test (exact O(N^2 * w_g), where 2^40 FWHT is intractable).
    let n_big = 40usize;
    let f_big = rich_width2_robp(n_big, &mut rng);
    let g_big = random_robp(6, n_big, &mut rng);
    let perm_big = random_perm(n_big, &mut rng);
    let t0 = Instant::now();
    let s_big = width2_permuted_forr_exact(&f_big, &g_big, &perm_big);
    let dt = t0.elapsed();
    assert!(s_big.abs() <= ((n_big as i128) + 1) * (1i128 << n_big));
    println!(
        "[Thm 1.1] Width-2 CP-rank: 24/24 exact FWHT matches ({} non-pow2 sums); N=40 w_g=6 solved in {:?}",
        non_pow2_seen, dt
    );
}

#[test]
fn test_width3_cnf_dual_copy_gapp_and_k4_vertex_cover() {
    // Helper: count satisfying assignments of CNF on V variables by brute force.
    let count_sat = |clauses: &[Vec<(usize, bool)>], num_vars: usize| -> (i128, i128) {
        let mut cnt = 0i128;
        let mut sat_zero = 0i128;
        for assign in 0..(1usize << num_vars) {
            let ok = clauses.iter().all(|cl| {
                cl.iter().any(|&(v, is_neg)| {
                    let bit = ((assign >> v) & 1) != 0;
                    if is_neg { !bit } else { bit }
                })
            });
            if ok {
                cnt += 1;
                if assign == 0 {
                    sat_zero = 1;
                }
            }
        }
        (cnt, sat_zero)
    };

    // 1. 3-CNF instance (V=4, N=12 literal occurrences).
    let cnf3: Vec<Vec<(usize, bool)>> = vec![
        vec![(0, false), (1, true), (2, false)],
        vec![(0, true), (1, false), (3, false)],
        vec![(1, false), (2, true), (3, true)],
        vec![(0, false), (2, false), (3, true)],
    ];
    let (f1, vars1) = build_read_once_cnf_robp(&cnf3);
    let (gs1, perm1) = build_cnf_dual_copy_perm(&vars1, 4);
    let g1 = build_even_parity_groups_robp(&gs1);
    let (sat1, psi0_1) = count_sat(&cnf3, 4);
    let s1_exact = exact_forr_sum_fwht(&f1, &g1, &perm1);
    let n1 = vars1.len();
    let s1_formula = (1i128 << (n1 - 4 + 2)) * sat1 - (1i128 << n1) * (1 + 2 * psi0_1);
    assert_eq!(s1_exact, s1_formula);

    // 2. Monotone 2-CNF / #Vertex-Cover(K_4):
    // 4 vertices (0..4), 6 edges => 12 literal occurrences, every vertex has degree 3.
    let k4_edges: Vec<Vec<(usize, bool)>> = vec![
        vec![(0, false), (1, false)],
        vec![(0, false), (2, false)],
        vec![(0, false), (3, false)],
        vec![(1, false), (2, false)],
        vec![(1, false), (3, false)],
        vec![(2, false), (3, false)],
    ];
    let (f_k4, vars_k4) = build_read_once_cnf_robp(&k4_edges);
    let (gs_k4, perm_k4) = build_cnf_dual_copy_perm(&vars_k4, 4);
    assert_eq!(gs_k4, vec![3, 3, 3, 3]); // Pure fixed g_{EVEN_3}!
    let g_k4 = build_even_parity_groups_robp(&gs_k4);
    let (vc_k4, psi0_k4) = count_sat(&k4_edges, 4);
    assert_eq!(vc_k4, 5);
    assert_eq!(psi0_k4, 0);
    let s_k4 = exact_forr_sum_fwht(&f_k4, &g_k4, &perm_k4);
    assert_eq!(s_k4, (1i128 << 10) * 5 - (1i128 << 12));
    assert_eq!(s_k4, 1024);

    // 3. GapP selector identity: Psi(x, s) = (Phi_A(x) if s=1 else Phi_B(x)) via 1 selector var s.
    // On V_x = 3 vars + 1 selector var s = 3 (total V = 4):
    // When s=0 (false), clauses with (s, false) active => Phi_B; when s=1 (true), clauses with (s, true) active => Phi_A.
    // Choose Phi_A with 4 solutions, Phi_B with 3 solutions (and neither satisfied at 0^3 => Psi(0^4)=0).
    let phi_a: Vec<Vec<(usize, bool)>> = vec![
        vec![(0, false), (1, false)], // x0 | x1 (6 sols)
        vec![(2, false)],             // x2 (3 sols with x0|x1 => 3 sols!)
    ];
    let phi_b: Vec<Vec<(usize, bool)>> = vec![
        vec![(0, false), (1, false)], // x0 | x1 (6 sols)
    ];
    let mut gap_clauses: Vec<Vec<(usize, bool)>> = Vec::new();
    for cl in &phi_a {
        let mut c = cl.clone();
        c.push((3, true)); // ~s | cl (enforces cl when s=1)
        gap_clauses.push(c);
    }
    for cl in &phi_b {
        let mut c = cl.clone();
        c.push((3, false)); // s | cl (enforces cl when s=0)
        gap_clauses.push(c);
    }
    let (f_gap, vars_gap) = build_read_once_cnf_robp(&gap_clauses);
    let (gs_gap, perm_gap) = build_cnf_dual_copy_perm(&vars_gap, 4);
    let g_gap = build_even_parity_groups_robp(&gs_gap);
    let (sat_gap, psi0_gap) = count_sat(&gap_clauses, 4);
    assert_eq!(sat_gap, 3 + 6);
    assert_eq!(psi0_gap, 0);
    let s_gap = exact_forr_sum_fwht(&f_gap, &g_gap, &perm_gap);
    let n_gap = vars_gap.len();
    assert_eq!(
        s_gap,
        (1i128 << (n_gap - 4 + 2)) * sat_gap - (1i128 << n_gap)
    );
    println!(
        "[Thm 1.2] Width-(3,3) CNF/#VC(K_4)/GapP exact identities verified: 3-CNF S={}, #VC(K_4)=5 S={}, selector S={}",
        s1_exact, s_k4, s_gap
    );
}

#[test]
fn test_width3_contraction_11_4_and_15_4_exact() {
    let t0 = Instant::now();
    let cert = verify_width3_contraction_exact();
    let elapsed = t0.elapsed();

    assert_eq!(cert.max_1step_scaled, 6, "1-step max must be 6/4 = 3/2");
    assert_eq!(cert.canon_1step_count, 4, "must have exactly 4 canonical 1-step pairs");
    assert_eq!(cert.max_2step_scaled, 16, "2-step max must be 16/8 = 2");
    assert_eq!(
        cert.canon_2step_from_crit_count, 12,
        "S1_crit must produce exactly 12 canonical 2-step states"
    );
    assert_eq!(
        cert.critical_2step_count, 2,
        "only S2[4] and S2[6] exceed 14/8 = 7/4"
    );
    assert_eq!(
        cert.max_3step_scaled, 44,
        "3-step max over all 729^3 triples must be 44/16 = 11/4"
    );
    assert_eq!(
        cert.witness_3step_scaled, 44,
        "explicit 3-step witness must attain exact 44/16 = 11/4"
    );
    assert_eq!(
        cert.max_4step_scaled, 120,
        "4-step max over all 729^4 4-tuples must be 120/32 = 15/4"
    );
    println!(
        "[Thm 1.4] Width-3 exact contraction verified in {:?}: 1-step=6/4 (4 canon), 2-step=16/8 (12 canon, 2 crit), 3-step=44/16=11/4 (witness=44, {} canon3), 4-step=120/32=15/4",
        elapsed, cert.canon_3step_count
    );
}

#[test]
fn test_extremal_forr_robp_single_sided_collapse() {
    // Width-4 bent ROBP: f(x) = XOR_{i=0}^{m-1} (x_{2i} & x_{2i+1}) ^ <x, a> ^ c
    // States: 0 = (parity 0, prev 0), 1 = (parity 0, prev 1), 2 = (parity 1, prev 0), 3 = (parity 1, prev 1).
    let mut rng = SplitMix64::new(0xdead_beef_cafe_1234);
    for &n in &[6usize, 8, 10, 20, 40] {
        let m = n / 2;
        let a_shift = rng.next_mask(n);
        let c0 = (rng.next_u64() & 1) as u8;
        let sigma = (rng.next_u64() & 1) as u8;

        let mut step = Vec::with_capacity(n);
        for i in 0..n {
            let ai = ((a_shift >> i) & 1) as usize;
            let mut t0 = vec![0usize; 4];
            let mut t1 = vec![0usize; 4];
            for s in 0..4 {
                let par = s >> 1;
                let prev = s & 1;
                for b in 0..2 {
                    let next_s = if i % 2 == 0 {
                        // First bit of pair: add ai*b to parity, store prev = b.
                        let new_par = par ^ (ai & b);
                        (new_par << 1) | b
                    } else {
                        // Second bit of pair: add (prev & b) ^ (ai & b) to parity, clear prev = 0.
                        let new_par = par ^ (prev & b) ^ (ai & b);
                        new_par << 1
                    };
                    if b == 0 {
                        t0[s] = next_s;
                    } else {
                        t1[s] = next_s;
                    }
                }
            }
            step.push([t0, t1]);
        }
        let out = vec![c0 != 0, c0 != 0, c0 == 0, c0 == 0];
        let robp = Robp {
            width: 4,
            init: 0,
            step,
            out,
        };

        // Exact analytical dual at 0^n: sum_x (-1)^{x0 x1 ^ a0 x0 ^ a1 x1} = 2 * (-1)^{a0 a1}.
        let mut expected_f_dual_0 = c0;
        for p in 0..m {
            let a0 = ((a_shift >> (2 * p)) & 1) as u8;
            let a1 = ((a_shift >> (2 * p + 1)) & 1) as u8;
            expected_f_dual_0 ^= a0 & a1;
        }
        if n <= 10 {
            let mut f_hat = robp.truth_table_pm1();
            fwht_in_place(&mut f_hat);
            let target = 1i128 << m;
            assert!(f_hat.iter().all(|v| v.abs() == target));
            assert_eq!(f_hat[0], if expected_f_dual_0 != 0 { -target } else { target });
        }

        let g_at_zero = expected_f_dual_0 ^ sigma;
        let recovered = solve_extremal_forr_robp(&robp, g_at_zero).expect("ROBP collapse");
        assert_eq!(recovered, sigma, "ROBP collapse failed at n={}", n);
    }
    println!("[Thm 2.1] Asymmetric width-4 ROBP Extremal Forrelation collapse: 5/5 exact (n=6..40)");
}

#[test]
fn test_linear_chain_dickson_arf_gs26_100pct() {
    let mut rng = SplitMix64::new(0x2026_0508_1337_9999);
    let mut total_cases = 0usize;
    let mut degenerate_cases = 0usize;
    let t_lc = Instant::now();

    // 1. Generic degree-d random h across (n, d) in {(8,3), (10,3), (8,4), (12,3), (12,4)}.
    for &(n, d) in &[(8usize, 3usize), (10, 3), (8, 4), (12, 3), (12, 4)] {
        let m = n / 2;
        for trial in 0..5 {
            let mut h = random_anf_of_degree(m, d, &mut rng);
            // Guarantee actual degree d on at least half the trials.
            if h.degree() < d && d <= m {
                let top_mon = (1u64 << d) - 1;
                h = h.xor(&AnfPoly::from_monomials(m, vec![top_mon]));
            }
            let sigma = (trial & 1) as u8;
            let inst = GirishServedioInstance::generate(n, h, sigma, &mut rng);

            // Cross-check exact bentness & exact dual formula against full FWHT for n <= 10.
            if n <= 10 && trial == 0 {
                let spec = inst.f_anf.walsh_spectrum();
                let target = 1i128 << m;
                for (y, &w) in spec.iter().enumerate() {
                    assert_eq!(w.abs(), target, "GS instance not bent at n={}", n);
                    let f_tilde_y: u8 = if w < 0 { 1 } else { 0 };
                    assert_eq!(
                        inst.eval_g(y as u64),
                        f_tilde_y ^ sigma,
                        "GS dual mismatch at n={}, y={}",
                        n,
                        y
                    );
                }
            }

            let g0 = inst.eval_g(0);
            let res = linear_chain_dickson_arf_attack(&inst.f_anf, g0)
                .expect("LinearChain-DicksonArf must succeed deterministically");
            assert_eq!(
                res.recovered_sigma, sigma,
                "sigma mismatch at (n={}, d={}, trial={})",
                n, d, trial
            );
            assert_eq!(res.radical_dim_r + res.symplectic_pairs_s, m);
            total_cases += 1;
        }
    }

    // 2. Adversarially degenerate h (zero h, quadratic h, partial-variable cubic h => dim(V_2) > m).
    for &n in &[8usize, 10, 12] {
        let m = n / 2;
        let deg_hs = vec![
            // h = 0 => dim(V_2) = 2m, r = 0, s = m
            AnfPoly::zero(m),
            // Pure quadratic h => dim(V_2) = 2m, r = 0, s = m
            random_anf_of_degree(m, 2, &mut rng),
            // Cubic h depending ONLY on (z_0, z_1, z_2) => intermediate 0 < r < m, s > 0, dim(V_2) > m!
            AnfPoly::from_monomials(m, vec![0b111, 0b011, 0b100]),
        ];
        for (idx, h) in deg_hs.into_iter().enumerate() {
            let sigma = (idx & 1) as u8;
            let inst = GirishServedioInstance::generate(n, h, sigma, &mut rng);
            let g0 = inst.eval_g(0);
            let res = linear_chain_dickson_arf_attack(&inst.f_anf, g0)
                .expect("degenerate GS instance must still break deterministically");
            assert_eq!(res.recovered_sigma, sigma);
            assert_eq!(res.radical_dim_r + res.symplectic_pairs_s, m);
            assert!(
                res.dim_v2 > m,
                "expected degenerate dim(V_2) > m={}, got {}",
                m,
                res.dim_v2
            );
            degenerate_cases += 1;
            total_cases += 1;
        }
    }

    println!(
        "[Thm 2.3] LinearChain-DicksonArf: {}/{} (100%) exact recovery in {:?} (incl. {} degenerate dim(V_2)>m cases, r+s=m always, 1 query g(0))",
        total_cases, total_cases, t_lc.elapsed(), degenerate_cases
    );
}

#[test]
fn test_corank2_kernel_rank_harvest_gold_apn_100pct() {
    // 1. Verify Gold APN ANF coordinate formulas and inverse exponents for m = 5 and m = 7.
    for &m in &[5usize, 7] {
        let poly = primitive_poly(m);
        let inv_exp = gold_apn_inv_exp(m);
        let coords = gold_apn_anf_coords(m, poly);
        for z in 0..(1u64 << m) {
            let z3 = if z == 0 { 0 } else { gf2m_pow(z, 3, m, poly) };
            let back = if z3 == 0 {
                0
            } else {
                gf2m_pow(z3, inv_exp, m, poly)
            };
            assert_eq!(back, z, "Gold APN inverse failed at m={}, z={}", m, z);
            let mut anf_val = 0u64;
            for (bit, c) in coords.iter().enumerate() {
                if c.eval(z) != 0 {
                    anf_val |= 1u64 << bit;
                }
            }
            assert_eq!(anf_val, z3, "Gold APN ANF mismatch at m={}, z={}", m, z);
        }
    }

    let mut rng = SplitMix64::new(0x7777_8888_9999_aaaa);
    let mut total_broken = 0usize;
    let mut total_slices_checked = 0usize;
    let mut attack_time_total = std::time::Duration::ZERO;

    for &m in &[5usize, 7] {
        let n = 2 * m;
        for trial in 0..8 {
            let sigma = (trial & 1) as u8;
            let inst = GoldApnCubicInstance::generate(m, sigma, &mut rng);
            assert_eq!(inst.f_anf.degree(), 3);

            // At n = 10, verify exact bentness and exact dual formula across all 1024 inputs!
            if m == 5 && trial == 0 {
                let spec = inst.f_anf.walsh_spectrum();
                let target = 1i128 << m;
                for (y, &w) in spec.iter().enumerate() {
                    assert_eq!(w.abs(), target, "Gold-APN cubic M# not bent at y={}", y);
                    let f_tilde_y: u8 = if w < 0 { 1 } else { 0 };
                    assert_eq!(inst.eval_g(y as u64), f_tilde_y ^ sigma);
                }
            }

            // Confirm Theorem 2.3 Linear-Derivative Chain fails completely (dim(V_2) = 0).
            if trial == 0 {
                let v2 = compute_linear_derivative_chain_v2(&inst.f_anf);
                assert!(
                    v2.is_empty(),
                    "Gold APN cubic M# should have dim(V_2) = 0, got {}",
                    v2.len()
                );
                assert!(linear_chain_dickson_arf_attack(&inst.f_anf, inst.eval_g(0)).is_err());

                // Confirm universal char-2 singularity: 0/40 invertible slices!
                let slices = build_cubic_tensor_slices(&inst.f_anf);
                for _ in 0..40 {
                    let r = rng.next_nonzero_mask(n);
                    let mr = combine_cubic_slice(&slices, r);
                    let rk = gf2_rank(&mr, n);
                    assert!(
                        rk <= n - 2,
                        "Theorem 2.4 violated: found slice of rank {} > {}",
                        rk,
                        n - 2
                    );
                    total_slices_checked += 1;
                }
            }

            // Run Corank2-KernelRankHarvest with strict 1-query counter on g!
            let queries = Cell::new(0usize);
            let t_atk = Instant::now();
            let res = corank2_kernel_rank_harvest_attack(
                &inst.f_anf,
                |y| {
                    queries.set(queries.get() + 1);
                    inst.eval_g(y)
                },
                &mut rng,
            )
            .expect("Corank2-KernelRankHarvest must break Gold-APN cubic M#");
            attack_time_total += t_atk.elapsed();

            assert_eq!(queries.get(), 1, "attack must use exactly 1 query to g");
            assert_eq!(res.invertible_slices_seen, 0);
            assert_eq!(res.k_basis.len(), m);
            assert_eq!(
                res.recovered_sigma, sigma,
                "sigma mismatch at n={}, trial={}",
                n, trial
            );
            total_broken += 1;
        }
    }

    println!(
        "[Thm 2.4] Corank2-KernelRankHarvest on Gold-APN cubic M# (n=10, 14): {}/{} (100%) broken in {:?} total (1 query g(y*), 0/{} invertible slices, dim(V_2)=0)",
        total_broken, total_broken, attack_time_total, total_slices_checked
    );
}

#[test]
fn test_dillon_ps_ap_n8_escapes_both_attacks() {
    let mut rng = SplitMix64::new(0x4242_1337_5678_abcd);

    // Test both canonical Dillon PS_ap and affine-scrambled + linearly-modulated Dillon PS_ap.
    for &(label, seed) in &[
        ("canonical", None),
        ("scrambled+modulated", Some(0x9999_1111_2222_3333u64)),
    ] {
        let f = build_dillon_ps_ap_n8(seed);
        assert_eq!(f.n, 8);
        assert_eq!(f.degree(), 4, "Dillon PS_ap ({}) must have deg = 4", label);
        assert!(f.is_bent(), "Dillon PS_ap ({}) must be bent", label);
        assert!(
            !is_in_completed_mm_exact(&f),
            "Dillon PS_ap ({}) must lie strictly outside M#",
            label
        );

        let v2 = compute_linear_derivative_chain_v2(&f);
        assert!(
            v2.is_empty(),
            "Dillon PS_ap ({}) must have dim(V_2) = 0, got {}",
            label,
            v2.len()
        );
        assert!(
            linear_chain_dickson_arf_attack(&f, 0).is_err(),
            "Theorem 2.3 attack must fail on Dillon PS_ap ({})",
            label
        );
        assert!(
            corank2_kernel_rank_harvest_attack(&f, |_| 0, &mut rng).is_err(),
            "Theorem 2.4 attack must fail on Dillon PS_ap ({})",
            label
        );

        let w0 = f.walsh_spectrum()[0];
        assert_eq!(w0.abs(), 16);
        println!(
            "[Escape Witness] Dillon PS_ap ({}) n=8: deg={}, monomials={}, bent=true, in_M#=false, dim(V_2)=0, W[0]={:+}",
            label,
            f.degree(),
            f.monomials.len(),
            w0
        );
    }
}
