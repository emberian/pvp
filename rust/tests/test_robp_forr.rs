use pvp_core_rs::robp_forr::{
    CubicPoly, HypergraphPoly, LightconeVerdict, Mono3, Robp, build_bent_matching_robp,
    build_bent_xor_and_robp, compile_cubic_to_ring_copy, cutwidth_robp_2forr_sum,
    exact_2forr_statevector_unnorm, exact_2forr_sum_fwht, exact_single_qubit_marginals, fwht_i128,
    lightcone_solve_2forr, min_robp_width, optimal_interleave_schedule, robp_km_forrelation_approx,
    robp_km_heavy_fourier, same_order_robp_2forr_amplitude_f64, same_order_robp_2forr_sum,
    same_order_robp_2forr_sum_matrix, sum_to_amplitude_f64, width2_vs_permuted_robp_amplitude_f64,
    width2_vs_permuted_robp_exact_sum,
};
use std::time::Instant;

struct Rng(u64);

impl Rng {
    fn next_u64(&mut self) -> u64 {
        let mut x = self.0;
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        self.0 = x;
        x
    }

    fn next_usize(&mut self, bound: usize) -> usize {
        (self.next_u64() as usize) % bound
    }

    fn random_perm(&mut self, n: usize) -> Vec<usize> {
        let mut p: Vec<usize> = (0..n).collect();
        for i in (1..n).rev() {
            let j = self.next_usize(i + 1);
            p.swap(i, j);
        }
        p
    }

    fn random_robp(&mut self, n: usize, width: usize, order: Vec<usize>) -> Robp {
        let start = self.next_usize(width);
        let mut trans = Vec::with_capacity(n);
        for _ in 0..n {
            let mut layer = Vec::with_capacity(width);
            for _ in 0..width {
                let t0 = self.next_usize(width);
                let t1 = self.next_usize(width);
                layer.push([t0, t1]);
            }
            trans.push(layer);
        }
        let mut accept = Vec::with_capacity(width);
        for _ in 0..width {
            accept.push((self.next_u64() & 1) == 1);
        }
        // Ensure non-trivial acceptance when width >= 2
        if width >= 2 && accept.iter().all(|&a| a == accept[0]) {
            accept[width - 1] = !accept[0];
        }
        Robp {
            n,
            width,
            order,
            start,
            trans,
            accept,
        }
    }
}

#[test]
fn test_same_order_transfer_matrix_and_vector_vs_fwht() {
    let mut rng = Rng(0x5EED_1001_CAFE_BABEu64);
    for &(n, wf, wg) in &[(4, 2, 2), (6, 3, 4), (8, 4, 4), (10, 6, 4), (12, 4, 4)] {
        for trial in 0..5 {
            let order = if trial == 0 {
                (0..n).collect()
            } else {
                rng.random_perm(n)
            };
            let f = rng.random_robp(n, wf, order.clone());
            let g = rng.random_robp(n, wg, order);
            let s_mat = same_order_robp_2forr_sum_matrix(&f, &g).unwrap();
            let s_vec = same_order_robp_2forr_sum(&f, &g).unwrap();
            let s_fwht = exact_2forr_sum_fwht(n, |x| f.eval_u64(x), |y| g.eval_u64(y));
            assert_eq!(s_mat, s_fwht, "matrix mismatch at n={n}, w=({wf},{wg})");
            assert_eq!(s_vec, s_fwht, "vector mismatch at n={n}, w=({wf},{wg})");
            let amp_exact = sum_to_amplitude_f64(n, s_fwht);
            let amp_norm = same_order_robp_2forr_amplitude_f64(&f, &g).unwrap();
            assert!(
                (amp_exact - amp_norm).abs() < 1e-12,
                "amp mismatch: {amp_exact} vs {amp_norm}"
            );
        }
    }

    // Real rejection paths: different orderings or different dimensions must error.
    let f4 = build_bent_matching_robp(2);
    let g4_perm = build_bent_matching_robp(2)
        .with_order(vec![1, 0, 2, 3])
        .unwrap();
    assert!(same_order_robp_2forr_sum(&f4, &g4_perm).is_err());
    assert!(same_order_robp_2forr_sum_matrix(&f4, &g4_perm).is_err());
    let g6 = build_bent_matching_robp(3);
    assert!(same_order_robp_2forr_sum(&f4, &g6).is_err());

    // Benchmark large N = 1000 width (4, 4) same-order collapse.
    let f_big = build_bent_matching_robp(500);
    let g_big = build_bent_matching_robp(500);
    let t0 = Instant::now();
    let amp_big = same_order_robp_2forr_amplitude_f64(&f_big, &g_big).unwrap();
    let dt = t0.elapsed();
    assert!((amp_big - 1.0).abs() < 1e-10, "expected 1.0, got {amp_big}");
    println!(
        "[BENCH same-order] N=1000 w=(4,4) bent-vs-bent: Phi={:.12} in {:.3} ms",
        amp_big,
        dt.as_secs_f64() * 1e3
    );
}

#[test]
fn test_bounded_cutwidth_dp_vs_fwht_and_sweep() {
    let mut rng = Rng(0x5EED_2002_DEAD_BEEFu64);
    for n in [6usize, 8, 10, 12] {
        // Test identity, local-swap, reverse, and random permutations.
        let perms = vec![
            (0..n).collect::<Vec<_>>(),
            (0..n).rev().collect::<Vec<_>>(),
            rng.random_perm(n),
            rng.random_perm(n),
        ];
        for perm in perms {
            let f = rng.random_robp(n, 4, (0..n).collect());
            let g = rng.random_robp(n, 4, perm);
            let (s_dp, cw) = cutwidth_robp_2forr_sum(&f, &g, n).unwrap();
            let s_fwht = exact_2forr_sum_fwht(n, |x| f.eval_u64(x), |y| g.eval_u64(y));
            assert_eq!(s_dp, s_fwht, "cutwidth DP mismatch at n={n}, cw={cw}");
            // Real rejection path when `max_cutwidth < cw`.
            if cw > 0 {
                assert!(cutwidth_robp_2forr_sum(&f, &g, cw - 1).is_err());
            }
        }
    }

    // Controlled cutwidth sweep on N = 24 width (4, 4) using block-reversed permutations of block size B.
    println!("[BENCH cutwidth DP] N=24 w=(4,4) block-reversal sweep:");
    let n = 24usize;
    let f = rng.random_robp(n, 4, (0..n).collect());
    for block in [1usize, 2, 4, 6, 8, 12] {
        let mut order_g = Vec::with_capacity(n);
        for base in (0..n).step_by(block) {
            for k in (base..(base + block).min(n)).rev() {
                order_g.push(k);
            }
        }
        let g = rng.random_robp(n, 4, order_g);
        let t0 = Instant::now();
        let (sum, cw) = cutwidth_robp_2forr_sum(&f, &g, 14).unwrap();
        let dt = t0.elapsed();
        println!(
            "  block={:2} -> optimal cutwidth k={:2}, S={} (Phi={:+.6}) in {:.3} ms",
            block,
            cw,
            sum,
            sum_to_amplitude_f64(n, sum),
            dt.as_secs_f64() * 1e3
        );
    }
}

#[test]
fn test_width2_permuted_exact_rank1_and_km_heavy_fourier() {
    let mut rng = Rng(0x5EED_3003_1234_5678u64);
    for n in [4usize, 6, 8, 10, 12] {
        for _ in 0..8 {
            let ord_p = rng.random_perm(n);
            let ord_q = rng.random_perm(n);
            let p = rng.random_robp(n, 2, ord_p);
            let q = rng.random_robp(n, 4, ord_q);

            let s_exact = width2_vs_permuted_robp_exact_sum(&p, &q).unwrap();
            let s_fwht = exact_2forr_sum_fwht(n, |x| p.eval_u64(x), |y| q.eval_u64(y));
            assert_eq!(s_exact, s_fwht, "width-2 rank-1 mismatch at n={n}");

            let amp_rank1 = width2_vs_permuted_robp_amplitude_f64(&p, &q).unwrap();
            let amp_fwht = sum_to_amplitude_f64(n, s_fwht);
            assert!((amp_rank1 - amp_fwht).abs() < 1e-11);

            // Verify Fourier L1 bound <= n + 1 and |Phi| <= (n + 1) / 2^{n/2}.
            let size = 1usize << n;
            let mut walsh = vec![0i128; size];
            for x in 0..size {
                walsh[x] = if p.eval_u64(x as u64) { -1 } else { 1 };
            }
            fwht_i128(&mut walsh);
            let l1_scaled: i128 = walsh.iter().map(|v| v.abs()).sum();
            let l1_bound = ((n + 1) as i128) * (1i128 << n);
            assert!(
                l1_scaled <= l1_bound,
                "width-2 L1 violation: {l1_scaled} > {l1_bound}"
            );
            let phi_bound = ((n + 1) as f64) / 2.0_f64.powf(0.5 * (n as f64));
            assert!(amp_fwht.abs() <= phi_bound + 1e-12);

            // Verify deterministic KM heavy-Fourier extractor matches exact FWHT heavy set!
            let tau = 0.125;
            let (heavy, _max_f) = robp_km_heavy_fourier(&p, tau).unwrap();
            let mut expected_cnt = 0usize;
            for (mask, &w_val) in walsh.iter().enumerate() {
                let coeff = (w_val as f64) / (size as f64);
                if coeff.abs() >= tau * (1.0 - 1e-12) {
                    expected_cnt += 1;
                    let found = heavy.iter().find(|h| {
                        (0..n).all(|v| h.alpha[v] == (((mask >> v) & 1) == 1))
                    });
                    let h = found.expect("KM missed a tau-heavy Fourier coefficient!");
                    assert!(
                        (h.coeff - coeff).abs() < 1e-11,
                        "KM coeff mismatch: {} vs {}",
                        h.coeff,
                        coeff
                    );
                }
            }
            assert_eq!(heavy.len(), expected_cnt, "KM heavy set size mismatch");

            let (phi_km, err_bound, _hcnt, _mf) = robp_km_forrelation_approx(&p, &q, tau).unwrap();
            assert!(
                (phi_km - amp_fwht).abs() <= err_bound + 1e-11,
                "KM error {} exceeded Parseval bound {}",
                (phi_km - amp_fwht).abs(),
                err_bound
            );
        }
    }

    // Real rejection paths.
    let w4 = build_bent_matching_robp(2);
    assert!(width2_vs_permuted_robp_exact_sum(&w4, &w4).is_err());
    assert!(robp_km_heavy_fourier(&w4, 0.0).is_err());
    assert!(robp_km_heavy_fourier(&w4, 1.5).is_err());

    // Benchmark large N = 128 width-2 vs random permuted width-4 ROBP on a non-collapsing
    // alternating XOR/AND width-2 chain (high Fourier L1 norm, no constant-state collapse!).
    let n_big = 128usize;
    let ord_p_big = rng.random_perm(n_big);
    let ord_q_big = rng.random_perm(n_big);
    let mut p_trans = Vec::with_capacity(n_big);
    for layer in 0..n_big {
        if layer % 4 == 0 {
            // Reset to 0 on bit 0, keep state on bit 1 (AND-like mixing)
            p_trans.push(vec![[0, 0], [0, 1]]);
        } else {
            // XOR layer: keep on bit 0, flip on bit 1
            p_trans.push(vec![[0, 1], [1, 0]]);
        }
    }
    let p_big = Robp {
        n: n_big,
        width: 2,
        order: ord_p_big,
        start: 1,
        trans: p_trans,
        accept: vec![false, true],
    };
    let q_big = rng.random_robp(n_big, 4, ord_q_big);
    let t0 = Instant::now();
    let amp_big = width2_vs_permuted_robp_amplitude_f64(&p_big, &q_big).unwrap();
    let dt_rank1 = t0.elapsed();
    let t1 = Instant::now();
    let (phi_km, err_km, hcnt, max_f) = robp_km_forrelation_approx(&p_big, &q_big, 1e-2).unwrap();
    let dt_km = t1.elapsed();
    assert!((phi_km - amp_big).abs() <= err_km + 1e-12);
    println!(
        "[BENCH width-2 permuted] N=128 w=(2,4) random pi (non-collapsing chain): exact rank-1 Phi={:+.3e} ({:.3} ms), KM(tau=1e-2) heavy={} max_frontier={} Phi_KM={:+.3e} err_bound={:.3e} ({:.3} ms)",
        amp_big,
        dt_rank1.as_secs_f64() * 1e3,
        hcnt,
        max_f,
        phi_km,
        err_km,
        dt_km.as_secs_f64() * 1e3
    );
}

#[test]
fn test_myhill_nerode_minimal_widths() {
    // p ^ (a & b & c) on 4 bits: width = 4
    let w_cub_par = min_robp_width(4, |x| {
        let p = (x & 1) != 0;
        let a = ((x >> 1) & 1) != 0;
        let b = ((x >> 2) & 1) != 0;
        let c = ((x >> 3) & 1) != 0;
        p ^ (a && b && c)
    });
    assert_eq!(w_cub_par, 4);

    // p ^ (u & (t ^ s)) on 4 bits: width = 4
    let w_hub_par = min_robp_width(4, |x| {
        let p = (x & 1) != 0;
        let u = ((x >> 1) & 1) != 0;
        let t = ((x >> 2) & 1) != 0;
        let s = ((x >> 3) & 1) != 0;
        p ^ (u && (t ^ s))
    });
    assert_eq!(w_hub_par, 4);

    // (y0 & y1) ^ (y2 & y3) on 4 bits: width = 4
    let w_bent2 = min_robp_width(4, |x| {
        let y0 = (x & 1) != 0;
        let y1 = ((x >> 1) & 1) != 0;
        let y2 = ((x >> 2) & 1) != 0;
        let y3 = ((x >> 3) & 1) != 0;
        (y0 && y1) ^ (y2 && y3)
    });
    assert_eq!(w_bent2, 4);

    // Standalone a & b & c -> width 2; standalone u & (t ^ s) -> width 3
    let w_cub_alone = min_robp_width(3, |x| (x & 7) == 7);
    assert_eq!(w_cub_alone, 2);
    let w_hub_alone = min_robp_width(3, |x| {
        let u = (x & 1) != 0;
        let t = ((x >> 1) & 1) != 0;
        let s = ((x >> 2) & 1) != 0;
        u && (t ^ s)
    });
    assert_eq!(w_hub_alone, 3);

    // Non-local escape b_m ^ AND_{2m}: uniform pair-periodic 6-state ROBP, with exact non-uniform
    // Myhill-Nerode widths 3 (m=2), 4 (m=3), and 5 for all m >= 4!
    let w_esc2 = min_robp_width(4, |x| build_bent_xor_and_robp(2).eval_u64(x));
    let w_esc3 = min_robp_width(6, |x| build_bent_xor_and_robp(3).eval_u64(x));
    let w_esc4 = min_robp_width(8, |x| build_bent_xor_and_robp(4).eval_u64(x));
    let w_esc5 = min_robp_width(10, |x| build_bent_xor_and_robp(5).eval_u64(x));
    assert_eq!(w_esc2, 3);
    assert_eq!(w_esc3, 4);
    assert_eq!(w_esc4, 5);
    assert_eq!(w_esc5, 5);
    println!(
        "[MYHILL-NERODE] verified exact widths: p^abc={}, p^u(t^s)={}, bent2={}, abc={}, u(t^s)={}, b_m^AND (m=2,3,4,5) = ({},{},{},{}) [uniform width=6]",
        w_cub_par, w_hub_par, w_bent2, w_cub_alone, w_hub_alone, w_esc2, w_esc3, w_esc4, w_esc5
    );
}

#[test]
fn test_ring_copy_width4_cubic_compiler_exact() {
    let cases: Vec<(&str, CubicPoly)> = vec![
        (
            "single_cubic_z0z1z2",
            CubicPoly {
                num_vars: 3,
                monos: vec![Mono3::Cub(0, 1, 2)],
            },
        ),
        (
            "balanced_linear_z0",
            CubicPoly {
                num_vars: 1,
                monos: vec![Mono3::Lin(0)],
            },
        ),
        (
            "unused_var_padded",
            CubicPoly {
                num_vars: 3,
                monos: vec![Mono3::Quad(0, 2)],
            },
        ),
        (
            "quad_plus_lin",
            CubicPoly {
                num_vars: 3,
                monos: vec![Mono3::Quad(0, 1), Mono3::Quad(1, 2), Mono3::Lin(0)],
            },
        ),
        (
            "cubic_plus_quad_N20",
            CubicPoly {
                num_vars: 3,
                monos: vec![Mono3::Cub(0, 1, 2), Mono3::Quad(0, 2)],
            },
        ),
        (
            "bent_quad_2pairs",
            CubicPoly {
                num_vars: 4,
                monos: vec![Mono3::Quad(0, 1), Mono3::Quad(2, 3)],
            },
        ),
    ];

    println!("[RING-COPY COMPILER] Exact width-4 Theorem 3.2 verification:");
    for (name, poly) in &cases {
        let inst = compile_cubic_to_ring_copy(poly).unwrap();
        assert_eq!(inst.f_row.width, 4);
        assert_eq!(inst.g_col.width, 4);
        assert_eq!(inst.n_wires, 4 * inst.d_tot);

        let exp_sum = poly.exp_sum();
        let expected = (1i128 << inst.n_wires) * exp_sum;

        let t0 = Instant::now();
        let s_fwht = exact_2forr_sum_fwht(
            inst.n_wires,
            |x| inst.f_row.eval_u64(x),
            |y| inst.g_col.eval_u64(y),
        );
        let dt_fwht = t0.elapsed();
        assert_eq!(
            s_fwht, expected,
            "Ring-Copy FWHT mismatch on {name}: got {s_fwht}, expected {expected}"
        );

        let (s_dp, cw) = cutwidth_robp_2forr_sum(&inst.f_row, &inst.g_col, 20).unwrap();
        assert_eq!(s_dp, expected, "Ring-Copy cutwidth DP mismatch on {name}");
        println!(
            "  {:<22} v={} D={} N={:2} cw={:2} sum_P={:+3} S={:+10} (FWHT {:.3} ms) [OK]",
            name,
            inst.num_vars,
            inst.d_tot,
            inst.n_wires,
            cw,
            exp_sum,
            s_fwht,
            dt_fwht.as_secs_f64() * 1e3
        );
    }

    // Measure Ring-Copy optimal cutwidth scaling on denser 3-regular cubic hypergraphs (v = 6..12).
    let mut rng = Rng(0x5EED_4004_9999_8888u64);
    println!("[RING-COPY CUTWIDTH SCALING] Random cubic instances:");
    for v in [6usize, 8, 10, 12] {
        let mut monos = Vec::new();
        for _ in 0..v {
            let a = rng.next_usize(v);
            let mut b = rng.next_usize(v);
            while b == a {
                b = rng.next_usize(v);
            }
            let mut c = rng.next_usize(v);
            while c == a || c == b {
                c = rng.next_usize(v);
            }
            monos.push(Mono3::Cub(a, b, c));
        }
        let poly = CubicPoly { num_vars: v, monos };
        let inst = compile_cubic_to_ring_copy(&poly).unwrap();
        let (cw, _) = optimal_interleave_schedule(&inst.f_row.order, &inst.g_col.order).unwrap();
        println!(
            "  v={:2} monos={:2} D={:2} N={:3} -> optimal cutwidth k={:2} (k/N = {:.3})",
            v,
            poly.monos.len(),
            inst.d_tot,
            inst.n_wires,
            cw,
            (cw as f64) / (inst.n_wires as f64)
        );
    }
}

fn bent_matching_hypergraph(m: usize, const_bit: bool) -> HypergraphPoly {
    let mut edges = Vec::with_capacity(m);
    for j in 0..m {
        edges.push(vec![2 * j, 2 * j + 1]);
    }
    HypergraphPoly::new(2 * m, const_bit, edges).unwrap()
}

#[test]
fn test_fghz_lightcone_quantization_and_sign_recovery() {
    // 1. Exact cross-check on small n = 8..12 against full exact_2forr_sum_fwht!
    // Case A: Exact |Phi| = 1 (S_imp = empty), all 4 constant-bit sign combos!
    for &cf in &[false, true] {
        for &cg in &[false, true] {
            let f = bent_matching_hypergraph(4, cf);
            let g = bent_matching_hypergraph(4, cg);
            let exact = sum_to_amplitude_f64(
                8,
                exact_2forr_sum_fwht(8, |x| f.eval_u64(x), |y| g.eval_u64(y)),
            );
            let verdict = lightcone_solve_2forr(&f, &g, 0.25, 16).unwrap();
            match verdict {
                LightconeVerdict::ExactCollapse {
                    exact_abs_phi,
                    exact_signed_phi,
                    imperfect_qubits,
                    ..
                } => {
                    assert!(imperfect_qubits.is_empty());
                    assert!((exact_abs_phi - exact.abs()).abs() < 1e-12);
                    let signed = exact_signed_phi.expect("sign must be recovered");
                    assert!(
                        (signed - exact).abs() < 1e-12,
                        "sign mismatch for (cf={cf}, cg={cg}): {signed} vs {exact}"
                    );
                }
                other => panic!("expected ExactCollapse, got {:?}", other),
            }
        }
    }

    // Case B: Localized cubic perturbation inside bent matching (n = 12) with both signs!
    for &(cf, cg) in &[(false, false), (true, false), (false, true), (true, true)] {
        let mut f = bent_matching_hypergraph(6, cf);
        f.edges.push(vec![0, 1, 2]);
        f.edges.push(vec![2, 3]);
        let g = bent_matching_hypergraph(6, cg);
        let exact = sum_to_amplitude_f64(
            12,
            exact_2forr_sum_fwht(12, |x| f.eval_u64(x), |y| g.eval_u64(y)),
        );
        let verdict = lightcone_solve_2forr(&f, &g, 0.25, 16).unwrap();
        match verdict {
            LightconeVerdict::ExactCollapse {
                exact_abs_phi,
                exact_signed_phi,
                imperfect_qubits,
                joint_lightcone_size,
                ..
            } => {
                assert!(!imperfect_qubits.is_empty());
                assert!(joint_lightcone_size <= 6);
                assert!((exact_abs_phi - exact.abs()).abs() < 1e-12);
                let signed = exact_signed_phi.expect("sign must be recovered");
                assert!(
                    (signed - exact).abs() < 1e-11,
                    "perturbed bent sign mismatch: {signed} vs {exact}"
                );
            }
            other => panic!("expected ExactCollapse, got {:?}", other),
        }
    }

    // Case C: Many disjoint perturbations across n = 12 -> triggers EarlyReject!
    {
        let mut f = bent_matching_hypergraph(6, false);
        // Flip 6 disjoint pairs (removing their quadratic matching edges or adding linear shifts)
        for j in 0..6 {
            f.edges.push(vec![2 * j]);
        }
        let g = bent_matching_hypergraph(6, false);
        let exact = sum_to_amplitude_f64(
            12,
            exact_2forr_sum_fwht(12, |x| f.eval_u64(x), |y| g.eval_u64(y)),
        );
        //Wait: linear term `x_{2j}` on bent matching shifts the peak away from 0^n (`Phi = 0`)!
        let verdict = lightcone_solve_2forr(&f, &g, 0.25, 16).unwrap();
        match verdict {
            LightconeVerdict::EarlyReject {
                upper_bound_abs_phi,
                indep_set,
                ..
            } => {
                assert!(exact.abs() <= upper_bound_abs_phi + 1e-12);
                assert!(upper_bound_abs_phi < 0.25);
                assert!(!indep_set.is_empty());
            }
            other => panic!("expected EarlyReject, got {:?}", other),
        }
    }

    // 2. Large-scale n = 1000 benchmarks (completely intractable for 2^{1000} statevector!)
    println!("[BENCH FGHZ lightcone collapse] N=1000 bounded-degree 2-Forrelation:");
    {
        // Local cubic defect (0,1,2) + (2,3,4) on 1000-qubit bent matching (const_bit = true -> negative Phi!)
        let mut f = bent_matching_hypergraph(500, true);
        f.edges.push(vec![0, 1, 2]);
        let g = bent_matching_hypergraph(500, false);
        let t0 = Instant::now();
        let verdict = lightcone_solve_2forr(&f, &g, 0.25, 16).unwrap();
        let dt = t0.elapsed();
        match verdict {
            LightconeVerdict::ExactCollapse {
                exact_abs_phi,
                exact_signed_phi,
                imperfect_qubits,
                joint_lightcone_size,
                max_single_lightcone,
            } => {
                // Exact analytical value for 1 cubic term x0 x1 x2 on bent matching:
                //   For z=0..15 on first 4 wires: Phi = -3/4 = -0.75 (check via 4-qubit exact oracle!).
                let mut f4 = bent_matching_hypergraph(2, true);
                f4.edges.push(vec![0, 1, 2]);
                let g4 = bent_matching_hypergraph(2, false);
                let ref4 = sum_to_amplitude_f64(
                    4,
                    exact_2forr_sum_fwht(4, |x| f4.eval_u64(x), |y| g4.eval_u64(y)),
                );
                let signed = exact_signed_phi.unwrap();
                assert!((signed - ref4).abs() < 1e-12);
                println!(
                    "  N=1000 local cubic defect: ExactCollapse |S_imp|={} |L(S_imp)|={} max|L(i)|={} |Phi|={:.6} signed_Phi={:+.6} (ref={:+.6}) in {:.3} ms",
                    imperfect_qubits.len(),
                    joint_lightcone_size,
                    max_single_lightcone,
                    exact_abs_phi,
                    signed,
                    ref4,
                    dt.as_secs_f64() * 1e3
                );
            }
            other => panic!("expected ExactCollapse at N=1000, got {:?}", other),
        }
    }
    {
        // Scattered 80 disjoint cubic defects across 1000-qubit bent matching:
        // each defect has single-qubit marginal p_i(0) = 7/8, so (7/8)^80 = 2.25e-5 < (0.01)^2!
        let mut f = bent_matching_hypergraph(500, false);
        for k in 0..80 {
            let base = 4 * k;
            f.edges.push(vec![base, base + 1, base + 2]);
        }
        let g = bent_matching_hypergraph(500, false);
        let t0 = Instant::now();
        let verdict = lightcone_solve_2forr(&f, &g, 0.01, 16).unwrap();
        let dt = t0.elapsed();
        match verdict {
            LightconeVerdict::EarlyReject {
                upper_bound_abs_phi,
                imperfect_qubits,
                indep_set,
                max_single_lightcone,
            } => {
                assert!(upper_bound_abs_phi < 0.01);
                println!(
                    "  N=1000 80 scattered cubic defects: EarlyReject |S_imp|={} |I_indep|={} max|L(i)|={} |Phi|<={:.6e} in {:.3} ms",
                    imperfect_qubits.len(),
                    indep_set.len(),
                    max_single_lightcone,
                    upper_bound_abs_phi,
                    dt.as_secs_f64() * 1e3
                );
            }
            other => panic!("expected EarlyReject at N=1000, got {:?}", other),
        }
    }

    // Real rejection path: unbounded lightcone (> max_lightcone) returns Err.
    let mut edges_dense = Vec::new();
    edges_dense.push((0..12).collect::<Vec<_>>());
    let f_dense = HypergraphPoly::new(12, false, edges_dense).unwrap();
    let g_dense = bent_matching_hypergraph(6, false);
    assert!(lightcone_solve_2forr(&f_dense, &g_dense, 0.5, 6).is_err());
}

#[test]
fn test_nonlocal_width6_escape_witness() {
    println!("[NON-LOCAL WIDTH-6 ESCAPE] f_m = b_m ^ AND_{{2m}} (width 6) vs g_m = b_m (width 4):");
    for m in 1..=7usize {
        let n = 2 * m;
        let f_robp = build_bent_xor_and_robp(m);
        let g_robp = build_bent_matching_robp(m);
        f_robp.validate().unwrap();
        g_robp.validate().unwrap();
        assert_eq!(f_robp.width, 6);
        assert_eq!(g_robp.width, 4);

        // Exhaustively verify f_robp == bentMatching ^ AND_{2m}.
        let all_ones_mask = (1u64 << n) - 1;
        for x in 0..(1u64 << n) {
            let expected = g_robp.eval_u64(x) ^ (x == all_ones_mask);
            assert_eq!(f_robp.eval_u64(x), expected);
        }

        let s_same = same_order_robp_2forr_sum(&f_robp, &g_robp).unwrap();
        let expected_sum = (1i128 << (3 * m)) - (1i128 << (m + 1));
        assert_eq!(s_same, expected_sum);

        let psi = exact_2forr_statevector_unnorm(n, |x| f_robp.eval_u64(x), |y| g_robp.eval_u64(y));
        assert_eq!(psi[0], expected_sum);

        let marginals = exact_single_qubit_marginals(n, &psi);
        let full_denom = 1u128 << (3 * n);
        let expected_defect_num = 1u128 << (4 * m + 1); // 2^{4m+1} / 2^{6m} = 2^{-(2m - 1)}
        for (i, &(m0, p0)) in marginals.iter().enumerate() {
            assert_eq!(
                full_denom - m0,
                expected_defect_num,
                "marginal defect numerator mismatch at m={m}, qubit={i}"
            );
            let expected_defect = 2.0_f64.powi(-((2 * m - 1) as i32));
            assert!(((1.0 - p0) - expected_defect).abs() < 1e-14);
        }
        println!(
            "  m={} (n={:2}): S={} Phi={:.12} (1 - 2^-{}), ALL {} qubits have 1-p_i(0) = 2^-{} = {:.6e}",
            m,
            n,
            s_same,
            sum_to_amplitude_f64(n, s_same),
            2 * m - 1,
            n,
            2 * m - 1,
            2.0_f64.powi(-((2 * m - 1) as i32))
        );
    }

    // Large-N width-6 same-order verification at m = 200 (n = 400).
    let f400 = build_bent_xor_and_robp(200);
    let g400 = build_bent_matching_robp(200);
    let t0 = Instant::now();
    let amp400 = same_order_robp_2forr_amplitude_f64(&f400, &g400).unwrap();
    let dt = t0.elapsed();
    assert!((amp400 - 1.0).abs() < 1e-12);
    println!(
        "  m=200 (n=400): same-order transfer Phi={:.15} in {:.3} ms",
        amp400,
        dt.as_secs_f64() * 1e3
    );
}
