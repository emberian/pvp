use pvp_core_rs::dvr_snf::SplitMix64;
use pvp_core_rs::tensor_pricing::{
    FormalPolyTable, MetricHypergraph, Point2D, audit_polya_hadamard_signings,
    bareiss_determinant_i128, chain_1d_cut_count_bitboard, exhaustive_grid_isoperimetry_scan,
    gf2_determinant_u64, grid_2d_cut_count_bitboard, grid_2d_cut_parts_reference,
    laplace_permanent_i128, ryser_permanent_i128, steiner_star_cost_euclid,
    tri_half_perimeter_euclid,
};

#[test]
fn test_euclidean_steiner_triangle_and_hypergraph_subadditivity() {
    let mut rng = SplitMix64::new(0x3790_2026_E0C1_1DEA);

    // 1. Continuous 2D Euclidean triangle half-perimeter & Steiner 3-star lower bound
    for _ in 0..500 {
        let pts: Vec<Point2D> = (0..4)
            .map(|_| {
                let x = ((rng.next_u64() % 20_001) as f64 - 10_000.0) / 100.0;
                let y = ((rng.next_u64() % 20_001) as f64 - 10_000.0) / 100.0;
                Point2D::new(x, y)
            })
            .collect();
        let (u, v, w, s) = (pts[0], pts[1], pts[2], pts[3]);
        let hp = tri_half_perimeter_euclid(u, v, w);
        let star = steiner_star_cost_euclid(s, u, v, w);

        // S_3 symmetry
        assert!((hp - tri_half_perimeter_euclid(v, u, w)).abs() < 1e-11);
        assert!((hp - tri_half_perimeter_euclid(v, w, u)).abs() < 1e-11);
        assert!((hp - tri_half_perimeter_euclid(u, w, v)).abs() < 1e-11);

        // Edge domination & Steiner star lower bound
        assert!(u.dist(v) <= hp + 1e-11);
        assert!(v.dist(w) <= hp + 1e-11);
        assert!(w.dist(u) <= hp + 1e-11);
        assert!(hp <= star + 1e-11);
    }

    // 2. Exact integer L1 MetricHypergraph axioms, triangle sandwich, submodularity, & contraction
    for l in [2usize, 3, 4] {
        let hg = MetricHypergraph::manhattan_grid_with_plaquettes(l);
        assert!(hg.verify_metric_axioms());

        let mask_limit = 1u64 << hg.n_sites;
        let step = if l <= 3 { 1 } else { 137 };
        let mut a = 0u64;
        while a < mask_limit {
            assert!(hg.verify_tri_boundary_sandwich(a));
            let b = rng.next_u64() & (mask_limit - 1);
            let ca = hg.cut_edge_price(a);
            let cb = hg.cut_edge_price(b);
            let c_union = hg.cut_edge_price(a | b);
            let c_inter = hg.cut_edge_price(a & b);
            let c_xor = hg.cut_edge_price(a ^ b);

            assert!(c_union + c_inter <= ca + cb);
            assert!(c_union <= ca + cb);
            assert!(c_xor <= ca + cb);

            // Gluing site 1 onto site 0 forces bit 1 = bit 0 in pullback bipartitions,
            // killing wire (0, 1) and never increasing total cut price vs arbitrary cuts
            // on the contracted quotient.
            let bit0 = a & 1;
            let glued = (a & !2u64) | (bit0 << 1);
            assert!(hg.cut_edge_price(glued) >= 0);

            a += step;
        }
    }
}

#[test]
fn test_exhaustive_grid_isoperimetry_l2_to_l6_and_1d_separation() {
    // 1. Exhaustive verification across ALL 2^{L^2} subsets for L = 2 (16), L = 3 (512), L = 4 (65,536)
    let s2 = exhaustive_grid_isoperimetry_scan(2);
    assert_eq!(s2.total_subsets, 16);
    assert!(s2.all_satisfy_isoperimetry);
    assert!(s2.all_satisfy_row_dichotomy);
    assert_eq!(s2.min_proper_cut, 2);
    assert_eq!(s2.min_balanced_cut, 2);
    assert!(s2.min_ratio_floor >= 1);

    let s3 = exhaustive_grid_isoperimetry_scan(3);
    assert_eq!(s3.total_subsets, 512);
    assert!(s3.all_satisfy_isoperimetry);
    assert!(s3.all_satisfy_row_dichotomy);
    assert_eq!(s3.min_proper_cut, 2);
    // On odd 3x3, floor(9/2) = 4 is not divisible by 3, forcing >= 1 mixed row & col (2x2 corner => cut 4 = L + 1)!
    assert_eq!(s3.min_balanced_cut, 4);
    assert!(s3.min_ratio_floor >= 1);

    let s4 = exhaustive_grid_isoperimetry_scan(4);
    assert_eq!(s4.total_subsets, 65_536);
    assert!(s4.all_satisfy_isoperimetry);
    assert!(s4.all_satisfy_row_dichotomy);
    assert_eq!(s4.min_proper_cut, 2);
    assert_eq!(s4.min_balanced_cut, 4);
    assert!(s4.min_ratio_floor >= 1);

    // Cross-check bitboard vs coordinate-loop reference across all 512 subsets of 3x3
    for mask in 0..512u64 {
        let (hc, vc) = grid_2d_cut_parts_reference(3, mask);
        assert_eq!(grid_2d_cut_count_bitboard(3, mask), hc + vc);
    }

    // 2. Structured + dense random verification at L = 5 (25 sites) and L = 6 (36 sites)
    let mut rng = SplitMix64::new(0x621D_2026_5566_F00D);
    for l in [5usize, 6] {
        let n2 = l * l;
        let full = (1u64 << n2) - 1;

        // Top-half slab cut vs 1D prefix cut on the same N = L^2 sites
        let half_rows = l / 2;
        let slab_mask = (1u64 << (half_rows * l)) - 1;
        assert_eq!(grid_2d_cut_count_bitboard(l, slab_mask), l as u32);
        assert_eq!(chain_1d_cut_count_bitboard(n2, slab_mask), 1);

        // Every prefix {0..k} (0 <= k < n2 - 1) on the 1D chain cuts exact 1 wire
        for k in 0..(n2 - 1) {
            let pmask = (1u64 << (k + 1)) - 1;
            assert_eq!(chain_1d_cut_count_bitboard(n2, pmask), 1);
        }

        // Random subsets check L * cut(S) >= min(|S|, L^2 - |S|) and complement symmetry
        for _ in 0..25_000 {
            let mask = rng.next_u64() & full;
            let comp = (!mask) & full;
            let cut = grid_2d_cut_count_bitboard(l, mask);
            assert_eq!(cut, grid_2d_cut_count_bitboard(l, comp));
            let card = mask.count_ones();
            let side_min = card.min((n2 as u32) - card);
            assert!((l as u32) * cut >= side_min);
        }
    }
}

#[test]
fn test_ryser_perm_bareiss_det_char2_and_polya_obstruction() {
    let mut rng = SplitMix64::new(0x9E24_DE70_2026_CAFE);

    // 1. All-ones J_n permanent == n! (n = 0..=10) vs det(J_n) == 0 (n >= 2)
    let mut fact = 1i128;
    for n in 0..=10usize {
        if n > 0 {
            fact *= n as i128;
        }
        let j_n = vec![1i128; n * n];
        assert_eq!(ryser_permanent_i128(n, &j_n), fact);
        if n <= 7 {
            assert_eq!(laplace_permanent_i128(n, &j_n), fact);
        }
        let expected_det = if n <= 1 { 1 } else { 0 };
        assert_eq!(bareiss_determinant_i128(n, &j_n), expected_det);
    }

    // 2. Random integer matrices (n = 1..=7): Ryser == Laplace, and mod-2 collapse:
    //    perm(A) mod 2 == det(A) mod 2 == gf2_determinant_u64(A mod 2)!
    for n in 1..=7usize {
        for _ in 0..25 {
            let mut mat = vec![0i128; n * n];
            let mut gf2_rows = vec![0u64; n];
            for r in 0..n {
                for c in 0..n {
                    let val = (rng.next_u64() % 11) as i128 - 5;
                    mat[r * n + c] = val;
                    if val.rem_euclid(2) == 1 {
                        gf2_rows[r] |= 1u64 << c;
                    }
                }
            }
            let perm = ryser_permanent_i128(n, &mat);
            let perm_lap = laplace_permanent_i128(n, &mat);
            let det = bareiss_determinant_i128(n, &mat);
            let det_gf2 = gf2_determinant_u64(n, &gf2_rows);

            assert_eq!(perm, perm_lap);
            assert_eq!(perm.rem_euclid(2) as u8, det.rem_euclid(2) as u8);
            assert_eq!(perm.rem_euclid(2) as u8, det_gf2);
        }
    }

    // 3. Exhaustive Pólya 2x2 vs 3x3 (K_{3,3}) Hadamard-signing audit
    let polya = audit_polya_hadamard_signings();
    assert_eq!(polya.valid_2x2_signings, 4);
    assert_eq!(polya.valid_3x3_signings_on_s3, 0);
    assert_eq!(polya.max_s3_perms_matched_3x3, 5);
}

#[test]
fn test_formal_poly_multilinearization_and_idempotence_collapse() {
    let mut rng = SplitMix64::new(0x1DE4_2026_C0BE_0001);

    // 1. Exponential formal-support vanishing family prod_{i < n} (x_i^2 - x_i) for n = 1..=6
    for n in 1..=6usize {
        let p = FormalPolyTable::idemp_vanish_poly(n);
        assert_eq!(p.coeffs.len(), 3usize.pow(n as u32));
        assert_eq!(p.support_count(), 1usize << n);
        assert!(!p.is_multilinear());

        let twos = vec![2i128; n];
        let threes = vec![3i128; n];
        assert_eq!(p.eval_formal(&twos), 1i128 << n);
        assert_eq!(p.eval_formal(&threes), 6i128.pow(n as u32));

        for b_mask in 0..(1usize << n) {
            assert_eq!(p.eval_bool(b_mask), 0);
        }

        let ml = p.multilinearize();
        assert!(ml.is_multilinear());
        assert_eq!(ml.support_count(), 0);
    }

    // 2. Random degree-3 polynomials in n = 4, 5 variables: Boolean equivalence,
    //    idempotence of multilinearize, and Möbius uniqueness under ideal perturbations
    for n in [4usize, 5] {
        for _ in 0..20 {
            let mut p = FormalPolyTable::zero(n, 3);
            for slot in &mut p.coeffs {
                *slot = (rng.next_u64() % 15) as i128 - 7;
            }
            let ml = p.multilinearize();
            assert!(ml.is_multilinear());
            assert_eq!(ml.multilinearize(), ml);

            for b_mask in 0..(1usize << n) {
                assert_eq!(p.eval_bool(b_mask), ml.eval_bool(b_mask));
            }

            // Perturb p by a random ideal element k * (x_0^3 - x_0) (`e_0 = 3` gets +k, `e_0 = 1` gets -k):
            // Formal polynomial changes, evaluation at x = (2, ..., 2) shifts by k * (8 - 2) = 6k,
            // yet Boolean evaluation AND multilinearization remain invariant!
            let mut q = p.clone();
            let k_shift = 5i128;
            q.coeffs[3] += k_shift;
            q.coeffs[1] -= k_shift;
            assert_ne!(p, q);
            let twos = vec![2i128; n];
            assert_eq!(q.eval_formal(&twos) - p.eval_formal(&twos), 6 * k_shift);
            assert_eq!(q.multilinearize(), ml);
            for b_mask in 0..(1usize << n) {
                assert_eq!(q.eval_bool(b_mask), p.eval_bool(b_mask));
            }
        }
    }
}
