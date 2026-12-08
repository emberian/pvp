//! Narrow verification suite for `pvp_core_rs::homological_peierls`:
//! - CSS orthogonality `H_X H_Z^T = 0 (mod 2)` across `(2,1), (3,1), (3,2), (4,2)`.
//! - Exact F_2 Betti numbers (= logical qubit counts):
//!   `β_1(T_4^2) = 2`, `β_1(T_3^3) = 3`, `β_2(T_3^3) = 3`, `β_2(T_3^4) = 6` (486 physical qubits),
//!   and `β_2(T_4^4) = 6` (1536 physical qubits).
//! - Exact Ising droplet surface tension `2 d m^{d-1}` for `d = 1..=4`.
//! - Constant energy-2 logical string trajectories in `(2,1), (3,1), (3,2)` + non-triviality.
//! - 4D `(2,2)` Toric Code `4m` open membrane tension, loop meta-checks, and girth-4 rigidity.
//! - Exact integer verification of `BDL26` (`arXiv:2605.10943`) de Sitter volume threshold.

use pvp_core_rs::common::{BitVec, SplitMix64};
use pvp_core_rs::homological_peierls::{CubicalTorusComplex, bdl26_exact_round_factors};

#[test]
fn test_css_orthogonality_and_poincare_duality_all_d_k() {
    let cases = [
        (2usize, 4usize, 1usize),
        (3, 3, 1),
        (3, 3, 2),
        (4, 3, 2),
        (4, 4, 2),
    ];

    for (d, l, k) in cases {
        let cplx = CubicalTorusComplex::new(d, l);
        let d_k = cplx.boundary_map(k);
        let d_kp1 = cplx.boundary_map(k + 1);
        assert!(
            d_k.compose_is_zero(&d_kp1),
            "Sparse ∂_{k} ∘ ∂_{} failed on T_{l}^{d}",
            k + 1
        );

        let (hx, hz) = cplx.css_matrices(k);
        assert!(
            hx.is_orthogonal_rows(&hz),
            "CSS orthogonality H_X H_Z^T = 0 failed on ({d}, {k}) torus ℓ={l}"
        );

        // Verify Poincaré duality intertwines ∂_k and δ_{d-k} on random k-chains
        let mut rng = SplitMix64::new((d as u64) * 1000 + (l as u64) * 100 + k as u64);
        let cob_dual = cplx.coboundary_map(d - k);
        for _ in 0..16 {
            let mut chain = BitVec::zeros(cplx.num_cells(k));
            for _ in 0..17 {
                chain.toggle(rng.next_usize(chain.len()));
            }
            let lhs = cplx.poincare_dual(k - 1, &d_k.apply(&chain));
            let rhs = cob_dual.apply(&cplx.poincare_dual(k, &chain));
            assert_eq!(
                lhs, rhs,
                "Poincaré duality ★(∂ c) = δ(★ c) failed on ({d}, {k}) torus ℓ={l}"
            );
            assert_eq!(
                cplx.poincare_dual(d - k, &cplx.poincare_dual(k, &chain)),
                chain,
                "Poincaré duality must be an exact involution"
            );
        }
    }
}

#[test]
fn test_exact_f2_betti_numbers_toric_codes() {
    // 2D Toric Code on T_4^2: 16 vertices, 32 edges, 16 faces => β = (1, 2, 1)
    let t2 = CubicalTorusComplex::new(2, 4);
    assert_eq!(t2.num_cells(1), 32);
    assert_eq!(t2.betti_number(0), 1);
    assert_eq!(t2.betti_number(1), 2);
    assert_eq!(t2.betti_number(2), 1);

    // 3D Toric Codes (3,1) and (3,2) on T_3^3: 27 vertices, 81 edges, 81 faces, 27 cubes => β = (1, 3, 3, 1)
    let t3 = CubicalTorusComplex::new(3, 3);
    assert_eq!(t3.num_cells(1), 81);
    assert_eq!(t3.num_cells(2), 81);
    assert_eq!(t3.betti_number(0), 1);
    assert_eq!(t3.betti_number(1), 3);
    assert_eq!(t3.betti_number(2), 3);
    assert_eq!(t3.betti_number(3), 1);

    // 4D (2,2) Toric Code on T_3^4: 81 vertices, 324 edges, 486 plaquette qubits, 324 3-cells, 81 4-cells
    // Exact homology Betti numbers: β = (1, 4, 6, 4, 1) => 6 logical qubits!
    let t4_3 = CubicalTorusComplex::new(4, 3);
    assert_eq!(t4_3.n_vertices, 81);
    assert_eq!(t4_3.num_cells(2), 486);
    assert_eq!(t4_3.betti_number(0), 1);
    assert_eq!(t4_3.betti_number(1), 4);
    assert_eq!(t4_3.betti_number(2), 6);
    assert_eq!(t4_3.betti_number(3), 4);
    assert_eq!(t4_3.betti_number(4), 1);

    // 4D (2,2) Toric Code on T_4^4 (girth-4 lattice): 256 vertices, 1536 physical 2-cell qubits => β_2 = 6!
    let t4_4 = CubicalTorusComplex::new(4, 4);
    assert_eq!(t4_4.n_vertices, 256);
    assert_eq!(t4_4.num_cells(2), 1536);
    assert_eq!(t4_4.betti_number(2), 6);
}

#[test]
fn test_ising_droplet_exact_surface_tension_d1_to_d4() {
    let configs = [(1usize, 12usize), (2, 8), (3, 6), (4, 5)];
    for (d, l) in configs {
        let cplx = CubicalTorusComplex::new(d, l);
        let cob0 = cplx.coboundary_map(0);
        for m in 1..l {
            let droplet = cplx.ising_droplet(m);
            assert_eq!(
                droplet.weight(),
                m.pow(d as u32),
                "Volume weight mismatch for d={d}, ℓ={l}, m={m}"
            );
            let boundary_energy = cob0.apply(&droplet).weight();
            let expected = 2 * d * m.pow((d - 1) as u32);
            assert_eq!(
                boundary_energy, expected,
                "Surface tension mismatch for d={d}, ℓ={l}, m={m}"
            );
            if d == 1 {
                assert_eq!(boundary_energy, 2);
            }
        }
    }

    // Compact 3D Ising contrast: m = 10 inside ℓ = 11 -> 1000 flipped spins, barrier = 600
    let cplx3 = CubicalTorusComplex::new(3, 11);
    let d10 = cplx3.ising_droplet(10);
    assert_eq!(d10.weight(), 1000);
    assert_eq!(cplx3.coboundary_map(0).apply(&d10).weight(), 600);
}

#[test]
fn test_d_le_3_toric_energy_2_logical_string_paths() {
    // Primal k = 1 string paths in (2,1) and (3,1)
    for (d, l) in [(2usize, 6usize), (3, 4)] {
        let cplx = CubicalTorusComplex::new(d, l);
        let d1 = cplx.boundary_map(1);
        let d2 = cplx.boundary_map(2);
        let cob1 = cplx.coboundary_map(1);
        let sheet = cplx.dual_sheet_k1();
        assert!(cob1.apply(&sheet).is_zero(), "Dual sheet must be a 1-cocycle");

        let mut prev = cplx.open_string_k1(0);
        assert!(prev.is_zero());
        for m in 1..=l {
            let cur = cplx.open_string_k1(m);
            assert_eq!(cur.xor_with(&prev).weight(), 1, "Single-qubit step required");
            let syn_w = d1.apply(&cur).weight();
            if m < l {
                assert_eq!(syn_w, 2, "Open string syndrome must stay at exact weight 2");
            } else {
                assert_eq!(syn_w, 0, "Closed string must be a 1-cycle");
            }
            prev = cur;
        }
        let closed = prev;
        assert!(closed.ip2(&sheet), "Logical string must intersect dual sheet once");

        // Independent linear-algebra check: closed ∉ im(∂_2)
        let im_d2_rows = d2.to_bit_matrix().transpose();
        assert!(
            !im_d2_rows.in_row_space(&closed.words()),
            "Closed string must be homologically non-trivial (∉ im ∂_2)"
        );
    }

    // Poincaré-dual (3, 2) Toric Code: weight-2 dual-string Z-logical trajectory!
    let cplx3 = CubicalTorusComplex::new(3, 4);
    let cob2 = cplx3.coboundary_map(2);
    let cob1 = cplx3.coboundary_map(1);
    let d2 = cplx3.boundary_map(2);
    let dual_sheet_2cycle = cplx3.poincare_dual(1, &cplx3.dual_sheet_k1());
    assert!(d2.apply(&dual_sheet_2cycle).is_zero());

    let mut prev = cplx3.poincare_dual(1, &cplx3.open_string_k1(0));
    for m in 1..=4 {
        let cur = cplx3.poincare_dual(1, &cplx3.open_string_k1(m));
        assert_eq!(cur.xor_with(&prev).weight(), 1);
        let syn_w = cob2.apply(&cur).weight();
        if m < 4 {
            assert_eq!(syn_w, 2, "Dual string in (3,2) Toric Code must have exact barrier 2");
        } else {
            assert_eq!(syn_w, 0);
        }
        prev = cur;
    }
    let closed_dual = prev;
    assert!(closed_dual.ip2(&dual_sheet_2cycle));
    let im_cob1_rows = cob1.to_bit_matrix().transpose();
    assert!(
        !im_cob1_rows.in_row_space(&closed_dual.words()),
        "Closed dual string in (3,2) Toric Code must be cohomologically non-trivial (∉ im δ_1)"
    );
}

#[test]
fn test_4d_toric_membrane_4m_tension_and_girth4_metachecks() {
    for l in [4usize, 5] {
        let cplx = CubicalTorusComplex::new(4, l);
        let d1 = cplx.boundary_map(1);
        let d2 = cplx.boundary_map(2);
        let cob2 = cplx.coboundary_map(2);
        let cob3 = cplx.coboundary_map(3);

        // 1. Open m × m X-membrane & dual Z-membrane exact 4m perimeter tension + loop meta-checks
        for m in 1..l {
            let mem_x = cplx.open_membrane_k2(m);
            assert_eq!(mem_x.weight(), m * m);
            let syn_x = d2.apply(&mem_x);
            assert_eq!(
                syn_x.weight(),
                4 * m,
                "4D X-membrane perimeter mismatch at ℓ={l}, m={m}"
            );
            assert!(
                d1.apply(&syn_x).is_zero(),
                "4D X-syndrome must satisfy exact loop meta-check ∂_1(∂_2 M) = 0"
            );

            let mem_z = cplx.poincare_dual(2, &mem_x);
            let syn_z = cob2.apply(&mem_z);
            assert_eq!(
                syn_z.weight(),
                4 * m,
                "4D Z-membrane perimeter mismatch at ℓ={l}, m={m}"
            );
            assert!(
                cob3.apply(&syn_z).is_zero(),
                "4D Z-syndrome must satisfy exact dual meta-check δ_3(δ_2 M*) = 0"
            );
        }

        // 2. Closed 2-torus membrane M_ℓ is a non-trivial logical 2-cycle
        let closed_mem = cplx.open_membrane_k2(l);
        assert!(d2.apply(&closed_mem).is_zero());
        let dual_sheet = cplx.dual_sheet_k2();
        assert!(cob2.apply(&dual_sheet).is_zero());
        assert!(closed_mem.ip2(&dual_sheet));
        if l == 4 {
            let d3_rows = cplx.boundary_map(3).to_bit_matrix().transpose();
            assert!(!d3_rows.in_row_space(&closed_mem.words()));
        }
    }

    // 3. Exhaustive single-plaquette & random multi-plaquette girth-4 syndrome audit on T_4^4 (1536 qubits)
    let cplx = CubicalTorusComplex::new(4, 4);
    let d1 = cplx.boundary_map(1);
    let d2 = cplx.boundary_map(2);
    let cob2 = cplx.coboundary_map(2);
    let cob3 = cplx.coboundary_map(3);

    // Every single one of the 1536 physical 2-cell qubits has exact boundary & coboundary weight 4!
    for q in 0..cplx.num_cells(2) {
        let mut e = BitVec::zeros(cplx.num_cells(2));
        e.set(q, true);
        let sx = d2.apply(&e);
        let sz = cob2.apply(&e);
        assert_eq!(sx.weight(), 4);
        assert_eq!(sz.weight(), 4);
        assert!(d1.apply(&sx).is_zero());
        assert!(cob3.apply(&sz).is_zero());
    }

    // 2,000 random X- and Z-error patterns of weights 1..=25 on T_4^4: zero syndromes of weight 1, 2, or 3!
    let mut rng = SplitMix64::new(0x4D22_701C_2026_0001);
    for trial in 0..2_000 {
        let w = 1 + (trial % 25);
        let mut e = BitVec::zeros(cplx.num_cells(2));
        for _ in 0..w {
            e.toggle(rng.next_usize(e.len()));
        }
        let sx = d2.apply(&e);
        assert!(d1.apply(&sx).is_zero());
        let wx = sx.weight();
        assert!(wx == 0 || wx >= 4, "Girth-4 violation on X-syndrome: weight {wx}");

        let sz = cob2.apply(&e);
        assert!(cob3.apply(&sz).is_zero());
        let wz = sz.weight();
        assert!(wz == 0 || wz >= 4, "Girth-4 violation on Z-syndrome: weight {wz}");
    }

    // 4. Exhaustive check over ALL weight <= 3 1-chains on T_4^2 (5488 subsets) -> ZERO nonzero 1-cycles!
    //    Contrast with T_3^2 (ℓ = 3): wrap-around 1-cycle of weight 3 exists (proving ℓ >= 4 is sharp!).
    let t2_4 = CubicalTorusComplex::new(2, 4);
    let d1_4 = t2_4.boundary_map(1);
    let n_edges = t2_4.num_cells(1); // 32
    let mut c = BitVec::zeros(n_edges);
    for i in 0..n_edges {
        c.toggle(i);
        assert!(!d1_4.apply(&c).is_zero(), "Weight-1 1-cycle impossible");
        for j in (i + 1)..n_edges {
            c.toggle(j);
            assert!(!d1_4.apply(&c).is_zero(), "Weight-2 1-cycle impossible at ℓ=4");
            for k in (j + 1)..n_edges {
                c.toggle(k);
                assert!(!d1_4.apply(&c).is_zero(), "Weight-3 1-cycle impossible at ℓ=4");
                c.toggle(k);
            }
            c.toggle(j);
        }
        c.toggle(i);
    }

    let t2_3 = CubicalTorusComplex::new(2, 3);
    let w3_cycle = t2_3.open_string_k1(3);
    assert_eq!(w3_cycle.weight(), 3);
    assert!(
        t2_3.boundary_map(1).apply(&w3_cycle).is_zero(),
        "At ℓ = 3 a weight-3 wrap-around 1-cycle exists, proving ℓ >= 4 is sharp"
    );
}

#[test]
fn test_bdl26_exact_desitter_threshold_arithmetic() {
    let (m_vol, e_vol, m_area, e_area) = bdl26_exact_round_factors();
    // 54^6 = 24,794,911,296 > 10^10, times 10^138 => > 2.47 × 10^148 > 10^148 > 10^122
    assert_eq!(m_vol, 24_794_911_296u128);
    assert_eq!(e_vol, 138);
    assert!(m_vol > 10u128.pow(10));
    assert!(e_vol + 10 == 148 && 148 > 122);

    // 54^4 = 8,503,056 > 10^6, times 10^92 => > 8.50 × 10^98 > 10^98 > 10^80
    assert_eq!(m_area, 8_503_056u128);
    assert_eq!(e_area, 92);
    assert!(m_area > 10u128.pow(6));
    assert!(e_area + 6 == 98 && 98 > 80);
}
