use std::time::Instant;

use pvp_core_rs::cubic_f2::{
    CubicPoly, Gate, build_cubic_feistel_bent_forrelation_circuit,
    build_gold_cubic_forrelation_circuit, compile_zero_amplitude, eval_circuit_zero_amplitude_f64,
    eval_cubic_gray_code, eval_quadratic_exact, exact_fwht_forrelation_sum,
    has_any_affine_flip_involution_6, involution_free_vanishing_cubic_witness,
    poly6_truth_table_u64, simulate_statevector_zero_amp,
};
use pvp_core_rs::dvr_snf::SplitMix64;

#[test]
fn test_statevector_agreement_n8() {
    let mut rng = SplitMix64::new(0xA11C_E555_2026_0008);
    let n = 8usize;

    // 1. 20 random universal {CCX, CCZ, CNOT, CZ, H, X, Z} circuits on n = 8 qubits
    for trial in 0..20 {
        let mut gates = Vec::with_capacity(48);
        for _ in 0..(28 + (trial % 16)) {
            match rng.next_usize(7) {
                0 => gates.push(Gate::H(rng.next_usize(n))),
                1 => gates.push(Gate::X(rng.next_usize(n))),
                2 => gates.push(Gate::Z(rng.next_usize(n))),
                3 => {
                    let a = rng.next_usize(n);
                    let mut b = rng.next_usize(n - 1);
                    if b >= a {
                        b += 1;
                    }
                    gates.push(Gate::Cnot(a, b));
                }
                4 => {
                    let a = rng.next_usize(n);
                    let mut b = rng.next_usize(n - 1);
                    if b >= a {
                        b += 1;
                    }
                    gates.push(Gate::Cz(a, b));
                }
                5 => {
                    let a = rng.next_usize(n);
                    let mut b = rng.next_usize(n - 1);
                    if b >= a {
                        b += 1;
                    }
                    let mut c = rng.next_usize(n - 2);
                    let (lo, hi) = (a.min(b), a.max(b));
                    if c >= lo {
                        c += 1;
                    }
                    if c >= hi {
                        c += 1;
                    }
                    gates.push(Gate::Ccx(a, b, c));
                }
                _ => {
                    let a = rng.next_usize(n);
                    let mut b = rng.next_usize(n - 1);
                    if b >= a {
                        b += 1;
                    }
                    let mut c = rng.next_usize(n - 2);
                    let (lo, hi) = (a.min(b), a.max(b));
                    if c >= lo {
                        c += 1;
                    }
                    if c >= hi {
                        c += 1;
                    }
                    gates.push(Gate::Ccz(a, b, c));
                }
            }
        }
        let sv = simulate_statevector_zero_amp(n, &gates);
        let rs = eval_circuit_zero_amplitude_f64(n, &gates);
        assert!(
            (sv - rs).abs() < 1e-11,
            "Mismatch on n=8 universal trial {trial}: sv={sv}, rs={rs}"
        );
    }

    // 2. 10 random pure Clifford {CNOT, CZ, H, X, Z} circuits exercising eval_quadratic_exact
    for trial in 0..10 {
        let mut gates = Vec::with_capacity(60);
        for _ in 0..55 {
            match rng.next_usize(5) {
                0 => gates.push(Gate::H(rng.next_usize(n))),
                1 => gates.push(Gate::X(rng.next_usize(n))),
                2 => gates.push(Gate::Z(rng.next_usize(n))),
                3 => {
                    let a = rng.next_usize(n);
                    let mut b = rng.next_usize(n - 1);
                    if b >= a {
                        b += 1;
                    }
                    gates.push(Gate::Cnot(a, b));
                }
                _ => {
                    let a = rng.next_usize(n);
                    let mut b = rng.next_usize(n - 1);
                    if b >= a {
                        b += 1;
                    }
                    gates.push(Gate::Cz(a, b));
                }
            }
        }
        let sv = simulate_statevector_zero_amp(n, &gates);
        let rs = eval_circuit_zero_amplitude_f64(n, &gates);
        assert!(
            (sv - rs).abs() < 1e-11,
            "Mismatch on n=8 Clifford trial {trial}: sv={sv}, rs={rs}"
        );
    }
}

#[test]
fn test_512_qubit_clifford_dickson_arf_under_3ms() {
    // Construct a dense scrambled 512-variable quadratic form with known exact Darboux structure:
    // Plant 250 hyperbolic pairs + 12 silent radical directions, then scramble by a dense
    // invertible 512x512 basis transformation over GF(2) so all 8x512 u64 words are dense!
    let v = 512usize;
    let pairs_target = 250usize;
    let mut rng = SplitMix64::new(0x5120_C11F_F0AD_2026);

    // Generate planted form in canonical coordinates z_0..z_{511}
    let mut planted_q = vec![0u8; v];
    let mut expected_arf = 0u8;
    for p in 0..pairs_target {
        let q0 = (rng.next_u64() & 1) as u8;
        let q1 = (rng.next_u64() & 1) as u8;
        planted_q[2 * p] = q0;
        planted_q[2 * p + 1] = q1;
        expected_arf ^= q0 & q1;
    }
    // Transform variables z = L x via 1,200 random shear operations (invertible in GL(512, F_2))
    // Maintain exact quadratic form (B, q) under basis shears!
    let mut poly = CubicPoly::new(v, 512);
    poly.c0 = 1;
    for i in 0..v {
        if planted_q[i] == 1 {
            poly.toggle_lin(i);
        }
    }
    for p in 0..pairs_target {
        poly.toggle_quad(2 * p, 2 * p + 1);
    }
    for _ in 0..1500 {
        let i = rng.next_usize(v);
        let mut j = rng.next_usize(v - 1);
        if j >= i {
            j += 1;
        }
        // Substitute x_i <- x_i ^ x_j:
        // q'[j] ^= q[i] ^ B[i, j]; B'[j, k] ^= B[i, k] (for k != j)
        let qi = poly.get_lin(i);
        let bij = poly.get_quad(i, j);
        if (qi ^ bij) == 1 {
            poly.toggle_lin(j);
        }
        for k in 0..v {
            if k != j && k != i && poly.get_quad(i, k) == 1 {
                poly.toggle_quad(j, k);
            }
        }
    }

    let t0 = Instant::now();
    let res = eval_quadratic_exact(&poly);
    let elapsed = t0.elapsed();
    println!(
        "[512-var Clifford Dickson+Arf] elapsed = {:?} ({:.3} ms), pairs = {}, rad = {}, arf = {}, sign_neg = {}",
        elapsed,
        elapsed.as_secs_f64() * 1e3,
        res.symplectic_pairs,
        res.rad_dim,
        res.arf,
        res.sign_neg
    );

    assert!(!res.is_zero);
    assert_eq!(res.symplectic_pairs, pairs_target);
    assert_eq!(res.rad_dim, v - 2 * pairs_target);
    assert_eq!(res.arf, expected_arf);
    assert_eq!(res.sign_neg, ((1 ^ expected_arf) & 1) == 1);
    assert_eq!(res.log2_mag, v - pairs_target);
    assert!(
        elapsed.as_secs_f64() < 0.003,
        "Expected < 3ms for 512-var Clifford Dickson+Arf, took {:?}",
        elapsed
    );

    // Rejection control: flip one radical coordinate linear bit -> destructive interference -> exact 0!
    let mut poly_zero = CubicPoly::new(v, 512);
    for p in 0..pairs_target {
        poly_zero.toggle_quad(2 * p, 2 * p + 1);
    }
    poly_zero.toggle_lin(2 * pairs_target); // nonzero linear term on rad(B)!
    let res_zero = eval_quadratic_exact(&poly_zero);
    assert!(res_zero.is_zero);
}

#[test]
fn test_gold_and_feistel_cubic_forrelation_n10_and_n12() {
    // 1. Gold's cubic f(x_1, x_2) = Tr(x_1 x_2^3) at n = 10 (k = 5 -> v = 20 = 1,048,576 pts)
    //    and n = 12 (k = 6 -> v = 24 = 16,777,216 pts)
    for k in [5usize, 6usize] {
        let n = 2 * k;
        let (gates, f_tt, g_tt) = build_gold_cubic_forrelation_circuit(k);
        let compiled = compile_zero_amplitude(n, &gates);
        assert!(!compiled.unsatisfiable);
        assert_eq!(compiled.poly.n_vars, 2 * n);

        let t0 = Instant::now();
        let sum_gray = eval_cubic_gray_code(&compiled.poly);
        let elapsed = t0.elapsed();

        let sum_fwht = exact_fwht_forrelation_sum(&f_tt, &g_tt);
        assert_eq!(
            sum_gray, sum_fwht,
            "Exact integer Forrelation sum mismatch on Gold cubic at n={n}"
        );
        let phi = (sum_gray as f64) * 2.0f64.powi(-(3 * k as i32));
        println!(
            "[Gold cubic Tr(x1 x2^3) n={n}, v={}] 2^{} pts in {:?} ({:.2} ms), sum = {}, Phi = {:.6}",
            compiled.poly.n_vars,
            compiled.poly.n_vars,
            elapsed,
            elapsed.as_secs_f64() * 1e3,
            sum_gray,
            phi
        );
        assert!(
            elapsed.as_secs_f64() < 0.025,
            "Expected millisecond-scale Gray-code sweep at v={}, took {:?}",
            compiled.poly.n_vars,
            elapsed
        );
    }

    // 2. Exact Phi == +1.0 cubic-bent Feistel MM pair at n = 10 (v = 20) and n = 12 (v = 24)
    for k in [5usize, 6usize] {
        let n = 2 * k;
        let (gates, f_tt, g_tt) = build_cubic_feistel_bent_forrelation_circuit(k);
        let compiled = compile_zero_amplitude(n, &gates);
        assert_eq!(compiled.poly.n_vars, 2 * n);
        assert!(!compiled.poly.cubic.is_empty());

        let t0 = Instant::now();
        let sum_gray = eval_cubic_gray_code(&compiled.poly);
        let elapsed = t0.elapsed();

        let expected_sum = 1i128 << (3 * k); // 2^{3n/2} * 1.0
        assert_eq!(sum_gray, expected_sum);
        assert_eq!(exact_fwht_forrelation_sum(&f_tt, &g_tt), expected_sum);
        let amp = eval_circuit_zero_amplitude_f64(n, &gates);
        assert!((amp - 1.0).abs() < 1e-12);
        println!(
            "[Cubic Bent Dual Phi=1.0 n={n}, v={}] sum = {} == 2^{}, amp = {:.6} in {:?} ({:.2} ms)",
            compiled.poly.n_vars,
            sum_gray,
            3 * k,
            amp,
            elapsed,
            elapsed.as_secs_f64() * 1e3
        );
    }
}

#[test]
fn test_involution_free_vanishing_cubic_phase_sum() {
    let (poly, gates, h0, h1) = involution_free_vanishing_cubic_witness();
    assert_eq!(poly.n_vars, 6);
    assert!(!poly.cubic.is_empty());
    assert_ne!(
        h0, h1,
        "Coordinate Hessian-rank fiber profile must separate P^-1(0) from P^-1(1)"
    );

    // 1. Exponential sum vanishes identically, both directly and through compiled {H, CCZ, CZ, Z} circuit!
    assert_eq!(eval_cubic_gray_code(&poly), 0);
    assert!(eval_circuit_zero_amplitude_f64(6, &gates).abs() < 1e-15);
    assert!(simulate_statevector_zero_amp(6, &gates).abs() < 1e-15);

    // 2. Exhaustively certify ZERO affine involutions T in AGL(6, F_2) (all 373,024 A^2 = I) flip P -> P ^ 1!
    let tt = poly6_truth_table_u64(&poly);
    assert_eq!(tt.count_ones(), 32);
    assert!(!has_any_affine_flip_involution_6(&poly, tt));

    // 3. Also verify zero constant directional derivatives D_u P for all u in F_2^6 \ {0}
    for u in 1u8..64 {
        let mut deriv_mask = 0u64;
        for x in 0u8..64 {
            let d = ((tt >> x) ^ (tt >> (x ^ u))) & 1;
            deriv_mask |= d << x;
        }
        assert!(
            deriv_mask != 0 && deriv_mask != !0u64,
            "Found constant directional derivative at u={u}"
        );
    }
    println!(
        "[Involution-free vanishing cubic] v=6, cubics={:?}, weight=32/64, HessRanks(0)={:?} != HessRanks(1)={:?}, AGL(6,2) flip-involutions=0",
        poly.cubic, h0, h1
    );
}
