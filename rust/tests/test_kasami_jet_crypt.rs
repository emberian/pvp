use pvp_core_rs::common::{SplitMix64, gf2_invert, gf2_random_invertible};
use pvp_core_rs::extremal_forr_crypt::AnfPoly;
use pvp_core_rs::kasami_jet_crypt::{
    compute_j2_profile, compute_quad_deriv_span, compute_quad_span_stabilizer, gf2_poly_is_primitive,
    kasami_primitive_poly,
    evaluate_escape_frontier_row, kasami_f4_single_query_attack,
    kasami_jet_full_key_recovery_attack, nilpotent_deriv_single_query_attack,
    project_f4_even_quad_span, Jet2Poly, KasamiLambdaMode, ScrambledDobbertinNihoInstance,
    ScrambledKasamiWideInstance, ScrambledPayneHyperovalInstance,
};
use pvp_core_rs::psap_kloosterman_frontier::{
    gf2_mat_add, gf2_mat_comm, gf2_mat_mul, psap_ext_deriv_attack, ScrambledPsApInstance,
};
use std::cell::Cell;
use std::time::Instant;

#[test]
fn test_j2_ring_identities_and_gl_automorphism_invariance() {
    let mut rng = SplitMix64::new(0x1010_2020_3030_4040);
    let n = 8;

    // 1. Every linear 1-jet satisfies l * l = 0 in J_2(n).
    for _ in 0..32 {
        let mask = rng.next_mask(n);
        let l = Jet2Poly::linear_form(n, mask);
        assert!(l.mul(&l).is_zero(), "linear 1-jet must square to zero in J_2");
    }

    // 2. GL(n, F_2) acts as an exact graded ring automorphism on J_2(n).
    let a = gf2_random_invertible(n, &mut rng);
    let a_inv = gf2_invert(&a).expect("invertible A");
    let p = Jet2Poly::from_monomials(n, vec![0b0011, 0b1100, 0b0101, 0b10110]);
    let q = Jet2Poly::from_monomials(n, vec![0b0110, 0b1001, 0b110000]);

    let lhs = p.mul(&q).apply_gl(&a);
    let rhs = p.apply_gl(&a).mul(&q.apply_gl(&a));
    assert_eq!(lhs, rhs, "GL(n, F_2) action must commute with J_2 multiplication");

    let roundtrip = p.apply_gl(&a).apply_gl(&a_inv);
    assert_eq!(roundtrip, p, "A_inv must invert GL(n, F_2) action on J_2");
}

#[test]
fn test_kasami_universal_f4_single_query_break_n8_n10_n12_n14() {
    let mut rng = SplitMix64::new(0xbeef_cafe_1234_5678);
    let configs = [
        (8usize, 3usize, KasamiLambdaMode::RandomNonCube, 3usize),
        (10, 3, KasamiLambdaMode::F4NonWeaklyNormal, 3),
        (10, 3, KasamiLambdaMode::RandomNonCube, 3),
        (12, 5, KasamiLambdaMode::RandomNonCube, 2),
        (14, 3, KasamiLambdaMode::F4NonWeaklyNormal, 2),
        (14, 3, KasamiLambdaMode::RandomNonCube, 2),
    ];

    for (n, k, mode, trials) in configs {
        for trial in 0..trials {
            let sigma = (trial & 1) as u8;
            let inst = ScrambledKasamiWideInstance::generate(n, k, mode, sigma, &mut rng);
            let queries = Cell::new(0usize);
            let res = kasami_f4_single_query_attack(&inst.f_anf, |w| {
                queries.set(queries.get() + 1);
                inst.eval_g(w)
            })
            .expect("Tier-1 F_4 1-query break must succeed on all scrambled Kasami instances");

            assert_eq!(queries.get(), 1, "must use strictly ONE oracle query to G");
            assert_eq!(res.recovered_origin, inst.true_origin(), "exact z_0 recovery");
            assert_eq!(res.recovered_c_mask, inst.c_mask, "exact linear mask c recovery");
            assert_eq!(res.recovered_d_const, inst.d_const, "exact constant d recovery");
            assert_eq!(res.recovered_sigma, sigma, "exact global sign sigma recovery");
            assert_eq!(res.query_point, inst.c_mask, "query must evaluate G(c)");
        }
    }
}

#[test]
fn test_kasami_non_normal_n14_and_n16_full_key_recovery_via_q_even_stabilizer() {
    let mut rng = SplitMix64::new(0x7777_8888_9999_aaaa);

    // 1. n = 14, k = 3: both CCK non-weakly-normal (lambda in F_4 \ F_2) and random non-cube.
    for (idx, mode) in [
        KasamiLambdaMode::F4NonWeaklyNormal,
        KasamiLambdaMode::F4NonWeaklyNormal,
        KasamiLambdaMode::RandomNonCube,
        KasamiLambdaMode::RandomNonCube,
    ]
    .into_iter()
    .enumerate()
    {
        let sigma = (idx & 1) as u8;
        let inst = ScrambledKasamiWideInstance::generate(14, 3, mode, sigma, &mut rng);
        let queries = Cell::new(0usize);
        let res = kasami_jet_full_key_recovery_attack(&inst.f_anf, |w| {
            queries.set(queries.get() + 1);
            inst.eval_g(w)
        })
        .expect("full key recovery must succeed on scrambled Kasami n=14");

        assert_eq!(queries.get(), 1);
        assert_eq!(res.recovered_sigma, sigma);
        assert_eq!(res.recovered_origin, inst.true_origin());
        assert_eq!(res.recovered_c_mask, inst.c_mask);
        assert_eq!(res.recovered_d_const, inst.d_const);

        // Verify exact algebraic dimensions predicted by Q_3(F) = (F+1)^3(F^3+F^2+1):
        assert_eq!(res.dim_q_span, 56, "dim(Q_K) = 4 * 14 = 56 at n=14");
        assert_eq!(res.dim_stab_q, 5, "dim(stab(Q_K)) = deg gcd(Q_3, F^14+1) = 5 at n=14");
        assert_eq!(res.dim_alg_from_stab_q, 14, "F_2[stab(Q_K)] generates full GF(2^14)");
        assert_eq!(res.dim_q_even, 28, "dim(Q_K^even) = dim(W_2 + W_4) = 28 at n=14");
        assert_eq!(res.dim_stab_q_even, 14, "stab(Q_K^even) = exact secret field GF(2^14)");

        // Exhaustive verification across ALL 16,384 inputs z in F_2^{14}.
        for z in 0u64..(1u64 << 14) {
            assert_eq!(
                res.eval_reconstructed(z),
                inst.f_anf.eval(z),
                "reconstructed key must match K(z) at all 2^14 points"
            );
        }
    }

    // 2. n = 16, k = 3: 7 does NOT divide 16, so unprojected F_2[stab(Q_K)] only hits F_16 (dim 4),
    //    while F_4-projected stab(Q_K^even) recovers the ENTIRE 16-dim field GF(2^16) directly.
    let inst16 =
        ScrambledKasamiWideInstance::generate(16, 3, KasamiLambdaMode::RandomNonCube, 1, &mut rng);
    let queries16 = Cell::new(0usize);
    let res16 = kasami_jet_full_key_recovery_attack(&inst16.f_anf, |w| {
        queries16.set(queries16.get() + 1);
        inst16.eval_g(w)
    })
    .expect("full key recovery must succeed on scrambled Kasami n=16");

    assert_eq!(queries16.get(), 1);
    assert_eq!(res16.recovered_sigma, 1);
    assert_eq!(res16.dim_q_span, 64, "dim(Q_K) = 4 * 16 = 64 at n=16");
    assert_eq!(res16.dim_stab_q, 3, "dim(stab(Q_K)) = deg gcd(Q_3, F^16+1) = 3 at n=16");
    assert_eq!(res16.dim_alg_from_stab_q, 4, "F_2[stab(Q_K)] generates F_16 at n=16");
    assert_eq!(res16.dim_q_even, 32, "dim(Q_K^even) = dim(W_2 + W_4) = 32 at n=16");
    assert_eq!(res16.dim_stab_q_even, 16, "stab(Q_K^even) = exact secret field GF(2^16)");

    // Check restricted [2]-Lie closure of stab(Q_K^even) empirically (bracket and squaring).
    let (_pairs16, q16) = compute_quad_deriv_span(&inst16.f_anf);
    let t1_16 = kasami_f4_single_query_attack(&inst16.f_anf, |w| inst16.eval_g(w)).unwrap();
    let qe16 = project_f4_even_quad_span(16, &q16, &t1_16.m_omega);
    let stab16 = compute_quad_span_stabilizer(16, &qe16);
    for i in 0..4 {
        let comm = gf2_mat_comm(&stab16[i], &stab16[i + 1], 16);
        assert!(comm.iter().all(|&r| r == 0), "secret field E_(2^16) must be commutative");
        let sq = gf2_mat_mul(&stab16[i], &stab16[i], 16);
        let sq2 = gf2_mat_add(&sq, &sq);
        assert!(sq2.iter().all(|&r| r == 0));
    }

    // Verify exact functional reconstruction on 512 random inputs at n = 16.
    for _ in 0..512 {
        let z = rng.next_mask(16);
        assert_eq!(
            res16.eval_reconstructed(z),
            inst16.f_anf.eval(z),
            "reconstructed key must match K(z) at n=16"
        );
    }
}

#[test]
fn test_multi_monomial_and_hyperoval_escape_frontier_comparative_table() {
    let mut rng = SplitMix64::new(0xabcd_ef01_2345_6789);

    // 1. Dillon PS_ap n = 10 (m = 5)
    let psap10 = ScrambledPsApInstance::generate(5, 1, &mut rng);
    let psap_break = psap_ext_deriv_attack(&psap10.f_anf, |w| psap10.eval_g(w))
        .expect("Dillon PS_ap n=10 broken via Frob(Center(der_ext))");
    assert_eq!(psap_break.recovered_sigma, 1);
    let psap_prof = compute_j2_profile(&psap10.f_anf, false);
    assert_eq!(psap_prof.ann2_dim, Some(5), "Dillon PS_ap n=10 has 5-dim J_2^(2) annihilator");

    // 2. Dobbertin binomial Niho n = 10 (s = 3, d = 94): Q_F saturates 45/45, yet nilpotent
    //    kernel in der_ext(T) still recovers a flat 5-plane and breaks sigma in 1 query.
    let niho10 = ScrambledDobbertinNihoInstance::generate(10, 1, &mut rng);
    let niho10_row = evaluate_escape_frontier_row(
        "Dobbertin Niho (n=10, d=94)",
        &niho10.f_anf,
        1,
        true,
        |w| niho10.eval_g(w),
    );
    assert_eq!(niho10_row.dim_q_span, 45, "Niho n=10 saturates Q_F = Lambda^2");
    assert_eq!(niho10_row.dim_der_ext, 2, "Niho n=10 exposes 2-dim der_ext with nilpotent kernel");
    assert_eq!(niho10_row.fitting_r2_codim, Some(0), "Niho n=10 has generic J_2 Fitting rank");
    assert!(niho10_row.broken_1q, "Niho n=10 falls to nilpotent derivation kernel 1-query break");
    let niho10_direct = nilpotent_deriv_single_query_attack(&niho10.f_anf, |w| niho10.eval_g(w));
    assert_eq!(niho10_direct, Some(1));

    // 3. Dobbertin binomial Niho n = 12 (s = 1/6, d = 694): Q_F saturates 66/66, der_ext = 4.
    let niho12 = ScrambledDobbertinNihoInstance::generate(12, 0, &mut rng);
    let niho12_row = evaluate_escape_frontier_row(
        "Dobbertin Niho (n=12, d=694)",
        &niho12.f_anf,
        0,
        false,
        |w| niho12.eval_g(w),
    );
    assert_eq!(niho12_row.dim_q_span, 66);
    assert_eq!(niho12_row.dim_der_ext, 4);

    // 4. Kasami n = 10, 12, 14 (non-weakly-normal), 16.
    let kas10 =
        ScrambledKasamiWideInstance::generate(10, 3, KasamiLambdaMode::F4NonWeaklyNormal, 0, &mut rng);
    let kas10_row = evaluate_escape_frontier_row(
        "Kasami (n=10, k=3, d=57)",
        &kas10.f_anf,
        0,
        true,
        |w| kas10.eval_g(w),
    );
    assert_eq!(kas10_row.dim_q_span, 40);
    assert_eq!(kas10_row.dim_stab_q, 2);
    assert_eq!(kas10_row.fitting_r2_codim, Some(12));
    assert_eq!(kas10_row.fitting_r2_stab, Some(2));
    assert!(kas10_row.broken_1q);

    let kas14 =
        ScrambledKasamiWideInstance::generate(14, 3, KasamiLambdaMode::F4NonWeaklyNormal, 1, &mut rng);
    let kas14_row = evaluate_escape_frontier_row(
        "Kasami non-normal (n=14, k=3)",
        &kas14.f_anf,
        1,
        false,
        |w| kas14.eval_g(w),
    );
    assert_eq!(kas14_row.dim_q_span, 56);
    assert_eq!(kas14_row.dim_stab_q, 5);
    assert_eq!(kas14_row.dim_stab_q_even, Some(14));
    assert!(kas14_row.broken_1q);
    assert!(kas14_row.full_key_recovered);

    // 5. Payne hyperoval H-class n = 10 (m = 5) and n = 14 (m = 7): THE SURVIVING FRONTIER.
    let payne10 = ScrambledPayneHyperovalInstance::generate(5, 1, &mut rng);
    let payne10_row = evaluate_escape_frontier_row(
        "Payne H-class (n=10, deg=5)",
        &payne10.f_anf,
        1,
        true,
        |w| payne10.eval_g(w),
    );
    assert_eq!(payne10_row.deg, 5);
    assert_eq!(payne10_row.dim_v2, 0);
    assert_eq!(payne10_row.dim_v_top, 0);
    assert_eq!(payne10_row.dim_der_ext, 1, "Payne H-class has trivial der_ext = span(I)");
    assert_eq!(payne10_row.dim_q_span, 45, "Payne H-class saturates Q_F = Lambda^2(F_2^10)*");
    assert_eq!(payne10_row.dim_stab_q, 100, "stab(Q_F) is trivial gl(10, F_2)");
    assert_eq!(payne10_row.dim_ann1, 0);
    assert_eq!(
        payne10_row.fitting_r2_codim,
        Some(10),
        "J_2^(6) Fitting rank distinguishes Payne (200/210) from generic deg-5 (210/210)"
    );
    assert_eq!(
        payne10_row.fitting_r2_stab,
        Some(1),
        "even the codim-10 Fitting subspace has trivial Lie stabilizer dim 1"
    );
    assert!(!payne10_row.broken_1q, "Payne H-class survives all Lie-stabilizer attacks");

    let payne14 = ScrambledPayneHyperovalInstance::generate(7, 0, &mut rng);
    let payne14_row = evaluate_escape_frontier_row(
        "Payne H-class (n=14, deg=7)",
        &payne14.f_anf,
        0,
        false,
        |w| payne14.eval_g(w),
    );
    assert_eq!(payne14_row.deg, 7);
    assert_eq!(payne14_row.dim_v2, 0);
    assert_eq!(payne14_row.dim_v_top, 0);
    assert_eq!(payne14_row.dim_der_ext, 1, "Payne H-class n=14 has trivial der_ext");
    assert_eq!(payne14_row.dim_q_span, 91, "Payne H-class n=14 saturates Q_F = Lambda^2(F_2^14)*");
    assert_eq!(payne14_row.dim_stab_q, 196);
    assert!(!payne14_row.broken_1q);

    // 6. Generic random degree-5 baseline at n = 10.
    let mut rand_mons = Vec::new();
    for a in 0..10 {
        for b in (a + 1)..10 {
            for c in (b + 1)..10 {
                for d in (c + 1)..10 {
                    for e in (d + 1)..10 {
                        if (rng.next_u64() & 1) != 0 {
                            rand_mons.push((1u64 << a) | (1u64 << b) | (1u64 << c) | (1u64 << d) | (1u64 << e));
                        }
                    }
                }
            }
        }
    }
    let rand5 = AnfPoly::from_monomials(10, rand_mons);
    let rand5_prof = compute_j2_profile(&rand5, false);
    assert_eq!(rand5_prof.fitting_r2_rank, Some(210));
    assert_eq!(rand5_prof.fitting_r2_target, Some(210));

    let rows = [kas10_row, kas14_row, niho10_row, niho12_row, payne10_row, payne14_row];
    println!(
        "{:<30} | {:>2} | {:>3} | {:>3} | {:>7} | {:>7} | {:>5} | {:>6} | {:>7} | {:>6} | {:>4}",
        "Family", "n", "deg", "V2", "der_ext", "Q_F", "stabQ", "stabQe", "Fit2cod", "1qBrk", "Key"
    );
    for r in &rows {
        println!(
            "{:<30} | {:>2} | {:>3} | {:>3} | {:>7} | {:>3}/{:<3} | {:>5} | {:>6} | {:>7} | {:>6} | {:>4}",
            r.family,
            r.n,
            r.deg,
            r.dim_v2,
            r.dim_der_ext,
            r.dim_q_span,
            r.total_pairs,
            r.dim_stab_q,
            r.dim_stab_q_even
                .map(|v| v.to_string())
                .unwrap_or_else(|| "-".to_string()),
            r.fitting_r2_codim
                .map(|v| v.to_string())
                .unwrap_or_else(|| "-".to_string()),
            r.broken_1q,
            r.full_key_recovered
        );
    }
}

#[test]
fn test_kasami_primitive_polys_verified_up_to_n24() {
    for deg in [3usize, 4, 5, 6, 7, 8, 10, 12, 14, 16, 18, 20, 22, 24] {
        assert!(
            gf2_poly_is_primitive(kasami_primitive_poly(deg), deg),
            "kasami_primitive_poly({}) must be primitive",
            deg
        );
    }
    // Negative controls: reducible x^4 + x^2 + 1 = (x^2 + x + 1)^2, and irreducible but
    // non-primitive x^4 + x^3 + x^2 + x + 1 (order 5).
    assert!(!gf2_poly_is_primitive(0b1_0101, 4));
    assert!(!gf2_poly_is_primitive(0b1_1111, 4));
}

#[test]
fn test_symbolic_k3_generator_matches_truth_table_n10_n14() {
    for (n, mode, seed) in [
        (10usize, KasamiLambdaMode::F4NonWeaklyNormal, 0x51u64),
        (10, KasamiLambdaMode::RandomNonCube, 0x52),
        (14, KasamiLambdaMode::F4NonWeaklyNormal, 0x53),
        (14, KasamiLambdaMode::RandomNonCube, 0x54),
    ] {
        for sigma in 0..2u8 {
            let mut rng_tt = SplitMix64::new(seed ^ ((sigma as u64) << 32));
            let mut rng_sym = rng_tt.clone();
            let tt = ScrambledKasamiWideInstance::generate(n, 3, mode, sigma, &mut rng_tt);
            let sym = ScrambledKasamiWideInstance::generate_symbolic_k3(n, mode, sigma, &mut rng_sym);
            assert_eq!(sym.a_mat, tt.a_mat);
            assert_eq!(sym.lambda, tt.lambda);
            assert_eq!(sym.f_anf, tt.f_anf, "symbolic ANF must equal Moebius(truth table) at n={}", n);
            assert!(sym.f_anf.degree() == 4);
            // Closed-form dual value at w = c agrees with the FWHT dual table.
            assert_eq!(sym.dual_at_c_mask(), tt.dual_table[tt.c_mask as usize]);
            assert_eq!(sym.eval_g(sym.c_mask), tt.eval_g(tt.c_mask));
        }
    }
}

#[test]
fn test_symbolic_kasami_full_key_recovery_n20_n22() {
    let mut rng = SplitMix64::new(0x2022_2022_dead_0001);
    for (n, mode, sigma) in [
        (20usize, KasamiLambdaMode::RandomNonCube, 1u8),
        (22, KasamiLambdaMode::F4NonWeaklyNormal, 0),
        (22, KasamiLambdaMode::RandomNonCube, 1),
    ] {
        let t_gen = Instant::now();
        let inst = ScrambledKasamiWideInstance::generate_symbolic_k3(n, mode, sigma, &mut rng);
        let gen_time = t_gen.elapsed();
        assert!(inst.dual_table.is_empty(), "no 2^n table at n = {}", n);
        assert_eq!(inst.f_anf.degree(), 4);

        let queries = Cell::new(0usize);
        let t_att = Instant::now();
        let res = kasami_jet_full_key_recovery_attack(&inst.f_anf, |w| {
            queries.set(queries.get() + 1);
            assert_eq!(w, inst.c_mask, "attack must query G only at w = c");
            inst.eval_g(w)
        })
        .expect("full key recovery must succeed on symbolic scrambled Kasami");
        let att_time = t_att.elapsed();

        assert_eq!(queries.get(), 1);
        assert_eq!(res.recovered_sigma, sigma);
        assert_eq!(res.recovered_origin, inst.true_origin());
        assert_eq!(res.recovered_c_mask, inst.c_mask);
        assert_eq!(res.recovered_d_const, inst.d_const);
        assert_eq!(res.dim_stab_q_even, n, "stab(Q_K^even) = secret field GF(2^n)");

        for _ in 0..512 {
            let z = rng.next_mask(n);
            assert_eq!(res.eval_reconstructed(z), inst.f_anf.eval(z));
        }
        assert_eq!(res.reconstructed_anf(), inst.f_anf, "reconstructed ANF must equal K exactly");

        println!(
            "n={} mode={:?} |F|={} dim_Q={} dim_stab_Q={} dim_Q_even={} dim_stab_Q_even={} gen={:.2?} attack={:.2?}",
            n,
            mode,
            inst.f_anf.monomials.len(),
            res.dim_q_span,
            res.dim_stab_q,
            res.dim_q_even,
            res.dim_stab_q_even,
            gen_time,
            att_time
        );
    }
}
