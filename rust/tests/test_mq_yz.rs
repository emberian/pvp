use std::time::Instant;

use pvp_core_rs::dvr_snf::SplitMix64;
use pvp_core_rs::mq_yz::{
    Gf2m, ReedSolomonGf2m, WhiteBoxYzInstance, solve_yz_common_isotropic,
};

#[test]
fn test_gf2m_and_rs_dual_berlekamp_welch_decoder() {
    // 1. Verify field axioms & Frobenius x^{2^m - 1} == 1 across m = 4, 6, 8, 16
    for m in [4usize, 6, 8, 16] {
        let gf = Gf2m::new(m);
        let order = (1u32 << m) - 1;
        for sample in [1u32, 2, 3, 7, 13, order] {
            let x = sample & gf.mask();
            if x != 0 {
                assert_eq!(gf.pow(x, order), 1, "Frobenius order failed at m={m}, x={x}");
                assert_eq!(gf.mul(x, gf.inv(x)), 1);
            }
        }
    }

    // 2. Verify RS [n=12, k=8] over GF(2^8): H * G^T == 0 and Berlekamp-Welch decoding on C^perp
    let rs = ReedSolomonGf2m::new(8, 12, 8);
    let mut rng = SplitMix64::new(0x5253_4257_2026_0008);

    for _ in 0..25 {
        let msg: Vec<u32> = (0..8).map(|_| (rng.next_u64() as u32) & 0xFF).collect();
        let cw = rs.encode(&msg);
        assert!(rs.is_codeword(&cw));

        // Dual codeword in C^perp (dim = 4, d_min = k + 1 = 9 -> corrects up to floor(8/2) = 4 errors!)
        let dmsg: Vec<u32> = (0..4).map(|_| (rng.next_u64() as u32) & 0xFF).collect();
        let dcw = rs.encode_dual(&dmsg);
        assert!(rs.is_dual_codeword(&dcw));

        // Corrupt up to 4 arbitrary coordinates with nonzero GF(2^8) errors
        let n_err = 1 + rng.next_usize(4);
        let mut noisy = dcw.clone();
        let mut used_pos = Vec::new();
        while used_pos.len() < n_err {
            let pos = rng.next_usize(12);
            if !used_pos.contains(&pos) {
                used_pos.push(pos);
                let err_val = 1 + (rng.next_usize(255) as u32);
                noisy[pos] ^= err_val;
            }
        }
        assert!(!rs.is_dual_codeword(&noisy));

        let (decoded, recovered_err) = rs
            .decode_dual_berlekamp_welch(&noisy)
            .expect("Berlekamp-Welch must uniquely decode <= 4 errors on [12, 4, 9] C^perp");
        assert_eq!(decoded, dcw);
        for i in 0..12 {
            assert_eq!(decoded[i] ^ recovered_err[i], noisy[i]);
        }
    }
}

#[test]
fn test_quadratic_yz_isotropic_break_under_2ms() {
    let mut rng = SplitMix64::new(0x595A_4D51_2026_0112);

    // 1. Canonical underdetermined N >= n^2 regime: n = 10, k = 7, m = 16 -> N = 112 >= 100 = n^2!
    let mut total_elapsed_112 = std::time::Duration::ZERO;
    let trials = 10usize;
    for t in 0..trials {
        let inst = WhiteBoxYzInstance::random_quadratic(16, 10, 7, &mut rng);
        assert_eq!(inst.rs.num_bool_vars(), 112);

        let t0 = Instant::now();
        let rep = solve_yz_common_isotropic(&inst, 6);
        let elapsed = t0.elapsed();
        total_elapsed_112 += elapsed;

        assert!(rep.solved, "Failed to solve N=112 >= 100 quadratic YZ trial {t}");
        assert!(
            rep.isotropic_dim >= 10,
            "Expected isotropic_dim >= 10 when N=112 >= 100, got {}",
            rep.isotropic_dim
        );
        assert!(rep.truly_affine_on_subspace);
        let cw = rep.codeword.unwrap();
        assert!(inst.verify_codeword(&cw));
    }
    let avg_112_ms = (total_elapsed_112.as_secs_f64() * 1e3) / (trials as f64);
    println!(
        "[YZ Quadratic Break n=10, k=7, m=16 -> N=112 >= 100] 10/10 solved, avg = {:.3} ms",
        avg_112_ms
    );
    assert!(
        avg_112_ms < 2.0,
        "Expected < 2ms per N=112 quadratic YZ break, got {:.3} ms",
        avg_112_ms
    );

    // 2. Also test n = 12, k = 8, m = 16 -> N = 128 (with affine shift cosets u_0 + W)!
    let inst_128 = WhiteBoxYzInstance::random_quadratic(16, 12, 8, &mut rng);
    assert_eq!(inst_128.rs.num_bool_vars(), 128);
    let t0 = Instant::now();
    let rep_128 = solve_yz_common_isotropic(&inst_128, 8);
    let elapsed_128 = t0.elapsed();
    println!(
        "[YZ Quadratic Break n=12, k=8, m=16 -> N=128] solved = {}, iso_dim = {}, seeds = {}, elapsed = {:?} ({:.3} ms)",
        rep_128.solved,
        rep_128.isotropic_dim,
        rep_128.seeds_tried,
        elapsed_128,
        elapsed_128.as_secs_f64() * 1e3
    );
    assert!(rep_128.solved);
    assert!(inst_128.verify_codeword(rep_128.codeword.as_ref().unwrap()));
    assert!(elapsed_128.as_secs_f64() < 0.005);
}

#[test]
fn test_high_degree_inversion_yz_resists_isotropic_linearization() {
    let mut rng = SplitMix64::new(0x494E_5659_5A00_2026);

    // Test degree-(m-1) z^{2^m - 2} hashes at both m = 8 (deg 7, n = 10, k = 7 -> N = 56)
    // and m = 16 (deg 15, n = 10, k = 7 -> N = 112 >= 100 = n^2!)
    for (m, n, k) in [(8usize, 10usize, 7usize), (16usize, 10usize, 7usize)] {
        let inst = WhiteBoxYzInstance::random_inversion(m, n, k, &mut rng);
        let t0 = Instant::now();
        let rep = solve_yz_common_isotropic(&inst, 4);
        let elapsed = t0.elapsed();

        println!(
            "[YZ Inversion Resistance m={m} (deg {}), n={n}, k={k}, N={}] solved = {}, truly_affine = {}, iso_dim = {}, elapsed = {:.2} ms",
            m - 1,
            inst.rs.num_bool_vars(),
            rep.solved,
            rep.truly_affine_on_subspace,
            rep.isotropic_dim,
            elapsed.as_secs_f64() * 1e3
        );
        assert!(
            !rep.truly_affine_on_subspace,
            "Degree-{} z^{{2^m-2}} hash cannot be affine on a 2D+ subspace!",
            m - 1
        );
        assert!(
            !rep.solved,
            "Quadratic isotropic linearizer unexpectedly forged a degree-{} inversion witness!",
            m - 1
        );
    }
}
