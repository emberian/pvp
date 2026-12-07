//! Spectral, Exhaustive Subset, Multi-Round Sequential Contraction, and
//! End-to-End LMT00 Phase-Kickback Catalytic Tests for Prime-Dimension Kloosterman Scramblers.

use pvp_core_rs::extremal_forr_crypt::SplitMix64;
use pvp_core_rs::prime_kloosterman_qsvt::{
    adversarial_chain_bad_set, adversarial_dense_chain_bad_set, build_alternating_family,
    dense_chain_op_norm_and_vec, exhaustive_gf32_2planes, exhaustive_global_max_subset_chain,
    exhaustive_global_max_subset_single, haar_random_orthogonal_dense,
    multiplicative_subgroup_mask, parallel_pure_shift_residual_norm,
    sequential_chain_op_norm_and_vec, simulate_phase_kickback_cascade_epr,
    simulate_phase_kickback_cascade_pure, unconstrained_residual_op_norm_and_vec,
    verify_prime_field_inversion, ConcreteLmt00Instance, PhaseModulation,
    PrimeKloostermanUnitary,
};
use pvp_core_rs::psap_kloosterman_frontier::{
    build_affine_subspace_mask, subfield_annihilator_mask,
};

#[test]
fn test_prime_fields_and_unitary_orthogonality() {
    for &deg in &[4usize, 5, 7, 11, 13] {
        assert!(
            verify_prime_field_inversion(deg),
            "GF(2^{}) primitive polynomial or inversion bijection failed",
            deg
        );
    }

    // Verify exact orthogonality (W^T W = I) and max entry bounds on p = 5, 7, 11, 13.
    println!("\n=== Prime-p Kloosterman Entry Amplitude Bounds ===");
    println!("p   | N    | Weil (1+2sqrtN)/N | Pure(off) | SemiBent | Cubic(x^3) | Deg3(x^7) | SB+Cubic");
    for &p in &[5usize, 7, 11, 13] {
        let dim = 1usize << p;
        let full = p <= 7;
        let weil_exact = (1.0 + 2.0 * (dim as f64).sqrt()) / (dim as f64);
        let u_pure = PrimeKloostermanUnitary::build(p, PhaseModulation::PureTrace { alpha: 1 });
        let u_sb =
            PrimeKloostermanUnitary::build(p, PhaseModulation::SemiBent { alpha: 1, rot: 0 });
        let u_cub = PrimeKloostermanUnitary::build(
            p,
            PhaseModulation::CubicTrace { alpha: 1, beta: 2 },
        );
        let u_d3 = PrimeKloostermanUnitary::build(
            p,
            PhaseModulation::Deg3Trace { alpha: 1, beta: 2 },
        );
        let u_sbc =
            PrimeKloostermanUnitary::build(p, PhaseModulation::SemiBentCubic { alpha: 1, rot: 0 });

        // Orthogonality check on deterministic test vector.
        let mut rng = SplitMix64::new(0x1337_0000 + p as u64);
        let mut v: Vec<f64> = (0..dim)
            .map(|_| ((rng.next_u64() >> 11) as f64) / ((1u64 << 53) as f64) - 0.5)
            .collect();
        let nv = v.iter().map(|&x| x * x).sum::<f64>().sqrt();
        for x in &mut v {
            *x /= nv;
        }
        let mut mid = vec![0.0f64; dim];
        let mut back = vec![0.0f64; dim];
        for u in [&u_pure, &u_sb, &u_cub, &u_d3, &u_sbc] {
            u.apply(&v, &mut mid);
            u.apply_transpose(&mid, &mut back);
            let err = v
                .iter()
                .zip(back.iter())
                .map(|(&a, &b)| (a - b).abs())
                .fold(0.0f64, f64::max);
            assert!(err < 1e-12, "orthogonality failed for p={}", p);
        }

        let (_, off_pure) = u_pure.max_entry_amplitude(full);
        let (all_sb, _) = u_sb.max_entry_amplitude(full);
        let (all_cub, _) = u_cub.max_entry_amplitude(full);
        let (all_d3, _) = u_d3.max_entry_amplitude(full);
        let (all_sbc, _) = u_sbc.max_entry_amplitude(full);

        assert!(
            off_pure <= weil_exact + 1e-12,
            "Exact odd-p Weil bound violated at p={}: {} > {}",
            p,
            off_pure,
            weil_exact
        );
        assert!(all_sb < 0.99, "SemiBent has unit spike at p={}", p);
        assert!(all_cub < 0.99, "CubicTrace has unit spike at p={}", p);

        println!(
            "{:<3} | {:<4} | {:<17.4} | {:<9.4} | {:<8.4} | {:<10.4} | {:<9.4} | {:<8.4}",
            p, dim, weil_exact, off_pure, all_sb, all_cub, all_d3, all_sbc
        );
    }
}

#[test]
fn test_p5_exhaustive_global_worst_case_subsets() {
    let p = 5usize;
    let dim = 32usize;

    let u_cliff_h = PrimeKloostermanUnitary::build(p, PhaseModulation::CliffordHadamard);
    let u_cliff_hi = PrimeKloostermanUnitary::build(p, PhaseModulation::CliffordHadamardTensorI);
    let u_pure = PrimeKloostermanUnitary::build(p, PhaseModulation::PureTrace { alpha: 1 });
    let u_sb0 = PrimeKloostermanUnitary::build(p, PhaseModulation::SemiBent { alpha: 0, rot: 0 });
    let u_sb1 = PrimeKloostermanUnitary::build(p, PhaseModulation::SemiBent { alpha: 1, rot: 0 });
    let u_cub = PrimeKloostermanUnitary::build(p, PhaseModulation::CubicTrace { alpha: 1, beta: 0 });
    let u_d3 = PrimeKloostermanUnitary::build(p, PhaseModulation::Deg3Trace { alpha: 1, beta: 0 });

    let d_cliff_h = u_cliff_h.to_dense();
    let d_cliff_hi = u_cliff_hi.to_dense();
    let d_pure = u_pure.to_dense();
    let d_sb0 = u_sb0.to_dense();
    let d_sb1 = u_sb1.to_dense();
    let d_cub = u_cub.to_dense();
    let d_d3 = u_d3.to_dense();

    println!("\n=== p = 5 (N = 32) Exact Linear & Affine 2-Plane Maxima (155 linear / 1240 affine) ===");
    for (name, mat) in [
        ("Clifford H^5", &d_cliff_h),
        ("Clifford H^4 x I", &d_cliff_hi),
        ("Pure(alpha=1)", &d_pure),
        ("SemiBent(a=0,r=0)", &d_sb0),
        ("SemiBent(a=1,r=0)", &d_sb1),
        ("Cubic(a=1,b=0)", &d_cub),
        ("Deg3(a=1,b=0)", &d_d3),
    ] {
        let (max_lin, max_aff, worst_aff) = exhaustive_gf32_2planes(mat);
        println!(
            "{:<18} | max_lin2 = {:.6} (sq={:.6}) | max_aff2 = {:.6} (sq={:.6}) | worst={:?}",
            name,
            max_lin,
            max_lin * max_lin,
            max_aff,
            max_aff * max_aff,
            worst_aff
        );
    }

    println!("\n=== p = 5 (N = 32) EXHAUSTIVE GLOBAL SUPREMUM Over ALL C(32, k) Subsets ===");
    println!("k | C(32,k) | H^4 x I | H^5    | Pure(1)| SB(0,0)| SB(1,0)| Cubic  | Deg3");
    for k in 2..=6 {
        let r_hi = exhaustive_global_max_subset_single(&d_cliff_hi, dim, k);
        let r_h = exhaustive_global_max_subset_single(&d_cliff_h, dim, k);
        let r_pure = exhaustive_global_max_subset_single(&d_pure, dim, k);
        let r_sb0 = exhaustive_global_max_subset_single(&d_sb0, dim, k);
        let r_sb1 = exhaustive_global_max_subset_single(&d_sb1, dim, k);
        let r_cub = exhaustive_global_max_subset_single(&d_cub, dim, k);
        let r_d3 = exhaustive_global_max_subset_single(&d_d3, dim, k);
        println!(
            "{} | {:<7} | {:.4}  | {:.4} | {:.4} | {:.4} | {:.4} | {:.4} | {:.4}",
            k,
            r_sb1.total_subsets,
            r_hi.max_op_norm,
            r_h.max_op_norm,
            r_pure.max_op_norm,
            r_sb0.max_op_norm,
            r_sb1.max_op_norm,
            r_cub.max_op_norm,
            r_d3.max_op_norm
        );
        if k == 4 {
            // Clifford H^4 x I hits 1.0000 already at k = 4 (Lagrangian 2-plane);
            // subfield-free modulated prime-5 Kloosterman stays strictly below 1 over ALL 35,960 subsets.
            assert!(r_hi.max_op_norm > 0.9999);
            assert!(r_sb0.max_op_norm < 0.95);
            assert!(r_sb1.max_op_norm < 0.95);
            assert!(r_cub.max_op_norm < 0.95);
        }
    }

    // Exhaustive global supremum of 2-step and 3-step alternating sequential products at p = 5.
    let fam_sb = build_alternating_family(5, "semibent");
    let fam_cub = build_alternating_family(5, "cubic");
    let fam_pure = build_alternating_family(5, "pure");
    let d_sb_chain2: Vec<Vec<f64>> = fam_sb[0..2].iter().map(|u| u.to_dense()).collect();
    let d_sb_chain3: Vec<Vec<f64>> = fam_sb[0..3].iter().map(|u| u.to_dense()).collect();
    let d_cub_chain2: Vec<Vec<f64>> = fam_cub[0..2].iter().map(|u| u.to_dense()).collect();
    let d_cub_chain3: Vec<Vec<f64>> = fam_cub[0..3].iter().map(|u| u.to_dense()).collect();
    let d_pure_chain2: Vec<Vec<f64>> = fam_pure[0..2].iter().map(|u| u.to_dense()).collect();

    println!("\n=== p = 5 EXHAUSTIVE GLOBAL SUPREMUM of m-Step Sequential Product ||prod (Pi_B K_j Pi_B)||^{{1/m}} ===");
    for k in 2..=5 {
        let c2_sb = exhaustive_global_max_subset_chain(&d_sb_chain2, dim, k);
        let c2_cub = exhaustive_global_max_subset_chain(&d_cub_chain2, dim, k);
        let c2_pure = exhaustive_global_max_subset_chain(&d_pure_chain2, dim, k);
        println!(
            "k={} (delta={:.4}) | 2-step SB={:.4} (set={:?}) | 2-step Cubic={:.4} | 2-step Pure={:.4}",
            k,
            (k as f64) / 32.0,
            c2_sb.max_op_norm,
            c2_sb.argmax_subset,
            c2_cub.max_op_norm,
            c2_pure.max_op_norm
        );
        if k <= 4 {
            assert!(c2_sb.max_op_norm < 0.85);
            assert!(c2_cub.max_op_norm < 0.85);
        }
    }
    let c3_sb_k4 = exhaustive_global_max_subset_chain(&d_sb_chain3, dim, 4);
    let c3_cub_k4 = exhaustive_global_max_subset_chain(&d_cub_chain3, dim, 4);
    println!(
        "k=4 (delta=1/8)    | 3-step SB={:.4} (raw={:.4}, set={:?}) | 3-step Cubic={:.4} (raw={:.4})",
        c3_sb_k4.max_op_norm,
        c3_sb_k4.max_op_norm.powi(3),
        c3_sb_k4.argmax_subset,
        c3_cub_k4.max_op_norm,
        c3_cub_k4.max_op_norm.powi(3)
    );
    assert!(c3_sb_k4.max_op_norm < 0.78);
    assert!(c3_cub_k4.max_op_norm < 0.78);
}

#[test]
fn test_prime_scaling_adversarial_sequential_decay() {
    println!("\n=== Prime Scaling (p in {{5, 7, 11, 13}}): Single vs. p-Step Alternating Sequential Product ===");
    println!(
        "p  | delta | |B|  | Haar MP | Adv1(SB) | p-Step(on B1*)^{{1/p}} | JointAdv(p-Step SB)^{{1/p}} | JointAdv(p-Step Cubic)^{{1/p}} | Raw p-Step Norm"
    );

    for &p in &[5usize, 7, 11, 13] {
        let dim = 1usize << p;
        let fam_sb = build_alternating_family(p, "semibent");
        let fam_cub = build_alternating_family(p, "cubic");
        let refs_sb: Vec<&PrimeKloostermanUnitary> = fam_sb.iter().collect();
        let refs_cub: Vec<&PrimeKloostermanUnitary> = fam_cub.iter().collect();

        let denoms: &[usize] = match p {
            5 => &[8],
            7 => &[8, 16, 32],
            11 => &[8, 16, 32, 64],
            13 => &[16, 32, 64],
            _ => &[8],
        };
        let (restarts, rounds, swaps) = match p {
            5 => (8, 12, 32),
            7 => (6, 12, 24),
            11 => (4, 10, 0),
            13 => (3, 8, 0),
            _ => (3, 8, 0),
        };

        for &den in denoms {
            let k = (dim / den).max(2);
            let delta = (k as f64) / (dim as f64);
            let haar_mp = 2.0 * (delta * (1.0 - delta)).sqrt();

            // 1. Adversary optimizing against single K_0.
            let (b1_mask, adv1_sb) =
                adversarial_chain_bad_set(&refs_sb[0..1], k, restarts, rounds, swaps, 0x1000 + p as u64 + den as u64);

            // 2. Evaluate full p-step alternating chain on B1*.
            let (p_on_b1_raw, _) = sequential_chain_op_norm_and_vec(&refs_sb, &b1_mask, 28);
            let p_on_b1_root = p_on_b1_raw.powf(1.0 / (p as f64));

            // 3. TRUE JOINT ADVERSARY optimizing B directly against the entire p-step alternating chain.
            let (_, joint_sb_raw) =
                adversarial_chain_bad_set(&refs_sb, k, restarts, rounds, swaps, 0x2000 + p as u64 + den as u64);
            let joint_sb_root = joint_sb_raw.powf(1.0 / (p as f64));

            let (_, joint_cub_raw) =
                adversarial_chain_bad_set(&refs_cub, k, restarts, rounds, swaps, 0x3000 + p as u64 + den as u64);
            let joint_cub_root = joint_cub_raw.powf(1.0 / (p as f64));

            println!(
                "{:<2} | 1/{:<3} | {:<4} | {:.4}  | {:.4}   | {:.4}                | {:.4}                    | {:.4}                       | {:.3e}",
                p, den, k, haar_mp, adv1_sb, p_on_b1_root, joint_sb_root, joint_cub_root, joint_sb_raw
            );

            // Even under direct joint multi-layer adversarial optimization, per-round rate stays strictly bounded below 1.
            assert!(
                joint_sb_root < 0.92,
                "Joint adversarial p-step SB rate too high at p={}, delta=1/{}: {}",
                p,
                den,
                joint_sb_root
            );
            assert!(
                joint_cub_root < 0.92,
                "Joint adversarial p-step Cubic rate too high at p={}, delta=1/{}: {}",
                p,
                den,
                joint_cub_root
            );
        }
    }
}

#[test]
fn test_lmt00_heavy_tail_end_to_end_phase_kickback_cascade() {
    println!("\n=== End-to-End Quantum Catalytic Phase-Kickback Cascade on Concrete LMT00 Heavy-Tail Instances ===");
    println!("p  | |B|/N   | rounds | clean_q | f=0_err  | worst_psi p_err | worst_psi F | EPR p_err  | EPR F_EPR  | ||R_m||_op");

    for &(p, den) in &[(5usize, 8usize), (7, 16), (11, 32)] {
        let inst = ConcreteLmt00Instance::build_heavy_tail(p, 0x5eed_cafe ^ (p as u64), den, true);
        let fam = build_alternating_family(p, "semibent");
        let round_schedule: &[usize] = match p {
            5 => &[1, 2, 4, 6, 10],
            7 => &[1, 2, 4, 7, 10],
            11 => &[1, 3, 6, 11],
            _ => &[1, 3],
        };

        for &m in round_schedule {
            let chain: Vec<&PrimeKloostermanUnitary> =
                (0..m).map(|j| &fam[j % p]).collect();

            // Exact worst-case initial catalyst state `v_worst = argmax ||R_m |psi>||_2`.
            let (rm_op_norm, v_worst) =
                unconstrained_residual_op_norm_and_vec(&chain, &inst.bad_mask, 32);

            let res_no = simulate_phase_kickback_cascade_pure(&chain, &inst.bad_mask, false, &v_worst);
            let res_yes = simulate_phase_kickback_cascade_pure(&chain, &inst.bad_mask, true, &v_worst);

            // Check one-sided zero error on f(x) = 0 and the analytical identity on f(x) = 1.
            assert!(
                res_no.state_l2_error < 1e-12,
                "f(x)=0 must have zero catalyst error, got {}",
                res_no.state_l2_error
            );
            assert!(
                res_yes.analytical_mismatch < 1e-11,
                "analytical identity ||R_m psi||^2 = p_err mismatch: {}",
                res_yes.analytical_mismatch
            );
            assert!(
                (res_yes.wrong_answer_prob - rm_op_norm * rm_op_norm).abs() < 1e-6,
                "worst-case psi p_err should match ||R_m||_op^2"
            );

            let (epr_err, f_epr, epr_mismatch) =
                simulate_phase_kickback_cascade_epr(&chain, &inst.bad_mask, true);
            assert!(epr_mismatch < 1e-11);

            println!(
                "{:<2} | {:>2}/{:<4} | {:<6} | {:<7} | {:.2e} | {:.6}        | {:.6}    | {:.6}   | {:.6}   | {:.6}",
                p,
                inst.bad_count,
                inst.c_dim,
                m,
                res_yes.clean_ancilla_qubits,
                res_no.state_l2_error,
                res_yes.wrong_answer_prob,
                res_yes.joint_fidelity,
                epr_err,
                f_epr,
                rm_op_norm
            );

            // Verify high EPR restoration fidelity and low worst-case error at full round depth.
            if m >= p {
                assert!(f_epr > 0.999, "EPR fidelity should exceed 0.999 at m >= p");
                assert!(
                    res_yes.joint_fidelity > 0.99,
                    "worst-case pure fidelity should exceed 0.99 at m >= p"
                );
            }
        }
    }
}

#[test]
fn test_structured_obstructions_haar_and_cancellation_contrast() {
    println!("\n=== Structured Obstructions, Cancellation Contrast, Multiplicative Subgroups, & Haar Baseline ===");

    // 1. Composite c = 4 subfield trap (F_4^perp) vs prime p = 5 subfield-free semi-bent.
    let sub4 = subfield_annihilator_mask(4);
    let pure4_fam = build_alternating_family(4, "pure");
    let c4_trap_max = pure4_fam
        .iter()
        .map(|u| sequential_chain_op_norm_and_vec(&[u], &sub4, 16).0)
        .fold(0.0f64, f64::max);
    println!("Composite c=4 F_4^perp single pure Kloosterman max norm: {:.6}", c4_trap_max);
    assert!((c4_trap_max - 1.0).abs() < 1e-9);

    // 2. Algebraic cancellation contrast at p = 7 (N = 128):
    // Parallel pure shifts W_j = W_{alpha_j} have W_j W_{j-1}^T = X_{t_j ^ t_{j-1}}, so on any
    // affine subspace B containing the shift span (dim = 4, density 1/8) spanned by {t_0 ^ t_j},
    // the non-cumulative parallel residual gets stuck at exact 1.0000, whereas the cumulative
    // walk Pi_B K_4 Pi_B ... Pi_B K_1 Pi_B contracts exponentially on the EXACT same subspace B.
    let pure7 = build_alternating_family(7, "pure");
    let sb7 = build_alternating_family(7, "semibent");
    let t0 = pure7[0].trace_shift_u.unwrap();
    let basis_diff: Vec<u64> = (1..=4)
        .map(|j| (t0 ^ pure7[j].trace_shift_u.unwrap()) as u64)
        .collect();
    let trap_subspace = build_affine_subspace_mask(7, t0 as u64, &basis_diff);
    let par_norm = parallel_pure_shift_residual_norm(&pure7[0..5], &trap_subspace);
    let cum_pure_refs: Vec<&PrimeKloostermanUnitary> = pure7[0..5].iter().collect();
    let cum_sb_refs: Vec<&PrimeKloostermanUnitary> = sb7[0..5].iter().collect();
    let (cum_pure_norm, _) = sequential_chain_op_norm_and_vec(&cum_pure_refs, &trap_subspace, 28);
    let (cum_sb_norm, _) = sequential_chain_op_norm_and_vec(&cum_sb_refs, &trap_subspace, 28);
    println!(
        "p=7 Cancellation Contrast (4-plane, |B|=16, delta=1/8, m=5): Parallel Pure={:.4} vs Cumulative Pure={:.4} (root {:.4}) vs Cumulative SB={:.4} (root {:.4})",
        par_norm,
        cum_pure_norm,
        cum_pure_norm.powf(0.2),
        cum_sb_norm,
        cum_sb_norm.powf(0.2)
    );
    assert!((par_norm - 1.0).abs() < 1e-9, "Parallel pure shifts should cancel to norm 1 on shift-span coset");
    assert!(cum_pure_norm < 0.15, "Cumulative pure walk should crush shift-span coset");
    assert!(cum_sb_norm < 0.05, "Cumulative semi-bent walk should crush shift-span coset");

    // 3. Prime p = 11 composite Mersenne order 2^{11} - 1 = 23 * 89:
    // Test multiplicative subgroups H_89 union {0} and H_23 union {0} (closed under inversion).
    let h89 = multiplicative_subgroup_mask(11, 89);
    let h23 = multiplicative_subgroup_mask(11, 23);
    let pure11 = build_alternating_family(11, "pure");
    let sb11 = build_alternating_family(11, "semibent");
    let cub11 = build_alternating_family(11, "cubic");
    let refs_p11: Vec<&PrimeKloostermanUnitary> = pure11.iter().collect();
    let refs_sb11: Vec<&PrimeKloostermanUnitary> = sb11.iter().collect();
    let refs_c11: Vec<&PrimeKloostermanUnitary> = cub11.iter().collect();

    for (label, mask) in [("H_89+{0} (|B|=90, d=0.044)", &h89), ("H_23+{0} (|B|=24, d=0.012)", &h23)] {
        let s1_pure = sequential_chain_op_norm_and_vec(&refs_p11[0..1], mask, 24).0;
        let s1_sb = sequential_chain_op_norm_and_vec(&refs_sb11[0..1], mask, 24).0;
        let s1_cub = sequential_chain_op_norm_and_vec(&refs_c11[0..1], mask, 24).0;
        let p11_pure = sequential_chain_op_norm_and_vec(&refs_p11, mask, 24).0.powf(1.0 / 11.0);
        let p11_sb = sequential_chain_op_norm_and_vec(&refs_sb11, mask, 24).0.powf(1.0 / 11.0);
        let p11_cub = sequential_chain_op_norm_and_vec(&refs_c11, mask, 24).0.powf(1.0 / 11.0);
        println!(
            "p=11 Mult Subgroup {:<26} | 1-step (P/SB/C)=({:.4}/{:.4}/{:.4}) | 11-step^{{1/11}} (P/SB/C)=({:.4}/{:.4}/{:.4})",
            label, s1_pure, s1_sb, s1_cub, p11_pure, p11_sb, p11_cub
        );
        assert!(p11_sb < 0.30);
        assert!(p11_cub < 0.30);
    }

    // 4. Repeated single fixed unitary (Pi_B K_0 Pi_B)^p vs Alternating p-step vs Haar-Random O(N) at p = 5, 7.
    println!("\n=== Repeated Fixed K_0^p vs Alternating p-Step vs Haar-Random O(N) (Joint Adversarial) ===");
    for &(p, den) in &[(5usize, 8usize), (7, 8), (7, 16)] {
        let dim = 1usize << p;
        let k = dim / den;
        let sb_fam = build_alternating_family(p, "semibent");
        let rep_refs: Vec<&PrimeKloostermanUnitary> = vec![&sb_fam[0]; p];
        let alt_refs: Vec<&PrimeKloostermanUnitary> = sb_fam.iter().collect();
        let (_, rep_raw) = adversarial_chain_bad_set(&rep_refs, k, 6, 12, 16, 0x8000 + p as u64 + den as u64);
        let (_, alt_raw) = adversarial_chain_bad_set(&alt_refs, k, 6, 12, 16, 0x9000 + p as u64 + den as u64);

        // Haar-random orthogonal comparison: 1 Haar matrix repeated vs p independent Haar matrices.
        let haar_chain: Vec<Vec<f64>> = (0..p)
            .map(|j| haar_random_orthogonal_dense(dim, 0xa000 + (p as u64) * 100 + j as u64))
            .collect();
        let (_, haar1_adv) = adversarial_dense_chain_bad_set(&haar_chain[0..1], dim, k, 6, 12, 0xb000 + p as u64);
        let (_, haar_p_raw) = adversarial_dense_chain_bad_set(&haar_chain, dim, k, 6, 12, 0xc000 + p as u64);

        let inv_p = 1.0 / (p as f64);
        println!(
            "p={}, delta=1/{:<2} (sqrt(d)={:.4}) | Rep-Fixed K_0^p={:.4} | Alt p-Step SB={:.4} | Haar 1-Step Adv={:.4} | Haar p-Step Indep={:.4}",
            p,
            den,
            (1.0 / (den as f64)).sqrt(),
            rep_raw.powf(inv_p),
            alt_raw.powf(inv_p),
            haar1_adv,
            haar_p_raw.powf(inv_p)
        );
        // Check that dense_chain_op_norm_and_vec matches Lanczos on a concrete subset.
        let mut sample_mask = vec![false; dim];
        for i in 0..k {
            sample_mask[i] = true;
        }
        let d_alt: Vec<Vec<f64>> = sb_fam.iter().map(|u| u.to_dense()).collect();
        let (dn, _) = dense_chain_op_norm_and_vec(&d_alt, &sample_mask, 24);
        let (ln, _) = sequential_chain_op_norm_and_vec(&alt_refs, &sample_mask, 32);
        assert!((dn - ln).abs() < 1e-8, "dense vs Lanczos mismatch: {} vs {}", dn, ln);
    }

    // 5. Inspect integer scaling of 32 * W on p = 5 for Lean mechanization choice.
    for (name, kind) in [
        ("Pure(1)", PhaseModulation::PureTrace { alpha: 1 }),
        ("SemiBent(0,0)", PhaseModulation::SemiBent { alpha: 0, rot: 0 }),
        ("Cubic(1,0)", PhaseModulation::CubicTrace { alpha: 1, beta: 0 }),
    ] {
        let u = PrimeKloostermanUnitary::build(5, kind);
        let mat = u.to_dense();
        let mut g: i64 = 0;
        let mut max_int: i64 = 0;
        for &val in &mat {
            let iv = (val * 32.0).round() as i64;
            assert!((val * 32.0 - (iv as f64)).abs() < 1e-9);
            g = gcd_i64(g, iv.abs());
            max_int = max_int.max(iv.abs());
        }
        println!("p=5 integer scale (32*W) for {:<15}: gcd = {}, max |32*W| = {}, max |(32*W)/gcd| = {}", name, g, max_int, max_int / g);
    }
}

fn gcd_i64(mut a: i64, mut b: i64) -> i64 {
    while b != 0 {
        let t = a % b;
        a = b;
        b = t;
    }
    a
}

