//! Narrow verification suite for `pvp_core_rs::bgk_hlf` (Bravyi–Gosset–König `QNC^0` vs `NC^0`).

use pvp_core_rs::bgk_hlf::{
    GHZ_VALID_INPUTS, Hlf2DInstance, Nc0GridCircuit, StabilizerTableau,
    exhaustive_local_ghz_max_wins, find_clean_triple_and_refute, find_noninteracting_rectangle,
    star_grid_l, star3_hlf_instance, star3_kernel_vector, verify_ghz_quantum_exact,
};
use pvp_core_rs::common::{SplitMix64, gf2_dot_slice};

#[test]
fn test_ghz_exact_quantum_100pct_vs_classical_three_quarters() {
    let (min_win_prob, max_lose_amp) = verify_ghz_quantum_exact();
    assert!(
        (min_win_prob - 1.0).abs() < 1e-12,
        "Expected 100% GHZ quantum win prob, got {min_win_prob}"
    );
    assert!(
        max_lose_amp < 1e-12,
        "Expected 0 amplitude on all losing GHZ outcomes, got {max_lose_amp}"
    );
    assert_eq!(
        exhaustive_local_ghz_max_wins(),
        3,
        "Every local deterministic strategy must win at most 3/4 GHZ inputs"
    );
}

#[test]
fn test_stabilizer_cz_matches_h_cnot_h_and_ghz_tableau() {
    // 1. Verify direct CZ matches H · CNOT · H on arbitrary stabilizer states
    let mut rng1 = SplitMix64::new(0x1234_5678_9ABC_DEF0);
    let mut rng2 = SplitMix64::new(0x1234_5678_9ABC_DEF0);
    let n = 10;
    let mut t1 = StabilizerTableau::new(n);
    let mut t2 = StabilizerTableau::new(n);
    let mut gate_rng = SplitMix64::new(0xCAFE_BABE_0000_0001);
    for _ in 0..80 {
        let kind = gate_rng.next_usize(4);
        let a = gate_rng.next_usize(n);
        let b = (a + 1 + gate_rng.next_usize(n - 1)) % n;
        match kind {
            0 => {
                t1.h(a);
                t2.h(a);
            }
            1 => {
                t1.s(a);
                t2.s(a);
            }
            2 => {
                t1.cnot(a, b);
                t2.cnot(a, b);
            }
            _ => {
                t1.cz(a, b);
                t2.h(b);
                t2.cnot(a, b);
                t2.h(b);
            }
        }
    }
    let m1 = t1.measure_all_z(&mut rng1);
    let m2 = t2.measure_all_z(&mut rng2);
    assert_eq!(m1, m2, "Direct CZ must match H · CNOT · H identically");

    // 2. Verify 3-qubit GHZ Clifford strategy via StabilizerTableau across 1,000 shots per input
    let mut rng = SplitMix64::new(0x5EED_0003);
    for &(x0, x1, x2) in &GHZ_VALID_INPUTS {
        for _ in 0..1_000 {
            let mut tab = StabilizerTableau::new(3);
            tab.h(0);
            tab.cnot(0, 1);
            tab.cnot(0, 2);
            if x0 {
                tab.s_dag(0);
            }
            if x1 {
                tab.s_dag(1);
            }
            if x2 {
                tab.s_dag(2);
            }
            tab.h(0);
            tab.h(1);
            tab.h(2);
            let z = tab.measure_all_z(&mut rng);
            assert_eq!(z[0] ^ z[1] ^ z[2], x0 || x1 || x2);
        }
    }
}

#[test]
fn test_2d_hlf_qnc0_10000_random_instances_l3_to_l12() {
    let mut rng = SplitMix64::new(0x2D48_4C46_2018_0001);
    let mut total_instances = 0usize;
    let mut total_satisfied = 0usize;
    let mut nontrivial_kernel_instances = 0usize;

    // 1,000 random valid 2D-HLF instances for each L in 3..=12 => 10,000 instances total!
    for l in 3..=12 {
        for _ in 0..1_000 {
            let inst = Hlf2DInstance::random(l, &mut rng);
            let basis = inst.kernel_basis();
            if !basis.is_empty() {
                nontrivial_kernel_instances += 1;
                // Double-check q(y) is even and linear on pairs of kernel basis vectors
                if basis.len() >= 2 {
                    let y0 = &basis[0];
                    let y1 = &basis[1];
                    let y01: Vec<bool> = y0.iter().zip(y1.iter()).map(|(&a, &b)| a ^ b).collect();
                    assert!(inst.in_kernel(&y01));
                    assert_eq!(
                        inst.hidden_linear(&y01),
                        inst.hidden_linear(y0) ^ inst.hidden_linear(y1)
                    );
                }
            }
            let z = inst.sample_depth6_qnc0(&mut rng);
            total_instances += 1;
            if inst.verifies_solution_with_basis(&z, &basis) {
                total_satisfied += 1;
            }
        }
    }

    assert_eq!(total_instances, 10_000);
    assert_eq!(
        total_satisfied, 10_000,
        "Depth-6 2D-HLF QNC^0 circuit must achieve 100.0% satisfaction across all 10,000 instances"
    );
    assert!(
        nontrivial_kernel_instances > 5_000,
        "Expected majority of random 2D-HLF instances to have nontrivial kernel, got {nontrivial_kernel_instances}"
    );
}

#[test]
fn test_3quadrant_star_embedding_and_qnc0_exact_satisfaction() {
    let mut rng = SplitMix64::new(0x57A8_3333_0001);
    for m in 1..=3 {
        let q0 = (0, m - 1);
        let q1 = (m - 1, 0);
        let q2 = (m - 1, m - 1);
        for &(x0, x1, x2) in &GHZ_VALID_INPUTS {
            let inst = star3_hlf_instance(m, q0, q1, q2, x0, x1, x2);
            let y = star3_kernel_vector(m, q0, q1, q2, x0, x1, x2);
            assert!(inst.in_kernel(&y), "star3_kernel_vector must lie in ker(A)");
            assert_eq!(
                inst.hidden_linear(&y),
                x0 || x1 || x2,
                "hidden linear value must equal GHZ target"
            );
            for _ in 0..25 {
                let z = inst.sample_depth6_qnc0(&mut rng);
                assert_eq!(gf2_dot_slice(&z, &y), x0 || x1 || x2);
                assert!(inst.verifies_solution(&z));
            }
        }
    }
}

#[test]
fn test_constructive_nc0_refuter_and_noninteracting_rectangle() {
    let mut rng = SplitMix64::new(0xC1A5_51CA_1000_0007);

    // Test non-geometric depth-1 (K=2), depth-2 (K=4), and depth-3 (K=8) NC^0 circuits!
    for &(depth, m) in &[(1usize, 3usize), (2usize, 5usize), (3usize, 7usize)] {
        let l = star_grid_l(m);
        for trial in 0..5 {
            let circ = Nc0GridCircuit::random_nongeometric(l, depth, &mut rng);
            let witness = find_clean_triple_and_refute(&circ, m, &mut rng).unwrap_or_else(|| {
                panic!("Expected constructive refutation for depth={depth}, m={m}, trial={trial}")
            });
            assert!(
                witness.classical_wins_out_of_4 <= 3,
                "Clean star forces ≤ 3/4 classical wins, got {}",
                witness.classical_wins_out_of_4
            );
            assert_ne!(
                witness.classical_dot, witness.target_linear,
                "Refutation witness must exhibit an exact failing GHZ query"
            );
            assert!(
                witness.quantum_verifies,
                "Depth-6 QNC^0 circuit must succeed on the exact instance where NC^0 fails"
            );

            // Also verify the BGK pair-spread non-interacting rectangle finder on the same circuit
            let rect = find_noninteracting_rectangle(&circ).expect("Expected non-interacting rectangle");
            let (a, b, c) = rect;
            assert!(a != b && a != c && b != c);
            let ia = a.0 * l + a.1;
            let ib = b.0 * l + b.1;
            let ic = c.0 * l + c.1;
            for cone in &circ.diag_cones {
                let hits = usize::from(cone.contains(&ia))
                    + usize::from(cone.contains(&ib))
                    + usize::from(cone.contains(&ic));
                assert!(hits <= 1, "No output light cone may contain two corners of the clean rectangle");
            }
        }
    }
}
