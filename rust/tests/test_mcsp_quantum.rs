use pvp_core_rs::mcsp_quantum::{
    anf_u8, anf_u16, compare_classical_vs_quantum_catalytic_2wire, compute_n3_antichecker_report,
    eval_quantum_catalytic_anf_mat4, mat4_x_kron_id, oracle_perm16_of_tt3, perm16_is_odd,
    synthesize_n3_all_256, synthesize_n4_65536_up_to_depth_6,
};
use std::time::Instant;

#[test]
fn test_n3_full_256_reversible_and_catalytic_separations() {
    let t0 = Instant::now();
    let rep = synthesize_n3_all_256();
    let elapsed = t0.elapsed();

    // 1. All 256 3-bit functions are reached on 4 wires (`|x, 0> -> |*, f(x)>`):
    let sum_hist: usize = rep.output_wire_size_hist.iter().sum();
    assert_eq!(sum_hist, 256);
    assert_eq!(rep.output_wire_min_size[0x00], 0); // const 0
    assert_eq!(rep.output_wire_min_size[0xFF], 1); // const 1 (`X(3)`)
    assert_eq!(rep.output_wire_min_size[0xAA], 1); // `x0` (`CNOT(0, 3)`)
    assert_eq!(rep.output_wire_min_size[0x88], 1); // `x0 & x1` (`Toffoli(0, 1, 3)`)
    assert_eq!(rep.output_wire_min_size[0x80], 3); // `x0 & x1 & x2` (`[CCX(0,1,3), CCX(2,3,0), CCX(0,1,3)]`)

    // 2. Clean 4-wire oracle (`|x, b> -> |x, b ^ f(x)>`, `Perm(16)`):
    //    EXACTLY the 128 odd-weight functions have odd parity (`∉ A_{16}`) and are `None` (`infinity`)!
    let mut even_count = 0usize;
    let mut even_within_8 = 0usize;
    let mut odd_count = 0usize;
    for tt in 0..=255u8 {
        let p = oracle_perm16_of_tt3(tt);
        let is_odd = perm16_is_odd(p);
        assert_eq!(is_odd, (tt.count_ones() & 1) == 1);
        if is_odd {
            odd_count += 1;
            assert_eq!(rep.clean_4wire_oracle_size[tt as usize], None);
        } else {
            even_count += 1;
            if rep.clean_4wire_oracle_size[tt as usize].is_some() {
                even_within_8 += 1;
            }
        }
    }
    assert_eq!(even_count, 128);
    assert_eq!(odd_count, 128);
    assert_eq!(rep.clean_4wire_oracle_size[0xE8], Some(3)); // `MAJ_3` (`wt = 4`, 3 Toffolis!)
    assert!(even_within_8 >= 64);

    // 3. `+1` Dirty/Catalytic Wire (`5` wires, `|x, b, tau> -> |x, b ^ f(x), tau>`):
    //    `AND_3` (`0x80`, wt = 1) is `None` (`infinity`) on 4 wires and drops to `<= 4` gates on 5 wires!
    assert_eq!(rep.clean_4wire_oracle_size[0x80], None);
    assert!(rep.catalytic_5wire_oracle_size[0x80] <= 4);

    println!(
        "[n=3] elapsed={:?}, output_wire_hist={:?}, even_within_8={}/128, AND_3_out_size={}, AND_3_cat5_size={}",
        elapsed,
        rep.output_wire_size_hist,
        even_within_8,
        rep.output_wire_min_size[0x80],
        rep.catalytic_5wire_oracle_size[0x80]
    );
    assert!(elapsed.as_millis() < 50, "n=3 synthesis took {:?}", elapsed);
}

#[test]
fn test_n4_65536_bit_sliced_depth_6_under_50ms() {
    let t0 = Instant::now();
    let prof = synthesize_n4_65536_up_to_depth_6();
    let elapsed = t0.elapsed();

    assert_eq!(prof.exact_hist_0_to_6, [1, 11, 67, 472, 3370, 16_307, 33_954]);
    assert_eq!(prof.total_covered_le6, 54_182);
    assert_eq!(prof.min_size_le6[0x8000], 6); // `AND_4` on 5 wires (`0` extra ancillas) takes exactly 6 gates!

    // `AND_4` (`0x8000` = `x0 & x1 & x2 & x3`) on 5 wires (`|x, 0> -> |*, f(x)>`):
    // `[CCX(0,1,4), CCX(2,3,1)? -> CCX(0,1,2)?]` — check `AND_4` is synthesized by depth <= 4!
    // Wait: `CCX(0,1,4)` sets `w4 = x0 x1`; we can overwrite input wires when garbage is allowed:
    // `[CCX(0,1,2)?]` No, `CCX(0,1,2)` sets `w2 = x2 ^ x0x1`, not `x0x1`! With wire 4 starting at 0:
    // `[CCX(0,1,4), ...]` needs another clean wire OR 3 gates? Let's inspect `prof.min_size_le6[0x8000]`!
    println!(
        "[n=4] elapsed={:?}, hist_0..=6={:?}, total_covered_le6={}/65536, AND_4_size={}",
        elapsed, prof.exact_hist_0_to_6, prof.total_covered_le6, prof.min_size_le6[0x8000]
    );
    assert!(
        elapsed.as_millis() < 50,
        "n=4 depth-6 synthesis exceeded 50ms: {:?}",
        elapsed
    );
}

#[test]
fn test_quantum_vs_classical_2wire_catalytic_separation_and_dyadic_verification() {
    let t0 = Instant::now();
    let cat = compare_classical_vs_quantum_catalytic_2wire();
    let elapsed = t0.elapsed();

    // Classical 2-wire `S_4` reaches strictly the `2^(n+1)` affine functions (`16` for n=3, `32` for n=4),
    // whereas Quantum 2-wire `O(4, Z[1/sqrt(2)])` reaches 100% (`256/256` and `65536/65536`)!
    assert_eq!(cat.n3_classical_reachable_count, 16);
    assert_eq!(cat.n3_quantum_reachable_count, 256);
    assert_eq!(cat.n4_classical_reachable_count, 32);
    assert_eq!(cat.n4_quantum_reachable_count, 65_536);

    // Exhaustively verify exact `4 x 4` `Z[1/sqrt(2)]` matrix equality `W(x) == X^{f(x)} (x) I_2`
    // across ALL 256 `n = 3` Boolean functions and ALL 8 inputs `x in 0..8`!
    for tt in 0..=255u8 {
        let anf = anf_u8(tt) as u16;
        for x in 0..8u8 {
            let fx = ((tt >> x) & 1) != 0;
            let mat = eval_quantum_catalytic_anf_mat4(3, anf, x);
            assert_eq!(
                mat,
                mat4_x_kron_id(fx),
                "Quantum catalytic restoration failed at n=3 tt=0x{tt:02x} x={x}"
            );
        }
    }

    // Verify concrete `n = 4` non-affine winning separations (`AND_4 = 0x8000`, `MAJ_4 / Th_4^3`, bent `x0x1 ^ x2x3 = 0x7888`!):
    let bent4_tt: u16 = (0..16u16)
        .map(|x| {
            let b = ((x & 1) & ((x >> 1) & 1)) ^ (((x >> 2) & 1) & ((x >> 3) & 1));
            b << x
        })
        .fold(0u16, |a, b| a | b);
    for &tt4 in &[0x8000u16, 0xFFFEu16, bent4_tt] {
        let anf = anf_u16(tt4);
        for x in 0..16u8 {
            let fx = ((tt4 >> x) & 1) != 0;
            let mat = eval_quantum_catalytic_anf_mat4(4, anf, x);
            assert_eq!(mat, mat4_x_kron_id(fx));
        }
    }

    println!(
        "[2-wire QCMCSP vs CMCSP] elapsed={:?}, n3=({} vs {}), n4=({} vs {}), n4_q_queries(min,max,med)={:?}, bent4_tt=0x{:04x}",
        elapsed,
        cat.n3_classical_reachable_count,
        cat.n3_quantum_reachable_count,
        cat.n4_classical_reachable_count,
        cat.n4_quantum_reachable_count,
        cat.n4_quantum_query_min_max_median,
        bent4_tt
    );
    assert!(elapsed.as_millis() < 50);
}

#[test]
fn test_n3_exact_and_greedy_anticheckers_and_majority_barrier() {
    let rep = synthesize_n3_all_256();
    let t0 = Instant::now();
    let anti = compute_n3_antichecker_report(&rep.output_wire_min_size);
    let elapsed = t0.elapsed();

    // Point-indicator 3-majority tightness witness: `|F| = 8`, `f = 0x00`, exact min `|Y| = 8`!
    assert_eq!(anti.point_indicator_min_antichecker_size, 8);

    for summary in &anti.by_threshold {
        assert_eq!(summary.num_easy_functions + summary.num_hard_functions, 256);
        assert!(summary.max_exact_antichecker_size <= summary.max_greedy_antichecker_size);
        assert!(summary.max_greedy_antichecker_size <= 8);
        println!(
            "[antichecker k={}] easy={}, hard={}, max_opt={}, max_greedy={}, opt_hist={:?}",
            summary.threshold_k,
            summary.num_easy_functions,
            summary.num_hard_functions,
            summary.max_exact_antichecker_size,
            summary.max_greedy_antichecker_size,
            summary.exact_size_hist
        );
    }
    println!("[antichecker total elapsed] {:?}", elapsed);
    assert!(elapsed.as_millis() < 50);
}
