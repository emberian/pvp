//! Exact transfer evaluators, 3-permutation PromiseBPP importance estimator, bandwidth
//! compiler, scale-1 unitary degree-3 IQP and width-3 #SAT embeddings, and 2D brickwall
//! slice-contraction solver for the k = 4 crossed-ROBP Forrelation cliff.
//!
//! Algorithmic counterparts to `lean/PvPCore/CrossedROBPk4Cliff.lean`:
//! 1. Exact O(N w_3 w_4) right-paired half-amplitude transfer evaluator `H_{3,4,int}(y)`
//!    in exact `I256` arithmetic, matching the Parseval identity `sum_y H_{3,4,int}(y)^2 = 2^{3N}`.
//! 2. Median-of-means PromiseBPP estimator for 3-permutation `4`-Forrelation when `pi_3 = pi_4`
//!    (or symmetrically `pi_1 = pi_2`), with second moment `E[Z_4^2] <= 1` up to large `N`.
//! 3. Exact same-order `4`-Forrelation transfer contraction (`O(N w_1 w_2 w_3 w_4)`) and
//!    bandwidth-`B` permutation compiler into unpermuted width `w * 2^{2B}` ROBPs.
//! 4. Even-odd bent decoupling constructors for exact scale-1 unitary bipartite degree-3 IQP
//!    amplitudes (width-4 inner ROBPs) and exact `#SAT` reductions (width-3 inner ROBPs).
//! 5. Exact `O(N 2^{2 sqrt(N)})` 2D brickwall slice-contraction solver for irreducibly crossed
//!    4-permutation instances (including non-Clifford cubic intra-row phases).

use crate::robp_forr::{Robp, bsign, fwht_i128};
use crate::robp_kforr_bpp::{
    BppEstimate, FourForrVarianceProbe, I256, RobpFourierSampler, SplitMix64,
    probe_4forr_samplers, robp_permuted_bent_matching,
};

/// Evaluate a `Robp` on an arbitrary-length Boolean slice `x` (`x.len() == p.n`).
#[inline]
pub fn eval_robp_slice(p: &Robp, x: &[bool]) -> bool {
    let mut s = p.start;
    for layer in 0..p.n {
        let b = usize::from(x[p.order[layer]]);
        s = p.trans[layer][s][b];
    }
    p.accept[s]
}

// ============================================================================
// Section 1: Exact O(N w_3 w_4) Right-Paired Transfer Evaluator H_{3,4,int}(y)
// ============================================================================

/// Evaluate the unnormalized integer right-half amplitude
/// `H_{3,4,int}(p3, p4; y) = sum_{z, w in {0,1}^N} (-1)^{y.z ^ p3(z) ^ z.w ^ p4(w)}`
/// in exact `I256` arithmetic in `O(N w_3 w_4)` operations when `p3` and `p4` share the
/// same variable order (`p3.order == p4.order`).
///
/// Exact for `N <= 125` (since each layer multiplies the row L1 norm by at most `4 = 2^2`).
pub fn right_paired_half_amp_i256(p3: &Robp, p4: &Robp, y: &[bool]) -> Result<I256, String> {
    p3.validate()?;
    p4.validate()?;
    if p3.n != p4.n {
        return Err(format!("p3.n {} != p4.n {}", p3.n, p4.n));
    }
    if p3.order != p4.order {
        return Err("right_paired_half_amp_i256 requires p3.order == p4.order".into());
    }
    if y.len() != p3.n {
        return Err(format!("y length {} != n {}", y.len(), p3.n));
    }
    if p3.n > 125 {
        return Err(format!(
            "right_paired_half_amp_i256 supports N <= 125, got {}",
            p3.n
        ));
    }

    let w3 = p3.width;
    let w4 = p4.width;
    let dim = w3 * w4;
    let mut cur = vec![I256::ZERO; dim];
    let mut nxt = vec![I256::ZERO; dim];
    cur[p3.start * w4 + p4.start] = I256::ONE;

    for layer in 0..p3.n {
        nxt.fill(I256::ZERO);
        let y_bit = y[p3.order[layer]];
        let tr3 = &p3.trans[layer];
        let tr4 = &p4.trans[layer];
        for s3 in 0..w3 {
            let [t3_0, t3_1] = tr3[s3];
            let base3 = s3 * w4;
            let row0 = t3_0 * w4;
            let row1 = t3_1 * w4;
            for s4 in 0..w4 {
                let v = cur[base3 + s4];
                if v.is_zero() {
                    continue;
                }
                let [t4_0, t4_1] = tr4[s4];
                // (a = 0, b = 0): phase +1
                nxt[row0 + t4_0] = nxt[row0 + t4_0].add(v);
                // (a = 0, b = 1): phase +1
                nxt[row0 + t4_1] = nxt[row0 + t4_1].add(v);
                // (a = 1, b = 0): phase (-1)^{y_bit}
                // (a = 1, b = 1): phase -(-1)^{y_bit}
                if y_bit {
                    nxt[row1 + t4_0] = nxt[row1 + t4_0].sub(v);
                    nxt[row1 + t4_1] = nxt[row1 + t4_1].add(v);
                } else {
                    nxt[row1 + t4_0] = nxt[row1 + t4_0].add(v);
                    nxt[row1 + t4_1] = nxt[row1 + t4_1].sub(v);
                }
            }
        }
        std::mem::swap(&mut cur, &mut nxt);
    }

    let mut total = I256::ZERO;
    for s3 in 0..w3 {
        let a3 = p3.accept[s3];
        let base3 = s3 * w4;
        for s4 in 0..w4 {
            let v = cur[base3 + s4];
            if !v.is_zero() {
                let neg = a3 ^ p4.accept[s4];
                total = if neg { total.sub(v) } else { total.add(v) };
            }
        }
    }
    Ok(total)
}

/// Convenience `i128` wrapper for `right_paired_half_amp_i256` (`N <= 62`).
pub fn right_paired_half_amp_i128(p3: &Robp, p4: &Robp, y: &[bool]) -> Result<i128, String> {
    let v = right_paired_half_amp_i256(p3, p4, y)?;
    v.to_i128()
        .ok_or_else(|| "right_paired_half_amp_i128 overflowed i128".to_string())
}

// ============================================================================
// Section 2: Three-Permutation PromiseBPP 4-Forrelation Estimator (pi_3 = pi_4)
// ============================================================================

fn summarize_groups_local(
    mut group_means: Vec<f64>,
    sum_x: f64,
    sum_x2: f64,
    total: usize,
) -> BppEstimate {
    group_means.sort_by(|a, b| a.total_cmp(b));
    let m = group_means.len();
    let median_of_means = if m % 2 == 1 {
        group_means[m / 2]
    } else {
        0.5 * (group_means[m / 2 - 1] + group_means[m / 2])
    };
    let overall_mean = sum_x / (total as f64);
    let empirical_second_moment = sum_x2 / (total as f64);
    let empirical_variance = (empirical_second_moment - overall_mean * overall_mean).max(0.0);
    BppEstimate {
        median_of_means,
        overall_mean,
        empirical_second_moment,
        empirical_variance,
        sorted_group_means: group_means,
    }
}

/// Median-of-means PromiseBPP estimator for `4`-Forrelation `Phi_4(f1, f2, f3, f4)` when
/// `f3` and `f4` share a common variable order (`f3.order == f4.order`), while `f1` has an
/// arbitrary independent variable order and `f2` is an arbitrary Boolean oracle.
///
/// Samples `y ~ P_1(y) = 2^{-2N} W(f1, y)^2` via `RobpFourierSampler` and evaluates
/// `Z_4(y) = 2^{-N/2} * (-1)^{f2(y)} * H_{3,4,int}(f3, f4; y) / W(f1, y)`.
/// Exact expectation is `Phi_4(f1, f2, f3, f4)` and exact second moment satisfies `E[Z_4^2] <= 1`.
pub fn estimate_4forr_three_perm_bpp<F2>(
    f1: &Robp,
    f2_eval: F2,
    f3: &Robp,
    f4: &Robp,
    groups: usize,
    per_group: usize,
    seed: u64,
) -> Result<BppEstimate, String>
where
    F2: Fn(&[bool]) -> bool,
{
    f1.validate()?;
    f3.validate()?;
    f4.validate()?;
    if f1.n != f3.n || f3.n != f4.n {
        return Err(format!("mismatched lengths: {}, {}, {}", f1.n, f3.n, f4.n));
    }
    if f3.order != f4.order {
        return Err("estimate_4forr_three_perm_bpp requires f3.order == f4.order".into());
    }
    if groups == 0 || per_group == 0 {
        return Err("groups and per_group must be >= 1".into());
    }

    let sampler = RobpFourierSampler::new(f1.clone())?;
    let mut rng = SplitMix64::new(seed);
    let scale = (-0.5 * (f1.n as f64)).exp2();
    let mut group_means = Vec::with_capacity(groups);
    let mut total_z = 0.0f64;
    let mut total_z2 = 0.0f64;

    for _ in 0..groups {
        let mut g_sum = 0.0f64;
        for _ in 0..per_group {
            let (y, w1_i256) = sampler.sample_i256(&mut rng);
            let w1 = w1_i256.to_f64();
            let h34 = right_paired_half_amp_i256(f3, f4, &y)?.to_f64();
            let s2 = if f2_eval(&y) { -1.0 } else { 1.0 };
            let z = scale * s2 * (h34 / w1);
            g_sum += z;
            total_z += z;
            total_z2 += z * z;
        }
        group_means.push(g_sum / (per_group as f64));
    }

    Ok(summarize_groups_local(
        group_means,
        total_z,
        total_z2,
        groups * per_group,
    ))
}

// ============================================================================
// Section 3: Exact Same-Order 4-Forrelation Transfer & Bandwidth-B Compiler
// ============================================================================

/// Exact integer `4`-Forrelation phase sum `S_4(p1, p2, p3, p4)` when all four ROBPs share
/// the same variable order (`p1.order == p2.order == p3.order == p4.order`), computed in
/// `O(N w_1 w_2 w_3 w_4)` exact `I256` operations (`N <= 62`).
pub fn exact_4forr_same_order_i256(
    p1: &Robp,
    p2: &Robp,
    p3: &Robp,
    p4: &Robp,
) -> Result<I256, String> {
    p1.validate()?;
    p2.validate()?;
    p3.validate()?;
    p4.validate()?;
    if p1.n != p2.n || p1.n != p3.n || p1.n != p4.n {
        return Err("all four ROBPs must have the same number of variables".into());
    }
    if p1.order != p2.order || p1.order != p3.order || p1.order != p4.order {
        return Err("exact_4forr_same_order_i256 requires all four orders equal".into());
    }
    if p1.n > 62 {
        return Err(format!(
            "exact_4forr_same_order_i256 supports N <= 62, got {}",
            p1.n
        ));
    }

    let w1 = p1.width;
    let w2 = p2.width;
    let w3 = p3.width;
    let w4 = p4.width;
    let stride3 = w4;
    let stride2 = w3 * w4;
    let stride1 = w2 * stride2;
    let dim = w1 * stride1;

    let mut cur = vec![I256::ZERO; dim];
    let mut nxt = vec![I256::ZERO; dim];
    let init_idx = ((p1.start * w2 + p2.start) * w3 + p3.start) * w4 + p4.start;
    cur[init_idx] = I256::ONE;

    // Precompute 16-entry sign table for (a&b) ^ (b&c) ^ (c&d)
    let mut sign_neg = [false; 16];
    for mask in 0..16usize {
        let a = (mask >> 3) & 1;
        let b = (mask >> 2) & 1;
        let c = (mask >> 1) & 1;
        let d = mask & 1;
        sign_neg[mask] = ((a & b) ^ (b & c) ^ (c & d)) != 0;
    }

    for layer in 0..p1.n {
        nxt.fill(I256::ZERO);
        let tr1 = &p1.trans[layer];
        let tr2 = &p2.trans[layer];
        let tr3 = &p3.trans[layer];
        let tr4 = &p4.trans[layer];

        for s1 in 0..w1 {
            let t1 = tr1[s1];
            for s2 in 0..w2 {
                let t2 = tr2[s2];
                for s3 in 0..w3 {
                    let t3 = tr3[s3];
                    let base = ((s1 * w2 + s2) * w3 + s3) * w4;
                    for s4 in 0..w4 {
                        let v = cur[base + s4];
                        if v.is_zero() {
                            continue;
                        }
                        let t4 = tr4[s4];
                        for a in 0..2 {
                            let o1 = t1[a] * stride1;
                            for b in 0..2 {
                                let o2 = o1 + t2[b] * stride2;
                                for c in 0..2 {
                                    let o3 = o2 + t3[c] * stride3;
                                    let m_pre = (a << 3) | (b << 2) | (c << 1);
                                    for d in 0..2 {
                                        let dst = o3 + t4[d];
                                        if sign_neg[m_pre | d] {
                                            nxt[dst] = nxt[dst].sub(v);
                                        } else {
                                            nxt[dst] = nxt[dst].add(v);
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
        std::mem::swap(&mut cur, &mut nxt);
    }

    let mut total = I256::ZERO;
    for s1 in 0..w1 {
        let a1 = p1.accept[s1];
        for s2 in 0..w2 {
            let a12 = a1 ^ p2.accept[s2];
            for s3 in 0..w3 {
                let a123 = a12 ^ p3.accept[s3];
                let base = ((s1 * w2 + s2) * w3 + s3) * w4;
                for s4 in 0..w4 {
                    let v = cur[base + s4];
                    if !v.is_zero() {
                        let neg = a123 ^ p4.accept[s4];
                        total = if neg { total.sub(v) } else { total.add(v) };
                    }
                }
            }
        }
    }
    Ok(total)
}

/// Exact normalized `4`-Forrelation amplitude `Phi_4` for four same-order ROBPs.
pub fn exact_4forr_same_order_f64(
    p1: &Robp,
    p2: &Robp,
    p3: &Robp,
    p4: &Robp,
) -> Result<f64, String> {
    let s4 = exact_4forr_same_order_i256(p1, p2, p3, p4)?;
    Ok(s4.to_f64() * (-2.5 * (p1.n as f64)).exp2())
}

/// Compute the permutation bandwidth `max_i |p.order[i] - i|`.
pub fn robp_order_bandwidth(p: &Robp) -> usize {
    p.order
        .iter()
        .enumerate()
        .map(|(i, &v)| i.abs_diff(v))
        .max()
        .unwrap_or(0)
}

/// Compile a bandwidth-`B` permuted ROBP `p` (satisfying `|p.order[i] - i| <= bandwidth` for
/// all `i`) into an equivalent unpermuted ROBP (`order = 0..n`) of width `p.width * 2^{2B}`.
///
/// Mirrors the constructive sliding-window proof `crk4_bandCompileROBP` in Lean 4.
pub fn compile_band_permuted_robp(p: &Robp, bandwidth: usize) -> Result<Robp, String> {
    p.validate()?;
    let actual_bw = robp_order_bandwidth(p);
    if actual_bw > bandwidth {
        return Err(format!(
            "ROBP order bandwidth {} exceeds declared bound {}",
            actual_bw, bandwidth
        ));
    }
    let win_bits = 2 * bandwidth;
    if win_bits > 20 {
        return Err(format!(
            "bandwidth {} implies 2^(2B) = 2^{} window states, exceeding limit",
            bandwidth, win_bits
        ));
    }
    let n = p.n;
    let w = p.width;
    let win_size = 1usize << win_bits;
    let win_mask = win_size - 1;
    let total_w = w * win_size;

    // State index: s * win_size + win, where win stores the last 2*B bits:
    // bit d (0 <= d < 2*B) holds x_{t + d - 2*B} after reading x_0 .. x_{t-1}.
    let mut trans = Vec::with_capacity(n);
    for t in 0..n {
        let mut tbl = vec![[0usize; 2]; total_w];
        for s in 0..w {
            for win in 0..win_size {
                let st = s * win_size + win;
                for bit in 0..2usize {
                    let next_win = if win_bits == 0 {
                        0
                    } else {
                        ((win >> 1) | (bit << (win_bits - 1))) & win_mask
                    };
                    let next_s = if t < bandwidth {
                        s
                    } else {
                        let i = t - bandwidth;
                        let target = p.order[i];
                        let in_bit = if target == t {
                            bit
                        } else {
                            let d = target + win_bits - t;
                            (win >> d) & 1
                        };
                        p.trans[i][s][in_bit]
                    };
                    tbl[st][bit] = next_s * win_size + next_win;
                }
            }
        }
        trans.push(tbl);
    }

    // Acceptance runs the remaining layers `i = n.saturating_sub(bandwidth) .. n` from `win`.
    let mut accept = vec![false; total_w];
    let tail_start = n.saturating_sub(bandwidth);
    for s in 0..w {
        for win in 0..win_size {
            let mut cur_s = s;
            for i in tail_start..n {
                let target = p.order[i];
                let d = target + win_bits - n;
                let in_bit = (win >> d) & 1;
                cur_s = p.trans[i][cur_s][in_bit];
            }
            accept[s * win_size + win] = p.accept[cur_s];
        }
    }

    let compiled = Robp {
        n,
        width: total_w,
        order: (0..n).collect(),
        start: p.start * win_size,
        trans,
        accept,
    };
    compiled.validate()?;
    Ok(compiled)
}

// ============================================================================
// Section 4: Even-Odd Bent Decoupling, Width-3 #SAT, and Bipartite Degree-3 IQP
// ============================================================================

/// Lift an `m`-variable ROBP `q` to the even wires `2 * j` of a `2 * m`-variable ROBP
/// (preserving width identically; odd wires are ignored via identity layers).
pub fn lift_even_robp(q: &Robp) -> Result<Robp, String> {
    q.validate()?;
    let m = q.n;
    let w = q.width;
    let mut order = Vec::with_capacity(2 * m);
    let mut trans = Vec::with_capacity(2 * m);
    let id_layer: Vec<[usize; 2]> = (0..w).map(|s| [s, s]).collect();
    for layer in 0..m {
        order.push(2 * q.order[layer]);
        trans.push(q.trans[layer].clone());
        order.push(2 * q.order[layer] + 1);
        trans.push(id_layer.clone());
    }
    let out = Robp {
        n: 2 * m,
        width: w,
        order,
        start: q.start,
        trans,
        accept: q.accept.clone(),
    };
    out.validate()?;
    Ok(out)
}

/// Lift an `m`-variable ROBP `q` to the odd wires `2 * j + 1` of a `2 * m`-variable ROBP
/// (preserving width identically; even wires are ignored via identity layers).
pub fn lift_odd_robp(q: &Robp) -> Result<Robp, String> {
    q.validate()?;
    let m = q.n;
    let w = q.width;
    let mut order = Vec::with_capacity(2 * m);
    let mut trans = Vec::with_capacity(2 * m);
    let id_layer: Vec<[usize; 2]> = (0..w).map(|s| [s, s]).collect();
    for layer in 0..m {
        order.push(2 * q.order[layer] + 1);
        trans.push(q.trans[layer].clone());
        order.push(2 * q.order[layer]);
        trans.push(id_layer.clone());
    }
    let out = Robp {
        n: 2 * m,
        width: w,
        order,
        start: q.start,
        trans,
        accept: q.accept.clone(),
    };
    out.validate()?;
    Ok(out)
}

/// Width-4 permuted ROBP computing a disjoint layer of `r` 3-qubit `CCZ` gates on `3 * r`
/// wires in `order`, XORed with an arbitrary linear output shift `a . u` (still width 4).
pub fn robp_disjoint_ccz_shifted_width4(
    triples: usize,
    order: Vec<usize>,
    linear_shift: &[bool],
) -> Result<Robp, String> {
    let m = 3 * triples;
    if order.len() != m || linear_shift.len() != m {
        return Err(format!(
            "expected order and shift length {}, got {} and {}",
            m,
            order.len(),
            linear_shift.len()
        ));
    }
    // State = 2 * parity + alive_in_block (0..4)
    let mut trans = Vec::with_capacity(m);
    for layer in 0..m {
        let pos = layer % 3;
        let flip_on_one = usize::from(linear_shift[order[layer]]);
        let mut tbl = vec![[0usize; 2]; 4];
        for par in 0..2 {
            for acc in 0..2 {
                let s = 2 * par + acc;
                let par_on_one = par ^ flip_on_one;
                tbl[s] = match pos {
                    0 => [2 * par, 2 * par_on_one + 1],
                    1 => [2 * par, 2 * par_on_one + acc],
                    _ => [2 * par, 2 * (par_on_one ^ acc)],
                };
            }
        }
        trans.push(tbl);
    }
    let robp = Robp {
        n: m,
        width: 4,
        order,
        start: 0,
        trans,
        accept: vec![false, false, true, true],
    };
    robp.validate()?;
    Ok(robp)
}

/// Width-3 ROBP computing a read-once CNF: conjunction of disjoint clauses, where each clause
/// is a slice of literal polarities (`false` = positive literal `u_e`, `true` = negated `!u_e`).
pub fn robp_read_once_cnf_width3(clauses: &[Vec<bool>], order: Vec<usize>) -> Result<Robp, String> {
    let m: usize = clauses.iter().map(|c| c.len()).sum();
    if order.len() != m {
        return Err(format!("order length {} != total literals {}", order.len(), m));
    }
    // States: 0 = dead (previous clause failed), 1 = current clause unsat, 2 = current clause sat.
    let mut trans = Vec::with_capacity(m);
    let mut has_empty = false;
    for clause in clauses {
        if clause.is_empty() {
            has_empty = true;
            continue;
        }
        let len = clause.len();
        for (idx, &neg) in clause.iter().enumerate() {
            let is_last = idx + 1 == len;
            let mut tbl = vec![[0usize; 2]; 3];
            for bit in 0..2usize {
                let lit_true = (bit == 1) ^ neg;
                // From state 0 (dead): stays 0
                tbl[0][bit] = 0;
                if is_last {
                    // Clause ends: state 1 survives only if lit_true; state 2 already satisfied.
                    // Both reset to state 1 for next clause (or accept at end).
                    tbl[1][bit] = if lit_true { 2 } else { 0 };
                    tbl[2][bit] = 2;
                } else {
                    // Within clause: if this is the first literal of a new clause (idx == 0),
                    // both state 1 and state 2 represent "all prior clauses satisfied".
                    if idx == 0 {
                        let nxt = if lit_true { 2 } else { 1 };
                        tbl[1][bit] = nxt;
                        tbl[2][bit] = nxt;
                    } else {
                        tbl[1][bit] = if lit_true { 2 } else { 1 };
                        tbl[2][bit] = 2;
                    }
                }
            }
            // Handle single-literal clause cleanly (idx == 0 and is_last)
            if len == 1 {
                for bit in 0..2usize {
                    let lit_true = (bit == 1) ^ neg;
                    tbl[0][bit] = 0;
                    tbl[1][bit] = if lit_true { 2 } else { 0 };
                    tbl[2][bit] = if lit_true { 2 } else { 0 };
                }
            }
            trans.push(tbl);
        }
    }
    let start = if has_empty { 0 } else { 2 };
    let robp = Robp {
        n: m,
        width: 3,
        order,
        start,
        trans,
        accept: vec![false, false, true],
    };
    robp.validate()?;
    Ok(robp)
}

/// Width-3 ROBP computing the `COPY` conjunction of disjoint equality blocks: all bits inside
/// each block of size `block_sizes[v]` must be equal (`u_{start} == ... == u_{end-1}`).
pub fn robp_copy_blocks_width3(block_sizes: &[usize], order: Vec<usize>) -> Result<Robp, String> {
    let m: usize = block_sizes.iter().sum();
    if order.len() != m {
        return Err(format!("order length {} != sum(block_sizes) {}", order.len(), m));
    }
    // States: 0 = dead (mismatch seen), 1 = alive & current block saw 0, 2 = alive & saw 1.
    let mut trans = Vec::with_capacity(m);
    for &bsz in block_sizes {
        for pos in 0..bsz {
            let tbl = if pos == 0 {
                // Start of a new variable fiber: alive states 1 and 2 branch on the new bit.
                vec![[0, 0], [1, 2], [1, 2]]
            } else {
                // Subsequent copy in fiber: must match the first bit of this fiber.
                vec![[0, 0], [1, 0], [0, 2]]
            };
            trans.push(tbl);
        }
    }
    let robp = Robp {
        n: m,
        width: 3,
        order,
        start: 1,
        trans,
        accept: vec![false, true, true],
    };
    robp.validate()?;
    Ok(robp)
}

/// Count exact satisfying assignments (`#SAT`) of a CNF formula by direct enumeration (`v <= 20`).
pub fn brute_force_sharp_sat(num_vars: usize, cnf: &[Vec<(usize, bool)>]) -> usize {
    assert!(num_vars <= 20, "brute_force_sharp_sat supports num_vars <= 20");
    let mut count = 0usize;
    for mask in 0usize..(1usize << num_vars) {
        let mut all_sat = true;
        for clause in cnf {
            let mut cl_sat = false;
            for &(var, neg) in clause {
                let val = ((mask >> var) & 1) != 0;
                if val ^ neg {
                    cl_sat = true;
                    break;
                }
            }
            if !cl_sat {
                all_sat = false;
                break;
            }
        }
        if all_sat {
            count += 1;
        }
    }
    count
}

/// Build the width-3 inner pair `(g2_cnf, g3_copy)` on `m = total_literals` wires encoding
/// `#SAT(cnf)` into `4`-Forrelation `Phi_4(b_m, lift_even(g2_cnf), lift_odd(g3_copy), b_m)`.
///
/// Every variable `0..num_vars` must occur at least once in `cnf`.
pub fn build_width3_cnf_copy_pair(
    num_vars: usize,
    cnf: &[Vec<(usize, bool)>],
) -> Result<(Robp, Robp), String> {
    let mut var_occs: Vec<Vec<usize>> = vec![Vec::new(); num_vars];
    let mut clause_negs: Vec<Vec<bool>> = Vec::with_capacity(cnf.len());
    let mut occ_idx = 0usize;
    for clause in cnf {
        let mut negs = Vec::with_capacity(clause.len());
        for &(var, neg) in clause {
            if var >= num_vars {
                return Err(format!("variable {} >= num_vars {}", var, num_vars));
            }
            var_occs[var].push(occ_idx);
            negs.push(neg);
            occ_idx += 1;
        }
        clause_negs.push(negs);
    }
    for (v, occs) in var_occs.iter().enumerate() {
        if occs.is_empty() {
            return Err(format!("variable {} does not occur in CNF", v));
        }
    }
    let m = occ_idx;
    let g2 = robp_read_once_cnf_width3(&clause_negs, (0..m).collect())?;
    let block_sizes: Vec<usize> = var_occs.iter().map(|v| v.len()).collect();
    let copy_order: Vec<usize> = var_occs.into_iter().flatten().collect();
    let g3 = robp_copy_blocks_width3(&block_sizes, copy_order)?;
    Ok((g2, g3))
}

/// Count exact accepting inputs `|g^{-1}(1)|` of any `ROBP` in `O(n w)` integer operations.
pub fn robp_accept_count_i128(p: &Robp) -> Result<i128, String> {
    p.validate()?;
    let w = p.width;
    let mut cur = vec![0i128; w];
    let mut nxt = vec![0i128; w];
    cur[p.start] = 1;
    for layer in 0..p.n {
        nxt.fill(0);
        for s in 0..w {
            let v = cur[s];
            if v != 0 {
                let [t0, t1] = p.trans[layer][s];
                nxt[t0] += v;
                nxt[t1] += v;
            }
        }
        std::mem::swap(&mut cur, &mut nxt);
    }
    let mut total = 0i128;
    for s in 0..w {
        if p.accept[s] {
            total += cur[s];
        }
    }
    Ok(total)
}

// ============================================================================
// Section 5: 2D Brickwall Exact O(N 2^{2 sqrt(N)}) Slice-Contraction Solver
// ============================================================================

/// Exact integer FWHT over `I256` slices (length must be a power of two).
fn fwht_i256(a: &mut [I256]) {
    let n = a.len();
    debug_assert!(n.is_power_of_two());
    let mut h = 1usize;
    while h < n {
        let step = h << 1;
        let mut i = 0usize;
        while i < n {
            for j in i..(i + h) {
                let x = a[j];
                let y = a[j + h];
                a[j] = x.add(y);
                a[j + h] = x.sub(y);
            }
            i += step;
        }
        h = step;
    }
}

/// Evaluate horizontal brickwall matching parity on a single row `r` of length `k` (even).
#[inline]
fn brickwall_row_phase(k: usize, row_idx: usize, row_bits: usize) -> bool {
    let mut acc = false;
    let offset = row_idx % 2;
    let mut j = 0usize;
    while j < k {
        let c0 = (j + offset) % k;
        let c1 = (j + offset + 1) % k;
        let b0 = ((row_bits >> c0) & 1) != 0;
        let b1 = ((row_bits >> c1) & 1) != 0;
        acc ^= b0 & b1;
        j += 2;
    }
    acc
}

/// Exact `O(k^2 2^{2k}) = O(N 2^{2 sqrt(N)})` row-slice tensor-network contraction for the
/// irreducibly crossed 2D `k x k` brickwall `4`-Forrelation
/// `Phi_4(Q_{M_1}, Q_{P_2} ^ intra_y, Q_{P_2} ^ intra_z, Q_{M_1})`,
/// where `Q_{M_1}` is the horizontal brickwall bent matching, `Q_{P_2}` is the vertical column-path
/// phase, and `extra_row_y` / `extra_row_z` allow arbitrary intra-row non-Clifford phases
/// (for example disjoint cubic `CCZ` triples along each row).
///
/// Returns `(S_2_int, Phi_4_f64)` where `Phi_4 = 2^{-3 k^2 / 2} * S_2_int` (by the exact
/// bent reduction `Phi_4(Q_{M_1}, f2, f3, Q_{M_1}) = Phi_2(Q_{M_1} ^ f2, Q_{M_1} ^ f3)`).
pub fn exact_4forr_2d_brickwall_slice<FY, FZ>(
    k: usize,
    extra_row_y: FY,
    extra_row_z: FZ,
) -> Result<(I256, f64), String>
where
    FY: Fn(usize, usize) -> bool,
    FZ: Fn(usize, usize) -> bool,
{
    if k == 0 || k % 2 != 0 {
        return Err(format!("brickwall k must be positive even, got {}", k));
    }
    if k > 8 {
        return Err(format!("brickwall slice solver supports k <= 8, got {}", k));
    }
    let row_dim = 1usize << k;
    let state_dim = 1usize << (2 * k);
    let mut amp = vec![I256::ZERO; state_dim];

    // Precompute bit-dot parity table on `k`-bit strings
    let mut dot_odd = vec![false; state_dim];
    for yr in 0..row_dim {
        let base = yr << k;
        for zr in 0..row_dim {
            dot_odd[base | zr] = ((yr & zr).count_ones() & 1) != 0;
        }
    }

    // Initialize row r = 0
    for yr in 0..row_dim {
        let py = brickwall_row_phase(k, 0, yr) ^ extra_row_y(0, yr);
        let base = yr << k;
        for zr in 0..row_dim {
            let pz = brickwall_row_phase(k, 0, zr) ^ extra_row_z(0, zr);
            let neg = py ^ pz ^ dot_odd[base | zr];
            amp[base | zr] = if neg { I256::NEG_ONE } else { I256::ONE };
        }
    }

    // Sweep rows r = 1 .. k - 1 via exact 2k-bit FWHT coupling adjacent rows
    for r in 1..k {
        fwht_i256(&mut amp);
        for yr in 0..row_dim {
            let py = brickwall_row_phase(k, r, yr) ^ extra_row_y(r, yr);
            let base = yr << k;
            for zr in 0..row_dim {
                let pz = brickwall_row_phase(k, r, zr) ^ extra_row_z(r, zr);
                let idx = base | zr;
                if py ^ pz ^ dot_odd[idx] {
                    amp[idx] = amp[idx].neg();
                }
            }
        }
    }

    let mut sum = I256::ZERO;
    for v in &amp {
        sum = sum.add(*v);
    }
    let n = k * k;
    let phi4 = sum.to_f64() * (-1.5 * (n as f64)).exp2();
    Ok((sum, phi4))
}

/// Exact reference `S_4` via brute-force FWHT for validating `right_paired_half_amp_i256`
/// across all `2^n` points `y` (`N <= 16`).
pub fn exact_right_half_table_fwht(p3: &Robp, p4: &Robp) -> Vec<i128> {
    assert_eq!(p3.n, p4.n);
    let n = p3.n;
    let size = 1usize << n;
    let mut w4 = vec![0i128; size];
    for (w, slot) in w4.iter_mut().enumerate() {
        *slot = bsign(p4.eval_u64(w as u64));
    }
    fwht_i128(&mut w4);
    let mut g = vec![0i128; size];
    for z in 0..size {
        g[z] = bsign(p3.eval_u64(z as u64)) * w4[z];
    }
    fwht_i128(&mut g);
    g
}

// ============================================================================
// Section 6: Side-by-Side 3-Permutation vs. Crossed 4-Permutation Probe
// ============================================================================

/// Side-by-side empirical comparison between the 3-permutation PromiseBPP regime (`pi_3 = pi_4`)
/// and the simultaneously crossed 4-permutation regime (`pi_1 != pi_2` and `pi_3 != pi_4`).
#[derive(Clone, Debug)]
pub struct ThreePermVsCrossedContrast {
    pub n: usize,
    pub three_perm_exact_phi4: f64,
    pub three_perm_exact_second_moment: f64,
    pub three_perm_bpp_estimate: f64,
    pub three_perm_second_moment: f64,
    pub crossed_probe: FourForrVarianceProbe,
}

/// Build a deterministic pseudo-random permutation of `0..n` using SplitMix64 Fisher-Yates.
pub fn deterministic_perm(n: usize, seed: u64) -> Vec<usize> {
    let mut rng = SplitMix64::new(seed);
    let mut perm: Vec<usize> = (0..n).collect();
    for i in (1..n).rev() {
        let j = (rng.next_u64() as usize) % (i + 1);
        perm.swap(i, j);
    }
    perm
}

/// Run side-by-side contrast at even `n` comparing:
/// 1. 3-permutation right-paired `(b_m o pi_1, f2 o pi_2, f3 o sigma_R, b_m o sigma_R)` via
///    `estimate_4forr_three_perm_bpp` (bounded second moment `<= 1.0`), vs.
/// 2. Simultaneously crossed `(b_m o id, f2 o pi_2, f3 o pi_3, b_m o id)` via
///    `probe_4forr_samplers` (exponential `2^n` second moment).
pub fn run_three_perm_vs_crossed_contrast(
    n: usize,
    outer_samples: usize,
    seed: u64,
) -> Result<ThreePermVsCrossedContrast, String> {
    if n % 2 != 0 || n < 6 {
        return Err(format!("n must be even >= 6, got {}", n));
    }
    let m = n / 2;
    let pi1 = deterministic_perm(n, seed ^ 0x1111);
    let pi2 = deterministic_perm(n, seed ^ 0x2222);
    let sigma_r = deterministic_perm(n, seed ^ 0x3333);

    let f1 = robp_permuted_bent_matching(m, pi1)?;
    let f2 = robp_permuted_bent_matching(m, pi2.clone())?;
    let f3_paired = robp_permuted_bent_matching(m, sigma_r.clone())?;
    let f4_paired = crate::robp_kforr_bpp::robp_mod3_global(n, sigma_r)?;

    let exact_3p = crate::robp_kforr_bpp::exact_4forr_fwht(
        &f1,
        |y| f2.eval_u64(y as u64),
        |z| f3_paired.eval_u64(z as u64),
        &f4_paired,
    );
    // Exact theoretical second moment: 2^{-3N} * sum_{W(f1, y) != 0} H_{3,4,int}(y)^2 (<= 1.0)
    let w1_table = crate::robp_kforr_bpp::exact_fwht_bool(n, |x| f1.eval_u64(x as u64));
    let h34_table = exact_right_half_table_fwht(&f3_paired, &f4_paired);
    let mut exact_sm_num = 0.0f64;
    for y in 0..(1usize << n) {
        if w1_table[y] != 0 {
            let h = h34_table[y] as f64;
            exact_sm_num += h * h;
        }
    }
    let exact_sm = exact_sm_num * (-3.0 * (n as f64)).exp2();

    let bpp_3p = estimate_4forr_three_perm_bpp(
        &f1,
        |y| eval_robp_slice(&f2, y),
        &f3_paired,
        &f4_paired,
        9,
        (outer_samples / 9).max(32),
        seed ^ 0x4444,
    )?;

    // Simultaneously crossed instance on same n
    let bm_id = robp_permuted_bent_matching(m, (0..n).collect())?;
    let f3_crossed = robp_permuted_bent_matching(m, deterministic_perm(n, seed ^ 0x5555))?;
    let crossed_probe = probe_4forr_samplers(
        &bm_id,
        |y| eval_robp_slice(&f2, y),
        |z| eval_robp_slice(&f3_crossed, z),
        &bm_id,
        outer_samples,
        16,
        seed ^ 0x6666,
    )?;

    Ok(ThreePermVsCrossedContrast {
        n,
        three_perm_exact_phi4: exact_3p,
        three_perm_exact_second_moment: exact_sm,
        three_perm_bpp_estimate: bpp_3p.median_of_means,
        three_perm_second_moment: bpp_3p.empirical_second_moment,
        crossed_probe,
    })
}
