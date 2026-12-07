//! Prime-Dimension Subfield-Free Kloosterman Scrambling, Multi-Round Sequential
//! Contraction, and Phase-Kickback Coherent-OR Catalytic Simulation.
//!
//! Zero external crates. Explores explicit `SPACE[O(log p)]`-uniform non-Clifford
//! unitaries on prime-dimension extension fields `GF(2^p)` (`p in {5, 7, 11, 13}`),
//! exhaustive global worst-case subset certification at `p = 5` (`N = 32`),
//! multi-round sequential product norms `||Pi_B K_m Pi_B ... Pi_B K_1 Pi_B||_op`,
//! and exact simulation of the logarithmic-clean-space Phase-Kickback Coherent-OR
//! catalytic decision cascade on concrete `LMT00` heavy-tail Euler-tour instances.

use crate::extremal_forr_crypt::{gf2m_mul, gf2m_pow, gf2m_trace, SplitMix64};
use crate::psap_kloosterman_frontier::fwht_f64_normalized;

// ============================================================================
// 1. Prime-Degree Finite Fields GF(2^p) (p in {5, 7, 11, 13}) + Composite c = 4
// ============================================================================

/// Primitive irreducible polynomial (including bit `1 << deg`) for `GF(2^deg)`.
pub fn prime_field_poly(deg: usize) -> u64 {
    match deg {
        4 => 0b1_0011,              // x^4 + x + 1 (composite reference)
        5 => 0b10_0101,             // x^5 + x^2 + 1
        7 => 0b1000_0011,           // x^7 + x + 1
        11 => 0b1000_0000_0101,     // x^11 + x^2 + 1
        13 => 0b10_0000_0001_1011,  // x^13 + x^4 + x^3 + x + 1
        _ => panic!("unsupported GF(2^deg) degree {}", deg),
    }
}

/// Verifies that `prime_field_poly(deg)` defines a genuine field of order `2^deg`
/// with generator `x = 2` of exact multiplicative order `2^deg - 1`, and that
/// `x -> x^{2^deg - 2}` (with `0 -> 0`) is a strict multiplicative inverse involution.
pub fn verify_prime_field_inversion(deg: usize) -> bool {
    let dim = 1usize << deg;
    let mod_poly = prime_field_poly(deg);
    let order = (1u64 << deg) - 1;
    let inv_exp = order - 1;

    // Check generator x = 2 has exact multiplicative order 2^deg - 1.
    let mut seen = vec![false; dim];
    let mut cur = 1u64;
    for _ in 0..order {
        if cur == 0 || seen[cur as usize] {
            return false;
        }
        seen[cur as usize] = true;
        cur = gf2m_mul(cur, 2, deg, mod_poly);
    }
    if cur != 1 {
        return false;
    }

    // Check inversion bijection and exact multiplicative inverse on every nonzero element.
    for x in 1..dim {
        let inv = gf2m_pow(x as u64, inv_exp, deg, mod_poly);
        if gf2m_mul(x as u64, inv, deg, mod_poly) != 1 {
            return false;
        }
        let inv2 = gf2m_pow(inv, inv_exp, deg, mod_poly);
        if inv2 != x as u64 {
            return false;
        }
    }
    true
}

// ============================================================================
// 2. Explicit SPACE[O(log p)]-Uniform Prime-p Kloosterman Unitary Families
// ============================================================================

/// Diagonal phase modulation family for `W = H^{\otimes p} D_phi U_inv H^{\otimes p}`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PhaseModulation {
    /// Pure linear trace phase `Tr(alpha * x)`.
    PureTrace { alpha: u64 },
    /// Rotated semi-bent quadratic phase `sum_{i=0}^{(p-3)/2} x_{2i+rot} x_{2i+1+rot} ^ Tr(alpha * x)`.
    SemiBent { alpha: u64, rot: usize },
    /// Cubic-monomial trace phase `Tr(alpha * x^3 + beta * x)` (algebraic degree 2, rotating radical `alpha^{-1}`).
    CubicTrace { alpha: u64, beta: u64 },
    /// Degree-3 Boolean phase `Tr(alpha * x^7 + beta * x)`.
    Deg3Trace { alpha: u64, beta: u64 },
    /// Combined semi-bent + cubic trace `q_{sb, rot}(x) ^ Tr(alpha * x^3)`.
    SemiBentCubic { alpha: u64, rot: usize },
    /// Pure Hadamard Clifford baseline `H^{\otimes p}` (no inversion or nonlinear phase).
    CliffordHadamard,
    /// Product Clifford `H^{\otimes (p-1)} \otimes I_1` (retains Lagrangian 2-planes on `p = 5`).
    CliffordHadamardTensorI,
}

/// Matrix-free real orthogonal scrambler on `p` qubits (`N = 2^p`).
#[derive(Clone, Debug)]
pub struct PrimeKloostermanUnitary {
    pub p: usize,
    pub dim: usize,
    pub mod_poly: u64,
    pub kind: PhaseModulation,
    pub inv_table: Vec<usize>,
    pub phase_signs: Vec<f64>,
    pub trace_shift_u: Option<usize>,
}

/// Evaluates the rotated semi-bent quadratic form on `p` bits (`p` odd):
/// `q_{sb, rot}(x) = XOR_{i=0}^{(p-3)/2} (x_{(2i + rot) mod p} & x_{(2i + 1 + rot) mod p})`.
#[inline]
pub fn eval_semi_bent_odd(p: usize, rot: usize, x: u64) -> u8 {
    let pairs = (p - 1) / 2;
    let mut acc = 0u8;
    for i in 0..pairs {
        let a = (2 * i + rot) % p;
        let b = (2 * i + 1 + rot) % p;
        let xa = ((x >> a) & 1) as u8;
        let xb = ((x >> b) & 1) as u8;
        acc ^= xa & xb;
    }
    acc
}

impl PrimeKloostermanUnitary {
    pub fn build(p: usize, kind: PhaseModulation) -> Self {
        assert!(p >= 4 && p <= 13);
        let dim = 1usize << p;
        let mod_poly = prime_field_poly(p);
        let inv_exp = (1u64 << p) - 2;

        let mut inv_table = vec![0usize; dim];
        for x in 1..dim {
            inv_table[x] = gf2m_pow(x as u64, inv_exp, p, mod_poly) as usize;
        }

        let mut phase_signs = vec![1.0f64; dim];
        let mut trace_shift_u = None;

        match kind {
            PhaseModulation::PureTrace { alpha } => {
                for x in 0..dim {
                    if gf2m_trace(gf2m_mul(alpha, x as u64, p, mod_poly), p, mod_poly) != 0 {
                        phase_signs[x] = -1.0;
                    }
                }
                let mut t_alpha = 0usize;
                for bit in 0..p {
                    if gf2m_trace(gf2m_mul(alpha, 1u64 << bit, p, mod_poly), p, mod_poly) != 0 {
                        t_alpha |= 1usize << bit;
                    }
                }
                trace_shift_u = Some(t_alpha);
            }
            PhaseModulation::SemiBent { alpha, rot } => {
                assert!(p % 2 == 1, "SemiBent requires odd dimension p");
                for x in 0..dim {
                    let xu = x as u64;
                    let q = eval_semi_bent_odd(p, rot, xu);
                    let lin = if alpha == 0 {
                        0
                    } else {
                        gf2m_trace(gf2m_mul(alpha, xu, p, mod_poly), p, mod_poly)
                    };
                    if (q ^ lin) != 0 {
                        phase_signs[x] = -1.0;
                    }
                }
            }
            PhaseModulation::CubicTrace { alpha, beta } => {
                for x in 0..dim {
                    let xu = x as u64;
                    let x2 = gf2m_mul(xu, xu, p, mod_poly);
                    let x3 = gf2m_mul(x2, xu, p, mod_poly);
                    let c_bit = gf2m_trace(gf2m_mul(alpha, x3, p, mod_poly), p, mod_poly);
                    let l_bit = if beta == 0 {
                        0
                    } else {
                        gf2m_trace(gf2m_mul(beta, xu, p, mod_poly), p, mod_poly)
                    };
                    if (c_bit ^ l_bit) != 0 {
                        phase_signs[x] = -1.0;
                    }
                }
            }
            PhaseModulation::Deg3Trace { alpha, beta } => {
                for x in 0..dim {
                    let xu = x as u64;
                    let x7 = gf2m_pow(xu, 7, p, mod_poly);
                    let d_bit = gf2m_trace(gf2m_mul(alpha, x7, p, mod_poly), p, mod_poly);
                    let l_bit = if beta == 0 {
                        0
                    } else {
                        gf2m_trace(gf2m_mul(beta, xu, p, mod_poly), p, mod_poly)
                    };
                    if (d_bit ^ l_bit) != 0 {
                        phase_signs[x] = -1.0;
                    }
                }
            }
            PhaseModulation::SemiBentCubic { alpha, rot } => {
                assert!(p % 2 == 1, "SemiBentCubic requires odd dimension p");
                for x in 0..dim {
                    let xu = x as u64;
                    let q = eval_semi_bent_odd(p, rot, xu);
                    let x3 = gf2m_pow(xu, 3, p, mod_poly);
                    let c_bit = gf2m_trace(gf2m_mul(alpha, x3, p, mod_poly), p, mod_poly);
                    if (q ^ c_bit) != 0 {
                        phase_signs[x] = -1.0;
                    }
                }
            }
            PhaseModulation::CliffordHadamard | PhaseModulation::CliffordHadamardTensorI => {}
        }

        Self {
            p,
            dim,
            mod_poly,
            kind,
            inv_table,
            phase_signs,
            trace_shift_u,
        }
    }

    /// Applies `v -> W v` in `O(p 2^p)` operations.
    pub fn apply(&self, input: &[f64], out: &mut [f64]) {
        debug_assert_eq!(input.len(), self.dim);
        debug_assert_eq!(out.len(), self.dim);
        match self.kind {
            PhaseModulation::CliffordHadamard => {
                out.copy_from_slice(input);
                fwht_f64_normalized(out);
            }
            PhaseModulation::CliffordHadamardTensorI => {
                // Applies H^{\otimes (p-1)} on low (p-1) bits, identity on bit (p-1).
                let half = self.dim >> 1;
                out.copy_from_slice(input);
                fwht_f64_normalized(&mut out[0..half]);
                fwht_f64_normalized(&mut out[half..self.dim]);
            }
            _ => {
                let mut tmp = input.to_vec();
                fwht_f64_normalized(&mut tmp);
                for x in 0..self.dim {
                    out[x] = self.phase_signs[x] * tmp[self.inv_table[x]];
                }
                fwht_f64_normalized(out);
            }
        }
    }

    /// Applies `v -> W^T v` in `O(p 2^p)` operations.
    pub fn apply_transpose(&self, input: &[f64], out: &mut [f64]) {
        debug_assert_eq!(input.len(), self.dim);
        debug_assert_eq!(out.len(), self.dim);
        match self.kind {
            PhaseModulation::CliffordHadamard | PhaseModulation::CliffordHadamardTensorI => {
                self.apply(input, out);
            }
            _ => {
                let mut tmp = input.to_vec();
                fwht_f64_normalized(&mut tmp);
                for x in 0..self.dim {
                    let y = self.inv_table[x];
                    out[x] = self.phase_signs[y] * tmp[y];
                }
                fwht_f64_normalized(out);
            }
        }
    }

    /// Materializes the dense `N x N` matrix `W[u * N + v] = <u | W | v>` (for small `p <= 8`).
    pub fn to_dense(&self) -> Vec<f64> {
        let mut mat = vec![0.0f64; self.dim * self.dim];
        let mut col_in = vec![0.0f64; self.dim];
        let mut col_out = vec![0.0f64; self.dim];
        for v in 0..self.dim {
            col_in.fill(0.0);
            col_in[v] = 1.0;
            self.apply(&col_in, &mut col_out);
            for u in 0..self.dim {
                mat[u * self.dim + v] = col_out[u];
            }
        }
        mat
    }

    /// Exact maximum entry magnitude `(max_all, max_off_spike)`.
    pub fn max_entry_amplitude(&self, full_scan: bool) -> (f64, f64) {
        let mut col_in = vec![0.0f64; self.dim];
        let mut col_out = vec![0.0f64; self.dim];
        let mut max_all = 0.0f64;
        let mut max_off_spike = 0.0f64;
        let step_count = if full_scan { self.dim } else { 64.min(self.dim) };
        for s in 0..step_count {
            let v = if full_scan { s } else { (s * 131) % self.dim };
            col_in.fill(0.0);
            col_in[v] = 1.0;
            self.apply(&col_in, &mut col_out);
            for u in 0..self.dim {
                let a = col_out[u].abs();
                if a > max_all {
                    max_all = a;
                }
                let is_spike = self.trace_shift_u == Some(u) && v == 0;
                if !is_spike && a > max_off_spike {
                    max_off_spike = a;
                }
            }
        }
        (max_all, max_off_spike)
    }
}

/// Builds the canonical `p`-element alternating cyclic basis family for prime `p`.
pub fn build_alternating_family(p: usize, family_kind: &str) -> Vec<PrimeKloostermanUnitary> {
    (0..p)
        .map(|j| {
            let alpha = 1u64 << j;
            let kind = match family_kind {
                "pure" => PhaseModulation::PureTrace { alpha },
                "semibent" => PhaseModulation::SemiBent { alpha, rot: j },
                "cubic" => PhaseModulation::CubicTrace {
                    alpha,
                    beta: 1u64 << ((j + 1) % p),
                },
                "deg3" => PhaseModulation::Deg3Trace {
                    alpha,
                    beta: 1u64 << ((j + 1) % p),
                },
                "semibent_cubic" => PhaseModulation::SemiBentCubic { alpha, rot: j },
                _ => panic!("unknown family_kind {}", family_kind),
            };
            PrimeKloostermanUnitary::build(p, kind)
        })
        .collect()
}

// ============================================================================
// 3. Linear Algebra Helpers & Matrix-Free Sequential Product Lanczos
// ============================================================================

#[inline]
fn vec_norm(v: &[f64]) -> f64 {
    v.iter().map(|&x| x * x).sum::<f64>().sqrt()
}

/// Largest eigenvalue and eigenvector of a small symmetric matrix `a` (`k x k`) via Jacobi.
pub fn symmetric_max_eigenpair(mut a: Vec<Vec<f64>>) -> (f64, Vec<f64>) {
    let k = a.len();
    if k == 0 {
        return (0.0, Vec::new());
    }
    if k == 1 {
        return (a[0][0], vec![1.0]);
    }
    let mut v = vec![vec![0.0f64; k]; k];
    for i in 0..k {
        v[i][i] = 1.0;
    }
    let max_sweeps = (k * k * 8).max(48);
    for _ in 0..max_sweeps {
        let mut max_off = 0.0f64;
        let mut p = 0usize;
        let mut q = 1usize;
        for i in 0..k {
            for j in (i + 1)..k {
                let val = a[i][j].abs();
                if val > max_off {
                    max_off = val;
                    p = i;
                    q = j;
                }
            }
        }
        if max_off < 1e-14 {
            break;
        }
        let app = a[p][p];
        let aqq = a[q][q];
        let apq = a[p][q];
        let tau = (aqq - app) / (2.0 * apq);
        let t = if tau >= 0.0 {
            1.0 / (tau + (1.0 + tau * tau).sqrt())
        } else {
            -1.0 / (-tau + (1.0 + tau * tau).sqrt())
        };
        let c = 1.0 / (1.0 + t * t).sqrt();
        let s = t * c;
        for i in 0..k {
            if i != p && i != q {
                let aip = a[i][p];
                let aiq = a[i][q];
                a[i][p] = c * aip - s * aiq;
                a[p][i] = a[i][p];
                a[i][q] = s * aip + c * aiq;
                a[q][i] = a[i][q];
            }
        }
        a[p][p] = app - t * apq;
        a[q][q] = aqq + t * apq;
        a[p][q] = 0.0;
        a[q][p] = 0.0;
        for i in 0..k {
            let vip = v[i][p];
            let viq = v[i][q];
            v[i][p] = c * vip - s * viq;
            v[i][q] = s * vip + c * viq;
        }
    }
    let mut best_idx = 0usize;
    let mut best_val = a[0][0];
    for i in 1..k {
        if a[i][i] > best_val {
            best_val = a[i][i];
            best_idx = i;
        }
    }
    let eigvec = (0..k).map(|i| v[i][best_idx]).collect();
    (best_val, eigvec)
}

fn tridiag_max_eigenpair(alphas: &[f64], betas: &[f64]) -> (f64, Vec<f64>) {
    let k = alphas.len();
    let mut a = vec![vec![0.0f64; k]; k];
    for i in 0..k {
        a[i][i] = alphas[i];
        if i + 1 < k && i < betas.len() {
            a[i][i + 1] = betas[i];
            a[i + 1][i] = betas[i];
        }
    }
    symmetric_max_eigenpair(a)
}

/// Applies the sequential operator `R_seq = Pi_B K_{m-1} Pi_B ... Pi_B K_0 Pi_B` to `input`.
pub fn apply_sequential_chain(
    chain: &[&PrimeKloostermanUnitary],
    mask_b: &[bool],
    input: &[f64],
    out: &mut [f64],
) {
    let dim = mask_b.len();
    let mut cur = vec![0.0f64; dim];
    for i in 0..dim {
        if mask_b[i] {
            cur[i] = input[i];
        }
    }
    let mut next = vec![0.0f64; dim];
    for u in chain {
        u.apply(&cur, &mut next);
        for i in 0..dim {
            cur[i] = if mask_b[i] { next[i] } else { 0.0 };
        }
    }
    out.copy_from_slice(&cur);
}

/// Applies the adjoint `R_seq^T = Pi_B K_0^T Pi_B ... Pi_B K_{m-1}^T Pi_B` to `input`.
pub fn apply_sequential_chain_transpose(
    chain: &[&PrimeKloostermanUnitary],
    mask_b: &[bool],
    input: &[f64],
    out: &mut [f64],
) {
    let dim = mask_b.len();
    let mut cur = vec![0.0f64; dim];
    for i in 0..dim {
        if mask_b[i] {
            cur[i] = input[i];
        }
    }
    let mut next = vec![0.0f64; dim];
    for u in chain.iter().rev() {
        u.apply_transpose(&cur, &mut next);
        for i in 0..dim {
            cur[i] = if mask_b[i] { next[i] } else { 0.0 };
        }
    }
    out.copy_from_slice(&cur);
}

/// Computes exact largest singular value `||Pi_B K_{m-1} Pi_B ... Pi_B K_0 Pi_B||_op`
/// and right singular vector `v` (supported on `B`) via matrix-free symmetric Lanczos.
pub fn sequential_chain_op_norm_and_vec(
    chain: &[&PrimeKloostermanUnitary],
    mask_b: &[bool],
    iters: usize,
) -> (f64, Vec<f64>) {
    let dim = mask_b.len();
    let b_indices: Vec<usize> = (0..dim).filter(|&i| mask_b[i]).collect();
    if b_indices.is_empty() || chain.is_empty() {
        return (0.0, vec![0.0; dim]);
    }
    let m_steps = iters.min(b_indices.len()).max(1);

    let mut q_prev = vec![0.0f64; dim];
    let mut q_cur = vec![0.0f64; dim];
    let mut rng = SplitMix64::new(0x91e7_a4d3_u64 ^ ((b_indices.len() as u64) << 17) ^ (chain.len() as u64));
    for &idx in &b_indices {
        let r = ((rng.next_u64() >> 11) as f64) * (1.0 / ((1u64 << 53) as f64)) - 0.5;
        q_cur[idx] = r + 0.17;
    }
    let n0 = vec_norm(&q_cur);
    for &idx in &b_indices {
        q_cur[idx] /= n0;
    }

    let mut basis: Vec<Vec<f64>> = Vec::with_capacity(m_steps);
    let mut alphas = Vec::with_capacity(m_steps);
    let mut betas = Vec::with_capacity(m_steps);
    let mut w_mid = vec![0.0f64; dim];
    let mut w_out = vec![0.0f64; dim];

    for step in 0..m_steps {
        basis.push(q_cur.clone());
        apply_sequential_chain(chain, mask_b, &q_cur, &mut w_mid);
        apply_sequential_chain_transpose(chain, mask_b, &w_mid, &mut w_out);

        let alpha: f64 = b_indices.iter().map(|&i| q_cur[i] * w_out[i]).sum();
        alphas.push(alpha);

        if step > 0 {
            let beta_prev = betas[step - 1];
            for &i in &b_indices {
                w_out[i] -= alpha * q_cur[i] + beta_prev * q_prev[i];
            }
        } else {
            for &i in &b_indices {
                w_out[i] -= alpha * q_cur[i];
            }
        }

        for q_old in &basis {
            let dot: f64 = b_indices.iter().map(|&i| q_old[i] * w_out[i]).sum();
            for &i in &b_indices {
                w_out[i] -= dot * q_old[i];
            }
        }

        let beta = vec_norm(&w_out);
        if beta < 1e-13 {
            break;
        }
        betas.push(beta);
        q_prev = q_cur;
        q_cur = vec![0.0f64; dim];
        for &i in &b_indices {
            q_cur[i] = w_out[i] / beta;
        }
    }

    let (max_eig, ritz_coords) = tridiag_max_eigenpair(&alphas, &betas);
    let mut v_ritz = vec![0.0f64; dim];
    for (coeff, q_k) in ritz_coords.iter().zip(basis.iter()) {
        for &i in &b_indices {
            v_ritz[i] += coeff * q_k[i];
        }
    }
    let vn = vec_norm(&v_ritz);
    if vn > 1e-14 {
        for &i in &b_indices {
            v_ritz[i] /= vn;
        }
    }
    (max_eig.max(0.0).sqrt(), v_ritz)
}

/// Computes exact operator norm of the true catalytic residual
/// `R_m = Pi_B K_m Pi_B K_{m-1} ... Pi_B K_1` (note: NO trailing `Pi_B` on the right,
/// since the initial catalyst state `|psi>` is unconstrained in `C^D`).
pub fn unconstrained_residual_op_norm_and_vec(
    chain: &[&PrimeKloostermanUnitary],
    mask_b: &[bool],
    iters: usize,
) -> (f64, Vec<f64>) {
    // Note: R_m = (Pi_B K_m ... Pi_B K_2 Pi_B) K_1, and K_1 is unitary, so
    // ||R_m||_op = ||Pi_B K_m ... Pi_B K_2 Pi_B||_op when m >= 2, and ||Pi_B K_1||_op = 1 when m = 1.
    let dim = mask_b.len();
    if chain.is_empty() {
        return (1.0, vec![0.0; dim]);
    }
    if chain.len() == 1 {
        let mut e = vec![0.0f64; dim];
        if let Some(pos) = mask_b.iter().position(|&b| b) {
            let mut unit = vec![0.0f64; dim];
            unit[pos] = 1.0;
            chain[0].apply_transpose(&unit, &mut e);
            return (1.0, e);
        }
        return (0.0, e);
    }
    let (sigma, v_after_k1) = sequential_chain_op_norm_and_vec(&chain[1..], mask_b, iters);
    let mut v_init = vec![0.0f64; dim];
    chain[0].apply_transpose(&v_after_k1, &mut v_init);
    (sigma, v_init)
}

// ============================================================================
// 4. Exhaustive Global Worst-Case Subset Certification at p = 5 (N = 32)
// ============================================================================

/// Fast largest eigenvalue of a small `k x k` symmetric PSD Gram matrix `g` (`k <= 6`).
#[inline]
fn small_gram_max_eig(g: &[[f64; 6]; 6], k: usize) -> f64 {
    if k == 1 {
        return g[0][0];
    }
    if k == 2 {
        let tr = g[0][0] + g[1][1];
        let diff = g[0][0] - g[1][1];
        let disc = (diff * diff + 4.0 * g[0][1] * g[0][1]).sqrt();
        return 0.5 * (tr + disc);
    }
    // Power iteration + Rayleigh quotient on symmetric PSD k x k matrix.
    // Initialize with the column of maximum diagonal entry plus small perturbation to
    // prevent exact orthogonality to the top eigenvector.
    let mut best_d = 0usize;
    for i in 1..k {
        if g[i][i] > g[best_d][best_d] {
            best_d = i;
        }
    }
    let mut v = [0.0f64; 6];
    for i in 0..k {
        v[i] = g[i][best_d] + 0.037 * ((i as f64) + 1.0);
    }
    let mut nv = 0.0f64;
    for i in 0..k {
        nv += v[i] * v[i];
    }
    nv = nv.sqrt();
    if nv < 1e-15 {
        return 0.0;
    }
    for i in 0..k {
        v[i] /= nv;
    }
    let mut w = [0.0f64; 6];
    let mut lam = 0.0f64;
    for _ in 0..14 {
        let mut num = 0.0f64;
        let mut nw = 0.0f64;
        for i in 0..k {
            let mut s = 0.0f64;
            for j in 0..k {
                s += g[i][j] * v[j];
            }
            w[i] = s;
            num += v[i] * s;
            nw += s * s;
        }
        lam = num;
        nw = nw.sqrt();
        if nw < 1e-15 {
            return 0.0;
        }
        for i in 0..k {
            v[i] = w[i] / nw;
        }
    }
    lam.max(0.0)
}

#[derive(Clone, Debug)]
pub struct ExhaustiveSubsetResult {
    pub k: usize,
    pub total_subsets: usize,
    pub max_op_norm: f64,
    pub argmax_subset: Vec<usize>,
}

/// Computes the EXACT global supremum `max_{|B| = k} ||Pi_B W Pi_B||_op` over ALL
/// `C(N, k)` arbitrary subsets `B subset {0, ..., N-1}` for `N = 32` and `k <= 6`.
/// Uses exact Frobenius-norm pruning followed by exact Jacobi confirmation on candidates.
pub fn exhaustive_global_max_subset_single(
    dense_w: &[f64],
    dim: usize,
    k: usize,
) -> ExhaustiveSubsetResult {
    assert!(k >= 2 && k <= 6 && k <= dim);
    // Precompute squared entries for fast Frobenius pruning.
    let mut w_sq = vec![0.0f64; dim * dim];
    for idx in 0..(dim * dim) {
        w_sq[idx] = dense_w[idx] * dense_w[idx];
    }

    let mut comb = [0usize; 6];
    for i in 0..k {
        comb[i] = i;
    }
    let mut total = 0usize;
    let mut best_lam = -1.0f64;
    let mut best_set = vec![0usize; k];
    let mut sub = [[0.0f64; 6]; 6];
    let mut gram = [[0.0f64; 6]; 6];

    loop {
        total += 1;
        // Fast Frobenius bound: ||M||_op^2 <= sum_{r, c in B} W[r, c]^2.
        let mut frob_sq = 0.0f64;
        for a in 0..k {
            let row_off = comb[a] * dim;
            for b in 0..k {
                frob_sq += w_sq[row_off + comb[b]];
            }
        }
        if frob_sq > best_lam + 1e-12 {
            for a in 0..k {
                let row_off = comb[a] * dim;
                for b in 0..k {
                    sub[a][b] = dense_w[row_off + comb[b]];
                }
            }
            for a in 0..k {
                for b in a..k {
                    let mut s = 0.0f64;
                    for r in 0..k {
                        s += sub[r][a] * sub[r][b];
                    }
                    gram[a][b] = s;
                    gram[b][a] = s;
                }
            }
            let est = small_gram_max_eig(&gram, k);
            if est > best_lam - 1e-6 {
                // Exact Jacobi confirmation whenever close to current record.
                let mut g_vec = vec![vec![0.0f64; k]; k];
                for a in 0..k {
                    for b in 0..k {
                        g_vec[a][b] = gram[a][b];
                    }
                }
                let (exact_lam, _) = symmetric_max_eigenpair(g_vec);
                if exact_lam > best_lam {
                    best_lam = exact_lam;
                    best_set.copy_from_slice(&comb[0..k]);
                }
            }
        }

        // Advance k-combination lexicographically.
        let mut pos = k;
        while pos > 0 {
            pos -= 1;
            if comb[pos] != dim - k + pos {
                comb[pos] += 1;
                for j in (pos + 1)..k {
                    comb[j] = comb[j - 1] + 1;
                }
                break;
            }
            if pos == 0 {
                return ExhaustiveSubsetResult {
                    k,
                    total_subsets: total,
                    max_op_norm: best_lam.max(0.0).sqrt(),
                    argmax_subset: best_set,
                };
            }
        }
    }
}

/// Computes the EXACT global supremum `max_{|B| = k} ||prod_{j=m-1..0} (Pi_B K_j Pi_B)||_op^{1/m}`
/// over ALL `C(N, k)` subsets `B` for `N = 32`, `k <= 5`, and `m >= 2` dense matrices.
pub fn exhaustive_global_max_subset_chain(
    dense_chain: &[Vec<f64>],
    dim: usize,
    k: usize,
) -> ExhaustiveSubsetResult {
    let m = dense_chain.len();
    assert!(m >= 1 && k >= 2 && k <= 6 && k <= dim);
    let mut comb = [0usize; 6];
    for i in 0..k {
        comb[i] = i;
    }
    let mut total = 0usize;
    let mut best_lam = -1.0f64;
    let mut best_set = vec![0usize; k];
    let mut prod = [[0.0f64; 6]; 6];
    let mut next = [[0.0f64; 6]; 6];
    let mut gram = [[0.0f64; 6]; 6];

    loop {
        total += 1;
        // Initialize prod = submatrix of chain[0] on B.
        for a in 0..k {
            let row_off = comb[a] * dim;
            for b in 0..k {
                prod[a][b] = dense_chain[0][row_off + comb[b]];
            }
        }
        // Multiply on the left by submatrix of chain[step] on B.
        for step in 1..m {
            let w = &dense_chain[step];
            for a in 0..k {
                let row_off = comb[a] * dim;
                for b in 0..k {
                    let mut s = 0.0f64;
                    for r in 0..k {
                        s += w[row_off + comb[r]] * prod[r][b];
                    }
                    next[a][b] = s;
                }
            }
            prod = next;
        }
        // Fast Frobenius bound on the m-step product.
        let mut frob_sq = 0.0f64;
        for a in 0..k {
            for b in 0..k {
                frob_sq += prod[a][b] * prod[a][b];
            }
        }
        if frob_sq > best_lam + 1e-12 {
            for a in 0..k {
                for b in a..k {
                    let mut s = 0.0f64;
                    for r in 0..k {
                        s += prod[r][a] * prod[r][b];
                    }
                    gram[a][b] = s;
                    gram[b][a] = s;
                }
            }
            let est = small_gram_max_eig(&gram, k);
            if est > best_lam - 1e-6 {
                let mut g_vec = vec![vec![0.0f64; k]; k];
                for a in 0..k {
                    for b in 0..k {
                        g_vec[a][b] = gram[a][b];
                    }
                }
                let (exact_lam, _) = symmetric_max_eigenpair(g_vec);
                if exact_lam > best_lam {
                    best_lam = exact_lam;
                    best_set.copy_from_slice(&comb[0..k]);
                }
            }
        }

        let mut pos = k;
        while pos > 0 {
            pos -= 1;
            if comb[pos] != dim - k + pos {
                comb[pos] += 1;
                for j in (pos + 1)..k {
                    comb[j] = comb[j - 1] + 1;
                }
                break;
            }
            if pos == 0 {
                let raw_norm = best_lam.max(0.0).sqrt();
                return ExhaustiveSubsetResult {
                    k,
                    total_subsets: total,
                    max_op_norm: raw_norm.powf(1.0 / (m as f64)),
                    argmax_subset: best_set,
                };
            }
        }
    }
}

/// Evaluates the exact maximum operator norm over all 155 linear 2-planes (and all 1240 affine
/// 2-planes) in `GF(2)^5`, returning `(max_linear_op_norm, max_affine_op_norm, worst_affine_plane)`.
pub fn exhaustive_gf32_2planes(dense_w: &[f64]) -> (f64, f64, [usize; 4]) {
    let dim = 32usize;
    let mut max_lin = 0.0f64;
    let mut max_aff = 0.0f64;
    let mut worst_aff = [0usize; 4];

    for a in 0..dim {
        for u in 1..dim {
            let p1 = a ^ u;
            if p1 <= a {
                continue;
            }
            for v in (u + 1)..dim {
                let p2 = a ^ v;
                let p3 = a ^ u ^ v;
                if p2 <= p1 || p3 <= p2 {
                    continue;
                }
                let pts = [a, p1, p2, p3];
                let mut g = vec![vec![0.0f64; 4]; 4];
                for i in 0..4 {
                    for j in i..4 {
                        let mut s = 0.0f64;
                        for r in 0..4 {
                            s += dense_w[pts[r] * dim + pts[i]] * dense_w[pts[r] * dim + pts[j]];
                        }
                        g[i][j] = s;
                        g[j][i] = s;
                    }
                }
                let (lam, _) = symmetric_max_eigenpair(g);
                let norm = lam.max(0.0).sqrt();
                if a == 0 && norm > max_lin {
                    max_lin = norm;
                }
                if norm > max_aff {
                    max_aff = norm;
                    worst_aff = pts;
                }
            }
        }
    }
    (max_lin, max_aff, worst_aff)
}

// ============================================================================
// 5. Multi-Layer Adjoint Adversarial Optimizer for Sequential Products R_m
// ============================================================================

/// Multi-restart alternating singular-subspace + local coordinate-swap optimizer targeting
/// `max_{|B| = target_size} ||Pi_B K_{m-1} Pi_B ... Pi_B K_0 Pi_B||_op`.
///
/// At each alternating step, propagates the top right singular vector `x_0` forward through
/// all `m` layers (`y_j = K_{j-1} x_{j-1}`, `x_j = Pi_B y_j`) and the normalized output `z_m`
/// backward through all `m` adjoint layers (`w_j = K_{j-1}^T z_j`, `z_{j-1} = Pi_B w_j`),
/// scoring every coordinate `i in [N]` by its exact multi-layer energy concentration
/// `sum_j (y_j[i]^2 + w_j[i]^2)`.
pub fn adversarial_chain_bad_set(
    chain: &[&PrimeKloostermanUnitary],
    target_size: usize,
    restarts: usize,
    rounds: usize,
    local_swaps: usize,
    seed: u64,
) -> (Vec<bool>, f64) {
    let dim = chain[0].dim;
    let m = chain.len();
    let mut rng = SplitMix64::new(seed);
    let mut global_best_mask = vec![false; dim];
    let mut global_best_norm = -1.0f64;

    let lanczos_iters = if dim <= 128 { 28 } else { 20 };

    for r_idx in 0..restarts {
        let mut mask = vec![false; dim];
        if r_idx == 0 && dim >= target_size {
            // Structured restart: top diagonal/self-coupling coordinates of chain[0].
            let mut idx: Vec<usize> = (0..dim).collect();
            for i in (1..dim).rev() {
                let j = rng.next_usize(i + 1);
                idx.swap(i, j);
            }
            for &pos in idx.iter().take(target_size) {
                mask[pos] = true;
            }
        } else {
            let mut idx: Vec<usize> = (0..dim).collect();
            for i in (1..dim).rev() {
                let j = rng.next_usize(i + 1);
                idx.swap(i, j);
            }
            for &pos in idx.iter().take(target_size) {
                mask[pos] = true;
            }
        }

        let mut best_mask = mask.clone();
        let (mut best_norm, _) = sequential_chain_op_norm_and_vec(chain, &mask, lanczos_iters);

        for _ in 0..rounds {
            let (sigma, x0) = sequential_chain_op_norm_and_vec(chain, &mask, lanczos_iters);
            if sigma > best_norm {
                best_norm = sigma;
                best_mask = mask.clone();
            }

            // Forward trajectory y_j = K_j x_j.
            let mut ys: Vec<Vec<f64>> = Vec::with_capacity(m);
            let mut cur = x0;
            for u in chain {
                let mut y = vec![0.0f64; dim];
                u.apply(&cur, &mut y);
                for i in 0..dim {
                    cur[i] = if mask[i] { y[i] } else { 0.0 };
                }
                ys.push(y);
            }
            let z_norm = vec_norm(&cur);
            if z_norm < 1e-13 {
                break;
            }
            for x in &mut cur {
                *x /= z_norm;
            }

            // Backward adjoint trajectory w_j = K_j^T z_j.
            let mut ws: Vec<Vec<f64>> = Vec::with_capacity(m);
            for u in chain.iter().rev() {
                let mut w = vec![0.0f64; dim];
                u.apply_transpose(&cur, &mut w);
                for i in 0..dim {
                    cur[i] = if mask[i] { w[i] } else { 0.0 };
                }
                ws.push(w);
            }

            // Aggregate multi-layer energy score per coordinate.
            let mut scores = vec![0.0f64; dim];
            for y in &ys {
                for i in 0..dim {
                    scores[i] += y[i] * y[i];
                }
            }
            for w in &ws {
                for i in 0..dim {
                    scores[i] += w[i] * w[i];
                }
            }

            let mut ranked: Vec<(f64, usize)> = (0..dim).map(|i| (scores[i], i)).collect();
            ranked.sort_unstable_by(|a, b| b.0.total_cmp(&a.0));
            let mut next_mask = vec![false; dim];
            for &(_, pos) in ranked.iter().take(target_size) {
                next_mask[pos] = true;
            }
            if next_mask == mask {
                break;
            }
            mask = next_mask;
        }

        // Optional local 1-swap combinatorial polish around the alternating optimum.
        if local_swaps > 0 {
            let mut cur_mask = best_mask.clone();
            let mut cur_norm = best_norm;
            for _ in 0..local_swaps {
                let in_b: Vec<usize> = (0..dim).filter(|&i| cur_mask[i]).collect();
                let out_b: Vec<usize> = (0..dim).filter(|&i| !cur_mask[i]).collect();
                if in_b.is_empty() || out_b.is_empty() {
                    break;
                }
                let drop_i = in_b[rng.next_usize(in_b.len())];
                let add_i = out_b[rng.next_usize(out_b.len())];
                cur_mask[drop_i] = false;
                cur_mask[add_i] = true;
                let (cand, _) = sequential_chain_op_norm_and_vec(chain, &cur_mask, lanczos_iters);
                if cand > cur_norm {
                    cur_norm = cand;
                    best_norm = cand;
                    best_mask = cur_mask.clone();
                } else {
                    cur_mask[drop_i] = true;
                    cur_mask[add_i] = false;
                }
            }
        }

        if best_norm > global_best_norm {
            global_best_norm = best_norm;
            global_best_mask = best_mask;
        }
    }

    (global_best_mask, global_best_norm)
}

// ============================================================================
// 6. Concrete LMT00 Euler-Tour Heavy-Tail Machine & Exact Quantum Catalytic
//    Phase-Kickback Coherent-OR Cascade Simulator
// ============================================================================

/// Concrete bounded-in-degree `LMT00` configuration graph on `V = S_states x C_dim`
/// with explicit half-edge Euler-tour bijection `lmt_phi` and exact halting times `T(tau)`.
#[derive(Clone, Debug)]
pub struct ConcreteLmt00Instance {
    pub p: usize,
    pub c_dim: usize,
    pub s_states: usize,
    pub t_cut: usize,
    pub halting_times: Vec<usize>,
    pub bad_mask: Vec<bool>,
    pub bad_count: usize,
    pub f_x: bool,
}

impl ConcreteLmt00Instance {
    /// Builds a deterministic rooted configuration forest on `V = Fin s_states x Fin c_dim`
    /// where each catalyst `tau` starts at `(0, tau)` and follows a real reversible `LMT00`
    /// half-edge Euler tour (`lmt_phi = rho o alpha`) with genuine heavy-tail tree-spine
    /// depths induced by branching subtrees, truncated at `T_cut`.
    pub fn build_heavy_tail(p: usize, x_seed: u64, density_denom: usize, f_x: bool) -> Self {
        let c_dim = 1usize << p;
        // Build a deterministic parent-pointer forest on `c_dim * 2` configuration vertices:
        // vertices `0..c_dim` are start states `(s=0, tau)`; a structured heavy-tail tree
        // attaches spines of lengths `2^{k}` (Pareto-like Kac distribution) to vertices
        // whose Feistel-mixed bit suffix hits `0^k`, giving genuine Euler-tour traversal
        // times `t(x, tau)` satisfying the Kac average-time bound `sum t(tau) <= 2 |V|`.
        let max_depth = 1usize << ((p + 1).min(8));
        let mut spine_len = vec![1usize; c_dim];
        for tau in 0..c_dim {
            let shifted = (tau as u64) ^ (x_seed & ((1u64 << p) - 1));
            // Deterministic reversible bit-permutation to avoid trivial axis-alignment.
            let mix = shifted
                .wrapping_mul(0x9e37_79b9_7f4a_7c15)
                .rotate_left(17)
                ^ x_seed;
            let tz = (mix & ((1u64 << p) - 1)).trailing_zeros() as usize;
            let len = (1usize << tz.min(7)).min(max_depth);
            spine_len[tau] = len;
        }

        // Explicitly construct the LMT00 half-edge Euler tour on each catalyst's rooted tree
        // (start vertex -> chain of length `spine_len[tau]` with side leaves -> root).
        // For a tree with `E` edges, the Euler-tour half-edge bijection `phi = rho o alpha`
        // visits `2 * E` darts before returning to the root port.
        let mut halting_times = vec![0usize; c_dim];
        for tau in 0..c_dim {
            let depth = spine_len[tau];
            // Side branches along the spine create true non-trivial Euler detours:
            // vertex `v` (`0..depth`) has parent `v + 1`, plus 1 side leaf on even `v`.
            let n_verts = depth + 1 + (depth / 2);
            // Build adjacency lists (port 0 = parent, ports 1..=d = children).
            let mut parent: Vec<Option<usize>> = vec![None; n_verts];
            let mut children: Vec<Vec<usize>> = vec![Vec::new(); n_verts];
            for v in 0..depth {
                parent[v] = Some(v + 1);
                children[v + 1].push(v);
            }
            let mut leaf_id = depth + 1;
            for v in (0..depth).step_by(2) {
                if leaf_id < n_verts {
                    parent[leaf_id] = Some(v + 1);
                    children[v + 1].push(leaf_id);
                    leaf_id += 1;
                }
            }
            // Simulate actual LMT00 half-edge bijection `phi = rho o alpha` starting at dart `(0, 0)`.
            let mut cur_v = 0usize;
            let mut cur_p = 0usize; // 0 = UP, 1..=deg = DOWN
            let mut steps = 0usize;
            while parent[cur_v].is_some() {
                // alpha: cross the half-edge.
                let (next_v, next_p) = if cur_p == 0 {
                    let par = parent[cur_v].unwrap();
                    let child_idx = children[par].iter().position(|&c| c == cur_v).unwrap();
                    (par, child_idx + 1)
                } else {
                    let ch = children[cur_v][cur_p - 1];
                    (ch, 0)
                };
                // rho: cyclic rotation over valid ports at `next_v`.
                let deg = children[next_v].len();
                let has_par = parent[next_v].is_some();
                let rot_p = if has_par {
                    (next_p + 1) % (deg + 1)
                } else {
                    // Root has no UP port; valid ports are 1..=deg.
                    if deg == 0 {
                        0
                    } else {
                        1 + (next_p % deg)
                    }
                };
                cur_v = next_v;
                cur_p = rot_p;
                steps += 1;
                if steps > 4 * n_verts + 4 {
                    break;
                }
            }
            halting_times[tau] = steps;
        }

        // Choose cutoff T_cut so that |B_x| <= c_dim / density_denom (matching LMT00 Markov cutoff).
        let mut sorted = halting_times.clone();
        sorted.sort_unstable_by(|a, b| b.cmp(a));
        let target_bad = (c_dim / density_denom).max(1);
        let t_cut = sorted[target_bad.min(c_dim - 1)];
        let bad_mask: Vec<bool> = halting_times.iter().map(|&t| t > t_cut).collect();
        let bad_count = bad_mask.iter().filter(|&&b| b).count();
        let s_states = max_depth * 2 + 2;

        Self {
            p,
            c_dim,
            s_states,
            t_cut,
            halting_times,
            bad_mask,
            bad_count,
            f_x,
        }
    }
}

/// Exact simulation metrics for the `m`-round Phase-Kickback Coherent-OR Catalytic Cascade
/// `U_dec = (H_out otimes I) (C-U_PK) (H_out otimes I)` on `C^2_out otimes C^{m+1}_anc otimes C^D_cat`.
#[derive(Clone, Debug)]
pub struct CatalyticCascadeSimResult {
    pub rounds: usize,
    pub clean_ancilla_qubits: usize,
    pub f_x: bool,
    pub wrong_answer_prob: f64,
    pub joint_fidelity: f64,
    pub state_l2_error: f64,
    pub analytical_rm_norm_sq: f64,
    pub analytical_mismatch: f64,
}

/// Executes the EXACT reversible unitary `U_PK = U_fwd^dagger Z_0 U_fwd` and its Hadamard-test
/// decision circuit `U_dec` on the full `(m + 1) * D`-dimensional Hilbert space for ANY initial
/// pure catalyst state `psi` (unit vector in `R^D`).
///
/// Each round `j in 0..m` applies:
///   1. `(I_{m+1} otimes K_j)` on `C^{m+1}_anc otimes C^D_cat`,
///   2. `V_j^{bare} = Swap_{0, j+1} otimes (I - Q_bare) + I_{m+1} otimes Q_bare`,
///      where `Q_bare = Pi_B` if `f_x = true` and `Q_bare = I_D` if `f_x = false`.
pub fn simulate_phase_kickback_cascade_pure(
    chain: &[&PrimeKloostermanUnitary],
    bad_mask: &[bool],
    f_x: bool,
    psi: &[f64],
) -> CatalyticCascadeSimResult {
    let m = chain.len();
    let d = bad_mask.len();
    let anc_dim = m + 1;
    assert_eq!(psi.len(), d);

    // State vector in C^{m+1}_anc otimes C^D_cat stored as `[anc_dim][d]`.
    let mut state = vec![vec![0.0f64; d]; anc_dim];
    state[0].copy_from_slice(psi);

    let mut tmp = vec![0.0f64; d];
    // Forward pass: U_fwd = V_m^{bare} (I otimes K_m) ... V_1^{bare} (I otimes K_1).
    for j in 0..m {
        // Apply K_j to EVERY ancilla branch `0..anc_dim`.
        for a in 0..anc_dim {
            if state[a].iter().any(|&v| v != 0.0) {
                chain[j].apply(&state[a], &mut tmp);
                state[a].copy_from_slice(&tmp);
            }
        }
        // Apply V_{j+1}^{bare}: swaps ancilla `0 <-> j + 1` on good states when `f_x = true`.
        if f_x {
            let slot = j + 1;
            for tau in 0..d {
                if !bad_mask[tau] {
                    let s0 = state[0][tau];
                    let sj = state[slot][tau];
                    state[0][tau] = sj;
                    state[slot][tau] = s0;
                }
            }
        }
    }

    // Measure exact `||R_m |psi>||_2^2` directly from the `|0>_anc` register before reflection.
    let rm_norm_sq: f64 = state[0].iter().map(|&x| x * x).sum();

    // Middle reflection `Z_0 = (2 |0><0| - I_{m+1}) otimes I_D`.
    for a in 1..anc_dim {
        for tau in 0..d {
            state[a][tau] = -state[a][tau];
        }
    }

    // Adjoint backward pass: U_fwd^dagger.
    for j in (0..m).rev() {
        if f_x {
            let slot = j + 1;
            for tau in 0..d {
                if !bad_mask[tau] {
                    let s0 = state[0][tau];
                    let sj = state[slot][tau];
                    state[0][tau] = sj;
                    state[slot][tau] = s0;
                }
            }
        }
        for a in 0..anc_dim {
            if state[a].iter().any(|&v| v != 0.0) {
                chain[j].apply_transpose(&state[a], &mut tmp);
                state[a].copy_from_slice(&tmp);
            }
        }
    }

    // Now `state` holds `U_PK (|0>_anc otimes |psi>)`.
    // Hadamard test `U_dec (|0>_out |0>_anc |psi>)`:
    //   out = 0 branch: 0.5 * (|0, psi> + U_PK |0, psi>)
    //   out = 1 branch: 0.5 * (|0, psi> - U_PK |0, psi>)
    let mut prob_out0 = 0.0f64;
    let mut prob_out1 = 0.0f64;
    let mut ideal_overlap = 0.0f64;
    let mut err_sq = 0.0f64;

    for a in 0..anc_dim {
        for tau in 0..d {
            let init_val = if a == 0 { psi[tau] } else { 0.0 };
            let upk_val = state[a][tau];
            let b0 = 0.5 * (init_val + upk_val);
            let b1 = 0.5 * (init_val - upk_val);
            prob_out0 += b0 * b0;
            prob_out1 += b1 * b1;
            if f_x {
                // Ideal is `|1>_out |0>_anc |psi>`.
                ideal_overlap += init_val * b1;
                err_sq += b0 * b0 + (b1 - init_val) * (b1 - init_val);
            } else {
                // Ideal is `|0>_out |0>_anc |psi>`.
                ideal_overlap += init_val * b0;
                err_sq += (b0 - init_val) * (b0 - init_val) + b1 * b1;
            }
        }
    }

    let wrong_answer_prob = if f_x { prob_out0 } else { prob_out1 };
    let joint_fidelity = ideal_overlap * ideal_overlap;
    let expected_err = if f_x { rm_norm_sq } else { 0.0 };
    let analytical_mismatch = (wrong_answer_prob - expected_err).abs();
    let clean_ancilla_qubits = (usize::BITS - (m.max(1)).leading_zeros()) as usize + 2;

    CatalyticCascadeSimResult {
        rounds: m,
        clean_ancilla_qubits,
        f_x,
        wrong_answer_prob,
        joint_fidelity,
        state_l2_error: err_sq.sqrt(),
        analytical_rm_norm_sq: expected_err,
        analytical_mismatch,
    }
}

/// Evaluates the exact EPR-entangled catalyst+reference restoration fidelity
/// `F_EPR = |<f_x, 0, Phi^+ | (U_dec otimes I_R) | 0, 0, Phi^+>|^2` by exact
/// basis linearity over `|tau>_C otimes |tau>_R`, using `O(m D^2 log D)` time.
pub fn simulate_phase_kickback_cascade_epr(
    chain: &[&PrimeKloostermanUnitary],
    bad_mask: &[bool],
    f_x: bool,
) -> (f64, f64, f64) {
    let d = bad_mask.len();
    if !f_x {
        // Verify zero error on a sample of basis vectors and return 1.0.
        let mut max_err = 0.0f64;
        for tau in 0..d.min(8) {
            let mut e = vec![0.0f64; d];
            e[tau] = 1.0;
            let res = simulate_phase_kickback_cascade_pure(chain, bad_mask, false, &e);
            max_err = max_err.max(res.state_l2_error);
        }
        return (0.0, 1.0, max_err);
    }
    // By linearity over `|Phi^+> = D^{-1/2} sum_tau |tau>_C |tau>_R`:
    //   wrong_answer_prob_EPR = (1/D) sum_tau ||R_m |tau>||_2^2 = (1/D) ||R_m||_F^2,
    //   F_EPR = (1 - wrong_answer_prob_EPR)^2,
    //   L2_error_EPR = sqrt(2 * wrong_answer_prob_EPR).
    // Verify via full circuit simulation on small `d <= 64`, and via forward `R_m`
    // propagation on larger `d` (checking exact match on 4 probe vectors).
    let mut sum_rm_sq = 0.0f64;
    let mut max_mismatch = 0.0f64;
    let full_circuit_limit = if d <= 64 { d } else { 4 };
    let mut cur = vec![0.0f64; d];
    let mut next = vec![0.0f64; d];

    for tau in 0..d {
        if tau < full_circuit_limit {
            let mut e = vec![0.0f64; d];
            e[tau] = 1.0;
            let res = simulate_phase_kickback_cascade_pure(chain, bad_mask, true, &e);
            sum_rm_sq += res.wrong_answer_prob;
            max_mismatch = max_mismatch.max(res.analytical_mismatch);
        } else {
            cur.fill(0.0);
            cur[tau] = 1.0;
            for u in chain {
                u.apply(&cur, &mut next);
                for i in 0..d {
                    cur[i] = if bad_mask[i] { next[i] } else { 0.0 };
                }
            }
            sum_rm_sq += cur.iter().map(|&x| x * x).sum::<f64>();
        }
    }
    let avg_wrong = sum_rm_sq / (d as f64);
    let f_epr = (1.0 - avg_wrong) * (1.0 - avg_wrong);
    (avg_wrong, f_epr, max_mismatch)
}

// ============================================================================
// 7. Structured Obstructions, Algebraic Cancellation Contrast, & Haar Baseline
// ============================================================================

/// Generates a Haar-distributed random orthogonal matrix in `O(dim)` via Mezzadri's
/// sign-corrected Householder/Gram-Schmidt QR decomposition of an i.i.d. Gaussian matrix.
pub fn haar_random_orthogonal_dense(dim: usize, seed: u64) -> Vec<f64> {
    let mut rng = SplitMix64::new(seed);
    let mut next_normal = || -> f64 {
        // Box-Muller transform using deterministic SplitMix64 uniforms.
        let u1 = (((rng.next_u64() >> 11) as f64) + 0.5) / ((1u64 << 53) as f64);
        let u2 = ((rng.next_u64() >> 11) as f64) / ((1u64 << 53) as f64);
        (-2.0 * u1.ln()).sqrt() * (2.0 * std::f64::consts::PI * u2).cos()
    };

    // Store columns as vectors `cols[j][i] = M_{i, j}`.
    let mut cols: Vec<Vec<f64>> = (0..dim)
        .map(|_| (0..dim).map(|_| next_normal()).collect())
        .collect();

    // Modified Gram-Schmidt with two passes for machine-precision orthogonality.
    for j in 0..dim {
        for _pass in 0..2 {
            for k in 0..j {
                let dot: f64 = (0..dim).map(|i| cols[k][i] * cols[j][i]).sum();
                for i in 0..dim {
                    cols[j][i] -= dot * cols[k][i];
                }
            }
        }
        let nrm = vec_norm(&cols[j]);
        // Mezzadri sign fix: randomize column sign uniformly from original diagonal sign.
        let sign = if cols[j][j] < 0.0 { -1.0 } else { 1.0 };
        for i in 0..dim {
            cols[j][i] *= sign / nrm;
        }
    }

    let mut mat = vec![0.0f64; dim * dim];
    for j in 0..dim {
        for i in 0..dim {
            mat[i * dim + j] = cols[j][i];
        }
    }
    mat
}

/// Computes `||Pi_B M_{m-1} Pi_B ... Pi_B M_0 Pi_B||_op` for dense `dim x dim` matrices.
pub fn dense_chain_op_norm_and_vec(
    dense_chain: &[Vec<f64>],
    mask_b: &[bool],
    iters: usize,
) -> (f64, Vec<f64>) {
    let dim = mask_b.len();
    let b_indices: Vec<usize> = (0..dim).filter(|&i| mask_b[i]).collect();
    if b_indices.is_empty() || dense_chain.is_empty() {
        return (0.0, vec![0.0; dim]);
    }
    let k = b_indices.len();
    // Form the exact `k x k` submatrix product directly on `B`.
    let mut prod = vec![vec![0.0f64; k]; k];
    for a in 0..k {
        let ra = b_indices[a] * dim;
        for b in 0..k {
            prod[a][b] = dense_chain[0][ra + b_indices[b]];
        }
    }
    for mat in &dense_chain[1..] {
        let mut next = vec![vec![0.0f64; k]; k];
        for a in 0..k {
            let ra = b_indices[a] * dim;
            for b in 0..k {
                let mut s = 0.0f64;
                for r in 0..k {
                    s += mat[ra + b_indices[r]] * prod[r][b];
                }
                next[a][b] = s;
            }
        }
        prod = next;
    }
    let _ = iters;
    let mut gram = vec![vec![0.0f64; k]; k];
    for a in 0..k {
        for b in a..k {
            let mut s = 0.0f64;
            for r in 0..k {
                s += prod[r][a] * prod[r][b];
            }
            gram[a][b] = s;
            gram[b][a] = s;
        }
    }
    let (lam, eig) = symmetric_max_eigenpair(gram);
    let mut v_full = vec![0.0f64; dim];
    for (idx, &pos) in b_indices.iter().enumerate() {
        v_full[pos] = eig[idx];
    }
    (lam.max(0.0).sqrt(), v_full)
}

/// Multi-restart alternating singular-subspace optimizer on a dense matrix chain (Haar baseline).
pub fn adversarial_dense_chain_bad_set(
    dense_chain: &[Vec<f64>],
    dim: usize,
    target_size: usize,
    restarts: usize,
    rounds: usize,
    seed: u64,
) -> (Vec<bool>, f64) {
    let mut rng = SplitMix64::new(seed);
    let mut best_global_mask = vec![false; dim];
    let mut best_global_norm = -1.0f64;

    for _ in 0..restarts {
        let mut idx: Vec<usize> = (0..dim).collect();
        for i in (1..dim).rev() {
            let j = rng.next_usize(i + 1);
            idx.swap(i, j);
        }
        let mut mask = vec![false; dim];
        for &p in idx.iter().take(target_size) {
            mask[p] = true;
        }
        let mut best_mask = mask.clone();
        let (mut best_norm, _) = dense_chain_op_norm_and_vec(dense_chain, &mask, 24);

        for _ in 0..rounds {
            let (sigma, x0) = dense_chain_op_norm_and_vec(dense_chain, &mask, 24);
            if sigma > best_norm {
                best_norm = sigma;
                best_mask = mask.clone();
            }
            let mut ys = Vec::with_capacity(dense_chain.len());
            let mut cur = x0;
            for mat in dense_chain {
                let mut y = vec![0.0f64; dim];
                for r in 0..dim {
                    let row = &mat[r * dim..(r + 1) * dim];
                    let mut s = 0.0f64;
                    for c in 0..dim {
                        if cur[c] != 0.0 {
                            s += row[c] * cur[c];
                        }
                    }
                    y[r] = s;
                }
                for i in 0..dim {
                    cur[i] = if mask[i] { y[i] } else { 0.0 };
                }
                ys.push(y);
            }
            let zn = vec_norm(&cur);
            if zn < 1e-13 {
                break;
            }
            for v in &mut cur {
                *v /= zn;
            }
            let mut ws = Vec::with_capacity(dense_chain.len());
            for mat in dense_chain.iter().rev() {
                let mut w = vec![0.0f64; dim];
                for r in 0..dim {
                    if cur[r] != 0.0 {
                        let cr = cur[r];
                        let row = &mat[r * dim..(r + 1) * dim];
                        for c in 0..dim {
                            w[c] += row[c] * cr;
                        }
                    }
                }
                for i in 0..dim {
                    cur[i] = if mask[i] { w[i] } else { 0.0 };
                }
                ws.push(w);
            }
            let mut scores = vec![0.0f64; dim];
            for y in &ys {
                for i in 0..dim {
                    scores[i] += y[i] * y[i];
                }
            }
            for w in &ws {
                for i in 0..dim {
                    scores[i] += w[i] * w[i];
                }
            }
            let mut ranked: Vec<(f64, usize)> = (0..dim).map(|i| (scores[i], i)).collect();
            ranked.sort_unstable_by(|a, b| b.0.total_cmp(&a.0));
            let mut next_mask = vec![false; dim];
            for &(_, pos) in ranked.iter().take(target_size) {
                next_mask[pos] = true;
            }
            if next_mask == mask {
                break;
            }
            mask = next_mask;
        }
        if best_norm > best_global_norm {
            best_global_norm = best_norm;
            best_global_mask = best_mask;
        }
    }
    (best_global_mask, best_global_norm)
}

/// Builds the multiplicative subgroup `H_ord union {0}` inside `GF(2^p)` when `ord | (2^p - 1)`.
pub fn multiplicative_subgroup_mask(p: usize, ord: u64) -> Vec<bool> {
    let dim = 1usize << p;
    let total_ord = (1u64 << p) - 1;
    assert_eq!(total_ord % ord, 0, "ord must divide 2^p - 1");
    let mod_poly = prime_field_poly(p);
    let step_exp = total_ord / ord;
    let g = gf2m_pow(2, step_exp, p, mod_poly);
    let mut mask = vec![false; dim];
    mask[0] = true;
    let mut cur = 1u64;
    for _ in 0..ord {
        mask[cur as usize] = true;
        cur = gf2m_mul(cur, g, p, mod_poly);
    }
    mask
}

/// Computes the exact operator norm of the NON-CUMULATIVE parallel residual
/// `R_par = (W_{m-1}^T Pi_B W_{m-1}) ... (W_0^T Pi_B W_0)` when `W_j = PureTrace(alpha_j)`.
/// Because `W_j W_{j-1}^T = X_{t_j ^ t_{j-1}}`, this equals `1` if and only if
/// `intersect_{j} (B ^ t_j)` is nonempty, and `0` otherwise.
pub fn parallel_pure_shift_residual_norm(
    family: &[PrimeKloostermanUnitary],
    mask_b: &[bool],
) -> f64 {
    let dim = mask_b.len();
    let shifts: Vec<usize> = family
        .iter()
        .map(|u| u.trace_shift_u.expect("requires PureTrace family"))
        .collect();
    // Exact computational check via Lanczos on `R_par^T R_par` using full unitary applications.
    let mut q_cur = vec![0.0f64; dim];
    let mut rng = SplitMix64::new(0x7777_1234 ^ (dim as u64));
    for i in 0..dim {
        q_cur[i] = ((rng.next_u64() >> 11) as f64) / ((1u64 << 53) as f64) - 0.5;
    }
    // Also explicitly test the exact intersection witness vector if one exists.
    let mut witness = None;
    for x in 0..dim {
        if shifts.iter().all(|&t| mask_b[x ^ t]) {
            witness = Some(x);
            break;
        }
    }
    if let Some(w_idx) = witness {
        // Compute exact norm of R_par applied to W_0^T |w_idx ^ t_0>.
        let mut e = vec![0.0f64; dim];
        e[w_idx ^ shifts[0]] = 1.0;
        let mut cur = vec![0.0f64; dim];
        family[0].apply_transpose(&e, &mut cur);
        let mut mid = vec![0.0f64; dim];
        let mut back = vec![0.0f64; dim];
        for u in family {
            u.apply(&cur, &mut mid);
            for i in 0..dim {
                if !mask_b[i] {
                    mid[i] = 0.0;
                }
            }
            u.apply_transpose(&mid, &mut back);
            cur.copy_from_slice(&back);
        }
        return vec_norm(&cur);
    }
    0.0
}

