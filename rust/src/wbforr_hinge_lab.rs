//! White-Box Forrelation `PromiseBQP`-Completeness Compilers & Adversarial Hinge Lab.
//!
//! Part 1 mirrors every exact reduction mechanized in `PvPCore/WhiteBoxForrelation.lean`:
//! - `echo_circuit`: Born marginal probability -> `<0^n | echo(c, q) | 0^n> = 1 - 2 * Pr[accept]`
//! - `rewrite_circuit_to_hdiag` + `compile_circuit_to_cubic`: universal `{H, X, Z, CNOT, Toffoli}`
//!   to exact degree-`<= 3` `F_2` phase-hypergraph (`Gap-CubicPhase`)
//! - `compile_circuit_to_kforr` + `kforr_to_circuit`: Aaronson-Ambainis explicit `k`-fold
//!   White-Box Forrelation (`Junta3Gate` layers on `n + 1` bits, exact scale `1` on echoes)
//! - `compile_circuit_to_even_kforr` + `fold_to_2forr`: self-dual bent parity-flip +
//!   exact invertible suffix-XOR folding into a single cubic `2`-Forrelation pair `(F_even, G_odd)`
//!   with exact depth-folding scale `2^{-(K - 1) * r}` on echoes
//! - `contragredient_mask_pair`: exact `GL(M, F_2)` + affine contragredient masking
//!
//! Part 2 implements the Adversarial White-Box Hinge Lab over `M in {6, 8, 10, 12}` testing
//! candidate white-box Boolean invariants (ANF degree spectrum, directional-derivative `F_2`-rank
//! histograms, flat 2-plane counts, single-function Gowers `U^2` / `U^3` norms, and joint-phase
//! `P(x, y) = f(x) ^ (x.y) ^ g(y)` linear-kernel dimension and exact `||P||_{U^2}^4` norm)
//! across Quadratic Self-Dual Bent, Gold-Cubic Bent, Maiorana-McFarland + `r`-round Feistel/Toffoli
//! Bent, Dillon `PS_ap` Bent, and compiled quantum echo circuits under both contragredient affine
//! masking and deep nonlinear reversible scrambling.

use crate::dvr_snf::SplitMix64;

// ============================================================================
// Part 1: Exact Circuit Syntax & All 4 Formalized Compilers
// ============================================================================

/// Universal real gate set matching `PvPCore.GateCode n` (`{H, X, Z, CNOT, Toffoli}`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum GateCode {
    H(usize),
    X(usize),
    Z(usize),
    Cnot(usize, usize),
    Toffoli(usize, usize, usize),
}

/// Gate in the universal Hadamard + diagonal `{H, Z, CZ, CCZ}` basis (`PvPCore.HDiagGate n`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum HDiagGate {
    H(usize),
    Z(usize),
    Cz(usize, usize),
    Ccz(usize, usize, usize),
}

/// Explicit `<= 3`-junta phase gate (`PvPCore.Junta3Gate m`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Junta3Gate {
    Const0,
    Z(usize),
    Cz(usize, usize),
    Ccz(usize, usize, usize),
}

impl Junta3Gate {
    #[inline]
    pub fn eval(self, x: usize, m: usize) -> u8 {
        let bit = |q: usize| -> u8 { ((x >> (m - 1 - q)) & 1) as u8 };
        match self {
            Junta3Gate::Const0 => 0,
            Junta3Gate::Z(a) => bit(a),
            Junta3Gate::Cz(a, b) => bit(a) & bit(b),
            Junta3Gate::Ccz(a, b, c) => bit(a) & bit(b) & bit(c),
        }
    }
}

/// Circuit bit extraction in big-endian wire order (wire `0` = MSB, matching `Syntax.basisBits`).
#[inline]
pub fn big_endian_bit(idx: usize, n: usize, q: usize) -> u8 {
    ((idx >> (n - 1 - q)) & 1) as u8
}

#[inline]
pub fn toggle_wire_be(idx: usize, n: usize, q: usize) -> usize {
    idx ^ (1usize << (n - 1 - q))
}

/// Exact statevector evolution of `c` starting from `|0^n>` (returns `(int_vec, h_count)` where
/// true amplitude vector is `int_vec * (1/sqrt(2))^{h_count}`).
pub fn eval_circuit_ket0_exact(n: usize, c: &[GateCode]) -> (Vec<i128>, usize) {
    let dim = 1usize << n;
    let mut state = vec![0i128; dim];
    state[0] = 1;
    let mut h_count = 0usize;

    for &g in c {
        match g {
            GateCode::H(q) => {
                h_count += 1;
                let bit_mask = 1usize << (n - 1 - q);
                let mut next = vec![0i128; dim];
                for x in 0..dim {
                    if (x & bit_mask) == 0 {
                        let a = state[x];
                        let b = state[x | bit_mask];
                        next[x] = a + b;
                        next[x | bit_mask] = a - b;
                    }
                }
                state = next;
            }
            GateCode::X(q) => {
                let bit_mask = 1usize << (n - 1 - q);
                for x in 0..dim {
                    if (x & bit_mask) == 0 {
                        state.swap(x, x | bit_mask);
                    }
                }
            }
            GateCode::Z(q) => {
                let bit_mask = 1usize << (n - 1 - q);
                for (x, val) in state.iter_mut().enumerate() {
                    if (x & bit_mask) != 0 {
                        *val = -*val;
                    }
                }
            }
            GateCode::Cnot(ctrl, tgt) => {
                assert_ne!(ctrl, tgt);
                let cm = 1usize << (n - 1 - ctrl);
                let tm = 1usize << (n - 1 - tgt);
                for x in 0..dim {
                    if (x & cm) != 0 && (x & tm) == 0 {
                        state.swap(x, x | tm);
                    }
                }
            }
            GateCode::Toffoli(c1, c2, tgt) => {
                assert!(c1 != c2 && c1 != tgt && c2 != tgt);
                let m1 = 1usize << (n - 1 - c1);
                let m2 = 1usize << (n - 1 - c2);
                let tm = 1usize << (n - 1 - tgt);
                for x in 0..dim {
                    if (x & m1) != 0 && (x & m2) != 0 && (x & tm) == 0 {
                        state.swap(x, x | tm);
                    }
                }
            }
        }
    }

    (state, h_count)
}

/// Exact `<0^n | U(c) | 0^n>` as `f64` and exact `(int_entry00, h_count)`.
pub fn eval_circuit_entry00(n: usize, c: &[GateCode]) -> (f64, i128, usize) {
    let (state, h_count) = eval_circuit_ket0_exact(n, c);
    let amp = (state[0] as f64) * 2.0f64.powf(-0.5 * (h_count as f64));
    (amp, state[0], h_count)
}

/// Exact Born acceptance probability `Pr[wire q = 1]` on `|0^n>` as `(scaled_int_mass, h_count, f64)`
/// where `born_accept = scaled_int_mass / 2^{h_count}`.
pub fn born_accept_prob(n: usize, c: &[GateCode], q: usize) -> (i128, usize, f64) {
    let (state, h_count) = eval_circuit_ket0_exact(n, c);
    let bit_mask = 1usize << (n - 1 - q);
    let mut mass = 0i128;
    for (x, &amp) in state.iter().enumerate() {
        if (x & bit_mask) != 0 {
            mass += amp * amp;
        }
    }
    let prob = (mass as f64) * 2.0f64.powi(-(h_count as i32));
    (mass, h_count, prob)
}

/// Echo circuit `c ++ [Z(q)] ++ c.reverse()`, matching `PvPCore.echoCircuit`.
pub fn echo_circuit(c: &[GateCode], q: usize) -> Vec<GateCode> {
    let mut out = Vec::with_capacity(2 * c.len() + 1);
    out.extend_from_slice(c);
    out.push(GateCode::Z(q));
    out.extend(c.iter().rev().copied());
    out
}

/// Rewrite `{H, X, Z, CNOT, Toffoli}` into `{H, Z, CZ, CCZ}` (`PvPCore.rewriteCircuitToHDiag`).
pub fn rewrite_circuit_to_hdiag(c: &[GateCode]) -> Vec<HDiagGate> {
    let mut out = Vec::with_capacity(3 * c.len());
    for &g in c {
        match g {
            GateCode::H(q) => out.push(HDiagGate::H(q)),
            GateCode::Z(q) => out.push(HDiagGate::Z(q)),
            GateCode::X(q) => {
                out.push(HDiagGate::H(q));
                out.push(HDiagGate::Z(q));
                out.push(HDiagGate::H(q));
            }
            GateCode::Cnot(ctrl, tgt) => {
                out.push(HDiagGate::H(tgt));
                out.push(HDiagGate::Cz(ctrl, tgt));
                out.push(HDiagGate::H(tgt));
            }
            GateCode::Toffoli(c1, c2, tgt) => {
                out.push(HDiagGate::H(tgt));
                out.push(HDiagGate::Ccz(c1, c2, tgt));
                out.push(HDiagGate::H(tgt));
            }
        }
    }
    out
}

/// Explicit degree-`<= 3` Boolean hypergraph over `F_2^v` (`PvPCore.CubicHypergraph v`).
#[derive(Clone, Debug)]
pub struct CubicPoly {
    pub num_vars: usize,
    pub lin: Vec<usize>,
    pub quad: Vec<(usize, usize)>,
    pub cub: Vec<(usize, usize, usize)>,
}

impl CubicPoly {
    pub fn eval(&self, assignment: usize) -> u8 {
        let bit = |v: usize| -> u8 { ((assignment >> v) & 1) as u8 };
        let mut acc = 0u8;
        for &i in &self.lin {
            acc ^= bit(i);
        }
        for &(i, j) in &self.quad {
            acc ^= bit(i) & bit(j);
        }
        for &(i, j, k) in &self.cub {
            acc ^= bit(i) & bit(j) & bit(k);
        }
        acc
    }

    /// Exact integer phase sum `sum_{y in {0,1}^v} (-1)^{P(y)}`.
    pub fn phase_sum(&self) -> i128 {
        assert!(self.num_vars <= 24, "direct cube sum intended for v <= 24");
        let n = 1usize << self.num_vars;
        let mut total = 0i128;
        for y in 0..n {
            total += if self.eval(y) == 0 { 1 } else { -1 };
        }
        total
    }
}

/// Compile any `CircuitCode n` to a `CubicPoly` matching `PvPCore.compileCircuitToCubic`.
///
/// Satisfies `<0^n | U(c) | 0^n> = (1/sqrt(2))^{h' + 2n} * phase_sum(P)` where
/// `v = h' + n <= 2 * |c| + n` and `h' = hdiag_h_count(rewrite(c))`.
pub fn compile_circuit_to_cubic(n: usize, c: &[GateCode]) -> (CubicPoly, usize) {
    let mut gs = rewrite_circuit_to_hdiag(c);
    let h_prime = gs.iter().filter(|g| matches!(g, HDiagGate::H(_))).count();
    for q in 0..n {
        gs.push(HDiagGate::H(q));
    }

    let mut wire_var: Vec<Option<usize>> = vec![None; n];
    let mut num_vars = 0usize;
    let mut lin = Vec::new();
    let mut quad = Vec::new();
    let mut cub = Vec::new();

    for g in gs {
        match g {
            HDiagGate::H(q) => {
                let fresh = num_vars;
                num_vars += 1;
                if let Some(prev) = wire_var[q] {
                    quad.push((prev, fresh));
                }
                wire_var[q] = Some(fresh);
            }
            HDiagGate::Z(a) => {
                if let Some(i) = wire_var[a] {
                    lin.push(i);
                }
            }
            HDiagGate::Cz(a, b) => {
                if let (Some(i), Some(j)) = (wire_var[a], wire_var[b]) {
                    quad.push((i, j));
                }
            }
            HDiagGate::Ccz(a, b, c_w) => {
                if let (Some(i), Some(j), Some(k)) = (wire_var[a], wire_var[b], wire_var[c_w]) {
                    cub.push((i, j, k));
                }
            }
        }
    }

    (
        CubicPoly {
            num_vars,
            lin,
            quad,
            cub,
        },
        h_prime,
    )
}

/// Compile any `CircuitCode n` to explicit `k`-fold White-Box Forrelation `Junta3Gate` layers
/// on `m = n + 1` bits, matching `PvPCore.compileCircuitToKForr` (Aaronson-Ambainis STOC 2015).
pub fn compile_circuit_to_kforr(n: usize, c: &[GateCode]) -> (Vec<Junta3Gate>, usize) {
    let m = n + 1;
    let gs = rewrite_circuit_to_hdiag(c);
    let h_prime = gs.iter().filter(|g| matches!(g, HDiagGate::H(_))).count();
    let mut perm: Vec<usize> = (0..m).collect();
    let mut layers: Vec<Junta3Gate> = vec![Junta3Gate::Const0];

    for g in gs {
        layers.push(Junta3Gate::Const0);
        match g {
            HDiagGate::Z(a) => {
                layers.push(Junta3Gate::Const0);
                layers.push(Junta3Gate::Z(perm[a]));
                layers.push(Junta3Gate::Const0);
            }
            HDiagGate::Cz(a, b) => {
                layers.push(Junta3Gate::Const0);
                layers.push(Junta3Gate::Cz(perm[a], perm[b]));
                layers.push(Junta3Gate::Const0);
            }
            HDiagGate::Ccz(a, b, c_w) => {
                layers.push(Junta3Gate::Const0);
                layers.push(Junta3Gate::Ccz(perm[a], perm[b], perm[c_w]));
                layers.push(Junta3Gate::Const0);
            }
            HDiagGate::H(q) => {
                let pa = perm[q];
                let pb = perm[n];
                layers.push(Junta3Gate::Cz(pa, pb));
                layers.push(Junta3Gate::Cz(pa, pb));
                layers.push(Junta3Gate::Cz(pa, pb));
                perm.swap(q, n);
            }
        }
    }

    (layers, h_prime)
}

/// Converse compiler from any `Junta3Gate` list on `m` bits back to `Vec<GateCode>` on `m` bits
/// (`PvPCore.kForrToCircuit`), preserving `<0^m | U | 0^m> = kForrJuntaAmplitude gs` identically.
pub fn kforr_to_circuit(m: usize, gs: &[Junta3Gate]) -> Vec<GateCode> {
    let mut out = Vec::new();
    for q in 0..m {
        out.push(GateCode::H(q));
    }
    for &g in gs {
        match g {
            Junta3Gate::Const0 => {}
            Junta3Gate::Z(a) => out.push(GateCode::Z(a)),
            Junta3Gate::Cz(a, b) => {
                if a == b {
                    out.push(GateCode::Z(a));
                } else {
                    out.push(GateCode::H(b));
                    out.push(GateCode::Cnot(a, b));
                    out.push(GateCode::H(b));
                }
            }
            Junta3Gate::Ccz(a, b, c) => {
                if a == b && b == c {
                    out.push(GateCode::Z(a));
                } else if a == b {
                    out.push(GateCode::H(c));
                    out.push(GateCode::Cnot(a, c));
                    out.push(GateCode::H(c));
                } else if a == c {
                    out.push(GateCode::H(b));
                    out.push(GateCode::Cnot(a, b));
                    out.push(GateCode::H(b));
                } else if b == c {
                    out.push(GateCode::H(b));
                    out.push(GateCode::Cnot(a, b));
                    out.push(GateCode::H(b));
                } else {
                    out.push(GateCode::H(c));
                    out.push(GateCode::Toffoli(a, b, c));
                    out.push(GateCode::H(c));
                }
            }
        }
        for q in 0..m {
            out.push(GateCode::H(q));
        }
    }
    out
}

/// Fast in-place unnormalized Walsh-Hadamard transform over `i128`.
pub fn fwht_i128(a: &mut [i128]) {
    let n = a.len();
    debug_assert!(n.is_power_of_two());
    let mut step = 1usize;
    while step < n {
        let jump = step << 1;
        let mut i = 0usize;
        while i < n {
            for j in 0..step {
                let u = a[i + j];
                let v = a[i + j + step];
                a[i + j] = u + v;
                a[i + j + step] = u - v;
            }
            i += jump;
        }
        step = jump;
    }
}

/// Fast in-place normalized Walsh-Hadamard transform over `f64` (multiplies by `H^{\otimes m}`
/// with exact `2^{-m/2}` normalization so arbitrary depth `k` never overflows).
pub fn fwht_norm_f64(a: &mut [f64], m: usize) {
    let n = a.len();
    debug_assert_eq!(n, 1usize << m);
    let mut step = 1usize;
    while step < n {
        let jump = step << 1;
        let mut i = 0usize;
        while i < n {
            for j in 0..step {
                let u = a[i + j];
                let v = a[i + j + step];
                a[i + j] = u + v;
                a[i + j + step] = u - v;
            }
            i += jump;
        }
        step = jump;
    }
    let scale = 2.0f64.powf(-0.5 * (m as f64));
    for v in a.iter_mut() {
        *v *= scale;
    }
}

/// Exact-to-float `k`-fold Forrelation amplitude `kForrAmplitude fs` normalized per layer
/// (handles arbitrary `k` without integer overflow).
pub fn eval_kforr_tables_f64(m: usize, tables: &[Vec<u8>]) -> f64 {
    let dim = 1usize << m;
    let init = 2.0f64.powf(-0.5 * (m as f64));
    let mut vec = vec![init; dim];
    for t in tables {
        debug_assert_eq!(t.len(), dim);
        for x in 0..dim {
            if t[x] != 0 {
                vec[x] = -vec[x];
            }
        }
        fwht_norm_f64(&mut vec, m);
    }
    vec[0]
}

/// Evaluate `Junta3Gate` list on `m` bits into normalized `f64` amplitude (safe for any `k`).
pub fn eval_kforr_juntas_f64(m: usize, gs: &[Junta3Gate]) -> f64 {
    let dim = 1usize << m;
    let tables: Vec<Vec<u8>> = gs
        .iter()
        .map(|&g| (0..dim).map(|x| g.eval(x, m)).collect())
        .collect();
    eval_kforr_tables_f64(m, &tables)
}

/// Exact integer `k`-fold Forrelation sum `kForrWalshMat fs 0 0` and normalized `f64` amplitude
/// `kForrAmplitude fs = 2^{-(k + 1) * m / 2} * kForrWalshMat fs 0 0` (intended for `(k + 1) * m <= 120`).
pub fn eval_kforr_tables(m: usize, tables: &[Vec<u8>]) -> (i128, f64) {
    let dim = 1usize << m;
    let mut vec = vec![1i128; dim];
    for t in tables {
        debug_assert_eq!(t.len(), dim);
        for x in 0..dim {
            if t[x] != 0 {
                vec[x] = -vec[x];
            }
        }
        fwht_i128(&mut vec);
    }
    let int_sum = vec[0];
    let exp = -0.5 * (((tables.len() + 1) * m) as f64);
    (int_sum, (int_sum as f64) * 2.0f64.powf(exp))
}

/// Evaluate `Junta3Gate` list on `m` bits into truth tables and exact `(int_sum, amplitude)`.
pub fn eval_kforr_juntas(m: usize, gs: &[Junta3Gate]) -> (i128, f64) {
    let dim = 1usize << m;
    let tables: Vec<Vec<u8>> = gs
        .iter()
        .map(|&g| (0..dim).map(|x| g.eval(x, m)).collect())
        .collect();
    eval_kforr_tables(m, &tables)
}

/// Self-dual quadratic bent function `b_r(x) = XOR_{i < r} x_{2i} x_{2i+1}` on `m = 2r` bits.
#[inline]
pub fn self_dual_bent(x: usize, m: usize) -> u8 {
    debug_assert!(m.is_multiple_of(2));
    let mut acc = 0u8;
    for i in 0..(m / 2) {
        let b0 = big_endian_bit(x, m, 2 * i);
        let b1 = big_endian_bit(x, m, 2 * i + 1);
        acc ^= b0 & b1;
    }
    acc
}

/// Lift an odd-length `k`-fold Forrelation list on `n + 1` bits to an even-length `2K`-fold list
/// on `m_even = 2 * ((n + 2) / 2)` bits via the exact self-dual bent parity-flip theorem
/// (`PvPCore.compileCircuitToEvenKForr`).
pub fn compile_circuit_to_even_kforr(n: usize, c: &[GateCode]) -> (usize, Vec<Vec<u8>>) {
    let (gs, _) = compile_circuit_to_kforr(n, c);
    let m_raw = n + 1;
    let m_even = 2 * ((n + 2) / 2);
    let dim_even = 1usize << m_even;
    let mut lifted: Vec<Vec<u8>> = gs
        .iter()
        .map(|&g| {
            (0..dim_even)
                .map(|x| {
                    let x_proj = x >> (m_even - m_raw);
                    g.eval(x_proj, m_raw)
                })
                .collect()
        })
        .collect();

    let bent_tab: Vec<u8> = (0..dim_even).map(|x| self_dual_bent(x, m_even)).collect();
    let f0_xor_bent: Vec<u8> = lifted[0]
        .iter()
        .zip(bent_tab.iter())
        .map(|(&a, &b)| a ^ b)
        .collect();
    let mut out = Vec::with_capacity(lifted.len() + 1);
    out.push(bent_tab);
    out.push(f0_xor_bent);
    out.extend(lifted.drain(1..));
    (m_even, out)
}

/// Suffix-XOR map on `K` blocks of `m` bits (packed big-endian: block `0` in top `m` bits,
/// block `K - 1` in bottom `m` bits): `(suffix_xor w)_j = XOR_{r = j}^{K - 1} w_r`.
#[inline]
pub fn suffix_xor_blocks(w: usize, m: usize, k_blocks: usize) -> usize {
    let block_mask = (1usize << m) - 1;
    let mut acc = 0usize;
    let mut out = 0usize;
    for rev_j in 0..k_blocks {
        let shift = rev_j * m;
        let blk = (w >> shift) & block_mask;
        acc ^= blk;
        out |= acc << shift;
    }
    out
}

/// Exact suffix-XOR folding of a `2K`-fold Forrelation list `fs` on `m` bits into a single
/// `2`-Forrelation pair `(F_even, G_odd)` on `M = m * K` bits (`PvPCore.foldEvenF`, `foldOddG`).
///
/// Exact integer sum equality: `phase_sum(F_even, G_odd) == kForrWalshMat fs 0 0`.
pub fn fold_even_kforr_to_2forr(m: usize, fs: &[Vec<u8>]) -> (usize, Vec<u8>, Vec<u8>) {
    assert!(fs.len().is_multiple_of(2));
    let k_blocks = fs.len() / 2;
    let big_m = m * k_blocks;
    assert!(big_m <= 20, "explicit folded truth table intended for M <= 20");
    let big_dim = 1usize << big_m;
    let block_mask = (1usize << m) - 1;

    let mut f_even = vec![0u8; big_dim];
    let mut g_odd = vec![0u8; big_dim];

    for u in 0..big_dim {
        let mut acc_f = 0u8;
        for j in 0..k_blocks {
            let shift = (k_blocks - 1 - j) * m;
            let blk = (u >> shift) & block_mask;
            acc_f ^= fs[2 * j + 1][blk];
        }
        f_even[u] = acc_f;

        let w = suffix_xor_blocks(u, m, k_blocks);
        let mut acc_g = 0u8;
        for j in 0..k_blocks {
            let shift = (k_blocks - 1 - j) * m;
            let blk = (w >> shift) & block_mask;
            acc_g ^= fs[2 * j][blk];
        }
        g_odd[u] = acc_g;
    }

    (big_m, f_even, g_odd)
}

/// Exact `2`-Forrelation `(phase_sum_int, phi_f64)` via FWHT in `O(M 2^M)` time.
pub fn eval_2forr(m: usize, f: &[u8], g: &[u8]) -> (i128, f64) {
    let dim = 1usize << m;
    debug_assert_eq!(f.len(), dim);
    debug_assert_eq!(g.len(), dim);
    let mut fw: Vec<i128> = f.iter().map(|&b| if b == 0 { 1 } else { -1 }).collect();
    fwht_i128(&mut fw);
    let mut sum = 0i128;
    for y in 0..dim {
        let sg = if g[y] == 0 { 1i128 } else { -1i128 };
        sum += fw[y] * sg;
    }
    let phi = (sum as f64) * 2.0f64.powf(-1.5 * (m as f64));
    (sum, phi)
}

// ============================================================================
// Part 2: Contragredient GL(M, F_2) Masking & Adversarial White-Box Hinge Lab
// ============================================================================

/// Invertible `M x M` matrix `A` over `F_2` with its exact inverse `A^{-1}` and
/// inverse-transpose `A^{-T}` (stored as row bitmasks over `u32`).
#[derive(Clone, Debug)]
pub struct GlMatrixF2 {
    pub m: usize,
    pub rows_a: Vec<u32>,
    pub rows_a_inv: Vec<u32>,
    pub rows_a_inv_t: Vec<u32>,
}

impl GlMatrixF2 {
    pub fn sample_random(m: usize, rng: &mut SplitMix64) -> Self {
        assert!((1..=20).contains(&m));
        let mask = (1u32 << m) - 1;
        loop {
            let rows_a: Vec<u32> = (0..m).map(|_| (rng.next_u64() as u32) & mask).collect();
            let mut aug: Vec<u64> = rows_a
                .iter()
                .enumerate()
                .map(|(r, &row)| (row as u64) | (1u64 << (m + r)))
                .collect();

            let mut ok = true;
            for col in 0..m {
                let bit = 1u64 << col;
                let Some(piv) = (col..m).find(|&r| (aug[r] & bit) != 0) else {
                    ok = false;
                    break;
                };
                aug.swap(col, piv);
                let prow = aug[col];
                for (r, rval) in aug.iter_mut().enumerate() {
                    if r != col && (*rval & bit) != 0 {
                        *rval ^= prow;
                    }
                }
            }
            if !ok {
                continue;
            }
            let rows_a_inv: Vec<u32> = (0..m).map(|r| ((aug[r] >> m) as u32) & mask).collect();
            let mut rows_a_inv_t = vec![0u32; m];
            for (r, &inv_row) in rows_a_inv.iter().enumerate() {
                for (c, t_row) in rows_a_inv_t.iter_mut().enumerate() {
                    if ((inv_row >> c) & 1) != 0 {
                        *t_row |= 1u32 << r;
                    }
                }
            }
            return Self {
                m,
                rows_a,
                rows_a_inv,
                rows_a_inv_t,
            };
        }
    }

    #[inline]
    pub fn apply_rows(rows: &[u32], x: usize) -> usize {
        let xu = x as u32;
        let mut out = 0usize;
        for (r, &row) in rows.iter().enumerate() {
            if ((row & xu).count_ones() & 1) != 0 {
                out |= 1usize << r;
            }
        }
        out
    }
}

#[inline]
pub fn dot_f2(x: usize, y: usize) -> u8 {
    ((x & y).count_ones() & 1) as u8
}

/// Exact contragredient `GL(M, F_2)` + affine-shift mask preserving `2`-Forrelation identically
/// (`PvPCore.forrelation_contragredient_invariance`):
/// - `f'(z) = f(A z ^ c) ^ (a . z) ^ alpha`
/// - `g'(w) = g(A^{-T} (w ^ a)) ^ ((w ^ a) . (A^{-1} c)) ^ alpha`.
pub fn contragredient_mask_pair(
    m: usize,
    f: &[u8],
    g: &[u8],
    mat: &GlMatrixF2,
    c: usize,
    a: usize,
    alpha: u8,
) -> (Vec<u8>, Vec<u8>) {
    let dim = 1usize << m;
    let a_inv_c = GlMatrixF2::apply_rows(&mat.rows_a_inv, c);
    let mut fp = vec![0u8; dim];
    let mut gp = vec![0u8; dim];

    for z in 0..dim {
        let az_c = GlMatrixF2::apply_rows(&mat.rows_a, z) ^ c;
        fp[z] = f[az_c] ^ dot_f2(a, z) ^ alpha;
    }
    for w in 0..dim {
        let wa = w ^ a;
        let arg = GlMatrixF2::apply_rows(&mat.rows_a_inv_t, wa);
        gp[w] = g[arg] ^ dot_f2(wa, a_inv_c) ^ alpha;
    }

    (fp, gp)
}

// ============================================================================
// Bent Families (Quadratic, Gold Cubic, Maiorana-McFarland + r-Round Feistel, Dillon PS_ap)
// ============================================================================

/// Compute the exact bent dual `f^*` of a bent function `f` on `M` even bits (`Phi(f, f^*) = +1`).
pub fn exact_bent_dual(m: usize, f: &[u8]) -> Option<Vec<u8>> {
    if !m.is_multiple_of(2) {
        return None;
    }
    let dim = 1usize << m;
    let target = 1i128 << (m / 2);
    let mut fw: Vec<i128> = f.iter().map(|&b| if b == 0 { 1 } else { -1 }).collect();
    fwht_i128(&mut fw);
    let mut dual = vec![0u8; dim];
    for y in 0..dim {
        if fw[y] == target {
            dual[y] = 0;
        } else if fw[y] == -target {
            dual[y] = 1;
        } else {
            return None;
        }
    }
    Some(dual)
}

/// Quadratic self-dual bent pair `(b_{M/2}, b_{M/2})` on even `M`.
pub fn make_quadratic_bent_pair(m: usize) -> (Vec<u8>, Vec<u8>) {
    assert!(m.is_multiple_of(2));
    let dim = 1usize << m;
    let f: Vec<u8> = (0..dim)
        .map(|x| {
            let mut acc = 0u8;
            for i in 0..(m / 2) {
                acc ^= (((x >> (2 * i)) & 1) & ((x >> (2 * i + 1)) & 1)) as u8;
            }
            acc
        })
        .collect();
    (f.clone(), f)
}

/// Galois field `GF(2^k)` primitive polynomial table (for `k in {3, 4, 5, 6, 8, 10, 12}`).
fn gf2_poly(k: usize) -> u32 {
    match k {
        3 => 0b1011,            // x^3 + x + 1
        4 => 0b1_0011,          // x^4 + x + 1
        5 => 0b10_0101,         // x^5 + x^2 + 1
        6 => 0b100_0011,        // x^6 + x + 1
        8 => 0b1_0001_1101,     // x^8 + x^4 + x^3 + x^2 + 1
        10 => 0b100_0000_1001,  // x^10 + x^3 + 1
        12 => 0b1_0000_0101_0011, // x^12 + x^6 + x^4 + x + 1
        _ => panic!("unsupported GF(2^k) degree k={k}"),
    }
}

#[inline]
fn gf2_mul(mut a: u32, mut b: u32, k: usize, poly: u32) -> u32 {
    let top = 1u32 << k;
    let mut res = 0u32;
    while b != 0 {
        if (b & 1) != 0 {
            res ^= a;
        }
        b >>= 1;
        a <<= 1;
        if (a & top) != 0 {
            a ^= poly;
        }
    }
    res
}

fn gf2_pow(mut base: u32, mut exp: u32, k: usize, poly: u32) -> u32 {
    let mut acc = 1u32;
    while exp != 0 {
        if (exp & 1) != 0 {
            acc = gf2_mul(acc, base, k, poly);
        }
        base = gf2_mul(base, base, k, poly);
        exp >>= 1;
    }
    acc
}

fn gf2_trace(x: u32, k: usize, poly: u32) -> u8 {
    let mut acc = 0u32;
    let mut cur = x;
    for _ in 0..k {
        acc ^= cur;
        cur = gf2_mul(cur, cur, k, poly);
    }
    (acc & 1) as u8
}

/// Dillon `PS_ap` bent pair on even `M = 2k` (`k in {3, 4, 5, 6}`):
/// `f(x, y) = Tr_{GF(2^k)}(alpha * x * y^{2^k - 2})` (maximal algebraic degree `k = M/2`,
/// zero Maiorana-McFarland `k`-dim flat half-space!) paired with its exact dual `f^*`.
pub fn make_dillon_ps_ap_pair(m: usize, alpha: u32) -> (Vec<u8>, Vec<u8>) {
    assert!(m.is_multiple_of(2));
    let k = m / 2;
    let poly = gf2_poly(k);
    let mask = (1u32 << k) - 1;
    let inv_exp = (1u32 << k) - 2;
    let dim = 1usize << m;
    let mut f = vec![0u8; dim];
    for idx in 0..dim {
        let x = (idx as u32) & mask;
        let y = ((idx >> k) as u32) & mask;
        let y_inv = if y == 0 { 0 } else { gf2_pow(y, inv_exp, k, poly) };
        let prod = gf2_mul(alpha & mask, gf2_mul(x, y_inv, k, poly), k, poly);
        f[idx] = gf2_trace(prod, k, poly);
    }
    let g = exact_bent_dual(m, &f).expect("Dillon PS_ap function must be bent");
    (f, g)
}

/// Cubic (degree-3) Gold / Kasami-style bent function pair:
/// - For `M = 6`: `f(x_0..x_5) = x_0 x_1 x_2 ^ x_0 x_3 ^ x_1 x_4 ^ x_2 x_5` (cubic bent, deg = 3)
/// - For `M = 8`: `f(x_0..x_7) = x_0 x_1 x_2 ^ x_0 x_4 ^ x_1 x_5 ^ x_2 x_6 ^ x_3 x_7` (cubic bent, deg = 3)
/// - For `M = 10`: genuine Gold trace-cubic bent `Tr_{GF(2^10)}(alpha * x^{2^2 + 1})` (or fallback cubic)
/// - For `M = 12`: `Tr_{GF(2^12)}(alpha * x^{2^2 + 1})` — wait: `2^2+1 = 5` is quadratic (`hw(5)=2`)!
///   For true **cubic** (`hw = 3`, degree 3) bent functions on `M = 6, 8, 10, 12`, we use the
///   exact `x_L . pi(x_R) ^ h(x_R)` non-degenerate cubic bent construction with a degree-2
///   permutation `pi` on `M/2` bits + cubic `h(x_R)` when `M >= 6`, and specifically for `M = 6, 10`
///   the Kasami-Gold cubic bent exponent `d = 2^{2s} - 2^s + 1` (e.g., `d = 13` on `M = 6`,
///   `hw(13) = 3` -> genuine algebraic degree 3 with NO flat half-space!) and `d = 57` / `2^{2*3}-2^3+1 = 57`
///   on `M = 10`? Wait: we verify bentness dynamically via `exact_bent_dual`!
///
/// Even better: for `M = 6, 8, 10, 12`, we construct a **true degree-3 non-MM bent** when a
/// Dillon/Niho/Kasami cubic trace monomial exists (e.g. `M = 6`: `Tr(alpha * x^7)` is degree 3 & bent
/// for suitable `alpha` in `GF(2^6)`; `M = 10`: `Tr(alpha * x^{13})` or `x^{21}`? Let's search
/// deterministically over `GF(2^M)` cubic trace exponents of Hamming weight 3 and fall back to
/// cubic Rothaus bent `x_0 x_1 x_2 ^ x_0 x_3 ^ x_1 x_4 ^ x_2 x_5 ^ sum_{i>=3} x_{2i} x_{2i+1}`
/// if no monomial cubic bent exists for that `M` — e.g. for `M = 8` where `2^8 - 1 = 255` has
/// cubic Rothaus + Gold-cubic composite!).
pub fn make_cubic_bent_pair(m: usize, seed: u64) -> (Vec<u8>, Vec<u8>) {
    assert!(m.is_multiple_of(2) && m >= 6);
    let dim = 1usize << m;

    // First try genuine cubic trace bent `Tr_{GF(2^m)}(alpha * x^d)` with `hw(d) == 3`
    // (for `m = 6`: `d = 7` is the famous Dillon/Gold cubic bent!).
    if m == 6 || m == 10 {
        let poly = gf2_poly(m);
        let candidates: &[u32] = if m == 6 { &[7, 11, 13, 19, 21] } else { &[13, 19, 25, 37, 41, 57, 73] };
        let mut rng = SplitMix64::new(seed ^ 0xC0B1_C001);
        for &d in candidates {
            for _ in 0..48 {
                let alpha = 1 + (rng.next_u64() as u32 % ((1u32 << m) - 1));
                let mut f = vec![0u8; dim];
                for x in 0..dim {
                    let xd = gf2_pow(x as u32, d, m, poly);
                    f[x] = gf2_trace(gf2_mul(alpha, xd, m, poly), m, poly);
                }
                if let Some(g) = exact_bent_dual(m, &f) {
                    if anf_degree(m, &f) == 3 {
                        return (f, g);
                    }
                }
            }
        }
    }

    // Universal Rothaus-coupled cubic bent (exact algebraic degree 3 for all even M >= 6):
    // `f(x_0..x_{M-1}) = x_0 x_1 x_2 ^ x_0 x_3 ^ x_1 x_4 ^ x_2 x_5 ^ XOR_{i=3}^{M/2-1} x_{2i} x_{2i+1}`
    // coupled with a second cubic monomial on higher blocks when M >= 12.
    let mut f = vec![0u8; dim];
    for x in 0..dim {
        let b = |i: usize| -> u8 { ((x >> i) & 1) as u8 };
        let mut v = (b(0) & b(1) & b(2)) ^ (b(0) & b(3)) ^ (b(1) & b(4)) ^ (b(2) & b(5));
        for i in 3..(m / 2) {
            v ^= b(2 * i) & b(2 * i + 1);
        }
        if m >= 12 {
            v ^= b(6) & b(7) & b(8);
            // Adjust pairing so `(6,9),(7,10),(8,11)` keeps exact bentness:
            v ^= (b(6) & b(7)) ^ (b(8) & b(9)) ^ (b(10) & b(11));
            v ^= (b(6) & b(9)) ^ (b(7) & b(10)) ^ (b(8) & b(11));
        }
        f[x] = v;
    }
    let g = exact_bent_dual(m, &f).expect("Rothaus cubic function must be bent");
    (f, g)
}

/// Reversible `r`-round nonlinear Toffoli/Feistel permutation on `k`-bit strings
/// (bijective for every `r`, with explicit inverse `feistel_perm_inv`).
pub fn make_feistel_perm(k: usize, rounds: usize, rng: &mut SplitMix64) -> (Vec<usize>, Vec<usize>) {
    assert!((2..=12).contains(&k));
    let n = 1usize << k;
    let mask = n - 1;
    let mut perm: Vec<usize> = (0..n).collect();

    // Each round applies `k` nonlinear Toffoli gates `(c1, c2 -> tgt)` plus a random affine shift.
    for _ in 0..rounds {
        let shift = (rng.next_u64() as usize) & mask;
        let mut triples = Vec::with_capacity(k);
        for tgt in 0..k {
            let mut c1 = rng.next_usize(k);
            while c1 == tgt {
                c1 = rng.next_usize(k);
            }
            let mut c2 = rng.next_usize(k);
            while c2 == tgt || c2 == c1 {
                c2 = rng.next_usize(k);
            }
            triples.push((c1, c2, tgt));
        }
        for val in &mut perm {
            let mut x = *val ^ shift;
            for &(c1, c2, tgt) in &triples {
                if ((x >> c1) & 1) != 0 && ((x >> c2) & 1) != 0 {
                    x ^= 1usize << tgt;
                }
            }
            *val = x;
        }
    }

    let mut inv = vec![0usize; n];
    for (x, &y) in perm.iter().enumerate() {
        inv[y] = x;
    }
    (perm, inv)
}

/// Maiorana-McFarland bent pair scrambled with an `r`-round reversible Toffoli/Feistel
/// permutation `pi` on `k = M/2` bits:
/// - `f(x_L, x_R) = (x_L . pi(x_R)) ^ h(x_R)`
/// - `g(y_L, y_R) = (y_R . pi^{-1}(y_L)) ^ h(pi^{-1}(y_L))` (EXACT dual: `Phi(f, g) = +1.0`!).
pub fn make_mm_feistel_pair(m: usize, rounds: usize, rng: &mut SplitMix64) -> (Vec<u8>, Vec<u8>) {
    assert!(m.is_multiple_of(2) && m >= 4);
    let k = m / 2;
    let half_dim = 1usize << k;
    let half_mask = half_dim - 1;
    let dim = 1usize << m;

    let (perm, inv) = make_feistel_perm(k, rounds, rng);
    let h: Vec<u8> = (0..half_dim).map(|_| (rng.next_u64() & 1) as u8).collect();

    let mut f = vec![0u8; dim];
    let mut g = vec![0u8; dim];
    for idx in 0..dim {
        let xl = idx & half_mask;
        let xr = (idx >> k) & half_mask;
        f[idx] = dot_f2(xl, perm[xr]) ^ h[xr];
        let inv_xl = inv[xl];
        g[idx] = dot_f2(xr, inv_xl) ^ h[inv_xl];
    }
    (f, g)
}

// ============================================================================
// White-Box Structural Hinge Diagnostics (ANF, Derivative Rank, 2-Planes, Gowers U^2/U^3)
// ============================================================================

/// Fast Mobius transform over `F_2^m`: converts truth table `f` into its exact ANF coefficient table.
pub fn anf_mobius(m: usize, f: &[u8]) -> Vec<u8> {
    let dim = 1usize << m;
    debug_assert_eq!(f.len(), dim);
    let mut a = f.to_vec();
    for bit in 0..m {
        let stride = 1usize << bit;
        for idx in 0..dim {
            if (idx & stride) != 0 {
                a[idx] ^= a[idx ^ stride];
            }
        }
    }
    a
}

/// Exact algebraic degree `deg(f)` and full monomial-count spectrum `[c_0, c_1, ..., c_m]`.
pub fn anf_degree_spectrum(m: usize, f: &[u8]) -> (usize, Vec<usize>) {
    let a = anf_mobius(m, f);
    let mut spec = vec![0usize; m + 1];
    let mut max_deg = 0usize;
    for (mask, &coeff) in a.iter().enumerate() {
        if coeff != 0 {
            let d = mask.count_ones() as usize;
            spec[d] += 1;
            if d > max_deg {
                max_deg = d;
            }
        }
    }
    (max_deg, spec)
}

pub fn anf_degree(m: usize, f: &[u8]) -> usize {
    anf_degree_spectrum(m, f).0
}

/// Exact single-function Gowers `||f||_{U^2}^4` (`= 2^{-4m} sum_u W_f(u)^4`) via FWHT.
pub fn gowers_u2_pow4(m: usize, f: &[u8]) -> f64 {
    debug_assert_eq!(f.len(), 1usize << m);
    let mut fw: Vec<i128> = f.iter().map(|&b| if b == 0 { 1 } else { -1 }).collect();
    fwht_i128(&mut fw);
    let mut sum4 = 0.0f64;
    let inv_n = 2.0f64.powi(-(m as i32));
    for &w in &fw {
        let wn = (w as f64) * inv_n;
        let w2 = wn * wn;
        sum4 += w2 * w2;
    }
    sum4
}

/// Exact single-function Gowers `||f||_{U^3}^8 = E_{h in F_2^m} [||D_h f||_{U^2}^4]`.
pub fn gowers_u3_pow8(m: usize, f: &[u8]) -> f64 {
    let dim = 1usize << m;
    let mut acc = 0.0f64;
    let mut deriv = vec![0u8; dim];
    for h in 0..dim {
        for x in 0..dim {
            deriv[x] = f[x] ^ f[x ^ h];
        }
        acc += gowers_u2_pow4(m, &deriv);
    }
    acc / (dim as f64)
}

/// Directional-derivative linearity / rank / flat 2-plane statistics for `f : F_2^m -> F_2`:
/// - `linear_kernel_dim`: `log2 |{h : D_h f is constant}|` (exact linear-structure dimension)
/// - `mean_deriv_rank`: mean algebraic `F_2`-rank of the quadratic component of `D_h f`
///   measured via `E_{h != 0} [-log2 ||D_h f||_{U^2}^4]` (equals exact symplectic rank for cubics!)
/// - `flat_2plane_count`: exact count of unordered pairs `{h_1, h_2}` of nonzero distinct directions
///   with `D_{h_1} D_{h_2} f == 0` identically (flat 2-planes where `f` restricts to an affine map!)
/// - `flat_2plane_frac`: `flat_2plane_count / C(2^m - 1, 2)`
/// - `max_flat_halfspace_witness`: whether any nonzero `h` has `D_h f` affine (`||D_h f||_{U^2}^4 == 1`).
#[derive(Clone, Debug)]
pub struct SingleFuncHinges {
    pub deg: usize,
    pub top_deg_monomials: usize,
    pub u2_pow4: f64,
    pub u3_pow8: f64,
    pub affine_deriv_count: usize,
    pub mean_deriv_effective_rank: f64,
    pub flat_2plane_count: usize,
    pub flat_2plane_frac: f64,
}

pub fn analyze_single_func(m: usize, f: &[u8]) -> SingleFuncHinges {
    let dim = 1usize << m;
    let (deg, spec) = anf_degree_spectrum(m, f);
    let u2_pow4 = gowers_u2_pow4(m, f);

    let mut deriv = vec![0u8; dim];
    let mut u3_acc = 0.0f64;
    let mut affine_deriv_count = 0usize;
    let mut rank_sum = 0.0f64;

    // Also count exact flat 2-planes: `(h1, h2)` with `D_{h1} D_{h2} f == 0` identically!
    // Note: `D_{h1} D_{h2} f == 0` iff `D_{h1} f(x ^ h2) == D_{h1} f(x)` for all `x`,
    // i.e. `h2` is a constant-0 linear translator of `D_{h1} f` — equivalently the autocorrelation
    // `sum_x (-1)^{D_{h1} f(x) ^ D_{h1} f(x ^ h2)} == 2^m`, which is the inverse FWHT of `W_{D_{h1} f}^2`!
    let mut flat_ordered_pairs = 0usize;
    let mut fw = vec![0i128; dim];
    let mut sq = vec![0i128; dim];
    let inv_n = 2.0f64.powi(-(m as i32));
    let n_i128 = dim as i128;
    let full_corr = n_i128 * n_i128; // because unnormalized FWHT(W^2)[h2] = 2^m * sum_x (-1)^{D_{h1} D_{h2} f(x)}

    for h1 in 0..dim {
        for x in 0..dim {
            let d = f[x] ^ f[x ^ h1];
            deriv[x] = d;
            fw[x] = if d == 0 { 1 } else { -1 };
        }
        fwht_i128(&mut fw);

        let mut u2_h = 0.0f64;
        for (i, &w) in fw.iter().enumerate() {
            let wn = (w as f64) * inv_n;
            let w2 = wn * wn;
            u2_h += w2 * w2;
            sq[i] = w * w;
        }
        u3_acc += u2_h;

        if h1 != 0 {
            if (u2_h - 1.0).abs() < 1e-12 {
                affine_deriv_count += 1;
            }
            rank_sum += -u2_h.log2();

            // Exact autocorrelation of `D_{h1} f` via second FWHT in `O(m 2^m)`:
            // `sq[h2] = 2^m * sum_x (-1)^{D_{h1} f(x) ^ D_{h1} f(x ^ h2)}`.
            // Thus `sq[h2] == 2^{2m}` iff `D_{h1} D_{h2} f == 0` identically!
            fwht_i128(&mut sq);
            for (h2, &corr) in sq.iter().enumerate() {
                if h2 != 0 && h2 != h1 && corr == full_corr {
                    flat_ordered_pairs += 1;
                }
            }
        }
    }

    let u3_pow8 = u3_acc / (dim as f64);
    let nonzero = dim - 1;
    let flat_2plane_count = flat_ordered_pairs / 2;
    let total_pairs = (nonzero * (nonzero - 1)) / 2;
    let flat_2plane_frac = (flat_2plane_count as f64) / (total_pairs as f64);

    SingleFuncHinges {
        deg,
        top_deg_monomials: spec[deg],
        u2_pow4,
        u3_pow8,
        affine_deriv_count,
        mean_deriv_effective_rank: rank_sum / (nonzero as f64),
        flat_2plane_count,
        flat_2plane_frac,
    }
}

/// Joint-phase hinges on `P(x, y) = f(x) ^ (x . y) ^ g(y)` over `F_2^{2M}`:
///
/// Uses the exact closed-form Fourier decomposition:
///   `W_P(u, v) = sum_{x, y} (-1)^{f(x) ^ x.y ^ g(y) ^ u.x ^ v.y}`
///              `= sum_y W_f(y ^ u) * (-1)^{g(y) ^ v.y}`
/// which evaluates ALL `2^{2M}` Walsh coefficients of `P` in `O(M * 2^{2M})` (instant up to `M = 12`!)
/// without allocating a `2^{2M}` array!
///
/// Specifically:
/// - `phi`: exact `2`-Forrelation `2^{-3M/2} * W_P(0, 0)`
/// - `joint_u2_pow4`: exact `||P||_{U^2}^4 = 2^{-8M} sum_{u, v} W_P(u, v)^4`
/// - `joint_u2_scaled`: exact `2^{2M} * ||P||_{U^2}^4` (equals `2^M` for quadratic YES, `O(1)` for Dillon/Feistel!)
/// - `joint_linear_kernel_count`: exact count of nonzero `(h, k) in F_2^{2M}` where `D_{(h, k)} P` is constant!
///   Notice: `D_{(h, k)} P(x, y) = D_h f(x) ^ k.x ^ h.y ^ h.k ^ D_k g(y)` is constant iff
///   `D_h f(x) ^ k.x` is constant in `x` AND `D_k g(y) ^ h.y` is constant in `y`!
///   So we compute `joint_linear_kernel_count` in `O(M * 2^M)` time (exact for ALL `M <= 16`!).
#[derive(Clone, Debug)]
pub struct JointPhaseHinges {
    pub phi: f64,
    pub joint_u2_pow4: f64,
    pub joint_u2_scaled_by_4pow_m: f64,
    pub joint_linear_kernel_size: usize,
    pub joint_linear_kernel_dim: f64,
    pub joint_affine_deriv_pairs: usize,
}

pub fn analyze_joint_phase(m: usize, f: &[u8], g: &[u8]) -> JointPhaseHinges {
    let dim = 1usize << m;
    let (_, phi) = eval_2forr(m, f, g);

    // 1. Exact linear-kernel & affine-derivative pairs of `P(x, y) = f(x) ^ x.y ^ g(y)`:
    // `D_{(h, k)} P(x, y) = (D_h f(x) ^ k.x) ^ (D_k g(y) ^ h.y) ^ (h.k)`.
    // It is constant iff BOTH `x -> D_h f(x) ^ k.x` AND `y -> D_k g(y) ^ h.y` are constant!
    // In Walsh terms: `D_h f(x) ^ k.x` is constant iff `|W_{D_h f}(k)| == 2^m`.
    // For each `h`, at most ONE `k` can satisfy `|W_{D_h f}(k)| == 2^m` (by Parseval)!
    let mut f_const_partner: Vec<Option<usize>> = vec![None; dim];
    let mut g_const_partner: Vec<Option<usize>> = vec![None; dim];
    let mut f_affine_count = 0usize;
    let mut g_affine_count = 0usize;

    let mut buf = vec![0i128; dim];
    let n_i128 = dim as i128;

    for h in 0..dim {
        for x in 0..dim {
            buf[x] = if (f[x] ^ f[x ^ h]) == 0 { 1 } else { -1 };
        }
        fwht_i128(&mut buf);
        for (k, &w) in buf.iter().enumerate() {
            if w.abs() == n_i128 {
                f_const_partner[h] = Some(k);
                f_affine_count += 1;
                break;
            }
        }

        for y in 0..dim {
            buf[y] = if (g[y] ^ g[y ^ h]) == 0 { 1 } else { -1 };
        }
        fwht_i128(&mut buf);
        for (k, &w) in buf.iter().enumerate() {
            if w.abs() == n_i128 {
                g_const_partner[h] = Some(k);
                g_affine_count += 1;
                break;
            }
        }
    }

    // Count `(h, k)` in the exact linear kernel of `P`: `f_const_partner[h] == Some(k)` AND `g_const_partner[k] == Some(h)`.
    let mut kernel_size = 0usize;
    for (h, opt_k) in f_const_partner.iter().enumerate() {
        if let Some(k) = *opt_k {
            if g_const_partner[k] == Some(h) {
                kernel_size += 1;
            }
        }
    }

    // 2. Exact `||P||_{U^2}^4` via `sum_{u} sum_{v} W_P(u, v)^4`:
    // For fixed `u`, `vec[y] = W_f(y ^ u) * (-1)^{g(y)}`, and `W_P(u, v) = FWHT(vec)[v]`.
    let mut wf: Vec<i128> = f.iter().map(|&b| if b == 0 { 1 } else { -1 }).collect();
    fwht_i128(&mut wf);
    let sg: Vec<i128> = g.iter().map(|&b| if b == 0 { 1 } else { -1 }).collect();

    let mut slice = vec![0i128; dim];
    let inv_2m = 2.0f64.powi(-((2 * m) as i32));
    let mut u2_sum = 0.0f64;

    for u in 0..dim {
        for y in 0..dim {
            slice[y] = wf[y ^ u] * sg[y];
        }
        fwht_i128(&mut slice);
        for &w in &slice {
            let wn = (w as f64) * inv_2m;
            let w2 = wn * wn;
            u2_sum += w2 * w2;
        }
    }

    let scaled = u2_sum * 2.0f64.powi((2 * m) as i32);

    JointPhaseHinges {
        phi,
        joint_u2_pow4: u2_sum,
        joint_u2_scaled_by_4pow_m: scaled,
        joint_linear_kernel_size: kernel_size,
        joint_linear_kernel_dim: (kernel_size as f64).log2(),
        joint_affine_deriv_pairs: f_affine_count.min(g_affine_count),
    }
}

/// Full benchmark row comparing YES vs matched Independent-NO (and Anti-Dual NO)
/// for one family + scrambler configuration.
#[derive(Clone, Debug)]
pub struct HingeBenchmarkRow {
    pub label: String,
    pub m: usize,
    pub f_hinges: SingleFuncHinges,
    pub g_hinges: SingleFuncHinges,
    pub yes_joint: JointPhaseHinges,
    pub no_indep_joint: JointPhaseHinges,
    pub no_antidual_joint: JointPhaseHinges,
}

/// Run the full Adversarial White-Box Hinge Lab suite for a given even `M in {6, 8, 10, 12}`.
pub fn run_hinge_suite_for_m(m: usize, seed: u64) -> Vec<HingeBenchmarkRow> {
    assert!(m.is_multiple_of(2) && (6..=12).contains(&m));
    let mut rng = SplitMix64::new(seed ^ ((m as u64) * 0x9E37_79B9));
    let mask = (1usize << m) - 1;

    let mut rows = Vec::new();

    // Helper to evaluate a `(f_yes, g_yes)` pair against a matched independent NO `g_indep`
    // and anti-dual NO `1 ^ g_yes`, optionally under contragredient GL(M, F_2) + affine masking.
    let mut push_case = |label: &str,
                         f_yes: &[u8],
                         g_yes: &[u8],
                         g_indep: &[u8],
                         apply_gl_mask: bool,
                         rng: &mut SplitMix64| {
        let (f_use, g_use, g_ind_use) = if apply_gl_mask {
            let mat = GlMatrixF2::sample_random(m, rng);
            let c = (rng.next_u64() as usize) & mask;
            let a = (rng.next_u64() as usize) & mask;
            let alpha = (rng.next_u64() & 1) as u8;
            let (fp, gp) = contragredient_mask_pair(m, f_yes, g_yes, &mat, c, a, alpha);
            // Independent NO uses an independent GL mask on `g_indep`:
            let mat2 = GlMatrixF2::sample_random(m, rng);
            let c2 = (rng.next_u64() as usize) & mask;
            let a2 = (rng.next_u64() as usize) & mask;
            let alpha2 = (rng.next_u64() & 1) as u8;
            let (_, gp_ind) = contragredient_mask_pair(m, f_yes, g_indep, &mat2, c2, a2, alpha2);
            (fp, gp, gp_ind)
        } else {
            (f_yes.to_vec(), g_yes.to_vec(), g_indep.to_vec())
        };
        let g_anti: Vec<u8> = g_use.iter().map(|&b| b ^ 1).collect();

        let f_hinges = analyze_single_func(m, &f_use);
        let g_hinges = analyze_single_func(m, &g_use);
        let yes_joint = analyze_joint_phase(m, &f_use, &g_use);
        let no_indep_joint = analyze_joint_phase(m, &f_use, &g_ind_use);
        let no_antidual_joint = analyze_joint_phase(m, &f_use, &g_anti);

        rows.push(HingeBenchmarkRow {
            label: label.to_string(),
            m,
            f_hinges,
            g_hinges,
            yes_joint,
            no_indep_joint,
            no_antidual_joint,
        });
    };

    // 1. Quadratic Self-Dual Bent (baseline: linear kernel = M, ||P||_{U^2}^4 * 2^{2M} = 2^M)
    let (q_f, q_g) = make_quadratic_bent_pair(m);
    let q_mat_ind = GlMatrixF2::sample_random(m, &mut rng);
    let (_, q_g_ind) = contragredient_mask_pair(m, &q_f, &q_g, &q_mat_ind, 1, 3, 0);
    push_case("Quad-Bent + GL-Mask", &q_f, &q_g, &q_g_ind, true, &mut rng);

    // 2. Cubic Bent (Gold/Kasami on M=6,10; Rothaus cubic on M=8,12) + GL-Mask
    let (c_f, c_g) = make_cubic_bent_pair(m, seed + 17);
    let (_, c_g2) = make_cubic_bent_pair(m, seed + 91);
    push_case("Cubic-Bent + GL-Mask", &c_f, &c_g, &c_g2, true, &mut rng);

    // 3. Maiorana-McFarland + 4-Round Reversible Toffoli/Feistel (unmasked vs GL-masked)
    let (mm_f, mm_g) = make_mm_feistel_pair(m, 4, &mut rng);
    let (_, mm_g2) = make_mm_feistel_pair(m, 4, &mut rng);
    push_case("MM-Feistel4 (raw)", &mm_f, &mm_g, &mm_g2, false, &mut rng);
    push_case("MM-Feistel4 + GL-Mask", &mm_f, &mm_g, &mm_g2, true, &mut rng);

    // 4. Dillon PS_ap Bent (maximal degree M/2, ZERO flat half-space!) + GL-Mask
    let (d_f, d_g) = make_dillon_ps_ap_pair(m, 1);
    let (_, d_g2) = make_dillon_ps_ap_pair(m, 3);
    push_case("Dillon-PSap + GL-Mask", &d_f, &d_g, &d_g2, true, &mut rng);

    rows
}
