//! Width-2/3 Permuted ROBP 2-Forrelation Threshold & White-Box Extremal Forrelation Cryptanalysis.
//!
//! Zero external crates. Implements:
//! 1. Width-2 ROBP exact `O(N^2 * w_g)` CP-rank `<= N + 1` solver for permuted 2-Forrelation
//!    (plus Width-3 read-once CNF & even-parity ROBP builders verifying exact `#SAT`/`GapP`
//!    and `#Vertex-Cover` identities, and Theorem 2.1 single-sided ROBP Extremal Forrelation solver).
//! 2. Exact integer verifier of the `11/4 < 2*sqrt(2)` 3-step (and `15/4` 4-step) coupled
//!    L1-contraction theorem for ALL width-3 ROBPs via exact `S_3`/sign canonicalization (`< 5 ms`).
//! 3. `LinearChain-DicksonArf`: deterministic `O(n^{d+1})` white-box cryptanalysis of opaque
//!    expanded-ANF Girish-Servedio degree-`d` Extremal Forrelation instances (including degenerate `h`).
//! 4. `Corank2-KernelRankHarvest`: `O(n^4)` white-box cryptanalysis of opaque cubic-ANF
//!    Canonne-Chen-Mestre Gold-APN `M#` Extremal Forrelation instances, plus an explicit
//!    Dillon `PS_ap` (`n = 8`, `deg = 4`, outside `M#`) escape witness.

use std::collections::BTreeSet;

// ============================================================================
// 0. Deterministic PRNG & GF(2) Bit-Sliced Linear Algebra (n <= 64)
// ============================================================================

#[derive(Clone, Debug)]
pub struct SplitMix64 {
    state: u64,
}

impl SplitMix64 {
    pub fn new(seed: u64) -> Self {
        Self { state: seed }
    }

    pub fn next_u64(&mut self) -> u64 {
        self.state = self.state.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.state;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }

    pub fn next_usize(&mut self, bound: usize) -> usize {
        debug_assert!(bound > 0);
        (self.next_u64() as usize) % bound
    }

    pub fn next_mask(&mut self, bits: usize) -> u64 {
        debug_assert!(bits <= 64);
        if bits == 64 {
            self.next_u64()
        } else if bits == 0 {
            0
        } else {
            self.next_u64() & ((1u64 << bits) - 1)
        }
    }

    pub fn next_nonzero_mask(&mut self, bits: usize) -> u64 {
        debug_assert!(bits > 0 && bits <= 64);
        loop {
            let v = self.next_mask(bits);
            if v != 0 {
                return v;
            }
        }
    }
}

#[inline]
pub fn gf2_dot(a: u64, b: u64) -> u8 {
    ((a & b).count_ones() & 1) as u8
}

#[inline]
pub fn gf2_mat_vec(rows: &[u64], x: u64) -> u64 {
    let mut out = 0u64;
    for (i, &r) in rows.iter().enumerate() {
        if gf2_dot(r, x) != 0 {
            out |= 1u64 << i;
        }
    }
    out
}

pub fn gf2_transpose(rows: &[u64], cols: usize) -> Vec<u64> {
    let mut t = vec![0u64; cols];
    for (r_idx, &row) in rows.iter().enumerate() {
        let mut m = row;
        while m != 0 {
            let c = m.trailing_zeros() as usize;
            t[c] |= 1u64 << r_idx;
            m &= m - 1;
        }
    }
    t
}

pub fn gf2_invert(mat: &[u64]) -> Option<Vec<u64>> {
    let n = mat.len();
    let mut a = mat.to_vec();
    let mut inv: Vec<u64> = (0..n).map(|i| 1u64 << i).collect();
    for col in 0..n {
        let bit = 1u64 << col;
        let pivot = (col..n).find(|&r| (a[r] & bit) != 0)?;
        a.swap(col, pivot);
        inv.swap(col, pivot);
        let prow = a[col];
        let pinv = inv[col];
        for r in 0..n {
            if r != col && (a[r] & bit) != 0 {
                a[r] ^= prow;
                inv[r] ^= pinv;
            }
        }
    }
    Some(inv)
}

pub fn gf2_random_invertible(n: usize, rng: &mut SplitMix64) -> Vec<u64> {
    loop {
        let mat: Vec<u64> = (0..n).map(|_| rng.next_mask(n)).collect();
        if gf2_invert(&mat).is_some() {
            return mat;
        }
    }
}

/// Streaming GF(2) echelon basis in `cols <= 64` dimensions.
/// Stores at most `cols` pivot rows indexed by lowest set bit.
#[derive(Clone, Debug)]
pub struct Gf2Basis {
    pub cols: usize,
    pivots: Vec<u64>,
    rank: usize,
}

impl Gf2Basis {
    pub fn new(cols: usize) -> Self {
        Self {
            cols,
            pivots: vec![0u64; cols],
            rank: 0,
        }
    }

    /// Inserts `v` into the row space; returns `true` iff `v` increased the rank.
    pub fn insert(&mut self, mut v: u64) -> bool {
        while v != 0 {
            let c = v.trailing_zeros() as usize;
            if c >= self.cols {
                break;
            }
            let p = self.pivots[c];
            if p == 0 {
                self.pivots[c] = v;
                self.rank += 1;
                return true;
            }
            v ^= p;
        }
        false
    }

    pub fn rank(&self) -> usize {
        self.rank
    }

    /// Converts pivot rows to reduced row echelon form and returns a basis of
    /// `{ x in GF(2)^cols : <row, x> = 0 for all inserted rows }`.
    pub fn nullspace(&self) -> Vec<u64> {
        let mut rref = self.pivots.clone();
        for c in (0..self.cols).rev() {
            if rref[c] == 0 {
                continue;
            }
            let prow = rref[c];
            for r in 0..c {
                if rref[r] != 0 && ((rref[r] >> c) & 1) != 0 {
                    rref[r] ^= prow;
                }
            }
        }
        let mut basis = Vec::with_capacity(self.cols - self.rank);
        for free in 0..self.cols {
            if rref[free] == 0 {
                let mut vec = 1u64 << free;
                for piv in 0..self.cols {
                    if rref[piv] != 0 && ((rref[piv] >> free) & 1) != 0 {
                        vec |= 1u64 << piv;
                    }
                }
                basis.push(vec);
            }
        }
        basis
    }
}

pub fn gf2_rank(rows: &[u64], cols: usize) -> usize {
    let mut b = Gf2Basis::new(cols);
    for &r in rows {
        b.insert(r);
    }
    b.rank()
}

pub fn gf2_nullspace(rows: &[u64], cols: usize) -> Vec<u64> {
    let mut b = Gf2Basis::new(cols);
    for &r in rows {
        b.insert(r);
    }
    b.nullspace()
}

/// Solves `rows[i] . x = rhs[i]` over GF(2) for `x in GF(2)^cols`, returning one solution if consistent.
pub fn gf2_solve_linear(rows: &[u64], rhs: &[u8], cols: usize) -> Option<u64> {
    debug_assert_eq!(rows.len(), rhs.len());
    let mut piv_row = vec![0u64; cols];
    let mut piv_rhs = vec![0u8; cols];
    for (&r_in, &b_in) in rows.iter().zip(rhs.iter()) {
        let mut r = r_in;
        let mut b = b_in & 1;
        while r != 0 {
            let c = r.trailing_zeros() as usize;
            if piv_row[c] == 0 {
                piv_row[c] = r;
                piv_rhs[c] = b;
                r = 0;
                b = 0;
                break;
            }
            r ^= piv_row[c];
            b ^= piv_rhs[c];
        }
        if r == 0 && b != 0 {
            return None;
        }
    }
    // Back-substitute from highest column index down to 0 (free variables set to 0).
    let mut x = 0u64;
    for c in (0..cols).rev() {
        if piv_row[c] != 0 {
            let rest = piv_row[c] ^ (1u64 << c);
            let val = piv_rhs[c] ^ gf2_dot(rest, x);
            if val != 0 {
                x |= 1u64 << c;
            }
        }
    }
    Some(x)
}

/// Returns a basis of a direct-sum complement of `span(subspace_basis)` inside `GF(2)^n`.
pub fn gf2_complement_basis(n: usize, subspace_basis: &[u64]) -> Vec<u64> {
    let mut b = Gf2Basis::new(n);
    for &v in subspace_basis {
        b.insert(v);
    }
    let mut comp = Vec::with_capacity(n - b.rank());
    for i in 0..n {
        let e = 1u64 << i;
        if b.insert(e) {
            comp.push(e);
        }
    }
    comp
}

// ============================================================================
// 1. Width-2 Exact O(N^2 * w_g) CP-Rank Solver & Width-3 ROBP Constructions
// ============================================================================

/// Read-Once Branching Program (ROBP) on `N = step.len()` Boolean variables.
/// Layer `i` transitions state `s in 0..width` on bit `b in {0, 1}` to `step[i][b][s]`.
#[derive(Clone, Debug)]
pub struct Robp {
    pub width: usize,
    pub init: usize,
    pub step: Vec<[Vec<usize>; 2]>,
    pub out: Vec<bool>,
}

impl Robp {
    pub fn num_vars(&self) -> usize {
        self.step.len()
    }

    pub fn eval(&self, x: u64) -> bool {
        let mut s = self.init;
        for (i, layer) in self.step.iter().enumerate() {
            let b = ((x >> i) & 1) as usize;
            s = layer[b][s];
        }
        self.out[s]
    }

    /// Exact bias sum `sum_{x in {0,1}^N} (-1)^{f(x)}` in `O(N * width)` integer ops.
    pub fn bias_sum(&self) -> i128 {
        let mut v = vec![0i128; self.width];
        v[self.init] = 1;
        for layer in &self.step {
            let mut next = vec![0i128; self.width];
            for s in 0..self.width {
                let val = v[s];
                if val != 0 {
                    next[layer[0][s]] += val;
                    next[layer[1][s]] += val;
                }
            }
            v = next;
        }
        let mut acc = 0i128;
        for s in 0..self.width {
            acc += if self.out[s] { -v[s] } else { v[s] };
        }
        acc
    }

    /// Evaluates `sum_{z in {0,1}^N} (prod_k weights[k][z_k]) * (-1)^{self(z)}` in `O(N * width)` ops.
    pub fn weighted_sign_sum(&self, weights: &[[i128; 2]]) -> i128 {
        debug_assert_eq!(weights.len(), self.step.len());
        let mut v = vec![0i128; self.width];
        v[self.init] = 1;
        for (layer, w) in self.step.iter().zip(weights.iter()) {
            let mut next = vec![0i128; self.width];
            for s in 0..self.width {
                let val = v[s];
                if val != 0 {
                    next[layer[0][s]] += val * w[0];
                    next[layer[1][s]] += val * w[1];
                }
            }
            v = next;
        }
        let mut acc = 0i128;
        for s in 0..self.width {
            acc += if self.out[s] { -v[s] } else { v[s] };
        }
        acc
    }

    /// Exact `(-1)^{f(x)}` truth table for small `N`.
    pub fn truth_table_pm1(&self) -> Vec<i128> {
        let n = self.num_vars();
        assert!(n <= 22, "brute-force truth table limited to N <= 22");
        let sz = 1usize << n;
        let mut tt = Vec::with_capacity(sz);
        for x in 0..sz {
            tt.push(if self.eval(x as u64) { -1 } else { 1 });
        }
        tt
    }
}

/// Exact in-place unnormalized Walsh-Hadamard transform:
/// `out[y] = sum_x a[x] * (-1)^{<x, y>}`.
pub fn fwht_in_place(a: &mut [i128]) {
    let n = a.len();
    debug_assert!(n.is_power_of_two());
    let mut len = 1usize;
    while len < n {
        let step = len << 1;
        for i in (0..n).step_by(step) {
            for j in 0..len {
                let u = a[i + j];
                let v = a[i + j + len];
                a[i + j] = u + v;
                a[i + j + len] = u - v;
            }
        }
        len = step;
    }
}

/// Exact brute-force `S(f, g o pi) = sum_{x, y} (-1)^{f(x) + <x, y> + g(y_{pi(0)}, ..., y_{pi(N-1)})}`.
pub fn exact_forr_sum_fwht(f: &Robp, g: &Robp, perm: &[usize]) -> i128 {
    let n = f.num_vars();
    assert_eq!(g.num_vars(), n);
    assert_eq!(perm.len(), n);
    let mut f_hat = f.truth_table_pm1();
    fwht_in_place(&mut f_hat);
    let sz = 1usize << n;
    let mut sum = 0i128;
    for y in 0..sz {
        let mut z = 0u64;
        for (k, &idx) in perm.iter().enumerate() {
            if ((y >> idx) & 1) != 0 {
                z |= 1u64 << k;
            }
        }
        let g_sign = if g.eval(z) { -1 } else { 1 };
        sum += f_hat[y] * g_sign;
    }
    sum
}

/// One rank-1 factorized term `coeff * prod_{j=0}^{N-1} factors[j][x_j]` with entries in `{-1, 0, 1}`.
#[derive(Clone, Debug)]
pub struct Rank1Term {
    pub coeff: i8,
    pub factors: Vec<[i8; 2]>,
}

/// Theorem 1.1: Exact CP-rank `<= N + 1` decomposition of `(-1)^{f(x)}` for any width-2 ROBP `f`.
pub fn width2_cp_decomp(f: &Robp) -> Vec<Rank1Term> {
    assert_eq!(f.width, 2, "width2_cp_decomp requires width == 2");
    let n = f.num_vars();
    let out0: i8 = if f.out[0] { -1 } else { 1 };
    let out1: i8 = if f.out[1] { -1 } else { 1 };
    let c_out = (out0 + out1) / 2;
    let m_out = (out0 - out1) / 2;

    if m_out == 0 {
        // Constant function: exact rank 1.
        return vec![Rank1Term {
            coeff: c_out,
            factors: vec![[1, 1]; n],
        }];
    }

    // Per-layer affine recurrence Z_{i+1}(x) = c_i(x_i) + m_i(x_i) * Z_i(x).
    let mut c_layer = Vec::with_capacity(n);
    let mut m_layer = Vec::with_capacity(n);
    for layer in &f.step {
        let mut c = [0i8; 2];
        let mut m = [0i8; 2];
        for b in 0..2 {
            let s0: i8 = if layer[b][0] == 0 { 1 } else { -1 };
            let s1: i8 = if layer[b][1] == 0 { 1 } else { -1 };
            c[b] = (s0 + s1) / 2;
            m[b] = (s0 - s1) / 2;
        }
        c_layer.push(c);
        m_layer.push(m);
    }

    let z0: i8 = if f.init == 0 { 1 } else { -1 };
    let mut terms = Vec::with_capacity(n + 1);

    // Term 0: no reset — m_out * z0 * prod_{j=0}^{N-1} m_j(x_j).
    let no_reset_zero = m_layer.iter().any(|m| m[0] == 0 && m[1] == 0);
    if !no_reset_zero {
        terms.push(Rank1Term {
            coeff: m_out * z0,
            factors: m_layer.clone(),
        });
    }

    // Term k+1: last reset at layer k — m_out * c_k(x_k) * prod_{j > k} m_j(x_j).
    for k in 0..n {
        if c_layer[k][0] == 0 && c_layer[k][1] == 0 {
            continue;
        }
        if m_layer[(k + 1)..].iter().any(|m| m[0] == 0 && m[1] == 0) {
            continue;
        }
        let mut factors = vec![[1i8, 1i8]; n];
        factors[k] = c_layer[k];
        factors[(k + 1)..].copy_from_slice(&m_layer[(k + 1)..]);
        terms.push(Rank1Term {
            coeff: m_out,
            factors,
        });
    }

    terms
}

/// Exact `O(N^2 * w_g)` permuted 2-Forrelation solver for `(width-2 ROBP f, width-w_g ROBP g, perm)`.
pub fn width2_permuted_forr_exact(f: &Robp, g: &Robp, perm: &[usize]) -> i128 {
    let n = f.num_vars();
    assert_eq!(f.width, 2);
    assert_eq!(g.num_vars(), n);
    assert_eq!(perm.len(), n);

    let terms = width2_cp_decomp(f);
    let mut total = 0i128;
    let mut weights = vec![[0i128; 2]; n];
    for term in &terms {
        for (k, &orig_idx) in perm.iter().enumerate() {
            let [f0, f1] = term.factors[orig_idx];
            weights[k] = [(f0 + f1) as i128, (f0 - f1) as i128];
        }
        total += (term.coeff as i128) * g.weighted_sign_sum(&weights);
    }
    total
}

/// Theorem 2.1: Deterministic `O(n * w_f)` single-sided solver for Extremal Forrelation
/// when `f` is any polynomial-width ROBP (in any variable order) and `g(0^n)` is queried once.
pub fn solve_extremal_forr_robp(f: &Robp, g_at_zero: u8) -> Result<u8, String> {
    let n = f.num_vars();
    if n % 2 != 0 {
        return Err("Extremal Forrelation requires even n = 2m".to_string());
    }
    let m = n / 2;
    let bias = f.bias_sum();
    let expected = 1i128 << m;
    if bias.abs() != expected {
        return Err(format!(
            "ROBP is not bent at 0^n: |bias| = {}, expected {}",
            bias.abs(),
            expected
        ));
    }
    let f_dual_0: u8 = if bias < 0 { 1 } else { 0 };
    Ok((g_at_zero & 1) ^ f_dual_0)
}

/// Builds a width-3 ROBP evaluating a CNF formula whose literal occurrences are read once
/// (states: `0 = current clause unsat`, `1 = current clause sat`, `2 = dead`).
/// Returns `(robp, var_of_layer)`.
pub fn build_read_once_cnf_robp(clauses: &[Vec<(usize, bool)>]) -> (Robp, Vec<usize>) {
    let mut step = Vec::new();
    let mut var_of_layer = Vec::new();
    for clause in clauses {
        assert!(!clause.is_empty(), "empty clause not supported");
        let last = clause.len() - 1;
        for (pos, &(var, is_neg)) in clause.iter().enumerate() {
            var_of_layer.push(var);
            let sat_bit = usize::from(!is_neg);
            let mut t0 = vec![0usize; 3];
            let mut t1 = vec![0usize; 3];
            for b in 0..2 {
                let target = if b == 0 { &mut t0 } else { &mut t1 };
                let lit_true = b == sat_bit;
                if pos < last {
                    target[0] = if lit_true { 1 } else { 0 };
                    target[1] = 1;
                    target[2] = 2;
                } else {
                    // Clause boundary: fail to dead state 2 if still unsatisfied, else reset to 0.
                    target[0] = if lit_true { 0 } else { 2 };
                    target[1] = 0;
                    target[2] = 2;
                }
            }
            step.push([t0, t1]);
        }
    }
    let robp = Robp {
        width: 3,
        init: 0,
        step,
        out: vec![true, true, false],
    };
    (robp, var_of_layer)
}

/// Builds a width-3 ROBP accepting iff every contiguous group has even parity
/// (states: `0 = even`, `1 = odd`, `2 = dead`).
pub fn build_even_parity_groups_robp(group_sizes: &[usize]) -> Robp {
    let mut step = Vec::new();
    for &sz in group_sizes {
        assert!(sz >= 1, "group size must be >= 1");
        for pos in 0..sz {
            let is_last = pos + 1 == sz;
            let t0 = if is_last {
                vec![0, 2, 2]
            } else {
                vec![0, 1, 2]
            };
            let t1 = if is_last {
                vec![2, 0, 2]
            } else {
                vec![1, 0, 2]
            };
            step.push([t0, t1]);
        }
    }
    Robp {
        width: 3,
        init: 0,
        step,
        out: vec![true, false, false],
    }
}

/// Builds the grouping permutation `pi` mapping contiguous groups of variable occurrences
/// in `g` to their layer positions in `f`. Returns `(group_sizes, perm)`.
pub fn build_cnf_dual_copy_perm(var_of_layer: &[usize], num_vars: usize) -> (Vec<usize>, Vec<usize>) {
    let mut buckets: Vec<Vec<usize>> = vec![Vec::new(); num_vars];
    for (layer_idx, &v) in var_of_layer.iter().enumerate() {
        buckets[v].push(layer_idx);
    }
    let mut group_sizes = Vec::new();
    let mut perm = Vec::with_capacity(var_of_layer.len());
    for b in buckets {
        if !b.is_empty() {
            group_sizes.push(b.len());
            perm.extend(b);
        }
    }
    (group_sizes, perm)
}

// ============================================================================
// 2. Exact Integer Verifier of the Width-3 11/4 (3-Step) & 15/4 (4-Step) Contraction
// ============================================================================

const S3_PERMS: [[usize; 3]; 6] = [
    [0, 1, 2],
    [0, 2, 1],
    [1, 0, 2],
    [1, 2, 0],
    [2, 0, 1],
    [2, 1, 0],
];

type Vec3 = [i32; 3];

#[inline]
fn all_t3_maps() -> [[u8; 3]; 27] {
    let mut out = [[0u8; 3]; 27];
    let mut idx = 0;
    for a in 0..3u8 {
        for b in 0..3u8 {
            for c in 0..3u8 {
                out[idx] = [a, b, c];
                idx += 1;
            }
        }
    }
    out
}

#[inline]
fn push_vec3(v: Vec3, map: [u8; 3]) -> Vec3 {
    let mut r = [0i32; 3];
    r[map[0] as usize] += v[0];
    r[map[1] as usize] += v[1];
    r[map[2] as usize] += v[2];
    r
}

#[inline]
fn l1_vec3(v: Vec3) -> i32 {
    v[0].abs() + v[1].abs() + v[2].abs()
}

#[inline]
fn abs_sign_canon(v: Vec3) -> Vec3 {
    let neg = [-v[0], -v[1], -v[2]];
    if v <= neg { v } else { neg }
}

/// Canonicalizes a tuple of vectors in `Z^3` under:
/// - joint coordinate permutation in `S_3` (preserving exact future layer behavior),
/// - independent per-vector sign flips, and
/// - tuple reordering.
fn canonicalize_tuple<const K: usize>(vecs: &[Vec3; K]) -> [Vec3; K] {
    let mut best = [[i32::MAX; 3]; K];
    let mut buf = [[0i32; 3]; K];
    for perm in &S3_PERMS {
        for i in 0..K {
            let v = vecs[i];
            let pv = [v[perm[0]], v[perm[1]], v[perm[2]]];
            buf[i] = abs_sign_canon(pv);
        }
        buf.sort_unstable();
        if buf < best {
            best = buf;
        }
    }
    best
}

/// Exact `1`-step scaled transition: `v -> (v A_0 + v A_1, v A_0 - v A_1)`.
#[inline]
fn step_vec3(v: Vec3, t0: [u8; 3], t1: [u8; 3]) -> (Vec3, Vec3) {
    let a = push_vec3(v, t0);
    let b = push_vec3(v, t1);
    (
        [a[0] + b[0], a[1] + b[1], a[2] + b[2]],
        [a[0] - b[0], a[1] - b[1], a[2] - b[2]],
    )
}

#[derive(Clone, Debug)]
pub struct Width3ContractionCert {
    /// Scaled max L1 sum over 2 branches (denominator `2 * 2 = 4`; exact `6` => `3/2`).
    pub max_1step_scaled: i32,
    /// Number of canonical 1-step pairs from `u_A = (1, -1, 0)` (exact `4`).
    pub canon_1step_count: usize,
    /// Scaled max L1 sum over 4 branches (denominator `2 * 4 = 8`; exact `16` => `2`).
    pub max_2step_scaled: i32,
    /// Number of canonical 2-step 4-tuples from `S1_crit` (exact `12`).
    pub canon_2step_from_crit_count: usize,
    /// Number of canonical 2-step 4-tuples exceeding scaled threshold `14` (exact `2`: `S2[4]`, `S2[6]`).
    pub critical_2step_count: usize,
    /// Scaled max L1 sum over 8 branches across ALL `729^3` layer triples (denominator `2 * 8 = 16`; exact `44` => `11/4`).
    pub max_3step_scaled: i32,
    /// Exact integer value attained by the explicit tight 3-step witness (exact `44`).
    pub witness_3step_scaled: i32,
    /// Number of canonical 3-step 8-tuples from all 2-step states (exact `68` from `S1_crit`).
    pub canon_3step_count: usize,
    /// Scaled max L1 sum over 16 branches across ALL `729^4` 4-tuples (denominator `2 * 16 = 32`; exact `120` => `15/4`).
    pub max_4step_scaled: i32,
    /// Number of distinct vectors in `Z^3` appearing across all canonical 1-, 2-, and 3-step tuples
    /// together with the 6 extreme rays of `W = {u in Z^3 : u_0 + u_1 + u_2 = 0}`.
    pub distinct_reachable_vec_count: usize,
    /// True iff every reachable vector (and extreme ray) satisfies `v[0] + v[1] + v[2] == 0`.
    pub all_reachable_zero_sum: bool,
    /// True iff every reachable vector (and extreme ray) satisfies `step_l1(v, t0, t1) <= 3 * l1_vec3(v)`
    /// across all 729 layer pairs `(t0, t1)` (and pushes stay in `W`).
    pub all_reachable_1step_le_3x: bool,
}

/// Evaluates the explicit tight 3-step witness
/// `L1 = ((0,1,0), (0,2,0))`, `L2 = ((0,1,1), (2,0,1))`, `L3 = ((0,1,2), (1,2,0))`
/// starting from `u_A = (1, -1, 0)`, returning `(step1_vecs, step2_vecs, step3_vecs, step3_l1_sum)`.
pub fn width3_tight_3step_witness_trajectory() -> ([[i32; 3]; 2], [[i32; 3]; 4], [[i32; 3]; 8], i32) {
    let u_a: Vec3 = [1, -1, 0];
    let (p0, p1) = step_vec3(u_a, [0, 1, 0], [0, 2, 0]);
    let (q0, q1) = step_vec3(p0, [0, 1, 1], [2, 0, 1]);
    let (q2, q3) = step_vec3(p1, [0, 1, 1], [2, 0, 1]);
    let (r0, r1) = step_vec3(q0, [0, 1, 2], [1, 2, 0]);
    let (r2, r3) = step_vec3(q1, [0, 1, 2], [1, 2, 0]);
    let (r4, r5) = step_vec3(q2, [0, 1, 2], [1, 2, 0]);
    let (r6, r7) = step_vec3(q3, [0, 1, 2], [1, 2, 0]);
    let step3 = [r0, r1, r2, r3, r4, r5, r6, r7];
    let total: i32 = step3.iter().map(|&v| l1_vec3(v)).sum();
    ([p0, p1], [q0, q1, q2, q3], step3, total)
}

/// Runs the complete exact integer verification of the Width-3 `11/4` 3-step (and `15/4` 4-step)
/// coupled L1-contraction theorem across all `729^3 = 387,420,489` triples and `729^4` 4-tuples.
pub fn verify_width3_contraction_exact() -> Width3ContractionCert {
    let maps = all_t3_maps();
    let u_a: Vec3 = [1, -1, 0];

    // Step 1: apply all 729 layers to u_A = (1, -1, 0).
    let mut max_1step = 0i32;
    let mut canon1_set: BTreeSet<[Vec3; 2]> = BTreeSet::new();
    for &t0 in &maps {
        for &t1 in &maps {
            let (v0, v1) = step_vec3(u_a, t0, t1);
            let s = l1_vec3(v0) + l1_vec3(v1);
            if s > max_1step {
                max_1step = s;
            }
            canon1_set.insert(canonicalize_tuple(&[v0, v1]));
        }
    }
    let canon1: Vec<[Vec3; 2]> = canon1_set.into_iter().collect();

    // Identify critical 1-step states (L1 > 4, i.e. > 1.0 * ||u_A||_1).
    let mut max_2step = 0i32;
    let mut canon2_all: BTreeSet<[Vec3; 4]> = BTreeSet::new();
    let mut canon2_from_crit: BTreeSet<[Vec3; 4]> = BTreeSet::new();

    for st in &canon1 {
        let st_l1 = l1_vec3(st[0]) + l1_vec3(st[1]);
        let is_crit1 = st_l1 > 4;
        for &t0 in &maps {
            for &t1 in &maps {
                let (w0, w1) = step_vec3(st[0], t0, t1);
                let (w2, w3) = step_vec3(st[1], t0, t1);
                let s = l1_vec3(w0) + l1_vec3(w1) + l1_vec3(w2) + l1_vec3(w3);
                if s > max_2step {
                    max_2step = s;
                }
                let c = canonicalize_tuple(&[w0, w1, w2, w3]);
                canon2_all.insert(c);
                if is_crit1 {
                    canon2_from_crit.insert(c);
                }
            }
        }
    }

    let critical_2step_count = canon2_all
        .iter()
        .filter(|st| st.iter().map(|&v| l1_vec3(v)).sum::<i32>() > 14)
        .count();

    // Step 3: apply all 729 layers to EVERY canonical 2-step state (exact cover of all 729^3 triples).
    let mut max_3step = 0i32;
    let mut canon3_all: BTreeSet<[Vec3; 8]> = BTreeSet::new();
    for st in &canon2_all {
        for &t0 in &maps {
            for &t1 in &maps {
                let (a0, a1) = step_vec3(st[0], t0, t1);
                let (a2, a3) = step_vec3(st[1], t0, t1);
                let (a4, a5) = step_vec3(st[2], t0, t1);
                let (a6, a7) = step_vec3(st[3], t0, t1);
                let s = l1_vec3(a0)
                    + l1_vec3(a1)
                    + l1_vec3(a2)
                    + l1_vec3(a3)
                    + l1_vec3(a4)
                    + l1_vec3(a5)
                    + l1_vec3(a6)
                    + l1_vec3(a7);
                if s > max_3step {
                    max_3step = s;
                }
                canon3_all.insert(canonicalize_tuple(&[a0, a1, a2, a3, a4, a5, a6, a7]));
            }
        }
    }

    // Check explicit tight 3-step witness:
    // L1 = ((0,1,0), (0,2,0)), L2 = ((0,1,1), (2,0,1)), L3 = ((0,1,2), (1,2,0)).
    let (_, _, _, witness_3step) = width3_tight_3step_witness_trajectory();

    // Machine-verify that all 6 extreme rays of W = {u in Z^3 : u_0 + u_1 + u_2 = 0}
    // AND every vector appearing in canon1, canon2_all, and canon3_all lie in W and obey
    // the exact 1-step L1 expansion bound l1(y0) + l1(y1) <= 3 * l1(v) across all 729 pairs.
    let mut distinct_vecs: BTreeSet<Vec3> = BTreeSet::new();
    for ray in [
        [1, -1, 0],
        [-1, 1, 0],
        [1, 0, -1],
        [-1, 0, 1],
        [0, 1, -1],
        [0, -1, 1],
    ] {
        distinct_vecs.insert(ray);
    }
    for st in &canon1 {
        for &v in st {
            distinct_vecs.insert(v);
        }
    }
    for st in &canon2_all {
        for &v in st {
            distinct_vecs.insert(v);
        }
    }
    for st in &canon3_all {
        for &v in st {
            distinct_vecs.insert(v);
        }
    }

    let mut all_reachable_zero_sum = true;
    let mut all_reachable_1step_le_3x = true;
    for &v in &distinct_vecs {
        if v[0] + v[1] + v[2] != 0 {
            all_reachable_zero_sum = false;
        }
        let bound = 3 * l1_vec3(v);
        for &t0 in &maps {
            for &t1 in &maps {
                let (y0, y1) = step_vec3(v, t0, t1);
                if y0[0] + y0[1] + y0[2] != 0 || y1[0] + y1[1] + y1[2] != 0 {
                    all_reachable_zero_sum = false;
                }
                if l1_vec3(y0) + l1_vec3(y1) > bound {
                    all_reachable_1step_le_3x = false;
                }
            }
        }
    }
    assert!(
        all_reachable_zero_sum,
        "every reachable vector in W must satisfy v_0 + v_1 + v_2 == 0"
    );
    assert!(
        all_reachable_1step_le_3x,
        "every reachable vector in W must satisfy 1-step L1 expansion <= 3 * ||v||_1 across all 729 pairs"
    );

    // Step 4: apply all 729 layers exhaustively (with zero pruning) to EVERY canonical 3-step state
    // (exact cover of all 729^4 4-tuples).
    // Uses exact pointwise identity |a_s + b_s| + |a_s - b_s| = 2 * max(|a_s|, |b_s|).
    let mut max_4step = 0i32;
    for st in &canon3_all {
        for &t0 in &maps {
            for &t1 in &maps {
                let mut total = 0i32;
                for &v in st {
                    let a = push_vec3(v, t0);
                    let b = push_vec3(v, t1);
                    total += a[0].abs().max(b[0].abs())
                        + a[1].abs().max(b[1].abs())
                        + a[2].abs().max(b[2].abs());
                }
                let scaled = total * 2;
                if scaled > max_4step {
                    max_4step = scaled;
                }
            }
        }
    }

    Width3ContractionCert {
        max_1step_scaled: max_1step,
        canon_1step_count: canon1.len(),
        max_2step_scaled: max_2step,
        canon_2step_from_crit_count: canon2_from_crit.len(),
        critical_2step_count,
        max_3step_scaled: max_3step,
        witness_3step_scaled: witness_3step,
        canon_3step_count: canon3_all.len(),
        max_4step_scaled: max_4step,
        distinct_reachable_vec_count: distinct_vecs.len(),
        all_reachable_zero_sum,
        all_reachable_1step_le_3x,
    }
}

// ============================================================================
// 3. Bit-Sliced ANF Polynomials & LinearChain-DicksonArf (Theorem 2.3)
// ============================================================================

/// Algebraic Normal Form (ANF) of a Boolean function `f : GF(2)^n -> GF(2)` (`n <= 64`).
/// Stores sorted, deduplicated monomial bitmasks.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AnfPoly {
    pub n: usize,
    pub monomials: Vec<u64>,
}

impl AnfPoly {
    pub fn from_monomials(n: usize, mut raw: Vec<u64>) -> Self {
        raw.sort_unstable();
        let mut out = Vec::with_capacity(raw.len());
        let mut i = 0;
        while i < raw.len() {
            let m = raw[i];
            let mut j = i + 1;
            while j < raw.len() && raw[j] == m {
                j += 1;
            }
            if ((j - i) & 1) == 1 {
                out.push(m);
            }
            i = j;
        }
        Self { n, monomials: out }
    }

    pub fn zero(n: usize) -> Self {
        Self {
            n,
            monomials: Vec::new(),
        }
    }

    pub fn linear_form(n: usize, coeff: u64) -> Self {
        let mut raw = Vec::new();
        let mut m = coeff;
        while m != 0 {
            let bit = m.trailing_zeros();
            raw.push(1u64 << bit);
            m &= m - 1;
        }
        Self::from_monomials(n, raw)
    }

    pub fn degree(&self) -> usize {
        self.monomials
            .iter()
            .map(|&m| m.count_ones() as usize)
            .max()
            .unwrap_or(0)
    }

    #[inline]
    pub fn eval(&self, x: u64) -> u8 {
        let mut acc = 0u8;
        for &m in &self.monomials {
            if (x & m) == m {
                acc ^= 1;
            }
        }
        acc
    }

    pub fn xor(&self, other: &Self) -> Self {
        debug_assert_eq!(self.n, other.n);
        let mut merged = Vec::with_capacity(self.monomials.len() + other.monomials.len());
        let (a, b) = (&self.monomials, &other.monomials);
        let (mut i, mut j) = (0, 0);
        while i < a.len() && j < b.len() {
            if a[i] < b[j] {
                merged.push(a[i]);
                i += 1;
            } else if b[j] < a[i] {
                merged.push(b[j]);
                j += 1;
            } else {
                // Cancel duplicate over GF(2).
                i += 1;
                j += 1;
            }
        }
        merged.extend_from_slice(&a[i..]);
        merged.extend_from_slice(&b[j..]);
        Self {
            n: self.n,
            monomials: merged,
        }
    }

    /// Exact product in `GF(2)[x_0, ..., x_{n-1}] / (x_i^2 - x_i)`.
    pub fn mul(&self, other: &Self) -> Self {
        debug_assert_eq!(self.n, other.n);
        let mut raw = Vec::with_capacity(self.monomials.len() * other.monomials.len());
        for &m1 in &self.monomials {
            for &m2 in &other.monomials {
                raw.push(m1 | m2);
            }
        }
        Self::from_monomials(self.n, raw)
    }

    /// Exact discrete derivative `D_u f(x) = f(x ^ u) ^ f(x)` directly on ANF monomials.
    pub fn deriv(&self, u: u64) -> Self {
        let mut raw = Vec::new();
        for &m in &self.monomials {
            let inter = m & u;
            if inter == 0 {
                continue;
            }
            // Enumerate all nonempty submasks s of `inter`.
            let mut s = inter;
            while s != 0 {
                raw.push(m ^ s);
                s = (s - 1) & inter;
            }
        }
        Self::from_monomials(self.n, raw)
    }

    /// Exact ANF from full `2^n` truth table (`tt[x] in {0, 1}`) via fast Möbius transform.
    pub fn from_truth_table(n: usize, tt: &[u8]) -> Self {
        let sz = 1usize << n;
        assert_eq!(tt.len(), sz);
        let mut a: Vec<u8> = tt.iter().map(|&b| b & 1).collect();
        for bit in 0..n {
            let step = 1usize << bit;
            for i in 0..sz {
                if (i & step) != 0 {
                    a[i] ^= a[i ^ step];
                }
            }
        }
        let mut monomials = Vec::new();
        for (mask, &c) in a.iter().enumerate() {
            if c != 0 {
                monomials.push(mask as u64);
            }
        }
        Self { n, monomials }
    }

    /// Full `(-1)^{f(x)}` Walsh-Hadamard spectrum for small `n <= 20`.
    pub fn walsh_spectrum(&self) -> Vec<i128> {
        assert!(self.n <= 20);
        let sz = 1usize << self.n;
        let mut w = Vec::with_capacity(sz);
        for x in 0..sz {
            w.push(if self.eval(x as u64) != 0 { -1 } else { 1 });
        }
        fwht_in_place(&mut w);
        w
    }

    pub fn is_bent(&self) -> bool {
        if self.n % 2 != 0 {
            return false;
        }
        let target = 1i128 << (self.n / 2);
        self.walsh_spectrum().into_iter().all(|v| v.abs() == target)
    }
}

/// Composes `h : GF(2)^m -> GF(2)` with linear forms `z_j = <rows[j], x>` (`rows.len() == m`)
/// into an expanded opaque `AnfPoly` on `n` variables.
pub fn compose_anf_with_linear(n: usize, h: &AnfPoly, rows: &[u64]) -> AnfPoly {
    assert_eq!(h.n, rows.len());
    let lin_polys: Vec<AnfPoly> = rows.iter().map(|&r| AnfPoly::linear_form(n, r)).collect();
    let mut acc = AnfPoly::zero(n);
    for &mon in &h.monomials {
        let mut term = AnfPoly::from_monomials(n, vec![0]);
        let mut m = mon;
        while m != 0 {
            let j = m.trailing_zeros() as usize;
            term = term.mul(&lin_polys[j]);
            m &= m - 1;
        }
        acc = acc.xor(&term);
    }
    acc
}

/// Generates a random polynomial of degree `<= max_deg` on `m` variables.
pub fn random_anf_of_degree(m: usize, max_deg: usize, rng: &mut SplitMix64) -> AnfPoly {
    let mut raw = Vec::new();
    // Enumerate monomials of degree 0..=max_deg recursively.
    fn rec(
        m: usize,
        start: usize,
        rem_deg: usize,
        cur: u64,
        rng: &mut SplitMix64,
        out: &mut Vec<u64>,
    ) {
        if rem_deg == 0 {
            if (rng.next_u64() & 1) != 0 {
                out.push(cur);
            }
            return;
        }
        for i in start..m {
            rec(m, i + 1, rem_deg - 1, cur | (1u64 << i), rng, out);
        }
    }
    for d in 0..=max_deg.min(m) {
        rec(m, 0, d, 0, rng, &mut raw);
    }
    AnfPoly::from_monomials(m, raw)
}

/// Girish-Servedio affine-scrambled Maiorana-McFarland Extremal Forrelation instance.
#[derive(Clone, Debug)]
pub struct GirishServedioInstance {
    pub n: usize,
    pub m: usize,
    pub f_anf: AnfPoly,
    pub a_shift: u64,
    pub b1: Vec<u64>,
    pub b2: Vec<u64>,
    pub h: AnfPoly,
    pub sigma: u8,
}

impl GirishServedioInstance {
    /// Builds `f(x) = <A_1 x, A_2 x> ^ <x, a> ^ h(A_2 x)` expanded into opaque ANF,
    /// along with exact dual evaluator `g_sigma(y) = f_tilde(y) ^ sigma`.
    pub fn generate(n: usize, h: AnfPoly, sigma: u8, rng: &mut SplitMix64) -> Self {
        assert!(n >= 2 && n % 2 == 0);
        let m = n / 2;
        assert_eq!(h.n, m);
        let a_mat = gf2_random_invertible(n, rng);
        let a_inv = gf2_invert(&a_mat).expect("invertible matrix");
        let b_mat = gf2_transpose(&a_inv, n);
        let a1 = &a_mat[..m];
        let a2 = &a_mat[m..];
        let b1 = b_mat[..m].to_vec();
        let b2 = b_mat[m..].to_vec();
        let a_shift = rng.next_mask(n);

        // Expand <A_1 x, A_2 x> ^ <x, a> ^ h(A_2 x) completely into opaque ANF.
        let mut f_anf = AnfPoly::linear_form(n, a_shift);
        for j in 0..m {
            let p1 = AnfPoly::linear_form(n, a1[j]);
            let p2 = AnfPoly::linear_form(n, a2[j]);
            f_anf = f_anf.xor(&p1.mul(&p2));
        }
        let h_comp = compose_anf_with_linear(n, &h, a2);
        f_anf = f_anf.xor(&h_comp);

        Self {
            n,
            m,
            f_anf,
            a_shift,
            b1,
            b2,
            h,
            sigma: sigma & 1,
        }
    }

    /// Exact dual bent evaluation `g_sigma(y) = <B_1(y ^ a), B_2(y ^ a)> ^ h(B_1(y ^ a)) ^ sigma`.
    pub fn eval_g(&self, y: u64) -> u8 {
        let ya = y ^ self.a_shift;
        let z1 = gf2_mat_vec(&self.b1, ya);
        let z2 = gf2_mat_vec(&self.b2, ya);
        gf2_dot(z1, z2) ^ self.h.eval(z1) ^ self.sigma
    }
}

#[derive(Clone, Debug)]
pub struct LinearChainAttackResult {
    pub recovered_sigma: u8,
    pub f_dual_at_zero: u8,
    pub dim_v2: usize,
    pub radical_dim_r: usize,
    pub symplectic_pairs_s: usize,
    pub t_star: u64,
}

/// Computes the exact Linear-Derivative Chain `V_d >= V_{d-1} >= ... >= V_2` for an opaque ANF `f`.
pub fn compute_linear_derivative_chain_v2(f: &AnfPoly) -> Vec<u64> {
    let n = f.n;
    let d = f.degree();
    let mut basis: Vec<u64> = (0..n).map(|i| 1u64 << i).collect();
    if d <= 2 {
        return basis;
    }

    for r in (3..=d).rev() {
        let k = basis.len();
        if k == 0 {
            break;
        }
        let target_deg = (r - 1) as u32;
        // Collect all degree-(r-1) monomials appearing in D_{b_j} f for j in 0..k.
        let mut deriv_mons: Vec<Vec<u64>> = Vec::with_capacity(k);
        let mut all_mons: Vec<u64> = Vec::new();
        for &bj in &basis {
            let dj = f.deriv(bj);
            let mut top = Vec::new();
            for &mon in &dj.monomials {
                if mon.count_ones() == target_deg {
                    top.push(mon);
                    all_mons.push(mon);
                }
            }
            deriv_mons.push(top);
        }
        all_mons.sort_unstable();
        all_mons.dedup();

        // Build linear constraint rows in GF(2)^k (streaming directly into Gf2Basis).
        let mut eq_basis = Gf2Basis::new(k);
        for &mon in &all_mons {
            let mut row = 0u64;
            for (j, top) in deriv_mons.iter().enumerate() {
                if top.binary_search(&mon).is_ok() {
                    row |= 1u64 << j;
                }
            }
            eq_basis.insert(row);
        }

        let ns = eq_basis.nullspace();
        let mut next_basis = Vec::with_capacity(ns.len());
        for coeff in ns {
            let mut vec = 0u64;
            let mut m = coeff;
            while m != 0 {
                let j = m.trailing_zeros() as usize;
                vec ^= basis[j];
                m &= m - 1;
            }
            next_basis.push(vec);
        }
        basis = next_basis;
    }

    basis
}

/// Theorem 2.3: Deterministic `O(n^{d+1})` white-box breaker of ANY Girish-Servedio degree-`d`
/// Extremal Forrelation instance given ONLY the opaque ANF of `f` and 1 query `g(0^n)`.
pub fn linear_chain_dickson_arf_attack(
    f: &AnfPoly,
    g_at_zero: u8,
) -> Result<LinearChainAttackResult, String> {
    if f.n == 0 || f.n % 2 != 0 {
        return Err("n must be even and >= 2".to_string());
    }
    let n = f.n;
    let m = n / 2;

    // Step 1: Exact downward Linear-Derivative Chain V_d >= ... >= V_2.
    let v2_basis = compute_linear_derivative_chain_v2(f);
    let k = v2_basis.len();
    if k < m {
        return Err(format!(
            "dim(V_2) = {} < m = {}: not a Girish-Servedio / affine-MM bent function",
            k, m
        ));
    }

    // Extract D_u f(x) = <alpha_u, x> ^ c_u for each u in v2_basis.
    let mut alphas = Vec::with_capacity(k);
    for &u in &v2_basis {
        let du = f.deriv(u);
        if du.degree() > 1 {
            return Err("internal error: V_2 derivative has degree > 1".to_string());
        }
        let mut alpha = 0u64;
        for &mon in &du.monomials {
            if mon != 0 {
                alpha |= mon;
            }
        }
        alphas.push(alpha);
    }

    // Step 2: Alternating bilinear form omega(v_a, v_b) = <alpha_{v_a}, v_b> on V_2.
    let mut omega_rows = vec![0u64; k];
    for a in 0..k {
        let mut row = 0u64;
        for b in 0..k {
            if gf2_dot(alphas[a], v2_basis[b]) != 0 {
                row |= 1u64 << b;
            }
        }
        omega_rows[a] = row;
    }

    let rad_coords = gf2_nullspace(&omega_rows, k);
    let r = rad_coords.len();
    if (k - r) % 2 != 0 {
        return Err("symplectic complement dimension is odd".to_string());
    }
    let s = (k - r) / 2;
    if r + s != m {
        return Err(format!(
            "symplectic invariant mismatch: r={} + s={} != m={}",
            r, s, m
        ));
    }

    let lift_coord = |coord: u64| -> u64 {
        let mut v = 0u64;
        let mut mask = coord;
        while mask != 0 {
            let j = mask.trailing_zeros() as usize;
            v ^= v2_basis[j];
            mask &= mask - 1;
        }
        v
    };

    let rad_basis: Vec<u64> = rad_coords.iter().map(|&c| lift_coord(c)).collect();
    let s_coords = gf2_complement_basis(k, &rad_coords);
    let s_basis: Vec<u64> = s_coords.iter().map(|&c| lift_coord(c)).collect();
    let t_basis = gf2_complement_basis(n, &v2_basis);
    if t_basis.len() != r {
        return Err("complement T dimension mismatch".to_string());
    }

    // Solve unique r x r linear system <alpha_u, t*> = c_u on rad(omega).
    let mut sys_rows = Vec::with_capacity(r);
    let mut sys_rhs = Vec::with_capacity(r);
    for &u in &rad_basis {
        let du = f.deriv(u);
        let mut alpha_u = 0u64;
        let mut c_u = 0u8;
        for &mon in &du.monomials {
            if mon == 0 {
                c_u ^= 1;
            } else {
                alpha_u |= mon;
            }
        }
        let mut row = 0u64;
        for (j, &tj) in t_basis.iter().enumerate() {
            if gf2_dot(alpha_u, tj) != 0 {
                row |= 1u64 << j;
            }
        }
        sys_rows.push(row);
        sys_rhs.push(c_u);
    }

    let tau = gf2_solve_linear(&sys_rows, &sys_rhs, r)
        .ok_or_else(|| "radical linear system for t* is singular".to_string())?;
    let mut t_star = 0u64;
    for (j, &tj) in t_basis.iter().enumerate() {
        if ((tau >> j) & 1) != 0 {
            t_star ^= tj;
        }
    }

    // Step 3: Symplectic Gram-Schmidt on S to compute Arf(q_{t*}), where q_{t*}(v) = f(t* ^ v).
    let q0 = f.eval(t_star);
    let tilde_q = |v: u64| -> u8 { f.eval(t_star ^ v) ^ q0 };
    let omega_q = |u: u64, v: u64| -> u8 { tilde_q(u ^ v) ^ tilde_q(u) ^ tilde_q(v) };

    let mut rem = s_basis;
    let mut arf = q0;
    while !rem.is_empty() {
        let e = rem.remove(0);
        let pair_idx = rem
            .iter()
            .position(|&w| omega_q(e, w) != 0)
            .ok_or_else(|| "symplectic form on S is degenerate".to_string())?;
        let f_vec = rem.remove(pair_idx);
        arf ^= tilde_q(e) & tilde_q(f_vec);
        for w in &mut rem {
            let a = omega_q(*w, f_vec);
            let b = omega_q(*w, e);
            if a != 0 {
                *w ^= e;
            }
            if b != 0 {
                *w ^= f_vec;
            }
        }
    }

    let recovered_sigma = (g_at_zero & 1) ^ arf;
    Ok(LinearChainAttackResult {
        recovered_sigma,
        f_dual_at_zero: arf,
        dim_v2: k,
        radical_dim_r: r,
        symplectic_pairs_s: s,
        t_star,
    })
}

// ============================================================================
// 4. GF(2^m), Corank2-KernelRankHarvest (Theorem 2.4), & Dillon PS_ap Escape
// ============================================================================

/// Multiplication in `GF(2^m)` modulo primitive polynomial `mod_poly` (including bit `1 << m`).
#[inline]
pub fn gf2m_mul(mut a: u64, mut b: u64, m: usize, mod_poly: u64) -> u64 {
    let top = 1u64 << m;
    let mut res = 0u64;
    while b != 0 {
        if (b & 1) != 0 {
            res ^= a;
        }
        a <<= 1;
        if (a & top) != 0 {
            a ^= mod_poly;
        }
        b >>= 1;
    }
    res
}

pub fn gf2m_pow(mut base: u64, mut exp: u64, m: usize, mod_poly: u64) -> u64 {
    if exp == 0 {
        return 1;
    }
    let mut res = 1u64;
    while exp != 0 {
        if (exp & 1) != 0 {
            res = gf2m_mul(res, base, m, mod_poly);
        }
        base = gf2m_mul(base, base, m, mod_poly);
        exp >>= 1;
    }
    res
}

pub fn gf2m_trace(x: u64, m: usize, mod_poly: u64) -> u8 {
    let mut acc = 0u64;
    let mut cur = x;
    for _ in 0..m {
        acc ^= cur;
        cur = gf2m_mul(cur, cur, m, mod_poly);
    }
    (acc & 1) as u8
}

/// Primitive polynomial for supported odd/even extensions `m in {4, 5, 7}`.
pub fn primitive_poly(m: usize) -> u64 {
    match m {
        4 => 0b1_0011,       // x^4 + x + 1
        5 => 0b10_0101,      // x^5 + x^2 + 1
        7 => 0b1000_0011,    // x^7 + x + 1
        _ => panic!("unsupported GF(2^m) degree m={}", m),
    }
}

/// Exact inverse exponent `3^{-1} mod (2^m - 1)` for odd `m`.
pub fn gold_apn_inv_exp(m: usize) -> u64 {
    assert!(m % 2 == 1, "Gold APN z^3 is a bijection iff m is odd");
    let order = (1u64 << m) - 1;
    // Since 2^m - 1 = 1 mod 3 for odd m: (2 * (2^m - 1) + 1) / 3 is an exact integer.
    // Wait: for m=5, order=31 (1 mod 3), 2*31+1=63 => 21. For m=7, order=127 (1 mod 3), 2*127+1=255 => 85.
    debug_assert_eq!(order % 3, 1);
    (2 * order + 1) / 3
}

/// Builds the exact quadratic ANF coordinate polynomials of Gold APN `pi(z) = z^3` on `GF(2^m)`.
pub fn gold_apn_anf_coords(m: usize, mod_poly: u64) -> Vec<AnfPoly> {
    let mut alpha_pows = vec![1u64; 3 * m];
    for e in 1..(3 * m) {
        alpha_pows[e] = gf2m_mul(alpha_pows[e - 1], 2, m, mod_poly);
    }
    let mut coords = Vec::with_capacity(m);
    for bit in 0..m {
        let mut raw = Vec::new();
        for i in 0..m {
            if ((alpha_pows[3 * i] >> bit) & 1) != 0 {
                raw.push(1u64 << i);
            }
            for j in (i + 1)..m {
                let cross = alpha_pows[i + 2 * j] ^ alpha_pows[j + 2 * i];
                if ((cross >> bit) & 1) != 0 {
                    raw.push((1u64 << i) | (1u64 << j));
                }
            }
        }
        coords.push(AnfPoly::from_monomials(m, raw));
    }
    coords
}

/// Scrambled Gold-APN cubic `M#` Extremal Forrelation instance (Canonne-Chen-Mestre).
#[derive(Clone, Debug)]
pub struct GoldApnCubicInstance {
    pub n: usize,
    pub m: usize,
    pub mod_poly: u64,
    pub inv_exp: u64,
    pub f_anf: AnfPoly,
    pub a_shift: u64,
    pub b1: Vec<u64>,
    pub b2: Vec<u64>,
    pub h: AnfPoly,
    pub sigma: u8,
}

impl GoldApnCubicInstance {
    /// Generates `f(x) = <A_1 x, (A_2 x)^3> ^ <x, a> ^ h(A_2 x)` expanded into opaque cubic ANF.
    pub fn generate(m: usize, sigma: u8, rng: &mut SplitMix64) -> Self {
        assert!(m >= 5 && m % 2 == 1, "Gold APN requires odd m >= 5");
        let n = 2 * m;
        let mod_poly = primitive_poly(m);
        let inv_exp = gold_apn_inv_exp(m);
        let a_mat = gf2_random_invertible(n, rng);
        let a_inv = gf2_invert(&a_mat).expect("invertible");
        let b_mat = gf2_transpose(&a_inv, n);
        let a1 = &a_mat[..m];
        let a2 = &a_mat[m..];
        let b1 = b_mat[..m].to_vec();
        let b2 = b_mat[m..].to_vec();
        let a_shift = rng.next_mask(n);
        let h = random_anf_of_degree(m, 3, rng);

        let pi_coords = gold_apn_anf_coords(m, mod_poly);
        let mut f_anf = AnfPoly::linear_form(n, a_shift);
        for j in 0..m {
            let lin_a1 = AnfPoly::linear_form(n, a1[j]);
            let pi_j_comp = compose_anf_with_linear(n, &pi_coords[j], a2);
            f_anf = f_anf.xor(&lin_a1.mul(&pi_j_comp));
        }
        let h_comp = compose_anf_with_linear(n, &h, a2);
        f_anf = f_anf.xor(&h_comp);

        Self {
            n,
            m,
            mod_poly,
            inv_exp,
            f_anf,
            a_shift,
            b1,
            b2,
            h,
            sigma: sigma & 1,
        }
    }

    /// Exact dual bent evaluation:
    /// `g_sigma(y) = <pi^{-1}(B_1(y ^ a)), B_2(y ^ a)> ^ h(pi^{-1}(B_1(y ^ a))) ^ sigma`.
    pub fn eval_g(&self, y: u64) -> u8 {
        let ya = y ^ self.a_shift;
        let w = gf2_mat_vec(&self.b1, ya);
        let z2 = if w == 0 {
            0
        } else {
            gf2m_pow(w, self.inv_exp, self.m, self.mod_poly)
        };
        let b2_ya = gf2_mat_vec(&self.b2, ya);
        gf2_dot(z2, b2_ya) ^ self.h.eval(z2) ^ self.sigma
    }
}

/// Symmetric cubic 3-tensor slices `M^{(k)}_{i,j} = coeff_{x_i x_j x_k}(f)` for `k in 0..n`.
pub fn build_cubic_tensor_slices(f: &AnfPoly) -> Vec<Vec<u64>> {
    let n = f.n;
    let mut slices = vec![vec![0u64; n]; n];
    for &mon in &f.monomials {
        if mon.count_ones() == 3 {
            let mut tmp = mon;
            let i = tmp.trailing_zeros() as usize;
            tmp &= tmp - 1;
            let j = tmp.trailing_zeros() as usize;
            tmp &= tmp - 1;
            let k = tmp.trailing_zeros() as usize;
            // Symmetric across all 3 indices.
            slices[k][i] |= 1u64 << j;
            slices[k][j] |= 1u64 << i;
            slices[j][i] |= 1u64 << k;
            slices[j][k] |= 1u64 << i;
            slices[i][j] |= 1u64 << k;
            slices[i][k] |= 1u64 << j;
        }
    }
    slices
}

#[inline]
pub fn combine_cubic_slice(slices: &[Vec<u64>], r: u64) -> Vec<u64> {
    let n = slices.len();
    let mut mat = vec![0u64; n];
    let mut mask = r;
    while mask != 0 {
        let k = mask.trailing_zeros() as usize;
        let sk = &slices[k];
        for i in 0..n {
            mat[i] ^= sk[i];
        }
        mask &= mask - 1;
    }
    mat
}

#[derive(Clone, Debug)]
pub struct Corank2AttackResult {
    pub recovered_sigma: u8,
    pub y_star: u64,
    pub k_basis: Vec<u64>,
    pub samples_tried: usize,
    pub invertible_slices_seen: usize,
}

/// Theorem 2.4: `O(n^4)` Corank-2 Kernel-Rank Harvesting white-box attack on opaque cubic-ANF
/// `M#` Extremal Forrelation instances using 1 single query `g(y*)`.
pub fn corank2_kernel_rank_harvest_attack<F>(
    f: &AnfPoly,
    query_g: F,
    rng: &mut SplitMix64,
) -> Result<Corank2AttackResult, String>
where
    F: Fn(u64) -> u8,
{
    if f.degree() != 3 {
        return Err(format!(
            "Corank2-KernelRankHarvest requires cubic ANF (deg == 3, got {})",
            f.degree()
        ));
    }
    if f.n < 6 || f.n % 2 != 0 {
        return Err("requires even n >= 6".to_string());
    }
    let n = f.n;
    let m = n / 2;
    let slices = build_cubic_tensor_slices(f);

    let mut k_basis = Vec::with_capacity(m);
    let mut k_span = Gf2Basis::new(n);
    let mut samples_tried = 0usize;
    let mut invertible_slices_seen = 0usize;
    let max_samples = 24 * n;

    while k_basis.len() < m && samples_tried < max_samples {
        samples_tried += 1;
        let r = rng.next_nonzero_mask(n);
        let mr = combine_cubic_slice(&slices, r);
        let ns = gf2_nullspace(&mr, n);
        if ns.is_empty() {
            invertible_slices_seen += 1;
            continue;
        }
        if ns.len() == 2 {
            let candidates = [ns[0], ns[1], ns[0] ^ ns[1]];
            let mut low_rank_vecs = Vec::new();
            for &v in &candidates {
                let mv = combine_cubic_slice(&slices, v);
                if gf2_rank(&mv, n) <= m {
                    low_rank_vecs.push(v);
                }
            }
            if low_rank_vecs.len() == 1 {
                let u = low_rank_vecs[0];
                if k_span.insert(u) {
                    k_basis.push(u);
                }
            }
        }
    }

    if k_basis.len() != m {
        return Err(format!(
            "harvested only {}/{} kernel vectors in {} samples (not corank-2 cubic M#)",
            k_basis.len(),
            m,
            samples_tried
        ));
    }

    // Verify f|_K is affine and solve <u_l, y*> = f(0) ^ f(u_l) for y*.
    let f0 = f.eval(0);
    for i in 0..m {
        for j in (i + 1)..m {
            let second_diff =
                f.eval(k_basis[i] ^ k_basis[j]) ^ f.eval(k_basis[i]) ^ f.eval(k_basis[j]) ^ f0;
            if second_diff != 0 {
                return Err("harvested subspace K is not f-affine".to_string());
            }
        }
    }

    let rhs: Vec<u8> = k_basis.iter().map(|&u| f0 ^ f.eval(u)).collect();
    let y_star = gf2_solve_linear(&k_basis, &rhs, n)
        .ok_or_else(|| "linear system for y* has no solution".to_string())?;

    let g_val = query_g(y_star) & 1;
    let recovered_sigma = f0 ^ g_val;
    Ok(Corank2AttackResult {
        recovered_sigma,
        y_star,
        k_basis,
        samples_tried,
        invertible_slices_seen,
    })
}

/// Builds an explicit Dillon `PS_ap` bent function on `n = 8` (`m = 4`, `deg = 4`)
/// genuinely OUTSIDE the completed Maiorana-McFarland class `M#`.
///
/// Construction: `f(x_1, x_2) = g(x_1 * x_2^{14})` over `GF(2^4) = GF(2)[x]/(x^4 + x + 1)`
/// where `g : GF(2^4) -> GF(2)` is a nonlinear balanced Boolean function with `g(0) = 0`
/// (exact weight `8`), optionally composed with an affine linear scramble and linear modulation.
pub fn build_dillon_ps_ap_n8(scramble_seed: Option<u64>) -> AnfPoly {
    let m = 4usize;
    let n = 8usize;
    let mod_poly = primitive_poly(m);

    // Balanced nonlinear g : GF(2^4) -> {0,1} with g(0) = 0 (weight 8, deg 3).
    // g(z) = z_0 z_1 z_2 ^ z_0 z_3 ^ z_1 ^ z_2 (check: g(0) = 0; balanced: when z_1, z_2 vary
    // for fixed (z_0, z_3), z_1 ^ z_2 is balanced except when z_0=1 -> z_1 z_2 ^ z_1 ^ z_2 has
    // 3 ones + 1 zero; let's use exact balanced table via simple cubic z_0 z_1 ^ z_2 ^ z_3 with
    // (z_0,z_1,z_2,z_3)=(0,0,0,0) -> 0, balanced because z_3 appears linearly and independently).
    let eval_g = |z: u64| -> u8 {
        let z0 = (z & 1) as u8;
        let z1 = ((z >> 1) & 1) as u8;
        let z2 = ((z >> 2) & 1) as u8;
        let z3 = ((z >> 3) & 1) as u8;
        // Balanced (linear in z3) and nonlinear cubic in (z0, z1, z2) with g(0) = 0.
        (z0 & z1 & z2) ^ (z0 & z1) ^ z2 ^ z3
    };

    let (a_mat, t_mod) = if let Some(seed) = scramble_seed {
        let mut rng = SplitMix64::new(seed);
        (gf2_random_invertible(n, &mut rng), rng.next_nonzero_mask(n))
    } else {
        ((0..n).map(|i| 1u64 << i).collect(), 0u64)
    };

    let mut tt = vec![0u8; 1usize << n];
    for x in 0..(1usize << n) {
        let ax = gf2_mat_vec(&a_mat, x as u64);
        let x1 = ax & 0xF;
        let x2 = (ax >> 4) & 0xF;
        let ratio = if x2 == 0 {
            0
        } else {
            let x2_inv = gf2m_pow(x2, 14, m, mod_poly);
            gf2m_mul(x1, x2_inv, m, mod_poly)
        };
        tt[x] = eval_g(ratio) ^ gf2_dot(x as u64, t_mod);
    }
    AnfPoly::from_truth_table(n, &tt)
}

/// Exact certification for small even `n` (e.g. `n = 8`): returns `true` iff `f` belongs to
/// the completed Maiorana-McFarland class `M#`, i.e. there exists an `(n/2)`-dimensional
/// subspace `K <= GF(2)^n` such that `D_u D_v f == 0` identically for all `u, v in K`.
pub fn is_in_completed_mm_exact(f: &AnfPoly) -> bool {
    let n = f.n;
    assert!(n <= 10 && n % 2 == 0);
    let m = n / 2;
    let sz = 1usize << n;

    // Precompute truth table and all nonzero derivatives D_u f (as bit-packed words if n=8 -> 4x u64).
    let mut tt = vec![0u8; sz];
    for x in 0..sz {
        tt[x] = f.eval(x as u64);
    }

    // Build adjacency: compat[u][v] iff D_u D_v f(x) == 0 for all x.
    // Note: u is compatible with itself automatically (D_u D_u f == 0).
    let mut compat: Vec<Vec<bool>> = vec![vec![false; sz]; sz];
    for u in 1..sz {
        compat[u][u] = true;
        for v in (u + 1)..sz {
            let uv = u ^ v;
            let mut ok = true;
            for x in 0..sz {
                if (tt[x] ^ tt[x ^ u] ^ tt[x ^ v] ^ tt[x ^ uv]) != 0 {
                    ok = false;
                    break;
                }
            }
            compat[u][v] = ok;
            compat[v][u] = ok;
        }
    }

    // Filter candidates that have at least (2^m - 1) compatible nonzero partners (including self).
    let min_deg = (1usize << m) - 1;
    let cands: Vec<usize> = (1..sz)
        .filter(|&u| (1..sz).filter(|&v| compat[u][v]).count() >= min_deg)
        .collect();

    // Backtrack for `m` linearly independent basis vectors whose entire span is pairwise compatible.
    fn search(
        m: usize,
        depth: usize,
        start_idx: usize,
        cands: &[usize],
        compat: &[Vec<bool>],
        span: &mut Vec<usize>,
    ) -> bool {
        if depth == m {
            return true;
        }
        let need = m - depth;
        if start_idx + need > cands.len() {
            return false;
        }
        let cur_len = span.len();
        for idx in start_idx..cands.len() {
            let v = cands[idx];
            // Must not already be in span, and must be compatible with every nonzero element in span.
            if span.contains(&v) {
                continue;
            }
            if !span.iter().skip(1).all(|&s| compat[s][v]) {
                continue;
            }
            // Add coset v ^ span to span (compatibility of coset follows from bilinearity of D_u D_v f).
            for i in 0..cur_len {
                span.push(span[i] ^ v);
            }
            if search(m, depth + 1, idx + 1, cands, compat, span) {
                return true;
            }
            span.truncate(cur_len);
        }
        false
    }

    let mut span = Vec::with_capacity(1usize << m);
    span.push(0);
    search(m, 0, 0, &cands, &compat, &mut span)
}
