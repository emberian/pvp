//! Exact solvers, compilers, and phase-transition witnesses for Permuted ROBP `2`-Forrelation.
//!
//! This module complements `lean/PvPCore/PermutedROBPForrelation.lean` with zero external crates:
//!
//! 1. **Same-order exact transfer-matrix collapse (`O(N w_1^2 w_2^2)` / `O(N w_1 w_2)`):**
//!    evaluates `S(f, g) = sum_{x,y} (-1)^{f(x) ^ (x . y) ^ g(y)}` identically whenever `f` and `g`
//!    share a variable order.
//! 2. **Bounded-cutwidth interleaved DP (`O(N w_1 w_2 2^k)`):** computes the exact optimal
//!    monotone interleaving schedule via `O(N^2)` DP and evaluates `S(f, g)` exactly in `i128`
//!    for arbitrary variable orderings with interleaved frontier cutwidth `k`.
//! 3. **Width-2 ROBP permuted collapse (`L` / `PromiseP`):**
//!    - Exact `O(N^2 w)` rank-1 tensor decomposition solver against ANY width-`w` ROBP in ANY
//!      variable order (`width2_vs_permuted_robp_exact_sum`),
//!    - Deterministic exact Goldreich-Levin / Kushilevitz-Mansour heavy-Fourier tree search
//!      (`robp_km_heavy_fourier`, `robp_km_forrelation_approx`), leveraging the `O(N)` width-2
//!      Fourier `L_1`-norm bound of Bogdanov-Dvir-Verbin-Yehudayoff (2013) and
//!      Steinke-Vadhan-Wan (2014).
//! 4. **Width-4 Ring-Copy cubic compiler (`GapP`-complete / `Scaled-PromiseBQP`-hard):**
//!    compiles any cubic polynomial `P` on `v` variables (`D` literal occurrences, `N = 4D` wires)
//!    into width-4 ROBP `f_row` and permuted width-4 bent matching `g_col = b o pi` satisfying
//!    `S(f_row, g_col) = 2^N * sum_z (-1)^{P(z)}`, plus exact Myhill-Nerode minimal-width auditing.
//! 5. **FGHZ-style backward-lightcone quantization collapse & exact sign recovery:**
//!    explicitly adapting the constant-depth backward-lightcone quantization technique of
//!    Fenner-Green-Homer-Zhang (`quant-ph/0312209`, *Theory of Computing* 2005) to bounded-degree
//!    `2`-Forrelation, with greedy lightcone-disjoint independent-set early rejection, joint
//!    imperfect-support collapse, and exact `O(N)` component-Walsh sign recovery.
//! 6. **Non-local width-6 escape witness (`b_m ^ AND_{2m}`):** explicit 6-state ROBP breaking
//!    every constant quantization gap `2^{-L}` with `1 - p_i(0) = 2^{-(2m - 1)}` on all `2m` wires
//!    while `Phi = 1 - 2^{-(2m - 1)}`.

use crate::common::{SplitMix64, bsign, fwht};
use std::collections::{BTreeMap, BTreeSet, HashMap};

/// Deterministic Read-Once Branching Program (ROBP) of width `width` over `n` Boolean variables
/// read in permutation order `order[0], order[1], ..., order[n - 1]`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Robp {
    /// Total number of input variables `n`.
    pub n: usize,
    /// Number of states per layer (`0..width`).
    pub width: usize,
    /// Variable reading order: `order[layer]` is the variable index in `0..n` read at `layer`.
    pub order: Vec<usize>,
    /// Start state in `0..width`.
    pub start: usize,
    /// Layer transitions: `trans[layer][state][bit]` is the next state in `0..width`.
    pub trans: Vec<Vec<[usize; 2]>>,
    /// Acceptance table at layer `n`: `accept[state]`.
    pub accept: Vec<bool>,
}

impl Robp {
    /// Construct an identity-order ROBP (`order = [0, 1, ..., n - 1]`) from layer transitions.
    pub fn new_identity(
        width: usize,
        start: usize,
        trans: Vec<Vec<[usize; 2]>>,
        accept: Vec<bool>,
    ) -> Self {
        let n = trans.len();
        Self {
            n,
            width,
            order: (0..n).collect(),
            start,
            trans,
            accept,
        }
    }

    /// Returns `true` iff `self.order == [0, 1, ..., n - 1]`.
    #[inline]
    pub fn is_identity_order(&self) -> bool {
        self.order.iter().enumerate().all(|(i, &v)| i == v)
    }

    /// Validate dimensions, permutation property of `order`, and state indices.
    pub fn validate(&self) -> Result<(), String> {
        if self.width == 0 {
            return Err("ROBP width must be >= 1".into());
        }
        if self.start >= self.width {
            return Err(format!("start state {} >= width {}", self.start, self.width));
        }
        if self.order.len() != self.n {
            return Err(format!("order length {} != n {}", self.order.len(), self.n));
        }
        if self.trans.len() != self.n {
            return Err(format!("trans layers {} != n {}", self.trans.len(), self.n));
        }
        if self.accept.len() != self.width {
            return Err(format!(
                "accept length {} != width {}",
                self.accept.len(),
                self.width
            ));
        }
        let mut seen = vec![false; self.n];
        for (layer, &var) in self.order.iter().enumerate() {
            if var >= self.n {
                return Err(format!("order[{}] = {} >= n {}", layer, var, self.n));
            }
            if seen[var] {
                return Err(format!("duplicate variable {} in ROBP order", var));
            }
            seen[var] = true;
            if self.trans[layer].len() != self.width {
                return Err(format!(
                    "trans[{}] state count {} != width {}",
                    layer,
                    self.trans[layer].len(),
                    self.width
                ));
            }
            for (s, &[t0, t1]) in self.trans[layer].iter().enumerate() {
                if t0 >= self.width || t1 >= self.width {
                    return Err(format!(
                        "trans[{}][{}] = [{}, {}] out of range width {}",
                        layer, s, t0, t1, self.width
                    ));
                }
            }
        }
        Ok(())
    }

    /// Evaluate the ROBP on a `u64` bitmask (bit `i` is variable `i`).
    pub fn eval_u64(&self, bits: u64) -> bool {
        let mut s = self.start;
        for layer in 0..self.n {
            let var = self.order[layer];
            let b = ((bits >> var) & 1) as usize;
            s = self.trans[layer][s][b];
        }
        self.accept[s]
    }

    /// Fast-path evaluation on a `u64` bitmask assuming identity variable order (`order[i] == i`).
    #[inline]
    pub fn eval_u64_identity(&self, bits: u64) -> bool {
        debug_assert!(self.is_identity_order());
        let mut s = self.start;
        for (layer, table) in self.trans.iter().enumerate() {
            let b = ((bits >> layer) & 1) as usize;
            s = table[s][b];
        }
        self.accept[s]
    }

    /// Evaluate the ROBP on a Boolean slice of length `n`.
    pub fn eval_slice(&self, bits: &[bool]) -> bool {
        assert_eq!(bits.len(), self.n);
        let mut s = self.start;
        for layer in 0..self.n {
            let b = usize::from(bits[self.order[layer]]);
            s = self.trans[layer][s][b];
        }
        self.accept[s]
    }

    /// Exact bias sum `sum_{x in {0,1}^n} (-1)^{self(x)}` in `O(n * width)` integer ops.
    pub fn bias_sum(&self) -> i128 {
        let mut v = vec![0i128; self.width];
        v[self.start] = 1;
        for layer in &self.trans {
            let mut next = vec![0i128; self.width];
            for (s, &[t0, t1]) in layer.iter().enumerate() {
                let val = v[s];
                if val != 0 {
                    next[t0] += val;
                    next[t1] += val;
                }
            }
            v = next;
        }
        let mut acc = 0i128;
        for s in 0..self.width {
            acc += if self.accept[s] { -v[s] } else { v[s] };
        }
        acc
    }

    /// Evaluates `sum_{x in {0,1}^n} (prod_j var_weights[j][x_j]) * (-1)^{self(x)}` in `O(n * width)` ops.
    pub fn weighted_sign_sum(&self, var_weights: &[[i128; 2]]) -> i128 {
        debug_assert_eq!(var_weights.len(), self.n);
        let mut v = vec![0i128; self.width];
        v[self.start] = 1;
        for (layer, &var) in self.order.iter().enumerate() {
            let w = var_weights[var];
            let mut next = vec![0i128; self.width];
            for (s, &[t0, t1]) in self.trans[layer].iter().enumerate() {
                let val = v[s];
                if val != 0 {
                    next[t0] += val * w[0];
                    next[t1] += val * w[1];
                }
            }
            v = next;
        }
        let mut acc = 0i128;
        for s in 0..self.width {
            acc += if self.accept[s] { -v[s] } else { v[s] };
        }
        acc
    }

    /// Exact `(-1)^{self(x)}` truth table for small `n <= 22`.
    pub fn truth_table_pm1(&self) -> Vec<i128> {
        assert!(self.n <= 22, "brute-force truth table limited to n <= 22");
        let sz = 1usize << self.n;
        let mut tt = Vec::with_capacity(sz);
        if self.is_identity_order() {
            for x in 0..sz {
                tt.push(bsign(self.eval_u64_identity(x as u64)));
            }
        } else {
            for x in 0..sz {
                tt.push(bsign(self.eval_u64(x as u64)));
            }
        }
        tt
    }

    /// Deterministic random ROBP of width `width` on `n` variables with reading order `order`.
    pub fn random(n: usize, width: usize, order: Vec<usize>, rng: &mut SplitMix64) -> Self {
        let start = rng.next_usize(width);
        let mut trans = Vec::with_capacity(n);
        for _ in 0..n {
            let mut layer = Vec::with_capacity(width);
            for _ in 0..width {
                let t0 = rng.next_usize(width);
                let t1 = rng.next_usize(width);
                layer.push([t0, t1]);
            }
            trans.push(layer);
        }
        let mut accept = Vec::with_capacity(width);
        for _ in 0..width {
            accept.push(rng.next_bool());
        }
        if width >= 2 && accept.iter().all(|&a| a == accept[0]) {
            accept[width - 1] = !accept[0];
        }
        Self {
            n,
            width,
            order,
            start,
            trans,
            accept,
        }
    }

    /// Width-3 ROBP computing a read-once CNF: conjunction of disjoint clauses, where each clause
    /// is a slice of literal polarities (`false` = positive literal `u_e`, `true` = negated `!u_e`).
    pub fn read_once_cnf_width3(clauses: &[Vec<bool>], order: Vec<usize>) -> Result<Self, String> {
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
                    tbl[0][bit] = 0;
                    if len == 1 {
                        let nxt = if lit_true { 2 } else { 0 };
                        tbl[1][bit] = nxt;
                        tbl[2][bit] = nxt;
                    } else if is_last {
                        tbl[1][bit] = if lit_true { 2 } else { 0 };
                        tbl[2][bit] = 2;
                    } else if idx == 0 {
                        let nxt = if lit_true { 2 } else { 1 };
                        tbl[1][bit] = nxt;
                        tbl[2][bit] = nxt;
                    } else {
                        tbl[1][bit] = if lit_true { 2 } else { 1 };
                        tbl[2][bit] = 2;
                    }
                }
                trans.push(tbl);
            }
        }
        let start = if has_empty { 0 } else { 2 };
        let robp = Self {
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

    /// Return a new ROBP reading variables in `new_order` while applying the same layer tables
    /// (i.e. composing with a variable permutation).
    pub fn with_order(&self, new_order: Vec<usize>) -> Result<Self, String> {
        let mut out = self.clone();
        out.order = new_order;
        out.validate()?;
        Ok(out)
    }

    /// Concatenate two ROBPs of identical width on disjoint contiguous variable ranges,
    /// passing the exit state of `self` directly into `other` (ignoring `other.start`).
    pub fn append_chain(&self, other: &Robp) -> Result<Robp, String> {
        if self.width != other.width {
            return Err(format!(
                "append_chain width mismatch: {} vs {}",
                self.width, other.width
            ));
        }
        let n = self.n + other.n;
        let mut order = Vec::with_capacity(n);
        order.extend_from_slice(&self.order);
        order.extend(other.order.iter().map(|&v| v + self.n));
        let mut trans = Vec::with_capacity(n);
        trans.extend(self.trans.iter().cloned());
        trans.extend(other.trans.iter().cloned());
        let out = Robp {
            n,
            width: self.width,
            order,
            start: self.start,
            trans,
            accept: other.accept.clone(),
        };
        out.validate()?;
        Ok(out)
    }
}

/// Normalized `2`-Forrelation amplitude `Phi(f, g) = S(f, g) / 2^{3n/2}`.
pub fn sum_to_amplitude_f64(n: usize, sum: i128) -> f64 {
    (sum as f64) / 2.0_f64.powf(1.5 * (n as f64))
}

/// Exact unnormalized `2`-Forrelation statevector:
/// `psi_unnorm[z] = sum_{x,y} (-1)^{z.x ^ f(x) ^ x.y ^ g(y)}`.
pub fn exact_2forr_statevector_unnorm(
    n: usize,
    f: impl Fn(u64) -> bool,
    g: impl Fn(u64) -> bool,
) -> Vec<i128> {
    assert!(n <= 22, "statevector oracle is intended for n <= 22");
    let size = 1usize << n;
    let mut buf = vec![0i128; size];
    for y in 0..size {
        buf[y] = bsign(g(y as u64));
    }
    fwht(&mut buf);
    for x in 0..size {
        buf[x] *= bsign(f(x as u64));
    }
    fwht(&mut buf);
    buf
}

/// Exact single-qubit `0`-marginals `(M_i, p_i(0))` from `psi_unnorm`, where `p_i(0) = M_i / 2^{3n}`.
pub fn exact_single_qubit_marginals(n: usize, psi_unnorm: &[i128]) -> Vec<(u128, f64)> {
    assert_eq!(psi_unnorm.len(), 1usize << n);
    let denom = 2.0_f64.powi((3 * n) as i32);
    let mut out = Vec::with_capacity(n);
    for i in 0..n {
        let bit = 1usize << i;
        let mut m = 0u128;
        for (z, &amp) in psi_unnorm.iter().enumerate() {
            if (z & bit) == 0 {
                let a = amp.unsigned_abs();
                m += a * a;
            }
        }
        out.push((m, (m as f64) / denom));
    }
    out
}

/// Exact Myhill-Nerode minimal ROBP width of a Boolean function `f` on `n` bits in natural
/// reading order `0, 1, ..., n - 1`.
pub fn min_robp_width(n: usize, f: impl Fn(u64) -> bool) -> usize {
    assert!(n <= 18, "Myhill-Nerode residual table is intended for n <= 18");
    let total = 1usize << n;
    let mut table = vec![false; total];
    for x in 0..total {
        table[x] = f(x as u64);
    }
    let mut max_w = 1usize;
    for k in 0..=n {
        let prefix_cnt = 1usize << k;
        let suffix_cnt = 1usize << (n - k);
        let mut distinct: BTreeSet<Vec<bool>> = BTreeSet::new();
        for p in 0..prefix_cnt {
            let mut residual = Vec::with_capacity(suffix_cnt);
            for s in 0..suffix_cnt {
                let x = p | (s << k);
                residual.push(table[x]);
            }
            distinct.insert(residual);
        }
        if distinct.len() > max_w {
            max_w = distinct.len();
        }
    }
    max_w
}

// ============================================================================
// PART 1A: SAME-ORDER TRANSFER-MATRIX COLLAPSE (O(N w_1^2 w_2^2) / O(N w_1 w_2))
// ============================================================================

/// Exact same-order ROBP `2`-Forrelation via explicit `(w_1 w_2) x (w_1 w_2)` layer transfer
/// matrices `M^(i) = sum_{a,b} (-1)^{ab} T_f^(i)(a) (x) T_g^(i)(b)`, matching Lean's
/// `sameOrder_robp_2forr_eq_transfer_product`.
pub fn same_order_robp_2forr_sum_matrix(f: &Robp, g: &Robp) -> Result<i128, String> {
    f.validate()?;
    g.validate()?;
    if f.n != g.n {
        return Err(format!("dimension mismatch: {} vs {}", f.n, g.n));
    }
    if f.order != g.order {
        return Err("same_order_robp_2forr_sum_matrix requires identical variable orders".into());
    }
    let d = f.width * g.width;
    let mut prod = vec![0i128; d * d];
    for i in 0..d {
        prod[i * d + i] = 1;
    }
    let mut layer_mat = vec![0i128; d * d];
    let mut next = vec![0i128; d * d];
    for layer in 0..f.n {
        layer_mat.fill(0);
        for sf in 0..f.width {
            for sg in 0..g.width {
                let row = sf * g.width + sg;
                for a in 0..2 {
                    let tf = f.trans[layer][sf][a];
                    for b in 0..2 {
                        let tg = g.trans[layer][sg][b];
                        let col = tf * g.width + tg;
                        let sign = if a == 1 && b == 1 { -1i128 } else { 1i128 };
                        layer_mat[row * d + col] += sign;
                    }
                }
            }
        }
        next.fill(0);
        for r in 0..d {
            for k in 0..d {
                let a = prod[r * d + k];
                if a == 0 {
                    continue;
                }
                for c in 0..d {
                    next[r * d + c] += a * layer_mat[k * d + c];
                }
            }
        }
        std::mem::swap(&mut prod, &mut next);
    }
    let start_row = f.start * g.width + g.start;
    let mut sum = 0i128;
    for sf in 0..f.width {
        for sg in 0..g.width {
            let col = sf * g.width + sg;
            sum += prod[start_row * d + col] * bsign(f.accept[sf] ^ g.accept[sg]);
        }
    }
    Ok(sum)
}

/// Fast `O(N w_1 w_2)` exact same-order ROBP `2`-Forrelation via row-vector transfer propagation,
/// matching Lean's `sameOrder_robp_2forr_eq_start_row_dot`.
pub fn same_order_robp_2forr_sum(f: &Robp, g: &Robp) -> Result<i128, String> {
    f.validate()?;
    g.validate()?;
    if f.n != g.n {
        return Err(format!("dimension mismatch: {} vs {}", f.n, g.n));
    }
    if f.order != g.order {
        return Err("same_order_robp_2forr_sum requires identical variable orders".into());
    }
    let d = f.width * g.width;
    let mut cur = vec![0i128; d];
    let mut nxt = vec![0i128; d];
    cur[f.start * g.width + g.start] = 1;
    for layer in 0..f.n {
        nxt.fill(0);
        for sf in 0..f.width {
            let [tf0, tf1] = f.trans[layer][sf];
            for sg in 0..g.width {
                let val = cur[sf * g.width + sg];
                if val == 0 {
                    continue;
                }
                let [tg0, tg1] = g.trans[layer][sg];
                nxt[tf0 * g.width + tg0] += val;
                nxt[tf0 * g.width + tg1] += val;
                nxt[tf1 * g.width + tg0] += val;
                nxt[tf1 * g.width + tg1] -= val;
            }
        }
        std::mem::swap(&mut cur, &mut nxt);
    }
    let mut sum = 0i128;
    for sf in 0..f.width {
        for sg in 0..g.width {
            sum += cur[sf * g.width + sg] * bsign(f.accept[sf] ^ g.accept[sg]);
        }
    }
    Ok(sum)
}

/// Normalized `f64` same-order ROBP `2`-Forrelation amplitude `Phi(f, g)` scaling by `2^{-3/2}`
/// at each layer so arbitrary lengths `N >= 1000` never overflow `i128`.
pub fn same_order_robp_2forr_amplitude_f64(f: &Robp, g: &Robp) -> Result<f64, String> {
    f.validate()?;
    g.validate()?;
    if f.n != g.n {
        return Err(format!("dimension mismatch: {} vs {}", f.n, g.n));
    }
    if f.order != g.order {
        return Err("same_order_robp_2forr_amplitude_f64 requires identical variable orders".into());
    }
    let scale = 2.0_f64.powf(-1.5);
    let d = f.width * g.width;
    let mut cur = vec![0.0f64; d];
    let mut nxt = vec![0.0f64; d];
    cur[f.start * g.width + g.start] = 1.0;
    for layer in 0..f.n {
        nxt.fill(0.0);
        for sf in 0..f.width {
            let [tf0, tf1] = f.trans[layer][sf];
            for sg in 0..g.width {
                let val = cur[sf * g.width + sg] * scale;
                if val == 0.0 {
                    continue;
                }
                let [tg0, tg1] = g.trans[layer][sg];
                nxt[tf0 * g.width + tg0] += val;
                nxt[tf0 * g.width + tg1] += val;
                nxt[tf1 * g.width + tg0] += val;
                nxt[tf1 * g.width + tg1] -= val;
            }
        }
        std::mem::swap(&mut cur, &mut nxt);
    }
    let mut sum = 0.0f64;
    for sf in 0..f.width {
        for sg in 0..g.width {
            sum += cur[sf * g.width + sg] * (bsign(f.accept[sf] ^ g.accept[sg]) as f64);
        }
    }
    Ok(sum)
}

// ============================================================================
// PART 1B: BOUNDED-CUTWIDTH INTERLEAVED DP (O(N w_1 w_2 2^k))
// ============================================================================

/// One step in a monotone interleaving of `f`'s layers and `g`'s layers.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum InterleaveStep {
    ReadF(usize),
    ReadG(usize),
}

/// Optimal monotone interleaving schedule minimizing the maximum open-wire frontier size
/// `k = max_{(i,j)} |{order_f[0..i]} Δ {order_g[0..j]}|` in `O(N^2)` time.
pub fn optimal_interleave_schedule(
    order_f: &[usize],
    order_g: &[usize],
) -> Result<(usize, Vec<InterleaveStep>), String> {
    let n = order_f.len();
    if order_g.len() != n {
        return Err("order_f and order_g must have the same length".into());
    }
    let mut pos_g = vec![usize::MAX; n];
    for (j, &v) in order_g.iter().enumerate() {
        if v >= n || pos_g[v] != usize::MAX {
            return Err("order_g is not a valid permutation".into());
        }
        pos_g[v] = j;
    }
    let mut seen_f = vec![false; n];
    for &v in order_f {
        if v >= n || seen_f[v] {
            return Err("order_f is not a valid permutation".into());
        }
        seen_f[v] = true;
    }

    // `both[i][j]` = |order_f[0..i] ∩ order_g[0..j]|, so frontier size is `i + j - 2 * both[i][j]`.
    let stride = n + 1;
    let mut both = vec![0usize; stride * stride];
    for i in 1..=n {
        let vg_pos = pos_g[order_f[i - 1]];
        for j in 1..=n {
            let add = usize::from(vg_pos < j);
            both[i * stride + j] = both[(i - 1) * stride + j] + add;
        }
    }
    let frontier_sz = |i: usize, j: usize| -> usize { i + j - 2 * both[i * stride + j] };

    // DP: `dp[i][j]` = minimum max-frontier size along any monotone path from `(0, 0)` to `(i, j)`.
    let mut dp = vec![usize::MAX; stride * stride];
    let mut choice = vec![0u8; stride * stride]; // 1 = from (i-1, j), 2 = from (i, j-1)
    dp[0] = 0;
    for i in 0..=n {
        for j in 0..=n {
            if i == 0 && j == 0 {
                continue;
            }
            let cur_f = frontier_sz(i, j);
            let mut best = usize::MAX;
            let mut best_c = 0u8;
            if i > 0 {
                let cand = dp[(i - 1) * stride + j].max(cur_f);
                if cand < best {
                    best = cand;
                    best_c = 1;
                }
            }
            if j > 0 {
                let cand = dp[i * stride + (j - 1)].max(cur_f);
                if cand < best {
                    best = cand;
                    best_c = 2;
                }
            }
            dp[i * stride + j] = best;
            choice[i * stride + j] = best_c;
        }
    }
    let min_cutwidth = dp[n * stride + n];
    let mut steps = Vec::with_capacity(2 * n);
    let (mut i, mut j) = (n, n);
    while i > 0 || j > 0 {
        match choice[i * stride + j] {
            1 => {
                i -= 1;
                steps.push(InterleaveStep::ReadF(i));
            }
            2 => {
                j -= 1;
                steps.push(InterleaveStep::ReadG(j));
            }
            _ => unreachable!(),
        }
    }
    steps.reverse();
    Ok((min_cutwidth, steps))
}

/// Exact bounded-cutwidth `2`-Forrelation DP (`O(N w_1 w_2 2^k)` time and `O(w_1 w_2 2^k)` space),
/// returning `(exact_sum_i128, cutwidth)`. Rejects cleanly if `cutwidth > max_cutwidth`.
pub fn cutwidth_robp_2forr_sum(
    f: &Robp,
    g: &Robp,
    max_cutwidth: usize,
) -> Result<(i128, usize), String> {
    f.validate()?;
    g.validate()?;
    if f.n != g.n {
        return Err(format!("dimension mismatch: {} vs {}", f.n, g.n));
    }
    let (cutwidth, schedule) = optimal_interleave_schedule(&f.order, &g.order)?;
    if cutwidth > max_cutwidth {
        return Err(format!(
            "interleaved cutwidth {} exceeds max_cutwidth {}",
            cutwidth, max_cutwidth
        ));
    }
    let wf = f.width;
    let wg = g.width;
    let pair_dim = wf * wg;

    // Maintain active frontier variables in a vector `frontier: Vec<usize>`.
    // DP table indexed by `(mask << 0) * pair_dim + (sf * wg + sg)`.
    let mut frontier: Vec<usize> = Vec::new();
    let mut dp = vec![0i128; pair_dim];
    dp[f.start * wg + g.start] = 1;

    for step in schedule {
        match step {
            InterleaveStep::ReadF(layer_f) => {
                let var = f.order[layer_f];
                if let Some(pos) = frontier.iter().position(|&v| v == var) {
                    // Variable `var` was already read by `g`; contract out its bit with (-1)^{a * b}!
                    let old_k = frontier.len();
                    let new_k = old_k - 1;
                    let low_mask = (1usize << pos) - 1;
                    let mut next = vec![0i128; (1usize << new_k) * pair_dim];
                    for mask in 0..(1usize << old_k) {
                        let y_bit = (mask >> pos) & 1;
                        let new_mask = (mask & low_mask) | ((mask >> (pos + 1)) << pos);
                        let src_off = mask * pair_dim;
                        let dst_off = new_mask * pair_dim;
                        for sf in 0..wf {
                            let [tf0, tf1] = f.trans[layer_f][sf];
                            for sg in 0..wg {
                                let val = dp[src_off + sf * wg + sg];
                                if val == 0 {
                                    continue;
                                }
                                // a = 0 -> (-1)^{0 * y} = +1
                                next[dst_off + tf0 * wg + sg] += val;
                                // a = 1 -> (-1)^{1 * y}
                                if y_bit == 1 {
                                    next[dst_off + tf1 * wg + sg] -= val;
                                } else {
                                    next[dst_off + tf1 * wg + sg] += val;
                                }
                            }
                        }
                    }
                    frontier.remove(pos);
                    dp = next;
                } else {
                    // Variable `var` enters the frontier at bit position `old_k`.
                    let old_k = frontier.len();
                    let new_k = old_k + 1;
                    let mut next = vec![0i128; (1usize << new_k) * pair_dim];
                    for mask in 0..(1usize << old_k) {
                        let src_off = mask * pair_dim;
                        let dst0 = mask * pair_dim;
                        let dst1 = (mask | (1usize << old_k)) * pair_dim;
                        for sf in 0..wf {
                            let [tf0, tf1] = f.trans[layer_f][sf];
                            for sg in 0..wg {
                                let val = dp[src_off + sf * wg + sg];
                                if val == 0 {
                                    continue;
                                }
                                next[dst0 + tf0 * wg + sg] += val;
                                next[dst1 + tf1 * wg + sg] += val;
                            }
                        }
                    }
                    frontier.push(var);
                    dp = next;
                }
            }
            InterleaveStep::ReadG(layer_g) => {
                let var = g.order[layer_g];
                if let Some(pos) = frontier.iter().position(|&v| v == var) {
                    // Variable `var` was already read by `f`; contract out its bit with (-1)^{x * b}!
                    let old_k = frontier.len();
                    let new_k = old_k - 1;
                    let low_mask = (1usize << pos) - 1;
                    let mut next = vec![0i128; (1usize << new_k) * pair_dim];
                    for mask in 0..(1usize << old_k) {
                        let x_bit = (mask >> pos) & 1;
                        let new_mask = (mask & low_mask) | ((mask >> (pos + 1)) << pos);
                        let src_off = mask * pair_dim;
                        let dst_off = new_mask * pair_dim;
                        for sf in 0..wf {
                            for sg in 0..wg {
                                let val = dp[src_off + sf * wg + sg];
                                if val == 0 {
                                    continue;
                                }
                                let [tg0, tg1] = g.trans[layer_g][sg];
                                next[dst_off + sf * wg + tg0] += val;
                                if x_bit == 1 {
                                    next[dst_off + sf * wg + tg1] -= val;
                                } else {
                                    next[dst_off + sf * wg + tg1] += val;
                                }
                            }
                        }
                    }
                    frontier.remove(pos);
                    dp = next;
                } else {
                    let old_k = frontier.len();
                    let new_k = old_k + 1;
                    let mut next = vec![0i128; (1usize << new_k) * pair_dim];
                    for mask in 0..(1usize << old_k) {
                        let src_off = mask * pair_dim;
                        let dst0 = mask * pair_dim;
                        let dst1 = (mask | (1usize << old_k)) * pair_dim;
                        for sf in 0..wf {
                            for sg in 0..wg {
                                let val = dp[src_off + sf * wg + sg];
                                if val == 0 {
                                    continue;
                                }
                                let [tg0, tg1] = g.trans[layer_g][sg];
                                next[dst0 + sf * wg + tg0] += val;
                                next[dst1 + sf * wg + tg1] += val;
                            }
                        }
                    }
                    frontier.push(var);
                    dp = next;
                }
            }
        }
    }

    assert!(frontier.is_empty());
    let mut sum = 0i128;
    for sf in 0..wf {
        for sg in 0..wg {
            sum += dp[sf * wg + sg] * bsign(f.accept[sf] ^ g.accept[sg]);
        }
    }
    Ok((sum, cutwidth))
}

// ============================================================================
// PART 1C: WIDTH-2 ROBP EXACT RANK-1 COLLAPSE & DETERMINISTIC KM HEAVY-FOURIER
// ============================================================================

/// Rank-1 product term `coeff * prod_{var=0}^{n-1} factor[var][x_var]` in the exact `(n+1)`-term
/// decomposition of `(-1)^{P(x)}` for a width-2 ROBP `P` (matching Lean's `width2_robp_rank1_decomp`).
#[derive(Clone, Debug)]
pub struct Width2Rank1Term {
    pub coeff: i128,
    pub factor: Vec<[i128; 2]>,
}

/// Decompose `(-1)^{P(x)}` for ANY width-2 ROBP `P` into at most `n + 1` exact rank-1 products
/// `sum_r coeff_r * prod_v factor[r][v][x_v]`.
pub fn width2_robp_rank1_terms(p: &Robp) -> Result<Vec<Width2Rank1Term>, String> {
    p.validate()?;
    if p.width != 2 {
        return Err(format!("expected width-2 ROBP, got width {}", p.width));
    }
    let sign_state = |s: usize| -> i128 { if s == 0 { 1 } else { -1 } };
    let a0 = bsign(p.accept[0]);
    let a1 = bsign(p.accept[1]);
    // Write `(-1)^{accept(s)} = out_c + out_d * sign_state(s)` (both in {-1, 0, 1}).
    let out_c = (a0 + a1) / 2;
    let out_d = (a0 - a1) / 2;

    if out_d == 0 {
        // Constant function!
        return Ok(vec![Width2Rank1Term {
            coeff: out_c,
            factor: vec![[1, 1]; p.n],
        }]);
    }

    // Represent `sign_state(run_k(x)) = sum_terms coeff * prod_{layer < k} factor[var][bit]`
    // starting from layer 0: `sign_state(start)` (a single constant term!).
    // Actually going forward from layer `0` to `n - 1` keeps at most `layer + 1` terms directly:
    //   `sign_state(t_b(s)) = c_b + d_b * sign_state(s)`
    // where `c_b = (sign(t_b(0)) + sign(t_b(1))) / 2`, `d_b = (sign(t_b(0)) - sign(t_b(1))) / 2`.
    // Wait: at layer `l` reading `var = p.order[l]`:
    //   - EVERY existing term gets multiplied by `[d_0, d_1]` on variable `var`!
    //   - ONE new rank-1 term is spawned: `coeff = 1`, `[1, 1]` on all previous variables,
    //     and `[c_0, c_1]` on `var`!
    let mut terms: Vec<Width2Rank1Term> = vec![Width2Rank1Term {
        coeff: sign_state(p.start),
        factor: vec![[1, 1]; p.n],
    }];

    for layer in 0..p.n {
        let var = p.order[layer];
        let t00 = sign_state(p.trans[layer][0][0]);
        let t10 = sign_state(p.trans[layer][1][0]);
        let t01 = sign_state(p.trans[layer][0][1]);
        let t11 = sign_state(p.trans[layer][1][1]);
        let c0 = (t00 + t10) / 2;
        let d0 = (t00 - t10) / 2;
        let c1 = (t01 + t11) / 2;
        let d1 = (t01 - t11) / 2;

        for term in &mut terms {
            term.factor[var] = [d0, d1];
        }
        if c0 != 0 || c1 != 0 {
            let mut fresh = Width2Rank1Term {
                coeff: 1,
                factor: vec![[1, 1]; p.n],
            };
            fresh.factor[var] = [c0, c1];
            terms.push(fresh);
        }
        // Drop any identically zero term (`[0, 0]` on `var`).
        terms.retain(|t| t.coeff != 0 && (t.factor[var][0] != 0 || t.factor[var][1] != 0));
    }

    for term in &mut terms {
        term.coeff *= out_d;
    }
    if out_c != 0 {
        terms.push(Width2Rank1Term {
            coeff: out_c,
            factor: vec![[1, 1]; p.n],
        });
    }
    Ok(terms)
}

/// Exact `O(N^2 w)` permuted `2`-Forrelation solver for ANY width-2 ROBP `p` against ANY
/// width-`w` ROBP `q` in ANY variable order (matching Lean's `width2_vs_permuted_robp_exact_eval`).
pub fn width2_vs_permuted_robp_exact_sum(p: &Robp, q: &Robp) -> Result<i128, String> {
    p.validate()?;
    q.validate()?;
    if p.n != q.n {
        return Err(format!("dimension mismatch: {} vs {}", p.n, q.n));
    }
    let terms = width2_robp_rank1_terms(p)?;
    let mut total = 0i128;
    let mut cur = vec![0i128; q.width];
    let mut nxt = vec![0i128; q.width];
    for term in &terms {
        cur.fill(0);
        cur[q.start] = 1;
        for layer in 0..q.n {
            let var = q.order[layer];
            let a0 = term.factor[var][0];
            let a1 = term.factor[var][1];
            // Weight on `y_var = 0`: `a0 + a1`; weight on `y_var = 1`: `a0 - a1`.
            let w0 = a0 + a1;
            let w1 = a0 - a1;
            nxt.fill(0);
            for s in 0..q.width {
                let val = cur[s];
                if val == 0 {
                    continue;
                }
                let [t0, t1] = q.trans[layer][s];
                nxt[t0] += val * w0;
                nxt[t1] += val * w1;
            }
            std::mem::swap(&mut cur, &mut nxt);
        }
        let mut inner = 0i128;
        for s in 0..q.width {
            inner += cur[s] * bsign(q.accept[s]);
        }
        total += term.coeff * inner;
    }
    Ok(total)
}

/// Normalized `f64` version of `width2_vs_permuted_robp_exact_sum` scaling by `2^{-3/2}` per wire
/// (no `i128` overflow even for `N = 200+`).
pub fn width2_vs_permuted_robp_amplitude_f64(p: &Robp, q: &Robp) -> Result<f64, String> {
    p.validate()?;
    q.validate()?;
    if p.n != q.n {
        return Err(format!("dimension mismatch: {} vs {}", p.n, q.n));
    }
    let terms = width2_robp_rank1_terms(p)?;
    let scale = 2.0_f64.powf(-1.5);
    let mut total = 0.0f64;
    let mut cur = vec![0.0f64; q.width];
    let mut nxt = vec![0.0f64; q.width];
    for term in &terms {
        cur.fill(0.0);
        cur[q.start] = 1.0;
        for layer in 0..q.n {
            let var = q.order[layer];
            let a0 = term.factor[var][0] as f64;
            let a1 = term.factor[var][1] as f64;
            let w0 = (a0 + a1) * scale;
            let w1 = (a0 - a1) * scale;
            nxt.fill(0.0);
            for s in 0..q.width {
                let val = cur[s];
                if val == 0.0 {
                    continue;
                }
                let [t0, t1] = q.trans[layer][s];
                nxt[t0] += val * w0;
                nxt[t1] += val * w1;
            }
            std::mem::swap(&mut cur, &mut nxt);
        }
        let mut inner = 0.0f64;
        for s in 0..q.width {
            inner += cur[s] * (bsign(q.accept[s]) as f64);
        }
        total += (term.coeff as f64) * inner;
    }
    Ok(total)
}

/// Heavy Fourier coefficient `(alpha_bits_in_canonical_var_order, hat_f_alpha)` found by exact
/// Kushilevitz-Mansour / Goldreich-Levin tree pruning on an ROBP.
#[derive(Clone, Debug)]
pub struct HeavyFourierCoeff {
    /// Character mask in canonical variable order (`alpha[v]` is the bit for variable `v`).
    pub alpha: Vec<bool>,
    /// Exact normalized Fourier coefficient `hat{f}(alpha) = E_x[(-1)^{f(x) ^ (alpha . x)}]`.
    pub coeff: f64,
}

/// Exact deterministic Goldreich-Levin / Kushilevitz-Mansour heavy-Fourier extractor for ANY ROBP:
/// computes suffix Gram matrices `G^(k)_{s,s'} = E_{x_{>=k}}[(-1)^{f_s(x) ^ f_{s'}(x)}]` in
/// `O(n w^2)` and prunes every prefix bucket whose exact Parseval energy
/// `sum_beta hat{f}(alpha || beta)^2 = u(alpha)^T G^(k) u(alpha)` falls below `tau^2`.
///
/// For width-2 ROBPs, Bogdanov-Dvir-Verbin-Yehudayoff (2013) and Steinke-Vadhan-Wan (2014)
/// (mechanized as `width2_robp_fourier_l1_le` with explicit constant `n + 1`) guarantee at most
/// `(n + 1) / tau` surviving buckets at every level!
pub fn robp_km_heavy_fourier(p: &Robp, tau: f64) -> Result<(Vec<HeavyFourierCoeff>, usize), String> {
    p.validate()?;
    if !(tau > 0.0 && tau <= 1.0) {
        return Err(format!("tau must lie in (0, 1], got {}", tau));
    }
    let w = p.width;
    let n = p.n;
    // Suffix Gram matrices G[k][s * w + s'] for k = 0..=n.
    let mut gram = vec![vec![0.0f64; w * w]; n + 1];
    for s in 0..w {
        for sp in 0..w {
            gram[n][s * w + sp] = bsign(p.accept[s] ^ p.accept[sp]) as f64;
        }
    }
    for k in (0..n).rev() {
        for s in 0..w {
            let [t0, t1] = p.trans[k][s];
            for sp in 0..w {
                let [u0, u1] = p.trans[k][sp];
                gram[k][s * w + sp] = 0.5 * (gram[k + 1][t0 * w + u0] + gram[k + 1][t1 * w + u1]);
            }
        }
    }

    let bucket_energy = |k: usize, u: &[f64]| -> f64 {
        let g = &gram[k];
        let mut e = 0.0f64;
        for s in 0..w {
            let us = u[s];
            if us == 0.0 {
                continue;
            }
            for sp in 0..w {
                e += us * g[s * w + sp] * u[sp];
            }
        }
        e
    };

    let thresh_sq = (tau * tau) * (1.0 - 1e-12);
    let mut init_u = vec![0.0f64; w];
    init_u[p.start] = 1.0;

    let mut frontier: Vec<(Vec<bool>, Vec<f64>)> = Vec::new();
    if bucket_energy(0, &init_u) >= thresh_sq {
        frontier.push((Vec::with_capacity(n), init_u));
    }
    let mut max_frontier = frontier.len();

    for k in 0..n {
        let mut next_frontier = Vec::new();
        for (pref, u) in frontier {
            for bit in [false, true] {
                let mut u_next = vec![0.0f64; w];
                let s1 = if bit { -0.5 } else { 0.5 };
                for s in 0..w {
                    let us = u[s];
                    if us == 0.0 {
                        continue;
                    }
                    let [t0, t1] = p.trans[k][s];
                    u_next[t0] += 0.5 * us;
                    u_next[t1] += s1 * us;
                }
                if bucket_energy(k + 1, &u_next) >= thresh_sq {
                    let mut next_pref = pref.clone();
                    next_pref.push(bit);
                    next_frontier.push((next_pref, u_next));
                }
            }
        }
        if next_frontier.len() > max_frontier {
            max_frontier = next_frontier.len();
        }
        frontier = next_frontier;
    }

    let mut heavy = Vec::new();
    for (ord_alpha, u) in frontier {
        let mut coeff = 0.0f64;
        for s in 0..w {
            coeff += u[s] * (bsign(p.accept[s]) as f64);
        }
        if coeff.abs() >= tau * (1.0 - 1e-12) {
            let mut canon_alpha = vec![false; n];
            for (layer, &b) in ord_alpha.iter().enumerate() {
                canon_alpha[p.order[layer]] = b;
            }
            heavy.push(HeavyFourierCoeff {
                alpha: canon_alpha,
                coeff,
            });
        }
    }
    Ok((heavy, max_frontier))
}

/// Kushilevitz-Mansour heavy-Fourier `2`-Forrelation approximator:
/// `Phi_KM(p, q) = 2^{-n/2} * sum_{alpha in H_tau} hat{p}(alpha) * (-1)^{q(alpha)}`,
/// together with the exact certified Parseval tail error bound
/// `sqrt(max(0, 1 - sum_{alpha in H_tau} hat{p}(alpha)^2))` (matching Lean's
/// `forrelation_heavy_fourier_parseval_approx`).
pub fn robp_km_forrelation_approx(
    p: &Robp,
    q: &Robp,
    tau: f64,
) -> Result<(f64, f64, usize, usize), String> {
    p.validate()?;
    q.validate()?;
    if p.n != q.n {
        return Err(format!("dimension mismatch: {} vs {}", p.n, q.n));
    }
    let (heavy, max_frontier) = robp_km_heavy_fourier(p, tau)?;
    let scale = 2.0_f64.powf(-0.5 * (p.n as f64));
    let mut phi_est = 0.0f64;
    let mut captured_l2 = 0.0f64;
    for h in &heavy {
        phi_est += h.coeff * (bsign(q.eval_slice(&h.alpha)) as f64);
        captured_l2 += h.coeff * h.coeff;
    }
    phi_est *= scale;
    let parseval_err_bound = (1.0 - captured_l2).max(0.0).sqrt();
    Ok((phi_est, parseval_err_bound, heavy.len(), max_frontier))
}

// ============================================================================
// PART 2: EXACT WIDTH-4 RING-COPY CUBIC COMPILER (GapP / Scaled-PromiseBQP)
// ============================================================================

/// Monomial of degree 1, 2, or 3 over `v` Boolean variables.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Mono3 {
    Lin(usize),
    Quad(usize, usize),
    Cub(usize, usize, usize),
}

impl Mono3 {
    pub fn vars(self) -> Vec<usize> {
        match self {
            Mono3::Lin(a) => vec![a],
            Mono3::Quad(a, b) => vec![a, b],
            Mono3::Cub(a, b, c) => vec![a, b, c],
        }
    }

    pub fn eval_u64(self, z: u64) -> bool {
        match self {
            Mono3::Lin(a) => ((z >> a) & 1) == 1,
            Mono3::Quad(a, b) => (((z >> a) & 1) & ((z >> b) & 1)) == 1,
            Mono3::Cub(a, b, c) => ((((z >> a) & 1) & ((z >> b) & 1)) & ((z >> c) & 1)) == 1,
        }
    }
}

/// Cubic polynomial over `F_2[z_0, ..., z_{v-1}]` represented as `Mono3` terms.
#[derive(Clone, Debug)]
pub struct Mono3CubicPoly {
    pub num_vars: usize,
    pub monos: Vec<Mono3>,
}

pub type CubicPoly = Mono3CubicPoly;

impl Mono3CubicPoly {
    pub fn eval_u64(&self, z: u64) -> bool {
        let mut acc = false;
        for &m in &self.monos {
            acc ^= m.eval_u64(z);
        }
        acc
    }

    /// Exact integer exponential sum `sum_{z in {0,1}^v} (-1)^{P(z)}`.
    pub fn exp_sum(&self) -> i128 {
        assert!(self.num_vars <= 24);
        let mut s = 0i128;
        for z in 0..(1u64 << self.num_vars) {
            s += bsign(self.eval_u64(z));
        }
        s
    }
}

/// Build the canonical width-4 bent-matching ROBP `b_m(y) = XOR_{j=0}^{m-1} (y_{2j} & y_{2j+1})`
/// on `2m` wires in identity order (matching Lean's `bentMatchingROBP`).
pub fn build_bent_matching_robp(m: usize) -> Robp {
    let n = 2 * m;
    // State encoding: `state4(par, acc) = 2 * par + acc` in 0..4.
    let state4 = |p: usize, a: usize| -> usize { 2 * p + a };
    let mut trans = Vec::with_capacity(n);
    for _ in 0..m {
        // Layer 2j: record `y_{2j}` in `acc`.
        let mut t_even = vec![[0usize; 2]; 4];
        // Layer 2j+1: `par ^= (acc & y_{2j+1})`, reset `acc = 0`.
        let mut t_odd = vec![[0usize; 2]; 4];
        for p in 0..2 {
            for a in 0..2 {
                let s = state4(p, a);
                t_even[s] = [state4(p, 0), state4(p, 1)];
                t_odd[s] = [state4(p, 0), state4(p ^ a, 0)];
            }
        }
        trans.push(t_even);
        trans.push(t_odd);
    }
    Robp {
        n,
        width: 4,
        order: (0..n).collect(),
        start: 0,
        trans,
        accept: vec![false, false, true, true],
    }
}

/// Compiled width-4 Ring-Copy `2`-Forrelation instance for a cubic polynomial `P`.
#[derive(Clone, Debug)]
pub struct RingCopyInstance {
    pub num_vars: usize,
    pub d_tot: usize,
    pub n_wires: usize,
    /// Width-4 ROBP `f_row` in natural order `0..N`.
    pub f_row: Robp,
    /// Width-4 ROBP `g_col = b_{2D} o pi` in permuted order `perm`.
    pub g_col: Robp,
    /// Explicit wire permutation `perm[k] = pi(k)` (`g_col.order == perm`).
    pub perm: Vec<usize>,
    /// Cyclic next-occurrence map `next_same_var[e]` on the `D` literal occurrences.
    pub next_same_var: Vec<usize>,
}

/// Compile ANY `CubicPoly` on `v` variables into an exact width-4 Ring-Copy `2`-Forrelation
/// pair `(f_row, g_col = b o pi)` on `N = 4 * D_tot` wires satisfying
/// `S(f_row, g_col) = 2^N * sum_{z in {0,1}^v} (-1)^{P(z)}` (matching Lean's
/// `ringCopy_2forr_eq_pow2_mul_cubicSum` and `cubicHypergraph_to_width4_ringCopy_2forr`).
pub fn compile_cubic_to_ring_copy(poly: &CubicPoly) -> Result<RingCopyInstance, String> {
    let mut monos = poly.monos.clone();
    // Ensure every variable `0..num_vars` occurs at least once (pad unused vars with two canceling `Lin(i)`).
    let mut occurs = vec![false; poly.num_vars];
    for &m in &monos {
        for v in m.vars() {
            if v >= poly.num_vars {
                return Err(format!("variable {} >= num_vars {}", v, poly.num_vars));
            }
            occurs[v] = true;
        }
    }
    for (v, &seen) in occurs.iter().enumerate() {
        if !seen {
            monos.push(Mono3::Lin(v));
            monos.push(Mono3::Lin(v));
        }
    }

    let mut occ_var: Vec<usize> = Vec::new();
    for &m in &monos {
        occ_var.extend(m.vars());
    }
    let d_tot = occ_var.len();
    let n_wires = 4 * d_tot;

    // Build cyclic fiber permutation `next_same_var[e]` matching Lean's `nextSameVar`.
    let mut by_var: BTreeMap<usize, Vec<usize>> = BTreeMap::new();
    for (e, &v) in occ_var.iter().enumerate() {
        by_var.entry(v).or_default().push(e);
    }
    let mut next_same_var = vec![0usize; d_tot];
    for occs in by_var.values() {
        for idx in 0..occs.len() {
            next_same_var[occs[idx]] = occs[(idx + 1) % occs.len()];
        }
    }

    // Build width-4 ROBP `f_row` in natural order `0..N`:
    //   wires `0..D`: disjoint monomial leaf blocks (width 4),
    //   wires `D + 3e, D + 3e + 1, D + 3e + 2`: 3-wire hub block `u_e & (t_e ^ s_e)` (width 4).
    let state4 = |p: usize, a: usize| -> usize { 2 * p + a };
    let mut trans: Vec<Vec<[usize; 2]>> = Vec::with_capacity(n_wires);
    for &m in &monos {
        match m {
            Mono3::Lin(_) => {
                let mut t0 = vec![[0usize; 2]; 4];
                for p in 0..2 {
                    for a in 0..2 {
                        t0[state4(p, a)] = [state4(p, 0), state4(p ^ 1, 0)];
                    }
                }
                trans.push(t0);
            }
            Mono3::Quad(_, _) => {
                let mut t0 = vec![[0usize; 2]; 4];
                let mut t1 = vec![[0usize; 2]; 4];
                for p in 0..2 {
                    for a in 0..2 {
                        t0[state4(p, a)] = [state4(p, 0), state4(p, 1)];
                        t1[state4(p, a)] = [state4(p, 0), state4(p ^ a, 0)];
                    }
                }
                trans.push(t0);
                trans.push(t1);
            }
            Mono3::Cub(_, _, _) => {
                let mut t0 = vec![[0usize; 2]; 4];
                let mut t1 = vec![[0usize; 2]; 4];
                let mut t2 = vec![[0usize; 2]; 4];
                for p in 0..2 {
                    for a in 0..2 {
                        t0[state4(p, a)] = [state4(p, 0), state4(p, 1)];
                        t1[state4(p, a)] = [state4(p, 0), state4(p, a)];
                        t2[state4(p, a)] = [state4(p, 0), state4(p ^ a, 0)];
                    }
                }
                trans.push(t0);
                trans.push(t1);
                trans.push(t2);
            }
        }
    }
    for _ in 0..d_tot {
        // Hub block on `(u, t, s)`: `p ^= u & (t ^ s)`, then reset `acc = 0`.
        let mut tu = vec![[0usize; 2]; 4];
        let mut tt = vec![[0usize; 2]; 4];
        let mut ts = vec![[0usize; 2]; 4];
        for p in 0..2 {
            for a in 0..2 {
                tu[state4(p, a)] = [state4(p, 0), state4(p, 1)];
                tt[state4(p, a)] = [state4(p, a), state4(p ^ a, a)];
                ts[state4(p, a)] = [state4(p, 0), state4(p ^ a, 0)];
            }
        }
        trans.push(tu);
        trans.push(tt);
        trans.push(ts);
    }
    let f_row = Robp {
        n: n_wires,
        width: 4,
        order: (0..n_wires).collect(),
        start: 0,
        trans,
        accept: vec![false, false, true, true],
    };
    f_row.validate()?;

    // Build wire permutation `perm` matching Lean's `ringCopyPerm`:
    //   pair `2e`   = `(t_e, u_{next(e)})` = `(D + 3e + 1, D + 3 * next(e))`,
    //   pair `2e+1` = `(s_e, w_e)`         = `(D + 3e + 2, e)`.
    let mut perm = Vec::with_capacity(n_wires);
    for e in 0..d_tot {
        perm.push(d_tot + 3 * e + 1);
        perm.push(d_tot + 3 * next_same_var[e]);
        perm.push(d_tot + 3 * e + 2);
        perm.push(e);
    }
    let g_col = build_bent_matching_robp(2 * d_tot).with_order(perm.clone())?;

    Ok(RingCopyInstance {
        num_vars: poly.num_vars,
        d_tot,
        n_wires,
        f_row,
        g_col,
        perm,
        next_same_var,
    })
}

// ============================================================================
// PART 3: FGHZ-STYLE LIGHTCONE-QUANTIZATION COLLAPSE + SIGN RECOVERY
// ============================================================================

/// Bounded-degree Boolean hypergraph polynomial `P(x) = const_bit ^ XOR_{e in edges} prod_{i in e} x_i`.
#[derive(Clone, Debug)]
pub struct HypergraphPoly {
    pub n: usize,
    pub const_bit: bool,
    pub edges: Vec<Vec<usize>>,
}

impl HypergraphPoly {
    pub fn new(n: usize, const_bit: bool, edges: Vec<Vec<usize>>) -> Result<Self, String> {
        for e in &edges {
            for &v in e {
                if v >= n {
                    return Err(format!("hyperedge vertex {} >= n {}", v, n));
                }
            }
        }
        Ok(Self {
            n,
            const_bit,
            edges,
        })
    }

    /// Evaluate on a Boolean slice of length `n`.
    pub fn eval_slice(&self, x: &[bool]) -> bool {
        assert_eq!(x.len(), self.n);
        let mut acc = self.const_bit;
        for e in &self.edges {
            if e.iter().all(|&v| x[v]) {
                acc = !acc;
            }
        }
        acc
    }

    /// Evaluate on a `u64` bitmask (for `n <= 64`).
    pub fn eval_u64(&self, x: u64) -> bool {
        let mut acc = self.const_bit;
        for e in &self.edges {
            if e.iter().all(|&v| ((x >> v) & 1) == 1) {
                acc = !acc;
            }
        }
        acc
    }

    /// Restrict hypergraph to a sorted subset of vertices `verts`, keeping only edges included by
    /// `keep_edge` (remapping global vertex IDs into `0..verts.len()`).
    fn restrict_subset(
        &self,
        verts: &[usize],
        keep_edge: impl Fn(&[usize]) -> bool,
    ) -> Vec<Vec<usize>> {
        let mut idx_map: HashMap<usize, usize> = HashMap::with_capacity(verts.len());
        for (local, &global) in verts.iter().enumerate() {
            idx_map.insert(global, local);
        }
        let mut out = Vec::new();
        for e in &self.edges {
            if keep_edge(e) {
                let mut local_e = Vec::with_capacity(e.len());
                for &v in e {
                    if let Some(&loc) = idx_map.get(&v) {
                        local_e.push(loc);
                    }
                }
                out.push(local_e);
            }
        }
        out
    }

    /// Connected components of the hypergraph (each component sorted).
    pub fn connected_components(&self) -> Vec<Vec<usize>> {
        let mut parent: Vec<usize> = (0..self.n).collect();
        fn find(p: &mut [usize], mut x: usize) -> usize {
            while p[x] != x {
                p[x] = p[p[x]];
                x = p[x];
            }
            x
        }
        fn unite(p: &mut [usize], a: usize, b: usize) {
            let ra = find(p, a);
            let rb = find(p, b);
            if ra != rb {
                p[rb] = ra;
            }
        }
        for e in &self.edges {
            if e.len() >= 2 {
                let first = e[0];
                for &v in &e[1..] {
                    unite(&mut parent, first, v);
                }
            }
        }
        let mut comps: BTreeMap<usize, Vec<usize>> = BTreeMap::new();
        for v in 0..self.n {
            let r = find(&mut parent, v);
            comps.entry(r).or_default().push(v);
        }
        comps.into_values().collect()
    }
}

/// Output of the FGHZ-style backward-lightcone quantization solver (`lightcone_solve_2forr`).
#[derive(Clone, Debug)]
pub enum LightconeVerdict {
    /// Early rigorous rejection: a greedy set `indep_set` of imperfect qubits with pairwise
    /// disjoint backward lightcones satisfies `prod_{i in indep_set} p_i(0) < eps^2`,
    /// certifying `|Phi(f, g)| <= upper_bound_abs_phi < eps` without global simulation.
    EarlyReject {
        upper_bound_abs_phi: f64,
        imperfect_qubits: Vec<usize>,
        indep_set: Vec<usize>,
        max_single_lightcone: usize,
    },
    /// Exact collapse: every qubit outside `imperfect_qubits` has unit marginal `p_i(0) = 1`,
    /// so `|psi> = |0^{S_bar}> (x) |phi>_{S_imp}` and `|Phi(f, g)| = exact_abs_phi` is computed
    /// strictly inside `L(S_imp)`. When `g`'s connected components are tractable, `exact_signed_phi`
    /// recovers the exact global sign via `forr_sign_recovery_identity`!
    ExactCollapse {
        exact_abs_phi: f64,
        exact_signed_phi: Option<f64>,
        imperfect_qubits: Vec<usize>,
        joint_lightcone_size: usize,
        max_single_lightcone: usize,
    },
}

/// Compute the exact backward lightcone `(A(S), L(S))` of a subset `S` through `H D_f H D_g H`:
/// - `A(S) = S union U{ e in f : e cap S != empty }`,
/// - `L(S) = A(S) union U{ e in g : e cap A(S) != empty }`.
pub fn backward_lightcone(
    f: &HypergraphPoly,
    g: &HypergraphPoly,
    s_set: &[usize],
) -> (Vec<usize>, Vec<usize>) {
    let mut in_s = vec![false; f.n];
    for &v in s_set {
        in_s[v] = true;
    }
    let mut in_a = in_s.clone();
    for e in &f.edges {
        if e.iter().any(|&v| in_s[v]) {
            for &v in e {
                in_a[v] = true;
            }
        }
    }
    let mut in_l = in_a.clone();
    for e in &g.edges {
        if e.iter().any(|&v| in_a[v]) {
            for &v in e {
                in_l[v] = true;
            }
        }
    }
    let a_verts: Vec<usize> = (0..f.n).filter(|&v| in_a[v]).collect();
    let l_verts: Vec<usize> = (0..f.n).filter(|&v| in_l[v]).collect();
    (a_verts, l_verts)
}

#[inline]
fn eval_edge_list_u64(edges: &[Vec<usize>], x: u64) -> bool {
    let mut acc = false;
    for e in edges {
        if e.iter().all(|&v| ((x >> v) & 1) == 1) {
            acc = !acc;
        }
    }
    acc
}

/// Evaluate exact `g`'s Walsh transform `W(g, x)` on a query vector `x` (plus choose free bits
/// outside `fixed_vars` inside each connected component of `g` to guarantee `W(g, x) != 0`
/// whenever possible). Returns `Some((full_x, sign_of_W_g_x))` if every component has size
/// `<= max_comp_size` and admits a nonzero Walsh entry matching `fixed_vals`.
fn find_nonzero_component_walsh_query(
    g: &HypergraphPoly,
    fixed_vars: &[usize],
    fixed_vals: &[bool],
    max_comp_size: usize,
) -> Option<(Vec<bool>, i8)> {
    let mut fixed_map: HashMap<usize, bool> = HashMap::with_capacity(fixed_vars.len());
    for (&v, &val) in fixed_vars.iter().zip(fixed_vals.iter()) {
        fixed_map.insert(v, val);
    }
    let comps = g.connected_components();
    let mut full_x = vec![false; g.n];
    let mut total_sign: i8 = if g.const_bit { -1 } else { 1 };

    for comp in comps {
        let k = comp.len();
        if k > max_comp_size {
            return None;
        }
        let mut in_comp = vec![false; g.n];
        for &v in &comp {
            in_comp[v] = true;
        }
        let local_edges = g.restrict_subset(&comp, |e| !e.is_empty() && e.iter().all(|&v| in_comp[v]));
        let size = 1usize << k;
        let mut w = vec![0i128; size];
        for y in 0..size {
            w[y] = bsign(eval_edge_list_u64(&local_edges, y as u64));
        }
        fwht(&mut w);

        // Build constraint mask on local coordinates that belong to `fixed_vars`.
        let mut fix_mask = 0usize;
        let mut fix_pattern = 0usize;
        for (loc, &v) in comp.iter().enumerate() {
            if let Some(&val) = fixed_map.get(&v) {
                fix_mask |= 1usize << loc;
                if val {
                    fix_pattern |= 1usize << loc;
                }
            }
        }

        // Find any local query `x_loc` matching `(fix_mask, fix_pattern)` with `w[x_loc] != 0`.
        let mut best_x = None;
        let mut best_abs = 0u128;
        let mut best_val = 0i128;
        for x_loc in 0..size {
            if (x_loc & fix_mask) == fix_pattern {
                let a = w[x_loc].unsigned_abs();
                if a > best_abs {
                    best_abs = a;
                    best_val = w[x_loc];
                    best_x = Some(x_loc);
                }
            }
        }
        let x_loc = best_x?;
        for (loc, &v) in comp.iter().enumerate() {
            full_x[v] = ((x_loc >> loc) & 1) == 1;
        }
        if best_val < 0 {
            total_sign = -total_sign;
        }
    }
    Some((full_x, total_sign))
}

/// FGHZ-style backward-lightcone quantization solver + exact sign recovery for bounded-degree
/// hypergraph `2`-Forrelation (`quant-ph/0312209`, *Theory of Computing* 2005; adapted to
/// white-box `2`-Forrelation with Lean-certified theorems `forr_lightcone_marginal_quantization_gap`,
/// `unit_marginals_factor_pure_state`, and `forr_sign_recovery_identity`).
///
/// - `eps`: target threshold (triggers `EarlyReject` whenever a lightcone-disjoint independent
///   set proves `|Phi(f, g)| < eps`).
/// - `max_lightcone`: safety cap on local lightcone simulation size (`<= 22`).
pub fn lightcone_solve_2forr(
    f: &HypergraphPoly,
    g: &HypergraphPoly,
    eps: f64,
    max_lightcone: usize,
) -> Result<LightconeVerdict, String> {
    if f.n != g.n {
        return Err(format!("dimension mismatch: {} vs {}", f.n, g.n));
    }
    let n = f.n;
    if !(eps > 0.0 && eps <= 1.0) {
        return Err(format!("eps must lie in (0, 1], got {}", eps));
    }
    let cap = max_lightcone.min(22);

    // Step 1 & 2: Compute exact single-qubit backward lightcone and exact dyadic marginal `p_i(0)`.
    let mut single_lightcones: Vec<Vec<usize>> = Vec::with_capacity(n);
    let mut marginals_f64: Vec<f64> = Vec::with_capacity(n);
    let mut imperfect_qubits: Vec<usize> = Vec::new();
    let mut max_single_lc = 0usize;

    for i in 0..n {
        let (a_verts, l_verts) = backward_lightcone(f, g, &[i]);
        let l_sz = l_verts.len();
        if l_sz > max_single_lc {
            max_single_lc = l_sz;
        }
        if l_sz > cap {
            return Err(format!(
                "single-qubit lightcone size {} for qubit {} exceeds cap {}",
                l_sz, i, cap
            ));
        }
        let mut in_a = vec![false; n];
        for &v in &a_verts {
            in_a[v] = true;
        }
        let f_loc = f.restrict_subset(&l_verts, |e| e.contains(&i));
        let g_loc = g.restrict_subset(&l_verts, |e| e.iter().any(|&v| in_a[v]));
        let psi_loc = exact_2forr_statevector_unnorm(
            l_sz,
            |x| eval_edge_list_u64(&f_loc, x),
            |y| eval_edge_list_u64(&g_loc, y),
        );
        let loc_i = l_verts.binary_search(&i).unwrap();
        let bit_i = 1usize << loc_i;
        let mut m0 = 0u128;
        for (z, &amp) in psi_loc.iter().enumerate() {
            if (z & bit_i) == 0 {
                let a = amp.unsigned_abs();
                m0 += a * a;
            }
        }
        let full_denom_u128 = 1u128 << (3 * l_sz);
        let p0 = (m0 as f64) / (full_denom_u128 as f64);
        if m0 < full_denom_u128 {
            imperfect_qubits.push(i);
        }
        marginals_f64.push(p0);
        single_lightcones.push(l_verts);
    }

    // Step 3: Greedy lightcone-disjoint independent set on `imperfect_qubits`, sorted by smallest
    // `p_i(0)` (largest defect `1 - p_i(0)`).
    let mut order_imp = imperfect_qubits.clone();
    order_imp.sort_by(|&a, &b| marginals_f64[a].total_cmp(&marginals_f64[b]));
    let mut used = vec![false; n];
    let mut indep_set = Vec::new();
    let mut prod_p0 = 1.0f64;
    for &q in &order_imp {
        if single_lightcones[q].iter().all(|&v| !used[v]) {
            for &v in &single_lightcones[q] {
                used[v] = true;
            }
            indep_set.push(q);
            prod_p0 *= marginals_f64[q];
        }
    }
    if prod_p0 < eps * eps {
        return Ok(LightconeVerdict::EarlyReject {
            upper_bound_abs_phi: prod_p0.sqrt(),
            imperfect_qubits,
            indep_set,
            max_single_lightcone: max_single_lc,
        });
    }

    // Step 4: Exact joint collapse on `S_imp` inside `L(S_imp)`!
    if imperfect_qubits.is_empty() {
        // Every qubit has marginal 1 -> `|Phi(f, g)| == 1.0` exactly!
        let signed = find_nonzero_component_walsh_query(g, &[], &[], cap).map(|(x, wg_sign)| {
            let fx_sign = if f.eval_slice(&x) { -1.0 } else { 1.0 };
            fx_sign * (wg_sign as f64)
        });
        return Ok(LightconeVerdict::ExactCollapse {
            exact_abs_phi: 1.0,
            exact_signed_phi: signed,
            imperfect_qubits,
            joint_lightcone_size: 0,
            max_single_lightcone: max_single_lc,
        });
    }

    let (a_joint, l_joint) = backward_lightcone(f, g, &imperfect_qubits);
    let lj_sz = l_joint.len();
    if lj_sz > cap {
        return Err(format!(
            "joint lightcone size {} for |S_imp| = {} exceeds cap {}",
            lj_sz,
            imperfect_qubits.len(),
            cap
        ));
    }
    let mut in_s = vec![false; n];
    for &v in &imperfect_qubits {
        in_s[v] = true;
    }
    let mut in_a = vec![false; n];
    for &v in &a_joint {
        in_a[v] = true;
    }
    let f_loc = f.restrict_subset(&l_joint, |e| e.iter().any(|&v| in_s[v]));
    let g_loc = g.restrict_subset(&l_joint, |e| e.iter().any(|&v| in_a[v]));
    let psi_loc = exact_2forr_statevector_unnorm(
        lj_sz,
        |x| eval_edge_list_u64(&f_loc, x),
        |y| eval_edge_list_u64(&g_loc, y),
    );

    // Map `imperfect_qubits` to local bit positions inside `l_joint`.
    let s_loc_bits: Vec<usize> = imperfect_qubits
        .iter()
        .map(|&v| l_joint.binary_search(&v).unwrap())
        .collect();
    let other_loc_bits: Vec<usize> = (0..lj_sz).filter(|b| !s_loc_bits.contains(b)).collect();
    let s_len = s_loc_bits.len();
    let o_len = other_loc_bits.len();

    // Compute exact `Phi^2 = subsetMarginalZero(psi_loc, S)` = sum_{z_S = 0} psi_loc(z)^2 / 2^{3|L|}.
    let mut s_mask_all = 0usize;
    for &b in &s_loc_bits {
        s_mask_all |= 1usize << b;
    }
    let mut m_zero = 0u128;
    for (z, &amp) in psi_loc.iter().enumerate() {
        if (z & s_mask_all) == 0 {
            let a = amp.unsigned_abs();
            m_zero += a * a;
        }
    }
    let exact_abs_phi = ((m_zero as f64) / 2.0_f64.powi((3 * lj_sz) as i32)).sqrt();

    // Step 5: Recover pure reduced state `tilde_phi[z_S]` up to global sign by picking the
    // highest-norm slice over `z_{L \ S}`, then fix exact sign via `forr_sign_recovery_identity`!
    let mut best_o = 0usize;
    let mut best_norm_sq = 0u128;
    let mut best_slice = vec![0i128; 1usize << s_len];
    let mut cur_slice = vec![0i128; 1usize << s_len];
    for o_idx in 0..(1usize << o_len) {
        let mut o_bits = 0usize;
        for (j, &b) in other_loc_bits.iter().enumerate() {
            if ((o_idx >> j) & 1) == 1 {
                o_bits |= 1usize << b;
            }
        }
        let mut norm_sq = 0u128;
        for s_idx in 0..(1usize << s_len) {
            let mut z = o_bits;
            for (j, &b) in s_loc_bits.iter().enumerate() {
                if ((s_idx >> j) & 1) == 1 {
                    z |= 1usize << b;
                }
            }
            let val = psi_loc[z];
            cur_slice[s_idx] = val;
            let a = val.unsigned_abs();
            norm_sq += a * a;
        }
        if norm_sq > best_norm_sq {
            best_norm_sq = norm_sq;
            best_o = o_idx;
            best_slice.copy_from_slice(&cur_slice);
        }
    }
    let _ = best_o;

    // Walsh transform of `best_slice`: `L[x_S] = sum_{z_S} best_slice[z_S] (-1)^{z_S . x_S}`.
    let mut exact_signed_phi = None;
    if best_norm_sq > 0 {
        let mut l_walsh = best_slice.clone();
        fwht(&mut l_walsh);
        // Sort `x_S` by descending `|L[x_S]|` and take the first query where `W(g, x) != 0`.
        let mut xs_order: Vec<usize> = (0..(1usize << s_len))
            .filter(|&xs| l_walsh[xs] != 0)
            .collect();
        xs_order.sort_by(|&a, &b| l_walsh[b].unsigned_abs().cmp(&l_walsh[a].unsigned_abs()));

        for xs in xs_order {
            let fixed_vals: Vec<bool> = (0..s_len).map(|j| ((xs >> j) & 1) == 1).collect();
            if let Some((full_x, wg_sign)) =
                find_nonzero_component_walsh_query(g, &imperfect_qubits, &fixed_vals, cap)
            {
                // By `forr_sign_recovery_identity`:
                //   `sigma * L[x_S]` has the same sign as `(-1)^{f(x)} * W(g, x)`.
                let fx_sign: i8 = if f.eval_slice(&full_x) { -1 } else { 1 };
                let l_sign: i8 = if l_walsh[xs] > 0 { 1 } else { -1 };
                let sigma: i8 = l_sign * fx_sign * wg_sign;
                let phi0_sign: i8 = if best_slice[0] > 0 {
                    1
                } else if best_slice[0] < 0 {
                    -1
                } else {
                    0
                };
                exact_signed_phi = Some(((sigma * phi0_sign) as f64) * exact_abs_phi);
                break;
            }
        }
    }

    Ok(LightconeVerdict::ExactCollapse {
        exact_abs_phi,
        exact_signed_phi,
        imperfect_qubits,
        joint_lightcone_size: lj_sz,
        max_single_lightcone: max_single_lc,
    })
}

// ============================================================================
// PART 3B: NON-LOCAL WIDTH-6 ESCAPE WITNESS (`b_m ^ AND_{2m}`)
// ============================================================================

/// Build the explicit minimal 6-state ROBP for `f_m(x) = bentMatching_m(x) ^ AND_{2m}(x)`
/// (matching Lean's `bentXorAllOnesROBP` and `nonlocal_width6_breaks_quantization_gap`):
/// - states `0..4`: `all_ones = false`, `(par, acc)` = `2 * par + acc`,
/// - states `4, 5`: `all_ones = true`, `par = state - 4` (with `acc` implicitly `1` mid-pair).
pub fn build_bent_xor_and_robp(m: usize) -> Robp {
    let n = 2 * m;
    let st_f = |p: usize, a: usize| -> usize { 2 * p + a };
    let st_t = |p: usize| -> usize { 4 + p };
    let mut trans = Vec::with_capacity(n);
    for _ in 0..m {
        let mut t_even = vec![[0usize; 2]; 6];
        let mut t_odd = vec![[0usize; 2]; 6];
        for p in 0..2 {
            for a in 0..2 {
                let s = st_f(p, a);
                t_even[s] = [st_f(p, 0), st_f(p, 1)];
                t_odd[s] = [st_f(p, 0), st_f(p ^ a, 0)];
            }
            let st = st_t(p);
            // At even wire with `all = true`: reading 0 drops to `(all=false, acc=0)`, reading 1 stays `all=true`.
            t_even[st] = [st_f(p, 0), st_t(p)];
            // At odd wire with `all = true` (meaning even wire was 1!):
            // reading 0 drops to `(all=false, par=p, acc=0)`, reading 1 flips `par` and keeps `all=true`.
            t_odd[st] = [st_f(p, 0), st_t(p ^ 1)];
        }
        trans.push(t_even);
        trans.push(t_odd);
    }
    // Accept = `par ^ all`:
    //   state 0 (all=0, p=0, a=0) -> false
    //   state 1 (all=0, p=0, a=1) -> false
    //   state 2 (all=0, p=1, a=0) -> true
    //   state 3 (all=0, p=1, a=1) -> true
    //   state 4 (all=1, p=0)      -> true
    //   state 5 (all=1, p=1)      -> false
    Robp {
        n,
        width: 6,
        order: (0..n).collect(),
        start: st_t(0),
        trans,
        accept: vec![false, false, true, true, true, false],
    }
}
