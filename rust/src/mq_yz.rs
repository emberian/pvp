//! Mask-free `GF(2^m)` Reed-Solomon Yamakawa-Zhandry framework (`C`, `C^perp` Berlekamp-Welch
//! decoder, public `P` verifier) and `u64`-packed Common-Isotropic-Subspace Quadratic Breaker.

use crate::dvr_snf::SplitMix64;

/// Binary extension field `GF(2^m)` for `2 <= m <= 16`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Gf2m {
    pub m: usize,
    pub poly: u32,
}

impl Gf2m {
    pub fn new(m: usize) -> Self {
        let poly = match m {
            2 => 0b111,                   // x^2 + x + 1
            3 => 0b1011,                  // x^3 + x + 1
            4 => 0b10011,                 // x^4 + x + 1
            5 => 0b100101,                // x^5 + x^2 + 1
            6 => 0b1000011,               // x^6 + x + 1
            7 => 0b10000011,              // x^7 + x + 1
            8 => 0b1_0001_1101,           // x^8 + x^4 + x^3 + x^2 + 1
            9 => 0b10_0001_0001,          // x^9 + x^4 + 1
            10 => 0b100_0000_1001,        // x^10 + x^3 + 1
            11 => 0b1000_0000_0101,       // x^11 + x^2 + 1
            12 => 0b1_0000_0101_0011,     // x^12 + x^6 + x^4 + x + 1
            13 => 0b10_0000_0001_1011,    // x^13 + x^4 + x^3 + x + 1
            14 => 0b100_0000_0010_1011,   // x^14 + x^5 + x^3 + x + 1
            15 => 0b1000_0000_0000_0011,  // x^15 + x + 1
            16 => 0b1_0001_0000_0000_1011, // x^16 + x^12 + x^3 + x + 1
            _ => panic!("Gf2m supports 2 <= m <= 16, got m = {m}"),
        };
        Self { m, poly }
    }

    #[inline]
    pub const fn mask(self) -> u32 {
        (1u32 << self.m) - 1
    }

    #[inline]
    pub const fn add(self, a: u32, b: u32) -> u32 {
        a ^ b
    }

    #[inline]
    pub fn mul(self, mut a: u32, mut b: u32) -> u32 {
        let mut res = 0u32;
        let top = 1u32 << self.m;
        while b != 0 {
            if (b & 1) != 0 {
                res ^= a;
            }
            b >>= 1;
            a <<= 1;
            if (a & top) != 0 {
                a ^= self.poly;
            }
        }
        res
    }

    #[inline]
    pub fn pow(self, mut base: u32, mut exp: u32) -> u32 {
        let mut res = 1u32;
        while exp > 0 {
            if (exp & 1) != 0 {
                res = self.mul(res, base);
            }
            exp >>= 1;
            if exp > 0 {
                base = self.mul(base, base);
            }
        }
        res
    }

    /// Multiplicative inverse `a^{2^m - 2}` (returns `0` when `a == 0`).
    #[inline]
    pub fn inv(self, a: u32) -> u32 {
        if a == 0 {
            0
        } else {
            self.pow(a, (1u32 << self.m) - 2)
        }
    }

    /// Absolute field trace `Tr_{GF(2^m)/GF(2)}(a) in {0, 1}`.
    #[inline]
    pub fn trace(self, a: u32) -> u8 {
        let mut acc = 0u32;
        let mut cur = a;
        for _ in 0..self.m {
            acc ^= cur;
            cur = self.mul(cur, cur);
        }
        (acc & 1) as u8
    }
}

// ============================================================================
// Reed-Solomon [n, k] Code C and Dual GRS Code C^perp over GF(2^m)
// ============================================================================

#[derive(Clone, Debug)]
pub struct ReedSolomonGf2m {
    pub gf: Gf2m,
    pub n: usize,
    pub k: usize,
    pub eval_pts: Vec<u32>,
    /// Dual GRS nonzero column multipliers `v_i = prod_{j != i} (alpha_i ^ alpha_j)^{-1}`.
    pub dual_mults: Vec<u32>,
    /// Generator matrix `G` of `C` (`k x n`, `G[j, i] = alpha_i^j`).
    pub gen_mat: Vec<Vec<u32>>,
    /// Parity-check matrix `H` of `C` (`(n - k) x n`, `H[r, i] = v_i * alpha_i^r`), generating `C^perp`.
    pub parity_mat: Vec<Vec<u32>>,
    /// Precomputed `n` Boolean `m x (k * m)` generator matrices `bit_maps[i][bit_out]` (`u64` bitmasks over `N = k*m`).
    pub bit_maps: Vec<Vec<Vec<u64>>>,
}

impl ReedSolomonGf2m {
    pub fn new(m: usize, n: usize, k: usize) -> Self {
        assert!(k > 0 && k < n);
        // Full-field generalized evaluation Reed-Solomon allows length up to `n <= 2^m`
        // (`1usize << m`), unlike cyclic punctured Reed-Solomon (`n <= 2^m - 1`), because
        // `eval_pts = 0..n` evaluates message polynomials across all `n` distinct elements of
        // `GF(2^m)` including the additive identity `0` (`0^0 = 1`, `0^j = 0` for `j >= 1`, and
        // every GRS column multiplier `v_i = prod_{j != i} (alpha_i ^ alpha_j)^{-1}` is nonzero).
        assert!(n <= (1usize << m), "RS length n={n} exceeds |GF(2^{m})|");
        let gf = Gf2m::new(m);
        // Distinct evaluation points 0, 1, ..., n - 1 in GF(2^m)
        let eval_pts: Vec<u32> = (0..n).map(|i| i as u32).collect();
        let mut dual_mults = vec![0u32; n];
        for i in 0..n {
            let mut prod = 1u32;
            for j in 0..n {
                if i != j {
                    prod = gf.mul(prod, eval_pts[i] ^ eval_pts[j]);
                }
            }
            dual_mults[i] = gf.inv(prod);
            assert_ne!(dual_mults[i], 0);
        }

        let mut gen_mat = vec![vec![0u32; n]; k];
        for (i, &alpha) in eval_pts.iter().enumerate() {
            let mut p = 1u32;
            for row in gen_mat.iter_mut() {
                row[i] = p;
                p = gf.mul(p, alpha);
            }
        }

        let k_dual = n - k;
        let mut parity_mat = vec![vec![0u32; n]; k_dual];
        for i in 0..n {
            let mut p = dual_mults[i];
            for row in parity_mat.iter_mut() {
                row[i] = p;
                p = gf.mul(p, eval_pts[i]);
            }
        }

        // Precompute GF(2) bit-level linear map u in F_2^{k*m} -> c_i(u) in F_2^m
        let n_vars = k * m;
        let words = n_vars.div_ceil(64);
        let mut bit_maps = vec![vec![vec![0u64; words]; m]; n];
        for j in 0..k {
            for b_in in 0..m {
                let var_idx = j * m + b_in;
                let w = var_idx >> 6;
                let mask = 1u64 << (var_idx & 63);
                let basis_elem = 1u32 << b_in;
                for i in 0..n {
                    let contrib = gf.mul(basis_elem, gen_mat[j][i]);
                    for b_out in 0..m {
                        if ((contrib >> b_out) & 1) == 1 {
                            bit_maps[i][b_out][w] |= mask;
                        }
                    }
                }
            }
        }

        Self {
            gf,
            n,
            k,
            eval_pts,
            dual_mults,
            gen_mat,
            parity_mat,
            bit_maps,
        }
    }

    pub fn num_bool_vars(&self) -> usize {
        self.k * self.gf.m
    }

    /// Encode message `msg` (`k` symbols in `GF(2^m)`) into codeword `c in C` (`n` symbols).
    pub fn encode(&self, msg: &[u32]) -> Vec<u32> {
        assert_eq!(msg.len(), self.k);
        let mut cw = vec![0u32; self.n];
        for (j, &mj) in msg.iter().enumerate() {
            if mj == 0 {
                continue;
            }
            for i in 0..self.n {
                cw[i] ^= self.gf.mul(mj, self.gen_mat[j][i]);
            }
        }
        cw
    }

    /// Encode packed Boolean vector `u` (`N = k * m` bits in `u64` words) into codeword `c in C`.
    pub fn encode_bool_packed(&self, u_words: &[u64]) -> Vec<u32> {
        let m = self.gf.m;
        let mut msg = vec![0u32; self.k];
        for j in 0..self.k {
            let mut sym = 0u32;
            for b in 0..m {
                let idx = j * m + b;
                if ((u_words[idx >> 6] >> (idx & 63)) & 1) == 1 {
                    sym |= 1u32 << b;
                }
            }
            msg[j] = sym;
        }
        self.encode(&msg)
    }

    /// Encode dual message `dual_msg` (`n - k` symbols) into dual codeword `c^perp in C^perp`.
    pub fn encode_dual(&self, dual_msg: &[u32]) -> Vec<u32> {
        assert_eq!(dual_msg.len(), self.n - self.k);
        let mut cw = vec![0u32; self.n];
        for (r, &mr) in dual_msg.iter().enumerate() {
            if mr == 0 {
                continue;
            }
            for i in 0..self.n {
                cw[i] ^= self.gf.mul(mr, self.parity_mat[r][i]);
            }
        }
        cw
    }

    /// Syndrome `H * word^T` wrt `C` (`0` iff `word in C`).
    pub fn syndrome_primal(&self, word: &[u32]) -> Vec<u32> {
        assert_eq!(word.len(), self.n);
        self.parity_mat
            .iter()
            .map(|h_row| {
                h_row
                    .iter()
                    .zip(word.iter())
                    .fold(0u32, |acc, (&h, &w)| acc ^ self.gf.mul(h, w))
            })
            .collect()
    }

    /// Syndrome `G * word^T` wrt `C^perp` (`0` iff `word in C^perp`).
    pub fn syndrome_dual(&self, word: &[u32]) -> Vec<u32> {
        assert_eq!(word.len(), self.n);
        self.gen_mat
            .iter()
            .map(|g_row| {
                g_row
                    .iter()
                    .zip(word.iter())
                    .fold(0u32, |acc, (&g, &w)| acc ^ self.gf.mul(g, w))
            })
            .collect()
    }

    pub fn is_codeword(&self, word: &[u32]) -> bool {
        word.len() == self.n && self.syndrome_primal(word).iter().all(|&s| s == 0)
    }

    pub fn is_dual_codeword(&self, word: &[u32]) -> bool {
        word.len() == self.n && self.syndrome_dual(word).iter().all(|&s| s == 0)
    }

    /// Exact Berlekamp-Welch decoder for `C^perp` (`d(C^perp) = k + 1`, uniquely decodes up to `floor(k / 2)` symbol errors).
    /// Given `received = c_dual ^ err` with `wt(err) <= floor(k / 2)`, returns `Some((c_dual, err))`.
    pub fn decode_dual_berlekamp_welch(&self, received: &[u32]) -> Option<(Vec<u32>, Vec<u32>)> {
        assert_eq!(received.len(), self.n);
        if self.is_dual_codeword(received) {
            return Some((received.to_vec(), vec![0u32; self.n]));
        }

        let gf = self.gf;
        let k_dual = self.n - self.k;
        let max_t = self.k / 2;

        // Divide out GRS column multipliers v_i: r_tilde[i] = received[i] * v_i^{-1} = q(alpha_i) + e_tilde[i]
        let r_tilde: Vec<u32> = (0..self.n)
            .map(|i| gf.mul(received[i], gf.inv(self.dual_mults[i])))
            .collect();

        for t in 1..=max_t {
            // Unknowns: n_0..n_{k_dual + t - 1} (`deg_n_cols = k_dual + t`) and e_0..e_{t - 1} (`t` cols)
            // Monic E(X) = X^t + sum_{j=0}^{t-1} e_j X^j
            // Equation i: sum_{j=0}^{k_dual+t-1} n_j alpha_i^j ^ r_tilde[i] * sum_{j=0}^{t-1} e_j alpha_i^j = r_tilde[i] * alpha_i^t
            let deg_n_cols = k_dual + t;
            let num_cols = deg_n_cols + t;
            let mut mat = vec![vec![0u32; num_cols + 1]; self.n];
            for i in 0..self.n {
                let a = self.eval_pts[i];
                let ri = r_tilde[i];
                let mut p = 1u32;
                for col in 0..deg_n_cols {
                    mat[i][col] = p;
                    p = gf.mul(p, a);
                }
                let mut pe = 1u32;
                for j in 0..t {
                    mat[i][deg_n_cols + j] = gf.mul(ri, pe);
                    pe = gf.mul(pe, a);
                }
                // pe is now alpha_i^t
                mat[i][num_cols] = gf.mul(ri, pe);
            }

            let Some(sol) = solve_linear_gf2m(gf, &mut mat, num_cols) else {
                continue;
            };
            let n_poly = &sol[0..deg_n_cols];
            let mut e_poly = vec![0u32; t + 1];
            e_poly[..t].copy_from_slice(&sol[deg_n_cols..num_cols]);
            e_poly[t] = 1;

            // Divide N(X) by monic E(X) over GF(2^m)
            let (q_poly, rem_poly) = poly_div_gf2m(gf, n_poly, &e_poly);
            if rem_poly.iter().any(|&c| c != 0) || q_poly.len() > k_dual {
                continue;
            }
            let mut q_pad = vec![0u32; k_dual];
            q_pad[..q_poly.len()].copy_from_slice(&q_poly);
            let c_dual = self.encode_dual(&q_pad);
            let err: Vec<u32> = c_dual
                .iter()
                .zip(received.iter())
                .map(|(&c, &r)| c ^ r)
                .collect();
            let wt = err.iter().filter(|&&x| x != 0).count();
            if wt <= max_t && self.is_dual_codeword(&c_dual) {
                return Some((c_dual, err));
            }
        }
        None
    }
}

fn solve_linear_gf2m(gf: Gf2m, aug: &mut [Vec<u32>], num_cols: usize) -> Option<Vec<u32>> {
    let rows = aug.len();
    let mut pivots = Vec::with_capacity(num_cols);
    let mut r = 0usize;
    for col in 0..num_cols {
        let Some(piv) = (r..rows).find(|&i| aug[i][col] != 0) else {
            continue;
        };
        aug.swap(r, piv);
        let inv_p = gf.inv(aug[r][col]);
        for c in col..=num_cols {
            aug[r][c] = gf.mul(aug[r][c], inv_p);
        }
        let piv_row = aug[r].clone();
        for (i, row) in aug.iter_mut().enumerate() {
            if i != r && row[col] != 0 {
                let factor = row[col];
                for c in col..=num_cols {
                    row[c] ^= gf.mul(factor, piv_row[c]);
                }
            }
        }
        pivots.push(col);
        r += 1;
        if r == rows {
            break;
        }
    }
    for row in aug.iter().skip(r) {
        if row[num_cols] != 0 {
            return None;
        }
    }
    let mut x = vec![0u32; num_cols];
    for (row_i, &pc) in pivots.iter().enumerate() {
        x[pc] = aug[row_i][num_cols];
    }
    Some(x)
}

fn poly_div_gf2m(gf: Gf2m, num: &[u32], den_monic: &[u32]) -> (Vec<u32>, Vec<u32>) {
    let deg_d = den_monic.len() - 1;
    assert_eq!(den_monic[deg_d], 1);
    if num.len() < den_monic.len() {
        return (vec![0], num.to_vec());
    }
    let mut rem = num.to_vec();
    let q_len = num.len() - deg_d;
    let mut quot = vec![0u32; q_len];
    for i in (0..q_len).rev() {
        let coef = rem[i + deg_d];
        quot[i] = coef;
        if coef != 0 {
            for j in 0..=deg_d {
                rem[i + j] ^= gf.mul(coef, den_monic[j]);
            }
        }
    }
    while quot.len() > 1 && *quot.last().unwrap() == 0 {
        quot.pop();
    }
    (quot, rem)
}

// ============================================================================
// White-Box Yamakawa-Zhandry Instance & Public P Verifier
// ============================================================================

/// Coordinate Boolean predicate `h_i : GF(2^m) -> F_2` in white-box Yamakawa-Zhandry.
#[derive(Clone, Debug)]
pub enum YzPredicate {
    /// Degree-2 Boolean form on `z in F_2^m`: `c0 ^ (lin . z) ^ sum_{a < b} quad_upper[a][b] z_a z_b`.
    Quadratic {
        c0: u8,
        lin_mask: u32,
        /// `quad_upper[a]` has bit `b` set (`b > a`) iff `z_a z_b` is present.
        quad_upper: Vec<u32>,
    },
    /// Degree-`(m - 1)` Frobenius-inversion hash `Tr_{GF(2^m)/GF(2)}(lambda * (z ^ shift)^{2^m - 2}) ^ c0`.
    Inversion {
        lambda: u32,
        shift: u32,
        c0: u8,
    },
}

#[derive(Clone, Debug)]
pub struct WhiteBoxYzInstance {
    pub rs: ReedSolomonGf2m,
    pub predicates: Vec<YzPredicate>,
    pub targets: Vec<u8>,
}

impl WhiteBoxYzInstance {
    /// Generate a planted solvable degree-2 white-box YZ instance (`n` predicates over `GF(2^m)`).
    pub fn random_quadratic(m: usize, n: usize, k: usize, rng: &mut SplitMix64) -> Self {
        let rs = ReedSolomonGf2m::new(m, n, k);
        let mut predicates = Vec::with_capacity(n);
        for _ in 0..n {
            let c0 = (rng.next_u64() & 1) as u8;
            let lin_mask = (rng.next_u64() as u32) & rs.gf.mask();
            let mut quad_upper = vec![0u32; m];
            for (a, row) in quad_upper.iter_mut().enumerate() {
                let rnd = (rng.next_u64() as u32) & rs.gf.mask();
                let hi_mask = if a + 1 >= m {
                    0u32
                } else {
                    rs.gf.mask() & (!0u32 << (a + 1))
                };
                *row = rnd & hi_mask;
            }
            predicates.push(YzPredicate::Quadratic {
                c0,
                lin_mask,
                quad_upper,
            });
        }
        // Plant a guaranteed solution `u_planted` so `targets` is guaranteed non-empty
        // (matching `N >= n^2` surjectivity / planted challenge semantics).
        let msg: Vec<u32> = (0..k)
            .map(|_| (rng.next_u64() as u32) & rs.gf.mask())
            .collect();
        let cw = rs.encode(&msg);
        let targets: Vec<u8> = (0..n)
            .map(|i| eval_yz_predicate(rs.gf, &predicates[i], cw[i]))
            .collect();
        Self {
            rs,
            predicates,
            targets,
        }
    }

    /// Generate a planted solvable degree-`(m - 1)` `z^{2^m - 2}` inversion YZ instance.
    pub fn random_inversion(m: usize, n: usize, k: usize, rng: &mut SplitMix64) -> Self {
        let rs = ReedSolomonGf2m::new(m, n, k);
        let mut predicates = Vec::with_capacity(n);
        for _ in 0..n {
            let mut lambda = (rng.next_u64() as u32) & rs.gf.mask();
            if lambda == 0 {
                lambda = 1;
            }
            let shift = (rng.next_u64() as u32) & rs.gf.mask();
            let c0 = (rng.next_u64() & 1) as u8;
            predicates.push(YzPredicate::Inversion { lambda, shift, c0 });
        }
        let msg: Vec<u32> = (0..k)
            .map(|_| (rng.next_u64() as u32) & rs.gf.mask())
            .collect();
        let cw = rs.encode(&msg);
        let targets: Vec<u8> = (0..n)
            .map(|i| eval_yz_predicate(rs.gf, &predicates[i], cw[i]))
            .collect();
        Self {
            rs,
            predicates,
            targets,
        }
    }

    #[inline]
    pub fn eval_coord(&self, i: usize, sym: u32) -> u8 {
        eval_yz_predicate(self.rs.gf, &self.predicates[i], sym)
    }

    #[inline]
    pub fn eval_bool_packed(&self, i: usize, u_words: &[u64]) -> u8 {
        let m = self.rs.gf.m;
        let mut sym = 0u32;
        for b in 0..m {
            let dot: u32 = self.rs.bit_maps[i][b]
                .iter()
                .zip(u_words.iter())
                .map(|(&x, &y)| (x & y).count_ones())
                .sum();
            if (dot & 1) == 1 {
                sym |= 1u32 << b;
            }
        }
        self.eval_coord(i, sym)
    }

    /// Public polynomial-time `P` verifier: checks `cw in C` (`H * cw^T == 0`) AND `h_i(cw[i]) == targets[i]`.
    pub fn verify_codeword(&self, cw: &[u32]) -> bool {
        if !self.rs.is_codeword(cw) {
            return false;
        }
        for i in 0..self.rs.n {
            if self.eval_coord(i, cw[i]) != self.targets[i] {
                return false;
            }
        }
        true
    }
}

#[inline]
pub fn eval_yz_predicate(gf: Gf2m, pred: &YzPredicate, sym: u32) -> u8 {
    match pred {
        YzPredicate::Quadratic {
            c0,
            lin_mask,
            quad_upper,
        } => {
            let mut acc = c0 ^ (((lin_mask & sym).count_ones() & 1) as u8);
            let mut rem = sym;
            while rem != 0 {
                let a = rem.trailing_zeros() as usize;
                rem &= rem - 1;
                acc ^= ((quad_upper[a] & sym).count_ones() & 1) as u8;
            }
            acc & 1
        }
        &YzPredicate::Inversion { lambda, shift, c0 } => {
            let inv = gf.inv(sym ^ shift);
            gf.trace(gf.mul(lambda, inv)) ^ (c0 & 1)
        }
    }
}

// ============================================================================
// u64-Packed Common-Isotropic-Subspace Quadratic Linearizer (`O(n^2 N^2 / 64)`)
// ============================================================================

#[derive(Clone, Debug)]
pub struct IsotropicBreakReport {
    pub solved: bool,
    pub codeword: Option<Vec<u32>>,
    pub isotropic_dim: usize,
    pub truly_affine_on_subspace: bool,
    pub seeds_tried: usize,
}

/// Incremental `GF(2)` RREF basis over `N`-bit vectors packed in `W` `u64` words.
#[derive(Clone, Debug)]
struct IncrementalRref {
    n_vars: usize,
    words: usize,
    /// `basis_by_piv[col] = Some(row)` with leading/pivot column `col` reduced against all other pivots.
    piv_rows: Vec<Option<Vec<u64>>>,
    rank: usize,
}

impl IncrementalRref {
    fn new(n_vars: usize) -> Self {
        let words = n_vars.div_ceil(64);
        Self {
            n_vars,
            words,
            piv_rows: vec![None; n_vars],
            rank: 0,
        }
    }

    fn contains_in_span(&self, vec: &[u64]) -> bool {
        let mut cur = vec.to_vec();
        for col in 0..self.n_vars {
            if ((cur[col >> 6] >> (col & 63)) & 1) == 1 {
                if let Some(ref prow) = self.piv_rows[col] {
                    for (dst, &src) in cur.iter_mut().zip(prow.iter()) {
                        *dst ^= src;
                    }
                } else {
                    return false;
                }
            }
        }
        true
    }

    fn insert(&mut self, mut vec: Vec<u64>) -> bool {
        // Reduce by existing pivots
        for col in 0..self.n_vars {
            if ((vec[col >> 6] >> (col & 63)) & 1) == 1
                && let Some(ref prow) = self.piv_rows[col]
            {
                for (dst, &src) in vec.iter_mut().zip(prow.iter()) {
                    *dst ^= src;
                }
            }
        }
        // Find first nonzero bit
        let mut new_piv = None;
        for w in 0..self.words {
            let masked = if w + 1 == self.words && (self.n_vars & 63) != 0 {
                vec[w] & ((1u64 << (self.n_vars & 63)) - 1)
            } else {
                vec[w]
            };
            if masked != 0 {
                new_piv = Some((w << 6) + (masked.trailing_zeros() as usize));
                break;
            }
        }
        let Some(pcol) = new_piv else {
            return false;
        };
        // Back-reduce existing pivot rows so RREF stays canonical.
        let wp = pcol >> 6;
        let mask_p = 1u64 << (pcol & 63);
        for existing in self.piv_rows.iter_mut().flatten() {
            if (existing[wp] & mask_p) != 0 {
                for (dst, &src) in existing.iter_mut().zip(vec.iter()) {
                    *dst ^= src;
                }
            }
        }
        self.piv_rows[pcol] = Some(vec);
        self.rank += 1;
        true
    }

    /// Return one nullspace vector `x` (`A x = 0`) outside `avoid_span` if one exists.
    fn find_nullvec_outside(&self, avoid_span: &IncrementalRref, offset: usize) -> Option<Vec<u64>> {
        let free_cols: Vec<usize> = (0..self.n_vars)
            .filter(|&c| self.piv_rows[c].is_none())
            .collect();
        if free_cols.is_empty() {
            return None;
        }
        for k in 0..free_cols.len() {
            let fc = free_cols[(k + offset) % free_cols.len()];
            let mut cand = vec![0u64; self.words];
            cand[fc >> 6] |= 1u64 << (fc & 63);
            let wf = fc >> 6;
            let mf = 1u64 << (fc & 63);
            for (pcol, slot) in self.piv_rows.iter().enumerate() {
                if let Some(prow) = slot
                    && (prow[wf] & mf) != 0
                {
                    cand[pcol >> 6] |= 1u64 << (pcol & 63);
                }
            }
            if !avoid_span.contains_in_span(&cand) {
                return Some(cand);
            }
        }
        None
    }
}

/// Extract the `n` `N x N` alternating bilinear matrices `B^{(0)}, ..., B^{(n-1)}` (`u64`-packed):
/// - Exact pullback `C_i^T B_{h_i} C_i` in `O(n m^2 N / 64)` when `predicates` are `Quadratic`,
/// - Differential probing `D_{e_a} D_{e_b} f_i(0)` around `u = 0` when `predicates` are arbitrary/inversion.
pub fn extract_bilinear_forms_u64(inst: &WhiteBoxYzInstance) -> Vec<Vec<Vec<u64>>> {
    let n = inst.rs.n;
    let m = inst.rs.gf.m;
    let n_vars = inst.rs.num_bool_vars();
    let words = n_vars.div_ceil(64);
    let mut forms = vec![vec![vec![0u64; words]; n_vars]; n];

    for i in 0..n {
        match &inst.predicates[i] {
            YzPredicate::Quadratic { quad_upper, .. } => {
                // B^{(i)} = sum_{a < b, Q_{ab}=1} (c_{i,a} c_{i,b}^T ^ c_{i,b} c_{i,a}^T)
                // For each variable `r in 0..n_vars`, row `B^{(i)}[r]` is XOR of `c_{i,b}` over `b`
                // where `(B_h * c_i[:, r])[b] == 1`.
                let cmap = &inst.rs.bit_maps[i];
                for a in 0..m {
                    let qa = quad_upper[a];
                    if qa == 0 {
                        continue;
                    }
                    let mut rem = qa;
                    while rem != 0 {
                        let b = rem.trailing_zeros() as usize;
                        rem &= rem - 1;
                        // Add rank-2 alternating outer product cmap[a] ^ cmap[b]
                        for r in 0..n_vars {
                            let ca_r = ((cmap[a][r >> 6] >> (r & 63)) & 1) == 1;
                            let cb_r = ((cmap[b][r >> 6] >> (r & 63)) & 1) == 1;
                            if ca_r {
                                for w in 0..words {
                                    forms[i][r][w] ^= cmap[b][w];
                                }
                            }
                            if cb_r {
                                for w in 0..words {
                                    forms[i][r][w] ^= cmap[a][w];
                                }
                            }
                        }
                    }
                }
            }
            YzPredicate::Inversion { .. } => {
                // Second-order finite-difference probe around u = 0: D_a D_b f_i(0)
                let mut u = vec![0u64; words];
                let f0 = inst.eval_bool_packed(i, &u);
                let mut f1 = vec![0u8; n_vars];
                for (a, slot) in f1.iter_mut().enumerate() {
                    u[a >> 6] ^= 1u64 << (a & 63);
                    *slot = inst.eval_bool_packed(i, &u);
                    u[a >> 6] ^= 1u64 << (a & 63);
                }
                for a in 0..n_vars {
                    u[a >> 6] ^= 1u64 << (a & 63);
                    for b in (a + 1)..n_vars {
                        u[b >> 6] ^= 1u64 << (b & 63);
                        let fab = inst.eval_bool_packed(i, &u);
                        u[b >> 6] ^= 1u64 << (b & 63);
                        if (fab ^ f1[a] ^ f1[b] ^ f0) == 1 {
                            forms[i][a][b >> 6] |= 1u64 << (b & 63);
                            forms[i][b][a >> 6] |= 1u64 << (a & 63);
                        }
                    }
                    u[a >> 6] ^= 1u64 << (a & 63);
                }
            }
        }
    }
    forms
}

/// Deterministic `u64`-packed Common-Isotropic-Subspace Quadratic Linearizer (`O(n^2 N^2 / 64)`).
///
/// Constructs a maximal common isotropic subspace `W subset F_2^N` (`B^{(i)}|_W == 0` for all `i`),
/// verifies whether `f_i` genuinely linearizes on `u_0 ^ W`, solves the induced `n x dim(W)` linear
/// system over `GF(2)`, and checks the recovered codeword against the public `P` verifier.
pub fn solve_yz_common_isotropic(inst: &WhiteBoxYzInstance, max_seeds: usize) -> IsotropicBreakReport {
    let n = inst.rs.n;
    let n_vars = inst.rs.num_bool_vars();
    let words = n_vars.div_ceil(64);
    let forms = extract_bilinear_forms_u64(inst);

    let mut best_dim = 0usize;
    let mut any_affine = true;

    for seed in 0..max_seeds.max(1) {
        let mut constraints = IncrementalRref::new(n_vars);
        let mut span_w = IncrementalRref::new(n_vars);
        let mut basis_w: Vec<Vec<u64>> = Vec::with_capacity(n + 4);

        let mut w0 = vec![0u64; words];
        let start_col = seed % n_vars;
        w0[start_col >> 6] |= 1u64 << (start_col & 63);
        span_w.insert(w0.clone());
        basis_w.push(w0);

        // Greedily grow W = span{w_0, w_1, ...}
        loop {
            let w_last = basis_w.last().unwrap();
            // Add the `n` linear equations `(B^{(i)} * w_last) . x == 0`
            for form_i in &forms {
                let mut eq = vec![0u64; words];
                for (r, row_r) in form_i.iter().enumerate() {
                    let dot: u32 = row_r
                        .iter()
                        .zip(w_last.iter())
                        .map(|(&a, &b)| (a & b).count_ones())
                        .sum();
                    if (dot & 1) == 1 {
                        eq[r >> 6] |= 1u64 << (r & 63);
                    }
                }
                constraints.insert(eq);
            }

            if basis_w.len() >= n + 4 {
                break;
            }
            let Some(w_next) = constraints.find_nullvec_outside(&span_w, seed * 7 + basis_w.len()) else {
                break;
            };
            span_w.insert(w_next.clone());
            basis_w.push(w_next);
        }

        let d = basis_w.len();
        best_dim = best_dim.max(d);

        // Test affine offsets u_0 (0 first, then deterministic sparse shifts if d < n or rank-deficient)
        let num_shifts = if d >= n + 1 { 2 } else { 16 };
        for shift_idx in 0..num_shifts {
            let mut u0 = vec![0u64; words];
            if shift_idx > 0 {
                let c1 = (seed * 13 + shift_idx * 5) % n_vars;
                let c2 = (seed * 29 + shift_idx * 11 + 3) % n_vars;
                u0[c1 >> 6] ^= 1u64 << (c1 & 63);
                u0[c2 >> 6] ^= 1u64 << (c2 & 63);
            }

            // Build `n x d` linear system over GF(2): f_i(u0 ^ sum_j z_j w_j) == targets[i]
            let mut c0_vec = vec![0u8; n];
            for (i, slot) in c0_vec.iter_mut().enumerate() {
                *slot = inst.eval_bool_packed(i, &u0);
            }
            let mut lin_mat = vec![0u64; n]; // d <= 64
            assert!(d < 63);
            let mut u_probe = vec![0u64; words];
            for (j, wj) in basis_w.iter().enumerate() {
                for w in 0..words {
                    u_probe[w] = u0[w] ^ wj[w];
                }
                for i in 0..n {
                    let val = inst.eval_bool_packed(i, &u_probe) ^ c0_vec[i];
                    if val == 1 {
                        lin_mat[i] |= 1u64 << j;
                    }
                }
            }

            // Check genuine linearity on W via a 2-vector cross check w_0 ^ w_1.
            if d >= 2 {
                for w in 0..words {
                    u_probe[w] = u0[w] ^ basis_w[0][w] ^ basis_w[1][w];
                }
                for i in 0..n {
                    let actual = inst.eval_bool_packed(i, &u_probe);
                    let predicted = c0_vec[i]
                        ^ ((lin_mat[i] & 1) as u8)
                        ^ (((lin_mat[i] >> 1) & 1) as u8);
                    if actual != predicted {
                        any_affine = false;
                    }
                }
            }

            // Solve `lin_mat * z = targets ^ c0_vec` over GF(2)
            let rhs: Vec<u8> = (0..n).map(|i| inst.targets[i] ^ c0_vec[i]).collect();
            if let Some(z_mask) = solve_small_gf2_u64(&lin_mat, &rhs, d) {
                let mut u_sol = u0.clone();
                for (j, wj) in basis_w.iter().enumerate() {
                    if ((z_mask >> j) & 1) == 1 {
                        for w in 0..words {
                            u_sol[w] ^= wj[w];
                        }
                    }
                }
                let cw = inst.rs.encode_bool_packed(&u_sol);
                if inst.verify_codeword(&cw) {
                    return IsotropicBreakReport {
                        solved: true,
                        codeword: Some(cw),
                        isotropic_dim: d,
                        truly_affine_on_subspace: any_affine,
                        seeds_tried: seed + 1,
                    };
                }
            }
        }
    }

    IsotropicBreakReport {
        solved: false,
        codeword: None,
        isotropic_dim: best_dim,
        truly_affine_on_subspace: any_affine,
        seeds_tried: max_seeds.max(1),
    }
}

fn solve_small_gf2_u64(rows_in: &[u64], rhs_in: &[u8], n_cols: usize) -> Option<u64> {
    let m = rows_in.len();
    let mut aug: Vec<u64> = rows_in
        .iter()
        .zip(rhs_in.iter())
        .map(|(&r, &b)| r | ((b as u64) << n_cols))
        .collect();
    let mut pivots = Vec::with_capacity(n_cols);
    let mut r = 0usize;
    for col in 0..n_cols {
        let bit = 1u64 << col;
        let Some(piv) = (r..m).find(|&i| (aug[i] & bit) != 0) else {
            continue;
        };
        aug.swap(r, piv);
        let prow = aug[r];
        for (i, row) in aug.iter_mut().enumerate() {
            if i != r && (*row & bit) != 0 {
                *row ^= prow;
            }
        }
        pivots.push(col);
        r += 1;
        if r == m {
            break;
        }
    }
    let rhs_bit = 1u64 << n_cols;
    for &row in aug.iter().skip(r) {
        if (row & rhs_bit) != 0 {
            return None;
        }
    }
    let mut z = 0u64;
    for (row_i, &pc) in pivots.iter().enumerate() {
        if (aug[row_i] & rhs_bit) != 0 {
            z |= 1u64 << pc;
        }
    }
    Some(z)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_full_field_boundary_rs_orthogonality_and_dual_bw() {
        // Boundary case n = 1 << m (`m = 4, n = 16, k = 9`) including evaluation point alpha_0 = 0.
        let m = 4usize;
        let n = 1usize << m;
        let k = 9usize;
        let rs = ReedSolomonGf2m::new(m, n, k);
        assert_eq!(rs.eval_pts.len(), 16);
        assert_eq!(rs.eval_pts[0], 0);
        assert_eq!(rs.gen_mat.len(), k);
        assert_eq!(rs.parity_mat.len(), n - k);

        // Verify exact generator / parity-check orthogonality `G * H^T = 0` over GF(16).
        for (j, g_row) in rs.gen_mat.iter().enumerate() {
            for (r, h_row) in rs.parity_mat.iter().enumerate() {
                let dot = g_row
                    .iter()
                    .zip(h_row.iter())
                    .fold(0u32, |acc, (&g, &h)| acc ^ rs.gf.mul(g, h));
                assert_eq!(dot, 0, "G * H^T nonzero at row ({j}, {r}) for full-field n=16");
            }
        }

        // Verify primal encoding, dual encoding, and Berlekamp-Welch decoding up to floor(9/2) = 4 errors.
        let mut rng = SplitMix64::new(0x4746_3136_4655_4C4C);
        for _ in 0..16 {
            let msg: Vec<u32> = (0..k).map(|_| (rng.next_u64() as u32) & 0xF).collect();
            let cw = rs.encode(&msg);
            assert!(rs.is_codeword(&cw));

            let dmsg: Vec<u32> = (0..(n - k)).map(|_| (rng.next_u64() as u32) & 0xF).collect();
            let dcw = rs.encode_dual(&dmsg);
            assert!(rs.is_dual_codeword(&dcw));

            // Inject 4 errors including at coordinate 0 (`alpha_0 = 0`).
            let mut noisy = dcw.clone();
            for pos in [0usize, 3, 9, 15] {
                let err = 1 + (rng.next_usize(15) as u32);
                noisy[pos] ^= err;
            }
            assert!(!rs.is_dual_codeword(&noisy));
            let (decoded, recovered_err) = rs
                .decode_dual_berlekamp_welch(&noisy)
                .expect("Berlekamp-Welch should decode 4 errors on [16, 7, 10] dual RS over GF(16)");
            assert_eq!(decoded, dcw);
            for i in 0..n {
                assert_eq!(decoded[i] ^ recovered_err[i], noisy[i]);
            }
        }
    }
}
