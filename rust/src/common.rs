//! Shared zero-dependency algebraic, PRNG, Walsh-Hadamard, GF(2) / GF(2^m),
//! complex-scalar, and symmetric Jacobi / tridiagonal eigensolver primitives
//! reused across `pvp-core-rs` engines.

/// Deterministic 64-bit SplitMix64 pseudorandom number generator (zero external dependencies).
#[derive(Clone, Debug)]
pub struct SplitMix64 {
    state: u64,
}

impl SplitMix64 {
    #[inline]
    pub const fn new(seed: u64) -> Self {
        Self { state: seed }
    }

    #[inline]
    pub fn next_u64(&mut self) -> u64 {
        self.state = self.state.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.state;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }

    #[inline]
    pub fn next_bool(&mut self) -> bool {
        (self.next_u64() & 1) == 1
    }

    #[inline]
    pub fn next_usize(&mut self, bound: usize) -> usize {
        debug_assert!(bound > 0);
        (self.next_u64() % (bound as u64)) as usize
    }

    #[inline]
    pub fn gen_range(&mut self, bound: usize) -> usize {
        self.next_usize(bound)
    }

    #[inline]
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

    #[inline]
    pub fn next_nonzero_mask(&mut self, bits: usize) -> u64 {
        debug_assert!((1..=64).contains(&bits));
        loop {
            let m = self.next_mask(bits);
            if m != 0 {
                return m;
            }
        }
    }

    /// Uniform `f64` in `[0, 1)` using the top 53 bits.
    #[inline]
    pub fn next_f64(&mut self) -> f64 {
        ((self.next_u64() >> 11) as f64) * (1.0 / ((1u64 << 53) as f64))
    }

    /// Uniform `f64` strictly inside `(0, 1)` using the top 53 bits.
    #[inline]
    pub fn next_f64_unit(&mut self) -> f64 {
        let bits = self.next_u64() >> 11;
        ((bits as f64) + 0.5) / ((1u64 << 53) as f64)
    }

    /// Uniform `f64` in `[-1, 1)`.
    #[inline]
    pub fn next_signed(&mut self) -> f64 {
        2.0 * self.next_f64() - 1.0
    }

    /// Standard Gaussian sample via Box-Muller transform.
    #[inline]
    pub fn next_gaussian(&mut self) -> f64 {
        let u1 = self.next_f64_unit();
        let u2 = self.next_f64_unit();
        (-2.0 * u1.ln()).sqrt() * (2.0 * core::f64::consts::PI * u2).cos()
    }

    #[inline]
    pub fn next_normal(&mut self) -> f64 {
        self.next_gaussian()
    }

    /// Fill a slice with independent uniform random booleans (64 bits per `next_u64` draw).
    pub fn fill_bits(&mut self, out: &mut [bool]) {
        let mut word = 0u64;
        let mut rem = 0usize;
        for b in out.iter_mut() {
            if rem == 0 {
                word = self.next_u64();
                rem = 64;
            }
            *b = (word & 1) != 0;
            word >>= 1;
            rem -= 1;
        }
    }
}

/// Lightweight `f64` complex scalar (zero external dependencies).
#[derive(Clone, Copy, Debug, Default, PartialEq)]
pub struct C64 {
    pub re: f64,
    pub im: f64,
}

impl C64 {
    pub const ZERO: Self = Self { re: 0.0, im: 0.0 };
    pub const ONE: Self = Self { re: 1.0, im: 0.0 };
    pub const I: Self = Self { re: 0.0, im: 1.0 };
    pub const NEG_I: Self = Self { re: 0.0, im: -1.0 };

    #[inline]
    pub const fn new(re: f64, im: f64) -> Self {
        Self { re, im }
    }

    #[inline]
    pub fn conj(self) -> Self {
        Self {
            re: self.re,
            im: -self.im,
        }
    }

    #[inline]
    pub fn norm_sq(self) -> f64 {
        self.re * self.re + self.im * self.im
    }

    #[inline]
    pub fn add(self, o: Self) -> Self {
        Self {
            re: self.re + o.re,
            im: self.im + o.im,
        }
    }

    #[inline]
    pub fn sub(self, o: Self) -> Self {
        Self {
            re: self.re - o.re,
            im: self.im - o.im,
        }
    }

    #[inline]
    pub fn mul(self, o: Self) -> Self {
        Self {
            re: self.re * o.re - self.im * o.im,
            im: self.re * o.im + self.im * o.re,
        }
    }

    #[inline]
    pub fn scale(self, s: f64) -> Self {
        Self {
            re: self.re * s,
            im: self.im * s,
        }
    }
}

// ============================================================================
// Fast Walsh-Hadamard Transforms (FWHT)
// ============================================================================

/// In-place unnormalized Fast Walsh-Hadamard Transform over `i128` (`len` must be a power of 2).
pub fn fwht_i128(a: &mut [i128]) {
    let n = a.len();
    assert!(n.is_power_of_two(), "FWHT length must be a power of 2");
    let mut h = 1usize;
    while h < n {
        for base in (0..n).step_by(h << 1) {
            for j in 0..h {
                let u = a[base + j];
                let v = a[base + j + h];
                a[base + j] = u + v;
                a[base + j + h] = u - v;
            }
        }
        h <<= 1;
    }
}

/// In-place unnormalized Fast Walsh-Hadamard Transform over `i64` (`len` must be a power of 2).
pub fn fwht_i64(a: &mut [i64]) {
    let n = a.len();
    assert!(n.is_power_of_two(), "FWHT length must be a power of 2");
    let mut h = 1usize;
    while h < n {
        for base in (0..n).step_by(h << 1) {
            for j in 0..h {
                let u = a[base + j];
                let v = a[base + j + h];
                a[base + j] = u + v;
                a[base + j + h] = u - v;
            }
        }
        h <<= 1;
    }
}

/// In-place unnormalized Fast Walsh-Hadamard Transform over `f64` (`len` must be a power of 2).
pub fn fwht_f64(a: &mut [f64]) {
    let n = a.len();
    assert!(n.is_power_of_two(), "FWHT length must be a power of 2");
    let mut h = 1usize;
    while h < n {
        for base in (0..n).step_by(h << 1) {
            for j in 0..h {
                let u = a[base + j];
                let v = a[base + j + h];
                a[base + j] = u + v;
                a[base + j + h] = u - v;
            }
        }
        h <<= 1;
    }
}

/// In-place unitary (`1 / sqrt(len)`) normalized Fast Walsh-Hadamard Transform over `f64`.
pub fn fwht_f64_normalized(a: &mut [f64]) {
    fwht_f64(a);
    let inv = 1.0 / (a.len() as f64).sqrt();
    for v in a.iter_mut() {
        *v *= inv;
    }
}

// ============================================================================
// Stack-Allocated Wide Bitrows & Streaming GF(2) Echelon / Nullspace Basis
// ============================================================================

/// Fixed-width `64 * W`-bit vector over `GF(2)` stored inline on the stack.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct BitRow<const W: usize>(pub [u64; W]);

impl<const W: usize> Default for BitRow<W> {
    #[inline]
    fn default() -> Self {
        Self::zero()
    }
}

impl<const W: usize> BitRow<W> {
    #[inline]
    pub const fn zero() -> Self {
        Self([0u64; W])
    }

    #[inline]
    pub fn is_zero(&self) -> bool {
        let mut i = 0usize;
        while i < W {
            if self.0[i] != 0 {
                return false;
            }
            i += 1;
        }
        true
    }

    #[inline]
    pub fn toggle_bit(&mut self, idx: usize) {
        debug_assert!(idx < 64 * W);
        self.0[idx >> 6] ^= 1u64 << (idx & 63);
    }

    #[inline]
    pub fn set_bit(&mut self, idx: usize) {
        debug_assert!(idx < 64 * W);
        self.0[idx >> 6] |= 1u64 << (idx & 63);
    }

    #[inline]
    pub fn get_bit(&self, idx: usize) -> bool {
        debug_assert!(idx < 64 * W);
        ((self.0[idx >> 6] >> (idx & 63)) & 1) != 0
    }

    #[inline]
    pub fn xor_assign(&mut self, other: &Self) {
        for i in 0..W {
            self.0[i] ^= other.0[i];
        }
    }

    #[inline]
    pub fn lowest_bit(&self) -> Option<usize> {
        for i in 0..W {
            if self.0[i] != 0 {
                return Some((i << 6) + (self.0[i].trailing_zeros() as usize));
            }
        }
        None
    }
}

/// Streaming `GF(2)` row-echelon & nullspace solver over up to `64 * W` columns.
#[derive(Clone, Debug)]
pub struct Gf2Echelon<const W: usize> {
    pub cols: usize,
    pivots: Vec<BitRow<W>>,
    has_pivot: Vec<bool>,
    rank: usize,
}

impl<const W: usize> Gf2Echelon<W> {
    pub fn new(cols: usize) -> Self {
        assert!(cols <= 64 * W, "cols {} exceeds 64 * {}", cols, W);
        Self {
            cols,
            pivots: vec![BitRow::zero(); cols],
            has_pivot: vec![false; cols],
            rank: 0,
        }
    }

    /// Inserts `v` into the row space; returns `true` iff `v` increased the rank.
    pub fn insert(&mut self, mut v: BitRow<W>) -> bool {
        while let Some(c) = v.lowest_bit() {
            if c >= self.cols {
                break;
            }
            if !self.has_pivot[c] {
                self.pivots[c] = v;
                self.has_pivot[c] = true;
                self.rank += 1;
                return true;
            }
            v.xor_assign(&self.pivots[c]);
        }
        false
    }

    #[inline]
    pub fn rank(&self) -> usize {
        self.rank
    }

    pub fn pivot_rows(&self) -> Vec<BitRow<W>> {
        (0..self.cols)
            .filter(|&c| self.has_pivot[c])
            .map(|c| self.pivots[c])
            .collect()
    }

    /// Reduces pivot rows to RREF and returns a basis of `{ x in GF(2)^cols : A x = 0 }`.
    pub fn nullspace(&self) -> Vec<BitRow<W>> {
        let mut rref = self.pivots.clone();
        for c in (0..self.cols).rev() {
            if !self.has_pivot[c] {
                continue;
            }
            let prow = rref[c];
            for r in 0..c {
                if self.has_pivot[r] && rref[r].get_bit(c) {
                    rref[r].xor_assign(&prow);
                }
            }
        }
        let mut basis = Vec::with_capacity(self.cols - self.rank);
        for free in 0..self.cols {
            if !self.has_pivot[free] {
                let mut vec = BitRow::<W>::zero();
                vec.set_bit(free);
                for piv in 0..self.cols {
                    if self.has_pivot[piv] && rref[piv].get_bit(free) {
                        vec.set_bit(piv);
                    }
                }
                basis.push(vec);
            }
        }
        basis
    }
}

/// Enumerates all `k`-element combinations of `0..n` along with their `usize` bitmasks.
pub fn for_each_combination<F>(n: usize, k: usize, cb: &mut F)
where
    F: FnMut(&[usize], usize),
{
    fn rec<F: FnMut(&[usize], usize)>(
        n: usize,
        k: usize,
        start: usize,
        idxs: &mut Vec<usize>,
        mask: usize,
        cb: &mut F,
    ) {
        if idxs.len() == k {
            cb(idxs, mask);
            return;
        }
        let need = k - idxs.len();
        if start + need > n {
            return;
        }
        for i in start..=(n - need) {
            idxs.push(i);
            rec(n, k, i + 1, idxs, mask | (1usize << i), cb);
            idxs.pop();
        }
    }
    if k > n {
        return;
    }
    let mut idxs = Vec::with_capacity(k);
    rec(n, k, 0, &mut idxs, 0, cb);
}

// ============================================================================
// Binary Extension Field GF(2^m) Arithmetic (u64 polynomial representation)
// ============================================================================

/// Standard primitive polynomials for `GF(2^m)` (`1 <= m <= 24`).
pub fn gf2m_prim_poly(m: usize) -> u64 {
    match m {
        1 => 0b11,
        2 => 0b111,
        3 => 0b1011,
        4 => 0b10011,
        5 => 0b100101,
        6 => 0b1000011,
        7 => 0b10000011,
        8 => 0b100011101,
        9 => 0b1000010001,
        10 => 0b10000001001,
        11 => 0b100000000101,
        12 => 0b1000001010011,
        13 => 0b10000000011011,
        14 => 0b100000000101011,
        15 => 0b1000000000000011,
        16 => 0b1_0001_0000_0000_1011,
        17 => 0b10_0000_0000_0000_1001,
        18 => 0b100_0000_0000_1000_0001,
        19 => 0b1000_0000_0000_0010_0111,
        20 => 0b1_0000_0000_0000_0000_1001,
        21 => 0b10_0000_0000_0000_0000_0101,
        22 => 0b100_0000_0000_0000_0000_0011,
        23 => 0b1000_0000_0000_0000_0010_0001,
        24 => 0b1_0000_0000_0000_0000_1000_0111,
        _ => panic!("unsupported GF(2^m) degree {m}"),
    }
}

/// Multiplication in `GF(2^m) = F_2[x] / (mod_poly)` where `mod_poly` has degree `m`.
#[inline]
pub fn gf2m_mul(mut a: u64, mut b: u64, m: usize, mod_poly: u64) -> u64 {
    let mut res = 0u64;
    let top_bit = 1u64 << m;
    let mask = top_bit - 1;
    a &= mask;
    b &= mask;
    while b != 0 {
        if (b & 1) != 0 {
            res ^= a;
        }
        b >>= 1;
        a <<= 1;
        if (a & top_bit) != 0 {
            a ^= mod_poly;
        }
    }
    res & mask
}

/// Exponentiation `base^exp` in `GF(2^m) = F_2[x] / (mod_poly)`.
#[inline]
pub fn gf2m_pow(mut base: u64, mut exp: u64, m: usize, mod_poly: u64) -> u64 {
    let mut res = 1u64;
    while exp > 0 {
        if (exp & 1) != 0 {
            res = gf2m_mul(res, base, m, mod_poly);
        }
        base = gf2m_mul(base, base, m, mod_poly);
        exp >>= 1;
    }
    res
}

/// Absolute trace `Tr_{GF(2^m)/GF(2)}(x) = sum_{i=0}^{m-1} x^{2^i} in {0, 1}`.
#[inline]
pub fn gf2m_trace(mut x: u64, m: usize, mod_poly: u64) -> u8 {
    let mut tr = 0u64;
    for _ in 0..m {
        tr ^= x;
        x = gf2m_mul(x, x, m, mod_poly);
    }
    (tr & 1) as u8
}

// ============================================================================
// Small Symmetric Jacobi & Tridiagonal Max-Eigenpair Solvers
// ============================================================================

/// Euclidean `L_2` norm of a slice of `f64`.
#[inline]
pub fn vec_norm(v: &[f64]) -> f64 {
    v.iter().map(|&x| x * x).sum::<f64>().sqrt()
}

/// Largest eigenvalue and unit eigenvector of a small symmetric matrix `a` (`k x k`) via Jacobi rotations.
pub fn symmetric_max_eigenpair(mut a: Vec<Vec<f64>>) -> (f64, Vec<f64>) {
    let k = a.len();
    if k == 0 {
        return (0.0, Vec::new());
    }
    if k == 1 {
        return (a[0][0], vec![1.0]);
    }
    let mut v = vec![vec![0.0f64; k]; k];
    for (i, row) in v.iter_mut().enumerate() {
        row[i] = 1.0;
    }
    let max_sweeps = (k * k * 8).max(60);
    for _ in 0..max_sweeps {
        let mut max_off = 0.0f64;
        let mut p = 0usize;
        let mut q = 1usize;
        for (i, row) in a.iter().enumerate() {
            for (j, &val_ij) in row.iter().enumerate().skip(i + 1) {
                let val = val_ij.abs();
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
        for row in v.iter_mut() {
            let vip = row[p];
            let viq = row[q];
            row[p] = c * vip - s * viq;
            row[q] = s * vip + c * viq;
        }
    }
    let mut best_idx = 0usize;
    let mut best_val = a[0][0];
    for (i, row) in a.iter().enumerate().skip(1) {
        if row[i] > best_val {
            best_val = row[i];
            best_idx = i;
        }
    }
    let eigvec = (0..k).map(|i| v[i][best_idx]).collect();
    (best_val, eigvec)
}

/// Largest eigenvalue and eigenvector of a symmetric tridiagonal matrix `(alphas, betas)`.
pub fn tridiag_max_eigenpair(alphas: &[f64], betas: &[f64]) -> (f64, Vec<f64>) {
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
