//! Shared zero-dependency algebraic, PRNG, Walsh-Hadamard, GF(2) / GF(2^m),
//! bit-packed vector, Kloosterman unitary, complex-scalar, and symmetric Jacobi /
//! tridiagonal eigensolver primitives reused across `pvp-core-rs` engines.

use core::ops::{Add, Sub};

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

    /// Fisher-Yates uniform random permutation of `0..n`.
    pub fn random_perm(&mut self, n: usize) -> Vec<usize> {
        let mut p: Vec<usize> = (0..n).collect();
        for i in (1..n).rev() {
            let j = self.next_usize(i + 1);
            p.swap(i, j);
        }
        p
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
// Fast Walsh-Hadamard Transforms (FWHT) & Canonical 2-Forrelation
// ============================================================================

/// In-place unnormalized Fast Walsh-Hadamard Transform (`len` must be a power of 2).
pub fn fwht<T>(a: &mut [T])
where
    T: Copy + Add<Output = T> + Sub<Output = T>,
{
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
    fwht(a);
    let inv = 1.0 / (a.len() as f64).sqrt();
    for v in a.iter_mut() {
        *v *= inv;
    }
}

/// Phase sign `(-1)^b` in `i128` (`false -> +1`, `true -> -1`).
#[inline]
pub fn bsign(b: bool) -> i128 {
    if b { -1 } else { 1 }
}

/// Exact integer `2`-Forrelation sum `S(f, g) = sum_{x,y} (-1)^{f(x) ^ (x . y) ^ g(y)}` via FWHT.
pub fn exact_2forr_sum_fwht(
    n: usize,
    f: impl Fn(u64) -> bool,
    g: impl Fn(u64) -> bool,
) -> i128 {
    assert!(n <= 24, "FWHT exact oracle is intended for n <= 24");
    let size = 1usize << n;
    let mut g_walsh = vec![0i128; size];
    for (y, slot) in g_walsh.iter_mut().enumerate() {
        *slot = bsign(g(y as u64));
    }
    fwht(&mut g_walsh);
    let mut sum = 0i128;
    for (x, &gw) in g_walsh.iter().enumerate() {
        sum += bsign(f(x as u64)) * gw;
    }
    sum
}

/// Normalized `2`-Forrelation amplitude `Phi_2(f, g) = 2^{-3n/2} S(f, g)` via FWHT.
pub fn exact_2forr_amplitude_fwht(
    n: usize,
    f: impl Fn(u64) -> bool,
    g: impl Fn(u64) -> bool,
) -> f64 {
    (exact_2forr_sum_fwht(n, f, g) as f64) * (-1.5 * (n as f64)).exp2()
}

/// Exact integer `2`-Forrelation sum `S(f, g)` from `{0, 1}` truth tables of equal power-of-2 length.
pub fn exact_2forr_sum_from_tt(f_tt: &[u8], g_tt: &[u8]) -> i128 {
    assert_eq!(f_tt.len(), g_tt.len());
    let mut wf: Vec<i128> = f_tt.iter().map(|&b| if b == 1 { -1 } else { 1 }).collect();
    fwht(&mut wf);
    wf.iter()
        .zip(g_tt.iter())
        .map(|(&w, &gb)| if gb == 1 { -w } else { w })
        .sum()
}

// ============================================================================
// Arbitrary-Length Word-Packed BitVec & GF(2) Linear Algebra (n <= 64)
// ============================================================================

/// Word-packed bit vector of arbitrary length `n` over `GF(2)` with masked trailing bits.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BitVec {
    len: usize,
    words: Vec<u64>,
}

impl BitVec {
    pub fn zeros(len: usize) -> Self {
        Self {
            len,
            words: vec![0u64; len.div_ceil(64)],
        }
    }

    pub fn random(len: usize, rng: &mut SplitMix64) -> Self {
        let num_words = len.div_ceil(64);
        let mut words = Vec::with_capacity(num_words);
        for _ in 0..num_words {
            words.push(rng.next_u64());
        }
        let mut bv = Self { len, words };
        bv.mask_tail();
        bv
    }

    pub fn from_u64(len: usize, val: u64) -> Self {
        let mut bv = Self::zeros(len);
        if !bv.words.is_empty() {
            bv.words[0] = val;
            bv.mask_tail();
        }
        bv
    }

    #[inline]
    fn mask_tail(&mut self) {
        let rem = self.len % 64;
        if rem != 0 {
            if let Some(last) = self.words.last_mut() {
                *last &= (1u64 << rem) - 1;
            }
        }
    }

    #[inline]
    pub fn len(&self) -> usize {
        self.len
    }

    #[inline]
    pub fn is_empty(&self) -> bool {
        self.len == 0
    }

    #[inline]
    pub fn words(&self) -> &[u64] {
        &self.words
    }

    #[inline]
    pub fn get(&self, idx: usize) -> bool {
        assert!(idx < self.len);
        ((self.words[idx >> 6] >> (idx & 63)) & 1) != 0
    }

    #[inline]
    pub fn set(&mut self, idx: usize, val: bool) {
        assert!(idx < self.len);
        if val {
            self.words[idx >> 6] |= 1u64 << (idx & 63);
        } else {
            self.words[idx >> 6] &= !(1u64 << (idx & 63));
        }
    }

    #[inline]
    pub fn toggle(&mut self, idx: usize) {
        assert!(idx < self.len);
        self.words[idx >> 6] ^= 1u64 << (idx & 63);
    }

    pub fn weight(&self) -> usize {
        self.words.iter().map(|w| w.count_ones() as usize).sum()
    }

    pub fn is_zero(&self) -> bool {
        self.words.iter().all(|&w| w == 0)
    }

    pub fn xor_assign(&mut self, other: &Self) {
        assert_eq!(self.len, other.len);
        for (a, &b) in self.words.iter_mut().zip(other.words.iter()) {
            *a ^= b;
        }
        self.mask_tail();
    }

    pub fn xor_with(&self, other: &Self) -> Self {
        assert_eq!(self.len, other.len);
        let words = self
            .words
            .iter()
            .zip(other.words.iter())
            .map(|(&a, &b)| a ^ b)
            .collect();
        let mut out = Self {
            len: self.len,
            words,
        };
        out.mask_tail();
        out
    }

    /// Bit-sliced inner product modulo 2: `XOR_{i=0}^{n-1} (self[i] & other[i])`.
    pub fn ip2(&self, other: &Self) -> bool {
        assert_eq!(self.len, other.len);
        let mut parity: u32 = 0;
        for (&a, &b) in self.words.iter().zip(other.words.iter()) {
            parity ^= (a & b).count_ones() & 1;
        }
        parity != 0
    }

    pub fn active_indices(&self) -> Vec<usize> {
        let mut out = Vec::with_capacity(self.weight());
        for (w_idx, &word) in self.words.iter().enumerate() {
            let mut w = word;
            while w != 0 {
                let bit = w.trailing_zeros() as usize;
                let idx = (w_idx << 6) + bit;
                if idx < self.len {
                    out.push(idx);
                }
                w &= w - 1;
            }
        }
        out
    }
}

/// Bit-sliced `GF(2)` inner product `<a, b> mod 2` for `u64` bitmasks.
#[inline]
pub fn gf2_dot(a: u64, b: u64) -> u8 {
    ((a & b).count_ones() & 1) as u8
}

/// Exact `GF(2)` inner product `u . v mod 2` for `bool` slices.
#[inline]
pub fn gf2_dot_slice(u: &[bool], v: &[bool]) -> bool {
    debug_assert_eq!(u.len(), v.len());
    let mut acc = false;
    for (&a, &b) in u.iter().zip(v.iter()) {
        acc ^= a && b;
    }
    acc
}

/// Row-bitmask matrix-vector product `M * x` over `GF(2)` (`rows.len() <= 64`).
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

/// Transpose of a `rows.len() x cols` row-bitmask matrix over `GF(2)`.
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

/// Invert an `n x n` row-bitmask matrix over `GF(2)` (`n <= 64`), returning `None` if singular.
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

/// Sample a uniformly random invertible `n x n` matrix in `GL(n, F_2)` (`n <= 64`).
pub fn gf2_random_invertible(n: usize, rng: &mut SplitMix64) -> Vec<u64> {
    loop {
        let mat: Vec<u64> = (0..n).map(|_| rng.next_mask(n)).collect();
        if gf2_invert(&mat).is_some() {
            return mat;
        }
    }
}

/// Invertible `m x m` matrix `A in GL(m, F_2)` paired with its exact inverse `A^{-1}` and
/// inverse-transpose `A^{-T}` (stored as `u64` row bitmasks).
#[derive(Clone, Debug)]
pub struct GlMatrixF2 {
    pub m: usize,
    pub rows_a: Vec<u64>,
    pub rows_a_inv: Vec<u64>,
    pub rows_a_inv_t: Vec<u64>,
}

impl GlMatrixF2 {
    pub fn sample_random(m: usize, rng: &mut SplitMix64) -> Self {
        assert!((1..=64).contains(&m));
        let rows_a = gf2_random_invertible(m, rng);
        let rows_a_inv = gf2_invert(&rows_a).expect("gf2_random_invertible must be invertible");
        let rows_a_inv_t = gf2_transpose(&rows_a_inv, m);
        Self {
            m,
            rows_a,
            rows_a_inv,
            rows_a_inv_t,
        }
    }

    #[inline]
    pub fn apply_rows(rows: &[u64], x: usize) -> usize {
        gf2_mat_vec(rows, x as u64) as usize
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

/// Multiplicative inverse `x^{2^m - 2}` in `GF(2^m)` (returns `0` when `x == 0`).
#[inline]
pub fn gf2m_inv(x: u64, m: usize, mod_poly: u64) -> u64 {
    if x == 0 {
        0
    } else {
        gf2m_pow(x, (1u64 << m) - 2, m, mod_poly)
    }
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
// Unified Matrix-Free Kloosterman Unitary Family on GF(2^n)
// ============================================================================

/// Diagonal phase modulation family for `W = H^{\otimes n} D_phi U_inv H^{\otimes n}`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PhaseModulation {
    /// Pure linear trace phase `Tr(alpha * x)`.
    PureTrace { alpha: u64 },
    /// Canonical Maiorana-McFarland quadratic bent phase `<x_lo, x_hi> ^ Tr(linear_alpha * x)` on even `n`.
    BentModulated { linear_alpha: u64 },
    /// Rotated semi-bent quadratic phase `sum_{i=0}^{(n-3)/2} x_{2i+rot} x_{2i+1+rot} ^ Tr(alpha * x)` on odd `n`.
    SemiBent { alpha: u64, rot: usize },
    /// Cubic-monomial trace phase `Tr(alpha * x^3 + beta * x)` (algebraic degree 2, rotating radical `alpha^{-1}`).
    CubicTrace { alpha: u64, beta: u64 },
    /// Degree-3 Boolean phase `Tr(alpha * x^7 + beta * x)`.
    Deg3Trace { alpha: u64, beta: u64 },
    /// Combined semi-bent + cubic trace `q_{sb, rot}(x) ^ Tr(alpha * x^3)` on odd `n`.
    SemiBentCubic { alpha: u64, rot: usize },
    /// Pure Hadamard Clifford baseline `H^{\otimes n}` (no inversion or nonlinear phase).
    CliffordHadamard,
    /// Product Clifford `H^{\otimes (n-1)} \otimes I_1`.
    CliffordHadamardTensorI,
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

/// Matrix-free real orthogonal Kloosterman scrambler on `n` qubits (`dim = 2^n`).
#[derive(Clone, Debug)]
pub struct KloostermanUnitary {
    pub n: usize,
    pub dim: usize,
    pub mod_poly: u64,
    pub kind: PhaseModulation,
    pub inv_table: Vec<usize>,
    pub phase_signs: Vec<f64>,
    pub trace_shift_u: Option<usize>,
}

impl KloostermanUnitary {
    /// Builds a Kloosterman (or Clifford baseline) real orthogonal scrambler on `n` qubits.
    pub fn build(n: usize, kind: PhaseModulation) -> Self {
        assert!((4..=14).contains(&n), "unsupported Kloosterman dimension n = {n}");
        let dim = 1usize << n;
        let mod_poly = gf2m_prim_poly(n);
        let inv_exp = (1u64 << n) - 2;

        let mut inv_table = vec![0usize; dim];
        for x in 1..dim {
            inv_table[x] = gf2m_pow(x as u64, inv_exp, n, mod_poly) as usize;
        }

        let mut phase_signs = vec![1.0f64; dim];
        let mut trace_shift_u = None;

        match kind {
            PhaseModulation::PureTrace { alpha } => {
                for x in 0..dim {
                    if gf2m_trace(gf2m_mul(alpha, x as u64, n, mod_poly), n, mod_poly) != 0 {
                        phase_signs[x] = -1.0;
                    }
                }
                let mut t_alpha = 0usize;
                for bit in 0..n {
                    if gf2m_trace(gf2m_mul(alpha, 1u64 << bit, n, mod_poly), n, mod_poly) != 0 {
                        t_alpha |= 1usize << bit;
                    }
                }
                trace_shift_u = Some(t_alpha);
            }
            PhaseModulation::BentModulated { linear_alpha } => {
                assert!(n.is_multiple_of(2), "BentModulated requires even dimension n");
                let half = n / 2;
                let half_mask = (1u64 << half) - 1;
                for x in 0..dim {
                    let xu = x as u64;
                    let q = gf2_dot(xu & half_mask, xu >> half);
                    let lin = if linear_alpha == 0 {
                        0
                    } else {
                        gf2m_trace(gf2m_mul(linear_alpha, xu, n, mod_poly), n, mod_poly)
                    };
                    if (q ^ lin) != 0 {
                        phase_signs[x] = -1.0;
                    }
                }
            }
            PhaseModulation::SemiBent { alpha, rot } => {
                assert!(n % 2 == 1, "SemiBent requires odd dimension n");
                for x in 0..dim {
                    let xu = x as u64;
                    let q = eval_semi_bent_odd(n, rot, xu);
                    let lin = if alpha == 0 {
                        0
                    } else {
                        gf2m_trace(gf2m_mul(alpha, xu, n, mod_poly), n, mod_poly)
                    };
                    if (q ^ lin) != 0 {
                        phase_signs[x] = -1.0;
                    }
                }
            }
            PhaseModulation::CubicTrace { alpha, beta } => {
                for x in 0..dim {
                    let xu = x as u64;
                    let x2 = gf2m_mul(xu, xu, n, mod_poly);
                    let x3 = gf2m_mul(x2, xu, n, mod_poly);
                    let c_bit = gf2m_trace(gf2m_mul(alpha, x3, n, mod_poly), n, mod_poly);
                    let l_bit = if beta == 0 {
                        0
                    } else {
                        gf2m_trace(gf2m_mul(beta, xu, n, mod_poly), n, mod_poly)
                    };
                    if (c_bit ^ l_bit) != 0 {
                        phase_signs[x] = -1.0;
                    }
                }
            }
            PhaseModulation::Deg3Trace { alpha, beta } => {
                for x in 0..dim {
                    let xu = x as u64;
                    let x7 = gf2m_pow(xu, 7, n, mod_poly);
                    let d_bit = gf2m_trace(gf2m_mul(alpha, x7, n, mod_poly), n, mod_poly);
                    let l_bit = if beta == 0 {
                        0
                    } else {
                        gf2m_trace(gf2m_mul(beta, xu, n, mod_poly), n, mod_poly)
                    };
                    if (d_bit ^ l_bit) != 0 {
                        phase_signs[x] = -1.0;
                    }
                }
            }
            PhaseModulation::SemiBentCubic { alpha, rot } => {
                assert!(n % 2 == 1, "SemiBentCubic requires odd dimension n");
                for x in 0..dim {
                    let xu = x as u64;
                    let q = eval_semi_bent_odd(n, rot, xu);
                    let x3 = gf2m_pow(xu, 3, n, mod_poly);
                    let c_bit = gf2m_trace(gf2m_mul(alpha, x3, n, mod_poly), n, mod_poly);
                    if (q ^ c_bit) != 0 {
                        phase_signs[x] = -1.0;
                    }
                }
            }
            PhaseModulation::CliffordHadamard | PhaseModulation::CliffordHadamardTensorI => {}
        }

        Self {
            n,
            dim,
            mod_poly,
            kind,
            inv_table,
            phase_signs,
            trace_shift_u,
        }
    }

    /// Pure linear-trace Kloosterman unitary `W_alpha = H^n D_{Tr(alpha x)} U_inv H^n` (`alpha != 0`).
    pub fn pure(n: usize, alpha: u64) -> Self {
        assert!(alpha != 0 && alpha < (1u64 << n));
        Self::build(n, PhaseModulation::PureTrace { alpha })
    }

    /// Bent-modulated Kloosterman unitary `W_bent = H^n D_q U_inv H^n` on even `n` qubits.
    pub fn bent_modulated(n: usize, linear_alpha: u64) -> Self {
        Self::build(n, PhaseModulation::BentModulated { linear_alpha })
    }

    /// Applies `v -> W v` in `O(n 2^n)` operations.
    pub fn apply(&self, input: &[f64], out: &mut [f64]) {
        debug_assert_eq!(input.len(), self.dim);
        debug_assert_eq!(out.len(), self.dim);
        match self.kind {
            PhaseModulation::CliffordHadamard => {
                out.copy_from_slice(input);
                fwht_f64_normalized(out);
            }
            PhaseModulation::CliffordHadamardTensorI => {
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

    /// Applies `v -> W^T v` in `O(n 2^n)` operations.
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

    /// Materializes the dense `dim x dim` matrix `W[u * dim + v] = <u | W | v>` (for small `n <= 8`).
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

    /// Computes largest singular value `||Pi_B W Pi_B||_op` and corresponding right singular
    /// vector `v` (supported on `B`) via matrix-free symmetric Lanczos on `Pi_B W^T Pi_B W Pi_B`.
    pub fn principal_op_norm_and_vec(&self, mask_b: &[bool], iters: usize) -> (f64, Vec<f64>) {
        debug_assert_eq!(mask_b.len(), self.dim);
        let b_indices: Vec<usize> = (0..self.dim).filter(|&i| mask_b[i]).collect();
        if b_indices.is_empty() {
            return (0.0, vec![0.0; self.dim]);
        }
        let m_steps = iters.min(b_indices.len()).max(1);

        let mut q_prev = vec![0.0f64; self.dim];
        let mut q_cur = vec![0.0f64; self.dim];
        let mut rng = SplitMix64::new(0x51a7_c0de_u64 ^ (b_indices.len() as u64));
        for &idx in &b_indices {
            let r = rng.next_f64() - 0.5;
            q_cur[idx] = r + 0.13;
        }
        let n0 = vec_norm(&q_cur);
        for &idx in &b_indices {
            q_cur[idx] /= n0;
        }

        let mut basis: Vec<Vec<f64>> = Vec::with_capacity(m_steps);
        let mut alphas = Vec::with_capacity(m_steps);
        let mut betas = Vec::with_capacity(m_steps);
        let mut w_mid = vec![0.0f64; self.dim];
        let mut w_out = vec![0.0f64; self.dim];

        for step in 0..m_steps {
            basis.push(q_cur.clone());
            self.apply(&q_cur, &mut w_mid);
            for i in 0..self.dim {
                if !mask_b[i] {
                    w_mid[i] = 0.0;
                }
            }
            self.apply_transpose(&w_mid, &mut w_out);
            for i in 0..self.dim {
                if !mask_b[i] {
                    w_out[i] = 0.0;
                }
            }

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
            q_cur = vec![0.0f64; self.dim];
            for &i in &b_indices {
                q_cur[i] = w_out[i] / beta;
            }
        }

        let (max_eig, ritz_coords) = tridiag_max_eigenpair(&alphas, &betas);
        let mut v_ritz = vec![0.0f64; self.dim];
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

    pub fn principal_op_norm(&self, mask_b: &[bool]) -> f64 {
        self.principal_op_norm_and_vec(mask_b, 36).0
    }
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
