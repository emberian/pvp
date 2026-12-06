//! Exact `i128` `Z[sqrt(2)]` arithmetic and `O(m^3)` Hensel/Newton 2-adic DVR
//! Smith Normal Form (`V_{sqrt(2)}(U)`) over `Z[sqrt(2)]_{(sqrt(2))}`.

use std::ops::{Add, Mul, Neg, Sub};

/// Exact element `a + b * sqrt(2)` in the ring of integers `Z[sqrt(2)]`.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub struct ZSqrt2 {
    pub a: i128,
    pub b: i128,
}

impl ZSqrt2 {
    #[inline]
    pub const fn new(a: i128, b: i128) -> Self {
        Self { a, b }
    }

    #[inline]
    pub const fn zero() -> Self {
        Self { a: 0, b: 0 }
    }

    #[inline]
    pub const fn one() -> Self {
        Self { a: 1, b: 0 }
    }

    #[inline]
    pub const fn sqrt2() -> Self {
        Self { a: 0, b: 1 }
    }

    #[inline]
    pub const fn is_zero(self) -> bool {
        self.a == 0 && self.b == 0
    }

    #[inline]
    pub const fn conj(self) -> Self {
        Self {
            a: self.a,
            b: -self.b,
        }
    }

    #[inline]
    pub const fn norm(self) -> i128 {
        self.a * self.a - 2 * self.b * self.b
    }

    /// Exact `(sqrt(2))`-adic valuation `v_{sqrt(2)}(a + b * sqrt(2))`.
    ///
    /// Because `v_{sqrt(2)}(a) = 2 * v_2(a)` is always even and
    /// `v_{sqrt(2)}(b * sqrt(2)) = 2 * v_2(b) + 1` is always odd, the two terms
    /// never share a valuation; returns `u32::MAX` at `(0, 0)`.
    #[inline]
    pub const fn val_sqrt2(self) -> u32 {
        match (self.a == 0, self.b == 0) {
            (true, true) => u32::MAX,
            (false, true) => 2 * self.a.unsigned_abs().trailing_zeros(),
            (true, false) => 2 * self.b.unsigned_abs().trailing_zeros() + 1,
            (false, false) => {
                let va = 2 * self.a.unsigned_abs().trailing_zeros();
                let vb = 2 * self.b.unsigned_abs().trailing_zeros() + 1;
                if va < vb { va } else { vb }
            }
        }
    }

    /// Exact division `(a + b * sqrt(2)) / sqrt(2) = b + (a / 2) * sqrt(2)` when `a` is even.
    #[inline]
    pub const fn div_sqrt2(self) -> Self {
        debug_assert!((self.a & 1) == 0, "div_sqrt2 requires even integer part a");
        Self {
            a: self.b,
            b: self.a / 2,
        }
    }

    /// Exact division by `(sqrt(2))^s` when `val_sqrt2(self) >= s`.
    #[inline]
    pub const fn div_sqrt2_pow(self, s: u32) -> Self {
        let half = s >> 1;
        let a_shifted = self.a >> half;
        let b_shifted = self.b >> half;
        let cur = Self {
            a: a_shifted,
            b: b_shifted,
        };
        if (s & 1) == 1 {
            cur.div_sqrt2()
        } else {
            cur
        }
    }

    #[inline]
    pub fn to_f64(self) -> f64 {
        (self.a as f64) + (self.b as f64) * std::f64::consts::SQRT_2
    }
}

impl Add for ZSqrt2 {
    type Output = Self;
    #[inline]
    fn add(self, rhs: Self) -> Self {
        Self {
            a: self.a + rhs.a,
            b: self.b + rhs.b,
        }
    }
}

impl Sub for ZSqrt2 {
    type Output = Self;
    #[inline]
    fn sub(self, rhs: Self) -> Self {
        Self {
            a: self.a - rhs.a,
            b: self.b - rhs.b,
        }
    }
}

impl Neg for ZSqrt2 {
    type Output = Self;
    #[inline]
    fn neg(self) -> Self {
        Self {
            a: -self.a,
            b: -self.b,
        }
    }
}

impl Mul for ZSqrt2 {
    type Output = Self;
    #[inline]
    fn mul(self, rhs: Self) -> Self {
        Self {
            a: self.a * rhs.a + 2 * self.b * rhs.b,
            b: self.a * rhs.b + self.b * rhs.a,
        }
    }
}

// ============================================================================
// 2-adic Hensel / Newton Ring Z_2[sqrt(2)] / (2^64) = Z[sqrt(2)] / (pi^128)
// ============================================================================

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
struct Z2Sqrt2 {
    a: u64,
    b: u64,
}

#[allow(dead_code)]
impl Z2Sqrt2 {
    #[inline]
    fn from_zsqrt2(x: ZSqrt2) -> Self {
        Self {
            a: (x.a as i64) as u64,
            b: (x.b as i64) as u64,
        }
    }

    #[inline]
    fn val_sqrt2(self) -> u32 {
        match (self.a == 0, self.b == 0) {
            (true, true) => 128,
            (false, true) => 2 * self.a.trailing_zeros(),
            (true, false) => 2 * self.b.trailing_zeros() + 1,
            (false, false) => {
                let va = 2 * self.a.trailing_zeros();
                let vb = 2 * self.b.trailing_zeros() + 1;
                va.min(vb)
            }
        }
    }

    #[inline]
    fn div_sqrt2_pow(self, s: u32) -> Self {
        let q = s >> 1;
        let a = if q >= 64 { 0 } else { self.a >> q };
        let b = if q >= 64 { 0 } else { self.b >> q };
        if (s & 1) == 1 {
            Self { a: b, b: a >> 1 }
        } else {
            Self { a, b }
        }
    }

    #[inline]
    fn mul_mod(self, rhs: Self) -> Self {
        let a = self
            .a
            .wrapping_mul(rhs.a)
            .wrapping_add(2u64.wrapping_mul(self.b.wrapping_mul(rhs.b)));
        let b = self
            .a
            .wrapping_mul(rhs.b)
            .wrapping_add(self.b.wrapping_mul(rhs.a));
        Self { a, b }
    }

    #[inline]
    fn sub_mod(self, rhs: Self) -> Self {
        Self {
            a: self.a.wrapping_sub(rhs.a),
            b: self.b.wrapping_sub(rhs.b),
        }
    }

    /// Exact unit inverse in `Z_2[sqrt(2)] / (2^64)` when `self.a` is odd (`val_sqrt2 == 0`).
    /// Uses `(a + b*sqrt(2))^{-1} = (a - b*sqrt(2)) * (a^2 - 2*b^2)^{-1} mod 2^64`,
    /// where `d = a^2 - 2*b^2` is odd and inverted in 5 quadratic Newton steps.
    #[inline]
    fn inv_unit(self) -> Self {
        debug_assert!((self.a & 1) == 1, "inv_unit requires odd integer part a");
        let d = self
            .a
            .wrapping_mul(self.a)
            .wrapping_sub(2u64.wrapping_mul(self.b.wrapping_mul(self.b)));
        let mut inv = d; // 3 bits accurate since d^2 == 1 (mod 8)
        for _ in 0..5 {
            inv = inv.wrapping_mul(2u64.wrapping_sub(d.wrapping_mul(inv)));
        }
        debug_assert_eq!(d.wrapping_mul(inv), 1);
        Self {
            a: self.a.wrapping_mul(inv),
            b: self.b.wrapping_neg().wrapping_mul(inv),
        }
    }
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
struct Z2Sqrt2Wide {
    a: u128,
    b: u128,
}

impl Z2Sqrt2Wide {
    #[inline]
    fn from_zsqrt2(x: ZSqrt2) -> Self {
        Self {
            a: x.a as u128,
            b: x.b as u128,
        }
    }

    #[inline]
    fn val_sqrt2(self) -> u32 {
        match (self.a == 0, self.b == 0) {
            (true, true) => 256,
            (false, true) => 2 * self.a.trailing_zeros(),
            (true, false) => 2 * self.b.trailing_zeros() + 1,
            (false, false) => {
                let va = 2 * self.a.trailing_zeros();
                let vb = 2 * self.b.trailing_zeros() + 1;
                va.min(vb)
            }
        }
    }

    #[inline]
    fn div_sqrt2_pow(self, s: u32) -> Self {
        let q = s >> 1;
        let a = if q >= 128 { 0 } else { self.a >> q };
        let b = if q >= 128 { 0 } else { self.b >> q };
        if (s & 1) == 1 {
            Self { a: b, b: a >> 1 }
        } else {
            Self { a, b }
        }
    }

    #[inline]
    fn mul_mod(self, rhs: Self) -> Self {
        let a = self
            .a
            .wrapping_mul(rhs.a)
            .wrapping_add(2u128.wrapping_mul(self.b.wrapping_mul(rhs.b)));
        let b = self
            .a
            .wrapping_mul(rhs.b)
            .wrapping_add(self.b.wrapping_mul(rhs.a));
        Self { a, b }
    }

    #[inline]
    fn sub_mod(self, rhs: Self) -> Self {
        Self {
            a: self.a.wrapping_sub(rhs.a),
            b: self.b.wrapping_sub(rhs.b),
        }
    }

    #[inline]
    fn inv_unit(self) -> Self {
        debug_assert!((self.a & 1) == 1, "inv_unit requires odd integer part a");
        let d = self
            .a
            .wrapping_mul(self.a)
            .wrapping_sub(2u128.wrapping_mul(self.b.wrapping_mul(self.b)));
        let mut inv = d;
        for _ in 0..6 {
            inv = inv.wrapping_mul(2u128.wrapping_sub(d.wrapping_mul(inv)));
        }
        debug_assert_eq!(d.wrapping_mul(inv), 1);
        Self {
            a: self.a.wrapping_mul(inv),
            b: self.b.wrapping_neg().wrapping_mul(inv),
        }
    }
}

// ============================================================================
// Exact Dyadic Matrix M = 2^{-k} * entries over Z[1/sqrt(2)]
// ============================================================================

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DyadicMatrix {
    pub rows: usize,
    pub cols: usize,
    pub k: u32,
    pub entries: Vec<ZSqrt2>,
}

impl DyadicMatrix {
    pub fn new(rows: usize, cols: usize, k: u32, entries: Vec<ZSqrt2>) -> Self {
        assert_eq!(entries.len(), rows * cols);
        let mut m = Self {
            rows,
            cols,
            k,
            entries,
        };
        m.canonicalize();
        m
    }

    pub fn canonicalize(&mut self) {
        if self.entries.iter().all(|x| x.is_zero()) {
            self.k = 0;
            return;
        }
        while self.k > 0
            && self
                .entries
                .iter()
                .all(|x| ((x.a & 1) == 0) && ((x.b & 1) == 0))
        {
            for x in &mut self.entries {
                x.a >>= 1;
                x.b >>= 1;
            }
            self.k -= 1;
        }
    }

    #[inline]
    pub fn get(&self, r: usize, c: usize) -> ZSqrt2 {
        self.entries[r * self.cols + c]
    }

    #[inline]
    pub fn set(&mut self, r: usize, c: usize, val: ZSqrt2) {
        self.entries[r * self.cols + c] = val;
    }

    pub fn zeros(rows: usize, cols: usize) -> Self {
        Self {
            rows,
            cols,
            k: 0,
            entries: vec![ZSqrt2::zero(); rows * cols],
        }
    }

    pub fn eye(n: usize) -> Self {
        let mut m = Self::zeros(n, n);
        for i in 0..n {
            m.set(i, i, ZSqrt2::one());
        }
        m
    }

    /// `H_2 = (1 / sqrt(2)) [[1, 1], [1, -1]] = (1 / 2) [[sqrt(2), sqrt(2)], [sqrt(2), -sqrt(2)]]`.
    pub fn hadamard_2() -> Self {
        let s = ZSqrt2::sqrt2();
        Self::new(2, 2, 1, vec![s, s, s, -s])
    }

    /// Direct sum `H_2^{oplus count}` of size `2 * count`.
    pub fn hadamard_direct_sum(count: usize) -> Self {
        let h2 = Self::hadamard_2();
        let mut out = Self::zeros(0, 0);
        for _ in 0..count {
            out = out.direct_sum(&h2);
        }
        out
    }

    /// Tensor power `H_2^{otimes n}` of size `2^n x 2^n`.
    pub fn hadamard_kron_n(n: usize) -> Self {
        let h2 = Self::hadamard_2();
        let mut out = Self::eye(1);
        for _ in 0..n {
            out = out.kron(&h2);
        }
        out
    }

    /// Canonical 3D dyadic orthogonal matrix `U_3`:
    /// `[[0, 1/sqrt(2), 1/sqrt(2)], [1/sqrt(2), -1/2, 1/2], [1/sqrt(2), 1/2, -1/2]]`.
    pub fn u3_canonical() -> Self {
        let z = ZSqrt2::zero();
        let s = ZSqrt2::sqrt2();
        let p = ZSqrt2::one();
        let m = -ZSqrt2::one();
        Self::new(3, 3, 1, vec![z, s, s, s, m, p, s, p, m])
    }

    /// Exact dyadic Householder reflection `I_m - (2 / ||w||^2) w w^T` when `||w||^2 = 2^s`.
    pub fn householder_pow2(w: &[i128]) -> Self {
        let m = w.len();
        let norm_sq: i128 = w.iter().map(|&x| x * x).sum();
        assert!(
            norm_sq > 0 && (norm_sq & (norm_sq - 1)) == 0,
            "householder_pow2 requires ||w||^2 to be a positive power of 2"
        );
        let s = norm_sq.unsigned_abs().trailing_zeros();
        // 2 / 2^s = 1 / 2^{s - 1} (or *2 when s == 0)
        if s == 0 {
            let mut entries = vec![ZSqrt2::zero(); m * m];
            for i in 0..m {
                for j in 0..m {
                    let diag = if i == j { 1 } else { 0 };
                    entries[i * m + j] = ZSqrt2::new(diag - 2 * w[i] * w[j], 0);
                }
            }
            return Self::new(m, m, 0, entries);
        }
        let k = s - 1;
        let scale_diag = 1i128 << k;
        let mut entries = vec![ZSqrt2::zero(); m * m];
        for i in 0..m {
            for j in 0..m {
                let diag = if i == j { scale_diag } else { 0 };
                entries[i * m + j] = ZSqrt2::new(diag - w[i] * w[j], 0);
            }
        }
        Self::new(m, m, k, entries)
    }

    /// Householder camouflage parent `U_17 = I_17 - (1/16) w w^T` with `w = [4, 1, ..., 1]` (`||w||^2 = 32`).
    /// Contracting wire 0 with `-1` yields `V_16 = I_16 - (1/8) J_16`.
    pub fn u17_householder() -> Self {
        let mut w = vec![1i128; 17];
        w[0] = 4;
        Self::householder_pow2(&w)
    }

    /// Householder target `V_16 = I_16 - (1/8) J_16` (`w = [1; 16]`, `||w||^2 = 16`).
    pub fn v16_householder() -> Self {
        let w = vec![1i128; 16];
        Self::householder_pow2(&w)
    }

    pub fn transpose(&self) -> Self {
        let mut entries = vec![ZSqrt2::zero(); self.rows * self.cols];
        for r in 0..self.rows {
            for c in 0..self.cols {
                entries[c * self.rows + r] = self.get(r, c);
            }
        }
        Self {
            rows: self.cols,
            cols: self.rows,
            k: self.k,
            entries,
        }
    }

    pub fn matmul(&self, rhs: &Self) -> Self {
        assert_eq!(self.cols, rhs.rows);
        let mut entries = vec![ZSqrt2::zero(); self.rows * rhs.cols];
        for i in 0..self.rows {
            for p in 0..self.cols {
                let x = self.get(i, p);
                if x.is_zero() {
                    continue;
                }
                let rhs_row = &rhs.entries[p * rhs.cols..(p + 1) * rhs.cols];
                let out_row = &mut entries[i * rhs.cols..(i + 1) * rhs.cols];
                for j in 0..rhs.cols {
                    out_row[j] = out_row[j] + x * rhs_row[j];
                }
            }
        }
        Self::new(self.rows, rhs.cols, self.k + rhs.k, entries)
    }

    pub fn direct_sum(&self, rhs: &Self) -> Self {
        let k = self.k.max(rhs.k);
        let s1 = 1i128 << (k - self.k);
        let s2 = 1i128 << (k - rhs.k);
        let rows = self.rows + rhs.rows;
        let cols = self.cols + rhs.cols;
        let mut entries = vec![ZSqrt2::zero(); rows * cols];
        for r in 0..self.rows {
            for c in 0..self.cols {
                let v = self.get(r, c);
                entries[r * cols + c] = ZSqrt2::new(v.a * s1, v.b * s1);
            }
        }
        for r in 0..rhs.rows {
            for c in 0..rhs.cols {
                let v = rhs.get(r, c);
                entries[(self.rows + r) * cols + (self.cols + c)] = ZSqrt2::new(v.a * s2, v.b * s2);
            }
        }
        Self::new(rows, cols, k, entries)
    }

    pub fn kron(&self, rhs: &Self) -> Self {
        let rows = self.rows * rhs.rows;
        let cols = self.cols * rhs.cols;
        let mut entries = vec![ZSqrt2::zero(); rows * cols];
        for r1 in 0..self.rows {
            for c1 in 0..self.cols {
                let x = self.get(r1, c1);
                if x.is_zero() {
                    continue;
                }
                for r2 in 0..rhs.rows {
                    for c2 in 0..rhs.cols {
                        entries[(r1 * rhs.rows + r2) * cols + (c1 * rhs.cols + c2)] =
                            x * rhs.get(r2, c2);
                    }
                }
            }
        }
        Self::new(rows, cols, self.k + rhs.k, entries)
    }

    /// Smallest denominator exponent of `sqrt(2)` across all entries.
    pub fn sde(&self) -> u32 {
        if self.k == 0 {
            return 0;
        }
        let min_val = self
            .entries
            .iter()
            .map(|x| x.val_sqrt2())
            .min()
            .unwrap_or(u32::MAX);
        (2 * self.k).saturating_sub(min_val)
    }

    pub fn is_orthogonal(&self) -> bool {
        if self.rows != self.cols {
            return false;
        }
        self.transpose().matmul(self) == Self::eye(self.rows)
    }

    /// Apply a 2-wire Hadamard `(1/sqrt(2))[[1, 1], [1, -1]]` on wires `(i, j)` from the left in `O(rows * cols)`.
    pub fn apply_left_h2(&mut self, i: usize, j: usize) {
        assert!(i < self.rows && j < self.rows && i != j);
        let s = ZSqrt2::sqrt2();
        for r in 0..self.rows {
            if r != i && r != j {
                for c in 0..self.cols {
                    let v = self.get(r, c);
                    self.set(r, c, ZSqrt2::new(v.a << 1, v.b << 1));
                }
            }
        }
        for c in 0..self.cols {
            let xi = self.get(i, c);
            let xj = self.get(j, c);
            self.set(i, c, s * (xi + xj));
            self.set(j, c, s * (xi - xj));
        }
        self.k += 1;
        self.canonicalize();
    }

    pub fn swap_rows(&mut self, i: usize, j: usize) {
        if i == j {
            return;
        }
        for c in 0..self.cols {
            let a = i * self.cols + c;
            let b = j * self.cols + c;
            self.entries.swap(a, b);
        }
    }

    pub fn negate_row(&mut self, i: usize) {
        for c in 0..self.cols {
            let v = self.get(i, c);
            self.set(i, c, -v);
        }
    }

    /// Causal 1-wire FinGoI contraction on wire `0` with feedback `sign in {-1, 0, +1}`:
    /// requires `U[0, 0] == 0` (when `sign != 0`), returning `V = W + sign * c * r^T` of size `(m-1) x (m-1)`.
    pub fn contract_wire0_causal(&self, sign: i8) -> Self {
        assert_eq!(self.rows, self.cols);
        assert!(self.rows >= 2);
        if sign != 0 {
            assert!(
                self.get(0, 0).is_zero(),
                "causal 1-wire contraction requires U[0, 0] == 0"
            );
        }
        let n = self.rows - 1;
        if sign == 0 {
            let mut entries = Vec::with_capacity(n * n);
            for r in 1..self.rows {
                for c in 1..self.cols {
                    entries.push(self.get(r, c));
                }
            }
            return Self::new(n, n, self.k, entries);
        }
        // V = 2^{-k} W + sign * 2^{-2k} c * r^T = 2^{-2k} (2^k W + sign * c * r^T)
        let scale = 1i128 << self.k;
        let sgn = sign as i128;
        let mut entries = vec![ZSqrt2::zero(); n * n];
        for i in 0..n {
            let ci = self.get(i + 1, 0);
            for j in 0..n {
                let rj = self.get(0, j + 1);
                let wij = self.get(i + 1, j + 1);
                let prod = ci * rj;
                entries[i * n + j] = ZSqrt2::new(
                    wij.a * scale + sgn * prod.a,
                    wij.b * scale + sgn * prod.b,
                );
            }
        }
        Self::new(n, n, 2 * self.k, entries)
    }

    pub fn to_f64_vec(&self) -> Vec<f64> {
        let scale = 2.0f64.powi(-(self.k as i32));
        self.entries.iter().map(|x| x.to_f64() * scale).collect()
    }
}

// ============================================================================
// O(m^3) DVR Smith Normal Form & Bruhat-Tits Monotone V_{sqrt(2)}(U)
// ============================================================================

/// Compute sorted Bruhat-Tits `(sqrt(2))`-adic invariant valuations `(e_1 <= ... <= e_r)`
/// of `U` in `O(m^3)` time using Hensel/Newton modular arithmetic in `Z_2[sqrt(2)]`.
pub fn dvr_invariant_valuations(mat: &DyadicMatrix) -> Vec<i32> {
    if mat.k < 30 {
        dvr_invariant_valuations_u64(mat)
    } else {
        dvr_invariant_valuations_u128(mat)
    }
}

fn dvr_invariant_valuations_u64(mat: &DyadicMatrix) -> Vec<i32> {
    let rows = mat.rows;
    let cols = mat.cols;
    let rank_max = rows.min(cols);
    let mut valuations = Vec::with_capacity(rank_max);
    dvr_eliminate_u64(mat, false, |v_shift| valuations.push(v_shift));
    valuations.sort_unstable();
    valuations
}

#[inline]
fn dvr_eliminate_u64<F: FnMut(i32)>(mat: &DyadicMatrix, stop_at_nonneg: bool, mut on_pivot: F) {
    let rows = mat.rows;
    let cols = mat.cols;
    let rank_max = rows.min(cols);
    let len = rows * cols;
    let mut stack_a = [0u64; 1024];
    let mut stack_b = [0u64; 1024];
    let mut heap_a = Vec::new();
    let mut heap_b = Vec::new();
    let (work_a, work_b): (&mut [u64], &mut [u64]) = if len <= 1024 {
        (&mut stack_a[..len], &mut stack_b[..len])
    } else {
        heap_a.resize(len, 0);
        heap_b.resize(len, 0);
        (&mut heap_a[..], &mut heap_b[..])
    };

    for (idx, x) in mat.entries.iter().enumerate() {
        work_a[idx] = (x.a as i64) as u64;
        work_b[idx] = (x.b as i64) as u64;
    }
    let shift_u32 = 2 * mat.k;
    let shift = shift_u32 as i32;
    let mut min_possible_v = 0u32;

    for p in 0..rank_max {
        let mut best_v = 128u32;
        let mut best_r = p;
        let mut best_c = p;
        'search: for r in p..rows {
            let base = r * cols;
            for c in p..cols {
                let a = work_a[base + c];
                let b = work_b[base + c];
                if (a | b) == 0 {
                    continue;
                }
                let v = if (a & 1) == 1 {
                    0
                } else {
                    Z2Sqrt2 { a, b }.val_sqrt2()
                };
                if v < best_v {
                    best_v = v;
                    best_r = r;
                    best_c = c;
                    if v <= min_possible_v {
                        break 'search;
                    }
                }
            }
        }

        if best_v >= 128 || (stop_at_nonneg && best_v >= shift_u32) {
            break;
        }
        min_possible_v = best_v;
        on_pivot((best_v as i32) - shift);

        if p + 1 == rank_max {
            break;
        }

        if best_r != p {
            for c in p..cols {
                work_a.swap(p * cols + c, best_r * cols + c);
                work_b.swap(p * cols + c, best_r * cols + c);
            }
        }
        if best_c != p {
            for r in p..rows {
                work_a.swap(r * cols + p, r * cols + best_c);
                work_b.swap(r * cols + p, r * cols + best_c);
            }
        }

        let piv = Z2Sqrt2 {
            a: work_a[p * cols + p],
            b: work_b[p * cols + p],
        };
        let inv_piv = piv.div_sqrt2_pow(best_v).inv_unit();

        let split_idx = (p + 1) * cols;
        let (top_a, bot_a) = work_a.split_at_mut(split_idx);
        let (top_b, bot_b) = work_b.split_at_mut(split_idx);
        let piv_row_a = &top_a[p * cols + p + 1..(p + 1) * cols];
        let piv_row_b = &top_b[p * cols + p + 1..(p + 1) * cols];

        for r_off in 0..(rows - p - 1) {
            let row_base = r_off * cols;
            let e_a = bot_a[row_base + p];
            let e_b = bot_b[row_base + p];
            if (e_a | e_b) == 0 {
                continue;
            }
            let factor = Z2Sqrt2 { a: e_a, b: e_b }
                .div_sqrt2_pow(best_v)
                .mul_mod(inv_piv);
            let fa = factor.a;
            let fb = factor.b;
            let fb2 = fb.wrapping_shl(1);
            bot_a[row_base + p] = 0;
            bot_b[row_base + p] = 0;

            let dst_a = &mut bot_a[row_base + p + 1..row_base + cols];
            let dst_b = &mut bot_b[row_base + p + 1..row_base + cols];
            for (((da, db), &pa), &pb) in dst_a
                .iter_mut()
                .zip(dst_b.iter_mut())
                .zip(piv_row_a.iter())
                .zip(piv_row_b.iter())
            {
                let prod_a = fa.wrapping_mul(pa).wrapping_add(fb2.wrapping_mul(pb));
                let prod_b = fa.wrapping_mul(pb).wrapping_add(fb.wrapping_mul(pa));
                *da = da.wrapping_sub(prod_a);
                *db = db.wrapping_sub(prod_b);
            }
        }
    }
}

fn dvr_invariant_valuations_u128(mat: &DyadicMatrix) -> Vec<i32> {
    let rows = mat.rows;
    let cols = mat.cols;
    let rank_max = rows.min(cols);
    let mut work: Vec<Z2Sqrt2Wide> = mat
        .entries
        .iter()
        .copied()
        .map(Z2Sqrt2Wide::from_zsqrt2)
        .collect();
    let mut valuations = Vec::with_capacity(rank_max);
    let shift = 2 * (mat.k as i32);

    for p in 0..rank_max {
        let mut best_v = 256u32;
        let mut best_r = p;
        let mut best_c = p;
        for r in p..rows {
            let row_slice = &work[r * cols..(r + 1) * cols];
            for (offset, entry) in row_slice[p..cols].iter().enumerate() {
                let v = entry.val_sqrt2();
                if v < best_v {
                    best_v = v;
                    best_r = r;
                    best_c = p + offset;
                    if v == 0 {
                        break;
                    }
                }
            }
            if best_v == 0 {
                break;
            }
        }

        if best_v >= 256 {
            break;
        }
        valuations.push((best_v as i32) - shift);

        if best_r != p {
            for c in p..cols {
                work.swap(p * cols + c, best_r * cols + c);
            }
        }
        if best_c != p {
            for r in p..rows {
                work.swap(r * cols + p, r * cols + best_c);
            }
        }

        let piv_unit = work[p * cols + p].div_sqrt2_pow(best_v);
        let inv_piv = piv_unit.inv_unit();

        let (top, bottom) = work.split_at_mut((p + 1) * cols);
        let piv_row = &top[p * cols..(p + 1) * cols];

        for r_off in 0..(rows - p - 1) {
            let row = &mut bottom[r_off * cols..(r_off + 1) * cols];
            let entry_ip = row[p];
            if entry_ip.a == 0 && entry_ip.b == 0 {
                continue;
            }
            let y_i = entry_ip.div_sqrt2_pow(best_v);
            let factor = y_i.mul_mod(inv_piv);
            row[p] = Z2Sqrt2Wide::default();
            for c in (p + 1)..cols {
                let prod = factor.mul_mod(piv_row[c]);
                row[c] = row[c].sub_mod(prod);
            }
        }
    }

    valuations.sort_unstable();
    valuations
}

/// Bruhat-Tits non-Archimedean monotone `V_{sqrt(2)}(U) = -min_{I, J} v_{sqrt(2)}(det U_{I, J})`
/// `= sum_{e_i < 0} (-e_i)`.
#[inline]
pub fn bruhat_tits_monotone(mat: &DyadicMatrix) -> u32 {
    if mat.k <= 30 {
        dvr_monotone_u32(mat)
    } else if mat.k < 60 {
        let mut sum = 0u32;
        dvr_eliminate_u64(mat, true, |e| {
            if e < 0 {
                sum += (-e) as u32;
            }
        });
        sum
    } else {
        dvr_invariant_valuations_u128(mat)
            .into_iter()
            .filter(|&e| e < 0)
            .map(|e| (-e) as u32)
            .sum()
    }
}

/// Ultra-fast `mod 2^{32}` (`Z_2[sqrt(2)] / (pi^64)`) Hensel/Newton elimination for `V_{sqrt(2)}(U)`.
/// Compiles directly to ARM64 NEON `mul.4s` / `sub.4s` 4-wide vector instructions.
fn dvr_monotone_u32(mat: &DyadicMatrix) -> u32 {
    use std::mem::MaybeUninit;

    #[inline]
    fn val_u32(a: u32, b: u32) -> u32 {
        match (a == 0, b == 0) {
            (true, true) => 64,
            (false, true) => 2 * a.trailing_zeros(),
            (true, false) => 2 * b.trailing_zeros() + 1,
            (false, false) => (2 * a.trailing_zeros()).min(2 * b.trailing_zeros() + 1),
        }
    }

    #[inline]
    fn div_pow_u32(a: u32, b: u32, s: u32) -> (u32, u32) {
        let q = s >> 1;
        let sa = if q >= 32 { 0 } else { a >> q };
        let sb = if q >= 32 { 0 } else { b >> q };
        if (s & 1) == 1 {
            (sb, sa >> 1)
        } else {
            (sa, sb)
        }
    }

    #[inline]
    fn inv_unit_u32(a: u32, b: u32) -> (u32, u32) {
        let d = a
            .wrapping_mul(a)
            .wrapping_sub(2u32.wrapping_mul(b.wrapping_mul(b)));
        let mut inv = d; // 3 bits
        for _ in 0..4 {
            inv = inv.wrapping_mul(2u32.wrapping_sub(d.wrapping_mul(inv)));
        }
        (a.wrapping_mul(inv), b.wrapping_neg().wrapping_mul(inv))
    }

    let rows = mat.rows;
    let cols = mat.cols;
    let rank_max = rows.min(cols);
    let len = rows * cols;
    let shift_u32 = 2 * mat.k;
    if shift_u32 == 0 {
        return 0;
    }

        let mut stack_a = MaybeUninit::<[u32; 1024]>::uninit();
        let mut stack_b = MaybeUninit::<[u32; 1024]>::uninit();
        let mut heap_a = Vec::new();
        let mut heap_b = Vec::new();

        let (work_a, work_b): (&mut [u32], &mut [u32]) = if len <= 1024 {
            let pa = stack_a.as_mut_ptr() as *mut u32;
            let pb = stack_b.as_mut_ptr() as *mut u32;
            for (idx, x) in mat.entries.iter().enumerate() {
                // Safe: idx < len <= 1024
                unsafe {
                    pa.add(idx).write((x.a as i32) as u32);
                    pb.add(idx).write((x.b as i32) as u32);
                }
            }
            unsafe {
                (
                    std::slice::from_raw_parts_mut(pa, len),
                    std::slice::from_raw_parts_mut(pb, len),
                )
            }
        } else {
            heap_a.extend(mat.entries.iter().map(|x| (x.a as i32) as u32));
            heap_b.extend(mat.entries.iter().map(|x| (x.b as i32) as u32));
            (&mut heap_a[..], &mut heap_b[..])
        };

    let mut total_neg = 0u32;
    let mut min_possible_v = 0u32;

    for p in 0..rank_max {
        let mut best_v = 64u32;
        let mut best_r = p;
        let mut best_c = p;
        'search: for r in p..rows {
            let base = r * cols;
            for c in p..cols {
                let a = work_a[base + c];
                let b = work_b[base + c];
                if (a | b) == 0 {
                    continue;
                }
                let v = if (a & 1) == 1 { 0 } else { val_u32(a, b) };
                if v < best_v {
                    best_v = v;
                    best_r = r;
                    best_c = c;
                    if v <= min_possible_v {
                        break 'search;
                    }
                }
            }
        }

        if best_v >= shift_u32 {
            break;
        }
        min_possible_v = best_v;
        total_neg += shift_u32 - best_v;

        if p + 1 == rank_max {
            break;
        }

        if best_r != p {
            for c in p..cols {
                work_a.swap(p * cols + c, best_r * cols + c);
                work_b.swap(p * cols + c, best_r * cols + c);
            }
        }
        if best_c != p {
            for r in p..rows {
                work_a.swap(r * cols + p, r * cols + best_c);
                work_b.swap(r * cols + p, r * cols + best_c);
            }
        }

        let (ua, ub) = div_pow_u32(work_a[p * cols + p], work_b[p * cols + p], best_v);
        let (iva, ivb) = inv_unit_u32(ua, ub);

        let split_idx = (p + 1) * cols;
        let (top_a, bot_a) = work_a.split_at_mut(split_idx);
        let (top_b, bot_b) = work_b.split_at_mut(split_idx);
        let piv_row_a = &top_a[p * cols + p + 1..(p + 1) * cols];
        let piv_row_b = &top_b[p * cols + p + 1..(p + 1) * cols];

        for r_off in 0..(rows - p - 1) {
            let row_base = r_off * cols;
            let e_a = bot_a[row_base + p];
            let e_b = bot_b[row_base + p];
            if (e_a | e_b) == 0 {
                continue;
            }
            let (ya, yb) = div_pow_u32(e_a, e_b, best_v);
            let fa = ya
                .wrapping_mul(iva)
                .wrapping_add(2u32.wrapping_mul(yb.wrapping_mul(ivb)));
            let fb = ya.wrapping_mul(ivb).wrapping_add(yb.wrapping_mul(iva));
            let fb2 = fb.wrapping_shl(1);

            let dst_a = &mut bot_a[row_base + p + 1..row_base + cols];
            let dst_b = &mut bot_b[row_base + p + 1..row_base + cols];
            let rem = dst_a.len();
            assert_eq!(dst_b.len(), rem);
            assert_eq!(piv_row_a.len(), rem);
            assert_eq!(piv_row_b.len(), rem);
            for i in 0..rem {
                let pa = piv_row_a[i];
                let pb = piv_row_b[i];
                dst_a[i] = dst_a[i].wrapping_sub(fa.wrapping_mul(pa).wrapping_add(fb2.wrapping_mul(pb)));
                dst_b[i] = dst_b[i].wrapping_sub(fa.wrapping_mul(pb).wrapping_add(fb.wrapping_mul(pa)));
            }
        }
    }

    total_neg
}

// ============================================================================
// Exact Minor-Determinant Reference (for small matrices m <= 6)
// ============================================================================

fn det_zsqrt2(sub: &[ZSqrt2], r: usize) -> ZSqrt2 {
    match r {
        0 => ZSqrt2::one(),
        1 => sub[0],
        2 => sub[0] * sub[3] - sub[1] * sub[2],
        _ => {
            let mut acc = ZSqrt2::zero();
            let mut minor = vec![ZSqrt2::zero(); (r - 1) * (r - 1)];
            for col in 0..r {
                let top = sub[col];
                if top.is_zero() {
                    continue;
                }
                for i in 1..r {
                    let mut dst_c = 0;
                    for j in 0..r {
                        if j != col {
                            minor[(i - 1) * (r - 1) + dst_c] = sub[i * r + j];
                            dst_c += 1;
                        }
                    }
                }
                let term = top * det_zsqrt2(&minor, r - 1);
                if (col & 1) == 0 {
                    acc = acc + term;
                } else {
                    acc = acc - term;
                }
            }
            acc
        }
    }
}

fn combinations(n: usize, r: usize) -> Vec<Vec<usize>> {
    let mut out = Vec::new();
    let mut cur = Vec::with_capacity(r);
    fn rec(start: usize, n: usize, r: usize, cur: &mut Vec<usize>, out: &mut Vec<Vec<usize>>) {
        if cur.len() == r {
            out.push(cur.clone());
            return;
        }
        for i in start..=(n - (r - cur.len())) {
            cur.push(i);
            rec(i + 1, n, r, cur, out);
            cur.pop();
        }
    }
    if r <= n {
        rec(0, n, r, &mut cur, &mut out);
    }
    out
}

/// Brute-force invariant valuations `e_r = d_r - d_{r-1}` directly from all `C(m, r)^2` minor determinants.
pub fn exact_minor_invariant_valuations(mat: &DyadicMatrix) -> Vec<i32> {
    let rank_max = mat.rows.min(mat.cols);
    let mut prev_d = 0i32;
    let mut out = Vec::with_capacity(rank_max);
    for r in 1..=rank_max {
        let row_sets = combinations(mat.rows, r);
        let col_sets = combinations(mat.cols, r);
        let mut min_val = u32::MAX;
        let mut sub = vec![ZSqrt2::zero(); r * r];
        for rs in &row_sets {
            for cs in &col_sets {
                for (ii, &ri) in rs.iter().enumerate() {
                    for (jj, &cj) in cs.iter().enumerate() {
                        sub[ii * r + jj] = mat.get(ri, cj);
                    }
                }
                let v = det_zsqrt2(&sub, r).val_sqrt2();
                if v < min_val {
                    min_val = v;
                }
            }
        }
        if min_val == u32::MAX {
            break;
        }
        let d_r = (min_val as i32) - (2 * r as i32) * (mat.k as i32);
        out.push(d_r - prev_d);
        prev_d = d_r;
    }
    out
}

// ============================================================================
// Archimedean Functionals H_bs & M_4 and Causal Contraction Counterexamples
// ============================================================================

/// Total bistochastic Shannon entropy `H_bs(U) = -sum_{i,j} U_{ij}^2 ln(U_{ij}^2)` (additive under direct sum).
pub fn hbs_total(mat: &[f64]) -> f64 {
    let mut sum = 0.0;
    for &x in mat {
        let p = x * x;
        if p > 1e-30 {
            sum -= p * p.ln();
        }
    }
    sum
}

/// Normalized bistochastic Shannon entropy `(1 / m) * H_bs(U)`.
pub fn hbs_normalized(mat: &[f64], m: usize) -> f64 {
    hbs_total(mat) / (m as f64)
}

/// Total 4th-moment defect `M_4(U) = m - sum_{i,j} U_{ij}^4` (0 on signed permutations, additive under direct sum).
pub fn m4_total(mat: &[f64], m: usize) -> f64 {
    let sum_p2: f64 = mat.iter().map(|&x| x.powi(4)).sum();
    (m as f64) - sum_p2
}

/// Normalized 4th-moment defect `1 - (1 / m) sum_{i,j} U_{ij}^4`.
pub fn m4_normalized(mat: &[f64], m: usize) -> f64 {
    m4_total(mat, m) / (m as f64)
}

/// Build the exact rational `m = 3 -> 2` counterexample (`V = 1/5[[4,-3],[3,4]], r = 1/25[24,-7]`)
/// where `U = [[0, r^T], [c, W]] in O(3, Q)` contracts via `Ex(U, [+1]) = W + c r^T = V in O(2, Q)`
/// yet BOTH `H_bs(U) < H_bs(V)` and `M_4(U) < M_4(V)` (both total and normalized!).
/// Returns `(u_entries_scaled_by_3125, v_entries_scaled_by_5)`.
pub fn rational_m3_to_m2_counterexample() -> ([i64; 9], [i64; 4]) {
    // V = (1/5) [[4, -3], [3, 4]], r = (1/25) [24, -7]^T
    // c = V r = (1/125) [117, 44]^T
    // W = V - c r^T = (1/3125) [[-308, -1056], [819, 2808]]
    // Scale all entries of U by 5^5 = 3125:
    let r0 = 24 * 125; // 3000
    let r1 = -7 * 125; // -875
    let c0 = 117 * 25; // 2925
    let c1 = 44 * 25; // 1100
    let u_3125 = [0, r0, r1, c0, -308, -1056, c1, 819, 2808];
    let v_5 = [4, -3, 3, 4];
    (u_3125, v_5)
}

/// Build an exact dyadic `m = 4 -> 3` (`sde(U) <= 7`) causal orthogonal counterexample
/// `U = [[0, r^T], [c, W]] in O(4, Z[1/sqrt(2)])` with `Ex(U, [+1]) = V in O(3, Z[1/sqrt(2)])`
/// killing Archimedean `H_bs` and `M_4`.
pub fn dyadic_m4_to_m3_counterexample() -> (DyadicMatrix, DyadicMatrix) {
    let pool = build_o3_candidates();
    let pool_a: Vec<&DyadicMatrix> = pool.iter().filter(|m| m.sde() > 0 && m.sde() <= 5).collect();
    let pool_b: Vec<&DyadicMatrix> = pool.iter().filter(|m| m.sde() > 0 && m.sde() <= 4).collect();
    let perms = [
        [0, 1, 2],
        [0, 2, 1],
        [1, 0, 2],
        [1, 2, 0],
        [2, 0, 1],
        [2, 1, 0],
    ];

    let mut best_norm_pair: Option<(DyadicMatrix, DyadicMatrix)> = None;

    for &a_base in &pool_a {
        for &perm_a in &perms {
            let mut a = DyadicMatrix::zeros(3, 3);
            a.k = a_base.k;
            for r in 0..3 {
                for c in 0..3 {
                    a.set(r, c, a_base.get(r, perm_a[c]));
                }
            }
            let scale_a = 2.0f64.powi(-(a.k as i32));
            let max_c2 = (0..3)
                .map(|i| (a.get(i, 0).to_f64() * scale_a).powi(2))
                .fold(0.0f64, f64::max);
            if max_c2 < 0.70 {
                continue;
            }

            for &b_base in &pool_b {
                if a.sde() + b_base.sde() > 8 {
                    continue;
                }
                for &perm_b in &perms {
                    let mut b = DyadicMatrix::zeros(3, 3);
                    b.k = b_base.k;
                    for r in 0..3 {
                        for c in 0..3 {
                            b.set(r, c, b_base.get(perm_b[r], c));
                        }
                    }
                    let scale_b = 2.0f64.powi(-(b.k as i32));
                    let max_r2 = (0..3)
                        .map(|j| (b.get(0, j).to_f64() * scale_b).powi(2))
                        .fold(0.0f64, f64::max);
                    if max_r2 < 0.70 {
                        continue;
                    }

                    let mut s01 = DyadicMatrix::eye(4);
                    s01.swap_rows(0, 1);
                    let one = DyadicMatrix::eye(1);
                    let u = one.direct_sum(&a).matmul(&s01).matmul(&one.direct_sum(&b));
                    if u.sde() > 7 {
                        continue;
                    }
                    for sign in [1i8, -1i8] {
                        let v = u.contract_wire0_causal(sign);
                        let uf = u.to_f64_vec();
                        let vf = v.to_f64_vec();
                        if hbs_total(&uf) + 1e-6 < hbs_total(&vf)
                            && m4_total(&uf, 4) + 1e-6 < m4_total(&vf, 3)
                        {
                            let mut u_out = u;
                            if sign == -1 {
                                u_out.negate_row(0);
                            }
                            return (u_out, v);
                        }
                        if best_norm_pair.is_none()
                            && hbs_normalized(&uf, 4) + 1e-3 < hbs_normalized(&vf, 3)
                            && m4_normalized(&uf, 4) + 1e-3 < m4_normalized(&vf, 3)
                        {
                            let mut u_out = u.clone();
                            if sign == -1 {
                                u_out.negate_row(0);
                            }
                            best_norm_pair = Some((u_out, v));
                        }
                    }
                }
            }
        }
    }
    best_norm_pair.expect("dyadic m=4->3 counterexample")
}

fn build_o3_candidates() -> Vec<DyadicMatrix> {
    use std::collections::HashSet;
    let mut pool = vec![DyadicMatrix::eye(3)];
    let mut seen: HashSet<(u32, Vec<ZSqrt2>)> = HashSet::new();
    seen.insert((pool[0].k, pool[0].entries.clone()));
    let pairs = [(0usize, 1usize), (1, 2), (0, 2)];
    let mut start = 0;
    for _depth in 0..6 {
        let end = pool.len();
        for idx in start..end {
            let base = pool[idx].clone();
            for &(i, j) in &pairs {
                for flip in [false, true] {
                    let mut m = base.clone();
                    if flip {
                        m.negate_row(j);
                    }
                    m.apply_left_h2(i, j);
                    if m.sde() <= 5 && seen.insert((m.k, m.entries.clone())) {
                        pool.push(m);
                    }
                }
            }
        }
        start = end;
    }
    pool
}

/// Deterministic xorshift64* PRNG (zero external dependencies).
#[derive(Clone, Debug)]
pub struct SplitMix64 {
    state: u64,
}

impl SplitMix64 {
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
    pub fn next_usize(&mut self, bound: usize) -> usize {
        (self.next_u64() % (bound as u64)) as usize
    }
}

/// Generate a random causal orthogonal dyadic conduct `U = (1 (+) A) S_{0,1} (1 (+) B)` of size `m x m`
/// (`U[0, 0] == 0`) and its causal FinGoI contraction `V = W + sign * c r^T` of size `(m-1) x (m-1)`.
pub fn random_causal_dyadic_pair(
    m: usize,
    gates_per_side: usize,
    rng: &mut SplitMix64,
) -> (DyadicMatrix, DyadicMatrix) {
    assert!(m >= 3);
    let n = m - 1;
    let mut a = DyadicMatrix::eye(n);
    let mut b = DyadicMatrix::eye(n);
    for _ in 0..gates_per_side {
        let i = rng.next_usize(n);
        let mut j = rng.next_usize(n - 1);
        if j >= i {
            j += 1;
        }
        a.apply_left_h2(i, j);
        if (rng.next_u64() & 1) == 1 {
            a.negate_row(i);
        }
        let bi = rng.next_usize(n);
        let mut bj = rng.next_usize(n - 1);
        if bj >= bi {
            bj += 1;
        }
        b.apply_left_h2(bi, bj);
        if (rng.next_u64() & 1) == 1 {
            b.swap_rows(bi, bj);
        }
    }
    // Build U = (1 (+) A) S_{0,1} (1 (+) B) directly without O(m^3) matmul:
    // Note S_{0,1} (1 (+) B) has row 0 = [0, B[0, :]], row 1 = [1, 0..0], row k>=2 = [0, B[k-1, :]]!
    // Left-multiplying by (1 (+) A) gives:
    //   U[0, 0] = 0,          U[0, 1..] = B[0, :] * 2^{k_A}
    //   U[1.., 0] = A[:, 0] * 2^{k_B}
    //   U[1.., 1..] = A[:, 1..] * B[1.., :]
    let k_tot = a.k + b.k;
    let scale_a = 1i128 << a.k;
    let scale_b = 1i128 << b.k;
    let mut u_entries = vec![ZSqrt2::zero(); m * m];
    for j in 0..n {
        let b0j = b.get(0, j);
        u_entries[1 + j] = ZSqrt2::new(b0j.a * scale_a, b0j.b * scale_a);
    }
    for i in 0..n {
        let ai0 = a.get(i, 0);
        u_entries[(1 + i) * m] = ZSqrt2::new(ai0.a * scale_b, ai0.b * scale_b);
    }
    for i in 0..n {
        for p in 1..n {
            let aip = a.get(i, p);
            if aip.is_zero() {
                continue;
            }
            for j in 0..n {
                let idx = (1 + i) * m + (1 + j);
                u_entries[idx] = u_entries[idx] + aip * b.get(p, j);
            }
        }
    }
    let u = DyadicMatrix::new(m, m, k_tot, u_entries);

    // Contract wire 0 with sign in {+1, -1}: V = A * diag(sign, 1, ..., 1) * B
    let sign_neg = (rng.next_u64() & 1) == 1;
    let mut a_mod = a;
    if sign_neg {
        for i in 0..n {
            let v = a_mod.get(i, 0);
            a_mod.set(i, 0, -v);
        }
    }
    let v = a_mod.matmul(&b);
    (u, v)
}
