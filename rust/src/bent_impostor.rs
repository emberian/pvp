//! `u64`-sliced `m = 2, 4, 6` (`N = 4, 16, 64` -> `2N = 128` coordinates, `10,668,000` 4-tuples)
//! cubic-bent Walsh discrepancy scanner and exact `u128` / golden-ring `Z[phi]` `k`-design
//! Impostor Hierarchy (`k = 1` `B_{2^n}`, `k = 2` `Cl_m(3)`, `k = 3` `Cl_n(2)`, `k = 5` `2I < SU(2)`).

use crate::dvr_snf::SplitMix64;

// ============================================================================
// Part 1: GL-Masked + Affine-Masked Cubic-Bent Sampler & u64 Walsh Scanner
// ============================================================================

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BentNoMode {
    /// Independent masked cubic-bent function `g_NO` (`Phi(f, g_NO) ~ 0`).
    Independent,
    /// Anti-dual function `g_NO = 1 ^ g_YES` (`Phi(f, g_NO) == -1.0`).
    AntiDual,
}

#[derive(Clone, Copy, Debug)]
pub struct WalshDiscrepancyProfile {
    pub m: usize,
    pub n_coords: usize,
    pub num_samples: usize,
    pub delta_1: f64,
    pub delta_2: f64,
    pub delta_3: f64,
    pub delta_4: f64,
}

/// Exact analytical population Walsh discrepancies `max_{|S|+|T|=w} |E_YES[F^S G^T] - E_NO[F^S G^T]|`
/// for the `GL(m, F_2)` + affine-masked bent ensemble on `m` even bits (`N = 2^m`).
///
/// By Parseval / Gowers `U^2` identity (`||f_0||_{U^2}^4 = 2^{-m}` for EVERY bent function of ANY degree),
/// `alpha_m = E_{u,v indep, w}[(-1)^{D_u D_v f_0(w)}] = -1 / (2^{m-1} - 1)` identically:
/// - `Independent` NO: `Delta_1 = 0`, `Delta_2 = 2^{-m/2}`, `Delta_3 = 0`, `Delta_4 = 1 / (2^{m-1} - 1)`.
/// - `AntiDual` NO:    `Delta_1 = 0`, `Delta_2 = 2 * 2^{-m/2}`, `Delta_3 = 0`, `Delta_4 = 2 / (2^{m/2} * (2^{m-1} - 1))`.
pub fn exact_population_walsh_discrepancies(m: usize, mode: BentNoMode) -> WalshDiscrepancyProfile {
    assert!(m >= 2 && m.is_multiple_of(2));
    let n_half = 2.0f64.powi(-((m / 2) as i32));
    let denom = ((1u64 << (m - 1)) - 1) as f64;
    let (d2, d4) = match mode {
        BentNoMode::Independent => (n_half, 1.0 / denom),
        BentNoMode::AntiDual => (2.0 * n_half, (2.0 * n_half) / denom),
    };
    WalshDiscrepancyProfile {
        m,
        n_coords: 2 << m,
        num_samples: 0,
        delta_1: 0.0,
        delta_2: d2,
        delta_3: 0.0,
        delta_4: d4,
    }
}

/// Sample a random invertible `m x m` matrix `A in GL(m, F_2)` (columns as `u8` bitmasks)
/// together with its inverse transpose `A^{-T}` (columns as `u8` bitmasks).
fn sample_gl_m_and_inv_transpose(m: usize, rng: &mut SplitMix64) -> (Vec<u8>, Vec<u8>) {
    assert!(m <= 8);
    let mask = ((1u16 << m) - 1) as u8;
    loop {
        let cols: Vec<u8> = (0..m).map(|_| (rng.next_u64() as u8) & mask).collect();
        // Invert M where M[row, col] = (cols[col] >> row) & 1
        let mut aug = vec![0u16; m];
        for r in 0..m {
            let mut row_bits = 0u16;
            for (c, &col_val) in cols.iter().enumerate() {
                if ((col_val >> r) & 1) == 1 {
                    row_bits |= 1u16 << c;
                }
            }
            row_bits |= 1u16 << (m + r);
            aug[r] = row_bits;
        }
        let mut ok = true;
        for col in 0..m {
            let bit = 1u16 << col;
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
        // Right half of `aug[r]` (bits m..2m) is row `r` of `A^{-1}`, which equals COLUMN `r` of `(A^{-1})^T = A^{-T}`!
        let inv_t_cols: Vec<u8> = (0..m).map(|r| ((aug[r] >> m) as u8) & mask).collect();
        return (cols, inv_t_cols);
    }
}

#[inline]
fn apply_mat_u8(cols: &[u8], x: u8) -> u8 {
    let mut out = 0u8;
    for (j, &c) in cols.iter().enumerate() {
        if ((x >> j) & 1) == 1 {
            out ^= c;
        }
    }
    out
}

/// Sample one unmasked base Maiorana-McFarland bent pair `(f0, g0)` on `m = 2r` bits (`m in {2, 4, 6}`).
/// For `m = 6` (`r = 3`), enforces the cubic monomial `u_0 u_1 u_2` in `h` so BOTH `f0` and `g0`
/// have exact algebraic degree 3!
fn sample_base_cubic_mm_pair(m: usize, rng: &mut SplitMix64) -> (Vec<u8>, Vec<u8>) {
    assert!(m == 2 || m == 4 || m == 6);
    let r = m / 2;
    let half_n = 1usize << r;
    let full_n = 1usize << m;
    let half_mask = half_n - 1;

    // Random bijection pi on {0..2^r - 1} (Fisher-Yates)
    let mut pi: Vec<usize> = (0..half_n).collect();
    for i in (1..half_n).rev() {
        let j = rng.next_usize(i + 1);
        pi.swap(i, j);
    }
    let mut pi_inv = vec![0usize; half_n];
    for (u, &pu) in pi.iter().enumerate() {
        pi_inv[pu] = u;
    }

    // Random h : F_2^r -> F_2; at r = 3 (m = 6), set ANF bit 7 (u_0 u_1 u_2) = 1 so deg(h) == 3!
    let mut h_anf = vec![0u8; half_n];
    for item in h_anf.iter_mut().take(half_n) {
        *item = (rng.next_u64() & 1) as u8;
    }
    if r == 3 {
        h_anf[0b111] = 1;
    }
    let mut h_tt = h_anf;
    let mut step = 1usize;
    while step < half_n {
        for base in (0..half_n).step_by(step << 1) {
            for i in 0..step {
                h_tt[base + step + i] ^= h_tt[base + i];
            }
        }
        step <<= 1;
    }

    let mut f0 = vec![0u8; full_n];
    let mut g0 = vec![0u8; full_n];
    for z in 0..full_n {
        let x1 = z & half_mask;
        let x2 = (z >> r) & half_mask;
        let px2 = pi[x2];
        f0[z] = (((x1 & px2).count_ones() & 1) as u8) ^ h_tt[x2];

        let y1 = x1;
        let y2 = x2;
        let inv_y1 = pi_inv[y1];
        g0[z] = (((y2 & inv_y1).count_ones() & 1) as u8) ^ h_tt[inv_y1];
    }
    (f0, g0)
}

/// Sample one `GL(m, F_2)` + affine-masked cubic-bent YES pair `(f, g_yes)` (`Phi(f, g_yes) == +1.0`).
pub fn sample_masked_cubic_bent_yes_pair(
    m: usize,
    c_bit: u8,
    rng: &mut SplitMix64,
) -> (Vec<u8>, Vec<u8>) {
    let full_n = 1usize << m;
    let mask = (full_n - 1) as u8;
    let (f0, g0) = sample_base_cubic_mm_pair(m, rng);
    let (a_cols, a_inv_t_cols) = sample_gl_m_and_inv_transpose(m, rng);
    let s = (rng.next_u64() as u8) & mask;
    let a = (rng.next_u64() as u8) & mask;
    let c = c_bit & 1;

    let mut f = vec![0u8; full_n];
    let mut g = vec![0u8; full_n];
    for x in 0..full_n {
        let xb = x as u8;
        let u = apply_mat_u8(&a_cols, xb) ^ s;
        let ax_dot = ((a & xb).count_ones() & 1) as u8;
        f[x] = f0[u as usize] ^ ax_dot ^ c;
    }
    for y in 0..full_n {
        let yb = y as u8;
        let v = apply_mat_u8(&a_inv_t_cols, yb ^ a);
        let sv_dot = ((s & v).count_ones() & 1) as u8;
        g[y] = g0[v as usize] ^ sv_dot ^ c;
    }
    (f, g)
}

/// Sample `num_samples` (multiple of 64, up to 256) antithetically `c`-paired `GL(m, F_2)` + affine-masked
/// cubic-bent YES and NO instances, pack into `u64` bitplanes, and scan all `w = 1, 2, 3, 4` Walsh
/// discrepancies (including all `C(128, 4) = 10,668,000` 4-tuples at `m = 6`!).
pub fn sample_and_scan_cubic_bent_discrepancies(
    m: usize,
    num_samples: usize,
    mode: BentNoMode,
    rng: &mut SplitMix64,
) -> WalshDiscrepancyProfile {
    assert!(
        num_samples >= 64 && num_samples.is_multiple_of(64),
        "num_samples must be a multiple of 64"
    );
    let full_n = 1usize << m;
    let coords = 2 * full_n;
    let words = num_samples / 64;
    let mut yes_planes = vec![vec![0u64; words]; coords];
    let mut no_planes = vec![vec![0u64; words]; coords];

    // Pair consecutive samples with c=0 and c=1 (antithetic sign pairing -> exact odd-w cancellation!)
    for pair_idx in 0..(num_samples / 2) {
        let (f_y, g_y) = sample_masked_cubic_bent_yes_pair(m, 0, rng);
        let (f_n, g_n) = match mode {
            BentNoMode::AntiDual => {
                let gn: Vec<u8> = g_y.iter().map(|&b| b ^ 1).collect();
                (f_y.clone(), gn)
            }
            BentNoMode::Independent => {
                let (fn_ind, _) = sample_masked_cubic_bent_yes_pair(m, 0, rng);
                let (_, gn_ind) = sample_masked_cubic_bent_yes_pair(m, 0, rng);
                (fn_ind, gn_ind)
            }
        };

        for parity in 0..2usize {
            let s_idx = 2 * pair_idx + parity;
            let w = s_idx >> 6;
            let bit = 1u64 << (s_idx & 63);
            let flip = parity as u8;
            for x in 0..full_n {
                if (f_y[x] ^ flip) == 1 {
                    yes_planes[x][w] |= bit;
                }
                if (g_y[x] ^ flip) == 1 {
                    yes_planes[full_n + x][w] |= bit;
                }
                if (f_n[x] ^ flip) == 1 {
                    no_planes[x][w] |= bit;
                }
                if (g_n[x] ^ flip) == 1 {
                    no_planes[full_n + x][w] |= bit;
                }
            }
        }
    }

    scan_bitplanes_walsh_discrepancies(m, &yes_planes, &no_planes, num_samples)
}

/// Exhaustively enumerate ALL bent pairs on `m in {2, 4}` bits (`8` at `m=2`, `896` at `m=4`)
/// and run the exact same `u64`-bitplane scanner to cross-check `exact_population_walsh_discrepancies`!
pub fn exhaustive_bent_walsh_scan_small(m: usize) -> WalshDiscrepancyProfile {
    assert!(m == 2 || m == 4);
    let full_n = 1usize << m;
    let target_mag = 1i32 << (m / 2);

    // Enumerate all bent truth tables on m bits
    let mut yes_pairs: Vec<(Vec<u8>, Vec<u8>)> = Vec::new();
    let total_funcs = 1u32 << full_n;
    let mut walsh = vec![0i32; full_n];
    for tt_int in 0..total_funcs {
        for (x, slot) in walsh.iter_mut().enumerate() {
            *slot = if ((tt_int >> x) & 1) == 1 { -1 } else { 1 };
        }
        let mut step = 1usize;
        while step < full_n {
            for base in (0..full_n).step_by(step << 1) {
                for i in 0..step {
                    let u = walsh[base + i];
                    let v = walsh[base + step + i];
                    walsh[base + i] = u + v;
                    walsh[base + step + i] = u - v;
                }
            }
            step <<= 1;
        }
        if walsh.iter().all(|&w| w.abs() == target_mag) {
            let f: Vec<u8> = (0..full_n).map(|x| ((tt_int >> x) & 1) as u8).collect();
            let g_yes: Vec<u8> = (0..full_n).map(|y| u8::from(walsh[y] < 0)).collect();
            yes_pairs.push((f, g_yes));
        }
    }

    let k_cnt = yes_pairs.len(); // 8 at m=2, 896 at m=4
    let coords = 2 * full_n;
    let words = k_cnt.div_ceil(64);
    let mut yes_planes = vec![vec![0u64; words]; coords];
    let mut no_planes = vec![vec![0u64; words]; coords];

    for (idx, (f, g_yes)) in yes_pairs.iter().enumerate() {
        let w = idx >> 6;
        let bit = 1u64 << (idx & 63);
        for x in 0..full_n {
            if f[x] == 1 {
                yes_planes[x][w] |= bit;
                no_planes[x][w] |= bit;
            }
            if g_yes[x] == 1 {
                yes_planes[full_n + x][w] |= bit;
            } else {
                // Anti-dual NO: g_no = 1 ^ g_yes
                no_planes[full_n + x][w] |= bit;
            }
        }
    }

    // Pad unused tail bits in last word identically in YES and NO so (n_ones - y_ones) is unaffected!
    scan_bitplanes_walsh_discrepancies(m, &yes_planes, &no_planes, k_cnt)
}

/// Core `u64`-bitplane scanner computing `Delta_1, Delta_2, Delta_3, Delta_4` across all
/// `C(2N, w)` subsets (`w = 1..=4`). Specializes `words == 1, 2, 4` into register-resident loops!
pub fn scan_bitplanes_walsh_discrepancies(
    m: usize,
    yes_planes: &[Vec<u64>],
    no_planes: &[Vec<u64>],
    num_samples: usize,
) -> WalshDiscrepancyProfile {
    let coords = yes_planes.len();
    assert_eq!(no_planes.len(), coords);
    let words = yes_planes[0].len();

    let (max1, max2, max3, max4) = match words {
        1 => scan_fixed::<1>(yes_planes, no_planes),
        2 => scan_fixed::<2>(yes_planes, no_planes),
        4 => scan_fixed::<4>(yes_planes, no_planes),
        _ => scan_dynamic(yes_planes, no_planes),
    };

    let scale = 2.0 / (num_samples as f64);
    WalshDiscrepancyProfile {
        m,
        n_coords: coords,
        num_samples,
        delta_1: (max1 as f64) * scale,
        delta_2: (max2 as f64) * scale,
        delta_3: (max3 as f64) * scale,
        delta_4: (max4 as f64) * scale,
    }
}

fn scan_fixed<const W: usize>(yes_in: &[Vec<u64>], no_in: &[Vec<u64>]) -> (u32, u32, u32, u32) {
    let n = yes_in.len();
    let mut yes = vec![[0u64; W]; n];
    let mut no = vec![[0u64; W]; n];
    for i in 0..n {
        yes[i].copy_from_slice(&yes_in[i][..W]);
        no[i].copy_from_slice(&no_in[i][..W]);
    }

    #[inline(always)]
    fn pop_arr<const W: usize>(a: &[u64; W]) -> i32 {
        let mut s = 0u32;
        let mut w = 0usize;
        while w < W {
            s += a[w].count_ones();
            w += 1;
        }
        s as i32
    }

    #[inline(always)]
    fn xor_arr<const W: usize>(a: &[u64; W], b: &[u64; W]) -> [u64; W] {
        let mut out = [0u64; W];
        let mut w = 0usize;
        while w < W {
            out[w] = a[w] ^ b[w];
            w += 1;
        }
        out
    }

    let mut max1 = 0u32;
    let mut max2 = 0u32;
    let mut max3 = 0u32;
    let mut max4 = 0u32;

    for i in 0..n {
        let yi = yes[i];
        let ni = no[i];
        let d1 = (pop_arr(&yi) - pop_arr(&ni)).unsigned_abs();
        if d1 > max1 {
            max1 = d1;
        }
        for j in (i + 1)..n {
            let yij = xor_arr(&yi, &yes[j]);
            let nij = xor_arr(&ni, &no[j]);
            let d2 = (pop_arr(&yij) - pop_arr(&nij)).unsigned_abs();
            if d2 > max2 {
                max2 = d2;
            }
            for k in (j + 1)..n {
                let yijk = xor_arr(&yij, &yes[k]);
                let nijk = xor_arr(&nij, &no[k]);
                let d3 = (pop_arr(&yijk) - pop_arr(&nijk)).unsigned_abs();
                if d3 > max3 {
                    max3 = d3;
                }
                let yes_tail = &yes[(k + 1)..n];
                let no_tail = &no[(k + 1)..n];
                for (yl, nl) in yes_tail.iter().zip(no_tail.iter()) {
                    let mut yo = 0u32;
                    let mut no_cnt = 0u32;
                    for w in 0..W {
                        yo += (yijk[w] ^ yl[w]).count_ones();
                        no_cnt += (nijk[w] ^ nl[w]).count_ones();
                    }
                    let d4 = (yo as i32 - no_cnt as i32).unsigned_abs();
                    if d4 > max4 {
                        max4 = d4;
                    }
                }
            }
        }
    }

    (max1, max2, max3, max4)
}

fn scan_dynamic(yes: &[Vec<u64>], no: &[Vec<u64>]) -> (u32, u32, u32, u32) {
    let n = yes.len();
    let words = yes[0].len();
    let pop = |v: &[u64]| -> i32 { v.iter().map(|x| x.count_ones()).sum::<u32>() as i32 };

    let mut max1 = 0u32;
    let mut max2 = 0u32;
    let mut max3 = 0u32;
    let mut max4 = 0u32;
    let mut yij = vec![0u64; words];
    let mut nij = vec![0u64; words];
    let mut yijk = vec![0u64; words];
    let mut nijk = vec![0u64; words];

    for i in 0..n {
        let d1 = (pop(&yes[i]) - pop(&no[i])).unsigned_abs();
        max1 = max1.max(d1);
        for j in (i + 1)..n {
            for w in 0..words {
                yij[w] = yes[i][w] ^ yes[j][w];
                nij[w] = no[i][w] ^ no[j][w];
            }
            max2 = max2.max((pop(&yij) - pop(&nij)).unsigned_abs());
            for k in (j + 1)..n {
                for w in 0..words {
                    yijk[w] = yij[w] ^ yes[k][w];
                    nijk[w] = nij[w] ^ no[k][w];
                }
                max3 = max3.max((pop(&yijk) - pop(&nijk)).unsigned_abs());
                for l in (k + 1)..n {
                    let mut yo = 0u32;
                    let mut no_cnt = 0u32;
                    for w in 0..words {
                        yo += (yijk[w] ^ yes[l][w]).count_ones();
                        no_cnt += (nijk[w] ^ no[l][w]).count_ones();
                    }
                    max4 = max4.max((yo as i32 - no_cnt as i32).unsigned_abs());
                }
            }
        }
    }
    (max1, max2, max3, max4)
}

// ============================================================================
// Part 2: Exact u128 Rational & Golden-Ring Z[phi] k-Design Impostor Hierarchy
// ============================================================================

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RationalU128 {
    pub num: u128,
    pub den: u128,
}

impl RationalU128 {
    pub const fn new(num: u128, den: u128) -> Self {
        assert!(den > 0);
        let g = gcd_u128(num, den);
        Self {
            num: num / g,
            den: den / g,
        }
    }

    pub const fn from_int(n: u128) -> Self {
        Self { num: n, den: 1 }
    }

    pub fn to_f64(self) -> f64 {
        (self.num as f64) / (self.den as f64)
    }
}

pub const fn gcd_u128(mut a: u128, mut b: u128) -> u128 {
    while b != 0 {
        let r = a % b;
        a = b;
        b = r;
    }
    a
}

/// Exact element `a + b * phi` in `Z[phi]` (`phi = (1 + sqrt(5))/2`, `phi^2 = phi + 1`).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct ZPhi {
    pub a: i128,
    pub b: i128,
}

impl ZPhi {
    pub const fn new(a: i128, b: i128) -> Self {
        Self { a, b }
    }
    pub const fn zero() -> Self {
        Self { a: 0, b: 0 }
    }
    pub const fn one() -> Self {
        Self { a: 1, b: 0 }
    }
    pub const fn phi() -> Self {
        Self { a: 0, b: 1 }
    }
    pub const fn phi_inv() -> Self {
        Self { a: -1, b: 1 }
    }
    pub const fn add(self, rhs: Self) -> Self {
        Self {
            a: self.a + rhs.a,
            b: self.b + rhs.b,
        }
    }
    pub const fn sub(self, rhs: Self) -> Self {
        Self {
            a: self.a - rhs.a,
            b: self.b - rhs.b,
        }
    }
    pub const fn neg(self) -> Self {
        Self {
            a: -self.a,
            b: -self.b,
        }
    }
    pub const fn mul(self, rhs: Self) -> Self {
        Self {
            a: self.a * rhs.a + self.b * rhs.b,
            b: self.a * rhs.b + self.b * rhs.a + self.b * rhs.b,
        }
    }
    pub const fn pow(self, mut k: usize) -> Self {
        let mut res = Self::one();
        let mut base = self;
        while k > 0 {
            if (k & 1) == 1 {
                res = res.mul(base);
            }
            k >>= 1;
            if k > 0 {
                base = base.mul(base);
            }
        }
        res
    }
}

/// Exact Icosian unit quaternion `q = (1/2)(q0 + q1 i + q2 j + q3 k) in 2I subset SU(2)`
/// represented by its doubled golden-integer coordinates `(q0, q1, q2, q3) in Z[phi]^4`
/// satisfying `q0^2 + q1^2 + q2^2 + q3^2 == 4` and `Tr_{SU(2)}(q) == q0`!
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct IcosianQuat {
    pub q: [ZPhi; 4],
}

impl IcosianQuat {
    /// Exact quaternion product `(1/2 q) * (1/2 r) = (1/2) * ((q * r) / 2)` in `2I`.
    pub fn mul_2i(self, rhs: Self) -> Self {
        let [a0, a1, a2, a3] = self.q;
        let [b0, b1, b2, b3] = rhs.q;
        let c0 = a0
            .mul(b0)
            .sub(a1.mul(b1))
            .sub(a2.mul(b2))
            .sub(a3.mul(b3));
        let c1 = a0
            .mul(b1)
            .add(a1.mul(b0))
            .add(a2.mul(b3))
            .sub(a3.mul(b2));
        let c2 = a0
            .mul(b2)
            .sub(a1.mul(b3))
            .add(a2.mul(b0))
            .add(a3.mul(b1));
        let c3 = a0
            .mul(b3)
            .add(a1.mul(b2))
            .sub(a2.mul(b1))
            .add(a3.mul(b0));
        let out = [c0, c1, c2, c3];
        for coord in &out {
            debug_assert_eq!(coord.a & 1, 0);
            debug_assert_eq!(coord.b & 1, 0);
        }
        Self {
            q: [
                ZPhi::new(c0.a / 2, c0.b / 2),
                ZPhi::new(c1.a / 2, c1.b / 2),
                ZPhi::new(c2.a / 2, c2.b / 2),
                ZPhi::new(c3.a / 2, c3.b / 2),
            ],
        }
    }

    pub fn norm_sq_times_4(self) -> ZPhi {
        self.q[0]
            .mul(self.q[0])
            .add(self.q[1].mul(self.q[1]))
            .add(self.q[2].mul(self.q[2]))
            .add(self.q[3].mul(self.q[3]))
    }

    /// Exact `SU(2)` trace `Tr(U_q) == 2 * (q0 / 2) == q0 in Z[phi]`.
    pub const fn trace_su2(self) -> ZPhi {
        self.q[0]
    }
}

/// Construct all `120` exact golden-field elements of the Binary Icosahedral Group `2I subset SU(2)`.
pub fn build_binary_icosahedral_2i() -> Vec<IcosianQuat> {
    let mut elems = Vec::with_capacity(120);
    let zero = ZPhi::zero();
    let one = ZPhi::one();
    let two = ZPhi::new(2, 0);
    let phi = ZPhi::phi();
    let phi_inv = ZPhi::phi_inv();

    // 1. 8 coordinate units: permutations of (+-2, 0, 0, 0)
    for pos in 0..4 {
        for sgn in [-1i128, 1] {
            let mut q = [zero; 4];
            q[pos] = ZPhi::new(2 * sgn, 0);
            elems.push(IcosianQuat { q });
        }
    }

    // 2. 16 Hurwitz units: (+-1, +-1, +-1, +-1)
    for mask in 0..16u8 {
        let mut q = [zero; 4];
        for (i, slot) in q.iter_mut().enumerate() {
            *slot = if ((mask >> i) & 1) == 1 {
                one.neg()
            } else {
                one
            };
        }
        elems.push(IcosianQuat { q });
    }

    // 3. 96 golden units: all 12 even permutations of (0, +-1, +-phi, +-phi^{-1})
    let even_perms: [[usize; 4]; 12] = [
        [0, 1, 2, 3],
        [0, 2, 3, 1],
        [0, 3, 1, 2],
        [1, 0, 3, 2],
        [1, 2, 0, 3],
        [1, 3, 2, 0],
        [2, 0, 1, 3],
        [2, 1, 3, 0],
        [2, 3, 0, 1],
        [3, 0, 2, 1],
        [3, 1, 0, 2],
        [3, 2, 1, 0],
    ];
    let _ = two;
    for perm in even_perms {
        for signs in 0..8u8 {
            let v1 = if (signs & 1) != 0 { one.neg() } else { one };
            let v2 = if (signs & 2) != 0 { phi.neg() } else { phi };
            let v3 = if (signs & 4) != 0 {
                phi_inv.neg()
            } else {
                phi_inv
            };
            let base = [zero, v1, v2, v3];
            let mut q = [zero; 4];
            for j in 0..4 {
                q[perm[j]] = base[j];
            }
            elems.push(IcosianQuat { q });
        }
    }

    elems.sort();
    elems.dedup();
    assert_eq!(elems.len(), 120);
    elems
}

/// Exact Haar unitary frame potential `F_k(Haar_{U(d)}) = sum_{lambda |- k, len(lambda) <= d} (f^lambda)^2`.
/// Equals `k!` whenever `d >= k`, and equals the Catalan number `C_k = 1, 2, 5, 14, 42, 132` at `d = 2`!
pub fn haar_unitary_frame_potential(d: usize, k: usize) -> u128 {
    if k == 0 {
        return 1;
    }
    let mut total = 0u128;
    let mut part = Vec::new();
    fn enum_parts(rem: usize, max_val: usize, max_len: usize, cur: &mut Vec<usize>, k: usize, acc: &mut u128) {
        if rem == 0 {
            let f = hook_irrep_dim(cur, k);
            *acc += f * f;
            return;
        }
        if cur.len() == max_len {
            return;
        }
        for next in (1..=rem.min(max_val)).rev() {
            cur.push(next);
            enum_parts(rem - next, next, max_len, cur, k, acc);
            cur.pop();
        }
    }
    enum_parts(k, k, d, &mut part, k, &mut total);
    total
}

fn hook_irrep_dim(lambda: &[usize], k: usize) -> u128 {
    let mut num = 1u128;
    for i in 2..=k {
        num *= i as u128;
    }
    let mut den = 1u128;
    for (r, &row_len) in lambda.iter().enumerate() {
        for c in 0..row_len {
            let arm = row_len - 1 - c;
            let leg = lambda[(r + 1)..].iter().filter(|&&l| l > c).count();
            den *= (arm + leg + 1) as u128;
        }
    }
    num / den
}

pub const fn factorial_u128(k: usize) -> u128 {
    let mut p = 1u128;
    let mut i = 2usize;
    while i <= k {
        p *= i as u128;
        i += 1;
    }
    p
}

/// Rung `k = 1` (`B_{2^n}`, signed permutation group `{-1, +1}^D x| S_D` on `D = 2^n`, `n <= 4`):
/// Exact `F_k(B_D) = E_{g in B_D}[|Tr(g)|^{2k}]`.
pub fn frame_potential_hyperoctahedral(n: usize, k: usize) -> RationalU128 {
    let d = 1usize << n;
    assert!(d <= 16, "exact u128 factorial supports D <= 16 (n <= 4)");
    let mut fact = vec![1u128; d + 1];
    for i in 1..=d {
        fact[i] = fact[i - 1] * (i as u128);
    }
    let mut derange = vec![0u128; d + 1];
    derange[0] = 1;
    if d >= 1 {
        derange[1] = 0;
    }
    for m in 2..=d {
        derange[m] = ((m - 1) as u128) * (derange[m - 1] + derange[m - 2]);
    }

    let binom = |nn: usize, rr: usize| -> u128 { fact[nn] / (fact[rr] * fact[nn - rr]) };
    let mut num = 0u128;
    for c in 0..=d {
        let perms_with_c_fix = binom(d, c) * derange[d - c];
        let mut sign_sum = 0u128;
        for w in 0..=c {
            let tr_abs = c.abs_diff(2 * w) as u128;
            sign_sum += binom(c, w) * tr_abs.pow((2 * k) as u32);
        }
        num += perms_with_c_fix * (1u128 << (d - c)) * sign_sum;
    }
    let den = fact[d] * (1u128 << d);
    RationalU128::new(num, den)
}

/// Rung `k = 2` (`r = 6` Metaplectic Qutrit Clifford `Cl_m(3)` in the stable regime `m >= k - 1`):
/// Exact Gross-Nezami-Walter stochastic Lagrangian commutant formula `prod_{j=0}^{k-2} (3^j + 1)`.
pub fn frame_potential_qutrit_clifford_stable(k: usize) -> RationalU128 {
    assert!(k >= 1);
    let mut prod = 1u128;
    for j in 0..k.saturating_sub(1) {
        prod *= 3u128.pow(j as u32) + 1;
    }
    RationalU128::from_int(prod)
}

/// Rung `k = 3` (`Cl_n(2)` Qubit Clifford):
/// 1. Stabilizer state denominator product `prod_{j=0}^{k-1} (2^n + 2^j)` (note `N_stab = 2^n prod_{j=1}^n (2^j + 1)`),
/// 2. Stable unitary & normalized-stabilizer frame potential `prod_{j=0}^{k-2} (2^j + 1)`
///    matching `k! = 1, 2, 6` for `k = 1, 2, 3` and snapping to `30 > 24 = 4!` at `k = 4`!
pub fn qubit_stabilizer_rising_product(n: usize, k: usize) -> u128 {
    let two_n = 1u128 << n;
    let mut prod = 1u128;
    for j in 0..k {
        prod *= two_n + (1u128 << j);
    }
    prod
}

pub fn frame_potential_qubit_clifford_stable(k: usize) -> RationalU128 {
    assert!(k >= 1);
    let mut prod = 1u128;
    for j in 0..k.saturating_sub(1) {
        prod *= (1u128 << j) + 1;
    }
    RationalU128::from_int(prod)
}

/// Rung `k = 5` (`2I subset SU(2)`, Binary Icosahedral Group of `120` exact golden-field elements):
/// Computes BOTH:
/// - Exact raw `SU(2)` frame potential `F_k(2I) = (1/120) sum_{q in 2I} |Tr(q)|^{2k}` (`1, 2, 5, 14, 42, 133`,
///   matching `F_k(Haar_{SU(2)}) = C_k = 1, 2, 5, 14, 42` for `k = 1..5` and snapping to `133 > 132 = C_6` at `k = 6`),
/// - Exact Haar-normalized symmetric-group index `k! * F_k(2I) / F_k(Haar_{SU(2)})` (`1, 2, 6, 24, 120 = k!` for
///   `k = 1..5`, snapping to `7980 / 11 = 725.4545... > 720 = 6!` at `k = 6`).
pub fn frame_potential_binary_icosahedral(
    elems_2i: &[IcosianQuat],
    k: usize,
) -> (RationalU128, RationalU128) {
    assert_eq!(elems_2i.len(), 120);
    let mut sum = ZPhi::zero();
    for q in elems_2i {
        let tr = q.trace_su2();
        let tr_sq = tr.mul(tr); // |Tr(q)|^2 in Z[phi] (since Tr(q) in R!)
        sum = sum.add(tr_sq.pow(k));
    }
    assert_eq!(
        sum.b, 0,
        "Galois-conjugate icosahedral classes must cancel all phi terms!"
    );
    assert!(sum.a >= 0);
    let raw = RationalU128::new(sum.a as u128, 120);
    let haar_su2 = haar_unitary_frame_potential(2, k);
    let k_fact = factorial_u128(k);
    let normalized_kfact = RationalU128::new(raw.num * k_fact, raw.den * haar_su2);
    (raw, normalized_kfact)
}
