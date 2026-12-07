//! Zero-dependency exact Walsh transfer evaluator, Van den Nest doubled-transfer Fourier
//! sampler, median-of-means PromiseBPP estimators for poly-width permuted ROBP 2-Forrelation
//! and 3-Forrelation, and k = 4 / derandomization probes.
//!
//! This module implements the algorithmic counterparts to
//! `lean/PvPCore/ROBPForrelationBPPCollapse.lean`:
//!
//! 1. Fixed-width stack-allocated signed 256-bit arithmetic (`I256`) supporting exact
//!    Walsh evaluation and exact doubled-transfer Fourier sampling beyond N = 64 bits
//!    (exact up to N = 120 bits for squared Walsh marginals and N = 250 bits for single
//!    Walsh coefficients) with zero external crates.
//! 2. Exact O(N w) permuted ROBP Walsh evaluation (`robp_walsh_at_point`,
//!    `robp_walsh_at_point_i256`) matching the native-order transfer-matrix product.
//! 3. Exact O(N w^2) doubled-transfer-matrix bit-by-bit conditional Fourier sampler
//!    (`RobpFourierSampler`, `sample_robp_fourier_distribution`) using the backward
//!    suffix Gram recurrence `V_k[a, b] = 2 * (V_{k+1}[t0(a), t0(b)] + V_{k+1}[t1(a), t1(b)])`
//!    and unbiased rejection sampling over `I256`.
//! 4. Median-of-means PromiseBPP estimators for `WB-2-FORR(permuted ROBP, arbitrary g)`
//!    and `WB-3-FORR(permuted ROBP, arbitrary f_2, permuted ROBP)`.
//! 5. Exact FWHT reference evaluators for 2-, 3-, and 4-Forrelation, plus empirical probes
//!    of the k = 4 sign-problem variance blowup and derandomization barriers.

use crate::robp_forr::{Robp, bsign, fwht_i128, min_robp_width};

// ============================================================================
// Stack-Allocated Exact Signed 256-Bit Integer (I256) and Deterministic RNG
// ============================================================================

/// Exact signed 256-bit two's-complement integer stored in little-endian `u64` limbs.
/// Supports squared Walsh marginals up to `2^{240}` (exact for `N <= 120` bits) with
/// zero heap allocation.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Default)]
pub struct I256 {
    pub limbs: [u64; 4],
}

impl I256 {
    pub const ZERO: Self = Self { limbs: [0; 4] };
    pub const ONE: Self = Self {
        limbs: [1, 0, 0, 0],
    };
    pub const NEG_ONE: Self = Self {
        limbs: [u64::MAX; 4],
    };

    #[inline]
    pub fn from_i64(v: i64) -> Self {
        let sign_ext = if v < 0 { u64::MAX } else { 0 };
        Self {
            limbs: [v as u64, sign_ext, sign_ext, sign_ext],
        }
    }

    #[inline]
    pub fn from_i128(v: i128) -> Self {
        let lo = v as u64;
        let hi = (v >> 64) as u64;
        let sign_ext = if v < 0 { u64::MAX } else { 0 };
        Self {
            limbs: [lo, hi, sign_ext, sign_ext],
        }
    }

    #[inline]
    pub fn from_u64(v: u64) -> Self {
        Self {
            limbs: [v, 0, 0, 0],
        }
    }

    #[inline]
    pub fn is_zero(self) -> bool {
        self.limbs == [0; 4]
    }

    #[inline]
    pub fn is_neg(self) -> bool {
        (self.limbs[3] >> 63) != 0
    }

    #[inline]
    pub fn neg(self) -> Self {
        let mut inv = [!self.limbs[0], !self.limbs[1], !self.limbs[2], !self.limbs[3]];
        let mut carry = 1u128;
        for limb in &mut inv {
            let s = (*limb as u128) + carry;
            *limb = s as u64;
            carry = s >> 64;
        }
        Self { limbs: inv }
    }

    #[inline]
    pub fn abs_u256(self) -> [u64; 4] {
        if self.is_neg() {
            self.neg().limbs
        } else {
            self.limbs
        }
    }

    #[inline]
    pub fn add(self, rhs: Self) -> Self {
        let mut out = [0u64; 4];
        let mut carry = 0u128;
        for i in 0..4 {
            let s = (self.limbs[i] as u128) + (rhs.limbs[i] as u128) + carry;
            out[i] = s as u64;
            carry = s >> 64;
        }
        Self { limbs: out }
    }

    #[inline]
    pub fn sub(self, rhs: Self) -> Self {
        self.add(rhs.neg())
    }

    #[inline]
    pub fn shl1(self) -> Self {
        Self {
            limbs: [
                self.limbs[0] << 1,
                (self.limbs[1] << 1) | (self.limbs[0] >> 63),
                (self.limbs[2] << 1) | (self.limbs[1] >> 63),
                (self.limbs[3] << 1) | (self.limbs[2] >> 63),
            ],
        }
    }

    #[inline]
    pub fn mul(self, rhs: Self) -> Self {
        let neg = self.is_neg() ^ rhs.is_neg();
        let a = self.abs_u256();
        let b = rhs.abs_u256();
        let mut acc = [0u128; 5];
        for i in 0..4 {
            for j in 0..(4 - i) {
                let prod = (a[i] as u128) * (b[j] as u128);
                let lo = prod & 0xFFFF_FFFF_FFFF_FFFF;
                let hi = prod >> 64;
                acc[i + j] += lo;
                acc[i + j + 1] += hi;
            }
        }
        let mut out = [0u64; 4];
        let mut carry = 0u128;
        for i in 0..4 {
            let s = acc[i] + carry;
            out[i] = s as u64;
            carry = s >> 64;
        }
        let res = Self { limbs: out };
        if neg { res.neg() } else { res }
    }

    /// Exact unsigned power `2^exp` for `0 <= exp <= 254`.
    pub fn pow2(exp: usize) -> Self {
        assert!(exp <= 254, "I256::pow2 exponent out of range");
        let mut limbs = [0u64; 4];
        limbs[exp / 64] = 1u64 << (exp % 64);
        Self { limbs }
    }

    /// Convert to `i128` when the value fits in signed 128-bit range.
    pub fn to_i128(self) -> Option<i128> {
        let neg = self.is_neg();
        let sign_limb = if neg { u64::MAX } else { 0 };
        if self.limbs[2] != sign_limb || self.limbs[3] != sign_limb {
            return None;
        }
        let raw = ((self.limbs[1] as u128) << 64) | (self.limbs[0] as u128);
        let val = raw as i128;
        if (val < 0) != neg {
            return None;
        }
        Some(val)
    }

    /// Convert to `f64` (exact for up to 53 significant bits, full exponent range).
    pub fn to_f64(self) -> f64 {
        let neg = self.is_neg();
        let a = self.abs_u256();
        let mut val = 0.0f64;
        for i in (0..4).rev() {
            val = val * 18446744073709551616.0 + (a[i] as f64);
        }
        if neg { -val } else { val }
    }

    /// Unsigned comparison on non-negative `I256` values.
    #[inline]
    pub fn lt_nonneg(self, rhs: Self) -> bool {
        debug_assert!(!self.is_neg() && !rhs.is_neg());
        for i in (0..4).rev() {
            if self.limbs[i] != rhs.limbs[i] {
                return self.limbs[i] < rhs.limbs[i];
            }
        }
        false
    }

    /// Bit length of a strictly positive `I256`.
    #[inline]
    pub fn bit_len_nonneg(self) -> usize {
        debug_assert!(!self.is_neg());
        for i in (0..4).rev() {
            if self.limbs[i] != 0 {
                return i * 64 + (64 - self.limbs[i].leading_zeros() as usize);
            }
        }
        0
    }
}

/// Deterministic SplitMix64 pseudorandom number generator for reproducible Monte Carlo runs.
#[derive(Clone, Debug)]
pub struct SplitMix64 {
    state: u64,
}

impl SplitMix64 {
    pub fn new(seed: u64) -> Self {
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

    /// Fill a slice with independent uniform random booleans.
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

    /// Exact uniform draw from `[0, bound)` for any strictly positive `bound : I256`
    /// via unbiased bit-mask rejection sampling.
    pub fn gen_below_i256(&mut self, bound: I256) -> I256 {
        assert!(!bound.is_neg() && !bound.is_zero(), "bound must be > 0");
        let bits = bound.bit_len_nonneg();
        let top_limb = (bits - 1) / 64;
        let top_bits = bits - top_limb * 64;
        let top_mask = if top_bits == 64 {
            u64::MAX
        } else {
            (1u64 << top_bits) - 1
        };
        loop {
            let mut limbs = [0u64; 4];
            for item in limbs.iter_mut().take(top_limb) {
                *item = self.next_u64();
            }
            limbs[top_limb] = self.next_u64() & top_mask;
            let cand = I256 { limbs };
            if cand.lt_nonneg(bound) {
                return cand;
            }
        }
    }
}

// ============================================================================
// Pillar 1: Exact O(N w) Permuted ROBP Walsh Evaluation at Any Point y
// ============================================================================

/// Evaluate the unnormalized integer Walsh coefficient
/// `W(P, y) = sum_{x in {0,1}^N} (-1)^{P(x) ^ (x . y)}` in exact `i128` arithmetic
/// in `O(N w)` time for any permuted ROBP `P` (`N <= 125`).
pub fn robp_walsh_at_point(p: &Robp, y: &[bool]) -> Result<i128, String> {
    p.validate()?;
    if y.len() != p.n {
        return Err(format!("y length {} != ROBP n {}", y.len(), p.n));
    }
    if p.n > 125 {
        return Err(format!(
            "robp_walsh_at_point i128 supports N <= 125, got {}",
            p.n
        ));
    }
    let w = p.width;
    let mut cur = vec![0i128; w];
    let mut nxt = vec![0i128; w];
    cur[p.start] = 1;
    for layer in 0..p.n {
        nxt.fill(0);
        let y_bit = y[p.order[layer]];
        let sgn = bsign(y_bit);
        let trans = &p.trans[layer];
        for s in 0..w {
            let v = cur[s];
            if v != 0 {
                let [t0, t1] = trans[s];
                nxt[t0] += v;
                nxt[t1] += sgn * v;
            }
        }
        std::mem::swap(&mut cur, &mut nxt);
    }
    let mut total = 0i128;
    for s in 0..w {
        total += cur[s] * bsign(p.accept[s]);
    }
    Ok(total)
}

/// Fast `u64`-bitmask wrapper for `robp_walsh_at_point` (`N <= 64`).
pub fn robp_walsh_at_point_u64(p: &Robp, y_mask: u64) -> Result<i128, String> {
    if p.n > 64 {
        return Err(format!("u64 bitmask requires N <= 64, got {}", p.n));
    }
    let y: Vec<bool> = (0..p.n).map(|i| ((y_mask >> i) & 1) != 0).collect();
    robp_walsh_at_point(p, &y)
}

/// Exact `I256` version of `robp_walsh_at_point` supporting `N <= 250` bits.
pub fn robp_walsh_at_point_i256(p: &Robp, y: &[bool]) -> Result<I256, String> {
    p.validate()?;
    if y.len() != p.n {
        return Err(format!("y length {} != ROBP n {}", y.len(), p.n));
    }
    if p.n > 250 {
        return Err(format!(
            "robp_walsh_at_point_i256 supports N <= 250, got {}",
            p.n
        ));
    }
    let w = p.width;
    let mut cur = vec![I256::ZERO; w];
    let mut nxt = vec![I256::ZERO; w];
    cur[p.start] = I256::ONE;
    for layer in 0..p.n {
        nxt.fill(I256::ZERO);
        let y_bit = y[p.order[layer]];
        let trans = &p.trans[layer];
        for s in 0..w {
            let v = cur[s];
            if !v.is_zero() {
                let [t0, t1] = trans[s];
                nxt[t0] = nxt[t0].add(v);
                nxt[t1] = if y_bit { nxt[t1].sub(v) } else { nxt[t1].add(v) };
            }
        }
        std::mem::swap(&mut cur, &mut nxt);
    }
    let mut total = I256::ZERO;
    for s in 0..w {
        let term = if p.accept[s] { cur[s].neg() } else { cur[s] };
        total = total.add(term);
    }
    Ok(total)
}

// ============================================================================
// Pillar 3: Van den Nest O(N w^2) Doubled-Transfer Fourier Sampler
// ============================================================================

/// Precomputed doubled-transfer-matrix Fourier sampler for a permuted ROBP `P`.
///
/// Precomputation takes `O(N w^2)` operations using the backward suffix Gram recurrence
/// `V_k[a, b] = 2 * (V_{k+1}[t0(a), t0(b)] + V_{k+1}[t1(a), t1(b)])`. Each exact draw
/// `y ~ P_1(y) = 2^{-2N} W(P, y)^2` then runs in `O(N w^2)` exact `I256` operations,
/// returning both the sampled bit vector `y` and its exact nonzero Walsh value `W(P, y)`.
#[derive(Clone, Debug)]
pub struct RobpFourierSampler {
    robp: Robp,
    /// `suffix_gram[k]` stores the `w x w` symmetric matrix `V_k` in row-major order.
    suffix_gram: Vec<Vec<I256>>,
    /// Exact total squared Walsh mass `2^{2N}`.
    total_mass: I256,
}

impl RobpFourierSampler {
    /// Precompute suffix Gram matrices for `robp` (`N <= 120` fits exactly in `I256`).
    pub fn new(robp: Robp) -> Result<Self, String> {
        robp.validate()?;
        if robp.n > 120 {
            return Err(format!(
                "RobpFourierSampler I256 supports N <= 120, got {}",
                robp.n
            ));
        }
        let n = robp.n;
        let w = robp.width;
        let mut suffix_gram = vec![vec![I256::ZERO; w * w]; n + 1];

        // Base layer k = n: V_n[a, b] = (-1)^{accept(a) ^ accept(b)}
        for a in 0..w {
            for b in 0..w {
                suffix_gram[n][a * w + b] = if robp.accept[a] == robp.accept[b] {
                    I256::ONE
                } else {
                    I256::NEG_ONE
                };
            }
        }

        // Backward recurrence k = n - 1 down to 0
        for k in (0..n).rev() {
            let trans = &robp.trans[k];
            let next_v = &suffix_gram[k + 1];
            let mut cur_v = vec![I256::ZERO; w * w];
            for a in 0..w {
                let [a0, a1] = trans[a];
                for b in 0..w {
                    let [b0, b1] = trans[b];
                    let sum = next_v[a0 * w + b0].add(next_v[a1 * w + b1]);
                    cur_v[a * w + b] = sum.shl1();
                }
            }
            suffix_gram[k] = cur_v;
        }

        let total_mass = I256::pow2(2 * n);
        let root_mass = suffix_gram[0][robp.start * w + robp.start];
        if root_mass != total_mass {
            return Err(format!(
                "Parseval conservation check failed at root: got {:?}, expected {:?}",
                root_mass, total_mass
            ));
        }

        Ok(Self {
            robp,
            suffix_gram,
            total_mass,
        })
    }

    /// Return the exact prefix marginal `sum_{y_suff} W(P, y_pref ++ y_suff)^2` along `P`'s
    /// native wire ordering.
    pub fn prefix_marginal(&self, native_prefix: &[bool]) -> Result<I256, String> {
        let k = native_prefix.len();
        if k > self.robp.n {
            return Err(format!(
                "prefix length {} exceeds ROBP n {}",
                k, self.robp.n
            ));
        }
        let w = self.robp.width;
        let mut u = vec![I256::ZERO; w];
        let mut nxt = vec![I256::ZERO; w];
        u[self.robp.start] = I256::ONE;
        for (layer, &bit) in native_prefix.iter().enumerate() {
            nxt.fill(I256::ZERO);
            let trans = &self.robp.trans[layer];
            for s in 0..w {
                let v = u[s];
                if !v.is_zero() {
                    let [t0, t1] = trans[s];
                    nxt[t0] = nxt[t0].add(v);
                    nxt[t1] = if bit { nxt[t1].sub(v) } else { nxt[t1].add(v) };
                }
            }
            std::mem::swap(&mut u, &mut nxt);
        }
        Ok(Self::quad_form(&u, &self.suffix_gram[k], w))
    }

    #[inline]
    fn quad_form(u: &[I256], v_mat: &[I256], w: usize) -> I256 {
        let mut acc = I256::ZERO;
        for a in 0..w {
            let ua = u[a];
            if ua.is_zero() {
                continue;
            }
            let row = a * w;
            let mut inner = I256::ZERO;
            for b in 0..w {
                let ub = u[b];
                if !ub.is_zero() {
                    inner = inner.add(ub.mul(v_mat[row + b]));
                }
            }
            acc = acc.add(ua.mul(inner));
        }
        acc
    }

    /// Draw one exact sample `(y, W(P, y))` from the Fourier Born distribution
    /// `P_1(y) = 2^{-2N} W(P, y)^2`, returning `y` in external variable order (`0..N`)
    /// along with its exact nonzero Walsh value `W(P, y)` as `I256`.
    pub fn sample_i256(&self, rng: &mut SplitMix64) -> (Vec<bool>, I256) {
        let n = self.robp.n;
        let w = self.robp.width;
        let mut y = vec![false; n];
        let mut u = vec![I256::ZERO; w];
        let mut u0 = vec![I256::ZERO; w];
        let mut u1 = vec![I256::ZERO; w];
        u[self.robp.start] = I256::ONE;
        let mut cur_mass = self.total_mass;

        for layer in 0..n {
            u0.fill(I256::ZERO);
            u1.fill(I256::ZERO);
            let trans = &self.robp.trans[layer];
            for s in 0..w {
                let v = u[s];
                if !v.is_zero() {
                    let [t0, t1] = trans[s];
                    u0[t0] = u0[t0].add(v);
                    u0[t1] = u0[t1].add(v);
                    u1[t0] = u1[t0].add(v);
                    u1[t1] = u1[t1].sub(v);
                }
            }
            let v_next = &self.suffix_gram[layer + 1];
            let m0 = Self::quad_form(&u0, v_next, w);
            let m1 = Self::quad_form(&u1, v_next, w);
            debug_assert!(!m0.is_neg() && !m1.is_neg());
            debug_assert_eq!(m0.add(m1), cur_mass);

            let r = rng.gen_below_i256(cur_mass);
            let choose_true = !r.lt_nonneg(m0);
            let ext_var = self.robp.order[layer];
            y[ext_var] = choose_true;
            if choose_true {
                std::mem::swap(&mut u, &mut u1);
                cur_mass = m1;
            } else {
                std::mem::swap(&mut u, &mut u0);
                cur_mass = m0;
            }
        }

        let mut walsh = I256::ZERO;
        for s in 0..w {
            let term = if self.robp.accept[s] {
                u[s].neg()
            } else {
                u[s]
            };
            walsh = walsh.add(term);
        }
        debug_assert_eq!(walsh.mul(walsh), cur_mass);
        (y, walsh)
    }

    /// Draw one exact sample `(y, W(P, y))` with `W(P, y)` returned as `i128`.
    pub fn sample(&self, rng: &mut SplitMix64) -> (Vec<bool>, i128) {
        let (y, w_val) = self.sample_i256(rng);
        (
            y,
            w_val
                .to_i128()
                .expect("Walsh value fits in i128 for N <= 120"),
        )
    }
}

/// Convenience function drawing `num_samples` exact i.i.d. samples from the Fourier
/// distribution `P_1(y) = 2^{-2N} W(P, y)^2` of a permuted ROBP `P`.
pub fn sample_robp_fourier_distribution(
    p: &Robp,
    num_samples: usize,
    seed: u64,
) -> Result<Vec<(Vec<bool>, i128)>, String> {
    let sampler = RobpFourierSampler::new(p.clone())?;
    let mut rng = SplitMix64::new(seed);
    let mut out = Vec::with_capacity(num_samples);
    for _ in 0..num_samples {
        out.push(sampler.sample(&mut rng));
    }
    Ok(out)
}

// ============================================================================
// Pillars 2 and 3: Median-of-Means PromiseBPP Estimators
// ============================================================================

/// Summary statistics returned by the median-of-means PromiseBPP estimators.
#[derive(Clone, Debug)]
pub struct BppEstimate {
    /// Median across independent groups of the group empirical means.
    pub median_of_means: f64,
    /// Global empirical mean across all `groups * per_group` samples.
    pub overall_mean: f64,
    /// Empirical second moment `E[X^2]` across all samples (theoretical bound `<= 1.0`).
    pub empirical_second_moment: f64,
    /// Empirical variance `E[X^2] - E[X]^2`.
    pub empirical_variance: f64,
    /// Individual group means (sorted ascending).
    pub sorted_group_means: Vec<f64>,
}

fn summarize_groups(mut group_means: Vec<f64>, sum_x: f64, sum_x2: f64, total: usize) -> BppEstimate {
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

/// PromiseBPP median-of-means estimator for `2`-Forrelation `Phi_2(f, g)` where `f` is any
/// permuted ROBP and `g` is an arbitrary Boolean oracle.
///
/// Uses uniform draws `y ~ {0,1}^N` and estimator `X(y) = 2^{-N/2} W(f, y) (-1)^{g(y)}`,
/// which has exact expectation `Phi_2(f, g)` and exact second moment `E[X^2] = 1`.
pub fn estimate_2forr_bpp<G>(
    f: &Robp,
    g_eval: G,
    groups: usize,
    per_group: usize,
    seed: u64,
) -> Result<BppEstimate, String>
where
    G: Fn(&[bool]) -> bool,
{
    f.validate()?;
    if groups == 0 || per_group == 0 {
        return Err("groups and per_group must be >= 1".into());
    }
    let scale = (-0.5 * (f.n as f64)).exp2();
    let mut rng = SplitMix64::new(seed);
    let mut y = vec![false; f.n];
    let mut group_means = Vec::with_capacity(groups);
    let mut total_x = 0.0f64;
    let mut total_x2 = 0.0f64;

    for _ in 0..groups {
        let mut g_sum = 0.0f64;
        for _ in 0..per_group {
            rng.fill_bits(&mut y);
            let wf = robp_walsh_at_point_i256(f, &y)?.to_f64();
            let sg = if g_eval(&y) { -1.0 } else { 1.0 };
            let x = scale * wf * sg;
            g_sum += x;
            total_x += x;
            total_x2 += x * x;
        }
        group_means.push(g_sum / (per_group as f64));
    }

    Ok(summarize_groups(
        group_means,
        total_x,
        total_x2,
        groups * per_group,
    ))
}

/// PromiseBPP median-of-means estimator for `3`-Forrelation `Phi_3(f1, f2, f3)` where `f1`
/// and `f3` are arbitrarily permuted ROBPs and `f2` is an arbitrary Boolean oracle.
///
/// Samples `y ~ P_1(y) = 2^{-2N} W(f1, y)^2` via `RobpFourierSampler` and evaluates the
/// importance estimator `Z(y) = (-1)^{f2(y)} W(f3, y) / W(f1, y)`, which has exact
/// expectation `Phi_3(f1, f2, f3)` and second moment `<= 1` by exact denominator cancellation.
pub fn estimate_3forr_bpp<F2>(
    f1: &Robp,
    f2_eval: F2,
    f3: &Robp,
    groups: usize,
    per_group: usize,
    seed: u64,
) -> Result<BppEstimate, String>
where
    F2: Fn(&[bool]) -> bool,
{
    f1.validate()?;
    f3.validate()?;
    if f1.n != f3.n {
        return Err(format!("f1.n {} != f3.n {}", f1.n, f3.n));
    }
    if groups == 0 || per_group == 0 {
        return Err("groups and per_group must be >= 1".into());
    }
    let sampler = RobpFourierSampler::new(f1.clone())?;
    let mut rng = SplitMix64::new(seed);
    let mut group_means = Vec::with_capacity(groups);
    let mut total_z = 0.0f64;
    let mut total_z2 = 0.0f64;

    for _ in 0..groups {
        let mut g_sum = 0.0f64;
        for _ in 0..per_group {
            let (y, w1_i256) = sampler.sample_i256(&mut rng);
            let w1 = w1_i256.to_f64();
            let w3 = robp_walsh_at_point_i256(f3, &y)?.to_f64();
            let s2 = if f2_eval(&y) { -1.0 } else { 1.0 };
            let z = s2 * (w3 / w1);
            g_sum += z;
            total_z += z;
            total_z2 += z * z;
        }
        group_means.push(g_sum / (per_group as f64));
    }

    Ok(summarize_groups(
        group_means,
        total_z,
        total_z2,
        groups * per_group,
    ))
}

// ============================================================================
// Exact FWHT Reference Evaluators (for Small-N Verification, N <= 20)
// ============================================================================

/// Exact unnormalized Walsh-Hadamard transform `W(f, y)` of a Boolean function on `n` bits.
pub fn exact_fwht_bool<F>(n: usize, f_eval: F) -> Vec<i128>
where
    F: Fn(usize) -> bool,
{
    let size = 1usize << n;
    let mut a = vec![0i128; size];
    for (x, slot) in a.iter_mut().enumerate() {
        *slot = bsign(f_eval(x));
    }
    fwht_i128(&mut a);
    a
}

/// Exact `2`-Forrelation amplitude `Phi_2(f, g)` via FWHT (`N <= 20`).
pub fn exact_2forr_fwht<G>(f: &Robp, g_eval: G) -> f64
where
    G: Fn(usize) -> bool,
{
    let n = f.n;
    let wf = exact_fwht_bool(n, |x| f.eval_u64(x as u64));
    let mut sum = 0i128;
    for (y, &w) in wf.iter().enumerate() {
        sum += w * bsign(g_eval(y));
    }
    (sum as f64) * (-1.5 * (n as f64)).exp2()
}

/// Exact `3`-Forrelation amplitude `Phi_3(f1, f2, f3)` via FWHT (`N <= 20`).
pub fn exact_3forr_fwht<F2>(f1: &Robp, f2_eval: F2, f3: &Robp) -> f64
where
    F2: Fn(usize) -> bool,
{
    assert_eq!(f1.n, f3.n);
    let n = f1.n;
    let w1 = exact_fwht_bool(n, |x| f1.eval_u64(x as u64));
    let w3 = exact_fwht_bool(n, |z| f3.eval_u64(z as u64));
    let mut sum = 0i128;
    for y in 0..(1usize << n) {
        sum += w1[y] * bsign(f2_eval(y)) * w3[y];
    }
    (sum as f64) * (-2.0 * (n as f64)).exp2()
}

/// Exact `4`-Forrelation amplitude `Phi_4(f1, f2, f3, f4)` via three FWHT passes (`N <= 20`).
pub fn exact_4forr_fwht<F2, F3>(f1: &Robp, f2_eval: F2, f3_eval: F3, f4: &Robp) -> f64
where
    F2: Fn(usize) -> bool,
    F3: Fn(usize) -> bool,
{
    assert_eq!(f1.n, f4.n);
    let n = f1.n;
    let mut v = exact_fwht_bool(n, |x| f1.eval_u64(x as u64));
    for (y, slot) in v.iter_mut().enumerate() {
        *slot *= bsign(f2_eval(y));
    }
    fwht_i128(&mut v);
    let w4 = exact_fwht_bool(n, |w| f4.eval_u64(w as u64));
    let mut sum = 0i128;
    for z in 0..(1usize << n) {
        sum += v[z] * bsign(f3_eval(z)) * w4[z];
    }
    (sum as f64) * (-2.5 * (n as f64)).exp2()
}

// ============================================================================
// Benchmark Permuted ROBP Constructors (Widths 2, 3, 4)
// ============================================================================

/// Width-4 permuted bent matching ROBP `b_m(x o pi) = xor_{j=0}^{m-1} (x_{order[2j]} & x_{order[2j+1]})`.
pub fn robp_permuted_bent_matching(m: usize, order: Vec<usize>) -> Result<Robp, String> {
    let n = 2 * m;
    if order.len() != n {
        return Err(format!("order length {} != 2*m {}", order.len(), n));
    }
    // State encoding: 2 * parity + prev_bit (0..4)
    let mut trans = Vec::with_capacity(n);
    for layer in 0..n {
        let mut tbl = vec![[0usize; 2]; 4];
        if layer % 2 == 0 {
            for par in 0..2 {
                for acc in 0..2 {
                    let s = 2 * par + acc;
                    tbl[s] = [2 * par, 2 * par + 1];
                }
            }
        } else {
            for par in 0..2 {
                for acc in 0..2 {
                    let s = 2 * par + acc;
                    let t0 = 2 * par;
                    let t1 = 2 * (par ^ acc);
                    tbl[s] = [t0, t1];
                }
            }
        }
        trans.push(tbl);
    }
    let robp = Robp {
        n,
        width: 4,
        order,
        start: 0,
        trans,
        accept: vec![false, false, true, true],
    };
    robp.validate()?;
    Ok(robp)
}

/// Width-2 ROBP computing the global conjunction `AND_n(x)` in any variable order.
pub fn robp_and_all(n: usize, order: Vec<usize>) -> Result<Robp, String> {
    let trans = vec![vec![[0, 0], [0, 1]]; n];
    let robp = Robp {
        n,
        width: 2,
        order,
        start: 1,
        trans,
        accept: vec![false, true],
    };
    robp.validate()?;
    Ok(robp)
}

/// Width-2 ROBP computing the linear parity `x . mask` in any variable order.
pub fn robp_linear_parity(mask: &[bool], order: Vec<usize>) -> Result<Robp, String> {
    let n = mask.len();
    let mut trans = Vec::with_capacity(n);
    for &var in &order {
        if var >= n {
            return Err(format!("order index {} >= n {}", var, n));
        }
        if mask[var] {
            trans.push(vec![[0, 1], [1, 0]]);
        } else {
            trans.push(vec![[0, 0], [1, 1]]);
        }
    }
    let robp = Robp {
        n,
        width: 2,
        order,
        start: 0,
        trans,
        accept: vec![false, true],
    };
    robp.validate()?;
    Ok(robp)
}

/// Width-4 non-local global symmetric ROBP computing `e_2(x) = xor_{i<j} x_i x_j`
/// (Hamming weight mod 4 in `{2, 3}`).
pub fn robp_mod4_e2(n: usize, order: Vec<usize>) -> Result<Robp, String> {
    let layer = vec![[0, 1], [1, 2], [2, 3], [3, 0]];
    let robp = Robp {
        n,
        width: 4,
        order,
        start: 0,
        trans: vec![layer; n],
        accept: vec![false, false, true, true],
    };
    robp.validate()?;
    Ok(robp)
}

/// Width-3 non-local degree-`n` ROBP computing `HammingWeight(x) mod 3 == 0`.
pub fn robp_mod3_global(n: usize, order: Vec<usize>) -> Result<Robp, String> {
    let layer = vec![[0, 1], [1, 2], [2, 0]];
    let robp = Robp {
        n,
        width: 3,
        order,
        start: 0,
        trans: vec![layer; n],
        accept: vec![true, false, false],
    };
    robp.validate()?;
    Ok(robp)
}

/// Width-4 degree-3 permuted ROBP computing the XOR of `triples` disjoint `AND_3` blocks
/// on `n = 3 * triples` variables in order `order`.
pub fn robp_disjoint_ccz(triples: usize, order: Vec<usize>) -> Result<Robp, String> {
    let n = 3 * triples;
    if order.len() != n {
        return Err(format!("order length {} != 3 * triples {}", order.len(), n));
    }
    // State = 2 * parity + alive_in_block (0..4)
    let mut trans = Vec::with_capacity(n);
    for layer in 0..n {
        let pos = layer % 3;
        let mut tbl = vec![[0usize; 2]; 4];
        for par in 0..2 {
            for acc in 0..2 {
                let s = 2 * par + acc;
                tbl[s] = match pos {
                    0 => [2 * par, 2 * par + 1],
                    1 => [2 * par, 2 * par + acc],
                    _ => [2 * par, 2 * (par ^ acc)],
                };
            }
        }
        trans.push(tbl);
    }
    let robp = Robp {
        n,
        width: 4,
        order,
        start: 0,
        trans,
        accept: vec![false, false, true, true],
    };
    robp.validate()?;
    Ok(robp)
}

/// Width-3 non-local degree-`n` Tribes ROBP: OR of `blocks` disjoint `AND_{block_len}` terms.
pub fn robp_tribes(blocks: usize, block_len: usize, order: Vec<usize>) -> Result<Robp, String> {
    let n = blocks * block_len;
    if block_len == 0 || order.len() != n {
        return Err(format!(
            "invalid tribes dimensions: blocks={}, block_len={}, order={}",
            blocks,
            block_len,
            order.len()
        ));
    }
    // States: 0 = no block satisfied yet & current block dead,
    //         1 = no block satisfied yet & current block alive,
    //         2 = some block already satisfied (absorbing accept).
    let mut trans = Vec::with_capacity(n);
    for layer in 0..n {
        let pos = layer % block_len;
        let last = pos + 1 == block_len;
        let tbl = if block_len == 1 {
            vec![[0, 2], [0, 2], [2, 2]]
        } else if pos == 0 {
            vec![[0, 1], [0, 1], [2, 2]]
        } else if last {
            vec![[0, 0], [0, 2], [2, 2]]
        } else {
            vec![[0, 0], [0, 1], [2, 2]]
        };
        trans.push(tbl);
    }
    let robp = Robp {
        n,
        width: 3,
        order,
        start: 1,
        trans,
        accept: vec![false, false, true],
    };
    robp.validate()?;
    Ok(robp)
}

/// Width-4 spiked subspace-bent ROBP: `k_fix` dummy zero-phase coordinates (forcing `y_i = 0`
/// in Fourier support, creating `2^{k_fix}`-amplitude Fourier spikes) followed by a bent
/// matching on the remaining `2 * m` coordinates (`n = k_fix + 2 * m`).
pub fn robp_spiked_subspace_bent(
    k_fix: usize,
    m: usize,
    order: Vec<usize>,
) -> Result<Robp, String> {
    let n = k_fix + 2 * m;
    if order.len() != n {
        return Err(format!("order length {} != k_fix + 2*m {}", order.len(), n));
    }
    let mut trans = Vec::with_capacity(n);
    for _ in 0..k_fix {
        // Identity layer: ignores these `k_fix` variables, so W(f, y) = 0 unless y_var = 0.
        trans.push(vec![[0, 0], [1, 1], [2, 2], [3, 3]]);
    }
    for layer in 0..(2 * m) {
        let mut tbl = vec![[0usize; 2]; 4];
        if layer % 2 == 0 {
            for par in 0..2 {
                for acc in 0..2 {
                    let s = 2 * par + acc;
                    tbl[s] = [2 * par, 2 * par + 1];
                }
            }
        } else {
            for par in 0..2 {
                for acc in 0..2 {
                    let s = 2 * par + acc;
                    tbl[s] = [2 * par, 2 * (par ^ acc)];
                }
            }
        }
        trans.push(tbl);
    }
    let robp = Robp {
        n,
        width: 4,
        order,
        start: 0,
        trans,
        accept: vec![false, false, true, true],
    };
    robp.validate()?;
    Ok(robp)
}

/// Width-4 horizontal brickwall perfect-matching bent ROBP on a `k x k` grid (`k` even).
/// Pairs `(r, 2j) -- (r, 2j+1)` on even rows and `(r, 2j+1) -- (r, (2j+2) % k)` on odd rows.
pub fn robp_brickwall_bent(k: usize) -> Result<Robp, String> {
    if k == 0 || k % 2 != 0 {
        return Err(format!("brickwall k must be positive even, got {}", k));
    }
    let mut order = Vec::with_capacity(k * k);
    for r in 0..k {
        if r % 2 == 0 {
            for c in 0..k {
                order.push(r * k + c);
            }
        } else {
            for c in 0..k {
                order.push(r * k + ((c + 1) % k));
            }
        }
    }
    robp_permuted_bent_matching((k * k) / 2, order)
}

/// Width-4 vertical column-path ROBP on a `k x k` grid:
/// `sum_{c=0}^{k-1} sum_{r=0}^{k-2} x_{r, c} x_{r+1, c}` read in column-major order.
pub fn robp_brickwall_vertical_paths(k: usize) -> Result<Robp, String> {
    if k == 0 {
        return Err("brickwall k must be >= 1".into());
    }
    let n = k * k;
    let mut order = Vec::with_capacity(n);
    let mut trans = Vec::with_capacity(n);
    for c in 0..k {
        for r in 0..k {
            order.push(r * k + c);
            let mut tbl = vec![[0usize; 2]; 4];
            if r == 0 {
                // Start of new column: reset previous bit to current bit, keep parity.
                for par in 0..2 {
                    for prev in 0..2 {
                        let s = 2 * par + prev;
                        tbl[s] = [2 * par, 2 * par + 1];
                    }
                }
            } else {
                // Edge (r-1, c) -- (r, c): XOR `prev & b` into parity, store `b` as new `prev`.
                for par in 0..2 {
                    for prev in 0..2 {
                        let s = 2 * par + prev;
                        tbl[s] = [2 * par, 2 * (par ^ prev) + 1];
                    }
                }
            }
            trans.push(tbl);
        }
    }
    let robp = Robp {
        n,
        width: 4,
        order,
        start: 0,
        trans,
        accept: vec![false, false, true, true],
    };
    robp.validate()?;
    Ok(robp)
}

// ============================================================================
// Discovery Probes: k = 4 Variance Blowup & Derandomization Barriers
// ============================================================================

/// Empirical second-moment comparison of natural classical estimators on a `4`-Forrelation
/// instance `(f1, f2, f3, f4)`.
#[derive(Clone, Debug)]
pub struct FourForrVarianceProbe {
    pub n: usize,
    pub uniform_mean: f64,
    pub uniform_second_moment: f64,
    pub ct_product_mean: f64,
    pub ct_product_second_moment: f64,
    pub nested_mean: f64,
    pub nested_second_moment: f64,
    pub nested_inner_samples: usize,
}

/// Run uniform-`(y, z)`, CT-product `P_1 x P_4`, and nested-`2-Forrelation` Monte Carlo
/// estimators on `Phi_4(f1, f2, f3, f4)` and report empirical means and second moments.
pub fn probe_4forr_samplers<F2, F3>(
    f1: &Robp,
    f2_eval: F2,
    f3_eval: F3,
    f4: &Robp,
    outer_samples: usize,
    nested_inner_samples: usize,
    seed: u64,
) -> Result<FourForrVarianceProbe, String>
where
    F2: Fn(&[bool]) -> bool,
    F3: Fn(&[bool]) -> bool,
{
    f1.validate()?;
    f4.validate()?;
    if f1.n != f4.n {
        return Err(format!("f1.n {} != f4.n {}", f1.n, f4.n));
    }
    let n = f1.n;
    let sampler1 = RobpFourierSampler::new(f1.clone())?;
    let sampler4 = RobpFourierSampler::new(f4.clone())?;
    let mut rng = SplitMix64::new(seed);
    let mut y_buf = vec![false; n];
    let mut z_buf = vec![false; n];

    let scale_unif = (-0.5 * (n as f64)).exp2();
    let scale_ct = (1.5 * (n as f64)).exp2();
    let scale_nested_inner = (-0.5 * (n as f64)).exp2();
    let scale_nested_outer = (n as f64).exp2();

    let mut u_sum = 0.0;
    let mut u_sq = 0.0;
    let mut ct_sum = 0.0;
    let mut ct_sq = 0.0;
    let mut nest_sum = 0.0;
    let mut nest_sq = 0.0;

    for _ in 0..outer_samples {
        // 1. Uniform (y, z)
        rng.fill_bits(&mut y_buf);
        rng.fill_bits(&mut z_buf);
        let wf1 = robp_walsh_at_point_i256(f1, &y_buf)?.to_f64();
        let wf4 = robp_walsh_at_point_i256(f4, &z_buf)?.to_f64();
        let dot = dot_slice(&y_buf, &z_buf);
        let phase = if f2_eval(&y_buf) ^ dot ^ f3_eval(&z_buf) {
            -1.0
        } else {
            1.0
        };
        let u_val = scale_unif * wf1 * wf4 * phase;
        u_sum += u_val;
        u_sq += u_val * u_val;

        // 2. CT-product P_1 x P_4
        let (ys, w1_i256) = sampler1.sample_i256(&mut rng);
        let (zs, w4_i256) = sampler4.sample_i256(&mut rng);
        let w1 = w1_i256.to_f64();
        let w4 = w4_i256.to_f64();
        let dot_s = dot_slice(&ys, &zs);
        let phase_s = if f2_eval(&ys) ^ dot_s ^ f3_eval(&zs) {
            -1.0
        } else {
            1.0
        };
        let ct_val = scale_ct * phase_s / (w1 * w4);
        ct_sum += ct_val;
        ct_sq += ct_val * ct_val;

        // 3. Nested: z ~ P_4, estimate Phi_2(f1, f2 ^ l_z) with nested_inner_samples draws of y
        let mut inner_acc = 0.0;
        for _ in 0..nested_inner_samples {
            rng.fill_bits(&mut y_buf);
            let wf1_in = robp_walsh_at_point_i256(f1, &y_buf)?.to_f64();
            let ph_in = if f2_eval(&y_buf) ^ dot_slice(&y_buf, &zs) {
                -1.0
            } else {
                1.0
            };
            inner_acc += scale_nested_inner * wf1_in * ph_in;
        }
        let phi2_est = inner_acc / (nested_inner_samples as f64);
        let s3 = if f3_eval(&zs) { -1.0 } else { 1.0 };
        let nest_val = (scale_nested_outer * s3 / w4) * phi2_est;
        nest_sum += nest_val;
        nest_sq += nest_val * nest_val;
    }

    let denom = outer_samples as f64;
    Ok(FourForrVarianceProbe {
        n,
        uniform_mean: u_sum / denom,
        uniform_second_moment: u_sq / denom,
        ct_product_mean: ct_sum / denom,
        ct_product_second_moment: ct_sq / denom,
        nested_mean: nest_sum / denom,
        nested_second_moment: nest_sq / denom,
        nested_inner_samples,
    })
}

#[inline]
fn dot_slice(a: &[bool], b: &[bool]) -> bool {
    let mut acc = false;
    for (&x, &y) in a.iter().zip(b.iter()) {
        acc ^= x & y;
    }
    acc
}

/// Generate all basis codewords of the self-dual Reed-Muller code `RM(r, 2r + 1)` on
/// `N = 2^{2r + 1}` bits, paired so bit `2*u` corresponds to `(u, 0)` and bit `2*u + 1`
/// corresponds to `(u, 1)` for `u in F_2^{2r}`.
///
/// Every codeword `y in RM(r, 2r + 1)` satisfies `b_{2^{2r}}(y) = 0`, while the uniform
/// distribution over `RM(r, 2r + 1)` is exactly `(2^{r+1} - 1)`-wise independent.
pub fn reed_muller_self_dual_basis(r: usize) -> Vec<u64> {
    let dim_u = 2 * r;
    let num_u = 1usize << dim_u;
    let n = 2 * num_u;
    assert!(n <= 64, "reed_muller_self_dual_basis requires 2^(2r+1) <= 64 (r <= 2)");

    let mut basis = Vec::new();
    // Polynomials f(u, t) = p(u) + t * q(u), deg(p) <= r, deg(q) <= r - 1.
    // Basis monomials in u (of Hamming weight <= r) give p(u): identical on (u, 0) and (u, 1).
    for mon in 0usize..num_u {
        if (mon.count_ones() as usize) <= r {
            let mut cw = 0u64;
            for u in 0..num_u {
                if (u & mon) == mon {
                    cw |= 1u64 << (2 * u);
                    cw |= 1u64 << (2 * u + 1);
                }
            }
            basis.push(cw);
        }
    }
    // Basis monomials t * mon_q with weight(mon_q) <= r - 1: active only on (u, 1).
    if r >= 1 {
        for mon in 0usize..num_u {
            if (mon.count_ones() as usize) <= r - 1 {
                let mut cw = 0u64;
                for u in 0..num_u {
                    if (u & mon) == mon {
                        cw |= 1u64 << (2 * u + 1);
                    }
                }
                basis.push(cw);
            }
        }
    }
    basis
}

/// Evaluate the bent matching `b_m(y) = xor_{j=0}^{m-1} (y_{2j} & y_{2j+1})` on a `u64` bitmask.
#[inline]
pub fn eval_bent_matching_u64(m: usize, y: u64) -> bool {
    let mut acc = false;
    for j in 0..m {
        let a = ((y >> (2 * j)) & 1) != 0;
        let b = ((y >> (2 * j + 1)) & 1) != 0;
        acc ^= a & b;
    }
    acc
}

/// Compute the minimal ROBP width of the XOR `f ^ g` in a given variable order (small `n <= 16`).
pub fn xor_min_robp_width(f: &Robp, g: &Robp, order: &[usize]) -> usize {
    assert_eq!(f.n, g.n);
    assert_eq!(order.len(), f.n);
    let n = f.n;
    min_robp_width(n, |bits| {
        let mut ext = 0u64;
        for (pos, &var) in order.iter().enumerate() {
            if ((bits >> pos) & 1) != 0 {
                ext |= 1u64 << var;
            }
        }
        f.eval_u64(ext) ^ g.eval_u64(ext)
    })
}
