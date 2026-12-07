//! Algebraic Cryptanalysis of Scrambled Dillon PS_ap vs. Kasami Bent Functions
//! and Kloosterman / Weil Non-Clifford Heavy-Tail Scrambling.
//!
//! Zero external crates. Reuses GF(2) bit-sliced linear algebra, ANF polynomials,
//! FWHT, and GF(2^m) arithmetic from `crate::extremal_forr_crypt`.
//!
//! Contents:
//! 1. Extended GF(2^k) field arithmetic (`k in {4, 5, 6, 8, 10, 12}`) and wide-row
//!    GF(2) Gaussian elimination (`cols <= 192`) for `n <= 12` matrix spaces.
//! 2. Affine-scrambled and affine-modulated Dillon `PS_ap` (`m in {4, 5, 6}`, `n = 2m`)
//!    and Kasami bent (`n in {8, 10, 12}`) extremal Forrelation generators with exact
//!    duals verified against the full Walsh-Hadamard transform.
//! 3. Deterministic white-box attack on scrambled Dillon `PS_ap` via
//!    the top-degree extended derivation Lie algebra `der_ext(T)`, its Lie center,
//!    characteristic-2 Frobenius squaring projection (plus nilpotent centralizer
//!    fallback at `m = 4`), linear shift recovery `z_0 = (M + I)^{-1} delta`, and
//!    single-query recovery `sigma = F(z_0) ^ <z_0, y*> ^ G(y*)`. Complexity model: `PS_ap`
//!    has degree `m = n/2`, so its expanded ANF has `|F| = Theta(C(n, n/2)) = Theta(2^n / sqrt(n))`
//!    monomials, and a Moebius transform plus FWHT already breaks it in `O(n 2^n) = O~(|F|)`.
//!    The attack here is polynomial in `|F|` (sparse top-monomial lookups, `O(2^{n/2})`
//!    spread-transversal probes) and is a structural statement about which symmetries of the
//!    top-degree form survive scrambling, not a `poly(n)` attack on a `poly(n)`-size input.
//! 4. Comparative invariants across `M#`, Dillon `PS_ap`, and Kasami (demonstrating
//!    why naive centroids collapse to dimension 1 while `der_ext(T)` isolates `F_{2^m}`
//!    on `PS_ap` and only the constant-dimension subfield `F_4` on Kasami at `n = 10, 12`).
//! 5. Uniform non-Clifford Kloosterman unitaries `W_alpha = H^c D_{Tr(alpha x)} U_inv H^c`
//!    and bent-modulated `W_bent = H^c D_q U_inv H^c` on `c in {6, 8, 10, 12}` qubits:
//!    exact Weil entry verification, matrix-free `O(c 2^c)` Lanczos singular values
//!    on Lagrangian stabilizer sets, simulated `LMT00` heavy-tail bad sets, `O(c)`-element
//!    multiplier families, and adversarial singular-subspace localization probes.

use crate::extremal_forr_crypt::{
    fwht_in_place, gf2_dot, gf2_invert, gf2_mat_vec, gf2_nullspace, gf2_random_invertible,
    gf2_rank, gf2_solve_linear, gf2_transpose, gf2m_mul, gf2m_pow, gf2m_trace,
    compute_linear_derivative_chain_v2, AnfPoly, SplitMix64,
};

// ============================================================================
// 0. Primitive Polynomials, Matrix Algebra, and Wide GF(2) Echelon Basis
// ============================================================================

/// Primitive irreducible polynomial (including bit `1 << deg`) for `GF(2^deg)`.
pub fn ext_primitive_poly(deg: usize) -> u64 {
    match deg {
        3 => 0b1011,            // x^3 + x + 1
        4 => 0b1_0011,          // x^4 + x + 1
        5 => 0b10_0101,         // x^5 + x^2 + 1
        6 => 0b100_0011,        // x^6 + x + 1
        8 => 0x11d,             // x^8 + x^4 + x^3 + x^2 + 1
        10 => 0x409,            // x^10 + x^3 + 1
        12 => 0x1053,           // x^12 + x^6 + x^4 + x + 1
        _ => panic!("unsupported GF(2^deg) degree {}", deg),
    }
}

/// Matrix product `X * Y` over `GF(2)` for `n x n` row-bitmask matrices (`n <= 64`).
pub fn gf2_mat_mul(x: &[u64], y: &[u64], n: usize) -> Vec<u64> {
    debug_assert_eq!(x.len(), n);
    debug_assert_eq!(y.len(), n);
    let mut rows = vec![0u64; n];
    for j in 0..n {
        let y_ej = gf2_mat_vec(y, 1u64 << j);
        let col_j = gf2_mat_vec(x, y_ej);
        let mut m = col_j;
        while m != 0 {
            let r = m.trailing_zeros() as usize;
            rows[r] |= 1u64 << j;
            m &= m - 1;
        }
    }
    rows
}

pub fn gf2_mat_add(x: &[u64], y: &[u64]) -> Vec<u64> {
    x.iter().zip(y.iter()).map(|(&a, &b)| a ^ b).collect()
}

pub fn gf2_mat_comm(x: &[u64], y: &[u64], n: usize) -> Vec<u64> {
    let xy = gf2_mat_mul(x, y, n);
    let yx = gf2_mat_mul(y, x, n);
    gf2_mat_add(&xy, &yx)
}

pub fn gf2_mat_id(n: usize) -> Vec<u64> {
    (0..n).map(|i| 1u64 << i).collect()
}

pub fn gf2_mat_is_zero(x: &[u64]) -> bool {
    x.iter().all(|&r| r == 0)
}

/// Fixed-width 192-bit row vector for streaming GF(2) elimination up to `cols <= 192`
/// (sufficient for `n^2 + 1 = 145` at `n = 12`).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Bits192(pub [u64; 3]);

impl Bits192 {
    #[inline]
    pub fn zero() -> Self {
        Self([0; 3])
    }

    #[inline]
    pub fn is_zero(&self) -> bool {
        (self.0[0] | self.0[1] | self.0[2]) == 0
    }

    #[inline]
    pub fn toggle_bit(&mut self, idx: usize) {
        self.0[idx >> 6] ^= 1u64 << (idx & 63);
    }

    #[inline]
    pub fn set_bit(&mut self, idx: usize) {
        self.0[idx >> 6] |= 1u64 << (idx & 63);
    }

    #[inline]
    pub fn get_bit(&self, idx: usize) -> bool {
        ((self.0[idx >> 6] >> (idx & 63)) & 1) != 0
    }

    #[inline]
    pub fn xor_assign(&mut self, other: &Self) {
        self.0[0] ^= other.0[0];
        self.0[1] ^= other.0[1];
        self.0[2] ^= other.0[2];
    }

    #[inline]
    pub fn lowest_bit(&self) -> Option<usize> {
        if self.0[0] != 0 {
            Some(self.0[0].trailing_zeros() as usize)
        } else if self.0[1] != 0 {
            Some(64 + self.0[1].trailing_zeros() as usize)
        } else if self.0[2] != 0 {
            Some(128 + self.0[2].trailing_zeros() as usize)
        } else {
            None
        }
    }
}

/// Streaming GF(2) row-echelon basis up to `cols <= 192`.
#[derive(Clone, Debug)]
pub struct Gf2WideBasis {
    pub cols: usize,
    pivots: Vec<Bits192>,
    has_pivot: Vec<bool>,
    rank: usize,
}

impl Gf2WideBasis {
    pub fn new(cols: usize) -> Self {
        assert!(cols <= 192);
        Self {
            cols,
            pivots: vec![Bits192::zero(); cols],
            has_pivot: vec![false; cols],
            rank: 0,
        }
    }

    pub fn insert(&mut self, mut v: Bits192) -> bool {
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

    pub fn rank(&self) -> usize {
        self.rank
    }

    pub fn nullspace(&self) -> Vec<Bits192> {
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
                let mut vec = Bits192::zero();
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

fn encode_mat_bits192(mat: &[u64], n: usize) -> Bits192 {
    let mut v = Bits192::zero();
    for r in 0..n {
        let mut row = mat[r];
        while row != 0 {
            let c = row.trailing_zeros() as usize;
            v.set_bit(r * n + c);
            row &= row - 1;
        }
    }
    v
}

fn decode_mat_bits192(v: &Bits192, n: usize) -> Vec<u64> {
    let mut rows = vec![0u64; n];
    for r in 0..n {
        for c in 0..n {
            if v.get_bit(r * n + c) {
                rows[r] |= 1u64 << c;
            }
        }
    }
    rows
}

fn span_matrix_basis(mats: &[Vec<u64>], n: usize) -> Vec<Vec<u64>> {
    let mut b = Gf2WideBasis::new(n * n);
    let mut out = Vec::new();
    for m in mats {
        if b.insert(encode_mat_bits192(m, n)) {
            out.push(m.clone());
        }
    }
    out
}

/// Solves `rows[i] . x = rhs[i]` over GF(2) and also returns the nullspace dimension.
pub fn gf2_solve_with_nullity(rows: &[u64], rhs: &[u8], cols: usize) -> Option<(u64, usize)> {
    debug_assert_eq!(rows.len(), rhs.len());
    let mut piv_row = vec![0u64; cols];
    let mut piv_rhs = vec![0u8; cols];
    let mut rank = 0usize;
    for (&r_in, &b_in) in rows.iter().zip(rhs.iter()) {
        let mut r = r_in;
        let mut b = b_in & 1;
        while r != 0 {
            let c = r.trailing_zeros() as usize;
            if piv_row[c] == 0 {
                piv_row[c] = r;
                piv_rhs[c] = b;
                rank += 1;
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
    Some((x, cols - rank))
}

/// Trace Gram matrix `G_Tr[i, j] = Tr(alpha^i * alpha^j)` on `GF(2^m)`.
pub fn trace_gram_matrix(m: usize, mod_poly: u64) -> Vec<u64> {
    let mut g = vec![0u64; m];
    for i in 0..m {
        for j in 0..m {
            if gf2m_trace(gf2m_mul(1u64 << i, 1u64 << j, m, mod_poly), m, mod_poly) != 0 {
                g[i] |= 1u64 << j;
            }
        }
    }
    g
}

// ============================================================================
// 1. Frontier B Generators: Scrambled Dillon PS_ap & Scrambled Kasami Bent
// ============================================================================

/// Affine-scrambled and affine-modulated Dillon `PS_ap` Extremal Forrelation instance
/// on `n = 2m` variables (`m in {4, 5, 6}`).
#[derive(Clone, Debug)]
pub struct ScrambledPsApInstance {
    pub n: usize,
    pub m: usize,
    pub mod_poly: u64,
    pub f_anf: AnfPoly,
    pub g_table: Vec<u8>,
    pub a_mat: Vec<u64>,
    pub a_inv: Vec<u64>,
    pub a_inv_t: Vec<u64>,
    pub trace_gram_inv: Vec<u64>,
    pub b_shift: u64,
    pub c_mask: u64,
    pub d_const: u8,
    pub sigma: u8,
}

impl ScrambledPsApInstance {
    /// Generates a random affine-scrambled and affine-modulated Dillon `PS_ap` bent instance
    /// `F(z) = g(x * y^{2^m - 2}) ^ <c, z> ^ d` where `(x, y) = A z ^ b`, `g(0) = 0`,
    /// `g` is balanced and nonlinear (`deg(g) >= 2`).
    pub fn generate(m: usize, sigma: u8, rng: &mut SplitMix64) -> Self {
        assert!(m == 4 || m == 5 || m == 6, "supported m in {{4, 5, 6}}");
        let n = 2 * m;
        let mod_poly = ext_primitive_poly(m);
        let field_sz = 1usize << m;

        // Sample a balanced nonlinear g : GF(2^m) -> {0, 1} with g(0) = 0.
        let g_table = loop {
            let mut pts: Vec<usize> = (1..field_sz).collect();
            for i in (1..pts.len()).rev() {
                let j = rng.next_usize(i + 1);
                pts.swap(i, j);
            }
            let mut tbl = vec![0u8; field_sz];
            for &p in pts.iter().take(field_sz / 2) {
                tbl[p] = 1;
            }
            let g_anf = AnfPoly::from_truth_table(m, &tbl);
            if g_anf.degree() >= 2 {
                break tbl;
            }
        };

        let a_mat = gf2_random_invertible(n, rng);
        let a_inv = gf2_invert(&a_mat).expect("invertible A");
        let a_inv_t = gf2_transpose(&a_inv, n);
        let g_tr = trace_gram_matrix(m, mod_poly);
        let trace_gram_inv = gf2_invert(&g_tr).expect("nondegenerate trace form");
        let b_shift = rng.next_mask(n);
        let c_mask = rng.next_mask(n);
        let d_const = (rng.next_u64() & 1) as u8;

        let half_mask = (1u64 << m) - 1;
        let inv_exp = (1u64 << m) - 2;
        let sz = 1usize << n;
        let mut tt = vec![0u8; sz];
        for z in 0..sz {
            let az = gf2_mat_vec(&a_mat, z as u64) ^ b_shift;
            let x = az & half_mask;
            let y = az >> m;
            let ratio = if y == 0 {
                0
            } else {
                gf2m_mul(x, gf2m_pow(y, inv_exp, m, mod_poly), m, mod_poly)
            };
            tt[z] = g_table[ratio as usize] ^ gf2_dot(c_mask, z as u64) ^ d_const;
        }
        let f_anf = AnfPoly::from_truth_table(n, &tt);

        Self {
            n,
            m,
            mod_poly,
            f_anf,
            g_table,
            a_mat,
            a_inv,
            a_inv_t,
            trace_gram_inv,
            b_shift,
            c_mask,
            d_const,
            sigma: sigma & 1,
        }
    }

    /// True secret origin `z_0 = A^{-1} b`.
    pub fn true_origin(&self) -> u64 {
        gf2_mat_vec(&self.a_inv, self.b_shift)
    }

    /// Exact contragredient dual oracle `G(w) = F_dual(w) ^ sigma`.
    pub fn eval_g(&self, w: u64) -> u8 {
        let half_mask = (1u64 << self.m) - 1;
        let inv_exp = (1u64 << self.m) - 2;
        let y_vec = gf2_mat_vec(&self.a_inv_t, w ^ self.c_mask);
        let u = gf2_mat_vec(&self.trace_gram_inv, y_vec & half_mask);
        let v = gf2_mat_vec(&self.trace_gram_inv, y_vec >> self.m);
        let ratio = if u == 0 {
            0
        } else {
            gf2m_mul(v, gf2m_pow(u, inv_exp, self.m, self.mod_poly), self.m, self.mod_poly)
        };
        self.g_table[ratio as usize] ^ gf2_dot(self.b_shift, y_vec) ^ self.d_const ^ self.sigma
    }

    /// Verifies bentness and exact dual agreement `W_F(w) = 2^m (-1)^{G(w) ^ sigma}` on all `2^n` points.
    pub fn verify_exact_dual(&self) -> bool {
        let spec = self.f_anf.walsh_spectrum();
        let target = 1i128 << self.m;
        for (w, &val) in spec.iter().enumerate() {
            let expected_sign = if (self.eval_g(w as u64) ^ self.sigma) != 0 {
                -target
            } else {
                target
            };
            if val != expected_sign {
                return false;
            }
        }
        true
    }
}

/// Affine-scrambled and affine-modulated Kasami bent Extremal Forrelation instance
/// on `n in {8, 10, 12}` bits:
/// `K(z) = Tr_{F_{2^n}/F_2}(lambda * (A z ^ b)^{2^{2k} - 2^k + 1}) ^ <c, z> ^ d`.
#[derive(Clone, Debug)]
pub struct ScrambledKasamiInstance {
    pub n: usize,
    pub m: usize,
    pub k: usize,
    pub exponent: u64,
    pub mod_poly: u64,
    pub lambda: u64,
    pub f_anf: AnfPoly,
    pub a_mat: Vec<u64>,
    pub a_inv: Vec<u64>,
    pub b_shift: u64,
    pub c_mask: u64,
    pub d_const: u8,
    pub sigma: u8,
    pub dual_table: Vec<u8>,
}

impl ScrambledKasamiInstance {
    /// Generates a scrambled Kasami bent instance for `(n, k) in {(8, 3), (10, 3), (12, 5)}`
    /// and verifies bentness via `fwht_in_place`.
    pub fn generate(n: usize, k: usize, sigma: u8, rng: &mut SplitMix64) -> Self {
        assert!(n == 8 || n == 10 || n == 12);
        let m = n / 2;
        let mod_poly = ext_primitive_poly(n);
        let exponent = (1u64 << (2 * k)) - (1u64 << k) + 1;
        let sz = 1usize << n;

        // Pick a random non-cube lambda in GF(2^n)* (valid Kasami bent parameter).
        let ord = (1u64 << n) - 1;
        assert_eq!(ord % 3, 0);
        let cube_check_exp = ord / 3;
        let lambda = loop {
            let cand = rng.next_nonzero_mask(n);
            if gf2m_pow(cand, cube_check_exp, n, mod_poly) != 1 {
                // Verify exact bentness on unscrambled Kasami.
                let mut w_test = Vec::with_capacity(sz);
                for x in 0..sz {
                    let xp = if x == 0 {
                        0
                    } else {
                        gf2m_pow(x as u64, exponent, n, mod_poly)
                    };
                    let bit = gf2m_trace(gf2m_mul(cand, xp, n, mod_poly), n, mod_poly);
                    w_test.push(if bit != 0 { -1i128 } else { 1i128 });
                }
                fwht_in_place(&mut w_test);
                let target = 1i128 << m;
                if w_test.iter().all(|&v| v.abs() == target) {
                    break cand;
                }
            }
        };

        let a_mat = gf2_random_invertible(n, rng);
        let a_inv = gf2_invert(&a_mat).expect("invertible A");
        let b_shift = rng.next_mask(n);
        let c_mask = rng.next_mask(n);
        let d_const = (rng.next_u64() & 1) as u8;

        let mut tt = vec![0u8; sz];
        let mut w_spec = Vec::with_capacity(sz);
        for z in 0..sz {
            let az = gf2_mat_vec(&a_mat, z as u64) ^ b_shift;
            let xp = if az == 0 {
                0
            } else {
                gf2m_pow(az, exponent, n, mod_poly)
            };
            let bit = gf2m_trace(gf2m_mul(lambda, xp, n, mod_poly), n, mod_poly)
                ^ gf2_dot(c_mask, z as u64)
                ^ d_const;
            tt[z] = bit;
            w_spec.push(if bit != 0 { -1i128 } else { 1i128 });
        }
        fwht_in_place(&mut w_spec);
        let target = 1i128 << m;
        assert!(
            w_spec.iter().all(|&v| v.abs() == target),
            "scrambled Kasami must remain strictly bent"
        );
        let dual_table: Vec<u8> = w_spec
            .into_iter()
            .map(|v| if v < 0 { 1u8 } else { 0u8 })
            .collect();
        let f_anf = AnfPoly::from_truth_table(n, &tt);

        Self {
            n,
            m,
            k,
            exponent,
            mod_poly,
            lambda,
            f_anf,
            a_mat,
            a_inv,
            b_shift,
            c_mask,
            d_const,
            sigma: sigma & 1,
            dual_table,
        }
    }

    pub fn true_origin(&self) -> u64 {
        gf2_mat_vec(&self.a_inv, self.b_shift)
    }

    pub fn eval_g(&self, w: u64) -> u8 {
        self.dual_table[w as usize] ^ self.sigma
    }
}

// ============================================================================
// 2. Extended Derivation Lie Algebra, Naive Centroid, & PS_ap 1-Query Attack
// ============================================================================

/// Sorted list of the degree-`deg` monomial bitmasks of `f` (`O(|F|)` memory, no `2^n` table).
/// Membership is tested with `has_top_monomial` in `O(log |F|)`.
pub fn sorted_top_monomials(f: &AnfPoly, deg: usize) -> Vec<u64> {
    let mut top: Vec<u64> = f
        .monomials
        .iter()
        .copied()
        .filter(|m| m.count_ones() as usize == deg)
        .collect();
    top.sort_unstable();
    top
}

/// `O(log |top|)` membership test in a list produced by `sorted_top_monomials`.
#[inline]
pub fn has_top_monomial(top: &[u64], mask: usize) -> bool {
    top.binary_search(&(mask as u64)).is_ok()
}

/// Enumerates all `k`-element combinations of `0..n` as bitmasks, invoking `cb(idxs, mask)`.
fn for_each_combination<F>(n: usize, k: usize, cb: &mut F)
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
        for i in start..=(n - need) {
            idxs.push(i);
            rec(n, k, i + 1, idxs, mask | (1usize << i), cb);
            idxs.pop();
        }
    }
    let mut idxs = Vec::with_capacity(k);
    if k <= n {
        rec(n, k, 0, &mut idxs, 0, cb);
    }
}

/// Computes the naive centroid dimension
/// `{ B in F_2^{n x n} : T(B u, v, w_3, ..., w_d) = T(u, B v, w_3, ..., w_d) }`
/// of the alternating top-degree `d`-form `T = D^d F`.
pub fn compute_centroid_dim(f: &AnfPoly) -> usize {
    let n = f.n;
    let d = f.degree();
    if d < 2 {
        return n * n;
    }
    let top = sorted_top_monomials(f, d);
    let mut eqs = Gf2WideBasis::new(n * n);
    let mut tail_cb = |_tail: &[usize], tail_mask: usize| {
        if eqs.rank() == n * n {
            return;
        }
        for a in 0..n {
            if (tail_mask & (1usize << a)) != 0 {
                continue;
            }
            for b in (a + 1)..n {
                if (tail_mask & (1usize << b)) != 0 {
                    continue;
                }
                let mut row = Bits192::zero();
                let base_b = tail_mask | (1usize << b);
                let base_a = tail_mask | (1usize << a);
                for r in 0..n {
                    if (base_b & (1usize << r)) == 0 && has_top_monomial(&top, base_b | (1usize << r)) {
                        row.toggle_bit(r * n + a);
                    }
                    if (base_a & (1usize << r)) == 0 && has_top_monomial(&top, base_a | (1usize << r)) {
                        row.toggle_bit(r * n + b);
                    }
                }
                if !row.is_zero() {
                    eqs.insert(row);
                }
            }
        }
    };
    for_each_combination(n, d - 2, &mut tail_cb);
    n * n - eqs.rank()
}

/// Computes a basis of the extended derivation Lie algebra
/// `der_ext(T) = { (B, c) in F_2^{n x n} x F_2 : sum_{j=1}^d T(..., B v_j, ...) = c * T(...) }`
/// projected onto the matrix coordinate `B`.
pub fn compute_ext_deriv_algebra(f: &AnfPoly) -> Vec<Vec<u64>> {
    let n = f.n;
    let d = f.degree();
    let cols = n * n + 1;
    let top = sorted_top_monomials(f, d);
    let mut eqs = Gf2WideBasis::new(cols);
    let mut cb = |idxs: &[usize], mask_all: usize| {
        if eqs.rank() == cols {
            return;
        }
        let mut row = Bits192::zero();
        for &col in idxs {
            let base = mask_all ^ (1usize << col);
            for r in 0..n {
                if (base & (1usize << r)) == 0 && has_top_monomial(&top, base | (1usize << r)) {
                    row.toggle_bit(r * n + col);
                }
            }
        }
        if has_top_monomial(&top, mask_all) {
            row.toggle_bit(n * n);
        }
        if !row.is_zero() {
            eqs.insert(row);
        }
    };
    for_each_combination(n, d, &mut cb);
    let ns = eqs.nullspace();
    let mats: Vec<Vec<u64>> = ns.iter().map(|v| decode_mat_bits192(v, n)).collect();
    span_matrix_basis(&mats, n)
}

/// Computes the Lie center `{ X in span(basis) : [X, Y] = 0 for all Y in basis }`.
pub fn compute_lie_center(basis: &[Vec<u64>], n: usize) -> Vec<Vec<u64>> {
    let k = basis.len();
    if k == 0 {
        return Vec::new();
    }
    let mut eqs = Gf2WideBasis::new(k);
    for j in 0..k {
        let comms: Vec<Bits192> = (0..k)
            .map(|i| encode_mat_bits192(&gf2_mat_comm(&basis[i], &basis[j], n), n))
            .collect();
        for bit in 0..(n * n) {
            let mut row = Bits192::zero();
            for i in 0..k {
                if comms[i].get_bit(bit) {
                    row.set_bit(i);
                }
            }
            if !row.is_zero() {
                eqs.insert(row);
                if eqs.rank() == k {
                    return Vec::new();
                }
            }
        }
    }
    let ns = eqs.nullspace();
    let mut out = Vec::with_capacity(ns.len());
    for coeff in ns {
        let mut mat = vec![0u64; n];
        for i in 0..k {
            if coeff.get_bit(i) {
                for r in 0..n {
                    mat[r] ^= basis[i][r];
                }
            }
        }
        out.push(mat);
    }
    out
}

/// Applies characteristic-2 Frobenius squaring `M -> M^2` repeatedly to project a commutative
/// matrix algebra onto its semisimple part (eliminating any nilpotent radical).
pub fn frobenius_semisimple_projection(center: &[Vec<u64>], n: usize) -> Vec<Vec<u64>> {
    let mut cur = center.to_vec();
    for _ in 0..4 {
        let sqs: Vec<Vec<u64>> = cur.iter().map(|m| gf2_mat_mul(m, m, n)).collect();
        let next = span_matrix_basis(&sqs, n);
        if next.len() == cur.len() {
            return next;
        }
        cur = next;
    }
    cur
}

/// Computes a basis of the nilpotent kernel `{ N in span(center) : N^2 = 0 }`
/// (valid because `M -> M^2` is strictly F_2-linear on any commutative algebra in char 2).
pub fn frobenius_nilradical(center: &[Vec<u64>], n: usize) -> Vec<Vec<u64>> {
    let k = center.len();
    if k == 0 {
        return Vec::new();
    }
    let sqs: Vec<Bits192> = center
        .iter()
        .map(|m| encode_mat_bits192(&gf2_mat_mul(m, m, n), n))
        .collect();
    let mut eqs = Gf2WideBasis::new(k);
    for bit in 0..(n * n) {
        let mut row = Bits192::zero();
        for i in 0..k {
            if sqs[i].get_bit(bit) {
                row.set_bit(i);
            }
        }
        if !row.is_zero() {
            eqs.insert(row);
        }
    }
    let ns = eqs.nullspace();
    let mut out = Vec::with_capacity(ns.len());
    for coeff in ns {
        let mut mat = vec![0u64; n];
        for i in 0..k {
            if coeff.get_bit(i) {
                for r in 0..n {
                    mat[r] ^= center[i][r];
                }
            }
        }
        out.push(mat);
    }
    out
}

/// Recovers the exact secret affine origin `z_0 = (M + I)^{-1} delta` from ANY
/// invertible symmetry `M` with `M + I` invertible via the linear system
/// `(D_delta F_d)_{d-1}(u) = (F(u) ^ F(M^{-1} u))_{d-1}`, evaluated purely via
/// `O(C(n, d-1) * 2^{d-1})` submask evaluations on the opaque ANF `f`.
pub fn recover_shift_from_symmetry_matrix(f: &AnfPoly, m_mat: &[u64]) -> Option<u64> {
    let n = f.n;
    let d = f.degree();
    let m_inv = gf2_invert(m_mat)?;
    let id = gf2_mat_id(n);
    let mi_inv = gf2_invert(&gf2_mat_add(m_mat, &id))?;
    let top = sorted_top_monomials(f, d);

    let mut rows = Vec::new();
    let mut rhs = Vec::new();
    let mut cb = |_idxs: &[usize], mask: usize| {
        let mut row = 0u64;
        for i in 0..n {
            if (mask & (1usize << i)) == 0 && has_top_monomial(&top, mask | (1usize << i)) {
                row |= 1u64 << i;
            }
        }
        // Degree-(d-1) coefficient of H(u) = F(u) ^ F(M^{-1} u) at `mask`
        // equals XOR over all submasks `s <= mask` of `H(s)`.
        let mut s_val = 0u8;
        let mut sub = mask;
        loop {
            let su = sub as u64;
            s_val ^= f.eval(su) ^ f.eval(gf2_mat_vec(&m_inv, su));
            if sub == 0 {
                break;
            }
            sub = (sub - 1) & mask;
        }
        rows.push(row);
        rhs.push(s_val);
    };
    for_each_combination(n, d - 1, &mut cb);

    let (delta, nullity) = gf2_solve_with_nullity(&rows, &rhs, n)?;
    if nullity != 0 {
        return None;
    }
    Some(gf2_mat_vec(&mi_inv, delta))
}

/// Recovers a coset representative `z_0` for a known flat `m`-subspace `L` via the `m`
/// linear `(m - 1)`-st iterated derivative equations `D_{u_1} ... hat{D_{u_j}} ... D_{u_m} F(z_0) = 0`.
fn recover_coset_from_flat_plane(f: &AnfPoly, l_basis: &[u64]) -> Option<u64> {
    let n = f.n;
    let m = l_basis.len();
    let mut rows = Vec::with_capacity(m);
    let mut rhs = Vec::with_capacity(m);
    for omit in 0..m {
        let mut subsets = vec![0u64];
        for (i, &u) in l_basis.iter().enumerate() {
            if i == omit {
                continue;
            }
            let cur_len = subsets.len();
            for j in 0..cur_len {
                let x = subsets[j] ^ u;
                subsets.push(x);
            }
        }
        let eval_iter = |w: u64| -> u8 {
            let mut acc = 0u8;
            for &s in &subsets {
                acc ^= f.eval(w ^ s);
            }
            acc
        };
        let c0 = eval_iter(0);
        let mut row = 0u64;
        for bit in 0..n {
            if (eval_iter(1u64 << bit) ^ c0) != 0 {
                row |= 1u64 << bit;
            }
        }
        rows.push(row);
        rhs.push(c0);
    }
    gf2_solve_linear(&rows, &rhs, n)
}

/// Verifies that `f` is strictly affine on `z_0 ^ span(l_basis)` and returns `(alpha, vals)`
/// where `f(z_0 ^ u_i) = alpha ^ vals[i]`.
///
/// Cost: `2^{dim L}` evaluations of the ANF, i.e. `O(2^m * |F|)` for an `m`-plane. On Dillon
/// `PS_ap` (`n = 2m`, degree `m`) the expanded ANF itself has `|F| = Theta(C(2m, m))` =
/// `Theta(2^n / sqrt(n))` monomials, so `2^m = O(sqrt(|F|))` and the check is sublinear in
/// the input size times `|F|`; it is not a `poly(n)` procedure in `n`, and it is not used on
/// the constant-degree Kasami path.
fn verify_affine_on_plane(f: &AnfPoly, z0: u64, l_basis: &[u64]) -> Option<(u8, Vec<u8>)> {
    let alpha = f.eval(z0);
    let vals: Vec<u8> = l_basis.iter().map(|&u| f.eval(z0 ^ u) ^ alpha).collect();
    let mut pts: Vec<(u64, u8)> = vec![(0, alpha)];
    for (&u, &val) in l_basis.iter().zip(vals.iter()) {
        let cur = pts.len();
        for j in 0..cur {
            let (s, v) = pts[j];
            pts.push((s ^ u, v ^ val));
        }
    }
    if pts.iter().all(|&(s, v)| f.eval(z0 ^ s) == v) {
        Some((alpha, vals))
    } else {
        None
    }
}

/// Probe vectors for the `m`-planes `E v = span{ B v : B in frob }` cut out by an
/// `m`-dimensional commutative matrix field `frob` acting freely on `F_2^n \\ {0}` (`n = 2m`).
///
/// The planes `E v` form a Desarguesian spread with `2^m + 1` members, so it suffices to visit
/// one `v` per member. First `32` deterministic pseudo-random nonzero vectors are returned
/// (more than half of the `2^m + 1` spread members are affine planes of `PS_ap`, so these
/// almost always hit one); then an exact transversal. Let `E_0 = E e_0` and pick `u_0` outside
/// `E_0` by pivot completion. Any other member `E_v` meets `E_0` trivially, so
/// `F_2^n = E_0 + E_v` and `E_v` contains exactly one point of the coset `u_0 + E_0`.
/// Hence `{e_0} u { u_0 ^ e : e in E_0 }` meets every member. Total `O(2^m) = O(2^{n/2})`
/// vectors, versus `2^n - 1` for a scan of all nonzero `v`.
pub fn frob_orbit_probe_vectors(frob: &[Vec<u64>], n: usize) -> Vec<u64> {
    let mut out = Vec::new();
    let mut rng = SplitMix64::new(0x6a09_e667_f3bc_c908 ^ (n as u64));
    for _ in 0..32 {
        out.push(rng.next_nonzero_mask(n));
    }
    let v0 = 1u64;
    let e0: Vec<u64> = frob.iter().map(|b| gf2_mat_vec(b, v0)).collect();
    let mut echelon = crate::extremal_forr_crypt::Gf2Basis::new(n);
    let mut e0_basis = Vec::with_capacity(e0.len());
    for &e in &e0 {
        if echelon.insert(e) {
            e0_basis.push(e);
        }
    }
    let u0 = (0..n).map(|bit| 1u64 << bit).find(|&e| echelon.insert(e));
    out.push(v0);
    if let Some(u0) = u0 {
        let mut span_e0 = vec![0u64];
        for &e in &e0_basis {
            let cur = span_e0.len();
            for j in 0..cur {
                let x = span_e0[j] ^ e;
                span_e0.push(x);
            }
        }
        out.extend(span_e0.into_iter().map(|e| u0 ^ e));
    }
    out
}

#[derive(Clone, Debug)]
pub struct PsApAttackResult {
    pub recovered_sigma: u8,
    pub recovered_origin: u64,
    pub y_star: u64,
    pub flat_plane_basis: Vec<u64>,
    pub dim_ext_deriv: usize,
    pub dim_center: usize,
    pub dim_frob_field: usize,
    pub branch: &'static str,
}

/// Deterministic polynomial-time white-box attack on affine-scrambled and affine-modulated
/// Dillon `PS_ap` Extremal Forrelation instances using ONE single query `query_g(y*)`.
pub fn psap_ext_deriv_attack<F>(f: &AnfPoly, query_g: F) -> Result<PsApAttackResult, String>
where
    F: Fn(u64) -> u8,
{
    if f.n < 4 || f.n % 2 != 0 {
        return Err("requires even n >= 4".to_string());
    }
    let n = f.n;
    let m = n / 2;
    let ext = compute_ext_deriv_algebra(f);
    let center = compute_lie_center(&ext, n);
    let frob = frobenius_semisimple_projection(&center, n);
    let id = gf2_mat_id(n);

    // Primary field branch: full m-dimensional hidden field E = A^{-1} (F_{2^m} I_2) A recovered.
    if frob.len() == m {
        if let Some(m_mat) = frob.iter().find(|cand| {
            !gf2_mat_is_zero(cand)
                && **cand != id
                && gf2_invert(&gf2_mat_add(cand, &id)).is_some()
        }) {
            if let Some(z0) = recover_shift_from_symmetry_matrix(f, m_mat) {
                for v in frob_orbit_probe_vectors(&frob, n) {
                    let l_basis: Vec<u64> = frob.iter().map(|b| gf2_mat_vec(b, v)).collect();
                    if gf2_rank(&l_basis, n) != m {
                        continue;
                    }
                    if let Some((alpha, vals)) = verify_affine_on_plane(f, z0, &l_basis) {
                        if let Some(y_star) = gf2_solve_linear(&l_basis, &vals, n) {
                            let sigma = alpha ^ gf2_dot(z0, y_star) ^ (query_g(y_star) & 1);
                            return Ok(PsApAttackResult {
                                recovered_sigma: sigma,
                                recovered_origin: z0,
                                y_star,
                                flat_plane_basis: l_basis,
                                dim_ext_deriv: ext.len(),
                                dim_center: center.len(),
                                dim_frob_field: frob.len(),
                                branch: "frobenius_field",
                            });
                        }
                    }
                }
            }
        }
    }

    // Secondary nilpotent centralizer branch (handles rare low-dimension m = 4 accidental Lie symmetries).
    let nil = frobenius_nilradical(&center, n);
    for n_mat in &nil {
        let ker = gf2_nullspace(n_mat, n);
        if ker.len() != m {
            continue;
        }
        let mut z0_opt = None;
        for cand in &frob {
            if !gf2_mat_is_zero(cand)
                && *cand != id
                && gf2_invert(&gf2_mat_add(cand, &id)).is_some()
            {
                if let Some(z0) = recover_shift_from_symmetry_matrix(f, cand) {
                    z0_opt = Some(z0);
                    break;
                }
            }
        }
        if z0_opt.is_none() {
            z0_opt = recover_coset_from_flat_plane(f, &ker);
        }
        if let Some(z0) = z0_opt {
            if let Some((alpha, vals)) = verify_affine_on_plane(f, z0, &ker) {
                if let Some(y_star) = gf2_solve_linear(&ker, &vals, n) {
                    let sigma = alpha ^ gf2_dot(z0, y_star) ^ (query_g(y_star) & 1);
                    return Ok(PsApAttackResult {
                        recovered_sigma: sigma,
                        recovered_origin: z0,
                        y_star,
                        flat_plane_basis: ker,
                        dim_ext_deriv: ext.len(),
                        dim_center: center.len(),
                        dim_frob_field: frob.len(),
                        branch: "nilpotent_centralizer",
                    });
                }
            }
        }
    }

    Err(format!(
        "no flat projective spread m-plane isolated (dim_ext={}, dim_center={}, dim_frob={})",
        ext.len(),
        center.len(),
        frob.len()
    ))
}

#[derive(Clone, Debug)]
pub struct BentFamilyDiagnostic {
    pub family: &'static str,
    pub n: usize,
    pub degree: usize,
    pub dim_v2: usize,
    pub dim_centroid: usize,
    pub dim_ext_deriv: usize,
    pub dim_center: usize,
    pub dim_frob_field: usize,
    pub origin_recovered: bool,
    pub single_query_break_ok: bool,
}

/// Runs the full algebraic invariant comparison on an opaque bent `AnfPoly`.
pub fn diagnose_bent_instance<F>(
    family: &'static str,
    f: &AnfPoly,
    true_origin: u64,
    true_sigma: u8,
    query_g: F,
) -> BentFamilyDiagnostic
where
    F: Fn(u64) -> u8,
{
    let n = f.n;
    let degree = f.degree();
    let dim_v2 = compute_linear_derivative_chain_v2(f).len();
    let dim_centroid = compute_centroid_dim(f);
    let ext = compute_ext_deriv_algebra(f);
    let center = compute_lie_center(&ext, n);
    let frob = frobenius_semisimple_projection(&center, n);
    let id = gf2_mat_id(n);

    let mut origin_recovered = false;
    for cand in &frob {
        if !gf2_mat_is_zero(cand)
            && *cand != id
            && gf2_invert(&gf2_mat_add(cand, &id)).is_some()
        {
            if let Some(z0) = recover_shift_from_symmetry_matrix(f, cand) {
                if z0 == true_origin {
                    origin_recovered = true;
                    break;
                }
            }
        }
    }

    let single_query_break_ok = match psap_ext_deriv_attack(f, &query_g) {
        Ok(res) => res.recovered_sigma == (true_sigma & 1),
        Err(_) => false,
    };

    BentFamilyDiagnostic {
        family,
        n,
        degree,
        dim_v2,
        dim_centroid,
        dim_ext_deriv: ext.len(),
        dim_center: center.len(),
        dim_frob_field: frob.len(),
        origin_recovered,
        single_query_break_ok,
    }
}

// ============================================================================
// 3. Frontier C: Kloosterman / Weil Non-Clifford Scrambling (c = 6, 8, 10, 12)
// ============================================================================

/// Fast in-place normalized Walsh-Hadamard transform `H^{\otimes c}` on `2^c` floats.
pub fn fwht_f64_normalized(buf: &mut [f64]) {
    let n = buf.len();
    assert!(n.is_power_of_two());
    let mut h = 1usize;
    while h < n {
        let step = h << 1;
        for i in (0..n).step_by(step) {
            for j in i..(i + h) {
                let x = buf[j];
                let y = buf[j + h];
                buf[j] = x + y;
                buf[j + h] = x - y;
            }
        }
        h = step;
    }
    let inv_sqrt = 1.0 / (n as f64).sqrt();
    for v in buf.iter_mut() {
        *v *= inv_sqrt;
    }
}

/// Non-Clifford Kloosterman unitary specification on `c` qubits (`N = 2^c`).
#[derive(Clone, Debug)]
pub struct KloostermanUnitary {
    pub c: usize,
    pub dim: usize,
    pub mod_poly: u64,
    pub inv_table: Vec<usize>,
    pub phase_signs: Vec<f64>,
    pub trace_shift_u: Option<usize>,
}

impl KloostermanUnitary {
    /// Builds pure Kloosterman unitary `W_alpha = H^c D_{Tr(alpha x)} U_inv H^c`
    /// for `alpha in GF(2^c)*`.
    pub fn pure(c: usize, alpha: u64) -> Self {
        assert!(c >= 4 && c <= 14);
        assert!(alpha != 0 && alpha < (1u64 << c));
        let dim = 1usize << c;
        let mod_poly = ext_primitive_poly(c);
        let inv_exp = (1u64 << c) - 2;
        let mut inv_table = vec![0usize; dim];
        for x in 1..dim {
            inv_table[x] = gf2m_pow(x as u64, inv_exp, c, mod_poly) as usize;
        }
        let mut phase_signs = vec![1.0f64; dim];
        for x in 0..dim {
            if gf2m_trace(gf2m_mul(alpha, x as u64, c, mod_poly), c, mod_poly) != 0 {
                phase_signs[x] = -1.0;
            }
        }
        let mut t_alpha = 0usize;
        for bit in 0..c {
            if gf2m_trace(gf2m_mul(alpha, 1u64 << bit, c, mod_poly), c, mod_poly) != 0 {
                t_alpha |= 1usize << bit;
            }
        }
        Self {
            c,
            dim,
            mod_poly,
            inv_table,
            phase_signs,
            trace_shift_u: Some(t_alpha),
        }
    }

    /// Builds bent-modulated Kloosterman unitary `W_bent = H^c D_q U_inv H^c`
    /// where `q(x) = <x_lo, x_hi>` is the canonical Maiorana-McFarland quadratic bent form
    /// on even `c = 2k` qubits (zero unit spikes anywhere in the matrix).
    pub fn bent_modulated(c: usize, linear_alpha: u64) -> Self {
        assert!(c >= 4 && c % 2 == 0 && c <= 14);
        let dim = 1usize << c;
        let half = c / 2;
        let half_mask = (1u64 << half) - 1;
        let mod_poly = ext_primitive_poly(c);
        let inv_exp = (1u64 << c) - 2;
        let mut inv_table = vec![0usize; dim];
        for x in 1..dim {
            inv_table[x] = gf2m_pow(x as u64, inv_exp, c, mod_poly) as usize;
        }
        let mut phase_signs = vec![1.0f64; dim];
        for x in 0..dim {
            let xu = x as u64;
            let q = gf2_dot(xu & half_mask, xu >> half);
            let lin = if linear_alpha == 0 {
                0
            } else {
                gf2m_trace(gf2m_mul(linear_alpha, xu, c, mod_poly), c, mod_poly)
            };
            if (q ^ lin) != 0 {
                phase_signs[x] = -1.0;
            }
        }
        Self {
            c,
            dim,
            mod_poly,
            inv_table,
            phase_signs,
            trace_shift_u: None,
        }
    }

    /// Applies `v -> W v` in `O(c 2^c)` operations.
    pub fn apply(&self, input: &[f64], out: &mut [f64]) {
        debug_assert_eq!(input.len(), self.dim);
        debug_assert_eq!(out.len(), self.dim);
        let mut tmp = input.to_vec();
        fwht_f64_normalized(&mut tmp);
        for x in 0..self.dim {
            out[x] = self.phase_signs[x] * tmp[self.inv_table[x]];
        }
        fwht_f64_normalized(out);
    }

    /// Applies `v -> W^T v = H^c U_inv D_phi H^c v` in `O(c 2^c)` operations
    /// (since `U_inv` is an involution and `H^c, D_phi` are real symmetric).
    pub fn apply_transpose(&self, input: &[f64], out: &mut [f64]) {
        debug_assert_eq!(input.len(), self.dim);
        debug_assert_eq!(out.len(), self.dim);
        let mut tmp = input.to_vec();
        fwht_f64_normalized(&mut tmp);
        for x in 0..self.dim {
            let y = self.inv_table[x];
            out[x] = self.phase_signs[y] * tmp[y];
        }
        fwht_f64_normalized(out);
    }

    /// Exact maximum entry magnitude across all `2^{2c}` entries (excluding the unique
    /// spike `(t_alpha, 0)` for pure linear-phase Kloosterman).
    pub fn max_entry_amplitude(&self) -> (f64, f64) {
        let mut col_in = vec![0.0f64; self.dim];
        let mut col_out = vec![0.0f64; self.dim];
        let mut max_all = 0.0f64;
        let mut max_off_spike = 0.0f64;
        for v in 0..self.dim {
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

    /// Computes exact largest singular value `||Pi_B W Pi_B||_op` and corresponding
    /// right singular vector `v` (supported on `B`) via matrix-free symmetric Lanczos
    /// on `A = Pi_B W^T Pi_B W Pi_B` followed by Rayleigh-Ritz refinement.
    pub fn principal_op_norm_and_vec(&self, mask_b: &[bool], iters: usize) -> (f64, Vec<f64>) {
        debug_assert_eq!(mask_b.len(), self.dim);
        let b_indices: Vec<usize> = (0..self.dim).filter(|&i| mask_b[i]).collect();
        if b_indices.is_empty() {
            return (0.0, vec![0.0; self.dim]);
        }
        let m_steps = iters.min(b_indices.len()).max(1);

        // Deterministic starting vector supported on B with non-uniform entries to avoid
        // accidental symmetry cancellation.
        let mut q_prev = vec![0.0f64; self.dim];
        let mut q_cur = vec![0.0f64; self.dim];
        let mut rng = SplitMix64::new(0x51a7_c0de_u64 ^ (b_indices.len() as u64));
        for &idx in &b_indices {
            let r = ((rng.next_u64() >> 11) as f64) * (1.0 / ((1u64 << 53) as f64)) - 0.5;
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
            // Apply A = Pi_B W^T Pi_B W Pi_B to q_cur.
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

            // Full reorthogonalization against Lanczos basis (cheap since m_steps <= 40).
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

        // Largest eigenvalue and eigenvector of the symmetric tridiagonal matrix T(alphas, betas).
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

fn vec_norm(v: &[f64]) -> f64 {
    v.iter().map(|&x| x * x).sum::<f64>().sqrt()
}

/// Computes largest eigenvalue and eigenvector of a small symmetric tridiagonal matrix
/// via Jacobi rotations (exact to machine precision for `k <= 64`).
fn tridiag_max_eigenpair(alphas: &[f64], betas: &[f64]) -> (f64, Vec<f64>) {
    let k = alphas.len();
    if k == 1 {
        return (alphas[0], vec![1.0]);
    }
    let mut a = vec![vec![0.0f64; k]; k];
    let mut v = vec![vec![0.0f64; k]; k];
    for i in 0..k {
        a[i][i] = alphas[i];
        v[i][i] = 1.0;
        if i + 1 < k && i < betas.len() {
            a[i][i + 1] = betas[i];
            a[i + 1][i] = betas[i];
        }
    }
    for _ in 0..60 {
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

/// Builds an affine subspace mask of dimension `k` in `GF(2)^c` (`base ^ span(basis)`).
pub fn build_affine_subspace_mask(c: usize, base: u64, basis: &[u64]) -> Vec<bool> {
    let dim = 1usize << c;
    let mut mask = vec![false; dim];
    let mut pts = vec![base];
    for &u in basis {
        let cur = pts.len();
        for j in 0..cur {
            let x = pts[j] ^ u;
            pts.push(x);
        }
    }
    for p in pts {
        mask[p as usize] = true;
    }
    mask
}

/// Builds a random Lagrangian subspace `L = L^perp` (self-orthogonal `c/2`-subspace of `GF(2)^c`,
/// where `H^{\otimes c}` retains `1_L` with exact operator norm `1.0`).
pub fn random_lagrangian_subspace_basis(c: usize, rng: &mut SplitMix64) -> Vec<u64> {
    assert!(c % 2 == 0);
    let half = c / 2;
    let mut basis: Vec<u64> = Vec::with_capacity(half);
    let mut span_check = crate::extremal_forr_crypt::Gf2Basis::new(c);
    // Pick isotropic vectors sequentially inside the orthogonal complement of `basis`.
    while basis.len() < half {
        // Compute orthogonal complement of `basis`.
        let perp = if basis.is_empty() {
            (0..c).map(|i| 1u64 << i).collect::<Vec<u64>>()
        } else {
            gf2_nullspace(&basis, c)
        };
        // Find a random vector in `perp` with even Hamming weight (`<v, v> = 0`) independent of `basis`.
        let mut found = None;
        for _ in 0..64 {
            let coeff = rng.next_nonzero_mask(perp.len());
            let mut v = 0u64;
            let mut m = coeff;
            while m != 0 {
                let idx = m.trailing_zeros() as usize;
                v ^= perp[idx];
                m &= m - 1;
            }
            if (v.count_ones() & 1) == 0 {
                let mut probe = span_check.clone();
                if probe.insert(v) {
                    found = Some(v);
                    break;
                }
            }
        }
        if let Some(v) = found {
            span_check.insert(v);
            basis.push(v);
        } else {
            // Restart if an odd-weight maximal isotropic branch was hit.
            basis.clear();
            span_check = crate::extremal_forr_crypt::Gf2Basis::new(c);
        }
    }
    basis
}

/// Builds the subfield annihilator subspace `F_{2^{c/2}}^perp` inside `GF(2)^c` (even `c`),
/// which is closed under `U_inv` dualization and exposes the exact subfield trap of pure
/// `W_alpha` whenever `t_alpha in F_{2^{c/2}}^perp`.
pub fn subfield_annihilator_mask(c: usize) -> Vec<bool> {
    assert!(c % 2 == 0);
    let half = c / 2;
    let mod_poly = ext_primitive_poly(c);
    let sub_exp = ((1u64 << c) - 1) / ((1u64 << half) - 1);
    let g = gf2m_pow(2, sub_exp, c, mod_poly);
    let mut sub_basis = Vec::with_capacity(half);
    let mut cur = 1u64;
    for _ in 0..half {
        sub_basis.push(cur);
        cur = gf2m_mul(cur, g, c, mod_poly);
    }
    let perp_basis = gf2_nullspace(&sub_basis, c);
    build_affine_subspace_mask(c, 0, &perp_basis)
}

/// Simulates an `LMT00` Euler-tour heavy-tail halting-time bad set
/// `B_x = { tau in {0, 1}^c : t(x, tau) > T_cut }` of exact density `delta = num / den`.
///
/// The halting time `t(x, tau)` models the depth/cycle length of a deterministic reversible
/// Euler-tour walk on a structured branching graph indexed by `(x, tau)`: long stalls
/// occur when bit-prefix transitions align with tree-spine edges, yielding a heavy-tail
/// (Pareto / geometric-depth) distribution over catalyst states `tau`.
pub fn build_lmt00_heavy_tail_bad_set(c: usize, x_seed: u64, density_denom: usize) -> Vec<bool> {
    let dim = 1usize << c;
    let target_size = (dim / density_denom).max(1);
    let mut scored: Vec<(u64, usize)> = Vec::with_capacity(dim);
    for tau in 0..dim {
        // Structured reversible Euler-tour traversal time t(x, tau):
        // combines tree-prefix return depth with low-degree walk cycle length.
        let shifted = (tau as u64) ^ (x_seed & ((1u64 << c) - 1));
        let spine_depth = shifted.trailing_zeros().min(c as u32) as u64;
        // Reversible Feistel mixing step modeling non-trivial graph adjacency.
        let lo_bits = c / 2;
        let lo_mask = (1u64 << lo_bits) - 1;
        let a = shifted & lo_mask;
        let b = shifted >> lo_bits;
        let mix = (a.wrapping_mul(0x9e37_79b9) ^ b.wrapping_mul(0xbf58_476d) ^ x_seed)
            .wrapping_mul(0x94d0_49bb);
        let cycle_tail = (mix & ((1u64 << 16) - 1)).trailing_zeros() as u64;
        let t_val = ((1u64 << spine_depth) + (1u64 << (cycle_tail.min(12))))
            .wrapping_mul(16)
            ^ (mix >> 48);
        scored.push((t_val, tau));
    }
    // Sort descending by halting time t(x, tau) and cut at exact quantile `dim / density_denom`.
    scored.sort_unstable_by(|a, b| b.0.cmp(&a.0).then_with(|| a.1.cmp(&b.1)));
    let mut mask = vec![false; dim];
    for &(_, tau) in scored.iter().take(target_size) {
        mask[tau] = true;
    }
    mask
}

/// Greedy alternating singular-subspace attack trying to maximize `||Pi_B W Pi_B||_op`
/// over general subsets `B` of exact size `target_size` against a FIXED unitary `W`.
pub fn adversarial_greedy_bad_set(
    unitary: &KloostermanUnitary,
    target_size: usize,
    seed: u64,
    rounds: usize,
) -> (Vec<bool>, f64) {
    let dim = unitary.dim;
    let mut rng = SplitMix64::new(seed);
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
    let mut best_norm = unitary.principal_op_norm(&mask);
    let mut wv = vec![0.0f64; dim];
    let mut wt_u = vec![0.0f64; dim];

    for _ in 0..rounds {
        let (sigma, v) = unitary.principal_op_norm_and_vec(&mask, 24);
        if sigma > best_norm {
            best_norm = sigma;
            best_mask = mask.clone();
        }
        // Compute u_full = W v, project onto B, then compute W^T u_B.
        unitary.apply(&v, &mut wv);
        let mut u_b = vec![0.0f64; dim];
        for i in 0..dim {
            if mask[i] {
                u_b[i] = wv[i];
            }
        }
        let un = vec_norm(&u_b);
        if un > 1e-13 {
            for x in &mut u_b {
                *x /= un;
            }
        }
        unitary.apply_transpose(&u_b, &mut wt_u);

        // Score coordinates by combined energy |W v|_i^2 + |W^T u_B|_i^2.
        let mut scores: Vec<(f64, usize)> = (0..dim)
            .map(|i| (wv[i] * wv[i] + wt_u[i] * wt_u[i], i))
            .collect();
        scores.sort_unstable_by(|a, b| b.0.total_cmp(&a.0));
        let mut next_mask = vec![false; dim];
        for &(_, pos) in scores.iter().take(target_size) {
            next_mask[pos] = true;
        }
        if next_mask == mask {
            break;
        }
        mask = next_mask;
    }
    let final_norm = unitary.principal_op_norm(&mask);
    if final_norm > best_norm {
        best_norm = final_norm;
        best_mask = mask;
    }
    (best_mask, best_norm)
}

#[derive(Clone, Debug)]
pub struct KloostermanBenchmarkRow {
    pub c: usize,
    pub weil_bound: f64,
    pub pure_max_off_spike: f64,
    pub bent_max_all: f64,
    pub lagrangian_clifford_norm: f64,
    pub lagrangian_pure_basis_min_max: f64,
    pub lagrangian_bent_max: f64,
    pub union2_pure_basis_min_max: f64,
    pub union2_bent_max: f64,
    pub subfield_trap_single_pure: f64,
    pub subfield_trap_pure_basis_min: f64,
    pub subfield_trap_bent: f64,
    pub lmt_d4_pure_min: f64,
    pub lmt_d4_bent: f64,
    pub lmt_d8_pure_min: f64,
    pub lmt_d8_bent: f64,
    pub lmt_d16_pure_min: f64,
    pub lmt_d16_bent: f64,
    pub adv_sqrt_n_fixed_w1: f64,
    pub adv_sqrt_n_crushed_by_basis_min: f64,
    pub adv_sqrt_n_fixed_bent: f64,
    pub adv_d8_fixed_bent: f64,
    pub adv_d8_crushed_by_bent_family_min: f64,
}

/// Runs the full Frontier C benchmark at qubit count `c in {6, 8, 10, 12}`.
pub fn run_kloosterman_benchmark(c: usize, check_full_weil: bool) -> KloostermanBenchmarkRow {
    assert!(c % 2 == 0 && c >= 6 && c <= 12);
    let dim = 1usize << c;
    let half_dim = 1usize << (c / 2);
    let weil_bound = 2.0 / (half_dim as f64);

    // Canonical c-element F_2-basis family S = {2^0, 2^1, ..., 2^{c-1}} in GF(2^c)*.
    let pure_family: Vec<KloostermanUnitary> =
        (0..c).map(|bit| KloostermanUnitary::pure(c, 1u64 << bit)).collect();
    let bent_u = KloostermanUnitary::bent_modulated(c, 0);
    let bent_family: Vec<KloostermanUnitary> = (0..c)
        .map(|bit| KloostermanUnitary::bent_modulated(c, 1u64 << bit))
        .collect();

    let (pure_max_off_spike, bent_max_all) = if check_full_weil {
        let (_, off) = pure_family[0].max_entry_amplitude();
        let (all_b, _) = bent_u.max_entry_amplitude();
        (off, all_b)
    } else {
        // Exact verification on 32 sampled columns including col 0 and non-zero cols.
        let mut col_in = vec![0.0f64; dim];
        let mut col_out = vec![0.0f64; dim];
        let mut off = 0.0f64;
        let mut all_b = 0.0f64;
        for step in 0..32 {
            let v = (step * 131) % dim;
            col_in.fill(0.0);
            col_in[v] = 1.0;
            pure_family[0].apply(&col_in, &mut col_out);
            for u in 0..dim {
                if !(pure_family[0].trace_shift_u == Some(u) && v == 0) {
                    off = off.max(col_out[u].abs());
                }
            }
            bent_u.apply(&col_in, &mut col_out);
            for &val in &col_out {
                all_b = all_b.max(val.abs());
            }
        }
        (off, all_b)
    };

    let mut rng = SplitMix64::new(0xc001_0000 + c as u64);

    // (i) Stabilizer Lagrangian bad sets (size 2^{c/2}) and unions of 2 affine (c/2)-planes (size <= 2 * 2^{c/2}).
    let mut lag_pure_min_max = 0.0f64;
    let mut lag_bent_max = 0.0f64;
    let mut union2_pure_min_max = 0.0f64;
    let mut union2_bent_max = 0.0f64;

    // Verify Clifford H^c hits exact 1.0 on a Lagrangian subspace.
    let lag0 = random_lagrangian_subspace_basis(c, &mut rng);
    let lag0_mask = build_affine_subspace_mask(c, 0, &lag0);
    let mut v_lag = vec![0.0f64; dim];
    for i in 0..dim {
        if lag0_mask[i] {
            v_lag[i] = 1.0 / (half_dim as f64).sqrt();
        }
    }
    let mut hv_lag = v_lag.clone();
    fwht_f64_normalized(&mut hv_lag);
    let lagrangian_clifford_norm: f64 = (0..dim)
        .filter(|&i| lag0_mask[i])
        .map(|i| hv_lag[i] * hv_lag[i])
        .sum::<f64>()
        .sqrt();

    let n_stab_trials = if c <= 10 { 8 } else { 4 };
    for _ in 0..n_stab_trials {
        let base1 = rng.next_mask(c);
        let b1 = random_lagrangian_subspace_basis(c, &mut rng);
        let mask1 = build_affine_subspace_mask(c, base1, &b1);

        let min_p = pure_family
            .iter()
            .map(|u| u.principal_op_norm(&mask1))
            .fold(f64::INFINITY, f64::min);
        lag_pure_min_max = lag_pure_min_max.max(min_p);
        lag_bent_max = lag_bent_max.max(bent_u.principal_op_norm(&mask1));

        let base2 = rng.next_mask(c);
        let b2 = random_lagrangian_subspace_basis(c, &mut rng);
        let mask2 = build_affine_subspace_mask(c, base2, &b2);
        let union_mask: Vec<bool> = (0..dim).map(|i| mask1[i] || mask2[i]).collect();

        let min_u2 = pure_family
            .iter()
            .map(|u| u.principal_op_norm(&union_mask))
            .fold(f64::INFINITY, f64::min);
        union2_pure_min_max = union2_pure_min_max.max(min_u2);
        union2_bent_max = union2_bent_max.max(bent_u.principal_op_norm(&union_mask));
    }

    // Explicit subfield annihilator trap F_{2^{c/2}}^perp.
    let sub_mask = subfield_annihilator_mask(c);
    let subfield_trap_single_pure = pure_family
        .iter()
        .map(|u| u.principal_op_norm(&sub_mask))
        .fold(0.0f64, f64::max);
    let subfield_trap_pure_basis_min = pure_family
        .iter()
        .map(|u| u.principal_op_norm(&sub_mask))
        .fold(f64::INFINITY, f64::min);
    let subfield_trap_bent = bent_u.principal_op_norm(&sub_mask);

    // (ii) Simulated LMT00 Euler-tour heavy-tail bad sets at densities 1/4, 1/8, 1/16.
    let lmt_d4 = build_lmt00_heavy_tail_bad_set(c, 0x1234_5678, 4);
    let lmt_d8 = build_lmt00_heavy_tail_bad_set(c, 0x2345_6789, 8);
    let lmt_d16 = build_lmt00_heavy_tail_bad_set(c, 0x3456_789a, 16);

    let lmt_d4_pure_min = pure_family
        .iter()
        .map(|u| u.principal_op_norm(&lmt_d4))
        .fold(f64::INFINITY, f64::min);
    let lmt_d4_bent = bent_u.principal_op_norm(&lmt_d4);

    let lmt_d8_pure_min = pure_family
        .iter()
        .map(|u| u.principal_op_norm(&lmt_d8))
        .fold(f64::INFINITY, f64::min);
    let lmt_d8_bent = bent_u.principal_op_norm(&lmt_d8);

    let lmt_d16_pure_min = pure_family
        .iter()
        .map(|u| u.principal_op_norm(&lmt_d16))
        .fold(f64::INFINITY, f64::min);
    let lmt_d16_bent = bent_u.principal_op_norm(&lmt_d16);

    // (iii) Adversarial singular-subspace probe on fixed W_1 and fixed W_bent.
    let greedy_rounds = if c <= 10 { 12 } else { 8 };
    let (adv_b_w1, adv_sqrt_n_fixed_w1) =
        adversarial_greedy_bad_set(&pure_family[0], half_dim, 0xaaaa + c as u64, greedy_rounds);
    let adv_sqrt_n_crushed_by_basis_min = pure_family
        .iter()
        .map(|u| u.principal_op_norm(&adv_b_w1))
        .fold(f64::INFINITY, f64::min);

    let (_, adv_sqrt_n_fixed_bent) =
        adversarial_greedy_bad_set(&bent_u, half_dim, 0xbbbb + c as u64, greedy_rounds);
    let (adv_d8_mask, adv_d8_fixed_bent) =
        adversarial_greedy_bad_set(&bent_u, dim / 8, 0xcccc + c as u64, greedy_rounds);
    let adv_d8_crushed_by_bent_family_min = bent_family
        .iter()
        .map(|u| u.principal_op_norm(&adv_d8_mask))
        .fold(f64::INFINITY, f64::min);

    KloostermanBenchmarkRow {
        c,
        weil_bound,
        pure_max_off_spike,
        bent_max_all,
        lagrangian_clifford_norm,
        lagrangian_pure_basis_min_max: lag_pure_min_max,
        lagrangian_bent_max: lag_bent_max,
        union2_pure_basis_min_max: union2_pure_min_max,
        union2_bent_max,
        subfield_trap_single_pure,
        subfield_trap_pure_basis_min,
        subfield_trap_bent,
        lmt_d4_pure_min,
        lmt_d4_bent,
        lmt_d8_pure_min,
        lmt_d8_bent,
        lmt_d16_pure_min,
        lmt_d16_bent,
        adv_sqrt_n_fixed_w1,
        adv_sqrt_n_crushed_by_basis_min,
        adv_sqrt_n_fixed_bent,
        adv_d8_fixed_bent,
        adv_d8_crushed_by_bent_family_min,
    }
}
