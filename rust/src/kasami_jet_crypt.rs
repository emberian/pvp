//! Characteristic-2 Frobenius-Truncated Jet Algebra J_2, Quadratic Derivative-Span
//! Restricted [2]-Lie Stabilizer Cryptanalysis of Scrambled Kasami Bent Functions
//! (truth-table instances at n = 8, ..., 16 including non-weakly-normal n = 14; symbolic
//! degree-4 instances at n = 20, 22), and Multi-Monomial / Hyperoval Escape Frontier
//! Diagnostics.
//!
//! Complexity model. Every routine takes the expanded ANF `F` as input and allocates no
//! `2^n` object on the attack side (sorted top-monomial lists with binary search, sorted
//! fixed-weight mask lists, 640-bit elimination rows for `n <= 25`). For degree-4 Kasami
//! (`k = 3`, `d = 57`) the input has `|F| <= C(n, <= 4) = O(n^4)` monomials and the full key
//! recovery is `poly(n)`; `generate_symbolic_k3` builds such instances in `O(n^5)` time
//! without a truth table. For the degree-`n/2` families diagnosed here (Payne `H`-class,
//! Dobbertin Niho), `|F| = Theta(2^n / sqrt(n))`, so FWHT on the expanded ANF is already
//! quasilinear in the input; the invariants computed for them describe the top-degree jet,
//! not a `poly(n)` attack.
//!
//! Zero external crates. Reuses GF(2) linear algebra, ANF polynomials, FWHT, and
//! GF(2^k) arithmetic from `crate::extremal_forr_crypt` and
//! `crate::psap_kloosterman_frontier`.

use crate::extremal_forr_crypt::{
    compute_linear_derivative_chain_v2, fwht_in_place, gf2_dot, gf2_invert, gf2_mat_vec,
    gf2_nullspace, gf2_random_invertible, gf2_transpose, gf2m_mul, gf2m_pow, gf2m_trace, AnfPoly,
    SplitMix64,
};
use crate::psap_kloosterman_frontier::{
    compute_lie_center, frobenius_nilradical, gf2_mat_add, gf2_mat_id, gf2_mat_is_zero,
    gf2_mat_mul, gf2_solve_with_nullity, has_top_monomial, recover_shift_from_symmetry_matrix,
    sorted_top_monomials,
};

// ============================================================================
// 0. Primitive Polynomials, Fixed-Width 640-Bit GF(2) Linear Algebra, Matrices
// ============================================================================

/// Primitive irreducible polynomial (including bit `1 << deg`) for `GF(2^deg)`.
pub fn kasami_primitive_poly(deg: usize) -> u64 {
    match deg {
        3 => 0b1011,            // x^3 + x + 1
        4 => 0b1_0011,          // x^4 + x + 1
        5 => 0b10_0101,         // x^5 + x^2 + 1
        6 => 0b100_0011,        // x^6 + x + 1
        7 => 0b1000_1001,       // x^7 + x^3 + 1
        8 => 0x11d,             // x^8 + x^4 + x^3 + x^2 + 1
        10 => 0x409,            // x^10 + x^3 + 1
        12 => 0x1053,           // x^12 + x^6 + x^4 + x + 1
        14 => 0x4443,           // x^14 + x^10 + x^6 + x + 1
        16 => 0x1_100b,         // x^16 + x^12 + x^3 + x + 1
        18 => (1 << 18) | (1 << 7) | 1,                     // x^18 + x^7 + 1
        20 => (1 << 20) | (1 << 3) | 1,                     // x^20 + x^3 + 1
        22 => (1 << 22) | (1 << 1) | 1,                     // x^22 + x + 1
        24 => (1 << 24) | (1 << 7) | (1 << 2) | (1 << 1) | 1, // x^24 + x^7 + x^2 + x + 1
        _ => panic!("unsupported GF(2^deg) degree {}", deg),
    }
}

/// Distinct prime factors of `x` by trial division (`O(sqrt(x))`; used for `x = 2^n - 1`, `n <= 32`).
pub fn distinct_prime_factors(mut x: u64) -> Vec<u64> {
    let mut out = Vec::new();
    let mut p = 2u64;
    while p * p <= x {
        if x % p == 0 {
            out.push(p);
            while x % p == 0 {
                x /= p;
            }
        }
        p += 1;
    }
    if x > 1 {
        out.push(x);
    }
    out
}

/// Checks that `poly` (degree `deg`, bit `1 << deg` set) is primitive over `GF(2)`: the class
/// of `x` in `F_2[x]/(poly)` has multiplicative order exactly `2^deg - 1`, i.e.
/// `x^(2^deg - 1) = 1` and `x^((2^deg - 1)/p) != 1` for every prime `p | 2^deg - 1`.
/// (An element of order `2^deg - 1` forces the quotient ring to be the field `GF(2^deg)`.)
pub fn gf2_poly_is_primitive(poly: u64, deg: usize) -> bool {
    if deg == 0 || deg > 32 || (poly >> deg) != 1 || (poly & 1) == 0 {
        return false;
    }
    let ord = (1u64 << deg) - 1;
    if gf2m_pow(2, ord, deg, poly) != 1 {
        return false;
    }
    distinct_prime_factors(ord)
        .into_iter()
        .all(|p| gf2m_pow(2, ord / p, deg, poly) != 1)
}

/// Number of 64-bit words in a `Bits640` row.
const WIDE_WORDS: usize = 10;
/// Column capacity of `Bits640` / `Gf2WideBasis640`.
pub const WIDE_BITS: usize = 64 * WIDE_WORDS;

/// Fixed-width 640-bit GF(2) vector supporting up to `cols <= 640`
/// (covers the `n^2 + 1` derivation unknowns for all `n <= 25`, e.g. `485` at `n = 22`,
/// `577` at `n = 24`, as well as `C(10, 5) = 252`).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Bits640(pub [u64; WIDE_WORDS]);

impl Bits640 {
    #[inline]
    pub fn zero() -> Self {
        Self([0; WIDE_WORDS])
    }

    #[inline]
    pub fn is_zero(&self) -> bool {
        self.0.iter().all(|&w| w == 0)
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
        for i in 0..WIDE_WORDS {
            self.0[i] ^= other.0[i];
        }
    }

    #[inline]
    pub fn lowest_bit(&self) -> Option<usize> {
        for w in 0..WIDE_WORDS {
            if self.0[w] != 0 {
                return Some((w << 6) + self.0[w].trailing_zeros() as usize);
            }
        }
        None
    }
}

/// Streaming GF(2) row-echelon basis up to `cols <= 640`.
#[derive(Clone, Debug)]
pub struct Gf2WideBasis640 {
    pub cols: usize,
    pivots: Vec<Bits640>,
    has_pivot: Vec<bool>,
    rank: usize,
}

impl Gf2WideBasis640 {
    pub fn new(cols: usize) -> Self {
        assert!(cols <= WIDE_BITS, "cols {} exceeds {}", cols, WIDE_BITS);
        Self {
            cols,
            pivots: vec![Bits640::zero(); cols],
            has_pivot: vec![false; cols],
            rank: 0,
        }
    }

    pub fn insert(&mut self, mut v: Bits640) -> bool {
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

    pub fn pivot_rows(&self) -> Vec<Bits640> {
        (0..self.cols)
            .filter(|&c| self.has_pivot[c])
            .map(|c| self.pivots[c])
            .collect()
    }

    pub fn nullspace(&self) -> Vec<Bits640> {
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
                let mut vec = Bits640::zero();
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

pub fn encode_mat_bits640(mat: &[u64], n: usize) -> Bits640 {
    let mut v = Bits640::zero();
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

pub fn decode_mat_bits640(v: &Bits640, n: usize) -> Vec<u64> {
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

pub fn span_matrix_basis_wide(mats: &[Vec<u64>], n: usize) -> Vec<Vec<u64>> {
    let mut b = Gf2WideBasis640::new(n * n);
    let mut out = Vec::new();
    for m in mats {
        if b.insert(encode_mat_bits640(m, n)) {
            out.push(m.clone());
        }
    }
    out
}

/// Binary exponentiation of an `n x n` GF(2) matrix.
pub fn gf2_mat_pow(mat: &[u64], mut exp: u64, n: usize) -> Vec<u64> {
    let mut res = gf2_mat_id(n);
    let mut base = mat.to_vec();
    while exp > 0 {
        if (exp & 1) != 0 {
            res = gf2_mat_mul(&res, &base, n);
        }
        base = gf2_mat_mul(&base, &base, n);
        exp >>= 1;
    }
    res
}

/// Computes the associative matrix subalgebra `F_2[mats]` generated by `mats`
/// under GF(2) addition and matrix multiplication.
pub fn gf2_generated_algebra(mats: &[Vec<u64>], n: usize) -> Vec<Vec<u64>> {
    let mut basis_echelon = Gf2WideBasis640::new(n * n);
    let mut basis: Vec<Vec<u64>> = Vec::new();
    for m in mats {
        if basis_echelon.insert(encode_mat_bits640(m, n)) {
            basis.push(m.clone());
        }
    }
    let mut idx = 0usize;
    while idx < basis.len() {
        let a = basis[idx].clone();
        let cur_len = basis.len();
        for j in 0..cur_len {
            let b = basis[j].clone();
            let ab = gf2_mat_mul(&a, &b, n);
            if basis_echelon.insert(encode_mat_bits640(&ab, n)) {
                basis.push(ab);
            }
            let ba = gf2_mat_mul(&b, &a, n);
            if basis_echelon.insert(encode_mat_bits640(&ba, n)) {
                basis.push(ba);
            }
        }
        idx += 1;
    }
    basis
}

/// Wide-column version of `compute_lie_center` supporting `n <= 25` (`n^2 <= 640`).
pub fn compute_lie_center_wide(basis: &[Vec<u64>], n: usize) -> Vec<Vec<u64>> {
    let k = basis.len();
    if k == 0 {
        return Vec::new();
    }
    assert!(k <= WIDE_BITS);
    let mut eqs = Gf2WideBasis640::new(k);
    for j in 0..k {
        let comms: Vec<Bits640> = (0..k)
            .map(|i| {
                let xy = gf2_mat_mul(&basis[i], &basis[j], n);
                let yx = gf2_mat_mul(&basis[j], &basis[i], n);
                encode_mat_bits640(&gf2_mat_add(&xy, &yx), n)
            })
            .collect();
        for bit in 0..(n * n) {
            let mut row = Bits640::zero();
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

/// Enumerates all `k`-element combinations of `0..n` as bitmasks.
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

// ============================================================================
// 1. Frobenius-Truncated Jet Algebra J_2 = F_2[z_1, ..., z_n] / (z_1^2, ..., z_n^2)
// ============================================================================

/// Sparse element of the characteristic-2 Frobenius-truncated jet ring
/// `J_2(n) = F_2[z_1, ..., z_n] / (z_1^2, ..., z_n^2) ~= Lambda^*(F_2^n)`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Jet2Poly {
    pub n: usize,
    pub monomials: Vec<u64>,
}

impl Jet2Poly {
    pub fn from_monomials(n: usize, mut mons: Vec<u64>) -> Self {
        mons.sort_unstable();
        let mut reduced = Vec::with_capacity(mons.len());
        let mut i = 0;
        while i < mons.len() {
            let mut j = i + 1;
            while j < mons.len() && mons[j] == mons[i] {
                j += 1;
            }
            if ((j - i) & 1) != 0 {
                reduced.push(mons[i]);
            }
            i = j;
        }
        Self {
            n,
            monomials: reduced,
        }
    }

    pub fn top_jet_of_anf(f: &AnfPoly) -> Self {
        let d = f.degree();
        let mons: Vec<u64> = f
            .monomials
            .iter()
            .copied()
            .filter(|&m| m.count_ones() as usize == d)
            .collect();
        Self::from_monomials(f.n, mons)
    }

    pub fn linear_form(n: usize, mask: u64) -> Self {
        let mut mons = Vec::new();
        for i in 0..n {
            if ((mask >> i) & 1) != 0 {
                mons.push(1u64 << i);
            }
        }
        Self { n, monomials: mons }
    }

    pub fn is_zero(&self) -> bool {
        self.monomials.is_empty()
    }

    pub fn add(&self, other: &Self) -> Self {
        debug_assert_eq!(self.n, other.n);
        let mut combined = Vec::with_capacity(self.monomials.len() + other.monomials.len());
        combined.extend_from_slice(&self.monomials);
        combined.extend_from_slice(&other.monomials);
        Self::from_monomials(self.n, combined)
    }

    /// Commutative exterior product in `J_2(n)`: `m1 * m2 = m1 | m2` if `(m1 & m2) == 0`, else `0`.
    pub fn mul(&self, other: &Self) -> Self {
        debug_assert_eq!(self.n, other.n);
        let mut prod = Vec::new();
        for &m1 in &self.monomials {
            for &m2 in &other.monomials {
                if (m1 & m2) == 0 {
                    prod.push(m1 | m2);
                }
            }
        }
        Self::from_monomials(self.n, prod)
    }

    /// Partial derivative `d/dz_i` in `J_2(n)`.
    pub fn partial_deriv(&self, var: usize) -> Self {
        let bit = 1u64 << var;
        let mons: Vec<u64> = self
            .monomials
            .iter()
            .copied()
            .filter(|&m| (m & bit) != 0)
            .map(|m| m ^ bit)
            .collect();
        Self {
            n: self.n,
            monomials: mons,
        }
    }

    /// Graded ring automorphism induced by `z -> A z` (substituting `z_i |-> <row_i(A), z>`).
    pub fn apply_gl(&self, a_mat: &[u64]) -> Self {
        let lin_forms: Vec<Jet2Poly> = (0..self.n)
            .map(|i| Jet2Poly::linear_form(self.n, a_mat[i]))
            .collect();
        let mut acc = Vec::new();
        for &m in &self.monomials {
            let mut term = Jet2Poly {
                n: self.n,
                monomials: vec![0u64],
            };
            let mut rem = m;
            while rem != 0 {
                let i = rem.trailing_zeros() as usize;
                term = term.mul(&lin_forms[i]);
                rem &= rem - 1;
            }
            acc.extend_from_slice(&term.monomials);
        }
        Self::from_monomials(self.n, acc)
    }
}

/// Exact `J_2` exterior annihilator and Jacobian Fitting-rank profile of a homogeneous
/// top-degree `d`-jet `omega in J_2^(d)(n)`.
#[derive(Clone, Debug)]
pub struct J2JetProfile {
    pub n: usize,
    pub deg: usize,
    pub num_top_monomials: usize,
    pub ann1_dim: usize,
    pub ann2_dim: Option<usize>,
    pub fitting_r0_rank: usize,
    pub fitting_r0_target: usize,
    pub fitting_r1_rank: usize,
    pub fitting_r1_target: usize,
    pub fitting_r2_rank: Option<usize>,
    pub fitting_r2_target: Option<usize>,
    pub fitting_r2_stab_dim: Option<usize>,
}

/// Computes `J_2` exterior annihilator dimensions and Jacobian Fitting ranks
/// `dim(span{ d_i omega ^ J_2^(r) })` (valid when target binom dimension `<= 640`).
pub fn compute_j2_profile(f: &AnfPoly, compute_r2_stab: bool) -> J2JetProfile {
    let n = f.n;
    let d = f.degree();
    let omega = Jet2Poly::top_jet_of_anf(f);

    // Weight-k masks, sorted so that column indices are found by binary search
    // (`O(C(n, k) log C(n, k))`, no `2^n` index table).
    let comb_masks = |k: usize| -> Vec<usize> {
        let mut out = Vec::new();
        let mut cb = |_idxs: &[usize], m: usize| out.push(m);
        for_each_combination(n, k, &mut cb);
        out.sort_unstable();
        out
    };
    let target_index = |targets: &[usize], mask: usize| -> usize {
        targets
            .binary_search(&mask)
            .expect("wedge product of homogeneous jets lands in the target weight")
    };

    let wedge_ann = |r: usize| -> Option<usize> {
        if r + d > n {
            return None;
        }
        let targets = comb_masks(r + d);
        if targets.len() > WIDE_BITS {
            return None;
        }
        let srcs = comb_masks(r);
        let mut basis = Gf2WideBasis640::new(targets.len());
        for &s in &srcs {
            let su = s as u64;
            let mut row = Bits640::zero();
            for &m in &omega.monomials {
                if (su & m) == 0 {
                    row.toggle_bit(target_index(&targets, (su | m) as usize));
                }
            }
            basis.insert(row);
        }
        Some(srcs.len() - basis.rank())
    };

    let ann1_dim = wedge_ann(1).unwrap_or(0);
    let ann2_dim = wedge_ann(2);

    let partials: Vec<Vec<u64>> = (0..n).map(|i| omega.partial_deriv(i).monomials).collect();

    let fitting_rank_and_basis = |r: usize| -> Option<(usize, usize, Vec<usize>, Gf2WideBasis640)> {
        if d < 1 || d - 1 + r > n {
            return None;
        }
        let targets = comb_masks(d - 1 + r);
        if targets.len() > WIDE_BITS {
            return None;
        }
        let srcs = comb_masks(r);
        let mut basis = Gf2WideBasis640::new(targets.len());
        for p in &partials {
            for &s in &srcs {
                let su = s as u64;
                let mut row = Bits640::zero();
                for &pm in p {
                    if (pm & su) == 0 {
                        row.toggle_bit(target_index(&targets, (pm | su) as usize));
                    }
                }
                basis.insert(row);
                if basis.rank() == targets.len() {
                    return Some((basis.rank(), targets.len(), targets, basis));
                }
            }
        }
        Some((basis.rank(), targets.len(), targets, basis))
    };

    let (fitting_r0_rank, fitting_r0_target) = fitting_rank_and_basis(0)
        .map(|(rk, tgt, _, _)| (rk, tgt))
        .unwrap_or((0, 0));
    let (fitting_r1_rank, fitting_r1_target) = fitting_rank_and_basis(1)
        .map(|(rk, tgt, _, _)| (rk, tgt))
        .unwrap_or((0, 0));
    let r2_res = fitting_rank_and_basis(2);
    let (fitting_r2_rank, fitting_r2_target, fitting_r2_stab_dim) = match r2_res {
        Some((rk, tgt, targets, basis)) => {
            let stab_dim = if compute_r2_stab && rk < tgt && n * n <= WIDE_BITS {
                let u_perp = basis.nullspace();
                let u_pivs = basis.pivot_rows();
                let u_sets: Vec<Vec<usize>> = u_pivs
                    .iter()
                    .map(|u| {
                        (0..tgt)
                            .filter(|&i| u.get_bit(i))
                            .map(|i| targets[i])
                            .collect()
                    })
                    .collect();
                // Each annihilator functional w is stored as its (sorted) support in `targets`.
                let w_tables: Vec<Vec<usize>> = u_perp
                    .iter()
                    .map(|w| (0..tgt).filter(|&i| w.get_bit(i)).map(|i| targets[i]).collect())
                    .collect();
                let mut eqs = Gf2WideBasis640::new(n * n);
                'outer: for u_ms in &u_sets {
                    for w_tbl in &w_tables {
                        let mut row = Bits640::zero();
                        for &m in u_ms {
                            let mut rem = m;
                            while rem != 0 {
                                let a = rem.trailing_zeros() as usize;
                                let base = m ^ (1usize << a);
                                rem &= rem - 1;
                                for r_idx in 0..n {
                                    let rb = 1usize << r_idx;
                                    if (base & rb) == 0 && w_tbl.binary_search(&(base | rb)).is_ok() {
                                        row.toggle_bit(r_idx * n + a);
                                    }
                                }
                            }
                        }
                        if !row.is_zero() {
                            eqs.insert(row);
                            if eqs.rank() == n * n {
                                break 'outer;
                            }
                        }
                    }
                }
                Some(n * n - eqs.rank())
            } else if compute_r2_stab && rk == tgt {
                Some(n * n)
            } else {
                None
            };
            (Some(rk), Some(tgt), stab_dim)
        }
        None => (None, None, None),
    };

    J2JetProfile {
        n,
        deg: d,
        num_top_monomials: omega.monomials.len(),
        ann1_dim,
        ann2_dim,
        fitting_r0_rank,
        fitting_r0_target,
        fitting_r1_rank,
        fitting_r1_target,
        fitting_r2_rank,
        fitting_r2_target,
        fitting_r2_stab_dim,
    }
}

// ============================================================================
// 2. Wide Extended Derivations, Quadratic Derivative Span Q_F, & Lie Stabilizer
// ============================================================================

/// Computes a basis of the extended derivation Lie algebra `der_ext(T)` projected
/// onto the matrix coordinate `B`, supporting up to `n <= 25` (`n^2 + 1 <= 640`). Time is
/// `O(C(n, d) * d * n * log |F|)` row construction plus `O(C(n, d) * n^4 / 64)` word-level
/// elimination; memory is `O(n^4)` bits plus the sorted top-degree monomial list.
pub fn compute_ext_deriv_algebra_wide(f: &AnfPoly) -> Vec<Vec<u64>> {
    let n = f.n;
    let d = f.degree();
    let cols = n * n + 1;
    assert!(cols <= WIDE_BITS);
    let top = sorted_top_monomials(f, d);
    let mut eqs = Gf2WideBasis640::new(cols);
    let mut cb = |idxs: &[usize], mask_all: usize| {
        if eqs.rank() == cols {
            return;
        }
        let mut row = Bits640::zero();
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
    let mats: Vec<Vec<u64>> = ns.iter().map(|v| decode_mat_bits640(v, n)).collect();
    span_matrix_basis_wide(&mats, n)
}

/// Computes the dimension of the top-degree drop subspace `V_top = { a : D_a(F_d) = 0 }`.
pub fn compute_top_drop_dim(f: &AnfPoly) -> usize {
    let n = f.n;
    let d = f.degree();
    if d == 0 {
        return n;
    }
    let top = sorted_top_monomials(f, d);
    let mut basis = Gf2WideBasis640::new(n);
    let mut cb = |_idxs: &[usize], sm: usize| {
        if basis.rank() == n {
            return;
        }
        let mut row = Bits640::zero();
        for i in 0..n {
            if (sm & (1usize << i)) == 0 && has_top_monomial(&top, sm | (1usize << i)) {
                row.set_bit(i);
            }
        }
        if !row.is_zero() {
            basis.insert(row);
        }
    };
    for_each_combination(n, d - 1, &mut cb);
    n - basis.rank()
}

/// Canonical pair indexing `(a < b) <-> 0..C(n, 2)` for alternating bilinear forms in `Lambda^2`.
fn pair_table(n: usize) -> Vec<(usize, usize)> {
    let mut pairs = Vec::with_capacity(n * (n - 1) / 2);
    for a in 0..n {
        for b in (a + 1)..n {
            pairs.push((a, b));
        }
    }
    pairs
}

fn encode_sym_form(q: &[u64], pairs: &[(usize, usize)]) -> Bits640 {
    let mut v = Bits640::zero();
    for (idx, &(a, b)) in pairs.iter().enumerate() {
        if ((q[a] >> b) & 1) != 0 {
            v.set_bit(idx);
        }
    }
    v
}

fn decode_sym_form(v: &Bits640, n: usize, pairs: &[(usize, usize)]) -> Vec<u64> {
    let mut mat = vec![0u64; n];
    for (idx, &(a, b)) in pairs.iter().enumerate() {
        if v.get_bit(idx) {
            mat[a] |= 1u64 << b;
            mat[b] |= 1u64 << a;
        }
    }
    mat
}

/// Computes a basis of the quadratic derivative span
/// `Q_F = span_{u_1, ..., u_{d-2}}{ D_{u_1} ... D_{u_{d-2}} F_d } <= Lambda^2(F_2^n)*`.
/// Returns `(num_pairs, basis_matrices)`.
pub fn compute_quad_deriv_span(f: &AnfPoly) -> (usize, Vec<Vec<u64>>) {
    let n = f.n;
    let d = f.degree();
    let pairs = pair_table(n);
    let num_pairs = pairs.len();
    assert!(num_pairs <= WIDE_BITS);
    if d < 2 {
        return (num_pairs, Vec::new());
    }
    let top = sorted_top_monomials(f, d);
    let mut basis = Gf2WideBasis640::new(num_pairs);
    let mut cb = |_idxs: &[usize], sm: usize| {
        if basis.rank() == num_pairs {
            return;
        }
        let mut vec = Bits640::zero();
        for (idx, &(a, b)) in pairs.iter().enumerate() {
            let ab = (1usize << a) | (1usize << b);
            if (sm & ab) == 0 && has_top_monomial(&top, sm | ab) {
                vec.set_bit(idx);
            }
        }
        if !vec.is_zero() {
            basis.insert(vec);
        }
    };
    for_each_combination(n, d - 2, &mut cb);
    let q_mats: Vec<Vec<u64>> = basis
        .pivot_rows()
        .iter()
        .map(|v| decode_sym_form(v, n, &pairs))
        .collect();
    (num_pairs, q_mats)
}

/// Applies the characteristic-2 bilinear Lie action `Delta_B(Q) = B^T Q ^ Q B`.
pub fn quad_lie_action(b_mat: &[u64], q_mat: &[u64], n: usize) -> Vec<u64> {
    let bt = gf2_transpose(b_mat, n);
    let btq = gf2_mat_mul(&bt, q_mat, n);
    let qb = gf2_mat_mul(q_mat, b_mat, n);
    gf2_mat_add(&btq, &qb)
}

/// Projects a quadratic form subspace `Q` onto the `F_4`-even eigenspace
/// `Q^even = { Q ^ M_omega^T Q ^ Q M_omega : Q in Q } = ker(Delta_{M_omega}|_Q)`.
/// For Kasami `k = 3`, this annihilates the coupled odd-shift block `W_{3,5}^{(lambda)}`
/// and isolates the pure cyclotomic direct sum `W_2 + W_4` (dimension `2n`).
pub fn project_f4_even_quad_span(n: usize, q_basis: &[Vec<u64>], m_omega: &[u64]) -> Vec<Vec<u64>> {
    let pairs = pair_table(n);
    let mut basis = Gf2WideBasis640::new(pairs.len());
    for q in q_basis {
        let dq = quad_lie_action(m_omega, q, n);
        let q_even = gf2_mat_add(q, &dq);
        basis.insert(encode_sym_form(&q_even, &pairs));
    }
    basis
        .pivot_rows()
        .iter()
        .map(|v| decode_sym_form(v, n, &pairs))
        .collect()
}

/// Computes a basis of the restricted [2]-Lie stabilizer
/// `stab(Q) = { B in F_2^{n x n} : forall Q in Q, B^T Q ^ Q B in Q }`.
pub fn compute_quad_span_stabilizer(n: usize, q_basis: &[Vec<u64>]) -> Vec<Vec<u64>> {
    let pairs = pair_table(n);
    let num_pairs = pairs.len();
    let cols = n * n;
    assert!(cols <= WIDE_BITS && num_pairs <= WIDE_BITS);

    let mut q_echelon = Gf2WideBasis640::new(num_pairs);
    for q in q_basis {
        q_echelon.insert(encode_sym_form(q, &pairs));
    }
    if q_echelon.rank() == num_pairs {
        // Full Lambda^2(F_2^n)*: stabilizer is all of gl(n, F_2).
        let mut all = Vec::with_capacity(cols);
        for r in 0..n {
            for c in 0..n {
                let mut m = vec![0u64; n];
                m[r] = 1u64 << c;
                all.push(m);
            }
        }
        return all;
    }

    let q_perp = q_echelon.nullspace();
    let q_piv_mats: Vec<Vec<u64>> = q_echelon
        .pivot_rows()
        .iter()
        .map(|v| decode_sym_form(v, n, &pairs))
        .collect();
    let w_pair_lists: Vec<Vec<(usize, usize)>> = q_perp
        .iter()
        .map(|w| {
            (0..num_pairs)
                .filter(|&i| w.get_bit(i))
                .map(|i| pairs[i])
                .collect()
        })
        .collect();

    let mut eqs = Gf2WideBasis640::new(cols);
    'outer: for q in &q_piv_mats {
        for ps in &w_pair_lists {
            let mut row = Bits640::zero();
            for &(a, b) in ps {
                // (B^T Q + Q B)_{a, b} = sum_r (B_{r, a} Q_{r, b} + Q_{a, r} B_{r, b}).
                for r in 0..n {
                    if ((q[r] >> b) & 1) != 0 {
                        row.toggle_bit(r * n + a);
                    }
                    if ((q[a] >> r) & 1) != 0 {
                        row.toggle_bit(r * n + b);
                    }
                }
            }
            if !row.is_zero() {
                eqs.insert(row);
                if eqs.rank() == cols {
                    break 'outer;
                }
            }
        }
    }

    eqs.nullspace()
        .iter()
        .map(|v| decode_mat_bits640(v, n))
        .collect()
}

// ============================================================================
// 3. Scrambled Kasami Generators (Truth-Table n <= 16; Symbolic k = 3 up to n = 22)
// ============================================================================

/// Parameter choice for Kasami coefficient `lambda in GF(2^n)* \ (GF(2^n)*)^3`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum KasamiLambdaMode {
    /// Random non-cube `lambda in GF(2^n)*`.
    RandomNonCube,
    /// `lambda = omega in F_4 \ F_2` (valid whenever `n = 2m` with `m` odd, e.g. `n = 10, 14`;
    /// at `n = 14, k = 3`, this is the Canteaut-Daum-Dobbertin-Leander non-weakly-normal bent class).
    F4NonWeaklyNormal,
}

/// Affine-scrambled and affine-modulated Kasami bent Extremal Forrelation instance on `n`
/// bits: `n in {8, 10, 12, 14, 16}` via the truth-table `generate` (exact FWHT dual table),
/// or `n in {10, 14, 16, 20, 22}` via `generate_symbolic_k3` (empty dual table).
#[derive(Clone, Debug)]
pub struct ScrambledKasamiWideInstance {
    pub n: usize,
    pub m: usize,
    pub k: usize,
    pub exponent: u64,
    pub mod_poly: u64,
    pub lambda: u64,
    pub lambda_mode: KasamiLambdaMode,
    pub f_anf: AnfPoly,
    pub a_mat: Vec<u64>,
    pub a_inv: Vec<u64>,
    pub b_shift: u64,
    pub c_mask: u64,
    pub d_const: u8,
    pub sigma: u8,
    pub dual_table: Vec<u8>,
}

/// Exact ANF of `z |-> Tr(lambda * (A z ^ b)^e) ^ <c, z> ^ d` computed symbolically.
///
/// Writing `u(z) = A z ^ b = b + sum_i z_i a_i` (`a_i` = column `i` of `A`, read as an element of
/// `GF(2^n)`), each Frobenius power `u^(2^s) = b^(2^s) + sum_i z_i a_i^(2^s)` is an affine
/// `GF(2^n)`-valued form with `n + 1` terms. For `e = sum_{s in S} 2^s`, the product of the `|S|`
/// forms (reducing `z_i^2 = z_i` by mask union) has at most `sum_{j <= |S|} C(n, j)` terms, and
/// the Boolean ANF coefficient of `z^mask` is `Tr(lambda * coeff_mask)` by `F_2`-linearity of the
/// trace. Cost: `O(|S| * n * sum_{j <= |S|} C(n, j))` field multiplications and the same memory;
/// for Kasami `k = 3` (`e = 57`, `|S| = 4`) this is `O(n^5)` time, `O(n^4)` memory, with no
/// `2^n` truth table or transform.
pub fn affine_power_trace_anf(
    n: usize,
    mod_poly: u64,
    lambda: u64,
    a_mat: &[u64],
    b_shift: u64,
    exponent: u64,
    c_mask: u64,
    d_const: u8,
) -> AnfPoly {
    use std::collections::HashMap;
    assert_eq!(a_mat.len(), n);
    let frob = |x: u64, s: u32| -> u64 {
        let mut y = x;
        for _ in 0..s {
            y = gf2m_mul(y, y, n, mod_poly);
        }
        y
    };
    let cols: Vec<u64> = (0..n)
        .map(|i| {
            let mut col = 0u64;
            for (r, &row) in a_mat.iter().enumerate() {
                col |= ((row >> i) & 1) << r;
            }
            col
        })
        .collect();

    let mut prod: HashMap<u64, u64> = HashMap::new();
    prod.insert(0, 1);
    let mut e = exponent;
    while e != 0 {
        let s = e.trailing_zeros();
        e &= e - 1;
        let mut form: Vec<(u64, u64)> = Vec::with_capacity(n + 1);
        form.push((0, frob(b_shift, s)));
        for (i, &col) in cols.iter().enumerate() {
            form.push((1u64 << i, frob(col, s)));
        }
        let mut next: HashMap<u64, u64> = HashMap::with_capacity(prod.len() * (n + 1));
        for (&mask, &coeff) in &prod {
            for &(lm, lc) in &form {
                if lc == 0 {
                    continue;
                }
                *next.entry(mask | lm).or_insert(0) ^= gf2m_mul(coeff, lc, n, mod_poly);
            }
        }
        next.retain(|_, v| *v != 0);
        prod = next;
    }

    let mut mons: Vec<u64> = prod
        .into_iter()
        .filter(|&(_, coeff)| gf2m_trace(gf2m_mul(lambda, coeff, n, mod_poly), n, mod_poly) != 0)
        .map(|(mask, _)| mask)
        .collect();
    for i in 0..n {
        if ((c_mask >> i) & 1) != 0 {
            mons.push(1u64 << i);
        }
    }
    if (d_const & 1) != 0 {
        mons.push(0);
    }
    AnfPoly::from_monomials(n, mons)
}

impl ScrambledKasamiWideInstance {
    pub fn generate(
        n: usize,
        k: usize,
        mode: KasamiLambdaMode,
        sigma: u8,
        rng: &mut SplitMix64,
    ) -> Self {
        assert!(matches!(n, 8 | 10 | 12 | 14 | 16));
        let m = n / 2;
        let mod_poly = kasami_primitive_poly(n);
        let exponent = (1u64 << (2 * k)) - (1u64 << k) + 1;
        let ord = (1u64 << n) - 1;
        assert_eq!(ord % 3, 0);
        let cube_check_exp = ord / 3;

        let lambda = match mode {
            KasamiLambdaMode::F4NonWeaklyNormal => {
                let om = gf2m_pow(2, cube_check_exp, n, mod_poly);
                assert_ne!(
                    gf2m_pow(om, cube_check_exp, n, mod_poly),
                    1,
                    "omega in F_4 is only a non-cube when m = n/2 is odd"
                );
                om
            }
            KasamiLambdaMode::RandomNonCube => loop {
                let cand = rng.next_nonzero_mask(n);
                if gf2m_pow(cand, cube_check_exp, n, mod_poly) != 1 {
                    break cand;
                }
            },
        };

        let a_mat = gf2_random_invertible(n, rng);
        let a_inv = gf2_invert(&a_mat).expect("invertible A");
        let b_shift = rng.next_mask(n);
        let c_mask = rng.next_mask(n);
        let d_const = (rng.next_u64() & 1) as u8;

        let sz = 1usize << n;
        let tr_tbl: Vec<u8> = (0..sz)
            .map(|x| gf2m_trace(x as u64, n, mod_poly))
            .collect();
        let mut pow_tbl = vec![0u64; sz];
        for x in 1..sz {
            pow_tbl[x] = gf2m_pow(x as u64, exponent, n, mod_poly);
        }

        let mut tt = vec![0u8; sz];
        let mut w_spec = Vec::with_capacity(sz);
        for z in 0..sz {
            let az = gf2_mat_vec(&a_mat, z as u64) ^ b_shift;
            let prod = gf2m_mul(lambda, pow_tbl[az as usize], n, mod_poly);
            let bit = tr_tbl[prod as usize] ^ gf2_dot(c_mask, z as u64) ^ d_const;
            tt[z] = bit;
            w_spec.push(if bit != 0 { -1i128 } else { 1i128 });
        }

        fwht_in_place(&mut w_spec);
        let target = 1i128 << m;
        assert!(
            w_spec.iter().all(|&v| v.abs() == target),
            "scrambled Kasami instance must be strictly bent"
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
            lambda_mode: mode,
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

    /// Symbolic degree-4 Kasami generator (`k = 3`, `d = 57 = 2^0 + 2^3 + 2^4 + 2^5`) for even
    /// `n` with `3 not| n` and `10 <= n <= 24` (so `n in {10, 14, 16, 20, 22}`; at `n = 18, 24`
    /// `gcd(3, n) = 3` and `x^57` is not a Kasami bent exponent). Draws the secret key from `rng`
    /// in the same order as `generate`, so for `n <= 16` both constructors return the same
    /// instance from the same seed. Builds `f_anf` via `affine_power_trace_anf` in `O(n^5)` time
    /// and `O(n^4)` memory, and does not allocate a truth table or dual table; the dual `G` is
    /// available only at `w = c_mask` through `dual_at_c_mask` (see `eval_g`).
    pub fn generate_symbolic_k3(
        n: usize,
        mode: KasamiLambdaMode,
        sigma: u8,
        rng: &mut SplitMix64,
    ) -> Self {
        assert!(
            (n & 1) == 0 && (10..=24).contains(&n) && n % 3 != 0,
            "symbolic k = 3 Kasami requires even n in [10, 24] with gcd(3, n) = 1, got {}",
            n
        );
        let k = 3usize;
        let m = n / 2;
        let mod_poly = kasami_primitive_poly(n);
        let exponent = (1u64 << (2 * k)) - (1u64 << k) + 1;
        let ord = (1u64 << n) - 1;
        let cube_check_exp = ord / 3;
        let lambda = match mode {
            KasamiLambdaMode::F4NonWeaklyNormal => {
                let om = gf2m_pow(2, cube_check_exp, n, mod_poly);
                assert_ne!(
                    gf2m_pow(om, cube_check_exp, n, mod_poly),
                    1,
                    "omega in F_4 is only a non-cube when m = n/2 is odd"
                );
                om
            }
            KasamiLambdaMode::RandomNonCube => loop {
                let cand = rng.next_nonzero_mask(n);
                if gf2m_pow(cand, cube_check_exp, n, mod_poly) != 1 {
                    break cand;
                }
            },
        };
        let a_mat = gf2_random_invertible(n, rng);
        let a_inv = gf2_invert(&a_mat).expect("invertible A");
        let b_shift = rng.next_mask(n);
        let c_mask = rng.next_mask(n);
        let d_const = (rng.next_u64() & 1) as u8;
        let f_anf =
            affine_power_trace_anf(n, mod_poly, lambda, &a_mat, b_shift, exponent, c_mask, d_const);
        Self {
            n,
            m,
            k,
            exponent,
            mod_poly,
            lambda,
            lambda_mode: mode,
            f_anf,
            a_mat,
            a_inv,
            b_shift,
            c_mask,
            d_const,
            sigma: sigma & 1,
            dual_table: Vec::new(),
        }
    }

    pub fn true_origin(&self) -> u64 {
        gf2_mat_vec(&self.a_inv, self.b_shift)
    }

    /// Closed-form value of the unsigned dual `K_dual(c) = (m mod 2) ^ d` at the single point
    /// `w = c`: `K(z) = f(A z ^ b) ^ <c, z> ^ d` gives `K_dual(c) = f_dual(0) ^ d` (the phase
    /// `<A^{-T} 0, b>` vanishes), and Carlitz's evaluation of `sum_x (-1)^Tr(lambda x^(2^k + 1))`
    /// for non-cube `lambda` gives `f_dual(0) = m mod 2`. Cross-checked against the FWHT
    /// `dual_table` at `n = 10, 14` in the test suite.
    pub fn dual_at_c_mask(&self) -> u8 {
        ((self.m & 1) as u8) ^ self.d_const
    }

    /// Dual oracle `G(w) = K_dual(w) ^ sigma`. Truth-table instances answer every `w`; symbolic
    /// instances (`dual_table` empty) answer only `w = c_mask` and panic elsewhere.
    pub fn eval_g(&self, w: u64) -> u8 {
        if self.dual_table.is_empty() {
            assert_eq!(
                w, self.c_mask,
                "symbolic Kasami instance answers the dual oracle only at w = c_mask"
            );
            return self.dual_at_c_mask() ^ self.sigma;
        }
        self.dual_table[w as usize] ^ self.sigma
    }
}

// ============================================================================
// 4. Tier 1: Universal F_4-Symmetry 1-Query Break (All Even n >= 8, Normal or Non-Normal)
// ============================================================================

/// Finds a matrix `M_omega` in `span(basis)` satisfying the `F_4` relation `M^2 ^ M ^ I = 0`.
pub fn find_f4_element_in_algebra(basis: &[Vec<u64>], n: usize) -> Option<Vec<u64>> {
    let id = gf2_mat_id(n);
    let is_f4 = |m: &[u64]| -> bool {
        if gf2_mat_is_zero(m) || m == id.as_slice() {
            return false;
        }
        let m2 = gf2_mat_mul(m, m, n);
        gf2_mat_add(&gf2_mat_add(&m2, m), &id)
            .iter()
            .all(|&r| r == 0)
    };

    // Fast path 1: direct basis check and pairwise XORs (always hits when dim <= 4).
    for m in basis {
        if is_f4(m) {
            return Some(m.clone());
        }
    }
    if basis.len() <= 8 {
        for mask in 1usize..(1usize << basis.len()) {
            let mut acc = vec![0u64; n];
            for (i, m) in basis.iter().enumerate() {
                if ((mask >> i) & 1) != 0 {
                    for r in 0..n {
                        acc[r] ^= m[r];
                    }
                }
            }
            if is_f4(&acc) {
                return Some(acc);
            }
        }
    }

    // Fast path 2: associative closure / Frobenius exponentiation M^{(2^n - 1)/3}.
    let ord_third = ((1u64 << n) - 1) / 3;
    for m in basis {
        let cand = gf2_mat_pow(m, ord_third, n);
        if is_f4(&cand) {
            return Some(cand);
        }
    }
    // Try deterministic linear combinations in larger commutative algebras.
    let mut rng = SplitMix64::new(0x5f37_59df_u64 ^ (n as u64));
    for _ in 0..64 {
        let mut acc = vec![0u64; n];
        for m in basis {
            if (rng.next_u64() & 1) != 0 {
                for r in 0..n {
                    acc[r] ^= m[r];
                }
            }
        }
        let cand = gf2_mat_pow(&acc, ord_third, n);
        if is_f4(&cand) {
            return Some(cand);
        }
    }
    None
}

#[derive(Clone, Debug)]
pub struct KasamiSingleQueryResult {
    pub recovered_sigma: u8,
    pub recovered_origin: u64,
    pub recovered_c_mask: u64,
    pub recovered_d_const: u8,
    pub m_omega: Vec<u64>,
    pub dim_ext_deriv: usize,
    pub query_point: u64,
}

/// Deterministic polynomial-time 1-query break of ANY affine-scrambled and
/// affine-modulated Kasami bent Extremal Forrelation pair `(K, G)` on `n = 2m` bits
/// (normal or non-normal):
/// 1. Extracts `M_omega` (`M_omega^2 ^ M_omega ^ I = 0`) from `der_ext(T_K)`.
/// 2. Recovers exact secret origin `z_0 = A^{-1} b` via `recover_shift_from_symmetry_matrix`.
/// 3. Recovers exact secret linear mask `c` and constant `d` via
///    `K(z_0 ^ M_omega e_i) ^ K(z_0 ^ e_i) = <c, (M_omega ^ I) e_i>` (`(M_omega ^ I)^{-1} = M_omega`).
/// 4. Queries `G(c)` ONCE and computes `sigma = (m mod 2) ^ d ^ G(c)` via the
///    contragredient dual identity `K_dual(c) = f_dual(0) ^ d` and Carlitz cubic trace sum.
pub fn kasami_f4_single_query_attack<F>(
    f: &AnfPoly,
    query_g: F,
) -> Result<KasamiSingleQueryResult, String>
where
    F: Fn(u64) -> u8,
{
    if f.n < 4 || (f.n & 1) != 0 {
        return Err("requires even n >= 4".to_string());
    }
    let n = f.n;
    let m = n / 2;
    let ext = compute_ext_deriv_algebra_wide(f);
    let center = compute_lie_center_wide(&ext, n);

    let m_omega = find_f4_element_in_algebra(&center, n)
        .or_else(|| find_f4_element_in_algebra(&ext, n))
        .ok_or_else(|| {
            format!(
                "no F_4 symmetry M_omega found in der_ext (dim_ext={}, dim_center={})",
                ext.len(),
                center.len()
            )
        })?;

    let z0 = recover_shift_from_symmetry_matrix(f, &m_omega)
        .ok_or_else(|| "failed to recover secret shift z_0 from M_omega".to_string())?;

    // By sek_scalar_symmetry_shift_equation:
    // v_i := K(z_0 ^ M_omega e_i) ^ K(z_0 ^ e_i) = <c, (M_omega ^ I) e_i> = ((M_omega^T ^ I) c)_i.
    // Since M_omega^2 ^ M_omega ^ I = 0, (M_omega^T ^ I)^{-1} = M_omega^T.
    let mut v_vec = 0u64;
    for i in 0..n {
        let ei = 1u64 << i;
        let bit = f.eval(z0 ^ gf2_mat_vec(&m_omega, ei)) ^ f.eval(z0 ^ ei);
        if bit != 0 {
            v_vec |= ei;
        }
    }
    let m_omega_t = gf2_transpose(&m_omega, n);
    let c_mask = gf2_mat_vec(&m_omega_t, v_vec);
    let d_const = f.eval(z0) ^ gf2_dot(c_mask, z0);

    // Single query to G at w* = c_mask.
    let sigma = ((m & 1) as u8) ^ d_const ^ (query_g(c_mask) & 1);

    Ok(KasamiSingleQueryResult {
        recovered_sigma: sigma,
        recovered_origin: z0,
        recovered_c_mask: c_mask,
        recovered_d_const: d_const,
        m_omega,
        dim_ext_deriv: ext.len(),
        query_point: c_mask,
    })
}

// ============================================================================
// 5. Tier 2: Full White-Box Key Recovery via Q_K^even Lie Stabilizer & Field Iso
// ============================================================================

/// Finds a matrix `T` in the recovered `n`-dimensional commutative matrix field `E ~= GF(2^n)`
/// satisfying `target_prim_poly(T) = 0`, using minimal-polynomial extraction and
/// characteristic-2 Cantor-Zassenhaus trace splitting in `GF(2^n)[Y]`.
pub fn find_primitive_root_in_matrix_field(
    field_basis: &[Vec<u64>],
    n: usize,
    target_prim_poly: u64,
) -> Result<Vec<u64>, String> {
    if field_basis.len() != n {
        return Err(format!(
            "expected {}-dimensional field basis, got {}",
            n,
            field_basis.len()
        ));
    }
    let id = gf2_mat_id(n);
    let mut rng = SplitMix64::new(0x9e37_79b9_u64 ^ ((n as u64) << 16));

    // Step 1: pick a generator G in E whose powers I, G, ..., G^{n-1} span E.
    let (pows, q_poly) = loop {
        let mask = rng.next_nonzero_mask(n);
        let mut g = vec![0u64; n];
        for i in 0..n {
            if ((mask >> i) & 1) != 0 {
                for r in 0..n {
                    g[r] ^= field_basis[i][r];
                }
            }
        }
        let mut pows = Vec::with_capacity(n + 1);
        pows.push(id.clone());
        for _ in 0..n {
            let next = gf2_mat_mul(pows.last().unwrap(), &g, n);
            pows.push(next);
        }
        let encs: Vec<Bits640> = pows.iter().map(|p| encode_mat_bits640(p, n)).collect();
        let mut b = Gf2WideBasis640::new(n * n);
        for enc in encs.iter().take(n) {
            b.insert(*enc);
        }
        if b.rank() == n {
            // Solve sum_{i=0}^{n-1} q_i * enc(G^i) = enc(G^n) over GF(2).
            let mut rows = Vec::new();
            let mut rhs = Vec::new();
            for bit in 0..(n * n) {
                let mut row = 0u64;
                for i in 0..n {
                    if encs[i].get_bit(bit) {
                        row |= 1u64 << i;
                    }
                }
                let rhs_bit = if encs[n].get_bit(bit) { 1u8 } else { 0u8 };
                if row != 0 || rhs_bit != 0 {
                    rows.push(row);
                    rhs.push(rhs_bit);
                }
            }
            if let Some((q_low, 0)) = gf2_solve_with_nullity(&rows, &rhs, n) {
                break (pows, (1u64 << n) | q_low);
            }
        }
    };

    // Step 2: polynomial arithmetic over K = F_2[x]/(q_poly).
    let k_mul = |a: u64, b: u64| gf2m_mul(a, b, n, q_poly);
    let k_inv = |a: u64| gf2m_pow(a, (1u64 << n) - 2, n, q_poly);

    let poly_trim = |p: &mut Vec<u64>| {
        while matches!(p.last(), Some(&0)) {
            p.pop();
        }
    };

    let poly_mod = |mut a: Vec<u64>, b: &[u64]| -> Vec<u64> {
        poly_trim(&mut a);
        let db = b.len() - 1;
        let inv_lb = k_inv(b[db]);
        while a.len() > db && !a.is_empty() {
            let shift = a.len() - 1 - db;
            let coef = k_mul(*a.last().unwrap(), inv_lb);
            for i in 0..=db {
                a[shift + i] ^= k_mul(coef, b[i]);
            }
            poly_trim(&mut a);
        }
        a
    };

    let poly_mul_mod = |a: &[u64], b: &[u64], modp: &[u64]| -> Vec<u64> {
        if a.is_empty() || b.is_empty() {
            return Vec::new();
        }
        let mut res = vec![0u64; a.len() + b.len() - 1];
        for (i, &ca) in a.iter().enumerate() {
            if ca != 0 {
                for (j, &cb) in b.iter().enumerate() {
                    if cb != 0 {
                        res[i + j] ^= k_mul(ca, cb);
                    }
                }
            }
        }
        poly_mod(res, modp)
    };

    let poly_gcd = |mut a: Vec<u64>, mut b: Vec<u64>| -> Vec<u64> {
        poly_trim(&mut a);
        poly_trim(&mut b);
        while !b.is_empty() {
            let rem = poly_mod(a, &b);
            a = b;
            b = rem;
        }
        if let Some(&lead) = a.last() {
            let inv_l = k_inv(lead);
            for c in &mut a {
                *c = k_mul(*c, inv_l);
            }
        }
        a
    };

    // Factor target_prim_poly(Y) in K[Y] down to one linear factor (Y + r).
    let mut cur: Vec<u64> = (0..=n).map(|i| (target_prim_poly >> i) & 1).collect();
    poly_trim(&mut cur);

    let mut attempts = 0usize;
    while cur.len() > 2 {
        attempts += 1;
        if attempts > 512 {
            return Err("Cantor-Zassenhaus trace splitting failed to split target polynomial".to_string());
        }
        let a = rng.next_nonzero_mask(n);
        let b = rng.next_mask(n);
        let mut term = poly_mod(vec![b, a], &cur);
        let mut tr_p = term.clone();
        for _ in 1..n {
            term = poly_mul_mod(&term, &term, &cur);
            if term.len() > tr_p.len() {
                tr_p.resize(term.len(), 0);
            }
            for (i, &c) in term.iter().enumerate() {
                tr_p[i] ^= c;
            }
            poly_trim(&mut tr_p);
        }
        let g = poly_gcd(cur.clone(), tr_p);
        if g.len() > 1 && g.len() < cur.len() {
            cur = g;
        }
    }
    if cur.len() != 2 {
        return Err("failed to isolate linear root factor".to_string());
    }
    let root_elem = cur[0];
    let mut t_mat = vec![0u64; n];
    for i in 0..n {
        if ((root_elem >> i) & 1) != 0 {
            for r in 0..n {
                t_mat[r] ^= pows[i][r];
            }
        }
    }

    // Verify target_prim_poly(T) == 0.
    let mut check = vec![0u64; n];
    let mut tp = id;
    for i in 0..=n {
        if ((target_prim_poly >> i) & 1) != 0 {
            for r in 0..n {
                check[r] ^= tp[r];
            }
        }
        tp = gf2_mat_mul(&tp, &t_mat, n);
    }
    if !gf2_mat_is_zero(&check) {
        return Err("recovered root matrix T failed minimal polynomial check".to_string());
    }
    Ok(t_mat)
}

#[derive(Clone, Debug)]
pub struct KasamiFullKeyRecoveryResult {
    pub n: usize,
    pub mod_poly: u64,
    pub a_hat: Vec<u64>,
    pub lambda_hat: u64,
    pub b_hat: u64,
    pub recovered_origin: u64,
    pub recovered_c_mask: u64,
    pub recovered_d_const: u8,
    pub recovered_sigma: u8,
    pub dim_q_span: usize,
    pub dim_stab_q: usize,
    pub dim_alg_from_stab_q: usize,
    pub dim_q_even: usize,
    pub dim_stab_q_even: usize,
    pub query_point: u64,
}

impl KasamiFullKeyRecoveryResult {
    /// Symbolic ANF of the reconstructed key `Tr(lambda_hat * (A_hat z ^ b_hat)^57) ^ <c, z> ^ d`
    /// (`O(n^5)` time via `affine_power_trace_anf`, no truth table).
    pub fn reconstructed_anf(&self) -> AnfPoly {
        affine_power_trace_anf(
            self.n,
            self.mod_poly,
            self.lambda_hat,
            &self.a_hat,
            self.b_hat,
            57,
            self.recovered_c_mask,
            self.recovered_d_const,
        )
    }

    /// Evaluates the reconstructed Kasami function `Tr(lambda_hat * (A_hat z ^ b_hat)^57) ^ <c, z> ^ d`.
    pub fn eval_reconstructed(&self, z: u64) -> u8 {
        let x = gf2_mat_vec(&self.a_hat, z) ^ self.b_hat;
        let xp = if x == 0 {
            0
        } else {
            gf2m_pow(x, 57, self.n, self.mod_poly)
        };
        gf2m_trace(
            gf2m_mul(self.lambda_hat, xp, self.n, self.mod_poly),
            self.n,
            self.mod_poly,
        ) ^ gf2_dot(self.recovered_c_mask, z)
            ^ self.recovered_d_const
    }
}

/// Deterministic polynomial-time FULL WHITE-BOX KEY RECOVERY and 1-query extremal break
/// of affine-scrambled and affine-modulated degree-4 Kasami (`k = 3, d = 57`) bent functions
/// for even `n >= 14` with `gcd(3, n) = 1` and a tabulated primitive polynomial (currently
/// `n in {14, 16, 20, 22}`, including the `lambda in F_4 \ F_2` classes at `n = 14, 22`);
/// `poly(n)` time on the `O(n^4)`-size ANF:
/// 1. Recovers `(M_omega, z_0, c, d, sigma)` via Tier 1 (`kasami_f4_single_query_attack`).
/// 2. Computes `Q_K` and projects onto `Q_K^even = (I + Delta_{M_omega})(Q_K) = W_2 + W_4`.
/// 3. Computes `E = stab(Q_K^even)` (exact `n`-dimensional secret field `A^{-1} GF(2^n) A`).
/// 4. Extracts a canonical primitive root `T in E` of `kasami_primitive_poly(n)`, constructs
///    `A_hat` satisfying `A z = x_0 * A_hat(z)^{2^j}`, and recovers `lambda_hat` via an
///    `n`-variable GF(2) linear system.
pub fn kasami_jet_full_key_recovery_attack<F>(
    f: &AnfPoly,
    query_g: F,
) -> Result<KasamiFullKeyRecoveryResult, String>
where
    F: Fn(u64) -> u8,
{
    let n = f.n;
    if n < 14 || (n & 1) != 0 {
        return Err("full key recovery via Q_K^even requires even n >= 14".to_string());
    }
    if f.degree() != 4 {
        return Err(format!("expected degree-4 Kasami (k=3), got deg {}", f.degree()));
    }
    let mod_poly = kasami_primitive_poly(n);

    // Tier 1: M_omega, z_0, c, d, sigma in 1 query.
    let t1 = kasami_f4_single_query_attack(f, query_g)?;

    // Tier 2: Q_K, unprojected stab(Q_K), and projected Q_K^even -> exact field E = stab(Q_K^even).
    let (_num_pairs, q_basis) = compute_quad_deriv_span(f);
    let dim_q_span = q_basis.len();
    let stab_q = compute_quad_span_stabilizer(n, &q_basis);
    let dim_stab_q = stab_q.len();
    let alg_from_stab_q = if dim_stab_q <= n {
        gf2_generated_algebra(&stab_q, n)
    } else {
        stab_q.clone()
    };
    let dim_alg_from_stab_q = alg_from_stab_q.len();

    let q_even = project_f4_even_quad_span(n, &q_basis, &t1.m_omega);
    let dim_q_even = q_even.len();
    let stab_q_even = compute_quad_span_stabilizer(n, &q_even);
    let dim_stab_q_even = stab_q_even.len();

    let field_basis = if dim_stab_q_even == n {
        stab_q_even
    } else if dim_alg_from_stab_q == n {
        alg_from_stab_q
    } else {
        return Err(format!(
            "failed to isolate {}-dim secret field (dim_stab_q_even={}, dim_alg_from_stab_q={})",
            n, dim_stab_q_even, dim_alg_from_stab_q
        ));
    };

    // Extract canonical root T of mod_poly inside the recovered matrix field.
    let t_mat = find_primitive_root_in_matrix_field(&field_basis, n, mod_poly)?;

    // Build basis columns v_0 = e_0, T e_0, ..., T^{n-1} e_0 and invert to get A_hat.
    let mut cols_v = Vec::with_capacity(n);
    cols_v.push(1u64);
    for _ in 1..n {
        let next = gf2_mat_vec(&t_mat, *cols_v.last().unwrap());
        cols_v.push(next);
    }
    let mut b_frame = vec![0u64; n];
    for (col, &vec) in cols_v.iter().enumerate() {
        for row in 0..n {
            if ((vec >> row) & 1) != 0 {
                b_frame[row] |= 1u64 << col;
            }
        }
    }
    let a_hat = gf2_invert(&b_frame)
        .ok_or_else(|| "cyclic orbit of T failed to span F_2^n".to_string())?;
    let b_hat = gf2_mat_vec(&a_hat, t1.recovered_origin);

    // Recover lambda_hat via an n-variable linear system over deterministic probes.
    let mut rng = SplitMix64::new(0x243f_6a88_85a3_08d3_u64 ^ (n as u64));
    let mut rows = Vec::with_capacity(4 * n);
    let mut rhs = Vec::with_capacity(4 * n);
    for _ in 0..(4 * n) {
        let z = rng.next_nonzero_mask(n);
        let x_hat = gf2_mat_vec(&a_hat, z);
        let xp = gf2m_pow(x_hat, 57, n, mod_poly);
        let mut row = 0u64;
        for bit_i in 0..n {
            if gf2m_trace(gf2m_mul(1u64 << bit_i, xp, n, mod_poly), n, mod_poly) != 0 {
                row |= 1u64 << bit_i;
            }
        }
        let pt = z ^ t1.recovered_origin;
        let target = f.eval(pt) ^ gf2_dot(t1.recovered_c_mask, pt) ^ t1.recovered_d_const;
        rows.push(row);
        rhs.push(target);
    }
    let (lambda_hat, nullity) = gf2_solve_with_nullity(&rows, &rhs, n)
        .ok_or_else(|| "inconsistent linear system for lambda_hat".to_string())?;
    if nullity != 0 {
        return Err(format!("underdetermined lambda_hat system (nullity={})", nullity));
    }

    Ok(KasamiFullKeyRecoveryResult {
        n,
        mod_poly,
        a_hat,
        lambda_hat,
        b_hat,
        recovered_origin: t1.recovered_origin,
        recovered_c_mask: t1.recovered_c_mask,
        recovered_d_const: t1.recovered_d_const,
        recovered_sigma: t1.recovered_sigma,
        dim_q_span,
        dim_stab_q,
        dim_alg_from_stab_q,
        dim_q_even,
        dim_stab_q_even,
        query_point: t1.query_point,
    })
}

// ============================================================================
// 6. Multi-Monomial & Hyperoval Escape Frontier Generators and Diagnostics
// ============================================================================

/// Affine-scrambled and affine-modulated Payne hyperoval H-class bent function
/// `F(z) = Tr_m(x * H(y * x^{-1})) ^ <c, z> ^ d` with `H(r) = r^{1/6} + r^{1/2} + r^{5/6}`
/// on `n = 2m` bits (`m in {5, 7}`, i.e. `n in {10, 14}`).
#[derive(Clone, Debug)]
pub struct ScrambledPayneHyperovalInstance {
    pub n: usize,
    pub m: usize,
    pub f_anf: AnfPoly,
    pub a_mat: Vec<u64>,
    pub b_shift: u64,
    pub c_mask: u64,
    pub d_const: u8,
    pub sigma: u8,
    pub dual_table: Vec<u8>,
}

impl ScrambledPayneHyperovalInstance {
    pub fn generate(m: usize, sigma: u8, rng: &mut SplitMix64) -> Self {
        assert!(m == 5 || m == 7, "supported odd m in {{5, 7}}");
        let n = 2 * m;
        let poly_m = kasami_primitive_poly(m);
        let field_sz = 1usize << m;
        let ord_m = (1u64 << m) - 1;
        // Exponents 1/6, 1/2, 5/6 mod (2^m - 1).
        let (e1, e2, e3) = match m {
            5 => (26u64, 16u64, 6u64),
            7 => (106u64, 64u64, 22u64),
            _ => unreachable!(),
        };
        debug_assert_eq!((6 * e1) % ord_m, 1);
        debug_assert_eq!((2 * e2) % ord_m, 1);
        debug_assert_eq!((6 * e3) % ord_m, 5);

        let tr_m: Vec<u8> = (0..field_sz)
            .map(|x| gf2m_trace(x as u64, m, poly_m))
            .collect();
        let mut inv_m = vec![0u64; field_sz];
        let mut h_tbl = vec![0u64; field_sz];
        for r in 1..field_sz {
            inv_m[r] = gf2m_pow(r as u64, ord_m - 1, m, poly_m);
            h_tbl[r] = gf2m_pow(r as u64, e1, m, poly_m)
                ^ gf2m_pow(r as u64, e2, m, poly_m)
                ^ gf2m_pow(r as u64, e3, m, poly_m);
        }

        let a_mat = gf2_random_invertible(n, rng);
        let b_shift = rng.next_mask(n);
        let c_mask = rng.next_mask(n);
        let d_const = (rng.next_u64() & 1) as u8;
        let half_mask = (1u64 << m) - 1;

        let sz = 1usize << n;
        let mut tt = vec![0u8; sz];
        let mut w_spec = Vec::with_capacity(sz);
        for z in 0..sz {
            let az = gf2_mat_vec(&a_mat, z as u64) ^ b_shift;
            let x = az & half_mask;
            let y = az >> m;
            let base = if x == 0 {
                0
            } else {
                let ratio = gf2m_mul(y, inv_m[x as usize], m, poly_m);
                tr_m[gf2m_mul(x, h_tbl[ratio as usize], m, poly_m) as usize]
            };
            let bit = base ^ gf2_dot(c_mask, z as u64) ^ d_const;
            tt[z] = bit;
            w_spec.push(if bit != 0 { -1i128 } else { 1i128 });
        }

        fwht_in_place(&mut w_spec);
        let target = 1i128 << m;
        assert!(
            w_spec.iter().all(|&v| v.abs() == target),
            "Payne hyperoval H-class function must be strictly bent"
        );
        let dual_table: Vec<u8> = w_spec
            .into_iter()
            .map(|v| if v < 0 { 1u8 } else { 0u8 })
            .collect();
        let f_anf = AnfPoly::from_truth_table(n, &tt);

        Self {
            n,
            m,
            f_anf,
            a_mat,
            b_shift,
            c_mask,
            d_const,
            sigma: sigma & 1,
            dual_table,
        }
    }

    pub fn eval_g(&self, w: u64) -> u8 {
        self.dual_table[w as usize] ^ self.sigma
    }
}

/// Affine-scrambled Dobbertin-Leander-Canteaut-Carlet-Felke-Gaborit binomial Niho bent function
/// at `n = 10` (`s = 3, d = 94, deg = 5`) or `n = 12` (`s = 1/6, d = 694, deg = 6`).
#[derive(Clone, Debug)]
pub struct ScrambledDobbertinNihoInstance {
    pub n: usize,
    pub m: usize,
    pub exponent: u64,
    pub f_anf: AnfPoly,
    pub a_mat: Vec<u64>,
    pub b_shift: u64,
    pub c_mask: u64,
    pub d_const: u8,
    pub sigma: u8,
    pub dual_table: Vec<u8>,
}

impl ScrambledDobbertinNihoInstance {
    pub fn generate(n: usize, sigma: u8, rng: &mut SplitMix64) -> Self {
        assert!(n == 10 || n == 12, "supported n in {{10, 12}}");
        let m = n / 2;
        let mod_poly = kasami_primitive_poly(n);
        let (q_exp, niho_exp, a1_sub, a2) = match n {
            10 => (33u64, 94u64, 620u64, 2u64),
            12 => (65u64, 694u64, 396u64, 2u64),
            _ => unreachable!(),
        };

        let tr_sub = |y: u64| -> u8 {
            let mut acc = 0u64;
            let mut cur = y;
            for _ in 0..m {
                acc ^= cur;
                cur = gf2m_mul(cur, cur, n, mod_poly);
            }
            (acc & 1) as u8
        };

        let sz = 1usize << n;
        let tr_full: Vec<u8> = (0..sz)
            .map(|x| gf2m_trace(x as u64, n, mod_poly))
            .collect();
        let mut base_tt = vec![0u8; sz];
        for x in 1..sz {
            let xq = gf2m_pow(x as u64, q_exp, n, mod_poly);
            let xn = gf2m_pow(x as u64, niho_exp, n, mod_poly);
            base_tt[x] = tr_sub(gf2m_mul(a1_sub, xq, n, mod_poly))
                ^ tr_full[gf2m_mul(a2, xn, n, mod_poly) as usize];
        }

        let a_mat = gf2_random_invertible(n, rng);
        let b_shift = rng.next_mask(n);
        let c_mask = rng.next_mask(n);
        let d_const = (rng.next_u64() & 1) as u8;

        let mut tt = vec![0u8; sz];
        let mut w_spec = Vec::with_capacity(sz);
        for z in 0..sz {
            let az = gf2_mat_vec(&a_mat, z as u64) ^ b_shift;
            let bit = base_tt[az as usize] ^ gf2_dot(c_mask, z as u64) ^ d_const;
            tt[z] = bit;
            w_spec.push(if bit != 0 { -1i128 } else { 1i128 });
        }

        fwht_in_place(&mut w_spec);
        let target = 1i128 << m;
        assert!(
            w_spec.iter().all(|&v| v.abs() == target),
            "Dobbertin binomial Niho instance must be strictly bent"
        );
        let dual_table: Vec<u8> = w_spec
            .into_iter()
            .map(|v| if v < 0 { 1u8 } else { 0u8 })
            .collect();
        let f_anf = AnfPoly::from_truth_table(n, &tt);

        Self {
            n,
            m,
            exponent: niho_exp,
            f_anf,
            a_mat,
            b_shift,
            c_mask,
            d_const,
            sigma: sigma & 1,
            dual_table,
        }
    }

    pub fn eval_g(&self, w: u64) -> u8 {
        self.dual_table[w as usize] ^ self.sigma
    }
}

/// Checks if `der_ext(T)` exposes a rank-`m` nilpotent operator whose kernel yields
/// an affine `m`-plane on `f`, recovering `sigma` in 1 query (captures Dobbertin Niho `n = 10`).
pub fn nilpotent_deriv_single_query_attack<F>(f: &AnfPoly, query_g: F) -> Option<u8>
where
    F: Fn(u64) -> u8,
{
    let n = f.n;
    let m = n / 2;
    let ext = compute_ext_deriv_algebra_wide(f);
    let center = if n <= 12 {
        compute_lie_center(&ext, n)
    } else {
        compute_lie_center_wide(&ext, n)
    };
    let nil = if n <= 12 {
        frobenius_nilradical(&center, n)
    } else {
        Vec::new()
    };

    for n_mat in &nil {
        let ker = gf2_nullspace(n_mat, n);
        if ker.len() != m {
            continue;
        }
        // Recover a coset z_0 where (m-1)-st derivatives along ker vanish.
        let mut rows = Vec::with_capacity(m);
        let mut rhs = Vec::with_capacity(m);
        for omit in 0..m {
            let mut subsets = vec![0u64];
            for (i, &u) in ker.iter().enumerate() {
                if i == omit {
                    continue;
                }
                let cur = subsets.len();
                for j in 0..cur {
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
        let try_coset = |z0: u64| -> Option<u8> {
            let alpha = f.eval(z0);
            let vals: Vec<u8> = ker.iter().map(|&u| f.eval(z0 ^ u) ^ alpha).collect();
            // Fast 2nd-derivative prefilter before full plane check.
            if m >= 2 && (f.eval(z0 ^ ker[0] ^ ker[1]) ^ alpha ^ vals[0] ^ vals[1]) != 0 {
                return None;
            }
            let mut pts = vec![(0u64, alpha)];
            for (&u, &val) in ker.iter().zip(vals.iter()) {
                let cur = pts.len();
                for j in 0..cur {
                    let (s, v) = pts[j];
                    pts.push((s ^ u, v ^ val));
                }
            }
            if pts.iter().all(|&(s, v)| f.eval(z0 ^ s) == v) {
                if let Some((y_star, _)) = gf2_solve_with_nullity(&ker, &vals, n) {
                    return Some(alpha ^ gf2_dot(z0, y_star) ^ (query_g(y_star) & 1));
                }
            }
            None
        };

        if let Some((z0, nullity)) = gf2_solve_with_nullity(&rows, &rhs, n) {
            if let Some(sig) = try_coset(z0) {
                return Some(sig);
            }
            // If D^{m-1} along ker vanishes identically (e.g. Niho where deg(f|_{z+ker}) <= 3),
            // scan the quotient complement of ker to locate the affine coset.
            if nullity > m && m <= 12 {
                let mut basis_check = crate::extremal_forr_crypt::Gf2Basis::new(n);
                for &u in &ker {
                    basis_check.insert(u);
                }
                let mut comp = Vec::with_capacity(n - m);
                for bit in 0..n {
                    let e = 1u64 << bit;
                    if basis_check.insert(e) {
                        comp.push(e);
                    }
                }
                let mut cosets = vec![0u64];
                for &c_vec in &comp {
                    let cur = cosets.len();
                    for j in 0..cur {
                        let next = cosets[j] ^ c_vec;
                        cosets.push(next);
                    }
                }
                for &z_cand in &cosets {
                    if let Some(sig) = try_coset(z_cand) {
                        return Some(sig);
                    }
                }
            }
        }
    }
    None
}

/// Unified comparative invariant summary across bent families and random baselines.
#[derive(Clone, Debug)]
pub struct EscapeFrontierRow {
    pub family: &'static str,
    pub n: usize,
    pub deg: usize,
    pub dim_v2: usize,
    pub dim_v_top: usize,
    pub dim_der_ext: usize,
    pub dim_q_span: usize,
    pub total_pairs: usize,
    pub dim_stab_q: usize,
    pub dim_stab_q_even: Option<usize>,
    pub dim_ann1: usize,
    pub fitting_r2_codim: Option<usize>,
    pub fitting_r2_stab: Option<usize>,
    pub broken_1q: bool,
    pub full_key_recovered: bool,
}

/// Runs the complete invariant and attack battery on an opaque bent `AnfPoly`.
pub fn evaluate_escape_frontier_row<F>(
    family: &'static str,
    f: &AnfPoly,
    true_sigma: u8,
    run_full_j2: bool,
    query_g: F,
) -> EscapeFrontierRow
where
    F: Fn(u64) -> u8,
{
    let n = f.n;
    let deg = f.degree();
    let dim_v2 = compute_linear_derivative_chain_v2(f).len();
    let dim_v_top = compute_top_drop_dim(f);
    let ext = compute_ext_deriv_algebra_wide(f);
    let dim_der_ext = ext.len();
    let (total_pairs, q_basis) = compute_quad_deriv_span(f);
    let dim_q_span = q_basis.len();
    let dim_stab_q = if dim_q_span < total_pairs {
        compute_quad_span_stabilizer(n, &q_basis).len()
    } else {
        n * n
    };

    let (dim_ann1, fitting_r2_codim, fitting_r2_stab) = if run_full_j2 {
        let prof = compute_j2_profile(f, true);
        let codim = match (prof.fitting_r2_rank, prof.fitting_r2_target) {
            (Some(rk), Some(tgt)) => Some(tgt - rk),
            _ => None,
        };
        (prof.ann1_dim, codim, prof.fitting_r2_stab_dim)
    } else {
        (0, None, None)
    };

    // Check Tier 1 (F_4 Kasami 1-query break), Tier 2 (full key recovery for deg-4 n >= 14),
    // and nilpotent derivation kernel break.
    let mut dim_stab_q_even = None;
    let mut full_key_recovered = false;
    let mut broken_1q = false;

    if let Ok(res) = kasami_f4_single_query_attack(f, &query_g) {
        if res.recovered_sigma == (true_sigma & 1) {
            broken_1q = true;
        }
        let q_even = project_f4_even_quad_span(n, &q_basis, &res.m_omega);
        dim_stab_q_even = Some(compute_quad_span_stabilizer(n, &q_even).len());
    }

    if n >= 14 && deg == 4 {
        if let Ok(kres) = kasami_jet_full_key_recovery_attack(f, &query_g) {
            dim_stab_q_even = Some(kres.dim_stab_q_even);
            if kres.recovered_sigma == (true_sigma & 1) {
                broken_1q = true;
            }
            // Spot-check exact functional reconstruction on 64 inputs.
            let mut rng = SplitMix64::new(0x1234_5678);
            if (0..64).all(|_| {
                let z = rng.next_mask(n);
                kres.eval_reconstructed(z) == f.eval(z)
            }) {
                full_key_recovered = true;
            }
        }
    }

    if !broken_1q && n <= 12 {
        if let Some(sig) = nilpotent_deriv_single_query_attack(f, &query_g) {
            if sig == (true_sigma & 1) {
                broken_1q = true;
            }
        }
    }

    EscapeFrontierRow {
        family,
        n,
        deg,
        dim_v2,
        dim_v_top,
        dim_der_ext,
        dim_q_span,
        total_pairs,
        dim_stab_q,
        dim_stab_q_even,
        dim_ann1,
        fitting_r2_codim,
        fitting_r2_stab,
        broken_1q,
        full_key_recovered,
    }
}
