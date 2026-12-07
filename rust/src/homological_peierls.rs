//! Sparse and bit-packed F_2 cubical chain-complex, CSS stabilizer, and homology engine
//! on arbitrary-dimension cubical tori `T_ℓ^d = (Z / ℓ Z)^d` (zero external dependencies).
//!
//! Companion engine to `lean/PvPCore/HomologicalCatalyticWindow.lean`:
//! - Exact cubical boundary `∂_k : C_k(T_ℓ^d) -> C_{k-1}(T_ℓ^d)` and coboundary `δ_k = ∂_{k+1}^T`.
//! - Exact CSS orthogonality verification `H_X H_Z^T = 0 (mod 2)` (`∂_k ∘ ∂_{k+1} = 0`).
//! - Bit-sliced `u64`-word F_2 Gaussian elimination for exact rank, Betti numbers `β_k(T_ℓ^d)`,
//!   and linear-algebraic membership testing `c ∉ im(∂_{k+1})`.
//! - Cubical Poincaré–Hodge duality `★ : C_k(T_ℓ^d) -> C_{d-k}(T_ℓ^d)` intertwining `∂` and `δ`.
//! - Classical 0-form Ising droplet surface tension `2 d m^{d-1}`, quantum `(d, k)` string paths
//!   (barrier 2 in `d ∈ {2, 3}`), and 4D `(2, 2)` Toric Code `4m` membranes + girth-4 meta-checks.

/// Bit-packed binary matrix over `F_2` storing each row as `Vec<u64>` words.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct F2BitMatrix {
    pub nrows: usize,
    pub ncols: usize,
    pub nwords: usize,
    pub rows: Vec<Vec<u64>>,
}

impl F2BitMatrix {
    pub fn zeros(nrows: usize, ncols: usize) -> Self {
        let nwords = ncols.div_ceil(64);
        Self {
            nrows,
            ncols,
            nwords,
            rows: vec![vec![0u64; nwords]; nrows],
        }
    }

    #[inline]
    pub fn xor_entry(&mut self, r: usize, c: usize) {
        debug_assert!(r < self.nrows && c < self.ncols);
        self.rows[r][c >> 6] ^= 1u64 << (c & 63);
    }

    #[inline]
    pub fn get(&self, r: usize, c: usize) -> bool {
        debug_assert!(r < self.nrows && c < self.ncols);
        ((self.rows[r][c >> 6] >> (c & 63)) & 1) != 0
    }

    pub fn transpose(&self) -> Self {
        let mut t = Self::zeros(self.ncols, self.nrows);
        for r in 0..self.nrows {
            for (w_idx, &word) in self.rows[r].iter().enumerate() {
                let mut w = word;
                while w != 0 {
                    let bit = w.trailing_zeros() as usize;
                    let c = (w_idx << 6) + bit;
                    if c < self.ncols {
                        t.xor_entry(c, r);
                    }
                    w &= w - 1;
                }
            }
        }
        t
    }

    /// Returns `true` iff `self * other^T = 0 (mod 2)` (bit-packed dot products).
    pub fn is_orthogonal_rows(&self, other: &Self) -> bool {
        assert_eq!(self.ncols, other.ncols);
        for r1 in &self.rows {
            for r2 in &other.rows {
                let mut parity = 0u32;
                for w in 0..self.nwords {
                    parity ^= (r1[w] & r2[w]).count_ones() & 1;
                }
                if parity != 0 {
                    return false;
                }
            }
        }
        true
    }

    /// Exact `F_2` rank via bit-sliced Gaussian elimination (non-destructive).
    pub fn rank_f2(&self) -> usize {
        let mut rows = self.rows.clone();
        let mut pivot_row = 0usize;
        for col in 0..self.ncols {
            if pivot_row >= self.nrows {
                break;
            }
            let w_idx = col >> 6;
            let mask = 1u64 << (col & 63);
            let mut found = None;
            for r in pivot_row..self.nrows {
                if (rows[r][w_idx] & mask) != 0 {
                    found = Some(r);
                    break;
                }
            }
            if let Some(p) = found {
                rows.swap(pivot_row, p);
                let pivot_words = rows[pivot_row].clone();
                for row in rows.iter_mut().skip(pivot_row + 1) {
                    if (row[w_idx] & mask) != 0 {
                        for w in w_idx..self.nwords {
                            row[w] ^= pivot_words[w];
                        }
                    }
                }
                pivot_row += 1;
            }
        }
        pivot_row
    }

    /// Returns `true` iff the row vector `v` lies in the `F_2` row space of `self`.
    pub fn in_row_space(&self, v: &[u64]) -> bool {
        assert_eq!(v.len(), self.nwords);
        let base_rank = self.rank_f2();
        let mut aug = self.clone();
        aug.rows.push(v.to_vec());
        aug.nrows += 1;
        aug.rank_f2() == base_rank
    }
}

/// Bit-packed `F_2` chain vector in `C_k(T_ℓ^d)`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct F2Chain {
    pub ncells: usize,
    pub words: Vec<u64>,
}

impl F2Chain {
    pub fn zeros(ncells: usize) -> Self {
        Self {
            ncells,
            words: vec![0u64; ncells.div_ceil(64)],
        }
    }

    #[inline]
    pub fn toggle(&mut self, idx: usize) {
        debug_assert!(idx < self.ncells);
        self.words[idx >> 6] ^= 1u64 << (idx & 63);
    }

    #[inline]
    pub fn set(&mut self, idx: usize, val: bool) {
        debug_assert!(idx < self.ncells);
        if val {
            self.words[idx >> 6] |= 1u64 << (idx & 63);
        } else {
            self.words[idx >> 6] &= !(1u64 << (idx & 63));
        }
    }

    #[inline]
    pub fn get(&self, idx: usize) -> bool {
        debug_assert!(idx < self.ncells);
        ((self.words[idx >> 6] >> (idx & 63)) & 1) != 0
    }

    pub fn weight(&self) -> usize {
        self.words.iter().map(|w| w.count_ones() as usize).sum()
    }

    pub fn is_zero(&self) -> bool {
        self.words.iter().all(|&w| w == 0)
    }

    pub fn xor_with(&self, other: &Self) -> Self {
        assert_eq!(self.ncells, other.ncells);
        let words = self
            .words
            .iter()
            .zip(&other.words)
            .map(|(&a, &b)| a ^ b)
            .collect();
        Self {
            ncells: self.ncells,
            words,
        }
    }

    pub fn inner_f2(&self, other: &Self) -> bool {
        assert_eq!(self.ncells, other.ncells);
        let mut parity = 0u32;
        for (&a, &b) in self.words.iter().zip(&other.words) {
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
                if idx < self.ncells {
                    out.push(idx);
                }
                w &= w - 1;
            }
        }
        out
    }
}

/// Sparse representation of a linear map `C_src -> C_dst` over `F_2`:
/// stores for each source basis cell its sorted list of target cell indices.
#[derive(Clone, Debug)]
pub struct SparseF2Map {
    pub nrows: usize,
    pub ncols: usize,
    pub cols: Vec<Vec<usize>>,
}

impl SparseF2Map {
    pub fn apply(&self, x: &F2Chain) -> F2Chain {
        assert_eq!(x.ncells, self.ncols);
        let mut out = F2Chain::zeros(self.nrows);
        for (w_idx, &word) in x.words.iter().enumerate() {
            let mut w = word;
            while w != 0 {
                let bit = w.trailing_zeros() as usize;
                let col = (w_idx << 6) + bit;
                if col < self.ncols {
                    for &row in &self.cols[col] {
                        out.toggle(row);
                    }
                }
                w &= w - 1;
            }
        }
        out
    }

    /// Apply transpose `M^T : C_dst -> C_src`.
    pub fn apply_transpose(&self, y: &F2Chain) -> F2Chain {
        assert_eq!(y.ncells, self.nrows);
        let mut out = F2Chain::zeros(self.ncols);
        for (col, rows) in self.cols.iter().enumerate() {
            let mut parity = false;
            for &r in rows {
                parity ^= y.get(r);
            }
            if parity {
                out.toggle(col);
            }
        }
        out
    }

    pub fn to_bit_matrix(&self) -> F2BitMatrix {
        let mut m = F2BitMatrix::zeros(self.nrows, self.ncols);
        for (col, rows) in self.cols.iter().enumerate() {
            for &r in rows {
                m.xor_entry(r, col);
            }
        }
        m
    }

    /// Exact verification that `self ∘ next = 0 (mod 2)` directly in sparse representation.
    pub fn compose_is_zero(&self, next: &SparseF2Map) -> bool {
        assert_eq!(self.ncols, next.nrows);
        let mut acc = vec![false; self.nrows];
        let mut touched = Vec::new();
        for next_col in &next.cols {
            touched.clear();
            for &mid in next_col {
                for &r in &self.cols[mid] {
                    if !acc[r] {
                        touched.push(r);
                    }
                    acc[r] = !acc[r];
                }
            }
            for &r in &touched {
                if acc[r] {
                    return false;
                }
            }
        }
        true
    }
}

/// General `d`-dimensional cubical torus chain complex `C_*(T_ℓ^d; F_2)`.
#[derive(Clone, Debug)]
pub struct CubicalTorusComplex {
    pub d: usize,
    pub l: usize,
    pub n_vertices: usize,
    /// `masks_by_dim[k]` lists all bitmasks of popcount `k` in `0..(1 << d)`.
    pub masks_by_dim: Vec<Vec<u32>>,
    /// Lookup `(mask -> index within masks_by_dim[mask.count_ones()])`.
    pub mask_to_local_idx: Vec<usize>,
    /// Mixed-radix strides `[1, ℓ, ℓ^2, ..., ℓ^{d-1}]`.
    pub strides: Vec<usize>,
}

impl CubicalTorusComplex {
    pub fn new(d: usize, l: usize) -> Self {
        assert!(d >= 1 && d <= 16, "dimension must be in 1..=16");
        assert!(l >= 1, "torus side length must be >= 1");
        let mut strides = Vec::with_capacity(d);
        let mut prod = 1usize;
        for _ in 0..d {
            strides.push(prod);
            prod = prod.checked_mul(l).expect("ℓ^d overflow");
        }
        let n_vertices = prod;
        let num_masks = 1usize << d;
        let mut masks_by_dim = vec![Vec::new(); d + 1];
        let mut mask_to_local_idx = vec![0usize; num_masks];
        for m in 0..num_masks {
            let k = (m as u32).count_ones() as usize;
            mask_to_local_idx[m] = masks_by_dim[k].len();
            masks_by_dim[k].push(m as u32);
        }
        Self {
            d,
            l,
            n_vertices,
            masks_by_dim,
            mask_to_local_idx,
            strides,
        }
    }

    pub fn num_cells(&self, k: usize) -> usize {
        if k > self.d {
            0
        } else {
            self.masks_by_dim[k].len() * self.n_vertices
        }
    }

    pub fn encode_vertex(&self, coords: &[usize]) -> usize {
        assert_eq!(coords.len(), self.d);
        let mut v = 0usize;
        for i in 0..self.d {
            debug_assert!(coords[i] < self.l);
            v += coords[i] * self.strides[i];
        }
        v
    }

    pub fn decode_vertex(&self, mut v: usize) -> Vec<usize> {
        let mut coords = vec![0usize; self.d];
        for i in 0..self.d {
            coords[i] = v % self.l;
            v /= self.l;
        }
        coords
    }

    #[inline]
    pub fn shift_plus(&self, v: usize, axis: usize) -> usize {
        let stride = self.strides[axis];
        let coord = (v / stride) % self.l;
        if coord + 1 < self.l {
            v + stride
        } else {
            v - coord * stride
        }
    }

    #[inline]
    pub fn shift_minus(&self, v: usize, axis: usize) -> usize {
        let stride = self.strides[axis];
        let coord = (v / stride) % self.l;
        if coord > 0 {
            v - stride
        } else {
            v + (self.l - 1) * stride
        }
    }

    pub fn rev_vertex(&self, v: usize) -> usize {
        let coords = self.decode_vertex(v);
        let rev: Vec<usize> = coords.into_iter().map(|c| self.l - 1 - c).collect();
        self.encode_vertex(&rev)
    }

    #[inline]
    pub fn encode_cell(&self, mask: u32, v: usize) -> usize {
        let local = self.mask_to_local_idx[mask as usize];
        local * self.n_vertices + v
    }

    #[inline]
    pub fn decode_cell(&self, k: usize, cell_idx: usize) -> (u32, usize) {
        let local = cell_idx / self.n_vertices;
        let v = cell_idx % self.n_vertices;
        (self.masks_by_dim[k][local], v)
    }

    /// Sparse boundary map `∂_k : C_k(T_ℓ^d) -> C_{k-1}(T_ℓ^d)` (`1 <= k <= d`).
    /// For `k = 0` or `k > d`, returns the zero map with appropriate dimensions.
    pub fn boundary_map(&self, k: usize) -> SparseF2Map {
        if k == 0 || k > self.d {
            return SparseF2Map {
                nrows: 0,
                ncols: self.num_cells(k),
                cols: vec![Vec::new(); self.num_cells(k)],
            };
        }
        let nrows = self.num_cells(k - 1);
        let ncols = self.num_cells(k);
        let mut cols = Vec::with_capacity(ncols);
        for &mask in &self.masks_by_dim[k] {
            let active_axes: Vec<usize> = (0..self.d).filter(|&i| ((mask >> i) & 1) != 0).collect();
            for v in 0..self.n_vertices {
                let mut faces = Vec::with_capacity(2 * k);
                for &axis in &active_axes {
                    let sub_mask = mask ^ (1u32 << axis);
                    let f_back = self.encode_cell(sub_mask, v);
                    let f_front = self.encode_cell(sub_mask, self.shift_plus(v, axis));
                    if f_back == f_front {
                        // Cancels mod 2 when ℓ = 1
                    } else {
                        faces.push(f_back);
                        faces.push(f_front);
                    }
                }
                cols.push(faces);
            }
        }
        SparseF2Map { nrows, ncols, cols }
    }

    /// Sparse coboundary map `δ_k = ∂_{k+1}^T : C_k(T_ℓ^d) -> C_{k+1}(T_ℓ^d)` (`0 <= k < d`).
    pub fn coboundary_map(&self, k: usize) -> SparseF2Map {
        if k >= self.d {
            return SparseF2Map {
                nrows: 0,
                ncols: self.num_cells(k),
                cols: vec![Vec::new(); self.num_cells(k)],
            };
        }
        let nrows = self.num_cells(k + 1);
        let ncols = self.num_cells(k);
        let mut cols = Vec::with_capacity(ncols);
        for &mask in &self.masks_by_dim[k] {
            let inactive_axes: Vec<usize> =
                (0..self.d).filter(|&i| ((mask >> i) & 1) == 0).collect();
            for v in 0..self.n_vertices {
                let mut cofaces = Vec::with_capacity(2 * (self.d - k));
                for &axis in &inactive_axes {
                    let sup_mask = mask | (1u32 << axis);
                    let c_back = self.encode_cell(sup_mask, v);
                    let c_front = self.encode_cell(sup_mask, self.shift_minus(v, axis));
                    if c_back != c_front {
                        cofaces.push(c_back);
                        cofaces.push(c_front);
                    }
                }
                cols.push(cofaces);
            }
        }
        SparseF2Map { nrows, ncols, cols }
    }

    /// Cubical Poincaré–Hodge duality `★ : C_k(T_ℓ^d) -> C_{d-k}(T_ℓ^d)` (`(m, x) ↦ (¬m, rev(x))`).
    pub fn poincare_dual(&self, k: usize, c: &F2Chain) -> F2Chain {
        assert_eq!(c.ncells, self.num_cells(k));
        let full_mask = (1u32 << self.d) - 1;
        let mut out = F2Chain::zeros(self.num_cells(self.d - k));
        for cell_idx in c.active_indices() {
            let (mask, v) = self.decode_cell(k, cell_idx);
            let dual_mask = full_mask ^ mask;
            let dual_v = self.rev_vertex(v);
            out.toggle(self.encode_cell(dual_mask, dual_v));
        }
        out
    }

    /// Exact CSS stabilizer check matrices `(H_X = ∂_k, H_Z = δ_k^T = ∂_{k+1}^T)` on `C_k(T_ℓ^d)`:
    /// - `H_X` has shape `(n_{k-1} × n_k)`, detects `X`-errors `e_X ∈ C_k` via `∂_k e_X`.
    /// - `H_Z` has shape `(n_{k+1} × n_k)`, detects `Z`-errors `e_Z ∈ C_k` via `δ_k e_Z = ∂_{k+1}^T e_Z`.
    /// Commutativity `H_X H_Z^T = 0 (mod 2)` is equivalent to `∂_k ∘ ∂_{k+1} = 0`.
    pub fn css_matrices(&self, k: usize) -> (F2BitMatrix, F2BitMatrix) {
        assert!(1 <= k && k < self.d);
        let hx = self.boundary_map(k).to_bit_matrix();
        let hz = self.boundary_map(k + 1).to_bit_matrix().transpose();
        (hx, hz)
    }

    /// Compute exact `F_2` Betti number `β_k(T_ℓ^d) = dim H_k(T_ℓ^d; F_2) = n_k - rank(∂_k) - rank(∂_{k+1})`.
    pub fn betti_number(&self, k: usize) -> usize {
        assert!(k <= self.d);
        let nk = self.num_cells(k);
        let r_down = if k == 0 {
            0
        } else {
            self.boundary_map(k).to_bit_matrix().rank_f2()
        };
        let r_up = if k == self.d {
            0
        } else {
            self.boundary_map(k + 1).to_bit_matrix().rank_f2()
        };
        nk - r_down - r_up
    }

    /// Classical 0-form Ising droplet `D_{d,ℓ,m} ∈ C_0(T_ℓ^d)`: `∀ i, x_i < m`.
    pub fn ising_droplet(&self, m: usize) -> F2Chain {
        assert!(m <= self.l);
        let mut c = F2Chain::zeros(self.num_cells(0));
        for v in 0..self.n_vertices {
            let coords = self.decode_vertex(v);
            if coords.iter().all(|&x| x < m) {
                c.set(self.encode_cell(0, v), true);
            }
        }
        c
    }

    /// Open (or closed when `m = ℓ`) `k = 1` string `γ_m ∈ C_1(T_ℓ^d)` along axis `0`.
    pub fn open_string_k1(&self, m: usize) -> F2Chain {
        assert!(m <= self.l);
        let mut c = F2Chain::zeros(self.num_cells(1));
        let mut coords = vec![0usize; self.d];
        for t in 0..m {
            coords[0] = t;
            let v = self.encode_vertex(&coords);
            c.set(self.encode_cell(1u32, v), true);
        }
        c
    }

    /// Dual sheet 1-cocycle `S_0^* ∈ C_1(T_ℓ^d)`: all axis-`0` edges at `x_0 = 0`.
    pub fn dual_sheet_k1(&self) -> F2Chain {
        let mut c = F2Chain::zeros(self.num_cells(1));
        for v in 0..self.n_vertices {
            if v % self.l == 0 {
                c.set(self.encode_cell(1u32, v), true);
            }
        }
        c
    }

    /// `m × m` open (or closed when `m = ℓ`) 2-membrane `M_m ∈ C_2(T_ℓ^d)` (`d >= 2`)
    /// in the `(0, 1)` coordinate plane at `x_2 = ... = x_{d-1} = 0`.
    pub fn open_membrane_k2(&self, m: usize) -> F2Chain {
        assert!(self.d >= 2 && m <= self.l);
        let mut c = F2Chain::zeros(self.num_cells(2));
        let mut coords = vec![0usize; self.d];
        for x0 in 0..m {
            for x1 in 0..m {
                coords[0] = x0;
                coords[1] = x1;
                let v = self.encode_vertex(&coords);
                c.set(self.encode_cell(0b11u32, v), true);
            }
        }
        c
    }

    /// Dual 2-cocycle sheet `S_{01}^* ∈ C_2(T_ℓ^d)` (`d >= 2`): all `(0, 1)`-plaquettes at `x_0 = x_1 = 0`.
    pub fn dual_sheet_k2(&self) -> F2Chain {
        assert!(self.d >= 2);
        let mut c = F2Chain::zeros(self.num_cells(2));
        for v in 0..self.n_vertices {
            let coords = self.decode_vertex(v);
            if coords[0] == 0 && coords[1] == 0 {
                c.set(self.encode_cell(0b11u32, v), true);
            }
        }
        c
    }
}

/// Deterministic XorShift64* PRNG for reproducible randomized homology & girth-4 audits.
pub struct SplitRng64(u64);

impl SplitRng64 {
    pub fn new(seed: u64) -> Self {
        Self(if seed == 0 { 0x9E37_79B9_7F4A_7C15 } else { seed })
    }

    pub fn next_u64(&mut self) -> u64 {
        let mut x = self.0;
        x ^= x >> 12;
        x ^= x << 25;
        x ^= x >> 27;
        self.0 = x;
        x.wrapping_mul(0x2545_F491_4F6C_DD1D)
    }

    pub fn gen_range(&mut self, bound: usize) -> usize {
        (self.next_u64() as usize) % bound
    }
}

/// Exact `BDL26` (`arXiv:2605.10943`, §3.4 Eq. 115) constant audit helper:
/// `λ = 54 * 10^23`, so `(λ^3)^2 = 54^6 * 10^138` and `(λ^2)^2 = 54^4 * 10^92`.
/// Returns `(mantissa_vol, exp10_vol, mantissa_area, exp10_area)` with exact `u128` mantissas.
pub fn bdl26_exact_round_factors() -> (u128, u32, u128, u32) {
    let m_vol = 54u128.pow(6);
    let e_vol = 23u32 * 6;
    let m_area = 54u128.pow(4);
    let e_area = 23u32 * 4;
    (m_vol, e_vol, m_area, e_area)
}
