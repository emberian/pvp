//! Metric/Euclidean hyperedge & Steiner-triangle cut pricing, fast bitboard 1D chain vs.
//! 2D `L × L` grid edge-isoperimetry, Gray-code Ryser `i128` matrix permanent vs. Bareiss
//! determinant (plus GF(2) collapse and Pólya's `3 × 3` sign-obstruction audit), and formal
//! multivariate polynomial multilinearization modulo `x_i^2 - x_i`.

/// Exact 2D Euclidean point for continuous wire and Steiner-triangle perimeter pricing.
#[derive(Clone, Copy, Debug, Default, PartialEq)]
pub struct Point2D {
    pub x: f64,
    pub y: f64,
}

impl Point2D {
    #[inline]
    pub const fn new(x: f64, y: f64) -> Self {
        Self { x, y }
    }

    #[inline]
    pub fn dist(self, other: Self) -> f64 {
        let dx = self.x - other.x;
        let dy = self.y - other.y;
        (dx * dx + dy * dy).sqrt()
    }
}

/// Continuous Euclidean 3-terminal triangle half-perimeter `(d(u,v) + d(v,w) + d(w,u)) / 2`.
#[inline]
pub fn tri_half_perimeter_euclid(u: Point2D, v: Point2D, w: Point2D) -> f64 {
    0.5 * (u.dist(v) + v.dist(w) + w.dist(u))
}

/// Continuous Euclidean Steiner 3-star routing cost `d(s,u) + d(s,v) + d(s,w)` from hub `s`.
#[inline]
pub fn steiner_star_cost_euclid(s: Point2D, u: Point2D, v: Point2D, w: Point2D) -> f64 {
    s.dist(u) + s.dist(v) + s.dist(w)
}

/// Exact integer metric hypergraph supporting 2-site wires and 3-site shared-fanout hyperedges,
/// mirroring `PvPCore.SiteMetric`, `wirePrice`, `triPrice3`, and `cutEdgePrice`.
#[derive(Clone, Debug)]
pub struct MetricHypergraph {
    pub n_sites: usize,
    pub dist_mat: Vec<i128>,
    pub wires: Vec<(usize, usize)>,
    pub triangles: Vec<(usize, usize, usize)>,
}

impl MetricHypergraph {
    /// Construct a metric hypergraph on the `L × L` grid (`n_sites = L^2`) under exact `L1`
    /// Manhattan site distance.
    pub fn manhattan_grid_with_plaquettes(l: usize) -> Self {
        let n_sites = l * l;
        let mut dist_mat = vec![0i128; n_sites * n_sites];
        for r1 in 0..l {
            for c1 in 0..l {
                let u = r1 * l + c1;
                for r2 in 0..l {
                    for c2 in 0..l {
                        let v = r2 * l + c2;
                        let dr = (r1 as i128 - r2 as i128).abs();
                        let dc = (c1 as i128 - c2 as i128).abs();
                        dist_mat[u * n_sites + v] = dr + dc;
                    }
                }
            }
        }
        let mut wires = Vec::new();
        for r in 0..l {
            for c in 0..l {
                if c + 1 < l {
                    wires.push((r * l + c, r * l + c + 1));
                }
                if r + 1 < l {
                    wires.push((r * l + c, (r + 1) * l + c));
                }
            }
        }
        let mut triangles = Vec::new();
        for r in 0..l.saturating_sub(1) {
            for c in 0..l.saturating_sub(1) {
                let p00 = r * l + c;
                let p01 = r * l + c + 1;
                let p10 = (r + 1) * l + c;
                let p11 = (r + 1) * l + c + 1;
                triangles.push((p00, p01, p10));
                triangles.push((p11, p01, p10));
            }
        }
        Self {
            n_sites,
            dist_mat,
            wires,
            triangles,
        }
    }

    #[inline]
    pub fn dist(&self, u: usize, v: usize) -> i128 {
        self.dist_mat[u * self.n_sites + v]
    }

    /// Doubled half-perimeter `d(u,v) + d(v,w) + d(w,u)` (`PvPCore.triPrice3`).
    #[inline]
    pub fn tri_price3(&self, u: usize, v: usize, w: usize) -> i128 {
        self.dist(u, v) + self.dist(v, w) + self.dist(w, u)
    }

    /// Verify all four `SiteMetric` axioms (`nonneg`, `refl`, `symm`, `triangle`).
    pub fn verify_metric_axioms(&self) -> bool {
        let n = self.n_sites;
        for u in 0..n {
            if self.dist(u, u) != 0 {
                return false;
            }
            for v in 0..n {
                let duv = self.dist(u, v);
                if duv < 0 || duv != self.dist(v, u) {
                    return false;
                }
                for w in 0..n {
                    if self.dist(u, w) > duv + self.dist(v, w) {
                        return false;
                    }
                }
            }
        }
        true
    }

    /// Total 2-site wire cut price for bitmask `mask` (`bit i == 1 <=> i in S`).
    pub fn cut_edge_price(&self, mask: u64) -> i128 {
        let mut sum = 0i128;
        for &(u, v) in &self.wires {
            let su = (mask >> u) & 1;
            let sv = (mask >> v) & 1;
            if su != sv {
                sum += self.dist(u, v);
            }
        }
        sum
    }

    /// Total 3-site hyperedge cut price (sum of `tri_price3` over non-monochromatic triples).
    pub fn cut_tri_price(&self, mask: u64) -> i128 {
        let mut sum = 0i128;
        for &(u, v, w) in &self.triangles {
            let su = (mask >> u) & 1;
            let sv = (mask >> v) & 1;
            let sw = (mask >> w) & 1;
            if su != sv || sv != sw {
                sum += self.tri_price3(u, v, w);
            }
        }
        sum
    }

    /// Verify `triCut_boundary_sandwich` on every registered triangle for bipartition `mask`.
    pub fn verify_tri_boundary_sandwich(&self, mask: u64) -> bool {
        for &(u, v, w) in &self.triangles {
            let su = (mask >> u) & 1;
            let sv = (mask >> v) & 1;
            let sw = (mask >> w) & 1;
            let tri_cut = if su != sv || sv != sw {
                self.tri_price3(u, v, w)
            } else {
                0
            };
            let b_uv = if su != sv { self.dist(u, v) } else { 0 };
            let b_vw = if sv != sw { self.dist(v, w) } else { 0 };
            let b_wu = if sw != su { self.dist(w, u) } else { 0 };
            let boundary = b_uv + b_vw + b_wu;
            if !(tri_cut <= 2 * boundary && boundary <= tri_cut) {
                return false;
            }
        }
        true
    }
}

/// O(1) bitboard nearest-neighbor cut count on the 1D `n`-site chain (`n <= 64`).
#[inline]
pub fn chain_1d_cut_count_bitboard(n: usize, mask: u64) -> u32 {
    if n <= 1 {
        return 0;
    }
    let valid_edges = if n - 1 == 64 {
        u64::MAX
    } else {
        (1u64 << (n - 1)) - 1
    };
    ((mask ^ (mask >> 1)) & valid_edges).count_ones()
}

/// O(1) bitboard nearest-neighbor cut count (`h_cut + v_cut`) on the 2D `l × l` grid (`l <= 8`).
#[inline]
pub fn grid_2d_cut_count_bitboard(l: usize, mask: u64) -> u32 {
    if l <= 1 {
        return 0;
    }
    let n2 = l * l;
    let full_mask = if n2 == 64 { u64::MAX } else { (1u64 << n2) - 1 };
    let m = mask & full_mask;

    // Mask of sites `(r, c)` with `c + 1 < l` (all columns except `l - 1`).
    let mut horiz_valid = 0u64;
    let row_horiz = (1u64 << (l - 1)) - 1;
    for r in 0..l {
        horiz_valid |= row_horiz << (r * l);
    }
    let h_cut = ((m ^ (m >> 1)) & horiz_valid).count_ones();

    // Mask of sites `(r, c)` with `r + 1 < l` (first `l * (l - 1)` sites).
    let vert_bits = l * (l - 1);
    let vert_valid = (1u64 << vert_bits) - 1;
    let v_cut = ((m ^ (m >> l)) & vert_valid).count_ones();

    h_cut + v_cut
}

/// Reference coordinate-loop 2D `l × l` grid cut counter `(h_cut, v_cut)` matching `PvPCore.gridHCut`
/// and `PvPCore.gridVCut`.
pub fn grid_2d_cut_parts_reference(l: usize, mask: u64) -> (u32, u32) {
    if l <= 1 {
        return (0, 0);
    }
    let mut h_cut = 0u32;
    let mut v_cut = 0u32;
    for r in 0..l {
        for c in 0..(l - 1) {
            let b0 = (mask >> (r * l + c)) & 1;
            let b1 = (mask >> (r * l + c + 1)) & 1;
            if b0 != b1 {
                h_cut += 1;
            }
        }
    }
    for c in 0..l {
        for r in 0..(l - 1) {
            let b0 = (mask >> (r * l + c)) & 1;
            let b1 = (mask >> ((r + 1) * l + c)) & 1;
            if b0 != b1 {
                v_cut += 1;
            }
        }
    }
    (h_cut, v_cut)
}

/// Summary statistics from an exhaustive `2^{L^2}` 2D grid isoperimetric audit.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct GridIsoperimetrySummary {
    pub l: usize,
    pub total_subsets: u64,
    pub all_satisfy_isoperimetry: bool,
    pub all_satisfy_row_dichotomy: bool,
    /// Minimum `cut(S)` over all non-empty proper subsets `0 < |S| < L^2`.
    pub min_proper_cut: u32,
    /// Minimum `cut(S)` over all exact balanced bisections `|S| == L^2 / 2` (or `floor(L^2 / 2)`).
    pub min_balanced_cut: u32,
    /// Tightest observed integer ratio floor `min_{0 < |S| < L^2} ((L * cut(S)) / min(|S|, L^2 - |S|))`.
    pub min_ratio_floor: u32,
}

/// Exhaustively verify `L * cut(S) >= min(|S|, L^2 - |S|)` and the row monochromatic-vs-mixed
/// dichotomy across ALL `2^{L^2}` subsets of the `L × L` grid (`L <= 4`, e.g. `65,536` cuts at `L = 4`).
pub fn exhaustive_grid_isoperimetry_scan(l: usize) -> GridIsoperimetrySummary {
    assert!((2..=4).contains(&l), "Exhaustive scan expects L in 2..=4");
    let n2 = l * l;
    let total_subsets = 1u64 << n2;
    let half_target = (n2 / 2) as u32;

    let mut horiz_valid = 0u64;
    let row_horiz = (1u64 << (l - 1)) - 1;
    let full_row_mask = (1u64 << l) - 1;
    for r in 0..l {
        horiz_valid |= row_horiz << (r * l);
    }
    let vert_valid = (1u64 << (l * (l - 1))) - 1;

    let mut all_satisfy_isoperimetry = true;
    let mut all_satisfy_row_dichotomy = true;
    let mut min_proper_cut = u32::MAX;
    let mut min_balanced_cut = u32::MAX;
    let mut min_ratio_floor = u32::MAX;

    for mask in 0..total_subsets {
        let card = mask.count_ones();
        let comp_card = (n2 as u32) - card;
        let side_min = card.min(comp_card);

        let h_cut = ((mask ^ (mask >> 1)) & horiz_valid).count_ones();
        let v_cut = ((mask ^ (mask >> l)) & vert_valid).count_ones();
        let cut = h_cut + v_cut;

        if (l as u32) * cut < side_min {
            all_satisfy_isoperimetry = false;
        }

        if side_min > 0 {
            min_proper_cut = min_proper_cut.min(cut);
            min_ratio_floor = min_ratio_floor.min(((l as u32) * cut) / side_min);

            let mut mixed_rows = 0u32;
            for r in 0..l {
                let row_bits = (mask >> (r * l)) & full_row_mask;
                if row_bits != 0 && row_bits != full_row_mask {
                    mixed_rows += 1;
                }
            }
            let dichot_ok = if mixed_rows == 0 {
                v_cut >= (l as u32) && cut >= (l as u32)
            } else {
                h_cut >= mixed_rows
            };
            if !dichot_ok {
                all_satisfy_row_dichotomy = false;
            }
        }

        if card == half_target {
            min_balanced_cut = min_balanced_cut.min(cut);
        }
    }

    GridIsoperimetrySummary {
        l,
        total_subsets,
        all_satisfy_isoperimetry,
        all_satisfy_row_dichotomy,
        min_proper_cut,
        min_balanced_cut,
        min_ratio_floor,
    }
}

/// Exact `O(2^n n)` Gray-code Ryser permanent over `i128` (`n <= 30`).
///
/// Ryser's inclusion-exclusion formula:
/// `perm(A) = (-1)^n sum_{S subseteq {0..n-1}} (-1)^{|S|} prod_{i=0}^{n-1} sum_{j in S} A_{i, j}`.
pub fn ryser_permanent_i128(n: usize, mat: &[i128]) -> i128 {
    assert_eq!(mat.len(), n * n, "Matrix length must equal n * n");
    if n == 0 {
        return 1;
    }
    assert!(n <= 30, "Ryser permanent supports n <= 30");

    let mut row_sums = vec![0i128; n];
    let total_masks = 1u64 << n;
    let mut prev_gray = 0u64;
    let mut parity_sign: i128 = if n % 2 == 0 { 1 } else { -1 };
    let mut acc = 0i128;

    for step in 1..total_masks {
        let gray = step ^ (step >> 1);
        let diff = gray ^ prev_gray;
        let col = diff.trailing_zeros() as usize;
        let added = (gray & diff) != 0;
        prev_gray = gray;
        parity_sign = -parity_sign;

        let mut prod = 1i128;
        if added {
            for r in 0..n {
                let s = row_sums[r] + mat[r * n + col];
                row_sums[r] = s;
                prod *= s;
            }
        } else {
            for r in 0..n {
                let s = row_sums[r] - mat[r * n + col];
                row_sums[r] = s;
                prod *= s;
            }
        }
        acc += parity_sign * prod;
    }

    acc
}

/// Reference Laplace row-0 recursive permanent matching `PvPCore.matPerm` (`n <= 8`).
pub fn laplace_permanent_i128(n: usize, mat: &[i128]) -> i128 {
    assert_eq!(mat.len(), n * n);
    if n == 0 {
        return 1;
    }
    if n == 1 {
        return mat[0];
    }
    let m = n - 1;
    let mut minor = vec![0i128; m * m];
    let mut sum = 0i128;
    for j in 0..n {
        let a0j = mat[j];
        if a0j == 0 {
            continue;
        }
        for r in 1..n {
            let mut dst_c = 0usize;
            for c in 0..n {
                if c != j {
                    minor[(r - 1) * m + dst_c] = mat[r * n + c];
                    dst_c += 1;
                }
            }
        }
        sum += a0j * laplace_permanent_i128(m, &minor);
    }
    sum
}

/// Exact division-free `O(n^3)` Bareiss determinant over `i128`.
pub fn bareiss_determinant_i128(n: usize, mat: &[i128]) -> i128 {
    assert_eq!(mat.len(), n * n, "Matrix length must equal n * n");
    if n == 0 {
        return 1;
    }
    let mut a = mat.to_vec();
    let mut sign = 1i128;
    let mut prev_pivot = 1i128;

    for k in 0..(n - 1) {
        if a[k * n + k] == 0 {
            let mut swap_row = None;
            for r in (k + 1)..n {
                if a[r * n + k] != 0 {
                    swap_row = Some(r);
                    break;
                }
            }
            match swap_row {
                Some(r) => {
                    for c in k..n {
                        a.swap(k * n + c, r * n + c);
                    }
                    sign = -sign;
                }
                None => return 0,
            }
        }

        let pivot = a[k * n + k];
        for i in (k + 1)..n {
            for j in (k + 1)..n {
                let num = pivot * a[i * n + j] - a[i * n + k] * a[k * n + j];
                debug_assert_eq!(num % prev_pivot, 0);
                a[i * n + j] = num / prev_pivot;
            }
            a[i * n + k] = 0;
        }
        prev_pivot = pivot;
    }

    sign * a[(n - 1) * n + (n - 1)]
}

/// Exact `GF(2)` determinant via `u64` bit-row Gaussian elimination (`n <= 64`).
pub fn gf2_determinant_u64(n: usize, rows: &[u64]) -> u8 {
    assert_eq!(rows.len(), n);
    if n == 0 {
        return 1;
    }
    let mut work = rows.to_vec();
    for col in 0..n {
        let pivot = (col..n).find(|&r| ((work[r] >> col) & 1) == 1);
        let Some(p) = pivot else {
            return 0;
        };
        work.swap(col, p);
        let prow = work[col];
        for r in (col + 1)..n {
            if ((work[r] >> col) & 1) == 1 {
                work[r] ^= prow;
            }
        }
    }
    1
}

/// Audit result for Pólya's `2 × 2` vs `3 × 3` Hadamard-signing problem.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PolyaSignAudit {
    pub valid_2x2_signings: usize,
    pub valid_3x3_signings_on_s3: usize,
    pub max_s3_perms_matched_3x3: usize,
}

/// Exhaustively test all `2^4 = 16` (`2 × 2`) and `2^9 = 512` (`3 × 3`) `{-1, +1}` sign masks:
/// - Counts how many `2 × 2` masks satisfy `det(S ⊙ B) == perm(B)` across all `16` Boolean `2 × 2` matrices
///   (`4` masks: `s00 == s11` and `s01 == -s10`);
/// - Confirms **0 out of 512** `3 × 3` masks match `perm(P) = 1` across the `6` Boolean permutation matrices of `S_3`
///   (and the best any mask can match is `5` out of `6`, matching `polya_3x3_no_hadamard_det_eq_perm`).
pub fn audit_polya_hadamard_signings() -> PolyaSignAudit {
    let mut valid_2x2_signings = 0usize;
    for smask in 0..16u32 {
        let mut ok = true;
        for bmask in 0..16u32 {
            let mut b = [0i128; 4];
            let mut sb = [0i128; 4];
            for idx in 0..4 {
                let bit = ((bmask >> idx) & 1) as i128;
                let sgn = if ((smask >> idx) & 1) == 1 { -1 } else { 1 };
                b[idx] = bit;
                sb[idx] = sgn * bit;
            }
            if bareiss_determinant_i128(2, &sb) != ryser_permanent_i128(2, &b) {
                ok = false;
                break;
            }
        }
        if ok {
            valid_2x2_signings += 1;
        }
    }

    let perms_s3: [[usize; 3]; 6] = [
        [0, 1, 2],
        [1, 2, 0],
        [2, 0, 1],
        [1, 0, 2],
        [0, 2, 1],
        [2, 1, 0],
    ];

    let mut valid_3x3_signings_on_s3 = 0usize;
    let mut max_s3_perms_matched_3x3 = 0usize;

    for smask in 0..512u32 {
        let mut matched = 0usize;
        for perm in &perms_s3 {
            let mut sb = [0i128; 9];
            for (r, &c) in perm.iter().enumerate() {
                let idx = r * 3 + c;
                let sgn = if ((smask >> idx) & 1) == 1 { -1 } else { 1 };
                sb[idx] = sgn;
            }
            if bareiss_determinant_i128(3, &sb) == 1 {
                matched += 1;
            }
        }
        max_s3_perms_matched_3x3 = max_s3_perms_matched_3x3.max(matched);
        if matched == 6 {
            valid_3x3_signings_on_s3 += 1;
        }
    }

    PolyaSignAudit {
        valid_2x2_signings,
        valid_3x3_signings_on_s3,
        max_s3_perms_matched_3x3,
    }
}

/// Dense multi-index formal polynomial table `FormalPoly n d Int`:
/// `coeffs` has length `(max_deg + 1)^n_vars`, indexed in base `rad = max_deg + 1`
/// with variable `0` as least-significant digit (`idx = sum_{i=0}^{n-1} e_i * rad^i`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FormalPolyTable {
    pub n_vars: usize,
    pub max_deg: usize,
    pub coeffs: Vec<i128>,
}

impl FormalPolyTable {
    pub fn zero(n_vars: usize, max_deg: usize) -> Self {
        let rad = max_deg + 1;
        let len = rad.pow(n_vars as u32);
        Self {
            n_vars,
            max_deg,
            coeffs: vec![0i128; len],
        }
    }

    /// Construct the idempotence-vanishing formal polynomial `prod_{i=0}^{n-1} (x_i^2 - x_i)`
    /// in `FormalPolyTable` with `max_deg = 2` (`3^n` slots, `2^n` nonzero coefficients in `{-1, +1}`).
    pub fn idemp_vanish_poly(n_vars: usize) -> Self {
        let mut poly = Self::zero(n_vars, 2);
        let len = poly.coeffs.len();
        for idx in 0..len {
            let mut tmp = idx;
            let mut coeff = 1i128;
            for _ in 0..n_vars {
                let exp = tmp % 3;
                tmp /= 3;
                match exp {
                    0 => {
                        coeff = 0;
                        break;
                    }
                    1 => coeff = -coeff,
                    2 => {}
                    _ => unreachable!(),
                }
            }
            poly.coeffs[idx] = coeff;
        }
        poly
    }

    /// Number of nonzero formal monomials (`multiIdxCount` of `coeff != 0`).
    pub fn support_count(&self) -> usize {
        self.coeffs.iter().filter(|&&c| c != 0).count()
    }

    /// Check whether every nonzero monomial has exponent `<= 1` in every variable (`IsMultilinearPoly`).
    pub fn is_multilinear(&self) -> bool {
        let rad = self.max_deg + 1;
        for (idx, &c) in self.coeffs.iter().enumerate() {
            if c == 0 {
                continue;
            }
            let mut tmp = idx;
            for _ in 0..self.n_vars {
                if (tmp % rad) > 1 {
                    return false;
                }
                tmp /= rad;
            }
        }
        true
    }

    /// Formal evaluation `sum_e coeffs[e] * prod_i x[i]^{e_i}` at arbitrary ring point `x: &[i128]`.
    pub fn eval_formal(&self, x: &[i128]) -> i128 {
        assert_eq!(x.len(), self.n_vars);
        let rad = self.max_deg + 1;
        let mut total = 0i128;
        for (idx, &c) in self.coeffs.iter().enumerate() {
            if c == 0 {
                continue;
            }
            let mut tmp = idx;
            let mut mono = 1i128;
            for &xi in x {
                let exp = (tmp % rad) as u32;
                tmp /= rad;
                mono *= xi.pow(exp);
            }
            total += c * mono;
        }
        total
    }

    /// Boolean hypercube evaluation at bitmask `b_mask` (`bit i -> {0, 1}`).
    pub fn eval_bool(&self, b_mask: usize) -> i128 {
        let mut x = vec![0i128; self.n_vars];
        for (i, slot) in x.iter_mut().enumerate() {
            *slot = ((b_mask >> i) & 1) as i128;
        }
        self.eval_formal(&x)
    }

    /// Multilinearization quotient modulo `(x_0^2 - x_0, ..., x_{n-1}^2 - x_{n-1})`,
    /// collapsing every positive exponent `e_i >= 1` to `1` (`PvPCore.multilinearize`).
    pub fn multilinearize(&self) -> Self {
        if self.max_deg == 0 {
            return self.clone();
        }
        let rad = self.max_deg + 1;
        let mut out = Self::zero(self.n_vars, self.max_deg);
        for (idx, &c) in self.coeffs.iter().enumerate() {
            if c == 0 {
                continue;
            }
            let mut tmp = idx;
            let mut collapsed_idx = 0usize;
            let mut stride = 1usize;
            for _ in 0..self.n_vars {
                let exp = tmp % rad;
                tmp /= rad;
                let c_exp = usize::from(exp != 0);
                collapsed_idx += c_exp * stride;
                stride *= rad;
            }
            out.coeffs[collapsed_idx] += c;
        }
        out
    }
}
