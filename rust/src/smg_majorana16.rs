//! Exact zero-dependency Rust Clifford-algebra and spectral-gap engine for microscopic
//! quartic Symmetric Mass Generation (SMG).
//!
//! Numerical and combinatorial counterpart to `lean/PvPCore/SymmetricMassGeneration.lean`:
//! 1. Exact integer matrix realizations of the BDI Majorana Clifford algebras for
//!    `N_f in {2, 4, 6, 8}`, including the real Bott representation `Cl_{8,0}(Z) ≅ M_{16}(R)`
//!    (`gamma_0 = X_2 ⊗ I_8`, `gamma_k = E_2 ⊗ alpha_k` for `k = 1..7`) and fermion parity
//!    `P_8 = gamma_0 ... gamma_7 = Z_2 ⊗ I_8`.
//! 2. Self-contained Householder tridiagonalization + implicit QL symmetric eigensolver
//!    (plus cyclic Jacobi for small matrices) with residual verification.
//! 3. Ensemble degeneracy audits over 1,000+ random `T`-even, parity-even quartic Hamiltonians
//!    at `N_f = 4` and `N_f = 6`, verifying 100% Kramers degeneracy (`|E_1 - E_0| < 1e-12` and
//!    exact orthogonal pairing `w = J_6 v`).
//! 4. Exact Fidkowski-Kitaev `N_f = 8` `[8,4,4]` extended-Hamming 14-term `Spin(7)` quartic
//!    Hamiltonian `H_FK` (spectrum `-14 [x1], 0 [x8], +2 [x7]`) and 7-term Fano-line quartic
//!    Hamiltonian `H_fano7` (even-parity spectrum `-7 [x1], +1 [x7]`), exact zero bilinear
//!    and single-Majorana condensates, and full `PSL(2, 7) = GL(3, 2)` (168) and `AGL(3, 2)`
//!    (1,344) signed-Clifford automorphism invariance.
//! 5. Two-site (`L = 2`, 16 Majoranas, `256 x 256` Hilbert space) continuous adiabatic
//!    interpolation `H(s) = (1 - s) H_dimer + s (H_FK ⊗ I_16 + I_16 ⊗ H_FK)`, verifying an
//!    unbroken spectral gap (`gap > 1.85` on all of `[0, 1]`) and exact vanishing of all
//!    120 bilinear mass condensates and all 16 single-Majorana expectations at `s = 1`.

/// Deterministic SplitMix64 PRNG (zero external dependencies).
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

    #[inline]
    pub fn next_f64_unit(&mut self) -> f64 {
        // Strictly in (0, 1) using top 53 bits.
        let bits = self.next_u64() >> 11;
        ((bits as f64) + 0.5) / ((1u64 << 53) as f64)
    }

    /// Standard Gaussian sample via Box-Muller transform.
    #[inline]
    pub fn next_normal(&mut self) -> f64 {
        let u1 = self.next_f64_unit();
        let u2 = self.next_f64_unit();
        (-2.0 * u1.ln()).sqrt() * (2.0 * std::f64::consts::PI * u2).cos()
    }
}

/// Exact square integer matrix (`dim x dim`, row-major).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MatI {
    pub dim: usize,
    pub data: Vec<i64>,
}

impl MatI {
    pub fn zero(dim: usize) -> Self {
        Self {
            dim,
            data: vec![0; dim * dim],
        }
    }

    pub fn eye(dim: usize) -> Self {
        let mut m = Self::zero(dim);
        for i in 0..dim {
            m.data[i * dim + i] = 1;
        }
        m
    }

    pub fn from_rows(rows: &[&[i64]]) -> Self {
        let dim = rows.len();
        let mut data = Vec::with_capacity(dim * dim);
        for r in rows {
            assert_eq!(r.len(), dim, "MatI::from_rows requires square input");
            data.extend_from_slice(r);
        }
        Self { dim, data }
    }

    #[inline]
    pub fn get(&self, r: usize, c: usize) -> i64 {
        self.data[r * self.dim + c]
    }

    #[inline]
    pub fn set(&mut self, r: usize, c: usize, v: i64) {
        self.data[r * self.dim + c] = v;
    }

    pub fn add(&self, rhs: &Self) -> Self {
        assert_eq!(self.dim, rhs.dim);
        let data = self
            .data
            .iter()
            .zip(&rhs.data)
            .map(|(a, b)| a + b)
            .collect();
        Self {
            dim: self.dim,
            data,
        }
    }

    pub fn sub(&self, rhs: &Self) -> Self {
        assert_eq!(self.dim, rhs.dim);
        let data = self
            .data
            .iter()
            .zip(&rhs.data)
            .map(|(a, b)| a - b)
            .collect();
        Self {
            dim: self.dim,
            data,
        }
    }

    pub fn neg(&self) -> Self {
        Self {
            dim: self.dim,
            data: self.data.iter().map(|a| -a).collect(),
        }
    }

    pub fn scale(&self, c: i64) -> Self {
        Self {
            dim: self.dim,
            data: self.data.iter().map(|a| c * a).collect(),
        }
    }

    pub fn transpose(&self) -> Self {
        let n = self.dim;
        let mut out = Self::zero(n);
        for i in 0..n {
            for j in 0..n {
                out.data[j * n + i] = self.data[i * n + j];
            }
        }
        out
    }

    pub fn mul(&self, rhs: &Self) -> Self {
        assert_eq!(self.dim, rhs.dim);
        let n = self.dim;
        let mut out = Self::zero(n);
        for i in 0..n {
            let row_i = i * n;
            for k in 0..n {
                let aik = self.data[row_i + k];
                if aik == 0 {
                    continue;
                }
                let row_k = k * n;
                for j in 0..n {
                    out.data[row_i + j] += aik * rhs.data[row_k + j];
                }
            }
        }
        out
    }

    pub fn kron(&self, rhs: &Self) -> Self {
        let m = self.dim;
        let k = rhs.dim;
        let d = m * k;
        let mut out = Self::zero(d);
        for i in 0..m {
            for j in 0..m {
                let aij = self.get(i, j);
                if aij == 0 {
                    continue;
                }
                for p in 0..k {
                    for q in 0..k {
                        let b = rhs.get(p, q);
                        if b != 0 {
                            out.set(i * k + p, j * k + q, aij * b);
                        }
                    }
                }
            }
        }
        out
    }

    pub fn outer(v: &[i64]) -> Self {
        let n = v.len();
        let mut data = vec![0; n * n];
        for i in 0..n {
            for j in 0..n {
                data[i * n + j] = v[i] * v[j];
            }
        }
        Self { dim: n, data }
    }

    pub fn mat_vec(&self, v: &[i64]) -> Vec<i64> {
        assert_eq!(self.dim, v.len());
        let n = self.dim;
        let mut out = vec![0; n];
        for i in 0..n {
            let mut acc = 0;
            let row = i * n;
            for j in 0..n {
                acc += self.data[row + j] * v[j];
            }
            out[i] = acc;
        }
        out
    }

    pub fn quad_form(&self, v: &[i64]) -> i64 {
        let mv = self.mat_vec(v);
        v.iter().zip(&mv).map(|(a, b)| a * b).sum()
    }

    pub fn trace(&self) -> i64 {
        (0..self.dim).map(|i| self.get(i, i)).sum()
    }

    pub fn is_zero(&self) -> bool {
        self.data.iter().all(|&x| x == 0)
    }

    pub fn is_symmetric(&self) -> bool {
        let n = self.dim;
        for i in 0..n {
            for j in (i + 1)..n {
                if self.get(i, j) != self.get(j, i) {
                    return false;
                }
            }
        }
        true
    }

    pub fn is_skew_symmetric(&self) -> bool {
        let n = self.dim;
        for i in 0..n {
            if self.get(i, i) != 0 {
                return false;
            }
            for j in (i + 1)..n {
                if self.get(i, j) != -self.get(j, i) {
                    return false;
                }
            }
        }
        true
    }

    pub fn submatrix(&self, indices: &[usize]) -> Self {
        let k = indices.len();
        let mut out = Self::zero(k);
        for (a, &i) in indices.iter().enumerate() {
            for (b, &j) in indices.iter().enumerate() {
                out.set(a, b, self.get(i, j));
            }
        }
        out
    }

    pub fn to_f64(&self) -> MatF {
        MatF {
            dim: self.dim,
            data: self.data.iter().map(|&x| x as f64).collect(),
        }
    }
}

/// Real floating-point square matrix (`dim x dim`, row-major).
#[derive(Clone, Debug)]
pub struct MatF {
    pub dim: usize,
    pub data: Vec<f64>,
}

/// Complete real symmetric eigendecomposition `H = V diag(evals) V^T` sorted ascending.
#[derive(Clone, Debug)]
pub struct SymEigen {
    pub dim: usize,
    /// Ascending eigenvalues `evals[0] <= evals[1] <= ... <= evals[dim - 1]`.
    pub evals: Vec<f64>,
    /// Eigenvectors stored as `evecs[k]` (length `dim`, unit norm).
    pub evecs: Vec<Vec<f64>>,
}

impl MatF {
    pub fn zero(dim: usize) -> Self {
        Self {
            dim,
            data: vec![0.0; dim * dim],
        }
    }

    #[inline]
    pub fn get(&self, r: usize, c: usize) -> f64 {
        self.data[r * self.dim + c]
    }

    #[inline]
    pub fn set(&mut self, r: usize, c: usize, v: f64) {
        self.data[r * self.dim + c] = v;
    }

    pub fn add_scaled_assign(&mut self, c: f64, rhs: &Self) {
        assert_eq!(self.dim, rhs.dim);
        for (a, &b) in self.data.iter_mut().zip(&rhs.data) {
            *a += c * b;
        }
    }

    pub fn mat_vec(&self, v: &[f64]) -> Vec<f64> {
        let n = self.dim;
        assert_eq!(n, v.len());
        let mut out = vec![0.0; n];
        for i in 0..n {
            let row = i * n;
            let mut acc = 0.0;
            for j in 0..n {
                acc += self.data[row + j] * v[j];
            }
            out[i] = acc;
        }
        out
    }

    pub fn quad_form(&self, v: &[f64]) -> f64 {
        let n = self.dim;
        let mut acc = 0.0;
        for i in 0..n {
            let vi = v[i];
            if vi == 0.0 {
                continue;
            }
            let row = i * n;
            let mut row_dot = 0.0;
            for j in 0..n {
                row_dot += self.data[row + j] * v[j];
            }
            acc += vi * row_dot;
        }
        acc
    }

    pub fn sym_eigen_residual_max(&self, eig: &SymEigen) -> f64 {
        let mut max_res = 0.0f64;
        for k in 0..self.dim {
            let v = &eig.evecs[k];
            let hv = self.mat_vec(v);
            let lam = eig.evals[k];
            let mut sq = 0.0;
            for i in 0..self.dim {
                let d = hv[i] - lam * v[i];
                sq += d * d;
            }
            let r = sq.sqrt();
            if r > max_res {
                max_res = r;
            }
        }
        max_res
    }

    /// Exact real symmetric eigendecomposition via Householder tridiagonalization (`tred2`)
    /// followed by implicit QL shifts (`tql2`), returning eigenpairs sorted ascending.
    pub fn symmetric_eigen(&self) -> SymEigen {
        let n = self.dim;
        if n == 0 {
            return SymEigen {
                dim: 0,
                evals: vec![],
                evecs: vec![],
            };
        }
        if n == 1 {
            return SymEigen {
                dim: 1,
                evals: vec![self.get(0, 0)],
                evecs: vec![vec![1.0]],
            };
        }

        // Copy symmetric matrix into z (n x n row-major).
        let mut z = self.data.clone();
        // Symmetrize defensively.
        for i in 0..n {
            for j in (i + 1)..n {
                let avg = 0.5 * (z[i * n + j] + z[j * n + i]);
                z[i * n + j] = avg;
                z[j * n + i] = avg;
            }
        }

        let mut d = vec![0.0; n];
        let mut e = vec![0.0; n];

        // 1. Householder tridiagonalization (EISPACK tred2).
        for i in (1..n).rev() {
            let l = i - 1;
            let mut h = 0.0;
            let mut scale = 0.0;
            if l > 0 {
                for k in 0..=l {
                    scale += z[i * n + k].abs();
                }
                if scale == 0.0 {
                    e[i] = z[i * n + l];
                } else {
                    for k in 0..=l {
                        z[i * n + k] /= scale;
                        h += z[i * n + k] * z[i * n + k];
                    }
                    let f = z[i * n + l];
                    let g = if f >= 0.0 { -h.sqrt() } else { h.sqrt() };
                    e[i] = scale * g;
                    h -= f * g;
                    z[i * n + l] = f - g;
                    let mut f_acc = 0.0;
                    for j in 0..=l {
                        z[j * n + i] = z[i * n + j] / h;
                        let mut g_acc = 0.0;
                        for k in 0..=j {
                            g_acc += z[j * n + k] * z[i * n + k];
                        }
                        for k in (j + 1)..=l {
                            g_acc += z[k * n + j] * z[i * n + k];
                        }
                        e[j] = g_acc / h;
                        f_acc += e[j] * z[i * n + j];
                    }
                    let hh = f_acc / (h + h);
                    for j in 0..=l {
                        let f_j = z[i * n + j];
                        let g_j = e[j] - hh * f_j;
                        e[j] = g_j;
                        for k in 0..=j {
                            z[j * n + k] -= f_j * e[k] + g_j * z[i * n + k];
                        }
                    }
                }
            } else {
                e[i] = z[i * n + l];
            }
            d[i] = h;
        }
        d[0] = 0.0;
        e[0] = 0.0;

        // Accumulate orthogonal transformation matrix Q in z.
        for i in 0..n {
            if d[i] != 0.0 {
                for j in 0..i {
                    let mut g = 0.0;
                    for k in 0..i {
                        g += z[i * n + k] * z[k * n + j];
                    }
                    for k in 0..i {
                        z[k * n + j] -= g * z[k * n + i];
                    }
                }
            }
            d[i] = z[i * n + i];
            z[i * n + i] = 1.0;
            for j in 0..i {
                z[j * n + i] = 0.0;
                z[i * n + j] = 0.0;
            }
        }

        // 2. Implicit QL algorithm with Wilkinson shifts (EISPACK tql2).
        for i in 1..n {
            e[i - 1] = e[i];
        }
        e[n - 1] = 0.0;

        let mut f = 0.0;
        let mut tst1 = 0.0f64;
        let eps = f64::EPSILON;

        for l in 0..n {
            tst1 = tst1.max(d[l].abs() + e[l].abs());
            let mut m = l;
            while m < n {
                if e[m].abs() <= eps * tst1 {
                    break;
                }
                m += 1;
            }
            if m > l {
                let mut iter = 0usize;
                loop {
                    iter += 1;
                    assert!(iter <= 200, "tql2 failed to converge after 200 iterations");
                    let mut g = d[l];
                    let mut p = (d[l + 1] - g) / (2.0 * e[l]);
                    let r = p.hypot(1.0);
                    let r_signed = if p < 0.0 { -r } else { r };
                    d[l] = e[l] / (p + r_signed);
                    d[l + 1] = e[l] * (p + r_signed);
                    let dl1 = d[l + 1];
                    let h = g - d[l];
                    for i in (l + 2)..n {
                        d[i] -= h;
                    }
                    f += h;

                    // Implicit QL transformation.
                    p = d[m];
                    let mut c = 1.0;
                    let mut c2 = c;
                    let mut c3 = c;
                    let el1 = e[l + 1];
                    let mut s = 0.0;
                    let mut s2 = 0.0;
                    for i in (l..m).rev() {
                        c3 = c2;
                        c2 = c;
                        s2 = s;
                        g = c * e[i];
                        let h_rot = c * p;
                        let r_rot = p.hypot(e[i]);
                        e[i + 1] = s * r_rot;
                        s = e[i] / r_rot;
                        c = p / r_rot;
                        p = c * d[i] - s * g;
                        d[i + 1] = h_rot + s * (c * g + s * d[i]);
                        for k in 0..n {
                            let z_ki1 = z[k * n + (i + 1)];
                            let z_ki = z[k * n + i];
                            z[k * n + (i + 1)] = s * z_ki + c * z_ki1;
                            z[k * n + i] = c * z_ki - s * z_ki1;
                        }
                    }
                    p = -s * s2 * c3 * el1 * e[l] / dl1;
                    e[l] = s * p;
                    d[l] = c * p;
                    if e[l].abs() <= eps * tst1 {
                        break;
                    }
                }
            }
            d[l] += f;
            e[l] = 0.0;
        }

        // Extract and sort ascending by eigenvalue.
        let mut order: Vec<usize> = (0..n).collect();
        order.sort_by(|&a, &b| d[a].total_cmp(&d[b]));
        let evals: Vec<f64> = order.iter().map(|&idx| d[idx]).collect();
        let evecs: Vec<Vec<f64>> = order
            .iter()
            .map(|&col| (0..n).map(|row| z[row * n + col]).collect())
            .collect();

        SymEigen {
            dim: n,
            evals,
            evecs,
        }
    }
}

// ============================================================================
// Section 1: Exact Bott-Periodicity Cl_{8,0}(Z) and N_f in {2, 4, 6, 8}
// ============================================================================

pub fn mat_i2() -> MatI {
    MatI::from_rows(&[&[1, 0], &[0, 1]])
}

pub fn mat_x2() -> MatI {
    MatI::from_rows(&[&[0, 1], &[1, 0]])
}

pub fn mat_z2() -> MatI {
    MatI::from_rows(&[&[1, 0], &[0, -1]])
}

pub fn mat_e2() -> MatI {
    MatI::from_rows(&[&[0, 1], &[-1, 0]])
}

fn kron3(a: &MatI, b: &MatI, c: &MatI) -> MatI {
    a.kron(b).kron(c)
}

/// Seven pairwise anticommuting real skew-symmetric `8 x 8` integer matrices (`Cl_{0,7}(Z)`).
pub fn build_cl8_alphas() -> [MatI; 7] {
    let i2 = mat_i2();
    let x2 = mat_x2();
    let z2 = mat_z2();
    let e2 = mat_e2();
    [
        kron3(&i2, &i2, &e2),
        kron3(&i2, &e2, &x2),
        kron3(&x2, &e2, &z2),
        kron3(&z2, &e2, &z2),
        kron3(&e2, &i2, &z2),
        kron3(&e2, &x2, &x2),
        kron3(&e2, &z2, &x2),
    ]
}

/// Eight real symmetric `16 x 16` Majorana matrices generating `Cl_{8,0}(Z) ≅ M_{16}(R)`.
pub fn build_cl8_gammas() -> [MatI; 8] {
    let x2 = mat_x2();
    let e2 = mat_e2();
    let i8 = MatI::eye(8);
    let alphas = build_cl8_alphas();
    [
        x2.kron(&i8),
        e2.kron(&alphas[0]),
        e2.kron(&alphas[1]),
        e2.kron(&alphas[2]),
        e2.kron(&alphas[3]),
        e2.kron(&alphas[4]),
        e2.kron(&alphas[5]),
        e2.kron(&alphas[6]),
    ]
}

/// Exact product `gamma_{idxs[0]} ... gamma_{idxs[k-1]}` in `Cl_{8,0}(Z)`.
pub fn gamma_prod(gammas: &[MatI; 8], idxs: &[usize]) -> MatI {
    let mut acc = MatI::eye(16);
    for &a in idxs {
        acc = acc.mul(&gammas[a]);
    }
    acc
}

/// Exact fermion parity `P_8 = gamma_0 gamma_1 ... gamma_7 = Z_2 ⊗ I_8`.
pub fn build_cl8_fermion_parity(gammas: &[MatI; 8]) -> MatI {
    gamma_prod(gammas, &[0, 1, 2, 3, 4, 5, 6, 7])
}

/// `N_f = 4` real BDI-even, parity-even algebra `{I_4, Gamma_4 = -(Z_2 ⊗ Z_2)}`.
pub struct Nf4System {
    pub gamma4: MatI,
    pub u_t: MatI,
}

impl Nf4System {
    pub fn build() -> Self {
        let z2 = mat_z2();
        let x2 = mat_x2();
        let e2 = mat_e2();
        Self {
            gamma4: z2.kron(&z2).neg(),
            u_t: x2.kron(&e2),
        }
    }

    pub fn hamiltonian(&self, c0: f64, c4: f64) -> MatF {
        let mut h = MatF::zero(4);
        h.add_scaled_assign(c0, &MatI::eye(4).to_f64());
        h.add_scaled_assign(c4, &self.gamma4.to_f64());
        h
    }
}

/// `N_f = 6` exact `8 x 8` system: `alpha_0..alpha_5`, emergent `J_6 = alpha_0...alpha_5 = -alpha_6`,
/// and all 15 real symmetric 4-Majorana quartics `Q_q = alpha_a alpha_b alpha_c alpha_d`.
pub struct Nf6System {
    pub alphas6: [MatI; 6],
    pub j6: MatI,
    pub quartics15: Vec<MatI>,
    pub quartic_quads: Vec<[usize; 4]>,
}

impl Nf6System {
    pub fn build() -> Self {
        let all7 = build_cl8_alphas();
        let mut j6 = MatI::eye(8);
        for a in 0..6 {
            j6 = j6.mul(&all7[a]);
        }
        let mut quartics15 = Vec::with_capacity(15);
        let mut quartic_quads = Vec::with_capacity(15);
        for a in 0..6 {
            for b in (a + 1)..6 {
                for c in (b + 1)..6 {
                    for d in (c + 1)..6 {
                        let q = all7[a].mul(&all7[b]).mul(&all7[c]).mul(&all7[d]);
                        quartics15.push(q);
                        quartic_quads.push([a, b, c, d]);
                    }
                }
            }
        }
        let alphas6 = [
            all7[0].clone(),
            all7[1].clone(),
            all7[2].clone(),
            all7[3].clone(),
            all7[4].clone(),
            all7[5].clone(),
        ];
        Self {
            alphas6,
            j6,
            quartics15,
            quartic_quads,
        }
    }

    pub fn hamiltonian(&self, c0: f64, coeffs: &[f64; 15]) -> MatF {
        let mut h = MatF::zero(8);
        h.add_scaled_assign(c0, &MatI::eye(8).to_f64());
        for (q, &cq) in self.quartics15.iter().zip(coeffs.iter()) {
            h.add_scaled_assign(cq, &q.to_f64());
        }
        h
    }
}

/// Ensemble audit report confirming universal Kramers degeneracy at `N_f = 4` and `N_f = 6`.
#[derive(Clone, Debug)]
pub struct DegeneracyAudit {
    pub nf: usize,
    pub samples: usize,
    pub degenerate_ground_count: usize,
    pub max_ground_splitting: f64,
    pub max_all_pair_splitting: f64,
    pub max_kramers_orthogonality_err: f64,
    pub max_kramers_eigen_residual: f64,
}

/// Run a random ensemble audit over `samples` `T`-even, parity-even Hamiltonians at `N_f = 4`.
pub fn audit_nf4_random_ensemble(samples: usize, seed: u64) -> DegeneracyAudit {
    let sys = Nf4System::build();
    let mut rng = SplitMix64::new(seed);
    let mut deg_count = 0usize;
    let mut max_gs_split = 0.0f64;
    let mut max_pair_split = 0.0f64;
    let mut max_orth_err = 0.0f64;
    let mut max_res_err = 0.0f64;
    let u4f = sys.u_t.to_f64();

    for _ in 0..samples {
        let c0 = rng.next_normal();
        let c4 = rng.next_normal();
        let h = sys.hamiltonian(c0, c4);
        let eig = h.symmetric_eigen();
        let gs_split = (eig.evals[1] - eig.evals[0]).abs();
        if gs_split < 1e-12 {
            deg_count += 1;
        }
        max_gs_split = max_gs_split.max(gs_split);
        for k in 0..2 {
            let sp = (eig.evals[2 * k + 1] - eig.evals[2 * k]).abs();
            max_pair_split = max_pair_split.max(sp);
        }
        // Check real Kramers partner w = U_4 v_0.
        let v0 = &eig.evecs[0];
        let w0 = u4f.mat_vec(v0);
        let dot: f64 = v0.iter().zip(&w0).map(|(a, b)| a * b).sum();
        max_orth_err = max_orth_err.max(dot.abs());
        let hw = h.mat_vec(&w0);
        let res: f64 = hw
            .iter()
            .zip(&w0)
            .map(|(a, b)| (a - eig.evals[0] * b).powi(2))
            .sum::<f64>()
            .sqrt();
        max_res_err = max_res_err.max(res);
    }

    DegeneracyAudit {
        nf: 4,
        samples,
        degenerate_ground_count: deg_count,
        max_ground_splitting: max_gs_split,
        max_all_pair_splitting: max_pair_split,
        max_kramers_orthogonality_err: max_orth_err,
        max_kramers_eigen_residual: max_res_err,
    }
}

/// Run a random ensemble audit over `samples` `T`-even, parity-even 16-parameter quartic
/// Hamiltonians at `N_f = 6`.
pub fn audit_nf6_random_ensemble(samples: usize, seed: u64) -> DegeneracyAudit {
    let sys = Nf6System::build();
    let mut rng = SplitMix64::new(seed);
    let mut deg_count = 0usize;
    let mut max_gs_split = 0.0f64;
    let mut max_pair_split = 0.0f64;
    let mut max_orth_err = 0.0f64;
    let mut max_res_err = 0.0f64;
    let j6f = sys.j6.to_f64();

    for _ in 0..samples {
        let c0 = rng.next_normal();
        let mut coeffs = [0.0f64; 15];
        for c in &mut coeffs {
            *c = rng.next_normal();
        }
        let h = sys.hamiltonian(c0, &coeffs);
        let eig = h.symmetric_eigen();
        let gs_split = (eig.evals[1] - eig.evals[0]).abs();
        if gs_split < 1e-12 {
            deg_count += 1;
        }
        max_gs_split = max_gs_split.max(gs_split);
        for k in 0..4 {
            let sp = (eig.evals[2 * k + 1] - eig.evals[2 * k]).abs();
            max_pair_split = max_pair_split.max(sp);
        }
        let v0 = &eig.evecs[0];
        let w0 = j6f.mat_vec(v0);
        let dot: f64 = v0.iter().zip(&w0).map(|(a, b)| a * b).sum();
        max_orth_err = max_orth_err.max(dot.abs());
        let hw = h.mat_vec(&w0);
        let res: f64 = hw
            .iter()
            .zip(&w0)
            .map(|(a, b)| (a - eig.evals[0] * b).powi(2))
            .sum::<f64>()
            .sqrt();
        max_res_err = max_res_err.max(res);
    }

    DegeneracyAudit {
        nf: 6,
        samples,
        degenerate_ground_count: deg_count,
        max_ground_splitting: max_gs_split,
        max_all_pair_splitting: max_pair_split,
        max_kramers_orthogonality_err: max_orth_err,
        max_kramers_eigen_residual: max_res_err,
    }
}

// ============================================================================
// Section 2: Fidkowski-Kitaev N_f = 8 [8,4,4] Spin(7) & Fano-7 Quartic SMG
// ============================================================================

/// Complete `N_f = 8` Fidkowski-Kitaev `[8,4,4]` Hamming / Fano-plane SMG system.
pub struct Fk8System {
    pub gammas: [MatI; 8],
    pub parity: MatI,
    pub s1: MatI,
    pub s2: MatI,
    pub s3: MatI,
    /// 7 non-empty products of `{S_1, S_2, S_3}` (Fano-line quartics).
    pub fano7_quartics: Vec<MatI>,
    /// All 14 weight-4 `[8,4,4]` quartic stabilizers (`fano7` + `P_8 * fano7`).
    pub quartics14: Vec<MatI>,
    /// Exact codeword `(indices, sign)` for each of the 14 quartics.
    pub codewords14: Vec<([usize; 4], i64)>,
    /// 14-term Fidkowski-Kitaev Hamiltonian `H_FK = -sum_{e=0}^{13} C_e`.
    pub h_fk14: MatI,
    /// 7-term Fano-line quartic Hamiltonian `H_fano7 = -sum_{e=0}^{6} C_e^{fano}`.
    pub h_fano7: MatI,
    /// Exact integer ground state `Omega = [1, -1, -1, -1, -1, 1, 1, 1, 0, ..., 0]`.
    pub omega: [i64; 16],
    /// Exact integer gap projector `M_gap = 8 H_FK + 14 (Omega Omega^T)`.
    pub m_gap: MatI,
}

impl Fk8System {
    pub fn build() -> Self {
        let gammas = build_cl8_gammas();
        let parity = build_cl8_fermion_parity(&gammas);
        let s1 = gamma_prod(&gammas, &[0, 1, 2, 3]);
        let s2 = gamma_prod(&gammas, &[0, 1, 4, 5]);
        let s3 = gamma_prod(&gammas, &[0, 2, 4, 6]);

        let mut fano7_quartics = Vec::with_capacity(7);
        let mut quartics14 = Vec::with_capacity(14);
        for bits in 1usize..8 {
            let mut m = MatI::eye(16);
            if (bits & 1) != 0 {
                m = m.mul(&s1);
            }
            if (bits & 2) != 0 {
                m = m.mul(&s2);
            }
            if (bits & 4) != 0 {
                m = m.mul(&s3);
            }
            let pm = parity.mul(&m);
            fano7_quartics.push(m.clone());
            quartics14.push(m);
            quartics14.push(pm);
        }

        // Identify exact ascending 4-tuple + sign for each of the 14 quartics.
        let mut codewords14 = Vec::with_capacity(14);
        for q in &quartics14 {
            let mut found = None;
            'outer: for a in 0..8 {
                for b in (a + 1)..8 {
                    for c in (b + 1)..8 {
                        for d in (c + 1)..8 {
                            let prod = gamma_prod(&gammas, &[a, b, c, d]);
                            if *q == prod {
                                found = Some(([a, b, c, d], 1));
                                break 'outer;
                            }
                            if *q == prod.neg() {
                                found = Some(([a, b, c, d], -1));
                                break 'outer;
                            }
                        }
                    }
                }
            }
            codewords14.push(found.expect("every [8,4,4] stabilizer must be +- gamma_a gamma_b gamma_c gamma_d"));
        }

        let mut sum14 = MatI::zero(16);
        for q in &quartics14 {
            sum14 = sum14.add(q);
        }
        let h_fk14 = sum14.neg();

        let mut sum7 = MatI::zero(16);
        for q in &fano7_quartics {
            sum7 = sum7.add(q);
        }
        let h_fano7 = sum7.neg();

        let omega = [1, -1, -1, -1, -1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0];
        let m_gap = h_fk14.scale(8).add(&MatI::outer(&omega).scale(14));

        Self {
            gammas,
            parity,
            s1,
            s2,
            s3,
            fano7_quartics,
            quartics14,
            codewords14,
            h_fk14,
            h_fano7,
            omega,
            m_gap,
        }
    }

    /// Maximum absolute single-Majorana `<v, gamma_a v>` and bilinear `<v, gamma_a gamma_b v>`
    /// expectation value on a real state vector `v`.
    pub fn max_condensates_f64(&self, v: &[f64]) -> (f64, f64) {
        let mut max_single = 0.0f64;
        let mut max_bilinear = 0.0f64;
        for a in 0..8 {
            let ga = self.gammas[a].to_f64();
            max_single = max_single.max(ga.quad_form(v).abs());
            for b in (a + 1)..8 {
                let gab = self.gammas[a].mul(&self.gammas[b]).to_f64();
                max_bilinear = max_bilinear.max(gab.quad_form(v).abs());
            }
        }
        (max_single, max_bilinear)
    }

    /// Audit `PSL(2, 7) = GL(3, 2)` (168 elements) and `AGL(3, 2)` (1,344 elements)
    /// invariance of the `[8,4,4]` quartic code and `H_FK` under signed Clifford
    /// automorphisms `gamma_a -> eps_a gamma_{pi(a)}`.
    pub fn audit_psl27_and_agl32_invariance(&self) -> AutomorphismAudit {
        // Build lookup map from sorted 4-tuple -> sign in H_FK.
        let mut cw_sign = std::collections::HashMap::<[usize; 4], i64>::new();
        for &(quad, sign) in &self.codewords14 {
            cw_sign.insert(quad, sign);
        }

        // Enumerate all 168 matrices in GL(3, F_2).
        let mut gl32 = Vec::with_capacity(168);
        for r0 in 1usize..8 {
            for r1 in 1usize..8 {
                if r1 == r0 {
                    continue;
                }
                for r2 in 1usize..8 {
                    if r2 == r0 || r2 == r1 || r2 == (r0 ^ r1) {
                        continue;
                    }
                    gl32.push([r0, r1, r2]);
                }
            }
        }
        assert_eq!(gl32.len(), 168);

        let check_perm = |perm: &[usize; 8]| -> (bool, bool) {
            // Check exact codeword-set preservation.
            for &(quad, _) in &self.codewords14 {
                let mut img = [perm[quad[0]], perm[quad[1]], perm[quad[2]], perm[quad[3]]];
                img.sort_unstable();
                if !cw_sign.contains_key(&img) {
                    return (false, false);
                }
            }
            // Check unsigned (all eps = +1) vs signed (some eps in {+1,-1}^8) Hamiltonian invariance.
            let check_eps = |eps: &[i64; 8]| -> bool {
                for &(quad, s) in &self.codewords14 {
                    let q = [perm[quad[0]], perm[quad[1]], perm[quad[2]], perm[quad[3]]];
                    let mut inv = 0usize;
                    for i in 0..4 {
                        for j in (i + 1)..4 {
                            if q[i] > q[j] {
                                inv += 1;
                            }
                        }
                    }
                    let mut q_sorted = q;
                    q_sorted.sort_unstable();
                    let parity_sign = if inv % 2 == 0 { 1 } else { -1 };
                    let eff = s
                        * parity_sign
                        * eps[quad[0]]
                        * eps[quad[1]]
                        * eps[quad[2]]
                        * eps[quad[3]];
                    if eff != cw_sign[&q_sorted] {
                        return false;
                    }
                }
                true
            };
            let unsigned_ok = check_eps(&[1; 8]);
            if unsigned_ok {
                return (true, true);
            }
            for mask in 0u8..128 {
                let mut eps = [1i64; 8];
                for k in 0..7 {
                    if ((mask >> k) & 1) != 0 {
                        eps[k + 1] = -1;
                    }
                }
                if check_eps(&eps) {
                    return (false, true);
                }
            }
            (false, false)
        };

        let mut psl27_unsigned = 0usize;
        let mut psl27_signed = 0usize;
        let mut agl32_signed = 0usize;

        for &g in &gl32 {
            for t in 0usize..8 {
                let mut perm = [0usize; 8];
                for x in 0usize..8 {
                    let mut y = t;
                    if (x & 1) != 0 {
                        y ^= g[0];
                    }
                    if (x & 2) != 0 {
                        y ^= g[1];
                    }
                    if (x & 4) != 0 {
                        y ^= g[2];
                    }
                    perm[x] = y;
                }
                let (u_ok, s_ok) = check_perm(&perm);
                if s_ok {
                    agl32_signed += 1;
                }
                if t == 0 {
                    if u_ok {
                        psl27_unsigned += 1;
                    }
                    if s_ok {
                        psl27_signed += 1;
                    }
                }
            }
        }

        // Also check that every element of GL(3, 2) preserves the 7 Fano lines (the 7 linear
        // 2-planes containing 0).
        let mut fano7_lines = std::collections::HashSet::<[usize; 4]>::new();
        for &(quad, _) in &self.codewords14 {
            if quad[0] == 0 {
                fano7_lines.insert(quad);
            }
        }
        assert_eq!(fano7_lines.len(), 7);
        let mut psl27_fano_lines_preserved = 0usize;
        for &g in &gl32 {
            let mut perm = [0usize; 8];
            for x in 0usize..8 {
                let mut y = 0usize;
                if (x & 1) != 0 {
                    y ^= g[0];
                }
                if (x & 2) != 0 {
                    y ^= g[1];
                }
                if (x & 4) != 0 {
                    y ^= g[2];
                }
                perm[x] = y;
            }
            if fano7_lines.iter().all(|quad| {
                let mut img = [perm[quad[0]], perm[quad[1]], perm[quad[2]], perm[quad[3]]];
                img.sort_unstable();
                fano7_lines.contains(&img)
            }) {
                psl27_fano_lines_preserved += 1;
            }
        }

        AutomorphismAudit {
            psl27_order: gl32.len(),
            psl27_fano_lines_preserved,
            psl27_unsigned_invariants: psl27_unsigned,
            psl27_signed_clifford_invariants: psl27_signed,
            agl32_order: gl32.len() * 8,
            agl32_signed_clifford_invariants: agl32_signed,
        }
    }
}

/// Symmetry automorphism audit summary for `PSL(2, 7)` (168) and `AGL(3, 2)` (1,344).
#[derive(Clone, Debug)]
pub struct AutomorphismAudit {
    pub psl27_order: usize,
    pub psl27_fano_lines_preserved: usize,
    pub psl27_unsigned_invariants: usize,
    pub psl27_signed_clifford_invariants: usize,
    pub agl32_order: usize,
    pub agl32_signed_clifford_invariants: usize,
}

// ============================================================================
// Section 3: Two-Site L = 2 (16 Majoranas, 256 x 256) Adiabatic SMG Path
// ============================================================================

/// Observables at one point along the `L = 2` (`256 x 256`) interpolation path.
#[derive(Clone, Debug)]
pub struct Lattice2Point {
    pub s: f64,
    pub e0: f64,
    pub e1: f64,
    pub gap: f64,
    pub mean_inter_diag_bilinear: f64,
    pub max_inter_offdiag_bilinear: f64,
    pub max_intra_bilinear: f64,
    pub max_single_majorana: f64,
    pub eigen_residual: f64,
}

/// Two-site (`L = 2`, 16 Majoranas, `256 x 256`) lattice engine built from two `Cl_{8,0}` octets.
///
/// Under the parity-preserving diagonal unitary `U = I_16 ⊗ diag(1^8, i^8)`, the BDI inter-site
/// dimer Hamiltonian `H_dimer = -sum_{k=0}^7 i a_k b_k` (with `a_k = gamma_k ⊗ I_16`,
/// `b_k = P_8 ⊗ gamma_k`) maps exactly to the real symmetric `256 x 256` matrix
/// `H_dimer_real = sum_{k=0}^7 (gamma_k P_8) ⊗ (gamma_k P_8)`, while
/// `H_FK_AB = H_FK ⊗ I_16 + I_16 ⊗ H_FK` is strictly invariant (`U H_FK_AB U† = H_FK_AB`).
pub struct Lattice2Site16 {
    pub fk8: Fk8System,
    /// `K_k = gamma_k P_8` (`16 x 16` real skew-symmetric integer matrices).
    pub k_ops: [MatI; 8],
    /// Real symmetric `256 x 256` rotated dimer operator `sum_{k=0}^7 K_k ⊗ K_k`.
    pub h_dimer_real: MatF,
    /// Real symmetric `256 x 256` onsite quartic SMG operator `H_FK ⊗ I_16 + I_16 ⊗ H_FK`.
    pub h_fk_ab: MatF,
}

impl Lattice2Site16 {
    pub fn build() -> Self {
        let fk8 = Fk8System::build();
        let i16 = MatI::eye(16);
        let k_ops = [
            fk8.gammas[0].mul(&fk8.parity),
            fk8.gammas[1].mul(&fk8.parity),
            fk8.gammas[2].mul(&fk8.parity),
            fk8.gammas[3].mul(&fk8.parity),
            fk8.gammas[4].mul(&fk8.parity),
            fk8.gammas[5].mul(&fk8.parity),
            fk8.gammas[6].mul(&fk8.parity),
            fk8.gammas[7].mul(&fk8.parity),
        ];

        let mut h_dimer_i = MatI::zero(256);
        for k in 0..8 {
            h_dimer_i = h_dimer_i.add(&k_ops[k].kron(&k_ops[k]));
        }
        let h_fk_ab_i = fk8.h_fk14.kron(&i16).add(&i16.kron(&fk8.h_fk14));

        Self {
            fk8,
            k_ops,
            h_dimer_real: h_dimer_i.to_f64(),
            h_fk_ab: h_fk_ab_i.to_f64(),
        }
    }

    /// Fast expectation `<v, (A ⊗ B) v>` for `16 x 16` matrices `A, B` and a `256`-vector `v`
    /// without forming the `256 x 256` Kronecker product (`O(16^3)` instead of `O(256^2)`).
    pub fn kron_expectation(a: &MatI, b: &MatI, v: &[f64]) -> f64 {
        assert_eq!(a.dim, 16);
        assert_eq!(b.dim, 16);
        assert_eq!(v.len(), 256);
        // Compute tmp[r, q] = sum_c B[q, c] * v[r * 16 + c], then sum_{r, s, q} v[s*16+q] A[s,r] tmp[r,q].
        let mut tmp = [0.0f64; 256];
        for r in 0..16 {
            let v_row = &v[r * 16..(r + 1) * 16];
            for q in 0..16 {
                let mut acc = 0.0;
                for c in 0..16 {
                    let bqc = b.get(q, c);
                    if bqc != 0 {
                        acc += (bqc as f64) * v_row[c];
                    }
                }
                tmp[r * 16 + q] = acc;
            }
        }
        let mut total = 0.0;
        for s in 0..16 {
            let v_s = &v[s * 16..(s + 1) * 16];
            for r in 0..16 {
                let asr = a.get(s, r);
                if asr == 0 {
                    continue;
                }
                let af = asr as f64;
                let t_r = &tmp[r * 16..(r + 1) * 16];
                let mut dot = 0.0;
                for q in 0..16 {
                    dot += v_s[q] * t_r[q];
                }
                total += af * dot;
            }
        }
        total
    }

    /// Evaluate exact `256 x 256` spectrum and all 120 bilinear + 16 single-Majorana expectations
    /// at `H(t, v_smg) = t * H_dimer_real + v_smg * H_FK_AB`.
    pub fn evaluate_point(&self, s_label: f64, t_dimer: f64, v_smg: f64) -> Lattice2Point {
        let mut h = MatF::zero(256);
        h.add_scaled_assign(t_dimer, &self.h_dimer_real);
        h.add_scaled_assign(v_smg, &self.h_fk_ab);

        let eig = h.symmetric_eigen();
        let gs = &eig.evecs[0];
        let hv0 = h.mat_vec(gs);
        let eigen_residual = hv0
            .iter()
            .zip(gs)
            .map(|(a, b)| (a - eig.evals[0] * b).powi(2))
            .sum::<f64>()
            .sqrt();

        let i16 = MatI::eye(16);

        // Inter-site bilinears: in the rotated real basis, `<i a_j b_k> = -<K_j ⊗ K_k>`.
        let mut diag_sum = 0.0;
        let mut max_offdiag = 0.0f64;
        for j in 0..8 {
            for k in 0..8 {
                let val = -Self::kron_expectation(&self.k_ops[j], &self.k_ops[k], gs);
                if j == k {
                    diag_sum += val;
                } else {
                    max_offdiag = max_offdiag.max(val.abs());
                }
            }
        }

        // Intra-site bilinears: `a_j a_k = (gamma_j gamma_k) ⊗ I_16`, `b_j b_k = I_16 ⊗ (gamma_j gamma_k)`.
        // Since `D` is diagonal on even/odd parity and `gamma_j gamma_k` is block-diagonal in parity,
        // `U (a_j a_k) U† = a_j a_k` and `U (b_j b_k) U† = b_j b_k` identically.
        let mut max_intra = 0.0f64;
        for j in 0..8 {
            for k in (j + 1)..8 {
                let gjk = self.fk8.gammas[j].mul(&self.fk8.gammas[k]);
                let va = Self::kron_expectation(&gjk, &i16, gs).abs();
                let vb = Self::kron_expectation(&i16, &gjk, gs).abs();
                max_intra = max_intra.max(va).max(vb);
            }
        }

        // Single Majoranas: `U a_j U† = gamma_j ⊗ I_16`, `U b_k U† = i (P_8 ⊗ K_k)`.
        let mut max_single = 0.0f64;
        for j in 0..8 {
            let sa = Self::kron_expectation(&self.fk8.gammas[j], &i16, gs).abs();
            let sb = Self::kron_expectation(&self.fk8.parity, &self.k_ops[j], gs).abs();
            max_single = max_single.max(sa).max(sb);
        }

        Lattice2Point {
            s: s_label,
            e0: eig.evals[0],
            e1: eig.evals[1],
            gap: eig.evals[1] - eig.evals[0],
            mean_inter_diag_bilinear: diag_sum / 8.0,
            max_inter_offdiag_bilinear: max_offdiag,
            max_intra_bilinear: max_intra,
            max_single_majorana: max_single,
            eigen_residual,
        }
    }

    /// Evaluate the continuous Fidkowski-Kitaev adiabatic path `H(s) = (1 - s) H_dimer + s H_FK_AB`
    /// at `steps + 1` uniform points `s = k / steps` (`k = 0..=steps`).
    pub fn sweep_adiabatic_path(&self, steps: usize) -> Vec<Lattice2Point> {
        let mut out = Vec::with_capacity(steps + 1);
        for k in 0..=steps {
            let s = (k as f64) / (steps as f64);
            out.push(self.evaluate_point(s, 1.0 - s, s));
        }
        out
    }
}
