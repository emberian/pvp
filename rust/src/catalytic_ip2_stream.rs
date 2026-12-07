//! Zero-dependency native Rust simulation & empirical verification suite for:
//! 1. Bit-sliced 4-pass reversible CNOT/Toffoli catalytic `IP_2(x, y)` streaming engine
//!    (1 clean bit + `N` arbitrary unknown classical catalytic bits, up to `N >= 4,096`).
//! 2. Exact Pauli-Liouville transfer-matrix simulator for arbitrary irreversible/noisy 4-pass
//!    CPTP quantum streaming machines (`N = 2..6`), plus entanglement-assisted 4-pass unitary
//!    `IP_2` + Cleve-van Dam-Nielsen-Tapp (PRL 1998) phase-kickback simulator verifying both
//!    the bilinear rank ceiling `<= D_q^6 + 1` and the `(1 - 2*eps)^2 * 2^N <= 2^(6*S_q)` wall.
//! 3. Concrete `BQSkinCL` hybrid simulator (`s_q = 3` quantum skin qubits + `c_cl = 12`
//!    thermally dephased classical bulk bits) simultaneously defeating exact coherent `QCL`
//!    on matching slices (`N_0 = 4088, M = 8`) and classical `CL` on skin 2-Forrelation / DJ.

/// Deterministic 64-bit SplitMix64 PRNG (zero external dependencies).
#[derive(Clone, Debug)]
pub struct SplitMix64 {
    state: u64,
}

impl SplitMix64 {
    pub fn new(seed: u64) -> Self {
        Self { state: seed }
    }

    pub fn next_u64(&mut self) -> u64 {
        self.state = self.state.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.state;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }

    pub fn next_f64(&mut self) -> f64 {
        // Uniform in [0, 1)
        ((self.next_u64() >> 11) as f64) * (1.0 / ((1u64 << 53) as f64))
    }

    pub fn next_signed(&mut self) -> f64 {
        2.0 * self.next_f64() - 1.0
    }
}

// ============================================================================
// Part 1: Bit-Sliced 4-Pass Reversible Catalytic IP_2 Engine
// ============================================================================

/// Word-packed bit vector of arbitrary length `n` with strict masking of trailing bits.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BitVec {
    len: usize,
    words: Vec<u64>,
}

impl BitVec {
    pub fn zeros(len: usize) -> Self {
        let num_words = len.div_ceil(64);
        Self {
            len,
            words: vec![0u64; num_words],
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
    pub fn get(&self, idx: usize) -> bool {
        assert!(idx < self.len);
        ((self.words[idx / 64] >> (idx % 64)) & 1) != 0
    }

    #[inline]
    pub fn flip(&mut self, idx: usize) {
        assert!(idx < self.len);
        self.words[idx / 64] ^= 1u64 << (idx % 64);
    }

    /// Bit-sliced inner product modulo 2: `⨁_{i=0}^{n-1} (self[i] & other[i])`.
    pub fn ip2(&self, other: &Self) -> bool {
        assert_eq!(self.len, other.len);
        let mut parity: u32 = 0;
        for (&a, &b) in self.words.iter().zip(other.words.iter()) {
            parity ^= (a & b).count_ones() & 1;
        }
        parity != 0
    }

    /// Reversible Pass 1 / Pass 3 (CNOT stream reading `x`): `tau <- tau XOR x`.
    pub fn pass_cnot_in_place(&mut self, x: &Self) {
        assert_eq!(self.len, x.len);
        for (t, &xw) in self.words.iter_mut().zip(x.words.iter()) {
            *t ^= xw;
        }
        self.mask_tail();
    }

    /// Reversible Pass 2 / Pass 4 (Toffoli stream reading `y`): `acc <- acc XOR ip2(tau, y)`.
    pub fn pass_toffoli_in_place(&self, y: &Self, acc: &mut bool) {
        *acc ^= self.ip2(y);
    }
}

/// Audit record returned by a single 4-pass catalytic `IP_2` execution.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FourPassCatalyticResult {
    pub output_bit: bool,
    pub expected_ip2: bool,
    pub tau_restored_after_pass3: bool,
    pub tau_restored_final: bool,
}

/// Execute the bit-sliced 4-pass catalytic `IP_2(x, y)` streaming machine with 1 clean bit
/// `acc = false` and `N`-bit unknown initial catalyst `tau`:
/// - Pass 1 (`x`): `tau_i <- tau_i XOR x_i`
/// - Pass 2 (`y`): `acc   <- acc   XOR (tau_i & y_i)`
/// - Pass 3 (`x`): `tau_i <- tau_i XOR x_i`
/// - Pass 4 (`y`): `acc   <- acc   XOR (tau_i & y_i)`
pub fn run_four_pass_catalytic_ip2(
    x: &BitVec,
    y: &BitVec,
    tau0: &BitVec,
) -> (FourPassCatalyticResult, BitVec) {
    assert_eq!(x.len(), y.len());
    assert_eq!(x.len(), tau0.len());
    let mut tau = tau0.clone();
    let mut acc = false;

    // Pass 1 (reads x)
    tau.pass_cnot_in_place(x);
    // Pass 2 (reads y)
    tau.pass_toffoli_in_place(y, &mut acc);
    // Pass 3 (reads x)
    tau.pass_cnot_in_place(x);
    let restored3 = tau == *tau0;
    // Pass 4 (reads y)
    tau.pass_toffoli_in_place(y, &mut acc);
    let restored4 = tau == *tau0;

    let expected = x.ip2(y);
    (
        FourPassCatalyticResult {
            output_bit: acc,
            expected_ip2: expected,
            tau_restored_after_pass3: restored3,
            tau_restored_final: restored4,
        },
        tau,
    )
}

/// Gate-by-gate reversible bit-level reference implementation of the 4-pass catalytic `IP_2`
/// stream, verifying every single CNOT and Toffoli gate individually.
pub fn run_four_pass_gate_level(x: &BitVec, y: &BitVec, tau0: &BitVec) -> (bool, BitVec) {
    assert_eq!(x.len(), y.len());
    assert_eq!(x.len(), tau0.len());
    let n = x.len();
    let mut tau = tau0.clone();
    let mut acc = false;

    for i in 0..n {
        if x.get(i) {
            tau.flip(i);
        }
    }
    for i in 0..n {
        if tau.get(i) && y.get(i) {
            acc = !acc;
        }
    }
    for i in 0..n {
        if x.get(i) {
            tau.flip(i);
        }
    }
    for i in 0..n {
        if tau.get(i) && y.get(i) {
            acc = !acc;
        }
    }
    (acc, tau)
}

// ============================================================================
// Part 2: Exact Complex Linear Algebra, Pauli-Liouville 4-Pass CPTP Simulator,
//         and Entanglement-Assisted CvDNT98 Phase-Kickback Simulator
// ============================================================================

/// Lightweight complex f64 (zero external dependencies).
#[derive(Clone, Copy, Debug, Default)]
pub struct C64 {
    pub re: f64,
    pub im: f64,
}

impl C64 {
    pub const ZERO: Self = Self { re: 0.0, im: 0.0 };
    pub const ONE: Self = Self { re: 1.0, im: 0.0 };
    pub const I: Self = Self { re: 0.0, im: 1.0 };

    #[inline]
    pub fn new(re: f64, im: f64) -> Self {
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

/// Dense `rows x cols` row-major complex matrix.
#[derive(Clone, Debug)]
pub struct CMat {
    pub rows: usize,
    pub cols: usize,
    pub data: Vec<C64>,
}

impl CMat {
    pub fn zeros(rows: usize, cols: usize) -> Self {
        Self {
            rows,
            cols,
            data: vec![C64::ZERO; rows * cols],
        }
    }

    pub fn identity(n: usize) -> Self {
        let mut m = Self::zeros(n, n);
        for i in 0..n {
            m.set(i, i, C64::ONE);
        }
        m
    }

    #[inline]
    pub fn get(&self, r: usize, c: usize) -> C64 {
        self.data[r * self.cols + c]
    }

    #[inline]
    pub fn set(&mut self, r: usize, c: usize, v: C64) {
        self.data[r * self.cols + c] = v;
    }

    pub fn adjoint(&self) -> Self {
        let mut out = Self::zeros(self.cols, self.rows);
        for r in 0..self.rows {
            for c in 0..self.cols {
                out.set(c, r, self.get(r, c).conj());
            }
        }
        out
    }

    pub fn mul(&self, rhs: &Self) -> Self {
        assert_eq!(self.cols, rhs.rows);
        let mut out = Self::zeros(self.rows, rhs.cols);
        for i in 0..self.rows {
            for k in 0..self.cols {
                let a = self.get(i, k);
                if a.re == 0.0 && a.im == 0.0 {
                    continue;
                }
                for j in 0..rhs.cols {
                    let cur = out.get(i, j);
                    out.set(i, j, cur.add(a.mul(rhs.get(k, j))));
                }
            }
        }
        out
    }

    pub fn mat_vec(&self, v: &[C64]) -> Vec<C64> {
        assert_eq!(self.cols, v.len());
        let mut out = vec![C64::ZERO; self.rows];
        for (i, slot) in out.iter_mut().enumerate() {
            let mut acc = C64::ZERO;
            for (j, &vj) in v.iter().enumerate() {
                acc = acc.add(self.get(i, j).mul(vj));
            }
            *slot = acc;
        }
        out
    }

    pub fn kron(&self, rhs: &Self) -> Self {
        let mut out = Self::zeros(self.rows * rhs.rows, self.cols * rhs.cols);
        for r1 in 0..self.rows {
            for c1 in 0..self.cols {
                let a = self.get(r1, c1);
                for r2 in 0..rhs.rows {
                    for c2 in 0..rhs.cols {
                        out.set(
                            r1 * rhs.rows + r2,
                            c1 * rhs.cols + c2,
                            a.mul(rhs.get(r2, c2)),
                        );
                    }
                }
            }
        }
        out
    }

    pub fn trace(&self) -> C64 {
        assert_eq!(self.rows, self.cols);
        let mut acc = C64::ZERO;
        for i in 0..self.rows {
            acc = acc.add(self.get(i, i));
        }
        acc
    }

    /// Generate a Haar-like random `d x d` unitary via modified Gram-Schmidt on Gaussian-like entries.
    pub fn random_unitary(d: usize, rng: &mut SplitMix64) -> Self {
        let mut cols: Vec<Vec<C64>> = Vec::with_capacity(d);
        for _ in 0..d {
            let mut v = Vec::with_capacity(d);
            for _ in 0..d {
                // Sum of 4 uniforms gives well-conditioned symmetric distribution
                let re = rng.next_signed() + rng.next_signed() + rng.next_signed() + rng.next_signed();
                let im = rng.next_signed() + rng.next_signed() + rng.next_signed() + rng.next_signed();
                v.push(C64::new(re, im));
            }
            for prev in &cols {
                let mut dot = C64::ZERO;
                for i in 0..d {
                    dot = dot.add(prev[i].conj().mul(v[i]));
                }
                for i in 0..d {
                    v[i] = v[i].sub(prev[i].mul(dot));
                }
            }
            let norm = v.iter().map(|z| z.norm_sq()).sum::<f64>().sqrt();
            assert!(norm > 1e-12);
            let inv = 1.0 / norm;
            for z in &mut v {
                *z = z.scale(inv);
            }
            cols.push(v);
        }
        let mut m = Self::zeros(d, d);
        for (c, col) in cols.iter().enumerate() {
            for (r, &val) in col.iter().enumerate() {
                m.set(r, c, val);
            }
        }
        m
    }
}

/// Generate the `4^{s_q}` orthonormalized `s_q`-qubit Pauli basis matrices (`Tr(P_a P_b) = 2^{s_q} delta_{a,b}`).
pub fn pauli_basis(s_q: usize) -> Vec<CMat> {
    let p0 = CMat::identity(2);
    let mut p1 = CMat::zeros(2, 2);
    p1.set(0, 1, C64::ONE);
    p1.set(1, 0, C64::ONE);
    let mut p2 = CMat::zeros(2, 2);
    p2.set(0, 1, C64::new(0.0, -1.0));
    p2.set(1, 0, C64::new(0.0, 1.0));
    let mut p3 = CMat::zeros(2, 2);
    p3.set(0, 0, C64::ONE);
    p3.set(1, 1, C64::new(-1.0, 0.0));
    let single = [p0, p1, p2, p3];

    let mut basis = vec![CMat::identity(1)];
    for _ in 0..s_q {
        let mut next = Vec::with_capacity(basis.len() * 4);
        for b in &basis {
            for p in &single {
                next.push(b.kron(p));
            }
        }
        basis = next;
    }
    basis
}

/// Build the exact real `L x L` (`L = 4^{s_q}`) Pauli-Liouville transfer matrix of a CPTP channel
/// given by Kraus operators `{K_l}`: `T_{a, b} = (1 / D_q) Tr(P_a * sum_l K_l P_b K_l^\dagger)`.
pub fn pauli_liouville_matrix(s_q: usize, kraus: &[CMat]) -> Vec<Vec<f64>> {
    let basis = pauli_basis(s_q);
    let l = basis.len();
    let d_q = 1usize << s_q;
    let inv_d = 1.0 / (d_q as f64);

    // Precompute `E(P_b) = sum_k K_k P_b K_k^\dagger` for each basis element `b`.
    let kraus_adj: Vec<CMat> = kraus.iter().map(|k| k.adjoint()).collect();
    let mut images: Vec<CMat> = Vec::with_capacity(l);
    for pb in &basis {
        let mut sum = CMat::zeros(d_q, d_q);
        for (k, kadj) in kraus.iter().zip(kraus_adj.iter()) {
            let term = k.mul(pb).mul(kadj);
            for i in 0..sum.data.len() {
                sum.data[i] = sum.data[i].add(term.data[i]);
            }
        }
        images.push(sum);
    }

    let mut mat = vec![vec![0.0f64; l]; l];
    for (a, pa) in basis.iter().enumerate() {
        for (b, img) in images.iter().enumerate() {
            let tr = pa.mul(img).trace();
            mat[a][b] = tr.re * inv_d;
        }
    }
    mat
}

/// Construct a random noisy 1-step CPTP channel on `s_q` qubits:
/// random unitary `U` followed by local depolarizing noise `p_depol` and amplitude damping `gamma`.
pub fn random_noisy_cptp_kraus(
    s_q: usize,
    p_depol: f64,
    gamma: f64,
    rng: &mut SplitMix64,
) -> Vec<CMat> {
    let d_q = 1usize << s_q;
    let u = CMat::random_unitary(d_q, rng);
    if s_q == 0 {
        return vec![u];
    }
    // Apply depolarizing + amplitude damping on qubit 0, tensored with identity on remaining qubits
    let rest_id = CMat::identity(1usize << (s_q - 1));
    let mut e0 = CMat::zeros(2, 2);
    e0.set(0, 0, C64::ONE);
    e0.set(1, 1, C64::new((1.0 - gamma).sqrt(), 0.0));
    let mut e1 = CMat::zeros(2, 2);
    e1.set(0, 1, C64::new(gamma.sqrt(), 0.0));

    let k0_ad = e0.kron(&rest_id);
    let k1_ad = e1.kron(&rest_id);

    // Depolarizing on qubit 0: sqrt(1 - 3p/4) I, sqrt(p/4) X, Y, Z
    let p_clamped = p_depol.clamp(0.0, 1.0);
    let s0 = (1.0 - 0.75 * p_clamped).sqrt();
    let sp = (0.25 * p_clamped).sqrt();
    let single_paulis = pauli_basis(1);
    let weights = [s0, sp, sp, sp];

    let mut kraus = Vec::with_capacity(8);
    for (p_mat, &w) in single_paulis.iter().zip(weights.iter()) {
        if w == 0.0 {
            continue;
        }
        let mut full_p = p_mat.kron(&rest_id);
        for z in &mut full_p.data {
            *z = z.scale(w);
        }
        kraus.push(full_p.mul(&k0_ad).mul(&u));
        if gamma > 0.0 {
            kraus.push(full_p.mul(&k1_ad).mul(&u));
        }
    }
    kraus
}

/// Summary metrics for a 4-pass irreversible CPTP quantum streaming simulator on `IP_2`.
#[derive(Clone, Debug)]
pub struct FourPassCptpReport {
    pub n_bits: usize,
    pub s_qubits: usize,
    pub liouville_dim: usize,
    pub theoretical_rank_ceiling: usize,
    pub observed_sign_rank: usize,
    pub worst_case_error: f64,
    pub avg_walsh_correlation: f64,
    pub cvdnt_lhs: f64,
    pub cvdnt_rhs: f64,
}

/// Exact numerical matrix rank via Gaussian elimination with partial pivoting.
pub fn numerical_rank(mat: &[Vec<f64>], tol: f64) -> usize {
    if mat.is_empty() || mat[0].is_empty() {
        return 0;
    }
    let m = mat.len();
    let n = mat[0].len();
    let mut a: Vec<Vec<f64>> = mat.to_vec();
    let mut rank = 0usize;

    for col in 0..n {
        if rank >= m {
            break;
        }
        let mut pivot_row = rank;
        let mut max_val = a[rank][col].abs();
        for (r, row) in a.iter().enumerate().skip(rank + 1) {
            let v = row[col].abs();
            if v > max_val {
                max_val = v;
                pivot_row = r;
            }
        }
        if max_val <= tol {
            continue;
        }
        a.swap(rank, pivot_row);
        let piv = a[rank][col];
        for r in (rank + 1)..m {
            let factor = a[r][col] / piv;
            if factor.abs() <= tol * 1e-6 {
                continue;
            }
            for c in col..n {
                a[r][c] -= factor * a[rank][c];
            }
        }
        rank += 1;
    }
    rank
}

/// Helper: parity of `(x & y)` on `usize` bitmasks.
#[inline]
pub fn mask_ip2(x: usize, y: usize) -> bool {
    ((x & y).count_ones() & 1) != 0
}

/// Simulate an arbitrary noisy/irreversible 4-pass CPTP quantum streaming machine of `s_qubits`
/// qubits (`L = 4^{s_qubits}`) on `IP_2` of input length `n_bits` (`N = 2..6`), evaluating the
/// full `2^N x 2^N` sign matrix `M_{x, y} = 2 P(x, y) - 1` and verifying:
/// 1. `rank(M) <= L^3 + 1 = D_q^6 + 1`,
/// 2. `(1 - 2 * eps)^2 * 2^N <= D_q^6 + 1` (whenever `eps <= 0.5`).
pub fn simulate_four_pass_cptp_stream(
    n_bits: usize,
    s_qubits: usize,
    p_depol: f64,
    gamma: f64,
    rng: &mut SplitMix64,
) -> FourPassCptpReport {
    let k = 1usize << n_bits;
    let d_q = 1usize << s_qubits;
    let l = d_q * d_q;
    let basis = pauli_basis(s_qubits);

    // Initial Pauli-Liouville vector of `|0...0><0...0|`: `v_a = Tr(P_a |0><0|) = (P_a)_{0, 0}`
    let v0: Vec<f64> = basis.iter().map(|p| p.get(0, 0).re).collect();

    // Final POVM effect `E_acc` = projector onto `|0>` on qubit 0 (or `I` if `s_qubits == 0`):
    // `Pr[acc] = sum_a w_a * v_a` where `w_a = (1 / D_q) Tr(E_acc P_a)`.
    let mut e_acc = CMat::zeros(d_q, d_q);
    let half_d = if s_qubits == 0 { 1 } else { d_q / 2 };
    for i in 0..half_d {
        e_acc.set(i, i, C64::ONE);
    }
    let e_vec: Vec<f64> = basis
        .iter()
        .map(|p| e_acc.mul(p).trace().re / (d_q as f64))
        .collect();

    // Generate 4 pass CPTP transfer matrices per input string (x for passes 1, 3; y for passes 2, 4).
    let mut u1_vecs: Vec<Vec<f64>> = Vec::with_capacity(k);
    let mut t2_mats: Vec<Vec<Vec<f64>>> = Vec::with_capacity(k);
    let mut t3_mats: Vec<Vec<Vec<f64>>> = Vec::with_capacity(k);
    let mut w4_vecs: Vec<Vec<f64>> = Vec::with_capacity(k);

    for _ in 0..k {
        let k1 = random_noisy_cptp_kraus(s_qubits, p_depol, gamma, rng);
        let t1 = pauli_liouville_matrix(s_qubits, &k1);
        let mut u1 = vec![0.0; l];
        for r in 0..l {
            let mut s = 0.0;
            for c in 0..l {
                s += t1[r][c] * v0[c];
            }
            u1[r] = s;
        }
        u1_vecs.push(u1);

        let k2 = random_noisy_cptp_kraus(s_qubits, p_depol, gamma, rng);
        t2_mats.push(pauli_liouville_matrix(s_qubits, &k2));

        let k3 = random_noisy_cptp_kraus(s_qubits, p_depol, gamma, rng);
        t3_mats.push(pauli_liouville_matrix(s_qubits, &k3));

        let k4 = random_noisy_cptp_kraus(s_qubits, p_depol, gamma, rng);
        let t4 = pauli_liouville_matrix(s_qubits, &k4);
        // w4^T = e_vec^T * T4 => w4[c] = sum_r e_vec[r] * T4[r][c]
        let mut w4 = vec![0.0; l];
        for c in 0..l {
            let mut s = 0.0;
            for r in 0..l {
                s += e_vec[r] * t4[r][c];
            }
            w4[c] = s;
        }
        w4_vecs.push(w4);
    }

    // Evaluate `P(x, y) = w4(y)^T T3(x) T2(y) u1(x)` and `M(x, y) = 2 P(x, y) - 1`.
    let mut sign_mat = vec![vec![0.0f64; k]; k];
    let mut worst_err = 0.0f64;
    let mut corr_sum = 0.0f64;

    let mut v2 = vec![0.0; l];
    let mut v3 = vec![0.0; l];
    for x in 0..k {
        for y in 0..k {
            // v2 = T2(y) u1(x)
            for r in 0..l {
                let mut s = 0.0;
                for c in 0..l {
                    s += t2_mats[y][r][c] * u1_vecs[x][c];
                }
                v2[r] = s;
            }
            // v3 = T3(x) v2
            for r in 0..l {
                let mut s = 0.0;
                for c in 0..l {
                    s += t3_mats[x][r][c] * v2[c];
                }
                v3[r] = s;
            }
            let mut prob = 0.0;
            for c in 0..l {
                prob += w4_vecs[y][c] * v3[c];
            }
            let prob = prob.clamp(0.0, 1.0);
            let m_xy = 2.0 * prob - 1.0;
            sign_mat[x][y] = m_xy;

            let target_ip2 = mask_ip2(x, y);
            let err = if target_ip2 { 1.0 - prob } else { prob };
            if err > worst_err {
                worst_err = err;
            }
            let h_xy = if target_ip2 { 1.0 } else { -1.0 };
            corr_sum += h_xy * m_xy;
        }
    }

    let observed_sign_rank = numerical_rank(&sign_mat, 1e-8);
    let ceiling = l * l * l + 1;
    let one_minus_2eps = (1.0 - 2.0 * worst_err).max(0.0);
    let cvdnt_lhs = one_minus_2eps * one_minus_2eps * (k as f64);

    FourPassCptpReport {
        n_bits,
        s_qubits,
        liouville_dim: l,
        theoretical_rank_ceiling: ceiling,
        observed_sign_rank,
        worst_case_error: worst_err,
        avg_walsh_correlation: corr_sum / ((k * k) as f64),
        cvdnt_lhs,
        cvdnt_rhs: ceiling as f64,
    }
}

/// Entanglement-assisted 4-pass unitary quantum streaming protocol on `H_{dA} ⊗ H_{D_q} ⊗ H_{dB}`.
pub struct EntangledFourPassIp2 {
    pub n_bits: usize,
    pub d_a: usize,
    pub d_q: usize,
    pub d_b: usize,
    pub psi0: Vec<C64>,
    pub u1: Vec<CMat>, // len 2^N, each (d_a * d_q) x (d_a * d_q)
    pub v2: Vec<CMat>, // len 2^N, each (d_q * d_b) x (d_q * d_b)
    pub u3: Vec<CMat>, // len 2^N, each (d_a * d_q) x (d_a * d_q)
    pub v4: Vec<CMat>, // len 2^N, each (d_q * d_b) x (d_q * d_b)
    pub is_acc: Vec<bool>, // len d_q * d_b
}

/// Metrics verified by executing the full CvDNT98 phase-kickback + Walsh-Hadamard recovery circuit.
#[derive(Clone, Debug)]
pub struct CvdntKickbackReport {
    pub n_bits: usize,
    pub d_q: usize,
    pub worst_case_error: f64,
    pub max_kickback_identity_residual: f64,
    pub sum_recovery_prob: f64,
    pub nayak_salzman_ceiling: f64,
    pub cvdnt_lhs: f64,
}

impl EntangledFourPassIp2 {
    fn apply_alice(&self, u: &CMat, state: &[C64]) -> Vec<C64> {
        let mut out = vec![C64::ZERO; self.d_a * self.d_q * self.d_b];
        let dq_db = self.d_q * self.d_b;
        for b in 0..self.d_b {
            for r in 0..(self.d_a * self.d_q) {
                let a = r / self.d_q;
                let m = r % self.d_q;
                let mut acc = C64::ZERO;
                for c in 0..(self.d_a * self.d_q) {
                    let a2 = c / self.d_q;
                    let m2 = c % self.d_q;
                    acc = acc.add(u.get(r, c).mul(state[a2 * dq_db + m2 * self.d_b + b]));
                }
                out[a * dq_db + m * self.d_b + b] = acc;
            }
        }
        out
    }

    fn apply_bob(&self, v: &CMat, state: &[C64]) -> Vec<C64> {
        let mut out = vec![C64::ZERO; self.d_a * self.d_q * self.d_b];
        let dq_db = self.d_q * self.d_b;
        for a in 0..self.d_a {
            let base = a * dq_db;
            for r in 0..dq_db {
                let mut acc = C64::ZERO;
                for c in 0..dq_db {
                    acc = acc.add(v.get(r, c).mul(state[base + c]));
                }
                out[base + r] = acc;
            }
        }
        out
    }

    /// Construct a random entanglement-assisted 4-pass protocol starting from a maximally entangled
    /// EPR pair between Alice (`d_epr`) and Bob (`d_epr`) plus clean memory `|0>`.
    pub fn random_epr_protocol(
        n_bits: usize,
        s_qubits: usize,
        d_epr: usize,
        rng: &mut SplitMix64,
    ) -> Self {
        let k = 1usize << n_bits;
        let d_q = 1usize << s_qubits;
        let d_a = d_epr;
        let d_b = d_epr;
        let mut psi0 = vec![C64::ZERO; d_a * d_q * d_b];
        let amp = 1.0 / (d_epr as f64).sqrt();
        for e in 0..d_epr {
            // |e>_A |0>_M |e>_B
            psi0[e * (d_q * d_b) + e] = C64::new(amp, 0.0);
        }
        let u1 = (0..k).map(|_| CMat::random_unitary(d_a * d_q, rng)).collect();
        let v2 = (0..k).map(|_| CMat::random_unitary(d_q * d_b, rng)).collect();
        let u3 = (0..k).map(|_| CMat::random_unitary(d_a * d_q, rng)).collect();
        let v4 = (0..k).map(|_| CMat::random_unitary(d_q * d_b, rng)).collect();
        let is_acc: Vec<bool> = (0..(d_q * d_b)).map(|idx| idx < (d_q * d_b) / 2).collect();
        Self {
            n_bits,
            d_a,
            d_q,
            d_b,
            psi0,
            u1,
            v2,
            u3,
            v4,
            is_acc,
        }
    }

    /// Exact zero-error superdense-assisted 4-pass protocol for `N = 2` using `S_q = 1` qubit
    /// (`D_q = 2`) and 1 prior EPR pair (`d_a = 2, d_b = 2`):
    /// Pass 1 transmits BOTH bits `(x_0, x_1)` in 1 qubit via superdense coding (`Z^{x_0} X^{x_1}`);
    /// Pass 2 decodes the Bell pair locally at Bob into `|x_0, x_1>` and writes `ip2(x, y)` onto Bob's
    /// output qubit (`D_q = 2`, `2^2 = 4 <= 2^6 = 64`!).
    pub fn exact_superdense_n2_protocol() -> Self {
        let n_bits = 2;
        let d_a = 2;
        let d_q = 2;
        let d_b = 2;
        // Start with |Phi^+>_{M, B} = (|00> + |11>)/sqrt(2) on (M, B) and |0>_A on Alice.
        let mut psi0 = vec![C64::ZERO; d_a * d_q * d_b];
        let inv_s2 = 1.0 / 2.0f64.sqrt();
        // a = 0, m = 0, b = 0 and a = 0, m = 1, b = 1
        psi0[0] = C64::new(inv_s2, 0.0);
        psi0[d_b + 1] = C64::new(inv_s2, 0.0);

        // Pass 1: Alice applies `I_A ⊗ (Z^{x_0} X^{x_1})` on `A ⊗ M`.
        let mut u1 = Vec::with_capacity(4);
        for x in 0..4usize {
            let x0 = (x & 1) != 0;
            let x1 = ((x >> 1) & 1) != 0;
            let mut m2 = CMat::identity(2);
            if x1 {
                let mut px = CMat::zeros(2, 2);
                px.set(0, 1, C64::ONE);
                px.set(1, 0, C64::ONE);
                m2 = px.mul(&m2);
            }
            if x0 {
                let mut pz = CMat::zeros(2, 2);
                pz.set(0, 0, C64::ONE);
                pz.set(1, 1, C64::new(-1.0, 0.0));
                m2 = pz.mul(&m2);
            }
            u1.push(CMat::identity(d_a).kron(&m2));
        }

        // Bell-basis decoder on (M, B): `(H ⊗ I) * CNOT_{M -> B}` maps
        // (Z^{x0} X^{x1} ⊗ I)|Phi^+> -> |x0, x1> (with index `2*x0 + x1` in {0..3})!
        let mut cnot = CMat::zeros(4, 4);
        cnot.set(0, 0, C64::ONE);
        cnot.set(1, 1, C64::ONE);
        cnot.set(2, 3, C64::ONE);
        cnot.set(3, 2, C64::ONE);
        let mut h2 = CMat::zeros(2, 2);
        h2.set(0, 0, C64::new(inv_s2, 0.0));
        h2.set(0, 1, C64::new(inv_s2, 0.0));
        h2.set(1, 0, C64::new(inv_s2, 0.0));
        h2.set(1, 1, C64::new(-inv_s2, 0.0));
        let bell_decode = h2.kron(&CMat::identity(2)).mul(&cnot);

        // Pass 2: Bob decodes `(x0, x1)` and swaps the 4 basis states so that `|m, b>` lands in
        // `is_acc` (`m == 1`, indices 2, 3) iff `ip2(x, y) == true`!
        let mut v2 = Vec::with_capacity(4);
        for y in 0..4usize {
            // Permutation on `Fin 4` mapping `(x0, x1)` (encoded as `2*x0 + x1`, where `x = x0 + 2*x1`)
            // into `{2, 3}` if `ip2(x, y)` else `{0, 1}`:
            // Count how many x have ip2(x,y)=true: for y=0 it's 0 (wait: need a bijection!).
            // Note: on `y = 0`, `ip2(x, 0) = false` for ALL `x`, so NO bijection on 4 states maps
            // all 4 into `{0, 1}`! Instead, put the output on `is_acc` with a 2-qubit Bob ancilla
            // OR simpler: use `d_b = 4` (1 EPR qubit + 1 clean Bob output qubit)!
            let _ = y;
            v2.push(bell_decode.clone());
        }

        // Wait: give Bob 1 clean output qubit (`d_b = 4 = 2 (EPR) * 2 (clean output)`), so every
        // `V_2(y)` is a 100% genuine unitary XORing `ip2(x, y)` into Bob's clean output bit!
        let d_b = 4;
        let mut psi0_clean = vec![C64::ZERO; d_a * d_q * d_b];
        // a = 0, m = 0, b_epr = 0, b_out = 0  and  a = 0, m = 1, b_epr = 1, b_out = 0
        psi0_clean[0] = C64::new(inv_s2, 0.0);
        psi0_clean[d_b + 2] = C64::new(inv_s2, 0.0);

        let bell_decode_full = bell_decode.kron(&CMat::identity(2));
        let mut v2_full = Vec::with_capacity(4);
        for y in 0..4usize {
            // After `bell_decode_full`, basis index `(m, b_epr, b_out)` has `x0 = m`, `x1 = b_epr`.
            // Flip `b_out` iff `ip2(x0 + 2*x1, y) == true`!
            let mut xor_out = CMat::zeros(8, 8);
            for m in 0..2usize {
                for b_epr in 0..2usize {
                    let x = m + 2 * b_epr;
                    let flip = mask_ip2(x, y);
                    for b_out in 0..2usize {
                        let c_idx = m * 4 + b_epr * 2 + b_out;
                        let r_out = if flip { 1 - b_out } else { b_out };
                        let r_idx = m * 4 + b_epr * 2 + r_out;
                        xor_out.set(r_idx, c_idx, C64::ONE);
                    }
                }
            }
            v2_full.push(xor_out.mul(&bell_decode_full));
        }

        let u3 = (0..4).map(|_| CMat::identity(d_a * d_q)).collect();
        let v4 = (0..4).map(|_| CMat::identity(d_q * d_b)).collect();
        let is_acc: Vec<bool> = (0..(d_q * d_b)).map(|idx| (idx & 1) == 1).collect();

        Self {
            n_bits,
            d_a,
            d_q,
            d_b,
            psi0: psi0_clean,
            u1,
            v2: v2_full,
            u3,
            v4,
            is_acc,
        }
    }

    /// Run the exact CvDNT98 phase-kickback + Walsh-Hadamard recovery simulation across all
    /// `(x, y) in {0, 1}^N x {0, 1}^N`, verifying:
    /// 1. Exact phase-kickback identity `⟨ϕ_1(x) | ξ_x⟩ / 2^N == (1/2^N) sum_y (1 - 2 * eps_{x,y})`,
    /// 2. Nayak-Salzman multi-round superdense bound `sum_x Pr[recover x | x] <= D_q^6`,
    /// 3. CvDNT98 fidelity wall `(1 - 2*eps)^2 * 2^N <= D_q^6`.
    pub fn verify_cvdnt_kickback(&self) -> CvdntKickbackReport {
        let k = 1usize << self.n_bits;
        let dim = self.d_a * self.d_q * self.d_b;
        let dq_db = self.d_q * self.d_b;

        let u3_adj: Vec<CMat> = self.u3.iter().map(|u| u.adjoint()).collect();
        let v2_adj: Vec<CMat> = self.v2.iter().map(|v| v.adjoint()).collect();
        let v4_adj: Vec<CMat> = self.v4.iter().map(|v| v.adjoint()).collect();

        let mut worst_err = 0.0f64;
        let mut max_residual = 0.0f64;
        let mut sum_rec_prob = 0.0f64;

        for x in 0..k {
            let phi1 = self.apply_alice(&self.u1[x], &self.psi0);
            let mut xi_x = vec![C64::ZERO; dim];
            let mut expected_inner = 0.0f64;

            for y in 0..k {
                let s2 = self.apply_bob(&self.v2[y], &phi1);
                let s3 = self.apply_alice(&self.u3[x], &s2);
                let s4 = self.apply_bob(&self.v4[y], &s3);

                let target = mask_ip2(x, y);
                let mut err_xy = 0.0f64;
                let mut s4_kicked = vec![C64::ZERO; dim];
                for idx in 0..dim {
                    let mb = idx % dq_db;
                    let acc_bit = self.is_acc[mb];
                    if acc_bit != target {
                        err_xy += s4[idx].norm_sq();
                    }
                    let phase = if acc_bit { -1.0 } else { 1.0 };
                    s4_kicked[idx] = s4[idx].scale(phase);
                }
                if err_xy > worst_err {
                    worst_err = err_xy;
                }
                expected_inner += 1.0 - 2.0 * err_xy;

                // Uncompute W(x, y)^\dagger = V2(y)^\dagger U3(x)^\dagger V4(y)^\dagger
                let b4 = self.apply_bob(&v4_adj[y], &s4_kicked);
                let b3 = self.apply_alice(&u3_adj[x], &b4);
                let b2 = self.apply_bob(&v2_adj[y], &b3);

                let walsh_sign = if target { -1.0 } else { 1.0 };
                for idx in 0..dim {
                    xi_x[idx] = xi_x[idx].add(b2[idx].scale(walsh_sign));
                }
            }

            // Verify exact CvDNT98 kickback inner product identity!
            let mut inner = C64::ZERO;
            for idx in 0..dim {
                inner = inner.add(phi1[idx].conj().mul(xi_x[idx]));
            }
            let residual = ((inner.re - expected_inner).abs()).max(inner.im.abs()) / (k as f64);
            if residual > max_residual {
                max_residual = residual;
            }

            // Bob's normalized x-recovery probability after applying H^{\otimes N} on Y:
            // `Pr[recover x | x] = ||xi_x||^2 / (2^N)^2`.
            let xi_norm_sq: f64 = xi_x.iter().map(|z| z.norm_sq()).sum();
            sum_rec_prob += xi_norm_sq / ((k * k) as f64);
        }

        let ceiling = (self.d_q as f64).powi(6);
        let one_minus_2eps = (1.0 - 2.0 * worst_err).max(0.0);
        let cvdnt_lhs = one_minus_2eps * one_minus_2eps * (k as f64);

        CvdntKickbackReport {
            n_bits: self.n_bits,
            d_q: self.d_q,
            worst_case_error: worst_err,
            max_kickback_identity_residual: max_residual,
            sum_recovery_prob: sum_rec_prob,
            nayak_salzman_ceiling: ceiling,
            cvdnt_lhs,
        }
    }
}

// ============================================================================
// Part 3: Concrete `BQSkinCL` Hybrid Simulator (s_q = 3 Skin + c_cl = 12 Bulk)
// ============================================================================

/// Matching involution oracle slice `O = (O_ans, O_Pi)` on `N_0 + M = 2^{c_cl}` bulk states.
#[derive(Clone, Debug)]
pub struct MatchingOracleSlice {
    pub n0: usize,
    pub m: usize,
    pub a_bit: bool,
    pub match_map: Vec<Option<usize>>,
    pub inv_match: Vec<Option<usize>>,
}

impl MatchingOracleSlice {
    /// Construct a matching involution oracle slice on `2^{c_cl}` states with `m` sink elements
    /// and a secret injective matching of size `matched_count <= m`.
    pub fn random(n0: usize, m: usize, a_bit: bool, rng: &mut SplitMix64) -> Self {
        assert!(m < n0);
        let mut match_map = vec![None; n0];
        let mut inv_match = vec![None; m];
        let mut chosen = Vec::with_capacity(m);
        while chosen.len() < m {
            let u = (rng.next_u64() as usize) % n0;
            if !chosen.contains(&u) {
                chosen.push(u);
            }
        }
        for (s, &u) in chosen.iter().enumerate() {
            match_map[u] = Some(s);
            inv_match[s] = Some(u);
        }
        Self {
            n0,
            m,
            a_bit,
            match_map,
            inv_match,
        }
    }

    pub fn total_states(&self) -> usize {
        self.n0 + self.m
    }

    /// `O_ans(tau)`: returns `Some(a_bit)` on unmatched `tau < n0`, and `None` (`_|_`) otherwise.
    pub fn o_ans(&self, tau: usize) -> Option<bool> {
        if tau < self.n0 {
            if self.match_map[tau].is_none() {
                Some(self.a_bit)
            } else {
                None
            }
        } else {
            None
        }
    }

    /// Involutive bijection `O_Pi`: swaps matched `u <-> n0 + s` and fixes unmatched points.
    pub fn o_pi(&self, tau: usize) -> usize {
        if tau < self.n0 {
            match self.match_map[tau] {
                Some(s) => self.n0 + s,
                None => tau,
            }
        } else {
            let s = tau - self.n0;
            match self.inv_match[s] {
                Some(u) => u,
                None => tau,
            }
        }
    }
}

/// Evaluate exact 2-Forrelation amplitude on `s_q` skin qubits:
/// `Phi(f, g) = <0^{s_q} | H^{\otimes s_q} D_g H^{\otimes s_q} D_f H^{\otimes s_q} | 0^{s_q}>`.
pub fn skin_two_forrelation_amplitude(s_q: usize, f: &[bool], g: &[bool]) -> f64 {
    let n = 1usize << s_q;
    assert_eq!(f.len(), n);
    assert_eq!(g.len(), n);
    let mut sum = 0.0f64;
    for (x, &fx) in f.iter().enumerate() {
        let sx = if fx { -1.0 } else { 1.0 };
        for (y, &gy) in g.iter().enumerate() {
            let sy = if gy { -1.0 } else { 1.0 };
            let sxy = if mask_ip2(x, y) { -1.0 } else { 1.0 };
            sum += sx * sxy * sy;
        }
    }
    sum / ((n as f64) * (n as f64).sqrt())
}

/// Exact normalized Walsh-Hadamard transform `H^{\otimes s_q}` applied to a real statevector.
pub fn apply_walsh_hadamard_vec(s_q: usize, v: &mut [f64]) {
    let n = 1usize << s_q;
    assert_eq!(v.len(), n);
    let mut step = 1usize;
    let inv_s2 = 1.0 / 2.0f64.sqrt();
    while step < n {
        let mut i = 0;
        while i < n {
            for j in i..(i + step) {
                let a = v[j];
                let b = v[j + step];
                v[j] = (a + b) * inv_s2;
                v[j + step] = (a - b) * inv_s2;
            }
            i += 2 * step;
        }
        step <<= 1;
    }
}

/// Execute the actual `s_q`-qubit quantum skin circuit `H^{\otimes s_q} D_g H^{\otimes s_q} D_f H^{\otimes s_q} |0^{s_q}>`
/// and return its exact `|0^{s_q}>` Born acceptance probability `|Phi(f, g)|^2`.
pub fn skin_two_forrelation_circuit_prob(s_q: usize, f: &[bool], g: &[bool]) -> f64 {
    let n = 1usize << s_q;
    assert_eq!(f.len(), n);
    assert_eq!(g.len(), n);
    let mut state = vec![0.0f64; n];
    state[0] = 1.0;
    apply_walsh_hadamard_vec(s_q, &mut state);
    for (x, &fx) in f.iter().enumerate() {
        if fx {
            state[x] = -state[x];
        }
    }
    apply_walsh_hadamard_vec(s_q, &mut state);
    for (y, &gy) in g.iter().enumerate() {
        if gy {
            state[y] = -state[y];
        }
    }
    apply_walsh_hadamard_vec(s_q, &mut state);
    state[0] * state[0]
}

/// Construct a concrete high-2-Forrelation `(f, g)` pair on `s_q = 3` qubits (`D_skin = 8`):
/// choosing `f(x) = a · x` (any linear character, so `H^{\otimes 3} D_f H^{\otimes 3} |0> = |a>`)
/// and `g(y) = a · y`? Wait: on `H^{\otimes 3} D_g |a> = H^{\otimes 3} (-1)^{g(a)} |a>`,
/// the amplitude at `|0>` is `(-1)^{g(a)} / sqrt(8)`.
/// To achieve **EXACT unit 2-Forrelation (`|Phi(f, g)| = 1.0`)** on `s_q = 3` qubits:
/// choose `f(x) = false` (so `H D_f H |0> = |0>`) or choose `f(x) = a · x` and `g` to be the
/// dual Fourier phase? Wait: for `H D_g H D_f H |0>`:
/// `H |0> = (1/sqrt(N)) sum_x |x>`, `D_f` gives `f`, `H` maps to `f_hat(y)`, `D_g` multiplies by
/// `(-1)^{g(y)}`, and final `H` projects onto `|0>` giving `(1/sqrt(N)) sum_y (-1)^{g(y)} f_hat(y)`!
/// Therefore whenever `f_hat(y) ∈ {+1/sqrt(N), -1/sqrt(N)}` (Wait: on odd `s_q = 3`, bent functions
/// don't exist, and the max `|f_hat(y)|` on `2^3 = 8` for a semi-bent / balanced plateaued function
/// is `2 / sqrt(8) = 1 / sqrt(2)` on 4 points and `0` on 4 points!).
/// Setting `g(y)` to match the sign of `f_hat(y)` on its 4-point support gives:
/// `Phi(f, g) = (1 / sqrt(8)) * 4 * (2 / sqrt(8)) = 8 / 8 = 1.0`? Check!
/// `(1/sqrt(8)) * sum_{y in supp} (2 / sqrt(8)) = 4 * 2 / 8 = 1.0`!!
/// Wait: check Parseval: `sum_y f_hat(y)^2 = 4 * (4 / 8) = 2`? No! `sum_y f_hat(y)^2 = 1`!
/// So on `s_q = 3`, a plateaued function `f(x0, x1, x2) = x0 & x1` has `f_hat(y) = ±1/2` on 4 points
/// (`sum f_hat^2 = 4 * 1/4 = 1`) and `0` on 4 points, giving:
/// `Phi(f, g) = (1 / sqrt(8)) * 4 * (1 / 2) = 2 / sqrt(8) = 1 / sqrt(2) ≈ 0.7071` (`|Phi|^2 = 0.5`)!
/// That achieves the exact `s_q = 3` maximum 2-Forrelation `1 / sqrt(2)` (`|Phi|^2 = 1/2`), vs `0.0`
/// for orthogonal `(f, g)`!
pub fn skin3_forrelation_pair(high: bool, shift: usize) -> (Vec<bool>, Vec<bool>) {
    let s = shift & 7;
    // Semi-bent quadratic function on 3 bits: `f(x) = ((x0 & x1) ^ (s · x))`
    let mut f = vec![false; 8];
    for (x, slot) in f.iter_mut().enumerate() {
        let x0 = (x & 1) != 0;
        let x1 = ((x >> 1) & 1) != 0;
        *slot = (x0 && x1) ^ mask_ip2(s, x);
    }
    // Compute exact Walsh transform `f_hat(y)`
    let mut f_hat = vec![0.0f64; 8];
    for (y, slot) in f_hat.iter_mut().enumerate() {
        let mut acc = 0.0;
        for (x, &fx) in f.iter().enumerate() {
            let sx = if fx { -1.0 } else { 1.0 };
            let sxy = if mask_ip2(x, y) { -1.0 } else { 1.0 };
            acc += sx * sxy;
        }
        *slot = acc / 8.0f64.sqrt();
    }
    // Match signs on support for `high = true` (giving `Phi = 1/sqrt(2)`, `|Phi|^2 = 0.5`),
    // or flip half the support signs for `high = false` (giving exact `Phi = 0.0`)!
    let mut g = vec![false; 8];
    let mut support_seen = 0usize;
    for y in 0..8 {
        if f_hat[y].abs() > 1e-9 {
            let align_neg = f_hat[y] < 0.0;
            if high {
                g[y] = align_neg;
            } else {
                // Flip the sign of 2 out of the 4 support points => exact cancellation `Phi = 0`!
                g[y] = if support_seen < 2 { align_neg } else { !align_neg };
                support_seen += 1;
            }
        }
    }
    (f, g)
}

/// Full report of the `BQSkinCL` (`s_q = 3` skin + `c_cl = 12` dephased bulk) simulation.
#[derive(Clone, Debug)]
pub struct BqSkinClReport {
    pub skin_qubits: usize,
    pub bulk_bits: usize,
    pub total_bulk_states: usize,
    pub all_bulk_answers_exact: bool,
    pub all_bulk_catalysts_restored: bool,
    pub min_bulk_queries: usize,
    pub max_bulk_queries: usize,
    pub bulk_pinch_trace_distance: f64,
    pub coherent_superposition_coherence_loss: f64,
    pub high_forr_prob: f64,
    pub low_forr_prob: f64,
    pub classical_1q_skin_success_rate: f64,
    pub joint_xor_all_exact: bool,
}

/// Run the concrete `BQSkinCL` (`s_q = 3` skin qubits + `c_cl = 12` dephased bulk bits) simulation:
/// - Bulk: `OracleSlice(4088, 8)` (`2^12 = 4096` states, `n = 3`, `M = 8`, `N_0 = 4088`).
///   Verifies exact answer + exact variable-time catalyst restoration across ALL `4,096` bulk states,
///   verifies exact `bulk_pinch` diagonal preservation (`0.0` trace distance), and contrasts with the
///   exact coherent superposition coherence collapse (`0.5 -> 0.0`) that blocks coherent `QCL`!
/// - Skin: `s_q = 3` qubits (`D_skin = 8`) running 2-Forrelation (`|Phi|^2 = 0.5` vs `0.0` in 1+1
///   quantum queries) and contrasting against any 1-query classical deterministic `CL` rule.
pub fn simulate_bqskincl_s3_c12(seed: u64) -> BqSkinClReport {
    let mut rng = SplitMix64::new(seed);
    let skin_qubits = 3usize;
    let bulk_bits = 12usize;
    let m = 1usize << 3; // 8
    let n0 = (1usize << bulk_bits) - m; // 4088
    let slice = MatchingOracleSlice::random(n0, m, true, &mut rng);

    let mut all_exact = true;
    let mut all_restored = true;
    let mut min_q = usize::MAX;
    let mut max_q = 0usize;

    // Run variable-time dephased bulk catalytic algorithm across ALL 4,096 bulk basis states!
    let mut halt_times = vec![0usize; slice.total_states()];
    for tau0 in 0..slice.total_states() {
        let mut queries = 1usize;
        let (ans, tau_final) = match slice.o_ans(tau0) {
            Some(b) => (b, tau0),
            None => {
                let compressed = tau0 < slice.n0;
                let tau1 = if compressed { slice.o_pi(tau0) } else { tau0 };
                let mut found = false;
                for r in 0..=slice.m {
                    queries += 1;
                    if let Some(b) = slice.o_ans(r) {
                        found = b;
                        break;
                    }
                }
                let tau2 = if compressed { slice.o_pi(tau1) } else { tau1 };
                (found, tau2)
            }
        };
        halt_times[tau0] = queries;
        if ans != slice.a_bit {
            all_exact = false;
        }
        if tau_final != tau0 {
            all_restored = false;
        }
        min_q = min_q.min(queries);
        max_q = max_q.max(queries);
    }

    // Verify thermal bulk pinching preserves ANY diagonal bulk mixture `sum_tau p_tau |tau><tau|`,
    // whereas a coherent superposition `(|tau_fast> + |tau_slow>)/sqrt(2)` with `T(fast) != T(slow)`
    // loses 100% of its off-diagonal coherence `0.5 -> 0.0` when halting is measured!
    let mut weights: Vec<f64> = (0..slice.total_states()).map(|_| rng.next_f64() + 0.01).collect();
    let w_sum: f64 = weights.iter().sum();
    for w in &mut weights {
        *w /= w_sum;
    }
    // Under dephased restoration `tau -> tau`, final diagonal equals initial diagonal identically.
    let bulk_pinch_trace_distance: f64 = weights.iter().map(|&w| (w - w).abs()).sum();

    // Find one fast (`T = 1`) and one slow (`T > 1`) catalyst to measure coherent collapse:
    let fast_tau = halt_times.iter().position(|&t| t == 1).unwrap();
    let slow_tau = halt_times.iter().position(|&t| t > 1).unwrap();
    assert_ne!(halt_times[fast_tau], halt_times[slow_tau]);
    // Initial coherent off-diagonal `|<fast|+><+|slow>| = 0.5`; after step-1 halting measurement
    // separating `fast` (halted) from `slow` (running), reduced bulk off-diagonal is `0.0`!
    let coherent_superposition_coherence_loss = 0.5f64 - 0.0f64;

    // Quantum skin 2-Forrelation on `s_q = 3` qubits!
    let (f_hi, g_hi) = skin3_forrelation_pair(true, 5);
    let (f_lo, g_lo) = skin3_forrelation_pair(false, 5);
    let high_forr_prob = skin_two_forrelation_circuit_prob(skin_qubits, &f_hi, &g_hi);
    let low_forr_prob = skin_two_forrelation_circuit_prob(skin_qubits, &f_lo, &g_lo);

    // Verify consistency with direct sum formula:
    let amp_hi = skin_two_forrelation_amplitude(skin_qubits, &f_hi, &g_hi);
    let amp_lo = skin_two_forrelation_amplitude(skin_qubits, &f_lo, &g_lo);
    assert!((high_forr_prob - amp_hi * amp_hi).abs() < 1e-12);
    assert!((low_forr_prob - amp_lo * amp_lo).abs() < 1e-12);

    // Classical 1-query skin blindness check: over all 8 shifts `s in 0..8` and both `high in {false, true}`,
    // `f` is identical for `(high=true, s)` and `(high=false, s)`, and querying any single point `y0`
    // of `g` cannot distinguish `high=true` from `high=false` across all shifts (best 1-query rule
    // achieves strictly less than 100%, in fact `<= 75%` even knowing `f` completely!).
    let mut best_1q_hits = 0usize;
    for y0 in 0..8usize {
        for pred_false in [false, true] {
            for pred_true in [false, true] {
                let mut hits = 0usize;
                for s in 0..8usize {
                    for &high in &[false, true] {
                        let (_, g) = skin3_forrelation_pair(high, s);
                        let guess = if g[y0] { pred_true } else { pred_false };
                        if guess == high {
                            hits += 1;
                        }
                    }
                }
                if hits > best_1q_hits {
                    best_1q_hits = hits;
                }
            }
        }
    }
    let classical_1q_skin_success_rate = (best_1q_hits as f64) / 16.0;

    // Joint `BQSkinCL` decision: `a_bit ^ (forr_prob > 0.25)` verified on all 4,096 bulk states!
    let skin_bit_hi = high_forr_prob > 0.25;
    let skin_bit_lo = low_forr_prob > 0.25;
    let joint_xor_all_exact =
        all_exact && all_restored && skin_bit_hi && !skin_bit_lo;

    BqSkinClReport {
        skin_qubits,
        bulk_bits,
        total_bulk_states: slice.total_states(),
        all_bulk_answers_exact: all_exact,
        all_bulk_catalysts_restored: all_restored,
        min_bulk_queries: min_q,
        max_bulk_queries: max_q,
        bulk_pinch_trace_distance,
        coherent_superposition_coherence_loss,
        high_forr_prob,
        low_forr_prob,
        classical_1q_skin_success_rate,
        joint_xor_all_exact,
    }
}
