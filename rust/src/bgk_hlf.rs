//! Bravyi–Gosset–König (*Science* 2018) Unconditional `QNC^0` vs. `NC^0` Engine:
//!
//! 1. Exact 3-qubit GHZ / Mermin non-local parity game verification (`100%` Clifford quantum
//!    strategy vs. exhaustive `≤ 3/4` classical local bound over all 64 strategies).
//! 2. Bit-sliced Aaronson–Gottesman `F_2` stabilizer tableau simulator (`StabilizerTableau`)
//!    for arbitrary qubit count `n = L^2` with 64-qubit word-parallel phase updates.
//! 3. 2D `L × L` Hidden Linear Function (`Hlf2DInstance`) exact `F_2` Gaussian-elimination
//!    kernel solver, depth-6 2D nearest-neighbor `QNC^0` sampler, and 3-quadrant subdivided-star
//!    GHZ embedding matching `PvPCore.ShallowSupremacyBGK`.
//! 4. Constructive classical `NC^0` circuit evaluator and refuter locating a provably clean
//!    3-quadrant star triple `(q0, q1, q2)` (or non-interacting grid rectangle), extracting the
//!    induced local GHZ strategy, and exhibiting an exact failing `2D-HLF` instance.

/// Deterministic SplitMix64 PRNG (zero external dependencies).
#[derive(Clone, Debug)]
pub struct Rng64 {
    state: u64,
}

impl Rng64 {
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
    pub fn gen_range(&mut self, bound: usize) -> usize {
        debug_assert!(bound > 0);
        (self.next_u64() as usize) % bound
    }
}

// ---------------------------------------------------------------------------
// Part 1: Exact 3-Qubit GHZ / Mermin Non-Local Parity Game
// ---------------------------------------------------------------------------

#[derive(Clone, Copy, Debug, Default)]
struct C64 {
    re: f64,
    im: f64,
}

impl C64 {
    const ZERO: Self = Self { re: 0.0, im: 0.0 };
    const ONE: Self = Self { re: 1.0, im: 0.0 };
    const NEG_I: Self = Self { re: 0.0, im: -1.0 };

    #[inline]
    fn add(self, o: Self) -> Self {
        Self {
            re: self.re + o.re,
            im: self.im + o.im,
        }
    }

    #[inline]
    fn mul(self, o: Self) -> Self {
        Self {
            re: self.re * o.re - self.im * o.im,
            im: self.re * o.im + self.im * o.re,
        }
    }

    #[inline]
    fn norm_sq(self) -> f64 {
        self.re * self.re + self.im * self.im
    }
}

/// The 4 valid GHZ input triples `(x0, x1, x2)` satisfying `x0 ⊕ x1 ⊕ x2 = false`.
pub const GHZ_VALID_INPUTS: [(bool, bool, bool); 4] = [
    (false, false, false),
    (false, true, true),
    (true, false, true),
    (true, true, false),
];

/// Winning predicate for the 3-partite GHZ parity game: `z0 ⊕ z1 ⊕ z2 == (x0 || x1 || x2)`.
#[inline]
pub const fn wins_ghz(x0: bool, x1: bool, x2: bool, z0: bool, z1: bool, z2: bool) -> bool {
    (z0 ^ z1 ^ z2) == (x0 || x1 || x2)
}

/// Simulate the depth-4 Clifford 3-qubit GHZ circuit
/// `[H_0, CNOT_{0->1}, CNOT_{0->2}, U(x0) ⊗ U(x1) ⊗ U(x2)]`
/// where `U(false) = H` and `U(true) = H · S†`, returning `(min_win_prob, max_losing_amp)`
/// across all 4 valid GHZ inputs.
pub fn verify_ghz_quantum_exact() -> (f64, f64) {
    let s = std::f64::consts::FRAC_1_SQRT_2;
    let h = [
        [C64 { re: s, im: 0.0 }, C64 { re: s, im: 0.0 }],
        [C64 { re: s, im: 0.0 }, C64 { re: -s, im: 0.0 }],
    ];
    let sdag = [[C64::ONE, C64::ZERO], [C64::ZERO, C64::NEG_I]];
    let mul2 = |a: [[C64; 2]; 2], b: [[C64; 2]; 2]| -> [[C64; 2]; 2] {
        let mut out = [[C64::ZERO; 2]; 2];
        for i in 0..2 {
            for j in 0..2 {
                out[i][j] = a[i][0].mul(b[0][j]).add(a[i][1].mul(b[1][j]));
            }
        }
        out
    };
    let h_sdag = mul2(h, sdag);

    // GHZ state (|000> + |111>) / sqrt(2)
    let mut ghz = [C64::ZERO; 8];
    ghz[0] = C64 { re: s, im: 0.0 };
    ghz[7] = C64 { re: s, im: 0.0 };

    let mut min_win_prob = 1.0_f64;
    let mut max_lose_amp = 0.0_f64;

    for &(x0, x1, x2) in &GHZ_VALID_INPUTS {
        let u0 = if x0 { h_sdag } else { h };
        let u1 = if x1 { h_sdag } else { h };
        let u2 = if x2 { h_sdag } else { h };
        let mut out = [C64::ZERO; 8];
        for r in 0..8 {
            let r0 = (r >> 2) & 1;
            let r1 = (r >> 1) & 1;
            let r2 = r & 1;
            let mut acc = C64::ZERO;
            for c in [0usize, 7usize] {
                let c0 = (c >> 2) & 1;
                let c1 = (c >> 1) & 1;
                let c2 = c & 1;
                let entry = u0[r0][c0].mul(u1[r1][c1]).mul(u2[r2][c2]);
                acc = acc.add(entry.mul(ghz[c]));
            }
            out[r] = acc;
        }
        let mut win_prob = 0.0_f64;
        for (idx, amp) in out.iter().enumerate() {
            let z0 = ((idx >> 2) & 1) == 1;
            let z1 = ((idx >> 1) & 1) == 1;
            let z2 = (idx & 1) == 1;
            if wins_ghz(x0, x1, x2, z0, z1, z2) {
                win_prob += amp.norm_sq();
            } else {
                let mag = amp.norm_sq().sqrt();
                if mag > max_lose_amp {
                    max_lose_amp = mag;
                }
            }
        }
        if win_prob < min_win_prob {
            min_win_prob = win_prob;
        }
    }
    (min_win_prob, max_lose_amp)
}

/// Exhaustively check all `2^6 = 64` local deterministic classical GHZ strategies `(f0, f1, f2)`
/// and return the maximum number of valid inputs won (provably `3` out of `4`).
pub fn exhaustive_local_ghz_max_wins() -> usize {
    let mut best = 0usize;
    for mask in 0u8..64u8 {
        let f0 = |x: bool| ((mask >> (if x { 1 } else { 0 })) & 1) == 1;
        let f1 = |x: bool| ((mask >> (if x { 3 } else { 2 })) & 1) == 1;
        let f2 = |x: bool| ((mask >> (if x { 5 } else { 4 })) & 1) == 1;
        let wins = GHZ_VALID_INPUTS
            .iter()
            .filter(|&&(x0, x1, x2)| wins_ghz(x0, x1, x2, f0(x0), f1(x1), f2(x2)))
            .count();
        if wins > best {
            best = wins;
        }
    }
    best
}

// ---------------------------------------------------------------------------
// Part 2: Bit-Sliced Aaronson–Gottesman F_2 Stabilizer Tableau Simulator
// ---------------------------------------------------------------------------

/// Word-parallel bit-sliced Aaronson–Gottesman `F_2` stabilizer tableau for arbitrary `n` qubits.
///
/// Layout:
/// - Rows `0..n`: destabilizer generators
/// - Rows `n..2*n`: stabilizer generators
/// - Row `2*n`: scratch row for deterministic projective `Z`-basis measurement
#[derive(Clone, Debug)]
pub struct StabilizerTableau {
    n: usize,
    words: usize,
    x: Vec<u64>,
    z: Vec<u64>,
    r: Vec<u8>,
}

impl StabilizerTableau {
    /// Initialize `|0^n⟩` tableau (`destabilizer_i = X_i`, `stabilizer_i = Z_i`, phases `+1`).
    pub fn new(n: usize) -> Self {
        let words = n.div_ceil(64).max(1);
        let rows = 2 * n + 1;
        let mut x = vec![0u64; rows * words];
        let mut z = vec![0u64; rows * words];
        let r = vec![0u8; rows];
        for i in 0..n {
            let w = i / 64;
            let bit = 1u64 << (i % 64);
            x[i * words + w] = bit;
            z[(n + i) * words + w] = bit;
        }
        Self { n, words, x, z, r }
    }

    #[inline]
    pub fn num_qubits(&self) -> usize {
        self.n
    }

    #[inline]
    fn get_x(&self, row: usize, q: usize) -> u8 {
        ((self.x[row * self.words + (q / 64)] >> (q % 64)) & 1) as u8
    }

    #[inline]
    fn get_z(&self, row: usize, q: usize) -> u8 {
        ((self.z[row * self.words + (q / 64)] >> (q % 64)) & 1) as u8
    }

    #[inline]
    fn set_z(&mut self, row: usize, q: usize, val: u8) {
        let idx = row * self.words + (q / 64);
        let mask = 1u64 << (q % 64);
        if val != 0 {
            self.z[idx] |= mask;
        } else {
            self.z[idx] &= !mask;
        }
    }

    /// Word-parallel Aaronson–Gottesman `rowsum(h, i)`: replaces row `h` by `row_i · row_h`.
    #[inline]
    fn rowsum(&mut self, h: usize, i: usize) {
        let h_off = h * self.words;
        let i_off = i * self.words;
        let mut phase_sum: i32 = 2 * (self.r[h] as i32) + 2 * (self.r[i] as i32);

        for w in 0..self.words {
            let x1 = self.x[i_off + w];
            let z1 = self.z[i_off + w];
            let x2 = self.x[h_off + w];
            let z2 = self.z[h_off + w];

            // +i pairs: (X, Y), (Z, X), (Y, Z)
            let plus = (x1 & !z1 & x2 & z2) | (!x1 & z1 & x2 & !z2) | (x1 & z1 & !x2 & z2);
            // -i pairs: (X, Z), (Z, Y), (Y, X)
            let minus = (x1 & !z1 & !x2 & z2) | (!x1 & z1 & x2 & z2) | (x1 & z1 & x2 & !z2);

            phase_sum += plus.count_ones() as i32 - minus.count_ones() as i32;
            self.x[h_off + w] = x1 ^ x2;
            self.z[h_off + w] = z1 ^ z2;
        }
        let mod4 = phase_sum.rem_euclid(4);
        debug_assert!(mod4 == 0 || mod4 == 2, "Non-commuting Pauli product in rowsum");
        self.r[h] = if mod4 == 2 { 1 } else { 0 };
    }

    /// Hadamard gate `H` on qubit `q`.
    pub fn h(&mut self, q: usize) {
        let w = q / 64;
        let mask = 1u64 << (q % 64);
        let shift = q % 64;
        for row in 0..(2 * self.n) {
            let idx = row * self.words + w;
            let xv = (self.x[idx] >> shift) & 1;
            let zv = (self.z[idx] >> shift) & 1;
            self.r[row] ^= (xv & zv) as u8;
            if xv != zv {
                self.x[idx] ^= mask;
                self.z[idx] ^= mask;
            }
        }
    }

    /// Phase gate `S = diag(1, i)` on qubit `q`.
    pub fn s(&mut self, q: usize) {
        let w = q / 64;
        let mask = 1u64 << (q % 64);
        let shift = q % 64;
        for row in 0..(2 * self.n) {
            let idx = row * self.words + w;
            let xv = (self.x[idx] >> shift) & 1;
            let zv = (self.z[idx] >> shift) & 1;
            self.r[row] ^= (xv & zv) as u8;
            if xv != 0 {
                self.z[idx] ^= mask;
            }
        }
    }

    /// Pauli `Z = diag(1, -1)` gate on qubit `q`.
    pub fn z_gate(&mut self, q: usize) {
        let w = q / 64;
        let shift = q % 64;
        for row in 0..(2 * self.n) {
            let idx = row * self.words + w;
            let xv = (self.x[idx] >> shift) & 1;
            self.r[row] ^= xv as u8;
        }
    }

    /// `S† = diag(1, -i) = Z · S` on qubit `q`.
    pub fn s_dag(&mut self, q: usize) {
        self.s(q);
        self.z_gate(q);
    }

    /// `CNOT` with control `c` and target `t`.
    pub fn cnot(&mut self, c: usize, t: usize) {
        debug_assert!(c != t);
        let wc = c / 64;
        let sc = c % 64;
        let mc = 1u64 << sc;
        let wt = t / 64;
        let st = t % 64;
        let mt = 1u64 << st;
        for row in 0..(2 * self.n) {
            let base = row * self.words;
            let xc = (self.x[base + wc] >> sc) & 1;
            let zc = (self.z[base + wc] >> sc) & 1;
            let xt = (self.x[base + wt] >> st) & 1;
            let zt = (self.z[base + wt] >> st) & 1;
            self.r[row] ^= (xc & zt & (xt ^ zc ^ 1)) as u8;
            if xc != 0 {
                self.x[base + wt] ^= mt;
            }
            if zt != 0 {
                self.z[base + wc] ^= mc;
            }
        }
    }

    /// Controlled-`Z` (`CZ = diag(1, 1, 1, -1)`) on qubits `(a, b)`.
    pub fn cz(&mut self, a: usize, b: usize) {
        debug_assert!(a != b);
        let wa = a / 64;
        let sa = a % 64;
        let ma = 1u64 << sa;
        let wb = b / 64;
        let sb = b % 64;
        let mb = 1u64 << sb;
        for row in 0..(2 * self.n) {
            let base = row * self.words;
            let xa = (self.x[base + wa] >> sa) & 1;
            let za = (self.z[base + wa] >> sa) & 1;
            let xb = (self.x[base + wb] >> sb) & 1;
            let zb = (self.z[base + wb] >> sb) & 1;
            self.r[row] ^= (xa & xb & (za ^ zb)) as u8;
            if xb != 0 {
                self.z[base + wa] ^= ma;
            }
            if xa != 0 {
                self.z[base + wb] ^= mb;
            }
        }
    }

    /// Exact Aaronson–Gottesman projective `Z`-basis measurement of qubit `q`.
    pub fn measure_z(&mut self, q: usize, rng: &mut Rng64) -> bool {
        let mut pivot: Option<usize> = None;
        for p in self.n..(2 * self.n) {
            if self.get_x(p, q) != 0 {
                pivot = Some(p);
                break;
            }
        }

        if let Some(p) = pivot {
            for i in 0..(2 * self.n) {
                if i != p && self.get_x(i, q) != 0 {
                    self.rowsum(i, p);
                }
            }
            // Copy row p to destabilizer p - n
            let dst = p - self.n;
            for w in 0..self.words {
                self.x[dst * self.words + w] = self.x[p * self.words + w];
                self.z[dst * self.words + w] = self.z[p * self.words + w];
            }
            self.r[dst] = self.r[p];
            // Replace row p with ±Z_q
            for w in 0..self.words {
                self.x[p * self.words + w] = 0;
                self.z[p * self.words + w] = 0;
            }
            self.set_z(p, q, 1);
            let outcome = rng.next_bool();
            self.r[p] = if outcome { 1 } else { 0 };
            outcome
        } else {
            let scratch = 2 * self.n;
            for w in 0..self.words {
                self.x[scratch * self.words + w] = 0;
                self.z[scratch * self.words + w] = 0;
            }
            self.r[scratch] = 0;
            for i in 0..self.n {
                if self.get_x(i, q) != 0 {
                    self.rowsum(scratch, i + self.n);
                }
            }
            self.r[scratch] != 0
        }
    }

    /// Measure all `n` qubits sequentially in the computational (`Z`) basis.
    pub fn measure_all_z(&mut self, rng: &mut Rng64) -> Vec<bool> {
        let mut out = Vec::with_capacity(self.n);
        for q in 0..self.n {
            out.push(self.measure_z(q, rng));
        }
        out
    }

    /// Read `(x_bit, z_bit)` of row `row` on qubit `q` (helper for diagnostic tests).
    pub fn row_pauli(&self, row: usize, q: usize) -> (u8, u8) {
        (self.get_x(row, q), self.get_z(row, q))
    }

    /// Read sign bit (`0` for `+`, `1` for `-`) of row `row`.
    pub fn row_sign(&self, row: usize) -> u8 {
        self.r[row]
    }
}

// ---------------------------------------------------------------------------
// Part 3: 2D L × L Hidden Linear Function (2D-HLF) & Depth-6 QNC^0 Sampler
// ---------------------------------------------------------------------------

/// 2D `L × L` Hidden Linear Function (`2D-HLF`) instance `(A, b)`.
///
/// - `diag[r * L + c]` = `A_{v, v}` (`L * L` bits)
/// - `h_edges[r * (L - 1) + c]` = horizontal edge `(r, c) — (r, c + 1)` (`L * (L - 1)` bits)
/// - `v_edges[r * L + c]` = vertical edge `(r, c) — (r + 1, c)` (`(L - 1) * L` bits)
/// - `b[r * L + c]` = linear phase vector `b_v` (`L * L` bits)
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Hlf2DInstance {
    pub l: usize,
    pub diag: Vec<bool>,
    pub h_edges: Vec<bool>,
    pub v_edges: Vec<bool>,
    pub b: Vec<bool>,
}

impl Hlf2DInstance {
    pub fn empty(l: usize) -> Self {
        assert!(l >= 1);
        Self {
            l,
            diag: vec![false; l * l],
            h_edges: vec![false; l * l.saturating_sub(1)],
            v_edges: vec![false; l.saturating_sub(1) * l],
            b: vec![false; l * l],
        }
    }

    pub fn random(l: usize, rng: &mut Rng64) -> Self {
        let mut inst = Self::empty(l);
        for d in &mut inst.diag {
            *d = rng.next_bool();
        }
        for e in &mut inst.h_edges {
            *e = rng.next_bool();
        }
        for e in &mut inst.v_edges {
            *e = rng.next_bool();
        }
        for bi in &mut inst.b {
            *bi = rng.next_bool();
        }
        inst
    }

    #[inline]
    pub fn num_sites(&self) -> usize {
        self.l * self.l
    }

    #[inline]
    pub fn site(&self, r: usize, c: usize) -> usize {
        r * self.l + c
    }

    #[inline]
    pub fn set_h_edge(&mut self, r: usize, c: usize, val: bool) {
        self.h_edges[r * (self.l - 1) + c] = val;
    }

    #[inline]
    pub fn get_h_edge(&self, r: usize, c: usize) -> bool {
        self.h_edges[r * (self.l - 1) + c]
    }

    #[inline]
    pub fn set_v_edge(&mut self, r: usize, c: usize, val: bool) {
        self.v_edges[r * self.l + c] = val;
    }

    #[inline]
    pub fn get_v_edge(&self, r: usize, c: usize) -> bool {
        self.v_edges[r * self.l + c]
    }

    /// Entry `A_{u, v}` of the symmetric `L² × L²` binary matrix.
    pub fn entry(&self, u: usize, v: usize) -> bool {
        if u == v {
            return self.diag[u];
        }
        let (ru, cu) = (u / self.l, u % self.l);
        let (rv, cv) = (v / self.l, v % self.l);
        if ru == rv && cu + 1 == cv {
            self.get_h_edge(ru, cu)
        } else if ru == rv && cv + 1 == cu {
            self.get_h_edge(ru, cv)
        } else if cu == cv && ru + 1 == rv {
            self.get_v_edge(ru, cu)
        } else if cu == cv && rv + 1 == ru {
            self.get_v_edge(rv, cu)
        } else {
            false
        }
    }

    /// Check whether `y ∈ ker_{F_2}(A)` (`A y = 0 mod 2`).
    pub fn in_kernel(&self, y: &[bool]) -> bool {
        let l = self.l;
        assert_eq!(y.len(), l * l);
        for r in 0..l {
            for c in 0..l {
                let u = r * l + c;
                let mut acc = self.diag[u] && y[u];
                if c > 0 && self.get_h_edge(r, c - 1) {
                    acc ^= y[u - 1];
                }
                if c + 1 < l && self.get_h_edge(r, c) {
                    acc ^= y[u + 1];
                }
                if r > 0 && self.get_v_edge(r - 1, c) {
                    acc ^= y[u - l];
                }
                if r + 1 < l && self.get_v_edge(r, c) {
                    acc ^= y[u + l];
                }
                if acc {
                    return false;
                }
            }
        }
        true
    }

    /// Exact mod-4 binary quadratic form
    /// `q(x) = (∑_v A_{vv} x_v + 2 ∑_{u < v} A_{uv} x_u x_v + 2 ∑_v b_v x_v) mod 4`.
    pub fn quad_mod4(&self, x: &[bool]) -> u8 {
        let l = self.l;
        let mut q: usize = 0;
        for u in 0..(l * l) {
            if x[u] {
                if self.diag[u] {
                    q += 1;
                }
                if self.b[u] {
                    q += 2;
                }
            }
        }
        for r in 0..l {
            for c in 0..(l.saturating_sub(1)) {
                if self.get_h_edge(r, c) && x[r * l + c] && x[r * l + c + 1] {
                    q += 2;
                }
            }
        }
        for r in 0..(l.saturating_sub(1)) {
            for c in 0..l {
                if self.get_v_edge(r, c) && x[r * l + c] && x[(r + 1) * l + c] {
                    q += 2;
                }
            }
        }
        (q % 4) as u8
    }

    /// Hidden linear functional `ℓ(y) = (q(y) / 2) mod 2` for `y ∈ ker_{F_2}(A)`.
    pub fn hidden_linear(&self, y: &[bool]) -> bool {
        let q = self.quad_mod4(y);
        debug_assert!(q == 0 || q == 2, "q(y) must be even on ker_F2(A)");
        q == 2
    }

    /// Compute an exact `F_2` basis of `ker_{F_2}(A)` via bit-sliced Gaussian elimination.
    pub fn kernel_basis(&self) -> Vec<Vec<bool>> {
        let n = self.num_sites();
        let words = n.div_ceil(64).max(1);
        let mut rows = vec![vec![0u64; words]; n];
        for r in 0..self.l {
            for c in 0..self.l {
                let u = r * self.l + c;
                if self.diag[u] {
                    rows[u][u / 64] |= 1u64 << (u % 64);
                }
                if c > 0 && self.get_h_edge(r, c - 1) {
                    let v = u - 1;
                    rows[u][v / 64] |= 1u64 << (v % 64);
                }
                if c + 1 < self.l && self.get_h_edge(r, c) {
                    let v = u + 1;
                    rows[u][v / 64] |= 1u64 << (v % 64);
                }
                if r > 0 && self.get_v_edge(r - 1, c) {
                    let v = u - self.l;
                    rows[u][v / 64] |= 1u64 << (v % 64);
                }
                if r + 1 < self.l && self.get_v_edge(r, c) {
                    let v = u + self.l;
                    rows[u][v / 64] |= 1u64 << (v % 64);
                }
            }
        }

        // Reduced row echelon form over F_2
        let mut pivot_row_for_col: Vec<Option<usize>> = vec![None; n];
        let mut r_idx = 0usize;
        for col in 0..n {
            let w = col / 64;
            let bit = 1u64 << (col % 64);
            let mut found = None;
            for candidate in r_idx..n {
                if (rows[candidate][w] & bit) != 0 {
                    found = Some(candidate);
                    break;
                }
            }
            if let Some(piv) = found {
                rows.swap(r_idx, piv);
                for other in 0..n {
                    if other != r_idx && (rows[other][w] & bit) != 0 {
                        for ww in 0..words {
                            rows[other][ww] ^= rows[r_idx][ww];
                        }
                    }
                }
                pivot_row_for_col[col] = Some(r_idx);
                r_idx += 1;
            }
        }

        // Free columns generate the full kernel basis
        let mut basis = Vec::new();
        for free_col in 0..n {
            if pivot_row_for_col[free_col].is_none() {
                let mut vec = vec![false; n];
                vec[free_col] = true;
                for col in 0..n {
                    if let Some(prow) = pivot_row_for_col[col] {
                        let w = free_col / 64;
                        let bit = 1u64 << (free_col % 64);
                        if (rows[prow][w] & bit) != 0 {
                            vec[col] = true;
                        }
                    }
                }
                debug_assert!(self.in_kernel(&vec));
                basis.push(vec);
            }
        }
        basis
    }

    /// Check whether `z ∈ {0, 1}^{L²}` satisfies `z · y == ℓ(y)` for every `y ∈ ker_{F_2}(A)`
    /// (verified against the full `F_2` kernel basis).
    pub fn verifies_solution(&self, z: &[bool]) -> bool {
        let basis = self.kernel_basis();
        self.verifies_solution_with_basis(z, &basis)
    }

    /// Fast verification against a precomputed `F_2` kernel basis.
    pub fn verifies_solution_with_basis(&self, z: &[bool], basis: &[Vec<bool>]) -> bool {
        for y in basis {
            if f2_dot(z, y) != self.hidden_linear(y) {
                return false;
            }
        }
        true
    }

    /// Execute the explicit **depth-6** 2D nearest-neighbor Clifford `QNC^0` circuit:
    /// - Layer 1: `H` then `S^{A_{vv}} Z^{b_v}` on all `L²` qubits
    /// - Layer 2: Horizontal-even nearest-neighbor `CZ` matching (`c % 2 == 0`)
    /// - Layer 3: Horizontal-odd nearest-neighbor `CZ` matching  (`c % 2 == 1`)
    /// - Layer 4: Vertical-even nearest-neighbor `CZ` matching   (`r % 2 == 0`)
    /// - Layer 5: Vertical-odd nearest-neighbor `CZ` matching    (`r % 2 == 1`)
    /// - Layer 6: `H` on all `L²` qubits, followed by computational-basis measurement.
    pub fn sample_depth6_qnc0(&self, rng: &mut Rng64) -> Vec<bool> {
        let l = self.l;
        let n = l * l;
        let mut tab = StabilizerTableau::new(n);

        // Layer 1: single-qubit S^{A_{vv}} Z^{b_v} H
        for u in 0..n {
            tab.h(u);
            if self.diag[u] {
                tab.s(u);
            }
            if self.b[u] {
                tab.z_gate(u);
            }
        }

        // Layer 2: horizontal even CZ matching
        for r in 0..l {
            let mut c = 0;
            while c + 1 < l {
                if self.get_h_edge(r, c) {
                    tab.cz(r * l + c, r * l + c + 1);
                }
                c += 2;
            }
        }
        // Layer 3: horizontal odd CZ matching
        for r in 0..l {
            let mut c = 1;
            while c + 1 < l {
                if self.get_h_edge(r, c) {
                    tab.cz(r * l + c, r * l + c + 1);
                }
                c += 2;
            }
        }
        // Layer 4: vertical even CZ matching
        for c in 0..l {
            let mut r = 0;
            while r + 1 < l {
                if self.get_v_edge(r, c) {
                    tab.cz(r * l + c, (r + 1) * l + c);
                }
                r += 2;
            }
        }
        // Layer 5: vertical odd CZ matching
        for c in 0..l {
            let mut r = 1;
            while r + 1 < l {
                if self.get_v_edge(r, c) {
                    tab.cz(r * l + c, (r + 1) * l + c);
                }
                r += 2;
            }
        }

        // Layer 6: final Hadamard layer + Z-basis readout
        for u in 0..n {
            tab.h(u);
        }
        tab.measure_all_z(rng)
    }
}

/// Exact `F_2` inner product `u · v mod 2`.
#[inline]
pub fn f2_dot(u: &[bool], v: &[bool]) -> bool {
    debug_assert_eq!(u.len(), v.len());
    let mut acc = false;
    for (&a, &b) in u.iter().zip(v.iter()) {
        acc ^= a && b;
    }
    acc
}

// ---------------------------------------------------------------------------
// Part 4: 3-Quadrant Subdivided-Star Embedding & Constructive NC^0 Refuter
// ---------------------------------------------------------------------------

/// Side length `L = 4m + 1` of the 3-quadrant subdivided-star grid (`PvPCore.starL`).
#[inline]
pub const fn star_grid_l(m: usize) -> usize {
    4 * m + 1
}

/// Center `(2m, 2m)` of the 3-quadrant subdivided star.
#[inline]
pub const fn star_center(m: usize) -> (usize, usize) {
    (2 * m, 2 * m)
}

#[inline]
pub const fn leaf0_coord(_m: usize, q0: (usize, usize)) -> (usize, usize) {
    (2 * q0.0, 2 * q0.1)
}

#[inline]
pub const fn leaf1_coord(m: usize, q1: (usize, usize)) -> (usize, usize) {
    (2 * q1.0, 2 * m + 2 + 2 * q1.1)
}

#[inline]
pub const fn leaf2_coord(m: usize, q2: (usize, usize)) -> (usize, usize) {
    (2 * m + 2 + 2 * q2.0, 2 * m + 2 + 2 * q2.1)
}

/// List of all sites on Arm 0 (excluding center).
pub fn arm0_sites(m: usize, q0: (usize, usize)) -> Vec<(usize, usize)> {
    let mut pts = Vec::with_capacity(4 * m);
    for c in (2 * q0.1)..(2 * m) {
        pts.push((2 * m, c));
    }
    for r in (2 * q0.0)..(2 * m) {
        pts.push((r, 2 * q0.1));
    }
    pts
}

/// List of all sites on Arm 1 (excluding center).
pub fn arm1_sites(m: usize, q1: (usize, usize)) -> Vec<(usize, usize)> {
    let mut pts = Vec::with_capacity(4 * m);
    let c1 = 2 * m + 2 + 2 * q1.1;
    for c in (2 * m + 1)..=c1 {
        pts.push((2 * m, c));
    }
    for r in (2 * q1.0)..(2 * m) {
        pts.push((r, c1));
    }
    pts
}

/// List of all sites on Arm 2 (excluding center).
pub fn arm2_sites(m: usize, q2: (usize, usize)) -> Vec<(usize, usize)> {
    let mut pts = Vec::with_capacity(4 * m);
    let r2 = 2 * m + 2 + 2 * q2.0;
    let c2 = 2 * m + 2 + 2 * q2.1;
    for r in (2 * m + 1)..=r2 {
        pts.push((r, 2 * m));
    }
    for c in (2 * m + 1)..=c2 {
        pts.push((r2, c));
    }
    pts
}

/// Construct the exact 3-quadrant subdivided-star `2D-HLF` instance on `(4m + 1) × (4m + 1)`
/// matching `PvPCore.star3HLF`.
pub fn star3_hlf_instance(
    m: usize,
    q0: (usize, usize),
    q1: (usize, usize),
    q2: (usize, usize),
    x0: bool,
    x1: bool,
    x2: bool,
) -> Hlf2DInstance {
    let l = star_grid_l(m);
    let mut inst = Hlf2DInstance::empty(l);
    let (r0, c0) = leaf0_coord(m, q0);
    let (r1, c1) = leaf1_coord(m, q1);
    let (r2, c2) = leaf2_coord(m, q2);

    let s0 = inst.site(r0, c0);
    let s1 = inst.site(r1, c1);
    let s2 = inst.site(r2, c2);
    inst.diag[s0] = x0;
    inst.diag[s1] = x1;
    inst.diag[s2] = x2;

    // Horizontal segments
    for c in c0..(2 * m) {
        inst.set_h_edge(2 * m, c, true);
    }
    for c in (2 * m)..c1 {
        inst.set_h_edge(2 * m, c, true);
    }
    for c in (2 * m)..c2 {
        inst.set_h_edge(r2, c, true);
    }
    // Vertical segments
    for r in r0..(2 * m) {
        inst.set_v_edge(r, c0, true);
    }
    for r in r1..(2 * m) {
        inst.set_v_edge(r, c1, true);
    }
    for r in (2 * m)..r2 {
        inst.set_v_edge(r, 2 * m, true);
    }
    inst
}

/// Construct the exact kernel vector `y*(x0, x1, x2)` matching `PvPCore.star3Kernel`.
pub fn star3_kernel_vector(
    m: usize,
    q0: (usize, usize),
    q1: (usize, usize),
    q2: (usize, usize),
    x0: bool,
    x1: bool,
    x2: bool,
) -> Vec<bool> {
    let l = star_grid_l(m);
    let mut y = vec![false; l * l];
    let (rc, cc) = star_center(m);
    y[rc * l + cc] = true;
    for (r, c) in arm0_sites(m, q0) {
        y[r * l + c] = if (r + c) % 2 == 1 { x0 } else { true };
    }
    for (r, c) in arm1_sites(m, q1) {
        y[r * l + c] = if (r + c) % 2 == 1 { x1 } else { true };
    }
    for (r, c) in arm2_sites(m, q2) {
        y[r * l + c] = if (r + c) % 2 == 1 { x2 } else { true };
    }
    y
}

/// Input wire identifier for a classical `NC^0` circuit over `2D-HLF`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Grid2DInputWire {
    Diag(usize),
    HEdge(usize),
    VEdge(usize),
    Lin(usize),
}

/// Arbitrary 2-input Boolean truth-table gate (`0..16`), unary gate, or wire leaf.
#[derive(Clone, Debug)]
pub enum BoolGateTree {
    Const(bool),
    Input(Grid2DInputWire),
    /// Binary gate specified by 4-bit truth table `tt`: output = `(tt >> (2*a + b)) & 1`.
    Binary {
        tt: u8,
        left: Box<BoolGateTree>,
        right: Box<BoolGateTree>,
    },
}

impl BoolGateTree {
    pub fn depth(&self) -> usize {
        match self {
            Self::Const(_) | Self::Input(_) => 0,
            Self::Binary { left, right, .. } => 1 + left.depth().max(right.depth()),
        }
    }

    pub fn eval(&self, inst: &Hlf2DInstance) -> bool {
        match self {
            Self::Const(b) => *b,
            Self::Input(Grid2DInputWire::Diag(u)) => inst.diag[*u],
            Self::Input(Grid2DInputWire::HEdge(e)) => inst.h_edges[*e],
            Self::Input(Grid2DInputWire::VEdge(e)) => inst.v_edges[*e],
            Self::Input(Grid2DInputWire::Lin(u)) => inst.b[*u],
            Self::Binary { tt, left, right } => {
                let a = usize::from(left.eval(inst));
                let b = usize::from(right.eval(inst));
                ((*tt >> (2 * a + b)) & 1) == 1
            }
        }
    }

    pub fn collect_diag_cone(&self, out: &mut Vec<usize>) {
        match self {
            Self::Const(_) => {}
            Self::Input(Grid2DInputWire::Diag(u)) => {
                if !out.contains(u) {
                    out.push(*u);
                }
            }
            Self::Input(_) => {}
            Self::Binary { left, right, .. } => {
                left.collect_diag_cone(out);
                right.collect_diag_cone(out);
            }
        }
    }

    /// Generate a random (possibly long-range non-geometric) depth-`d` gate tree.
    pub fn random_nongeometric(l: usize, depth: usize, rng: &mut Rng64) -> Self {
        if depth == 0 {
            let kind = rng.gen_range(4);
            let n = l * l;
            let nh = l * l.saturating_sub(1);
            let nv = l.saturating_sub(1) * l;
            match kind {
                0 | 1 => Self::Input(Grid2DInputWire::Diag(rng.gen_range(n))),
                2 if nh > 0 => Self::Input(Grid2DInputWire::HEdge(rng.gen_range(nh))),
                3 if nv > 0 => Self::Input(Grid2DInputWire::VEdge(rng.gen_range(nv))),
                _ => Self::Const(rng.next_bool()),
            }
        } else {
            let tt = (rng.next_u64() & 0xF) as u8;
            let left = Self::random_nongeometric(l, depth - 1, rng);
            let right = Self::random_nongeometric(l, depth - 1, rng);
            Self::Binary {
                tt,
                left: Box::new(left),
                right: Box::new(right),
            }
        }
    }
}

/// Concrete fan-in-2 depth-`d` classical `NC^0` circuit mapping `2D-HLF` instances on `L × L`
/// to `L²` output bits.
#[derive(Clone, Debug)]
pub struct Nc0GridCircuit {
    pub l: usize,
    pub depth: usize,
    pub outputs: Vec<BoolGateTree>,
    pub diag_cones: Vec<Vec<usize>>,
}

impl Nc0GridCircuit {
    pub fn new(l: usize, depth: usize, outputs: Vec<BoolGateTree>) -> Self {
        assert_eq!(outputs.len(), l * l);
        let mut diag_cones = Vec::with_capacity(l * l);
        for g in &outputs {
            assert!(g.depth() <= depth);
            let mut cone = Vec::new();
            g.collect_diag_cone(&mut cone);
            assert!(cone.len() <= (1usize << depth));
            diag_cones.push(cone);
        }
        Self {
            l,
            depth,
            outputs,
            diag_cones,
        }
    }

    /// Generate a random non-geometric depth-`d` `NC^0` circuit on the `L × L` grid.
    pub fn random_nongeometric(l: usize, depth: usize, rng: &mut Rng64) -> Self {
        let n = l * l;
        let mut outputs = Vec::with_capacity(n);
        for _ in 0..n {
            outputs.push(BoolGateTree::random_nongeometric(l, depth, rng));
        }
        Self::new(l, depth, outputs)
    }

    pub fn eval(&self, inst: &Hlf2DInstance) -> Vec<bool> {
        assert_eq!(inst.l, self.l);
        self.outputs.iter().map(|g| g.eval(inst)).collect()
    }

    /// Check `PvPCore.isCleanTriple`: center cone avoids all 3 leaves, and every Arm `k` cone
    /// avoids both foreign leaves `leaf_j` (`j ≠ k`).
    pub fn is_clean_triple(
        &self,
        m: usize,
        q0: (usize, usize),
        q1: (usize, usize),
        q2: (usize, usize),
    ) -> bool {
        let l = star_grid_l(m);
        assert_eq!(self.l, l);
        let idx = |(r, c): (usize, usize)| r * l + c;
        let c_idx = idx(star_center(m));
        let u0 = idx(leaf0_coord(m, q0));
        let u1 = idx(leaf1_coord(m, q1));
        let u2 = idx(leaf2_coord(m, q2));

        let cc = &self.diag_cones[c_idx];
        if cc.contains(&u0) || cc.contains(&u1) || cc.contains(&u2) {
            return false;
        }
        for w in arm0_sites(m, q0) {
            let cw = &self.diag_cones[idx(w)];
            if cw.contains(&u1) || cw.contains(&u2) {
                return false;
            }
        }
        for w in arm1_sites(m, q1) {
            let cw = &self.diag_cones[idx(w)];
            if cw.contains(&u0) || cw.contains(&u2) {
                return false;
            }
        }
        for w in arm2_sites(m, q2) {
            let cw = &self.diag_cones[idx(w)];
            if cw.contains(&u0) || cw.contains(&u1) {
                return false;
            }
        }
        true
    }
}

/// Constructive witness refuting a classical `NC^0` circuit on `2D-HLF` while certifying
/// exact `QNC^0` satisfaction on the identical failing instance.
#[derive(Clone, Debug)]
pub struct RefutationWitness {
    pub m: usize,
    pub q0: (usize, usize),
    pub q1: (usize, usize),
    pub q2: (usize, usize),
    pub failing_ghz_input: (bool, bool, bool),
    pub classical_wins_out_of_4: usize,
    pub classical_dot: bool,
    pub target_linear: bool,
    pub quantum_verifies: bool,
    pub induced_local_strategy: [(bool, bool); 3],
}

/// Locate a clean 3-quadrant star triple `(q0, q1, q2)` for `circuit` on `(4m + 1) × (4m + 1)`
/// and constructively exhibit an exact failing valid `2D-HLF` instance.
pub fn find_clean_triple_and_refute(
    circuit: &Nc0GridCircuit,
    m: usize,
    rng: &mut Rng64,
) -> Option<RefutationWitness> {
    let l = star_grid_l(m);
    assert_eq!(circuit.l, l);
    let idx = |(r, c): (usize, usize)| r * l + c;
    let c_idx = idx(star_center(m));

    // Pre-filter candidates avoiding center cone (fast O(m^2))
    let mut cand0 = Vec::new();
    let mut cand1 = Vec::new();
    let mut cand2 = Vec::new();
    for a in 0..m {
        for b in 0..m {
            let q = (a, b);
            if !circuit.diag_cones[c_idx].contains(&idx(leaf0_coord(m, q))) {
                cand0.push(q);
            }
            if !circuit.diag_cones[c_idx].contains(&idx(leaf1_coord(m, q))) {
                cand1.push(q);
            }
            if !circuit.diag_cones[c_idx].contains(&idx(leaf2_coord(m, q))) {
                cand2.push(q);
            }
        }
    }

    // Search for a clean triple (usually found on the very first few iterations!)
    let mut found = None;
    'outer: for &q0 in &cand0 {
        for &q1 in &cand1 {
            // Early prune: check arm0 vs u1 and arm1 vs u0 before scanning q2
            let u0 = idx(leaf0_coord(m, q0));
            let u1 = idx(leaf1_coord(m, q1));
            if arm0_sites(m, q0)
                .iter()
                .any(|&w| circuit.diag_cones[idx(w)].contains(&u1))
            {
                continue;
            }
            if arm1_sites(m, q1)
                .iter()
                .any(|&w| circuit.diag_cones[idx(w)].contains(&u0))
            {
                continue;
            }
            for &q2 in &cand2 {
                if circuit.is_clean_triple(m, q0, q1, q2) {
                    found = Some((q0, q1, q2));
                    break 'outer;
                }
            }
        }
    }

    let (q0, q1, q2) = found?;

    // Extract the induced local GHZ strategy (f0, f1, f2) exactly as in PvPCore.clean_triple_local_ghz_decomp
    let z_000 = circuit.eval(&star3_hlf_instance(m, q0, q1, q2, false, false, false));
    let z_100 = circuit.eval(&star3_hlf_instance(m, q0, q1, q2, true, false, false));
    let z_010 = circuit.eval(&star3_hlf_instance(m, q0, q1, q2, false, true, false));
    let z_001 = circuit.eval(&star3_hlf_instance(m, q0, q1, q2, false, false, true));

    let eval_f0 = |x0: bool| -> bool {
        let z = if x0 { &z_100 } else { &z_000 };
        let mut acc = z_000[c_idx];
        for (r, c) in arm0_sites(m, q0) {
            let coef = if (r + c) % 2 == 1 { x0 } else { true };
            acc ^= z[r * l + c] && coef;
        }
        acc
    };
    let eval_f1 = |x1: bool| -> bool {
        let z = if x1 { &z_010 } else { &z_000 };
        let mut acc = false;
        for (r, c) in arm1_sites(m, q1) {
            let coef = if (r + c) % 2 == 1 { x1 } else { true };
            acc ^= z[r * l + c] && coef;
        }
        acc
    };
    let eval_f2 = |x2: bool| -> bool {
        let z = if x2 { &z_001 } else { &z_000 };
        let mut acc = false;
        for (r, c) in arm2_sites(m, q2) {
            let coef = if (r + c) % 2 == 1 { x2 } else { true };
            acc ^= z[r * l + c] && coef;
        }
        acc
    };
    let local = [
        (eval_f0(false), eval_f0(true)),
        (eval_f1(false), eval_f1(true)),
        (eval_f2(false), eval_f2(true)),
    ];

    let mut wins = 0usize;
    let mut failing: Option<((bool, bool, bool), bool, bool, bool)> = None;

    for &(x0, x1, x2) in &GHZ_VALID_INPUTS {
        let inst = star3_hlf_instance(m, q0, q1, q2, x0, x1, x2);
        let y = star3_kernel_vector(m, q0, q1, q2, x0, x1, x2);
        debug_assert!(inst.in_kernel(&y));
        let target = inst.hidden_linear(&y);
        debug_assert_eq!(target, x0 || x1 || x2);

        let z_cl = circuit.eval(&inst);
        let dot_cl = f2_dot(&z_cl, &y);
        let local_xor =
            (if x0 { local[0].1 } else { local[0].0 })
                ^ (if x1 { local[1].1 } else { local[1].0 })
                ^ (if x2 { local[2].1 } else { local[2].0 });
        debug_assert_eq!(dot_cl, local_xor, "clean triple must split locally");

        if dot_cl == target {
            wins += 1;
        } else if failing.is_none() {
            let z_q = inst.sample_depth6_qnc0(rng);
            let q_ok = f2_dot(&z_q, &y) == target && inst.verifies_solution(&z_q);
            failing = Some(((x0, x1, x2), dot_cl, target, q_ok));
        }
    }

    let (failing_ghz_input, classical_dot, target_linear, quantum_verifies) = failing?;
    Some(RefutationWitness {
        m,
        q0,
        q1,
        q2,
        failing_ghz_input,
        classical_wins_out_of_4: wins,
        classical_dot,
        target_linear,
        quantum_verifies,
        induced_local_strategy: local,
    })
}

/// Constructively find an axis-aligned rectangle `(r1, r2, c1, c2)` on an `L × L` grid whose
/// three active corners `A = (r1, c1), B = (r1, c2), C = (r2, c1)` have **zero** pairwise
/// co-occurrence in ANY output light cone of `circuit` (the BGK `O(N K^2) < Θ(N^2)` pair-spread
/// witness for `L > 2 K + 1`).
pub fn find_noninteracting_rectangle(
    circuit: &Nc0GridCircuit,
) -> Option<((usize, usize), (usize, usize), (usize, usize))> {
    let l = circuit.l;
    let n = l * l;
    let mut cooccurs = vec![false; n * n];
    for cone in &circuit.diag_cones {
        for (i, &u) in cone.iter().enumerate() {
            for &v in &cone[(i + 1)..] {
                cooccurs[u * n + v] = true;
                cooccurs[v * n + u] = true;
            }
        }
    }
    for r1 in 0..l {
        for r2 in (r1 + 1)..l {
            for c1 in 0..l {
                for c2 in (c1 + 1)..l {
                    let a = r1 * l + c1;
                    let b = r1 * l + c2;
                    let c = r2 * l + c1;
                    if !cooccurs[a * n + b] && !cooccurs[a * n + c] && !cooccurs[b * n + c] {
                        return Some(((r1, c1), (r1, c2), (r2, c1)));
                    }
                }
            }
        }
    }
    None
}
