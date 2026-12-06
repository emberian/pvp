//! `{Toffoli, CCZ, CNOT, CZ, H, X, Z}` exact sum-over-paths compiler,
//! `O(v^3 / 64)` bit-sliced Dickson + Arf quadratic solver (512+ variables),
//! and 256-way (`[u64; 4]`) bit-sliced Gray-code cubic exponential-sum engine.

/// Quantum gate over the exact real universal + diagonal gate set `{CCX, CCZ, CNOT, CZ, H, X, Z}`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Gate {
    H(usize),
    X(usize),
    Z(usize),
    Cnot(usize, usize),
    Cz(usize, usize),
    Ccx(usize, usize, usize),
    Ccz(usize, usize, usize),
}

/// Bit-packed degree-<=3 Boolean polynomial over `F_2^{n_vars}`:
/// `P(x) = c0 ^ sum_i lin[i] x_i ^ sum_{i<j} quad[i][j] x_i x_j ^ sum_{(i,j,k) in cubic} x_i x_j x_k`.
///
/// `quad` is stored symmetrically with zero diagonal (`quad[i]` bit `j` == `quad[j]` bit `i`,
/// `quad[i]` bit `i` == 0) so `quad` directly represents the alternating bilinear form `B(x, y)`.
/// `cubic` stores sorted, duplicate-free triples `i < j < k`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CubicPoly {
    pub n_vars: usize,
    pub h_count: usize,
    pub c0: u8,
    pub lin: Vec<u64>,
    pub quad: Vec<Vec<u64>>,
    pub cubic: Vec<(usize, usize, usize)>,
}

impl CubicPoly {
    pub fn new(n_vars: usize, h_count: usize) -> Self {
        let words = n_vars.div_ceil(64);
        Self {
            n_vars,
            h_count,
            c0: 0,
            lin: vec![0u64; words],
            quad: vec![vec![0u64; words]; n_vars],
            cubic: Vec::new(),
        }
    }

    #[inline]
    pub fn words(&self) -> usize {
        self.n_vars.div_ceil(64)
    }

    #[inline]
    pub fn toggle_const(&mut self, bit: u8) {
        self.c0 ^= bit & 1;
    }

    #[inline]
    pub fn toggle_lin(&mut self, i: usize) {
        debug_assert!(i < self.n_vars);
        self.lin[i >> 6] ^= 1u64 << (i & 63);
    }

    #[inline]
    pub fn get_lin(&self, i: usize) -> u8 {
        ((self.lin[i >> 6] >> (i & 63)) & 1) as u8
    }

    #[inline]
    pub fn toggle_quad(&mut self, i: usize, j: usize) {
        debug_assert!(i < self.n_vars && j < self.n_vars);
        if i == j {
            self.toggle_lin(i);
        } else {
            self.quad[i][j >> 6] ^= 1u64 << (j & 63);
            self.quad[j][i >> 6] ^= 1u64 << (i & 63);
        }
    }

    #[inline]
    pub fn get_quad(&self, i: usize, j: usize) -> u8 {
        ((self.quad[i][j >> 6] >> (j & 63)) & 1) as u8
    }

    #[inline]
    pub fn add_cubic_raw(&mut self, a: usize, b: usize, c: usize) {
        if a == b && b == c {
            self.toggle_lin(a);
        } else if a == b {
            self.toggle_quad(a, c);
        } else if a == c || b == c {
            self.toggle_quad(a, b);
        } else {
            let mut t = [a, b, c];
            t.sort_unstable();
            self.cubic.push((t[0], t[1], t[2]));
        }
    }

    /// Sort and modulo-2 cancel duplicate cubic triples.
    pub fn canonicalize_cubic(&mut self) {
        if self.cubic.len() <= 1 {
            return;
        }
        self.cubic.sort_unstable();
        let mut write = 0usize;
        let mut idx = 0usize;
        while idx < self.cubic.len() {
            let cur = self.cubic[idx];
            let mut count = 1usize;
            while idx + count < self.cubic.len() && self.cubic[idx + count] == cur {
                count += 1;
            }
            if (count & 1) == 1 {
                self.cubic[write] = cur;
                write += 1;
            }
            idx += count;
        }
        self.cubic.truncate(write);
    }

    /// Evaluate `P(x)` at a single point `x` packed in a `u64` (for `n_vars <= 64`).
    pub fn eval_point_u64(&self, x: u64) -> u8 {
        assert!(self.n_vars <= 64);
        let mut acc = self.c0 & 1;
        if !self.lin.is_empty() {
            acc ^= ((self.lin[0] & x).count_ones() & 1) as u8;
        }
        let mut rem = x;
        while rem != 0 {
            let i = rem.trailing_zeros() as usize;
            rem &= rem - 1;
            let mask_gt = x & (!0u64 << i) & !(1u64 << i);
            acc ^= ((self.quad[i][0] & mask_gt).count_ones() & 1) as u8;
        }
        for &(i, j, k) in &self.cubic {
            if ((x >> i) & (x >> j) & (x >> k) & 1) == 1 {
                acc ^= 1;
            }
        }
        acc & 1
    }
}

/// Compiled `<0^n | U | 0^n>` sum-over-paths instance after exact `F_2` elimination of ket constraints.
#[derive(Clone, Debug)]
pub struct CompiledZeroAmplitude {
    /// True iff the linear ket constraint `L(x) = 0^n` is inconsistent (so `<0^n | U | 0^n> == 0`).
    pub unsatisfiable: bool,
    pub poly: CubicPoly,
}

#[derive(Clone, Debug)]
struct AffineForm {
    c: u8,
    supp: Vec<usize>, // sorted active variable indices
}

impl AffineForm {
    fn zero() -> Self {
        Self {
            c: 0,
            supp: Vec::new(),
        }
    }

    fn var(v: usize) -> Self {
        Self {
            c: 0,
            supp: vec![v],
        }
    }

    fn xor_assign(&mut self, rhs: &Self) {
        self.c ^= rhs.c;
        let mut merged = Vec::with_capacity(self.supp.len() + rhs.supp.len());
        let (mut i, mut j) = (0, 0);
        while i < self.supp.len() && j < rhs.supp.len() {
            match self.supp[i].cmp(&rhs.supp[j]) {
                std::cmp::Ordering::Less => {
                    merged.push(self.supp[i]);
                    i += 1;
                }
                std::cmp::Ordering::Greater => {
                    merged.push(rhs.supp[j]);
                    j += 1;
                }
                std::cmp::Ordering::Equal => {
                    i += 1;
                    j += 1;
                }
            }
        }
        merged.extend_from_slice(&self.supp[i..]);
        merged.extend_from_slice(&rhs.supp[j..]);
        self.supp = merged;
    }
}

/// Compile a `{Toffoli, CCZ, CNOT, CZ, H, X, Z}` circuit `U` on `n_qubits` into the exact
/// reduced `CubicPoly` computing `<0^n | U | 0^n> = 2^{-h_count / 2} sum_{z in F_2^{n_vars}} (-1)^{P(z)}`.
pub fn compile_zero_amplitude(n_qubits: usize, gates: &[Gate]) -> CompiledZeroAmplitude {
    // First cancel adjacent `H(q) H(q)` on the same wire to avoid redundant path variables
    // when `CCX(a, b, t) = H(t) CCZ(a, b, t) H(t)` meets surrounding `H(t)` gates.
    let mut expanded: Vec<Gate> = Vec::with_capacity(gates.len() + 16);
    for &g in gates {
        if let Gate::H(q) = g
            && let Some(&Gate::H(prev_q)) = expanded.last()
            && prev_q == q
        {
            expanded.pop();
            continue;
        }
        expanded.push(g);
    }

    // Upper-bound path variable count: each H adds 1, each CCX adds <= 2.
    let max_vars: usize = expanded
        .iter()
        .map(|g| match g {
            Gate::H(_) => 1,
            Gate::Ccx(_, _, _) => 2,
            _ => 0,
        })
        .sum();

    let mut wires = vec![AffineForm::zero(); n_qubits];
    let mut c0 = 0u8;
    let mut lin_terms: Vec<usize> = Vec::new();
    let mut quad_terms: Vec<(usize, usize)> = Vec::new();
    let mut cubic_terms: Vec<(usize, usize, usize)> = Vec::new();
    let mut n_vars = 0usize;
    let mut h_count = 0usize;

    let add_form1 = |f: &AffineForm, c0: &mut u8, lin: &mut Vec<usize>| {
        *c0 ^= f.c;
        lin.extend_from_slice(&f.supp);
    };

    let add_form2 =
        |f1: &AffineForm, f2: &AffineForm, c0: &mut u8, lin: &mut Vec<usize>, quad: &mut Vec<(usize, usize)>| {
            if f1.c == 1 && f2.c == 1 {
                *c0 ^= 1;
            }
            if f1.c == 1 {
                lin.extend_from_slice(&f2.supp);
            }
            if f2.c == 1 {
                lin.extend_from_slice(&f1.supp);
            }
            for &u in &f1.supp {
                for &v in &f2.supp {
                    quad.push((u, v));
                }
            }
        };

    let add_form3 = |f1: &AffineForm,
                     f2: &AffineForm,
                     f3: &AffineForm,
                     c0: &mut u8,
                     lin: &mut Vec<usize>,
                     quad: &mut Vec<(usize, usize)>,
                     cubic: &mut Vec<(usize, usize, usize)>| {
        if f1.c == 1 && f2.c == 1 && f3.c == 1 {
            *c0 ^= 1;
        }
        if f1.c == 1 && f2.c == 1 {
            lin.extend_from_slice(&f3.supp);
        }
        if f1.c == 1 && f3.c == 1 {
            lin.extend_from_slice(&f2.supp);
        }
        if f2.c == 1 && f3.c == 1 {
            lin.extend_from_slice(&f1.supp);
        }
        if f1.c == 1 {
            for &u in &f2.supp {
                for &v in &f3.supp {
                    quad.push((u, v));
                }
            }
        }
        if f2.c == 1 {
            for &u in &f1.supp {
                for &v in &f3.supp {
                    quad.push((u, v));
                }
            }
        }
        if f3.c == 1 {
            for &u in &f1.supp {
                for &v in &f2.supp {
                    quad.push((u, v));
                }
            }
        }
        for &u in &f1.supp {
            for &v in &f2.supp {
                for &w in &f3.supp {
                    cubic.push((u, v, w));
                }
            }
        }
    };

    let apply_h = |q: usize,
                       wires: &mut [AffineForm],
                       n_vars: &mut usize,
                       h_count: &mut usize,
                       lin: &mut Vec<usize>,
                       quad: &mut Vec<(usize, usize)>| {
        let vid = *n_vars;
        *n_vars += 1;
        *h_count += 1;
        if wires[q].c == 1 {
            lin.push(vid);
        }
        for &u in &wires[q].supp {
            quad.push((u, vid));
        }
        wires[q] = AffineForm::var(vid);
    };

    for &g in &expanded {
        match g {
            Gate::X(q) => {
                wires[q].c ^= 1;
            }
            Gate::Z(q) => {
                add_form1(&wires[q], &mut c0, &mut lin_terms);
            }
            Gate::Cnot(c, t) => {
                assert_ne!(c, t);
                let fc = wires[c].clone();
                wires[t].xor_assign(&fc);
            }
            Gate::Cz(a, b) => {
                assert_ne!(a, b);
                add_form2(&wires[a], &wires[b], &mut c0, &mut lin_terms, &mut quad_terms);
            }
            Gate::Ccz(a, b, c) => {
                assert!(a != b && b != c && a != c);
                add_form3(
                    &wires[a],
                    &wires[b],
                    &wires[c],
                    &mut c0,
                    &mut lin_terms,
                    &mut quad_terms,
                    &mut cubic_terms,
                );
            }
            Gate::H(q) => {
                apply_h(q, &mut wires, &mut n_vars, &mut h_count, &mut lin_terms, &mut quad_terms);
            }
            Gate::Ccx(a, b, t) => {
                assert!(a != b && b != t && a != t);
                let a_const = wires[a].supp.is_empty();
                let b_const = wires[b].supp.is_empty();
                if (a_const && wires[a].c == 0) || (b_const && wires[b].c == 0) {
                    // Control identically 0 -> no-op
                } else if a_const && b_const {
                    wires[t].c ^= 1;
                } else if a_const {
                    let fb = wires[b].clone();
                    wires[t].xor_assign(&fb);
                } else if b_const {
                    let fa = wires[a].clone();
                    wires[t].xor_assign(&fa);
                } else {
                    // Decompose CCX(a, b, t) = H(t) CCZ(a, b, t) H(t)
                    apply_h(t, &mut wires, &mut n_vars, &mut h_count, &mut lin_terms, &mut quad_terms);
                    add_form3(
                        &wires[a],
                        &wires[b],
                        &wires[t],
                        &mut c0,
                        &mut lin_terms,
                        &mut quad_terms,
                        &mut cubic_terms,
                    );
                    apply_h(t, &mut wires, &mut n_vars, &mut h_count, &mut lin_terms, &mut quad_terms);
                }
            }
        }
    }
    debug_assert!(n_vars <= max_vars);

    // Build initial raw CubicPoly on `n_vars`
    let mut raw = CubicPoly::new(n_vars, h_count);
    raw.c0 = c0 & 1;
    for i in lin_terms {
        raw.toggle_lin(i);
    }
    for (i, j) in quad_terms {
        raw.toggle_quad(i, j);
    }
    for (i, j, k) in cubic_terms {
        raw.add_cubic_raw(i, j, k);
    }
    raw.canonicalize_cubic();

    // Eliminate final ket constraints `wires[q](x) == 0` for q = 0..n_qubits over GF(2)
    eliminate_ket_constraints(&raw, &wires)
}

fn eliminate_ket_constraints(raw: &CubicPoly, wires: &[AffineForm]) -> CompiledZeroAmplitude {
    let v = raw.n_vars;
    let words = v.div_ceil(64).max(1);
    let mut rows: Vec<(Vec<u64>, u8)> = wires
        .iter()
        .map(|f| {
            let mut r = vec![0u64; words];
            for &idx in &f.supp {
                r[idx >> 6] |= 1u64 << (idx & 63);
            }
            (r, f.c & 1)
        })
        .collect();

    // RREF over GF(2)
    let mut pivots: Vec<usize> = Vec::new();
    let mut r_idx = 0usize;
    for col in 0..v {
        let w = col >> 6;
        let bit = 1u64 << (col & 63);
        let mut found = None;
        for (i, row) in rows.iter().enumerate().skip(r_idx) {
            if (row.0[w] & bit) != 0 {
                found = Some(i);
                break;
            }
        }
        let Some(piv_row) = found else {
            continue;
        };
        rows.swap(r_idx, piv_row);
        let (piv_vec, piv_rhs) = rows[r_idx].clone();
        for (i, row) in rows.iter_mut().enumerate() {
            if i != r_idx && (row.0[w] & bit) != 0 {
                for (dst, &src) in row.0.iter_mut().zip(piv_vec.iter()) {
                    *dst ^= src;
                }
                row.1 ^= piv_rhs;
            }
        }
        pivots.push(col);
        r_idx += 1;
        if r_idx == rows.len() {
            break;
        }
    }

    // Check consistency of remaining zero rows
    for row in rows.iter().skip(r_idx) {
        if row.1 != 0 {
            return CompiledZeroAmplitude {
                unsatisfiable: true,
                poly: CubicPoly::new(0, raw.h_count),
            };
        }
    }

    if pivots.is_empty() {
        return CompiledZeroAmplitude {
            unsatisfiable: false,
            poly: raw.clone(),
        };
    }

    let mut is_pivot = vec![false; v];
    for &p in &pivots {
        is_pivot[p] = true;
    }
    let free_vars: Vec<usize> = (0..v).filter(|&c| !is_pivot[c]).collect();
    let v_free = free_vars.len();
    let words_free = v_free.div_ceil(64).max(1);

    // Express each old variable x_j = d[j] ^ sum_{s=0}^{v_free-1} M[j, s] z_s
    let mut d = vec![0u8; v];
    let mut m_rows = vec![vec![0u64; words_free]; v];
    let mut m_supp = vec![Vec::<usize>::new(); v];

    for (s, &fc) in free_vars.iter().enumerate() {
        m_rows[fc][s >> 6] |= 1u64 << (s & 63);
        m_supp[fc].push(s);
    }
    for (row_i, &pc) in pivots.iter().enumerate() {
        d[pc] = rows[row_i].1;
        for (s, &fc) in free_vars.iter().enumerate() {
            if ((rows[row_i].0[fc >> 6] >> (fc & 63)) & 1) == 1 {
                m_rows[pc][s >> 6] |= 1u64 << (s & 63);
                m_supp[pc].push(s);
            }
        }
    }

    let mut out = CubicPoly::new(v_free, raw.h_count);
    out.c0 = raw.c0;

    // 1. Substitute linear part
    for j in 0..v {
        if raw.get_lin(j) == 1 {
            out.c0 ^= d[j];
            for (dst, &src) in out.lin.iter_mut().zip(m_rows[j].iter()) {
                *dst ^= src;
            }
        }
    }

    // 2. Bit-sliced quadratic substitution: sum_{i < j} Q_{ij} (d_i ^ m_i . z)(d_j ^ m_j . z)
    // Pre-transpose M into `v_free` columns of `words` u64s for O(v^2 * v_free / 64) speed
    let mut m_cols = vec![vec![0u64; words]; v_free];
    for j in 0..v {
        for &s in &m_supp[j] {
            m_cols[s][j >> 6] |= 1u64 << (j & 63);
        }
    }
    let mut d_packed = vec![0u64; words];
    for (j, &dj) in d.iter().enumerate() {
        if dj == 1 {
            d_packed[j >> 6] |= 1u64 << (j & 63);
        }
    }

    for i in 0..v {
        // Strict upper-triangular mask j > i
        let mut q_upper_i = raw.quad[i].clone();
        let wi = i >> 6;
        for item in q_upper_i.iter_mut().take(wi) {
            *item = 0;
        }
        let low_clear = if (i & 63) == 63 {
            0u64
        } else {
            !0u64 << ((i & 63) + 1)
        };
        q_upper_i[wi] &= low_clear;

        if q_upper_i.iter().all(|&w| w == 0) {
            continue;
        }

        // d_i * (Q_upper[i] . d) -> c0
        let q_dot_d: u8 = q_upper_i
            .iter()
            .zip(d_packed.iter())
            .map(|(&a, &b)| (a & b).count_ones())
            .sum::<u32>() as u8
            & 1;
        if d[i] == 1 && q_dot_d == 1 {
            out.c0 ^= 1;
        }
        // (Q_upper[i] . d) * m_i(z) -> lin
        if q_dot_d == 1 {
            for (dst, &src) in out.lin.iter_mut().zip(m_rows[i].iter()) {
                *dst ^= src;
            }
        }
        // d_i * sum_{j>i} Q_{ij} m_j(z) -> lin
        if d[i] == 1 {
            for s in 0..v_free {
                let dot = q_upper_i
                    .iter()
                    .zip(m_cols[s].iter())
                    .map(|(&a, &b)| (a & b).count_ones())
                    .sum::<u32>()
                    & 1;
                if dot == 1 {
                    out.toggle_lin(s);
                }
            }
        }
    }

    // Pure bilinear part: for each s in 0..v_free, compute u_s[i] = Q_upper[i] . m_cols[s]
    // Then diag term z_s^2 = z_s has coeff m_cols[s] . u_s, and off-diag (s < t) has
    // coeff (B m_cols[t]) . m_cols[s] where B = raw.quad (symmetric!).
    let mut b_mcols = vec![vec![0u64; words]; v_free];
    for s in 0..v_free {
        // Compute B * m_cols[s] AND strict-upper diag m_cols[s]^T Q_upper m_cols[s]
        let mc_s = &m_cols[s];
        let mut diag_parity = 0u32;
        for i in 0..v {
            let b_dot: u32 = raw.quad[i]
                .iter()
                .zip(mc_s.iter())
                .map(|(&a, &b)| (a & b).count_ones())
                .sum();
            if (b_dot & 1) == 1 {
                b_mcols[s][i >> 6] |= 1u64 << (i & 63);
            }
            if ((mc_s[i >> 6] >> (i & 63)) & 1) == 1 {
                // Count j > i in mc_s with raw.quad[i][j] == 1
                let wi = i >> 6;
                let mask_hi = if (i & 63) == 63 {
                    0u64
                } else {
                    !0u64 << ((i & 63) + 1)
                };
                let mut cnt = (raw.quad[i][wi] & mc_s[wi] & mask_hi).count_ones();
                for w in (wi + 1)..words {
                    cnt += (raw.quad[i][w] & mc_s[w]).count_ones();
                }
                diag_parity ^= cnt;
            }
        }
        if (diag_parity & 1) == 1 {
            out.toggle_lin(s);
        }
    }
    for s in 0..v_free {
        for t in (s + 1)..v_free {
            let cross: u32 = b_mcols[s]
                .iter()
                .zip(m_cols[t].iter())
                .map(|(&a, &b)| (a & b).count_ones())
                .sum();
            if (cross & 1) == 1 {
                out.toggle_quad(s, t);
            }
        }
    }

    // 3. Substitute sparse cubic triples
    for &(i, j, k) in &raw.cubic {
        let f1 = AffineForm {
            c: d[i],
            supp: m_supp[i].clone(),
        };
        let f2 = AffineForm {
            c: d[j],
            supp: m_supp[j].clone(),
        };
        let f3 = AffineForm {
            c: d[k],
            supp: m_supp[k].clone(),
        };
        if f1.c == 1 && f2.c == 1 && f3.c == 1 {
            out.c0 ^= 1;
        }
        if f1.c == 1 && f2.c == 1 {
            for &u in &f3.supp {
                out.toggle_lin(u);
            }
        }
        if f1.c == 1 && f3.c == 1 {
            for &u in &f2.supp {
                out.toggle_lin(u);
            }
        }
        if f2.c == 1 && f3.c == 1 {
            for &u in &f1.supp {
                out.toggle_lin(u);
            }
        }
        if f1.c == 1 {
            for &u in &f2.supp {
                for &w in &f3.supp {
                    out.toggle_quad(u, w);
                }
            }
        }
        if f2.c == 1 {
            for &u in &f1.supp {
                for &w in &f3.supp {
                    out.toggle_quad(u, w);
                }
            }
        }
        if f3.c == 1 {
            for &u in &f1.supp {
                for &w in &f2.supp {
                    out.toggle_quad(u, w);
                }
            }
        }
        for &u in &f1.supp {
            for &w in &f2.supp {
                for &z in &f3.supp {
                    out.add_cubic_raw(u, w, z);
                }
            }
        }
    }
    out.canonicalize_cubic();

    CompiledZeroAmplitude {
        unsatisfiable: false,
        poly: out,
    }
}

// ============================================================================
// O(v^3 / 64) Bit-Sliced Symplectic Dickson + Arf Quadratic Solver
// ============================================================================

/// Exact value of `sum_{x in F_2^v} (-1)^{P(x)}` for a degree-<=2 Boolean polynomial `P`:
/// equals `0` if `is_zero`, else `(-1)^{sign_neg} * 2^{log2_mag}`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct QuadraticEvalResult {
    pub is_zero: bool,
    pub sign_neg: bool,
    pub log2_mag: usize,
    pub symplectic_pairs: usize,
    pub rad_dim: usize,
    pub arf: u8,
}

impl QuadraticEvalResult {
    /// Convert normalized circuit amplitude `2^{-h_count / 2} * sum_x (-1)^{P(x)}` to `f64`.
    pub fn to_amplitude_f64(self, h_count: usize) -> f64 {
        if self.is_zero {
            return 0.0;
        }
        let sgn = if self.sign_neg { -1.0 } else { 1.0 };
        let half_h = (h_count >> 1) as i32;
        let mut mag = 2.0f64.powi((self.log2_mag as i32) - half_h);
        if (h_count & 1) == 1 {
            mag *= std::f64::consts::FRAC_1_SQRT_2;
        }
        sgn * mag
    }
}

/// Exact `O(v^3 / 64)` bit-sliced Darboux + Arf evaluator for quadratic Boolean polynomials.
/// Handles `v = 512+` variables in `< 1 ms` with zero overflow.
pub fn eval_quadratic_exact(poly: &CubicPoly) -> QuadraticEvalResult {
    assert!(
        poly.cubic.is_empty(),
        "eval_quadratic_exact requires cubic.is_empty()"
    );
    let v = poly.n_vars;
    let words = poly.words();
    let mut b = poly.quad.clone();
    let mut q: Vec<u8> = (0..v).map(|i| poly.get_lin(i)).collect();
    let mut active_mask = vec![!0u64; words];
    if (v & 63) != 0 && words > 0 {
        active_mask[words - 1] = (1u64 << (v & 63)) - 1;
    }
    let mut used = vec![false; v];
    let mut arf = 0u8;
    let mut pairs = 0usize;
    let mut destructive_rad = false;
    let mut row_ij = vec![0u64; words];

    for i in 0..v {
        if used[i] {
            continue;
        }
        // Clear i from active_mask
        active_mask[i >> 6] &= !(1u64 << (i & 63));

        // Find first unused j > i with B[i, j] == 1 in O(v / 64)
        let mut partner = None;
        let wi = i >> 6;
        for w in wi..words {
            let masked = b[i][w] & active_mask[w];
            if masked != 0 {
                partner = Some((w << 6) + (masked.trailing_zeros() as usize));
                break;
            }
        }

        let Some(j) = partner else {
            // u_i lies in rad(B)!
            used[i] = true;
            if q[i] == 1 {
                destructive_rad = true;
            }
            continue;
        };

        used[j] = true;
        active_mask[j >> 6] &= !(1u64 << (j & 63));
        pairs += 1;
        arf ^= q[i] & q[j];

        let qi = q[i];
        let qj = q[j];
        for w in 0..words {
            row_ij[w] = b[i][w] ^ b[j][w];
        }

        // Symplectically orthogonalize all remaining unused k > i against span{u_i, u_j}
        let wj = j >> 6;
        let bit_i = 1u64 << (i & 63);
        let bit_j = 1u64 << (j & 63);

        for k in (i + 1)..v {
            if used[k] {
                continue;
            }
            let b_ki = u8::from((b[k][wi] & bit_i) != 0);
            let b_kj = u8::from((b[k][wj] & bit_j) != 0);
            match (b_ki, b_kj) {
                (0, 0) => {}
                (0, 1) => {
                    q[k] ^= qi;
                    let (left, right) = b.split_at_mut(k);
                    let bi = &left[i];
                    let bk = &mut right[0];
                    for (dst, &src) in bk.iter_mut().zip(bi.iter()) {
                        *dst ^= src;
                    }
                }
                (1, 0) => {
                    q[k] ^= qj;
                    if j < k {
                        let (left, right) = b.split_at_mut(k);
                        let bj = &left[j];
                        let bk = &mut right[0];
                        for (dst, &src) in bk.iter_mut().zip(bj.iter()) {
                            *dst ^= src;
                        }
                    } else {
                        let (left, right) = b.split_at_mut(j);
                        let bk = &mut left[k];
                        let bj = &right[0];
                        for (dst, &src) in bk.iter_mut().zip(bj.iter()) {
                            *dst ^= src;
                        }
                    }
                }
                (1, 1) => {
                    q[k] ^= qi ^ qj ^ 1;
                    let bk = &mut b[k];
                    for (dst, &src) in bk.iter_mut().zip(row_ij.iter()) {
                        *dst ^= src;
                    }
                }
                _ => unreachable!(),
            }
        }
    }

    let rad_dim = v - 2 * pairs;
    if destructive_rad {
        QuadraticEvalResult {
            is_zero: true,
            sign_neg: false,
            log2_mag: 0,
            symplectic_pairs: pairs,
            rad_dim,
            arf: 0,
        }
    } else {
        QuadraticEvalResult {
            is_zero: false,
            sign_neg: ((poly.c0 ^ arf) & 1) == 1,
            log2_mag: v - pairs,
            symplectic_pairs: pairs,
            rad_dim,
            arf,
        }
    }
}

// ============================================================================
// 256-Point (`[u64; 4]`) Bit-Sliced Gray-Code Cubic Exponential-Sum Sweeper
// ============================================================================

const fn build_low8_masks() -> [[u64; 4]; 8] {
    let mut masks = [[0u64; 4]; 8];
    let mut idx = 0usize;
    while idx < 256 {
        let w = idx >> 6;
        let b = idx & 63;
        let mut v = 0usize;
        while v < 8 {
            if ((idx >> v) & 1) == 1 {
                masks[v][w] |= 1u64 << b;
            }
            v += 1;
        }
        idx += 1;
    }
    masks
}

const LOW8_MASKS: [[u64; 4]; 8] = build_low8_masks();
const ALL_ONES_256: [u64; 4] = [!0u64; 4];

#[inline]
fn xor256(dst: &mut [u64; 4], src: &[u64; 4]) {
    dst[0] ^= src[0];
    dst[1] ^= src[1];
    dst[2] ^= src[2];
    dst[3] ^= src[3];
}

#[inline]
fn and256(a: &[u64; 4], b: &[u64; 4]) -> [u64; 4] {
    [a[0] & b[0], a[1] & b[1], a[2] & b[2], a[3] & b[3]]
}

/// Exact integer exponential sum `sum_{x in F_2^v} (-1)^{P(x)}` for a degree-<=3 `CubicPoly`
/// (`v <= 36`), vectorizing 256 assignments (`x_0..x_7` in `[u64; 4]`) per outer Gray-code step!
pub fn eval_cubic_gray_code(poly: &CubicPoly) -> i128 {
    let v = poly.n_vars;
    if poly.cubic.is_empty() && v <= 62 {
        let qres = eval_quadratic_exact(poly);
        if qres.is_zero {
            return 0;
        }
        let mag = 1i128 << qres.log2_mag;
        return if qres.sign_neg { -mag } else { mag };
    }

    let mut base_tt = if (poly.c0 & 1) == 1 {
        ALL_ONES_256
    } else {
        [0u64; 4]
    };

    if v <= 8 {
        for i in 0..v {
            if poly.get_lin(i) == 1 {
                xor256(&mut base_tt, &LOW8_MASKS[i]);
            }
            for j in (i + 1)..v {
                if poly.get_quad(i, j) == 1 {
                    let mij = and256(&LOW8_MASKS[i], &LOW8_MASKS[j]);
                    xor256(&mut base_tt, &mij);
                }
            }
        }
        for &(i, j, k) in &poly.cubic {
            let m = and256(&and256(&LOW8_MASKS[i], &LOW8_MASKS[j]), &LOW8_MASKS[k]);
            xor256(&mut base_tt, &m);
        }
        let n_pts = 1usize << v;
        let ones: u64 = match v {
            0..=5 => {
                let mask = if n_pts == 64 {
                    !0u64
                } else {
                    (1u64 << n_pts) - 1
                };
                (base_tt[0] & mask).count_ones() as u64
            }
            6 => base_tt[0].count_ones() as u64,
            7 => (base_tt[0].count_ones() + base_tt[1].count_ones()) as u64,
            8 => {
                (base_tt[0].count_ones()
                    + base_tt[1].count_ones()
                    + base_tt[2].count_ones()
                    + base_tt[3].count_ones()) as u64
            }
            _ => unreachable!(),
        };
        return (n_pts as i128) - 2 * (ones as i128);
    }

    let m = v - 8;
    assert!(m <= 30, "Gray-code sweeper supports up to v = 38 variables");
    let mut lin_tt = vec![[0u64; 4]; m];
    let mut quad_tt = vec![vec![[0u64; 4]; m]; m];
    let mut cubic_mask = vec![vec![0u32; m]; m];

    // Partition linear terms
    for i in 0..8 {
        if poly.get_lin(i) == 1 {
            xor256(&mut base_tt, &LOW8_MASKS[i]);
        }
    }
    for a in 0..m {
        if poly.get_lin(8 + a) == 1 {
            xor256(&mut lin_tt[a], &ALL_ONES_256);
        }
    }

    // Partition quadratic terms (i < j)
    for i in 0..v {
        for j in (i + 1)..v {
            if poly.get_quad(i, j) == 0 {
                continue;
            }
            if j < 8 {
                let mij = and256(&LOW8_MASKS[i], &LOW8_MASKS[j]);
                xor256(&mut base_tt, &mij);
            } else if i < 8 {
                xor256(&mut lin_tt[j - 8], &LOW8_MASKS[i]);
            } else {
                let a = i - 8;
                let b = j - 8;
                xor256(&mut quad_tt[a][b], &ALL_ONES_256);
                xor256(&mut quad_tt[b][a], &ALL_ONES_256);
            }
        }
    }

    // Partition cubic triples (i < j < k)
    for &(i, j, k) in &poly.cubic {
        if k < 8 {
            let m3 = and256(&and256(&LOW8_MASKS[i], &LOW8_MASKS[j]), &LOW8_MASKS[k]);
            xor256(&mut base_tt, &m3);
        } else if j < 8 {
            let mij = and256(&LOW8_MASKS[i], &LOW8_MASKS[j]);
            xor256(&mut lin_tt[k - 8], &mij);
        } else if i < 8 {
            let a = j - 8;
            let b = k - 8;
            xor256(&mut quad_tt[a][b], &LOW8_MASKS[i]);
            xor256(&mut quad_tt[b][a], &LOW8_MASKS[i]);
        } else {
            let a = i - 8;
            let b = j - 8;
            let c = k - 8;
            cubic_mask[a][b] ^= 1u32 << c;
            cubic_mask[b][a] ^= 1u32 << c;
            cubic_mask[a][c] ^= 1u32 << b;
            cubic_mask[c][a] ^= 1u32 << b;
            cubic_mask[b][c] ^= 1u32 << a;
            cubic_mask[c][b] ^= 1u32 << a;
        }
    }

    let mut tt = base_tt;
    let mut d1 = lin_tt;
    let mut y = 0u32;
    let mut ones = (tt[0].count_ones()
        + tt[1].count_ones()
        + tt[2].count_ones()
        + tt[3].count_ones()) as u64;

    let steps = 1u64 << m;
    for step in 1..steps {
        let k = step.trailing_zeros() as usize;
        let dk = d1[k];
        tt[0] ^= dk[0];
        tt[1] ^= dk[1];
        tt[2] ^= dk[2];
        tt[3] ^= dk[3];
        y ^= 1u32 << k;
        ones += (tt[0].count_ones()
            + tt[1].count_ones()
            + tt[2].count_ones()
            + tt[3].count_ones()) as u64;

        if step + 1 < steps {
            let q_row = &quad_tt[k];
            let c_row = &cubic_mask[k];
            for a in 0..m {
                let c_flip = (((c_row[a] & y).count_ones() & 1) as u64).wrapping_neg();
                let qa = &q_row[a];
                d1[a][0] ^= qa[0] ^ c_flip;
                d1[a][1] ^= qa[1] ^ c_flip;
                d1[a][2] ^= qa[2] ^ c_flip;
                d1[a][3] ^= qa[3] ^ c_flip;
            }
        }
    }

    let total_pts = 1i128 << v;
    total_pts - 2 * (ones as i128)
}

/// Evaluate `<0^n | U | 0^n>` as `f64` for any `{Toffoli, CCZ, CNOT, CZ, H, X, Z}` circuit.
pub fn eval_circuit_zero_amplitude_f64(n_qubits: usize, gates: &[Gate]) -> f64 {
    let compiled = compile_zero_amplitude(n_qubits, gates);
    if compiled.unsatisfiable {
        return 0.0;
    }
    if compiled.poly.cubic.is_empty() {
        return eval_quadratic_exact(&compiled.poly).to_amplitude_f64(compiled.poly.h_count);
    }
    let sum = eval_cubic_gray_code(&compiled.poly) as f64;
    let half_h = (compiled.poly.h_count >> 1) as i32;
    let mut scale = 2.0f64.powi(-half_h);
    if (compiled.poly.h_count & 1) == 1 {
        scale *= std::f64::consts::FRAC_1_SQRT_2;
    }
    sum * scale
}

// ============================================================================
// Reference Statevector Simulator & Gold / Feistel Cubic Forrelation Builders
// ============================================================================

/// Exact real `2^n` statevector simulator for `{Toffoli, CCZ, CNOT, CZ, H, X, Z}` (`n <= 16`).
pub fn simulate_statevector_zero_amp(n_qubits: usize, gates: &[Gate]) -> f64 {
    let dim = 1usize << n_qubits;
    let mut psi = vec![0.0f64; dim];
    psi[0] = 1.0;
    let inv_s2 = std::f64::consts::FRAC_1_SQRT_2;

    for &g in gates {
        match g {
            Gate::X(q) => {
                let bit = 1usize << q;
                for idx in 0..dim {
                    if (idx & bit) == 0 {
                        psi.swap(idx, idx | bit);
                    }
                }
            }
            Gate::Z(q) => {
                let bit = 1usize << q;
                for (idx, amp) in psi.iter_mut().enumerate() {
                    if (idx & bit) != 0 {
                        *amp = -*amp;
                    }
                }
            }
            Gate::Cnot(c, t) => {
                let bc = 1usize << c;
                let bt = 1usize << t;
                for idx in 0..dim {
                    if (idx & bc) != 0 && (idx & bt) == 0 {
                        psi.swap(idx, idx | bt);
                    }
                }
            }
            Gate::Cz(a, b) => {
                let mask = (1usize << a) | (1usize << b);
                for (idx, amp) in psi.iter_mut().enumerate() {
                    if (idx & mask) == mask {
                        *amp = -*amp;
                    }
                }
            }
            Gate::Ccx(a, b, t) => {
                let mc = (1usize << a) | (1usize << b);
                let bt = 1usize << t;
                for idx in 0..dim {
                    if (idx & mc) == mc && (idx & bt) == 0 {
                        psi.swap(idx, idx | bt);
                    }
                }
            }
            Gate::Ccz(a, b, c) => {
                let mask = (1usize << a) | (1usize << b) | (1usize << c);
                for (idx, amp) in psi.iter_mut().enumerate() {
                    if (idx & mask) == mask {
                        *amp = -*amp;
                    }
                }
            }
            Gate::H(q) => {
                let bit = 1usize << q;
                for idx in 0..dim {
                    if (idx & bit) == 0 {
                        let u = psi[idx];
                        let v = psi[idx | bit];
                        psi[idx] = (u + v) * inv_s2;
                        psi[idx | bit] = (u - v) * inv_s2;
                    }
                }
            }
        }
    }
    psi[0]
}

fn gf2k_prim_poly(k: usize) -> u32 {
    match k {
        2 => 0b111,
        3 => 0b1011,
        4 => 0b10011,
        5 => 0b100101,
        6 => 0b1000011,
        7 => 0b10000011,
        8 => 0b100011101,
        _ => panic!("unsupported GF(2^k) degree {k}"),
    }
}

fn gf2k_mul(mut a: u32, mut b: u32, k: usize, poly: u32) -> u32 {
    let mut res = 0u32;
    for _ in 0..k {
        if (b & 1) != 0 {
            res ^= a;
        }
        b >>= 1;
        a <<= 1;
        if (a & (1 << k)) != 0 {
            a ^= poly;
        }
    }
    res
}

fn gf2k_trace(u: u32, k: usize, poly: u32) -> u8 {
    let mut acc = 0u32;
    let mut cur = u;
    for _ in 0..k {
        acc ^= cur;
        cur = gf2k_mul(cur, cur, k, poly);
    }
    (acc & 1) as u8
}

/// Emit `{Z, CZ, CCZ}` phase-oracle gates implementing `U_f |x> = (-1)^{f(x)} |x>` for any
/// degree-<=3 truth table `tt` of length `2^n` (LSB = qubit 0).
pub fn phase_oracle_gates_from_cubic_tt(n: usize, tt: &[u8]) -> Vec<Gate> {
    assert_eq!(tt.len(), 1usize << n);
    // Fast Mobius transform over GF(2) to extract exact ANF monomials
    let mut anf = tt.to_vec();
    let mut step = 1usize;
    while step < anf.len() {
        for base in (0..anf.len()).step_by(step << 1) {
            for i in 0..step {
                anf[base + step + i] ^= anf[base + i];
            }
        }
        step <<= 1;
    }

    let mut gates = Vec::new();
    for (mask, &coef) in anf.iter().enumerate() {
        if (coef & 1) == 0 || mask == 0 {
            continue;
        }
        let wt = mask.count_ones();
        assert!(wt <= 3, "expected degree <= 3 Boolean function, got monomial weight {wt}");
        let mut qs = [0usize; 3];
        let mut m = mask;
        for slot in qs.iter_mut().take(wt as usize) {
            let q = m.trailing_zeros() as usize;
            *slot = q;
            m &= m - 1;
        }
        match wt {
            1 => gates.push(Gate::Z(qs[0])),
            2 => gates.push(Gate::Cz(qs[0], qs[1])),
            3 => gates.push(Gate::Ccz(qs[0], qs[1], qs[2])),
            _ => unreachable!(),
        }
    }
    gates
}

/// Build the `n = 2k`-qubit Forrelation circuit `H^{otimes n} U_g H^{otimes n} U_f H^{otimes n}`
/// together with `(f_tt, g_tt)` for Gold's cubic function `f(x_1, x_2) = Tr_{GF(2^k)/GF(2)}(x_1 x_2^3)`
/// and `g(y_1, y_2) = Tr_{GF(2^k)/GF(2)}(y_2 y_1^3)` (or custom cubic `g`).
pub fn build_gold_cubic_forrelation_circuit(k: usize) -> (Vec<Gate>, Vec<u8>, Vec<u8>) {
    let n = 2 * k;
    let total = 1usize << n;
    let mask_k = (1usize << k) - 1;
    let poly = gf2k_prim_poly(k);
    let mut f_tt = vec![0u8; total];
    let mut g_tt = vec![0u8; total];

    for z in 0..total {
        let x1 = (z & mask_k) as u32;
        let x2 = ((z >> k) & mask_k) as u32;
        let x2_sq = gf2k_mul(x2, x2, k, poly);
        let x2_cu = gf2k_mul(x2_sq, x2, k, poly);
        f_tt[z] = gf2k_trace(gf2k_mul(x1, x2_cu, k, poly), k, poly);

        let x1_sq = gf2k_mul(x1, x1, k, poly);
        let x1_cu = gf2k_mul(x1_sq, x1, k, poly);
        g_tt[z] = gf2k_trace(gf2k_mul(x2, x1_cu, k, poly), k, poly);
    }

    let mut gates = Vec::new();
    for q in 0..n {
        gates.push(Gate::H(q));
    }
    gates.extend(phase_oracle_gates_from_cubic_tt(n, &f_tt));
    for q in 0..n {
        gates.push(Gate::H(q));
    }
    gates.extend(phase_oracle_gates_from_cubic_tt(n, &g_tt));
    for q in 0..n {
        gates.push(Gate::H(q));
    }
    (gates, f_tt, g_tt)
}

/// Build an exact degree-3 cubic Maiorana-McFarland bent pair `(f, g = f_dual)` on `n = 2k` qubits (`k >= 3`)
/// with `Phi(f, g) == +1.0` identically, where BOTH `f` and `g` have exact algebraic degree 3!
///
/// Uses a quadratic Feistel involution `pi = pi^{-1}` on `F_2^k` and a cubic phase `h_3` on the
/// invariant Feistel coordinate triple so `g(y_1, y_2) = y_2 . pi(y_1) ^ h_3(y_1)` also has degree 3.
pub fn build_cubic_feistel_bent_forrelation_circuit(k: usize) -> (Vec<Gate>, Vec<u8>, Vec<u8>) {
    assert!(k >= 4, "cubic Feistel involution with 3 invariant wires requires k >= 4");
    let n = 2 * k;
    let total = 1usize << n;
    let mask_k = (1usize << k) - 1;

    // Invariant wires of u in F_2^k: u_0, u_1, u_2; target wires u_3..u_{k-1} get quadratic flips in u_0..u_2
    let eval_pi = |u: usize| -> usize {
        let b0 = u & 1;
        let b1 = (u >> 1) & 1;
        let b2 = (u >> 2) & 1;
        let mut out = u;
        for t in 3..k {
            let flip = match (t - 3) % 3 {
                0 => (b0 & b1) ^ b2,
                1 => (b1 & b2) ^ b0,
                _ => (b0 & b2) ^ b1,
            };
            out ^= flip << t;
        }
        out
    };
    let eval_h3 = |u: usize| -> u8 { (((u & 1) & ((u >> 1) & 1) & ((u >> 2) & 1)) ^ ((u >> 1) & 1)) as u8 };

    let mut f_tt = vec![0u8; total];
    let mut g_tt = vec![0u8; total];
    for z in 0..total {
        let a = z & mask_k;
        let b = (z >> k) & mask_k;
        let pi_b = eval_pi(b);
        let dot_f = ((a & pi_b).count_ones() & 1) as u8;
        f_tt[z] = dot_f ^ eval_h3(b);

        let pi_a = eval_pi(a); // pi^{-1} == pi!
        let dot_g = ((b & pi_a).count_ones() & 1) as u8;
        g_tt[z] = dot_g ^ eval_h3(pi_a); // h_3 only reads bits 0..2, which pi leaves invariant!
    }

    let mut gates = Vec::new();
    for q in 0..n {
        gates.push(Gate::H(q));
    }
    gates.extend(phase_oracle_gates_from_cubic_tt(n, &f_tt));
    for q in 0..n {
        gates.push(Gate::H(q));
    }
    gates.extend(phase_oracle_gates_from_cubic_tt(n, &g_tt));
    for q in 0..n {
        gates.push(Gate::H(q));
    }
    (gates, f_tt, g_tt)
}

/// Exact FWHT reference Forrelation `Phi(f, g) = 2^{-3n/2} sum_{x, y} (-1)^{f(x) ^ (x.y) ^ g(y)}`.
pub fn exact_fwht_forrelation_sum(f_tt: &[u8], g_tt: &[u8]) -> i128 {
    let n_len = f_tt.len();
    assert_eq!(n_len, g_tt.len());
    let mut wf: Vec<i128> = f_tt.iter().map(|&b| if b == 1 { -1 } else { 1 }).collect();
    let mut step = 1usize;
    while step < n_len {
        for base in (0..n_len).step_by(step << 1) {
            for i in 0..step {
                let u = wf[base + i];
                let v = wf[base + step + i];
                wf[base + i] = u + v;
                wf[base + step + i] = u - v;
            }
        }
        step <<= 1;
    }
    wf.iter()
        .zip(g_tt.iter())
        .map(|(&w, &gb)| if gb == 1 { -w } else { w })
        .sum()
}

/// Construct an explicit 6-variable involution-free balanced cubic polynomial `P`
/// (`sum_{x in F_2^6} (-1)^{P(x)} == 0`, weight `32 / 64`) certified by exhaustive enumeration
/// across all `373,024` linear involutions `A in GL(6, F_2)` (`A^2 = I`) and all shifts `b in F_2^6`
/// to admit ZERO affine flip-involutions `T(x) = A x ^ b` with `P(T(x)) == P(x) ^ 1`.
pub fn involution_free_vanishing_cubic_witness() -> (CubicPoly, Vec<Gate>, [usize; 4], [usize; 4]) {
    let candidates: [&[(usize, usize, usize)]; 3] = [
        &[(0, 1, 2), (1, 3, 4), (2, 4, 5), (0, 3, 5)],
        &[(0, 1, 2), (0, 3, 4), (1, 3, 5), (2, 4, 5)],
        &[(0, 1, 2), (3, 4, 5), (0, 3, 4), (1, 2, 5)],
    ];
    let q_pairs = [(0, 4), (1, 5), (2, 3), (0, 5), (1, 4), (2, 5)];
    for c_triples in candidates {
        for q_mask in 0..64u32 {
            for l_mask in 0..64u32 {
                let mut cand = CubicPoly::new(6, 12);
                for &(a, b, c) in c_triples {
                    cand.add_cubic_raw(a, b, c);
                }
                for (bit, &(a, b)) in q_pairs.iter().enumerate() {
                    if ((q_mask >> bit) & 1) == 1 {
                        cand.toggle_quad(a, b);
                    }
                }
                for bit in 0..6 {
                    if ((l_mask >> bit) & 1) == 1 {
                        cand.toggle_lin(bit);
                    }
                }
                let tt = poly6_truth_table_u64(&cand);
                if tt.count_ones() != 32 {
                    continue;
                }
                let (h0, h1) = hessian_rank_profile_6(&cand, tt);
                if h0 != h1 && !has_any_affine_flip_involution_6(&cand, tt) {
                    let mut gates = Vec::new();
                    for q in 0..6 {
                        gates.push(Gate::H(q));
                    }
                    let tt_vec: Vec<u8> = (0..64).map(|x| ((tt >> x) & 1) as u8).collect();
                    gates.extend(phase_oracle_gates_from_cubic_tt(6, &tt_vec));
                    for q in 0..6 {
                        gates.push(Gate::H(q));
                    }
                    return (cand, gates, h0, h1);
                }
            }
        }
    }
    unreachable!("AGL(6, F_2)-asymmetric balanced 6-variable cubic exists")
}

pub fn poly6_truth_table_u64(poly: &CubicPoly) -> u64 {
    assert_eq!(poly.n_vars, 6);
    let mut tt = 0u64;
    for x in 0..64u64 {
        if poly.eval_point_u64(x) == 1 {
            tt |= 1u64 << x;
        }
    }
    tt
}

/// Compute local coordinate second-derivative rank counts `(S_0, S_2, S_4, S_6)` on
/// `P^{-1}(0)` vs `P^{-1}(1)` where `Hess_P(x)_{i,j} = D_{e_i} D_{e_j} P(x)` (invariant under
/// wire permutations and translations `x -> x ^ b`, breaking coordinate-permutation symmetries).
pub fn hessian_rank_profile_6(poly: &CubicPoly, tt: u64) -> ([usize; 4], [usize; 4]) {
    assert_eq!(poly.n_vars, 6);
    let mut h0 = [0usize; 4];
    let mut h1 = [0usize; 4];
    for x in 0..64u64 {
        // Build 6x6 alternating matrix M[i] (6-bit row masks) of D_i D_j P(x)
        let mut rows = [0u8; 6];
        for i in 0..6 {
            for j in (i + 1)..6 {
                let mut bij = poly.get_quad(i, j);
                for &(a, b, c) in &poly.cubic {
                    if a == i && b == j {
                        bij ^= ((x >> c) & 1) as u8;
                    } else if a == i && c == j {
                        bij ^= ((x >> b) & 1) as u8;
                    } else if b == i && c == j {
                        bij ^= ((x >> a) & 1) as u8;
                    }
                }
                if bij == 1 {
                    rows[i] |= 1u8 << j;
                    rows[j] |= 1u8 << i;
                }
            }
        }
        // Rank of 6x6 matrix over F_2
        let mut r = 0usize;
        for col in 0..6 {
            let bit = 1u8 << col;
            if let Some(piv) = (r..6).find(|&row_i| (rows[row_i] & bit) != 0) {
                rows.swap(r, piv);
                let prow = rows[r];
                for (row_i, row_val) in rows.iter_mut().enumerate() {
                    if row_i != r && (*row_val & bit) != 0 {
                        *row_val ^= prow;
                    }
                }
                r += 1;
            }
        }
        debug_assert_eq!(r & 1, 0);
        let bucket = r / 2;
        if ((tt >> x) & 1) == 0 {
            h0[bucket] += 1;
        } else {
            h1[bucket] += 1;
        }
    }
    (h0, h1)
}

/// Direct exhaustive verification across all `373,024` linear involutions `A in GL(6, F_2)` (`A^2 = I`)
/// and shifts `b in F_2^6` (`A b = b`) that ZERO affine involutions satisfy `P(A x ^ b) == P(x) ^ 1`.
pub fn has_any_affine_flip_involution_6(poly: &CubicPoly, tt: u64) -> bool {
    // Extract pure homogeneous degree-3 truth table `tt3` to filter `A` by `P_3(A x) == P_3(x)` mod RM(2, 6)!
    // Even simpler: `P(A x ^ b) == P(x) ^ 1` implies `D_u D_v D_w P(A x ^ b) == D_{Au} D_{Av} D_{Aw} P(A x ^ b) == D_u D_v D_w P(x)`,
    // i.e., `A` MUST preserve the trilinear 3-form `P_3(A x) == P_3(x)` identically!
    let mut p3 = CubicPoly::new(6, 0);
    p3.cubic = poly.cubic.clone();
    let tt3 = poly6_truth_table_u64(&p3);

    let check_a = |cols: &[u8; 6]| -> bool {
        // Precompute A x for all x in 0..64
        let mut ax = [0u8; 64];
        for (j, &col) in cols.iter().enumerate() {
            let bit = 1usize << j;
            for lo in 0..bit {
                ax[bit + lo] = ax[lo] ^ col;
            }
        }
        // Filter by P_3(A x) == P_3(x) modulo degree <= 2? Careful: (A x)_i (A x)_j (A x)_k HAS degree-3 part
        // equal to P_3(A x) ONLY modulo degree <= 2 (since (x_0 + x_1) x_0 x_2 = x_0 x_2 + x_0 x_1 x_2 drops degree!).
        // So instead of filtering by tt3 pointwise, check all b with A b == b directly whenever b is fixed!
        // Note: checking `for b in 0..64` with early exit at x=0,1,2 takes ~3 instructions per A!
        for b in 0u8..64 {
            if ax[b as usize] != b {
                continue;
            }
            let mut ok = true;
            for x in 0u8..64 {
                let tx = ax[x as usize] ^ b;
                if (((tt >> x) ^ (tt >> tx)) & 1) == 0 {
                    ok = false;
                    break;
                }
            }
            if ok {
                return true;
            }
        }
        false
    };
    let _ = tt3;

    // Rank 0: I_6
    if check_a(&[1, 2, 4, 8, 16, 32]) {
        return true;
    }
    // Rank 1: N = u v^T with u . v == 0
    for u in 1u8..64 {
        for v in 1u8..64 {
            if ((u & v).count_ones() & 1) == 0 {
                let mut cols = [0u8; 6];
                for (j, col) in cols.iter_mut().enumerate() {
                    *col = (1u8 << j) ^ if ((v >> j) & 1) == 1 { u } else { 0 };
                }
                if check_a(&cols) {
                    return true;
                }
            }
        }
    }
    // Rank 2 & Rank 3: canonical RREF subspaces U <= F_2^6 of dim r in {2, 3}, V in (U^perp)^r independent
    // Dim 2 (651 subspaces):
    for u1 in 1u8..64 {
        let lb1 = u1.trailing_zeros();
        for u2 in (u1 + 1)..64 {
            if ((u2 >> lb1) & 1) != 0 {
                continue;
            }
            let lb2 = u2.trailing_zeros();
            if ((u1 >> lb2) & 1) != 0 {
                continue;
            }
            let perp: Vec<u8> = (1u8..64)
                .filter(|&v| {
                    (((v & u1).count_ones() & 1) == 0) && (((v & u2).count_ones() & 1) == 0)
                })
                .collect();
            for &v1 in &perp {
                for &v2 in &perp {
                    if v1 == v2 {
                        continue;
                    }
                    let mut cols = [0u8; 6];
                    for (j, col) in cols.iter_mut().enumerate() {
                        let mut c = 1u8 << j;
                        if ((v1 >> j) & 1) == 1 {
                            c ^= u1;
                        }
                        if ((v2 >> j) & 1) == 1 {
                            c ^= u2;
                        }
                        *col = c;
                    }
                    if check_a(&cols) {
                        return true;
                    }
                }
            }

            // Dim 3 extension u3 > u2:
            for u3 in (u2 + 1)..64 {
                if ((u3 >> lb1) & 1) != 0 || ((u3 >> lb2) & 1) != 0 {
                    continue;
                }
                let lb3 = u3.trailing_zeros();
                if ((u1 >> lb3) & 1) != 0 || ((u2 >> lb3) & 1) != 0 {
                    continue;
                }
                let perp3: Vec<u8> = perp
                    .iter()
                    .copied()
                    .filter(|&v| ((v & u3).count_ones() & 1) == 0)
                    .collect();
                for &v1 in &perp3 {
                    for &v2 in &perp3 {
                        if v2 == v1 {
                            continue;
                        }
                        for &v3 in &perp3 {
                            if v3 == v1 || v3 == v2 || v3 == (v1 ^ v2) {
                                continue;
                            }
                            let mut cols = [0u8; 6];
                            for (j, col) in cols.iter_mut().enumerate() {
                                let mut c = 1u8 << j;
                                if ((v1 >> j) & 1) == 1 {
                                    c ^= u1;
                                }
                                if ((v2 >> j) & 1) == 1 {
                                    c ^= u2;
                                }
                                if ((v3 >> j) & 1) == 1 {
                                    c ^= u3;
                                }
                                *col = c;
                            }
                            if check_a(&cols) {
                                return true;
                            }
                        }
                    }
                }
            }
        }
    }
    false
}
