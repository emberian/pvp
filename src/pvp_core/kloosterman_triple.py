"""Kloosterman / elliptic-curve Forrelation pairs and the triple-island functional Psi_BQP.

1. Kloosterman Forrelation pair.
   f(z) = (-1)^{Tr(z^{2^n - 2})} on GF(2^n). By Lachaud-Wolfmann (1987) its Walsh transform at
   b in GF(2^n)* is W_f(b) = #E_{b^2}(GF(2^n)) - 2^n for E_a : y^2 + x*y = x^3 + a.
   With g(y) = sgn(W_f(T^{-1} y)), Phi(f, g) approaches 8/(3*pi) ~ 0.8488 numerically
   (Sato-Tate heuristics); the pair has zero flat 2-planes at n = 6, 7 (exhaustive).

   The same point counts make the UNMASKED pair classically easy:
   Phi = E_y[W_f(y) g(y) / 2^{n/2}], each sample bounded by Hasse-Weil (|.| <= 2 + 2^{-n/2})
   and computable in poly(n) by Schoof/SEA or Satoh's AGM, so Hoeffding with O(1/eps^2)
   samples decides the promise in BPP (`estimate_forrelation_via_point_counting`).
   Any remaining hardness has to come from hiding the basis, e.g. secret
   (A_1, A_2) in GL(n, F_2)^2 on the wires; this module does not implement such masking.

2. Triple-island functional
       Psi_BQP(U) = Branching(U) * Magic_M2(U) * NonGaussianity(U),
   one factor vanishing on each of three classically simulable families
   (monomial / classical-reversible, Clifford, 1D matchgate). Psi_BQP == 0 on those families
   as written, but it is basis-dependent and it is NOT a simulability witness: it is
   positive on product circuits (T (x) H gives 0.043, H (x) H (x) T gives 0.346). See
   `artin_schreier_otoc.psi_bqp_inv_entangled` for the orbit-invariant, entanglement-gated
   variant and its remaining counterexamples.
"""

from __future__ import annotations
from dataclasses import dataclass
import math
import numpy as np


PRIM_POLYS: dict[int, int] = {
    4: 0b10011,
    5: 0b100101,
    6: 0b1000011,
    7: 0b10000011,
    8: 0b100011101,
    9: 0b1000010001,
    10: 0b10000001001,
    11: 0b100000000101,
    12: 0b1000001010011,
}


def gf2n_mul(a: int, b: int, n: int, poly: int) -> int:
    res = 0
    for _ in range(n):
        if b & 1:
            res ^= a
        b >>= 1
        a <<= 1
        if a & (1 << n):
            a ^= poly
    return res


def gf2n_pow(a: int, exp: int, n: int, poly: int) -> int:
    res = 1
    base = a
    e = exp
    while e > 0:
        if e & 1:
            res = gf2n_mul(res, base, n, poly)
        base = gf2n_mul(base, base, n, poly)
        e >>= 1
    return res


def gf2n_trace_table(n: int, poly: int) -> np.ndarray:
    N = 1 << n
    tr = np.zeros(N, dtype=np.uint8)
    for u in range(N):
        acc = 0
        cur = u
        for _ in range(n):
            acc ^= cur & 1
            cur = gf2n_mul(cur, cur, n, poly)
        tr[u] = acc
    return tr


def gf2n_trace_matrix(n: int, poly: int) -> np.ndarray:
    """Invertible n x n symmetric matrix T over GF(2) where T[i, j] = Tr(alpha^{i + j})."""
    tr = gf2n_trace_table(n, poly)
    T = np.zeros((n, n), dtype=np.uint8)
    for i in range(n):
        for j in range(n):
            prod = gf2n_mul(1 << i, 1 << j, n, poly)
            T[i, j] = tr[prod]
    return T


def gf2_mat_inv(M: np.ndarray) -> np.ndarray:
    n = M.shape[0]
    aug = np.hstack([M.astype(np.uint8) & 1, np.eye(n, dtype=np.uint8)])
    for col in range(n):
        piv = None
        for row in range(col, n):
            if aug[row, col]:
                piv = row
                break
        if piv is None:
            raise ValueError("Singular matrix over GF(2)")
        if piv != col:
            aug[[col, piv]] = aug[[piv, col]]
        for row in range(n):
            if row != col and aug[row, col]:
                aug[row] ^= aug[col]
    return aug[:, n:]


def int_to_bits_lsb(x: int, n: int) -> np.ndarray:
    return np.array([(x >> i) & 1 for i in range(n)], dtype=np.uint8)


def bits_lsb_to_int(bits: np.ndarray) -> int:
    out = 0
    for i, b in enumerate(bits):
        if int(b) & 1:
            out |= 1 << i
    return out


def elliptic_curve_point_count_char2(a: int, n: int, poly: int, tr: np.ndarray | None = None) -> int:
    """Exact #E_a(GF(2^n)) for E_a : y^2 + x*y = x^3 + a (a in GF(2^n)*), including infinity.
    On large fields, Schoof / Satoh 2-adic AGM computes this integer in deterministic poly(n) time.
    Here for n <= 12 we verify directly via Hilbert Theorem 90 on (y/x)^2 + (y/x) = x + a*x^{-2}.
    """
    if a == 0:
        raise ValueError("a must be nonzero in GF(2^n)* for smooth ordinary E_a")
    if tr is None:
        tr = gf2n_trace_table(n, poly)
    N = 1 << n
    # Point at infinity + unique point (0, sqrt(a)) at x = 0 -> 2 points
    count = 2
    for x in range(1, N):
        x2 = gf2n_mul(x, x, n, poly)
        x_inv2 = gf2n_pow(x2, N - 2, n, poly)
        rhs = x ^ gf2n_mul(a, x_inv2, n, poly)
        if tr[rhs] == 0:
            count += 2
    return count


def fwht_inplace(v: np.ndarray) -> np.ndarray:
    out = v.astype(np.float64).copy()
    n = out.shape[0]
    step = 1
    while step < n:
        for i in range(0, n, step * 2):
            x = out[i : i + step].copy()
            y = out[i + step : i + 2 * step].copy()
            out[i : i + step] = x + y
            out[i + step : i + 2 * step] = x - y
        step <<= 1
    return out


@dataclass
class KloostermanAnalysis:
    n: int
    forrelation_yes: float
    forrelation_shifted_no: float
    distinct_walsh_magnitudes: int
    flat_2plane_count: int | None
    total_2plane_pairs: int | None
    gowers_u3: float


def build_kloosterman_schoof_pair(
    n: int, shift_delta: int = 0
) -> tuple[np.ndarray, np.ndarray, np.ndarray]:
    """Construct truth tables (F_bits, f_pm1, g_pm1) in standard bit-dot-product basis x . y
    where:
      - F(z) = Tr_{GF(2^n)/GF(2)}(z^{2^n - 2}),  f(z) = (-1)^{F(z)}
      - b(y) = T^{-1}(y) xor shift_delta
      - g(y) = +1 if b == 0 else sgn(#E_{b^2}(GF(2^n)) - 2^n)
    At shift_delta == 0 (YES), Phi_{f, g} ~ 8 / (3 * pi) ~= 0.848826 numerically.
    At shift_delta != 0, Phi is small but erratic (0.166, 0.053, 0.0125 at n = 7, 10, 12) and
    is not a valid Aaronson-Ambainis NO instance; use `random_permutation_no_instance`.
    """
    poly = PRIM_POLYS[n]
    N = 1 << n
    tr = gf2n_trace_table(n, poly)
    T = gf2n_trace_matrix(n, poly)
    T_inv = gf2_mat_inv(T)

    F_bits = np.zeros(N, dtype=np.uint8)
    for z in range(1, N):
        inv_z = gf2n_pow(z, N - 2, n, poly)
        F_bits[z] = tr[inv_z]
    f_pm1 = np.where(F_bits == 1, -1.0, 1.0)

    # Precompute Frobenius traces W_f(b) = #E_{b^2}(GF(2^n)) - 2^n for b in GF(2^n)
    # Using fast Walsh transform in trace coordinates, verified against elliptic_curve_point_count_char2
    g_pm1 = np.ones(N, dtype=np.float64)
    # In standard dot-product basis: sum_z f(z) (-1)^{z . y} = sum_z f(z) (-1)^{Tr(b * z)} where T b = y!
    f_hat_std = fwht_inplace(f_pm1)
    for y in range(N):
        y_vec = int_to_bits_lsb(y, n)
        b_vec = (T_inv @ y_vec) & 1
        b = bits_lsb_to_int(b_vec) ^ shift_delta
        if b == 0:
            val = float(np.sum(f_pm1))
        else:
            # Map b back to y_eff = T b so f_hat_std[y_eff] == #E_{b^2}(GF(2^n)) - 2^n
            y_eff = bits_lsb_to_int((T @ int_to_bits_lsb(b, n)) & 1)
            val = f_hat_std[y_eff]
        g_pm1[y] = 1.0 if val >= 0.0 else -1.0

    return F_bits, f_pm1, g_pm1


def count_flat_2planes_exhaustive(F_bits: np.ndarray) -> tuple[int, int]:
    """Count unordered pairs {u, v} of distinct nonzero vectors in GF(2)^n with D_u D_v F == 0."""
    N = F_bits.shape[0]
    xs = np.arange(N, dtype=np.int64)
    d1 = np.zeros((N, N), dtype=np.uint8)
    for u in range(1, N):
        d1[u] = F_bits ^ F_bits[xs ^ u]
    zeros = 0
    total = 0
    for u in range(1, N):
        du = d1[u]
        for v in range(u + 1, N):
            total += 1
            if not np.any(du ^ du[xs ^ v]):
                zeros += 1
    return zeros, total


def exact_forrelation_pm1(f_pm1: np.ndarray, g_pm1: np.ndarray) -> float:
    N = f_pm1.shape[0]
    f_hat = fwht_inplace(f_pm1)
    return float(np.dot(f_hat, g_pm1) / (N**1.5))


def exact_gowers_u3(f_pm1: np.ndarray, max_samples: int | None = None, seed: int = 0) -> float:
    """Compute ||f||_{U^3} = (E_{x, a, b, c} f(x)f(x^a)f(x^b)f(x^c)f(x^a^b)... )^{1/8}
    via E_a [ || D_a f ||_{U^2}^4 ]^{1/8} = (E_a sum_y (widehat{D_a f}(y))^4 / N^4)^{1/8}.
    """
    N = f_pm1.shape[0]
    xs = np.arange(N, dtype=np.int64)
    if max_samples is None or max_samples >= N:
        shifts = list(range(N))
    else:
        rng = np.random.default_rng(seed)
        shifts = [int(s) for s in rng.choice(N, size=max_samples, replace=False)]
    acc = 0.0
    for a in shifts:
        da = f_pm1 * f_pm1[xs ^ a]
        wh = fwht_inplace(da) / N
        acc += float(np.sum(wh**4))
    return float((acc / len(shifts)) ** 0.125)


def analyze_kloosterman_schoof(n: int) -> KloostermanAnalysis:
    F_bits, f_pm1, g_yes = build_kloosterman_schoof_pair(n, shift_delta=0)
    _, _, g_no = build_kloosterman_schoof_pair(n, shift_delta=1)
    phi_yes = exact_forrelation_pm1(f_pm1, g_yes)
    phi_no = exact_forrelation_pm1(f_pm1, g_no)
    f_hat = fwht_inplace(f_pm1)
    distinct_mags = len(set(int(round(abs(v))) for v in f_hat))
    if n <= 8:
        z2, tot2 = count_flat_2planes_exhaustive(F_bits)
    else:
        z2, tot2 = None, None
    u3 = exact_gowers_u3(f_pm1, max_samples=256 if n >= 9 else None, seed=42)
    return KloostermanAnalysis(
        n=n,
        forrelation_yes=phi_yes,
        forrelation_shifted_no=phi_no,
        distinct_walsh_magnitudes=distinct_mags,
        flat_2plane_count=z2,
        total_2plane_pairs=tot2,
        gowers_u3=u3,
    )


# ---------------------------------------------------------------------------
# Part 2: The Triple-Island P-Simulability Obstruction Functional Psi_BQP(U)
# ---------------------------------------------------------------------------


def build_pauli_group_matrices(n: int) -> list[np.ndarray]:
    """All 4^n tensor-product Pauli matrices {I, X, Y, Z}^{otimes n} on n qubits."""
    I2 = np.eye(2, dtype=np.complex128)
    X2 = np.array([[0, 1], [1, 0]], dtype=np.complex128)
    Y2 = np.array([[0, -1j], [1j, 0]], dtype=np.complex128)
    Z2 = np.array([[1, 0], [0, -1]], dtype=np.complex128)
    single = [I2, X2, Y2, Z2]
    mats = [np.array([[1.0 + 0j]])]
    for _ in range(n):
        mats = [np.kron(m, s) for m in mats for s in single]
    return mats


def build_majorana_operators(n: int) -> list[np.ndarray]:
    """2n Jordan-Wigner Majorana operators c_{2k} = Z^{<k} X_k, c_{2k+1} = Z^{<k} Y_k."""
    I2 = np.eye(2, dtype=np.complex128)
    X2 = np.array([[0, 1], [1, 0]], dtype=np.complex128)
    Y2 = np.array([[0, -1j], [1j, 0]], dtype=np.complex128)
    Z2 = np.array([[1, 0], [0, -1]], dtype=np.complex128)
    ops: list[np.ndarray] = []
    for k in range(n):
        factors_x = [Z2 if j < k else (X2 if j == k else I2) for j in range(n)]
        factors_y = [Z2 if j < k else (Y2 if j == k else I2) for j in range(n)]
        mx = factors_x[0]
        my = factors_y[0]
        for j in range(1, n):
            mx = np.kron(mx, factors_x[j])
            my = np.kron(my, factors_y[j])
        ops.append(mx)
        ops.append(my)
    return ops


@dataclass
class TripleIslandProfile:
    name: str
    branching_excess: float  # ||U||_{inf->inf} - 1  (== 0 iff signed permutation / MASA normalizer)
    channel_magic_m2: float  # -log2( (1/4^n) sum_{P, Q} (|Tr(P U Q U^dag)| / 2^n)^4 )  (== 0 iff Clifford)
    majorana_leakage: float  # 1 - (1/(2n)) sum_{a,b} (|Tr(c_a U c_b U^dag)| / 2^n)^2  (== 0 iff Matchgate/Gaussian)
    psi_bqp_product: float   # Product of all three: == 0 on the three islands; > 0 elsewhere, including simulable products


def evaluate_triple_island_functional(name: str, U: np.ndarray) -> TripleIslandProfile:
    """Compute exact (Branching, Channel Magic M_2, Majorana Non-Gaussianity) and their product."""
    dim = U.shape[0]
    n = dim.bit_length() - 1
    assert (1 << n) == dim

    # 1. Computational MASA Branching Excess: max_i sum_j |U_{ij}| - 1.0
    # Zero iff U is a monomial / signed-permutation matrix (e.g. any Toffoli/CNOT/X/Z circuit).
    branching = float(np.max(np.sum(np.abs(U), axis=1)) - 1.0)
    if abs(branching) < 1e-12:
        branching = 0.0

    # 2. Pauli-Channel Rényi-2 Stabilizer Magic M_2(U):
    # For a unitary U, T_{P, Q} = |Tr(P U Q U^dag)|^2 / 4^n is a doubly stochastic 4^n x 4^n matrix!
    # sum_{P, Q} T_{P, Q}^2 = 4^n iff T is a permutation matrix iff U is in the Clifford group!
    paulis = build_pauli_group_matrices(n)
    U_dag = U.conj().T
    conj_q = [U @ Q @ U_dag for Q in paulis]
    # Vectorize matrices of size 2^n x 2^n as rows of length 4^n for fast inner product Tr(P^dag M)
    P_mat = np.array([P.conj().reshape(-1) for P in paulis])  # (4^n, 4^n)
    C_mat = np.array([M.reshape(-1) for M in conj_q])         # (4^n, 4^n)
    T_pq = (np.abs(P_mat @ C_mat.T) ** 2) / (dim * dim)
    purity = float(np.sum(T_pq**2) / len(paulis))
    magic_m2 = float(-math.log2(min(1.0, max(purity, 1e-30))))
    if abs(magic_m2) < 1e-11:
        magic_m2 = 0.0

    # 3. Fermionic / Matchgate Non-Gaussianity (Majorana Linear-Subspace Leakage):
    # U is a free-fermion / extended-matchgate Gaussian unitary iff U c_b U^dag lies entirely
    # in span{c_0, ..., c_{2n-1}} for every Majorana c_b!
    majs = build_majorana_operators(n)
    M_vecs = np.array([c.conj().reshape(-1) for c in majs])   # (2n, 4^n)
    U_majs = np.array([(U @ c @ U_dag).reshape(-1) for c in majs])
    R_ab = np.abs(M_vecs @ U_majs.T) / dim                    # orthogonal 2n x 2n iff Gaussian
    retained = float(np.sum(R_ab**2) / (2 * n))
    maj_leak = max(0.0, 1.0 - retained)
    if abs(maj_leak) < 1e-12:
        maj_leak = 0.0

    psi = branching * magic_m2 * maj_leak
    return TripleIslandProfile(
        name=name,
        branching_excess=branching,
        channel_magic_m2=magic_m2,
        majorana_leakage=maj_leak,
        psi_bqp_product=psi,
    )


# ---------------------------------------------------------------------------
# Part 3: Classical dequantization of unmasked Kloosterman Forrelation
# ---------------------------------------------------------------------------
#
# Phi(f, g) = 2^{-3n/2} sum_y W_f(y) g(y) = E_y[ (W_f(y) / 2^{n/2}) g(y) ] for uniform y.
# For f(z) = (-1)^{Tr(a z^{-1})}, W_f at trace coordinate b is #E_{(ab)^2}(GF(2^n)) - 2^n
# (Lachaud-Wolfmann), and Hasse-Weil gives |W_f(b)| <= 1 + 2^{n/2+1}, so every sample lies in
# [-B, B] with B = 2 + 2^{-n/2}. Hoeffding: M = O(B^2 / eps^2 * log(1/delta)) samples estimate
# Phi to +-eps, and each sample costs one point count, which Schoof/SEA or Satoh's AGM do in
# poly(n) time. So the unmasked promise problem is in BPP. Hardness, if any, has to come from
# hiding the basis map y -> b (e.g. secret (A_1, A_2) in GL(n, F_2)^2 applied to the wires).


@dataclass
class GF2nTables:
    n: int
    poly: int
    exp: np.ndarray    # exp[k] = alpha^k, k in [0, 2^n - 2]
    log: np.ndarray    # log[alpha^k] = k (log[0] unused)
    trace: np.ndarray  # absolute trace Tr: GF(2^n) -> GF(2)


def gf2n_tables(n: int, poly: int | None = None) -> GF2nTables:
    poly = PRIM_POLYS[n] if poly is None else poly
    N = 1 << n
    exp = np.zeros(N - 1, dtype=np.int64)
    log = np.zeros(N, dtype=np.int64)
    cur = 1
    for k in range(N - 1):
        exp[k] = cur
        log[cur] = k
        cur = gf2n_mul(cur, 2, n, poly)
    if cur != 1:
        raise ValueError("polynomial is not primitive")
    return GF2nTables(n=n, poly=poly, exp=exp, log=log, trace=gf2n_trace_table(n, poly))


def elliptic_curve_point_count_fast(a: int, tables: GF2nTables) -> int:
    """Same count as `elliptic_curve_point_count_char2`, vectorized with log/antilog tables.

    Still O(2^n) work; it stands in for a poly(n) point counter (Schoof/SEA, Satoh AGM).
    """
    if a == 0:
        raise ValueError("a must be nonzero")
    N = 1 << tables.n
    order = N - 1
    xs = np.arange(1, N, dtype=np.int64)
    # a * x^{-2} = alpha^{log a - 2 log x}
    t = tables.exp[(tables.log[a] - 2 * tables.log[xs]) % order]
    rhs = xs ^ t
    return int(2 + 2 * np.count_nonzero(tables.trace[rhs] == 0))


def standard_to_trace_coordinates(n: int) -> np.ndarray:
    """Map y (standard dot-product basis) -> b with Tr(b z) = z . y, i.e. b = T^{-1} y."""
    poly = PRIM_POLYS[n]
    T_inv = gf2_mat_inv(gf2n_trace_matrix(n, poly))
    N = 1 << n
    out = np.zeros(N, dtype=np.int64)
    for y in range(N):
        out[y] = bits_lsb_to_int((T_inv @ int_to_bits_lsb(y, n)) & 1)
    return out


def kloosterman_walsh_via_point_counting(b: int, a_coef: int, tables: GF2nTables) -> int:
    """W_f(b) for f(z) = (-1)^{Tr(a_coef * z^{-1})}, b in trace coordinates, by one point count."""
    if b == 0:
        return 0  # sum_z (-1)^{Tr(a/z)} = 1 + sum_{u != 0} (-1)^{Tr u} = 0
    ab = gf2n_mul(a_coef, b, tables.n, tables.poly)
    return elliptic_curve_point_count_fast(gf2n_mul(ab, ab, tables.n, tables.poly), tables) - (1 << tables.n)


@dataclass
class ForrelationEstimate:
    estimate: float
    num_samples: int
    sample_bound: float       # B with every sample in [-B, B]
    hoeffding_halfwidth: float  # eps with P(|est - Phi| > eps) <= 0.01


def estimate_forrelation_via_point_counting(
    g_func,
    n: int,
    a_coef: int = 1,
    num_samples: int = 400,
    rng: np.random.Generator | None = None,
    y_to_b: np.ndarray | None = None,
) -> ForrelationEstimate:
    """Classical Hoeffding estimator of Phi(f, g) for f(z) = (-1)^{Tr(a_coef z^{-1})}.

    Draws y_1..y_M uniformly, evaluates W_f(y_j) by one point count each and g(y_j) by one
    query, and returns (1/M) sum_j W_f(y_j) g(y_j) / 2^{n/2}. `y_to_b` is the basis map from the
    standard coordinates of g to trace coordinates; it defaults to the unmasked map b = T^{-1} y.
    """
    if rng is None:
        rng = np.random.default_rng()
    tables = gf2n_tables(n)
    if y_to_b is None:
        y_to_b = standard_to_trace_coordinates(n)
    N = 1 << n
    scale = 2.0 ** (n / 2)
    ys = rng.integers(0, N, size=num_samples)
    total = 0.0
    for y in ys:
        w = kloosterman_walsh_via_point_counting(int(y_to_b[int(y)]), a_coef, tables)
        total += (w / scale) * float(g_func(int(y)))
    bound = 2.0 + 2.0 ** (-n / 2)
    halfwidth = bound * math.sqrt(2.0 * math.log(2.0 / 0.01) / num_samples)
    return ForrelationEstimate(
        estimate=total / num_samples,
        num_samples=num_samples,
        sample_bound=bound,
        hoeffding_halfwidth=halfwidth,
    )


# ---------------------------------------------------------------------------
# Part 4: Promise thresholds and valid NO instances
# ---------------------------------------------------------------------------
#
# Aaronson-Ambainis promise:      YES Phi >= 3/5,      NO |Phi| <= 1/100.
# Girish-Raz-Zhan (single copy):  YES Phi >= eps/2,    NO Phi <= eps/4,   eps = 1/(60 ln N).
# The fixed-shift NO pair (shift_delta = 1) has Phi = 0.166, 0.053, 0.0125 at n = 7, 10, 12,
# so it is not an AA NO instance at any tested n. Random relabelings of g are.

AA_YES_THRESHOLD = 3.0 / 5.0
AA_NO_THRESHOLD = 1.0 / 100.0


def grz_epsilon(n: int) -> float:
    return 1.0 / (60.0 * math.log(float(1 << n)))


def satisfies_aa_promise(phi: float) -> str | None:
    if phi >= AA_YES_THRESHOLD:
        return "YES"
    if abs(phi) <= AA_NO_THRESHOLD:
        return "NO"
    return None


def satisfies_grz_promise(phi: float, n: int) -> str | None:
    eps = grz_epsilon(n)
    if phi >= eps / 2:
        return "YES"
    if phi <= eps / 4:
        return "NO"
    return None


def random_permutation_no_instance(
    f_pm1: np.ndarray,
    g_pm1: np.ndarray,
    rng: np.random.Generator,
    max_abs_phi: float | None = None,
    max_tries: int = 1000,
) -> tuple[np.ndarray, float]:
    """NO baseline g_NO = g o pi for a uniformly random permutation pi of {0,1}^n.

    g_NO keeps the value distribution of g, and E[Phi(f, g_NO)^2] <= 1/N + O(1/N^2), so
    |Phi| = O(2^{-n/2}) typically. With `max_abs_phi`, resample until |Phi| <= max_abs_phi
    (rejection sampling from the NO side of a promise); raises if max_tries is exhausted.
    """
    for _ in range(max_tries):
        g_no = g_pm1[rng.permutation(g_pm1.shape[0])]
        phi = exact_forrelation_pm1(f_pm1, g_no)
        if max_abs_phi is None or abs(phi) <= max_abs_phi:
            return g_no, phi
    raise RuntimeError("no NO instance found within max_tries")
