"""Blue-Team Feng-Liao-Yang Annihilator Attack vs. Laurent Artin-Schreier Forrelation
& Basis-Free / Orbit-Invariant Triple-Island Obstruction Functional Psi_BQP_inv(U).

Probe 1 — Algebraic Immunity, Annihilators, and Higher-Genus Artin-Schreier Forrelation:
  1. Exact Algebraic Immunity AI(h) and annihilator subspace dimensions dim Ann_d(h),
     dim Ann_d(1 xor h) via uint64 bit-packed GF(2) Reed-Muller evaluation matrices,
     plus explicit annihilator witness reconstruction and GL(n, F_2) affine invariance.
  2. Explicit Feng-Liao-Yang / Nawaz-Gong-Gupta annihilator attack on bare Kloosterman
     h_Kloos(z) = Tr(z^{2^n - 2}). Feng-Liao-Yang give the UPPER bound
     AI(h_Kloos) <= ceil(2*sqrt(n)) - 2; we observe it holds with equality for n = 5..12
     (below ceil(n/2) at n = 9, 11, 12). Equality beyond n = 12 is not claimed.
  3. Laurent Artin-Schreier curves w^2 + w = L(z) + b*z with
     L(z) = sum_{j=1}^k a_j z^{-(2j-1)} + sum_{j=1}^m c_j z^{2j-1}:
       - Exact point-counting identity W_L(b) = #C_{L,b}(GF(2^n)) - 2^n (computable in
         deterministic O~(g^5 n^3) = poly(n) via Denef-Vercauteren / Lauder-Wan 2-adic
         Monsky-Washnitzer cohomology),
       - numerically Phi ~ sqrt(2/pi) ~= 0.797885 and E[X^4] ~ 3.0, consistent with a
         large-genus Gaussian limit (USp(2g) monodromy in characteristic 2 is a heuristic
         here, not proved), versus g=1 Sato-Tate 8/(3*pi) ~= 0.848826, E[X^4] -> 2.0,
       - Zero flat 2-planes, Theta(k*n) bits of key entropy, and optimal AI = ceil(n/2)
         across n = 5..12 (once balanced on odd n). Like the elliptic case, the unmasked
         pair is classically estimable by point counting the curves C_{L,b}.
  4. Carlet-Feng optimal-AI indicator function: achieves AI = ceil(n/2) and high
     Phi_{f, sgn(f_hat)} > 0.80. Its natural circuit needs discrete log in GF(2^n)*
     (quasi-polynomial classically); we know no poly-size circuit for f or sgn(f_hat),
     which is not a proof that none exists.

Probe 2 — Basis-Free / Orbit-Invariant Upgrade Psi_BQP_inv(U) & OTOC Cumulants:
  1. Concrete spoofing counterexamples that fool naive computational-basis Psi_BQP:
       - U_spoof_masa = H^{otimes n} @ Toffoli @ H^{otimes n} (X-basis MASA Toffoli),
       - U_spoof_perm_match = P_perm @ U_matchgate_1D @ P_perm^dag (permuted wire order),
       - Plus hidden local-Clifford MASA dequantization of composite n = 4 Kloosterman
         Forrelation (vs. prime n = 5 Kloosterman Forrelation surviving with Br_inv = 1.5).
  2. Orbit-minimized invariant functional:
       Psi_BQP_inv(U) = Br_inv(U) * M_2(U) * Mj_inv(U),
     where:
       - Br_inv(U) = min_{B_L, B_R in {I, H, H S^dag}^{otimes n}} (||B_L U B_R^dag||_{inf->inf} - 1)
         is the exact global minimum over ALL bilateral local Cliffords Cl_1^{otimes n} x Cl_1^{otimes n}
         (exploiting |Cl_1 / Mon_1| = 3 cosets: Z, X, Y eigenbases),
       - M_2(U) is bilateral Cl_n x Cl_n and S_n invariant identically,
       - Mj_inv(U) = min_{pi in S_n} MajoranaLeakage(P_pi U P_pi^dag), accompanied by the
         singular-value 4-fermion interaction spectrum 1 - sigma_a^2 and exact Majorana
         degree-k decomposition (k=1 Gaussian, k=3 4-fermion, even-k parity breaking).
  3. Basis-independent 4-point OTOC & Voiculescu 4th free cumulant analysis:
       - Exact Pauli-twirl identity: uniform all-Pauli OTOC average == 1 / 4^n identically,
       - Exact 8-point OTOC / magic theorem: 1 - E_{P,Q}[O_U(P,Q)^2] == 1 - 2^{-M_2(U)},
       - Exact Voiculescu mixed 4th free cumulant kappa_4(U P U^dag, Q, U P U^dag, Q) = O_U(P,Q) - 2 T_{P,Q}(U),
       - U(2)^{otimes n} x U(2)^{otimes n} x S_n invariant local-Pauli OTOC and bipartite
         operator entanglement 1 - OTOC_{A|B}(U).
  4. Psi_BQP_inv is still positive on tensor products of generic single-qubit gates
     ((T H T)^{(x)3} scores ~2.55). `psi_bqp_inv_entangled` multiplies it by
     min_q S_op^{(q)}(U), the least single-qubit-vs-rest operator Schmidt entropy, which sends
     those products to 0. It remains a necessary-condition filter: disjoint 2-qubit blocks
     G (x) G fool the single-qubit gate (cuts="all" removes them), and shallow or
     low-treewidth simulable circuits are entangled across every cut.
"""

from __future__ import annotations

from dataclasses import dataclass
import itertools
import math
import numpy as np

from .dyadic import DyadicMat
from .kloosterman_triple import (
    PRIM_POLYS,
    bits_lsb_to_int,
    build_kloosterman_schoof_pair,
    build_majorana_operators,
    build_pauli_group_matrices,
    count_flat_2planes_exhaustive,
    evaluate_triple_island_functional,
    exact_forrelation_pm1,
    exact_gowers_u3,
    fwht_inplace,
    gf2_mat_inv,
    gf2n_mul,
    gf2n_pow,
    gf2n_trace_matrix,
    gf2n_trace_table,
    int_to_bits_lsb,
)


# Primitive polynomials over GF(2) for n = 4..14 (root x = 2 has exact multiplicative order 2^n - 1)
PRIM_POLYS_EXT: dict[int, int] = {
    **PRIM_POLYS,
    13: 0b10000000011011,    # x^13 + x^4 + x^3 + x + 1
    14: 0b100010001000011,   # x^14 + x^10 + x^6 + x + 1
}

SATO_TATE_FORRELATION_LIMIT: float = 8.0 / (3.0 * math.pi)  # ~= 0.8488263631567752
GAUSSIAN_FORRELATION_LIMIT: float = math.sqrt(2.0 / math.pi)  # ~= 0.7978845608028654


# =============================================================================
# Part 1: Fast Bit-Packed GF(2) Linear Algebra & Exact Algebraic Immunity
# =============================================================================


def _pack_bool_rows_u64(mat: np.ndarray) -> np.ndarray:
    """Pack a (R, C) uint8/bool 0-1 matrix into (R, ceil(C/64)) uint64 bit-words."""
    R, C = mat.shape
    nwords = (C + 63) // 64
    padded = np.zeros((R, nwords * 64), dtype=np.uint8)
    padded[:, :C] = mat & 1
    bits = padded.reshape(R, nwords, 64).astype(np.uint64)
    shifts = np.arange(64, dtype=np.uint64)
    return np.sum(bits << shifts, axis=2)


def gf2_rank_packed(mat_bool: np.ndarray) -> int:
    """Exact rank over GF(2) using uint64 bit-packed row elimination."""
    R, C = mat_bool.shape
    if R == 0 or C == 0:
        return 0
    words = _pack_bool_rows_u64(mat_bool)
    rank = 0
    for c in range(C):
        w = c >> 6
        bit = np.uint64(1) << np.uint64(c & 63)
        col_mask = (words[rank:, w] & bit) != 0
        if not np.any(col_mask):
            continue
        piv = rank + int(np.argmax(col_mask))
        if piv != rank:
            words[[rank, piv]] = words[[piv, rank]]
        below = (words[rank + 1 :, w] & bit) != 0
        if np.any(below):
            words[rank + 1 :][below] ^= words[rank]
        rank += 1
        if rank == R:
            break
    return rank


def gf2_rref_and_nullspace_packed(
    mat_bool: np.ndarray, max_basis: int | None = None
) -> tuple[int, np.ndarray]:
    """Compute exact (rank, nullspace_basis) over GF(2) where basis rows v satisfy mat @ v == 0.

    Returns (rank, basis) with basis shape (k, C) uint8 where k = C - rank (or capped at max_basis).
    """
    R, C = mat_bool.shape
    if C == 0:
        return 0, np.zeros((0, 0), dtype=np.uint8)
    if R == 0:
        k = C if max_basis is None else min(C, max_basis)
        return 0, np.eye(C, dtype=np.uint8)[:k]
    words = _pack_bool_rows_u64(mat_bool)
    pivots: list[int] = []
    rank = 0
    for c in range(C):
        w = c >> 6
        bit = np.uint64(1) << np.uint64(c & 63)
        col_mask = (words[rank:, w] & bit) != 0
        if not np.any(col_mask):
            continue
        piv = rank + int(np.argmax(col_mask))
        if piv != rank:
            words[[rank, piv]] = words[[piv, rank]]
        all_mask = (words[:, w] & bit) != 0
        all_mask[rank] = False
        if np.any(all_mask):
            words[all_mask] ^= words[rank]
        pivots.append(c)
        rank += 1
        if rank == R:
            break
    pivot_set = set(pivots)
    free_cols = [c for c in range(C) if c not in pivot_set]
    if max_basis is not None:
        free_cols = free_cols[:max_basis]
    basis = np.zeros((len(free_cols), C), dtype=np.uint8)
    for idx, fc in enumerate(free_cols):
        basis[idx, fc] = 1
        fw = fc >> 6
        fbit = np.uint64(1) << np.uint64(fc & 63)
        for row_i, pc in enumerate(pivots):
            if words[row_i, fw] & fbit:
                basis[idx, pc] = 1
    return rank, basis


def monomials_up_to_degree(n: int, d: int) -> np.ndarray:
    """Return sorted bitmasks of all n-variable Boolean monomials of degree <= d."""
    N = 1 << n
    xs = np.arange(N, dtype=np.uint32)
    pc = np.array([int(x).bit_count() for x in range(N)], dtype=np.uint8)
    return xs[pc <= d]


def eval_anf_from_masks(n: int, monomial_masks: list[int] | np.ndarray) -> np.ndarray:
    """Evaluate ANF polynomial q(x) = xor_{m in monomial_masks} prod_{i in m} x_i on all 2^n inputs."""
    N = 1 << n
    xs = np.arange(N, dtype=np.uint32)
    out = np.zeros(N, dtype=np.uint8)
    for m in monomial_masks:
        out ^= ((xs & np.uint32(m)) == np.uint32(m)).astype(np.uint8)
    return out


def anf_degree(tt: np.ndarray) -> int:
    """Exact algebraic degree of Boolean truth table tt (indexed by LSB bitmasks 0..2^n-1)."""
    a = (tt.copy() & 1).astype(np.uint8)
    N = len(a)
    h = 1
    while h < N:
        a = a.reshape(-1, 2 * h)
        a[:, h:] ^= a[:, :h]
        a = a.reshape(N)
        h <<= 1
    nz = np.nonzero(a)[0]
    if len(nz) == 0:
        return 0
    return max(int(idx).bit_count() for idx in nz)


@dataclass
class AnnihilatorProfile:
    n: int
    algebraic_immunity: int
    optimal_ai: int
    hamming_weight: int
    is_balanced: bool
    # Each row: (degree d, num_monomials M(n, d), dim Ann_d(h), dim Ann_d(1 xor h))
    degree_table: list[tuple[int, int, int, int]]
    witness_degree: int
    witness_target: str  # "h" if q*h==0 else "1^h" if q*(1^h)==0
    witness_monomial_masks: list[int]


def exact_algebraic_immunity(
    tt: np.ndarray,
    max_d: int | None = None,
    min_d: int = 0,
    extract_witness: bool = True,
) -> AnnihilatorProfile:
    """Compute exact Algebraic Immunity AI(h) and annihilator subspace dimensions over GF(2).

    A nonzero Boolean function q of degree <= d annihilates h iff q(x) = 0 for all x in supp(h).
    Equivalently, its ANF coefficient vector lies in the GF(2) nullspace of the Reed-Muller
    evaluation matrix E_d(supp(h)).
    """
    N = len(tt)
    n = N.bit_length() - 1
    assert (1 << n) == N
    opt = (n + 1) // 2
    if max_d is None:
        max_d = opt
    tt_u8 = (tt & 1).astype(np.uint8)
    supp1 = np.nonzero(tt_u8 == 1)[0].astype(np.uint32)
    supp0 = np.nonzero(tt_u8 == 0)[0].astype(np.uint32)
    hw = int(len(supp1))

    ai: int | None = None
    degree_table: list[tuple[int, int, int, int]] = []
    witness_target = ""
    witness_masks: list[int] = []

    for d in range(min_d, max_d + 1):
        mons = monomials_up_to_degree(n, d)
        M = len(mons)
        E1 = ((supp1[:, None] & mons[None, :]) == mons[None, :]).astype(np.uint8)
        E0 = ((supp0[:, None] & mons[None, :]) == mons[None, :]).astype(np.uint8)
        if ai is None and extract_witness:
            r1, b1 = gf2_rref_and_nullspace_packed(E1, max_basis=1)
            r0, b0 = gf2_rref_and_nullspace_packed(E0, max_basis=1)
            d1 = M - r1
            d0 = M - r0
            if d1 > 0:
                ai = d
                witness_target = "h"
                witness_masks = [int(mons[i]) for i in np.nonzero(b1[0])[0]]
            elif d0 > 0:
                ai = d
                witness_target = "1^h"
                witness_masks = [int(mons[i]) for i in np.nonzero(b0[0])[0]]
        else:
            d1 = M - gf2_rank_packed(E1)
            d0 = M - gf2_rank_packed(E0)
            if ai is None and (d1 > 0 or d0 > 0):
                ai = d
                witness_target = "h" if d1 > 0 else "1^h"
        degree_table.append((d, M, d1, d0))

    if ai is None:
        ai = opt
    return AnnihilatorProfile(
        n=n,
        algebraic_immunity=ai,
        optimal_ai=opt,
        hamming_weight=hw,
        is_balanced=(hw == (N // 2)),
        degree_table=degree_table,
        witness_degree=ai,
        witness_target=witness_target,
        witness_monomial_masks=witness_masks,
    )


def apply_gl_affine_transform(
    tt: np.ndarray, L: np.ndarray, shift: int = 0
) -> np.ndarray:
    """Return truth table of h_{L, shift}(x) = h(L x xor shift) for invertible L in GL(n, F_2)."""
    N = len(tt)
    n = N.bit_length() - 1
    assert L.shape == (n, n)
    col_masks = [bits_lsb_to_int(L[:, i] & 1) for i in range(n)]
    mapped = np.zeros(N, dtype=np.int64)
    for x in range(N):
        y = shift
        tmp = x
        bit = 0
        while tmp:
            if tmp & 1:
                y ^= col_masks[bit]
            tmp >>= 1
            bit += 1
        mapped[x] = y
    return tt[mapped].copy()


def random_gl_n_matrix(n: int, rng: np.random.Generator) -> np.ndarray:
    """Sample a uniformly random invertible matrix L in GL(n, F_2)."""
    while True:
        L = rng.integers(0, 2, size=(n, n), dtype=np.uint8)
        if gf2_rank_packed(L) == n:
            return L


def feng_liao_yang_bound(n: int) -> int:
    """Exact Feng-Liao-Yang / Nawaz-Gong-Gupta algebraic immunity of Tr(z^{2^n-2}):
    min_{a * b >= n} (a + b - 2) == ceil(2 * sqrt(n)) - 2.
    """
    best = n
    for a in range(1, n + 1):
        b = (n + a - 1) // a
        best = min(best, a + b - 2)
    return best


def construct_feng_liao_yang_annihilator(
    n: int, c_coeff: int = 1
) -> tuple[np.ndarray, int, int]:
    """Explicitly construct the analytic Feng-Liao-Yang low-degree annihilator of bare Kloosterman.

    Pick a, b with a*b >= n minimizing d = a + b - 2 = ceil(2*sqrt(n)) - 2, and choose
    exponent e = sum_{r=0}^{a-1} 2^{pos_r} with cyclic gaps <= b. Then
        q_1(z) = Tr(c * z^e) has degree a,
        q_2(z) = q_1(z) * h_Kloos(z) has degree <= a + b - 2,
    so q(z) = q_1(z) * (1 xor h_Kloos(z)) has degree <= ceil(2*sqrt(n)) - 2 and q * h_Kloos == 0.
    """
    poly = PRIM_POLYS_EXT[n]
    N = 1 << n
    tr = gf2n_trace_table(n, poly)
    h_kloos = build_kloosterman_tt(n)

    best_pair = min(
        ((a + ((n + a - 1) // a) - 2, a, (n + a - 1) // a) for a in range(1, n + 1)),
        key=lambda t: (t[0], t[1]),
    )
    _, a, _b = best_pair
    base_gap = n // a
    rem = n % a
    positions: list[int] = []
    cur = 0
    for r in range(a):
        positions.append(cur)
        cur += base_gap + (1 if r < rem else 0)
    exponent_e = sum(1 << p for p in positions)

    q1 = np.zeros(N, dtype=np.uint8)
    for z in range(1, N):
        ze = gf2n_pow(z, exponent_e, n, poly)
        q1[z] = tr[gf2n_mul(c_coeff, ze, n, poly)]
    q_tt = q1 & (1 ^ h_kloos)
    if not np.any(q_tt):
        for c_alt in range(1, N):
            for z in range(1, N):
                ze = gf2n_pow(z, exponent_e, n, poly)
                q1[z] = tr[gf2n_mul(c_alt, ze, n, poly)]
            q_tt = q1 & (1 ^ h_kloos)
            if np.any(q_tt):
                break
    return q_tt, anf_degree(q_tt), exponent_e


# =============================================================================
# Part 2: Bare Kloosterman vs. Laurent Artin-Schreier Curves vs. Carlet-Feng
# =============================================================================


def build_kloosterman_tt(n: int) -> np.ndarray:
    """Truth table of bare Kloosterman Boolean function h_Kloos(z) = Tr(z^{2^n - 2})."""
    poly = PRIM_POLYS_EXT[n]
    N = 1 << n
    tr = gf2n_trace_table(n, poly)
    tt = np.zeros(N, dtype=np.uint8)
    for z in range(1, N):
        tt[z] = tr[gf2n_pow(z, N - 2, n, poly)]
    return tt


def eval_laurent_poly(
    z: int, a_coeffs: list[int], c_coeffs: list[int], n: int, poly: int
) -> int:
    """Evaluate L(z) = sum_{j=1}^k a_j z^{-(2j-1)} + sum_{j=1}^m c_j z^{2j-1} in GF(2^n) for z != 0."""
    if z == 0:
        return 0
    N = 1 << n
    z_inv = gf2n_pow(z, N - 2, n, poly)
    z_inv2 = gf2n_mul(z_inv, z_inv, n, poly)
    z2 = gf2n_mul(z, z, n, poly)
    val = 0
    cur_neg = z_inv
    for a in a_coeffs:
        if a:
            val ^= gf2n_mul(a, cur_neg, n, poly)
        cur_neg = gf2n_mul(cur_neg, z_inv2, n, poly)
    cur_pos = z
    for c in c_coeffs:
        if c:
            val ^= gf2n_mul(c, cur_pos, n, poly)
        cur_pos = gf2n_mul(cur_pos, z2, n, poly)
    return val


def build_laurent_artin_schreier_tt(
    n: int, a_coeffs: list[int], c_coeffs: list[int]
) -> np.ndarray:
    """Truth table of h_L(z) = Tr_{GF(2^n)/GF(2)}(L(z)) with convention L(0) = 0."""
    poly = PRIM_POLYS_EXT[n]
    N = 1 << n
    tr = gf2n_trace_table(n, poly)
    tt = np.zeros(N, dtype=np.uint8)
    for z in range(1, N):
        tt[z] = tr[eval_laurent_poly(z, a_coeffs, c_coeffs, n, poly)]
    return tt


def artin_schreier_curve_point_count(
    a_coeffs: list[int],
    c_coeffs: list[int],
    b: int,
    n: int,
    poly: int | None = None,
    tr: np.ndarray | None = None,
) -> tuple[int, int]:
    """Exact #C_{L,b}(GF(2^n)) and Hasse-Arf genus g for smooth projective Artin-Schreier curve
        C_{L,b} : w^2 + w = L(z) + b * z
    over GF(2^n). On large fields, Denef-Vercauteren / Lauder-Wan 2-adic Monsky-Washnitzer
    cohomology computes this integer in deterministic O~(g^5 n^3) = poly(n) time.
    """
    if poly is None:
        poly = PRIM_POLYS_EXT[n]
    if tr is None:
        tr = gf2n_trace_table(n, poly)
    N = 1 << n
    c_eff = list(c_coeffs) if c_coeffs else [0]
    c_eff[0] ^= b

    m0 = 0
    for j, a in enumerate(a_coeffs, start=1):
        if a != 0:
            m0 = 2 * j - 1
    minf = 0
    for j, c in enumerate(c_eff, start=1):
        if c != 0:
            minf = 2 * j - 1

    pts_0 = 1 if m0 > 0 else 2
    pts_inf = 1 if minf > 0 else 2
    ram_sum = (m0 + 1 if m0 > 0 else 0) + (minf + 1 if minf > 0 else 0)
    genus = max(0, ram_sum // 2 - 1)

    pts = pts_0 + pts_inf
    for z in range(1, N):
        rhs = eval_laurent_poly(z, a_coeffs, c_eff, n, poly)
        if tr[rhs] == 0:
            pts += 2
    return pts, genus


def build_laurent_forrelation_pair(
    n: int,
    a_coeffs: list[int],
    c_coeffs: list[int],
    shift_delta: int = 0,
) -> tuple[np.ndarray, np.ndarray, np.ndarray]:
    """Construct (F_bits, f_pm1, g_pm1) in standard dot-product coordinates x . y where:
      - F(z) = Tr(L(z)), f(z) = (-1)^{F(z)}
      - b(y) = T^{-1}(y) xor shift_delta
      - g(y) = sgn(W_L(b(y))) = sgn(#C_{L, b(y)}(GF(2^n)) - 2^n)  (when ramified at 0 and inf).
    """
    poly = PRIM_POLYS_EXT[n]
    N = 1 << n
    T = gf2n_trace_matrix(n, poly)
    F_bits = build_laurent_artin_schreier_tt(n, a_coeffs, c_coeffs)
    f_pm1 = np.where(F_bits == 1, -1.0, 1.0)
    f_hat_std = fwht_inplace(f_pm1)

    if shift_delta == 0:
        g_pm1 = np.where(f_hat_std >= 0.0, 1.0, -1.0)
        return F_bits, f_pm1, g_pm1

    y_shift = bits_lsb_to_int((T @ int_to_bits_lsb(shift_delta, n)) & 1)
    idx = np.arange(N, dtype=np.int64) ^ y_shift
    g_pm1 = np.where(f_hat_std[idx] >= 0.0, 1.0, -1.0)
    return F_bits, f_pm1, g_pm1


def find_balanced_linear_shifts(n: int, tt: np.ndarray, limit: int = 32) -> list[int]:
    """Return linear shifts c_1 in GF(2^n) for which Tr(L(z) + c_1*z) is exactly balanced."""
    poly = PRIM_POLYS_EXT[n]
    T_inv = gf2_mat_inv(gf2n_trace_matrix(n, poly))
    f = np.where(tt == 1, -1.0, 1.0)
    w = fwht_inplace(f)
    zeros = np.nonzero(np.abs(w) < 0.5)[0]
    shifts: list[int] = []
    for y in zeros[:limit]:
        b = bits_lsb_to_int((T_inv @ int_to_bits_lsb(int(y), n)) & 1)
        shifts.append(b)
    return shifts


def find_balanced_optimal_ai_laurent(
    n: int,
    base_a: list[int],
    base_c: list[int],
    max_candidates: int = 24,
) -> tuple[int, np.ndarray, AnnihilatorProfile]:
    """Search balanced linear shifts c_1 (where #C_{L, c_1}(GF(2^n)) == 2^n) to find
    a balanced Laurent Artin-Schreier function achieving optimal AI == ceil(n/2).

    On odd n, balance is necessary for AI == (n+1)/2 because M(n, (n-1)/2) == 2^{n-1}
    exactly; any unbalanced function has |supp| < 2^{n-1} on one side and trivial
    degree-(n-1)/2 annihilators.
    """
    opt = (n + 1) // 2
    tt0 = build_laurent_artin_schreier_tt(n, base_a, base_c)
    shifts = find_balanced_linear_shifts(n, tt0, limit=max_candidates)
    best_result: tuple[int, np.ndarray, AnnihilatorProfile] | None = None
    for s in shifts:
        c_use = [s] + list(base_c[1:])
        tt = build_laurent_artin_schreier_tt(n, base_a, c_use)
        prof = exact_algebraic_immunity(tt, min_d=max(0, opt - 1), max_d=opt, extract_witness=False)
        if prof.algebraic_immunity == opt:
            full_prof = exact_algebraic_immunity(
                tt, min_d=(1 if n <= 10 else opt - 1), max_d=opt, extract_witness=(n <= 10)
            )
            return s, tt, full_prof
        if best_result is None:
            best_result = (s, tt, prof)
    if best_result is not None:
        return best_result
    prof0 = exact_algebraic_immunity(tt0, min_d=1, max_d=opt, extract_witness=True)
    return (base_c[0] if base_c else 0), tt0, prof0


def build_carlet_feng_tt(n: int) -> np.ndarray:
    """Carlet-Feng (2008) optimal-AI Boolean function on GF(2^n):
    indicator of {0, 1, alpha, alpha^2, ..., alpha^{2^{n-1} - 2}} for primitive alpha = x (int 2).
    Provably balanced with exact AI == ceil(n/2) for all n >= 1, yet neither f (requires DLOG)
    nor sgn(f_hat) (incomplete character sum) admits a known poly-size white-box circuit.
    """
    poly = PRIM_POLYS_EXT[n]
    N = 1 << n
    tt = np.zeros(N, dtype=np.uint8)
    tt[0] = 1
    cur = 1
    for _ in range(N // 2 - 1):
        tt[cur] = 1
        cur = gf2n_mul(cur, 2, n, poly)
    return tt


def laurent_key_entropy_bits(n: int, k_neg: int, k_pos: int) -> float:
    """Effective key entropy (in bits) of L(z) = sum_{j=1}^{k_neg} a_j z^{-(2j-1)} + sum_{j=1}^{k_pos} c_j z^{2j-1}
    modulo the field-scaling action z -> lambda*z (n bits) and Frobenius z -> z^{2^r} (log2 n bits).
    Returns max(0, (k_neg + k_pos - 1) * n - log2(n)).
    """
    total_params = k_neg + k_pos
    return max(0.0, (total_params - 1) * n - math.log2(n))


@dataclass
class ArtinSchreierSpectrum:
    label: str
    n: int
    generic_genus: int
    forrelation_yes: float
    forrelation_shifted_no: float
    fourth_moment_m4: float
    max_normalized_walsh: float
    distinct_walsh_mags: int
    flat_2plane_count: int | None
    total_2plane_pairs: int | None
    gowers_u3: float
    hamming_weight: int


def analyze_laurent_forrelation(
    label: str,
    n: int,
    a_coeffs: list[int],
    c_coeffs: list[int],
    generic_genus: int,
    check_flat_up_to: int = 8,
) -> ArtinSchreierSpectrum:
    """Compute exact Forrelation (YES & shifted NO), Katz-Sarnak 4th moment, flat 2-planes, and Gowers U^3."""
    F_bits, f_pm1, g_yes = build_laurent_forrelation_pair(n, a_coeffs, c_coeffs, shift_delta=0)
    _, _, g_no = build_laurent_forrelation_pair(n, a_coeffs, c_coeffs, shift_delta=1)
    phi_yes = exact_forrelation_pm1(f_pm1, g_yes)
    phi_no = exact_forrelation_pm1(f_pm1, g_no)
    N = 1 << n
    f_hat = fwht_inplace(f_pm1)
    x_norm = f_hat / math.sqrt(N)
    m4 = float(np.mean(x_norm**4))
    max_x = float(np.max(np.abs(x_norm)))
    distinct_mags = len(set(int(round(abs(v))) for v in f_hat))
    if n <= check_flat_up_to:
        z2, tot2 = count_flat_2planes_exhaustive(F_bits)
    else:
        z2, tot2 = None, None
    u3 = exact_gowers_u3(f_pm1, max_samples=256 if n >= 9 else None, seed=42)
    return ArtinSchreierSpectrum(
        label=label,
        n=n,
        generic_genus=generic_genus,
        forrelation_yes=phi_yes,
        forrelation_shifted_no=phi_no,
        fourth_moment_m4=m4,
        max_normalized_walsh=max_x,
        distinct_walsh_mags=distinct_mags,
        flat_2plane_count=z2,
        total_2plane_pairs=tot2,
        gowers_u3=u3,
        hamming_weight=int(np.sum(F_bits)),
    )


def usp_haar_trace_moments(
    g: int, n_samples: int = 300_000, seed: int = 0
) -> tuple[float, float]:
    """Compute (E[|Tr(A)|], E[Tr(A)^4]) for Haar-random A in USp(2g) via Weyl integration.

    By Katz-Sarnak equidistribution, genus-g Artin-Schreier families with symplectic monodromy
    USp(2g) have normalized Frobenius traces matching Tr(A):
      - g = 1 (USp(2) = SU(2)): E[|Tr|] = 8/(3*pi) ~= 0.848826, E[Tr^4] = 2.0 (Sato-Tate)
      - g = 2 (USp(4)):         E[|Tr|] ~= 0.79056,             E[Tr^4] = 3.0
      - g >= 3 (USp(2g)):       E[|Tr|] -> sqrt(2/pi) ~= 0.797885, E[Tr^4] = 3.0 (Gaussian)
    """
    if g == 1:
        return SATO_TATE_FORRELATION_LIMIT, 2.0
    rng = np.random.default_rng(seed)
    t = rng.uniform(0.0, math.pi, size=(n_samples, g))
    c = np.cos(t)
    w = np.prod(np.sin(t) ** 2, axis=1)
    for j in range(g):
        for k in range(j + 1, g):
            w *= (c[:, j] - c[:, k]) ** 2
    tr = 2.0 * np.sum(c, axis=1)
    Z = float(np.sum(w))
    return float(np.sum(w * np.abs(tr)) / Z), float(np.sum(w * (tr**4)) / Z)


# =============================================================================
# Part 3: Basis-Free / Orbit-Invariant Psi_BQP_inv(U) & OTOC / Voiculescu
# =============================================================================

_I2 = np.eye(2, dtype=np.complex128)
_X2 = np.array([[0, 1], [1, 0]], dtype=np.complex128)
_Y2 = np.array([[0, -1j], [1j, 0]], dtype=np.complex128)
_Z2 = np.array([[1, 0], [0, -1]], dtype=np.complex128)
_H2 = np.array([[1, 1], [1, -1]], dtype=np.complex128) / math.sqrt(2.0)
_S2 = np.array([[1, 0], [0, 1j]], dtype=np.complex128)
_SWAP4 = np.array(
    [[1, 0, 0, 0], [0, 0, 1, 0], [0, 1, 0, 0], [0, 0, 0, 1]], dtype=np.complex128
)
_CZ4 = np.diag([1.0, 1.0, 1.0, -1.0]).astype(np.complex128)

# Exact coset representatives of Mon_1 \ Cl_1 (|Cl_1| = 24, |Mon_1| = 8 => 3 stabilizer bases: Z, X, Y)
LOCAL_CLIFFORD_COSET_REPS: tuple[np.ndarray, np.ndarray, np.ndarray] = (
    _I2,                 # 0: Z-eigenbasis
    _H2,                 # 1: X-eigenbasis
    _H2 @ _S2.conj().T,  # 2: Y-eigenbasis
)
LOCAL_CLIFFORD_BASIS_NAMES: tuple[str, str, str] = ("Z", "X", "Y")


def kron_all(mats: list[np.ndarray]) -> np.ndarray:
    out = mats[0]
    for m in mats[1:]:
        out = np.kron(out, m)
    return out


def qubit_perm_matrix(perm: tuple[int, ...]) -> np.ndarray:
    """2^n x 2^n permutation unitary P_perm mapping |b_0 ... b_{n-1}> -> |b_{perm[0]} ... b_{perm[n-1]}>."""
    n = len(perm)
    N = 1 << n
    P = np.zeros((N, N), dtype=np.complex128)
    for x in range(N):
        bits = [(x >> (n - 1 - q)) & 1 for q in range(n)]
        y = 0
        for q in range(n):
            y = (y << 1) | bits[perm[q]]
        P[y, x] = 1.0
    return P


def two_qubit_gate_on(gate4: np.ndarray, q0: int, q1: int, n: int) -> np.ndarray:
    """Embed a 2-qubit unitary gate4 acting on ordered qubits (q0, q1) inside n qubits."""
    assert q0 != q1 and 0 <= q0 < n and 0 <= q1 < n
    rest = [q for q in range(n) if q not in (q0, q1)]
    perm = tuple([q0, q1] + rest)
    P = qubit_perm_matrix(perm)
    full = np.kron(gate4.astype(np.complex128), np.eye(1 << (n - 2), dtype=np.complex128))
    return P.conj().T @ full @ P


def build_matchgate_2q(theta_even: float, theta_odd: float) -> np.ndarray:
    """2-qubit matchgate G(A, B) with det(A) = det(B) = +1 (SO(2) blocks on {|00>,|11>} and {|01>,|10>})."""
    return np.array(
        [
            [math.cos(theta_even), 0.0, 0.0, -math.sin(theta_even)],
            [0.0, math.cos(theta_odd), -math.sin(theta_odd), 0.0],
            [0.0, math.sin(theta_odd), math.cos(theta_odd), 0.0],
            [math.sin(theta_even), 0.0, 0.0, math.cos(theta_even)],
        ],
        dtype=np.complex128,
    )


def local_clifford_min_branching(
    U: np.ndarray,
    exact: bool = True,
    restarts: int = 16,
    seed: int = 0,
) -> tuple[float, tuple[int, ...], tuple[int, ...]]:
    """Minimize || C_L U C_R ||_{inf->inf} - 1 over ALL bilateral local Cliffords Cl_1^{otimes n}.

    Because ||M A||_{inf->inf} == ||A M||_{inf->inf} == ||A||_{inf->inf} for every monomial
    unitary M in Mon_1^{otimes n}, the global minimum over all 24^{2n} local Clifford pairs
    reduces EXACTLY to the 3^n x 3^n coset product {I, H, H S^dag}^{otimes n} x {I, H, S H}^{otimes n}.

    When exact=True (recommended for n <= 5), performs exact exhaustive minimization.
    When exact=False, runs multi-start greedy coordinate descent over single-qubit frames.
    """
    U_c = np.asarray(U, dtype=np.complex128)
    dim = U_c.shape[0]
    n = dim.bit_length() - 1
    assert (1 << n) == dim

    if exact:
        tups = list(itertools.product(range(3), repeat=n))
        frames = np.array(
            [kron_all([LOCAL_CLIFFORD_COSET_REPS[i] for i in tup]) for tup in tups],
            dtype=np.complex128,
        )
        LU = np.einsum("aij,jk->aik", frames, U_c)
        Rd = np.conj(np.transpose(frames, (0, 2, 1)))
        best = float("inf")
        best_l = (0,) * n
        best_r = (0,) * n
        for li in range(len(frames)):
            M = np.einsum("ij,bjk->bik", LU[li], Rd)
            vals = np.max(np.sum(np.abs(M), axis=2), axis=1) - 1.0
            ri = int(np.argmin(vals))
            val = float(vals[ri])
            if val < best:
                best = val
                best_l = tups[li]
                best_r = tups[ri]
                if best < 1e-12:
                    return 0.0, best_l, best_r
        return (0.0 if abs(best) < 1e-12 else best), best_l, best_r

    rng = np.random.default_rng(seed)

    def _eval_pair(tl: list[int], tr: list[int]) -> float:
        BL = kron_all([LOCAL_CLIFFORD_COSET_REPS[i] for i in tl])
        BR = kron_all([LOCAL_CLIFFORD_COSET_REPS[i] for i in tr])
        M = BL @ U_c @ BR.conj().T
        return float(np.max(np.sum(np.abs(M), axis=1)) - 1.0)

    global_best = float("inf")
    global_l = (0,) * n
    global_r = (0,) * n
    init_seeds: list[tuple[list[int], list[int]]] = [
        ([0] * n, [0] * n),
        ([1] * n, [1] * n),
        ([2] * n, [2] * n),
    ]
    for _ in range(max(0, restarts - 3)):
        init_seeds.append(
            (rng.integers(0, 3, size=n).tolist(), rng.integers(0, 3, size=n).tolist())
        )
    for tl, tr in init_seeds:
        cur_val = _eval_pair(tl, tr)
        improved = True
        while improved:
            improved = False
            for q in range(n):
                orig = tl[q]
                for cand in (0, 1, 2):
                    if cand == orig:
                        continue
                    tl[q] = cand
                    v = _eval_pair(tl, tr)
                    if v + 1e-12 < cur_val:
                        cur_val = v
                        orig = cand
                        improved = True
                tl[q] = orig
            for q in range(n):
                orig = tr[q]
                for cand in (0, 1, 2):
                    if cand == orig:
                        continue
                    tr[q] = cand
                    v = _eval_pair(tl, tr)
                    if v + 1e-12 < cur_val:
                        cur_val = v
                        orig = cand
                        improved = True
                tr[q] = orig
        if cur_val < global_best:
            global_best = cur_val
            global_l = tuple(tl)
            global_r = tuple(tr)
            if global_best < 1e-12:
                return 0.0, global_l, global_r
    return (0.0 if abs(global_best) < 1e-12 else global_best), global_l, global_r


def build_majorana_graded_basis(n: int) -> dict[int, np.ndarray]:
    """Build orthonormal Hermitian Majorana-product operator bases grouped by degree k in 0..2n.

    Returns dict mapping degree k -> array of shape (comb(2n, k), 4^n) containing vectorized
    conjugate operators c_S^dag so inner product with vec(M) / 2^n gives Tr(c_S^dag M) / 2^n.
    """
    majs = build_majorana_operators(n)
    dim = 1 << n
    eye = np.eye(dim, dtype=np.complex128)
    by_deg: dict[int, list[np.ndarray]] = {k: [] for k in range(2 * n + 1)}
    for k in range(2 * n + 1):
        phase = (1j) ** ((k * (k - 1)) // 2)
        for subset in itertools.combinations(range(2 * n), k):
            op = eye
            for idx in subset:
                op = op @ majs[idx]
            op = phase * op
            by_deg[k].append(op.conj().reshape(-1))
    return {k: np.array(vecs, dtype=np.complex128) for k, vecs in by_deg.items()}


def majorana_degree_profile(
    U: np.ndarray,
    perm: tuple[int, ...] | None = None,
    graded_basis: dict[int, np.ndarray] | None = None,
) -> tuple[float, np.ndarray, dict[int, float]]:
    """Compute Majorana leakage, singular-value interaction spectrum (1 - sigma_a^2),
    and full Majorana degree-k weight distribution W_k(U) for wire ordering `perm`.

    - W_1 == 1 iff U is free-fermion Gaussian in ordering `perm`.
    - W_3 captures 4-fermion interaction leakage (c_a -> c_i c_j c_l).
    - sum_{k even} W_k == 0 iff U preserves total fermion parity Z^{otimes n}.
    """
    U_c = np.asarray(U, dtype=np.complex128)
    dim = U_c.shape[0]
    n = dim.bit_length() - 1
    if perm is not None and perm != tuple(range(n)):
        P = qubit_perm_matrix(perm)
        U_eff = P @ U_c @ P.conj().T
    else:
        U_eff = U_c
    U_dag = U_eff.conj().T
    majs = build_majorana_operators(n)
    U_majs = np.array([(U_eff @ c @ U_dag).reshape(-1) for c in majs], dtype=np.complex128)
    M_vecs = np.array([c.conj().reshape(-1) for c in majs], dtype=np.complex128)
    R_ab = (M_vecs @ U_majs.T) / dim
    svals = np.linalg.svd(R_ab, compute_uv=False)
    interaction_spec = np.clip(1.0 - svals**2, 0.0, 1.0)
    leak = float(np.mean(interaction_spec))
    if abs(leak) < 1e-12:
        leak = 0.0
        interaction_spec = np.zeros_like(interaction_spec)

    if graded_basis is None:
        graded_basis = build_majorana_graded_basis(n)
    deg_weights: dict[int, float] = {}
    for k, basis_k in graded_basis.items():
        overlaps = (basis_k @ U_majs.T) / dim
        w_k = float(np.sum(np.abs(overlaps) ** 2) / (2 * n))
        deg_weights[k] = 0.0 if abs(w_k) < 1e-12 else w_k
    return leak, interaction_spec, deg_weights


def perm_min_majorana_leakage(
    U: np.ndarray,
) -> tuple[float, tuple[int, ...], np.ndarray, dict[int, float]]:
    """Minimize Majorana linear-subspace leakage over ALL n! Jordan-Wigner wire orderings pi in S_n.

    Returns (min_leakage, best_perm, interaction_spectrum, majorana_degree_weights_at_best_perm).
    """
    U_c = np.asarray(U, dtype=np.complex128)
    dim = U_c.shape[0]
    n = dim.bit_length() - 1
    majs = build_majorana_operators(n)
    M_vecs = np.array([c.conj().reshape(-1) for c in majs], dtype=np.complex128)

    best_leak = float("inf")
    best_perm = tuple(range(n))
    for perm in itertools.permutations(range(n)):
        P = qubit_perm_matrix(perm)
        Up = P @ U_c @ P.conj().T
        Up_dag = Up.conj().T
        U_majs = np.array([(Up @ c @ Up_dag).reshape(-1) for c in majs], dtype=np.complex128)
        R_ab = (M_vecs @ U_majs.T) / dim
        leak = max(0.0, 1.0 - float(np.sum(np.abs(R_ab) ** 2) / (2 * n)))
        if leak < best_leak:
            best_leak = leak
            best_perm = perm
            if best_leak < 1e-12:
                break
    leak_final, spec, deg_weights = majorana_degree_profile(U_c, perm=best_perm)
    return leak_final, best_perm, spec, deg_weights


@dataclass
class OTOCProfile:
    otoc_all_pauli_mean: float        # Exact Pauli-twirl constant == 1 / 4^n
    delta_otoc4: float                # 1 - E_{P,Q}[O_U(P,Q)^2] == 1 - 2^{-M_2(U)}
    magic_from_otoc: float            # -log2(E_{P,Q}[O_U(P,Q)^2]) == M_2(U)
    voiculescu_kappa4_deficit: float  # 1 - E_{P,Q!=I}[kappa_4(U P U^dag, Q, U P U^dag, Q)^2]
    local_otoc_commutator: float      # 1 - E_{i!=j, a, b}[O_U(sigma_i^a, sigma_j^b)] (U(2)^n & S_n invariant)
    bipartite_op_ent_mean: float      # Mean over nontrivial cuts A|B of 1 - OTOC_{A|B}(U)
    bipartite_op_ent_min: float       # Min over nontrivial cuts A|B of 1 - OTOC_{A|B}(U)


def evaluate_otoc_and_voiculescu(U: np.ndarray) -> OTOCProfile:
    """Compute exact 4-point OTOC, 8-point OTOC magic deficit, Voiculescu 4th free cumulant,
    and local/bipartite U(2)^{otimes n}-invariant scrambling metrics.
    """
    U_c = np.asarray(U, dtype=np.complex128)
    dim = U_c.shape[0]
    n = dim.bit_length() - 1
    paulis = build_pauli_group_matrices(n)
    num_p = len(paulis)
    U_dag = U_c.conj().T

    conj_p = [U_c @ P @ U_dag for P in paulis]
    Q_mat = np.array([Q.conj().reshape(-1) for Q in paulis], dtype=np.complex128)
    C_mat = np.array([M.reshape(-1) for M in conj_p], dtype=np.complex128)
    R = np.real(Q_mat @ C_mat.T) / dim
    T = R**2  # T[q, p] = |Tr(Q U P U^dag)|^2 / 4^n

    digits = np.empty((num_p, n), dtype=np.uint8)
    for pidx in range(num_p):
        tmp = pidx
        for q in range(n - 1, -1, -1):
            digits[pidx, q] = tmp & 3
            tmp >>= 2
    anti = (digits[:, None, :] != 0) & (digits[None, :, :] != 0) & (digits[:, None, :] != digits[None, :, :])
    parity = np.sum(anti, axis=2) & 1
    chi = np.where(parity == 0, 1.0, -1.0)

    # Exact O_mat[p, q] = Tr(U P_p U^dag P_q U P_p U^dag P_q) / dim = sum_r T[r, p] * chi[r, q]
    O_mat = T.T @ chi

    otoc_mean = float(np.mean(O_mat))
    otoc_sq_mean = float(np.mean(O_mat**2))
    delta_otoc4 = max(0.0, 1.0 - otoc_sq_mean)
    if abs(delta_otoc4) < 1e-12:
        delta_otoc4 = 0.0
    magic_from_otoc = float(-math.log2(min(1.0, max(otoc_sq_mean, 1e-30))))
    if abs(magic_from_otoc) < 1e-11:
        magic_from_otoc = 0.0

    # Voiculescu mixed 4th free cumulant: kappa_4(X, Y, X, Y) = tau(XYXY) - 2*tau(XY)^2
    K4 = O_mat[1:, 1:] - 2.0 * T[1:, 1:].T
    kappa4_deficit = max(0.0, 1.0 - float(np.mean(K4**2)))
    if abs(kappa4_deficit) < 1e-12:
        kappa4_deficit = 0.0

    # All-pairs single-qubit local Pauli OTOC commutator norm
    single_idxs = [[t * (4 ** (n - 1 - q)) for t in (1, 2, 3)] for q in range(n)]
    loc_vals = [
        O_mat[pi, qj]
        for i in range(n)
        for j in range(n)
        if i != j
        for pi in single_idxs[i]
        for qj in single_idxs[j]
    ]
    local_comm = 1.0 - float(np.mean(loc_vals)) if loc_vals else 0.0
    if abs(local_comm) < 1e-12:
        local_comm = 0.0

    # Bipartite 4-point OTOC / Operator entanglement across all nontrivial cuts A | B
    cut_scramblings: list[float] = []
    for mask in range(1, (1 << n) - 1):
        in_A = np.array([(mask >> (n - 1 - q)) & 1 for q in range(n)], dtype=bool)
        supp_A = np.all((digits == 0) | in_A[None, :], axis=1)
        supp_B = np.all((digits == 0) | (~in_A[None, :]), axis=1)
        idx_A = np.nonzero(supp_A)[0]
        idx_B = np.nonzero(supp_B)[0]
        sub_otoc = float(np.mean(O_mat[np.ix_(idx_A, idx_B)]))
        cut_scramblings.append(max(0.0, 1.0 - sub_otoc))
    op_ent_mean = float(np.mean(cut_scramblings)) if cut_scramblings else 0.0
    op_ent_min = float(np.min(cut_scramblings)) if cut_scramblings else 0.0
    if abs(op_ent_min) < 1e-12:
        op_ent_min = 0.0

    return OTOCProfile(
        otoc_all_pauli_mean=otoc_mean,
        delta_otoc4=delta_otoc4,
        magic_from_otoc=magic_from_otoc,
        voiculescu_kappa4_deficit=kappa4_deficit,
        local_otoc_commutator=local_comm,
        bipartite_op_ent_mean=op_ent_mean,
        bipartite_op_ent_min=op_ent_min,
    )


@dataclass
class InvariantTripleProfile:
    name: str
    n_qubits: int
    branching_raw: float
    branching_inv: float
    best_left_frame: tuple[str, ...]
    best_right_frame: tuple[str, ...]
    magic_m2: float
    majorana_raw: float
    majorana_inv: float
    best_wire_perm: tuple[int, ...]
    interaction_spectrum: list[float]
    majorana_w1_gaussian: float
    majorana_w3_4fermion: float
    majorana_wodd_interacting: float
    majorana_weven_parity_break: float
    psi_raw: float
    psi_inv: float
    otoc: OTOCProfile | None = None


def evaluate_invariant_triple_functional(
    name: str,
    U: np.ndarray,
    exact_clifford: bool = True,
    compute_otoc: bool = True,
) -> InvariantTripleProfile:
    """Evaluate both naive Psi_BQP(U) and orbit-invariant Psi_BQP_inv(U) side by side."""
    U_c = np.asarray(U, dtype=np.complex128)
    dim = U_c.shape[0]
    n = dim.bit_length() - 1
    raw = evaluate_triple_island_functional(name, U_c)
    br_inv, bl, br = local_clifford_min_branching(U_c, exact=exact_clifford)
    mj_inv, best_perm, spec, deg_weights = perm_min_majorana_leakage(U_c)
    psi_inv = br_inv * raw.channel_magic_m2 * mj_inv
    if abs(psi_inv) < 1e-12:
        psi_inv = 0.0
    otoc = evaluate_otoc_and_voiculescu(U_c) if compute_otoc else None

    w1 = deg_weights.get(1, 0.0)
    w3 = deg_weights.get(3, 0.0)
    wodd_int = sum(v for k, v in deg_weights.items() if k >= 3 and k % 2 == 1)
    weven = sum(v for k, v in deg_weights.items() if k % 2 == 0)
    return InvariantTripleProfile(
        name=name,
        n_qubits=n,
        branching_raw=raw.branching_excess,
        branching_inv=br_inv,
        best_left_frame=tuple(LOCAL_CLIFFORD_BASIS_NAMES[i] for i in bl),
        best_right_frame=tuple(LOCAL_CLIFFORD_BASIS_NAMES[i] for i in br),
        magic_m2=raw.channel_magic_m2,
        majorana_raw=raw.majorana_leakage,
        majorana_inv=mj_inv,
        best_wire_perm=best_perm,
        interaction_spectrum=[float(v) for v in spec],
        majorana_w1_gaussian=w1,
        majorana_w3_4fermion=w3,
        majorana_wodd_interacting=wodd_int,
        majorana_weven_parity_break=weven,
        psi_raw=raw.psi_bqp_product,
        psi_inv=psi_inv,
        otoc=otoc,
    )


def build_spoofing_and_benchmark_zoo_3q() -> list[tuple[str, np.ndarray]]:
    """Canonical 3-qubit benchmark zoo spanning all three classical P islands, spoofing
    counterexamples (X/Y-basis MASA & permuted 1D matchgate), 2D matchgate triangle,
    universal {Toffoli, H} circuits, and Haar random U(8).
    """
    CNOT = DyadicMat.cnot().to_float().astype(np.complex128)
    TOFF = DyadicMat.toffoli().to_float().astype(np.complex128)
    H3 = kron_all([_H2, _H2, _H2])

    U_toff = TOFF @ np.kron(CNOT, _I2) @ np.kron(_X2, np.eye(4, dtype=np.complex128))
    U_spoof_masa = H3 @ TOFF @ H3
    U_spoof_masa_mixed = (
        kron_all([_H2, _S2, _H2 @ _S2])
        @ TOFF
        @ kron_all([_H2, _S2.conj().T, _S2.conj().T @ _H2])
    )
    U_cliff_simple = H3 @ np.kron(_I2, _SWAP4) @ np.kron(CNOT, _I2) @ np.kron(_I2, _SWAP4)
    cz_k3 = (
        two_qubit_gate_on(_CZ4, 0, 1, 3)
        @ two_qubit_gate_on(_CZ4, 1, 2, 3)
        @ two_qubit_gate_on(_CZ4, 0, 2, 3)
    )
    U_cliff_deep = cz_k3 @ H3 @ cz_k3 @ H3
    mg1 = build_matchgate_2q(0.37, 0.83)
    U_match_1d = np.kron(mg1, _I2) @ np.kron(_I2, mg1) @ np.kron(mg1, _I2)
    P_021 = qubit_perm_matrix((0, 2, 1))
    U_spoof_perm_match = P_021 @ U_match_1d @ P_021.conj().T
    mg_02 = two_qubit_gate_on(mg1, 0, 2, 3)
    U_match_triangle = np.kron(mg1, _I2) @ np.kron(_I2, mg1) @ mg_02 @ np.kron(mg1, _I2)
    U_bqp_2layer = H3 @ TOFF @ H3 @ TOFF
    U_bqp_full = H3 @ TOFF @ H3 @ np.kron(CNOT, _I2) @ TOFF

    rng = np.random.default_rng(2026)
    Z_g = rng.standard_normal((8, 8)) + 1j * rng.standard_normal((8, 8))
    Q_h, R_h = np.linalg.qr(Z_g)
    U_haar = Q_h @ np.diag(np.diag(R_h) / np.abs(np.diag(R_h)))

    return [
        ("Classical Toffoli+CNOT+X", U_toff),
        ("SPOOF 1: H3 @ Toffoli @ H3", U_spoof_masa),
        ("SPOOF 1b: Mixed-Cl1 Toffoli", U_spoof_masa_mixed),
        ("Clifford H3 + CNOT_02", U_cliff_simple),
        ("Clifford Deep CZ-H3-CZ", U_cliff_deep),
        ("1D Matchgate (0,1,2)", U_match_1d),
        ("SPOOF 2: Perm Match (0,2,1)", U_spoof_perm_match),
        ("2D/Triangle Matchgate", U_match_triangle),
        ("BQP: H3 Toff H3 Toff", U_bqp_2layer),
        ("BQP: H3 Toff H3 CNOT Toff", U_bqp_full),
        ("Haar Random U(8)", U_haar),
    ]


def build_benchmark_zoo_4q() -> list[tuple[str, np.ndarray]]:
    """4-qubit benchmark zoo testing S_4 wire permutations, 2x2 matchgate grid,
    non-monomial deep Clifford, and composite n=4 Kloosterman Forrelation dequantization.
    """
    H4 = kron_all([_H2, _H2, _H2, _H2])
    mg1 = build_matchgate_2q(0.37, 0.83)
    mg2 = build_matchgate_2q(0.51, 1.13)

    U_mg4_1d = (
        two_qubit_gate_on(mg1, 0, 1, 4)
        @ two_qubit_gate_on(mg2, 1, 2, 4)
        @ two_qubit_gate_on(mg1, 2, 3, 4)
    )
    P_0213 = qubit_perm_matrix((0, 2, 1, 3))
    U_mg4_perm = P_0213 @ U_mg4_1d @ P_0213.conj().T
    U_mg4_2d = (
        two_qubit_gate_on(mg1, 0, 1, 4)
        @ two_qubit_gate_on(mg2, 1, 2, 4)
        @ two_qubit_gate_on(mg1, 2, 3, 4)
        @ two_qubit_gate_on(mg2, 3, 0, 4)
    )
    cz_c4 = (
        two_qubit_gate_on(_CZ4, 0, 1, 4)
        @ two_qubit_gate_on(_CZ4, 1, 2, 4)
        @ two_qubit_gate_on(_CZ4, 2, 3, 4)
        @ two_qubit_gate_on(_CZ4, 3, 0, 4)
    )
    cz_k4 = cz_c4 @ two_qubit_gate_on(_CZ4, 0, 2, 4) @ two_qubit_gate_on(_CZ4, 1, 3, 4)
    U_cliff4_deep = cz_c4 @ H4 @ cz_k4 @ H4
    _, f4, g4 = build_kloosterman_schoof_pair(4, shift_delta=0)
    U_forr4 = H4 @ np.diag(g4) @ H4 @ np.diag(f4) @ H4

    return [
        ("4q 1D Matchgate (0,1,2,3)", U_mg4_1d),
        ("4q Perm Match (0,2,1,3)", U_mg4_perm),
        ("4q 2x2 Matchgate Grid", U_mg4_2d),
        ("4q Deep Clifford CZ-H4-CZ", U_cliff4_deep),
        ("4q Kloosterman Forr (comp)", U_forr4),
    ]


# =============================================================================
# Part 4: Entanglement-gated Psi_BQP_inv (4-factor) and its known limits
# =============================================================================


def operator_schmidt_entropy(U: np.ndarray, subsystem_a: tuple[int, ...]) -> float:
    """Operator Schmidt entropy (bits) of U across the cut A | B, A = `subsystem_a`.

    Writes U = sum_k s_k A_k (x) B_k with Hilbert-Schmidt-orthonormal A_k, B_k
    (the singular values of the realigned matrix), sets p_k = s_k^2 / Tr(U^dag U)
    and returns -sum_k p_k log2 p_k. It vanishes exactly when U = A (x) B is a
    product across the cut. Qubit 0 is the most significant tensor factor.
    """
    U_c = np.asarray(U, dtype=np.complex128)
    dim = U_c.shape[0]
    n = dim.bit_length() - 1
    a_set = sorted(set(subsystem_a))
    b_set = [q for q in range(n) if q not in a_set]
    if not a_set or not b_set:
        return 0.0
    da, db = 1 << len(a_set), 1 << len(b_set)
    # U[i_0..i_{n-1}, j_0..j_{n-1}] -> R[(i_A, j_A), (i_B, j_B)]
    t = U_c.reshape([2] * (2 * n))
    out_axes_a = a_set
    in_axes_a = [n + q for q in a_set]
    out_axes_b = b_set
    in_axes_b = [n + q for q in b_set]
    R = np.transpose(t, out_axes_a + in_axes_a + out_axes_b + in_axes_b).reshape(da * da, db * db)
    s = np.linalg.svd(R, compute_uv=False)
    w = s**2
    total = float(np.sum(w))
    p = w[w > 1e-14 * total] / total
    ent = float(-np.sum(p * np.log2(p)))
    return 0.0 if ent < 1e-10 else ent


def min_operator_entanglement(U: np.ndarray, cuts: str = "single") -> tuple[float, tuple[int, ...]]:
    """Minimum operator Schmidt entropy over a family of cuts, and the minimizing side A.

    cuts="single": the n cuts {q} | rest (single-qubit-vs-rest).
    cuts="all":    every nontrivial unordered bipartition A | B, each listed once by the side A
                   that omits qubit n-1 (2^{n-1} - 1 cuts).
    """
    dim = np.asarray(U).shape[0]
    n = dim.bit_length() - 1
    if cuts == "single":
        families = [(q,) for q in range(n)]
    elif cuts == "all":
        families = [
            tuple(q for q in range(n) if (mask >> q) & 1)
            for mask in range(1, 1 << n)
            if not (mask >> (n - 1)) & 1  # one representative per unordered cut
        ]
    else:
        raise ValueError("cuts must be 'single' or 'all'")
    best = (math.inf, ())
    for a in families:
        e = operator_schmidt_entropy(U, a)
        if e < best[0]:
            best = (e, a)
    return best


@dataclass
class EntangledInvariantProfile:
    name: str
    psi_inv: float               # 3-factor Br_inv * M_2 * Mj_inv
    min_op_entanglement: float   # min over the chosen cut family of S_op
    argmin_cut: tuple[int, ...]
    cuts: str
    psi_4factor: float           # psi_inv * min_op_entanglement


def psi_bqp_inv_entangled(
    U: np.ndarray, name: str = "", cuts: str = "single", exact_clifford: bool = True
) -> EntangledInvariantProfile:
    """4-factor functional Psi_BQP^inv(U) * min_cut S_op(U).

    The 3-factor Psi_BQP^inv is positive on tensor products of generic single-qubit gates,
    e.g. (T H T)^{(x)3} scores ~2.55, although such circuits are trivially simulable.
    Gating by the minimum single-qubit-vs-rest operator Schmidt entropy sends every circuit
    that leaves some qubit unentangled to exactly 0.

    This is a filter of necessary conditions, not a simulability witness. With cuts="single",
    a product of two entangling 2-qubit blocks on disjoint pairs still scores > 0; cuts="all"
    removes every circuit that factorizes across some bipartition, but constant-depth and
    low-treewidth circuits (classically simulable) are entangled across every cut and still
    score > 0. A circuit that leaves one qubit idle scores 0 regardless of what it does elsewhere.
    """
    prof = evaluate_invariant_triple_functional(
        name, U, exact_clifford=exact_clifford, compute_otoc=False
    )
    ent, cut = min_operator_entanglement(U, cuts=cuts)
    psi4 = prof.psi_inv * ent
    if abs(psi4) < 1e-12:
        psi4 = 0.0
    return EntangledInvariantProfile(
        name=name,
        psi_inv=prof.psi_inv,
        min_op_entanglement=ent,
        argmin_cut=cut,
        cuts=cuts,
        psi_4factor=psi4,
    )


def psi_bqp_4factor(U: np.ndarray, n_qubits: int | None = None, cuts: str = "single") -> float:
    """Scalar value of `psi_bqp_inv_entangled` (n_qubits is checked against U's dimension)."""
    dim = np.asarray(U).shape[0]
    if n_qubits is not None and dim != (1 << n_qubits):
        raise ValueError(f"U has dimension {dim}, expected 2^{n_qubits}")
    return psi_bqp_inv_entangled(U, cuts=cuts).psi_4factor
