"""Shared GF(2) linear algebra (dense and bit-packed), GF(2^m) field arithmetic,
and Fast Walsh-Hadamard Transform primitives for pvp_core.
"""

from __future__ import annotations

from typing import Sequence

import numpy as np


# Standard primitive irreducible polynomials over GF(2) for m = 2..14
# (root x = 2 has exact multiplicative order 2^m - 1).
PRIM_POLYS: dict[int, int] = {
    2: 0b111,               # x^2 + x + 1
    3: 0b1011,              # x^3 + x + 1
    4: 0b10011,             # x^4 + x + 1
    5: 0b100101,            # x^5 + x^2 + 1
    6: 0b1000011,           # x^6 + x + 1
    7: 0b10000011,          # x^7 + x + 1
    8: 0b100011101,         # x^8 + x^4 + x^3 + x^2 + 1
    9: 0b1000010001,        # x^9 + x^4 + 1
    10: 0b10000001001,      # x^10 + x^3 + 1
    11: 0b100000000101,     # x^11 + x^2 + 1
    12: 0b1000001010011,    # x^12 + x^6 + x^4 + x + 1
    13: 0b10000000011011,   # x^13 + x^4 + x^3 + x + 1
    14: 0b100010001000011,  # x^14 + x^10 + x^6 + x + 1
}


# =============================================================================
# Dense GF(2) Linear Algebra
# =============================================================================


def gf2_matmul(A: np.ndarray, B: np.ndarray) -> np.ndarray:
    """Matrix product A @ B over GF(2)."""
    return (A.astype(np.int64) @ B.astype(np.int64)) & 1


def gf2_matvec(A: np.ndarray, v: np.ndarray) -> np.ndarray:
    """Matrix-vector product A @ v over GF(2)."""
    return (A.astype(np.int64) @ v.astype(np.int64)) & 1


def gf2_rref(M: np.ndarray, max_cols: int | None = None) -> tuple[np.ndarray, list[int]]:
    """Reduced row echelon form and pivot column indices over GF(2).

    If max_cols is given, pivots are chosen only from columns 0..max_cols while
    all row operations are applied across the full width of M.
    """
    A = np.array(M, dtype=np.uint8, copy=True) & 1
    if A.size == 0:
        return A, []
    rows, cols = A.shape
    limit = cols if max_cols is None else min(cols, max_cols)
    pivots: list[int] = []
    r = 0
    for c in range(limit):
        piv = -1
        for i in range(r, rows):
            if A[i, c]:
                piv = i
                break
        if piv == -1:
            continue
        if piv != r:
            A[[r, piv]] = A[[piv, r]]
        for i in range(rows):
            if i != r and A[i, c]:
                A[i] ^= A[r]
        pivots.append(c)
        r += 1
        if r == rows:
            break
    return A, pivots


def gf2_rank(M: np.ndarray) -> int:
    """Exact rank over GF(2)."""
    return len(gf2_rref(M)[1])


def gf2_nullspace(M: np.ndarray) -> np.ndarray:
    """Return a basis array of shape (k, cols) uint8 for {x in F_2^cols : M x = 0}."""
    n = M.shape[1]
    if n == 0:
        return np.zeros((0, 0), dtype=np.uint8)
    if M.size == 0:
        return np.eye(n, dtype=np.uint8)
    R, pivots = gf2_rref(M)
    pivot_set = set(pivots)
    free_cols = [c for c in range(n) if c not in pivot_set]
    basis = np.zeros((len(free_cols), n), dtype=np.uint8)
    for idx, fc in enumerate(free_cols):
        basis[idx, fc] = 1
        for row_i, pc in enumerate(pivots):
            if R[row_i, fc]:
                basis[idx, pc] = 1
    return basis


def gf2_inv(M: np.ndarray) -> np.ndarray:
    """Invert an n x n matrix over GF(2); raises ValueError if singular."""
    n = M.shape[0]
    aug = np.hstack([(np.asarray(M, dtype=np.uint8) & 1), np.eye(n, dtype=np.uint8)])
    R, pivots = gf2_rref(aug, max_cols=n)
    if len(pivots) < n:
        raise ValueError("Matrix is not invertible over GF(2)")
    return R[:, n:].copy()


def gf2_solve(A: np.ndarray, b: np.ndarray) -> np.ndarray | None:
    """Solve A x = b over GF(2). Returns one solution x or None if inconsistent."""
    _, n = A.shape
    aug = np.hstack([(np.asarray(A, dtype=np.uint8) & 1), (np.asarray(b, dtype=np.uint8).reshape(-1, 1) & 1)])
    R, pivots = gf2_rref(aug)
    if pivots and pivots[-1] == n:
        return None
    x = np.zeros(n, dtype=np.uint8)
    for row_i, pc in enumerate(pivots):
        x[pc] = R[row_i, n]
    return x


# =============================================================================
# Bit-Packed GF(2) Linear Algebra
# =============================================================================


def pack_bool_rows_u64(mat: np.ndarray) -> np.ndarray:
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
    words = pack_bool_rows_u64(mat_bool)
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
    words = pack_bool_rows_u64(mat_bool)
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


def gf2_rank_bitrows(rows: Sequence[int]) -> int:
    """Exact rank over GF(2) of a matrix whose rows are packed as arbitrary-precision Python ints."""
    basis: dict[int, int] = {}
    for r in rows:
        while r:
            msb = r.bit_length() - 1
            if msb in basis:
                r ^= basis[msb]
            else:
                basis[msb] = r
                break
    return len(basis)


# =============================================================================
# Binary Extension Field GF(2^m) Arithmetic & FWHT
# =============================================================================


def gf2m_mul(a: int, b: int, m: int, poly: int | None = None) -> int:
    """Multiplication in GF(2^m) = F_2[x] / (poly)."""
    mod_poly = PRIM_POLYS[m] if poly is None else poly
    res = 0
    top = 1 << m
    for _ in range(m):
        if b & 1:
            res ^= a
        b >>= 1
        a <<= 1
        if a & top:
            a ^= mod_poly
    return res


def gf2m_pow(a: int, exp: int, m: int, poly: int | None = None) -> int:
    """Exponentiation a^exp in GF(2^m) = F_2[x] / (poly)."""
    mod_poly = PRIM_POLYS[m] if poly is None else poly
    res = 1
    base = a
    e = exp
    while e > 0:
        if e & 1:
            res = gf2m_mul(res, base, m, mod_poly)
        base = gf2m_mul(base, base, m, mod_poly)
        e >>= 1
    return res


def gf2m_trace_table(m: int, poly: int | None = None) -> np.ndarray:
    """Full length-2^m absolute trace table Tr_{GF(2^m)/GF(2)}(u) in {0, 1}."""
    mod_poly = PRIM_POLYS[m] if poly is None else poly
    N = 1 << m
    tr = np.zeros(N, dtype=np.uint8)
    for u in range(N):
        acc = 0
        cur = u
        for _ in range(m):
            acc ^= cur & 1
            cur = gf2m_mul(cur, cur, m, mod_poly)
        tr[u] = acc
    return tr


def gf2m_trace_matrix(m: int, poly: int | None = None) -> np.ndarray:
    """Invertible m x m symmetric matrix T over GF(2) where T[i, j] = Tr(alpha^{i + j})."""
    mod_poly = PRIM_POLYS[m] if poly is None else poly
    tr = gf2m_trace_table(m, mod_poly)
    T = np.zeros((m, m), dtype=np.uint8)
    for i in range(m):
        for j in range(m):
            prod = gf2m_mul(1 << i, 1 << j, m, mod_poly)
            T[i, j] = tr[prod]
    return T


def fwht_inplace(v: np.ndarray) -> np.ndarray:
    """Unnormalized Fast Walsh-Hadamard Transform: out[y] = sum_x v[x] (-1)^{x . y}."""
    out = np.array(v, dtype=np.float64, copy=True)
    n = out.shape[0]
    step = 1
    while step < n:
        out = out.reshape(-1, 2 * step)
        left = out[:, :step].copy()
        right = out[:, step:].copy()
        out[:, :step] = left + right
        out[:, step:] = left - right
        out = out.reshape(n)
        step <<= 1
    return out
