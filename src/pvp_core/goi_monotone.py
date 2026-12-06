"""Repaired FinGoI Monotones, Composition Associativity, Zero-Branching Closure,
Order-2 Forrelation Separation, Directional Oracles (A vs A^T), and CEGIS Monotone Search.

This module implements exact algebraic verification over Z[1/sqrt(2)] (DyadicMat),
Z3 QF_LIA exhaustive proofs, exact decision-tree DP lower bounds, O(d) Weingarten
and BBBV bounds, and automated CEGIS falsification/certification for +-1/6-robust
quantum-vs-classical monotones.
"""

from __future__ import annotations

import itertools
import math
import random
from dataclasses import dataclass
from typing import Sequence

import numpy as np
from scipy.optimize import linear_sum_assignment
import z3

from .dyadic import Dyadic, DyadicMat
from .goi import dqc1_trace_dyadic, exec_goi_dyadic, exec_goi_float


# =============================================================================
# 1. Exact FinGoI Composition Associativity & Zero-Branching Closure
# =============================================================================


def block_dyadic(blocks: Sequence[Sequence[DyadicMat]]) -> DyadicMat:
    """Assemble an r x c grid of DyadicMat blocks into a single exact DyadicMat."""
    if not blocks or not blocks[0]:
        raise ValueError("blocks must be non-empty")
    k = max(m.k for row in blocks for m in row)
    a_rows = []
    b_rows = []
    for row in blocks:
        a_row = []
        b_row = []
        for m in row:
            scale = 1 << (k - m.k)
            a_row.append(m.A * scale)
            b_row.append(m.B * scale)
        a_rows.append(a_row)
        b_rows.append(b_row)
    return DyadicMat(np.block(a_rows), np.block(b_rows), k)


def nilpotency_index(M: DyadicMat, max_steps: int | None = None) -> int | None:
    """Return the smallest k >= 0 with M^k == 0, or None if not nilpotent within max_steps."""
    if M.shape[0] != M.shape[1]:
        raise ValueError("Matrix must be square")
    n = M.shape[0]
    if n == 0:
        return 0
    limit = max_steps if max_steps is not None else n
    power = DyadicMat.eye(n)
    for k in range(limit + 1):
        if power.is_zero():
            return k
        if k < limit:
            power = power @ M
    return None


def is_full_perm(M: DyadicMat) -> bool:
    """True iff M is a square {0, 1} bijection permutation matrix."""
    if M.shape[0] != M.shape[1] or not M.is_classical_subperm():
        return False
    n = M.shape[0]
    for i in range(n):
        if sum(int(M.A[i, j]) for j in range(n)) != 1:
            return False
    return True


def is_signed_subperm(M: DyadicMat) -> bool:
    """True iff entries are in {-1, 0, +1} with at most one nonzero per row and per column."""
    if M.k != 0 or np.any(M.B != 0):
        return False
    for x in M.A.flat:
        if x not in (-1, 0, 1):
            return False
    for i in range(M.shape[0]):
        if sum(abs(int(M.A[i, j])) for j in range(M.shape[1])) > 1:
            return False
    for j in range(M.shape[1]):
        if sum(abs(int(M.A[i, j])) for i in range(M.shape[0])) > 1:
            return False
    return True


def _nilpotent_resolvent(M: DyadicMat, max_steps: int | None = None) -> DyadicMat:
    """Compute exact (I - M)^{-1} = sum_{k>=0} M^k under nilpotency of M."""
    n = M.shape[0]
    limit = max_steps if max_steps is not None else (n + 1)
    res = DyadicMat.eye(n)
    power = M
    step = 1
    while not power.is_zero():
        if step > limit:
            raise ValueError(f"Operator is not nilpotent within {limit} steps")
        res = res + power
        power = power @ M
        step += 1
    return res


def comp_goi_dyadic(
    U: DyadicMat,
    V: DyadicMat,
    d_w: int,
    d_v: int,
    max_steps: int | None = None,
) -> DyadicMat:
    """Exact Redheffer star product Comp(U, V) over Z[1/sqrt(2)].

    Parameters
    ----------
    U : DyadicMat of shape (d_v + d_u, d_v + d_u)
        Outer context with internal port d_v and external port d_u.
    V : DyadicMat of shape (d_w + d_v, d_w + d_v)
        Inner context with internal port d_w and external port d_v.
    d_w, d_v : int
        Internal port dimensions.

    Returns
    -------
    C : DyadicMat of shape (d_w + d_u, d_w + d_u)
        Composite context satisfying Ex(C, W) == Ex(U, Ex(V, W)) whenever the
        feedback operators V_11 W, U_11 V_22, U_11 Ex(V, W), and C_11 W are nilpotent.

    Formula
    -------
    With R_uv = (I - U_11 V_22)^{-1} and R_vu = (I - V_22 U_11)^{-1}:
        C_11 = V_11 + V_12 R_uv U_11 V_21
        C_12 = V_12 R_uv U_12
        C_21 = U_21 R_vu V_21
        C_22 = U_22 + U_21 V_22 R_uv U_12
    """
    if V.shape != (d_w + d_v, d_w + d_v):
        raise ValueError(f"Expected V shape {(d_w + d_v, d_w + d_v)}, got {V.shape}")
    if U.shape[0] != U.shape[1] or U.shape[0] < d_v:
        raise ValueError(f"Invalid U shape {U.shape} for d_v={d_v}")
    d_u = U.shape[0] - d_v

    u11 = U.block(0, d_v, 0, d_v)
    u12 = U.block(0, d_v, d_v, d_v + d_u)
    u21 = U.block(d_v, d_v + d_u, 0, d_v)
    u22 = U.block(d_v, d_v + d_u, d_v, d_v + d_u)

    v11 = V.block(0, d_w, 0, d_w)
    v12 = V.block(0, d_w, d_w, d_w + d_v)
    v21 = V.block(d_w, d_w + d_v, 0, d_w)
    v22 = V.block(d_w, d_w + d_v, d_w, d_w + d_v)

    r_uv = _nilpotent_resolvent(u11 @ v22, max_steps=max_steps)
    r_vu = _nilpotent_resolvent(v22 @ u11, max_steps=max_steps)

    c11 = v11 + (v12 @ r_uv @ u11 @ v21)
    c12 = v12 @ r_uv @ u12
    c21 = u21 @ r_vu @ v21
    c22 = u22 + (u21 @ v22 @ r_uv @ u12)
    return block_dyadic([[c11, c12], [c21, c22]])


def comp_goi_via_exec(
    U: DyadicMat,
    V: DyadicMat,
    d_w: int,
    d_v: int,
    max_steps: int | None = None,
) -> DyadicMat:
    """Realize Comp(U, V) directly as a single GoI execution Ex(M_UV, S_swap).

    Because M_UV is a block permutation of U (+) V and S_swap is a swap involution,
    this immediately shows that orthogonality and {0,1} sub-permutation closure of
    Comp(U, V) are corollaries of the corresponding closure theorems for Ex.
    """
    d_u = U.shape[0] - d_v
    u11 = U.block(0, d_v, 0, d_v)
    u12 = U.block(0, d_v, d_v, d_v + d_u)
    u21 = U.block(d_v, d_v + d_u, 0, d_v)
    u22 = U.block(d_v, d_v + d_u, d_v, d_v + d_u)

    v11 = V.block(0, d_w, 0, d_w)
    v12 = V.block(0, d_w, d_w, d_w + d_v)
    v21 = V.block(d_w, d_w + d_v, 0, d_w)
    v22 = V.block(d_w, d_w + d_v, d_w, d_w + d_v)

    m11 = u11.direct_sum(v22)
    m22 = v11.direct_sum(u22)
    m12 = block_dyadic([[DyadicMat.zeros(d_v, d_w), u12], [v21, DyadicMat.zeros(d_v, d_u)]])
    m21 = block_dyadic([[DyadicMat.zeros(d_w, d_v), v12], [u21, DyadicMat.zeros(d_u, d_v)]])
    m_uv = block_dyadic([[m11, m12], [m21, m22]])

    i_v = DyadicMat.eye(d_v)
    z_v = DyadicMat.zeros(d_v, d_v)
    s_swap = block_dyadic([[z_v, i_v], [i_v, z_v]])
    return exec_goi_dyadic(m_uv, s_swap, max_steps=max_steps)


def comp_goi_float(U: np.ndarray, V: np.ndarray, d_w: int, d_v: int) -> np.ndarray:
    """Floating-point Redheffer star product Comp(U, V) over R (requires only det(I - U_11 V_22) != 0)."""
    u11, u12 = U[:d_v, :d_v], U[:d_v, d_v:]
    u21, u22 = U[d_v:, :d_v], U[d_v:, d_v:]
    v11, v12 = V[:d_w, :d_w], V[:d_w, d_w:]
    v21, v22 = V[d_w:, :d_w], V[d_w:, d_w:]

    eye_v = np.eye(d_v, dtype=U.dtype)
    r_uv = np.linalg.inv(eye_v - u11 @ v22)
    r_vu = np.linalg.inv(eye_v - v22 @ u11)
    c11 = v11 + v12 @ r_uv @ u11 @ v21
    c12 = v12 @ r_uv @ u12
    c21 = u21 @ r_vu @ v21
    c22 = u22 + u21 @ v22 @ r_uv @ u12
    return np.block([[c11, c12], [c21, c22]])


def build_interference_cancellation_witness() -> tuple[DyadicMat, DyadicMat, DyadicMat]:
    """Construct orthogonal DyadicMat triple (U, V, W) with d_w=1, d_v=2, d_u=2 where:
    - V_11 W == 0 (nilpotent) and Ex(V, W) == X (exact dyadic)
    - (U_11 Ex(V, W))^2 == 0 (nilpotent) and Ex(U, Ex(V, W)) == I_2 (exact dyadic)
    - YET U_11 V_22 has eigenvalue -1/2 != 0 (NOT nilpotent!), so Comp_R(U, V) has entry 1/3 not in Z[1/sqrt(2)]!
    Demonstrates that nilpotency of U_11 V_22 is an independent, non-redundant hypothesis over Z[1/sqrt(2)].
    """
    v_a = np.array([[0, 0, 0], [0, -1, 1], [0, 1, -1]], dtype=object)
    v_b = np.array([[0, 1, 1], [1, 0, 0], [1, 0, 0]], dtype=object)
    V = DyadicMat(v_a, v_b, 1)
    W = DyadicMat(np.array([[1]], dtype=object))
    U = DyadicMat.from_perm([0, 2, 1, 3])
    return U, V, W


def z3_prove_zero_branching(d_int: int, d_ext: int, check_full_perm: bool = False) -> bool:
    """Exhaustive QF_LIA Z3 proof of the Zero-Branching Theorem for fixed (d_int, d_ext).

    Returns True iff Z3 certifies UNSAT (no counterexample exists among all {0,1}
    sub-permutations (or full permutations if check_full_perm=True) U, A with (U_11 A)^{d_int} = 0).
    Uses exact unbounded Int accumulators with linear Bool-guarded products (pure QF_LIA).
    """
    N = d_int + d_ext
    s = z3.Solver()
    U = [[z3.Bool(f"u_{i}_{j}") for j in range(N)] for i in range(N)]
    A = [[z3.Bool(f"a_{i}_{j}") for j in range(d_int)] for i in range(d_int)]
    b2i = lambda b: z3.If(b, 1, 0)

    if check_full_perm:
        for i in range(N):
            s.add(z3.PbEq([(U[i][j], 1) for j in range(N)], 1))
            s.add(z3.PbEq([(U[r][i], 1) for r in range(N)], 1))
        for i in range(d_int):
            s.add(z3.PbEq([(A[i][j], 1) for j in range(d_int)], 1))
            s.add(z3.PbEq([(A[r][i], 1) for r in range(d_int)], 1))
    else:
        for i in range(N):
            s.add(z3.AtMost(*U[i], 1))
            s.add(z3.AtMost(*[U[r][i] for r in range(N)], 1))
        for i in range(d_int):
            s.add(z3.AtMost(*A[i], 1))
            s.add(z3.AtMost(*[A[r][i] for r in range(d_int)], 1))

    def bm_mul_im(B, Y):
        r, m, c = len(B), len(Y), len(Y[0])
        return [[z3.Sum([z3.If(B[i][k], Y[k][j], 0) for k in range(m)]) for j in range(c)] for i in range(r)]

    def im_mul_bm(X, B):
        r, m, c = len(X), len(B), len(B[0])
        return [[z3.Sum([z3.If(B[k][j], X[i][k], 0) for k in range(m)]) for j in range(c)] for i in range(r)]

    U11 = [[U[i][j] for j in range(d_int)] for i in range(d_int)]
    U12 = [[U[i][d_int + j] for j in range(d_ext)] for i in range(d_int)]
    U21 = [[U[d_int + i][j] for j in range(d_int)] for i in range(d_ext)]
    U22 = [[U[d_int + i][d_int + j] for j in range(d_ext)] for i in range(d_ext)]

    P_prev = [[z3.IntVal(1 if i == j else 0) for j in range(d_int)] for i in range(d_int)]
    R = P_prev
    for step in range(1, d_int + 1):
        AP = bm_mul_im(A, P_prev)
        AP_v = [[z3.Int(f"ap{step}_{i}_{j}") for j in range(d_int)] for i in range(d_int)]
        for i in range(d_int):
            for j in range(d_int):
                s.add(AP_v[i][j] == AP[i][j])
        P_cur = bm_mul_im(U11, AP_v)
        P_v = [[z3.Int(f"p{step}_{i}_{j}") for j in range(d_int)] for i in range(d_int)]
        for i in range(d_int):
            for j in range(d_int):
                s.add(P_v[i][j] == P_cur[i][j])
        if step < d_int:
            R = [[R[i][j] + P_v[i][j] for j in range(d_int)] for i in range(d_int)]
        else:
            for i in range(d_int):
                for j in range(d_int):
                    s.add(P_v[i][j] == 0)
        P_prev = P_v

    R_v = [[z3.Int(f"r_{i}_{j}") for j in range(d_int)] for i in range(d_int)]
    for i in range(d_int):
        for j in range(d_int):
            s.add(R_v[i][j] == R[i][j])
    AR = bm_mul_im(A, R_v)
    AR_v = [[z3.Int(f"ar_{i}_{j}") for j in range(d_int)] for i in range(d_int)]
    for i in range(d_int):
        for j in range(d_int):
            s.add(AR_v[i][j] == AR[i][j])
    U21AR = bm_mul_im(U21, AR_v)
    U21AR_v = [[z3.Int(f"u21ar_{i}_{j}") for j in range(d_int)] for i in range(d_ext)]
    for i in range(d_ext):
        for j in range(d_int):
            s.add(U21AR_v[i][j] == U21AR[i][j])
    Loop = im_mul_bm(U21AR_v, U12)
    Ex_v = [[z3.Int(f"ex_{i}_{j}") for j in range(d_ext)] for i in range(d_ext)]
    for i in range(d_ext):
        for j in range(d_ext):
            s.add(Ex_v[i][j] == b2i(U22[i][j]) + Loop[i][j])

    bad = []
    for i in range(d_ext):
        for j in range(d_ext):
            bad.append(z3.And(Ex_v[i][j] != 0, Ex_v[i][j] != 1))
    if check_full_perm:
        for i in range(d_ext):
            bad.append(z3.Sum(Ex_v[i]) != 1)
            bad.append(z3.Sum([Ex_v[r][i] for r in range(d_ext)]) != 1)
    else:
        for i in range(d_ext):
            bad.append(z3.Sum(Ex_v[i]) > 1)
            bad.append(z3.Sum([Ex_v[r][i] for r in range(d_ext)]) > 1)
    s.add(z3.Or(bad))
    return s.check() == z3.unsat


def z3_prove_signed_subperm_closure(d_int: int, d_ext: int) -> bool:
    """Exhaustive QF_LIA Z3 proof that {-1, 0, +1} sub-permutations (normalizer of the diagonal MASA)
    are closed under nilpotent FinGoI execution Ex(U, A).
    """
    N = d_int + d_ext
    s = z3.Solver()
    Up = [[z3.Bool(f"up_{i}_{j}") for j in range(N)] for i in range(N)]
    Un = [[z3.Bool(f"un_{i}_{j}") for j in range(N)] for i in range(N)]
    Ap = [[z3.Bool(f"ap_{i}_{j}") for j in range(d_int)] for i in range(d_int)]
    An = [[z3.Bool(f"an_{i}_{j}") for j in range(d_int)] for i in range(d_int)]

    for i in range(N):
        for j in range(N):
            s.add(z3.Not(z3.And(Up[i][j], Un[i][j])))
        s.add(z3.AtMost(*(Up[i] + Un[i]), 1))
        s.add(z3.AtMost(*([Up[r][i] for r in range(N)] + [Un[r][i] for r in range(N)]), 1))
    for i in range(d_int):
        for j in range(d_int):
            s.add(z3.Not(z3.And(Ap[i][j], An[i][j])))
        s.add(z3.AtMost(*(Ap[i] + An[i]), 1))
        s.add(z3.AtMost(*([Ap[r][i] for r in range(d_int)] + [An[r][i] for r in range(d_int)]), 1))

    def sbm_mul_im(Bp, Bn, Y):
        r, m, c = len(Bp), len(Y), len(Y[0])
        return [
            [z3.Sum([z3.If(Bp[i][k], Y[k][j], z3.If(Bn[i][k], -Y[k][j], 0)) for k in range(m)]) for j in range(c)]
            for i in range(r)
        ]

    def im_mul_sbm(X, Bp, Bn):
        r, m, c = len(X), len(Bp), len(Bp[0])
        return [
            [z3.Sum([z3.If(Bp[k][j], X[i][k], z3.If(Bn[k][j], -X[i][k], 0)) for k in range(m)]) for j in range(c)]
            for i in range(r)
        ]

    blk = lambda M, r0, r1, c0, c1: [[M[i][j] for j in range(c0, c1)] for i in range(r0, r1)]
    U11p, U11n = blk(Up, 0, d_int, 0, d_int), blk(Un, 0, d_int, 0, d_int)
    U12p, U12n = blk(Up, 0, d_int, d_int, N), blk(Un, 0, d_int, d_int, N)
    U21p, U21n = blk(Up, d_int, N, 0, d_int), blk(Un, d_int, N, 0, d_int)
    U22p, U22n = blk(Up, d_int, N, d_int, N), blk(Un, d_int, N, d_int, N)

    P_prev = [[z3.IntVal(1 if i == j else 0) for j in range(d_int)] for i in range(d_int)]
    R = P_prev
    for step in range(1, d_int + 1):
        AP = sbm_mul_im(Ap, An, P_prev)
        AP_v = [[z3.Int(f"sap{step}_{i}_{j}") for j in range(d_int)] for i in range(d_int)]
        for i in range(d_int):
            for j in range(d_int):
                s.add(AP_v[i][j] == AP[i][j])
        P_cur = sbm_mul_im(U11p, U11n, AP_v)
        P_v = [[z3.Int(f"sp{step}_{i}_{j}") for j in range(d_int)] for i in range(d_int)]
        for i in range(d_int):
            for j in range(d_int):
                s.add(P_v[i][j] == P_cur[i][j])
        if step < d_int:
            R = [[R[i][j] + P_v[i][j] for j in range(d_int)] for i in range(d_int)]
        else:
            for i in range(d_int):
                for j in range(d_int):
                    s.add(P_v[i][j] == 0)
        P_prev = P_v

    R_v = [[z3.Int(f"sr_{i}_{j}") for j in range(d_int)] for i in range(d_int)]
    for i in range(d_int):
        for j in range(d_int):
            s.add(R_v[i][j] == R[i][j])
    AR = sbm_mul_im(Ap, An, R_v)
    AR_v = [[z3.Int(f"sar_{i}_{j}") for j in range(d_int)] for i in range(d_int)]
    for i in range(d_int):
        for j in range(d_int):
            s.add(AR_v[i][j] == AR[i][j])
    U21AR = sbm_mul_im(U21p, U21n, AR_v)
    U21AR_v = [[z3.Int(f"su21ar_{i}_{j}") for j in range(d_int)] for i in range(d_ext)]
    for i in range(d_ext):
        for j in range(d_int):
            s.add(U21AR_v[i][j] == U21AR[i][j])
    Loop = im_mul_sbm(U21AR_v, U12p, U12n)
    Ex_v = [[z3.Int(f"sex_{i}_{j}") for j in range(d_ext)] for i in range(d_ext)]
    for i in range(d_ext):
        for j in range(d_ext):
            u22_ij = z3.If(U22p[i][j], 1, z3.If(U22n[i][j], -1, 0))
            s.add(Ex_v[i][j] == u22_ij + Loop[i][j])

    abs_i = lambda x: z3.If(x >= 0, x, -x)
    bad = []
    for i in range(d_ext):
        for j in range(d_ext):
            bad.append(z3.And(Ex_v[i][j] != -1, Ex_v[i][j] != 0, Ex_v[i][j] != 1))
        bad.append(z3.Sum([abs_i(Ex_v[i][j]) for j in range(d_ext)]) > 1)
        bad.append(z3.Sum([abs_i(Ex_v[r][i]) for r in range(d_ext)]) > 1)
    s.add(z3.Or(bad))
    return s.check() == z3.unsat


# =============================================================================
# 2A. Order-2 Conduct Separation: Forrelation & Deutsch-Jozsa
# =============================================================================


def hadamard_n(n: int) -> DyadicMat:
    """Exact n-qubit Hadamard transform H^{otimes n} over Z[1/sqrt(2)]."""
    H = DyadicMat.hadamard()
    M = DyadicMat.eye(1)
    for _ in range(n):
        M = M.kron(H)
    return M


def diag_phase_oracle(bits: Sequence[int]) -> DyadicMat:
    """Diagonal phase oracle D_f = diag((-1)^{f(x)})."""
    n_len = len(bits)
    A = np.zeros((n_len, n_len), dtype=object)
    for x, fx in enumerate(bits):
        A[x, x] = -1 if int(fx) else 1
    return DyadicMat(A)


def bitflip_oracle(bits: Sequence[int]) -> DyadicMat:
    """Unified classical-reversible bit-flip oracle O_f |x, b> = |x, b xor f(x)>."""
    n_len = len(bits)
    M = np.zeros((2 * n_len, 2 * n_len), dtype=object)
    for x, fx in enumerate(bits):
        f_bit = int(fx) & 1
        for b in (0, 1):
            M[(x << 1) | (b ^ f_bit), (x << 1) | b] = 1
    return DyadicMat(M)


def combined_bitflip_oracle(f_bits: Sequence[int], g_bits: Sequence[int]) -> DyadicMat:
    """Two-function reversible bit-flip oracle O_{f,g} = O_f (+) O_g on |c, x, b>."""
    if len(f_bits) != len(g_bits):
        raise ValueError("f_bits and g_bits must have identical length")
    return bitflip_oracle(f_bits).direct_sum(bitflip_oracle(g_bits))


def forrelation_dyadic(f_bits: Sequence[int], g_bits: Sequence[int]) -> Dyadic:
    """Exact dyadic 2-Forrelation Phi(f, g) = (1 / N) <s_f | H^{otimes n} | s_g>."""
    N = len(f_bits)
    if len(g_bits) != N or (N & (N - 1)) != 0 or N == 0:
        raise ValueError("Input truth tables must have equal power-of-2 length")
    n = N.bit_length() - 1
    Hn = hadamard_n(n)
    sf = DyadicMat(np.array([[-1 if int(b) else 1] for b in f_bits], dtype=object))
    sg = DyadicMat(np.array([[-1 if int(b) else 1] for b in g_bits], dtype=object))
    inner = (sf.T @ Hn @ sg).entry(0, 0)
    return inner * Dyadic(1, 0, n)


def build_1query_forrelation_conduct(n: int) -> DyadicMat:
    """Exact orthogonal DyadicMat 1-query FinGoI conduct U_Forr wrapping unified O_{f,g}.

    U_Forr has U_11 == 0 (strictly 1-query, nilpotency depth 1) and satisfies:
        dqc1_trace_dyadic(Ex(U_Forr, O_{f,g}), clean_qubits=n+2) == Phi(f, g)
    identically for ALL f, g : {0,1}^n -> {0,1}.
    """
    H = DyadicMat.hadamard()
    X = DyadicMat.pauli_x()
    Hn = hadamard_n(n)
    In = DyadicMat.eye(1 << n)
    I2 = DyadicMat.eye(2)
    V_in = H.kron(Hn).kron(H @ X)
    ctrl_Hn = In.direct_sum(Hn).kron(I2)
    V_out = H.kron(In).kron(X @ H) @ ctrl_Hn
    D = V_in.shape[0]
    Z = DyadicMat.zeros(D, D)
    return block_dyadic([[Z, V_in], [V_out, Z]])


def build_2query_self_forrelation_conduct(n: int) -> DyadicMat:
    """Exact orthogonal DyadicMat 2-query stratified FinGoI conduct U_SF wrapping O_f (+) O_f.

    Strictly 2-stage nilpotent ((U_11 (O_f (+) O_f))^2 == 0) and satisfies:
        Ex(U_SF, O_f (+) O_f)[0, 0] == Phi(f, f)
    identically for ALL f : {0,1}^n -> {0,1}.
    """
    H = DyadicMat.hadamard()
    X = DyadicMat.pauli_x()
    Hn = hadamard_n(n)
    I2 = DyadicMat.eye(2)
    V0 = Hn.kron(H @ X)
    V1 = Hn.kron(I2)
    V2 = Hn.kron(X @ H)
    D = V0.shape[0]
    Z = DyadicMat.zeros(D, D)
    return block_dyadic([[Z, Z, V0], [V1, Z, Z], [Z, V2, Z]])


def build_1query_deutsch_jozsa_conduct(n: int) -> DyadicMat:
    """Exact orthogonal DyadicMat 1-query FinGoI conduct on unified O_f for Deutsch-Jozsa.

    Satisfies Ex(U_DJ, O_f)[0, 0] == (1/2^n) sum_x (-1)^{f(x)}, i.e., +/-1 for constant f and 0 for balanced f.
    """
    H = DyadicMat.hadamard()
    X = DyadicMat.pauli_x()
    Hn = hadamard_n(n)
    V_in = Hn.kron(H @ X)
    V_out = Hn.kron(X @ H)
    D = V_in.shape[0]
    Z = DyadicMat.zeros(D, D)
    return block_dyadic([[Z, V_in], [V_out, Z]])


def build_unstratified_parity_conduct(n: int) -> DyadicMat:
    """Classical {0,1} permutation conduct C wrapping a SINGLE copy (k=1) of O_f (dim 2^{n+1})
    with external dim 2 that computes Parity(f) = XOR_x f(x) in nilpotency depth 2^n.

    Demonstrates that copy-multiplicity k alone does NOT bound query complexity without
    stratification (bounding nilpotency index / query depth q).
    """
    N = 1 << n
    d_int = 2 * N
    dim = d_int + 2
    perm = [0] * dim
    for b in (0, 1):
        perm[d_int + b] = b
    for x in range(N - 1):
        for b in (0, 1):
            perm[2 * x + b] = 2 * (x + 1) + b
    for b in (0, 1):
        perm[2 * (N - 1) + b] = d_int + b
    return DyadicMat.from_perm(perm)


def enumerate_bent_pairs(
    n: int,
) -> tuple[list[tuple[tuple[int, ...], tuple[int, ...]]], list[tuple[tuple[int, ...], tuple[int, ...]]]]:
    """Enumerate all bent-dual YES pairs (f, f_dual) with Phi == +1 and anti-dual NO pairs
    (f, 1 xor f_dual) with Phi == -1 for even n in {2, 4}.
    """
    if n not in (2, 4):
        raise ValueError("Exact enumeration supports even n in {2, 4}")
    N = 1 << n
    Hn_f = hadamard_n(n).to_float()
    ints = np.arange(1 << N, dtype=np.uint32)
    bits = ((ints[:, None] >> np.arange(N - 1, -1, -1)) & 1).astype(np.int8)
    signs = 1.0 - 2.0 * bits
    walsh = signs @ Hn_f.T
    is_bent = np.all(np.isclose(np.abs(walsh), 1.0), axis=1)
    idxs = np.where(is_bent)[0]
    yes_pairs = []
    no_pairs = []
    for idx in idxs:
        f = tuple(int(v) for v in bits[idx])
        g_yes = tuple(1 if walsh[idx, j] < 0 else 0 for j in range(N))
        g_no = tuple(1 - b for b in g_yes)
        yes_pairs.append((f, g_yes))
        no_pairs.append((f, g_no))
    return yes_pairs, no_pairs


def optimal_adaptive_classical_gap(
    yes_bits: Sequence[Sequence[int]],
    no_bits: Sequence[Sequence[int]],
    max_k: int,
) -> dict[int, float]:
    """Exact maximum distinguishing gap (Pr_YES[acc] - Pr_NO[acc]) over ALL adaptive randomized
    k-query classical decision trees distinguishing uniform(yes_bits) from uniform(no_bits).

    By the Zero-Branching Theorem, every classical {0,1} sub-permutation conduct of query depth <= k
    (even with unlimited !-multiplexing and randomized/DQC1 ancillas) is bounded above by this gap.
    """
    Y = np.asarray(yes_bits, dtype=np.int8)
    N_arr = np.asarray(no_bits, dtype=np.int8)
    nY, L = Y.shape
    nN = N_arr.shape[0]

    def best_1q_tv(y_sub: np.ndarray, n_sub: np.ndarray) -> float:
        if len(y_sub) == 0 and len(n_sub) == 0:
            return 0.0
        if len(y_sub) == 0:
            return len(n_sub) / nN
        if len(n_sub) == 0:
            return len(y_sub) / nY
        y1 = np.sum(y_sub, axis=0) / nY
        y0 = (len(y_sub) / nY) - y1
        n1 = np.sum(n_sub, axis=0) / nN
        n0 = (len(n_sub) / nN) - n1
        return float(np.max(np.abs(y0 - n0) + np.abs(y1 - n1)))

    def recurse(y_sub: np.ndarray, n_sub: np.ndarray, rem_k: int, used_mask: int) -> float:
        cur = abs(len(y_sub) / nY - len(n_sub) / nN)
        if rem_k == 0 or len(y_sub) == 0 or len(n_sub) == 0:
            return cur
        if rem_k == 1:
            return max(cur, best_1q_tv(y_sub, n_sub))
        best = cur
        for q in range(L):
            if (used_mask >> q) & 1:
                continue
            y0 = y_sub[y_sub[:, q] == 0]
            y1 = y_sub[y_sub[:, q] == 1]
            n0 = n_sub[n_sub[:, q] == 0]
            n1 = n_sub[n_sub[:, q] == 1]
            if (len(y0) == len(y_sub) and len(n0) == len(n_sub)) or (
                len(y1) == len(y_sub) and len(n1) == len(n_sub)
            ):
                continue
            val = recurse(y0, n0, rem_k - 1, used_mask | (1 << q)) + recurse(
                y1, n1, rem_k - 1, used_mask | (1 << q)
            )
            if val > best:
                best = val
        return best

    return {k: 0.5 * recurse(Y, N_arr, k, 0) for k in range(max_k + 1)}


def z3_check_1copy_classical_conduct(
    yes_pairs: Sequence[tuple[Sequence[int], Sequence[int]]],
    no_pairs: Sequence[tuple[Sequence[int], Sequence[int]]],
    max_steps: int,
) -> tuple[str, list[int] | None]:
    """Direct Z3 check whether ANY classical {0,1} permutation conduct C wrapping a SINGLE
    copy (k=1) of O_{f,g} with d_ext=2 can zero-error separate yes_pairs from no_pairs
    within max_steps queries.
    """
    N_bits = len(yes_pairs[0][0])
    D = 4 * N_bits  # |c, x, b> has 2 * N_bits * 2 states
    total = D + 2
    s = z3.Solver()
    nxt = [z3.Int(f"c_{i}") for i in range(total)]
    for i in range(total):
        s.add(nxt[i] >= 0, nxt[i] < total)
    s.add(z3.Distinct(nxt))

    def apply_C(idx):
        expr = nxt[0]
        for v in range(1, total):
            expr = z3.If(idx == v, nxt[v], expr)
        return expr

    def apply_O(idx, fg_bits):
        expr = idx
        for pos, bit in enumerate(fg_bits):
            if int(bit) == 1:
                expr = z3.If(idx == 2 * pos, 2 * pos + 1, z3.If(idx == 2 * pos + 1, 2 * pos, expr))
        return expr

    cases = [(tuple(f) + tuple(g), D) for f, g in yes_pairs] + [
        (tuple(f) + tuple(g), D + 1) for f, g in no_pairs
    ]
    for ci, (fg, target) in enumerate(cases):
        st = z3.Int(f"s_{ci}_0")
        s.add(st == nxt[D])
        for step in range(1, max_steps + 1):
            st_next = z3.Int(f"s_{ci}_{step}")
            s.add(st_next == z3.If(st >= D, st, apply_C(apply_O(st, fg))))
            st = st_next
        s.add(st == target)

    res = s.check()
    if res == z3.sat:
        m = s.model()
        return "sat", [m.eval(nxt[i]).as_long() for i in range(total)]
    return str(res), None


# =============================================================================
# 2B. Directional Oracles: Forward-Only A vs Transpose-Enabled A (+) A^T
# =============================================================================


def build_reflective_echo_conduct(B: DyadicMat) -> DyadicMat:
    """Exact orthogonal DyadicMat 2-query conduct U_echo wrapping A (+) A^T (internal dim 2d)
    with external dim d, realizing the reflective echo:
        Ex(U_echo, A (+) A^T) == A^T @ B @ A
    identically for ALL A in O(d), with strict nilpotency (U_11 (A (+) A^T))^2 == 0.
    """
    d = B.shape[0]
    if B.shape != (d, d) or not B.is_orthogonal():
        raise ValueError("B must be a square orthogonal DyadicMat")
    Id = DyadicMat.eye(d)
    Zd = DyadicMat.zeros(d, d)
    return block_dyadic([[Zd, Zd, Id], [B, Zd, Zd], [Zd, Id, Zd]])


def eval_cj_forward_echo(A: np.ndarray, B: np.ndarray) -> np.ndarray:
    """Evaluate the exact 2-query forward-only Choi-Jamiolkowski teleportation protocol
    using contractive/isometric blocks (V_out, Mid, V_in) and A (x) I_{d^2} twice.
    Produces (1/d) * (A^T @ B @ A) exactly (achieving normalized fidelity 1/d).
    """
    d = A.shape[0]
    Phi = np.eye(d, dtype=float).reshape(d * d) / math.sqrt(d)
    V_in = np.kron(np.eye(d), Phi[:, None])
    swap01 = np.zeros((d * d, d * d), dtype=float)
    for i in range(d):
        for j in range(d):
            swap01[j * d + i, i * d + j] = 1.0
    Mid = np.kron(swap01, np.eye(d)) @ np.kron(B, np.eye(d * d))
    V_out = np.kron(Phi[None, :], np.eye(d))
    A_slot = np.kron(A, np.eye(d * d))
    return V_out @ A_slot @ Mid @ A_slot @ V_in


def weingarten_echo_fidelity_exact(
    B: np.ndarray,
    L_mat: np.ndarray,
    M_mat: np.ndarray,
    R_mat: np.ndarray,
) -> float:
    """Exact O(d) Weingarten expectation:
        (1 / d) * E_{A ~ Haar(O(d))}[ Tr((A^T B A)^T * sum_{r,s} L_r A M_{rs} A R_s) ]
    for any symmetric traceless orthogonal B (d x d) and block contractions
    L_mat (d x md), M_mat (md x md), R_mat (md x d).
    """
    d = B.shape[0]
    if abs(float(np.trace(B))) > 1e-10 or not np.allclose(B, B.T):
        raise ValueError("B must be symmetric and traceless")
    m = L_mat.shape[1] // d
    L_b = L_mat.reshape(d, m, d).transpose(1, 0, 2)
    R_b = R_mat.reshape(m, d, d)
    M_b = M_mat.reshape(m, d, m, d).transpose(0, 2, 1, 3)

    tr_R = np.einsum("sii->s", R_b)
    LB = np.einsum("rip,pq->riq", L_b, B)
    tr_LBMt = np.einsum("riq,rsiq->rs", LB, M_b)
    t1 = float(np.einsum("s,rs->", tr_R, tr_LBMt))
    t2 = float(np.einsum("ruq,rsiq,sui->", LB, M_b, R_b))
    t3 = float(np.einsum("riq,rstq,sti->", LB, M_b, R_b))
    return (t1 + t2 - (2.0 / d) * t3) / (d * (d - 1.0) * (d + 2.0))


def weingarten_echo_upper_bound(d: int) -> float:
    """Proven analytic upper bound 2(d + 1) / ((d - 1)(d + 2)) = O(1/d) on
    |(1/d) E_{O(d)}[Tr((A^T B A)^T Ex(U, A (x) I_m))]| over ALL 2-query forward-only
    contractive/orthogonal FinGoI conducts U (arbitrary multiplicity m >= 1) and any
    symmetric traceless orthogonal B in O(d).
    """
    if d < 2:
        raise ValueError("d must be >= 2")
    return 2.0 * (d + 1.0) / ((d - 1.0) * (d + 2.0))


def bbbv_sibling_parity_upper_bound(d: int, k: int) -> float:
    """Proven BBBV hybrid upper bound on the distinguishing gap |Pr_YES - Pr_NO| of ANY
    k-query forward-only orthogonal FinGoI conduct on the Sibling-Parity task
    x* = (A^T (I_{d/2} (x) X) A)(0) = A^{-1}(A(0) xor 1) with balanced promise x* in {2..d-1}.
    """
    if d < 4 or d % 2 != 0:
        raise ValueError("d must be an even integer >= 4")
    return min(1.0, 2.0 * k * math.sqrt(2.0 / (d - 2.0)))


def exact_sibling_parity_1query_delta(d: int) -> np.ndarray:
    """Compute exact superoperator difference tensor
        Delta[y, y', x, x'] = E_YES[1_{A(x)=y, A(x')=y'}] - E_NO[1_{A(x)=y, A(x')=y'}]
    for d in {4, 6} on the Sibling-Parity task x* = A^{-1}(A(0) xor 1) (promise x* != 1).
    """
    if d not in (4, 6):
        raise ValueError("Exact permutation enumeration supports d in {4, 6}")
    yes_perms, no_perms = [], []
    for p in itertools.permutations(range(d)):
        x_star = p.index(p[0] ^ 1)
        if x_star == 1:
            continue
        if x_star % 2 == 0:
            yes_perms.append(p)
        else:
            no_perms.append(p)
    D_yes = np.zeros((d, d, d, d), dtype=float)
    for p in yes_perms:
        for x in range(d):
            yx = p[x]
            for xp in range(d):
                D_yes[yx, p[xp], x, xp] += 1.0
    D_yes /= len(yes_perms)
    D_no = np.zeros((d, d, d, d), dtype=float)
    for p in no_perms:
        for x in range(d):
            yx = p[x]
            for xp in range(d):
                D_no[yx, p[xp], x, xp] += 1.0
    D_no /= len(no_perms)
    return D_yes - D_no


# =============================================================================
# 3. Automated CEGIS Search for +-1/6-Robust Monotone Functionals
# =============================================================================


def phi_hamming_lipschitz(M: np.ndarray) -> float:
    """Commutator norm ||[D_Ham, M]||_op where D_Ham = diag(popcount(x))."""
    N = M.shape[0]
    D = np.diag([bin(i).count("1") for i in range(N)]).astype(float)
    return float(np.linalg.norm(D @ M - M @ D, 2))


def phi_off_diag_l1(M: np.ndarray) -> float:
    """Normalized off-diagonal L1 mass (1/N) sum_{i != j} |M_{ij}|."""
    N = M.shape[0]
    A = np.abs(M).copy()
    np.fill_diagonal(A, 0.0)
    return float(np.sum(A) / N) if N else 0.0


def phi_nuclear_norm_normalized(M: np.ndarray) -> float:
    """Normalized nuclear (Schatten-1) norm (1/N) ||M||_*."""
    N = M.shape[0]
    return float(np.sum(np.linalg.svd(M, compute_uv=False)) / N) if N else 0.0


def phi_gamma2_bounds(M: np.ndarray) -> tuple[float, float]:
    """Exact certified interval [lb, ub] containing the factorization norm gamma_2(M).

    For EVERY orthogonal matrix U in O(N), lb == (1/N)||U||_* == 1 and
    ub == max_i ||U[i,:]||_2 == 1, certifying gamma_2(U) == 1 identically on all of O(N).
    """
    N = M.shape[0]
    lb = float(np.sum(np.linalg.svd(M, compute_uv=False)) / N) if N else 0.0
    ub = float(np.max(np.linalg.norm(M, axis=1))) if M.size else 0.0
    return lb, ub


def phi_l1_row_norm(M: np.ndarray) -> float:
    """Max row L1 norm ||M||_{inf -> inf} = max_i sum_j |M_{ij}|."""
    return float(np.max(np.sum(np.abs(M), axis=1))) if M.size else 0.0


def phi_avg_l1_norm(M: np.ndarray) -> float:
    """Average row/col L1 norm (1/N) sum_{i,j} |M_{ij}|."""
    N = M.shape[0]
    return float(np.sum(np.abs(M)) / N) if N else 0.0


def phi_subperm_frob_dist(M: np.ndarray, signed: bool = False) -> float:
    """Exact normalized Frobenius distance min_{C} (1/sqrt(N)) ||M - C||_F to the set of
    {0,1} sub-permutations (signed=False) or {-1,0,+1} sub-permutations (signed=True),
    computed exactly in O(N^3) via Hungarian linear sum assignment.
    """
    N = M.shape[0]
    if N == 0:
        return 0.0
    V = np.abs(M) if signed else M
    cost = np.minimum(0.0, 1.0 - 2.0 * V)
    row_ind, col_ind = linear_sum_assignment(cost)
    best_delta = float(np.sum(cost[row_ind, col_ind]))
    sq = max(0.0, float(np.sum(M * M)) + best_delta)
    return math.sqrt(sq / N)


def phi_subperm_trace_dist_bounds(M: np.ndarray) -> tuple[float, float]:
    """Certified [lb, ub] bounds for normalized trace-norm distance min_{C in C_N} (1/N)||M - C||_*.

    Lower bound uses polar-factor duality: (1/N)||M - C||_* >= (1/N)(||M||_* - max_{C in C_N} <Q, C>_F).
    Upper bound evaluates (1/N)||M - C*||_* at the Frobenius-optimal {0,1} sub-permutation C*.
    """
    N = M.shape[0]
    if N == 0:
        return 0.0, 0.0
    U, s, Vt = np.linalg.svd(M, full_matrices=False)
    Q = U @ Vt
    pos_Q = np.maximum(0.0, Q)
    r, c = linear_sum_assignment(-pos_Q)
    max_inner = float(np.sum(pos_Q[r, c]))
    lb = max(0.0, (float(np.sum(s)) - max_inner) / N)

    cost = np.minimum(0.0, 1.0 - 2.0 * M)
    rf, cf = linear_sum_assignment(cost)
    C_star = np.zeros_like(M)
    for i, j in zip(rf, cf):
        if cost[i, j] < 0.0:
            C_star[i, j] = 1.0
    ub = float(np.sum(np.linalg.svd(M - C_star, compute_uv=False)) / N)
    return lb, ub


def random_classical_circuit(n: int, depth: int, rng: random.Random) -> DyadicMat:
    """Generate a random reversible classical circuit from {Toffoli, CNOT, X}."""
    X = DyadicMat.pauli_x()
    CNOT = DyadicMat.cnot()
    TOFF = DyadicMat.toffoli()
    M = DyadicMat.eye(1 << n)
    gate_choices = ["X", "CNOT", "TOFF"] if n >= 3 else ["X", "CNOT"]
    for _ in range(depth):
        choice = rng.choice(gate_choices)
        if choice == "X":
            q = rng.randrange(n)
            G = DyadicMat.embed_gate(X, n, [q])
        elif choice == "CNOT":
            qs = rng.sample(range(n), 2)
            G = DyadicMat.embed_gate(CNOT, n, qs)
        else:
            qs = rng.sample(range(n), 3)
            G = DyadicMat.embed_gate(TOFF, n, qs)
        M = G @ M
    return M


def bennett_compute_copy_uncompute(n_work: int, depth: int, rng: random.Random) -> DyadicMat:
    """Construct a Bennett compute-copy-uncompute reversible circuit on (n_work + 1) qubits."""
    Uf = random_classical_circuit(n_work, depth, rng)
    Uf_ext = Uf.kron(DyadicMat.eye(2))
    copy_gate = DyadicMat.embed_gate(DyadicMat.cnot(), n_work + 1, [n_work - 1, n_work])
    return Uf_ext.T @ copy_gate @ Uf_ext


@dataclass(frozen=True)
class MonotoneVerdict:
    name: str
    status: str  # CERTIFIED_ROBUST_MONOTONE | FALSIFIED_BY_CLASSICAL | FALSIFIED_BY_NOISE | FALSIFIED_BY_NO_SEPARATION
    classical_max: float
    classical_witness: str
    quantum_h4_exact: float
    quantum_h4_perturbed_min: float
    quantum_forr_perturbed_min: float
    note: str


def run_cegis_monotone_search(seed: int = 2026) -> dict[str, MonotoneVerdict]:
    """Run automated CEGIS falsification & +-1/6 robustness certification across candidate functionals.

    Tests all functionals against:
    1. Classical reversible MASA conducts: X^{otimes n}, random {Toffoli, CNOT, X} circuits,
       Bennett compute-copy-uncompute, !-multiplexing (C (x) I_2), and nilpotent GoI Ex(C, A).
    2. Quantum targets: H^{otimes 4} and executed 1-query Forrelation Ex(U_Forr, O_{f,g}) (n=3),
       under adversarial +-1/6 operator-norm perturbations (including 5/6 shrinkage and pulling toward I).
    3. Exact 10^{-9} discontinuity attack on dyadic sde (I_2 + 2^{-30} E_{00}).
    """
    rng = random.Random(seed)
    np_rng = np.random.default_rng(seed)
    X = DyadicMat.pauli_x()

    classical_suite: list[tuple[str, DyadicMat]] = []
    for n in (2, 3, 4):
        Xn = DyadicMat.eye(1)
        for _ in range(n):
            Xn = Xn.kron(X)
        classical_suite.append((f"X^{n}", Xn))
        for i in range(4):
            classical_suite.append((f"TofCNOTX_n{n}_{i}", random_classical_circuit(n, 8, rng)))
        if n <= 3:
            classical_suite.append((f"bennett_n{n+1}", bennett_compute_copy_uncompute(n, 6, rng)))
            C_base = random_classical_circuit(n, 6, rng)
            classical_suite.append((f"bang_mult_n{n}", C_base.kron(DyadicMat.eye(2))))

    for i in range(4):
        p0 = random_classical_circuit(2, 4, rng)
        p1 = random_classical_circuit(2, 4, rng)
        p2 = random_classical_circuit(2, 4, rng)
        a0 = random_classical_circuit(2, 4, rng)
        a1 = random_classical_circuit(2, 4, rng)
        Z4 = DyadicMat.zeros(4, 4)
        C_goi = block_dyadic([[Z4, Z4, p0], [p1, Z4, Z4], [Z4, p2, Z4]])
        Ex_c = exec_goi_dyadic(C_goi, a0.direct_sum(a1))
        classical_suite.append((f"goi_classical_{i}", Ex_c))

    # Build quantum targets and +-1/6 operator-norm adversarial perturbation clouds
    H4_f = hadamard_n(4).to_float()
    U_forr3 = build_1query_forrelation_conduct(3)
    f3 = (0, 0, 0, 0, 0, 0, 0, 1)
    hsf3 = hadamard_n(3).to_float() @ np.array([-1.0 if b else 1.0 for b in f3])
    g3 = tuple(1 if v < 0 else 0 for v in hsf3)
    Ex_forr3_f = exec_goi_dyadic(U_forr3, combined_bitflip_oracle(f3, g3)).to_float()

    def perturb_cloud(M_f: np.ndarray, count: int = 24) -> list[np.ndarray]:
        N = M_f.shape[0]
        cloud = [(5.0 / 6.0) * M_f]
        d_eye = np.eye(N) - M_f
        cloud.append(M_f + d_eye / np.linalg.norm(d_eye, 2) * (1.0 / 6.0))
        for _ in range(count):
            G = np_rng.normal(size=(N, N))
            cloud.append(M_f + G / np.linalg.norm(G, 2) * (1.0 / 6.0))
        return cloud

    H4_cloud = perturb_cloud(H4_f)
    Forr_cloud = perturb_cloud(Ex_forr3_f)

    float_funcs = {
        "hamming_lipschitz": (phi_hamming_lipschitz, 0.0),
        "off_diag_l1": (phi_off_diag_l1, 0.0),
        "nuclear_norm_normalized": (phi_nuclear_norm_normalized, 1.0),
        "gamma2_norm": (lambda M: phi_gamma2_bounds(M)[1], 1.0),
        "l1_row_norm": (phi_l1_row_norm, 1.0),
        "avg_l1_norm": (phi_avg_l1_norm, 1.0),
        "subperm_frob_dist": (lambda M: phi_subperm_frob_dist(M, False), 0.0),
        "signed_subperm_frob_dist": (lambda M: phi_subperm_frob_dist(M, True), 0.0),
        "subperm_trace_dist_lb": (lambda M: phi_subperm_trace_dist_bounds(M)[0], 0.0),
    }

    verdicts: dict[str, MonotoneVerdict] = {}
    for name, (fn, baseline) in float_funcs.items():
        c_max = -1.0
        c_wit = ""
        for cname, C in classical_suite:
            assert C.is_classical_subperm()
            val = fn(C.to_float())
            if val > c_max + 1e-12:
                c_max = val
                c_wit = cname

        q_h4 = fn(H4_f)
        q_h4_min = min(fn(P) for P in H4_cloud)
        q_forr_min = min(fn(P) for P in Forr_cloud)

        if c_max > baseline + 1e-9:
            status = "FALSIFIED_BY_CLASSICAL"
            note = f"Violates classical baseline {baseline}: grows to {c_max:.4f} on {c_wit}."
        elif q_h4 <= c_max + 1e-6:
            status = "FALSIFIED_BY_NO_SEPARATION"
            note = f"Constant {q_h4:.4f} across O(N): zero separation between classical permutations and H^4."
        elif q_h4_min <= c_max + 1e-3 or q_forr_min <= c_max + 1e-3:
            status = "FALSIFIED_BY_NOISE"
            note = f"Margin collapses under +-1/6 perturbations (H^4 min={q_h4_min:.4f}, Forr min={q_forr_min:.4f})."
        else:
            status = "CERTIFIED_ROBUST_MONOTONE"
            note = (
                f"Invariant <= {baseline} on all classical MASA conducts; "
                f"+-1/6 perturbed H^4 >= {q_h4_min:.4f}, Forrelation >= {q_forr_min:.4f}."
            )

        verdicts[name] = MonotoneVerdict(
            name=name,
            status=status,
            classical_max=c_max,
            classical_witness=c_wit,
            quantum_h4_exact=q_h4,
            quantum_h4_perturbed_min=q_h4_min,
            quantum_forr_perturbed_min=q_forr_min,
            note=note,
        )

    sde_c_max = max(float(C.sde()) for _, C in classical_suite)
    eps_pert = DyadicMat.eye(2) + DyadicMat(np.array([[1, 0], [0, 0]], dtype=object), None, 30)
    verdicts["dyadic_sde"] = MonotoneVerdict(
        name="dyadic_sde",
        status="FALSIFIED_BY_NOISE",
        classical_max=sde_c_max,
        classical_witness="all=0",
        quantum_h4_exact=float(hadamard_n(4).sde()),
        quantum_h4_perturbed_min=0.0,
        quantum_forr_perturbed_min=0.0,
        note=(
            f"Discontinuous under 10^-9 noise: I_2 + 2^-30 E_00 has op-norm error 9.31e-10 "
            f"yet sde jumps 0 -> {eps_pert.sde()}; undefined on non-dyadic real matrices."
        ),
    )

    return verdicts
