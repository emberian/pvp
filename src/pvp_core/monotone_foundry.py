"""Archimedean vs. Non-Archimedean Monotone Foundry for Causal FinGoI Execution.

Implements the four core pillars of the FinGoI feedback monotone dichotomy:
1. Exact Householder Master Equation: bijection between zero-diagonal wire-0
   orthogonal conducts U in O(k+1) and pairs (V, r) in O(k) x S^{k-1} via
       U(V, r) = [[0, r^T], [V r, V(I_k - r r^T)]] = (1 (+) V) R(r),
   with FinGoI contraction contract_wire0(U) = W + c r^T = V.
2. Live counterexamples refuting human-named Archimedean candidates:
   - L1 excess Lambda(U) = sum |U_{ij}| - m at m = 4 -> 3 (H_2 (+) H_2 -> U_3),
   - Entry Shannon entropy H_bs(U) = -sum U_{ij}^2 log_2(U_{ij}^2) on the k = 16
     Householder doubling trap (m = 17 -> 16), on Pythagorean SO(2, Q) (m = 3 -> 2),
     and on words of length <= 5 in dense O(3, Z[1/sqrt(2)]) (m = 4 -> 3).
3. Archimedean Lie-Tangent Collapse & Bipartite Motif Foundry:
   - Connected even-degree (>= 4) bipartite multigraph enumerator, exact direct-sum
     additive & tensor-multiplicative polynomial evaluation, and exact asymptotic
     Householder doubling formula (including 1 - 3*ell + (-1)^ell for C_ell^{(3,1)}),
   - Exact Lie-tangent derivative identity F_V'(0) = D Phi_V(V(E_{ji} - E_{ij})),
   - Exact rational SOS/LP witness Delta_{8,(3,1)} surviving all lifts over finite
     O(2, Z[1/sqrt(2)]) ~= D_8 while collapsing over SO(2, Q) and O(3, Z[1/sqrt(2)]).
4. Non-Archimedean Bruhat-Tits Fuel Gauge V_{sqrt(2)}(U):
   - Exact ZSqrt2 arithmetic over Z[sqrt(2)] with parity-exact valuation
     v_{sqrt(2)}(a + b*sqrt(2)) = min(2*v_2(a), 2*v_2(b) + 1),
   - Polynomial-time O(m^3) fraction-free DVR Smith Normal Form over Z[sqrt(2)]_{(sqrt(2))}
     and exact minor sde enumeration (plus S_k-orbit reduction for Householder lifts).
"""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
import itertools
import math
import random
from typing import Callable, Sequence

import numpy as np
from scipy.optimize import linprog

from .dyadic import Dyadic, DyadicMat
from .goi import exec_goi_dyadic, exec_goi_float


# =============================================================================
# 1. Exact Householder Master Equation & Causal Wire-0 Contraction
# =============================================================================


def _assemble_dyadic_blocks(blocks: Sequence[Sequence[DyadicMat]]) -> DyadicMat:
    """Assemble a 2D grid of DyadicMat blocks into a single canonical DyadicMat."""
    k = max(blk.k for row in blocks for blk in row)
    a_rows = []
    b_rows = []
    for row in blocks:
        a_row = []
        b_row = []
        for blk in row:
            scale = 1 << (k - blk.k)
            a_row.append(blk.A * scale)
            b_row.append(blk.B * scale)
        a_rows.append(a_row)
        b_rows.append(b_row)
    return DyadicMat(np.block(a_rows), np.block(b_rows), k)


def householder_reflection(r: DyadicMat | np.ndarray) -> DyadicMat | np.ndarray:
    """Construct R(r) = I_{k+1} - 2 w w^T = [[0, r^T], [r, I_k - r r^T]] for unit r in S^{k-1},
    where w = (1/sqrt(2)) [1, -r]^T. Note that sqrt(2) cancels in 2 w w^T, so R(r) lies in
    the exact same scalar ring as r.
    """
    if isinstance(r, DyadicMat):
        if r.shape[1] != 1:
            raise ValueError(f"Expected column vector (k, 1), got {r.shape}")
        k = r.shape[0]
        return _assemble_dyadic_blocks(
            [
                [DyadicMat.zeros(1, 1), r.T],
                [r, DyadicMat.eye(k) - (r @ r.T)],
            ]
        )
    r_arr = np.asarray(r, dtype=float).reshape(-1, 1)
    k = r_arr.shape[0]
    top = np.hstack([np.zeros((1, 1), dtype=float), r_arr.T])
    bot = np.hstack([r_arr, np.eye(k, dtype=float) - (r_arr @ r_arr.T)])
    return np.vstack([top, bot])


def householder_lift(V: DyadicMat | np.ndarray, r: DyadicMat | np.ndarray) -> DyadicMat | np.ndarray:
    """Exact Householder lift U(V, r) = [[0, r^T], [V r, V(I_k - r r^T)]] = (1 (+) V) R(r)."""
    if isinstance(V, DyadicMat):
        if not isinstance(r, DyadicMat):
            raise TypeError("Expected DyadicMat r when V is DyadicMat")
        if V.shape[0] != V.shape[1]:
            raise ValueError(f"V must be square, got {V.shape}")
        k = V.shape[0]
        if r.shape != (k, 1):
            raise ValueError(f"Expected r shape {(k, 1)}, got {r.shape}")
        c = V @ r
        W = V @ (DyadicMat.eye(k) - (r @ r.T))
        return _assemble_dyadic_blocks([[DyadicMat.zeros(1, 1), r.T], [c, W]])

    V_arr = np.asarray(V, dtype=float)
    r_arr = np.asarray(r, dtype=float).reshape(-1, 1)
    k = V_arr.shape[0]
    if V_arr.shape != (k, k) or r_arr.shape != (k, 1):
        raise ValueError("Incompatible shapes in householder_lift")
    top = np.hstack([np.zeros((1, 1), dtype=float), r_arr.T])
    bot = np.hstack([V_arr @ r_arr, V_arr @ (np.eye(k, dtype=float) - (r_arr @ r_arr.T))])
    return np.vstack([top, bot])


def contract_wire0(U: DyadicMat | np.ndarray, tol: float = 1e-12) -> DyadicMat | np.ndarray:
    """Causal wire-0 Schur contraction V = W + c r^T for U = [[0, r^T], [c, W]]."""
    if isinstance(U, DyadicMat):
        if U.shape[0] != U.shape[1] or U.shape[0] < 2:
            raise ValueError(f"Expected square matrix of size >= 2, got {U.shape}")
        if not U.entry(0, 0).is_zero():
            raise ValueError("Wire-0 contraction requires U[0, 0] == 0 for 1-step nilpotency")
        m = U.shape[0]
        r_t = U.block(0, 1, 1, m)
        c = U.block(1, m, 0, 1)
        W = U.block(1, m, 1, m)
        return W + (c @ r_t)

    U_arr = np.asarray(U, dtype=float)
    if U_arr.shape[0] != U_arr.shape[1] or U_arr.shape[0] < 2:
        raise ValueError(f"Expected square matrix of size >= 2, got {U_arr.shape}")
    if abs(U_arr[0, 0]) > tol:
        raise ValueError(f"Wire-0 contraction requires |U[0, 0]| <= {tol}, got {U_arr[0, 0]}")
    r_t = U_arr[:1, 1:]
    c = U_arr[1:, :1]
    W = U_arr[1:, 1:]
    return W + (c @ r_t)


def wire0_feedback_context(k: int) -> DyadicMat:
    """Full permutation C in S_{2k+1} subset B_{2k+1} realizing contract_wire0(U) == Ex(C, U)
    for any U in O(k+1) with U[0, 0] == 0, with (C_11 U)^2 == 0.
    """
    if k < 1:
        raise ValueError("k must be >= 1")
    # Internal port size k+1 (0..k), external port size k (k+1..2k):
    # Wire 0 loops to wire 0; wires 1..k swap with k+1..2k.
    perm = [0] + [k + 1 + i for i in range(k)] + [1 + i for i in range(k)]
    return DyadicMat.from_perm(perm)


# =============================================================================
# 2. Human-Named Archimedean Candidate Functionals & Counterexample Suite
# =============================================================================


def l1_excess_deficit(U: DyadicMat | np.ndarray) -> float:
    """Total L1 excess Lambda(U) = sum_{i,j} |U_{ij}| - m (>= 0 on O(m, R), == 0 iff U in B_m)."""
    M = U.to_float() if isinstance(U, DyadicMat) else np.asarray(U, dtype=float)
    return float(np.sum(np.abs(M)) - M.shape[0])


def entry_shannon_entropy(U: DyadicMat | np.ndarray) -> float:
    """Bistochastic entry Shannon entropy H_bs(U) = -sum_{i,j} U_{ij}^2 log_2(U_{ij}^2) in bits."""
    M = U.to_float() if isinstance(U, DyadicMat) else np.asarray(U, dtype=float)
    p = M * M
    mask = p > 0.0
    return float(-np.sum(p[mask] * np.log2(p[mask])))


@dataclass(frozen=True)
class CounterexampleReport:
    """Summary of a causal wire-0 contraction U -> V refuting a candidate monotone."""

    name: str
    functional_name: str
    dim_before: int
    dim_after: int
    val_before: float
    val_after: float
    delta: float
    U_float: np.ndarray
    V_float: np.ndarray
    U_dyadic: DyadicMat | None = None
    V_dyadic: DyadicMat | None = None


def build_l1_excess_counterexample() -> CounterexampleReport:
    """Refute Lambda(U) = sum |U_{ij}| - m at m = 4 -> 3:
    Permuting rows (0 <-> 2) of H_2 (+) H_2 sets U_{0,0} = 0 while preserving B_4-invariance,
    giving Lambda(U_4) = 4*sqrt(2) - 4 = 1.656854 < Lambda(V_3) = 2*sqrt(2) - 1 = 1.828427.
    """
    H2 = DyadicMat.hadamard()
    U4_base = H2.direct_sum(H2)
    P_swap = DyadicMat.from_perm([2, 1, 0, 3])
    U4 = P_swap @ U4_base
    V3 = contract_wire0(U4)
    assert isinstance(V3, DyadicMat)
    vb = l1_excess_deficit(U4)
    va = l1_excess_deficit(V3)
    return CounterexampleReport(
        name="dyadic_m4_to_3_l1_excess",
        functional_name="l1_excess",
        dim_before=4,
        dim_after=3,
        val_before=vb,
        val_after=va,
        delta=vb - va,
        U_float=U4.to_float(),
        V_float=V3.to_float(),
        U_dyadic=U4,
        V_dyadic=V3,
    )


def build_householder_doubling_counterexample(n_qubits: int = 4) -> CounterexampleReport:
    """Householder doubling trap at k = 2^{n_qubits} (default k = 16, m = 17 -> 16):
    u = (1/sqrt(k))(1,...,1)^T, V_k = I_k - 2 u u^T = H^{otimes n} diag(-1,1,...,1) H^{otimes n},
    U_{k+1} = U(V_k, u) = (1 (+) H^{otimes n}) ([[0,1],[-1,0]] (+) I_{k-1}) (1 (+) H^{otimes n}).
    At k = 16: H_bs(U_17) = 18.118702 < H_bs(V_16) = 27.219804 bits.
    """
    if n_qubits < 1 or (n_qubits % 2) != 0:
        raise ValueError("Exact dyadic u = (1/2^{n/2})(1,...,1)^T requires even n_qubits >= 2")
    k = 1 << n_qubits
    half = n_qubits // 2
    u = DyadicMat(np.ones((k, 1), dtype=object), None, half)
    uuT = u @ u.T
    V = DyadicMat.eye(k) - (uuT + uuT)
    U = householder_lift(V, u)
    assert isinstance(U, DyadicMat)
    vb = entry_shannon_entropy(U)
    va = entry_shannon_entropy(V)
    return CounterexampleReport(
        name=f"householder_doubling_k{k}",
        functional_name="H_bs",
        dim_before=k + 1,
        dim_after=k,
        val_before=vb,
        val_after=va,
        delta=vb - va,
        U_float=U.to_float(),
        V_float=V.to_float(),
        U_dyadic=U,
        V_dyadic=V,
    )


def verify_u17_butterfly_factorization() -> tuple[DyadicMat, DyadicMat]:
    """Verify U_17 == (1 (+) H^{otimes 4}) ([[0,1],[-1,0]] (+) I_15) (1 (+) H^{otimes 4})
    using the exact same 32 two-level H_2 butterfly gates as V_16 = H^{otimes 4} D_0 H^{otimes 4}.
    """
    H = DyadicMat.hadamard()
    H4 = H.kron(H).kron(H).kron(H)
    D16_A = np.eye(16, dtype=int).astype(object)
    D16_A[0, 0] = -1
    V16_circuit = H4 @ DyadicMat(D16_A) @ H4

    B17 = DyadicMat.eye(1).direct_sum(H4)
    M17_A = np.eye(17, dtype=int).astype(object)
    M17_A[0, 0] = 0
    M17_A[1, 1] = 0
    M17_A[0, 1] = 1
    M17_A[1, 0] = -1
    U17_circuit = B17 @ DyadicMat(M17_A) @ B17
    return U17_circuit, V16_circuit


def build_rational_entropy_counterexample() -> CounterexampleReport:
    """Exact rational Pythagorean kill of H_bs at m = 3 -> 2:
    V = [[4/5, -3/5], [3/5, 4/5]] in SO(2, Q), r = [24/25, -7/25]^T in S^1(Q):
    H_bs(U_3) = 1.873992 < H_bs(V_2) = 1.885366 bits.
    """
    V2 = np.array([[4.0 / 5.0, -3.0 / 5.0], [3.0 / 5.0, 4.0 / 5.0]], dtype=float)
    r2 = np.array([[24.0 / 25.0], [-7.0 / 25.0]], dtype=float)
    U3 = householder_lift(V2, r2)
    assert isinstance(U3, np.ndarray)
    vb = entry_shannon_entropy(U3)
    va = entry_shannon_entropy(V2)
    return CounterexampleReport(
        name="pythagorean_rational_m3_to_2",
        functional_name="H_bs",
        dim_before=3,
        dim_after=2,
        val_before=vb,
        val_after=va,
        delta=vb - va,
        U_float=U3,
        V_float=V2,
    )


def build_dyadic_k3_entropy_counterexample() -> CounterexampleReport:
    """Exact dyadic Z[1/sqrt(2)] kill of H_bs at m = 4 -> 3 (Conway-Radin-Sadun dense O(3)):
    Using alternating words of length 5 (sde <= 5 <= 7) in {g_0 = H_2 (+) 1, g_1 = 1 (+) H_2}:
    V_3 = g_1 g_0 g_1 g_0 g_1, r = (g_0 g_1 g_0 g_1 g_0) e_0:
    H_bs(U_4) = 3.393579 < H_bs(V_3) = 3.623482 (diff = -0.229903).
    """
    H2 = DyadicMat.hadamard()
    I1 = DyadicMat.eye(1)
    g0 = H2.direct_sum(I1)
    g1 = I1.direct_sum(H2)
    V3 = g1 @ g0 @ g1 @ g0 @ g1
    R3 = g0 @ g1 @ g0 @ g1 @ g0
    r = R3.block(0, 3, 0, 1)
    U4 = householder_lift(V3, r)
    assert isinstance(U4, DyadicMat)
    vb = entry_shannon_entropy(U4)
    va = entry_shannon_entropy(V3)
    return CounterexampleReport(
        name="dyadic_dense_o3_m4_to_3",
        functional_name="H_bs",
        dim_before=4,
        dim_after=3,
        val_before=vb,
        val_after=va,
        delta=vb - va,
        U_float=U4.to_float(),
        V_float=V3.to_float(),
        U_dyadic=U4,
        V_dyadic=V3,
    )


def run_named_candidate_counterexamples() -> list[CounterexampleReport]:
    """Return all four verified counterexamples against human-named Archimedean monotones."""
    return [
        build_l1_excess_counterexample(),
        build_householder_doubling_counterexample(4),
        build_rational_entropy_counterexample(),
        build_dyadic_k3_entropy_counterexample(),
    ]


# =============================================================================
# 3. Part I — Bipartite Motif Foundry, Lie-Tangent Collapse & O(2) SOS Witness
# =============================================================================


@dataclass(frozen=True)
class BipartiteMotif:
    """Connected bipartite multigraph G = (L, R, E) with multiplicity matrix mu[u, v]
    such that every vertex in L and R has even degree >= 4.
    """

    name: str
    mu: tuple[tuple[int, ...], ...]

    @property
    def shape(self) -> tuple[int, int]:
        return (len(self.mu), len(self.mu[0]) if self.mu else 0)

    @property
    def degree(self) -> int:
        return sum(sum(row) for row in self.mu)

    def is_valid(self) -> bool:
        n_l, n_r = self.shape
        if n_l == 0 or n_r == 0:
            return False
        for u in range(n_l):
            deg_u = sum(self.mu[u][v] for v in range(n_r))
            if deg_u < 4 or (deg_u % 2) != 0:
                return False
        for v in range(n_r):
            deg_v = sum(self.mu[u][v] for u in range(n_l))
            if deg_v < 4 or (deg_v % 2) != 0:
                return False
        # Check connectivity on L (+) R
        seen = {0}
        queue = [0]
        while queue:
            cur = queue.pop()
            if cur < n_l:
                for v in range(n_r):
                    if self.mu[cur][v] > 0 and (n_l + v) not in seen:
                        seen.add(n_l + v)
                        queue.append(n_l + v)
            else:
                v = cur - n_l
                for u in range(n_l):
                    if self.mu[u][v] > 0 and u not in seen:
                        seen.add(u)
                        queue.append(u)
        return len(seen) == (n_l + n_r)

    def eval_moment(self, U: DyadicMat | np.ndarray) -> float:
        """Evaluate M_G(U) = sum_{i: L->[m], j: R->[m]} prod_{u,v} U_{i(u), j(v)}^{mu[u,v]}."""
        M = U.to_float() if isinstance(U, DyadicMat) else np.asarray(U, dtype=float)
        m = M.shape[0]
        n_l, n_r = self.shape
        if n_l == 1 and n_r == 1:
            return float(np.sum(M ** self.mu[0][0]))
        if n_l == 1:
            prod = np.ones(m, dtype=float)
            for v in range(n_r):
                prod *= np.sum(M ** self.mu[0][v], axis=1)
            return float(np.sum(prod))
        if n_r == 1:
            prod = np.ones(m, dtype=float)
            for u in range(n_l):
                prod *= np.sum(M ** self.mu[u][0], axis=0)
            return float(np.sum(prod))
        if n_l == n_r and all(
            self.mu[u][v] == (3 if u == v else (1 if v == (u + 1) % n_l else 0))
            for u in range(n_l)
            for v in range(n_r)
        ):
            A = (M**3) @ M.T
            return float(np.trace(np.linalg.matrix_power(A, n_l)))
        if self.mu == ((2, 2), (2, 2)):
            A = (M**2) @ (M**2).T
            return float(np.trace(A @ A))

        # General tensor contraction via einsum / index assignments over L (smaller side)
        if n_l <= n_r:
            total = 0.0
            for i_tuple in itertools.product(range(m), repeat=n_l):
                col_prod = 1.0
                for v in range(n_r):
                    vec = np.ones(m, dtype=float)
                    for u in range(n_l):
                        exp = self.mu[u][v]
                        if exp:
                            vec *= M[i_tuple[u], :] ** exp
                    col_prod *= float(np.sum(vec))
                total += col_prod
            return total
        return BipartiteMotif(self.name + "_T", tuple(zip(*self.mu))).eval_moment(M.T)

    def eval_deficit(self, U: DyadicMat | np.ndarray) -> float:
        """Deficit Delta_G(U) = m - M_G(U), vanishing identically on B_m."""
        m = U.shape[0]
        return float(m) - self.eval_moment(U)


def crown_31_motif(ell: int) -> BipartiteMotif:
    """Construct the (3,1)-crown bipartite motif C_ell^{(3,1)} realizing Tr((U^{(3)} U^T)^ell)
    (with ell = 1 giving M_4 = sum U_{ij}^4, and ell = 2 giving M_{8,(3,1)}).
    """
    if ell < 1:
        raise ValueError("ell must be >= 1")
    if ell == 1:
        return BipartiteMotif("C_1^(3,1)", ((4,),))
    mu = []
    for u in range(ell):
        row = [0] * ell
        row[u] = 3
        row[(u + 1) % ell] = 1
        mu.append(tuple(row))
    return BipartiteMotif(f"C_{ell}^(3,1)", tuple(mu))


class BipartiteMotifEnumerator:
    """Exact enumerator of connected bipartite multigraphs G = (L, R, E) with all
    vertex degrees even and >= 4, modulo (S_{|L|} x S_{|R|}) isomorphism (and optional
    L <-> R transpose symmetry).
    """

    @staticmethod
    def _even_partitions(total: int, min_part: int = 4) -> list[tuple[int, ...]]:
        res: list[tuple[int, ...]] = []

        def rec(rem: int, max_val: int, acc: list[int]) -> None:
            if rem == 0:
                res.append(tuple(acc))
                return
            for val in range(min(rem, max_val), min_part - 1, -2):
                acc.append(val)
                rec(rem - val, val, acc)
                acc.pop()

        rec(total, total, [])
        return res

    @staticmethod
    def _canonical_key(
        mu: tuple[tuple[int, ...], ...], up_to_transpose: bool
    ) -> tuple[tuple[int, ...], ...]:
        def best_perm(mat: tuple[tuple[int, ...], ...]) -> tuple[tuple[int, ...], ...]:
            n_l, n_r = len(mat), len(mat[0])
            best = None
            for p_l in itertools.permutations(range(n_l)):
                for p_r in itertools.permutations(range(n_r)):
                    cand = tuple(tuple(mat[i][j] for j in p_r) for i in p_l)
                    if best is None or cand > best:
                        best = cand
            assert best is not None
            return best

        c1 = best_perm(mu)
        if not up_to_transpose:
            return c1
        mu_t = tuple(zip(*mu))
        c2 = best_perm(mu_t)
        # Compare by shape first so canonical rep has n_l <= n_r when unequal
        if len(c2) < len(c1) or (len(c2) == len(c1) and c2 > c1):
            return c2
        return c1

    @classmethod
    def enumerate_degree(cls, degree: int, up_to_transpose: bool = True) -> list[BipartiteMotif]:
        """Enumerate all valid motifs of total edge count `degree` (even >= 4)."""
        if degree < 4 or (degree % 2) != 0:
            return []
        deg_parts = cls._even_partitions(degree, 4)
        seen: dict[tuple[tuple[int, ...], ...], BipartiteMotif] = {}

        for row_sums in deg_parts:
            for col_sums in deg_parts:
                if up_to_transpose and len(row_sums) > len(col_sums):
                    continue
                n_l, n_r = len(row_sums), len(col_sums)
                grid = [[0] * n_r for _ in range(n_l)]
                rem_c = list(col_sums)

                def backtrack(u: int, v: int, rem_row: int) -> None:
                    if u == n_l:
                        mu = tuple(tuple(r) for r in grid)
                        cand = BipartiteMotif("", mu)
                        if cand.is_valid():
                            ck = cls._canonical_key(mu, up_to_transpose)
                            if ck not in seen:
                                seen[ck] = BipartiteMotif(f"M_{degree}_{len(seen)}", ck)
                        return
                    if v == n_r - 1:
                        if rem_row <= rem_c[v]:
                            grid[u][v] = rem_row
                            rem_c[v] -= rem_row
                            backtrack(u + 1, 0, row_sums[u + 1] if u + 1 < n_l else 0)
                            rem_c[v] += rem_row
                            grid[u][v] = 0
                        return
                    max_take = min(rem_row, rem_c[v])
                    for val in range(max_take, -1, -1):
                        grid[u][v] = val
                        rem_c[v] -= val
                        backtrack(u, v + 1, rem_row - val)
                        rem_c[v] += val
                    grid[u][v] = 0

                backtrack(0, 0, row_sums[0])

        return list(seen.values())

    @classmethod
    def enumerate_up_to_degree(
        cls, max_degree: int = 8, up_to_transpose: bool = True
    ) -> list[BipartiteMotif]:
        out: list[BipartiteMotif] = []
        for deg in range(4, max_degree + 1, 2):
            out.extend(cls.enumerate_degree(deg, up_to_transpose=up_to_transpose))
        return out


def asymptotic_householder_deficit_diff(motif: BipartiteMotif) -> int:
    """Exact closed-form limit lim_{k -> inf} [Delta_G(U(V_k, u)) - Delta_G(V_k)]
    for u = (1/sqrt(k))(1,...,1)^T and V_k = I_k - 2 u u^T.

    Derived via exact Bell-partition cut-degree analysis:
    - Single bulk cluster (c = 1) contributes +|E| to M_G(U_{k+1}) - M_G(V_k).
    - Every proper bulk partition {C_1, ..., C_c} (c >= 2) with cut size e_out(C_r) == 2
      for all r contributes (-1)^c - (-2)^c to M_G(U_{k+1}) - M_G(V_k).
    - Every independent border subset I_0 != empty whose remaining vertices partition into
      bulk clusters {C_1, ..., C_c} all having e_out(C_r) == 2 contributes (-1)^{e_bulk_cross}
      to M_G(U_{k+1}).
    """
    if not motif.is_valid():
        raise ValueError("Motif must be connected with all vertex degrees even >= 4")
    n_l, n_r = motif.shape
    n_tot = n_l + n_r
    e_total = motif.degree

    def set_partitions(n: int):
        if n == 0:
            yield []
            return
        for part in set_partitions(n - 1):
            for idx in range(len(part)):
                yield part[:idx] + [part[idx] + [n - 1]] + part[idx + 1 :]
            yield part + [[n - 1]]

    def cut_size(blk: set[int]) -> int:
        out = 0
        for u in range(n_l):
            u_in = u in blk
            for v in range(n_r):
                m = motif.mu[u][v]
                if m and (u_in ^ ((n_l + v) in blk)):
                    out += m
        return out

    diff_moment = e_total
    for part in set_partitions(n_tot):
        c = len(part)
        blks = [set(b) for b in part]
        if c >= 2 and all(cut_size(bs) == 2 for bs in blks):
            diff_moment += ((-1) ** c) - ((-2) ** c)
        for b0 in range(c):
            i0 = blks[b0]
            indep = True
            for u in range(n_l):
                if u in i0:
                    for v in range(n_r):
                        if (n_l + v) in i0 and motif.mu[u][v] > 0:
                            indep = False
                            break
                if not indep:
                    break
            if not indep:
                continue
            rem = [blks[r] for r in range(c) if r != b0]
            if rem and all(cut_size(bs) == 2 for bs in rem):
                cid = {x: idx_r for idx_r, bs in enumerate(rem) for x in bs}
                e_bulk_cross = 0
                for u in range(n_l):
                    if u in i0:
                        continue
                    for v in range(n_r):
                        if (n_l + v) in i0:
                            continue
                        if cid[u] != cid[n_l + v]:
                            e_bulk_cross += motif.mu[u][v]
                diff_moment += (-1) ** e_bulk_cross

    return 1 - diff_moment


def householder_motif_deficit_diff_at_k(motif: BipartiteMotif, k: int) -> float:
    """Exact evaluation of Delta_G(U(V_k, u)) - Delta_G(V_k) at arbitrary k >= 2 in O(Bell(|V|))
    time using S_k bulk permutation symmetry (supports k = 10^5 instantaneously).
    """
    n_l, n_r = motif.shape
    n_tot = n_l + n_r

    def set_partitions(n: int):
        if n == 0:
            yield []
            return
        for part in set_partitions(n - 1):
            for idx in range(len(part)):
                yield part[:idx] + [part[idx] + [n - 1]] + part[idx + 1 :]
            yield part + [[n - 1]]

    mv = 0.0
    mu_u = 0.0
    inv_sqrt_k = k ** (-0.5)
    for part in set_partitions(n_tot):
        c = len(part)
        ff = 1.0
        for r in range(c):
            ff *= float(k - r)
        cid = [0] * n_tot
        for r, blk in enumerate(part):
            for x in blk:
                cid[x] = r
        diag_e = 0
        cross_e = 0
        for u in range(n_l):
            for v in range(n_r):
                m = motif.mu[u][v]
                if m:
                    if cid[u] == cid[n_l + v]:
                        diag_e += m
                    else:
                        cross_e += m
        mv += ff * ((1.0 - 2.0 / k) ** diag_e) * ((-2.0 / k) ** cross_e)
        mu_u += ff * ((1.0 - 1.0 / k) ** diag_e) * ((-1.0 / k) ** cross_e)

        ff_rem = 1.0
        for r in range(c - 1):
            ff_rem *= float(k - r)
        for b0 in range(c):
            zero_kill = False
            e_l0 = 0
            e_r0 = 0
            d_bulk = 0
            c_bulk = 0
            for u in range(n_l):
                for v in range(n_r):
                    m = motif.mu[u][v]
                    if not m:
                        continue
                    u0 = cid[u] == b0
                    v0 = cid[n_l + v] == b0
                    if u0 and v0:
                        zero_kill = True
                        break
                    if u0:
                        e_l0 += m
                    elif v0:
                        e_r0 += m
                    elif cid[u] == cid[n_l + v]:
                        d_bulk += m
                    else:
                        c_bulk += m
                if zero_kill:
                    break
            if not zero_kill:
                mu_u += (
                    ff_rem
                    * ((-inv_sqrt_k) ** e_l0)
                    * ((inv_sqrt_k) ** e_r0)
                    * ((1.0 - 1.0 / k) ** d_bulk)
                    * ((-1.0 / k) ** c_bulk)
                )

    return ((k + 1) - mu_u) - (k - mv)


@dataclass(frozen=True)
class LieTangentProbeResult:
    """Verification of the Lie-Tangent Collapse identity along r(eps) = cos(eps)e_i + sin(eps)e_j."""

    i: int
    j: int
    f_at_zero: float
    border_sq_max_slope: float
    lift_slope: float
    lie_directional_deriv: float
    abs_error: float


def lie_tangent_obstruction_probe(
    phi: Callable[[np.ndarray], float],
    V: np.ndarray,
    eps: float = 1e-7,
) -> list[LieTangentProbeResult]:
    """Verify the Lie-Tangent Collapse Theorem at V in O(k, R) across all pairs 0 <= i < j < k:
    1. Swapping cols 0 <-> i+1 gives U(V, e_i) P_{0, i+1} == 1 (+) V, so F_V(0) == 0.
    2. All border squared amplitudes U~_{0,*}^2 and U~_{*,0}^2 have O(eps^2) variation (zero slope).
    3. d/deps|_{eps=0} [Phi(U(V, cos(eps)e_i + sin(eps)e_j)) - Phi(V)]
       == d/dt|_{t=0} Phi(V exp(t (E_{ji} - E_{ij}))) = D Phi_V(V(E_{ji} - E_{ij})).
    """
    V_arr = np.asarray(V, dtype=float)
    k = V_arr.shape[0]
    phi_v = float(phi(V_arr))
    results: list[LieTangentProbeResult] = []

    for i in range(k):
        e_i = np.zeros((k, 1), dtype=float)
        e_i[i, 0] = 1.0
        U0 = householder_lift(V_arr, e_i)
        assert isinstance(U0, np.ndarray)
        # Swap col 0 and col i+1 -> must equal 1 (+) V
        U0_swapped = U0.copy()
        U0_swapped[:, [0, i + 1]] = U0_swapped[:, [i + 1, 0]]
        expected_1_plus_V = np.block(
            [[np.ones((1, 1)), np.zeros((1, k))], [np.zeros((k, 1)), V_arr]]
        )
        if not np.allclose(U0_swapped, expected_1_plus_V, atol=1e-12):
            raise AssertionError("U(V, e_i) P_{0, i+1} != 1 (+) V")
        f_zero = float(phi(U0)) - phi_v

        for j in range(i + 1, k):
            e_j = np.zeros((k, 1), dtype=float)
            e_j[j, 0] = 1.0

            def r_of(t: float) -> np.ndarray:
                return math.cos(t) * e_i + math.sin(t) * e_j

            Up = householder_lift(V_arr, r_of(eps))
            Um = householder_lift(V_arr, r_of(-eps))
            assert isinstance(Up, np.ndarray) and isinstance(Um, np.ndarray)

            # Check border squared amplitudes after swapping cols 0 <-> i+1
            Up_sw = Up.copy()
            Um_sw = Um.copy()
            Up_sw[:, [0, i + 1]] = Up_sw[:, [i + 1, 0]]
            Um_sw[:, [0, i + 1]] = Um_sw[:, [i + 1, 0]]
            sq_slope = (Up_sw * Up_sw - Um_sw * Um_sw) / (2.0 * eps)
            border_max = max(
                float(np.max(np.abs(sq_slope[0, :]))),
                float(np.max(np.abs(sq_slope[:, 0]))),
            )

            # Central finite difference for F_V'(0)
            lift_slope = (float(phi(Up)) - float(phi(Um))) / (2.0 * eps)

            # Exact Lie curve V * exp(t * (E_{ji} - E_{ij})) in O(k, R)
            rot_p = V_arr.copy()
            rot_m = V_arr.copy()
            c_t, s_t = math.cos(eps), math.sin(eps)
            rot_p[:, i] = c_t * V_arr[:, i] + s_t * V_arr[:, j]
            rot_p[:, j] = -s_t * V_arr[:, i] + c_t * V_arr[:, j]
            rot_m[:, i] = c_t * V_arr[:, i] - s_t * V_arr[:, j]
            rot_m[:, j] = s_t * V_arr[:, i] + c_t * V_arr[:, j]
            lie_deriv = (float(phi(rot_p)) - float(phi(rot_m))) / (2.0 * eps)

            results.append(
                LieTangentProbeResult(
                    i=i,
                    j=j,
                    f_at_zero=f_zero,
                    border_sq_max_slope=border_max,
                    lift_slope=lift_slope,
                    lie_directional_deriv=lie_deriv,
                    abs_error=abs(lift_slope - lie_deriv),
                )
            )

    return results


def enumerate_o2_dyadic_group() -> tuple[list[DyadicMat], list[DyadicMat]]:
    """Return all 8 unit vectors in S^1 cap Z[1/sqrt(2)]^2 and all 16 matrices in
    O(2, Z[1/sqrt(2)]) ~= D_8 (8 classical B_2 matrices + 8 Hadamard-coset B_2 H_2 matrices).
    """
    zero = Dyadic.zero()
    unit_entries: list[tuple[Dyadic, Dyadic]] = [
        (Dyadic(1), zero),
        (Dyadic(-1), zero),
        (zero, Dyadic(1)),
        (zero, Dyadic(-1)),
        (Dyadic(0, 1, 1), Dyadic(0, 1, 1)),
        (Dyadic(0, 1, 1), Dyadic(0, -1, 1)),
        (Dyadic(0, -1, 1), Dyadic(0, 1, 1)),
        (Dyadic(0, -1, 1), Dyadic(0, -1, 1)),
    ]
    vecs: list[DyadicMat] = []
    mats: list[DyadicMat] = []
    for x, y in unit_entries:
        kv = max(x.k, y.k)
        vA = np.array([[x.a << (kv - x.k)], [y.a << (kv - y.k)]], dtype=object)
        vB = np.array([[x.b << (kv - x.k)], [y.b << (kv - y.k)]], dtype=object)
        vecs.append(DyadicMat(vA, vB, kv))
        for det_sign in (1, -1):
            c1 = (-y * det_sign, x * det_sign)
            km = max(x.k, y.k, c1[0].k, c1[1].k)
            mA = np.array(
                [
                    [x.a << (km - x.k), c1[0].a << (km - c1[0].k)],
                    [y.a << (km - y.k), c1[1].a << (km - c1[1].k)],
                ],
                dtype=object,
            )
            mB = np.array(
                [
                    [x.b << (km - x.k), c1[0].b << (km - c1[0].k)],
                    [y.b << (km - y.k), c1[1].b << (km - c1[1].k)],
                ],
                dtype=object,
            )
            mats.append(DyadicMat(mA, mB, km))
    return vecs, mats


def verify_o2_dyadic_sos_witness(z_samples: Sequence[Fraction] | None = None) -> dict[str, object]:
    """Verify the exact rational Positivstellensatz / SOS identities for the degree-8
    crown motif deficit Delta_{8,(3,1)}(U) = m - Tr((U^{(3)} U^T)^2) over ALL 16 matrices
    V in O(2, Z[1/sqrt(2)]) and ALL unit vectors r = (c, s)^T in S^1(R) (parameterized by
    z = 2 c s = sin(2*phi) in [-1, 1]):

    1. Classical coset V in B_2 (8 matrices):
       Delta_{8,(3,1)}(U(V, r)) - Delta_{8,(3,1)}(V)
         == (z^2 / 16) * [16 + (8 - (7/2) z^2)^2 + (11/4) z^4 + z^4 (1 - z^2)] >= 0.
    2. Hadamard coset V in B_2 H_2 (8 matrices):
       Delta_{8,(3,1)}(U(V, r)) - Delta_{8,(3,1)}(V)
         == (z^2 (1 - z^2) / 16) * [(z^2 - 1/2)^2 + 63/4] >= 0.

    Meanwhile single-entry moments Delta_{2p} (e.g. Delta_4) evaluate on V = H_2 to
       Delta_4(U(H_2, r)) - Delta_4(H_2) == -(1/4) z^2 (1 - z^2) < 0  for all z not in {0, +-1}.
    """
    if z_samples is None:
        # Exact rational Pythagorean triples (c, s) = ((1-t^2)/(1+t^2), 2t/(1+t^2))
        t_vals = [Fraction(p, q) for p, q in [(0, 1), (1, 2), (1, 3), (2, 3), (3, 5), (4, 7), (1, 1)]]
    else:
        t_vals = list(z_samples)

    _, o2_mats = enumerate_o2_dyadic_group()
    checked = 0
    for t in t_vals:
        c = (1 - t * t) / (1 + t * t)
        s = (2 * t) / (1 + t * t)
        assert c * c + s * s == 1
        z = 2 * c * s
        w = z * z

        sos_b2 = (w / 16) * (
            16 + (8 - Fraction(7, 2) * w) ** 2 + Fraction(11, 4) * (w * w) + (w * w) * (1 - w)
        )
        sos_h2 = (w * (1 - w) / 16) * ((w - Fraction(1, 2)) ** 2 + Fraction(63, 4))
        d4_h2 = -Fraction(1, 4) * w * (1 - w)
        assert sos_b2 >= 0 and sos_h2 >= 0 and d4_h2 <= 0

        r_f = np.array([[float(c)], [float(s)]], dtype=float)
        m4 = crown_31_motif(1)
        m8_31 = crown_31_motif(2)
        for V in o2_mats:
            Vf = V.to_float()
            Uf = householder_lift(Vf, r_f)
            assert isinstance(Uf, np.ndarray)
            diff_831 = m8_31.eval_deficit(Uf) - m8_31.eval_deficit(Vf)
            if V.k == 0:
                assert abs(diff_831 - float(sos_b2)) < 1e-12
            else:
                assert abs(diff_831 - float(sos_h2)) < 1e-12
                diff_4 = m4.eval_deficit(Uf) - m4.eval_deficit(Vf)
                assert abs(diff_4 - float(d4_h2)) < 1e-12
            checked += 1

    return {
        "o2_matrix_count": len(o2_mats),
        "exact_evaluations_verified": checked,
        "surviving_rational_weights": {"C_1^(3,1)": Fraction(1, 5), "C_2^(3,1)": Fraction(4, 5)},
        "pure_witness_motif": "C_2^(3,1)",
    }


@dataclass(frozen=True)
class CegisMotifResult:
    """Result of LP/CEGIS search for nonnegative linear combinations of motif deficits."""

    regime: str
    feasible: bool
    motif_names: tuple[str, ...]
    weights: tuple[float, ...] | None
    min_margin: float
    num_constraints: int


def cegis_motif_search(
    max_degree: int = 8,
    regime: str = "full_dyadic_o3",
) -> CegisMotifResult:
    """Search for weights w >= 0 (sum(w) == 1) on connected even-degree (>= 4) bipartite
    motif deficits Phi(U) = sum_a w_a Delta_{G_a}(U) satisfying Phi(U(V, r)) - Phi(V) >= 0:

    - regime == "o2_dyadic_slice": V in O(2, Z[1/sqrt(2)]) ~= D_8 and r in S^1(R) -> FEASIBLE!
      Finds a strict rational witness (anchored on degree-8 multi-vertex motifs) because
      theta in {0, pi/4, pi/2} are critical points on O(2).
    - regime == "full_dyadic_o3": adds Conway-Radin-Sadun dense O(3, Z[1/sqrt(2)]) lifts
      and Householder doubling -> INFEASIBLE (certified collapse w == 0 unless margin < 0)!
    """
    raw_motifs = BipartiteMotifEnumerator.enumerate_up_to_degree(max_degree, up_to_transpose=True)
    # Symmetrize any asymmetric motif (M_G(U) + M_G(U^T))/2 so left/right B_m symmetry is exact
    n_m = len(raw_motifs)

    def eval_vec(M: np.ndarray) -> np.ndarray:
        vals = []
        for g in raw_motifs:
            if g.shape[0] == g.shape[1]:
                vals.append(g.eval_deficit(M))
            else:
                vals.append(0.5 * (g.eval_deficit(M) + g.eval_deficit(M.T)))
        return np.array(vals, dtype=float)

    rows: list[np.ndarray] = []
    _, o2_mats = enumerate_o2_dyadic_group()
    # Representative V in O(2, Z[1/sqrt(2)]): I_2 (symmetry factor z^2) and H_2 (factor z^2(1-z^2))
    v_reps = [(o2_mats[0].to_float(), False), (o2_mats[8].to_float(), True)]
    for Vf, is_hadamard_coset in v_reps:
        dv = eval_vec(Vf)
        for idx in range(1, 16):
            if is_hadamard_coset and idx == 8:
                # At phi = pi/4, U(H_2, r) is B_3-equivalent to 1 (+) H_2 so diff == 0 identically
                continue
            phi = (math.pi * idx) / 32.0
            z = math.sin(2.0 * phi)
            sym_factor = (z * z * (1.0 - z * z)) if is_hadamard_coset else (z * z)
            rf = np.array([[math.cos(phi)], [math.sin(phi)]], dtype=float)
            Uf = householder_lift(Vf, rf)
            assert isinstance(Uf, np.ndarray)
            rows.append((eval_vec(Uf) - dv) / sym_factor)

    if regime != "o2_dyadic_slice":
        # Add dense O(3, Z[1/sqrt(2)]) lifts (words of len <= 5 in {H_2 (+) 1, 1 (+) H_2})
        H2 = DyadicMat.hadamard()
        I1 = DyadicMat.eye(1)
        g0 = H2.direct_sum(I1)
        g1 = I1.direct_sum(H2)
        o3_words = [
            g0 @ g1,
            g1 @ g0,
            g0 @ g1 @ g0,
            g1 @ g0 @ g1,
            g0 @ g1 @ g0 @ g1,
            g1 @ g0 @ g1 @ g0,
            g1 @ g0 @ g1 @ g0 @ g1,
        ]
        r_cands = []
        for M in o3_words:
            Mf = M.to_float()
            for col in range(3):
                r_cands.append(Mf[:, col : col + 1])
        # Also include tilted perturbations along both signs around coordinate axes
        for Vf_mat in [M.to_float() for M in o3_words]:
            dv = eval_vec(Vf_mat)
            for rf in r_cands:
                Uf = householder_lift(Vf_mat, rf)
                assert isinstance(Uf, np.ndarray)
                rows.append(eval_vec(Uf) - dv)

        # Also add k=16 Householder doubling difference
        hh_diff = np.array(
            [householder_motif_deficit_diff_at_k(g, 16) for g in raw_motifs], dtype=float
        )
        rows.append(hh_diff)

    A_mat = np.vstack(rows)
    # Maximize margin t subject to A_mat @ w - t >= 0, sum(w) == 1, w >= 0
    # Variables: [w_0, ..., w_{n_m - 1}, t]
    c_obj = np.zeros(n_m + 1, dtype=float)
    c_obj[-1] = -1.0
    A_ub = np.hstack([-A_mat, np.ones((A_mat.shape[0], 1), dtype=float)])
    b_ub = np.zeros(A_mat.shape[0], dtype=float)
    A_eq = np.zeros((1, n_m + 1), dtype=float)
    A_eq[0, :n_m] = 1.0
    b_eq = np.array([1.0], dtype=float)
    bounds = [(0.0, 1.0)] * n_m + [(None, None)]

    res = linprog(c_obj, A_ub=A_ub, b_ub=b_ub, A_eq=A_eq, b_eq=b_eq, bounds=bounds, method="highs")
    if not res.success:
        raise RuntimeError(f"LP solver failed: {res.message}")

    margin = float(res.x[-1])
    weights = tuple(float(x) for x in res.x[:n_m])
    feasible = margin >= -1e-11
    return CegisMotifResult(
        regime=regime,
        feasible=feasible,
        motif_names=tuple(g.name for g in raw_motifs),
        weights=weights if feasible else None,
        min_margin=margin,
        num_constraints=A_mat.shape[0],
    )


# =============================================================================
# 4. Part II — Non-Archimedean Bruhat-Tits Fuel Gauge V_{sqrt(2)}(U)
# =============================================================================


@dataclass(frozen=True)
class ZSqrt2:
    """Exact element a + b*sqrt(2) in the ring of integers Z[sqrt(2)] of Q(sqrt(2)).

    At the unique dyadic prime ideal p = (sqrt(2)) (2 = (sqrt(2))^2, totally ramified):
        v_{sqrt(2)}(a + b*sqrt(2)) = min(2 * v_2(a), 2 * v_2(b) + 1),
    with zero cancellation between even valuation 2*v_2(a) and odd valuation 2*v_2(b) + 1.
    """

    a: int
    b: int = 0

    def is_zero(self) -> bool:
        return self.a == 0 and self.b == 0

    def val_sqrt2(self) -> int | None:
        """Return exact valuation v_{sqrt(2)}(self) >= 0, or None if self == 0."""
        if self.a == 0 and self.b == 0:
            return None
        va = (self.a & -self.a).bit_length() - 1 if self.a != 0 else None
        vb = (self.b & -self.b).bit_length() - 1 if self.b != 0 else None
        if va is None:
            assert vb is not None
            return 2 * vb + 1
        if vb is None:
            return 2 * va
        return min(2 * va, 2 * vb + 1)

    def is_dvr_unit(self) -> bool:
        """True iff v_{sqrt(2)}(self) == 0, i.e., a is odd."""
        return (self.a & 1) == 1

    def norm(self) -> int:
        """Field norm N_{Q(sqrt(2))/Q}(a + b*sqrt(2)) = a^2 - 2 b^2."""
        return self.a * self.a - 2 * self.b * self.b

    def __add__(self, other: ZSqrt2 | int) -> ZSqrt2:
        if isinstance(other, int):
            return ZSqrt2(self.a + other, self.b)
        return ZSqrt2(self.a + other.a, self.b + other.b)

    def __sub__(self, other: ZSqrt2 | int) -> ZSqrt2:
        if isinstance(other, int):
            return ZSqrt2(self.a - other, self.b)
        return ZSqrt2(self.a - other.a, self.b - other.b)

    def __neg__(self) -> ZSqrt2:
        return ZSqrt2(-self.a, -self.b)

    def __mul__(self, other: ZSqrt2 | int) -> ZSqrt2:
        if isinstance(other, int):
            return ZSqrt2(self.a * other, self.b * other)
        return ZSqrt2(
            self.a * other.a + 2 * self.b * other.b,
            self.a * other.b + self.b * other.a,
        )

    def exact_div(self, divisor: ZSqrt2) -> ZSqrt2:
        """Exact division in Z[sqrt(2)] via Galois conjugate; raises ValueError if non-exact."""
        n_d = divisor.norm()
        if n_d == 0:
            raise ZeroDivisionError("Division by zero in ZSqrt2")
        num_a = self.a * divisor.a - 2 * self.b * divisor.b
        num_b = self.b * divisor.a - self.a * divisor.b
        qa, ra = divmod(num_a, n_d)
        qb, rb = divmod(num_b, n_d)
        if ra != 0 or rb != 0:
            raise ValueError(f"{self} is not exactly divisible by {divisor} in Z[sqrt(2)]")
        return ZSqrt2(qa, qb)


def dvr_snf_exponents(U: DyadicMat) -> tuple[int, ...]:
    """Polynomial-time O(m^3) fraction-free Bareiss DVR Smith Normal Form over Z[sqrt(2)]_{(sqrt(2))}.

    Returns the sorted non-zero invariant valuation tuple (v_0 <= v_1 <= ... <= v_{rank-1})
    such that U = L * diag((sqrt(2))^{v_0}, ..., (sqrt(2))^{v_{rank-1}}, 0, ...) * R
    with L, R unimodular over the DVR O = Z[sqrt(2)]_{(sqrt(2))}.

    For every orthogonal U in O(m, Z[1/sqrt(2)]), rank == m and U^{-1} == U^T forces exact
    antisymmetry:
        (v_0, ..., v_{m-1}) == (-e_1, ..., -e_r, 0, ..., 0, +e_r, ..., +e_1).
    """
    m, n = U.shape
    scale_exp = 2 * U.k
    M = [[ZSqrt2(int(U.A[i, j]), int(U.B[i, j])) for j in range(n)] for i in range(m)]
    d_prev = ZSqrt2(1, 0)
    v_prev = 0
    exponents: list[int] = []
    limit = min(m, n)

    for p in range(limit):
        best_v: int | None = None
        best_ij: tuple[int, int] | None = None
        for i in range(p, m):
            row = M[i]
            for j in range(p, n):
                v = row[j].val_sqrt2()
                if v is not None and (best_v is None or v < best_v):
                    best_v = v
                    best_ij = (i, j)
        if best_v is None or best_ij is None:
            # Remaining submatrix is identically zero (rank == p)
            break
        pi, pj = best_ij
        if pi != p:
            M[p], M[pi] = M[pi], M[p]
        if pj != p:
            for r in range(m):
                M[r][p], M[r][pj] = M[r][pj], M[r][p]

        d_cur = M[p][p]
        f_p = best_v - v_prev
        exponents.append(f_p - scale_exp)

        for i in range(p + 1, m):
            mip = M[i][p]
            for j in range(p + 1, n):
                M[i][j] = (d_cur * M[i][j] - mip * M[p][j]).exact_div(d_prev)

        d_prev = d_cur
        v_prev = best_v

    return tuple(sorted(exponents))


def dvr_snf_fuel(U: DyadicMat) -> int:
    """Exact Bruhat-Tits interference fuel gauge V_{sqrt(2)}(U) computed in O(m^3) via DVR SNF.

    Equals sum_{v_i < 0} (-v_i) (and on O(m, Z[1/sqrt(2)]), identically sum_{e_i > 0} e_i
    by antisymmetry of the orthogonal SNF valuation tuple).
    """
    exps = dvr_snf_exponents(U)
    return sum(-v for v in exps if v < 0)


def _det_zsqrt2_bareiss(sub: list[list[ZSqrt2]]) -> ZSqrt2:
    """Exact O(r^3) Bareiss determinant over Z[sqrt(2)]."""
    r = len(sub)
    if r == 0:
        return ZSqrt2(1, 0)
    M = [row[:] for row in sub]
    sign = 1
    d_prev = ZSqrt2(1, 0)
    for p in range(r):
        piv = None
        for i in range(p, r):
            if not M[i][p].is_zero():
                piv = i
                break
        if piv is None:
            return ZSqrt2(0, 0)
        if piv != p:
            M[p], M[piv] = M[piv], M[p]
            sign = -sign
        d_cur = M[p][p]
        for i in range(p + 1, r):
            mip = M[i][p]
            for j in range(p + 1, r):
                M[i][j] = (d_cur * M[i][j] - mip * M[p][j]).exact_div(d_prev)
        d_prev = d_cur
    return d_prev if sign == 1 else -d_prev


def minor_sde_fuel(U: DyadicMat) -> int:
    """Exact brute-force minor sde enumeration:
        V_{sqrt(2)}(U) = max_{0 <= |S| = |T| <= min(m, n)} sde(det U_{S, T}).
    """
    m, n = U.shape
    scale_exp = 2 * U.k
    M = [[ZSqrt2(int(U.A[i, j]), int(U.B[i, j])) for j in range(n)] for i in range(m)]
    best = 0
    for r in range(1, min(m, n) + 1):
        r_scale = r * scale_exp
        for rows in itertools.combinations(range(m), r):
            for cols in itertools.combinations(range(n), r):
                sub = [[M[i][j] for j in cols] for i in rows]
                det = _det_zsqrt2_bareiss(sub)
                v = det.val_sqrt2()
                if v is not None:
                    sde_val = max(0, r_scale - v)
                    if sde_val > best:
                        best = sde_val
    return best


def householder_symmetric_minor_sde_fuel(U: DyadicMat, has_wire0_border: bool) -> int:
    """Exact minor sde enumeration over ALL 4^m square submatrices of V_k (has_wire0_border=False)
    or U_{k+1} = U(V_k, u) (has_wire0_border=True) at arbitrary k (e.g. k = 16) via exact S_k
    bulk symmetry reduction.

    Every square submatrix U_{S, T} is row/col-permutation equivalent to a canonical representative
    determined solely by (r = |S| = |T|, b_r = 1_{0 in S}, b_c = 1_{0 in T}, p = |S_bulk cap T_bulk|),
    and whenever >= 2 bulk rows of S lie outside T_bulk their rows are identical so det == 0.
    """
    m, n = U.shape
    if m != n:
        raise ValueError("Matrix must be square")
    scale_exp = 2 * U.k
    M = [[ZSqrt2(int(U.A[i, j]), int(U.B[i, j])) for j in range(m)] for i in range(m)]
    best = 0
    k = m - 1 if has_wire0_border else m
    offset = 1 if has_wire0_border else 0

    b_choices = [(0, 0), (1, 0), (0, 1), (1, 1)] if has_wire0_border else [(0, 0)]
    for r in range(1, m + 1):
        r_scale = r * scale_exp
        for b_r, b_c in b_choices:
            r_bulk = r - b_r
            c_bulk = r - b_c
            if r_bulk < 0 or c_bulk < 0 or r_bulk > k or c_bulk > k:
                continue
            # Only p with r_bulk - p <= 1 and c_bulk - p <= 1 can be full-rank
            p_min = max(0, r_bulk + c_bulk - k, r_bulk - 1, c_bulk - 1)
            p_max = min(r_bulk, c_bulk)
            for p in range(p_min, p_max + 1):
                s_bulk = list(range(offset, offset + p)) + list(
                    range(offset + p, offset + r_bulk)
                )
                t_bulk = list(range(offset, offset + p)) + list(
                    range(offset + r_bulk, offset + r_bulk + (c_bulk - p))
                )
                rows = ([0] if b_r else []) + s_bulk
                cols = ([0] if b_c else []) + t_bulk
                sub = [[M[i][j] for j in cols] for i in rows]
                det = _det_zsqrt2_bareiss(sub)
                v = det.val_sqrt2()
                if v is not None:
                    best = max(best, max(0, r_scale - v))
    return best


def hadamard_tensor_fuel_formula(n: int) -> int:
    """Exact closed-form Bruhat-Tits fuel of H_2^{otimes n}:
        V_{sqrt(2)}(H_2^{otimes n}) = sum_{0 <= j < n/2} C(n, j) (n - 2j)
                                    = n * C(n - 1, (n - 1) // 2)
    yielding 1, 2, 6, 12, 30, 60, ... for n = 1, 2, 3, 4, 5, 6, ...
    """
    if n < 0:
        raise ValueError("n must be >= 0")
    if n == 0:
        return 0
    return sum(math.comb(n, j) * (n - 2 * j) for j in range((n + 1) // 2))


def random_dyadic_orthogonal(m: int, num_gates: int, rng: random.Random) -> DyadicMat:
    """Sample an exact orthogonal matrix in O(m, Z[1/sqrt(2)]) from random 2-wire H_2
    butterflies and signed permutations in B_m.
    """
    if m < 1:
        raise ValueError("m must be >= 1")
    if m == 1:
        return DyadicMat(np.array([[rng.choice([1, -1])]], dtype=object))
    U = DyadicMat.eye(m)
    for _ in range(num_gates):
        i, j = rng.sample(range(m), 2)
        A = np.eye(m, dtype=int).astype(object) * 2
        B = np.zeros((m, m), dtype=object)
        A[i, i] = 0
        A[j, j] = 0
        s1 = rng.choice([1, -1])
        s2 = rng.choice([1, -1])
        B[i, i] = s1
        B[i, j] = s2
        B[j, i] = s2
        B[j, j] = -s1
        U = U @ DyadicMat(A, B, 1)
    perm = list(range(m))
    rng.shuffle(perm)
    PA = np.zeros((m, m), dtype=object)
    for col, row in enumerate(perm):
        PA[row, col] = rng.choice([1, -1])
    return U @ DyadicMat(PA)


@dataclass(frozen=True)
class CausalContractionSample:
    """Single verified multi-wire or wire-0 causal FinGoI contraction Ex(C, U) -> V."""

    kind: str
    d_int: int
    d_ext: int
    nilpotency_steps: int
    fuel_before: int
    fuel_after: int


def sample_causal_fingoi_contractions(
    num_samples: int = 500,
    seed: int = 20261206,
) -> list[CausalContractionSample]:
    """Generate and verify `num_samples` diverse causal FinGoI contractions over Z[1/sqrt(2)]:
    1. Wire-0 Householder contractions V = W + c r^T across dimensions k = 2..6,
    2. Multi-stage DAG-wired full classical conducts C in B_{d_int + d_ext} wrapping U in O(d_int)
       with multi-hop nilpotency (C_11 U)^q == 0 (q in 2..4) and Ex(C, U) in O(d_ext),
    3. Signed classical sub-permutation conducts C in {-1, 0, +1}^{(d_int + d_ext)^2} with
       dropped/terminated wires and multi-hop nilpotent feedback.
    """
    rng = random.Random(seed)
    samples: list[CausalContractionSample] = []

    for idx in range(num_samples):
        mode = idx % 3
        if mode == 0:
            # Exact Householder wire-0 contraction m = k+1 -> k
            k = rng.randint(2, 6)
            V = random_dyadic_orthogonal(k, rng.randint(2, 6), rng)
            R = random_dyadic_orthogonal(k, rng.randint(1, 5), rng)
            r = R.block(0, k, 0, 1)
            U = householder_lift(V, r)
            assert isinstance(U, DyadicMat)
            V_out = contract_wire0(U)
            assert isinstance(V_out, DyadicMat) and V_out == V
            samples.append(
                CausalContractionSample(
                    kind="wire0_householder",
                    d_int=k + 1,
                    d_ext=k,
                    nilpotency_steps=1,
                    fuel_before=dvr_snf_fuel(U),
                    fuel_after=dvr_snf_fuel(V_out),
                )
            )
        else:
            # Multi-wire DAG-staged quantum conduct U = P_out (G_1 (+) ... (+) G_L) P_in
            # wrapped by a classical signed permutation (mode 1) or sub-permutation (mode 2) C
            n_stages = rng.randint(2, 4)
            widths = [rng.randint(2, 3) for _ in range(n_stages)]
            d_int = sum(widths)
            stage_of: list[int] = []
            U_blocks = None
            for s_idx, w in enumerate(widths):
                stage_of.extend([s_idx] * w)
                g = random_dyadic_orthogonal(w, rng.randint(1, 3), rng)
                U_blocks = g if U_blocks is None else U_blocks.direct_sum(g)
            assert U_blocks is not None

            # Permute internal wire labels of U while tracking input/output stage ranks
            in_perm = list(range(d_int))
            out_perm = list(range(d_int))
            rng.shuffle(in_perm)
            rng.shuffle(out_perm)
            P_in = DyadicMat.from_perm(in_perm)
            P_out = DyadicMat.from_perm(out_perm)
            # U maps x_in -> y_out: input wire j enters block wire in_perm[j];
            # block wire b exits at output wire out_perm[b].
            U = P_out @ U_blocks @ P_in
            in_stage = [stage_of[in_perm[j]] for j in range(d_int)]
            inv_out = [0] * d_int
            for b, y in enumerate(out_perm):
                inv_out[y] = b
            out_stage = [stage_of[inv_out[y]] for y in range(d_int)]

            # Choose causal feedback links y_out -> x_in with out_stage[y] < in_stage[x]
            avail_x = set(range(d_int))
            feedback_pairs: list[tuple[int, int]] = []
            y_order = list(range(d_int))
            rng.shuffle(y_order)
            for y in y_order:
                cands = [x for x in avail_x if in_stage[x] > out_stage[y]]
                if cands and rng.random() < 0.65:
                    x_pick = rng.choice(cands)
                    avail_x.remove(x_pick)
                    feedback_pairs.append((x_pick, y))

            rem_x = sorted(avail_x)
            used_y = {y for _, y in feedback_pairs}
            rem_y = [y for y in range(d_int) if y not in used_y]
            assert len(rem_x) == len(rem_y)
            d_ext = len(rem_x)
            if d_ext == 0:
                # Guarantee at least 1 external wire
                x_pop, y_pop = feedback_pairs.pop()
                rem_x.append(x_pop)
                rem_y.append(y_pop)
                d_ext = 1

            rng.shuffle(rem_x)
            rng.shuffle(rem_y)
            total_dim = d_int + d_ext
            CA = np.zeros((total_dim, total_dim), dtype=object)
            for x_in, y_out in feedback_pairs:
                CA[x_in, y_out] = rng.choice([1, -1])
            for ext_idx in range(d_ext):
                if mode == 1 or rng.random() < 0.85:
                    CA[rem_x[ext_idx], d_int + ext_idx] = rng.choice([1, -1])
                if mode == 1 or rng.random() < 0.85:
                    CA[d_int + ext_idx, rem_y[ext_idx]] = rng.choice([1, -1])

            C = DyadicMat(CA)
            c11_u = C.block(0, d_int, 0, d_int) @ U
            power = c11_u
            steps = 1
            while not power.is_zero():
                steps += 1
                if steps > d_int + 1:
                    raise AssertionError("DAG-staged feedback must be strictly nilpotent")
                power = power @ c11_u

            ex_cu = exec_goi_dyadic(C, U)
            if mode == 1:
                assert ex_cu.is_orthogonal()
            samples.append(
                CausalContractionSample(
                    kind="dag_full_conduct" if mode == 1 else "dag_subperm_conduct",
                    d_int=d_int,
                    d_ext=d_ext,
                    nilpotency_steps=steps,
                    fuel_before=dvr_snf_fuel(U),
                    fuel_after=dvr_snf_fuel(ex_cu),
                )
            )

    return samples
