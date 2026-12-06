"""Exact Temperley-Lieb TL_n(phi) over Z[zeta_10], 4-strand Jones-Wenzl JW_4 ideal,
and unitary Fibonacci anyon (SU(2)_3 / level r=5) braid representations.

Important mathematical correction to crdtt.pdf:
At loop parameter delta = phi = (1 + sqrt(5)) / 2 (root of unity r = 5, A = e^{3 pi i / 5}),
the quantum dimensions Delta_m = U_m(delta / 2) are:
    Delta_0 = 1,  Delta_1 = phi,  Delta_2 = phi,  Delta_3 = 1,  Delta_4 = 0.
Hence:
  1. JW_4 (on FOUR strands, not 5!) has Markov trace Delta_4 = 0 and generates the
     negligible Markov-radical ideal of TL_n(phi) (quotienting Catalan C_n down to Fibonacci!).
  2. Better still: Delta_1 = phi, Delta_2 = phi, Delta_3 = 1 are ALL UNITS in Z[phi] subset Z[zeta_10]
     (since phi^{-1} = phi - 1), so EVERY braid image in TL_n(phi) AND the projector JW_4 itself
     have 100% EXACT ALGEBRAIC INTEGER COEFFICIENTS in Z[zeta_10] with zero denominators!
"""

from __future__ import annotations
from dataclasses import dataclass
import cmath
import math
from typing import Sequence
import numpy as np


@dataclass(frozen=True)
class Zeta10:
    """Exact element c0 + c1*z + c2*z^2 + c3*z^3 in Z[zeta_10], where z = e^{2 pi i / 10}
    satisfies z^4 - z^3 + z^2 - z + 1 = 0 (so z^4 = z^3 - z^2 + z - 1 and z^5 = -1).
    """

    c0: int
    c1: int = 0
    c2: int = 0
    c3: int = 0

    @staticmethod
    def zero() -> Zeta10:
        return Zeta10(0, 0, 0, 0)

    @staticmethod
    def one() -> Zeta10:
        return Zeta10(1, 0, 0, 0)

    @staticmethod
    def phi() -> Zeta10:
        # phi = 2 cos(pi/5) = z + z^{-1} = 1 + z^2 - z^3
        return Zeta10(1, 0, 1, -1)

    @staticmethod
    def phi_inv() -> Zeta10:
        # phi^{-1} = phi - 1 = z^2 - z^3
        return Zeta10(0, 0, 1, -1)

    @staticmethod
    def kauffman_A() -> Zeta10:
        # A = e^{3 pi i / 5} = z^3
        return Zeta10(0, 0, 0, 1)

    @staticmethod
    def kauffman_A_inv() -> Zeta10:
        # A^{-1} = e^{-3 pi i / 5} = -z^2
        return Zeta10(0, 0, -1, 0)

    def __add__(self, other: Zeta10 | int) -> Zeta10:
        if isinstance(other, int):
            return Zeta10(self.c0 + other, self.c1, self.c2, self.c3)
        return Zeta10(
            self.c0 + other.c0,
            self.c1 + other.c1,
            self.c2 + other.c2,
            self.c3 + other.c3,
        )

    def __sub__(self, other: Zeta10 | int) -> Zeta10:
        if isinstance(other, int):
            return Zeta10(self.c0 - other, self.c1, self.c2, self.c3)
        return Zeta10(
            self.c0 - other.c0,
            self.c1 - other.c1,
            self.c2 - other.c2,
            self.c3 - other.c3,
        )

    def __neg__(self) -> Zeta10:
        return Zeta10(-self.c0, -self.c1, -self.c2, -self.c3)

    def __mul__(self, other: Zeta10 | int) -> Zeta10:
        if isinstance(other, int):
            return Zeta10(self.c0 * other, self.c1 * other, self.c2 * other, self.c3 * other)
        a = (self.c0, self.c1, self.c2, self.c3)
        b = (other.c0, other.c1, other.c2, other.c3)
        p = [0] * 7
        for i in range(4):
            for j in range(4):
                p[i + j] += a[i] * b[j]
        # Reduce z^6 = -z, z^5 = -1, z^4 = z^3 - z^2 + z - 1
        p[1] -= p[6]
        p[0] -= p[5]
        p[3] += p[4]
        p[2] -= p[4]
        p[1] += p[4]
        p[0] -= p[4]
        return Zeta10(p[0], p[1], p[2], p[3])

    def __rmul__(self, other: int) -> Zeta10:
        return self * other

    def conj(self) -> Zeta10:
        # bar(z) = z^{-1} = -z^4, bar(z^2) = -z^3, bar(z^3) = -z^2
        # c0 + c1(-z^3 + z^2 - z + 1) + c2(-z^3) + c3(-z^2)
        return Zeta10(
            self.c0 + self.c1,
            -self.c1,
            self.c1 - self.c3,
            -self.c1 - self.c2,
        )

    def to_complex(self) -> complex:
        z = cmath.exp(2j * math.pi / 10.0)
        return self.c0 + self.c1 * z + self.c2 * (z**2) + self.c3 * (z**3)


PlanarMatching = tuple[int, ...]  # involution on 0 .. 2n-1 (0..n-1 bottom, n..2n-1 top)


def enumerate_planar_matchings(num_points: int) -> list[PlanarMatching]:
    """Enumerate all non-crossing perfect matchings on 0 .. num_points-1 around a circle."""
    if num_points % 2 != 0:
        return []
    memo: dict[tuple[int, int], list[list[tuple[int, int]]]] = {}

    def rec(lo: int, hi: int) -> list[list[tuple[int, int]]]:
        if lo > hi:
            return [[]]
        if (lo, hi) in memo:
            return memo[(lo, hi)]
        out: list[list[tuple[int, int]]] = []
        for mid in range(lo + 1, hi + 1, 2):
            for left in rec(lo + 1, mid - 1):
                for right in rec(mid + 1, hi):
                    out.append([(lo, mid)] + left + right)
        memo[(lo, hi)] = out
        return out

    # Boundary ordering around rectangle: bottom 0..n-1 left-to-right, top 2n-1..n right-to-left
    n = num_points // 2
    perim = list(range(n)) + list(range(2 * n - 1, n - 1, -1))
    res: list[PlanarMatching] = []
    for pairs in rec(0, num_points - 1):
        partner = [0] * num_points
        for u, v in pairs:
            pu, pv = perim[u], perim[v]
            partner[pu] = pv
            partner[pv] = pu
        res.append(tuple(partner))
    res.sort()
    return res


class TemperleyLiebFib:
    """Exact Temperley-Lieb algebra TL_n(phi) over Z[zeta_10] with Markov trace and JW_4 projector."""

    def __init__(self, n: int) -> None:
        self.n = n
        self.basis = enumerate_planar_matchings(2 * n)
        self.index = {m: idx for idx, m in enumerate(self.basis)}
        self.dim = len(self.basis)
        self._mul_table: dict[tuple[int, int], tuple[int, int]] = {}

    def multiply_diagrams(self, d1_idx: int, d2_idx: int) -> tuple[int, int]:
        """Compose d1 (top/later) after d2 (bottom/earlier): returns (result_basis_idx, num_closed_loops).
        Convention: d2 maps bottom(0..n-1) -> mid(n..2n-1); d1 maps mid(0..n-1) -> top(n..2n-1).
        """
        key = (d1_idx, d2_idx)
        if key in self._mul_table:
            return self._mul_table[key]

        n = self.n
        m1 = self.basis[d1_idx]
        m2 = self.basis[d2_idx]
        # Vertices: 0..n-1 (bottom of d2), n..2n-1 (glued seam: top of d2 = bottom of d1), 2n..3n-1 (top of d1)
        # At vertex v:
        # - external bottom b in 0..n-1 connects via m2 to m2[b] (if < n -> external bottom; if >= n -> seam m2[b])
        # - external top t in 2n..3n-1 corresponds to d1's n + (t - 2n) = t - n, connecting via m1
        visited_seam = [False] * n
        partner_ext = [-1] * (2 * n)

        def step_from_d2_top(s: int) -> tuple[str, int]:
            # Enter d1's bottom port s (0..n-1)
            p = m1[s]
            if p < n:
                return ("d1_bot", p)
            return ("ext_top", p)  # p in n..2n-1 is already ext index n..2n-1

        def step_from_d1_bot(s: int) -> tuple[str, int]:
            # Enter d2's top port n + s
            p = m2[n + s]
            if p >= n:
                return ("d2_top", p - n)
            return ("ext_bot", p)

        # Trace open paths starting from every external port 0 .. 2n-1
        for ext in range(2 * n):
            if partner_ext[ext] != -1:
                continue
            if ext < n:
                p = m2[ext]
                if p < n:
                    partner_ext[ext] = p
                    partner_ext[p] = ext
                    continue
                cur_kind, cur_s = "d2_top", p - n
            else:
                p = m1[ext]
                if p >= n:
                    partner_ext[ext] = p
                    partner_ext[p] = ext
                    continue
                cur_kind, cur_s = "d1_bot", p

            while True:
                visited_seam[cur_s] = True
                if cur_kind == "d2_top":
                    nxt_kind, nxt_val = step_from_d2_top(cur_s)
                else:
                    nxt_kind, nxt_val = step_from_d1_bot(cur_s)
                if nxt_kind == "ext_bot":
                    partner_ext[ext] = nxt_val
                    partner_ext[nxt_val] = ext
                    break
                if nxt_kind == "ext_top":
                    partner_ext[ext] = nxt_val
                    partner_ext[nxt_val] = ext
                    break
                cur_kind, cur_s = nxt_kind, nxt_val

        # Count closed internal loops on unvisited seam vertices
        loops = 0
        for s in range(n):
            if visited_seam[s]:
                continue
            loops += 1
            cur_kind, cur_s = "d2_top", s
            while not visited_seam[cur_s]:
                visited_seam[cur_s] = True
                cur_kind, cur_s = step_from_d2_top(cur_s)
                visited_seam[cur_s] = True
                cur_kind, cur_s = step_from_d1_bot(cur_s)

        out_idx = self.index[tuple(partner_ext)]
        self._mul_table[key] = (out_idx, loops)
        return out_idx, loops

    def identity_vec(self) -> list[Zeta10]:
        n = self.n
        id_m = tuple([n + i for i in range(n)] + [i for i in range(n)])
        v = [Zeta10.zero()] * self.dim
        v[self.index[id_m]] = Zeta10.one()
        return v

    def generator_e_vec(self, i: int) -> list[Zeta10]:
        """Temperley-Lieb generator e_i (0 <= i < n - 1) cup-cap on strands (i, i+1)."""
        if not (0 <= i < self.n - 1):
            raise ValueError(f"Invalid generator index {i} for n={self.n}")
        n = self.n
        p = [0] * (2 * n)
        for k in range(n):
            if k not in (i, i + 1):
                p[k] = n + k
                p[n + k] = k
        p[i] = i + 1
        p[i + 1] = i
        p[n + i] = n + i + 1
        p[n + i + 1] = n + i
        v = [Zeta10.zero()] * self.dim
        v[self.index[tuple(p)]] = Zeta10.one()
        return v

    def mul_vecs(self, v1: Sequence[Zeta10], v2: Sequence[Zeta10]) -> list[Zeta10]:
        phi = Zeta10.phi()
        phi_pows = [Zeta10.one()]
        for _ in range(self.n + 1):
            phi_pows.append(phi_pows[-1] * phi)
        out = [Zeta10.zero()] * self.dim
        nz1 = [(i, c) for i, c in enumerate(v1) if c != Zeta10.zero()]
        nz2 = [(j, c) for j, c in enumerate(v2) if c != Zeta10.zero()]
        for i, c1 in nz1:
            for j, c2 in nz2:
                k, loops = self.multiply_diagrams(i, j)
                out[k] = out[k] + (c1 * c2 * phi_pows[loops])
        return out

    def braid_gen_vec(self, i: int, inverse: bool = False) -> list[Zeta10]:
        """sigma_i = A * 1 + A^{-1} * e_i  (or sigma_i^{-1} = A^{-1} * 1 + A * e_i)."""
        A = Zeta10.kauffman_A_inv() if inverse else Zeta10.kauffman_A()
        A_inv = Zeta10.kauffman_A() if inverse else Zeta10.kauffman_A_inv()
        id_v = self.identity_vec()
        ei_v = self.generator_e_vec(i)
        return [A * id_v[k] + A_inv * ei_v[k] for k in range(self.dim)]

    def markov_trace(self, v: Sequence[Zeta10]) -> Zeta10:
        """Exact unnormalized Kauffman/Markov trace closure (connecting bottom i to top n+i):
        each closed loop evaluates to phi. Divide by phi^n for normalized Markov trace in [-1, 1].
        """
        n = self.n
        phi = Zeta10.phi()
        phi_pows = [Zeta10.one()]
        for _ in range(n + 1):
            phi_pows.append(phi_pows[-1] * phi)

        total = Zeta10.zero()
        for idx, coeff in enumerate(v):
            if coeff == Zeta10.zero():
                continue
            m = self.basis[idx]
            visited = [False] * (2 * n)
            loops = 0
            for start in range(2 * n):
                if visited[start]:
                    continue
                loops += 1
                cur = start
                while not visited[cur]:
                    visited[cur] = True
                    p = m[cur]
                    visited[p] = True
                    # Closure identifies i <-> n + i
                    cur = p + n if p < n else p - n
            total = total + coeff * phi_pows[loops]
        return total

    def jones_wenzl_4(self, offset: int = 0) -> list[Zeta10]:
        """Exact 4-strand Jones-Wenzl projector JW_4 on strands [offset .. offset+3] in Z[zeta_10]!
        Uses Wenzl recursion JW_{m+1} = JW_m - (Delta_{m-1} / Delta_m) * JW_m * e_{m-1} * JW_m
        with Delta_0=1, Delta_1=phi, Delta_2=phi, Delta_3=1:
            ratios Delta_{m-1}/Delta_m = [1/phi, phi/phi, phi/1] = [phi^{-1}, 1, phi].
        """
        if offset < 0 or offset + 4 > self.n:
            raise ValueError("offset+4 exceeds strand count")
        jw = self.identity_vec()
        ratios = [Zeta10.phi_inv(), Zeta10.one(), Zeta10.phi()]
        for k_step, ratio in enumerate(ratios):
            ek = self.generator_e_vec(offset + k_step)
            mid = self.mul_vecs(self.mul_vecs(jw, ek), jw)
            jw = [jw[idx] - ratio * mid[idx] for idx in range(self.dim)]
        return jw


class FibonacciRep:
    """Unitary Fibonacci anyon path-model representation of B_n (quotient of TL_n(phi) by JW_4 = 0).

    Basis: sequences (p_0, p_1, ..., p_n) in {1, 2}^{n+1} (1 = vacuum, 2 = tau anyon, or equivalently
    Bratteli paths on {0, 1, 2, 3} vertices of A_4 Coxeter graph starting at 0!)
    Actually, the exact Bratteli diagram of TL_n(2 cos(pi/5)) modulo JW_4 = 0 is the A_4 Dynkin graph:
        0 -- 1 -- 2 -- 3   (quantum dimensions [1]_q=1, [2]_q=phi, [3]_q=phi, [4]_q=1).
    Every walk (v_0=0, v_1, ..., v_n) on 0--1--2--3 of length n is an orthonormal basis state,
    and TL_n(phi) / <JW_4> is EXACTLY the direct sum of End(V_{n, v_n}), with normalized Markov trace:
        tr_Markov(x) / phi^n = sum_{walk w} (Delta_{w[n]} / phi^n) * <w | rho(x) | w> !
    """

    def __init__(self, n: int) -> None:
        self.n = n
        self.walks: list[tuple[int, ...]] = []
        self._enum_walks(n, [0])
        self.dim = len(self.walks)
        self.walk_idx = {w: i for i, w in enumerate(self.walks)}
        phi = (1.0 + math.sqrt(5.0)) / 2.0
        self.phi = phi
        self.qdims = (1.0, phi, phi, 1.0)
        self.e_mats = [self._build_e(i) for i in range(max(0, n - 1))]
        A = cmath.exp(3j * math.pi / 5.0)
        eye = np.eye(self.dim, dtype=np.complex128)
        self.sigma_mats = [A * eye + (1.0 / A) * e for e in self.e_mats]
        self.sigma_inv_mats = [(1.0 / A) * eye + A * e for e in self.e_mats]
        self.weights = np.array([self.qdims[w[-1]] / (phi**n) for w in self.walks], dtype=np.float64)

    def _enum_walks(self, n: int, cur: list[int]) -> None:
        if len(cur) == n + 1:
            self.walks.append(tuple(cur))
            return
        last = cur[-1]
        for nxt in (last - 1, last + 1):
            if 0 <= nxt <= 3:
                cur.append(nxt)
                self._enum_walks(n, cur)
                cur.pop()

    def _build_e(self, i: int) -> np.ndarray:
        """Exact Jones A_4 path-model Hermitian projection matrix for e_i (e_i^2 = phi * e_i)."""
        M = np.zeros((self.dim, self.dim), dtype=np.float64)
        for idx, w in enumerate(self.walks):
            # e_i acts on (w[i], w[i+1], w[i+2]) requiring w[i] == w[i+2]
            if w[i] != w[i + 2]:
                continue
            a = w[i]
            b = w[i + 1]
            # Collect allowed middle vertices b' adjacent to a
            for b2 in (a - 1, a + 1):
                if 0 <= b2 <= 3:
                    w2 = w[: i + 1] + (b2,) + w[i + 2 :]
                    idx2 = self.walk_idx[w2]
                    M[idx2, idx] = math.sqrt(self.qdims[b] * self.qdims[b2]) / self.qdims[a]
        return M.astype(np.complex128)

    def eval_braid(self, word: Sequence[int]) -> np.ndarray:
        """Evaluate braid word where +k means sigma_{k-1} (1-indexed) and -k means sigma_{k-1}^{-1}."""
        U = np.eye(self.dim, dtype=np.complex128)
        for gen in word:
            if gen > 0:
                U = self.sigma_mats[gen - 1] @ U
            elif gen < 0:
                U = self.sigma_inv_mats[(-gen) - 1] @ U
            else:
                raise ValueError("Generator indices are 1-based (+/- 1 .. n-1)")
        return U

    def normalized_markov_trace(self, U: np.ndarray) -> complex:
        return complex(np.sum(self.weights * np.diag(U)))
