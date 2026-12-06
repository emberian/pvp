"""White-Box Dequantizer vs. Obfuscator PvP Framework.

Implements two adversarial white-box quantum-classical PvP games:
  Game 1: White-Box Circuit Forrelation Paradox
    - Polynomial-size high-Forrelation circuit pairs (Phi_{f,g} = 1.0 or >= 0.7):
      1. Maiorana-McFarland (MM) with reversible multi-round Feistel permutation pi
      2. Dillon Partial Spread (PS_ap) via F_{2^m} inversion + nonlinear balanced g_0
      3. Carlet Indirect Sum (IS) combining incompatible bent pairs (destroying flat
         subspaces AND spread origins)
      4. Perturbed non-bent high-Forrelation circuits
    - Obfuscators: dense GL(n, F_2) affine basis changes + 2-share ISW Boolean masking
    - Blue-Team white-box attacks: low-degree Fourier/Pauli truncation, Gowers U^2/U^3
      & discrete Hessian probing, polynomial-time DAG linear-cone recovery, Z3 CEGAR
      flat-subspace recovery, and an exact O(n^2)-query coset-collapse BPP estimator
      of Phi_{f,g} once W is recovered.

  Game 2: Scrambled {Toffoli, H} Loschmidt Echoes (<0^n | V U | 0^n>)
    - Chaotic {Toffoli, H} circuits U with YES = U^T U (overlap 1) vs NO = U^T Z_q U
    - Multi-level sound obfuscator using exact {H, X, Z, CNOT, CZ, CCX, CCZ} equivalences:
      Clifford conjugations, H-rotations of Toffolis, dirty-wire commutator splits,
      Fredkin swaps, CNOT triangles, Miller-Maslov-Dueck reversible resynthesis with
      Barenco dirty-qubit C^3X decompositions, and Hadamard-interleaved non-local cascades.
    - Blue-Team white-box symbolic + spectral dequantizer: commutation-aware involution
      cancellation, canonical CZ/CCZ normalization, bounded-window exact equivalence
      compression, classical sub-block random input probing, and truncated Heisenberg
      Pauli back-propagation with Frobenius norm-retention tracking.
"""

from __future__ import annotations

from dataclasses import dataclass
import math
import random
import time
from typing import Sequence

import numpy as np
import z3

from .dyadic import Dyadic, DyadicMat


# =============================================================================
# GF(2) Linear Algebra Utilities
# =============================================================================


def gf2_matmul(A: np.ndarray, B: np.ndarray) -> np.ndarray:
    return (A.astype(np.int64) @ B.astype(np.int64)) & 1


def gf2_matvec(A: np.ndarray, v: np.ndarray) -> np.ndarray:
    return (A.astype(np.int64) @ v.astype(np.int64)) & 1


def gf2_rank(M: np.ndarray) -> int:
    A = (M.copy() & 1).astype(np.uint8)
    rows, cols = A.shape
    r = 0
    for c in range(cols):
        pivot = -1
        for i in range(r, rows):
            if A[i, c]:
                pivot = i
                break
        if pivot == -1:
            continue
        if pivot != r:
            A[[r, pivot]] = A[[pivot, r]]
        for i in range(rows):
            if i != r and A[i, c]:
                A[i] ^= A[r]
        r += 1
        if r == rows:
            break
    return r


def gf2_rref(M: np.ndarray) -> tuple[np.ndarray, list[int]]:
    A = (M.copy() & 1).astype(np.uint8)
    rows, cols = A.shape
    pivots: list[int] = []
    r = 0
    for c in range(cols):
        pivot = -1
        for i in range(r, rows):
            if A[i, c]:
                pivot = i
                break
        if pivot == -1:
            continue
        if pivot != r:
            A[[r, pivot]] = A[[pivot, r]]
        for i in range(rows):
            if i != r and A[i, c]:
                A[i] ^= A[r]
        pivots.append(c)
        r += 1
        if r == rows:
            break
    return A, pivots


def gf2_nullspace(M: np.ndarray) -> np.ndarray:
    """Return basis rows for {x in F_2^n : M x = 0}."""
    if M.size == 0:
        n = M.shape[1]
        return np.eye(n, dtype=np.uint8)
    n = M.shape[1]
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
    n = M.shape[0]
    aug = np.hstack([(M & 1).astype(np.uint8), np.eye(n, dtype=np.uint8)])
    R, pivots = gf2_rref(aug)
    if len(pivots) < n or pivots[:n] != list(range(n)):
        raise ValueError("Matrix is not invertible over GF(2)")
    return R[:, n:].copy()


def gf2_solve(A: np.ndarray, b: np.ndarray) -> np.ndarray | None:
    """Solve A x = b over GF(2). Returns one solution x or None if inconsistent."""
    m, n = A.shape
    aug = np.hstack([(A & 1).astype(np.uint8), (b.reshape(-1, 1) & 1).astype(np.uint8)])
    R, pivots = gf2_rref(aug)
    if pivots and pivots[-1] == n:
        return None
    x = np.zeros(n, dtype=np.uint8)
    for row_i, pc in enumerate(pivots):
        x[pc] = R[row_i, n]
    return x


def random_gl_n(n: int, rng: random.Random) -> tuple[np.ndarray, np.ndarray]:
    """Sample a uniformly random dense invertible matrix L in GL(n, F_2) and its inverse."""
    while True:
        L = np.array([[rng.randint(0, 1) for _ in range(n)] for _ in range(n)], dtype=np.uint8)
        if gf2_rank(L) == n:
            return L, gf2_inv(L)


def gf2_complementary_subspace(W_basis: np.ndarray) -> np.ndarray:
    """Given k x n full-rank basis W_basis, return (n-k) x n basis U such that W + U = F_2^n."""
    k, n = W_basis.shape
    _, pivots = gf2_rref(W_basis)
    pivot_set = set(pivots)
    U_rows = []
    for c in range(n):
        if c not in pivot_set:
            v = np.zeros(n, dtype=np.uint8)
            v[c] = 1
            U_rows.append(v)
    return np.array(U_rows, dtype=np.uint8) if U_rows else np.zeros((0, n), dtype=np.uint8)


def gf2_same_subspace(B1: np.ndarray, B2: np.ndarray) -> bool:
    """Return True iff rowspace(B1) == rowspace(B2) over GF(2)."""
    if B1.shape[1] != B2.shape[1]:
        return False
    r1 = gf2_rank(B1)
    r2 = gf2_rank(B2)
    if r1 != r2:
        return False
    if r1 == 0:
        return True
    return gf2_rank(np.vstack([B1, B2])) == r1


# =============================================================================
# Section 1: Boolean Circuit DAG IR & Exact Spectral / Algebraic Analysis
# =============================================================================


@dataclass(frozen=True)
class BoolGate:
    """Gate in a Boolean circuit DAG.

    op:
      - 'INPUT': a = input index in [0, n), b = -1
      - 'CONST': a = 0 or 1, b = -1
      - 'NOT':   a = wire id, b = -1
      - 'XOR':   a = wire id, b = wire id
      - 'AND':   a = wire id, b = wire id
    """

    op: str
    a: int
    b: int = -1


class BoolCircuit:
    """Boolean circuit DAG on n input bits computing 1 output bit."""

    def __init__(self, n: int) -> None:
        self.n = n
        self.gates: list[BoolGate] = [BoolGate("INPUT", i) for i in range(n)]
        self.output: int = -1
        self._const0: int | None = None
        self._const1: int | None = None

    def input_wires(self) -> list[int]:
        return list(range(self.n))

    def const(self, val: int) -> int:
        val &= 1
        if val == 0:
            if self._const0 is None:
                self._const0 = len(self.gates)
                self.gates.append(BoolGate("CONST", 0))
            return self._const0
        if self._const1 is None:
            self._const1 = len(self.gates)
            self.gates.append(BoolGate("CONST", 1))
        return self._const1

    def add_not(self, a: int) -> int:
        wid = len(self.gates)
        self.gates.append(BoolGate("NOT", a))
        return wid

    def add_xor(self, a: int, b: int) -> int:
        wid = len(self.gates)
        self.gates.append(BoolGate("XOR", a, b))
        return wid

    def add_and(self, a: int, b: int) -> int:
        wid = len(self.gates)
        self.gates.append(BoolGate("AND", a, b))
        return wid

    def add_xor_many(self, wires: Sequence[int], const_bit: int = 0) -> int:
        items = list(wires)
        if not items:
            return self.const(const_bit)
        acc = items[0]
        for w in items[1:]:
            acc = self.add_xor(acc, w)
        if const_bit & 1:
            acc = self.add_not(acc)
        return acc

    def add_linear_layer(
        self,
        wires: Sequence[int],
        mat: np.ndarray,
        bias: np.ndarray | None = None,
    ) -> list[int]:
        out: list[int] = []
        rows, cols = mat.shape
        assert cols == len(wires)
        for r in range(rows):
            selected = [wires[c] for c in range(cols) if int(mat[r, c]) & 1]
            cb = int(bias[r]) & 1 if bias is not None else 0
            out.append(self.add_xor_many(selected, cb))
        return out

    def num_and_gates(self) -> int:
        return sum(1 for g in self.gates if g.op == "AND")

    def num_gates(self) -> int:
        return len(self.gates) - self.n

    def eval_batch(self, X: np.ndarray) -> np.ndarray:
        """Vectorized evaluation on X of shape (B, n) with values in {0, 1}."""
        B = X.shape[0]
        vals: list[np.ndarray] = [np.empty(0, dtype=np.uint8)] * len(self.gates)
        for i in range(self.n):
            vals[i] = (X[:, i] & 1).astype(np.uint8)
        for idx in range(self.n, len(self.gates)):
            g = self.gates[idx]
            if g.op == "CONST":
                vals[idx] = np.full(B, g.a, dtype=np.uint8)
            elif g.op == "NOT":
                vals[idx] = vals[g.a] ^ 1
            elif g.op == "XOR":
                vals[idx] = vals[g.a] ^ vals[g.b]
            elif g.op == "AND":
                vals[idx] = vals[g.a] & vals[g.b]
            else:
                raise ValueError(f"Unknown op {g.op}")
        return vals[self.output]

    def eval_point(self, x_bits: Sequence[int] | np.ndarray) -> int:
        arr = np.asarray(x_bits, dtype=np.uint8).reshape(1, self.n)
        return int(self.eval_batch(arr)[0])

    def truth_table(self) -> np.ndarray:
        """Return exact truth table F(x) in {0, 1} of length 2^n (index x has MSB = bit 0)."""
        N = 1 << self.n
        idx = np.arange(N, dtype=np.uint32)
        X = np.empty((N, self.n), dtype=np.uint8)
        for i in range(self.n):
            X[:, i] = (idx >> (self.n - 1 - i)) & 1
        return self.eval_batch(X)

    def to_z3(self, inp_vars: Sequence[z3.BoolRef], prefix: str = "w") -> tuple[z3.BoolRef, list[z3.BoolRef]]:
        """Encode circuit via Tseitin auxiliary Bool variables into Z3 constraints."""
        wires: list[z3.BoolRef] = list(inp_vars)
        constraints: list[z3.BoolRef] = []
        for idx in range(self.n, len(self.gates)):
            g = self.gates[idx]
            if g.op == "CONST":
                wires.append(z3.BoolVal(bool(g.a)))
            elif g.op == "NOT":
                w = z3.Bool(f"{prefix}_{idx}")
                constraints.append(w == z3.Not(wires[g.a]))
                wires.append(w)
            elif g.op == "XOR":
                w = z3.Bool(f"{prefix}_{idx}")
                constraints.append(w == z3.Xor(wires[g.a], wires[g.b]))
                wires.append(w)
            elif g.op == "AND":
                w = z3.Bool(f"{prefix}_{idx}")
                constraints.append(w == z3.And(wires[g.a], wires[g.b]))
                wires.append(w)
            else:
                raise ValueError(f"Unknown op {g.op}")
        return wires[self.output], constraints


# --- Exact Spectral, ANF, and Gowers Utilities ---


def fwht(vec: np.ndarray) -> np.ndarray:
    """Unnormalized Fast Walsh-Hadamard Transform: out[y] = sum_x vec[x] (-1)^{x . y}."""
    a = np.array(vec, dtype=np.float64, copy=True)
    N = a.shape[0]
    h = 1
    while h < N:
        a = a.reshape(-1, 2 * h)
        left = a[:, :h].copy()
        right = a[:, h:].copy()
        a[:, :h] = left + right
        a[:, h:] = left - right
        a = a.reshape(N)
        h <<= 1
    return a


def walsh_spectrum(tt: np.ndarray) -> np.ndarray:
    """Normalized Walsh spectrum f_hat(y) = 2^{-n} sum_x (-1)^{F(x) + x.y}."""
    f = 1.0 - 2.0 * tt.astype(np.float64)
    return fwht(f) / float(len(tt))


def exact_forrelation(f_tt: np.ndarray, g_tt: np.ndarray) -> float:
    """Exact Forrelation Phi_{f,g} = 2^{-3n/2} sum_{x,y} f(x) (-1)^{x.y} g(y)."""
    N = len(f_tt)
    f = 1.0 - 2.0 * f_tt.astype(np.float64)
    g = 1.0 - 2.0 * g_tt.astype(np.float64)
    W_f = fwht(f)  # sum_x f(x) (-1)^{x.y}
    return float(np.dot(W_f, g) / (N * math.sqrt(N)))


def dyadic_forrelation(f_tt: np.ndarray, g_tt: np.ndarray) -> Dyadic:
    """Exact Forrelation via DyadicMat matrix multiplication <0^n|H^n U_g H^n U_f H^n|0^n>."""
    N = len(f_tt)
    n = N.bit_length() - 1
    H1 = DyadicMat.hadamard()
    Hn = H1
    for _ in range(n - 1):
        Hn = Hn.kron(H1)
    Uf = DyadicMat(np.diag([1 - 2 * int(v) for v in f_tt]).astype(object))
    Ug = DyadicMat(np.diag([1 - 2 * int(v) for v in g_tt]).astype(object))
    M = Hn @ Ug @ Hn @ Uf @ Hn
    return M.entry(0, 0)


def fast_anf(tt: np.ndarray) -> np.ndarray:
    """Fast Mobius transform over GF(2): returns ANF coefficients indexed by monomial bitmask."""
    a = (tt.copy() & 1).astype(np.uint8)
    N = len(a)
    h = 1
    while h < N:
        a = a.reshape(-1, 2 * h)
        a[:, h:] ^= a[:, :h]
        a = a.reshape(N)
        h <<= 1
    return a


def algebraic_degree(tt: np.ndarray) -> int:
    """Exact algebraic degree of F: {0,1}^n -> F_2 via ANF."""
    anf = fast_anf(tt)
    nz = np.nonzero(anf)[0]
    if len(nz) == 0:
        return 0
    return max(int(idx).bit_count() for idx in nz)


def nonlinearity(tt: np.ndarray) -> int:
    """Exact Hamming distance to the nearest affine Boolean function."""
    N = len(tt)
    f = 1.0 - 2.0 * tt.astype(np.float64)
    max_w = float(np.max(np.abs(fwht(f))))
    return int(round((N - max_w) / 2.0))


def gowers_u2(tt: np.ndarray) -> float:
    """Exact Gowers U^2 norm: ||f||_{U^2} = (sum_y f_hat(y)^4)^{1/4}."""
    spec = walsh_spectrum(tt)
    return float(np.sum(spec**4) ** 0.25)


def gowers_u3(tt: np.ndarray, exact_threshold_n: int = 12, num_samples: int = 2048, seed: int = 0) -> float:
    """Gowers U^3 norm: ||f||_{U^3} = (E_a [ ||f * (f o shift_a)||_{U^2}^4 ])^{1/8}.

    Exact for n <= exact_threshold_n; unbiased Monte Carlo over shifts a for larger n.
    """
    N = len(tt)
    n = N.bit_length() - 1
    f = 1.0 - 2.0 * tt.astype(np.float64)
    idx = np.arange(N, dtype=np.int64)
    if n <= exact_threshold_n:
        total = 0.0
        for a in range(N):
            prod = f * f[idx ^ a]
            spec = fwht(prod) / float(N)
            total += float(np.sum(spec**4))
        return float((total / float(N)) ** 0.125)
    rng = random.Random(seed)
    u2_zero = 1.0
    total_nz = 0.0
    for _ in range(num_samples):
        a = rng.randrange(1, N)
        prod = f * f[idx ^ a]
        spec = fwht(prod) / float(N)
        total_nz += float(np.sum(spec**4))
    est = (u2_zero + (N - 1) * (total_nz / num_samples)) / float(N)
    return float(max(est, 0.0) ** 0.125)


def count_exact_second_deriv_zeros(tt: np.ndarray, max_n_exact: int = 10, sample_pairs: int = 4096, seed: int = 0) -> tuple[int, int]:
    """Count pairs (u, v) with u != 0, v != 0, u != v such that D_u D_v F == 0 identically!

    Exact exhaustive check for n <= 8 (or sample_pairs random pairs for larger n).
    Returns (num_zero_pairs, total_pairs_checked).
    """
    N = len(tt)
    n = N.bit_length() - 1
    idx = np.arange(N, dtype=np.int64)
    if n <= 8:
        zeros = 0
        total = 0
        for u in range(1, N):
            du = tt ^ tt[idx ^ u]
            for v in range(u + 1, N):
                total += 1
                if not np.any(du ^ du[idx ^ v]):
                    zeros += 1
        return zeros, total
    rng = random.Random(seed)
    zeros = 0
    for _ in range(sample_pairs):
        u = rng.randrange(1, N)
        v = rng.randrange(1, N)
        while v == u:
            v = rng.randrange(1, N)
        d = tt ^ tt[idx ^ u] ^ tt[idx ^ v] ^ tt[idx ^ u ^ v]
        if not np.any(d):
            zeros += 1
    return zeros, sample_pairs


# =============================================================================
# Section 2: Game 1 Constructors (MM, Dillon PS_ap, Carlet Indirect Sum) & Obfuscators
# =============================================================================

# Primitive irreducible polynomials over GF(2) for m = 2..8
GF2M_POLY: dict[int, int] = {
    2: 0b111,        # x^2 + x + 1
    3: 0b1011,       # x^3 + x + 1
    4: 0b10011,      # x^4 + x + 1
    5: 0b100101,     # x^5 + x^2 + 1
    6: 0b1000011,    # x^6 + x + 1
    7: 0b10000011,   # x^7 + x + 1
    8: 0b100011101,  # x^8 + x^4 + x^3 + x^2 + 1
}


def gf2m_mul_int(a: int, b: int, m: int) -> int:
    poly = GF2M_POLY[m]
    res = 0
    for i in range(m):
        if (b >> i) & 1:
            res ^= a << i
    for bit in range(2 * m - 2, m - 1, -1):
        if (res >> bit) & 1:
            res ^= poly << (bit - m)
    return res


def gf2m_trace_matrix(m: int) -> np.ndarray:
    """Symmetric invertible m x m matrix T over GF(2) with T[i, j] = Tr(alpha^{i+j})."""
    traces: dict[int, int] = {}
    for k in range(2 * m):
        elem = 1
        for _ in range(k):
            elem = gf2m_mul_int(elem, 2, m)
        tr = 0
        cur = elem
        for _ in range(m):
            tr ^= cur
            cur = gf2m_mul_int(cur, cur, m)
        assert tr in (0, 1), f"Trace not in F_2: {tr}"
        traces[k] = tr
    T = np.zeros((m, m), dtype=np.uint8)
    for i in range(m):
        for j in range(m):
            T[i, j] = traces[i + j]
    assert gf2_rank(T) == m
    return T


def _add_gf2m_mul_circuit(circ: BoolCircuit, a_wires: Sequence[int], b_wires: Sequence[int], m: int) -> list[int]:
    """Polynomial-size circuit multiplying a, b in F_{2^m} (LSB = wire 0)."""
    poly = GF2M_POLY[m]
    prods: list[list[int]] = [[] for _ in range(2 * m - 1)]
    for i in range(m):
        for j in range(m):
            prods[i + j].append(circ.add_and(a_wires[i], b_wires[j]))
    for deg in range(2 * m - 2, m - 1, -1):
        if not prods[deg]:
            continue
        p_wire = circ.add_xor_many(prods[deg])
        shift = deg - m
        for k in range(m):
            if (poly >> k) & 1:
                prods[k + shift].append(p_wire)
    return [circ.add_xor_many(prods[k]) for k in range(m)]


def _add_gf2m_square_circuit(circ: BoolCircuit, a_wires: Sequence[int], m: int) -> list[int]:
    """Pure linear (XOR-only) squaring circuit in F_{2^m}: a -> a^2."""
    M = np.zeros((m, m), dtype=np.uint8)
    for col in range(m):
        sq = gf2m_mul_int(1 << col, 1 << col, m)
        for row in range(m):
            M[row, col] = (sq >> row) & 1
    return circ.add_linear_layer(a_wires, M)


def _add_gf2m_inv_circuit(circ: BoolCircuit, y_wires: Sequence[int], m: int) -> list[int]:
    """Compute y^{2^m - 2} in F_{2^m} (equals y^{-1} for y != 0, and 0 for y = 0)."""
    cur = _add_gf2m_square_circuit(circ, y_wires, m)  # y^2
    acc = cur
    for _ in range(2, m):
        cur = _add_gf2m_square_circuit(circ, cur, m)  # y^{2^k}
        acc = _add_gf2m_mul_circuit(circ, acc, cur, m)
    return acc


@dataclass
class FeistelSpec:
    """Reversible generalized Feistel permutation specification on m bits."""

    m: int
    rounds: list[tuple[int, list[tuple[int, int]], list[int], int]]


def generate_feistel_spec(m: int, num_rounds: int, rng: random.Random) -> FeistelSpec:
    """Generate a reversible Feistel permutation on m bits with quadratic round functions."""
    rounds = []
    for r in range(num_rounds):
        tgt = r % m
        others = [i for i in range(m) if i != tgt]
        pairs: list[tuple[int, int]] = []
        if len(others) >= 2:
            all_pairs = [(others[i], others[j]) for i in range(len(others)) for j in range(i + 1, len(others))]
            rng.shuffle(all_pairs)
            k_pairs = max(1, min(len(all_pairs), max(2, m // 2)))
            pairs = all_pairs[:k_pairs]
        lin = [i for i in others if rng.random() < 0.5]
        cbit = rng.randint(0, 1)
        rounds.append((tgt, pairs, lin, cbit))
    return FeistelSpec(m=m, rounds=rounds)


def apply_feistel_circuit(
    circ: BoolCircuit,
    wires: Sequence[int],
    spec: FeistelSpec,
    inverse: bool = False,
) -> list[int]:
    """Emit forward or inverse Feistel permutation circuit on `wires`."""
    cur = list(wires)
    seq = reversed(spec.rounds) if inverse else spec.rounds
    for tgt, pairs, lin, cbit in seq:
        terms = [cur[tgt]]
        for i, j in pairs:
            terms.append(circ.add_and(cur[i], cur[j]))
        for k in lin:
            terms.append(cur[k])
        cur[tgt] = circ.add_xor_many(terms, cbit)
    return cur


def _add_poly_h_circuit(
    circ: BoolCircuit,
    wires: Sequence[int],
    terms: Sequence[tuple[int, ...]],
    const_bit: int,
) -> int:
    mon_wires: list[int] = []
    for mon in terms:
        if len(mon) == 0:
            continue
        acc = wires[mon[0]]
        for idx in mon[1:]:
            acc = circ.add_and(acc, wires[idx])
        mon_wires.append(acc)
    return circ.add_xor_many(mon_wires, const_bit)


def generate_nonlinear_h_terms(m: int, max_deg: int, rng: random.Random) -> tuple[list[tuple[int, ...]], int]:
    terms: list[tuple[int, ...]] = []
    eff_deg = min(m, max_deg)
    for d in range(2, eff_deg + 1):
        seen: set[tuple[int, ...]] = set()
        attempts = 0
        target_cnt = max(1, min(m, math.comb(m, d)))
        while len(seen) < target_cnt and attempts < 40:
            attempts += 1
            mon = tuple(sorted(rng.sample(range(m), d)))
            seen.add(mon)
        terms.extend(sorted(seen))
    return terms, rng.randint(0, 1)


@dataclass
class ForrelationInstance:
    """Pair of Boolean circuits (C_f, C_g) with ground-truth metadata."""

    n: int
    family: str
    is_yes: bool
    circ_f: BoolCircuit
    circ_g: BoolCircuit
    true_flat_subspace: np.ndarray | None = None
    obfuscation: str = "raw"


def build_maiorana_mcfarland_pair(
    n: int,
    feistel_rounds: int | None = None,
    h_deg: int = 3,
    is_yes: bool = True,
    seed: int = 0,
) -> ForrelationInstance:
    """Construct Maiorana-McFarland Forrelation circuit pair on n = 2m bits.

    F(x_1, x_2) = x_1 . pi(x_2) ^ h(x_2)
    G(y_1, y_2) = y_2 . pi^{-1}(y_1) ^ h(pi^{-1}(y_1))   (YES: exact Phi = 1.0)
    """
    assert n % 2 == 0 and n >= 4
    m = n // 2
    rng = random.Random(seed)
    n_rounds = feistel_rounds if feistel_rounds is not None else max(2 * m, 4)
    pi_spec = generate_feistel_spec(m, n_rounds, rng)
    h_terms, h_const = generate_nonlinear_h_terms(m, min(m, h_deg), rng)

    cf = BoolCircuit(n)
    x1 = cf.input_wires()[:m]
    x2 = cf.input_wires()[m:]
    pi_x2 = apply_feistel_circuit(cf, x2, pi_spec, inverse=False)
    dot_terms = [cf.add_and(x1[i], pi_x2[i]) for i in range(m)]
    h_val = _add_poly_h_circuit(cf, x2, h_terms, h_const)
    dot_terms.append(h_val)
    cf.output = cf.add_xor_many(dot_terms)

    cg = BoolCircuit(n)
    y1 = cg.input_wires()[:m]
    y2 = cg.input_wires()[m:]
    if is_yes:
        pi_inv_y1 = apply_feistel_circuit(cg, y1, pi_spec, inverse=True)
        g_h_val = _add_poly_h_circuit(cg, pi_inv_y1, h_terms, h_const)
    else:
        pi_bad = generate_feistel_spec(m, n_rounds, rng)
        h_bad_terms, h_bad_const = generate_nonlinear_h_terms(m, min(m, h_deg), rng)
        pi_inv_y1 = apply_feistel_circuit(cg, y1, pi_bad, inverse=True)
        g_h_val = _add_poly_h_circuit(cg, pi_inv_y1, h_bad_terms, h_bad_const)
    g_dot_terms = [cg.add_and(y2[i], pi_inv_y1[i]) for i in range(m)]
    g_dot_terms.append(g_h_val)
    cg.output = cg.add_xor_many(g_dot_terms)

    W = np.hstack([np.eye(m, dtype=np.uint8), np.zeros((m, m), dtype=np.uint8)])
    return ForrelationInstance(
        n=n,
        family=f"MM(r={n_rounds})",
        is_yes=is_yes,
        circ_f=cf,
        circ_g=cg,
        true_flat_subspace=W,
        obfuscation="raw",
    )


def _eval_feistel_zero(spec: FeistelSpec) -> list[int]:
    state = [0] * spec.m
    for tgt, pairs, lin, cbit in spec.rounds:
        acc = state[tgt] ^ cbit
        for i, j in pairs:
            acc ^= state[i] & state[j]
        for k in lin:
            acc ^= state[k]
        state[tgt] = acc
    return state


def build_dillon_ps_pair(
    n: int,
    g0_rounds: int | None = None,
    is_yes: bool = True,
    seed: int = 0,
) -> ForrelationInstance:
    """Construct Dillon Partial Spread (PS_ap) bent Forrelation pair on n = 2m bits.

    F(x, y) = g_0(x * y^{2^m - 2})   (equals 0 when y = 0 since g_0(0) = 0)
    G(a, b) = g_0((T^{-1} b) * (T^{-1} a)^{2^m - 2})
    where T[i, j] = Tr(alpha^{i+j}) over F_{2^m}, and g_0(u) = (pi(u) ^ pi(0))_0.
    Exact Phi_{f,g} = 1.0, maximal algebraic degree m, ZERO flat subspaces W!
    """
    assert n % 2 == 0 and 4 <= n <= 16
    m = n // 2
    rng = random.Random(seed)
    n_rounds = g0_rounds if g0_rounds is not None else max(2 * m, 4)
    g0_spec = generate_feistel_spec(m, n_rounds, rng)
    g0_zero_bit = _eval_feistel_zero(g0_spec)[0]

    T = gf2m_trace_matrix(m)
    T_inv = gf2_inv(T)

    cf = BoolCircuit(n)
    x = cf.input_wires()[:m]
    y = cf.input_wires()[m:]
    y_inv = _add_gf2m_inv_circuit(cf, y, m)
    ratio_f = _add_gf2m_mul_circuit(cf, x, y_inv, m)
    pi_ratio_f = apply_feistel_circuit(cf, ratio_f, g0_spec, inverse=False)
    cf.output = cf.add_not(pi_ratio_f[0]) if g0_zero_bit else pi_ratio_f[0]

    cg = BoolCircuit(n)
    a = cg.input_wires()[:m]
    b = cg.input_wires()[m:]
    ta = cg.add_linear_layer(a, T_inv)
    tb = cg.add_linear_layer(b, T_inv)
    ta_inv = _add_gf2m_inv_circuit(cg, ta, m)
    ratio_g = _add_gf2m_mul_circuit(cg, tb, ta_inv, m)
    if is_yes:
        pi_ratio_g = apply_feistel_circuit(cg, ratio_g, g0_spec, inverse=False)
        cg.output = cg.add_not(pi_ratio_g[0]) if g0_zero_bit else pi_ratio_g[0]
    else:
        bad_spec = generate_feistel_spec(m, n_rounds, rng)
        bad_zero_bit = _eval_feistel_zero(bad_spec)[0]
        pi_ratio_g = apply_feistel_circuit(cg, ratio_g, bad_spec, inverse=False)
        cg.output = cg.add_not(pi_ratio_g[0]) if bad_zero_bit else pi_ratio_g[0]

    return ForrelationInstance(
        n=n,
        family=f"DillonPS(r={n_rounds})",
        is_yes=is_yes,
        circ_f=cf,
        circ_g=cg,
        true_flat_subspace=None,
        obfuscation="raw",
    )


def _embed_subcircuit(dest: BoolCircuit, sub: BoolCircuit, input_map: Sequence[int]) -> int:
    assert len(input_map) == sub.n
    wmap: list[int] = list(input_map)
    for idx in range(sub.n, len(sub.gates)):
        g = sub.gates[idx]
        if g.op == "CONST":
            wmap.append(dest.const(g.a))
        elif g.op == "NOT":
            wmap.append(dest.add_not(wmap[g.a]))
        elif g.op == "XOR":
            wmap.append(dest.add_xor(wmap[g.a], wmap[g.b]))
        elif g.op == "AND":
            wmap.append(dest.add_and(wmap[g.a], wmap[g.b]))
        else:
            raise ValueError(f"Unknown op {g.op}")
    return wmap[sub.output]


def build_indirect_sum_pair(
    n: int,
    base_family: str = "dillon",
    is_yes: bool = True,
    seed: int = 0,
) -> ForrelationInstance:
    """Construct Carlet Indirect Sum Forrelation pair on n = n1 + n2 (both even >= 4).

    F(x, y) = F_1(x) ^ H_1(y) ^ (F_1(x) ^ F_2(x)) * (H_1(y) ^ H_2(y))
    G(a, b) = G_1(a) ^ K_1(b) ^ (G_1(a) ^ G_2(a)) * (K_1(b) ^ K_2(b))
    Destroys BOTH flat subspaces AND spread origins; exact Phi_{f,g} = 1.0!
    """
    assert n % 2 == 0 and n >= 8
    n1 = (n // 4) * 2
    n2 = n - n1
    assert n1 >= 4 and n2 >= 4 and n1 % 2 == 0 and n2 % 2 == 0
    rng = random.Random(seed)

    def make_block(nb: int, s: int) -> ForrelationInstance:
        if base_family == "dillon":
            inst = build_dillon_ps_pair(nb, is_yes=True, seed=s)
        else:
            inst = build_maiorana_mcfarland_pair(nb, is_yes=True, seed=s)
        return obfuscate_forrelation_pair(inst, mode="affine", seed=s + 999)

    b_f1 = make_block(n1, rng.randint(1, 10**6))
    b_f2 = make_block(n1, rng.randint(1, 10**6))
    b_h1 = make_block(n2, rng.randint(1, 10**6))
    b_h2 = make_block(n2, rng.randint(1, 10**6))

    cf = BoolCircuit(n)
    x_in = cf.input_wires()[:n1]
    y_in = cf.input_wires()[n1:]
    f1 = _embed_subcircuit(cf, b_f1.circ_f, x_in)
    f2 = _embed_subcircuit(cf, b_f2.circ_f, x_in)
    h1 = _embed_subcircuit(cf, b_h1.circ_f, y_in)
    h2 = _embed_subcircuit(cf, b_h2.circ_f, y_in)
    df = cf.add_xor(f1, f2)
    dh = cf.add_xor(h1, h2)
    cf.output = cf.add_xor_many([f1, h1, cf.add_and(df, dh)])

    cg = BoolCircuit(n)
    a_in = cg.input_wires()[:n1]
    b_in = cg.input_wires()[n1:]
    if is_yes:
        g1 = _embed_subcircuit(cg, b_f1.circ_g, a_in)
        g2 = _embed_subcircuit(cg, b_f2.circ_g, a_in)
        k1 = _embed_subcircuit(cg, b_h1.circ_g, b_in)
        k2 = _embed_subcircuit(cg, b_h2.circ_g, b_in)
    else:
        b_bad1 = make_block(n1, rng.randint(1, 10**6))
        b_bad2 = make_block(n2, rng.randint(1, 10**6))
        g1 = _embed_subcircuit(cg, b_bad1.circ_g, a_in)
        g2 = _embed_subcircuit(cg, b_f2.circ_g, a_in)
        k1 = _embed_subcircuit(cg, b_bad2.circ_g, b_in)
        k2 = _embed_subcircuit(cg, b_h2.circ_g, b_in)
    dg = cg.add_xor(g1, g2)
    dk = cg.add_xor(k1, k2)
    cg.output = cg.add_xor_many([g1, k1, cg.add_and(dg, dk)])

    return ForrelationInstance(
        n=n,
        family=f"IndirectSum({base_family})",
        is_yes=is_yes,
        circ_f=cf,
        circ_g=cg,
        true_flat_subspace=None,
        obfuscation="raw",
    )


def perturb_to_nonbent(inst: ForrelationInstance, seed: int = 0) -> ForrelationInstance:
    """Flip F on a nonlinear poly-size predicate of density ~1/8 so Phi drops from 1.0 to ~0.75 (non-bent)."""
    rng = random.Random(seed)
    n = inst.n
    cf = BoolCircuit(n)
    base_out = _embed_subcircuit(cf, inst.circ_f, cf.input_wires())
    preds: list[int] = []
    for _ in range(3):
        L, _ = random_gl_n(n, rng)
        lin_wires = cf.add_linear_layer(cf.input_wires(), L[:4])
        p = cf.add_xor(cf.add_and(lin_wires[0], lin_wires[1]), lin_wires[2])
        preds.append(cf.add_xor(p, lin_wires[3]))
    flip = cf.add_and(cf.add_and(preds[0], preds[1]), preds[2])
    cf.output = cf.add_xor(base_out, flip)
    return ForrelationInstance(
        n=n,
        family=f"{inst.family}+NonBentFlip",
        is_yes=inst.is_yes,
        circ_f=cf,
        circ_g=inst.circ_g,
        true_flat_subspace=None,
        obfuscation=inst.obfuscation,
    )


def apply_isw_boolean_masking(circ: BoolCircuit, seed: int = 0) -> BoolCircuit:
    """Apply 2-share ISW Boolean masking so EVERY gate depends nonlinearly on all n inputs."""
    rng = random.Random(seed)
    n = circ.n
    out = BoolCircuit(n)
    inp = out.input_wires()

    K = max(2 * n, 12)
    masks: list[int] = []
    for _ in range(K):
        L, _ = random_gl_n(n, rng)
        lin = out.add_linear_layer(inp, L)
        prods = [out.add_and(lin[i], lin[(i + 1) % n]) for i in range(0, n, 2)]
        bias = rng.randint(0, 1)
        masks.append(out.add_xor_many(prods + [lin[0]], bias))

    mask_cursor = 0

    def next_mask() -> int:
        nonlocal mask_cursor
        m1 = masks[mask_cursor % K]
        m2 = masks[(mask_cursor * 7 + 3) % K]
        mask_cursor += 1
        return out.add_xor(m1, m2)

    shares: list[tuple[int, int]] = []
    for i in range(n):
        r = next_mask()
        shares.append((r, out.add_xor(inp[i], r)))

    for idx in range(n, len(circ.gates)):
        g = circ.gates[idx]
        if g.op == "CONST":
            r = next_mask()
            s1 = out.add_not(r) if g.a else r
            shares.append((r, s1))
        elif g.op == "NOT":
            a0, a1 = shares[g.a]
            shares.append((a0, out.add_not(a1)))
        elif g.op == "XOR":
            a0, a1 = shares[g.a]
            b0, b1 = shares[g.b]
            shares.append((out.add_xor(a0, b0), out.add_xor(a1, b1)))
        elif g.op == "AND":
            a0, a1 = shares[g.a]
            b0, b1 = shares[g.b]
            r = next_mask()
            c0 = out.add_xor(out.add_and(a0, b0), r)
            t1 = out.add_xor(r, out.add_and(a0, b1))
            t2 = out.add_xor(t1, out.add_and(a1, b0))
            c1 = out.add_xor(out.add_and(a1, b1), t2)
            shares.append((c0, c1))
        else:
            raise ValueError(f"Unknown op {g.op}")

    y0, y1 = shares[circ.output]
    out.output = out.add_xor(y0, y1)
    return out


def obfuscate_forrelation_pair(
    inst: ForrelationInstance,
    mode: str = "affine",
    seed: int = 0,
) -> ForrelationInstance:
    """Obfuscate (C_f, C_g) while preserving exact Forrelation Phi_{f',g'} == Phi_{f,g}.

    mode:
      - 'affine': F'(z) = F(L z ^ c) ^ a.z ^ alpha
                  G'(w) = G((L^{-1})^T (w ^ a)) ^ (w ^ a)^T L^{-1} c ^ alpha
      - 'isw_masked': 'affine' followed by 2-share ISW Boolean masking on both C_f' and C_g'.
    """
    rng = random.Random(seed)
    n = inst.n
    L, L_inv = random_gl_n(n, rng)
    c = np.array([rng.randint(0, 1) for _ in range(n)], dtype=np.uint8)
    a = np.array([rng.randint(0, 1) for _ in range(n)], dtype=np.uint8)
    alpha = rng.randint(0, 1)

    cf = BoolCircuit(n)
    z_in = cf.input_wires()
    x_wires = cf.add_linear_layer(z_in, L, c)
    f_core = _embed_subcircuit(cf, inst.circ_f, x_wires)
    az_terms = [f_core] + [z_in[i] for i in range(n) if a[i]]
    cf.output = cf.add_xor_many(az_terms, alpha)

    cg = BoolCircuit(n)
    w_in = cg.input_wires()
    w_shift = [cg.add_not(w_in[i]) if a[i] else w_in[i] for i in range(n)]
    y_wires = cg.add_linear_layer(w_shift, L_inv.T)
    g_core = _embed_subcircuit(cg, inst.circ_g, y_wires)
    d_vec = gf2_matvec(L_inv, c)
    wd_terms = [g_core] + [w_shift[i] for i in range(n) if d_vec[i]]
    cg.output = cg.add_xor_many(wd_terms, alpha)

    new_W = None
    if inst.true_flat_subspace is not None:
        new_W = gf2_matmul(inst.true_flat_subspace, L_inv.T)

    if mode == "isw_masked":
        cf = apply_isw_boolean_masking(cf, seed=rng.randint(1, 10**6))
        cg = apply_isw_boolean_masking(cg, seed=rng.randint(1, 10**6))
    elif mode != "affine":
        raise ValueError(f"Unknown obfuscation mode: {mode}")

    return ForrelationInstance(
        n=n,
        family=inst.family,
        is_yes=inst.is_yes,
        circ_f=cf,
        circ_g=cg,
        true_flat_subspace=new_W,
        obfuscation=mode,
    )


# =============================================================================
# Section 3: Game 1 Blue-Team White-Box Dequantizer Arsenal
# =============================================================================


def attack_low_degree_fourier(f_tt: np.ndarray, g_tt: np.ndarray, max_deg: int = 2) -> float:
    """Truncated low-degree Fourier estimate: 2^{-n/2} sum_{|y| <= max_deg} f_hat(y) g(y)."""
    N = len(f_tt)
    spec_f = walsh_spectrum(f_tt)
    g = 1.0 - 2.0 * g_tt.astype(np.float64)
    total = 0.0
    for y in range(N):
        if y.bit_count() <= max_deg:
            total += spec_f[y] * g[y]
    return float(total / math.sqrt(N))


def attack_pauli_forrelation(f_tt: np.ndarray, g_tt: np.ndarray, max_weight: int = 3) -> tuple[float, float]:
    """Truncated Pauli-weight propagation of O = (1/n) sum_i Z_i through C = H^n U_g H^n U_f H^n.

    Exact Heisenberg identity:
      <0^n| C^dagger Z_i C |0^n> = sum_S (-1)^{S_i} hat(D_{e_i} g)(S) * hat(D_S f)({i})
    Restricting intermediate Pauli weight |S U {i}| <= max_weight simulates weight-truncated Pauli propagation.
    Returns (truncated_z_avg, retained_g_deriv_norm_sq).
    """
    N = len(f_tt)
    n = N.bit_length() - 1
    f = 1.0 - 2.0 * f_tt.astype(np.float64)
    g = 1.0 - 2.0 * g_tt.astype(np.float64)
    idx = np.arange(N, dtype=np.int64)

    # Precompute all S with weight <= max_weight
    low_S = [S for S in range(N) if S.bit_count() <= max_weight]
    # Precompute hat(D_S f)({i}) for all S in low_S (note: hat(D_S f)({i}) = E_x[(-1)^{x_i} f(x) f(x^S)])
    # Vectorized over i!
    bit_signs = np.empty((n, N), dtype=np.float64)
    for i in range(n):
        bit_signs[i] = 1.0 - 2.0 * ((idx >> (n - 1 - i)) & 1).astype(np.float64)

    df_hat: dict[int, np.ndarray] = {}
    for S in low_S:
        prod = f * f[idx ^ S]
        df_hat[S] = (bit_signs @ prod) / float(N)

    total_exp = 0.0
    total_norm = 0.0
    for i in range(n):
        ei = 1 << (n - 1 - i)
        dg_spec = fwht(g * g[idx ^ ei]) / float(N)
        exp_i = 0.0
        norm_i = 0.0
        for S in low_S:
            # Intermediate Pauli weight of X_i Z^S is |(S | ei)|
            if (S | ei).bit_count() > max_weight:
                continue
            c = float(dg_spec[S])
            norm_i += c * c
            sgn = -1.0 if (S & ei) else 1.0
            exp_i += sgn * c * float(df_hat[S][i])
        total_exp += exp_i
        total_norm += norm_i
    return float(total_exp / n), float(total_norm / n)


def attack_hessian_kernel(circ: BoolCircuit, num_points: int = 16, seed: int = 0) -> tuple[int, np.ndarray]:
    """Compute discrete Hessian M_z[i, j] = D_{e_i} D_{e_j} F(z) at random z and intersect kernels."""
    rng = random.Random(seed)
    n = circ.n
    rows: list[np.ndarray] = []
    pts = np.array([[rng.randint(0, 1) for _ in range(n)] for _ in range(num_points)], dtype=np.uint8)
    for t in range(num_points):
        z = pts[t]
        queries = [z]
        for i in range(n):
            zi = z.copy()
            zi[i] ^= 1
            queries.append(zi)
        pair_idx = []
        for i in range(n):
            for j in range(i + 1, n):
                zij = z.copy()
                zij[i] ^= 1
                zij[j] ^= 1
                pair_idx.append((i, j, len(queries)))
                queries.append(zij)
        vals = circ.eval_batch(np.array(queries, dtype=np.uint8))
        fz = int(vals[0])
        M = np.zeros((n, n), dtype=np.uint8)
        for i, j, qidx in pair_idx:
            d = fz ^ int(vals[1 + i]) ^ int(vals[1 + j]) ^ int(vals[qidx])
            M[i, j] = d
            M[j, i] = d
        rows.append(M)
    stacked = np.vstack(rows)
    ker = gf2_nullspace(stacked)
    return ker.shape[0], ker


def verify_flat_subspace(circ: BoolCircuit, W_basis: np.ndarray, num_tests: int = 64, seed: int = 0) -> bool:
    """Verify that D_u D_v F(z) == 0 for random u, v in span(W_basis) across random z."""
    k, n = W_basis.shape
    if k == 0:
        return False
    rng = random.Random(seed)
    zs = np.array([[rng.randint(0, 1) for _ in range(n)] for _ in range(num_tests)], dtype=np.uint8)
    us = np.zeros((num_tests, n), dtype=np.uint8)
    vs = np.zeros((num_tests, n), dtype=np.uint8)
    for t in range(num_tests):
        cu = np.array([rng.randint(0, 1) for _ in range(k)], dtype=np.uint8)
        cv = np.array([rng.randint(0, 1) for _ in range(k)], dtype=np.uint8)
        us[t] = gf2_matvec(W_basis.T, cu)
        vs[t] = gf2_matvec(W_basis.T, cv)
    q0 = circ.eval_batch(zs)
    q1 = circ.eval_batch(zs ^ us)
    q2 = circ.eval_batch(zs ^ vs)
    q3 = circ.eval_batch(zs ^ us ^ vs)
    return bool(np.all((q0 ^ q1 ^ q2 ^ q3) == 0))


def coset_collapse_forrelation(
    circ_f: BoolCircuit,
    circ_g: BoolCircuit,
    W_basis: np.ndarray,
    num_samples: int = 256,
    seed: int = 0,
) -> tuple[float, bool]:
    """Exact BPP reduction for Phi_{f,g} given an m-dimensional flat subspace W of F (n = 2m).

    Requires ONLY O(n * num_samples) forward evaluations of C_f and C_g (NEVER inverts pi!).
    Returns (estimated_phi, g_is_flat_on_W_perp).
    """
    m, n = W_basis.shape
    assert n == 2 * m
    W_perp = gf2_nullspace(W_basis)
    assert W_perp.shape == (m, n)
    if not verify_flat_subspace(circ_g, W_perp, num_tests=48, seed=seed + 1):
        return 0.0, False

    U_basis = gf2_complementary_subspace(W_basis)
    rng = random.Random(seed)
    coeffs = np.array([[rng.randint(0, 1) for _ in range(m)] for _ in range(num_samples)], dtype=np.uint8)
    U_pts = gf2_matmul(coeffs, U_basis)  # (S, n)

    f_queries = [U_pts]
    for j in range(m):
        f_queries.append(U_pts ^ W_basis[j])
    f_vals = circ_f.eval_batch(np.vstack(f_queries)).reshape(m + 1, num_samples)
    f_u = f_vals[0]
    ell = f_vals[1:] ^ f_u[None, :]  # (m, S)

    R_mat = np.zeros((n, m), dtype=np.uint8)
    for j in range(m):
        ej = np.zeros(m, dtype=np.uint8)
        ej[j] = 1
        sol = gf2_solve(W_basis, ej)
        assert sol is not None
        R_mat[:, j] = sol
    Y_lifts = gf2_matmul(ell.T, R_mat.T)  # (S, n)

    g_queries = [Y_lifts]
    for j in range(m):
        g_queries.append(Y_lifts ^ W_perp[j])
    g_vals = circ_g.eval_batch(np.vstack(g_queries)).reshape(m + 1, num_samples)
    g_y = g_vals[0]
    gamma = g_vals[1:] ^ g_y[None, :]  # (m, S)

    u_proj = gf2_matmul(W_perp, U_pts.T)  # (m, S)
    matches = np.all(gamma == u_proj, axis=0)

    dots = np.sum(Y_lifts & U_pts, axis=1) & 1
    phases = 1.0 - 2.0 * ((f_u ^ g_y ^ dots).astype(np.float64))
    est = float(np.mean(np.where(matches, phases, 0.0)))
    return est, True


@dataclass
class SubspaceAttackResult:
    method: str
    recovered: bool
    dim_found: int
    W_basis: np.ndarray | None
    phi_est: float | None
    g_compatible: bool | None
    elapsed_sec: float
    status: str


def attack_dag_linear_cone(
    circ_f: BoolCircuit,
    circ_g: BoolCircuit,
    num_samples: int = 256,
    seed: int = 0,
) -> SubspaceAttackResult:
    """Polynomial-time white-box DAG analyzer recovering W^perp from affine cones feeding deep AND gates."""
    t0 = time.perf_counter()
    n = circ_f.n
    m = n // 2
    G = len(circ_f.gates)

    affine_vec: list[np.ndarray | None] = [None] * G
    for i in range(n):
        v = np.zeros(n, dtype=np.uint8)
        v[i] = 1
        affine_vec[i] = v
    for idx in range(n, G):
        g = circ_f.gates[idx]
        if g.op == "CONST":
            affine_vec[idx] = np.zeros(n, dtype=np.uint8)
        elif g.op == "NOT":
            affine_vec[idx] = affine_vec[g.a]
        elif g.op == "XOR":
            va, vb = affine_vec[g.a], affine_vec[g.b]
            if va is not None and vb is not None:
                affine_vec[idx] = va ^ vb
        elif g.op == "AND":
            affine_vec[idx] = None

    and_height = [0] * G
    for idx in range(G - 1, -1, -1):
        g = circ_f.gates[idx]
        h = and_height[idx]
        if g.op == "NOT":
            and_height[g.a] = max(and_height[g.a], h)
        elif g.op == "XOR":
            and_height[g.a] = max(and_height[g.a], h)
            and_height[g.b] = max(and_height[g.b], h)
        elif g.op == "AND":
            and_height[g.a] = max(and_height[g.a], h + 1)
            and_height[g.b] = max(and_height[g.b], h + 1)

    candidates: list[np.ndarray] = []
    for min_h in (2, 1):
        vecs = []
        for idx in range(n, G):
            g = circ_f.gates[idx]
            if g.op == "AND" and (and_height[idx] + 1) >= min_h:
                if affine_vec[g.a] is not None and np.any(affine_vec[g.a]):
                    vecs.append(affine_vec[g.a])
                if affine_vec[g.b] is not None and np.any(affine_vec[g.b]):
                    vecs.append(affine_vec[g.b])
        if vecs:
            M = np.array(vecs, dtype=np.uint8)
            ker = gf2_nullspace(M)
            if ker.shape[0] == m:
                candidates.append(ker)

    for W_cand in candidates:
        if verify_flat_subspace(circ_f, W_cand, num_tests=48, seed=seed):
            phi_est, g_ok = coset_collapse_forrelation(circ_f, circ_g, W_cand, num_samples=num_samples, seed=seed)
            return SubspaceAttackResult(
                method="dag_linear_cone",
                recovered=True,
                dim_found=W_cand.shape[0],
                W_basis=W_cand,
                phi_est=phi_est,
                g_compatible=g_ok,
                elapsed_sec=time.perf_counter() - t0,
                status="RECOVERED",
            )

    deep_vecs = []
    for idx in range(n, G):
        g = circ_f.gates[idx]
        if g.op == "AND":
            if affine_vec[g.a] is not None and np.any(affine_vec[g.a]):
                deep_vecs.append(affine_vec[g.a])
            if affine_vec[g.b] is not None and np.any(affine_vec[g.b]):
                deep_vecs.append(affine_vec[g.b])
    rank_seen = gf2_rank(np.array(deep_vecs, dtype=np.uint8)) if deep_vecs else n
    return SubspaceAttackResult(
        method="dag_linear_cone",
        recovered=False,
        dim_found=max(0, n - rank_seen),
        W_basis=None,
        phi_est=None,
        g_compatible=None,
        elapsed_sec=time.perf_counter() - t0,
        status="BLINDED",
    )


def _z3_eval_circuit_at_shift(
    circ: BoolCircuit,
    z_bits: Sequence[int],
    shift_vars: Sequence[z3.BoolRef],
    prefix: str,
) -> tuple[z3.BoolRef, list[z3.BoolRef]]:
    inp = [z3.Not(shift_vars[i]) if z_bits[i] else shift_vars[i] for i in range(circ.n)]
    return circ.to_z3(inp, prefix=prefix)


def _z3_eval_circuit_at_two_shifts(
    circ: BoolCircuit,
    z_bits: Sequence[int],
    u_vars: Sequence[z3.BoolRef],
    v_vars: Sequence[z3.BoolRef],
    prefix: str,
) -> tuple[z3.BoolRef, list[z3.BoolRef]]:
    inp = []
    for i in range(circ.n):
        uv = z3.Xor(u_vars[i], v_vars[i])
        inp.append(z3.Not(uv) if z_bits[i] else uv)
    return circ.to_z3(inp, prefix=prefix)


def attack_z3_flat_subspace(
    circ_f: BoolCircuit,
    circ_g: BoolCircuit,
    timeout_ms: int = 8000,
    num_cegar_init: int | None = None,
    num_samples: int = 256,
    seed: int = 0,
) -> SubspaceAttackResult:
    """White-box Z3/SMT CEGAR solver searching for an m-dimensional flat subspace W of C_f."""
    t0 = time.perf_counter()
    deadline = t0 + timeout_ms / 1000.0
    rng = random.Random(seed)
    n = circ_f.n
    m = n // 2
    k_init = num_cegar_init if num_cegar_init is not None else min(max(n + 2, 10), 16)

    def remaining_ms() -> int:
        return max(1, int((deadline - time.perf_counter()) * 1000))

    # --- Stage 1: Find first two independent vectors (u, v) in W ---
    s1 = z3.Solver()
    u_vars = [z3.Bool(f"u_{i}") for i in range(n)]
    v_vars = [z3.Bool(f"v_{i}") for i in range(n)]
    s1.add(z3.Or(*u_vars))
    s1.add(z3.Or(*v_vars))
    s1.add(z3.Or(*[u_vars[i] != v_vars[i] for i in range(n)]))

    def add_point_s1(z_bits: list[int], tag: int) -> None:
        fz = circ_f.eval_point(z_bits)
        fu, cu = _z3_eval_circuit_at_shift(circ_f, z_bits, u_vars, f"s1u_{tag}")
        fv, cv = _z3_eval_circuit_at_shift(circ_f, z_bits, v_vars, f"s1v_{tag}")
        fuv, cuv = _z3_eval_circuit_at_two_shifts(circ_f, z_bits, u_vars, v_vars, f"s1uv_{tag}")
        s1.add(*cu, *cv, *cuv)
        rhs = z3.Xor(z3.Xor(fu, fv), fuv)
        s1.add(rhs == z3.BoolVal(bool(fz)))

    for t in range(k_init):
        add_point_s1([rng.randint(0, 1) for _ in range(n)], t)

    tag_counter = k_init
    found_pair: tuple[np.ndarray, np.ndarray] | None = None
    while time.perf_counter() < deadline:
        s1.set("timeout", remaining_ms())
        res = s1.check()
        if res == z3.unsat:
            return SubspaceAttackResult(
                method="z3_flat_subspace",
                recovered=False,
                dim_found=0,
                W_basis=None,
                phi_est=None,
                g_compatible=None,
                elapsed_sec=time.perf_counter() - t0,
                status="UNSAT_NO_FLAT_SUBSPACE",
            )
        if res != z3.sat:
            return SubspaceAttackResult(
                method="z3_flat_subspace",
                recovered=False,
                dim_found=0,
                W_basis=None,
                phi_est=None,
                g_compatible=None,
                elapsed_sec=time.perf_counter() - t0,
                status="TIMEOUT_STAGE1",
            )
        mod = s1.model()
        u_vec = np.array([1 if z3.is_true(mod.evaluate(u_vars[i], model_completion=True)) else 0 for i in range(n)], dtype=np.uint8)
        v_vec = np.array([1 if z3.is_true(mod.evaluate(v_vars[i], model_completion=True)) else 0 for i in range(n)], dtype=np.uint8)
        test_zs = np.array([[rng.randint(0, 1) for _ in range(n)] for _ in range(64)], dtype=np.uint8)
        d = (
            circ_f.eval_batch(test_zs)
            ^ circ_f.eval_batch(test_zs ^ u_vec)
            ^ circ_f.eval_batch(test_zs ^ v_vec)
            ^ circ_f.eval_batch(test_zs ^ u_vec ^ v_vec)
        )
        bad_idx = np.nonzero(d)[0]
        if len(bad_idx) == 0:
            found_pair = (u_vec, v_vec)
            break
        for bi in bad_idx[:2]:
            add_point_s1(test_zs[int(bi)].tolist(), tag_counter)
            tag_counter += 1

    if found_pair is None:
        return SubspaceAttackResult(
            method="z3_flat_subspace",
            recovered=False,
            dim_found=0,
            W_basis=None,
            phi_est=None,
            g_compatible=None,
            elapsed_sec=time.perf_counter() - t0,
            status="TIMEOUT_STAGE1",
        )

    best_basis = np.array([found_pair[0], found_pair[1]], dtype=np.uint8)
    retry_idx = 0
    while found_pair is not None and time.perf_counter() < deadline:
        basis_list: list[np.ndarray] = [found_pair[0], found_pair[1]]
        w1 = basis_list[0]
        w2 = basis_list[1]
        s2 = z3.Solver()
        w_vars = [z3.Bool(f"w_{retry_idx}_{i}") for i in range(n)]
        s2.add(z3.Or(*w_vars))

        def add_point_s2(z_bits: list[int], tag: int) -> None:
            z_arr = np.array(z_bits, dtype=np.uint8)
            lhs1 = circ_f.eval_point(z_arr) ^ circ_f.eval_point(z_arr ^ w1)
            fw, cw = _z3_eval_circuit_at_shift(circ_f, z_bits, w_vars, f"s2w_{retry_idx}_{tag}")
            fw1, cw1 = _z3_eval_circuit_at_shift(circ_f, (z_arr ^ w1).tolist(), w_vars, f"s2w1_{retry_idx}_{tag}")
            s2.add(*cw, *cw1)
            s2.add(z3.Xor(fw, fw1) == z3.BoolVal(bool(lhs1)))

            lhs2 = circ_f.eval_point(z_arr) ^ circ_f.eval_point(z_arr ^ w2)
            fw2, cw2 = _z3_eval_circuit_at_shift(circ_f, (z_arr ^ w2).tolist(), w_vars, f"s2w2_{retry_idx}_{tag}")
            s2.add(*cw2)
            s2.add(z3.Xor(fw, fw2) == z3.BoolVal(bool(lhs2)))

        k2 = min(max(n + 2, 10), 16)
        for t in range(k2):
            add_point_s2([rng.randint(0, 1) for _ in range(n)], t)
        tag2 = k2
        timed_out_s2 = False

        while len(basis_list) < m and time.perf_counter() < deadline:
            B_mat = np.array(basis_list, dtype=np.uint8)
            ortho = gf2_nullspace(B_mat)
            ortho_lits = []
            for row in ortho:
                bits = [w_vars[i] for i in range(n) if row[i]]
                if bits:
                    parity = bits[0]
                    for b in bits[1:]:
                        parity = z3.Xor(parity, b)
                    ortho_lits.append(parity)
            if not ortho_lits:
                break
            s2.push()
            s2.add(z3.Or(*ortho_lits))
            s2.set("timeout", remaining_ms())
            res = s2.check()
            if res == z3.unsat:
                s2.pop()
                break
            if res != z3.sat:
                s2.pop()
                timed_out_s2 = True
                break
            mod = s2.model()
            cand = np.array([1 if z3.is_true(mod.evaluate(w_vars[i], model_completion=True)) else 0 for i in range(n)], dtype=np.uint8)
            s2.pop()
            cand_mat = np.vstack([B_mat, cand.reshape(1, n)])
            if verify_flat_subspace(circ_f, cand_mat, num_tests=48, seed=seed + 100 * retry_idx + len(basis_list)):
                basis_list.append(cand)
            else:
                test_zs = np.array([[rng.randint(0, 1) for _ in range(n)] for _ in range(32)], dtype=np.uint8)
                d1 = (
                    circ_f.eval_batch(test_zs)
                    ^ circ_f.eval_batch(test_zs ^ w1)
                    ^ circ_f.eval_batch(test_zs ^ cand)
                    ^ circ_f.eval_batch(test_zs ^ w1 ^ cand)
                )
                bad = np.nonzero(d1)[0]
                if len(bad) > 0:
                    add_point_s2(test_zs[int(bad[0])].tolist(), tag2)
                    tag2 += 1
                else:
                    s2.add(z3.Or(*[w_vars[i] != z3.BoolVal(bool(cand[i])) for i in range(n)]))

        W_rec = np.array(basis_list, dtype=np.uint8)
        if W_rec.shape[0] > best_basis.shape[0]:
            best_basis = W_rec
        if W_rec.shape[0] == m and verify_flat_subspace(circ_f, W_rec, num_tests=64, seed=seed + 99):
            phi_est, g_ok = coset_collapse_forrelation(circ_f, circ_g, W_rec, num_samples=num_samples, seed=seed)
            return SubspaceAttackResult(
                method="z3_flat_subspace",
                recovered=True,
                dim_found=m,
                W_basis=W_rec,
                phi_est=phi_est,
                g_compatible=g_ok,
                elapsed_sec=time.perf_counter() - t0,
                status="RECOVERED",
            )
        if timed_out_s2 or time.perf_counter() >= deadline:
            return SubspaceAttackResult(
                method="z3_flat_subspace",
                recovered=False,
                dim_found=best_basis.shape[0],
                W_basis=best_basis,
                phi_est=None,
                g_compatible=None,
                elapsed_sec=time.perf_counter() - t0,
                status="TIMEOUT_STAGE2",
            )
        # Accidental small flat plane (dim < m): block this anchor pair in s1 and search for another!
        s1.add(
            z3.Or(
                *[u_vars[i] != z3.BoolVal(bool(w1[i])) for i in range(n)],
                *[v_vars[i] != z3.BoolVal(bool(w2[i])) for i in range(n)],
            )
        )
        # Also block swapped (w2, w1)
        s1.add(
            z3.Or(
                *[u_vars[i] != z3.BoolVal(bool(w2[i])) for i in range(n)],
                *[v_vars[i] != z3.BoolVal(bool(w1[i])) for i in range(n)],
            )
        )
        retry_idx += 1
        found_pair = None
        while time.perf_counter() < deadline:
            s1.set("timeout", remaining_ms())
            res = s1.check()
            if res == z3.unsat:
                return SubspaceAttackResult(
                    method="z3_flat_subspace",
                    recovered=False,
                    dim_found=best_basis.shape[0],
                    W_basis=best_basis,
                    phi_est=None,
                    g_compatible=None,
                    elapsed_sec=time.perf_counter() - t0,
                    status="UNSAT_NO_M_DIM_SUBSPACE",
                )
            if res != z3.sat:
                return SubspaceAttackResult(
                    method="z3_flat_subspace",
                    recovered=False,
                    dim_found=best_basis.shape[0],
                    W_basis=best_basis,
                    phi_est=None,
                    g_compatible=None,
                    elapsed_sec=time.perf_counter() - t0,
                    status="TIMEOUT_STAGE1_RETRY",
                )
            mod = s1.model()
            u_vec = np.array([1 if z3.is_true(mod.evaluate(u_vars[i], model_completion=True)) else 0 for i in range(n)], dtype=np.uint8)
            v_vec = np.array([1 if z3.is_true(mod.evaluate(v_vars[i], model_completion=True)) else 0 for i in range(n)], dtype=np.uint8)
            test_zs = np.array([[rng.randint(0, 1) for _ in range(n)] for _ in range(64)], dtype=np.uint8)
            d = (
                circ_f.eval_batch(test_zs)
                ^ circ_f.eval_batch(test_zs ^ u_vec)
                ^ circ_f.eval_batch(test_zs ^ v_vec)
                ^ circ_f.eval_batch(test_zs ^ u_vec ^ v_vec)
            )
            bad_idx = np.nonzero(d)[0]
            if len(bad_idx) == 0:
                found_pair = (u_vec, v_vec)
                break
            for bi in bad_idx[:2]:
                add_point_s1(test_zs[int(bi)].tolist(), tag_counter)
                tag_counter += 1

    return SubspaceAttackResult(
        method="z3_flat_subspace",
        recovered=False,
        dim_found=best_basis.shape[0],
        W_basis=best_basis,
        phi_est=None,
        g_compatible=None,
        elapsed_sec=time.perf_counter() - t0,
        status="TIMEOUT_STAGE2",
    )


# =============================================================================
# Section 4: Game 2 Quantum Circuit IR, Exact Simulators & Sound Rewrite Obfuscator
# =============================================================================


@dataclass(frozen=True)
class Gate:
    """Self-inverse real orthogonal gate in {H, X, Z, CNOT, CZ, CCX, CCZ}.

    Canonical conventions:
      - H(q), X(q), Z(q)
      - CNOT(ctrl, tgt)
      - CZ(a, b) with a < b
      - CCX(c1, c2, tgt) with c1 < c2
      - CCZ(a, b, c) with a < b < c
    """

    name: str
    qubits: tuple[int, ...]

    def __post_init__(self) -> None:
        qs = tuple(int(q) for q in self.qubits)
        if self.name in ("H", "X", "Z"):
            assert len(qs) == 1
        elif self.name == "CNOT":
            assert len(qs) == 2 and qs[0] != qs[1]
        elif self.name == "CZ":
            assert len(qs) == 2 and qs[0] != qs[1]
            qs = tuple(sorted(qs))
        elif self.name == "CCX":
            assert len(qs) == 3 and len(set(qs)) == 3
            c1, c2, t = qs
            qs = (min(c1, c2), max(c1, c2), t)
        elif self.name == "CCZ":
            assert len(qs) == 3 and len(set(qs)) == 3
            qs = tuple(sorted(qs))
        else:
            raise ValueError(f"Unsupported gate {self.name}")
        object.__setattr__(self, "qubits", qs)

    def basis_action(self) -> dict[int, str]:
        if self.name == "H":
            return {self.qubits[0]: "H"}
        if self.name == "X":
            return {self.qubits[0]: "X"}
        if self.name == "Z":
            return {self.qubits[0]: "Z"}
        if self.name == "CNOT":
            return {self.qubits[0]: "Z", self.qubits[1]: "X"}
        if self.name == "CZ":
            return {self.qubits[0]: "Z", self.qubits[1]: "Z"}
        if self.name == "CCX":
            return {self.qubits[0]: "Z", self.qubits[1]: "Z", self.qubits[2]: "X"}
        if self.name == "CCZ":
            return {self.qubits[0]: "Z", self.qubits[1]: "Z", self.qubits[2]: "Z"}
        raise ValueError(self.name)


def gates_commute(g1: Gate, g2: Gate) -> bool:
    """Exact sound commutation predicate for {H, X, Z, CNOT, CZ, CCX, CCZ}."""
    if g1 == g2:
        return True
    a1 = g1.basis_action()
    a2 = g2.basis_action()
    for q in a1:
        if q in a2:
            if a1[q] != a2[q] or a1[q] == "H":
                return False
    return True


def gate_dyadic_matrix(name: str) -> DyadicMat:
    if name == "H":
        return DyadicMat.hadamard()
    if name == "X":
        return DyadicMat.pauli_x()
    if name == "Z":
        return DyadicMat.pauli_z()
    if name == "CNOT":
        return DyadicMat.cnot()
    if name == "CZ":
        M = np.eye(4, dtype=int).astype(object)
        M[3, 3] = -1
        return DyadicMat(M)
    if name == "CCX":
        return DyadicMat.toffoli()
    if name == "CCZ":
        M = np.eye(8, dtype=int).astype(object)
        M[7, 7] = -1
        return DyadicMat(M)
    raise ValueError(name)


def circuit_to_dyadic_mat(gates: Sequence[Gate], n: int) -> DyadicMat:
    """Exact DyadicMat unitary U = G_{L-1} ... G_1 G_0 (gates[0] applied first)."""
    U = DyadicMat.eye(1 << n)
    for g in gates:
        G_mat = DyadicMat.embed_gate(gate_dyadic_matrix(g.name), n, g.qubits)
        U = G_mat @ U
    return U


def circuit_to_float_unitary(gates: Sequence[Gate], n: int) -> np.ndarray:
    """Fast exact float64 unitary matrix on n <= 6 qubits for local equivalence checking."""
    dim = 1 << n
    state = np.eye(dim, dtype=np.float64)
    return apply_circuit_to_states(gates, n, state)


def apply_circuit_to_states(gates: Sequence[Gate], n: int, state: np.ndarray) -> np.ndarray:
    """Vectorized statevector simulation. `state` has shape (2^n,) or (2^n, B)."""
    is_1d = state.ndim == 1
    psi = state.reshape(1 << n, 1).copy() if is_1d else state.copy()
    B = psi.shape[1]
    inv_sqrt2 = 1.0 / math.sqrt(2.0)

    for g in gates:
        if g.name == "H":
            q = g.qubits[0]
            t = psi.reshape(1 << q, 2, 1 << (n - 1 - q), B)
            a = t[:, 0, :, :].copy()
            b = t[:, 1, :, :].copy()
            t[:, 0, :, :] = (a + b) * inv_sqrt2
            t[:, 1, :, :] = (a - b) * inv_sqrt2
        elif g.name == "X":
            q = g.qubits[0]
            t = psi.reshape(1 << q, 2, 1 << (n - 1 - q), B)
            t[:, [0, 1], :, :] = t[:, [1, 0], :, :]
        elif g.name == "Z":
            q = g.qubits[0]
            t = psi.reshape(1 << q, 2, 1 << (n - 1 - q), B)
            t[:, 1, :, :] = -t[:, 1, :, :]
        elif g.name == "CNOT":
            c, tgt = g.qubits
            shape = (2,) * n + (B,)
            t = psi.reshape(shape)
            idx0 = [slice(None)] * (n + 1)
            idx1 = [slice(None)] * (n + 1)
            idx0[c] = 1
            idx1[c] = 1
            idx0[tgt] = 0
            idx1[tgt] = 1
            tmp = t[tuple(idx0)].copy()
            t[tuple(idx0)] = t[tuple(idx1)]
            t[tuple(idx1)] = tmp
        elif g.name == "CZ":
            a, b = g.qubits
            shape = (2,) * n + (B,)
            t = psi.reshape(shape)
            idx = [slice(None)] * (n + 1)
            idx[a] = 1
            idx[b] = 1
            t[tuple(idx)] = -t[tuple(idx)]
        elif g.name == "CCX":
            c1, c2, tgt = g.qubits
            shape = (2,) * n + (B,)
            t = psi.reshape(shape)
            idx0 = [slice(None)] * (n + 1)
            idx1 = [slice(None)] * (n + 1)
            idx0[c1] = 1
            idx0[c2] = 1
            idx1[c1] = 1
            idx1[c2] = 1
            idx0[tgt] = 0
            idx1[tgt] = 1
            tmp = t[tuple(idx0)].copy()
            t[tuple(idx0)] = t[tuple(idx1)]
            t[tuple(idx1)] = tmp
        elif g.name == "CCZ":
            a, b, c = g.qubits
            shape = (2,) * n + (B,)
            t = psi.reshape(shape)
            idx = [slice(None)] * (n + 1)
            idx[a] = 1
            idx[b] = 1
            idx[c] = 1
            t[tuple(idx)] = -t[tuple(idx)]
        else:
            raise ValueError(g.name)
    return psi[:, 0] if is_1d else psi


def exact_echo_overlap(gates: Sequence[Gate], n: int) -> float:
    """Compute exact <0^n | W | 0^n> via vectorized float64 statevector simulation."""
    psi0 = np.zeros(1 << n, dtype=np.float64)
    psi0[0] = 1.0
    out = apply_circuit_to_states(gates, n, psi0)
    return float(out[0])


def generate_chaotic_toffoli_h(n: int, depth: int, seed: int = 0) -> list[Gate]:
    """Generate a chaotic {CCX, H} circuit of `depth` layers on n qubits (n >= 4)."""
    assert n >= 4
    rng = random.Random(seed)
    gates: list[Gate] = []
    for q in range(n):
        if rng.random() < 0.6:
            gates.append(Gate("H", (q,)))
    for _layer in range(depth):
        avail = list(range(n))
        rng.shuffle(avail)
        while len(avail) >= 3 and rng.random() < 0.72:
            c1, c2, t = avail.pop(), avail.pop(), avail.pop()
            gates.append(Gate("CCX", (c1, c2, t)))
        for q in avail:
            if rng.random() < 0.55:
                gates.append(Gate("H", (q,)))
    return gates


def build_loschmidt_echo(
    n: int,
    depth: int,
    is_yes: bool = True,
    seed: int = 0,
) -> tuple[list[Gate], list[Gate], list[Gate], float]:
    """Build chaotic U, V_part (U^T or Z_q + U^T), and combined W = U + V_part.

    Returns (U, V_part, full_W, exact_overlap).
    """
    U = generate_chaotic_toffoli_h(n, depth, seed=seed)
    U_T = list(reversed(U))
    if is_yes:
        W = U + U_T
        return U, U_T, W, 1.0
    psi0 = np.zeros(1 << n, dtype=np.float64)
    psi0[0] = 1.0
    psi = apply_circuit_to_states(U, n, psi0)
    probs = psi * psi
    best_q = 0
    best_val = 2.0
    idx = np.arange(1 << n)
    for q in range(n):
        bit = (idx >> (n - 1 - q)) & 1
        exp_z = float(np.sum(probs * (1.0 - 2.0 * bit)))
        if abs(exp_z) < abs(best_val):
            best_val = exp_z
            best_q = q
    V_part = [Gate("Z", (best_q,))] + U_T
    W = U + V_part
    return U, V_part, W, best_val


# --- Sound Rewrite Rules & Reversible Resynthesis (MMD + Barenco C^3X) ---


def _eval_reversible_perm(gates: Sequence[Gate], qubits: Sequence[int]) -> list[int]:
    k = len(qubits)
    qmap = {q: i for i, q in enumerate(qubits)}
    perm = list(range(1 << k))
    for x in range(1 << k):
        val = x
        for g in gates:
            if g.name == "X":
                t = k - 1 - qmap[g.qubits[0]]
                val ^= 1 << t
            elif g.name == "CNOT":
                c = k - 1 - qmap[g.qubits[0]]
                t = k - 1 - qmap[g.qubits[1]]
                if (val >> c) & 1:
                    val ^= 1 << t
            elif g.name == "CCX":
                c1 = k - 1 - qmap[g.qubits[0]]
                c2 = k - 1 - qmap[g.qubits[1]]
                t = k - 1 - qmap[g.qubits[2]]
                if ((val >> c1) & 1) and ((val >> c2) & 1):
                    val ^= 1 << t
            else:
                raise ValueError(f"Non-reversible gate {g.name}")
        perm[x] = val
    return perm


def _emit_mcx(ctrls: Sequence[int], tgt: int, dirty_pool: Sequence[int]) -> list[Gate]:
    """Decompose M-controlled X (M <= 3) into exact {X, CNOT, CCX} using dirty borrowed qubits."""
    m = len(ctrls)
    if m == 0:
        return [Gate("X", (tgt,))]
    if m == 1:
        return [Gate("CNOT", (ctrls[0], tgt))]
    if m == 2:
        return [Gate("CCX", (ctrls[0], ctrls[1], tgt))]
    if m == 3:
        assert len(dirty_pool) >= 1
        a, b, c = ctrls
        d = dirty_pool[0]
        return [
            Gate("CCX", (a, b, d)),
            Gate("CCX", (c, d, tgt)),
            Gate("CCX", (a, b, d)),
            Gate("CCX", (c, d, tgt)),
        ]
    raise ValueError(f"Unsupported control count {m}")


def mmd_synthesize_reversible(
    perm: Sequence[int],
    qubits: Sequence[int],
    dirty_pool: Sequence[int],
    invert: bool = False,
) -> list[Gate]:
    """Miller-Maslov-Dueck transformation-based reversible synthesis on k <= 4 qubits."""
    k = len(qubits)
    assert 1 <= k <= 4
    N = 1 << k
    f = list(perm)
    out_gates: list[Gate] = []

    def apply_out_mcx(ctrl_pos: list[int], tgt_pos: int) -> None:
        ctrl_mask = 0
        for p in ctrl_pos:
            ctrl_mask |= 1 << (k - 1 - p)
        tgt_bit = 1 << (k - 1 - tgt_pos)
        for i in range(N):
            if (f[i] & ctrl_mask) == ctrl_mask:
                f[i] ^= tgt_bit
        ctrl_qs = [qubits[p] for p in ctrl_pos]
        out_gates.extend(_emit_mcx(ctrl_qs, qubits[tgt_pos], dirty_pool))

    if f[0] != 0:
        for p in range(k):
            if (f[0] >> (k - 1 - p)) & 1:
                apply_out_mcx([], p)

    for x in range(1, N):
        if f[x] == x:
            continue
        for p in range(k):
            bit = 1 << (k - 1 - p)
            if (x & bit) and not (f[x] & bit):
                ctrls = [q for q in range(k) if (f[x] >> (k - 1 - q)) & 1]
                apply_out_mcx(ctrls, p)
        for p in range(k):
            bit = 1 << (k - 1 - p)
            if not (x & bit) and (f[x] & bit):
                ctrls = [q for q in range(k) if (x >> (k - 1 - q)) & 1]
                apply_out_mcx(ctrls, p)

    assert f == list(range(N)), "MMD synthesis failed invariant!"
    return out_gates if invert else list(reversed(out_gates))


def rewrite_dirty_toffoli_split(g: Gate, dirty_q: int) -> list[Gate]:
    """Exact sound identity: CCX(a, c, t) == CNOT(a, b) CCX(b, c, t) CNOT(a, b) CCX(b, c, t)."""
    assert g.name == "CCX" and dirty_q not in g.qubits
    a, c, t = g.qubits
    b = dirty_q
    return [
        Gate("CNOT", (a, b)),
        Gate("CCX", (b, c, t)),
        Gate("CNOT", (a, b)),
        Gate("CCX", (b, c, t)),
    ]


def rewrite_hadamard_rotate_toffoli(g: Gate, new_target_idx: int) -> list[Gate]:
    """Exact sound identity: CCX(a, b, t) == H(t) H(a) CCX(b, t, a) H(a) H(t)."""
    assert g.name == "CCX" and new_target_idx in (0, 1)
    c1, c2, t = g.qubits
    new_t = c1 if new_target_idx == 0 else c2
    other_c = c2 if new_target_idx == 0 else c1
    return [
        Gate("H", (t,)),
        Gate("H", (new_t,)),
        Gate("CCX", (other_c, t, new_t)),
        Gate("H", (new_t,)),
        Gate("H", (t,)),
    ]


def rewrite_fredkin_swap_toffoli(g: Gate) -> list[Gate]:
    """Exact sound identity: CCX(a, b, t) == CNOT(t, b) CNOT(b, t) CCX(a, t, b) CNOT(b, t) CNOT(t, b)."""
    assert g.name == "CCX"
    a, b, t = g.qubits
    return [
        Gate("CNOT", (t, b)),
        Gate("CNOT", (b, t)),
        Gate("CCX", (a, t, b)),
        Gate("CNOT", (b, t)),
        Gate("CNOT", (t, b)),
    ]


def rewrite_cnot_triangle(g: Gate, aux_q: int) -> list[Gate]:
    """Exact sound identity: CNOT(i, k) == CNOT(i, j) CNOT(j, k) CNOT(i, j) CNOT(j, k)."""
    assert g.name == "CNOT" and aux_q not in g.qubits
    i, k = g.qubits
    j = aux_q
    return [
        Gate("CNOT", (i, j)),
        Gate("CNOT", (j, k)),
        Gate("CNOT", (i, j)),
        Gate("CNOT", (j, k)),
    ]


def _commute_scatter(gates: list[Gate], rng: random.Random, swaps: int) -> list[Gate]:
    out = list(gates)
    L = len(out)
    if L < 2:
        return out
    for _ in range(swaps):
        i = rng.randrange(L - 1)
        if gates_commute(out[i], out[i + 1]):
            out[i], out[i + 1] = out[i + 1], out[i]
    return out


def obfuscate_loschmidt_echo(
    U: Sequence[Gate],
    V_part: Sequence[Gate],
    n: int,
    level: int = 2,
    seam_rounds: int = 2,
    interleave_h_in_bridge: bool = True,
    seed: int = 0,
) -> list[Gate]:
    """Sound multi-level obfuscator for Loschmidt echo W = U + V_part.

    Levels:
      0: Raw U + V_part (trivial greedy cancellation at seam).
      1: Local Clifford/Hadamard conjugations (Z <-> HXH, H-rotated Toffolis, CNOT reversals)
         + commutation dispersion across the seam and V_part.
      2: Adds dirty-wire Toffoli commutator splits, Fredkin target-swaps, and CNOT triangle splits
         on seam gates & V_part + commutation dispersion.
      3: Non-local obfuscation horizon: injects `seam_rounds` nested Hadamard-bracketed
         resynthesized 4-qubit+dirty-wire reversible bridge identities (A_fwd followed by
         independently MMD-resynthesized A_inv on a permuted wire order using Barenco C^3X).
         When `interleave_h_in_bridge=True`, also interleaves H-rotations inside the bridge so
         classical sub-block random probing cannot isolate A_fwd + A_inv as a classical run.
    """
    rng = random.Random(seed)
    left = list(U)
    right = list(V_part)
    if level == 0:
        return left + right

    def obfuscate_segment(seg: list[Gate], prob_rot: float, prob_split: float) -> list[Gate]:
        out: list[Gate] = []
        for g in seg:
            if g.name == "Z" and rng.random() < prob_rot:
                q = g.qubits[0]
                out.extend([Gate("H", (q,)), Gate("X", (q,)), Gate("H", (q,))])
            elif g.name == "X" and rng.random() < prob_rot:
                q = g.qubits[0]
                out.extend([Gate("H", (q,)), Gate("Z", (q,)), Gate("H", (q,))])
            elif g.name == "CNOT" and level >= 2 and rng.random() < prob_split:
                aux = rng.choice([q for q in range(n) if q not in g.qubits])
                out.extend(rewrite_cnot_triangle(g, aux))
            elif g.name == "CNOT" and rng.random() < prob_rot:
                c, t = g.qubits
                out.extend([Gate("H", (c,)), Gate("H", (t,)), Gate("CNOT", (t, c)), Gate("H", (c,)), Gate("H", (t,))])
            elif g.name == "CCX":
                r = rng.random()
                if level >= 2 and r < prob_split:
                    if rng.random() < 0.7:
                        aux = rng.choice([q for q in range(n) if q not in g.qubits])
                        out.extend(rewrite_dirty_toffoli_split(g, aux))
                    else:
                        out.extend(rewrite_fredkin_swap_toffoli(g))
                elif r < prob_split + prob_rot:
                    out.extend(rewrite_hadamard_rotate_toffoli(g, rng.randint(0, 1)))
                else:
                    out.append(g)
            else:
                out.append(g)
        return out

    seam_w = min(len(left), max(8, len(left) // 3))
    if level == 1:
        left_obf = left[:-seam_w] + obfuscate_segment(left[-seam_w:], prob_rot=0.45, prob_split=0.0)
        right_obf = obfuscate_segment(right, prob_rot=0.55, prob_split=0.0)
    elif level == 2:
        left_obf = left[:-seam_w] + obfuscate_segment(left[-seam_w:], prob_rot=0.25, prob_split=0.45)
        right_obf = obfuscate_segment(right, prob_rot=0.25, prob_split=0.45)
    else:
        left_obf = left[:-seam_w] + obfuscate_segment(left[-seam_w:], prob_rot=0.25, prob_split=0.35)
        right_obf = obfuscate_segment(right, prob_rot=0.25, prob_split=0.35)

    if level >= 3:
        assert n >= 5, "Level 3 dirty-wire 4+1 resynthesis requires n >= 5 qubits"
        for _ in range(seam_rounds):
            all_qs = list(range(n))
            rng.shuffle(all_qs)
            patch_qs = all_qs[:4]
            dirty_qs = all_qs[4:]
            # Bracket the bridge with Hadamards on all patch+dirty qubits so it forms a clean seam barrier
            h_layer = [Gate("H", (q,)) for q in patch_qs[:3] + [dirty_qs[0]]]

            A_fwd: list[Gate] = []
            for _g in range(rng.randint(8, 12)):
                r_type = rng.random()
                if r_type < 0.65:
                    c1, c2, t = rng.sample(patch_qs, 3)
                    A_fwd.append(Gate("CCX", (c1, c2, t)))
                elif r_type < 0.9:
                    c, t = rng.sample(patch_qs, 2)
                    A_fwd.append(Gate("CNOT", (c, t)))
                else:
                    A_fwd.append(Gate("X", (rng.choice(patch_qs),)))

            perm_qs = list(patch_qs)
            rng.shuffle(perm_qs)
            perm = _eval_reversible_perm(A_fwd, perm_qs)
            A_inv = mmd_synthesize_reversible(perm, perm_qs, dirty_qs, invert=True)

            def mix_bridge(seg: list[Gate]) -> list[Gate]:
                mixed: list[Gate] = []
                for g in seg:
                    if g.name == "CCX":
                        r = rng.random()
                        if r < 0.35:
                            aux = rng.choice([q for q in all_qs if q not in g.qubits])
                            mixed.extend(rewrite_dirty_toffoli_split(g, aux))
                        elif interleave_h_in_bridge and r < 0.70:
                            mixed.extend(rewrite_hadamard_rotate_toffoli(g, rng.randint(0, 1)))
                        else:
                            mixed.append(g)
                    else:
                        mixed.append(g)
                return mixed

            left_obf = left_obf + h_layer + mix_bridge(A_fwd)
            right_obf = mix_bridge(A_inv) + h_layer + right_obf

    combined = left_obf + right_obf
    combined = _commute_scatter(combined, rng, swaps=max(40, 2 * len(combined)))
    return combined


# =============================================================================
# Section 5: Game 2 Blue-Team White-Box Symbolic + Spectral Dequantizer
# =============================================================================


def _to_h_diagonal_form(gates: Sequence[Gate]) -> list[Gate]:
    """Convert every gate to the canonical {H, Z, CZ, CCZ} basis (all diagonal gates pairwise commute!)."""
    out: list[Gate] = []
    for g in gates:
        if g.name == "X":
            q = g.qubits[0]
            out.extend([Gate("H", (q,)), Gate("Z", (q,)), Gate("H", (q,))])
        elif g.name == "CNOT":
            c, t = g.qubits
            out.extend([Gate("H", (t,)), Gate("CZ", (c, t)), Gate("H", (t,))])
        elif g.name == "CCX":
            a, b, t = g.qubits
            out.extend([Gate("H", (t,)), Gate("CCZ", (a, b, t)), Gate("H", (t,))])
        else:
            out.append(g)
    return out


def _greedy_cancel_and_normalize(gates: list[Gate], use_h_diagonal: bool = True) -> list[Gate]:
    """Pass 1: Canonical {H, Z, CZ, CCZ} diagonalization + commutation-aware cancellation + H-sandwich folding.

    When `use_h_diagonal=True`, first expands {X, CNOT, CCX} into {H, Z, CZ, CCZ} so ALL diagonal gates
    commute freely and ALL Level-1 Hadamard/Clifford basis rotations canonicalize identically, cancels
    all commuting involutions g g -> I, and folds flanking H pairs back to minimal {X, CNOT, CCX} gates!
    """
    cur = _to_h_diagonal_form(gates) if use_h_diagonal else list(gates)
    changed = True
    while changed:
        changed = False
        # (a) Commutation-aware involution cancellation
        i = 0
        while i < len(cur):
            g = cur[i]
            matched = -1
            for j in range(i + 1, len(cur)):
                if cur[j] == g:
                    matched = j
                    break
                if not gates_commute(g, cur[j]):
                    break
            if matched != -1:
                del cur[matched]
                del cur[i]
                changed = True
                i = max(0, i - 1)
            else:
                i += 1

        # (b) H-sandwich folding (strictly -2 gates per application -> always terminates!)
        i = 0
        while i < len(cur):
            g = cur[i]
            cands: list[tuple[int, Gate]] = []
            if g.name == "X":
                q = g.qubits[0]
                cands.append((q, Gate("Z", (q,))))
            elif g.name == "Z":
                q = g.qubits[0]
                cands.append((q, Gate("X", (q,))))
            elif g.name == "CNOT":
                a, b = g.qubits
                cands.append((b, Gate("CZ", (a, b))))
            elif g.name == "CZ":
                a, b = g.qubits
                cands.append((b, Gate("CNOT", (a, b))))
                cands.append((a, Gate("CNOT", (b, a))))
            elif g.name == "CCX":
                a, b, t = g.qubits
                cands.append((t, Gate("CCZ", (a, b, t))))
            elif g.name == "CCZ":
                a, b, c = g.qubits
                cands.append((c, Gate("CCX", (a, b, c))))
                cands.append((b, Gate("CCX", (a, c, b))))
                cands.append((a, Gate("CCX", (b, c, a))))

            did_replace = False
            for target_q, replacement in cands:
                hq = Gate("H", (target_q,))
                left_h = -1
                for l in range(i - 1, -1, -1):
                    if cur[l] == hq:
                        left_h = l
                        break
                    if not gates_commute(hq, cur[l]):
                        break
                if left_h == -1:
                    continue
                right_h = -1
                for r in range(i + 1, len(cur)):
                    if cur[r] == hq:
                        right_h = r
                        break
                    if not gates_commute(hq, cur[r]):
                        break
                if right_h != -1:
                    cur[i] = replacement
                    del cur[right_h]
                    del cur[left_h]
                    changed = True
                    i = max(0, left_h - 1)
                    did_replace = True
                    break
            if not did_replace:
                i += 1
    return cur


_SINGLE_GATE_CACHE: dict[int, list[tuple[Gate, np.ndarray, float]]] = {}


def _get_single_gate_library(k: int) -> list[tuple[Gate, np.ndarray, float]]:
    if k in _SINGLE_GATE_CACHE:
        return _SINGLE_GATE_CACHE[k]
    lib: list[tuple[Gate, np.ndarray, float]] = []
    for q in range(k):
        for name in ("H", "X", "Z"):
            g = Gate(name, (q,))
            U = circuit_to_float_unitary([g], k)
            lib.append((g, U, float(np.trace(U))))
    for a in range(k):
        for b in range(k):
            if a != b:
                g = Gate("CNOT", (a, b))
                U = circuit_to_float_unitary([g], k)
                lib.append((g, U, float(np.trace(U))))
    for a in range(k):
        for b in range(a + 1, k):
            g = Gate("CZ", (a, b))
            U = circuit_to_float_unitary([g], k)
            lib.append((g, U, float(np.trace(U))))
    if k >= 3:
        for a in range(k):
            for b in range(a + 1, k):
                for c in range(k):
                    if c != a and c != b:
                        g = Gate("CCX", (a, b, c))
                        U = circuit_to_float_unitary([g], k)
                        lib.append((g, U, float(np.trace(U))))
        for a in range(k):
            for b in range(a + 1, k):
                for c in range(b + 1, k):
                    g = Gate("CCZ", (a, b, c))
                    U = circuit_to_float_unitary([g], k)
                    lib.append((g, U, float(np.trace(U))))
    _SINGLE_GATE_CACHE[k] = lib
    return lib


def _bounded_window_compress(
    gates: list[Gate],
    max_qubits: int = 4,
    max_window: int = 10,
    scan_horizon: int = 32,
) -> tuple[list[Gate], bool]:
    """Pass 2: DAG-aware bounded-window exact local unitary compression on patches touching <= max_qubits.

    Extracts a legal left-bubbleable subsequence P = [p_0, ..., p_{r-1}] (starting at i, scanning up to
    `scan_horizon` ahead, pulling gates that commute past all earlier skipped gates S) touching at most
    `max_qubits` qubits and up to `max_window` gates. Because every p in P commutes with every s in S
    with s < p, replacing cur[i : end] by repl + S is 100% sound!
    """
    cur = list(gates)
    changed_any = False
    i = 0
    while i < len(cur):
        active: list[int] = list(cur[i].qubits)
        active_set: set[int] = set(active)
        if len(active) > max_qubits:
            i += 1
            continue

        selected: list[int] = [i]
        skipped: list[int] = []
        best_selected: list[int] | None = None
        best_skipped: list[int] | None = None
        best_end: int = i
        best_repl: list[Gate] | None = None

        max_scan = min(len(cur), i + scan_horizon)
        for j in range(i + 1, max_scan):
            if len(selected) >= max_window:
                break
            gj = cur[j]
            # Can gj be pulled left past all skipped gates so far?
            can_pull = all(gates_commute(gj, cur[s]) for s in skipped)
            if not can_pull:
                skipped.append(j)
                continue
            # Does gj fit within max_qubits?
            new_qs = [q for q in gj.qubits if q not in active_set]
            # Only pull a gate that touches active_set OR keeps active <= max_qubits when adding <= 1 new qubit
            if len(active) + len(new_qs) > max_qubits:
                skipped.append(j)
                continue
            # Avoid pulling completely disjoint unrelated gates into the patch!
            if len(new_qs) == len(gj.qubits):
                skipped.append(j)
                continue

            for q in new_qs:
                active_set.add(q)
                active.append(q)
            selected.append(j)

            win_len = len(selected)
            if win_len < 2:
                continue
            k = len(active)
            qmap = {q: idx for idx, q in enumerate(active)}
            local_gates = [Gate(cur[p_idx].name, tuple(qmap[q] for q in cur[p_idx].qubits)) for p_idx in selected]
            U_loc = circuit_to_float_unitary(local_gates, k)
            tr = float(np.trace(U_loc))
            dim = float(1 << k)
            if abs(tr - dim) < 1e-7 and np.allclose(U_loc, np.eye(1 << k), atol=1e-9):
                best_selected = list(selected)
                best_skipped = list(skipped)
                best_end = j
                best_repl = []
            elif win_len >= 3:
                for cand_g, cand_U, cand_tr in _get_single_gate_library(k):
                    if abs(tr - cand_tr) < 1e-7 and np.allclose(U_loc, cand_U, atol=1e-9):
                        mapped_g = Gate(cand_g.name, tuple(active[q] for q in cand_g.qubits))
                        best_selected = list(selected)
                        best_skipped = list(skipped)
                        best_end = j
                        best_repl = [mapped_g]
                        break

        if best_repl is not None and best_selected is not None and best_skipped is not None:
            # Replace cur[i : best_end + 1] with best_repl + [cur[s] for s in best_skipped]
            cur[i : best_end + 1] = best_repl + [cur[s] for s in best_skipped]
            changed_any = True
            i = max(0, i - 2)
        else:
            i += 1
    return cur, changed_any


def _probe_classical_subblocks(gates: list[Gate], n: int, seed: int = 0) -> tuple[list[Gate], bool]:
    """Pass 3: DAG-aware random input probing on left-bubbleable classical {X, CNOT, CCX} blocks of ANY width."""
    classical_ops = {"X", "CNOT", "CCX"}
    cur = list(gates)
    changed_any = False
    rng = random.Random(seed)

    test_X = np.zeros((1 + n + 24, n), dtype=np.uint8)
    for q in range(n):
        test_X[1 + q, q] = 1
    for t in range(24):
        for q in range(n):
            test_X[1 + n + t, q] = rng.randint(0, 1)

    def eval_classical(seg: Sequence[Gate], X: np.ndarray) -> np.ndarray:
        Y = X.copy()
        for g in seg:
            if g.name == "X":
                Y[:, g.qubits[0]] ^= 1
            elif g.name == "CNOT":
                Y[:, g.qubits[1]] ^= Y[:, g.qubits[0]]
            elif g.name == "CCX":
                Y[:, g.qubits[2]] ^= Y[:, g.qubits[0]] & Y[:, g.qubits[1]]
        return Y

    i = 0
    while i < len(cur):
        if cur[i].name not in classical_ops:
            i += 1
            continue
        selected = [i]
        skipped: list[int] = []
        j = i + 1
        while j < len(cur):
            gj = cur[j]
            if gj.name in classical_ops and all(gates_commute(gj, cur[s]) for s in skipped):
                selected.append(j)
            else:
                skipped.append(j)
                # Stop scanning once too many non-classical barriers accumulate
                if len(skipped) > 24:
                    break
            j += 1
        end = selected[-1]
        skipped_in_range = [s for s in skipped if s < end]
        seg = [cur[idx] for idx in selected]
        if len(seg) >= 2:
            Y = eval_classical(seg, test_X)
            if np.array_equal(Y, test_X):
                extra = np.array([[rng.randint(0, 1) for _ in range(n)] for _ in range(64)], dtype=np.uint8)
                if np.array_equal(eval_classical(seg, extra), extra):
                    cur[i : end + 1] = [cur[s] for s in skipped_in_range]
                    changed_any = True
                    continue
        i += 1
    return cur, changed_any


def rewrite_saturate(
    gates: Sequence[Gate],
    n: int,
    mode: str = "full",
    max_qubits: int = 4,
    max_window: int = 10,
    seed: int = 0,
) -> list[Gate]:
    """White-box symbolic rewrite saturation engine.

    mode:
      - 'syntactic': Raw commuting involution cancellation + H-sandwich folding (NO H-diagonalization).
      - 'greedy':    Canonical {H, Z, CZ, CCZ} diagonalization + commuting involution cancellation.
      - 'window':    Local bounded-window compression (k <= max_qubits) alternated with {H,Z,CZ,CCZ} cancellation.
      - 'full':      'window' + DAG-aware classical sub-block random input probing across arbitrary qubit widths.
    """
    cur = list(gates)
    for _outer in range(15):
        outer_changed = False
        # Inner fixed-point loop: local involution + bounded-window compression + classical probing
        # (collapses ALL dirty-wire splits, Fredkin swaps, and CNOT triangles BEFORE H-diagonalization!)
        for _inner in range(20):
            prev_len = len(cur)
            cur = _greedy_cancel_and_normalize(cur, use_h_diagonal=False)
            changed = len(cur) != prev_len
            if mode in ("window", "full"):
                cur, c2 = _bounded_window_compress(cur, max_qubits=max_qubits, max_window=max_window)
                changed = changed or c2
            if mode == "full":
                cur, c3 = _probe_classical_subblocks(cur, n=n, seed=seed + _outer * 20 + _inner)
                changed = changed or c3
            if changed:
                outer_changed = True
            else:
                break

        # Canonical {H, Z, CZ, CCZ} diagonalization pass once local patches are saturated
        if mode in ("greedy", "window", "full"):
            cand = _greedy_cancel_and_normalize(cur, use_h_diagonal=True)
            cand_t = sum(1 for g in cand if g.name in ("CCX", "CCZ"))
            cur_t = sum(1 for g in cur if g.name in ("CCX", "CCZ"))
            if cand_t < cur_t or (cand_t == cur_t and len(cand) < len(cur)):
                cur = cand
                outer_changed = True

        if not outer_changed:
            break
    return cur


# --- Exact Precomputed Pauli Transfer Tables & Truncated Heisenberg Back-Propagation ---

_PAULI_1Q = [
    np.array([[1, 0], [0, 1]], dtype=np.complex128),
    np.array([[0, 1], [1, 0]], dtype=np.complex128),
    np.array([[1, 0], [0, -1]], dtype=np.complex128),
    np.array([[0, -1j], [1j, 0]], dtype=np.complex128),
]


def _build_pauli_transfer_table(gate_name: str, k: int) -> dict[int, list[tuple[int, float]]]:
    """Exact sparse Heisenberg transfer table P -> sum_Q c_Q Q for G P G^dagger on k qubits."""
    G = gate_dyadic_matrix(gate_name).to_float().astype(np.complex128)
    dim = 1 << k
    num_p = 1 << (2 * k)
    mats = []
    for p in range(num_p):
        M = np.array([[1.0 + 0j]])
        for q in range(k):
            code = (p >> (2 * (k - 1 - q))) & 3
            M = np.kron(M, _PAULI_1Q[code])
        mats.append(M)
    table: dict[int, list[tuple[int, float]]] = {}
    for p in range(num_p):
        conj = G @ mats[p] @ G.conj().T
        terms: list[tuple[int, float]] = []
        for q_idx in range(num_p):
            c = np.trace(mats[q_idx] @ conj) / float(dim)
            assert abs(c.imag) < 1e-10, f"Unexpected imag part {c} for {gate_name}"
            if abs(c.real) > 1e-10:
                terms.append((q_idx, float(round(c.real, 10))))
        table[p] = terms
    return table


_PAULI_TABLES: dict[str, dict[int, list[tuple[int, float]]]] = {}


def get_pauli_table(gate_name: str) -> dict[int, list[tuple[int, float]]]:
    if gate_name not in _PAULI_TABLES:
        k = 1 if gate_name in ("H", "X", "Z") else (2 if gate_name in ("CNOT", "CZ") else 3)
        _PAULI_TABLES[gate_name] = _build_pauli_transfer_table(gate_name, k)
    return _PAULI_TABLES[gate_name]


@dataclass
class PauliBackpropResult:
    z_avg_expectation: float
    fidelity_est: float
    retained_norm_sq: float
    fidelity_norm_sq: float
    peak_terms: int
    final_terms: int
    elapsed_sec: float


def _propagate_pauli_dict(
    paulis: dict[int, float],
    gates: Sequence[Gate],
    max_terms: int,
    max_weight: int | None,
    eps: float = 1e-9,
) -> tuple[float, float, int, int]:
    """Propagate a Pauli observable dictionary backward through `gates`, returning (exp_0, norm_sq, peak, final)."""
    cur = dict(paulis)
    peak_terms = len(cur)
    for g in reversed(gates):
        tbl = get_pauli_table(g.name)
        qs = g.qubits
        k = len(qs)
        shifts = [2 * q for q in qs]
        clear_mask = 0
        for s in shifts:
            clear_mask |= 3 << s
        inv_clear_mask = ~clear_mask

        nxt: dict[int, float] = {}
        for p_int, coeff in cur.items():
            loc = 0
            for idx_q in range(k):
                code = (p_int >> shifts[idx_q]) & 3
                loc = (loc << 2) | code
            base = p_int & inv_clear_mask
            for new_loc, mult in tbl[loc]:
                new_p = base
                for idx_q in range(k):
                    code = (new_loc >> (2 * (k - 1 - idx_q))) & 3
                    new_p |= code << shifts[idx_q]
                val = nxt.get(new_p, 0.0) + coeff * mult
                if abs(val) > eps:
                    nxt[new_p] = val
                elif new_p in nxt:
                    del nxt[new_p]

        if max_weight is not None:
            filtered: dict[int, float] = {}
            for p_int, c in nxt.items():
                x_bits = p_int & 0x5555555555555555
                z_bits = (p_int >> 1) & 0x5555555555555555
                w = (x_bits | z_bits).bit_count()
                if w <= max_weight:
                    filtered[p_int] = c
            nxt = filtered

        if len(nxt) > peak_terms:
            peak_terms = len(nxt)

        if len(nxt) > max_terms:
            top_items = sorted(nxt.items(), key=lambda kv: abs(kv[1]), reverse=True)[:max_terms]
            nxt = dict(top_items)

        cur = nxt
        if not cur:
            break

    exp_val = 0.0
    norm_sq = 0.0
    for p_int, c in cur.items():
        norm_sq += c * c
        if (p_int & 0x5555555555555555) == 0:
            exp_val += c
    return float(exp_val), float(norm_sq), peak_terms, len(cur)


def pauli_backprop_echo(
    gates: Sequence[Gate],
    n: int,
    max_terms: int = 2048,
    max_weight: int | None = None,
    num_z_strings: int = 12,
    eps: float = 1e-9,
    seed: int = 0,
) -> PauliBackpropResult:
    """Truncated Heisenberg Pauli back-propagation estimating BOTH:
      1. Single-qubit stabilizer average <0^n| W^dagger ((1/n) sum_i Z_i) W |0^n>
      2. Unbiased Loschmidt echo fidelity |<0^n| W |0^n>|^2 via K random Z_S strings:
         F_hat = 2^{-n} + (1 - 2^{-n}) * (1/K) sum_{r=1}^K <0^n| W^dagger Z_{S_r} W |0^n>
    """
    t0 = time.perf_counter()
    inv_n = 1.0 / float(n)
    z_init = {2 << (2 * q): inv_n for q in range(n)}
    z_exp, z_nsq, z_peak, z_final = _propagate_pauli_dict(z_init, gates, max_terms, max_weight, eps)

    # Propagate K random non-empty Z_S strings individually (exact unbiased estimator of |<0|W|0>|^2!)
    rng = random.Random(seed)
    N = 1 << n
    f_vals: list[float] = []
    f_nsqs: list[float] = []
    peak_all = z_peak
    if num_z_strings > 0:
        per_str_budget = max(64, max_terms)
        for _ in range(num_z_strings):
            mask = rng.randrange(1, N)
            p_int = 0
            for q in range(n):
                if (mask >> q) & 1:
                    p_int |= 2 << (2 * q)
            ev, nsq, pk, _ = _propagate_pauli_dict({p_int: 1.0}, gates, per_str_budget, max_weight, eps)
            f_vals.append(ev)
            f_nsqs.append(nsq)
            if pk > peak_all:
                peak_all = pk
        mean_zs = float(np.mean(f_vals))
        fid_est = (1.0 / N) + (1.0 - 1.0 / N) * mean_zs
        fid_nsq = float(np.mean(f_nsqs))
    else:
        fid_est = z_exp
        fid_nsq = z_nsq * n

    return PauliBackpropResult(
        z_avg_expectation=z_exp,
        fidelity_est=float(fid_est),
        retained_norm_sq=float(z_nsq * n),
        fidelity_norm_sq=fid_nsq,
        peak_terms=peak_all,
        final_terms=z_final,
        elapsed_sec=time.perf_counter() - t0,
    )


@dataclass
class LoschmidtDequantResult:
    orig_gates: int
    orig_toffolis: int
    reduced_gates: int
    reduced_toffolis: int
    rewrite_sec: float
    pauli: PauliBackpropResult
    predicted_yes: bool


def dequantize_loschmidt_echo(
    gates: Sequence[Gate],
    n: int,
    rewrite_mode: str = "full",
    max_qubits: int = 4,
    max_window: int = 10,
    max_pauli_terms: int = 2048,
    max_pauli_weight: int | None = None,
    num_z_strings: int = 12,
    threshold: float = 0.35,
    seed: int = 0,
) -> LoschmidtDequantResult:
    """Full Game 2 Blue-Team white-box pipeline: rewrite saturation -> Pauli back-propagation."""
    t0 = time.perf_counter()
    reduced = rewrite_saturate(
        gates,
        n=n,
        mode=rewrite_mode,
        max_qubits=max_qubits,
        max_window=max_window,
        seed=seed,
    )
    rw_sec = time.perf_counter() - t0
    pauli_res = pauli_backprop_echo(
        reduced,
        n=n,
        max_terms=max_pauli_terms,
        max_weight=max_pauli_weight,
        num_z_strings=num_z_strings,
        seed=seed,
    )
    return LoschmidtDequantResult(
        orig_gates=len(gates),
        orig_toffolis=sum(1 for g in gates if g.name in ("CCX", "CCZ")),
        reduced_gates=len(reduced),
        reduced_toffolis=sum(1 for g in reduced if g.name in ("CCX", "CCZ")),
        rewrite_sec=rw_sec,
        pauli=pauli_res,
        predicted_yes=pauli_res.fidelity_est >= threshold,
    )
