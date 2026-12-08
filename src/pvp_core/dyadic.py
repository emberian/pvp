"""Exact Giles-Selinger dyadic ring Z[1/sqrt(2)] and orthogonal/MASA matrix primitives.

Every element of Z[1/sqrt(2)] is uniquely canonicalized as (a + b * sqrt(2)) / 2^k
with a, b in Z, k >= 0, and if k > 0 then not (a % 2 == 0 and b % 2 == 0).
This closes cleanly under arbitrary sums (including mixed-parity GoI Neumann series)
as well as products, avoiding the homogeneous-(sqrt(2))^-s parity trap.
"""

from __future__ import annotations
from dataclasses import dataclass
import math
from typing import Sequence
import numpy as np


@dataclass(frozen=True)
class Dyadic:
    """Exact element (a + b * sqrt(2)) / 2^k in Z[1/sqrt(2)]."""

    a: int
    b: int = 0
    k: int = 0

    def __post_init__(self) -> None:
        a, b, k = int(self.a), int(self.b), int(self.k)
        if k < 0:
            scale = 1 << (-k)
            a *= scale
            b *= scale
            k = 0
        if a == 0 and b == 0:
            k = 0
        else:
            while k > 0 and (a & 1) == 0 and (b & 1) == 0:
                a >>= 1
                b >>= 1
                k -= 1
        object.__setattr__(self, "a", a)
        object.__setattr__(self, "b", b)
        object.__setattr__(self, "k", k)

    @staticmethod
    def zero() -> Dyadic:
        return Dyadic(0, 0, 0)

    @staticmethod
    def one() -> Dyadic:
        return Dyadic(1, 0, 0)

    @staticmethod
    def inv_sqrt2() -> Dyadic:
        # 1 / sqrt(2) = sqrt(2) / 2
        return Dyadic(0, 1, 1)

    def __add__(self, other: Dyadic | int) -> Dyadic:
        if isinstance(other, int):
            other = Dyadic(other)
        k = max(self.k, other.k)
        sa = self.a << (k - self.k)
        sb = self.b << (k - self.k)
        oa = other.a << (k - other.k)
        ob = other.b << (k - other.k)
        return Dyadic(sa + oa, sb + ob, k)

    def __radd__(self, other: int) -> Dyadic:
        return self + other

    def __neg__(self) -> Dyadic:
        return Dyadic(-self.a, -self.b, self.k)

    def __sub__(self, other: Dyadic | int) -> Dyadic:
        return self + (-other if isinstance(other, Dyadic) else Dyadic(-other))

    def __mul__(self, other: Dyadic | int) -> Dyadic:
        if isinstance(other, int):
            other = Dyadic(other)
        # (a1 + b1 sqrt2)(a2 + b2 sqrt2) = (a1 a2 + 2 b1 b2) + (a1 b2 + b1 a2) sqrt2
        na = self.a * other.a + 2 * self.b * other.b
        nb = self.a * other.b + self.b * other.a
        return Dyadic(na, nb, self.k + other.k)

    def __rmul__(self, other: int) -> Dyadic:
        return self * other

    def sde(self) -> int:
        """Smallest denominator exponent s of (sqrt(2))^s such that (sqrt(2))^s * self in Z[sqrt(2)]."""
        if self.a == 0 and self.b == 0:
            return 0
        if self.k == 0:
            return 0
        # (a + b sqrt2) / 2^k = (b + (a/sqrt2)) / 2^{k - 1/2}:
        # Multiply by (sqrt2)^{2k}: a * 2^k + b * 2^k sqrt2 -> always in Z[sqrt2].
        # Multiply by (sqrt2)^{2k - 1}: (a + b sqrt2)/sqrt2 = b + (a/2) sqrt2, in Z[sqrt2] iff a is even!
        if (self.a & 1) == 0:
            return 2 * self.k - 1
        return 2 * self.k

    def to_float(self) -> float:
        return math.ldexp(self.a + self.b * math.sqrt(2.0), -self.k)

    def is_zero(self) -> bool:
        return self.a == 0 and self.b == 0


class DyadicMat:
    """Exact m x n matrix over Z[1/sqrt(2)] represented as (A + B * sqrt(2)) / 2^k
    with arbitrary-precision Python integer object arrays A, B and shared exponent k >= 0.
    """

    def __init__(self, A: np.ndarray, B: np.ndarray | None = None, k: int = 0) -> None:
        A_obj = np.array(A, dtype=object)
        if A_obj.ndim != 2:
            raise ValueError(f"Expected 2D array, got shape {A_obj.shape}")
        if B is None:
            B_obj = np.zeros_like(A_obj, dtype=object)
        else:
            B_obj = np.array(B, dtype=object)
        if A_obj.shape != B_obj.shape:
            raise ValueError("Shape mismatch between A and B")
        if k < 0:
            scale = 1 << (-k)
            A_obj = A_obj * scale
            B_obj = B_obj * scale
            k = 0
        self.A, self.B, self.k = self._canonicalize(A_obj, B_obj, int(k))

    @staticmethod
    def _canonicalize(A: np.ndarray, B: np.ndarray, k: int) -> tuple[np.ndarray, np.ndarray, int]:
        if A.size == 0:
            return A, B, 0
        if not np.any(A != 0) and not np.any(B != 0):
            return A, B, 0
        while k > 0:
            # Check if every entry in both A and B is even
            all_even = True
            for x in A.flat:
                if int(x) & 1:
                    all_even = False
                    break
            if all_even:
                for x in B.flat:
                    if int(x) & 1:
                        all_even = False
                        break
            if not all_even:
                break
            A = np.vectorize(lambda v: int(v) >> 1, otypes=[object])(A)
            B = np.vectorize(lambda v: int(v) >> 1, otypes=[object])(B)
            k -= 1
        return A, B, k

    @property
    def shape(self) -> tuple[int, int]:
        return self.A.shape

    @staticmethod
    def zeros(m: int, n: int) -> DyadicMat:
        return DyadicMat(np.zeros((m, n), dtype=object))

    @staticmethod
    def eye(n: int) -> DyadicMat:
        M = np.zeros((n, n), dtype=object)
        for i in range(n):
            M[i, i] = 1
        return DyadicMat(M)

    def entry(self, i: int, j: int) -> Dyadic:
        return Dyadic(int(self.A[i, j]), int(self.B[i, j]), self.k)

    def to_float(self) -> np.ndarray:
        af = self.A.astype(np.float64)
        bf = self.B.astype(np.float64)
        return (af + bf * math.sqrt(2.0)) * (2.0 ** (-self.k))

    def transpose(self) -> DyadicMat:
        return DyadicMat(self.A.T.copy(), self.B.T.copy(), self.k)

    @property
    def T(self) -> DyadicMat:
        return self.transpose()

    def __eq__(self, other: object) -> bool:
        if not isinstance(other, DyadicMat):
            return False
        return (
            self.k == other.k
            and self.shape == other.shape
            and bool(np.array_equal(self.A, other.A))
            and bool(np.array_equal(self.B, other.B))
        )

    def __add__(self, other: DyadicMat) -> DyadicMat:
        if self.shape != other.shape:
            raise ValueError(f"Shape mismatch {self.shape} vs {other.shape}")
        k = max(self.k, other.k)
        s1 = 1 << (k - self.k)
        s2 = 1 << (k - other.k)
        return DyadicMat(self.A * s1 + other.A * s2, self.B * s1 + other.B * s2, k)

    def __sub__(self, other: DyadicMat) -> DyadicMat:
        if self.shape != other.shape:
            raise ValueError(f"Shape mismatch {self.shape} vs {other.shape}")
        k = max(self.k, other.k)
        s1 = 1 << (k - self.k)
        s2 = 1 << (k - other.k)
        return DyadicMat(self.A * s1 - other.A * s2, self.B * s1 - other.B * s2, k)

    def __neg__(self) -> DyadicMat:
        return DyadicMat(-self.A, -self.B, self.k)

    def __matmul__(self, other: DyadicMat) -> DyadicMat:
        if self.shape[1] != other.shape[0]:
            raise ValueError(f"Incompatible matmul shapes {self.shape} and {other.shape}")
        na = self.A @ other.A + 2 * (self.B @ other.B)
        nb = self.A @ other.B + self.B @ other.A
        return DyadicMat(na, nb, self.k + other.k)

    def pow(self, exp: int) -> DyadicMat:
        if self.shape[0] != self.shape[1]:
            raise ValueError("Matrix must be square for pow")
        if exp < 0:
            raise ValueError("Negative exponent not supported")
        res = DyadicMat.eye(self.shape[0])
        base = self
        e = exp
        while e > 0:
            if e & 1:
                res = res @ base
            e >>= 1
            if e > 0:
                base = base @ base
        return res

    def kron(self, other: DyadicMat) -> DyadicMat:
        na = np.kron(self.A, other.A) + 2 * np.kron(self.B, other.B)
        nb = np.kron(self.A, other.B) + np.kron(self.B, other.A)
        return DyadicMat(na, nb, self.k + other.k)

    def direct_sum(self, other: DyadicMat) -> DyadicMat:
        m1, n1 = self.shape
        m2, n2 = other.shape
        k = max(self.k, other.k)
        s1 = 1 << (k - self.k)
        s2 = 1 << (k - other.k)
        A = np.zeros((m1 + m2, n1 + n2), dtype=object)
        B = np.zeros((m1 + m2, n1 + n2), dtype=object)
        A[:m1, :n1] = self.A * s1
        B[:m1, :n1] = self.B * s1
        A[m1:, n1:] = other.A * s2
        B[m1:, n1:] = other.B * s2
        return DyadicMat(A, B, k)

    def block(self, r0: int, r1: int, c0: int, c1: int) -> DyadicMat:
        return DyadicMat(self.A[r0:r1, c0:c1], self.B[r0:r1, c0:c1], self.k)

    @staticmethod
    def from_blocks(blocks: Sequence[Sequence[DyadicMat]]) -> DyadicMat:
        """Assemble a 2D grid of DyadicMat blocks into a single exact canonical DyadicMat."""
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

    def trace(self) -> Dyadic:
        if self.shape[0] != self.shape[1]:
            raise ValueError("Trace requires square matrix")
        ta = sum(int(self.A[i, i]) for i in range(self.shape[0]))
        tb = sum(int(self.B[i, i]) for i in range(self.shape[0]))
        return Dyadic(ta, tb, self.k)

    def sde(self) -> int:
        """Smallest denominator exponent of sqrt(2) across all entries."""
        if self.k == 0:
            return 0
        for x in self.A.flat:
            if int(x) & 1:
                return 2 * self.k
        return 2 * self.k - 1

    def is_zero(self) -> bool:
        return self.k == 0 and not np.any(self.A != 0) and not np.any(self.B != 0)

    def is_orthogonal(self) -> bool:
        if self.shape[0] != self.shape[1]:
            return False
        return (self.T @ self) == DyadicMat.eye(self.shape[0])

    def is_classical_subperm(self) -> bool:
        """True iff entries are in {0, 1} with at most one 1 per row and per column."""
        if self.k != 0 or np.any(self.B != 0):
            return False
        for x in self.A.flat:
            if x not in (0, 1):
                return False
        for i in range(self.shape[0]):
            if sum(int(self.A[i, j]) for j in range(self.shape[1])) > 1:
                return False
        for j in range(self.shape[1]):
            if sum(int(self.A[i, j]) for i in range(self.shape[0])) > 1:
                return False
        return True

    def l1_row_norm(self) -> float:
        """Max row L1 norm (= 1 for every classical sub-permutation, 2^{n/2} for H^{otimes n})."""
        M = np.abs(self.to_float())
        return float(np.max(np.sum(M, axis=1))) if M.size else 0.0

    # --- Standard gate builders ---

    @staticmethod
    def hadamard() -> DyadicMat:
        B = np.array([[1, 1], [1, -1]], dtype=object)
        return DyadicMat(np.zeros((2, 2), dtype=object), B, 1)

    @staticmethod
    def hadamard_n(n: int) -> DyadicMat:
        """Exact n-qubit Hadamard transform H^{otimes n} over Z[1/sqrt(2)]."""
        H = DyadicMat.hadamard()
        M = DyadicMat.eye(1)
        for _ in range(n):
            M = M.kron(H)
        return M

    @staticmethod
    def pauli_x() -> DyadicMat:
        return DyadicMat(np.array([[0, 1], [1, 0]], dtype=object))

    @staticmethod
    def pauli_z() -> DyadicMat:
        return DyadicMat(np.array([[1, 0], [0, -1]], dtype=object))

    @staticmethod
    def cnot() -> DyadicMat:
        return DyadicMat(
            np.array(
                [[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 0, 1], [0, 0, 1, 0]],
                dtype=object,
            )
        )

    @staticmethod
    def toffoli() -> DyadicMat:
        M = np.eye(8, dtype=int).astype(object)
        M[6, 6], M[7, 7] = 0, 0
        M[6, 7], M[7, 6] = 1, 1
        return DyadicMat(M)

    @staticmethod
    def from_perm(perm: Sequence[int]) -> DyadicMat:
        """Permutation matrix P where P |x> = |perm[x]> (so P[perm[x], x] = 1)."""
        n = len(perm)
        M = np.zeros((n, n), dtype=object)
        for x, y in enumerate(perm):
            M[y, x] = 1
        return DyadicMat(M)

    @staticmethod
    def embed_gate(gate: DyadicMat, num_qubits: int, targets: Sequence[int]) -> DyadicMat:
        """Embed a k-qubit gate onto specified target qubit indices (0 = MSB) in an n-qubit space."""
        k = len(targets)
        if gate.shape != (1 << k, 1 << k):
            raise ValueError(f"Gate shape {gate.shape} does not match {k} targets")
        if len(set(targets)) != k:
            raise ValueError("Duplicate target qubits")
        dim = 1 << num_qubits
        A = np.zeros((dim, dim), dtype=object)
        B = np.zeros((dim, dim), dtype=object)
        other_bits = [q for q in range(num_qubits) if q not in targets]
        for rest in range(1 << len(other_bits)):
            base = 0
            for idx, q in enumerate(other_bits):
                if (rest >> idx) & 1:
                    base |= 1 << (num_qubits - 1 - q)
            for col_sub in range(1 << k):
                col = base
                for idx, q in enumerate(targets):
                    if (col_sub >> (k - 1 - idx)) & 1:
                        col |= 1 << (num_qubits - 1 - q)
                for row_sub in range(1 << k):
                    ga = gate.A[row_sub, col_sub]
                    gb = gate.B[row_sub, col_sub]
                    if ga == 0 and gb == 0:
                        continue
                    row = base
                    for idx, q in enumerate(targets):
                        if (row_sub >> (k - 1 - idx)) & 1:
                            row |= 1 << (num_qubits - 1 - q)
                    A[row, col] = ga
                    B[row, col] = gb
        return DyadicMat(A, B, gate.k)
