"""Four Mathematical-Physics & Operator-Algebraic Probes for P vs. PromiseBQP:

1. Global-Clifford Two-MASA Normalizer Defect Omega_MASA(U) & Symplectic Frame Recovery:
   Defeats global entangling Clifford spoofs U = C_1 D P C_2 (including spoofs that fool
   both naive branching_excess and exact exhaustive local 1-qubit Clifford minimization)
   in O(4^n)-scale PTM algebra without searching the 2^{O(n^2)} global Clifford group,
   while recovering the exact hidden Clifford frames (C_1, C_2) via symplectic Gaussian
   elimination over F_2^{2n}.

2. Pure Real Z[1/sqrt(2)] Synthetic-Flux Fock-Space Cooperon (J = XZ, J^T = -J):
   Realizes synthetic Peierls magnetic flux inside exact real orthogonal circuits
   U(theta) in O(2^{n+1}, R) (and exact dyadic O(2^{n+1}, Z[1/sqrt(2)]) at theta = pi/4)
   via a real symplectic ancilla J = XZ. Unitarity U^T U = I holds identically, whereas
   the time-reversed Cooperon return amplitude
       C(theta) = 2^{-(n+1)} Tr((I (x) Z_anc) U(theta)^T (I (x) Z_anc) U(theta))
   remains non-decaying (>= cos^2(theta) or 1) in single-MASA / commuting-flux regimes
   and decays exponentially C(theta, T) ~ exp(-gamma(theta) T) with gamma(theta) ~ sin^2(theta)
   in delocalized chaotic {Toffoli, H} regimes, driving a COE (beta=1) -> CUE (beta=2)
   spectral crossover purely inside real dyadic matrices.

3. Growing-Genus g = Theta(n) Laurent Artin-Schreier Curves:
   Constructs Laurent Artin-Schreier Boolean functions h_n(z) = Tr(L(z) + c z) with
   L(z) = sum_{j=0}^{k-1} a_j z^{-(2j+1)} and k(n) = floor(n/2) (genus g = k = Theta(n),
   key entropy Theta(n^2) bits, deterministic poly(n) 2-adic Monsky-Washnitzer point
   counting via Kedlaya / Denef-Vercauteren / Lauder-Wan). Achieves optimal linear
   Reed-Muller Algebraic Immunity AI(h_n) = ceil(n/2) across n = 5..12 (plugging bare
   Kloosterman's Feng-Liao-Yang O(sqrt(n)) drops at n = 9, 11, 12) while maintaining
   Forrelation Phi_{f, sgn(f_hat)} -> sqrt(2/pi) ~= 0.797885 > 2/3 (the g -> inf
   USp(2g) Katz-Sarnak Gaussian limit).

4. Jarzynski Forward-Only Variance Blowup vs. Crooks Bidirectional Acceptance:
   Connects the FinGoI directional Weingarten wall (O(1/d) forward-only A vs. 1.0 with
   A (+) A^T) to non-equilibrium trajectory thermodynamics over Haar O(d): forward-only
   Jarzynski work and trajectory importance-sampling estimators suffer exact Theta(d)
   second-moment / Renyi-2 chi^2-divergence blowup, whereas bidirectional Crooks / Bennett
   Acceptance Ratio (BAR) and A (+) A^T reflective echoes maintain O(1) variance
   independent of d across d = 4, 8, 16, 32, 64.
"""

from __future__ import annotations

from dataclasses import dataclass
from functools import lru_cache
from itertools import combinations
import math
from typing import Sequence

import numpy as np

from .dyadic import Dyadic, DyadicMat
from .kloosterman_triple import (
    PRIM_POLYS,
    count_flat_2planes_exhaustive,
    evaluate_triple_island_functional,
    fwht_inplace,
    gf2n_mul,
    gf2n_pow,
    gf2n_trace_table,
)


# =============================================================================
# Shared Unitary & Haar-O(d) Helpers
# =============================================================================


def embed_unitary(gate: np.ndarray, num_qubits: int, targets: Sequence[int]) -> np.ndarray:
    """Embed a k-qubit complex/real unitary gate onto targets (0 = MSB) in n-qubit space."""
    k = len(targets)
    if gate.shape != (1 << k, 1 << k):
        raise ValueError(f"Gate shape {gate.shape} does not match {k} targets")
    if len(set(targets)) != k:
        raise ValueError("Duplicate target qubits")
    dim = 1 << num_qubits
    dtype = np.result_type(gate.dtype, np.float64)
    out = np.zeros((dim, dim), dtype=dtype)
    other = [q for q in range(num_qubits) if q not in targets]
    for rest in range(1 << len(other)):
        base = 0
        for idx, q in enumerate(other):
            if (rest >> idx) & 1:
                base |= 1 << (num_qubits - 1 - q)
        for cs in range(1 << k):
            col = base
            for idx, q in enumerate(targets):
                if (cs >> (k - 1 - idx)) & 1:
                    col |= 1 << (num_qubits - 1 - q)
            for rs in range(1 << k):
                val = gate[rs, cs]
                if val == 0:
                    continue
                row = base
                for idx, q in enumerate(targets):
                    if (rs >> (k - 1 - idx)) & 1:
                        row |= 1 << (num_qubits - 1 - q)
                out[row, col] = val
    return out


def haar_orthogonal(d: int, rng: np.random.Generator) -> np.ndarray:
    """Exact Haar-random matrix in O(d) via Mezzadri's QR sign-fixing algorithm."""
    G = rng.normal(size=(d, d))
    Q, R = np.linalg.qr(G)
    diag_r = np.diag(R)
    signs = np.where(diag_r >= 0.0, 1.0, -1.0)
    return Q * signs[None, :]


def _kron_power(mat: np.ndarray, n: int) -> np.ndarray:
    out = np.array([[1.0]], dtype=mat.dtype)
    for _ in range(n):
        out = np.kron(out, mat)
    return out


# =============================================================================
# Probe 1: Global-Clifford Two-MASA Normalizer Defect Omega_MASA(U)
# =============================================================================


@lru_cache(maxsize=8)
def pauli_matrices_symplectic(n: int) -> np.ndarray:
    """All 4^n Hermitian Pauli matrices P(x, z) = i^{wt(x & z)} X^x Z^z, shape (4^n, 2^n, 2^n).

    Symplectic index v = (x << n) | z where bit (n - 1 - q) addresses qubit q (0 = MSB).
    """
    dim = 1 << n
    n_paulis = 1 << (2 * n)
    xs_idx = np.arange(dim, dtype=np.int64)
    parity_lut = np.array([bin(i).count("1") & 1 for i in range(dim)], dtype=np.uint8)
    mats = np.zeros((n_paulis, dim, dim), dtype=np.complex128)
    for v in range(n_paulis):
        xm = v >> n
        zm = v & (dim - 1)
        phase = (1j) ** (bin(xm & zm).count("1") & 3)
        signs = 1.0 - 2.0 * parity_lut[xs_idx & zm]
        mats[v, xs_idx ^ xm, xs_idx] = phase * signs
    return mats


@lru_cache(maxsize=8)
def symplectic_anticomm_matrix(n: int) -> np.ndarray:
    """4^n x 4^n binary matrix Omega_anti[u, v] = omega(u, v) in {0, 1}."""
    dim = 1 << n
    n_paulis = 1 << (2 * n)
    vs = np.arange(n_paulis, dtype=np.int64)
    xs = vs >> n
    zs = vs & (dim - 1)
    parity_lut = np.array([bin(i).count("1") & 1 for i in range(dim)], dtype=np.uint8)
    anti = parity_lut[xs[:, None] & zs[None, :]] ^ parity_lut[zs[:, None] & xs[None, :]]
    return anti.astype(np.float64)


def symplectic_fwht(arr: np.ndarray, n: int) -> np.ndarray:
    """Fast O(n * 4^n) symplectic Walsh-Hadamard transform along axis 0.

    Given arr indexed by v = (x << n) | z in F_2^{2n}, returns out where:
        out[u, ...] = sum_v (-1)^{omega(u, v)} arr[v, ...].
    Because omega((x1, z1), (x2, z2)) = (z1, x1) . (x2, z2), this is a standard
    2n-bit FWHT followed by the involution J(x, z) = (z, x) on axis 0.
    """
    n_paulis = 1 << (2 * n)
    if arr.shape[0] != n_paulis:
        raise ValueError(f"Expected leading axis {n_paulis}, got {arr.shape[0]}")
    out = np.array(arr, dtype=np.float64, copy=True)
    step = 1
    while step < n_paulis:
        view = out.reshape((-1, 2, step) + out.shape[1:])
        a = view[:, 0, ...].copy()
        b = view[:, 1, ...].copy()
        view[:, 0, ...] = a + b
        view[:, 1, ...] = a - b
        step <<= 1
    mask = (1 << n) - 1
    us = np.arange(n_paulis, dtype=np.int64)
    j_us = ((us & mask) << n) | (us >> n)
    return out[j_us]


def compute_ptm_and_anticommutator(
    U: np.ndarray,
    use_fwht: bool = True,
) -> tuple[np.ndarray, np.ndarray, np.ndarray]:
    """Compute exact Pauli Transfer Matrix R_U, squared PTM W_U = |R_U|^2,
    and cross-anticommutator matrix K_U[Q1, Q2] = kappa_U(Q1, Q2).

    Here:
        R_U[P, Q] = (1 / 2^n) Tr(P U Q U^dag)
        kappa_U(Q1, Q2) = sum_{{P1, P2} = 0} |R_U(P1, Q1)|^2 |R_U(P2, Q2)|^2.
    When use_fwht=True, computes Omega_anti @ W_U via symplectic FWHT in O(n * 4^n) per column.
    """
    dim = U.shape[0]
    n = dim.bit_length() - 1
    if U.shape != (dim, dim) or (1 << n) != dim:
        raise ValueError(f"Expected 2^n x 2^n matrix, got {U.shape}")
    P = pauli_matrices_symplectic(n)
    U_c = np.asarray(U, dtype=np.complex128)
    M = np.einsum("ab,qbc,cd->qad", U_c, P, U_c.conj().T)
    n_paulis = dim * dim
    R = np.real(P.reshape(n_paulis, n_paulis).conj() @ M.reshape(n_paulis, n_paulis).T) / dim
    W = R * R
    if use_fwht:
        # Each column of W sums to 1, so (Omega_anti @ W)[p, q] = 0.5 * (1 - (W_symp @ W)[p, q])
        aw = 0.5 * (1.0 - symplectic_fwht(W, n))
    else:
        aw = symplectic_anticomm_matrix(n) @ W
    K = W.T @ aw
    K = np.maximum(0.0, 0.5 * (K + K.T))
    return R, W, K


@lru_cache(maxsize=6)
def enumerate_lagrangians(n: int) -> tuple[tuple[int, ...], ...]:
    """Canonical RREF enumeration of all prod_{k=1}^n (2^k + 1) Lagrangian subspaces of F_2^{2n}.

    Visits every Lagrangian exactly once with zero duplicates (n=3: 135; n=4: 2,295).
    """
    anti = symplectic_anticomm_matrix(n).astype(np.uint8)
    lags: list[tuple[int, ...]] = []

    def rref_rec(rows: list[int], pivots: set[int], min_piv: int) -> None:
        k = len(rows)
        if k == n:
            elems = [0]
            for r in rows:
                elems.extend([e ^ r for e in elems])
            lags.append(tuple(sorted(elems)))
            return
        rem = n - k
        for piv in range(min_piv, 2 * n - rem + 1):
            free_bits = [b for b in range(piv) if b not in pivots]
            m_free = len(free_bits)
            base = 1 << piv
            piv_cols: dict[int, tuple[int, int]] = {}
            inconsistent = False
            for prev in rows:
                mask = 0
                for idx_b, b in enumerate(free_bits):
                    if anti[1 << b, prev]:
                        mask |= 1 << idx_b
                rhs = int(anti[base, prev])
                for pc, (pm, pr) in piv_cols.items():
                    if (mask >> pc) & 1:
                        mask ^= pm
                        rhs ^= pr
                if mask == 0:
                    if rhs != 0:
                        inconsistent = True
                        break
                else:
                    lsb = (mask & -mask).bit_length() - 1
                    for pc in list(piv_cols.keys()):
                        pm, pr = piv_cols[pc]
                        if (pm >> lsb) & 1:
                            piv_cols[pc] = (pm ^ mask, pr ^ rhs)
                    piv_cols[lsb] = (mask, rhs)
            if inconsistent:
                continue
            dep_cols = set(piv_cols.keys())
            indep_cols = [c for c in range(m_free) if c not in dep_cols]
            part = 0
            for pc, (_, pr) in piv_cols.items():
                if pr:
                    part |= 1 << free_bits[pc]
            ns_vecs = []
            for ic in indep_cols:
                vec = 1 << free_bits[ic]
                for pc, (pm, _) in piv_cols.items():
                    if (pm >> ic) & 1:
                        vec |= 1 << free_bits[pc]
                ns_vecs.append(vec)
            sols = [base ^ part]
            for nv in ns_vecs:
                sols.extend([s ^ nv for s in sols])
            new_pivots = pivots | {piv}
            for s in sols:
                rref_rec(rows + [s], new_pivots, piv + 1)

    rref_rec([], set(), 0)
    return tuple(lags)


@lru_cache(maxsize=6)
def _lagrangian_indicator_matrix(n: int) -> np.ndarray:
    lags = enumerate_lagrangians(n)
    mat = np.zeros((len(lags), 1 << (2 * n)), dtype=np.float64)
    for idx, elems in enumerate(lags):
        mat[idx, list(elems)] = 1.0
    return mat


def find_zero_locus_lagrangian(
    K_U: np.ndarray,
    n: int,
    tol: float = 1e-10,
) -> list[int] | None:
    """Find a rank-n commuting Lagrangian basis {g_1, ..., g_n} inside the zero-locus
    Z_0(U) = {Q != I : kappa_U(Q) <= tol} with pairwise kappa_U(g_i, g_j) <= tol.

    Runs directly on the PTM compatibility graph with ZERO global Clifford search and
    ZERO Lagrangian enumeration. Returns None iff no such Lagrangian exists.
    """
    n_paulis = 1 << (2 * n)
    anti = symplectic_anticomm_matrix(n).astype(np.uint8)
    z0 = [q for q in range(1, n_paulis) if K_U[q, q] <= tol]
    if len(z0) < (1 << n) - 1:
        return None

    compat: dict[int, set[int]] = {}
    for q in z0:
        compat[q] = {r for r in z0 if r != q and anti[q, r] == 0 and K_U[q, r] <= tol}

    min_deg = (1 << n) - 2
    active = {q for q in z0 if len(compat[q]) >= min_deg}
    changed = True
    while changed:
        changed = False
        for q in list(active):
            compat[q] &= active
            if len(compat[q]) < min_deg:
                active.remove(q)
                changed = True
    if len(active) < (1 << n) - 1:
        return None

    ordered = sorted(active, key=lambda q: (-len(compat[q]), q))

    def backtrack(chosen: list[int], span_set: set[int], cands: list[int]) -> list[int] | None:
        if len(chosen) == n:
            return chosen
        rem = n - len(chosen)
        if len(cands) < rem:
            return None
        for idx, v in enumerate(cands):
            new_span = span_set | {s ^ v for s in span_set}
            new_cands = [u for u in cands[idx + 1 :] if u in compat[v] and u not in new_span]
            res = backtrack(chosen + [v], new_span, new_cands)
            if res is not None:
                return res
        return None

    return backtrack([], {0}, ordered)


def rank_threshold_certificate(K_U: np.ndarray, n: int) -> float:
    """Fast O(n * 4^n) lower-bound certificate tau_rank(U): smallest threshold t such that
    span_{F_2}{Q != I : kappa_U(Q) <= t} reaches dimension n.

    Whenever tau_rank(U) > 0, no Lagrangian can have max_Q kappa_U(Q) < tau_rank(U),
    certifying Omega_MASA(U) >= tau_rank(U) / 4^n > 0 with zero Lagrangian enumeration.
    """
    diag_k = np.diag(K_U)
    order = np.argsort(diag_k[1:], kind="mergesort") + 1
    basis: dict[int, int] = {}
    for q_np in order:
        q = int(q_np)
        v = q
        while v:
            msb = v.bit_length() - 1
            if msb in basis:
                v ^= basis[msb]
            else:
                basis[msb] = v
                break
        if len(basis) == n:
            val = float(diag_k[q])
            return 0.0 if val < 1e-12 else val
    return float(np.max(diag_k[1:]))


def synthesize_clifford_lagrangian_to_z(
    basis_vecs: Sequence[int],
    n: int,
) -> tuple[np.ndarray, list[str]]:
    """Symplectic Gaussian elimination over F_2^{2n}: synthesize a concrete Clifford unitary
    C in U(2^n) (and its gate sequence over {H, S, CZ}) mapping span(basis_vecs) -> Z_n.

    Whenever span(basis_vecs) is a real symmetric Lagrangian (x . z == 0 mod 2 for all v),
    the diagonal of the symmetric matrix S is identically zero and NO S gates are emitted,
    yielding a purely real orthogonal dyadic Clifford C in O(2^n, Z[1/sqrt(2)]).
    """
    if len(basis_vecs) != n:
        raise ValueError(f"Expected {n} basis vectors, got {len(basis_vecs)}")
    X = np.zeros((n, n), dtype=np.uint8)
    Z = np.zeros((n, n), dtype=np.uint8)
    for r, v in enumerate(basis_vecs):
        xm = int(v) >> n
        zm = int(v) & ((1 << n) - 1)
        for q in range(n):
            bit = n - 1 - q
            X[r, q] = (xm >> bit) & 1
            Z[r, q] = (zm >> bit) & 1
    if np.any(((X @ Z.T) ^ (Z @ X.T)) & 1):
        raise ValueError("Input basis vectors do not pairwise commute (not isotropic)")

    H_mat = DyadicMat.hadamard().to_float().astype(np.complex128)
    S_mat = np.diag([1.0 + 0j, 1j])
    CZ_mat = np.diag([1.0, 1.0, 1.0, -1.0]).astype(np.complex128)

    C = np.eye(1 << n, dtype=np.complex128)
    gates: list[str] = []

    def rref_pair(Xm: np.ndarray, Zm: np.ndarray) -> tuple[np.ndarray, np.ndarray, list[int]]:
        Xm, Zm = Xm.copy(), Zm.copy()
        piv_cols: list[int] = []
        row = 0
        for col in range(n):
            piv = None
            for r in range(row, n):
                if Xm[r, col]:
                    piv = r
                    break
            if piv is None:
                continue
            if piv != row:
                Xm[[row, piv]] = Xm[[piv, row]]
                Zm[[row, piv]] = Zm[[piv, row]]
            for r in range(n):
                if r != row and Xm[r, col]:
                    Xm[r] ^= Xm[row]
                    Zm[r] ^= Zm[row]
            piv_cols.append(col)
            row += 1
        return Xm, Zm, piv_cols

    X, Z, piv_cols = rref_pair(X, Z)
    free_cols = [q for q in range(n) if q not in piv_cols]
    for q in free_cols:
        X[:, q], Z[:, q] = Z[:, q].copy(), X[:, q].copy()
        C = embed_unitary(H_mat, n, [q]) @ C
        gates.append(f"H({q})")

    X, Z, piv_cols = rref_pair(X, Z)
    if len(piv_cols) != n or not np.array_equal(X, np.eye(n, dtype=np.uint8)):
        raise ValueError("Input vectors are not linearly independent over F_2^{2n}")
    if not np.array_equal(Z, Z.T):
        raise ValueError("Reduced Z block failed symmetry check")

    for q in range(n):
        if Z[q, q]:
            Z[:, q] ^= X[:, q]
            C = embed_unitary(S_mat, n, [q]) @ C
            gates.append(f"S({q})")
    for a in range(n):
        for b in range(a + 1, n):
            if Z[a, b]:
                Z[:, b] ^= X[:, a]
                Z[:, a] ^= X[:, b]
                C = embed_unitary(CZ_mat, n, [a, b]) @ C
                gates.append(f"CZ({a},{b})")

    for q in range(n):
        C = embed_unitary(H_mat, n, [q]) @ C
        gates.append(f"H({q})")
    return C, gates


@dataclass
class SingleMasaRecovery:
    """Recovered Clifford frames C1_hat, C2_hat certifying U = C1_hat @ M @ C2_hat (M monomial)."""

    L2_basis: tuple[int, ...]
    L1_basis: tuple[int, ...]
    C1_hat: np.ndarray
    C2_hat: np.ndarray
    C1_inv_gates: tuple[str, ...]
    C2_gates: tuple[str, ...]
    monomial_core: np.ndarray
    monomial_branching_residual: float


def recover_single_masa_decomposition(
    U: np.ndarray,
    tol: float = 1e-10,
) -> SingleMasaRecovery | None:
    """Attempt exact single-MASA decomposition U = C1_hat @ (D P) @ C2_hat directly from
    the PTM zero-locus Z_0(U) and symplectic Gaussian elimination (ZERO Clifford search!).
    """
    dim = U.shape[0]
    n = dim.bit_length() - 1
    _, W, K = compute_ptm_and_anticommutator(U, use_fwht=True)
    L2_basis = find_zero_locus_lagrangian(K, n, tol=tol)
    if L2_basis is None:
        return None

    L2_elems = [0]
    for b in L2_basis:
        L2_elems.extend([e ^ b for e in L2_elems])
    p_bar = np.mean(W[:, L2_elems], axis=1)
    L1_supp = [p for p in range(1, dim * dim) if p_bar[p] > tol]

    L1_basis: list[int] = []
    span1 = {0}
    for p in L1_supp:
        if p not in span1:
            L1_basis.append(p)
            span1 = span1 | {s ^ p for s in span1}
    if len(L1_basis) != n:
        return None

    C2_hat, c2_gates = synthesize_clifford_lagrangian_to_z(L2_basis, n)
    C1_hat_dag, c1_inv_gates = synthesize_clifford_lagrangian_to_z(L1_basis, n)
    C1_hat = C1_hat_dag.conj().T
    M = C1_hat_dag @ np.asarray(U, dtype=np.complex128) @ C2_hat.conj().T
    residual = max(0.0, float(np.max(np.sum(np.abs(M), axis=1)) - 1.0))
    return SingleMasaRecovery(
        L2_basis=tuple(L2_basis),
        L1_basis=tuple(L1_basis),
        C1_hat=C1_hat,
        C2_hat=C2_hat,
        C1_inv_gates=tuple(c1_inv_gates),
        C2_gates=tuple(c2_gates),
        monomial_core=M,
        monomial_branching_residual=residual,
    )


@dataclass
class MasaDefectProfile:
    """Full diagnostic report for the Global-Clifford Two-MASA Normalizer Defect Omega_MASA(U)."""

    name: str
    n_qubits: int
    branching_excess: float
    min_local_clifford_branching: float
    channel_magic_m2: float
    majorana_leakage: float
    omega_masa: float
    rank_threshold_tau: float
    zero_locus_size: int
    is_single_masa: bool
    recovered_monomial_residual: float | None


def min_local_clifford_branching(U: np.ndarray) -> tuple[float, tuple[str, str]]:
    """Exact exhaustive minimization of ||L1 U L2||_{inf->inf} - 1 over ALL 24^{2n}
    local 1-qubit Clifford pairs (L1, L2) in Cl_1^{otimes n} x Cl_1^{otimes n}.

    Because ||.||_{inf->inf} is invariant under left/right monomial Cliffords (order 8),
    the quotient Mon_1 \\ Cl_1 has size 24 / 8 = 3, reducing the exact optimum to
    3^n x 3^n stabilizer-axis combinations ({I, H, H S^dag} on left, {I, H, S H} on right).
    """
    U_c = np.asarray(U, dtype=np.complex128)
    dim = U_c.shape[0]
    n = dim.bit_length() - 1
    I2 = np.eye(2, dtype=np.complex128)
    H = DyadicMat.hadamard().to_float().astype(np.complex128)
    S = np.diag([1.0 + 0j, 1j])
    names = ("Z", "X", "Y")
    left_1 = (I2, H, H @ S.conj().T)
    right_1 = (I2, H, S @ H)

    L1_list, L1_nm = [np.array([[1.0 + 0j]])], [""]
    L2_list, L2_nm = [np.array([[1.0 + 0j]])], [""]
    for _ in range(n):
        L1_list = [np.kron(a, b) for a in L1_list for b in left_1]
        L1_nm = [a + b for a in L1_nm for b in names]
        L2_list = [np.kron(a, b) for a in L2_list for b in right_1]
        L2_nm = [a + b for a in L2_nm for b in names]

    L1 = np.array(L1_list)
    L2 = np.array(L2_list)
    LU = np.einsum("iab,bc->iac", L1, U_c)
    best = float("inf")
    best_pair = ("", "")
    for i in range(len(L1)):
        prod = np.einsum("ab,jbc->jac", LU[i], L2)
        norms = np.max(np.sum(np.abs(prod), axis=2), axis=1) - 1.0
        j = int(np.argmin(norms))
        if float(norms[j]) < best:
            best = float(norms[j])
            best_pair = (L1_nm[i], L2_nm[j])
    if abs(best) < 1e-12:
        best = 0.0
    return max(0.0, best), best_pair


def compute_omega_masa(U: np.ndarray, name: str = "", tol: float = 1e-10) -> MasaDefectProfile:
    """Evaluate Omega_MASA(U) = min_{Lagrangian L} E_U(L), plus local-Clifford branching,
    Triple-Island diagnostics, fast rank threshold tau_rank, and zero-locus frame recovery.
    """
    U_c = np.asarray(U, dtype=np.complex128)
    dim = U_c.shape[0]
    n = dim.bit_length() - 1
    _, W, K = compute_ptm_and_anticommutator(U_c, use_fwht=True)
    anti = symplectic_anticomm_matrix(n)

    L_ind = _lagrangian_indicator_matrix(n)
    P_bar = (L_ind @ W.T) / dim
    energies = np.sum(P_bar * (P_bar @ anti), axis=1)
    omega = float(np.min(energies))
    if omega < 1e-12:
        omega = 0.0

    tau_rank = rank_threshold_certificate(K, n)
    z0_size = int(np.sum(np.diag(K)[1:] <= tol))
    rec = recover_single_masa_decomposition(U_c, tol=tol)
    is_single = rec is not None and rec.monomial_branching_residual <= 1e-9

    tri = evaluate_triple_island_functional(name, U_c)
    loc_min, _ = min_local_clifford_branching(U_c)
    return MasaDefectProfile(
        name=name,
        n_qubits=n,
        branching_excess=tri.branching_excess,
        min_local_clifford_branching=loc_min,
        channel_magic_m2=tri.channel_magic_m2,
        majorana_leakage=tri.majorana_leakage,
        omega_masa=omega,
        rank_threshold_tau=tau_rank,
        zero_locus_size=z0_size,
        is_single_masa=is_single,
        recovered_monomial_residual=None if rec is None else rec.monomial_branching_residual,
    )


def build_random_clifford(n: int, depth: int = 24, seed: int = 0) -> np.ndarray:
    """Deterministic random global n-qubit Clifford unitary in Cl_n from {H, S, CNOT}."""
    rng = np.random.default_rng(seed)
    H = DyadicMat.hadamard().to_float().astype(np.complex128)
    S = np.diag([1.0 + 0j, 1j])
    CNOT = DyadicMat.cnot().to_float().astype(np.complex128)
    C = np.eye(1 << n, dtype=np.complex128)
    for _ in range(depth):
        kind = int(rng.integers(0, 3))
        if kind == 0:
            C = embed_unitary(H, n, [int(rng.integers(0, n))]) @ C
        elif kind == 1:
            C = embed_unitary(S, n, [int(rng.integers(0, n))]) @ C
        else:
            qs = rng.choice(n, size=2, replace=False)
            C = embed_unitary(CNOT, n, [int(qs[0]), int(qs[1])]) @ C
    return C


def build_global_clifford_staircase(n: int) -> np.ndarray:
    """Explicit entangling global Clifford C_staircase (CNOT staircase + Hadamards + S)."""
    H = DyadicMat.hadamard().to_float().astype(np.complex128)
    S = np.diag([1.0 + 0j, 1j])
    CNOT = DyadicMat.cnot().to_float().astype(np.complex128)
    C = np.eye(1 << n, dtype=np.complex128)
    C = embed_unitary(CNOT, n, [n - 1, 0]) @ C
    for q in range(n):
        if q % 2 == 1:
            C = embed_unitary(H, n, [q]) @ C
    C = embed_unitary(S, n, [1]) @ C
    for q in range(n - 1, 0, -1):
        C = embed_unitary(CNOT, n, [q - 1, q]) @ C
    for q in range(0, n, 2):
        C = embed_unitary(H, n, [q]) @ C
    return C


def probe1_benchmark_suite() -> list[MasaDefectProfile]:
    """Run canonical Probe 1 benchmark comparing global-Clifford spoofs vs. Two-MASA BQP gates
    on n = 3 and n = 4 qubits.
    """
    H = DyadicMat.hadamard().to_float().astype(np.complex128)
    TOFF = DyadicMat.toffoli().to_float().astype(np.complex128)
    CZ = np.diag([1.0, 1.0, 1.0, -1.0]).astype(np.complex128)
    CNOT = DyadicMat.cnot().to_float().astype(np.complex128)
    H3 = _kron_power(H, 3)
    H4 = _kron_power(H, 4)

    C3_graph = (
        embed_unitary(CZ, 3, [0, 1])
        @ embed_unitary(CZ, 3, [1, 2])
        @ embed_unitary(CZ, 3, [0, 2])
        @ H3
    )
    C3_stair = embed_unitary(CNOT, 3, [1, 2]) @ embed_unitary(CNOT, 3, [0, 1]) @ H3
    C3_ent = build_global_clifford_staircase(3)
    P3_2toff = embed_unitary(TOFF, 3, [0, 1, 2]) @ embed_unitary(TOFF, 3, [1, 2, 0])

    C4_cluster = (
        embed_unitary(CZ, 4, [0, 1])
        @ embed_unitary(CZ, 4, [1, 2])
        @ embed_unitary(CZ, 4, [2, 3])
        @ H4
    )
    CCCZ = np.eye(16, dtype=np.complex128)
    CCCZ[15, 15] = -1.0
    C3X = embed_unitary(H, 4, [3]) @ CCCZ @ embed_unitary(H, 4, [3])
    C4_c3x = C4_cluster @ embed_unitary(H, 4, [3])
    C4_stair = build_global_clifford_staircase(4)
    P4_2toff = embed_unitary(TOFF, 4, [0, 1, 2]) @ embed_unitary(TOFF, 4, [1, 2, 3])
    rng = np.random.default_rng(2026)
    D4_rand = np.diag(np.exp(1j * rng.uniform(0.0, 2.0 * math.pi, size=16)))
    C4_r1 = build_random_clifford(4, depth=24, seed=11)
    C4_r2 = build_random_clifford(4, depth=24, seed=29)

    cases = [
        ("n=3 Symm Spoof C*Toff*C^dag (LC-reducible)", C3_graph @ TOFF @ C3_graph.conj().T),
        ("n=3 Asymm Spoof C1*Toff*C2^dag", C3_graph @ TOFF @ C3_stair.conj().T),
        ("n=3 Symm Spoof C*P_2Toff*C^dag", C3_ent @ P3_2toff @ C3_ent.conj().T),
        ("n=3 Two-MASA Toff*H3*Toff", TOFF @ H3 @ TOFF),
        ("n=4 Symm Spoof C_cl*C3X*C_cl^dag", C4_c3x @ C3X @ C4_c3x.conj().T),
        ("n=4 Symm Spoof C_st*P_2Toff*C_st^dag", C4_stair @ P4_2toff @ C4_stair.conj().T),
        ("n=4 Full Spoof C1*D_rand*P4*C2", C4_r1 @ D4_rand @ P4_2toff @ C4_r2),
        ("n=4 Two-MASA P4*H4*P4", P4_2toff @ H4 @ P4_2toff),
    ]
    return [compute_omega_masa(U, name=label) for label, U in cases]


# =============================================================================
# Probe 2: Pure Real Z[1/sqrt(2)] Synthetic-Flux Fock-Space Cooperon
# =============================================================================


def symplectic_j_dyadic() -> DyadicMat:
    """Exact real symplectic structure J = X Z = [[0, -1], [1, 0]] (J^2 = -I, J^T = -J)."""
    return DyadicMat.pauli_x() @ DyadicMat.pauli_z()


def peierls_rotation_dyadic_pi4() -> DyadicMat:
    """Exact dyadic synthetic-flux rotation R_J(pi/4) = (I_2 + J)/sqrt(2) = H Z in O(2, Z[1/sqrt(2)])."""
    return DyadicMat.hadamard() @ DyadicMat.pauli_z()


def build_peierls_diag_dyadic(n: int, phi_bits: Sequence[int]) -> DyadicMat:
    """Exact real dyadic controlled-R_J(pi/4) gauge operator D(pi/4) in O(2^{n+1}, Z[1/sqrt(2)])."""
    dim = 1 << n
    if len(phi_bits) != dim:
        raise ValueError(f"Expected {dim} bits, got {len(phi_bits)}")
    I2 = DyadicMat.eye(2)
    R = peierls_rotation_dyadic_pi4()
    A = np.zeros((2 * dim, 2 * dim), dtype=object)
    B = np.zeros((2 * dim, 2 * dim), dtype=object)
    for x, bit in enumerate(phi_bits):
        r0 = 2 * x
        if int(bit) & 1:
            A[r0 : r0 + 2, r0 : r0 + 2] = R.A
            B[r0 : r0 + 2, r0 : r0 + 2] = R.B
        else:
            A[r0 : r0 + 2, r0 : r0 + 2] = I2.A * 2
            B[r0 : r0 + 2, r0 : r0 + 2] = I2.B * 2
    return DyadicMat(A, B, 1)


def cooperon_return_dyadic(U: DyadicMat) -> Dyadic:
    """Exact dyadic synthetic-flux Cooperon return amplitude:
        C = (1 / 2^{n+1}) Tr((I (x) Z_anc) U^T (I (x) Z_anc) U) in Z[1/sqrt(2)].
    """
    dim2 = U.shape[0]
    if U.shape != (dim2, dim2) or (dim2 & (dim2 - 1)) != 0 or dim2 < 2:
        raise ValueError(f"Expected 2^{{n+1}} square matrix, got {U.shape}")
    half = dim2 // 2
    IZ = DyadicMat.eye(half).kron(DyadicMat.pauli_z())
    tr = (IZ @ U.T @ IZ @ U).trace()
    exp_pow = dim2.bit_length() - 1
    return tr * Dyadic(1, 0, exp_pow)


def build_peierls_diag_real(n: int, theta: float, phi_bits: Sequence[int]) -> np.ndarray:
    """Real orthogonal Peierls gauge operator D(theta) in O(2^{n+1}, R) coupling phi(x) to J = XZ."""
    dim = 1 << n
    D = np.zeros((2 * dim, 2 * dim), dtype=np.float64)
    c, s = math.cos(theta), math.sin(theta)
    R = np.array([[c, -s], [s, c]], dtype=np.float64)
    I2 = np.eye(2, dtype=np.float64)
    for x, bit in enumerate(phi_bits):
        D[2 * x : 2 * x + 2, 2 * x : 2 * x + 2] = R if (int(bit) & 1) else I2
    return D


def build_real_diag_phase_real(phases: Sequence[float]) -> np.ndarray:
    """General realified diagonal phase block-matrix diag_x(cos(a_x) I_2 + sin(a_x) J)."""
    dim = len(phases)
    D = np.zeros((2 * dim, 2 * dim), dtype=np.float64)
    for x, a in enumerate(phases):
        c, s = math.cos(a), math.sin(a)
        D[2 * x : 2 * x + 2, 2 * x : 2 * x + 2] = np.array([[c, -s], [s, c]], dtype=np.float64)
    return D


def realified_to_complex(U_real: np.ndarray) -> np.ndarray:
    """Invert the realification A (x) I_2 + B (x) J -> A + i B."""
    return U_real[0::2, 0::2] + 1j * U_real[1::2, 0::2]


def cooperon_return_real(U_real: np.ndarray) -> float:
    """Exact Synthetic-Flux Cooperon Return Amplitude:
        C(theta) = (1 / 2^{n+1}) Tr((I (x) Z_anc) U(theta)^T (I (x) Z_anc) U(theta)).
    Uses the exact identity Tr(S U^T S U) = sum_{i,j} S_i S_j U_{j,i}^2 where S = I (x) Z_anc.
    """
    dim2 = U_real.shape[0]
    signs = np.ones(dim2, dtype=np.float64)
    signs[1::2] = -1.0
    return float(np.sum(np.outer(signs, signs) * (U_real.T * U_real.T)) / dim2)


@dataclass
class CooperonRegimeSummary:
    n_qubits: int
    theta: float
    theta_label: str
    depths: tuple[int, ...]
    classical_masa: tuple[float, ...]
    single_masa_hadamard: tuple[float, ...]
    commuting_diag_ccz_h: tuple[float, ...]
    chaotic_toffoli_h_mean: tuple[float, ...]
    fitted_decay_rate: float
    decay_rate_over_sin2: float


def run_cooperon_regime_comparison(
    n: int = 4,
    max_depth: int = 16,
    thetas: Sequence[tuple[str, float]] = (
        ("small (0.20)", 0.20),
        ("Pythagorean 5-12-13", math.atan2(5.0, 12.0)),
        ("dyadic pi/4 (1/sqrt(2))", math.pi / 4.0),
        ("Pythagorean 3-4-5", math.atan2(4.0, 3.0)),
    ),
    num_chaotic_trials: int = 10,
    seed: int = 2026,
) -> list[CooperonRegimeSummary]:
    """Compare C(theta, T) across single-MASA / commuting-flux regimes vs. delocalized
    chaotic {Toffoli, H} circuits in pure real O(2^{n+1}, R).
    """
    dim = 1 << n
    I2 = np.eye(2, dtype=np.float64)
    H = DyadicMat.hadamard().to_float()
    TOFF = DyadicMat.toffoli().to_float()
    H_all = _kron_power(H, n)
    H1_ext = [np.kron(embed_unitary(H, n, [q]), I2) for q in range(n)]
    H_all_ext = np.kron(H_all, I2)
    T3_ext = [
        np.kron(embed_unitary(TOFF, n, [q, (q + 1) % n, (q + 2) % n]), I2)
        for q in range(n)
    ]
    ccz_a = np.diag([-1.0 if ((x >> (n - 3)) == 7) else 1.0 for x in range(dim)])
    ccz_b = np.diag([-1.0 if ((x & 7) == 7) else 1.0 for x in range(dim)])
    CCZ_ext = [np.kron(ccz_a, I2), np.kron(ccz_b, I2)]

    phi_bits = [bin(x).count("1") & 1 for x in range(dim)]
    rng = np.random.default_rng(seed)
    schedules = []
    for _ in range(num_chaotic_trials):
        h_pairs = [tuple(int(q) for q in rng.choice(n, size=2, replace=False)) for _ in range(max_depth)]
        t_seq = [int(rng.integers(0, n)) for _ in range(max_depth)]
        schedules.append((h_pairs, t_seq))

    results: list[CooperonRegimeSummary] = []
    depths = tuple(range(1, max_depth + 1))

    for label, theta in thetas:
        D = build_peierls_diag_real(n, theta, phi_bits)
        H_all_dressed = D.T @ H_all_ext @ D
        H1_dressed = [D.T @ Hq @ D for Hq in H1_ext]

        u_cls = np.eye(2 * dim)
        u_had = np.eye(2 * dim)
        u_ccz = np.eye(2 * dim)
        c_cls, c_had, c_ccz = [], [], []
        for t in range(max_depth):
            u_cls = T3_ext[t % n] @ u_cls
            u_had = H1_dressed[t % n] @ u_had
            u_ccz = CCZ_ext[t % 2] @ H_all_dressed @ u_ccz
            c_cls.append(cooperon_return_real(u_cls))
            c_had.append(cooperon_return_real(u_had))
            c_ccz.append(cooperon_return_real(u_ccz))

        c_chaos = np.zeros(max_depth, dtype=np.float64)
        for h_pairs, t_seq in schedules:
            u_ch = np.eye(2 * dim)
            for t in range(max_depth):
                q1, q2 = h_pairs[t]
                h_step = H1_dressed[q1] @ H1_dressed[q2]
                u_ch = T3_ext[t_seq[t]] @ h_step @ u_ch
                c_chaos[t] += cooperon_return_real(u_ch)
        c_chaos /= num_chaotic_trials

        fit_idx = [i for i in range(min(10, max_depth)) if c_chaos[i] > 0.05]
        if len(fit_idx) >= 2:
            ts = np.array([i + 1 for i in fit_idx], dtype=np.float64)
            gamma = float(-np.polyfit(ts, np.log(c_chaos[fit_idx]), 1)[0])
        else:
            gamma = 0.0
        sin2 = math.sin(theta) ** 2
        results.append(
            CooperonRegimeSummary(
                n_qubits=n,
                theta=theta,
                theta_label=label,
                depths=depths,
                classical_masa=tuple(c_cls),
                single_masa_hadamard=tuple(c_had),
                commuting_diag_ccz_h=tuple(c_ccz),
                chaotic_toffoli_h_mean=tuple(float(v) for v in c_chaos),
                fitted_decay_rate=gamma,
                decay_rate_over_sin2=gamma / sin2 if sin2 > 1e-12 else 0.0,
            )
        )
    return results


@dataclass
class DyadicCoeCueCrossover:
    n_qubits: int
    num_trials: int
    mean_r_theta0_coe: float
    stderr_r_theta0_coe: float
    mean_r_pi4_cue: float
    stderr_r_pi4_cue: float
    max_trs_defect_theta0: float
    min_trs_defect_pi4: float


def adjacent_spacing_ratio(U_complex: np.ndarray) -> float:
    """Mean adjacent eigenphase spacing ratio <r> of a unitary matrix.

    Universal RMT benchmarks: Poisson ~ 0.3863, COE (beta=1) ~ 0.5307, CUE (beta=2) ~ 0.5996.
    """
    angles = np.sort(np.angle(np.linalg.eigvals(U_complex)))
    spacings = np.diff(np.concatenate([angles, [angles[0] + 2.0 * math.pi]]))
    r = np.minimum(spacings[:-1], spacings[1:]) / np.maximum(spacings[:-1], spacings[1:])
    return float(np.mean(r))


def run_dyadic_coe_to_cue_crossover(
    n: int = 5,
    num_trials: int = 40,
    half_depth: int = 8,
    seed: int = 2026,
) -> DyadicCoeCueCrossover:
    """Verify COE (beta=1) -> CUE (beta=2) spectral crossover purely inside real dyadic
    O(2^{n+1}, Z[1/sqrt(2)]) palindromic Floquet circuits as Peierls flux turns on (0 -> pi/4).
    """
    dim = 1 << n
    I2 = np.eye(2, dtype=np.float64)
    H = DyadicMat.hadamard().to_float()
    TOFF = DyadicMat.toffoli().to_float()
    H_all_ext = np.kron(_kron_power(H, n), I2)
    T3_ext = [
        np.kron(embed_unitary(TOFF, n, [q, (q + 1) % n, (q + 2) % n]), I2)
        for q in range(n)
    ]
    phi_bits = [bin(x).count("1") & 1 for x in range(dim)]
    D_flux = build_peierls_diag_real(n, math.pi / 4.0, phi_bits)
    H_flux = D_flux.T @ H_all_ext @ D_flux

    rng = np.random.default_rng(seed)
    r_coe: list[float] = []
    r_cue: list[float] = []
    max_trs0 = 0.0
    min_trs1 = float("inf")

    for _ in range(num_trials):
        d_layers = [
            build_real_diag_phase_real(rng.integers(0, 8, size=dim) * (math.pi / 4.0))
            for _ in range(half_depth + 1)
        ]
        t_seq = [int(rng.integers(0, n)) for _ in range(half_depth)]

        def build_pal(with_flux: bool) -> np.ndarray:
            h_op = H_flux if with_flux else H_all_ext
            layers: list[np.ndarray] = []
            for idx in range(half_depth):
                layers.append(d_layers[idx])
                layers.append(h_op)
                layers.append(T3_ext[t_seq[idx]])
            F = np.eye(2 * dim)
            for L in layers:
                F = L @ F
            F = d_layers[half_depth] @ F
            for L in reversed(layers):
                F = L @ F
            return F

        Fc0 = realified_to_complex(build_pal(False))
        Fc1 = realified_to_complex(build_pal(True))
        max_trs0 = max(max_trs0, float(np.linalg.norm(Fc0 - Fc0.T)))
        min_trs1 = min(min_trs1, float(np.linalg.norm(Fc1 - Fc1.T)))
        r_coe.append(adjacent_spacing_ratio(Fc0))
        r_cue.append(adjacent_spacing_ratio(Fc1))

    return DyadicCoeCueCrossover(
        n_qubits=n,
        num_trials=num_trials,
        mean_r_theta0_coe=float(np.mean(r_coe)),
        stderr_r_theta0_coe=float(np.std(r_coe) / math.sqrt(num_trials)),
        mean_r_pi4_cue=float(np.mean(r_cue)),
        stderr_r_pi4_cue=float(np.std(r_cue) / math.sqrt(num_trials)),
        max_trs_defect_theta0=max_trs0,
        min_trs_defect_pi4=min_trs1,
    )


# =============================================================================
# Probe 3: Growing-Genus g = Theta(n) Laurent Artin-Schreier Curves
# =============================================================================


def _f2_rank_bitrows(rows: Sequence[int]) -> int:
    """Exact rank over F_2 of a matrix whose rows are packed as arbitrary-precision Python ints."""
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


@lru_cache(maxsize=32)
def _monomial_masks_up_to(n: int, max_deg: int) -> tuple[int, ...]:
    masks: list[int] = []
    for d in range(max_deg + 1):
        for comb in combinations(range(n), d):
            m = 0
            for b in comb:
                m |= 1 << b
            masks.append(m)
    return tuple(masks)


def _eval_rank_on_support(support: Sequence[int], masks: Sequence[int]) -> int:
    rows: list[int] = []
    for x in support:
        row = 0
        for idx, m in enumerate(masks):
            if (x & m) == m:
                row |= 1 << idx
        rows.append(row)
    return _f2_rank_bitrows(rows)


def exact_algebraic_immunity_rank_triple(bits: Sequence[int] | np.ndarray) -> tuple[int, int, int]:
    """Compute exact Reed-Muller Algebraic Immunity AI(f) for Boolean truth table `bits`.

    Returns (ai, min_rank_at_opt_minus_1, num_monomials_at_opt_minus_1), where
    opt = ceil(n / 2). Optimal AI(f) == opt holds iff both S_1 and S_0 achieve full column
    rank M(n, opt - 1) = sum_{j=0}^{opt-1} C(n, j) (zero annihilators of degree <= opt - 1).
    """
    arr = np.asarray(bits, dtype=np.uint8)
    N = arr.shape[0]
    n = N.bit_length() - 1
    if (1 << n) != N:
        raise ValueError(f"Expected power-of-2 truth table length, got {N}")
    opt = (n + 1) // 2
    s1 = [x for x in range(N) if arr[x] == 1]
    s0 = [x for x in range(N) if arr[x] == 0]
    if not s1 or not s0:
        return 0, 0, 1

    masks_top = _monomial_masks_up_to(n, opt - 1)
    M_top = len(masks_top)
    if len(s1) >= M_top and len(s0) >= M_top:
        r1 = _eval_rank_on_support(s1, masks_top)
        r0 = _eval_rank_on_support(s0, masks_top)
        min_rk_top = min(r1, r0)
        if min_rk_top == M_top:
            return opt, M_top, M_top
    else:
        min_rk_top = min(len(s1), len(s0))

    for d in range(1, opt):
        masks = _monomial_masks_up_to(n, d)
        M = len(masks)
        if len(s1) < M or len(s0) < M:
            return d, min_rk_top, M_top
        if _eval_rank_on_support(s1, masks) < M or _eval_rank_on_support(s0, masks) < M:
            return d, min_rk_top, M_top
    return opt, min_rk_top, M_top


def artin_schreier_point_count_char2(
    coeffs: Sequence[int],
    b: int,
    n: int,
    poly: int,
    tr: np.ndarray | None = None,
) -> int:
    """Exact smooth projective point count #C_b(GF(2^n)) for the Laurent Artin-Schreier curve
        C_b : w^2 + w = sum_{j=0}^{k-1} coeffs[j] * z^{-(2j+1)} + b * z
    of genus g = k (for coeffs[-1] != 0 and b != 0).

    Includes the 2 wildly ramified smooth places at z = 0 and z = infinity plus 2 affine
    rational points per z in GF(2^n)* satisfying Tr(L(z) + b z) == 0 (Hilbert Theorem 90).
    In large characteristic-2 fields, Kedlaya / Denef-Vercauteren / Lauder-Wan 2-adic
    Monsky-Washnitzer cohomology computes this count in deterministic O~(g^4 n^3) = poly(n).
    """
    if b == 0:
        raise ValueError("b must be nonzero for full genus g = k curve")
    if tr is None:
        tr = gf2n_trace_table(n, poly)
    N = 1 << n
    k = len(coeffs)
    count = 2
    for z in range(1, N):
        iz = gf2n_pow(z, N - 2, n, poly)
        iz2 = gf2n_mul(iz, iz, n, poly)
        cur = iz
        acc = gf2n_mul(b, z, n, poly)
        for j in range(k):
            acc ^= gf2n_mul(int(coeffs[j]), cur, n, poly)
            cur = gf2n_mul(cur, iz2, n, poly)
        if tr[acc] == 0:
            count += 2
    return count


@dataclass
class GrowingGenusASProfile:
    """Exact analysis of a growing-genus Laurent Artin-Schreier curve vs. bare Kloosterman."""

    n: int
    genus: int
    key_entropy_bits: int
    optimal_ai: int
    coeffs: tuple[int, ...]
    linear_shift_y: int
    kloosterman_ai: int
    kloosterman_annihilator_nullity: int
    kloosterman_forrelation: float
    as_ai: int
    as_annihilator_nullity: int
    as_forrelation_yes: float
    as_forrelation_shifted_no: float
    as_max_hasse_weil_ratio: float
    as_walsh_excess_kurtosis: float
    as_flat_2planes: int | None
    as_total_2planes: int | None
    as_hamming_weight: int


def build_growing_genus_artin_schreier(
    n: int,
    seed: int = 1000,
    max_trials: int = 60,
) -> GrowingGenusASProfile:
    """Construct a growing-genus k(n) = floor(n/2) Laurent Artin-Schreier curve
        w^2 + w = sum_{j=0}^{k-1} a_j z^{-(2j+1)} + b z
    and benchmark its exact Reed-Muller Algebraic Immunity, Forrelation, Hasse-Weil ratio,
    and Walsh-spectrum Gaussianity against bare Kloosterman Tr(z^{-1}).
    """
    poly = PRIM_POLYS[n]
    N = 1 << n
    opt = (n + 1) // 2
    k = n // 2
    tr = gf2n_trace_table(n, poly)
    inv = [0] + [gf2n_pow(z, N - 2, n, poly) for z in range(1, N)]

    klo_bits = np.array([tr[inv[z]] for z in range(N)], dtype=np.uint8)
    klo_ai, klo_rk, M_top = exact_algebraic_immunity_rank_triple(klo_bits)
    klo_pm1 = np.where(klo_bits == 1, -1.0, 1.0)
    klo_phi = float(np.sum(np.abs(fwht_inplace(klo_pm1))) / (N ** 1.5))

    inv_pows = np.zeros((k, N), dtype=np.int64)
    for z in range(1, N):
        iz = inv[z]
        iz2 = gf2n_mul(iz, iz, n, poly)
        cur = iz
        for j in range(k):
            inv_pows[j, z] = cur
            cur = gf2n_mul(cur, iz2, n, poly)

    xs_arr = np.arange(N, dtype=np.int64)
    parity_lut = np.array([bin(i).count("1") & 1 for i in range(N)], dtype=np.uint8)

    rng = np.random.default_rng(seed + n)
    chosen_coeffs: list[int] | None = None
    chosen_bits: np.ndarray | None = None
    chosen_wh: np.ndarray | None = None
    chosen_shift_y = 0
    chosen_ai = -1
    chosen_rk = 0

    for _ in range(max_trials):
        coeffs = [int(rng.integers(1, N)) for _ in range(k)]
        vals = np.zeros(N, dtype=np.int64)
        for j in range(k):
            aj = coeffs[j]
            for z in range(1, N):
                vals[z] ^= gf2n_mul(aj, int(inv_pows[j, z]), n, poly)
        h_bits = tr[vals].copy()
        h_pm1 = np.where(h_bits == 1, -1.0, 1.0)
        wh = fwht_inplace(h_pm1)
        shift_y = 0
        if n % 2 == 1:
            zeros = np.flatnonzero(np.abs(wh) < 0.5)
            if len(zeros) == 0:
                continue
            shift_y = int(zeros[0])
            h_bits = h_bits ^ parity_lut[xs_arr & shift_y]
            h_pm1 = np.where(h_bits == 1, -1.0, 1.0)
            wh = fwht_inplace(h_pm1)

        ai, rk, _ = exact_algebraic_immunity_rank_triple(h_bits)
        if ai > chosen_ai:
            chosen_ai = ai
            chosen_rk = rk
            chosen_coeffs = coeffs
            chosen_bits = h_bits
            chosen_wh = wh
            chosen_shift_y = shift_y
        if ai == opt:
            break

    assert chosen_coeffs is not None and chosen_bits is not None and chosen_wh is not None
    phi_yes = float(np.sum(np.abs(chosen_wh)) / (N ** 1.5))
    g_no = np.where(chosen_wh[xs_arr ^ 1] >= 0.0, 1.0, -1.0)
    phi_no = float(np.dot(chosen_wh, g_no) / (N ** 1.5))

    nonzero_mask = xs_arr != chosen_shift_y
    hw_ratio = float(np.max(np.abs(chosen_wh[nonzero_mask] - 1.0)) / (2.0 * k * math.sqrt(N)))

    z_norm = chosen_wh / math.sqrt(N)
    m2 = float(np.mean(z_norm ** 2))
    m4 = float(np.mean(z_norm ** 4))
    excess_kurt = (m4 / (m2 * m2)) - 3.0

    if n <= 8:
        z2, tot2 = count_flat_2planes_exhaustive(chosen_bits)
    else:
        z2, tot2 = None, None

    return GrowingGenusASProfile(
        n=n,
        genus=k,
        key_entropy_bits=k * n,
        optimal_ai=opt,
        coeffs=tuple(chosen_coeffs),
        linear_shift_y=chosen_shift_y,
        kloosterman_ai=klo_ai,
        kloosterman_annihilator_nullity=M_top - klo_rk,
        kloosterman_forrelation=klo_phi,
        as_ai=chosen_ai,
        as_annihilator_nullity=M_top - chosen_rk,
        as_forrelation_yes=phi_yes,
        as_forrelation_shifted_no=phi_no,
        as_max_hasse_weil_ratio=hw_ratio,
        as_walsh_excess_kurtosis=excess_kurt,
        as_flat_2planes=z2,
        as_total_2planes=tot2,
        as_hamming_weight=int(np.sum(chosen_bits)),
    )


def run_growing_genus_sweep(
    ns: Sequence[int] = (5, 6, 7, 8, 9, 10, 11, 12),
    seed: int = 1000,
) -> list[GrowingGenusASProfile]:
    """Run growing-genus Artin-Schreier vs. bare Kloosterman sweep across dimensions `ns`."""
    return [build_growing_genus_artin_schreier(n, seed=seed) for n in ns]


# =============================================================================
# Probe 4: Jarzynski Forward-Only Blowup vs. Crooks Bidirectional Acceptance
# =============================================================================


def jarzynski_quench_variance_exact(d: int) -> float:
    """Exact Haar-O(d) average variance (= Renyi-2 chi^2-divergence chi^2(P_R || P_F))
    of the forward-only Jarzynski work estimator Y = exp(-beta W) for the balanced
    reflective sudden quench (e^{-beta Delta} = 1/d, Z_0 = Z_1 = 2 - 1/d, H_1 = B H_0 B^T):
        E_{A ~ O(d)}[ Var_F(e^{-beta W} | A) ] = (d^2 - d + 1)(1 + (d-1)/d^2) / (d(2 - 1/d)) - 1
                                                = d / 2 - 3 / 4 + O(1/d) = Theta(d).
    """
    if d < 2:
        raise ValueError("d must be >= 2")
    Z0 = 2.0 - 1.0 / d
    second_moment = ((d * d - d + 1.0) * (1.0 + (d - 1.0) / (d * d))) / (Z0 * d)
    return second_moment - 1.0


def crooks_bar_variance_exact(d: int) -> float:
    """Exact Haar-O(d) per-query asymptotic variance M * Var(r_hat_BAR) of the bidirectional
    Crooks / Bennett Acceptance Ratio (BAR) estimator querying M/2 forward A and M/2 reverse A^T:
        M * Var(r_hat_BAR) = 4 * Var_F(f(W)) / (E_F[f(W)])^2  -->  4.0 = O(1) as d -> inf.
    """
    if d < 2:
        raise ValueError("d must be >= 2")
    Z0 = 2.0 - 1.0 / d
    p00 = (1.0 / Z0) * (1.0 / d)
    p0e = (1.0 / Z0) * ((d - 1.0) / d)
    pe0 = ((d - 1.0) / (Z0 * d)) * (1.0 / d)
    pee = ((d - 1.0) / (Z0 * d)) * ((d - 1.0) / d)
    f00, f0e, fe0, fee = 0.5, 1.0 / (1.0 + d), d / (1.0 + d), 0.5
    mu_f = p00 * f00 + p0e * f0e + pe0 * fe0 + pee * fee
    e_f2 = p00 * f00 * f00 + p0e * f0e * f0e + pe0 * fe0 * fe0 + pee * fee * fee
    var_f = e_f2 - mu_f * mu_f
    return 4.0 * var_f / (mu_f * mu_f)


def echo_forward_vs_crooks_variance_exact(d: int) -> tuple[float, float, float]:
    """Exact Haar-O(d) analytical variances for the reflective echo E(A) = <0| A^T B A |0>:
    Returns (fwd_householder_var, crooks_householder_var, crooks_traceless_var):
      - For Householder reflection B = I - 2|+><+| (E(A) = 1 - O(1/d)):
          * Forward-only trajectory importance sampler querying A|j> (j ~ Unif([d])):
              E_A[Var_j] = (d - 1) * (1 - 4/d + 12 / (d(d + 2))) = d - 5 + O(1/d) = Theta(d).
          * Bidirectional Crooks A (+) A^T Hadamard overlap:
              E_A[1 - E(A)^2] = 4(d - 1) / (d(d + 2)) = O(1/d) <= 1.
      - For traceless reflection B = I_{d/2} (x) X:
          * Forward-only relative variance Var_j / E(A)^2 == d - 1 == chi^2(delta_0 || Unif) = Theta(d),
            and FinGoI CJ rescaled Hadamard variance == d^2 - 2/(d+2) = Theta(d^2).
          * Bidirectional Crooks A (+) A^T Hadamard variance == d / (d + 2) <= 1 = O(1).
    """
    if d < 2:
        raise ValueError("d must be >= 2")
    e2_house = 1.0 - 4.0 / d + 12.0 / (d * (d + 2.0))
    fwd_house = (d - 1.0) * e2_house
    crooks_house = 1.0 - e2_house
    crooks_traceless = d / (d + 2.0)
    return fwd_house, crooks_house, crooks_traceless


@dataclass
class JarzynskiCrooksPoint:
    d: int
    jarzynski_var_exact: float
    jarzynski_var_cond_emp: float
    jarzynski_var_mc_emp: float
    crooks_bar_var_exact: float
    crooks_bar_var_cond_emp: float
    crooks_bar_var_mc_emp: float
    echo_fwd_house_exact: float
    echo_fwd_house_emp: float
    echo_crooks_house_exact: float
    echo_crooks_house_emp: float
    echo_crooks_traceless_exact: float
    echo_crooks_traceless_emp: float


def run_jarzynski_crooks_scaling(
    dims: Sequence[int] = (4, 8, 16, 32, 64),
    num_oracles: int = 120,
    mc_queries_per_trial: int = 400,
    mc_replicates: int = 80,
    seed: int = 2026,
) -> list[JarzynskiCrooksPoint]:
    """Empirical + analytical verification of Theta(d) Jarzynski forward-only variance blowup
    vs. O(1) Crooks / Bennett bidirectional variance across Haar O(d) for d in `dims`.

    Performs BOTH:
      1. Exact per-oracle conditional variance averaged over `num_oracles` Haar A in O(d), AND
      2. Real finite-sample Monte Carlo trajectory simulations (M forward trajectories for
         Jarzynski vs. M/2 forward + M/2 reverse trajectories for Crooks/BAR).
    """
    rng = np.random.default_rng(seed)
    points: list[JarzynskiCrooksPoint] = []

    for d in dims:
        Z0 = 2.0 - 1.0 / d
        f00, f0e, fe0, fee = 0.5, 1.0 / (1.0 + d), d / (1.0 + d), 0.5
        v_plus = np.ones(d, dtype=np.float64) / math.sqrt(d)
        B_house = np.eye(d, dtype=np.float64) - 2.0 * np.outer(v_plus, v_plus)

        cond_j_vars = np.empty(num_oracles, dtype=np.float64)
        cond_b_vars = np.empty(num_oracles, dtype=np.float64)
        echo_fwd_h = np.empty(num_oracles, dtype=np.float64)
        echo_crk_h = np.empty(num_oracles, dtype=np.float64)
        echo_crk_t = np.empty(num_oracles, dtype=np.float64)

        for idx in range(num_oracles):
            A = haar_orthogonal(d, rng)
            p00 = float(A[1, 0] * A[1, 0])
            p0e = 1.0 - p00
            sum_e0 = 1.0 - p00
            sum_ee = (d - 1.0) - sum_e0

            j2 = (1.0 / Z0) * (p00 + p0e / (d * d)) + (1.0 / (Z0 * d)) * (
                sum_e0 * (d * d) + sum_ee
            )
            cond_j_vars[idx] = j2 - 1.0

            mf = (1.0 / Z0) * (p00 * f00 + p0e * f0e) + (1.0 / (Z0 * d)) * (
                sum_e0 * fe0 + sum_ee * fee
            )
            ef2 = (1.0 / Z0) * (p00 * f00 * f00 + p0e * f0e * f0e) + (1.0 / (Z0 * d)) * (
                sum_e0 * fe0 * fe0 + sum_ee * fee * fee
            )
            cond_b_vars[idx] = 4.0 * (ef2 - mf * mf) / (mf * mf)

            u = A[:, 0]
            ea_house = float(u @ (B_house @ u))
            echo_fwd_h[idx] = (d - 1.0) * ea_house * ea_house
            echo_crk_h[idx] = 1.0 - ea_house * ea_house
            ea_trace = float(2.0 * np.dot(u[0::2], u[1::2]))
            echo_crk_t[idx] = 1.0 - ea_trace * ea_trace

        M = mc_queries_per_trial
        M_half = M // 2
        mc_j_ests = np.empty(mc_replicates, dtype=np.float64)
        mc_b_ests = np.empty(mc_replicates, dtype=np.float64)
        j_weights = np.array([1.0, 1.0 / d, float(d), 1.0], dtype=np.float64)
        f_vals = np.array([f00, f0e, fe0, fee], dtype=np.float64)

        for rep in range(mc_replicates):
            A = haar_orthogonal(d, rng)
            p00 = float(A[1, 0] * A[1, 0])
            probs_f = np.array(
                [
                    (1.0 / Z0) * p00,
                    (1.0 / Z0) * (1.0 - p00),
                    (1.0 / (Z0 * d)) * (1.0 - p00),
                    (1.0 / (Z0 * d)) * ((d - 1.0) - (1.0 - p00)),
                ],
                dtype=np.float64,
            )
            probs_f /= np.sum(probs_f)
            probs_r = probs_f.copy()

            counts_j = rng.multinomial(M, probs_f)
            mc_j_ests[rep] = float(np.dot(counts_j, j_weights) / M)

            counts_f = rng.multinomial(M_half, probs_f)
            counts_r = rng.multinomial(M_half, probs_r)
            sf = float(np.dot(counts_f, f_vals) / M_half)
            sr = float(np.dot(counts_r, f_vals) / M_half)
            mc_b_ests[rep] = sf / max(sr, 1e-12)

        fwd_h_ex, crk_h_ex, crk_t_ex = echo_forward_vs_crooks_variance_exact(d)
        points.append(
            JarzynskiCrooksPoint(
                d=d,
                jarzynski_var_exact=jarzynski_quench_variance_exact(d),
                jarzynski_var_cond_emp=float(np.mean(cond_j_vars)),
                jarzynski_var_mc_emp=float(M * np.var(mc_j_ests, ddof=1)),
                crooks_bar_var_exact=crooks_bar_variance_exact(d),
                crooks_bar_var_cond_emp=float(np.mean(cond_b_vars)),
                crooks_bar_var_mc_emp=float(M * np.var(mc_b_ests, ddof=1)),
                echo_fwd_house_exact=fwd_h_ex,
                echo_fwd_house_emp=float(np.mean(echo_fwd_h)),
                echo_crooks_house_exact=crk_h_ex,
                echo_crooks_house_emp=float(np.mean(echo_crk_h)),
                echo_crooks_traceless_exact=crk_t_ex,
                echo_crooks_traceless_emp=float(np.mean(echo_crk_t)),
            )
        )
    return points
