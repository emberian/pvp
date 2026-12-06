"""Catalytic space probes: quantum tree-node merging (QCL) & classical permutation limits (CL/DQC1).

Implements constructive gadgets, differential-geometric / algebraic obstructions, exact
DyadicMat witnesses over Z[1/sqrt(2)], and Z3 SMT proofs for:
  - Investigation A: Catalytic quantum tree-node merging across the nilpotency hierarchy
    (classical {I, X} -> Pauli P_1 -> real Clifford D_4 -> non-Clifford <H, T> / SU(2^b)),
    including the exact s=1, c=1 controlled-Hadamard commutator, the 1-query-per-child
    decoupling theorem, and the Hessian-rank clean-space monogamy bound.
  - Investigation B: Classical catalytic permutations S_{2^{s+c}} vs. Toffoli + H / DQC1,
    including Specht-sector diagonalization and decoupling (Z3-verified), BCKLS disjoint-
    trajectory complexity collapse (PromiseCL <= PromiseZPP <= PromiseBPP), exact Dyadic
    trace-lattice escape witnesses (Grover^m), and 2^{h/2} L1 sign blowup.
"""

from __future__ import annotations

import itertools
import math
from typing import Sequence

import numpy as np
from scipy.linalg import expm
from scipy.optimize import minimize
import z3

from .dyadic import Dyadic, DyadicMat
from .goi import dqc1_trace_dyadic


# ============================================================================
# Shared matrix helpers & catalytic restoration diagnostics
# ============================================================================

def _params_to_unitary(p: np.ndarray, dim: int) -> np.ndarray:
    """Surjective exponential parameterization of U(dim) from dim^2 real parameters."""
    M = np.zeros((dim, dim), dtype=np.complex128)
    idx = 0
    for i in range(dim):
        M[i, i] = 1j * p[idx]
        idx += 1
        for j in range(i + 1, dim):
            re, im = p[idx], p[idx + 1]
            idx += 2
            M[i, j] = re + 1j * im
            M[j, i] = -re + 1j * im
    return expm(M)


def _su2_rand(rng: np.random.Generator) -> np.ndarray:
    z = rng.normal(size=4)
    z /= np.linalg.norm(z)
    return np.array(
        [[z[0] + 1j * z[1], -z[2] + 1j * z[3]], [z[2] + 1j * z[3], z[0] - 1j * z[1]]],
        dtype=np.complex128,
    )


def _ry(theta: float) -> np.ndarray:
    c, s = math.cos(theta), math.sin(theta)
    return np.array([[c, -s], [s, c]], dtype=np.complex128)


def _swap_dyadic() -> DyadicMat:
    return DyadicMat.from_perm([0, 2, 1, 3])


def _ch_gate_dyadic() -> DyadicMat:
    """Controlled-Hadamard CH(0 -> 1) in O(4, Z[1/sqrt(2)])."""
    return DyadicMat.eye(2).direct_sum(DyadicMat.hadamard())


def _cz_gate_dyadic() -> DyadicMat:
    return DyadicMat.eye(2).direct_sum(DyadicMat.pauli_z())


def _kron_I2_batch(Us: np.ndarray) -> np.ndarray:
    I2 = np.eye(2, dtype=np.complex128)
    out = np.zeros((len(Us), 4, 4), dtype=np.complex128)
    out[:, 0:2, 0:2] = Us[:, 0:1, 0:1] * I2
    out[:, 0:2, 2:4] = Us[:, 0:1, 1:2] * I2
    out[:, 2:4, 0:2] = Us[:, 1:2, 0:1] * I2
    out[:, 2:4, 2:4] = Us[:, 1:2, 1:2] * I2
    return out


def catalytic_defect_matrix(U: np.ndarray, clean_qubits: int = 1) -> tuple[float, np.ndarray]:
    """Check Exact Catalytic Restoration on |0^s> (x) |tau> for arbitrary quantum |tau>.

    For U acting on H_S (x) H_C (dim 2^{s+c}), let M_y = (<y| x I_C) U (|0^s> x I_C).
    Exact restoration for all |tau> in H_C holds iff M_y = phi_y * I_{2^c} for every y in {0,1}^s.
    Returns (sum_y ||M_y - (Tr(M_y)/2^c) I_{2^c}||_F^2, phi_vector).
    """
    dim = U.shape[0]
    n = dim.bit_length() - 1
    if U.shape != (1 << n, 1 << n):
        raise ValueError("U must be 2^n x 2^n")
    s = clean_qubits
    c = n - s
    S = 1 << s
    C = 1 << c
    I_C = np.eye(C, dtype=U.dtype)
    V = U[:, :C]  # columns corresponding to |0^s, tau>
    phis = np.zeros(S, dtype=np.complex128)
    defect = 0.0
    for y in range(S):
        My = V[y * C : (y + 1) * C, :]
        phi_y = np.trace(My) / C
        phis[y] = phi_y
        defect += float(np.sum(np.abs(My - phi_y * I_C) ** 2))
    return defect, phis


def catalytic_defect_dyadic(U: DyadicMat, clean_qubits: int = 1) -> tuple[bool, float]:
    """Exact algebraic catalytic restoration check over Z[1/sqrt(2)].

    Returns (is_exact_scalar_blocks, float_defect_sq).
    """
    dim = U.shape[0]
    n = dim.bit_length() - 1
    if U.shape != (1 << n, 1 << n):
        raise ValueError("U must be 2^n x 2^n")
    s = clean_qubits
    c = n - s
    S = 1 << s
    C = 1 << c
    exact = True
    for y in range(S):
        My = U.block(y * C, (y + 1) * C, 0, C)
        diag0 = My.entry(0, 0)
        for i in range(C):
            for j in range(C):
                e = My.entry(i, j)
                if i == j:
                    if e != diag0:
                        exact = False
                        break
                else:
                    if not e.is_zero():
                        exact = False
                        break
            if not exact:
                break
        if not exact:
            break
    defect, _ = catalytic_defect_matrix(U.to_float(), clean_qubits=clean_qubits)
    return exact, defect


# ============================================================================
# Investigation A: Classical, Clifford, and Non-Clifford Catalytic Tree Merging
# ============================================================================

def cook_mertz_classical_and(x1: int, x2: int) -> tuple[DyadicMat, list[DyadicMat]]:
    """Exact s=1, c=2 classical Cook-Mertz catalytic AND on (y, tau_1, tau_2).

    Implements B T A T B T A T where T = Toffoli(tau_1, tau_2 -> y),
    A = X_{tau_1}^{x_1}, B = X_{tau_2}^{x_2}.
    Maps |y, tau_1, tau_2> -> |y XOR (x_1 AND x_2), tau_1, tau_2> with phase +1,
    restoring arbitrary quantum catalysts |tau> in C^4 identically.
    Returns (final_matrix, list_of_8_prefix_matrices).
    """
    if x1 not in (0, 1) or x2 not in (0, 1):
        raise ValueError("x1, x2 must be bits in {0, 1}")
    I8 = DyadicMat.eye(8)
    T_cm = DyadicMat.embed_gate(DyadicMat.toffoli(), 3, [1, 2, 0])
    A = DyadicMat.embed_gate(DyadicMat.pauli_x(), 3, [1]) if x1 else I8
    B = DyadicMat.embed_gate(DyadicMat.pauli_x(), 3, [2]) if x2 else I8
    steps = [T_cm, A, T_cm, B, T_cm, A, T_cm, B]
    P = I8
    prefixes: list[DyadicMat] = []
    for G in steps:
        P = G @ P
        prefixes.append(P)
    return P, prefixes


def cook_mertz_operator_test(U1: DyadicMat, U2: DyadicMat) -> DyadicMat:
    """Apply the s=1, c=2 Cook-Mertz template B^T T A^T T B T A T to arbitrary 1-qubit orthogonal U1, U2.

    Restores |tau> exactly for all Pauli operators {I, X, Z, XZ} (since Z commutes with
    Toffoli controls and X shifts controls deterministically), but shatters immediately
    when U1 or U2 introduces superposition in the control basis (e.g., U1 = H).
    """
    T_cm = DyadicMat.embed_gate(DyadicMat.toffoli(), 3, [1, 2, 0])
    A = DyadicMat.embed_gate(U1, 3, [1])
    B = DyadicMat.embed_gate(U2, 3, [2])
    return B.T @ T_cm @ A.T @ T_cm @ B @ T_cm @ A @ T_cm


def verify_s4_affine_impossibility() -> dict[str, object]:
    """Exhaustively prove S_4 = AGL(2, F_2): every 2-bit classical permutation is affine over F_2.

    Consequence: on s=1 clean + c=1 catalytic classical bits, ANY finite circuit calling
    U_1 = X^{x_1}, U_2 = X^{x_2} interleaved with fixed W_k in S_4 yields an F_2-affine
    function of (y, tau, x_1, x_2), so quadratic AND(x_1, x_2) is strictly impossible.
    """
    gl2_f2 = []
    for a, b, c, d in itertools.product((0, 1), repeat=4):
        if (a * d ^ b * c) == 1:
            gl2_f2.append(((a, b), (c, d)))
    assert len(gl2_f2) == 6

    affine_perms: set[tuple[int, int, int, int]] = set()
    for (a, b), (c, d) in gl2_f2:
        for t0, t1 in itertools.product((0, 1), repeat=2):
            img = []
            for idx in range(4):
                v0, v1 = (idx >> 1) & 1, idx & 1
                w0 = (a * v0) ^ (b * v1) ^ t0
                w1 = (c * v0) ^ (d * v1) ^ t1
                img.append((w0 << 1) | w1)
            affine_perms.add(tuple(img))

    all_s4 = set(itertools.permutations(range(4)))
    return {
        "order_S4": len(all_s4),
        "order_AGL2_F2": len(affine_perms),
        "S4_equals_AGL2_F2": affine_perms == all_s4,
    }


def barrington_s1_c0_and(x1: int, x2: int) -> tuple[np.ndarray, np.ndarray]:
    """Zero-catalyst (s=1, c=0) 1-wire Barrington commutators computing AND up to phase.

    Because det(C) = const * (-1)^{n_1 x_1 + n_2 x_2} cannot match det(X^{x_1 x_2}) = (-1)^{x_1 x_2},
    exact phase-free X^{x_1 x_2} is impossible at s=1, c=0; however, sequential 1-wire
    commutators achieve (i X)^{x_1 x_2} in SU(2) and R_y(-pi/2)^{x_1 x_2} in O(2).
    Returns (U_su2, U_o2).
    """
    I2 = np.eye(2, dtype=np.complex128)
    X = np.array([[0, 1], [1, 0]], dtype=np.complex128)
    H = np.array([[1, 1], [1, -1]], dtype=np.complex128) / math.sqrt(2.0)
    T = np.diag([1.0, np.exp(1j * math.pi / 4.0)])

    u1 = X if x1 else I2
    u2 = X if x2 else I2

    # SU(2): H [u1, T u2 T^dag] H = (i X)^{x1 x2}
    h_su2 = T @ u2 @ T.conj().T
    U_su2 = H @ (u1 @ h_su2 @ u1.conj().T @ h_su2.conj().T) @ H

    # Real O(2): [u1, R_y(pi/8) u2 R_y(-pi/8)] = R_y(-pi/2)^{x1 x2}
    R = _ry(math.pi / 8.0)
    h_o2 = R @ u2 @ R.T
    U_o2 = u1 @ h_o2 @ u1.T @ h_o2.T
    return U_su2, U_o2


def ch_commutator_s1_c1(U1: DyadicMat, U2: DyadicMat) -> DyadicMat:
    """Exact s=1, c=1 real-orthogonal catalytic commutator in O(4, Z[1/sqrt(2)]).

    Uses W = (H x I) @ CH(0 -> 1) @ (H x I) = |+><+| x I + |-><-| x H.
    Computes C(U1, U2) = [I x U1, W (I x U2) W^T]:
      - On U1 = X^{x1}, U2 = X^{x2}: yields EXACT X^{x1 x2} (x) I_2 (phase +1, restoring every |tau> in C^2!),
        beating both classical s=1, c=1 (S_4 affine barrier) and quantum s=1, c=0 (det barrier).
      - On all real Paulis {I, X, Z, XZ}: restores |tau> identically (2-step nilpotency of Pauli group).
      - On Clifford H or non-Clifford gates: shatters catalytic restoration immediately.
    """
    H0 = DyadicMat.embed_gate(DyadicMat.hadamard(), 2, [0])
    W = H0 @ _ch_gate_dyadic() @ H0
    A = DyadicMat.embed_gate(U1, 2, [1])
    B = W @ DyadicMat.embed_gate(U2, 2, [1]) @ W.T
    return A @ B @ A.T @ B.T


def ch_commutator_s1_c1_complex(U1: np.ndarray, U2: np.ndarray) -> np.ndarray:
    """Complex-matrix version of ch_commutator_s1_c1 (for testing Y, T, SU(2), etc.)."""
    I2 = np.eye(2, dtype=np.complex128)
    H = np.array([[1, 1], [1, -1]], dtype=np.complex128) / math.sqrt(2.0)
    H0 = np.kron(H, I2)
    CH = np.block([[I2, np.zeros((2, 2))], [np.zeros((2, 2)), H]])
    W = H0 @ CH @ H0
    A = np.kron(I2, U1)
    B = W @ np.kron(I2, U2) @ W.conj().T
    return A @ B @ A.conj().T @ B.conj().T


def recursive_ch_and_tree(bits: Sequence[int]) -> DyadicMat:
    """Evaluate a complete binary AND tree of 2^h classical bits in exact s=1, c=1 (2 qubits total!).

    Returns X^{AND(bits)} (x) I_2 in O(4, Z[1/sqrt(2)]), independent of tree height h.
    """
    n = len(bits)
    if n < 1 or (n & (n - 1)) != 0:
        raise ValueError("len(bits) must be a power of 2")
    if n == 1:
        g = DyadicMat.pauli_x() if bits[0] else DyadicMat.eye(2)
        return DyadicMat.embed_gate(g, 2, [0])

    # Recursive call returns U_child = X^{val} (x) I_2; swap to I_2 (x) X^{val} for catalyst wire.
    half = n // 2
    U_left = recursive_ch_and_tree(bits[:half])
    U_right = recursive_ch_and_tree(bits[half:])
    SWAP = _swap_dyadic()
    H0 = DyadicMat.embed_gate(DyadicMat.hadamard(), 2, [0])
    W = H0 @ _ch_gate_dyadic() @ H0
    A = SWAP @ U_left @ SWAP
    B = W @ (SWAP @ U_right @ SWAP) @ W.T
    return A @ B @ A.T @ B.T


def clifford_pauli_frame_gadgets() -> dict[str, bool]:
    """Verify exact Clifford stabilizer / Pauli-frame extraction through catalytic registers."""
    I2 = DyadicMat.eye(2)
    X = DyadicMat.pauli_x()
    Z = DyadicMat.pauli_z()
    CNOT_10 = DyadicMat.embed_gate(DyadicMat.cnot(), 2, [1, 0])  # control=tau(1), target=y(0)
    CZ_10 = _cz_gate_dyadic()

    X_tau = DyadicMat.embed_gate(X, 2, [1])
    Z_tau = DyadicMat.embed_gate(Z, 2, [1])
    X_y = DyadicMat.embed_gate(X, 2, [0])
    Z_y = DyadicMat.embed_gate(Z, 2, [0])

    # [CNOT(tau -> y), X_tau] = X_y (x) I_tau
    c1 = CNOT_10 @ X_tau @ CNOT_10.T @ X_tau.T
    # [CZ(tau, y), X_tau] = Z_y (x) I_tau
    c2 = CZ_10 @ X_tau @ CZ_10.T @ X_tau.T
    # [CNOT(y -> tau), Z_tau] = Z_y (x) I_tau
    CNOT_01 = DyadicMat.cnot()
    c3 = CNOT_01 @ Z_tau @ CNOT_01.T @ Z_tau.T

    # Check Cook-Mertz restores all 16 real Pauli pairs {I, X, Z, XZ}^2
    real_paulis = [I2, X, Z, X @ Z]
    cm_pauli_ok = all(
        catalytic_defect_dyadic(cook_mertz_operator_test(u1, u2), clean_qubits=1)[0]
        for u1 in real_paulis
        for u2 in real_paulis
    )
    # Check Cook-Mertz breaks on Hadamard (even though H is Clifford!)
    cm_h_exact, cm_h_def = catalytic_defect_dyadic(
        cook_mertz_operator_test(DyadicMat.hadamard(), X), clean_qubits=1
    )

    return {
        "cnot_extracts_X": c1 == X_y,
        "cz_extracts_Z": c2 == Z_y,
        "cnot_extracts_Z_kickback": c3 == Z_y,
        "cook_mertz_restores_all_real_paulis": cm_pauli_ok,
        "cook_mertz_breaks_on_hadamard": (not cm_h_exact) and (cm_h_def > 0.5),
    }


def real_clifford_d4_elements() -> list[DyadicMat]:
    """The 8-element real 1-qubit Clifford group D_4 = <H, X, Z> (modulo sign, order 8)."""
    I2 = DyadicMat.eye(2)
    X = DyadicMat.pauli_x()
    Z = DyadicMat.pauli_z()
    H = DyadicMat.hadamard()
    return [I2, X, Z, X @ Z, H, H @ X, H @ Z, H @ X @ Z]


def d4_clifford_commutator_detector(U1: DyadicMat, U2: DyadicMat) -> DyadicMat:
    """Exact s=1, c=1 pure-Clifford q=8 catalytic commutator [[I x U1, I x U2], W_CX].

    Here W_CX = (H x I) @ CNOT(0 -> 1) @ (H x I) = |+><+| x I + |-><-| x X is pure Clifford.
    Because D_4 = <H, X, Z> is 3-step nilpotent ([[D_4, D_4], D_4] = {+I, -I}), this circuit
    restores arbitrary quantum catalysts |tau> in C^2 identically across ALL 64 pairs in D_4^2,
    flipping the clean qubit iff [U1, U2] is non-scalar (24/64 pairs), and shatters on non-Clifford T.
    """
    H0 = DyadicMat.embed_gate(DyadicMat.hadamard(), 2, [0])
    W_cx = H0 @ DyadicMat.cnot() @ H0
    A = DyadicMat.embed_gate(U1, 2, [1])
    B = DyadicMat.embed_gate(U2, 2, [1])
    C12 = A @ B @ A.T @ B.T
    return C12 @ W_cx @ C12.T @ W_cx.T


def d4_clifford_commutator_detector_complex(U1: np.ndarray, U2: np.ndarray) -> np.ndarray:
    """Complex-matrix version of d4_clifford_commutator_detector (to verify breakdown on T / SU(2))."""
    I2 = np.eye(2, dtype=np.complex128)
    H = np.array([[1, 1], [1, -1]], dtype=np.complex128) / math.sqrt(2.0)
    H0 = np.kron(H, I2)
    CNOT = np.array([[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 0, 1], [0, 0, 1, 0]], dtype=np.complex128)
    W_cx = H0 @ CNOT @ H0
    A = np.kron(I2, U1)
    B = np.kron(I2, U2)
    C12 = A @ B @ A.conj().T @ B.conj().T
    return C12 @ W_cx @ C12.conj().T @ W_cx.conj().T


# ============================================================================
# Investigation A: Hessian-Rank Monogamy Bound, Clean Upper Bounds & Numerical Probes
# ============================================================================

def _lie_basis(dim: int, real_subgroup: bool = False) -> list[np.ndarray]:
    """Real basis for su(dim) (or so(dim) when real_subgroup=True)."""
    basis: list[np.ndarray] = []
    for i in range(dim):
        for j in range(i + 1, dim):
            M = np.zeros((dim, dim), dtype=np.complex128)
            M[i, j] = 1.0
            M[j, i] = -1.0
            basis.append(M)
            if not real_subgroup:
                M2 = np.zeros((dim, dim), dtype=np.complex128)
                M2[i, j] = 1j
                M2[j, i] = 1j
                basis.append(M2)
    if not real_subgroup:
        for i in range(dim - 1):
            M = np.zeros((dim, dim), dtype=np.complex128)
            M[i, i] = 1j
            M[dim - 1, dim - 1] = -1j
            basis.append(M)
    return basis


def _numerical_hessian_rank(eval_fn, total_dim: int, eps: float = 1e-4, tol: float = 1e-5) -> int:
    Hmat = np.zeros((total_dim, total_dim), dtype=np.float64)
    f0 = eval_fn(np.zeros(total_dim))
    for i in range(total_dim):
        ei = np.zeros(total_dim)
        ei[i] = eps
        Hmat[i, i] = (eval_fn(ei) - 2.0 * f0 + eval_fn(-ei)) / (eps**2)
        for j in range(i + 1, total_dim):
            ej = np.zeros(total_dim)
            ej[j] = eps
            val = (eval_fn(ei + ej) - eval_fn(ei - ej) - eval_fn(-ei + ej) + eval_fn(-ei - ej)) / (
                4.0 * eps**2
            )
            Hmat[i, j] = Hmat[j, i] = val
    sv = np.linalg.svd(Hmat, compute_uv=False)
    return int(np.sum(sv > tol))


def hessian_rank_f_or(d: int, b: int, real_subgroup: bool = False) -> tuple[int, int]:
    """Compute numerical and theoretical real Hessian rank of F_OR at (I, ..., I).

    F_OR(U_1, ..., U_d) = 1 - prod_{j=1}^d |<0^b | U_j | 0^b>|^2.
    Theoretical real Hessian rank:
      - On SU(2^b)^d: 2 * d * (2^b - 1)
      - On SO(2^b)^d: d * (2^b - 1)
    By the Hessian-Rank Monogamy Theorem, any exact quantum catalytic circuit with rank-r
    clean readout projector satisfies 2*r >= rank_R(H) (complex) or r >= rank_R(H) (real O(2^{s+c})),
    independent of catalyst size c and query count q.
    """
    dim = 1 << b
    basis = _lie_basis(dim, real_subgroup=real_subgroup)
    m = len(basis)

    def eval_f(vec: np.ndarray) -> float:
        prod = 1.0
        for j in range(d):
            A = sum(vec[j * m + k] * basis[k] for k in range(m))
            U = expm(A)
            prod *= abs(U[0, 0]) ** 2
        return 1.0 - prod

    num_rank = _numerical_hessian_rank(eval_f, d * m)
    thy_rank = d * (dim - 1) * (1 if real_subgroup else 2)
    return num_rank, thy_rank


def hessian_rank_f_overlap(b: int = 1, real_subgroup: bool = False) -> tuple[int, int]:
    """Compute real Hessian rank of sequential 1-wire overlap F_overlap = 1 - |<0^b|U_1^dag U_2|0^b>|^2.

    At (I, I), F_overlap = ||delta_1 - delta_2||^2 + O(delta^4) depends only on the difference
    delta_1 - delta_2, giving rank 2*(2^b - 1) (half of F_OR's 4*(2^b - 1)!).
    For b=1: rank = 2 <= 2^1, allowing s=1, c=0 (U_1^dag U_2 |0>), sharply separating sequential
    1-wire composition from tree-fan-in fusion F_OR (rank = 4 > 2^1, forcing s >= 2).
    """
    dim = 1 << b
    basis = _lie_basis(dim, real_subgroup=real_subgroup)
    m = len(basis)

    def eval_f(vec: np.ndarray) -> float:
        A1 = sum(vec[k] * basis[k] for k in range(m))
        A2 = sum(vec[m + k] * basis[k] for k in range(m))
        U1 = expm(A1)
        U2 = expm(A2)
        ov = np.vdot(U1[:, 0], U2[:, 0])
        return 1.0 - abs(ov) ** 2

    num_rank = _numerical_hessian_rank(eval_f, 2 * m)
    thy_rank = (dim - 1) * (1 if real_subgroup else 2)
    return num_rank, thy_rank


def clean_f_or_tree_circuit(U_list: Sequence[np.ndarray]) -> float:
    """Zero-catalyst (c=0) constructive upper bound computing F_OR(U_1, ..., U_d) in s = ceil(log2 d) + 1 clean qubits.

    For d = 2^h single-qubit unitaries U_j in U(2), uses s = h + 1 clean qubits (dim 2^{h+1}):
      - Surviving branch sits on |0, 0^h> (index 0)
      - Failure branch of child j (0 <= j < d) parks on |1, j> (index d + j)
      - Each step applies U_j on the 2D subspace span{|0, 0^h>, |1, j>}
    Measuring the MSB flag qubit yields P(flag = 1) = 1 - prod_j |<0|U_j|0>|^2 EXACTLY,
    matching the Hessian-rank lower bound s >= h + 1 to the exact single qubit!
    """
    d = len(U_list)
    if d < 1:
        raise ValueError("Need at least one unitary")
    h = max(1, (d - 1).bit_length())
    half = 1 << h  # 2^{s-1} >= d
    state = np.zeros(2 * half, dtype=np.complex128)
    state[0] = 1.0
    for j, U in enumerate(U_list):
        a0 = state[0]
        a1 = state[half + j]
        state[0] = U[0, 0] * a0 + U[0, 1] * a1
        state[half + j] = U[1, 0] * a0 + U[1, 1] * a1
    return float(np.sum(np.abs(state[half:]) ** 2))


def clean_f_or_two_bqubit_circuit(U1: np.ndarray, U2: np.ndarray) -> tuple[float, float]:
    """Zero-catalyst (c=0) tight upper bounds for F_OR(U1, U2) on two b-qubit unitaries U1, U2 in U(2^b).

    - Using s = b + 1 clean qubits (|flag> |work>): amplitude on |1, 0^b> is u_0 * v_0, so the
      rank-(2^{b+1} - 1) projector I - |1, 0^b><1, 0^b| gives F_OR exactly.
    - Using s = b + 2 clean qubits (|out> |flag> |work>): flipping |out> on (flag=1 AND work=0^b)
      and inverting out gives single-qubit readout P(out = 1) = F_OR exactly.
    Returns (p_s_eq_b_plus_1, p_s_eq_b_plus_2).
    """
    N = U1.shape[0]
    # s = b + 1 register: |0, work> (indices 0..N-1), |1, work> (indices N..2N-1)
    st = np.zeros(2 * N, dtype=np.complex128)
    st[:N] = U1[:, 0]
    # Flip flag from 0 -> 1 controlled on work == 0^b: swaps |0, 0> <-> |1, 0>
    st[0], st[N] = st[N], st[0]
    # Apply U2 to work controlled on flag == 1:
    st[N:] = U2 @ st[N:]
    p_full_reg = float(1.0 - abs(st[N]) ** 2)

    # s = b + 2 register: |out=0> copy holds |1, 0^b> only; |out=1> copy holds all other 2N-1 amplitudes
    st2 = np.zeros(4 * N, dtype=np.complex128)
    st2[0 : 2 * N] = st
    # Swap out bit (0 <-> 1) on every basis state EXCEPT |flag=1, work=0^b> (index N)
    for idx in range(2 * N):
        if idx != N:
            st2[2 * N + idx] = st2[idx]
            st2[idx] = 0.0
    p_single_qubit = float(np.sum(np.abs(st2[2 * N :]) ** 2))
    return p_full_reg, p_single_qubit


def miracle_so2_complex_state(t1: float, t2: float) -> np.ndarray:
    """Explicit degree-(1,1) complex unit state on SO(2) x SO(2) with |phi_1|^2 = sin^2(t1) sin^2(t2).

    Demonstrates why complex Hessian bound 2^1 >= 2 permits s=1 algebraically on abelian SO(2)^2,
    whereas real O(2^{1+c}) circuits face 2^0 < 2 (and algebraic square obstruction on 1 - sin^4 t).
    """
    return np.array(
        [math.cos(t2) - 1j * math.cos(t1) * math.sin(t2), math.sin(t1) * math.sin(t2)],
        dtype=np.complex128,
    )


def verify_q2_decoupling_numerically(group: str = "SU2", seed: int = 42) -> tuple[float, float]:
    """Numerically verify Theorem A1 (1-Query-Per-Child Exact Catalytic Decoupling) on s=1, c=1, q=2.

    Attempts to maximize true wire0-wire1 entanglement (0 on both I and SWAP) while enforcing
    exact catalytic restoration across 16 pairs (U1, U2) from Pauli or SU(2).
    Theorem A1 proves every exact solution decouples (true_ent == 0).
    Returns (cat_loss, max_true_entanglement).
    """
    I2 = np.eye(2, dtype=np.complex128)
    X = np.array([[0, 1], [1, 0]], dtype=np.complex128)
    Y = np.array([[0, -1j], [1j, 0]], dtype=np.complex128)
    Z = np.array([[1, 0], [0, -1]], dtype=np.complex128)
    rng = np.random.default_rng(seed)

    if group == "Pauli":
        pairs = [(a, b) for a in (I2, X, Y, Z) for b in (I2, X, Y, Z)]
    elif group == "SU2":
        pool = [_su2_rand(rng) for _ in range(4)]
        pairs = [(a, b) for a in pool for b in pool]
    else:
        raise ValueError(f"Unknown group {group}")

    TAU_PROBES = np.array([[1, 0], [0, 1], [1, 1], [1, 1j]], dtype=np.complex128)
    TAU_PROBES[2] /= math.sqrt(2.0)
    TAU_PROBES[3] /= math.sqrt(2.0)

    E1 = _kron_I2_batch(np.array([p[0] for p in pairs]))
    E2 = _kron_I2_batch(np.array([p[1] for p in pairs]))
    N = len(pairs)

    def eval_q2(p: np.ndarray) -> tuple[float, float]:
        W0 = _params_to_unitary(p[0:16], 4)
        W1 = _params_to_unitary(p[16:32], 4)
        W2 = _params_to_unitary(p[32:48], 4)
        V0 = np.broadcast_to(W0[:, :2], (N, 4, 2))
        V1 = W1 @ (E1 @ V0)
        V2 = W2 @ (E2 @ V1)

        def bent(Vb: np.ndarray) -> float:
            st = np.einsum("nij,kj->nik", Vb, TAU_PROBES)
            return float(0.5 * np.mean(4.0 * np.abs(st[:, 0, :] * st[:, 3, :] - st[:, 1, :] * st[:, 2, :]) ** 2))

        ent = max(bent(V0), bent(V1))
        M0, M1 = V2[:, :2, :], V2[:, 2:, :]
        phi0 = 0.5 * (M0[:, 0, 0] + M0[:, 1, 1])[:, None, None]
        phi1 = 0.5 * (M1[:, 0, 0] + M1[:, 1, 1])[:, None, None]
        cat_loss = float(
            np.mean(np.sum(np.abs(M0 - phi0 * I2) ** 2 + np.abs(M1 - phi1 * I2) ** 2, axis=(1, 2)))
        )
        return cat_loss, ent

    p0 = rng.normal(0, 0.8, size=48)
    r1 = minimize(lambda p: 1e4 * eval_q2(p)[0] - 0.1 * eval_q2(p)[1], p0, method="BFGS", options={"maxiter": 180})
    r2 = minimize(lambda p: eval_q2(p)[0], r1.x, method="BFGS", options={"maxiter": 250})
    return eval_q2(r2.x)


# ============================================================================
# Investigation B: Classical Catalytic Permutations, Specht Sectors & DQC1
# ============================================================================

def specht_sector_report(U: DyadicMat, clean_qubits: int = 1) -> dict[str, object]:
    """Compare uniform-catalyst sector A_0 vs. Specht zero-sum sector A_W under DQC1 readout.

    For U on H_S (x) H_C (S = 2^s, C = 2^c), decomposes rho_0 = |0^s><0^s| (x) I_C / C into:
      - A_0 = |0^s><0^s| (x) |u_C><u_C|   (trivial catalyst sector, dim 1)
      - A_W = |0^s><0^s| (x) (I_C - |u_C><u_C|)  (Specht zero-sum sector, dim C - 1)
    For EVERY classical permutation P in S_{2^{s+c}}, P^T (Z_0 x I) P is diagonal, forcing
    Tr(O P A_0 P^T) == Tr(O P A_W P^T)/(C - 1) == dqc1_trace(P), zero off-diagonal norm,
    L1 row norm = 1, and sde = 0. Hadamard interference breaks all four simultaneously.
    """
    dim = U.shape[0]
    n = dim.bit_length() - 1
    s = clean_qubits
    c = n - s
    S = 1 << s
    C = 1 << c

    tr_exact = dqc1_trace_dyadic(U, clean_qubits=s)
    Uf = U.to_float()
    uC = np.ones(C, dtype=np.float64) / math.sqrt(C)
    Pi_uC = np.outer(uC, uC)
    Pi_WC = np.eye(C, dtype=np.float64) - Pi_uC
    proj_clean0 = np.zeros((S, S), dtype=np.float64)
    proj_clean0[0, 0] = 1.0
    A0 = np.kron(proj_clean0, Pi_uC)
    AW = np.kron(proj_clean0, Pi_WC)

    z0_diag = np.array([1.0 if i < (dim >> 1) else -1.0 for i in range(dim)], dtype=np.float64)
    O = np.diag(z0_diag)

    tr_A0 = float(np.trace(O @ Uf @ A0 @ Uf.T))
    tr_AW_avg = float(np.trace(O @ Uf @ AW @ Uf.T)) / (C - 1) if C > 1 else tr_A0
    M = Uf.T @ O @ Uf
    offdiag_norm = float(np.linalg.norm(M - np.diag(np.diag(M))))
    return {
        "dqc1_trace_exact": tr_exact,
        "dqc1_trace_float": tr_exact.to_float(),
        "uniform_sector_A0": tr_A0,
        "specht_sector_AW_avg": tr_AW_avg,
        "sector_split": abs(tr_A0 - tr_AW_avg),
        "heisenberg_offdiag_norm": offdiag_norm,
        "l1_row_norm": U.l1_row_norm(),
        "sde": U.sde(),
        "is_classical_perm": U.is_classical_subperm(),
    }


def cook_mertz_specht_leakage_trajectory(x1: int, x2: int) -> list[float]:
    """Track ||Pi_{W_C} P_k |0, u_C>|| across all 8 steps of Cook-Mertz s=1, c=2.

    Demonstrates that classical catalytic permutations freely traverse the zero-sum Specht
    sector R^2 (x) W_C mid-computation while returning strictly to 0.0 leakage at restoration.
    """
    _, prefixes = cook_mertz_classical_and(x1, x2)
    uC = np.ones(4, dtype=np.float64) / 2.0
    Pi_WC = np.eye(4, dtype=np.float64) - np.outer(uC, uC)
    Pi_specht = np.kron(np.eye(2, dtype=np.float64), Pi_WC)
    v0 = np.kron(np.array([1.0, 0.0]), uC)
    return [float(np.linalg.norm(Pi_specht @ (Pk.to_float() @ v0))) for Pk in prefixes]


def z3_prove_specht_decoupling(c: int) -> str:
    """Z3 SMT proof over ALL P in S_{2^{1+c}} that catalytic output invariance kills Specht coupling.

    Proves UNSAT for the existence of ANY P in S_{2^{1+c}} with bit_0(P(0, tau)) constant in tau
    and ANY zero-sum Specht vector w in Z^{2^c} (sum w = 0) satisfying <0, u_C | P^T O P | 0, w> != 0.
    """
    C = 1 << c
    N = 2 * C
    solver = z3.Solver()
    perm = [z3.Int(f"p_{i}") for i in range(N)]
    for i in range(N):
        solver.add(perm[i] >= 0, perm[i] < N)
    solver.add(z3.Distinct(perm))
    d = [z3.If(perm[t] < C, 1, -1) for t in range(C)]
    for t in range(1, C):
        solver.add(d[t] == d[0])
    w = [z3.Int(f"w_{t}") for t in range(C)]
    solver.add(z3.Sum(w) == 0)
    solver.add(z3.Sum([d[t] * w[t] for t in range(C)]) != 0)
    return str(solver.check())


def z3_prove_nonrestoring_sector_identity(c: int) -> str:
    """Z3 SMT proof over ALL P in S_{2^{1+c}} (without restoration!) that A_0 == A_W/(C-1) == dqc1_trace.

    Proves UNSAT for ANY permutation P in S_{2^{1+c}} violating:
      C * Tr(O P A_0 P^T) == sum_tau d_tau  AND  C * Tr(O P A_W P^T) == (C - 1) * sum_tau d_tau.
    """
    C = 1 << c
    N = 2 * C
    solver = z3.Solver()
    perm = [z3.Int(f"p_{i}") for i in range(N)]
    for i in range(N):
        solver.add(perm[i] >= 0, perm[i] < N)
    solver.add(z3.Distinct(perm))
    d = [z3.If(perm[t] < C, 1, -1) for t in range(C)]
    tr_a0_scaled = z3.Sum([z3.If(perm[t1] == perm[t2], d[t1], 0) for t1 in range(C) for t2 in range(C)])
    tr_tot_scaled = z3.Sum(d)
    tr_aw_scaled = C * tr_tot_scaled - tr_a0_scaled
    solver.add(z3.Or(tr_a0_scaled != tr_tot_scaled, tr_aw_scaled != (C - 1) * tr_tot_scaled))
    return str(solver.check())


def grover_trace_escape_witnesses(max_power: int = 4) -> list[dict[str, object]]:
    """Construct 3-qubit (s=1, c=2) Toffoli+H Grover iterates escaping the classical S_8 trace lattice.

    Every classical permutation P in S_8 has dqc1_trace(P) in (1/2) Z (exponent k <= c - 1 = 1).
    Grover^m on s=1, c=2 yields exact traces 1/2, 5/8, 25/32, 65/128 (k = 2m - 1), escaping S_8
    at m = 2 and escaping S_{2^{1+c}} for any fixed c at m > c/2.
    """
    H = DyadicMat.hadamard()
    H_all = (
        DyadicMat.embed_gate(H, 3, [0])
        @ DyadicMat.embed_gate(H, 3, [1])
        @ DyadicMat.embed_gate(H, 3, [2])
    )
    T012 = DyadicMat.embed_gate(DyadicMat.toffoli(), 3, [0, 1, 2])
    H2 = DyadicMat.embed_gate(H, 3, [2])
    CCZ = H2 @ T012 @ H2
    G = H_all @ CCZ @ H_all @ CCZ

    results: list[dict[str, object]] = []
    U = DyadicMat.eye(8)
    for m in range(1, max_power + 1):
        U = G @ U
        tr = dqc1_trace_dyadic(U, clean_qubits=1)
        results.append(
            {
                "power": m,
                "trace": tr,
                "trace_float": tr.to_float(),
                "denominator_k": tr.k,
                "escapes_S8_lattice": tr.k > 1,
                "sde": U.sde(),
                "l1_row_norm": U.l1_row_norm(),
            }
        )
    return results


def hadamard_l1_sign_blowup(max_h: int = 4) -> list[dict[str, object]]:
    """Verify exact 2^{h/2} L1 row-norm & sde=h blowup for H^{otimes h} vs. L1=1, sde=0 for Toffoli."""
    H = DyadicMat.hadamard()
    rows: list[dict[str, object]] = []
    U = DyadicMat.eye(1)
    for h in range(1, max_h + 1):
        U = U.kron(H)
        rows.append(
            {
                "h": h,
                "l1_row_norm": U.l1_row_norm(),
                "expected_2_pow_h_over_2": 2.0 ** (h / 2.0),
                "sde": U.sde(),
            }
        )
    return rows


def verify_bckls_disjoint_trajectories(
    prefixes: Sequence[DyadicMat], clean_qubits: int = 1
) -> dict[str, object]:
    """Verify BCKLS disjoint-trajectory property across all 2^c catalytic initializations.

    For any reversible catalytic circuit prefix sequence P_1, ..., P_T in S_{2^{s+c}},
    at every step t the 2^c states P_t |0^s, tau> (tau in {0,1}^c) are pairwise distinct.
    More generally, in a deterministic catalytic machine with halting time T(tau) that
    restores distinct endpoints (f(x), tau), the entire halting trajectories are pairwise
    vertex-disjoint across the 2^{s+c} configurations, forcing E_tau[T(tau)] <= 2^s
    (PromiseCL <= PromiseZPP <= PromiseBPP).
    """
    dim = prefixes[0].shape[0]
    n = dim.bit_length() - 1
    c = n - clean_qubits
    C = 1 << c
    all_disjoint = True
    for Pk in prefixes:
        if not Pk.is_classical_subperm():
            raise ValueError("Expected classical permutation matrix")
        images = set()
        for tau in range(C):
            col = Pk.A[:, tau]
            nz = [r for r in range(dim) if int(col[r]) == 1]
            if len(nz) != 1:
                all_disjoint = False
                break
            images.add(nz[0])
        if len(images) != C:
            all_disjoint = False
            break
    return {
        "clean_qubits": clean_qubits,
        "catalytic_qubits": c,
        "num_catalytic_states": C,
        "all_steps_injective_disjoint": all_disjoint,
        "bckls_expected_time_upper_bound": 1 << clean_qubits,
    }


def monte_carlo_dqc1_toffoli_estimator(
    P: DyadicMat, clean_qubits: int = 1, num_samples: int = 400, seed: int = 0
) -> dict[str, float]:
    """Simulate BPP DQC1_Toffoli trace estimation by sampling random tau in {0,1}^c.

    Because P is a classical permutation (zero branching, L1=1, zero sign problem),
    each random sample tau yields a bounded {-1, +1} outcome with Var <= 1.
    """
    if not P.is_classical_subperm():
        raise ValueError("P must be a classical permutation")
    dim = P.shape[0]
    half = dim >> 1
    n = dim.bit_length() - 1
    c = n - clean_qubits
    C = 1 << c
    perm_img = [int(np.argmax(P.A[:, tau])) for tau in range(C)]
    rng = np.random.default_rng(seed)
    taus = rng.integers(0, C, size=num_samples)
    vals = np.array([1.0 if perm_img[t] < half else -1.0 for t in taus], dtype=np.float64)
    exact = dqc1_trace_dyadic(P, clean_qubits=clean_qubits).to_float()
    est = float(np.mean(vals))
    var = float(np.var(vals))
    return {
        "exact_trace": exact,
        "mc_estimate": est,
        "abs_error": abs(est - exact),
        "sample_variance": var,
    }
