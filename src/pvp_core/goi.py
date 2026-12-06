"""Repaired Finitary Geometry of Interaction (FinGoI) and DQC1 tracial primitives.

Fixes the three pitfalls from crdtt.pdf:
1. Block-partitioned execution Ex(U, A) = U_22 + U_21 A (I - U_11 A)^{-1} U_12 where U is
   (d_int + d_ext) x (d_int + d_ext) and A acts on the d_int internal feedback port.
2. Explicit nilpotency verification on M = U_11 A (noting tr(M^k) == 0 identically for all
   nilpotent M, so signed interference lives in open boundary-to-boundary paths U_21 A M^k U_12
   or in external trace closures tr(B @ Ex(U, A))).
3. Exact DQC1 normalized trace on |0^s><0^s| (x) (I_{2^c} / 2^c), connecting Girard's II_1
   hyperfinite trace directly to CL and QCL (arXiv:2506.16324).
"""

from __future__ import annotations
import numpy as np
from .dyadic import Dyadic, DyadicMat


def exec_goi_dyadic(U: DyadicMat, A: DyadicMat, max_steps: int | None = None) -> DyadicMat:
    """Exact Schur-complement GoI execution Ex(U, A) over Z[1/sqrt(2)] under nilpotency of U_11 A.

    U has shape (d_int + d_ext, d_int + d_ext), partitioned as:
        [[U_11, U_12],
         [U_21, U_22]]
    where A has shape (d_int, d_int).
    Raises ValueError if U_11 @ A is not nilpotent within max_steps (default d_int + 1).
    """
    if U.shape[0] != U.shape[1] or A.shape[0] != A.shape[1]:
        raise ValueError("U and A must be square")
    d_int = A.shape[0]
    if U.shape[0] < d_int:
        raise ValueError("U dimension smaller than internal port A")
    if d_int == 0:
        return U

    u11 = U.block(0, d_int, 0, d_int)
    u12 = U.block(0, d_int, d_int, U.shape[1])
    u21 = U.block(d_int, U.shape[0], 0, d_int)
    u22 = U.block(d_int, U.shape[0], d_int, U.shape[1])

    m = u11 @ A
    limit = max_steps if max_steps is not None else (d_int + 1)
    resolvent = DyadicMat.eye(d_int)
    power = m
    k = 1
    while not power.is_zero():
        if k > limit:
            raise ValueError(f"Internal feedback operator U_11 @ A is not nilpotent within {limit} steps")
        resolvent = resolvent + power
        power = power @ m
        k += 1

    return u22 + (u21 @ A @ resolvent @ u12)


def exec_goi_float(U: np.ndarray, A: np.ndarray, rcond: float = 1e-12) -> np.ndarray:
    """Floating-point GoI execution Ex(U, A) = U_22 + U_21 A (I - U_11 A)^{-1} U_12
    (supports both nilpotent and contractive/non-nilpotent feedback loops with det(I - U_11 A) != 0).
    """
    d_int = A.shape[0]
    if d_int == 0:
        return U.copy()
    u11 = U[:d_int, :d_int]
    u12 = U[:d_int, d_int:]
    u21 = U[d_int:, :d_int]
    u22 = U[d_int:, d_int:]
    eye = np.eye(d_int, dtype=U.dtype)
    inv_term = np.linalg.solve(eye - u11 @ A, u12)
    return u22 + u21 @ A @ inv_term


def dqc1_trace_dyadic(U: DyadicMat, clean_qubits: int = 1) -> Dyadic:
    """Exact DQC1 Z-expectation on MSB qubit when evolving |0^s><0^s| (x) (I_{2^c} / 2^c) by orthogonal U:
        <Z_0> = (1 / 2^c) * Tr( (Z_0 (x) I) U (|0^s><0^s| (x) I_{2^c}) U^T )
    Notice for s = 1 clean qubit and c catalytic/bath qubits (total dim 2^{1+c}):
        <Z_0> = 2 * P(out_0 = 0) - 1.
    """
    dim = U.shape[0]
    if U.shape[1] != dim or (dim & (dim - 1)) != 0:
        raise ValueError("U must be 2^n x 2^n")
    n = dim.bit_length() - 1
    if clean_qubits < 1 or clean_qubits > n:
        raise ValueError("Invalid clean_qubits")
    c = n - clean_qubits
    # Columns corresponding to |0^s, tau> are indices tau in 0 .. 2^c - 1 (since clean qubits are MSBs = 0).
    # Probability of measuring MSB = 0 vs 1 summed over tau in {0,1}^c:
    # sum_{tau < 2^c} ( sum_{y < 2^{n-1}} U[y, tau]^2 - sum_{y >= 2^{n-1}} U[y, tau]^2 ) / 2^c
    half = dim >> 1
    acc = Dyadic.zero()
    for tau in range(1 << c):
        for y in range(half):
            e0 = U.entry(y, tau)
            acc = acc + (e0 * e0)
        for y in range(half, dim):
            e1 = U.entry(y, tau)
            acc = acc - (e1 * e1)
    return acc * Dyadic(1, 0, c)
