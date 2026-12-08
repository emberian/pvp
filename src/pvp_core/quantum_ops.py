"""Shared small-qubit quantum operators and single-qubit Clifford frame minimizers."""

from __future__ import annotations

import itertools
import math
from typing import Sequence

import numpy as np


_I2 = np.eye(2, dtype=np.complex128)
_H2 = np.array([[1.0, 1.0], [1.0, -1.0]], dtype=np.complex128) / math.sqrt(2.0)
_S2 = np.diag([1.0 + 0j, 1.0j])

# Exact 3-element coset quotient Mon_1 \ Cl_1(2): {I (Z), H (X), H S^dag (Y)}.
LOCAL_CLIFFORD_COSET_REPS: tuple[np.ndarray, np.ndarray, np.ndarray] = (
    _I2,
    _H2,
    _H2 @ _S2.conj().T,
)
LOCAL_CLIFFORD_BASIS_NAMES: tuple[str, str, str] = ("Z", "X", "Y")
LOCAL_CLIFFORD_FRAME_NAMES: tuple[str, str, str] = ("I", "H", "HS^dag")


def kron_all(mats: Sequence[np.ndarray]) -> np.ndarray:
    """Kronecker product of a non-empty sequence of matrices."""
    if not mats:
        raise ValueError("mats must be non-empty")
    out = mats[0]
    for m in mats[1:]:
        out = np.kron(out, m)
    return out


def local_clifford_min_branching(
    U: np.ndarray,
    *,
    mode: str = "bilateral",
    exact: bool = True,
    restarts: int = 16,
    seed: int = 0,
) -> tuple[float, tuple[int, ...], tuple[int, ...]]:
    """Minimize l1-row-norm branching excess || . ||_{inf->inf} - 1 over local single-qubit Cliffords.

    Because ||M A||_{inf->inf} == ||A M||_{inf->inf} == ||A||_{inf->inf} for every monomial
    unitary M in Mon_1^{otimes n}, the quotient Mon_1 \\ Cl_1(2) has size 24 / 8 = 3,
    represented by F_1 = {I, H, H S^dag}.

    Modes:
      - mode="bilateral": minimizes ||C_L U C_R^dag||_{inf->inf} - 1 over F_1^{otimes n} x F_1^{otimes n}
        (exact exhaustive 3^n x 3^n search when exact=True; multi-start coordinate descent when exact=False).
      - mode="conjugate": minimizes ||F U F^dag||_{inf->inf} - 1 over the diagonal slice F in F_1^{otimes n}.

    Returns (min_branching, best_left_tuple, best_right_tuple) where tuple entries are in {0, 1, 2}.
    """
    U_c = np.asarray(U, dtype=np.complex128)
    dim = U_c.shape[0]
    n = dim.bit_length() - 1
    if (1 << n) != dim:
        raise ValueError(f"Expected 2^n x 2^n matrix, got shape {U_c.shape}")
    if mode not in ("bilateral", "conjugate"):
        raise ValueError(f"Unknown mode {mode!r}; expected 'bilateral' or 'conjugate'")

    if mode == "conjugate":
        best = float("inf")
        best_tup = (0,) * n
        for tup in itertools.product(range(3), repeat=n):
            F = kron_all([LOCAL_CLIFFORD_COSET_REPS[i] for i in tup])
            V = F @ U_c @ F.conj().T
            l1 = float(np.max(np.sum(np.abs(V), axis=1)))
            br = 0.0 if abs(l1 - 1.0) < 1e-12 else max(0.0, l1 - 1.0)
            if br < best - 1e-13:
                best = br
                best_tup = tup
        return best, best_tup, best_tup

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
        return (0.0 if abs(best) < 1e-12 else max(0.0, best)), best_l, best_r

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
    return (0.0 if abs(global_best) < 1e-12 else max(0.0, global_best)), global_l, global_r
