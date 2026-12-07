"""Blueprint 3: White-box QLSP (HHL) Krylov structure vs. symbolic Chebyshev contraction.

Implements:
1. Exact Childs-Kothari-Somma (CKS) odd Chebyshev polynomial inversion of 1/x on
   [-1, -1/kappa] U [1/kappa, 1] (plus SPD Joukowsky-Chebyshev on [1/kappa, 1]).
2. White-box real symmetric Pauli operator engine A = sum_r c_r E(x_r, z_r) with
   exact vectorized action, computational-basis top-M Chebyshev truncation, and
   exact symmetrized Pauli-propagation Chebyshev truncation (top-M and weight-cutoff).
3. Benchmark QLSP matrix families across n = 6 .. 12 qubits:
   - Generic gapped frustrated non-commuting local Pauli Hamiltonians
     (A = alpha I + beta H_local, kappa in [4, 16]).
   - Bipartite signed-Pauli expander walk & hypercube walk QLSP matrices.
4. Feynman-Kitaev / HHL PromiseBQP-completeness clock matrices for {Toffoli, H}
   circuits (hopping kappa = O(T), Laplacian kappa = O(T^2), and linear-overlap
   Dirac kappa = O(T)), exact DyadicMat verification, exact Krylov/Lanczos
   subspace collapse analysis, Hankel moment obstruction verification, and
   sparse computational-basis Chebyshev truncation under midpoint 2^{-n/2} dispersion.
"""

from __future__ import annotations

from dataclasses import dataclass, field
import math
from typing import Literal, Sequence

import numpy as np
from scipy.special import betainc

from .dyadic import Dyadic, DyadicMat


# ---------------------------------------------------------------------------
# Fast bitwise popcount / parity lookup tables (16-bit chunks, handles n <= 32)
# ---------------------------------------------------------------------------

_POPCOUNT16 = np.array([bin(i).count("1") for i in range(1 << 16)], dtype=np.uint8)
_PARITY16 = (_POPCOUNT16 & 1).astype(np.uint8)


def _popcount_vec(arr: np.ndarray) -> np.ndarray:
    """Vectorized popcount for non-negative integer arrays up to 32 bits."""
    a = arr.astype(np.uint64, copy=False)
    return _POPCOUNT16[a & 0xFFFF] + _POPCOUNT16[(a >> 16) & 0xFFFF]


def _parity_vec(arr: np.ndarray) -> np.ndarray:
    """Vectorized popcount mod 2 (0 or 1) for integer arrays up to 32 bits."""
    a = arr.astype(np.uint64, copy=False)
    return _PARITY16[a & 0xFFFF] ^ _PARITY16[(a >> 16) & 0xFFFF]


# ---------------------------------------------------------------------------
# Chebyshev polynomial approximations to 1/x
# ---------------------------------------------------------------------------


def cks_odd_chebyshev_coeffs(
    kappa: float,
    eps: float = 1e-3,
    verify_grid: int = 4096,
) -> tuple[np.ndarray, float]:
    """Childs-Kothari-Somma (2017, Lemma 14) odd Chebyshev expansion for 1/x.

    Returns (odd_coeffs, max_err) where:
        p(x) = sum_{j=0}^{j0} odd_coeffs[j] * T_{2j+1}(x)
    approximates 1/x on [-1, -1/kappa] U [1/kappa, 1] to uniform error <= eps.
    Degree of p is 2 * (len(odd_coeffs) - 1) + 1 = O(kappa * log(kappa / eps)).
    """
    if kappa < 1.0:
        raise ValueError(f"kappa must be >= 1.0, got {kappa}")
    if eps <= 0.0:
        raise ValueError(f"eps must be > 0, got {eps}")

    if kappa == 1.0:
        return np.array([1.0], dtype=np.float64), 0.0

    inv_k2 = 1.0 / (kappa * kappa)
    b = max(1, int(math.ceil(math.log(eps / (2.0 * kappa)) / math.log1p(-inv_k2))))

    j_upper = min(b - 1, int(math.ceil(math.sqrt(b * math.log(max(8.0 * b / eps, 2.0))))))
    while j_upper < b - 1:
        tail_probe = 4.0 * float(betainc(b + j_upper + 1, b - j_upper, 0.5))
        if tail_probe <= eps / (20.0 * max(1, b)):
            break
        j_upper = min(b - 1, int(j_upper * 1.25) + 4)

    js = np.arange(j_upper + 1, dtype=np.int64)
    probs = betainc(b + js + 1.0, b - js, 0.5)
    mags = 4.0 * probs

    rev_cumsum = np.cumsum(mags[::-1])[::-1]
    drop_mask = rev_cumsum <= 0.45 * eps
    if np.any(drop_mask):
        first_drop = int(np.argmax(drop_mask))
        j0 = max(0, first_drop - 1)
    else:
        j0 = j_upper

    signs = np.where((js[: j0 + 1] & 1) == 0, 1.0, -1.0)
    odd_coeffs = signs * mags[: j0 + 1]

    xs = np.linspace(1.0 / kappa, 1.0, verify_grid)
    px = eval_odd_chebyshev(odd_coeffs, xs)
    max_err = float(np.max(np.abs(px - 1.0 / xs)))
    return odd_coeffs, max_err


def eval_odd_chebyshev(odd_coeffs: np.ndarray, x: np.ndarray) -> np.ndarray:
    """Evaluate sum_{j=0}^{m-1} odd_coeffs[j] * T_{2j+1}(x) stably via recurrence."""
    x = np.asarray(x, dtype=np.float64)
    if len(odd_coeffs) == 0:
        return np.zeros_like(x)
    t_prev = np.ones_like(x)
    t_curr = x.copy()
    out = odd_coeffs[0] * t_curr
    max_deg = 2 * len(odd_coeffs) - 1
    for deg in range(2, max_deg + 1):
        t_next = 2.0 * x * t_curr - t_prev
        if deg & 1:
            out = out + odd_coeffs[(deg - 1) // 2] * t_next
        t_prev, t_curr = t_curr, t_next
    return out


def spd_chebyshev_coeffs(kappa: float, eps: float = 1e-3) -> tuple[np.ndarray, float, float]:
    """Exact Joukowsky-Chebyshev expansion of 1/x on [1/kappa, 1] (degree O(sqrt(kappa) log(1/eps))).

    With u = scale * x + shift mapping [1/kappa, 1] -> [-1, 1],
        1/x ~= sum_{k=0}^{d} coeffs[k] * T_k(u).
    Returns (coeffs, scale, shift).
    """
    a = 1.0 / kappa
    scale = 2.0 / (1.0 - a)
    shift = -(1.0 + a) / (1.0 - a)
    rho = (1.0 + a) / (1.0 - a)
    root = math.sqrt(rho * rho - 1.0)
    r = rho - root
    pref = scale / root
    d = max(1, int(math.ceil(math.log(eps * (1.0 - r) / (2.0 * pref)) / math.log(r))))
    ks = np.arange(d + 1, dtype=np.int64)
    coeffs = np.empty(d + 1, dtype=np.float64)
    coeffs[0] = pref
    coeffs[1:] = 2.0 * pref * ((-r) ** ks[1:])
    return coeffs, scale, shift


# ---------------------------------------------------------------------------
# Real Symmetric Pauli Representation & White-Box Symbolic Contraction
# ---------------------------------------------------------------------------


class RealPauliSum:
    """White-box real symmetric n-qubit operator A = sum_r c_r E(x_r, z_r).

    Each basis operator E(x_m, z_m) acts on computational basis states |x> as:
        E(x_m, z_m) |x> = (-1)^popcount(x & z_m) |x ^ x_m>.
    It is real symmetric (and involutory, E^2 = I) iff popcount(x_m & z_m) is even.
    Notice E(1, 1) = XZ = -iY is antisymmetric, while E(1,1) (x) E(1,1) = -Y (x) Y
    is real symmetric!
    """

    def __init__(
        self,
        n_qubits: int,
        x_masks: Sequence[int] | np.ndarray,
        z_masks: Sequence[int] | np.ndarray,
        coeffs: Sequence[float] | np.ndarray,
    ) -> None:
        self.n_qubits = int(n_qubits)
        xm = np.asarray(x_masks, dtype=np.uint64)
        zm = np.asarray(z_masks, dtype=np.uint64)
        cf = np.asarray(coeffs, dtype=np.float64)
        if not (xm.shape == zm.shape == cf.shape and xm.ndim == 1):
            raise ValueError("x_masks, z_masks, coeffs must be 1D arrays of equal length")
        if self.n_qubits < 1 or self.n_qubits > 30:
            raise ValueError(f"n_qubits must be in [1, 30], got {self.n_qubits}")
        mask_limit = np.uint64(1 << self.n_qubits)
        if xm.size and (np.any(xm >= mask_limit) or np.any(zm >= mask_limit)):
            raise ValueError("Pauli masks exceed n_qubits")
        if xm.size and np.any(_parity_vec(xm & zm) != 0):
            raise ValueError("Every term in RealPauliSum must have even popcount(x_m & z_m)")

        if xm.size:
            keys = (xm << np.uint64(self.n_qubits)) | zm
            order = np.argsort(keys, kind="mergesort")
            skeys = keys[order]
            scf = cf[order]
            uniq_mask = np.empty(skeys.size, dtype=bool)
            uniq_mask[0] = True
            uniq_mask[1:] = skeys[1:] != skeys[:-1]
            starts = np.flatnonzero(uniq_mask)
            summed = np.add.reduceat(scf, starts)
            keep = np.abs(summed) > 0.0
            kept_keys = skeys[starts[keep]]
            bit_mask = np.uint64((1 << self.n_qubits) - 1)
            self.x_masks = (kept_keys >> np.uint64(self.n_qubits)).astype(np.uint64)
            self.z_masks = (kept_keys & bit_mask).astype(np.uint64)
            self.coeffs = summed[keep].astype(np.float64)
        else:
            self.x_masks = xm
            self.z_masks = zm
            self.coeffs = cf

    @property
    def dim(self) -> int:
        return 1 << self.n_qubits

    @property
    def num_terms(self) -> int:
        return int(self.coeffs.size)

    def frobenius_norm(self) -> float:
        """Exact Frobenius norm ||A||_F = 2^{n/2} * sqrt(sum_r c_r^2)."""
        return float(np.linalg.norm(self.coeffs)) * (2.0 ** (0.5 * self.n_qubits))

    def affine_transform(self, alpha: float, beta: float) -> RealPauliSum:
        """Return alpha * I + beta * self."""
        xm = np.concatenate([np.array([0], dtype=np.uint64), self.x_masks])
        zm = np.concatenate([np.array([0], dtype=np.uint64), self.z_masks])
        cf = np.concatenate([np.array([alpha], dtype=np.float64), beta * self.coeffs])
        return RealPauliSum(self.n_qubits, xm, zm, cf)

    def apply_dense(self, v: np.ndarray) -> np.ndarray:
        """Exact vectorized O(m * 2^n) action A @ v on a dense statevector."""
        dim = self.dim
        idx = np.arange(dim, dtype=np.uint64)
        out = np.zeros(dim, dtype=np.float64)
        for xm, zm, c in zip(self.x_masks, self.z_masks, self.coeffs):
            if zm == 0:
                if xm == 0:
                    out += c * v
                else:
                    out += c * v[idx ^ xm]
            else:
                signs = 1.0 - 2.0 * _parity_vec(idx & zm)
                out += (c * signs) * v[idx ^ xm]
        return out

    def to_dense(self) -> np.ndarray:
        """Explicit 2^n x 2^n dense real symmetric matrix (use for n <= 12)."""
        dim = self.dim
        idx = np.arange(dim, dtype=np.uint64)
        M = np.zeros((dim, dim), dtype=np.float64)
        for xm, zm, c in zip(self.x_masks, self.z_masks, self.coeffs):
            rows = idx ^ xm
            if zm == 0:
                M[rows, idx] += c
            else:
                signs = 1.0 - 2.0 * _parity_vec(idx & zm)
                M[rows, idx] += c * signs
        return M

    def exact_spectrum(self) -> np.ndarray:
        """Exact sorted eigenvalues of A (dense eigvalsh; fast up to n = 12)."""
        return np.linalg.eigvalsh(self.to_dense())

    def exact_inverse_00(self) -> tuple[float, float, float]:
        """Return ((A^{-1} e_0)_0, ||A||_op, kappa(A)) via exact dense solve."""
        M = self.to_dense()
        evals = np.linalg.eigvalsh(M)
        op_norm = float(np.max(np.abs(evals)))
        min_abs = float(np.min(np.abs(evals)))
        kappa = op_norm / min_abs
        e0 = np.zeros(self.dim, dtype=np.float64)
        e0[0] = 1.0
        sol = np.linalg.solve(M, e0)
        return float(sol[0]), op_norm, kappa

    def exact_chebyshev_00(self, odd_coeffs: np.ndarray) -> tuple[float, dict[str, float]]:
        """Exact untruncated Chebyshev contraction <0^n| sum_j c_j T_{2j+1}(A) |0^n>."""
        dim = self.dim
        w_prev = np.zeros(dim, dtype=np.float64)
        w_prev[0] = 1.0
        w_curr = self.apply_dense(w_prev)
        est = float(odd_coeffs[0] * w_curr[0])

        max_deg = 2 * len(odd_coeffs) - 1
        min_max_amp = 1.0
        max_eff_support = 1.0
        eff_supports: list[float] = []

        def _record(vec: np.ndarray) -> None:
            nonlocal min_max_amp, max_eff_support
            n2 = float(np.dot(vec, vec))
            if n2 <= 1e-30:
                return
            probs = (vec * vec) / n2
            ipr = float(np.sum(probs * probs))
            eff = 1.0 / max(ipr, 1e-30)
            eff_supports.append(eff)
            max_eff_support = max(max_eff_support, eff)
            min_max_amp = min(min_max_amp, float(np.max(np.abs(vec))) / math.sqrt(n2))

        _record(w_curr)
        for deg in range(2, max_deg + 1):
            w_next = 2.0 * self.apply_dense(w_curr) - w_prev
            _record(w_next)
            if deg & 1:
                est += float(odd_coeffs[(deg - 1) // 2] * w_next[0])
            w_prev, w_curr = w_curr, w_next

        stats = {
            "degree": float(max_deg),
            "min_max_amp": min_max_amp,
            "max_eff_support": max_eff_support,
            "mean_eff_support": float(np.mean(eff_supports)) if eff_supports else 1.0,
        }
        return est, stats


@dataclass
class ChebyshevTruncResult:
    """Result & diagnostics of a white-box symbolic truncated Chebyshev contraction."""

    estimate: float
    degree: int
    budget: int
    peak_unpruned_terms: int
    total_dropped_l2: float
    mean_retained_l2_frac: float
    final_terms: int
    max_weight: int | None = None


def _combine_and_prune_1d(
    keys: np.ndarray,
    vals: np.ndarray,
    max_terms: int | None,
    amp_tol: float,
) -> tuple[np.ndarray, np.ndarray, int, float, float]:
    """Merge duplicate uint64 keys, drop tiny values, and keep top-max_terms by |val|."""
    if keys.size == 0:
        return (
            np.empty(0, dtype=np.uint64),
            np.empty(0, dtype=np.float64),
            0,
            0.0,
            1.0,
        )
    order = np.argsort(keys, kind="mergesort")
    skeys = keys[order]
    svals = vals[order]
    uniq_mask = np.empty(skeys.size, dtype=bool)
    uniq_mask[0] = True
    uniq_mask[1:] = skeys[1:] != skeys[:-1]
    starts = np.flatnonzero(uniq_mask)
    merged_keys = skeys[starts]
    merged_vals = np.add.reduceat(svals, starts)

    nz = np.abs(merged_vals) > max(amp_tol, 1e-15)
    merged_keys = merged_keys[nz]
    merged_vals = merged_vals[nz]
    pre_nnz = int(merged_keys.size)
    if pre_nnz == 0:
        return merged_keys, merged_vals, 0, 0.0, 1.0

    total_sq = float(np.dot(merged_vals, merged_vals))
    if max_terms is not None and pre_nnz > max_terms:
        abs_v = np.abs(merged_vals)
        top_idx = np.argpartition(abs_v, pre_nnz - max_terms)[pre_nnz - max_terms :]
        kept_keys = merged_keys[top_idx]
        kept_vals = merged_vals[top_idx]
        kept_sq = float(np.dot(kept_vals, kept_vals))
        dropped_sq = max(0.0, total_sq - kept_sq)
        return (
            kept_keys,
            kept_vals,
            pre_nnz,
            math.sqrt(dropped_sq),
            kept_sq / max(total_sq, 1e-30),
        )
    return merged_keys, merged_vals, pre_nnz, 0.0, 1.0


def _apply_pauli_sum_sparse_state(
    A: RealPauliSum,
    idx: np.ndarray,
    vals: np.ndarray,
) -> tuple[np.ndarray, np.ndarray]:
    """Apply A to a sparse computational-basis state (idx, vals) without touching 2^n memory."""
    if idx.size == 0 or A.num_terms == 0:
        return np.empty(0, dtype=np.uint64), np.empty(0, dtype=np.float64)
    m = A.num_terms
    k = idx.size
    out_idx = np.empty(m * k, dtype=np.uint64)
    out_val = np.empty(m * k, dtype=np.float64)
    pos = 0
    for xm, zm, c in zip(A.x_masks, A.z_masks, A.coeffs):
        nxt = pos + k
        out_idx[pos:nxt] = idx ^ xm
        if zm == 0:
            out_val[pos:nxt] = c * vals
        else:
            signs = 1.0 - 2.0 * _parity_vec(idx & zm)
            out_val[pos:nxt] = (c * signs) * vals
        pos = nxt
    return out_idx, out_val


def chebyshev_state_truncated(
    A: RealPauliSum,
    odd_coeffs: np.ndarray,
    max_states: int,
    amp_tol: float = 0.0,
) -> ChebyshevTruncResult:
    """White-box sparse computational-basis top-M Chebyshev contraction w_{k+1} = 2 A w_k - w_{k-1}."""
    w_prev_idx = np.array([0], dtype=np.uint64)
    w_prev_val = np.array([1.0], dtype=np.float64)

    raw_idx, raw_val = _apply_pauli_sum_sparse_state(A, w_prev_idx, w_prev_val)
    w_curr_idx, w_curr_val, pre_nnz, drop_l2, ret_frac = _combine_and_prune_1d(
        raw_idx, raw_val, max_states, amp_tol
    )

    def _amp0(ids: np.ndarray, vs: np.ndarray) -> float:
        hits = np.flatnonzero(ids == 0)
        return float(np.sum(vs[hits])) if hits.size else 0.0

    est = float(odd_coeffs[0] * _amp0(w_curr_idx, w_curr_val))
    peak_unpruned = pre_nnz
    total_dropped = drop_l2
    ret_fracs = [ret_frac]

    max_deg = 2 * len(odd_coeffs) - 1
    for deg in range(2, max_deg + 1):
        ax_idx, ax_val = _apply_pauli_sum_sparse_state(A, w_curr_idx, w_curr_val)
        comb_idx = np.concatenate([ax_idx, w_prev_idx])
        comb_val = np.concatenate([2.0 * ax_val, -w_prev_val])
        w_next_idx, w_next_val, pre_nnz, drop_l2, ret_frac = _combine_and_prune_1d(
            comb_idx, comb_val, max_states, amp_tol
        )
        peak_unpruned = max(peak_unpruned, pre_nnz)
        total_dropped += drop_l2
        ret_fracs.append(ret_frac)
        if deg & 1:
            est += float(odd_coeffs[(deg - 1) // 2] * _amp0(w_next_idx, w_next_val))
        w_prev_idx, w_prev_val = w_curr_idx, w_curr_val
        w_curr_idx, w_curr_val = w_next_idx, w_next_val

    return ChebyshevTruncResult(
        estimate=est,
        degree=max_deg,
        budget=max_states,
        peak_unpruned_terms=peak_unpruned,
        total_dropped_l2=total_dropped,
        mean_retained_l2_frac=float(np.mean(ret_fracs)),
        final_terms=int(w_curr_idx.size),
    )


def chebyshev_pauli_truncated(
    A: RealPauliSum,
    odd_coeffs: np.ndarray,
    max_paulis: int | None = None,
    max_weight: int | None = None,
    coeff_tol: float = 0.0,
) -> ChebyshevTruncResult:
    """White-box symbolic Pauli-propagation Chebyshev contraction O_{k+1} = A O_k + O_k A - O_{k-1}.

    Because A and T_k(A) are real symmetric and commute, 2 A T_k(A) = A T_k(A) + T_k(A) A
    combines ONLY commuting real symmetric Pauli pairs (P_r, Q_s):
        P_r Q_s + Q_s P_r = 2 * (-1)^popcount(x_s & z_r) * E(x_r ^ x_s, z_r ^ z_s)
    whenever (popcount(x_s & z_r) + popcount(x_r & z_s)) is even, and 0 otherwise.
    Readout is <0^n| O_k |0^n> = sum_{x_s == 0} coeff_s.
    """
    n = A.n_qubits
    n_u64 = np.uint64(n)
    bit_mask = np.uint64((1 << n) - 1)

    o_prev_keys = np.array([0], dtype=np.uint64)
    o_prev_vals = np.array([1.0], dtype=np.float64)

    o_curr_keys = (A.x_masks << n_u64) | A.z_masks
    o_curr_vals = A.coeffs.copy()

    def _prune_pauli(
        keys: np.ndarray, vals: np.ndarray
    ) -> tuple[np.ndarray, np.ndarray, int, float, float]:
        if max_weight is not None and keys.size:
            mkeys, mvals, pre_nnz, _, _ = _combine_and_prune_1d(keys, vals, None, coeff_tol)
            if mkeys.size == 0:
                return mkeys, mvals, 0, 0.0, 1.0
            total_sq = float(np.dot(mvals, mvals))
            mxm = mkeys >> n_u64
            mzm = mkeys & bit_mask
            keep_w = _popcount_vec(mxm | mzm) <= max_weight
            wkeys = mkeys[keep_w]
            wvals = mvals[keep_w]
            if max_paulis is not None and wkeys.size > max_paulis:
                abs_v = np.abs(wvals)
                top = np.argpartition(abs_v, wkeys.size - max_paulis)[wkeys.size - max_paulis :]
                wkeys = wkeys[top]
                wvals = wvals[top]
            kept_sq = float(np.dot(wvals, wvals))
            dropped = math.sqrt(max(0.0, total_sq - kept_sq))
            return wkeys, wvals, pre_nnz, dropped, kept_sq / max(total_sq, 1e-30)
        return _combine_and_prune_1d(keys, vals, max_paulis, coeff_tol)

    o_curr_keys, o_curr_vals, pre_nnz, drop_l2, ret_frac = _prune_pauli(o_curr_keys, o_curr_vals)

    def _expect0(keys: np.ndarray, vals: np.ndarray) -> float:
        if keys.size == 0:
            return 0.0
        return float(np.sum(vals[(keys >> n_u64) == 0]))

    est = float(odd_coeffs[0] * _expect0(o_curr_keys, o_curr_vals))
    peak_unpruned = pre_nnz
    total_dropped = drop_l2
    ret_fracs = [ret_frac]

    max_deg = 2 * len(odd_coeffs) - 1
    for deg in range(2, max_deg + 1):
        xm_cur = o_curr_keys >> n_u64
        zm_cur = o_curr_keys & bit_mask

        key_chunks: list[np.ndarray] = [o_prev_keys]
        val_chunks: list[np.ndarray] = [-o_prev_vals]

        for xr, zr, cr in zip(A.x_masks, A.z_masks, A.coeffs):
            if o_curr_keys.size == 0:
                break
            p1 = _parity_vec(xm_cur & zr)
            p2 = _parity_vec(xr & zm_cur)
            comm = p1 == p2
            if not np.any(comm):
                continue
            nx = xm_cur[comm] ^ xr
            nz = zm_cur[comm] ^ zr
            signs = 1.0 - 2.0 * p1[comm]
            key_chunks.append((nx << n_u64) | nz)
            val_chunks.append((2.0 * cr * signs) * o_curr_vals[comm])

        comb_keys = np.concatenate(key_chunks)
        comb_vals = np.concatenate(val_chunks)
        o_next_keys, o_next_vals, pre_nnz, drop_l2, ret_frac = _prune_pauli(comb_keys, comb_vals)
        peak_unpruned = max(peak_unpruned, pre_nnz)
        total_dropped += drop_l2
        ret_fracs.append(ret_frac)
        if deg & 1:
            est += float(odd_coeffs[(deg - 1) // 2] * _expect0(o_next_keys, o_next_vals))
        o_prev_keys, o_prev_vals = o_curr_keys, o_curr_vals
        o_curr_keys, o_curr_vals = o_next_keys, o_next_vals

    return ChebyshevTruncResult(
        estimate=est,
        degree=max_deg,
        budget=max_paulis if max_paulis is not None else -1,
        peak_unpruned_terms=peak_unpruned,
        total_dropped_l2=total_dropped,
        mean_retained_l2_frac=float(np.mean(ret_fracs)),
        final_terms=int(o_curr_keys.size),
        max_weight=max_weight,
    )


# ---------------------------------------------------------------------------
# Benchmark Matrix Families for Question 1
# ---------------------------------------------------------------------------


def build_frustrated_local_hamiltonian(
    n_qubits: int,
    kappa: float,
    seed: int = 0,
) -> RealPauliSum:
    """Generic gapped frustrated non-commuting 2-local real Pauli Hamiltonian.

    Builds H_local on an n-qubit ring with frustrated nearest-neighbor (ZZ, XX, YY)
    and next-nearest-neighbor (ZZ, XZ) interactions plus transverse/longitudinal fields,
    then sets A = alpha * I + beta * H_local with exact spec(A) subset [1/kappa, 1]
    and ||A||_op = 1, ||A^{-1}||_op = kappa, ||A||_F = Theta(2^{n/2}).
    """
    rng = np.random.default_rng(seed)
    x_masks: list[int] = []
    z_masks: list[int] = []
    coeffs: list[float] = []

    def bit(q: int) -> int:
        return 1 << (n_qubits - 1 - (q % n_qubits))

    for i in range(n_qubits):
        bi = bit(i)
        x_masks.append(bi)
        z_masks.append(0)
        coeffs.append(float(rng.uniform(0.6, 1.2) * rng.choice([-1.0, 1.0])))
        x_masks.append(0)
        z_masks.append(bi)
        coeffs.append(float(rng.uniform(0.6, 1.2) * rng.choice([-1.0, 1.0])))

    for i in range(n_qubits):
        bi = bit(i)
        bj = bit(i + 1)
        bk = bit(i + 2)
        x_masks.append(0)
        z_masks.append(bi | bj)
        coeffs.append(float(rng.uniform(0.5, 1.1) * rng.choice([-1.0, 1.0])))
        x_masks.append(bi | bj)
        z_masks.append(0)
        coeffs.append(float(rng.uniform(0.5, 1.1) * rng.choice([-1.0, 1.0])))
        x_masks.append(bi | bj)
        z_masks.append(bi | bj)
        coeffs.append(float(rng.uniform(0.4, 0.9) * rng.choice([-1.0, 1.0])))
        if n_qubits >= 4:
            x_masks.append(0)
            z_masks.append(bi | bk)
            coeffs.append(float(rng.uniform(0.4, 0.8) * rng.choice([-1.0, 1.0])))
            x_masks.append(bi)
            z_masks.append(bk)
            coeffs.append(float(rng.uniform(0.3, 0.7) * rng.choice([-1.0, 1.0])))

    H = RealPauliSum(n_qubits, x_masks, z_masks, coeffs)
    evals = H.exact_spectrum()
    lmin, lmax = float(evals[0]), float(evals[-1])
    beta = (1.0 - 1.0 / kappa) / (lmax - lmin)
    alpha = 1.0 - beta * lmax
    return H.affine_transform(alpha, beta)


def build_bipartite_expander_qlsp(
    n_qubits: int,
    kappa: float,
    degree: int = 12,
    seed: int = 0,
    noncommuting: bool = True,
) -> RealPauliSum:
    """Bipartite signed-Pauli expander walk QLSP matrix on n qubits.

    A = alpha * Z_0 + beta * X_0 (x) M, where M = (1/d) sum_{r=1}^d s_r P_r on
    n - 1 qubits. Because Z_0 and X_0 anticommute, A^2 = alpha^2 I + beta^2 M^2,
    giving exact indefinite spectrum in [-1, -1/kappa] U [1/kappa, 1] with
    alpha = 1/kappa and beta = sqrt(1 - 1/kappa^2) / ||M||_op.
    """
    if n_qubits < 2:
        raise ValueError("n_qubits must be >= 2 for bipartite expander")
    rng = np.random.default_rng(seed)
    m_sub = n_qubits - 1
    d = max(degree, m_sub + 2)
    b0 = 1 << (n_qubits - 1)

    sub_x: list[int] = []
    sub_z: list[int] = []
    sub_c: list[float] = []

    used_pairs: set[tuple[int, int]] = set()
    for r in range(d):
        if r < m_sub:
            xm = (1 << r) | int(rng.integers(0, 1 << m_sub))
            if xm == 0:
                xm = 1 << r
        else:
            xm = int(rng.integers(1, 1 << m_sub))
        if noncommuting:
            zm = int(rng.integers(0, 1 << m_sub))
            if bin(xm & zm).count("1") & 1:
                zm ^= xm & -xm
        else:
            zm = 0
        while (xm, zm) in used_pairs:
            xm = int(rng.integers(1, 1 << m_sub))
            if noncommuting:
                zm = int(rng.integers(0, 1 << m_sub))
                if bin(xm & zm).count("1") & 1:
                    zm ^= xm & -xm
            else:
                zm = 0
        used_pairs.add((xm, zm))
        sub_x.append(xm)
        sub_z.append(zm)
        sign = float(rng.choice([-1.0, 1.0])) if noncommuting else 1.0
        sub_c.append(sign / d)

    M = RealPauliSum(m_sub, sub_x, sub_z, sub_c)
    m_evals = M.exact_spectrum()
    m_norm = float(np.max(np.abs(m_evals)))

    alpha = 1.0 / kappa
    beta = math.sqrt(max(0.0, 1.0 - alpha * alpha)) / m_norm

    x_masks = [0] + [b0 | xm for xm in sub_x]
    z_masks = [b0] + sub_z
    coeffs = [alpha] + [beta * c for c in sub_c]
    return RealPauliSum(n_qubits, x_masks, z_masks, coeffs)


def build_bipartite_hypercube_qlsp(n_qubits: int, kappa: float) -> RealPauliSum:
    """Bipartite hypercube walk A = alpha Z_0 + beta X_0 (x) (1/(n-1) sum_{q=1}^{n-1} X_q)."""
    if n_qubits < 2:
        raise ValueError("n_qubits must be >= 2")
    m_sub = n_qubits - 1
    b0 = 1 << (n_qubits - 1)
    alpha = 1.0 / kappa
    beta = math.sqrt(max(0.0, 1.0 - alpha * alpha))
    x_masks = [0] + [b0 | (1 << (m_sub - 1 - q)) for q in range(m_sub)]
    z_masks = [b0] + [0] * m_sub
    coeffs = [alpha] + [beta / m_sub] * m_sub
    return RealPauliSum(n_qubits, x_masks, z_masks, coeffs)


# ---------------------------------------------------------------------------
# Question 2: Feynman-Kitaev / HHL PromiseBQP-Completeness Reduction Anatomy
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class OrthogonalGate:
    """Real orthogonal gate over {H, TOFFOLI, CNOT, X, Z, I} on n qubits (0 = MSB)."""

    kind: Literal["H", "TOFFOLI", "CNOT", "X", "Z", "I"]
    targets: tuple[int, ...]


@dataclass
class ToffoliHCircuit:
    """Ordered sequence U = U_T ... U_1 of self-inverse real orthogonal gates."""

    n_qubits: int
    gates: list[OrthogonalGate]

    @property
    def depth(self) -> int:
        return len(self.gates)

    def apply_gate_dense(self, state: np.ndarray, gate: OrthogonalGate) -> np.ndarray:
        """Apply a single gate to a length-2^n real statevector in O(2^n) time."""
        n = self.n_qubits
        if gate.kind == "I":
            return state.copy()
        out = state.copy()
        if gate.kind == "H":
            q = gate.targets[0]
            s = state.reshape((1 << q, 2, 1 << (n - 1 - q)))
            inv_s2 = 1.0 / math.sqrt(2.0)
            r = np.empty_like(s)
            r[:, 0, :] = (s[:, 0, :] + s[:, 1, :]) * inv_s2
            r[:, 1, :] = (s[:, 0, :] - s[:, 1, :]) * inv_s2
            return r.reshape(-1)
        if gate.kind == "X":
            q = gate.targets[0]
            s = state.reshape((1 << q, 2, 1 << (n - 1 - q)))
            return s[:, ::-1, :].reshape(-1).copy()
        if gate.kind == "Z":
            q = gate.targets[0]
            s = out.reshape((1 << q, 2, 1 << (n - 1 - q)))
            s[:, 1, :] = -s[:, 1, :]
            return s.reshape(-1)
        if gate.kind == "CNOT":
            c, t = gate.targets
            idx = np.arange(1 << n, dtype=np.uint64)
            c_bit = np.uint64(1 << (n - 1 - c))
            t_bit = np.uint64(1 << (n - 1 - t))
            active = (idx & c_bit) != 0
            perm = idx.copy()
            perm[active] ^= t_bit
            return state[perm]
        if gate.kind == "TOFFOLI":
            c1, c2, t = gate.targets
            idx = np.arange(1 << n, dtype=np.uint64)
            c1_bit = np.uint64(1 << (n - 1 - c1))
            c2_bit = np.uint64(1 << (n - 1 - c2))
            t_bit = np.uint64(1 << (n - 1 - t))
            active = ((idx & c1_bit) != 0) & ((idx & c2_bit) != 0)
            perm = idx.copy()
            perm[active] ^= t_bit
            return state[perm]
        raise ValueError(f"Unknown gate kind {gate.kind}")

    def apply_gate_sparse(
        self,
        data_idx: np.ndarray,
        vals: np.ndarray,
        gate: OrthogonalGate,
    ) -> tuple[np.ndarray, np.ndarray]:
        """Apply a single gate to a sparse computational-basis state (data_idx, vals)."""
        if data_idx.size == 0 or gate.kind == "I":
            return data_idx.copy(), vals.copy()
        n = self.n_qubits
        if gate.kind == "H":
            q = gate.targets[0]
            q_bit = np.uint64(1 << (n - 1 - q))
            inv_s2 = 1.0 / math.sqrt(2.0)
            bit_set = (data_idx & q_bit) != 0
            idx0 = data_idx & (~q_bit)
            idx1 = data_idx | q_bit
            out_idx = np.concatenate([idx0, idx1])
            v0 = vals * inv_s2
            v1 = np.where(bit_set, -vals, vals) * inv_s2
            out_val = np.concatenate([v0, v1])
            return out_idx, out_val
        if gate.kind == "X":
            q = gate.targets[0]
            q_bit = np.uint64(1 << (n - 1 - q))
            return data_idx ^ q_bit, vals.copy()
        if gate.kind == "Z":
            q = gate.targets[0]
            q_bit = np.uint64(1 << (n - 1 - q))
            bit_set = (data_idx & q_bit) != 0
            return data_idx.copy(), np.where(bit_set, -vals, vals)
        if gate.kind == "CNOT":
            c, t = gate.targets
            c_bit = np.uint64(1 << (n - 1 - c))
            t_bit = np.uint64(1 << (n - 1 - t))
            active = (data_idx & c_bit) != 0
            return np.where(active, data_idx ^ t_bit, data_idx), vals.copy()
        if gate.kind == "TOFFOLI":
            c1, c2, t = gate.targets
            c1_bit = np.uint64(1 << (n - 1 - c1))
            c2_bit = np.uint64(1 << (n - 1 - c2))
            t_bit = np.uint64(1 << (n - 1 - t))
            active = ((data_idx & c1_bit) != 0) & ((data_idx & c2_bit) != 0)
            return np.where(active, data_idx ^ t_bit, data_idx), vals.copy()
        raise ValueError(f"Unknown gate kind {gate.kind}")

    def gate_to_dyadic(self, gate: OrthogonalGate) -> DyadicMat:
        """Exact Z[1/sqrt(2)] DyadicMat representation of a single gate."""
        if gate.kind == "I":
            return DyadicMat.eye(1 << self.n_qubits)
        if gate.kind == "H":
            return DyadicMat.embed_gate(DyadicMat.hadamard(), self.n_qubits, gate.targets)
        if gate.kind == "X":
            return DyadicMat.embed_gate(DyadicMat.pauli_x(), self.n_qubits, gate.targets)
        if gate.kind == "Z":
            return DyadicMat.embed_gate(DyadicMat.pauli_z(), self.n_qubits, gate.targets)
        if gate.kind == "CNOT":
            return DyadicMat.embed_gate(DyadicMat.cnot(), self.n_qubits, gate.targets)
        if gate.kind == "TOFFOLI":
            return DyadicMat.embed_gate(DyadicMat.toffoli(), self.n_qubits, gate.targets)
        raise ValueError(f"Unknown gate kind {gate.kind}")

    def history_states(self) -> list[np.ndarray]:
        """Compute exact quantum states |psi_t> = U_t ... U_1 |0^n> for t = 0 .. T."""
        psi = np.zeros(1 << self.n_qubits, dtype=np.float64)
        psi[0] = 1.0
        states = [psi]
        for g in self.gates:
            psi = self.apply_gate_dense(psi, g)
            states.append(psi)
        return states

    def exact_overlap_0(self) -> float:
        """Exact <0^n| U |0^n>."""
        return float(self.history_states()[-1][0])

    def exact_readout_prob(self, readout: Literal["all_zero", "qubit0"] = "all_zero") -> float:
        """Exact p = ||Pi_read U |0^n>||^2."""
        psi_T = self.history_states()[-1]
        if readout == "all_zero":
            return float(psi_T[0] * psi_T[0])
        if readout == "qubit0":
            half = 1 << (self.n_qubits - 1)
            return float(np.dot(psi_T[half:], psi_T[half:]))
        raise ValueError(f"Unknown readout mode {readout}")


def build_scrambler_gates(n_qubits: int, num_gates: int, seed: int = 0) -> list[OrthogonalGate]:
    """Build a scrambling {H, Toffoli} gate sequence starting with H on every qubit."""
    if n_qubits < 3:
        raise ValueError("Toffoli+H scrambler requires n_qubits >= 3")
    rng = np.random.default_rng(seed)
    gates: list[OrthogonalGate] = []
    for q in range(min(n_qubits, num_gates)):
        gates.append(OrthogonalGate("H", (q,)))
    step = 0
    while len(gates) < num_gates:
        if step % 3 != 2:
            tri = tuple(int(x) for x in rng.choice(n_qubits, size=3, replace=False))
            gates.append(OrthogonalGate("TOFFOLI", tri))
        else:
            q = int(rng.integers(0, n_qubits))
            gates.append(OrthogonalGate("H", (q,)))
        step += 1
    return gates


def build_chaotic_toffoli_h_circuit(n_qubits: int, depth: int, seed: int = 0) -> ToffoliHCircuit:
    """Generic chaotic {Toffoli, H} circuit of exact depth T."""
    return ToffoliHCircuit(n_qubits, build_scrambler_gates(n_qubits, depth, seed=seed))


def build_loschmidt_echo_circuit(
    n_qubits: int,
    half_depth: int,
    seed: int = 0,
    mid_gate: Literal["I", "X0", "Z0", "H0"] = "I",
) -> ToffoliHCircuit:
    """Loschmidt echo circuit U = V^dagger G_mid V of odd depth T = 2 * half_depth + 1."""
    fwd = build_scrambler_gates(n_qubits, half_depth, seed=seed)
    if mid_gate == "I":
        mg = OrthogonalGate("I", ())
    elif mid_gate == "X0":
        mg = OrthogonalGate("X", (0,))
    elif mid_gate == "Z0":
        mg = OrthogonalGate("Z", (0,))
    elif mid_gate == "H0":
        mg = OrthogonalGate("H", (0,))
    else:
        raise ValueError(f"Unknown mid_gate {mid_gate}")
    return ToffoliHCircuit(n_qubits, fwd + [mg] + list(reversed(fwd)))


class HHLClockMatrix:
    """White-box Feynman-Kitaev / HHL PromiseBQP-completeness clock matrix A_FK.

    Supported modes:
    - "hopping" (T odd, dim = (T+1) 2^n, kappa = Theta(T)):
        A_hop = (1/c) [ sum_{t=0}^{T-1} (|t+1><t| x U_{t+1} + h.c.) + gamma |T><T| x Pi_read ]
      Exact inverse entry: (A_hop^{-1} e_0)_0 = -c * gamma * p
      Exact Krylov dim: T+1 if p in {0, 1}, else 2(T+1).
    - "laplacian" (any T >= 1, dim = (T+1) 2^n, kappa = Theta(T^2)):
        A_FK = (1/c) [ mu I + H_prop + beta H_in + gamma |T><T| x Pi_read ]
      Exact Krylov dim <= 2(T+1) (even with beta > 0 via Jordan's two-projector lemma!).
    - "dirac_linear" (any T >= 1, dim = 2(T+1) 2^n, kappa = Theta(T)):
        A_Dirac = (1/c) [[0, I - S], [I - S^T, -gamma (|T><0| + |0><T|) x |0^n><0^n|]]
      Exact inverse entry: (A_Dirac^{-1} e_0)_0 = 2 * c * gamma * <0^n| U |0^n>
      Exact Krylov dim <= 4(T+1).
    """

    def __init__(
        self,
        circuit: ToffoliHCircuit,
        mode: Literal["hopping", "laplacian", "dirac_linear"] = "hopping",
        readout: Literal["all_zero", "qubit0"] = "all_zero",
        gamma: float = 0.5,
        mu: float | None = None,
        beta_in: float = 0.0,
    ) -> None:
        self.circuit = circuit
        self.mode = mode
        self.readout = readout
        self.gamma = float(gamma)
        self.T = circuit.depth
        self.L = self.T + 1
        self.n_qubits = circuit.n_qubits
        self.data_dim = 1 << self.n_qubits
        self.beta_in = float(beta_in)

        if mode == "hopping":
            if self.L % 2 != 0:
                raise ValueError(
                    f"Hopping mode requires even L = T + 1 (odd circuit depth T), got T={self.T}"
                )
            self.mu = 0.0
            self.clock_anc_dim = self.L
            P = np.diag(np.ones(self.L - 1), 1) + np.diag(np.ones(self.L - 1), -1)
            P_plus = P.copy()
            P_plus[-1, -1] += self.gamma
            e_m = np.linalg.eigvalsh(P)
            e_p = np.linalg.eigvalsh(P_plus)
            self.c = float(max(np.max(np.abs(e_m)), np.max(np.abs(e_p))))
            min_abs = float(min(np.min(np.abs(e_m)), np.min(np.abs(e_p))))
            self.kappa = self.c / min_abs
        elif mode == "laplacian":
            self.mu = (1.0 / (self.L * self.L)) if mu is None else float(mu)
            self.clock_anc_dim = self.L
            Lap = np.diag(np.full(self.L, 2.0)) - np.diag(np.ones(self.L - 1), 1) - np.diag(
                np.ones(self.L - 1), -1
            )
            Lap[0, 0] = 1.0
            Lap[-1, -1] = 1.0
            A_m = self.mu * np.eye(self.L) + Lap
            A_p = A_m.copy()
            A_p[-1, -1] += self.gamma
            if self.beta_in == 0.0:
                e_m = np.linalg.eigvalsh(A_m)
                e_p = np.linalg.eigvalsh(A_p)
                self.c = float(max(np.max(np.abs(e_m)), np.max(np.abs(e_p))))
                min_abs = float(min(np.min(np.abs(e_m)), np.min(np.abs(e_p))))
                self.kappa = self.c / min_abs
            else:
                blocks = [A_m, A_p]
                A_in_m = A_m.copy()
                A_in_m[0, 0] += self.beta_in
                A_in_p = A_p.copy()
                A_in_p[0, 0] += self.beta_in
                blocks.extend([A_in_m, A_in_p])
                p_act = circuit.exact_readout_prob(readout)
                B2 = np.zeros((2 * self.L, 2 * self.L), dtype=np.float64)
                B2[: self.L, : self.L] = A_m
                B2[self.L :, self.L :] = A_m
                B2[self.L, self.L] += self.beta_in
                sq = math.sqrt(max(0.0, p_act * (1.0 - p_act)))
                B2[self.T, self.T] += self.gamma * p_act
                B2[self.T, self.L + self.T] += self.gamma * sq
                B2[self.L + self.T, self.T] += self.gamma * sq
                B2[self.L + self.T, self.L + self.T] += self.gamma * (1.0 - p_act)
                blocks.append(B2)
                max_ev = max(float(np.max(np.abs(np.linalg.eigvalsh(b)))) for b in blocks)
                min_ev = min(float(np.min(np.abs(np.linalg.eigvalsh(b)))) for b in blocks)
                self.c = max_ev
                self.kappa = max_ev / min_ev
        elif mode == "dirac_linear":
            if readout != "all_zero":
                raise ValueError("dirac_linear mode uses all_zero readout to encode <0^n|U|0^n>")
            self.mu = 0.0
            self.clock_anc_dim = 2 * self.L
            J = np.diag(np.ones(self.L - 1), -1)
            B = np.eye(self.L) - J
            Z = np.zeros((self.L, self.L))
            D0 = np.block([[Z, B], [B.T, Z]])
            alpha = circuit.exact_overlap_0()
            beta_s = math.sqrt(max(0.0, 1.0 - alpha * alpha))
            M_T0 = np.array([[alpha, 0.0], [beta_s, 0.0]])
            E_T0 = np.zeros((self.L, self.L))
            E_T0[self.T, 0] = 1.0
            D_sub = self.gamma * (np.kron(E_T0, M_T0) + np.kron(E_T0.T, M_T0.T))
            B2 = np.kron(B, np.eye(2))
            Z2 = np.zeros((2 * self.L, 2 * self.L))
            A_red = np.block([[Z2, B2], [B2.T, -D_sub]])
            e0 = np.linalg.eigvalsh(D0)
            er = np.linalg.eigvalsh(A_red)
            self.c = float(max(np.max(np.abs(e0)), np.max(np.abs(er))))
            min_abs = float(min(np.min(np.abs(e0)), np.min(np.abs(er))))
            self.kappa = self.c / min_abs
        else:
            raise ValueError(f"Unknown mode {mode}")

    @property
    def total_dim(self) -> int:
        return self.clock_anc_dim * self.data_dim

    def _apply_readout_dense(self, psi: np.ndarray) -> np.ndarray:
        if self.readout == "all_zero":
            out = np.zeros_like(psi)
            out[0] = psi[0]
            return out
        if self.readout == "qubit0":
            out = np.zeros_like(psi)
            half = self.data_dim >> 1
            out[half:] = psi[half:]
            return out
        raise ValueError(f"Unknown readout {self.readout}")

    def apply_dense(self, vec: np.ndarray) -> np.ndarray:
        """Exact fast O(T * 2^n) action A_FK @ vec without building a dense matrix."""
        L = self.L
        D = self.data_dim
        inv_c = 1.0 / self.c

        if self.mode == "hopping":
            v = vec.reshape((L, D))
            out = np.zeros_like(v)
            for t, g in enumerate(self.circuit.gates):
                out[t + 1] += self.circuit.apply_gate_dense(v[t], g)
                out[t] += self.circuit.apply_gate_dense(v[t + 1], g)
            out[self.T] += self.gamma * self._apply_readout_dense(v[self.T])
            return (inv_c * out).reshape(-1)

        if self.mode == "laplacian":
            v = vec.reshape((L, D))
            out = self.mu * v
            for t, g in enumerate(self.circuit.gates):
                out[t] += v[t] - self.circuit.apply_gate_dense(v[t + 1], g)
                out[t + 1] += v[t + 1] - self.circuit.apply_gate_dense(v[t], g)
            if self.beta_in != 0.0:
                proj_perp = v[0].copy()
                proj_perp[0] = 0.0
                out[0] += self.beta_in * proj_perp
            out[self.T] += self.gamma * self._apply_readout_dense(v[self.T])
            return (inv_c * out).reshape(-1)

        if self.mode == "dirac_linear":
            v = vec.reshape((2, L, D))
            v0, v1 = v[0], v[1]
            out = np.zeros_like(v)
            out[0] = v1.copy()
            for t, g in enumerate(self.circuit.gates):
                out[0, t + 1] -= self.circuit.apply_gate_dense(v1[t], g)
            out[1] = v0.copy()
            for t, g in enumerate(self.circuit.gates):
                out[1, t] -= self.circuit.apply_gate_dense(v0[t + 1], g)
            out[1, self.T, 0] -= self.gamma * v1[0, 0]
            out[1, 0, 0] -= self.gamma * v1[self.T, 0]
            return (inv_c * out).reshape(-1)

        raise ValueError(f"Unknown mode {self.mode}")

    def exact_inverse_00_analytic(self) -> float:
        """Exact closed-form theoretical value of (A_FK^{-1} e_0)_0."""
        p = self.circuit.exact_readout_prob(self.readout)
        if self.mode == "hopping":
            return -self.c * self.gamma * p
        if self.mode == "laplacian":
            Lap = np.diag(np.full(self.L, 2.0)) - np.diag(np.ones(self.L - 1), 1) - np.diag(
                np.ones(self.L - 1), -1
            )
            Lap[0, 0] = 1.0
            Lap[-1, -1] = 1.0
            A_m = self.mu * np.eye(self.L) + Lap
            if self.beta_in == 0.0:
                G = np.linalg.inv(A_m)
                diff = -self.c * (self.gamma * G[0, -1] * G[0, -1]) / (1.0 + self.gamma * G[-1, -1])
                return float(self.c * G[0, 0] + p * diff)
            B2 = np.zeros((2 * self.L, 2 * self.L), dtype=np.float64)
            B2[: self.L, : self.L] = A_m
            B2[self.L :, self.L :] = A_m
            B2[self.L, self.L] += self.beta_in
            sq = math.sqrt(max(0.0, p * (1.0 - p)))
            B2[self.T, self.T] += self.gamma * p
            B2[self.T, self.L + self.T] += self.gamma * sq
            B2[self.L + self.T, self.T] += self.gamma * sq
            B2[self.L + self.T, self.L + self.T] += self.gamma * (1.0 - p)
            e0 = np.zeros(2 * self.L, dtype=np.float64)
            e0[0] = 1.0
            return float(self.c * np.linalg.solve(B2, e0)[0])
        if self.mode == "dirac_linear":
            alpha = self.circuit.exact_overlap_0()
            return 2.0 * self.c * self.gamma * alpha
        raise ValueError(f"Unknown mode {self.mode}")

    def analytic_lanczos_tridiagonal(self) -> tuple[np.ndarray, np.ndarray]:
        """Exact closed-form (alphas, betas) of Lanczos on (A_FK, e_0) for hopping/laplacian (beta_in=0)."""
        if self.mode not in ("hopping", "laplacian") or self.beta_in != 0.0:
            raise ValueError("Closed-form tridiagonal applies to hopping or beta_in=0 laplacian")
        p = self.circuit.exact_readout_prob(self.readout)
        inv_c = 1.0 / self.c
        T = self.T
        L = self.L

        if self.mode == "hopping":
            base_diag = np.zeros(L, dtype=np.float64)
            off_val = inv_c
        else:
            base_diag = np.full(L, (self.mu + 2.0) * inv_c, dtype=np.float64)
            base_diag[0] = (self.mu + 1.0) * inv_c
            base_diag[-1] = (self.mu + 1.0) * inv_c
            off_val = inv_c

        if p <= 1e-12 or p >= 1.0 - 1e-12:
            alphas = base_diag.copy()
            alphas[-1] += (self.gamma * inv_c) * (1.0 if p >= 0.5 else 0.0)
            betas = np.full(L - 1, off_val, dtype=np.float64)
            return alphas, betas

        alphas = np.empty(2 * L, dtype=np.float64)
        alphas[:L] = base_diag
        alphas[L:] = base_diag[::-1]
        alphas[T] += (self.gamma * inv_c) * p
        alphas[T + 1] += (self.gamma * inv_c) * (1.0 - p)

        betas = np.full(2 * L - 1, off_val, dtype=np.float64)
        betas[T] = (self.gamma * inv_c) * math.sqrt(p * (1.0 - p))
        return alphas, betas

    def build_unscaled_dyadic_mat(self) -> DyadicMat:
        """Build exact unscaled c * A_hop in DyadicMat over Z[1/sqrt(2)] (for small n, T)."""
        if self.mode != "hopping":
            raise ValueError("build_unscaled_dyadic_mat supports mode='hopping'")
        g_k = 0
        g_val = self.gamma
        while abs(g_val - round(g_val)) > 1e-12 and g_k < 10:
            g_val *= 2.0
            g_k += 1
        g_int = int(round(g_val))
        if abs(g_val - g_int) > 1e-12:
            raise ValueError(f"gamma={self.gamma} is not a simple dyadic rational")

        L = self.L
        D = self.data_dim
        N = L * D
        gate_mats = [self.circuit.gate_to_dyadic(g) for g in self.circuit.gates]
        max_k = max([g_k] + [gm.k for gm in gate_mats])

        A_arr = np.zeros((N, N), dtype=object)
        B_arr = np.zeros((N, N), dtype=object)

        for t, gm in enumerate(gate_mats):
            shift = 1 << (max_k - gm.k)
            ga = gm.A * shift
            gb = gm.B * shift
            r0, r1 = t * D, (t + 1) * D
            c0, c1 = (t + 1) * D, (t + 2) * D
            A_arr[c0:c1, r0:r1] = ga
            B_arr[c0:c1, r0:r1] = gb
            A_arr[r0:r1, c0:c1] = ga.T
            B_arr[r0:r1, c0:c1] = gb.T

        g_shift = g_int << (max_k - g_k)
        base = self.T * D
        if self.readout == "all_zero":
            A_arr[base, base] = int(A_arr[base, base]) + g_shift
        elif self.readout == "qubit0":
            for x in range(D >> 1, D):
                A_arr[base + x, base + x] = int(A_arr[base + x, base + x]) + g_shift
        return DyadicMat(A_arr, B_arr, max_k)


@dataclass
class KrylovAnalysis:
    """Exact numerical Lanczos & dispersion analysis of an HHLClockMatrix."""

    krylov_dim: int
    predicted_dim_bound: int
    exact_readout_prob: float
    exact_overlap_0: float
    condition_number: float
    inv_00_lanczos: float
    inv_00_analytic: float
    inv_00_abs_err: float
    alphas: np.ndarray
    betas: np.ndarray
    tridiag_max_err: float | None
    termination_residual: float
    moments: np.ndarray
    midpoint_max_amp: float
    midpoint_eff_support: float
    slice_max_amps: list[float] = field(default_factory=list)
    slice_eff_supports: list[float] = field(default_factory=list)


def analyze_krylov_structure(
    hhl: HHLClockMatrix,
    max_steps: int | None = None,
    tol: float = 1e-11,
) -> KrylovAnalysis:
    """Run full-reorthogonalization Lanczos on (A_FK, e_0) and measure Krylov collapse + dispersion."""
    N = hhl.total_dim
    if max_steps is None:
        max_steps = min(N, 2 * hhl.clock_anc_dim + 4)

    Q: list[np.ndarray] = []
    alphas: list[float] = []
    betas: list[float] = []

    q = np.zeros(N, dtype=np.float64)
    q[0] = 1.0
    term_res = 0.0

    for j in range(max_steps):
        Q.append(q)
        w = hhl.apply_dense(q)
        if j > 0:
            w = w - betas[-1] * Q[j - 1]
        a_j = float(np.dot(q, w))
        alphas.append(a_j)
        w = w - a_j * q
        for _ in range(2):
            for q_prev in Q:
                w = w - float(np.dot(q_prev, w)) * q_prev
        b_j = float(np.linalg.norm(w))
        if b_j < tol:
            term_res = b_j
            break
        betas.append(b_j)
        q = w / b_j
    else:
        term_res = betas[-1] if betas else 0.0

    kdim = len(alphas)
    a_arr = np.array(alphas, dtype=np.float64)
    b_arr = np.array(betas[: max(0, kdim - 1)], dtype=np.float64)

    T_mat = np.diag(a_arr)
    if b_arr.size:
        T_mat += np.diag(b_arr, 1) + np.diag(b_arr, -1)
    e0_k = np.zeros(kdim, dtype=np.float64)
    e0_k[0] = 1.0
    inv_00_lanczos = float(np.linalg.solve(T_mat, e0_k)[0])
    inv_00_analytic = hhl.exact_inverse_00_analytic()

    tridiag_err: float | None = None
    if hhl.mode in ("hopping", "laplacian") and hhl.beta_in == 0.0:
        a_th, b_th = hhl.analytic_lanczos_tridiagonal()
        if len(a_th) == kdim:
            tridiag_err = float(
                max(
                    np.max(np.abs(a_arr - a_th)),
                    np.max(np.abs(b_arr - b_th)) if b_arr.size else 0.0,
                )
            )
        else:
            tridiag_err = float("inf")

    num_moments = 2 * hhl.T + 5
    moments = np.empty(num_moments, dtype=np.float64)
    v_m = e0_k.copy()
    for m in range(num_moments):
        moments[m] = float(v_m[0])
        v_m = T_mat @ v_m

    hist = hhl.circuit.history_states()
    slice_max_amps = [float(np.max(np.abs(psi))) for psi in hist]
    slice_eff_supports = [float(1.0 / max(np.sum(psi**4), 1e-30)) for psi in hist]
    mid_t = hhl.T // 2

    pred_bound = 2 * hhl.clock_anc_dim
    return KrylovAnalysis(
        krylov_dim=kdim,
        predicted_dim_bound=pred_bound,
        exact_readout_prob=hhl.circuit.exact_readout_prob(hhl.readout),
        exact_overlap_0=hhl.circuit.exact_overlap_0(),
        condition_number=hhl.kappa,
        inv_00_lanczos=inv_00_lanczos,
        inv_00_analytic=inv_00_analytic,
        inv_00_abs_err=abs(inv_00_lanczos - inv_00_analytic),
        alphas=a_arr,
        betas=b_arr,
        tridiag_max_err=tridiag_err,
        termination_residual=term_res,
        moments=moments,
        midpoint_max_amp=slice_max_amps[mid_t],
        midpoint_eff_support=slice_eff_supports[mid_t],
        slice_max_amps=slice_max_amps,
        slice_eff_supports=slice_eff_supports,
    )


def _apply_hhl_hopping_sparse(
    hhl: HHLClockMatrix,
    keys: np.ndarray,
    vals: np.ndarray,
) -> tuple[np.ndarray, np.ndarray]:
    """Sparse white-box action of A_hop on keys = (t << n) | x without allocating (T+1) 2^n."""
    if hhl.mode != "hopping":
        raise ValueError("Sparse HHL Chebyshev currently implements mode='hopping'")
    if keys.size == 0:
        return np.empty(0, dtype=np.uint64), np.empty(0, dtype=np.float64)

    n = hhl.n_qubits
    n_u64 = np.uint64(n)
    data_mask = np.uint64((1 << n) - 1)
    inv_c = 1.0 / hhl.c

    ts = keys >> n_u64
    xs = keys & data_mask

    key_chunks: list[np.ndarray] = []
    val_chunks: list[np.ndarray] = []

    for t, g in enumerate(hhl.circuit.gates):
        t_u64 = np.uint64(t)
        tp1_u64 = np.uint64(t + 1)

        m_fwd = ts == t_u64
        if np.any(m_fwd):
            nx, nv = hhl.circuit.apply_gate_sparse(xs[m_fwd], vals[m_fwd] * inv_c, g)
            key_chunks.append((tp1_u64 << n_u64) | nx)
            val_chunks.append(nv)

        m_bwd = ts == tp1_u64
        if np.any(m_bwd):
            nx, nv = hhl.circuit.apply_gate_sparse(xs[m_bwd], vals[m_bwd] * inv_c, g)
            key_chunks.append((t_u64 << n_u64) | nx)
            val_chunks.append(nv)

    T_u64 = np.uint64(hhl.T)
    m_T = ts == T_u64
    if np.any(m_T):
        xT = xs[m_T]
        vT = vals[m_T]
        if hhl.readout == "all_zero":
            hit = xT == 0
        else:
            msb = np.uint64(1 << (n - 1))
            hit = (xT & msb) != 0
        if np.any(hit):
            key_chunks.append((T_u64 << n_u64) | xT[hit])
            val_chunks.append(vT[hit] * (hhl.gamma * inv_c))

    if not key_chunks:
        return np.empty(0, dtype=np.uint64), np.empty(0, dtype=np.float64)
    return np.concatenate(key_chunks), np.concatenate(val_chunks)


def chebyshev_hhl_exact(hhl: HHLClockMatrix, odd_coeffs: np.ndarray) -> float:
    """Exact untruncated Chebyshev contraction <e_0| p(A_FK) |e_0> on HHLClockMatrix."""
    N = hhl.total_dim
    w_prev = np.zeros(N, dtype=np.float64)
    w_prev[0] = 1.0
    w_curr = hhl.apply_dense(w_prev)
    est = float(odd_coeffs[0] * w_curr[0])
    max_deg = 2 * len(odd_coeffs) - 1
    for deg in range(2, max_deg + 1):
        w_next = 2.0 * hhl.apply_dense(w_curr) - w_prev
        if deg & 1:
            est += float(odd_coeffs[(deg - 1) // 2] * w_next[0])
        w_prev, w_curr = w_curr, w_next
    return est


def chebyshev_hhl_truncated(
    hhl: HHLClockMatrix,
    odd_coeffs: np.ndarray,
    max_states: int,
    amp_tol: float = 0.0,
) -> ChebyshevTruncResult:
    """White-box sparse computational-basis top-M Chebyshev contraction on A_hop."""
    w_prev_keys = np.array([0], dtype=np.uint64)
    w_prev_vals = np.array([1.0], dtype=np.float64)

    raw_k, raw_v = _apply_hhl_hopping_sparse(hhl, w_prev_keys, w_prev_vals)
    w_curr_keys, w_curr_vals, pre_nnz, drop_l2, ret_frac = _combine_and_prune_1d(
        raw_k, raw_v, max_states, amp_tol
    )

    def _amp0(ks: np.ndarray, vs: np.ndarray) -> float:
        hits = np.flatnonzero(ks == 0)
        return float(np.sum(vs[hits])) if hits.size else 0.0

    est = float(odd_coeffs[0] * _amp0(w_curr_keys, w_curr_vals))
    peak_unpruned = pre_nnz
    total_dropped = drop_l2
    ret_fracs = [ret_frac]

    max_deg = 2 * len(odd_coeffs) - 1
    for deg in range(2, max_deg + 1):
        ax_k, ax_v = _apply_hhl_hopping_sparse(hhl, w_curr_keys, w_curr_vals)
        comb_k = np.concatenate([ax_k, w_prev_keys])
        comb_v = np.concatenate([2.0 * ax_v, -w_prev_vals])
        w_next_keys, w_next_vals, pre_nnz, drop_l2, ret_frac = _combine_and_prune_1d(
            comb_k, comb_v, max_states, amp_tol
        )
        peak_unpruned = max(peak_unpruned, pre_nnz)
        total_dropped += drop_l2
        ret_fracs.append(ret_frac)
        if deg & 1:
            est += float(odd_coeffs[(deg - 1) // 2] * _amp0(w_next_keys, w_next_vals))
        w_prev_keys, w_prev_vals = w_curr_keys, w_curr_vals
        w_curr_keys, w_curr_vals = w_next_keys, w_next_vals

    return ChebyshevTruncResult(
        estimate=est,
        degree=max_deg,
        budget=max_states,
        peak_unpruned_terms=peak_unpruned,
        total_dropped_l2=total_dropped,
        mean_retained_l2_frac=float(np.mean(ret_fracs)),
        final_terms=int(w_curr_keys.size),
    )


def chebyshev_hhl_per_slice_truncated(
    hhl: HHLClockMatrix,
    odd_coeffs: np.ndarray,
    max_states_per_slice: int,
    amp_tol: float = 0.0,
) -> ChebyshevTruncResult:
    """Variant keeping top-M computational basis states *per clock slice t* at each step.

    Eliminates clock-budget starvation so that failure isolates purely the data-register
    2^{-n/2} dispersion barrier at midpoint t = T/2.
    """
    n = hhl.n_qubits
    n_u64 = np.uint64(n)

    def _prune_per_slice(
        keys: np.ndarray, vals: np.ndarray
    ) -> tuple[np.ndarray, np.ndarray, int, float, float]:
        mkeys, mvals, pre_nnz, _, _ = _combine_and_prune_1d(keys, vals, None, amp_tol)
        if mkeys.size == 0:
            return mkeys, mvals, 0, 0.0, 1.0
        total_sq = float(np.dot(mvals, mvals))
        ts = mkeys >> n_u64
        kept_k_parts: list[np.ndarray] = []
        kept_v_parts: list[np.ndarray] = []
        uniq_t = np.unique(ts)
        for t in uniq_t:
            mask = ts == t
            tk = mkeys[mask]
            tv = mvals[mask]
            if tk.size > max_states_per_slice:
                top = np.argpartition(np.abs(tv), tk.size - max_states_per_slice)[
                    tk.size - max_states_per_slice :
                ]
                tk = tk[top]
                tv = tv[top]
            kept_k_parts.append(tk)
            kept_v_parts.append(tv)
        kk = np.concatenate(kept_k_parts)
        kv = np.concatenate(kept_v_parts)
        kept_sq = float(np.dot(kv, kv))
        return (
            kk,
            kv,
            pre_nnz,
            math.sqrt(max(0.0, total_sq - kept_sq)),
            kept_sq / max(total_sq, 1e-30),
        )

    w_prev_keys = np.array([0], dtype=np.uint64)
    w_prev_vals = np.array([1.0], dtype=np.float64)

    raw_k, raw_v = _apply_hhl_hopping_sparse(hhl, w_prev_keys, w_prev_vals)
    w_curr_keys, w_curr_vals, pre_nnz, drop_l2, ret_frac = _prune_per_slice(raw_k, raw_v)

    def _amp0(ks: np.ndarray, vs: np.ndarray) -> float:
        hits = np.flatnonzero(ks == 0)
        return float(np.sum(vs[hits])) if hits.size else 0.0

    est = float(odd_coeffs[0] * _amp0(w_curr_keys, w_curr_vals))
    peak_unpruned = pre_nnz
    total_dropped = drop_l2
    ret_fracs = [ret_frac]

    max_deg = 2 * len(odd_coeffs) - 1
    for deg in range(2, max_deg + 1):
        ax_k, ax_v = _apply_hhl_hopping_sparse(hhl, w_curr_keys, w_curr_vals)
        comb_k = np.concatenate([ax_k, w_prev_keys])
        comb_v = np.concatenate([2.0 * ax_v, -w_prev_vals])
        w_next_keys, w_next_vals, pre_nnz, drop_l2, ret_frac = _prune_per_slice(comb_k, comb_v)
        peak_unpruned = max(peak_unpruned, pre_nnz)
        total_dropped += drop_l2
        ret_fracs.append(ret_frac)
        if deg & 1:
            est += float(odd_coeffs[(deg - 1) // 2] * _amp0(w_next_keys, w_next_vals))
        w_prev_keys, w_prev_vals = w_curr_keys, w_curr_vals
        w_curr_keys, w_curr_vals = w_next_keys, w_next_vals

    return ChebyshevTruncResult(
        estimate=est,
        degree=max_deg,
        budget=max_states_per_slice,
        peak_unpruned_terms=peak_unpruned,
        total_dropped_l2=total_dropped,
        mean_retained_l2_frac=float(np.mean(ret_fracs)),
        final_terms=int(w_curr_keys.size),
    )


def build_edge_aligned_frustrated_hamiltonian(
    n_qubits: int,
    kappa: float,
    seed: int = 0,
) -> RealPauliSum:
    """Frustrated non-commuting 2-local Pauli Hamiltonian with |0^n> aligned near lambda_min = 1/kappa.

    Combines a ferromagnetic ZZ/Z backbone favoring |0^n> with frustrated transverse
    X_i, X_i X_{i+1}, (XZ)_i (XZ)_{i+1} and antiferromagnetic next-nearest-neighbor Z_i Z_{i+2}
    interactions, then sets A = alpha I + beta H_local with exact spec(A) subset [1/kappa, 1].
    """
    rng = np.random.default_rng(seed)
    xm: list[int] = []
    zm: list[int] = []
    cf: list[float] = []

    def bit(q: int) -> int:
        return 1 << (n_qubits - 1 - (q % n_qubits))

    for i in range(n_qubits):
        bi, bj, bk = bit(i), bit(i + 1), bit(i + 2)
        xm.append(0); zm.append(bi); cf.append(-float(rng.uniform(0.6, 1.0)))
        xm.append(0); zm.append(bi | bj); cf.append(-float(rng.uniform(0.7, 1.1)))
        xm.append(bi); zm.append(0); cf.append(float(rng.uniform(0.6, 1.0)))
        xm.append(bi | bj); zm.append(0); cf.append(float(rng.uniform(0.4, 0.8) * rng.choice([-1.0, 1.0])))
        xm.append(bi | bj); zm.append(bi | bj); cf.append(float(rng.uniform(0.4, 0.8) * rng.choice([-1.0, 1.0])))
        if n_qubits >= 4:
            xm.append(0); zm.append(bi | bk); cf.append(float(rng.uniform(0.3, 0.6)))

    H = RealPauliSum(n_qubits, xm, zm, cf)
    evals = H.exact_spectrum()
    lmin, lmax = float(evals[0]), float(evals[-1])
    beta = (1.0 - 1.0 / kappa) / (lmax - lmin)
    alpha = 1.0 - beta * lmax
    return H.affine_transform(alpha, beta)


def build_ccz_scrambler_gates(
    n_qubits: int,
    num_targets: int = 3,
    toffolis_per_target: int = 2,
    seed: int = 0,
) -> list[OrthogonalGate]:
    """Pure {Toffoli, H} non-Clifford cubic-phase IQP scrambler.

    Applies H^{otimes n}, then multiple CCZ(c1, c2, t) = H(t) Toffoli(c1, c2, t) H(t)
    blocks (sharing H(t) brackets across Toffolis targeting t), followed by a partial/full
    Hadamard mixing layer so midpoint states have multi-valued non-Clifford amplitudes ~ 2^{-n/2}.
    """
    if n_qubits < 3:
        raise ValueError("CCZ scrambler requires n_qubits >= 3")
    rng = np.random.default_rng(seed)
    gates: list[OrthogonalGate] = [OrthogonalGate("H", (q,)) for q in range(n_qubits)]
    targets = [int(q) for q in rng.choice(n_qubits, size=min(num_targets, n_qubits), replace=False)]
    for t in targets:
        gates.append(OrthogonalGate("H", (t,)))
        others = [q for q in range(n_qubits) if q != t]
        for _ in range(toffolis_per_target):
            c1, c2 = [int(x) for x in rng.choice(others, size=2, replace=False)]
            gates.append(OrthogonalGate("TOFFOLI", (c1, c2, t)))
        gates.append(OrthogonalGate("H", (t,)))
    # Mix with Hadamards on the chosen targets + one extra qubit to generate multi-valued Gauss sums
    mix_qubits = list(targets)
    for q in range(n_qubits):
        if q not in mix_qubits and len(mix_qubits) < min(n_qubits, num_targets + 2):
            mix_qubits.append(q)
    for q in mix_qubits:
        gates.append(OrthogonalGate("H", (q,)))
    return gates
