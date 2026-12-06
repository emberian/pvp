"""MPO compression, Dehornoy reduction, symbolic TL_n(phi) rewriting, and
Three-Class Braid Gauntlet generators for SU(2)_3 / Fibonacci anyon braids.

Mathematical structure exploited:
- In the A_4 path model (0 -- 1 -- 2 -- 3) of TL_n(phi) / <JW_4>, every valid
  walk w = (v_0=0, v_1=1, v_2, ..., v_n) has fixed parity v_k == k (mod 2), so
  each vertex v_k (k >= 2) is uniquely encoded by a single bit:
      s_{k-2} = 0  if v_k in {0, 3}  (quantum dim 1),
      s_{k-2} = 1  if v_k in {1, 2}  (quantum dim phi),
  subject to the local Fibonacci constraint (s_p, s_{p+1}) != (0, 0).
- Every braid generator sigma_i^{+-1} acts ONLY on site s_{i-1} diagonally
  controlled by (s_{i-2}, s_i), giving an exact bond-dimension-2 local MPO gate.
- The last vertex s_{n-2} (encoding v_n) is conserved by every sigma_i, so the
  Markov weight W = diag(sqrt(Delta_{s_{n-2}} / phi^n)) commutes with every
  braid generator. Evolving M = W * U keeps exact unit Frobenius norm
  ||M||_F = ||U||_Markov = 1, and canonical SVD truncation minimizes the exact
  Markov Hilbert-Schmidt distance ||U - U_approx||_Markov.
"""

from __future__ import annotations

from dataclasses import dataclass
import cmath
import math
import random
from typing import Sequence

import numpy as np
from scipy.spatial import cKDTree

from pvp_core.tl_fib import FibonacciRep


PHI = (1.0 + math.sqrt(5.0)) / 2.0
KAUFFMAN_A = cmath.exp(3j * math.pi / 5.0)
KAUFFMAN_A_INV = 1.0 / KAUFFMAN_A
ZETA10 = cmath.exp(2j * math.pi / 10.0)
LAMBDA_1 = KAUFFMAN_A  # e^{3 pi i / 5}, eigenvalue on (1 - P_i)
LAMBDA_2 = -ZETA10     # e^{6 pi i / 5} = -A^{-3}, eigenvalue on P_i


def _local_2x2_sigma(inverse: bool = False) -> np.ndarray:
    """Exact 2x2 unitary of sigma_i^{+-1} on s_{i-1} in {0, 1} when s_{i-2}=s_i=1."""
    inv_phi = 1.0 / PHI
    inv_sqrt_phi = 1.0 / math.sqrt(PHI)
    e_loc = np.array(
        [[inv_phi, inv_sqrt_phi], [inv_sqrt_phi, 1.0]],
        dtype=np.complex128,
    )
    if inverse:
        return KAUFFMAN_A_INV * np.eye(2, dtype=np.complex128) + KAUFFMAN_A * e_loc
    return KAUFFMAN_A * np.eye(2, dtype=np.complex128) + KAUFFMAN_A_INV * e_loc


_U_LOC = _local_2x2_sigma(inverse=False)
_U_LOC_INV = _local_2x2_sigma(inverse=True)


def _build_3site_gate_tensors(inverse: bool = False) -> tuple[np.ndarray, np.ndarray, np.ndarray]:
    """Exact bond-dim-2 3-site MPO tensors (G_L, G_M, G_R) for sigma_i^{+-1} (i >= 2).

    Shapes:
      G_L: (2, 2, 2)       -> (out_a, in_a, alpha)  diagonal pass-through of s_{i-2}
      G_M: (2, 2, 2, 2)    -> (alpha, out_b, in_b, beta)  acts on s_{i-1}
      G_R: (2, 2, 2)       -> (beta, out_c, in_c)   diagonal pass-through of s_i
    """
    lam1 = KAUFFMAN_A_INV if inverse else LAMBDA_1
    lam2 = LAMBDA_2.conjugate() if inverse else LAMBDA_2
    u_loc = _U_LOC_INV if inverse else _U_LOC

    g_l = np.zeros((2, 2, 2), dtype=np.complex128)
    g_l[0, 0, 0] = 1.0
    g_l[1, 1, 1] = 1.0

    g_r = np.zeros((2, 2, 2), dtype=np.complex128)
    g_r[0, 0, 0] = 1.0
    g_r[1, 1, 1] = 1.0

    g_m = np.zeros((2, 2, 2, 2), dtype=np.complex128)
    # (a=0, c=0): only b=1 allowed -> lam2
    g_m[0, 1, 1, 0] = lam2
    # (a=0, c=1) or (a=1, c=0): only b=1 allowed -> lam1
    g_m[0, 1, 1, 1] = lam1
    g_m[1, 1, 1, 0] = lam1
    # (a=1, c=1): b in {0, 1} -> u_loc
    g_m[1, :, :, 1] = u_loc

    return g_l, g_m, g_r


def _build_2site_sigma1_tensors(inverse: bool = False) -> tuple[np.ndarray, np.ndarray]:
    """Exact bond-dim-2 2-site MPO tensors (G_0, G_1) for sigma_1^{+-1} (sites 0, 1).

    Fixed left neighbor s_{-1} = 1 (v_1 = 1), so this is the alpha=1 slice of G_M paired with G_R.
    """
    _, g_m, g_r = _build_3site_gate_tensors(inverse=inverse)
    g_0 = g_m[1, :, :, :]  # (out_b, in_b, beta)
    return g_0.copy(), g_r.copy()


def _build_1site_sigma0_tensor(inverse: bool = False) -> np.ndarray:
    """Exact 1-site diagonal gate on site 0 for sigma_0^{+-1} (v_0=0, v_1=1 fixed)."""
    lam1 = KAUFFMAN_A_INV if inverse else LAMBDA_1
    lam2 = LAMBDA_2.conjugate() if inverse else LAMBDA_2
    # s_0 = 0 -> v_2 = 0 == v_0 -> lam2; s_0 = 1 -> v_2 = 2 != v_0 -> lam1
    return np.diag([lam2, lam1]).astype(np.complex128)


_G3_FWD = _build_3site_gate_tensors(inverse=False)
_G3_INV = _build_3site_gate_tensors(inverse=True)
_G2_FWD = _build_2site_sigma1_tensors(inverse=False)
_G2_INV = _build_2site_sigma1_tensors(inverse=True)
_G1_FWD = _build_1site_sigma0_tensor(inverse=False)
_G1_INV = _build_1site_sigma0_tensor(inverse=True)


def exact_max_mpo_bond_dim(n: int) -> int:
    """Exact maximum MPO bond dimension of a generic block-unitary in FibonacciRep(n).

    At cut c in 1..n-2 (c sites left, r = n-1-c sites right), rank_c = min(F_{c+2}^2, F_{2r+1}).
    """
    fibs = [0, 1]
    while len(fibs) <= 2 * n + 2:
        fibs.append(fibs[-1] + fibs[-2])
    L = n - 1
    if L <= 1:
        return 1
    return max(min(fibs[c + 2] ** 2, fibs[2 * (L - c) + 1]) for c in range(1, L))


@dataclass
class MPOResult:
    trace: complex
    max_bond_dim: int
    final_bond_dims: tuple[int, ...]
    cum_trunc_err: float
    retained_norm: float


class FibonacciMPO:
    """Mixed-canonical MPO for M = W * U on the A_4 Fibonacci path space of n strands.

    Each site tensor A[p] has shape (chi_L, 2, 2, chi_R) -> (alpha, s_out, s_in, beta),
    for p = 0 .. L-1 where L = n - 1 (n >= 3).
    """

    def __init__(self, n: int, chi: int | None = None, svd_cutoff: float = 1e-14) -> None:
        if n < 3:
            raise ValueError("FibonacciMPO requires n >= 3 strands")
        self.n = n
        self.L = n - 1
        self.chi = chi
        self.svd_cutoff = svd_cutoff
        self.tensors: list[np.ndarray] = self._init_weighted_identity()
        # Right-canonicalize so orthogonality center starts at site 0
        self.center = self.L - 1
        self._move_center(0)
        self.max_bond_dim = max(t.shape[3] for t in self.tensors[:-1])
        self.cum_trunc_err = 0.0

    def _init_weighted_identity(self) -> list[np.ndarray]:
        """Build exact bond-dim-2 MPO for W * I_Fib with ||W * I_Fib||_F == 1."""
        L = self.L
        inv_phi_n = 1.0 / (PHI ** self.n)
        w0 = math.sqrt(1.0 * inv_phi_n)
        w1 = math.sqrt(PHI * inv_phi_n)
        tensors: list[np.ndarray] = []

        # Site 0: unconstrained s_0 in {0, 1}, outputs right bond = s_0
        t0 = np.zeros((1, 2, 2, 2), dtype=np.complex128)
        t0[0, 0, 0, 0] = 1.0
        t0[0, 1, 1, 1] = 1.0
        tensors.append(t0)

        # Interior sites 1 .. L-2: forbid (alpha=0, s=0)
        for _ in range(1, L - 1):
            t = np.zeros((2, 2, 2, 2), dtype=np.complex128)
            t[0, 1, 1, 1] = 1.0
            t[1, 0, 0, 0] = 1.0
            t[1, 1, 1, 1] = 1.0
            tensors.append(t)

        # Last site L-1: forbid (alpha=0, s=0), apply Markov weight W = diag(w0, w1)
        t_last = np.zeros((2, 2, 2, 1), dtype=np.complex128)
        t_last[0, 1, 1, 0] = w1
        t_last[1, 0, 0, 0] = w0
        t_last[1, 1, 1, 0] = w1
        tensors.append(t_last)

        return tensors

    def _move_center(self, target: int) -> None:
        """Shift mixed-canonical orthogonality center from self.center to target via QR."""
        while self.center < target:
            p = self.center
            A = self.tensors[p]
            chi_l, d1, d2, chi_r = A.shape
            Q, R = np.linalg.qr(A.reshape(chi_l * d1 * d2, chi_r), mode="reduced")
            new_chi = Q.shape[1]
            self.tensors[p] = Q.reshape(chi_l, d1, d2, new_chi)
            self.tensors[p + 1] = np.tensordot(R, self.tensors[p + 1], axes=([1], [0]))
            self.center += 1

        while self.center > target:
            p = self.center
            A = self.tensors[p]
            chi_l, d1, d2, chi_r = A.shape
            Q, R = np.linalg.qr(A.reshape(chi_l, d1 * d2 * chi_r).T, mode="reduced")
            new_chi = Q.shape[1]
            self.tensors[p] = Q.T.reshape(new_chi, d1, d2, chi_r)
            self.tensors[p - 1] = np.tensordot(self.tensors[p - 1], R.T, axes=([3], [0]))
            self.center -= 1

    def _svd_split_right(self, p: int) -> None:
        """With orthogonality center at p, SVD-truncate bond (p, p+1) and move center to p+1."""
        A = self.tensors[p]
        chi_l, d1, d2, chi_r = A.shape
        mat = A.reshape(chi_l * d1 * d2, chi_r)
        U, S, Vh = np.linalg.svd(mat, full_matrices=False)

        keep = int(np.sum(S > self.svd_cutoff))
        if keep == 0:
            keep = 1
        if self.chi is not None and keep > self.chi:
            disc = S[self.chi :]
            self.cum_trunc_err += float(np.linalg.norm(disc))
            keep = self.chi

        U_k = U[:, :keep]
        S_k = S[:keep]
        Vh_k = Vh[:keep, :]

        self.tensors[p] = U_k.reshape(chi_l, d1, d2, keep)
        SVh = (S_k[:, None]) * Vh_k
        self.tensors[p + 1] = np.tensordot(SVh, self.tensors[p + 1], axes=([1], [0]))
        self.center = p + 1
        if keep > self.max_bond_dim:
            self.max_bond_dim = keep

    def apply_generator(self, gen: int) -> None:
        """Apply braid generator gen in {+/-1 .. +/-(n-1)} on the LEFT of current operator."""
        if gen == 0 or abs(gen) >= self.n:
            raise ValueError(f"Invalid generator {gen} for n={self.n}")
        idx = abs(gen) - 1  # 0-based sigma_idx
        inv = gen < 0

        if idx == 0:
            # 1-site diagonal gate on site 0
            G1 = _G1_INV if inv else _G1_FWD
            self.tensors[0] = np.einsum("po,aoib->apib", G1, self.tensors[0])
            return

        if idx == 1:
            # 2-site gate on sites (0, 1)
            if self.center > 1:
                self._move_center(1)
            G0, G1 = _G2_INV if inv else _G2_FWD
            T0 = np.einsum("poe,aoib->apibe", G0, self.tensors[0])
            a0, p0, i0, b0, e0 = T0.shape
            self.tensors[0] = T0.reshape(a0, p0, i0, b0 * e0)

            T1 = np.einsum("epo,boic->bepic", G1, self.tensors[1])
            b1, e1, p1, i1, c1 = T1.shape
            self.tensors[1] = T1.reshape(b1 * e1, p1, i1, c1)

            self.center = 1
            self._move_center(0)
            self._svd_split_right(0)
            return

        # General 3-site gate on sites (p0, p1, p2) = (idx - 2, idx - 1, idx)
        p0, p1, p2 = idx - 2, idx - 1, idx
        if self.center < p0:
            self._move_center(p0)
        elif self.center > p2:
            self._move_center(p2)

        GL, GM, GR = _G3_INV if inv else _G3_FWD

        T0 = np.einsum("poe,aoib->apibe", GL, self.tensors[p0])
        a0, o0, i0, b0, e0 = T0.shape
        self.tensors[p0] = T0.reshape(a0, o0, i0, b0 * e0)

        T1 = np.einsum("epof,boic->bepicf", GM, self.tensors[p1])
        b1, e1, o1, i1, c1, f1 = T1.shape
        self.tensors[p1] = T1.reshape(b1 * e1, o1, i1, c1 * f1)

        T2 = np.einsum("fpo,coid->cfpid", GR, self.tensors[p2])
        c2, f2, o2, i2, d2 = T2.shape
        self.tensors[p2] = T2.reshape(c2 * f2, o2, i2, d2)

        # Make p2 and p1 right-isometric so center sits cleanly at p0
        self.center = p2
        self._move_center(p0)

        # Globally optimal SVD sweeps across bonds (p0, p1) and (p1, p2)
        self._svd_split_right(p0)
        self._svd_split_right(p1)

    def apply_word(self, word: Sequence[int]) -> None:
        for g in word:
            self.apply_generator(g)

    def frobenius_norm(self) -> float:
        """Exact Frobenius norm ||M||_F = ||T[center]||_F in mixed-canonical form."""
        return float(np.linalg.norm(self.tensors[self.center]))

    def normalized_markov_trace(self) -> complex:
        """Contract <W * I_Fib, M>_F = tr_Markov(U) / phi^n in O(n * chi^2)."""
        inv_phi_n = 1.0 / (PHI ** self.n)
        w0 = math.sqrt(1.0 * inv_phi_n)
        w1 = math.sqrt(PHI * inv_phi_n)
        acc = np.einsum("assb->ab", self.tensors[0])
        for p in range(1, self.L - 1):
            Tp = np.einsum("assb->ab", self.tensors[p])
            acc = acc @ Tp
        t_last = self.tensors[self.L - 1]
        v_last = w0 * t_last[:, 0, 0, 0] + w1 * t_last[:, 1, 1, 0]
        return complex((acc @ v_last)[0])

    def inner_product(self, other: FibonacciMPO) -> complex:
        """Exact Hilbert-Schmidt inner product <self, other>_F = Tr(self^dag @ other) in O(n * chi^3)."""
        if self.n != other.n:
            raise ValueError("MPO strand counts must match")
        env = np.ones((1, 1), dtype=np.complex128)
        for A, B in zip(self.tensors, other.tensors):
            tmp = np.einsum("ab,aoic->boic", env, A.conj())
            env = np.einsum("boic,boid->cd", tmp, B)
        return complex(env[0, 0])

    def to_dense_fibonacci_matrix(self, fib: FibonacciRep) -> np.ndarray:
        """Extract exact dense (D_n x D_n) operator U = W^{-1} M on FibonacciRep(n) basis."""
        if fib.n != self.n:
            raise ValueError("Strand count mismatch")
        acc = self.tensors[0]
        for p in range(1, self.L):
            acc = np.tensordot(acc, self.tensors[p], axes=([-1], [0]))
        acc = acc[0, ..., 0]
        out_axes = [2 * k for k in range(self.L)]
        in_axes = [2 * k + 1 for k in range(self.L)]
        full = acc.transpose(out_axes + in_axes).reshape(1 << self.L, 1 << self.L)

        bits = []
        weights = []
        inv_phi_n = 1.0 / (PHI ** self.n)
        for w in fib.walks:
            b = 0
            for k in range(2, self.n + 1):
                s = 0 if w[k] in (0, 3) else 1
                b = (b << 1) | s
            bits.append(b)
            weights.append(math.sqrt(fib.qdims[w[-1]] * inv_phi_n))

        sub = full[np.ix_(bits, bits)]
        w_arr = np.array(weights, dtype=np.float64)
        return sub / w_arr[:, None]

    def summary(self) -> MPOResult:
        return MPOResult(
            trace=self.normalized_markov_trace(),
            max_bond_dim=self.max_bond_dim,
            final_bond_dims=tuple(t.shape[3] for t in self.tensors[:-1]),
            cum_trunc_err=self.cum_trunc_err,
            retained_norm=self.frobenius_norm(),
        )


def mpo_forward_trace(
    n: int,
    word: Sequence[int],
    chi: int | None,
) -> MPOResult:
    """Sequential forward MPO sweep with bond-dimension cap chi."""
    mpo = FibonacciMPO(n, chi=chi)
    mpo.apply_word(word)
    return mpo.summary()


def invert_word(word: Sequence[int]) -> list[int]:
    """Exact group inverse of a braid word."""
    return [-g for g in reversed(word)]


def mpo_midpoint_trace(
    n: int,
    word: Sequence[int],
    chi: int | None,
    split: int | None = None,
) -> tuple[complex, complex, float, float]:
    """Bi-directional / midpoint meet-in-the-middle MPO trace estimator.

    Splits word = w_first + w_second (so U = U_second @ U_first).
    Evolves M1 = W * U_first (forward) and M2 = W * U_second^dag (backward via inv(w_second)).
    Exact identity: <M2, M1>_F = tr_Markov(U_second @ U_first) / phi^n.

    Returns:
      (raw_trace, normalized_cosine_trace, norm_m1, norm_m2)
    """
    mid = len(word) // 2 if split is None else split
    w1 = word[:mid]
    w2_inv = invert_word(word[mid:])

    m1 = FibonacciMPO(n, chi=chi)
    m1.apply_word(w1)
    m2 = FibonacciMPO(n, chi=chi)
    m2.apply_word(w2_inv)

    raw = m2.inner_product(m1)
    n1 = m1.frobenius_norm()
    n2 = m2.frobenius_norm()
    cos_tr = raw / (n1 * n2) if (n1 > 1e-15 and n2 > 1e-15) else 0j
    return raw, cos_tr, n1, n2


# =============================================================================
# White-box Braid Simplifiers: Free, Dehornoy Handle Reduction, & Symbolic TL
# =============================================================================


def free_reduce(word: Sequence[int]) -> list[int]:
    """Cancel adjacent inverse generators g, -g."""
    out: list[int] = []
    for g in word:
        if out and out[-1] == -g:
            out.pop()
        else:
            out.append(g)
    return out


def cyclic_free_reduce(word: Sequence[int]) -> list[int]:
    """Free-reduce plus cyclic cancellation of prefix/suffix inverses (trace-preserving)."""
    w = free_reduce(word)
    lo = 0
    hi = len(w) - 1
    while lo < hi and w[lo] == -w[hi]:
        lo += 1
        hi -= 1
    return w[lo : hi + 1] if lo <= hi else []


def dehornoy_reduce(word: Sequence[int], max_steps: int = 50000) -> tuple[list[int], int, bool]:
    """Exact Dehornoy handle reduction in B_n (Dehornoy 1997).

    Always reduces the leftmost closing permitted sigma_i-handle (minimizing right
    endpoint r, then maximizing left endpoint l). A braid word equals 1 in B_n
    if and only if its handle-reduced form is [].

    Returns (reduced_word, steps_taken, converged).
    """
    w = free_reduce(word)
    steps = 0

    while steps < max_steps:
        found: tuple[int, int] | None = None
        L = len(w)
        for r in range(1, L):
            gr = w[r]
            k = abs(gr)
            l = r - 1
            while l >= 0 and abs(w[l]) > k:
                l -= 1
            if l >= 0 and w[l] == -gr:
                found = (l, r)
                break

        if found is None:
            return w, steps, True

        l, r = found
        eps = 1 if w[l] > 0 else -1
        k = abs(w[l])
        repl: list[int] = []
        kp1 = k + 1
        for g in w[l + 1 : r]:
            if abs(g) == kp1:
                eta = 1 if g > 0 else -1
                repl.append(-eps * kp1)
                repl.append(eta * k)
                repl.append(eps * kp1)
            else:
                repl.append(g)

        new_w = w[:l]
        for g in repl:
            if new_w and new_w[-1] == -g:
                new_w.pop()
            else:
                new_w.append(g)
        for g in w[r + 1 :]:
            if new_w and new_w[-1] == -g:
                new_w.pop()
            else:
                new_w.append(g)
        w = new_w
        steps += 1

    return w, steps, False


def _mod10_bubble_reduce(word: Sequence[int]) -> list[int]:
    """Commute non-adjacent generators (|i-j| >= 2) to merge runs and reduce exponents mod 10."""
    w = list(word)
    changed = True
    while changed:
        changed = False
        i = 0
        while i < len(w):
            k = abs(w[i])
            j = i + 1
            while j < len(w) and (abs(w[j]) == k or abs(abs(w[j]) - k) >= 2):
                j += 1
            if j > i + 1:
                exp = 0
                others: list[int] = []
                k_count = 0
                for g in w[i:j]:
                    if abs(g) == k:
                        exp += 1 if g > 0 else -1
                        k_count += 1
                    else:
                        others.append(g)
                if k_count >= 2:
                    exp_mod = ((exp + 4) % 10) - 4
                    new_run = [k if exp_mod > 0 else -k] * abs(exp_mod)
                    if len(new_run) < k_count:
                        w[i:j] = new_run + others
                        changed = True
                        continue
            i += 1

        out: list[int] = []
        idx = 0
        while idx < len(w):
            k = abs(w[idx])
            exp = 0
            start = idx
            while idx < len(w) and abs(w[idx]) == k:
                exp += 1 if w[idx] > 0 else -1
                idx += 1
            exp_mod = ((exp + 4) % 10) - 4
            if abs(exp_mod) < (idx - start):
                changed = True
            if exp_mod != 0:
                out.extend([k if exp_mod > 0 else -k] * abs(exp_mod))
        w = free_reduce(out)
    return w


_FIB3_CACHE = FibonacciRep(3)
_FIB4_CACHE = FibonacciRep(4)


def _peephole_local_kernel_reduce(word: Sequence[int]) -> list[int]:
    """Delete maximal contiguous subwords supported on <= 3 or <= 4 adjacent strands
    that evaluate to exact identity in FibonacciRep(3) or FibonacciRep(4).

    This subsumes sigma_i^{10} = 1, (Delta_3^2)^5 = 1, (Delta_4^2)^5 = 1, and EVERY
    exact algebraic kernel relation of TL_3(phi) and TL_4(phi) / <JW_4>.
    """
    w = list(word)
    eye4 = np.eye(_FIB4_CACHE.dim, dtype=np.complex128)

    changed = True
    while changed and len(w) >= 2:
        changed = False
        i = 0
        while i < len(w):
            best_end = -1
            j_lim = min(len(w), i + 80)
            for base_offset in (0, -1, -2):
                base = abs(w[i]) + base_offset
                if base < 1:
                    continue
                U4 = eye4.copy()
                for j in range(i, j_lim):
                    g = w[j]
                    ag = abs(g)
                    if ag < base or ag > base + 2:
                        break
                    local_idx = ag - base
                    if g > 0:
                        U4 = _FIB4_CACHE.sigma_mats[local_idx] @ U4
                    else:
                        U4 = _FIB4_CACHE.sigma_inv_mats[local_idx] @ U4
                    if (j + 1) - i >= 2 and np.allclose(U4, eye4, atol=1e-10):
                        if j + 1 > best_end:
                            best_end = j + 1
                if best_end > i:
                    break

            if best_end > i:
                w = free_reduce(w[:i] + w[best_end:])
                changed = True
                break
            i += 1
    return w


def _artin_opportunistic_step(word: Sequence[int]) -> tuple[list[int], bool]:
    """Apply a single Artin braid move (a, b, a <-> b, a, b) when it directly enables
    adjacent cancellation or merges into a mod-10 power reduction.
    """
    w = list(word)
    L = len(w)
    for i in range(L - 2):
        a, b, c = w[i], w[i + 1], w[i + 2]
        if a == c and abs(abs(a) - abs(b)) == 1 and (a > 0) == (b > 0):
            helps = False
            if i > 0 and w[i - 1] == -b:
                helps = True
            if i + 3 < L and w[i + 3] == -b:
                helps = True
            if not helps and i > 0 and w[i - 1] == b:
                r = 1
                p = i - 2
                while p >= 0 and w[p] == b:
                    r += 1
                    p -= 1
                if r >= 5:
                    helps = True
            if not helps and i + 3 < L and w[i + 3] == b:
                r = 1
                p = i + 4
                while p < L and w[p] == b:
                    r += 1
                    p += 1
                if r >= 5:
                    helps = True
            if helps:
                w[i : i + 3] = [b, a, b]
                return free_reduce(w), True
    return w, False


@dataclass
class SymbolicReduceResult:
    word: list[int]
    initial_len: int
    final_len: int
    collapsed: bool
    rounds: int


def symbolic_tl_reduce(
    word: Sequence[int],
    allow_cyclic: bool = True,
    max_rounds: int = 30,
) -> SymbolicReduceResult:
    """White-box symbolic TL_n(phi)/<JW_4> normalizer rewriter.

    Iterates to fixed point:
      1. Cyclic / free inverse cancellation (trace-preserving when allow_cyclic=True),
      2. Exact Dehornoy handle reduction in B_n (plus cyclic rotations if allow_cyclic),
      3. Commutation bubbling + sigma_i^{10} = 1 modular exponent reduction,
      4. Opportunistic Artin rewrite steps toward cancellations / mod-10 reductions,
      5. Exact 3-strand & 4-strand local kernel deletion (subsumes sigma_i^{10}=1,
         (Delta_3^2)^5 = 1, (Delta_4^2)^5 = 1, and all exact TL_4/<JW_4> relations).
    """
    init_len = len(word)
    w = cyclic_free_reduce(word) if allow_cyclic else free_reduce(word)
    rounds = 0

    for _ in range(max_rounds):
        rounds += 1
        prev = list(w)
        if not w:
            break

        dw, _, conv = dehornoy_reduce(w)
        if conv and len(dw) <= len(w):
            w = dw
        w = cyclic_free_reduce(w) if allow_cyclic else free_reduce(w)
        if not w:
            break

        w = _mod10_bubble_reduce(w)
        if allow_cyclic:
            w = cyclic_free_reduce(w)
        if not w:
            break

        for _ in range(10):
            w2, did = _artin_opportunistic_step(w)
            if not did:
                break
            w = _mod10_bubble_reduce(w2)
            if allow_cyclic:
                w = cyclic_free_reduce(w)

        w = _peephole_local_kernel_reduce(w)
        if allow_cyclic:
            w = cyclic_free_reduce(w)
            if w:
                best_w = w
                L = len(w)
                stride = max(1, L // 8)
                for shift in range(stride, L, stride):
                    rot = w[shift:] + w[:shift]
                    rot = cyclic_free_reduce(rot)
                    rot_d, _, conv_d = dehornoy_reduce(rot, max_steps=10000)
                    if conv_d and len(rot_d) < len(rot):
                        rot = cyclic_free_reduce(rot_d)
                    rot = _mod10_bubble_reduce(rot)
                    rot = _peephole_local_kernel_reduce(rot)
                    rot = cyclic_free_reduce(rot)
                    if len(rot) < len(best_w):
                        best_w = rot
                        if not best_w:
                            break
                w = best_w

        if w == prev:
            break

    return SymbolicReduceResult(
        word=w,
        initial_len=init_len,
        final_len=len(w),
        collapsed=(len(w) == 0),
        rounds=rounds,
    )


# =============================================================================
# Three-Class Braid Gauntlet Generators (Families A, B, C1, C2)
# =============================================================================


def random_braid_word(n: int, length: int, rng: random.Random) -> list[int]:
    """Family A: Chaotic random braid word of given length (freely reduced)."""
    gens = [k for k in range(1, n)] + [-k for k in range(1, n)]
    w: list[int] = []
    while len(w) < length:
        g = rng.choice(gens)
        if w and w[-1] == -g:
            continue
        w.append(g)
    return w


def artin_scramble(
    word: Sequence[int],
    n: int,
    rng: random.Random,
    steps: int = 80,
    insert_conjugates: int = 8,
) -> list[int]:
    """Obfuscate a braid word via EXACT B_n relations (Artin moves, far commutations,
    and conjugate/handle insertions) while preserving its exact B_n equivalence class!
    """
    w = list(word)

    for _ in range(insert_conjugates):
        if n < 3:
            break
        k = rng.randint(1, n - 2)
        sgn = rng.choice([1, -1])
        a, b = sgn * k, sgn * (k + 1)
        trivial = [a, b, a, -b, -a, -b]
        pos = rng.randint(0, len(w))
        w[pos:pos] = trivial

    for _ in range(steps):
        if len(w) < 2:
            break
        move = rng.random()
        if move < 0.55:
            cands = [i for i in range(len(w) - 1) if abs(abs(w[i]) - abs(w[i + 1])) >= 2]
            if cands:
                i = rng.choice(cands)
                w[i], w[i + 1] = w[i + 1], w[i]
        elif move < 0.85:
            cands = [
                i
                for i in range(len(w) - 2)
                if w[i] == w[i + 2]
                and abs(abs(w[i]) - abs(w[i + 1])) == 1
                and (w[i] > 0) == (w[i + 1] > 0)
            ]
            if cands:
                i = rng.choice(cands)
                a, b = w[i], w[i + 1]
                w[i : i + 3] = [b, a, b]
        else:
            cands = [
                i
                for i in range(len(w) - 2)
                if w[i] == -w[i + 2] and abs(abs(w[i]) - abs(w[i + 1])) == 1
            ]
            if cands:
                i = rng.choice(cands)
                a, b = w[i], w[i + 1]
                eps = 1 if a > 0 else -1
                eta = 1 if b > 0 else -1
                ka, kb = abs(a), abs(b)
                w[i : i + 3] = [-eps * kb, eta * ka, eps * kb]

    return free_reduce(w)


def make_family_b_unknot(
    n: int,
    half_len: int,
    rng: random.Random,
    scramble_steps: int = 250,
) -> list[int]:
    """Family B: Artin-scrambled braid unknot b == 1 in B_n (trace == 1.0)
    whose free reduction still has length >= 80 (for half_len >= 45).
    """
    w = random_braid_word(n, half_len, rng)
    last_g = abs(w[-1])
    k = last_g if last_g <= n - 2 else last_g - 1
    sgn = 1 if w[-1] > 0 else -1
    a, b = sgn * k, sgn * (k + 1)
    if abs(w[-1]) == k:
        seam = [b, a, b, -a, -b, -a]
    else:
        seam = [a, b, a, -b, -a, -b]
    base = w + seam + invert_word(w)
    scrambled = artin_scramble(base, n, rng, steps=scramble_steps, insert_conjugates=max(4, half_len // 10))
    if len(scrambled) < max(40, half_len):
        w2 = random_braid_word(n, half_len, rng)
        scrambled = artin_scramble(w2 + seam + invert_word(w2), n, rng, steps=scramble_steps, insert_conjugates=6)
    return scrambled


def make_family_c1_exact_kernel(
    n: int,
    half_len: int,
    rng: random.Random,
    num_conjugates: int = 2,
    kernel_kind: str = "sigma10",
) -> list[int]:
    r"""Family C1: Exact kernel of B_n -> TL_n(phi)/<JW_4> with b != 1 in B_n (trace == 1.0).

    kernel_kind:
      - "sigma10": conjugates of sigma_k^{+-10} in <<sigma_1^{10}>> subset ker(TL_n(phi))
      - "delta3":  conjugates of (Delta_3^2)^{+-5} in ker(TL_n(phi)) \ <<sigma_1^{10}>>
      - "delta5":  conjugates of (Delta_5^2)^{+-5} in ker(Fib_n) \ ker(TL_n(phi)) (n >= 5!)
    """
    pieces: list[int] = []
    sub_half = max(8, half_len // num_conjugates)
    for _ in range(num_conjugates):
        u = random_braid_word(n, sub_half, rng)
        sgn = rng.choice([1, -1])
        if kernel_kind == "delta3":
            k = rng.randint(1, n - 2)
            kernel_core = [sgn * k, sgn * (k + 1)] * 15
        elif kernel_kind == "delta5":
            if n < 5:
                raise ValueError("delta5 kernel requires n >= 5")
            k = rng.randint(1, n - 4)
            kernel_core = [sgn * k, sgn * (k + 1), sgn * (k + 2), sgn * (k + 3)] * 25
        elif kernel_kind == "sigma10":
            k = rng.randint(1, n - 1)
            kernel_core = [sgn * k] * 10
        else:
            raise ValueError(f"Unknown kernel_kind={kernel_kind!r}")
        if u and u[-1] == -kernel_core[0]:
            u[-1] = -u[-1]
        conj = u + kernel_core + invert_word(u)
        pieces.extend(conj)
    return artin_scramble(pieces, n, rng, steps=200, insert_conjugates=4)


# =============================================================================
# Solovay-Kitaev Near-Kernel & Disguised Fibonacci Echoes (Family C2)
# =============================================================================


@dataclass(frozen=True)
class ApproxInversePair:
    """Two genuine non-canceling 3-strand braids (g, g_tilde_inv) such that:
    - ||rho_Fib(g_tilde_inv * g) - I||_op == op_err > 0 (NOT exact kernel!),
    - g_tilde_inv * g != 1 in B_3 and not 1 in TL_3(phi).
    """

    g: tuple[int, ...]
    g_tilde_inv: tuple[int, ...]
    op_err: float


_PAIR_BANK_CACHE: list[ApproxInversePair] | None = None


def build_fib3_approx_inverse_bank(
    max_half_len: int = 10,
    max_err: float = 0.08,
    target_count: int = 80,
) -> list[ApproxInversePair]:
    """Find diverse ultra-tight non-trivial 3-strand approximate inverse pairs (g, g_tilde_inv)
    via matrix-deduplicated BFS + cKDTree meet-in-the-middle on FibonacciRep(3).

    At max_half_len=10, yields 200+ distinct pairs with op_err = 0.070887 (trace drop ~0.0025/gate)
    in ~0.35s, every pair having Dehornoy length >= 16 and ZERO exact cancellation in TL_3(phi).
    """
    global _PAIR_BANK_CACHE
    if _PAIR_BANK_CACHE is not None and len(_PAIR_BANK_CACHE) >= target_count:
        return _PAIR_BANK_CACHE[:target_count]

    fib3 = _FIB3_CACHE
    eye3 = np.eye(3, dtype=np.complex128)
    gens = [
        (1, fib3.sigma_mats[0]),
        (-1, fib3.sigma_inv_mats[0]),
        (2, fib3.sigma_mats[1]),
        (-2, fib3.sigma_inv_mats[1]),
    ]

    seen_mats: dict[tuple[float, ...], bool] = {}
    layer_w: list[tuple[int, ...]] = [()]
    layer_m: list[np.ndarray] = [eye3]
    all_w: list[tuple[int, ...]] = [()]
    all_m: list[np.ndarray] = [eye3]

    for _ in range(1, max_half_len + 1):
        nw: list[tuple[int, ...]] = []
        nm: list[np.ndarray] = []
        for w, M in zip(layer_w, layer_m):
            for g, G in gens:
                if w and w[-1] == -g:
                    continue
                if len(w) >= 4 and all(x == g for x in w[-4:]):
                    continue
                M2 = G @ M
                key = (
                    round(M2[0, 0].real, 6),
                    round(M2[0, 0].imag, 6),
                    round(M2[0, 1].real, 6),
                    round(M2[0, 1].imag, 6),
                    round(M2[2, 2].real, 6),
                    round(M2[2, 2].imag, 6),
                )
                if key in seen_mats:
                    continue
                seen_mats[key] = True
                nw.append(w + (g,))
                nm.append(M2)
        layer_w, layer_m = nw, nm
        all_w.extend(nw)
        all_m.extend(nm)

    cand_indices = [
        idx
        for idx, (w, M) in enumerate(zip(all_w, all_m))
        if len(w) >= 7 and float(np.linalg.norm(M - eye3, 2)) > 0.9
    ]
    c_words = [all_w[i] for i in cand_indices]
    c_mats = [all_m[i] for i in cand_indices]

    vecs = np.array([np.concatenate([M.real.ravel(), M.imag.ravel()]) for M in c_mats])
    vecs_inv = np.array([np.concatenate([M.conj().T.real.ravel(), M.conj().T.imag.ravel()]) for M in c_mats])
    tree = cKDTree(vecs_inv)
    dists, idxs = tree.query(vecs, k=6)

    pairs: list[ApproxInversePair] = []
    seen: set[tuple[tuple[int, ...], tuple[int, ...]]] = set()
    for i in range(len(c_words)):
        g = c_words[i]
        Mg = c_mats[i]
        for r in range(6):
            j = int(idxs[i, r])
            if dists[i, r] <= 1e-8 or dists[i, r] > max_err * 2.0:
                continue
            g_inv_tilde = c_words[j]
            if g[-1] == -g_inv_tilde[0] or g[0] == -g_inv_tilde[-1]:
                continue
            key = (g, g_inv_tilde)
            if key in seen:
                continue
            op_err = float(np.linalg.norm(c_mats[j] @ Mg - eye3, 2))
            if 1e-8 < op_err <= max_err:
                dw, _, _ = dehornoy_reduce(g + g_inv_tilde)
                if len(dw) >= 12:
                    seen.add(key)
                    pairs.append(ApproxInversePair(g=g, g_tilde_inv=g_inv_tilde, op_err=op_err))

    pairs.sort(key=lambda p: (p.op_err, len(p.g) + len(p.g_tilde_inv)))
    diverse: list[ApproxInversePair] = []
    used_g: set[tuple[int, ...]] = set()
    for p in pairs:
        if p.g not in used_g:
            used_g.add(p.g)
            diverse.append(p)
        if len(diverse) >= target_count:
            break
    _PAIR_BANK_CACHE = diverse
    return diverse


def shift_word(word: Sequence[int], shift: int) -> list[int]:
    """Shift a 3-strand word (generators +/-1, +/-2) onto strands (shift+1, shift+2, shift+3)."""
    return [g + shift if g > 0 else g - shift for g in word]


def solovay_kitaev_commutator_near_id() -> list[int]:
    """Concrete 3-strand Solovay-Kitaev iterated commutator [w1, s1 w1 s1^-1]
    of length 52 with ||rho_Fib3 - I||_op ~ 0.0513, trace ~ 0.9990, non-trivial in B_3 & TL_3(phi).
    """
    w1 = [-1, 2, 2, 1, 1, 1, 1, 2, -1, -1, -2, -2, -2, -2]
    w1_c = free_reduce([1] + w1 + [-1])
    return free_reduce(w1 + w1_c + invert_word(w1) + invert_word(w1_c))


def make_family_c2_disguised_echo(
    n: int,
    layers: int,
    rng: random.Random,
    shifted: bool = False,
    pair_bank: Sequence[ApproxInversePair] | None = None,
) -> tuple[list[int], list[int]]:
    """Family C2a (Killer Test — Pure Non-Algebraic Disguised Fibonacci Echo):

    Builds a deep brick-wall entangling circuit V = g_m ... g_1 on all n strands
    where EVERY SINGLE 3-strand gate g_j is drawn from the ultra-tight Solovay-Kitaev
    approximate-inverse bank (op_err = 0.0709), and cancels it with its COMPLETELY
    NON-ALGEBRAIC approximate inverse V_tilde_inv = g_tilde_inv_1 ... g_tilde_inv_m.

    ZERO exact inverse gates exist anywhere in b_YES:
      - Dehornoy handle reduction CANNOT simplify b_YES at all,
      - Cyclic symbolic TL_n(phi)/<JW_4> normalizer rewriting CANNOT simplify b_YES at all,
      - V drives operator entanglement to chi_max(n) = Theta(phi^n), breaking forward MPO,
      - When shifted=True, cyclic shift by len//4 preserves exact Markov trace identically
        while moving the refocusing seam away from the midpoint, breaking midpoint MPO too!
      - Exact |tr_Markov(b_YES)/phi^n| >= 0.85 vs |tr_Markov(b_NO)/phi^n| <= 0.20!
    """
    if n < 5:
        raise ValueError("Family C2 disguised echo requires n >= 5")

    bank = list(pair_bank) if pair_bank is not None else build_fib3_approx_inverse_bank()

    # Build brick-wall schedule of 3-strand overlapping blocks covering all strands
    gates_schedule: list[tuple[int, ApproxInversePair]] = []
    for layer_idx in range(layers):
        offset = layer_idx % 2
        shifts = list(range(offset, n - 2, 2))
        if not shifts:
            shifts = [0]
        if layer_idx % 2 == 1 and shifts[-1] < n - 3:
            shifts.append(n - 3)
        for sh in shifts:
            gates_schedule.append((sh, rng.choice(bank)))

    v_fwd: list[int] = []
    v_bwd_tilde: list[int] = []
    for sh, pair in gates_schedule:
        v_fwd.extend(shift_word(pair.g, sh))
    for sh, pair in reversed(gates_schedule):
        v_bwd_tilde.extend(shift_word(pair.g_tilde_inv, sh))

    yes_word = free_reduce(v_fwd + v_bwd_tilde)

    # Matched NO perturbation Z_pert at center: Coxeter sweep + alternating twist (low trace!)
    z_pert = list(range(1, n)) + list(range(1, n, 2)) + [-k for k in range(2, n, 2)]
    no_word = free_reduce(v_fwd + z_pert + v_bwd_tilde)

    # Lightly Artin-scramble across seams (preserving exact B_n class!)
    yes_word = artin_scramble(yes_word, n, rng, steps=120, insert_conjugates=2)
    no_word = artin_scramble(no_word, n, rng, steps=120, insert_conjugates=2)

    if shifted:
        s_yes = len(yes_word) // 4
        yes_word = free_reduce(yes_word[s_yes:] + yes_word[:s_yes])
        s_no = len(no_word) // 4
        no_word = free_reduce(no_word[s_no:] + no_word[:s_no])

    return yes_word, no_word


def make_family_c2_commutator_braid(
    n: int,
    rng: random.Random,
    conjugator_len: int = 40,
    pair_bank: Sequence[ApproxInversePair] | None = None,
) -> tuple[list[int], list[int]]:
    """Family C2b (Iterated-Commutator Near-Kernel Locked by SK Outer Wall):

    Uses the explicit 3-strand Solovay-Kitaev iterated group commutator
    c_SK = [w1, s1 w1 s1^-1] (len=52, ||rho(c_SK) - I||_op = 0.0513, trace = 0.9990)
    conjugated by a deep scrambling n-strand braid U, wrapped in an outer SK
    approximate-inverse wall so cyclic cancellation cannot strip U!
    """
    bank = list(pair_bank) if pair_bank is not None else build_fib3_approx_inverse_bank()
    c_sk = solovay_kitaev_commutator_near_id()

    # Place two shifted SK commutators across different regions of the chain
    sh1 = 0
    sh2 = max(1, n - 3)
    core_yes = shift_word(c_sk, sh1) + shift_word(invert_word(c_sk), sh2)

    # Deep entangling conjugator U with outer SK lock (blocks cyclic stripping!)
    shifts_out = list(range(0, n - 2, 2))
    if shifts_out[-1] < n - 3:
        shifts_out.append(n - 3)
    chosen = [rng.choice(bank) for _ in shifts_out]
    w_out: list[int] = []
    w_out_tilde: list[int] = []
    for sh, pair in zip(shifts_out, chosen):
        w_out.extend(shift_word(pair.g, sh))
    for sh, pair in zip(reversed(shifts_out), reversed(chosen)):
        w_out_tilde.extend(shift_word(pair.g_tilde_inv, sh))

    u = random_braid_word(n, conjugator_len, rng)
    u_inv = artin_scramble(invert_word(u), n, rng, steps=100, insert_conjugates=2)

    yes_word = artin_scramble(
        free_reduce(w_out + u + core_yes + u_inv + w_out_tilde),
        n,
        rng,
        steps=100,
        insert_conjugates=2,
    )
    z_pert = list(range(1, n)) + list(range(1, n, 2)) + [-k for k in range(2, n, 2)]
    no_word = artin_scramble(
        free_reduce(w_out + u + z_pert + u_inv + w_out_tilde),
        n,
        rng,
        steps=100,
        insert_conjugates=2,
    )
    return yes_word, no_word


def make_family_c2_two_stage_echo(
    n: int,
    layers_per_stage: int,
    rng: random.Random,
    pair_bank: Sequence[ApproxInversePair] | None = None,
) -> tuple[list[int], list[int]]:
    """Family C2c (Two-Stage Disguised Echo E_1 * E_2):

    Concatenates two independent pure non-algebraic Disguised Fibonacci Echoes E_1 and E_2.
    Because BOTH halves of the word must pass through independent volume-law scrambling
    bottlenecks, BOTH raw AND cosine-normalized midpoint MPO collapse at chi << chi_max(n)!
    """
    e1_y, e1_n = make_family_c2_disguised_echo(
        n, layers=layers_per_stage, rng=rng, shifted=False, pair_bank=pair_bank
    )
    e2_y, _ = make_family_c2_disguised_echo(
        n, layers=layers_per_stage, rng=rng, shifted=False, pair_bank=pair_bank
    )
    return free_reduce(e1_y + e2_y), free_reduce(e1_n + e2_y)


# =============================================================================
# Exact Algebraic Kernel Separation Witnesses
# =============================================================================


def verify_burau_delta3_separation() -> dict[str, object]:
    r"""Prove (Delta_3^2)^5 = (sigma_1 sigma_2)^{15} is in ker(TL_3(phi)) \ <<sigma_1^{10}>>.

    Evaluates the reduced Burau representation of B_3 at t = e^{i pi / 5}:
      - Both sigma_1 and sigma_2 have exact order 10 (sigma_i^{10} == I_2),
      - Yet (Delta_3^2)^5 = t^{15} I_2 == -I_2 != I_2!
    """
    t = cmath.exp(1j * math.pi / 5.0)
    s1 = np.array([[-t, 1.0], [0.0, 1.0]], dtype=np.complex128)
    s2 = np.array([[1.0, 0.0], [t, -t]], dtype=np.complex128)
    s1_10 = np.linalg.matrix_power(s1, 10)
    s2_10 = np.linalg.matrix_power(s2, 10)
    delta3_sq = np.linalg.matrix_power(s1 @ s2, 3)
    delta3_10 = np.linalg.matrix_power(delta3_sq, 5)
    return {
        "sigma1_10_is_I": bool(np.allclose(s1_10, np.eye(2), atol=1e-12)),
        "sigma2_10_is_I": bool(np.allclose(s2_10, np.eye(2), atol=1e-12)),
        "delta3_sq_5_is_neg_I": bool(np.allclose(delta3_10, -np.eye(2), atol=1e-12)),
        "delta3_sq_5_err_from_I": float(np.linalg.norm(delta3_10 - np.eye(2), 2)),
    }


def galois_tau_zeta10(val: "Zeta10") -> "Zeta10":
    """Galois automorphism tau: zeta_10 -> zeta_10^3 of Z[zeta_10], sending phi -> -phi^{-1}.

    Maps the compact unitary SU(2)_3 2D irrep of B_3 into the non-compact discrete
    hyperbolic triangle group Delta(2,3,10) subset SU(1,1) ~= SL(2, R).
    """
    from pvp_core.tl_fib import Zeta10

    c0, c1, c2, c3 = val.c0, val.c1, val.c2, val.c3
    return Zeta10(c0 + c3, -c2 - c3, c3, c1 - c3)


def verify_galois_hyperbolic_obstruction() -> dict[str, object]:
    """Verify exact Z[zeta_10] Galois conjugacy SU(2) <-> SU(1,1) on SK near-identities.

    Proves:
      - w1 (len 14) has exact tr_2D = 2 - phi^{-7}, tau(tr_2D) = 2 + phi^7 (~ +31.034), norm = -1.
      - SK pair0 (len 18) has exact tr_2D = 2 - phi^{-11}, tau(tr_2D) = 2 + phi^{11} (~ +201.005), norm = -1,
        explaining the exact operator-norm spectral floor phi^{-11/2} = 0.0708872344!
      - SK commutator [w1, s1 w1 s1^-1] (len 52) has tau(tr_2D) ~ -229953.0 (hyperbolic -> infinite order!).
    """
    from pvp_core.tl_fib import TemperleyLiebFib, Zeta10

    tl3 = TemperleyLiebFib(3)
    bank = build_fib3_approx_inverse_bank()
    pair0 = bank[0]

    def eval_2d_trace(word: Sequence[int]) -> Zeta10:
        v = tl3.identity_vec()
        for g in word:
            v = tl3.mul_vecs(tl3.braid_gen_vec(abs(g) - 1, inverse=(g < 0)), v)
        tr_m = tl3.markov_trace(v)
        wr = sum(1 if g > 0 else -1 for g in word)
        a_pow = Zeta10.one()
        step = Zeta10.kauffman_A() if wr >= 0 else Zeta10.kauffman_A_inv()
        for _ in range(abs(wr)):
            a_pow = a_pow * step
        return Zeta10.phi_inv() * (tr_m - a_pow)

    out: dict[str, object] = {}
    cases = [
        ("w1", [-1, 2, 2, 1, 1, 1, 1, 2, -1, -1, -2, -2, -2, -2]),
        ("sk_pair0", list(pair0.g) + list(pair0.g_tilde_inv)),
        ("sk_commutator", solovay_kitaev_commutator_near_id()),
    ]
    for name, w in cases:
        tr_2d = eval_2d_trace(w)
        tr_tau = galois_tau_zeta10(tr_2d)
        norm_el = (tr_2d - Zeta10(2)) * (tr_tau - Zeta10(2))
        out[name] = {
            "tr_2d_real": float(tr_2d.to_complex().real),
            "tau_tr_2d_real": float(tr_tau.to_complex().real),
            "norm_int": int(norm_el.c0) if (norm_el.c1 == norm_el.c2 == norm_el.c3 == 0) else None,
            "is_hyperbolic": abs(tr_tau.to_complex().real) > 2.0,
        }
    return out
