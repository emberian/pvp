"""Sporadic Re-Entrant Complexity (TL_n at r = 3..7) & Fock-Space Mesoscopic Physics.

Investigation 1: The Sporadic Re-Entrant P Island in Temperley-Lieb / SU(2)_{r-2} Anyons
----------------------------------------------------------------------------------------
Generalizes FibonacciRep (r = 5, A_4 Dynkin path model) to DynkinPathRep(r, n) on the
A_{r-1} Coxeter/Dynkin graph 0 -- 1 -- ... -- (r - 2) for any integer r >= 3, quotienting
TL_n(delta_r) by the negligible Jones-Wenzl ideal <JW_{r-1}> with loop parameter
delta_r = 2 cos(pi / r) and Kauffman parameter A_r = i * exp(i * pi / (2r)):
  - r = 3 (delta = 1):          dim = 1, trivial abelian -> P
  - r = 4 (delta = sqrt(2)):    dim = 2^{floor((n-1)/2)}, Spin(n) / 1D Matchgates & Clifford -> P
  - r = 5 (delta = phi):        Fibonacci anyons, dense in PSU(d) -> PromiseBQP-complete
  - r = 6 (delta = sqrt(3)):    3-State Potts / Metaplectic SU(2)_4 anyons -> RE-ENTRANT P!
        On V_{2m+2, 2}, dim = 3^m IDENTICALLY (growing faster than Fibonacci phi^{2m}!),
        yet every braid generator sigma_i is an exact m-qutrit Clifford unitary normalizing
        the Heisenberg-Weyl group HW(3^m) with zero qutrit stabilizer magic M_2^{(3)} == 0
        and exact affine symplectic Sp(2m, F_3) action on Gross's (2006) Odd-Prime Discrete
        Wigner Function (a 4th classical P island!).
        Crucially, because Cl_m(3) is an exact unitary 2-design (F_2 = 2) but NOT a 3-design
        (F_3 = 7 for m=1, F_3 -> 8 for m>=2 vs. Haar 6; F_4 = 40 for m=1, F_4 -> 80 vs. Haar 24),
        r = 6 camouflages itself against 2-design tests and is unmasked by 3rd/4th moments
        and finite projective group order (|PCl_1(3)| = 216, |Sp(4, F_3)| = 51,840).
  - r = 7 (delta = 2 cos(pi/7)): jumps BACK to dense in PSU(d) -> PromiseBQP-complete!

Investigation 2: Mesoscopic Condensed-Matter Duality on the Fock Hypercube {0, 1}^n
------------------------------------------------------------------------------------
  1. Fock-space Anderson localization vs. ergodic GOE / flux-broken GUE spectral statistics
     (<r> = 0.3863 Poisson -> 0.5307 GOE -> 0.5996 GUE) and Inverse Participation Ratio (IPR),
     bridged directly to Regime I / II sparse Chebyshev solvability (qlsp_chebyshev.py).
  2. Synthetic Magnetic-Flux Cooperon Test: measures |<0^n | U(theta)^T U(theta) | 0^n>|^2
     as synthetic time-reversal-breaking flux theta sweeps [0, 0.3]:
       - Exponential Cooperon suppression down to the ~2^{-n} classical Drude floor
         (with diffusive depth scaling theta_{1/2} ~ 1/sqrt(T)) on chaotic {Toffoli, H} circuits;
       - Flux-insensitive O(1) plateau in Fock-space Anderson-localized dynamics (and identically
         1.0000 for zero-branching classical reversible circuits).
  3. Duality-Covariant Single-Qubit Clifford Frame-Minimized Branching:
     Exposes disguised classical circuits such as X-basis Toffoli (H^{otimes 3} Toffoli H^{otimes 3},
     raw l1 row norm = 2.0, fooling computational-basis Psi_BQP > 0!) by minimizing branching
     over the complete single-qubit stabilizer-basis coset space {I, H, H S^dag}^{otimes n},
     restoring 0 branching while keeping universal {Toffoli, H} circuits strictly positive.
"""

from __future__ import annotations

import cmath
from collections import deque
from dataclasses import dataclass
from itertools import product
import math
from typing import Literal, Sequence

import numpy as np
from scipy.linalg import expm

from .kloosterman_triple import TripleIslandProfile, evaluate_triple_island_functional
from .qlsp_chebyshev import RealPauliSum

# Universal random-matrix adjacent gap-ratio benchmarks (Atas et al. 2013)
R_POISSON = 2.0 * math.log(2.0) - 1.0  # ~= 0.386294
R_GOE = 0.5307                         # large-N GOE/COE exact numerical value
R_GUE = 0.5996                         # large-N GUE/CUE exact numerical value

OMEGA3 = cmath.exp(2j * math.pi / 3.0)


# =============================================================================
# Investigation 1: Generalized A_{r-1} Dynkin Path Model (r >= 3)
# =============================================================================


class DynkinPathRep:
    """Unitary A_{r-1} path-model representation of TL_n(2 cos(pi/r)) / <JW_{r-1}> for any r >= 3.

    Basis: walks w = (v_0 = 0, v_1, ..., v_n) on the A_{r-1} Dynkin graph 0 -- 1 -- ... -- (r - 2).
    Quantum dimensions: Delta_v = sin((v + 1) * pi / r) / sin(pi / r), satisfying
        Delta_{v-1} + Delta_{v+1} = delta_r * Delta_v  (with Delta_{-1} = Delta_{r-1} = 0),
    where delta_r = 2 cos(pi / r).
    Kauffman bracket parameter: A_r = i * exp(i * pi / (2r)), satisfying A_r^2 + A_r^{-2} = -delta_r.
    At r = 5, A_5 = exp(3 pi i / 5), matching FibonacciRep in tl_fib.py bit-for-bit.
    """

    def __init__(self, r: int, n: int) -> None:
        if r < 3:
            raise ValueError(f"Root-of-unity level r must be >= 3, got {r}")
        if n < 1:
            raise ValueError(f"Strand count n must be >= 1, got {n}")
        self.r = int(r)
        self.n = int(n)
        self.max_vertex = r - 2
        self.delta = 2.0 * math.cos(math.pi / r)
        self.qdims = tuple(
            math.sin((v + 1) * math.pi / r) / math.sin(math.pi / r)
            for v in range(r - 1)
        )
        self.kauffman_A = 1j * cmath.exp(1j * math.pi / (2.0 * r))
        self.kauffman_A_inv = 1.0 / self.kauffman_A

        self.walks: list[tuple[int, ...]] = []
        self._enum_walks([0])
        self.dim = len(self.walks)
        self.walk_idx = {w: i for i, w in enumerate(self.walks)}

        self.sectors: dict[int, list[int]] = {}
        for idx, w in enumerate(self.walks):
            self.sectors.setdefault(w[-1], []).append(idx)

        self.e_mats = [self._build_e(i) for i in range(max(0, n - 1))]
        eye = np.eye(self.dim, dtype=np.complex128)
        A = self.kauffman_A
        A_inv = self.kauffman_A_inv
        self.sigma_mats = [A * eye + A_inv * e for e in self.e_mats]
        self.sigma_inv_mats = [A_inv * eye + A * e for e in self.e_mats]
        self.weights = np.array(
            [self.qdims[w[-1]] / (self.delta**n) for w in self.walks],
            dtype=np.float64,
        )

    def _enum_walks(self, cur: list[int]) -> None:
        if len(cur) == self.n + 1:
            self.walks.append(tuple(cur))
            return
        last = cur[-1]
        for nxt in (last - 1, last + 1):
            if 0 <= nxt <= self.max_vertex:
                cur.append(nxt)
                self._enum_walks(cur)
                cur.pop()

    def _build_e(self, i: int) -> np.ndarray:
        """Exact Jones-Ocneanu A_{r-1} path-model Hermitian matrix for e_i (e_i^2 = delta_r * e_i)."""
        M = np.zeros((self.dim, self.dim), dtype=np.float64)
        for idx, w in enumerate(self.walks):
            if w[i] != w[i + 2]:
                continue
            a = w[i]
            b = w[i + 1]
            for b2 in (a - 1, a + 1):
                if 0 <= b2 <= self.max_vertex:
                    w2 = w[: i + 1] + (b2,) + w[i + 2 :]
                    idx2 = self.walk_idx[w2]
                    M[idx2, idx] = math.sqrt(self.qdims[b] * self.qdims[b2]) / self.qdims[a]
        return M.astype(np.complex128)

    def sector_dims(self) -> dict[int, int]:
        return {v: len(idxs) for v, idxs in sorted(self.sectors.items())}

    def sector_walks(self, v_end: int) -> list[tuple[int, ...]]:
        idxs = self.sectors[v_end]
        return [self.walks[k] for k in idxs]

    def sector_e_mats(self, v_end: int) -> list[np.ndarray]:
        idxs = self.sectors[v_end]
        return [e[np.ix_(idxs, idxs)].copy() for e in self.e_mats]

    def sector_sigma_mats(self, v_end: int) -> tuple[list[np.ndarray], list[np.ndarray]]:
        idxs = self.sectors[v_end]
        fwd = [s[np.ix_(idxs, idxs)].copy() for s in self.sigma_mats]
        inv = [s[np.ix_(idxs, idxs)].copy() for s in self.sigma_inv_mats]
        return fwd, inv

    def eval_braid(self, word: Sequence[int]) -> np.ndarray:
        """Evaluate braid word (+k = sigma_{k-1}, -k = sigma_{k-1}^{-1}, 1-based)."""
        U = np.eye(self.dim, dtype=np.complex128)
        for gen in word:
            if gen > 0:
                U = self.sigma_mats[gen - 1] @ U
            elif gen < 0:
                U = self.sigma_inv_mats[(-gen) - 1] @ U
            else:
                raise ValueError("Braid generator indices are 1-based (+/- 1 .. n-1)")
        return U

    def eval_braid_sector(self, word: Sequence[int], v_end: int) -> np.ndarray:
        fwd, inv = self.sector_sigma_mats(v_end)
        d = len(self.sectors[v_end])
        U = np.eye(d, dtype=np.complex128)
        for gen in word:
            if gen > 0:
                U = fwd[gen - 1] @ U
            elif gen < 0:
                U = inv[(-gen) - 1] @ U
            else:
                raise ValueError("Braid generator indices are 1-based (+/- 1 .. n-1)")
        return U

    def normalized_markov_trace(self, U: np.ndarray) -> complex:
        return complex(np.sum(self.weights * np.diag(U)))

    def verify_axioms(self) -> dict[str, float]:
        """Return max Frobenius residuals for every Temperley-Lieb and Artin braid axiom."""
        m = len(self.e_mats)
        eye = np.eye(self.dim, dtype=np.complex128)
        res_herm = 0.0
        res_idem = 0.0
        res_jones = 0.0
        res_far_e = 0.0
        res_unit = 0.0
        res_artin = 0.0
        res_far_s = 0.0

        for i in range(m):
            ei = self.e_mats[i]
            si = self.sigma_mats[i]
            res_herm = max(res_herm, float(np.linalg.norm(ei - ei.conj().T)))
            res_idem = max(res_idem, float(np.linalg.norm(ei @ ei - self.delta * ei)))
            res_unit = max(res_unit, float(np.linalg.norm(si.conj().T @ si - eye)))
            if i + 1 < m:
                ej = self.e_mats[i + 1]
                sj = self.sigma_mats[i + 1]
                res_jones = max(
                    res_jones,
                    float(np.linalg.norm(ei @ ej @ ei - ei)),
                    float(np.linalg.norm(ej @ ei @ ej - ej)),
                )
                res_artin = max(
                    res_artin,
                    float(np.linalg.norm(si @ sj @ si - sj @ si @ sj)),
                )
            for j in range(i + 2, m):
                res_far_e = max(
                    res_far_e,
                    float(np.linalg.norm(ei @ self.e_mats[j] - self.e_mats[j] @ ei)),
                )
                res_far_s = max(
                    res_far_s,
                    float(np.linalg.norm(si @ self.sigma_mats[j] - self.sigma_mats[j] @ si)),
                )

        return {
            "hermitian": res_herm,
            "tl_idempotent": res_idem,
            "tl_jones": res_jones,
            "tl_far_comm": res_far_e,
            "sigma_unitary": res_unit,
            "artin_braid": res_artin,
            "sigma_far_comm": res_far_s,
            "markov_weight_err": abs(float(np.sum(self.weights)) - 1.0),
        }


# -----------------------------------------------------------------------------
# Complexity Diagnostics across r = 3, 4, 5, 6, 7
# -----------------------------------------------------------------------------


def _projective_key(U: np.ndarray, digits: int = 5) -> tuple[tuple[float, float], ...]:
    """Canonical hash key for U in PSU(d) (normalize first nonzero entry to positive real)."""
    flat = U.reshape(-1)
    for x in flat:
        if abs(x) > 1e-6:
            V = U / (x / abs(x))
            return tuple(
                (round(float(v.real), digits), round(float(v.imag), digits))
                for v in V.reshape(-1)
            )
    return ()


def projective_group_order(gens: Sequence[np.ndarray], limit: int = 2500) -> int | None:
    """Exact order of <gens> in PSU(d) by BFS, or None if order exceeds `limit`."""
    if not gens:
        return 1
    d = gens[0].shape[0]
    if d <= 1:
        return 1
    eye = np.eye(d, dtype=np.complex128)
    all_gens = list(gens) + [g.conj().T for g in gens]
    seen: dict[tuple[tuple[float, float], ...], np.ndarray] = {_projective_key(eye): eye}
    q: deque[np.ndarray] = deque([eye])
    while q:
        cur = q.popleft()
        for g in all_gens:
            nxt = g @ cur
            k = _projective_key(nxt)
            if k not in seen:
                seen[k] = nxt
                if len(seen) > limit:
                    return None
                q.append(nxt)
    return len(seen)


def projective_element_order(U: np.ndarray, max_order: int = 200, tol: float = 1e-8) -> int | None:
    """Smallest positive integer k <= max_order with U^k proportional to I, or None."""
    d = U.shape[0]
    if d <= 1:
        return 1
    eye = np.eye(d, dtype=np.complex128)
    P = eye.copy()
    for k in range(1, max_order + 1):
        P = P @ U
        c = np.trace(P) / d
        if np.linalg.norm(P - c * eye) < tol:
            return k
    return None


def continuous_lie_algebra_dim(herm_gens: Sequence[np.ndarray], tol: float = 1e-9) -> int:
    """Real dimension of Lie{ i * (H - (Tr H / d) I) } inside su(d) (max d^2 - 1)."""
    if not herm_gens:
        return 0
    d = herm_gens[0].shape[0]
    if d <= 1:
        return 0
    eye = np.eye(d, dtype=np.complex128)
    max_dim = d * d - 1

    def to_vec(X: np.ndarray) -> np.ndarray:
        return np.concatenate([X.real.reshape(-1), X.imag.reshape(-1)])

    basis_mats: list[np.ndarray] = []
    basis_vecs: list[np.ndarray] = []

    def try_add(X: np.ndarray) -> bool:
        X = X - (np.trace(X) / d) * eye
        v = to_vec(X)
        for bv in basis_vecs:
            v = v - float(np.dot(bv, v)) * bv
        nrm = float(np.linalg.norm(v))
        if nrm > tol:
            basis_vecs.append(v / nrm)
            basis_mats.append(X / nrm)
            return True
        return False

    init_skew = [1j * (H - (np.trace(H) / d) * eye) for H in herm_gens]
    for X in init_skew:
        try_add(X)

    idx = 0
    while idx < len(basis_mats) and len(basis_mats) < max_dim:
        A = basis_mats[idx]
        for B in init_skew:
            try_add(A @ B - B @ A)
            if len(basis_mats) >= max_dim:
                return max_dim
        idx += 1
    return len(basis_mats)


def adjoint_spectral_gap(sigmas_f: Sequence[np.ndarray], sigmas_i: Sequence[np.ndarray]) -> float:
    """Exact 1-design spectral gap (1 - lambda_2) of random-walk channel on End(V) (for d <= 12).

    Averages U (x) U^* over {sigma_i, sigma_i^{-1}}; the unique trivial eigenvalue 1 corresponds
    to the identity operator I. Irreducible representations have strictly positive gap > 0.
    """
    if not sigmas_f:
        return 0.0
    d = sigmas_f[0].shape[0]
    if d <= 1:
        return 0.0
    gens = list(sigmas_f) + list(sigmas_i)
    T = np.zeros((d * d, d * d), dtype=np.complex128)
    for U in gens:
        T += np.kron(U, U.conj())
    T /= len(gens)
    evals = np.linalg.eigvalsh(0.5 * (T + T.conj().T))
    abs_evals = np.sort(np.abs(evals))
    return float(1.0 - abs_evals[-2])


@dataclass
class FramePotentialStats:
    r: int
    n: int
    v_end: int
    dim: int
    n_samples: int
    word_len: int
    f1: float
    f2: float
    f3: float
    f4: float


def sample_frame_potentials(
    sigmas_f: Sequence[np.ndarray],
    sigmas_i: Sequence[np.ndarray],
    r: int,
    n: int,
    v_end: int,
    n_samples: int = 160,
    word_len: int = 180,
    seed: int = 0,
) -> FramePotentialStats:
    """Unbiased off-diagonal Monte Carlo estimate of k-th Haar frame potentials F_1..F_4.

    F_k = E_{b, b'} [ |Tr(U(b)^dag U(b'))|^{2k} ].
    For Haar-random U in U(d) with d >= k: F_1 = 1, F_2 = 2, F_3 = 6, F_4 = 24.
    For r = 6 qutrit Clifford Cl_m(3): F_1 = 1, F_2 = 2 (exact 2-design!),
        but F_3 = 7 (m=1) / 8 (m>=2) > 6 and F_4 = 40 (m=1) / 80 (m>=2) > 24!
    For r = 4 Ising Spin(8) (n=8, d=8): breaks even 2-design with F_2 -> 3, F_3 -> 15!
    """
    d = sigmas_f[0].shape[0]
    if d <= 1:
        return FramePotentialStats(r, n, v_end, d, n_samples, word_len, 1.0, 1.0, 1.0, 1.0)
    rng = np.random.default_rng(seed)
    gens = list(sigmas_f) + list(sigmas_i)
    m = len(gens)
    Us = np.empty((n_samples, d * d), dtype=np.complex128)
    for s in range(n_samples):
        U = np.eye(d, dtype=np.complex128)
        for st in rng.integers(0, m, size=word_len):
            U = gens[int(st)] @ U
        Us[s] = U.reshape(-1)
    G = np.abs(Us.conj() @ Us.T)
    mask = ~np.eye(n_samples, dtype=bool)
    vals = G[mask]
    v2 = vals * vals
    v4 = v2 * v2
    v6 = v4 * v2
    v8 = v4 * v4
    return FramePotentialStats(
        r=r,
        n=n,
        v_end=v_end,
        dim=d,
        n_samples=n_samples,
        word_len=word_len,
        f1=float(np.mean(v2)),
        f2=float(np.mean(v4)),
        f3=float(np.mean(v6)),
        f4=float(np.mean(v8)),
    )


# =============================================================================
# Investigation 1B: Qutrit Heisenberg-Weyl, Gross Discrete Wigner & r = 6 Collapse
# =============================================================================


class QutritPhaseSpace:
    """m-qutrit Heisenberg-Weyl group HW(3^m) and Gross (2006) Discrete Wigner Function over F_3^{2m}.

    Single-qutrit shift and clock operators:
        X |x> = |x + 1 mod 3>,   Z |x> = omega^x |x>,   omega = e^{2 pi i / 3},  Z X = omega X Z.
    Weyl displacement operators:
        D_{(q, p)} = omega^{2 p q} X^q Z^p  (exact order 3, D_{(q,p)}^dag = D_{(-q, -p)}).
    Gross phase-point operators:
        A_{0, 0} = (1 / 3^m) sum_{q, p} D_{q, p}  (exact parity inversion |-x mod 3><x|),
        A_{q, p} = D_{q, p} A_{0, 0} D_{q, p}^dag.
    Discrete Wigner function:
        W_rho(q, p) = (1 / 3^m) Tr(A_{q, p} rho).
    """

    def __init__(self, m: int) -> None:
        if m < 1:
            raise ValueError(f"Number of qutrits m must be >= 1, got {m}")
        self.m = int(m)
        self.dim = 3**m
        self.num_points = 9**m

        Z = np.diag([1.0, OMEGA3, OMEGA3**2]).astype(np.complex128)
        X = np.array([[0, 0, 1], [1, 0, 0], [0, 1, 0]], dtype=np.complex128)
        self.X1 = X
        self.Z1 = Z

        D1: dict[tuple[int, int], np.ndarray] = {}
        for q in range(3):
            Xq = np.linalg.matrix_power(X, q)
            for p in range(3):
                Zp = np.linalg.matrix_power(Z, p)
                D1[(q, p)] = (OMEGA3 ** ((2 * p * q) % 3)) * (Xq @ Zp)

        self.coords: list[tuple[int, ...]] = []
        self.weyl_ops: list[np.ndarray] = []
        for qs in product(range(3), repeat=m):
            for ps in product(range(3), repeat=m):
                M = np.array([[1.0 + 0j]])
                for q, p in zip(qs, ps):
                    M = np.kron(M, D1[(q, p)])
                self.coords.append(qs + ps)
                self.weyl_ops.append(M)
        self.coord_to_idx = {c: i for i, c in enumerate(self.coords)}

        A0 = sum(self.weyl_ops) / float(self.dim)
        self.phase_point_ops = [D @ A0 @ D.conj().T for D in self.weyl_ops]

        self._weyl_conj_mat = np.array(
            [D.conj().reshape(-1) for D in self.weyl_ops], dtype=np.complex128
        )
        self._phase_conj_mat = np.array(
            [A.conj().reshape(-1) for A in self.phase_point_ops], dtype=np.complex128
        )

        self.symplectic_form = (
            np.block(
                [
                    [np.zeros((m, m), dtype=int), np.eye(m, dtype=int)],
                    [-np.eye(m, dtype=int), np.zeros((m, m), dtype=int)],
                ]
            )
            % 3
        )

    def wigner_function(self, rho: np.ndarray) -> np.ndarray:
        """Gross Discrete Wigner Function W_rho(q, p) = (1/3^m) Tr(A_{q,p} rho)."""
        if rho.ndim == 1:
            rho = np.outer(rho, rho.conj())
        vals = (self._phase_conj_mat @ rho.reshape(-1)) / float(self.dim)
        return np.real(vals)

    def wigner_negativity(self, rho: np.ndarray) -> float:
        """L1 Wigner negativity sum_{q, p} |W_rho(q, p)| - 1 (exact 0 iff non-negative)."""
        w = self.wigner_function(rho)
        neg = float(np.sum(np.abs(w)) - 1.0)
        return 0.0 if abs(neg) < 1e-12 else max(0.0, neg)

    def channel_magic_m2(self, U: np.ndarray) -> float:
        """Exact m-qutrit stabilizer Rényi-2 channel magic M_2^{(3)}(U) in base 3.

        M_2^{(3)}(U) = -log_3( (1 / 9^m) sum_{v, w} (|Tr(D_v^dag U D_w U^dag)| / 3^m)^4 ).
        Equals 0.0 if and only if U normalizes HW(3^m) (i.e. U in Cl_m(3)).
        """
        U_dag = U.conj().T
        C_mat = np.array(
            [(U @ D @ U_dag).reshape(-1) for D in self.weyl_ops], dtype=np.complex128
        )
        T_vw = (np.abs(self._weyl_conj_mat @ C_mat.T) ** 2) / float(self.dim * self.dim)
        purity = float(np.sum(T_vw * T_vw) / self.num_points)
        m2 = -math.log(min(1.0, max(purity, 1e-30))) / math.log(3.0)
        return 0.0 if abs(m2) < 1e-11 else max(0.0, m2)

    def extract_affine_symplectic(
        self, U: np.ndarray, tol: float = 1e-9
    ) -> tuple[np.ndarray, np.ndarray, float, bool, bool]:
        """Extract exact affine symplectic map (S, a) on F_3^{2m} from Gross Wigner covariance.

        Checks U A_v U^dag == A_{S v + a} for every phase point v in F_3^{2m}.
        Returns (S, a, perm_err, affine_ok, symplectic_ok).
        """
        U_dag = U.conj().T
        C_mat = np.array(
            [(U @ A @ U_dag).reshape(-1) for A in self.phase_point_ops],
            dtype=np.complex128,
        )
        overlaps = np.real(C_mat @ self._phase_conj_mat.T) / float(self.dim)
        perm = np.argmax(overlaps, axis=1)
        perm_err = float(np.max(np.abs(overlaps - np.eye(self.num_points)[perm])))

        a = np.array(self.coords[int(perm[0])], dtype=int)
        cols = []
        for j in range(2 * self.m):
            ej = [0] * (2 * self.m)
            ej[j] = 1
            img = np.array(self.coords[int(perm[self.coord_to_idx[tuple(ej)]])], dtype=int)
            cols.append((img - a) % 3)
        S = np.column_stack(cols) % 3

        affine_ok = perm_err < tol and all(
            tuple(((S @ np.array(v, dtype=int) + a) % 3).tolist()) == self.coords[int(perm[idx])]
            for idx, v in enumerate(self.coords)
        )
        symp_ok = bool(
            np.array_equal((S.T @ self.symplectic_form @ S) % 3, self.symplectic_form)
        )
        return S, a, perm_err, affine_ok, symp_ok


def build_r6_qutrit_potts_model(
    m: int,
) -> tuple[list[np.ndarray], list[np.ndarray], list[np.ndarray]]:
    """Exact m-qutrit Z_3-clock/Potts representation of TL_{2m+2}(sqrt(3)) / <JW_5> on (C^3)^{otimes m}.

    Clock operators (order 3, adjacent Weyl relation g_i g_{i+1} = omega^{+-1} g_{i+1} g_i):
        g_0 = Z_0,
        g_{2j+1} = X_j             (0 <= j < m),
        g_{2j}   = Z_{j-1}^dag Z_j (1 <= j < m),
        g_{2m}   = omega * Z_{m-1}^dag.
    The twist omega on g_{2m} ensures g_0 g_2 ... g_{2m} = omega I, forcing
    P_0 P_2 ... P_{2m} = 0 and selecting the exact irreducible A_5 sector V_{2m+2, 2} (dim = 3^m).
    Returns (clock_ops, e_mats, sigma_mats).
    """
    Z = np.diag([1.0, OMEGA3, OMEGA3**2]).astype(np.complex128)
    X = np.array([[0, 0, 1], [1, 0, 0], [0, 1, 0]], dtype=np.complex128)
    I3 = np.eye(3, dtype=np.complex128)

    def single_op(mat: np.ndarray, site: int) -> np.ndarray:
        out = np.array([[1.0 + 0j]])
        for k in range(m):
            out = np.kron(out, mat if k == site else I3)
        return out

    gs: list[np.ndarray] = [single_op(Z, 0)]
    for j in range(m):
        gs.append(single_op(X, j))
        if j < m - 1:
            gs.append(single_op(Z.conj().T, j) @ single_op(Z, j + 1))
        else:
            gs.append(OMEGA3 * single_op(Z.conj().T, j))

    d = 3**m
    eye = np.eye(d, dtype=np.complex128)
    es = [math.sqrt(3.0) * (eye + g + g @ g) / 3.0 for g in gs]
    A6 = 1j * cmath.exp(1j * math.pi / 12.0)
    sigmas = [A6 * eye + (1.0 / A6) * e for e in es]
    return gs, es, sigmas


@dataclass
class R6QutritIsomorphism:
    """Verified unitary isomorphism V_{2m+2, 2} (A_5 Dynkin, r=6) <-> (C^3)^{otimes m} qutrit Clifford."""

    m: int
    n_strands: int
    dim: int
    intertwiner: np.ndarray
    unitarity_err: float
    max_e_err: float
    max_sigma_err: float
    max_wigner_perm_err: float
    all_affine_symplectic: bool
    max_generator_magic_m2: float
    max_random_braid_magic_m2: float
    max_random_braid_wigner_negativity: float
    symplectic_gens: list[tuple[np.ndarray, np.ndarray]]


def verify_r6_qutrit_clifford_collapse(
    m: int,
    n_random_braids: int = 12,
    braid_len: int = 30,
    seed: int = 42,
) -> R6QutritIsomorphism:
    """Construct exact unitary intertwiner U_m : V_{2m+2, 2} -> (C^3)^{otimes m} and verify:
      1. U_m e_i^{Dynkin} U_m^dag == e_i^{Potts} and U_m sigma_i^{Dynkin} U_m^dag == sigma_i^{Potts},
      2. Every sigma_i induces an exact affine symplectic permutation (S_i, a_i) in F_3^{2m} x| Sp(2m, F_3)
         on Gross's Odd-Prime Discrete Wigner Function,
      3. Every sigma_i AND every random braid U(b) has EXACT ZERO qutrit magic M_2^{(3)} == 0
         and EXACT ZERO Gross Wigner negativity on the vacuum stabilizer state |0,1,...,0,1,2>.
    """
    n = 2 * m + 2
    d = 3**m
    rep = DynkinPathRep(r=6, n=n)
    es_dyn = rep.sector_e_mats(v_end=2)
    sigmas_dyn_f, sigmas_dyn_i = rep.sector_sigma_mats(v_end=2)
    assert len(rep.sectors[2]) == d

    _, es_qut, sigmas_qut = build_r6_qutrit_potts_model(m)

    # Unique rank-1 cyclic vacuum of P_0 P_2 ... P_{2m-2} maps |0,1,0,1,...,0,1,2> -> |0^{\otimes m}>
    P_dyn = np.eye(d, dtype=np.complex128)
    for j in range(0, 2 * m, 2):
        P_dyn = P_dyn @ (es_dyn[j] / math.sqrt(3.0))
    evals, evecs = np.linalg.eigh(0.5 * (P_dyn + P_dyn.conj().T))
    v0_dyn = evecs[:, int(np.argmax(evals))]
    for x in v0_dyn:
        if abs(x) > 1e-8:
            v0_dyn = v0_dyn * (abs(x) / x)
            break
    v0_qut = np.zeros(d, dtype=np.complex128)
    v0_qut[0] = 1.0

    basis_dyn = [v0_dyn]
    basis_qut = [v0_qut]
    q_idx = 0
    while len(basis_dyn) < d:
        cur_d = basis_dyn[q_idx]
        cur_q = basis_qut[q_idx]
        q_idx += 1
        for ed, eq in zip(es_dyn, es_qut):
            nd = ed @ cur_d
            nq = eq @ cur_q
            for bd, bq in zip(basis_dyn, basis_qut):
                proj = np.vdot(bd, nd)
                nd = nd - proj * bd
                nq = nq - proj * bq
            norm_d = float(np.linalg.norm(nd))
            if norm_d > 1e-7:
                basis_dyn.append(nd / norm_d)
                basis_qut.append(nq / norm_d)
                if len(basis_dyn) == d:
                    break

    U = np.column_stack(basis_qut) @ np.column_stack(basis_dyn).conj().T
    U_dag = U.conj().T

    unit_err = float(np.linalg.norm(U_dag @ U - np.eye(d)))
    max_e_err = max(float(np.linalg.norm(U @ ed @ U_dag - eq)) for ed, eq in zip(es_dyn, es_qut))
    max_s_err = max(
        float(np.linalg.norm(U @ sd @ U_dag - sq)) for sd, sq in zip(sigmas_dyn_f, sigmas_qut)
    )

    qps = QutritPhaseSpace(m)
    symp_gens: list[tuple[np.ndarray, np.ndarray]] = []
    max_perm_err = 0.0
    all_aff_symp = True
    max_gen_magic = 0.0

    for sd in sigmas_dyn_f:
        sq = U @ sd @ U_dag
        S, a, perr, aff_ok, symp_ok = qps.extract_affine_symplectic(sq)
        symp_gens.append((S, a))
        max_perm_err = max(max_perm_err, perr)
        all_aff_symp = all_aff_symp and aff_ok and symp_ok
        max_gen_magic = max(max_gen_magic, qps.channel_magic_m2(sq))

    rng = np.random.default_rng(seed)
    gens_all = sigmas_dyn_f + sigmas_dyn_i
    max_braid_magic = 0.0
    max_braid_wneg = 0.0
    for _ in range(n_random_braids):
        B = np.eye(d, dtype=np.complex128)
        for st in rng.integers(0, len(gens_all), size=braid_len):
            B = gens_all[int(st)] @ B
        Bq = U @ B @ U_dag
        max_braid_magic = max(max_braid_magic, qps.channel_magic_m2(Bq))
        psi_q = Bq @ v0_qut
        max_braid_wneg = max(max_braid_wneg, qps.wigner_negativity(psi_q))

    return R6QutritIsomorphism(
        m=m,
        n_strands=n,
        dim=d,
        intertwiner=U,
        unitarity_err=unit_err,
        max_e_err=max_e_err,
        max_sigma_err=max_s_err,
        max_wigner_perm_err=max_perm_err,
        all_affine_symplectic=all_aff_symp,
        max_generator_magic_m2=max_gen_magic,
        max_random_braid_magic_m2=max_braid_magic,
        max_random_braid_wigner_negativity=max_braid_wneg,
        symplectic_gens=symp_gens,
    )


def symplectic_group_orders_f3(
    symp_gens: Sequence[tuple[np.ndarray, np.ndarray]],
    compute_affine: bool = False,
) -> dict[str, int]:
    """Compute exact linear Sp(2m, F_3) image order, translation orbit dim, and optional affine order."""
    dim2m = symp_gens[0][0].shape[0]
    eye = np.eye(dim2m, dtype=int)

    seen_lin: set[tuple[int, ...]] = {tuple(eye.reshape(-1).tolist())}
    q_lin: deque[np.ndarray] = deque([eye])
    mats_lin: list[np.ndarray] = [eye]
    while q_lin:
        Sc = q_lin.popleft()
        for Sg, _ in symp_gens:
            Sn = (Sg @ Sc) % 3
            k = tuple(Sn.reshape(-1).tolist())
            if k not in seen_lin:
                seen_lin.add(k)
                q_lin.append(Sn)
                mats_lin.append(Sn)

    nonzero_shifts = [a for _, a in symp_gens if np.any(a % 3 != 0)]
    trans_basis: list[np.ndarray] = []
    if nonzero_shifts:
        a0 = nonzero_shifts[0] % 3
        vecs = set()
        for S in mats_lin[: min(len(mats_lin), 2000)]:
            v = tuple(((S @ a0) % 3).tolist())
            vecs.add(v)
        pivots: dict[int, np.ndarray] = {}
        for vt in vecs:
            v = np.array(vt, dtype=int) % 3
            for col in sorted(pivots):
                if v[col] != 0:
                    v = (v - v[col] * pivots[col]) % 3
            nz = np.flatnonzero(v)
            if nz.size > 0:
                c = int(nz[0])
                inv = 1 if v[c] == 1 else 2
                pivots[c] = (v * inv) % 3
                trans_basis.append(pivots[c])
                if len(pivots) == dim2m:
                    break

    out: dict[str, int] = {
        "linear_order": len(seen_lin),
        "translation_orbit_dim_f3": len(trans_basis),
    }

    if compute_affine:
        z0 = np.zeros(dim2m, dtype=int)
        seen_aff: set[tuple[tuple[int, ...], tuple[int, ...]]] = {
            (tuple(eye.reshape(-1).tolist()), tuple(z0.tolist()))
        }
        q_aff: deque[tuple[np.ndarray, np.ndarray]] = deque([(eye, z0)])
        while q_aff:
            Sc, ac = q_aff.popleft()
            for Sg, ag in symp_gens:
                Sn = (Sg @ Sc) % 3
                an = (Sg @ ac + ag) % 3
                k = (tuple(Sn.reshape(-1).tolist()), tuple(an.tolist()))
                if k not in seen_aff:
                    seen_aff.add(k)
                    q_aff.append((Sn, an))
        out["affine_order"] = len(seen_aff)

    return out


# =============================================================================
# Investigation 2: Fock-Space Anderson Localization vs. Cooperon Physics
# =============================================================================


def state_ipr(psi: np.ndarray) -> float:
    """Inverse Participation Ratio IPR(psi) = sum_x |psi(x)|^4 / ||psi||_2^4."""
    probs = np.abs(psi) ** 2
    norm2 = float(np.sum(probs))
    if norm2 <= 1e-30:
        return 0.0
    probs = probs / norm2
    return float(np.sum(probs * probs))


def adjacent_gap_ratio(evals: np.ndarray, trim_frac: float = 0.15) -> float:
    """Mean adjacent level-spacing ratio <r> = E[min(s_k, s_{k+1}) / max(s_k, s_{k+1})].

    Universal benchmarks:
      - Poisson (Anderson-localized / integrable): 2 ln(2) - 1 ~= 0.3863
      - GOE / COE (ergodic, Time-Reversal Symmetric):          ~= 0.5307
      - GUE / CUE (ergodic, TRS broken by magnetic flux):      ~= 0.5996
    """
    ev = np.sort(np.real(evals))
    n = len(ev)
    lo = int(n * trim_frac)
    hi = n - lo
    if hi - lo < 4:
        lo, hi = 0, n
    ev = ev[lo:hi]
    diffs = np.diff(ev)
    diffs = diffs[diffs > 1e-12]
    if len(diffs) < 2:
        return float("nan")
    ratios = np.minimum(diffs[:-1], diffs[1:]) / np.maximum(diffs[:-1], diffs[1:])
    return float(np.mean(ratios))


def build_fock_hypercube_hamiltonian(
    n_qubits: int,
    disorder_W: float = 1.0,
    hopping_Gamma: float = 1.2,
    coupling_J: float = 1.0,
    flux: float = 0.0,
    seed: int = 0,
) -> np.ndarray:
    """Disordered tight-binding spin Hamiltonian on the n-dimensional Fock hypercube {0, 1}^n.

        H(flux) = sum_i h_i Z_i + sum_i J_i Z_i Z_{i+1} + sum_i J2_i Z_i Z_{i+2}
                + sum_i g_i (cos(flux) X_i + sin(flux) Y_i Z_{i+1}).

    Every (i, i+1) square plaquette of the Fock hypercube encloses a genuine non-gaugeable
    Aharonov-Bohm Peierls flux Phi_square = 2 * flux:
      - flux = 0: real symmetric (H^T = H, exact TRS) -> Poisson (<r> ~ 0.386) for W >> Gamma,
        GOE (<r> ~ 0.531) for W ~ Gamma.
      - flux > 0: complex Hermitian (H^T = H(-flux) != H(flux), TRS broken) -> GUE (<r> ~ 0.600)
        when ergodic.
    """
    rng = np.random.default_rng(seed)
    dim = 1 << n_qubits
    idx = np.arange(dim, dtype=np.uint64)
    H = np.zeros((dim, dim), dtype=np.complex128)

    diag = np.zeros(dim, dtype=np.float64)
    for i in range(n_qubits):
        bi = np.uint64(1 << (n_qubits - 1 - i))
        zi = np.where((idx & bi) != 0, -1.0, 1.0)
        diag += float(rng.uniform(-disorder_W, disorder_W)) * zi
        bj = np.uint64(1 << (n_qubits - 1 - ((i + 1) % n_qubits)))
        zj = np.where((idx & bj) != 0, -1.0, 1.0)
        diag += float(rng.uniform(0.5 * coupling_J, 1.5 * coupling_J) * rng.choice([-1.0, 1.0])) * zi * zj
        if n_qubits >= 4:
            bk = np.uint64(1 << (n_qubits - 1 - ((i + 2) % n_qubits)))
            zk = np.where((idx & bk) != 0, -1.0, 1.0)
            diag += float(rng.uniform(0.2 * coupling_J, 0.7 * coupling_J) * rng.choice([-1.0, 1.0])) * zi * zk
    H[idx, idx] = diag

    cf, sf = math.cos(flux), math.sin(flux)
    for i in range(n_qubits):
        bi = np.uint64(1 << (n_qubits - 1 - i))
        bj = np.uint64(1 << (n_qubits - 1 - ((i + 1) % n_qubits)))
        gi = hopping_Gamma * float(rng.uniform(0.8, 1.2))
        rows = idx ^ bi
        bit_i = (idx & bi) != 0
        zj = np.where((idx & bj) != 0, -1.0, 1.0)
        y_amp = np.where(bit_i, -1j, 1j)
        H[rows, idx] += gi * (cf + sf * y_amp * zj)
    return H


def build_anderson_pauli_qlsp(
    n_qubits: int,
    kappa: float = 8.0,
    disorder_W: float = 6.0,
    hopping_Gamma: float = 0.15,
    seed: int = 0,
) -> RealPauliSum:
    """Strongly disordered Fock-space Anderson-localized QLSP matrix A = alpha I + beta H_loc.

    Normalized to exact spectrum in [1/kappa, 1] for direct apples-to-apples comparison with
    build_frustrated_local_hamiltonian and build_bipartite_expander_qlsp in qlsp_chebyshev.py.
    """
    rng = np.random.default_rng(seed)
    xm: list[int] = []
    zm: list[int] = []
    cf: list[float] = []

    def bit(q: int) -> int:
        return 1 << (n_qubits - 1 - (q % n_qubits))

    for i in range(n_qubits):
        bi = bit(i)
        bj = bit(i + 1)
        xm.append(0)
        zm.append(bi)
        cf.append(float(rng.uniform(-disorder_W, disorder_W)))
        xm.append(bi)
        zm.append(0)
        cf.append(float(hopping_Gamma * rng.uniform(0.8, 1.2)))
        xm.append(0)
        zm.append(bi | bj)
        cf.append(float(rng.uniform(0.5, 1.5) * rng.choice([-1.0, 1.0])))

    H = RealPauliSum(n_qubits, xm, zm, cf)
    evals = H.exact_spectrum()
    lmin, lmax = float(evals[0]), float(evals[-1])
    beta = (1.0 - 1.0 / kappa) / (lmax - lmin)
    alpha = 1.0 - beta * lmax
    return H.affine_transform(alpha, beta)


@dataclass
class FockSpectralRegime:
    name: str
    n_qubits: int
    disorder_W: float
    hopping_Gamma: float
    flux: float
    mean_gap_ratio: float
    mean_mid_ipr: float
    effective_support: float


def measure_fock_spectral_regime(
    name: str,
    n_qubits: int,
    disorder_W: float,
    hopping_Gamma: float,
    flux: float = 0.0,
    seeds: Sequence[int] = (0, 1, 2, 3, 4, 5),
) -> FockSpectralRegime:
    """Average <r> and mid-spectrum eigenstate IPR across disorder realizations."""
    dim = 1 << n_qubits
    q1, q3 = dim // 4, (3 * dim) // 4
    rs: list[float] = []
    iprs: list[float] = []
    for sd in seeds:
        H = build_fock_hypercube_hamiltonian(
            n_qubits,
            disorder_W=disorder_W,
            hopping_Gamma=hopping_Gamma,
            flux=flux,
            seed=sd,
        )
        evals, evecs = np.linalg.eigh(H)
        rs.append(adjacent_gap_ratio(evals, trim_frac=0.15))
        mid = evecs[:, q1:q3]
        iprs.append(float(np.mean(np.sum(np.abs(mid) ** 4, axis=0))))
    mean_ipr = float(np.mean(iprs))
    return FockSpectralRegime(
        name=name,
        n_qubits=n_qubits,
        disorder_W=disorder_W,
        hopping_Gamma=hopping_Gamma,
        flux=flux,
        mean_gap_ratio=float(np.mean(rs)),
        mean_mid_ipr=mean_ipr,
        effective_support=1.0 / max(mean_ipr, 1e-30),
    )


# -----------------------------------------------------------------------------
# Synthetic Magnetic-Flux Cooperon Test (Circuit & Continuous Hamiltonian)
# -----------------------------------------------------------------------------


def _apply_gate_state(
    state: np.ndarray,
    n_qubits: int,
    kind: str,
    targets: tuple[int | float, ...],
) -> np.ndarray:
    """Fast O(2^n) complex statevector gate application for {H, RY, TOFFOLI, CNOT, Z}."""
    if kind == "H":
        q = int(targets[0])
        s = state.reshape((1 << q, 2, 1 << (n_qubits - 1 - q)))
        inv_s2 = 1.0 / math.sqrt(2.0)
        out = np.empty_like(s)
        out[:, 0, :] = (s[:, 0, :] + s[:, 1, :]) * inv_s2
        out[:, 1, :] = (s[:, 0, :] - s[:, 1, :]) * inv_s2
        return out.reshape(-1)
    if kind == "RY":
        q = int(targets[0])
        angle = float(targets[1])
        c, sn = math.cos(0.5 * angle), math.sin(0.5 * angle)
        s = state.reshape((1 << q, 2, 1 << (n_qubits - 1 - q)))
        out = np.empty_like(s)
        out[:, 0, :] = c * s[:, 0, :] - sn * s[:, 1, :]
        out[:, 1, :] = sn * s[:, 0, :] + c * s[:, 1, :]
        return out.reshape(-1)
    if kind == "Z":
        q = int(targets[0])
        out = state.copy()
        s = out.reshape((1 << q, 2, 1 << (n_qubits - 1 - q)))
        s[:, 1, :] = -s[:, 1, :]
        return s.reshape(-1)
    if kind == "CNOT":
        c, t = int(targets[0]), int(targets[1])
        idx = np.arange(1 << n_qubits, dtype=np.uint64)
        c_bit = np.uint64(1 << (n_qubits - 1 - c))
        t_bit = np.uint64(1 << (n_qubits - 1 - t))
        perm = idx.copy()
        perm[(idx & c_bit) != 0] ^= t_bit
        return state[perm]
    if kind == "TOFFOLI":
        c1, c2, t = int(targets[0]), int(targets[1]), int(targets[2])
        idx = np.arange(1 << n_qubits, dtype=np.uint64)
        b1 = np.uint64(1 << (n_qubits - 1 - c1))
        b2 = np.uint64(1 << (n_qubits - 1 - c2))
        bt = np.uint64(1 << (n_qubits - 1 - t))
        perm = idx.copy()
        perm[((idx & b1) != 0) & ((idx & b2) != 0)] ^= bt
        return state[perm]
    raise ValueError(f"Unsupported gate kind {kind}")


@dataclass
class CooperonFluxCurve:
    mode: str
    n_qubits: int
    depth: int
    thetas: tuple[float, ...]
    mean_echo_probs: tuple[float, ...]
    mean_ipr_zero_flux: float
    drude_floor: float


def run_cooperon_flux_probe(
    n_qubits: int,
    depth: int,
    mode: Literal["chaotic_toffoli_h", "anderson_localized", "classical_toffoli"],
    thetas: Sequence[float] = (0.0, 0.02, 0.05, 0.10, 0.15, 0.20, 0.30),
    seeds: Sequence[int] = (0, 1, 2, 3, 4, 5, 6, 7),
    localized_angle: float = 0.12,
) -> CooperonFluxCurve:
    """Synthetic Magnetic-Flux Cooperon Probe: |<0^n | U(theta)^T U(theta) | 0^n>|^2.

    Every layer at theta = 0 is real orthogonal (U(0)^T = U(0)^dag), so U(0)^T U(0) = I and
    the coherent backscattering echo at zero flux equals 1.0 identically across all modes.
    Threading intermediate synthetic magnetic flux layers D_t(theta) = exp(i theta sum_j a_{t,j} Z_j)
    breaks time-reversal symmetry (D_t(theta)^T = D_t(theta) != D_t(theta)^dag), doubling the
    Aharonov-Bohm loop phase in <0^n | U(theta)^T U(theta) | 0^n> = sum_x psi_T(x; theta)^2:
      - chaotic_toffoli_h:   exponential collapse from 1.0 to O(2^{-n}) classical Drude floor
                             once theta * sqrt(depth) ~ 1;
      - anderson_localized:  flux-insensitive O(1) plateau locked near IPR(psi_T);
      - classical_toffoli:   identically 1.0000 for all theta (single non-interfering path).
    """
    dim = 1 << n_qubits
    idx = np.arange(dim, dtype=np.uint64)
    bit_z = [
        np.where((idx & np.uint64(1 << (n_qubits - 1 - q))) != 0, -1.0, 1.0)
        for q in range(n_qubits)
    ]

    thetas_t = tuple(float(th) for th in thetas)
    accum = np.zeros(len(thetas_t), dtype=np.float64)
    iprs: list[float] = []

    for sd in seeds:
        rng = np.random.default_rng(sd)
        layers: list[list[tuple[str, tuple[int | float, ...]]]] = []
        flux_diags: list[np.ndarray] = []

        for _ in range(depth):
            lg: list[tuple[str, tuple[int | float, ...]]] = []
            if mode == "chaotic_toffoli_h":
                for _ in range(max(1, n_qubits // 2)):
                    qs = tuple(int(x) for x in rng.choice(n_qubits, size=3, replace=False))
                    lg.append(("TOFFOLI", qs))
                for q in range(n_qubits):
                    if rng.random() < 0.5:
                        lg.append(("H", (q,)))
            elif mode == "classical_toffoli":
                for _ in range(max(1, n_qubits // 2)):
                    qs = tuple(int(x) for x in rng.choice(n_qubits, size=3, replace=False))
                    lg.append(("TOFFOLI", qs))
            elif mode == "anderson_localized":
                for q in range(n_qubits):
                    ang = float(rng.uniform(-localized_angle, localized_angle))
                    lg.append(("RY", (q, ang)))
                for _ in range(max(1, n_qubits // 2)):
                    qs = tuple(int(x) for x in rng.choice(n_qubits, size=3, replace=False))
                    lg.append(("TOFFOLI", qs))
                for q in range(n_qubits):
                    if rng.random() < 0.5:
                        lg.append(("Z", (q,)))
            else:
                raise ValueError(f"Unknown Cooperon mode {mode}")
            layers.append(lg)

            alphas = rng.choice([-1.0, 1.0], size=n_qubits)
            dz = np.zeros(dim, dtype=np.float64)
            for q in range(n_qubits):
                dz += alphas[q] * bit_z[q]
            flux_diags.append(dz)

        for k_th, theta in enumerate(thetas_t):
            psi = np.zeros(dim, dtype=np.complex128)
            psi[0] = 1.0
            for lg, dz in zip(layers, flux_diags):
                for kind, targs in lg:
                    psi = _apply_gate_state(psi, n_qubits, kind, targs)
                if theta != 0.0:
                    psi = psi * np.exp(1j * theta * dz)
            echo_prob = float(abs(np.sum(psi * psi)) ** 2)
            accum[k_th] += echo_prob
            if k_th == 0:
                iprs.append(state_ipr(psi))

    mean_probs = tuple(float(x / len(seeds)) for x in accum)
    return CooperonFluxCurve(
        mode=mode,
        n_qubits=n_qubits,
        depth=depth,
        thetas=thetas_t,
        mean_echo_probs=mean_probs,
        mean_ipr_zero_flux=float(np.mean(iprs)),
        drude_floor=1.0 / float(dim),
    )


def run_hamiltonian_cooperon_echo(
    n_qubits: int,
    t_evolve: float,
    disorder_W: float,
    hopping_Gamma: float,
    fluxes: Sequence[float] = (0.0, 0.05, 0.10, 0.20, 0.30),
    seeds: Sequence[int] = (0, 1, 2, 3),
) -> dict[str, object]:
    """Continuous-time Fock-hypercube Hamiltonian Cooperon echo |<0^n| e^{+i H(phi)^T t} e^{-i H(phi) t} |0^n>|^2."""
    dim = 1 << n_qubits
    fluxes_t = tuple(float(f) for f in fluxes)
    accum = np.zeros(len(fluxes_t), dtype=np.float64)
    iprs: list[float] = []

    for sd in seeds:
        for k_f, phi in enumerate(fluxes_t):
            H = build_fock_hypercube_hamiltonian(
                n_qubits,
                disorder_W=disorder_W,
                hopping_Gamma=hopping_Gamma,
                flux=phi,
                seed=sd,
            )
            e0 = np.zeros(dim, dtype=np.complex128)
            e0[0] = 1.0
            psi_fwd = expm(-1j * t_evolve * H) @ e0
            psi_back_bra = expm(-1j * t_evolve * H.T) @ e0
            amp = np.vdot(psi_back_bra, psi_fwd)
            accum[k_f] += float(abs(amp) ** 2)
            if k_f == 0:
                iprs.append(state_ipr(psi_fwd))

    return {
        "n_qubits": n_qubits,
        "t_evolve": t_evolve,
        "disorder_W": disorder_W,
        "hopping_Gamma": hopping_Gamma,
        "fluxes": fluxes_t,
        "mean_echo_probs": tuple(float(x / len(seeds)) for x in accum),
        "mean_ipr_zero_flux": float(np.mean(iprs)),
        "drude_floor": 1.0 / float(dim),
    }


# -----------------------------------------------------------------------------
# Duality-Covariant Single-Qubit Clifford Frame-Minimized Branching
# -----------------------------------------------------------------------------


@dataclass
class FrameBranchingResult:
    raw_l1_norm: float
    raw_branching: float
    min_l1_norm: float
    min_branching: float
    best_frame: tuple[str, ...]
    num_frames_checked: int


def single_qubit_clifford_frame_branching(U: np.ndarray) -> FrameBranchingResult:
    """Minimize l1-row-norm branching excess over the complete single-qubit Clifford frame coset space.

    The 24-element projective single-qubit Clifford group Cl_1(2) modulo its 8-element monomial
    subgroup <X, Z, S> (which preserves ||.||_{inf->inf}) has exact size 3:
        F_1 = { I (Z-basis), H (X-basis), H S^dag (Y-basis) }.
    Exhaustively tests F U F^dag across all 3^n tensor-product frames F in F_1^{otimes n}.
    """
    dim = U.shape[0]
    n = dim.bit_length() - 1
    if (1 << n) != dim:
        raise ValueError(f"Expected 2^n x 2^n matrix, got shape {U.shape}")

    I2 = np.eye(2, dtype=np.complex128)
    H = np.array([[1.0, 1.0], [1.0, -1.0]], dtype=np.complex128) / math.sqrt(2.0)
    HSdg = H @ np.diag([1.0, -1j])
    single_frames = (("I", I2), ("H", H), ("HS^dag", HSdg))

    raw_l1 = float(np.max(np.sum(np.abs(U), axis=1)))
    raw_br = 0.0 if abs(raw_l1 - 1.0) < 1e-12 else max(0.0, raw_l1 - 1.0)

    best_l1 = raw_l1
    best_br = raw_br
    best_frame = tuple("I" for _ in range(n))

    count = 0
    for choice in product(single_frames, repeat=n):
        count += 1
        F = choice[0][1]
        for k in range(1, n):
            F = np.kron(F, choice[k][1])
        V = F @ U @ F.conj().T
        l1 = float(np.max(np.sum(np.abs(V), axis=1)))
        br = 0.0 if abs(l1 - 1.0) < 1e-12 else max(0.0, l1 - 1.0)
        if br < best_br - 1e-13:
            best_br = br
            best_l1 = l1
            best_frame = tuple(c[0] for c in choice)

    return FrameBranchingResult(
        raw_l1_norm=raw_l1,
        raw_branching=raw_br,
        min_l1_norm=best_l1,
        min_branching=best_br,
        best_frame=best_frame,
        num_frames_checked=count,
    )


@dataclass
class CovariantTripleIslandProfile:
    name: str
    raw_profile: TripleIslandProfile
    frame_branching: FrameBranchingResult
    psi_bqp_covariant: float


def evaluate_covariant_triple_island(name: str, U: np.ndarray) -> CovariantTripleIslandProfile:
    """Duality-covariant Triple-Island functional Psi_BQP^{cov}(U) = Branch_min * M_2 * MajoranaLeakage.

    Eliminates basis-change false positives (like X-basis or Y-basis disguised Toffoli circuits)
    while staying strictly positive on universal {Toffoli, H} circuits.
    """
    raw_prof = evaluate_triple_island_functional(name, U)
    fb = single_qubit_clifford_frame_branching(U)
    psi_cov = fb.min_branching * raw_prof.channel_magic_m2 * raw_prof.majorana_leakage
    if abs(psi_cov) < 1e-12:
        psi_cov = 0.0
    return CovariantTripleIslandProfile(
        name=name,
        raw_profile=raw_prof,
        frame_branching=fb,
        psi_bqp_covariant=psi_cov,
    )


def build_toffoli_matrix(n_qubits: int, c1: int, c2: int, target: int) -> np.ndarray:
    """Exact 2^n x 2^n permutation matrix for Toffoli(c1, c2 -> target) (0 = MSB)."""
    dim = 1 << n_qubits
    M = np.zeros((dim, dim), dtype=np.complex128)
    b1 = 1 << (n_qubits - 1 - c1)
    b2 = 1 << (n_qubits - 1 - c2)
    bt = 1 << (n_qubits - 1 - target)
    for x in range(dim):
        y = x ^ bt if ((x & b1) and (x & b2)) else x
        M[y, x] = 1.0
    return M
