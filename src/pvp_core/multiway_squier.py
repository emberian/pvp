"""Oriented Multiway Rewriting, Squier Homology, Z3 Cohomology, & Exact Dyadic Quantum Walks.

Investigates whether global confluence (causal invariance on states / Newman's Lemma)
collapses quantum multiway interference back into classical deterministic normal-form
evaluation, or whether higher-dimensional rewriting homology (Squier's 2-syzygies /
critical triples / Zamolodchikov 3-cells) and local 2-cell / unitary gate orientations
create genuine destructive interference, cohomological frustration, and exponential
operator entanglement inside 100% globally confluent string rewriting systems.

Implements:
- Terminating String Rewriting Systems (SRS), critical-pair analysis, and automated
  Knuth-Bendix completion (with shortlex orientation and interreduction).
- Squier multiway 2-complex D(R) (0-cells = words, 1-cells = elementary redex steps,
  2-cells = Peiffer disjoint squares + whiskered critical-pair confluence diamonds),
  exact GF(2) cellular homology (beta_0, beta_1, beta_2, explicit Squier 2-sphere basis).
- Z3 formal cohomology verification:
  * Exactness / flatness check delta^1(phi) == eps in H^2(D(R), Z_2), returning an exact
    edge-phase gauge witness phi when SAT, or an UNSAT core forming a minimal frustrated
    Squier 2-sphere S in ker(d_2) with Hol_eps(S) = -1 when UNSAT.
  * H^1 non-confluence Aharonov-Bohm hole synthesis on non-confluent slices (beta_1 > 0)
    versus gauge collapse (H^1 = 0) after Knuth-Bendix completion.
- Model A (Homological Path / Holonomy Model):
  * Signed path-flip Laplacian L_eps(P(w)) on maximal reduction paths P(w): proves
    lambda_min(L_eps) == 0 iff [eps] == 0 in H^2(D(w), Z_2), with strictly positive
    Squier frustration gap otherwise.
  * Exact DAG dynamic-programming signed path integrals and Hankel transfer-matrix ranks.
- Model B1 (Exact DyadicMat Coined Multiway Quantum Walk U_phi = S_phi @ C in Z[1/sqrt(2)]):
  * Exact orthogonal evolution over directed multiway darts, gauge-equivalence verification
    U_{phi'} = D_psi U_phi D_psi when delta^1(phi') == delta^1(phi) and H^1 = 0, and exact
    normal-form hitting probabilities & branchial echoes.
- Model B2 (Exact DyadicMat Local Unitary Rewrite Circuits on 1D Chains & 2D Confluent Grids):
  * Local det=+1 (matchgate R_{pi/4}) vs det=-1 (Hadamard H) rewrite gates on (C^2)^{otimes n},
    2D confluent grid parity-annihilation systems, and bipartition operator Schmidt rank /
    von Neumann operator entanglement entropy for U^t and branchial echoes (U^T)^t B U^t.
"""

from __future__ import annotations

from collections import defaultdict, deque
from dataclasses import dataclass
from itertools import product
from typing import Callable, Sequence
import numpy as np
import z3

from .dyadic import Dyadic, DyadicMat


Edge = tuple[str, int, int, str]  # (source_word, position, rule_idx, target_word)


@dataclass(frozen=True)
class RewriteRule:
    """Directed string rewriting rule lhs -> rhs."""

    lhs: str
    rhs: str

    def __str__(self) -> str:
        return f"{self.lhs} -> {self.rhs}"


@dataclass(frozen=True)
class Cell2:
    """Elementary 2-cell (confluence diamond) p1 <=> p2 in the Squier 2-complex."""

    kind: str  # "peiffer" or "critical"
    cell_type: tuple[int, ...]  # (r1, r2) for peiffer, (cp_idx,) for critical
    root: str
    path1: tuple[Edge, ...]
    path2: tuple[Edge, ...]


@dataclass(frozen=True)
class SRS:
    """Finite string rewriting system over an ordered alphabet."""

    alphabet: tuple[str, ...]
    rules: tuple[RewriteRule, ...]
    name: str = ""

    def steps(self, w: str) -> list[tuple[int, int, str]]:
        """Return all elementary redexes (pos, rule_idx, target_word), canonically sorted."""
        res: list[tuple[int, int, str]] = []
        for r_idx, rule in enumerate(self.rules):
            L = len(rule.lhs)
            if L == 0:
                continue
            for i in range(len(w) - L + 1):
                if w[i : i + L] == rule.lhs:
                    res.append((i, r_idx, w[:i] + rule.rhs + w[i + L :]))
        res.sort(key=lambda x: (x[0], x[1]))
        return res

    def reduce_leftmost(self, w: str, max_steps: int = 10_000) -> str:
        """Deterministically reduce w using leftmost-first strategy to a normal form."""
        cur = w
        for _ in range(max_steps):
            st = self.steps(cur)
            if not st:
                return cur
            cur = st[0][2]
        raise RuntimeError(f"Reduction of {w!r} did not terminate within {max_steps} steps")

    def normal_forms(self, w: str, max_states: int = 50_000) -> list[str]:
        """Return sorted list of all distinct normal forms reachable from w."""
        vis = {w}
        q = deque([w])
        nfs: set[str] = set()
        while q:
            if len(vis) > max_states:
                raise RuntimeError(f"State explosion (> {max_states}) from {w!r}")
            u = q.popleft()
            st = self.steps(u)
            if not st:
                nfs.add(u)
            for _, _, v in st:
                if v not in vis:
                    vis.add(v)
                    q.append(v)
        return sorted(nfs)

    def critical_pairs(self) -> list[tuple[str, tuple[int, int, str], tuple[int, int, str]]]:
        """Enumerate all minimal overlapping critical pairs (overlap_word, step1, step2)."""
        cps: list[tuple[str, tuple[int, int, str], tuple[int, int, str]]] = []
        seen: set[tuple[str, tuple[int, int], tuple[int, int]]] = set()
        for r1, rule1 in enumerate(self.rules):
            l1, rhs1 = rule1.lhs, rule1.rhs
            for r2, rule2 in enumerate(self.rules):
                l2, rhs2 = rule2.lhs, rule2.rhs
                # Proper suffix of l1 overlaps prefix of l2
                for o in range(1, len(l1)):
                    ov = min(len(l1) - o, len(l2))
                    if l1[o : o + ov] == l2[:ov]:
                        w = l1 + l2[ov:]
                        s1 = (0, r1, rhs1 + w[len(l1) :])
                        s2 = (o, r2, w[:o] + rhs2 + w[o + len(l2) :])
                        a, b = (0, r1), (o, r2)
                        key = (w, min(a, b), max(a, b))
                        if key not in seen:
                            seen.add(key)
                            cps.append((w, s1, s2))
                # l2 occurs as subword inside l1
                for o in range(0, len(l1) - len(l2) + 1):
                    if o == 0 and r1 == r2:
                        continue
                    if l1[o : o + len(l2)] == l2:
                        w = l1
                        s1 = (0, r1, rhs1)
                        s2 = (o, r2, w[:o] + rhs2 + w[o + len(l2) :])
                        a, b = (0, r1), (o, r2)
                        key = (w, min(a, b), max(a, b))
                        if key not in seen:
                            seen.add(key)
                            cps.append((w, s1, s2))
        return cps

    def is_locally_confluent(self) -> bool:
        """Check local confluence by verifying every overlapping critical pair is joinable."""
        for _, s1, s2 in self.critical_pairs():
            nfs1 = set(self.normal_forms(s1[2]))
            nfs2 = set(self.normal_forms(s2[2]))
            if not (nfs1 & nfs2):
                return False
        return True

    def is_confluent_on(self, words: Sequence[str]) -> bool:
        """Check whether every word in `words` has a unique reachable normal form."""
        return all(len(self.normal_forms(w)) == 1 for w in words)

    def all_maximal_paths(self, start: str, max_paths: int = 50_000) -> list[tuple[Edge, ...]]:
        """Enumerate all maximal directed reduction paths starting at `start`."""
        paths: list[tuple[Edge, ...]] = []

        def dfs(u: str, cur: list[Edge]) -> None:
            if len(paths) > max_paths:
                raise RuntimeError(f"Exceeded {max_paths} maximal paths from {start!r}")
            st = self.steps(u)
            if not st:
                paths.append(tuple(cur))
                return
            for pos, r_idx, v in st:
                cur.append((u, pos, r_idx, v))
                dfs(v, cur)
                cur.pop()

        dfs(start, [])
        return paths

    def build_squier_complex(self, init_words: Sequence[str]) -> SquierComplex:
        """Construct the Squier multiway 2-complex D(init_words)."""
        verts_set: set[str] = set(init_words)
        q = deque(init_words)
        edges: list[Edge] = []
        edge_set: set[Edge] = set()
        while q:
            u = q.popleft()
            for pos, r_idx, v in self.steps(u):
                e: Edge = (u, pos, r_idx, v)
                if e not in edge_set:
                    edge_set.add(e)
                    edges.append(e)
                if v not in verts_set:
                    verts_set.add(v)
                    q.append(v)
        verts = tuple(sorted(verts_set))
        edges_t = tuple(sorted(edges))

        # Canonical shortest common join for every joinable elementary critical pair
        cp_closures: dict[int, tuple[str, list[Edge], list[Edge], str] | None] = {}
        for cp_idx, (w, s1, s2) in enumerate(self.critical_pairs()):
            rm1 = self._reach_shortest_paths(s1[2])
            rm2 = self._reach_shortest_paths(s2[2])
            common = set(rm1.keys()) & set(rm2.keys())
            if not common:
                cp_closures[cp_idx] = None
                continue
            join = min(common, key=lambda z: (len(rm1[z]) + len(rm2[z]), z))
            p1: list[Edge] = [(w, s1[0], s1[1], s1[2])] + rm1[join]
            p2: list[Edge] = [(w, s2[0], s2[1], s2[2])] + rm2[join]
            cp_closures[cp_idx] = (w, p1, p2, join)

        cells2: list[Cell2] = []
        for u in verts:
            st = self.steps(u)
            # (a) Peiffer disjoint-redex squares (steps already sorted by (pos, rule_idx))
            for idx1 in range(len(st)):
                p1, r1, v1 = st[idx1]
                L1 = len(self.rules[r1].lhs)
                R1 = len(self.rules[r1].rhs)
                for idx2 in range(idx1 + 1, len(st)):
                    p2, r2, v2 = st[idx2]
                    L2 = len(self.rules[r2].lhs)
                    if p1 + L1 <= p2:
                        e1: Edge = (u, p1, r1, v1)
                        e2: Edge = (u, p2, r2, v2)
                        p2_shifted = p2 - L1 + R1
                        z = v1[:p2_shifted] + self.rules[r2].rhs + v1[p2_shifted + L2 :]
                        e1_next: Edge = (v1, p2_shifted, r2, z)
                        e2_next: Edge = (v2, p1, r1, z)
                        cells2.append(
                            Cell2(
                                kind="peiffer",
                                cell_type=(r1, r2),
                                root=u,
                                path1=(e1, e1_next),
                                path2=(e2, e2_next),
                            )
                        )
            # (b) Whiskered elementary critical-pair confluence diamonds
            for cp_idx, info in cp_closures.items():
                if info is None:
                    continue
                ov_w, path1, path2, _ = info
                L = len(ov_w)
                for off in range(len(u) - L + 1):
                    if u[off : off + L] == ov_w:
                        pref = u[:off]
                        suff = u[off + L :]
                        wp1 = tuple(
                            (pref + x + suff, pos + off, r, pref + y + suff)
                            for (x, pos, r, y) in path1
                        )
                        wp2 = tuple(
                            (pref + x + suff, pos + off, r, pref + y + suff)
                            for (x, pos, r, y) in path2
                        )
                        cells2.append(
                            Cell2(
                                kind="critical",
                                cell_type=(cp_idx,),
                                root=u,
                                path1=wp1,
                                path2=wp2,
                            )
                        )

        return SquierComplex(srs=self, verts=verts, edges=edges_t, cells2=tuple(cells2))

    def _reach_shortest_paths(self, src: str) -> dict[str, list[Edge]]:
        rm: dict[str, list[Edge]] = {src: []}
        dq = deque([src])
        while dq:
            x = dq.popleft()
            for p, r, y in self.steps(x):
                if y not in rm:
                    rm[y] = rm[x] + [(x, p, r, y)]
                    dq.append(y)
        return rm


# ---------------------------------------------------------------------------
# Automated Knuth-Bendix Completion (shortlex order + interreduction)
# ---------------------------------------------------------------------------

def shortlex_key(w: str, alphabet: Sequence[str]) -> tuple[int, tuple[int, ...]]:
    """Shortlex termination ordering (shorter is smaller; ties broken by alphabet index)."""
    rank = {ch: i for i, ch in enumerate(alphabet)}
    return (len(w), tuple(rank[ch] for ch in w))


def knuth_bendix_complete(
    srs: SRS,
    max_iters: int = 200,
    max_rules: int = 64,
) -> SRS:
    """Run Knuth-Bendix completion under shortlex order with interreduction.

    Every rule is oriented so shortlex_key(lhs) > shortlex_key(rhs), guaranteeing
    termination of the completed system whenever the procedure halts.
    """
    alph = srs.alphabet

    def orient(u: str, v: str) -> RewriteRule | None:
        if u == v:
            return None
        if shortlex_key(u, alph) > shortlex_key(v, alph):
            return RewriteRule(u, v)
        return RewriteRule(v, u)

    def interreduce(rule_list: list[RewriteRule]) -> list[RewriteRule]:
        rules = list(rule_list)
        changed = True
        while changed:
            changed = False
            new_rules: list[RewriteRule] = []
            for idx, r in enumerate(rules):
                others = SRS(alph, tuple(rules[:idx] + rules[idx + 1 :]))
                lhs_red = others.reduce_leftmost(r.lhs)
                rhs_red = SRS(alph, tuple(rules)).reduce_leftmost(r.rhs)
                if lhs_red != r.lhs or rhs_red != r.rhs:
                    changed = True
                if lhs_red != rhs_red:
                    oriented = orient(lhs_red, rhs_red)
                    if oriented is not None and oriented not in new_rules:
                        new_rules.append(oriented)
            rules = sorted(
                set(new_rules),
                key=lambda rr: (shortlex_key(rr.lhs, alph), shortlex_key(rr.rhs, alph)),
            )
        return rules

    cur_rules: list[RewriteRule] = []
    for r in srs.rules:
        o = orient(r.lhs, r.rhs)
        if o is not None:
            cur_rules.append(o)
    cur_rules = interreduce(cur_rules)

    for _ in range(max_iters):
        cur_srs = SRS(alph, tuple(cur_rules), name=f"{srs.name}_KB" if srs.name else "KB")
        added = False
        for _, s1, s2 in cur_srs.critical_pairs():
            nf1 = cur_srs.reduce_leftmost(s1[2])
            nf2 = cur_srs.reduce_leftmost(s2[2])
            if nf1 != nf2:
                nr = orient(nf1, nf2)
                if nr is not None and nr not in cur_rules:
                    cur_rules.append(nr)
                    added = True
        if not added:
            if not cur_srs.is_locally_confluent():
                raise RuntimeError("KB terminated without achieving local confluence")
            return cur_srs
        cur_rules = interreduce(cur_rules)
        if len(cur_rules) > max_rules:
            raise RuntimeError(f"Knuth-Bendix exceeded {max_rules} rules")

    raise RuntimeError(f"Knuth-Bendix did not converge within {max_iters} iterations")


# ---------------------------------------------------------------------------
# Canonical Benchmark Systems
# ---------------------------------------------------------------------------

def srs_sort(num_symbols: int = 3) -> SRS:
    """Bubble-sort / Coxeter-permutohedron SRS on {a, b, ...} (confluent & 2-coherent)."""
    if num_symbols < 2 or num_symbols > 6:
        raise ValueError("num_symbols must be in 2..6")
    alph = tuple(chr(ord("a") + i) for i in range(num_symbols))
    rules = tuple(
        RewriteRule(alph[j] + alph[i], alph[i] + alph[j])
        for j in range(num_symbols)
        for i in range(j)
    )
    return SRS(alph, rules, name=f"Sort{num_symbols}")


def srs_parity_sort() -> SRS:
    """2-symbol length-preserving confluent parity-annihilation SRS: {bb->aa, ba->ab}."""
    return SRS(("a", "b"), (RewriteRule("bb", "aa"), RewriteRule("ba", "ab")), name="R_par")


def srs_idempotent() -> SRS:
    """Idempotent monoid SRS {aa -> a}: globally confluent with Squier 2-spheres for n >= 4."""
    return SRS(("a",), (RewriteRule("aa", "a"),), name="Idemp")


def srs_comm_idempotent() -> SRS:
    """Commutative idempotent SRS {aa->a, bb->b, ba->ab}: confluent + total 2-param rigidity."""
    return SRS(
        ("a", "b"),
        (RewriteRule("aa", "a"), RewriteRule("bb", "b"), RewriteRule("ba", "ab")),
        name="CommIdemp",
    )


def srs_z2_nonconfluent() -> SRS:
    """Non-confluent length-reducing SRS {aa->b, ab->a} whose KB completion presents Z_2."""
    return SRS(
        ("a", "b"),
        (RewriteRule("aa", "b"), RewriteRule("ab", "a")),
        name="Z2_R0",
    )


def srs_lp_nonconfluent() -> SRS:
    """Non-confluent 2-symbol length-preserving SRS {bb->ba, ba->aa} with finite KB completion."""
    return SRS(
        ("a", "b"),
        (RewriteRule("bb", "ba"), RewriteRule("ba", "aa")),
        name="LP_R0",
    )


# ---------------------------------------------------------------------------
# GF(2) Linear Algebra & Squier Cellular Homology
# ---------------------------------------------------------------------------

def f2_rref(M: np.ndarray) -> tuple[np.ndarray, list[int]]:
    """Compute reduced row echelon form and pivot column indices over GF(2)."""
    A = np.array(M, dtype=np.int8, copy=True) & 1
    if A.size == 0:
        return A, []
    rows, cols = A.shape
    pivots: list[int] = []
    r = 0
    for c in range(cols):
        piv = None
        for i in range(r, rows):
            if A[i, c] == 1:
                piv = i
                break
        if piv is None:
            continue
        if piv != r:
            A[[r, piv]] = A[[piv, r]]
        for i in range(rows):
            if i != r and A[i, c] == 1:
                A[i] ^= A[r]
        pivots.append(c)
        r += 1
    return A, pivots


def f2_nullspace(M: np.ndarray) -> list[np.ndarray]:
    """Compute an exact basis of ker(M) over GF(2)."""
    if M.shape[1] == 0:
        return []
    A, pivots = f2_rref(M)
    piv_set = set(pivots)
    cols = M.shape[1]
    basis: list[np.ndarray] = []
    for c in range(cols):
        if c not in piv_set:
            v = np.zeros(cols, dtype=np.int8)
            v[c] = 1
            for r_idx, p_col in enumerate(pivots):
                if A[r_idx, c] == 1:
                    v[p_col] = 1
            basis.append(v)
    return basis


@dataclass(frozen=True)
class SquierComplex:
    """Cellular 2-complex D(R) of a multiway rewriting slice."""

    srs: SRS
    verts: tuple[str, ...]
    edges: tuple[Edge, ...]
    cells2: tuple[Cell2, ...]

    def boundary_matrices(self) -> tuple[np.ndarray, np.ndarray]:
        """Return (d1, d2) over GF(2) with shapes (|V|, |E|) and (|E|, |C2|)."""
        v_idx = {v: i for i, v in enumerate(self.verts)}
        e_idx = {e: i for i, e in enumerate(self.edges)}
        d1 = np.zeros((len(self.verts), len(self.edges)), dtype=np.int8)
        for j, (u, _pos, _r, v) in enumerate(self.edges):
            d1[v_idx[u], j] ^= 1
            d1[v_idx[v], j] ^= 1
        d2 = np.zeros((len(self.edges), len(self.cells2)), dtype=np.int8)
        for j, cell in enumerate(self.cells2):
            for e in cell.path1:
                d2[e_idx[e], j] ^= 1
            for e in cell.path2:
                d2[e_idx[e], j] ^= 1
        if d1.size and d2.size:
            assert np.all(((d1 @ d2) & 1) == 0), "Chain complex axiom d1 @ d2 == 0 violated!"
        return d1, d2

    def betti_numbers(self) -> tuple[int, int, int]:
        """Exact GF(2) Betti numbers (beta_0, beta_1, beta_2) of the 2-complex."""
        d1, d2 = self.boundary_matrices()
        _, p1 = f2_rref(d1)
        _, p2 = f2_rref(d2)
        rk1 = len(p1)
        rk2 = len(p2)
        b0 = len(self.verts) - rk1
        b1 = (len(self.edges) - rk1) - rk2
        b2 = len(self.cells2) - rk2
        return b0, b1, b2

    def z2_basis(self) -> list[np.ndarray]:
        """Basis of Squier 2-spheres H_2(D, Z_2) = ker(d2)."""
        _, d2 = self.boundary_matrices()
        return f2_nullspace(d2)

    def uniform_cell_signs(self, eps_crit: int, eps_peif: int) -> list[int]:
        """Build 2-cochain assigning eps_crit to critical diamonds and eps_peif to Peiffer squares."""
        if eps_crit not in (+1, -1) or eps_peif not in (+1, -1):
            raise ValueError("Signs must be +1 or -1")
        return [eps_crit if c.kind == "critical" else eps_peif for c in self.cells2]

    def obstruction_equations(self) -> tuple[list[tuple[str, tuple[int, ...]]], np.ndarray, list[int]]:
        """Return translation-invariant obstruction matrix over GF(2) on unique (kind, cell_type)."""
        z2 = self.z2_basis()
        all_types = sorted({(c.kind, c.cell_type) for c in self.cells2})
        t_idx = {t: i for i, t in enumerate(all_types)}
        M = np.zeros((len(z2), len(all_types)), dtype=np.int8)
        for r, vec in enumerate(z2):
            for j in np.where(vec == 1)[0]:
                c = self.cells2[j]
                M[r, t_idx[(c.kind, c.cell_type)]] ^= 1
        A, pivs = f2_rref(M)
        return all_types, A[: len(pivs)], pivs

    def uniform_obstruction_rank(self) -> tuple[int, list[str]]:
        """Rank and human-readable equations of 2-parameter (CRIT, PEIF) cohomology obstructions."""
        z2 = self.z2_basis()
        if not z2:
            return 0, []
        M = np.zeros((len(z2), 2), dtype=np.int8)
        for r, vec in enumerate(z2):
            for j in np.where(vec == 1)[0]:
                M[r, 0 if self.cells2[j].kind == "critical" else 1] ^= 1
        A, pivs = f2_rref(M)
        eqs = []
        for r in range(len(pivs)):
            terms = [["CRIT", "PEIF"][c] for c in range(2) if A[r, c] == 1]
            eqs.append(" XOR ".join(terms) + " == 0")
        return len(pivs), eqs


# ---------------------------------------------------------------------------
# Z3 Formal Cohomology Verification & UNSAT-Core Squier 2-Sphere Extraction
# ---------------------------------------------------------------------------

@dataclass(frozen=True)
class CohomologyCheckResult:
    """Result of Z3 exactness / flatness verification for a 2-cochain eps."""

    is_flat: bool  # True iff [eps] == 0 in H^2(D, Z_2)
    edge_gauge: dict[Edge, int] | None  # phi: E -> {+1, -1} satisfying delta^1(phi) = eps
    frustrated_sphere_indices: tuple[int, ...] | None  # Minimal UNSAT core S in ker(d2) with Hol(S)=-1


def _z3_xor_all(bits: Sequence[z3.BoolRef]) -> z3.BoolRef:
    if not bits:
        return z3.BoolVal(False)
    acc = bits[0]
    for b in bits[1:]:
        acc = z3.Xor(acc, b)
    return acc


def z3_check_2cocycle_flatness(
    cpx: SquierComplex,
    cell_signs: Sequence[int],
) -> CohomologyCheckResult:
    """Prove via Z3 whether delta^1(phi) == cell_signs is SAT (flat) or UNSAT (frustrated).

    When SAT: verifies and returns an explicit edge-phase gauge phi: E -> {+1, -1}.
    When UNSAT: extracts the Z3 UNSAT core and asserts mathematically that it forms a
    closed Squier 2-sphere S in ker(d2) whose 2-cell sign product is -1.
    """
    if len(cell_signs) != len(cpx.cells2):
        raise ValueError("cell_signs length mismatch")
    e_idx = {e: i for i, e in enumerate(cpx.edges)}
    phi_vars = [z3.Bool(f"phi_{i}") for i in range(len(cpx.edges))]

    solver = z3.Solver()
    solver.set("unsat_core", True)
    solver.set("core.minimize", True)
    track_to_idx: dict[str, int] = {}

    for c_i, (cell, sgn) in enumerate(zip(cpx.cells2, cell_signs)):
        if sgn not in (+1, -1):
            raise ValueError(f"Invalid sign {sgn}")
        edge_parity: dict[int, int] = defaultdict(int)
        for e in cell.path1:
            edge_parity[e_idx[e]] ^= 1
        for e in cell.path2:
            edge_parity[e_idx[e]] ^= 1
        active = [phi_vars[idx] for idx, par in sorted(edge_parity.items()) if par == 1]
        rhs = z3.BoolVal(sgn == -1)
        tname = f"c2_{c_i}"
        track_to_idx[tname] = c_i
        solver.assert_and_track(_z3_xor_all(active) == rhs, tname)

    res = solver.check()
    if res == z3.sat:
        model = solver.model()
        gauge: dict[Edge, int] = {}
        for i, e in enumerate(cpx.edges):
            val = z3.is_true(model.eval(phi_vars[i], model_completion=True))
            gauge[e] = -1 if val else +1
        for cell, expected in zip(cpx.cells2, cell_signs):
            p1_sgn = 1
            for e in cell.path1:
                p1_sgn *= gauge[e]
            p2_sgn = 1
            for e in cell.path2:
                p2_sgn *= gauge[e]
            assert p1_sgn * p2_sgn == expected, "Z3 gauge witness failed verification!"
        return CohomologyCheckResult(True, gauge, None)

    if res == z3.unsat:
        core_names = [str(lit) for lit in solver.unsat_core()]
        sphere_idx = tuple(sorted(track_to_idx[name] for name in core_names))
        _, d2 = cpx.boundary_matrices()
        vec = np.zeros(len(cpx.cells2), dtype=np.int8)
        hol = 1
        for idx in sphere_idx:
            vec[idx] = 1
            hol *= int(cell_signs[idx])
        assert np.all(((d2 @ vec) & 1) == 0), "Z3 UNSAT core is not a closed 2-cycle in ker(d2)!"
        assert hol == -1, f"Expected frustrated holonomy -1, got {hol}"
        return CohomologyCheckResult(False, None, sphere_idx)

    raise RuntimeError(f"Unexpected Z3 result: {res}")


def z3_classify_uniform_orientations(
    cpx: SquierComplex,
) -> dict[tuple[int, int], CohomologyCheckResult]:
    """Classify all 4 uniform (eps_crit, eps_peif) in {+1, -1}^2 via Z3."""
    out: dict[tuple[int, int], CohomologyCheckResult] = {}
    for ec in (+1, -1):
        for ep in (+1, -1):
            out[(ec, ep)] = z3_check_2cocycle_flatness(cpx, cpx.uniform_cell_signs(ec, ep))
    return out


def z3_synthesize_h1_holonomy(cpx: SquierComplex) -> dict[Edge, int] | None:
    """Synthesize via Z3 a curvature-free non-trivial 1-cocycle [phi] != 0 in H^1(D, Z_2).

    Returns an edge-phase map phi: E -> {+1, -1} satisfying:
      1. delta^1(phi) == +1 on every 2-cell in cpx (zero local diamond curvature), AND
      2. delta^0(psi) == phi is UNSAT for all vertex potentials psi: V -> {+1, -1},
    or returns None if H^1(D, Z_2) == 0 (e.g., on any confluent slice).
    """
    d1, d2 = cpx.boundary_matrices()
    cocycle_basis = f2_nullspace(d2.T)
    if not cocycle_basis:
        return None
    cobound_cols = d1.T
    _, piv_cb = f2_rref(cobound_cols)
    rk_cb = len(piv_cb)

    chosen: np.ndarray | None = None
    for vec in cocycle_basis:
        aug = np.hstack([cobound_cols, vec.reshape(-1, 1)])
        _, piv_aug = f2_rref(aug)
        if len(piv_aug) > rk_cb:
            chosen = vec
            break
    if chosen is None:
        return None

    phi_map = {e: (-1 if int(chosen[i]) == 1 else +1) for i, e in enumerate(cpx.edges)}

    for cell in cpx.cells2:
        p1 = 1
        for e in cell.path1:
            p1 *= phi_map[e]
        p2 = 1
        for e in cell.path2:
            p2 *= phi_map[e]
        assert p1 * p2 == 1, "Synthesized 1-cocycle is not curvature-free!"

    v_idx = {v: i for i, v in enumerate(cpx.verts)}
    psi_vars = [z3.Bool(f"psi_{i}") for i in range(len(cpx.verts))]
    s = z3.Solver()
    for (u, _p, _r, v), sgn in phi_map.items():
        s.add(z3.Xor(psi_vars[v_idx[u]], psi_vars[v_idx[v]]) == z3.BoolVal(sgn == -1))
    assert s.check() == z3.unsat, "Expected non-trivial H^1 cocycle, but vertex gauge exists!"
    return phi_map


# ---------------------------------------------------------------------------
# Model A: Homological Path-Flip Laplacian & Signed Path-Integral Hankel Rank
# ---------------------------------------------------------------------------

@dataclass(frozen=True)
class PathFlipAnalysis:
    """Spectral and path-integral analysis of the signed path-flip graph P(w)."""

    num_paths: int
    num_flips: int
    lambda_min: float
    is_flat: bool
    signed_path_sum: int | None
    interference_ratio: float | None


def analyze_path_flip_laplacian(
    cpx: SquierComplex,
    root_word: str,
    cell_signs: Sequence[int],
    tol: float = 1e-9,
) -> PathFlipAnalysis:
    """Build signed path-flip Laplacian L_eps(P(w)) and compute exact frustration gap / path sum.

    Vertices of P(w) are maximal reduction paths p: w ->* nf(w).
    Each elementary 2-cell application d: p <-> p' with sign eps(d) in {+1, -1} contributes
    the positive-semidefinite rank-1 term (|p> - eps(d)|p'>)(<p| - eps(d)<p'|) to L_eps.
    Thus lambda_min(L_eps) == 0 iff [eps] == 0 in H^2(D(w), Z_2).
    """
    paths = cpx.srs.all_maximal_paths(root_word)
    p_idx = {p: i for i, p in enumerate(paths)}
    nP = len(paths)
    L = np.zeros((nP, nP), dtype=np.float64)
    n_flips = 0

    for cell, sgn in zip(cpx.cells2, cell_signs):
        p1, p2 = cell.path1, cell.path2
        L1 = len(p1)
        for i, path in enumerate(paths):
            for k in range(len(path) - L1 + 1):
                if path[k : k + L1] == p1:
                    new_path = path[:k] + p2 + path[k + L1 :]
                    j = p_idx.get(new_path)
                    if j is not None:
                        L[i, i] += 1.0
                        L[j, j] += 1.0
                        L[i, j] -= float(sgn)
                        L[j, i] -= float(sgn)
                        n_flips += 1

    evals, evecs = np.linalg.eigh(L)
    lmin = float(evals[0])
    is_flat = abs(lmin) < tol
    if is_flat:
        v0 = evecs[:, 0]
        anchor = v0[0] if abs(v0[0]) > 1e-12 else v0[int(np.argmax(np.abs(v0)))]
        signs = np.sign(v0 / anchor)
        psum = int(round(float(np.sum(signs))))
        return PathFlipAnalysis(nP, n_flips, max(0.0, lmin), True, psum, abs(psum) / nP)
    return PathFlipAnalysis(nP, n_flips, lmin, False, None, None)


def signed_path_integral_dp(
    srs: SRS,
    w: str,
    edge_sign_fn: Callable[[str, int, int, str], int] | None = None,
) -> dict[str, int]:
    """Exact DAG dynamic-programming sum of phi(p) over all maximal paths p: w ->* nf."""
    memo: dict[str, dict[str, int]] = {}

    def dfs(u: str) -> dict[str, int]:
        if u in memo:
            return memo[u]
        st = srs.steps(u)
        if not st:
            memo[u] = {u: 1}
            return memo[u]
        acc: dict[str, int] = defaultdict(int)
        for pos, r_idx, v in st:
            s = 1 if edge_sign_fn is None else int(edge_sign_fn(u, pos, r_idx, v))
            for nf, cnt in dfs(v).items():
                acc[nf] += s * cnt
        res = dict(acc)
        memo[u] = res
        return res

    return dfs(w)


@dataclass(frozen=True)
class HankelRankStats:
    """Hankel / transfer-matrix ranks across midpoint word split w = w_L + w_R."""

    length: int
    half_dim: int
    num_multi_nf_words: int
    classical_mn_classes: int
    unsigned_path_rank: int
    signed_path_rank: int
    signed_exact_zeros: int
    total_words: int


def hankel_transfer_ranks(
    srs: SRS,
    half_len: int,
    edge_sign_fn: Callable[[str, int, int, str], int] | None = None,
) -> HankelRankStats:
    """Compare classical NF Myhill-Nerode classes vs unsigned/signed path-integral Hankel rank."""
    if edge_sign_fn is None:
        edge_sign_fn = lambda _u, pos, _r, _v: -1 if (pos & 1) else 1

    half_words = ["".join(t) for t in product(srs.alphabet, repeat=half_len)]
    N = len(half_words)
    M_plus = np.zeros((N, N), dtype=np.float64)
    M_signed = np.zeros((N, N), dtype=np.float64)
    nf_rows: set[tuple[tuple[str, ...], ...]] = set()
    multi_nf = 0

    for i, wL in enumerate(half_words):
        row_nfs: list[tuple[str, ...]] = []
        for j, wR in enumerate(half_words):
            w = wL + wR
            d_plus = signed_path_integral_dp(srs, w, None)
            d_sgn = signed_path_integral_dp(srs, w, edge_sign_fn)
            if len(d_plus) > 1:
                multi_nf += 1
            row_nfs.append(tuple(sorted(d_plus.keys())))
            M_plus[i, j] = float(sum(d_plus.values()))
            M_signed[i, j] = float(sum(d_sgn.values()))
        nf_rows.add(tuple(row_nfs))

    return HankelRankStats(
        length=2 * half_len,
        half_dim=N,
        num_multi_nf_words=multi_nf,
        classical_mn_classes=len(nf_rows),
        unsigned_path_rank=int(np.linalg.matrix_rank(M_plus)),
        signed_path_rank=int(np.linalg.matrix_rank(M_signed)),
        signed_exact_zeros=int(np.sum(M_signed == 0.0)),
        total_words=N * N,
    )


# ---------------------------------------------------------------------------
# Model B1: Exact DyadicMat Coined Multiway Quantum Walk U_phi = S_phi @ C
# ---------------------------------------------------------------------------

def hadamard_cascade_coin(d: int) -> DyadicMat:
    """Exact orthogonal DyadicMat coin of arbitrary degree d >= 1 in Z[1/sqrt(2)].

    Uses H^{otimes m} when d = 2^m, and an adjacent-pair Hadamard cascade otherwise.
    """
    if d <= 0:
        raise ValueError("Degree d must be >= 1")
    if d == 1:
        return DyadicMat.eye(1)
    if (d & (d - 1)) == 0:
        m = d.bit_length() - 1
        C = DyadicMat.hadamard()
        for _ in range(m - 1):
            C = C.kron(DyadicMat.hadamard())
        return C
    C = DyadicMat.eye(d)
    for i in range(d - 1):
        A = np.zeros((d, d), dtype=object)
        B = np.zeros((d, d), dtype=object)
        for j in range(d):
            if j not in (i, i + 1):
                A[j, j] = 2
        B[i, i] = 1
        B[i, i + 1] = 1
        B[i + 1, i] = 1
        B[i + 1, i + 1] = -1
        C = DyadicMat(A, B, 1) @ C
    return C


def coined_multiway_walk(
    cpx: SquierComplex,
    edge_signs: Sequence[int] | dict[Edge, int] | None = None,
) -> tuple[DyadicMat, dict[str, list[int]]]:
    """Build exact orthogonal DyadicMat multiway walk U_phi = S_phi @ C on directed darts.

    Each 1-cell e_idx = (u, pos, r, v) splits into two darts:
      2 * e_idx     : at u (pointing forward along e)
      2 * e_idx + 1 : at v (pointing backward along e)
    S_phi swaps 2*e_idx <-> phi(e) * (2*e_idx + 1), and C = bigoplus_v C_v acts locally at each word.
    """
    nE = len(cpx.edges)
    dim = 2 * nE
    if edge_signs is None:
        signs = [1] * nE
    elif isinstance(edge_signs, dict):
        signs = [int(edge_signs[e]) for e in cpx.edges]
    else:
        signs = [int(s) for s in edge_signs]
    if len(signs) != nE:
        raise ValueError("edge_signs length mismatch")

    S_A = np.zeros((dim, dim), dtype=object)
    for e_idx, s in enumerate(signs):
        if s not in (+1, -1):
            raise ValueError(f"Invalid edge sign {s}")
        S_A[2 * e_idx + 1, 2 * e_idx] = s
        S_A[2 * e_idx, 2 * e_idx + 1] = s
    S = DyadicMat(S_A)

    v_darts: dict[str, list[int]] = {v: [] for v in cpx.verts}
    for e_idx, (u, _pos, _r, v) in enumerate(cpx.edges):
        v_darts[u].append(2 * e_idx)
        v_darts[v].append(2 * e_idx + 1)

    blocks: dict[str, tuple[list[int], DyadicMat]] = {}
    max_k = 0
    for v, darts in v_darts.items():
        if not darts:
            continue
        Cv = hadamard_cascade_coin(len(darts))
        blocks[v] = (darts, Cv)
        max_k = max(max_k, Cv.k)

    C_A = np.zeros((dim, dim), dtype=object)
    C_B = np.zeros((dim, dim), dtype=object)
    for v, (darts, Cv) in blocks.items():
        scale = 1 << (max_k - Cv.k)
        for i, di in enumerate(darts):
            for j, dj in enumerate(darts):
                C_A[di, dj] = Cv.A[i, j] * scale
                C_B[di, dj] = Cv.B[i, j] * scale
    C = DyadicMat(C_A, C_B, max_k)
    U = S @ C
    return U, v_darts


def vertex_gauge_matrix(
    cpx: SquierComplex,
    v_darts: dict[str, list[int]],
    vertex_signs: dict[str, int],
) -> DyadicMat:
    """Diagonal vertex-gauge orthogonal matrix D_psi scaling all darts at vertex v by psi(v)."""
    dim = 2 * len(cpx.edges)
    A = np.zeros((dim, dim), dtype=object)
    for v, darts in v_darts.items():
        sgn = int(vertex_signs.get(v, 1))
        if sgn not in (+1, -1):
            raise ValueError(f"Invalid vertex sign {sgn}")
        for d in darts:
            A[d, d] = sgn
    return DyadicMat(A)


def walk_nf_probabilities_and_echo(
    cpx: SquierComplex,
    edge_signs: Sequence[int] | dict[Edge, int] | None,
    w_init: str,
    target_verts: Sequence[str],
    steps: int = 8,
) -> tuple[DyadicMat, list[Dyadic], list[Dyadic]]:
    """Evolve exact DyadicMat walk U_phi^t |psi_0> and compute exact NF probability & echo.

    Returns (U_phi, probs, echoes) where:
      probs[t-1]  = P_t(target_verts) in Z[1/sqrt(2)]
      echoes[t-1] = <psi_0| (U^T)^t B_target U^t |psi_0> = 1 - 2 * P_t(target_verts)
    for the target phase-flip observable B_target = I - 2 * Pi_target.
    """
    U, v_darts = coined_multiway_walk(cpx, edge_signs)
    dim = U.shape[0]
    init_darts = v_darts[w_init]
    if not init_darts:
        raise ValueError(f"Initial vertex {w_init!r} has no incident darts")

    d0 = len(init_darts)
    if (d0 & (d0 - 1)) == 0:
        m = d0.bit_length() - 1
        if m % 2 == 0:
            k = m // 2
            psiA = np.zeros((dim, 1), dtype=object)
            for d in init_darts:
                psiA[d, 0] = 1
            psi = DyadicMat(psiA, None, k)
        else:
            k = (m + 1) // 2
            psiA = np.zeros((dim, 1), dtype=object)
            psiB = np.zeros((dim, 1), dtype=object)
            for d in init_darts:
                psiB[d, 0] = 1
            psi = DyadicMat(psiA, psiB, k)
    else:
        psiA = np.zeros((dim, 1), dtype=object)
        psiA[init_darts[0], 0] = 1
        psi = DyadicMat(psiA)

    target_darts = [d for v in target_verts for d in v_darts[v]]
    probs: list[Dyadic] = []
    echoes: list[Dyadic] = []
    cur = psi
    for _ in range(steps):
        cur = U @ cur
        p_t = Dyadic.zero()
        for d in target_darts:
            amp = cur.entry(d, 0)
            p_t = p_t + (amp * amp)
        probs.append(p_t)
        echoes.append(Dyadic.one() - (Dyadic(2) * p_t))
    return U, probs, echoes


# ---------------------------------------------------------------------------
# Model B2: Exact DyadicMat Local Unitary Rewrite Circuits (1D & 2D Grids)
# ---------------------------------------------------------------------------

def local_rewrite_gate(lhs: str, rhs: str, det_sign: int = +1) -> DyadicMat:
    """Exact orthogonal DyadicMat gate on (C^2)^{otimes k} acting on span{|lhs>, |rhs>}.

    Encoding: 'a' -> 0, 'b' -> 1.
    - det_sign == +1: planar rotation R_{pi/4} = (1/sqrt(2)) [[1, -1], [1, 1]] (matchgate!)
    - det_sign == -1: Hadamard H = (1/sqrt(2)) [[1, 1], [1, -1]] (breaks matchgate det!)
    Acts as identity on all computational basis states outside {lhs, rhs}.
    """
    if len(lhs) != len(rhs) or lhs == rhs:
        raise ValueError(f"Expected distinct equal-length binary rules, got {lhs!r} -> {rhs!r}")
    if det_sign not in (+1, -1):
        raise ValueError("det_sign must be +1 or -1")
    k = len(lhs)
    dim = 1 << k
    i_l = int(lhs.replace("a", "0").replace("b", "1"), 2)
    i_r = int(rhs.replace("a", "0").replace("b", "1"), 2)
    A = np.zeros((dim, dim), dtype=object)
    B = np.zeros((dim, dim), dtype=object)
    for idx in range(dim):
        if idx not in (i_l, i_r):
            A[idx, idx] = 2
    if det_sign == +1:
        B[i_l, i_l] = 1
        B[i_l, i_r] = -1
        B[i_r, i_l] = 1
        B[i_r, i_r] = 1
    else:
        B[i_l, i_l] = 1
        B[i_l, i_r] = 1
        B[i_r, i_l] = 1
        B[i_r, i_r] = -1
    return DyadicMat(A, B, 1)


def srs_circuit_sweep_dyadic(srs: SRS, n: int, det_sign: int = +1) -> DyadicMat:
    """Build exact DyadicMat one-sweep unitary layer for a 2-symbol length-preserving SRS."""
    U = DyadicMat.eye(1 << n)
    for rule in srs.rules:
        k = len(rule.lhs)
        g = local_rewrite_gate(rule.lhs, rule.rhs, det_sign=det_sign)
        for offset in range(k):
            for pos in range(offset, n - k + 1, k):
                G = DyadicMat.embed_gate(g, n, list(range(pos, pos + k)))
                U = G @ U
    return U


def srs_circuit_sweep_float(srs: SRS, n: int, det_sign: int = +1) -> np.ndarray:
    """Float64 counterpart of srs_circuit_sweep_dyadic (for fast n=8 sweeps)."""
    U = np.eye(1 << n, dtype=np.float64)
    for rule in srs.rules:
        k = len(rule.lhs)
        g = local_rewrite_gate(rule.lhs, rule.rhs, det_sign=det_sign)
        for offset in range(k):
            for pos in range(offset, n - k + 1, k):
                G = DyadicMat.embed_gate(g, n, list(range(pos, pos + k))).to_float()
                U = G @ U
    return U


def grid2d_edges(rows: int, cols: int) -> list[tuple[int, int]]:
    """Directed horizontal (left->right) and vertical (top->bottom) edges on a rows x cols grid."""
    edges: list[tuple[int, int]] = []
    for r in range(rows):
        for c in range(cols):
            idx = r * cols + c
            if c + 1 < cols:
                edges.append((idx, idx + 1))
            if r + 1 < rows:
                edges.append((idx, idx + cols))
    return edges


def verify_grid2d_parity_confluence(rows: int, cols: int) -> bool:
    """Exhaustively verify that 2D R_par2D ({ba->ab, bb->aa} on all grid bonds) is 100% confluent.

    Every bitstring on rows x cols uniquely reduces to 0 (all 'a') if popcount is even,
    or to a single 'b' at the bottom-right corner (index rows*cols - 1) if popcount is odd.
    """
    n = rows * cols
    edges = grid2d_edges(rows, cols)
    memo: dict[int, set[int]] = {}

    def get_nfs(state: int) -> set[int]:
        if state in memo:
            return memo[state]
        nxt: list[int] = []
        for u, v in edges:
            bu = (state >> (n - 1 - u)) & 1
            bv = (state >> (n - 1 - v)) & 1
            if bu == 1:
                nxt.append(state ^ (1 << (n - 1 - u)) ^ (1 << (n - 1 - v)))
        if not nxt:
            memo[state] = {state}
            return memo[state]
        acc: set[int] = set()
        for ns in nxt:
            acc |= get_nfs(ns)
        memo[state] = acc
        return acc

    for st in range(1 << n):
        nfs = get_nfs(st)
        expected = 1 if (st.bit_count() & 1) else 0
        if nfs != {expected}:
            return False
    return True


def grid2d_parity_sweep_dyadic(rows: int, cols: int, det_sign: int = +1) -> DyadicMat:
    """Exact DyadicMat separated-rule sweep for 2D confluent R_par2D on rows x cols qubits."""
    n = rows * cols
    edges = grid2d_edges(rows, cols)
    g_ba = local_rewrite_gate("ba", "ab", det_sign=det_sign)
    g_bb = local_rewrite_gate("bb", "aa", det_sign=det_sign)
    U = DyadicMat.eye(1 << n)
    for u, v in edges:
        U = DyadicMat.embed_gate(g_ba, n, [u, v]) @ U
    for u, v in edges:
        U = DyadicMat.embed_gate(g_bb, n, [u, v]) @ U
    return U


def grid2d_parity_sweep_float(rows: int, cols: int, det_sign: int = +1) -> np.ndarray:
    """Float64 counterpart of grid2d_parity_sweep_dyadic (for fast 2x4 = 8-qubit sweeps)."""
    n = rows * cols
    edges = grid2d_edges(rows, cols)
    g_ba = local_rewrite_gate("ba", "ab", det_sign=det_sign)
    g_bb = local_rewrite_gate("bb", "aa", det_sign=det_sign)
    U = np.eye(1 << n, dtype=np.float64)
    for u, v in edges:
        U = DyadicMat.embed_gate(g_ba, n, [u, v]).to_float() @ U
    for u, v in edges:
        U = DyadicMat.embed_gate(g_bb, n, [u, v]).to_float() @ U
    return U


def operator_schmidt_stats(
    M: DyadicMat | np.ndarray,
    left_qubits: Sequence[int],
    num_qubits: int,
    tol: float = 1e-10,
) -> tuple[int, float, np.ndarray]:
    """Compute exact operator Schmidt rank and von Neumann entropy S_op (bits) across left|right."""
    arr = M.to_float() if isinstance(M, DyadicMat) else np.asarray(M, dtype=np.float64)
    right_qubits = [q for q in range(num_qubits) if q not in left_qubits]
    order = list(left_qubits) + right_qubits
    nL, nR = len(left_qubits), len(right_qubits)
    T = arr.reshape([2] * (2 * num_qubits))
    perm = order + [num_qubits + q for q in order]
    T = T.transpose(perm).reshape(1 << nL, 1 << nR, 1 << nL, 1 << nR)
    T = T.transpose(0, 2, 1, 3).reshape(1 << (2 * nL), 1 << (2 * nR))
    sv = np.linalg.svd(T, compute_uv=False)
    sv = sv[sv > tol]
    probs = (sv ** 2) / float(np.sum(sv ** 2))
    entropy = float(-np.sum(probs * np.log2(probs))) if len(probs) else 0.0
    if abs(entropy) < 1e-12:
        entropy = 0.0
    return int(len(sv)), entropy, sv
