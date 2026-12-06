# Quantum vs. Classical Catalytic Space (`QCL` / `CL` / `DQC1`) & Non-Clifford Tree Merging

All constructions, exact algebraic checks over $\mathbb{Z}[1/\sqrt{2}]$, numerical optimizations, and Z3 SMT proofs referenced below are implemented in `src/pvp_core/catalytic_probe.py` and verified by `tests/test_catalytic_probe.py`.

---

## Executive Summary

We attack two open structural questions connecting Cook–Mertz / Williams catalytic Tree Evaluation (`arXiv:2502.17779`) and Quantum Catalytic Space `QCL` (`arXiv:2506.16324`):

1. **Investigation A (Non-Clifford Quantum Catalytic Tree Merging):**
   - **Constructive Nilpotency Ladder (`s = 1, c = 1` over $\mathbb{Z}[1/\sqrt{2}]$):**
     - Classical `s = 1, c = 1` cannot compute $\mathrm{AND}(x_1, x_2)$ because $S_4 = \mathrm{AGL}(2, \mathbb{F}_2)$ is purely affine over $\mathbb{F}_2$ (24 permutations, all degree $\le 1$). Classical `s = 1, c = 2` succeeds via Cook–Mertz (`B T A T B T A T`), restoring arbitrary quantum catalysts $|\tau\rangle \in \mathbb{C}^4$ for all 16 Pauli pairs $\{I, X, Y, Z\}^2$, but shatters immediately on Clifford $H$.
     - Zero-catalyst quantum `s = 1, c = 0` cannot implement exact phase-free $X^{x_1 x_2}$ because $\det(X^{x_1 x_2}) = (-1)^{x_1 x_2}$ has $\mathbb{F}_2$-degree 2 while $\det(C(U_1, U_2))$ has degree $\le 1$; sequential 1-wire Barrington commutators achieve $(iX)^{x_1 x_2}$ in $SU(2)$ and $R_y(-\pi/2)^{x_1 x_2}$ in $O(2)$ only up to phase.
     - **New exact `s = 1, c = 1` witness (`ch_commutator_s1_c1`):** Using $W = (H \otimes I)\,\mathrm{CH}_{0\to 1}\,(H \otimes I) \in O(4, \mathbb{Z}[1/\sqrt{2}])$, the 4-query commutator $[I \otimes U_1, W(I \otimes U_2)W^T]$ implements **exact phase-free** $X^{x_1 x_2} \otimes I_2$ on $U_i = X^{x_i}$, beating both classical `s = 1, c = 1` and quantum `s = 1, c = 0`. Recursively composing it evaluates **any height-$h$ binary classical AND tree ($2^h$ leaves) in $s = 1, c = 1$ (2 qubits total, $O(1)$ space independent of $h$)**. It restores $|\tau\rangle$ on all 16 Pauli pairs (2-step nilpotency of $\mathcal{P}_1$) and shatters on $H$ ($\mathrm{defect} = 2.0$).
     - **Real Clifford $D_4 = \langle H, X, Z\rangle$ (`d4_clifford_commutator_detector`):** Because $D_4$ is 3-step nilpotent ($[[D_4, D_4], D_4] = \{\pm I\}$), the pure-Clifford 8-query commutator $[[I \otimes U_1, I \otimes U_2], W_{\mathrm{CX}}]$ restores every $|\tau\rangle \in \mathbb{C}^2$ across all $64$ pairs in $D_4^2$ ($24/64$ flips), and shatters immediately on non-Clifford $T$.
   - **Exact Non-Clifford Obstructions (Theorems A1–A3):**
     - **Theorem A1 (1-Query-Per-Child Exact Catalytic Decoupling):** On $s = 1$ clean qubit and arbitrary $c \ge 1$ catalytic qubits, any circuit making 1 query each to $(U_1, \dots, U_q)$ over any group $G$ spanning $M_2(\mathbb{C})$ (including Pauli, $O(2)$, $SU(2)$) and satisfying exact catalytic restoration must decouple completely ($W_j = w_j \otimes V_j$), conferring zero advantage over $s = 1, c = 0$.
     - **Theorem A2 (Connected-Determinant No-Phase-Kickback):** On connected simple/perfect Lie groups $SU(2^b)^d$ (and by density on discrete non-Clifford $\langle H, T\rangle^d$), no catalytic branch word $w(U_1, \dots, U_d)$ can produce a non-constant scalar phase $c(U_1, \dots, U_d) I_{2^c}$ on the catalyst.
     - **Theorem A3 (Hessian-Rank Clean-Space Monogamy / No-Compression Theorem):** For **any** exact quantum catalytic circuit with $s$ clean qubits, **arbitrary** $c \ge 0$ catalytic qubits, and **arbitrary** query count $q$ (even with inverses, controlled oracles, and arbitrary $C^2$ oracle dependence), realizing $P(\Pi_S) = F(U_1, \dots, U_d)$ for a rank-$r$ clean projector $\Pi_S$, at every zero $x_0$ of $F$:
       $$\operatorname{rank}_{\mathbb{R}} H_F(x_0) \le 2r \quad (\text{complex } U(2^{s+c})), \qquad \operatorname{rank}_{\mathbb{R}} H_F(x_0) \le r \quad (\text{real } O(2^{s+c})).$$
       For the $d$-child Quantum OR tree $F_{\mathrm{OR}}(U_1, \dots, U_d) = 1 - \prod_{j=1}^d |\langle 0^b | U_j | 0^b\rangle|^2$ on $SU(2^b)^d$ (or by Zariski density on discrete $\langle H, T\rangle$ / $\langle \mathrm{Toffoli}, H\rangle$), $\operatorname{rank}_{\mathbb{R}} H_{F_{\mathrm{OR}}}(I,\dots,I) = 2d(2^b - 1)$. For a binary tree of height $h$ ($d = 2^h, b = 1$), this forces **$s \ge h + 1$ clean qubits** — matching the zero-catalyst upper bound to the **exact single qubit** (zero catalytic compression!). It also geometrically separates sequential 1-wire composition $F_{\mathrm{overlap}} = 1 - |\langle 0|U_1^\dagger U_2|0\rangle|^2$ ($\operatorname{rank}_{\mathbb{R}} H = 2 \le 2^1$, achievable at $s = 1, c = 0$) from independent 2-child fan-in $F_{\mathrm{OR}}$ ($\operatorname{rank}_{\mathbb{R}} H = 4 > 2^1$, forcing $s \ge 2$).

2. **Investigation B (Classical Catalytic Permutations $S_{2^{s+c}}$ vs. `Toffoli + H` / `BQL`):**
   - **Theorem B1 (Diagonal Heisenberg Observable & Specht-Sector Identicality):** For **every** permutation $P \in S_{2^{s+c}}$ (restoring or non-restoring), $P^T (Z_0 \otimes I) P = \operatorname{diag}((-1)^{\mathrm{bit}_0(P(y,\tau))})$ is diagonal in the computational basis. Consequently, the uniform-catalyst sector $A_0 = |0^s\rangle\langle 0^s| \otimes |u_C\rangle\langle u_C|$ and the $(C - 1)$-dimensional Specht zero-sum sector $A_W = |0^s\rangle\langle 0^s| \otimes (I_C - |u_C\rangle\langle u_C|)$ yield identical averaged expectations equal to $\mathrm{dqc1\_trace}(P) \in \frac{1}{2^{c-1}}\mathbb{Z} \cap [-1, 1]$ (Z3-proved `unsat` for all $P \in S_8$ and $S_{16}$).
   - **Theorem B2 (Exact Specht Decoupling Under Catalytic Invariance):** $\langle 0^s, u_C | P^T (Z_0 \otimes I) P | 0^s, w\rangle = 0$ for every zero-sum Specht vector $w \in W_C$ if and only if $\mathrm{bit}_0(P(0^s, \tau))$ is independent of $\tau$ (Z3-proved `unsat` for $S_8, S_{16}$). Although intermediate steps of Cook–Mertz traverse $R^S \otimes W_C$ (leakage norm up to $1/\sqrt{2}$), exact restoration annihilates all Specht leakage at readout.
   - **Theorem B3 (BCKLS Collapse & Zero-Sign-Problem `DQC1_Toffoli`):** By pairwise vertex-disjointness of the $2^c$ halting trajectories from $(0^s, \tau)$, $\mathbb{E}_\tau[\mathrm{Time}(x, \tau)] \le 2^s$, giving $\mathsf{PromiseCL} \subseteq \mathsf{PromiseZPP} \subseteq \mathsf{PromiseBPP}$. Even dropping restoration, polynomial-size classical `Toffoli` circuits under DQC1 trace readout have $\ell_1$ row norm $1$, $\mathrm{sde} = 0$, zero Monte Carlo sign problem ($\mathrm{Var} \le 1$), and sit strictly in $\mathsf{PromiseBPP}$ ($\mathsf{DQC1}_{\mathrm{Toffoli}} = \mathsf{PromiseBPP}$). Hence $\mathsf{PromiseBQP} \subseteq \mathsf{PromiseCL} \implies \mathsf{PromiseBQP} = \mathsf{PromiseZPP} = \mathsf{PromiseBPP}$.
   - **Exact `Toffoli + H` Algebraic Witnesses (`DyadicMat`):**
     - `H_1 T_{120} H_1` ($s = 1, c = 2$) splits the Specht and uniform sectors ($A_0 = +1$ vs. $A_W/3 = +1/3$, discrepancy $2/3$), creates non-diagonal Heisenberg norm $2.0$, $\mathrm{sde} = 2$, and $\ell_1 = 2.0$.
     - 3-qubit Grover iterates $\mathrm{Grover}^m$ ($s = 1, c = 2$) produce exact DQC1 traces $1/2, 5/8, 25/32, 65/128$ (denominator $2^{2m-1}$), escaping the classical $S_8$ lattice $\frac{1}{2}\mathbb{Z}$ at $m = 2$ and escaping $S_{2^{1+c}}$ for any fixed $c$ at $m > c/2$.
     - $H^{\otimes h}$ has exact $\ell_1$ row norm $2^{h/2}$ and $\mathrm{sde} = h$, matching the exact $2^{h/2}$ computational-basis Feynman path-sum $\ell_1$ blowup for circuits with $h$ Hadamards vs. $1$ for arbitrary `Toffoli` circuits.

---

## Detailed Mathematical Proofs — Investigation A

### 1. Block Characterization of Exact Quantum Catalytic Restoration

Let $\mathcal{H}_S = \mathbb{C}^{2^s}$ (clean register) and $\mathcal{H}_C = \mathbb{C}^{2^c}$ (catalyst register, $D = 2^c$). For any unitary $C \in U(2^{s+c})$, define the $2^s$ operators $M_y \in M_D(\mathbb{C})$ ($y \in \{0, 1\}^s$) by
$$M_y := (\langle y | \otimes I_C)\, C\, (|0^s\rangle \otimes I_C),$$
so that $C(|0^s\rangle \otimes |\tau\rangle) = \sum_{y \in \{0,1\}^s} |y\rangle \otimes (M_y |\tau\rangle)$.

**Lemma A0 (Exact Restoration $\iff$ Scalar Blocks).** *The following are equivalent:*
1. *There exists a unit vector $|\phi\rangle \in \mathcal{H}_S$ such that $C(|0^s\rangle \otimes |\tau\rangle) = |\phi\rangle \otimes |\tau\rangle$ for all $|\tau\rangle \in \mathcal{H}_C$.*
2. *For all $|\tau\rangle \in \mathcal{H}_C$, there exists a phase $e^{i\theta(\tau)}$ such that $C(|0^s\rangle \otimes |\tau\rangle) = e^{i\theta(\tau)} |\phi\rangle \otimes |\tau\rangle$ (up to absorbing a global phase into $|\phi\rangle$).*
3. *For every $y \in \{0,1\}^s$, $M_y = \phi_y I_D$ with $\phi_y = \langle y | \phi\rangle \in \mathbb{C}$.*

*Proof.* $(3) \iff (1)$ is immediate from linearity. For $(2) \implies (1)$, applying $C$ to $|\tau_1\rangle + |\tau_2\rangle$ for orthogonal $|\tau_1\rangle, |\tau_2\rangle$ yields
$$|\phi\rangle \otimes (e^{i\theta(\tau_1)}|\tau_1\rangle + e^{i\theta(\tau_2)}|\tau_2\rangle) = e^{i\theta(\tau_1 + \tau_2)} |\phi\rangle \otimes (|\tau_1\rangle + |\tau_2\rangle),$$
forcing $e^{i\theta(\tau_1)} = e^{i\theta(\tau_2)}$ for all unit $|\tau_1\rangle, |\tau_2\rangle$. $\square$

---

### 2. Constructive Baselines & the Nilpotency Hierarchy

| Setting (`s`, `c`, gate set) | Classical `AND` $X^{x_1 x_2} \otimes I$? | Restoration Group | Witness / Obstruction |
|---|---|---|---|
| Classical `s=1, c=1`, $S_4$ | **No** | — | $S_4 = \mathrm{AGL}(2, \mathbb{F}_2)$ (degree $\le 1$) |
| Quantum `s=1, c=0`, $U(2)$ | **No** (exact phase); **Yes** up to phase $i^{x_1 x_2}$ | — | $\det(X^{x_1 x_2}) = (-1)^{x_1 x_2}$ degree 2 vs. $\det(C)$ degree 1; Barrington `[X, T X T^dag]` gives $iX$ |
| Classical `s=1, c=2`, $S_8$ | **Yes** (8 gates) | Pauli $\mathcal{P}_1^2$ | Cook–Mertz `B T A T B T A T`; breaks on $H$ ($\mathrm{defect} = 2.0$) |
| Quantum `s=1, c=1`, $O(4, \mathbb{Z}[\frac{1}{\sqrt{2}}])$ | **Yes** (4 queries + `CH`) | Pauli $\mathcal{P}_1^2$ | `ch_commutator_s1_c1`: $W = (H\otimes I)\mathrm{CH}(H\otimes I)$; recursive height-$h$ tree in $O(1)$ qubits; breaks on $H$ ($\mathrm{defect} = 2.0$) |
| Quantum `s=1, c=1`, pure Clifford | — | Real Clifford $D_4^2$ | `d4_clifford_commutator_detector`: $[[I\otimes U_1, I\otimes U_2], W_{\mathrm{CX}}]$, 24/64 flips, 0 defect on $D_4^2$; breaks on $T$ ($\mathrm{defect} > 0.25$) |
| Quantum `s=1`, any $c$, any $q$ | **No** for $F_{\mathrm{OR}}$ on $SU(2)^2$ | Non-Clifford $\langle H, T\rangle$ / $SU(2)$ | Theorem A3 ($\operatorname{rank}_{\mathbb{R}} H_{F_{\mathrm{OR}}} = 4 > 2^1$) |

**Why `ch_commutator_s1_c1` works on $\{I, X\}$ and $\mathcal{P}_1$:**
In the $\{|+\rangle, |-\rangle\}$ eigenbasis of clean wire $0$, $W = |+\rangle\langle +| \otimes I + |-\rangle\langle -| \otimes H$, so
$$C(U_1, U_2) = |+\rangle\langle +| \otimes [U_1, U_2] \;+\; |-\rangle\langle -| \otimes [U_1, H U_2 H].$$
For $U_1 = X^{x_1}, U_2 = X^{x_2}$: $[X^{x_1}, X^{x_2}] = +I_2$, while $[X^{x_1}, Z^{x_2}] = (-1)^{x_1 x_2} I_2$, giving $(|+\rangle\langle +| + (-1)^{x_1 x_2}|-\rangle\langle -|) \otimes I_2 = X^{x_1 x_2} \otimes I_2$ identically!

---

### 3. Theorem A1 (1-Query-Per-Child Exact Catalytic Decoupling)

**Theorem A1.** *Let $s = 1$, $c \ge 1$ ($D = 2^c$), and let $G \subseteq U(2)$ be any subset whose $\mathbb{C}$-linear span is $M_2(\mathbb{C})$ (e.g. $\{I, X, Z, XZ\}$, $O(2)$, or $SU(2)$). Consider any catalytic circuit*
$$C(U_1, \dots, U_q) = W_q V_q(U_q) W_{q-1} \cdots W_1 V_1(U_1) W_0 \in U(2D)$$
*making one query to each independent single-qubit oracle $U_j \in G$ on an arbitrary wire $w_j$ (absorbed onto wire $0$ via SWAPs into $W_{j-1}, W_j$, so WLOG $V_j(U_j) = U_j \otimes I_D$). If $C$ satisfies exact catalytic restoration for all $(U_1, \dots, U_q) \in G^q$, then there exist unitaries $U_0, V_1, \dots, V_{q-1} \in U(D)$, a unit state $|\psi_0\rangle \in \mathbb{C}^2$, and 1-qubit unitaries $w_1, \dots, w_q \in U(2)$ such that:*
$$W_0(|0\rangle \otimes I_D) = |\psi_0\rangle \otimes U_0, \qquad W_j = w_j \otimes V_j \;\; (1 \le j \le q-1), \qquad W_q = w_q \otimes (V_{q-1}\cdots V_1 U_0)^\dagger.$$
*Consequently, $|\phi(U_1, \dots, U_q)\rangle = w_q U_q w_{q-1} \cdots w_1 U_1 |\psi_0\rangle$ is identically realizable with $c = 0$ catalytic qubits.*

*Proof.* Partition each $W_j \in U(2D)$ into $2 \times 2$ blocks $(W_j)_{a, b} \in M_D(\mathbb{C})$ ($a, b \in \{0, 1\}$). Expanding $M_y(U_1, \dots, U_q) = (\langle y| \otimes I_D) C (|0\rangle \otimes I_D)$ gives
$$M_y(U_1, \dots, U_q) = \sum_{a_1, b_1, \dots, a_q, b_q \in \{0,1\}} \left(\prod_{j=1}^q (U_j)_{b_j, a_j}\right) (W_q)_{y, b_q} (W_{q-1})_{a_q, b_{q-1}} \cdots (W_1)_{a_2, b_1} (W_0)_{a_1, 0}.$$
Since $\operatorname{span}_{\mathbb{C}}(G) = M_2(\mathbb{C})$, the $4^q$ coordinate monomials $\prod_{j=1}^q (U_j)_{b_j, a_j}$ are linearly independent functions on $G^q$. By Lemma A0, $M_y \in \mathbb{C} I_D$ on $G^q$ implies that for **every** index tuple $(y, b_q, a_q, \dots, b_1, a_1)$, the matrix product
$$P(y, b_q, a_q, \dots, b_1, a_1) := (W_q)_{y, b_q} (W_{q-1})_{a_q, b_{q-1}} \cdots (W_1)_{a_2, b_1} (W_0)_{a_1, 0} = c_{y, b_q, \dots, a_1} I_D$$
is a scalar multiple of $I_D$.

We apply the following **Unitary-Scalar Lemma**: *If $A_1, \dots, A_k \in M_D(\mathbb{C})$ satisfy $A_i^\dagger A_j = g_{ij} I_D$ for all $i, j$ with scalars $g_{ij} \in \mathbb{C}$ and not all $A_i = 0$, then there exists a single unitary $U \in U(D)$ and scalars $\alpha_i \in \mathbb{C}$ such that $A_i = \alpha_i U$ for all $i$.*
*Proof of Lemma:* Whenever $g_{ii} > 0$, $(g_{ii}^{-1/2} A_i)^\dagger (g_{ii}^{-1/2} A_i) = I_D$, so $A_i = \sqrt{g_{ii}} U_i$ with $U_i \in U(D)$. For any two nonzero $A_i, A_j$, $U_i^\dagger U_j = (g_{ij} / \sqrt{g_{ii} g_{jj}}) I_D$. Since $U_i^\dagger U_j \in U(D)$ is unitary (invertible, cannot be $0$), $|g_{ij}| = \sqrt{g_{ii} g_{jj}}$ and $U_j = e^{i\theta_{ij}} U_i$. Picking one $i_0$ with $g_{i_0 i_0} > 0$ and setting $U = U_{i_0}$ gives $A_j = \alpha_j U$ for all $j$. $\square$

Now induct backwards from $W_q$ using unitarity $\sum_y (W_q)_{y, b_q}^\dagger (W_q)_{y, b_q} = I_D$: for any two partial prefixes $Q = (W_{q-1})_{a_q, b_{q-1}} \cdots (W_0)_{a_1, 0}$ and $Q'$:
$$Q^\dagger Q' = \sum_{y \in \{0,1\}} ((W_q)_{y, b_q} Q)^\dagger ((W_q)_{y, b_q} Q') = \left(\sum_y c^* c'\right) I_D.$$
Summing iteratively over $a_q$, then $a_{q-1}$, ..., down to $a_2$ using unitarity $\sum_{a_j} (W_{j-1})_{a_j, b_{j-1}}^\dagger (W_{j-1})_{a_j, b_{j-1}} = I_D$ yields:
1. $(W_0)_{a_1, 0}^\dagger (W_0)_{a_1', 0} = g_{a_1, a_1'} I_D$ with $g_{00} + g_{11} = 1$. By the Unitary-Scalar Lemma, $(W_0)_{a_1, 0} = \psi_{a_1} U_0$ for a single $U_0 \in U(D)$ and unit $|\psi_0\rangle \in \mathbb{C}^2$.
2. Fix $a_1$ with $\psi_{a_1} \neq 0$. At step $j = 1$, cancelling $|\psi_{a_1}|^2 > 0$ and $U_0$ gives $(W_1)_{a_2, b_1}^\dagger (W_1)_{a_2', b_1'} = h I_D$ for all $(a_2, b_1), (a_2', b_1') \in \{0,1\}^2$. By the Unitary-Scalar Lemma, $(W_1)_{a_2, b_1} = (w_1)_{a_2, b_1} V_1$ for a single $V_1 \in U(D)$ and unitary $w_1 \in U(2)$, i.e., $W_1 = w_1 \otimes V_1$.
3. Repeating for $j = 2, \dots, q-1$ yields $W_j = w_j \otimes V_j$. Finally $(W_q)_{y, b_q} (V_{q-1}\cdots V_1 U_0) = (w_q)_{y, b_q} I_D$ forces $W_q = w_q \otimes (V_{q-1}\cdots V_1 U_0)^\dagger$. $\square$

*Numerical Verification:* `verify_q2_decoupling_numerically` actively maximizes wire-0/wire-1 entanglement (which vanishes on both $I$ and SWAP) subject to exact restoration on $s = 1, c = 1, q = 2$; both Pauli and $SU(2)$ collapse to `max_true_ent < 1e-13` (zero to machine precision).

---

### 4. Theorem A2 (Connected-Determinant No-Phase-Kickback)

**Theorem A2.** *For any connected subgroup $G \subseteq SU(2^b)$ (in particular $G = SU(2^b)$ or $SO(2^b)$) and any word $w(U_1, \dots, U_d) = K_q V_q \cdots K_1 V_1 K_0$ in $U(D)$ ($V_j$ equal to $U_{i_j}$ or $U_{i_j}^\dagger$ embedded on any subset of wires, fixed $K_j \in U(D)$): if $w(U_1, \dots, U_d) = c(U_1, \dots, U_d) I_D$ for all $(U_1, \dots, U_d) \in G^d$, then $c(U_1, \dots, U_d)$ is constant.*

*Proof.* Every $V_j \in SU(D)$ has $\det(V_j) = 1$, so $c(U_1, \dots, U_d)^D = \det(w(U_1, \dots, U_d)) = \det(K_q \cdots K_0)$ is constant on $G^d$. Since $G^d$ is connected and $c$ is continuous taking values in a finite set of $D$-th roots, $c$ is constant. By Euclidean density of $\langle H, T\rangle$ in $PU(2) \cong SO(3)$ (and of $\langle \mathrm{Toffoli}, H\rangle$ in $O(2^b)$ for $b \ge 3$), any catalytic commutator identity over discrete non-Clifford gates extends continuously to the connected component $SU(2^b)^d$ and collapses to a constant phase. $\square$

---

### 5. Theorem A3 (Hessian-Rank Clean-Space Monogamy / No-Compression Theorem)

**Theorem A3 (Exact Clean-Space Monogamy Bound).** *Let $X$ be a real $C^2$ manifold of oracle tuples (e.g., $X = SU(2^b)^d$ or $SO(2^b)^d$). Suppose a quantum catalytic circuit $C(x)$ on $s$ clean qubits and **arbitrary** $c \ge 0$ catalytic qubits (with arbitrary query count $q$, arbitrary fixed gates, arbitrary inverse/controlled oracle access, and $C^2$-smooth dependence on $x \in X$) satisfies exact catalytic restoration $C(x)(|0^s\rangle \otimes |\tau\rangle) = |\phi(x)\rangle \otimes |\tau\rangle$ for all $x \in X$ and all $|\tau\rangle \in \mathbb{C}^{2^c}$. Let $\Pi_S$ be any orthogonal projector of rank $r \in \{1, \dots, 2^s - 1\}$ on $\mathcal{H}_S$, and let $F(x) := \langle \phi(x) | \Pi_S | \phi(x) \rangle$.*
*Then at every zero $x_0 \in X$ with $F(x_0) = 0$, $x_0$ is a critical point of $F$ and the intrinsic real Hessian bilinear form $H_F(x_0)$ on $T_{x_0} X$ satisfies:*
$$\operatorname{rank}_{\mathbb{R}} H_F(x_0) \le 2r \quad (\text{complex } U(2^{s+c})), \qquad \operatorname{rank}_{\mathbb{R}} H_F(x_0) \le r \quad (\text{real } O(2^{s+c})).$$
*In particular, for single-qubit measurement ($r = 2^{s-1}$): $2^s \ge \operatorname{rank}_{\mathbb{R}} H_F(x_0)$ (complex) and $2^{s-1} \ge \operatorname{rank}_{\mathbb{R}} H_F(x_0)$ (real). For arbitrary clean-register measurement ($r \le 2^s - 1$): $2(2^s - 1) \ge \operatorname{rank}_{\mathbb{R}} H_F(x_0)$ (complex).*

*Proof.* Diagonalize $\Pi_S = \sum_{m=0}^{r-1} |e_m\rangle\langle e_m|$ in an orthonormal eigenbasis (real orthonormal if $C \in O(2^{s+c})$). Set $\phi_m(x) := \langle e_m | \phi(x)\rangle = u_m(x) + i v_m(x)$ ($u_m, v_m : X \to \mathbb{R}$ are $C^2$). Then $F(x) = \sum_{m=0}^{r-1} (u_m(x)^2 + v_m(x)^2)$.
Since $F(x_0) = 0$ and each term is nonnegative, $u_m(x_0) = v_m(x_0) = 0$ for all $m$. Differentiating $F \circ \gamma$ along any $C^2$ curve $\gamma(t)$ with $\gamma(0) = x_0, \gamma'(0) = w \in T_{x_0} X$:
$$(F \circ \gamma)'(0) = 2 \sum_{m=0}^{r-1} \big(u_m(x_0)\, du_m(x_0)[w] + v_m(x_0)\, dv_m(x_0)[w]\big) = 0,$$
$$(F \circ \gamma)''(0) = 2 \sum_{m=0}^{r-1} \big((du_m(x_0)[w])^2 + (dv_m(x_0)[w])^2\big) = 2 \|J(w)\|_{\mathbb{R}^{2r}}^2,$$
where $J : T_{x_0} X \to \mathbb{R}^{2r}$ is the real linear Jacobian $w \mapsto (du_m(x_0)[w], dv_m(x_0)[w])_{m=0}^{r-1}$. In local coordinates, $H_F(x_0) = 2 J^T J$, so
$$\operatorname{rank}_{\mathbb{R}} H_F(x_0) = \operatorname{rank}_{\mathbb{R}}(J^T J) = \operatorname{rank}_{\mathbb{R}}(J) \le 2r.$$
When $C(x) \in O(2^{s+c})$, $v_m \equiv 0$, so $J : T_{x_0} X \to \mathbb{R}^r$ and $\operatorname{rank}_{\mathbb{R}} H_F(x_0) \le r$. $\square$

**Corollary A3.1 (Tight Quantum Tree No-Compression & Sequential vs. Fan-In Separation).**
1. **$d$-ary Quantum OR Tree:** For $F_{\mathrm{OR}}(U_1, \dots, U_d) = 1 - \prod_{j=1}^d |\langle 0^b | U_j | 0^b\rangle|^2$ at $x_0 = (I_{2^b}, \dots, I_{2^b})$: expanding $U_j |0^b\rangle = (1 - \tfrac{1}{2}\|\delta_j\|^2 + i\alpha_j)|0^b\rangle + |\delta_j\rangle + O(\|\delta_j\|^3)$ with $\delta_j \in |0^b\rangle^\perp$ ($\dim_{\mathbb{R}} = 2(2^b - 1)$ on $SU(2^b)$, $2^b - 1$ on $SO(2^b)$) gives
   $$F_{\mathrm{OR}} = \sum_{j=1}^d \|\delta_j\|^2 + O(\|\delta\|^4), \qquad \operatorname{rank}_{\mathbb{R}} H_{F_{\mathrm{OR}}}(x_0) = 2d(2^b - 1) \text{ on } SU(2^b)^d \quad (d(2^b - 1) \text{ on } SO(2^b)^d).$$
   - **Height-$h$ binary tree ($d = 2^h, b = 1$):** $\operatorname{rank}_{\mathbb{R}} H_{F_{\mathrm{OR}}} = 2^{h+1}$, forcing **$s \ge h + 1$** clean qubits even for arbitrary $\Pi_S$ ($2(2^s - 1) \ge 2^{h+1} \implies 2^s \ge 2^h + 1 \implies s \ge h + 1$) and arbitrary catalyst $c$ and queries $q$. Matched exactly by the zero-catalyst circuit `clean_f_or_tree_circuit` using $s = h + 1$ clean qubits!
   - **2-child $b$-qubit merge ($d = 2, b \ge 2$):** $\operatorname{rank}_{\mathbb{R}} H_{F_{\mathrm{OR}}} = 4(2^b - 1)$, forcing **$s \ge b + 2$** for single-qubit readout ($r = 2^{s-1}$) and **$s \ge b + 1$** for full-register readout ($r = 2^s - 1$). Both bounds are matched to the **exact qubit** by `clean_f_or_two_bqubit_circuit` ($c = 0$)!
   - **Real vs. Complex split on abelian $SO(2)^2$ ($d = 2, b = 1$):** $\operatorname{rank}_{\mathbb{R}} H_{F_{\mathrm{OR}}} = 2$. Real $O(2^{1+c})$ (`Toffoli + H`) circuits obey $2^{s-1} \ge 2 \implies s \ge 2$ (confirming the algebraic square obstruction that $1 - \sin^4 t = \cos^2 t(1 + \sin^2 t)$ has simple complex zeros and cannot be $\phi_0(t)^2$). Complex $U(2^{1+c})$ satisfies $2^1 \ge 2$, witnessed algebraically by the unit state `miracle_so2_complex_state`: $|\phi_*(t_1, t_2)\rangle = (\cos t_2 - i\cos t_1 \sin t_2,\; \sin t_1 \sin t_2)^T$ with $|\phi_1|^2 = \sin^2 t_1 \sin^2 t_2$.
2. **Sequential 1-Wire Composition vs. Tree-Fan-In Fusion:** For $F_{\mathrm{overlap}}(U_1, U_2) = 1 - |\langle 0^b | U_1^\dagger U_2 | 0^b\rangle|^2$ at $(I, I)$,
   $$F_{\mathrm{overlap}} = \|\delta_1 - \delta_2\|^2 + O(\|\delta\|^4), \qquad \operatorname{rank}_{\mathbb{R}} H_{F_{\mathrm{overlap}}}(I, I) = 2(2^b - 1).$$
   For $b = 1$, $\operatorname{rank}_{\mathbb{R}} H_{F_{\mathrm{overlap}}} = 2 \le 2^1$ (realized cleanly by $U_1^\dagger U_2 |0\rangle$ at $s = 1, c = 0$), whereas independent tree fan-in $F_{\mathrm{OR}} = \|\delta_1\|^2 + \|\delta_2\|^2 + O(\delta^4)$ doubles the Hessian rank to $4 > 2^1$, rigidly obstructing $s = 1$ for every catalyst size $c$ and every query count $q$.
3. **Zariski-Density Transfer to Discrete Non-Clifford Gates:** Because $\langle H, T\rangle$ is dense in $SU(2)$ (modulo global phases) and $\langle \mathrm{Toffoli}, H\rangle$ is dense in $O(2^b)$ for $b \ge 3$, any finite-query circuit satisfying exact catalytic restoration and computing $F_{\mathrm{OR}}$ on discrete non-Clifford inputs automatically satisfies both identities continuously on $SU(2)^d$ (resp. $SO(2^b)^d$), inheriting Theorem A3 unconditionally.

**Caveat on Approximate ($\varepsilon > 0$) Computation:** Theorem A3 applies to *exact* ($\varepsilon = 0$) realization (and via $T^4$-torus weight-space extremality, no finite-degree polynomial on $SU(2)^2$ satisfies $|\phi_0|^2 = 1 - |b_1|^2|b_2|^2$ either). For $\varepsilon$-approximate computation, the continuous cone $\sqrt{\|\delta\|^2}$ can be smoothed to $\sqrt{\|\delta\|^2 + \varepsilon}$, which has 2nd derivative $\Omega(1/\sqrt{\varepsilon})$ at $0$ and thus forces trigonometric polynomial degree (query complexity) $q = \Omega(1/\sqrt{\varepsilon})$ even before unitarity constraints.

---

## Detailed Mathematical Proofs — Investigation B

Let $N = 2^{s+c} = SC$ ($S = 2^s, C = 2^c$), and decompose $\mathbb{R}^C = \mathbb{R}|u_C\rangle \oplus W_C$, where $|u_C\rangle = C^{-1/2}\sum_{\tau \in \{0,1\}^c} |\tau\rangle$ and $W_C = \{w \in \mathbb{R}^C : \sum_\tau w_\tau = 0\}$ ($\dim W_C = C - 1$). Under the symmetric group $S_N$, $\mathbb{R}^N = S^{(N)} \oplus S^{(N-1, 1)}$, and the entire $(2^s(2^c - 1))$-dimensional subspace $\mathbb{R}^S \otimes W_C$ lies inside the exponential-dimension standard Specht module $S^{(N-1, 1)}$.

Write the DQC1 initial state $\rho_0 = |0^s\rangle\langle 0^s| \otimes (I_C / C) = \frac{1}{C} A_0 + \frac{1}{C} A_W$, where $A_0 = |0^s\rangle\langle 0^s| \otimes |u_C\rangle\langle u_C|$ and $A_W = |0^s\rangle\langle 0^s| \otimes \Pi_{W_C}$, and let $O = Z_0 \otimes I_{N/2}$.

### 1. Theorem B1 (Diagonalization & Specht-Sector Identicality for All $P \in S_N$)

**Theorem B1.** *For **every** classical permutation $P \in S_N$ (without assuming catalytic restoration):*
1. $P^T O P = \operatorname{diag}_{y, \tau}\big(d(y, \tau)\big)$ *is strictly diagonal in the computational basis, where $d(y, \tau) := (-1)^{\mathrm{bit}_0(P(y, \tau))} \in \{+1, -1\}$.*
2. *The uniform-catalyst expectation, averaged Specht-sector expectation, and DQC1 trace are identically equal:*
   $$\operatorname{Tr}(O P A_0 P^T) = \frac{1}{C - 1}\operatorname{Tr}(O P A_W P^T) = \mathrm{dqc1\_trace}(P) = \frac{1}{C}\sum_{\tau \in \{0,1\}^c} d(0^s, \tau) \in \frac{1}{2^{c-1}}\mathbb{Z} \cap [-1, 1].$$

*Proof.* Since $P$ maps distinct computational basis states to distinct computational basis states and $O$ is diagonal with entries $(-1)^{\mathrm{bit}_0(\cdot)}$, $\langle x' | P^T O P | x\rangle = \delta_{x', x}\, d(x)$. Hence
$$\operatorname{Tr}(O P A_0 P^T) = \langle 0^s, u_C | P^T O P | 0^s, u_C\rangle = \frac{1}{C}\sum_{\tau} d(0^s, \tau) = \mathrm{dqc1\_trace}(P).$$
Since $\rho_0 = \frac{1}{C} A_0 + \frac{1}{C} A_W$, we obtain $\frac{1}{C}\operatorname{Tr}(O P A_W P^T) = \mathrm{dqc1\_trace}(P) - \frac{1}{C}\mathrm{dqc1\_trace}(P) = \frac{C-1}{C}\mathrm{dqc1\_trace}(P)$. Finally, if $k = \#\{\tau : \mathrm{bit}_0(P(0^s, \tau)) = 1\}$, then $\frac{1}{C}\sum_\tau d(0^s, \tau) = \frac{C - 2k}{C} = \frac{2^{c-1} - k}{2^{c-1}} \in \frac{1}{2^{c-1}}\mathbb{Z}$. $\square$

*Z3 Verification:* `z3_prove_nonrestoring_sector_identity(c)` returns `unsat` for $c = 2$ ($S_8$) and $c = 3$ ($S_{16}$).

---

### 2. Theorem B2 (Exact Specht Decoupling Under Catalytic Output Invariance)

**Theorem B2.** *For any $P \in S_N$, the Specht cross-coupling $\langle 0^s, u_C | P^T O P | 0^s, w\rangle = C^{-1/2}\sum_\tau d(0^s, \tau)\, w_\tau$ vanishes for all $w \in W_C$ if and only if $d(0^s, \tau)$ is constant in $\tau$ (catalytic output invariance). In particular, every restoring catalytic machine ($P(y, \tau) = (f(y), \tau)$) completely decouples $W_C$ from $|0^s, u_C\rangle$ at readout.*

*Proof.* By Theorem B1, $\langle 0^s, u_C | P^T O P | 0^s, w\rangle = C^{-1/2} \langle d(0^s, \cdot), w\rangle$. A vector $d(0^s, \cdot) \in \mathbb{R}^C$ is orthogonal to $W_C = |u_C\rangle^\perp$ iff $d(0^s, \cdot) \in \mathbb{R}|u_C\rangle$, i.e., $d(0^s, \tau)$ is independent of $\tau$. $\square$

*Z3 & Cook–Mertz Verification:* `z3_prove_specht_decoupling(c)` returns `unsat` for $c = 2$ ($S_8$) and $c = 3$ ($S_{16}$). On Cook–Mertz ($s = 1, c = 2$), `cook_mertz_specht_leakage_trajectory` confirms substantial mid-circuit Specht traversal ($\|\Pi_{W_C} P_k |0, u_C\rangle\| \in \{0.612, 0.707\}$) collapsing to exact `0.0` at step 8.

---

### 3. Theorem B3 (BCKLS Collapse, `DQC1_Toffoli = PromiseBPP`, and Blueprint 4 Consequence)

**Theorem B3.**
1. **($\mathsf{PromiseCL} \subseteq \mathsf{PromiseZPP} \subseteq \mathsf{PromiseBPP}$, BCKLS Disjoint Trajectories):** *Let $M$ be any deterministic catalytic machine with $s = O(\log n)$ clean bits and $c = \mathrm{poly}(n)$ catalytic bits that halts on every $(0^s, \tau)$ in configuration $(f(x), \tau)$. Because transitions are deterministic and the $2^c$ halting endpoints $(f(x), \tau)$ are pairwise distinct, the $2^c$ computation paths from $(0^s, \tau)$ are pairwise vertex-disjoint inside the $2^{s+c}$-state configuration graph. Therefore*
   $$\sum_{\tau \in \{0,1\}^c} \mathrm{Time}(x, \tau) \le 2^{s+c} \implies \mathbb{E}_{\tau \sim \mathrm{Unif}(\{0,1\}^c)}[\mathrm{Time}(x, \tau)] \le 2^s = \mathrm{poly}(n).$$
   *Simulating $M$ on a single random $\tau \in \{0,1\}^c$ decides $x$ with zero error in expected polynomial time.*
2. **($\mathsf{DQC1}_{\mathrm{Toffoli}} = \mathsf{PromiseBPP}$):** *Even relaxing catalytic restoration completely, any polynomial-size reversible `Toffoli` circuit $P_x \in S_{2^{s+c}}$ has $\ell_1$ row norm $1$, $\mathrm{sde}(P_x) = 0$, and Feynman path-sum $\ell_1$ norm $1$ (zero branching, zero sign problem). Sampling $m = O(\varepsilon^{-2} \log \delta^{-1})$ independent random $\tau_i \sim \mathrm{Unif}(\{0,1\}^c)$ and evaluating $X_i = (-1)^{\mathrm{bit}_0(P_x(0^s, \tau_i))} \in \{-1, +1\}$ ($\mathrm{Var}(X_i) \le 1$) estimates $\mathrm{dqc1\_trace}(P_x)$ within $\pm \varepsilon$ by Hoeffding's inequality in $\mathsf{PromiseBPP}$.*
3. **Blueprint 4 Collapse Consequence:** *Compiling universal `Toffoli + H` circuits into $\mathsf{PromiseCL}$ (or even into non-restoring $\mathsf{DQC1}_{\mathrm{Toffoli}}$) would imply:*
   $$\mathsf{PromiseBQP} \subseteq \mathsf{PromiseCL} \implies \mathsf{PromiseBQP} = \mathsf{PromiseZPP} = \mathsf{PromiseBPP},$$
   $$\mathsf{DQC1} \subseteq \mathsf{DQC1}_{\mathrm{Toffoli}} \implies \mathsf{DQC1} = \mathsf{PromiseBPP}.$$
   *(Note: $\mathsf{BQL} \subseteq \mathsf{CL}$ remains open and does not collapse $\mathsf{BQP}$ because $\mathsf{BQL} \subseteq \mathsf{DET} \subseteq \mathsf{NC}^2 \subseteq \mathsf{P}$, whereas Blueprint 4 targets $\mathsf{PromiseBQP}$ / polynomial-size `Toffoli + H` circuits.)*

---

### 4. Exact `DyadicMat` Witnesses Separating `Toffoli + H` from Classical Permutations

| Witness ($s = 1, c = 2$, $\dim = 8$) | Exact $\mathrm{dqc1\_trace}$ | $A_0$ | $A_W/(C-1)$ | $\|M_{\mathrm{offdiag}}\|_F$ | $\mathrm{sde}$ | $\ell_1$ Row Norm |
|---|---|---|---|---|---|---|
| $T_{120}$ (`Toffoli`, non-restoring) | $+1/2$ ($k=1$) | $+0.500$ | $+0.500$ | $0.000$ | $0$ | $1.000$ |
| $H_1 T_{120} H_1$ (`Toffoli + 2H`) | $+1/2$ ($k=1$) | $+1.000$ | $+0.333$ | $2.000$ | $2$ | $2.000$ |
| $\mathrm{Grover}^1$ (`Toffoli + H`) | $+1/2$ ($k=1$) | — | — | $>0$ | $4$ | $2.500$ |
| $\mathrm{Grover}^2$ (`Toffoli + H`) | $+5/2^3 = 0.625$ (**escapes $S_8$!**) | — | — | $>0$ | $6$ | $2.750$ |
| $\mathrm{Grover}^3$ (`Toffoli + H`) | $+25/2^5 = 0.78125$ | — | — | $>0$ | $8$ | $2.750$ |
| $\mathrm{Grover}^4$ (`Toffoli + H`) | $+65/2^7 = 0.5078125$ | — | — | $>0$ | $10$ | $2.500$ |
| $H^{\otimes h}$ ($h = 1,2,3,4$) | $0$ | $0$ | $0$ | $>0$ | $h$ | $2^{h/2}$ |

Notice also a structural parity invariant: every `Toffoli + H` unitary with $h$ Hadamard gates is homogeneous over $\mathbb{Z}[1/\sqrt{2}]$ (all entries in $\mathbb{Z}[1/2]$ for even $h$, or in $\frac{1}{\sqrt{2}}\mathbb{Z}[1/2]$ for odd $h$), so every entry squared and every $\mathrm{dqc1\_trace}(U)$ is always a dyadic rational ($b = 0$ in $(a + b\sqrt{2})/2^k$), while its denominator exponent $k$ grows linearly with depth ($k = 2m - 1$ for $\mathrm{Grover}^m$), breaking out of the fixed-$c$ classical permutation lattice $\frac{1}{2^{c-1}}\mathbb{Z}$!

---

## Lean 4 / Mathlib Formalization Targets

1. **Lemma A0 (`catalytic_restoration_iff_scalar_blocks`):** Pure finite-dimensional linear algebra (`Matrix.mulVec` over `ℂ`, `Fin (2^s) × Fin (2^c)`). Zero external analysis needed.
2. **Theorem A1 (`q_distinct_catalytic_decoupling`):** Follows from the 5-line Unitary-Scalar Lemma (`A_iᴴ * A_j = g i j • 1 → ∃ U ∈ unitaryGroup, ∀ i, A i = α i • U`) + linear independence of coordinate functionals on `SU(2)`.
3. **Theorem A3 (`hessian_rank_sum_of_squares_le`):** Over any finite-dimensional real inner-product space `E`, if `F x = ∑ m : Fin r, ‖φ m x‖^2` with `φ m : E → ℂ` twice differentiable and `F x₀ = 0`, then `fderiv ℝ (fderiv ℝ F) x₀ = 2 * Jᵀ J` has `LinearMap.rank ≤ 2 * r` (and `≤ r` for `φ m : E → ℝ`). Direct 25-line proof via Mathlib `HasFDerivAt` / `Matrix.rank_transpose_mul_self`.
4. **Theorems B1 & B2 (`perm_heisenberg_diag`, `perm_specht_decoupling_iff`):** Pure `Equiv.Perm (Fin (2^s) × Fin (2^c))` + `Finset.sum` algebra (`≈ 30` lines in Lean 4!).
5. **Theorem B3 (`bckls_expected_halting_time_le`):** Cardinality double-counting of pairwise disjoint finite subsets of `Fin (2^s) × Fin (2^c)` via `Finset.sum_card_biUnion`.
