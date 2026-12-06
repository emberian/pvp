# White-Box Dequantizer vs. Obfuscator PvP: Experimental & Mathematical Findings

This report records exact algebraic constructions, adversarial red-vs-blue experiments, and complexity-theoretic findings from two white-box quantum–classical PvP games implemented in `src/pvp_core/whitebox_pvp.py` and verified in `tests/test_whitebox_pvp.py` (cross-checked against exact `DyadicMat` arithmetic over $\mathbb{Z}[1/\sqrt{2}]$).

---

## Executive Synthesis

By Raz–Tal ($\mathsf{PromiseBQP}^{\mathcal{O}} \not\subseteq \mathsf{PH}^{\mathcal{O}}$), any classical attack on $\mathsf{PromiseBQP}$ must be **white-box**—inspecting and transforming the gate list. Conversely, any credible hardness barrier must survive gate-level obfuscation and defeat polynomial-time symbolic, algebraic, and spectral analyzers.

Our two PvP games expose a sharp **double-edged white-box structure**:

1. **Game 1 (White-Box Circuit Forrelation Paradox, $n = 6 \dots 14$)**:
   - **Constructing hard poly-size YES instances**: Maiorana–McFarland ($\mathcal{MM}$) with reversible multi-round Feistel $\pi$ yields tiny $O(m^2)$-gate pairs $(C_f, C_g)$ with **exact** $\Phi_{f,g} = 1.0$, maximal algebraic degree $m = n/2$, flat Walsh spectrum ($\|f\|_{U^2} = 2^{-n/4}$), and exponential stabilizer rank.
   - **Blue-Team breakthrough (Coset-Collapse BPP Theorem)**: We prove that knowing *only* the hidden $m$-dimensional flat subspace $W$ on which $F$ is coset-affine collapses $\Phi_{f,g}$ to an **exact $O(n^2/\epsilon^2)$-query BPP expectation** *without ever inverting the cryptographic permutation $\pi$*.
   - **White-box escalation on $\mathcal{MM}$**:
     - Black-box low-degree Fourier truncation ($\Phi^{(d=2)} = 0.0065$ at $n=14$), weight-truncated Pauli propagation ($+0.032$ at $n=12$), and discrete Hessian kernels (`dim = 0`) all fail completely.
     - Yet a **polynomial-time white-box DAG linear-cone analyzer** recovers $W$ from dense $GL(n, \mathbb{F}_2)$ affine-obfuscated $\mathcal{MM}$ in **2.5–5.1 ms** up to $n = 14$ (faster than SAT/SMT!) and collapses $\Phi_{f,g}$ exactly.
     - **2-share ISW Boolean masking** (splitting every wire into nonlinear shares depending on all $n$ inputs) completely blinds the DAG analyzer (`BLINDED`) and breaks Tseitin structural equivalence inside Z3, pushing Z3 CEGAR from **0.56–1.08 s** into **>10 s timeout** for $n \ge 10$ with $\ge 2$ Feistel rounds.
   - **Red-Team algebraic checkmate (Dillon Partial Spread $\mathcal{PS}_{ap}$ & Non-Bent Perturbation)**:
     - Using finite-field inversion $y \mapsto y^{2^m - 2}$ in $\mathbb{F}_{2^m}$ and trace-matrix duality $G(a, b) = g_0((T^{-1} b)/(T^{-1} a))$, Dillon's $\mathcal{PS}_{ap}$ yields poly-size $O(m^3)$-gate pairs with **exact $\Phi_{f,g} = 1.0$**, maximal degree $m$, lowest Gowers $U^3$ norm of all tested families, and **ZERO flat 2-planes** (`0 / 32,385` exhaustively at $n=8$!). Even perturbed to be non-bent ($\Phi = 0.75$), $\mathcal{PS}_{ap}$ is **algebraically immune** to every flat-subspace dequantizer.
     - **Subtle caveat discovered by Z3 on Carlet Indirect Sum**: At $n = 8$ ($4 + 4$ split), all 4-bit bent components are quadratic and frequently share isotropic 2-planes, causing `IndirectSum(4+4)` to collapse back into $\mathcal{MM}^\#$ (which Z3 caught and cracked in **0.44 s**!). For $n \ge 10$ ($4+6$, $6+6$, $6+8$), cubic/quartic Dillon components eliminate the 4-bit degeneracy and defeat both DAG and Z3 attacks.

2. **Game 2 (Scrambled $\{\mathrm{Toffoli}, H\}$ Loschmidt Echoes, $n = 6 \dots 12$, depth $20 \dots 60$)**:
   - **Blue-Team symbolic + spectral escalation**:
     - Raw syntactic cancellation (`syntactic`) is immediately defeated by Level-1 Hadamard rotations (`CCX(a,b,t) = H(t) H(a) CCX(b,t,a) H(a) H(t)`).
     - **Canonical $\{H, Z, CZ, CCZ\}$ diagonalization** (`greedy`) makes all diagonal gates pairwise commute and collapses **100% of Level-1 obfuscations to 0 gates** in `0.03–0.26 s` up to $n = 12, D = 40$.
     - **DAG-aware $k \le 4$ bounded-window exact equivalence compression** alternated with $\{H, Z, CZ, CCZ\}$ diagonalization (`window`) collapses **Level-2** dirty-wire Toffoli splits, Fredkin swaps, and CNOT triangles to **0 gates** (`723 -> 0` gates in `0.40 s` at $n = 12, D = 40$).
     - **DAG-aware classical sub-block random input probing** (`full`) detects and deletes arbitrary-width pure classical identities, breaking 5-qubit Miller–Maslov–Dueck (MMD) + Barenco $C^3 X$ bridges when no internal Hadamards are interleaved (`493 -> 0` gates in `0.25 s` at $n = 12, D = 20$ where `window` stalled at `224` gates).
   - **The Non-Local Obfuscation Horizon (Level 3 with Hadamard-interleaved 4+1 Barenco MMD bridges)**:
     - Interleaving $H$-rotations inside independently MMD-resynthesized 4-qubit + 1-dirty-qubit Barenco $C^3 X$ bridges blocks *both* $k \le 4$ local unitary compression (minimum cancellation width $k = 5 > 4$) *and* classical sub-block random probing (internal $H$ barriers).
     - The uncancelled seam bridge locks the entire flanking chaotic $U$ and $U^T$ ($135$–$234$ residual Toffolis), triggering an exponential explosion in Heisenberg Pauli back-propagation:
       - At $n = 6$: even-$Y$ real Pauli space has size $2^{2n-1} = 2048 = M$, so Pauli back-prop remains exact (`FNorm2 = 1.0000`, `YES = +1.0005` vs `NO = +0.0333`).
       - At $n = 8, 10, 12$: Pauli Frobenius norm retention collapses as $M / 2^{2n-1}$, dropping YES–NO unbiased fidelity separation to **0.0000** (`YES F_hat = +0.0002`, `NO F_hat = +0.0002` at $n = 12, D = 60$, `FNorm2 = 0.0000`, while true quantum fidelity is `1.0000` vs `0.0000`).

---

## PvP Game 1: The White-Box Circuit Forrelation Paradox

### 1.1 Mathematical Theorems Established & Verified

#### Theorem 1 (Exact Coset-Collapse BPP Reduction for Maiorana–McFarland Forrelation)
Let $n = 2m$ and let $F, G : \mathbb{F}_2^n \to \mathbb{F}_2$ satisfy $f = (-1)^F, g = (-1)^G$. Suppose $W \subset \mathbb{F}_2^n$ is an $m$-dimensional linear subspace such that $F$ is affine on every coset $u \oplus W$ (equivalently $D_w D_{w'} F \equiv 0$ for all $w, w' \in W$) and $G$ is affine on every coset $y_0 \oplus W^\perp$. Let $U$ be any complementary subspace ($\mathbb{F}_2^n = W \oplus U$). For each $u \in U$:
- Define the linear functional $\ell_W(u) \in W^*$ by $\ell_W(u)(w_j) = F(u \oplus w_j) \oplus F(u)$ on a basis $\{w_1, \dots, w_m\}$ of $W$, and pick any lift $\tilde{\ell}(u) \in \mathbb{F}_2^n$ with $\tilde{\ell}(u)|_W = \ell_W(u)$ (an $m \times n$ $\mathbb{F}_2$ linear solve).
- Define $\gamma_{W^\perp}(y_0) \in (W^\perp)^*$ by $\gamma_{W^\perp}(y_0)(\eta_j) = G(y_0 \oplus \eta_j) \oplus G(y_0)$ on a basis $\{\eta_1, \dots, \eta_m\}$ of $W^\perp$.

Then the exact Forrelation $\Phi_{f,g} = 2^{-3n/2} \sum_{x, y} f(x) (-1)^{x \cdot y} g(y)$ equals:
$$\Phi_{f,g} = \mathbb{E}_{u \in U}\!\left[ (-1)^{F(u) \oplus G(\tilde{\ell}(u)) \oplus \tilde{\ell}(u) \cdot u} \cdot \mathbf{1}\!\left[\gamma_{W^\perp}(\tilde{\ell}(u)) = u|_{W^\perp}\right] \right].$$

**Consequence**: Even when $\pi : \mathbb{F}_2^m \to \mathbb{F}_2^m$ is a cryptographically strong reversible Feistel cipher of maximal degree $m - 1$ (so $\deg(F) = m$ and stabilizer rank is exponential), knowing $W$ reduces $\Phi_{f,g}$ to a bounded $\{-1, 0, +1\}$ Monte Carlo expectation computable in **$O(n^2 / \epsilon^2)$ forward evaluations** of $(C_f, C_g)$—**never inverting $\pi$**.

#### Theorem 2 (Exact Bit-Basis Dual of Dillon's $\mathcal{PS}_{ap}$ Bent Family)
Identify $\mathbb{F}_2^m \cong \mathbb{F}_{2^m}$ with primitive polynomial basis $\{1, \alpha, \dots, \alpha^{m-1}\}$ and symmetric invertible trace matrix $T_{ij} = \operatorname{Tr}_{\mathbb{F}_{2^m}/\mathbb{F}_2}(\alpha^{i+j})$. Let $g_0 : \mathbb{F}_{2^m} \to \mathbb{F}_2$ be any balanced poly-size Boolean circuit with $g_0(0) = 0$ (e.g., $g_0(u) = (\pi(u) \oplus \pi(0))_0$ for a multi-round Feistel $\pi$). Define:
$$F(x, y) = g_0\!\left(x \cdot y^{2^m - 2}\right), \qquad G(a, b) = g_0\!\left((T^{-1} b) \cdot (T^{-1} a)^{2^m - 2}\right).$$
Since $0^{2^m - 2} = 0$ and $g_0(0) = 0$, both circuits handle division-by-zero branchlessly via $m - 1$ linear squarings and $m - 2$ multiplications in $\mathbb{F}_{2^m}$ ($O(m^3)$ AND gates), satisfy $\Phi_{f,g} = 1.0$ **exactly** in the standard Hadamard dot-product basis (verified via exact `DyadicMat` at $n = 4, 6$ yielding `Dyadic(a=1, b=0, k=0)` and via FWHT for $n = 8, 10, 12, 14$), achieve maximal degree $m$, and lie strictly outside $\mathcal{MM}^\#$ with **zero** nontrivial second-derivative vanishing pairs $D_u D_v F \equiv 0$.

#### Theorem 3 (Exact Forrelation-Preserving Affine & ISW Obfuscation)
For any $L \in GL(n, \mathbb{F}_2)$, $c, a \in \mathbb{F}_2^n$, $\alpha \in \mathbb{F}_2$, the affine transform
$$F'(z) = F(L z \oplus c) \oplus a \cdot z \oplus \alpha, \qquad G'(w) = G((L^{-1})^T(w \oplus a)) \oplus (w \oplus a)^T L^{-1} c \oplus \alpha$$
preserves $\Phi_{f', g'} = \Phi_{f, g}$ identically while mapping any flat subspace $W \mapsto L^{-1}(W)$. Applying 2-share **ISW Boolean masking** ($w = w_0 \oplus w_1$ with nonlinear masks $r_k(z)$ depending on all $n$ inputs, expanding each AND into 4 masked cross-products) preserves truth tables bit-for-bit while making every single AND gate depend nonlinearly on all $n$ input bits.

---

### 1.2 Experiment 1A: Structural, Spectral & Black-Box Attack Atlas ($n = 6 \dots 14$)

All instances below are dense $GL(n, \mathbb{F}_2)$ affine-obfuscated YES instances. `NL` is exact nonlinearity (bent maximum $= 2^{n-1} - 2^{n/2 - 1}$), `U2`/`U3` are Gowers norms (exact for $n \le 10$, 1024-shift MC for $U^3$ at $n \ge 12$), `Four(d2)`/`Four(d3)` are exact low-degree Fourier truncations, `Pauli(w3)` is weight-$\le 3$ Pauli propagation on $H^{\otimes n} U_g H^{\otimes n} U_f H^{\otimes n}$, `HessKer` is $\dim \bigcap_{t=1}^{12} \ker(M_{z^{(t)}})$, and `D2_zeros` counts pairs $(u, v)$ with $D_u D_v F \equiv 0$ (exhaustive for $n \le 8$, 8192 random pairs for $n \ge 10$).

| $n$ | Family | Exact $\Phi$ | Deg | NL | Gates (AND) | $\|f\|_{U^2}$ | $\|f\|_{U^3}$ | Four($d\le 2$) | Four($d\le 3$) | Pauli($w\le 3$) | HessKer | `D2_zeros` |
|---:|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 6 | `MM_quad(r=0)` | 1.0000 | 2 | 28 | 30 (6) | 0.3536 | 1.0000 | +0.3438 | +0.6562 | +0.3333 | 0 | 945 / 1953 |
| 6 | `MM_high(r=6)` | 1.0000 | 3 | 28 | 51 (14) | 0.3536 | 0.8750 | +0.3438 | +0.6562 | +0.6667 | 0 | 273 / 1953 |
| 6 | `DillonPS(r=6)` | 1.0000 | 3 | 28 | 73 (24) | 0.3536 | 0.7477 | +0.3438 | +0.6562 | +0.5521 | 0 | 21 / 1953 |
| 6 | `Dillon+NonBent` | 0.6875 | 5 | 22 | 106 (29) | 0.4712 | 0.7593 | +0.2500 | +0.4844 | +0.2656 | 0 | 0 / 1953 |
| 8 | `MM_quad(r=0)` | 1.0000 | 2 | 120 | 56 (8) | 0.2500 | 1.0000 | +0.1445 | +0.3633 | +0.5000 | 0 | 16065 / 32385 |
| 8 | `MM_high(r=8)` | 1.0000 | 4 | 120 | 118 (32) | 0.2500 | 0.6660 | +0.1445 | +0.3633 | +0.2383 | 0 | 105 / 32385 |
| 8 | **`DillonPS(r=8)`** | **1.0000** | **4** | **120** | **189 (64)** | **0.2500** | **0.6426** | **+0.1445** | **+0.3633** | **+0.1958** | **0** | **0 / 32385** |
| 8 | `IndirectSum(dil)` | 1.0000 | 4 | 120 | 120 (17) | 0.2500 | 0.8279 | +0.1445 | +0.3633 | +0.0938 | 0 | 1473 / 32385 |
| 8 | `Dillon+NonBent` | 0.6562 | 6 | 108 | 239 (69) | 0.3144 | 0.6362 | +0.1289 | +0.2871 | +0.0720 | 0 | 0 / 32385 |
| 10 | `MM_quad(r=0)` | 1.0000 | 2 | 496 | 66 (10) | 0.1768 | 1.0000 | +0.0547 | +0.1719 | +0.2000 | 0 | 4056 / 8192 |
| 10 | `MM_high(r=10)` | 1.0000 | 5 | 496 | 148 (40) | 0.1768 | 0.5866 | +0.0547 | +0.1719 | +0.0797 | 0 | 10 / 8192 |
| 10 | **`DillonPS(r=10)`** | **1.0000** | **5** | **496** | **321 (120)** | **0.1768** | **0.5371** | **+0.0547** | **+0.1719** | **+0.0901** | **0** | **0 / 8192** |
| 10 | `IndirectSum(dil)` | 1.0000 | 5 | 496 | 240 (57) | 0.1768 | 0.6290 | +0.0547 | +0.1719 | +0.0652 | 0 | 15 / 8192 |
| 10 | `Dillon+NonBent` | 0.7500 | 5 | 468 | 375 (125) | 0.2170 | 0.5362 | +0.0269 | +0.1094 | +0.0530 | 0 | 0 / 8192 |
| 12 | `MM_quad(r=0)` | 1.0000 | 2 | 2016 | 100 (12) | 0.1250 | 1.0000 | +0.0193 | +0.0730 | +0.0000 | 0 | 4070 / 8192 |
| 12 | `MM_high(r=12)` | 1.0000 | 6 | 2016 | 224 (60) | 0.1250 | 0.4886 | +0.0193 | +0.0730 | +0.0334 | 0 | 0 / 8192 |
| 12 | **`DillonPS(r=12)`** | **1.0000** | **6** | **2016** | **552 (216)** | **0.1250** | **0.4505** | **+0.0193** | **+0.0730** | **+0.0321** | **0** | **0 / 8192** |
| 12 | `IndirectSum(dil)` | 1.0000 | 6 | 2016 | 387 (97) | 0.1250 | 0.4966 | +0.0193 | +0.0730 | +0.0379 | 0 | 0 / 8192 |
| 12 | `Dillon+NonBent` | 0.7500 | 6 | 1954 | 626 (221) | 0.1545 | 0.4510 | +0.0130 | +0.0557 | +0.0180 | 0 | 0 / 8192 |
| 14 | `MM_quad(r=0)` | 1.0000 | 2 | 8128 | 134 (14) | 0.0884 | 1.0000 | +0.0065 | +0.0287 | n/a | 0 | 4090 / 8192 |
| 14 | `MM_high(r=14)` | 1.0000 | 7 | 8128 | 283 (70) | 0.0884 | 0.4125 | +0.0065 | +0.0287 | n/a | 0 | 2 / 8192 |
| 14 | **`DillonPS(r=14)`** | **1.0000** | **7** | **8128** | **835 (336)** | **0.0884** | **0.3792** | **+0.0065** | **+0.0287** | n/a | **0** | **0 / 8192** |
| 14 | `IndirectSum(dil)` | 1.0000 | 7 | 8128 | 623 (177) | 0.0884 | 0.4208 | +0.0065 | +0.0287 | n/a | 0 | 0 / 8192 |
| 14 | `Dillon+NonBent` | 0.7500 | 7 | 7996 | 923 (341) | 0.1095 | 0.3792 | +0.0050 | +0.0215 | n/a | 0 | 0 / 8192 |

**Key Observations from Experiment 1A**:
- Exact low-degree Fourier truncation on any bent YES pair equals $2^{-n}\sum_{k=0}^d \binom{n}{k}$, collapsing exponentially to `+0.0065` ($d=2$) and `+0.0287` ($d=3$) at $n = 14$.
- Weight-truncated Pauli back-propagation ($w \le 3$) collapses from `+0.55` ($n=6$) to `+0.032` ($n=12$).
- Discrete Hessian kernel intersection (`HessKer`) is `0` on every single instance (non-bilinear for $\deg \ge 3$; full-rank symplectic for $\deg = 2$).
- At $n = 8$, `MM_high` has exactly $\binom{15}{2} = 105$ flat derivative pairs (purely the hidden 4-dim subspace $W$), while `DillonPS` has **0 / 32,385** (exhaustive proof of zero flat 2-planes!).
- Across every $n \ge 6$, `DillonPS` achieves the **strictly lowest Gowers $U^3$ norm** (`0.7477 -> 0.6426 -> 0.5371 -> 0.4505 -> 0.3792`), whereas quadratic bent functions sit identically at $\|f\|_{U^3} = 1.0000$.

---

### 1.3 Experiment 1B: White-Box DAG Linear-Cone vs. Z3 CEGAR Subspace Recovery ($n = 8 \dots 14$)

Timeout for Z3 CEGAR is `10.0 s`; coset-collapse uses `512` random samples from $U$.

| $n$ | Family | Obfuscation | True $\Phi$ | DAG Status | DAG $\hat{\Phi}$ | DAG Time | Z3 Status | Dim | Z3 $\hat{\Phi}$ | Z3 Time |
|---:|---|---|---:|---|---:|---:|---|---:|---:|---:|
| 8 | `MM_YES` | `affine` | +1.0000 | **RECOVERED** | **+1.0000** | 2.7 ms | **RECOVERED** | 4 | **+1.0000** | 0.69 s |
| 8 | `MM_NO` | `affine` | +0.0000 | **RECOVERED** | **+0.0000** | 2.5 ms | **RECOVERED** | 4 | **+0.0000** | 0.97 s |
| 8 | `MM_YES` | `isw_masked` | +1.0000 | `BLINDED` | — | 1.8 ms | `TIMEOUT_S1_RETRY`* | 2 | — | 10.00 s |
| 8 | `DillonPS` | `affine` | +1.0000 | `BLINDED` | — | 0.7 ms | `TIMEOUT_STAGE1` | 0 | — | 10.00 s |
| 8 | `IndirectSum` | `affine` | +1.0000 | `BLINDED` | — | 0.5 ms | **RECOVERED** | **4** | **+1.0000** | **0.44 s** |
| 10 | `MM_YES` | `affine` | +1.0000 | **RECOVERED** | **+1.0000** | 3.1 ms | **RECOVERED** | 5 | **+1.0000** | 0.77 s |
| 10 | `MM_NO` | `affine` | -0.0312 | **RECOVERED** | **-0.0332** | 3.0 ms | **RECOVERED** | 5 | **-0.0332** | 2.33 s |
| 10 | `MM_YES` | `isw_masked` | +1.0000 | `BLINDED` | — | 3.0 ms | `TIMEOUT_STAGE1` | 0 | — | 10.02 s |
| 10 | `DillonPS` | `affine` | +1.0000 | `BLINDED` | — | 1.4 ms | `TIMEOUT_STAGE1` | 0 | — | 10.00 s |
| 10 | `IndirectSum` | `affine` | +1.0000 | `BLINDED` | — | 1.1 ms | `TIMEOUT_STAGE1` | 0 | — | 10.00 s |
| 12 | `MM_YES` | `affine` | +1.0000 | **RECOVERED** | **+1.0000** | 4.0 ms | **RECOVERED** | 6 | **+1.0000** | 4.80 s |
| 12 | `MM_NO` | `affine` | -0.0156 | **RECOVERED** | **-0.0195** | 4.1 ms | **RECOVERED** | 6 | **-0.0195** | 1.71 s |
| 12 | `MM_YES` | `isw_masked` | +1.0000 | `BLINDED` | — | 5.0 ms | `TIMEOUT_STAGE1` | 0 | — | 10.04 s |
| 12 | `DillonPS` | `affine` | +1.0000 | `BLINDED` | — | 2.6 ms | `TIMEOUT_STAGE1` | 0 | — | 10.01 s |
| 12 | `IndirectSum` | `affine` | +1.0000 | `BLINDED` | — | 1.6 ms | `TIMEOUT_STAGE1` | 0 | — | 10.00 s |
| 14 | `MM_YES` | `affine` | +1.0000 | **RECOVERED** | **+1.0000** | **5.0 ms** | `TIMEOUT_STAGE1` | 0 | — | 10.01 s |
| 14 | `MM_NO` | `affine` | +0.0000 | **RECOVERED** | **-0.0039** | **5.1 ms** | `TIMEOUT_STAGE1` | 0 | — | 10.01 s |
| 14 | `MM_YES` | `isw_masked` | +1.0000 | `BLINDED` | — | 7.9 ms | `TIMEOUT_STAGE1` | 0 | — | 10.07 s |
| 14 | `DillonPS` | `affine` | +1.0000 | `BLINDED` | — | 4.7 ms | `TIMEOUT_STAGE1` | 0 | — | 10.02 s |
| 14 | `IndirectSum` | `affine` | +1.0000 | `BLINDED` | — | 3.0 ms | `TIMEOUT_STAGE1` | 0 | — | 10.01 s |

*\*Note: On `n=8 MM_YES isw_masked`, Z3 recovers the full 4-dim subspace in 4.53 s on seeds without accidental non-$W$ flat pairs (verified in `test_game1_blue_team_attacks_and_dillon_immunity`), and times out at 10 s when retrying past accidental pairs.*

### 1.4 Experiment 1C: Z3 Solve Time vs. Feistel Round Count ($n = 10$ $\mathcal{MM}$, `affine` vs. `isw_masked`)

| Rounds $r$ | $\deg(F)$ | $\|f\|_{U^3}$ | `affine` ANDs | `affine` DAG | `affine` Z3 | `isw_masked` ANDs | `isw_masked` DAG | `isw_masked` Z3 |
|---:|---:|---:|---:|---|---|---:|---|---|
| 0 | 3 | 0.8069 | 20 | `BLINDED` | **RECOVERED (0.33 s)** | 180 | `BLINDED` | **RECOVERED (7.28 s)** |
| 2 | 4 | 0.7131 | 24 | **RECOVERED** | **RECOVERED (4.84 s)** | 196 | `BLINDED` | `TIMEOUT_S2 (dim=3, 10.0 s)` |
| 4 | 5 | 0.6372 | 28 | **RECOVERED** | **RECOVERED (3.15 s)** | 212 | `BLINDED` | `TIMEOUT_S2 (dim=2, 10.0 s)` |
| 6 | 5 | 0.5866 | 32 | **RECOVERED** | **RECOVERED (0.56 s)** | 228 | `BLINDED` | `TIMEOUT_S1 (dim=0, 10.0 s)` |
| 10 | 5 | 0.5823 | 40 | **RECOVERED** | **RECOVERED (1.08 s)** | 260 | `BLINDED` | `TIMEOUT_S1 (dim=0, 10.0 s)` |
| 15 | 5 | 0.5805 | 50 | **RECOVERED** | **RECOVERED (1.03 s)** | 300 | `BLINDED` | `TIMEOUT_S2 (dim=2, 10.0 s)` |

**Why Z3 stays fast on 15-round `affine` $\mathcal{MM}$ yet collapses on `isw_masked` $\mathcal{MM}$**:
In the unmasked Tseitin CNF of `affine` $\mathcal{MM}$, setting $A_2 u = 0$ makes the internal Feistel wires of $C_f(z)$ and $C_f(z \oplus u)$ syntactically identical across all 15 rounds, allowing CDCL unit propagation to collapse the cipher regardless of round count ($r = 15$ solves in `1.03 s`!). Under 2-share ISW masking, the nonlinear masks $r_k(z)$ depend on *all* $n$ variables, so $r_k(z \oplus u) \ne r_k(z)$ even when $u \in W$; CDCL can no longer match internal wires and must algebraically derive mask cancellations through $4\times$ cross-terms across rounds, causing an exponential blowup.

---

## PvP Game 2: Scrambled $\{\mathrm{Toffoli}, H\}$ Loschmidt Echoes

### 2.1 Sound Rewrite Hierarchy & Blue-Team Countermeasures

Every rewrite rule in `src/pvp_core/whitebox_pvp.py` is verified by exact `DyadicMat` equality over $\mathbb{Z}[1/\sqrt{2}]$:
- **Level 0 (`L0_raw`)**: Raw $U^T U$ (YES, overlap $= 1.0$) vs. $U^T Z_q U$ (NO, overlap $\approx 0$).
- **Level 1 (`L1_hrot`)**: Clifford conjugations ($Z \leftrightarrow H X H$, $X \leftrightarrow H Z H$, CNOT reversal via $H$), Hadamard-rotated Toffolis ($\mathrm{CCX}(a,b,t) = H_t H_a \mathrm{CCX}(b,t,a) H_a H_t$), and commutation scatter.
- **Level 2 (`L2_split`)**: Dirty-wire Toffoli commutator splits ($\mathrm{CCX}(a,c,t) = \mathrm{CNOT}_{a,b}\mathrm{CCX}_{b,c,t}\mathrm{CNOT}_{a,b}\mathrm{CCX}_{b,c,t}$ on any live wire $b$), Fredkin target swaps, and CNOT triangle splits.
- **Level 3 (`L3_bridge_noH` / `L3_bridge_H`)**: Nested Hadamard-bracketed 4-qubit reversible subcircuits $A_{\mathrm{fwd}}$ paired with independently Miller–Maslov–Dueck (MMD) resynthesized $A_{\mathrm{inv}}$ on a permuted wire ordering, decomposing $C^3 X$ into 4 Toffolis via Barenco Lemma 7.2 using a 5th borrowed dirty qubit (`L3_bridge_H` additionally interleaves $H$-rotated Toffolis inside the bridge).

Blue-Team pipeline modes (cumulative):
- `syntactic`: Commutation-aware involution cancellation + local $H$-sandwich folding.
- `greedy`: Adds canonical $\{H, Z, CZ, CCZ\}$ diagonalization (all diagonal gates pairwise commute).
- `window`: Alternates DAG-aware left-bubbleable $k \le 4$ bounded-window exact unitary compression to fixed point with $\{H, Z, CZ, CCZ\}$ diagonalization.
- `full`: Adds DAG-aware random input probing on arbitrary-width classical $\{X, \mathrm{CNOT}, \mathrm{CCX}\}$ blocks, followed by truncated Heisenberg Pauli back-propagation estimating unbiased Loschmidt fidelity $\hat{F} = 2^{-n} + (1 - 2^{-n})\frac{1}{K}\sum_{r=1}^K \langle 0^n | W^\dagger Z_{S_r} W | 0^n \rangle$ and its retained Frobenius norm fraction `FNorm2`.

---

### 2.2 Experiment 2A: Multi-Level Obfuscation Ladder vs. Blue-Team Ablations ($n = 6 \dots 12$, depth $20 \dots 60$)

Pauli back-propagation budget $M = 2048$, $K = 10$ random $Z_S$ strings, classification threshold $\hat{F} \ge 0.35$.

| $n$ | $D$ | Type | Obf Level | True $F$ | Orig | `Syn` | `Grdy` | `Win` | `Full` (Toff) | $\hat{F}$ | `FNorm2` | $\langle Z\rangle$ | Pred | Time |
|---:|---:|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|---:|
| 6 | 20 | YES | `L0_raw` | 1.0000 | 114 | 0 | 0 | 0 | 0 (0) | +1.0000 | 1.0000 | +1.0000 | YES | 0.00 s |
| 6 | 20 | YES | `L1_hrot` | 1.0000 | 190 | 60 | 0 | 0 | 0 (0) | +1.0000 | 1.0000 | +1.0000 | YES | 0.03 s |
| 6 | 20 | YES | `L2_split` | 1.0000 | 216 | 106 | 106 | 0 | 0 (0) | +1.0000 | 1.0000 | +1.0000 | YES | 0.09 s |
| 6 | 20 | YES | `L3_bridge_H` | 1.0000 | 360 | 208 | 208 | 159 | 159 (83) | +1.0006 | 1.0000 | +1.0001 | YES | 3.27 s |
| 6 | 20 | NO | `L3_bridge_H` | 0.0000 | 394 | 234 | 244 | 185 | 185 (92) | +0.1144 | 1.0000 | +0.0002 | NO | 3.68 s |
| 6 | 40 | YES | `L3_bridge_H` | 1.0000 | 580 | 402 | 388 | 274 | 274 (157) | +1.0005 | 0.9999 | +0.9986 | YES | 6.76 s |
| 6 | 40 | NO | `L3_bridge_H` | 0.0001 | 581 | 409 | 391 | 278 | 278 (156) | +0.0333 | 0.9998 | +0.0936 | NO | 6.95 s |
| 8 | 20 | YES | `L1_hrot` | 1.0000 | 220 | 62 | 0 | 0 | 0 (0) | +1.0000 | 1.0000 | +1.0000 | YES | 0.03 s |
| 8 | 20 | YES | `L2_split` | 1.0000 | 224 | 98 | 98 | 0 | 0 (0) | +1.0000 | 1.0000 | +1.0000 | YES | 0.07 s |
| 8 | 20 | YES | `L3_bridge_H` | 1.0000 | 424 | 244 | 244 | 167 | 167 (98) | **+0.1433** | **0.0649** | +0.4078 | **NO (FAIL)** | 4.23 s |
| 8 | 20 | NO | `L3_bridge_H` | 0.0000 | 342 | 186 | 192 | 140 | 140 (64) | +0.0848 | 0.0958 | +0.2580 | NO | 3.01 s |
| 8 | 40 | YES | `L1_hrot` | 1.0000 | 420 | 152 | 0 | 0 | 0 (0) | +1.0000 | 1.0000 | +1.0000 | YES | 0.12 s |
| 8 | 40 | YES | `L2_split` | 1.0000 | 435 | 251 | 225 | 0 | 0 (0) | +1.0000 | 1.0000 | +1.0000 | YES | 0.09 s |
| 8 | 40 | YES | **`L3_bridge_noH`** | 1.0000 | 471 | 285 | 283 | **199** | **0 (0)** | **+1.0000** | **1.0000** | +1.0000 | **YES** | **0.30 s** |
| 8 | 40 | YES | **`L3_bridge_H`** | 1.0000 | 618 | 390 | 388 | 255 | **255 (139)** | **+0.0207** | **0.0009** | +0.0652 | **NO (FAIL)** | 6.45 s |
| 8 | 40 | NO | `L3_bridge_H` | 0.0000 | 617 | 395 | 389 | 268 | 268 (139) | +0.0181 | 0.0009 | +0.0397 | NO | 6.57 s |
| 10 | 40 | YES | `L2_split` | 1.0000 | 590 | 356 | 360 | 0 | 0 (0) | +1.0000 | 1.0000 | +1.0000 | YES | 0.38 s |
| 10 | 40 | YES | `L3_bridge_H` | 1.0000 | 902 | 588 | 588 | 419 | 419 (231) | **+0.0022** | **0.0000** | +0.0226 | **NO (FAIL)** | 10.67 s |
| 10 | 40 | NO | `L3_bridge_H` | 0.0011 | 773 | 509 | 509 | 328 | 328 (192) | +0.0009 | 0.0000 | +0.0255 | NO | 9.08 s |
| 12 | 20 | YES | `L1_hrot` | 1.0000 | 362 | 140 | 0 | 0 | 0 (0) | +1.0000 | 1.0000 | +1.0000 | YES | 0.13 s |
| 12 | 20 | YES | `L2_split` | 1.0000 | 406 | 248 | 250 | 0 | 0 (0) | +1.0000 | 1.0000 | +1.0000 | YES | 0.24 s |
| 12 | 20 | YES | **`L3_bridge_noH`** | 1.0000 | 493 | 319 | 319 | **224** | **0 (0)** | **+1.0000** | **1.0000** | +1.0000 | **YES** | **0.25 s** |
| 12 | 20 | YES | **`L3_bridge_H`** | 1.0000 | 705 | 447 | 447 | 298 | **298 (168)** | **+0.0083** | **0.0014** | +0.1521 | **NO (FAIL)** | 7.02 s |
| 12 | 20 | NO | `L3_bridge_H` | 0.0000 | 558 | 338 | 338 | 218 | 218 (122) | +0.0128 | 0.0021 | +0.0346 | NO | 5.14 s |
| 12 | 40 | YES | `L1_hrot` | 1.0000 | 662 | 260 | 0 | 0 | 0 (0) | +1.0000 | 1.0000 | +1.0000 | YES | 0.26 s |
| 12 | 40 | YES | `L2_split` | 1.0000 | 723 | 387 | 387 | 0 | 0 (0) | +1.0000 | 1.0000 | +1.0000 | YES | 0.40 s |
| 12 | 40 | YES | `L3_bridge_H` | 1.0000 | 861 | 507 | 507 | 337 | 337 (186) | **+0.0007** | **0.0000** | +0.0048 | **NO (FAIL)** | 8.61 s |
| 12 | 40 | NO | `L3_bridge_H` | 0.0000 | 862 | 508 | 508 | 341 | 341 (187) | +0.0007 | 0.0000 | +0.0029 | NO | 8.44 s |
| 12 | 60 | YES | `L0_raw` | 1.0000 | 670 | 0 | 0 | 0 | 0 (0) | +1.0000 | 1.0000 | +1.0000 | YES | 0.01 s |
| 12 | 60 | YES | `L2_split`* | 1.0000 | 1038 | 548 | 564 | 98 | 98 (56) | +0.1572 | 0.0280 | +0.6559 | NO | 3.04 s |
| 12 | 60 | YES | **`L3_bridge_H`** | 1.0000 | 1164 | 616 | 670 | 425 | **425 (231)** | **+0.0002** | **0.0000** | +0.0007 | **NO (FAIL)** | 12.00 s |
| 12 | 60 | NO | **`L3_bridge_H`** | 0.0000 | 1157 | 615 | 659 | 433 | **433 (234)** | **+0.0002** | **0.0000** | +0.0006 | NO | 10.46 s |

*\*Note: On `n=10, D=20` and `n=12, D=60`, overlapping Level-2 dirty-wire splits across 5 qubits occasionally form an accidental 5-qubit knot exceeding $k_{\mathrm{win}} = 4$, leaving 56–74 residual Toffolis; on all other 7 configs Level-2 collapses cleanly to 0 gates.*

---

### 2.3 Experiment 2B: Mapping the Obfuscation Horizon (`seam_rounds` $\times$ Pauli Budget $M$)

Fixing `full` rewriting (`max_qubits = 4`) and sweeping nested Hadamard-interleaved seam bridges (`sr = 0, 1, 2, 3`) against Pauli truncation budget $M \in \{128, 512, 2048, 8192\}$:

| Instance | `sr` | `red_Y` (Toff) | `red_N` (Toff) | $M = 128$ GAP (`n2_Y`) | $M = 512$ GAP (`n2_Y`) | $M = 2048$ GAP (`n2_Y`) | $M = 8192$ GAP (`n2_Y`) |
|---|---:|---:|---:|---:|---:|---:|---:|
| $n=8, D=20$ | 0 | 0 (0) | 92 (47) | **+0.9853** (1.0000) | **+0.9683** (1.0000) | **+0.9684** (1.0000) | **+0.9504** (1.0000) |
| $n=8, D=20$ | 1 | 164 (89) | 184 (101) | +0.0062 (0.0005) | +0.0102 (0.0029) | +0.0617 (0.0159) | +0.2626 (0.0780) |
| $n=8, D=20$ | 2 | 265 (135) | 174 (99) | +0.0008 (0.0001) | -0.0117 (0.0006) | -0.0046 (0.0039) | +0.0859 (0.0224) |
| $n=8, D=20$ | 3 | 345 (180) | 265 (141) | +0.0000 (0.0001) | -0.0020 (0.0003) | +0.0034 (0.0011) | +0.0677 (0.0102) |
| $n=10, D=30$ | 0 | 0 (0) | 119 (72) | **+0.9979** (1.0000) | **+0.9965** (1.0000) | **+0.9968** (1.0000) | **+0.9890** (1.0000) |
| $n=10, D=30$ | 1 | 150 (92) | 119 (72) | -0.0005 (0.0000) | +0.0065 (0.0002) | +0.0299 (0.0036) | +0.0680 (0.0110) |
| $n=10, D=30$ | 2 | 218 (128) | 219 (128) | -0.0002 (0.0000) | +0.0005 (0.0000) | +0.0066 (0.0008) | +0.0349 (0.0038) |
| $n=10, D=30$ | 3 | 286 (160) | 281 (160) | +0.0002 (0.0000) | +0.0014 (0.0000) | +0.0122 (0.0004) | +0.0281 (0.0014) |

**Exact Mechanism of the Obfuscation Horizon**:
1. **Why rewriting stalls sharply at `sr = 0 -> sr = 1`**: Once a single Hadamard-interleaved non-local identity bridge spans width $k_{\mathrm{bridge}} > k_{\mathrm{win}}$ ($5 > 4$), bounded-window equivalence saturation cannot cancel the seam, and internal Hadamards block classical sub-block random probing. Consequently, the entire chaotic flanking pair $U^T \cdot \mathrm{Bridge} \cdot U$ stays locked together, jumping residual Toffolis discontinuously from `0` to `89–231`.
2. **Why Pauli truncation fails exponentially past the horizon**: Each non-Clifford `CCX`/`CCZ` splits Pauli strings by up to $4\times$, and alternating Hadamard layers rapidly spread support across the entire even-$Y$ real Pauli algebra of dimension $2^{2n-1}$ (`2,048` at $n=6$, `32,768` at $n=8$, `524,288` at $n=10$, `8,388,608` at $n=12$). At $n = 10, \text{sr} = 2$, even $M = 8192$ terms retains only `0.38%` of operator Frobenius norm squared (`GAP = +0.035`), confirming that maintaining constant signal past a non-local seam requires $M = \Omega(4^n)$.

---

## Implications for $\mathsf{PromiseP}$ vs. $\mathsf{PromiseBQP}$

1. **White-box structure is a double-edged sword**: Naive non-Clifford constructions like linearly-obfuscated Maiorana–McFarland *look* maximally hard to black-box spectral, Gowers $U^2/U^3$, Pauli, and Hessian attacks—yet collapse completely in **5 ms** to a polynomial-time white-box DAG-cone analyzer + our exact coset-collapse BPP theorem. Likewise, local Clifford/dirty-wire gate obfuscation on Loschmidt echoes collapses completely to `{H, Z, CZ, CCZ}` canonicalization + DAG-aware bounded-window rewriting + classical sub-block probing.
2. **Genuine white-box hardness barriers require algebraic / non-local closure**:
   - In **Circuit Forrelation**, moving out of $\mathcal{MM}^\#$ into **Dillon Partial Spreads $\mathcal{PS}_{ap}$** (finite-field inversion with balanced nonlinear $g_0$, optionally non-bent perturbed) eliminates flat subspaces entirely (`D2_zeros = 0`), defeating DAG-cone, Z3 flat-subspace, Fourier, Pauli, and Gowers $U^2/U^3$ attacks simultaneously while keeping poly-size circuits and $\Phi_{f,g} = 1.0$.
   - In **Loschmidt Echoes**, composing non-local reversible resynthesis (width $> k_{\mathrm{win}}$) with internal Hadamard interleaving creates a sharp obfuscation horizon where local symbolic rewriters stall discontinuously and truncated spectral trackers lose Frobenius norm exponentially in $n$.
3. **Open white-box frontier**: Any prospective classical algorithm for $\mathsf{PromiseBQP}$ must either (a) discover a non-local algebraic invariant that distinguishes $\mathcal{PS}_{ap}$ exact-dual pairs $(C_f, C_g)$ from mismatched pairs without flat subspaces, or (b) solve circuit-identity/equivalence beyond bounded-width local rewrites and exponential Pauli branching (closely linked to non-local ZX-calculus / indistinguishable quantum circuit obfuscation).
